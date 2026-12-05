module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Su, Jun Li, "Pipelined Gradient
   Coding", arXiv:2607.20739 (v1), https://arxiv.org/abs/2607.20739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.StochasticGradientABC
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2607_20739.CodingSchemes
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pipelined Gradient Coding: Hilbert-Space Optimization, Straggler Variance, and Independence

Shared Hilbert-space optimization lemmas, exact uniform non-straggler second-moment and
sampling-variance identities, Bochner / `IndepFun` / `TauCeti.Probability.blockSigma` orthogonality
lemmas, and leave-one-out convexity bounds for reused pipeline noise used across
`FractionalRepetition.lean` and `CyclicRepetition.lean`.

## Main declarations

* `Papers.arxiv_2607_20739.hasLipschitzGrad_half_mul_norm_sq_one`,
  `Papers.arxiv_2607_20739.strongConvexOn_half_mul_norm_sq`,
  `Papers.arxiv_2607_20739.two_mul_sub_le_norm_grad_sq_of_strongConvexOn`,
  `Papers.arxiv_2607_20739.convexOn_mono_inner`,
  `Papers.arxiv_2607_20739.norm_sub_sq_decomp`,
  `Papers.arxiv_2607_20739.avg_step_polarization`,
  `Papers.arxiv_2607_20739.norm_sum_sq_le_card_mul_sum_norm_sq`: smoothness, strong convexity
  PL inequality, monotonicity of convex gradients, and inner-product polarization identities.
* `Papers.arxiv_2607_20739.stragglerAlpha`,
  `Papers.arxiv_2607_20739.sampleMean_second_moment`,
  `Papers.arxiv_2607_20739.sampleMean_variance`,
  `Papers.arxiv_2607_20739.pgcCrDecodedGradByHolder_second_moment`,
  `Papers.arxiv_2607_20739.pgcCrDecodedGradByHolder_variance`,
  `Papers.arxiv_2607_20739.pgcCrDecodedGrad_second_moment`: exact finite-population uniform
  sampling moments over `(range n).powersetCard (n - s)` for PGC-CR decoding.
* `Papers.arxiv_2607_20739.memLp_grad_of_hasLipschitzGrad`,
  `Papers.arxiv_2607_20739.integrable_sub_of_hasLipschitzGrad_memLp`,
  `Papers.arxiv_2607_20739.integrable_inner_of_memLp`,
  `Papers.arxiv_2607_20739.integral_inner_zero_of_indepFun`,
  `Papers.arxiv_2607_20739.integral_inner_zero_of_blockSigma`,
  `Papers.arxiv_2607_20739.integral_inner_grad_noise_bounds_of_loo`: `MemLp` closure,
  disjoint-block independence orthogonality, and leave-one-out monotonicity + Lipschitz sandwich
  for reused pipeline gradient noise.
* `Papers.arxiv_2607_20739.l2Norm`,
  `Papers.arxiv_2607_20739.abs_integral_inner_le_l2Norm_mul`,
  `Papers.arxiv_2607_20739.l2Norm_add_le`,
  `Papers.arxiv_2607_20739.l2Norm_sum_le`,
  `Papers.arxiv_2607_20739.l2Norm_grad_sub_le_of_hasLipschitzGrad`: Hilbert-$L^2$ norm,
  Cauchy-Schwarz, triangle inequality, and Lipschitz gradient contraction API.
* `Papers.arxiv_2607_20739.one_add_mul_pow_mul_one_sub_le_one`,
  `Papers.arxiv_2607_20739.one_add_inv_pow_le_three`,
  `Papers.arxiv_2607_20739.sum_range_one_add_pow_le_two_mul`,
  `Papers.arxiv_2607_20739.sum_range_one_add_pow_le_sharp`: finite algebraic and binomial
  stability inequalities.
-/

public section

namespace Papers.arxiv_2607_20739

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

/-! ### Strong Convexity, Smoothness, and Inner-Product Identities -/

section InnerProductHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Half the squared norm `β ↦ (1 / 2) * ‖β‖ ^ 2` has `1`-Lipschitz gradient `id`. -/
theorem hasLipschitzGrad_half_mul_norm_sq_one :
    TauCeti.HasLipschitzGrad 1 (fun β : E ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2) id := by
  have heq : (fun β : E ↦ (1 / 2 : ℝ) * ‖β‖ ^ 2) = fun β : E ↦ ‖β‖ ^ 2 / 2 := by
    ext β
    ring
  rw [heq]
  exact TauCeti.hasLipschitzGrad_half_norm_sq

/-- Scaled squared norm `x ↦ (m / 2) * ‖x‖ ^ 2` is `m`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_half_mul_norm_sq (m : ℝ) :
    StrongConvexOn univ m (fun x : E ↦ m / 2 * ‖x‖ ^ 2) :=
  strongConvexOn_iff_convex.2 (by simpa using convexOn_const (0 : ℝ) convex_univ)

/-- **Polyak-Łojasiewicz gradient domination for strongly convex functions:** if `0 < lam`,
`F : E → ℝ` is `lam`-strongly convex on `Set.univ`, and `F` has Fréchet derivative `innerSL ℝ
(gradF β)` at `β`, then `2 * lam * (F β - F βStar) ≤ ‖gradF β‖ ^ 2` for every `βStar : E`
(`preprint.tex:384`). -/
theorem two_mul_sub_le_norm_grad_sq_of_strongConvexOn {lam : ℝ} {F : E → ℝ} {gradF : E → E}
    (hlam : 0 < lam) (hconv : StrongConvexOn univ lam F)
    (hd : ∀ x : E, HasFDerivAt F (innerSL ℝ (gradF x)) x) (β βStar : E) :
    2 * lam * (F β - F βStar) ≤ ‖gradF β‖ ^ 2 := by
  have hpar := hconv.add_inner_add_half_le_of_hasFDerivAt (hd β) βStar
  have hsq_nonneg : 0 ≤ ‖gradF β - lam • (β - βStar)‖ ^ 2 := sq_nonneg _
  have hsq_exp :
      ‖gradF β - lam • (β - βStar)‖ ^ 2 =
        ‖gradF β‖ ^ 2 + 2 * lam * ⟪gradF β, βStar - β⟫ + lam ^ 2 * ‖βStar - β‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow,
      show β - βStar = -(βStar - β) by abel, inner_neg_right, norm_neg]
    ring
  rw [hsq_exp] at hsq_nonneg
  have hmul := mul_le_mul_of_nonneg_left hpar (by positivity : 0 ≤ 2 * lam)
  linarith

/-- Gradient monotonicity of differentiable convex functions on `Set.univ`:
`0 ≤ ⟪gradF x - gradF y, x - y⟫`. -/
theorem convexOn_mono_inner {F : E → ℝ} {gradF : E → E}
    (hconv : ConvexOn ℝ univ F) (hd : ∀ z : E, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    (x y : E) :
    0 ≤ ⟪gradF x - gradF y, x - y⟫ := by
  have h1 := hconv.add_inner_le_of_hasFDerivAt (hd x) y
  have h2 := hconv.add_inner_le_of_hasFDerivAt (hd y) x
  have h3 : ⟪gradF x, y - x⟫ + ⟪gradF y, x - y⟫ = -⟪gradF x - gradF y, x - y⟫ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]
    ring
  linarith

/-- Pointwise inner-product square completion:
`‖u - x‖ ^ 2 = ‖u - m‖ ^ 2 - ‖m‖ ^ 2 + ‖x‖ ^ 2 - 2 * ⟪u - m, x - m⟫ - 2 * ⟪m, x - m⟫`. -/
theorem norm_sub_sq_decomp (u m x : E) :
    ‖u - x‖ ^ 2 =
      ‖u - m‖ ^ 2 - ‖m‖ ^ 2 + ‖x‖ ^ 2 - 2 * ⟪u - m, x - m⟫ - 2 * ⟪m, x - m⟫ := by
  have h1 : ‖u - x‖ ^ 2 = ‖(u - m) - (x - m)‖ ^ 2 := by
    congr 1
    abel_nf
  have h2 : ‖x‖ ^ 2 = ‖(x - m) + m‖ ^ 2 := by
    congr 1
    abel_nf
  rw [h1, norm_sub_sq_real, h2, norm_add_sq_real, real_inner_comm (x - m) m]
  ring

/-- Pointwise polarization identity for a gradient step `βNext = β - η • g`:
`⟪gradβ, -(η • g)⟫ + L / 2 * ‖-(η • g)‖ ^ 2` expressed via components `v i` of
`g = (1 / |S|) • ∑_{i ∈ S} v i`. -/
theorem avg_step_polarization {ι : Type*} (S : Finset ι) (hk : 0 < S.card)
    (η L : ℝ) (gradβ : E) (v : ι → E) :
    let g := ((S.card : ℝ)⁻¹) • ∑ i ∈ S, v i
    ⟪gradβ, -(η • g)⟫ + L / 2 * ‖-(η • g)‖ ^ 2 =
      -(η / 2) * ‖gradβ‖ ^ 2 -
        (η / (2 * (S.card : ℝ))) * ∑ i ∈ S, ‖v i‖ ^ 2 +
        (η / (2 * (S.card : ℝ))) * ∑ i ∈ S, ‖gradβ - v i‖ ^ 2 +
        (L * η ^ 2 / 2) * ‖g‖ ^ 2 := by
  intro g
  have hk_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hpol : ∀ i ∈ S, 2 * ⟪gradβ, v i⟫ = ‖gradβ‖ ^ 2 + ‖v i‖ ^ 2 - ‖gradβ - v i‖ ^ 2 := by
    intro i _
    rw [norm_sub_sq_real]
    ring
  have hsum_pol :
      2 * ∑ i ∈ S, ⟪gradβ, v i⟫ =
        (S.card : ℝ) * ‖gradβ‖ ^ 2 + (∑ i ∈ S, ‖v i‖ ^ 2) - ∑ i ∈ S, ‖gradβ - v i‖ ^ 2 := by
    calc 2 * ∑ i ∈ S, ⟪gradβ, v i⟫
        = ∑ i ∈ S, 2 * ⟪gradβ, v i⟫ := by rw [mul_sum]
      _ = ∑ i ∈ S, (‖gradβ‖ ^ 2 + ‖v i‖ ^ 2 - ‖gradβ - v i‖ ^ 2) := sum_congr rfl hpol
      _ = (S.card : ℝ) * ‖gradβ‖ ^ 2 + (∑ i ∈ S, ‖v i‖ ^ 2) -
            ∑ i ∈ S, ‖gradβ - v i‖ ^ 2 := by
          rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hinner :
      ⟪gradβ, -(η • g)⟫ = -η * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, ⟪gradβ, v i⟫) := by
    dsimp [g]
    rw [inner_neg_right, real_inner_smul_right, real_inner_smul_right, inner_sum]
    ring
  have hnorm : ‖-(η • g)‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hinner, hnorm]
  have hlin :
      ∑ i ∈ S, ⟪gradβ, v i⟫ =
        ((S.card : ℝ) * ‖gradβ‖ ^ 2 + (∑ i ∈ S, ‖v i‖ ^ 2) -
          ∑ i ∈ S, ‖gradβ - v i‖ ^ 2) / 2 := by
    linarith
  rw [hlin]
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
/-- Cauchy-Schwarz / Jensen inequality for the squared norm of a finite sum of vectors:
`‖∑_{i ∈ S} v_i‖ ^ 2 ≤ |S| * ∑_{i ∈ S} ‖v_i‖ ^ 2`. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (S : Finset ι) (v : ι → E) :
    ‖∑ i ∈ S, v i‖ ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖v i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ S, v i‖ ^ 2 ≤ (∑ i ∈ S, ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S v) 2
  have h0 : 0 ≤ ∑ i ∈ S, ∑ j ∈ S, (‖v i‖ - ‖v j‖) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp :
      ∑ i ∈ S, ∑ j ∈ S, (‖v i‖ - ‖v j‖) ^ 2 =
        2 * ((S.card : ℝ) * (∑ i ∈ S, ‖v i‖ ^ 2) - (∑ i ∈ S, ‖v i‖) ^ 2) := by
    have hinner :
        ∀ i ∈ S,
          ∑ j ∈ S, (‖v i‖ - ‖v j‖) ^ 2 =
            (S.card : ℝ) * ‖v i‖ ^ 2 - 2 * ‖v i‖ * (∑ j ∈ S, ‖v j‖) +
              ∑ j ∈ S, ‖v j‖ ^ 2 := by
      intro i _
      have hterm :
          ∀ j ∈ S, (‖v i‖ - ‖v j‖) ^ 2 = ‖v i‖ ^ 2 - 2 * ‖v i‖ * ‖v j‖ + ‖v j‖ ^ 2 :=
        fun j _ ↦ by ring
      rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum]
    have hmid :
        ∑ i ∈ S, 2 * ‖v i‖ * (∑ j ∈ S, ‖v j‖) = 2 * (∑ i ∈ S, ‖v i‖) ^ 2 := by
      have hfactor :
          ∀ i ∈ S, 2 * ‖v i‖ * (∑ j ∈ S, ‖v j‖) = ‖v i‖ * (2 * ∑ j ∈ S, ‖v j‖) :=
        fun _ _ ↦ by ring
      rw [sum_congr rfl hfactor, ← sum_mul]
      ring
    rw [sum_congr rfl hinner, sum_add_distrib, sum_sub_distrib, ← mul_sum, hmid,
      sum_const, nsmul_eq_mul]
    ring
  linarith

end InnerProductHelpers

/-! ### Uniform Non-Straggler Sampling Moments (`powersetCard`) -/

/-- Finite-population without-replacement variance factor
`α = s / ((n - s) (n - 1))` (for `2 ≤ n`, and `0` when `n ≤ 1`). -/
noncomputable def stragglerAlpha (n s : ℕ) : ℝ :=
  if 2 ≤ n then (s : ℝ) / (((n - s : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0

theorem stragglerAlpha_def (n s : ℕ) :
    stragglerAlpha n s =
      if 2 ≤ n then (s : ℝ) / (((n - s : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ)) else 0 := by
  rfl

theorem stragglerAlpha_nonneg (n s : ℕ) : 0 ≤ stragglerAlpha n s := by
  rw [stragglerAlpha_def]
  split_ifs <;> positivity

theorem stragglerAlpha_le_one {n s : ℕ} (hs : s < n) : stragglerAlpha n s ≤ 1 := by
  rw [stragglerAlpha_def]
  split_ifs with hn2
  · have hns : 0 < n - s := Nat.sub_pos_of_lt hs
    have hn1 : 0 < n - 1 := by omega
    rw [div_le_one (by positivity)]
    have hnat : s ≤ (n - s) * (n - 1) := by
      have h1 : n - 1 ≤ (n - s) * (n - 1) := Nat.le_mul_of_pos_left _ hns
      omega
    exact_mod_cast hnat
  · norm_num

/-- Identity `1 + α (n - 1) = n / (n - s)` whenever `s < n`. -/
theorem one_add_stragglerAlpha_mul {n s : ℕ} (hs : s < n) :
    1 + stragglerAlpha n s * ((n : ℝ) - 1) = (n : ℝ) / ((n - s : ℕ) : ℝ) := by
  rw [stragglerAlpha_def]
  split_ifs with hn2
  · have hns : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast2 : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hs.le
    rw [hcast1] at hn1
    rw [hcast2] at hns
    rw [hcast1, hcast2]
    field_simp
    ring
  · have hn1 : n = 1 := by omega
    have hs0 : s = 0 := by omega
    subst hn1 hs0
    norm_num

private lemma choose_pair_prob {n s : ℕ} (hn2 : 2 ≤ n) (hs : s < n) {j₁ j₂ : ℕ}
    (hj₁ : j₁ ∈ range n) (hj₂ : j₂ ∈ range n) (hne : j₁ ≠ j₂) :
    (((range n).powersetCard (n - s)).filter (fun J ↦ j₁ ∈ J ∧ j₂ ∈ J)).card *
        (n * (n - 1)) =
      (n - s) * (n - s - 1) * ((range n).powersetCard (n - s)).card := by
  have hfilt :
      ((range n).powersetCard (n - s)).filter (fun J ↦ j₁ ∈ J ∧ j₂ ∈ J) =
        ((range n).powersetCard (n - s)).filter (fun J ↦ ({j₁, j₂} : Finset ℕ) ⊆ J) := by
    ext J
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, and_assoc]
  rw [hfilt]
  by_cases hk : n - s = 1
  · have hemp :
        ((range n).powersetCard (n - s)).filter (fun J ↦ ({j₁, j₂} : Finset ℕ) ⊆ J) = ∅ := by
      rw [filter_eq_empty_iff]
      intro J hJ hsub
      have hcard := Finset.card_le_card hsub
      rw [card_pair hne, (mem_powersetCard.1 hJ).2, hk] at hcard
      omega
    rw [hemp, Finset.card_empty, hk]
    simp
  · have hsub : ({j₁, j₂} : Finset ℕ) ⊆ range n :=
      insert_subset_iff.2 ⟨hj₁, singleton_subset_iff.2 hj₂⟩
    have hle : ({j₁, j₂} : Finset ℕ).card ≤ n - s := by
      rw [card_pair hne]
      omega
    rw [card_filter_powersetCard_subset _ _ _ hsub hle, card_pair hne, card_range,
      card_powersetCard, card_range]
    have hns2 : 2 ≤ n - s := by omega
    have h1 : (n - 1) * Nat.choose (n - 2) (n - s - 2) =
        (n - s - 1) * Nat.choose (n - 1) (n - s - 1) := by
      have hrec := Nat.add_one_mul_choose_eq (n - 2) (n - s - 2)
      have hn1_eq : n - 2 + 1 = n - 1 := by omega
      have hk1_eq : n - s - 2 + 1 = n - s - 1 := by omega
      rw [hn1_eq, hk1_eq] at hrec
      linarith [hrec]
    have h2 : n * Nat.choose (n - 1) (n - s - 1) =
        (n - s) * Nat.choose n (n - s) := by
      have hrec := Nat.add_one_mul_choose_eq (n - 1) (n - s - 1)
      have hn_eq : n - 1 + 1 = n := by omega
      have hk_eq : n - s - 1 + 1 = n - s := by omega
      rw [hn_eq, hk_eq] at hrec
      linarith [hrec]
    calc Nat.choose (n - 2) (n - s - 2) * (n * (n - 1))
        = n * ((n - 1) * Nat.choose (n - 2) (n - s - 2)) := by ring
      _ = n * ((n - s - 1) * Nat.choose (n - 1) (n - s - 1)) := by rw [h1]
      _ = (n - s - 1) * (n * Nat.choose (n - 1) (n - s - 1)) := by ring
      _ = (n - s - 1) * ((n - s) * Nat.choose n (n - s)) := by rw [h2]
      _ = (n - s) * (n - s - 1) * Nat.choose n (n - s) := by ring

section SampleMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact second-moment formula for uniform `(n - s)`-subset sampling without replacement:
`𝔼_J[‖sampleMean J‖^2] = (1 - α) ‖wBar‖^2 + α (1 / n) ∑_{j < n} ‖w j‖^2` where
`α = stragglerAlpha n s`. -/
theorem sampleMean_second_moment {n s : ℕ} (hs : s < n) (w : ℕ → E) :
    let S := (range n).powersetCard (n - s)
    let wBar := (n : ℝ)⁻¹ • ∑ j ∈ range n, w j
    let α := stragglerAlpha n s
    (S.card : ℝ)⁻¹ * ∑ J ∈ S, ‖sampleMean n s w J‖ ^ 2 =
      (1 - α) * ‖wBar‖ ^ 2 + α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ‖w j‖ ^ 2) := by
  intro S wBar α
  have hns : 0 < n - s := Nat.sub_pos_of_lt hs
  have hScard_pos : 0 < S.card := by
    dsimp [S]
    rw [card_powersetCard, card_range]
    exact Nat.choose_pos (Nat.sub_le n s)
  by_cases hn2 : 2 ≤ n
  · have hn : 0 < n := by omega
    have hns' : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hns.ne'
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have hn1' : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hSc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hScard_pos.ne'
    have hJ_expand :
        ∀ J ∈ S,
          ‖sampleMean n s w J‖ ^ 2 =
            ((n - s : ℕ) : ℝ)⁻¹ ^ 2 *
              (∑ j ∈ range n, (if j ∈ J then ‖w j‖ ^ 2 else 0) +
                ∑ j₁ ∈ range n, ∑ j₂ ∈ range n,
                  if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) := by
      intro J hJ
      have hJ_sub : J ⊆ range n := (mem_powersetCard.1 hJ).1
      rw [sampleMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)),
        mul_pow, ← real_inner_self_eq_norm_sq (∑ j ∈ J, w j), sum_inner]
      congr 1
      have hsplit :
          ∑ j₁ ∈ J, ⟪w j₁, ∑ j₂ ∈ J, w j₂⟫ =
            ∑ j ∈ J, ‖w j‖ ^ 2 +
              ∑ j₁ ∈ J, ∑ j₂ ∈ J, if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0 := by
        calc ∑ j₁ ∈ J, ⟪w j₁, ∑ j₂ ∈ J, w j₂⟫
            = ∑ j₁ ∈ J, ∑ j₂ ∈ J, ⟪w j₁, w j₂⟫ :=
              sum_congr rfl fun j₁ _ ↦ inner_sum _ _ _
          _ = ∑ j₁ ∈ J, (‖w j₁‖ ^ 2 + ∑ j₂ ∈ J, if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) := by
              refine sum_congr rfl fun j₁ hj₁ ↦ ?_
              have hdiag :
                  ∑ j₂ ∈ J, ⟪w j₁, w j₂⟫ =
                    ∑ j₂ ∈ J, ((if j₂ = j₁ then ‖w j₁‖ ^ 2 else 0) +
                      (if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0)) := by
                refine sum_congr rfl fun j₂ _ ↦ ?_
                by_cases h12 : j₁ = j₂
                · subst h12
                  simp
                · simp [h12, Ne.symm h12]
              rw [hdiag, sum_add_distrib, sum_ite_eq']
              simp [hj₁]
          _ = ∑ j ∈ J, ‖w j‖ ^ 2 +
                ∑ j₁ ∈ J, ∑ j₂ ∈ J, if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0 := sum_add_distrib
      rw [hsplit]
      have h1 :
          ∑ j ∈ J, ‖w j‖ ^ 2 = ∑ j ∈ range n, if j ∈ J then ‖w j‖ ^ 2 else 0 := by
        rw [← sum_subset hJ_sub (fun j _ hj ↦ by simp [hj])]
        exact sum_congr rfl fun j hj ↦ by simp [hj]
      have h2 :
          (∑ j₁ ∈ J, ∑ j₂ ∈ J, if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) =
            ∑ j₁ ∈ range n, ∑ j₂ ∈ range n,
              if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0 := by
        have hrew2 :
            ∀ j₁ ∈ J,
              (∑ j₂ ∈ J, if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) =
                ∑ j₂ ∈ range n, if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0 := by
          intro j₁ hj₁J
          rw [← sum_subset hJ_sub (fun j₂ _ hj₂ ↦ by simp [hj₂])]
          exact sum_congr rfl fun j₂ hj₂ ↦ by simp [hj₁J, hj₂]
        calc ∑ j₁ ∈ J, ∑ j₂ ∈ J, (if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0)
            = ∑ j₁ ∈ J, ∑ j₂ ∈ range n,
                if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0 := sum_congr rfl hrew2
          _ = ∑ j₁ ∈ range n, ∑ j₂ ∈ range n,
                if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0 :=
              sum_subset hJ_sub fun j₁ _ hj₁J ↦ by simp [hj₁J]
      rw [h1, h2]
    have hdiag_avg :
        (S.card : ℝ)⁻¹ * ∑ J ∈ S, ∑ j ∈ range n, (if j ∈ J then ‖w j‖ ^ 2 else 0) =
          (((n - s : ℕ) : ℝ) / (n : ℝ)) * ∑ j ∈ range n, ‖w j‖ ^ 2 := by
      rw [sum_comm]
      have hterm :
          ∀ j ∈ range n,
            ∑ J ∈ S, (if j ∈ J then ‖w j‖ ^ 2 else 0) =
              ((S.filter (fun J ↦ j ∈ J)).card : ℝ) * ‖w j‖ ^ 2 := by
        intro j _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [sum_congr rfl hterm, mul_sum, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hreal :
          ((S.filter (fun J ↦ j ∈ J)).card : ℝ) * (n : ℝ) =
            ((n - s : ℕ) : ℝ) * (S.card : ℝ) := by
        exact_mod_cast choose_singleton_prob hs j hj
      calc (S.card : ℝ)⁻¹ * (((S.filter (fun J ↦ j ∈ J)).card : ℝ) * ‖w j‖ ^ 2)
          = ((S.card : ℝ)⁻¹ * ((S.filter (fun J ↦ j ∈ J)).card : ℝ)) * ‖w j‖ ^ 2 := by ring
        _ = (((n - s : ℕ) : ℝ) / (n : ℝ)) * ‖w j‖ ^ 2 := by
            congr 1
            field_simp
            linarith
    have hoff_total :
        (∑ j₁ ∈ range n, ∑ j₂ ∈ range n, if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) =
          (n : ℝ) ^ 2 * ‖wBar‖ ^ 2 - ∑ j ∈ range n, ‖w j‖ ^ 2 := by
      have hnorm :
          (n : ℝ) ^ 2 * ‖wBar‖ ^ 2 = ∑ j₁ ∈ range n, ∑ j₂ ∈ range n, ⟪w j₁, w j₂⟫ := by
        dsimp [wBar]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_pow]
        have hsq : (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ ^ 2 * ‖∑ j ∈ range n, w j‖ ^ 2) =
            ‖∑ j ∈ range n, w j‖ ^ 2 := by
          field_simp
        rw [hsq, ← real_inner_self_eq_norm_sq, sum_inner]
        refine sum_congr rfl fun j₁ _ ↦ inner_sum _ _ _
      rw [hnorm]
      have hdiag_sum :
          ∑ j₁ ∈ range n, ∑ j₂ ∈ range n, ⟪w j₁, w j₂⟫ =
            ∑ j ∈ range n, ‖w j‖ ^ 2 +
              ∑ j₁ ∈ range n, ∑ j₂ ∈ range n, if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0 := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j₁ hj₁ ↦ ?_
        have hinner :
            ∑ j₂ ∈ range n, ⟪w j₁, w j₂⟫ =
              ‖w j₁‖ ^ 2 + ∑ j₂ ∈ range n, if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0 := by
          have h2 :
              ∑ j₂ ∈ range n, ⟪w j₁, w j₂⟫ =
                ∑ j₂ ∈ range n, ((if j₂ = j₁ then ‖w j₁‖ ^ 2 else 0) +
                  (if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0)) := by
            refine sum_congr rfl fun j₂ _ ↦ ?_
            by_cases h12 : j₁ = j₂
            · subst h12
              simp
            · simp [h12, Ne.symm h12]
          rw [h2, sum_add_distrib, sum_ite_eq']
          simp [hj₁]
        exact hinner
      linarith
    have hoff_avg :
        (S.card : ℝ)⁻¹ *
            ∑ J ∈ S, ∑ j₁ ∈ range n, ∑ j₂ ∈ range n,
              (if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) =
          (((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) *
            ((n : ℝ) ^ 2 * ‖wBar‖ ^ 2 - ∑ j ∈ range n, ‖w j‖ ^ 2) := by
      rw [← hoff_total, sum_comm]
      have hswap2 :
          (∑ j₁ ∈ range n, ∑ J ∈ S, ∑ j₂ ∈ range n,
              if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) =
            ∑ j₁ ∈ range n, ∑ j₂ ∈ range n, ∑ J ∈ S,
              if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0 :=
        sum_congr rfl fun _ _ ↦ sum_comm
      rw [hswap2, mul_sum, mul_sum]
      refine sum_congr rfl fun j₁ hj₁ ↦ ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j₂ hj₂ ↦ ?_
      by_cases h12 : j₁ ≠ j₂
      · have hfilt :
            (∑ J ∈ S, if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) =
              ((S.filter (fun J ↦ j₁ ∈ J ∧ j₂ ∈ J)).card : ℝ) * ⟪w j₁, w j₂⟫ := by
          have hrew :
              (∑ J ∈ S, if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) =
                ∑ J ∈ S, if j₁ ∈ J ∧ j₂ ∈ J then ⟪w j₁, w j₂⟫ else 0 :=
            sum_congr rfl fun J _ ↦ by by_cases hJ : j₁ ∈ J ∧ j₂ ∈ J <;> simp [hJ, h12]
          rw [hrew, ← sum_filter, sum_const, nsmul_eq_mul]
        have hite : (if j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) = ⟪w j₁, w j₂⟫ := by
          split_ifs; rfl
        rw [hfilt, hite]
        have hreal :
            ((S.filter (fun J ↦ j₁ ∈ J ∧ j₂ ∈ J)).card : ℝ) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) =
              ((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) * (S.card : ℝ) := by
          exact_mod_cast choose_pair_prob hn2 hs hj₁ hj₂ h12
        calc (S.card : ℝ)⁻¹ *
              (((S.filter (fun J ↦ j₁ ∈ J ∧ j₂ ∈ J)).card : ℝ) * ⟪w j₁, w j₂⟫)
            = ((S.card : ℝ)⁻¹ * ((S.filter (fun J ↦ j₁ ∈ J ∧ j₂ ∈ J)).card : ℝ)) *
                ⟪w j₁, w j₂⟫ := by ring
          _ = (((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) *
                ⟪w j₁, w j₂⟫ := by
              congr 1
              field_simp
              linarith
      · simp [h12]
    have hsum_J :
        (S.card : ℝ)⁻¹ * ∑ J ∈ S, ‖sampleMean n s w J‖ ^ 2 =
          ((n - s : ℕ) : ℝ)⁻¹ ^ 2 *
            ((((n - s : ℕ) : ℝ) / (n : ℝ)) * ∑ j ∈ range n, ‖w j‖ ^ 2 +
              (((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) *
                ((n : ℝ) ^ 2 * ‖wBar‖ ^ 2 - ∑ j ∈ range n, ‖w j‖ ^ 2)) := by
      calc (S.card : ℝ)⁻¹ * ∑ J ∈ S, ‖sampleMean n s w J‖ ^ 2
          = (S.card : ℝ)⁻¹ * ∑ J ∈ S,
              (((n - s : ℕ) : ℝ)⁻¹ ^ 2 *
                (∑ j ∈ range n, (if j ∈ J then ‖w j‖ ^ 2 else 0) +
                  ∑ j₁ ∈ range n, ∑ j₂ ∈ range n,
                    if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0)) := by
              congr 1
              exact sum_congr rfl hJ_expand
        _ = ((n - s : ℕ) : ℝ)⁻¹ ^ 2 *
              ((S.card : ℝ)⁻¹ * ∑ J ∈ S, ∑ j ∈ range n, (if j ∈ J then ‖w j‖ ^ 2 else 0) +
                (S.card : ℝ)⁻¹ *
                  ∑ J ∈ S, ∑ j₁ ∈ range n, ∑ j₂ ∈ range n,
                    if j₁ ∈ J ∧ j₂ ∈ J ∧ j₁ ≠ j₂ then ⟪w j₁, w j₂⟫ else 0) := by
              rw [← mul_sum, sum_add_distrib, mul_add]
              ring
        _ = _ := by rw [hdiag_avg, hoff_avg]
    rw [hsum_J]
    dsimp [α]
    rw [stragglerAlpha_def]
    simp only [hn2, ↓reduceIte]
    have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast_ns : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hs.le
    have hcast_ns1 : ((n - s - 1 : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) - 1 := by
      rw [Nat.cast_sub hns, hcast_ns, Nat.cast_one]
    rw [hcast_n1] at hn1'
    rw [hcast_ns] at hns'
    rw [hcast_n1, hcast_ns1, hcast_ns]
    field_simp
    ring
  · have hn1 : n = 1 := by omega
    have hs0 : s = 0 := by omega
    subst hn1 hs0
    have hS : S = {{0}} := by decide
    dsimp [α, wBar]
    simp [stragglerAlpha_def, hS, sampleMean_def]

/-- Exact sampling-variance formula over uniform `(n - s)`-subsets
`J ∈ (range n).powersetCard (n - s)`:
`𝔼_J[‖sampleMean J - wBar‖^2] = stragglerAlpha n s * ((n : ℝ)⁻¹ * ∑_{j < n} ‖w j - wBar‖^2)`. -/
theorem sampleMean_variance {n s : ℕ} (hs : s < n) (w : ℕ → E) :
    let S := (range n).powersetCard (n - s)
    let wBar := (n : ℝ)⁻¹ • ∑ j ∈ range n, w j
    let α := stragglerAlpha n s
    (S.card : ℝ)⁻¹ * ∑ J ∈ S, ‖sampleMean n s w J - wBar‖ ^ 2 =
      α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ‖w j - wBar‖ ^ 2) := by
  intro S wBar α
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hScard_pos : 0 < S.card := by
    dsimp [S]
    rw [card_powersetCard, card_range]
    exact Nat.choose_pos (Nat.sub_le n s)
  have hSc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hScard_pos.ne'
  have hvar_J :
      ∑ J ∈ S, ‖sampleMean n s w J - wBar‖ ^ 2 =
        (∑ J ∈ S, ‖sampleMean n s w J‖ ^ 2) - (S.card : ℝ) * ‖wBar‖ ^ 2 := by
    have havgJ : ∑ J ∈ S, sampleMean n s w J = (S.card : ℝ) • wBar := by
      calc ∑ J ∈ S, sampleMean n s w J
          = (S.card : ℝ) • ((S.card : ℝ)⁻¹ • ∑ J ∈ S, sampleMean n s w J) := by
            rw [smul_smul, mul_inv_cancel₀ hSc, one_smul]
        _ = (S.card : ℝ) • wBar := by rw [sampleMean_unbiased hs w]
    have hexp :
        ∑ J ∈ S, ‖sampleMean n s w J - wBar‖ ^ 2 =
          ∑ J ∈ S, (‖sampleMean n s w J‖ ^ 2 - 2 * ⟪sampleMean n s w J, wBar⟫ + ‖wBar‖ ^ 2) :=
      sum_congr rfl fun J _ ↦ norm_sub_sq_real _ _
    rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, havgJ,
      real_inner_smul_left, real_inner_self_eq_norm_sq, sum_const, nsmul_eq_mul]
    ring
  have hvar_pop :
      ∑ j ∈ range n, ‖w j - wBar‖ ^ 2 =
        (∑ j ∈ range n, ‖w j‖ ^ 2) - (n : ℝ) * ‖wBar‖ ^ 2 := by
    have havgj : ∑ j ∈ range n, w j = (n : ℝ) • wBar := by
      dsimp [wBar]
      rw [smul_smul, mul_inv_cancel₀ hn', one_smul]
    have hexp :
        ∑ j ∈ range n, ‖w j - wBar‖ ^ 2 =
          ∑ j ∈ range n, (‖w j‖ ^ 2 - 2 * ⟪w j, wBar⟫ + ‖wBar‖ ^ 2) :=
      sum_congr rfl fun j _ ↦ norm_sub_sq_real _ _
    rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, havgj,
      real_inner_smul_left, real_inner_self_eq_norm_sq, sum_const, card_range, nsmul_eq_mul]
    ring
  calc (S.card : ℝ)⁻¹ * ∑ J ∈ S, ‖sampleMean n s w J - wBar‖ ^ 2
      = (S.card : ℝ)⁻¹ * ∑ J ∈ S, ‖sampleMean n s w J‖ ^ 2 - ‖wBar‖ ^ 2 := by
        rw [hvar_J, mul_sub]
        field_simp
    _ = ((1 - α) * ‖wBar‖ ^ 2 + α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ‖w j‖ ^ 2)) - ‖wBar‖ ^ 2 := by
        rw [sampleMean_second_moment hs w]
    _ = α * ((n : ℝ)⁻¹ * ((∑ j ∈ range n, ‖w j‖ ^ 2) - (n : ℝ) * ‖wBar‖ ^ 2)) := by
        field_simp
        ring
    _ = α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ‖w j - wBar‖ ^ 2) := by rw [← hvar_pop]

/-- Exact uniform straggler second moment of `pgcCrDecodedGradByHolder` over
`J ∈ (range n).powersetCard (n - s)`. -/
theorem pgcCrDecodedGradByHolder_second_moment {n s c t : ℕ} (hs : s < n) (hc : 0 < c)
    (g : ℕ → ℕ → ℕ → E) :
    let S := (range n).powersetCard (n - s)
    let w : ℕ → E := fun j ↦ (c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c t g j
    let wBar := pgcCrAvgGradByHolder n c (pgcCrEvalStep c t) g
    let α := stragglerAlpha n s
    (S.card : ℝ)⁻¹ * ∑ J ∈ S, ‖pgcCrDecodedGradByHolder n s c t J g‖ ^ 2 =
      (1 - α) * ‖wBar‖ ^ 2 + α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ‖w j‖ ^ 2) := by
  intro S w wBar α
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hwBar : wBar = (n : ℝ)⁻¹ • ∑ j ∈ range n, w j := by
    dsimp [wBar, w]
    rw [← smul_sum, smul_smul, pgcCrByHolder_full_worker_sum_eq hn hc, pgcCrAvgGradByHolder_def,
      Nat.cast_mul, mul_inv]
  have hrew :
      ∑ J ∈ S, ‖pgcCrDecodedGradByHolder n s c t J g‖ ^ 2 =
        ∑ J ∈ S, ‖sampleMean n s w J‖ ^ 2 :=
    sum_congr rfl fun J _ ↦ by rw [pgcCrDecodedGradByHolder_eq_sampleMean hn]
  rw [hrew, hwBar]
  exact sampleMean_second_moment hs w

/-- Exact uniform straggler sampling variance of `pgcCrDecodedGradByHolder` over
`J ∈ (range n).powersetCard (n - s)`. -/
theorem pgcCrDecodedGradByHolder_variance {n s c t : ℕ} (hs : s < n) (hc : 0 < c)
    (g : ℕ → ℕ → ℕ → E) :
    let S := (range n).powersetCard (n - s)
    let w : ℕ → E := fun j ↦ (c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c t g j
    let wBar := pgcCrAvgGradByHolder n c (pgcCrEvalStep c t) g
    let α := stragglerAlpha n s
    (S.card : ℝ)⁻¹ * ∑ J ∈ S, ‖pgcCrDecodedGradByHolder n s c t J g - wBar‖ ^ 2 =
      α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ‖w j - wBar‖ ^ 2) := by
  intro S w wBar α
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  have hwBar : wBar = (n : ℝ)⁻¹ • ∑ j ∈ range n, w j := by
    dsimp [wBar, w]
    rw [← smul_sum, smul_smul, pgcCrByHolder_full_worker_sum_eq hn hc, pgcCrAvgGradByHolder_def,
      Nat.cast_mul, mul_inv]
  have hrew :
      ∑ J ∈ S, ‖pgcCrDecodedGradByHolder n s c t J g - wBar‖ ^ 2 =
        ∑ J ∈ S, ‖sampleMean n s w J - wBar‖ ^ 2 :=
    sum_congr rfl fun J _ ↦ by rw [pgcCrDecodedGradByHolder_eq_sampleMean hn]
  rw [hrew, hwBar]
  exact sampleMean_variance hs w

/-- Exact uniform straggler second moment of `pgcCrDecodedGrad` over
`J ∈ (range n).powersetCard (n - s)`. -/
theorem pgcCrDecodedGrad_second_moment {n s c t : ℕ} (hs : s < n) (hc : 0 < c)
    (g : ℕ → ℕ → E) :
    let S := (range n).powersetCard (n - s)
    let w : ℕ → E := fun j ↦ (c : ℝ)⁻¹ • pgcCrWorkerGrad n c t g j
    let wBar := pgcCrAvgGrad n c (pgcCrEvalStep c t) g
    let α := stragglerAlpha n s
    (S.card : ℝ)⁻¹ * ∑ J ∈ S, ‖pgcCrDecodedGrad n s c t J g‖ ^ 2 =
      (1 - α) * ‖wBar‖ ^ 2 + α * ((n : ℝ)⁻¹ * ∑ j ∈ range n, ‖w j‖ ^ 2) := by
  intro S w wBar α
  have hw :
      w = fun j ↦ (c : ℝ)⁻¹ • pgcCrWorkerGradByHolder n c t (fun step i _ ↦ g step i) j := by
    ext j
    rw [show w j = (c : ℝ)⁻¹ • pgcCrWorkerGrad n c t g j from rfl, pgcCrWorkerGrad_def,
      pgcCrWorkerGradByHolder_def]
  have hwBar :
      wBar = pgcCrAvgGradByHolder n c (pgcCrEvalStep c t) (fun step i _ ↦ g step i) := by
    rw [show wBar = pgcCrAvgGrad n c (pgcCrEvalStep c t) g from rfl, pgcCrAvgGrad_def,
      pgcCrAvgGradByHolder_def]
  have hdec :
      ∀ J, pgcCrDecodedGrad n s c t J g =
        pgcCrDecodedGradByHolder n s c t J (fun step i _ ↦ g step i) := by
    intro J
    rw [pgcCrDecodedGrad_def, pgcCrDecodedGradByHolder_def]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pgcCrWorkerGrad_def, pgcCrWorkerGradByHolder_def]
  simpa only [hw, hwBar, hdec] using
    pgcCrDecodedGradByHolder_second_moment hs hc (fun step i _ ↦ g step i)

end SampleMoments

/-! ### Bochner `MemLp`, Block Independence Orthogonality, and Leave-One-Out Bounds -/

section BochnerAndIndep

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Under `TauCeti.HasLipschitzGrad L F gradF`, composition preserves `MemLp _ 2 P`. -/
theorem memLp_grad_of_hasLipschitzGrad [IsFiniteMeasure P] {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) {x : Ω → E} (hx : MemLp x 2 P) :
    MemLp (fun ω ↦ gradF (x ω)) 2 P := by
  have hmaj : MemLp (fun ω ↦ L * ‖x ω‖ + ‖gradF 0‖) 2 P :=
    (hx.norm.const_mul L).add (memLp_const _)
  refine hmaj.mono' (hsmooth.continuous_grad.comp_aestronglyMeasurable hx.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  have hle1 : ‖gradF (x ω)‖ ≤ ‖gradF (x ω) - gradF 0‖ + ‖gradF 0‖ :=
    norm_le_norm_sub_add (gradF (x ω)) (gradF 0)
  have hle2 : ‖gradF (x ω) - gradF 0‖ ≤ L * ‖x ω - 0‖ := hsmooth.lipschitz (x ω) 0
  rw [sub_zero] at hle2
  linarith

/-- Under `TauCeti.HasLipschitzGrad L F gradF` and global minimum `xStar`, `F(x) - F(xStar)` is
integrable whenever `MemLp x 2 P`. -/
theorem integrable_sub_of_hasLipschitzGrad_memLp [IsFiniteMeasure P]
    {L : ℝ} {F : E → ℝ} {gradF : E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (hmin : IsMinOn F univ xStar)
    {x : Ω → E} (hx : MemLp x 2 P) :
    Integrable (fun ω ↦ F (x ω) - F xStar) P := by
  have hmaj : Integrable (fun ω ↦ L / 2 * ‖x ω - xStar‖ ^ 2) P :=
    ((hx.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)).const_mul (L / 2)
  refine hmaj.mono'
    ((hsmooth.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable).sub
      aestronglyMeasurable_const) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  have h0 : 0 ≤ F (x ω) - F xStar := sub_nonneg.2 (hmin (mem_univ (x ω)))
  have hup := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (x ω)
  rw [Real.norm_of_nonneg h0]
  exact hup

/-- Inner product of two `MemLp _ 2 P` Hilbert-space random vectors is integrable. -/
theorem integrable_inner_of_memLp {X Y : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) P := by
  have hmaj : Integrable (fun ω ↦ (1 / 2 : ℝ) * (‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2)) P :=
    ((hX.integrable_norm_pow (by norm_num)).add
      (hY.integrable_norm_pow (by norm_num))).const_mul (1 / 2 : ℝ)
  refine hmaj.mono' (hX.aestronglyMeasurable.inner hY.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  have hcs : ‖⟪X ω, Y ω⟫‖ ≤ ‖X ω‖ * ‖Y ω‖ := by
    rw [Real.norm_eq_abs]
    exact abs_real_inner_le_norm (X ω) (Y ω)
  have ham : ‖X ω‖ * ‖Y ω‖ ≤ (1 / 2 : ℝ) * (‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2) := by
    nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖)]
  exact hcs.trans ham

/-- Expected inner product vanishes when `X` and `Y` are independent and `Y` has mean zero. -/
theorem integral_inner_zero_of_indepFun [IsProbabilityMeasure P] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {X Y : Ω → E}
    (hXY : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hmean : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, ⟪X ω, Y ω⟫ ∂P = 0 := by
  rw [Optimization.integral_inner_eq_inner_integral_of_indepFun hXY hX hY, hmean,
    inner_zero_right]

/-- Expected inner product vanishes when `X` and `Y` are measurable with respect to disjoint
blocks of an `iIndepFun` noise family and `Y` has mean zero. -/
theorem integral_inner_zero_of_blockSigma [IsProbabilityMeasure P] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} {δ : ι → Type*}
    [∀ i, MeasurableSpace (δ i)] {Z : ∀ i, Ω → δ i}
    (hZ : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    {S T : Set ι} (hST : Disjoint S T) {X Y : Ω → E}
    (hX_meas : Measurable[TauCeti.Probability.blockSigma Z S] X)
    (hY_meas : Measurable[TauCeti.Probability.blockSigma Z T] Y)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hmean : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, ⟪X ω, Y ω⟫ ∂P = 0 := by
  have hIndep := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas hST
  have hind : IndepFun X Y P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    exact (Indep_iff _ _ P).1 hIndep _ _ (hX_meas hs) (hY_meas ht)
  exact integral_inner_zero_of_indepFun hind hX hY hmean

/-- **Leave-one-out monotonicity and Lipschitz sandwich:**
If `F` is differentiable convex with `L`-Lipschitz gradient `gradF`, `x_base` and random weight
`w ≥ 0` are jointly independent of zero-mean noise `δ`, then
`- (L * (∫ w) * ∫ ‖δ‖^2) ≤ ∫ ⟪gradF (x_base - w • δ), δ⟫ ≤ 0`. -/
theorem integral_inner_grad_noise_bounds_of_loo [IsProbabilityMeasure P] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] {L : ℝ} {F : E → ℝ} {gradF : E → E}
    (hconv : ConvexOn ℝ univ F) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    {x_base : Ω → E} {w : Ω → ℝ} {δ : Ω → E}
    (hx_base : MemLp x_base 2 P) (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_int : Integrable w P)
    (hwδ : MemLp (fun ω ↦ w ω • δ ω) 2 P) (hδ : MemLp δ 2 P) (hδ_mean : ∫ ω, δ ω ∂P = 0)
    (hind : IndepFun (fun ω ↦ (x_base ω, w ω)) δ P) :
    -(L * (∫ ω, w ω ∂P) * ∫ ω, ‖δ ω‖ ^ 2 ∂P) ≤
        ∫ ω, ⟪gradF (x_base ω - w ω • δ ω), δ ω⟫ ∂P ∧
      ∫ ω, ⟪gradF (x_base ω - w ω • δ ω), δ ω⟫ ∂P ≤ 0 := by
  let xNew : Ω → E := fun ω ↦ x_base ω - w ω • δ ω
  have hxNew : MemLp xNew 2 P := hx_base.sub hwδ
  have hgradNew : MemLp (fun ω ↦ gradF (xNew ω)) 2 P := memLp_grad_of_hasLipschitzGrad hsmooth hxNew
  have hgradBase : MemLp (fun ω ↦ gradF (x_base ω)) 2 P :=
    memLp_grad_of_hasLipschitzGrad hsmooth hx_base
  have hint_new : Integrable (fun ω ↦ ⟪gradF (xNew ω), δ ω⟫) P :=
    integrable_inner_of_memLp hgradNew hδ
  have hint_base : Integrable (fun ω ↦ ⟪gradF (x_base ω), δ ω⟫) P :=
    integrable_inner_of_memLp hgradBase hδ
  have hbase_zero : ∫ ω, ⟪gradF (x_base ω), δ ω⟫ ∂P = 0 := by
    refine integral_inner_zero_of_indepFun ?_ hgradBase hδ hδ_mean
    exact hind.comp (hsmooth.continuous_grad.measurable.comp measurable_fst) measurable_id
  have hδ_sq_int : Integrable (fun ω ↦ ‖δ ω‖ ^ 2) P := hδ.integrable_norm_pow (by norm_num)
  have hind_w : IndepFun w (fun ω ↦ ‖δ ω‖ ^ 2) P :=
    hind.comp measurable_snd (continuous_norm.pow 2).measurable
  have hint_wδ : Integrable (fun ω ↦ w ω * ‖δ ω‖ ^ 2) P :=
    hind_w.integrable_mul hw_int hδ_sq_int
  have hint_wδ_eq :
      ∫ ω, w ω * ‖δ ω‖ ^ 2 ∂P = (∫ ω, w ω ∂P) * ∫ ω, ‖δ ω‖ ^ 2 ∂P :=
    hind_w.integral_mul_eq_mul_integral hw_int.1 hδ_sq_int.1
  have hpt_nonpos : ∀ ω, ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫ ≤ 0 := by
    intro ω
    have hmono := convexOn_mono_inner hconv hsmooth.hasFDerivAt (x_base ω) (xNew ω)
    have hdiff : x_base ω - xNew ω = w ω • δ ω := by
      dsimp [xNew]
      abel
    rw [hdiff, real_inner_smul_right, inner_sub_left] at hmono
    by_cases hw0 : w ω = 0
    · have hxeq : xNew ω = x_base ω := by simp [xNew, hw0]
      rw [hxeq, sub_self, inner_zero_left]
    · have hwpos : 0 < w ω := lt_of_le_of_ne (hw_nonneg ω) (Ne.symm hw0)
      have hsub_nn : 0 ≤ ⟪gradF (x_base ω), δ ω⟫ - ⟪gradF (xNew ω), δ ω⟫ :=
        nonneg_of_mul_nonneg_right hmono hwpos
      rw [inner_sub_left]
      linarith
  have hpt_lower :
      ∀ ω, -(L * (w ω * ‖δ ω‖ ^ 2)) ≤ ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫ := by
    intro ω
    have hcs :
        -⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫ ≤
          ‖gradF (xNew ω) - gradF (x_base ω)‖ * ‖δ ω‖ := by
      calc -⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫
          ≤ |⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫| := neg_le_abs _
        _ ≤ ‖gradF (xNew ω) - gradF (x_base ω)‖ * ‖δ ω‖ := abs_real_inner_le_norm _ _
    have hlip : ‖gradF (xNew ω) - gradF (x_base ω)‖ ≤ L * ‖xNew ω - x_base ω‖ :=
      hsmooth.lipschitz (xNew ω) (x_base ω)
    have hnx : ‖xNew ω - x_base ω‖ = w ω * ‖δ ω‖ := by
      have hsub : xNew ω - x_base ω = -(w ω • δ ω) := by
        dsimp [xNew]
        abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (hw_nonneg ω)]
    rw [hnx] at hlip
    have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (δ ω))
    nlinarith
  have hdiff_int : Integrable (fun ω ↦ ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫) P := by
    have heq :
        (fun ω ↦ ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫) =
          fun ω ↦ ⟪gradF (xNew ω), δ ω⟫ - ⟪gradF (x_base ω), δ ω⟫ :=
      funext fun ω ↦ inner_sub_left _ _ _
    rw [heq]
    exact hint_new.sub hint_base
  have hdiff_eq :
      ∫ ω, ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫ ∂P =
        ∫ ω, ⟪gradF (xNew ω), δ ω⟫ ∂P := by
    have heq :
        (fun ω ↦ ⟪gradF (xNew ω) - gradF (x_base ω), δ ω⟫) =
          fun ω ↦ ⟪gradF (xNew ω), δ ω⟫ - ⟪gradF (x_base ω), δ ω⟫ :=
      funext fun ω ↦ inner_sub_left _ _ _
    rw [heq, integral_sub hint_new hint_base, hbase_zero, sub_zero]
  refine ⟨?_, ?_⟩
  · have hneg_int : Integrable (fun ω ↦ -(L * (w ω * ‖δ ω‖ ^ 2))) P :=
      (hint_wδ.const_mul L).neg
    have hmono := integral_mono hneg_int hdiff_int hpt_lower
    have hneg_eq :
        ∫ ω, -(L * (w ω * ‖δ ω‖ ^ 2)) ∂P = -((L * ∫ ω, w ω ∂P) * ∫ ω, ‖δ ω‖ ^ 2 ∂P) := by
      rw [integral_neg (fun ω ↦ L * (w ω * ‖δ ω‖ ^ 2)), integral_const_mul, hint_wδ_eq]
      ring
    linarith [hmono, hneg_eq, hdiff_eq]
  · have hzero_int : Integrable (fun _ : Ω ↦ (0 : ℝ)) P := integrable_zero _ _ _
    have hmono := integral_mono hdiff_int hzero_int hpt_nonpos
    have hzero_eq : ∫ _ : Ω, (0 : ℝ) ∂P = 0 := integral_zero _ _
    linarith [hmono, hzero_eq, hdiff_eq]

end BochnerAndIndep

/-! ### Hilbert-$L^2$ Norm API -/

section L2Norm

/-- Empirical/probability $L^2$ norm `√(∫ ‖X‖² dP)` on any normed group. -/
noncomputable def l2Norm {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : Ω → E) : ℝ :=
  Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P)

/-- Defining formula for `l2Norm`. -/
theorem l2Norm_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : Ω → E) :
    l2Norm P X = Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P) := by
  rfl

/-- `l2Norm P X` is always nonnegative. -/
theorem l2Norm_nonneg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : Ω → E) :
    0 ≤ l2Norm P X :=
  Real.sqrt_nonneg _

/-- Squaring `l2Norm P X` recovers the second moment `∫ ‖X‖² dP`. -/
theorem l2Norm_sq {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : Ω → E) :
    l2Norm P X ^ 2 = ∫ ω, ‖X ω‖ ^ 2 ∂P :=
  Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg ‖X ω‖)

/-- The `l2Norm` of the zero function is `0`. -/
@[simp]
theorem l2Norm_zero {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) :
    l2Norm P (0 : Ω → E) = 0 := by
  rw [l2Norm_def]
  simp

/-- Pointwise-zero form of `l2Norm_zero`. -/
@[simp]
theorem l2Norm_zero' {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) :
    l2Norm P (fun _ : Ω ↦ (0 : E)) = 0 := by
  rw [l2Norm_def]
  simp

/-- `l2Norm` is invariant under a.e. equality. -/
theorem l2Norm_congr_ae {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {X Y : Ω → E} (h : X =ᵐ[P] Y) :
    l2Norm P X = l2Norm P Y := by
  rw [l2Norm_def, l2Norm_def]
  congr 1
  exact integral_congr_ae (h.mono fun ω hω ↦ by dsimp only; rw [hω])

/-- `l2Norm` is invariant under negation. -/
@[simp]
theorem l2Norm_neg {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : Measure Ω) (X : Ω → E) :
    l2Norm P (fun ω ↦ -X ω) = l2Norm P X := by
  rw [l2Norm_def, l2Norm_def]
  simp_rw [norm_neg]

/-- Positive/absolute homogeneity of `l2Norm` under scalar multiplication. -/
theorem l2Norm_const_smul {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (c : ℝ) (X : Ω → E) :
    l2Norm P (fun ω ↦ c • X ω) = |c| * l2Norm P X := by
  rw [l2Norm_def, l2Norm_def]
  have heq : (fun ω ↦ ‖c • X ω‖ ^ 2) = fun ω ↦ c ^ 2 * ‖X ω‖ ^ 2 := by
    ext ω
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **Cauchy-Schwarz inequality in $L^2(P; E)$:**
`|∫ ⟪X, Y⟫ dP| ≤ l2Norm P X * l2Norm P Y`. -/
theorem abs_integral_inner_le_l2Norm_mul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |∫ ω, ⟪X ω, Y ω⟫ ∂P| ≤ l2Norm P X * l2Norm P Y := by
  let A : ℝ := ∫ ω, ‖X ω‖ ^ 2 ∂P
  let B : ℝ := ∫ ω, ⟪X ω, Y ω⟫ ∂P
  let C : ℝ := ∫ ω, ‖Y ω‖ ^ 2 ∂P
  have hA_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := hX.integrable_norm_pow (by norm_num)
  have hC_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY.integrable_norm_pow (by norm_num)
  have hB_int : Integrable (fun ω ↦ ⟪X ω, Y ω⟫) P := integrable_inner_of_memLp hX hY
  have hA_nn : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg ‖X ω‖
  have hC_nn : 0 ≤ C := integral_nonneg fun ω ↦ sq_nonneg ‖Y ω‖
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have hnn : 0 ≤ ∫ ω, ‖X ω - t • Y ω‖ ^ 2 ∂P :=
      integral_nonneg fun ω ↦ sq_nonneg ‖X ω - t • Y ω‖
    have hexp :
        (fun ω ↦ ‖X ω - t • Y ω‖ ^ 2) =
          fun ω ↦ (‖X ω‖ ^ 2 - 2 * t * ⟪X ω, Y ω⟫) + t ^ 2 * ‖Y ω‖ ^ 2 := by
      ext ω
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have h1 := integral_add (hA_int.sub (hB_int.const_mul (2 * t))) (hC_int.const_mul (t ^ 2))
    have h2 := integral_sub hA_int (hB_int.const_mul (2 * t))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    have heq_int :
        ∫ ω, ‖X ω - t • Y ω‖ ^ 2 ∂P = A - 2 * t * B + t ^ 2 * C := by
      rw [hexp, h1, h2, integral_const_mul, integral_const_mul]
    linarith
  have hsq : B ^ 2 ≤ A * C := by
    by_cases hC0 : C = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have ht := hquad ((A + 1) / (2 * B))
        rw [hC0, mul_zero, add_zero] at ht
        have halg : A - 2 * ((A + 1) / (2 * B)) * B = -1 := by
          field_simp
          ring
        linarith
      rw [hB0, hC0]
      norm_num
    · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      have ht := hquad (B / C)
      have halg : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp
        ring
      rw [halg] at ht
      have hdiv : B ^ 2 / C ≤ A := by linarith
      exact (div_le_iff₀ hC_pos).1 hdiv
  rw [l2Norm_def, l2Norm_def, ← Real.sqrt_mul hA_nn, ← Real.sqrt_sq_eq_abs B]
  exact Real.sqrt_le_sqrt hsq

/-- Upper half of Cauchy-Schwarz in $L^2(P; E)$:
`∫ ⟪X, Y⟫ dP ≤ l2Norm P X * l2Norm P Y`. -/
theorem integral_inner_le_l2Norm_mul {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    ∫ ω, ⟪X ω, Y ω⟫ ∂P ≤ l2Norm P X * l2Norm P Y :=
  (le_abs_self _).trans (abs_integral_inner_le_l2Norm_mul hX hY)

/-- Lower half of Cauchy-Schwarz in $L^2(P; E)$:
`-(l2Norm P X * l2Norm P Y) ≤ ∫ ⟪X, Y⟫ dP`. -/
theorem neg_l2Norm_mul_le_integral_inner {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    -(l2Norm P X * l2Norm P Y) ≤ ∫ ω, ⟪X ω, Y ω⟫ ∂P :=
  (abs_le.1 (abs_integral_inner_le_l2Norm_mul hX hY)).1

/-- Triangle (Minkowski) inequality for `l2Norm` on any normed group:
`l2Norm P (fun ω ↦ X ω + Y ω) ≤ l2Norm P X + l2Norm P Y`. -/
theorem l2Norm_add_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {X Y : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    l2Norm P (fun ω ↦ X ω + Y ω) ≤ l2Norm P X + l2Norm P Y := by
  let nX : Ω → ℝ := fun ω ↦ ‖X ω‖
  let nY : Ω → ℝ := fun ω ↦ ‖Y ω‖
  have hnX : MemLp nX 2 P := hX.norm
  have hnY : MemLp nY 2 P := hY.norm
  have hlnX : l2Norm P nX = l2Norm P X := by
    rw [l2Norm_def, l2Norm_def]
    simp_rw [nX, Real.norm_of_nonneg (norm_nonneg _)]
  have hlnY : l2Norm P nY = l2Norm P Y := by
    rw [l2Norm_def, l2Norm_def]
    simp_rw [nY, Real.norm_of_nonneg (norm_nonneg _)]
  have hcs : ∫ ω, nX ω * nY ω ∂P ≤ l2Norm P X * l2Norm P Y := by
    have hinner : (fun ω ↦ ⟪nX ω, nY ω⟫) = fun ω ↦ nX ω * nY ω := by
      ext ω
      simp [RCLike.inner_apply, mul_comm]
    have h := integral_inner_le_l2Norm_mul hnX hnY
    rwa [hinner, hlnX, hlnY] at h
  have hXY_sq : Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ 2) P :=
    (hX.add hY).integrable_norm_pow (by norm_num)
  have hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P := hX.integrable_norm_pow (by norm_num)
  have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY.integrable_norm_pow (by norm_num)
  have hnXY : Integrable (fun ω ↦ nX ω * nY ω) P := by
    have hinner : (fun ω ↦ ⟪nX ω, nY ω⟫) = fun ω ↦ nX ω * nY ω := by
      ext ω
      simp [RCLike.inner_apply, mul_comm]
    have h := integrable_inner_of_memLp hnX hnY
    rwa [hinner] at h
  have hmaj : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + 2 * (nX ω * nY ω) + ‖Y ω‖ ^ 2) P :=
    (hX_sq.add (hnXY.const_mul 2)).add hY_sq
  have hmono :
      ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂P ≤
        ∫ ω, (‖X ω‖ ^ 2 + 2 * (nX ω * nY ω) + ‖Y ω‖ ^ 2) ∂P := by
    refine integral_mono hXY_sq hmaj fun ω ↦ ?_
    have htr := pow_le_pow_left₀ (norm_nonneg (X ω + Y ω)) (norm_add_le (X ω) (Y ω)) 2
    have hsq : (‖X ω‖ + ‖Y ω‖) ^ 2 = ‖X ω‖ ^ 2 + 2 * (nX ω * nY ω) + ‖Y ω‖ ^ 2 := by
      dsimp only [nX, nY]
      ring
    linarith
  have h1 := integral_add (hX_sq.add (hnXY.const_mul 2)) hY_sq
  have h2 := integral_add hX_sq (hnXY.const_mul 2)
  dsimp only [Pi.add_apply] at h1 h2
  have hrhs :
      ∫ ω, (‖X ω‖ ^ 2 + 2 * (nX ω * nY ω) + ‖Y ω‖ ^ 2) ∂P =
        l2Norm P X ^ 2 + 2 * ∫ ω, nX ω * nY ω ∂P + l2Norm P Y ^ 2 := by
    rw [h1, h2, integral_const_mul, l2Norm_sq, l2Norm_sq]
  have hsq_le : l2Norm P (fun ω ↦ X ω + Y ω) ^ 2 ≤ (l2Norm P X + l2Norm P Y) ^ 2 := by
    calc l2Norm P (fun ω ↦ X ω + Y ω) ^ 2
        = ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂P := l2Norm_sq _ _
      _ ≤ l2Norm P X ^ 2 + 2 * ∫ ω, nX ω * nY ω ∂P + l2Norm P Y ^ 2 := by
          linarith [hmono, hrhs]
      _ ≤ l2Norm P X ^ 2 + 2 * (l2Norm P X * l2Norm P Y) + l2Norm P Y ^ 2 := by linarith
      _ = (l2Norm P X + l2Norm P Y) ^ 2 := by ring
  have hsum_nn : 0 ≤ l2Norm P X + l2Norm P Y := add_nonneg (l2Norm_nonneg _ _) (l2Norm_nonneg _ _)
  rw [← Real.sqrt_sq (l2Norm_nonneg P (fun ω ↦ X ω + Y ω)), ← Real.sqrt_sq hsum_nn]
  exact Real.sqrt_le_sqrt hsq_le

/-- Triangle inequality for differences in `l2Norm`:
`l2Norm P (fun ω ↦ X ω - Y ω) ≤ l2Norm P X + l2Norm P Y`. -/
theorem l2Norm_sub_le {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {X Y : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    l2Norm P (fun ω ↦ X ω - Y ω) ≤ l2Norm P X + l2Norm P Y := by
  have heq : (fun ω ↦ X ω - Y ω) = fun ω ↦ X ω + (-Y ω) := by
    ext ω
    exact sub_eq_add_neg _ _
  rw [heq, ← l2Norm_neg P Y]
  exact l2Norm_add_le hX hY.neg

/-- Finite-sum triangle inequality for `l2Norm`:
`l2Norm P (fun ω ↦ ∑ i ∈ S, f i ω) ≤ ∑ i ∈ S, l2Norm P (f i)`. -/
theorem l2Norm_sum_le {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (S : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ S, MemLp (f i) 2 P) :
    l2Norm P (fun ω ↦ ∑ i ∈ S, f i ω) ≤ ∑ i ∈ S, l2Norm P (f i) := by
  have hboth :
      MemLp (fun ω ↦ ∑ i ∈ S, f i ω) 2 P ∧
        l2Norm P (fun ω ↦ ∑ i ∈ S, f i ω) ≤ ∑ i ∈ S, l2Norm P (f i) := by
    induction S using Finset.cons_induction_on with
    | empty =>
      refine ⟨?_, ?_⟩
      · simp
      · simp
    | cons a s ha ih =>
      have hfa : MemLp (f a) 2 P := hf a (mem_cons_self a s)
      have ih' := ih fun i hi ↦ hf i (mem_cons_of_mem hi)
      have hsum : (fun ω ↦ ∑ i ∈ cons a s ha, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω
        exact sum_cons ha
      rw [hsum, sum_cons ha]
      refine ⟨hfa.add ih'.1, ?_⟩
      exact (l2Norm_add_le hfa ih'.1).trans (add_le_add le_rfl ih'.2)
  exact hboth.2

/-- $L^2$ Lipschitz contraction of `gradF` under `TauCeti.HasLipschitzGrad`:
`l2Norm P (fun ω ↦ gradF (X ω) - gradF (Y ω)) ≤ L * l2Norm P (fun ω ↦ X ω - Y ω)`. -/
theorem l2Norm_grad_sub_le_of_hasLipschitzGrad {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} {L : ℝ} {F : E → ℝ}
    {gradF : E → E} (hsmooth : TauCeti.HasLipschitzGrad L F gradF) {X Y : Ω → E}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    l2Norm P (fun ω ↦ gradF (X ω) - gradF (Y ω)) ≤ L * l2Norm P (fun ω ↦ X ω - Y ω) := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ gradF (X ω) - gradF (Y ω)) P :=
    (hsmooth.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable).sub
      (hsmooth.continuous_grad.comp_aestronglyMeasurable hY.aestronglyMeasurable)
  have hmaj : MemLp (fun ω ↦ L * ‖X ω - Y ω‖) 2 P := (hX.sub hY).norm.const_mul L
  have hdiff_mem : MemLp (fun ω ↦ gradF (X ω) - gradF (Y ω)) 2 P :=
    hmaj.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ hsmooth.lipschitz (X ω) (Y ω))
  have hdiff_sq : Integrable (fun ω ↦ ‖gradF (X ω) - gradF (Y ω)‖ ^ 2) P :=
    hdiff_mem.integrable_norm_pow (by norm_num)
  have hXY_sq : Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) P :=
    (hX.sub hY).integrable_norm_pow (by norm_num)
  have hmono :
      ∫ ω, ‖gradF (X ω) - gradF (Y ω)‖ ^ 2 ∂P ≤ ∫ ω, L ^ 2 * ‖X ω - Y ω‖ ^ 2 ∂P := by
    refine integral_mono hdiff_sq (hXY_sq.const_mul (L ^ 2)) fun ω ↦ ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hsmooth.lipschitz (X ω) (Y ω)) 2
    simpa [mul_pow] using h1
  rw [l2Norm_def, l2Norm_def]
  calc Real.sqrt (∫ ω, ‖gradF (X ω) - gradF (Y ω)‖ ^ 2 ∂P)
      ≤ Real.sqrt (∫ ω, L ^ 2 * ‖X ω - Y ω‖ ^ 2 ∂P) := Real.sqrt_le_sqrt hmono
    _ = Real.sqrt (L ^ 2 * ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) := by rw [integral_const_mul]
    _ = L * Real.sqrt (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) := by
        rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hsmooth.nonneg]

end L2Norm

/-! ### Finite Algebraic and Binomial Stability Inequalities -/

section StabilityInequalities

/-- Multiplicative Bernoulli bound `(1 + x)^r * (1 - r * x) ≤ 1` for `0 ≤ x` and `r : ℕ`. -/
theorem one_add_mul_pow_mul_one_sub_le_one {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    (1 + x) ^ r * (1 - (r : ℝ) * x) ≤ 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsq : 0 ≤ ((r : ℝ) + 1) * x ^ 2 := by positivity
    have hident :
        (1 + x) * (1 - ((r + 1 : ℕ) : ℝ) * x) =
          1 - (r : ℝ) * x - ((r : ℝ) + 1) * x ^ 2 := by
      push_cast
      ring
    have hstep : (1 + x) * (1 - ((r + 1 : ℕ) : ℝ) * x) ≤ 1 - (r : ℝ) * x := by
      linarith
    have hpow_nn : 0 ≤ (1 + x) ^ r := pow_nonneg (by linarith) r
    calc (1 + x) ^ (r + 1) * (1 - ((r + 1 : ℕ) : ℝ) * x)
        = (1 + x) ^ r * ((1 + x) * (1 - ((r + 1 : ℕ) : ℝ) * x)) := by ring
      _ ≤ (1 + x) ^ r * (1 - (r : ℝ) * x) := mul_le_mul_of_nonneg_left hstep hpow_nn
      _ ≤ 1 := ih

/-- Elementary Euler bound `(1 + c⁻¹) ^ c ≤ 3` for all `c : ℕ`. -/
theorem one_add_inv_pow_le_three (c : ℕ) : (1 + (c : ℝ)⁻¹) ^ c ≤ 3 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · norm_num
  · have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.2 hc
    have hbin :
        (1 + (c : ℝ)⁻¹) ^ c =
          1 + ∑ j ∈ range c, (c.choose (j + 1) : ℝ) * (c : ℝ)⁻¹ ^ (j + 1) := by
      rw [add_comm (1 : ℝ), add_pow, sum_range_succ']
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm]
    have hfac_ge : ∀ j : ℕ, (2 : ℕ) ^ j ≤ (j + 1).factorial := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih =>
        rw [Nat.factorial_succ, pow_succ]
        nlinarith
    have hterm :
        ∀ j ∈ range c,
          (c.choose (j + 1) : ℝ) * (c : ℝ)⁻¹ ^ (j + 1) ≤ (1 / 2 : ℝ) ^ j := by
      intro j _
      have hdesc : (j + 1).factorial * c.choose (j + 1) ≤ c ^ (j + 1) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow c (j + 1)
      have hdesc_r :
          ((j + 1).factorial : ℝ) * (c.choose (j + 1) : ℝ) ≤ (c : ℝ) ^ (j + 1) := by
        exact_mod_cast hdesc
      have hfac_r : (2 : ℝ) ^ j ≤ ((j + 1).factorial : ℝ) := by
        exact_mod_cast hfac_ge j
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have hfac_pos : (0 : ℝ) < ((j + 1).factorial : ℝ) := by positivity
      have hcpow_pos : (0 : ℝ) < (c : ℝ) ^ (j + 1) := by positivity
      have hchoose_le :
          (c.choose (j + 1) : ℝ) ≤ (c : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) :=
        (le_div_iff₀' hfac_pos).2 hdesc_r
      have h1 :
          (c.choose (j + 1) : ℝ) * (c : ℝ)⁻¹ ^ (j + 1) ≤ ((j + 1).factorial : ℝ)⁻¹ := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hcpow_pos]
        calc (c.choose (j + 1) : ℝ)
            ≤ (c : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ) := hchoose_le
          _ = ((j + 1).factorial : ℝ)⁻¹ * (c : ℝ) ^ (j + 1) := by
              rw [div_eq_inv_mul]
      have h2 : ((j + 1).factorial : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
        rw [one_div, inv_pow]
        exact inv_anti₀ h2j_pos hfac_r
      exact h1.trans h2
    have hsum_le :
        ∑ j ∈ range c, (c.choose (j + 1) : ℝ) * (c : ℝ)⁻¹ ^ (j + 1) ≤
          ∑ j ∈ range c, (1 / 2 : ℝ) ^ j :=
      sum_le_sum hterm
    have hgeom : ∑ j ∈ range c, (1 / 2 : ℝ) ^ j ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have halg : ((1 / 2 : ℝ) ^ c - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ c) := by ring
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ c := by positivity
      linarith
    linarith

/-- Geometric sum bound `∑_{m < c - 1} (1 + x)^m ≤ 2 * (c - 1)` for `1 ≤ c` and
`0 ≤ x ≤ c⁻¹`. -/
theorem sum_range_one_add_pow_le_two_mul {x : ℝ} {c : ℕ} (hc : 1 ≤ c) (hx0 : 0 ≤ x)
    (hx_le : x ≤ (c : ℝ)⁻¹) :
    ∑ m ∈ range (c - 1), (1 + x) ^ m ≤ 2 * ((c - 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hc with rfl | hc2
  · simp
  · have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
    have hmono :
        ∑ m ∈ range (c - 1), (1 + x) ^ m ≤ ∑ m ∈ range (c - 1), (1 + (c : ℝ)⁻¹) ^ m := by
      refine sum_le_sum fun m _ ↦ pow_le_pow_left₀ (by linarith) (by linarith) m
    have hne : 1 + (c : ℝ)⁻¹ ≠ 1 := by
      have hinv : 0 < (c : ℝ)⁻¹ := inv_pos.2 hc_pos
      linarith
    have hgeom :
        ∑ m ∈ range (c - 1), (1 + (c : ℝ)⁻¹) ^ m =
          (c : ℝ) * ((1 + (c : ℝ)⁻¹) ^ (c - 1) - 1) := by
      rw [geom_sum_eq hne]
      have hsub : 1 + (c : ℝ)⁻¹ - 1 = (c : ℝ)⁻¹ := by ring
      rw [hsub, div_inv_eq_mul, mul_comm]
    have h3 : (1 + (c : ℝ)⁻¹) ^ (c - 1) * (1 + (c : ℝ)⁻¹) ≤ 3 := by
      rw [← pow_succ, Nat.sub_add_cancel hc]
      exact one_add_inv_pow_le_three c
    have hpow_le : (1 + (c : ℝ)⁻¹) ^ (c - 1) ≤ 3 * (c : ℝ) / ((c : ℝ) + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have hmul : (1 + (c : ℝ)⁻¹) * (c : ℝ) = (c : ℝ) + 1 := by
        field_simp
      calc (1 + (c : ℝ)⁻¹) ^ (c - 1) * ((c : ℝ) + 1)
          = ((1 + (c : ℝ)⁻¹) ^ (c - 1) * (1 + (c : ℝ)⁻¹)) * (c : ℝ) := by
            rw [mul_assoc, hmul]
        _ ≤ 3 * (c : ℝ) := mul_le_mul_of_nonneg_right h3 hc_pos.le
    have hcast : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
      rw [Nat.cast_sub hc, Nat.cast_one]
    have hdiff_nn : 0 ≤ (c : ℝ) - 2 := by
      have hc2_r : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc2
      linarith
    have hbound :
        (c : ℝ) * ((1 + (c : ℝ)⁻¹) ^ (c - 1) - 1) ≤ 2 * ((c : ℝ) - 1) := by
      have h1 :
          (c : ℝ) * ((1 + (c : ℝ)⁻¹) ^ (c - 1) - 1) ≤
            (c : ℝ) * (3 * (c : ℝ) / ((c : ℝ) + 1) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hpow_le 1) hc_pos.le
      have hc1_pos : (0 : ℝ) < (c : ℝ) + 1 := by linarith
      have halg :
          2 * ((c : ℝ) - 1) - (c : ℝ) * (3 * (c : ℝ) / ((c : ℝ) + 1) - 1) =
            ((c : ℝ) - 2) / ((c : ℝ) + 1) := by
        field_simp
        ring
      have hfrac_nn : 0 ≤ ((c : ℝ) - 2) / ((c : ℝ) + 1) := div_nonneg hdiff_nn hc1_pos.le
      linarith
    rw [hcast]
    linarith

/-- Sharp finite geometric sum bound for `1 ≤ c` and `0 ≤ x ≤ c⁻¹`:
`1` for `c = 2`, `0` for `c = 1`, `c` for `c ∈ {3, 4}`, and `2 * (c - 1)` for `c ≥ 5`. -/
theorem sum_range_one_add_pow_le_sharp {x : ℝ} {c : ℕ} (hc : 1 ≤ c) (hx0 : 0 ≤ x)
    (hx_le : x ≤ (c : ℝ)⁻¹) :
    ∑ m ∈ range (c - 1), (1 + x) ^ m ≤
      if c ≤ 2 then ((c - 1 : ℕ) : ℝ) else if c ≤ 4 then (c : ℝ) else 2 * ((c - 1 : ℕ) : ℝ) := by
  by_cases hc2 : c ≤ 2
  · simp only [hc2, ↓reduceIte]
    rcases show c = 1 ∨ c = 2 by omega with rfl | rfl
    · simp
    · simp
  · by_cases hc4 : c ≤ 4
    · simp only [hc2, hc4, ↓reduceIte]
      have hmono :
          ∑ m ∈ range (c - 1), (1 + x) ^ m ≤ ∑ m ∈ range (c - 1), (1 + (c : ℝ)⁻¹) ^ m :=
        sum_le_sum fun m _ ↦ pow_le_pow_left₀ (by linarith) (by linarith) m
      refine hmono.trans ?_
      rcases show c = 3 ∨ c = 4 by omega with rfl | rfl
      · norm_num [sum_range_succ]
      · norm_num [sum_range_succ]
    · simp only [hc2, hc4, ↓reduceIte]
      exact sum_range_one_add_pow_le_two_mul hc hx0 hx_le

end StabilityInequalities

end Papers.arxiv_2607_20739
