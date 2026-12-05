module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Stochastic
   Indexing Primitives for Non-Deterministic Molecular Archives", arXiv:2601.20921,
   https://arxiv.org/abs/2601.20921. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2601_20921.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact HBF Moments and Refutations of Proposition 1 and Lemma 2

Computes the exact first and second moments of HBF match, non-match, and non-member scores under
the i.i.d. Rademacher random sign model of Faruk Alpay and Levent Sarioglu, *"Stochastic Indexing
Primitives for Non-Deterministic Molecular Archives"* (`arXiv:2601.20921`), and formally disproves
the erroneous moment and sub-Gaussian variance-proxy claims in **Proposition 1** (`prop:moments`,
`main.tex:338-345`) and **Lemma 2** (`lem:score_tail`, `main.tex:398-405`).

## Main results

- `integral_prod_rademacher_eq_one`, `integral_prod_rademacher_eq_zero`: general orthogonality
  identities for arbitrary finite monomials in mutually independent Rademacher variables.
- **Sound parts**: `nonmember_score_expectation_zero` and `nonmatch_score_expectation_zero`
  (`𝔼[S_{y'}(x_q)] = 0`).
- **Exact match expectations**: `match_score_expectation_literal_odd` (`ρ d / √n`),
  `match_score_expectation_literal_even` (`2 ρ d / √n`), and `match_score_expectation_rev`
  (`ρ d^2 / √n` under Plate's reversed correlation `circCorrRev`).
- **Exact `Θ(d^3)` second moments / variances**: `unnormalized_score_second_moment_ge`
  (`≥ n d^3`), `normalized_score_second_moment_ge` (`≥ ρ^2 d^3`), and
  `match_score_variance_normalized_ge` (`≥ ((n - 1) / n) ρ^2 d^3`).
- **Tail-to-second-moment bound**: `second_moment_le_four_mul_proxy` (`𝔼[X^2] ≤ 4 v` whenever
  `Pr(|X| ≥ t) ≤ 2 exp (-t^2 / (2 v))`) and `hbf_subgaussian_proxy_forces_trivial_margin_bound`.
- **Public disproofs**: `prop_moments_expectation_false`,
  `prop_moments_expectation_odd_false`, `prop_moments_match_variance_false`,
  `prop_moments_nonmatch_subgaussian_false`, `lem_score_tail_unnormalized_false`, and
  `lem_score_tail_normalized_false`, together with the standing-hypothesis non-vacuity witness
  `hbf_random_sign_model_nonvacuity`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Papers.arxiv_2601_20921

/-! ### Rademacher Monomial Orthogonality Engine -/

section RademacherMonomials

/-- Any finite product of Rademacher random variables has absolute value `1` almost everywhere. -/
theorem ae_abs_prod_rademacher_eq_one {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : α → Ω → ℝ} (hR : ∀ a, IsRademacher (Z a) P) {m : ℕ} (idx : Fin m → α) :
    ∀ᵐ ω ∂P, |∏ k : Fin m, Z (idx k) ω| = 1 := by
  have hall : ∀ᵐ ω ∂P, ∀ k : Fin m, Z (idx k) ω = 1 ∨ Z (idx k) ω = -1 :=
    ae_all_iff.mpr fun k ↦ (hR (idx k)).ae_eq_one_or_neg_one
  filter_upwards [hall] with ω hω
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rcases hω k with h1 | h1 <;> simp [h1]

/-- Any finite product of Rademacher random variables is integrable on a probability space. -/
theorem integrable_prod_rademacher {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : α → Ω → ℝ} (hR : ∀ a, IsRademacher (Z a) P)
    {m : ℕ} (idx : Fin m → α) :
    Integrable (fun ω ↦ ∏ k : Fin m, Z (idx k) ω) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∏ k : Fin m, Z (idx k) ω) P :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun k _ ↦
      (hR (idx k)).aemeasurable.aestronglyMeasurable
  refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas ?_
  filter_upwards [ae_abs_prod_rademacher_eq_one hR idx] with ω hω
  rw [Real.norm_eq_abs, hω]

private lemma integral_prod_rademacher_factor {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    {P : Measure Ω} {Z : α → Ω → ℝ}
    (hR : ∀ a, IsRademacher (Z a) P) (hI : iIndepFun Z P)
    {m : ℕ} (idx : Fin m → α) :
    ∫ ω, (∏ k : Fin m, Z (idx k) ω) ∂P =
      ∏ a : {x : α // x ∈ Finset.univ.image idx},
        if Even (Finset.univ.filter fun k : Fin m ↦ idx k = a.1).card then (1 : ℝ) else 0 := by
  let s : Finset α := Finset.univ.image idx
  have hgroup : ∀ ω : Ω, (∏ k : Fin m, Z (idx k) ω) =
      ∏ a : {x : α // x ∈ s},
        (Z a.1 ω) ^ (Finset.univ.filter fun k : Fin m ↦ idx k = a.1).card := by
    intro ω
    rw [← Finset.prod_fiberwise_of_maps_to (t := s) (g := idx)
      (fun k _ ↦ Finset.mem_image_of_mem idx (Finset.mem_univ k))]
    rw [← Finset.prod_coe_sort s]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hcongr : ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ idx k = a.1), Z (idx k) ω =
        ∏ _k ∈ Finset.univ.filter (fun k : Fin m ↦ idx k = a.1), Z a.1 ω :=
      Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    rw [hcongr, Finset.prod_const]
  simp_rw [hgroup]
  have hI_sub : iIndepFun (fun a : {x : α // x ∈ s} ↦ Z a.1) P :=
    hI.precomp Subtype.val_injective
  rw [hI_sub.integral_fun_prod_comp (fun a ↦ (hR a.1).aemeasurable)
    (fun a ↦ (continuous_pow _).aestronglyMeasurable)]
  exact Finset.prod_congr rfl fun a _ ↦ (hR a.1).integral_pow _

/-- Master orthogonality identity (even multiplicity case): if every index in a finite product of
mutually independent Rademacher variables appears with even multiplicity, its expectation is `1`.
-/
theorem integral_prod_rademacher_eq_one {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    {P : Measure Ω} {Z : α → Ω → ℝ}
    (hR : ∀ a, IsRademacher (Z a) P) (hI : iIndepFun Z P)
    {m : ℕ} (idx : Fin m → α)
    (heven : ∀ a : α, Even (Finset.univ.filter fun k : Fin m ↦ idx k = a).card) :
    ∫ ω, (∏ k : Fin m, Z (idx k) ω) ∂P = 1 := by
  rw [integral_prod_rademacher_factor hR hI idx]
  exact Finset.prod_eq_one fun a _ ↦ by simp [heven a.1]

/-- Master orthogonality identity (odd multiplicity case): if some index in a finite product of
mutually independent Rademacher variables appears with odd multiplicity, its expectation is `0`. -/
theorem integral_prod_rademacher_eq_zero {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    {P : Measure Ω} {Z : α → Ω → ℝ}
    (hR : ∀ a, IsRademacher (Z a) P) (hI : iIndepFun Z P)
    {m : ℕ} (idx : Fin m → α)
    {a₀ : α} (hodd : ¬ Even (Finset.univ.filter fun k : Fin m ↦ idx k = a₀).card) :
    ∫ ω, (∏ k : Fin m, Z (idx k) ω) ∂P = 0 := by
  rw [integral_prod_rademacher_factor hR hI idx]
  have ha₀_mem : a₀ ∈ Finset.univ.image idx := by
    by_contra hnot
    have hempty : (Finset.univ.filter fun k : Fin m ↦ idx k = a₀) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hEq
      exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hEq⟩)
    rw [hempty, Finset.card_empty] at hodd
    exact hodd Even.zero
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨a₀, ha₀_mem⟩) (by simp [hodd])

/-- Every finite monomial in mutually independent Rademacher variables has nonnegative expectation.
-/
theorem integral_prod_rademacher_nonneg {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : α → Ω → ℝ}
    (hR : ∀ a, IsRademacher (Z a) P) (hI : iIndepFun Z P)
    {m : ℕ} (idx : Fin m → α) :
    0 ≤ ∫ ω, (∏ k : Fin m, Z (idx k) ω) ∂P := by
  classical
  by_cases heven : ∀ a : α, Even (Finset.univ.filter fun k : Fin m ↦ idx k = a).card
  · rw [integral_prod_rademacher_eq_one hR hI idx heven]; norm_num
  · obtain ⟨a₀, ha₀⟩ := Classical.not_forall.mp heven
    rw [integral_prod_rademacher_eq_zero hR hI idx ha₀]

/-- If one factor in a 4-factor Rademacher product is distinct from the other three, the
expectation vanishes. -/
theorem integral_mul4_rademacher_eq_zero_of_unique {α Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : α → Ω → ℝ}
    (hR : ∀ a, IsRademacher (Z a) P) (hI : iIndepFun Z P)
    {a b c e : α} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) :
    ∫ ω, Z a ω * Z b ω * Z c ω * Z e ω ∂P = 0 := by
  classical
  have hfun : (fun ω ↦ Z a ω * Z b ω * Z c ω * Z e ω) =
      fun ω ↦ ∏ k : Fin 4, Z (![a, b, c, e] k) ω := by
    funext ω
    simp [Fin.prod_univ_four, mul_assoc]
  rw [hfun]
  refine integral_prod_rademacher_eq_zero hR hI ![a, b, c, e] (a₀ := a) ?_
  have h1 : (Finset.univ.filter fun k : Fin 4 ↦ ![a, b, c, e] k = a) = {0} := by
    ext k
    fin_cases k <;> simp [hab.symm, hac.symm, hae.symm]
  rw [h1, Finset.card_singleton]
  exact Nat.not_even_one

/-- If two indices `(a, b)` are disjoint from `(c, e)`, then `𝔼[Z a * Z b * Z c * Z e]` is `1`
iff `a = b ∧ c = e`, and `0` otherwise. -/
theorem integral_mul4_rademacher_disjoint {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω]
    {P : Measure Ω} {Z : α → Ω → ℝ}
    (hR : ∀ a, IsRademacher (Z a) P) (hI : iIndepFun Z P)
    {a b c e : α} (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) :
    ∫ ω, Z a ω * Z b ω * Z c ω * Z e ω ∂P = if a = b ∧ c = e then 1 else 0 := by
  have hfun : (fun ω ↦ Z a ω * Z b ω * Z c ω * Z e ω) =
      fun ω ↦ ∏ k : Fin 4, Z (![a, b, c, e] k) ω := by
    funext ω
    simp [Fin.prod_univ_four, mul_assoc]
  rw [hfun]
  by_cases h : a = b ∧ c = e
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    refine integral_prod_rademacher_eq_one hR hI ![a, a, c, c] fun x ↦ ?_
    by_cases hxa : a = x
    · subst hxa
      have hf : (Finset.univ.filter fun k : Fin 4 ↦ ![a, a, c, c] k = a) = {0, 1} := by
        ext k
        fin_cases k <;> simp [hac.symm]
      rw [hf, Finset.card_pair (by decide)]
      exact even_two
    · by_cases hxc : c = x
      · subst hxc
        have hf : (Finset.univ.filter fun k : Fin 4 ↦ ![a, a, c, c] k = c) = {2, 3} := by
          ext k
          fin_cases k <;> simp [hac]
        rw [hf, Finset.card_pair (by decide)]
        exact even_two
      · have hf : (Finset.univ.filter fun k : Fin 4 ↦ ![a, a, c, c] k = x) = ∅ := by
          ext k
          fin_cases k <;> simp [hxa, hxc]
        rw [hf, Finset.card_empty]
        exact Even.zero
  · simp only [h, ↓reduceIte]
    by_cases hab : a = b
    · have hce : c ≠ e := fun hce ↦ h ⟨hab, hce⟩
      refine integral_prod_rademacher_eq_zero hR hI ![a, b, c, e] (a₀ := c) ?_
      have hf : (Finset.univ.filter fun k : Fin 4 ↦ ![a, b, c, e] k = c) = {2} := by
        ext k
        fin_cases k <;> simp [hac, hbc, Ne.symm hce]
      rw [hf, Finset.card_singleton]
      exact Nat.not_even_one
    · refine integral_prod_rademacher_eq_zero hR hI ![a, b, c, e] (a₀ := a) ?_
      have hf : (Finset.univ.filter fun k : Fin 4 ↦ ![a, b, c, e] k = a) = {0} := by
        ext k
        fin_cases k <;> simp [Ne.symm hab, hac.symm, hae.symm]
      rw [hf, Finset.card_singleton]
      exact Nat.not_even_one

/-- Nonnegativity of any 8-factor Rademacher product expectation. -/
theorem integral_mul8_rademacher_nonneg {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : α → Ω → ℝ}
    (hR : ∀ a, IsRademacher (Z a) P) (hI : iIndepFun Z P)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : α) :
    0 ≤ ∫ ω, (Z a₁ ω * Z a₂ ω * Z a₃ ω * Z a₄ ω) *
      (Z b₁ ω * Z b₂ ω * Z b₃ ω * Z b₄ ω) ∂P := by
  have hfun : (fun ω ↦ (Z a₁ ω * Z a₂ ω * Z a₃ ω * Z a₄ ω) *
      (Z b₁ ω * Z b₂ ω * Z b₃ ω * Z b₄ ω)) =
      fun ω ↦ ∏ k : Fin 8, Z (![a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄] k) ω := by
    funext ω
    simp [Fin.prod_univ_eight, mul_assoc]
  rw [hfun]
  exact integral_prod_rademacher_nonneg hR hI _

/-- If the first index of an 8-factor Rademacher product differs from the other seven, its
expectation vanishes. -/
theorem integral_mul8_rademacher_eq_zero_of_unique {α Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : α → Ω → ℝ}
    (hR : ∀ a, IsRademacher (Z a) P) (hI : iIndepFun Z P)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : α}
    (h2 : a₁ ≠ a₂) (h3 : a₁ ≠ a₃) (h4 : a₁ ≠ a₄)
    (h5 : a₁ ≠ b₁) (h6 : a₁ ≠ b₂) (h7 : a₁ ≠ b₃) (h8 : a₁ ≠ b₄) :
    ∫ ω, (Z a₁ ω * Z a₂ ω * Z a₃ ω * Z a₄ ω) *
      (Z b₁ ω * Z b₂ ω * Z b₃ ω * Z b₄ ω) ∂P = 0 := by
  classical
  have hfun : (fun ω ↦ (Z a₁ ω * Z a₂ ω * Z a₃ ω * Z a₄ ω) *
      (Z b₁ ω * Z b₂ ω * Z b₃ ω * Z b₄ ω)) =
      fun ω ↦ ∏ k : Fin 8, Z (![a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄] k) ω := by
    funext ω
    simp [Fin.prod_univ_eight, mul_assoc]
  rw [hfun]
  refine integral_prod_rademacher_eq_zero hR hI ![a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄] (a₀ := a₁) ?_
  have hf : (Finset.univ.filter fun k : Fin 8 ↦
      ![a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄] k = a₁) = {0} := by
    ext k
    fin_cases k <;> simp [h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm]
  rw [hf, Finset.card_singleton]
  exact Nat.not_even_one

/-- Diagonal 8-factor product `(Z a * Z b * Z c * Z e)^2` has expectation `1`. -/
theorem integral_sq_mul4_rademacher {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : α → Ω → ℝ} (hR : ∀ a, IsRademacher (Z a) P)
    (a b c e : α) :
    ∫ ω, (Z a ω * Z b ω * Z c ω * Z e ω) ^ 2 ∂P = 1 := by
  have hae : (fun ω ↦ (Z a ω * Z b ω * Z c ω * Z e ω) ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(hR a).ae_sq_eq_one, (hR b).ae_sq_eq_one,
      (hR c).ae_sq_eq_one, (hR e).ae_sq_eq_one] with ω ha hb hc he
    calc
      (Z a ω * Z b ω * Z c ω * Z e ω) ^ 2
        = Z a ω ^ 2 * Z b ω ^ 2 * Z c ω ^ 2 * Z e ω ^ 2 := by ring
      _ = 1 := by rw [ha, hb, hc, he]; norm_num
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

end RademacherMonomials

/-! ### Exact HBF Score Expansions and Moment Identities -/

section ExactMoments

variable {Ω K Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ}

/-- Coordinate expansion of a single binding score `⟨(k * v) ⊛ kq, vy⟩` as a triple sum. -/
theorem score_circConv_eq_sum (k v kq vy : Fin d → ℝ) :
    score (circConv k v) kq vy =
      ∑ p : Fin d × Fin d × Fin d,
        k p.2.2 * kq (p.1 + p.2.1) * v (p.2.1 - p.2.2) * vy p.1 := by
  simp only [score_apply, vecInner_apply, circCorr_apply, circConv_apply,
    Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun r _ ↦ by ring

/-- Coordinate expansion of Plate's reversed-correlation single binding score
`⟨(k * v) ⊛_rev kq, vy⟩` as a triple sum. -/
theorem scoreRev_circConv_eq_sum (k v kq vy : Fin d → ℝ) :
    scoreRev (circConv k v) kq vy =
      ∑ p : Fin d × Fin d × Fin d,
        k p.2.2 * kq p.2.1 * v (p.1 + p.2.1 - p.2.2) * vy p.1 := by
  simp only [scoreRev_apply, vecInner_apply, circCorrRev_apply, circConv_apply,
    Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun r _ ↦ by ring

private lemma integrable_score_term {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) (xi xq : K) (yi y : Y) (p : Fin d × Fin d × Fin d) :
    Integrable (fun ω ↦ X (Sum.inl xi) ω p.2.2 * X (Sum.inl xq) ω (p.1 + p.2.1) *
      X (Sum.inr yi) ω (p.2.1 - p.2.2) * X (Sum.inr y) ω p.1) P := by
  have hfun : (fun ω ↦ X (Sum.inl xi) ω p.2.2 * X (Sum.inl xq) ω (p.1 + p.2.1) *
      X (Sum.inr yi) ω (p.2.1 - p.2.2) * X (Sum.inr y) ω p.1) =
      fun ω ↦ ∏ k : Fin 4,
        (fun q : (K ⊕ Y) × Fin d ↦ fun ω ↦ X q.1 ω q.2)
          (![((Sum.inl xi), p.2.2), ((Sum.inl xq), p.1 + p.2.1),
             ((Sum.inr yi), p.2.1 - p.2.2), ((Sum.inr y), p.1)] k) ω := by
    funext ω; simp [Fin.prod_univ_four, mul_assoc]
  rw [hfun]
  exact integrable_prod_rademacher (fun q : (K ⊕ Y) × Fin d ↦ hM.coord q.1 q.2) _

private lemma integrable_scoreRev_term {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) (xi xq : K) (yi y : Y) (p : Fin d × Fin d × Fin d) :
    Integrable (fun ω ↦ X (Sum.inl xi) ω p.2.2 * X (Sum.inl xq) ω p.2.1 *
      X (Sum.inr yi) ω (p.1 + p.2.1 - p.2.2) * X (Sum.inr y) ω p.1) P := by
  have hfun : (fun ω ↦ X (Sum.inl xi) ω p.2.2 * X (Sum.inl xq) ω p.2.1 *
      X (Sum.inr yi) ω (p.1 + p.2.1 - p.2.2) * X (Sum.inr y) ω p.1) =
      fun ω ↦ ∏ k : Fin 4,
        (fun q : (K ⊕ Y) × Fin d ↦ fun ω ↦ X q.1 ω q.2)
          (![((Sum.inl xi), p.2.2), ((Sum.inl xq), p.2.1),
             ((Sum.inr yi), p.1 + p.2.1 - p.2.2), ((Sum.inr y), p.1)] k) ω := by
    funext ω; simp [Fin.prod_univ_four, mul_assoc]
  rw [hfun]
  exact integrable_prod_rademacher (fun q : (K ⊕ Y) × Fin d ↦ hM.coord q.1 q.2) _

/-- Integrability of a single binding score under `IsRandomSignModel`. -/
theorem integrable_score_circConv {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) (xi xq : K) (yi y : Y) :
    Integrable (fun ω ↦ score (circConv (X (Sum.inl xi) ω) (X (Sum.inr yi) ω))
      (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) P := by
  simp_rw [score_circConv_eq_sum]
  exact integrable_finsetSum _ fun p _ ↦ integrable_score_term hM xi xq yi y p

/-- Integrability of Plate's reversed-correlation single binding score under `IsRandomSignModel`.
-/
theorem integrable_scoreRev_circConv {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) (xi xq : K) (yi y : Y) :
    Integrable (fun ω ↦ scoreRev (circConv (X (Sum.inl xi) ω) (X (Sum.inr yi) ω))
      (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) P := by
  simp_rw [scoreRev_circConv_eq_sum]
  exact integrable_finsetSum _ fun p _ ↦ integrable_scoreRev_term hM xi xq yi y p

/-- Integrability of the product of two single-binding scores under `IsRandomSignModel`. -/
theorem integrable_mul_score_circConv {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) (x₁ x₂ xq : K) (y₁ y₂ y : Y) :
    Integrable (fun ω ↦
      score (circConv (X (Sum.inl x₁) ω) (X (Sum.inr y₁) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω) *
      score (circConv (X (Sum.inl x₂) ω) (X (Sum.inr y₂) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω))
      P := by
  simp_rw [score_circConv_eq_sum, Finset.sum_mul_sum]
  refine integrable_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ ?_
  have hfun : (fun ω ↦
      (X (Sum.inl x₁) ω p.2.2 * X (Sum.inl xq) ω (p.1 + p.2.1) *
        X (Sum.inr y₁) ω (p.2.1 - p.2.2) * X (Sum.inr y) ω p.1) *
      (X (Sum.inl x₂) ω q.2.2 * X (Sum.inl xq) ω (q.1 + q.2.1) *
        X (Sum.inr y₂) ω (q.2.1 - q.2.2) * X (Sum.inr y) ω q.1)) =
      fun ω ↦ ∏ k : Fin 8,
        (fun idx : (K ⊕ Y) × Fin d ↦ fun ω ↦ X idx.1 ω idx.2)
          (![((Sum.inl x₁), p.2.2), ((Sum.inl xq), p.1 + p.2.1),
             ((Sum.inr y₁), p.2.1 - p.2.2), ((Sum.inr y), p.1),
             ((Sum.inl x₂), q.2.2), ((Sum.inl xq), q.1 + q.2.1),
             ((Sum.inr y₂), q.2.1 - q.2.2), ((Sum.inr y), q.1)] k) ω := by
    funext ω
    simp [Fin.prod_univ_eight, mul_assoc]
  rw [hfun]
  exact integrable_prod_rademacher (fun idx : (K ⊕ Y) × Fin d ↦ hM.coord idx.1 idx.2) _

/-- When `xi ≠ xq`, a single binding score has zero expectation. -/
theorem integral_score_circConv_ne_key {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {xi xq : K} (hne : xi ≠ xq) (yi y : Y) :
    ∫ ω, score (circConv (X (Sum.inl xi) ω) (X (Sum.inr yi) ω))
      (X (Sum.inl xq) ω) (X (Sum.inr y) ω) ∂P = 0 := by
  simp_rw [score_circConv_eq_sum]
  rw [integral_finsetSum _ fun p _ ↦ integrable_score_term hM xi xq yi y p]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  exact integral_mul4_rademacher_eq_zero_of_unique
    (Z := fun q : (K ⊕ Y) × Fin d ↦ fun ω ↦ X q.1 ω q.2)
    (fun q ↦ hM.coord q.1 q.2) hM.indep
    (a := (Sum.inl xi, p.2.2)) (b := (Sum.inl xq, p.1 + p.2.1))
    (c := (Sum.inr yi, p.2.1 - p.2.2)) (e := (Sum.inr y, p.1))
    (by simp [hne]) (by simp) (by simp)

/-- When `xi ≠ xq`, Plate's reversed-correlation single binding score also has zero expectation. -/
theorem integral_scoreRev_circConv_ne_key {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {xi xq : K} (hne : xi ≠ xq) (yi y : Y) :
    ∫ ω, scoreRev (circConv (X (Sum.inl xi) ω) (X (Sum.inr yi) ω))
      (X (Sum.inl xq) ω) (X (Sum.inr y) ω) ∂P = 0 := by
  simp_rw [scoreRev_circConv_eq_sum]
  rw [integral_finsetSum _ fun p _ ↦ integrable_scoreRev_term hM xi xq yi y p]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  exact integral_mul4_rademacher_eq_zero_of_unique
    (Z := fun q : (K ⊕ Y) × Fin d ↦ fun ω ↦ X q.1 ω q.2)
    (fun q ↦ hM.coord q.1 q.2) hM.indep
    (a := (Sum.inl xi, p.2.2)) (b := (Sum.inl xq, p.2.1))
    (c := (Sum.inr yi, p.1 + p.2.1 - p.2.2)) (e := (Sum.inr y, p.1))
    (by simp [hne]) (by simp) (by simp)

/-- When `yi ≠ y`, a single binding score has zero expectation (even if `xi = xq`). -/
theorem integral_score_circConv_ne_val {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) (xi xq : K) {yi y : Y} (hne : yi ≠ y) :
    ∫ ω, score (circConv (X (Sum.inl xi) ω) (X (Sum.inr yi) ω))
      (X (Sum.inl xq) ω) (X (Sum.inr y) ω) ∂P = 0 := by
  simp_rw [score_circConv_eq_sum]
  rw [integral_finsetSum _ fun p _ ↦ integrable_score_term hM xi xq yi y p]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hreord : (fun ω ↦ X (Sum.inl xi) ω p.2.2 * X (Sum.inl xq) ω (p.1 + p.2.1) *
      X (Sum.inr yi) ω (p.2.1 - p.2.2) * X (Sum.inr y) ω p.1) =
      fun ω ↦ X (Sum.inr y) ω p.1 * X (Sum.inr yi) ω (p.2.1 - p.2.2) *
        X (Sum.inl xi) ω p.2.2 * X (Sum.inl xq) ω (p.1 + p.2.1) := by
    funext ω; ring
  rw [hreord]
  exact integral_mul4_rademacher_eq_zero_of_unique
    (Z := fun q : (K ⊕ Y) × Fin d ↦ fun ω ↦ X q.1 ω q.2)
    (fun q ↦ hM.coord q.1 q.2) hM.indep
    (a := (Sum.inr y, p.1)) (b := (Sum.inr yi, p.2.1 - p.2.2))
    (c := (Sum.inl xi, p.2.2)) (e := (Sum.inl xq, p.1 + p.2.1))
    (by simp [hne.symm]) (by simp) (by simp)

/-- Exact expectation of a matched single binding under Definition 1's literal `circCorr`:
`𝔼[⟨(k * v) ⊛ k, v⟩] = d * |{t : Fin d | t + t = 0}|` (which equals `d` for odd `d` and `2 d`
for even `d`). -/
theorem integral_score_circConv_match_literal [NeZero d] {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) (x : K) (y : Y) :
    ∫ ω, score (circConv (X (Sum.inl x) ω) (X (Sum.inr y) ω))
      (X (Sum.inl x) ω) (X (Sum.inr y) ω) ∂P =
      (d : ℝ) * ((Finset.univ.filter fun t : Fin d ↦ t + t = 0).card : ℝ) := by
  classical
  simp_rw [score_circConv_eq_sum]
  rw [integral_finsetSum _ fun p _ ↦ integrable_score_term hM x x y y p]
  have hterm : ∀ p : Fin d × Fin d × Fin d,
      ∫ ω, X (Sum.inl x) ω p.2.2 * X (Sum.inl x) ω (p.1 + p.2.1) *
        X (Sum.inr y) ω (p.2.1 - p.2.2) * X (Sum.inr y) ω p.1 ∂P =
      if p.2.2 = p.1 + p.2.1 ∧ p.2.1 - p.2.2 = p.1 then 1 else 0 := by
    intro p
    have h := integral_mul4_rademacher_disjoint
      (Z := fun q : (K ⊕ Y) × Fin d ↦ fun ω ↦ X q.1 ω q.2)
      (fun q ↦ hM.coord q.1 q.2) hM.indep
      (a := (Sum.inl x, p.2.2)) (b := (Sum.inl x, p.1 + p.2.1))
      (c := (Sum.inr y, p.2.1 - p.2.2)) (e := (Sum.inr y, p.1))
      (by simp) (by simp) (by simp) (by simp)
    simpa using h
  simp_rw [hterm, Fintype.sum_prod_type]
  have hinner : ∀ t : Fin d,
      ∑ j : Fin d, ∑ r : Fin d, (if r = t + j ∧ j - r = t then (1 : ℝ) else 0) =
        if t + t = 0 then (d : ℝ) else 0 := by
    intro t
    have hcond : ∀ j r : Fin d, (r = t + j ∧ j - r = t) ↔ (r = t + j ∧ t + t = 0) := by
      intro j r
      constructor
      · rintro ⟨rfl, h2⟩
        refine ⟨rfl, ?_⟩
        have h3 : j - (t + j) = -t := by abel
        rw [h3] at h2
        calc
          t + t = (-t) + t := by rw [h2]
          _ = 0 := neg_add_cancel t
      · rintro ⟨rfl, h2⟩
        refine ⟨rfl, ?_⟩
        have h3 : j - (t + j) = -t := by abel
        rw [h3]
        exact eq_neg_of_add_eq_zero_left h2 |>.symm
    simp_rw [hcond]
    by_cases ht : t + t = 0
    · simp [ht]
    · simp [ht]
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Exact expectation of a matched single binding under Plate's reversed correlation `circCorrRev`:
`𝔼[⟨(k * v) ⊛_rev k, v⟩] = d^2`. -/
theorem integral_scoreRev_circConv_match [NeZero d] {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) (x : K) (y : Y) :
    ∫ ω, scoreRev (circConv (X (Sum.inl x) ω) (X (Sum.inr y) ω))
      (X (Sum.inl x) ω) (X (Sum.inr y) ω) ∂P = (d : ℝ) ^ 2 := by
  classical
  simp_rw [scoreRev_circConv_eq_sum]
  rw [integral_finsetSum _ fun p _ ↦ integrable_scoreRev_term hM x x y y p]
  have hterm : ∀ p : Fin d × Fin d × Fin d,
      ∫ ω, X (Sum.inl x) ω p.2.2 * X (Sum.inl x) ω p.2.1 *
        X (Sum.inr y) ω (p.1 + p.2.1 - p.2.2) * X (Sum.inr y) ω p.1 ∂P =
      if p.2.2 = p.2.1 ∧ p.1 + p.2.1 - p.2.2 = p.1 then 1 else 0 := by
    intro p
    have h := integral_mul4_rademacher_disjoint
      (Z := fun q : (K ⊕ Y) × Fin d ↦ fun ω ↦ X q.1 ω q.2)
      (fun q ↦ hM.coord q.1 q.2) hM.indep
      (a := (Sum.inl x, p.2.2)) (b := (Sum.inl x, p.2.1))
      (c := (Sum.inr y, p.1 + p.2.1 - p.2.2)) (e := (Sum.inr y, p.1))
      (by simp) (by simp) (by simp) (by simp)
    simpa using h
  simp_rw [hterm, Fintype.sum_prod_type]
  have hcond : ∀ t j r : Fin d, (r = j ∧ t + j - r = t) ↔ r = j := fun t j r ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]; abel⟩⟩
  simp_rw [hcond]
  simp [sq]

private lemma card_two_add_eq_zero_odd {d : ℕ} [NeZero d] (hodd : Odd d) :
    (Finset.univ.filter fun t : Fin d ↦ t + t = 0).card = 1 := by
  have hset : (Finset.univ.filter fun t : Fin d ↦ t + t = 0) = {0} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ht
      have hval : (t.val + t.val) % d = 0 := by
        have h1 : (t + t).val = (0 : Fin d).val := congrArg Fin.val ht
        simpa [Fin.val_add] using h1
      have hdvd : d ∣ 2 * t.val := by
        rw [two_mul]
        exact Nat.dvd_of_mod_eq_zero hval
      have hcop : Nat.Coprime d 2 := by
        rcases hodd with ⟨m, rfl⟩
        exact Nat.coprime_two_right.mpr ⟨m, rfl⟩
      have hdvd_t : d ∣ t.val := hcop.dvd_of_dvd_mul_left hdvd
      have ht0 : t.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_t t.isLt
      exact Fin.ext ht0
    · rintro rfl
      simp
  rw [hset, Finset.card_singleton]

private lemma card_two_add_eq_zero_even {d : ℕ} [NeZero d] (heven : Even d) :
    (Finset.univ.filter fun t : Fin d ↦ t + t = 0).card = 2 := by
  rcases heven with ⟨m, hm⟩
  have hm_pos : 0 < m := by
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    omega
  let half : Fin d := ⟨m, by omega⟩
  have hhalf_ne : half ≠ 0 := by
    intro h
    have hv : m = 0 := congrArg Fin.val h
    omega
  have hset : (Finset.univ.filter fun t : Fin d ↦ t + t = 0) = {0, half} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro ht
      have hval : (t.val + t.val) % d = 0 := by
        have h1 : (t + t).val = (0 : Fin d).val := congrArg Fin.val ht
        simpa [Fin.val_add] using h1
      have hlt : t.val < d := t.isLt
      have hcases : t.val + t.val = 0 ∨ t.val + t.val = d := by
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hval
        have hq_lt : q < 2 := by nlinarith
        interval_cases q
        · left; linarith
        · right; linarith
      rcases hcases with h0 | hd_eq
      · left; exact Fin.ext (by change t.val = 0; omega)
      · right; exact Fin.ext (by change t.val = m; omega)
    · rintro (rfl | rfl)
      · simp
      · apply Fin.ext
        simp only [Fin.val_add, half, Fin.val_zero]
        rw [← hm, Nat.mod_self]
  rw [hset, Finset.card_pair hhalf_ne.symm]

/-- **Sound part of Lemma 2 & Proposition 1**: for any non-member query `xq` (`∀ i, keys i ≠ xq`)
and any candidate value `y`, both the unnormalized and normalized HBF scores are mean-zero. -/
theorem nonmember_score_expectation_zero {n : ℕ} {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {keys : Fin n → K} (vals : Fin n → Y)
    {xq : K} (hnon : ∀ i : Fin n, keys i ≠ xq) (y : Y) (ρ : ℝ) :
    (∫ ω, score (unnormalizedMemory (fun i ↦ X (Sum.inl (keys i)) ω)
        (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω) ∂P = 0) ∧
    (∫ ω, score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
        (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω) ∂P = 0) := by
  have hun : ∫ ω, score (unnormalizedMemory (fun i ↦ X (Sum.inl (keys i)) ω)
      (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω) ∂P = 0 := by
    simp_rw [score_unnormalizedMemory]
    rw [integral_finsetSum _ fun i _ ↦ integrable_score_circConv hM (keys i) xq (vals i) y]
    exact Finset.sum_eq_zero fun i _ ↦ integral_score_circConv_ne_key hM (hnon i) (vals i) y
  refine ⟨hun, ?_⟩
  simp_rw [score_normalizedMemory]
  rw [integral_const_mul, hun, mul_zero]

/-- **Sound part of Proposition 1 (`prop:moments`, `main.tex:344`)**: for a stored query
`xq = keys q` (with distinct stored keys) and any non-matching label `y' ≠ vals q`,
`𝔼[S_{y'}(x_q)] = 0`. -/
theorem nonmatch_score_expectation_zero {n : ℕ} {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {keys : Fin n → K} (hinj : Function.Injective keys)
    (vals : Fin n → Y) (q : Fin n) {y' : Y} (hne : y' ≠ vals q) (ρ : ℝ) :
    ∫ ω, score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
      (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys q)) ω) (X (Sum.inr y') ω) ∂P = 0 := by
  simp_rw [score_normalizedMemory, score_unnormalizedMemory]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_score_circConv hM (keys i) (keys q) (vals i) y']
  have hsum : ∑ i : Fin n, ∫ ω, score (circConv (X (Sum.inl (keys i)) ω)
      (X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys q)) ω) (X (Sum.inr y') ω) ∂P = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hiq : i = q
    · subst hiq
      exact integral_score_circConv_ne_val hM (keys i) (keys i) hne.symm
    · exact integral_score_circConv_ne_key hM (fun h ↦ hiq (hinj h)) (vals i) y'
  rw [hsum, mul_zero]

/-- Exact true-match score expectation under literal `circCorr` for **odd** `d`:
`𝔼[S_y(x_q)] = ρ * d / √n` (compare Proposition 1's claim `ρ * d`, `main.tex:342`). -/
theorem match_score_expectation_literal_odd [NeZero d] {n : ℕ} {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {keys : Fin n → K} (hinj : Function.Injective keys)
    (vals : Fin n → Y) (q : Fin n) (ρ : ℝ) (hodd : Odd d) :
    ∫ ω, score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
      (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys q)) ω) (X (Sum.inr (vals q)) ω) ∂P =
      ρ * (d : ℝ) / Real.sqrt n := by
  simp_rw [score_normalizedMemory, score_unnormalizedMemory]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_score_circConv hM (keys i) (keys q) (vals i) (vals q)]
  have hsum : ∑ i : Fin n, ∫ ω, score (circConv (X (Sum.inl (keys i)) ω)
      (X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys q)) ω) (X (Sum.inr (vals q)) ω) ∂P = (d : ℝ) := by
    rw [Finset.sum_eq_single q]
    · rw [integral_score_circConv_match_literal hM, card_two_add_eq_zero_odd hodd]
      simp
    · intro i _ hiq
      exact integral_score_circConv_ne_key hM (fun h ↦ hiq (hinj h)) (vals i) (vals q)
    · intro hq; exact absurd (Finset.mem_univ q) hq
  rw [hsum]
  ring

/-- Exact true-match score expectation under literal `circCorr` for **even** `d`:
`𝔼[S_y(x_q)] = 2 * ρ * d / √n` (compare Proposition 1's claim `ρ * d`, `main.tex:342`). -/
theorem match_score_expectation_literal_even [NeZero d] {n : ℕ} {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {keys : Fin n → K} (hinj : Function.Injective keys)
    (vals : Fin n → Y) (q : Fin n) (ρ : ℝ) (heven : Even d) :
    ∫ ω, score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
      (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys q)) ω) (X (Sum.inr (vals q)) ω) ∂P =
      2 * ρ * (d : ℝ) / Real.sqrt n := by
  simp_rw [score_normalizedMemory, score_unnormalizedMemory]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_score_circConv hM (keys i) (keys q) (vals i) (vals q)]
  have hsum : ∑ i : Fin n, ∫ ω, score (circConv (X (Sum.inl (keys i)) ω)
      (X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys q)) ω) (X (Sum.inr (vals q)) ω) ∂P =
      2 * (d : ℝ) := by
    rw [Finset.sum_eq_single q]
    · rw [integral_score_circConv_match_literal hM, card_two_add_eq_zero_even heven]
      push_cast
      ring
    · intro i _ hiq
      exact integral_score_circConv_ne_key hM (fun h ↦ hiq (hinj h)) (vals i) (vals q)
    · intro hq; exact absurd (Finset.mem_univ q) hq
  rw [hsum]
  ring

/-- Exact true-match score expectation under Plate's reversed correlation `circCorrRev`:
`𝔼[S_y^rev(x_q)] = ρ * d^2 / √n` (also refuting `ρ * d` for `d ≥ 2, n = 1`). -/
theorem match_score_expectation_rev [NeZero d] {n : ℕ} {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {keys : Fin n → K} (hinj : Function.Injective keys)
    (vals : Fin n → Y) (q : Fin n) (ρ : ℝ) :
    ∫ ω, scoreRev (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
      (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys q)) ω) (X (Sum.inr (vals q)) ω) ∂P =
      ρ * (d : ℝ) ^ 2 / Real.sqrt n := by
  simp_rw [scoreRev_normalizedMemory, scoreRev_unnormalizedMemory]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
    integrable_scoreRev_circConv hM (keys i) (keys q) (vals i) (vals q)]
  have hsum : ∑ i : Fin n, ∫ ω, scoreRev (circConv (X (Sum.inl (keys i)) ω)
      (X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys q)) ω) (X (Sum.inr (vals q)) ω) ∂P =
      (d : ℝ) ^ 2 := by
    rw [Finset.sum_eq_single q]
    · exact integral_scoreRev_circConv_match hM (keys q) (vals q)
    · intro i _ hiq
      exact integral_scoreRev_circConv_ne_key hM (fun h ↦ hiq (hinj h)) (vals i) (vals q)
    · intro hq; exact absurd (Finset.mem_univ q) hq
  rw [hsum]
  ring

/-- Universal `d^3` second-moment lower bound for any single-binding HBF score. -/
theorem integral_sq_score_circConv_ge {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) (xi xq : K) (yi y : Y) :
    (d : ℝ) ^ 3 ≤ ∫ ω, (score (circConv (X (Sum.inl xi) ω) (X (Sum.inr yi) ω))
      (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) ^ 2 ∂P := by
  let f : Fin d × Fin d × Fin d → Ω → ℝ := fun p ω ↦
    X (Sum.inl xi) ω p.2.2 * X (Sum.inl xq) ω (p.1 + p.2.1) *
      X (Sum.inr yi) ω (p.2.1 - p.2.2) * X (Sum.inr y) ω p.1
  let Z : (K ⊕ Y) × Fin d → Ω → ℝ := fun idx ω ↦ X idx.1 ω idx.2
  have hZR : ∀ idx, IsRademacher (Z idx) P := fun idx ↦ hM.coord idx.1 idx.2
  have hf_int : ∀ p q : Fin d × Fin d × Fin d, Integrable (fun ω ↦ f p ω * f q ω) P := by
    intro p q
    have hfun : (fun ω ↦ f p ω * f q ω) =
        fun ω ↦ ∏ k : Fin 8,
          Z (![((Sum.inl xi), p.2.2), ((Sum.inl xq), p.1 + p.2.1),
               ((Sum.inr yi), p.2.1 - p.2.2), ((Sum.inr y), p.1),
               ((Sum.inl xi), q.2.2), ((Sum.inl xq), q.1 + q.2.1),
               ((Sum.inr yi), q.2.1 - q.2.2), ((Sum.inr y), q.1)] k) ω := by
      funext ω; simp [f, Z, Fin.prod_univ_eight, mul_assoc]
    rw [hfun]
    exact integrable_prod_rademacher hZR _
  have hsq : ∀ ω, (score (circConv (X (Sum.inl xi) ω) (X (Sum.inr yi) ω))
      (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) ^ 2 =
      ∑ p : Fin d × Fin d × Fin d, ∑ q : Fin d × Fin d × Fin d, f p ω * f q ω := by
    intro ω
    rw [score_circConv_eq_sum, sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hf_int p q]
  rw [Finset.sum_congr rfl fun p _ ↦ integral_finsetSum _ fun q _ ↦ hf_int p q]
  have hdiag : ∀ p : Fin d × Fin d × Fin d,
      (1 : ℝ) ≤ ∑ q : Fin d × Fin d × Fin d, ∫ ω, f p ω * f q ω ∂P := by
    intro p
    have h1 : (1 : ℝ) = ∫ ω, f p ω * f p ω ∂P := by
      simp_rw [← sq]
      exact (integral_sq_mul4_rademacher hZR
        (Sum.inl xi, p.2.2) (Sum.inl xq, p.1 + p.2.1)
        (Sum.inr yi, p.2.1 - p.2.2) (Sum.inr y, p.1)).symm
    rw [h1]
    exact Finset.single_le_sum (fun q _ ↦ integral_mul8_rademacher_nonneg hZR hM.indep
      (Sum.inl xi, p.2.2) (Sum.inl xq, p.1 + p.2.1)
      (Sum.inr yi, p.2.1 - p.2.2) (Sum.inr y, p.1)
      (Sum.inl xi, q.2.2) (Sum.inl xq, q.1 + q.2.1)
      (Sum.inr yi, q.2.1 - q.2.2) (Sum.inr y, q.1)) (Finset.mem_univ p)
  calc
    (d : ℝ) ^ 3 = ∑ _p : Fin d × Fin d × Fin d, (1 : ℝ) := by
      simp [pow_three]
    _ ≤ ∑ p : Fin d × Fin d × Fin d, ∑ q : Fin d × Fin d × Fin d, ∫ ω, f p ω * f q ω ∂P :=
      Finset.sum_le_sum fun p _ ↦ hdiag p

/-- Cross-term orthogonality: if `x₁ ≠ x₂` and `x₁ ≠ xq`, two single-binding scores are
orthogonal in `L^2(P)`. -/
theorem integral_mul_score_circConv_eq_zero {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {x₁ x₂ xq : K} (h12 : x₁ ≠ x₂) (h1q : x₁ ≠ xq)
    (y₁ y₂ y : Y) :
    ∫ ω,
      score (circConv (X (Sum.inl x₁) ω) (X (Sum.inr y₁) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω) *
      score (circConv (X (Sum.inl x₂) ω) (X (Sum.inr y₂) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)
      ∂P = 0 := by
  let Z : (K ⊕ Y) × Fin d → Ω → ℝ := fun idx ω ↦ X idx.1 ω idx.2
  have hZR : ∀ idx, IsRademacher (Z idx) P := fun idx ↦ hM.coord idx.1 idx.2
  have hterm_int : ∀ p q : Fin d × Fin d × Fin d,
      Integrable (fun ω ↦
        (X (Sum.inl x₁) ω p.2.2 * X (Sum.inl xq) ω (p.1 + p.2.1) *
          X (Sum.inr y₁) ω (p.2.1 - p.2.2) * X (Sum.inr y) ω p.1) *
        (X (Sum.inl x₂) ω q.2.2 * X (Sum.inl xq) ω (q.1 + q.2.1) *
          X (Sum.inr y₂) ω (q.2.1 - q.2.2) * X (Sum.inr y) ω q.1)) P := by
    intro p q
    have hfun : (fun ω ↦
        (X (Sum.inl x₁) ω p.2.2 * X (Sum.inl xq) ω (p.1 + p.2.1) *
          X (Sum.inr y₁) ω (p.2.1 - p.2.2) * X (Sum.inr y) ω p.1) *
        (X (Sum.inl x₂) ω q.2.2 * X (Sum.inl xq) ω (q.1 + q.2.1) *
          X (Sum.inr y₂) ω (q.2.1 - q.2.2) * X (Sum.inr y) ω q.1)) =
        fun ω ↦ ∏ k : Fin 8,
          Z (![((Sum.inl x₁), p.2.2), ((Sum.inl xq), p.1 + p.2.1),
               ((Sum.inr y₁), p.2.1 - p.2.2), ((Sum.inr y), p.1),
               ((Sum.inl x₂), q.2.2), ((Sum.inl xq), q.1 + q.2.1),
               ((Sum.inr y₂), q.2.1 - q.2.2), ((Sum.inr y), q.1)] k) ω := by
      funext ω; simp [Z, Fin.prod_univ_eight, mul_assoc]
    rw [hfun]
    exact integrable_prod_rademacher hZR _
  simp_rw [score_circConv_eq_sum, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hterm_int p q]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hterm_int p q]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  exact integral_mul8_rademacher_eq_zero_of_unique hZR hM.indep
    (a₁ := (Sum.inl x₁, p.2.2)) (a₂ := (Sum.inl xq, p.1 + p.2.1))
    (a₃ := (Sum.inr y₁, p.2.1 - p.2.2)) (a₄ := (Sum.inr y, p.1))
    (b₁ := (Sum.inl x₂, q.2.2)) (b₂ := (Sum.inl xq, q.1 + q.2.1))
    (b₃ := (Sum.inr y₂, q.2.1 - q.2.2)) (b₄ := (Sum.inr y, q.1))
    (by simp [h1q]) (by simp) (by simp) (by simp [h12])
    (by simp [h1q]) (by simp) (by simp)

/-- **Universal `n * d^3` second-moment lower bound** for the unnormalized HBF score on any query
`xq` (member or non-member) with injective stored keys `keys`. -/
theorem unnormalized_score_second_moment_ge {n : ℕ} {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {keys : Fin n → K} (hinj : Function.Injective keys)
    (vals : Fin n → Y) (xq : K) (y : Y) :
    (n : ℝ) * (d : ℝ) ^ 3 ≤
      ∫ ω, (score (unnormalizedMemory (fun i ↦ X (Sum.inl (keys i)) ω)
        (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) ^ 2 ∂P := by
  let T : Fin n → Ω → ℝ := fun i ω ↦
    score (circConv (X (Sum.inl (keys i)) ω) (X (Sum.inr (vals i)) ω))
      (X (Sum.inl xq) ω) (X (Sum.inr y) ω)
  have hsq : ∀ ω, (score (unnormalizedMemory (fun i ↦ X (Sum.inl (keys i)) ω)
      (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, T i ω * T j ω := by
    intro ω
    rw [score_unnormalizedMemory, sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_mul_score_circConv hM (keys i) (keys j) xq (vals i) (vals j) y]
  rw [Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
    integrable_mul_score_circConv hM (keys i) (keys j) xq (vals i) (vals j) y]
  have hcross : ∀ i j : Fin n, i ≠ j → ∫ ω, T i ω * T j ω ∂P = 0 := by
    intro i j hij
    have hkne : keys i ≠ keys j := fun h ↦ hij (hinj h)
    by_cases hiq : keys i = xq
    · have hjq : keys j ≠ xq := by rw [← hiq]; exact hkne.symm
      have hcomm : (fun ω ↦ T i ω * T j ω) = fun ω ↦ T j ω * T i ω := by funext ω; ring
      rw [hcomm]
      exact integral_mul_score_circConv_eq_zero hM hkne.symm hjq (vals j) (vals i) y
    · exact integral_mul_score_circConv_eq_zero hM hkne hiq (vals i) (vals j) y
  have hdiag : ∀ i : Fin n, (∑ j : Fin n, ∫ ω, T i ω * T j ω ∂P) = ∫ ω, (T i ω) ^ 2 ∂P := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp_rw [sq]
    · intro j _ hji; exact hcross i j hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag i]
  calc
    (n : ℝ) * (d : ℝ) ^ 3 = ∑ _i : Fin n, (d : ℝ) ^ 3 := by simp
    _ ≤ ∑ i : Fin n, ∫ ω, (T i ω) ^ 2 ∂P :=
      Finset.sum_le_sum fun i _ ↦ integral_sq_score_circConv_ge hM (keys i) xq (vals i) y

/-- **Universal `ρ^2 * d^3` second-moment lower bound** for the normalized HBF score (`n ≥ 1`). -/
theorem normalized_score_second_moment_ge {n : ℕ} (hn : 0 < n) {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {keys : Fin n → K} (hinj : Function.Injective keys)
    (vals : Fin n → Y) (xq : K) (y : Y) (ρ : ℝ) :
    ρ ^ 2 * (d : ℝ) ^ 3 ≤
      ∫ ω, (score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
        (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) ^ 2 ∂P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : ∀ ω, (score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
      (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) ^ 2 =
      (ρ ^ 2 / (n : ℝ)) *
        (score (unnormalizedMemory (fun i ↦ X (Sum.inl (keys i)) ω)
          (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) ^ 2 := by
    intro ω
    rw [score_normalizedMemory, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [hsq]
  rw [integral_const_mul]
  have hun := unnormalized_score_second_moment_ge hM hinj vals xq y
  calc
    ρ ^ 2 * (d : ℝ) ^ 3 = (ρ ^ 2 / (n : ℝ)) * ((n : ℝ) * (d : ℝ) ^ 3) := by
      field_simp [hn_pos.ne']
    _ ≤ (ρ ^ 2 / (n : ℝ)) * ∫ ω, (score (unnormalizedMemory _ _) _ _) ^ 2 ∂P :=
      mul_le_mul_of_nonneg_left hun (by positivity)

/-- **Variance lower bound for the true-match HBF score**: for `n ≥ 1` distinct stored keys,
`Var[S_y(x_q); P] ≥ ((n - 1) / n) * ρ^2 * d^3`, growing as `Θ(d^3)` for every `n ≥ 2` and
contradicting Proposition 1's claim `O(d^2 / n) + O(d)` (`main.tex:342`). -/
theorem match_score_variance_normalized_ge {n : ℕ} (hn : 0 < n) {X : K ⊕ Y → Ω → Fin d → ℝ}
    (hM : IsRandomSignModel X P) {keys : Fin n → K} (hinj : Function.Injective keys)
    (vals : Fin n → Y) (q : Fin n) (ρ : ℝ) :
    (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ρ ^ 2 * (d : ℝ) ^ 3 ≤
      ∫ ω, (score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
          (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys q)) ω) (X (Sum.inr (vals q)) ω) -
        ∫ ω', score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω')
          (fun i ↦ X (Sum.inr (vals i)) ω')) (X (Sum.inl (keys q)) ω')
          (X (Sum.inr (vals q)) ω') ∂P) ^ 2 ∂P := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let T : Fin n → Ω → ℝ := fun i ω ↦
    score (circConv (X (Sum.inl (keys i)) ω) (X (Sum.inr (vals i)) ω))
      (X (Sum.inl (keys q)) ω) (X (Sum.inr (vals q)) ω)
  let c : ℝ := ρ / Real.sqrt n
  let μq : ℝ := ∫ ω', T q ω' ∂P
  have hS_eq : ∀ ω, score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
      (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys q)) ω) (X (Sum.inr (vals q)) ω) =
      c * ∑ i : Fin n, T i ω := by
    intro ω
    rw [score_normalizedMemory, score_unnormalizedMemory]
  have hmean : ∫ ω', score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω')
      (fun i ↦ X (Sum.inr (vals i)) ω')) (X (Sum.inl (keys q)) ω')
      (X (Sum.inr (vals q)) ω') ∂P = c * μq := by
    simp_rw [hS_eq]
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_score_circConv hM (keys i) (keys q) (vals i) (vals q)]
    congr 1
    rw [Finset.sum_eq_single q]
    · intro i _ hiq
      exact integral_score_circConv_ne_key hM (fun h ↦ hiq (hinj h)) (vals i) (vals q)
    · intro hq; exact absurd (Finset.mem_univ q) hq
  simp_rw [hmean, hS_eq]
  let R : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.univ.erase q, T i ω
  have hsplit : ∀ ω, c * (∑ i : Fin n, T i ω) - c * μq = c * ((T q ω - μq) + R ω) := by
    intro ω
    have hsum : ∑ i : Fin n, T i ω = T q ω + R ω :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ T i ω) (Finset.mem_univ q)).symm
    rw [hsum]
    ring
  simp_rw [hsplit, mul_pow]
  rw [integral_const_mul]
  have hcsq : c ^ 2 = ρ ^ 2 / (n : ℝ) := by
    simp only [c, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hcross_R : ∫ ω, (T q ω - μq) * R ω ∂P = 0 := by
    have hexp : ∀ ω, (T q ω - μq) * R ω =
        ∑ i ∈ Finset.univ.erase q, (T q ω * T i ω - μq * T i ω) := by
      intro ω
      simp only [R, Finset.mul_sum, sub_mul]
    have hint_sub : ∀ i : Fin n, Integrable (fun ω ↦ T q ω * T i ω - μq * T i ω) P := fun i ↦
      (integrable_mul_score_circConv hM (keys q) (keys i) (keys q) (vals q) (vals i) (vals q)).sub
        ((integrable_score_circConv hM (keys i) (keys q) (vals i) (vals q)).const_mul μq)
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ hint_sub i]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
    have hkne : keys i ≠ keys q := fun h ↦ hiq (hinj h)
    rw [integral_sub
      (integrable_mul_score_circConv hM (keys q) (keys i) (keys q) (vals q) (vals i) (vals q))
      ((integrable_score_circConv hM (keys i) (keys q) (vals i) (vals q)).const_mul μq)]
    have h1 : ∫ ω, T q ω * T i ω ∂P = 0 := by
      have hcomm : (fun ω ↦ T q ω * T i ω) = fun ω ↦ T i ω * T q ω := by funext ω; ring
      rw [hcomm]
      exact integral_mul_score_circConv_eq_zero hM hkne hkne (vals i) (vals q) (vals q)
    have h2 : ∫ ω, μq * T i ω ∂P = 0 := by
      rw [integral_const_mul, integral_score_circConv_ne_key hM hkne (vals i) (vals q), mul_zero]
    rw [h1, h2, sub_zero]
  have hR_sq_int : Integrable (fun ω ↦ (R ω) ^ 2) P := by
    have hexp : ∀ ω, (R ω) ^ 2 =
        ∑ i ∈ Finset.univ.erase q, ∑ j ∈ Finset.univ.erase q, T i ω * T j ω := by
      intro ω; simp only [R, sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_mul_score_circConv hM (keys i) (keys j) (keys q) (vals i) (vals j) (vals q)
  have hTq_sq_int : Integrable (fun ω ↦ (T q ω - μq) ^ 2) P := by
    have hexp : ∀ ω, (T q ω - μq) ^ 2 = T q ω * T q ω - 2 * μq * T q ω + μq ^ 2 := by
      intro ω; ring
    simp_rw [hexp]
    exact ((integrable_mul_score_circConv hM (keys q) (keys q) (keys q) (vals q) (vals q)
      (vals q)).sub ((integrable_score_circConv hM (keys q) (keys q) (vals q) (vals q)).const_mul
        (2 * μq))).add (integrable_const _)
  have hcross_int : Integrable (fun ω ↦ 2 * ((T q ω - μq) * R ω)) P := by
    have hexp : ∀ ω, 2 * ((T q ω - μq) * R ω) =
        ∑ i ∈ Finset.univ.erase q, 2 * (T q ω * T i ω - μq * T i ω) := by
      intro ω; simp only [R, Finset.mul_sum, sub_mul]
    simp_rw [hexp]
    exact integrable_finsetSum _ fun i _ ↦
      ((integrable_mul_score_circConv hM (keys q) (keys i) (keys q) (vals q) (vals i)
        (vals q)).sub ((integrable_score_circConv hM (keys i) (keys q) (vals i)
          (vals q)).const_mul μq)).const_mul 2
  have hsq_exp : ∫ ω, ((T q ω - μq) + R ω) ^ 2 ∂P =
      ∫ ω, (T q ω - μq) ^ 2 ∂P + ∫ ω, (R ω) ^ 2 ∂P := by
    have h1 : ∀ ω, ((T q ω - μq) + R ω) ^ 2 =
        ((T q ω - μq) ^ 2 + 2 * ((T q ω - μq) * R ω)) + (R ω) ^ 2 := fun ω ↦ by ring
    have h12 : Integrable (fun ω ↦ (T q ω - μq) ^ 2 + 2 * ((T q ω - μq) * R ω)) P :=
      hTq_sq_int.add hcross_int
    simp_rw [h1]
    rw [integral_add h12 hR_sq_int, integral_add hTq_sq_int hcross_int,
      integral_const_mul, hcross_R, mul_zero, add_zero]
  have hR_sq_ge : ((n - 1 : ℕ) : ℝ) * (d : ℝ) ^ 3 ≤ ∫ ω, (R ω) ^ 2 ∂P := by
    have hexp : ∀ ω, (R ω) ^ 2 =
        ∑ i ∈ Finset.univ.erase q, ∑ j ∈ Finset.univ.erase q, T i ω * T j ω := by
      intro ω; simp only [R, sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_mul_score_circConv hM (keys i) (keys j) (keys q) (vals i) (vals j) (vals q)]
    rw [Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦
      integrable_mul_score_circConv hM (keys i) (keys j) (keys q) (vals i) (vals j) (vals q)]
    have hinner : ∀ i ∈ Finset.univ.erase q,
        (∑ j ∈ Finset.univ.erase q, ∫ ω, T i ω * T j ω ∂P) = ∫ ω, (T i ω) ^ 2 ∂P := by
      intro i hi
      have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
      rw [Finset.sum_eq_single i]
      · simp_rw [sq]
      · intro j hj hji
        exact integral_mul_score_circConv_eq_zero hM (fun h ↦ hji.symm (hinj h))
          (fun h ↦ hiq (hinj h)) (vals i) (vals j) (vals q)
      · intro hnot; exact absurd hi hnot
    rw [Finset.sum_congr rfl hinner]
    calc
      ((n - 1 : ℕ) : ℝ) * (d : ℝ) ^ 3 = ∑ _i ∈ Finset.univ.erase q, (d : ℝ) ^ 3 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ q)]
      _ ≤ ∑ i ∈ Finset.univ.erase q, ∫ ω, (T i ω) ^ 2 ∂P :=
        Finset.sum_le_sum fun i _ ↦ integral_sq_score_circConv_ge hM (keys i) (keys q) (vals i)
          (vals q)
  rw [hsq_exp, hcsq]
  have hnonneg : 0 ≤ ∫ ω, (T q ω - μq) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  calc
    (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * ρ ^ 2 * (d : ℝ) ^ 3
      = (ρ ^ 2 / (n : ℝ)) * (((n - 1 : ℕ) : ℝ) * (d : ℝ) ^ 3) := by ring
    _ ≤ (ρ ^ 2 / (n : ℝ)) * (∫ ω, (T q ω - μq) ^ 2 ∂P + ∫ ω, (R ω) ^ 2 ∂P) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end ExactMoments

/-! ### Sub-Gaussian Tail Implies Second-Moment Bound -/

section TailToSecondMoment

/-- Layer-cake second-moment bound: if `Pr(|X| ≥ t) ≤ 2 exp (-t^2 / (2 v))` for all `t ≥ 0`
(with `v > 0`), then `𝔼[X^2] ≤ 4 v`. -/
theorem second_moment_le_four_mul_proxy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ} (hv : 0 < v)
    (hmeas : AEMeasurable X P) (hint : Integrable (fun ω ↦ (X ω) ^ 2) P)
    (htail : ∀ t : ℝ, 0 ≤ t → P.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * v))) :
    ∫ ω, (X ω) ^ 2 ∂P ≤ 4 * v := by
  have hlin_eq : ∫⁻ ω, ENNReal.ofReal ((X ω) ^ 2) ∂P =
      ENNReal.ofReal 2 *
        ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ |X ω|} * ENNReal.ofReal t := by
    have hlc := lintegral_rpow_eq_lintegral_meas_le_mul (μ := P) (f := fun ω ↦ |X ω|)
      (Eventually.of_forall fun ω ↦ abs_nonneg _)
      (continuous_abs.measurable.comp_aemeasurable hmeas) (p := 2) zero_lt_two
    have hpow2 : ∀ ω, |X ω| ^ (2 : ℝ) = (X ω) ^ 2 := fun ω ↦ by
      rw [Real.rpow_two, sq_abs]
    simp_rw [hpow2] at hlc
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hlc
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -(2 * v) * Real.exp (-(s ^ 2) / (2 * v)))
      (2 * t * Real.exp (-(t ^ 2) / (2 * v))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2) / (2 * v)) (-(2 * t) / (2 * v)) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hsq.neg.div_const (2 * v)
    have h2 := h1.exp.const_mul (-(2 * v))
    convert h2 using 1
    field_simp [hv.ne']
  have htend : Tendsto (fun s : ℝ ↦ -(2 * v) * Real.exp (-(s ^ 2) / (2 * v))) atTop (𝓝 0) := by
    have harg : Tendsto (fun s : ℝ ↦ -(s ^ 2) / (2 * v)) atTop atBot := by
      have hsq : Tendsto (fun s : ℝ ↦ s ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hdiv : Tendsto (fun s : ℝ ↦ s ^ 2 / (2 * v)) atTop atTop :=
        hsq.atTop_div_const (by positivity)
      have hcomp : Tendsto (fun s : ℝ ↦ -(s ^ 2 / (2 * v))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hdiv
      convert hcomp using 1
      funext s; ring
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (-(2 * v))
  have hint_g : IntegrableOn (fun t : ℝ ↦ 2 * t * Real.exp (-(t ^ 2) / (2 * v)))
      (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hderiv t) (fun t ht ↦ by
      have ht0 : 0 ≤ t := le_of_lt ht
      positivity) htend
  have hval_g : ∫ t in Set.Ioi (0 : ℝ), 2 * t * Real.exp (-(t ^ 2) / (2 * v)) = 2 * v := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ ↦ hderiv t) (fun t ht ↦ by
      have ht0 : 0 ≤ t := le_of_lt ht
      positivity) htend
    simpa using h
  have hlin_le : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ |X ω|} * ENNReal.ofReal t ≤
      ENNReal.ofReal (2 * v) := by
    have hmono : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ |X ω|} * ENNReal.ofReal t ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * t * Real.exp (-(t ^ 2) / (2 * v))) := by
      refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun t ht ↦ ?_)
      have ht0 : 0 ≤ t := le_of_lt ht
      have hPt : P {ω | t ≤ |X ω|} = ENNReal.ofReal (P.real {ω | t ≤ |X ω|}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hPt, ← ENNReal.ofReal_mul measureReal_nonneg]
      apply ENNReal.ofReal_le_ofReal
      have hmul := mul_le_mul_of_nonneg_right (htail t ht0) ht0
      linarith
    have hlin_g : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * t * Real.exp (-(t ^ 2) / (2 * v))) =
        ENNReal.ofReal (2 * v) := by
      have heq := ofReal_integral_eq_lintegral_ofReal hint_g (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := le_of_lt ht
        positivity)
      rw [hval_g] at heq
      exact heq.symm
    exact hmono.trans hlin_g.le
  have htot : ENNReal.ofReal (∫ ω, (X ω) ^ 2 ∂P) ≤ ENNReal.ofReal (4 * v) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω ↦ sq_nonneg _),
      hlin_eq]
    calc
      ENNReal.ofReal 2 * ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t ≤ |X ω|} * ENNReal.ofReal t
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * v) := by gcongr
      _ = ENNReal.ofReal (4 * v) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

/-- In the concrete HBF random sign model, any `c > 0` satisfying Theorem 1's non-match tail bound
`Pr(|S_{y'}| ≥ t) ≤ 2 exp (-t^2 / (2 c d))` must satisfy `c ≥ ρ^2 d^2 / 4`, which forces the
first term of Theorem 1's bound `2 exp (-ρ^2 d / (8 c))` to exceed `1` (making Theorem 1's
inequality vacuous on the concrete HBF model). -/
theorem hbf_subgaussian_proxy_forces_trivial_margin_bound {Ω K Y : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) [NeZero d]
    {X : K ⊕ Y → Ω → Fin d → ℝ} (hM : IsRandomSignModel X P)
    {keys : Fin n → K} (hinj : Function.Injective keys) (vals : Fin n → Y)
    (xq : K) (y : Y) {ρ c : ℝ} (hc : 0 < c)
    (htail : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ |score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
        (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)|} ≤
        2 * Real.exp (-(t ^ 2) / (2 * (c * (d : ℝ))))) :
    ρ ^ 2 * (d : ℝ) ^ 2 / 4 ≤ c ∧ 1 < 2 * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (8 * c)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hmeas : AEMeasurable (fun ω ↦ score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
      (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) P := by
    have hfun : (fun ω ↦ score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
        (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) =
        fun ω ↦ (ρ / Real.sqrt n) * ∑ i : Fin n,
          score (circConv (X (Sum.inl (keys i)) ω) (X (Sum.inr (vals i)) ω))
            (X (Sum.inl xq) ω) (X (Sum.inr y) ω) := by
      funext ω; rw [score_normalizedMemory, score_unnormalizedMemory]
    rw [hfun]
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (integrable_score_circConv hM (keys i) xq (vals i) y).aestronglyMeasurable).const_mul
      _ |>.aemeasurable
  have hint_sq : Integrable (fun ω ↦ (score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
      (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) ^ 2) P := by
    have hfun : (fun ω ↦ (score (normalizedMemory ρ (fun i ↦ X (Sum.inl (keys i)) ω)
        (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl xq) ω) (X (Sum.inr y) ω)) ^ 2) =
        fun ω ↦ (ρ ^ 2 / (n : ℝ)) * ∑ i : Fin n, ∑ j : Fin n,
          score (circConv (X (Sum.inl (keys i)) ω) (X (Sum.inr (vals i)) ω))
            (X (Sum.inl xq) ω) (X (Sum.inr y) ω) *
          score (circConv (X (Sum.inl (keys j)) ω) (X (Sum.inr (vals j)) ω))
            (X (Sum.inl xq) ω) (X (Sum.inr y) ω) := by
      funext ω
      rw [score_normalizedMemory, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n),
        score_unnormalizedMemory]
      congr 1
      rw [sq, Finset.sum_mul_sum]
    rw [hfun]
    exact (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_mul_score_circConv hM (keys i) (keys j) xq (vals i) (vals j) y).const_mul _
  have hub := second_moment_le_four_mul_proxy (mul_pos hc hd_pos) hmeas hint_sq htail
  have hlb := normalized_score_second_moment_ge hn hM hinj vals xq y ρ
  have hc_ge : ρ ^ 2 * (d : ℝ) ^ 2 / 4 ≤ c := by
    have h1 : ρ ^ 2 * (d : ℝ) ^ 3 ≤ 4 * (c * (d : ℝ)) := hlb.trans hub
    nlinarith
  refine ⟨hc_ge, ?_⟩
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hexp_arg : -(1 / 2 : ℝ) ≤ -(ρ ^ 2 * (d : ℝ)) / (8 * c) := by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    have h2 : ρ ^ 2 * (d : ℝ) ≤ ρ ^ 2 * (d : ℝ) ^ 2 := by
      have : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ρ]
    nlinarith
  have he_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_half : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos _) (by simpa [one_div] using he_lt)
  have hexp_mono : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(ρ ^ 2 * (d : ℝ)) / (8 * c)) :=
    Real.exp_le_exp.mpr hexp_arg
  linarith

end TailToSecondMoment

/-! ### Public Disproofs of Proposition 1 and Lemma 2 -/

section Disproofs

/-- Standing-hypothesis non-vacuity witness for the HBF random sign model: for every `n ≥ 1` and
`d ≥ 1`, there exists a probability space carrying an i.i.d. Rademacher codebook with `n` distinct
stored keys, `n` distinct stored values, an extra non-member key, and an extra non-matching value.
-/
theorem hbf_random_sign_model_nonvacuity (n d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin (n + 1) ⊕ Fin (n + 1) → Ω → Fin d → ℝ)
      (keys : Fin n → Fin (n + 1)) (vals : Fin n → Fin (n + 1))
      (xq : Fin (n + 1)) (y_extra : Fin (n + 1)),
      IsRandomSignModel X P ∧ Function.Injective keys ∧ Function.Injective vals ∧
      (∀ i : Fin n, keys i ≠ xq) ∧ (∀ i : Fin n, vals i ≠ y_extra) := by
  refine ⟨(Fin (n + 1) ⊕ Fin (n + 1)) × Fin d → ℝ, inferInstance,
    rademacherTableMeasure ((Fin (n + 1) ⊕ Fin (n + 1)) × Fin d), inferInstance,
    fun i ω j ↦ ω (i, j), Fin.castSucc, Fin.castSucc, Fin.last n, Fin.last n,
    isRandomSignModel_canonical (Fin (n + 1) ⊕ Fin (n + 1)) d,
    Fin.castSucc_injective n, Fin.castSucc_injective n,
    fun i ↦ Fin.castSucc_ne_last i, fun i ↦ Fin.castSucc_ne_last i⟩

/-- **Refutation of Proposition 1 (`prop:moments`, `main.tex:342`, match expectation)**:
under all standing and local hypotheses of Proposition 1 (`n = 1, d = 2, ρ = 1`), the true-match
score expectation is `4`, not `ρ * d = 2`, under BOTH Definition 1's literal circular correlation
`circCorr` and Plate's reversed correlation `circCorrRev`. -/
theorem prop_moments_expectation_false :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 1 ⊕ Fin 1 → Ω → Fin 2 → ℝ) (keys vals : Fin 1 → Fin 1),
      IsRandomSignModel X P ∧ Function.Injective keys ∧ Function.Injective vals ∧
      (∫ ω, score (normalizedMemory 1 (fun i ↦ X (Sum.inl (keys i)) ω)
        (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys 0)) ω) (X (Sum.inr (vals 0)) ω) ∂P ≠
        (1 : ℝ) * (2 : ℕ)) ∧
      (∫ ω, scoreRev (normalizedMemory 1 (fun i ↦ X (Sum.inl (keys i)) ω)
        (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys 0)) ω) (X (Sum.inr (vals 0)) ω) ∂P ≠
        (1 : ℝ) * (2 : ℕ)) := by
  let Ω := (Fin 1 ⊕ Fin 1) × Fin 2 → ℝ
  let P := rademacherTableMeasure ((Fin 1 ⊕ Fin 1) × Fin 2)
  let X : Fin 1 ⊕ Fin 1 → Ω → Fin 2 → ℝ := fun i ω j ↦ ω (i, j)
  have hM : IsRandomSignModel X P := isRandomSignModel_canonical (Fin 1 ⊕ Fin 1) 2
  refine ⟨Ω, inferInstance, P, inferInstance, X, id, id, hM, Function.injective_id,
    Function.injective_id, ?_, ?_⟩
  · rw [match_score_expectation_literal_even hM Function.injective_id id 0 1 even_two]
    norm_num
  · rw [match_score_expectation_rev hM Function.injective_id id 0 1]
    norm_num

/-- **Refutation of Proposition 1 (`prop:moments`, `main.tex:342`, match expectation at odd
dimension)**: for `n = 2, d = 3, ρ = 1`, the literal-correlation match expectation is `3 / √2 ≠ 3`.
-/
theorem prop_moments_expectation_odd_false :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 2 ⊕ Fin 2 → Ω → Fin 3 → ℝ) (keys vals : Fin 2 → Fin 2),
      IsRandomSignModel X P ∧ Function.Injective keys ∧ Function.Injective vals ∧
      (∫ ω, score (normalizedMemory 1 (fun i ↦ X (Sum.inl (keys i)) ω)
        (fun i ↦ X (Sum.inr (vals i)) ω)) (X (Sum.inl (keys 0)) ω) (X (Sum.inr (vals 0)) ω) ∂P ≠
        (1 : ℝ) * (3 : ℕ)) := by
  let Ω := (Fin 2 ⊕ Fin 2) × Fin 3 → ℝ
  let P := rademacherTableMeasure ((Fin 2 ⊕ Fin 2) × Fin 3)
  let X : Fin 2 ⊕ Fin 2 → Ω → Fin 3 → ℝ := fun i ω j ↦ ω (i, j)
  have hM : IsRandomSignModel X P := isRandomSignModel_canonical (Fin 2 ⊕ Fin 2) 3
  refine ⟨Ω, inferInstance, P, inferInstance, X, id, id, hM, Function.injective_id,
    Function.injective_id, ?_⟩
  rw [match_score_expectation_literal_odd hM Function.injective_id id 0 1 (by decide)]
  intro h
  have hsqrt : Real.sqrt 2 = 1 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : (3 : ℝ) / Real.sqrt 2 = 3 := by simpa using h
    have h2 : (3 : ℝ) = 3 * Real.sqrt 2 := (div_eq_iff hpos.ne').mp h1
    linarith
  have hsq : (2 : ℝ) = 1 := by
    have h2 : (Real.sqrt 2) ^ 2 = (1 : ℝ) ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt
    rw [Real.sq_sqrt (by norm_num), one_pow] at h2
    exact h2
  norm_num at hsq

/-- **Refutation of Proposition 1 (`prop:moments`, `main.tex:342`, match variance)**:
no constant `C` bounds the match score variance by `C * (d^2 / n + d)` across dimensions `d ≥ 1`
at `n = 2, ρ = 1`, since the true variance is at least `(1 / 2) * d^3`. -/
theorem prop_moments_match_variance_false :
    ¬ ∃ C : ℝ, ∀ (d : ℕ) [NeZero d],
      let P := rademacherTableMeasure ((Fin 2 ⊕ Fin 2) × Fin d)
      let X : Fin 2 ⊕ Fin 2 → ((Fin 2 ⊕ Fin 2) × Fin d → ℝ) → Fin d → ℝ := fun i ω j ↦ ω (i, j)
      let S := fun ω ↦ score (normalizedMemory 1 (fun i : Fin 2 ↦ X (Sum.inl i) ω)
        (fun i : Fin 2 ↦ X (Sum.inr i) ω)) (X (Sum.inl 0) ω) (X (Sum.inr 0) ω)
      ∫ ω, (S ω - ∫ ω', S ω' ∂P) ^ 2 ∂P ≤ C * ((d : ℝ) ^ 2 / 2 + (d : ℝ)) := by
  rintro ⟨C, hC⟩
  let d : ℕ := max 1 (Nat.ceil (4 * max C 1)) + 1
  have : NeZero d := ⟨by omega⟩
  have hd_gt : 4 * max C 1 < (d : ℝ) := by
    have h1 : 4 * max C 1 ≤ (Nat.ceil (4 * max C 1) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * max C 1) : ℝ) < (d : ℝ) := by
      exact_mod_cast (show Nat.ceil (4 * max C 1) < d by omega)
    linarith
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hM := isRandomSignModel_canonical (Fin 2 ⊕ Fin 2) d
  have hlb := match_score_variance_normalized_ge (n := 2) (by norm_num) hM
    Function.injective_id id 0 1
  have hub := hC d
  have hC_le : C ≤ max C 1 := le_max_left _ _
  have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hquad : C * ((d : ℝ) ^ 2 / 2 + (d : ℝ)) ≤ 2 * max C 1 * (d : ℝ) ^ 2 := by
    have h1 : (d : ℝ) ^ 2 / 2 + (d : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
    have h2 : C * ((d : ℝ) ^ 2 / 2 + (d : ℝ)) ≤ max C 1 * ((d : ℝ) ^ 2 / 2 + (d : ℝ)) :=
      mul_le_mul_of_nonneg_right hC_le (by positivity)
    nlinarith
  have hhalf : (1 / 2 : ℝ) * (d : ℝ) ^ 3 ≤
      (((2 - 1 : ℕ) : ℝ) / (2 : ℝ)) * (1 : ℝ) ^ 2 * (d : ℝ) ^ 3 := by norm_num
  have hcontra : (1 / 2 : ℝ) * (d : ℝ) ^ 3 ≤ 2 * max C 1 * (d : ℝ) ^ 2 :=
    hhalf.trans (hlb.trans (hub.trans hquad))
  nlinarith [sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hd_ge1)]

/-- **Refutation of Proposition 1 (`prop:moments`, `main.tex:344`, non-match sub-Gaussian
variance proxy `Θ(d)`)**: no constant `C > 0` makes the non-match score `S_{y'}(x_q)` satisfy
`Pr(|S_{y'}| ≥ t) ≤ 2 exp (-t^2 / (2 C d))` across dimensions `d ≥ 1`. -/
theorem prop_moments_nonmatch_subgaussian_false :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d],
      let P := rademacherTableMeasure ((Fin 2 ⊕ Fin 2) × Fin d)
      let X : Fin 2 ⊕ Fin 2 → ((Fin 2 ⊕ Fin 2) × Fin d → ℝ) → Fin d → ℝ := fun i ω j ↦ ω (i, j)
      let S := fun ω ↦ score (normalizedMemory 1 (fun i : Fin 2 ↦ X (Sum.inl i) ω)
        (fun i : Fin 2 ↦ X (Sum.inr i) ω)) (X (Sum.inl 0) ω) (X (Sum.inr 1) ω)
      ∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |S ω|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * (C * (d : ℝ)))) := by
  rintro ⟨C, hCpos, hC⟩
  let d : ℕ := Nat.ceil (2 * Real.sqrt C) + 2
  have : NeZero d := ⟨by omega⟩
  have hd_gt : 2 * Real.sqrt C < (d : ℝ) := by
    have h1 : 2 * Real.sqrt C ≤ (Nat.ceil (2 * Real.sqrt C) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * Real.sqrt C) : ℝ) < (d : ℝ) := by
      exact_mod_cast (show Nat.ceil (2 * Real.sqrt C) < d by omega)
    linarith
  have hM := isRandomSignModel_canonical (Fin 2 ⊕ Fin 2) d
  have hbound := (hbf_subgaussian_proxy_forces_trivial_margin_bound (n := 2) (by norm_num) hM
    Function.injective_id id 0 1 hCpos (hC d)).1
  have hsq : 4 * C < (d : ℝ) ^ 2 := by
    have h1 := pow_lt_pow_left₀ hd_gt (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hCpos.le] at h1
    linarith
  linarith

/-- **Refutation of Lemma 2 (`lem:score_tail`, `main.tex:402`, unnormalized variance proxy
`Θ(n d^2)`)**: for a non-member query `x_q` under the random sign model (`n = 1`), no constant
`C > 0` yields `Pr(|S_y| ≥ t) ≤ 2 exp (-t^2 / (2 C n d^2))` for all `d ≥ 1`, because
`𝔼[S_y^2] ≥ n d^3`. -/
theorem lem_score_tail_unnormalized_false :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d],
      let P := rademacherTableMeasure ((Fin 2 ⊕ Fin 2) × Fin d)
      let X : Fin 2 ⊕ Fin 2 → ((Fin 2 ⊕ Fin 2) × Fin d → ℝ) → Fin d → ℝ := fun i ω j ↦ ω (i, j)
      let S := fun ω ↦ score (unnormalizedMemory (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) ω)
        (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) ω)) (X (Sum.inl 1) ω) (X (Sum.inr 1) ω)
      ∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |S ω|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * (C * (1 : ℕ) * (d : ℝ) ^ 2))) := by
  rintro ⟨C, hCpos, hC⟩
  let d : ℕ := Nat.ceil (4 * C) + 2
  have : NeZero d := ⟨by omega⟩
  have hd_gt : 4 * C < (d : ℝ) := by
    have h1 : 4 * C ≤ (Nat.ceil (4 * C) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * C) : ℝ) < (d : ℝ) := by
      exact_mod_cast (show Nat.ceil (4 * C) < d by omega)
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM := isRandomSignModel_canonical (Fin 2 ⊕ Fin 2) d
  have hmeas : AEMeasurable (fun ω : (Fin 2 ⊕ Fin 2) × Fin d → ℝ ↦
      score (unnormalizedMemory (fun i : Fin 1 ↦ fun j ↦ ω (Sum.inl i.castSucc, j))
        (fun i : Fin 1 ↦ fun j ↦ ω (Sum.inr i.castSucc, j)))
        (fun j ↦ ω (Sum.inl 1, j)) (fun j ↦ ω (Sum.inr 1, j)))
      (rademacherTableMeasure ((Fin 2 ⊕ Fin 2) × Fin d)) := by
    have hfun : (fun ω : (Fin 2 ⊕ Fin 2) × Fin d → ℝ ↦
        score (unnormalizedMemory (fun i : Fin 1 ↦ fun j ↦ ω (Sum.inl i.castSucc, j))
          (fun i : Fin 1 ↦ fun j ↦ ω (Sum.inr i.castSucc, j)))
          (fun j ↦ ω (Sum.inl 1, j)) (fun j ↦ ω (Sum.inr 1, j))) =
        fun ω ↦ ∑ i : Fin 1, score (circConv (fun j ↦ ω (Sum.inl i.castSucc, j))
          (fun j ↦ ω (Sum.inr i.castSucc, j)))
          (fun j ↦ ω (Sum.inl 1, j)) (fun j ↦ ω (Sum.inr 1, j)) := by
      funext ω; rw [score_unnormalizedMemory]
    rw [hfun]
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (integrable_score_circConv hM i.castSucc 1 i.castSucc 1).aestronglyMeasurable).aemeasurable
  have hint_sq : Integrable (fun ω : (Fin 2 ⊕ Fin 2) × Fin d → ℝ ↦
      (score (unnormalizedMemory (fun i : Fin 1 ↦ fun j ↦ ω (Sum.inl i.castSucc, j))
        (fun i : Fin 1 ↦ fun j ↦ ω (Sum.inr i.castSucc, j)))
        (fun j ↦ ω (Sum.inl 1, j)) (fun j ↦ ω (Sum.inr 1, j))) ^ 2)
      (rademacherTableMeasure ((Fin 2 ⊕ Fin 2) × Fin d)) := by
    have hfun : (fun ω : (Fin 2 ⊕ Fin 2) × Fin d → ℝ ↦
        (score (unnormalizedMemory (fun i : Fin 1 ↦ fun j ↦ ω (Sum.inl i.castSucc, j))
          (fun i : Fin 1 ↦ fun j ↦ ω (Sum.inr i.castSucc, j)))
          (fun j ↦ ω (Sum.inl 1, j)) (fun j ↦ ω (Sum.inr 1, j))) ^ 2) =
        fun ω ↦ ∑ i : Fin 1, ∑ j : Fin 1,
          score (circConv (fun t ↦ ω (Sum.inl i.castSucc, t)) (fun t ↦ ω (Sum.inr i.castSucc, t)))
            (fun t ↦ ω (Sum.inl 1, t)) (fun t ↦ ω (Sum.inr 1, t)) *
          score (circConv (fun t ↦ ω (Sum.inl j.castSucc, t)) (fun t ↦ ω (Sum.inr j.castSucc, t)))
            (fun t ↦ ω (Sum.inl 1, t)) (fun t ↦ ω (Sum.inr 1, t)) := by
      funext ω; rw [score_unnormalizedMemory, sq, Finset.sum_mul_sum]
    rw [hfun]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      integrable_mul_score_circConv hM i.castSucc j.castSucc 1 i.castSucc j.castSucc 1
  have hub := second_moment_le_four_mul_proxy (v := C * (1 : ℕ) * (d : ℝ) ^ 2)
    (by positivity) hmeas hint_sq (hC d)
  have hlb := unnormalized_score_second_moment_ge hM (Fin.castSucc_injective 1)
    Fin.castSucc 1 1
  have hcontra : (d : ℝ) ^ 3 ≤ 4 * C * (d : ℝ) ^ 2 := by
    have h1 := hlb.trans hub
    simp only [Nat.cast_one, one_mul, mul_one] at h1
    linarith
  nlinarith [sq_pos_of_pos hd_pos]

/-- **Refutation of Lemma 2 (`lem:score_tail`, `main.tex:404`, normalized variance proxy
`Θ(d)`)**: for a non-member query `x_q` under the `1 / √n`-normalized random sign model, no
constant `C > 0` yields `Pr(|S_y| ≥ t) ≤ 2 exp (-t^2 / (2 C d))` for all `d ≥ 1`. -/
theorem lem_score_tail_normalized_false :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) [NeZero d],
      let P := rademacherTableMeasure ((Fin 2 ⊕ Fin 2) × Fin d)
      let X : Fin 2 ⊕ Fin 2 → ((Fin 2 ⊕ Fin 2) × Fin d → ℝ) → Fin d → ℝ := fun i ω j ↦ ω (i, j)
      let S := fun ω ↦ score (normalizedMemory 1 (fun i : Fin 1 ↦ X (Sum.inl i.castSucc) ω)
        (fun i : Fin 1 ↦ X (Sum.inr i.castSucc) ω)) (X (Sum.inl 1) ω) (X (Sum.inr 1) ω)
      ∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |S ω|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * (C * (d : ℝ)))) := by
  rintro ⟨C, hCpos, hC⟩
  let d : ℕ := Nat.ceil (2 * Real.sqrt C) + 2
  have : NeZero d := ⟨by omega⟩
  have hd_gt : 2 * Real.sqrt C < (d : ℝ) := by
    have h1 : 2 * Real.sqrt C ≤ (Nat.ceil (2 * Real.sqrt C) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * Real.sqrt C) : ℝ) < (d : ℝ) := by
      exact_mod_cast (show Nat.ceil (2 * Real.sqrt C) < d by omega)
    linarith
  have hM := isRandomSignModel_canonical (Fin 2 ⊕ Fin 2) d
  have hbound := (hbf_subgaussian_proxy_forces_trivial_margin_bound (n := 1) zero_lt_one hM
    (Fin.castSucc_injective 1) Fin.castSucc 1 1 hCpos (hC d)).1
  have hsq : 4 * C < (d : ℝ) ^ 2 := by
    have h1 := pow_lt_pow_left₀ hd_gt (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hCpos.le] at h1
    linarith
  linarith

end Disproofs

end Papers.arxiv_2601_20921
