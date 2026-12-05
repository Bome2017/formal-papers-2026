/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.BestBWitness
public import Papers.arxiv_2610_36207.GapBounds
public import Papers.arxiv_2610_36207.LowerBounds

/-!
# Uniform Distribution of Dense $\gamma$-Golomb Rulers

Formalization of the uniform-distribution theorem and explicit corollaries for dense
$\gamma$-Golomb rulers from `main.tex` (`arXiv:2610.36207`),
verified under standard Lean axioms:

* Universal positivity witness `2 < √(8 * α * β)` (`two_lt_sqrt_eight_mul_of_isWTTriple`) for any
  WT-triple `(υ, α, β)`, ensuring `0 < √(8 * α * β) - b` across the entire non-vacuous density
  regime `b ≤ 2`.
* Uniform distribution of dense $\gamma$-Golomb rulers from any strong WT-triple
  (`uniform_distribution_of_isStrongWTTriple`), via nonnegative window splitting,
  translation invariance, and the exact quadratic deviation identity in `Y = D₁ - d * S`.
* Unconditional Erdős--Turán uniform-distribution corollary (`uniform_distribution_one_one_one`)
  from the strong WT-triple `(1, 1, 1)` with leading factor `√(2 * √2 - b)`.
* Unconditional explicit uniform-distribution corollary with leading constant `2.668` from the
  verified strong WT-triple `(10, 0.944814, 0.941259)` (`uniform_distribution_asymptotic`).

## Main declarations

* `Papers.arxiv_2610_36207.two_lt_sqrt_eight_mul_of_isWTTriple`: `2 < √(8 * α * β)` for every
  WT-triple `(υ, α, β)`.
* `Papers.arxiv_2610_36207.uniform_distribution_of_isStrongWTTriple`: uniform distribution of
  dense $\gamma$-Golomb rulers from any strong WT-triple.
* `Papers.arxiv_2610_36207.uniform_distribution_one_one_one`: unconditional `√(2 * √2 - b)`
  uniform-distribution bound from `isStrongWTTriple_one_one_one`.
* `Papers.arxiv_2610_36207.uniform_distribution_asymptotic`: unconditional explicit `2.668`
  uniform-distribution bound from `isStrongWTTriple_bestB_rounded`.

## Source correspondence

Corresponds to Corollary `\label{cor:ud}` (`main.tex` lines 341–345, Section
`\label{sec:introduction}`) and Theorem `\label{thm:ud}` (`main.tex` lines 497–506, Section
`\label{sec:applications}`) of `main.tex` (`arXiv:2610.36207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

open MeasureTheory Filter Finset
open scoped Finset

section UniformDistributionHelpers

private lemma expected_sq_realConv_fatIndicator_le_add {γ : ℕ} {A : Finset ℤ} (hA_ne : A.Nonempty)
    (hG : IsAddGolomb γ (A : Set ℤ)) {s : ℝ} (hs : 0 < s)
    {υ' α' β' σ' : ℝ} {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (hw : IsWTTripleWitness υ' α' β' σ' p w t) :
    ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (fatIndicator A s) (tilde (w i)) x ^ 2 ≤
      (γ : ℝ) * s + (#A : ℝ) * β' := by
  let f : ℝ → ℝ := fatIndicator A s
  have hf_int : Integrable f := integrable_fatIndicator A s
  have hf2 : Integrable (fun x ↦ f x ^ 2) :=
    integrable_sq_of_integrable_of_bdd hf_int ⟨s, abs_fatIndicator_le A hs⟩
  let FF : ℝ → ℝ := Real.realConv f (tilde f)
  let WW : ℝ → ℝ := fun x ↦ ∑ i : Fin K, p i * Real.realConv (w i) (tilde (w i)) x
  have hFF_int : Integrable FF := Real.integrable_realConv hf_int (integrable_tilde hf_int)
  have hFF_bdd : ∃ C, ∀ x, |FF x| ≤ C :=
    ⟨∫ y : ℝ, f y ^ 2, abs_realConv_tilde_le hf_int.aestronglyMeasurable hf2⟩
  have hww_int (i : Fin K) : Integrable (Real.realConv (w i) (tilde (w i))) :=
    Real.integrable_realConv (hw.integrable_w i) (integrable_tilde (hw.integrable_w i))
  have hprod_int (i : Fin K) :
      Integrable (fun x : ℝ ↦ p i * (FF x * Real.realConv (w i) (tilde (w i)) x)) :=
    (integrable_mul_of_integrable_of_bdd (hww_int i) hFF_int.aestronglyMeasurable hFF_bdd
      |>.congr (ae_of_all _ fun _ ↦ mul_comm _ _)).const_mul (p i)
  have hsum_eq :
      ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 = ∫ x : ℝ, FF x * WW x := by
    have hsq_eq (i : Fin K) : p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2 =
        ∫ x : ℝ, p i * (FF x * Real.realConv (w i) (tilde (w i)) x) := by
      rw [integral_realConv_tilde_sq_eq_of_sq_integrable hf_int hf2 (hw.integrable_w i)
        (hw.w_sq_int i), integral_const_mul]
    simp_rw [hsq_eq]; rw [← integral_finsetSum Finset.univ fun i _ ↦ hprod_int i]
    congr 1; ext x; dsimp only [WW]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hWW_int : Integrable WW :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hww_int i).const_mul (p i)
  have hFF_WW_int : Integrable (fun x : ℝ ↦ FF x * WW x) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hprod_int i).congr (ae_of_all _ fun x ↦ by
      dsimp only [WW]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have htent_int : Integrable (fun x : ℝ ↦ tent (s * x)) := integrable_tent.comp_mul_left' hs.ne'
  have htent_meas : AEStronglyMeasurable (fun x : ℝ ↦ tent (s * x)) volume :=
    (continuous_tent.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have htent_bdd : ∃ C, ∀ x, |tent (s * x)| ≤ C :=
    ⟨1, fun x ↦ by rw [abs_of_nonneg (tent_nonneg _)]; exact tent_le_one _⟩
  have hmid_int : Integrable (fun x : ℝ ↦
      ((γ : ℝ) * s + (#A : ℝ) * s * tent (s * x)) * WW x) := by
    rw [show (fun x : ℝ ↦ ((γ : ℝ) * s + (#A : ℝ) * s * tent (s * x)) * WW x) =
      fun x ↦ ((γ : ℝ) * s) * WW x + (#A : ℝ) * s * (tent (s * x) * WW x) by ext x; ring]
    exact (hWW_int.const_mul _).add (((integrable_mul_of_integrable_of_bdd hWW_int
      htent_meas htent_bdd).congr (ae_of_all _ fun _ ↦ mul_comm _ _)).const_mul _)
  have hrhs_int : Integrable (fun x : ℝ ↦
      ((γ : ℝ) * s) * WW x + (#A : ℝ) * s * β' * tent (s * x)) :=
    (hWW_int.const_mul _).add (htent_int.const_mul _)
  have hFF_le (x : ℝ) : FF x ≤ (γ : ℝ) * s + (#A : ℝ) * s * tent (s * x) := by
    linarith [realConv_fatIndicator_tilde_le hA_ne hG hs x,
      mul_nonneg (mul_nonneg (Nat.cast_nonneg γ) hs.le) (tent_nonneg (s * x))]
  calc ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2
      = ∫ x : ℝ, FF x * WW x := hsum_eq
    _ ≤ ∫ x : ℝ, ((γ : ℝ) * s + (#A : ℝ) * s * tent (s * x)) * WW x :=
          integral_mono hFF_WW_int hmid_int fun x ↦
            mul_le_mul_of_nonneg_right (hFF_le x) (hw.expected_ww_nonneg x)
    _ ≤ ∫ x : ℝ, ((γ : ℝ) * s) * WW x + (#A : ℝ) * s * β' * tent (s * x) := by
          refine integral_mono hmid_int hrhs_int fun x ↦ ?_
          have hcoef : 0 ≤ (#A : ℝ) * s * tent (s * x) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.le) (tent_nonneg _)
          linarith [mul_le_mul_of_nonneg_left (hw.expected_realConv_w_tilde_w_le x) hcoef]
    _ = ((γ : ℝ) * s) * (∫ x : ℝ, WW x) + (#A : ℝ) * s * β' * ∫ x : ℝ, tent (s * x) := by
          rw [integral_add (hWW_int.const_mul _) (htent_int.const_mul _),
            integral_const_mul, integral_const_mul]
    _ = (γ : ℝ) * s + (#A : ℝ) * β' := by
          rw [hw.integral_expected_realConv_w_tilde_w, integral_tent_mul hs]
          field_simp [hs.ne']

private lemma card_sq_div_le_expected_sq_realConv {B : Finset ℤ} {D : ℕ}
    (hB_Icc : ∀ b ∈ B, 0 ≤ b ∧ b ≤ (D : ℤ)) {s : ℝ} (hs : 0 < s)
    {υ' α' β' σ' : ℝ} (hσ' : ((D : ℝ) + 1) / s ≤ σ')
    {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (hw : IsWTTripleWitness υ' α' β' σ' p w t) :
    (#B : ℝ) ^ 2 / (σ' + α') ≤
      ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (fatIndicator B s) (tilde (w i)) x ^ 2 := by
  let f : ℝ → ℝ := fatIndicator B s
  have hf_int : Integrable f := integrable_fatIndicator B s
  have hf2 : Integrable (fun x ↦ f x ^ 2) :=
    integrable_sq_of_integrable_of_bdd hf_int ⟨s, abs_fatIndicator_le B hs⟩
  have hwt_int (i : Fin K) : Integrable (Real.realConv (w i) (t i)) :=
    Real.integrable_realConv (hw.integrable_w i) (hw.integrable_t i)
  have hwt_bdd (i : Fin K) : ∃ C, ∀ y, |Real.realConv (w i) (t i) y| ≤ C :=
    ⟨√(∫ z : ℝ, w i z ^ 2) * √(∫ z : ℝ, t i z ^ 2),
      abs_realConv_le_sqrt (hw.w_meas i) (hw.t_meas i) (hw.w_sq_int i) (hw.t_sq_int i)⟩
  have hterm_int (i : Fin K) :
      Integrable (fun y : ℝ ↦ p i * (f y * Real.realConv (w i) (t i) y)) :=
    (integrable_mul_of_integrable_of_bdd hf_int (hwt_int i).aestronglyMeasurable
      (hwt_bdd i)).const_mul (p i)
  let WT : ℝ → ℝ := fun y ↦ ∑ i : Fin K, p i * Real.realConv (w i) (t i) y
  have hf_WT_int : Integrable (fun y : ℝ ↦ f y * WT y) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).congr (ae_of_all _ fun y ↦ by
      dsimp only [WT]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hsum_eq : ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x =
      ∫ y : ℝ, f y * WT y := by
    have hadj (i : Fin K) : p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x =
        ∫ y : ℝ, p i * (f y * Real.realConv (w i) (t i) y) := by
      rw [integral_realConv_tilde_mul_of_sq_integrable hf_int.aestronglyMeasurable (hw.w_meas i)
        hf2 (hw.w_sq_int i) (hw.integrable_t i), integral_const_mul]
      simp_rw [Real.realConv_comm (t i) (w i)]
    simp_rw [hadj]; rw [← integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    congr 1; ext y; dsimp only [WT]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hinner_lb :
      (#B : ℝ) ≤ ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x := by
    rw [hsum_eq, ← integral_fatIndicator B hs]
    refine integral_mono hf_int hf_WT_int fun y ↦ ?_
    by_cases hy : y ∈ Set.Ico 0 (((D : ℝ) + 1) / s)
    · exact le_mul_of_one_le_right (fatIndicator_nonneg B hs y)
        (hw.one_le_expected_realConv_w_t_Icc ⟨hy.1, hy.2.le.trans hσ'⟩)
    · have hzero : f y = 0 := by
        refine fatIndicator_eq_zero_of_notMem_Ico hs (L := 0) (U := (D : ℤ) + 1) ?_
          (by simpa using hy)
        intro b hb; obtain ⟨hb0, hbD⟩ := hB_Icc b hb; exact ⟨hb0, by omega⟩
      change f y ≤ f y * WT y; simp [hzero]
  have hfw_int (i : Fin K) : Integrable (Real.realConv f (tilde (w i))) :=
    Real.integrable_realConv hf_int (integrable_tilde (hw.integrable_w i))
  have hfw2 (i : Fin K) : Integrable (fun x ↦ Real.realConv f (tilde (w i)) x ^ 2) :=
    integrable_sq_of_integrable_of_bdd (hfw_int i)
      ⟨√(∫ y : ℝ, f y ^ 2) * √(∫ y : ℝ, w i y ^ 2),
        abs_realConv_tilde_le_sqrt hf_int.aestronglyMeasurable (hw.w_meas i) hf2 (hw.w_sq_int i)⟩
  have hcs_i (i : Fin K) : ∫ x : ℝ, Real.realConv f (tilde (w i)) x * t i x ≤
      √(∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2) * √(∫ x : ℝ, t i x ^ 2) := by
    rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (sq_integral_mul_le (hfw_int i).aestronglyMeasurable
      (hw.t_meas i) (hfw2 i) (hw.t_sq_int i))
  have hsum_le : (#B : ℝ) ≤ ∑ i : Fin K, p i *
      √(∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2) * √(∫ x : ℝ, t i x ^ 2) :=
    hinner_lb.trans (Finset.sum_le_sum fun i _ ↦ by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcs_i i) (hw.p_nonneg i))
  have hcs_sum := sq_sum_mul_mul_le Finset.univ
    (a := fun i ↦ √(∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2))
    (b := fun i ↦ √(∫ x : ℝ, t i x ^ 2)) (fun i _ ↦ hw.p_nonneg i)
  simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs_sum
  have hsq_le : (#B : ℝ) ^ 2 ≤
      (∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv f (tilde (w i)) x ^ 2) * (σ' + α') :=
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hsum_le 2).trans hcs_sum).trans
      (mul_le_mul_of_nonneg_left hw.sum_t_sq_le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hw.p_nonneg i) (integral_nonneg fun _ ↦ sq_nonneg _)))
  exact (div_le_iff₀ (add_pos hw.pos_sigma hw.pos_alpha)).mpr hsq_le

private lemma integral_realConv_fatIndicator_image_add_sq (S : Finset ℤ) (c : ℤ) {s : ℝ}
    (hs : 0 < s) (g : ℝ → ℝ) :
    ∫ x : ℝ, Real.realConv (fatIndicator (S.image (· + c)) s) g x ^ 2 =
      ∫ x : ℝ, Real.realConv (fatIndicator S s) g x ^ 2 := by
  have hshift_ind (y : ℝ) :
      fatIndicator (S.image (· + c)) s y = fatIndicator S s (y - (c : ℝ) / s) := by
    rw [fatIndicator_eq_ite_floor _ hs, fatIndicator_eq_ite_floor _ hs,
      show s * (y - (c : ℝ) / s) = s * y - (c : ℝ) by field_simp [hs.ne'], Int.floor_sub_intCast]
    have hiff : ⌊s * y⌋ ∈ S.image (· + c) ↔ ⌊s * y⌋ - c ∈ S := by
      simp only [mem_image]
      exact ⟨fun ⟨b, hb, hbc⟩ ↦ by rwa [show ⌊s * y⌋ - c = b by omega],
        fun h ↦ ⟨⌊s * y⌋ - c, h, by omega⟩⟩
    exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hconv (x : ℝ) : Real.realConv (fatIndicator (S.image (· + c)) s) g x =
      Real.realConv (fatIndicator S s) g (x - (c : ℝ) / s) := by
    rw [Real.realConv_def, Real.realConv_def]; simp_rw [hshift_ind]
    rw [← integral_add_right_eq_self
      (fun y : ℝ ↦ fatIndicator S s (y - (c : ℝ) / s) * g (x - y)) ((c : ℝ) / s)]
    congr 1; ext y; rw [add_sub_cancel_right]; congr 2; ring
  simp_rw [hconv]
  exact integral_sub_right_eq_self
    (fun x : ℝ ↦ Real.realConv (fatIndicator S s) g x ^ 2) ((c : ℝ) / s)

private lemma sum_sq_realConv_split_le {A A₁ A₂ : Finset ℤ}
    (hdisj : Disjoint A₁ A₂) (hunion : A₁ ∪ A₂ = A) {s : ℝ} (hs : 0 < s)
    {υ' α' β' σ' : ℝ} {K : ℕ} {p : Fin K → ℝ} {w t : Fin K → ℝ → ℝ}
    (hw : IsStrongWTTripleWitness υ' α' β' σ' p w t) :
    (∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (fatIndicator A₁ s) (tilde (w i)) x ^ 2) +
      (∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (fatIndicator A₂ s) (tilde (w i)) x ^ 2) ≤
        ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (fatIndicator A s) (tilde (w i)) x ^ 2 := by
  have hw0 := hw.isWTTripleWitness
  have hadd_f (y : ℝ) : fatIndicator A s y = fatIndicator A₁ s y + fatIndicator A₂ s y := by
    rw [fatIndicator_def, fatIndicator_def, fatIndicator_def, ← hunion,
      Finset.sum_union hdisj, mul_add]
  have hsq_int (S : Finset ℤ) (i : Fin K) :
      Integrable (fun x : ℝ ↦ Real.realConv (fatIndicator S s) (tilde (w i)) x ^ 2) := by
    have hS_int := integrable_fatIndicator S s
    have hS2 := integrable_sq_of_integrable_of_bdd hS_int ⟨s, abs_fatIndicator_le S hs⟩
    exact integrable_sq_of_integrable_of_bdd
      (Real.integrable_realConv hS_int (integrable_tilde (hw0.integrable_w i)))
      ⟨√(∫ y : ℝ, fatIndicator S s y ^ 2) * √(∫ y : ℝ, w i y ^ 2),
        abs_realConv_tilde_le_sqrt hS_int.aestronglyMeasurable (hw0.w_meas i) hS2 (hw0.w_sq_int i)⟩
  have hconv_add (i : Fin K) (x : ℝ) : Real.realConv (fatIndicator A s) (tilde (w i)) x =
      Real.realConv (fatIndicator A₁ s) (tilde (w i)) x +
        Real.realConv (fatIndicator A₂ s) (tilde (w i)) x := by
    have htw_int : Integrable (fun y : ℝ ↦ tilde (w i) (x - y)) :=
      (integrable_tilde (hw0.integrable_w i)).comp_sub_left x
    have hi (S : Finset ℤ) : Integrable (fun y : ℝ ↦ fatIndicator S s y * tilde (w i) (x - y)) :=
      (integrable_mul_of_integrable_of_bdd htw_int
        (measurable_fatIndicator S s).aestronglyMeasurable
        ⟨s, abs_fatIndicator_le S hs⟩).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [Real.realConv_def, Real.realConv_def, Real.realConv_def, ← integral_add (hi A₁) (hi A₂)]
    congr 1; ext y; rw [hadd_f y, add_mul]
  have hconv_nn (S : Finset ℤ) (i : Fin K) (x : ℝ) :
      0 ≤ Real.realConv (fatIndicator S s) (tilde (w i)) x := by
    rw [Real.realConv_def]
    exact integral_nonneg fun y ↦
      mul_nonneg (fatIndicator_nonneg S hs y) (tilde_nonneg (hw.w_nonneg i) (x - y))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw0.p_nonneg i)
  rw [← integral_add (hsq_int A₁ i) (hsq_int A₂ i)]
  refine integral_mono ((hsq_int A₁ i).add (hsq_int A₂ i)) (hsq_int A i) fun x ↦ ?_
  rw [hconv_add i x]; nlinarith [hconv_nn A₁ i x, hconv_nn A₂ i x]

private lemma split_ineq_of_isStrongWTTriple {γ : ℕ} {A : Finset ℤ}
    (hA_ne : A.Nonempty) (hmin : A.min' hA_ne = 0) (hG : IsAddGolomb γ (A : Set ℤ))
    {υ' α' β' : ℝ} (hWT' : IsStrongWTTriple υ' α' β') {j : Fin #A} (hj : j.1 + 1 < #A) :
    let s : ℝ := (#A : ℝ) * Real.sqrt (#A : ℝ)
    let a_l : ℤ := A.orderEmbOfFin rfl j
    let a_l1 : ℤ := A.orderEmbOfFin rfl ⟨j.1 + 1, hj⟩
    let a_k : ℤ := (addDiam A : ℤ)
    let m₁ : ℝ := max 0 (2 * υ' - ((a_l : ℝ) + 1) / s)
    let m₂ : ℝ := max 0 (2 * υ' - ((a_k : ℝ) + 1 - (a_l1 : ℝ)) / s)
    ((j.1 : ℝ) + 1) ^ 2 / (((a_l : ℝ) + 1) / s + m₁ + α') +
      ((#A : ℝ) - ((j.1 : ℝ) + 1)) ^ 2 / (((a_k : ℝ) + 1 - (a_l1 : ℝ)) / s + m₂ + α') ≤
        (γ : ℝ) * s + (#A : ℝ) * β' := by
  intro s a_l a_l1 a_k m₁ m₂
  have hk_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA_ne.card_pos
  have hs_pos : 0 < s := mul_pos hk_pos (Real.sqrt_pos.mpr hk_pos)
  let σ₁ : ℝ := ((a_l : ℝ) + 1) / s + m₁
  let σ₂ : ℝ := ((a_k : ℝ) + 1 - (a_l1 : ℝ)) / s + m₂
  have hσ₁ : 2 * υ' ≤ σ₁ := by
    dsimp [σ₁, m₁]; linarith [le_max_right 0 (2 * υ' - ((a_l : ℝ) + 1) / s)]
  have hσ₂ : 2 * υ' ≤ σ₂ := by
    dsimp [σ₂, m₂]; linarith [le_max_right 0 (2 * υ' - ((a_k : ℝ) + 1 - (a_l1 : ℝ)) / s)]
  obtain ⟨K, p, w, t₁, t₂, hw₁, hw₂⟩ := hWT'.exists_pair_witness_of_two_mul_le hσ₁ hσ₂
  let A₁ : Finset ℤ := A.filter (· ≤ a_l)
  let A₂ : Finset ℤ := A.filter (a_l1 ≤ ·)
  have hlt_a : a_l < a_l1 :=
    (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
  have hdisj : Disjoint A₁ A₂ := by rw [Finset.disjoint_filter]; intro _ _ h1 h2; omega
  have hunion : A₁ ∪ A₂ = A := by
    ext x; simp only [A₁, A₂, mem_union, mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
    obtain ⟨m, rfl⟩ : x ∈ Set.range (A.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hx
    rcases le_or_gt m.1 j.1 with hm | hm
    · exact Or.inl ⟨hx, (A.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr hm)⟩
    · exact Or.inr ⟨hx, (A.orderEmbOfFin rfl).monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hm))⟩
  have hcard1 : #A₁ = j.1 + 1 := card_filter_le_orderEmbOfFin A j
  have hcard2 : #A₂ = #A - (j.1 + 1) := card_filter_orderEmbOfFin_le A ⟨j.1 + 1, hj⟩
  have ha_l_nn : 0 ≤ a_l := hmin ▸ min'_le A _ (orderEmbOfFin_mem A rfl j)
  have ha_k_eq : a_k = A.max' hA_ne := by dsimp [a_k]; rw [coe_addDiam hA_ne, hmin, sub_zero]
  have ha_l1_le : a_l1 ≤ a_k := ha_k_eq ▸ le_max' A _ (orderEmbOfFin_mem A rfl ⟨j.1 + 1, hj⟩)
  have hA₁_Icc : ∀ b ∈ A₁, 0 ≤ b ∧ b ≤ (a_l.toNat : ℤ) := fun b hb ↦ by
    rcases mem_filter.mp hb with ⟨hbA, hble⟩; exact ⟨hmin ▸ min'_le A b hbA, by omega⟩
  let B₂ : Finset ℤ := A₂.image (· + (-a_l1))
  have hB₂_card : #B₂ = #A₂ := card_image_of_injective A₂ fun _ _ h ↦ add_right_cancel h
  have hB₂_Icc : ∀ b ∈ B₂, 0 ≤ b ∧ b ≤ ((a_k - a_l1).toNat : ℤ) := fun b hb ↦ by
    rcases mem_image.mp hb with ⟨x, hx, rfl⟩
    rcases mem_filter.mp hx with ⟨hxA, hxge⟩
    have hxle : x ≤ a_k := ha_k_eq ▸ le_max' A x hxA
    exact ⟨by omega, by omega⟩
  have hD₁_cast : (a_l.toNat : ℝ) = (a_l : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ha_l_nn
  have hD₂_cast : ((a_k - a_l1).toNat : ℝ) = (a_k : ℝ) - (a_l1 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr ha_l1_le)
  have hlb1 : ((j.1 : ℝ) + 1) ^ 2 / (σ₁ + α') ≤
      ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (fatIndicator A₁ s) (tilde (w i)) x ^ 2 := by
    rw [show ((j.1 : ℝ) + 1) = (#A₁ : ℝ) by exact_mod_cast hcard1.symm]
    refine card_sq_div_le_expected_sq_realConv hA₁_Icc hs_pos ?_ hw₁.isWTTripleWitness
    rw [hD₁_cast]; dsimp [σ₁, m₁]; linarith [le_max_left 0 (2 * υ' - ((a_l : ℝ) + 1) / s)]
  have hlb2 : ((#A : ℝ) - ((j.1 : ℝ) + 1)) ^ 2 / (σ₂ + α') ≤
      ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (fatIndicator A₂ s) (tilde (w i)) x ^ 2 := by
    have hc2 : (#B₂ : ℝ) = (#A : ℝ) - ((j.1 : ℝ) + 1) := by
      rw [hB₂_card, hcard2, Nat.cast_sub hj.le]; push_cast; rfl
    have htrans :
        ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (fatIndicator B₂ s) (tilde (w i)) x ^ 2 =
          ∑ i : Fin K, p i * ∫ x : ℝ, Real.realConv (fatIndicator A₂ s) (tilde (w i)) x ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_realConv_fatIndicator_image_add_sq A₂ (-a_l1) hs_pos (tilde (w i))]
    rw [← hc2, ← htrans]
    refine card_sq_div_le_expected_sq_realConv hB₂_Icc hs_pos ?_ hw₂.isWTTripleWitness
    rw [hD₂_cast, show (a_k : ℝ) - (a_l1 : ℝ) + 1 = (a_k : ℝ) + 1 - (a_l1 : ℝ) by ring]
    dsimp [σ₂, m₂]; linarith [le_max_left 0 (2 * υ' - ((a_k : ℝ) + 1 - (a_l1 : ℝ)) / s)]
  exact (add_le_add hlb1 hlb2).trans
    ((sum_sq_realConv_split_le hdisj hunion hs_pos hw₁).trans
      (expected_sq_realConv_fatIndicator_le_add hA_ne hG hs_pos hw₁.isWTTripleWitness))

private lemma sqrt_add_le_sqrt_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
  nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]

private lemma quadratic_abs_Y_le {A_q D₁ D₂ K5 d : ℝ}
    (hAq : 0 < A_q) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hK5 : 0 < K5)
    (hd0 : 0 < d) (hd1 : d < 1)
    (hineq : d ^ 2 * K5 / D₁ + (1 - d) ^ 2 * K5 / D₂ ≤ A_q) :
    let S := D₁ + D₂
    let M := A_q * S - K5
    0 ≤ M ∧ |D₁ - d * S| ≤ Real.sqrt (d * (1 - d) * S * (M / A_q)) + M / A_q := by
  intro S M
  have hclear : d ^ 2 * K5 * D₂ + (1 - d) ^ 2 * K5 * D₁ ≤ A_q * D₁ * D₂ := by
    have hmul := mul_le_mul_of_nonneg_right hineq (mul_pos hD₁ hD₂).le
    have hL : (d ^ 2 * K5 / D₁ + (1 - d) ^ 2 * K5 / D₂) * (D₁ * D₂) =
        d ^ 2 * K5 * D₂ + (1 - d) ^ 2 * K5 * D₁ := by field_simp [hD₁.ne', hD₂.ne']
    linarith
  have hM_nn : 0 ≤ M := by
    have hcs : D₁ * D₂ ≤ (d ^ 2 * D₂ + (1 - d) ^ 2 * D₁) * S := by
      have hid : (d ^ 2 * D₂ + (1 - d) ^ 2 * D₁) * S - D₁ * D₂ =
          (d * D₂ - (1 - d) * D₁) ^ 2 := by dsimp [S]; ring
      nlinarith [sq_nonneg (d * D₂ - (1 - d) * D₁)]
    have h1 : K5 * (D₁ * D₂) ≤ (A_q * S) * (D₁ * D₂) :=
      calc K5 * (D₁ * D₂)
          ≤ K5 * ((d ^ 2 * D₂ + (1 - d) ^ 2 * D₁) * S) := mul_le_mul_of_nonneg_left hcs hK5.le
        _ = (d ^ 2 * K5 * D₂ + (1 - d) ^ 2 * K5 * D₁) * S := by ring
        _ ≤ (A_q * D₁ * D₂) * S := mul_le_mul_of_nonneg_right hclear (add_pos hD₁ hD₂).le
        _ = (A_q * S) * (D₁ * D₂) := by ring
    have h2 : K5 ≤ A_q * S := le_of_mul_le_mul_right h1 (mul_pos hD₁ hD₂)
    dsimp [M]; linarith
  refine ⟨hM_nn, ?_⟩
  let Y : ℝ := D₁ - d * S
  let q : ℝ := M / A_q
  have hq_nn : 0 ≤ q := div_nonneg hM_nn hAq.le
  have hquad : A_q * Y ^ 2 - (1 - 2 * d) * M * Y ≤ d * (1 - d) * S * M := by
    have hquad_id : A_q * Y ^ 2 - (1 - 2 * d) * M * Y =
        d * (1 - d) * S * M - (A_q * D₁ * D₂ - d ^ 2 * K5 * D₂ - (1 - d) ^ 2 * K5 * D₁) := by
      dsimp [Y, S, M]; ring
    linarith
  have hquad_div : Y ^ 2 - (1 - 2 * d) * q * Y ≤ d * (1 - d) * S * q := by
    have h1 := div_le_div_of_nonneg_right hquad hAq.le
    have hL : (A_q * Y ^ 2 - (1 - 2 * d) * M * Y) / A_q = Y ^ 2 - (1 - 2 * d) * q * Y := by
      dsimp [q]; field_simp [hAq.ne']
    have hR : (d * (1 - d) * S * M) / A_q = d * (1 - d) * S * q := by dsimp [q]; ring
    linarith
  let c : ℝ := (1 - 2 * d) * q / 2
  have hsq : (Y - c) ^ 2 ≤ d * (1 - d) * S * q + c ^ 2 := by
    have hid : (Y - c) ^ 2 = Y ^ 2 - (1 - 2 * d) * q * Y + c ^ 2 := by dsimp [c]; ring
    linarith
  have habs_sub : |Y - c| ≤ Real.sqrt (d * (1 - d) * S * q) + |c| := by
    have hnn : 0 ≤ d * (1 - d) * S * q :=
      mul_nonneg (mul_nonneg (mul_nonneg hd0.le (by linarith)) (add_pos hD₁ hD₂).le) hq_nn
    exact (Real.abs_le_sqrt hsq).trans
      ((sqrt_add_le_sqrt_add hnn (sq_nonneg c)).trans (by rw [Real.sqrt_sq_eq_abs]))
  have h2c : 2 * |c| ≤ q := by
    have hc_abs : |c| = |1 - 2 * d| * q / 2 := by
      dsimp [c]; rw [abs_div, abs_mul, abs_of_nonneg hq_nn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h12d : |1 - 2 * d| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hc_abs]; nlinarith
  have htri : |Y| ≤ |Y - c| + |c| := by
    simpa only [sub_add_cancel] using abs_add_le (Y - c) c
  linarith

private lemma uniform_dist_S_M_bounds {υ' α' β' b g W₀ k r a_k m₁ m₂ : ℝ}
    (hυ' : 0 < υ') (hα' : 0 < α') (hβ' : 0 < β') (hg : 0 < g)
    (hW₀_eq : β' / g + 2 * α' * g - b = W₀) (hW₀_pos : 0 < W₀)
    (hk1 : 1 ≤ k) (hr_ge1 : 1 ≤ r) (hr_sq : r ^ 2 = k)
    (hm₁0 : 0 ≤ m₁) (hm₁u : m₁ ≤ 2 * υ') (hm₂0 : 0 ≤ m₂) (hm₂u : m₂ ≤ 2 * υ')
    (hb : a_k ≤ (k ^ 2 - b * (k * r)) / g) :
    let s := k * r
    let C_S := 4 * υ' + 2 * α' + |b| / g + 1
    let C_rem := g + β' * C_S
    let S := a_k + 1 + (m₁ + m₂ + 2 * α') * s
    let A_q := g * r + β'
    let M := A_q * S - k ^ 2 * r
    S ≤ k ^ 2 / g + C_S * s ∧
      M / A_q ≤ ((W₀ + g * (m₁ + m₂)) / g) * s + (C_rem / g) * k := by
  intro s C_S C_rem S A_q M
  have hk_pos : 0 < k := by linarith
  have hr_pos : 0 < r := by linarith
  have hs_pos : 0 < s := mul_pos hk_pos hr_pos
  have hs_ge1 : 1 ≤ s := one_le_mul_of_one_le_of_one_le hk1 hr_ge1
  have hr_le_s : r ≤ s := by dsimp [s]; nlinarith
  have hnegb : -b / g ≤ |b| / g := div_le_div_of_nonneg_right (neg_le_abs b) hg.le
  have hsub_CS : 1 + (m₁ + m₂ + 2 * α' + (-b / g)) * s ≤ C_S * s := by
    have hcoeff : m₁ + m₂ + 2 * α' + (-b / g) + 1 ≤ C_S := by dsimp [C_S]; linarith
    linarith [mul_le_mul_of_nonneg_right hcoeff hs_pos.le]
  have hS_ub : S ≤ k ^ 2 / g + C_S * s := by
    have h1 : (k ^ 2 - b * s) / g = k ^ 2 / g + (-b / g) * s := by ring
    dsimp [S]; linarith
  refine ⟨hS_ub, ?_⟩
  have hAq_pos : 0 < A_q := by dsimp [A_q]; positivity
  have hM_ub : M ≤ (W₀ + g * (m₁ + m₂)) * k ^ 2 + C_rem * s := by
    have hS_hb : S ≤ (k ^ 2 - b * s) / g + 1 + (m₁ + m₂ + 2 * α') * s := by dsimp [S]; linarith
    have h1 : M ≤ A_q * ((k ^ 2 - b * s) / g + 1 + (m₁ + m₂ + 2 * α') * s) - k ^ 2 * r := by
      dsimp [M]; exact sub_le_sub_right (mul_le_mul_of_nonneg_left hS_hb hAq_pos.le) _
    have h_rs : r * s = k ^ 2 := by dsimp [s]; rw [mul_left_comm, ← sq, hr_sq, sq]
    have h_gr_s : g * r * ((k ^ 2 - b * s) / g) = k ^ 2 * r - b * k ^ 2 := by
      calc g * r * ((k ^ 2 - b * s) / g) = r * (k ^ 2 - b * s) := by field_simp [hg.ne']
        _ = k ^ 2 * r - b * (r * s) := by ring
        _ = k ^ 2 * r - b * k ^ 2 := by rw [h_rs]
    have h_gr_m : g * r * ((m₁ + m₂ + 2 * α') * s) = (2 * α' * g + g * (m₁ + m₂)) * k ^ 2 := by
      calc g * r * ((m₁ + m₂ + 2 * α') * s) = g * (m₁ + m₂ + 2 * α') * (r * s) := by ring
        _ = (2 * α' * g + g * (m₁ + m₂)) * k ^ 2 := by rw [h_rs]; ring
    have h_b_s : β' * ((k ^ 2 - b * s) / g) = (β' / g) * k ^ 2 + β' * ((-b / g) * s) := by ring
    have hexpand : A_q * ((k ^ 2 - b * s) / g + 1 + (m₁ + m₂ + 2 * α') * s) - k ^ 2 * r =
        (β' / g + 2 * α' * g - b + g * (m₁ + m₂)) * k ^ 2 +
          (g * r + β' * (1 + (m₁ + m₂ + 2 * α' + (-b / g)) * s)) := by
      have hsplit : A_q * ((k ^ 2 - b * s) / g + 1 + (m₁ + m₂ + 2 * α') * s) =
          g * r * ((k ^ 2 - b * s) / g) + g * r + g * r * ((m₁ + m₂ + 2 * α') * s) +
            β' * ((k ^ 2 - b * s) / g) + β' * (1 + (m₁ + m₂ + 2 * α') * s) := by dsimp [A_q]; ring
      rw [hsplit, h_gr_s, h_gr_m, h_b_s]; ring
    have hrem : g * r + β' * (1 + (m₁ + m₂ + 2 * α' + (-b / g)) * s) ≤ C_rem * s := by
      dsimp [C_rem]
      linarith [mul_le_mul_of_nonneg_left hsub_CS hβ'.le, mul_le_mul_of_nonneg_left hr_le_s hg.le]
    rw [hW₀_eq] at hexpand; linarith [h1, hexpand, hrem]
  have hgr_pos : 0 < g * r := mul_pos hg hr_pos
  have hgr_le : g * r ≤ A_q := by dsimp [A_q]; linarith
  have hCrem_pos : 0 < C_rem := by dsimp [C_rem, C_S]; positivity
  have hW_pos : 0 < W₀ + g * (m₁ + m₂) := by nlinarith
  have hdiv1 : M / A_q ≤ ((W₀ + g * (m₁ + m₂)) * k ^ 2 + C_rem * s) / (g * r) :=
    (div_le_div_of_nonneg_right hM_ub hAq_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hgr_pos hgr_le)
  have hdiv_eq : ((W₀ + g * (m₁ + m₂)) * k ^ 2 + C_rem * s) / (g * r) =
      ((W₀ + g * (m₁ + m₂)) / g) * s + (C_rem / g) * k := by
    rw [show k ^ 2 = s * r by dsimp [s]; rw [mul_assoc, ← sq, hr_sq, sq]]
    dsimp [s]; field_simp [hg.ne', hr_pos.ne']
  linarith

private lemma uniform_dist_step_bound
    {υ' α' β' b g W₀ k a_l a_k d m₁ m₂ C_S C_rem W_max C_err C₁ : ℝ}
    (hυ' : 0 < υ') (hα' : 0 < α') (hβ' : 0 < β') (hg : 0 < g)
    (hW₀_eq : β' / g + 2 * α' * g - b = W₀) (hW₀_pos : 0 < W₀)
    (hCS_eq : C_S = 4 * υ' + 2 * α' + |b| / g + 1)
    (hCrem_eq : C_rem = g + β' * C_S)
    (hWmax_eq : W_max = W₀ + 4 * g * υ')
    (hCerr_eq : C_err = C_rem / g ^ 2 + C_S * W_max / g + C_S * C_rem / g)
    (hC1_eq : C₁ = Real.sqrt C_err + (W_max + C_rem) / g + (1 + 2 * υ' + α'))
    (hk1 : 1 ≤ k) (hd0 : 0 < d) (hd1 : d < 1)
    (hm₁0 : 0 ≤ m₁) (hm₁u : m₁ ≤ 2 * υ') (hm₂0 : 0 ≤ m₂) (hm₂u : m₂ ≤ 2 * υ')
    (ha_l0 : 0 ≤ a_l) (ha_lk : a_l ≤ a_k)
    (hb : a_k ≤ (k ^ 2 - b * (k * Real.sqrt k)) / g)
    (hsplit : (d * k) ^ 2 / ((a_l + 1) / (k * Real.sqrt k) + m₁ + α') +
      ((1 - d) * k) ^ 2 / ((a_k - a_l) / (k * Real.sqrt k) + m₂ + α') ≤
        g * (k * Real.sqrt k) + k * β') :
    |a_l - d * a_k| ≤
      (Real.sqrt (d * (1 - d) * (W₀ + g * (m₁ + m₂))) / g) * k ^ (7 / 4 : ℝ) +
        C₁ * k ^ (3 / 2 : ℝ) := by
  have hk_pos : 0 < k := by linarith only [hk1]
  set r : ℝ := Real.sqrt k
  set s : ℝ := k * r
  have hr_ge1 : 1 ≤ r := Real.one_le_sqrt.mpr hk1
  have hr_pos : 0 < r := by linarith only [hr_ge1]
  have hr_sq : r ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hs_pos : 0 < s := mul_pos hk_pos hr_pos
  have hs_ge1 : 1 ≤ s := one_le_mul_of_one_le_of_one_le hk1 hr_ge1
  have hs_eq_rpow : s = k ^ (3 / 2 : ℝ) := by
    rw [rpow_three_halves hk_pos.le, pow_succ', hr_sq, mul_comm]
  have hk_le_s : k ≤ s := le_mul_of_one_le_right hk_pos.le hr_ge1
  have hks_eq : k ^ 3 = s ^ 2 := by dsimp [s]; rw [mul_pow, hr_sq]; ring
  have hsqrt_k2s : Real.sqrt (k ^ 2 * s) = k ^ (7 / 4 : ℝ) := by
    have hpow : (k ^ (7 / 4 : ℝ)) ^ 2 = k ^ 2 * s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, hs_eq_rpow,
        ← Real.rpow_natCast k 2, ← Real.rpow_add hk_pos]
      norm_num
    rw [← hpow, Real.sqrt_sq (Real.rpow_nonneg hk_pos.le _)]
  let A_q : ℝ := g * r + β'
  let D₁ : ℝ := a_l + 1 + (m₁ + α') * s
  let D₂ : ℝ := a_k - a_l + (m₂ + α') * s
  let K5 : ℝ := k ^ 2 * r
  have hAq_pos : 0 < A_q := add_pos (mul_pos hg hr_pos) hβ'
  have hD₁_pos : 0 < D₁ := by
    dsimp [D₁]; linarith only [ha_l0, mul_pos (add_pos_of_nonneg_of_pos hm₁0 hα') hs_pos]
  have hD₂_pos : 0 < D₂ := by
    dsimp [D₂]; linarith only [ha_lk, mul_pos (add_pos_of_nonneg_of_pos hm₂0 hα') hs_pos]
  have hK5_pos : 0 < K5 := mul_pos (sq_pos_of_pos hk_pos) hr_pos
  have hineq : d ^ 2 * K5 / D₁ + (1 - d) ^ 2 * K5 / D₂ ≤ A_q := by
    rw [show (a_l + 1) / s + m₁ + α' = D₁ / s by dsimp [D₁]; field_simp [hs_pos.ne']; ring,
      show (a_k - a_l) / s + m₂ + α' = D₂ / s by dsimp [D₂]; field_simp [hs_pos.ne']; ring]
      at hsplit
    have hdiv := div_le_div_of_nonneg_right hsplit hk_pos.le
    have hL : ((d * k) ^ 2 / (D₁ / s) + ((1 - d) * k) ^ 2 / (D₂ / s)) / k =
        d ^ 2 * K5 / D₁ + (1 - d) ^ 2 * K5 / D₂ := by
      dsimp [K5, s]; field_simp [hk_pos.ne', hr_pos.ne', hD₁_pos.ne', hD₂_pos.ne']
    have hR : (g * s + k * β') / k = A_q := by dsimp [A_q, s]; field_simp [hk_pos.ne']
    linarith only [hdiv, hL, hR]
  obtain ⟨hM_nn, hY_le⟩ := quadratic_abs_Y_le hAq_pos hD₁_pos hD₂_pos hK5_pos hd0 hd1 hineq
  let S : ℝ := D₁ + D₂
  let M : ℝ := A_q * S - K5
  let q : ℝ := M / A_q
  have hq_nn : 0 ≤ q := div_nonneg hM_nn hAq_pos.le
  have hS_eq : S = a_k + 1 + (m₁ + m₂ + 2 * α') * s := by dsimp [S, D₁, D₂]; ring
  obtain ⟨hS_ub0, hq_ub0⟩ := uniform_dist_S_M_bounds hυ' hα' hβ' hg hW₀_eq hW₀_pos hk1 hr_ge1
    hr_sq hm₁0 hm₁u hm₂0 hm₂u hb
  have hS_ub : S ≤ k ^ 2 / g + C_S * s := by rw [hS_eq, hCS_eq]; exact hS_ub0
  have hq_ub : q ≤ ((W₀ + g * (m₁ + m₂)) / g) * s + (C_rem / g) * k := by
    dsimp [q, M, A_q, K5]; rw [hS_eq, hCrem_eq, hCS_eq]; exact hq_ub0
  have hCS_pos : 0 < C_S := by
    rw [hCS_eq]; linarith only [hυ', hα', div_nonneg (abs_nonneg b) hg.le]
  have hCrem_pos : 0 < C_rem := by rw [hCrem_eq]; exact add_pos hg (mul_pos hβ' hCS_pos)
  have hW_pos : 0 < W₀ + g * (m₁ + m₂) :=
    add_pos_of_pos_of_nonneg hW₀_pos (mul_nonneg hg.le (add_nonneg hm₁0 hm₂0))
  have hW_le : W₀ + g * (m₁ + m₂) ≤ W_max := by
    have hgm : g * (m₁ + m₂) ≤ 4 * g * υ' := by
      have h1 : m₁ + m₂ ≤ 4 * υ' := by linarith only [hm₁u, hm₂u]
      linarith only [mul_le_mul_of_nonneg_left h1 hg.le]
    rw [hWmax_eq]; linarith only [hgm]
  have hCerr_nn : 0 ≤ C_err := by
    have hWmax_nn : 0 ≤ W_max := hW_pos.le.trans hW_le
    rw [hCerr_eq]
    exact add_nonneg
      (add_nonneg (div_nonneg hCrem_pos.le (sq_nonneg g))
        (div_nonneg (mul_nonneg hCS_pos.le hWmax_nn) hg.le))
      (div_nonneg (mul_nonneg hCS_pos.le hCrem_pos.le) hg.le)
  have hq_s : q ≤ ((W_max + C_rem) / g) * s := by
    have h1 : ((W₀ + g * (m₁ + m₂)) / g) * s + (C_rem / g) * k ≤
        (W_max / g) * s + (C_rem / g) * s :=
      add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hW_le hg.le) hs_pos.le)
        (mul_le_mul_of_nonneg_left hk_le_s (div_nonneg hCrem_pos.le hg.le))
    have h2 : (W_max / g) * s + (C_rem / g) * s = ((W_max + C_rem) / g) * s := by ring
    linarith only [hq_ub, h1, h2]
  have hSq_ub : d * (1 - d) * S * q ≤
      (d * (1 - d) * (W₀ + g * (m₁ + m₂)) / g ^ 2) * (k ^ 2 * s) + C_err * s ^ 2 := by
    have hprod : S * q ≤
        (k ^ 2 / g + C_S * s) * (((W₀ + g * (m₁ + m₂)) / g) * s + (C_rem / g) * k) :=
      mul_le_mul hS_ub hq_ub hq_nn
        (add_nonneg (div_nonneg (sq_nonneg k) hg.le) (mul_nonneg hCS_pos.le hs_pos.le))
    have hexp : (k ^ 2 / g + C_S * s) * (((W₀ + g * (m₁ + m₂)) / g) * s + (C_rem / g) * k) =
        ((W₀ + g * (m₁ + m₂)) / g ^ 2) * (k ^ 2 * s) + (C_rem / g ^ 2) * k ^ 3 +
          (C_S * (W₀ + g * (m₁ + m₂)) / g) * s ^ 2 + (C_S * C_rem / g) * (s * k) := by ring
    have hSq1 : S * q ≤ ((W₀ + g * (m₁ + m₂)) / g ^ 2) * (k ^ 2 * s) + C_err * s ^ 2 := by
      have h1 : (C_rem / g ^ 2) * k ^ 3 = (C_rem / g ^ 2) * s ^ 2 := by rw [hks_eq]
      have h2 : (C_S * (W₀ + g * (m₁ + m₂)) / g) * s ^ 2 ≤ (C_S * W_max / g) * s ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW_le hCS_pos.le) hg.le)
          (sq_nonneg s)
      have h3 : (C_S * C_rem / g) * (s * k) ≤ (C_S * C_rem / g) * s ^ 2 :=
        mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_left hk_le_s hs_pos.le)
          (div_nonneg (mul_nonneg hCS_pos.le hCrem_pos.le) hg.le)
      have h4 : (C_rem / g ^ 2) * s ^ 2 + (C_S * W_max / g) * s ^ 2 +
          (C_S * C_rem / g) * s ^ 2 = C_err * s ^ 2 := by rw [hCerr_eq]; ring
      linarith only [hprod, hexp, h1, h2, h3, h4]
    have hd_prod_nn : 0 ≤ d * (1 - d) := mul_nonneg hd0.le (by linarith only [hd1])
    have hd_prod_le1 : d * (1 - d) ≤ 1 :=
      (mul_le_mul hd1.le (by linarith only [hd0]) (by linarith only [hd1]) zero_le_one).trans_eq
        (one_mul 1)
    have hCerr_s2 : 0 ≤ C_err * s ^ 2 := mul_nonneg hCerr_nn (sq_nonneg s)
    calc d * (1 - d) * S * q = (d * (1 - d)) * (S * q) := by ring
      _ ≤ (d * (1 - d)) * (((W₀ + g * (m₁ + m₂)) / g ^ 2) * (k ^ 2 * s) + C_err * s ^ 2) :=
            mul_le_mul_of_nonneg_left hSq1 hd_prod_nn
      _ = (d * (1 - d) * (W₀ + g * (m₁ + m₂)) / g ^ 2) * (k ^ 2 * s) +
            (d * (1 - d)) * (C_err * s ^ 2) := by ring
      _ ≤ (d * (1 - d) * (W₀ + g * (m₁ + m₂)) / g ^ 2) * (k ^ 2 * s) + 1 * (C_err * s ^ 2) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hd_prod_le1 hCerr_s2)
      _ = (d * (1 - d) * (W₀ + g * (m₁ + m₂)) / g ^ 2) * (k ^ 2 * s) + C_err * s ^ 2 := by ring
  have hsqrt_ub : Real.sqrt (d * (1 - d) * S * q) ≤
      (Real.sqrt (d * (1 - d) * (W₀ + g * (m₁ + m₂))) / g) * k ^ (7 / 4 : ℝ) +
        Real.sqrt C_err * s := by
    have hd_prod_nn : 0 ≤ d * (1 - d) := mul_nonneg hd0.le (by linarith only [hd1])
    have hlead_nn : 0 ≤ (d * (1 - d) * (W₀ + g * (m₁ + m₂)) / g ^ 2) * (k ^ 2 * s) :=
      mul_nonneg (div_nonneg (mul_nonneg hd_prod_nn hW_pos.le) (sq_nonneg g))
        (mul_nonneg (sq_nonneg k) hs_pos.le)
    have h1 := (Real.sqrt_le_sqrt hSq_ub).trans
      (sqrt_add_le_sqrt_add hlead_nn (mul_nonneg hCerr_nn (sq_nonneg s)))
    have hlead : Real.sqrt ((d * (1 - d) * (W₀ + g * (m₁ + m₂)) / g ^ 2) * (k ^ 2 * s)) =
        (Real.sqrt (d * (1 - d) * (W₀ + g * (m₁ + m₂))) / g) * k ^ (7 / 4 : ℝ) := by
      rw [Real.sqrt_mul (div_nonneg (mul_nonneg hd_prod_nn hW_pos.le) (sq_nonneg g)),
        Real.sqrt_div (mul_nonneg hd_prod_nn hW_pos.le), Real.sqrt_sq hg.le, hsqrt_k2s]
    have herr : Real.sqrt (C_err * s ^ 2) = Real.sqrt C_err * s := by
      rw [Real.sqrt_mul hCerr_nn, Real.sqrt_sq hs_pos.le]
    linarith only [h1, hlead, herr]
  have hdiff_XY : |(D₁ - d * S) - (a_l - d * a_k)| ≤ (1 + 2 * υ' + α') * s := by
    rw [show (D₁ - d * S) - (a_l - d * a_k) =
      (1 - d) * (1 + (m₁ + α') * s) - d * ((m₂ + α') * s) by dsimp [D₁, S, D₂]; ring]
    have hu_nn : 0 ≤ (1 - d) * (1 + (m₁ + α') * s) :=
      mul_nonneg (by linarith only [hd1])
        (add_nonneg zero_le_one (mul_nonneg (add_nonneg hm₁0 hα'.le) hs_pos.le))
    have hv_nn : 0 ≤ d * ((m₂ + α') * s) :=
      mul_nonneg hd0.le (mul_nonneg (add_nonneg hm₂0 hα'.le) hs_pos.le)
    have habs : |(1 - d) * (1 + (m₁ + α') * s) - d * ((m₂ + α') * s)| ≤
        (1 - d) * (1 + (m₁ + α') * s) + d * ((m₂ + α') * s) :=
      abs_le.mpr ⟨by linarith only [hu_nn, hv_nn], by linarith only [hu_nn, hv_nn]⟩
    have h1 : 1 + (m₁ + α') * s ≤ (1 + 2 * υ' + α') * s := by
      linarith only [mul_le_mul_of_nonneg_right (by linarith only [hm₁u] : m₁ + α' ≤ 2 * υ' + α')
        hs_pos.le, hs_ge1]
    have h2 : (m₂ + α') * s ≤ (1 + 2 * υ' + α') * s :=
      mul_le_mul_of_nonneg_right (by linarith only [hm₂u]) hs_pos.le
    exact habs.trans (by
      linarith only [mul_le_mul_of_nonneg_left h1 (by linarith only [hd1] : 0 ≤ 1 - d),
        mul_le_mul_of_nonneg_left h2 hd0.le])
  have hX_tri : |a_l - d * a_k| ≤ |D₁ - d * S| + |(D₁ - d * S) - (a_l - d * a_k)| := by
    simpa only [sub_sub_cancel] using abs_sub (D₁ - d * S) ((D₁ - d * S) - (a_l - d * a_k))
  have hC1_mul : Real.sqrt C_err * s + ((W_max + C_rem) / g) * s + (1 + 2 * υ' + α') * s =
      C₁ * s := by rw [hC1_eq]; ring
  rw [← hs_eq_rpow]
  linarith only [hX_tri, hY_le, hsqrt_ub, hq_s, hdiff_XY, hC1_mul]

private lemma two_mul_upsilon_mul_rpow_le_addDiam {γ : ℕ} (hγ : 1 ≤ γ) {S : Finset ℤ}
    (hG : IsAddGolomb γ (S : Set ℤ)) {υ' k : ℝ}
    (hk256 : 256 ≤ k) (hkγ : ((γ : ℝ) + 1) ^ 2 ≤ k)
    (hkυ : (4 * (γ : ℝ) * υ') ^ 4 ≤ k) (hS_card : k ^ (7 / 8 : ℝ) < (#S : ℝ)) :
    2 * υ' * k ^ (3 / 2 : ℝ) ≤ (addDiam S : ℝ) := by
  have hg_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  have hk_ge1 : 1 ≤ k := by linarith
  have hk_pos : 0 < k := by linarith
  have hhalf_le : k ^ (1 / 2 : ℝ) ≤ k ^ (7 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
  have h16_le : (16 : ℝ) ≤ k ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hγ1_le : (γ : ℝ) + 1 ≤ k ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hkγ
  have hγ_lt_S : γ < #S := by exact_mod_cast (show (γ : ℝ) < (#S : ℝ) by linarith)
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by linarith
  have het := addDiam_gt_erdosTuran hγ hγ_lt_S hG
  have h4_le_sqrtS : 4 ≤ Real.sqrt (#S : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hS_pow : (#S : ℝ) ^ (3 / 2 : ℝ) = (#S : ℝ) * Real.sqrt (#S : ℝ) := by
    rw [rpow_three_halves hS_pos.le, pow_succ', Real.sq_sqrt hS_pos.le, mul_comm]
  have hhalf_S2 : (#S : ℝ) ^ 2 / 2 ≤ (#S : ℝ) ^ 2 - 2 * (#S : ℝ) ^ (3 / 2 : ℝ) := by
    rw [hS_pow]; nlinarith [Real.sq_sqrt hS_pos.le]
  have hk74_le_S2 : k ^ (7 / 4 : ℝ) ≤ (#S : ℝ) ^ 2 := by
    rw [show k ^ (7 / 4 : ℝ) = (k ^ (7 / 8 : ℝ)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hk_pos.le _) hS_card.le 2
  have hk14_ge : 4 * (γ : ℝ) * υ' ≤ k ^ (1 / 4 : ℝ) := by
    have hpow : (k ^ (1 / 4 : ℝ)) ^ 4 = k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (Real.rpow_nonneg hk_pos.le _) (by norm_num : 4 ≠ 0), hpow, hkυ]
  have h1 : 2 * υ' * k ^ (3 / 2 : ℝ) ≤ k ^ (7 / 4 : ℝ) / (2 * (γ : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hk14_ge (Real.rpow_nonneg hk_pos.le (3 / 2 : ℝ))
    rw [← Real.rpow_add hk_pos, show (1 / 4 : ℝ) + 3 / 2 = 7 / 4 by norm_num] at hmul
    linarith
  have h2 : k ^ (7 / 4 : ℝ) / (2 * (γ : ℝ)) ≤
      ((#S : ℝ) ^ 2 - 2 * (#S : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) :=
    calc k ^ (7 / 4 : ℝ) / (2 * (γ : ℝ))
        ≤ (#S : ℝ) ^ 2 / (2 * (γ : ℝ)) := div_le_div_of_nonneg_right hk74_le_S2 (by positivity)
      _ = ((#S : ℝ) ^ 2 / 2) / (γ : ℝ) := by ring
      _ ≤ ((#S : ℝ) ^ 2 - 2 * (#S : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) :=
            div_le_div_of_nonneg_right hhalf_S2 hg_pos.le
  linarith [h1, h2, het]

private lemma d_mul_one_sub_le_delta_add_inv {δ k d : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hk : 0 < k) (hd0 : 0 < d) (hd1 : d < 1)
    (hmin : min (d * k) ((1 - d) * k) ≤ δ * (k + 1)) :
    d * (1 - d) ≤ δ * (1 - δ) + 1 / k := by
  let m : ℝ := min d (1 - d)
  have hm_prod : m * (1 - m) = d * (1 - d) := by
    dsimp [m]; rcases le_total d (1 - d) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; ring
  have hm_le_half : m ≤ 1 / 2 := by
    dsimp [m]; rcases le_total d (1 - d) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hm_le_δ : m ≤ δ + δ / k := by
    have hdiv : m ≤ δ * (k + 1) / k :=
      (le_div_iff₀ hk).mpr (min_mul_of_nonneg d (1 - d) hk.le ▸ hmin)
    linarith [show δ * (k + 1) / k = δ + δ / k by field_simp [hk.ne']]
  have h1mδ_nn : 0 ≤ 1 - m - δ := by linarith
  have h1mδ_le1 : 1 - m - δ ≤ 1 := by linarith [show 0 ≤ m from le_min hd0.le (by linarith)]
  have hid : m * (1 - m) - δ * (1 - δ) = (m - δ) * (1 - m - δ) := by ring
  rw [← hm_prod]
  rcases le_or_gt m δ with hle | hgt
  · linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : m - δ ≤ 0) h1mδ_nn,
      div_nonneg zero_le_one hk.le]
  · have hsub_le : m - δ ≤ 1 / k := by
      linarith [div_le_div_of_nonneg_right (by linarith : δ ≤ 1) hk.le]
    have hprod_le : (m - δ) * (1 - m - δ) ≤ 1 / k :=
      (mul_le_mul hsub_le h1mδ_le1 h1mδ_nn (div_nonneg zero_le_one hk.le)).trans_eq (mul_one _)
    linarith

private lemma abs_orderEmbOfFin_sub_le_addDiam {A : Finset ℤ} (hA_ne : A.Nonempty)
    (hmin : A.min' hA_ne = 0) (j : Fin #A) :
    |(A.orderEmbOfFin rfl j : ℝ) -
        (((j.1 : ℝ) + 1) / (#A : ℝ)) *
          (A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ : ℝ)| ≤
      (addDiam A : ℝ) := by
  have hk_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA_ne.card_pos
  have ha_last : (A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ : ℝ) =
      (addDiam A : ℝ) := by
    rw [orderEmbOfFin_last_eq_max' hA_ne, addDiam_real hA_ne, hmin]; simp
  have ha_nn : (0 : ℝ) ≤ (A.orderEmbOfFin rfl j : ℝ) := by
    exact_mod_cast (hmin ▸ min'_le A _ (orderEmbOfFin_mem A rfl j) : 0 ≤ A.orderEmbOfFin rfl j)
  have ha_le : (A.orderEmbOfFin rfl j : ℝ) ≤ (addDiam A : ℝ) := by
    have : A.orderEmbOfFin rfl j ≤ (addDiam A : ℤ) := by
      rw [coe_addDiam hA_ne, hmin, sub_zero]; exact le_max' A _ (orderEmbOfFin_mem A rfl j)
    exact_mod_cast this
  have hd_nn : 0 ≤ ((j.1 : ℝ) + 1) / (#A : ℝ) := by positivity
  have hd_le1 : ((j.1 : ℝ) + 1) / (#A : ℝ) ≤ 1 := by
    rw [div_le_one hk_pos]; exact_mod_cast j.isLt
  rw [ha_last]
  exact abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (addDiam A)],
    by nlinarith [Nat.cast_nonneg (α := ℝ) (addDiam A)]⟩

private lemma uniform_dist_large_k_small_split
    {υ' g W₀ L₀ W_max C₁ C k d m₁ m₂ x_abs : ℝ}
    (hg : 0 < g) (hW₀_pos : 0 < W₀) (hL₀_pos : 0 < L₀)
    (hWmax_eq : W_max = W₀ + 4 * g * υ')
    (hC1_le : C₁ + Real.sqrt W₀ / g + 1 ≤ C)
    (hk_pos : 0 < k) (hd0 : 0 < d) (hd1 : d < 1)
    (hm₁0 : 0 ≤ m₁) (hm₁u : m₁ ≤ 2 * υ') (hm₂0 : 0 ≤ m₂) (hm₂u : m₂ ≤ 2 * υ')
    (hstep : x_abs ≤ (Real.sqrt (d * (1 - d) * (W₀ + g * (m₁ + m₂))) / g) * k ^ (7 / 4 : ℝ) +
      C₁ * k ^ (3 / 2 : ℝ))
    (hkK1 : (W_max / (g * L₀) ^ 2 + 1) ^ 8 ≤ k)
    (hsmall : min (d * k) ((1 - d) * k) ≤ k ^ (7 / 8 : ℝ)) :
    x_abs < k ^ (7 / 4 : ℝ) * L₀ + C * k ^ (3 / 2 : ℝ) := by
  have hs_pos : 0 < k ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  have hk74_pos : 0 < k ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  have hpos18 : 0 < k ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  have hd_prod_le : d * (1 - d) ≤ 1 / k ^ (1 / 8 : ℝ) := by
    have hmin_d : min d (1 - d) ≤ k ^ (7 / 8 : ℝ) / k := by
      rw [le_div_iff₀ hk_pos, min_mul_of_nonneg d (1 - d) hk_pos.le]; exact hsmall
    have hprod_le_min : d * (1 - d) ≤ min d (1 - d) :=
      le_min (mul_le_of_le_one_right hd0.le (by linarith only [hd0]))
        (mul_le_of_le_one_left (by linarith only [hd1]) hd1.le)
    have hpow_eq : k ^ (7 / 8 : ℝ) / k = 1 / k ^ (1 / 8 : ℝ) := by
      have hmul : k ^ (7 / 8 : ℝ) * k ^ (1 / 8 : ℝ) = k := by
        rw [← Real.rpow_add hk_pos]; norm_num
      field_simp [hk_pos.ne', hpos18.ne']; linarith only [hmul]
    linarith only [hmin_d, hprod_le_min, hpow_eq]
  have hk18_gt : W_max / (g * L₀) ^ 2 < k ^ (1 / 8 : ℝ) := by
    have hpow8 : (k ^ (1 / 8 : ℝ)) ^ 8 = k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    have hle : W_max / (g * L₀) ^ 2 + 1 ≤ k ^ (1 / 8 : ℝ) := by
      by_contra hlt; push Not at hlt
      linarith only [hkK1, hpow8,
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg hk_pos.le _) (by norm_num : 8 ≠ 0)]
    linarith only [hle]
  have hlead_lt : Real.sqrt (d * (1 - d) * (W₀ + g * (m₁ + m₂))) / g < L₀ := by
    have hW_nn : 0 ≤ W₀ + g * (m₁ + m₂) :=
      add_nonneg hW₀_pos.le (mul_nonneg hg.le (add_nonneg hm₁0 hm₂0))
    have hW_le : W₀ + g * (m₁ + m₂) ≤ W_max := by
      have hgm : g * (m₁ + m₂) ≤ 4 * g * υ' := by
        have h1 : m₁ + m₂ ≤ 4 * υ' := by linarith only [hm₁u, hm₂u]
        linarith only [mul_le_mul_of_nonneg_left h1 hg.le]
      rw [hWmax_eq]; linarith only [hgm]
    have hd_prod_nn : 0 ≤ d * (1 - d) := mul_nonneg hd0.le (by linarith only [hd1])
    have h1 : d * (1 - d) * (W₀ + g * (m₁ + m₂)) ≤ W_max / k ^ (1 / 8 : ℝ) :=
      (mul_le_mul hd_prod_le hW_le hW_nn (div_nonneg zero_le_one hpos18.le)).trans_eq (by ring)
    have h2 : W_max / k ^ (1 / 8 : ℝ) < (g * L₀) ^ 2 := by
      rw [div_lt_iff₀ hpos18]
      have hsq_pos : 0 < (g * L₀) ^ 2 := sq_pos_of_pos (mul_pos hg hL₀_pos)
      have hmul := mul_lt_mul_of_pos_right hk18_gt hsq_pos
      rw [div_mul_cancel₀ _ hsq_pos.ne'] at hmul; linarith only [hmul]
    have h3 : Real.sqrt (d * (1 - d) * (W₀ + g * (m₁ + m₂))) < g * L₀ := by
      rw [← Real.sqrt_sq (mul_pos hg hL₀_pos).le]
      exact Real.sqrt_lt_sqrt (mul_nonneg hd_prod_nn hW_nn) (h1.trans_lt h2)
    exact (div_lt_iff₀ hg).mpr (by linarith only [h3])
  have hlead_mul : (Real.sqrt (d * (1 - d) * (W₀ + g * (m₁ + m₂))) / g) * k ^ (7 / 4 : ℝ) <
      k ^ (7 / 4 : ℝ) * L₀ := by
    linarith only [mul_lt_mul_of_pos_right hlead_lt hk74_pos]
  have hC1_lt : C₁ * k ^ (3 / 2 : ℝ) ≤ C * k ^ (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right
      (by linarith only [hC1_le, div_nonneg (Real.sqrt_nonneg W₀) hg.le]) hs_pos.le
  linarith only [hstep, hlead_mul, hC1_lt]

private lemma uniform_dist_large_k_finish
    {υ' α' β' b g W₀ L₀ δ C_S C_rem W_max C_err C₁ C : ℝ} {γ : ℕ}
    (hυ' : 0 < υ') (hα' : 0 < α') (hβ' : 0 < β') (hg : 0 < g)
    (hW₀_eq : β' / g + 2 * α' * g - b = W₀) (hW₀_pos : 0 < W₀)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hL₀_eq : L₀ = (Real.sqrt (δ * (1 - δ)) / g) * Real.sqrt W₀) (hL₀_pos : 0 < L₀)
    (hγ : 1 ≤ γ) (hg_eq : g = (γ : ℝ)) (hWT' : IsStrongWTTriple υ' α' β')
    (hCS_eq : C_S = 4 * υ' + 2 * α' + |b| / g + 1)
    (hCrem_eq : C_rem = g + β' * C_S)
    (hWmax_eq : W_max = W₀ + 4 * g * υ')
    (hCerr_eq : C_err = C_rem / g ^ 2 + C_S * W_max / g + C_S * C_rem / g)
    (hC1_eq : C₁ = Real.sqrt C_err + (W_max + C_rem) / g + (1 + 2 * υ' + α'))
    (hC1_le : C₁ + Real.sqrt W₀ / g + 1 ≤ C)
    {A : Finset ℤ} (hA_ne : A.Nonempty) (hmin : A.min' hA_ne = 0)
    (hG : IsAddGolomb γ (A : Set ℤ))
    (hb : (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / g)
    (hk256 : 256 ≤ (#A : ℝ)) (hkγ : (g + 1) ^ 2 ≤ (#A : ℝ))
    (hkυ : (4 * g * υ') ^ 4 ≤ (#A : ℝ))
    (hkK1 : (W_max / (g * L₀) ^ 2 + 1) ^ 8 ≤ (#A : ℝ))
    {j : Fin #A} (hj_lt : j.1 + 1 < #A)
    (hδ_idx : min ((j.1 : ℝ) + 1) ((#A : ℝ) - ((j.1 : ℝ) + 1)) ≤ δ * ((#A : ℝ) + 1)) :
    |(A.orderEmbOfFin rfl j : ℝ) -
        (((j.1 : ℝ) + 1) / (#A : ℝ)) *
          (A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ : ℝ)| <
      (#A : ℝ) ^ (7 / 4 : ℝ) * L₀ + C * (#A : ℝ) ^ (3 / 2 : ℝ) := by
  set k : ℝ := (#A : ℝ)
  have hk_ge1 : 1 ≤ k := by linarith
  have hk_pos : 0 < k := by linarith
  have hs_pos : 0 < k ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  have hk74_pos : 0 < k ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  set s : ℝ := k * Real.sqrt k
  have hs_eq : s = k ^ (3 / 2 : ℝ) := by
    dsimp [s]; rw [rpow_three_halves hk_pos.le, pow_succ', Real.sq_sqrt hk_pos.le, mul_comm]
  have hb_s : (addDiam A : ℝ) ≤ (k ^ 2 - b * s) / g := by rwa [hs_eq]
  have ha_last : (A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ : ℝ) =
      (addDiam A : ℝ) := by
    rw [orderEmbOfFin_last_eq_max' hA_ne, addDiam_real hA_ne, hmin]; simp
  set a_l : ℤ := A.orderEmbOfFin rfl j
  set a_l1 : ℤ := A.orderEmbOfFin rfl ⟨j.1 + 1, hj_lt⟩
  set d : ℝ := ((j.1 : ℝ) + 1) / k
  have hd0 : 0 < d := by dsimp [d]; positivity
  have hd1 : d < 1 := by
    dsimp [d]; rw [div_lt_one hk_pos]
    have hlt_real : ((j.1 + 1 : ℕ) : ℝ) < (#A : ℝ) := Nat.cast_lt.mpr hj_lt
    simpa [k] using hlt_real
  have hdk : d * k = (j.1 : ℝ) + 1 := div_mul_cancel₀ _ hk_pos.ne'
  have h1dk : (1 - d) * k = k - ((j.1 : ℝ) + 1) := by linarith
  set m₁ : ℝ := max 0 (2 * υ' - ((a_l : ℝ) + 1) / s)
  set m₂ : ℝ := max 0 (2 * υ' - ((addDiam A : ℝ) + 1 - (a_l1 : ℝ)) / s)
  have ha_l_nn : (0 : ℝ) ≤ (a_l : ℝ) := by
    exact_mod_cast (hmin ▸ min'_le A _ (orderEmbOfFin_mem A rfl j) : 0 ≤ a_l)
  have ha_lt : a_l < a_l1 :=
    (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
  have ha_l1_le : a_l1 ≤ (addDiam A : ℤ) := by
    rw [coe_addDiam hA_ne, hmin, sub_zero]
    exact le_max' A _ (orderEmbOfFin_mem A rfl ⟨j.1 + 1, hj_lt⟩)
  have ha_lk : (a_l : ℝ) ≤ (addDiam A : ℝ) := by exact_mod_cast ha_lt.le.trans ha_l1_le
  have hm₁0 : 0 ≤ m₁ := le_max_left _ _
  have hm₂0 : 0 ≤ m₂ := le_max_left _ _
  have hm₁u : m₁ ≤ 2 * υ' := max_le (by linarith) (by
    linarith [div_pos (by linarith : (0 : ℝ) < (a_l : ℝ) + 1) (hs_eq ▸ hs_pos)])
  have hm₂u : m₂ ≤ 2 * υ' := max_le (by linarith) (by
    have hle : (a_l1 : ℝ) ≤ (addDiam A : ℝ) := by exact_mod_cast ha_l1_le
    linarith [div_pos (by linarith : (0 : ℝ) < (addDiam A : ℝ) + 1 - (a_l1 : ℝ))
      (hs_eq ▸ hs_pos)])
  have hsplit0 := split_ineq_of_isStrongWTTriple hA_ne hmin hG hWT' hj_lt
  have hsplit : (d * k) ^ 2 / (((a_l : ℝ) + 1) / s + m₁ + α') +
      ((1 - d) * k) ^ 2 / (((addDiam A : ℝ) - (a_l : ℝ)) / s + m₂ + α') ≤ g * s + k * β' := by
    rw [hdk, h1dk]
    have hstep_a : (a_l : ℝ) + 1 ≤ (a_l1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt ha_lt
    have hden_le : ((addDiam A : ℝ) + 1 - (a_l1 : ℝ)) / s + m₂ + α' ≤
        ((addDiam A : ℝ) - (a_l : ℝ)) / s + m₂ + α' := by
      linarith [div_le_div_of_nonneg_right
        (by linarith : (addDiam A : ℝ) + 1 - (a_l1 : ℝ) ≤ (addDiam A : ℝ) - (a_l : ℝ))
        (hs_eq ▸ hs_pos).le]
    have hden_pos : 0 < ((addDiam A : ℝ) + 1 - (a_l1 : ℝ)) / s + m₂ + α' := by
      have hle : (a_l1 : ℝ) ≤ (addDiam A : ℝ) := by exact_mod_cast ha_l1_le
      linarith [div_pos (by linarith : (0 : ℝ) < (addDiam A : ℝ) + 1 - (a_l1 : ℝ))
        (hs_eq ▸ hs_pos)]
    have hterm2 := div_le_div_of_nonneg_left (sq_nonneg (k - ((j.1 : ℝ) + 1))) hden_pos hden_le
    dsimp only at hsplit0
    have hcast_D : (((addDiam A : ℤ) : ℝ)) = (addDiam A : ℝ) := by norm_cast
    rw [hcast_D, ← hg_eq] at hsplit0
    linarith
  have hstep := uniform_dist_step_bound hυ' hα' hβ' hg hW₀_eq hW₀_pos
    hCS_eq hCrem_eq hWmax_eq hCerr_eq hC1_eq
    hk_ge1 hd0 hd1 hm₁0 hm₁u hm₂0 hm₂u ha_l_nn ha_lk hb_s hsplit
  rw [ha_last]
  change |(a_l : ℝ) - d * (addDiam A : ℝ)| < k ^ (7 / 4 : ℝ) * L₀ + C * k ^ (3 / 2 : ℝ)
  rcases le_or_gt (min ((j.1 : ℝ) + 1) (k - ((j.1 : ℝ) + 1))) (k ^ (7 / 8 : ℝ)) with
    hsmall_split | hbig_split
  · exact uniform_dist_large_k_small_split hg hW₀_pos hL₀_pos hWmax_eq hC1_le hk_pos hd0 hd1
      hm₁0 hm₁u hm₂0 hm₂u hstep hkK1 (by rwa [hdk, h1dk])
  · let A₁ : Finset ℤ := A.filter (· ≤ a_l)
    let A₂ : Finset ℤ := A.filter (a_l1 ≤ ·)
    have hA₁_G : IsAddGolomb γ (A₁ : Set ℤ) :=
      IsAddGolomb.mono (Finset.coe_subset.mpr (filter_subset _ _)) le_rfl hG
    have hA₂_G : IsAddGolomb γ (A₂ : Set ℤ) :=
      IsAddGolomb.mono (Finset.coe_subset.mpr (filter_subset _ _)) le_rfl hG
    have hA₁_card : (#A₁ : ℝ) = (j.1 : ℝ) + 1 := by
      exact_mod_cast card_filter_le_orderEmbOfFin A j
    have hA₂_card : (#A₂ : ℝ) = k - ((j.1 : ℝ) + 1) := by
      rw [card_filter_orderEmbOfFin_le A ⟨j.1 + 1, hj_lt⟩, Nat.cast_sub hj_lt.le]; push_cast; rfl
    have hA₁_diam : (addDiam A₁ : ℝ) = (a_l : ℝ) := by
      have hA₁_ne : A₁.Nonempty := ⟨a_l, mem_filter.mpr ⟨orderEmbOfFin_mem A rfl j, le_rfl⟩⟩
      have hmin1 : A₁.min' hA₁_ne = 0 := by
        rw [← hmin]
        exact le_antisymm
          (min'_le A₁ _ (mem_filter.mpr ⟨min'_mem A hA_ne,
            min'_le A _ (orderEmbOfFin_mem A rfl j)⟩))
          (min'_le A _ (filter_subset _ _ (min'_mem A₁ hA₁_ne)))
      have hmax1 : A₁.max' hA₁_ne = a_l :=
        le_antisymm (max'_le A₁ _ _ fun _ hx ↦ (mem_filter.mp hx).2)
          (le_max' A₁ _ (mem_filter.mpr ⟨orderEmbOfFin_mem A rfl j, le_rfl⟩))
      rw [addDiam_real hA₁_ne, hmax1, hmin1]; simp
    have hA₂_diam : (addDiam A₂ : ℝ) = (addDiam A : ℝ) - (a_l1 : ℝ) := by
      have hA₂_ne : A₂.Nonempty :=
        ⟨a_l1, mem_filter.mpr ⟨orderEmbOfFin_mem A rfl ⟨j.1 + 1, hj_lt⟩, le_rfl⟩⟩
      have hmin2 : A₂.min' hA₂_ne = a_l1 :=
        le_antisymm
          (min'_le A₂ _ (mem_filter.mpr ⟨orderEmbOfFin_mem A rfl ⟨j.1 + 1, hj_lt⟩, le_rfl⟩))
          (le_min' A₂ _ _ fun _ hx ↦ (mem_filter.mp hx).2)
      have hmax2 : A₂.max' hA₂_ne = A.max' hA_ne :=
        le_antisymm (le_max' A _ (filter_subset _ _ (max'_mem A₂ hA₂_ne)))
          (le_max' A₂ _ (mem_filter.mpr ⟨max'_mem A hA_ne,
            le_max' A _ (orderEmbOfFin_mem A rfl ⟨j.1 + 1, hj_lt⟩)⟩))
      rw [addDiam_real hA₂_ne, hmax2, hmin2, addDiam_real hA_ne, hmin]; simp
    have hlb1 := two_mul_upsilon_mul_rpow_le_addDiam hγ hA₁_G hk256 (hg_eq ▸ hkγ) (hg_eq ▸ hkυ)
      (hA₁_card.symm ▸ (lt_min_iff.mp hbig_split).1)
    have hlb2 := two_mul_upsilon_mul_rpow_le_addDiam hγ hA₂_G hk256 (hg_eq ▸ hkγ) (hg_eq ▸ hkυ)
      (hA₂_card.symm ▸ (lt_min_iff.mp hbig_split).2)
    have hm₁_zero : m₁ = 0 := by
      dsimp [m₁]; apply max_eq_left
      rw [sub_nonpos, le_div_iff₀ (hs_eq ▸ hs_pos), hs_eq]; linarith only [hA₁_diam, hlb1]
    have hm₂_zero : m₂ = 0 := by
      dsimp [m₂]; apply max_eq_left
      rw [sub_nonpos, le_div_iff₀ (hs_eq ▸ hs_pos), hs_eq]; linarith only [hA₂_diam, hlb2]
    have hd_delta : d * (1 - d) ≤ δ * (1 - δ) + 1 / k :=
      d_mul_one_sub_le_delta_add_inv hδ0 hδ1 hk_pos hd0 hd1 (by rwa [hdk, h1dk])
    have hlead_bd :
        (Real.sqrt (d * (1 - d) * (W₀ + g * (m₁ + m₂))) / g) * k ^ (7 / 4 : ℝ) ≤
          k ^ (7 / 4 : ℝ) * L₀ + (Real.sqrt W₀ / g) * k ^ (3 / 2 : ℝ) := by
      rw [hm₁_zero, hm₂_zero, add_zero, mul_zero, add_zero]
      have hsq1 : Real.sqrt (d * (1 - d) * W₀) ≤
          Real.sqrt (δ * (1 - δ) * W₀) + Real.sqrt (W₀ / k) := by
        have hle : d * (1 - d) * W₀ ≤ δ * (1 - δ) * W₀ + W₀ / k := by
          linarith only [mul_le_mul_of_nonneg_right hd_delta hW₀_pos.le,
            show (δ * (1 - δ) + 1 / k) * W₀ = δ * (1 - δ) * W₀ + W₀ / k by ring]
        exact (Real.sqrt_le_sqrt hle).trans (sqrt_add_le_sqrt_add
          (mul_nonneg (mul_nonneg hδ0.le (by linarith only [hδ1])) hW₀_pos.le)
          (div_nonneg hW₀_pos.le hk_pos.le))
      have hsq_lead : Real.sqrt (δ * (1 - δ) * W₀) / g = L₀ := by
        rw [Real.sqrt_mul (mul_nonneg hδ0.le (by linarith only [hδ1])), hL₀_eq]; ring
      have hsq_err : Real.sqrt (W₀ / k) * k ^ (7 / 4 : ℝ) ≤ Real.sqrt W₀ * k ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_div hW₀_pos.le, div_mul_eq_mul_div, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hk_pos]
        exact Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      have hmul1 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq1 hg.le) hk74_pos.le
      have hrew : (Real.sqrt (δ * (1 - δ) * W₀) + Real.sqrt (W₀ / k)) / g * k ^ (7 / 4 : ℝ) =
          k ^ (7 / 4 : ℝ) * L₀ + (Real.sqrt (W₀ / k) * k ^ (7 / 4 : ℝ)) / g := by
        rw [add_div, add_mul, hsq_lead]; ring
      have hdiv2 : (Real.sqrt (W₀ / k) * k ^ (7 / 4 : ℝ)) / g ≤
          (Real.sqrt W₀ / g) * k ^ (3 / 2 : ℝ) := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsq_err hg.le
      linarith only [hmul1, hrew, hdiv2]
    have hC_strict : (C₁ + Real.sqrt W₀ / g) * k ^ (3 / 2 : ℝ) < C * k ^ (3 / 2 : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith only [hC1_le]) hs_pos
    linarith only [hstep, hlead_bd, hC_strict]

end UniformDistributionHelpers

section UniformDistribution

/-- Every WT-triple `(υ, α, β)` satisfies `2 < √(8 * α * β)`, so `0 < √(8 * α * β) - b` across the
entire non-vacuous density regime `b ≤ 2`. -/
theorem two_lt_sqrt_eight_mul_of_isWTTriple {υ α β : ℝ} (hWT : IsWTTriple υ α β) :
    2 < Real.sqrt (8 * α * β) :=
  Real.lt_sqrt_of_sq_lt (by linarith [(IsWTTriple.one_half_lt_mul hWT).1])

/-- **Uniform distribution of dense `γ`-Golomb rulers**: for any strong WT-triple `(υ, α, β)`,
any `b : ℝ`, `γ ≥ 1`, and `δ ∈ (0, 1 / 2]`, there exists a constant `C` (depending only on
`υ, α, β, b, γ, δ`) such that every nonempty `γ`-Golomb ruler `A ⊆ ℤ` with `min(A) = 0` and
`(addDiam A : ℝ) ≤ (#A ^ 2 - b * #A ^ (3 / 2)) / γ` satisfies
`|a_ℓ - (ℓ / k) * a_k| < k ^ (7 / 4) * (√(δ * (1 - δ)) / γ) * √(√(8 * α * β) - b) + C * k ^ (3 / 2)`
for every index `ℓ = j.1 + 1` with `min ℓ (k - ℓ) ≤ δ * (k + 1)`. -/
theorem uniform_distribution_of_isStrongWTTriple
    {υ α β : ℝ} (hWT : IsStrongWTTriple υ α β)
    (b : ℝ) {γ : ℕ} (hγ : 1 ≤ γ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (A : Finset ℤ) (hA_ne : A.Nonempty), A.min' hA_ne = 0 →
      IsAddGolomb γ (A : Set ℤ) →
      (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
      ∀ j : Fin #A,
        min ((j.1 : ℝ) + 1) ((#A : ℝ) - ((j.1 : ℝ) + 1)) ≤ δ * ((#A : ℝ) + 1) →
        |(A.orderEmbOfFin rfl j : ℝ) -
            (((j.1 : ℝ) + 1) / (#A : ℝ)) *
              (A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ : ℝ)| <
          (#A : ℝ) ^ (7 / 4 : ℝ) * (Real.sqrt (δ * (1 - δ)) / (γ : ℝ)) *
            Real.sqrt (Real.sqrt (8 * α * β) - b) +
          C * (#A : ℝ) ^ (3 / 2 : ℝ) := by
  have hα := hWT.pos_alpha; have hβ := hWT.pos_beta
  set g : ℝ := (γ : ℝ)
  have hg_pos : 0 < g := by dsimp [g]; exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  rcases le_or_gt 2 b with hb2 | hb2
  · refine ⟨2, fun A hA_ne hmin hG hb j _ ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hA_ne.card_pos
    have hk_ge1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA_ne.card_pos
    have hr32_pos : 0 < (#A : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk_pos _
    rcases lt_or_ge γ #A with hk_gt | hk_le
    · exfalso
      have het := addDiam_gt_erdosTuran hγ hk_gt hG
      have hcmp : ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / g ≤
          ((#A : ℝ) ^ 2 - 2 * (#A : ℝ) ^ (3 / 2 : ℝ)) / g :=
        div_le_div_of_nonneg_right (by nlinarith) hg_pos.le
      linarith
    · have hk_le_g : (#A : ℝ) ≤ g := by dsimp [g]; exact_mod_cast hk_le
      have hD_le : (addDiam A : ℝ) ≤ (#A : ℝ) ^ (3 / 2 : ℝ) := by
        have h1 : ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / g ≤ (#A : ℝ) ^ 2 / g :=
          div_le_div_of_nonneg_right (by nlinarith) hg_pos.le
        have h2 : (#A : ℝ) ^ 2 / g ≤ (#A : ℝ) := by rw [div_le_iff₀ hg_pos]; nlinarith
        have h3 : (#A : ℝ) ≤ (#A : ℝ) ^ (3 / 2 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
        linarith
      have hlead_nn : 0 ≤ (#A : ℝ) ^ (7 / 4 : ℝ) * (Real.sqrt (δ * (1 - δ)) / g) *
          Real.sqrt (Real.sqrt (8 * α * β) - b) := by positivity
      linarith [abs_orderEmbOfFin_sub_le_addDiam hA_ne hmin j]
  · have hsqrt8_gt2 : 2 < Real.sqrt (8 * α * β) :=
      two_lt_sqrt_eight_mul_of_isWTTriple hWT.isWTTriple
    set W₀ : ℝ := Real.sqrt (8 * α * β) - b
    have hW₀_pos : 0 < W₀ := by dsimp [W₀]; linarith
    set L₀ : ℝ := (Real.sqrt (δ * (1 - δ)) / g) * Real.sqrt W₀
    have hL₀_pos : 0 < L₀ := by
      have hδ1m : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
      dsimp [L₀]; positivity
    let τ : ℝ := g * Real.sqrt (2 * α / β)
    have hτ_pos : 0 < τ := mul_pos hg_pos (Real.sqrt_pos.mpr (div_pos (by linarith) hβ))
    have hWT' : IsStrongWTTriple (υ / τ) (α / τ) (β * τ) := hWT.rescale hτ_pos
    set υ' : ℝ := υ / τ; set α' : ℝ := α / τ; set β' : ℝ := β * τ
    have hυ'_pos : 0 < υ' := hWT'.pos_upsilon
    have hα'_pos : 0 < α' := hWT'.pos_alpha
    have hβ'_pos : 0 < β' := hWT'.pos_beta
    have hopt_sum : β' / g + 2 * α' * g = Real.sqrt (8 * α * β) := by
      have h1 : β' / g = Real.sqrt (2 * α * β) := by
        have hsq : (β' / g) ^ 2 = 2 * α * β := by
          dsimp [β', τ]
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hβ.le)]
          field_simp [hg_pos.ne', hβ.ne']
        rw [← hsq, Real.sqrt_sq (div_nonneg hβ'_pos.le hg_pos.le)]
      have h2 : 2 * α' * g = Real.sqrt (2 * α * β) := by
        have hsq : (2 * α' * g) ^ 2 = 2 * α * β := by
          dsimp [α', τ]
          rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hβ.le)]
          field_simp [hg_pos.ne', hα.ne', hβ.ne']
        rw [← hsq, Real.sqrt_sq (by positivity)]
      rw [h1, h2]
      have hsq : (Real.sqrt (2 * α * β) + Real.sqrt (2 * α * β)) ^ 2 = 8 * α * β := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * α * β)]
      rw [← hsq, Real.sqrt_sq (by positivity)]
    have hW₀_eq : β' / g + 2 * α' * g - b = W₀ := by rw [hopt_sum]
    set C_S : ℝ := 4 * υ' + 2 * α' + |b| / g + 1
    set C_rem : ℝ := g + β' * C_S
    set W_max : ℝ := W₀ + 4 * g * υ'
    set C_err : ℝ := C_rem / g ^ 2 + C_S * W_max / g + C_S * C_rem / g
    set C₁ : ℝ := Real.sqrt C_err + (W_max + C_rem) / g + (1 + 2 * υ' + α')
    set K₁ : ℝ := (W_max / (g * L₀) ^ 2 + 1) ^ 8
    set K₀ : ℝ := max 256 (max ((g + 1) ^ 2) (max ((4 * g * υ') ^ 4) K₁))
    set C : ℝ := max (C₁ + Real.sqrt W₀ / g + 1) (K₀ ^ 2 / g + |b| / g + 1)
    have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine ⟨C, fun A hA_ne hmin hG hb j hδ_idx ↦ ?_⟩
    set k : ℝ := (#A : ℝ)
    have hk_ge1 : 1 ≤ k := by dsimp [k]; exact_mod_cast hA_ne.card_pos
    have hk_pos : 0 < k := by linarith
    have hs_pos : 0 < k ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk_pos _
    have hs_ge1 : 1 ≤ k ^ (3 / 2 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
    have hk74_pos : 0 < k ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hk_pos _
    have hL₀_term_pos : 0 < k ^ (7 / 4 : ℝ) * L₀ := mul_pos hk74_pos hL₀_pos
    rw [show (#A : ℝ) ^ (7 / 4 : ℝ) * (Real.sqrt (δ * (1 - δ)) / (γ : ℝ)) *
        Real.sqrt (Real.sqrt (8 * α * β) - b) + C * (#A : ℝ) ^ (3 / 2 : ℝ) =
        k ^ (7 / 4 : ℝ) * L₀ + C * k ^ (3 / 2 : ℝ) by dsimp [L₀, k, g, W₀]; ring]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt j.isLt) with hj_last | hj_lt
    · have hj_eq : j = ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ := by
        ext; dsimp only; omega
      have hfrac : ((j.1 : ℝ) + 1) / k = 1 := by
        rw [show (j.1 : ℝ) + 1 = k by dsimp [k]; exact_mod_cast hj_last, div_self hk_pos.ne']
      rw [hfrac, hj_eq, one_mul, sub_self, abs_zero]
      linarith [mul_pos hC_pos hs_pos]
    · rcases lt_or_ge k K₀ with hk_small | hk_large
      · have habs := abs_orderEmbOfFin_sub_le_addDiam hA_ne hmin j
        have hD_le : (addDiam A : ℝ) ≤ (K₀ ^ 2 / g + |b| / g) * k ^ (3 / 2 : ℝ) := by
          have hk2_le : k ^ 2 ≤ K₀ ^ 2 * k ^ (3 / 2 : ℝ) := by
            nlinarith [pow_le_pow_left₀ hk_pos.le hk_small.le 2]
          have hnum : k ^ 2 - b * k ^ (3 / 2 : ℝ) ≤ (K₀ ^ 2 + |b|) * k ^ (3 / 2 : ℝ) := by
            linarith [mul_le_mul_of_nonneg_right (neg_le_abs b) hs_pos.le]
          linarith [div_le_div_of_nonneg_right hnum hg_pos.le,
            show (K₀ ^ 2 + |b|) * k ^ (3 / 2 : ℝ) / g =
              (K₀ ^ 2 / g + |b| / g) * k ^ (3 / 2 : ℝ) by ring]
        have hC_ge : K₀ ^ 2 / g + |b| / g + 1 ≤ C := le_max_right _ _
        nlinarith [habs, hD_le, hC_ge, hs_pos, hL₀_term_pos]
      · exact uniform_dist_large_k_finish hυ'_pos hα'_pos hβ'_pos hg_pos hW₀_eq hW₀_pos
          hδ0 hδ1 rfl hL₀_pos hγ rfl hWT' rfl rfl rfl rfl rfl (le_max_left _ _)
          hA_ne hmin hG hb
          ((le_max_left _ _).trans hk_large)
          ((le_max_left _ _).trans ((le_max_right _ _).trans hk_large))
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk_large)))
          ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk_large)))
          hj_lt hδ_idx

/-- **Unconditional Erdős--Turán uniform distribution of dense `γ`-Golomb rulers**: specializing
`uniform_distribution_of_isStrongWTTriple` to the strong WT-triple `(1, 1, 1)` yields, under
standard Lean axioms with zero external WT-triple hypotheses, uniform distribution with leading
factor `√(2 * √2 - b)`. -/
theorem uniform_distribution_one_one_one
    (b : ℝ) {γ : ℕ} (hγ : 1 ≤ γ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (A : Finset ℤ) (hA_ne : A.Nonempty), A.min' hA_ne = 0 →
      IsAddGolomb γ (A : Set ℤ) →
      (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
      ∀ j : Fin #A,
        min ((j.1 : ℝ) + 1) ((#A : ℝ) - ((j.1 : ℝ) + 1)) ≤ δ * ((#A : ℝ) + 1) →
        |(A.orderEmbOfFin rfl j : ℝ) -
            (((j.1 : ℝ) + 1) / (#A : ℝ)) *
              (A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ : ℝ)| <
          (#A : ℝ) ^ (7 / 4 : ℝ) * (Real.sqrt (δ * (1 - δ)) / (γ : ℝ)) *
            Real.sqrt (2 * Real.sqrt 2 - b) +
          C * (#A : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ :=
    uniform_distribution_of_isStrongWTTriple isStrongWTTriple_one_one_one b hγ hδ0 hδ1
  have hsqrt8 : Real.sqrt (8 * (1 : ℝ) * 1) = 2 * Real.sqrt 2 := by
    rw [show (8 * (1 : ℝ) * 1 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  refine ⟨C, fun A hA_ne hmin hG hb j hδ_idx ↦ ?_⟩
  simpa only [hsqrt8] using hC A hA_ne hmin hG hb j hδ_idx

/-- **Unconditional explicit uniform distribution of dense `γ`-Golomb rulers**: using the verified
strong WT-triple `(10, 0.944814, 0.941259)` (`isStrongWTTriple_bestB_rounded`), every nonempty
`γ`-Golomb ruler `A ⊆ ℤ` with `min(A) = 0` and `(addDiam A : ℝ) ≤ (#A ^ 2 - b * #A ^ (3 / 2)) / γ`
satisfies
`|a_ℓ - (ℓ / k) * a_k| < √(δ * (1 - δ) * (2.668 - b)) * (k ^ (7 / 4) / γ) + C * k ^ (3 / 2)`
whenever `min ℓ (k - ℓ) ≤ δ * k`. -/
theorem uniform_distribution_asymptotic
    (b : ℝ) {γ : ℕ} (hγ : 1 ≤ γ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ C : ℝ, ∀ (A : Finset ℤ) (hA_ne : A.Nonempty), A.min' hA_ne = 0 →
      IsAddGolomb γ (A : Set ℤ) →
      (addDiam A : ℝ) ≤ ((#A : ℝ) ^ 2 - b * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) →
      ∀ j : Fin #A,
        min ((j.1 : ℝ) + 1) ((#A : ℝ) - ((j.1 : ℝ) + 1)) ≤ δ * (#A : ℝ) →
        |(A.orderEmbOfFin rfl j : ℝ) -
            (((j.1 : ℝ) + 1) / (#A : ℝ)) *
              (A.orderEmbOfFin rfl ⟨#A - 1, Nat.sub_lt hA_ne.card_pos zero_lt_one⟩ : ℝ)| <
          Real.sqrt (δ * (1 - δ) * (2.668 - b)) * ((#A : ℝ) ^ (7 / 4 : ℝ) / (γ : ℝ)) +
            C * (#A : ℝ) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC⟩ :=
    uniform_distribution_of_isStrongWTTriple isStrongWTTriple_bestB_rounded b hγ hδ0 hδ1
  have hsqrt_le : Real.sqrt (8 * 0.944814 * 0.941259) ≤ 2.668 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨C, fun A hA_ne hmin hG hb j hδ_idx ↦ ?_⟩
  have hδ_idx' : min ((j.1 : ℝ) + 1) ((#A : ℝ) - ((j.1 : ℝ) + 1)) ≤ δ * ((#A : ℝ) + 1) :=
    hδ_idx.trans (by linarith)
  have hbound := hC A hA_ne hmin hG hb j hδ_idx'
  have hle_sqrt : Real.sqrt (Real.sqrt (8 * 0.944814 * 0.941259) - b) ≤ Real.sqrt (2.668 - b) :=
    Real.sqrt_le_sqrt (by linarith)
  have hmul_eq : (#A : ℝ) ^ (7 / 4 : ℝ) * (Real.sqrt (δ * (1 - δ)) / (γ : ℝ)) *
      Real.sqrt (2.668 - b) =
      Real.sqrt (δ * (1 - δ) * (2.668 - b)) * ((#A : ℝ) ^ (7 / 4 : ℝ) / (γ : ℝ)) := by
    rw [Real.sqrt_mul (mul_nonneg hδ0.le (by linarith))]; ring
  have hfac_nn : 0 ≤ (#A : ℝ) ^ (7 / 4 : ℝ) * (Real.sqrt (δ * (1 - δ)) / (γ : ℝ)) := by
    positivity
  linarith [mul_le_mul_of_nonneg_left hle_sqrt hfac_nn]

end UniformDistribution

end Papers.arxiv_2610_36207
