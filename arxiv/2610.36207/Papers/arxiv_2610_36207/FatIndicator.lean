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

public import Papers.arxiv_2610_36207.GolombRuler
public import Papers.arxiv_2610_36207.RealConvolution

/-!
# Fattened Step Indicators and the Caicedo--Martos--Trujillo Diameter Bound

Fattened step indicators `fatIndicator` of finite integer sets at scale `s > 0`, their exact
autocorrelation tent expansion and $\gamma$-Golomb upper bound, and the unconditional
Caicedo--Martos--Trujillo diameter lower bound for `arXiv:2610.36207`.

## Main declarations

* `Papers.arxiv_2610_36207.fatIndicator`, `Papers.arxiv_2610_36207.integral_fatIndicator`,
  `Papers.arxiv_2610_36207.realConv_fatIndicator_tilde_self`,
  `Papers.arxiv_2610_36207.realConv_fatIndicator_tilde_le`: fattened step indicators and their
  autocorrelation tent inequality.
* `Papers.arxiv_2610_36207.addDiam_ge_caicedoMartosTrujillo`,
  `Papers.arxiv_2610_36207.addDiam_gt_erdosTuran`: unconditional Caicedo--Martos--Trujillo
  diameter lower bounds.

## Source correspondence

Corresponds to Theorem 2.4 and Eq. (6) in Subsection 2.4 and Section 3 of
`main.tex` (`arXiv:2610.36207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

open MeasureTheory Filter Finset
open scoped Pointwise Finset

section FatIndicator

/-- Fattened indicator of `A : Finset ℤ` at scale `s`:
`s * ∑ a ∈ A, stepIndicator (a / s) ((a + 1) / s) x`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fatIndicator (A : Finset ℤ) (s : ℝ) (x : ℝ) : ℝ :=
  s * ∑ a ∈ A, stepIndicator ((a : ℝ) / s) (((a : ℝ) + 1) / s) x

/-- Definitional unfolding of `fatIndicator`. -/
theorem fatIndicator_def (A : Finset ℤ) (s x : ℝ) :
    fatIndicator A s x = s * ∑ a ∈ A, stepIndicator ((a : ℝ) / s) (((a : ℝ) + 1) / s) x :=
  rfl

/-- Exact pointwise formula: for `s > 0`, `fatIndicator A s x = if ⌊s * x⌋ ∈ A then s else 0`. -/
theorem fatIndicator_eq_ite_floor (A : Finset ℤ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    fatIndicator A s x = if ⌊s * x⌋ ∈ A then s else 0 := by
  rw [fatIndicator_def]
  have hsum : ∑ a ∈ A, stepIndicator ((a : ℝ) / s) (((a : ℝ) + 1) / s) x =
      ∑ a ∈ A, if a = ⌊s * x⌋ then (1 : ℝ) else 0 := by
    refine sum_congr rfl fun a _ ↦ ?_
    rw [stepIndicator_apply]
    congr 1
    rw [eq_iff_iff, div_le_iff₀ hs, lt_div_iff₀ hs, mul_comm x s, eq_comm (a := a)]
    exact Int.floor_eq_iff.symm
  rw [hsum, sum_ite_eq']
  split_ifs <;> simp

theorem fatIndicator_nonneg (A : Finset ℤ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 ≤ fatIndicator A s x := by
  rw [fatIndicator_eq_ite_floor A hs x]; split_ifs <;> linarith

theorem fatIndicator_le (A : Finset ℤ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    fatIndicator A s x ≤ s := by
  rw [fatIndicator_eq_ite_floor A hs x]; split_ifs <;> linarith

theorem abs_fatIndicator_le (A : Finset ℤ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |fatIndicator A s x| ≤ s :=
  abs_le.mpr ⟨by linarith [fatIndicator_nonneg A hs x], fatIndicator_le A hs x⟩

theorem fatIndicator_eq_zero_of_notMem_Ico {A : Finset ℤ} {s : ℝ} (hs : 0 < s)
    {L U : ℤ} (hA : ∀ a ∈ A, L ≤ a ∧ a < U) {x : ℝ}
    (hx : x ∉ Set.Ico ((L : ℝ) / s) ((U : ℝ) / s)) :
    fatIndicator A s x = 0 := by
  rw [fatIndicator_eq_ite_floor A hs x]
  split_ifs with hmem
  · exfalso; apply hx
    obtain ⟨hL, hU⟩ := hA _ hmem
    have hfl := Int.floor_le (s * x)
    have hlt := Int.lt_floor_add_one (s * x)
    have hL' : (L : ℝ) ≤ s * x := (Int.cast_le.mpr hL).trans hfl
    have hU' : s * x < (U : ℝ) := by
      have : (⌊s * x⌋ : ℝ) + 1 ≤ (U : ℝ) := by exact_mod_cast hU
      linarith
    exact ⟨(div_le_iff₀ hs).mpr (by linarith), (lt_div_iff₀ hs).mpr (by linarith)⟩
  · rfl

@[fun_prop]
theorem measurable_fatIndicator (A : Finset ℤ) (s : ℝ) : Measurable (fatIndicator A s) := by
  rw [show fatIndicator A s = fun x ↦ s * ∑ a ∈ A,
      stepIndicator ((a : ℝ) / s) (((a : ℝ) + 1) / s) x from funext (fatIndicator_def A s)]
  exact measurable_const.mul (Finset.measurable_sum A fun _ _ ↦ measurable_stepIndicator _ _)

/-- For any finite set `A : Finset ℤ` and scale `s : ℝ`, `fatIndicator A s` is integrable on `ℝ`. -/
theorem integrable_fatIndicator (A : Finset ℤ) (s : ℝ) : Integrable (fatIndicator A s) := by
  rw [show fatIndicator A s = fun x ↦ s * ∑ a ∈ A,
      stepIndicator ((a : ℝ) / s) (((a : ℝ) + 1) / s) x from funext (fatIndicator_def A s)]
  exact (integrable_finsetSum A fun _ _ ↦ integrable_stepIndicator _ _).const_mul s

/-- For `s > 0`, the total integral of `fatIndicator A s` over `ℝ` equals `#A`. -/
theorem integral_fatIndicator (A : Finset ℤ) {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, fatIndicator A s x = (#A : ℝ) := by
  rw [show fatIndicator A s = fun x ↦ s * ∑ a ∈ A,
      stepIndicator ((a : ℝ) / s) (((a : ℝ) + 1) / s) x from funext (fatIndicator_def A s)]
  rw [integral_const_mul, integral_finsetSum A fun _ _ ↦ integrable_stepIndicator _ _]
  have hterm (a : ℤ) : ∫ x : ℝ, stepIndicator ((a : ℝ) / s) (((a : ℝ) + 1) / s) x = s⁻¹ := by
    rw [integral_stepIndicator,
      show ((a : ℝ) + 1) / s - (a : ℝ) / s = s⁻¹ by ring, max_eq_right (inv_nonneg.mpr hs.le)]
  simp_rw [hterm, sum_const, nsmul_eq_mul, mul_comm s, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

private lemma realConv_sum_left {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ) (g : ℝ → ℝ)
    (hF : ∀ i ∈ S, Integrable (F i)) (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : ∃ C, ∀ x, |g x| ≤ C) (x : ℝ) :
    Real.realConv (fun y ↦ ∑ i ∈ S, F i y) g x = ∑ i ∈ S, Real.realConv (F i) g x := by
  simp_rw [Real.realConv_def, Finset.sum_mul]
  exact integral_finsetSum S fun i hi ↦
    integrable_mul_of_integrable_of_bdd (hF i hi)
      (hg_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
      (hg_bdd.imp fun _ hC _ ↦ hC _)

private lemma realConv_sum_right {ι : Type*} (f : ℝ → ℝ) (S : Finset ι) (G : ι → ℝ → ℝ)
    (hf : Integrable f) (hG_meas : ∀ i ∈ S, AEStronglyMeasurable (G i) volume)
    (hG_bdd : ∀ i ∈ S, ∃ C, ∀ x, |G i x| ≤ C) (x : ℝ) :
    Real.realConv f (fun y ↦ ∑ i ∈ S, G i y) x = ∑ i ∈ S, Real.realConv f (G i) x := by
  simp_rw [Real.realConv_def, Finset.mul_sum]
  exact integral_finsetSum S fun i hi ↦
    integrable_mul_of_integrable_of_bdd hf
      ((hG_meas i hi).comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
      ((hG_bdd i hi).imp fun _ hC _ ↦ hC _)

private lemma sum_tent_sub_int_le (S : Finset ℤ) (u : ℝ) :
    ∑ n ∈ S, tent (u - n) ≤ 1 := by
  let k : ℤ := ⌊u⌋
  have hzero : ∀ n ∈ S, n ∉ ({k, k + 1} : Finset ℤ) → tent (u - n) = 0 := by
    intro n _ hnot
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have hfl : (k : ℝ) ≤ u := Int.floor_le u
    have hlt : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
    apply tent_eq_zero_of_one_le
    rcases Int.lt_or_lt_of_ne hnot.1 with hlt_k | hgt_k
    · have : (n : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hlt_k
      exact le_abs.mpr (Or.inl (by linarith))
    · have hgt1 : k + 1 < n := lt_of_le_of_ne (Int.add_one_le_of_lt hgt_k) (Ne.symm hnot.2)
      have : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : k + 2 ≤ n)
      exact le_abs.mpr (Or.inr (by linarith))
  have hsub : ∑ n ∈ S, tent (u - n) =
      ∑ n ∈ S ∩ ({k, k + 1} : Finset ℤ), tent (u - n) := by
    rw [← sum_sdiff (inter_subset_left (s₂ := ({k, k + 1} : Finset ℤ)))]
    have h0 : ∑ n ∈ S \ (S ∩ {k, k + 1}), tent (u - n) = 0 := by
      refine sum_eq_zero fun n hn ↦ hzero n (mem_sdiff.mp hn).1 ?_
      intro hmem
      exact (mem_sdiff.mp hn).2 (mem_inter.mpr ⟨(mem_sdiff.mp hn).1, hmem⟩)
    rw [h0, zero_add]
  have hle : ∑ n ∈ S ∩ ({k, k + 1} : Finset ℤ), tent (u - n) ≤
      ∑ n ∈ ({k, k + 1} : Finset ℤ), tent (u - n) :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ tent_nonneg _
  have hne : k ≠ k + 1 := by omega
  have hsum2 : ∑ n ∈ ({k, k + 1} : Finset ℤ), tent (u - n) = 1 := by
    rw [sum_pair hne, tent_def, tent_def]
    have hfl : (k : ℝ) ≤ u := Int.floor_le u
    have hlt : u < (k : ℝ) + 1 := Int.lt_floor_add_one u
    have h1 : |u - (k : ℝ)| = u - k := abs_of_nonneg (sub_nonneg.mpr hfl)
    have h2 : |u - ((k + 1 : ℤ) : ℝ)| = k + 1 - u := by
      push_cast; rw [abs_of_nonpos (by linarith)]; ring
    rw [h1, h2, max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  linarith

/-- Exact autocorrelation identity for `fatIndicator A s`. -/
theorem realConv_fatIndicator_tilde_self (A : Finset ℤ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Real.realConv (fatIndicator A s) (tilde (fatIndicator A s)) x =
      s * ∑ n ∈ A - A, (#((A ×ˢ A).filter fun p ↦ p.1 - p.2 = n) : ℝ) *
        tent (s * x - n) := by
  let u (a : ℤ) : ℝ → ℝ := stepIndicator ((a : ℝ) / s) (((a : ℝ) + 1) / s)
  have hu_int (a : ℤ) : Integrable (u a) := integrable_stepIndicator _ _
  have hu_meas (a : ℤ) : AEStronglyMeasurable (u a) volume :=
    (measurable_stepIndicator _ _).aestronglyMeasurable
  have hf_eq : fatIndicator A s = fun y ↦ s * ∑ a ∈ A, u a y :=
    funext (fatIndicator_def A s)
  have ht_eq : tilde (fatIndicator A s) = fun y ↦ s * ∑ b ∈ A, tilde (u b) y := by
    ext y
    rw [tilde_apply, hf_eq]
    simp only [tilde_apply]
  have hL : Real.realConv (fatIndicator A s) (tilde (fatIndicator A s)) x =
      s ^ 2 * ∑ a ∈ A, ∑ b ∈ A, Real.realConv (u a) (tilde (u b)) x := by
    rw [ht_eq, hf_eq]
    have hconst1 : Real.realConv (fun y ↦ s * ∑ a ∈ A, u a y)
        (fun y ↦ s * ∑ b ∈ A, tilde (u b) y) x =
        s * s * Real.realConv (fun y ↦ ∑ a ∈ A, u a y) (fun y ↦ ∑ b ∈ A, tilde (u b) y) x := by
      simp only [Real.realConv_def]
      rw [show (fun y ↦ (s * ∑ a ∈ A, u a y) * (s * ∑ b ∈ A, tilde (u b) (x - y))) =
          fun y ↦ s * s * ((∑ a ∈ A, u a y) * ∑ b ∈ A, tilde (u b) (x - y)) by
            ext y; ring,
        integral_const_mul]
    rw [hconst1, ← sq]
    have hg_meas : AEStronglyMeasurable (fun y : ℝ ↦ ∑ b ∈ A, tilde (u b) y) volume :=
      Finset.aestronglyMeasurable_fun_sum A fun b _ ↦
        aestronglyMeasurable_tilde_iff.mpr (hu_meas b)
    have hg_bdd : ∃ C, ∀ y : ℝ, |∑ b ∈ A, tilde (u b) y| ≤ C := by
      refine ⟨#A, fun y ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_⟩
      calc ∑ b ∈ A, |tilde (u b) y|
          ≤ ∑ _ ∈ A, (1 : ℝ) := Finset.sum_le_sum fun b _ ↦
              abs_tilde_le (abs_stepIndicator_le_one ((b : ℝ) / s) (((b : ℝ) + 1) / s)) y
        _ = (#A : ℝ) := by simp
    rw [realConv_sum_left A u _ (fun a _ ↦ hu_int a) hg_meas hg_bdd x]
    congr 1; refine sum_congr rfl fun a _ ↦ ?_
    exact realConv_sum_right (u a) A (fun b ↦ tilde (u b)) (hu_int a)
      (fun b _ ↦ aestronglyMeasurable_tilde_iff.mpr (hu_meas b))
      (fun b _ ↦ ⟨1, fun y ↦
        abs_tilde_le (abs_stepIndicator_le_one ((b : ℝ) / s) (((b : ℝ) + 1) / s)) y⟩) x
  have hpair (a b : ℤ) : Real.realConv (u a) (tilde (u b)) x =
      s⁻¹ * tent (s * x - ((a - b : ℤ) : ℝ)) := by
    have h1 : ((a : ℝ) + 1) / s = (a : ℝ) / s + s⁻¹ := by ring
    have h2 : ((b : ℝ) + 1) / s = (b : ℝ) / s + s⁻¹ := by ring
    dsimp [u]
    rw [h1, h2, realConv_stepIndicator_tilde (inv_nonneg.mpr hs.le) x]
    congr 2; push_cast
    field_simp [hs.ne']
  rw [hL]
  simp_rw [hpair, ← mul_sum]
  rw [← mul_assoc, show s ^ 2 * s⁻¹ = s by field_simp [hs.ne']]
  congr 1
  have hprod : ∑ a ∈ A, ∑ b ∈ A, tent (s * x - ((a - b : ℤ) : ℝ)) =
      ∑ p ∈ A ×ˢ A, tent (s * x - ((p.1 - p.2 : ℤ) : ℝ)) :=
    (Finset.sum_product A A (fun p ↦ tent (s * x - ((p.1 - p.2 : ℤ) : ℝ)))).symm
  rw [hprod]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := A ×ˢ A) (t := A - A)
    (g := fun p : ℤ × ℤ ↦ p.1 - p.2)
    (fun p hp ↦ Finset.sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2)
    (fun p : ℤ × ℤ ↦ tent (s * x - ((p.1 - p.2 : ℤ) : ℝ)))
  rw [← hfib]
  refine sum_congr rfl fun n _ ↦ ?_
  have hcon : ∑ p ∈ (A ×ˢ A).filter (fun p ↦ p.1 - p.2 = n),
      tent (s * x - ((p.1 - p.2 : ℤ) : ℝ)) =
      ∑ _ ∈ (A ×ˢ A).filter (fun p ↦ p.1 - p.2 = n), tent (s * x - (n : ℝ)) :=
    sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
  rw [hcon, sum_const, nsmul_eq_mul]

/-- Autocorrelation upper bound for the fattened indicator of a nonempty `γ`-Golomb ruler
`A : Finset ℤ` at scale `s > 0`. -/
theorem realConv_fatIndicator_tilde_le {γ : ℕ} {A : Finset ℤ} (hA : A.Nonempty)
    (hG : IsAddGolomb γ (A : Set ℤ)) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Real.realConv (fatIndicator A s) (tilde (fatIndicator A s)) x ≤
      (γ : ℝ) * s + ((#A : ℝ) - γ) * s * tent (s * x) := by
  rw [realConv_fatIndicator_tilde_self A hs x]
  have h0_mem : (0 : ℤ) ∈ A - A := by
    obtain ⟨a, ha⟩ := hA
    simpa using Finset.sub_mem_sub ha ha
  have hc0 : #((A ×ˢ A).filter fun p ↦ p.1 - p.2 = 0) = #A := by
    rw [show (A ×ˢ A).filter (fun p ↦ p.1 - p.2 = 0) = A.image fun a ↦ (a, a) by
      ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]; constructor
      · rintro ⟨⟨ha, _⟩, hsub⟩; exact ⟨a, ha, rfl, by omega⟩
      · rintro ⟨c, hc, rfl, rfl⟩; exact ⟨⟨hc, hc⟩, sub_self _⟩]
    exact card_image_of_injective A fun _ _ h ↦ (Prod.mk.inj h).1
  rw [← add_sum_erase (A - A) _ h0_mem, hc0]
  have hgol := isAddGolomb_coe_iff_card_filter.mp hG
  have hle_rest : ∑ n ∈ (A - A).erase 0, (#((A ×ˢ A).filter fun p ↦ p.1 - p.2 = n) : ℝ) *
      tent (s * x - n) ≤
      ∑ n ∈ (A - A).erase 0, (γ : ℝ) * tent (s * x - n) := by
    refine sum_le_sum fun n hn ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (tent_nonneg _)
    exact_mod_cast hgol n (mem_erase.mp hn).1
  have hsum_all : (γ : ℝ) * tent (s * x - ((0 : ℤ) : ℝ)) +
      ∑ n ∈ (A - A).erase 0, (γ : ℝ) * tent (s * x - (n : ℝ)) =
      (γ : ℝ) * ∑ n ∈ A - A, tent (s * x - (n : ℝ)) := by
    rw [← Finset.mul_sum, ← mul_add,
      add_sum_erase (A - A) (fun n : ℤ ↦ tent (s * x - (n : ℝ))) h0_mem]
  have htent_sum : ∑ n ∈ A - A, tent (s * x - n) ≤ 1 := sum_tent_sub_int_le (A - A) (s * x)
  have htent0 : tent (s * x - ((0 : ℤ) : ℝ)) = tent (s * x) := by simp
  have hmain : (#A : ℝ) * tent (s * x - ((0 : ℤ) : ℝ)) +
      ∑ n ∈ (A - A).erase 0, (#((A ×ˢ A).filter fun p ↦ p.1 - p.2 = n) : ℝ) *
        tent (s * x - n) ≤
      (γ : ℝ) + ((#A : ℝ) - γ) * tent (s * x) := by
    calc (#A : ℝ) * tent (s * x - ((0 : ℤ) : ℝ)) +
          ∑ n ∈ (A - A).erase 0, (#((A ×ˢ A).filter fun p ↦ p.1 - p.2 = n) : ℝ) *
            tent (s * x - n)
        ≤ (#A : ℝ) * tent (s * x) +
            ∑ n ∈ (A - A).erase 0, (γ : ℝ) * tent (s * x - n) := by
          rw [htent0]; exact add_le_add_right hle_rest _
      _ = ((#A : ℝ) - γ) * tent (s * x) +
            ((γ : ℝ) * tent (s * x - ((0 : ℤ) : ℝ)) +
              ∑ n ∈ (A - A).erase 0, (γ : ℝ) * tent (s * x - n)) := by
          rw [htent0]; ring
      _ = ((#A : ℝ) - γ) * tent (s * x) + (γ : ℝ) * ∑ n ∈ A - A, tent (s * x - n) := by
          rw [hsum_all]
      _ ≤ ((#A : ℝ) - γ) * tent (s * x) + (γ : ℝ) * 1 := by
          gcongr
      _ = (γ : ℝ) + ((#A : ℝ) - γ) * tent (s * x) := by ring
  calc s * _ ≤ s * ((γ : ℝ) + ((#A : ℝ) - γ) * tent (s * x)) :=
        mul_le_mul_of_nonneg_left hmain hs.le
    _ = (γ : ℝ) * s + ((#A : ℝ) - γ) * s * tent (s * x) := by ring

end FatIndicator

section CaicedoMartosTrujillo

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = Real.sqrt x ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

/-- Caicedo--Martos--Trujillo lower bound: any `γ`-Golomb ruler `A : Finset ℤ` with `1 ≤ γ` and
`γ < #A` satisfies `((#A)^2 - 2 * (#A)^{3/2} + #A) / γ + √(#A) - 2 ≤ addDiam A`. -/
theorem addDiam_ge_caicedoMartosTrujillo {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hk : γ < #A) (hG : IsAddGolomb γ (A : Set ℤ)) :
    (((#A : ℝ) ^ 2 - 2 * (#A : ℝ) ^ (3 / 2 : ℝ) + (#A : ℝ)) / (γ : ℝ) +
      Real.sqrt (#A : ℝ) - 2) ≤ (addDiam A : ℝ) := by
  have hk_pos : 0 < #A := (Nat.zero_le γ).trans_lt hk
  have hA_ne : A.Nonempty := Finset.card_pos.mp hk_pos
  rcases lt_or_ge #A 4 with hk_lt4 | hk_ge4
  · have hdiam_ge : (#A : ℝ) - 1 ≤ (addDiam A : ℝ) := by
      have h := card_sub_one_le_addDiam A
      have h' : (#A : ℝ) ≤ (addDiam A : ℝ) + 1 := by exact_mod_cast (by omega : #A ≤ addDiam A + 1)
      linarith
    have hinterval : #A = 2 ∨ #A = 3 := by omega
    rcases hinterval with hk2 | hk3
    · have hγ1 : γ = 1 := by omega
      have hr2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hrpow : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
        rw [rpow_three_halves (by norm_num), pow_succ, Real.sq_sqrt (by norm_num)]
      have hdiam1 : (1 : ℝ) ≤ (addDiam A : ℝ) := by
        rw [hk2] at hdiam_ge; push_cast at hdiam_ge; linarith
      rw [hk2, hγ1]
      push_cast
      norm_num [hrpow]
      linarith
    · have hγ12 : γ = 1 ∨ γ = 2 := by omega
      have hrpow : (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 := by
        rw [rpow_three_halves (by norm_num), pow_succ, Real.sq_sqrt (by norm_num)]
      have hdiam2 : (2 : ℝ) ≤ (addDiam A : ℝ) := by
        rw [hk3] at hdiam_ge; push_cast at hdiam_ge; linarith
      rcases hγ12 with rfl | rfl
      · have hr3 : 8 < 5 * Real.sqrt 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5), ← Real.sqrt_mul (by norm_num)]
          exact Real.lt_sqrt_of_sq_lt (by norm_num)
        rw [hk3]
        push_cast
        norm_num [hrpow]
        linarith
      · have hr3 : 2 < 2 * Real.sqrt 3 := by
          have : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          linarith
        rw [hk3]
        push_cast
        norm_num [hrpow]
        linarith
  · obtain ⟨B, hB_ne, hB_card, hB_diam, _, _, hB_Icc, hB_G⟩ :=
      exists_min_zero_translate hA_ne
    have hB_G' : IsAddGolomb γ (B : Set ℤ) := hB_G γ hG
    rw [← hB_diam]
    set k : ℝ := (#B : ℝ)
    set r : ℝ := Real.sqrt k
    set g : ℝ := (γ : ℝ)
    set D : ℝ := (addDiam B : ℝ)
    have hk_eq : k = (#A : ℝ) := by simp [k, hB_card]
    have hg_pos : 0 < g := by dsimp [g]; exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
    have hr_ge2 : 2 ≤ r := by
      have hk4 : (4 : ℝ) ≤ k := by dsimp [k]; exact_mod_cast (hB_card.symm ▸ hk_ge4)
      exact (Real.le_sqrt_of_sq_le (by linarith)).trans_eq rfl
    have hk_eq_r2 : k = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hkr : k ^ (3 / 2 : ℝ) = r ^ 3 := rpow_three_halves (by positivity)
    have hgk : g < k := by dsimp [g, k]; exact_mod_cast (hB_card.symm ▸ hk)
    let υ : ℝ := (k ^ (3 / 2 : ℝ) - k) / g
    have hυ_gt1 : 1 < υ := by
      have hnum : g < k ^ (3 / 2 : ℝ) - k := by
        rw [hkr, hk_eq_r2]
        have hr2 : r ^ 2 ≤ r ^ 3 - r ^ 2 := by nlinarith
        linarith [hgk, hk_eq_r2]
      exact (one_lt_div hg_pos).mpr hnum
    have hυ_pos : 0 < υ := zero_lt_one.trans hυ_gt1
    let F : ℝ → ℝ := fatIndicator B 1
    let W : ℝ → ℝ := stepIndicator 0 υ
    let T : ℝ → ℝ := stepIndicator (-υ) (D + 1)
    have hF_int : Integrable F := integrable_fatIndicator B 1
    have hF_bdd : ∃ C, ∀ x, |F x| ≤ C := ⟨1, abs_fatIndicator_le B zero_lt_one⟩
    have hF_supp : ∀ x, x ∉ Set.Ico 0 (D + 1) → F x = 0 := by
      intro x hx
      refine fatIndicator_eq_zero_of_notMem_Ico zero_lt_one (L := 0) (U := addDiam B + 1) ?_ ?_
      · intro b hb; obtain ⟨hb0, hbD⟩ := hB_Icc b hb; exact ⟨hb0, by omega⟩
      · simpa [D] using hx
    have hW_int : Integrable W := integrable_stepIndicator 0 υ
    have hW_bdd : ∃ C, ∀ x, |W x| ≤ C := ⟨1, abs_stepIndicator_le_one 0 υ⟩
    have hT_int : Integrable T := integrable_stepIndicator (-υ) (D + 1)
    have hT_bdd : ∃ C, ∀ x, |T x| ≤ C := ⟨1, abs_stepIndicator_le_one (-υ) (D + 1)⟩
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have hL2_ub : ∫ x : ℝ, Real.realConv F (tilde W) x ^ 2 ≤
        (k - g) * υ + g * υ ^ 2 := by
      rw [integral_realConv_tilde_sq_eq hF_int hF_bdd hW_int hW_bdd]
      have hWW (x : ℝ) : Real.realConv W (tilde W) x = υ * tent (x / υ) := by
        simpa [W] using realConv_stepIndicator_tilde_self hυ_pos.le x
      have hWW_nn (x : ℝ) : 0 ≤ Real.realConv W (tilde W) x := by
        rw [hWW]; exact mul_nonneg hυ_pos.le (tent_nonneg _)
      have hFF_le (x : ℝ) : Real.realConv F (tilde F) x ≤ (k - g) * tent x + g := by
        have hbase := realConv_fatIndicator_tilde_le hB_ne hB_G' zero_lt_one x
        calc Real.realConv F (tilde F) x
            ≤ (γ : ℝ) * 1 + ((#B : ℝ) - γ) * 1 * tent (1 * x) := hbase
          _ = (k - g) * tent x + g := by dsimp [k, g]; rw [one_mul]; ring
      have hint_lhs : Integrable (fun x : ℝ ↦ Real.realConv F (tilde F) x *
          Real.realConv W (tilde W) x) :=
        integrable_mul_of_integrable_of_bdd
          (Real.integrable_realConv hF_int (integrable_tilde hF_int))
          (Real.integrable_realConv hW_int (integrable_tilde hW_int)).aestronglyMeasurable
          ⟨υ, fun x ↦ by
            rw [hWW, abs_mul, abs_of_nonneg hυ_pos.le, abs_of_nonneg (tent_nonneg _)]
            exact mul_le_of_le_one_right hυ_pos.le (tent_le_one _)⟩
      have hint_rhs1 : Integrable (fun x : ℝ ↦ ((k - g) * υ) * tent x) :=
        integrable_tent.const_mul _
      have hint_rhs2 : Integrable (fun x : ℝ ↦ g * (υ * tent (x / υ))) := by
        simpa [div_eq_inv_mul, mul_assoc] using (integrable_tent.comp_mul_left'
          (inv_ne_zero hυ_pos.ne')).const_mul (g * υ)
      have hint_mid : Integrable (fun x : ℝ ↦
          ((k - g) * tent x + g) * (υ * tent (x / υ))) := by
        have hm : (fun x : ℝ ↦ ((k - g) * tent x + g) * (υ * tent (x / υ))) =
            fun x ↦ ((k - g) * υ * tent x) * tent (x / υ) +
              g * (υ * tent (x / υ)) := by ext x; ring
        rw [hm]
        exact (integrable_mul_of_integrable_of_bdd hint_rhs1
          (continuous_tent.comp (continuous_id.div_const υ)).aestronglyMeasurable
          ⟨1, fun x ↦ by
            change |tent (x / υ)| ≤ 1
            rw [abs_of_nonneg (tent_nonneg _)]
            exact tent_le_one _⟩).add hint_rhs2
      calc ∫ x : ℝ, Real.realConv F (tilde F) x * Real.realConv W (tilde W) x
          ≤ ∫ x : ℝ, ((k - g) * tent x + g) * (υ * tent (x / υ)) := by
            refine integral_mono hint_lhs hint_mid fun x ↦ ?_
            rw [← hWW]
            exact mul_le_mul_of_nonneg_right (hFF_le x) (hWW_nn x)
        _ ≤ ∫ x : ℝ, ((k - g) * υ * tent x + g * (υ * tent (x / υ))) := by
            refine integral_mono hint_mid (hint_rhs1.add hint_rhs2) fun x ↦ ?_
            have hkg : 0 ≤ k - g := sub_nonneg.mpr hgk.le
            have h1 : ((k - g) * tent x + g) * (υ * tent (x / υ)) =
                (k - g) * υ * tent x * tent (x / υ) + g * (υ * tent (x / υ)) := by
              ring
            rw [h1]
            exact add_le_add
              (mul_le_of_le_one_right
                (mul_nonneg (mul_nonneg hkg hυ_pos.le) (tent_nonneg _)) (tent_le_one _))
              le_rfl
        _ = (k - g) * υ + g * υ ^ 2 := by
            rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, integral_tent, mul_one,
              integral_const_mul, show (fun x : ℝ ↦ υ * tent (x / υ)) =
                fun x ↦ Real.realConv W (tilde W) x from (funext hWW).symm,
              integral_realConv_self_tilde hW_int, integral_stepIndicator,
              sub_zero, max_eq_right hυ_pos.le, sq]
    have hTW (x : ℝ) (hx : x ∈ Set.Ico 0 (D + 1)) : Real.realConv T W x = υ := by
      rw [Real.realConv_comm T W, Real.realConv_def]
      have hcongr : (fun y : ℝ ↦ W y * T (x - y)) = W := by
        ext y
        dsimp [W, T]
        by_cases hy : y ∈ Set.Ico 0 υ
        · have hxy : x - y ∈ Set.Ico (-υ) (D + 1) :=
            ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
          rw [stepIndicator_of_mem hxy, mul_one]
        · rw [stepIndicator_of_notMem hy, zero_mul]
      rw [hcongr, integral_stepIndicator, sub_zero, max_eq_right hυ_pos.le]
    have hinner : ∫ x : ℝ, Real.realConv F (tilde W) x * T x = υ * k := by
      rw [integral_realConv_tilde_mul hF_int hW_int.aestronglyMeasurable hW_bdd hT_int]
      have hcongr : (fun y : ℝ ↦ F y * Real.realConv T W y) = fun y ↦ υ * F y := by
        ext y
        by_cases hy : y ∈ Set.Ico 0 (D + 1)
        · rw [hTW y hy, mul_comm]
        · rw [hF_supp y hy, zero_mul, mul_zero]
      rw [hcongr, integral_const_mul, integral_fatIndicator B zero_lt_one]
    have hT_l2 : ∫ x : ℝ, T x ^ 2 = D + 1 + υ := by
      dsimp [T]
      rw [integral_stepIndicator_sq, show D + 1 - -υ = D + 1 + υ by ring,
        max_eq_right (by linarith)]
    have hF_abs_int : ∫ x : ℝ, |F x| = k := by
      have hcongr : (fun x : ℝ ↦ |F x|) = F := by
        ext x; exact abs_of_nonneg (fatIndicator_nonneg B zero_lt_one x)
      rw [hcongr, integral_fatIndicator B zero_lt_one]
    have hFW_int : Integrable (Real.realConv F (tilde W)) :=
      Real.integrable_realConv hF_int (integrable_tilde hW_int)
    have hFW_bdd : ∃ C, ∀ x, |Real.realConv F (tilde W) x| ≤ C := by
      refine ⟨k, fun x ↦ ?_⟩
      have h1 := Real.abs_realConv_le hF_int
        (fun y ↦ abs_tilde_le (abs_stepIndicator_le_one 0 υ) y) x
      rwa [one_mul, hF_abs_int] at h1
    have hcs := sq_integral_mul_le hFW_int.aestronglyMeasurable hT_int.aestronglyMeasurable
      (integrable_sq_of_integrable_of_bdd hFW_int hFW_bdd)
      (integrable_sq_of_integrable_of_bdd hT_int hT_bdd)
    rw [hinner, hT_l2] at hcs
    have hineq : υ ^ 2 * k ^ 2 ≤ ((k - g) * υ + g * υ ^ 2) * (D + 1 + υ) :=
      calc υ ^ 2 * k ^ 2 = (υ * k) ^ 2 := by ring
        _ ≤ (∫ x : ℝ, Real.realConv F (tilde W) x ^ 2) * (D + 1 + υ) := hcs
        _ ≤ ((k - g) * υ + g * υ ^ 2) * (D + 1 + υ) :=
              mul_le_mul_of_nonneg_right hL2_ub (by linarith)
    have hineq' : υ * k ^ 2 ≤ (g * υ + k - g) * (D + 1 + υ) := by
      have hfac : ((k - g) * υ + g * υ ^ 2) * (D + 1 + υ) =
          υ * ((g * υ + k - g) * (D + 1 + υ)) := by ring
      have hmul : υ * (υ * k ^ 2) ≤ υ * ((g * υ + k - g) * (D + 1 + υ)) := by
        calc υ * (υ * k ^ 2) = υ ^ 2 * k ^ 2 := by ring
          _ ≤ ((k - g) * υ + g * υ ^ 2) * (D + 1 + υ) := hineq
          _ = υ * ((g * υ + k - g) * (D + 1 + υ)) := hfac
      exact le_of_mul_le_mul_left hmul hυ_pos
    have hden_eq : g * υ + k - g = r ^ 3 - g := by
      dsimp [υ]
      rw [mul_div_cancel₀ _ hg_pos.ne', hkr, hk_eq_r2]
      ring
    have hr3_gt_g : g < r ^ 3 := by
      have hrr : r ^ 2 ≤ r ^ 3 := by nlinarith
      linarith [hk_eq_r2, hgk]
    have hden_pos : 0 < g * υ + k - g := by rw [hden_eq]; linarith
    have hD_lb : υ * k ^ 2 / (g * υ + k - g) - 1 - υ ≤ D := by
      have hle : υ * k ^ 2 ≤ (D + 1 + υ) * (g * υ + k - g) := by linarith
      linarith [(div_le_iff₀ hden_pos).mpr hle]
    have hid : υ * k ^ 2 / (g * υ + k - g) - 1 - υ =
        (k ^ 2 - 2 * k ^ (3 / 2 : ℝ) + k) / g + r - 2 +
          g * (r - 1) / (k ^ (3 / 2 : ℝ) - g) := by
      rw [hden_eq, hkr, hk_eq_r2]
      dsimp [υ]
      rw [hkr, hk_eq_r2]
      have hrg : r ^ 3 - g ≠ 0 := by linarith
      field_simp [hg_pos.ne', hrg]
      ring
    have hextra_pos : 0 < g * (r - 1) / (k ^ (3 / 2 : ℝ) - g) := by
      rw [hkr]
      exact div_pos (mul_pos hg_pos (by linarith)) (by linarith)
    have hgoal : (k ^ 2 - 2 * k ^ (3 / 2 : ℝ) + k) / g + r - 2 ≤ D := by linarith
    simpa [hk_eq, k, r, g, D] using hgoal

/-- Strict weakened Caicedo--Martos--Trujillo bound: `((#A)^2 - 2 * (#A)^{3/2}) / γ < addDiam A`
for any `γ`-Golomb ruler `A : Finset ℤ` with `1 ≤ γ` and `γ < #A`. -/
theorem addDiam_gt_erdosTuran {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hk : γ < #A) (hG : IsAddGolomb γ (A : Set ℤ)) :
    (((#A : ℝ) ^ 2 - 2 * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ)) < (addDiam A : ℝ) := by
  have h1 := addDiam_ge_caicedoMartosTrujillo hγ hk hG
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  have hdiff : ((#A : ℝ) ^ 2 - 2 * (#A : ℝ) ^ (3 / 2 : ℝ) + (#A : ℝ)) / (γ : ℝ) +
      Real.sqrt (#A : ℝ) - 2 -
      (((#A : ℝ) ^ 2 - 2 * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ)) =
      (#A : ℝ) / (γ : ℝ) + Real.sqrt (#A : ℝ) - 2 := by ring
  have hpos : 0 < (#A : ℝ) / (γ : ℝ) + Real.sqrt (#A : ℝ) - 2 := by
    rcases lt_or_ge #A 4 with hlt | hge
    · have hk_cases : (#A = 2 ∧ γ = 1) ∨ (#A = 3 ∧ (γ = 1 ∨ γ = 2)) := by omega
      rcases hk_cases with ⟨h2, h1'⟩ | ⟨h3, h1' | h2'⟩
      · rw [h2, h1']; norm_num
      · have : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        rw [h3, h1']; norm_num; linarith
      · have : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        rw [h3, h2']; norm_num; linarith
    · have h1lt : 1 < (#A : ℝ) / (γ : ℝ) := by
        rw [one_lt_div hγ_pos]; exact_mod_cast hk
      have h2le : (2 : ℝ) ≤ Real.sqrt (#A : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 4 ≤ #A))
      linarith
  linarith

end CaicedoMartosTrujillo

end Papers.arxiv_2610_36207
