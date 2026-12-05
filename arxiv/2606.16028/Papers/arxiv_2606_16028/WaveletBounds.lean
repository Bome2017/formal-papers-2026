/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Dittrich, Oliver Potocki, Philipp
   Grohs, "The Information-Theoretic Benefit of Shared Representations under Orthogonality
   Constraints", arXiv:2606.16028 (v1), https://arxiv.org/abs/2606.16028v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.EssSup
public import Papers.arxiv_2606_16028.Basis

import all Papers.arxiv_2606_16028.Basis
import all Papers.arxiv_2606_16028.Defs
import Mathlib.Tactic.Positivity

/-!
# Rademacher–Haar Wavelet Approximation and Rate Bounds

Establishes the tail supremum, minimum distance, general discretization lower bound,
truncation optimality, and shifted/polynomial minimax rate bounds for the Rademacher–Haar
wavelet class `\mathcal{G}` on dyadic subintervals `\mathcal{U}_j^{(L_0)}` from
`arXiv:2606.16028v1`.

## Main declarations

* `Papers.arxiv_2606_16028.essSup_waveletSeries_sub_waveletPartial`,
  `Papers.arxiv_2606_16028.essSup_waveletPartial_sub_waveletSeries`,
  `Papers.arxiv_2606_16028.norm_restrictDyadic_radHaar_sub_partial`,
  `Papers.arxiv_2606_16028.truncation_error`: exact tail suprema and `L^∞` truncation errors
  (`thm:truncation_error`).
* `Papers.arxiv_2606_16028.diffLevels`,
  `Papers.arxiv_2606_16028.wavelet_distance_lower_of_level`,
  `Papers.arxiv_2606_16028.wavelet_distance_lower`: minimum `L^∞` separation between distinct
  wavelet realizations (`thm:wavelet_distance_lower`).
* `Papers.arxiv_2606_16028.discretization_map_bound`: packing lower bound for finite
  discretizations (`thm:discretization_map_bound`).
* `Papers.arxiv_2606_16028.optimal_codec`, `Papers.arxiv_2606_16028.optimal_codec_int`:
  cardinality, discretization-map certification, and optimality of `L`-level truncation
  (`thm:optimal_codec`).
* `Papers.arxiv_2606_16028.general_rate_bounds_shifted`,
  `Papers.arxiv_2606_16028.general_rate_bounds_poly`: general minimax rate bounds in shifted
  and polynomial forms.

## Source correspondence

* `main.tex` (Section 3.1, `thm:truncation_error`,
  `thm:wavelet_distance_lower`, `thm:discretization_map_bound`, `thm:optimal_codec`,
  and General Rate Bounds, lines 491–853).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_16028

open MeasureTheory Set

/-! ### 1. Public Membership and Discretization API Bridges -/

lemma mem_radHaarClass (b : SignSeq) : radHaarLp b ∈ radHaarClass := ⟨b, rfl⟩

lemma mem_radHaarClass_iff {g : Lp ℝ ⊤ unitMeasure} :
    g ∈ radHaarClass ↔ ∃ b : SignSeq, radHaarLp b = g := Iff.rfl

lemma mem_radHaarPartialClass (N : ℕ) (b : SignSeq) :
    radHaarPartialLp N b ∈ radHaarPartialClass N := ⟨b, rfl⟩

lemma mem_radHaarPartialClass_iff {N : ℕ} {g : Lp ℝ ⊤ unitMeasure} :
    g ∈ radHaarPartialClass N ↔ ∃ b : SignSeq, radHaarPartialLp N b = g := Iff.rfl

lemma isDiscretizationMap_iff {X : Type*} {B : ℕ} {Δ : X → X} :
    IsDiscretizationMap B Δ ↔ (Set.range Δ).Finite ∧ (Set.range Δ).ncard = 2 ^ B := Iff.rfl

lemma projDiscretization_empty {X : Type*} [NormedAddCommGroup X] (x : X) :
    projDiscretization (∅ : Set X) x = 0 := by
  classical
  exact dite_eq_right_iff.mpr fun h ↦ False.elim (not_nonempty_empty h.2)

lemma projDiscretization_id_of_mem {X : Type*} [NormedAddCommGroup X]
    {C : Set X} (hfin : C.Finite) {y : X} (hy : y ∈ C) :
    projDiscretization C y = y := by
  have hle := norm_sub_projDiscretization_le hfin ⟨y, hy⟩ y hy
  rw [sub_self, norm_zero] at hle
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

lemma range_projDiscretization {X : Type*} [NormedAddCommGroup X]
    {C : Set X} (hfin : C.Finite) (hne : C.Nonempty) :
    Set.range (projDiscretization C) = C := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y, projDiscretization_id_of_mem hfin hy⟩⟩
  rintro ⟨x, rfl⟩
  exact projDiscretization_mem hfin hne x

lemma isDiscretizationMap_projDiscretization {X : Type*} [NormedAddCommGroup X]
    {C : Set X} {B : ℕ} (hfin : C.Finite) (hne : C.Nonempty) (hcard : C.ncard = 2 ^ B) :
    IsDiscretizationMap B (projDiscretization C) := by
  rw [isDiscretizationMap_iff, range_projDiscretization hfin hne]
  exact ⟨hfin, hcard⟩

/-! ### 2. Dyadic Subintervals, `L^∞` Helpers, and Wavelet Structure -/

private lemma two_zpow_neg_succ_eq (l : ℕ) :
    (2 : ℝ) ^ (-((l + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(l : ℤ)) / 2 := by
  push_cast; rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one, div_eq_mul_inv]

private lemma two_zpow_neg_eq_two_mul (l : ℕ) :
    (2 : ℝ) ^ (-(l : ℤ)) = 2 * (2 : ℝ) ^ (-((l : ℤ) + 1)) := by
  rw [← Int.natCast_add_one, two_zpow_neg_succ_eq]; ring

private lemma dyadicU_left_subset (l i : ℕ) : dyadicU (l + 1) (2 * i) ⊆ dyadicU l i := by
  intro x hx; rw [mem_dyadicU] at hx ⊢; rw [two_zpow_neg_succ_eq] at hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
  push_cast at hx; constructor <;> linarith

private lemma dyadicU_right_subset (l i : ℕ) : dyadicU (l + 1) (2 * i + 1) ⊆ dyadicU l i := by
  intro x hx; rw [mem_dyadicU] at hx ⊢; rw [two_zpow_neg_succ_eq] at hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
  push_cast at hx; constructor <;> linarith

private lemma dyadicU_eq_left_union_right (l i : ℕ) :
    dyadicU l i = dyadicU (l + 1) (2 * i) ∪ dyadicU (l + 1) (2 * i + 1) := by
  refine Subset.antisymm ?_ (union_subset (dyadicU_left_subset l i) (dyadicU_right_subset l i))
  intro x hx; rw [mem_dyadicU] at hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
  by_cases hmid : x < ((i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(l : ℤ))
  · left; rw [mem_dyadicU, two_zpow_neg_succ_eq]; push_cast; constructor <;> linarith
  · right; push Not at hmid; rw [mem_dyadicU, two_zpow_neg_succ_eq]
    push_cast; constructor <;> linarith

private lemma dyadicU_nonempty (l i : ℕ) : (dyadicU l i).Nonempty := by
  refine ⟨(i : ℝ) * (2 : ℝ) ^ (-(l : ℤ)), ?_⟩
  rw [mem_dyadicU]; have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
  exact ⟨le_rfl, by linarith⟩

private lemma dyadicU_subset_div {l₁ l₂ i₂ : ℕ} (hle : l₁ ≤ l₂) :
    dyadicU l₂ i₂ ⊆ dyadicU l₁ (i₂ / 2 ^ (l₂ - l₁)) := by
  intro x hx; rw [mem_dyadicU] at hx ⊢
  set d := l₂ - l₁
  have hdiv1 : ((i₂ / 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ d ≤ (i₂ : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self i₂ (2 ^ d)
  have hdiv2 : (i₂ : ℝ) + 1 ≤ (((i₂ / 2 ^ d : ℕ) : ℝ) + 1) * (2 : ℝ) ^ d := by
    have hposd : 0 < 2 ^ d := by positivity
    have hlt : i₂ < (i₂ / 2 ^ d + 1) * 2 ^ d := by
      have hdm := Nat.div_add_mod i₂ (2 ^ d); have hml := Nat.mod_lt i₂ hposd; nlinarith
    exact_mod_cast hlt
  have hl : -(l₁ : ℤ) = (d : ℤ) + -(l₂ : ℤ) := by
    have : l₂ = l₁ + d := (Nat.add_sub_of_le hle).symm
    omega
  have hpow : (2 : ℝ) ^ (-(l₁ : ℤ)) = (2 : ℝ) ^ d * (2 : ℝ) ^ (-(l₂ : ℤ)) := by
    rw [hl, zpow_add₀ (by norm_num), zpow_natCast]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(l₂ : ℤ)) := by positivity
  rw [hpow]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hdiv1 hpos2.le, hx.1],
    by linarith [mul_le_mul_of_nonneg_right hdiv2 hpos2.le, hx.2]⟩

private lemma dyadicU_subset_of_inter_nonempty {l₁ l₂ i₁ i₂ : ℕ} (hle : l₁ ≤ l₂)
    (hne : (dyadicU l₂ i₂ ∩ dyadicU l₁ i₁).Nonempty) : dyadicU l₂ i₂ ⊆ dyadicU l₁ i₁ := by
  rcases hne with ⟨x, hx2, hx1⟩
  have hsub := dyadicU_subset_div (i₂ := i₂) hle
  have heq : i₂ / 2 ^ (l₂ - l₁) = i₁ := by
    by_contra hne'; exact Set.disjoint_left.mp (dyadicU_disjoint hne') (hsub hx2) hx1
  simpa [heq] using hsub

private lemma mul_two_pow_add_lt {L₀ N j t : ℕ} (hLN : L₀ ≤ N) (hj : j < 2 ^ L₀)
    (ht : t < 2 ^ (N - L₀)) : j * 2 ^ (N - L₀) + t < 2 ^ N := by
  have hpow : 2 ^ N = 2 ^ L₀ * 2 ^ (N - L₀) := by rw [← pow_add, Nat.add_sub_of_le hLN]
  have h1 : j * 2 ^ (N - L₀) + t < (j + 1) * 2 ^ (N - L₀) := by nlinarith
  have h2 : (j + 1) * 2 ^ (N - L₀) ≤ 2 ^ L₀ * 2 ^ (N - L₀) := Nat.mul_le_mul_right _ hj
  omega

private lemma dyadicU_mul_add_subset {l₁ l₂ i₁ t : ℕ} (hle : l₁ ≤ l₂)
    (ht : t < 2 ^ (l₂ - l₁)) : dyadicU l₂ (i₁ * 2 ^ (l₂ - l₁) + t) ⊆ dyadicU l₁ i₁ := by
  have hdiv : (i₁ * 2 ^ (l₂ - l₁) + t) / 2 ^ (l₂ - l₁) = i₁ := by
    have hpos : 0 < 2 ^ (l₂ - l₁) := by positivity
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ht,
      Nat.zero_add]
  simpa [hdiv] using dyadicU_subset_div (i₂ := i₁ * 2 ^ (l₂ - l₁) + t) hle

private lemma dyadicMeasure_le_of_subset {l₁ i₁ l₂ i₂ : ℕ}
    (hsub : dyadicU l₂ i₂ ⊆ dyadicU l₁ i₁) : dyadicMeasure l₂ i₂ ≤ dyadicMeasure l₁ i₁ := by
  rw [dyadicMeasure_def, dyadicMeasure_def]; exact Measure.restrict_mono hsub le_rfl

private lemma dyadicMeasure_pos_of_subset {l₁ i₁ l₂ i₂ : ℕ}
    (hsub : dyadicU l₂ i₂ ⊆ dyadicU l₁ i₁) : 0 < dyadicMeasure l₁ i₁ (dyadicU l₂ i₂) := by
  rw [dyadicMeasure_def, Measure.restrict_apply (measurableSet_dyadicU l₂ i₂),
    Set.inter_eq_left.mpr hsub, volume_dyadicU]
  exact ENNReal.ofReal_pos.mpr (by positivity)

private lemma pos_dyadicMeasure_mono_inter {N k : ℕ} {S T : Set ℝ}
    (hpos : 0 < dyadicMeasure N k S) (hsub : S ∩ dyadicU N k ⊆ T) :
    0 < dyadicMeasure N k T := by
  rw [dyadicMeasure_def, Measure.restrict_apply' (measurableSet_dyadicU N k)] at hpos ⊢
  exact hpos.trans_le (measure_mono (Set.subset_inter hsub Set.inter_subset_right))

private lemma norm_restrictDyadic_le_of_subset {l₁ i₁ l₂ i₂ : ℕ}
    (h₁ : i₁ < 2 ^ l₁) (h₂ : i₂ < 2 ^ l₂) (hsub : dyadicU l₂ i₂ ⊆ dyadicU l₁ i₁)
    (f : Lp ℝ ⊤ unitMeasure) : ‖restrictDyadic h₂ f‖ ≤ ‖restrictDyadic h₁ f‖ := by
  refine norm_lp_top_le_of_ae_bound _ (norm_nonneg _) ?_
  have hae1 : ∀ᵐ x ∂dyadicMeasure l₂ i₂, ‖restrictDyadic h₁ f x‖ ≤ ‖restrictDyadic h₁ f‖ :=
    ae_mono (dyadicMeasure_le_of_subset hsub) (ae_norm_le_lp_top _)
  filter_upwards [hae1, restrictDyadic_ae_eq h₂ f,
    ae_mono (dyadicMeasure_le_of_subset hsub) (restrictDyadic_ae_eq h₁ f)] with x hx1 hx2 hx3
  simpa [hx2, hx3] using hx1

private lemma restrictDyadic_sub_ae_eq {L j : ℕ} (hj : j < 2 ^ L)
    {f g : Lp ℝ ⊤ unitMeasure} {fn gn : ℝ → ℝ}
    (hf : (f : ℝ → ℝ) =ᵐ[unitMeasure] fn) (hg : (g : ℝ → ℝ) =ᵐ[unitMeasure] gn) :
    ((restrictDyadic hj f - restrictDyadic hj g : Lp ℝ ⊤ (dyadicMeasure L j)) : ℝ → ℝ)
      =ᵐ[dyadicMeasure L j] fun x ↦ fn x - gn x := by
  have hsub : ((restrictDyadic hj f - restrictDyadic hj g : Lp ℝ ⊤ (dyadicMeasure L j)) :
      ℝ → ℝ) =ᵐ[dyadicMeasure L j]
      fun x ↦ restrictDyadic hj f x - restrictDyadic hj g x := Lp.coeFn_sub _ _
  filter_upwards [restrictDyadic_ae_eq hj f, restrictDyadic_ae_eq hj g, hsub,
    ae_mono (dyadicMeasure_le_unitMeasure hj) hf,
    ae_mono (dyadicMeasure_le_unitMeasure hj) hg] with x h1 h2 h3 h4 h5
  rw [h3, h1, h2, h4, h5]

private lemma le_norm_lp_top_of_pos_ae {μ : Measure ℝ} (f : Lp ℝ ⊤ μ) {fn : ℝ → ℝ}
    (hae : (f : ℝ → ℝ) =ᵐ[μ] fn) {c : ℝ}
    (hpos : ∀ r < c, 0 < μ {x | r ≤ |fn x|}) : c ≤ ‖f‖ := by
  refine le_norm_lp_top_of_pos_measure f fun r hr ↦ ?_
  have hae_null : μ {x | fn x ≠ f x} = 0 := by rw [← ae_iff]; exact hae.symm
  by_contra hle
  have hzero : μ {x | r ≤ ‖f x‖} = 0 := le_antisymm (not_lt.mp hle) zero_le
  have hsub : {x | r ≤ |fn x|} ⊆ {x | r ≤ ‖f x‖} ∪ {x | fn x ≠ f x} := by
    intro x hx
    by_cases heq : fn x = f x
    · left; change r ≤ ‖f x‖; rwa [← heq, Real.norm_eq_abs]
    · right; exact heq
  exact (hpos r hr).ne' (measure_mono_null hsub (measure_union_null hzero hae_null))

private lemma waveletPartial_eq_sum (N : ℕ) (b : SignSeq) (x : ℝ) :
    waveletPartial N b x = ∑ l ∈ Finset.range N, waveletLevel l b x := by
  induction N with
  | zero => simp
  | succ N ih => rw [waveletPartial_succ, ih, Finset.sum_range_succ]

private lemma waveletPartial_add (N r : ℕ) (b : SignSeq) (x : ℝ) :
    waveletPartial (N + r) b x =
      waveletPartial N b x + ∑ m ∈ Finset.range r, waveletLevel (N + m) b x := by
  rw [waveletPartial_eq_sum, waveletPartial_eq_sum, Finset.sum_range_add]

private lemma waveletLevel_eq_of_mem_dyadicU {l : ℕ} {i : Fin (2 ^ l)} {b : SignSeq} {x : ℝ}
    (hx : x ∈ dyadicU l i.val) :
    waveletLevel l b x = signVal (b l i) * haarChild l i.val x :=
  waveletLevel_def l b x ▸ Finset.sum_eq_single i
    (fun m _ hm ↦ by
      rw [haarChild_eq_zero_of_notMem fun hxm ↦
        Set.disjoint_left.mp (dyadicU_disjoint (Fin.val_ne_of_ne hm)) hxm hx, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma haarChild_ne_zero_of_mem {l i : ℕ} {x : ℝ} (hx : x ∈ dyadicU l i) :
    haarChild l i x ≠ 0 := by
  have hx_lr : x ∈ dyadicU (l + 1) (2 * i) ∪ dyadicU (l + 1) (2 * i + 1) := by
    rwa [← dyadicU_eq_left_union_right]
  rcases hx_lr with h | h
  · rw [haarChild_on_left h]; positivity
  · rw [haarChild_on_right h]; norm_num; positivity

private def negSign (b : SignSeq) : SignSeq := fun l m ↦ !(b l m)

private lemma signVal_negSign (b : SignSeq) (l : ℕ) (m : Fin (2 ^ l)) :
    signVal (negSign b l m) = -signVal (b l m) := by
  cases hb : b l m <;> simp [negSign, hb]

private lemma waveletLevel_negSign (k : ℕ) (b : SignSeq) (x : ℝ) :
    waveletLevel k (negSign b) x = -waveletLevel k b x := by
  simp only [waveletLevel_def, signVal_negSign, neg_mul, Finset.sum_neg_distrib]

private lemma waveletPartial_negSign (N : ℕ) (b : SignSeq) (x : ℝ) :
    waveletPartial N (negSign b) x = -waveletPartial N b x := by
  induction N with
  | zero => simp
  | succ N ih => rw [waveletPartial_succ, waveletPartial_succ, ih, waveletLevel_negSign]; ring

private lemma waveletSeries_negSign (b : SignSeq) (x : ℝ) :
    waveletSeries (negSign b) x = -waveletSeries b x := by
  have h0 : waveletSeries (negSign b) x = ∑' r : ℕ, waveletLevel r (negSign b) x := by
    simpa [waveletPartial_zero] using waveletSeries_sub_waveletPartial 0 (negSign b) x
  have h1 : waveletSeries b x = ∑' r : ℕ, waveletLevel r b x := by
    simpa [waveletPartial_zero] using waveletSeries_sub_waveletPartial 0 b x
  rw [h0, h1]; simp_rw [waveletLevel_negSign, tsum_neg]

/-! ### 3. Tail Supremum (`thm:truncation_error`) -/

private def upIdx (N j : ℕ) (hj : j < 2 ^ N) (b : SignSeq) : (r : ℕ) → Fin (2 ^ (N + r))
  | 0 => ⟨j, by simpa using hj⟩
  | r + 1 =>
    let i := upIdx N j hj b r
    if b (N + r) i then
      ⟨2 * i.val, by have := i.isLt; rw [← Nat.add_assoc, pow_succ']; omega⟩
    else
      ⟨2 * i.val + 1, by have := i.isLt; rw [← Nat.add_assoc, pow_succ']; omega⟩

private lemma dyadicU_upIdx_le_subset (N j : ℕ) (hj : j < 2 ^ N) (b : SignSeq)
    {m r : ℕ} (hmr : m ≤ r) :
    dyadicU (N + r) (upIdx N j hj b r).val ⊆ dyadicU (N + m) (upIdx N j hj b m).val := by
  induction r with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact Subset.rfl
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hmr with rfl | hlt
    · exact Subset.rfl
    · refine Subset.trans ?_ (ih (Nat.lt_succ_iff.mp hlt))
      change dyadicU (N + r + 1) _ ⊆ _
      dsimp [upIdx]
      split_ifs
      · exact dyadicU_left_subset (N + r) (upIdx N j hj b r).val
      · exact dyadicU_right_subset (N + r) (upIdx N j hj b r).val

private lemma sum_two_zpow_range (N r : ℕ) :
    ∑ m ∈ Finset.range r, (2 : ℝ) ^ (-(((N + m : ℕ) : ℤ) + 1)) =
      (2 : ℝ) ^ (-(N : ℤ)) - (2 : ℝ) ^ (-((N + r : ℕ) : ℤ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, ← Int.natCast_add_one (N + r), two_zpow_neg_succ_eq (N + r),
      show N + (r + 1) = (N + r) + 1 by omega, two_zpow_neg_succ_eq (N + r)]
    ring

private lemma pos_measure_dyadic_sub_ge (N j : ℕ) (hj : j < 2 ^ N) (b : SignSeq)
    {s : ℝ} (hs : s < (2 : ℝ) ^ (-(N : ℤ))) :
    0 < dyadicMeasure N j {x | s ≤ waveletSeries b x - waveletPartial N b x} := by
  have hdiff : 0 < ((2 : ℝ) ^ (-(N : ℤ)) - s) / (2 * (2 : ℝ) ^ (-(N : ℤ))) := by positivity
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hdiff (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_eq : (2 : ℝ) ^ (-((N + r : ℕ) : ℤ)) = (2 : ℝ) ^ (-(N : ℤ)) * (1 / 2 : ℝ) ^ r := by
    push_cast; rw [neg_add, zpow_add₀ (by norm_num)]
    simp [zpow_neg, one_div]
  have h2le : 2 * (2 : ℝ) ^ (-((N + r : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(N : ℤ)) - s := by
    rw [hpow_eq]
    have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ (-(N : ℤ)) := by positivity
    calc 2 * ((2 : ℝ) ^ (-(N : ℤ)) * (1 / 2 : ℝ) ^ r)
        = (2 * (2 : ℝ) ^ (-(N : ℤ))) * (1 / 2 : ℝ) ^ r := by ring
      _ ≤ (2 * (2 : ℝ) ^ (-(N : ℤ))) *
            (((2 : ℝ) ^ (-(N : ℤ)) - s) / (2 * (2 : ℝ) ^ (-(N : ℤ)))) :=
          mul_le_mul_of_nonneg_left hr.le hpos.le
      _ = (2 : ℝ) ^ (-(N : ℤ)) - s := by field_simp
  have hsub_set : dyadicU (N + r) (upIdx N j hj b r).val ⊆
      {x | s ≤ waveletSeries b x - waveletPartial N b x} := by
    intro x hx; change s ≤ waveletSeries b x - waveletPartial N b x
    have hfin : ∑ m ∈ Finset.range r, waveletLevel (N + m) b x =
        (2 : ℝ) ^ (-(N : ℤ)) - (2 : ℝ) ^ (-((N + r : ℕ) : ℤ)) := by
      rw [← sum_two_zpow_range N r]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_lt := Finset.mem_range.mp hm
      have hx_m := dyadicU_upIdx_le_subset N j hj b hm_lt.le hx
      have hx_s := dyadicU_upIdx_le_subset N j hj b hm_lt hx
      rw [waveletLevel_eq_of_mem_dyadicU hx_m]
      change x ∈ dyadicU (N + m + 1) (upIdx N j hj b (m + 1)).val at hx_s
      dsimp [upIdx] at hx_s
      split_ifs at hx_s with hbi
      · rw [haarChild_on_left hx_s, hbi, signVal_true, one_mul]
      · have hbf : b (N + m) (upIdx N j hj b m) = false := Bool.eq_false_iff.mpr hbi
        rw [haarChild_on_right hx_s, hbf, signVal_false]; ring
    have hadd := waveletPartial_add N r b x
    have htail := (abs_le.mp (abs_waveletSeries_sub_waveletPartial_le (N + r) b x)).1
    linarith
  have hsub_u : dyadicU (N + r) (upIdx N j hj b r).val ⊆ dyadicU N j := by
    simpa [upIdx] using dyadicU_upIdx_le_subset N j hj b (Nat.zero_le r)
  exact (dyadicMeasure_pos_of_subset hsub_u).trans_le (measure_mono hsub_set)

/-- Tail supremum of `g(·; b) - g_{N-1}(·; b)` on `\mathcal{U}_j^{(N)}`. -/
theorem essSup_waveletSeries_sub_waveletPartial {N j : ℕ} (hj : j < 2 ^ N) (b : SignSeq) :
    essSup (fun x ↦ waveletSeries b x - waveletPartial N b x) (dyadicMeasure N j) =
      (2 : ℝ) ^ (-(N : ℤ)) := by
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) (ae (dyadicMeasure N j))
      (fun x ↦ waveletSeries b x - waveletPartial N b x) :=
    ⟨(2 : ℝ) ^ (-(N : ℤ)), Filter.eventually_map.mpr (Filter.Eventually.of_forall fun x ↦
      (abs_le.mp (abs_waveletSeries_sub_waveletPartial_le N b x)).2)⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (ae (dyadicMeasure N j))
      (fun x ↦ waveletSeries b x - waveletPartial N b x) :=
    ⟨-((2 : ℝ) ^ (-(N : ℤ))), fun c hc ↦ by
      have hlo : ∀ᵐ x ∂dyadicMeasure N j,
          -((2 : ℝ) ^ (-(N : ℤ))) ≤ waveletSeries b x - waveletPartial N b x :=
        Filter.Eventually.of_forall fun x ↦
          (abs_le.mp (abs_waveletSeries_sub_waveletPartial_le N b x)).1
      rcases (hlo.and (Filter.eventually_map.mp hc)).exists with ⟨x, hx1, hx2⟩
      exact hx1.trans hx2⟩
  refine le_antisymm ?_ ?_
  · exact essSup_le_of_ae_le ((2 : ℝ) ^ (-(N : ℤ))) (Filter.Eventually.of_forall fun x ↦
      (abs_le.mp (abs_waveletSeries_sub_waveletPartial_le N b x)).2) hcobdd
  · by_contra hlt; push Not at hlt
    set s := (essSup (fun x ↦ waveletSeries b x - waveletPartial N b x) (dyadicMeasure N j) +
      (2 : ℝ) ^ (-(N : ℤ))) / 2
    have hlt_s : essSup (fun x ↦ waveletSeries b x - waveletPartial N b x)
        (dyadicMeasure N j) < s := by dsimp [s]; linarith
    have hs_lt : s < (2 : ℝ) ^ (-(N : ℤ)) := by dsimp [s]; linarith
    have hae := ae_lt_of_essSup_lt hlt_s hbdd
    rw [ae_iff] at hae
    exact (pos_measure_dyadic_sub_ge N j hj b hs_lt).ne' (by simpa [not_lt] using hae)

/-- Tail supremum of `g_{N-1}(·; b) - g(·; b)` on `\mathcal{U}_j^{(N)}`. -/
theorem essSup_waveletPartial_sub_waveletSeries {N j : ℕ} (hj : j < 2 ^ N) (b : SignSeq) :
    essSup (fun x ↦ waveletPartial N b x - waveletSeries b x) (dyadicMeasure N j) =
      (2 : ℝ) ^ (-(N : ℤ)) := by
  have heq : (fun x ↦ waveletPartial N b x - waveletSeries b x) =
      fun x ↦ waveletSeries (negSign b) x - waveletPartial N (negSign b) x := by
    ext x; rw [waveletSeries_negSign, waveletPartial_negSign]; ring
  rw [heq]
  exact essSup_waveletSeries_sub_waveletPartial hj (negSign b)

/-- Exact `L^∞(\mathcal{U}_j^{(N)})` norm of the truncation tail `g(·; b) - g_{N-1}(·; b)`. -/
theorem norm_restrictDyadic_radHaar_sub_partial {N j : ℕ} (hj : j < 2 ^ N) (b : SignSeq) :
    ‖restrictDyadic hj (radHaarLp b) - restrictDyadic hj (radHaarPartialLp N b)‖ =
      (2 : ℝ) ^ (-(N : ℤ)) := by
  have hae := restrictDyadic_sub_ae_eq hj (radHaarLp_ae_eq b) (radHaarPartialLp_ae_eq N b)
  refine le_antisymm ?_ ?_
  · refine norm_lp_top_le_of_ae_bound _ (by positivity) ?_
    filter_upwards [hae] with x hx
    rw [hx, Real.norm_eq_abs]; exact abs_waveletSeries_sub_waveletPartial_le N b x
  · refine le_norm_lp_top_of_pos_ae _ hae fun r hr ↦ ?_
    refine (pos_measure_dyadic_sub_ge N j hj b hr).trans_le (measure_mono fun x hx ↦ ?_)
    change r ≤ waveletSeries b x - waveletPartial N b x at hx
    change r ≤ |waveletSeries b x - waveletPartial N b x|
    exact hx.trans (le_abs_self _)

/-- Integer-level Tail Supremum (`thm:truncation_error`) for `L ∈ ℕ_{-1}`. -/
theorem truncation_error {L : ℤ} (hL : -1 ≤ L) {j : ℕ} (hj : j < 2 ^ (L + 1).toNat)
    (b : SignSeq) :
    essSup (fun x ↦ waveletSeries b x - waveletPartial (L + 1).toNat b x)
        (dyadicMeasure (L + 1).toNat j) = (2 : ℝ) ^ (-L - 1) ∧
      essSup (fun x ↦ waveletPartial (L + 1).toNat b x - waveletSeries b x)
        (dyadicMeasure (L + 1).toNat j) = (2 : ℝ) ^ (-L - 1) ∧
      ‖restrictDyadic hj (radHaarLp b) -
        restrictDyadic hj (radHaarPartialLp (L + 1).toNat b)‖ = (2 : ℝ) ^ (-L - 1) := by
  have hexp : -((L + 1).toNat : ℤ) = -L - 1 := by omega
  have h1 := essSup_waveletSeries_sub_waveletPartial hj b
  have h2 := essSup_waveletPartial_sub_waveletSeries hj b
  have h3 := norm_restrictDyadic_radHaar_sub_partial hj b
  rw [hexp] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ### 4. Minimum Distance of Wavelet Series (`thm:wavelet_distance_lower`) -/

/-- Set of truncation levels `l ∈ ℕ` where `g_l(·; b)` and `g_l(·; c)` differ on
    `\mathcal{U}_j^{(L_0)}`. -/
def diffLevels (L₀ j : ℕ) (b c : SignSeq) : Set ℕ :=
  {l | ∃ x ∈ dyadicU L₀ j, waveletPartial (l + 1) b x ≠ waveletPartial (l + 1) c x}

lemma mem_diffLevels_iff {L₀ j l : ℕ} {b c : SignSeq} :
    l ∈ diffLevels L₀ j b c ↔
      ∃ x ∈ dyadicU L₀ j, waveletPartial (l + 1) b x ≠ waveletPartial (l + 1) c x := Iff.rfl

private lemma waveletPartial_eq_of_lt_diff {L₀ L j : ℕ} {b c : SignSeq}
    (hmin : ∀ l < L, ∀ x ∈ dyadicU L₀ j,
      waveletPartial (l + 1) b x = waveletPartial (l + 1) c x)
    {x : ℝ} (hx : x ∈ dyadicU L₀ j) : waveletPartial L b x = waveletPartial L c x := by
  cases L with
  | zero => simp
  | succ l => exact hmin l (Nat.lt_succ_self l) x hx

private lemma wavelet_distance_lower_oriented {L₀ L K j k : ℕ}
    (hj : j < 2 ^ L₀) (hk : k < 2 ^ (K + 1)) (hLK : L ≤ K)
    (hsub : dyadicU (K + 1) k ⊆ dyadicU L₀ j) (b c : SignSeq)
    (hprev : ∀ x ∈ dyadicU (K + 1) k, waveletPartial L b x = waveletPartial L c x)
    (hb : ∀ x ∈ dyadicU (K + 1) k, waveletLevel L b x = (2 : ℝ) ^ (-((L : ℤ) + 1)))
    (hc : ∀ x ∈ dyadicU (K + 1) k, waveletLevel L c x = -((2 : ℝ) ^ (-((L : ℤ) + 1)))) :
    (2 : ℝ) ^ (-(K : ℤ)) ≤
      ‖restrictDyadic hj (radHaarLp b) - restrictDyadic hj (radHaarLp c)‖ := by
  have hsub_le : ‖restrictDyadic hk (radHaarLp b) - restrictDyadic hk (radHaarLp c)‖ ≤
      ‖restrictDyadic hj (radHaarLp b) - restrictDyadic hj (radHaarLp c)‖ := by
    rw [← restrictDyadic_sub, ← restrictDyadic_sub]
    exact norm_restrictDyadic_le_of_subset hj hk hsub _
  refine le_trans ?_ hsub_le
  have hae := restrictDyadic_sub_ae_eq hk (radHaarLp_ae_eq b) (radHaarLp_ae_eq c)
  refine le_norm_lp_top_of_pos_ae _ hae fun r hr ↦ ?_
  have ht : r - (2 : ℝ) ^ (-((K : ℤ) + 1)) < (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) := by
    have hpow : (2 : ℝ) ^ (-((K + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((K : ℤ) + 1)) := by push_cast; rfl
    linarith [hr, hpow, two_zpow_neg_eq_two_mul K]
  refine pos_dyadicMeasure_mono_inter (pos_measure_dyadic_sub_ge (K + 1) k hk b ht) ?_
  rintro x ⟨hxt, hxk⟩
  have hc_nonpos : waveletSeries c x - waveletPartial L c x ≤ 0 := by
    have hsplit : waveletSeries c x - waveletPartial L c x =
        (waveletSeries c x - waveletPartial (L + 1) c x) + waveletLevel L c x := by
      rw [waveletPartial_succ]; ring
    have hbd := (abs_le.mp (abs_waveletSeries_sub_waveletPartial_le (L + 1) c x)).2
    have hpow : (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((L : ℤ) + 1)) := by push_cast; rfl
    rw [hsplit, hc x hxk]; linarith
  have hb_gap :
      (2 : ℝ) ^ (-((K : ℤ) + 1)) ≤ waveletPartial (K + 1) b x - waveletPartial L b x := by
    have hIco : waveletPartial (K + 1) b x - waveletPartial L b x =
        waveletLevel L b x + ∑ l ∈ Finset.Ico (L + 1) (K + 1), waveletLevel l b x := by
      rw [waveletPartial_eq_sum, waveletPartial_eq_sum,
        ← Finset.sum_Ico_eq_sub _ (Nat.le_succ_of_le hLK),
        Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hLK)]
    have hsum_bd : -(∑ l ∈ Finset.Ico (L + 1) (K + 1), (2 : ℝ) ^ (-((l : ℤ) + 1))) ≤
        ∑ l ∈ Finset.Ico (L + 1) (K + 1), waveletLevel l b x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun l _ ↦ by linarith [(abs_le.mp (abs_waveletLevel_le l b x)).1]
    have hgeom : ∑ l ∈ Finset.Ico (L + 1) (K + 1), (2 : ℝ) ^ (-((l : ℤ) + 1)) =
        (2 : ℝ) ^ (-((L : ℤ) + 1)) - (2 : ℝ) ^ (-((K : ℤ) + 1)) := by
      have hshift : ∑ l ∈ Finset.Ico (L + 1) (K + 1), (2 : ℝ) ^ (-((l : ℤ) + 1)) =
          ∑ m ∈ Finset.range (K - L), (2 : ℝ) ^ (-(((L + 1 + m : ℕ) : ℤ) + 1)) := by
        rw [Finset.sum_Ico_eq_sum_range, show K + 1 - (L + 1) = K - L by omega]
      rw [hshift, sum_two_zpow_range (L + 1) (K - L), show L + 1 + (K - L) = K + 1 by omega]
      push_cast; rfl
    rw [hIco, hb x hxk]; linarith
  have hprev_x := hprev x hxk
  change r - (2 : ℝ) ^ (-((K : ℤ) + 1)) ≤ waveletSeries b x - waveletPartial (K + 1) b x at hxt
  exact (by linarith : r ≤ waveletSeries b x - waveletSeries c x).trans (le_abs_self _)

/-- Minimum `L^∞(\mathcal{U}_j^{(L_0)})` separation from an explicit first differing level `L`. -/
theorem wavelet_distance_lower_of_level {L₀ L j : ℕ} (hj : j < 2 ^ L₀) (b c : SignSeq)
    (hmin : ∀ l < L, ∀ x ∈ dyadicU L₀ j,
      waveletPartial (l + 1) b x = waveletPartial (l + 1) c x)
    (hdiff : ∃ x ∈ dyadicU L₀ j, waveletPartial (L + 1) b x ≠ waveletPartial (L + 1) c x) :
    (2 : ℝ) ^ (-max (L : ℤ) ((L₀ : ℤ) - 1)) ≤
      ‖restrictDyadic hj (radHaarLp b) - restrictDyadic hj (radHaarLp c)‖ := by
  have hex : ∃ x₀ ∈ dyadicU L₀ j, ∃ i : Fin (2 ^ L), x₀ ∈ dyadicU L i.val ∧ b L i ≠ c L i := by
    rcases hdiff with ⟨x₀, hx₀, hne⟩
    have hprev := waveletPartial_eq_of_lt_diff hmin hx₀
    have hlev : waveletLevel L b x₀ ≠ waveletLevel L c x₀ := fun heq ↦
      hne (by rw [waveletPartial_succ, waveletPartial_succ, hprev, heq])
    by_contra hall; push Not at hall; apply hlev
    rw [waveletLevel_def, waveletLevel_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxi : x₀ ∈ dyadicU L i.val
    · rw [hall x₀ hx₀ i hxi]
    · rw [haarChild_eq_zero_of_notMem hxi, mul_zero, mul_zero]
  rcases hex with ⟨x₀, hx₀, i, hxi, hbc⟩
  set K : ℕ := max L (L₀ - 1)
  have hK : max (L : ℤ) ((L₀ : ℤ) - 1) = (K : ℤ) := by omega
  have hLK : L ≤ K := le_max_left _ _
  rw [hK]
  have hpick : ∃ k < 2 ^ (K + 1), dyadicU (K + 1) k ⊆ dyadicU L₀ j ∧
      ((∀ x ∈ dyadicU (K + 1) k, haarChild L i.val x = (2 : ℝ) ^ (-((L : ℤ) + 1))) ∨
       (∀ x ∈ dyadicU (K + 1) k, haarChild L i.val x = -((2 : ℝ) ^ (-((L : ℤ) + 1))))) ∧
      dyadicU (K + 1) k ⊆ dyadicU L i.val := by
    by_cases hlt : L < L₀
    · have hKeq : K + 1 = L₀ := by omega
      have hsub_i := dyadicU_subset_of_inter_nonempty hlt.le ⟨x₀, hx₀, hxi⟩
      refine ⟨j, by simpa [hKeq] using hj, by simp [hKeq], ?_, by simpa [hKeq] using hsub_i⟩
      have hx_lr : x₀ ∈ dyadicU (L + 1) (2 * i.val) ∪ dyadicU (L + 1) (2 * i.val + 1) := by
        rwa [← dyadicU_eq_left_union_right]
      rcases hx_lr with hx_l | hx_r
      · left; intro x hx; rw [hKeq] at hx
        exact haarChild_on_left (dyadicU_subset_of_inter_nonempty hlt ⟨x₀, hx₀, hx_l⟩ hx)
      · right; intro x hx; rw [hKeq] at hx
        exact haarChild_on_right (dyadicU_subset_of_inter_nonempty hlt ⟨x₀, hx₀, hx_r⟩ hx)
    · have hL₀L : L₀ ≤ L := not_lt.mp hlt
      have hKeq : K = L := by omega
      refine ⟨2 * i.val, by rw [hKeq, pow_succ']; omega, ?_, ?_, ?_⟩
      · rw [hKeq]; exact (dyadicU_left_subset L i.val).trans
          (dyadicU_subset_of_inter_nonempty hL₀L ⟨x₀, hxi, hx₀⟩)
      · left; intro x hx; rw [hKeq] at hx; exact haarChild_on_left hx
      · rw [hKeq]; exact dyadicU_left_subset L i.val
  rcases hpick with ⟨k, hk, hsub, hhaar, hsub_i⟩
  have hflip : signVal (c L i) = -signVal (b L i) := by
    cases hb : b L i <;> cases hc : c L i <;> simp_all
  have hsign_cases : (∀ x ∈ dyadicU (K + 1) k,
        waveletLevel L b x = (2 : ℝ) ^ (-((L : ℤ) + 1)) ∧
        waveletLevel L c x = -((2 : ℝ) ^ (-((L : ℤ) + 1)))) ∨
      (∀ x ∈ dyadicU (K + 1) k,
        waveletLevel L c x = (2 : ℝ) ^ (-((L : ℤ) + 1)) ∧
        waveletLevel L b x = -((2 : ℝ) ^ (-((L : ℤ) + 1)))) := by
    have hlev : ∀ b' : SignSeq, ∀ x ∈ dyadicU (K + 1) k,
        waveletLevel L b' x = signVal (b' L i) * haarChild L i.val x :=
      fun b' x hx ↦ waveletLevel_eq_of_mem_dyadicU (hsub_i hx)
    rcases hhaar with hh | hh
    · cases hb : b L i
      · right; intro x hx
        rw [hlev c x hx, hlev b x hx, hflip, hb, hh x hx, signVal_false]
        constructor <;> ring
      · left; intro x hx
        rw [hlev b x hx, hlev c x hx, hflip, hb, hh x hx, signVal_true]
        constructor <;> ring
    · cases hb : b L i
      · left; intro x hx
        rw [hlev b x hx, hlev c x hx, hflip, hb, hh x hx, signVal_false]
        constructor <;> ring
      · right; intro x hx
        rw [hlev c x hx, hlev b x hx, hflip, hb, hh x hx, signVal_true]
        constructor <;> ring
  rcases hsign_cases with hdir | hdir
  · exact wavelet_distance_lower_oriented hj hk hLK hsub b c
      (fun x hx ↦ waveletPartial_eq_of_lt_diff hmin (hsub hx))
      (fun x hx ↦ (hdir x hx).1) (fun x hx ↦ (hdir x hx).2)
  · rw [norm_sub_rev]
    exact wavelet_distance_lower_oriented hj hk hLK hsub c b
      (fun x hx ↦ (waveletPartial_eq_of_lt_diff hmin (hsub hx)).symm)
      (fun x hx ↦ (hdir x hx).1) (fun x hx ↦ (hdir x hx).2)

/-- Full `ℕ∞` minimum distance theorem (`thm:wavelet_distance_lower`) via `sInf`. -/
theorem wavelet_distance_lower {L₀ j : ℕ} (hj : j < 2 ^ L₀) (b c : SignSeq) :
    ENat.recTopCoe (0 : ℝ) (fun L : ℕ ↦ (2 : ℝ) ^ (-max (L : ℤ) ((L₀ : ℤ) - 1)))
        (sInf ((Nat.cast : ℕ → ℕ∞) '' diffLevels L₀ j b c)) ≤
      ‖restrictDyadic hj (radHaarLp b) - restrictDyadic hj (radHaarLp c)‖ := by
  classical
  by_cases hne : (diffLevels L₀ j b c).Nonempty
  · set L := Nat.find hne
    have hLmem : L ∈ diffLevels L₀ j b c := Nat.find_spec hne
    have hsInf : sInf ((Nat.cast : ℕ → ℕ∞) '' diffLevels L₀ j b c) = (L : ℕ∞) := by
      refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨L, hLmem, rfl⟩)
        (le_csInf ⟨(L : ℕ∞), L, hLmem, rfl⟩ ?_)
      rintro y ⟨l, hl, rfl⟩; exact_mod_cast Nat.find_min' hne hl
    rw [hsInf, ENat.recTopCoe_natCast]
    exact wavelet_distance_lower_of_level hj b c
      (fun l hl x hx ↦ not_not.mp fun hneq ↦ Nat.find_min hne hl ⟨x, hx, hneq⟩) hLmem
  · have hsInf : sInf ((Nat.cast : ℕ → ℕ∞) '' diffLevels L₀ j b c) = ⊤ := by
      rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, sInf_empty]
    rw [hsInf, ENat.recTopCoe_top]
    exact norm_nonneg _

/-! ### 5. General Discretization Bound (`thm:discretization_map_bound`) -/

private lemma bddAbove_projError_radHaarClass {L₀ j : ℕ} (hj : j < 2 ^ L₀)
    {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j))} (hCfin : C.Finite) :
    BddAbove (Set.range fun g : radHaarClass ↦
      ‖restrictDyadic hj g.1 - projDiscretization C (restrictDyadic hj g.1)‖) := by
  have hle1 : ∀ b : SignSeq, ‖restrictDyadic hj (radHaarLp b)‖ ≤ 1 := fun b ↦
    (norm_restrictDyadic_le hj _).trans (norm_lp_top_le_of_ae_bound _ zero_le_one (by
      filter_upwards [radHaarLp_ae_eq b] with x hx
      rw [hx, Real.norm_eq_abs]; exact abs_waveletSeries_le_one b x))
  by_cases hCne : C.Nonempty
  · rcases hCne with ⟨y₀, hy₀⟩
    refine ⟨1 + ‖y₀‖, ?_⟩
    rintro _ ⟨g, rfl⟩
    rcases (mem_radHaarClass_iff.mp g.2) with ⟨b, hb⟩
    have hproj := norm_sub_projDiscretization_le hCfin ⟨y₀, hy₀⟩ (restrictDyadic hj g.1) hy₀
    have htri := norm_sub_le (restrictDyadic hj g.1) y₀
    have h1 : ‖restrictDyadic hj g.1‖ ≤ 1 := hb ▸ hle1 b
    linarith
  · refine ⟨1, ?_⟩
    rintro _ ⟨g, rfl⟩
    rcases (mem_radHaarClass_iff.mp g.2) with ⟨b, hb⟩
    dsimp only
    rw [Set.not_nonempty_iff_eq_empty.mp hCne, projDiscretization_empty, sub_zero, ← hb]
    exact hle1 b

private def activeIndex (L₀ j : ℕ) (hj : j < 2 ^ L₀) (l : ℕ)
    (t : Fin (2 ^ (l - L₀))) : Fin (2 ^ l) :=
  if hl : l < L₀ then
    ⟨j / 2 ^ (L₀ - l), by
      have hpow : 2 ^ L₀ = 2 ^ (L₀ - l) * 2 ^ l := by
        rw [← pow_add, Nat.sub_add_cancel hl.le]
      exact Nat.div_lt_of_lt_mul (hpow ▸ hj)⟩
  else
    ⟨j * 2 ^ (l - L₀) + t.val, mul_two_pow_add_lt (not_lt.mp hl) hj t.isLt⟩

private lemma dyadicU_activeIndex_inter_nonempty (L₀ j : ℕ) (hj : j < 2 ^ L₀) (l : ℕ)
    (t : Fin (2 ^ (l - L₀))) :
    (dyadicU L₀ j ∩ dyadicU l (activeIndex L₀ j hj l t).val).Nonempty := by
  by_cases hl : l < L₀
  · simp only [activeIndex, hl, ↓reduceDIte]
    rw [Set.inter_eq_left.mpr (dyadicU_subset_div (i₂ := j) hl.le)]
    exact dyadicU_nonempty L₀ j
  · simp only [activeIndex, hl, ↓reduceDIte]
    rw [Set.inter_eq_right.mpr (dyadicU_mul_add_subset (not_lt.mp hl) t.isLt)]
    exact dyadicU_nonempty l _

private def extendPrefix (L₀ j M : ℕ)
    (p : (l : Fin M) → Fin (2 ^ (l.val - L₀)) → Bool) : SignSeq :=
  fun l m ↦
    if hM : l < M then
      if hl : l < L₀ then
        if m.val = j / 2 ^ (L₀ - l) then
          p ⟨l, hM⟩ ⟨0, by simp [Nat.sub_eq_zero_of_le hl.le]⟩
        else true
      else
        if hm : j * 2 ^ (l - L₀) ≤ m.val ∧ m.val < (j + 1) * 2 ^ (l - L₀) then
          p ⟨l, hM⟩ ⟨m.val - j * 2 ^ (l - L₀), by
            dsimp only; have hlt : m.val < (j + 1) * 2 ^ (l - L₀) := hm.2
            have hle : j * 2 ^ (l - L₀) ≤ m.val := hm.1
            rw [Nat.add_one_mul] at hlt; omega⟩
        else true
    else true

private lemma extendPrefix_activeIndex {L₀ j M : ℕ} (hj : j < 2 ^ L₀)
    (p : (l : Fin M) → Fin (2 ^ (l.val - L₀)) → Bool)
    {l : ℕ} (hlM : l < M) (t : Fin (2 ^ (l - L₀))) :
    extendPrefix L₀ j M p l (activeIndex L₀ j hj l t) = p ⟨l, hlM⟩ t := by
  by_cases hl : l < L₀
  · have hsub : Subsingleton (Fin (2 ^ (l - L₀))) := by
      rw [Nat.sub_eq_zero_of_le hl.le, pow_zero]; infer_instance
    simp only [extendPrefix, activeIndex, hlM, hl, ↓reduceDIte, ↓reduceIte]
    exact congrArg (p ⟨l, hlM⟩) (Subsingleton.elim _ t)
  · have ht := t.isLt
    have hmem : j * 2 ^ (l - L₀) ≤ j * 2 ^ (l - L₀) + t.val ∧
        j * 2 ^ (l - L₀) + t.val < (j + 1) * 2 ^ (l - L₀) := ⟨by omega, by nlinarith⟩
    simp only [extendPrefix, activeIndex, hlM, hl, ↓reduceDIte, hmem, and_self]
    congr 1; exact Fin.ext (Nat.add_sub_cancel_left _ _)

private lemma extendPrefix_true {L₀ j M : ℕ} (l : ℕ) (m : Fin (2 ^ l)) :
    extendPrefix L₀ j M (fun _ _ ↦ true) l m = true := by
  dsimp [extendPrefix]; split_ifs <;> rfl

private lemma extendPrefix_eq_of_eq_on_fin {L₀ j M : ℕ}
    {p₁ p₂ : (l : Fin M) → Fin (2 ^ (l.val - L₀)) → Bool} {l : ℕ} (hlM : l < M)
    (heq : p₁ ⟨l, hlM⟩ = p₂ ⟨l, hlM⟩) :
    extendPrefix L₀ j M p₁ l = extendPrefix L₀ j M p₂ l := by
  ext m; dsimp [extendPrefix]; split_ifs <;> simp [heq]

private lemma exists_min_diff_prefix {L₀ M : ℕ}
    {p₁ p₂ : (l : Fin M) → Fin (2 ^ (l.val - L₀)) → Bool} (hne : p₁ ≠ p₂) :
    ∃ l₀ : ℕ, ∃ hl₀ : l₀ < M,
      (∀ l < l₀, ∀ hl : l < M, p₁ ⟨l, hl⟩ = p₂ ⟨l, hl⟩) ∧
      ∃ s : Fin (2 ^ (l₀ - L₀)), p₁ ⟨l₀, hl₀⟩ s ≠ p₂ ⟨l₀, hl₀⟩ s := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < M, p₁ ⟨l, hl⟩ ≠ p₂ ⟨l, hl⟩ := by
    by_contra h; push Not at h; exact hne (funext fun ⟨l, hl⟩ ↦ h l hl)
  set l₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨hl₀, hp_ne⟩
  have hts : ∃ s, p₁ ⟨l₀, hl₀⟩ s ≠ p₂ ⟨l₀, hl₀⟩ s := by
    by_contra h; push Not at h; exact hp_ne (funext h)
  rcases hts with ⟨s, hs⟩
  refine ⟨l₀, hl₀, fun l hl hl' ↦ not_not.mp fun hneq ↦ Nat.find_min hex hl ⟨hl', hneq⟩, s, hs⟩

private lemma sum_two_pow_sub (L₀ M : ℕ) (hLM : L₀ ≤ M) :
    ∑ l ∈ Finset.range M, 2 ^ (l - L₀) = 2 ^ (M - L₀) + L₀ - 1 := by
  have hsplit : Finset.range M = Finset.range L₀ ∪ Finset.Ico L₀ M := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range L₀) (Finset.Ico L₀ M) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hleft : ∑ l ∈ Finset.range L₀, 2 ^ (l - L₀) = L₀ := by
    have : ∀ l ∈ Finset.range L₀, 2 ^ (l - L₀) = 1 := fun l hl ↦ by
      rw [Finset.mem_range] at hl; rw [Nat.sub_eq_zero_of_le hl.le, pow_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hright : ∑ l ∈ Finset.Ico L₀ M, 2 ^ (l - L₀) = 2 ^ (M - L₀) - 1 := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsimp : ∑ k ∈ Finset.range (M - L₀), 2 ^ (L₀ + k - L₀) =
        ∑ k ∈ Finset.range (M - L₀), 2 ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by congr 1; omega
    rw [hsimp]; clear hsimp
    induction (M - L₀) with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ']; omega
  have hpow1 : 1 ≤ 2 ^ (M - L₀) := Nat.one_le_pow _ _ (by norm_num)
  rw [hleft, hright]; omega

private lemma sum_two_pow_sub_succ (L L₀ : ℕ) :
    ∑ l ∈ Finset.range (L + 1), 2 ^ (l - L₀) = 2 ^ (L - L₀ + 1) + min L L₀ - 1 := by
  by_cases h : L < L₀
  · have hleft : ∑ l ∈ Finset.range (L + 1), 2 ^ (l - L₀) = L + 1 := by
      have : ∀ l ∈ Finset.range (L + 1), 2 ^ (l - L₀) = 1 := fun l hl ↦ by
        rw [Finset.mem_range] at hl; rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [hleft, Nat.sub_eq_zero_of_le h.le, min_eq_left h.le]; omega
  · have heq := sum_two_pow_sub L₀ (L + 1) (by omega)
    simpa [show L + 1 - L₀ = L - L₀ + 1 by omega, min_eq_right (not_lt.mp h)] using heq

private lemma dist_extendPrefix_ge {L₀ j L : ℕ} (hj : j < 2 ^ L₀)
    {p₁ p₂ : (l : Fin (L + 1)) → Fin (2 ^ (l.val - L₀)) → Bool} (hne : p₁ ≠ p₂)
    (b₁ b₂ : SignSeq)
    (hb₁ : ∀ l ≤ L, b₁ l = extendPrefix L₀ j (L + 1) p₁ l)
    (hb₂ : ∀ l ≤ L, b₂ l = extendPrefix L₀ j (L + 1) p₂ l) :
    (2 : ℝ) ^ (-max (L : ℤ) ((L₀ : ℤ) - 1)) ≤
      ‖restrictDyadic hj (radHaarLp b₁) - restrictDyadic hj (radHaarLp b₂)‖ := by
  rcases exists_min_diff_prefix hne with ⟨l₀, hl₀_lt, hl₀_min, s, hs⟩
  set m₀ := activeIndex L₀ j hj l₀ s
  rcases dyadicU_activeIndex_inter_nonempty L₀ j hj l₀ s with ⟨x₀, hx₀j, hx₀m⟩
  have hmin : ∀ l < l₀, ∀ x ∈ dyadicU L₀ j,
      waveletPartial (l + 1) b₁ x = waveletPartial (l + 1) b₂ x := by
    intro l hl x _
    rw [waveletPartial_eq_sum, waveletPartial_eq_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < L + 1 := by have := Finset.mem_range.mp hk; omega
    have hseq : b₁ k = b₂ k := by
      rw [hb₁ k (by omega), hb₂ k (by omega)]
      exact extendPrefix_eq_of_eq_on_fin hk_lt
        (hl₀_min k (by have := Finset.mem_range.mp hk; omega) hk_lt)
    simp only [waveletLevel_def, hseq]
  have hdiff : ∃ x ∈ dyadicU L₀ j,
      waveletPartial (l₀ + 1) b₁ x ≠ waveletPartial (l₀ + 1) b₂ x := by
    refine ⟨x₀, hx₀j, ?_⟩
    rw [waveletPartial_succ, waveletPartial_succ, waveletPartial_eq_of_lt_diff hmin hx₀j]
    intro heq
    have hlev := add_left_cancel heq
    rw [waveletLevel_eq_of_mem_dyadicU hx₀m, waveletLevel_eq_of_mem_dyadicU hx₀m] at hlev
    have hsign := mul_right_cancel₀ (haarChild_ne_zero_of_mem hx₀m) hlev
    have hbeq : b₁ l₀ m₀ = b₂ l₀ m₀ := by
      cases h1 : b₁ l₀ m₀ <;> cases h2 : b₂ l₀ m₀
      · rfl
      · rw [h1, h2] at hsign; norm_num at hsign
      · rw [h1, h2] at hsign; norm_num at hsign
      · rfl
    rw [hb₁ l₀ (by omega), hb₂ l₀ (by omega), extendPrefix_activeIndex hj p₁ hl₀_lt s,
      extendPrefix_activeIndex hj p₂ hl₀_lt s] at hbeq
    exact hs hbeq
  refine (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans
    (wavelet_distance_lower_of_level hj b₁ b₂ hmin hdiff)

private lemma dist_allTrue_vs_negTail_ae_eq {L k : ℕ} (hk : k < 2 ^ (L + 1)) :
    restrictDyadic hk (radHaarLp (fun _ _ ↦ true)) -
        restrictDyadic hk (radHaarLp (fun l _ ↦ decide (l ≤ L))) =
      (2 : ℝ) • (restrictDyadic hk (radHaarLp (fun _ _ ↦ true)) -
        restrictDyadic hk (radHaarPartialLp (L + 1) (fun _ _ ↦ true))) := by
  let b : SignSeq := fun _ _ ↦ true
  let c : SignSeq := fun l _ ↦ decide (l ≤ L)
  ext1
  have hae1 := restrictDyadic_sub_ae_eq hk (radHaarLp_ae_eq b) (radHaarLp_ae_eq c)
  have hae2 :=
    restrictDyadic_sub_ae_eq hk (radHaarLp_ae_eq b) (radHaarPartialLp_ae_eq (L + 1) b)
  have hsmul : (((2 : ℝ) • (restrictDyadic hk (radHaarLp b) -
      restrictDyadic hk (radHaarPartialLp (L + 1) b)) :
      Lp ℝ ⊤ (dyadicMeasure (L + 1) k)) : ℝ → ℝ) =ᵐ[dyadicMeasure (L + 1) k]
      fun x ↦ (2 : ℝ) * (restrictDyadic hk (radHaarLp b) -
        restrictDyadic hk (radHaarPartialLp (L + 1) b)) x := Lp.coeFn_smul _ _
  filter_upwards [hae1, hae2, hsmul] with x hx1 hx2 hxs
  rw [hx1, hxs, hx2]
  have hpart : waveletPartial (L + 1) b x = waveletPartial (L + 1) c x := by
    rw [waveletPartial_eq_sum, waveletPartial_eq_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlL : l ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    simp only [waveletLevel_def, b, c, decide_eq_true hlL]
  have htail : waveletSeries c x - waveletPartial (L + 1) c x =
      -(waveletSeries b x - waveletPartial (L + 1) b x) := by
    rw [waveletSeries_sub_waveletPartial, waveletSeries_sub_waveletPartial, ← tsum_neg]
    refine tsum_congr fun r ↦ ?_
    rw [waveletLevel_def, waveletLevel_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hc_eq : c (L + 1 + r) m = false := decide_eq_false (by omega)
    have hb_eq : b (L + 1 + r) m = true := rfl
    rw [hc_eq, hb_eq, signVal_false, signVal_true]; ring
  have hdiff0 : waveletPartial (L + 1) b x - waveletPartial (L + 1) c x = 0 :=
    sub_eq_zero.mpr hpart
  have hid : waveletSeries b x - waveletSeries c x =
      (waveletSeries b x - waveletPartial (L + 1) b x) -
        (waveletSeries c x - waveletPartial (L + 1) c x) +
        (waveletPartial (L + 1) b x - waveletPartial (L + 1) c x) := by ring
  rw [hid, hdiff0, add_zero, htail]
  ring

private lemma dist_allTrue_vs_negTail_ge {L₀ j L : ℕ} (hj : j < 2 ^ L₀) :
    (2 : ℝ) ^ (-max (L : ℤ) ((L₀ : ℤ) - 1)) ≤
      ‖restrictDyadic hj (radHaarLp (fun _ _ ↦ true)) -
        restrictDyadic hj (radHaarLp (fun l _ ↦ decide (l ≤ L)))‖ := by
  let b : SignSeq := fun _ _ ↦ true
  let c : SignSeq := fun l _ ↦ decide (l ≤ L)
  by_cases hlt : L + 1 < L₀
  · have hm : j / 2 ^ (L₀ - (L + 1)) < 2 ^ (L + 1) := by
      have hpow : 2 ^ L₀ = 2 ^ (L₀ - (L + 1)) * 2 ^ (L + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hlt.le]
      exact Nat.div_lt_of_lt_mul (hpow ▸ hj)
    let m₀ : Fin (2 ^ (L + 1)) := ⟨j / 2 ^ (L₀ - (L + 1)), hm⟩
    rcases dyadicU_nonempty L₀ j with ⟨x₀, hx₀⟩
    have hmin : ∀ l < L + 1, ∀ x ∈ dyadicU L₀ j,
        waveletPartial (l + 1) b x = waveletPartial (l + 1) c x := by
      intro l hl x _
      rw [waveletPartial_eq_sum, waveletPartial_eq_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkL : k ≤ L := by have := Finset.mem_range.mp hk; omega
      simp only [waveletLevel_def, b, c, decide_eq_true hkL]
    have hdiff : ∃ x ∈ dyadicU L₀ j,
        waveletPartial (L + 1 + 1) b x ≠ waveletPartial (L + 1 + 1) c x := by
      refine ⟨x₀, hx₀, ?_⟩
      rw [waveletPartial_succ (L + 1) b, waveletPartial_succ (L + 1) c,
        waveletPartial_eq_of_lt_diff hmin hx₀]
      intro heq
      have hlev := add_left_cancel heq
      have hx₀m := dyadicU_subset_div hlt.le hx₀
      rw [waveletLevel_eq_of_mem_dyadicU (i := m₀) hx₀m,
        waveletLevel_eq_of_mem_dyadicU (i := m₀) hx₀m] at hlev
      have hsign := mul_right_cancel₀ (haarChild_ne_zero_of_mem hx₀m) hlev
      simp [b, c] at hsign; norm_num at hsign
    have hdist := wavelet_distance_lower_of_level hj b c hmin hdiff
    rwa [show max ((L + 1 : ℕ) : ℤ) ((L₀ : ℤ) - 1) = max (L : ℤ) ((L₀ : ℤ) - 1) by omega] at hdist
  · have hle : L₀ ≤ L + 1 := not_lt.mp hlt
    set k : ℕ := j * 2 ^ (L + 1 - L₀)
    have hk : k < 2 ^ (L + 1) := by
      simpa using mul_two_pow_add_lt (t := 0) hle hj (Nat.pos_of_ne_zero (by positivity))
    have hsub : dyadicU (L + 1) k ⊆ dyadicU L₀ j := by
      simpa using dyadicU_mul_add_subset (t := 0) hle (by positivity)
    have hsub_norm :
        ‖restrictDyadic hk (radHaarLp (fun _ _ ↦ true)) -
            restrictDyadic hk (radHaarLp (fun l _ ↦ decide (l ≤ L)))‖ ≤
          ‖restrictDyadic hj (radHaarLp b) - restrictDyadic hj (radHaarLp c)‖ := by
      rw [← restrictDyadic_sub, ← restrictDyadic_sub]
      exact norm_restrictDyadic_le_of_subset hj hk hsub _
    rw [dist_allTrue_vs_negTail_ae_eq hk, norm_smul, Real.norm_ofNat,
      norm_restrictDyadic_radHaar_sub_partial hk] at hsub_norm
    have hpow : 2 * (2 : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-max (L : ℤ) ((L₀ : ℤ) - 1)) := by
      rw [show max (L : ℤ) ((L₀ : ℤ) - 1) = (L : ℤ) by omega, two_zpow_neg_succ_eq]; ring
    linarith

/-- General Discretization Bound (`thm:discretization_map_bound`). -/
theorem discretization_map_bound {L L₀ j : ℕ} (hj : j < 2 ^ L₀)
    {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j))} (hCfin : C.Finite)
    (hCcard : C.ncard ≤ 2 ^ (2 ^ (L - L₀ + 1) + min L L₀ - 1)) :
    (2 : ℝ) ^ (-(max (L : ℤ) ((L₀ : ℤ) - 1) + 1)) ≤
      ⨆ g : radHaarClass,
        ‖restrictDyadic hj g.1 - projDiscretization C (restrictDyadic hj g.1)‖ := by
  classical
  let Prefix := (l : Fin (L + 1)) → Fin (2 ^ (l.val - L₀)) → Bool
  let seq : Option Prefix → SignSeq := fun t ↦ match t with
    | some p => extendPrefix L₀ j (L + 1) p
    | none => fun l _ ↦ decide (l ≤ L)
  have hnone_some : ∀ p : Prefix,
      (2 : ℝ) ^ (-max (L : ℤ) ((L₀ : ℤ) - 1)) ≤
        ‖restrictDyadic hj (radHaarLp (seq none)) -
          restrictDyadic hj (radHaarLp (seq (some p)))‖ := by
    intro p
    rw [norm_sub_rev]
    by_cases hp : p = fun _ _ ↦ true
    · subst hp
      have htrue : extendPrefix L₀ j (L + 1) (fun _ _ ↦ true) = fun _ _ ↦ true := by
        ext l m; exact extendPrefix_true l m
      simpa [seq, htrue] using dist_allTrue_vs_negTail_ge (L := L) hj
    · refine dist_extendPrefix_ge hj hp _ _ (fun _ _ ↦ rfl) fun l hl ↦ ?_
      ext m; simp only [seq, decide_eq_true hl, extendPrefix_true l m]
  have hsep : ∀ t₁ t₂ : Option Prefix, t₁ ≠ t₂ →
      (2 : ℝ) ^ (-max (L : ℤ) ((L₀ : ℤ) - 1)) ≤
        ‖restrictDyadic hj (radHaarLp (seq t₁)) - restrictDyadic hj (radHaarLp (seq t₂))‖ := by
    intro t₁ t₂ hne
    rcases t₁ with _ | p₁ <;> rcases t₂ with _ | p₂
    · exact absurd rfl hne
    · exact hnone_some p₂
    · rw [norm_sub_rev]; exact hnone_some p₁
    · exact dist_extendPrefix_ge hj (fun h ↦ hne (congrArg some h)) _ _
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  by_contra hlt; push Not at hlt
  set ε := ⨆ g : radHaarClass,
    ‖restrictDyadic hj g.1 - projDiscretization C (restrictDyadic hj g.1)‖
  have hbdd := bddAbove_projError_radHaarClass hj hCfin
  have hbound : ∀ t : Option Prefix,
      ‖restrictDyadic hj (radHaarLp (seq t)) -
        projDiscretization C (restrictDyadic hj (radHaarLp (seq t)))‖ ≤ ε := fun t ↦
    le_ciSup hbdd ⟨radHaarLp (seq t), mem_radHaarClass (seq t)⟩
  have hinj : Function.Injective
      (fun t : Option Prefix ↦ projDiscretization C (restrictDyadic hj (radHaarLp (seq t)))) := by
    intro t₁ t₂ heq; by_contra hne; dsimp only at heq
    have htri : ‖restrictDyadic hj (radHaarLp (seq t₁)) -
        restrictDyadic hj (radHaarLp (seq t₂))‖ ≤ 2 * ε := by
      have hid : restrictDyadic hj (radHaarLp (seq t₁)) -
          restrictDyadic hj (radHaarLp (seq t₂)) =
          (restrictDyadic hj (radHaarLp (seq t₁)) -
            projDiscretization C (restrictDyadic hj (radHaarLp (seq t₁)))) -
          (restrictDyadic hj (radHaarLp (seq t₂)) -
            projDiscretization C (restrictDyadic hj (radHaarLp (seq t₂)))) := by
        rw [heq]; abel
      rw [hid]; exact (norm_sub_le _ _).trans (by linarith [hbound t₁, hbound t₂])
    have h2pow : (2 : ℝ) ^ (-max (L : ℤ) ((L₀ : ℤ) - 1)) =
        2 * (2 : ℝ) ^ (-(max (L : ℤ) ((L₀ : ℤ) - 1) + 1)) := by
      rw [show -max (L : ℤ) ((L₀ : ℤ) - 1) =
        1 + -(max (L : ℤ) ((L₀ : ℤ) - 1) + 1) by ring, zpow_add₀ (by norm_num), zpow_one]
    linarith [hsep t₁ t₂ hne, htri, hlt, h2pow]
  have hcard_opt : Fintype.card (Option Prefix) = 2 ^ (2 ^ (L - L₀ + 1) + min L L₀ - 1) + 1 := by
    rw [Fintype.card_option]; congr 1
    calc Fintype.card Prefix
        = ∏ l : Fin (L + 1), Fintype.card (Fin (2 ^ (l.val - L₀)) → Bool) := Fintype.card_pi
      _ = ∏ l : Fin (L + 1), 2 ^ (2 ^ (l.val - L₀)) := Finset.prod_congr rfl fun l _ ↦ by simp
      _ = 2 ^ (∑ l : Fin (L + 1), 2 ^ (l.val - L₀)) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ (∑ l ∈ Finset.range (L + 1), 2 ^ (l - L₀)) := by
          congr 1; exact Fin.sum_univ_eq_sum_range (fun l ↦ 2 ^ (l - L₀)) (L + 1)
      _ = 2 ^ (2 ^ (L - L₀ + 1) + min L L₀ - 1) := by rw [sum_two_pow_sub_succ L L₀]
  by_cases hCne : C.Nonempty
  · have hle_card : Fintype.card (Option Prefix) ≤ C.ncard := by
      rw [← hCfin.coe_toFinset, Set.ncard_coe_finset, ← Fintype.card_coe hCfin.toFinset]
      exact Fintype.card_le_of_injective
        (fun t ↦ ⟨projDiscretization C (restrictDyadic hj (radHaarLp (seq t))),
          hCfin.mem_toFinset.mpr (projDiscretization_mem hCfin hCne _)⟩)
        (fun _ _ h ↦ hinj (congrArg Subtype.val h))
    omega
  · have hnone_some : (none : Option Prefix) = some (fun _ _ ↦ true) := hinj (by
      simp [Set.not_nonempty_iff_eq_empty.mp hCne, projDiscretization_empty])
    cases hnone_some

/-! ### 6. Truncation Optimality (`thm:optimal_codec`) -/

private lemma waveletPartial_const_on_dyadicU {N k : ℕ} (hk : k < 2 ^ N) (b : SignSeq)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ dyadicU N k) (hx : x ∈ dyadicU N k) :
    waveletPartial N b x = waveletPartial N b x₀ := by
  rw [waveletPartial_eq_sum, waveletPartial_eq_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlN := Finset.mem_range.mp hl
  set m : ℕ := k / 2 ^ (N - (l + 1))
  have hm_lt : m < 2 ^ (l + 1) := by
    have hpow : 2 ^ N = 2 ^ (N - (l + 1)) * 2 ^ (l + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hlN]
    exact Nat.div_lt_of_lt_mul (hpow ▸ hk)
  have hsub := dyadicU_subset_div (i₂ := k) hlN
  rw [pow_succ'] at hm_lt
  set i : Fin (2 ^ l) := ⟨m / 2, by omega⟩
  have hival : i.val = m / 2 := rfl
  have hdiv2 := Nat.div_add_mod m 2
  have hsub_i : dyadicU (l + 1) m ⊆ dyadicU l i.val := by
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · rw [show m = 2 * i.val by omega]; exact dyadicU_left_subset l i.val
    · rw [show m = 2 * i.val + 1 by omega]; exact dyadicU_right_subset l i.val
  rw [waveletLevel_eq_of_mem_dyadicU (hsub_i (hsub hx)),
    waveletLevel_eq_of_mem_dyadicU (hsub_i (hsub hx₀))]
  rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
  · have hm_eq : m = 2 * i.val := by omega
    rw [haarChild_on_left (hm_eq ▸ hsub hx), haarChild_on_left (hm_eq ▸ hsub hx₀)]
  · have hm_eq : m = 2 * i.val + 1 := by omega
    rw [haarChild_on_right (hm_eq ▸ hsub hx), haarChild_on_right (hm_eq ▸ hsub hx₀)]

private lemma waveletPartial_eq_on_dyadicU_extendPrefix {L₀ N j : ℕ} (hj : j < 2 ^ L₀)
    (b : SignSeq) {x : ℝ} (hx : x ∈ dyadicU L₀ j) :
    waveletPartial N (extendPrefix L₀ j N
      (fun l t ↦ b l.val (activeIndex L₀ j hj l.val t))) x = waveletPartial N b x := by
  rw [waveletPartial_eq_sum, waveletPartial_eq_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlN := Finset.mem_range.mp hl
  rw [waveletLevel_def, waveletLevel_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hxm : x ∈ dyadicU l m.val
  · have hmem : ∃ t : Fin (2 ^ (l - L₀)), activeIndex L₀ j hj l t = m := by
      by_cases hl' : l < L₀
      · have heq : m.val = j / 2 ^ (L₀ - l) := by
          by_contra hne
          exact Set.disjoint_left.mp (dyadicU_disjoint hne)
            (dyadicU_subset_of_inter_nonempty hl'.le ⟨x, hx, hxm⟩ hx)
            (dyadicU_subset_div hl'.le hx)
        refine ⟨⟨0, by rw [Nat.sub_eq_zero_of_le hl'.le, pow_zero]; omega⟩, ?_⟩
        ext; simp [activeIndex, hl', heq]
      · have hle := not_lt.mp hl'
        have hdiv_eq : m.val / 2 ^ (l - L₀) = j := by
          by_contra hne
          exact Set.disjoint_left.mp (dyadicU_disjoint hne)
            (dyadicU_subset_div (i₂ := m.val) hle hxm) hx
        have hmod := Nat.div_add_mod m.val (2 ^ (l - L₀))
        refine ⟨⟨m.val % 2 ^ (l - L₀), Nat.mod_lt _ (by positivity)⟩, ?_⟩
        ext; simp only [activeIndex, hl', ↓reduceDIte]
        rw [← hdiv_eq]; linarith
    rcases hmem with ⟨t, rfl⟩
    rw [extendPrefix_activeIndex hj _ hlN t]
  · rw [haarChild_eq_zero_of_notMem hxm, mul_zero, mul_zero]

private lemma restrictDyadic_radHaarPartialLp_inj {L₀ N j : ℕ} (hj : j < 2 ^ L₀) :
    Function.Injective (fun p : (l : Fin N) → Fin (2 ^ (l.val - L₀)) → Bool ↦
      restrictDyadic hj (radHaarPartialLp N (extendPrefix L₀ j N p))) := by
  intro p₁ p₂ heq; dsimp only at heq
  by_contra hne
  rcases exists_min_diff_prefix hne with ⟨l₀, hl₀_lt, hl₀_min, s, hs⟩
  set m₀ := activeIndex L₀ j hj l₀ s
  set b₁ := extendPrefix L₀ j N p₁
  set b₂ := extendPrefix L₀ j N p₂
  have hb_eq : ∀ l < l₀, b₁ l = b₂ l := fun l hl ↦
    extendPrefix_eq_of_eq_on_fin (by omega) (hl₀_min l hl (by omega))
  have hset_pos : 0 < dyadicMeasure L₀ j (dyadicU L₀ j ∩ dyadicU l₀ m₀.val) := by
    by_cases hl : l₀ < L₀
    · rw [Set.inter_eq_left.mpr (dyadicU_subset_of_inter_nonempty hl.le
        (dyadicU_activeIndex_inter_nonempty L₀ j hj l₀ s))]
      exact dyadicMeasure_pos_of_subset Subset.rfl
    · have hne_inter := dyadicU_activeIndex_inter_nonempty L₀ j hj l₀ s
      have hsub := dyadicU_subset_of_inter_nonempty (not_lt.mp hl)
        (hne_inter.imp fun _ h ↦ h.symm)
      rw [Set.inter_eq_right.mpr hsub]
      exact dyadicMeasure_pos_of_subset hsub
  have hae_eq : waveletPartial N b₁ =ᵐ[dyadicMeasure L₀ j] waveletPartial N b₂ := by
    filter_upwards [restrictDyadic_ae_eq hj (radHaarPartialLp N b₁),
      restrictDyadic_ae_eq hj (radHaarPartialLp N b₂),
      ae_mono (dyadicMeasure_le_unitMeasure hj) (radHaarPartialLp_ae_eq N b₁),
      ae_mono (dyadicMeasure_le_unitMeasure hj) (radHaarPartialLp_ae_eq N b₂)] with x h1 h2 h3 h4
    rw [← h3, ← h1, heq, h2, h4]
  have hsub_ne : dyadicU L₀ j ∩ dyadicU l₀ m₀.val ⊆
      {x | waveletPartial N b₁ x ≠ waveletPartial N b₂ x} := by
    rintro x ⟨_, hxm⟩; change waveletPartial N b₁ x ≠ waveletPartial N b₂ x
    have hprev : waveletPartial l₀ b₁ x = waveletPartial l₀ b₂ x := by
      rw [waveletPartial_eq_sum, waveletPartial_eq_sum]
      exact Finset.sum_congr rfl fun l hl ↦ by
        simp only [waveletLevel_def, hb_eq l (Finset.mem_range.mp hl)]
    have hsplit : waveletPartial N b₁ x - waveletPartial N b₂ x =
        (waveletLevel l₀ b₁ x - waveletLevel l₀ b₂ x) +
          ∑ l ∈ Finset.Ico (l₀ + 1) N, (waveletLevel l b₁ x - waveletLevel l b₂ x) := by
      rw [waveletPartial_eq_sum, waveletPartial_eq_sum, ← Finset.sum_sub_distrib]
      have h1 := Finset.sum_range_add_sum_Ico (fun l ↦ waveletLevel l b₁ x - waveletLevel l b₂ x)
        (Nat.le_of_lt hl₀_lt)
      have h2 : ∑ l ∈ Finset.range l₀, (waveletLevel l b₁ x - waveletLevel l b₂ x) = 0 := by
        rw [Finset.sum_sub_distrib, ← waveletPartial_eq_sum, ← waveletPartial_eq_sum, hprev,
          sub_self]
      rw [← h1, h2, zero_add, Finset.sum_eq_sum_Ico_succ_bot hl₀_lt]
    have hlev₀ : |waveletLevel l₀ b₁ x - waveletLevel l₀ b₂ x| = (2 : ℝ) ^ (-(l₀ : ℤ)) := by
      rw [waveletLevel_eq_of_mem_dyadicU hxm, waveletLevel_eq_of_mem_dyadicU hxm,
        ← sub_mul, abs_mul]
      have habs_haar : |haarChild l₀ m₀.val x| = (2 : ℝ) ^ (-((l₀ : ℤ) + 1)) := by
        have hx_lr : x ∈ dyadicU (l₀ + 1) (2 * m₀.val) ∪ dyadicU (l₀ + 1) (2 * m₀.val + 1) := by
          rwa [← dyadicU_eq_left_union_right]
        rcases hx_lr with hx_l | hx_r
        · rw [haarChild_on_left hx_l, abs_of_pos (by positivity)]
        · rw [haarChild_on_right hx_r, abs_neg, abs_of_pos (by positivity)]
      have hne_sign : b₁ l₀ m₀ ≠ b₂ l₀ m₀ := by
        dsimp only [b₁, b₂, m₀]
        rw [extendPrefix_activeIndex hj p₁ hl₀_lt s, extendPrefix_activeIndex hj p₂ hl₀_lt s]
        exact hs
      have habs_sign : |signVal (b₁ l₀ m₀) - signVal (b₂ l₀ m₀)| = 2 := by
        cases h1 : b₁ l₀ m₀ <;> cases h2 : b₂ l₀ m₀
        · exact absurd (h1.trans h2.symm) hne_sign
        · norm_num [h1, h2]
        · norm_num [h1, h2]
        · exact absurd (h1.trans h2.symm) hne_sign
      rw [habs_sign, habs_haar, ← two_zpow_neg_eq_two_mul]
    have htail_bd :
        |∑ l ∈ Finset.Ico (l₀ + 1) N, (waveletLevel l b₁ x - waveletLevel l b₂ x)| ≤
          (2 : ℝ) ^ (-(l₀ : ℤ)) - (2 : ℝ) ^ (-((N - 1 : ℕ) : ℤ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∑ l ∈ Finset.Ico (l₀ + 1) N, |waveletLevel l b₁ x - waveletLevel l b₂ x| ≤
          ∑ l ∈ Finset.Ico (l₀ + 1) N, (2 : ℝ) ^ (-(l : ℤ)) := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have h1 := abs_waveletLevel_le l b₁ x
        have h2 := abs_waveletLevel_le l b₂ x
        calc |waveletLevel l b₁ x - waveletLevel l b₂ x|
            ≤ |waveletLevel l b₁ x| + |waveletLevel l b₂ x| := abs_sub _ _
          _ ≤ (2 : ℝ) ^ (-((l : ℤ) + 1)) + (2 : ℝ) ^ (-((l : ℤ) + 1)) := add_le_add h1 h2
          _ = (2 : ℝ) ^ (-(l : ℤ)) := by linarith [two_zpow_neg_eq_two_mul l]
      refine hterm.trans_eq ?_
      have hshift : ∑ l ∈ Finset.Ico (l₀ + 1) N, (2 : ℝ) ^ (-(l : ℤ)) =
          ∑ m ∈ Finset.range (N - 1 - l₀), (2 : ℝ) ^ (-(((l₀ + m : ℕ) : ℤ) + 1)) := by
        rw [Finset.sum_Ico_eq_sum_range, show N - (l₀ + 1) = N - 1 - l₀ by omega]
        exact Finset.sum_congr rfl fun m _ ↦ by congr 1; omega
      rw [hshift, sum_two_zpow_range l₀ (N - 1 - l₀), show l₀ + (N - 1 - l₀) = N - 1 by omega]
    have hrev := abs_sub_abs_le_abs_sub (waveletLevel l₀ b₁ x - waveletLevel l₀ b₂ x)
      (-(∑ l ∈ Finset.Ico (l₀ + 1) N, (waveletLevel l b₁ x - waveletLevel l b₂ x)))
    rw [sub_neg_eq_add, abs_neg, ← hsplit, hlev₀] at hrev
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((N - 1 : ℕ) : ℤ)) := by positivity
    intro h0; rw [h0, sub_self, abs_zero] at hrev; linarith
  exact hset_pos.ne' (measure_mono_null hsub_ne (by rw [← ae_iff]; exact hae_eq))

/-- Finiteness of `restrictDyadic hj '' radHaarPartialClass N`. -/
lemma restrictDyadic_radHaarPartialClass_finite {L₀ N j : ℕ} (hj : j < 2 ^ L₀) :
    (restrictDyadic hj '' radHaarPartialClass N).Finite :=
  (radHaarPartialClass_finite N).image _

/-- Exact cardinality of `restrictDyadic hj '' radHaarPartialClass N` for `L₀ ≤ N`. -/
theorem restrictDyadic_radHaarPartialClass_ncard {L₀ N j : ℕ} (hLN : L₀ ≤ N)
    (hj : j < 2 ^ L₀) :
    (restrictDyadic hj '' radHaarPartialClass N).ncard = 2 ^ (2 ^ (N - L₀) + L₀ - 1) := by
  let Prefix := (l : Fin N) → Fin (2 ^ (l.val - L₀)) → Bool
  let φ : Prefix → Lp ℝ ⊤ (dyadicMeasure L₀ j) := fun p ↦
    restrictDyadic hj (radHaarPartialLp N (extendPrefix L₀ j N p))
  have himg : Set.range φ = restrictDyadic hj '' radHaarPartialClass N := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, mem_radHaarPartialClass N _, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      rcases (mem_radHaarPartialClass_iff.mp hg) with ⟨b, rfl⟩
      refine ⟨fun l t ↦ b l.val (activeIndex L₀ j hj l.val t), ?_⟩
      apply Lp.ext
      have hmem : ∀ᵐ x ∂dyadicMeasure L₀ j, x ∈ dyadicU L₀ j := by
        rw [dyadicMeasure_def]; exact ae_restrict_mem (measurableSet_dyadicU L₀ j)
      filter_upwards [restrictDyadic_ae_eq hj _, restrictDyadic_ae_eq hj _,
        ae_mono (dyadicMeasure_le_unitMeasure hj) (radHaarPartialLp_ae_eq N _),
        ae_mono (dyadicMeasure_le_unitMeasure hj) (radHaarPartialLp_ae_eq N b), hmem] with
        x hx1 hx2 hx3 hx4 hxU
      rw [hx1, hx2, hx3, hx4]
      exact waveletPartial_eq_on_dyadicU_extendPrefix hj b hxU
  rw [← himg, Set.ncard_range_of_injective (restrictDyadic_radHaarPartialLp_inj hj)]
  calc Nat.card Prefix = Fintype.card Prefix := Nat.card_eq_fintype_card
    _ = ∏ l : Fin N, Fintype.card (Fin (2 ^ (l.val - L₀)) → Bool) := Fintype.card_pi
    _ = ∏ l : Fin N, 2 ^ (2 ^ (l.val - L₀)) := Finset.prod_congr rfl fun l _ ↦ by simp
    _ = 2 ^ (∑ l : Fin N, 2 ^ (l.val - L₀)) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = 2 ^ (∑ l ∈ Finset.range N, 2 ^ (l - L₀)) := by
        congr 1; exact Fin.sum_univ_eq_sum_range (fun l ↦ 2 ^ (l - L₀)) N
    _ = 2 ^ (2 ^ (N - L₀) + L₀ - 1) := by rw [sum_two_pow_sub L₀ N hLN]

/-- Truncation optimality (`thm:optimal_codec`) in `N`-level form (`L₀ ≤ N`). -/
theorem optimal_codec {L₀ N j : ℕ} (hLN : L₀ ≤ N) (hj : j < 2 ^ L₀) :
    let C := restrictDyadic hj '' radHaarPartialClass N
    let B := 2 ^ (N - L₀) + L₀ - 1
    C.Finite ∧ C.ncard = 2 ^ B ∧ IsDiscretizationMap B (projDiscretization C) ∧
      ⨆ g : radHaarClass,
        ‖restrictDyadic hj g.1 - projDiscretization C (restrictDyadic hj g.1)‖ =
          (2 : ℝ) ^ (-(N : ℤ)) := by
  intro C B
  have hfin := restrictDyadic_radHaarPartialClass_finite hj (N := N)
  have hcard : C.ncard = 2 ^ B := restrictDyadic_radHaarPartialClass_ncard hLN hj
  have hne : C.Nonempty :=
    ⟨restrictDyadic hj (radHaarPartialLp N (fun _ _ ↦ true)),
      ⟨_, mem_radHaarPartialClass N _, rfl⟩⟩
  have his := isDiscretizationMap_projDiscretization hfin hne hcard
  have : Nonempty radHaarClass := ⟨⟨radHaarLp (fun _ _ ↦ true), mem_radHaarClass _⟩⟩
  have hsup : ⨆ g : radHaarClass,
      ‖restrictDyadic hj g.1 - projDiscretization C (restrictDyadic hj g.1)‖ =
        (2 : ℝ) ^ (-(N : ℤ)) := by
    refine le_antisymm (ciSup_le fun g ↦ ?_) ?_
    · rcases (mem_radHaarClass_iff.mp g.2) with ⟨b, hb⟩
      have hy : restrictDyadic hj (radHaarPartialLp N b) ∈ C :=
        ⟨_, mem_radHaarPartialClass N b, rfl⟩
      rw [← hb]
      refine (norm_sub_projDiscretization_le hfin hne _ hy).trans ?_
      refine norm_lp_top_le_of_ae_bound _ (by positivity) ?_
      filter_upwards [restrictDyadic_sub_ae_eq hj (radHaarLp_ae_eq b)
        (radHaarPartialLp_ae_eq N b)] with x hx
      rw [hx, Real.norm_eq_abs]; exact abs_waveletSeries_sub_waveletPartial_le N b x
    · refine le_trans ?_ (le_ciSup (bddAbove_projError_radHaarClass hj hfin)
        ⟨radHaarLp (fun _ _ ↦ true), mem_radHaarClass _⟩)
      set b : SignSeq := fun _ _ ↦ true
      rcases projDiscretization_mem hfin hne (restrictDyadic hj (radHaarLp b)) with
        ⟨y₀, hy₀, hy_eq⟩
      rcases (mem_radHaarPartialClass_iff.mp hy₀) with ⟨c, rfl⟩
      rw [← hy_eq]
      set k : ℕ := j * 2 ^ (N - L₀)
      have hk : k < 2 ^ N := by
        simpa using mul_two_pow_add_lt hLN hj (Nat.pos_of_ne_zero (by positivity))
      have hsub : dyadicU N k ⊆ dyadicU L₀ j := dyadicU_mul_add_subset hLN (by positivity)
      have hsub_norm :
          ‖restrictDyadic hk (radHaarLp b) - restrictDyadic hk (radHaarPartialLp N c)‖ ≤
            ‖restrictDyadic hj (radHaarLp b) - restrictDyadic hj (radHaarPartialLp N c)‖ := by
        rw [← restrictDyadic_sub, ← restrictDyadic_sub]
        exact norm_restrictDyadic_le_of_subset hj hk hsub _
      refine le_trans ?_ hsub_norm
      rcases dyadicU_nonempty N k with ⟨x₀, hx₀⟩
      set A_val := waveletPartial N b x₀
      set B_val := waveletPartial N c x₀
      have hae := restrictDyadic_sub_ae_eq hk (radHaarLp_ae_eq b) (radHaarPartialLp_ae_eq N c)
      refine le_norm_lp_top_of_pos_ae _ hae fun r hr ↦ ?_
      by_cases hAB : B_val ≤ A_val
      · refine pos_dyadicMeasure_mono_inter (pos_measure_dyadic_sub_ge N k hk b hr) ?_
        rintro x ⟨hxr, hxk⟩
        have hcb := waveletPartial_const_on_dyadicU hk c hx₀ hxk
        have hbb := waveletPartial_const_on_dyadicU hk b hx₀ hxk
        change r ≤ waveletSeries b x - waveletPartial N b x at hxr
        exact (by linarith : r ≤ waveletSeries b x - waveletPartial N c x).trans (le_abs_self _)
      · have hBA : A_val ≤ B_val := (not_le.mp hAB).le
        refine pos_dyadicMeasure_mono_inter (pos_measure_dyadic_sub_ge N k hk (negSign b) hr) ?_
        rintro x ⟨hxr, hxk⟩
        have hcb := waveletPartial_const_on_dyadicU hk c hx₀ hxk
        have hbb := waveletPartial_const_on_dyadicU hk b hx₀ hxk
        change r ≤ waveletSeries (negSign b) x - waveletPartial N (negSign b) x at hxr
        rw [waveletSeries_negSign, waveletPartial_negSign] at hxr
        exact (by linarith : r ≤ -(waveletSeries b x - waveletPartial N c x)).trans (neg_le_abs _)
  exact ⟨hfin, hcard, his, hsup⟩

/-- Integer-level Truncation Optimality (`thm:optimal_codec`, `L ≥ L₀ - 1`). -/
theorem optimal_codec_int {L₀ j : ℕ} {L : ℤ} (hL : (L₀ : ℤ) - 1 ≤ L) (hj : j < 2 ^ L₀) :
    let N := (L + 1).toNat
    let C := restrictDyadic hj '' radHaarPartialClass N
    let B := (2 ^ ((max (L - L₀) 0 + 1).toNat) + min L (L₀ : ℤ) - 1).toNat
    C.Finite ∧ C.ncard = 2 ^ B ∧ IsDiscretizationMap B (projDiscretization C) ∧
      ⨆ g : radHaarClass,
        ‖restrictDyadic hj g.1 - projDiscretization C (restrictDyadic hj g.1)‖ =
          (2 : ℝ) ^ (-max L ((L₀ : ℤ) - 1) - 1) := by
  intro N C B
  have hLN : L₀ ≤ N := by omega
  have hB : B = 2 ^ (N - L₀) + L₀ - 1 := by
    change (2 ^ ((max (L - L₀) 0 + 1).toNat) + min L (L₀ : ℤ) - 1).toNat = 2 ^ (N - L₀) + L₀ - 1
    by_cases h : (L₀ : ℤ) ≤ L
    · have h1 : (max (L - L₀) 0 + 1).toNat = N - L₀ := by omega
      have h2 : min L (L₀ : ℤ) = (L₀ : ℤ) := min_eq_right h
      set p : ℕ := 2 ^ (N - L₀)
      have hp : 1 ≤ p := Nat.one_le_pow _ _ (by norm_num)
      rw [h1, h2]; change ((p : ℤ) + (L₀ : ℤ) - 1).toNat = p + L₀ - 1; omega
    · have hN_eq : N = L₀ := by omega
      have h1 : (max (L - L₀) 0 + 1).toNat = 1 := by omega
      have h2 : min L (L₀ : ℤ) = (L₀ : ℤ) - 1 := by omega
      rw [h1, h2, hN_eq, Nat.sub_self, pow_zero]; omega
  have hexp : -max L ((L₀ : ℤ) - 1) - 1 = -(N : ℤ) := by omega
  rw [hB, hexp]
  exact optimal_codec hLN hj

/-! ### 7. General Rate Bounds (`main.tex`, lines 745–852) -/

private noncomputable def constDyadicLp (L₀ j : ℕ) (c : ℝ) : Lp ℝ ⊤ (dyadicMeasure L₀ j) :=
  (memLp_const c).toLp (fun _ ↦ c)

private lemma constDyadicLp_injective (L₀ j : ℕ) : Function.Injective (constDyadicLp L₀ j) := by
  intro a b hab
  have hae1 : (constDyadicLp L₀ j a : ℝ → ℝ) =ᵐ[dyadicMeasure L₀ j] fun _ ↦ a :=
    MemLp.coeFn_toLp _
  have hae2 : (constDyadicLp L₀ j b : ℝ → ℝ) =ᵐ[dyadicMeasure L₀ j] fun _ ↦ b :=
    MemLp.coeFn_toLp _
  have hae : (fun _ : ℝ ↦ a) =ᵐ[dyadicMeasure L₀ j] fun _ ↦ b := by
    filter_upwards [hae1, hae2] with x hx1 hx2; rw [← hx1, hab, hx2]
  exact hae.exists.choose_spec

private lemma exists_superset_finite_ncard_eq {L₀ j : ℕ}
    {C₀ : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j))} (hC₀ : C₀.Finite) {n : ℕ} (hle : C₀.ncard ≤ n) :
    ∃ C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)), C₀ ⊆ C ∧ C.Finite ∧ C.ncard = n := by
  have hinf : (Set.range (fun k : ℕ ↦ constDyadicLp L₀ j k)).Infinite :=
    Set.infinite_range_of_injective ((constDyadicLp_injective L₀ j).comp Nat.cast_injective)
  obtain ⟨S, hS_sub, hS_card⟩ := (hinf.sdiff hC₀).exists_subset_card_eq (n - C₀.ncard)
  have hdisj : Disjoint C₀ (S : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j))) := by
    rw [Set.disjoint_left]; intro x hxC hxS; exact (hS_sub hxS).2 hxC
  refine ⟨C₀ ∪ (S : Set _), Set.subset_union_left, hC₀.union S.finite_toSet, ?_⟩
  rw [Set.ncard_union_eq hdisj hC₀ S.finite_toSet, Set.ncard_coe_finset, hS_card]; omega

private lemma nonempty_codebook_subtype (L₀ j B : ℕ) :
    Nonempty {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)) // C.Finite ∧ C.ncard = 2 ^ B} := by
  obtain ⟨C, _, hfin, hcard⟩ :=
    exists_superset_finite_ncard_eq (L₀ := L₀) (j := j) Set.finite_empty (by simp)
  exact ⟨⟨C, hfin, hcard⟩⟩

private lemma projError_antitone {L₀ j : ℕ} (hj : j < 2 ^ L₀)
    {C₁ C₂ : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j))}
    (hsub : C₁ ⊆ C₂) (hC₁ne : C₁.Nonempty) (hC₂fin : C₂.Finite) :
    (⨆ g : radHaarClass,
        ‖restrictDyadic hj g.1 - projDiscretization C₂ (restrictDyadic hj g.1)‖) ≤
      ⨆ g : radHaarClass,
        ‖restrictDyadic hj g.1 - projDiscretization C₁ (restrictDyadic hj g.1)‖ := by
  have hC₁fin : C₁.Finite := hC₂fin.subset hsub
  have hC₂ne : C₂.Nonempty := hC₁ne.mono hsub
  have : Nonempty radHaarClass := ⟨⟨radHaarLp (fun _ _ ↦ true), mem_radHaarClass _⟩⟩
  refine ciSup_le fun g ↦ ?_
  have hy : projDiscretization C₁ (restrictDyadic hj g.1) ∈ C₂ :=
    hsub (projDiscretization_mem hC₁fin hC₁ne _)
  exact (norm_sub_projDiscretization_le hC₂fin hC₂ne _ hy).trans
    (le_ciSup (bddAbove_projError_radHaarClass hj hC₁fin) g)

private lemma bddBelow_projError_codebook {L₀ j : ℕ} (hj : j < 2 ^ L₀) (B : ℕ) :
    BddBelow (Set.range fun C' :
      {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)) // C.Finite ∧ C.ncard = 2 ^ B} ↦
      ⨆ g : radHaarClass,
        ‖restrictDyadic hj g.1 - projDiscretization C'.1 (restrictDyadic hj g.1)‖) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨C', rfl⟩
  have : Nonempty radHaarClass := ⟨⟨radHaarLp (fun _ _ ↦ true), mem_radHaarClass _⟩⟩
  exact Real.iSup_nonneg fun _ ↦ norm_nonneg _

private lemma general_rate_bounds_shifted_lb {L₀ j B : ℕ} (hj : j < 2 ^ L₀) (hB : L₀ ≤ B) :
    (2 : ℝ) ^ (-((L₀ : ℤ) + 1)) / ((B : ℝ) - L₀ + 1) ≤
      ⨅ C : {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)) // C.Finite ∧ C.ncard = 2 ^ B},
        ⨆ g : radHaarClass,
          ‖restrictDyadic hj g.1 - projDiscretization C.1 (restrictDyadic hj g.1)‖ := by
  have : Nonempty {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)) // C.Finite ∧ C.ncard = 2 ^ B} :=
    nonempty_codebook_subtype L₀ j B
  refine le_ciInf fun ⟨C, hCfin, hCcard⟩ ↦ ?_
  by_cases hEq : B = L₀
  · rcases hEq with rfl
    by_cases hL0 : B = 0
    · rcases hL0 with rfl
      have hbd := discretization_map_bound (L := 0) (L₀ := 0) hj hCfin (by simp [hCcard])
      push_cast at hbd ⊢
      norm_num at hbd ⊢
      exact hbd
    · have hpos : 1 ≤ B := Nat.pos_of_ne_zero hL0
      have hcard_le : C.ncard ≤ 2 ^ (2 ^ (B - 1 - B + 1) + min (B - 1) B - 1) := by
        have hexp : 2 ^ (B - 1 - B + 1) + min (B - 1) B - 1 = B := by
          rw [show B - 1 - B = 0 by omega, min_eq_left (Nat.sub_le _ _)]; omega
        rw [hexp, hCcard]
      have hbd := discretization_map_bound (L := B - 1) (L₀ := B) hj hCfin hcard_le
      have hpow_le : (2 : ℝ) ^ (-((B : ℤ) + 1)) / ((B : ℝ) - B + 1) ≤
          (2 : ℝ) ^ (-(max ((B - 1 : ℕ) : ℤ) ((B : ℤ) - 1) + 1)) := by
        rw [show max ((B - 1 : ℕ) : ℤ) ((B : ℤ) - 1) + 1 = (B : ℤ) by omega,
          show (B : ℝ) - B + 1 = 1 by ring, div_one]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact hpow_le.trans hbd
  · set m : ℕ := B - L₀ + 1
    have hm2 : 2 ≤ m := by omega
    set k := Nat.clog 2 m
    have hk1 : 1 ≤ k := Nat.clog_pos (by norm_num) hm2
    set L := L₀ + k - 1
    have hcard_le : C.ncard ≤ 2 ^ (2 ^ (L - L₀ + 1) + min L L₀ - 1) := by
      have hm_le : m ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) m
      rw [show L - L₀ + 1 = k by omega, min_eq_right (by omega : L₀ ≤ L), hCcard]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbd := discretization_map_bound (L := L) (L₀ := L₀) hj hCfin hcard_le
    rw [show max (L : ℤ) ((L₀ : ℤ) - 1) + 1 = (L₀ : ℤ) + k by omega] at hbd
    have hk_lt : (2 ^ k : ℝ) < 2 * (m : ℝ) := by
      exact_mod_cast two_pow_targetLevel_lt_two_mul (M := m) (by omega)
    have hm_real : (m : ℝ) = (B : ℝ) - L₀ + 1 := by
      change ((B - L₀ + 1 : ℕ) : ℝ) = (B : ℝ) - L₀ + 1; push_cast [hB]; ring
    have hpow_le : (2 : ℝ) ^ (-((L₀ : ℤ) + 1)) / ((B : ℝ) - L₀ + 1) ≤
        (2 : ℝ) ^ (-((L₀ : ℤ) + k)) := by
      rw [← hm_real]
      have hdiv_le : ((2 : ℝ) ^ (1 : ℤ))⁻¹ / (m : ℝ) ≤ ((2 : ℝ) ^ (k : ℤ))⁻¹ := by
        rw [zpow_one, zpow_natCast]
        calc (2 : ℝ)⁻¹ / (m : ℝ) = (2 * (m : ℝ))⁻¹ := by ring
          _ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀ (by positivity) hk_lt.le
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ (2 : ℝ) ^ (-(L₀ : ℤ)))
      have hL1 : (2 : ℝ) ^ (-((L₀ : ℤ) + 1)) / (m : ℝ) =
          (2 : ℝ) ^ (-(L₀ : ℤ)) * (((2 : ℝ) ^ (1 : ℤ))⁻¹ / (m : ℝ)) := by
        rw [neg_add, zpow_add₀ (by norm_num), zpow_neg (2 : ℝ) 1]; ring
      have hL2 : (2 : ℝ) ^ (-((L₀ : ℤ) + k)) =
          (2 : ℝ) ^ (-(L₀ : ℤ)) * ((2 : ℝ) ^ (k : ℤ))⁻¹ := by
        rw [neg_add, zpow_add₀ (by norm_num), zpow_neg (2 : ℝ) k]
      linarith
    exact hpow_le.trans hbd

private lemma general_rate_bounds_shifted_ub {L₀ j B : ℕ} (hj : j < 2 ^ L₀) (hB : L₀ ≤ B) :
    (⨅ C : {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)) // C.Finite ∧ C.ncard = 2 ^ B},
      ⨆ g : radHaarClass,
        ‖restrictDyadic hj g.1 - projDiscretization C.1 (restrictDyadic hj g.1)‖) ≤
      (2 : ℝ) ^ (-((L₀ : ℤ) - 1)) / ((B : ℝ) - L₀ + 1) := by
  set m : ℕ := B - L₀ + 1
  have hm1 : 1 ≤ m := by omega
  set k := Nat.log 2 m
  set N := L₀ + k
  have hLN : L₀ ≤ N := Nat.le_add_right L₀ k
  set C₁ := restrictDyadic hj '' radHaarPartialClass N
  have hC₁fin : C₁.Finite := restrictDyadic_radHaarPartialClass_finite hj
  have hC₁ne : C₁.Nonempty :=
    ⟨restrictDyadic hj (radHaarPartialLp N (fun _ _ ↦ true)),
      ⟨_, mem_radHaarPartialClass N _, rfl⟩⟩
  have hk_le : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hcard_le : C₁.ncard ≤ 2 ^ B := by
    rw [restrictDyadic_radHaarPartialClass_ncard hLN hj]
    exact Nat.pow_le_pow_right (by norm_num) (by rw [Nat.add_sub_cancel_left]; omega)
  obtain ⟨C, hsub, hCfin, hCcard⟩ := exists_superset_finite_ncard_eq hC₁fin hcard_le
  have hciInf :
      (⨅ C' : {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)) // C.Finite ∧ C.ncard = 2 ^ B},
        ⨆ g : radHaarClass,
          ‖restrictDyadic hj g.1 - projDiscretization C'.1 (restrictDyadic hj g.1)‖) ≤
        ⨆ g : radHaarClass,
          ‖restrictDyadic hj g.1 - projDiscretization C (restrictDyadic hj g.1)‖ :=
    ciInf_le (bddBelow_projError_codebook hj B) ⟨C, hCfin, hCcard⟩
  have hopt_eq : (⨆ g : radHaarClass,
      ‖restrictDyadic hj g.1 - projDiscretization C₁ (restrictDyadic hj g.1)‖) =
      (2 : ℝ) ^ (-(N : ℤ)) := (optimal_codec hLN hj).2.2.2
  have hmono := (projError_antitone hj hsub hC₁ne hCfin).trans_eq hopt_eq
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
  have hm_real : (m : ℝ) = (B : ℝ) - L₀ + 1 := by
    change ((B - L₀ + 1 : ℕ) : ℝ) = (B : ℝ) - L₀ + 1; push_cast [hB]; ring
  have hpow_le :
      (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (-((L₀ : ℤ) - 1)) / ((B : ℝ) - L₀ + 1) := by
    rw [← hm_real]
    have hdiv_le : ((2 : ℝ) ^ (k : ℤ))⁻¹ ≤ 2 / (m : ℝ) := by
      rw [zpow_natCast]
      have hpos_m : (0 : ℝ) < (m : ℝ) := by positivity
      have h2pow : (m : ℝ) < 2 * (2 : ℝ) ^ k := by simpa [pow_succ'] using hm_lt
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hpos_m]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv_le (by positivity : 0 ≤ (2 : ℝ) ^ (-(L₀ : ℤ)))
    have hL1 : (2 : ℝ) ^ (-(N : ℤ)) = (2 : ℝ) ^ (-(L₀ : ℤ)) * ((2 : ℝ) ^ (k : ℤ))⁻¹ := by
      have hN : -(N : ℤ) = -(L₀ : ℤ) + -(k : ℤ) := by
        change -((L₀ + k : ℕ) : ℤ) = _; push_cast; ring
      rw [hN, zpow_add₀ (by norm_num), zpow_neg (2 : ℝ) k]
    have hL2 :
        (2 : ℝ) ^ (-((L₀ : ℤ) - 1)) / (m : ℝ) = (2 : ℝ) ^ (-(L₀ : ℤ)) * (2 / (m : ℝ)) := by
      rw [show -((L₀ : ℤ) - 1) = -(L₀ : ℤ) + 1 by ring, zpow_add₀ (by norm_num), zpow_one]
      ring
    linarith
  exact hciInf.trans (hmono.trans hpow_le)

/-- Shifted general minimax rate bounds for the Rademacher–Haar class (`B ≥ L₀`). -/
theorem general_rate_bounds_shifted {L₀ j B : ℕ} (hj : j < 2 ^ L₀) (hB : L₀ ≤ B) :
    (2 : ℝ) ^ (-((L₀ : ℤ) + 1)) / ((B : ℝ) - L₀ + 1) ≤
      (⨅ C : {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)) // C.Finite ∧ C.ncard = 2 ^ B},
        ⨆ g : radHaarClass,
          ‖restrictDyadic hj g.1 - projDiscretization C.1 (restrictDyadic hj g.1)‖) ∧
      (⨅ C : {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)) // C.Finite ∧ C.ncard = 2 ^ B},
        ⨆ g : radHaarClass,
          ‖restrictDyadic hj g.1 - projDiscretization C.1 (restrictDyadic hj g.1)‖) ≤
        (2 : ℝ) ^ (-((L₀ : ℤ) - 1)) / ((B : ℝ) - L₀ + 1) :=
  ⟨general_rate_bounds_shifted_lb hj hB, general_rate_bounds_shifted_ub hj hB⟩

/-- Polynomial general minimax rate bounds for the Rademacher–Haar class (`B ≥ max 1 L₀`). -/
theorem general_rate_bounds_poly {L₀ j B : ℕ} (hj : j < 2 ^ L₀) (hB : max 1 L₀ ≤ B) :
    ((2 : ℝ) ^ (-((L₀ : ℤ) + 1)) / max (2 - (L₀ : ℝ)) 1) * (1 / (B : ℝ)) ≤
      (⨅ C : {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)) // C.Finite ∧ C.ncard = 2 ^ B},
        ⨆ g : radHaarClass,
          ‖restrictDyadic hj g.1 - projDiscretization C.1 (restrictDyadic hj g.1)‖) ∧
      (⨅ C : {C : Set (Lp ℝ ⊤ (dyadicMeasure L₀ j)) // C.Finite ∧ C.ncard = 2 ^ B},
        ⨆ g : radHaarClass,
          ‖restrictDyadic hj g.1 - projDiscretization C.1 (restrictDyadic hj g.1)‖) ≤
        max 1 (L₀ : ℝ) * (2 : ℝ) ^ (-((L₀ : ℤ) - 1)) / (B : ℝ) := by
  have hB1 : 1 ≤ B := le_trans (le_max_left _ _) hB
  have hBL₀ : L₀ ≤ B := le_trans (le_max_right _ _) hB
  have hsh := general_rate_bounds_shifted hj hBL₀
  have hBr : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have hden_pos : (0 : ℝ) < (B : ℝ) - L₀ + 1 := by
    have : (L₀ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBL₀
    linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by linarith
  have hlo_den : (B : ℝ) - L₀ + 1 ≤ max (2 - (L₀ : ℝ)) 1 * (B : ℝ) := by
    rcases le_or_gt L₀ 1 with hle1 | hgt1
    · rcases (by omega : L₀ = 0 ∨ L₀ = 1) with rfl | rfl
      · norm_num [max_eq_left]; linarith
      · norm_num [max_eq_left]
    · have hL2 : (2 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hgt1
      rw [max_eq_right (by linarith), one_mul]; linarith
  have hhi_den : (B : ℝ) ≤ max 1 (L₀ : ℝ) * ((B : ℝ) - L₀ + 1) := by
    by_cases hL0 : L₀ = 0
    · rw [hL0]; norm_num [max_eq_left]
    · have hL1 : (1 : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL0
      have hBL : (L₀ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBL₀
      rw [max_eq_right hL1]; nlinarith
  have hmax1_pos : (0 : ℝ) < max (2 - (L₀ : ℝ)) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨le_trans ?_ hsh.1, le_trans hsh.2 ?_⟩
  · rw [div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hlo_den
  · rw [div_le_div_iff₀ hden_pos hB_pos]
    have hmul := mul_le_mul_of_nonneg_left hhi_den
      (by positivity : 0 ≤ (2 : ℝ) ^ (-((L₀ : ℤ) - 1)))
    linarith

end Papers.arxiv_2606_16028
