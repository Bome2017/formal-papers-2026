module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Dundulis, Ramūnas Garunkštis,
   Antanas Laurinčikas, Raivydas Šimėnas, "Higher derivatives of the Gram function",
   arXiv:2610.17349, https://arxiv.org/abs/2610.17349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17349.UniformDistribution

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Van der Corput, Fejér, and Kuipers–Niederreiter Uniform Distribution Criteria

This module formalizes the classical criteria from Kuipers and Niederreiter (*Uniform Distribution
of Sequences*, Chapter 1, Theorems 2.5, 3.1, 3.5, and 9.6) invoked in the proofs of Theorem 4
(`thm:gramunifdist`) and Corollary 5 (`prop:gramcontunifdist`) of Dundulis, Garunkštis,
Laurinčikas, and Šimėnas (`arXiv:2610.17349`):

- van der Corput's difference theorem (`weyl_of_diff`, `isUDModOne_of_diff`, Ch. 1, Theorem 3.1),
- Fejér's first-derivative criterion (`weyl_of_deriv_tendsto_zero`,
  `isUDModOne_of_deriv_tendsto_zero`, Ch. 1, Theorem 2.5),
- Kuipers–Niederreiter's higher-order derivative criterion (`isUDModOne_of_iteratedDeriv`,
  Ch. 1, Theorem 3.5),
- Kuipers–Niederreiter's continuous uniform distribution criterion from almost-everywhere shifts
  and dilations (`isCUDModOne_of_ae_shift_and_dilate`, Ch. 1, Theorem 9.6).

## Main declarations

- `Papers.arxiv_2610_17349.weyl_of_diff`, `Papers.arxiv_2610_17349.isUDModOne_of_diff`:
  van der Corput's difference theorem (Kuipers–Niederreiter, Ch. 1, Theorem 3.1).
- `Papers.arxiv_2610_17349.weyl_of_deriv_tendsto_zero`,
  `Papers.arxiv_2610_17349.isUDModOne_of_deriv_tendsto_zero`:
  Fejér's theorem (Kuipers–Niederreiter, Ch. 1, Theorem 2.5).
- `Papers.arxiv_2610_17349.isUDModOne_of_iteratedDeriv`:
  higher-order derivative criterion (Kuipers–Niederreiter, Ch. 1, Theorem 3.5).
- `Papers.arxiv_2610_17349.isCUDModOne_of_ae_shift_and_dilate`:
  continuous uniform distribution from almost-everywhere shifts and dilations
  (Kuipers–Niederreiter, Ch. 1, Theorem 9.6).

## Source correspondence

Compiled source `gramderivatives.tex` (`arXiv:2610.17349`):
- Section 3 (`Proof of Theorem \ref{thm:gramunifdist}`, lines 390–426): Kuipers–Niederreiter
  Ch. 1, Theorem 3.5.
- Section 3 (`Proof of Corollary \ref{prop:gramcontunifdist}`, lines 428–430): Kuipers–Niederreiter
  Ch. 1, Theorem 9.6.
- Section 4 (`Using AI and Lean`, lines 434–435): uniform distribution theory files.
-/

open Asymptotics Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2610_17349

@[expose] public section

/-! ### Van der Corput's difference theorem (Kuipers–Niederreiter, Ch. 1, Theorem 3.1) -/

private lemma sum_Icc_shift_sub (g : ℕ → ℂ) {a b M : ℕ} (ha : 1 ≤ a) (hbM : b ≤ M)
    (hzero : ∀ n ∈ Finset.Icc 1 M \ Finset.Icc a b, g n = 0) :
    ∑ n ∈ Finset.Icc 1 M, g n = ∑ n ∈ Finset.Icc a b, g n := by
  have hsplit : Finset.Icc 1 M = Finset.Icc a b ∪ (Finset.Icc 1 M \ Finset.Icc a b) :=
    (Finset.union_sdiff_of_subset fun n hn ↦ by
      simp only [Finset.mem_Icc] at hn ⊢; omega).symm
  rw [hsplit, Finset.sum_union Finset.disjoint_sdiff, Finset.sum_eq_zero hzero, add_zero]

private lemma re_sum_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ n ∈ s, (f n : ℂ)).re = ∑ n ∈ s, f n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Complex.add_re, Complex.ofReal_re, ih, Finset.sum_insert ha]

private lemma re_sum_ofReal_mul_add_star {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → ℂ) :
    (∑ m ∈ s, ((c m : ℝ) : ℂ) * (g m + star (g m))).re = ∑ m ∈ s, c m * (2 * (g m).re) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Complex.add_re, ih, Finset.sum_insert ha]
    simp [two_mul]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ s, Filter.Tendsto (g i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ s, g i N) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_eq : (fun N : ℕ ↦ ∑ i ∈ insert a s, g i N) = fun N ↦ g a N + ∑ i ∈ s, g i N := by
      ext N; exact Finset.sum_insert ha
    rw [hsum_eq]
    simpa using (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hcross : 2 * f a * ∑ i ∈ s, f i ≤
        (s.card : ℝ) * f a ^ 2 + ∑ i ∈ s, f i ^ 2 := by
      calc 2 * f a * ∑ i ∈ s, f i
        _ = ∑ i ∈ s, 2 * f a * f i := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ s, (f a ^ 2 + f i ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ two_mul_le_add_sq (f a) (f i)
        _ = (s.card : ℝ) * f a ^ 2 + ∑ i ∈ s, f i ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith

private lemma vanDerCorput_inequality {z : ℕ → ℂ} (hz : ∀ k : ℕ, ‖z k‖ = 1)
    {H N : ℕ} (hH : 1 ≤ H) (hHN : H ≤ N) :
    ‖∑ k ∈ Finset.Icc 1 N, z k‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) / (H : ℝ) * (N : ℝ) +
      2 * ((N + H : ℕ) : ℝ) / ((H : ℝ) ^ 2) *
        ∑ m ∈ Finset.Icc 1 (H - 1),
          ((H - m : ℕ) : ℝ) * ‖∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)‖ := by
  let w : ℕ → ℂ := fun n ↦ if n ∈ Finset.Icc 1 N then z n else 0
  have hshift : ∀ r ∈ Finset.range H,
      ∑ k ∈ Finset.Icc 1 N, z k = ∑ n ∈ Finset.Icc 1 (N + H), w (n - r) := by
    intro r hr; rw [Finset.mem_range] at hr
    rw [sum_Icc_shift_sub (fun n ↦ w (n - r)) (a := 1 + r) (b := N + r) (by omega) (by omega)
      (fun n hn ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_Icc] at hn
        exact ite_eq_right_iff.mpr fun hmem ↦ by rw [Finset.mem_Icc] at hmem; omega)]
    symm
    refine Finset.sum_nbij' (fun n ↦ n - r) (fun k ↦ k + r)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; omega) (fun _ _ ↦ by omega)
      (fun n hn ↦ by
        simp only [Finset.mem_Icc] at hn
        exact ite_eq_left_iff.mpr fun hnot ↦
          False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
  have hCS : (H : ℝ) ^ 2 * ‖∑ k ∈ Finset.Icc 1 N, z k‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 (N + H), ‖∑ r ∈ Finset.range H, w (n - r)‖ ^ 2 := by
    have hH_sum : (H : ℂ) * ∑ k ∈ Finset.Icc 1 N, z k =
        ∑ n ∈ Finset.Icc 1 (N + H), ∑ r ∈ Finset.range H, w (n - r) := by
      have h1 : (H : ℂ) * ∑ k ∈ Finset.Icc 1 N, z k =
          ∑ r ∈ Finset.range H, ∑ k ∈ Finset.Icc 1 N, z k := by simp [Finset.sum_const]
      rw [h1, Finset.sum_congr rfl fun r hr ↦ hshift r hr, Finset.sum_comm]
    have hnorm : ‖(H : ℂ) * ∑ k ∈ Finset.Icc 1 N, z k‖ ^ 2 =
        (H : ℝ) ^ 2 * ‖∑ k ∈ Finset.Icc 1 N, z k‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast, mul_pow]
    rw [← hnorm, hH_sum]
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.Icc 1 (N + H))
      (fun n ↦ ‖∑ r ∈ Finset.range H, w (n - r)‖)
    simp only [Nat.card_Icc, add_tsub_cancel_right] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs
  have hdiag : ∑ r ∈ Finset.range H, ∑ n ∈ Finset.Icc 1 (N + H), w (n - r) * star (w (n - r)) =
      ((H * N : ℕ) : ℂ) := by
    have h1 : ∀ r ∈ Finset.range H,
        ∑ n ∈ Finset.Icc 1 (N + H), w (n - r) * star (w (n - r)) = (N : ℂ) := by
      intro r hr; rw [Finset.mem_range] at hr
      rw [sum_Icc_shift_sub (fun n ↦ w (n - r) * star (w (n - r))) (a := 1 + r) (b := N + r)
        (by omega) (by omega) (fun n hn ↦ by
          simp only [Finset.mem_sdiff, Finset.mem_Icc] at hn
          have : w (n - r) = 0 :=
            ite_eq_right_iff.mpr fun hmem ↦ by rw [Finset.mem_Icc] at hmem; omega
          simp [this])]
      have hone : ∀ n ∈ Finset.Icc (1 + r) (N + r), w (n - r) * star (w (n - r)) = 1 := by
        intro n hn; rw [Finset.mem_Icc] at hn
        have hw : w (n - r) = z (n - r) :=
          ite_eq_left_iff.mpr fun hnot ↦
            False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        rw [hw, mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
          Complex.normSq_eq_norm_sq, hz]
        norm_num
      rw [Finset.sum_congr rfl hone, Finset.sum_const, Nat.card_Icc]
      have hcard : N + r + 1 - (1 + r) = N := by omega
      rw [hcard, nsmul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
  have hoff_pair : ∀ (r s : ℕ) (hs : s < H) (hrs : r < s),
      ∑ n ∈ Finset.Icc 1 (N + H), w (n - r) * star (w (n - s)) =
        ∑ k ∈ Finset.Icc 1 (N - (s - r)), z (k + (s - r)) * star (z k) := by
    intro r s hs hrs
    rw [sum_Icc_shift_sub (fun n ↦ w (n - r) * star (w (n - s))) (a := 1 + s) (b := N + r)
      (by omega) (by omega) (fun n hn ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_Icc] at hn
        by_cases hnr : n - r ∈ Finset.Icc 1 N
        · have : w (n - s) = 0 :=
            ite_eq_right_iff.mpr fun hmem ↦ by rw [Finset.mem_Icc] at hnr hmem; omega
          simp [this]
        · have : w (n - r) = 0 := ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnr
          simp [this])]
    refine Finset.sum_nbij' (fun n ↦ n - s) (fun k ↦ k + s)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; omega) (fun _ _ ↦ by omega)
      (fun n hn ↦ by
        simp only [Finset.mem_Icc] at hn
        have hwr : w (n - r) = z (n - r) :=
          ite_eq_left_iff.mpr fun hnot ↦
            False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        have hws : w (n - s) = z (n - s) :=
          ite_eq_left_iff.mpr fun hnot ↦
            False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        have hid : n - r = (n - s) + (s - r) := by omega
        rw [hwr, hws, hid])
  have hexpand : ∀ n : ℕ, ((‖∑ r ∈ Finset.range H, w (n - r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ Finset.range H, ∑ s ∈ Finset.range H, w (n - r) * star (w (n - s)) := fun n ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def,
      star_sum, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hsum_split : (∑ n ∈ Finset.Icc 1 (N + H),
      ((‖∑ r ∈ Finset.range H, w (n - r)‖ ^ 2 : ℝ) : ℂ)) =
      ((H * N : ℕ) : ℂ) +
      ∑ m ∈ Finset.Icc 1 (H - 1),
        (((H - m : ℕ) : ℝ) : ℂ) *
          ((∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)) +
           star (∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k))) := by
    simp_rw [hexpand]; rw [Finset.sum_comm]
    let offSet := (Finset.range H ×ˢ Finset.range H).filter (fun p ↦ p.1 ≠ p.2)
    have hdiag_off : ∑ r ∈ Finset.range H, ∑ n ∈ Finset.Icc 1 (N + H),
        ∑ s ∈ Finset.range H, w (n - r) * star (w (n - s)) =
        (∑ r ∈ Finset.range H, ∑ n ∈ Finset.Icc 1 (N + H), w (n - r) * star (w (n - r))) +
        ∑ p ∈ offSet, ∑ n ∈ Finset.Icc 1 (N + H), w (n - p.1) * star (w (n - p.2)) := by
      have h1 : ∀ r ∈ Finset.range H,
          ∑ n ∈ Finset.Icc 1 (N + H), ∑ s ∈ Finset.range H, w (n - r) * star (w (n - s)) =
          (∑ n ∈ Finset.Icc 1 (N + H), w (n - r) * star (w (n - r))) +
          ∑ s ∈ (Finset.range H).filter (fun s ↦ r ≠ s),
            ∑ n ∈ Finset.Icc 1 (N + H), w (n - r) * star (w (n - s)) := by
        intro r hr
        rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hr]
        congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext s; simp [eq_comm, and_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1; dsimp [offSet]
      rw [Finset.sum_filter, Finset.sum_product]
      simp_rw [Finset.sum_filter]
    rw [hdiag_off, hdiag]; congr 1
    have hpart_off : offSet =
        (Finset.Icc 1 (H - 1)).biUnion fun m ↦
          (Finset.range (H - m)).image (fun r ↦ (r, r + m)) ∪
          (Finset.range (H - m)).image (fun s ↦ (s + m, s)) := by
      ext ⟨r, s⟩
      simp only [offSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hr, hs⟩, hrs⟩
        rcases lt_or_gt_of_ne hrs with hlt | hgt
        · exact ⟨s - r, ⟨by omega, by omega⟩, Or.inl ⟨r, by omega, rfl, by omega⟩⟩
        · exact ⟨r - s, ⟨by omega, by omega⟩, Or.inr ⟨s, by omega, by omega, rfl⟩⟩
      · rintro ⟨m, ⟨hm1, hm2⟩, ⟨r', hr', rfl, rfl⟩ | ⟨s', hs', rfl, rfl⟩⟩ <;> omega
    have hdisj_off : Set.PairwiseDisjoint (↑(Finset.Icc 1 (H - 1))) fun m ↦
        (Finset.range (H - m)).image (fun r ↦ (r, r + m)) ∪
          (Finset.range (H - m)).image (fun s ↦ (s + m, s)) := by
      intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        rcases hp2 with ⟨_, _, heq⟩ | ⟨_, _, heq⟩ <;>
        have := Prod.mk.inj heq <;> omega
    rw [hpart_off, Finset.sum_biUnion hdisj_off]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [Finset.sum_union]
    · have hL : ∑ p ∈ (Finset.range (H - m)).image (fun r ↦ (r, r + m)),
          ∑ n ∈ Finset.Icc 1 (N + H), w (n - p.1) * star (w (n - p.2)) =
          (((H - m : ℕ) : ℝ) : ℂ) * ∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1)]
        have hterm : ∀ r ∈ Finset.range (H - m),
            ∑ n ∈ Finset.Icc 1 (N + H), w (n - r) * star (w (n - (r + m))) =
            ∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k) := fun r hr ↦ by
          rw [Finset.mem_range] at hr
          simpa [Nat.add_sub_cancel_left] using hoff_pair r (r + m) (by omega) (by omega)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; rfl
      have hR : ∑ p ∈ (Finset.range (H - m)).image (fun s ↦ (s + m, s)),
          ∑ n ∈ Finset.Icc 1 (N + H), w (n - p.1) * star (w (n - p.2)) =
          (((H - m : ℕ) : ℝ) : ℂ) * star (∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).2)]
        have hterm : ∀ s ∈ Finset.range (H - m),
            ∑ n ∈ Finset.Icc 1 (N + H), w (n - (s + m)) * star (w (n - s)) =
            star (∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)) := fun s hs ↦ by
          rw [Finset.mem_range] at hs
          have hconj : ∑ n ∈ Finset.Icc 1 (N + H), w (n - (s + m)) * star (w (n - s)) =
              star (∑ n ∈ Finset.Icc 1 (N + H), w (n - s) * star (w (n - (s + m)))) := by
            rw [star_sum]
            exact Finset.sum_congr rfl fun n _ ↦ by rw [star_mul, star_star]
          rw [hconj]; congr 1
          simpa [Nat.add_sub_cancel_left] using hoff_pair s (s + m) (by omega) (by omega)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; rfl
      rw [hL, hR, mul_add]
    · rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_range] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, heq⟩
      have := Prod.mk.inj heq; omega
  have hreal_bound : ∑ n ∈ Finset.Icc 1 (N + H), ‖∑ r ∈ Finset.range H, w (n - r)‖ ^ 2 ≤
      ((H * N : ℕ) : ℝ) +
      2 * ∑ m ∈ Finset.Icc 1 (H - 1),
        ((H - m : ℕ) : ℝ) * ‖∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)‖ := by
    have hre := congr_arg Complex.re hsum_split
    rw [re_sum_ofReal, Complex.add_re, Complex.natCast_re, re_sum_ofReal_mul_add_star] at hre
    rw [hre, Finset.mul_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦ ?_)
    have hre_le := Complex.re_le_norm (∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k))
    nlinarith [show (0 : ℝ) ≤ ((H - m : ℕ) : ℝ) from Nat.cast_nonneg _]
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hHsq_pos : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
  calc ‖∑ k ∈ Finset.Icc 1 N, z k‖ ^ 2
    _ = ((H : ℝ) ^ 2 * ‖∑ k ∈ Finset.Icc 1 N, z k‖ ^ 2) / (H : ℝ) ^ 2 := by
        field_simp [hHsq_pos.ne']
    _ ≤ (((N + H : ℕ) : ℝ) * (((H * N : ℕ) : ℝ) +
          2 * ∑ m ∈ Finset.Icc 1 (H - 1),
            ((H - m : ℕ) : ℝ) * ‖∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)‖)) /
          (H : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (hCS.trans (mul_le_mul_of_nonneg_left hreal_bound (Nat.cast_nonneg _))) hHsq_pos.le
    _ = ((N + H : ℕ) : ℝ) / (H : ℝ) * (N : ℝ) +
        2 * ((N + H : ℕ) : ℝ) / ((H : ℝ) ^ 2) *
          ∑ m ∈ Finset.Icc 1 (H - 1),
            ((H - m : ℕ) : ℝ) * ‖∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)‖ := by
        push_cast; field_simp [hHpos.ne']

/-- **Van der Corput's difference theorem** (Weyl exponential sum form): if for every positive
integer `m` the difference sequence `k ↦ x (k + m) - x k` satisfies the Weyl exponential sum
condition, then `x` itself satisfies the Weyl exponential sum condition. -/
theorem weyl_of_diff {x : ℕ → ℝ}
    (hdiff : ∀ m : ℕ, 1 ≤ m → HasWeylLimit (fun k : ℕ ↦ x (k + m) - x k)) :
    HasWeylLimit x := by
  intro h hh
  rw [Metric.tendsto_atTop]; intro ε hε
  let H : ℕ := Nat.ceil (4 / (ε ^ 2)) + 1
  have hH1 : 1 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_eps : 2 / (H : ℝ) < ε ^ 2 / 2 := by
    have h1 : 4 / (ε ^ 2) < (H : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
    rw [div_lt_iff₀ (by positivity)] at h1; rw [div_lt_div_iff₀ hHpos (by norm_num)]; linarith
  let z : ℕ → ℂ := fun k ↦ weylChar h (x k)
  have hchar_diff : ∀ (m k : ℕ), z (k + m) * star (z k) = weylChar h (x (k + m) - x k) := by
    intro m k; dsimp [z]; rw [weylChar_def, weylChar_def, weylChar_def]
    rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
    push_cast; ring
  have hm_tendsto : ∀ m ∈ Finset.Icc 1 (H - 1),
      Filter.Tendsto
        (fun N : ℕ ↦ (1 / (N : ℝ)) * ‖∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)‖)
        Filter.atTop (nhds 0) := by
    intro m hm; rw [Finset.mem_Icc] at hm
    have hlim := (hdiff m hm.1 h hh).norm; rw [norm_zero] at hlim
    have hbound_lim :=
      hlim.add ((tendsto_const_nhds (x := (m : ℝ))).mul tendsto_inv_atTop_nhds_zero_nat)
    rw [mul_zero, add_zero] at hbound_lim
    refine squeeze_zero_norm ?_ hbound_lim
    intro N; rw [Real.norm_of_nonneg (by positivity)]
    by_cases hN : m ≤ N
    · have hsplit : Finset.Icc 1 N = Finset.Icc 1 (N - m) ∪ Finset.Icc (N - m + 1) N := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (N - m)) (Finset.Icc (N - m + 1) N) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
      have hsub_le : ‖∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)‖ ≤
          ‖∑ k ∈ Finset.Icc 1 N, weylChar h (x (k + m) - x k)‖ + (m : ℝ) := by
        simp_rw [hchar_diff]; rw [hsplit, Finset.sum_union hdisj]
        have htail : ‖∑ k ∈ Finset.Icc (N - m + 1) N, weylChar h (x (k + m) - x k)‖ ≤ (m : ℝ) := by
          refine ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun k _ ↦ (norm_weylChar h _).le)).trans ?_
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have : N + 1 - (N - m + 1) = m := by omega
          rw [this]
        have hsub : ‖∑ k ∈ Finset.Icc 1 (N - m), weylChar h (x (k + m) - x k)‖ ≤
            ‖(∑ k ∈ Finset.Icc 1 (N - m), weylChar h (x (k + m) - x k)) +
              ∑ k ∈ Finset.Icc (N - m + 1) N, weylChar h (x (k + m) - x k)‖ +
            ‖∑ k ∈ Finset.Icc (N - m + 1) N, weylChar h (x (k + m) - x k)‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le
            ((∑ k ∈ Finset.Icc 1 (N - m), weylChar h (x (k + m) - x k)) +
              ∑ k ∈ Finset.Icc (N - m + 1) N, weylChar h (x (k + m) - x k))
            (∑ k ∈ Finset.Icc (N - m + 1) N, weylChar h (x (k + m) - x k))
        linarith
      calc (1 / (N : ℝ)) * ‖∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)‖
        _ ≤ (1 / (N : ℝ)) * (‖∑ k ∈ Finset.Icc 1 N, weylChar h (x (k + m) - x k)‖ + (m : ℝ)) := by
            gcongr
        _ = ‖(1 / ((N : ℝ) : ℂ)) * ∑ k ∈ Finset.Icc 1 N,
              Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) *
                (((fun j ↦ x (j + m) - x j) k : ℝ) : ℂ))‖ +
            (m : ℝ) * (N : ℝ)⁻¹ := by
            simp_rw [weylChar_def]
            rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_natCast]
            ring
    · have hempty : Finset.Icc 1 (N - m) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hempty, Finset.sum_empty, norm_zero, mul_zero]
      positivity
  have hsum_tendsto : Filter.Tendsto
      (fun N : ℕ ↦ (2 * (((N + H : ℕ) : ℝ) / (N : ℝ)) / ((H : ℝ) ^ 2)) *
        ∑ m ∈ Finset.Icc 1 (H - 1),
          ((H - m : ℕ) : ℝ) * ((1 / (N : ℝ)) *
            ‖∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)‖))
      Filter.atTop (nhds 0) := by
    have hratio : Filter.Tendsto
        (fun N : ℕ ↦ (((N + H : ℕ) : ℝ) / (N : ℝ))) Filter.atTop (nhds 1) := by
      have heq : ∀ᶠ N : ℕ in Filter.atTop,
          (((N + H : ℕ) : ℝ) / (N : ℝ)) = 1 + (H : ℝ) * (N : ℝ)⁻¹ := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hN0]
      rw [Filter.tendsto_congr' heq]
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (H : ℝ))).mul tendsto_inv_atTop_nhds_zero_nat)
    have hfin : Filter.Tendsto
        (fun N : ℕ ↦ ∑ m ∈ Finset.Icc 1 (H - 1),
          ((H - m : ℕ) : ℝ) * ((1 / (N : ℝ)) *
            ‖∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)‖))
        Filter.atTop (nhds 0) :=
      tendsto_finset_sum_zero _ _ fun m hm ↦ by
        simpa using (hm_tendsto m hm).const_mul ((H - m : ℕ) : ℝ)
    simpa using ((hratio.const_mul 2).div_const ((H : ℝ) ^ 2)).mul hfin
  rw [Metric.tendsto_atTop] at hsum_tendsto
  obtain ⟨N₁, hN₁⟩ := hsum_tendsto (ε ^ 2 / 2) (by positivity)
  refine ⟨max (max N₁ H) 1, fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNH : H ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvdc := vanDerCorput_inequality (fun k ↦ norm_weylChar h (x k)) hH1 hNH
  have hratio_le : ((N + H : ℕ) : ℝ) / (N : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hNpos]; push_cast
    have : (H : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNH
    linarith
  let avg : ℂ := (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
    Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (x k : ℝ))
  have hsq : ‖avg‖ ^ 2 < ε ^ 2 := by
    have hrewrite : ‖avg‖ ^ 2 = ‖∑ k ∈ Finset.Icc 1 N, z k‖ ^ 2 / (N : ℝ) ^ 2 := by
      dsimp [avg, z]; simp_rw [weylChar_def]
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast,
        mul_pow, div_pow, one_pow, div_mul_eq_mul_div, one_mul]
      push_cast; rfl
    rw [hrewrite]
    have hdiv : ‖∑ k ∈ Finset.Icc 1 N, z k‖ ^ 2 / (N : ℝ) ^ 2 ≤
        (((N + H : ℕ) : ℝ) / (N : ℝ)) / (H : ℝ) +
        (2 * (((N + H : ℕ) : ℝ) / (N : ℝ)) / ((H : ℝ) ^ 2)) *
          ∑ m ∈ Finset.Icc 1 (H - 1),
            ((H - m : ℕ) : ℝ) * ((1 / (N : ℝ)) *
              ‖∑ k ∈ Finset.Icc 1 (N - m), z (k + m) * star (z k)‖) := by
      refine (div_le_div_of_nonneg_right hvdc (by positivity)).trans_eq ?_
      dsimp [z]; rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      congr 1
      · field_simp [hNpos.ne', hHpos.ne']
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        field_simp [hNpos.ne', hHpos.ne']
    have d := hN₁ N hN1
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at d
    have hfirst : (((N + H : ℕ) : ℝ) / (N : ℝ)) / (H : ℝ) ≤ 2 / (H : ℝ) := by gcongr
    linarith
  rw [dist_zero_right]; change ‖avg‖ < ε
  by_contra! hle
  have hmul : ε ^ 2 ≤ ‖avg‖ ^ 2 := by nlinarith
  linarith

/-- **Van der Corput's difference theorem**: if for every positive integer `m` the difference
sequence `k ↦ x (k + m) - x k` is uniformly distributed modulo one, then `x` is uniformly
distributed modulo one. -/
theorem isUDModOne_of_diff {x : ℕ → ℝ}
    (hdiff : ∀ m : ℕ, 1 ≤ m → IsUDModOne (fun k : ℕ ↦ x (k + m) - x k)) :
    IsUDModOne x :=
  isUDModOne_of_weyl (weyl_of_diff fun m hm ↦ weyl_of_isUDModOne (hdiff m hm))

/-! ### Fejér's theorem and higher-order derivative criterion (Kuipers–Niederreiter, 2.5 & 3.5) -/

private lemma deriv_sign_and_antitone_abs {g : ℝ → ℝ} {x₀ : ℝ}
    (hg_mono : MonotoneOn g (Set.Ici x₀) ∨ AntitoneOn g (Set.Ici x₀))
    (hg_tendsto : Filter.Tendsto g Filter.atTop (nhds 0))
    (hg_mul : Filter.Tendsto (fun x : ℝ ↦ x * |g x|) Filter.atTop Filter.atTop) :
    (∀ x ≥ x₀, g x ≠ 0) ∧
    AntitoneOn (fun x : ℝ ↦ |g x|) (Set.Ici x₀) ∧
    ((∀ x ≥ x₀, 0 < g x) ∨ (∀ x ≥ x₀, g x < 0)) := by
  have hsign_non_strict : AntitoneOn (fun x : ℝ ↦ |g x|) (Set.Ici x₀) ∧
      ((∀ x ≥ x₀, 0 ≤ g x) ∨ (∀ x ≥ x₀, g x ≤ 0)) := by
    rcases hg_mono with hmon | hant
    · have hle0 : ∀ x ≥ x₀, g x ≤ 0 := fun x hx ↦
        ge_of_tendsto hg_tendsto
          ((Filter.eventually_ge_atTop x).mono fun y hy ↦ hmon hx (le_trans hx hy) hy)
      refine ⟨fun x hx y hy hxy ↦ ?_, Or.inr hle0⟩
      dsimp only
      rw [abs_of_nonpos (hle0 x hx), abs_of_nonpos (hle0 y hy)]
      exact neg_le_neg (hmon hx hy hxy)
    · have hge0 : ∀ x ≥ x₀, 0 ≤ g x := fun x hx ↦
        le_of_tendsto hg_tendsto
          ((Filter.eventually_ge_atTop x).mono fun y hy ↦ hant hx (le_trans hx hy) hy)
      refine ⟨fun x hx y hy hxy ↦ ?_, Or.inl hge0⟩
      dsimp only
      rw [abs_of_nonneg (hge0 x hx), abs_of_nonneg (hge0 y hy)]
      exact hant hx hy hxy
  have hne0 : ∀ x ≥ x₀, g x ≠ 0 := by
    intro x hx
    obtain ⟨y, hy1, hy2⟩ :=
      ((Filter.tendsto_atTop.mp hg_mul 1).and (Filter.eventually_ge_atTop (max x 1))).exists
    have hyx : x ≤ y := le_trans (le_max_left _ _) hy2
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hy2)
    have hgy_pos : 0 < |g y| := by
      by_contra! hle
      have : y * |g y| ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy_pos.le hle
      linarith
    exact abs_pos.mp (lt_of_lt_of_le hgy_pos (hsign_non_strict.1 hx (le_trans hx hyx) hyx))
  refine ⟨hne0, hsign_non_strict.1, ?_⟩
  rcases hsign_non_strict.2 with hge | hle
  · exact Or.inl fun x hx ↦ lt_of_le_of_ne (hge x hx) (hne0 x hx).symm
  · exact Or.inr fun x hx ↦ lt_of_le_of_ne (hle x hx) (hne0 x hx)

private lemma cesaro_tendsto_zero {a : ℕ → ℝ} (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (ha_tendsto : Filter.Tendsto a Filter.atTop (nhds 0)) (K : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc K N, a k)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at ha_tendsto ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := ha_tendsto (ε / 2) (by positivity)
  let M := max M₀ K
  let B := ∑ k ∈ Finset.Icc K M, a k
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ ha_nonneg k
  refine ⟨max (M + 1) (Nat.ceil (2 * B / ε) + 1), fun N hN ↦ ?_⟩
  have hMN : M < N := lt_of_lt_of_le (Nat.lt_succ_self M) (le_trans (le_max_left _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit : Finset.Icc K N = Finset.Icc K M ∪ Finset.Icc (M + 1) N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc K M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hnonneg : 0 ≤ (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc K N, a k :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ha_nonneg k)
  rw [dist_zero_right, Real.norm_of_nonneg hnonneg, hsplit, Finset.sum_union hdisj, mul_add]
  have hfirst : (1 / (N : ℝ)) * B < ε / 2 := by
    have h1 : 2 * B / ε < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
      (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hN))
    rw [div_lt_iff₀ hε] at h1
    rw [one_div, inv_mul_eq_div, div_lt_div_iff₀ hNpos (by norm_num)]; linarith
  have hsecond : (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc (M + 1) N, a k ≤ ε / 2 := by
    have hterm : ∑ k ∈ Finset.Icc (M + 1) N, a k ≤ ((N - M : ℕ) : ℝ) * (ε / 2) := by
      calc ∑ k ∈ Finset.Icc (M + 1) N, a k
        _ ≤ ∑ _k ∈ Finset.Icc (M + 1) N, (ε / 2) := Finset.sum_le_sum fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            have hMk : M ≤ k := by omega
            have d := hM₀ k (le_trans (le_max_left M₀ K) hMk)
            rw [dist_zero_right, Real.norm_of_nonneg (ha_nonneg k)] at d; exact d.le
        _ = ((N - M : ℕ) : ℝ) * (ε / 2) := by
            simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : N + 1 - (M + 1) = N - M := by omega
            rw [this]
    have hNM : ((N - M : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N M)
    calc (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc (M + 1) N, a k
      _ ≤ (1 / (N : ℝ)) * ((N : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left
            (hterm.trans (mul_le_mul_of_nonneg_right hNM (by positivity))) (by positivity)
      _ = ε / 2 := by field_simp [hNpos.ne']
  linarith

private lemma fejer_step_bound {f : ℝ → ℝ} {x₀ : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici x₀))
    (hf_mono : MonotoneOn (deriv f) (Set.Ici x₀) ∨ AntitoneOn (deriv f) (Set.Ici x₀))
    (hne0 : ∀ x ≥ x₀, deriv f x ≠ 0)
    (habs_anti : AntitoneOn (fun x : ℝ ↦ |deriv f x|) (Set.Ici x₀))
    (hsign : (∀ x ≥ x₀, 0 < deriv f x) ∨ (∀ x ≥ x₀, deriv f x < 0))
    {h : ℤ} (hh : h ≠ 0) {k : ℕ} (hxk : x₀ < (k : ℝ)) :
    let c : ℂ := 2 * Real.pi * Complex.I * (h : ℝ)
    ‖weylChar h (f (k : ℝ)) -
        (1 / (c * ((deriv f (k : ℝ) : ℝ) : ℂ))) *
          (weylChar h (f ((k + 1 : ℕ) : ℝ)) - weylChar h (f (k : ℝ)))‖ ≤
      ‖c‖ * |deriv f (k : ℝ)| +
        (|deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)|) / |deriv f (k : ℝ)| := by
  intro c
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hh))
  have hc_norm : ‖c‖ = 2 * Real.pi * |(h : ℝ)| := by
    dsimp [c]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
  have hxk_le : x₀ ≤ (k : ℝ) := hxk.le
  have hxk1 : x₀ ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hdiff_at : ∀ t : ℝ, (k : ℝ) ≤ t → DifferentiableAt ℝ f t := fun t ht ↦
    hf_diff.differentiableAt (Ici_mem_nhds (by linarith))
  have hderiv_int : IntervalIntegrable (deriv f) volume (k : ℝ) ((k : ℝ) + 1) := by
    rcases hf_mono with hmon | hant
    · exact (hmon.mono fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hx
        change x₀ ≤ x; linarith [hx.1]).intervalIntegrable
    · exact (hant.mono fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hx
        change x₀ ≤ x; linarith [hx.1]).intervalIntegrable
  have hint_prod : IntervalIntegrable
      (fun t : ℝ ↦ weylChar h (f t) * ((deriv f t : ℝ) : ℂ)) volume (k : ℝ) ((k : ℝ) + 1) := by
    have hcont_f : ContinuousOn f (Set.uIcc (k : ℝ) ((k : ℝ) + 1)) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht
      exact (hdiff_at t ht.1).continuousAt.continuousWithinAt
    have hcont_w : ContinuousOn (fun t : ℝ ↦ weylChar h (f t))
        (Set.uIcc (k : ℝ) ((k : ℝ) + 1)) := by
      simp_rw [weylChar_def]
      exact Complex.continuous_exp.comp_continuousOn
        (continuous_const.continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn hcont_f))
    have hderiv_int_c : IntervalIntegrable (fun t : ℝ ↦ ((deriv f t : ℝ) : ℂ))
        volume (k : ℝ) ((k : ℝ) + 1) :=
      ⟨Complex.ofRealCLM.integrable_comp hderiv_int.1,
        Complex.ofRealCLM.integrable_comp hderiv_int.2⟩
    simpa [mul_comm] using hderiv_int_c.continuousOn_mul hcont_w
  have hftc : ∫ t in (k : ℝ)..((k : ℝ) + 1), weylChar h (f t) * ((deriv f t : ℝ) : ℂ) =
      (1 / c) * (weylChar h (f ((k + 1 : ℕ) : ℝ)) - weylChar h (f (k : ℝ))) := by
    have hderiv_exp : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
        HasDerivAt (fun s : ℝ ↦ (1 / c) * weylChar h (f s))
          (weylChar h (f t) * ((deriv f t : ℝ) : ℂ)) t := by
      intro t ht; rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at ht
      have hof : HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t :=
        (hdiff_at t ht.1).hasDerivAt.ofReal_comp
      have h1 : HasDerivAt (fun s : ℝ ↦ c * (f s : ℂ)) (c * ((deriv f t : ℝ) : ℂ)) t :=
        hof.const_mul c
      have hexp0 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (f s : ℂ)))
          (Complex.exp (c * (f t : ℂ)) * (c * ((deriv f t : ℝ) : ℂ))) t :=
        h1.cexp
      have hexp : HasDerivAt (fun s : ℝ ↦ weylChar h (f s))
          (weylChar h (f t) * (c * ((deriv f t : ℝ) : ℂ))) t := by
        have hfn : (fun s : ℝ ↦ weylChar h (f s)) = fun s : ℝ ↦ Complex.exp (c * (f s : ℂ)) := by
          ext s; simp [weylChar_def, c, mul_assoc]
        have hval : weylChar h (f t) * (c * ((deriv f t : ℝ) : ℂ)) =
            Complex.exp (c * (f t : ℂ)) * (c * ((deriv f t : ℝ) : ℂ)) := by
          simp [weylChar_def, c, mul_assoc]
        rwa [hfn, hval]
      convert hexp.const_mul (1 / c) using 1; field_simp [hc_ne]
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_exp hint_prod
    simpa [one_div, mul_sub] using hsub
  have hdk_ne : ((deriv f (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne0 (k : ℝ) hxk_le)
  have hid : weylChar h (f (k : ℝ)) -
      (1 / (c * ((deriv f (k : ℝ) : ℝ) : ℂ))) *
        (weylChar h (f ((k + 1 : ℕ) : ℝ)) - weylChar h (f (k : ℝ))) =
      (1 / ((deriv f (k : ℝ) : ℝ) : ℂ)) *
        ∫ t in (k : ℝ)..((k : ℝ) + 1),
          (weylChar h (f (k : ℝ)) * ((deriv f (k : ℝ) : ℝ) : ℂ) -
            weylChar h (f t) * ((deriv f t : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_prod,
      intervalIntegral.integral_const, add_sub_cancel_left, one_smul, hftc]
    field_simp [hc_ne, hdk_ne]
  rw [hid, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs]
  have hint_bound : ‖∫ t in (k : ℝ)..((k : ℝ) + 1),
      (weylChar h (f (k : ℝ)) * ((deriv f (k : ℝ) : ℝ) : ℂ) -
        weylChar h (f t) * ((deriv f t : ℝ) : ℂ))‖ ≤
      ‖c‖ * |deriv f (k : ℝ)| ^ 2 + (|deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)|) := by
    have hpt : ∀ t ∈ Set.uIoc (k : ℝ) ((k : ℝ) + 1),
        ‖weylChar h (f (k : ℝ)) * ((deriv f (k : ℝ) : ℝ) : ℂ) -
          weylChar h (f t) * ((deriv f t : ℝ) : ℂ)‖ ≤
        ‖c‖ * |deriv f (k : ℝ)| ^ 2 + (|deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)|) := by
      intro t ht; rw [Set.uIoc_of_le (by linarith), Set.mem_Ioc] at ht
      have hmvt : |f t - f (k : ℝ)| ≤ |deriv f (k : ℝ)| := by
        have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu ↦ by
            rw [Set.uIcc_of_le ht.1.le, Set.mem_Icc] at hu
            exact (hdiff_at u hu.1).hasDerivAt.hasDerivWithinAt)
          (fun u hu ↦ by
            rw [Set.uIcc_of_le ht.1.le, Set.mem_Icc] at hu; rw [Real.norm_eq_abs]
            have hxu : x₀ ≤ u := by linarith [hu.1]
            exact habs_anti hxk_le hxu hu.1)
          (convex_uIcc (k : ℝ) t) Set.right_mem_uIcc Set.left_mem_uIcc
        dsimp only at hle
        rw [norm_sub_rev (f (k : ℝ)) (f t), Real.norm_eq_abs (f t - f (k : ℝ)),
          norm_sub_rev (k : ℝ) t, Real.norm_eq_abs (t - (k : ℝ)),
          abs_of_nonneg (sub_nonneg.mpr ht.1.le)] at hle
        exact hle.trans (mul_le_of_le_one_right (abs_nonneg _) (by linarith [ht.2]))
      have hterm1 : ‖(weylChar h (f (k : ℝ)) - weylChar h (f t)) * ((deriv f (k : ℝ) : ℝ) : ℂ)‖ ≤
          ‖c‖ * |deriv f (k : ℝ)| ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hchar_le : ‖weylChar h (f (k : ℝ)) - weylChar h (f t)‖ ≤
            ‖c‖ * |deriv f (k : ℝ)| := by
          have h1 := norm_weylChar_sub_le h (f (k : ℝ)) (f t)
          rw [← hc_norm, abs_sub_comm] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hmvt (norm_nonneg c))
        nlinarith [abs_nonneg (deriv f (k : ℝ))]
      have hdiff_deriv : |deriv f (k : ℝ) - deriv f t| ≤
          |deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)| := by
        have hxt : x₀ ≤ t := by linarith [ht.1]
        have habs_t : |deriv f ((k + 1 : ℕ) : ℝ)| ≤ |deriv f t| :=
          habs_anti hxt hxk1 (by push_cast; exact ht.2)
        rcases hsign with hpos | hneg
        · have h1 := hpos (k : ℝ) hxk_le; have h2 := hpos t hxt
          have hma := habs_anti hxk_le hxt ht.1.le
          dsimp only at hma
          rw [abs_of_pos h1, abs_of_pos h2] at hma
          rw [abs_of_pos h2] at habs_t
          rw [abs_of_nonneg (sub_nonneg.mpr hma), abs_of_pos h1]; linarith
        · have h1 := hneg (k : ℝ) hxk_le; have h2 := hneg t hxt
          have hma := habs_anti hxk_le hxt ht.1.le
          dsimp only at hma
          rw [abs_of_neg h1, abs_of_neg h2] at hma
          rw [abs_of_neg h2] at habs_t
          rw [abs_of_nonpos (by linarith), abs_of_neg h1]; linarith
      have hterm2 : ‖weylChar h (f t) * (((deriv f (k : ℝ) : ℝ) : ℂ) - ((deriv f t : ℝ) : ℂ))‖ ≤
          |deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)| := by
        rw [norm_mul, norm_weylChar, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]; exact hdiff_deriv
      have hdecomp : weylChar h (f (k : ℝ)) * ((deriv f (k : ℝ) : ℝ) : ℂ) -
          weylChar h (f t) * ((deriv f t : ℝ) : ℂ) =
          (weylChar h (f (k : ℝ)) - weylChar h (f t)) * ((deriv f (k : ℝ) : ℝ) : ℂ) +
            weylChar h (f t) * (((deriv f (k : ℝ) : ℝ) : ℂ) - ((deriv f t : ℝ) : ℂ)) := by ring
      rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hlen : |((k : ℝ) + 1) - (k : ℝ)| = 1 := by rw [add_sub_cancel_left, abs_one]
    simpa [hlen] using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have habs_pos : 0 < |deriv f (k : ℝ)| := abs_pos.mpr (hne0 (k : ℝ) hxk_le)
  calc (1 / |deriv f (k : ℝ)|) * _
    _ ≤ (1 / |deriv f (k : ℝ)|) *
          (‖c‖ * |deriv f (k : ℝ)| ^ 2 + (|deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)|)) := by
        gcongr
    _ = ‖c‖ * |deriv f (k : ℝ)| +
          (|deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)|) / |deriv f (k : ℝ)| := by
        field_simp [habs_pos.ne']

private lemma fejer_telescope_bound {f : ℝ → ℝ} {x₀ : ℝ}
    (hne0 : ∀ x ≥ x₀, deriv f x ≠ 0)
    (habs_anti : AntitoneOn (fun x : ℝ ↦ |deriv f x|) (Set.Ici x₀))
    (hsign : (∀ x ≥ x₀, 0 < deriv f x) ∨ (∀ x ≥ x₀, deriv f x < 0))
    {h : ℤ} (hh : h ≠ 0) {K N : ℕ} (hK : 1 ≤ K) (hx₀K : x₀ ≤ (K : ℝ)) (hKN : K ≤ N) :
    let c : ℂ := 2 * Real.pi * Complex.I * (h : ℝ)
    let d : ℕ → ℂ := fun k ↦ 1 / (c * ((deriv f (k : ℝ) : ℝ) : ℂ))
    let E : ℕ → ℂ := fun k ↦ weylChar h (f (k : ℝ))
    ‖∑ k ∈ Finset.Icc K N, d k * (E (k + 1) - E k)‖ ≤ (3 / ‖c‖) / |deriv f (N : ℝ)| := by
  intro c d E
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hh))
  have hx₀N : x₀ ≤ (N : ℝ) := le_trans hx₀K (Nat.cast_le.mpr hKN)
  have habs_N_pos : 0 < |deriv f (N : ℝ)| := abs_pos.mpr (hne0 (N : ℝ) hx₀N)
  have hK_le_N : |deriv f (N : ℝ)| ≤ |deriv f (K : ℝ)| :=
    habs_anti hx₀K hx₀N (Nat.cast_le.mpr hKN)
  have hdiff_d : ∀ k : ℕ, K ≤ k →
      ‖d k - d (k + 1)‖ =
        (1 / ‖c‖) * (1 / |deriv f ((k + 1 : ℕ) : ℝ)| - 1 / |deriv f (k : ℝ)|) := by
    intro k hk
    have hxk : x₀ ≤ (k : ℝ) := le_trans hx₀K (Nat.cast_le.mpr hk)
    have hxk1 : x₀ ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hd1 : ((deriv f (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne0 (k : ℝ) hxk)
    have hd2 : ((deriv f ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hne0 ((k + 1 : ℕ) : ℝ) hxk1)
    have hfac : d k - d (k + 1) =
        (1 / c) * ((1 / ((deriv f (k : ℝ) : ℝ) : ℂ)) -
          (1 / ((deriv f ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ))) := by
      dsimp [d]; field_simp [hc_ne, hd1, hd2]
    rw [hfac, norm_mul, norm_div, norm_one]; congr 1
    have hreal : (1 / ((deriv f (k : ℝ) : ℝ) : ℂ)) -
        (1 / ((deriv f ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) =
        ((1 / deriv f (k : ℝ) - 1 / deriv f ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have habs_le : |deriv f ((k + 1 : ℕ) : ℝ)| ≤ |deriv f (k : ℝ)| :=
      habs_anti hxk hxk1 (by push_cast; linarith)
    rcases hsign with hpos | hneg
    · have hp1 := hpos (k : ℝ) hxk; have hp2 := hpos ((k + 1 : ℕ) : ℝ) hxk1
      rw [abs_of_pos hp1, abs_of_pos hp2]
      rw [abs_of_pos hp1, abs_of_pos hp2] at habs_le
      rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hp2 habs_le))]; ring
    · have hn1 := hneg (k : ℝ) hxk; have hn2 := hneg ((k + 1 : ℕ) : ℝ) hxk1
      have h1 : 1 / deriv f (k : ℝ) = -(1 / |deriv f (k : ℝ)|) := by rw [abs_of_neg hn1]; ring
      have h2 : 1 / deriv f ((k + 1 : ℕ) : ℝ) = -(1 / |deriv f ((k + 1 : ℕ) : ℝ)|) := by
        rw [abs_of_neg hn2]; ring
      rw [h1, h2]
      have hdeq : -(1 / |deriv f (k : ℝ)|) - -(1 / |deriv f ((k + 1 : ℕ) : ℝ)|) =
          1 / |deriv f ((k + 1 : ℕ) : ℝ)| - 1 / |deriv f (k : ℝ)| := by ring
      rw [hdeq, abs_of_nonneg
        (sub_nonneg.mpr (one_div_le_one_div_of_le (abs_pos.mpr (hne0 _ hxk1)) habs_le))]
  have hsum_d : ∑ k ∈ Finset.Icc K (N - 1), ‖(d k - d (k + 1)) * E (k + 1)‖ ≤
      (1 / ‖c‖) / |deriv f (N : ℝ)| := by
    have hterm_eq : ∀ k ∈ Finset.Icc K (N - 1),
        ‖(d k - d (k + 1)) * E (k + 1)‖ =
          (1 / ‖c‖) * (1 / |deriv f ((k + 1 : ℕ) : ℝ)| - 1 / |deriv f (k : ℝ)|) := by
      intro k hk; rw [Finset.mem_Icc] at hk
      rw [norm_mul, norm_weylChar, mul_one, hdiff_d k hk.1]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
    by_cases hKeqN : K = N
    · subst hKeqN
      rw [Finset.Icc_eq_empty_of_lt (Nat.sub_lt hK zero_lt_one), Finset.sum_empty, mul_zero]
      positivity
    · have htel :=
        sum_Icc_sub_succ (fun k ↦ 1 / |deriv f (k : ℝ)|) (K := K) (N := N - 1) (by omega)
      have hN1 : N - 1 + 1 = N := by omega
      rw [hN1] at htel
      rw [htel]
      have hposK : 0 ≤ 1 / |deriv f (K : ℝ)| := by positivity
      calc (1 / ‖c‖) * (1 / |deriv f (N : ℝ)| - 1 / |deriv f (K : ℝ)|)
        _ ≤ (1 / ‖c‖) * (1 / |deriv f (N : ℝ)|) := by gcongr; linarith
        _ = (1 / ‖c‖) / |deriv f (N : ℝ)| := by ring
  have hdN : ‖d N * E (N + 1)‖ = (1 / ‖c‖) / |deriv f (N : ℝ)| := by
    dsimp [d, E]; rw [norm_mul, norm_weylChar, mul_one, norm_div, norm_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]; ring
  have hdK : ‖d K * E K‖ ≤ (1 / ‖c‖) / |deriv f (N : ℝ)| := by
    dsimp [d, E]; rw [norm_mul, norm_weylChar, mul_one, norm_div, norm_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc 1 / (‖c‖ * |deriv f (K : ℝ)|) ≤ 1 / (‖c‖ * |deriv f (N : ℝ)|) := by gcongr
      _ = (1 / ‖c‖) / |deriv f (N : ℝ)| := by ring
  rw [abel_sum_Icc d E hK hKN]
  have htri := (norm_add_le (d N * E (N + 1) - d K * E K)
    (∑ k ∈ Finset.Icc K (N - 1), (d k - d (k + 1)) * E (k + 1))).trans
    (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
  linarith [show ((1 / ‖c‖) / |deriv f (N : ℝ)| + (1 / ‖c‖) / |deriv f (N : ℝ)|) +
    (1 / ‖c‖) / |deriv f (N : ℝ)| = (3 / ‖c‖) / |deriv f (N : ℝ)| by ring]

/-- **Fejér's theorem (Weyl exponential sum form)** (Kuipers–Niederreiter, Ch. 1, Theorem 2.5):
if `f : ℝ → ℝ` is differentiable on `[x₀, ∞)`, `deriv f` tends monotonically to `0` as `x → ∞`,
and `x |deriv f x| → ∞`, then `k ↦ f(k)` satisfies the Weyl exponential sum condition. -/
theorem weyl_of_deriv_tendsto_zero {f : ℝ → ℝ} {x₀ : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici x₀))
    (hf_mono : MonotoneOn (deriv f) (Set.Ici x₀) ∨ AntitoneOn (deriv f) (Set.Ici x₀))
    (hf_tendsto : Filter.Tendsto (deriv f) Filter.atTop (nhds 0))
    (hf_mul_tendsto : Filter.Tendsto (fun x : ℝ ↦ x * |deriv f x|) Filter.atTop Filter.atTop) :
    HasWeylLimit (fun k : ℕ ↦ f (k : ℝ)) := by
  obtain ⟨hne0, habs_anti, hsign⟩ := deriv_sign_and_antitone_abs hf_mono hf_tendsto hf_mul_tendsto
  intro h hh
  let c : ℂ := 2 * Real.pi * Complex.I * (h : ℝ)
  let K : ℕ := max 1 (Nat.ceil (max x₀ 0) + 1)
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hx₀K : x₀ + 1 ≤ (K : ℝ) := by
    have h1 : (Nat.ceil (max x₀ 0) : ℝ) + 1 ≤ (K : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (max x₀ 0) + 1)
    linarith [le_max_left x₀ 0, Nat.le_ceil (max x₀ 0)]
  let d : ℕ → ℂ := fun k ↦ 1 / (c * ((deriv f (k : ℝ) : ℝ) : ℂ))
  let E : ℕ → ℂ := fun k ↦ weylChar h (f (k : ℝ))
  have hnorm_tendsto : Filter.Tendsto (fun k : ℕ ↦ |deriv f (k : ℝ)|) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using hf_tendsto.norm.comp tendsto_natCast_atTop_atTop
  have hcesaro := (cesaro_tendsto_zero (fun k : ℕ ↦ abs_nonneg (deriv f (k : ℝ)))
    hnorm_tendsto K).const_mul ‖c‖
  rw [mul_zero] at hcesaro
  have hrhs_tendsto : Filter.Tendsto
      (fun N : ℕ ↦ (K : ℝ) / (N : ℝ) +
        (3 / ‖c‖ + |deriv f (K : ℝ)|) / ((N : ℝ) * |deriv f (N : ℝ)|) +
        ‖c‖ * ((1 / (N : ℝ)) * ∑ k ∈ Finset.Icc K N, |deriv f (k : ℝ)|))
      Filter.atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      (tendsto_const_nhds.div_atTop (hf_mul_tendsto.comp tendsto_natCast_atTop_atTop))).add hcesaro
  refine squeeze_zero_norm' ?_ hrhs_tendsto
  filter_upwards [Filter.eventually_ge_atTop K] with N hKN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have habs_N_pos : 0 < |deriv f (N : ℝ)| :=
    abs_pos.mpr (hne0 (N : ℝ) (by linarith [show (K : ℝ) ≤ (N : ℝ) from Nat.cast_le.mpr hKN]))
  have hsplit_N : Finset.Icc 1 N = Finset.Icc 1 (K - 1) ∪ Finset.Icc K N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_N : Disjoint (Finset.Icc 1 (K - 1)) (Finset.Icc K N) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
  have hhead_le : ‖∑ k ∈ Finset.Icc 1 (K - 1), E k‖ ≤ (K : ℝ) := by
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_weylChar h _).le)).trans ?_
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; exact_mod_cast Nat.sub_le K 1
  have herr_tel : ∑ k ∈ Finset.Icc K N,
      (|deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)|) / |deriv f (k : ℝ)| ≤
      |deriv f (K : ℝ)| / |deriv f (N : ℝ)| := by
    have h1 : ∑ k ∈ Finset.Icc K N,
        (|deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)|) / |deriv f (k : ℝ)| ≤
        ∑ k ∈ Finset.Icc K N,
          (|deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)|) / |deriv f (N : ℝ)| := by
      refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
      have hxk : x₀ ≤ (k : ℝ) := by linarith [show (K : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr hk.1]
      have hxk1 : x₀ ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hxN : x₀ ≤ (N : ℝ) := by linarith [show (K : ℝ) ≤ (N : ℝ) from Nat.cast_le.mpr hKN]
      exact div_le_div_of_nonneg_left
        (sub_nonneg.mpr (habs_anti hxk hxk1 (by push_cast; linarith)))
        habs_N_pos (habs_anti hxk hxN (Nat.cast_le.mpr hk.2))
    rw [← Finset.sum_div] at h1
    have htel := sum_Icc_sub_succ (fun k ↦ |deriv f (k : ℝ)|) hKN
    have htel_rev : ∑ k ∈ Finset.Icc K N, (|deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)|) =
        |deriv f (K : ℝ)| - |deriv f ((N + 1 : ℕ) : ℝ)| := by
      simp only [Finset.sum_sub_distrib] at htel ⊢; linarith
    rw [htel_rev] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (by linarith [abs_nonneg (deriv f ((N + 1 : ℕ) : ℝ))]) habs_N_pos.le)
  have htail_le : ‖∑ k ∈ Finset.Icc K N, E k‖ ≤
      (3 / ‖c‖ + |deriv f (K : ℝ)|) / |deriv f (N : ℝ)| +
        ‖c‖ * ∑ k ∈ Finset.Icc K N, |deriv f (k : ℝ)| := by
    have hsplit_tel : ∑ k ∈ Finset.Icc K N, E k =
        (∑ k ∈ Finset.Icc K N, d k * (E (k + 1) - E k)) +
        ∑ k ∈ Finset.Icc K N, (E k - d k * (E (k + 1) - E k)) := by simp
    rw [hsplit_tel]
    have hsum_err : ‖∑ k ∈ Finset.Icc K N, (E k - d k * (E (k + 1) - E k))‖ ≤
        ‖c‖ * (∑ k ∈ Finset.Icc K N, |deriv f (k : ℝ)|) +
          |deriv f (K : ℝ)| / |deriv f (N : ℝ)| := by
      refine ((norm_sum_le _ _).trans
        (Finset.sum_le_sum
          (g := fun k : ℕ ↦
            ‖c‖ * |deriv f (k : ℝ)| +
              (|deriv f (k : ℝ)| - |deriv f ((k + 1 : ℕ) : ℝ)|) / |deriv f (k : ℝ)|)
          fun k hk ↦ ?_)).trans ?_
      · have hxk : x₀ < (k : ℝ) := by
          linarith [show (K : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1]
        exact fejer_step_bound hf_diff hf_mono hne0 habs_anti hsign hh hxk
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
    have htel := fejer_telescope_bound hne0 habs_anti hsign hh hK1 (by linarith) hKN
    have h1 := (norm_add_le _ _).trans (add_le_add htel hsum_err)
    have hdiv_eq : (3 / ‖c‖) / |deriv f (N : ℝ)| + |deriv f (K : ℝ)| / |deriv f (N : ℝ)| =
        (3 / ‖c‖ + |deriv f (K : ℝ)|) / |deriv f (N : ℝ)| := by ring
    linarith
  change ‖(1 / ((N : ℝ) : ℂ)) * ∑ k ∈ Finset.Icc 1 N, E k‖ ≤ _
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_natCast,
    hsplit_N, Finset.sum_union hdisj_N]
  have hsum_N := (norm_add_le _ _).trans (add_le_add hhead_le htail_le)
  calc (1 / (N : ℝ)) * ‖∑ k ∈ Finset.Icc 1 (K - 1), E k + ∑ k ∈ Finset.Icc K N, E k‖
    _ ≤ (1 / (N : ℝ)) * ((K : ℝ) + ((3 / ‖c‖ + |deriv f (K : ℝ)|) / |deriv f (N : ℝ)| +
          ‖c‖ * ∑ k ∈ Finset.Icc K N, |deriv f (k : ℝ)|)) := by gcongr
    _ = (K : ℝ) / (N : ℝ) +
          (3 / ‖c‖ + |deriv f (K : ℝ)|) / ((N : ℝ) * |deriv f (N : ℝ)|) +
          ‖c‖ * ((1 / (N : ℝ)) * ∑ k ∈ Finset.Icc K N, |deriv f (k : ℝ)|) := by
        field_simp [hNpos.ne', habs_N_pos.ne']
        ring

/-- **Fejér's theorem** (Kuipers–Niederreiter, Ch. 1, Theorem 2.5): if `f : ℝ → ℝ` is
differentiable on `[x₀, ∞)`, `deriv f` tends monotonically to `0` as `x → ∞`, and
`x |deriv f x| → ∞`, then the sequence `k ↦ f(k)` is uniformly distributed modulo one. -/
theorem isUDModOne_of_deriv_tendsto_zero {f : ℝ → ℝ} {x₀ : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici x₀))
    (hf_mono : MonotoneOn (deriv f) (Set.Ici x₀) ∨ AntitoneOn (deriv f) (Set.Ici x₀))
    (hf_tendsto : Filter.Tendsto (deriv f) Filter.atTop (nhds 0))
    (hf_mul_tendsto : Filter.Tendsto (fun x : ℝ ↦ x * |deriv f x|) Filter.atTop Filter.atTop) :
    IsUDModOne (fun k : ℕ ↦ f (k : ℝ)) :=
  isUDModOne_of_weyl (weyl_of_deriv_tendsto_zero hf_diff hf_mono hf_tendsto hf_mul_tendsto)

/-- **Kuipers–Niederreiter higher-derivative criterion** (Ch. 1, Theorem 3.5): if `l ≥ 1`, `f` is
`C^l` on `[x₀, ∞)`, `iteratedDeriv l f` tends monotonically to `0` as `x → ∞`, and
`x |iteratedDeriv l f x| → ∞`, then `{f(k)}_{k=1}^∞` is uniformly distributed modulo one. -/
theorem isUDModOne_of_iteratedDeriv {l : ℕ} (hl : 1 ≤ l) {f : ℝ → ℝ} {x₀ : ℝ}
    (hf_smooth : ContDiffOn ℝ l f (Set.Ici x₀))
    (hf_mono : MonotoneOn (iteratedDeriv l f) (Set.Ici x₀) ∨
      AntitoneOn (iteratedDeriv l f) (Set.Ici x₀))
    (hf_tendsto : Filter.Tendsto (iteratedDeriv l f) Filter.atTop (nhds 0))
    (hf_mul_tendsto : Filter.Tendsto (fun x : ℝ ↦ x * |iteratedDeriv l f x|)
      Filter.atTop Filter.atTop) :
    IsUDModOne (fun k : ℕ ↦ f (k : ℝ)) := by
  induction l generalizing f x₀ with
  | zero => omega
  | succ l ih =>
    by_cases hl0 : l = 0
    · subst hl0
      rw [iteratedDeriv_one] at hf_mono hf_tendsto hf_mul_tendsto
      exact isUDModOne_of_deriv_tendsto_zero (hf_smooth.differentiableOn (by norm_cast))
        hf_mono hf_tendsto hf_mul_tendsto
    · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      obtain ⟨_, habs_anti, hsign⟩ := deriv_sign_and_antitone_abs hf_mono hf_tendsto hf_mul_tendsto
      refine isUDModOne_of_diff fun m hm ↦ ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      let g : ℝ → ℝ := fun x ↦ f (x + (m : ℝ)) - f x
      let y₁ : ℝ := max x₀ (m : ℝ) + 1
      have hy₁_x₀ : x₀ < y₁ := by dsimp [y₁]; linarith [le_max_left x₀ (m : ℝ)]
      have hy₁_m : (m : ℝ) ≤ y₁ := by dsimp [y₁]; linarith [le_max_right x₀ (m : ℝ)]
      have hf_smooth_l : ContDiffOn ℝ l f (Set.Ici x₀) :=
        hf_smooth.of_le (Nat.cast_le.mpr (Nat.le_succ l))
      have hg_smooth : ContDiffOn ℝ l g (Set.Ici y₁) :=
        (hf_smooth_l.comp (contDiff_id.add contDiff_const).contDiffOn fun x hx ↦ by
          rw [Set.mem_Ici] at hx ⊢; dsimp; linarith).sub
          (hf_smooth_l.mono (Set.Ici_subset_Ici.mpr hy₁_x₀.le))
      have hiter_g : ∀ x : ℝ, y₁ ≤ x →
          iteratedDeriv l g x = ∫ s in (0 : ℝ)..(m : ℝ), iteratedDeriv (l + 1) f (x + s) := by
        intro x hx
        have hcont_x : ContDiffAt ℝ (l + 1) f x := hf_smooth.contDiffAt (Ici_mem_nhds (by linarith))
        have hcont_xm : ContDiffAt ℝ (l + 1) f (x + (m : ℝ)) :=
          hf_smooth.contDiffAt (Ici_mem_nhds (by linarith))
        have h1 : ContDiffAt ℝ l (fun y : ℝ ↦ f (y + (m : ℝ))) x :=
          (hcont_xm.of_le (Nat.cast_le.mpr (Nat.le_succ l))).comp x
            (contDiffAt_id.add contDiffAt_const)
        have h2 : ContDiffAt ℝ l f x := hcont_x.of_le (Nat.cast_le.mpr (Nat.le_succ l))
        change iteratedDeriv l ((fun y : ℝ ↦ f (y + (m : ℝ))) - f) x = _
        rw [iteratedDeriv_sub h1 h2, iteratedDeriv_comp_add_const]
        have hderiv_iter : ∀ u ∈ Set.uIcc x (x + (m : ℝ)),
            HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l + 1) f u) u := fun u hu ↦ by
          rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hu
          have hcu : ContDiffAt ℝ (l + 1) f u :=
            hf_smooth.contDiffAt (Ici_mem_nhds (by linarith [hu.1]))
          rw [← contDiffWithinAt_univ] at hcu
          rw [iteratedDeriv_succ]
          have hdiff_l : DifferentiableAt ℝ (iteratedDeriv l f) u := by
            simpa [iteratedDerivWithin_univ, differentiableWithinAt_univ] using
              hcu.differentiableWithinAt_iteratedDerivWithin
                (Nat.cast_lt.mpr (Nat.lt_succ_self l)) (by simp)
          exact hdiff_l.hasDerivAt
        have hint_iter : IntervalIntegrable (iteratedDeriv (l + 1) f) volume x (x + (m : ℝ)) := by
          rcases hf_mono with hmon | hant
          · exact (hmon.mono fun u hu ↦ by
              rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hu
              change x₀ ≤ u; linarith [hu.1]).intervalIntegrable
          · exact (hant.mono fun u hu ↦ by
              rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hu
              change x₀ ≤ u; linarith [hu.1]).intervalIntegrable
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_iter hint_iter]
        simp
      have hint_s : ∀ x : ℝ, y₁ ≤ x →
          IntervalIntegrable (fun s : ℝ ↦ iteratedDeriv (l + 1) f (x + s)) volume 0 (m : ℝ) := by
        intro x hx
        rcases hf_mono with hmon | hant
        · refine MonotoneOn.intervalIntegrable fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ ?_
          rw [Set.uIcc_of_le hm_pos.le, Set.mem_Icc] at hs₁ hs₂
          have hxs₁ : x + s₁ ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs₁.1]
          have hxs₂ : x + s₂ ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs₂.1]
          exact hmon hxs₁ hxs₂ (by linarith)
        · refine AntitoneOn.intervalIntegrable fun s₁ hs₁ s₂ hs₂ hs₁₂ ↦ ?_
          rw [Set.uIcc_of_le hm_pos.le, Set.mem_Icc] at hs₁ hs₂
          have hxs₁ : x + s₁ ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs₁.1]
          have hxs₂ : x + s₂ ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs₂.1]
          exact hant hxs₁ hxs₂ (by linarith)
      have hg_mono : MonotoneOn (iteratedDeriv l g) (Set.Ici y₁) ∨
          AntitoneOn (iteratedDeriv l g) (Set.Ici y₁) := by
        rcases hf_mono with hmon | hant
        · refine Or.inl fun x hx y hy hxy ↦ ?_
          have hx' : y₁ ≤ x := hx; have hy' : y₁ ≤ y := hy
          rw [hiter_g x hx', hiter_g y hy']
          exact intervalIntegral.integral_mono_on hm_pos.le (hint_s x hx') (hint_s y hy')
            fun s hs ↦ by
              rw [Set.mem_Icc] at hs
              have hxs : x + s ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs.1]
              have hys : y + s ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs.1]
              exact hmon hxs hys (by linarith)
        · refine Or.inr fun x hx y hy hxy ↦ ?_
          have hx' : y₁ ≤ x := hx; have hy' : y₁ ≤ y := hy
          rw [hiter_g x hx', hiter_g y hy']
          exact intervalIntegral.integral_mono_on hm_pos.le (hint_s y hy') (hint_s x hx')
            fun s hs ↦ by
              rw [Set.mem_Icc] at hs
              have hxs : x + s ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs.1]
              have hys : y + s ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs.1]
              exact hant hxs hys (by linarith)
      have hg_tendsto : Filter.Tendsto (iteratedDeriv l g) Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using hf_tendsto.norm.const_mul (m : ℝ))
        filter_upwards [Filter.eventually_ge_atTop y₁] with x hx
        rw [hiter_g x hx, Real.norm_eq_abs]
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s : ℝ ↦ iteratedDeriv (l + 1) f (x + s))
          (C := |iteratedDeriv (l + 1) f x|) (fun s hs ↦ by
            rw [Set.uIoc_of_le hm_pos.le, Set.mem_Ioc] at hs; rw [Real.norm_eq_abs]
            have hx_mem : x ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith
            have hxs_mem : x + s ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs.1]
            exact habs_anti hx_mem hxs_mem (by linarith [hs.1]))
        rw [sub_zero, abs_of_pos hm_pos, Real.norm_eq_abs, mul_comm] at hbound; exact hbound
      have hg_mul_tendsto : Filter.Tendsto
          (fun x : ℝ ↦ x * |iteratedDeriv l g x|) Filter.atTop Filter.atTop := by
        refine Filter.tendsto_atTop_mono' Filter.atTop ?_
          (Filter.Tendsto.const_mul_atTop (r := (1 / 2 : ℝ)) (by norm_num)
            (hf_mul_tendsto.comp
              (tendsto_id.atTop_add (tendsto_const_nhds (x := (m : ℝ))))))
        filter_upwards [Filter.eventually_ge_atTop y₁] with x hx
        rw [hiter_g x hx]
        have habs_int : (m : ℝ) * |iteratedDeriv (l + 1) f (x + (m : ℝ))| ≤
            |∫ s in (0 : ℝ)..(m : ℝ), iteratedDeriv (l + 1) f (x + s)| := by
          have hxm_mem : x + (m : ℝ) ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith
          rcases hsign with hpos | hneg
          · rw [abs_of_nonneg (intervalIntegral.integral_nonneg hm_pos.le fun s hs ↦ by
                rw [Set.mem_Icc] at hs
                exact (hpos (x + s) (by linarith [hs.1])).le),
              abs_of_pos (hpos (x + (m : ℝ)) (by linarith))]
            have hconst : ∫ _s in (0 : ℝ)..(m : ℝ), iteratedDeriv (l + 1) f (x + (m : ℝ)) =
                (m : ℝ) * iteratedDeriv (l + 1) f (x + (m : ℝ)) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            rw [← hconst]
            refine intervalIntegral.integral_mono_on hm_pos.le intervalIntegrable_const
              (hint_s x hx) fun s hs ↦ ?_
            rw [Set.mem_Icc] at hs
            have hxs_mem : x + s ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs.1]
            have hle_abs := habs_anti hxs_mem hxm_mem (by linarith [hs.2])
            dsimp only at hle_abs
            rwa [abs_of_pos (hpos (x + (m : ℝ)) (by linarith)),
              abs_of_pos (hpos (x + s) (by linarith [hs.1]))] at hle_abs
          · have hneg_int : ∫ s in (0 : ℝ)..(m : ℝ), iteratedDeriv (l + 1) f (x + s) ≤ 0 := by
              have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..(m : ℝ), -iteratedDeriv (l + 1) f (x + s) :=
                intervalIntegral.integral_nonneg hm_pos.le fun s hs ↦ by
                  rw [Set.mem_Icc] at hs
                  linarith [(hneg (x + s) (by linarith [hs.1])).le]
              rw [intervalIntegral.integral_neg] at hnonneg
              linarith
            rw [abs_of_nonpos hneg_int,
              abs_of_neg (hneg (x + (m : ℝ)) (by linarith))]
            have hconst : ∫ _s in (0 : ℝ)..(m : ℝ), (-iteratedDeriv (l + 1) f (x + (m : ℝ))) =
                (m : ℝ) * -iteratedDeriv (l + 1) f (x + (m : ℝ)) := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
            rw [← hconst, ← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_mono_on hm_pos.le intervalIntegrable_const
              (hint_s x hx).neg fun s hs ↦ ?_
            rw [Set.mem_Icc] at hs
            have hxs_mem : x + s ∈ Set.Ici x₀ := by rw [Set.mem_Ici]; linarith [hs.1]
            have hle_abs := habs_anti hxs_mem hxm_mem (by linarith [hs.2])
            dsimp only at hle_abs
            rw [abs_of_neg (hneg (x + (m : ℝ)) (by linarith)),
              abs_of_neg (hneg (x + s) (by linarith [hs.1]))] at hle_abs
            exact hle_abs
        have hx_pos : 0 < x := lt_of_lt_of_le hm_pos (le_trans hy₁_m hx)
        have hxm_le : x + (m : ℝ) ≤ 2 * x := by linarith [le_trans hy₁_m hx]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        calc (1 / 2 : ℝ) * ((x + (m : ℝ)) * |iteratedDeriv (l + 1) f (x + (m : ℝ))|)
          _ ≤ (1 / 2 : ℝ) * ((2 * x) * ((m : ℝ) * |iteratedDeriv (l + 1) f (x + (m : ℝ))|)) := by
              gcongr
              nlinarith [abs_nonneg (iteratedDeriv (l + 1) f (x + (m : ℝ)))]
          _ = x * ((m : ℝ) * |iteratedDeriv (l + 1) f (x + (m : ℝ))|) := by ring
          _ ≤ x * |∫ s in (0 : ℝ)..(m : ℝ), iteratedDeriv (l + 1) f (x + s)| := by gcongr
      have heq_seq : (fun k : ℕ ↦ f ((k + m : ℕ) : ℝ) - f (k : ℝ)) = (fun k : ℕ ↦ g (k : ℝ)) := by
        ext k; dsimp [g]; push_cast; rfl
      rw [heq_seq]
      exact ih hl1 hg_smooth hg_mono hg_tendsto hg_mul_tendsto

/-! ### Continuous uniform distribution criterion (Kuipers–Niederreiter, Ch. 1, Theorem 9.6) -/

private lemma integrableOn_Ioc_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) (Set.Ioc (0 : ℝ) 1)) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, g i t) (Set.Ioc (0 : ℝ) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_eq : (fun t ↦ ∑ i ∈ insert a s, g i t) = fun t ↦ g a t + ∑ i ∈ s, g i t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum_eq]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_Ioc_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, IntegrableOn (g i) (Set.Ioc (0 : ℝ) 1)) :
    (∫ t in Set.Ioc (0 : ℝ) 1, ∑ i ∈ s, g i t) =
      ∑ i ∈ s, ∫ t in Set.Ioc (0 : ℝ) 1, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum_eq : (fun t ↦ ∑ i ∈ insert a s, g i t) = fun t ↦ g a t + ∑ i ∈ s, g i t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum_eq, MeasureTheory.integral_add (hg a (Finset.mem_insert_self a s))
      (integrableOn_Ioc_finset_sum s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **Kuipers–Niederreiter continuous uniform distribution criterion** (Ch. 1, Theorem 9.6): if
`f : ℝ → ℝ` is measurable, `{f(k + t)}_{k=1}^∞` is uniformly distributed modulo one for almost
every `t ∈ [0, 1)`, and `{f(k t)}_{k=1}^∞` is uniformly distributed modulo one for almost every
`t ∈ [0, 1)`, then `f` is continuously uniformly distributed modulo one. -/
theorem isCUDModOne_of_ae_shift_and_dilate {f : ℝ → ℝ} (hf_meas : Measurable f)
    (h_shift : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)),
      IsUDModOne (fun k : ℕ ↦ f ((k : ℝ) + t)))
    (_h_dilate : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)),
      IsUDModOne (fun k : ℕ ↦ f ((k : ℝ) * t))) :
    IsCUDModOne f := by
  refine isCUDModOne_of_weyl hf_meas fun h hh ↦ ?_
  have hint_char : ∀ (a b c : ℝ),
      IntervalIntegrable (fun t : ℝ ↦ weylChar h (f (c + t))) volume a b := by
    intro a b c
    have hm : Measurable (fun t : ℝ ↦ weylChar h (f (c + t))) := by
      simp_rw [weylChar_def]; fun_prop
    have hfin1 : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure (volume.restrict (Set.Ioc b a)) := ⟨by simp⟩
    exact ⟨Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
      (ae_of_all _ fun t ↦ (norm_weylChar h _).le),
      Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
      (ae_of_all _ fun t ↦ (norm_weylChar h _).le)⟩
  let F : ℕ → ℝ → ℂ := fun N t ↦
    (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, weylChar h (f (((k - 1 : ℕ) : ℝ) + t))
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N)
      (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) := fun N ↦
    (by dsimp [F]; simp_rw [weylChar_def]; fun_prop : Measurable (F N)).aestronglyMeasurable
  have hF_bound : ∀ N : ℕ, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)),
      ‖F N t‖ ≤ (1 : ℝ) := by
    intro N; refine ae_of_all _ fun t ↦ ?_
    by_cases hN : N = 0
    · subst hN; simp [F]
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [F]
      rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
      calc (1 / (N : ℝ)) * ‖∑ k ∈ Finset.Icc 1 N, weylChar h (f (((k - 1 : ℕ) : ℝ) + t))‖
        _ ≤ (1 / (N : ℝ)) * ∑ _k ∈ Finset.Icc 1 N, (1 : ℝ) := by
            gcongr
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (norm_weylChar h _).le)
        _ = 1 := by simp [hNpos.ne']
  have hF_lim : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)),
      Filter.Tendsto (fun N : ℕ ↦ F N t) Filter.atTop (nhds 0) := by
    filter_upwards [h_shift] with t ht
    have hweyl := weyl_of_isUDModOne ht h hh
    rw [Metric.tendsto_atTop] at hweyl ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hweyl (ε / 2) (by positivity)
    refine ⟨max N₁ (Nat.ceil (4 / ε) + 1), fun N hN ↦ ?_⟩
    have hN_ge1 : 1 ≤ N := le_trans (le_trans (by omega) (le_max_right _ _)) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    let S₂ : ℂ := (1 / (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * ((f ((k : ℝ) + t) : ℝ) : ℂ))
    have hshift_diff : ‖F N t - S₂‖ ≤ 2 / (N : ℝ) := by
      have hreidx : ∑ k ∈ Finset.Icc 1 N, weylChar h (f (((k - 1 : ℕ) : ℝ) + t)) =
          ∑ m ∈ Finset.Icc 0 (N - 1), weylChar h (f ((m : ℝ) + t)) :=
        Finset.sum_nbij' (fun k ↦ k - 1) (fun m ↦ m + 1)
          (fun a ha ↦ by simp only [Finset.mem_Icc] at ha ⊢; omega)
          (fun a ha ↦ by simp only [Finset.mem_Icc] at ha ⊢; omega)
          (fun a ha ↦ by simp only [Finset.mem_Icc] at ha; omega)
          (fun _ _ ↦ by omega) (fun _ _ ↦ rfl)
      have hsplit0 : Finset.Icc 0 (N - 1) = insert 0 (Finset.Icc 1 (N - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplitN : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub_sum : F N t - S₂ =
          (1 / (N : ℝ)) * (weylChar h (f ((0 : ℝ) + t)) - weylChar h (f ((N : ℝ) + t))) := by
        dsimp [F, S₂]
        rw [hreidx, hsplit0, hsplitN, Finset.sum_insert (by simp),
          Finset.sum_insert (by simp; omega)]
        simp_rw [weylChar_def]; push_cast; ring
      rw [hsub_sum, norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_natCast]
      calc (1 / (N : ℝ)) * ‖weylChar h (f ((0 : ℝ) + t)) - weylChar h (f ((N : ℝ) + t))‖
        _ ≤ (1 / (N : ℝ)) * (‖weylChar h (f ((0 : ℝ) + t))‖ + ‖weylChar h (f ((N : ℝ) + t))‖) := by
            gcongr; exact norm_sub_le _ _
        _ = 2 / (N : ℝ) := by rw [norm_weylChar, norm_weylChar]; ring
    have h2N : 2 / (N : ℝ) < ε / 2 := by
      have h1 : 4 / ε < (N : ℝ) := lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hN))
      rw [div_lt_iff₀ hε] at h1; rw [div_lt_div_iff₀ hNpos (by norm_num)]; linarith
    have d : ‖S₂‖ < ε / 2 := by
      simpa [S₂, dist_zero_right] using hN₁ N (le_trans (le_max_left _ _) hN)
    have htri : ‖F N t‖ ≤ ‖F N t - S₂‖ + ‖S₂‖ := by simpa using norm_add_le (F N t - S₂) S₂
    rw [dist_zero_right]; change ‖F N t‖ < ε; linarith
  have hfin_Ico : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
    hF_meas (integrable_const (1 : ℝ)) hF_bound hF_lim
  simp only [integral_zero] at hdom
  have hdom_N : Filter.Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) * ∫ s in (0 : ℝ)..(N : ℝ), weylChar h (f s))
      Filter.atTop (nhds 0) := by
    have heq : ∀ᶠ N : ℕ in Filter.atTop,
        ∫ t in Set.Ico (0 : ℝ) 1, F N t =
          (1 / (N : ℝ)) * ∫ s in (0 : ℝ)..(N : ℝ), weylChar h (f s) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N _
      rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le zero_le_one]
      dsimp [F]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        setIntegral_Ioc_finset_sum _ _ (fun k _ ↦ (hint_char 0 1 ((k - 1 : ℕ) : ℝ)).1)]
      congr 1
      have hsplit_int : ∀ M : ℕ,
          ∫ s in (0 : ℝ)..(M : ℝ), weylChar h (f s) =
            ∑ k ∈ Finset.Icc 1 M,
              ∫ t in Set.Ioc (0 : ℝ) 1, weylChar h (f (((k - 1 : ℕ) : ℝ) + t)) := by
        intro M
        induction M with
        | zero => simp
        | succ M ihM =>
          have hadd : ∫ s in (0 : ℝ)..((M + 1 : ℕ) : ℝ), weylChar h (f s) =
              (∫ s in (0 : ℝ)..(M : ℝ), weylChar h (f s)) +
                ∫ s in (M : ℝ)..((M + 1 : ℕ) : ℝ), weylChar h (f s) :=
            (intervalIntegral.integral_add_adjacent_intervals
              (by simpa using hint_char 0 (M : ℝ) 0)
              (by simpa using hint_char (M : ℝ) ((M + 1 : ℕ) : ℝ) 0)).symm
          rw [hadd, ihM, Icc_insert_right (by omega), Finset.sum_insert (by simp), add_comm]
          congr 1
          rw [← intervalIntegral.integral_of_le zero_le_one]
          have := intervalIntegral.integral_comp_add_left (fun s : ℝ ↦ weylChar h (f s)) (M : ℝ)
            (a := (0 : ℝ)) (b := (1 : ℝ))
          push_cast; simpa [add_zero, add_comm] using this.symm
      exact (hsplit_int N).symm
    exact Filter.Tendsto.congr' heq hdom
  rw [Metric.tendsto_atTop] at hdom_N ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hdom_N (ε / 2) (by positivity)
  refine ⟨max ((max N₁ 1 : ℕ) : ℝ) (4 / ε + 1), fun T hT ↦ ?_⟩
  let N := ⌊T⌋₊
  have hT_ge1 : (1 : ℝ) ≤ T := by
    have : ((max N₁ 1 : ℕ) : ℝ) ≤ T := le_trans (le_max_left _ _) hT
    have : (1 : ℝ) ≤ ((max N₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right N₁ 1
    linarith
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hT_ge1)
  have hN_ge_N1 : N₁ ≤ N :=
    le_trans (le_max_left N₁ 1) (Nat.le_floor (le_trans (le_max_left _ _) hT))
  have hNT_le : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hT_lt_N1 : T < (N : ℝ) + 1 := Nat.lt_floor_add_one T
  have hT_pos : 0 < T := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit_T : ∫ s in (0 : ℝ)..T, weylChar h (f s) =
      (∫ s in (0 : ℝ)..(N : ℝ), weylChar h (f s)) + ∫ s in (N : ℝ)..T, weylChar h (f s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (by simpa using hint_char 0 (N : ℝ) 0) (by simpa using hint_char (N : ℝ) T 0)).symm
  have htail_T : ‖∫ s in (N : ℝ)..T, weylChar h (f s)‖ ≤ 1 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s _ ↦ (norm_weylChar h _).le : ∀ s ∈ Set.uIoc (N : ℝ) T, ‖weylChar h (f s)‖ ≤ 1)
    rw [abs_of_nonneg (sub_nonneg.mpr hNT_le)] at hle; linarith
  have hhead_N : ‖∫ s in (0 : ℝ)..(N : ℝ), weylChar h (f s)‖ ≤ (N : ℝ) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s _ ↦ (norm_weylChar h _).le : ∀ s ∈ Set.uIoc (0 : ℝ) (N : ℝ), ‖weylChar h (f s)‖ ≤ 1)
    rw [sub_zero, abs_of_pos hN_pos, one_mul] at hle; exact hle
  let lhs : ℂ := (1 / T) * ∫ s in (0 : ℝ)..T,
    Complex.exp (2 * Real.pi * Complex.I * (h : ℝ) * (f s : ℝ))
  let rhs : ℂ := (1 / (N : ℝ)) * ∫ s in (0 : ℝ)..(N : ℝ), weylChar h (f s)
  have happrox_T : ‖lhs - rhs‖ ≤ 2 / T := by
    have hlhs_w : lhs = (1 / T) * ∫ s in (0 : ℝ)..T, weylChar h (f s) := by
      dsimp [lhs]; simp_rw [weylChar_def]; push_cast; rfl
    rw [hlhs_w, hsplit_T, mul_add]
    have hrearr : ((1 / T) * ∫ s in (0 : ℝ)..(N : ℝ), weylChar h (f s)) +
        ((1 / T) * ∫ s in (N : ℝ)..T, weylChar h (f s)) - rhs =
        (((1 / T) - (1 / (N : ℝ)) : ℝ) : ℂ) * (∫ s in (0 : ℝ)..(N : ℝ), weylChar h (f s)) +
          (1 / T) * ∫ s in (N : ℝ)..T, weylChar h (f s) := by dsimp [rhs]; push_cast; ring
    rw [hrearr]
    have h1 : ‖(((1 / T) - (1 / (N : ℝ)) : ℝ) : ℂ) *
        (∫ s in (0 : ℝ)..(N : ℝ), weylChar h (f s))‖ ≤ 1 / T := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hN_pos hNT_le))]
      have habs : -(1 / T - 1 / (N : ℝ)) = (T - (N : ℝ)) / (T * (N : ℝ)) := by
        field_simp [hT_pos.ne', hN_pos.ne']; ring
      rw [habs]
      calc ((T - (N : ℝ)) / (T * (N : ℝ))) * ‖∫ s in (0 : ℝ)..(N : ℝ), weylChar h (f s)‖
        _ ≤ ((T - (N : ℝ)) / (T * (N : ℝ))) * (N : ℝ) := by gcongr
        _ = (T - (N : ℝ)) / T := by field_simp [hT_pos.ne', hN_pos.ne']
        _ ≤ 1 / T := by gcongr; linarith
    have h2 : ‖(1 / T) * ∫ s in (N : ℝ)..T, weylChar h (f s)‖ ≤ 1 / T := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT_pos]
      calc (1 / T) * ‖∫ s in (N : ℝ)..T, weylChar h (f s)‖ ≤ (1 / T) * 1 := by gcongr
        _ = 1 / T := mul_one _
    have htri := norm_add_le
      ((((1 / T) - (1 / (N : ℝ)) : ℝ) : ℂ) * (∫ s in (0 : ℝ)..(N : ℝ), weylChar h (f s)))
      ((1 / T) * ∫ s in (N : ℝ)..T, weylChar h (f s))
    linarith [show (1 / T) + (1 / T) = 2 / T by ring]
  have h2T : 2 / T < ε / 2 := by
    have h1 : 4 / ε < T := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hT)
    rw [div_lt_iff₀ hε] at h1; rw [div_lt_div_iff₀ hT_pos (by norm_num)]; linarith
  have d : ‖rhs‖ < ε / 2 := by simpa [rhs, dist_zero_right] using hN₁ N hN_ge_N1
  have htri : ‖lhs‖ ≤ ‖lhs - rhs‖ + ‖rhs‖ := by simpa using norm_add_le (lhs - rhs) rhs
  rw [dist_zero_right]; change ‖lhs‖ < ε; linarith

end

end Papers.arxiv_2610_17349
