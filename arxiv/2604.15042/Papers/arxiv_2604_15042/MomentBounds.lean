module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheuk Fung (Joshua) Lau, "On the number of
   prime factors of consecutive integers", arXiv:2604.15042 (v3),
   https://arxiv.org/abs/2604.15042, DOI: https://doi.org/10.1112/jlms.70761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2604_15042.Parameters
public import Papers.arxiv_2604_15042.SieveMeasure
public import Papers.arxiv_2604_15042.StirlingMoments

import PaperLib.Analysis.Calculus.GevreyBump.FourierDecay
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.EquivFin
import Papers.arxiv_2604_15042.CRTExpansion
import Papers.arxiv_2604_15042.SieveAsymptotics

/-!
# Medium- and Large-Prime High-Moment Estimates (`(5.7)`, `(5.8)`)

This module uses Lemma `\label{lem:stirling_second_kind}` from
`Papers.arxiv_2604_15042.StirlingMoments` and establishes the high-moment upper bounds under
`Papers.arxiv_2604_15042.sieveMeasure` for medium primes $w(x) < p \le R_k(x, A)$
(equation `(5.7)`) and large primes $R_k(x, A) < p \le T(x, A, k)$ (equation `(5.8)`).

## Main declarations

- `Papers.arxiv_2604_15042.eventually_moment_medium_primes_le`: $s_1$-th moment bound for
  medium primes $w < p \le R_k$ (equation `\eqref{eqn:moment_medium_primes}`, `(5.7)`).
- `Papers.arxiv_2604_15042.eventually_moment_large_primes_le`: $(2 s_2)$-th moment bound for
  centered large-prime indicators over $R_k < p \le T$ (equation `\eqref{eqn:moment_large_primes}`,
  `(5.8)`).
- `Papers.arxiv_2604_15042.stirling_second_kind_bounds`: re-exported via `public import` from
  `Papers.arxiv_2604_15042.StirlingMoments`.

## Source correspondence

- `main__1_.tex` (v3), Section 5:
  - Lemma `\label{lem:stirling_second_kind}`:
    `Papers.arxiv_2604_15042.stirling_second_kind_bounds` (in `StirlingMoments.lean`).
  - Lemma `\label{lem:moment_medium_large}`, equation `\eqref{eqn:moment_medium_primes}` (`(5.7)`):
    `Papers.arxiv_2604_15042.eventually_moment_medium_primes_le`.
  - Lemma `\label{lem:moment_medium_large}`, equation `\eqref{eqn:moment_large_primes}` (`(5.8)`):
    `Papers.arxiv_2604_15042.eventually_moment_large_primes_le`.
-/

public section

open Filter Finset MeasureTheory Real
open scoped BigOperators Topology

namespace Papers.arxiv_2604_15042

open Gevrey

/-! ### 1. Combinatorial and Sieve Integration Helpers -/

section Helpers

private lemma prod_primes_dvd_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (m : ℕ) :
    (∏ p ∈ P, p) ∣ m ↔ ∀ p ∈ P, p ∣ m := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have ha : a.Prime := hP a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp ↦
        (Nat.coprime_primes ha (hs p hp)).mpr fun h ↦ has (h ▸ hp)
    rw [Finset.prod_insert has]
    constructor
    · intro h q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact (dvd_mul_right q _).trans h
      · exact (ih hs).mp ((dvd_mul_left _ a).trans h) q hqs
    · intro h
      exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
        ((ih hs).mpr fun q hq ↦ h q (Finset.mem_insert_of_mem hq))

private lemma integral_indicator_dvd_eq_measureReal {σ : Bool} {x A : ℝ}
    (hm_pos : 0 < sieveMass σ x A) (kStar d : ℕ) :
    ∫ n, (if d ∣ signedShift σ n kStar then (1 : ℝ) else 0) ∂(sieveMeasure σ x A) =
      (sieveMeasure σ x A).real {n : ℕ | d ∣ signedShift σ n kStar} := by
  rw [integral_sieveMeasure hm_pos, sieveMeasure_real_dvd_eq hm_pos, sieveSum_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp

private lemma integral_finset_sum_sieveMeasure {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (σ : Bool) (x A : ℝ) :
    ∫ n, (∑ a ∈ s, f a n) ∂(sieveMeasure σ x A) =
      ∑ a ∈ s, ∫ n, f a n ∂(sieveMeasure σ x A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (integrable_sieveMeasure _ σ x A) (integrable_sieveMeasure _ σ x A), ih]

private def surjFinCard (q j : ℕ) : ℕ :=
  (Finset.univ.filter fun g : Fin q → Fin j ↦ Finset.univ.image g = Finset.univ).card

private lemma card_filter_image_eq {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℕ) (T : Finset α) :
    (Finset.univ.filter fun g : Fin q → α ↦ Finset.univ.image g = T).card =
      surjFinCard q T.card := by
  classical
  let e : T ≃ Fin T.card := T.equivFinOfCardEq rfl
  refine Finset.card_bij
    (fun g hg i ↦ e ⟨g i, by
      have himg := (Finset.mem_filter.mp hg).2
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ?_ ?_ ?_
  · intro g hg
    have himg : Finset.univ.image g = T := (Finset.mem_filter.mp hg).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    have hbT : (e.symm b : α) ∈ Finset.univ.image g := himg.symm ▸ (e.symm b).2
    rcases Finset.mem_image.mp hbT with ⟨i, _, hi⟩
    exact ⟨i, e.symm.injective ((e.symm_apply_apply _).trans (Subtype.ext hi))⟩
  · intro g₁ _ g₂ _ h
    ext i
    exact congrArg Subtype.val (e.injective (congrFun h i))
  · intro h hh
    have h_img : Finset.univ.image h = Finset.univ := (Finset.mem_filter.mp hh).2
    refine ⟨fun i ↦ (e.symm (h i) : α), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e.symm (h i)).2
      · intro ha
        have hmem : e ⟨a, ha⟩ ∈ Finset.univ.image h := by rw [h_img]; exact Finset.mem_univ _
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        refine ⟨i, ?_⟩
        rw [hi, e.symm_apply_apply]
    · ext i
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply]

private lemma surjFinCard_eq_stirlingSecond_mul_factorial (q : ℕ) :
    ∀ j : ℕ, surjFinCard q j = q.stirlingSecond j * j.factorial := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hjq : q < j
    · have hz : surjFinCard q j = 0 := by
        rw [surjFinCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _ h_img
        have h1 : (Finset.univ.image g).card ≤ q :=
          Finset.card_image_le.trans_eq (by simp)
        rw [h_img, Finset.card_univ, Fintype.card_fin] at h1
        omega
      rw [hz, Nat.stirlingSecond_eq_zero_of_lt hjq, zero_mul]
    · have hj_le_q : j ≤ q := Nat.le_of_not_lt hjq
      let t : Finset (Finset (Fin j)) :=
        Finset.univ.filter (fun T : Finset (Fin j) ↦ T.card ≤ q)
      have hmaps : ((Finset.univ : Finset (Fin q → Fin j)) :
          Set (Fin q → Fin j)).MapsTo (fun g ↦ Finset.univ.image g) t := by
        intro g _
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.card_image_le.trans_eq (by simp)⟩
      have hcnt := Finset.card_eq_sum_card_fiberwise hmaps
      have hcard_l : (Finset.univ : Finset (Fin q → Fin j)).card = j ^ q := by simp
      have hcnt1 : j ^ q = ∑ T ∈ t, surjFinCard q T.card := by
        rw [hcard_l] at hcnt
        rw [hcnt]
        exact Finset.sum_congr rfl fun T _ ↦ card_filter_image_eq q T
      have hcnt2 : j ^ q = ∑ k ∈ Finset.range (q + 1), j.choose k * surjFinCard q k := by
        rw [hcnt1]
        have hrew : ∀ T ∈ t, surjFinCard q T.card =
            ∑ k ∈ Finset.range (q + 1), if T.card = k then surjFinCard q k else 0 :=
          fun T hT ↦ by
            have hTq : T.card ∈ Finset.range (q + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hT).2)
            rw [Finset.sum_ite_eq (Finset.range (q + 1)) T.card (fun k ↦ surjFinCard q k),
              ite_eq_left hTq]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkq : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hfilt : t.filter (fun T : Finset (Fin j) ↦ T.card = k) =
            (Finset.univ : Finset (Fin j)).powersetCard k := by
          ext T
          simp only [t, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            Finset.mem_univ, true_and]
          exact ⟨fun ⟨_, hTk⟩ ↦ hTk, fun hTk ↦ ⟨hTk ▸ hkq, hTk⟩⟩
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hfilt,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hstirl := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial j q
      have hstirl2 : j ^ q =
          ∑ k ∈ Finset.range (q + 1), j.choose k * (q.stirlingSecond k * k.factorial) := by
        rw [hstirl]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        ring
      have hsplit : Finset.range (q + 1) = Finset.range j ∪ Finset.Ico j (q + 1) := by
        ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range j) (Finset.Ico j (q + 1)) := by
        rw [Finset.disjoint_left]
        intro k h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
        omega
      have hIco : Finset.Ico j (q + 1) = insert j (Finset.Ioo j (q + 1)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
      have hj_not : j ∉ Finset.Ioo j (q + 1) := by simp
      have hIoo1 : ∑ k ∈ Finset.Ioo j (q + 1), j.choose k * surjFinCard q k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ioo.mp hk).1, zero_mul]
      have hIoo2 : ∑ k ∈ Finset.Ioo j (q + 1),
          j.choose k * (q.stirlingSecond k * k.factorial) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ioo.mp hk).1, zero_mul]
      have hrng : ∑ k ∈ Finset.range j, j.choose k * surjFinCard q k =
          ∑ k ∈ Finset.range j, j.choose k * (q.stirlingSecond k * k.factorial) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      have heq_tot := hcnt2.symm.trans hstirl2
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj, hIco,
        Finset.sum_insert hj_not, Finset.sum_insert hj_not, hIoo1, hIoo2, hrng,
        Nat.choose_self, one_mul, one_mul, add_zero, add_zero] at heq_tot
      exact Nat.add_left_cancel heq_tot

private lemma sum_prod_image_eq_stirlingSecond {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ g : Fin q → S, ∏ p ∈ Finset.univ.image (fun i ↦ (g i : α)), f p =
      ∑ j ∈ Finset.Icc 1 q, (q.stirlingSecond j : ℝ) * (j.factorial : ℝ) *
        ∑ T ∈ S.powersetCard j, ∏ p ∈ T, f p := by
  classical
  have hrew : ∀ g : Fin q → S,
      ∏ p ∈ Finset.univ.image (fun i ↦ (g i : α)), f p =
        ∑ j ∈ Finset.Icc 1 q, ∑ T ∈ S.powersetCard j,
          if Finset.univ.image (fun i ↦ (g i : α)) = T then ∏ p ∈ T, f p else 0 := by
    intro g
    let T₀ : Finset α := Finset.univ.image (fun i ↦ (g i : α))
    have hT₀_sub : T₀ ⊆ S := fun a ha ↦ by
      rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
      exact (g i).2
    have hT₀_pos : 1 ≤ T₀.card :=
      Finset.card_pos.mpr ⟨(g ⟨0, hq⟩ : α), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hT₀_le : T₀.card ≤ q := Finset.card_image_le.trans_eq (by simp)
    have hT₀_Icc : T₀.card ∈ Finset.Icc 1 q := Finset.mem_Icc.mpr ⟨hT₀_pos, hT₀_le⟩
    have hin : ∀ j ∈ Finset.Icc 1 q,
        (∑ T ∈ S.powersetCard j, if T₀ = T then ∏ p ∈ T, f p else 0) =
          if T₀.card = j then ∏ p ∈ T₀, f p else 0 := by
      intro j _
      by_cases hj : T₀.card = j
      · subst hj
        have hT₀_mem : T₀ ∈ S.powersetCard T₀.card := Finset.mem_powersetCard.mpr ⟨hT₀_sub, rfl⟩
        rw [ite_eq_left rfl, Finset.sum_eq_single T₀
          (fun T _ hne ↦ ite_eq_right (fun heq ↦ hne heq.symm))
          (fun hnot ↦ absurd hT₀_mem hnot), ite_eq_left rfl]
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun T hT ↦ ite_eq_right fun heq ↦ ?_
        exact hj (heq ▸ (Finset.mem_powersetCard.mp hT).2)
    rw [Finset.sum_congr rfl hin, Finset.sum_eq_single T₀.card
      (fun j _ hne ↦ ite_eq_right (fun heq ↦ hne heq.symm))
      (fun hnot ↦ absurd hT₀_Icc hnot), ite_eq_left rfl]
  rw [Finset.sum_congr rfl fun g _ ↦ hrew g, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hT_sub : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
  have hT_card : T.card = j := (Finset.mem_powersetCard.mp hT).2
  have hfib : (∑ g : Fin q → S, if Finset.univ.image (fun i ↦ (g i : α)) = T then
      ∏ p ∈ T, f p else 0) =
      ((Finset.univ.filter fun g : Fin q → S ↦
        Finset.univ.image (fun i ↦ (g i : α)) = T).card : ℝ) * ∏ p ∈ T, f p := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  have hcard_eq :
      (Finset.univ.filter fun g : Fin q → S ↦
        Finset.univ.image (fun i ↦ (g i : α)) = T).card = surjFinCard q j := by
    let T_S : Finset S := T.subtype (· ∈ S)
    have hT_S_img : T_S.image Subtype.val = T := by
      ext x
      simp only [T_S, Finset.mem_image, Finset.mem_subtype]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, hT_sub hx⟩, hx, rfl⟩⟩
    have hT_S_card : T_S.card = j :=
      (Finset.card_image_of_injective T_S Subtype.val_injective).symm.trans
        (hT_S_img ▸ hT_card)
    have hfilt_eq :
        (Finset.univ.filter fun g : Fin q → S ↦
          Finset.univ.image (fun i ↦ (g i : α)) = T) =
          (Finset.univ.filter fun g : Fin q → S ↦ Finset.univ.image g = T_S) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro himg
        ext ⟨x, hx⟩
        have hmem : ∀ a : α, (∃ i, (g i : α) = a) ↔ a ∈ T := fun a ↦ by
          simpa only [Finset.mem_image, Finset.mem_univ, true_and] using
            Finset.ext_iff.mp himg a
        simp only [T_S, Finset.mem_subtype, Finset.mem_image, Finset.mem_univ, true_and,
          ← hmem, Subtype.ext_iff]
      · intro himg
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          have hi : g i ∈ T_S := by
            rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
          exact Finset.mem_subtype.mp hi
        · intro hxT
          have hmem : (⟨x, hT_sub hxT⟩ : S) ∈ T_S := Finset.mem_subtype.mpr hxT
          rw [← himg, Finset.mem_image] at hmem
          rcases hmem with ⟨i, _, hi⟩
          exact ⟨i, congrArg Subtype.val hi⟩
    rw [hfilt_eq, card_filter_image_eq q T_S, hT_S_card]
  rw [hcard_eq, surjFinCard_eq_stirlingSecond_mul_factorial q j]
  push_cast; ring

private lemma sum_powersetCard_succ_eq_sum_sdiff {α : Type*} [DecidableEq α]
    (S : Finset α) (m : ℕ) (F : Finset α → α → ℝ) :
    ∑ B ∈ S.powersetCard (m + 1), ∑ a ∈ B, F (B.erase a) a =
      ∑ C ∈ S.powersetCard m, ∑ a ∈ S \ C, F C a := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨B, a⟩ hx
    rw [Finset.mem_sigma] at hx ⊢
    obtain ⟨hBS, hcard⟩ := Finset.mem_powersetCard.mp hx.1
    refine ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset a B).trans hBS, ?_⟩,
      Finset.mem_sdiff.mpr ⟨hBS hx.2, Finset.notMem_erase a B⟩⟩
    rw [Finset.card_erase_of_mem hx.2, hcard]
    omega
  · rintro ⟨B₁, a₁⟩ hx₁ ⟨B₂, a₂⟩ hx₂ h
    rw [Finset.mem_sigma] at hx₁ hx₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨herase, rfl⟩
    dsimp only at hx₁ hx₂
    have hB : B₁ = B₂ := by
      rw [← Finset.insert_erase hx₁.2, herase, Finset.insert_erase hx₂.2]
    subst hB
    rfl
  · rintro ⟨C, a⟩ hy
    rw [Finset.mem_sigma] at hy
    obtain ⟨hCS, hcard⟩ := Finset.mem_powersetCard.mp hy.1
    obtain ⟨haS, haC⟩ := Finset.mem_sdiff.mp hy.2
    refine ⟨⟨insert a C, a⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨haS, hCS⟩, ?_⟩,
        Finset.mem_insert_self a C⟩
      rw [Finset.card_insert_of_notMem haC, hcard]
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      exact Finset.erase_insert haC
  · rintro ⟨B, a⟩ _
    rfl

private lemma succ_mul_sum_powersetCard_eq {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℝ) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (j + 1), ∏ x ∈ B, f x =
      ∑ A ∈ S.powersetCard j, (∏ x ∈ A, f x) * ∑ a ∈ S \ A, f a := by
  classical
  calc ((j + 1 : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (j + 1), ∏ x ∈ B, f x
      = ∑ B ∈ S.powersetCard (j + 1), ∑ a ∈ B, f a * ∏ x ∈ B.erase a, f x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hcard : B.card = j + 1 := (Finset.mem_powersetCard.mp hB).2
        calc ((j + 1 : ℕ) : ℝ) * ∏ x ∈ B, f x
            = ∑ _a ∈ B, ∏ x ∈ B, f x := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ = ∑ a ∈ B, f a * ∏ x ∈ B.erase a, f x :=
              Finset.sum_congr rfl fun a ha ↦ (Finset.mul_prod_erase B f ha).symm
    _ = ∑ A ∈ S.powersetCard j, ∑ a ∈ S \ A, f a * ∏ x ∈ A, f x :=
        sum_powersetCard_succ_eq_sum_sdiff S j fun C a ↦ f a * ∏ x ∈ C, f x
    _ = ∑ A ∈ S.powersetCard j, (∏ x ∈ A, f x) * ∑ a ∈ S \ A, f a :=
        Finset.sum_congr rfl fun A _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

private lemma factorial_mul_sum_powersetCard_le {α : Type*}
    (S : Finset α) {f : α → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∀ j : ℕ, (j.factorial : ℝ) * ∑ B ∈ S.powersetCard j, ∏ x ∈ B, f x ≤
      (∑ x ∈ S, f x) ^ j
  | 0 => by simp
  | j + 1 => by
    classical
    have ih := factorial_mul_sum_powersetCard_le S hf j
    have hstep :
        ((j + 1 : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (j + 1), ∏ x ∈ B, f x ≤
          (∑ x ∈ S, f x) * ∑ A ∈ S.powersetCard j, ∏ x ∈ A, f x := by
      rw [succ_mul_sum_powersetCard_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA ↦ ?_
      have hAS : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
      have hprod_nn : 0 ≤ ∏ x ∈ A, f x := Finset.prod_nonneg fun x hx ↦ hf x (hAS hx)
      rw [mul_comm (∑ x ∈ S, f x)]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _ ↦ hf x hx) hprod_nn
    have hfac_nn : (0 : ℝ) ≤ (j.factorial : ℝ) := by positivity
    have hP_nn : 0 ≤ ∑ x ∈ S, f x := Finset.sum_nonneg hf
    calc (((j + 1).factorial : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (j + 1), ∏ x ∈ B, f x
        = (j.factorial : ℝ) *
            (((j + 1 : ℕ) : ℝ) * ∑ B ∈ S.powersetCard (j + 1), ∏ x ∈ B, f x) := by
          rw [Nat.factorial_succ]; push_cast; ring
      _ ≤ (j.factorial : ℝ) * ((∑ x ∈ S, f x) * ∑ A ∈ S.powersetCard j, ∏ x ∈ A, f x) :=
          mul_le_mul_of_nonneg_left hstep hfac_nn
      _ = (∑ x ∈ S, f x) * ((j.factorial : ℝ) * ∑ A ∈ S.powersetCard j, ∏ x ∈ A, f x) := by ring
      _ ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ^ j := mul_le_mul_of_nonneg_left ih hP_nn
      _ = (∑ x ∈ S, f x) ^ (j + 1) := (pow_succ' _ _).symm

private lemma add_pow_le_two_pow_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (s : ℕ) :
    (a + b) ^ s ≤ 2 ^ s * (a ^ s + b ^ s) := by
  have hmax : a + b ≤ 2 * max a b := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith
    · rw [max_eq_left hba]; linarith
  have hpow : (a + b) ^ s ≤ (2 * max a b) ^ s := pow_le_pow_left₀ (by linarith) hmax s
  have hmax_pow : (max a b) ^ s ≤ a ^ s + b ^ s := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [pow_nonneg ha s]
    · rw [max_eq_left hba]; linarith [pow_nonneg hb s]
  calc (a + b) ^ s
      ≤ 2 ^ s * (max a b) ^ s := by rwa [mul_pow] at hpow
    _ ≤ 2 ^ s * (a ^ s + b ^ s) := mul_le_mul_of_nonneg_left hmax_pow (by positivity)

end Helpers

/-! ### 3. Medium-Prime High-Moment Bound (`(5.7)`) -/

section MediumMoment

/-- Medium-prime `s₁`-th moment bound under `sieveMeasure σ x A`
(Lemma `lem:moment_medium_large`, equation `eqn:moment_medium_primes` `(5.7)`):
for every `A ≥ 1`, `2 ≤ kStar ≤ K₊(x)`, and `3 ≤ s₁ ≤ A * log kStar`,
`𝔼 |∑_{w < p ≤ R_k} 1_{p ∣ n ± k}| ^ s₁ ≤ C_M * (2 * C₃ * s₁) ^ s₁`. -/
theorem eventually_moment_medium_primes_le :
    ∃ C₃ : ℝ, 3 ≤ C₃ ∧ ∃ C_M > 0, ∀ {A : ℝ}, 1 ≤ A →
      ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar s₁ : ℕ),
        2 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
        3 ≤ s₁ → (s₁ : ℝ) ≤ A * Real.log kStar →
        ∫ n, |∑ p ∈ (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
            (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ)),
          if p ∣ signedShift σ n kStar then (1 : ℝ) else 0| ^ s₁ ∂(sieveMeasure σ x A) ≤
        C_M * (2 * C₃ * (s₁ : ℝ)) ^ s₁ := by
  obtain ⟨C₃_t, hC₃_t, C_P, hC_P, htrunc⟩ := eventually_sum_sieveMeasure_medium_trunc_le
  let C₃ : ℝ := max (2 * C₃_t) 20
  let C_M : ℝ := C_P + 1
  refine ⟨C₃, by linarith [hC₃_t, le_max_left (2 * C₃_t) 20], C_M, by positivity,
    fun {A} hA ↦ ?_⟩
  have hA0 : (0 : ℝ) ≤ A := by linarith
  filter_upwards [eventually_ge_atTop (3 : ℝ), eventually_sieveMass_asymp hA0, htrunc hA] with
    x hx3 ⟨_, hmass⟩ htrunc_x σ kStar s₁ hk2 hkPlus hs3 hs_le
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogs_pos : 0 < Real.log (s₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s₁))
  obtain ⟨_, _, _, _, hm_pos⟩ := hmass σ
  let SR : Finset ℕ := (Finset.Icc 1 ⌊RParam x A kStar⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
  have hs_pos : 0 < s₁ := by omega
  by_cases hkK : kStar ≤ KParam x
  · let U : ℝ := min (RParam x A kStar) (x ^ (1 / (10 * (s₁ : ℝ))))
    let SU : Finset ℕ := (Finset.Icc 1 ⌊U⌋₊).filter
      (fun p : ℕ ↦ p.Prime ∧ wParam x < (p : ℝ))
    let Shi : Finset ℕ := SR \ SU
    have hSU_sub : SU ⊆ SR := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpI, hpP⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1,
        (Finset.mem_Icc.mp hpI).2.trans (Nat.floor_mono (min_le_left _ _))⟩, hpP⟩
    have hSR_eq : SR = SU ∪ Shi := (Finset.union_sdiff_of_subset hSU_sub).symm
    have hdisj : Disjoint SU Shi := disjoint_sdiff_self_right
    have hk_mem : kStar ∈ Finset.Icc 2 (KParam x) := Finset.mem_Icc.mpr ⟨hk2, hkK⟩
    have hk_lt_x : (kStar : ℝ) < x := by
      have hk100 : (kStar : ℝ) ≤ x ^ (1 / 100 : ℝ) := hkPlus
      have hx100 : x ^ (1 / 100 : ℝ) < x ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
      rw [Real.rpow_one] at hx100
      linarith
    have hShi_card_pt : ∀ n ∈ Finset.Icc ⌈x⌉₊ ⌊2 * x⌋₊,
        (∑ p ∈ Shi, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ≤
          20 * (s₁ : ℝ) := fun n hn ↦ by
      have hn_bounds := Finset.mem_Icc.mp hn
      have hnx : x ≤ (n : ℝ) := Nat.ceil_le.mp hn_bounds.1
      have hn2x : (n : ℝ) ≤ 2 * x := (Nat.le_floor_iff (by linarith)).mp hn_bounds.2
      have hkn : σ = false → kStar < n := fun _ ↦ by exact_mod_cast hk_lt_x.trans_le hnx
      let m : ℕ := signedShift σ n kStar
      have hm_pos_n : 0 < m := signedShift_pos (by exact_mod_cast (by linarith : (0 : ℝ) < n)) hkn
      have hm_le_sq : (m : ℝ) ≤ x ^ 2 := by
        have h1 : (m : ℝ) ≤ (n : ℝ) + (kStar : ℝ) := by exact_mod_cast signedShift_le_add σ n kStar
        nlinarith
      let Q : Finset ℕ := Shi.filter (fun p ↦ p ∣ m)
      have hQ_gt : ∀ p ∈ Q, x ^ (1 / (10 * (s₁ : ℝ))) < (p : ℝ) := fun p hp ↦ by
        have hpShi : p ∈ Shi := (Finset.mem_filter.mp hp).1
        rcases Finset.mem_sdiff.mp hpShi with ⟨hpSR, hpNotSU⟩
        rcases Finset.mem_filter.mp hpSR with ⟨hpI, hp_p, hp_w⟩
        have hpR : (p : ℝ) ≤ RParam x A kStar :=
          (Nat.le_floor_iff (RParam_pos (by linarith) kStar).le).mp (Finset.mem_Icc.mp hpI).2
        have hU_lt : U < (p : ℝ) := by
          by_contra! hpU
          have hmem : p ∈ SU := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_p.one_le,
            (Nat.le_floor_iff (le_min (RParam_pos (by linarith) kStar).le
              (by positivity))).mpr hpU⟩, hp_p, hp_w⟩
          exact hpNotSU hmem
        dsimp only [U] at hU_lt
        rcases lt_or_ge (RParam x A kStar) (x ^ (1 / (10 * (s₁ : ℝ)))) with hlt | hle
        · rw [min_eq_left hlt.le] at hU_lt; linarith
        · rwa [min_eq_right hle] at hU_lt
      have hQ_dvd : (∏ p ∈ Q, p) ∣ m :=
        (prod_primes_dvd_iff (fun p hp ↦ (Finset.mem_filter.mp
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).2.1) m).mpr
          fun p hp ↦ (Finset.mem_filter.mp hp).2
      have hpow_le_m : (x ^ (1 / (10 * (s₁ : ℝ)))) ^ Q.card ≤ (m : ℝ) := by
        calc (x ^ (1 / (10 * (s₁ : ℝ)))) ^ Q.card
            = ∏ _p ∈ Q, x ^ (1 / (10 * (s₁ : ℝ))) := (Finset.prod_const _).symm
          _ ≤ ∏ p ∈ Q, (p : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ (hQ_gt p hp).le
          _ = ((∏ p ∈ Q, p : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm_pos_n hQ_dvd
      have hlog_bd : ((Q.card : ℝ) / (10 * (s₁ : ℝ))) * Real.log x ≤ 2 * Real.log x := by
        have h := Real.log_le_log (by positivity) (hpow_le_m.trans hm_le_sq)
        rw [Real.log_pow, Real.log_rpow hx0, Real.log_pow] at h
        push_cast at h ⊢
        have heq : ((Q.card : ℝ) / (10 * (s₁ : ℝ))) * Real.log x =
            (Q.card : ℝ) * (1 / (10 * (s₁ : ℝ)) * Real.log x) := by ring
        linarith
      have hQ_le_20 : (Q.card : ℝ) ≤ 20 * (s₁ : ℝ) := by
        have hdiv_le : (Q.card : ℝ) / (10 * (s₁ : ℝ)) ≤ 2 :=
          le_of_mul_le_mul_right hlog_bd hlogx_pos
        have hs1_pos : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast hs_pos
        linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 10 * (s₁ : ℝ))).mp hdiv_le]
      have hsum_eq : (∑ p ∈ Shi, if p ∣ m then (1 : ℝ) else 0) = (Q.card : ℝ) := by
        rw [Finset.sum_boole]
      rw [hsum_eq]
      exact hQ_le_20
    have hint_pt :
        ∫ n, |∑ p ∈ SR, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0| ^ s₁
            ∂(sieveMeasure σ x A) ≤
          (2 : ℝ) ^ s₁ *
            ((∫ n, (∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁
                ∂(sieveMeasure σ x A)) +
             (20 * (s₁ : ℝ)) ^ s₁) := by
      have h_rhs_eq :
          (2 : ℝ) ^ s₁ *
              ((∫ n, (∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁
                  ∂(sieveMeasure σ x A)) + (20 * (s₁ : ℝ)) ^ s₁) =
            ∫ n, (2 : ℝ) ^ s₁ *
                ((∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁ +
                  (20 * (s₁ : ℝ)) ^ s₁)
              ∂(sieveMeasure σ x A) := by
        have huniv : (sieveMeasure σ x A).real Set.univ = 1 := by
          simp [Measure.real, measure_univ]
        rw [integral_const_mul, integral_add (integrable_sieveMeasure _ σ x A) (integrable_const _),
          integral_const, huniv, one_smul]
      rw [h_rhs_eq, integral_sieveMeasure hm_pos, integral_sieveMeasure hm_pos]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n hn ↦ ?_) hm_pos.le
      refine mul_le_mul_of_nonneg_left ?_ (sieveWeight_nonneg _ _ _ _ _)
      have hsum_nn : 0 ≤ ∑ p ∈ SR, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      rw [abs_of_nonneg hsum_nn, hSR_eq, Finset.sum_union hdisj]
      have hSU_nn : 0 ≤ ∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      have hShi_nn : 0 ≤ ∑ p ∈ Shi, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      have hpow1 := add_pow_le_two_pow_sum hSU_nn hShi_nn s₁
      have hpow2 : (∑ p ∈ Shi, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁ ≤
          (20 * (s₁ : ℝ)) ^ s₁ := pow_le_pow_left₀ hShi_nn (hShi_card_pt n hn) s₁
      have hpow_le : (∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁ +
          (∑ p ∈ Shi, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁ ≤
          (∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁ +
          (20 * (s₁ : ℝ)) ^ s₁ := add_le_add le_rfl hpow2
      calc ((∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) +
              (∑ p ∈ Shi, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0)) ^ s₁
          _ ≤ (2 : ℝ) ^ s₁ * ((∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁ +
              (∑ p ∈ Shi, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁) := hpow1
          _ ≤ (2 : ℝ) ^ s₁ * ((∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁ +
              (20 * (s₁ : ℝ)) ^ s₁) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hSU_int :
        ∫ n, (∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁
            ∂(sieveMeasure σ x A) ≤
          C_P * (2 * C₃_t * (s₁ : ℝ)) ^ s₁ := by
      have hpow_eq : ∀ n : ℕ,
          (∑ p ∈ SU, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) ^ s₁ =
            ∑ j ∈ Finset.Icc 1 s₁,
              (s₁.stirlingSecond j : ℝ) * (j.factorial : ℝ) *
                ∑ T ∈ SU.powersetCard j,
                  if (∏ p ∈ T, p) ∣ signedShift σ n kStar then (1 : ℝ) else 0 := fun n ↦ by
        rw [sum_indicator_pow_eq_stirlingSecond SU (fun p ↦ p ∣ signedShift σ n kStar)
          (by omega)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hT_prime : ∀ p ∈ T, p.Prime :=
          fun p hp ↦ (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hT).1 hp)).2.1
        simp only [prod_primes_dvd_iff hT_prime]
      simp_rw [hpow_eq]
      rw [integral_finset_sum_sieveMeasure]
      have hj_bd : ∀ j ∈ Finset.Icc 1 s₁,
          ∫ n, (s₁.stirlingSecond j : ℝ) * (j.factorial : ℝ) *
              (∑ T ∈ SU.powersetCard j,
                if (∏ p ∈ T, p) ∣ signedShift σ n kStar then (1 : ℝ) else 0)
              ∂(sieveMeasure σ x A) ≤
            (s₁.stirlingSecond j : ℝ) * (C_P * (C₃_t * Real.log s₁) ^ s₁) := fun j hj ↦ by
        rw [integral_const_mul, integral_finset_sum_sieveMeasure]
        simp_rw [integral_indicator_dvd_eq_measureReal hm_pos]
        have htr := htrunc_x σ kStar hk_mem s₁ j hs3 (Finset.mem_Icc.mp hj).2 hs_le
        rw [← Finset.mul_sum] at htr
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)
      have hbell_le :
          ∑ j ∈ Finset.Icc 1 s₁, (s₁.stirlingSecond j : ℝ) ≤
            (2 : ℝ) ^ s₁ * ((s₁ : ℝ) / Real.log s₁) ^ s₁ := by
        have hsum_pt :
            ∑ j ∈ Finset.Icc 1 s₁, (s₁.stirlingSecond j : ℝ) ≤
              ∑ _j ∈ Finset.Icc 1 s₁, ((s₁ : ℝ) / Real.log s₁) ^ s₁ :=
          Finset.sum_le_sum fun j hj ↦
            stirlingSecond_le_div_log_pow hs3 (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
        have hs_le_pow2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n ↦ by
          induction n with
          | zero => simp
          | succ k ih =>
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
            calc k + 1 ≤ 2 ^ k + 2 ^ k := by omega
              _ = 2 ^ (k + 1) := by ring
        have hcard_Icc : ((Finset.Icc 1 s₁).card : ℝ) ≤ (2 : ℝ) ^ s₁ := by
          rw [Nat.card_Icc, show s₁ + 1 - 1 = s₁ by omega]
          exact_mod_cast hs_le_pow2 s₁
        calc ∑ j ∈ Finset.Icc 1 s₁, (s₁.stirlingSecond j : ℝ)
            ≤ ∑ _j ∈ Finset.Icc 1 s₁, ((s₁ : ℝ) / Real.log s₁) ^ s₁ := hsum_pt
          _ = ((Finset.Icc 1 s₁).card : ℝ) * ((s₁ : ℝ) / Real.log s₁) ^ s₁ := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ s₁ * ((s₁ : ℝ) / Real.log s₁) ^ s₁ :=
              mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      calc ∑ j ∈ Finset.Icc 1 s₁,
              ∫ n, (s₁.stirlingSecond j : ℝ) * (j.factorial : ℝ) *
                  (∑ T ∈ SU.powersetCard j,
                    if (∏ p ∈ T, p) ∣ signedShift σ n kStar then (1 : ℝ) else 0)
                  ∂(sieveMeasure σ x A)
          ≤ ∑ j ∈ Finset.Icc 1 s₁,
              (s₁.stirlingSecond j : ℝ) * (C_P * (C₃_t * Real.log s₁) ^ s₁) :=
            Finset.sum_le_sum hj_bd
        _ = (∑ j ∈ Finset.Icc 1 s₁, (s₁.stirlingSecond j : ℝ)) *
              (C_P * (C₃_t * Real.log s₁) ^ s₁) := (Finset.sum_mul _ _ _).symm
        _ ≤ ((2 : ℝ) ^ s₁ * ((s₁ : ℝ) / Real.log s₁) ^ s₁) *
              (C_P * (C₃_t * Real.log s₁) ^ s₁) :=
            mul_le_mul_of_nonneg_right hbell_le (by positivity)
        _ = C_P * (2 * ((s₁ : ℝ) / Real.log s₁) * (C₃_t * Real.log s₁)) ^ s₁ := by
            simp only [mul_pow]; ring
        _ = C_P * (2 * C₃_t * (s₁ : ℝ)) ^ s₁ := by
            congr 2; field_simp [hlogs_pos.ne']
    have hC₃_1 : (2 * C₃_t * (s₁ : ℝ)) ^ s₁ ≤ (C₃ * (s₁ : ℝ)) ^ s₁ :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_left (2 * C₃_t) 20) (Nat.cast_nonneg _)) s₁
    have hC₃_2 : (20 * (s₁ : ℝ)) ^ s₁ ≤ (C₃ * (s₁ : ℝ)) ^ s₁ :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right (2 * C₃_t) 20) (Nat.cast_nonneg _)) s₁
    calc ∫ n, |∑ p ∈ SR, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0| ^ s₁
            ∂(sieveMeasure σ x A)
        ≤ (2 : ℝ) ^ s₁ * (C_P * (2 * C₃_t * (s₁ : ℝ)) ^ s₁ + (20 * (s₁ : ℝ)) ^ s₁) :=
          hint_pt.trans (mul_le_mul_of_nonneg_left (add_le_add hSU_int le_rfl) (by positivity))
      _ ≤ (2 : ℝ) ^ s₁ * (C_P * (C₃ * (s₁ : ℝ)) ^ s₁ + (C₃ * (s₁ : ℝ)) ^ s₁) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hC₃_1 hC_P.le) hC₃_2) (by positivity)
      _ = C_M * (2 * C₃ * (s₁ : ℝ)) ^ s₁ := by
          dsimp only [C_M]
          rw [mul_pow, mul_pow]
          ring
  · have hSR_empty : SR = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp ⟨_, hpw⟩
      have hRp : RParam x A kStar = wParam x := RParam_of_gt (not_le.mp hkK)
      have hp_le : (p : ℝ) ≤ wParam x := by
        have h := (Nat.le_floor_iff (RParam_pos (A := A) (by linarith : 1 < x) kStar).le).mp
          (Finset.mem_Icc.mp hp).2
        linarith
      linarith
    have hzero :
        ∫ n, |∑ p ∈ SR, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0| ^ s₁
            ∂(sieveMeasure σ x A) = 0 := by
      have h0 : ∀ n : ℕ,
          |∑ p ∈ SR, if p ∣ signedShift σ n kStar then (1 : ℝ) else 0| ^ s₁ = 0 := fun n ↦ by
        rw [hSR_empty, Finset.sum_empty, abs_zero, zero_pow hs_pos.ne']
      simp_rw [h0, integral_zero]
    rw [hzero]
    positivity

end MediumMoment

/-! ### 4. Large-Prime Centered High-Moment Bound (`(5.10)`) -/

section LargeMoment

private lemma prod_compl_inv_le_prod_sdiff {S : Finset ℕ} (hS2 : ∀ p ∈ S, 2 ≤ p)
    {k : ℕ} (g : Fin k → S) (J : Finset (Fin k)) :
    (∏ i ∈ Jᶜ, ((g i : ℕ) : ℝ)⁻¹) ≤
      ∏ p ∈ (Finset.univ.image (fun i ↦ (g i : ℕ))) \
          (J.image (fun i ↦ (g i : ℕ))), (p : ℝ)⁻¹ := by
  classical
  let P : Finset ℕ := Finset.univ.image (fun i ↦ (g i : ℕ))
  let PJ : Finset ℕ := J.image (fun i ↦ (g i : ℕ))
  have hsub : P \ PJ ⊆ Jᶜ.image (fun i ↦ (g i : ℕ)) := fun p hp ↦ by
    rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpPJ⟩
    rcases Finset.mem_image.mp hpP with ⟨i, _, hi⟩
    refine Finset.mem_image.mpr ⟨i, Finset.mem_compl.mpr fun hiJ ↦ ?_, hi⟩
    exact hpPJ (Finset.mem_image.mpr ⟨i, hiJ, hi⟩)
  have hpick : ∀ p ∈ P \ PJ, ∃ i ∈ Jᶜ, (g i : ℕ) = p := fun p hp ↦ by
    rcases Finset.mem_image.mp (hsub hp) with ⟨i, hiJ, hi⟩
    exact ⟨i, hiJ, hi⟩
  choose idx hidx_mem hidx_eq using fun p (hp : p ∈ P \ PJ) ↦ hpick p hp
  let I : Finset (Fin k) := (P \ PJ).attach.image fun u ↦ idx u.1 u.2
  have hI_sub : I ⊆ Jᶜ := fun i hi ↦ by
    rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩
    exact hidx_mem u.1 u.2
  have hsplit : (∏ i ∈ Jᶜ, ((g i : ℕ) : ℝ)⁻¹) =
      (∏ i ∈ I, ((g i : ℕ) : ℝ)⁻¹) * ∏ i ∈ Jᶜ \ I, ((g i : ℕ) : ℝ)⁻¹ := by
    rw [mul_comm, Finset.prod_sdiff hI_sub]
  have hrest_le : ∏ i ∈ Jᶜ \ I, ((g i : ℕ) : ℝ)⁻¹ ≤ 1 := by
    calc ∏ i ∈ Jᶜ \ I, ((g i : ℕ) : ℝ)⁻¹
        ≤ ∏ _i ∈ Jᶜ \ I, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
            have hp2 : (2 : ℝ) ≤ ((g i : ℕ) : ℝ) := by exact_mod_cast hS2 (g i).1 (g i).2
            exact inv_le_one_of_one_le₀ (by linarith)
      _ = 1 := Finset.prod_const_one
  have hI_eq : ∏ i ∈ I, ((g i : ℕ) : ℝ)⁻¹ = ∏ p ∈ P \ PJ, (p : ℝ)⁻¹ := by
    have hinj : Set.InjOn (fun u : {p // p ∈ P \ PJ} ↦ idx u.1 u.2)
        ((P \ PJ).attach : Finset {p // p ∈ P \ PJ}) := by
      intro u₁ _ u₂ _ heq
      dsimp only at heq
      have h1 : (u₁ : ℕ) = (u₂ : ℕ) := by
        rw [← hidx_eq u₁.1 u₁.2, ← hidx_eq u₂.1 u₂.2, heq]
      exact Subtype.ext h1
    rw [Finset.prod_image (fun u₁ _ u₂ _ h ↦ hinj (Finset.mem_coe.mpr (Finset.mem_attach _ _))
      (Finset.mem_coe.mpr (Finset.mem_attach _ _)) h)]
    calc ∏ u ∈ (P \ PJ).attach, ((g (idx u.1 u.2) : ℕ) : ℝ)⁻¹
        = ∏ u ∈ (P \ PJ).attach, (u.1 : ℝ)⁻¹ :=
          Finset.prod_congr rfl fun u _ ↦ by rw [hidx_eq u.1 u.2]
      _ = ∏ p ∈ P \ PJ, (p : ℝ)⁻¹ := Finset.prod_attach (P \ PJ) (fun p ↦ (p : ℝ)⁻¹)
  calc (∏ i ∈ Jᶜ, ((g i : ℕ) : ℝ)⁻¹)
      ≤ (∏ i ∈ I, ((g i : ℕ) : ℝ)⁻¹) * 1 := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left hrest_le (Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = ∏ p ∈ P \ PJ, (p : ℝ)⁻¹ := by rw [mul_one, hI_eq]

/-- Large-prime centered `(2 * s₂)`-th moment bound under `sieveMeasure σ x A`
(Lemma `lem:moment_medium_large`, equation `eqn:moment_large_primes` `(5.8)`):
for every `A ≥ 334`, `2 ≤ kStar ≤ K₊(x)`, and `3 ≤ s₂ ≤ A * log kStar`,
`𝔼 |∑_{R_k < p ≤ T} (1_{p ∣ n ± k} - 1 / p)| ^ (2 * s₂) ≤ 6 * (220 * A * log kStar) ^ (2 * s₂)`. -/
theorem eventually_moment_large_primes_le {A : ℝ} (hA : 334 ≤ A) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (σ : Bool) (kStar s₂ : ℕ),
      2 ≤ kStar → (kStar : ℝ) ≤ KPlusParam x →
      3 ≤ s₂ → (s₂ : ℝ) ≤ A * Real.log kStar →
      ∫ n, |∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ RParam x A kStar < (p : ℝ)),
        ((if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) - (p : ℝ)⁻¹)| ^ (2 * s₂)
        ∂(sieveMeasure σ x A) ≤
      6 * (220 * A * Real.log kStar) ^ (2 * s₂) := by
  have hA0 : 0 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_sieveMass_asymp hA0,
    eventually_sieveMeasure_large_dvd_le hA1,
    eventually_sum_inv_primes_RParam_TParam_le hA1] with
    x hx2 ⟨_, hmass⟩ hlarge hsum_inv σ kStar s₂ hk2 hkPlus hs3 hs_le
  have hx1 : 1 < x := by linarith
  have hk1 : 1 ≤ kStar := by omega
  have hlogk_ge : (0.6 : ℝ) < Real.log (kStar : ℝ) := by
    have h1 : Real.log 2 ≤ Real.log (kStar : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
    linarith [Real.log_two_gt_d9]
  have hlogk_pos : 0 < Real.log (kStar : ℝ) := by linarith
  obtain ⟨_, _, _, _, hm_pos⟩ := hmass σ
  let SL : Finset ℕ := (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
    (fun p : ℕ ↦ p.Prime ∧ RParam x A kStar < (p : ℝ))
  have hSL_prime : ∀ p ∈ SL, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2.1
  have hSL_two : ∀ p ∈ SL, 2 ≤ p := fun p hp ↦ (hSL_prime p hp).two_le
  have hpow_abs : ∀ y : ℝ, |y| ^ (2 * s₂) = y ^ (2 * s₂) := fun y ↦ by
    rw [pow_mul, pow_mul, sq_abs]
  simp_rw [hpow_abs]
  have hexpand : ∀ n : ℕ,
      (∑ p ∈ (Finset.Icc 1 ⌊TParam x A kStar⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ RParam x A kStar < (p : ℝ)),
        ((if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) - (p : ℝ)⁻¹)) ^ (2 * s₂) =
        ∑ g : Fin (2 * s₂) → SL,
          ∏ i : Fin (2 * s₂),
            ((if (g i : ℕ) ∣ signedShift σ n kStar then (1 : ℝ) else 0) - ((g i : ℕ) : ℝ)⁻¹) :=
    fun n ↦ by
      change (∑ p ∈ SL,
        ((if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) - (p : ℝ)⁻¹)) ^ (2 * s₂) = _
      rw [← Finset.sum_attach (s := SL)
        (f := fun p ↦ (if p ∣ signedShift σ n kStar then (1 : ℝ) else 0) - (p : ℝ)⁻¹)]
      exact Fintype.sum_pow (fun p : SL ↦
        (if (p : ℕ) ∣ signedShift σ n kStar then (1 : ℝ) else 0) - ((p : ℕ) : ℝ)⁻¹) (2 * s₂)
  simp_rw [hexpand]
  rw [integral_finset_sum_sieveMeasure (Finset.univ : Finset (Fin (2 * s₂) → SL))]
  have hg_bd : ∀ g : Fin (2 * s₂) → SL,
      (∫ n, ∏ i : Fin (2 * s₂),
          ((if (g i : ℕ) ∣ signedShift σ n kStar then (1 : ℝ) else 0) - ((g i : ℕ) : ℝ)⁻¹)
          ∂(sieveMeasure σ x A)) ≤
        6 * (16 : ℝ) ^ (2 * s₂) *
          ∏ p ∈ Finset.univ.image (fun i ↦ (g i : ℕ)), (p : ℝ)⁻¹ := fun g ↦ by
    let P : Finset ℕ := Finset.univ.image (fun i ↦ (g i : ℕ))
    have hprod_expand : ∀ n : ℕ,
        ∏ i : Fin (2 * s₂),
            ((if (g i : ℕ) ∣ signedShift σ n kStar then (1 : ℝ) else 0) - ((g i : ℕ) : ℝ)⁻¹) =
          ∑ J : Finset (Fin (2 * s₂)),
            (-1 : ℝ) ^ (Finset.univ \ J).card *
              (∏ i ∈ Finset.univ \ J, ((g i : ℕ) : ℝ)⁻¹) *
              (if (∏ p ∈ J.image (fun i ↦ (g i : ℕ)), p) ∣ signedShift σ n kStar then
                (1 : ℝ)
              else 0) := fun n ↦ by
      have h1 : ∀ i : Fin (2 * s₂),
          (if (g i : ℕ) ∣ signedShift σ n kStar then (1 : ℝ) else 0) - ((g i : ℕ) : ℝ)⁻¹ =
            (if (g i : ℕ) ∣ signedShift σ n kStar then (1 : ℝ) else 0) +
              (-((g i : ℕ) : ℝ)⁻¹) := fun i ↦ sub_eq_add_neg _ _
      simp_rw [h1]
      rw [Finset.prod_add, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hJ_prime : ∀ p ∈ J.image (fun i ↦ (g i : ℕ)), p.Prime := fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
        exact hSL_prime _ (g i).2
      have hprod_ind :
          ∏ i ∈ J, (if (g i : ℕ) ∣ signedShift σ n kStar then (1 : ℝ) else 0) =
            if (∏ p ∈ J.image (fun i ↦ (g i : ℕ)), p) ∣ signedShift σ n kStar then
              (1 : ℝ)
            else 0 := by
        by_cases hdiv : (∏ p ∈ J.image (fun i ↦ (g i : ℕ)), p) ∣ signedShift σ n kStar
        · rw [ite_eq_left hdiv]
          rw [prod_primes_dvd_iff hJ_prime] at hdiv
          exact Finset.prod_eq_one fun i hi ↦
            ite_eq_left (hdiv _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
        · rw [ite_eq_right hdiv]
          rw [prod_primes_dvd_iff hJ_prime] at hdiv
          push Not at hdiv
          rcases hdiv with ⟨p, hp, hnd⟩
          rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
          exact Finset.prod_eq_zero hi (ite_eq_right hnd)
      rw [hprod_ind, Finset.prod_neg]
      ring
    simp_rw [hprod_expand]
    rw [integral_finset_sum_sieveMeasure (Finset.univ : Finset (Finset (Fin (2 * s₂))))]
    have hJ_bd : ∀ J : Finset (Fin (2 * s₂)),
        (∫ n, (-1 : ℝ) ^ (Finset.univ \ J).card *
              (∏ i ∈ Finset.univ \ J, ((g i : ℕ) : ℝ)⁻¹) *
              (if (∏ p ∈ J.image (fun i ↦ (g i : ℕ)), p) ∣ signedShift σ n kStar then
                (1 : ℝ)
              else 0) ∂(sieveMeasure σ x A)) ≤
          6 * (8 : ℝ) ^ (2 * s₂) * ∏ p ∈ P, (p : ℝ)⁻¹ := fun J ↦ by
      rw [integral_const_mul, integral_indicator_dvd_eq_measureReal hm_pos]
      let PJ : Finset ℕ := J.image (fun i ↦ (g i : ℕ))
      have hPJ_sub : PJ ⊆ P := Finset.image_subset_image (Finset.subset_univ J)
      have hPJ_card : PJ.card ≤ 2 * s₂ :=
        Finset.card_image_le.trans ((Finset.card_le_univ J).trans_eq (Fintype.card_fin _))
      have hPJ_mem :
          ∀ p ∈ PJ, p.Prime ∧ RParam x A kStar < (p : ℝ) ∧ (p : ℝ) ≤ TParam x A kStar :=
        fun p hp ↦ by
          rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
          rcases Finset.mem_filter.mp (g i).2 with ⟨hpI, hpP, hpR⟩
          exact ⟨hpP, hpR, (Nat.le_floor_iff (TParam_pos (by linarith) kStar).le).mp
            (Finset.mem_Icc.mp hpI).2⟩
      have hdvd_bd := hlarge σ kStar (2 * s₂) PJ.card PJ hk1 hkPlus hPJ_card
        (by push_cast; linarith) hPJ_mem rfl
      have hcompl_eq : Finset.univ \ J = Jᶜ := (Finset.compl_eq_univ_sdiff J).symm
      have hinv_bd : (∏ i ∈ Finset.univ \ J, ((g i : ℕ) : ℝ)⁻¹) ≤
          ∏ p ∈ P \ PJ, (p : ℝ)⁻¹ := by
        rw [hcompl_eq]
        exact prod_compl_inv_le_prod_sdiff hSL_two g J
      have hprod_split : (∏ p ∈ P \ PJ, (p : ℝ)⁻¹) * (∏ p ∈ PJ, (p : ℝ)⁻¹) =
          ∏ p ∈ P, (p : ℝ)⁻¹ := Finset.prod_sdiff hPJ_sub
      have habs_le : (-1 : ℝ) ^ (Finset.univ \ J).card *
            (∏ i ∈ Finset.univ \ J, ((g i : ℕ) : ℝ)⁻¹) *
            (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ PJ, p) ∣ signedShift σ n kStar} ≤
          (∏ i ∈ Finset.univ \ J, ((g i : ℕ) : ℝ)⁻¹) *
            (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ PJ, p) ∣ signedShift σ n kStar} := by
        have hnonneg : 0 ≤ (∏ i ∈ Finset.univ \ J, ((g i : ℕ) : ℝ)⁻¹) *
            (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ PJ, p) ∣ signedShift σ n kStar} :=
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) MeasureTheory.measureReal_nonneg
        rcases neg_one_pow_eq_or ℝ (Finset.univ \ J).card with h1 | h1
        · rw [h1, one_mul]
        · rw [h1, neg_one_mul, neg_mul]; linarith
      calc (-1 : ℝ) ^ (Finset.univ \ J).card *
              (∏ i ∈ Finset.univ \ J, ((g i : ℕ) : ℝ)⁻¹) *
              (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ PJ, p) ∣ signedShift σ n kStar}
          ≤ (∏ i ∈ Finset.univ \ J, ((g i : ℕ) : ℝ)⁻¹) *
              (sieveMeasure σ x A).real {n : ℕ | (∏ p ∈ PJ, p) ∣ signedShift σ n kStar} :=
            habs_le
        _ ≤ (∏ p ∈ P \ PJ, (p : ℝ)⁻¹) *
              (6 * ((8 : ℝ) ^ (2 * s₂) / ((∏ p ∈ PJ, p : ℕ) : ℝ))) :=
            mul_le_mul hinv_bd hdvd_bd MeasureTheory.measureReal_nonneg
              (Finset.prod_nonneg fun _ _ ↦ by positivity)
        _ = 6 * (8 : ℝ) ^ (2 * s₂) *
              ((∏ p ∈ P \ PJ, (p : ℝ)⁻¹) * (∏ p ∈ PJ, (p : ℝ)⁻¹)) := by
            rw [Nat.cast_prod, div_eq_mul_inv, Finset.prod_inv_distrib (s := PJ)]; ring
        _ = 6 * (8 : ℝ) ^ (2 * s₂) * ∏ p ∈ P, (p : ℝ)⁻¹ := by rw [hprod_split]
    calc ∑ J : Finset (Fin (2 * s₂)), _
        ≤ ∑ _J : Finset (Fin (2 * s₂)), (6 * (8 : ℝ) ^ (2 * s₂) * ∏ p ∈ P, (p : ℝ)⁻¹) :=
          Finset.sum_le_sum fun J _ ↦ hJ_bd J
      _ = (2 : ℝ) ^ (2 * s₂) * (6 * (8 : ℝ) ^ (2 * s₂) * ∏ p ∈ P, (p : ℝ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; ring
      _ = 6 * (16 : ℝ) ^ (2 * s₂) * ∏ p ∈ P, (p : ℝ)⁻¹ := by
          rw [show (16 : ℝ) = 2 * 8 by norm_num, mul_pow]; ring
  have hstirl :=
    sum_prod_image_eq_stirlingSecond SL (fun p ↦ (p : ℝ)⁻¹) (by omega : 1 ≤ 2 * s₂)
  have hj_le : ∀ j ∈ Finset.Icc 1 (2 * s₂),
      (j.factorial : ℝ) * ∑ T ∈ SL.powersetCard j, ∏ p ∈ T, (p : ℝ)⁻¹ ≤
        (1001 * Real.log kStar) ^ j := fun j _ ↦ by
    have h1 := factorial_mul_sum_powersetCard_le SL (f := fun p ↦ (p : ℝ)⁻¹)
      (fun _ _ ↦ by positivity) j
    have h2 : ∑ p ∈ SL, (p : ℝ)⁻¹ ≤ 1001 * Real.log kStar := hsum_inv kStar hk2 hkPlus
    exact h1.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) h2 j)
  let M : ℝ := 1001 * Real.log kStar
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have htouch := sum_stirlingSecond_mul_pow_le (by omega : 1 ≤ 2 * s₂) hM_pos
  have hM_sum_le : M + ((2 * s₂ : ℕ) : ℝ) ≤ 5 * A * Real.log kStar := by
    dsimp only [M]
    push_cast
    have h1 : 1001 * Real.log kStar ≤ 3 * A * Real.log kStar := by nlinarith
    linarith
  have hconst_220 :
      16 * Real.exp 1 * (M + ((2 * s₂ : ℕ) : ℝ)) ≤ 220 * A * Real.log kStar := by
    have hexp_le : Real.exp 1 ≤ 2.75 := by linarith [Real.exp_one_lt_d9]
    calc 16 * Real.exp 1 * (M + ((2 * s₂ : ℕ) : ℝ))
        ≤ 16 * 2.75 * (5 * A * Real.log kStar) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hM_sum_le
            (by positivity) (by norm_num)
      _ = 220 * A * Real.log kStar := by ring
  calc ∑ g : Fin (2 * s₂) → SL,
          ∫ n, ∏ i : Fin (2 * s₂),
              ((if (g i : ℕ) ∣ signedShift σ n kStar then (1 : ℝ) else 0) - ((g i : ℕ) : ℝ)⁻¹)
              ∂(sieveMeasure σ x A)
      ≤ ∑ g : Fin (2 * s₂) → SL,
          (6 * (16 : ℝ) ^ (2 * s₂) * ∏ p ∈ Finset.univ.image (fun i ↦ (g i : ℕ)), (p : ℝ)⁻¹) :=
        Finset.sum_le_sum fun g _ ↦ hg_bd g
    _ = 6 * (16 : ℝ) ^ (2 * s₂) *
          ∑ g : Fin (2 * s₂) → SL,
            ∏ p ∈ Finset.univ.image (fun i ↦ (g i : ℕ)), (p : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
    _ = 6 * (16 : ℝ) ^ (2 * s₂) *
          ∑ j ∈ Finset.Icc 1 (2 * s₂),
            ((2 * s₂).stirlingSecond j : ℝ) * (j.factorial : ℝ) *
              ∑ T ∈ SL.powersetCard j, ∏ p ∈ T, (p : ℝ)⁻¹ := by rw [hstirl]
    _ ≤ 6 * (16 : ℝ) ^ (2 * s₂) *
          ∑ j ∈ Finset.Icc 1 (2 * s₂),
            ((2 * s₂).stirlingSecond j : ℝ) * M ^ j := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hj_le j hj) (Nat.cast_nonneg _)
    _ ≤ 6 * (16 : ℝ) ^ (2 * s₂) * (Real.exp 1 * (M + ((2 * s₂ : ℕ) : ℝ))) ^ (2 * s₂) :=
        mul_le_mul_of_nonneg_left htouch (by positivity)
    _ = 6 * (16 * Real.exp 1 * (M + ((2 * s₂ : ℕ) : ℝ))) ^ (2 * s₂) := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring
    _ ≤ 6 * (220 * A * Real.log kStar) ^ (2 * s₂) := by gcongr

end LargeMoment

end Papers.arxiv_2604_15042
