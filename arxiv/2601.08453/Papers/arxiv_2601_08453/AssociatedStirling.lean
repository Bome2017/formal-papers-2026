module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Gismatullin, Patrick Tardivel, "Beta
   distribution and associated Stirling numbers of the second kind", arXiv:2601.08453,
   https://arxiv.org/abs/2601.08453, DOI: https://doi.org/10.37190/0208-4147.00156. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.RestrictedStirling
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Associated Stirling Numbers of the Second Kind and Multinomial Partition Counting

This module exposes the $r$-associated Stirling numbers of the second kind $S_r(p, m)$ via the
canonical `Nat.stirlingSecondAssoc` carrier, connects the $r = 1$ case to Mathlib's
`Nat.stirlingSecond`, establishes boundary vanishing properties, and proves the multinomial
decomposition formula of Gismatullin and Tardivel (Lemma 5.1).

## Main declarations

- `Papers.arxiv_2601_08453.associatedStirlingSecond`: transparent alias for
  `Nat.stirlingSecondAssoc`.
- `Papers.arxiv_2601_08453.associatedStirlingSecond_def`: set-partition cardinality
  characterization of `Nat.stirlingSecondAssoc r p m`.
- `Papers.arxiv_2601_08453.associatedStirlingSecond_one`: identification $S_1(p, m) = S(p, m)$.
- `Papers.arxiv_2601_08453.associatedStirlingSecond_eq_zero_of_lt_mul`: vanishing for $p < r m$
  when $r \ge 1$.
- `Papers.arxiv_2601_08453.associatedStirlingSecond_zero_right`: vanishing for $m = 0$ when
  $p \ge 1$.
- `Papers.arxiv_2601_08453.factorial_mul_associatedStirlingSecond_eq_sum_multinomial` and
  `Papers.arxiv_2601_08453.associatedStirlingSecond_eq_factorial_div_factorial_mul_sum`:
  the multinomial decomposition (Lemma 5.1).
- `Papers.arxiv_2601_08453.exists_associatedStirlingSecond_pos`: non-vacuity and positivity
  witness for $S_r(p, m)$ when $r, m \ge 1$ and $p \ge r m$.

## Source correspondence

Source file: `HAL_article.tex` (`arXiv:2601.08453v1`):

- Section 1: `Papers.arxiv_2601_08453.associatedStirlingSecond`,
  `Papers.arxiv_2601_08453.associatedStirlingSecond_one`.
- Section 5.1, Lemma 5.1:
  `Papers.arxiv_2601_08453.factorial_mul_associatedStirlingSecond_eq_sum_multinomial`,
  `Papers.arxiv_2601_08453.associatedStirlingSecond_eq_factorial_div_factorial_mul_sum`.
-/

public section

namespace Papers.arxiv_2601_08453

open Finset
open scoped Nat

/-- The $r$-associated Stirling number of the second kind $S_r(p, m)$, counting partitions of a
`p`-element set into `m` subsets each containing at least `r` elements. -/
abbrev associatedStirlingSecond (r p m : ℕ) : ℕ :=
  Nat.stirlingSecondAssoc r p m

/-- Set-partition cardinality characterization of `Nat.stirlingSecondAssoc r p m`. -/
theorem associatedStirlingSecond_def (r p m : ℕ) :
    Nat.stirlingSecondAssoc r p m =
      #{P : Finpartition (Finset.univ : Finset (Fin p)) |
        #P.parts = m ∧ ∀ C ∈ P.parts, r ≤ #C} := by
  have h := (Finpartition.card_filter_card_parts_eq_all_ge_nat
    (Finset.univ : Finset (Fin p)) r m).symm
  simp only [Finset.card_univ, Fintype.card_fin] at h
  convert h

/-- For `r = 1`, the $1$-associated Stirling number of the second kind coincides with the
classical Stirling number of the second kind `Nat.stirlingSecond p m`. -/
@[simp]
theorem associatedStirlingSecond_one (p m : ℕ) :
    Nat.stirlingSecondAssoc 1 p m = p.stirlingSecond m :=
  Nat.stirlingSecondAssoc_one_left p m

/-- For `r ≥ 1`, `Nat.stirlingSecondAssoc r p m` vanishes whenever `p < r * m`. -/
theorem associatedStirlingSecond_eq_zero_of_lt_mul {r p m : ℕ} (hr : 1 ≤ r) (h : p < r * m) :
    Nat.stirlingSecondAssoc r p m = 0 :=
  Nat.stirlingSecondAssoc_eq_zero_of_lt_mul hr (by simpa [mul_comm] using h)

/-- For `p ≥ 1`, there is no partition of `Fin p` into `0` blocks. -/
theorem associatedStirlingSecond_zero_right {r p : ℕ} (hp : 1 ≤ p) :
    Nat.stirlingSecondAssoc r p 0 = 0 := by
  rw [← Nat.sub_add_cancel hp]
  exact Nat.stirlingSecondAssoc_succ_zero r (p - 1)

section MultinomialCounting

private def fiberOf {α : Type*} [Fintype α] {m : ℕ}
    (f : α → Fin m) (j : Fin m) : Finset α :=
  Finset.univ.filter fun x ↦ f x = j

private lemma mem_fiberOf {α : Type*} [Fintype α] {m : ℕ}
    {f : α → Fin m} {j : Fin m} {x : α} :
    x ∈ fiberOf f j ↔ f x = j := by
  simp [fiberOf]

private lemma sum_card_fiberOf {α : Type*} [Fintype α] {m : ℕ}
    (f : α → Fin m) :
    ∑ j : Fin m, #(fiberOf f j) = Fintype.card α := by
  have h := Finset.card_eq_sum_card_fiberwise (f := f)
    (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset (Fin m)))
    (fun _ _ ↦ Finset.mem_univ _)
  simpa [fiberOf] using h.symm

private lemma card_maps_with_fiber_sizes :
    ∀ {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (c : Fin m → ℕ),
      ∑ j : Fin m, c j = Fintype.card α →
        #{f : α → Fin m | ∀ j : Fin m, #(fiberOf f j) = c j} = Nat.multinomial Finset.univ c
  | 0, α, _, _, c, hc => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hc
    have hemp : IsEmpty α := Fintype.card_eq_zero_iff.mp hc.symm
    have huniq : Unique (α → Fin 0) := Pi.uniqueOfIsEmpty (fun _ : α ↦ Fin 0)
    have hfilt :
        (Finset.univ.filter fun f : α → Fin 0 ↦ ∀ j : Fin 0, #(fiberOf f j) = c j) =
          {default} := by
      ext f
      simp [Subsingleton.elim f default]
    rw [hfilt, Finset.card_singleton, Finset.univ_eq_empty, Nat.multinomial_empty]
  | m + 1, α, _, _, c, hc => by
    classical
    have hc_sum : ∑ j : Fin (m + 1), c j = Fintype.card α := hc
    rw [Fin.sum_univ_succ] at hc
    have hc0 : c 0 ≤ Fintype.card α := by omega
    let S_set := (Finset.univ : Finset α).powersetCard (c 0)
    let F_set :=
      Finset.univ.filter fun f : α → Fin (m + 1) ↦
        ∀ j : Fin (m + 1), #(fiberOf f j) = c j
    have hsum_fib := Finset.card_eq_sum_card_fiberwise
      (f := fun f : α → Fin (m + 1) ↦ fiberOf f 0) (s := F_set) (t := S_set)
      (fun f hf ↦ by
        have hf' := (Finset.mem_filter.mp hf).2
        exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf' 0⟩))
    have hfiber_card : ∀ S ∈ S_set,
        #(F_set.filter fun f ↦ fiberOf f 0 = S) =
          Nat.multinomial Finset.univ (c ∘ Fin.succ) := by
      intro S hS
      have hScard : #S = c 0 := (Finset.mem_powersetCard.mp hS).2
      let G_set :=
        Finset.univ.filter fun g : {x : α // x ∉ S} → Fin m ↦
          ∀ j : Fin m, #(fiberOf g j) = c j.succ
      have hequiv : {f // f ∈ F_set.filter fun f ↦ fiberOf f 0 = S} ≃ G_set :=
        { toFun := fun f ↦
            have hf_all : ∀ j : Fin (m + 1), #(fiberOf f.1 j) = c j :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp f.2).1).2
            have hf0 : fiberOf f.1 0 = S := (Finset.mem_filter.mp f.2).2
            let g : {x : α // x ∉ S} → Fin m := fun x ↦
              (f.1 x.1).pred fun h0 ↦ by
                have hx0 : x.1 ∈ fiberOf f.1 0 := mem_fiberOf.mpr h0
                rw [hf0] at hx0
                exact x.2 hx0
            have hg : g ∈ G_set := by
              simp only [G_set, Finset.mem_filter, Finset.mem_univ, true_and]
              intro j
              have hcard_eq : #(fiberOf g j) = #(fiberOf f.1 j.succ) := by
                refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
                · intro x hx
                  rw [mem_fiberOf] at hx ⊢
                  have hpred := congrArg Fin.succ hx
                  simpa [g, Fin.succ_pred] using hpred
                · intro x₁ _ x₂ _ h
                  exact Subtype.ext h
                · intro x hx
                  rw [mem_fiberOf] at hx
                  have hxS : x ∉ S := by
                    rw [← hf0, mem_fiberOf]
                    intro h0
                    rw [hx] at h0
                    exact Fin.succ_ne_zero j h0
                  refine ⟨⟨x, hxS⟩, ?_, rfl⟩
                  rw [mem_fiberOf]
                  simp [g, hx]
              rw [hcard_eq, hf_all j.succ]
            ⟨g, hg⟩
          invFun := fun g ↦
            let f : α → Fin (m + 1) := fun x ↦
              if hx : x ∈ S then 0 else (g.1 ⟨x, hx⟩).succ
            have hf0 : fiberOf f 0 = S := by
              ext x
              simp only [mem_fiberOf, f]
              split_ifs with hx
              · simp [hx]
              · simp [hx, Fin.succ_ne_zero]
            have hf_all : ∀ j : Fin (m + 1), #(fiberOf f j) = c j := by
              intro j
              refine Fin.cases ?_ ?_ j
              · rw [hf0, hScard]
              · intro j'
                have hcard_eq : #(fiberOf f j'.succ) = #(fiberOf g.1 j') := by
                  refine Finset.card_bij
                    (fun x hx ↦
                      ⟨x, fun hxS ↦ by
                        rw [mem_fiberOf] at hx
                        simp only [f, dite_eq_left hxS] at hx
                        exact Fin.succ_ne_zero j' hx.symm⟩) ?_ ?_ ?_
                  · intro x hx
                    rw [mem_fiberOf] at hx ⊢
                    have hxS : x ∉ S := fun hxS ↦ by
                      simp only [f, dite_eq_left hxS] at hx
                      exact Fin.succ_ne_zero j' hx.symm
                    simp only [f, dite_eq_right hxS, Fin.succ_inj] at hx
                    exact hx
                  · intro x₁ _ x₂ _ h
                    exact congrArg Subtype.val h
                  · intro x hx
                    rw [mem_fiberOf] at hx
                    refine ⟨x.1, ?_, Subtype.ext rfl⟩
                    rw [mem_fiberOf]
                    simp only [f, dite_eq_right x.2, hx]
                rw [hcard_eq, (Finset.mem_filter.mp g.2).2 j']
            ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_all⟩, hf0⟩⟩
          left_inv := fun f ↦ by
            ext x
            dsimp only
            split_ifs with hx
            · have hf0 : fiberOf f.1 0 = S := (Finset.mem_filter.mp f.2).2
              have h0 : f.1 x = 0 := mem_fiberOf.mp (hf0.symm ▸ hx)
              exact congrArg Fin.val h0.symm
            · simp [Fin.succ_pred]
          right_inv := fun g ↦ by
            ext x
            dsimp only
            simp only [dite_eq_right x.2, Fin.pred_succ] }
      have hcard_sub : Fintype.card {x : α // x ∉ S} = Fintype.card α - c 0 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]
      have hsum_succ : ∑ j : Fin m, (c ∘ Fin.succ) j = Fintype.card {x : α // x ∉ S} := by
        simp only [Function.comp_apply]
        omega
      rw [← Fintype.card_coe, Fintype.card_congr hequiv, Fintype.card_coe]
      exact card_maps_with_fiber_sizes (c ∘ Fin.succ) hsum_succ
    have hsum_succ : ∑ j : Fin m, (c ∘ Fin.succ) j = Fintype.card α - c 0 := by
      simp only [Function.comp_apply]
      omega
    have hcard_F : #F_set =
        (Fintype.card α).choose (c 0) * Nat.multinomial Finset.univ (c ∘ Fin.succ) := by
      rw [hsum_fib, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
      simp [S_set]
    rw [hcard_F, Nat.multinomial, Nat.multinomial, hc_sum, hsum_succ, Fin.prod_univ_succ,
      Nat.choose_eq_factorial_div_factorial hc0]
    simp only [Function.comp_apply]
    have hdvd : (∏ j : Fin m, (c j.succ)!) ∣ (Fintype.card α - c 0)! := by
      have hsum_succ' : ∑ j : Fin m, c j.succ = Fintype.card α - c 0 := by omega
      rw [← hsum_succ']
      exact Nat.prod_factorial_dvd_factorial_sum Finset.univ (c ∘ Fin.succ)
    have hdvd0 : (Fintype.card α - c 0)! ∣ (Fintype.card α)! / (c 0)! :=
      (Nat.dvd_div_iff_mul_dvd (Nat.factorial_dvd_factorial (by omega))).mpr
        (Nat.factorial_mul_factorial_dvd_factorial hc0)
    rw [← Nat.mul_div_assoc ((Fintype.card α)! / ((c 0)! * (Fintype.card α - c 0)!)) hdvd,
      ← Nat.div_div_eq_div_mul, Nat.div_mul_cancel hdvd0, Nat.div_div_eq_div_mul]

private def partitionOf {p m : ℕ} (f : Fin p → Fin m)
    (hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j)) :
    Finpartition (Finset.univ : Finset (Fin p)) where
  parts := Finset.univ.image (fiberOf f)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro C₁ hC₁ C₂ hC₂ hne
    rcases Finset.mem_image.mp hC₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨j₂, _, rfl⟩
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_fiberOf] at hx₁ hx₂
    exact hne (by rw [← hx₁, ← hx₂])
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and, mem_fiberOf, iff_true]
    exact ⟨f x, rfl⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hj
    have hpos := hf j
    rw [hj, Finset.card_empty] at hpos
    omega

private lemma fiberOf_injective {p m : ℕ} {f : Fin p → Fin m}
    (hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j)) :
    Function.Injective (fiberOf f) := by
  intro j₁ j₂ h
  have hpos : 0 < #(fiberOf f j₁) := hf j₁
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hx₂ : x ∈ fiberOf f j₂ := h ▸ hx
  rw [mem_fiberOf] at hx hx₂
  exact hx.symm.trans hx₂

private lemma card_partitionOf_parts {p m : ℕ} {f : Fin p → Fin m}
    (hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j)) :
    #(partitionOf f hf).parts = m := by
  rw [partitionOf, Finset.card_image_of_injective _ (fiberOf_injective hf),
    Finset.card_univ, Fintype.card_fin]

private lemma card_maps_inducing_partition {p m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p))) (hPm : #P.parts = m) :
    #((Finset.univ : Finset (Fin p → Fin m)).filter
      fun f ↦ ∃ hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j), partitionOf f hf = P) = m ! := by
  classical
  let F_P := (Finset.univ : Finset (Fin p → Fin m)).filter
    fun f ↦ ∃ hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j), partitionOf f hf = P
  have hequiv : F_P ≃ (Fin m ≃ P.parts) :=
    { toFun := fun f ↦
        have hf : ∀ j : Fin m, 1 ≤ #(fiberOf f.1 j) := (Finset.mem_filter.mp f.2).2.1
        have hP : partitionOf f.1 hf = P := (Finset.mem_filter.mp f.2).2.2
        let toF : Fin m → P.parts := fun j ↦
          ⟨fiberOf f.1 j, by
            rw [← hP]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        have hinj : Function.Injective toF := fun j₁ j₂ h ↦
          fiberOf_injective hf (congrArg Subtype.val h)
        have hcard : Fintype.card (Fin m) = Fintype.card P.parts := by
          rw [Fintype.card_fin, Fintype.card_coe, hPm]
        Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, hcard⟩)
      invFun := fun e ↦
        let f : Fin p → Fin m := fun x ↦ e.symm ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
        have hfib : ∀ j : Fin m, fiberOf f j = (e j).1 := fun j ↦ by
          ext x
          simp only [mem_fiberOf, f]
          constructor
          · intro h
            have heq := congrArg e h
            simp only [Equiv.apply_symm_apply] at heq
            have hval := congrArg Subtype.val heq
            dsimp only at hval
            rw [← hval]
            exact P.mem_part (Finset.mem_univ x)
          · intro hx
            have hpart : P.part x = (e j).1 :=
              P.eq_of_mem_parts (P.part_mem.2 (Finset.mem_univ x)) (e j).2
                (P.mem_part (Finset.mem_univ x)) hx
            have hsub : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = e j :=
              Subtype.ext hpart
            rw [hsub, Equiv.symm_apply_apply]
        have hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j) := fun j ↦ by
          rw [hfib j]
          refine Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr fun h ↦ ?_)
          have hbot : (⊥ : Finset (Fin p)) ∈ P.parts := by
            simpa [Finset.bot_eq_empty, h] using (e j).2
          exact P.bot_notMem hbot
        have hP : partitionOf f hf = P := by
          apply Finpartition.ext
          ext C
          simp only [partitionOf, Finset.mem_image, Finset.mem_univ, true_and, hfib]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2,
            fun hC ↦ ⟨e.symm ⟨C, hC⟩, by simp⟩⟩
        ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf, hP⟩⟩
      left_inv := fun f ↦ by
        ext x
        dsimp only
        have hf : ∀ j : Fin m, 1 ≤ #(fiberOf f.1 j) := (Finset.mem_filter.mp f.2).2.1
        have hP : partitionOf f.1 hf = P := (Finset.mem_filter.mp f.2).2.2
        let toF : Fin m → P.parts := fun j ↦
          ⟨fiberOf f.1 j, by
            rw [← hP]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
        have hinj : Function.Injective toF := fun j₁ j₂ h ↦
          fiberOf_injective hf (congrArg Subtype.val h)
        have hcard : Fintype.card (Fin m) = Fintype.card P.parts := by
          rw [Fintype.card_fin, Fintype.card_coe, hPm]
        let e := Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
          ⟨hinj, hcard⟩)
        suffices h_eq : e.symm ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ = f.1 x from
          congrArg Fin.val h_eq
        apply e.injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        dsimp only [e, toF, Equiv.ofBijective_apply]
        have hmem_part : fiberOf f.1 (f.1 x) ∈ P.parts := by
          rw [← hP]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (f.1 x))
        exact P.eq_of_mem_parts (P.part_mem.2 (Finset.mem_univ x)) hmem_part
          (P.mem_part (Finset.mem_univ x)) (mem_fiberOf.mpr rfl)
      right_inv := fun e ↦ by
        ext j y
        dsimp only
        have hfib : fiberOf (fun x ↦ e.symm ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩) j =
            (e j).1 := by
          ext x
          simp only [mem_fiberOf]
          constructor
          · intro h
            have heq := congrArg e h
            simp only [Equiv.apply_symm_apply] at heq
            have hval := congrArg Subtype.val heq
            dsimp only at hval
            rw [← hval]
            exact P.mem_part (Finset.mem_univ x)
          · intro hx
            have hpart : P.part x = (e j).1 :=
              P.eq_of_mem_parts (P.part_mem.2 (Finset.mem_univ x)) (e j).2
                (P.mem_part (Finset.mem_univ x)) hx
            have hsub : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = e j :=
              Subtype.ext hpart
            rw [hsub, Equiv.symm_apply_apply]
        change y ∈ fiberOf _ j ↔ y ∈ (e j).1
        rw [hfib] }
  rw [← Fintype.card_coe F_P, Fintype.card_congr hequiv]
  have e_parts : P.parts ≃ Fin m := Fintype.equivFinOfCardEq (by simp [hPm])
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) e_parts),
    Fintype.card_perm, Fintype.card_fin]

/-- Natural-number multinomial identity (Lemma 5.1): for `m, r ≥ 1` and `p ≥ r * m`,
`m! * S_r(p, m)` equals the sum of multinomial coefficients `p! / ((r + i_1)! ... (r + i_m)!)` over
all `m`-tuples `(i_1, ..., i_m)` summing to `p - r * m`. -/
theorem factorial_mul_associatedStirlingSecond_eq_sum_multinomial
    {m r p : ℕ} (hr : 1 ≤ r) (hp : r * m ≤ p) :
    m ! * Nat.stirlingSecondAssoc r p m =
      ∑ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) (p - r * m),
        (p ! / ∏ j : Fin m, (r + i j)!) := by
  classical
  let F := (Finset.univ : Finset (Fin p → Fin m)).filter
    fun f ↦ ∀ j : Fin m, r ≤ #(fiberOf f j)
  let P_set := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin p)))).filter
    fun P ↦ #P.parts = m ∧ ∀ C ∈ P.parts, r ≤ #C
  have hF_part : #F = m ! * Nat.stirlingSecondAssoc r p m := by
    have hmap : ∀ f ∈ F, ∀ hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j),
        partitionOf f hf ∈ P_set := by
      intro f hf hf1
      have hf' := (Finset.mem_filter.mp hf).2
      simp only [P_set, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨card_partitionOf_parts hf1, fun C hC ↦ ?_⟩
      rcases Finset.mem_image.mp hC with ⟨j, _, rfl⟩
      exact hf' j
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun f : Fin p → Fin m ↦
        if hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j) then partitionOf f hf else ⊥)
      (s := F) (t := P_set)
      (fun f hf ↦ by
        have hf' := (Finset.mem_filter.mp hf).2
        have hf1 : ∀ j : Fin m, 1 ≤ #(fiberOf f j) := fun j ↦ le_trans hr (hf' j)
        dsimp only
        rw [dite_eq_left hf1]
        exact hmap f hf hf1)
    rw [hsum]
    have hterm : ∀ P ∈ P_set,
        #(F.filter fun f ↦
          (if hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j) then partitionOf f hf else ⊥) = P) = m ! := by
      intro P hP
      have hP' := (Finset.mem_filter.mp hP).2
      have heq :
          (F.filter fun f ↦
            (if hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j) then partitionOf f hf else ⊥) = P) =
          (Finset.univ.filter fun f : Fin p → Fin m ↦
            ∃ hf : ∀ j : Fin m, 1 ≤ #(fiberOf f j), partitionOf f hf = P) := by
        ext f
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hf, heq⟩
          have hf1 : ∀ j : Fin m, 1 ≤ #(fiberOf f j) := fun j ↦ le_trans hr (hf j)
          rw [dite_eq_left hf1] at heq
          exact ⟨hf1, heq⟩
        · rintro ⟨hf1, rfl⟩
          refine ⟨fun j ↦ ?_, by rw [dite_eq_left hf1]⟩
          exact hP'.2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      rw [heq, card_maps_inducing_partition P hP'.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm,
      ← associatedStirlingSecond_def]
  have hF_comp :
      #F = ∑ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) (p - r * m),
        (p ! / ∏ j : Fin m, (r + i j)!) := by
    let I_set := Finset.piAntidiag (Finset.univ : Finset (Fin m)) (p - r * m)
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun f : Fin p → Fin m ↦ fun j : Fin m ↦ #(fiberOf f j) - r)
      (s := F) (t := I_set)
      (fun f hf ↦ by
        have hf' := (Finset.mem_filter.mp hf).2
        dsimp only [I_set]
        rw [Finset.mem_coe, Finset.mem_piAntidiag]
        refine ⟨?_, fun j _ ↦ Finset.mem_univ j⟩
        have htot : ∑ j : Fin m, (r + (#(fiberOf f j) - r)) = Fintype.card (Fin p) := by
          have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin m)),
              r + (#(fiberOf f j) - r) = #(fiberOf f j) := fun j _ ↦ by
            have := hf' j
            omega
          rw [Finset.sum_congr rfl hcongr, sum_card_fiberOf]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at htot
        rw [Nat.mul_comm m r] at htot
        omega)
    rw [hsum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_piAntidiag] at hi
    have hsum_c : ∑ j : Fin m, (r + i j) = p := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm, hi.1]
      omega
    have heq :
        (F.filter fun f ↦ (fun j : Fin m ↦ #(fiberOf f j) - r) = i) =
        (Finset.univ.filter fun f : Fin p → Fin m ↦ ∀ j : Fin m, #(fiberOf f j) = r + i j) := by
      ext f
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
      constructor
      · rintro ⟨hf, hsub⟩ j
        have := hf j
        have := hsub j
        omega
      · intro heq
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · rw [heq j]; omega
        · rw [heq j]; omega
    rw [heq, card_maps_with_fiber_sizes (fun j ↦ r + i j)
      (by simpa only [Fintype.card_fin] using hsum_c), Nat.multinomial, hsum_c]
  omega

/-- Real-valued multinomial identity (Lemma 5.1): for `m, r ≥ 1` and `p ≥ r * m`,
`S_r(p, m) = (p! / m!) * ∑_{i_1 + ... + i_m = p - r m} 1 / ((r + i_1)! ... (r + i_m)!)`. -/
theorem associatedStirlingSecond_eq_factorial_div_factorial_mul_sum
    {m r p : ℕ} (hr : 1 ≤ r) (hp : r * m ≤ p) :
    (Nat.stirlingSecondAssoc r p m : ℝ) =
      ((p ! : ℝ) / (m ! : ℝ)) *
        ∑ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) (p - r * m),
          (1 : ℝ) / ∏ j : Fin m, ((r + i j)! : ℝ) := by
  have hnat := congrArg (fun n : ℕ ↦ (n : ℝ))
    (factorial_mul_associatedStirlingSecond_eq_sum_multinomial hr hp)
  simp only [Nat.cast_mul, Nat.cast_sum] at hnat
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [div_mul_eq_mul_div, eq_div_iff hm_ne, mul_comm (Nat.stirlingSecondAssoc r p m : ℝ),
    hnat, mul_comm (p ! : ℝ), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_piAntidiag] at hi
  have hsum_c : ∑ j : Fin m, (r + i j) = p := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm, hi.1]
    omega
  have hdvd : (∏ j : Fin m, (r + i j)!) ∣ p ! := by
    rw [← hsum_c]
    exact Nat.prod_factorial_dvd_factorial_sum Finset.univ (fun j ↦ r + i j)
  have hmul :
      (∏ j : Fin m, ((r + i j)! : ℝ)) * ((p ! / ∏ j : Fin m, (r + i j)!) : ℕ) = (p ! : ℝ) := by
    have hnat' := congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.mul_div_cancel' hdvd)
    simpa only [Nat.cast_mul, Nat.cast_prod] using hnat'
  have hprod_ne : (∏ j : Fin m, ((r + i j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [one_div_mul_eq_div, eq_div_iff hprod_ne, mul_comm, hmul]

end MultinomialCounting

/-- Non-vacuity and positivity witness for $r$-associated Stirling numbers of the second kind:
for `1 ≤ r`, `1 ≤ m`, and `r * m ≤ p`, `0 < Nat.stirlingSecondAssoc r p m`, with concrete
nontrivial evaluation `Nat.stirlingSecondAssoc 2 5 2 = 10`. -/
theorem exists_associatedStirlingSecond_pos {r p m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hp : r * m ≤ p) :
    0 < Nat.stirlingSecondAssoc r p m ∧ Nat.stirlingSecondAssoc 2 5 2 = 10 := by
  refine ⟨Nat.stirlingSecondAssoc_pos hr hm (Nat.mul_comm r m ▸ hp), ?_⟩
  rw [Nat.stirlingSecondAssoc_two_left]
  decide

end Papers.arxiv_2601_08453
