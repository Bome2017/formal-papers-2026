/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.RealClosure.BudanFourier

/-!
# Auxiliary Budan–Fourier Root Bounds for arXiv:2608.26712

This module proves the open-interval Budan–Fourier root bound and the all-positive-derivatives
root-exclusion criterion used in Section 4 of Guo, Pan, Li, and Chen, *Signless Laplacian spectral
conditions for rainbow matchings in a collection of bipartite graphs* (`arXiv:2608.26712`, v2),
under standard Lean axioms.
-/

namespace Papers.arxiv_2608_26712

open Polynomial

public section

/-- On an open interval `(a, b)` whose endpoints are not roots of a nonzero real polynomial `f`,
the number of real roots of `f` in `(a, b)` (counted with multiplicity) is at most the drop in
sign variations of the derivative sequence from `a` to `b` and differs from it by an even
integer. -/
theorem budan_fourier_open_interval {f : ℝ[X]} (hf : f ≠ 0) {a b : ℝ} (hab : a < b)
    (ha : f.eval a ≠ 0) (hb : f.eval b ≠ 0) :
    (f.roots.filter fun r ↦ a < r ∧ r < b).card ≤
      TauCeti.Sturm.signVariationsAt (Polynomial.derivList f) a -
        TauCeti.Sturm.signVariationsAt (Polynomial.derivList f) b ∧
    Even (TauCeti.Sturm.signVariationsAt (Polynomial.derivList f) a -
        TauCeti.Sturm.signVariationsAt (Polynomial.derivList f) b -
        (f.roots.filter fun r ↦ a < r ∧ r < b).card) := by
  have hIoo_Icc :
      (f.roots.filter fun r ↦ a < r ∧ r < b) = (f.roots.filter fun r ↦ a ≤ r ∧ r ≤ b) := by
    refine Multiset.filter_congr fun r hr ↦ ?_
    have hra : r ≠ a := fun hEq ↦ ha (hEq ▸ (Polynomial.mem_roots hf).mp hr)
    have hrb : r ≠ b := fun hEq ↦ hb (hEq ▸ (Polynomial.mem_roots hf).mp hr)
    exact ⟨fun h ↦ ⟨le_of_lt h.1, le_of_lt h.2⟩,
      fun h ↦ ⟨lt_of_le_of_ne h.1 hra.symm, lt_of_le_of_ne h.2 hrb⟩⟩
  have hIcc_Ioc :
      (f.roots.filter fun r ↦ a ≤ r ∧ r ≤ b) = (f.roots.filter fun r ↦ a < r ∧ r ≤ b) := by
    refine Multiset.filter_congr fun r hr ↦ ?_
    have hra : r ≠ a := fun hEq ↦ ha (hEq ▸ (Polynomial.mem_roots hf).mp hr)
    exact ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 hra.symm, h.2⟩, fun h ↦ ⟨le_of_lt h.1, h.2⟩⟩
  rw [hIoo_Icc, hIcc_Ioc]
  exact Polynomial.budan_fourier_Ioc hf hab

private theorem signVariations_eq_zero_of_forall_pos {l : List ℝ} (h : ∀ x ∈ l, 0 < x) :
    List.signVariations l = 0 := by
  match l with
  | [] => simp
  | [_] => simp
  | a :: b :: as =>
    have ha : 0 < a := h a (by simp)
    have hb : 0 < b := h b (by simp)
    rw [List.signVariations_cons_cons_of_ne_zero as (ne_of_gt ha) (ne_of_gt hb)]
    have hsign : SignType.sign a = SignType.sign b := by
      rw [sign_pos ha, sign_pos hb]
    have hrec : List.signVariations (b :: as) = 0 :=
      signVariations_eq_zero_of_forall_pos fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp [hsign, hrec]

/-- If a nonzero real polynomial `f` and all of its derivatives up to `f.natDegree` are strictly
positive at `x₀`, then `f` has no real root `r ≥ x₀`. -/
theorem no_roots_ge_of_derivs_pos {f : ℝ[X]} (hf : f ≠ 0) {x₀ : ℝ}
    (hpos : ∀ j ≤ f.natDegree, 0 < (Polynomial.derivative^[j] f).eval x₀) :
    ∀ r : ℝ, x₀ ≤ r → ¬ f.IsRoot r := by
  intro r hle hr
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have h0 : 0 < f.eval x₀ := by simpa using hpos 0 (Nat.zero_le _)
    exact ne_of_gt h0 hr
  · have hsv0 : TauCeti.Sturm.signVariationsAt (Polynomial.derivList f) x₀ = 0 := by
      rw [TauCeti.Sturm.signVariationsAt_def]
      refine signVariations_eq_zero_of_forall_pos fun y hy ↦ ?_
      rw [List.mem_map] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨j, hj, rfl⟩ := Polynomial.mem_derivList.mp hp
      exact hpos j hj
    have hbound := Polynomial.budan_fourier_Ioc_le hf hlt
    rw [hsv0, Nat.zero_sub] at hbound
    have hmem : r ∈ f.roots.filter fun t ↦ x₀ < t ∧ t ≤ r := by
      rw [Multiset.mem_filter]
      exact ⟨(Polynomial.mem_roots hf).mpr hr, hlt, le_rfl⟩
    have hcard_pos : 0 < (f.roots.filter fun t ↦ x₀ < t ∧ t ≤ r).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨r, hmem⟩
    omega

end

end Papers.arxiv_2608_26712
