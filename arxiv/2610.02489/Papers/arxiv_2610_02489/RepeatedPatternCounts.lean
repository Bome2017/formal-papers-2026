module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassie Archer, Robert Laudone, "Pattern
   restricted parking functions with limited preferences", arXiv:2610.02489,
   https://arxiv.org/abs/2610.02489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2610_02489.RepeatedPatterns
public import TauCeti.Combinatorics.PlanarMatching.DyckWord

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.List.OfFn

/-!
# Specializations of Repeated-Pattern Avoidance for `{111}`-Avoiding Parking Functions

Formalizes the four specialized enumeration formulas from Section 6 (`\label{sec:1122}`) and
Table 1 (`\label{tab:111}`) of Archer and Laudone (`arXiv:2610.02489`), proved under standard Lean
axioms.

## Main declarations

- Noncrossing $\Lambda = \{1212, 2121\}$ (`avoidingTwoRegularWordsEquivPlanarMatching`,
  `multiPermAvoidingCount_1212_2121`, `avoidingCount_111_1212_2121`): $M_k = k! C_k$ and
  $p_n(111, 1212, 2121) = \sum_{k=0}^{\lfloor n/2 \rfloor} \frac{n!}{(k+1)!} a_{n,k}$.
- Nonnesting $\Lambda = \{1221, 2112\}$ (`nonnestingMatchingEquivDyckWord`,
  `avoidingTwoRegularWordsEquivNonnesting`, `multiPermAvoidingCount_1221_2112`,
  `avoidingCount_111_1221_2112`): explicit bijection between nonnesting perfect matchings on
  `Fin (2 * k)` and Dyck words of semilength `k`, giving $M_k = k! C_k$.
- Separated pairs $\Lambda = \{1122, 2211\}$ (`twoRegular_avoids_1122_2211_iff`,
  `avoidingTwoRegularWordsEquivProdPerm`, `multiPermAvoidingCount_1122_2211`,
  `avoidingCount_111_1122_2211`): $M_k(\{1122, 2211\}) = (k!)^2$.
- Combined $\Lambda = \{1221, 2112, 1212, 2121\}$ (`twoRegular_avoids_allCrossNest_iff`,
  `avoidingTwoRegularWordsEquivPerm`, `multiPermAvoidingCount_1221_2112_1212_2121`,
  `avoidingCount_111_all_crossing_nesting`): $M_k(\Lambda) = k!$.

## Source correspondence

* `Pattern-restricted-parking-functions.tex`:
  Section 6 (`\label{sec:1122}`), lines 364–437 (Table `\ref{tab:111}` and the three
  specialized avoidance theorems following Theorem `\ref{thm: repeatedAvoidance}`).
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics

/-! ### Shared combinatorial and arithmetic helpers -/

section Helpers

private theorem orderIsoOfFin_congr {α : Type*} [LinearOrder α] {s t : Finset α}
    {m n : ℕ} (hs : s.card = m) (ht : t.card = n) (hst : s = t) (hmn : m = n) (i : Fin m) :
    (s.orderIsoOfFin hs i).1 = (t.orderIsoOfFin ht (i.cast hmn)).1 := by
  subst hst; subst hmn; rfl

private theorem count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → α) (a : α) :
    (List.ofFn f).count a = (Finset.univ.filter fun i : Fin n ↦ f i = a).card := by
  rw [← List.take_length (l := List.ofFn f), List.length_ofFn, List.count_take_ofFn]
  congr 1; ext i; simp

private theorem strictMono_fin_le {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) (t : Fin k) :
    t ≤ f t := by
  obtain ⟨m, hm⟩ := t
  induction m with
  | zero => exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  | succ m ih => exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt
      (ih (Nat.lt_of_succ_lt hm)) (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m)))))

private theorem strictMono_fin_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f)
    (t : Fin k) : f t = t := by
  let e : Fin k ≃ Fin k := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf.injective, rfl⟩)
  have he_inv : StrictMono e.symm := fun a b hab ↦ lt_of_not_ge fun hle ↦ by
    have hle' : e (e.symm b) ≤ e (e.symm a) := hf.monotone hle
    rw [e.apply_symm_apply, e.apply_symm_apply] at hle'; exact hab.not_ge hle'
  have h2 : e (e.symm (f t)) ≤ e.symm (e t) := by
    rw [e.apply_symm_apply]; exact strictMono_fin_le he_inv (f t)
  rw [e.apply_symm_apply, e.symm_apply_apply] at h2
  exact le_antisymm h2 (strictMono_fin_le hf t)

private theorem card_fin_filter_lt_nat {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter fun s : Fin k ↦ s.1 < m).card = m :=
  (Finset.card_bij (fun s _ ↦ s.1)
    (fun _ hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)).trans
    (Finset.card_range m)

private noncomputable def avoidingTwoRegularEquivMatchingProd {k : ℕ} {Λ : Set (List ℕ)}
    {P : TauCeti.PerfectMatching (Fin (2 * k)) → Prop}
    (hiff : ∀ (w : Fin (2 * k) → Fin k) (hw : w ∈ twoRegularWords k),
      (∀ σ ∈ Λ, AvoidsList w σ) ↔ P (twoRegularMatching w hw)) :
    {w // w ∈ avoidingTwoRegularWords k Λ} ≃
      {D : TauCeti.PerfectMatching (Fin (2 * k)) // P D} × Equiv.Perm (Fin k) where
  toFun w :=
    let hw := mem_twoRegularWords.mpr (mem_avoidingTwoRegularWords.mp w.2).1
    have hP : P (twoRegularWordsEquivMatchingPerm k ⟨w.1, hw⟩).1 := by
      rw [twoRegularWordsEquivMatchingPerm_apply_fst]
      exact (hiff w.1 hw).mp (mem_avoidingTwoRegularWords.mp w.2).2
    (⟨(twoRegularWordsEquivMatchingPerm k ⟨w.1, hw⟩).1, hP⟩,
      (twoRegularWordsEquivMatchingPerm k ⟨w.1, hw⟩).2)
  invFun p :=
    let w := (twoRegularWordsEquivMatchingPerm k).symm (p.1.1, p.2)
    have hw : ∀ σ ∈ Λ, AvoidsList w.1 σ := (hiff w.1 w.2).mpr (by
      dsimp only [w]; rw [twoRegularMatching_symm]; exact p.1.2)
    ⟨w.1, mem_avoidingTwoRegularWords.mpr ⟨mem_twoRegularWords.mp w.2, hw⟩⟩
  left_inv w := by
    ext1; dsimp only
    exact congrArg Subtype.val ((twoRegularWordsEquivMatchingPerm k).symm_apply_apply
      ⟨w.1, mem_twoRegularWords.mpr (mem_avoidingTwoRegularWords.mp w.2).1⟩)
  right_inv := fun ⟨⟨D, _⟩, π⟩ ↦ by
    dsimp only; have hr := (twoRegularWordsEquivMatchingPerm k).apply_symm_apply (D, π)
    exact Prod.ext (Subtype.ext (Prod.ext_iff.mp hr).1) (Prod.ext_iff.mp hr).2

private theorem avoidingCount_111_repeated_eq {n : ℕ} {Λ : Set (List ℕ)}
    (hΛ : ∀ σ ∈ Λ, σ.Perm [1, 1, 2, 2]) {f : ℕ → ℕ}
    (hf : ∀ k, multiPermAvoidingCount k Λ = f k) :
    avoidingCount n (insert pat111 Λ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        f k * (n - 2 * k).factorial * n.choose (2 * k) * dyckDoubleCount n k := by
  rw [avoidingCount_111_repeated_eq_sum n Λ hΛ]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k]

/-- For `2 * k ≤ n`, `(k + 1)!` divides `n!`. -/
theorem succ_factorial_dvd_factorial {n k : ℕ} (hk : 2 * k ≤ n) :
    (k + 1).factorial ∣ n.factorial := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · obtain rfl : k = 0 := by omega
    simp
  · exact Nat.factorial_dvd_factorial (by omega)

private theorem avoidingCount_111_catalan_eq {n : ℕ} {Λ : Set (List ℕ)}
    (hΛ : ∀ σ ∈ Λ, σ.Perm [1, 1, 2, 2])
    (hcnt : ∀ k, multiPermAvoidingCount k Λ = k.factorial * catalan k) :
    avoidingCount n (insert pat111 Λ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (n.factorial / (k + 1).factorial) * dyckDoubleCount n k := by
  rw [avoidingCount_111_repeated_eq hΛ hcnt]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 * k ≤ n := by have := Finset.mem_range.mp hk; omega
  have h1 : (k + 1) * catalan k * k.factorial * k.factorial = (2 * k).factorial := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
    have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rwa [show 2 * k - k = k by omega] at hch
  have hmul : k.factorial * catalan k * (n - 2 * k).factorial * n.choose (2 * k) *
      (k + 1).factorial = n.factorial := by
    rw [Nat.factorial_succ]
    calc k.factorial * catalan k * (n - 2 * k).factorial * n.choose (2 * k) *
            ((k + 1) * k.factorial)
        = (k + 1) * catalan k * k.factorial * k.factorial *
            (n - 2 * k).factorial * n.choose (2 * k) := by ring
      _ = n.choose (2 * k) * (2 * k).factorial * (n - 2 * k).factorial := by rw [h1]; ring
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hk2
  rw [(Nat.div_eq_of_eq_mul_left (Nat.factorial_pos (k + 1)) hmul.symm).symm]

private theorem avoidingCount_111_catalan_rat_eq {n : ℕ} {Λ : Set (List ℕ)}
    (hΛ : ∀ σ ∈ Λ, σ.Perm [1, 1, 2, 2])
    (hcnt : ∀ k, multiPermAvoidingCount k Λ = k.factorial * catalan k) :
    (avoidingCount n (insert pat111 Λ) : ℚ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((n.factorial : ℚ) / ((k + 1).factorial : ℚ)) * (dyckDoubleCount n k : ℚ) := by
  rw [avoidingCount_111_catalan_eq hΛ hcnt]; push_cast
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, hm⟩ := succ_factorial_dvd_factorial (n := n) (k := k)
    (by have := Finset.mem_range.mp hk; omega)
  have hpos := Nat.factorial_pos (k + 1)
  rw [hm, Nat.mul_div_cancel_left _ hpos]; push_cast
  have hne : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  field_simp

end Helpers

/-! ### Noncrossing case: $\Lambda = \{1212, 2121\}$ -/

section Noncrossing

/-- Bijection between 2-regular words on `Fin k` avoiding `{1212, 2121}` and pairs of a planar
matching on `2 * k` points and a permutation in `Equiv.Perm (Fin k)`. -/
noncomputable def avoidingTwoRegularWordsEquivPlanarMatching (k : ℕ) :
    {w // w ∈ avoidingTwoRegularWords k {pat1212, pat2121}} ≃
      TauCeti.PlanarMatching (2 * k) × Equiv.Perm (Fin k) :=
  avoidingTwoRegularEquivMatchingProd fun _ hw ↦ twoRegular_avoids_1212_2121_iff_isNoncrossing hw

/-- The underlying matching of `avoidingTwoRegularWordsEquivPlanarMatching` is
`twoRegularMatching`. -/
@[simp]
theorem avoidingTwoRegularWordsEquivPlanarMatching_apply_fst {k : ℕ}
    (w : {w // w ∈ avoidingTwoRegularWords k {pat1212, pat2121}}) :
    ((avoidingTwoRegularWordsEquivPlanarMatching k w).1 :
      TauCeti.PerfectMatching (Fin (2 * k))) =
      twoRegularMatching w.1 (mem_twoRegularWords.mpr (mem_avoidingTwoRegularWords.mp w.2).1) := by
  simp [avoidingTwoRegularWordsEquivPlanarMatching, avoidingTwoRegularEquivMatchingProd]

/-- The number of 2-regular words on `Fin k` avoiding `{1212, 2121}` is `k! * catalan k`. -/
theorem multiPermAvoidingCount_1212_2121 (k : ℕ) :
    multiPermAvoidingCount k {pat1212, pat2121} = k.factorial * catalan k := by
  rw [multiPermAvoidingCount_def, ← Fintype.card_coe,
    Fintype.card_congr (avoidingTwoRegularWordsEquivPlanarMatching k), Fintype.card_prod,
    ← Nat.card_eq_fintype_card, TauCeti.PlanarMatching.card_planarMatching, Fintype.card_perm,
    Fintype.card_fin, mul_comm]

/-- For `n ≥ 1`, the number of `{111, 1212, 2121}`-avoiding parking functions of length `n`
equals $\sum_{k=0}^{\lfloor n/2 \rfloor} \frac{n!}{(k+1)!} a_{n,k}$. -/
theorem avoidingCount_111_1212_2121 (n : ℕ) (_hn : 1 ≤ n) :
    avoidingCount n {pat111, pat1212, pat2121} =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (n.factorial / (k + 1).factorial) * dyckDoubleCount n k :=
  avoidingCount_111_catalan_eq (fun _ hσ ↦ by rcases hσ with rfl | rfl <;> decide)
    multiPermAvoidingCount_1212_2121

/-- Rational-valued form of the enumeration of `{111, 1212, 2121}`-avoiding parking
functions. -/
theorem avoidingCount_111_1212_2121_rat (n : ℕ) (_hn : 1 ≤ n) :
    (avoidingCount n {pat111, pat1212, pat2121} : ℚ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((n.factorial : ℚ) / ((k + 1).factorial : ℚ)) * (dyckDoubleCount n k : ℚ) :=
  avoidingCount_111_catalan_rat_eq (fun _ hσ ↦ by rcases hσ with rfl | rfl <;> decide)
    multiPermAvoidingCount_1212_2121

end Noncrossing

/-! ### Nonnesting case: $\Lambda = \{1221, 2112\}$ -/

section Nonnesting

private def matchingDyckStep {k : ℕ} (D : TauCeti.PerfectMatching (Fin k)) (i : Fin k) :
    DyckStep :=
  if i < D.val i then DyckStep.U else DyckStep.D

private theorem matchingDyckStep_eq_U_iff {k : ℕ} {D : TauCeti.PerfectMatching (Fin k)}
    {i : Fin k} : matchingDyckStep D i = DyckStep.U ↔ i < D.val i := by
  dsimp only [matchingDyckStep]; split_ifs with h <;> simp [h]

private theorem matchingDyckStep_eq_D_iff {k : ℕ} {D : TauCeti.PerfectMatching (Fin k)}
    {i : Fin k} : matchingDyckStep D i = DyckStep.D ↔ D.val i < i := by
  dsimp only [matchingDyckStep]; split_ifs with h
  · simp [h.not_gt]
  · simp [(not_lt.mp h).lt_of_ne (D.apply_ne i)]

private theorem card_compl_leftEndpoints {k : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * k))) :
    (leftEndpoints D)ᶜ.card = k := by
  rw [Finset.card_compl, Fintype.card_fin, card_leftEndpoints D]; omega

private def matchingToDyckWord {k : ℕ} (D : TauCeti.PerfectMatching (Fin (2 * k))) :
    { p : DyckWord // p.semilength = k } :=
  have hU : (List.ofFn (matchingDyckStep D)).count DyckStep.U = k := by
    rw [count_ofFn_eq_card_filter]; convert card_leftEndpoints D using 2; ext _
    simp [mem_leftEndpoints, matchingDyckStep_eq_U_iff]
  have hD : (List.ofFn (matchingDyckStep D)).count DyckStep.D = k := by
    rw [count_ofFn_eq_card_filter]; convert card_compl_leftEndpoints D using 2; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      mem_leftEndpoints, matchingDyckStep_eq_D_iff]
    exact ⟨fun h hlt ↦ hlt.asymm h, fun h ↦ (not_lt.mp h).lt_of_ne (D.apply_ne i)⟩
  ⟨⟨List.ofFn (matchingDyckStep D), hU.trans hD.symm, fun j ↦ by
    rw [List.count_take_ofFn, List.count_take_ofFn]
    refine Finset.card_le_card_of_injOn D.val (fun a ha ↦ ?_) D.val.injective.injOn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      matchingDyckStep_eq_D_iff, matchingDyckStep_eq_U_iff, D.apply_apply] at ha ⊢
    exact ⟨lt_trans (Fin.lt_def.mp ha.2) ha.1, ha.2⟩⟩, hU⟩

private def dyckStepAt {k : ℕ} (p : { p : DyckWord // p.semilength = k })
    (i : Fin (2 * k)) : DyckStep :=
  p.1.toList[i.1]'(by rw [← DyckWord.two_mul_semilength_eq_length, p.2]; exact i.isLt)

private theorem list_ofFn_dyckStepAt {k : ℕ} (p : { p : DyckWord // p.semilength = k }) :
    List.ofFn (dyckStepAt p) = p.1.toList :=
  List.ext_getElem (by rw [List.length_ofFn, ← DyckWord.two_mul_semilength_eq_length, p.2])
    fun _ _ _ ↦ by simp [dyckStepAt]

private def dyckLeftSet {k : ℕ} (p : { p : DyckWord // p.semilength = k }) :
    Finset (Fin (2 * k)) :=
  Finset.univ.filter fun i ↦ dyckStepAt p i = DyckStep.U

private theorem card_dyckLeftSet {k : ℕ} (p : { p : DyckWord // p.semilength = k }) :
    (dyckLeftSet p).card = k := by
  dsimp only [dyckLeftSet]; rw [← count_ofFn_eq_card_filter, list_ofFn_dyckStepAt]; exact p.2

private theorem card_compl_dyckLeftSet {k : ℕ} (p : { p : DyckWord // p.semilength = k }) :
    (dyckLeftSet p)ᶜ.card = k := by
  rw [Finset.card_compl, Fintype.card_fin, card_dyckLeftSet p]; omega

private theorem dyck_isoL_lt_isoR {k : ℕ} (p : { p : DyckWord // p.semilength = k })
    (t : Fin k) :
    ((dyckLeftSet p).orderIsoOfFin (card_dyckLeftSet p) t).1 <
      ((dyckLeftSet p)ᶜ.orderIsoOfFin (card_compl_dyckLeftSet p) t).1 := by
  let isoL := (dyckLeftSet p).orderIsoOfFin (card_dyckLeftSet p)
  let isoR := (dyckLeftSet p)ᶜ.orderIsoOfFin (card_compl_dyckLeftSet p)
  change (isoL t).1 < (isoR t).1; by_contra hge
  have hlt : (isoR t).1 < (isoL t).1 := lt_of_le_of_ne (not_lt.mp hge) fun h ↦
    (Finset.mem_compl.mp (isoR t).2) (h ▸ (isoL t).2)
  let m : ℕ := (isoR t).1.1 + 1
  have hD : t.1 + 1 ≤ (p.1.toList.take m).count DyckStep.D := by
    rw [← list_ofFn_dyckStepAt p, List.count_take_ofFn,
      ← card_fin_filter_lt_nat (m := t.1 + 1) t.isLt]
    refine Finset.card_le_card_of_injOn (fun s ↦ (isoR s).1) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ isoR.injective (Subtype.ext h))
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    refine ⟨Nat.lt_succ_of_le (Fin.le_def.mp (isoR.monotone (Nat.lt_succ_iff.mp hs))), ?_⟩
    rcases (dyckStepAt p (isoR s).1).dichotomy with hU | hD'
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩ :
        (isoR s).1 ∈ dyckLeftSet p) (Finset.mem_compl.mp (isoR s).2)
    · exact hD'
  have hU : (p.1.toList.take m).count DyckStep.U ≤ t.1 := by
    rw [← list_ofFn_dyckStepAt p, List.count_take_ofFn,
      ← card_fin_filter_lt_nat (m := t.1) t.isLt.le]
    have hsub : (Finset.univ.filter fun i : Fin (2 * k) ↦
        i.1 < m ∧ dyckStepAt p i = DyckStep.U) ⊆
        (Finset.univ.filter fun s : Fin k ↦ s.1 < t.1).image (fun s ↦ (isoL s).1) := by
      intro i hi; rw [Finset.mem_filter] at hi
      let s := isoL.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.2⟩⟩
      have hsi : (isoL s).1 = i := congrArg Subtype.val (isoL.apply_symm_apply _)
      exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isoL.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (hsi ▸
          lt_of_le_of_lt (Fin.le_def.mpr (Nat.lt_succ_iff.mp hi.2.1)) hlt))⟩, hsi⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hp := p.1.count_D_le_count_U m; omega

private def dyckSplit {k : ℕ} (p : { p : DyckWord // p.semilength = k }) :
    Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  let isoL := (dyckLeftSet p).orderIsoOfFin (card_dyckLeftSet p)
  let isoR := (dyckLeftSet p)ᶜ.orderIsoOfFin (card_compl_dyckLeftSet p)
  { toFun := Sum.elim (fun t ↦ (isoL t).1) (fun t ↦ (isoR t).1)
    invFun := fun i ↦ if hi : i ∈ dyckLeftSet p then Sum.inl (isoL.symm ⟨i, hi⟩)
      else Sum.inr (isoR.symm ⟨i, Finset.mem_compl.mpr hi⟩)
    left_inv := fun x ↦ by
      rcases x with t | t
      · simp only [Sum.elim_inl, (isoL t).2, ↓reduceDIte, isoL.symm_apply_apply]
      · have hnot : (isoR t).1 ∉ dyckLeftSet p := Finset.mem_compl.mp (isoR t).2
        simp only [Sum.elim_inr, hnot, ↓reduceDIte, isoR.symm_apply_apply]
    right_inv := fun i ↦ by
      dsimp only; split_ifs with hi
      · exact congrArg Subtype.val (isoL.apply_symm_apply ⟨i, hi⟩)
      · exact congrArg Subtype.val (isoR.apply_symm_apply ⟨i, Finset.mem_compl.mpr hi⟩) }

private def dyckPairPerm {k : ℕ} (p : { p : DyckWord // p.semilength = k }) :
    Equiv.Perm (Fin (2 * k)) :=
  (dyckSplit p).symm.trans ((Equiv.sumComm _ _).trans (dyckSplit p))

private theorem dyckPairPerm_inl {k : ℕ} (p : { p : DyckWord // p.semilength = k }) (t : Fin k) :
    dyckPairPerm p (dyckSplit p (Sum.inl t)) = dyckSplit p (Sum.inr t) := by
  simp [dyckPairPerm]

private theorem dyckPairPerm_inr {k : ℕ} (p : { p : DyckWord // p.semilength = k }) (t : Fin k) :
    dyckPairPerm p (dyckSplit p (Sum.inr t)) = dyckSplit p (Sum.inl t) := by
  simp [dyckPairPerm]

private theorem dyckPairPerm_lt_iff {k : ℕ} (p : { p : DyckWord // p.semilength = k })
    (i : Fin (2 * k)) : i < dyckPairPerm p i ↔ i ∈ dyckLeftSet p := by
  obtain ⟨t | t, rfl⟩ := (dyckSplit p).surjective i
  · rw [dyckPairPerm_inl]
    exact ⟨fun _ ↦ ((dyckLeftSet p).orderIsoOfFin (card_dyckLeftSet p) t).2,
      fun _ ↦ dyck_isoL_lt_isoR p t⟩
  · rw [dyckPairPerm_inr]
    exact ⟨fun hlt ↦ absurd hlt (dyck_isoL_lt_isoR p t).not_gt,
      fun hmem ↦ absurd hmem (Finset.mem_compl.mp
        ((dyckLeftSet p)ᶜ.orderIsoOfFin (card_compl_dyckLeftSet p) t).2)⟩

private theorem dyckPairPerm_involutive {k : ℕ} (p : { p : DyckWord // p.semilength = k }) :
    Function.Involutive (dyckPairPerm p) := fun i ↦ by
  dsimp only [dyckPairPerm]; simp

private theorem dyckPairPerm_ne {k : ℕ} (p : { p : DyckWord // p.semilength = k })
    (i : Fin (2 * k)) : dyckPairPerm p i ≠ i := by
  obtain ⟨t | t, rfl⟩ := (dyckSplit p).surjective i
  · rw [dyckPairPerm_inl]; exact (dyckSplit p).injective.ne (by simp)
  · rw [dyckPairPerm_inr]; exact (dyckSplit p).injective.ne (by simp)

private def dyckWordToNonnesting {k : ℕ} (p : { p : DyckWord // p.semilength = k }) :
    {D : TauCeti.PerfectMatching (Fin (2 * k)) //
      ∀ a b : Fin (2 * k), a < b → b < D.val b → ¬ D.val b < D.val a} :=
  ⟨TauCeti.PerfectMatching.ofInvolutive (dyckPairPerm_involutive p) (dyckPairPerm_ne p),
    fun a b hab hbb hba ↦ by
      simp only [TauCeti.PerfectMatching.ofInvolutive_apply] at hbb hba
      obtain ⟨t₂ | t₂, rfl⟩ := (dyckSplit p).surjective b
      · obtain ⟨t₁ | t₁, rfl⟩ := (dyckSplit p).surjective a
        · rw [dyckPairPerm_inl, dyckPairPerm_inl] at hba
          exact lt_asymm (((dyckLeftSet p)ᶜ.orderIsoOfFin
            (card_compl_dyckLeftSet p)).strictMono (((dyckLeftSet p).orderIsoOfFin
              (card_dyckLeftSet p)).lt_iff_lt.mp (Subtype.coe_lt_coe.mp hab))) hba
        · rw [dyckPairPerm_inr] at hba
          exact lt_asymm ((dyck_isoL_lt_isoR p t₁).trans (hab.trans hbb)) hba
      · exact (Finset.mem_compl.mp (((dyckLeftSet p)ᶜ.orderIsoOfFin
          (card_compl_dyckLeftSet p)) t₂).2) ((dyckPairPerm_lt_iff p _).mp hbb)⟩

private theorem nonnesting_isoL_apply {k : ℕ}
    (D : {D : TauCeti.PerfectMatching (Fin (2 * k)) //
      ∀ a b : Fin (2 * k), a < b → b < D.val b → ¬ D.val b < D.val a}) (t : Fin k) :
    D.1.val ((leftEndpoints D.1).orderIsoOfFin (card_leftEndpoints D.1) t).1 =
      ((leftEndpoints D.1)ᶜ.orderIsoOfFin (card_compl_leftEndpoints D.1) t).1 := by
  let isoL := (leftEndpoints D.1).orderIsoOfFin (card_leftEndpoints D.1)
  let isoR := (leftEndpoints D.1)ᶜ.orderIsoOfFin (card_compl_leftEndpoints D.1)
  have hmem (s : Fin k) : D.1.val (isoL s).1 ∈ (leftEndpoints D.1)ᶜ := by
    rw [Finset.mem_compl, mem_leftEndpoints, D.1.apply_apply, not_lt]
    exact (mem_leftEndpoints.mp (isoL s).2).le
  let f : Fin k → Fin k := fun s ↦ isoR.symm ⟨D.1.val (isoL s).1, hmem s⟩
  have hf : StrictMono f := fun s₁ s₂ hst ↦ isoR.symm.strictMono (Subtype.mk_lt_mk.mpr (by
    have hab : (isoL s₁).1 < (isoL s₂).1 := isoL.strictMono hst
    exact lt_of_le_of_ne (not_lt.mp (D.2 _ _ hab (mem_leftEndpoints.mp (isoL s₂).2)))
      fun heq ↦ hab.ne (D.1.val.injective heq)))
  have hres := congrArg (fun x ↦ (isoR x).1) (strictMono_fin_eq_id hf t)
  change (isoR (isoR.symm ⟨D.1.val (isoL t).1, hmem t⟩)).1 = (isoR t).1 at hres
  rwa [congrArg Subtype.val (isoR.apply_symm_apply ⟨D.1.val (isoL t).1, hmem t⟩)] at hres

/-- Explicit bijection between nonnesting perfect matchings on `Fin (2 * k)` and Dyck words of
semilength `k`. -/
def nonnestingMatchingEquivDyckWord (k : ℕ) :
    {D : TauCeti.PerfectMatching (Fin (2 * k)) //
      ∀ a b : Fin (2 * k), a < b → b < D.val b → ¬ D.val b < D.val a} ≃
      { p : DyckWord // p.semilength = k } where
  toFun D := matchingToDyckWord D.1
  invFun p := dyckWordToNonnesting p
  left_inv D := by
    symm; refine Subtype.ext (TauCeti.PerfectMatching.ext_of_eqOn (s := leftEndpoints D.1)
      (fun a ha ↦ mem_leftEndpoints.mpr (by
        rw [D.1.apply_apply]; rw [Finset.mem_coe, mem_leftEndpoints] at ha
        exact (not_lt.mp ha).lt_of_ne (D.1.apply_ne a)))
      fun a ha ↦ ?_)
    let p := matchingToDyckWord D.1
    have hset : dyckLeftSet p = leftEndpoints D.1 := by
      ext i; simp [dyckLeftSet, dyckStepAt, p, matchingToDyckWord, matchingDyckStep_eq_U_iff,
        mem_leftEndpoints]
    have ha' : a ∈ dyckLeftSet p := hset.symm ▸ ha
    let isoLp := (dyckLeftSet p).orderIsoOfFin (card_dyckLeftSet p)
    let isoLD := (leftEndpoints D.1).orderIsoOfFin (card_leftEndpoints D.1)
    let t := isoLp.symm ⟨a, ha'⟩
    have hta : (isoLD t).1 = a := by
      have h1 := orderIsoOfFin_congr (card_dyckLeftSet p) (card_leftEndpoints D.1) hset rfl t
      simp only [Fin.cast_refl, id_eq] at h1
      rw [← h1]; exact congrArg Subtype.val (isoLp.apply_symm_apply ⟨a, ha'⟩)
    have hR : ((dyckLeftSet p)ᶜ.orderIsoOfFin (card_compl_dyckLeftSet p) t).1 =
        ((leftEndpoints D.1)ᶜ.orderIsoOfFin (card_compl_leftEndpoints D.1) t).1 := by
      simpa only [Fin.cast_refl, id_eq] using orderIsoOfFin_congr
        (card_compl_dyckLeftSet p) (card_compl_leftEndpoints D.1) (congrArg _ hset) rfl t
    change D.1.val a = (dyckWordToNonnesting p).1.val a
    rw [show (dyckWordToNonnesting p).1.val a = dyckPairPerm p a from
      TauCeti.PerfectMatching.ofInvolutive_apply _ _ a]
    have haL : a = dyckSplit p (Sum.inl t) :=
      (congrArg Subtype.val (isoLp.apply_symm_apply ⟨a, ha'⟩)).symm
    conv_rhs => rw [haL, dyckPairPerm_inl]
    rw [← hta, nonnesting_isoL_apply D t, ← hR]; rfl
  right_inv p := by
    ext1; apply DyckWord.ext
    change List.ofFn (matchingDyckStep (dyckWordToNonnesting p).1) = p.1.toList
    rw [← list_ofFn_dyckStepAt p]; congr 1; funext i
    have hlt : i < (dyckWordToNonnesting p).1.val i ↔ dyckStepAt p i = DyckStep.U := by
      rw [show (dyckWordToNonnesting p).1.val i = dyckPairPerm p i from
        TauCeti.PerfectMatching.ofInvolutive_apply _ _ i, dyckPairPerm_lt_iff]
      simp [dyckLeftSet]
    rcases (dyckStepAt p i).dichotomy with h | h
    · rw [h]; exact matchingDyckStep_eq_U_iff.mpr (hlt.mpr h)
    · rw [h, matchingDyckStep_eq_D_iff]; by_contra hle
      have hU := hlt.mp ((not_lt.mp hle).lt_of_ne ((dyckWordToNonnesting p).1.apply_ne i).symm)
      rw [h] at hU; exact absurd hU (by decide)

/-- The Dyck word associated to a nonnesting perfect matching records `U` at left endpoints and `D`
at right endpoints. -/
@[simp]
theorem toList_nonnestingMatchingEquivDyckWord (k : ℕ)
    (D : {D : TauCeti.PerfectMatching (Fin (2 * k)) //
      ∀ a b : Fin (2 * k), a < b → b < D.val b → ¬ D.val b < D.val a}) :
    (nonnestingMatchingEquivDyckWord k D).1.toList =
      List.ofFn fun i : Fin (2 * k) ↦ if i < D.1.val i then DyckStep.U else DyckStep.D := by
  rfl

/-- Bijection between 2-regular words on `Fin k` avoiding `{1221, 2112}` and pairs of a
nonnesting perfect matching on `2 * k` points and a permutation in `Equiv.Perm (Fin k)`. -/
noncomputable def avoidingTwoRegularWordsEquivNonnesting (k : ℕ) :
    {w // w ∈ avoidingTwoRegularWords k {pat1221, pat2112}} ≃
      {D : TauCeti.PerfectMatching (Fin (2 * k)) //
        ∀ a b : Fin (2 * k), a < b → b < D.val b → ¬ D.val b < D.val a} ×
        Equiv.Perm (Fin k) :=
  avoidingTwoRegularEquivMatchingProd fun _ hw ↦ by
    rw [twoRegular_avoids_1221_2112_iff_nonnesting hw]

/-- The number of 2-regular words on `Fin k` avoiding `{1221, 2112}` is `k! * catalan k`. -/
theorem multiPermAvoidingCount_1221_2112 (k : ℕ) :
    multiPermAvoidingCount k {pat1221, pat2112} = k.factorial * catalan k := by
  rw [multiPermAvoidingCount_def, ← Fintype.card_coe,
    Fintype.card_congr ((avoidingTwoRegularWordsEquivNonnesting k).trans
      (Equiv.prodCongr (nonnestingMatchingEquivDyckWord k) (Equiv.refl _))),
    Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan k,
    Fintype.card_perm, Fintype.card_fin, mul_comm]

/-- For `n ≥ 1`, the number of `{111, 1221, 2112}`-avoiding parking functions of length `n`
equals $\sum_{k=0}^{\lfloor n/2 \rfloor} \frac{n!}{(k+1)!} a_{n,k}$. -/
theorem avoidingCount_111_1221_2112 (n : ℕ) (_hn : 1 ≤ n) :
    avoidingCount n {pat111, pat1221, pat2112} =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (n.factorial / (k + 1).factorial) * dyckDoubleCount n k :=
  avoidingCount_111_catalan_eq (fun _ hσ ↦ by rcases hσ with rfl | rfl <;> decide)
    multiPermAvoidingCount_1221_2112

/-- Rational-valued form of the enumeration of `{111, 1221, 2112}`-avoiding parking
functions. -/
theorem avoidingCount_111_1221_2112_rat (n : ℕ) (_hn : 1 ≤ n) :
    (avoidingCount n {pat111, pat1221, pat2112} : ℚ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        ((n.factorial : ℚ) / ((k + 1).factorial : ℚ)) * (dyckDoubleCount n k : ℚ) :=
  avoidingCount_111_catalan_rat_eq (fun _ hσ ↦ by rcases hσ with rfl | rfl <;> decide)
    multiPermAvoidingCount_1221_2112

end Nonnesting

/-! ### Separated pairs case: $\Lambda = \{1122, 2211\}$ -/

section SeparatedPairs

private def halfEquiv (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
  finSumFinEquiv.trans (finCongr (two_mul k).symm)

private theorem not_avoids_1122_or_2211 {k : ℕ} {w : Fin (2 * k) → Fin k}
    {i₁ i₂ j₁ j₂ : Fin (2 * k)} (h01 : i₁ < i₂) (h12 : i₂ < j₁) (h23 : j₁ < j₂)
    (hi : w i₁ = w i₂) (hj : w j₁ = w j₂) (hne : w i₁ ≠ w j₁)
    (haw : ∀ σ ∈ ({pat1122, pat2211} : Set (List ℕ)), AvoidsList w σ) : False := by
  let e : Fin 4 → Fin (2 * k) := ![i₁, i₂, j₁, j₂]
  have he : StrictMono e := Fin.strictMono_iff_lt_succ.mpr fun r ↦ by
    fin_cases r <;> dsimp [e] <;> assumption
  rcases lt_trichotomy (w i₁) (w j₁) with hlt | heq | hgt
  · refine (avoidsList_iff.mp (haw pat1122 (Set.mem_insert _ _))) ⟨e, he, fun r s ↦ ?_⟩
    fin_cases r <;> fin_cases s <;> simp [e, ← hi, ← hj, hlt, hlt.le]
  · exact hne heq
  · refine (avoidsList_iff.mp (haw pat2211 (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      ⟨e, he, fun r s ↦ ?_⟩
    fin_cases r <;> fin_cases s <;> simp [e, ← hi, ← hj, hgt, hgt.le]

private theorem inj_on_half_of_avoids_1122_2211 {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) {f g : Fin k → Fin (2 * k)}
    (hf : StrictMono f) (hg : StrictMono g)
    (hsep : (∀ t s, f t < g s) ∨ (∀ t s, g s < f t))
    (haw : ∀ σ ∈ ({pat1122, pat2211} : Set (List ℕ)), AvoidsList w σ) :
    Function.Injective (fun t ↦ w (f t)) := by
  have hdisj : ∀ t s, f t ≠ g s := fun t s ↦ hsep.elim (fun h ↦ (h t s).ne) (fun h ↦ (h t s).ne')
  intro t₁ t₂ heq; wlog ht : t₁ < t₂
  · rcases eq_or_lt_of_le (not_lt.mp ht) with rfl | hgt
    · rfl
    · exact (this hw hf hg hsep haw hdisj heq.symm hgt).symm
  exfalso; let v := w (f t₁)
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Fin k)),
      w (g s) ∈ (Finset.univ : Finset (Fin k)).erase v := fun s _ ↦
    Finset.mem_erase.mpr ⟨fun hgs ↦ by
      have hsub : ({f t₁, f t₂, g s} : Finset (Fin (2 * k))) ⊆
          Finset.univ.filter fun i : Fin (2 * k) ↦ w i = v := fun i hi ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [v, heq, hgs]
      have hcard := Finset.card_le_card hsub
      rw [mem_twoRegularWords.mp hw v, Finset.card_insert_of_notMem
        (by simp [hf.injective.ne ht.ne, hdisj t₁ s]), Finset.card_pair (hdisj t₂ s)] at hcard
      omega, Finset.mem_univ _⟩
  have hlt : ((Finset.univ : Finset (Fin k)).erase v).card <
      (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    have : 0 < k := lt_of_le_of_lt (Nat.zero_le _) t₂.isLt; omega
  obtain ⟨s₁, _, s₂, _, hne_s, hgs⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  have hcall (a b : Fin k) (hab : a < b) (heqg : w (g a) = w (g b)) : False :=
    have hnev := (Finset.mem_erase.mp (hmaps a (Finset.mem_univ _))).1.symm
    hsep.elim
      (fun h ↦ not_avoids_1122_or_2211 (hf ht) (h t₂ a) (hg hab) heq heqg hnev haw)
      (fun h ↦ not_avoids_1122_or_2211 (hg hab) (h t₁ b) (hf ht) heqg heq hnev.symm haw)
  rcases lt_or_gt_of_ne hne_s with hs | hs
  · exact hcall s₁ s₂ hs hgs
  · exact hcall s₂ s₁ hs hgs.symm

private theorem fin_injective_iff_card_filter_eq_one {k : ℕ} (f : Fin k → Fin k) :
    Function.Injective f ↔
      ∀ v : Fin k, (Finset.univ.filter fun t : Fin k ↦ f t = v).card = 1 := by
  refine ⟨fun hinj v ↦ ?_, fun h t₁ t₂ heq ↦ ?_⟩
  · obtain ⟨t, ht⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩).2 v
    exact Finset.card_eq_one.mpr ⟨t, Finset.ext fun s ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        ← ht, hinj.eq_iff]⟩
  · obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp (h (f t₁))
    have h1 : t₁ ∈ ({t₀} : Finset (Fin k)) := ht₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have h2 : t₂ ∈ ({t₀} : Finset (Fin k)) :=
      ht₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
    simp only [Finset.mem_singleton] at h1 h2; exact h1.trans h2.symm

private theorem twoRegular_avoids_1122_2211_iff_inj {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) :
    (∀ σ ∈ ({pat1122, pat2211} : Set (List ℕ)), AvoidsList w σ) ↔
      Function.Injective (fun t : Fin k ↦ w (halfEquiv k (Sum.inl t))) ∧
        Function.Injective (fun t : Fin k ↦ w (halfEquiv k (Sum.inr t))) := by
  let fL : Fin k → Fin (2 * k) := fun t ↦ halfEquiv k (Sum.inl t)
  let fR : Fin k → Fin (2 * k) := fun t ↦ halfEquiv k (Sum.inr t)
  have hfL : StrictMono fL := fun _ _ h ↦ Fin.mk_lt_mk.mpr h
  have hfR : StrictMono fR := fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h k)
  have hltLR : ∀ t s, fL t < fR s := fun t s ↦ Fin.mk_lt_mk.mpr (by
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
      Fin.val_natAdd]; omega)
  refine ⟨fun haw ↦ ⟨inj_on_half_of_avoids_1122_2211 hw hfL hfR (Or.inl hltLR) haw,
    inj_on_half_of_avoids_1122_2211 hw hfR hfL (Or.inr fun t s ↦ hltLR s t) haw⟩, ?_⟩
  rintro ⟨hL, hR⟩ σ hσ
  rcases hσ with rfl | rfl <;> {
    rw [avoidsList_iff_lt_and_eq]; rintro ⟨e, he, _, heq⟩
    have h01 : e 0 < e 1 := he (by decide); have h23 : e 2 < e 3 := he (by decide)
    rcases lt_or_ge (e 1).1 k with hk1 | hk1
    · have h0 : fL ⟨(e 0).1, lt_trans h01 hk1⟩ = e 0 := Fin.ext rfl
      have h1 : fL ⟨(e 1).1, hk1⟩ = e 1 := Fin.ext rfl
      have heq' := hL (show w (fL ⟨(e 0).1, lt_trans h01 hk1⟩) = w (fL ⟨(e 1).1, hk1⟩) by
        rw [h0, h1]; exact (heq 0 1).mpr rfl)
      exact h01.ne (Fin.ext (congrArg (Fin.val : Fin k → ℕ) heq'))
    · have h12 : e 1 < e 2 := he (by decide)
      have h2 : fR ⟨(e 2).1 - k, by omega⟩ = e 2 := Fin.ext (by dsimp [fR, halfEquiv]; omega)
      have h3 : fR ⟨(e 3).1 - k, by omega⟩ = e 3 := Fin.ext (by dsimp [fR, halfEquiv]; omega)
      have heq' := hR (show w (fR ⟨(e 2).1 - k, by omega⟩) = w (fR ⟨(e 3).1 - k, by omega⟩) by
        rw [h2, h3]; exact (heq 2 3).mpr rfl)
      have := congrArg (Fin.val : Fin k → ℕ) heq'; dsimp at this; omega }

/-- A 2-regular word on `Fin k` avoids `{1122, 2211}` iff every letter of `Fin k` appears once
in the first half (`Fin.castAdd k`) and once in the second half (`Fin.natAdd k`). -/
theorem twoRegular_avoids_1122_2211_iff {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) :
    (∀ σ ∈ ({pat1122, pat2211} : Set (List ℕ)), AvoidsList w σ) ↔
      (∀ v : Fin k,
        (Finset.univ.filter fun t : Fin k ↦
          w ((Fin.castAdd k t).cast (two_mul k).symm) = v).card = 1) ∧
      (∀ v : Fin k,
        (Finset.univ.filter fun t : Fin k ↦
          w ((Fin.natAdd k t).cast (two_mul k).symm) = v).card = 1) := by
  rw [twoRegular_avoids_1122_2211_iff_inj hw,
    fin_injective_iff_card_filter_eq_one, fin_injective_iff_card_filter_eq_one]; rfl

/-- Bijection between 2-regular words on `Fin k` avoiding `{1122, 2211}` and pairs of
permutations in `Equiv.Perm (Fin k) × Equiv.Perm (Fin k)`. -/
noncomputable def avoidingTwoRegularWordsEquivProdPerm (k : ℕ) :
    {w // w ∈ avoidingTwoRegularWords k {pat1122, pat2211}} ≃
      Equiv.Perm (Fin k) × Equiv.Perm (Fin k) where
  toFun w :=
    let hw := mem_twoRegularWords.mpr (mem_avoidingTwoRegularWords.mp w.2).1
    let hinj := (twoRegular_avoids_1122_2211_iff_inj hw).mp
      (mem_avoidingTwoRegularWords.mp w.2).2
    (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj.1, rfl⟩),
     Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj.2, rfl⟩))
  invFun p :=
    let w : Fin (2 * k) → Fin k := Sum.elim p.1 p.2 ∘ (halfEquiv k).symm
    have hw : w ∈ twoRegularWords k := by
      rw [mem_twoRegularWords]; intro v
      have hfilt : (Finset.univ.filter fun i : Fin (2 * k) ↦ w i = v) =
          {halfEquiv k (Sum.inl (p.1.symm v)), halfEquiv k (Sum.inr (p.2.symm v))} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, w, Function.comp_apply]
        obtain ⟨t | t, rfl⟩ := (halfEquiv k).surjective i <;>
          simp [← Equiv.eq_symm_apply]
      rw [hfilt, Finset.card_pair ((halfEquiv k).injective.ne (by simp))]
    have hav : ∀ σ ∈ ({pat1122, pat2211} : Set (List ℕ)), AvoidsList w σ :=
      (twoRegular_avoids_1122_2211_iff_inj hw).mpr
        ⟨fun t₁ t₂ h ↦ p.1.injective (by simpa [w] using h),
         fun t₁ t₂ h ↦ p.2.injective (by simpa [w] using h)⟩
    ⟨w, mem_avoidingTwoRegularWords.mpr ⟨mem_twoRegularWords.mp hw, hav⟩⟩
  left_inv w := by
    ext1; funext i; obtain ⟨t | t, rfl⟩ := (halfEquiv k).surjective i <;>
      · dsimp only
        simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
        rw [Equiv.ofBijective_apply]
  right_inv p := by
    obtain ⟨π₁, π₂⟩ := p
    refine Prod.ext (Equiv.ext fun t ↦ ?_) (Equiv.ext fun t ↦ ?_) <;>
      · dsimp only; rw [Equiv.ofBijective_apply]; simp

/-- Evaluation of `avoidingTwoRegularWordsEquivProdPerm` on the first half. -/
@[simp]
theorem avoidingTwoRegularWordsEquivProdPerm_apply_fst {k : ℕ}
    (w : {w // w ∈ avoidingTwoRegularWords k {pat1122, pat2211}}) (t : Fin k) :
    (avoidingTwoRegularWordsEquivProdPerm k w).1 t =
      w.1 ((Fin.castAdd k t).cast (two_mul k).symm) := by
  rfl

/-- Evaluation of `avoidingTwoRegularWordsEquivProdPerm` on the second half. -/
@[simp]
theorem avoidingTwoRegularWordsEquivProdPerm_apply_snd {k : ℕ}
    (w : {w // w ∈ avoidingTwoRegularWords k {pat1122, pat2211}}) (t : Fin k) :
    (avoidingTwoRegularWordsEquivProdPerm k w).2 t =
      w.1 ((Fin.natAdd k t).cast (two_mul k).symm) := by
  rfl

/-- The number of 2-regular words on `Fin k` avoiding `{1122, 2211}` is `(k!)^2`. -/
theorem multiPermAvoidingCount_1122_2211 (k : ℕ) :
    multiPermAvoidingCount k {pat1122, pat2211} = k.factorial ^ 2 := by
  rw [multiPermAvoidingCount_def, ← Fintype.card_coe,
    Fintype.card_congr (avoidingTwoRegularWordsEquivProdPerm k),
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, sq]

/-- The number of `{111, 1122, 2211}`-avoiding parking functions of length `n` equals
$\sum_{k=0}^{\lfloor n/2 \rfloor} (k!)^2 (n-2k)! \binom{n}{2k} a_{n,k}$. -/
theorem avoidingCount_111_1122_2211 (n : ℕ) :
    avoidingCount n {pat111, pat1122, pat2211} =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (k.factorial ^ 2) * (n - 2 * k).factorial * n.choose (2 * k) * dyckDoubleCount n k :=
  avoidingCount_111_repeated_eq (fun _ hσ ↦ by rcases hσ with rfl | rfl <;> decide)
    multiPermAvoidingCount_1122_2211

end SeparatedPairs

/-! ### Combined noncrossing and nonnesting case: $\Lambda = \{1221, 2112, 1212, 2121\}$ -/

section AdjacentPairs

/-- A 2-regular word on `Fin k` avoids `{1221, 2112, 1212, 2121}` iff equal values occupy
adjacent pairs `(2 * t, 2 * t + 1)`. -/
theorem twoRegular_avoids_allCrossNest_iff {k : ℕ} {w : Fin (2 * k) → Fin k}
    (hw : w ∈ twoRegularWords k) :
    (∀ σ ∈ ({pat1221, pat2112, pat1212, pat2121} : Set (List ℕ)), AvoidsList w σ) ↔
      ∀ t : Fin k, w ⟨2 * t.1, by omega⟩ = w ⟨2 * t.1 + 1, by omega⟩ := by
  have hsplit : (∀ σ ∈ ({pat1221, pat2112, pat1212, pat2121} : Set (List ℕ)), AvoidsList w σ) ↔
      (∀ σ ∈ ({pat1221, pat2112} : Set (List ℕ)), AvoidsList w σ) ∧
        (∀ σ ∈ ({pat1212, pat2121} : Set (List ℕ)), AvoidsList w σ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, and_assoc]
  rw [hsplit, twoRegular_avoids_1221_2112_iff_nonnesting hw,
    twoRegular_avoids_1212_2121_iff_isNoncrossing hw]
  set D := twoRegularMatching w hw
  constructor
  · rintro ⟨hnn, hnc⟩
    have hadj : ∀ a : Fin (2 * k), a < D.val a → (D.val a).1 = a.1 + 1 := fun a ha ↦ by
      by_contra hne
      have hgt : a.1 + 1 < (D.val a).1 := by have := Fin.lt_def.mp ha; omega
      let c : Fin (2 * k) := ⟨a.1 + 1, by omega⟩
      have hca : c < D.val a := Fin.mk_lt_mk.mpr hgt
      obtain ⟨h1, h2⟩ := hnc.apply_mem_Ioo D.prop.involutive
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)) hca
      rcases lt_or_gt_of_ne (D.apply_ne c).symm with hcc | hcc
      · exact hnn (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)) hcc h2
      · exact hnn h1 (by simpa [D.apply_apply] using hcc) (by simpa [D.apply_apply] using hca)
    have heven : ∀ m : ℕ, ∀ hm : m < k, D.val ⟨2 * m, by omega⟩ = ⟨2 * m + 1, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        exact Fin.ext (hadj _ (Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h0 ↦
          D.apply_ne ⟨2 * 0, by omega⟩ (Fin.ext (by dsimp; exact h0)))))
      | succ m ih =>
        intro hm; let i : Fin (2 * k) := ⟨2 * (m + 1), by omega⟩
        rcases lt_or_gt_of_ne (D.apply_ne i).symm with hi | hi
        · exact Fin.ext (hadj i hi)
        · exfalso; let j := D.val i
          have hji : j < D.val j := by simpa [j, D.apply_apply] using hi
          have hj1 : j.1 + 1 = i.1 := by simpa [j, D.apply_apply] using (hadj j hji).symm
          have hj_eq : j = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp [j, i] at hj1 ⊢; omega)
          have hEq : D.val ⟨2 * m, by omega⟩ = D.val i := (ih (by omega)).trans hj_eq.symm
          have := congrArg Fin.val (D.val.injective hEq); dsimp [i] at this; omega
    intro t
    calc w ⟨2 * t.1, by omega⟩ = w (D.val ⟨2 * t.1, by omega⟩) :=
        (apply_twoRegularMatching hw _).symm
      _ = w ⟨2 * t.1 + 1, by omega⟩ := by rw [heven t.1 t.isLt]
  · intro hadj
    have hval (i : Fin (2 * k)) :
        (D.val i).1 = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := by
      let t : Fin k := ⟨i.1 / 2, by omega⟩
      have hD : D.val ⟨2 * t.1, by omega⟩ = ⟨2 * t.1 + 1, by omega⟩ :=
        (twoRegularMatching_val_eq_iff hw).mpr ⟨by simp [Fin.ext_iff], (hadj t).symm⟩
      split_ifs with hev
      · rw [show i = ⟨2 * t.1, by omega⟩ from Fin.ext (by dsimp [t]; omega), hD]
      · rw [show i = ⟨2 * t.1 + 1, by omega⟩ from Fin.ext (by dsimp [t]; omega),
          D.apply_eq_of_apply_eq hD]; dsimp
    refine ⟨fun a b hab hbb hba ↦ ?_, ?_⟩
    · have ha := hval a; have hb := hval b
      have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hbb; have := Fin.lt_def.mp hba
      split_ifs at ha hb <;> omega
    · rw [Equiv.Perm.isNoncrossingMatching_iff]
      intro a b hab hba _
      have ha := hval a; have := Fin.lt_def.mp hab; have := Fin.lt_def.mp hba
      split_ifs at ha <;> omega

/-- Bijection between 2-regular words on `Fin k` avoiding `{1221, 2112, 1212, 2121}` and
permutations in `Equiv.Perm (Fin k)`. -/
noncomputable def avoidingTwoRegularWordsEquivPerm (k : ℕ) :
    {w // w ∈ avoidingTwoRegularWords k {pat1221, pat2112, pat1212, pat2121}} ≃
      Equiv.Perm (Fin k) where
  toFun w :=
    let f : Fin k → Fin k := fun t ↦ w.1 ⟨2 * t.1, by omega⟩
    have hinj : Function.Injective f := fun t₁ t₂ heq ↦ by
      by_contra hne
      have hreg := mem_twoRegularWords.mpr (mem_avoidingTwoRegularWords.mp w.2).1
      have hadj := (twoRegular_avoids_allCrossNest_iff hreg).mp
        (mem_avoidingTwoRegularWords.mp w.2).2 t₁
      have hD1 : (twoRegularMatching w.1 hreg).val ⟨2 * t₁.1, by omega⟩ =
          ⟨2 * t₁.1 + 1, by omega⟩ :=
        (twoRegularMatching_val_eq_iff hreg).mpr ⟨by simp [Fin.ext_iff], hadj.symm⟩
      have hD2 : (twoRegularMatching w.1 hreg).val ⟨2 * t₁.1, by omega⟩ =
          ⟨2 * t₂.1, by omega⟩ :=
        (twoRegularMatching_val_eq_iff hreg).mpr
          ⟨fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)), heq.symm⟩
      have := congrArg Fin.val (hD1.symm.trans hD2); dsimp at this; omega
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  invFun π :=
    let w : Fin (2 * k) → Fin k := fun i ↦ π ⟨i.1 / 2, by omega⟩
    have hw : w ∈ twoRegularWords k := by
      rw [mem_twoRegularWords]; intro v
      let a : Fin (2 * k) := ⟨2 * (π.symm v).1, by omega⟩
      let b : Fin (2 * k) := ⟨2 * (π.symm v).1 + 1, by omega⟩
      have hfilt : (Finset.univ.filter fun i : Fin (2 * k) ↦ w i = v) = {a, b} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, w, ← Equiv.eq_symm_apply, Fin.ext_iff]
        dsimp [a, b]; omega
      rw [hfilt, Finset.card_pair (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega)))]
    have hav : ∀ σ ∈ ({pat1221, pat2112, pat1212, pat2121} : Set (List ℕ)), AvoidsList w σ :=
      (twoRegular_avoids_allCrossNest_iff hw).mpr fun t ↦ by
        dsimp only [w]; exact congrArg π (Fin.ext (by dsimp; omega))
    ⟨w, mem_avoidingTwoRegularWords.mpr ⟨mem_twoRegularWords.mp hw, hav⟩⟩
  left_inv w := by
    ext1; funext i
    have hreg := mem_twoRegularWords.mpr (mem_avoidingTwoRegularWords.mp w.2).1
    have hadj := (twoRegular_avoids_allCrossNest_iff hreg).mp
      (mem_avoidingTwoRegularWords.mp w.2).2 ⟨i.1 / 2, by omega⟩
    dsimp only; rw [Equiv.ofBijective_apply]
    rcases Nat.mod_two_eq_zero_or_one i.1 with hm2 | hm2
    · exact congrArg w.1 (Fin.ext (by dsimp; omega))
    · rw [hadj]; exact congrArg w.1 (Fin.ext (by dsimp; omega))
  right_inv π := Equiv.ext fun t ↦ by
    dsimp only; rw [Equiv.ofBijective_apply]; exact congrArg π (Fin.ext (by dsimp; omega))

/-- Evaluation of `avoidingTwoRegularWordsEquivPerm` at an index `t : Fin k`. -/
@[simp]
theorem avoidingTwoRegularWordsEquivPerm_apply {k : ℕ}
    (w : {w // w ∈ avoidingTwoRegularWords k {pat1221, pat2112, pat1212, pat2121}})
    (t : Fin k) :
    avoidingTwoRegularWordsEquivPerm k w t = w.1 ⟨2 * t.1, by omega⟩ := by
  rfl

/-- The number of 2-regular words on `Fin k` avoiding `{1221, 2112, 1212, 2121}` is `k!`. -/
theorem multiPermAvoidingCount_1221_2112_1212_2121 (k : ℕ) :
    multiPermAvoidingCount k {pat1221, pat2112, pat1212, pat2121} = k.factorial := by
  rw [multiPermAvoidingCount_def, ← Fintype.card_coe,
    Fintype.card_congr (avoidingTwoRegularWordsEquivPerm k),
    Fintype.card_perm, Fintype.card_fin]

/-- The number of `{111, 1221, 2112, 1212, 2121}`-avoiding parking functions of length `n`
equals $\sum_{k=0}^{\lfloor n/2 \rfloor} k! (n-2k)! \binom{n}{2k} a_{n,k}$. -/
theorem avoidingCount_111_all_crossing_nesting (n : ℕ) :
    avoidingCount n {pat111, pat1221, pat2112, pat1212, pat2121} =
      ∑ k ∈ Finset.range (n / 2 + 1),
        k.factorial * (n - 2 * k).factorial * n.choose (2 * k) * dyckDoubleCount n k :=
  avoidingCount_111_repeated_eq
    (fun _ hσ ↦ by rcases hσ with rfl | rfl | rfl | rfl <;> decide)
    multiPermAvoidingCount_1221_2112_1212_2121

end AdjacentPairs

end Papers.arxiv_2610_02489
