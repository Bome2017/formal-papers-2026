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

public import Papers.arxiv_2610_02489.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_02489.PatternInsertion

/-!
# Additional Results on Pattern-Restricted Parking Functions

Formalization of Section 7 (`\label{sec: additional}`) of Kassie Archer and Robert P. Laudone,
*Pattern restricted parking functions with limited preferences* (`arXiv:2610.02489`), under
standard Lean axioms (`Pattern-restricted-parking-functions.tex`,
lines 439–489):

- Subsection 7.1: `p_n(111, 112, 211, 1221) = Nat.stirlingFirst (n + 1) 2`, `gapShiftEquiv`,
  and length-9 witness `125374891`.
- Subsection 7.2: Theorem 7.3, disproof of its unguarded rational second equality when
  `\ell > n + 1` (e.g., `n = 1, \ell = 3` gives `1 ≠ 5/6`), sharp repairs (`\ell ≤ n + 1`
  equivalence and `\min(\ell, n + 1)` truncation), and Corollary 7.4 (`\ell = 2`).
-/

public section

namespace Papers.arxiv_2610_02489

open Combinatorics

/-! ### Shared avoidance and structural helpers -/

section Helpers

private lemma avoidsList_of_lt_len {n : ℕ} {α β : Type*} [LT α] [LT β]
    (x : Fin n → α) (σ : List β) (hn : n < σ.length) : AvoidsList x σ := by
  rw [avoidsList_iff]; rintro ⟨e, he, _⟩
  have := Fintype.card_le_of_injective e he.injective; simp at this; omega

private lemma not_avoids_of_subseq {n k : ℕ} {x : Fin n → Fin n} {e : Fin k → Fin n}
    (he : StrictMono e) {σ : List ℕ} (hlen : σ.length = k)
    (h : ∀ r s : Fin k, x (e r) < x (e s) ↔ σ[r.1]'(by omega) < σ[s.1]'(by omega)) :
    ¬ AvoidsList x σ := fun hav ↦ (avoidsList_iff.mp hav) ⟨e ∘ Fin.cast hlen,
  he.comp (fun _ _ hlt ↦ hlt), fun r s ↦ by simpa using h (r.cast hlen) (s.cast hlen)⟩

private lemma not_avoids_triple3 {n : ℕ} {x : Fin n → Fin n} (u v w : Fin n)
    (huv : u < v) (hvw : v < w) {σ : List ℕ} (hlen : σ.length = 3)
    (h : ∀ r s : Fin 3, x (![u, v, w] r) < x (![u, v, w] s) ↔
      σ[r.1]'(by omega) < σ[s.1]'(by omega)) : ¬ AvoidsList x σ :=
  not_avoids_of_subseq (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> dsimp <;> [exact huv; exact hvw]) hlen h

private lemma iso_lt_of {α : Type*} [LT α] {σ : List ℕ} {w : Fin σ.length → α}
    (h : IsOrderIsomorphic w (fun i ↦ σ[i])) {r s : Fin σ.length} (hrs : σ[r] < σ[s]) :
    w r < w s := ((isOrderIsomorphic_def _ _).mp h r s).mpr hrs

private lemma iso_eq_of {α : Type*} [LinearOrder α] {σ : List ℕ} {w : Fin σ.length → α}
    (h : IsOrderIsomorphic w (fun i ↦ σ[i])) {r s : Fin σ.length} (hrs : σ[r] = σ[s]) :
    w r = w s := le_antisymm
  (not_lt.mp fun hlt ↦ by have := ((isOrderIsomorphic_def _ _).mp h s r).mp hlt; omega)
  (not_lt.mp fun hlt ↦ by have := ((isOrderIsomorphic_def _ _).mp h r s).mp hlt; omega)

private lemma card_fin_le {n : ℕ} (r : Fin n) :
    (Finset.univ.filter (· ≤ r : Fin n → Prop)).card = r.1 + 1 := by
  rw [show Finset.univ.filter (· ≤ r) = Finset.Iic r by ext; simp, Fin.card_Iic]

private lemma card_fin_ge {n : ℕ} (r : Fin n) :
    (Finset.univ.filter (r ≤ · : Fin n → Prop)).card = n - r.1 := by
  rw [show Finset.univ.filter (r ≤ ·) = Finset.Ici r by ext; simp, Fin.card_Ici]

private lemma extract_two_indices {n : ℕ} {α : Type*} [DecidableEq α] {x : Fin n → α} {a : α}
    (hc : (Finset.univ.filter fun i : Fin n ↦ x i = a).card = 2) :
    ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ ∀ i, x i = a ↔ i = i₁ ∨ i = i₂ := by
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp hc
  have hmem : ∀ i : Fin n, x i = a ↔ i = u ∨ i = v := fun i ↦ by
    simpa [Finset.mem_filter] using Finset.ext_iff.mp hS i
  exact (lt_or_gt_of_ne huv).elim (fun h ↦ ⟨u, v, h, hmem⟩)
    (fun h ↦ ⟨v, u, h, fun i ↦ (hmem i).trans or_comm⟩)

private lemma two_min_idx_of_ge_two {n : ℕ} {x : Fin n → Fin n} {c : Fin n}
    (hc : 2 ≤ occupationCount x c) : ∃ i₀ i₁ : Fin n,
      i₀ < i₁ ∧ x i₀ = c ∧ x i₁ = c ∧ ∀ k, x k = c → k = i₀ ∨ i₁ ≤ k := by
  let I := Finset.univ.filter fun i : Fin n ↦ x i = c
  have hIc : 2 ≤ I.card := by simpa [I, occupationCount_apply] using hc
  let i₀ := I.min' (Finset.card_pos.mp (by omega))
  have hi2 := Finset.mem_erase.mp (Finset.min'_mem (I.erase i₀) (Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.min'_mem I _)]; omega)))
  exact ⟨i₀, _, lt_of_le_of_ne (Finset.min'_le _ _ hi2.2) hi2.1.symm,
    (Finset.mem_filter.mp (Finset.min'_mem I _)).2, (Finset.mem_filter.mp hi2.2).2,
    fun k hk ↦ (eq_or_ne k i₀).imp_right fun hne ↦ Finset.min'_le (I.erase i₀) k
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)⟩

private lemma two_le_occupationCount_of_ne {n : ℕ} (x : Fin n → Fin n) {i j : Fin n}
    (hne : i ≠ j) (heq : x i = x j) : 2 ≤ occupationCount x (x i) := by
  rw [occupationCount_apply]; exact Finset.one_lt_card.mpr ⟨i, by simp, j, by simp [heq], hne⟩

private lemma eq_of_lt_lt_eq_avoids_112_221 {n : ℕ} {x : Fin n → Fin n}
    (h112 : AvoidsList x pat112) (h221 : AvoidsList x pat221) {u v w : Fin n}
    (huv : u < v) (hvw : v < w) (heq : x u = x v) : x w = x v := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_avoids_triple3 u v w huv hvw rfl (fun r s ↦ by
      fin_cases r <;> fin_cases s <;> dsimp only <;> simp [heq, hlt, not_lt_of_gt hlt]) h221
  · exact not_avoids_triple3 u v w huv hvw rfl (fun r s ↦ by
      fin_cases r <;> fin_cases s <;> dsimp only <;> simp [heq, hgt, not_lt_of_gt hgt]) h112

private lemma avoidsList_insertAt_zero_succ {m : ℕ} (p : Fin (m + 1)) (y : Fin m → Fin m)
    {σ : List ℕ} (hno : ∀ r : Fin σ.length, ∃ s : Fin σ.length, s ≠ r ∧ σ[s] ≤ σ[r])
    (hy : AvoidsList y σ) : AvoidsList (insertAt p 0 (Fin.succ ∘ y)) σ := by
  have hy_sc := (avoidsList_comp_strictMono_left (fun _ _ ↦ Fin.succ_lt_succ_iff.mpr) σ).mpr hy
  rw [avoidsList_iff] at hy_sc ⊢; rintro ⟨e, he, hiso⟩
  have hne : ∀ r, e r ≠ p := fun r hr ↦ by
    obtain ⟨s, hsr, _⟩ := hno r
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (hr ▸ he.injective.ne hsr)
    have hlt : insertAt p 0 (Fin.succ ∘ y) (e r) < insertAt p 0 (Fin.succ ∘ y) (e s) := by
      rw [hr, ← ht, insertAt_apply_same, insertAt_apply_succAbove]; exact Fin.succ_pos _
    have := ((isOrderIsomorphic_def _ _).mp hiso r s).mp hlt; omega
  choose f hf using fun r ↦ Fin.exists_succAbove_eq (hne r)
  exact hy_sc ⟨f, fun r s hrs ↦ (Fin.strictMono_succAbove p).lt_iff_lt.mp
    (hf r ▸ hf s ▸ he hrs), (funext fun r ↦ by simp [← hf r] :
      insertAt p 0 (Fin.succ ∘ y) ∘ e = (Fin.succ ∘ y) ∘ f) ▸ hiso⟩

private lemma sum_Icc_split {M : Type*} [AddCommMonoid M] (a b c : ℕ) (hab : a ≤ b + 1)
    (hbc : b ≤ c) (f : ℕ → M) : ∑ j ∈ Finset.Icc a c, f j =
      ∑ j ∈ Finset.Icc a b, f j + ∑ j ∈ Finset.Icc (b + 1) c, f j := by
  rw [show Finset.Icc a c = Finset.Icc a b ∪ Finset.Icc (b + 1) c by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by simp at h1 h2; omega)]

private lemma sum_Icc_choose_eq (n b l : ℕ) (hb : 1 ≤ b) (hbl : b ≤ l) (hnb : n ≤ b) :
    ∑ j ∈ Finset.Icc 2 l, n.choose j * (n - j + 1).factorial =
      ∑ j ∈ Finset.Icc 2 b, n.choose j * (n - j + 1).factorial := by
  have hz : ∑ j ∈ Finset.Icc (b + 1) l, n.choose j * (n - j + 1).factorial = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj; rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [sum_Icc_split 2 b l (by omega) hbl, hz, add_zero]

end Helpers

/-! ### Subsection 7.1: `Λ = {111, 112, 211, 1221}` and unsigned Stirling numbers -/

section Subsection71

/-- The 1-indexed permutation `1425367` (`![0, 3, 1, 4, 2, 5, 6]`) as `Equiv.Perm (Fin 7)`. -/
def perm1425367 : Equiv.Perm (Fin 7) where
  toFun := ![0, 3, 1, 4, 2, 5, 6]
  invFun := ![0, 2, 4, 1, 3, 5, 6]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Applying `perm1425367` evaluates coordinatewise on `![0, 3, 1, 4, 2, 5, 6]`. -/
@[simp] theorem perm1425367_apply (i : Fin 7) :
    perm1425367 i = ![0, 3, 1, 4, 2, 5, 6] i := by rfl

/-- Place `0` at both endpoints and shift `f : Fin m → Fin (m + 1)` up by `1`. -/
def endsZeroWord {m : ℕ} (f : Fin m → Fin (m + 1)) : Fin (m + 2) → Fin (m + 2) :=
  Fin.cases 0 (Fin.snoc (fun t ↦ (f t).succ) 0)

/-- Definitional unfolding lemma for `endsZeroWord`. -/
theorem endsZeroWord_def {m : ℕ} (f : Fin m → Fin (m + 1)) :
    endsZeroWord f = Fin.cases 0 (Fin.snoc (fun t ↦ (f t).succ) 0) := by rfl

/-- At position `0`, `endsZeroWord f` equals `0`. -/
@[simp] theorem endsZeroWord_zero {m : ℕ} (f : Fin m → Fin (m + 1)) :
    endsZeroWord f 0 = 0 := by rw [endsZeroWord_def]; rfl

/-- At the last position `Fin.last (m + 1)`, `endsZeroWord f` equals `0`. -/
@[simp] theorem endsZeroWord_last {m : ℕ} (f : Fin m → Fin (m + 1)) :
    endsZeroWord f (Fin.last (m + 1)) = 0 := by
  rw [endsZeroWord_def, ← Fin.succ_last]; dsimp only; rw [Fin.cases_succ, Fin.snoc_last]

/-- On interior positions `t.castSucc.succ`, `endsZeroWord f` equals `(f t).succ`. -/
@[simp] theorem endsZeroWord_mid {m : ℕ} (f : Fin m → Fin (m + 1)) (t : Fin m) :
    endsZeroWord f t.castSucc.succ = (f t).succ := by
  rw [endsZeroWord_def]; dsimp only; rw [Fin.cases_succ, Fin.snoc_castSucc]

/-- `endsZeroWord` is injective on `Fin m → Fin (m + 1)`. -/
theorem endsZeroWord_injective {m : ℕ} : Function.Injective (@endsZeroWord m) := fun _ _ h ↦
  funext fun t ↦ Fin.succ_injective _
    (by simpa [endsZeroWord_mid] using congrFun h t.castSucc.succ)

private lemma card_fin_emb_succ (m : ℕ) :
    Fintype.card (Fin m ↪ Fin (m + 1)) = (m + 1).factorial := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
    Nat.descFactorial_eq_div (Nat.le_succ m), show m + 1 - m = 1 by omega]; simp

/-- Gap-shift bijection between `(Equiv.Perm (Fin m) × Fin (m + 1))` and embeddings
`Fin m ↪ Fin (m + 1)`, sending `(π, gap)` to `gap.succAbove ∘ π`. -/
noncomputable def gapShiftEquiv (m : ℕ) :
    Equiv.Perm (Fin m) × Fin (m + 1) ≃ (Fin m ↪ Fin (m + 1)) := by
  classical
  refine Equiv.ofBijective (fun p ↦ ⟨p.2.succAbove ∘ p.1,
    (Fin.strictMono_succAbove p.2).injective.comp p.1.injective⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun ⟨π₁, g₁⟩ ⟨π₂, g₂⟩ h ↦ ?_, ?_⟩)
  · have hrg : Set.range g₁.succAbove = Set.range g₂.succAbove := by
      rw [← π₁.surjective.range_comp g₁.succAbove, ← π₂.surjective.range_comp g₂.succAbove]
      exact congrArg (fun (f : Fin m ↪ Fin (m + 1)) ↦ Set.range f) h
    rw [Fin.range_succAbove, Fin.range_succAbove, compl_inj_iff,
      Set.singleton_eq_singleton_iff] at hrg
    subst hrg; exact Prod.ext (Equiv.ext fun t ↦ (Fin.strictMono_succAbove g₁).injective
      (DFunLike.congr_fun h t)) rfl
  · rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
      card_fin_emb_succ, Nat.factorial_succ, mul_comm]

/-- Evaluating `gapShiftEquiv m (π, gap)` at `t` applies `gap.succAbove` to `π t`. -/
@[simp] theorem gapShiftEquiv_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (gap : Fin (m + 1))
    (t : Fin m) : gapShiftEquiv m (π, gap) t = gap.succAbove (π t) := by rfl

private lemma endsZeroWord_cases {m : ℕ} (i : Fin (m + 2)) :
    i = 0 ∨ i = Fin.last (m + 1) ∨ ∃ t : Fin m, i = t.castSucc.succ :=
  i.cases (Or.inl rfl) fun j ↦
    j.lastCases (Or.inr (Or.inl rfl)) (fun t ↦ Or.inr (Or.inr ⟨t, rfl⟩))

private lemma endsZeroWord_eq_zero_iff {m : ℕ} (f : Fin m → Fin (m + 1)) (i : Fin (m + 2)) :
    endsZeroWord f i = 0 ↔ i = 0 ∨ i = Fin.last (m + 1) := by
  rcases endsZeroWord_cases i with rfl | rfl | ⟨t, rfl⟩ <;> simp

private lemma endsZeroWord_eq_of_ne {m : ℕ} (f : Fin m ↪ Fin (m + 1)) {i j : Fin (m + 2)}
    (hij : i < j) (heq : endsZeroWord f i = endsZeroWord f j) :
    i = 0 ∧ j = Fin.last (m + 1) := by
  rcases endsZeroWord_cases i with rfl | rfl | ⟨_, rfl⟩
  · rcases (endsZeroWord_eq_zero_iff f j).mp (by simpa using heq.symm) with rfl | rfl
    exacts [absurd hij (lt_irrefl _), ⟨rfl, rfl⟩]
  · exact absurd hij (not_lt.mpr (Fin.le_last _))
  · rcases endsZeroWord_cases j with rfl | rfl | ⟨_, rfl⟩
    exacts [absurd hij (not_lt.mpr (Fin.zero_le _)), by simp at heq, absurd (Fin.lt_def.mp hij)
      (by simp [f.injective (Fin.succ_injective _ (by simpa using heq))])]

private lemma isPF_endsZeroWord {m : ℕ} (f : Fin m ↪ Fin (m + 1)) :
    IsParkingFunction (endsZeroWord f) := by
  rw [isParkingFunction_iff]; intro j; cases j using Fin.cases with
  | zero => exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  | succ k =>
    let A := Finset.univ.filter (· ≤ k : Fin (m + 1) → Prop)
    have hdiff : (A \ Finset.univ.image f).card ≤ 1 :=
      (Finset.card_le_card fun _ hv ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2).trans
        (by simp [Finset.card_compl, Finset.card_image_of_injective _ f.injective])
    have hinter : (A ∩ Finset.univ.image f).card = (Finset.univ.filter (f · ≤ k)).card := by
      rw [show A ∩ Finset.univ.image f = (Finset.univ.filter (f · ≤ k)).image f by
        ext v; simp only [A, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]; exact ⟨fun ⟨hv, t, ht⟩ ↦ ⟨t, ht ▸ hv, ht⟩,
          fun ⟨t, hft, ht⟩ ↦ ⟨ht ▸ hft, t, ht⟩⟩, Finset.card_image_of_injective _ f.injective]
    have hsum := Finset.card_sdiff_add_card_inter A (Finset.univ.image f)
    rw [hinter, card_fin_le k] at hsum
    rw [Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← Finset.card_filter]
    simp [Fin.succ_last]; omega

private lemma avoids_endsZeroWord {m : ℕ} (f : Fin m ↪ Fin (m + 1)) :
    ∀ σ ∈ ({pat111, pat112, pat211, pat1221} : Set (List ℕ)),
      AvoidsList (endsZeroWord f) σ := fun σ hσ ↦ by
  rw [avoidsList_iff]; rintro ⟨e, he, hiso⟩
  have h2 := fun {r s : Fin σ.length} (hrs : r < s) (h : σ[r] = σ[s]) ↦
    endsZeroWord_eq_of_ne f (he hrs) (iso_eq_of hiso h)
  rcases hσ with rfl | rfl | rfl | rfl
  · exact (by simp [Fin.ext_iff] : (0 : Fin (m + 2)) ≠ Fin.last (m + 1))
      ((h2 (by decide : (1 : Fin 3) < 2) rfl).1.symm.trans
        (h2 (by decide : (0 : Fin 3) < 1) rfl).2)
  · exact not_lt.mpr (Fin.le_last (e 2))
      ((h2 (by decide : (0 : Fin 3) < 1) rfl).2 ▸ he (by decide : (1 : Fin 3) < 2))
  · exact not_lt.mpr (Fin.zero_le (e 0))
      ((h2 (by decide : (1 : Fin 3) < 2) rfl).1 ▸ he (by decide : (0 : Fin 3) < 1))
  · exact not_lt.mpr (Fin.zero_le (e 0))
      ((h2 (by decide : (1 : Fin 4) < 2) rfl).1 ▸ he (by decide : (0 : Fin 4) < 1))

/-- Example from Subsection 7.1: `125374891` avoids `{pat111, pat112, pat211, pat1221}` and
corresponds under `gapShiftEquiv 7` to `1425367` (`perm1425367`) with gap `4` (1-indexed `5`). -/
theorem witness_125374891 :
    let w : Fin 9 → Fin 9 := ![0, 1, 4, 2, 6, 3, 7, 8, 0]
    w ∈ avoidingParkingFunctions 9 {pat111, pat112, pat211, pat1221} ∧
      endsZeroWord (gapShiftEquiv 7 (perm1425367, (4 : Fin 8))) = w := by
  intro w; have hw : endsZeroWord (gapShiftEquiv 7 (perm1425367, (4 : Fin 8))) = w := by
    funext i; fin_cases i <;> rfl
  exact ⟨hw ▸ mem_avoidingParkingFunctions.mpr ⟨isPF_endsZeroWord _, avoids_endsZeroWord _⟩, hw⟩

/-- Base case `n = 1` for `{pat111, pat112, pat211, pat1221}`: `p_1 = 1`. -/
theorem avoidingCount_111_112_211_1221_one :
    avoidingCount 1 {pat111, pat112, pat211, pat1221} = 1 := by
  have hset : avoidingParkingFunctions 1 {pat111, pat112, pat211, pat1221} = {![0]} := by
    ext x; simp only [mem_avoidingParkingFunctions, Finset.mem_singleton]
    refine ⟨fun _ ↦ funext fun i ↦ by fin_cases i; exact Fin.eq_zero _, fun hx ↦ hx ▸
      ⟨isParkingFunction_iff.mpr fun j ↦ by fin_cases j; decide, fun σ hσ ↦ ?_⟩⟩
    rcases hσ with rfl | rfl | rfl | rfl <;> exact avoidsList_of_lt_len _ _ (by decide)
  rw [avoidingCount_def, hset, Finset.card_singleton]

private lemma card_filter_zero_one (m : ℕ) :
    let lam : Set (List ℕ) := {pat111, pat112, pat211, pat1221}
    ((avoidingParkingFunctions (m + 2) lam).filter fun x ↦
      (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card = 1).card =
      (m + 2) * avoidingCount (m + 1) lam := by
  intro lam
  conv_rhs => rw [avoidingCount_def, ← Fintype.card_fin (m + 2),
    ← Finset.card_univ (α := Fin (m + 2)), ← Finset.card_product]
  refine (Finset.card_bij (fun (p : Fin (m + 2) × (Fin (m + 1) → Fin (m + 1))) _ ↦
      insertAt p.1 0 (Fin.succ ∘ p.2)) ?_ ?_ ?_).symm
  · rintro ⟨p, y⟩ hy
    simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_avoidingParkingFunctions,
      Finset.mem_filter] at hy ⊢
    refine ⟨⟨isPF_insertAt_succ p hy.1, fun σ hσ ↦ ?_⟩,
      by rw [card_filter_insertAt p 0 (Fin.succ ∘ y) (· = 0)]; simp [Fin.succ_ne_zero]⟩
    rcases hσ with rfl | rfl | rfl | rfl
    · rw [avoids_pat111_iff]; intro j; rw [card_filter_insertAt p 0 (Fin.succ ∘ y) (· = j)]
      cases j using Fin.cases with
      | zero => simp [Fin.succ_ne_zero]
      | succ j' =>
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succ_ne_zero j').symm), zero_add,
          show (Finset.univ.filter fun t : Fin (m + 1) ↦ (Fin.succ ∘ y) t = j'.succ) =
            Finset.univ.filter (y · = j') by ext t; simp [Fin.succ_inj]]
        exact (avoids_pat111_iff y).mp (hy.2 pat111 (Set.mem_insert _ _)) j'
    all_goals exact avoidsList_insertAt_zero_succ p y (by decide) (hy.2 _ (by simp [lam]))
  · rintro ⟨p₁, y₁⟩ _ ⟨p₂, y₂⟩ _ heq
    have hp : p₁ = p₂ := by_contra fun hne ↦ by
      obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
      have h1 : insertAt p₁ 0 (Fin.succ ∘ y₁) (p₁.succAbove t) = 0 :=
        ht ▸ heq ▸ insertAt_apply_same p₂ 0 _; simp at h1
    subst hp; exact Prod.ext rfl (funext fun t ↦ Fin.succ_injective _ (by
      simpa [insertAt_apply_succAbove] using congrFun heq (p₁.succAbove t)))
  · intro x hx; simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    obtain ⟨⟨hpf, hav⟩, hcard⟩ := hx; obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hp0 : x p = 0 :=
      (Finset.mem_filter.mp ((Finset.ext_iff.mp hp p).mpr (Finset.mem_singleton_self p))).2
    have hne : ∀ t, x (p.succAbove t) ≠ 0 := fun t ht ↦ Fin.succAbove_ne p t
      (Finset.mem_singleton.mp (hp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
    let y : Fin (m + 1) → Fin (m + 1) := fun t ↦ (x (p.succAbove t)).pred (hne t)
    refine ⟨⟨p, y⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_avoidingParkingFunctions.mpr
      ⟨isPF_of_insertAt_succ p hpf hp0 hne, fun σ hσ ↦ ?_⟩⟩, funext fun i ↦ ?_⟩
    · exact (avoidsList_comp_strictMono_left (fun _ _ ↦ Fin.succ_lt_succ_iff.mpr) σ).mp
        ((funext fun t ↦ Fin.succ_pred _ (hne t) : Fin.succ ∘ y = x ∘ p.succAbove) ▸
          avoidsList_comp_strictMono (Fin.strictMono_succAbove p) (hav σ hσ))
    · rcases eq_or_ne i p with rfl | hi; · simp [hp0]
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hi; simp [y, Fin.succ_pred]

private lemma card_filter_zero_two (m : ℕ) :
    let lam : Set (List ℕ) := {pat111, pat112, pat211, pat1221}
    ((avoidingParkingFunctions (m + 2) lam).filter fun x ↦
      (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card = 2).card = (m + 1).factorial := by
  intro lam; rw [← card_fin_emb_succ m, ← Finset.card_univ]
  refine (Finset.card_bij (fun (f : Fin m ↪ Fin (m + 1)) _ ↦ endsZeroWord f)
    (fun f _ ↦ ?_) (fun _ _ _ _ h ↦ DFunLike.ext' (endsZeroWord_injective h))
    (fun x hx ↦ ?_)).symm
  · simp only [Finset.mem_filter, mem_avoidingParkingFunctions]
    refine ⟨⟨isPF_endsZeroWord f, avoids_endsZeroWord f⟩, ?_⟩
    rw [show (Finset.univ.filter fun i : Fin (m + 2) ↦ endsZeroWord f i = 0) =
        {0, Fin.last (m + 1)} by ext i; simp [endsZeroWord_eq_zero_iff],
      Finset.card_pair (by simp [Fin.ext_iff])]
  · simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    obtain ⟨⟨_, hav⟩, hc2⟩ := hx; obtain ⟨i₁, i₂, hi12, hmem0⟩ := extract_two_indices hc2
    have hxi1 := (hmem0 i₁).mpr (Or.inl rfl); have hxi2 := (hmem0 i₂).mpr (Or.inr rfl)
    have hi1 : i₁ = 0 := by_contra fun hne ↦ by
      have h0 : (0 : Fin (m + 2)) < x 0 := Fin.pos_of_ne_zero fun h ↦ by
        rcases (hmem0 0).mp h with rfl | rfl; exacts [hne rfl, hne (Fin.le_zero_iff.mp hi12.le)]
      exact not_avoids_triple3 0 i₁ i₂ (Fin.pos_of_ne_zero hne) hi12 rfl (fun r s ↦ by
        fin_cases r <;> fin_cases s <;> simp [hxi1, hxi2, h0, not_lt_of_gt h0])
        (hav pat211 (by simp [lam]))
    have hi2 : i₂ = Fin.last (m + 1) := by_contra fun hne ↦ by
      have h2l : i₂ < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last _) hne
      have hl : (0 : Fin (m + 2)) < x (Fin.last (m + 1)) := Fin.pos_of_ne_zero fun h ↦ by
        rcases (hmem0 (Fin.last (m + 1))).mp h with hl | hl
        exacts [(hi1 ▸ hi12.trans h2l).ne (hl.trans hi1).symm, hne hl.symm]
      exact not_avoids_triple3 i₁ i₂ (Fin.last (m + 1)) hi12 h2l rfl (fun r s ↦ by
        fin_cases r <;> fin_cases s <;> simp [hxi1, hxi2, hl, not_lt_of_gt hl])
        (hav pat112 (by simp [lam]))
    have hx0 : x 0 = 0 := hi1 ▸ hxi1; have hxl : x (Fin.last (m + 1)) = 0 := hi2 ▸ hxi2
    have hmid_ne : ∀ t : Fin m, x t.castSucc.succ ≠ 0 := fun t ht ↦ by
      rcases (hmem0 t.castSucc.succ).mp ht with h0 | hl
      exacts [absurd (hi1 ▸ h0) (Fin.succ_ne_zero _),
        absurd (hi2 ▸ hl) (Fin.ne_of_val_ne (by simp; omega))]
    let g : Fin m → Fin (m + 1) := fun t ↦ (x t.castSucc.succ).pred (hmid_ne t)
    have hg_inj : Function.Injective g := fun t₁ t₂ hgt ↦ by_contra fun hne ↦ by
      suffices h : ∀ {u v : Fin m}, u < v → g u = g v → False from
        (lt_or_gt_of_ne hne).elim (fun hlt ↦ h hlt hgt) (fun hlt ↦ h hlt hgt.symm)
      intro u v huv heq
      refine not_avoids_of_subseq (e := ![0, u.castSucc.succ, v.castSucc.succ, Fin.last (m + 1)])
        (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
          fin_cases i <;> dsimp
          · exact Fin.succ_pos _
          · exact Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr huv)
          · exact Fin.lt_def.mpr (by simp))
        rfl (fun r s ↦ ?_) (hav pat1221 (by simp [lam]))
      have hpos : (0 : Fin (m + 2)) < x u.castSucc.succ := Fin.pos_of_ne_zero (hmid_ne u)
      have hxuv : x u.castSucc.succ = x v.castSucc.succ := by
        simpa [g, Fin.succ_pred] using congrArg Fin.succ heq
      fin_cases r <;> fin_cases s <;> dsimp only <;>
        simp [hx0, hxl, ← hxuv, hpos, not_lt_of_gt hpos]
    refine ⟨⟨g, hg_inj⟩, Finset.mem_univ _, funext fun i ↦ ?_⟩
    rcases endsZeroWord_cases i with rfl | rfl | ⟨t, rfl⟩ <;> simp [hx0, hxl, g, Fin.succ_pred]

/-- Recurrence `p_{n+1}(Λ) = (n + 1) p_n(Λ) + n!` for `n ≥ 1` and
`Λ = {pat111, pat112, pat211, pat1221}`. -/
theorem avoidingCount_111_112_211_1221_succ (n : ℕ) (hn : 1 ≤ n) :
    avoidingCount (n + 1) {pat111, pat112, pat211, pat1221} =
      (n + 1) * avoidingCount n {pat111, pat112, pat211, pat1221} + n.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let lam : Set (List ℕ) := {pat111, pat112, pat211, pat1221}
  have h12 : ∀ x ∈ avoidingParkingFunctions (m + 2) lam,
      1 ≤ (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card ∧
      (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card ≤ 2 := fun x hx ↦ by
    rw [mem_avoidingParkingFunctions] at hx
    exact ⟨by simpa [show (Finset.univ.filter fun i : Fin (m + 2) ↦ x i ≤ 0) =
        Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0 by ext; simp] using
        isParkingFunction_iff.mp hx.1 0,
      (avoids_pat111_iff x).mp (hx.2 pat111 (Set.mem_insert _ _)) 0⟩
  rw [avoidingCount_def, card_split_one_two (avoidingParkingFunctions (m + 2) lam) 0 h12,
    card_filter_zero_one m, card_filter_zero_two m]

/-- Enumeration of `P_n(111, 112, 211, 1221)` as `Nat.stirlingFirst (n + 1) 2` for `n ≥ 1`. -/
theorem avoidingCount_111_112_211_1221_eq_stirlingFirst (n : ℕ) (hn : 1 ≤ n) :
    avoidingCount n {pat111, pat112, pat211, pat1221} = Nat.stirlingFirst (n + 1) 2 := by
  induction n, hn using Nat.le_induction with
  | base => rw [avoidingCount_111_112_211_1221_one, Nat.stirlingFirst_self]
  | succ k hk ih =>
    rw [avoidingCount_111_112_211_1221_succ k hk, ih, Nat.stirlingFirst_succ_succ (k + 1) 1,
      Nat.stirlingFirst_one_right k]

end Subsection71

/-! ### Subsection 7.2: Theorem 7.3, disproof, repairs & Corollary 7.4 -/

section Subsection72

private lemma repeat_lt_contra {n : ℕ} {x : Fin n → Fin n} (h221 : AvoidsList x pat221)
    (h112 : AvoidsList x pat112) {u v : Fin n} (huv : u < v)
    (hu : 2 ≤ occupationCount x u) (hv : 2 ≤ occupationCount x v) : False := by
  obtain ⟨i₁, i₂, hi12, hxi1, hxi2, _⟩ := two_min_idx_of_ge_two hu
  obtain ⟨j₁, j₂, hj12, hxj1, hxj2, _⟩ := two_min_idx_of_ge_two hv
  have hne : i₂ ≠ j₂ := fun h ↦ huv.ne (hxi2.symm.trans (h ▸ hxj2))
  exact (lt_or_gt_of_ne hne).elim
    (fun h ↦ huv.ne (hxi2.symm.trans
      ((eq_of_lt_lt_eq_avoids_112_221 h112 h221 hi12 h (hxi1.trans hxi2.symm)).symm.trans hxj2)))
    (fun h ↦ huv.ne (hxi2.symm.trans
      ((eq_of_lt_lt_eq_avoids_112_221 h112 h221 hj12 h (hxj1.trans hxj2.symm)).trans hxj2)))

private lemma avoids_221_112_unique_repeat {n : ℕ} {x : Fin n → Fin n}
    (h221 : AvoidsList x pat221) (h112 : AvoidsList x pat112) {a b : Fin n} (hab : a ≠ b)
    (ha : 2 ≤ occupationCount x a) : occupationCount x b ≤ 1 :=
  not_lt.mp fun hgt ↦ (lt_or_gt_of_ne hab).elim (fun h ↦ repeat_lt_contra h221 h112 h ha hgt)
    (fun h ↦ repeat_lt_contra h221 h112 h hgt ha)

private lemma repeat_target_card {n j : ℕ} (hj2 : 2 ≤ j) (S : Finset (Fin n)) (hS : S.card = j) :
    (insert (S.min' (Finset.card_pos.mp (by omega))) Sᶜ).card = n - j + 1 := by
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.not.mpr (not_not.mpr (Finset.min'_mem _ _))),
    Finset.card_compl, Fintype.card_fin, hS]

private noncomputable def mkRepeatWord {n j : ℕ} (hj2 : 2 ≤ j) (S : Finset (Fin n))
    (hS : S.card = j) (w : Equiv.Perm (Fin (n - j + 1))) : Fin n → Fin n :=
  let a := S.min' (Finset.card_pos.mp (by omega))
  let e := (insert a Sᶜ).orderIsoOfFin (repeat_target_card hj2 S hS)
  fun i ↦ if hi : i.1 < n - j + 1 then (e (w ⟨i.1, hi⟩)).1 else a

private lemma occupationCount_mkRepeatWord {n j : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n)
    (S : Finset (Fin n)) (hS : S.card = j) (w : Equiv.Perm (Fin (n - j + 1))) (v : Fin n) :
    occupationCount (mkRepeatWord hj2 S hS w) v =
      if v = S.min' (Finset.card_pos.mp (by omega)) then j else if v ∉ S then 1 else 0 := by
  classical
  let a := S.min' (Finset.card_pos.mp (by omega))
  let T : Finset (Fin n) := insert a Sᶜ
  let e : Fin (n - j + 1) ≃o T := T.orderIsoOfFin (repeat_target_card hj2 S hS)
  let x := mkRepeatWord hj2 S hS w
  have hn_eq : n - j + 1 + (j - 1) = n := by omega
  have hsum : occupationCount x v = (∑ i : Fin (n - j + 1), if (e (w i)).1 = v then 1 else 0) +
      (∑ _ : Fin (j - 1), if a = v then 1 else 0) := by
    rw [occupationCount_apply, Finset.card_filter, ← Fintype.sum_equiv (finCongr hn_eq) _
      (fun i ↦ if x i = v then 1 else 0) (fun _ ↦ rfl), Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · rw [show x ((finCongr hn_eq) (Fin.castAdd (j - 1) i)) = (e (w i)).1 from
        dite_eq_left_of_eq_true (eq_true i.isLt)]
    · rw [show x ((finCongr hn_eq) (Fin.natAdd (n - j + 1) i)) = a from
        dite_eq_right_of_eq_false (eq_false (by simp; omega))]
  have hhead : (∑ i : Fin (n - j + 1), if (e (w i)).1 = v then 1 else 0) =
      if v ∈ T then 1 else 0 := by
    rw [Fintype.sum_equiv w _ (fun k ↦ if (e k).1 = v then 1 else 0) (fun _ ↦ rfl),
      Fintype.sum_equiv e.toEquiv (fun k ↦ if (e k).1 = v then 1 else 0)
        (fun t : T ↦ if t.1 = v then 1 else 0) (fun _ ↦ rfl),
      Finset.univ_eq_attach, Finset.sum_attach T (fun t ↦ if t = v then 1 else 0),
      Finset.sum_ite_eq' T v (fun _ ↦ 1)]
  rw [hsum, hhead, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  by_cases hva : v = a
  · subst hva; simp [T, a, Finset.min'_mem]; omega
  · have hne : a ≠ v := Ne.symm hva
    dsimp only [a] at hva hne; by_cases hvS : v ∈ S <;> simp [T, a, hva, hne, hvS]

private lemma avoids_mkRepeatWord_tail {n j : ℕ} (hj2 : 2 ≤ j)
    (S : Finset (Fin n)) (hS : S.card = j) (w : Equiv.Perm (Fin (n - j + 1))) {σ : List ℕ}
    (hlen : σ.length = 3) (h01 : σ[0]'(by omega) = σ[1]'(by omega))
    (h02 : σ[0]'(by omega) ≠ σ[2]'(by omega)) :
    AvoidsList (mkRepeatWord hj2 S hS w) σ := by
  let a := S.min' (Finset.card_pos.mp (by omega))
  let eT := (insert a Sᶜ : Finset (Fin n)).orderIsoOfFin (repeat_target_card hj2 S hS)
  let x := mkRepeatWord hj2 S hS w
  rw [avoidsList_iff]; rintro ⟨e, he, hiso⟩
  let r0 : Fin σ.length := ⟨0, by omega⟩; let r1 : Fin σ.length := ⟨1, by omega⟩
  let r2 : Fin σ.length := ⟨2, by omega⟩
  have hlt01 : r0 < r1 := Fin.lt_def.mpr (by dsimp [r0, r1]; omega)
  have hlt12 : r1 < r2 := Fin.lt_def.mpr (by dsimp [r1, r2]; omega)
  have h01_eq : x (e r0) = x (e r1) := iso_eq_of hiso h01
  have he1 : n - j + 1 ≤ (e r1).1 := by_contra fun hlt ↦ by
    have h1 : (e r1).1 < n - j + 1 := not_le.mp hlt
    have h0 : (e r0).1 < n - j + 1 := lt_trans (he hlt01) h1
    have hx01 := h01_eq; dsimp only [x, mkRepeatWord] at hx01
    rw [dite_eq_left_of_eq_true (eq_true h0), dite_eq_left_of_eq_true (eq_true h1)] at hx01
    exact (he hlt01).ne (Fin.ext (by
      simpa using congrArg Fin.val (w.injective (eT.injective (Subtype.ext hx01)))))
  have h12_eq : x (e r1) = x (e r2) := by
    have h2 : ¬ (e r2).1 < n - j + 1 := not_lt.mpr (le_trans he1 (le_of_lt (he hlt12)))
    dsimp only [x, mkRepeatWord]
    rw [dite_eq_right_of_eq_false (eq_false (not_lt.mpr he1)),
      dite_eq_right_of_eq_false (eq_false h2)]
  exact (lt_or_gt_of_ne h02).elim (fun h ↦ (iso_lt_of hiso (r := r0) (s := r2) h).ne)
    (fun h ↦ (iso_lt_of hiso (r := r2) (s := r0) h).ne.symm) (h01_eq.trans h12_eq)

private lemma mem_avoiding_mkRepeatWord {n j l : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) (hjl : j ≤ l)
    (S : Finset (Fin n)) (hS : S.card = j) (w : Equiv.Perm (Fin (n - j + 1))) :
    mkRepeatWord hj2 S hS w ∈ avoidingParkingFunctions n {patOnes l, pat221, pat112} := by
  let a := S.min' (Finset.card_pos.mp (by omega))
  let x := mkRepeatWord hj2 S hS w
  have hocc := occupationCount_mkRepeatWord hj2 hjn S hS w
  have hpf : IsParkingFunction x := by
    rw [isParkingFunction_iff_isParkingCount, isParkingCount_iff]
    refine ⟨degree_occupationCount x, fun r ↦ ?_⟩
    let R := Finset.univ.filter (· ≤ r : Fin n → Prop)
    have hRc : R.card = r.1 + 1 := card_fin_le r
    change r.1 + 1 ≤ ∑ v ∈ R, occupationCount x v
    by_cases hra : r < a
    · have hones : ∀ v ∈ R, occupationCount x v = 1 := fun v hv ↦ by
        have hvr := (Finset.mem_filter.mp hv).2
        have hvS : v ∉ S := fun hs ↦ not_lt.mpr (Finset.min'_le S v hs) (lt_of_le_of_lt hvr hra)
        have hva : v ≠ a := (lt_of_le_of_lt hvr hra).ne
        rw [hocc v]; dsimp only [a] at hva; simp [hva, hvS]
      rw [Finset.sum_congr rfl hones, Finset.sum_const, smul_eq_mul, mul_one, hRc]
    · have hsplit := (Finset.card_sdiff_add_card_inter R S).symm
      have hRS_le : (R ∩ S).card ≤ j :=
        (Finset.card_le_card Finset.inter_subset_right).trans hS.le
      have hsub : insert a (R \ S) ⊆ R := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hra⟩, Finset.sdiff_subset⟩
      have hle_sum := Finset.sum_le_sum_of_subset (f := occupationCount x) hsub
      rw [Finset.sum_insert (fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.min'_mem _ _)), hocc a]
        at hle_sum; dsimp only [a] at hle_sum; simp only [↓reduceIte] at hle_sum
      have hones : ∀ v ∈ R \ S, occupationCount x v = 1 := fun v hv ↦ by
        have hvS := (Finset.mem_sdiff.mp hv).2
        have hva : v ≠ a := fun h ↦ hvS (h ▸ Finset.min'_mem _ _)
        rw [hocc v]; dsimp only [a] at hva; simp [hva, hvS]
      rw [Finset.sum_congr rfl hones, Finset.sum_const, smul_eq_mul, mul_one] at hle_sum; omega
  refine mem_avoidingParkingFunctions.mpr ⟨hpf, fun σ hσ ↦ ?_⟩
  rcases hσ with rfl | rfl | rfl
  · change AvoidsList x (List.replicate (l + 1) 1)
    rw [← hasLimitedPreferences_iff_avoidsList_replicate, hasLimitedPreferences_def]
    intro v; rw [hocc v]; split_ifs <;> omega
  · exact avoids_mkRepeatWord_tail hj2 S hS w rfl rfl (by decide : (2 : ℕ) ≠ 1)
  · exact avoids_mkRepeatWord_tail hj2 S hS w rfl rfl (by decide : (1 : ℕ) ≠ 2)

private lemma card_fiber_repeatWord {n j l : ℕ} (hj2 : 2 ≤ j) (hjn : j ≤ n) (hjl : j ≤ l) :
    ((avoidingParkingFunctions n {patOnes l, pat221, pat112}).filter
      fun x ↦ ∃ a : Fin n, occupationCount x a = j).card =
      n.choose j * (n - j + 1).factorial := by
  classical
  let sets := (Finset.univ : Finset (Fin n)).powersetCard j
  rw [← show (sets.attach ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (n - j + 1))))).card =
      n.choose j * (n - j + 1).factorial by simp [sets, Fintype.card_perm]]
  refine (Finset.card_bij
    (fun (p : {S // S ∈ sets} × Equiv.Perm (Fin (n - j + 1))) _ ↦
      mkRepeatWord hj2 p.1.1 (Finset.mem_powersetCard.mp p.1.2).2 p.2) ?_ ?_ ?_).symm
  · rintro ⟨⟨S, hS⟩, w⟩ _; have hSc := (Finset.mem_powersetCard.mp hS).2
    exact Finset.mem_filter.mpr ⟨mem_avoiding_mkRepeatWord hj2 hjn hjl S hSc w,
      ⟨S.min' (Finset.card_pos.mp (by omega)),
        by rw [occupationCount_mkRepeatWord hj2 hjn S hSc w]; simp⟩⟩
  · rintro ⟨⟨S₁, hS₁⟩, w₁⟩ _ ⟨⟨S₂, hS₂⟩, w₂⟩ _ heq
    have hS1c := (Finset.mem_powersetCard.mp hS₁).2
    have hS2c := (Finset.mem_powersetCard.mp hS₂).2
    let a₁ := S₁.min' (Finset.card_pos.mp (by omega))
    let a₂ := S₂.min' (Finset.card_pos.mp (by omega))
    have hocc_eq : ∀ v : Fin n, (if v = a₁ then j else if v ∉ S₁ then 1 else 0) =
        (if v = a₂ then j else if v ∉ S₂ then 1 else 0) := fun v ↦ by
      have h := congrArg (fun x ↦ occupationCount x v) heq
      rwa [occupationCount_mkRepeatWord hj2 hjn S₁ hS1c w₁ v,
        occupationCount_mkRepeatWord hj2 hjn S₂ hS2c w₂ v] at h
    have ha_eq : a₁ = a₂ := by_contra fun _ ↦ by have h := hocc_eq a₁; split_ifs at h <;> omega
    have hS_eq : S₁ = S₂ := by
      ext v; have h := hocc_eq v; rw [← ha_eq] at h; by_cases hva : v = a₁
      · rw [hva]; exact ⟨fun _ ↦ ha_eq ▸ Finset.min'_mem _ _, fun _ ↦ Finset.min'_mem _ _⟩
      · by_cases h1 : v ∈ S₁ <;> by_cases h2 : v ∈ S₂ <;> simp [hva, h1, h2] at h ⊢
    subst hS_eq; refine Prod.ext (Subtype.ext rfl) (Equiv.ext fun k ↦ ?_)
    have h := congrFun heq ⟨k.1, by omega⟩; dsimp only [mkRepeatWord] at h
    rw [dite_eq_left_of_eq_true (eq_true k.isLt), dite_eq_left_of_eq_true (eq_true k.isLt)] at h
    simpa [Fin.eta] using
      ((insert a₁ S₁ᶜ).orderIsoOfFin (repeat_target_card hj2 S₁ hS1c)).injective (Subtype.ext h)
  · intro x hx; simp only [Finset.mem_filter, mem_avoidingParkingFunctions] at hx
    obtain ⟨⟨hpf, hav⟩, ⟨a, ha_occ⟩⟩ := hx
    have h221 := hav pat221 (by simp); have h112 := hav pat112 (by simp)
    have huniq : ∀ b : Fin n, b ≠ a → occupationCount x b ≤ 1 :=
      fun b hba ↦ avoids_221_112_unique_repeat h221 h112 hba.symm (by omega)
    let T := Finset.univ.filter fun v : Fin n ↦ 0 < occupationCount x v
    let S := insert a Tᶜ
    have haT : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hT1 : ∀ v ∈ T.erase a, occupationCount x v = 1 := fun v hv ↦ by
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
      have := huniq v (Finset.mem_erase.mp hv).1; omega
    have hTcard : T.card = n - j + 1 := by
      have hsum : n = j + (T.card - 1) := by
        conv_lhs => rw [← sum_occupationCount x]
        rw [← Finset.sum_subset (Finset.subset_univ T) fun v _ hv ↦ by simpa [T] using hv,
          ← Finset.add_sum_erase T _ haT, ha_occ, Finset.sum_congr rfl hT1,
          Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem haT]
      have := Finset.card_pos.mpr ⟨a, haT⟩; omega
    have hScard : S.card = j := by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.not.mpr (not_not.mpr haT)),
        Finset.card_compl, Fintype.card_fin, hTcard]; omega
    have ha_lt : ∀ u ∈ Tᶜ, a < u := fun u hu ↦ by_contra fun hge ↦ by
      have hua : u < a := lt_of_le_of_ne (not_lt.mp hge) fun h ↦ Finset.mem_compl.mp hu (h ▸ haT)
      let r : Fin n := ⟨a.1 - 1, by have := Fin.lt_def.mp hua; omega⟩
      let R := Finset.univ.filter (· ≤ r : Fin n → Prop)
      have huR : u ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.le_def.mpr (by have := Fin.lt_def.mp hua; dsimp [r]; omega)⟩
      have hle_sum : ∑ v ∈ R, occupationCount x v ≤ (R.erase u).card := by
        rw [← Finset.add_sum_erase R _ huR,
          (by simpa [T] using Finset.mem_compl.mp hu : occupationCount x u = 0), zero_add]
        exact (Finset.sum_le_sum fun v hv ↦ huniq v (Fin.lt_def.mpr (by
          have := Fin.le_def.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
          dsimp [r] at *; omega)).ne).trans (by simp)
      have := (isParkingCount_iff.mp ((isParkingFunction_iff_isParkingCount x).mp hpf)).2 r
      rw [Finset.card_erase_of_mem huR, card_fin_le r] at hle_sum
      change r.1 + 1 ≤ ∑ v ∈ R, occupationCount x v at this; omega
    have hmin_eq : S.min' (Finset.card_pos.mp (by omega)) = a :=
      le_antisymm (Finset.min'_le S a (Finset.mem_insert_self _ _))
        (Finset.le_min' S _ a fun v hv ↦ (Finset.mem_insert.mp hv).elim (· ▸ le_rfl)
          fun hv' ↦ le_of_lt (ha_lt v hv'))
    obtain ⟨i₀, i₁, hi01, hxi₀, hxi₁, hI_min⟩ :=
      two_min_idx_of_ge_two (by omega : 2 ≤ occupationCount x a)
    have htail_eq : ∀ k : Fin n, i₁ ≤ k → x k = a := fun k hik ↦
      (eq_or_lt_of_le hik).elim (· ▸ hxi₁) fun hlt ↦
        (eq_of_lt_lt_eq_avoids_112_221 h112 h221 hi01 hlt (hxi₀.trans hxi₁.symm)).trans hxi₁
    have hi1_val : i₁.1 = n - j + 1 := by
      have hc := congrArg Finset.card (by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨hI_min k, fun h ↦ h.elim (· ▸ hxi₀) (htail_eq k)⟩ :
        (Finset.univ.filter fun k : Fin n ↦ x k = a) =
          insert i₀ (Finset.univ.filter fun k : Fin n ↦ i₁ ≤ k))
      rw [← occupationCount_apply, ha_occ,
        Finset.card_insert_of_notMem (by simp [not_le.mpr hi01]), card_fin_ge i₁] at hc
      have := i₁.isLt; omega
    let U : Finset (Fin n) := insert (S.min' (Finset.card_pos.mp (by omega))) Sᶜ
    have hU_eq : U = T := by
      rw [show U = insert a Sᶜ by simp [U, hmin_eq]]; ext v
      simp only [S, Finset.mem_insert, Finset.mem_compl, not_or, not_not]
      exact ⟨fun h ↦ h.elim (· ▸ haT) (·.2), fun h ↦ by by_cases hva : v = a <;> simp [hva, h]⟩
    let eT : Fin (n - j + 1) ≃o U := U.orderIsoOfFin (repeat_target_card hj2 S hScard)
    have hmemU : ∀ k : Fin (n - j + 1), x ⟨k.1, by omega⟩ ∈ U := fun k ↦
      hU_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [occupationCount_apply]; exact Finset.card_pos.mpr ⟨⟨k.1, by omega⟩, by simp⟩⟩
    let f : Fin (n - j + 1) → Fin (n - j + 1) := fun k ↦ eT.symm ⟨x ⟨k.1, by omega⟩, hmemU k⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ hfk ↦ by_contra fun hne ↦ by
      have hx_eq := congrArg Subtype.val (eT.symm.injective hfk)
      have hpne : (⟨k₁.1, by omega⟩ : Fin n) ≠ ⟨k₂.1, by omega⟩ :=
        fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))
      have ha' : x ⟨k₁.1, by omega⟩ = a := by_contra fun h ↦ by
        have := huniq _ h; have := two_le_occupationCount_of_ne x hpne hx_eq; omega
      have hi0 : ∀ k : Fin (n - j + 1), x ⟨k.1, by omega⟩ = a →
          (⟨k.1, by omega⟩ : Fin n) = i₀ := fun k hk ↦ (hI_min _ hk).resolve_right
        (not_le_of_gt (Fin.lt_def.mpr (by rw [hi1_val]; exact k.isLt)))
      exact hpne ((hi0 k₁ ha').trans (hi0 k₂ (hx_eq.symm.trans ha')).symm)
    refine ⟨⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩⟩,
        Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩⟩,
      Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, funext fun i ↦ ?_⟩
    dsimp only [mkRepeatWord]; split_ifs with hi
    · change (eT (f ⟨i.1, hi⟩)).1 = x i; simp [f, Fin.eta]
    · rw [hmin_eq]; exact (htail_eq i (Fin.le_def.mpr (by rw [hi1_val]; omega))).symm

/-- First equality of Theorem `\ref{thm: 221-112-1k}` (holds unconditionally for all
`n ≥ 1`, `l ≥ 1`). -/
theorem avoidingCount_patOnes_221_112_eq (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) :
    avoidingCount n {patOnes l, pat221, pat112} =
      n.factorial + ∑ j ∈ Finset.Icc 2 l, n.choose j * (n - j + 1).factorial := by
  classical
  let lam : Set (List ℕ) := {patOnes l, pat221, pat112}
  let maxOcc : (Fin n → Fin n) → ℕ := fun x ↦ Finset.univ.sup (occupationCount x)
  have hmax_mem : ∀ x ∈ avoidingParkingFunctions n lam, maxOcc x ∈ Finset.Icc 1 (min l n) :=
    fun x hx ↦ Finset.mem_Icc.mpr ⟨by_contra fun hlt ↦ by
        have hz : ∀ v : Fin n, occupationCount x v = 0 := fun v ↦ by
          have := Finset.le_sup (f := occupationCount x) (Finset.mem_univ v)
          dsimp only [maxOcc] at hlt; omega
        have := sum_occupationCount x; simp [hz] at this; omega,
      le_min (Finset.sup_le fun v _ ↦ (hasLimitedPreferences_def l x).mp
          ((hasLimitedPreferences_iff_avoidsList_replicate l x).mpr
            ((mem_avoidingParkingFunctions.mp hx).2 (patOnes l) (Set.mem_insert _ _))) v)
        (Finset.sup_le fun v _ ↦ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ v)).trans_eq (sum_occupationCount x))⟩
  have hsplit := Finset.card_eq_sum_card_fiberwise (f := maxOcc)
    (s := avoidingParkingFunctions n lam) (t := Finset.Icc 1 (min l n))
    (fun x hx ↦ Finset.mem_coe.mpr (hmax_mem x hx))
  have hIcc_split : Finset.Icc 1 (min l n) = insert 1 (Finset.Icc 2 (min l n)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [avoidingCount_def, hsplit, hIcc_split, Finset.sum_insert (fun h ↦ by simp at h)]
  have h1 : ((avoidingParkingFunctions n lam).filter fun x ↦ maxOcc x = 1).card =
      n.factorial := by
    rw [← show (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial by
      simp [Fintype.card_perm]]
    refine (Finset.card_bij (fun (π : Equiv.Perm (Fin n)) _ ↦ fun i ↦ π i) (fun π _ ↦ ?_)
      (fun _ _ _ _ h ↦ Equiv.ext fun i ↦ congrFun h i) fun x hx ↦ ?_).symm
    · have hmem : (fun i ↦ π i) ∈ avoidingParkingFunctions n lam := by
        refine mem_avoidingParkingFunctions.mpr
          ⟨(isParkingFunction_iff_exists_perm_le _).mpr ⟨π.symm, fun i ↦ by simp⟩, fun σ hσ ↦ ?_⟩
        rw [avoidsList_iff_lt_and_eq]; rintro ⟨e, he, _, heq⟩
        have hlen : 2 ≤ σ.length := by
          rcases hσ with rfl | rfl | rfl; · simp; omega
          all_goals decide
        have h01 : σ[0] = σ[1] := by
          rcases hσ with rfl | rfl | rfl; · simp
          all_goals rfl
        exact absurd (he.injective (π.injective ((heq ⟨0, by omega⟩ ⟨1, by omega⟩).mpr h01)))
          (Fin.ne_of_val_ne Nat.zero_ne_one)
      refine Finset.mem_filter.mpr ⟨hmem, le_antisymm (Finset.sup_le fun v _ ↦ ?_)
        (Finset.mem_Icc.mp (hmax_mem _ hmem)).1⟩
      rw [occupationCount_apply]; exact Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ ↦
        π.injective ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
    · simp only [Finset.mem_filter] at hx
      have hinj : Function.Injective x := fun i₁ i₂ heq ↦ by_contra fun hne ↦ by
        have := Finset.le_sup (f := occupationCount x) (Finset.mem_univ (x i₁))
        have := two_le_occupationCount_of_ne x hne heq; dsimp only [maxOcc] at hx; omega
      exact ⟨Equiv.ofBijective x ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩,
        Finset.mem_univ _, rfl⟩
  have hge2 : ∀ j ∈ Finset.Icc 2 (min l n),
      ((avoidingParkingFunctions n lam).filter fun x ↦ maxOcc x = j).card =
        n.choose j * (n - j + 1).factorial := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have hj_eq : ((avoidingParkingFunctions n lam).filter fun x ↦ maxOcc x = j) =
        (avoidingParkingFunctions n lam).filter
          fun x ↦ ∃ a : Fin n, occupationCount x a = j := by
      ext x; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hx, hm⟩ ↦ ?_, fun ⟨hx, a, ha⟩ ↦ ⟨hx, ?_⟩⟩
      · obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (occupationCount x); exact ⟨hx, a, ha.symm.trans hm⟩
      · refine le_antisymm (Finset.sup_le fun b _ ↦ ?_)
          (ha ▸ Finset.le_sup (f := occupationCount x) (Finset.mem_univ a))
        by_cases hba : b = a; · rw [hba, ha]
        · have hx' := (mem_avoidingParkingFunctions.mp hx).2
          exact (avoids_221_112_unique_repeat (hx' pat221 (by simp [lam]))
            (hx' pat112 (by simp [lam])) (Ne.symm hba) (by omega)).trans (by omega)
    rw [hj_eq]; exact card_fiber_repeatWord hj.1 (le_trans hj.2 (min_le_right _ _))
      (le_trans hj.2 (min_le_left _ _))
  rw [h1, Finset.sum_congr rfl hge2]; congr 1
  by_cases hln : l ≤ n; · rw [min_eq_left hln]
  · rw [min_eq_right (le_of_not_ge hln)]
    exact (sum_Icc_choose_eq n n l hn (le_of_not_ge hln) le_rfl).symm

private lemma choose_mul_sub_add_one_factorial_rat (n j : ℕ) (hj : j ≤ n + 1) :
    ((n.choose j * (n - j + 1).factorial : ℕ) : ℚ) =
      (n.factorial : ℚ) * (((n : ℚ) - (j : ℚ) + 1) / (j.factorial : ℚ)) := by
  rcases eq_or_lt_of_le hj with rfl | hjn; · simp
  have hjn' : j ≤ n := Nat.lt_succ_iff.mp hjn
  have hch : (n.choose j : ℚ) * j.factorial * (n - j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn'
  have hfacQ : ((n - j + 1).factorial : ℚ) = ((n : ℚ) - j + 1) * (n - j).factorial := by
    rw [(by exact_mod_cast Nat.factorial_succ (n - j) :
        ((n - j + 1).factorial : ℚ) = ((n - j + 1 : ℕ) : ℚ) * (n - j).factorial),
      Nat.cast_add, Nat.cast_sub hjn', Nat.cast_one]
  rw [Nat.cast_mul, hfacQ, ← mul_div_assoc,
    eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
    show (n.choose j : ℚ) * (((n : ℚ) - j + 1) * (n - j).factorial) * j.factorial =
      (n.choose j * j.factorial * (n - j).factorial) * ((n : ℚ) - j + 1) by ring, hch]

private lemma avoidingCount_patOnes_ge (n l : ℕ) (hn : 1 ≤ n) (hl : n + 1 ≤ l) :
    avoidingCount n {patOnes l, pat221, pat112} =
      avoidingCount n {patOnes (n + 1), pat221, pat112} := by
  rw [avoidingCount_patOnes_221_112_eq n l hn (by omega),
    avoidingCount_patOnes_221_112_eq n (n + 1) hn (by omega),
    sum_Icc_choose_eq n (n + 1) l (by omega) hl (Nat.le_succ n)]

/-- Sharp repair (bound `l ≤ n + 1`) for the second rational equality of Theorem
`\ref{thm: 221-112-1k}`. -/
theorem avoidingCount_patOnes_221_112_eq_rat_of_le (n l : ℕ) (hn : 1 ≤ n)
    (hl1 : 1 ≤ l) (hl2 : l ≤ n + 1) :
    (avoidingCount n {patOnes l, pat221, pat112} : ℚ) = (n.factorial : ℚ) *
      (1 + ∑ j ∈ Finset.Icc 2 l, ((n : ℚ) - (j : ℚ) + 1) / (j.factorial : ℚ)) := by
  have hcast : (avoidingCount n {patOnes l, pat221, pat112} : ℚ) = (n.factorial : ℚ) +
      ∑ j ∈ Finset.Icc 2 l, ((n.choose j * (n - j + 1).factorial : ℕ) : ℚ) := by
    exact_mod_cast avoidingCount_patOnes_221_112_eq n l hn hl1
  rw [hcast, Finset.sum_congr rfl fun j hj ↦
      choose_mul_sub_add_one_factorial_rat n j (le_trans (Finset.mem_Icc.mp hj).2 hl2),
    ← Finset.mul_sum]; ring

/-- Disproof of the unguarded second rational equality in Theorem 7.3:
for `n = 1` and `l = 3`, the LHS equals `1` while the RHS equals `5 / 6`. -/
theorem thm221_112_1k_second_equality_false :
    ¬ (∀ n l : ℕ, 1 ≤ n → 1 ≤ l →
        (avoidingCount n {patOnes l, pat221, pat112} : ℚ) = (n.factorial : ℚ) *
          (1 + ∑ j ∈ Finset.Icc 2 l, ((n : ℚ) - (j : ℚ) + 1) / (j.factorial : ℚ))) := by
  intro h; have h13 := h 1 3 (by omega) (by omega)
  have hlhs : avoidingCount 1 {patOnes 3, pat221, pat112} = 1 := by
    rw [avoidingCount_patOnes_221_112_eq 1 3 (by omega) (by omega)]; decide
  simp only [hlhs, Nat.factorial_one, Nat.cast_one, one_mul,
    Finset.sum_Icc_succ_top (by decide : 2 ≤ 3), Finset.Icc_self, Finset.sum_singleton] at h13
  norm_num [Nat.factorial] at h13

/-- Exact equivalence characterizing when the rational formula in Theorem `\ref{thm: 221-112-1k}`
holds (`l ≤ n + 1`). -/
theorem avoidingCount_patOnes_221_112_eq_rat_iff (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) :
    ((avoidingCount n {patOnes l, pat221, pat112} : ℚ) = (n.factorial : ℚ) *
        (1 + ∑ j ∈ Finset.Icc 2 l, ((n : ℚ) - (j : ℚ) + 1) / (j.factorial : ℚ))) ↔
      l ≤ n + 1 := by
  refine ⟨fun heq ↦ ?_, fun hle ↦ avoidingCount_patOnes_221_112_eq_rat_of_le n l hn hl hle⟩
  by_contra hlt; have hl2 : n + 2 ≤ l := not_le.mp hlt
  have hlhs := avoidingCount_patOnes_221_112_eq_rat_of_le n (n + 1) hn (by omega) le_rfl
  rw [← avoidingCount_patOnes_ge n l hn (by omega)] at hlhs
  rw [hlhs, sum_Icc_split 2 (n + 1) l (by omega) (by omega)] at heq
  have hfac_pos : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsum_neg : ∑ j ∈ Finset.Icc (n + 2) l, ((n : ℚ) - j + 1) / j.factorial < 0 :=
    Finset.sum_neg (fun j hj ↦ by
      have : ((n + 2 : ℕ) : ℚ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      push_cast at this; rw [div_eq_mul_inv]
      exact mul_neg_of_neg_of_pos (by linarith)
        (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos j))))
      ⟨n + 2, Finset.mem_Icc.mpr ⟨le_rfl, hl2⟩⟩
  nlinarith

/-- Truncated repair of the second equality in Theorem `\ref{thm: 221-112-1k}`, valid for all
`n ≥ 1` and `l ≥ 1`. -/
theorem avoidingCount_patOnes_221_112_eq_rat_min (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) :
    (avoidingCount n {patOnes l, pat221, pat112} : ℚ) = (n.factorial : ℚ) *
      (1 + ∑ j ∈ Finset.Icc 2 (min l (n + 1)), ((n : ℚ) - (j : ℚ) + 1) / (j.factorial : ℚ)) := by
  by_cases hle : l ≤ n + 1
  · rw [min_eq_left hle]; exact avoidingCount_patOnes_221_112_eq_rat_of_le n l hn hl hle
  · rw [min_eq_right (by omega : n + 1 ≤ l), avoidingCount_patOnes_ge n l hn (by omega)]
    exact avoidingCount_patOnes_221_112_eq_rat_of_le n (n + 1) hn (by omega) le_rfl

/-- Corollary (`\ell = 2`): `p_n(111, 221, 112) = n! + (n - 1)! \binom{n}{2}` for `n ≥ 1`. -/
theorem avoidingCount_111_221_112_eq (n : ℕ) (hn : 1 ≤ n) :
    avoidingCount n {pat111, pat221, pat112} = n.factorial + (n - 1).factorial * n.choose 2 := by
  change avoidingCount n {patOnes 2, pat221, pat112} = _
  rw [avoidingCount_patOnes_221_112_eq n 2 hn (by omega), Finset.Icc_self, Finset.sum_singleton]
  rcases eq_or_lt_of_le hn with rfl | _; · simp
  · rw [show n - 2 + 1 = n - 1 by omega, mul_comm]

/-- Corollary (`\ell = 2`): `2 p_n(111, 221, 112) = (n + 1)!` for `n ≥ 1`. -/
theorem two_mul_avoidingCount_111_221_112 (n : ℕ) (hn : 1 ≤ n) :
    2 * avoidingCount n {pat111, pat221, pat112} = (n + 1).factorial := by
  rw [avoidingCount_111_221_112_eq n hn]
  have hch : n.choose 2 * 2 = n * (n - 1) := by
    simpa [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two, mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
  have hfac_n : (n - 1).factorial * n = n.factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp [Nat.factorial_succ, mul_comm]
  rw [show 2 * (n.factorial + (n - 1).factorial * n.choose 2) =
      2 * n.factorial + (n - 1).factorial * (n.choose 2 * 2) by ring, hch, ← mul_assoc, hfac_n,
    show 2 * n.factorial + n.factorial * (n - 1) = n.factorial * (2 + (n - 1)) by ring,
    show 2 + (n - 1) = n + 1 by omega, mul_comm, Nat.factorial_succ]

/-- Rational form of the `\ell = 2` corollary: `p_n(111, 221, 112) = (n + 1)! / 2`. -/
theorem avoidingCount_111_221_112_eq_rat (n : ℕ) (hn : 1 ≤ n) :
    (avoidingCount n {pat111, pat221, pat112} : ℚ) = ((n + 1).factorial : ℚ) / 2 := by
  have h : (2 : ℚ) * (avoidingCount n {pat111, pat221, pat112} : ℚ) =
      ((n + 1).factorial : ℚ) := by exact_mod_cast two_mul_avoidingCount_111_221_112 n hn
  linarith

/-- Reversal symmetry connects the `\ell = 2` corollary to Theorem `\ref{thm: 211-122}`:
`p_n(111, 221, 112) = p_n(111, 211, 122)`. -/
theorem avoidingCount_111_221_112_eq_211_122 (n : ℕ) :
    avoidingCount n {pat111, pat221, pat112} = avoidingCount n {pat111, pat211, pat122} := by
  rw [← show List.reverse '' ({pat111, pat211, pat122} : Set (List ℕ)) =
      {pat111, pat221, pat112} by
    ext τ; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨s, rfl | rfl | rfl, rfl⟩ <;> decide,
      by rintro (rfl | rfl | rfl); exacts [⟨pat111, Or.inl rfl, rfl⟩,
        ⟨pat122, Or.inr (Or.inr rfl), rfl⟩, ⟨pat211, Or.inr (Or.inl rfl), rfl⟩]⟩]
  exact avoidingCount_reverse_set n {pat111, pat211, pat122}

end Subsection72

end Papers.arxiv_2610_02489
