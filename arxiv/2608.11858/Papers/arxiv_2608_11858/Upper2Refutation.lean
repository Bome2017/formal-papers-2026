module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Tight Scale-Locality
   Bound for Partial Detection in Non-Adaptive Group Testing", arXiv:2608.11858,
   https://arxiv.org/abs/2608.11858. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11858.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of the Literal Arbitrary-`δ` Upper Bound (`Theorem 6` / `\label{thm:upper2}`)

Proves that the literal statement of Theorem 6 in `arXiv:2608.11858`
cannot hold simultaneously for all `1 ≤ ℓ ≤ n / 16`, all `0 < δ < 1`, and all defective sets
`I ⊆ Fin n` with `|I| ≥ ℓ`.

## Proof summary

1. For any candidate constant `C > 0`, pick `ℓ = 2 ^ r + 1` (with `r` sufficiently large),
   `n = ℓ ^ 4` (satisfying `16 * ℓ ≤ n`), and `δ = 1 / (2 * choose n ℓ) ∈ (0, 1)`.
2. A union bound over all `choose n ℓ` subsets of size `ℓ` yields a deterministic seed whose tests
   succeed on every `ℓ`-subset, hence separate all `ℓ`-subsets (`ℓ`-separable matrix).
3. Deleting at most `k + 1` columns (where `k = 2 ^ (r - 1) = (ℓ - 1) / 2`) yields a `k`-cover-free
   family of at least `n - (k + 1)` columns in `2 ^ (Fin q)`.
4. By Bassalygo/Du–Hwang induction on `k`, any `k`-cover-free family on `q` rows with strictly more
   than `q` columns satisfies `(k + 1) * (k + 2) ≤ 2 * q`, so `q = Ω(ℓ ^ 2)`, contradicting the
   claimed upper bound `O(C * ℓ * (log₂ ℓ) ^ 3)`.

## Main results

- `Papers.arxiv_2608_11858.IsCoverFree`: `k`-cover-free set family on a finite universe.
- `Papers.arxiv_2608_11858.two_mul_card_ge_of_coverFree`: Bassalygo / Du–Hwang quadratic row
  lower bound `(k + 1) * (k + 2) ≤ 2 * q` when `q < |ℱ|`.
- `Papers.arxiv_2608_11858.not_theorem_upper2_literal`: refutation of the literal `thm:upper2`
  statement under standard Lean axioms.
-/

public section

noncomputable section

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

namespace Papers.arxiv_2608_11858

universe u

/-! ### `k`-cover-free families and the quadratic row lower bound -/

/-- A finite family `ℱ` of finsets is `k`-cover-free if no member `C ∈ ℱ` is contained in the union
of at most `k` other members of `ℱ`. -/
def IsCoverFree {α : Type*} [DecidableEq α] (k : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ∀ C ∈ ℱ, ∀ S : Finset (Finset α), S ⊆ ℱ.erase C → S.card ≤ k → ¬ C ⊆ S.biUnion id

/-- Restricting a `k`-cover-free family to a subfamily preserves `k`-cover-freeness. -/
private theorem isCoverFree_subset {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ 𝒢 : Finset (Finset α)} (h : IsCoverFree k ℱ) (hsub : 𝒢 ⊆ ℱ) :
    IsCoverFree k 𝒢 := by
  intro C hC S hS hScard
  exact h C (hsub hC) S (hS.trans (Finset.erase_subset_erase C hsub)) hScard

/-- Iteratively removing every column containing a private element (an element appearing in no
other column) preserves `k`-cover-freeness and `U.card < ℱ.card`. -/
private theorem exists_no_private_of_coverFree {α : Type*} [DecidableEq α] {k : ℕ} :
    ∀ (m : ℕ) (U : Finset α) (ℱ : Finset (Finset α)),
      U.card ≤ m → (∀ C ∈ ℱ, C ⊆ U) → IsCoverFree k ℱ → U.card < ℱ.card →
      ∃ (U₁ : Finset α) (ℱ₁ : Finset (Finset α)),
        U₁.card ≤ U.card ∧ (∀ C ∈ ℱ₁, C ⊆ U₁) ∧ IsCoverFree k ℱ₁ ∧ U₁.card < ℱ₁.card ∧
        (∀ C ∈ ℱ₁, ∀ u ∈ C, ∃ C' ∈ ℱ₁.erase C, u ∈ C')
  | 0, U, ℱ, hm, hsub, hcf, hlt => by
    refine ⟨U, ℱ, le_rfl, hsub, hcf, hlt, ?_⟩
    intro C hC u hu
    have huU : u ∈ U := hsub C hC hu
    have hpos : 0 < U.card := Finset.card_pos.mpr ⟨u, huU⟩
    omega
  | m + 1, U, ℱ, hm, hsub, hcf, hlt => by
    classical
    by_cases hpriv : ∃ C ∈ ℱ, ∃ u ∈ C, ∀ C' ∈ ℱ.erase C, u ∉ C'
    · obtain ⟨C, hC, u, huC, hupriv⟩ := hpriv
      have huU : u ∈ U := hsub C hC huC
      let U' := U.erase u
      let ℱ' := ℱ.erase C
      have hU'card : U'.card = U.card - 1 := Finset.card_erase_of_mem huU
      have hℱ'card : ℱ'.card = ℱ.card - 1 := Finset.card_erase_of_mem hC
      have hsub' : ∀ C' ∈ ℱ', C' ⊆ U' := by
        intro C' hC' x hx
        refine Finset.mem_erase.mpr ⟨?_, hsub C' (Finset.mem_of_mem_erase hC') hx⟩
        intro hxu
        exact hupriv C' hC' (hxu ▸ hx)
      have hcf' : IsCoverFree k ℱ' := isCoverFree_subset hcf (Finset.erase_subset C ℱ)
      have hUpos : 1 ≤ U.card := Finset.one_le_card.mpr ⟨u, huU⟩
      have hlt' : U'.card < ℱ'.card := by omega
      obtain ⟨U₁, ℱ₁, hle1, hsub1, hcf1, hlt1, hnopriv1⟩ :=
        exists_no_private_of_coverFree m U' ℱ' (by omega) hsub' hcf' hlt'
      exact ⟨U₁, ℱ₁, hle1.trans (by omega), hsub1, hcf1, hlt1, hnopriv1⟩
    · push Not at hpriv
      exact ⟨U, ℱ, le_rfl, hsub, hcf, hlt, hpriv⟩

/-- If no member of a `k`-cover-free family has a private element, every member has size at least
`k + 1`. -/
private theorem succ_le_card_of_no_private {α : Type*} [DecidableEq α] {k : ℕ}
    {ℱ : Finset (Finset α)} (hcf : IsCoverFree k ℱ)
    (hnopriv : ∀ C ∈ ℱ, ∀ u ∈ C, ∃ C' ∈ ℱ.erase C, u ∈ C') :
    ∀ C ∈ ℱ, k + 1 ≤ C.card := by
  classical
  intro C hC
  by_contra hlt
  have hle : C.card ≤ k := by omega
  choose f hf_mem huf using hnopriv C hC
  let S : Finset (Finset α) := C.attach.image fun x ↦ f x.1 x.2
  have hS_sub : S ⊆ ℱ.erase C := by
    intro D hD
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD
    exact hf_mem x.1 x.2
  have hS_card : S.card ≤ k := by
    calc S.card ≤ C.attach.card := Finset.card_image_le
      _ = C.card := Finset.card_attach
      _ ≤ k := hle
  have hC_sub : C ⊆ S.biUnion id := by
    intro u hu
    rw [Finset.mem_biUnion]
    exact ⟨f u hu, Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach C _, rfl⟩, huf u hu⟩
  exact hcf C hC S hS_sub hS_card hC_sub

/-- Bassalygo / Du–Hwang induction on `k`: every `k`-cover-free family (`k ≥ 1`) inside a finite
universe `U` with `|U| < |ℱ|` satisfies `(k + 1) * (k + 2) ≤ 2 * |U|`. -/
private theorem two_mul_card_ge_of_coverFree_on :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ {α : Type*} [DecidableEq α] (U : Finset α) (ℱ : Finset (Finset α)),
        (∀ C ∈ ℱ, C ⊆ U) → IsCoverFree k ℱ → U.card < ℱ.card →
        (k + 1) * (k + 2) ≤ 2 * U.card
  | 0, hk, _, _, _, _, _, _, _ => by omega
  | 1, _, α, _, U, ℱ, hsub, hcf, hlt => by
    obtain ⟨U₁, ℱ₁, hle1, hsub1, hcf1, hlt1, hnopriv1⟩ :=
      exists_no_private_of_coverFree U.card U ℱ le_rfl hsub hcf hlt
    have hcard_ge2 : ∀ C ∈ ℱ₁, 2 ≤ C.card := succ_le_card_of_no_private hcf1 hnopriv1
    have h3le : 3 ≤ U₁.card := by
      by_contra hlt3
      have hle2 : U₁.card ≤ 2 := by omega
      have hne : ℱ₁.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨C₀, hC₀⟩ := hne
      have hC₀_ge2 : 2 ≤ C₀.card := hcard_ge2 C₀ hC₀
      have hC₀_le : C₀.card ≤ U₁.card := Finset.card_le_card (hsub1 C₀ hC₀)
      have hU₁_eq2 : U₁.card = 2 := by omega
      have hall_eq : ∀ C ∈ ℱ₁, C = U₁ := by
        intro C hC
        exact Finset.eq_of_subset_of_card_le (hsub1 C hC)
          (by have := hcard_ge2 C hC; omega)
      have hsub_sing : ℱ₁ ⊆ {U₁} := fun C hC ↦ Finset.mem_singleton.mpr (hall_eq C hC)
      have hcard_le1 : ℱ₁.card ≤ 1 := (Finset.card_le_card hsub_sing).trans (by simp)
      omega
    omega
  | k + 2, _, α, _, U, ℱ, hsub, hcf, hlt => by
    classical
    obtain ⟨U₁, ℱ₁, hle1, hsub1, hcf1, hlt1, hnopriv1⟩ :=
      exists_no_private_of_coverFree U.card U ℱ le_rfl hsub hcf hlt
    have hcard_ge : ∀ C ∈ ℱ₁, k + 3 ≤ C.card := succ_le_card_of_no_private hcf1 hnopriv1
    have hne : ℱ₁.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨C₀, hC₀⟩ := hne
    have hC₀_sub : C₀ ⊆ U₁ := hsub1 C₀ hC₀
    have hC₀_card : k + 3 ≤ C₀.card := hcard_ge C₀ hC₀
    let U₂ : Finset α := U₁ \ C₀
    let ℱ₂ : Finset (Finset α) := (ℱ₁.erase C₀).image (· \ C₀)
    have hinj : Set.InjOn (· \ C₀) (ℱ₁.erase C₀ : Set (Finset α)) := by
      intro C₁ hC₁ C₂ hC₂ heq
      by_contra hne12
      have hC₁_mem : C₁ ∈ ℱ₁ := Finset.mem_of_mem_erase hC₁
      have hC₂_mem : C₂ ∈ ℱ₁ := Finset.mem_of_mem_erase hC₂
      have hC₀_ne : C₀ ≠ C₁ := (Finset.ne_of_mem_erase hC₁).symm
      have hsub_union : C₁ ⊆ ({C₀, C₂} : Finset (Finset α)).biUnion id := by
        intro x hx
        by_cases hx0 : x ∈ C₀
        · rw [Finset.mem_biUnion]
          exact ⟨C₀, by simp, hx0⟩
        · have hx1 : x ∈ C₁ \ C₀ := Finset.mem_sdiff.mpr ⟨hx, hx0⟩
          dsimp only at heq
          rw [heq] at hx1
          rw [Finset.mem_biUnion]
          exact ⟨C₂, by simp, (Finset.mem_sdiff.mp hx1).1⟩
      have hpair_sub : ({C₀, C₂} : Finset (Finset α)) ⊆ ℱ₁.erase C₁ := by
        intro D hD
        simp only [Finset.mem_insert, Finset.mem_singleton] at hD
        rcases hD with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨hC₀_ne, hC₀⟩
        · exact Finset.mem_erase.mpr ⟨Ne.symm hne12, hC₂_mem⟩
      have hpair_card : ({C₀, C₂} : Finset (Finset α)).card ≤ k + 2 :=
        (Finset.card_le_card (Finset.Subset.refl _)).trans
          (by have := Finset.card_insert_le C₀ {C₂}; simp at this; omega)
      exact hcf1 C₁ hC₁_mem {C₀, C₂} hpair_sub hpair_card hsub_union
    have hℱ₂_card : ℱ₂.card = ℱ₁.card - 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hC₀]
    have hU₂_card : U₂.card = U₁.card - C₀.card := Finset.card_sdiff_of_subset hC₀_sub
    have hsub₂ : ∀ D ∈ ℱ₂, D ⊆ U₂ := by
      intro D hD
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hD
      exact Finset.sdiff_subset_sdiff (hsub1 C (Finset.mem_of_mem_erase hC)) (Finset.Subset.refl C₀)
    have hcf₂ : IsCoverFree (k + 1) ℱ₂ := by
      intro D hD S₂ hS₂ hS₂_card hD_sub
      obtain ⟨C, hC_er, rfl⟩ := Finset.mem_image.mp hD
      have hC_mem : C ∈ ℱ₁ := Finset.mem_of_mem_erase hC_er
      have hC_ne : C ≠ C₀ := Finset.ne_of_mem_erase hC_er
      -- Lift each D' ∈ S₂ to its unique preimage in ℱ₁.erase C₀.
      have hlift : ∀ D' ∈ S₂, ∃ C' ∈ ℱ₁.erase C₀, C' ≠ C ∧ C' \ C₀ = D' := by
        intro D' hD'
        have hD'_er : D' ∈ ℱ₂.erase (C \ C₀) := hS₂ hD'
        obtain ⟨C', hC'_er, hC'_eq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hD'_er)
        have hne' : C' ≠ C := fun h ↦ (Finset.ne_of_mem_erase hD'_er) (by rw [← hC'_eq, h])
        exact ⟨C', hC'_er, hne', hC'_eq⟩
      choose g hg_er hg_ne hg_eq using hlift
      let S₁ : Finset (Finset α) := insert C₀ (S₂.attach.image fun x ↦ g x.1 x.2)
      have hS₁_sub : S₁ ⊆ ℱ₁.erase C := by
        intro E hE
        simp only [S₁, Finset.mem_insert, Finset.mem_image] at hE
        rcases hE with rfl | ⟨x, _, rfl⟩
        · exact Finset.mem_erase.mpr ⟨hC_ne.symm, hC₀⟩
        · exact Finset.mem_erase.mpr ⟨hg_ne x.1 x.2, Finset.mem_of_mem_erase (hg_er x.1 x.2)⟩
      have hS₁_card : S₁.card ≤ k + 2 := by
        calc S₁.card ≤ (S₂.attach.image fun x ↦ g x.1 x.2).card + 1 := Finset.card_insert_le _ _
          _ ≤ S₂.attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = S₂.card + 1 := by rw [Finset.card_attach]
          _ ≤ k + 2 := by omega
      have hC_cov : C ⊆ S₁.biUnion id := by
        intro u hu
        by_cases hu0 : u ∈ C₀
        · rw [Finset.mem_biUnion]
          exact ⟨C₀, Finset.mem_insert_self _ _, hu0⟩
        · have hu_sdiff : u ∈ C \ C₀ := Finset.mem_sdiff.mpr ⟨hu, hu0⟩
          have hu_uni := hD_sub hu_sdiff
          rw [Finset.mem_biUnion] at hu_uni ⊢
          obtain ⟨D', hD'S, huD'⟩ := hu_uni
          refine ⟨g D' hD'S, Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨⟨D', hD'S⟩, Finset.mem_attach S₂ _, rfl⟩), ?_⟩
          have hu' : u ∈ g D' hD'S \ C₀ := by rwa [hg_eq D' hD'S]
          exact (Finset.mem_sdiff.mp hu').1
      exact hcf1 C hC_mem S₁ hS₁_sub hS₁_card hC_cov
    have hC₀_le_U₁ : C₀.card ≤ U₁.card := Finset.card_le_card hC₀_sub
    have hlt₂ : U₂.card < ℱ₂.card := by omega
    have ih := two_mul_card_ge_of_coverFree_on (k + 1) (by omega) U₂ ℱ₂ hsub₂ hcf₂ hlt₂
    have hstep : (k + 2 + 1) * (k + 2 + 2) ≤ 2 * U₁.card := by
      have : 2 * U₁.card = 2 * U₂.card + 2 * C₀.card := by omega
      nlinarith
    omega

/-- Bassalygo / Du–Hwang quadratic row lower bound on `Fin q`: every `k`-cover-free family
(`k ≥ 1`) of subsets of `Fin q` with `q < |ℱ|` satisfies `(k + 1) * (k + 2) ≤ 2 * q`. -/
theorem two_mul_card_ge_of_coverFree {k q : ℕ} (hk : 1 ≤ k)
    (ℱ : Finset (Finset (Fin q))) (hcf : IsCoverFree k ℱ) (hlt : q < ℱ.card) :
    (k + 1) * (k + 2) ≤ 2 * q := by
  have h := two_mul_card_ge_of_coverFree_on k hk (Finset.univ : Finset (Fin q)) ℱ
    (fun _ _ ↦ Finset.subset_univ _) hcf (by simpa using hlt)
  simpa using h

/-! ### From `ℓ`-separable deterministic tests to a `k`-cover-free family -/

/-- If a deterministic test family `Q : Fin q → Finset (Fin n)` separates all `ℓ`-subsets of
`Fin n`, where `ℓ = 2 * k + 1` (`k ≥ 1`) and `ℓ + 1 ≤ n`, then deleting at most `k + 1` columns
yields a `k`-cover-free family of at least `n - (k + 1)` subsets of `Fin q`. -/
private theorem exists_coverFree_of_separable {n q k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ n) (Q : Fin q → Finset (Fin n))
    (hsep : ∀ I₁ I₂ : Finset (Fin n), I₁.card = 2 * k + 1 → I₂.card = 2 * k + 1 →
      (fun t ↦ testResult I₁ (Q t)) = (fun t ↦ testResult I₂ (Q t)) → I₁ = I₂) :
    ∃ ℱ : Finset (Finset (Fin q)), IsCoverFree k ℱ ∧ n - (k + 1) ≤ ℱ.card := by
  classical
  let col : Fin n → Finset (Fin q) := fun x ↦ Finset.univ.filter fun t ↦ x ∈ Q t
  have hmem_col : ∀ x t, t ∈ col x ↔ x ∈ Q t := by
    intro x t; simp [col]
  -- Answer vector equals indicator of membership in the union of columns of I.
  have htest_iff : ∀ (I : Finset (Fin n)) (t : Fin q),
      testResult I (Q t) = true ↔ t ∈ I.biUnion col := by
    intro I t
    rw [testResult_eq_true_iff_exists, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hxQ, hxI⟩; exact ⟨x, hxI, (hmem_col x t).mpr hxQ⟩
    · rintro ⟨x, hxI, htx⟩; exact ⟨x, (hmem_col x t).mp htx, hxI⟩
  have hsame_vec : ∀ I₁ I₂ : Finset (Fin n),
      I₁.biUnion col = I₂.biUnion col →
      (fun t ↦ testResult I₁ (Q t)) = (fun t ↦ testResult I₂ (Q t)) := by
    intro I₁ I₂ hbi
    funext t
    apply Bool.eq_iff_iff.mpr
    rw [htest_iff I₁ t, htest_iff I₂ t, hbi]
  -- First, `col` is injective on `Fin n`.
  have hcol_inj : Function.Injective col := by
    intro x y hxy
    by_contra hne
    let rem : Finset (Fin n) := Finset.univ \ {x, y}
    have hrem_card : 2 * k ≤ rem.card := by
      have hpair : ({x, y} : Finset (Fin n)).card ≤ 2 := by
        simpa using Finset.card_insert_le x {y}
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq hrem_card
    have hxZ : x ∉ Z := fun hx ↦ (Finset.mem_sdiff.mp (hZsub hx)).2 (by simp)
    have hyZ : y ∉ Z := fun hy ↦ (Finset.mem_sdiff.mp (hZsub hy)).2 (by simp)
    have hcard1 : (insert x Z).card = 2 * k + 1 := by
      rw [Finset.card_insert_of_notMem hxZ, hZcard]
    have hcard2 : (insert y Z).card = 2 * k + 1 := by
      rw [Finset.card_insert_of_notMem hyZ, hZcard]
    have hbi : (insert x Z).biUnion col = (insert y Z).biUnion col := by
      rw [Finset.biUnion_insert, Finset.biUnion_insert, hxy]
    have heq := hsep (insert x Z) (insert y Z) hcard1 hcard2 (hsame_vec _ _ hbi)
    have hx_in : x ∈ insert y Z := heq ▸ Finset.mem_insert_self x Z
    simp only [Finset.mem_insert] at hx_in
    rcases hx_in with h | h
    · exact hne h
    · exact hxZ h
  -- Either all n columns are k-cover-free, or there is a covered pair (x₁, S₁).
  by_cases hall : IsCoverFree k (Finset.univ.image col)
  · refine ⟨Finset.univ.image col, hall, ?_⟩
    rw [Finset.card_image_of_injective _ hcol_inj, Finset.card_univ, Fintype.card_fin]
    omega
  · unfold IsCoverFree at hall
    push Not at hall
    obtain ⟨C₁, hC₁, T₁, hT₁_sub, hT₁_card, hC₁_cov⟩ := hall
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hC₁
    let S₁ : Finset (Fin n) := Finset.univ.filter fun x ↦ col x ∈ T₁
    have hS₁_image : S₁.image col = T₁ := by
      ext D
      simp only [Finset.mem_image, S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hD
        have hD_im := Finset.mem_of_mem_erase (hT₁_sub hD)
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hD_im
        exact ⟨x, hD, rfl⟩
    have hS₁_card : S₁.card ≤ k := by
      rwa [← Finset.card_image_of_injective S₁ hcol_inj, hS₁_image]
    have hx₁_not_S₁ : x₁ ∉ S₁ := by
      intro hx₁
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁
      exact (Finset.ne_of_mem_erase (hT₁_sub hx₁)) rfl
    have hx₁_cov : col x₁ ⊆ S₁.biUnion col := by
      have : S₁.biUnion col = T₁.biUnion id := by
        ext t; simp [← hS₁_image]
      rwa [this]
    -- Delete insert x₁ S₁ and show the remaining columns are k-cover-free.
    let R : Finset (Fin n) := Finset.univ \ insert x₁ S₁
    have hR_card : n - (k + 1) ≤ R.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hx₁_not_S₁]
      omega
    refine ⟨R.image col, ?_, ?_⟩
    · intro C₂ hC₂ T₂ hT₂_sub hT₂_card hC₂_cov
      obtain ⟨x₂, hx₂R, rfl⟩ := Finset.mem_image.mp hC₂
      let S₂ : Finset (Fin n) := R.filter fun x ↦ col x ∈ T₂
      have hS₂_image : S₂.image col = T₂ := by
        ext D
        simp only [Finset.mem_image, S₂, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
        · intro hD
          obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (hT₂_sub hD))
          exact ⟨x, ⟨hxR, hD⟩, rfl⟩
      have hS₂_card : S₂.card ≤ k := by
        rwa [← Finset.card_image_of_injective S₂ hcol_inj, hS₂_image]
      have hx₂_not_S₂ : x₂ ∉ S₂ := by
        intro hx₂
        simp only [S₂, Finset.mem_filter] at hx₂
        exact (Finset.ne_of_mem_erase (hT₂_sub hx₂.2)) rfl
      have hx₂_cov : col x₂ ⊆ S₂.biUnion col := by
        have : S₂.biUnion col = T₂.biUnion id := by
          ext t; simp [← hS₂_image]
        rwa [this]
      -- Disjointness between {x₁} ∪ S₁ and {x₂} ∪ S₂.
      have hne12 : x₁ ≠ x₂ := by
        intro h
        exact (Finset.mem_sdiff.mp hx₂R).2 (h ▸ Finset.mem_insert_self x₁ S₁)
      have hx₂_not_S₁ : x₂ ∉ S₁ := fun h ↦
        (Finset.mem_sdiff.mp hx₂R).2 (Finset.mem_insert_of_mem h)
      have hx₁_not_S₂ : x₁ ∉ S₂ := fun h ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 (Finset.mem_insert_self x₁ S₁)
      let U : Finset (Fin n) := S₁ ∪ S₂
      have hU_card : U.card ≤ 2 * k := by
        calc U.card ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
          _ ≤ 2 * k := by omega
      have hx₁_not_U : x₁ ∉ U := by simp [U, hx₁_not_S₁, hx₁_not_S₂]
      have hx₂_not_U : x₂ ∉ U := by simp [U, hx₂_not_S₁, hx₂_not_S₂]
      let padPool : Finset (Fin n) := Finset.univ \ (U ∪ {x₁, x₂})
      have hpool_card : 2 * k - U.card ≤ padPool.card := by
        have hbad : (U ∪ {x₁, x₂}).card ≤ U.card + 2 := by
          calc (U ∪ {x₁, x₂}).card ≤ U.card + ({x₁, x₂} : Finset (Fin n)).card :=
                Finset.card_union_le _ _
            _ ≤ U.card + 2 := Nat.add_le_add_left
                (by simpa using Finset.card_insert_le x₁ {x₂}) _
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨Z, hZ_sub, hZ_card⟩ := Finset.exists_subset_card_eq hpool_card
      have hdisj_UZ : Disjoint U Z := Finset.disjoint_left.mpr fun a haU haZ ↦
        (Finset.mem_sdiff.mp (hZ_sub haZ)).2 (Finset.mem_union_left _ haU)
      have hx₁_not_Z : x₁ ∉ Z := fun h ↦
        (Finset.mem_sdiff.mp (hZ_sub h)).2 (Finset.mem_union_right _ (by simp))
      have hx₂_not_Z : x₂ ∉ Z := fun h ↦
        (Finset.mem_sdiff.mp (hZ_sub h)).2 (Finset.mem_union_right _ (by simp))
      let I₁ : Finset (Fin n) := insert x₁ (U ∪ Z)
      let I₂ : Finset (Fin n) := insert x₂ (U ∪ Z)
      have hI₁_card : I₁.card = 2 * k + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hx₁_not_U, hx₁_not_Z]),
          Finset.card_union_of_disjoint hdisj_UZ, hZ_card]
        omega
      have hI₂_card : I₂.card = 2 * k + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hx₂_not_U, hx₂_not_Z]),
          Finset.card_union_of_disjoint hdisj_UZ, hZ_card]
        omega
      have hcov1 : col x₁ ⊆ (U ∪ Z).biUnion col :=
        hx₁_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left col
          (Finset.subset_union_left.trans Finset.subset_union_left))
      have hcov2 : col x₂ ⊆ (U ∪ Z).biUnion col :=
        hx₂_cov.trans (Finset.biUnion_subset_biUnion_of_subset_left col
          (Finset.subset_union_right.trans Finset.subset_union_left))
      have hbi : I₁.biUnion col = I₂.biUnion col := by
        rw [Finset.biUnion_insert, Finset.biUnion_insert,
          Finset.union_eq_right.mpr hcov1, Finset.union_eq_right.mpr hcov2]
      have heq := hsep I₁ I₂ hI₁_card hI₂_card (hsame_vec I₁ I₂ hbi)
      have hx₁_in : x₁ ∈ I₂ := heq ▸ Finset.mem_insert_self x₁ (U ∪ Z)
      simp only [I₂, Finset.mem_insert, Finset.mem_union] at hx₁_in
      rcases hx₁_in with h | h | h
      · exact hne12 h
      · exact hx₁_not_U h
      · exact hx₁_not_Z h
    · rw [Finset.card_image_of_injective _ hcol_inj]
      exact hR_card

/-! ### Exponential growth helper -/

/-- `2 ^ r` eventually dominates `M * (r + 1) ^ 3`. -/
private theorem exists_pow_two_gt_mul_cube (M : ℕ) :
    ∃ r : ℕ, 4 ≤ r ∧ M * (r + 1) ^ 3 < 2 ^ r := by
  have hpow4 : ∀ k : ℕ, 20 ≤ k → (k + 1) ^ 4 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hmul : (m + 2) ^ 4 ≤ 2 * (m + 1) ^ 4 := by
        have h2 : (m + 2) ^ 4 = (m + 1) ^ 4 + 4 * (m + 1) ^ 3 + 6 * (m + 1) ^ 2 +
            4 * (m + 1) + 1 := by ring
        have h3 : 4 * (m + 1) ^ 3 + 6 * (m + 1) ^ 2 + 4 * (m + 1) + 1 ≤ (m + 1) ^ 4 := by
          have hu : 21 ≤ m + 1 := by omega
          have hsq : 21 * (m + 1) ≤ (m + 1) ^ 2 := by nlinarith
          have hcu : 21 * (m + 1) ^ 2 ≤ (m + 1) ^ 3 := by nlinarith
          have hqu : 21 * (m + 1) ^ 3 ≤ (m + 1) ^ 4 := by nlinarith
          nlinarith
        omega
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have heq : (m + 1 + 1) ^ 4 = (m + 2) ^ 4 := rfl
      rw [heq, hpow]
      omega
  refine ⟨max 20 M, by omega, ?_⟩
  set r := max 20 M
  have h20 : 20 ≤ r := le_max_left _ _
  have hMr : M < r + 1 := by omega
  calc M * (r + 1) ^ 3 < (r + 1) * (r + 1) ^ 3 :=
        Nat.mul_lt_mul_of_pos_right hMr (by positivity)
    _ = (r + 1) ^ 4 := by ring
    _ < 2 ^ r := hpow4 r h20

/-! ### Main refutation of literal Theorem 6 (`thm:upper2`) -/

/-- **Refutation of literal Theorem 6 (`thm:upper2`, lines 566–579 of `main.tex`)**:
there is NO absolute constant `C > 0` such that for all `1 ≤ ℓ ≤ n / 16` and all `0 < δ < 1`,
there exists a randomized non-adaptive group testing algorithm succeeding with probability
`≥ 1 - δ` on every defective set `I ⊆ Fin n` with `|I| ≥ ℓ` using at most
`C * ((ℓ + log₂(1/δ)) * (log₂(n/ℓ))^2 + log₂(1/δ) * log₂ n)` tests. -/
theorem not_theorem_upper2_literal :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (n ℓ : ℕ) (δ : ℝ), 1 ≤ ℓ → 16 * ℓ ≤ n → 0 < δ → δ < 1 →
        ∃ (q : ℕ) (Seed : Type u) (alg : RandomizedNonAdaptiveAlgorithm n q Seed),
          (q : ℝ) ≤ C * (((ℓ : ℝ) + Real.logb 2 (1 / δ)) *
              (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 +
            Real.logb 2 (1 / δ) * Real.logb 2 (n : ℝ)) ∧
          alg.SucceedsWithProb ℓ (1 - δ) := by
  classical
  rintro ⟨C, hCpos, hclaim⟩
  let M : ℕ := 600 * (Nat.ceil C + 1)
  obtain ⟨r, hr4, hr_big⟩ := exists_pow_two_gt_mul_cube M
  obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, k = 2 ^ (r - 1) := ⟨2 ^ (r - 1), rfl⟩
  obtain ⟨ℓ, hℓ_def⟩ : ∃ ℓ : ℕ, ℓ = 2 * k + 1 := ⟨2 * k + 1, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = ℓ ^ 4 := ⟨ℓ ^ 4, rfl⟩
  have hk_pos : 1 ≤ k := hk_eq ▸ Nat.one_le_two_pow
  have h2k : 2 * k = 2 ^ r := by
    have hr1 : r = (r - 1) + 1 := by omega
    rw [hk_eq]
    conv_rhs => rw [hr1, pow_succ]
    ring
  have hℓ_eq : ℓ = 2 ^ r + 1 := by omega
  have hℓ_ge17 : 17 ≤ ℓ := by
    have : 16 ≤ 2 ^ r := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr4
    omega
  have h16ℓ : 16 * ℓ ≤ n := by
    have hℓ2 : 16 ≤ ℓ ^ 2 := by nlinarith
    have hℓ3 : 16 ≤ ℓ ^ 3 := by nlinarith
    have : n = ℓ ^ 3 * ℓ := by rw [hn_def]; ring
    nlinarith
  have hchoose_pos : 1 ≤ n.choose ℓ := Nat.choose_pos (by omega)
  let δ : ℝ := 1 / (2 * (n.choose ℓ : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (n.choose ℓ : ℝ) := Nat.one_le_cast.mpr hchoose_pos
    linarith
  obtain ⟨q, Seed, alg, hq_bound, hsucc⟩ := hclaim n ℓ δ (by omega) h16ℓ hδ_pos hδ_lt1
  -- Step 1: Upper bound on q in terms of C, ℓ, and r.
  have hℓ_le_pow : (ℓ : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
    have hnat : ℓ ≤ 2 ^ (r + 1) := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    exact_mod_cast hnat
  have hlogℓ : Real.logb 2 (ℓ : ℝ) ≤ (r + 1 : ℝ) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hℓ_le_pow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    exact_mod_cast h
  have hlogℓ_ge1 : (1 : ℝ) ≤ Real.logb 2 (ℓ : ℝ) := by
    have h2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ ℓ)
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hlog_n : Real.logb 2 (n : ℝ) = 4 * Real.logb 2 (ℓ : ℝ) := by
    rw [hn_def]
    simp only [Nat.cast_pow, Real.logb_pow]
    ring
  have hlog_n_div : Real.logb 2 ((n : ℝ) / (ℓ : ℝ)) = 3 * Real.logb 2 (ℓ : ℝ) := by
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
    have hrew : (n : ℝ) / (ℓ : ℝ) = (ℓ : ℝ) ^ (3 : ℕ) := by
      rw [hn_def]
      simp only [Nat.cast_pow]
      field_simp [hℓ_ne]
    rw [hrew, Real.logb_pow]
    ring
  have hchoose_le : (n.choose ℓ : ℝ) ≤ (n : ℝ) ^ ℓ := by
    have hnat : n.choose ℓ ≤ n ^ ℓ := by
      rw [Nat.choose_eq_descFactorial_div_factorial]
      exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n ℓ)
    exact_mod_cast hnat
  have hinv_δ : 1 / δ = 2 * (n.choose ℓ : ℝ) := by
    simp only [δ, one_div_one_div]
  have hlog_δ : Real.logb 2 (1 / δ) ≤ 5 * (ℓ : ℝ) * Real.logb 2 (ℓ : ℝ) := by
    rw [hinv_δ, Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num)]
    have h1 : Real.logb 2 (n.choose ℓ : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ ℓ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hchoose_le
    rw [Real.logb_pow, hlog_n] at h1
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    nlinarith
  have hq_upper : (q : ℝ) ≤ 74 * C * (ℓ : ℝ) * (r + 1 : ℝ) ^ 3 := by
    have hlogℓ_nn : 0 ≤ Real.logb 2 (ℓ : ℝ) := by linarith
    have hcube : (Real.logb 2 (ℓ : ℝ)) ^ 3 ≤ (r + 1 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hlogℓ_nn hlogℓ 3
    have hrhs :
        ((ℓ : ℝ) + Real.logb 2 (1 / δ)) * (Real.logb 2 ((n : ℝ) / (ℓ : ℝ))) ^ 2 +
            Real.logb 2 (1 / δ) * Real.logb 2 (n : ℝ) ≤
          74 * (ℓ : ℝ) * (Real.logb 2 (ℓ : ℝ)) ^ 3 := by
      rw [hlog_n_div, hlog_n]
      have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
      have hsq : (0 : ℝ) ≤ (Real.logb 2 (ℓ : ℝ)) ^ 2 := sq_nonneg _
      have h1 : (ℓ : ℝ) + Real.logb 2 (1 / δ) ≤ 6 * (ℓ : ℝ) * Real.logb 2 (ℓ : ℝ) := by
        nlinarith
      have h2 : ((ℓ : ℝ) + Real.logb 2 (1 / δ)) * (3 * Real.logb 2 (ℓ : ℝ)) ^ 2 ≤
          (6 * (ℓ : ℝ) * Real.logb 2 (ℓ : ℝ)) * (3 * Real.logb 2 (ℓ : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : Real.logb 2 (1 / δ) * (4 * Real.logb 2 (ℓ : ℝ)) ≤
          (5 * (ℓ : ℝ) * Real.logb 2 (ℓ : ℝ)) * (4 * Real.logb 2 (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog_δ (by positivity)
      have h4 : (Real.logb 2 (ℓ : ℝ)) ^ 2 ≤ (Real.logb 2 (ℓ : ℝ)) ^ 3 := by
        nlinarith
      nlinarith
    have hstep1 : (q : ℝ) ≤ C * (74 * (ℓ : ℝ) * (Real.logb 2 (ℓ : ℝ)) ^ 3) :=
      hq_bound.trans (mul_le_mul_of_nonneg_left hrhs hCpos.le)
    have hstep2 : 74 * C * (ℓ : ℝ) * (Real.logb 2 (ℓ : ℝ)) ^ 3 ≤
        74 * C * (ℓ : ℝ) * (r + 1 : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hcube (by positivity)
    linarith
  -- Step 2: Union bound over all ℓ-subsets yields a deterministic ℓ-separable test matrix.
  let algF := alg.toDetAlg
  have hsuccF : algF.SucceedsWithProb ℓ (1 - δ) := hsucc.toDetAlg
  let fam : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard ℓ
  have hfail_each : ∀ I ∈ fam,
      (algF.seedDist.toOuterMeasure {s | ¬ algF.succeeds ℓ I s}).toReal ≤ δ := by
    intro I hI
    have hcard : I.card = ℓ := (Finset.mem_powersetCard.mp hI).2
    have hgood : 1 - δ ≤ algF.successProb ℓ I :=
      (algF.succeedsWithProb_iff ℓ (1 - δ)).mp hsuccF I (by omega)
    rw [algF.successProb_eq_toOuterMeasure] at hgood
    have hcompl := toOuterMeasure_toReal_add_compl algF.seedDist {s | algF.succeeds ℓ I s}
    have hset : ({s | algF.succeeds ℓ I s} : Set (DetAlg n q))ᶜ =
        {s | ¬ algF.succeeds ℓ I s} := rfl
    rw [hset] at hcompl
    linarith
  have hexists_det : ∃ s : DetAlg n q, ∀ I ∈ fam, algF.succeeds ℓ I s := by
    by_contra hnone
    push Not at hnone
    have hsum1 : (1 : ℝ) ≤
        ∑ I ∈ fam, (algF.seedDist.toOuterMeasure {s | ¬ algF.succeeds ℓ I s}).toReal := by
      have htot : (1 : ℝ) = ∑ s : DetAlg n q, (algF.seedDist s).toReal :=
        (sum_toReal algF.seedDist).symm
      rw [htot]
      have hpoint : ∀ s : DetAlg n q,
          (algF.seedDist s).toReal ≤
            ∑ I ∈ fam, (algF.seedDist s).toReal *
              if ¬ algF.succeeds ℓ I s then (1 : ℝ) else 0 := by
        intro s
        obtain ⟨I₀, hI₀, hfail₀⟩ := hnone s
        have hle_single :
            (algF.seedDist s).toReal * (if ¬ algF.succeeds ℓ I₀ s then (1 : ℝ) else 0) ≤
              ∑ I ∈ fam, (algF.seedDist s).toReal *
                if ¬ algF.succeeds ℓ I s then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun I ↦ (algF.seedDist s).toReal *
            if ¬ algF.succeeds ℓ I s then (1 : ℝ) else 0)
            (fun I _ ↦ by split_ifs <;> positivity) hI₀
        simpa [hfail₀] using hle_single
      calc ∑ s : DetAlg n q, (algF.seedDist s).toReal
          ≤ ∑ s : DetAlg n q, ∑ I ∈ fam,
              (algF.seedDist s).toReal * if ¬ algF.succeeds ℓ I s then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun s _ ↦ hpoint s
        _ = ∑ I ∈ fam, ∑ s : DetAlg n q,
              (algF.seedDist s).toReal * if ¬ algF.succeeds ℓ I s then (1 : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ I ∈ fam, (algF.seedDist.toOuterMeasure {s | ¬ algF.succeeds ℓ I s}).toReal := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            rw [toOuterMeasure_toReal_eq_sum_ite]
            rfl
    have hsum_le :
        (∑ I ∈ fam, (algF.seedDist.toOuterMeasure {s | ¬ algF.succeeds ℓ I s}).toReal) ≤ 1 / 2 := by
      calc ∑ I ∈ fam, (algF.seedDist.toOuterMeasure {s | ¬ algF.succeeds ℓ I s}).toReal
          ≤ ∑ _I ∈ fam, δ := Finset.sum_le_sum hfail_each
        _ = (fam.card : ℝ) * δ := by simp
        _ = (n.choose ℓ : ℝ) * (1 / (2 * (n.choose ℓ : ℝ))) := by
            simp [fam, Finset.card_powersetCard, δ]
        _ = 1 / 2 := by field_simp [show (n.choose ℓ : ℝ) ≠ 0 by positivity]
    linarith
  obtain ⟨s₀, hs₀⟩ := hexists_det
  have hsep : ∀ I₁ I₂ : Finset (Fin n), I₁.card = 2 * k + 1 → I₂.card = 2 * k + 1 →
      (fun t ↦ testResult I₁ (algF.tests s₀ t)) = (fun t ↦ testResult I₂ (algF.tests s₀ t)) →
      I₁ = I₂ := by
    intro I₁ I₂ h1 h2 hvec
    have hs1 := (algF.succeeds_iff ℓ I₁ s₀).mp
      (hs₀ I₁ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩))
    have hs2 := (algF.succeeds_iff ℓ I₂ s₀).mp
      (hs₀ I₂ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩))
    have heq1 : algF.output s₀ (algF.answerVector I₁ s₀) = I₁ :=
      Finset.eq_of_subset_of_card_le hs1.2 (by omega)
    have heq2 : algF.output s₀ (algF.answerVector I₂ s₀) = I₂ :=
      Finset.eq_of_subset_of_card_le hs2.2 (by omega)
    have hans : algF.answerVector I₁ s₀ = algF.answerVector I₂ s₀ := by
      funext t
      rw [RandomizedNonAdaptiveAlgorithm.answerVector_apply,
        RandomizedNonAdaptiveAlgorithm.answerVector_apply]
      exact congrFun hvec t
    rw [← heq1, ← heq2, hans]
  -- Step 3: Extract k-cover-free subfamily and apply Bassalygo / Du–Hwang lower bound.
  obtain ⟨ℱ, hcf, hℱ_card⟩ :=
    exists_coverFree_of_separable hk_pos (by nlinarith) (algF.tests s₀) hsep
  have hC_lt : C < (Nat.ceil C + 1 : ℕ) := by
    have := Nat.le_ceil C
    push_cast
    linarith
  have hq_nat_bound : q < n - (k + 1) := by
    have hq_lt1 : (q : ℝ) < 74 * ((Nat.ceil C + 1 : ℕ) : ℝ) * (ℓ : ℝ) * (r + 1 : ℝ) ^ 3 := by
      have : 74 * C * (ℓ : ℝ) * (r + 1 : ℝ) ^ 3 <
          74 * ((Nat.ceil C + 1 : ℕ) : ℝ) * (ℓ : ℝ) * (r + 1 : ℝ) ^ 3 := by
        have hpos : (0 : ℝ) < 74 * (ℓ : ℝ) * (r + 1 : ℝ) ^ 3 := by positivity
        nlinarith
      linarith
    have hq_lt2 : q < 74 * (Nat.ceil C + 1) * ℓ * (r + 1) ^ 3 := by
      exact_mod_cast hq_lt1
    have hprod_lt : 74 * (Nat.ceil C + 1) * (r + 1) ^ 3 < ℓ := by
      have h1 : 74 * (Nat.ceil C + 1) * (r + 1) ^ 3 ≤ M * (r + 1) ^ 3 := by
        dsimp only [M]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
      omega
    have h1 : 74 * (Nat.ceil C + 1) * ℓ * (r + 1) ^ 3 < ℓ ^ 2 := by
      have : 74 * (Nat.ceil C + 1) * ℓ * (r + 1) ^ 3 =
          (74 * (Nat.ceil C + 1) * (r + 1) ^ 3) * ℓ := by ring
      rw [this, sq]
      exact Nat.mul_lt_mul_of_pos_right hprod_lt (by omega)
    have h2 : ℓ ^ 2 + (k + 1) ≤ n := by
      have hn2 : n = ℓ ^ 2 * ℓ ^ 2 := by rw [hn_def]; ring
      have hℓ2 : 16 ≤ ℓ ^ 2 := by nlinarith only [hℓ_ge17]
      nlinarith only [hn2, hℓ2, hℓ_def]
    exact lt_of_lt_of_le (hq_lt2.trans h1) (Nat.le_sub_of_add_le h2)
  have hq_lt_ℱ : q < ℱ.card := lt_of_lt_of_le hq_nat_bound hℱ_card
  have hq_lower := two_mul_card_ge_of_coverFree hk_pos ℱ hcf hq_lt_ℱ
  -- Step 4: Contradict hq_upper against (k + 1) * (k + 2) ≤ 2 * q.
  have hq_ge_sq : (ℓ : ℝ) * (2 ^ r : ℝ) ≤ 8 * (q : ℝ) := by
    have hnat : ℓ * 2 ^ r ≤ 8 * q := by
      have h1 : 2 ^ r = 2 * k := h2k.symm
      rw [h1, hℓ_def]
      nlinarith only [hq_lower]
    exact_mod_cast hnat
  have hcontra1 : (ℓ : ℝ) * (2 ^ r : ℝ) ≤ 592 * C * (ℓ : ℝ) * (r + 1 : ℝ) ^ 3 := by
    linarith only [hq_ge_sq, hq_upper]
  have hcontra2 : (2 ^ r : ℝ) ≤ 592 * C * (r + 1 : ℝ) ^ 3 := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    nlinarith only [hcontra1, hℓ_pos]
  have hcontra3 : (2 ^ r : ℝ) < (M : ℝ) * (r + 1 : ℝ) ^ 3 := by
    have hpos : (0 : ℝ) < (r + 1 : ℝ) ^ 3 := by positivity
    have h592 : 592 * C < (M : ℝ) := by
      dsimp only [M]
      push_cast at hC_lt ⊢
      linarith only [hC_lt, hCpos]
    nlinarith only [hcontra2, h592, hpos]
  have hrbigR : (M : ℝ) * (r + 1 : ℝ) ^ 3 < (2 ^ r : ℝ) := by exact_mod_cast hr_big
  linarith only [hcontra3, hrbigR]

end Papers.arxiv_2608_11858
