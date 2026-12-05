module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuan Tran, Zixiang Xu,
   "Beating the Ahlswede--Khachatrian bound for the Erdős--Frankl--Pach problem",
   arXiv:2606.23469, https://arxiv.org/abs/2606.23469. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2606_23469.CoreGadget

/-!
# General 6-Point Recursive Construction and VC-Dimension Bound (`arXiv:2606.23469`)

This module formalizes Section 2 of Tran and Xu (`arXiv:2606.23469`), constructing the
`(d + 1)`-uniform family `ℱ₆` built from the 6-point core `ℬ` and two recursive `(d - 3)`-uniform
families `ℋ₁, ℋ₂` on `Fin (n - 6)`, computing its exact cardinality, and proving Proposition
2.2: `VC(ℱ₆) ≤ d`.

## Main declarations

* `Papers.arxiv_2606_23469.missing_trace_vcDim_le`: missing-trace criterion (`Fact 2.1`,
  ).
* `Papers.arxiv_2606_23469.corePartFamily`,
  `Papers.arxiv_2606_23469.recursivePartFamily`, `Papers.arxiv_2606_23469.generalFamily`:
  the `ℬ`-part, the `R₁`- and `R₂`-recursive parts, and the combined family `ℱ₆`.
* `Papers.arxiv_2606_23469.sized_corePartFamily`,
  `Papers.arxiv_2606_23469.sized_generalFamily`: `(d + 1)`-uniformity of the `ℬ`-part (for
  all `d`) and of `ℱ₆` (for `4 ≤ d`).
* `Papers.arxiv_2606_23469.card_corePartFamily_four_le`,
  `Papers.arxiv_2606_23469.card_corePartFamily_three`,
  `Papers.arxiv_2606_23469.card_generalFamily`: exact cardinality formulas for the `ℬ`-part
  and `ℱ₆`.
* `Papers.arxiv_2606_23469.vcDim_generalFamily_le`: Proposition 2.2,
  proving `(generalFamily hn d ℋ₁ ℋ₂).vcDim ≤ d`.

## Source correspondence

From `improved_lower_bounds_frankl_pach.tex`:

* **Fact 2.1**: `Papers.arxiv_2606_23469.missing_trace_vcDim_le`.
* **Section 2 construction & cardinality calculation**:
  `Papers.arxiv_2606_23469.corePartFamily`,
  `Papers.arxiv_2606_23469.recursivePartFamily`, `Papers.arxiv_2606_23469.generalFamily`,
  `Papers.arxiv_2606_23469.sized_generalFamily`,
  `Papers.arxiv_2606_23469.card_generalFamily`.
* **Proposition 2.2**:
  `Papers.arxiv_2606_23469.vcDim_generalFamily_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat Finset

namespace Papers.arxiv_2606_23469

/-! ### Missing-trace criterion (`Fact 2.1`) -/

/-- **Missing-trace criterion** (`Fact 2.1` / ): if `ℱ` is a
`(d + 1)`-uniform family on `Fin n` such that every `F ∈ ℱ` contains a subset `T ⊆ F` with
`T ∉ ℱ.trace F`, then `ℱ.vcDim ≤ d`. -/
theorem missing_trace_vcDim_le {n d : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized (d + 1))
    (hmiss : ∀ F ∈ ℱ, ∃ T ⊆ F, T ∉ ℱ.trace F) :
    ℱ.vcDim ≤ d :=
  Finset.vcDim_le_of_forall_exists_subset_notMem_trace hℱ hmiss

/-! ### Construction of `ℱ₆`, uniformity, and exact cardinality -/

section GeneralConstruction

/-- The `ℬ`-part `{P ∪ B : P ∈ ℬ, B ∈ binom(U, d + 1 - |P|)}` of the construction on `Fin n`. -/
def corePartFamily {n : ℕ} (hn : 6 ≤ n) (d : ℕ) : Finset (Finset (Fin n)) :=
  (coreB.filter fun P ↦ #P ≤ d + 1).biUnion fun P ↦
    ((Finset.univ : Finset (Fin (n - 6))).powersetCard (d + 1 - #P)).image
      fun B ↦ liftPair hn P B

/-- Definitional unfolding of `corePartFamily`. -/
theorem corePartFamily_def {n : ℕ} (hn : 6 ≤ n) (d : ℕ) :
    corePartFamily hn d =
      (coreB.filter fun P ↦ #P ≤ d + 1).biUnion fun P ↦
        ((Finset.univ : Finset (Fin (n - 6))).powersetCard (d + 1 - #P)).image
          fun B ↦ liftPair hn P B :=
  rfl

/-- Membership characterization for `corePartFamily`. -/
@[simp]
theorem mem_corePartFamily_iff {n : ℕ} (hn : 6 ≤ n) (d : ℕ) (F : Finset (Fin n)) :
    F ∈ corePartFamily hn d ↔
      ∃ P ∈ coreB, #P ≤ d + 1 ∧
        ∃ B : Finset (Fin (n - 6)), #B = d + 1 - #P ∧ liftPair hn P B = F := by
  simp only [corePartFamily_def, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨P, ⟨hP, hPd⟩, B, hB, rfl⟩
    exact ⟨P, hP, hPd, B, hB, rfl⟩
  · rintro ⟨P, hP, hPd, B, hB, rfl⟩
    exact ⟨P, ⟨hP, hPd⟩, B, hB, rfl⟩

/-- The `Q`-recursive part `{Q ∪ H : H ∈ ℋ}` for a core pattern `Q ⊆ Fin 6` and an outside
family `ℋ` on `Fin (n - 6)`. -/
def recursivePartFamily {n : ℕ} (hn : 6 ≤ n) (Q : Finset (Fin 6))
    (ℋ : Finset (Finset (Fin (n - 6)))) : Finset (Finset (Fin n)) :=
  ℋ.image fun H ↦ liftPair hn Q H

/-- Definitional unfolding of `recursivePartFamily`. -/
theorem recursivePartFamily_def {n : ℕ} (hn : 6 ≤ n) (Q : Finset (Fin 6))
    (ℋ : Finset (Finset (Fin (n - 6)))) :
    recursivePartFamily hn Q ℋ = ℋ.image fun H ↦ liftPair hn Q H :=
  rfl

/-- Membership characterization for `recursivePartFamily`. -/
@[simp]
theorem mem_recursivePartFamily_iff {n : ℕ} (hn : 6 ≤ n) (Q : Finset (Fin 6))
    (ℋ : Finset (Finset (Fin (n - 6)))) (F : Finset (Fin n)) :
    F ∈ recursivePartFamily hn Q ℋ ↔ ∃ H ∈ ℋ, liftPair hn Q H = F := by
  simp only [recursivePartFamily_def, Finset.mem_image]

/-- The full 6-point + recursive family `ℱ₆` (`Section 2`): union of the `ℬ`-part, the
`R₁`-recursive part, and the `R₂`-recursive part. -/
def generalFamily {n : ℕ} (hn : 6 ≤ n) (d : ℕ)
    (ℋ₁ ℋ₂ : Finset (Finset (Fin (n - 6)))) : Finset (Finset (Fin n)) :=
  corePartFamily hn d ∪ recursivePartFamily hn coreR1 ℋ₁ ∪
    recursivePartFamily hn coreR2 ℋ₂

/-- Definitional unfolding of `generalFamily`. -/
theorem generalFamily_def {n : ℕ} (hn : 6 ≤ n) (d : ℕ)
    (ℋ₁ ℋ₂ : Finset (Finset (Fin (n - 6)))) :
    generalFamily hn d ℋ₁ ℋ₂ =
      corePartFamily hn d ∪ recursivePartFamily hn coreR1 ℋ₁ ∪
        recursivePartFamily hn coreR2 ℋ₂ :=
  rfl

/-- Membership characterization for `generalFamily`. -/
@[simp]
theorem mem_generalFamily_iff {n : ℕ} (hn : 6 ≤ n) (d : ℕ)
    (ℋ₁ ℋ₂ : Finset (Finset (Fin (n - 6)))) (F : Finset (Fin n)) :
    F ∈ generalFamily hn d ℋ₁ ℋ₂ ↔
      F ∈ corePartFamily hn d ∨
      F ∈ recursivePartFamily hn coreR1 ℋ₁ ∨
      F ∈ recursivePartFamily hn coreR2 ℋ₂ := by
  simp only [generalFamily_def, Finset.mem_union, or_assoc]

/-- The `ℬ`-part `corePartFamily hn d` is `(d + 1)`-uniform for every `d : ℕ`. -/
theorem sized_corePartFamily {n : ℕ} (hn : 6 ≤ n) (d : ℕ) :
    (corePartFamily hn d : Set (Finset (Fin n))).Sized (d + 1) := by
  intro F hF
  rw [Finset.mem_coe, mem_corePartFamily_iff] at hF
  rcases hF with ⟨P, _, hPd, B, hB, rfl⟩
  rw [card_liftPair, hB]
  omega

/-- A recursive part `recursivePartFamily hn Q ℋ` with `#Q = 4` and `(d - 3)`-uniform `ℋ` (`4 ≤ d`)
is `(d + 1)`-uniform. -/
theorem sized_recursivePartFamily {n d : ℕ} (hn : 6 ≤ n) {Q : Finset (Fin 6)} (hQ : #Q = 4)
    (hd : 4 ≤ d) {ℋ : Finset (Finset (Fin (n - 6)))}
    (hℋ : (ℋ : Set (Finset (Fin (n - 6)))).Sized (d - 3)) :
    (recursivePartFamily hn Q ℋ : Set (Finset (Fin n))).Sized (d + 1) := by
  intro F hF
  rw [Finset.mem_coe, mem_recursivePartFamily_iff] at hF
  rcases hF with ⟨H, hH, rfl⟩
  rw [card_liftPair, hQ, hℋ hH]
  omega

/-- For `4 ≤ d` and `(d - 3)`-uniform `ℋ₁, ℋ₂`, `generalFamily hn d ℋ₁ ℋ₂` is
`(d + 1)`-uniform. -/
theorem sized_generalFamily {n d : ℕ} (hn : 6 ≤ n) (hd : 4 ≤ d)
    {ℋ₁ ℋ₂ : Finset (Finset (Fin (n - 6)))}
    (hℋ₁ : (ℋ₁ : Set (Finset (Fin (n - 6)))).Sized (d - 3))
    (hℋ₂ : (ℋ₂ : Set (Finset (Fin (n - 6)))).Sized (d - 3)) :
    (generalFamily hn d ℋ₁ ℋ₂ : Set (Finset (Fin n))).Sized (d + 1) := by
  intro F hF
  rw [Finset.mem_coe, mem_generalFamily_iff] at hF
  rcases hF with hF | hF | hF
  · exact sized_corePartFamily hn d hF
  · exact sized_recursivePartFamily hn card_coreR1 hd hℋ₁ hF
  · exact sized_recursivePartFamily hn card_coreR2 hd hℋ₂ hF

/-- For any core pattern `Q ∉ coreB`, `corePartFamily hn d` and `recursivePartFamily hn Q ℋ`
are disjoint. -/
theorem disjoint_corePartFamily_recursivePartFamily {n : ℕ} (hn : 6 ≤ n) (d : ℕ)
    {Q : Finset (Fin 6)} (hQ : Q ∉ coreB) (ℋ : Finset (Finset (Fin (n - 6)))) :
    Disjoint (corePartFamily hn d) (recursivePartFamily hn Q ℋ) := by
  rw [Finset.disjoint_left]
  intro F hFc hFr
  rw [mem_corePartFamily_iff] at hFc
  rw [mem_recursivePartFamily_iff] at hFr
  rcases hFc with ⟨P, hP, _, B, _, rfl⟩
  rcases hFr with ⟨H, _, hEq⟩
  rw [liftPair_eq_liftPair_iff] at hEq
  exact hQ (hEq.1 ▸ hP)

/-- The `R₁`-recursive part and the `R₂`-recursive part are disjoint. -/
theorem disjoint_recursivePartFamily_coreR1_coreR2 {n : ℕ} (hn : 6 ≤ n)
    (ℋ₁ ℋ₂ : Finset (Finset (Fin (n - 6)))) :
    Disjoint (recursivePartFamily hn coreR1 ℋ₁) (recursivePartFamily hn coreR2 ℋ₂) := by
  rw [Finset.disjoint_left]
  intro F hF₁ hF₂
  rw [mem_recursivePartFamily_iff] at hF₁ hF₂
  rcases hF₁ with ⟨H₁, _, rfl⟩
  rcases hF₂ with ⟨H₂, _, hEq⟩
  rw [liftPair_eq_liftPair_iff] at hEq
  exact coreR1_ne_coreR2 hEq.1.symm

/-- Exact cardinality of `recursivePartFamily hn Q ℋ`. -/
@[simp]
theorem card_recursivePartFamily {n : ℕ} (hn : 6 ≤ n) (Q : Finset (Fin 6))
    (ℋ : Finset (Finset (Fin (n - 6)))) :
    #(recursivePartFamily hn Q ℋ) = #ℋ := by
  rw [recursivePartFamily_def, Finset.card_image_of_injective]
  intro H₁ H₂ hEq
  exact (liftPair_eq_liftPair_iff hn Q Q H₁ H₂).mp hEq |>.2

/-- Level-sum formula for `#(corePartFamily hn d)`. -/
theorem card_corePartFamily_eq_sum {n : ℕ} (hn : 6 ≤ n) (d : ℕ) :
    #(corePartFamily hn d) =
      ∑ s ∈ Finset.Icc 1 6,
        if s ≤ d + 1 then #(coreB.filter fun P ↦ #P = s) * (n - 6).choose (d + 1 - s) else 0 := by
  rw [corePartFamily_def, Finset.card_biUnion]
  · let g : Finset (Fin 6) → ℕ := fun P ↦
      if #P ≤ d + 1 then (n - 6).choose (d + 1 - #P) else 0
    have hsum_filter :
        (∑ P ∈ coreB.filter fun P ↦ #P ≤ d + 1,
          #(((Finset.univ : Finset (Fin (n - 6))).powersetCard (d + 1 - #P)).image
            fun B ↦ liftPair hn P B)) =
        ∑ P ∈ coreB, g P := by
      have hterm : ∀ P ∈ coreB.filter (fun P ↦ #P ≤ d + 1),
          #(((Finset.univ : Finset (Fin (n - 6))).powersetCard (d + 1 - #P)).image
            fun B ↦ liftPair hn P B) = g P := by
        intro P hP
        rw [Finset.mem_filter] at hP
        rw [Finset.card_image_of_injective _ (fun B₁ B₂ hEq ↦
          (liftPair_eq_liftPair_iff hn P P B₁ B₂).mp hEq |>.2)]
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        simp [g, hP.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      by_cases hPd : #P ≤ d + 1 <;> simp [g, hPd]
    rw [hsum_filter]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (f := g) (g := Finset.card)
      (fun P hP ↦ Finset.mem_Icc.mpr (card_mem_coreB_bounds hP))
    rw [← hfib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hconst : ∑ P ∈ coreB with #P = s, g P =
        ∑ P ∈ coreB with #P = s,
          (if s ≤ d + 1 then (n - 6).choose (d + 1 - s) else 0) := by
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [Finset.mem_filter] at hP
      simp [g, hP.2]
    rw [hconst, Finset.sum_const]
    by_cases hs : s ≤ d + 1 <;> simp [hs]
  · intro P₁ _ P₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro F hF₁ hF₂
    obtain ⟨B₁, _, rfl⟩ := Finset.mem_image.mp hF₁
    obtain ⟨B₂, _, hEq⟩ := Finset.mem_image.mp hF₂
    exact hne ((liftPair_eq_liftPair_iff hn P₂ P₁ B₂ B₁).mp hEq).1.symm

private lemma card_coreB_filter_eq_1 : #(coreB.filter fun P ↦ #P = 1) = 1 := by decide
private lemma card_coreB_filter_eq_2 : #(coreB.filter fun P ↦ #P = 2) = 5 := by decide
private lemma card_coreB_filter_eq_3 : #(coreB.filter fun P ↦ #P = 3) = 11 := by decide
private lemma card_coreB_filter_eq_4 : #(coreB.filter fun P ↦ #P = 4) = 13 := by decide
private lemma card_coreB_filter_eq_5 : #(coreB.filter fun P ↦ #P = 5) = 6 := by decide
private lemma card_coreB_filter_eq_6 : #(coreB.filter fun P ↦ #P = 6) = 1 := by decide

/-- Closed-form cardinality of `corePartFamily hn d` for `4 ≤ d` and `6 ≤ n`. -/
theorem card_corePartFamily_four_le {n d : ℕ} (hn : 6 ≤ n) (hd : 4 ≤ d) :
    #(corePartFamily hn d) =
      (n - 1).choose d + (n - 4).choose (d - 2) + (n - 6).choose (d - 3) := by
  rw [card_corePartFamily_eq_sum]
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [card_coreB_filter_eq_1, card_coreB_filter_eq_2, card_coreB_filter_eq_3,
    card_coreB_filter_eq_4, card_coreB_filter_eq_5, card_coreB_filter_eq_6]
  have h1 : 1 ≤ d + 1 := by omega
  have h2 : 2 ≤ d + 1 := by omega
  have h3 : 3 ≤ d + 1 := by omega
  have h4 : 4 ≤ d + 1 := by omega
  have h5 : 5 ≤ d + 1 := by omega
  have hs1 : d + 1 - 1 = d := by omega
  have hs2 : d + 1 - 2 = d - 1 := by omega
  have hs3 : d + 1 - 3 = d - 2 := by omega
  have hs4 : d + 1 - 4 = d - 3 := by omega
  have hs5 : d + 1 - 5 = d - 4 := by omega
  have hs6 : d + 1 - 6 = d - 5 := by omega
  have h6iff : 6 ≤ d + 1 ↔ 5 ≤ d := by omega
  simp only [h1, h2, h3, h4, h5, hs1, hs2, hs3, hs4, hs5, hs6, h6iff, ↓reduceIte, Nat.one_mul]
  have hid := core_binomial_sum_four_le hd hn
  omega

/-- Closed-form cardinality of `corePartFamily hn 3` (`d = 3`, `6 ≤ n`). -/
theorem card_corePartFamily_three {n : ℕ} (hn : 6 ≤ n) :
    #(corePartFamily hn 3) = (n - 1).choose 3 + n - 3 := by
  rw [card_corePartFamily_eq_sum]
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [card_coreB_filter_eq_1, card_coreB_filter_eq_2, card_coreB_filter_eq_3,
    card_coreB_filter_eq_4, card_coreB_filter_eq_5, card_coreB_filter_eq_6]
  simp only [show 1 ≤ 3 + 1 by decide, show 2 ≤ 3 + 1 by decide,
    show 3 ≤ 3 + 1 by decide, show 4 ≤ 3 + 1 by decide,
    show ¬ (5 ≤ 3 + 1) by decide, show ¬ (6 ≤ 3 + 1) by decide,
    show 3 + 1 - 1 = 3 by decide, show 3 + 1 - 2 = 2 by decide,
    show 3 + 1 - 3 = 1 by decide, show 3 + 1 - 4 = 0 by decide,
    ↓reduceIte, Nat.one_mul, Nat.add_zero]
  have hid := core_binomial_sum_three hn
  omega

/-- Exact cardinality of `generalFamily hn d ℋ₁ ℋ₂` for `4 ≤ d` and `6 ≤ n`. -/
theorem card_generalFamily {n d : ℕ} (hn : 6 ≤ n) (hd : 4 ≤ d)
    (ℋ₁ ℋ₂ : Finset (Finset (Fin (n - 6)))) :
    #(generalFamily hn d ℋ₁ ℋ₂) =
      (n - 1).choose d + (n - 4).choose (d - 2) + (n - 6).choose (d - 3) + #ℋ₁ + #ℋ₂ := by
  rw [generalFamily_def]
  have hdisj₁ : Disjoint (corePartFamily hn d) (recursivePartFamily hn coreR1 ℋ₁) :=
    disjoint_corePartFamily_recursivePartFamily hn d coreR1_notMem_coreB ℋ₁
  have hdisj₂ : Disjoint (corePartFamily hn d ∪ recursivePartFamily hn coreR1 ℋ₁)
      (recursivePartFamily hn coreR2 ℋ₂) := by
    rw [Finset.disjoint_union_left]
    exact ⟨disjoint_corePartFamily_recursivePartFamily hn d coreR2_notMem_coreB ℋ₂,
      disjoint_recursivePartFamily_coreR1_coreR2 hn ℋ₁ ℋ₂⟩
  rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
    card_corePartFamily_four_le hn hd, card_recursivePartFamily, card_recursivePartFamily]

end GeneralConstruction

/-! ### Proof of Proposition 2.2: `VC(ℱ₆) ≤ d` -/

section VCDimensionProof

private lemma mem_trace_generalFamily_iff {n d : ℕ} (hn : 6 ≤ n)
    (ℋ₁ ℋ₂ : Finset (Finset (Fin (n - 6)))) (P T : Finset (Fin 6))
    (B Y : Finset (Fin (n - 6))) :
    liftPair hn T Y ∈ (generalFamily hn d ℋ₁ ℋ₂).trace (liftPair hn P B) ↔
      (∃ Q ∈ coreB, #Q ≤ d + 1 ∧ Q ∩ P = T ∧
        ∃ A : Finset (Fin (n - 6)), #A = d + 1 - #Q ∧ A ∩ B = Y) ∨
      (coreR1 ∩ P = T ∧ ∃ H₁ ∈ ℋ₁, H₁ ∩ B = Y) ∨
      (coreR2 ∩ P = T ∧ ∃ H₂ ∈ ℋ₂, H₂ ∩ B = Y) := by
  rw [Finset.mem_trace]
  constructor
  · rintro ⟨E, hE, hinter⟩
    rw [mem_generalFamily_iff] at hE
    rcases hE with hE | hE | hE
    · rw [mem_corePartFamily_iff] at hE
      rcases hE with ⟨Q, hQ, hQd, A, hA, rfl⟩
      rw [Finset.inter_comm, liftPair_inter_liftPair, liftPair_eq_liftPair_iff] at hinter
      exact Or.inl ⟨Q, hQ, hQd, hinter.1, A, hA, hinter.2⟩
    · rw [mem_recursivePartFamily_iff] at hE
      rcases hE with ⟨H₁, hH₁, rfl⟩
      rw [Finset.inter_comm, liftPair_inter_liftPair, liftPair_eq_liftPair_iff] at hinter
      exact Or.inr (Or.inl ⟨hinter.1, H₁, hH₁, hinter.2⟩)
    · rw [mem_recursivePartFamily_iff] at hE
      rcases hE with ⟨H₂, hH₂, rfl⟩
      rw [Finset.inter_comm, liftPair_inter_liftPair, liftPair_eq_liftPair_iff] at hinter
      exact Or.inr (Or.inr ⟨hinter.1, H₂, hH₂, hinter.2⟩)
  · rintro (⟨Q, hQ, hQd, hQP, A, hA, hAB⟩ | ⟨hRP, H₁, hH₁, hHB⟩ | ⟨hRP, H₂, hH₂, hHB⟩)
    · refine ⟨liftPair hn Q A, (mem_generalFamily_iff hn d ℋ₁ ℋ₂ _).mpr (Or.inl ?_), ?_⟩
      · exact (mem_corePartFamily_iff hn d _).mpr ⟨Q, hQ, hQd, A, hA, rfl⟩
      · rw [Finset.inter_comm, liftPair_inter_liftPair, hQP, hAB]
    · refine ⟨liftPair hn coreR1 H₁,
        (mem_generalFamily_iff hn d ℋ₁ ℋ₂ _).mpr (Or.inr (Or.inl ?_)), ?_⟩
      · exact (mem_recursivePartFamily_iff hn coreR1 ℋ₁ _).mpr ⟨H₁, hH₁, rfl⟩
      · rw [Finset.inter_comm, liftPair_inter_liftPair, hRP, hHB]
    · refine ⟨liftPair hn coreR2 H₂,
        (mem_generalFamily_iff hn d ℋ₁ ℋ₂ _).mpr (Or.inr (Or.inr ?_)), ?_⟩
      · exact (mem_recursivePartFamily_iff hn coreR2 ℋ₂ _).mpr ⟨H₂, hH₂, rfl⟩
      · rw [Finset.inter_comm, liftPair_inter_liftPair, hRP, hHB]

private lemma missing_trace_corePart_regular {n d : ℕ} (hn : 6 ≤ n) (hd : 4 ≤ d)
    {ℋ₁ ℋ₂ : Finset (Finset (Fin (n - 6)))}
    (hℋ₁ : (ℋ₁ : Set (Finset (Fin (n - 6)))).Sized (d - 3))
    (hℋ₂ : (ℋ₂ : Set (Finset (Fin (n - 6)))).Sized (d - 3))
    {P : Finset (Fin 6)} (hP : P ∈ coreB) (hPd : #P ≤ d + 1)
    (h1 : P ≠ coreP1345) (h2 : P ≠ coreP3456)
    {B : Finset (Fin (n - 6))} (hB : #B = d + 1 - #P) :
    liftPair hn (coreSigma P) B ⊆ liftPair hn P B ∧
      liftPair hn (coreSigma P) B ∉
        (generalFamily hn d ℋ₁ ℋ₂).trace (liftPair hn P B) := by
  have hsig_sub : coreSigma P ⊆ P := (coreSigma_ssubset hP h1 h2).subset
  refine ⟨(liftPair_subset_liftPair_iff hn (coreSigma P) P B B).mpr
    ⟨hsig_sub, Finset.Subset.rfl⟩, ?_⟩
  rw [mem_trace_generalFamily_iff hn ℋ₁ ℋ₂ P (coreSigma P) B B]
  rintro (⟨Q, hQ, _, hQP, A, hA, hAB⟩ | ⟨hRP, H₁, hH₁, hHB⟩ | ⟨hRP, H₂, hH₂, hHB⟩)
  · have hBA : B ⊆ A := hAB ▸ Finset.inter_subset_left
    have hle : #B ≤ #A := Finset.card_le_card hBA
    have hQP_card : #Q ≤ #P := by omega
    exact coreSigma_certificate hP h1 h2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hQ)) hQP_card hQP
  · have hBH : B ⊆ H₁ := hHB ▸ Finset.inter_subset_left
    have hle : #B ≤ #H₁ := Finset.card_le_card hBH
    have hH₁_card : #H₁ = d - 3 := hℋ₁ hH₁
    have hQP_card : #coreR1 ≤ #P := by
      rw [card_coreR1]
      omega
    exact coreSigma_certificate hP h1 h2 (Finset.mem_insert_self coreR1 _) hQP_card hRP
  · have hBH : B ⊆ H₂ := hHB ▸ Finset.inter_subset_left
    have hle : #B ≤ #H₂ := Finset.card_le_card hBH
    have hH₂_card : #H₂ = d - 3 := hℋ₂ hH₂
    have hQP_card : #coreR2 ≤ #P := by
      rw [card_coreR2]
      omega
    exact coreSigma_certificate hP h1 h2
      (Finset.mem_insert_of_mem (Finset.mem_insert_self coreR2 coreB)) hQP_card hRP

private lemma missing_trace_exceptional {n d : ℕ} (hd : 4 ≤ d)
    {ℋ : Finset (Finset (Fin (n - 6)))}
    (hℋ_vc : ℋ.vcDim ≤ d - 4)
    {P T : Finset (Fin 6)} (hTP : T ⊆ P) {B : Finset (Fin (n - 6))} (hB : #B = d - 3)
    (hnoQ : ∀ Q ∈ coreB, Q ∩ P ≠ T) (hnoOther : ∀ H ∈ ℋ, H ∩ B = B → B ∈ ℋ) :
    ∃ Y ⊆ B, T ⊆ P ∧
      (∀ Q ∈ coreB, Q ∩ P ≠ T) ∧
      (∀ H ∈ ℋ, H ∩ B ≠ Y) := by
  by_cases hBmem : B ∈ ℋ
  · have hnotSh : ¬ ℋ.Shatters B := fun hSh ↦ by
      have hle := hSh.card_le_vcDim
      omega
    rw [Finset.Shatters] at hnotSh
    push Not at hnotSh
    obtain ⟨Y, hYB, hY⟩ := hnotSh
    refine ⟨Y, hYB, hTP, hnoQ, fun H hH hHB ↦ hY H hH ?_⟩
    rw [Finset.inter_comm, hHB]
  · refine ⟨B, Finset.Subset.rfl, hTP, hnoQ, fun H hH hHB ↦ hBmem (hnoOther H hH hHB)⟩

/-- **Proposition 2.2**: for all `n ≥ 6` and `d ≥ 4`, if `ℋ₁, ℋ₂` are
`(d - 3)`-uniform families on `Fin (n - 6)` with VC-dimension at most `d - 4`, then
`VC(ℱ₆) ≤ d`. -/
theorem vcDim_generalFamily_le {n d : ℕ} (hn : 6 ≤ n) (hd : 4 ≤ d)
    {ℋ₁ ℋ₂ : Finset (Finset (Fin (n - 6)))}
    (hℋ₁_sz : (ℋ₁ : Set (Finset (Fin (n - 6)))).Sized (d - 3))
    (hℋ₂_sz : (ℋ₂ : Set (Finset (Fin (n - 6)))).Sized (d - 3))
    (hℋ₁_vc : ℋ₁.vcDim ≤ d - 4)
    (hℋ₂_vc : ℋ₂.vcDim ≤ d - 4) :
    (generalFamily hn d ℋ₁ ℋ₂).vcDim ≤ d := by
  refine missing_trace_vcDim_le (sized_generalFamily hn hd hℋ₁_sz hℋ₂_sz) fun F hF ↦ ?_
  rw [mem_generalFamily_iff] at hF
  rcases hF with hF | hF | hF
  · rw [mem_corePartFamily_iff] at hF
    rcases hF with ⟨P, hP, hPd, B, hB, rfl⟩
    by_cases h1 : P = coreP1345
    · subst h1
      have hB3 : #B = d - 3 := by
        rw [card_coreP1345] at hB
        omega
      obtain ⟨Y, hYB, hTP, hnoQ, hnoH₂⟩ := missing_trace_exceptional hd hℋ₂_vc
        coreT35_ssubset_coreP1345.subset hB3
        (fun Q hQ ↦ coreB_inter_coreP1345_ne_coreT35 hQ)
        (fun H hH hHB ↦ by
          have hsub : B ⊆ H := by
            rw [← hHB]
            exact Finset.inter_subset_left
          have hEq : B = H := Finset.eq_of_subset_of_card_le hsub (by rw [hB3, hℋ₂_sz hH])
          exact hEq ▸ hH)
      refine ⟨liftPair hn coreT35 Y,
        (liftPair_subset_liftPair_iff hn coreT35 coreP1345 Y B).mpr ⟨hTP, hYB⟩, ?_⟩
      rw [mem_trace_generalFamily_iff hn ℋ₁ ℋ₂ coreP1345 coreT35 B Y]
      rintro (⟨Q, hQ, _, hQP, _⟩ | ⟨hRP, _⟩ | ⟨_, H₂, hH₂, hHB⟩)
      · exact hnoQ Q hQ hQP
      · exact coreR1_inter_coreP1345_ne hRP
      · exact hnoH₂ H₂ hH₂ hHB
    · by_cases h2 : P = coreP3456
      · subst h2
        have hB3 : #B = d - 3 := by
          rw [card_coreP3456] at hB
          omega
        obtain ⟨Y, hYB, hTP, hnoQ, hnoH₁⟩ := missing_trace_exceptional hd hℋ₁_vc
          coreT45_ssubset_coreP3456.subset hB3
          (fun Q hQ ↦ coreB_inter_coreP3456_ne_coreT45 hQ)
          (fun H hH hHB ↦ by
            have hsub : B ⊆ H := by
              rw [← hHB]
              exact Finset.inter_subset_left
            have hEq : B = H := Finset.eq_of_subset_of_card_le hsub (by rw [hB3, hℋ₁_sz hH])
            exact hEq ▸ hH)
        refine ⟨liftPair hn coreT45 Y,
          (liftPair_subset_liftPair_iff hn coreT45 coreP3456 Y B).mpr ⟨hTP, hYB⟩, ?_⟩
        rw [mem_trace_generalFamily_iff hn ℋ₁ ℋ₂ coreP3456 coreT45 B Y]
        rintro (⟨Q, hQ, _, hQP, _⟩ | ⟨_, H₁, hH₁, hHB⟩ | ⟨hRP, _⟩)
        · exact hnoQ Q hQ hQP
        · exact hnoH₁ H₁ hH₁ hHB
        · exact coreR2_inter_coreP3456_ne hRP
      · obtain ⟨hsub, hmiss⟩ :=
          missing_trace_corePart_regular hn hd hℋ₁_sz hℋ₂_sz hP hPd h1 h2 hB
        exact ⟨liftPair hn (coreSigma P) B, hsub, hmiss⟩
  · rw [mem_recursivePartFamily_iff] at hF
    rcases hF with ⟨H, _, rfl⟩
    refine ⟨liftPair hn coreT4 ∅,
      (liftPair_subset_liftPair_iff hn coreT4 coreR1 ∅ H).mpr
        ⟨coreT4_ssubset_coreR1.subset, Finset.empty_subset H⟩, ?_⟩
    rw [mem_trace_generalFamily_iff hn ℋ₁ ℋ₂ coreR1 coreT4 H ∅]
    rintro (⟨Q, hQ, _, hQP, _⟩ | ⟨hRP, _⟩ | ⟨hRP, _⟩)
    · exact coreB_inter_coreR1_ne_coreT4 hQ hQP
    · rw [Finset.inter_self] at hRP
      exact coreT4_ssubset_coreR1.ne hRP.symm
    · exact coreR2_inter_coreR1_ne hRP
  · rw [mem_recursivePartFamily_iff] at hF
    rcases hF with ⟨H, _, rfl⟩
    refine ⟨liftPair hn coreT3 ∅,
      (liftPair_subset_liftPair_iff hn coreT3 coreR2 ∅ H).mpr
        ⟨coreT3_ssubset_coreR2.subset, Finset.empty_subset H⟩, ?_⟩
    rw [mem_trace_generalFamily_iff hn ℋ₁ ℋ₂ coreR2 coreT3 H ∅]
    rintro (⟨Q, hQ, _, hQP, _⟩ | ⟨hRP, _⟩ | ⟨hRP, _⟩)
    · exact coreB_inter_coreR2_ne_coreT3 hQ hQP
    · exact coreR1_inter_coreR2_ne hRP
    · rw [Finset.inter_self] at hRP
      exact coreT3_ssubset_coreR2.ne hRP.symm

end VCDimensionProof

end Papers.arxiv_2606_23469
