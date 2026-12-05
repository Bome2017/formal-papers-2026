module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.Complement
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic

import PaperLib.Combinatorics.Hypergraph.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Central

/-!
# Random Construction and Existence of `(K1)`–`(K3)` Families for `h ≥ 9`

This module formalizes Section 2 of
*"Note on polychromatic coloring of hereditary hypergraph families II"* (`arXiv:2604.24412v1`):

1. **Union-bound functional**: `phiBound` and the central binomial
   halving identity `choose_two_mul_eq_two_mul_choose_pred`.
2. **Probabilistic union bound**: `exists_K_of_phiBound_lt_one`, proved via finite Bernoulli
   product weights (`TauCeti.UniformHypergraph.bernoulliWeight`) and an avoidance-product
   identity for pairwise-disjoint bad events (`sum_bernoulliWeight_mul_prod_avoid`).
3. **Small range `9 ≤ h ≤ 30`**: `exists_K_of_nine_le_le_thirty`, verifying `phiBound h q < 1`
   at the rational retention probabilities from Section 2 via exponential upper bounds and
   kernel-checked `O(k)` binomial evaluation.
4. **Analytic regime `h ≥ 31` and main existence lemma**:
   `choose_three_mul_mul_four_pow_le`, `phiBound_term1_le`, `phiBound_term2_le`,
   `phiBound_term3_le`, `phiBound_lt_one_of_thirty_one_le`, and `exists_K_of_nine_le`.

## Main declarations

- `Papers.arxiv_2604_24412.phiBound`, `Papers.arxiv_2604_24412.phiBound_def`.
- `Papers.arxiv_2604_24412.choose_two_mul_eq_two_mul_choose_pred`,
  `Papers.arxiv_2604_24412.choose_two_mul_div_two`.
- `Papers.arxiv_2604_24412.exists_K_of_phiBound_lt_one`.
- `Papers.arxiv_2604_24412.exists_K_of_nine_le_le_thirty`.
- `Papers.arxiv_2604_24412.choose_three_mul_mul_four_pow_le`,
  `Papers.arxiv_2604_24412.phiBound_term1_le`,
  `Papers.arxiv_2604_24412.phiBound_term2_le`,
  `Papers.arxiv_2604_24412.phiBound_term3_le`,
  `Papers.arxiv_2604_24412.phiBound_lt_one_of_thirty_one_le`,
  `Papers.arxiv_2604_24412.exists_K_of_nine_le`,
  `Papers.arxiv_2604_24412.exists_K_of_nine_le_of_card`.

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`:
  `\label{sec:random}`, `\label{eq:Phi}` (`phiBound`, `exists_K_of_phiBound_lt_one`),
  and `\label{lem:large}` (`exists_K_of_nine_le_le_thirty`,
  `phiBound_lt_one_of_thirty_one_le`, `exists_K_of_nine_le`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_24412

open Finset

section PhiBound

/-- The union-bound expression estimating the expected total number of violations of `(K1)`,
`(K2)`, and `(K3)` when each `h`-subset of `Fin (3 * h - 1)` is retained independently with
probability `q`. -/
def phiBound (h : ℕ) (q : ℝ) : ℝ :=
  ((3 * h - 1).choose (h - 1) : ℝ) * q ^ (2 * h) +
    ((3 * h - 1).choose (2 * h) : ℝ) * (1 - q ^ 2) ^ ((2 * h).choose h / 2) +
    ((3 * h - 1).choose h : ℝ) * (1 - q ^ h) ^ ((2 * h - 1).choose (h - 1))

/-- Definitional unfolding of `phiBound`. -/
lemma phiBound_def (h : ℕ) (q : ℝ) :
    phiBound h q =
      ((3 * h - 1).choose (h - 1) : ℝ) * q ^ (2 * h) +
        ((3 * h - 1).choose (2 * h) : ℝ) * (1 - q ^ 2) ^ ((2 * h).choose h / 2) +
        ((3 * h - 1).choose h : ℝ) * (1 - q ^ h) ^ ((2 * h - 1).choose (h - 1)) := rfl

/-- For `1 ≤ h`, the central binomial coefficient `(2 * h).choose h` equals
`2 * (2 * h - 1).choose (h - 1)`. -/
theorem choose_two_mul_eq_two_mul_choose_pred {h : ℕ} (hh : 1 ≤ h) :
    (2 * h).choose h = 2 * (2 * h - 1).choose (h - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [show k + 1 - 1 = k by omega, show 2 * (k + 1) - 1 = k + 1 + k by omega,
    show 2 * (k + 1) = (k + 1 + k) + 1 by omega, Nat.choose_succ_succ' (k + 1 + k) k,
    Nat.choose_symm_add, two_mul]

/-- For `1 ≤ h`, half of `(2 * h).choose h` equals `(2 * h - 1).choose (h - 1)`. -/
theorem choose_two_mul_div_two {h : ℕ} (hh : 1 ≤ h) :
    (2 * h).choose h / 2 = (2 * h - 1).choose (h - 1) := by
  rw [choose_two_mul_eq_two_mul_choose_pred hh, Nat.mul_div_right _ (by decide)]

end PhiBound

section UnionBound

private lemma sum_powerset_bernoulli_eq_one {α : Type*} (q : ℝ) (S : Finset α) :
    ∑ Q ∈ S.powerset, q ^ #Q * (1 - q) ^ (#S - #Q) = 1 := by
  rw [Finset.sum_powerset_apply_card (fun k ↦ q ^ k * (1 - q) ^ (#S - k))]
  calc
    ∑ k ∈ Finset.range (#S + 1),
        (#S).choose k • (q ^ k * (1 - q) ^ (#S - k))
        = (q + (1 - q)) ^ #S := by
          rw [add_pow]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [nsmul_eq_mul, mul_comm]
    _ = 1 := by rw [add_sub_cancel, one_pow]

private lemma sum_powerset_prod_avoid_mul_bernoulli {α ι : Type*} [DecidableEq α]
    (q : ℝ) (S : Finset α) (I : Finset ι) (B : ι → Finset α)
    (hsub : ∀ i ∈ I, B i ⊆ S)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) :
    ∑ Q ∈ S.powerset,
        (∏ i ∈ I, if B i ⊆ Q then (0 : ℝ) else 1) *
          (q ^ #Q * (1 - q) ^ (#S - #Q)) =
      ∏ i ∈ I, (1 - q ^ #(B i)) := by
  classical
  induction I using Finset.induction_on generalizing S with
  | empty =>
    simp only [Finset.prod_empty, one_mul]
    exact sum_powerset_bernoulli_eq_one q S
  | @insert i₀ I hi₀ ih =>
    let B₀ := B i₀
    let S' := S \ B₀
    have hB₀S : B₀ ⊆ S := hsub i₀ (Finset.mem_insert_self i₀ I)
    have hsub' : ∀ i ∈ I, B i ⊆ S' := fun i hi ↦ by
      have hi_ins : i ∈ insert i₀ I := Finset.mem_insert_of_mem hi
      have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hi)
      exact Finset.subset_sdiff.mpr
        ⟨hsub i hi_ins, hdisj i hi_ins i₀ (Finset.mem_insert_self i₀ I) hne⟩
    have hdisj' : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j) :=
      fun i hi j hj hij ↦
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hcardS : #S = #B₀ + #S' := by
      have h := Finset.card_sdiff_add_card_eq_card hB₀S
      dsimp only [S']
      omega
    have hfact :
        (∑ Q₁ ∈ B₀.powerset,
            (if Q₁ = B₀ then (0 : ℝ) else 1) * (q ^ #Q₁ * (1 - q) ^ (#B₀ - #Q₁))) *
          (∑ Q₂ ∈ S'.powerset,
            (∏ i ∈ I, if B i ⊆ Q₂ then (0 : ℝ) else 1) *
              (q ^ #Q₂ * (1 - q) ^ (#S' - #Q₂))) =
          ∑ Q ∈ S.powerset,
            (∏ i ∈ insert i₀ I, if B i ⊆ Q then (0 : ℝ) else 1) *
              (q ^ #Q * (1 - q) ^ (#S - #Q)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        exact Finset.mem_powerset.mpr
          (Finset.union_subset ((Finset.mem_powerset.mp hp1).trans hB₀S)
            ((Finset.mem_powerset.mp hp2).trans Finset.sdiff_subset))
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hp₁1, hp₁2⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hp₂1, hp₂2⟩
        have h11 : p₁.1 ⊆ B₀ := Finset.mem_powerset.mp hp₁1
        have h12 : p₁.2 ⊆ S' := Finset.mem_powerset.mp hp₁2
        have h21 : p₂.1 ⊆ B₀ := Finset.mem_powerset.mp hp₂1
        have h22 : p₂.2 ⊆ S' := Finset.mem_powerset.mp hp₂2
        have hmem := Finset.ext_iff.mp heq
        apply Prod.ext
        · ext x
          have hmx := hmem x
          simp only [Finset.mem_union] at hmx
          constructor
          · intro hx
            exact (hmx.mp (Or.inl hx)).elim id fun hx2 ↦
              False.elim ((Finset.mem_sdiff.mp (h22 hx2)).2 (h11 hx))
          · intro hx
            exact (hmx.mpr (Or.inl hx)).elim id fun hx1 ↦
              False.elim ((Finset.mem_sdiff.mp (h12 hx1)).2 (h21 hx))
        · ext x
          have hmx := hmem x
          simp only [Finset.mem_union] at hmx
          constructor
          · intro hx
            exact (hmx.mp (Or.inr hx)).elim (fun hx1 ↦
              False.elim ((Finset.mem_sdiff.mp (h12 hx)).2 (h21 hx1))) id
          · intro hx
            exact (hmx.mpr (Or.inr hx)).elim (fun hx2 ↦
              False.elim ((Finset.mem_sdiff.mp (h22 hx)).2 (h11 hx2))) id
      · intro Q hQ
        have hQS : Q ⊆ S := Finset.mem_powerset.mp hQ
        refine ⟨(Q ∩ B₀, Q \ B₀), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
          Finset.inter_subset_right, Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff hQS Finset.Subset.rfl)⟩, ?_⟩
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have h1 : p.1 ⊆ B₀ := Finset.mem_powerset.mp hp1
        have h2 : p.2 ⊆ S' := Finset.mem_powerset.mp hp2
        have hdisjp : Disjoint p.1 p.2 :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦
            (Finset.mem_sdiff.mp (h2 hx2)).2 (h1 hx1)
        have hsubB₀ : B₀ ⊆ p.1 ∪ p.2 ↔ p.1 = B₀ := by
          constructor
          · intro hsubu
            refine Finset.Subset.antisymm h1 fun x hx ↦ ?_
            rcases Finset.mem_union.mp (hsubu hx) with hx1 | hx2
            · exact hx1
            · exact False.elim ((Finset.mem_sdiff.mp (h2 hx2)).2 hx)
          · intro hEq
            rw [hEq]
            exact Finset.subset_union_left
        have hprod :
            (∏ i ∈ insert i₀ I, if B i ⊆ p.1 ∪ p.2 then (0 : ℝ) else 1) =
              (if p.1 = B₀ then (0 : ℝ) else 1) *
                (∏ i ∈ I, if B i ⊆ p.2 then (0 : ℝ) else 1) := by
          rw [Finset.prod_insert hi₀]
          congr 1
          · simp only [B₀, hsubB₀]
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hiS' : B i ⊆ S' := hsub' i hi
            have hdisj_i : Disjoint (B i) p.1 :=
              Finset.disjoint_left.mpr fun x hxi hx1 ↦
                (Finset.mem_sdiff.mp (hiS' hxi)).2 (h1 hx1)
            have hiff : B i ⊆ p.1 ∪ p.2 ↔ B i ⊆ p.2 := by
              constructor
              · intro hss x hxi
                rcases Finset.mem_union.mp (hss hxi) with hx1 | hx2
                · exact False.elim (Finset.disjoint_left.mp hdisj_i hxi hx1)
                · exact hx2
              · exact fun hss ↦ hss.trans Finset.subset_union_right
            simp only [hiff]
        have hcardU : #(p.1 ∪ p.2) = #p.1 + #p.2 :=
          Finset.card_union_of_disjoint hdisjp
        have hc1 : #p.1 ≤ #B₀ := Finset.card_le_card h1
        have hc2 : #p.2 ≤ #S' := Finset.card_le_card h2
        have hcardDiff : #S - (#p.1 + #p.2) = (#B₀ - #p.1) + (#S' - #p.2) := by
          omega
        rw [hprod, hcardU, hcardDiff, pow_add, pow_add]
        ring
    have hfirst :
        ∑ Q₁ ∈ B₀.powerset,
            (if Q₁ = B₀ then (0 : ℝ) else 1) * (q ^ #Q₁ * (1 - q) ^ (#B₀ - #Q₁)) =
          1 - q ^ #B₀ := by
      have hsplit : ∀ Q₁ ∈ B₀.powerset,
          (if Q₁ = B₀ then (0 : ℝ) else 1) * (q ^ #Q₁ * (1 - q) ^ (#B₀ - #Q₁)) =
            q ^ #Q₁ * (1 - q) ^ (#B₀ - #Q₁) -
              if Q₁ = B₀ then q ^ #Q₁ * (1 - q) ^ (#B₀ - #Q₁) else 0 := by
        intro Q₁ _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
        sum_powerset_bernoulli_eq_one, Finset.sum_ite_eq']
      simp [Finset.mem_powerset]
    rw [← hfact, hfirst, ih S' hsub' hdisj', Finset.prod_insert hi₀]

private lemma sum_bernoulliWeight_mul_prod_avoid {α ι : Type*}
    [Fintype α] [DecidableEq α]
    (q : ℝ) (I : Finset ι) (B : ι → Finset α)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) :
    ∑ Q : Finset α,
        TauCeti.UniformHypergraph.bernoulliWeight q Q *
          (∏ i ∈ I, if B i ⊆ Q then (0 : ℝ) else 1) =
      ∏ i ∈ I, (1 - q ^ #(B i)) := by
  have h := sum_powerset_prod_avoid_mul_bernoulli q (Finset.univ : Finset α) I B
    (fun _ _ ↦ Finset.subset_univ _) hdisj
  rw [Finset.powerset_univ] at h
  refine (Finset.sum_congr rfl fun Q _ ↦ ?_).trans h
  rw [TauCeti.UniformHypergraph.bernoulliWeight_def,
    Finset.card_sdiff_of_subset (Finset.subset_univ Q), mul_comm]

private abbrev HSub (h : ℕ) := {S : Finset (Fin (3 * h - 1)) // S.card = h}

private def toFamily (h : ℕ) (Q : Finset (HSub h)) : Finset (Finset (Fin (3 * h - 1))) :=
  Q.image Subtype.val

private lemma toFamily_subset_powersetCard (h : ℕ) (Q : Finset (HSub h)) :
    toFamily h Q ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h := by
  intro S hS
  rcases Finset.mem_image.mp hS with ⟨s, _, rfl⟩
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩

private lemma mem_toFamily_iff {h : ℕ} {Q : Finset (HSub h)} {s : HSub h} :
    s.1 ∈ toFamily h Q ↔ s ∈ Q := by
  simp [toFamily, Subtype.val_injective.eq_iff]

private def bad1 (h : ℕ) (A : Finset (Fin (3 * h - 1))) : Finset (HSub h) :=
  Finset.univ.filter fun s : HSub h ↦ ∃ v ∈ Finset.univ \ A, s.1 = insert v A

private lemma card_bad1 {h : ℕ} (hh : 2 ≤ h) {A : Finset (Fin (3 * h - 1))}
    (hA : A ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard (h - 1)) :
    #(bad1 h A) = 2 * h := by
  obtain ⟨_, hAcard⟩ := Finset.mem_powersetCard.mp hA
  have hbij : #(Finset.univ \ A) = #(bad1 h A) := by
    refine Finset.card_bij
      (fun v hv ↦ (⟨insert v A, by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2, hAcard]
        omega⟩ : HSub h)) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, rfl⟩
    · intro v₁ hv₁ v₂ _ heq
      have hins : insert v₁ A = insert v₂ A := congrArg Subtype.val heq
      have hv₁mem : v₁ ∈ insert v₂ A := hins ▸ Finset.mem_insert_self v₁ A
      rcases Finset.mem_insert.mp hv₁mem with rfl | hv₁A
      · rfl
      · exact False.elim ((Finset.mem_sdiff.mp hv₁).2 hv₁A)
    · intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨v, hv, hsv⟩
      exact ⟨v, hv, Subtype.ext hsv.symm⟩
  rw [← hbij, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
    Fintype.card_fin, hAcard]
  omega

private lemma bad1_subset_iff {h : ℕ} (hh : 2 ≤ h) {A : Finset (Fin (3 * h - 1))}
    (hA : A ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard (h - 1))
    (Q : Finset (HSub h)) :
    bad1 h A ⊆ Q ↔ ∀ v ∈ Finset.univ \ A, insert v A ∈ toFamily h Q := by
  obtain ⟨_, hAcard⟩ := Finset.mem_powersetCard.mp hA
  constructor
  · intro hsub v hv
    have hcard : (insert v A).card = h := by
      rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2, hAcard]
      omega
    have hs : (⟨insert v A, hcard⟩ : HSub h) ∈ bad1 h A :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, rfl⟩
    exact mem_toFamily_iff.mpr (hsub hs)
  · intro hall s hs
    rcases (Finset.mem_filter.mp hs).2 with ⟨v, hv, hsv⟩
    exact mem_toFamily_iff.mp (hsv ▸ hall v hv)

private lemma expected_viol1_le {h : ℕ} {q : ℝ} (hh : 2 ≤ h) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : Finset (HSub h) → ℝ)
    (hf0 : ∀ Q, PropertyK1 h (toFamily h Q) → f Q = 0)
    (hf1 : ∀ Q, f Q ≤ 1) :
    ∑ Q : Finset (HSub h), TauCeti.UniformHypergraph.bernoulliWeight q Q * f Q ≤
      ((3 * h - 1).choose (h - 1) : ℝ) * q ^ (2 * h) := by
  classical
  have hpoint : ∀ Q : Finset (HSub h),
      TauCeti.UniformHypergraph.bernoulliWeight q Q * f Q ≤
      TauCeti.UniformHypergraph.bernoulliWeight q Q *
        ∑ A ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard (h - 1),
          if bad1 h A ⊆ Q then (1 : ℝ) else 0 := by
    intro Q
    refine mul_le_mul_of_nonneg_left ?_
      (TauCeti.UniformHypergraph.bernoulliWeight_nonneg hq0 hq1 Q)
    by_cases hK1 : PropertyK1 h (toFamily h Q)
    · rw [hf0 Q hK1]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    · rw [propertyK1_iff] at hK1
      simp only [not_forall, not_exists] at hK1
      rcases hK1 with ⟨A, hA, hv⟩
      have hbad : bad1 h A ⊆ Q :=
        (bad1_subset_iff hh hA Q).mpr fun v hv' ↦ by_contra fun hnot ↦ hv v ⟨hv', hnot⟩
      calc
        f Q ≤ 1 := hf1 Q
        _ = if bad1 h A ⊆ Q then (1 : ℝ) else 0 := by simp [hbad]
        _ ≤ ∑ B ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard (h - 1),
              if bad1 h B ⊆ Q then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun B ↦ if bad1 h B ⊆ Q then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num) hA
  refine (Finset.sum_le_sum fun Q _ ↦ hpoint Q).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm :
      ∀ A ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard (h - 1),
        ∑ Q : Finset (HSub h),
          TauCeti.UniformHypergraph.bernoulliWeight q Q *
            (if bad1 h A ⊆ Q then (1 : ℝ) else 0) = q ^ (2 * h) := by
    intro A hA
    have hrewrite : ∀ Q ∈ (Finset.univ : Finset (Finset (HSub h))),
        TauCeti.UniformHypergraph.bernoulliWeight q Q *
          (if bad1 h A ⊆ Q then (1 : ℝ) else 0) =
        if bad1 h A ⊆ Q then TauCeti.UniformHypergraph.bernoulliWeight q Q else 0 := by
      intro Q _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter,
      TauCeti.UniformHypergraph.sum_bernoulliWeight_superset, card_bad1 hh hA]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private def pair2 (h : ℕ) (X R : Finset (Fin (3 * h - 1))) : Finset (HSub h) :=
  Finset.univ.filter fun s : HSub h ↦ s.1 = R ∨ s.1 = X \ R

private lemma card_half_filter_powersetCard {h : ℕ}
    {X : Finset (Fin (3 * h - 1))} (hXcard : X.card = 2 * h)
    {x₀ : Fin (3 * h - 1)} (hx₀ : x₀ ∈ X) :
    #((X.powersetCard h).filter (x₀ ∈ ·)) = (2 * h).choose h / 2 := by
  have heq :
      #((X.powersetCard h).filter (x₀ ∈ ·)) =
        #((X.powersetCard h).filter (x₀ ∉ ·)) := by
    refine Finset.card_bij (fun R _ ↦ X \ R) ?_ ?_ ?_
    · intro R hR
      rcases Finset.mem_filter.mp hR with ⟨hRX, hxR⟩
      rcases Finset.mem_powersetCard.mp hRX with ⟨hsub, hcard⟩
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩, ?_⟩
      · rw [Finset.card_sdiff_of_subset hsub, hXcard, hcard]
        omega
      · simp [hxR]
    · intro R₁ hR₁ R₂ hR₂ hdiff
      have hs1 : R₁ ⊆ X := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR₁).1).1
      have hs2 : R₂ ⊆ X := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR₂).1).1
      rw [← Finset.sdiff_sdiff_eq_self hs1, ← Finset.sdiff_sdiff_eq_self hs2, hdiff]
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hSX, hxS⟩
      rcases Finset.mem_powersetCard.mp hSX with ⟨hsub, hcard⟩
      refine ⟨X \ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset, ?_⟩, Finset.mem_sdiff.mpr ⟨hx₀, hxS⟩⟩,
        Finset.sdiff_sdiff_eq_self hsub⟩
      rw [Finset.card_sdiff_of_subset hsub, hXcard, hcard]
      omega
  have hsum := Finset.card_filter_add_card_filter_not (s := X.powersetCard h) (x₀ ∈ ·)
  rw [Finset.card_powersetCard, hXcard] at hsum
  omega

private lemma card_pair2 {h : ℕ} {X R : Finset (Fin (3 * h - 1))}
    (hXcard : X.card = 2 * h) (hR : R ∈ X.powersetCard h)
    {x₀ : Fin (3 * h - 1)} (hx₀ : x₀ ∈ R) :
    #(pair2 h X R) = 2 := by
  rcases Finset.mem_powersetCard.mp hR with ⟨hRX, hRcard⟩
  have hXRcard : (X \ R).card = h := by
    rw [Finset.card_sdiff_of_subset hRX, hXcard, hRcard]
    omega
  have hne : (⟨R, hRcard⟩ : HSub h) ≠ ⟨X \ R, hXRcard⟩ := by
    intro heq
    have hR_eq : R = X \ R := congrArg Subtype.val heq
    have hmem : x₀ ∈ X \ R := hR_eq ▸ hx₀
    exact (Finset.mem_sdiff.mp hmem).2 hx₀
  have hpeq : pair2 h X R = {⟨R, hRcard⟩, ⟨X \ R, hXRcard⟩} := by
    ext s
    simp only [pair2, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
  rw [hpeq, Finset.card_pair hne]

private lemma pair2_disjoint {h : ℕ} {X R₁ R₂ : Finset (Fin (3 * h - 1))}
    {x₀ : Fin (3 * h - 1)} (hR₁ : R₁ ⊆ X) (hR₂ : R₂ ⊆ X)
    (hx₁ : x₀ ∈ R₁) (hx₂ : x₀ ∈ R₂) (hne : R₁ ≠ R₂) :
    Disjoint (pair2 h X R₁) (pair2 h X R₂) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  simp only [pair2, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
  rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
  · exact hne (h1.symm.trans h2)
  · have heq : R₁ = X \ R₂ := h1.symm.trans h2
    exact (Finset.mem_sdiff.mp (heq ▸ hx₁)).2 hx₂
  · have heq : R₂ = X \ R₁ := h2.symm.trans h1
    exact (Finset.mem_sdiff.mp (heq ▸ hx₂)).2 hx₁
  · have heq : X \ R₁ = X \ R₂ := h1.symm.trans h2
    have hEqR : R₁ = R₂ := by
      rw [← Finset.sdiff_sdiff_eq_self hR₁, ← Finset.sdiff_sdiff_eq_self hR₂, heq]
    exact hne hEqR

private lemma expected_viol2_le {h : ℕ} {q : ℝ} (hh : 2 ≤ h) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : Finset (HSub h) → ℝ)
    (hf0 : ∀ Q, PropertyK2 h (toFamily h Q) → f Q = 0)
    (hf1 : ∀ Q, f Q ≤ 1) :
    ∑ Q : Finset (HSub h), TauCeti.UniformHypergraph.bernoulliWeight q Q * f Q ≤
      ((3 * h - 1).choose (2 * h) : ℝ) * (1 - q ^ 2) ^ ((2 * h).choose h / 2) := by
  classical
  have hpoint : ∀ Q : Finset (HSub h),
      TauCeti.UniformHypergraph.bernoulliWeight q Q * f Q ≤
      TauCeti.UniformHypergraph.bernoulliWeight q Q *
        ∑ X ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard (2 * h),
          if ∃ R ∈ X.powersetCard h,
              R ∈ toFamily h Q ∧ X \ R ∈ toFamily h Q then (0 : ℝ) else 1 := by
    intro Q
    refine mul_le_mul_of_nonneg_left ?_
      (TauCeti.UniformHypergraph.bernoulliWeight_nonneg hq0 hq1 Q)
    by_cases hK2 : PropertyK2 h (toFamily h Q)
    · rw [hf0 Q hK2]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    · rw [propertyK2_iff] at hK2
      simp only [not_forall, not_exists, not_and] at hK2
      rcases hK2 with ⟨X, hX, hRX⟩
      have hXif : (if ∃ R ∈ X.powersetCard h,
          R ∈ toFamily h Q ∧ X \ R ∈ toFamily h Q then (0 : ℝ) else 1) = 1 := by
        split_ifs with hex
        · rcases hex with ⟨R, hR, hRK, hSK⟩
          exact False.elim (hRX R hR hRK hSK)
        · rfl
      calc
        f Q ≤ 1 := hf1 Q
        _ = if ∃ R ∈ X.powersetCard h,
            R ∈ toFamily h Q ∧ X \ R ∈ toFamily h Q then (0 : ℝ) else 1 := hXif.symm
        _ ≤ ∑ Y ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard (2 * h),
              if ∃ R ∈ Y.powersetCard h,
                  R ∈ toFamily h Q ∧ Y \ R ∈ toFamily h Q then (0 : ℝ) else 1 :=
          Finset.single_le_sum
            (f := fun Y ↦ if ∃ R ∈ Y.powersetCard h,
              R ∈ toFamily h Q ∧ Y \ R ∈ toFamily h Q then (0 : ℝ) else 1)
            (fun _ _ ↦ by split_ifs <;> norm_num) hX
  refine (Finset.sum_le_sum fun Q _ ↦ hpoint Q).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm :
      ∀ X ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard (2 * h),
        ∑ Q : Finset (HSub h),
          TauCeti.UniformHypergraph.bernoulliWeight q Q *
            (if ∃ R ∈ X.powersetCard h,
                R ∈ toFamily h Q ∧ X \ R ∈ toFamily h Q then (0 : ℝ) else 1) ≤
          (1 - q ^ 2) ^ ((2 * h).choose h / 2) := by
    intro X hX
    have hXcard : X.card = 2 * h := (Finset.mem_powersetCard.mp hX).2
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    let x₀ : Fin (3 * h - 1) := X.min' hXne
    have hx₀ : x₀ ∈ X := Finset.min'_mem X hXne
    let I₂ : Finset (Finset (Fin (3 * h - 1))) := (X.powersetCard h).filter (x₀ ∈ ·)
    have hI₂_card : #I₂ = (2 * h).choose h / 2 := card_half_filter_powersetCard hXcard hx₀
    have hdisj : ∀ R₁ ∈ I₂, ∀ R₂ ∈ I₂, R₁ ≠ R₂ →
        Disjoint (pair2 h X R₁) (pair2 h X R₂) := by
      intro R₁ hR₁ R₂ hR₂ hne
      rcases Finset.mem_filter.mp hR₁ with ⟨hR₁X, hx₁⟩
      rcases Finset.mem_filter.mp hR₂ with ⟨hR₂X, hx₂⟩
      exact pair2_disjoint (Finset.mem_powersetCard.mp hR₁X).1
        (Finset.mem_powersetCard.mp hR₂X).1 hx₁ hx₂ hne
    have hQbound : ∀ Q : Finset (HSub h),
        TauCeti.UniformHypergraph.bernoulliWeight q Q *
          (if ∃ R ∈ X.powersetCard h,
              R ∈ toFamily h Q ∧ X \ R ∈ toFamily h Q then (0 : ℝ) else 1) ≤
        TauCeti.UniformHypergraph.bernoulliWeight q Q *
          ∏ R ∈ I₂, if pair2 h X R ⊆ Q then (0 : ℝ) else 1 := by
      intro Q
      refine mul_le_mul_of_nonneg_left ?_
        (TauCeti.UniformHypergraph.bernoulliWeight_nonneg hq0 hq1 Q)
      split_ifs with hex
      · exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      · refine le_of_eq (Finset.prod_eq_one fun R hR ↦ ?_).symm
        rcases Finset.mem_filter.mp hR with ⟨hRX, _⟩
        rcases Finset.mem_powersetCard.mp hRX with ⟨hsub, hRcard⟩
        have hXRcard : (X \ R).card = h := by
          rw [Finset.card_sdiff_of_subset hsub, hXcard, hRcard]
          omega
        have hnot : ¬ pair2 h X R ⊆ Q := by
          intro hss
          have h1 : (⟨R, hRcard⟩ : HSub h) ∈ pair2 h X R :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
          have h2 : (⟨X \ R, hXRcard⟩ : HSub h) ∈ pair2 h X R :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
          exact hex ⟨R, hRX, mem_toFamily_iff.mpr (hss h1), mem_toFamily_iff.mpr (hss h2)⟩
        simp only [hnot, ite_false]
    refine (Finset.sum_le_sum fun Q _ ↦ hQbound Q).trans ?_
    rw [sum_bernoulliWeight_mul_prod_avoid q I₂ (pair2 h X) hdisj]
    have hprod_eq :
        (∏ R ∈ I₂, (1 - q ^ #(pair2 h X R))) = (1 - q ^ 2) ^ ((2 * h).choose h / 2) := by
      have hterm_eq : ∀ R ∈ I₂, 1 - q ^ #(pair2 h X R) = 1 - q ^ 2 := by
        intro R hR
        rcases Finset.mem_filter.mp hR with ⟨hRX, hxR⟩
        rw [card_pair2 hXcard hRX hxR]
      rw [Finset.prod_congr rfl hterm_eq, Finset.prod_const, hI₂_card]
    exact hprod_eq.le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private def star3 (h : ℕ) (Y U : Finset (Fin (3 * h - 1))) : Finset (HSub h) :=
  Finset.univ.filter fun s : HSub h ↦ ∃ y ∈ Y, s.1 = insert y U

private lemma card_star3 {h : ℕ} (hh : 2 ≤ h) {Y U : Finset (Fin (3 * h - 1))}
    (hYcard : Y.card = h)
    (hU : U ∈ (Finset.univ \ Y).powersetCard (h - 1)) :
    #(star3 h Y U) = h := by
  rcases Finset.mem_powersetCard.mp hU with ⟨hUY, hUcard⟩
  have hbij : #Y = #(star3 h Y U) := by
    refine Finset.card_bij
      (fun y hy ↦ (⟨insert y U, by
        have hynotU : y ∉ U := fun hyU ↦ (Finset.mem_sdiff.mp (hUY hyU)).2 hy
        rw [Finset.card_insert_of_notMem hynotU, hUcard]
        omega⟩ : HSub h)) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, rfl⟩
    · intro y₁ hy₁ y₂ _ heq
      have hins : insert y₁ U = insert y₂ U := congrArg Subtype.val heq
      have hy₁notU : y₁ ∉ U := fun hyU ↦ (Finset.mem_sdiff.mp (hUY hyU)).2 hy₁
      rcases Finset.mem_insert.mp (hins ▸ Finset.mem_insert_self y₁ U) with rfl | hy₁U
      · rfl
      · exact False.elim (hy₁notU hy₁U)
    · intro s hs
      rcases (Finset.mem_filter.mp hs).2 with ⟨y, hy, hsy⟩
      exact ⟨y, hy, Subtype.ext hsy.symm⟩
  rw [← hbij, hYcard]

private lemma star3_disjoint {h : ℕ} {Y U₁ U₂ : Finset (Fin (3 * h - 1))}
    (hU₁ : U₁ ⊆ Finset.univ \ Y) (hU₂ : U₂ ⊆ Finset.univ \ Y) (hne : U₁ ≠ U₂) :
    Disjoint (star3 h Y U₁) (star3 h Y U₂) := by
  rw [Finset.disjoint_left]
  intro s hs₁ hs₂
  rcases (Finset.mem_filter.mp hs₁).2 with ⟨y₁, hy₁, hs₁_eq⟩
  rcases (Finset.mem_filter.mp hs₂).2 with ⟨y₂, hy₂, hs₂_eq⟩
  have hins : insert y₁ U₁ = insert y₂ U₂ := hs₁_eq.symm.trans hs₂_eq
  have hsdiff : ∀ (y : Fin (3 * h - 1)) (U : Finset (Fin (3 * h - 1))),
      y ∈ Y → U ⊆ Finset.univ \ Y → (insert y U) \ Y = U := by
    intro y U hy hUY
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxU, hxY⟩
      · exact False.elim (hxY hy)
      · exact hxU
    · intro hxU
      exact ⟨Or.inr hxU, (Finset.mem_sdiff.mp (hUY hxU)).2⟩
  have hUeq : U₁ = U₂ := by
    calc
      U₁ = (insert y₁ U₁) \ Y := (hsdiff y₁ U₁ hy₁ hU₁).symm
      _ = (insert y₂ U₂) \ Y := by rw [hins]
      _ = U₂ := hsdiff y₂ U₂ hy₂ hU₂
  exact hne hUeq

private lemma expected_viol3_le {h : ℕ} {q : ℝ} (hh : 2 ≤ h) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : Finset (HSub h) → ℝ)
    (hf0 : ∀ Q, PropertyK3 h (toFamily h Q) → f Q = 0)
    (hf1 : ∀ Q, f Q ≤ 1) :
    ∑ Q : Finset (HSub h), TauCeti.UniformHypergraph.bernoulliWeight q Q * f Q ≤
      ((3 * h - 1).choose h : ℝ) * (1 - q ^ h) ^ ((2 * h - 1).choose (h - 1)) := by
  classical
  have hpoint : ∀ Q : Finset (HSub h),
      TauCeti.UniformHypergraph.bernoulliWeight q Q * f Q ≤
      TauCeti.UniformHypergraph.bernoulliWeight q Q *
        ∑ Y ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h,
          if ∃ U ∈ (Finset.univ \ Y).powersetCard (h - 1),
              ∀ y ∈ Y, insert y U ∈ toFamily h Q then (0 : ℝ) else 1 := by
    intro Q
    refine mul_le_mul_of_nonneg_left ?_
      (TauCeti.UniformHypergraph.bernoulliWeight_nonneg hq0 hq1 Q)
    by_cases hK3 : PropertyK3 h (toFamily h Q)
    · rw [hf0 Q hK3]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    · rw [propertyK3_iff] at hK3
      simp only [not_forall, not_exists] at hK3
      rcases hK3 with ⟨Y, hY, hUY⟩
      let g : Finset (Fin (3 * h - 1)) → ℝ := fun Z ↦
        if ∃ U ∈ (Finset.univ \ Z).powersetCard (h - 1),
          ∀ y ∈ Z, insert y U ∈ toFamily h Q then 0 else 1
      have hYif : g Y = 1 := by
        dsimp only [g]
        split_ifs with hex
        · rcases hex with ⟨U, hU, hUall⟩
          exact False.elim (hUY U ⟨hU, hUall⟩)
        · rfl
      have hle :
          g Y ≤ ∑ Z ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h, g Z :=
        Finset.single_le_sum (fun _ _ ↦ by dsimp only [g]; split_ifs <;> norm_num) hY
      dsimp only [g] at hYif hle
      calc
        f Q ≤ 1 := hf1 Q
        _ = if ∃ U ∈ (Finset.univ \ Y).powersetCard (h - 1),
            ∀ y ∈ Y, insert y U ∈ toFamily h Q then (0 : ℝ) else 1 := hYif.symm
        _ ≤ ∑ Z ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h,
              if ∃ U ∈ (Finset.univ \ Z).powersetCard (h - 1),
                  ∀ y ∈ Z, insert y U ∈ toFamily h Q then (0 : ℝ) else 1 := hle
  refine (Finset.sum_le_sum fun Q _ ↦ hpoint Q).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm :
      ∀ Y ∈ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h,
        ∑ Q : Finset (HSub h),
          TauCeti.UniformHypergraph.bernoulliWeight q Q *
            (if ∃ U ∈ (Finset.univ \ Y).powersetCard (h - 1),
                ∀ y ∈ Y, insert y U ∈ toFamily h Q then (0 : ℝ) else 1) ≤
          (1 - q ^ h) ^ ((2 * h - 1).choose (h - 1)) := by
    intro Y hY
    have hYcard : Y.card = h := (Finset.mem_powersetCard.mp hY).2
    let I₃ : Finset (Finset (Fin (3 * h - 1))) := (Finset.univ \ Y).powersetCard (h - 1)
    have hI₃_card : #I₃ = (2 * h - 1).choose (h - 1) := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ Y),
        Finset.card_univ, Fintype.card_fin, hYcard]
      congr 1
      omega
    have hdisj : ∀ U₁ ∈ I₃, ∀ U₂ ∈ I₃, U₁ ≠ U₂ →
        Disjoint (star3 h Y U₁) (star3 h Y U₂) := by
      intro U₁ hU₁ U₂ hU₂ hne
      exact star3_disjoint (Finset.mem_powersetCard.mp hU₁).1
        (Finset.mem_powersetCard.mp hU₂).1 hne
    have hQbound : ∀ Q : Finset (HSub h),
        TauCeti.UniformHypergraph.bernoulliWeight q Q *
          (if ∃ U ∈ (Finset.univ \ Y).powersetCard (h - 1),
              ∀ y ∈ Y, insert y U ∈ toFamily h Q then (0 : ℝ) else 1) ≤
        TauCeti.UniformHypergraph.bernoulliWeight q Q *
          ∏ U ∈ I₃, if star3 h Y U ⊆ Q then (0 : ℝ) else 1 := by
      intro Q
      refine mul_le_mul_of_nonneg_left ?_
        (TauCeti.UniformHypergraph.bernoulliWeight_nonneg hq0 hq1 Q)
      split_ifs with hex
      · exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num
      · refine le_of_eq (Finset.prod_eq_one fun U hU ↦ ?_).symm
        rcases Finset.mem_powersetCard.mp hU with ⟨hUY, hUcard⟩
        have hnot : ¬ star3 h Y U ⊆ Q := by
          intro hss
          apply hex
          refine ⟨U, hU, fun y hy ↦ ?_⟩
          have hynotU : y ∉ U := fun hyU ↦ (Finset.mem_sdiff.mp (hUY hyU)).2 hy
          have hcard : (insert y U).card = h := by
            rw [Finset.card_insert_of_notMem hynotU, hUcard]
            omega
          have hmem : (⟨insert y U, hcard⟩ : HSub h) ∈ star3 h Y U :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, rfl⟩
          exact mem_toFamily_iff.mpr (hss hmem)
        simp only [hnot, ite_false]
    refine (Finset.sum_le_sum fun Q _ ↦ hQbound Q).trans ?_
    rw [sum_bernoulliWeight_mul_prod_avoid q I₃ (star3 h Y) hdisj]
    have hprod_eq :
        (∏ U ∈ I₃, (1 - q ^ #(star3 h Y U))) =
          (1 - q ^ h) ^ ((2 * h - 1).choose (h - 1)) := by
      have hterm_eq : ∀ U ∈ I₃, 1 - q ^ #(star3 h Y U) = 1 - q ^ h := by
        intro U hU
        rw [card_star3 hh hYcard hU]
      rw [Finset.prod_congr rfl hterm_eq, Finset.prod_const, hI₃_card]
    exact hprod_eq.le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Probabilistic union-bound existence criterion: if `2 ≤ h`, `0 ≤ q ≤ 1`, and
`phiBound h q < 1`, then there exists an `h`-uniform family `K` on `Fin (3 * h - 1)` satisfying
`(K1)`, `(K2)`, and `(K3)`. -/
theorem exists_K_of_phiBound_lt_one {h : ℕ} {q : ℝ}
    (hh : 2 ≤ h) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hphi : phiBound h q < 1) :
    ∃ K : Finset (Finset (Fin (3 * h - 1))),
      K ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h ∧
      PropertyK1 h K ∧ PropertyK2 h K ∧ PropertyK3 h K := by
  classical
  by_contra! hnone
  let f1 : Finset (HSub h) → ℝ := fun Q ↦ if PropertyK1 h (toFamily h Q) then 0 else 1
  let f2 : Finset (HSub h) → ℝ := fun Q ↦ if PropertyK2 h (toFamily h Q) then 0 else 1
  let f3 : Finset (HSub h) → ℝ := fun Q ↦ if PropertyK3 h (toFamily h Q) then 0 else 1
  have hviol_ge : ∀ Q : Finset (HSub h), (1 : ℝ) ≤ f1 Q + f2 Q + f3 Q := by
    intro Q
    have hfail := hnone (toFamily h Q) (toFamily_subset_powersetCard h Q)
    dsimp only [f1, f2, f3]
    split_ifs with h1 h2 h3
    · exact False.elim (hfail h1 h2 h3)
    all_goals norm_num
  have hsum_ge :
      (1 : ℝ) ≤
        ∑ Q : Finset (HSub h),
          TauCeti.UniformHypergraph.bernoulliWeight q Q * (f1 Q + f2 Q + f3 Q) := by
    calc
      (1 : ℝ) = ∑ Q : Finset (HSub h), TauCeti.UniformHypergraph.bernoulliWeight q Q * 1 := by
        simp [TauCeti.UniformHypergraph.sum_bernoulliWeight_eq_one]
      _ ≤ _ := Finset.sum_le_sum fun Q _ ↦
        mul_le_mul_of_nonneg_left (hviol_ge Q)
          (TauCeti.UniformHypergraph.bernoulliWeight_nonneg hq0 hq1 Q)
  have hf1_0 : ∀ Q, PropertyK1 h (toFamily h Q) → f1 Q = 0 := fun Q hQ ↦ by
    dsimp only [f1]
    rw [ite_eq_left_iff]
    exact fun h' ↦ False.elim (h' hQ)
  have hf1_1 : ∀ Q, f1 Q ≤ 1 := fun Q ↦ by
    dsimp only [f1]
    split_ifs <;> norm_num
  have hf2_0 : ∀ Q, PropertyK2 h (toFamily h Q) → f2 Q = 0 := fun Q hQ ↦ by
    dsimp only [f2]
    rw [ite_eq_left_iff]
    exact fun h' ↦ False.elim (h' hQ)
  have hf2_1 : ∀ Q, f2 Q ≤ 1 := fun Q ↦ by
    dsimp only [f2]
    split_ifs <;> norm_num
  have hf3_0 : ∀ Q, PropertyK3 h (toFamily h Q) → f3 Q = 0 := fun Q hQ ↦ by
    dsimp only [f3]
    rw [ite_eq_left_iff]
    exact fun h' ↦ False.elim (h' hQ)
  have hf3_1 : ∀ Q, f3 Q ≤ 1 := fun Q ↦ by
    dsimp only [f3]
    split_ifs <;> norm_num
  have hsum_le :
      ∑ Q : Finset (HSub h),
          TauCeti.UniformHypergraph.bernoulliWeight q Q * (f1 Q + f2 Q + f3 Q) ≤
        phiBound h q := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [phiBound_def]
    exact add_le_add
      (add_le_add (expected_viol1_le hh hq0 hq1 f1 hf1_0 hf1_1)
        (expected_viol2_le hh hq0 hq1 f2 hf2_0 hf2_1))
      (expected_viol3_le hh hq0 hq1 f3 hf3_0 hf3_1)
  linarith

end UnionBound

section ExponentialBounds

private lemma one_sub_pow_le_exp_neg_mul {x : ℝ} (hx1 : x ≤ 1) (N : ℕ) :
    (1 - x) ^ N ≤ Real.exp (-(N : ℝ) * x) := by
  have hbase : 1 - x ≤ Real.exp (-x) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  calc
    (1 - x) ^ N ≤ (Real.exp (-x)) ^ N :=
      pow_le_pow_left₀ (sub_nonneg.mpr hx1) hbase N
    _ = Real.exp ((N : ℝ) * (-x)) := (Real.exp_nat_mul (-x) N).symm
    _ = Real.exp (-(N : ℝ) * x) := by ring_nf

private lemma exp_neg_le_ten_div_twentySeven_pow {k : ℕ} {y : ℝ} (hky : (k : ℝ) ≤ y) :
    Real.exp (-y) ≤ (10 / 27 : ℝ) ^ k := by
  have hexp1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow : (27 / 10 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc
      (27 / 10 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) hexp1 k
      _ = Real.exp ((k : ℝ) * 1) := (Real.exp_nat_mul 1 k).symm
      _ = Real.exp (k : ℝ) := by simp
  have hle : (27 / 10 : ℝ) ^ k ≤ Real.exp y :=
    hpow.trans (Real.exp_le_exp.mpr hky)
  calc
    Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    _ ≤ ((27 / 10 : ℝ) ^ k)⁻¹ := inv_anti₀ (pow_pos (by norm_num) k) hle
    _ = (10 / 27 : ℝ) ^ k := by rw [← inv_pow]; norm_num

end ExponentialBounds

section SmallRange

private def chooseRec (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => chooseRec n k * (n - k) / (k + 1)

private lemma chooseRec_eq (n k : ℕ) : chooseRec n k = n.choose k := by
  induction k with
  | zero => simp [chooseRec]
  | succ k ih =>
    rw [chooseRec, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def checkRow (row : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (h, p, d, k2, k3) := row
  let n2 := chooseRec (2 * h) h / 2
  let n3 := chooseRec (2 * h - 1) (h - 1)
  let c1 := chooseRec (3 * h - 1) (h - 1)
  let c2 := chooseRec (3 * h - 1) (2 * h)
  let c3 := chooseRec (3 * h - 1) h
  0 < d &&
  p ≤ d &&
  k2 * d ^ 2 ≤ n2 * p ^ 2 &&
  k3 * d ^ h ≤ n3 * p ^ h &&
  c1 * p ^ (2 * h) * 27 ^ k2 * 27 ^ k3 +
    c2 * 10 ^ k2 * d ^ (2 * h) * 27 ^ k3 +
    c3 * 10 ^ k3 * d ^ (2 * h) * 27 ^ k2 <
    d ^ (2 * h) * 27 ^ k2 * 27 ^ k3

private def tableRows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [ (9, 447, 1000, 70, 17), (10, 430, 1000, 70, 19), (11, 415, 1000, 70, 22),
    (12, 403, 1000, 70, 24), (13, 393, 1000, 70, 27), (14, 384, 1000, 70, 30),
    (15, 376, 1000, 70, 32), (16, 369, 1000, 70, 35), (17, 363, 1000, 70, 38),
    (18, 357, 1000, 70, 40), (19, 350, 1000, 70, 38), (20, 350, 1000, 70, 52),
    (21, 350, 1000, 70, 70), (22, 350, 1000, 70, 70), (23, 350, 1000, 70, 70),
    (24, 350, 1000, 70, 70), (25, 350, 1000, 70, 70), (26, 350, 1000, 70, 70),
    (27, 350, 1000, 70, 70), (28, 350, 1000, 70, 70), (29, 350, 1000, 70, 70),
    (30, 350, 1000, 70, 70) ]

private lemma tableRows_all_checkRow : tableRows.all checkRow = true := by decide

private lemma tableRows_fst_eq : tableRows.map Prod.fst = List.range' 9 22 := by decide

private lemma phiBound_lt_one_of_checkRow {h p d k2 k3 : ℕ}
    (hchk : checkRow (h, p, d, k2, k3) = true) :
    0 ≤ (p : ℝ) / (d : ℝ) ∧ (p : ℝ) / (d : ℝ) ≤ 1 ∧ phiBound h ((p : ℝ) / (d : ℝ)) < 1 := by
  dsimp only [checkRow] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hdpos, hpd⟩, hk2⟩, hk3⟩, hbound⟩
  simp only [chooseRec_eq] at hk2 hk3 hbound
  set q : ℝ := (p : ℝ) / (d : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg p) hd_pos.le
  have hq1 : q ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hpd) hd_pos.le
  have hq2_le1 : q ^ 2 ≤ 1 := pow_le_one₀ hq0 hq1
  have hqh_le1 : q ^ h ≤ 1 := pow_le_one₀ hq0 hq1
  have hk2_real : (k2 : ℝ) ≤ (((2 * h).choose h / 2 : ℕ) : ℝ) * q ^ 2 := by
    have hk2' : (k2 : ℝ) * (d : ℝ) ^ 2 ≤ (((2 * h).choose h / 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
      exact_mod_cast hk2
    have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos hd_pos 2
    rw [div_pow, mul_div_assoc', le_div_iff₀ hd2_pos]
    exact hk2'
  have hk3_real : (k3 : ℝ) ≤ ((2 * h - 1).choose (h - 1) : ℝ) * q ^ h := by
    have hk3' : (k3 : ℝ) * (d : ℝ) ^ h ≤ ((2 * h - 1).choose (h - 1) : ℝ) * (p : ℝ) ^ h := by
      exact_mod_cast hk3
    have hdh_pos : (0 : ℝ) < (d : ℝ) ^ h := pow_pos hd_pos h
    rw [div_pow, mul_div_assoc', le_div_iff₀ hdh_pos]
    exact hk3'
  have ht2 :
      (1 - q ^ 2) ^ ((2 * h).choose h / 2) ≤ (10 / 27 : ℝ) ^ k2 := by
    calc
      (1 - q ^ 2) ^ ((2 * h).choose h / 2)
          ≤ Real.exp (-((((2 * h).choose h / 2 : ℕ) : ℝ) * q ^ 2)) := by
            simpa [neg_mul] using one_sub_pow_le_exp_neg_mul hq2_le1 ((2 * h).choose h / 2)
      _ ≤ (10 / 27 : ℝ) ^ k2 := exp_neg_le_ten_div_twentySeven_pow hk2_real
  have ht3 :
      (1 - q ^ h) ^ ((2 * h - 1).choose (h - 1)) ≤ (10 / 27 : ℝ) ^ k3 := by
    calc
      (1 - q ^ h) ^ ((2 * h - 1).choose (h - 1))
          ≤ Real.exp (-(((2 * h - 1).choose (h - 1) : ℝ) * q ^ h)) := by
            simpa [neg_mul] using one_sub_pow_le_exp_neg_mul hqh_le1 ((2 * h - 1).choose (h - 1))
      _ ≤ (10 / 27 : ℝ) ^ k3 := exp_neg_le_ten_div_twentySeven_pow hk3_real
  have hphi_le :
      phiBound h q ≤
        ((3 * h - 1).choose (h - 1) : ℝ) * q ^ (2 * h) +
          ((3 * h - 1).choose (2 * h) : ℝ) * (10 / 27 : ℝ) ^ k2 +
          ((3 * h - 1).choose h : ℝ) * (10 / 27 : ℝ) ^ k3 := by
    rw [phiBound_def]
    gcongr
  set D : ℝ := (d : ℝ) ^ (2 * h) * (27 : ℝ) ^ k2 * (27 : ℝ) ^ k3
  have hD_pos : 0 < D := by positivity
  have hmul :
      phiBound h q * D ≤
        (((3 * h - 1).choose (h - 1) * p ^ (2 * h) * 27 ^ k2 * 27 ^ k3 +
          (3 * h - 1).choose (2 * h) * 10 ^ k2 * d ^ (2 * h) * 27 ^ k3 +
          (3 * h - 1).choose h * 10 ^ k3 * d ^ (2 * h) * 27 ^ k2 : ℕ) : ℝ) := by
    calc
      phiBound h q * D
          ≤ (((3 * h - 1).choose (h - 1) : ℝ) * ((p : ℝ) / (d : ℝ)) ^ (2 * h) +
              ((3 * h - 1).choose (2 * h) : ℝ) * (10 / 27 : ℝ) ^ k2 +
              ((3 * h - 1).choose h : ℝ) * (10 / 27 : ℝ) ^ k3) * D :=
            mul_le_mul_of_nonneg_right hphi_le hD_pos.le
      _ = (((3 * h - 1).choose (h - 1) * p ^ (2 * h) * 27 ^ k2 * 27 ^ k3 +
            (3 * h - 1).choose (2 * h) * 10 ^ k2 * d ^ (2 * h) * 27 ^ k3 +
            (3 * h - 1).choose h * 10 ^ k3 * d ^ (2 * h) * 27 ^ k2 : ℕ) : ℝ) := by
          simp only [D, div_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hd2h : (d : ℝ) ^ (2 * h) ≠ 0 := (pow_pos hd_pos (2 * h)).ne'
          have h27k2 : (27 : ℝ) ^ k2 ≠ 0 := by positivity
          have h27k3 : (27 : ℝ) ^ k3 ≠ 0 := by positivity
          field_simp [hd2h, h27k2, h27k3]
  have hbound_real :
      (((3 * h - 1).choose (h - 1) * p ^ (2 * h) * 27 ^ k2 * 27 ^ k3 +
        (3 * h - 1).choose (2 * h) * 10 ^ k2 * d ^ (2 * h) * 27 ^ k3 +
        (3 * h - 1).choose h * 10 ^ k3 * d ^ (2 * h) * 27 ^ k2 : ℕ) : ℝ) < D := by
    have hlt :
        (((3 * h - 1).choose (h - 1) * p ^ (2 * h) * 27 ^ k2 * 27 ^ k3 +
          (3 * h - 1).choose (2 * h) * 10 ^ k2 * d ^ (2 * h) * 27 ^ k3 +
          (3 * h - 1).choose h * 10 ^ k3 * d ^ (2 * h) * 27 ^ k2 : ℕ) : ℝ) <
          ((d ^ (2 * h) * 27 ^ k2 * 27 ^ k3 : ℕ) : ℝ) := by
      exact_mod_cast hbound
    simpa [D, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hlt
  have hphi_lt : phiBound h q < 1 := by
    have hmul_lt : phiBound h q * D < 1 * D := by
      rw [one_mul]
      exact hmul.trans_lt hbound_real
    exact lt_of_mul_lt_mul_right hmul_lt hD_pos.le
  exact ⟨hq0, hq1, hphi_lt⟩

/-- Existence of an `h`-uniform family `K` on `Fin (3 * h - 1)` satisfying `(K1)`, `(K2)`, and
`(K3)` for every `9 ≤ h ≤ 30`, proved via explicit rational retention probabilities. -/
theorem exists_K_of_nine_le_le_thirty {h : ℕ} (hh9 : 9 ≤ h) (hh30 : h ≤ 30) :
    ∃ K : Finset (Finset (Fin (3 * h - 1))),
      K ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h ∧
      PropertyK1 h K ∧ PropertyK2 h K ∧ PropertyK3 h K := by
  have hmem_range : h ∈ List.range' 9 22 := by
    rw [List.mem_range']
    refine ⟨h - 9, by omega, by omega⟩
  rw [← tableRows_fst_eq, List.mem_map] at hmem_range
  rcases hmem_range with ⟨⟨h', p, d, k2, k3⟩, hrow_mem, rfl⟩
  have hchk : checkRow (h', p, d, k2, k3) = true :=
    List.all_eq_true.mp tableRows_all_checkRow (h', p, d, k2, k3) hrow_mem
  obtain ⟨hq0, hq1, hphi⟩ := phiBound_lt_one_of_checkRow hchk
  exact exists_K_of_phiBound_lt_one (by omega) hq0 hq1 hphi

end SmallRange

section AnalyticEstimate

/-- For every `h : ℕ`, `(3 * h).choose h * 4 ^ h ≤ 27 ^ h`. -/
theorem choose_three_mul_mul_four_pow_le (h : ℕ) : (3 * h).choose h * 4 ^ h ≤ 27 ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hstep :
        (3 * (h + 1)).choose (h + 1) * ((h + 1) * (2 * h + 2) * (2 * h + 1)) =
          (3 * h).choose h * ((3 * h + 3) * (3 * h + 2) * (3 * h + 1)) := by
      have hfac1 :
          (3 * (h + 1)).choose (h + 1) * Nat.factorial (h + 1) * Nat.factorial (2 * h + 2) =
            Nat.factorial (3 * (h + 1)) := by
        simpa [show 3 * (h + 1) - (h + 1) = 2 * h + 2 by omega] using
          Nat.choose_mul_factorial_mul_factorial (n := 3 * (h + 1)) (k := h + 1) (by omega)
      have hfac2 :
          (3 * h).choose h * Nat.factorial h * Nat.factorial (2 * h) =
            Nat.factorial (3 * h) := by
        simpa [show 3 * h - h = 2 * h by omega] using
          Nat.choose_mul_factorial_mul_factorial (n := 3 * h) (k := h) (by omega)
      have hLHS :
          (3 * (h + 1)).choose (h + 1) * ((h + 1) * (2 * h + 2) * (2 * h + 1)) *
            (Nat.factorial h * Nat.factorial (2 * h)) = Nat.factorial (3 * (h + 1)) := by
        calc
          (3 * (h + 1)).choose (h + 1) * ((h + 1) * (2 * h + 2) * (2 * h + 1)) *
              (Nat.factorial h * Nat.factorial (2 * h))
              = (3 * (h + 1)).choose (h + 1) * ((h + 1) * Nat.factorial h) *
                  ((2 * h + 2) * ((2 * h + 1) * Nat.factorial (2 * h))) := by ring
          _ = (3 * (h + 1)).choose (h + 1) * Nat.factorial (h + 1) *
                Nat.factorial (2 * h + 2) := by
                rw [← Nat.factorial_succ h, ← Nat.factorial_succ (2 * h),
                  ← Nat.factorial_succ (2 * h + 1)]
          _ = Nat.factorial (3 * (h + 1)) := hfac1
      have hRHS :
          (3 * h).choose h * ((3 * h + 3) * (3 * h + 2) * (3 * h + 1)) *
            (Nat.factorial h * Nat.factorial (2 * h)) = Nat.factorial (3 * (h + 1)) := by
        calc
          (3 * h).choose h * ((3 * h + 3) * (3 * h + 2) * (3 * h + 1)) *
              (Nat.factorial h * Nat.factorial (2 * h))
              = (3 * h + 3) * ((3 * h + 2) * ((3 * h + 1) *
                  ((3 * h).choose h * Nat.factorial h * Nat.factorial (2 * h)))) := by ring
          _ = (3 * h + 3) * ((3 * h + 2) * ((3 * h + 1) * Nat.factorial (3 * h))) := by
                rw [hfac2]
          _ = Nat.factorial (3 * (h + 1)) := by
                rw [← Nat.factorial_succ (3 * h), ← Nat.factorial_succ (3 * h + 1),
                  ← Nat.factorial_succ (3 * h + 2), show 3 * h + 3 = 3 * (h + 1) by omega]
      have hpos : 0 < Nat.factorial h * Nat.factorial (2 * h) :=
        Nat.mul_pos (Nat.factorial_pos h) (Nat.factorial_pos (2 * h))
      exact Nat.mul_right_cancel hpos (hLHS.trans hRHS.symm)
    have hden : 0 < (h + 1) * (2 * h + 2) * (2 * h + 1) := by positivity
    have hpoly :
        4 * ((3 * h + 3) * (3 * h + 2) * (3 * h + 1)) ≤
          27 * ((h + 1) * (2 * h + 2) * (2 * h + 1)) := by
      have hcmp :
          4 * ((3 * h + 3) * (3 * h + 2) * (3 * h + 1)) + (54 * h ^ 2 + 84 * h + 30) =
            27 * ((h + 1) * (2 * h + 2) * (2 * h + 1)) := by ring
      omega
    have hmul :
        (3 * (h + 1)).choose (h + 1) * 4 ^ (h + 1) *
            ((h + 1) * (2 * h + 2) * (2 * h + 1)) ≤
          27 ^ (h + 1) * ((h + 1) * (2 * h + 2) * (2 * h + 1)) := by
      calc
        (3 * (h + 1)).choose (h + 1) * 4 ^ (h + 1) *
            ((h + 1) * (2 * h + 2) * (2 * h + 1))
            = (3 * (h + 1)).choose (h + 1) * ((h + 1) * (2 * h + 2) * (2 * h + 1)) *
                (4 ^ h * 4) := by rw [pow_succ]; ring
        _ = ((3 * h).choose h * 4 ^ h) *
              (4 * ((3 * h + 3) * (3 * h + 2) * (3 * h + 1))) := by
              rw [hstep]; ring
        _ ≤ 27 ^ h * (27 * ((h + 1) * (2 * h + 2) * (2 * h + 1))) :=
              Nat.mul_le_mul ih hpoly
        _ = 27 ^ (h + 1) * ((h + 1) * (2 * h + 2) * (2 * h + 1)) := by
              rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right hmul hden

private lemma choose_three_mul_sub_one_le {h : ℕ} (hh : 1 ≤ h) :
    (3 * h - 1).choose (h - 1) ≤ (3 * h).choose h ∧
    (3 * h - 1).choose (2 * h) ≤ (3 * h).choose h ∧
    (3 * h - 1).choose h ≤ (3 * h).choose h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have h1 : (3 * (k + 1) - 1).choose (k + 1 - 1) + (3 * (k + 1) - 1).choose (k + 1) =
      (3 * (k + 1)).choose (k + 1) := by
    rw [show k + 1 - 1 = k by omega, show 3 * (k + 1) - 1 = 3 * k + 2 by omega,
      show 3 * (k + 1) = (3 * k + 2) + 1 by omega, Nat.choose_succ_succ' (3 * k + 2) k]
  have hsymm : (3 * (k + 1) - 1).choose (2 * (k + 1)) =
      (3 * (k + 1) - 1).choose (k + 1 - 1) := by
    have h := Nat.choose_symm (by omega : 2 * (k + 1) ≤ 3 * (k + 1) - 1)
    rw [show 3 * (k + 1) - 1 - 2 * (k + 1) = k + 1 - 1 by omega] at h
    exact h.symm
  omega

private lemma choose_three_mul_le_div_pow (h : ℕ) :
    ((3 * h).choose h : ℝ) ≤ (27 / 4 : ℝ) ^ h := by
  have hnat : ((3 * h).choose h : ℝ) * (4 : ℝ) ^ h ≤ (27 : ℝ) ^ h := by
    exact_mod_cast choose_three_mul_mul_four_pow_le h
  have hpos : (0 : ℝ) < (4 : ℝ) ^ h := by positivity
  rw [div_pow, le_div_iff₀ hpos]
  exact hnat

/-- Upper bound for the first term of `phiBound h (7 / 20)` when `1 ≤ h`. -/
theorem phiBound_term1_le {h : ℕ} (hh : 1 ≤ h) :
    ((3 * h - 1).choose (h - 1) : ℝ) * (7 / 20 : ℝ) ^ (2 * h) ≤ (1323 / 1600 : ℝ) ^ h := by
  have hc : ((3 * h - 1).choose (h - 1) : ℝ) ≤ (27 / 4 : ℝ) ^ h :=
    (Nat.cast_le.mpr (choose_three_mul_sub_one_le hh).1).trans
      (choose_three_mul_le_div_pow h)
  have hpow : (7 / 20 : ℝ) ^ (2 * h) = (49 / 400 : ℝ) ^ h := by
    rw [pow_mul]
    norm_num
  calc
    ((3 * h - 1).choose (h - 1) : ℝ) * (7 / 20 : ℝ) ^ (2 * h)
        ≤ (27 / 4 : ℝ) ^ h * (49 / 400 : ℝ) ^ h := by
          rw [hpow]
          gcongr
    _ = (1323 / 1600 : ℝ) ^ h := by
          rw [← mul_pow]
          norm_num

private lemma four_pow_div_le_choose_pred {h : ℕ} (hh : 1 ≤ h) :
    (4 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1)) ≤ ((2 * h - 1).choose (h - 1) : ℝ) := by
  have hnat : 4 ^ h ≤ (2 * h + 1) * 2 * (2 * h - 1).choose (h - 1) := by
    have h4 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom h
    rw [Nat.centralBinom_eq_two_mul_choose, choose_two_mul_eq_two_mul_choose_pred hh] at h4
    linarith
  have hreal : (4 : ℝ) ^ h ≤ (2 * (2 * (h : ℝ) + 1)) * ((2 * h - 1).choose (h - 1) : ℝ) := by
    exact_mod_cast (by linarith : 4 ^ h ≤ (2 * (2 * h + 1)) * (2 * h - 1).choose (h - 1))
  have hden : 0 < 2 * (2 * (h : ℝ) + 1) := by positivity
  exact (div_le_iff₀ hden).mpr (by linarith)

/-- Upper bound for the second term of `phiBound h (7 / 20)` when `1 ≤ h`. -/
theorem phiBound_term2_le {h : ℕ} (hh : 1 ≤ h) :
    ((3 * h - 1).choose (2 * h) : ℝ) * (1 - (7 / 20 : ℝ) ^ 2) ^ ((2 * h).choose h / 2) ≤
      (27 / 4 : ℝ) ^ h * Real.exp (-(49 / 400 : ℝ) * ((4 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1)))) := by
  have hc : ((3 * h - 1).choose (2 * h) : ℝ) ≤ (27 / 4 : ℝ) ^ h :=
    (Nat.cast_le.mpr (choose_three_mul_sub_one_le hh).2.1).trans
      (choose_three_mul_le_div_pow h)
  have hexp_arg :
      (49 / 400 : ℝ) * ((4 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1))) ≤
        (((2 * h).choose h / 2 : ℕ) : ℝ) * (7 / 20 : ℝ) ^ 2 := by
    rw [choose_two_mul_div_two hh]
    have h4 := four_pow_div_le_choose_pred hh
    nlinarith
  have hpow :
      (1 - (7 / 20 : ℝ) ^ 2) ^ ((2 * h).choose h / 2) ≤
        Real.exp (-(49 / 400 : ℝ) * ((4 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1)))) := by
    refine (one_sub_pow_le_exp_neg_mul (by norm_num) _).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul hc hpow (pow_nonneg (by norm_num) _) (by positivity)

/-- Upper bound for the third term of `phiBound h (7 / 20)` when `1 ≤ h`. -/
theorem phiBound_term3_le {h : ℕ} (hh : 1 ≤ h) :
    ((3 * h - 1).choose h : ℝ) * (1 - (7 / 20 : ℝ) ^ h) ^ ((2 * h - 1).choose (h - 1)) ≤
      (27 / 4 : ℝ) ^ h * Real.exp (-((7 / 5 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1)))) := by
  have hc : ((3 * h - 1).choose h : ℝ) ≤ (27 / 4 : ℝ) ^ h :=
    (Nat.cast_le.mpr (choose_three_mul_sub_one_le hh).2.2).trans
      (choose_three_mul_le_div_pow h)
  have hqpow_nonneg : 0 ≤ (7 / 20 : ℝ) ^ h := by positivity
  have hqpow_le1 : (7 / 20 : ℝ) ^ h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hexp_arg :
      (7 / 5 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1)) ≤
        ((2 * h - 1).choose (h - 1) : ℝ) * (7 / 20 : ℝ) ^ h := by
    have h75 : (7 / 5 : ℝ) ^ h = (4 : ℝ) ^ h * (7 / 20 : ℝ) ^ h := by
      rw [← mul_pow]
      norm_num
    rw [h75, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (four_pow_div_le_choose_pred hh) hqpow_nonneg
  have hpow :
      (1 - (7 / 20 : ℝ) ^ h) ^ ((2 * h - 1).choose (h - 1)) ≤
        Real.exp (-((7 / 5 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1)))) := by
    refine (one_sub_pow_le_exp_neg_mul hqpow_le1 _).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul hc hpow (pow_nonneg (sub_nonneg.mpr hqpow_le1) _) (by positivity)

private noncomputable def expArg2 (h : ℕ) : ℝ :=
  (49 / 400 : ℝ) * ((4 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1)))

private noncomputable def expArg3 (h : ℕ) : ℝ :=
  (7 / 5 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1))

private lemma expArg2_step {h : ℕ} (hh : 1 ≤ h) : 2 * expArg2 h ≤ expArg2 (h + 1) := by
  dsimp only [expArg2]
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hd1 : 0 < 2 * (2 * (h : ℝ) + 1) := by positivity
  have hpow : (4 : ℝ) ^ (h + 1) = 4 * (4 : ℝ) ^ h := by rw [pow_succ']
  have hcast : ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by push_cast; rfl
  rw [hpow, hcast]
  have hrat : 2 / (2 * (2 * (h : ℝ) + 1)) ≤ 4 / (2 * (2 * ((h : ℝ) + 1) + 1)) := by
    rw [div_le_div_iff₀ hd1 (by positivity)]
    nlinarith
  have h4pos : 0 ≤ (49 / 400 : ℝ) * (4 : ℝ) ^ h := by positivity
  calc
    2 * ((49 / 400 : ℝ) * ((4 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1))))
        = ((49 / 400 : ℝ) * (4 : ℝ) ^ h) * (2 / (2 * (2 * (h : ℝ) + 1))) := by ring
    _ ≤ ((49 / 400 : ℝ) * (4 : ℝ) ^ h) * (4 / (2 * (2 * ((h : ℝ) + 1) + 1))) :=
        mul_le_mul_of_nonneg_left hrat h4pos
    _ = (49 / 400 : ℝ) * (4 * (4 : ℝ) ^ h / (2 * (2 * ((h : ℝ) + 1) + 1))) := by ring

private lemma expArg2_ge_two {h : ℕ} (hh : 31 ≤ h) : 2 ≤ expArg2 h := by
  induction h, hh using Nat.le_induction with
  | base =>
    dsimp only [expArg2]
    norm_num
  | succ k hk ih =>
    have hstep := expArg2_step (by omega : 1 ≤ k)
    linarith

private lemma expArg2_diff_ge_two {h : ℕ} (hh : 31 ≤ h) :
    2 ≤ expArg2 (h + 1) - expArg2 h := by
  have hstep := expArg2_step (by omega : 1 ≤ h)
  have hge := expArg2_ge_two hh
  linarith

private lemma expArg3_step {h : ℕ} (hh : 20 ≤ h) :
    (4 / 3 : ℝ) * expArg3 h ≤ expArg3 (h + 1) := by
  dsimp only [expArg3]
  have hh20 : (20 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hd1 : 0 < 2 * (2 * (h : ℝ) + 1) := by positivity
  have hpow : (7 / 5 : ℝ) ^ (h + 1) = (7 / 5 : ℝ) * (7 / 5 : ℝ) ^ h := by rw [pow_succ']
  have hcast : ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by push_cast; rfl
  rw [hpow, hcast]
  have hrat :
      (4 / 3 : ℝ) / (2 * (2 * (h : ℝ) + 1)) ≤
        (7 / 5 : ℝ) / (2 * (2 * ((h : ℝ) + 1) + 1)) := by
    rw [div_le_div_iff₀ hd1 (by positivity)]
    nlinarith
  have h75pos : 0 ≤ (7 / 5 : ℝ) ^ h := by positivity
  calc
    (4 / 3 : ℝ) * ((7 / 5 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1)))
        = (7 / 5 : ℝ) ^ h * ((4 / 3 : ℝ) / (2 * (2 * (h : ℝ) + 1))) := by ring
    _ ≤ (7 / 5 : ℝ) ^ h * ((7 / 5 : ℝ) / (2 * (2 * ((h : ℝ) + 1) + 1))) :=
        mul_le_mul_of_nonneg_left hrat h75pos
    _ = (7 / 5 : ℝ) * (7 / 5 : ℝ) ^ h / (2 * (2 * ((h : ℝ) + 1) + 1)) := by ring

private lemma expArg3_ge_six {h : ℕ} (hh : 31 ≤ h) : 6 ≤ expArg3 h := by
  induction h, hh using Nat.le_induction with
  | base =>
    dsimp only [expArg3]
    norm_num
  | succ k hk ih =>
    have hstep := expArg3_step (by omega : 20 ≤ k)
    linarith

private lemma expArg3_diff_ge_two {h : ℕ} (hh : 31 ≤ h) :
    2 ≤ expArg3 (h + 1) - expArg3 h := by
  have hstep := expArg3_step (by omega : 20 ≤ h)
  have hge := expArg3_ge_six hh
  linarith

private lemma exp_two_ge_twentySeven_div_four : (27 / 4 : ℝ) ≤ Real.exp 2 := by
  have hexp1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  calc
    (27 / 4 : ℝ) ≤ (27 / 10 : ℝ) ^ 2 := by norm_num
    _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hexp1 2
    _ = Real.exp ((2 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 2).symm
    _ = Real.exp 2 := by norm_num

private lemma bound_step_le {u : ℕ → ℝ} {h : ℕ} (hdiff : 2 ≤ u (h + 1) - u h) :
    (27 / 4 : ℝ) ^ (h + 1) * Real.exp (-u (h + 1)) ≤
      (27 / 4 : ℝ) ^ h * Real.exp (-u h) := by
  have hexp_diff : Real.exp (-u (h + 1)) = Real.exp (-(u (h + 1) - u h)) * Real.exp (-u h) := by
    rw [← Real.exp_add]
    ring_nf
  have hle_exp2 : (27 / 4 : ℝ) * Real.exp (-(u (h + 1) - u h)) ≤ 1 := by
    calc
      (27 / 4 : ℝ) * Real.exp (-(u (h + 1) - u h))
          ≤ Real.exp 2 * Real.exp (-2) :=
            mul_le_mul exp_two_ge_twentySeven_div_four
              (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (2 + (-2)) := (Real.exp_add 2 (-2)).symm
      _ = 1 := by simp
  calc
    (27 / 4 : ℝ) ^ (h + 1) * Real.exp (-u (h + 1))
        = ((27 / 4 : ℝ) * Real.exp (-(u (h + 1) - u h))) *
            ((27 / 4 : ℝ) ^ h * Real.exp (-u h)) := by
          rw [pow_succ', hexp_diff]
          ring
    _ ≤ 1 * ((27 / 4 : ℝ) ^ h * Real.exp (-u h)) :=
        mul_le_mul_of_nonneg_right hle_exp2 (by positivity)
    _ = (27 / 4 : ℝ) ^ h * Real.exp (-u h) := one_mul _

private lemma bound2_le_at_31 {h : ℕ} (hh : 31 ≤ h) :
    (27 / 4 : ℝ) ^ h * Real.exp (-expArg2 h) ≤
      (27 / 4 : ℝ) ^ 31 * Real.exp (-expArg2 31) := by
  induction h, hh using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (bound_step_le (expArg2_diff_ge_two hk)).trans ih

private lemma bound3_le_at_31 {h : ℕ} (hh : 31 ≤ h) :
    (27 / 4 : ℝ) ^ h * Real.exp (-expArg3 h) ≤
      (27 / 4 : ℝ) ^ 31 * Real.exp (-expArg3 31) := by
  induction h, hh using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (bound_step_le (expArg3_diff_ge_two hk)).trans ih

/-- Analytic estimate showing `phiBound h (7 / 20) < 1` for every `h ≥ 31`. -/
theorem phiBound_lt_one_of_thirty_one_le {h : ℕ} (hh : 31 ≤ h) :
    phiBound h (7 / 20) < 1 := by
  have hh1 : 1 ≤ h := by omega
  have h1 : ((3 * h - 1).choose (h - 1) : ℝ) * (7 / 20 : ℝ) ^ (2 * h) ≤
      (1323 / 1600 : ℝ) ^ 31 :=
    (phiBound_term1_le hh1).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hh)
  have h2_31 :
      (27 / 4 : ℝ) ^ 31 * Real.exp (-expArg2 31) ≤
        (27 / 4 : ℝ) ^ 31 * (10 / 27 : ℝ) ^ 65 := by
    refine mul_le_mul_of_nonneg_left (exp_neg_le_ten_div_twentySeven_pow ?_) (by positivity)
    dsimp only [expArg2]
    norm_num
  have h3_31 :
      (27 / 4 : ℝ) ^ 31 * Real.exp (-expArg3 31) ≤
        (27 / 4 : ℝ) ^ 31 * (10 / 27 : ℝ) ^ 65 := by
    refine mul_le_mul_of_nonneg_left (exp_neg_le_ten_div_twentySeven_pow ?_) (by positivity)
    dsimp only [expArg3]
    norm_num
  have h2 :
      ((3 * h - 1).choose (2 * h) : ℝ) * (1 - (7 / 20 : ℝ) ^ 2) ^ ((2 * h).choose h / 2) ≤
        (27 / 4 : ℝ) ^ 31 * (10 / 27 : ℝ) ^ 65 := by
    have ht2 := phiBound_term2_le hh1
    rw [show -(49 / 400 : ℝ) * ((4 : ℝ) ^ h / (2 * (2 * (h : ℝ) + 1))) = -expArg2 h by
      dsimp only [expArg2]
      ring] at ht2
    exact ht2.trans ((bound2_le_at_31 hh).trans h2_31)
  have h3 :
      ((3 * h - 1).choose h : ℝ) * (1 - (7 / 20 : ℝ) ^ h) ^ ((2 * h - 1).choose (h - 1)) ≤
        (27 / 4 : ℝ) ^ 31 * (10 / 27 : ℝ) ^ 65 := by
    have ht3 := phiBound_term3_le hh1
    change ((3 * h - 1).choose h : ℝ) * (1 - (7 / 20 : ℝ) ^ h) ^ ((2 * h - 1).choose (h - 1)) ≤
      (27 / 4 : ℝ) ^ h * Real.exp (-expArg3 h) at ht3
    exact ht3.trans ((bound3_le_at_31 hh).trans h3_31)
  have hnum :
      (1323 / 1600 : ℝ) ^ 31 + 2 * ((27 / 4 : ℝ) ^ 31 * (10 / 27 : ℝ) ^ 65) < 1 := by
    norm_num
  rw [phiBound_def]
  linarith

end AnalyticEstimate

section MainTheorem

/-- Existence of `(K1)`–`(K3)` families for all `h ≥ 9`: for every `h ≥ 9`, there exists an
`h`-uniform family `K` on `Fin (3 * h - 1)` satisfying `(K1)`, `(K2)`, and `(K3)`. -/
theorem exists_K_of_nine_le (h : ℕ) (hh : 9 ≤ h) :
    ∃ K : Finset (Finset (Fin (3 * h - 1))),
      K ⊆ (Finset.univ : Finset (Fin (3 * h - 1))).powersetCard h ∧
      PropertyK1 h K ∧ PropertyK2 h K ∧ PropertyK3 h K := by
  by_cases h30 : h ≤ 30
  · exact exists_K_of_nine_le_le_thirty hh h30
  · exact exists_K_of_phiBound_lt_one (by omega) (by norm_num) (by norm_num)
      (phiBound_lt_one_of_thirty_one_le (by omega))

/-- For every `h ≥ 9` and every finite type `V` of cardinality `3 * h - 1`, there exists an
`h`-uniform family `K ⊆ (Finset.univ : Finset V).powersetCard h` satisfying `(K1)`, `(K2)`, and
`(K3)`. -/
theorem exists_K_of_nine_le_of_card {V : Type*} [Fintype V] [DecidableEq V] {h : ℕ}
    (hh : 9 ≤ h) (hcard : Fintype.card V = 3 * h - 1) :
    ∃ K : Finset (Finset V),
      K ⊆ (Finset.univ : Finset V).powersetCard h ∧
      PropertyK1 h K ∧ PropertyK2 h K ∧ PropertyK3 h K :=
  exists_K_of_fin hcard (exists_K_of_nine_le h hh)

end MainTheorem

end Papers.arxiv_2604_24412

end
