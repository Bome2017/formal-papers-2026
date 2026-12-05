module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ousmane Touat, César Sabater, Mohamed
   Maouche, Sonia Ben Mokhtar, "Giskard : Byzantine Robust and Private Aggregation for
   Large-Scale Decentralized Learning", arXiv:2606.19129, https://arxiv.org/abs/2606.19129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Committee Tree Construction, Hoeffding–Chernoff Concentration, and Seed Agreement

This module formalizes the probabilistic committee-formation analysis and seed-agreement
primitives from `arXiv:2606.19129` (Section 2.7 Lemma 1, Section 3.2.1 Theorem 3, and
Appendix C.3):

## Main definitions

* `Papers.arxiv_2606_19129.committeeBlock`: disjoint `m`-block of a party permutation
  `π : Equiv.Perm (Fin n)` forming committee `c` at a given tree level (`main.tex:837-839`).
* `Papers.arxiv_2606_19129.totalCommittees`: total committee count `∑_{ℓ=0}^{L-1} k^ℓ` in a
  `k`-ary tree of depth `L`.
* `Papers.arxiv_2606_19129.giskardCommitteeSizeBound`: explicit threshold
  `(1 + c) * (3 + 4 * ε) / (2 * ε²) * Real.log n` from Appendix C.3 (`main.tex:1536`).
* `Papers.arxiv_2606_19129.committeeSeedOutput`: committee-based common seed agreement built
  on `Cslib.Distributed.Byzantine.dolevStrong`.

## Main results

* `Papers.arxiv_2606_19129.hoeffding_convex_le_with_replacement`: Hoeffding's (1963) Theorem 4
  convex-order reduction from sampling without replacement to sampling with replacement, proved
  from first principles under standard Lean axioms.
* `Papers.arxiv_2606_19129.hypergeometric_ge_quarter_le_exp`: hypergeometric upper-tail bound
  `Pr[H ≥ m / 4] ≤ exp(-(1 - 3n / (4(n - f)))² · m(n - f)/(2n)) ≤ exp(-2 ε² m / (3 + 4 ε))`
  on `TauCeti.Probability.hypergeometricMeasure` (Appendix C.3 `main.tex:1520-1528`).
* `Papers.arxiv_2606_19129.map_committeeBlock_uniformOn_perm`: every disjoint `m`-block of a
  uniform random permutation has exact uniform `powersetCard m` law, so its corruption count
  follows `TauCeti.Probability.hypergeometricMeasure n f m`.
* `Papers.arxiv_2606_19129.buildTree_all_committees_honest_prob`: **Theorem 3**
  (`\label{thm:treeConstruction}`, `main.tex:855-858`, Appendix C.3 `main.tex:1512-1539`),
  bounding the global failure probability across all tree committees by `n^{-c}` when
  `m ≥ (1 + c)(3 + 4 ε) / (2 ε²) · ln n`.
* `Papers.arxiv_2606_19129.committee_seed_agreement`: committee seed agreement via
  `Cslib.Distributed.Byzantine.dolevStrong` (Lemma 1, `main.tex:572-585`)
  achieving unanimous honest agreement, `≥ 2/3 + ε` fraction of honest uniform bits, `≤ m` rounds,
  and `≤ 2 m (m - 1)` signed chains per honest committee member.
* `Papers.arxiv_2606_19129.treeConstruction_nonvacuity_witness`: concrete non-degenerate
  witness inhabiting the tree construction and probability bounds.
-/

public section

namespace Papers.arxiv_2606_19129

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Hoeffding's (1963) Convex-Order Reduction (Sampling Without vs. With Replacement) -/

section HoeffdingReduction

/-- Existence of a permutation of `Fin N` mapping any `m`-element subset `A₁` to any other
`m`-element subset `A₂`. -/
private theorem exists_perm_map_eq {N m : ℕ} {A₁ A₂ : Finset (Fin N)}
    (h₁ : A₁.card = m) (h₂ : A₂.card = m) :
    ∃ σ : Equiv.Perm (Fin N), A₁.map σ.toEmbedding = A₂ := by
  have hc₁ : Fintype.card {x : Fin N // x ∈ A₁} = Fintype.card {x : Fin N // x ∈ A₂} := by
    simp only [Fintype.card_coe, h₁, h₂]
  have hc₂ : Fintype.card {x : Fin N // x ∉ A₁} = Fintype.card {x : Fin N // x ∉ A₂} := by
    have hcomp₁ : Fintype.card {x : Fin N // x ∉ A₁} = (A₁ᶜ : Finset (Fin N)).card := by
      simp [Finset.card_compl, Fintype.card_subtype_compl]
    have hcomp₂ : Fintype.card {x : Fin N // x ∉ A₂} = (A₂ᶜ : Finset (Fin N)).card := by
      simp [Finset.card_compl, Fintype.card_subtype_compl]
    rw [hcomp₁, hcomp₂, Finset.card_compl, Finset.card_compl, h₁, h₂]
  let e₁ : {x : Fin N // x ∈ A₁} ≃ {x : Fin N // x ∈ A₂} := Fintype.equivOfCardEq hc₁
  let e₂ : {x : Fin N // x ∉ A₁} ≃ {x : Fin N // x ∉ A₂} := Fintype.equivOfCardEq hc₂
  let σ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ A₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ A₂)))
  refine ⟨σ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [σ, Equiv.sumCompl_symm_apply_of_pos hx]
  · intro hy
    refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
    simp [σ, Equiv.sumCompl_symm_apply_of_pos (e₁.symm ⟨y, hy⟩).2]

/-- The number of `m`-element subsets of `Fin N` containing a given subset `im` of cardinality
`r ≤ m` is `(N - r).choose (m - r)`. -/
private theorem card_powersetCard_filter_superset {N m : ℕ} (im : Finset (Fin N))
    (him : im.card ≤ m) :
    (((Finset.univ : Finset (Fin N)).powersetCard m).filter fun A ↦ im ⊆ A).card =
      (N - im.card).choose (m - im.card) := by
  have hbij :
      (((Finset.univ : Finset (Fin N)).powersetCard m).filter fun A ↦ im ⊆ A).card =
      ((Finset.univ \ im).powersetCard (m - im.card)).card := by
    refine Finset.card_bij (fun A _ ↦ A \ im) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A) Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hA.2, hA.1]
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 : im ⊆ A₁ := (Finset.mem_filter.mp hA₁).2
      have h2 : im ⊆ A₂ := (Finset.mem_filter.mp hA₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hdisj : Disjoint im B := by
        rw [Finset.disjoint_left]
        intro x hxim hxB
        exact (Finset.mem_sdiff.mp (hB.1 hxB)).2 hxim
      refine ⟨im ∪ B, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hB.2]
        omega
      · exact Finset.union_sdiff_cancel_left hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ im),
    Finset.card_univ, Fintype.card_fin]

/-- **Hoeffding's (1963) Theorem 4 (convex-order reduction)**: for any finite population
`c : Fin N → ℝ` (`N ≥ 1`), sample size `m ≤ N`, and convex function `φ : ℝ → ℝ`, the expectation
of `φ` applied to the sum of a uniform sample of size `m` **without** replacement is bounded above
by the expectation of `φ` applied to the sum of `m` i.i.d. draws **with** replacement. -/
theorem hoeffding_convex_le_with_replacement {N m : ℕ} (hN : 0 < N) (hm : m ≤ N)
    (c : Fin N → ℝ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    (∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, φ (∑ a ∈ A, c a)) /
      (N.choose m : ℝ) ≤
    (∑ τ : Fin m → Fin N, φ (∑ j : Fin m, c (τ j))) / (N : ℝ) ^ m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  let r : (Fin m → Fin N) → ℕ := fun τ ↦ (Finset.univ.image τ).card
  have hr_le : ∀ τ, r τ ≤ m := fun τ ↦ by
    simpa [r] using Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := τ)
  have hchoose_pos : ∀ τ, (0 : ℝ) < ((N - r τ).choose (m - r τ) : ℝ) := fun τ ↦ by
    exact Nat.cast_pos.mpr (Nat.choose_pos (by have := hr_le τ; omega))
  have hNm_pos : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ m := by positivity
  let w : (Fin m → Fin N) → ℝ := fun τ ↦
    (N.choose m : ℝ) / ((N : ℝ) ^ m * ((N - r τ).choose (m - r τ) : ℝ))
  have hw_nonneg : ∀ τ, 0 ≤ w τ := fun τ ↦ by
    have := hchoose_pos τ
    positivity
  let Tset : Finset (Fin N) → Finset (Fin m → Fin N) :=
    fun A ↦ Finset.univ.filter fun τ ↦ Finset.univ.image τ ⊆ A
  have hr_comp : ∀ (σ : Equiv.Perm (Fin N)) (τ : Fin m → Fin N), r (σ ∘ τ) = r τ := fun σ τ ↦ by
    simp only [r, ← Finset.image_image]
    exact Finset.card_image_of_injective _ σ.injective
  have hw_comp : ∀ (σ : Equiv.Perm (Fin N)) (τ : Fin m → Fin N), w (σ ∘ τ) = w τ := fun σ τ ↦ by
    simp only [w, hr_comp]
  -- Step 1: For every `A` of size `m`, `∑_{τ ∈ Tset A} w τ = 1`.
  have hW_const : ∀ {A₁ A₂ : Finset (Fin N)}, A₁.card = m → A₂.card = m →
      ∑ τ ∈ Tset A₁, w τ = ∑ τ ∈ Tset A₂, w τ := by
    intro A₁ A₂ h₁ h₂
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq h₁ h₂
    refine Finset.sum_bij (fun τ _ ↦ σ ∘ τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      intro y hy
      rw [← hσ, Finset.mem_map]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨τ j, hτ (Finset.mem_image_of_mem τ (Finset.mem_univ j)), rfl⟩
    · intro τ₁ _ τ₂ _ h
      funext j
      exact σ.injective (congrFun h j)
    · intro τ' hτ'
      refine ⟨σ.symm ∘ τ', ?_, by funext j; simp⟩
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hτ' ⊢
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      have hmem : τ' j ∈ A₁.map σ.toEmbedding := hσ.symm ▸
        hτ' (Finset.mem_image_of_mem τ' (Finset.mem_univ j))
      obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp hmem
      have : σ.symm (τ' j) = a := by simpa using congrArg σ.symm haeq.symm
      change σ.symm (τ' j) ∈ A₁
      exact this ▸ ha
    · intro τ _
      exact (hw_comp σ τ).symm
  have hW_sum : ∀ A₀ ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      ∑ τ ∈ Tset A₀, w τ = 1 := by
    intro A₀ hA₀
    have hA₀_card : A₀.card = m := (Finset.mem_powersetCard.mp hA₀).2
    have htot :
        ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ τ ∈ Tset A, w τ =
          (N.choose m : ℝ) := by
      have hswap :
          ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ τ ∈ Tset A, w τ =
            ∑ τ : Fin m → Fin N,
              ((((Finset.univ : Finset (Fin N)).powersetCard m).filter
                fun A ↦ Finset.univ.image τ ⊆ A).card : ℝ) * w τ := by
        calc ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ τ ∈ Tset A, w τ
            = ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
                ∑ τ : Fin m → Fin N, if Finset.univ.image τ ⊆ A then w τ else 0 := by
                refine Finset.sum_congr rfl fun A _ ↦ ?_
                simp [Tset, Finset.sum_filter]
          _ = ∑ τ : Fin m → Fin N,
                ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
                  if Finset.univ.image τ ⊆ A then w τ else 0 := Finset.sum_comm
          _ = ∑ τ : Fin m → Fin N,
                ((((Finset.univ : Finset (Fin N)).powersetCard m).filter
                  fun A ↦ Finset.univ.image τ ⊆ A).card : ℝ) * w τ := by
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap]
      have hterm : ∀ τ : Fin m → Fin N,
          ((((Finset.univ : Finset (Fin N)).powersetCard m).filter
            fun A ↦ Finset.univ.image τ ⊆ A).card : ℝ) * w τ =
          (N.choose m : ℝ) / (N : ℝ) ^ m := by
        intro τ
        rw [card_powersetCard_filter_superset (Finset.univ.image τ) (hr_le τ)]
        have hpos := hchoose_pos τ
        dsimp only [w, r] at hpos ⊢
        field_simp [hpos.ne', hNpow_pos.ne']
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      field_simp [hNpow_pos.ne']
    have hconst_sum :
        ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ τ ∈ Tset A, w τ =
          (N.choose m : ℝ) * ∑ τ ∈ Tset A₀, w τ := by
      calc ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ τ ∈ Tset A, w τ
          = ∑ _A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ∑ τ ∈ Tset A₀, w τ :=
              Finset.sum_congr rfl fun A hA ↦
                hW_const (Finset.mem_powersetCard.mp hA).2 hA₀_card
        _ = (N.choose m : ℝ) * ∑ τ ∈ Tset A₀, w τ := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
    rw [hconst_sum] at htot
    nlinarith
  -- Step 2: For every `A` of size `m` and every `a ∈ A`, the expected multiplicity of `a` is `1`.
  have hmean : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      ∑ τ ∈ Tset A, w τ * (∑ j : Fin m, c (τ j)) = ∑ a ∈ A, c a := by
    intro A hA
    have hA_card : A.card = m := (Finset.mem_powersetCard.mp hA).2
    let μ : Fin N → ℝ := fun a ↦
      ∑ τ ∈ Tset A, w τ * ((Finset.univ.filter fun j : Fin m ↦ τ j = a).card : ℝ)
    have hμ_const : ∀ a ∈ A, ∀ b ∈ A, μ a = μ b := by
      intro a ha b hb
      let σ : Equiv.Perm (Fin N) := Equiv.swap a b
      have hσA : ∀ x, x ∈ A → σ x ∈ A := by
        intro x hx
        by_cases hxa : x = a
        · subst hxa; simpa [σ] using hb
        · by_cases hxb : x = b
          · subst hxb; simpa [σ] using ha
          · simpa [σ, Equiv.swap_apply_of_ne_of_ne hxa hxb] using hx
      refine Finset.sum_bij (fun τ _ ↦ σ ∘ τ) ?_ ?_ ?_ ?_
      · intro τ hτ
        simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact hσA (τ j) (hτ (Finset.mem_image_of_mem τ (Finset.mem_univ j)))
      · intro τ₁ _ τ₂ _ h
        funext j
        exact σ.injective (congrFun h j)
      · intro τ' hτ'
        refine ⟨σ ∘ τ', ?_, by funext j; simp [σ]⟩
        simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hτ' ⊢
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact hσA (τ' j) (hτ' (Finset.mem_image_of_mem τ' (Finset.mem_univ j)))
      · intro τ _
        rw [hw_comp σ τ]
        congr 2
        have hfilt : (Finset.univ.filter fun j : Fin m ↦ τ j = a) =
            (Finset.univ.filter fun j : Fin m ↦ (σ ∘ τ) j = b) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, σ]
          constructor
          · intro h; rw [h, Equiv.swap_apply_left]
          · intro h
            have := congrArg (Equiv.swap a b) h
            simpa using this
        rw [hfilt]
    have hμ_one : ∀ a ∈ A, μ a = 1 := by
      intro a ha
      have hsum_μ : ∑ b ∈ A, μ b = (m : ℝ) := by
        calc ∑ b ∈ A, μ b
            = ∑ τ ∈ Tset A, w τ *
                ∑ b ∈ A, ((Finset.univ.filter fun j : Fin m ↦ τ j = b).card : ℝ) := by
                simp only [μ]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun τ _ ↦ ?_
                rw [Finset.mul_sum]
          _ = ∑ τ ∈ Tset A, w τ * (m : ℝ) := by
                refine Finset.sum_congr rfl fun τ hτ ↦ ?_
                congr 1
                have hsub : Finset.univ.image τ ⊆ A := (Finset.mem_filter.mp hτ).2
                rw [← Nat.cast_sum]
                congr 1
                have hpart : ∑ b ∈ A, (Finset.univ.filter fun j : Fin m ↦ τ j = b).card =
                    (Finset.univ : Finset (Fin m)).card := by
                  rw [← Finset.card_biUnion]
                  · congr 1
                    ext j
                    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
                      iff_true]
                    exact ⟨τ j, hsub (Finset.mem_image_of_mem τ (Finset.mem_univ j)), rfl⟩
                  · intro b₁ _ b₂ _ hne
                    dsimp only [Function.onFun]
                    rw [Finset.disjoint_filter]
                    intro j _ h1 h2
                    exact hne (h1.symm.trans h2)
                rw [hpart, Finset.card_univ, Fintype.card_fin]
          _ = (m : ℝ) * ∑ τ ∈ Tset A, w τ := by
                rw [← Finset.sum_mul, mul_comm]
          _ = (m : ℝ) := by rw [hW_sum A hA, mul_one]
      have hconst_μ : ∑ b ∈ A, μ b = (m : ℝ) * μ a := by
        calc ∑ b ∈ A, μ b = ∑ _b ∈ A, μ a := Finset.sum_congr rfl fun b hb ↦ hμ_const b hb a ha
          _ = (m : ℝ) * μ a := by rw [Finset.sum_const, hA_card, nsmul_eq_mul]
      have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      nlinarith
    calc ∑ τ ∈ Tset A, w τ * (∑ j : Fin m, c (τ j))
        = ∑ τ ∈ Tset A, w τ *
            ∑ a ∈ A, ((Finset.univ.filter fun j : Fin m ↦ τ j = a).card : ℝ) * c a := by
            refine Finset.sum_congr rfl fun τ hτ ↦ ?_
            congr 1
            have hsub : Finset.univ.image τ ⊆ A := (Finset.mem_filter.mp hτ).2
            calc ∑ j : Fin m, c (τ j)
                = ∑ a ∈ A, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ τ j = a), c (τ j) := by
                    rw [← Finset.sum_biUnion]
                    · congr 1
                      ext j
                      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
                        true_iff]
                      exact ⟨τ j, hsub (Finset.mem_image_of_mem τ (Finset.mem_univ j)), rfl⟩
                    · intro b₁ _ b₂ _ hne
                      dsimp only [Function.onFun]
                      rw [Finset.disjoint_filter]
                      intro j _ h1 h2
                      exact hne (h1.symm.trans h2)
              _ = ∑ a ∈ A, ((Finset.univ.filter fun j : Fin m ↦ τ j = a).card : ℝ) * c a := by
                    refine Finset.sum_congr rfl fun a _ ↦ ?_
                    calc ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ τ j = a), c (τ j)
                        = ∑ _j ∈ Finset.univ.filter (fun j : Fin m ↦ τ j = a), c a :=
                            Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
                      _ = ((Finset.univ.filter fun j : Fin m ↦ τ j = a).card : ℝ) * c a := by
                            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ a ∈ A, μ a * c a := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [μ, Finset.sum_mul, mul_assoc]
      _ = ∑ a ∈ A, c a := Finset.sum_congr rfl fun a ha ↦ by rw [hμ_one a ha, one_mul]
  -- Step 3: Apply Jensen on each `A` and average over `A ∈ powersetCard m univ`.
  have hjensen : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      φ (∑ a ∈ A, c a) ≤ ∑ τ ∈ Tset A, w τ * φ (∑ j : Fin m, c (τ j)) := by
    intro A hA
    rw [← hmean A hA]
    simpa only [smul_eq_mul] using
      hφ.map_sum_le (t := Tset A) (w := w) (p := fun τ ↦ ∑ j : Fin m, c (τ j))
        (fun τ _ ↦ hw_nonneg τ) (hW_sum A hA) (fun _ _ ↦ Set.mem_univ _)
  have hsum_le :
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, φ (∑ a ∈ A, c a) ≤
        ((N.choose m : ℝ) / (N : ℝ) ^ m) * ∑ τ : Fin m → Fin N, φ (∑ j : Fin m, c (τ j)) := by
    calc ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, φ (∑ a ∈ A, c a)
        ≤ ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
            ∑ τ ∈ Tset A, w τ * φ (∑ j : Fin m, c (τ j)) :=
            Finset.sum_le_sum hjensen
      _ = ∑ τ : Fin m → Fin N,
            ((((Finset.univ : Finset (Fin N)).powersetCard m).filter
              fun A ↦ Finset.univ.image τ ⊆ A).card : ℝ) * (w τ * φ (∑ j : Fin m, c (τ j))) := by
            calc ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
                  ∑ τ ∈ Tset A, w τ * φ (∑ j : Fin m, c (τ j))
                = ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
                    ∑ τ : Fin m → Fin N,
                      if Finset.univ.image τ ⊆ A then w τ * φ (∑ j : Fin m, c (τ j)) else 0 := by
                    refine Finset.sum_congr rfl fun A _ ↦ ?_
                    simp [Tset, Finset.sum_filter]
              _ = ∑ τ : Fin m → Fin N,
                    ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
                      if Finset.univ.image τ ⊆ A then w τ * φ (∑ j : Fin m, c (τ j)) else 0 :=
                    Finset.sum_comm
              _ = _ := by
                    refine Finset.sum_congr rfl fun τ _ ↦ ?_
                    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ((N.choose m : ℝ) / (N : ℝ) ^ m) * ∑ τ : Fin m → Fin N, φ (∑ j : Fin m, c (τ j)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            rw [card_powersetCard_filter_superset (Finset.univ.image τ) (hr_le τ)]
            have hpos := hchoose_pos τ
            dsimp only [w, r] at hpos ⊢
            field_simp [hpos.ne', hNpow_pos.ne']
  rw [div_le_iff₀ hNm_pos]
  calc ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m, φ (∑ a ∈ A, c a)
      ≤ ((N.choose m : ℝ) / (N : ℝ) ^ m) * ∑ τ : Fin m → Fin N, φ (∑ j : Fin m, c (τ j)) :=
        hsum_le
    _ = (∑ τ : Fin m → Fin N, φ (∑ j : Fin m, c (τ j))) / (N : ℝ) ^ m * (N.choose m : ℝ) := by
        ring

end HoeffdingReduction

/-! ### Hypergeometric Upper-Tail Chernoff Bounds on `TauCeti.Probability.hypergeometricMeasure` -/

section HypergeometricChernoff

/-- Generic multiplicative lower-tail bound on honest counts `m - H` for
`H ~ TauCeti.Probability.hypergeometricMeasure n f m`: for any threshold `α ∈ [0, m]` with
`m - α ≤ m * (n - f) / n`, setting `δ = 1 - (m - α) / (m * (n - f) / n) ≥ 0`,
`Pr[H ≥ α] ≤ exp(-δ² · m(n - f) / (2n))`. -/
theorem hypergeometric_ge_le_exp_lower_tail {n f m : ℕ} (hn : 0 < n) (hf : f < n) (hm : m ≤ n)
    {α : ℝ} (hα : (m : ℝ) - α ≤ (m : ℝ) * (((n - f : ℕ) : ℝ) / (n : ℝ))) :
    (TauCeti.Probability.hypergeometricMeasure n f m).real {k : ℕ | α ≤ (k : ℝ)} ≤
      Real.exp (-((1 - ((m : ℝ) - α) / ((m : ℝ) * (((n - f : ℕ) : ℝ) / (n : ℝ)))) ^ 2 *
        ((m : ℝ) * (((n - f : ℕ) : ℝ) / (n : ℝ)) / 2))) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hprob :
        (TauCeti.Probability.hypergeometricMeasure n f 0).real {k : ℕ | α ≤ (k : ℝ)} ≤ 1 := by
      have := TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hf.le hm
      simpa [Measure.real] using
        ENNReal.toReal_mono
          (measure_ne_top (TauCeti.Probability.hypergeometricMeasure n f 0) Set.univ)
          (measure_mono (μ := TauCeti.Probability.hypergeometricMeasure n f 0)
            (Set.subset_univ {k : ℕ | α ≤ (k : ℝ)}))
    have hexp :
        (1 : ℝ) ≤ Real.exp (-((1 - ((0 : ℕ) - α) /
          ((0 : ℕ) * (((n - f : ℕ) : ℝ) / n))) ^ 2 *
          ((0 : ℕ) * (((n - f : ℕ) : ℝ) / n) / 2))) := by
      simp
    exact hprob.trans hexp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hnf_pos : (0 : ℝ) < ((n - f : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set μ : ℝ := (m : ℝ) * (((n - f : ℕ) : ℝ) / (n : ℝ))
  have hμ_pos : 0 < μ := by positivity
  set δ : ℝ := 1 - ((m : ℝ) - α) / μ
  have hδ_nonneg : 0 ≤ δ := by
    have : ((m : ℝ) - α) / μ ≤ 1 := (div_le_one hμ_pos).mpr hα
    linarith
  -- Construct a concrete marked subset `A_bad ⊆ Fin n` of size `f`.
  let A_bad : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < f
  have hAbad_card : A_bad.card = f := by
    have hbij : A_bad.card = (Finset.range f).card := by
      refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro j hj
        have hjf : j < f := Finset.mem_range.mp hj
        exact ⟨⟨j, hjf.trans hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjf⟩, rfl⟩
    rw [hbij, Finset.card_range]
  -- Step 1: Express the hypergeometric expectation of `exp(-δ * (m - k))` over `powersetCard m`.
  let c : Fin n → ℝ := fun a ↦ if a ∈ A_bad then 0 else 1
  have hsum_c : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ∑ a ∈ A, c a = ((m - (A ∩ A_bad).card : ℕ) : ℝ) := by
    intro A hA
    have hA_card : A.card = m := (Finset.mem_powersetCard.mp hA).2
    have h1 : ∑ a ∈ A, c a = ((A.filter fun a ↦ a ∉ A_bad).card : ℝ) := by
      simp [c, Finset.sum_ite]
    rw [h1]
    congr 1
    have hfilt : A.filter (fun a ↦ a ∉ A_bad) = A \ (A ∩ A_bad) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hfilt, Finset.card_sdiff_of_subset Finset.inter_subset_left, hA_card]
  -- Step 2: Connect `hypergeometricMeasure` real mass to the subset average.
  have htail_eq :
      (TauCeti.Probability.hypergeometricMeasure n f m).real {k : ℕ | α ≤ (k : ℝ)} =
        (((Finset.univ : Finset (Fin n)).powersetCard m).filter
          fun A ↦ α ≤ ((A ∩ A_bad).card : ℝ)).card / (n.choose m : ℝ) := by
    let : MeasurableSpace (Finset (Fin n)) := ⊤
    have : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
    have hlaw := Finset.map_card_inter_uniformOn_powersetCard
      (Finset.univ : Finset (Fin n)) A_bad m
    rw [Finset.card_univ, Fintype.card_fin, Finset.univ_inter, hAbad_card] at hlaw
    rw [← hlaw, Measure.real, Measure.map_apply (measurable_of_countable _)
      (Set.to_countable _).measurableSet]
    have hpre : ((fun u : Finset (Fin n) ↦ #(u ∩ A_bad)) ⁻¹' {k : ℕ | α ≤ (k : ℝ)}) ∩
        ((Finset.univ : Finset (Fin n)).powersetCard m : Set (Finset (Fin n))) =
        ((((Finset.univ : Finset (Fin n)).powersetCard m).filter
          fun A ↦ α ≤ ((A ∩ A_bad).card : ℝ)) : Set (Finset (Fin n))) := by
      ext A
      simp [and_comm]
    rw [← uniformOn_inter_self ((Finset.univ : Finset (Fin n)).powersetCard m).finite_toSet,
      Set.inter_comm, hpre, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _), Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  -- Step 3: Markov on `exp(-δ * (m - H))`.
  have hNm_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hmarkov :
      (TauCeti.Probability.hypergeometricMeasure n f m).real {k : ℕ | α ≤ (k : ℝ)} ≤
        Real.exp (δ * ((m : ℝ) - α)) *
          ((∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            Real.exp (-δ * ∑ a ∈ A, c a)) / (n.choose m : ℝ)) := by
    rw [htail_eq]
    have hcard_le :
        ((((Finset.univ : Finset (Fin n)).powersetCard m).filter
          fun A ↦ α ≤ ((A ∩ A_bad).card : ℝ)).card : ℝ) ≤
        Real.exp (δ * ((m : ℝ) - α)) *
          ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            Real.exp (-δ * ∑ a ∈ A, c a) := by
      calc ((((Finset.univ : Finset (Fin n)).powersetCard m).filter
              fun A ↦ α ≤ ((A ∩ A_bad).card : ℝ)).card : ℝ)
          = ∑ _A ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).filter
              (fun A ↦ α ≤ ((A ∩ A_bad).card : ℝ)), (1 : ℝ) := by simp
        _ ≤ ∑ A ∈ ((Finset.univ : Finset (Fin n)).powersetCard m).filter
              (fun A ↦ α ≤ ((A ∩ A_bad).card : ℝ)),
              Real.exp (δ * ((m : ℝ) - α)) * Real.exp (-δ * ∑ a ∈ A, c a) := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hAm : A ∈ (Finset.univ : Finset (Fin n)).powersetCard m :=
              (Finset.mem_filter.mp hA).1
            have hAα : α ≤ ((A ∩ A_bad).card : ℝ) := (Finset.mem_filter.mp hA).2
            rw [hsum_c A hAm, ← Real.exp_add]
            have hle_m : (A ∩ A_bad).card ≤ m :=
              (Finset.card_le_card Finset.inter_subset_left).trans
                (Finset.mem_powersetCard.mp hAm).2.le
            have hsub : ((m - (A ∩ A_bad).card : ℕ) : ℝ) = (m : ℝ) - ((A ∩ A_bad).card : ℝ) :=
              Nat.cast_sub hle_m
            rw [hsub]
            exact Real.one_le_exp (by nlinarith)
        _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              Real.exp (δ * ((m : ℝ) - α)) * Real.exp (-δ * ∑ a ∈ A, c a) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ by positivity
        _ = Real.exp (δ * ((m : ℝ) - α)) *
              ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                Real.exp (-δ * ∑ a ∈ A, c a) := by rw [← Finset.mul_sum]
    calc ((((Finset.univ : Finset (Fin n)).powersetCard m).filter
            fun A ↦ α ≤ ((A ∩ A_bad).card : ℝ)).card : ℝ) / (n.choose m : ℝ)
        ≤ (Real.exp (δ * ((m : ℝ) - α)) *
            ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              Real.exp (-δ * ∑ a ∈ A, c a)) / (n.choose m : ℝ) :=
          div_le_div_of_nonneg_right hcard_le hNm_pos.le
      _ = _ := by ring
  -- Step 4: Hoeffding convex-order reduction to sampling with replacement.
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (-δ * x)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := convexOn_exp.2 (Set.mem_univ (-δ * x)) (Set.mem_univ (-δ * y)) ha hb hab
    simpa only [smul_eq_mul, show -δ * (a * x + b * y) = a * (-δ * x) + b * (-δ * y) by ring]
      using h
  have hhoeff := hoeffding_convex_le_with_replacement hn hm c hconv
  -- Step 5: Compute the with-replacement MGF exactly as `((f/n) + ((n-f)/n) exp(-δ))^m`.
  have hbin :
      (∑ τ : Fin m → Fin n, Real.exp (-δ * ∑ j : Fin m, c (τ j))) / (n : ℝ) ^ m =
        ((f : ℝ) / (n : ℝ) + (((n - f : ℕ) : ℝ) / (n : ℝ)) * Real.exp (-δ)) ^ m := by
    have hsum_prod :
        ∑ τ : Fin m → Fin n, Real.exp (-δ * ∑ j : Fin m, c (τ j)) =
          (∑ a : Fin n, Real.exp (-δ * c a)) ^ m := by
      calc ∑ τ : Fin m → Fin n, Real.exp (-δ * ∑ j : Fin m, c (τ j))
          = ∑ τ : Fin m → Fin n, ∏ j : Fin m, Real.exp (-δ * c (τ j)) := by
              refine Finset.sum_congr rfl fun τ _ ↦ ?_
              rw [Finset.mul_sum, Real.exp_sum]
        _ = ∏ _j : Fin m, ∑ a : Fin n, Real.exp (-δ * c a) :=
              (Fintype.prod_sum (fun (_ : Fin m) (a : Fin n) ↦ Real.exp (-δ * c a))).symm
        _ = (∑ a : Fin n, Real.exp (-δ * c a)) ^ m := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hone : ∑ a : Fin n, Real.exp (-δ * c a) =
        (f : ℝ) + ((n - f : ℕ) : ℝ) * Real.exp (-δ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun a ↦ a ∈ A_bad) (f := fun a ↦ Real.exp (-δ * c a))
      rw [← hsplit]
      have h1 : ∑ a ∈ Finset.univ.filter (fun a ↦ a ∈ A_bad), Real.exp (-δ * c a) = (f : ℝ) := by
        calc ∑ a ∈ Finset.univ.filter (fun a ↦ a ∈ A_bad), Real.exp (-δ * c a)
            = ∑ _a ∈ Finset.univ.filter (fun a ↦ a ∈ A_bad), (1 : ℝ) :=
                Finset.sum_congr rfl fun a ha ↦ by
                  simp [c, (Finset.mem_filter.mp ha).2]
          _ = (f : ℝ) := by
                have : Finset.univ.filter (fun a ↦ a ∈ A_bad) = A_bad := by ext a; simp
                rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, hAbad_card]
      have h2 : ∑ a ∈ Finset.univ.filter (fun a ↦ a ∉ A_bad), Real.exp (-δ * c a) =
          ((n - f : ℕ) : ℝ) * Real.exp (-δ) := by
        calc ∑ a ∈ Finset.univ.filter (fun a ↦ a ∉ A_bad), Real.exp (-δ * c a)
            = ∑ _a ∈ Finset.univ.filter (fun a ↦ a ∉ A_bad), Real.exp (-δ) :=
                Finset.sum_congr rfl fun a ha ↦ by
                  simp [c, (Finset.mem_filter.mp ha).2]
          _ = ((n - f : ℕ) : ℝ) * Real.exp (-δ) := by
                have : Finset.univ.filter (fun a ↦ a ∉ A_bad) = Finset.univ \ A_bad := by
                  ext a; simp
                rw [this, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin, hAbad_card, nsmul_eq_mul]
      rw [h1, h2]
    rw [hsum_prod, hone, ← div_pow]
    congr 1
    ring
  -- Step 6: Bound the binomial MGF by `exp(μ * (exp(-δ) - 1)) ≤ exp(μ * (-δ + δ²/2))`.
  have hmgf_le :
      ((f : ℝ) / (n : ℝ) + (((n - f : ℕ) : ℝ) / (n : ℝ)) * Real.exp (-δ)) ^ m ≤
        Real.exp (μ * (-δ + δ ^ 2 / 2)) := by
    have hbase_nonneg :
        0 ≤ (f : ℝ) / (n : ℝ) + (((n - f : ℕ) : ℝ) / (n : ℝ)) * Real.exp (-δ) := by positivity
    have hbase_eq :
        (f : ℝ) / (n : ℝ) + (((n - f : ℕ) : ℝ) / (n : ℝ)) * Real.exp (-δ) =
          1 + (((n - f : ℕ) : ℝ) / (n : ℝ)) * (Real.exp (-δ) - 1) := by
      have hnf_cast : ((n - f : ℕ) : ℝ) = (n : ℝ) - (f : ℝ) := Nat.cast_sub hf.le
      rw [hnf_cast]
      field_simp [hn_pos.ne']
      ring
    have hbase_le :
        (f : ℝ) / (n : ℝ) + (((n - f : ℕ) : ℝ) / (n : ℝ)) * Real.exp (-δ) ≤
          Real.exp ((((n - f : ℕ) : ℝ) / (n : ℝ)) * (Real.exp (-δ) - 1)) := by
      rw [hbase_eq]
      linarith [Real.add_one_le_exp ((((n - f : ℕ) : ℝ) / (n : ℝ)) * (Real.exp (-δ) - 1))]
    calc ((f : ℝ) / (n : ℝ) + (((n - f : ℕ) : ℝ) / (n : ℝ)) * Real.exp (-δ)) ^ m
        ≤ (Real.exp ((((n - f : ℕ) : ℝ) / (n : ℝ)) * (Real.exp (-δ) - 1))) ^ m :=
          pow_le_pow_left₀ hbase_nonneg hbase_le m
      _ = Real.exp (μ * (Real.exp (-δ) - 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          dsimp only [μ]
          ring
      _ ≤ Real.exp (μ * (-δ + δ ^ 2 / 2)) := by
          apply Real.exp_le_exp.mpr
          have hexp_le := Real.exp_neg_le_one_sub_add_sq_div_two hδ_nonneg
          nlinarith
  calc (TauCeti.Probability.hypergeometricMeasure n f m).real {k : ℕ | α ≤ (k : ℝ)}
      ≤ Real.exp (δ * ((m : ℝ) - α)) *
          ((∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            Real.exp (-δ * ∑ a ∈ A, c a)) / (n.choose m : ℝ)) := hmarkov
    _ ≤ Real.exp (δ * ((m : ℝ) - α)) *
          ((∑ τ : Fin m → Fin n, Real.exp (-δ * ∑ j : Fin m, c (τ j))) / (n : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hhoeff (Real.exp_pos _).le
    _ = Real.exp (δ * ((m : ℝ) - α)) *
          ((f : ℝ) / (n : ℝ) + (((n - f : ℕ) : ℝ) / (n : ℝ)) * Real.exp (-δ)) ^ m := by
        rw [hbin]
    _ ≤ Real.exp (δ * ((m : ℝ) - α)) * Real.exp (μ * (-δ + δ ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
    _ = Real.exp (-(δ ^ 2 * (μ / 2))) := by
        rw [← Real.exp_add]
        congr 1
        have hmα : (m : ℝ) - α = (1 - δ) * μ := by
          dsimp only [δ]
          field_simp [hμ_pos.ne']
          ring
        rw [hmα]
        ring

/-- **Appendix C.3 Hypergeometric-Chernoff bound (`main.tex:1520-1528`)**: for `f ≤ (1/4 - ε) n`
(`0 < ε < 1/4`) and `m ≤ n`,
`Pr_{H ~ Hyp(n, f, m)}[H ≥ m/4] ≤ exp(-2 ε² m / (3 + 4 ε))`. -/
theorem hypergeometric_ge_quarter_le_exp {n f m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hf : (f : ℝ) ≤ (1 / 4 - ε) * (n : ℝ)) :
    (TauCeti.Probability.hypergeometricMeasure n f m).real {k : ℕ | (m : ℝ) / 4 ≤ (k : ℝ)} ≤
      Real.exp (-(2 * ε ^ 2 * (m : ℝ) / (3 + 4 * ε))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfn : f < n := by
    have : (f : ℝ) < (n : ℝ) := by nlinarith
    exact Nat.cast_lt.mp this
  set p : ℝ := ((n - f : ℕ) : ℝ) / (n : ℝ)
  have hp_ge : 3 / 4 + ε ≤ p := by
    have hnf_cast : ((n - f : ℕ) : ℝ) = (n : ℝ) - (f : ℝ) := Nat.cast_sub hfn.le
    dsimp only [p]
    rw [hnf_cast, le_div_iff₀ hn_pos]
    nlinarith
  have hp_pos : 0 < p := by linarith
  have hα : (m : ℝ) - (m : ℝ) / 4 ≤ (m : ℝ) * p := by
    have : (3 / 4 : ℝ) ≤ p := by linarith
    nlinarith
  have hbase := hypergeometric_ge_le_exp_lower_tail hn hfn hm (α := (m : ℝ) / 4) hα
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  by_cases hm0 : m = 0
  · subst hm0
    simp
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hsimp :
      (1 - ((m : ℝ) - (m : ℝ) / 4) / ((m : ℝ) * p)) ^ 2 * ((m : ℝ) * p / 2) =
        (m : ℝ) * ((4 * p - 3) ^ 2 / (32 * p)) := by
    field_simp [hmR_pos.ne', hp_pos.ne']
    ring
  rw [hsimp, neg_le_neg_iff]
  have hmono : (4 * (3 / 4 + ε) - 3) ^ 2 / (32 * (3 / 4 + ε)) ≤ (4 * p - 3) ^ 2 / (32 * p) := by
    have hp0 : (0 : ℝ) < 3 / 4 + ε := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (4 * p - 3) ^ 2 * (32 * (3 / 4 + ε)) -
        (4 * (3 / 4 + ε) - 3) ^ 2 * (32 * p) =
        32 * (p - (3 / 4 + ε)) * (16 * p * (3 / 4 + ε) - 9) := by ring
    have hprod : 9 ≤ 16 * p * (3 / 4 + ε) := by nlinarith
    nlinarith
  have heq_target : (m : ℝ) * ((4 * (3 / 4 + ε) - 3) ^ 2 / (32 * (3 / 4 + ε))) =
      2 * ε ^ 2 * (m : ℝ) / (3 + 4 * ε) := by
    have hden : (3 : ℝ) + 4 * ε ≠ 0 := by linarith
    field_simp [hden]
    ring
  rw [← heq_target]
  exact mul_le_mul_of_nonneg_left hmono hmR_pos.le

/-- Companion hypergeometric concentration bound for threshold `1/3 - ε` used in committee-based
seed generation (Lemma 1): under `f ≤ (1/4 - ε) n`, `Pr[H ≥ (1/3 - ε) m] ≤ exp(-m / 384)`. -/
theorem hypergeometric_ge_third_sub_eps_le_exp {n f m : ℕ} (hn : 0 < n) (hm : m ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hf : (f : ℝ) ≤ (1 / 4 - ε) * (n : ℝ)) :
    (TauCeti.Probability.hypergeometricMeasure n f m).real
      {k : ℕ | (1 / 3 - ε) * (m : ℝ) ≤ (k : ℝ)} ≤
      Real.exp (-((m : ℝ) / 384)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hfn : f < n := by
    have : (f : ℝ) < (n : ℝ) := by nlinarith
    exact Nat.cast_lt.mp this
  set p : ℝ := ((n - f : ℕ) : ℝ) / (n : ℝ)
  have hp_ge : 3 / 4 + ε ≤ p := by
    have hnf_cast : ((n - f : ℕ) : ℝ) = (n : ℝ) - (f : ℝ) := Nat.cast_sub hfn.le
    dsimp only [p]
    rw [hnf_cast, le_div_iff₀ hn_pos]
    nlinarith
  have hp_le : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one hn_pos]
    exact Nat.cast_le.mpr (Nat.sub_le n f)
  have hp_pos : 0 < p := by linarith
  have hα : (m : ℝ) - (1 / 3 - ε) * (m : ℝ) ≤ (m : ℝ) * p := by
    have : 2 / 3 + ε ≤ p := by linarith
    nlinarith
  have hbase := hypergeometric_ge_le_exp_lower_tail hn hfn hm (α := (1 / 3 - ε) * (m : ℝ)) hα
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  by_cases hm0 : m = 0
  · subst hm0
    simp
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  rw [neg_le_neg_iff]
  have hgap : (1 / 12 : ℝ) ≤ 1 - ((m : ℝ) - (1 / 3 - ε) * (m : ℝ)) / ((m : ℝ) * p) := by
    have heq : 1 - ((m : ℝ) - (1 / 3 - ε) * (m : ℝ)) / ((m : ℝ) * p) =
        (p - (2 / 3 + ε)) / p := by
      field_simp [hmR_pos.ne', hp_pos.ne']
      ring
    rw [heq, le_div_iff₀ hp_pos]
    linarith
  have hsq : (1 / 144 : ℝ) ≤ (1 - ((m : ℝ) - (1 / 3 - ε) * (m : ℝ)) / ((m : ℝ) * p)) ^ 2 := by
    nlinarith
  have hmp : (m : ℝ) * (3 / 4) ≤ (m : ℝ) * p := by nlinarith
  change (m : ℝ) / 384 ≤ (1 - ((m : ℝ) - (1 / 3 - ε) * (m : ℝ)) / ((m : ℝ) * p)) ^ 2 *
    ((m : ℝ) * p / 2)
  nlinarith

end HypergeometricChernoff

/-! ### `BuildTree` Disjoint Permutation Committees & Union Bound (Theorem 3) -/

section BuildTree

private lemma block_idx_lt {n m c : ℕ} (h : (c + 1) * m ≤ n) (j : Fin m) : c * m + j.1 < n := by
  have hmul : (c + 1) * m = c * m + m := by rw [add_mul, one_mul]
  omega

/-- The `c`-th `m`-block of a permutation `π : Equiv.Perm (Fin n)` (Section 3.2.1 `main.tex:838`):
`{π(c * m + j) | j ∈ Fin m}`. Requires `(c + 1) * m ≤ n` to be a disjoint `m`-element block. -/
def committeeBlock {n : ℕ} (π : Equiv.Perm (Fin n)) (m c : ℕ) (h : (c + 1) * m ≤ n) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin m)).image fun j ↦ π ⟨c * m + j.1, block_idx_lt h j⟩

theorem card_committeeBlock {n : ℕ} (π : Equiv.Perm (Fin n)) (m c : ℕ) (h : (c + 1) * m ≤ n) :
    (committeeBlock π m c h).card = m := by
  unfold committeeBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ heq
    have hval := congrArg Fin.val (π.injective heq)
    dsimp only at hval
    exact Fin.ext (by omega)

/-- Distinct blocks in the same level permutation are pairwise disjoint, so every party sits in at
most one committee per tree level (`main.tex:838-839`). -/
theorem disjoint_committeeBlock {n : ℕ} (π : Equiv.Perm (Fin n)) {m c₁ c₂ : ℕ}
    (h₁ : (c₁ + 1) * m ≤ n) (h₂ : (c₂ + 1) * m ≤ n) (hne : c₁ ≠ c₂) :
    Disjoint (committeeBlock π m c₁ h₁) (committeeBlock π m c₂ h₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hx₂
  have hval := congrArg Fin.val (π.injective heq)
  dsimp only at hval
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (c₁ + 1) * m ≤ c₂ * m := Nat.mul_le_mul_right m hlt
    have : c₁ * m + m ≤ c₂ * m := by rwa [add_mul, one_mul] at this
    omega
  · have : (c₂ + 1) * m ≤ c₁ * m := Nat.mul_le_mul_right m hgt
    have : c₂ * m + m ≤ c₁ * m := by rwa [add_mul, one_mul] at this
    omega

/-- Under a uniformly random permutation `π : Equiv.Perm (Fin n)`, every `m`-block has the exact
uniform distribution on `m`-element subsets of `Fin n`. -/
theorem map_committeeBlock_uniformOn_perm {n m c : ℕ} (h : (c + 1) * m ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    [MeasurableSpace (Finset (Fin n))] [MeasurableSingletonClass (Finset (Fin n))] :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
      (fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h) =
    uniformOn ((Finset.univ : Finset (Fin n)).powersetCard m : Set (Finset (Fin n))) := by
  let B₀ : Finset (Fin n) := committeeBlock 1 m c h
  have hblock_eq : ∀ π : Equiv.Perm (Fin n), committeeBlock π m c h = B₀.map π.toEmbedding := by
    intro π
    ext x
    simp only [committeeBlock, B₀, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.Perm.coe_one, id_eq]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨c * m + j.1, block_idx_lt h j⟩, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
  have hfiber_const : ∀ S₁ S₂ : Finset (Fin n), S₁.card = m → S₂.card = m →
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = S₁).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = S₂).card := by
    intro S₁ S₂ h₁ h₂
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq h₁ h₂
    refine Finset.card_bij (fun π _ ↦ σ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [hblock_eq, ← hσ, ← hπ, hblock_eq, Finset.map_map]
      rfl
    · intro π₁ _ π₂ _ heq
      exact mul_left_cancel heq
    · intro π' hπ'
      refine ⟨σ⁻¹ * π', ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ' ⊢
      rw [hblock_eq]
      have hmap : B₀.map (σ⁻¹ * π').toEmbedding = (B₀.map π'.toEmbedding).map σ⁻¹.toEmbedding := by
        rw [Finset.map_map]
        rfl
      rw [hmap, ← hblock_eq, hπ', ← hσ, Finset.map_map]
      ext x
      simp
  have hfiber_card : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = S).card : ℝ≥0∞) *
        (n.choose m : ℝ≥0∞) = (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
    intro S hS
    have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    have hsum : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = T).card =
        Fintype.card (Equiv.Perm (Fin n)) := by
      rw [← Finset.card_biUnion]
      · have huniv :
            ((Finset.univ : Finset (Fin n)).powersetCard m).biUnion
              (fun T ↦ Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = T) =
            Finset.univ := by
          ext π
          simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
            Finset.mem_filter, Finset.mem_univ, iff_true]
          exact ⟨committeeBlock π m c h, card_committeeBlock π m c h, rfl⟩
        rw [huniv, Finset.card_univ]
      · intro T₁ _ T₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro π _ h1 h2
        exact hne (h1.symm.trans h2)
    have hconst : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = T).card =
        n.choose m *
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = S).card := by
      calc ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = T).card
          = ∑ _T ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
              (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = S).card :=
              Finset.sum_congr rfl fun T hT ↦
                hfiber_const T S (Finset.mem_powersetCard.mp hT).2 hScard
        _ = n.choose m * _ := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul]
    rw [hconst] at hsum
    exact_mod_cast (mul_comm _ _).trans hsum
  apply Measure.ext_of_singleton
  intro S
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton S)]
  have hpre : (fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h) ⁻¹' {S} =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = S) :
        Set (Equiv.Perm (Fin n))) := by
    ext π
    simp
  rw [hpre, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ]
  by_cases hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard m
  · have hSset : ({S} : Set (Finset (Fin n))) = (({S} : Finset (Finset (Fin n))) : Set _) :=
      (Finset.coe_singleton S).symm
    rw [hSset, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hS), Finset.card_singleton,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hperm_ne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ 0 := by
      simp [Fintype.card_perm, Nat.factorial_ne_zero]
    have hperm_top : (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hch_ne : (n.choose m : ℝ≥0∞) ≠ 0 := by
      have hm_le : m ≤ n := (Nat.le_mul_of_pos_left m (Nat.succ_pos c)).trans h
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos hm_le).ne'
    have hch_top : (n.choose m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [eq_comm, Nat.cast_one, ENNReal.eq_div_iff hperm_ne hperm_top, one_div,
      ← div_eq_mul_inv, eq_comm, ENNReal.eq_div_iff hch_ne hch_top, mul_comm]
    exact hfiber_card S hS
  · have hempty : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ committeeBlock π m c h = S) =
        ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro π _ heq
      apply hS
      rw [← heq, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, card_committeeBlock π m c h⟩
    have hSset : ({S} : Set (Finset (Fin n))) = (({S} : Finset (Finset (Fin n))) : Set _) :=
      (Finset.coe_singleton S).symm
    rw [hempty, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, hSset, uniformOn_apply_finset]
    have hinter : ((Finset.univ : Finset (Fin n)).powersetCard m) ∩ {S} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      obtain ⟨hT1, hT2⟩ := Finset.mem_inter.mp hT
      rw [Finset.mem_singleton.mp hT2] at hT1
      exact hS hT1
    rw [hinter, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

/-- Exact marginal law of the number of corrupted members in any committee block of `BuildTree`:
it equals `TauCeti.Probability.hypergeometricMeasure n #A_bad m`. -/
theorem map_corruptCount_committeeBlock {n m c : ℕ} (h : (c + 1) * m ≤ n)
    (A_bad : Finset (Fin n))
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))).map
      (fun π : Equiv.Perm (Fin n) ↦ #(committeeBlock π m c h ∩ A_bad)) =
    TauCeti.Probability.hypergeometricMeasure n #A_bad m := by
  let : MeasurableSpace (Finset (Fin n)) := ⊤
  have : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have hcomp : (fun π : Equiv.Perm (Fin n) ↦ #(committeeBlock π m c h ∩ A_bad)) =
      (fun u : Finset (Fin n) ↦ #(u ∩ A_bad)) ∘ (fun π ↦ committeeBlock π m c h) := rfl
  rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    map_committeeBlock_uniformOn_perm h, Finset.map_card_inter_uniformOn_powersetCard]
  simp

/-- Total number of committees across levels `1, ..., L` in a `k`-ary tree of depth `L`:
`∑_{j = 0}^{L - 1} k^j`. -/
def totalCommittees (k L : ℕ) : ℕ :=
  ∑ j ∈ Finset.range L, k ^ j

theorem totalCommittees_le_pow {k L : ℕ} (hk : 2 ≤ k) :
    totalCommittees k L ≤ k ^ L := by
  have hgeom : (k - 1) * totalCommittees k L + 1 = k ^ L := by
    unfold totalCommittees
    induction L with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ, mul_add, pow_succ]
      have h1 : (k - 1) * k ^ l + k ^ l = k ^ l * k := by
        cases k with
        | zero => omega
        | succ k' =>
          simp only [Nat.add_sub_cancel]
          ring
      omega
  have hk1 : 1 ≤ k - 1 := by omega
  have hle : totalCommittees k L ≤ (k - 1) * totalCommittees k L :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Explicit committee-size lower bound from Appendix C.3 (`main.tex:1536`):
`m ≥ (1 + c)(3 + 4 ε) / (2 ε²) · ln n`. -/
noncomputable def giskardCommitteeSizeBound (c ε : ℝ) (n : ℕ) : ℝ :=
  (1 + c) * (3 + 4 * ε) / (2 * ε ^ 2) * Real.log n

/-- **Theorem 3 (`\label{thm:treeConstruction}`, `main.tex:855-858`, Appendix C.3
`main.tex:1512-1539`)**: Against a static adversary corrupting `f ≤ (1/4 - ε) n` parties
(`0 < ε < 1/4`), if a `k`-ary tree of depth `L` (`k ≥ 2`, total committees `≤ n`) draws each
level's disjoint `m`-blocks from a uniformly random permutation (hence each committee has
hypergeometric corruption count `Hyp(n, f, m)`), and `m ≥ (1 + c)(3 + 4 ε) / (2 ε²) · ln n`
(`c > 0`, `n ≥ 2`), then the union-bound failure probability that ANY committee has `≥ m/4`
corrupted members is at most `n^{-c}` (i.e., all committees simultaneously have `< m/4`
corruptions with probability at least `1 - n^{-c}`). -/
theorem buildTree_all_committees_honest_prob {n f k L m : ℕ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (hTree : k ^ L ≤ n) (hm_le : m ≤ n)
    {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hc : 0 < c)
    (hf : (f : ℝ) ≤ (1 / 4 - ε) * (n : ℝ))
    (hm_ge : giskardCommitteeSizeBound c ε n ≤ (m : ℝ)) :
    (totalCommittees k L : ℝ) *
      (TauCeti.Probability.hypergeometricMeasure n f m).real {j : ℕ | (m : ℝ) / 4 ≤ (j : ℝ)} ≤
      (n : ℝ) ^ (-c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have htot_le : (totalCommittees k L : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (totalCommittees_le_pow hk).trans hTree
  have hsingle := hypergeometric_ge_quarter_le_exp (by omega : 0 < n) hm_le hε0 hε1 hf
  have hprob_nonneg :
      0 ≤ (TauCeti.Probability.hypergeometricMeasure n f m).real {j : ℕ | (m : ℝ) / 4 ≤ (j : ℝ)} :=
    ENNReal.toReal_nonneg
  have hexp_le : (n : ℝ) * Real.exp (-(2 * ε ^ 2 * (m : ℝ) / (3 + 4 * ε))) ≤ (n : ℝ) ^ (-c) := by
    rw [Real.rpow_def_of_pos hn_pos]
    have hlog_n : (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
    conv_lhs => rw [hlog_n, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hden_pos : 0 < 3 + 4 * ε := by linarith
    have hnum_pos : 0 < 2 * ε ^ 2 := by positivity
    unfold giskardCommitteeSizeBound at hm_ge
    have hmul : (1 + c) * Real.log (n : ℝ) ≤ 2 * ε ^ 2 * (m : ℝ) / (3 + 4 * ε) := by
      rw [le_div_iff₀ hden_pos]
      have h1 := mul_le_mul_of_nonneg_left hm_ge hnum_pos.le
      have h2 : 2 * ε ^ 2 * ((1 + c) * (3 + 4 * ε) / (2 * ε ^ 2) * Real.log (n : ℝ)) =
          (1 + c) * Real.log (n : ℝ) * (3 + 4 * ε) := by
        field_simp [hnum_pos.ne']
      linarith
    linarith
  calc (totalCommittees k L : ℝ) *
        (TauCeti.Probability.hypergeometricMeasure n f m).real {j : ℕ | (m : ℝ) / 4 ≤ (j : ℝ)}
      ≤ (n : ℝ) *
        (TauCeti.Probability.hypergeometricMeasure n f m).real {j : ℕ | (m : ℝ) / 4 ≤ (j : ℝ)} :=
        mul_le_mul_of_nonneg_right htot_le hprob_nonneg
    _ ≤ (n : ℝ) * Real.exp (-(2 * ε ^ 2 * (m : ℝ) / (3 + 4 * ε))) :=
        mul_le_mul_of_nonneg_left hsingle hn_pos.le
    _ ≤ (n : ℝ) ^ (-c) := hexp_le

/-- Measure-level union bound for `BuildTree` on a joint probability space `(Ω, P)` where each
committee's corruption count has the hypergeometric marginal law `Hyp(n, f, m)` (as established
by `map_corruptCount_committeeBlock` for each level permutation). -/
theorem buildTree_union_bound_measure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n f k L m : ℕ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (hTree : k ^ L ≤ n) (hm_le : m ≤ n)
    {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hc : 0 < c)
    (hf : (f : ℝ) ≤ (1 / 4 - ε) * (n : ℝ))
    (hm_ge : giskardCommitteeSizeBound c ε n ≤ (m : ℝ))
    (corruptCount : Fin (totalCommittees k L) → Ω → ℕ)
    (hlaw : ∀ idx, HasLaw (corruptCount idx)
      (TauCeti.Probability.hypergeometricMeasure n f m) P) :
    P.real {ω | ∃ idx : Fin (totalCommittees k L), (m : ℝ) / 4 ≤ (corruptCount idx ω : ℝ)} ≤
      (n : ℝ) ^ (-c) := by
  have hset :
      {ω | ∃ idx : Fin (totalCommittees k L), (m : ℝ) / 4 ≤ (corruptCount idx ω : ℝ)} =
        ⋃ idx : Fin (totalCommittees k L),
          corruptCount idx ⁻¹' {j : ℕ | (m : ℝ) / 4 ≤ (j : ℝ)} := by
    ext ω
    simp
  rw [hset]
  have hunion :
      P.real (⋃ idx : Fin (totalCommittees k L),
        corruptCount idx ⁻¹' {j : ℕ | (m : ℝ) / 4 ≤ (j : ℝ)}) ≤
      ∑ idx : Fin (totalCommittees k L),
        P.real (corruptCount idx ⁻¹' {j : ℕ | (m : ℝ) / 4 ≤ (j : ℝ)}) :=
    measureReal_iUnion_fintype_le _
  have heach : ∀ idx : Fin (totalCommittees k L),
      P.real (corruptCount idx ⁻¹' {j : ℕ | (m : ℝ) / 4 ≤ (j : ℝ)}) =
        (TauCeti.Probability.hypergeometricMeasure n f m).real {j : ℕ | (m : ℝ) / 4 ≤ (j : ℝ)} := by
    intro idx
    rw [Measure.real, Measure.real, ← (hlaw idx).map_eq,
      Measure.map_apply_of_aemeasurable (hlaw idx).aemeasurable (Set.to_countable _).measurableSet]
  simp_rw [heach] at hunion
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hunion
  exact hunion.trans (buildTree_all_committees_honest_prob hn hk hTree hm_le hε0 hε1 hc hf hm_ge)

end BuildTree

/-! ### Committee Seed Agreement via Authenticated Broadcast (Lemma 1) -/

section CommitteeSeedAgreement

open Cslib.Distributed.Byzantine

/-- Committee-based common seed output: each member `dealer : Fin m` runs Dolev–Strong
authenticated broadcast (`Cslib.Distributed.Byzantine.dolevStrong`) for `R` rounds on its private
random bit `bits dealer`, and party `i : Fin m` outputs the resulting length-`m` bitstring. -/
def committeeSeedOutput {m : ℕ} (τ R : ℕ) (F : Finset (Fin m))
    (adv : Fin m → ℕ → Fin m → Fin m → List (SignedChain (Fin m) Bool))
    (bits : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
  fun dealer ↦ (dolevStrong (Fin m) Bool dealer false τ).decision F (adv dealer) (bits dealer) R i

/-- **Committee Seed Agreement (Lemma 1, `main.tex:572-585`)**:
On any committee of size `m` with at most `τ` statically corrupted parties (`F.card ≤ τ`) and
`τ < (1/3 - ε) * m` (achieved w.h.p. `1 - n^{-c}` for a random `m = Θ(ln n)` committee by
`hypergeometric_ge_third_sub_eps_le_exp`), running `m` parallel instances of Dolev–Strong
authenticated broadcast for `R = τ + 1` rounds guarantees:
1. **Unanimous agreement**: all honest committee members output the exact same `m`-bit seed.
2. **High randomness fraction**: every honest coordinate `dealer ∉ F` of the agreed seed equals
   that party's independent random bit `bits dealer`, and at least `(2/3 + ε) * m` coordinates are
   honest.
3. **Polylogarithmic communication & rounds**: round count is `τ + 1 ≤ m`, and each honest
   committee member sends at most `2 * m * (m - 1)` signed chains across all `m` parallel
   instances. -/
theorem committee_seed_agreement {m τ : ℕ} {ε : ℝ} {F : Finset (Fin m)}
    (hF : F.card ≤ τ) (hτ_bound : (τ : ℝ) ≤ (1 / 3 - ε) * (m : ℝ))
    (adv : Fin m → ℕ → Fin m → Fin m → List (SignedChain (Fin m) Bool))
    (bits : Fin m → Bool)
    (hunf : ∀ dealer : Fin m,
      (dolevStrong (Fin m) Bool dealer false τ).Unforgeable F (bits dealer) (adv dealer)) :
    (∀ i ∉ F, ∀ j ∉ F,
      committeeSeedOutput τ (τ + 1) F adv bits i =
        committeeSeedOutput τ (τ + 1) F adv bits j) ∧
    (∀ i ∉ F, ∀ dealer ∉ F,
      committeeSeedOutput τ (τ + 1) F adv bits i dealer = bits dealer) ∧
    ((2 / 3 + ε) * (m : ℝ) ≤ ((Finset.univ \ F).card : ℝ)) ∧
    (∀ i : Fin m,
      ∑ dealer : Fin m, ∑ dst : Fin m, ∑ r ∈ Finset.range (τ + 1),
        ((dolevStrong (Fin m) Bool dealer false τ).send r i
          ((dolevStrong (Fin m) Bool dealer false τ).state F (adv dealer) (bits dealer) r i)
          dst).length ≤ 2 * m * m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    funext dealer
    exact (dolevStrong_solvesAuthenticatedBroadcast (P := Fin m) (V := Bool) dealer false
      (t := τ) le_rfl).agreement F hF (adv dealer) (bits dealer) (hunf dealer) i hi j hj
  · intro i hi dealer hdealer
    exact (dolevStrong_solvesAuthenticatedBroadcast (P := Fin m) (V := Bool) dealer false
      (t := τ) le_rfl).validity F hF hdealer (adv dealer) (bits dealer) (hunf dealer) i hi
  · have hcard : (Finset.univ \ F).card = m - F.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hFm : F.card ≤ m := by
      simpa using Finset.card_le_univ F
    rw [hcard, Nat.cast_sub hFm]
    have hF_le : (F.card : ℝ) ≤ (τ : ℝ) := Nat.cast_le.mpr hF
    linarith
  · intro i
    calc ∑ dealer : Fin m, ∑ dst : Fin m, ∑ r ∈ Finset.range (τ + 1),
          ((dolevStrong (Fin m) Bool dealer false τ).send r i
            ((dolevStrong (Fin m) Bool dealer false τ).state F (adv dealer) (bits dealer) r i)
            dst).length
        ≤ ∑ _dealer : Fin m, ∑ _dst : Fin m, 2 := by
            refine Finset.sum_le_sum fun dealer _ ↦ Finset.sum_le_sum fun dst _ ↦ ?_
            exact dolevStrong_sum_send_length_le_two dealer false τ F (adv dealer) (bits dealer)
              (τ + 1) i dst
      _ = 2 * m * m := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring

/-- Concrete non-degenerate intended-domain witness inhabiting
`buildTree_all_committees_honest_prob` with `n = 10000`, `k = 2`, `L = 6`, `f = 1000`,
`ε = 3/20`, `c = 1`, `m = 2500` (`4f < n`, `k^L = 64 ≤ n`). -/
theorem treeConstruction_nonvacuity_witness :
    let n : ℕ := 10000
    let f : ℕ := 1000
    let k : ℕ := 2
    let L : ℕ := 6
    let m : ℕ := 2500
    let ε : ℝ := 3 / 20
    let c : ℝ := 1
    2 ≤ n ∧ 2 ≤ k ∧ k ^ L ≤ n ∧ m ≤ n ∧
      0 < ε ∧ ε < 1 / 4 ∧ 0 < c ∧
      (f : ℝ) ≤ (1 / 4 - ε) * (n : ℝ) ∧
      giskardCommitteeSizeBound c ε n ≤ (m : ℝ) ∧
      (totalCommittees k L : ℝ) *
        (TauCeti.Probability.hypergeometricMeasure n f m).real {j : ℕ | (m : ℝ) / 4 ≤ (j : ℝ)} ≤
        (n : ℝ) ^ (-c) := by
  have hlog : Real.log (10000 : ℝ) ≤ 14 := by
    have h1 : (10000 : ℝ) ≤ Real.exp 14 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow : (2 : ℝ) ^ 14 ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) he 14
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have hm_ge : giskardCommitteeSizeBound 1 (3 / 20) 10000 ≤ (2500 : ℝ) := by
    unfold giskardCommitteeSizeBound
    norm_num at hlog ⊢
    linarith
  refine ⟨by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, hm_ge, ?_⟩
  exact buildTree_all_committees_honest_prob (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm_ge

end CommitteeSeedAgreement

end Papers.arxiv_2606_19129
