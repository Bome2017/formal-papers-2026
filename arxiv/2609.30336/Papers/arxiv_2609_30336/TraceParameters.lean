module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Zhan, Mei Lu, and Xiamiao Zhao,
   "The second-order term for the largest r-fork-free families", arXiv:2609.30336 (v1),
   https://arxiv.org/abs/2609.30336. Original paper copyright (c) 2026 Yiyan Zhan, Mei Lu, and
   Xiamiao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_30336.Recurrence
public import Papers.arxiv_2609_30336.Traces

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Trace-Sum Parameters and Block-Extension Recurrences

This module formalizes the direct trace-sum parameters $(u, v, \alpha, \beta)$ and $c_{r, \tau}$
on finite block families together with their
blockwise-bijection invariance (`main.tex` lines 400–402), block-append (`Fin.snoc`)
recurrences, and exact agreement with the recursive tuple
parameters `forkTupleParams` and `forkTupleCoeff` (`\label{eq:empty}`, lines 613–630) from Section
3 of Yiyan Zhan, Mei Lu, and Xiamiao Zhao, *The second-order term for the largest $r$-fork-free
families* (`arXiv:2609.30336v1`).

## Main declarations

- `Papers.arxiv_2609_30336.traceParamU`, `Papers.arxiv_2609_30336.traceParamV`,
  `Papers.arxiv_2609_30336.traceParamAlpha`, `Papers.arxiv_2609_30336.traceParamBeta`,
  `Papers.arxiv_2609_30336.traceParamCoeff`, `Papers.arxiv_2609_30336.traceParamV_pos`:
  direct trace-sum definitions of $(u, v, \alpha, \beta)$ and $c_{r, \tau}$ on finite blocks.
- `Papers.arxiv_2609_30336.traceParamU_congr`, `Papers.arxiv_2609_30336.traceParamV_congr`,
  `Papers.arxiv_2609_30336.traceParamAlpha_congr`,
  `Papers.arxiv_2609_30336.traceParamBeta_congr`:
  invariance of $(u, v, \alpha, \beta)$ under blockwise bijections (`main.tex` lines 400–402).
- `Papers.arxiv_2609_30336.card_traceV_snoc`, `Papers.arxiv_2609_30336.card_traceU_snoc`,
  `Papers.arxiv_2609_30336.traceParamV_snoc`, `Papers.arxiv_2609_30336.traceParamU_snoc`,
  `Papers.arxiv_2609_30336.traceParamAlpha_snoc`,
  `Papers.arxiv_2609_30336.traceParamBeta_snoc`,
  `Papers.arxiv_2609_30336.traceParamBeta_snoc_drift_bounds`,
  `Papers.arxiv_2609_30336.traceParamCoeff_snoc`:
  Lemma 3.4 and Proposition 3.5 drift bounds
  proved directly on finite block families.
- `Papers.arxiv_2609_30336.traceParamU_eq_forkTupleU`,
  `Papers.arxiv_2609_30336.traceParamV_eq_forkTupleV`,
  `Papers.arxiv_2609_30336.traceParamAlpha_eq_forkTupleAlpha`,
  `Papers.arxiv_2609_30336.traceParamBeta_eq_forkTupleBeta`,
  `Papers.arxiv_2609_30336.traceParamCoeff_eq_forkTupleCoeff`:
  exact identification of block trace-sum parameters with the tuple recurrences for any pairwise
  disjoint block realization of $\boldsymbol{m}$ (including $\boldsymbol{m} = \emptyset$).

## Source correspondence

From `main.tex` (`arXiv:2609.30336v1`):

- `\label{eq:parameters}` & lines 399–403: `Papers.arxiv_2609_30336.traceParamU`,
  `Papers.arxiv_2609_30336.traceParamV`, `Papers.arxiv_2609_30336.traceParamAlpha`,
  `Papers.arxiv_2609_30336.traceParamBeta`, `Papers.arxiv_2609_30336.traceParamV_pos`,
  `Papers.arxiv_2609_30336.traceParamU_congr`, `Papers.arxiv_2609_30336.traceParamV_congr`,
  `Papers.arxiv_2609_30336.traceParamAlpha_congr`,
  `Papers.arxiv_2609_30336.traceParamBeta_congr`.
- `\label{eq:coefficient}`: `Papers.arxiv_2609_30336.traceParamCoeff`,
  `Papers.arxiv_2609_30336.traceParamCoeff_def`.
- `\label{lem:recurrence}`, & `\label{eq:empty}` (lines 436–630):
  `Papers.arxiv_2609_30336.card_traceV_snoc`, `Papers.arxiv_2609_30336.card_traceU_snoc`,
  `Papers.arxiv_2609_30336.traceParamV_snoc`, `Papers.arxiv_2609_30336.traceParamU_snoc`,
  `Papers.arxiv_2609_30336.traceParamAlpha_snoc`,
  `Papers.arxiv_2609_30336.traceParamBeta_snoc`,
  `Papers.arxiv_2609_30336.traceParamBeta_snoc_drift_bounds`,
  `Papers.arxiv_2609_30336.traceParamCoeff_snoc`,
  `Papers.arxiv_2609_30336.traceParamU_eq_forkTupleU`,
  `Papers.arxiv_2609_30336.traceParamV_eq_forkTupleV`,
  `Papers.arxiv_2609_30336.traceParamAlpha_eq_forkTupleAlpha`,
  `Papers.arxiv_2609_30336.traceParamBeta_eq_forkTupleBeta`,
  `Papers.arxiv_2609_30336.traceParamCoeff_eq_forkTupleCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30336

open Finset Function

section Defs

variable {α : Type*} [DecidableEq α]

/-- Direct trace-sum parameter $u = 2^{-|X|} |\mathcal{U}|$. -/
noncomputable def traceParamU {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) : ℝ :=
  (2 : ℝ)⁻¹ ^ #(blockUnion X) * (#(traceU r X) : ℝ)

/-- Definitional unfolding of `traceParamU`. -/
theorem traceParamU_def {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) :
    traceParamU r X = (2 : ℝ)⁻¹ ^ #(blockUnion X) * (#(traceU r X) : ℝ) := by
  rw [traceParamU]

/-- Direct trace-sum parameter $v = 2^{-|X|} |\mathcal{V}|$. -/
noncomputable def traceParamV {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) : ℝ :=
  (2 : ℝ)⁻¹ ^ #(blockUnion X) * (#(traceV r X) : ℝ)

/-- Definitional unfolding of `traceParamV`. -/
theorem traceParamV_def {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) :
    traceParamV r X = (2 : ℝ)⁻¹ ^ #(blockUnion X) * (#(traceV r X) : ℝ) := by
  rw [traceParamV]

/-- Direct trace-sum parameter $\alpha = \sum_{P \in \mathcal{U}} (2|P| - |X|)\,2^{-|X|}$. -/
noncomputable def traceParamAlpha {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) : ℝ :=
  (2 : ℝ)⁻¹ ^ #(blockUnion X) *
    ∑ P ∈ traceU r X, (2 * (#P : ℝ) - (#(blockUnion X) : ℝ))

/-- Definitional unfolding of `traceParamAlpha`. -/
theorem traceParamAlpha_def {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) :
    traceParamAlpha r X =
      (2 : ℝ)⁻¹ ^ #(blockUnion X) *
        ∑ P ∈ traceU r X, (2 * (#P : ℝ) - (#(blockUnion X) : ℝ)) := by
  rw [traceParamAlpha]

/-- Direct trace-sum parameter
$\beta = |\mathcal{V}|^{-1} \sum_{P \in \mathcal{V}} (2|P| - |X|)$. -/
noncomputable def traceParamBeta {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) : ℝ :=
  (∑ P ∈ traceV r X, (2 * (#P : ℝ) - (#(blockUnion X) : ℝ))) / (#(traceV r X) : ℝ)

/-- Definitional unfolding of `traceParamBeta`. -/
theorem traceParamBeta_def {ℓ : ℕ} (r : ℕ) (X : Fin ℓ → Finset α) :
    traceParamBeta r X =
      (∑ P ∈ traceV r X, (2 * (#P : ℝ) - (#(blockUnion X) : ℝ))) / (#(traceV r X) : ℝ) := by
  rw [traceParamBeta]

/-- Direct trace-sum second-order coefficient $2\alpha + 2(\tau - 1)u + (r - 1)v$. -/
noncomputable def traceParamCoeff {ℓ : ℕ} (r τ : ℕ) (X : Fin ℓ → Finset α) : ℝ :=
  2 * traceParamAlpha r X + 2 * ((τ : ℝ) - 1) * traceParamU r X +
    ((r : ℝ) - 1) * traceParamV r X

/-- Definitional unfolding of `traceParamCoeff`. -/
theorem traceParamCoeff_def {ℓ : ℕ} (r τ : ℕ) (X : Fin ℓ → Finset α) :
    traceParamCoeff r τ X =
      2 * traceParamAlpha r X + 2 * ((τ : ℝ) - 1) * traceParamU r X +
        ((r : ℝ) - 1) * traceParamV r X := by
  rw [traceParamCoeff]

/-- Empty-block value $u = 0$. -/
@[simp, grind =]
theorem traceParamU_zero (r : ℕ) (X : Fin 0 → Finset α) : traceParamU r X = 0 := by
  simp [traceParamU]

/-- Empty-block value $v = 1$. -/
@[simp, grind =]
theorem traceParamV_zero (r : ℕ) (X : Fin 0 → Finset α) : traceParamV r X = 1 := by
  simp [traceParamV]

/-- Empty-block value $\alpha = 0$. -/
@[simp, grind =]
theorem traceParamAlpha_zero (r : ℕ) (X : Fin 0 → Finset α) : traceParamAlpha r X = 0 := by
  simp [traceParamAlpha]

/-- Empty-block value $\beta = 0$. -/
@[simp, grind =]
theorem traceParamBeta_zero (r : ℕ) (X : Fin 0 → Finset α) : traceParamBeta r X = 0 := by
  simp [traceParamBeta]

/-- When every block has size at least $r$, `traceParamV r X > 0`. -/
theorem traceParamV_pos {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} (hm : ∀ i, r ≤ #(X i)) :
    0 < traceParamV r X := by
  rw [traceParamV_def]
  exact mul_pos (by positivity) (Nat.cast_pos.mpr (card_pos.mpr (traceV_nonempty hm)))

end Defs

section Invariance

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {ℓ : ℕ}

/-- Invariance of `traceParamU` under blockwise bijections between pairwise disjoint block
families. -/
theorem traceParamU_congr (r : ℕ) {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y))
    (hcard : ∀ i, #(X i) = #(Y i)) :
    traceParamU r X = traceParamU r Y := by
  have hd : #(blockUnion X) = #(blockUnion Y) := by
    rw [card_blockUnion hX, card_blockUnion hY]
    exact sum_congr rfl fun i _ ↦ hcard i
  rw [traceParamU_def, traceParamU_def, hd, card_traceU_congr r hX hY hcard]

/-- Invariance of `traceParamV` under blockwise bijections between pairwise disjoint block
families. -/
theorem traceParamV_congr (r : ℕ) {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y))
    (hcard : ∀ i, #(X i) = #(Y i)) :
    traceParamV r X = traceParamV r Y := by
  have hd : #(blockUnion X) = #(blockUnion Y) := by
    rw [card_blockUnion hX, card_blockUnion hY]
    exact sum_congr rfl fun i _ ↦ hcard i
  rw [traceParamV_def, traceParamV_def, hd, card_traceV_congr r hX hY hcard]

/-- Invariance of `traceParamAlpha` under blockwise bijections between pairwise disjoint block
families. -/
theorem traceParamAlpha_congr (r : ℕ) {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y))
    (hcard : ∀ i, #(X i) = #(Y i)) :
    traceParamAlpha r X = traceParamAlpha r Y := by
  have hd : #(blockUnion X) = #(blockUnion Y) := by
    rw [card_blockUnion hX, card_blockUnion hY]
    exact sum_congr rfl fun i _ ↦ hcard i
  rw [traceParamAlpha_def, traceParamAlpha_def, hd]
  exact congrArg ((2 : ℝ)⁻¹ ^ #(blockUnion Y) * ·)
    (sum_traceU_congr r hX hY hcard fun w ↦ 2 * (w : ℝ) - (#(blockUnion Y) : ℝ))

/-- Invariance of `traceParamBeta` under blockwise bijections between pairwise disjoint block
families. -/
theorem traceParamBeta_congr (r : ℕ) {X : Fin ℓ → Finset α} {Y : Fin ℓ → Finset β}
    (hX : Pairwise (Disjoint on X)) (hY : Pairwise (Disjoint on Y))
    (hcard : ∀ i, #(X i) = #(Y i)) :
    traceParamBeta r X = traceParamBeta r Y := by
  have hd : #(blockUnion X) = #(blockUnion Y) := by
    rw [card_blockUnion hX, card_blockUnion hY]
    exact sum_congr rfl fun i _ ↦ hcard i
  rw [traceParamBeta_def, traceParamBeta_def, hd, card_traceV_congr r hX hY hcard,
    sum_traceV_congr r hX hY hcard fun w ↦ 2 * (w : ℝ) - (#(blockUnion Y) : ℝ)]

end Invariance

section SnocRecurrences

variable {α : Type*} [DecidableEq α]

private lemma powerset_union_bijection {X₀ S : Finset α}
    {𝒯 : Finset (Finset α)} (h𝒯 : 𝒯 ⊆ (X₀ ∪ S).powerset) :
    𝒯 = (((X₀.powerset ×ˢ S.powerset).filter fun p ↦ p.1 ∪ p.2 ∈ 𝒯).image
      fun p ↦ p.1 ∪ p.2) := by
  ext Q
  simp only [mem_image, mem_filter, mem_product, mem_powerset]
  constructor
  · intro hQ
    have hQsub : Q ⊆ X₀ ∪ S := mem_powerset.mp (h𝒯 hQ)
    refine ⟨(Q ∩ X₀, Q ∩ S), ⟨⟨inter_subset_right, inter_subset_right⟩, ?_⟩, ?_⟩
    · have hun : Q ∩ X₀ ∪ Q ∩ S = Q := by
        rw [← inter_union_distrib_left, inter_eq_left.mpr hQsub]
      rwa [hun]
    · rw [← inter_union_distrib_left, inter_eq_left.mpr hQsub]
  · rintro ⟨⟨P, A⟩, ⟨_, hmem⟩, rfl⟩
    exact hmem

private lemma union_injOn_powerset_product {X₀ S : Finset α} (hdisj : Disjoint X₀ S) :
    Set.InjOn (fun p : Finset α × Finset α ↦ p.1 ∪ p.2)
      (X₀.powerset ×ˢ S.powerset : Set (Finset α × Finset α)) := by
  rintro ⟨P₁, A₁⟩ h₁ ⟨P₂, A₂⟩ h₂ heq
  simp only [Set.mem_prod, mem_coe, mem_powerset] at h₁ h₂
  dsimp only at heq
  have hP₁ : (P₁ ∪ A₁) ∩ X₀ = P₁ := by
    ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨hx, hxX⟩ ↦ hx.resolve_right fun hxA ↦ Finset.disjoint_left.mp hdisj hxX (h₁.2 hxA),
      fun hx ↦ ⟨Or.inl hx, h₁.1 hx⟩⟩
  have hP₂ : (P₂ ∪ A₂) ∩ X₀ = P₂ := by
    ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨hx, hxX⟩ ↦ hx.resolve_right fun hxA ↦ Finset.disjoint_left.mp hdisj hxX (h₂.2 hxA),
      fun hx ↦ ⟨Or.inl hx, h₂.1 hx⟩⟩
  have hA₁ : (P₁ ∪ A₁) ∩ S = A₁ := by
    ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_left fun hxP ↦ Finset.disjoint_left.mp hdisj (h₁.1 hxP) hxS,
      fun hx ↦ ⟨Or.inr hx, h₁.2 hx⟩⟩
  have hA₂ : (P₂ ∪ A₂) ∩ S = A₂ := by
    ext x
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨hx, hxS⟩ ↦ hx.resolve_left fun hxP ↦ Finset.disjoint_left.mp hdisj (h₂.1 hxP) hxS,
      fun hx ↦ ⟨Or.inr hx, h₂.2 hx⟩⟩
  exact Prod.ext (by rw [← hP₁, heq, hP₂]) (by rw [← hA₁, heq, hA₂])

private lemma traceV_snoc_decomp {ℓ : ℕ} (r : ℕ) {X : Fin ℓ → Finset α} {S : Finset α}
    (hXS : Disjoint (blockUnion X) S) :
    traceV r (Fin.snoc X S) =
        (traceV r X ×ˢ S.powerset.filter fun A ↦ r ≤ #(S \ A)).image (fun p ↦ p.1 ∪ p.2) ∧
      Set.InjOn (fun p : Finset α × Finset α ↦ p.1 ∪ p.2)
        ((traceV r X ×ˢ S.powerset.filter fun A ↦ r ≤ #(S \ A) :
          Finset (Finset α × Finset α)) : Set (Finset α × Finset α)) := by
  refine ⟨?_, ?_⟩
  · have hsub : traceV r (Fin.snoc X S) ⊆ (blockUnion X ∪ S).powerset := fun Q hQ ↦
      mem_powerset.mpr (blockUnion_snoc X S ▸ subset_blockUnion_of_mem_traceV hQ)
    rw [powerset_union_bijection hsub]
    congr 1
    ext ⟨P, A⟩
    simp only [mem_filter, mem_product, mem_powerset]
    constructor
    · rintro ⟨⟨hP, hA⟩, hmem⟩
      rw [mem_traceV_snoc_union hXS hP hA] at hmem
      exact ⟨hmem.1, hA, hmem.2⟩
    · rintro ⟨hPV, hA, hrA⟩
      have hP := subset_blockUnion_of_mem_traceV hPV
      exact ⟨⟨hP, hA⟩, (mem_traceV_snoc_union hXS hP hA).mpr ⟨hPV, hrA⟩⟩
  · refine (union_injOn_powerset_product hXS).mono ?_
    rintro ⟨P, A⟩ hPA
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_powerset] at hPA ⊢
    exact ⟨subset_blockUnion_of_mem_traceV hPA.1, hPA.2.1⟩

private lemma traceU_snoc_decomp {ℓ : ℕ} {r : ℕ} (hr : 1 ≤ r) {X : Fin ℓ → Finset α}
    {S : Finset α} (hXS : Disjoint (blockUnion X) S) :
    Disjoint (traceU r X ×ˢ S.powerset)
        (traceV r X ×ˢ S.powerset.filter fun A ↦ #(S \ A) < r - 1) ∧
      traceU r (Fin.snoc X S) =
        (traceU r X ×ˢ S.powerset ∪
            traceV r X ×ˢ S.powerset.filter fun A ↦ #(S \ A) < r - 1).image
          (fun p ↦ p.1 ∪ p.2) ∧
      Set.InjOn (fun p : Finset α × Finset α ↦ p.1 ∪ p.2)
        (((traceU r X ×ˢ S.powerset ∪
            traceV r X ×ˢ S.powerset.filter fun A ↦ #(S \ A) < r - 1 :
          Finset (Finset α × Finset α))) : Set (Finset α × Finset α)) := by
  have hSh_iff : ∀ A : Finset α, #(S \ A) + 2 ≤ r ↔ #(S \ A) < r - 1 := fun _ ↦ by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    rintro ⟨P, A⟩ h₁ h₂
    exact Finset.disjoint_left.mp (disjoint_traceU_traceV r X)
      (mem_product.mp h₁).1 (mem_product.mp h₂).1
  · have hsub : traceU r (Fin.snoc X S) ⊆ (blockUnion X ∪ S).powerset := fun Q hQ ↦
      mem_powerset.mpr (blockUnion_snoc X S ▸ subset_blockUnion_of_mem_traceU hQ)
    rw [powerset_union_bijection hsub]
    congr 1
    ext ⟨P, A⟩
    simp only [mem_filter, mem_product, mem_powerset, mem_union]
    constructor
    · rintro ⟨⟨hP, hA⟩, hmem⟩
      rw [mem_traceU_snoc_union hXS hP hA, hSh_iff] at hmem
      rcases hmem with hPU | ⟨hPV, hlt⟩
      · exact Or.inl ⟨hPU, hA⟩
      · exact Or.inr ⟨hPV, hA, hlt⟩
    · rintro (⟨hPU, hA⟩ | ⟨hPV, hA, hlt⟩)
      · have hP := subset_blockUnion_of_mem_traceU hPU
        exact ⟨⟨hP, hA⟩, (mem_traceU_snoc_union hXS hP hA).mpr (Or.inl hPU)⟩
      · have hP := subset_blockUnion_of_mem_traceV hPV
        exact ⟨⟨hP, hA⟩, (mem_traceU_snoc_union hXS hP hA).mpr
          (Or.inr ⟨hPV, (hSh_iff A).mpr hlt⟩)⟩
  · refine (union_injOn_powerset_product hXS).mono ?_
    rintro ⟨P, A⟩ hPA
    simp only [coe_union, Set.mem_union, coe_product, Set.mem_prod, mem_coe,
      mem_filter, mem_powerset] at hPA ⊢
    rcases hPA with ⟨hPU, hA⟩ | ⟨hPV, hA, _⟩
    · exact ⟨subset_blockUnion_of_mem_traceU hPU, hA⟩
    · exact ⟨subset_blockUnion_of_mem_traceV hPV, hA⟩

/-- Exact trace-family decomposition of $\mathcal{V}'$ when appending a disjoint block $S$:
$|\mathcal{V}'| = |\mathcal{V}| (2^{|S|} - D_{|S|})$. -/
theorem card_traceV_snoc {ℓ : ℕ} (r : ℕ) {X : Fin ℓ → Finset α} {S : Finset α}
    (hXS : Disjoint (blockUnion X) S) :
    #(traceV r (Fin.snoc X S)) = #(traceV r X) * (2 ^ #S - forkD r #S) := by
  obtain ⟨himg, hinj⟩ := traceV_snoc_decomp r hXS
  rw [himg, card_image_of_injOn hinj, card_product,
    card_filter_powerset_sdiff_ge_eq_two_pow_sub_forkD]

/-- Exact trace-family decomposition of $\mathcal{U}'$ when appending a disjoint block $S$ for
$r \ge 1$: $|\mathcal{U}'| = 2^{|S|} |\mathcal{U}| + H_{|S|} |\mathcal{V}|$. -/
theorem card_traceU_snoc {ℓ : ℕ} {r : ℕ} (hr : 1 ≤ r) {X : Fin ℓ → Finset α} {S : Finset α}
    (hXS : Disjoint (blockUnion X) S) :
    #(traceU r (Fin.snoc X S)) = 2 ^ #S * #(traceU r X) + forkH r #S * #(traceV r X) := by
  obtain ⟨hdisj_P, himg, hinj⟩ := traceU_snoc_decomp hr hXS
  rw [himg, card_image_of_injOn hinj, card_union_of_disjoint hdisj_P,
    card_product, card_product, card_powerset,
    card_filter_powerset_sdiff_lt_pred_eq_forkH]
  ring

/-- Block-snoc recurrence for `traceParamV`:
$v' = v (1 - 2^{-|S|} D_{|S|})$ whenever $S$ is disjoint from $X$. -/
theorem traceParamV_snoc {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α} {S : Finset α}
    (hXS : Disjoint (blockUnion X) S) :
    traceParamV r (Fin.snoc X S) =
      traceParamV r X * (1 - (2 : ℝ)⁻¹ ^ #S * (forkD r #S : ℝ)) := by
  have hcard_un : #(blockUnion (Fin.snoc X S)) = #(blockUnion X) + #S := by
    rw [blockUnion_snoc, card_union_of_disjoint hXS]
  have hD_le : forkD r #S ≤ 2 ^ #S := forkD_le_two_pow r #S
  rw [traceParamV_def, traceParamV_def, hcard_un, pow_add, card_traceV_snoc r hXS,
    Nat.cast_mul, Nat.cast_sub hD_le, Nat.cast_pow, Nat.cast_ofNat]
  have hcancel : (2 : ℝ)⁻¹ ^ #S * (2 : ℝ) ^ #S = 1 := by
    rw [← mul_pow]
    norm_num
  calc (2 : ℝ)⁻¹ ^ #(blockUnion X) * (2 : ℝ)⁻¹ ^ #S *
          ((#(traceV r X) : ℝ) * ((2 : ℝ) ^ #S - (forkD r #S : ℝ)))
      = ((2 : ℝ)⁻¹ ^ #(blockUnion X) * (#(traceV r X) : ℝ)) *
          ((2 : ℝ)⁻¹ ^ #S * (2 : ℝ) ^ #S - (2 : ℝ)⁻¹ ^ #S * (forkD r #S : ℝ)) := by ring
    _ = ((2 : ℝ)⁻¹ ^ #(blockUnion X) * (#(traceV r X) : ℝ)) *
          (1 - (2 : ℝ)⁻¹ ^ #S * (forkD r #S : ℝ)) := by rw [hcancel]

/-- Block-snoc recurrence for `traceParamU`:
$u' = u + v\,2^{-|S|} H_{|S|}$ for $r \ge 1$ and $S$ disjoint from $X$. -/
theorem traceParamU_snoc {ℓ : ℕ} {r : ℕ} (hr : 1 ≤ r) {X : Fin ℓ → Finset α} {S : Finset α}
    (hXS : Disjoint (blockUnion X) S) :
    traceParamU r (Fin.snoc X S) =
      traceParamU r X + traceParamV r X * (2 : ℝ)⁻¹ ^ #S * (forkH r #S : ℝ) := by
  have hcard_un : #(blockUnion (Fin.snoc X S)) = #(blockUnion X) + #S := by
    rw [blockUnion_snoc, card_union_of_disjoint hXS]
  have hcancel : (2 : ℝ)⁻¹ ^ #S * (2 : ℝ) ^ #S = 1 := by
    rw [← mul_pow]
    norm_num
  rw [traceParamU_def, traceParamU_def, traceParamV_def, hcard_un, pow_add,
    card_traceU_snoc hr hXS, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  calc (2 : ℝ)⁻¹ ^ #(blockUnion X) * (2 : ℝ)⁻¹ ^ #S *
          ((2 : ℝ) ^ #S * (#(traceU r X) : ℝ) + (forkH r #S : ℝ) * (#(traceV r X) : ℝ))
      = (2 : ℝ)⁻¹ ^ #(blockUnion X) * (#(traceU r X) : ℝ) * ((2 : ℝ)⁻¹ ^ #S * (2 : ℝ) ^ #S) +
          (2 : ℝ)⁻¹ ^ #(blockUnion X) * (#(traceV r X) : ℝ) * (2 : ℝ)⁻¹ ^ #S *
            (forkH r #S : ℝ) := by ring
    _ = (2 : ℝ)⁻¹ ^ #(blockUnion X) * (#(traceU r X) : ℝ) +
          (2 : ℝ)⁻¹ ^ #(blockUnion X) * (#(traceV r X) : ℝ) * (2 : ℝ)⁻¹ ^ #S *
            (forkH r #S : ℝ) := by rw [hcancel, mul_one]

/-- Block-snoc recurrence for `traceParamAlpha`:
$\alpha' = \alpha + v\,2^{-|S|} (\beta H_{|S|} + E_{|S|})$ when $r \ge 1$, every block of $X$ has
size at least $r$, and $S$ is disjoint from $X$. -/
theorem traceParamAlpha_snoc {ℓ : ℕ} {r : ℕ} (hr : 1 ≤ r) {X : Fin ℓ → Finset α}
    (hm : ∀ i, r ≤ #(X i)) {S : Finset α} (hXS : Disjoint (blockUnion X) S) :
    traceParamAlpha r (Fin.snoc X S) =
      traceParamAlpha r X +
        traceParamV r X * (2 : ℝ)⁻¹ ^ #S *
          (traceParamBeta r X * (forkH r #S : ℝ) + (forkE r #S : ℝ)) := by
  set d := #(blockUnion X)
  set m := #S
  have hcard_un : #(blockUnion (Fin.snoc X S)) = d + m := by
    rw [blockUnion_snoc, card_union_of_disjoint hXS]
  let Sh := S.powerset.filter fun A ↦ #(S \ A) < r - 1
  let P₁ := traceU r X ×ˢ S.powerset
  let P₂ := traceV r X ×ˢ Sh
  obtain ⟨hdisj_P, himg, hinj⟩ := traceU_snoc_decomp hr hXS
  have hsum_zero_real : ∑ A ∈ S.powerset, (2 * (#A : ℝ) - (m : ℝ)) = 0 := by
    have hz := congrArg (Int.cast (R := ℝ)) (sum_powerset_two_mul_card_sub_eq_zero S)
    simpa [m] using hz
  have hsum_E_real : ∑ A ∈ Sh, (2 * (#A : ℝ) - (m : ℝ)) = (forkE r m : ℝ) := by
    have he := congrArg (Int.cast (R := ℝ)) (sum_filter_powerset_sdiff_lt_pred_eq_forkE r S)
    simpa [Sh, m] using he
  have hcard_Sh : #Sh = forkH r m := card_filter_powerset_sdiff_lt_pred_eq_forkH r S
  have hsum_P₁ :
      ∑ p ∈ P₁, (2 * (#(p.1 ∪ p.2) : ℝ) - ((d + m : ℕ) : ℝ)) =
        (2 : ℝ) ^ m * ∑ P ∈ traceU r X, (2 * (#P : ℝ) - (d : ℝ)) := by
    rw [sum_product]
    have hinner : ∀ P ∈ traceU r X,
        ∑ A ∈ S.powerset, (2 * (#(P ∪ A) : ℝ) - ((d + m : ℕ) : ℝ)) =
          (2 : ℝ) ^ m * (2 * (#P : ℝ) - (d : ℝ)) := by
      intro P hPU
      have hsubP := subset_blockUnion_of_mem_traceU hPU
      have hrew : ∀ A ∈ S.powerset,
          2 * (#(P ∪ A) : ℝ) - ((d + m : ℕ) : ℝ) =
            (2 * (#P : ℝ) - (d : ℝ)) + (2 * (#A : ℝ) - (m : ℝ)) := by
        intro A hA
        have hdisj_PA : Disjoint P A := hXS.mono hsubP (mem_powerset.mp hA)
        rw [card_union_of_disjoint hdisj_PA, Nat.cast_add, Nat.cast_add]
        ring
      rw [sum_congr rfl hrew, sum_add_distrib, hsum_zero_real, add_zero, sum_const, card_powerset,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [sum_congr rfl hinner, ← mul_sum]
  have hV_ne : (#(traceV r X) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos.mpr (traceV_nonempty hm)).ne'
  have hsum_P₂ :
      ∑ p ∈ P₂, (2 * (#(p.1 ∪ p.2) : ℝ) - ((d + m : ℕ) : ℝ)) =
        (#(traceV r X) : ℝ) * (traceParamBeta r X * (forkH r m : ℝ) + (forkE r m : ℝ)) := by
    rw [sum_product]
    have hinner : ∀ P ∈ traceV r X,
        ∑ A ∈ Sh, (2 * (#(P ∪ A) : ℝ) - ((d + m : ℕ) : ℝ)) =
          (forkH r m : ℝ) * (2 * (#P : ℝ) - (d : ℝ)) + (forkE r m : ℝ) := by
      intro P hPV
      have hsubP := subset_blockUnion_of_mem_traceV hPV
      have hrew : ∀ A ∈ Sh,
          2 * (#(P ∪ A) : ℝ) - ((d + m : ℕ) : ℝ) =
            (2 * (#P : ℝ) - (d : ℝ)) + (2 * (#A : ℝ) - (m : ℝ)) := by
        intro A hA
        have hdisj_PA : Disjoint P A := hXS.mono hsubP (mem_powerset.mp (mem_filter.mp hA).1)
        rw [card_union_of_disjoint hdisj_PA, Nat.cast_add, Nat.cast_add]
        ring
      rw [sum_congr rfl hrew, sum_add_distrib, hsum_E_real, sum_const, hcard_Sh, nsmul_eq_mul]
    rw [sum_congr rfl hinner, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
      traceParamBeta_def]
    change (forkH r m : ℝ) * ∑ P ∈ traceV r X, (2 * (#P : ℝ) - (d : ℝ)) +
        (#(traceV r X) : ℝ) * (forkE r m : ℝ) =
      (#(traceV r X) : ℝ) *
        (((∑ P ∈ traceV r X, (2 * (#P : ℝ) - (d : ℝ))) / (#(traceV r X) : ℝ)) *
          (forkH r m : ℝ) + (forkE r m : ℝ))
    field_simp [hV_ne]
  have hcancel : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  rw [traceParamAlpha_def, hcard_un, himg, sum_image hinj, sum_union hdisj_P,
    hsum_P₁, hsum_P₂, traceParamAlpha_def, traceParamV_def, pow_add]
  change (2 : ℝ)⁻¹ ^ d * (2 : ℝ)⁻¹ ^ m *
        ((2 : ℝ) ^ m * ∑ P ∈ traceU r X, (2 * (#P : ℝ) - (d : ℝ)) +
          (#(traceV r X) : ℝ) * (traceParamBeta r X * (forkH r m : ℝ) + (forkE r m : ℝ))) =
      (2 : ℝ)⁻¹ ^ d * ∑ P ∈ traceU r X, (2 * (#P : ℝ) - (d : ℝ)) +
        ((2 : ℝ)⁻¹ ^ d * (#(traceV r X) : ℝ)) * (2 : ℝ)⁻¹ ^ m *
          (traceParamBeta r X * (forkH r m : ℝ) + (forkE r m : ℝ))
  calc (2 : ℝ)⁻¹ ^ d * (2 : ℝ)⁻¹ ^ m *
          ((2 : ℝ) ^ m * ∑ P ∈ traceU r X, (2 * (#P : ℝ) - (d : ℝ)) +
            (#(traceV r X) : ℝ) * (traceParamBeta r X * (forkH r m : ℝ) + (forkE r m : ℝ)))
      = ((2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m) *
          ((2 : ℝ)⁻¹ ^ d * ∑ P ∈ traceU r X, (2 * (#P : ℝ) - (d : ℝ))) +
          ((2 : ℝ)⁻¹ ^ d * (#(traceV r X) : ℝ)) * (2 : ℝ)⁻¹ ^ m *
            (traceParamBeta r X * (forkH r m : ℝ) + (forkE r m : ℝ)) := by ring
    _ = (2 : ℝ)⁻¹ ^ d * ∑ P ∈ traceU r X, (2 * (#P : ℝ) - (d : ℝ)) +
          ((2 : ℝ)⁻¹ ^ d * (#(traceV r X) : ℝ)) * (2 : ℝ)⁻¹ ^ m *
            (traceParamBeta r X * (forkH r m : ℝ) + (forkE r m : ℝ)) := by rw [hcancel, one_mul]

/-- Block-snoc recurrence for `traceParamBeta`:
$\beta' = \beta - \frac{G_{|S|}}{2^{|S|} - D_{|S|}}$ whenever every block of $X$ has size at least
$r$, $S$ is disjoint from $X$, and $|S| \ge r$. -/
theorem traceParamBeta_snoc {ℓ : ℕ} {r : ℕ} {X : Fin ℓ → Finset α}
    (hm : ∀ i, r ≤ #(X i)) {S : Finset α} (hXS : Disjoint (blockUnion X) S) (hS : r ≤ #S) :
    traceParamBeta r (Fin.snoc X S) =
      traceParamBeta r X - (forkG r #S : ℝ) / ((2 : ℝ) ^ #S - (forkD r #S : ℝ)) := by
  set d := #(blockUnion X)
  set m := #S
  have hcard_un : #(blockUnion (Fin.snoc X S)) = d + m := by
    rw [blockUnion_snoc, card_union_of_disjoint hXS]
  let Sr := S.powerset.filter fun A ↦ r ≤ #(S \ A)
  obtain ⟨himg, hinj⟩ := traceV_snoc_decomp r hXS
  have hcard_Sr : #Sr = 2 ^ m - forkD r m :=
    card_filter_powerset_sdiff_ge_eq_two_pow_sub_forkD r S
  have hD_lt : forkD r m < 2 ^ m := forkD_lt_two_pow hS
  have hSr_ne : ((2 : ℝ) ^ m - (forkD r m : ℝ)) ≠ 0 := by
    have : (forkD r m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hD_lt
    linarith
  have hV_ne : (#(traceV r X) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_pos.mpr (traceV_nonempty hm)).ne'
  have hsum_G_real : ∑ A ∈ Sr, (2 * (#A : ℝ) - (m : ℝ)) = -(forkG r m : ℝ) := by
    have hg := congrArg (Int.cast (R := ℝ)) (sum_filter_powerset_sdiff_ge_eq_neg_forkG r S)
    simpa [Sr, m] using hg
  have hsum_V' :
      ∑ Q ∈ traceV r (Fin.snoc X S), (2 * (#Q : ℝ) - ((d + m : ℕ) : ℝ)) =
        ((2 : ℝ) ^ m - (forkD r m : ℝ)) * ∑ P ∈ traceV r X, (2 * (#P : ℝ) - (d : ℝ)) -
          (#(traceV r X) : ℝ) * (forkG r m : ℝ) := by
    rw [himg, sum_image hinj, sum_product]
    have hinner : ∀ P ∈ traceV r X,
        ∑ A ∈ Sr, (2 * (#(P ∪ A) : ℝ) - ((d + m : ℕ) : ℝ)) =
          ((2 : ℝ) ^ m - (forkD r m : ℝ)) * (2 * (#P : ℝ) - (d : ℝ)) -
            (forkG r m : ℝ) := by
      intro P hPV
      have hsubP := subset_blockUnion_of_mem_traceV hPV
      have hrew : ∀ A ∈ Sr,
          2 * (#(P ∪ A) : ℝ) - ((d + m : ℕ) : ℝ) =
            (2 * (#P : ℝ) - (d : ℝ)) + (2 * (#A : ℝ) - (m : ℝ)) := by
        intro A hA
        have hdisj_PA : Disjoint P A := hXS.mono hsubP (mem_powerset.mp (mem_filter.mp hA).1)
        rw [card_union_of_disjoint hdisj_PA, Nat.cast_add, Nat.cast_add]
        ring
      rw [sum_congr rfl hrew, sum_add_distrib, hsum_G_real, sum_const, hcard_Sr, nsmul_eq_mul,
        Nat.cast_sub hD_lt.le, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [sum_congr rfl hinner, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [traceParamBeta_def, hcard_un, hsum_V', card_traceV_snoc r hXS, Nat.cast_mul,
    Nat.cast_sub hD_lt.le, Nat.cast_pow, Nat.cast_ofNat, traceParamBeta_def]
  change (((2 : ℝ) ^ m - (forkD r m : ℝ)) * ∑ P ∈ traceV r X, (2 * (#P : ℝ) - (d : ℝ)) -
          (#(traceV r X) : ℝ) * (forkG r m : ℝ)) /
        ((#(traceV r X) : ℝ) * ((2 : ℝ) ^ m - (forkD r m : ℝ))) =
      (∑ P ∈ traceV r X, (2 * (#P : ℝ) - (d : ℝ))) / (#(traceV r X) : ℝ) -
        (forkG r m : ℝ) / ((2 : ℝ) ^ m - (forkD r m : ℝ))
  field_simp [hV_ne, hSr_ne]

/-- Block-snoc drift bounds $0 < \beta - \beta' \le 2|S|\,2^{-|S|} D_{|S|}$ directly on finite block
families when $1 \le r \le |S|$, every block of $X$ has size at least $r$, $S$ is disjoint from $X$,
and $2^{-|S|} D_{|S|} \le 1 / 2$. -/
theorem traceParamBeta_snoc_drift_bounds {ℓ : ℕ} {r : ℕ} (hr : 1 ≤ r) {X : Fin ℓ → Finset α}
    (hm : ∀ i, r ≤ #(X i)) {S : Finset α} (hXS : Disjoint (blockUnion X) S) (hS : r ≤ #S)
    (hD_half : (2 : ℝ)⁻¹ ^ #S * (forkD r #S : ℝ) ≤ 1 / 2) :
    0 < traceParamBeta r X - traceParamBeta r (Fin.snoc X S) ∧
      traceParamBeta r X - traceParamBeta r (Fin.snoc X S) ≤
        2 * (#S : ℝ) * (2 : ℝ)⁻¹ ^ #S * (forkD r #S : ℝ) := by
  have heq : traceParamBeta r X - traceParamBeta r (Fin.snoc X S) =
      forkTupleBeta r [] - forkTupleBeta r ([] ++ [#S]) := by
    rw [traceParamBeta_snoc hm hXS hS, forkTupleBeta_append_singleton, forkTupleBeta_nil]
    ring
  rw [heq]
  exact forkTupleBeta_drift_bounds hr hS hD_half []

/-- Block-snoc coefficient increment formula directly on finite block families: when $r \ge 1$,
every block of $X$ has size at least $r$, and $S$ is disjoint from $X$,
$c_{r, \tau}' - c_{r, \tau} = (v - v')\,\rho_{r, \tau}(|S|, \beta)$. -/
theorem traceParamCoeff_snoc {ℓ : ℕ} {r : ℕ} (hr : 1 ≤ r) (τ : ℕ) {X : Fin ℓ → Finset α}
    (hm : ∀ i, r ≤ #(X i)) {S : Finset α} (hXS : Disjoint (blockUnion X) S) :
    traceParamCoeff r τ (Fin.snoc X S) - traceParamCoeff r τ X =
      (traceParamV r X - traceParamV r (Fin.snoc X S)) *
        forkRho r τ #S (traceParamBeta r X) := by
  have hDpos : (0 : ℝ) < (forkD r #S : ℝ) := Nat.cast_pos.mpr (forkD_pos hr #S)
  have hDne : (forkD r #S : ℝ) ≠ 0 := hDpos.ne'
  have hE : (forkE r #S : ℝ) = ((r : ℝ) - 1) * ((forkD r #S : ℝ) - (forkH r #S : ℝ)) := by
    have hEint := congrArg (Int.cast (R := ℝ)) (forkE_eq hr #S)
    have hDnat := congrArg (Nat.cast (R := ℝ)) (forkD_eq_forkH_add_choose hr #S)
    push_cast at hEint hDnat
    have hchoose : ((#S).choose (r - 1) : ℝ) = (forkD r #S : ℝ) - (forkH r #S : ℝ) := by
      linarith
    rw [hEint, hchoose]
  rw [traceParamCoeff_def, traceParamCoeff_def, traceParamAlpha_snoc hr hm hXS,
    traceParamU_snoc hr hXS, traceParamV_snoc hXS, forkRho_def, hE]
  field_simp [hDne]
  ring

end SnocRecurrences

section TupleAgreement

private lemma traceParams_eq_forkTupleParams {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    (m : List ℕ) (hm : ∀ k ∈ m, r ≤ k) (X : Fin m.length → Finset α)
    (hdisj : Pairwise (Disjoint on X)) (hcard : ∀ i : Fin m.length, #(X i) = m[i]) :
    (traceParamU r X, traceParamV r X, traceParamAlpha r X, traceParamBeta r X) =
      forkTupleParams r m := by
  induction m using List.reverseRecOn with
  | nil =>
    simp
  | append_singleton m₀ k ih =>
    have hm₀ : ∀ x ∈ m₀, r ≤ x := fun x hx ↦ hm x (List.mem_append_left _ hx)
    have hk : r ≤ k := hm k (by simp)
    let e : Fin (m₀.length + 1) ≃ Fin (m₀ ++ [k]).length :=
      finCongr (List.length_append.trans (by simp)).symm
    let X₀ : Fin m₀.length → Finset α := fun i ↦ X (e i.castSucc)
    let S : Finset α := X (e (Fin.last m₀.length))
    have hX₀_disj : Pairwise (Disjoint on X₀) := by
      intro i j hij
      exact hdisj (e.injective.ne ((Fin.castSucc_injective m₀.length).ne hij))
    have hX₀_card : ∀ i : Fin m₀.length, #(X₀ i) = m₀[i] := by
      intro i
      rw [hcard (e i.castSucc)]
      change (m₀ ++ [k])[i.val] = m₀[i.val]
      exact List.getElem_append_left i.isLt
    have hS_card : #S = k := by
      rw [hcard (e (Fin.last m₀.length))]
      change (m₀ ++ [k])[m₀.length] = k
      simp
    have hXS_disj : Disjoint (blockUnion X₀) S := by
      rw [blockUnion_def, disjoint_biUnion_left]
      intro i _
      exact hdisj (e.injective.ne (Fin.castSucc_ne_last i))
    have hm₀_blocks : ∀ i : Fin m₀.length, r ≤ #(X₀ i) := by
      intro i
      rw [hX₀_card i]
      exact hm₀ m₀[i] (List.getElem_mem _)
    let X' : Fin (m₀.length + 1) → Finset α := fun i ↦ X (e i)
    have hX'_eq_snoc : X' = Fin.snoc X₀ S := by
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [X', S]
      · intro j
        simp [X', X₀]
    have hbu_eq : blockUnion X = blockUnion X' := by
      ext x
      simp only [mem_blockUnion, X']
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩, fun ⟨j, hj⟩ ↦ ⟨e j, hj⟩⟩
    have hmiss_fwd : ∀ (j : Fin (m₀.length + 1)) (P : Finset α),
        blockMissing X' P j = blockMissing X P (e j) :=
      fun j P ↦ blockMissing_eq_of_eq (show X' j = X (e j) from rfl) P
    have hmiss_bwd : ∀ (i : Fin (m₀ ++ [k]).length) (P : Finset α),
        blockMissing X P i = blockMissing X' P (e.symm i) := fun i P ↦
      blockMissing_eq_of_eq (show X i = X' (e.symm i) by simp [X']) P
    have hU_eq : traceU r X = traceU r X' := by
      ext P
      simp only [mem_traceU, mem_traceUi, hbu_eq]
      constructor
      · rintro ⟨i, hPsub, hbefore, hle⟩
        refine ⟨e.symm i, hPsub, fun j hj ↦ ?_, ?_⟩
        · have hj' : e j < i := by
            simpa [Fin.lt_def, e] using hj
          rw [hmiss_fwd]
          exact hbefore (e j) hj'
        · rw [hmiss_fwd, show e (e.symm i) = i from e.apply_symm_apply i]
          exact hle
      · rintro ⟨j, hPsub, hbefore, hle⟩
        refine ⟨e j, hPsub, fun i hi ↦ ?_, ?_⟩
        · have hi' : e.symm i < j := by
            simpa [Fin.lt_def, e] using hi
          rw [hmiss_bwd]
          exact hbefore (e.symm i) hi'
        · rw [hmiss_bwd, e.symm_apply_apply j]
          exact hle
    have hV_eq : traceV r X = traceV r X' := by
      ext P
      simp only [mem_traceV, hbu_eq]
      refine and_congr_right' ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
      · rw [hmiss_fwd]
        exact h (e j)
      · rw [hmiss_bwd]
        exact h (e.symm i)
    have hpU : traceParamU r X = traceParamU r (Fin.snoc X₀ S) := by
      rw [← hX'_eq_snoc, traceParamU_def, traceParamU_def, hbu_eq, hU_eq]
    have hpV : traceParamV r X = traceParamV r (Fin.snoc X₀ S) := by
      rw [← hX'_eq_snoc, traceParamV_def, traceParamV_def, hbu_eq, hV_eq]
    have hpA : traceParamAlpha r X = traceParamAlpha r (Fin.snoc X₀ S) := by
      rw [← hX'_eq_snoc, traceParamAlpha_def, traceParamAlpha_def, hbu_eq, hU_eq]
    have hpB : traceParamBeta r X = traceParamBeta r (Fin.snoc X₀ S) := by
      rw [← hX'_eq_snoc, traceParamBeta_def, traceParamBeta_def, hbu_eq, hV_eq]
    have hih := ih hm₀ X₀ hX₀_disj hX₀_card
    have hU₀ : traceParamU r X₀ = (forkTupleParams r m₀).1 := congrArg Prod.fst hih
    have hV₀ : traceParamV r X₀ = (forkTupleParams r m₀).2.1 :=
      congrArg (fun p ↦ p.2.1) hih
    have hA₀ : traceParamAlpha r X₀ = (forkTupleParams r m₀).2.2.1 :=
      congrArg (fun p ↦ p.2.2.1) hih
    have hB₀ : traceParamBeta r X₀ = (forkTupleParams r m₀).2.2.2 :=
      congrArg (fun p ↦ p.2.2.2) hih
    rw [hpU, hpV, hpA, hpB, forkTupleParams_append_singleton, forkTupleStep_def,
      traceParamU_snoc hr hXS_disj, traceParamV_snoc hXS_disj,
      traceParamAlpha_snoc hr hm₀_blocks hXS_disj,
      traceParamBeta_snoc hm₀_blocks hXS_disj (hS_card ▸ hk),
      hS_card, hU₀, hV₀, hA₀, hB₀]

/-- For $r \ge 1$ and any pairwise disjoint blocks $X$ of sizes $\boldsymbol{m}$ with $m_i \ge r$,
`traceParamU r X = forkTupleU r m`. -/
theorem traceParamU_eq_forkTupleU {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    {m : List ℕ} (hm : ∀ k ∈ m, r ≤ k) {X : Fin m.length → Finset α}
    (hdisj : Pairwise (Disjoint on X)) (hcard : ∀ i : Fin m.length, #(X i) = m[i]) :
    traceParamU r X = forkTupleU r m := by
  rw [forkTupleU_def]
  exact congrArg Prod.fst (traceParams_eq_forkTupleParams hr m hm X hdisj hcard)

/-- For $r \ge 1$ and any pairwise disjoint blocks $X$ of sizes $\boldsymbol{m}$ with $m_i \ge r$,
`traceParamV r X = forkTupleV r m`. -/
theorem traceParamV_eq_forkTupleV {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    {m : List ℕ} (hm : ∀ k ∈ m, r ≤ k) {X : Fin m.length → Finset α}
    (hdisj : Pairwise (Disjoint on X)) (hcard : ∀ i : Fin m.length, #(X i) = m[i]) :
    traceParamV r X = forkTupleV r m := by
  rw [forkTupleV_def]
  exact congrArg (fun p ↦ p.2.1) (traceParams_eq_forkTupleParams hr m hm X hdisj hcard)

/-- For $r \ge 1$ and any pairwise disjoint blocks $X$ of sizes $\boldsymbol{m}$ with $m_i \ge r$,
`traceParamAlpha r X = forkTupleAlpha r m`. -/
theorem traceParamAlpha_eq_forkTupleAlpha {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    {m : List ℕ} (hm : ∀ k ∈ m, r ≤ k) {X : Fin m.length → Finset α}
    (hdisj : Pairwise (Disjoint on X)) (hcard : ∀ i : Fin m.length, #(X i) = m[i]) :
    traceParamAlpha r X = forkTupleAlpha r m := by
  rw [forkTupleAlpha_def]
  exact congrArg (fun p ↦ p.2.2.1) (traceParams_eq_forkTupleParams hr m hm X hdisj hcard)

/-- For $r \ge 1$ and any pairwise disjoint blocks $X$ of sizes $\boldsymbol{m}$ with $m_i \ge r$,
`traceParamBeta r X = forkTupleBeta r m`. -/
theorem traceParamBeta_eq_forkTupleBeta {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    {m : List ℕ} (hm : ∀ k ∈ m, r ≤ k) {X : Fin m.length → Finset α}
    (hdisj : Pairwise (Disjoint on X)) (hcard : ∀ i : Fin m.length, #(X i) = m[i]) :
    traceParamBeta r X = forkTupleBeta r m := by
  rw [forkTupleBeta_def]
  exact congrArg (fun p ↦ p.2.2.2) (traceParams_eq_forkTupleParams hr m hm X hdisj hcard)

/-- Agreement of the trace-sum coefficient `traceParamCoeff` with `forkTupleCoeff` on any pairwise
disjoint block realization of $\boldsymbol{m}$. -/
theorem traceParamCoeff_eq_forkTupleCoeff {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    (τ : ℕ) {m : List ℕ} (hm : ∀ k ∈ m, r ≤ k) {X : Fin m.length → Finset α}
    (hdisj : Pairwise (Disjoint on X)) (hcard : ∀ i : Fin m.length, #(X i) = m[i]) :
    traceParamCoeff r τ X = forkTupleCoeff r τ m := by
  rw [traceParamCoeff_def, forkTupleCoeff_def,
    traceParamAlpha_eq_forkTupleAlpha hr hm hdisj hcard,
    traceParamU_eq_forkTupleU hr hm hdisj hcard,
    traceParamV_eq_forkTupleV hr hm hdisj hcard]

end TupleAgreement

end Papers.arxiv_2609_30336
