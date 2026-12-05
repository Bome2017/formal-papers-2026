module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naihong Hu, Hong Ji, "Quantum MDS codes from complements of unions of finite-field subsets",
arXiv:2609.09943 (v1), https://arxiv.org/abs/2609.09943. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_09943.ComplementConstruction
public import Papers.arxiv_2609_09943.TraceVanishing

import Mathlib.FieldTheory.Finite.Basic

/-!
# Two-Subset Complement Families of Hermitian Self-Orthogonal GRS Codes

This module formalizes Sections 3.3–3.5 of Naihong Hu and Hong Ji, *"Quantum MDS codes from
complements of unions of finite-field subsets"* (`arXiv:2609.09943v1`), verified under standard
Lean axioms, together with shared combinatorial and polynomial evaluation lemmas for complement
locator sets.

Over a quadratic finite field `K` of odd base parameter `q` with `Fintype.card K = q ^ 2`, we
construct the first three explicit families of Hermitian self-orthogonal MDS GRS codes:
* **First family (Section 3.3)**: `firstLocatorSet K q N₀ N₁ D₀ D₁` removing unions of norm fibers
  and multiplicative cosets from `K \ {0}`, of length `firstLengthN1`;
* **Second family (Section 3.4)**: `secondLocatorSet K q C₁ D` removing unions of trace fibers over
  `insert 0 C₁` and multiplicative cosets over `D ⊆ unitNormSet K q \ {-1}` from `K`, of length
  `secondLengthN2`;
* **Third family (Section 3.5)**: `thirdLocatorSet K q C N` removing unions of trace fibers over
  `C ⊆ fqSet K q` and norm fibers over `N ⊆ fqUnitSet K q` from `K`, of length `thirdLengthN3`.

## Main declarations

* `Papers.arxiv_2609_09943.card_biUnion_inter_biUnion`,
  `Papers.arxiv_2609_09943.card_sdiff_union_three`,
  `Papers.arxiv_2609_09943.exists_grsCode_three_coset`,
  `Papers.arxiv_2609_09943.exists_grsCode_three_fq`: shared inclusion–exclusion and three-subset
  complement GRS packaging lemmas.
* `Papers.arxiv_2609_09943.firstLocatorSet`, `Papers.arxiv_2609_09943.firstLengthN1`,
  `Papers.arxiv_2609_09943.card_firstLocatorSet`,
  `Papers.arxiv_2609_09943.exists_first_family_hermitianSelfOrthogonal_grsCode`: first family.
* `Papers.arxiv_2609_09943.secondLocatorSet`, `Papers.arxiv_2609_09943.secondLengthN2`,
  `Papers.arxiv_2609_09943.card_secondLocatorSet`,
  `Papers.arxiv_2609_09943.exists_second_family_hermitianSelfOrthogonal_grsCode`: second family.
* `Papers.arxiv_2609_09943.thirdLocatorSet`, `Papers.arxiv_2609_09943.thirdIntersectionSigma`,
  `Papers.arxiv_2609_09943.thirdLengthN3`, `Papers.arxiv_2609_09943.card_thirdLocatorSet`,
  `Papers.arxiv_2609_09943.exists_third_family_hermitianSelfOrthogonal_grsCode`: third family.

## Source correspondence

* `hu-ji-2026.tex`:
  Section 3.3 (lines 461–518), Theorem 3.9 ↔
  `card_biUnion_normFiberU_inter_biUnion_cosetM`, `card_firstLocatorSet`,
  `exists_first_family_hermitianSelfOrthogonal_grsCode`;
  Section 3.4 (lines 519–562), Theorem 3.10 ↔
  `card_secondLocatorSet`, `exists_second_family_hermitianSelfOrthogonal_grsCode`;
  Section 3.5 (lines 563–609), Theorem 3.11 ↔
  `thirdIntersectionSigma_eq_sum`, `card_thirdLocatorSet`,
  `exists_third_family_hermitianSelfOrthogonal_grsCode`.

## Formalization notes

None.
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2609_09943

/-! ### Shared Combinatorial and Polynomial Helpers for Complement Locator Sets -/

section Helpers

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

omit [Field K] [Fintype K] in
/-- Cardinality of the intersection of two pairwise-disjoint `biUnion`s as a double sum. -/
theorem card_biUnion_inter_biUnion {α β : Type*} (I : Finset α) (J : Finset β)
    (f : α → Finset K) (g : β → Finset K)
    (hf : Set.PairwiseDisjoint (I : Set α) f) (hg : Set.PairwiseDisjoint (J : Set β) g) :
    (I.biUnion f ∩ J.biUnion g).card = ∑ a ∈ I, ∑ b ∈ J, (f a ∩ g b).card := by
  have hpw₁ : Set.PairwiseDisjoint (I : Set α) (fun a ↦ f a ∩ J.biUnion g) :=
    fun _ ha₁ _ ha₂ hne ↦ (hf ha₁ ha₂ hne).mono inf_le_left inf_le_left
  rw [Finset.biUnion_inter, Finset.card_biUnion hpw₁]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpw₂ : Set.PairwiseDisjoint (J : Set β) (fun b ↦ f a ∩ g b) :=
    fun _ hb₁ _ hb₂ hne ↦ (hg hb₁ hb₂ hne).mono inf_le_right inf_le_right
  rw [Finset.inter_biUnion, Finset.card_biUnion hpw₂]

omit [Field K] [Fintype K] in
private lemma card_sdiff_union_two {X B₁ B₂ : Finset K} (hB₁ : B₁ ⊆ X) (hB₂ : B₂ ⊆ X) :
    (X \ (B₁ ∪ B₂)).card = X.card + (B₁ ∩ B₂).card - (B₁.card + B₂.card) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hB₁ hB₂)
  have h2 := Finset.card_union_add_card_inter B₁ B₂
  omega

omit [Field K] [Fintype K] in
/-- Inclusion–exclusion cardinality formula for the complement `X \ (B₁ ∪ B₂ ∪ B₃)` of three
subsets of `X`. -/
theorem card_sdiff_union_three {X B₁ B₂ B₃ : Finset K}
    (hB₁ : B₁ ⊆ X) (hB₂ : B₂ ⊆ X) (hB₃ : B₃ ⊆ X) :
    (X \ (B₁ ∪ B₂ ∪ B₃)).card =
      X.card + (B₁ ∩ B₂).card + (B₁ ∩ B₃).card + (B₂ ∩ B₃).card -
        (B₁.card + B₂.card + B₃.card + (B₁ ∩ B₂ ∩ B₃).card) := by
  have h1 := Finset.card_sdiff_add_card_eq_card
    (Finset.union_subset (Finset.union_subset hB₁ hB₂) hB₃)
  have h2 := Finset.card_union_add_card_inter (B₁ ∪ B₂) B₃
  have h3 := Finset.card_union_add_card_inter B₁ B₂
  have h4 : ((B₁ ∪ B₂) ∩ B₃).card + (B₁ ∩ B₂ ∩ B₃).card = (B₁ ∩ B₃).card + (B₂ ∩ B₃).card := by
    have hd : (B₁ ∪ B₂) ∩ B₃ = (B₁ ∩ B₃) ∪ (B₂ ∩ B₃) := Finset.union_inter_distrib_right B₁ B₂ B₃
    have hi : (B₁ ∩ B₃) ∩ (B₂ ∩ B₃) = B₁ ∩ B₂ ∩ B₃ := by ext x; simp
    rw [hd, ← hi]; exact Finset.card_union_add_card_inter (B₁ ∩ B₃) (B₂ ∩ B₃)
  omega

/-- For `N ⊆ fqUnitSet K q`, `(N.biUnion (normFiberU K q)).card = N.card * (q + 1)`. -/
theorem card_biUnion_normFiberU (hK : Fintype.card K = q ^ 2) {N : Finset K}
    (hN : N ⊆ fqUnitSet K q) : (N.biUnion (normFiberU K q)).card = N.card * (q + 1) := by
  rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_normFiberU hne),
    Finset.sum_congr rfl (fun ν hν ↦ card_normFiberU hK (hN hν)), Finset.sum_const, smul_eq_mul]

/-- For `D ⊆ unitNormSet K q`, `(D.biUnion (cosetM K q)).card = D.card * (q - 1)`. -/
theorem card_biUnion_cosetM (hK : Fintype.card K = q ^ 2) {D : Finset K}
    (hD : D ⊆ unitNormSet K q) : (D.biUnion (cosetM K q)).card = D.card * (q - 1) := by
  rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_cosetM hne),
    Finset.sum_congr rfl (fun δ hδ ↦ card_cosetM hK (hD hδ)), Finset.sum_const, smul_eq_mul]

/-- For odd `q` and `C ⊆ fqSet K q`, `(C.biUnion (traceFiberL K q)).card = C.card * q`. -/
theorem card_biUnion_traceFiberL (hq : Odd q) (hK : Fintype.card K = q ^ 2) {C : Finset K}
    (hC : C ⊆ fqSet K q) : (C.biUnion (traceFiberL K q)).card = C.card * q := by
  rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_traceFiberL hne),
    Finset.sum_congr rfl (fun c hc ↦ card_traceFiberL hq hK (hC hc)), Finset.sum_const, smul_eq_mul]

/-- For odd `q`, `IsAntiFrobenius q ω`, and `E ⊆ fqSet K q`,
`(E.biUnion (twistedTraceFiberK K q ω)).card = E.card * q`. -/
theorem card_biUnion_twistedTraceFiberK (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {ω : K} (hω : IsAntiFrobenius q ω) {E : Finset K} (hE : E ⊆ fqSet K q) :
    (E.biUnion (twistedTraceFiberK K q ω)).card = E.card * q := by
  rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_twistedTraceFiberK hne),
    Finset.sum_congr rfl (fun e he ↦ card_twistedTraceFiberK hq hK hω (hE he)),
    Finset.sum_const, smul_eq_mul]

private lemma prod_mem_fqSet {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ fqSet K q) : (∏ i ∈ s, f i) ∈ fqSet K q := by
  rw [mem_fqSet, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i hi ↦ mem_fqSet.mp (hf i hi)

private lemma mul_mem_fqUnitSet {x y : K} (hx : x ∈ fqUnitSet K q) (hy : y ∈ fqUnitSet K q) :
    x * y ∈ fqUnitSet K q := by
  rw [mem_fqUnitSet] at hx hy ⊢
  exact ⟨mul_ne_zero hx.1 hy.1, by rw [mul_pow, hx.2, hy.2]⟩

private lemma eval_C_mul_vanishingPoly_mem_fqUnitSet {B : Finset K} {c : K} (hc : c ≠ 0)
    (hfq : ∀ α : K, c * (vanishingPoly B).eval α ∈ fqSet K q) {α : K} (hα : α ∉ B) :
    (C c * vanishingPoly B).eval α ∈ fqUnitSet K q := by
  rw [Polynomial.eval_mul, Polynomial.eval_C, mem_fqUnitSet]
  refine ⟨mul_ne_zero hc ?_, mem_fqSet.mp (hfq α)⟩
  rwa [ne_eq, eval_vanishingPoly_eq_zero_iff]

/-- Outside `N.biUnion (normFiberU K q)` (`N ⊆ fqUnitSet K q`), `C 1 * vanishingPoly` evaluates in
`fqUnitSet K q`. -/
theorem eval_vanishingPoly_biUnion_normFiberU_mem_fqUnitSet (hK : Fintype.card K = q ^ 2)
    {N : Finset K} (hN : N ⊆ fqUnitSet K q) {α : K} (hα : α ∉ N.biUnion (normFiberU K q)) :
    (C 1 * vanishingPoly (N.biUnion (normFiberU K q))).eval α ∈ fqUnitSet K q := by
  refine eval_C_mul_vanishingPoly_mem_fqUnitSet one_ne_zero (fun x ↦ ?_) hα
  rw [one_mul, vanishingPoly_biUnion_normFiberU hK hN, Polynomial.eval_prod]
  refine prod_mem_fqSet N _ fun ν hν ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [← normQ_def]
  exact sub_mem_fqSet hK (normQ_mem_fqSet hK x) (mem_fqSet.mpr (mem_fqUnitSet.mp (hN hν)).2)

/-- Outside `C.biUnion (traceFiberL K q)` (`C ⊆ fqSet K q`), `C 1 * vanishingPoly` evaluates in
`fqUnitSet K q`. -/
theorem eval_vanishingPoly_biUnion_traceFiberL_mem_fqUnitSet (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {C : Finset K} (hC : C ⊆ fqSet K q) {α : K}
    (hα : α ∉ C.biUnion (traceFiberL K q)) :
    (Polynomial.C 1 * vanishingPoly (C.biUnion (traceFiberL K q))).eval α ∈ fqUnitSet K q := by
  refine eval_C_mul_vanishingPoly_mem_fqUnitSet one_ne_zero (fun x ↦ ?_) hα
  rw [one_mul, vanishingPoly_biUnion_traceFiberL hq hK hC, Polynomial.eval_prod]
  refine prod_mem_fqSet C _ fun c hc ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C]
  rw [add_comm (x ^ q) x, ← traceQ_def]
  exact sub_mem_fqSet hK (traceQ_mem_fqSet hK x) (hC hc)

/-- Outside `E.biUnion (twistedTraceFiberK K q ω)` (`E ⊆ fqSet K q`),
`C (ω ^ E.card) * vanishingPoly` evaluates in `fqUnitSet K q`. -/
theorem eval_vanishingPoly_biUnion_twistedTraceFiberK_mem_fqUnitSet (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {ω : K} (hω : IsAntiFrobenius q ω) {E : Finset K}
    (hE : E ⊆ fqSet K q) {α : K} (hα : α ∉ E.biUnion (twistedTraceFiberK K q ω)) :
    (C (ω ^ E.card) * vanishingPoly (E.biUnion (twistedTraceFiberK K q ω))).eval α ∈
      fqUnitSet K q := by
  refine eval_C_mul_vanishingPoly_mem_fqUnitSet (pow_ne_zero E.card hω.ne_zero) (fun x ↦ ?_) hα
  rw [vanishingPoly_biUnion_twistedTraceFiberK hq hK hω hE, Polynomial.eval_prod,
    ← Finset.prod_const ω, ← Finset.prod_mul_distrib]
  refine prod_mem_fqSet E _ fun e he ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hmul : ω * (x ^ q - x - e / ω) = traceQ q (-ω * x) - e := by
    rw [traceQ_neg_mul_eq_of_isAntiFrobenius hq hω, mul_sub, mul_div_cancel₀ e hω.ne_zero]
  rw [hmul]
  exact sub_mem_fqSet hK (traceQ_mem_fqSet hK (-ω * x)) (hE he)

/-- Evaluating `C 1 * vanishingPoly ∅` at any `α : K` yields `1 ∈ fqUnitSet K q`. -/
theorem eval_vanishingPoly_empty_mem_fqUnitSet (α : K) :
    (C 1 * vanishingPoly (∅ : Finset K)).eval α ∈ fqUnitSet K q := by
  simp [vanishingPoly_def, mem_fqUnitSet]

omit [Field K] [Fintype K] in
private lemma biUnion_fin_three (B₁ B₂ B₃ : Finset K) :
    (Finset.univ : Finset (Fin 3)).biUnion ![B₁, B₂, B₃] = B₁ ∪ B₂ ∪ B₃ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
    Fin.exists_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, or_false, Finset.mem_union]
  tauto

/-- Three-subset `𝔽_q*`-coset packaging of `exists_hermitianSelfOrthogonal_grsCode_coset_product`
for locator sets of the form `A = X \ (B₁ ∪ B₂ ∪ D.biUnion (cosetM K q))`. -/
theorem exists_grsCode_three_coset (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {X : Finset K} (hX : X = Finset.univ ∨ X = Finset.univ.erase 0)
    {A B₁ B₂ D : Finset K} (hA : A = X \ (B₁ ∪ B₂ ∪ D.biUnion (cosetM K q)))
    {N : ℕ} (hN : A.card = N) (hB₁ : B₁ ⊆ X) (hB₂ : B₂ ⊆ X)
    (hD : D ⊆ unitNormSet K q) (hb : 1 ≤ D.card) {c₁ c₂ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcard_pos : 0 < N) (h0A : (0 : K) ∉ A)
    (hH₁ : ∀ α, α ∉ B₁ → (C c₁ * vanishingPoly B₁).eval α ∈ fqUnitSet K q)
    (hH₂ : ∀ α, α ∉ B₂ → (C c₂ * vanishingPoly B₂).eval α ∈ fqUnitSet K q)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_deg : (q + 1) * k + D.card * q + (B₁.card + B₂.card) ≤ q ^ 2 + q - 1) :
    ∃ v : A → Kˣ,
      Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK)
        (TauCeti.grsCode (Subtype.val : A → K) v k) ∧
      TauCeti.IsMDS (TauCeti.grsCode (Subtype.val : A → K) v k) ∧
      A.card = N ∧
      Module.finrank K (TauCeti.grsCode (Subtype.val : A → K) v k) = k ∧
      (TauCeti.grsCode (Subtype.val : A → K) v k : Set (A → K)).hammingMinDist = N - k + 1 := by
  subst hA; subst hN
  let B : Fin 3 → Finset K := ![B₁, B₂, D.biUnion (cosetM K q)]
  let c : Fin 3 → K := ![c₁, c₂, 1]
  have hU : (Finset.univ : Finset (Fin 3)).biUnion B = B₁ ∪ B₂ ∪ D.biUnion (cosetM K q) :=
    biUnion_fin_three B₁ B₂ (D.biUnion (cosetM K q))
  have hB₃ : D.biUnion (cosetM K q) ⊆ X := Finset.biUnion_subset.mpr fun δ _ ↦ by
    rcases hX with rfl | rfl <;> [exact Finset.subset_univ _; exact subset_univ_erase_zero_cosetM δ]
  have hBX : ∀ i ∈ (Finset.univ : Finset (Fin 3)), B i ⊆ X := fun i _ ↦ by
    fin_cases i <;> [exact hB₁; exact hB₂; exact hB₃]
  have hBne : (Finset.univ : Finset (Fin 3)).biUnion B ≠ X := by
    rw [hU]; rintro h; rw [h, Finset.sdiff_self, Finset.card_empty] at hcard_pos
    exact lt_irrefl 0 hcard_pos
  have hc : ∀ i ∈ (Finset.univ : Finset (Fin 3)), c i ≠ 0 := fun i _ ↦ by
    fin_cases i <;> [exact hc₁; exact hc₂; exact one_ne_zero]
  let H : K[X] := (C c₁ * vanishingPoly B₁) * (C c₂ * vanishingPoly B₂)
  have hP : (∏ i : Fin 3, C (c i) * vanishingPoly (B i)) = H * cosetPolyQ q D := by
    rw [Fin.prod_univ_three]; dsimp [B, c, H]
    rw [map_one, one_mul, vanishingPoly_biUnion_cosetM hK hD, cosetPolyQ_def]
  have hH_eval : ∀ α ∈ X \ (Finset.univ : Finset (Fin 3)).biUnion B, H.eval α ∈ fqUnitSet K q := by
    intro α hα
    rw [hU, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or, not_or] at hα
    rw [Polynomial.eval_mul]; exact mul_mem_fqUnitSet (hH₁ α hα.2.1.1) (hH₂ α hα.2.1.2)
  have hH_deg : H.natDegree = B₁.card + B₂.card := by
    have hne₁ := mul_ne_zero (Polynomial.C_ne_zero.mpr hc₁) (monic_vanishingPoly B₁).ne_zero
    have hne₂ := mul_ne_zero (Polynomial.C_ne_zero.mpr hc₂) (monic_vanishingPoly B₂).ne_zero
    rw [Polynomial.natDegree_mul hne₁ hne₂, Polynomial.natDegree_C_mul hc₁,
      Polynomial.natDegree_C_mul hc₂, natDegree_vanishingPoly, natDegree_vanishingPoly]
  have hmain := exists_hermitianSelfOrthogonal_grsCode_coset_product hq hK hX Finset.univ B hBX
    hBne c hc (by rwa [hU]) hD hb hP hH_eval hk1 (by rwa [hH_deg])
  rw [hU] at hmain
  obtain ⟨v, hso, hmds, hfin, hdist⟩ := hmain
  exact ⟨v, hso, hmds, rfl, hfin, hdist⟩

/-- Three-subset `𝔽_q*`-valued packaging of `exists_hermitianSelfOrthogonal_grsCode_general` (with
`m = 0` and `γ = 1`) for locator sets of the form `A = Finset.univ \ (B₁ ∪ B₂ ∪ B₃)`. -/
theorem exists_grsCode_three_fq (hK : Fintype.card K = q ^ 2)
    {A B₁ B₂ B₃ : Finset K} (hA : A = Finset.univ \ (B₁ ∪ B₂ ∪ B₃))
    {N : ℕ} (hN : A.card = N) {c₁ c₂ c₃ : K} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hH₁ : ∀ α, α ∉ B₁ → (C c₁ * vanishingPoly B₁).eval α ∈ fqUnitSet K q)
    (hH₂ : ∀ α, α ∉ B₂ → (C c₂ * vanishingPoly B₂).eval α ∈ fqUnitSet K q)
    (hH₃ : ∀ α, α ∉ B₃ → (C c₃ * vanishingPoly B₃).eval α ∈ fqUnitSet K q)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_deg : (q + 1) * k + (B₁.card + B₂.card + B₃.card) ≤ q ^ 2 + q - 1) :
    ∃ v : A → Kˣ,
      Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK)
        (TauCeti.grsCode (Subtype.val : A → K) v k) ∧
      TauCeti.IsMDS (TauCeti.grsCode (Subtype.val : A → K) v k) ∧
      A.card = N ∧
      Module.finrank K (TauCeti.grsCode (Subtype.val : A → K) v k) = k ∧
      (TauCeti.grsCode (Subtype.val : A → K) v k : Set (A → K)).hammingMinDist = N - k + 1 := by
  subst hA; subst hN
  let B : Fin 3 → Finset K := ![B₁, B₂, B₃]
  let c : Fin 3 → K := ![c₁, c₂, c₃]
  have hU : (Finset.univ : Finset (Fin 3)).biUnion B = B₁ ∪ B₂ ∪ B₃ := biUnion_fin_three B₁ B₂ B₃
  have hBX : ∀ i ∈ (Finset.univ : Finset (Fin 3)), B i ⊆ Finset.univ :=
    fun _ _ ↦ Finset.subset_univ _
  have hc : ∀ i ∈ (Finset.univ : Finset (Fin 3)), c i ≠ 0 := fun i _ ↦ by
    fin_cases i <;> [exact hc₁; exact hc₂; exact hc₃]
  have hG_mem : ∀ α ∈ (Finset.univ : Finset K) \ (Finset.univ : Finset (Fin 3)).biUnion B,
      (Polynomial.X ^ 0 * ∏ i : Fin 3, C (c i) * vanishingPoly (B i)).eval α ∈ fqUnitSet K q := by
    intro α hα
    rw [hU, Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, not_or, not_or] at hα
    rw [pow_zero, one_mul, Fin.prod_univ_three, Polynomial.eval_mul, Polynomial.eval_mul]
    exact mul_mem_fqUnitSet (mul_mem_fqUnitSet (hH₁ α hα.2.1.1) (hH₂ α hα.2.1.2)) (hH₃ α hα.2.2)
  have hP_deg : (∏ i : Fin 3, C (c i) * vanishingPoly (B i)).natDegree =
      B₁.card + B₂.card + B₃.card := by
    rw [Fin.prod_univ_three]; dsimp [B, c]
    have hne₁ := mul_ne_zero (Polynomial.C_ne_zero.mpr hc₁) (monic_vanishingPoly B₁).ne_zero
    have hne₂ := mul_ne_zero (Polynomial.C_ne_zero.mpr hc₂) (monic_vanishingPoly B₂).ne_zero
    have hne₃ := mul_ne_zero (Polynomial.C_ne_zero.mpr hc₃) (monic_vanishingPoly B₃).ne_zero
    rw [Polynomial.natDegree_mul (mul_ne_zero hne₁ hne₂) hne₃, Polynomial.natDegree_mul hne₁ hne₂,
      Polynomial.natDegree_C_mul hc₁, Polynomial.natDegree_C_mul hc₂,
      Polynomial.natDegree_C_mul hc₃,
      natDegree_vanishingPoly, natDegree_vanishingPoly, natDegree_vanishingPoly]
  have hmain := exists_hermitianSelfOrthogonal_grsCode_general hK (Or.inl rfl) Finset.univ B hBX
    c hc (by simp) one_mem_unitNormSet
    (fun α hα ↦ (mem_fqUnitSet.mp (hG_mem α hα)).1)
    (fun α hα ↦ by rw [one_mul]; exact (mem_fqUnitSet.mp (hG_mem α hα)).2)
    hk1 (by rw [add_zero, hP_deg]; exact hk_deg)
  rw [hU] at hmain
  obtain ⟨v, hso, hmds, hfin, hdist⟩ := hmain
  exact ⟨v, hso, hmds, rfl, hfin, hdist⟩

end Helpers

/-! ### Section 3.3: The First Family of Hermitian Self-Orthogonal GRS Codes -/

/-- The locator set `A = (K \ {0}) \ (B_U ∪ B_M)` for the first family of Hermitian self-orthogonal
GRS codes, where `B_U = ⋃_{ν ∈ N₀ ∪ N₁} 𝒰_ν` and `B_M = ⋃_{δ ∈ D₀ ∪ D₁} M_δ`. -/
def firstLocatorSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (N₀ N₁ D₀ D₁ : Finset K) : Finset K :=
  Finset.univ.erase 0 \
    (((N₀ ∪ N₁).biUnion (normFiberU K q)) ∪ ((D₀ ∪ D₁).biUnion (cosetM K q)))
/-- Defining equation for `firstLocatorSet`. -/
theorem firstLocatorSet_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (N₀ N₁ D₀ D₁ : Finset K) :
    firstLocatorSet K q N₀ N₁ D₀ D₁ =
      Finset.univ.erase 0 \
        (((N₀ ∪ N₁).biUnion (normFiberU K q)) ∪ ((D₀ ∪ D₁).biUnion (cosetM K q))) := (rfl)

/-- The code length
`N_1 = q^2 - 1 + 2(a_0 b_0 + a_1 b_1) - ((a_0 + a_1)(q + 1) + (b_0 + b_1)(q - 1))`
of the first family of Hermitian self-orthogonal GRS codes. -/
def firstLengthN1 (q a₀ a₁ b₀ b₁ : ℕ) : ℕ :=
  q ^ 2 - 1 + 2 * (a₀ * b₀ + a₁ * b₁) - ((a₀ + a₁) * (q + 1) + (b₀ + b₁) * (q - 1))
/-- Defining equation for `firstLengthN1`. -/
theorem firstLengthN1_def (q a₀ a₁ b₀ b₁ : ℕ) :
    firstLengthN1 q a₀ a₁ b₀ b₁ =
      q ^ 2 - 1 + 2 * (a₀ * b₀ + a₁ * b₁) -
        ((a₀ + a₁) * (q + 1) + (b₀ + b₁) * (q - 1)) := (rfl)

/-- Integer cast expansion of `firstLengthN1 q a₀ a₁ b₀ b₁` when `1 ≤ q` and
`(a₀ + a₁) + (b₀ + b₁) ≤ q - 1`. -/
theorem cast_firstLengthN1 {q a₀ a₁ b₀ b₁ : ℕ} (hq : 1 ≤ q)
    (hab : (a₀ + a₁) + (b₀ + b₁) ≤ q - 1) :
    (firstLengthN1 q a₀ a₁ b₀ b₁ : ℤ) =
      (q : ℤ) ^ 2 - 1 - ((a₀ + a₁ : ℕ) : ℤ) * ((q : ℤ) + 1) -
        ((b₀ + b₁ : ℕ) : ℤ) * ((q : ℤ) - 1) + 2 * ((a₀ * b₀ + a₁ * b₁ : ℕ) : ℤ) := by
  have hmul : ((a₀ + a₁) + (b₀ + b₁)) * (q + 1) ≤ (q - 1) * (q + 1) :=
    Nat.mul_le_mul_right (q + 1) hab
  have hsq : (q - 1) * (q + 1) = q ^ 2 - 1 := by rw [mul_comm, ← Nat.sq_sub_sq, one_pow]
  have hsub : (b₀ + b₁) * (q - 1) ≤ (b₀ + b₁) * (q + 1) :=
    Nat.mul_le_mul_left (b₀ + b₁) (by omega)
  have hadd : (a₀ + a₁) * (q + 1) + (b₀ + b₁) * (q + 1) =
      ((a₀ + a₁) + (b₀ + b₁)) * (q + 1) := by ring
  have hle : (a₀ + a₁) * (q + 1) + (b₀ + b₁) * (q - 1) ≤
      q ^ 2 - 1 + 2 * (a₀ * b₀ + a₁ * b₁) := by omega
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  rw [firstLengthN1_def, Nat.cast_sub hle, Nat.cast_add, Nat.cast_sub hq2]
  push_cast [hq]; ring

section FirstFamily

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- Membership in `firstLocatorSet K q N₀ N₁ D₀ D₁`. -/
@[simp, grind =] theorem mem_firstLocatorSet {N₀ N₁ D₀ D₁ : Finset K} {x : K} :
    x ∈ firstLocatorSet K q N₀ N₁ D₀ D₁ ↔
      x ≠ 0 ∧ x ∉ (N₀ ∪ N₁).biUnion (normFiberU K q) ∧ x ∉ (D₀ ∪ D₁).biUnion (cosetM K q) := by
  simp [firstLocatorSet]

/-- For odd `q` on `K` of cardinality `q ^ 2`, `|B_U ∩ B_M| = 2 * (|N₀| |D₀| + |N₁| |D₁|)`. -/
theorem card_biUnion_normFiberU_inter_biUnion_cosetM (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {N₀ N₁ D₀ D₁ : Finset K} (hN₀ : N₀ ⊆ fqSquareUnits K q)
    (hN₁ : N₁ ⊆ fqNonsquareUnits K q) (hD₀ : D₀ ⊆ unitNormEven K q)
    (hD₁ : D₁ ⊆ unitNormOdd K q) :
    (((N₀ ∪ N₁).biUnion (normFiberU K q)) ∩ ((D₀ ∪ D₁).biUnion (cosetM K q))).card =
      2 * (N₀.card * D₀.card + N₁.card * D₁.card) := by
  have hdN : Disjoint N₀ N₁ := disjoint_fqSquareUnits_fqNonsquareUnits.mono hN₀ hN₁
  have hdD : Disjoint D₀ D₁ := disjoint_unitNormEven_unitNormOdd.mono hD₀ hD₁
  rw [card_biUnion_inter_biUnion (N₀ ∪ N₁) (D₀ ∪ D₁) (normFiberU K q) (cosetM K q)
    (fun _ _ _ _ hne ↦ disjoint_normFiberU hne) (fun _ _ _ _ hne ↦ disjoint_cosetM hne),
    Finset.sum_union hdN]
  have hsum₀ : ∑ ν ∈ N₀, ∑ δ ∈ D₀ ∪ D₁, (normFiberU K q ν ∩ cosetM K q δ).card =
      N₀.card * (D₀.card * 2) := by
    have hterm : ∀ ν ∈ N₀, ∑ δ ∈ D₀ ∪ D₁, (normFiberU K q ν ∩ cosetM K q δ).card =
        D₀.card * 2 := fun ν hν ↦ by
      rw [Finset.sum_union hdD]
      have h00 : ∑ δ ∈ D₀, (normFiberU K q ν ∩ cosetM K q δ).card = D₀.card * 2 := by
        rw [Finset.sum_congr rfl fun δ hδ ↦
          card_normFiberU_inter_cosetM_of_square_even hq hK (hN₀ hν) (hD₀ hδ),
          Finset.sum_const, smul_eq_mul]
      have h01 : ∑ δ ∈ D₁, (normFiberU K q ν ∩ cosetM K q δ).card = 0 :=
        Finset.sum_eq_zero fun δ hδ ↦ by
          rw [normFiberU_inter_cosetM_of_square_odd hq hK (hN₀ hν) (hD₁ hδ), Finset.card_empty]
      rw [h00, h01, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hsum₁ : ∑ ν ∈ N₁, ∑ δ ∈ D₀ ∪ D₁, (normFiberU K q ν ∩ cosetM K q δ).card =
      N₁.card * (D₁.card * 2) := by
    have hterm : ∀ ν ∈ N₁, ∑ δ ∈ D₀ ∪ D₁, (normFiberU K q ν ∩ cosetM K q δ).card =
        D₁.card * 2 := fun ν hν ↦ by
      rw [Finset.sum_union hdD]
      have h10 : ∑ δ ∈ D₀, (normFiberU K q ν ∩ cosetM K q δ).card = 0 :=
        Finset.sum_eq_zero fun δ hδ ↦ by
          rw [normFiberU_inter_cosetM_of_nonsquare_even hq hK (hN₁ hν) (hD₀ hδ), Finset.card_empty]
      have h11 : ∑ δ ∈ D₁, (normFiberU K q ν ∩ cosetM K q δ).card = D₁.card * 2 := by
        rw [Finset.sum_congr rfl fun δ hδ ↦
          card_normFiberU_inter_cosetM_of_nonsquare_odd hq hK (hN₁ hν) (hD₁ hδ),
          Finset.sum_const, smul_eq_mul]
      rw [h10, h11, zero_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [hsum₀, hsum₁]; ring

/-- `(firstLocatorSet K q N₀ N₁ D₀ D₁).card = firstLengthN1 q N₀.card N₁.card D₀.card D₁.card`. -/
theorem card_firstLocatorSet (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {N₀ N₁ D₀ D₁ : Finset K} (hN₀ : N₀ ⊆ fqSquareUnits K q)
    (hN₁ : N₁ ⊆ fqNonsquareUnits K q) (hD₀ : D₀ ⊆ unitNormEven K q)
    (hD₁ : D₁ ⊆ unitNormOdd K q) :
    (firstLocatorSet K q N₀ N₁ D₀ D₁).card =
      firstLengthN1 q N₀.card N₁.card D₀.card D₁.card := by
  have hdN : Disjoint N₀ N₁ := disjoint_fqSquareUnits_fqNonsquareUnits.mono hN₀ hN₁
  have hdD : Disjoint D₀ D₁ := disjoint_unitNormEven_unitNormOdd.mono hD₀ hD₁
  have hN_sub : N₀ ∪ N₁ ⊆ fqUnitSet K q :=
    Finset.union_subset (hN₀.trans fqSquareUnits_subset_fqUnitSet)
      (hN₁.trans fqNonsquareUnits_subset_fqUnitSet)
  have hD_sub : D₀ ∪ D₁ ⊆ unitNormSet K q :=
    Finset.union_subset (hD₀.trans unitNormEven_subset_unitNormSet)
      (hD₁.trans unitNormOdd_subset_unitNormSet)
  have hBU_sub : (N₀ ∪ N₁).biUnion (normFiberU K q) ⊆ (Finset.univ : Finset K).erase 0 :=
    Finset.biUnion_subset.mpr fun ν _ ↦ subset_univ_erase_zero_normFiberU ν
  have hBM_sub : (D₀ ∪ D₁).biUnion (cosetM K q) ⊆ (Finset.univ : Finset K).erase 0 :=
    Finset.biUnion_subset.mpr fun δ _ ↦ subset_univ_erase_zero_cosetM δ
  rw [firstLocatorSet_def, card_sdiff_union_two hBU_sub hBM_sub,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hK,
    card_biUnion_normFiberU_inter_biUnion_cosetM hq hK hN₀ hN₁ hD₀ hD₁,
    card_biUnion_normFiberU hK hN_sub, card_biUnion_cosetM hK hD_sub,
    Finset.card_union_of_disjoint hdN, Finset.card_union_of_disjoint hdD, firstLengthN1_def]

/-- First family of Hermitian self-orthogonal MDS GRS codes: for `N₀ ⊆ fqSquareUnits K q`,
`N₁ ⊆ fqNonsquareUnits K q`, `D₀ ⊆ unitNormEven K q`, and `D₁ ⊆ unitNormOdd K q` with
`1 ≤ D₀.card + D₁.card` and `(N₀.card + N₁.card) + (D₀.card + D₁.card) ≤ q - 1`, every dimension
`1 ≤ k ≤ q - (N₀.card + N₁.card) - (D₀.card + D₁.card)` admits column multipliers `v` making the
GRS code over `firstLocatorSet K q N₀ N₁ D₀ D₁` a Hermitian self-orthogonal
`[N_1, k, N_1 - k + 1]_{q^2}` MDS code. -/
theorem exists_first_family_hermitianSelfOrthogonal_grsCode (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {N₀ N₁ D₀ D₁ : Finset K}
    (hN₀ : N₀ ⊆ fqSquareUnits K q) (hN₁ : N₁ ⊆ fqNonsquareUnits K q)
    (hD₀ : D₀ ⊆ unitNormEven K q) (hD₁ : D₁ ⊆ unitNormOdd K q)
    (hb : 1 ≤ D₀.card + D₁.card)
    (hab : (N₀.card + N₁.card) + (D₀.card + D₁.card) ≤ q - 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ q - (N₀.card + N₁.card) - (D₀.card + D₁.card)) :
    ∃ v : (firstLocatorSet K q N₀ N₁ D₀ D₁) → Kˣ,
      Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK)
        (TauCeti.grsCode (Subtype.val : (firstLocatorSet K q N₀ N₁ D₀ D₁) → K) v k) ∧
      TauCeti.IsMDS
        (TauCeti.grsCode (Subtype.val : (firstLocatorSet K q N₀ N₁ D₀ D₁) → K) v k) ∧
      (firstLocatorSet K q N₀ N₁ D₀ D₁).card =
        firstLengthN1 q N₀.card N₁.card D₀.card D₁.card ∧
      Module.finrank K
        (TauCeti.grsCode (Subtype.val : (firstLocatorSet K q N₀ N₁ D₀ D₁) → K) v k) = k ∧
      (TauCeti.grsCode (Subtype.val : (firstLocatorSet K q N₀ N₁ D₀ D₁) → K) v k :
        Set ((firstLocatorSet K q N₀ N₁ D₀ D₁) → K)).hammingMinDist =
        firstLengthN1 q N₀.card N₁.card D₀.card D₁.card - k + 1 := by
  have hq1 : 1 < q := one_lt_q_of_card_eq_sq hK
  have hdN : Disjoint N₀ N₁ := disjoint_fqSquareUnits_fqNonsquareUnits.mono hN₀ hN₁
  have hdD : Disjoint D₀ D₁ := disjoint_unitNormEven_unitNormOdd.mono hD₀ hD₁
  have hN_sub : N₀ ∪ N₁ ⊆ fqUnitSet K q :=
    Finset.union_subset (hN₀.trans fqSquareUnits_subset_fqUnitSet)
      (hN₁.trans fqNonsquareUnits_subset_fqUnitSet)
  have hD_sub : D₀ ∪ D₁ ⊆ unitNormSet K q :=
    Finset.union_subset (hD₀.trans unitNormEven_subset_unitNormSet)
      (hD₁.trans unitNormOdd_subset_unitNormSet)
  have hcard := card_firstLocatorSet hq hK hN₀ hN₁ hD₀ hD₁
  have hpos : 0 < firstLengthN1 q N₀.card N₁.card D₀.card D₁.card := by
    rw [firstLengthN1_def]
    have hmul : ((N₀.card + N₁.card) + (D₀.card + D₁.card)) * (q + 1) ≤ (q - 1) * (q + 1) :=
      Nat.mul_le_mul_right (q + 1) hab
    have hsq : (q - 1) * (q + 1) = q ^ 2 - 1 := by rw [mul_comm, ← Nat.sq_sub_sq, one_pow]
    have h1 : (N₀.card + N₁.card) * (q + 1) + (D₀.card + D₁.card) * (q - 1) +
        2 * (D₀.card + D₁.card) = ((N₀.card + N₁.card) + (D₀.card + D₁.card)) * (q + 1) := by
      zify [hq1.le]; ring
    omega
  have hBU_sub : (N₀ ∪ N₁).biUnion (normFiberU K q) ⊆ (Finset.univ : Finset K).erase 0 :=
    Finset.biUnion_subset.mpr fun ν _ ↦ subset_univ_erase_zero_normFiberU ν
  have hdeg : (q + 1) * k + (D₀ ∪ D₁).card * q +
      (((N₀ ∪ N₁).biUnion (normFiberU K q)).card + (∅ : Finset K).card) ≤ q ^ 2 + q - 1 := by
    rw [card_biUnion_normFiberU hK hN_sub, Finset.card_empty, add_zero,
      Finset.card_union_of_disjoint hdN, Finset.card_union_of_disjoint hdD]
    have h1 : (q + 1) * k + (D₀.card + D₁.card) * q + (N₀.card + N₁.card) * (q + 1) +
        (D₀.card + D₁.card) = (q + 1) * (k + (N₀.card + N₁.card) + (D₀.card + D₁.card)) := by ring
    have h2 : (q + 1) * (k + (N₀.card + N₁.card) + (D₀.card + D₁.card)) ≤ (q + 1) * q :=
      Nat.mul_le_mul_left (q + 1) (by omega)
    have h3 : (q + 1) * q = q ^ 2 + q := by ring
    omega
  have hex : firstLocatorSet K q N₀ N₁ D₀ D₁ =
      (Finset.univ : Finset K).erase 0 \
        (((N₀ ∪ N₁).biUnion (normFiberU K q)) ∪ ∅ ∪ ((D₀ ∪ D₁).biUnion (cosetM K q))) := by
    rw [Finset.union_empty, firstLocatorSet_def]
  exact exists_grsCode_three_coset hq hK (Or.inr rfl) hex hcard hBU_sub (Finset.empty_subset _)
    hD_sub (by rwa [Finset.card_union_of_disjoint hdD]) one_ne_zero one_ne_zero hpos
    (by simp [firstLocatorSet_def])
    (fun _ hα ↦ eval_vanishingPoly_biUnion_normFiberU_mem_fqUnitSet hK hN_sub hα)
    (fun α _ ↦ eval_vanishingPoly_empty_mem_fqUnitSet α) hk1 hdeg

end FirstFamily

/-! ### Section 3.4: The Second Family of Hermitian Self-Orthogonal GRS Codes -/

/-- The locator set `A = K \ (L_C ∪ M_D)` for the second family, where `C = insert 0 C₁`. -/
def secondLocatorSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (C₁ D : Finset K) : Finset K :=
  Finset.univ \ (((insert 0 C₁).biUnion (traceFiberL K q)) ∪ (D.biUnion (cosetM K q)))
/-- Defining equation for `secondLocatorSet`. -/
theorem secondLocatorSet_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (C₁ D : Finset K) :
    secondLocatorSet K q C₁ D =
      Finset.univ \
        (((insert 0 C₁).biUnion (traceFiberL K q)) ∪ (D.biUnion (cosetM K q))) := (rfl)

/-- The code length `N_2 = (q - u - 1)(q - b)` of the second family. -/
def secondLengthN2 (q u b : ℕ) : ℕ := (q - u - 1) * (q - b)
/-- Defining equation for `secondLengthN2`. -/
theorem secondLengthN2_def (q u b : ℕ) : secondLengthN2 q u b = (q - u - 1) * (q - b) := (rfl)

/-- Integer expansion of `secondLengthN2 q u b` when `u + b ≤ q - 2`. -/
theorem cast_secondLengthN2 {q u b : ℕ} (hub : u + b ≤ q - 2) :
    (secondLengthN2 q u b : ℤ) =
      (q : ℤ) ^ 2 - ((u + 1 : ℕ) : ℤ) * (q : ℤ) - (b : ℤ) * ((q : ℤ) - 1) +
        (u : ℤ) * (b : ℤ) := by
  rcases lt_or_ge q 2 with hq2 | hq2
  · have hu0 : u = 0 := by omega
    have hb0 : b = 0 := by omega
    subst hu0 hb0
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> simp [secondLengthN2]
  · have hu1 : u + 1 ≤ q := by omega
    have hb : b ≤ q := by omega
    rw [secondLengthN2_def, Nat.sub_sub]; zify [hu1, hb]; ring

section SecondFamily

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- Membership in `secondLocatorSet K q C₁ D`. -/
@[simp, grind =] theorem mem_secondLocatorSet {C₁ D : Finset K} {x : K} :
    x ∈ secondLocatorSet K q C₁ D ↔
      x ∉ (insert 0 C₁).biUnion (traceFiberL K q) ∧ x ∉ D.biUnion (cosetM K q) := by
  simp [secondLocatorSet, and_assoc]

/-- For `C₁ ⊆ fqUnitSet K q` and `D ⊆ unitNormSet K q \ {-1}`,
`|L_{insert 0 C₁} ∩ M_D| = C₁.card * D.card`. -/
theorem card_biUnion_traceFiberL_inter_biUnion_cosetM (hK : Fintype.card K = q ^ 2)
    {C₁ D : Finset K} (hC₁ : C₁ ⊆ fqUnitSet K q) (hD : D ⊆ unitNormSet K q \ {-1}) :
    (((insert 0 C₁).biUnion (traceFiberL K q)) ∩ (D.biUnion (cosetM K q))).card =
      C₁.card * D.card := by
  have h0C₁ : (0 : K) ∉ C₁ := fun h0 ↦ (mem_fqUnitSet.mp (hC₁ h0)).1 rfl
  rw [card_biUnion_inter_biUnion (insert 0 C₁) D (traceFiberL K q) (cosetM K q)
    (fun _ _ _ _ hne ↦ disjoint_traceFiberL hne) (fun _ _ _ _ hne ↦ disjoint_cosetM hne),
    Finset.sum_insert h0C₁]
  have h0_sum : ∑ δ ∈ D, (traceFiberL K q 0 ∩ cosetM K q δ).card = 0 :=
    Finset.sum_eq_zero fun δ hδ ↦ by
      obtain ⟨_, hδ1⟩ := Finset.mem_sdiff.mp (hD hδ)
      rw [traceFiberL_zero_inter_cosetM hK (Finset.notMem_singleton.mp hδ1), Finset.card_empty]
  have hC₁_sum : ∑ c ∈ C₁, ∑ δ ∈ D, (traceFiberL K q c ∩ cosetM K q δ).card =
      C₁.card * D.card := by
    have hterm : ∀ c ∈ C₁, ∑ δ ∈ D, (traceFiberL K q c ∩ cosetM K q δ).card = D.card :=
      fun c hc ↦ by
        have h1 : ∀ δ ∈ D, (traceFiberL K q c ∩ cosetM K q δ).card = 1 := fun δ hδ ↦ by
          obtain ⟨hδU, hδ1⟩ := Finset.mem_sdiff.mp (hD hδ)
          rw [traceFiberL_inter_cosetM hK (hC₁ hc) hδU (Finset.notMem_singleton.mp hδ1),
            Finset.card_singleton]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [h0_sum, zero_add, hC₁_sum]

/-- `(secondLocatorSet K q C₁ D).card = secondLengthN2 q C₁.card D.card`. -/
theorem card_secondLocatorSet (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {C₁ D : Finset K} (hC₁ : C₁ ⊆ fqUnitSet K q) (hD : D ⊆ unitNormSet K q \ {-1})
    (hub : C₁.card + D.card ≤ q - 2) :
    (secondLocatorSet K q C₁ D).card = secondLengthN2 q C₁.card D.card := by
  have h0C₁ : (0 : K) ∉ C₁ := fun h0 ↦ (mem_fqUnitSet.mp (hC₁ h0)).1 rfl
  have hC_sub : insert (0 : K) C₁ ⊆ fqSet K q :=
    Finset.insert_subset_iff.mpr
      ⟨zero_mem_fqSet hK, fun c hc ↦ mem_fqSet.mpr (mem_fqUnitSet.mp (hC₁ hc)).2⟩
  have hD_sub : D ⊆ unitNormSet K q := hD.trans Finset.sdiff_subset
  rw [secondLocatorSet_def,
    card_sdiff_union_two (Finset.subset_univ _) (Finset.subset_univ _),
    Finset.card_univ, hK,
    card_biUnion_traceFiberL_inter_biUnion_cosetM hK hC₁ hD,
    card_biUnion_traceFiberL hq hK hC_sub, card_biUnion_cosetM hK hD_sub,
    Finset.card_insert_of_notMem h0C₁]
  apply Nat.cast_injective (R := ℤ)
  rw [cast_secondLengthN2 hub]
  have hq3 : 3 ≤ q := three_le_q_of_odd hq hK
  have hq1 : 1 ≤ q := by omega
  have h1 : (C₁.card + 1) * q + D.card * (q - 1) + D.card = (C₁.card + D.card + 1) * q := by
    zify [hq1]; ring
  have h2 := Nat.mul_le_mul_right q (by omega : C₁.card + D.card + 1 ≤ q - 1)
  have h3 : (q - 1) * q + q = q ^ 2 := by zify [hq1]; ring
  have hle : (C₁.card + 1) * q + D.card * (q - 1) ≤ q ^ 2 + C₁.card * D.card := by omega
  rw [Nat.cast_sub hle]; push_cast [hq1]; ring

/-- Second family of Hermitian self-orthogonal MDS GRS codes: for `C₁ ⊆ fqUnitSet K q` and
`D ⊆ unitNormSet K q \ {-1}` with `1 ≤ D.card` and `C₁.card + D.card ≤ q - 2`, every dimension
`1 ≤ k ≤ q - C₁.card - D.card - 1` admits column multipliers `v` making the GRS code over
`secondLocatorSet K q C₁ D` a Hermitian self-orthogonal `[N_2, k, N_2 - k + 1]_{q^2}` MDS code. -/
theorem exists_second_family_hermitianSelfOrthogonal_grsCode (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {C₁ D : Finset K}
    (hC₁ : C₁ ⊆ fqUnitSet K q) (hD : D ⊆ unitNormSet K q \ {-1})
    (hb : 1 ≤ D.card) (hub : C₁.card + D.card ≤ q - 2)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ q - C₁.card - D.card - 1) :
    ∃ v : (secondLocatorSet K q C₁ D) → Kˣ,
      Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK)
        (TauCeti.grsCode (Subtype.val : (secondLocatorSet K q C₁ D) → K) v k) ∧
      TauCeti.IsMDS
        (TauCeti.grsCode (Subtype.val : (secondLocatorSet K q C₁ D) → K) v k) ∧
      (secondLocatorSet K q C₁ D).card = secondLengthN2 q C₁.card D.card ∧
      Module.finrank K
        (TauCeti.grsCode (Subtype.val : (secondLocatorSet K q C₁ D) → K) v k) = k ∧
      (TauCeti.grsCode (Subtype.val : (secondLocatorSet K q C₁ D) → K) v k :
        Set ((secondLocatorSet K q C₁ D) → K)).hammingMinDist =
        secondLengthN2 q C₁.card D.card - k + 1 := by
  have hq3 : 3 ≤ q := three_le_q_of_odd hq hK
  have h0C₁ : (0 : K) ∉ C₁ := fun h0 ↦ (mem_fqUnitSet.mp (hC₁ h0)).1 rfl
  have hC_sub : insert (0 : K) C₁ ⊆ fqSet K q :=
    Finset.insert_subset_iff.mpr
      ⟨zero_mem_fqSet hK, fun c hc ↦ mem_fqSet.mpr (mem_fqUnitSet.mp (hC₁ hc)).2⟩
  have hD_sub : D ⊆ unitNormSet K q := hD.trans Finset.sdiff_subset
  have hcard := card_secondLocatorSet hq hK hC₁ hD hub
  have hpos : 0 < secondLengthN2 q C₁.card D.card := by
    rw [secondLengthN2_def]; exact Nat.mul_pos (by omega) (by omega)
  have h0A : (0 : K) ∉ secondLocatorSet K q C₁ D := by
    rw [secondLocatorSet_def, Finset.mem_sdiff, not_and_or]
    refine Or.inr (not_not.mpr (Finset.mem_union_left _ ?_))
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_insert_self 0 C₁, zero_mem_traceFiberL_zero hK⟩
  have hdeg : (q + 1) * k + D.card * q +
      (((insert (0 : K) C₁).biUnion (traceFiberL K q)).card + (∅ : Finset K).card) ≤
      q ^ 2 + q - 1 := by
    rw [card_biUnion_traceFiberL hq hK hC_sub, Finset.card_empty, add_zero,
      Finset.card_insert_of_notMem h0C₁]
    have h1 : (q + 1) * k + D.card * q + (C₁.card + 1) * q + (C₁.card + D.card + 1) =
        (q + 1) * (k + C₁.card + D.card + 1) := by ring
    have h2 := Nat.mul_le_mul_left (q + 1) (by omega : k + C₁.card + D.card + 1 ≤ q)
    have h3 : (q + 1) * q = q ^ 2 + q := by ring
    omega
  have hex : secondLocatorSet K q C₁ D =
      (Finset.univ : Finset K) \
        (((insert 0 C₁).biUnion (traceFiberL K q)) ∪ ∅ ∪ (D.biUnion (cosetM K q))) := by
    rw [Finset.union_empty, secondLocatorSet_def]
  exact exists_grsCode_three_coset hq hK (Or.inl rfl) hex hcard
    (Finset.subset_univ _) (Finset.subset_univ _) hD_sub hb one_ne_zero one_ne_zero hpos h0A
    (fun _ hα ↦ eval_vanishingPoly_biUnion_traceFiberL_mem_fqUnitSet hq hK hC_sub hα)
    (fun α _ ↦ eval_vanishingPoly_empty_mem_fqUnitSet α) hk1 hdeg

end SecondFamily

/-! ### Section 3.5: The Third Family of Hermitian Self-Orthogonal GRS Codes -/

/-- The locator set `A = K \ (L_C ∪ 𝒰_N)` for the third family. -/
def thirdLocatorSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (C N : Finset K) : Finset K :=
  Finset.univ \ ((C.biUnion (traceFiberL K q)) ∪ (N.biUnion (normFiberU K q)))
/-- Defining equation for `thirdLocatorSet`. -/
theorem thirdLocatorSet_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (C N : Finset K) :
    thirdLocatorSet K q C N =
      Finset.univ \ ((C.biUnion (traceFiberL K q)) ∪ (N.biUnion (normFiberU K q))) := (rfl)

/-- The intersection cardinality `σ = |L_C ∩ 𝒰_N|` for the third family. -/
def thirdIntersectionSigma (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (C N : Finset K) : ℕ :=
  ((C.biUnion (traceFiberL K q)) ∩ (N.biUnion (normFiberU K q))).card
/-- Defining equation for `thirdIntersectionSigma`. -/
theorem thirdIntersectionSigma_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (C N : Finset K) :
    thirdIntersectionSigma K q C N =
      ((C.biUnion (traceFiberL K q)) ∩ (N.biUnion (normFiberU K q))).card := (rfl)

/-- The code length `N_3 = q^2 + σ - (|C| q + |N| (q + 1))` of the third family. -/
def thirdLengthN3 (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (C N : Finset K) : ℕ :=
  q ^ 2 + thirdIntersectionSigma K q C N - (C.card * q + N.card * (q + 1))
/-- Defining equation for `thirdLengthN3`. -/
theorem thirdLengthN3_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (q : ℕ)
    (C N : Finset K) :
    thirdLengthN3 K q C N =
      q ^ 2 + thirdIntersectionSigma K q C N - (C.card * q + N.card * (q + 1)) := (rfl)

section ThirdFamily

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {q : ℕ}

/-- Membership in `thirdLocatorSet K q C N`. -/
@[simp, grind =] theorem mem_thirdLocatorSet {C N : Finset K} {x : K} :
    x ∈ thirdLocatorSet K q C N ↔
      x ∉ C.biUnion (traceFiberL K q) ∧ x ∉ N.biUnion (normFiberU K q) := by
  simp [thirdLocatorSet]

/-- Character sum formula for `thirdIntersectionSigma K q C N`. -/
theorem thirdIntersectionSigma_eq_sum (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {C N : Finset K} (hC : C ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q) :
    (thirdIntersectionSigma K q C N : ℤ) =
      ∑ c ∈ C, ∑ ν ∈ N, (1 - quadCharQ K q (c ^ 2 - 4 * ν)) := by
  rw [thirdIntersectionSigma_def,
    card_biUnion_inter_biUnion C N (traceFiberL K q) (normFiberU K q)
      (fun _ _ _ _ hne ↦ disjoint_traceFiberL hne) (fun _ _ _ _ hne ↦ disjoint_normFiberU hne)]
  push_cast
  exact Finset.sum_congr rfl fun c hc ↦
    Finset.sum_congr rfl fun ν hν ↦ card_traceFiberL_inter_normFiberU hq hK (hC hc) (hN hν)

/-- `(thirdLocatorSet K q C N).card = thirdLengthN3 K q C N`. -/
theorem card_thirdLocatorSet (hq : Odd q) (hK : Fintype.card K = q ^ 2)
    {C N : Finset K} (hC : C ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q) :
    (thirdLocatorSet K q C N).card = thirdLengthN3 K q C N := by
  rw [thirdLocatorSet_def,
    card_sdiff_union_two (Finset.subset_univ _) (Finset.subset_univ _),
    Finset.card_univ, hK, ← thirdIntersectionSigma_def,
    card_biUnion_traceFiberL hq hK hC, card_biUnion_normFiberU hK hN, thirdLengthN3_def]

/-- Third family of Hermitian self-orthogonal MDS GRS codes: for `C ⊆ fqSet K q` with
`1 ≤ C.card` and `N ⊆ fqUnitSet K q` (`1 ≤ C.card` suffices without requiring `1 ≤ N.card`) such
that `C.card + N.card ≤ q - 1`, every dimension `1 ≤ k ≤ q - C.card - N.card` admits column
multipliers `v` making the GRS code over `thirdLocatorSet K q C N` a Hermitian self-orthogonal
`[N_3, k, N_3 - k + 1]_{q^2}` MDS code. -/
theorem exists_third_family_hermitianSelfOrthogonal_grsCode (hq : Odd q)
    (hK : Fintype.card K = q ^ 2) {C N : Finset K}
    (hC : C ⊆ fqSet K q) (hN : N ⊆ fqUnitSet K q)
    (hR : 1 ≤ C.card) (hRa : C.card + N.card ≤ q - 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ q - C.card - N.card) :
    ∃ v : (thirdLocatorSet K q C N) → Kˣ,
      Submodule.IsHermitianSelfOrthogonal q (Nat.card_eq_fintype_card.trans hK)
        (TauCeti.grsCode (Subtype.val : (thirdLocatorSet K q C N) → K) v k) ∧
      TauCeti.IsMDS
        (TauCeti.grsCode (Subtype.val : (thirdLocatorSet K q C N) → K) v k) ∧
      (thirdLocatorSet K q C N).card = thirdLengthN3 K q C N ∧
      Module.finrank K
        (TauCeti.grsCode (Subtype.val : (thirdLocatorSet K q C N) → K) v k) = k ∧
      (TauCeti.grsCode (Subtype.val : (thirdLocatorSet K q C N) → K) v k :
        Set ((thirdLocatorSet K q C N) → K)).hammingMinDist =
        thirdLengthN3 K q C N - k + 1 := by
  have hsum_le : C.card + N.card ≤ q := hRa.trans (Nat.sub_le q 1)
  have hk_sum : k + (C.card + N.card) ≤ q :=
    (Nat.le_sub_iff_add_le hsum_le).mp (by rwa [Nat.sub_sub] at hk)
  have hcard := card_thirdLocatorSet hq hK hC hN
  have hdeg : (q + 1) * k +
      ((C.biUnion (traceFiberL K q)).card + (∅ : Finset K).card +
        (N.biUnion (normFiberU K q)).card) ≤ q ^ 2 + q - 1 := by
    rw [card_biUnion_traceFiberL hq hK hC, Finset.card_empty, add_zero,
      card_biUnion_normFiberU hK hN]
    have h1 : (q + 1) * k + (C.card * q + N.card * (q + 1)) + C.card =
        (q + 1) * (k + (C.card + N.card)) := by ring
    have h2 := Nat.mul_le_mul_left (q + 1) hk_sum
    have h3 : (q + 1) * q = q ^ 2 + q := by ring
    omega
  have hex : thirdLocatorSet K q C N =
      (Finset.univ : Finset K) \
        ((C.biUnion (traceFiberL K q)) ∪ ∅ ∪ (N.biUnion (normFiberU K q))) := by
    rw [Finset.union_empty, thirdLocatorSet_def]
  exact exists_grsCode_three_fq hK hex hcard one_ne_zero one_ne_zero one_ne_zero
    (fun _ hα ↦ eval_vanishingPoly_biUnion_traceFiberL_mem_fqUnitSet hq hK hC hα)
    (fun α _ ↦ eval_vanishingPoly_empty_mem_fqUnitSet α)
    (fun _ hα ↦ eval_vanishingPoly_biUnion_normFiberU_mem_fqUnitSet hK hN hα) hk1 hdeg

end ThirdFamily

end Papers.arxiv_2609_09943
