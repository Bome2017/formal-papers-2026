module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aida Abiad and Nichola Castriota, "Spectral and Additive Combinatorial Methods for Cycles and
Absorbing Sets in Lifted-Product Quantum LDPC Codes", arXiv:2607.13666 (v1),
https://arxiv.org/abs/2607.13666. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2607_13666/README.md. -/

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Combinatorics.Additive.Energy
public import Papers.arxiv_2607_13666.SpectralTrace

import PaperLib.Combinatorics.SimpleGraph.OddGirth

/-!
# Cycle Counts via Additive Energy for Generalized Bicycle Codes

This module formalizes §4.3 ("Cycle counts via additive energy") of
`main.tex` (`arXiv:2607.13666v1`), connecting the spectral trace
formula for generalized bicycle (GB) quantum LDPC codes over `ZMod ℓ` to difference
multiplicities, additive energy, cross-energy, joint Sidon sets, and additive `3`-energies,
proved under standard Lean axioms.

## Main declarations

- **Difference multiplicities, additive energy & cross-energy (Definition 4.6, Example 4.7,
  Remark 4.8)**: `diffMult`, `diffMult_zero`, `diffMult_neg`, `sum_diffMult`,
  `sum_diffMult_ne_zero`, `additiveEnergy`, `additiveEnergy_eq_addEnergy`,
  `additiveEnergy_eq_card_quadruples`, `crossEnergy`, `crossEnergy_eq_addEnergy`,
  `crossEnergy_self`, `crossEnergy_comm`, `exampleSet7`, `diffMult_exampleSet7_zero`,
  `diffMult_exampleSet7_of_ne_zero`, `additiveEnergy_exampleSet7`, `isAddSidon_exampleSet7`,
  `crossEnergy_eq_card_sub_eq_sub`, `crossEnergy_eq_card_sub_add_sub_eq_zero`.
- **Fourier–Parseval energy identities (Lemma 4.9, Remark 4.10)**:
  `sum_norm_fourierEvalPoly_pow_four`, `sum_norm_fourierEvalPoly_sq_mul_sq`,
  `additiveEnergy_eq_inv_mul_sum_pow_four`, `crossEnergy_eq_inv_mul_sum_sq_mul_sq`,
  `dftZMod_diffMult`.
- **GB `4`-cycle formula & concrete witnesses (Proposition 4.12)**:
  `trace_gbHX_mul_transpose_sq`, `four_mul_cycleCount_four_gbHX`, `cycleCount_four_gbHX`,
  `four_mul_cycleCount_four_gbHX_add`, `four_mul_cycleCount_four_gbHX_nat`,
  `additiveEnergy_gb48Sa`, `additiveEnergy_gb48Sb`, `crossEnergy_gb48`, `gb48_cycleCount_four`,
  `girth6GbSa`, `girth6GbSb`, `girth6Gb_jointSidon`, `girth6Gb_cycleCount_four`,
  `girth6Gb_six_le_egirth`, `girth6Gb_egirth_eq_six`, `girth6Gb_girth_eq_six`.
- **Joint Sidon criterion & weight bounds (Remark 4.13, Corollary 4.14)**:
  `cycleCount_four_gbHX_eq_zero_iff_energy`, `jointSidon_iff_cycleCount_four_eq_zero`,
  `six_le_egirth_gbHX_iff_jointSidon`, `six_le_girth_gbHX_of_jointSidon`, `egirth_gbHX_empty`,
  `girth_gbHX_empty`, `diffMult_le_one_iff_isAddSidon`,
  `six_le_egirth_gbHX_empty_right_iff_isAddSidon`, `card_mul_pred_le_of_isAddSidon`,
  `jointSidon_weight_bound`.
- **Additive `3`-energies & `6`-cycle trace expansion (Remark 4.15)**:
  `additiveThreeEnergy`, `mixedThreeEnergy`, `additiveThreeEnergy_eq_sum_diffMult`,
  `sum_norm_fourierEvalPoly_pow_six`, `sum_norm_fourierEvalPoly_mul_three`,
  `trace_gbHX_mul_transpose_cube`, `additiveThreeEnergy_exampleSet7`,
  `sum_diffMult_cube_exampleSet7`, `additiveThreeEnergy_exampleSet7_ne_sum_cube`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13666v1`, §4.3):
- `\label{def:additive-energy}`: `diffMult`, `additiveEnergy`, `crossEnergy`,
  `additiveEnergy_eq_addEnergy`, `additiveEnergy_eq_card_quadruples`, `crossEnergy_eq_addEnergy`.
- `\label{ex:additive-energy-small}`, `\label{fig:additive-energy}`: `exampleSet7`,
  `diffMult_exampleSet7_zero`, `diffMult_exampleSet7_of_ne_zero`, `additiveEnergy_exampleSet7`,
  `isAddSidon_exampleSet7`.
- `\label{rem:cross-energy-convention}`: `diffMult_neg`, `crossEnergy_eq_card_sub_eq_sub`,
  `crossEnergy_eq_card_sub_add_sub_eq_zero`.
- `\label{lem:parseval-energy}`, `\label{rem:energy-computation}`:
  `sum_norm_fourierEvalPoly_pow_four`, `sum_norm_fourierEvalPoly_sq_mul_sq`,
  `additiveEnergy_eq_inv_mul_sum_pow_four`, `crossEnergy_eq_inv_mul_sum_sq_mul_sq`.
- `\label{prop:4cycles}`, `\label{eq:4cycles}`: `four_mul_cycleCount_four_gbHX`,
  `cycleCount_four_gbHX`, `four_mul_cycleCount_four_gbHX_nat`, `gb48_cycleCount_four`,
  `girth6Gb_girth_eq_six`.
- `\label{cor:sidon}`, `\label{eq:sidon}` & post-corollary remark:
  `cycleCount_four_gbHX_eq_zero_iff_energy`, `jointSidon_iff_cycleCount_four_eq_zero`,
  `six_le_egirth_gbHX_iff_jointSidon`, `six_le_girth_gbHX_of_jointSidon`,
  `diffMult_le_one_iff_isAddSidon`, `jointSidon_weight_bound`.
- `\label{rem:6cycles}`: `additiveThreeEnergy`, `mixedThreeEnergy`,
  `sum_norm_fourierEvalPoly_pow_six`, `additiveThreeEnergy_eq_sum_diffMult`,
  `trace_gbHX_mul_transpose_cube`, `additiveThreeEnergy_exampleSet7_ne_sum_cube`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2607_13666

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Difference Multiplicities, Additive Energy, and Cross-Energy (§4.3) -/

section AdditiveEnergy

private lemma sum_card_filter_eq {α γ : Type*} [Fintype γ] [DecidableEq γ]
    (A : Finset α) (f : α → γ) :
    ∑ d : γ, (A.filter fun a ↦ f a = d).card = A.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma card_filter_prod_eq_sum_mul {α β γ : Type*} [Fintype γ] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (f : α → γ) (g : β → γ) :
    ((A ×ˢ B).filter fun p ↦ f p.1 = g p.2).card =
      ∑ d : γ, (A.filter fun a ↦ f a = d).card * (B.filter fun b ↦ g b = d).card := by
  simp_rw [Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_product]
  have hcomm :
      (∑ d : γ, ∑ a ∈ A, ∑ b ∈ B, (if f a = d then 1 else 0) * (if g b = d then 1 else 0)) =
        ∑ a ∈ A, ∑ b ∈ B, ∑ d : γ, (if f a = d then 1 else 0) * (if g b = d then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  rw [hcomm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hterm : ∀ d : γ,
      (if f a = d then 1 else 0) * (if g b = d then 1 else 0) =
        if d = f a then (if f a = g b then 1 else 0) else 0 := fun d ↦ by
    by_cases hd : d = f a
    · subst hd
      by_cases hfg : f a = g b
      · simp [hfg]
      · simp [hfg, Ne.symm hfg]
    · have hne : f a ≠ d := Ne.symm hd
      simp [hd, hne]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (f a)]
  simp

/-- Difference multiplicity `r_d(S) = |{(x, y) ∈ S² : x - y = d}|` of `d : ZMod ℓ` in
`S : Finset (ZMod ℓ)`. -/
def diffMult {ℓ : ℕ} (S : Finset (ZMod ℓ)) (d : ZMod ℓ) : ℕ :=
  ((S ×ˢ S).filter fun p ↦ p.1 - p.2 = d).card

theorem diffMult_def {ℓ : ℕ} (S : Finset (ZMod ℓ)) (d : ZMod ℓ) :
    diffMult S d = ((S ×ˢ S).filter fun p ↦ p.1 - p.2 = d).card := by rfl

@[simp] theorem diffMult_empty {ℓ : ℕ} (d : ZMod ℓ) :
    diffMult (∅ : Finset (ZMod ℓ)) d = 0 := by
  simp [diffMult_def]

/-- Zero-difference multiplicity equals set cardinality: `r_0(S) = |S|`. -/
@[simp] theorem diffMult_zero {ℓ : ℕ} (S : Finset (ZMod ℓ)) :
    diffMult S 0 = S.card := by
  rw [diffMult_def]
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 = p₁.2 := sub_eq_zero.mp (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 = p₂.2 := sub_eq_zero.mp (Finset.mem_filter.mp hp₂).2
    exact Prod.ext heq (h1.symm.trans (heq.trans h2))
  · intro x hx
    exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, sub_self x⟩, rfl⟩

/-- Symmetry of difference multiplicities `r_{-d}(S) = r_d(S)`. -/
@[simp] theorem diffMult_neg {ℓ : ℕ} (S : Finset (ZMod ℓ)) (d : ZMod ℓ) :
    diffMult S (-d) = diffMult S d := by
  rw [diffMult_def, diffMult_def]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [← neg_sub, hp.2, neg_neg]⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩,
      by rw [← neg_sub, hp.2]⟩, rfl⟩

/-- Total difference-multiplicity sum `∑ d : ZMod ℓ, r_d(S) = |S|²`. -/
theorem sum_diffMult {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    ∑ d : ZMod ℓ, diffMult S d = S.card ^ 2 := by
  simp_rw [diffMult_def]
  rw [sum_card_filter_eq (S ×ˢ S) (fun p ↦ p.1 - p.2), Finset.card_product, sq]

/-- Nonzero difference-multiplicity sum `∑_{d ≠ 0} r_d(S) = |S|(|S| - 1)`. -/
theorem sum_diffMult_ne_zero {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    ∑ d ∈ Finset.univ.erase 0, diffMult S d = S.card * (S.card - 1) := by
  have htot := sum_diffMult S
  rw [← Finset.add_sum_erase Finset.univ (diffMult S) (Finset.mem_univ 0), diffMult_zero] at htot
  rcases hn : S.card with _ | m
  · rw [hn] at htot
    omega
  · simp only [hn, Nat.add_sub_cancel] at htot ⊢
    nlinarith

/-- Additive energy `E(S) = ∑_{d ∈ ZMod ℓ} r_d(S)²` of a subset `S ⊂ ZMod ℓ`. -/
def additiveEnergy {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) : ℕ :=
  ∑ d : ZMod ℓ, diffMult S d ^ 2

theorem additiveEnergy_def {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    additiveEnergy S = ∑ d : ZMod ℓ, diffMult S d ^ 2 := by rfl

/-- Cross-energy `E(S_a, S_b) = ∑_{d ∈ ZMod ℓ} r_d(S_a) · r_d(S_b)` of `S_a, S_b ⊂ ZMod ℓ`. -/
def crossEnergy {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) : ℕ :=
  ∑ d : ZMod ℓ, diffMult Sa d * diffMult Sb d

theorem crossEnergy_def {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    crossEnergy Sa Sb = ∑ d : ZMod ℓ, diffMult Sa d * diffMult Sb d := by rfl

@[simp] theorem crossEnergy_self {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    crossEnergy S S = additiveEnergy S := by
  simp_rw [crossEnergy_def, additiveEnergy_def, sq]

theorem crossEnergy_comm {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    crossEnergy Sa Sb = crossEnergy Sb Sa := by
  simp_rw [crossEnergy_def, mul_comm]

@[simp] theorem additiveEnergy_empty {ℓ : ℕ} [NeZero ℓ] :
    additiveEnergy (∅ : Finset (ZMod ℓ)) = 0 := by
  simp [additiveEnergy_def]

@[simp] theorem crossEnergy_empty_left {ℓ : ℕ} [NeZero ℓ] (Sb : Finset (ZMod ℓ)) :
    crossEnergy (∅ : Finset (ZMod ℓ)) Sb = 0 := by
  simp [crossEnergy_def]

@[simp] theorem crossEnergy_empty_right {ℓ : ℕ} [NeZero ℓ] (Sa : Finset (ZMod ℓ)) :
    crossEnergy Sa (∅ : Finset (ZMod ℓ)) = 0 := by
  simp [crossEnergy_def]

/-- `crossEnergy Sa Sb` coincides with Mathlib's `Finset.addEnergy Sa Sb` (`E₊[Sa, Sb]`). -/
theorem crossEnergy_eq_addEnergy {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    crossEnergy Sa Sb = Finset.addEnergy Sa Sb := by
  rw [Finset.addEnergy_eq_card_filter, crossEnergy_def]
  simp_rw [diffMult_def]
  rw [← card_filter_prod_eq_sum_mul (Sa ×ˢ Sa) (Sb ×ˢ Sb) (fun p ↦ p.1 - p.2) (fun p ↦ p.1 - p.2)]
  refine Finset.card_bij (fun p _ ↦ ((p.1.1, p.2.2), (p.1.2, p.2.1))) ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨⟨⟨hp.1.1.1, hp.1.2.2⟩, ⟨hp.1.1.2, hp.1.2.1⟩⟩, ?_⟩
    have h1 := sub_eq_sub_iff_add_eq_add.mp hp.2
    rw [h1, add_comm]
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ _ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ _ h
    rcases Prod.mk.inj h with ⟨hL, hR⟩
    rcases Prod.mk.inj hL with ⟨rfl, rfl⟩
    rcases Prod.mk.inj hR with ⟨rfl, rfl⟩
    rfl
  · rintro ⟨⟨a₁, b₂⟩, ⟨a₂, b₁⟩⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    refine ⟨((a₁, a₂), (b₁, b₂)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨⟨hx.1.1.1, hx.1.2.1⟩, ⟨hx.1.2.2, hx.1.1.2⟩⟩, ?_⟩
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [hx.2, add_comm]

/-- `additiveEnergy S` coincides with Mathlib's `Finset.addEnergy S S` (`E₊[S]`). -/
theorem additiveEnergy_eq_addEnergy {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    additiveEnergy S = Finset.addEnergy S S := by
  rw [← crossEnergy_self, crossEnergy_eq_addEnergy]

/-- Quadruple characterization `E(S) = |{(i, k, p, q) ∈ S⁴ : i + p = k + q}|`. -/
theorem additiveEnergy_eq_card_quadruples {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    additiveEnergy S =
      ((S ×ˢ S ×ˢ S ×ˢ S).filter fun q ↦ q.1 + q.2.2.1 = q.2.1 + q.2.2.2).card := by
  rw [additiveEnergy_eq_addEnergy, Finset.addEnergy_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ (x.1.1, x.2.1, x.1.2, x.2.2)) ?_ ?_ ?_
  · rintro ⟨⟨i, p⟩, ⟨k, q⟩⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hx.1.1.1, hx.1.2.1, hx.1.1.2, hx.1.2.2⟩, hx.2⟩
  · rintro ⟨⟨i₁, p₁⟩, ⟨k₁, q₁⟩⟩ _ ⟨⟨i₂, p₂⟩, ⟨k₂, q₂⟩⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, h'⟩
    rcases Prod.mk.inj h' with ⟨rfl, h''⟩
    rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩
    rfl
  · rintro ⟨i, k, p, q⟩ hy
    simp only [Finset.mem_filter, Finset.mem_product] at hy
    refine ⟨((i, p), (k, q)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨hy.1.1, hy.1.2.2.1⟩, ⟨hy.1.2.1, hy.1.2.2.2⟩⟩, hy.2⟩

/-- Quadruple characterization of cross-energy: `E(S_a, S_b)` counts quadruples
`(i, k, p, q) ∈ S_a × S_a × S_b × S_b` satisfying `i - k = p - q`. -/
theorem crossEnergy_eq_card_sub_eq_sub {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    crossEnergy Sa Sb =
      ((Sa ×ˢ Sa ×ˢ Sb ×ˢ Sb).filter fun q ↦ q.1 - q.2.1 = q.2.2.1 - q.2.2.2).card := by
  rw [crossEnergy_def]
  simp_rw [diffMult_def]
  rw [← card_filter_prod_eq_sum_mul (Sa ×ˢ Sa) (Sb ×ˢ Sb) (fun p ↦ p.1 - p.2) (fun p ↦ p.1 - p.2)]
  refine Finset.card_bij (fun x _ ↦ (x.1.1, x.1.2, x.2.1, x.2.2)) ?_ ?_ ?_
  · rintro ⟨⟨i, k⟩, ⟨p, q⟩⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
    exact ⟨⟨hx.1.1.1, hx.1.1.2, hx.1.2.1, hx.1.2.2⟩, hx.2⟩
  · rintro ⟨⟨i₁, k₁⟩, ⟨p₁, q₁⟩⟩ _ ⟨⟨i₂, k₂⟩, ⟨p₂, q₂⟩⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, h'⟩
    rcases Prod.mk.inj h' with ⟨rfl, h''⟩
    rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩
    rfl
  · rintro ⟨i, k, p, q⟩ hy
    simp only [Finset.mem_filter, Finset.mem_product] at hy
    refine ⟨((i, k), (p, q)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨hy.1.1, hy.1.2.1⟩, ⟨hy.1.2.2.1, hy.1.2.2.2⟩⟩, hy.2⟩

/-- Signed-sum quadruple characterization of cross-energy: using `r_{-d}(S_b) = r_d(S_b)`,
`E(S_a, S_b)` also counts quadruples `(i, k, p, q) ∈ S_a × S_a × S_b × S_b` satisfying
`i - k + p - q = 0`. -/
theorem crossEnergy_eq_card_sub_add_sub_eq_zero {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    crossEnergy Sa Sb =
      ((Sa ×ˢ Sa ×ˢ Sb ×ˢ Sb).filter fun q ↦ q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = 0).card := by
  rw [crossEnergy_eq_card_sub_eq_sub]
  refine Finset.card_bij (fun q _ ↦ (q.1, q.2.1, q.2.2.2, q.2.2.1)) ?_ ?_ ?_
  · rintro ⟨i, k, p, r⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    refine ⟨⟨hq.1.1, hq.1.2.1, hq.1.2.2.2, hq.1.2.2.1⟩, ?_⟩
    calc i - k + r - p = (i - k) - (p - r) := by abel
      _ = 0 := sub_eq_zero.mpr hq.2
  · rintro ⟨i₁, k₁, p₁, r₁⟩ _ ⟨i₂, k₂, p₂, r₂⟩ _ h
    rcases Prod.mk.inj h with ⟨rfl, h'⟩
    rcases Prod.mk.inj h' with ⟨rfl, h''⟩
    rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩
    rfl
  · rintro ⟨i, k, p, r⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(i, k, r, p), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hq.1.1, hq.1.2.1, hq.1.2.2.2, hq.1.2.2.1⟩, sub_eq_zero.mp ?_⟩
    calc (i - k) - (r - p) = i - k + p - r := by abel
      _ = 0 := hq.2

/-- Three-element additive Sidon subset `S = {0, 1, 3} ⊂ ZMod 7`. -/
def exampleSet7 : Finset (ZMod 7) := {0, 1, 3}

theorem exampleSet7_def : exampleSet7 = ({0, 1, 3} : Finset (ZMod 7)) := by rfl

@[simp] theorem card_exampleSet7 : exampleSet7.card = 3 := by
  rw [exampleSet7_def]; decide

/-- `r_0({0, 1, 3}) = 3` in `ZMod 7`. -/
theorem diffMult_exampleSet7_zero : diffMult exampleSet7 0 = 3 := by
  rw [diffMult_zero, card_exampleSet7]

/-- `r_d({0, 1, 3}) = 1` for every nonzero `d ∈ ZMod 7`. -/
theorem diffMult_exampleSet7_of_ne_zero {d : ZMod 7} (hd : d ≠ 0) :
    diffMult exampleSet7 d = 1 := by
  rw [diffMult_def, exampleSet7_def]
  revert d hd; decide

/-- `E({0, 1, 3}) = 15` in `ZMod 7`. -/
theorem additiveEnergy_exampleSet7 : additiveEnergy exampleSet7 = 15 := by
  rw [additiveEnergy_def]
  simp_rw [diffMult_def, exampleSet7_def]
  decide

/-- `{0, 1, 3} ⊂ ZMod 7` is an additive Sidon set. -/
theorem isAddSidon_exampleSet7 : Set.IsAddSidon (exampleSet7 : Set (ZMod 7)) := by
  rw [Set.isAddSidon_iff]
  intro a ha b hb c hc d hd
  simp only [Finset.mem_coe, exampleSet7_def] at ha hb hc hd
  revert a b c d ha hb hc hd
  decide

end AdditiveEnergy

/-! ### 2. Fourier–Parseval Energy Identities -/

section ParsevalEnergy

/-- Squared modulus expansion `|a(ω^j)|² = ∑_{i, k ∈ S} ω^{j(i - k)}` in `ℂ`. -/
theorem norm_sq_fourierEvalPoly_gbPoly_eq_double_sum {ℓ : ℕ} [NeZero ℓ]
    (S : Finset (ZMod ℓ)) (j : ZMod ℓ) :
    ((‖fourierEvalPoly (gbPoly S) j‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ k ∈ S, (primRoot ℓ) ^ (j.val * (i - k).val) := by
  have hnorm : ((‖fourierEvalPoly (gbPoly S) j‖ ^ 2 : ℝ) : ℂ) =
      fourierEvalPoly (gbPoly S) j * star (fourierEvalPoly (gbPoly S) j) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hnorm, fourierEvalPoly_gbPoly, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_primRoot_pow, ← primRoot_pow_mul_zmod, ← primRoot_pow_mul_zmod, ← primRoot_pow_add_zmod]
  have hring : j * i + j * (-k) = j * (i - k) := by ring
  rw [hring, primRoot_pow_mul_zmod]

/-- Autocorrelation Fourier expansion `|a(ω^j)|² = ∑_{d : ZMod ℓ} r_d(S) · ω^{j d}`. -/
theorem norm_sq_fourierEvalPoly_gbPoly_eq_sum_diffMult {ℓ : ℕ} [NeZero ℓ]
    (S : Finset (ZMod ℓ)) (j : ZMod ℓ) :
    ((‖fourierEvalPoly (gbPoly S) j‖ ^ 2 : ℝ) : ℂ) =
      ∑ d : ZMod ℓ, (diffMult S d : ℂ) * (primRoot ℓ) ^ (j.val * d.val) := by
  rw [norm_sq_fourierEvalPoly_gbPoly_eq_double_sum, ← Finset.sum_product']
  have hpart : (∑ p ∈ S ×ˢ S, (primRoot ℓ) ^ (j.val * (p.1 - p.2).val)) =
      ∑ d : ZMod ℓ, ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 - p.2 = d),
        (primRoot ℓ) ^ (j.val * (p.1 - p.2).val) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (p.1 - p.2)]
    simp
  rw [hpart]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconst : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 - p.2 = d),
      (primRoot ℓ) ^ (j.val * (p.1 - p.2).val) =
      ∑ _p ∈ (S ×ˢ S).filter (fun p ↦ p.1 - p.2 = d), (primRoot ℓ) ^ (j.val * d.val) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, diffMult_def]

/-- Discrete Fourier transform of the difference multiplicity `r_d(S)` equals `|a(ω^j)|²`. -/
theorem dftZMod_diffMult {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) (j : ZMod ℓ) :
    dftZMod (fun d : ZMod ℓ ↦ (diffMult S d : ℂ)) j =
      ((‖fourierEvalPoly (gbPoly S) j‖ ^ 2 : ℝ) : ℂ) := by
  rw [dftZMod_apply, norm_sq_fourierEvalPoly_gbPoly_eq_sum_diffMult]
  refine (Equiv.sum_comp (Equiv.neg (ZMod ℓ))
    (fun k ↦ (diffMult S k : ℂ) * star ((primRoot ℓ) ^ (j.val * k.val)))).symm.trans ?_
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Equiv.neg_apply, diffMult_neg]
  rw [star_primRoot_pow, neg_neg]

/-- Cross-energy Parseval identity: for `S_a, S_b ⊂ ZMod ℓ` with `a = gbPoly S_a` and
`b = gbPoly S_b`, `∑ j : ZMod ℓ, |a(ω^j)|² · |b(ω^j)|² = ℓ · E(S_a, S_b)`. -/
theorem sum_norm_fourierEvalPoly_sq_mul_sq {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    ∑ j : ZMod ℓ, ‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 * ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2 =
      (ℓ : ℝ) * (crossEnergy Sa Sb : ℝ) := by
  have hcomplex :
      ((∑ j : ZMod ℓ, ‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 *
          ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2 : ℝ) : ℂ) =
        (ℓ : ℂ) * (crossEnergy Sa Sb : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, norm_sq_fourierEvalPoly_gbPoly_eq_sum_diffMult,
      Finset.sum_mul, Finset.mul_sum]
    have hcomm :
        (∑ j : ZMod ℓ, ∑ d₁ : ZMod ℓ, ∑ d₂ : ZMod ℓ,
            (diffMult Sa d₁ : ℂ) * (primRoot ℓ) ^ (j.val * d₁.val) *
              ((diffMult Sb d₂ : ℂ) * (primRoot ℓ) ^ (j.val * d₂.val))) =
          ∑ d₁ : ZMod ℓ, ∑ d₂ : ZMod ℓ, (diffMult Sa d₁ : ℂ) * (diffMult Sb d₂ : ℂ) *
            ∑ j : ZMod ℓ, (primRoot ℓ) ^ (j.val * (d₁ + d₂).val) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (primRoot ℓ) ^ (j.val * d₁.val) * (primRoot ℓ) ^ (j.val * d₂.val) =
          (primRoot ℓ) ^ (j.val * (d₁ + d₂).val) := by
        rw [← primRoot_pow_mul_zmod, ← primRoot_pow_mul_zmod, ← primRoot_pow_add_zmod]
        have hring : j * d₁ + j * d₂ = j * (d₁ + d₂) := by ring
        rw [hring, primRoot_pow_mul_zmod]
      calc
        (diffMult Sa d₁ : ℂ) * (primRoot ℓ) ^ (j.val * d₁.val) *
            ((diffMult Sb d₂ : ℂ) * (primRoot ℓ) ^ (j.val * d₂.val)) =
          (diffMult Sa d₁ : ℂ) * (diffMult Sb d₂ : ℂ) *
            ((primRoot ℓ) ^ (j.val * d₁.val) * (primRoot ℓ) ^ (j.val * d₂.val)) := by ring
        _ = (diffMult Sa d₁ : ℂ) * (diffMult Sb d₂ : ℂ) *
            (primRoot ℓ) ^ (j.val * (d₁ + d₂).val) := by rw [hpow]
    rw [hcomm]
    simp_rw [sum_primRoot_mul_eq_ite ℓ]
    have hinner : ∀ d₁ : ZMod ℓ,
        (∑ d₂ : ZMod ℓ, (diffMult Sa d₁ : ℂ) * (diffMult Sb d₂ : ℂ) *
            (if d₁ + d₂ = 0 then (ℓ : ℂ) else 0)) =
          (ℓ : ℂ) * ((diffMult Sa d₁ : ℂ) * (diffMult Sb d₁ : ℂ)) := fun d₁ ↦ by
      rw [Finset.sum_eq_single (-d₁)]
      · simp [diffMult_neg]; ring
      · intro d₂ _ hne
        have hsum : d₁ + d₂ ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_right h0)
        simp [hsum]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    simp_rw [hinner, ← Finset.mul_sum, crossEnergy_def, Nat.cast_sum, Nat.cast_mul]
  exact_mod_cast hcomplex

/-- Fourth-moment Parseval identity: for `S ⊂ ZMod ℓ` with `a = gbPoly S`,
`∑ j : ZMod ℓ, |a(ω^j)|⁴ = ℓ · E(S)`. -/
theorem sum_norm_fourierEvalPoly_pow_four {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    ∑ j : ZMod ℓ, ‖fourierEvalPoly (gbPoly S) j‖ ^ 4 = (ℓ : ℝ) * (additiveEnergy S : ℝ) := by
  have hpow : ∀ j : ZMod ℓ, ‖fourierEvalPoly (gbPoly S) j‖ ^ 4 =
      ‖fourierEvalPoly (gbPoly S) j‖ ^ 2 * ‖fourierEvalPoly (gbPoly S) j‖ ^ 2 := fun _ ↦ by ring
  simp_rw [hpow]
  rw [sum_norm_fourierEvalPoly_sq_mul_sq, crossEnergy_self]

/-- Normalized Fourier fourth-moment formula `E(S) = (1 / ℓ) · ∑ j : ZMod ℓ, |a(ω^j)|⁴`. -/
theorem additiveEnergy_eq_inv_mul_sum_pow_four {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    (additiveEnergy S : ℝ) =
      ((ℓ : ℝ)⁻¹) * ∑ j : ZMod ℓ, ‖fourierEvalPoly (gbPoly S) j‖ ^ 4 := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [sum_norm_fourierEvalPoly_pow_four]
  field_simp [hℓ]

/-- Normalized Fourier cross-energy formula
`E(S_a, S_b) = (1 / ℓ) · ∑ j : ZMod ℓ, |a(ω^j)|² · |b(ω^j)|²`. -/
theorem crossEnergy_eq_inv_mul_sum_sq_mul_sq {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    (crossEnergy Sa Sb : ℝ) =
      ((ℓ : ℝ)⁻¹) *
        ∑ j : ZMod ℓ, ‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 *
          ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2 := by
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
  rw [sum_norm_fourierEvalPoly_sq_mul_sq]
  field_simp [hℓ]

end ParsevalEnergy

/-! ### 3. 4-Cycle Formula for Generalized Bicycle Codes and Concrete Witnesses -/

section FourCycleFormula

private lemma natCast_mul_pred_real (n : ℕ) :
    (n : ℝ) * ((n - 1 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rcases n with _ | m
  · simp
  · simp [Nat.cast_add]

/-- Squared Gram trace of a GB code in terms of additive energy and cross-energy:
`tr((H_X H_Xᵀ)²) = ℓ · (E(S_a) + 2 E(S_a, S_b) + E(S_b))`. -/
theorem trace_gbHX_mul_transpose_sq {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    ((toRealMatrix (gbHX Sa Sb) * (toRealMatrix (gbHX Sa Sb))ᵀ) ^ 2).trace =
      (ℓ : ℝ) * ((additiveEnergy Sa : ℝ) + 2 * (crossEnergy Sa Sb : ℝ) +
        (additiveEnergy Sb : ℝ)) := by
  rw [gb_spectral_trace Sa Sb 2]
  have hexp : ∀ j : ZMod ℓ,
      (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2) ^ 2 =
        ‖fourierEvalPoly (gbPoly Sa) j‖ ^ 4 +
          2 * (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 * ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2) +
          ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 4 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_norm_fourierEvalPoly_pow_four, sum_norm_fourierEvalPoly_sq_mul_sq,
    sum_norm_fourierEvalPoly_pow_four]
  ring

/-- Cleared-denominator `4`-cycle formula for generalized bicycle codes over `ZMod ℓ`:
`4 C_4 = ℓ (E(S_a) + 2 E(S_a, S_b) + E(S_b)) - ℓ ((w_a + w_b)² + w_a(w_a - 1) + w_b(w_b - 1))`.
-/
theorem four_mul_cycleCount_four_gbHX {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    4 * ((tannerGraph (gbHX Sa Sb)).cycleCount 4 : ℝ) =
      (ℓ : ℝ) * ((additiveEnergy Sa : ℝ) + 2 * (crossEnergy Sa Sb : ℝ) +
          (additiveEnergy Sb : ℝ)) -
        (ℓ : ℝ) * (((Sa.card + Sb.card : ℕ) : ℝ) ^ 2 +
          (Sa.card : ℝ) * ((Sa.card : ℝ) - 1) + (Sb.card : ℝ) * ((Sb.card : ℝ) - 1)) := by
  rw [four_mul_cycleCount_four_tannerGraph (gbHX Sa Sb), trace_gbHX_mul_transpose_sq]
  have hchk : (∑ c : ZMod ℓ, ((tannerGraph (gbHX Sa Sb)).degree (.inr c) : ℝ) ^ 2) =
      (ℓ : ℝ) * ((Sa.card + Sb.card : ℕ) : ℝ) ^ 2 := by
    simp_rw [gbHX_degree_inr]
    simp [ZMod.card]
  have hvar : (∑ v : ZMod ℓ ⊕ ZMod ℓ,
        ((tannerGraph (gbHX Sa Sb)).degree (.inl v) : ℝ) *
          (((tannerGraph (gbHX Sa Sb)).degree (.inl v) : ℝ) - 1)) =
      (ℓ : ℝ) * ((Sa.card : ℝ) * ((Sa.card : ℝ) - 1) +
        (Sb.card : ℝ) * ((Sb.card : ℝ) - 1)) := by
    rw [Fintype.sum_sum_type]
    simp_rw [gbHX_degree_inl_inl, gbHX_degree_inl_inr]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  rw [hchk, hvar]
  ring

/-- Normalized `4`-cycle count for a generalized bicycle code over `ZMod ℓ`. -/
theorem cycleCount_four_gbHX {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    ((tannerGraph (gbHX Sa Sb)).cycleCount 4 : ℝ) =
      ((ℓ : ℝ) / 4) * ((additiveEnergy Sa : ℝ) + 2 * (crossEnergy Sa Sb : ℝ) +
          (additiveEnergy Sb : ℝ)) -
        (ℓ : ℝ) * (((Sa.card + Sb.card : ℕ) : ℝ) ^ 2 +
          (Sa.card : ℝ) * ((Sa.card : ℝ) - 1) + (Sb.card : ℝ) * ((Sb.card : ℝ) - 1)) / 4 := by
  linarith [four_mul_cycleCount_four_gbHX Sa Sb]

/-- Subtraction-free `ℕ` identity for the `4`-cycle count of a generalized bicycle code. -/
theorem four_mul_cycleCount_four_gbHX_add {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    4 * (tannerGraph (gbHX Sa Sb)).cycleCount 4 +
      ℓ * ((Sa.card + Sb.card) ^ 2 + Sa.card * (Sa.card - 1) + Sb.card * (Sb.card - 1)) =
      ℓ * (additiveEnergy Sa + 2 * crossEnergy Sa Sb + additiveEnergy Sb) := by
  have hreal := four_mul_cycleCount_four_gbHX Sa Sb
  have hcast :
      (((4 * (tannerGraph (gbHX Sa Sb)).cycleCount 4 +
          ℓ * ((Sa.card + Sb.card) ^ 2 + Sa.card * (Sa.card - 1) +
            Sb.card * (Sb.card - 1)) : ℕ) : ℝ)) =
        ((ℓ * (additiveEnergy Sa + 2 * crossEnergy Sa Sb + additiveEnergy Sb) : ℕ) : ℝ) := by
    push_cast at hreal ⊢
    rw [natCast_mul_pred_real Sa.card, natCast_mul_pred_real Sb.card]
    linarith
  exact_mod_cast hcast

/-- Exact `ℕ` formula for `4 * cycleCount 4` of a generalized bicycle code. -/
theorem four_mul_cycleCount_four_gbHX_nat {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    4 * (tannerGraph (gbHX Sa Sb)).cycleCount 4 =
      ℓ * (additiveEnergy Sa + 2 * crossEnergy Sa Sb + additiveEnergy Sb) -
        ℓ * ((Sa.card + Sb.card) ^ 2 + Sa.card * (Sa.card - 1) + Sb.card * (Sb.card - 1)) := by
  have h := four_mul_cycleCount_four_gbHX_add Sa Sb
  omega

/-- Additive energy `E(S_a) = 28` for the `[[48, 6, 8]]` GB code (`S_a = {0, 2, 8, 15}`). -/
theorem additiveEnergy_gb48Sa : additiveEnergy gb48Sa = 28 := by
  rw [additiveEnergy_def]
  simp_rw [diffMult_def, gb48Sa_def]
  decide

/-- Additive energy `E(S_b) = 30` for the `[[48, 6, 8]]` GB code (`S_b = {0, 2, 12, 17}`). -/
theorem additiveEnergy_gb48Sb : additiveEnergy gb48Sb = 30 := by
  rw [additiveEnergy_def]
  simp_rw [diffMult_def, gb48Sb_def]
  decide

/-- Cross-energy `E(S_a, S_b) = 22` for the `[[48, 6, 8]]` GB code. -/
theorem crossEnergy_gb48 : crossEnergy gb48Sa gb48Sb = 22 := by
  rw [crossEnergy_def]
  simp_rw [diffMult_def, gb48Sa_def, gb48Sb_def]
  decide

/-- Exact `4`-cycle count `C_4 = 84` of the `[[48, 6, 8]]` GB code. -/
theorem gb48_cycleCount_four :
    (tannerGraph (gbHX gb48Sa gb48Sb)).cycleCount 4 = 84 := by
  have h := four_mul_cycleCount_four_gbHX_add gb48Sa gb48Sb
  rw [additiveEnergy_gb48Sa, additiveEnergy_gb48Sb, crossEnergy_gb48, card_gb48Sa, card_gb48Sb]
    at h
  generalize (tannerGraph (gbHX gb48Sa gb48Sb)).cycleCount 4 = c at h ⊢
  omega

end FourCycleFormula

/-! ### 4. Joint Sidon Condition for Girth-6 GB Codes -/

section JointSidon

/-- `C_4 = 0` for `gbHX Sa Sb` iff the combined energy equals the trivial quadruple count
`(w_a + w_b)² + w_a(w_a - 1) + w_b(w_b - 1)`. -/
theorem cycleCount_four_gbHX_eq_zero_iff_energy {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    (tannerGraph (gbHX Sa Sb)).cycleCount 4 = 0 ↔
      additiveEnergy Sa + 2 * crossEnergy Sa Sb + additiveEnergy Sb =
        (Sa.card + Sb.card) ^ 2 + Sa.card * (Sa.card - 1) + Sb.card * (Sb.card - 1) := by
  have h := four_mul_cycleCount_four_gbHX_add Sa Sb
  have hpos : 0 < ℓ := NeZero.pos ℓ
  constructor
  · intro h0
    rw [h0, mul_zero, zero_add] at h
    exact Nat.eq_of_mul_eq_mul_left hpos h.symm
  · intro heq
    rw [heq] at h
    generalize (tannerGraph (gbHX Sa Sb)).cycleCount 4 = c at h ⊢
    omega

private lemma combined_energy_eq_sq_add_sum_erase_zero {ℓ : ℕ} [NeZero ℓ]
    (Sa Sb : Finset (ZMod ℓ)) :
    additiveEnergy Sa + 2 * crossEnergy Sa Sb + additiveEnergy Sb =
      (Sa.card + Sb.card) ^ 2 +
        ∑ d ∈ Finset.univ.erase 0, (diffMult Sa d + diffMult Sb d) ^ 2 := by
  rw [additiveEnergy_def, crossEnergy_def, additiveEnergy_def]
  have hcomb :
      (∑ d : ZMod ℓ, diffMult Sa d ^ 2) + 2 * (∑ d : ZMod ℓ, diffMult Sa d * diffMult Sb d) +
          (∑ d : ZMod ℓ, diffMult Sb d ^ 2) =
        ∑ d : ZMod ℓ, (diffMult Sa d + diffMult Sb d) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hcomb, ← Finset.add_sum_erase Finset.univ
    (fun d ↦ (diffMult Sa d + diffMult Sb d) ^ 2) (Finset.mem_univ 0),
    diffMult_zero, diffMult_zero]

/-- `4`-cycle-free joint Sidon equivalence: `C_4 = 0` in `tannerGraph (gbHX Sa Sb)` iff
`r_d(S_a) + r_d(S_b) ≤ 1` for every `d ≠ 0` in `ZMod ℓ`. -/
theorem jointSidon_iff_cycleCount_four_eq_zero {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    (tannerGraph (gbHX Sa Sb)).cycleCount 4 = 0 ↔
      ∀ d : ZMod ℓ, d ≠ 0 → diffMult Sa d + diffMult Sb d ≤ 1 := by
  rw [cycleCount_four_gbHX_eq_zero_iff_energy, combined_energy_eq_sq_add_sum_erase_zero]
  have hlin : Sa.card * (Sa.card - 1) + Sb.card * (Sb.card - 1) =
      ∑ d ∈ Finset.univ.erase 0, (diffMult Sa d + diffMult Sb d) := by
    rw [Finset.sum_add_distrib, sum_diffMult_ne_zero, sum_diffMult_ne_zero]
  rw [add_assoc, hlin, add_left_cancel_iff]
  have hle : ∀ d ∈ Finset.univ.erase (0 : ZMod ℓ),
      diffMult Sa d + diffMult Sb d ≤ (diffMult Sa d + diffMult Sb d) ^ 2 := fun d _ ↦ by
    nlinarith
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le hle]
  constructor
  · intro h d hd
    have hmem : d ∈ Finset.univ.erase (0 : ZMod ℓ) :=
      Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩
    have hsq := h d hmem
    nlinarith
  · intro h d hd
    have h1 : diffMult Sa d + diffMult Sb d ≤ 1 := h d (Finset.mem_erase.mp hd).1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1' <;> [rw [h0]; rw [h1']] <;> rfl

private lemma six_le_egirth_iff_cycleCount_four_eq_zero_of_isBipartite {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hB : G.IsBipartite) :
    (6 : ℕ∞) ≤ G.egirth ↔ G.cycleCount 4 = 0 := by
  constructor
  · intro h6
    by_contra hne
    have hpos : 0 < (G.cyclesOfLength 4).card := by
      rw [← SimpleGraph.cycleCount_def]
      exact Nat.pos_of_ne_zero hne
    obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hpos
    have hlen : γ.length = 4 := (SimpleGraph.mem_cyclesOfLength G 4 γ).mp hγ
    obtain ⟨u, c, hc, hof⟩ := γ.exists_ofWalk_eq
    have hclen : c.length = 4 := by
      rw [← SimpleGraph.SimpleCycle.length_ofWalk c hc, hof, hlen]
    have hle : (6 : ℕ∞) ≤ (c.length : ℕ∞) := SimpleGraph.le_egirth.mp h6 u c hc
    rw [hclen] at hle
    norm_cast at hle
  · intro h0
    rw [SimpleGraph.le_egirth]
    intro u w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have heven : Even w.length := SimpleGraph.isBipartite_iff_forall_walk_even.mp hB u w
    have hne4 : w.length ≠ 4 := by
      intro h4
      let γ : SimpleGraph.SimpleCycle G := SimpleGraph.SimpleCycle.ofWalk w hw
      have hmem : γ ∈ G.cyclesOfLength 4 := by
        rw [SimpleGraph.mem_cyclesOfLength]
        simpa [γ, SimpleGraph.SimpleCycle.length_ofWalk] using h4
      have hpos : 0 < G.cycleCount 4 := by
        rw [SimpleGraph.cycleCount_def]
        exact Finset.card_pos.mpr ⟨γ, hmem⟩
      omega
    obtain ⟨m, hm⟩ := heven
    have h6 : 6 ≤ w.length := by omega
    exact_mod_cast h6

/-- Extended girth characterization for GB codes: `tannerGraph (gbHX Sa Sb)` has extended girth
`egirth ≥ 6` iff `r_d(S_a) + r_d(S_b) ≤ 1` for all `d ≠ 0` in `ZMod ℓ`. -/
theorem six_le_egirth_gbHX_iff_jointSidon {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    (6 : ℕ∞) ≤ (tannerGraph (gbHX Sa Sb)).egirth ↔
      ∀ d : ZMod ℓ, d ≠ 0 → diffMult Sa d + diffMult Sb d ≤ 1 := by
  rw [six_le_egirth_iff_cycleCount_four_eq_zero_of_isBipartite
    (isBipartite_tannerGraph (gbHX Sa Sb)), jointSidon_iff_cycleCount_four_eq_zero]

/-- On non-acyclic GB Tanner graphs, `6 ≤ girth` iff `r_d(S_a) + r_d(S_b) ≤ 1` for all `d ≠ 0`. -/
theorem six_le_girth_gbHX_of_jointSidon {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ))
    (hacyc : ¬ (tannerGraph (gbHX Sa Sb)).IsAcyclic) :
    6 ≤ (tannerGraph (gbHX Sa Sb)).girth ↔
      ∀ d : ZMod ℓ, d ≠ 0 → diffMult Sa d + diffMult Sb d ≤ 1 := by
  have hcoe : ((tannerGraph (gbHX Sa Sb)).girth : ℕ∞) = (tannerGraph (gbHX Sa Sb)).egirth := by
    obtain ⟨v, w, hw, hg⟩ := SimpleGraph.exists_girth_eq_length.mpr hacyc
    refine le_antisymm SimpleGraph.natCast_girth_le_egirth ?_
    rw [hg]
    exact hw.egirth_le_length
  rw [← six_le_egirth_gbHX_iff_jointSidon, ← hcoe]
  exact_mod_cast Iff.rfl

/-- Empty-support edge case (`S_a = S_b = ∅`): `tannerGraph (gbHX ∅ ∅)` is edgeless (`= ⊥`), so
`egirth = ⊤ ≥ 6` while Mathlib's totalized `ℕ`-valued `girth` evaluates to `0`. -/
theorem egirth_gbHX_empty (ℓ : ℕ) :
    (tannerGraph (gbHX (∅ : Finset (ZMod ℓ)) ∅)).egirth = ⊤ := by
  have hbot : tannerGraph (gbHX (∅ : Finset (ZMod ℓ)) ∅) = ⊥ := by
    ext x y
    rcases x with (v | v) | c <;> rcases y with (u | u) | d <;>
      simp [gbHX_def, circulantLift_apply, gbPoly_coeff]
  rw [hbot, SimpleGraph.egirth_bot]

/-- In the acyclic empty-support case `S_a = S_b = ∅`, Mathlib's `ℕ`-valued `girth` is `0`. -/
theorem girth_gbHX_empty (ℓ : ℕ) :
    (tannerGraph (gbHX (∅ : Finset (ZMod ℓ)) ∅)).girth = 0 := by
  rw [SimpleGraph.girth_eq_zero, ← SimpleGraph.egirth_eq_top, egirth_gbHX_empty]

/-- Single-set Sidon characterization: for `S ⊂ ZMod ℓ`, `r_d(S) ≤ 1` for all `d ≠ 0` iff `S` is
an additive Sidon (`B_2`) set (`Set.IsAddSidon`). -/
theorem diffMult_le_one_iff_isAddSidon {ℓ : ℕ} (S : Finset (ZMod ℓ)) :
    (∀ d : ZMod ℓ, d ≠ 0 → diffMult S d ≤ 1) ↔ Set.IsAddSidon (S : Set (ZMod ℓ)) := by
  rw [Set.isAddSidon_iff]
  constructor
  · intro h a ha b hb c hc e he habce
    simp only [Finset.mem_coe] at ha hb hc he
    by_cases hac : a - c = 0
    · have haeq : a = c := sub_eq_zero.mp hac
      subst haeq
      exact Or.inl ⟨rfl, add_left_cancel habce⟩
    · have hsub : a - c = e - b := by
        apply sub_eq_sub_iff_add_eq_add.mpr
        rw [habce, add_comm]
      have hcard : (((S ×ˢ S).filter fun p ↦ p.1 - p.2 = a - c).card) ≤ 1 := by
        simpa [diffMult_def] using h (a - c) hac
      have hm1 : (a, c) ∈ (S ×ˢ S).filter fun p ↦ p.1 - p.2 = a - c :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hc⟩, rfl⟩
      have hm2 : (e, b) ∈ (S ×ˢ S).filter fun p ↦ p.1 - p.2 = a - c :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨he, hb⟩, hsub.symm⟩
      have hpair : (a, c) = (e, b) := Finset.card_le_one.mp hcard (a, c) hm1 (e, b) hm2
      exact Or.inr ⟨(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2.symm⟩
  · intro hSid d hd
    rw [diffMult_def, Finset.card_le_one]
    rintro ⟨a, b⟩ hp₁ ⟨c, e⟩ hp₂
    simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
    rcases hp₁ with ⟨⟨ha, hb⟩, hsub1⟩
    rcases hp₂ with ⟨⟨hc, he⟩, hsub2⟩
    have hadd : a + e = c + b := sub_eq_sub_iff_add_eq_add.mp (hsub1.trans hsub2.symm)
    rcases hSid ha he hc hb hadd with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2.symm
    · exact False.elim (hd (by rw [← hsub1, h1, sub_self]))

/-- Single-circulant specialization (`S_b = ∅`): `egirth ≥ 6` iff `S_a` is an additive Sidon set. -/
theorem six_le_egirth_gbHX_empty_right_iff_isAddSidon {ℓ : ℕ} [NeZero ℓ]
    (Sa : Finset (ZMod ℓ)) :
    (6 : ℕ∞) ≤ (tannerGraph (gbHX Sa ∅)).egirth ↔ Set.IsAddSidon (Sa : Set (ZMod ℓ)) := by
  rw [six_le_egirth_gbHX_iff_jointSidon]
  simp_rw [diffMult_empty, add_zero]
  exact diffMult_le_one_iff_isAddSidon Sa

/-- Joint Sidon weight bound: if `r_d(S_a) + r_d(S_b) ≤ 1` for all `d ≠ 0` in `ZMod ℓ`, then
`w_a(w_a - 1) + w_b(w_b - 1) ≤ ℓ - 1`. -/
theorem jointSidon_weight_bound {ℓ : ℕ} [NeZero ℓ] {Sa Sb : Finset (ZMod ℓ)}
    (h : ∀ d : ZMod ℓ, d ≠ 0 → diffMult Sa d + diffMult Sb d ≤ 1) :
    Sa.card * (Sa.card - 1) + Sb.card * (Sb.card - 1) ≤ ℓ - 1 := by
  rw [← sum_diffMult_ne_zero Sa, ← sum_diffMult_ne_zero Sb, ← Finset.sum_add_distrib]
  calc
    ∑ d ∈ Finset.univ.erase (0 : ZMod ℓ), (diffMult Sa d + diffMult Sb d)
        ≤ ∑ _d ∈ Finset.univ.erase (0 : ZMod ℓ), 1 :=
          Finset.sum_le_sum fun d hd ↦ h d (Finset.mem_erase.mp hd).1
    _ = (Finset.univ.erase (0 : ZMod ℓ)).card := by simp
    _ = ℓ - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]

/-- Classical Sidon difference bound `|S|(|S| - 1) ≤ ℓ - 1` on `ZMod ℓ`. -/
theorem card_mul_pred_le_of_isAddSidon {ℓ : ℕ} [NeZero ℓ] {S : Finset (ZMod ℓ)}
    (hS : Set.IsAddSidon (S : Set (ZMod ℓ))) :
    S.card * (S.card - 1) ≤ ℓ - 1 := by
  have h1 := (diffMult_le_one_iff_isAddSidon S).mpr hS
  have hjoint : ∀ d : ZMod ℓ, d ≠ 0 → diffMult S d + diffMult (∅ : Finset (ZMod ℓ)) d ≤ 1 :=
    fun d hd ↦ by simpa using h1 d hd
  simpa using jointSidon_weight_bound hjoint

/-- Support `S_a = {0, 1, 4} ⊂ ZMod 15` of a concrete `(3, 6)`-regular girth-`6` GB code. -/
def girth6GbSa : Finset (ZMod 15) := {0, 1, 4}

theorem girth6GbSa_def : girth6GbSa = ({0, 1, 4} : Finset (ZMod 15)) := by rfl

/-- Support `S_b = {0, 2, 7} ⊂ ZMod 15` of a concrete `(3, 6)`-regular girth-`6` GB code. -/
def girth6GbSb : Finset (ZMod 15) := {0, 2, 7}

theorem girth6GbSb_def : girth6GbSb = ({0, 2, 7} : Finset (ZMod 15)) := by rfl

/-- `(girth6GbSa, girth6GbSb)` satisfies the joint Sidon condition over `ZMod 15`. -/
theorem girth6Gb_jointSidon :
    ∀ d : ZMod 15, d ≠ 0 → diffMult girth6GbSa d + diffMult girth6GbSb d ≤ 1 := by
  intro d hd
  rw [diffMult_def, diffMult_def, girth6GbSa_def, girth6GbSb_def]
  revert d hd; decide

/-- `C_4 = 0` for the girth-`6` GB code `(girth6GbSa, girth6GbSb)` over `ZMod 15`. -/
theorem girth6Gb_cycleCount_four :
    (tannerGraph (gbHX girth6GbSa girth6GbSb)).cycleCount 4 = 0 :=
  (jointSidon_iff_cycleCount_four_eq_zero girth6GbSa girth6GbSb).mpr girth6Gb_jointSidon

/-- `(6 : ℕ∞) ≤ egirth` for `tannerGraph (gbHX girth6GbSa girth6GbSb)`. -/
theorem girth6Gb_six_le_egirth :
    (6 : ℕ∞) ≤ (tannerGraph (gbHX girth6GbSa girth6GbSb)).egirth :=
  (six_le_egirth_gbHX_iff_jointSidon girth6GbSa girth6GbSb).mpr girth6Gb_jointSidon

private lemma girth6Gb_has_six_cycle :
    ∃ (u : (ZMod 15 ⊕ ZMod 15) ⊕ ZMod 15)
      (w : (tannerGraph (gbHX girth6GbSa girth6GbSb)).Walk u u),
      w.IsCycle ∧ w.length = 6 := by
  let G := tannerGraph (gbHX girth6GbSa girth6GbSb)
  let c0 : ZMod 15 := 0
  let c1 : ZMod 15 := 1
  let c2 : ZMod 15 := 12
  let v1 : ZMod 15 ⊕ ZMod 15 := .inl 0
  let v2 : ZMod 15 ⊕ ZMod 15 := .inl 12
  let v3 : ZMod 15 ⊕ ZMod 15 := .inl 11
  have hadj : ∀ c v : ZMod 15, c - v ∈ girth6GbSa → G.Adj (.inr c) (.inl (.inl v)) :=
    fun c v hmem ↦ by
      rw [tannerGraph_adj_inr_inl, gbHX_def]
      simp [Matrix.fromCols_apply_inl, circulantLift_apply, gbPoly_coeff, hmem]
  have e1 : G.Adj (.inr c0) (.inl v1) := hadj 0 0 (by rw [girth6GbSa_def]; decide)
  have e2 : G.Adj (.inl v1) (.inr c1) := (hadj 1 0 (by rw [girth6GbSa_def]; decide)).symm
  have e3 : G.Adj (.inr c1) (.inl v2) := hadj 1 12 (by rw [girth6GbSa_def]; decide)
  have e4 : G.Adj (.inl v2) (.inr c2) := (hadj 12 12 (by rw [girth6GbSa_def]; decide)).symm
  have e5 : G.Adj (.inr c2) (.inl v3) := hadj 12 11 (by rw [girth6GbSa_def]; decide)
  have e6 : G.Adj (.inl v3) (.inr c0) := (hadj 0 11 (by rw [girth6GbSa_def]; decide)).symm
  let w : G.Walk (.inr c0) (.inr c0) :=
    Walk.cons e1 (Walk.cons e2 (Walk.cons e3 (Walk.cons e4 (Walk.cons e5 (Walk.cons e6 .nil)))))
  refine ⟨.inr c0, w, ?_, rfl⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · have hnodup : ([Sum.inl v1, Sum.inr c1, Sum.inl v2, Sum.inr c2, Sum.inl v3, Sum.inr c0] :
        List ((ZMod 15 ⊕ ZMod 15) ⊕ ZMod 15)).Nodup := by
      decide
    simpa [w] using hnodup
  · dsimp only [Walk.edges_cons, Walk.edges_nil, c0, c1, c2, v1, v2, v3]
    decide

/-- Exact extended girth `egirth = 6` for `tannerGraph (gbHX girth6GbSa girth6GbSb)`. -/
theorem girth6Gb_egirth_eq_six :
    (tannerGraph (gbHX girth6GbSa girth6GbSb)).egirth = 6 := by
  apply le_antisymm
  · obtain ⟨u, w, hw, hlen⟩ := girth6Gb_has_six_cycle
    simpa [hlen] using hw.egirth_le_length
  · exact girth6Gb_six_le_egirth

/-- Exact girth `girth = 6` for `tannerGraph (gbHX girth6GbSa girth6GbSb)`. -/
theorem girth6Gb_girth_eq_six :
    (tannerGraph (gbHX girth6GbSa girth6GbSb)).girth = 6 := by
  obtain ⟨u, w, hw, _⟩ := girth6Gb_has_six_cycle
  have hnot : ¬ (tannerGraph (gbHX girth6GbSa girth6GbSb)).IsAcyclic := fun hac ↦ hac w hw
  have hcoe : ((tannerGraph (gbHX girth6GbSa girth6GbSb)).girth : ℕ∞) =
      (tannerGraph (gbHX girth6GbSa girth6GbSb)).egirth := by
    obtain ⟨v, w', hw', hg'⟩ := SimpleGraph.exists_girth_eq_length.mpr hnot
    refine le_antisymm SimpleGraph.natCast_girth_le_egirth ?_
    rw [hg']
    exact hw'.egirth_le_length
  rw [girth6Gb_egirth_eq_six] at hcoe
  exact_mod_cast hcoe

end JointSidon

/-! ### 5. Additive 3-Energies and Cubic Trace Expansion -/

section AdditiveThreeEnergy

/-- Additive `3`-energy `T_3(S) = |{(i₁, k₁, i₂, k₂, i₃, k₃) ∈ S⁶ :
(i₁ - k₁) + (i₂ - k₂) + (i₃ - k₃) = 0}|`. -/
def additiveThreeEnergy {ℓ : ℕ} (S : Finset (ZMod ℓ)) : ℕ :=
  ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter
    fun q ↦ (q.1 - q.2.1) + (q.2.2.1 - q.2.2.2.1) + (q.2.2.2.2.1 - q.2.2.2.2.2) = 0).card

theorem additiveThreeEnergy_def {ℓ : ℕ} (S : Finset (ZMod ℓ)) :
    additiveThreeEnergy S =
      ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter
        fun q ↦ (q.1 - q.2.1) + (q.2.2.1 - q.2.2.2.1) + (q.2.2.2.2.1 - q.2.2.2.2.2) = 0).card := by
  rfl

/-- Mixed `3`-energy `T_3(S₁, S₂, S₃)` counting `(i₁, k₁, i₂, k₂, i₃, k₃) ∈ S₁² × S₂² × S₃²`
with `(i₁ - k₁) + (i₂ - k₂) + (i₃ - k₃) = 0`. -/
def mixedThreeEnergy {ℓ : ℕ} (S₁ S₂ S₃ : Finset (ZMod ℓ)) : ℕ :=
  ((S₁ ×ˢ S₁ ×ˢ S₂ ×ˢ S₂ ×ˢ S₃ ×ˢ S₃).filter
    fun q ↦ (q.1 - q.2.1) + (q.2.2.1 - q.2.2.2.1) + (q.2.2.2.2.1 - q.2.2.2.2.2) = 0).card

theorem mixedThreeEnergy_def {ℓ : ℕ} (S₁ S₂ S₃ : Finset (ZMod ℓ)) :
    mixedThreeEnergy S₁ S₂ S₃ =
      ((S₁ ×ˢ S₁ ×ˢ S₂ ×ˢ S₂ ×ˢ S₃ ×ˢ S₃).filter
        fun q ↦ (q.1 - q.2.1) + (q.2.2.1 - q.2.2.2.1) + (q.2.2.2.2.1 - q.2.2.2.2.2) = 0).card := by
  rfl

@[simp] theorem mixedThreeEnergy_self {ℓ : ℕ} (S : Finset (ZMod ℓ)) :
    mixedThreeEnergy S S S = additiveThreeEnergy S := by rfl

/-- Triple-difference convolution formula for `mixedThreeEnergy`:
`T_3(S₁, S₂, S₃) = ∑_{d₁, d₂} r_{d₁}(S₁) · r_{d₂}(S₂) · r_{-(d₁ + d₂)}(S₃)`. -/
theorem mixedThreeEnergy_eq_sum_diffMult {ℓ : ℕ} [NeZero ℓ] (S₁ S₂ S₃ : Finset (ZMod ℓ)) :
    mixedThreeEnergy S₁ S₂ S₃ =
      ∑ d₁ : ZMod ℓ, ∑ d₂ : ZMod ℓ, diffMult S₁ d₁ * diffMult S₂ d₂ * diffMult S₃ (-(d₁ + d₂)) := by
  rw [mixedThreeEnergy_def]
  have hbij :
      ((S₁ ×ˢ S₁ ×ˢ S₂ ×ˢ S₂ ×ˢ S₃ ×ˢ S₃).filter
        fun q ↦ (q.1 - q.2.1) + (q.2.2.1 - q.2.2.2.1) + (q.2.2.2.2.1 - q.2.2.2.2.2) = 0).card =
      ((((S₁ ×ˢ S₁) ×ˢ (S₂ ×ˢ S₂)) ×ˢ (S₃ ×ˢ S₃)).filter
        fun x ↦ -((x.1.1.1 - x.1.1.2) + (x.1.2.1 - x.1.2.2)) = x.2.1 - x.2.2).card := by
    refine Finset.card_bij
      (fun q _ ↦ (((q.1, q.2.1), (q.2.2.1, q.2.2.2.1)), (q.2.2.2.2.1, q.2.2.2.2.2))) ?_ ?_ ?_
    · rintro ⟨i₁, k₁, i₂, k₂, i₃, k₃⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      exact ⟨⟨⟨⟨hq.1.1, hq.1.2.1⟩, ⟨hq.1.2.2.1, hq.1.2.2.2.1⟩⟩,
        ⟨hq.1.2.2.2.2.1, hq.1.2.2.2.2.2⟩⟩, (eq_neg_of_add_eq_zero_right hq.2).symm⟩
    · rintro ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩ _ ⟨a₂, b₂, c₂, d₂, e₂, f₂⟩ _ h
      rcases Prod.mk.inj h with ⟨hL, hR⟩
      rcases Prod.mk.inj hL with ⟨hLL, hLR⟩
      rcases Prod.mk.inj hLL with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hLR with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hR with ⟨rfl, rfl⟩
      rfl
    · rintro ⟨⟨⟨i₁, k₁⟩, ⟨i₂, k₂⟩⟩, ⟨i₃, k₃⟩⟩ hx
      simp only [Finset.mem_filter, Finset.mem_product] at hx
      refine ⟨(i₁, k₁, i₂, k₂, i₃, k₃), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2.1, hx.1.1.2.2, hx.1.2.1, hx.1.2.2⟩,
        by rw [← hx.2, add_neg_cancel]⟩
  rw [hbij, card_filter_prod_eq_sum_mul ((S₁ ×ˢ S₁) ×ˢ (S₂ ×ˢ S₂)) (S₃ ×ˢ S₃)
    (fun p ↦ -((p.1.1 - p.1.2) + (p.2.1 - p.2.2))) (fun p ↦ p.1 - p.2)]
  have hpair : ∀ d : ZMod ℓ,
      (((S₁ ×ˢ S₁) ×ˢ (S₂ ×ˢ S₂)).filter
          fun p ↦ -((p.1.1 - p.1.2) + (p.2.1 - p.2.2)) = d).card =
        ∑ d₁ : ZMod ℓ, diffMult S₁ d₁ * diffMult S₂ (-d - d₁) := fun d ↦ by
    have hrew : (((S₁ ×ˢ S₁) ×ˢ (S₂ ×ˢ S₂)).filter
          fun p ↦ -((p.1.1 - p.1.2) + (p.2.1 - p.2.2)) = d) =
        (((S₁ ×ˢ S₁) ×ˢ (S₂ ×ˢ S₂)).filter
          fun p ↦ p.1.1 - p.1.2 = -d - (p.2.1 - p.2.2)) := by
      refine Finset.filter_congr fun p _ ↦ ?_
      constructor <;> intro h
      · exact eq_sub_of_add_eq (by rw [← h, neg_neg])
      · rw [show (p.1.1 - p.1.2) + (p.2.1 - p.2.2) = -d by rw [h, sub_add_cancel], neg_neg]
    rw [hrew, card_filter_prod_eq_sum_mul (S₁ ×ˢ S₁) (S₂ ×ˢ S₂)
      (fun p ↦ p.1 - p.2) (fun p ↦ -d - (p.1 - p.2))]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [← diffMult_def]
    congr 1
    rw [diffMult_def]
    congr 1
    refine Finset.filter_congr fun p _ ↦ ?_
    constructor <;> intro h
    · calc p.1 - p.2 = -d - (-d - (p.1 - p.2)) := by abel
        _ = -d - d₁ := by rw [h]
    · calc -d - (p.1 - p.2) = -d - (-d - d₁) := by rw [h]
        _ = d₁ := by abel
  simp_rw [hpair, ← diffMult_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  refine (Equiv.sum_comp (Equiv.subLeft (-d₁))
    (fun d ↦ diffMult S₁ d₁ * diffMult S₂ (-d - d₁) * diffMult S₃ d)).symm.trans ?_
  refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
  simp only [Equiv.subLeft_apply]
  have he1 : -(-d₁ - d₂) - d₁ = d₂ := by abel
  have he2 : -d₁ - d₂ = -(d₁ + d₂) := by abel
  rw [he1, he2]

/-- Triple-difference convolution identity
`T_3(S) = ∑_{d₁, d₂} r_{d₁}(S) · r_{d₂}(S) · r_{-(d₁ + d₂)}(S)`. -/
theorem additiveThreeEnergy_eq_sum_diffMult {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    additiveThreeEnergy S =
      ∑ d₁ : ZMod ℓ, ∑ d₂ : ZMod ℓ, diffMult S d₁ * diffMult S d₂ * diffMult S (-(d₁ + d₂)) :=
  mixedThreeEnergy_eq_sum_diffMult S S S

/-- Mixed `3`-energy Parseval identity:
`∑ j : ZMod ℓ, |a₁(ω^j)|² · |a₂(ω^j)|² · |a₃(ω^j)|² = ℓ · T_3(S₁, S₂, S₃)`. -/
theorem sum_norm_fourierEvalPoly_mul_three {ℓ : ℕ} [NeZero ℓ] (S₁ S₂ S₃ : Finset (ZMod ℓ)) :
    ∑ j : ZMod ℓ, ‖fourierEvalPoly (gbPoly S₁) j‖ ^ 2 *
        ‖fourierEvalPoly (gbPoly S₂) j‖ ^ 2 * ‖fourierEvalPoly (gbPoly S₃) j‖ ^ 2 =
      (ℓ : ℝ) * (mixedThreeEnergy S₁ S₂ S₃ : ℝ) := by
  have hcomplex :
      ((∑ j : ZMod ℓ, ‖fourierEvalPoly (gbPoly S₁) j‖ ^ 2 *
          ‖fourierEvalPoly (gbPoly S₂) j‖ ^ 2 *
          ‖fourierEvalPoly (gbPoly S₃) j‖ ^ 2 : ℝ) : ℂ) =
        (ℓ : ℂ) * (mixedThreeEnergy S₁ S₂ S₃ : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, norm_sq_fourierEvalPoly_gbPoly_eq_sum_diffMult,
      Finset.sum_mul, Finset.mul_sum]
    have hcomm :
        (∑ j : ZMod ℓ, ∑ d₃ : ZMod ℓ, ∑ d₂ : ZMod ℓ, ∑ d₁ : ZMod ℓ,
            (diffMult S₁ d₁ : ℂ) * (primRoot ℓ) ^ (j.val * d₁.val) *
              ((diffMult S₂ d₂ : ℂ) * (primRoot ℓ) ^ (j.val * d₂.val)) *
              ((diffMult S₃ d₃ : ℂ) * (primRoot ℓ) ^ (j.val * d₃.val))) =
          ∑ d₁ : ZMod ℓ, ∑ d₂ : ZMod ℓ, ∑ d₃ : ZMod ℓ,
            ((diffMult S₁ d₁ : ℂ) * (diffMult S₂ d₂ : ℂ) * (diffMult S₃ d₃ : ℂ)) *
              ∑ j : ZMod ℓ, (primRoot ℓ) ^ (j.val * (d₁ + d₂ + d₃).val) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext d₃; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext d₃; arg 2; ext d₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext d₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦
        Finset.sum_congr rfl fun d₃ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (primRoot ℓ) ^ (j.val * d₁.val) * (primRoot ℓ) ^ (j.val * d₂.val) *
            (primRoot ℓ) ^ (j.val * d₃.val) =
          (primRoot ℓ) ^ (j.val * (d₁ + d₂ + d₃).val) := by
        rw [← primRoot_pow_mul_zmod, ← primRoot_pow_mul_zmod, ← primRoot_pow_add_zmod,
          ← primRoot_pow_mul_zmod, ← primRoot_pow_add_zmod]
        have hring : j * d₁ + j * d₂ + j * d₃ = j * (d₁ + d₂ + d₃) := by ring
        rw [hring, primRoot_pow_mul_zmod]
      calc
        (diffMult S₁ d₁ : ℂ) * (primRoot ℓ) ^ (j.val * d₁.val) *
            ((diffMult S₂ d₂ : ℂ) * (primRoot ℓ) ^ (j.val * d₂.val)) *
            ((diffMult S₃ d₃ : ℂ) * (primRoot ℓ) ^ (j.val * d₃.val)) =
          ((diffMult S₁ d₁ : ℂ) * (diffMult S₂ d₂ : ℂ) * (diffMult S₃ d₃ : ℂ)) *
            ((primRoot ℓ) ^ (j.val * d₁.val) * (primRoot ℓ) ^ (j.val * d₂.val) *
              (primRoot ℓ) ^ (j.val * d₃.val)) := by ring
        _ = ((diffMult S₁ d₁ : ℂ) * (diffMult S₂ d₂ : ℂ) * (diffMult S₃ d₃ : ℂ)) *
            (primRoot ℓ) ^ (j.val * (d₁ + d₂ + d₃).val) := by rw [hpow]
    rw [hcomm]
    simp_rw [sum_primRoot_mul_eq_ite ℓ]
    have hinner : ∀ d₁ d₂ : ZMod ℓ,
        (∑ d₃ : ZMod ℓ,
            ((diffMult S₁ d₁ : ℂ) * (diffMult S₂ d₂ : ℂ) * (diffMult S₃ d₃ : ℂ)) *
              (if d₁ + d₂ + d₃ = 0 then (ℓ : ℂ) else 0)) =
          (ℓ : ℂ) * ((diffMult S₁ d₁ : ℂ) * (diffMult S₂ d₂ : ℂ) *
            (diffMult S₃ (-(d₁ + d₂)) : ℂ)) := fun d₁ d₂ ↦ by
      rw [Finset.sum_eq_single (-(d₁ + d₂))]
      · simp; ring
      · intro d₃ _ hne
        have hsum : d₁ + d₂ + d₃ ≠ 0 := fun h0 ↦ hne (eq_neg_of_add_eq_zero_right h0)
        simp [hsum]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    simp_rw [hinner, ← Finset.mul_sum, mixedThreeEnergy_eq_sum_diffMult, Nat.cast_sum,
      Nat.cast_mul]
  exact_mod_cast hcomplex

/-- Sixth-moment Parseval identity `∑ j : ZMod ℓ, |a(ω^j)|⁶ = ℓ · T_3(S)`. -/
theorem sum_norm_fourierEvalPoly_pow_six {ℓ : ℕ} [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    ∑ j : ZMod ℓ, ‖fourierEvalPoly (gbPoly S) j‖ ^ 6 =
      (ℓ : ℝ) * (additiveThreeEnergy S : ℝ) := by
  have hpow : ∀ j : ZMod ℓ, ‖fourierEvalPoly (gbPoly S) j‖ ^ 6 =
      ‖fourierEvalPoly (gbPoly S) j‖ ^ 2 * ‖fourierEvalPoly (gbPoly S) j‖ ^ 2 *
        ‖fourierEvalPoly (gbPoly S) j‖ ^ 2 := fun _ ↦ by ring
  simp_rw [hpow]
  rw [sum_norm_fourierEvalPoly_mul_three, mixedThreeEnergy_self]

/-- Cubic Gram trace expansion of a generalized bicycle code into pure and mixed additive
`3`-energies:
`tr((H_X H_Xᵀ)³) = ℓ (T_3(S_a) + 3 T_3(S_a, S_a, S_b) + 3 T_3(S_a, S_b, S_b) + T_3(S_b))`. -/
theorem trace_gbHX_mul_transpose_cube {ℓ : ℕ} [NeZero ℓ] (Sa Sb : Finset (ZMod ℓ)) :
    ((toRealMatrix (gbHX Sa Sb) * (toRealMatrix (gbHX Sa Sb))ᵀ) ^ 3).trace =
      (ℓ : ℝ) * ((additiveThreeEnergy Sa : ℝ) + 3 * (mixedThreeEnergy Sa Sa Sb : ℝ) +
        3 * (mixedThreeEnergy Sa Sb Sb : ℝ) + (additiveThreeEnergy Sb : ℝ)) := by
  rw [gb_spectral_trace Sa Sb 3]
  have hexp : ∀ j : ZMod ℓ,
      (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 + ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2) ^ 3 =
        ‖fourierEvalPoly (gbPoly Sa) j‖ ^ 6 +
          3 * (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 * ‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 *
            ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2) +
          3 * (‖fourierEvalPoly (gbPoly Sa) j‖ ^ 2 * ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2 *
            ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 2) +
          ‖fourierEvalPoly (gbPoly Sb) j‖ ^ 6 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_norm_fourierEvalPoly_pow_six, sum_norm_fourierEvalPoly_mul_three,
    sum_norm_fourierEvalPoly_mul_three, sum_norm_fourierEvalPoly_pow_six]
  ring

/-- `T_3({0, 1, 3}) = 111` in `ZMod 7`. -/
theorem additiveThreeEnergy_exampleSet7 : additiveThreeEnergy exampleSet7 = 111 := by
  rw [additiveThreeEnergy_eq_sum_diffMult]
  simp_rw [diffMult_def, exampleSet7_def]
  decide

/-- `∑_{d ∈ ZMod 7} r_d({0, 1, 3})³ = 33`. -/
theorem sum_diffMult_cube_exampleSet7 : ∑ d : ZMod 7, diffMult exampleSet7 d ^ 3 = 33 := by
  simp_rw [diffMult_def, exampleSet7_def]
  decide

/-- Concrete witness showing `T_3(S) ≠ ∑_d r_d(S)³`: for `S = {0, 1, 3} ⊂ ZMod 7`,
`T_3(S) = 111 ≠ 33 = ∑_d r_d(S)³`. -/
theorem additiveThreeEnergy_exampleSet7_ne_sum_cube :
    additiveThreeEnergy exampleSet7 ≠ ∑ d : ZMod 7, diffMult exampleSet7 d ^ 3 := by
  rw [additiveThreeEnergy_exampleSet7, sum_diffMult_cube_exampleSet7]
  decide

end AdditiveThreeEnergy

end Papers.arxiv_2607_13666
