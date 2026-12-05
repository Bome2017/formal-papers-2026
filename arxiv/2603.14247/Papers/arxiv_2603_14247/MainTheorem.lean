module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen,
   "Towards the characterization of minimum weight codewords of Schubert codes",
   arXiv:2603.14247 (v2), https://arxiv.org/abs/2603.14247v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SchubertCode
public import PaperLib.LinearAlgebra.Grassmannian.SchubertSection
public import Papers.arxiv_2603_14247.SchubertSetup

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity

/-!
# Main Theorem: Maximum Hyperplane Sections and Minimum-Weight Codewords of Schubert Codes

Formalizes Section 6 (`Lemma \label{aux}`, `Theorem \label{main}`, and the concluding threshold
remark L1104–1108) together with the Section 3 recalls (`Theorem \label{thm}`, Ghorpade–Singh
Theorem 5.3, Remark `\label{where}` (a), (c)) and the Section 1 coding-theoretic characterization
of minimum-weight codewords of Schubert codes `C_α(ℓ, V_m, B)` for `q > q₀(ℓ)`, from Datta,
Dutta, and Johnsen, *Towards the characterization of minimum weight codewords of Schubert codes*,
`arXiv:2603.14247v2`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2603_14247.thm_maxSchubertHyperplaneSection`: Section 3 Theorem `\label{thm}`
  (`e_α(ℓ, m) = |Ω_α(b)| - q^{δ(α)}`).
* `Papers.arxiv_2603_14247.lemma_aux_real`, `Papers.arxiv_2603_14247.lemma_aux`: Section 6
  Lemma `\label{aux}`.
* `Papers.arxiv_2603_14247.thm_main_section_le`, `Papers.arxiv_2603_14247.thm_main_mwcc`,
  `Papers.arxiv_2603_14247.thm_main`, `Papers.arxiv_2603_14247.thm_main_of_one_le`: Section 6
  Theorem `\label{main}`, proving the sharp hyperplane-section upper bound
  `|P ∩ Ω_α(b)| ≤ |Ω_α(b)| - q^{δ(α)}` and proving the Minimum Weight Codewords Conjecture
  (`MWCCProp K V b α`) for all `q > q₀(ℓ)`.
* `Papers.arxiv_2603_14247.thresholdQ₀_three_lt_four`,
  `Papers.arxiv_2603_14247.mwcc_of_ell_two`, `Papers.arxiv_2603_14247.mwcc_of_ell_three`:
  concluding remark L1104–1108 (`q₀(2) = 2`, `q₀(3) < 4`, so `ℓ = 2` holds for `q ≥ 3` and
  `ℓ = 3` holds for `q ≥ 4`, with `q₀(ℓ) / ℓ → 1 / ln 2`).
* `Papers.arxiv_2603_14247.grassmannCode_parameters`,
  `Papers.arxiv_2603_14247.schubertCode_minWeight_iff_isSchubertDecomposableHyperplane`:
  Section 1 Grassmann code parameters and characterization of minimum-weight codewords of
  `C_α(ℓ, V_m, B)` for `q > q₀(ℓ)`.
* `Papers.arxiv_2603_14247.thm_main_nonvacuity_witness`: unconditional concrete witness on
  `Gr_{𝔽_3}(2, 4)` (`α = (1, 3)`, `q = 3 > q₀(2) = 2`, `[94, 5, 27]_3` Schubert code).
-/

public section

namespace Papers.arxiv_2603_14247

open scoped Finset Grassmannian LinearAlgebra.Projectivization

private lemma pow_schubertDim_le_natCard {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (β : Fin ℓ ↪o Fin m) :
    Fintype.card K ^ Grassmannian.schubertDim β ≤
      Nat.card (Grassmannian.schubertSubvariety b β) := by
  rw [Grassmannian.natCard_schubertSubvariety]
  exact Finset.single_le_sum
    (f := fun γ : Fin ℓ ↪o Fin m ↦ Fintype.card K ^ Grassmannian.schubertDim γ)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr le_rfl)

private lemma map_ofEq_isDecomposable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) {z : ⋀[K]^d₁ U} (hz : exteriorPower.IsDecomposable z) :
    exteriorPower.IsDecomposable
      (LinearEquiv.ofEq (⋀[K]^d₁ U) (⋀[K]^d₂ U) (congrArg (fun d ↦ ⋀[K]^d U) hd) z) := by
  subst hd
  exact hz

private lemma wedge_ofEq_eq {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {d₁ d₂ r : ℕ} (hd : d₁ = d₂) (z : ⋀[K]^d₁ U) :
    LinearMap.ker (exteriorPower.wedge K U d₂ r
      (LinearEquiv.ofEq (⋀[K]^d₁ U) (⋀[K]^d₂ U) (congrArg (fun d ↦ ⋀[K]^d U) hd) z)) =
      LinearMap.ker (exteriorPower.wedge K U d₁ r z) := by
  subst hd
  rfl

/-! ### 1. Section 3 Recalls: Theorem `\label{thm}` and Remark `\label{where}` -/

section Section3Recalls

/-- Section 3 Theorem `\label{thm}` (Xiang 2008, Theorem 2; Ghorpade–Singh 2018, Theorem 3.6):
for any finite field `K`, `e_α(ℓ, m) = |Ω_α(b)| - q^{δ(α)}`. -/
theorem thm_maxSchubertHyperplaneSection {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    Grassmannian.maxSchubertHyperplaneSection b α =
      Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ Grassmannian.schubertDim α :=
  Grassmannian.maxSchubertHyperplaneSection_eq b α

/-- Section 3 Theorem `\label{thm}` (upper-bound form): every Schubert hyperplane `P` of
`Ω_α(b)` meets `Ω_α(b)` in at most `|Ω_α(b)| - q^{δ(α)}` points. -/
theorem card_schubertHyperplane_le {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : Grassmannian.IsSchubertHyperplane b α P) :
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤
      Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ Grassmannian.schubertDim α :=
  Grassmannian.card_schubertHyperplane_le b α hP

/-- Section 3 (Ghorpade–Singh 2018, Theorem 5.3; L388): every Schubert decomposable hyperplane `P`
of `Ω_α(b)` meets `Ω_α(b)` in exact cardinality `|Ω_α(b)| - q^{δ(α)}`. -/
theorem card_schubertHyperplane_of_isSchubertDecomposableHyperplane
    {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : Grassmannian.IsSchubertDecomposableHyperplane b α P) :
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
      Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ Grassmannian.schubertDim α :=
  Grassmannian.card_schubertHyperplane_of_isSchubertDecomposableHyperplane b α hP

/-- Section 3 Remark `\label{where}` (a) (Ghorpade–Singh 2018, Theorem 5.5): if a Schubert
hyperplane `P` of `Ω_α(b)` is defined by a decomposable `(m - ℓ)`-vector and attains the bound
`|Ω_α(b)| - q^{δ(α)}`, then `P` is Schubert decomposable. -/
theorem isSchubertDecomposableHyperplane_of_isDecomposable_and_card_eq
    {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : Grassmannian.IsSchubertHyperplane b α P) {z : ⋀[K]^(m - ℓ) V}
    (hz : exteriorPower.IsDecomposable z)
    (hPeq : P = (LinearMap.ker (exteriorPower.wedge K V (m - ℓ) ℓ z)).projectivization ⊓
      (Grassmannian.pluckerSchubertSubspace b α).projectivization)
    (hcard : Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
      Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ Grassmannian.schubertDim α) :
    Grassmannian.IsSchubertDecomposableHyperplane b α P :=
  Grassmannian.isSchubertDecomposableHyperplane_of_isDecomposable_and_card_eq
    b α hP hz hPeq hcard

end Section3Recalls

/-! ### 2. Section 6 Lemma `\label{aux}` -/

section LemmaAux

/-- Lemma `\label{aux}` (real division form, matching L978–979): for `q = |K| > q₀(ℓ)`,
`((q^{m - α_k} - 1) / (q^{(m - α_k) - (ℓ - k)} - 1)) * (|Ω_{α'}| - q^{δ(α')}) < |Ω_α| -
  q^{δ(α)}`. -/
theorem lemma_aux_real {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (hq : thresholdQ₀ ℓ < (Fintype.card K : ℝ)) :
    (((Fintype.card K : ℝ) ^
        (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
        1) /
      ((Fintype.card K : ℝ) ^
        ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
          (ℓ - (lastGapIndex α + 1))) - 1)) *
      ((Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
          (schubertStepPred α hnc)) : ℝ) -
        (Fintype.card K : ℝ) ^ Grassmannian.schubertDim (schubertStepPred α hnc)) <
    (Nat.card (Grassmannian.schubertSubvariety b α) : ℝ) -
      (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α := by
  have hq_gt : (1 : ℝ) < Fintype.card K := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hk₁ := lastGapIndex_add_one_lt hnc
  have hk₀ := Nat.lt_of_succ_lt hk₁
  have hgap := gap_at_lastGapIndex hnc
  have hsub := sub_gap_eq_of_last_eq hnc hlast
  set e₁ := (m - ((α ⟨lastGapIndex α, hk₀⟩ : ℕ) + 1)) - (ℓ - (lastGapIndex α + 1))
  set e₂ := m - ((α ⟨lastGapIndex α, hk₀⟩ : ℕ) + 1)
  set c := ℓ - (lastGapIndex α + 1)
  have he₁_pos : 1 ≤ e₁ := by omega
  have he₂_eq : e₂ = e₁ + c := by omega
  have hden_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ e₁ - 1 :=
    sub_pos.mpr (one_lt_pow₀ hq_gt (by omega))
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
  set q : ℝ := (Fintype.card K : ℝ)
  set O : ℝ := (Nat.card (Grassmannian.schubertSubvariety b α) : ℝ)
  set O' : ℝ :=
    (Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) : ℝ)
  set d := Grassmannian.schubertDim α
  set d' := Grassmannian.schubertDim (schubertStepPred α hnc)
  have hdec := prop_ineq_dec_b_real b α hnc hlast hq
  change q ^ d' + (O - O') - q ^ d <
    q ^ ((α ⟨lastGapIndex α + 1, hk₁⟩ : ℕ) - (α ⟨lastGapIndex α, hk₀⟩ : ℕ) - 1) *
      (O - q ^ c * O') at hdec
  rw [← hsub] at hdec
  have hpow_e₂ : q ^ e₂ = q ^ e₁ * q ^ c := by rw [he₂_eq, pow_add]
  have hd_add : d = d' + c := (schubertDim_schubertStepPred_add α hnc).symm
  have hpow_d : q ^ d = q ^ d' * q ^ c := by rw [hd_add, pow_add]
  have hring :
      (O - q ^ d) * (q ^ e₁ - 1) - (q ^ e₂ - 1) * (O' - q ^ d') =
        q ^ e₁ * (O - q ^ c * O') - (q ^ d' + (O - O') - q ^ d) := by
    rw [hpow_e₂, hpow_d]
    ring
  linarith

/-- Lemma `\label{aux}` (natural-number product form): for `q = |K| > q₀(ℓ)`,
`(q^{m - α_k} - 1) * (|Ω_{α'}| - q^{δ(α')}) < (q^{(m - α_k) - (ℓ - k)} - 1) * (|Ω_α| -
  q^{δ(α)})`. -/
theorem lemma_aux {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (hq : thresholdQ₀ ℓ < (Fintype.card K : ℝ)) :
    (Fintype.card K ^
        (m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
        1) *
      (Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) -
        Fintype.card K ^ Grassmannian.schubertDim (schubertStepPred α hnc)) <
    (Fintype.card K ^
        ((m - ((α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) + 1)) -
          (ℓ - (lastGapIndex α + 1))) - 1) *
      (Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ Grassmannian.schubertDim α) := by
  have hk₁ := lastGapIndex_add_one_lt hnc
  have hk₀ := Nat.lt_of_succ_lt hk₁
  have hgap := gap_at_lastGapIndex hnc
  have hsub := sub_gap_eq_of_last_eq hnc hlast
  set e₁ := (m - ((α ⟨lastGapIndex α, hk₀⟩ : ℕ) + 1)) - (ℓ - (lastGapIndex α + 1))
  set e₂ := m - ((α ⟨lastGapIndex α, hk₀⟩ : ℕ) + 1)
  have he₁_pos : 1 ≤ e₁ := by omega
  have he₂_pos : 1 ≤ e₂ := by omega
  have hq_gt : (1 : ℝ) < Fintype.card K := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hden_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ e₁ - 1 :=
    sub_pos.mpr (one_lt_pow₀ hq_gt (by omega))
  have hreal := lemma_aux_real b α hnc hlast hq
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos] at hreal
  rw [← Nat.cast_lt (α := ℝ)]
  have h1 : 1 ≤ Fintype.card K ^ e₁ := Nat.one_le_pow _ _ Fintype.card_pos
  have h2 : 1 ≤ Fintype.card K ^ e₂ := Nat.one_le_pow _ _ Fintype.card_pos
  have h3 : Fintype.card K ^ Grassmannian.schubertDim (schubertStepPred α hnc) ≤
      Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc)) :=
    pow_schubertDim_le_natCard (truncBasis b) (schubertStepPred α hnc)
  have h4 : Fintype.card K ^ Grassmannian.schubertDim α ≤
      Nat.card (Grassmannian.schubertSubvariety b α) :=
    pow_schubertDim_le_natCard b α
  push_cast [h1, h2, h3, h4]
  linarith

end LemmaAux

/-! ### 3. Section 6 Theorem `\label{main}` and Concluding Remark -/

section MainTheorem

private theorem thm_main_induction {K : Type*} [Field K] [Fintype K] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module K V] {ℓ : ℕ},
      2 ≤ ℓ → ℓ < m → thresholdQ₀ ℓ < (Fintype.card K : ℝ) →
      ∀ (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m),
        (∀ P : Projectivization.Subspace K (⋀[K]^ℓ V),
          Grassmannian.IsSchubertHyperplane b α P →
          Nat.card {L : Grassmannian K ℓ V //
              L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤
            Nat.card (Grassmannian.schubertSubvariety b α) -
              Fintype.card K ^ Grassmannian.schubertDim α) ∧
        MWCCProp K V b α := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ ℓ hℓ2 hℓm hq b α
    by_cases hcons : IsConsecutive α
    · exact ⟨fun P hP ↦ card_schubertSection_le_of_isConsecutive (by omega) b hcons hP,
        mwcc_of_isConsecutive (by omega) b hcons⟩
    · have hnc : ¬ IsConsecutive α := hcons
      by_cases hlast :
          (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
            (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1
      · by_cases hm_succ : m = ℓ + 1
        · exact ⟨fun P hP ↦ card_schubertSection_of_succ_le hm_succ b α hP,
            mwccProp_iff.mpr fun P hP _ ↦
              isSchubertDecomposableHyperplane_of_isSchubertHyperplane_of_succ hm_succ b α hP⟩
        · have hm_ge : ℓ + 2 ≤ m := by omega
          have hboth : ∀ P : Projectivization.Subspace K (⋀[K]^ℓ V),
              Grassmannian.IsSchubertHyperplane b α P →
              (Nat.card {L : Grassmannian K ℓ V //
                  L ∈ Grassmannian.schubertSubvariety b α ∧
                    Grassmannian.pluckerEmbedding L ∈ P} ≤
                Nat.card (Grassmannian.schubertSubvariety b α) -
                  Fintype.card K ^ Grassmannian.schubertDim α) ∧
              (Nat.card {L : Grassmannian K ℓ V //
                  L ∈ Grassmannian.schubertSubvariety b α ∧
                    Grassmannian.pluckerEmbedding L ∈ P} =
                Nat.card (Grassmannian.schubertSubvariety b α) -
                  Fintype.card K ^ Grassmannian.schubertDim α →
                Grassmannian.IsSchubertDecomposableHyperplane b α P) := by
            intro P hP
            by_cases hcase2 :
                ∃ S ∈ strictContainedFamily b α hnc, Grassmannian.pluckerEmbedding '' S ⊆ P
            · -- Case 2: `P` contains some `S ∈ strictContainedFamily b α hnc`
              rcases hcase2 with ⟨S, hS, hsub⟩
              obtain ⟨bExt, hschub, hP_ext, hdec_iff, _, hsub_ext⟩ :=
                remark_salpha_part_a b hnc hlast hS hP hsub
              have hcont_ext :
                  ∀ L' ∈ Grassmannian.schubertSubvariety (truncBasis bExt)
                      (schubertStepPred α hnc),
                    Grassmannian.pluckerEmbedding
                      (Grassmannian.map (hyperplaneSubmodule bExt).subtype
                        (hyperplaneSubmodule bExt).injective_subtype L') ∈ P :=
                fun L' hL' ↦ hsub_ext ⟨_, ⟨L', hL', rfl⟩, rfl⟩
              obtain ⟨z', hPz, hPc_hyp, hiff⟩ :=
                exists_trunc_wedge_of_contains_stepPred bExt α hnc hlast hP_ext hcont_ext
              let Pc : Projectivization.Subspace K (⋀[K]^(ℓ - 1) (hyperplaneSubmodule bExt)) :=
                (LinearMap.ker
                  (exteriorPower.wedge K (hyperplaneSubmodule bExt)
                    (m - ℓ) (ℓ - 1) z')).projectivization ⊓
                  (Grassmannian.pluckerSchubertSubspace (truncBasis bExt)
                    (schubertTrunc α)).projectivization
              have hcard_ext_eq :=
                card_schubertHyperplane_eq_of_contains_stepPred bExt α hnc hlast hcont_ext hiff
              have hcard_b_eq :
                  Nat.card {L : Grassmannian K ℓ V //
                      L ∈ Grassmannian.schubertSubvariety b α ∧
                        Grassmannian.pluckerEmbedding L ∈ P} =
                    Nat.card (Grassmannian.schubertSubvariety (truncBasis bExt)
                      (schubertStepPred α hnc)) +
                      Fintype.card K ^ (m - ℓ) *
                        Nat.card {Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule bExt) //
                          Lc ∈ Grassmannian.schubertSubvariety (truncBasis bExt)
                            (schubertTrunc α) ∧
                            Grassmannian.pluckerEmbedding Lc ∈ Pc} := by
                rw [← hschub]
                exact hcard_ext_eq
              have hPc_pair :
                  (Nat.card {Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule bExt) //
                      Lc ∈ Grassmannian.schubertSubvariety (truncBasis bExt) (schubertTrunc α) ∧
                        Grassmannian.pluckerEmbedding Lc ∈ Pc} ≤
                    Nat.card (Grassmannian.schubertSubvariety (truncBasis bExt)
                        (schubertTrunc α)) -
                      Fintype.card K ^ Grassmannian.schubertDim (schubertTrunc α)) ∧
                  (Nat.card {Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule bExt) //
                      Lc ∈ Grassmannian.schubertSubvariety (truncBasis bExt) (schubertTrunc α) ∧
                        Grassmannian.pluckerEmbedding Lc ∈ Pc} =
                    Nat.card (Grassmannian.schubertSubvariety (truncBasis bExt)
                        (schubertTrunc α)) -
                      Fintype.card K ^ Grassmannian.schubertDim (schubertTrunc α) →
                    Grassmannian.IsSchubertDecomposableHyperplane (truncBasis bExt)
                      (schubertTrunc α) Pc) := by
                rcases eq_or_lt_of_le hℓ2 with rfl | hℓ3
                · have hcons_trunc : IsConsecutive (schubertTrunc α) :=
                    (isConsecutive_def _).mpr fun j hj ↦ absurd hj (by have := j.isLt; omega)
                  exact ⟨card_schubertSection_le_of_isConsecutive (by omega)
                      (truncBasis bExt) hcons_trunc hPc_hyp,
                    fun h ↦ mwccProp_iff.mp (mwcc_of_isConsecutive (by omega)
                      (truncBasis bExt) hcons_trunc) Pc hPc_hyp h⟩
                · have hq_pred : thresholdQ₀ (ℓ - 1) < (Fintype.card K : ℝ) :=
                    lt_trans (thresholdQ₀_strictMono (by omega) (by omega)) hq
                  obtain ⟨ih_le, ih_mwcc⟩ := ih (m - 1) (by omega) (by omega : 2 ≤ ℓ - 1)
                    (by omega : ℓ - 1 < m - 1) hq_pred (truncBasis bExt) (schubertTrunc α)
                  exact ⟨ih_le Pc hPc_hyp, fun h ↦ mwccProp_iff.mp ih_mwcc Pc hPc_hyp h⟩
              have hdec_ext := prop_ineq_dec_a bExt α hnc hlast
              rw [hschub] at hdec_ext
              have hdim_trunc :=
                schubertDim_schubertTrunc_add_of_last_eq (by omega : 1 ≤ ℓ) α hlast
              have hpow_dim : Fintype.card K ^ Grassmannian.schubertDim α =
                  Fintype.card K ^ (m - ℓ) *
                    Fintype.card K ^ Grassmannian.schubertDim (schubertTrunc α) := by
                rw [← hdim_trunc, add_comm, pow_add]
              have hle_trunc : Fintype.card K ^ Grassmannian.schubertDim (schubertTrunc α) ≤
                  Nat.card (Grassmannian.schubertSubvariety (truncBasis bExt)
                    (schubertTrunc α)) :=
                pow_schubertDim_le_natCard (truncBasis bExt) (schubertTrunc α)
              have hsub_eq :
                  Nat.card (Grassmannian.schubertSubvariety b α) -
                      Fintype.card K ^ Grassmannian.schubertDim α =
                    Nat.card (Grassmannian.schubertSubvariety (truncBasis bExt)
                      (schubertStepPred α hnc)) +
                      Fintype.card K ^ (m - ℓ) *
                        (Nat.card (Grassmannian.schubertSubvariety (truncBasis bExt)
                            (schubertTrunc α)) -
                          Fintype.card K ^ Grassmannian.schubertDim (schubertTrunc α)) := by
                rw [hdec_ext, hpow_dim, Nat.mul_sub]
                have hmul_le : Fintype.card K ^ (m - ℓ) *
                    Fintype.card K ^ Grassmannian.schubertDim (schubertTrunc α) ≤
                    Fintype.card K ^ (m - ℓ) *
                      Nat.card (Grassmannian.schubertSubvariety (truncBasis bExt)
                        (schubertTrunc α)) :=
                  Nat.mul_le_mul_left _ hle_trunc
                omega
              refine ⟨?_, fun hcard ↦ ?_⟩
              · rw [hcard_b_eq, hsub_eq]
                exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hPc_pair.1) _
              · have hcard_c :
                    Nat.card {Lc : Grassmannian K (ℓ - 1) (hyperplaneSubmodule bExt) //
                        Lc ∈ Grassmannian.schubertSubvariety (truncBasis bExt)
                          (schubertTrunc α) ∧
                          Grassmannian.pluckerEmbedding Lc ∈ Pc} =
                      Nat.card (Grassmannian.schubertSubvariety (truncBasis bExt)
                          (schubertTrunc α)) -
                        Fintype.card K ^ Grassmannian.schubertDim (schubertTrunc α) := by
                  rw [hcard_b_eq, hsub_eq] at hcard
                  exact Nat.eq_of_mul_eq_mul_left (pow_pos Fintype.card_pos _)
                    (Nat.add_left_cancel hcard)
                have hPc_dec := hPc_pair.2 hcard_c
                rcases (Grassmannian.isSchubertDecomposableHyperplane_def
                    (truncBasis bExt) (schubertTrunc α) Pc).mp hPc_dec with
                  ⟨_, z₁', hz₁'_schub, hPc_z₁⟩
                have hz₁'_dec : exteriorPower.IsDecomposable z₁' :=
                  ((Grassmannian.isSchubertDecomposableElem_iff
                    (truncBasis bExt) (schubertTrunc α) z₁').mp hz₁'_schub).1
                have hsub_dim : (m - 1) - (ℓ - 1) = m - ℓ := by omega
                let z₀' : ⋀[K]^(m - ℓ) (hyperplaneSubmodule bExt) :=
                  LinearEquiv.ofEq (⋀[K]^((m - 1) - (ℓ - 1)) (hyperplaneSubmodule bExt))
                    (⋀[K]^(m - ℓ) (hyperplaneSubmodule bExt))
                    (congrArg (fun d ↦ ⋀[K]^d (hyperplaneSubmodule bExt)) hsub_dim) z₁'
                have hz₀'_dec : exteriorPower.IsDecomposable z₀' :=
                  map_ofEq_isDecomposable hsub_dim hz₁'_dec
                have hPc_z₀ : Pc =
                    (LinearMap.ker (exteriorPower.wedge K (hyperplaneSubmodule bExt)
                      (m - ℓ) (ℓ - 1) z₀')).projectivization ⊓
                      (Grassmannian.pluckerSchubertSubspace (truncBasis bExt)
                        (schubertTrunc α)).projectivization := by
                  rw [hPc_z₁, wedge_ofEq_eq hsub_dim z₁']
                obtain ⟨z₀, hz₀_dec, hP_z₀⟩ :=
                  exists_decomposable_of_contains_stepPred_and_trunc_decomposable
                    bExt α hnc hlast hPz hPc_hyp ⟨z₀', hz₀'_dec, hPc_z₀⟩
                have hcard_ext :
                    Nat.card {L : Grassmannian K ℓ V //
                        L ∈ Grassmannian.schubertSubvariety bExt α ∧
                          Grassmannian.pluckerEmbedding L ∈ P} =
                      Nat.card (Grassmannian.schubertSubvariety bExt α) -
                        Fintype.card K ^ Grassmannian.schubertDim α := by
                  rw [hschub]
                  exact hcard
                exact hdec_iff.mp
                  (Grassmannian.isSchubertDecomposableHyperplane_of_isDecomposable_and_card_eq
                    bExt α hP_ext hz₀_dec hP_z₀ hcard_ext)
            · -- Case 1: `P` does not contain any `S ∈ strictContainedFamily b α hnc`
              push Not at hcase2
              let M := Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
                (schubertStepPred α hnc)) -
                Fintype.card K ^ Grassmannian.schubertDim (schubertStepPred α hnc)
              have hM : ∀ S ∈ strictContainedFamily b α hnc,
                  Nat.card {L : Grassmannian K ℓ V //
                    L ∈ S ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤ M := by
                intro S hS
                obtain ⟨bExt, P', _, hP', _, hcard_S⟩ :=
                  remark_salpha_part_b b hnc hlast hS hP (hcase2 S hS)
                rw [hcard_S]
                obtain ⟨ih_le, _⟩ := ih (m - 1) (by omega) hℓ2 (by omega : ℓ < m - 1) hq
                  (truncBasis bExt) (schubertStepPred α hnc)
                have hle_ext := ih_le P' hP'
                have hcard_indep :
                    Nat.card (Grassmannian.schubertSubvariety (truncBasis bExt)
                        (schubertStepPred α hnc)) =
                      Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
                        (schubertStepPred α hnc)) := by
                  rw [Grassmannian.natCard_schubertSubvariety,
                    Grassmannian.natCard_schubertSubvariety]
                rwa [hcard_indep] at hle_ext
              have hdc := doubleCounting_real_le b hnc hlast P hM
              have hle_step := pow_schubertDim_le_natCard (truncBasis b) (schubertStepPred α hnc)
              have hM_real : (M : ℝ) =
                  (Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
                      (schubertStepPred α hnc)) : ℝ) -
                    (Fintype.card K : ℝ) ^ Grassmannian.schubertDim (schubertStepPred α hnc) := by
                change ((Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
                    (schubertStepPred α hnc)) -
                    Fintype.card K ^ Grassmannian.schubertDim (schubertStepPred α hnc) : ℕ) : ℝ) = _
                rw [Nat.cast_sub hle_step, Nat.cast_pow]
              rw [hM_real] at hdc
              have hstrict_real := lt_of_le_of_lt hdc (lemma_aux_real b α hnc hlast hq)
              have hle_main := pow_schubertDim_le_natCard b α
              have hstrict_nat :
                  Nat.card {L : Grassmannian K ℓ V //
                      L ∈ Grassmannian.schubertSubvariety b α ∧
                        Grassmannian.pluckerEmbedding L ∈ P} <
                    Nat.card (Grassmannian.schubertSubvariety b α) -
                      Fintype.card K ^ Grassmannian.schubertDim α := by
                rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub hle_main, Nat.cast_pow]
                exact hstrict_real
              exact ⟨hstrict_nat.le, fun hcard ↦ absurd hcard hstrict_nat.ne⟩
          exact ⟨fun P hP ↦ (hboth P hP).1, mwccProp_iff.mpr fun P hP hcard ↦ (hboth P hP).2 hcard⟩
      · -- Subcase `α_{ℓ-1} < m - 1`: truncate ambient space to `b.flag (α_{ℓ-1}).succ`
        have hlast_lt :
            (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
              (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) < m - 1 := by
          have := (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
            (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩).isLt
          omega
        let r := (α ⟨ℓ - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : ℕ) + 1
        have hr_lt : r < m := by omega
        let bU := Grassmannian.truncatedFlagBasis b (by omega) α
        let αU := Grassmannian.truncatedSchubertIndex (by omega) α
        have hncU : ¬ IsConsecutive αU := by
          intro hconsU
          apply hnc
          rw [isConsecutive_def]
          intro j hj
          have h1 := (isConsecutive_def αU).mp hconsU j hj
          simpa [αU, Grassmannian.val_truncatedSchubertIndex] using h1
        have hℓr : ℓ < r := lt_of_not_isConsecutive hncU
        obtain ⟨ih_le, ih_mwcc⟩ := ih r hr_lt hℓ2 hℓr hq bU αU
        refine ⟨fun P hP ↦ ?_, mwccProp_iff.mpr fun P hP hcard ↦ ?_⟩
        · rcases exists_truncated_hyperplane b (by omega) α hP with ⟨P', _, hP', hcardP⟩
          rw [hcardP, ← natCard_schubertSubvariety_truncated b (by omega) α,
            ← schubertDim_truncated_eq (by omega) α]
          exact ih_le P' hP'
        · rcases exists_truncated_hyperplane b (by omega) α hP with
            ⟨P', hP_span, hP', hcardP⟩
          rw [hP_span, isSchubertDecomposableHyperplane_truncated_iff b (by omega) α P']
          refine mwccProp_iff.mp ih_mwcc P' hP' ?_
          rw [← hcardP, natCard_schubertSubvariety_truncated b (by omega) α,
            schubertDim_truncated_eq (by omega) α]
          exact hcard

/-- Section 6 Theorem `\label{main}` (hyperplane section bound): for `q = |K| > q₀(ℓ)` and
`2 ≤ ℓ < m`, every Schubert hyperplane `P` of `Ω_α(b)` meets `Ω_α(b)` in at most
`|Ω_α(b)| - q^{δ(α)}` points. -/
theorem thm_main_section_le {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hq : thresholdQ₀ ℓ < (Fintype.card K : ℝ))
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : Grassmannian.IsSchubertHyperplane b α P) :
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤
      Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ Grassmannian.schubertDim α :=
  (thm_main_induction m hℓ hℓm hq b α).1 P hP

/-- Section 6 Theorem `\label{main}` (Minimum Weight Codewords Conjecture): for `q = |K| > q₀(ℓ)`
and `2 ≤ ℓ < m`, `MWCCProp K V b α` holds — every Schubert hyperplane attaining the maximum
hyperplane section `|Ω_α(b)| - q^{δ(α)}` is Schubert decomposable. -/
theorem thm_main_mwcc {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hq : thresholdQ₀ ℓ < (Fintype.card K : ℝ))
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    MWCCProp K V b α :=
  (thm_main_induction m hℓ hℓm hq b α).2

/-- Section 6 Theorem `\label{main}` (combined statement): for `q = |K| > q₀(ℓ)` and `2 ≤ ℓ < m`,
every Schubert hyperplane `P` of `Ω_α(b)` satisfies `|P ∩ Ω_α(b)| ≤ |Ω_α(b)| - q^{δ(α)}`, with
equality if and only if `P` is Schubert decomposable. -/
theorem thm_main {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hℓm : ℓ < m) (hq : thresholdQ₀ ℓ < (Fintype.card K : ℝ))
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    Grassmannian.maxSchubertHyperplaneSection b α =
        Nat.card (Grassmannian.schubertSubvariety b α) -
          Fintype.card K ^ Grassmannian.schubertDim α ∧
      ∀ P : Projectivization.Subspace K (⋀[K]^ℓ V),
        Grassmannian.IsSchubertHyperplane b α P →
        Nat.card {L : Grassmannian K ℓ V //
            L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤
          Nat.card (Grassmannian.schubertSubvariety b α) -
            Fintype.card K ^ Grassmannian.schubertDim α ∧
        (Nat.card {L : Grassmannian K ℓ V //
            L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
          Nat.card (Grassmannian.schubertSubvariety b α) -
            Fintype.card K ^ Grassmannian.schubertDim α ↔
          Grassmannian.IsSchubertDecomposableHyperplane b α P) := by
  refine ⟨Grassmannian.maxSchubertHyperplaneSection_eq b α, fun P hP ↦ ⟨?_, ⟨?_, ?_⟩⟩⟩
  · exact thm_main_section_le hℓ hℓm hq b α hP
  · exact mwccProp_iff.mp (thm_main_mwcc hℓ hℓm hq b α) P hP
  · exact Grassmannian.card_schubertHyperplane_of_isSchubertDecomposableHyperplane b α

/-- Extension of Theorem `\label{main}` to all `1 ≤ ℓ ≤ m` when `q = |K| > q₀(ℓ)` for `ℓ ≥ 2`
(combining `ℓ = 1` unconditionally via Remark `\label{rem1:dec}` (b), `ℓ = m` via Remark
`\label{trivialcases}` (I), and `2 ≤ ℓ < m` via Theorem `\label{main}`). -/
theorem thm_main_of_one_le {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (hq : 2 ≤ ℓ → thresholdQ₀ ℓ < (Fintype.card K : ℝ))
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    MWCCProp K V b α := by
  rcases eq_or_lt_of_le hℓm with rfl | hlt
  · have hcons : IsConsecutive α := by
      rw [isConsecutive_def]
      intro j hj
      have hstrict : StrictMono (fun t : Fin ℓ ↦ (α t : ℕ)) :=
        fun _ _ h ↦ Fin.lt_def.mp (α.strictMono h)
      have hstep1 := hstrict.add_sub_le_nat (i := j) (j := ⟨(j : ℕ) + 1, hj⟩)
        (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      have hstep2 := hstrict.add_sub_le_nat
        (i := ⟨(j : ℕ) + 1, hj⟩) (j := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩)
        (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      have h1 := Grassmannian.val_le_orderEmbedding_apply α j
      have h3 := (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).isLt
      dsimp only at hstep1 hstep2
      omega
    exact mwcc_of_isConsecutive hℓ b hcons
  · rcases eq_or_lt_of_le hℓ with rfl | hℓ2
    · rw [mwccProp_iff]
      intro P hP _
      exact isSchubertDecomposableHyperplane_of_fin_one hlt b α hP
    · exact thm_main_mwcc hℓ2 hlt (hq hℓ2) b α

/-- Concluding remark (L1105): `q₀(3) = 2 + √2 < 4`. -/
theorem thresholdQ₀_three_lt_four : thresholdQ₀ 3 < 4 := by
  rw [thresholdQ₀_eq_one_add (by omega : 2 ≤ 3)]
  let c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / ((3 : ℝ) - 1))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_sq : c ^ 2 = 2 := by
    rw [← Real.rpow_natCast c 2]
    change ((2 : ℝ) ^ ((1 : ℝ) / ((3 : ℝ) - 1))) ^ (2 : ℝ) = 2
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlt_sq : ((4 : ℝ) / 3) ^ 2 < c ^ 2 := by
    rw [hc_sq]
    norm_num
  have hlt_c : (4 : ℝ) / 3 < c := lt_of_pow_lt_pow_left₀ 2 hc_pos.le hlt_sq
  have hcm : 0 < c - 1 := by linarith
  have hdiv : 1 / (c - 1) < 3 := by
    rw [div_lt_iff₀ hcm]
    linarith
  change 1 + 1 / (c - 1) < 4
  linarith

/-- Concluding remark (L1105): for `ℓ = 2`, MWCC holds over every finite field `𝔽_q` with
`q ≥ 3` (since `q₀(2) = 2`). -/
theorem mwcc_of_ell_two {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {m : ℕ} (hm : 2 ≤ m) (hq : 3 ≤ Fintype.card K)
    (b : Module.Basis (Fin m) K V) (α : Fin 2 ↪o Fin m) :
    MWCCProp K V b α := by
  have hq' : thresholdQ₀ 2 < (Fintype.card K : ℝ) := by
    rw [thresholdQ₀_two]
    exact_mod_cast (by omega : 2 < Fintype.card K)
  exact thm_main_of_one_le (by omega) hm (fun _ ↦ hq') b α

/-- Concluding remark (L1105): for `ℓ = 3`, MWCC holds over every finite field `𝔽_q` with
`q ≥ 4` (since `q₀(3) < 4`). -/
theorem mwcc_of_ell_three {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {m : ℕ} (hm : 3 ≤ m) (hq : 4 ≤ Fintype.card K)
    (b : Module.Basis (Fin m) K V) (α : Fin 3 ↪o Fin m) :
    MWCCProp K V b α := by
  have hq' : thresholdQ₀ 3 < (Fintype.card K : ℝ) :=
    lt_of_lt_of_le thresholdQ₀_three_lt_four (by exact_mod_cast hq)
  exact thm_main_of_one_le (by omega) hm (fun _ ↦ hq') b α

end MainTheorem

/-! ### 4. Section 1 Coding-Theoretic Characterization and Non-Vacuity Witness -/

section CodingCharacterizationAndWitness

open PaperLib

/-- Section 1 (L160–165): length, dimension, and minimum Hamming distance of the Schubert code
`C_α(ℓ, V_m, B)` over `𝔽_q`. -/
theorem schubertCode_parameters {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) [Fintype (Grassmannian.schubertSubvariety b α)] :
    Module.finrank K (Grassmannian.schubertCode b α) = (Finset.Iic α).card ∧
      Set.hammingMinDist (Grassmannian.schubertCode b α :
          Set (Grassmannian.schubertSubvariety b α → K)) =
        Fintype.card K ^ Grassmannian.schubertDim α :=
  ⟨Grassmannian.finrank_schubertCode b α, Grassmannian.hammingMinDist_schubertCode b α⟩

/-- Section 1 (L166–167): length, dimension, and minimum Hamming distance of the Grassmann code
`C_α(ℓ, V_m, B)` when `α = topSchubertIndex hℓm`. -/
theorem grassmannCode_parameters {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓm : ℓ ≤ m)
    [Fintype (Grassmannian.schubertSubvariety b (Grassmannian.topSchubertIndex hℓm))] :
    Nat.card (Grassmannian.schubertSubvariety b (Grassmannian.topSchubertIndex hℓm)) =
        qBinom (Fintype.card K) m ℓ ∧
      Module.finrank K (Grassmannian.schubertCode b (Grassmannian.topSchubertIndex hℓm)) =
        Nat.choose m ℓ ∧
      Set.hammingMinDist (Grassmannian.schubertCode b (Grassmannian.topSchubertIndex hℓm) :
          Set (Grassmannian.schubertSubvariety b (Grassmannian.topSchubertIndex hℓm) → K)) =
        Fintype.card K ^ (ℓ * (m - ℓ)) :=
  ⟨Grassmannian.card_topSchubertSubvariety b hℓm, Grassmannian.finrank_grassmannCode b hℓm,
    Grassmannian.hammingMinDist_grassmannCode b hℓm⟩

/-- Section 1 & Theorem `\label{main}` (coding-theoretic formulation): for `1 ≤ ℓ ≤ m` and
`q = |K| > q₀(ℓ)` (when `ℓ ≥ 2`), a nonzero codeword `schubertCodeEval b α φ` of the Schubert code
`C_α(ℓ, V_m, B)` has minimum Hamming weight `q^{δ(α)}` if and only if its corresponding Schubert
hyperplane `schubertHyperplaneOfDual b α φ` is Schubert decomposable. -/
theorem schubertCode_minWeight_iff_isSchubertDecomposableHyperplane
    {K V : Type*} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (hq : 2 ≤ ℓ → thresholdQ₀ ℓ < (Fintype.card K : ℝ))
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    [Fintype (Grassmannian.schubertSubvariety b α)]
    {φ : Module.Dual K (Grassmannian.pluckerSchubertSubspace b α)} (hφ : φ ≠ 0) :
    hammingNorm (Grassmannian.schubertCodeEval b α φ) =
        Set.hammingMinDist (Grassmannian.schubertCode b α :
          Set (Grassmannian.schubertSubvariety b α → K)) ↔
      Grassmannian.IsSchubertDecomposableHyperplane b α
        (Grassmannian.schubertHyperplaneOfDual b α φ) := by
  rw [Grassmannian.hammingNorm_schubertCodeEval_eq_minDist_iff b α hφ]
  exact ⟨mwccProp_iff.mp (thm_main_of_one_le hℓ hℓm hq b α) _
      (Grassmannian.isSchubertHyperplane_schubertHyperplaneOfDual b α hφ),
    Grassmannian.card_schubertHyperplane_of_isSchubertDecomposableHyperplane b α⟩

/-- Unconditional joint-hypothesis non-vacuity witness for `thm_main` and
`schubertCode_minWeight_iff_isSchubertDecomposableHyperplane`: over `𝔽_3 = ZMod 3`, with `ℓ = 2`,
`m = 4`, and non-consecutive divisor index `α = (1, 3)`, we have `q = 3 > q₀(2) = 2`,
`δ(α) = 3`, minimum distance `27`, and a Schubert decomposable hyperplane attaining the exact
minimum weight. -/
theorem thm_main_nonvacuity_witness :
    let K := ZMod 3
    let b := Pi.basisFun K (Fin 4)
    let α := Grassmannian.schubertDivisorIndex24
    let _ : Fintype (Grassmannian.schubertSubvariety b α) := Fintype.ofFinite _
    thresholdQ₀ 2 < (Fintype.card K : ℝ) ∧
      ¬ IsConsecutive α ∧
      Grassmannian.schubertDim α = 3 ∧
      Set.hammingMinDist (Grassmannian.schubertCode b α :
          Set (Grassmannian.schubertSubvariety b α → K)) = 27 ∧
      ∃ P : Projectivization.Subspace K (⋀[K]^2 (Fin 4 → K)),
        Grassmannian.IsSchubertDecomposableHyperplane b α P ∧
        Nat.card {L : Grassmannian K 2 (Fin 4 → K) //
            L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
          Nat.card (Grassmannian.schubertSubvariety b α) - 27 := by
  intro K b α _
  have hq : thresholdQ₀ 2 < (Fintype.card K : ℝ) := by
    rw [thresholdQ₀_two, ZMod.card]
    norm_num
  have hnc : ¬ IsConsecutive α := by
    rw [not_isConsecutive_iff]
    refine ⟨0, by decide, ?_⟩
    simp [α]
  have hdim : Grassmannian.schubertDim α = 3 := Grassmannian.schubertDim_schubertDivisorIndex24
  have hpow : Fintype.card K ^ Grassmannian.schubertDim α = 27 := by
    rw [hdim, ZMod.card]
    norm_num
  obtain ⟨P, hP⟩ := Grassmannian.exists_schubertDecomposableHyperplane b α
  have hsec := (thm_main (by decide : 2 ≤ 2) (by decide : 2 < 4) hq b α).2 P
    ((Grassmannian.isSchubertDecomposableHyperplane_def b α P).mp hP).1
  refine ⟨hq, hnc, hdim, ?_, P, hP, ?_⟩
  · rw [Grassmannian.hammingMinDist_schubertCode, hpow]
  · rw [hpow] at hsec
    exact hsec.2.mpr hP

/-- Unconditional `ℓ = 1` witness for `thm_main_of_one_le` and
`schubertCode_minWeight_iff_isSchubertDecomposableHyperplane`: over `𝔽_2 = ZMod 2`, with `ℓ = 1`,
`m = 3`, and `α = (2)` (`Fin 1 ↪o Fin 3`), the guarded hypothesis `2 ≤ 1 → ...` is discharged
without evaluating `thresholdQ₀ 1`, giving minimum distance `4` and `MWCCProp`. -/
theorem thm_main_of_one_le_ell_one_witness :
    let K := ZMod 2
    let b := Pi.basisFun K (Fin 3)
    let α : Fin 1 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![2] (fun i j hij ↦ by
      fin_cases i; fin_cases j; simp at hij)
    let _ : Fintype (Grassmannian.schubertSubvariety b α) := Fintype.ofFinite _
    MWCCProp K (Fin 3 → K) b α ∧
      Set.hammingMinDist (Grassmannian.schubertCode b α :
          Set (Grassmannian.schubertSubvariety b α → K)) = 4 := by
  intro K b α _
  refine ⟨thm_main_of_one_le (by decide) (by decide) (fun h ↦ absurd h (by decide)) b α, ?_⟩
  rw [Grassmannian.hammingMinDist_schubertCode, Grassmannian.schubertDim_def,
    Fin.sum_univ_one, ZMod.card]
  rfl

end CodingCharacterizationAndWitness

end Papers.arxiv_2603_14247
