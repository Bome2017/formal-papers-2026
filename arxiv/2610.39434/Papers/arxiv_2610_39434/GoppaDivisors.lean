module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Chen, Chuangqiang Hu, Guorui Ma,
   "Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus",
   arXiv:2610.39434 (v1), https://arxiv.org/abs/2610.39434v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GoppaCode

import PaperLib.FieldTheory.FunctionField.LinearSeries
import TauCeti.FieldTheory.FunctionField.Consequences.Clifford

/-!
# Divisors, Riemann–Roch Bounds, and MDS Goppa Codes (`arXiv:2610.39434v1`)

This module formalizes Subsections 1.1 and 1.2 of Haojie Chen, Chuangqiang Hu, and Guorui Ma,
*Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus*
(`arXiv:2610.39434v1`), establishing:

* Small-degree Riemann–Roch dimension bound `dim_le_genus_of_degree_le`.
* Degree, dimension, and divisor-vanishing characterizations of MDS functional Goppa codes:
  `degree_and_dim_of_code_cutoffs`, `isMDS_goppaEvalCode_iff_forall_finset`, and
  `isMDS_goppaEvalCode_iff_forall_divisor`.

## Main declarations

* `Papers.arxiv_2610_39434.dim_le_genus_of_degree_le`
* `Papers.arxiv_2610_39434.degree_and_dim_of_code_cutoffs`
* `Papers.arxiv_2610_39434.isMDS_goppaEvalCode_iff_forall_finset`
* `Papers.arxiv_2610_39434.isMDS_goppaEvalCode_iff_forall_divisor`

## Source correspondence

* Subsection 1.1 (`\eqref{eq:small-degree}`): `dim_le_genus_of_degree_le`.
* Subsection 1.2 (`\label{prop:code-divisors}`, `\eqref{eq:degree-dimension}`,
  `\eqref{eq:mds-vanishing}`): `degree_and_dim_of_code_cutoffs`,
  `isMDS_goppaEvalCode_iff_forall_finset`, `isMDS_goppaEvalCode_iff_forall_divisor`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti AlgebraicGeometry Divisor
open scoped BigOperators WithZero

namespace Papers.arxiv_2610_39434

/-! ### Subsection 1.1: Divisors and Riemann–Roch Spaces -/

section RiemannRochSmallDegree

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Over an exact constant field `k` of a function field `F / k` of genus `g`, every divisor `A`
with `deg A ≤ 2 * g - 1` satisfies `ℓ(A) ≤ g`. -/
theorem dim_le_genus_of_degree_le (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {A : Divisor k F} (hA : Divisor.degree A ≤ 2 * (genus k F : ℤ) - 1) :
    A.dim ≤ genus k F := by
  by_cases hhigh : 2 * (genus k F : ℤ) - 1 ≤ Divisor.degree A
  · have heq :=
      Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex hhigh
    omega
  · by_cases hneg : Divisor.degree A < 0
    · rw [Divisor.dim_eq_zero_of_degree_neg hF hneg]
      exact Nat.zero_le _
    · have hcliff :=
        Divisor.two_mul_dim_le_degree_add_two hF hex (D := A) (by omega) (by omega)
      omega

private lemma indexOfSpecialty_le_genus_of_neg_one_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (hD : -1 ≤ Divisor.degree D) :
    D.indexOfSpecialty ≤ genus k F := by
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hF hex
  have hg := hW.genus_eq hF hex
  have hdegW := hW.degree_eq hF hex
  rw [hW.indexOfSpecialty_eq hF hex D]
  have hsub : Divisor.degree (W - D) = Divisor.degree W - Divisor.degree D := map_sub _ W D
  exact Nat.cast_le.mpr (dim_le_genus_of_degree_le hF hex (by rw [hsub, hdegW, hg]; omega))

end RiemannRochSmallDegree

/-! ### Subsection 1.2: Evaluation Codes and the MDS Condition -/

section GoppaCodeDivisors

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma coeff_sub_finset_sum_of_mem {n : ℕ} {P : Fin n → Place k F}
    (hPinj : Function.Injective P) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) :
    (G - ∑ j ∈ T, WeilDivisor.ofPoint (P j)).coeff (P i) = -1 := by
  rw [WeilDivisor.coeff_sub, hGdisj i]
  have hsum : (∑ j ∈ T, WeilDivisor.ofPoint (P j)).coeff (P i) = 1 := by
    rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · exact WeilDivisor.coeff_ofPoint_self (P i)
    · intro j _ hji
      exact WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm)
    · intro hmem
      exact absurd hi hmem
  omega

private lemma coeff_sub_finset_sum_of_forall_ne {n : ℕ} {P : Fin n → Place k F}
    {G : Divisor k F} {T : Finset (Fin n)} {Q : Place k F} (hQ : ∀ i ∈ T, Q ≠ P i) :
    (G - ∑ j ∈ T, WeilDivisor.ofPoint (P j)).coeff Q = G.coeff Q := by
  rw [WeilDivisor.coeff_sub]
  have hsum : (∑ j ∈ T, WeilDivisor.ofPoint (P j)).coeff Q = 0 := by
    rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j hj ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ j hj)
  omega

/-- Degree and dimension relations for functional Goppa evaluation codes: when `g ≥ 1`,
`dim C_L(D, G) = k_c`, and `k_c, n - k_c ≥ g + 1`, we have `2g ≤ deg G = k_c + g - 1 < n` and
`ℓ(G) = k_c`. -/
theorem degree_and_dim_of_code_cutoffs (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hk_ge : genus k F + 1 ≤ k_c) (hnk_ge : genus k F + 1 ≤ n - k_c) :
    2 * (genus k F : ℤ) ≤ Divisor.degree G ∧
      Divisor.degree G = (k_c : ℤ) + (genus k F : ℤ) - 1 ∧
      Divisor.degree G < (n : ℤ) ∧
      G.dim = k_c := by
  have hkn : k_c + genus k F + 1 ≤ n := by omega
  have hdeg_lt : Divisor.degree G < (n : ℤ) := by
    by_contra hnot
    have hdeg_ge : (n : ℤ) ≤ Divisor.degree G := by omega
    have hdiff_deg : -1 ≤ Divisor.degree (G - goppaEvalDivisor P) := by
      rw [Divisor.degree_sub, Divisor.degree_goppaEvalDivisor hPdeg, Fintype.card_fin]
      omega
    have hspec_le : (G - goppaEvalDivisor P).indexOfSpecialty ≤ genus k F :=
      indexOfSpecialty_le_genus_of_neg_one_le hF hex hdiff_deg
    have hdiff_dim : Module.finrank k (goppaDiffCode P G) ≤ genus k F := by
      have h1 := Divisor.finrank_goppaDiffCode hF hex hPinj hPdeg hGdisj
      have h2 := Divisor.indexOfSpecialty_nonneg hF G
      have h3 := Divisor.indexOfSpecialty_nonneg hF (G - goppaEvalDivisor P)
      omega
    have hsum := Divisor.finrank_goppaEvalCode_add_finrank_goppaDiffCode hF hex hPinj hPdeg hGdisj
    rw [hkdim, Fintype.card_fin] at hsum
    omega
  have hGdim : G.dim = k_c := by
    have hfin := Divisor.finrank_goppaEvalCode_of_degree_lt hF hPinj hPdeg hGdisj
      (by simpa [Fintype.card_fin] using hdeg_lt)
    omega
  have hdeg_ge : 2 * (genus k F : ℤ) ≤ Divisor.degree G := by
    by_contra hnot
    have hsmall := dim_le_genus_of_degree_le hF hex (A := G) (by omega)
    omega
  have hRR := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := G) (by omega)
  have hdeg_eq : Divisor.degree G = (k_c : ℤ) + (genus k F : ℤ) - 1 := by omega
  exact ⟨hdeg_ge, hdeg_eq, hdeg_lt, hGdim⟩

/-- Finset-indexed vanishing characterization of the MDS condition: when `g ≥ 1` and
`k_c, n - k_c ≥ g + 1`, `C_L(D, G)` is MDS if and only if `ℓ(G - ∑_{i ∈ T} P_i) = 0` for every
`k_c`-element subset `T ⊆ Fin n`. -/
theorem isMDS_goppaEvalCode_iff_forall_finset [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hk_ge : genus k F + 1 ≤ k_c) (hnk_ge : genus k F + 1 ≤ n - k_c) :
    TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj) ↔
      ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k_c,
        (G - ∑ i ∈ T, WeilDivisor.ofPoint (P i)).dim = 0 := by
  classical
  have ⟨_, _, hdeg_lt, _⟩ := degree_and_dim_of_code_cutoffs hF hex hg hPinj hPdeg hGdisj
    hkdim hk_ge hnk_ge
  have hk_pos : 0 < k_c := by omega
  have hCne : goppaEvalCode hPdeg hGdisj ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hkdim
    omega
  have hev_inj : Function.Injective (goppaEvalLinearMap hPdeg hGdisj) :=
    Divisor.goppaEvalLinearMap_injective_of_degree_lt hF hPinj hPdeg hGdisj
      (by simpa [Fintype.card_fin] using hdeg_lt)
  rw [TauCeti.isMDS_iff_forall_ncard_support_gt hCne]
  constructor
  · intro hmds T hT
    rw [Finset.mem_powersetCard] at hT
    have hTcard : T.card = k_c := hT.2
    by_contra hne0
    have hdim_pos : 1 ≤ (G - ∑ i ∈ T, WeilDivisor.ofPoint (P i)).dim := Nat.pos_of_ne_zero hne0
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp hdim_pos)
    have hTnonneg : (0 : Divisor k F) ≤ ∑ i ∈ T, WeilDivisor.ofPoint (P i) :=
      Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (P i)
    have hfG : f ∈ riemannRochSpace G :=
      riemannRochSpace_mono (sub_le_self G hTnonneg) hf
    set fG : riemannRochSpace G := ⟨f, hfG⟩
    set c : Fin n → k := goppaEvalLinearMap hPdeg hGdisj fG
    have hc_mem : c ∈ goppaEvalCode hPdeg hGdisj := Divisor.mem_goppaEvalCode_iff.mpr ⟨fG, rfl⟩
    have hc0 : c ≠ 0 := by
      intro hczero
      have hfG0 : fG = 0 := hev_inj (hczero.trans (map_zero _).symm)
      exact hf0 (congrArg Subtype.val hfG0)
    have hsupp_gt := hmds c hc_mem hc0
    rw [hkdim, Fintype.card_fin] at hsupp_gt
    have hTdisj : Disjoint T (Function.support c).toFinset := by
      rw [Finset.disjoint_left]
      intro i hi hsupp
      rw [Set.mem_toFinset, Function.mem_support] at hsupp
      apply hsupp
      change goppaEvalLinearMap hPdeg hGdisj fG i = 0
      rw [Divisor.goppaEvalLinearMap_apply,
        (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hPdeg i)]
      have hval := (mem_riemannRochSpace_iff.mp hf) (P i)
      rw [coeff_sub_finset_sum_of_mem hPinj hGdisj hi] at hval
      exact hval.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
    have hcard_union :
        (T ∪ (Function.support c).toFinset).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hTdisj, hTcard, Finset.card_fin,
      ← Set.ncard_coe_finset (Function.support c).toFinset, Set.coe_toFinset] at hcard_union
    omega
  · intro hall c hc hc0
    obtain ⟨fG, rfl⟩ := (Divisor.mem_goppaEvalCode_iff).mp hc
    have hf0 : fG.1 ≠ 0 := fun h ↦ hc0 (by rw [show fG = 0 from Subtype.ext h, map_zero])
    let Z : Finset (Fin n) := Finset.univ.filter fun i ↦ goppaEvalLinearMap hPdeg hGdisj fG i = 0
    have hZ_lt : Z.card < k_c := by
      by_contra hge
      have hle : k_c ≤ Z.card := by omega
      obtain ⟨T, hTZ, hTcard⟩ := Finset.exists_subset_card_eq hle
      have hzero_dim := hall T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩)
      have hf_mem : fG.1 ∈ riemannRochSpace (G - ∑ i ∈ T, WeilDivisor.ofPoint (P i)) := by
        rw [mem_riemannRochSpace_iff]
        intro Q
        by_cases hQ : ∃ i ∈ T, P i = Q
        · obtain ⟨i, hiT, rfl⟩ := hQ
          rw [coeff_sub_finset_sum_of_mem hPinj hGdisj hiT]
          have hiZ : goppaEvalLinearMap hPdeg hGdisj fG i = 0 := (Finset.mem_filter.mp (hTZ hiT)).2
          rw [Divisor.goppaEvalLinearMap_apply,
            (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hPdeg i)] at hiZ
          have hord := ((P i).valuation_lt_one_iff_ord_pos hf0).mp hiZ
          rw [(P i).valuation_eq_exp_neg_ord hf0, WithZero.exp_le_exp]
          omega
        · push Not at hQ
          rw [coeff_sub_finset_sum_of_forall_ne fun i hiT ↦ (hQ i hiT).symm]
          exact mem_riemannRochSpace_iff.mp fG.2 Q
      have hne_bot : riemannRochSpace (G - ∑ i ∈ T, WeilDivisor.ofPoint (P i)) ≠ ⊥ :=
        fun hbot ↦ hf0 (by simpa [hbot] using hf_mem)
      have hdim_pos : 1 ≤ (G - ∑ i ∈ T, WeilDivisor.ofPoint (P i)).dim :=
        (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mpr hne_bot
      omega
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i ↦ goppaEvalLinearMap hPdeg hGdisj fG i = 0)
    have hsupp_set : Function.support (goppaEvalLinearMap hPdeg hGdisj fG) =
        ((Finset.univ.filter fun i ↦ ¬ goppaEvalLinearMap hPdeg hGdisj fG i = 0) :
          Set (Fin n)) := by
      ext i
      simp
    have hsupp_card : (Function.support (goppaEvalLinearMap hPdeg hGdisj fG)).ncard =
        (Finset.univ.filter fun i ↦ ¬ goppaEvalLinearMap hPdeg hGdisj fG i = 0).card := by
      rw [hsupp_set, Set.ncard_coe_finset]
    simp only [Finset.card_univ, Fintype.card_fin] at hpart
    change Z.card +
        (Finset.univ.filter fun i ↦ ¬ goppaEvalLinearMap hPdeg hGdisj fG i = 0).card = n
      at hpart
    rw [hkdim, Fintype.card_fin, hsupp_card]
    omega

/-- Divisor-indexed vanishing characterization of the MDS condition: when `g ≥ 1` and
`k_c, n - k_c ≥ g + 1`, `C_L(D, G)` is MDS if and only if `ℓ(G - B) = 0` for every effective
divisor `0 ≤ B ≤ D` with `deg B = k_c`. -/
theorem isMDS_goppaEvalCode_iff_forall_divisor [DecidableEq k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 1 ≤ genus k F)
    {n k_c : ℕ} {P : Fin n → Place k F} (hPinj : Function.Injective P)
    (hPdeg : ∀ i, (P i).degree = 1) {G : Divisor k F} (hGdisj : ∀ i, G.coeff (P i) = 0)
    (hkdim : Module.finrank k (goppaEvalCode hPdeg hGdisj) = k_c)
    (hk_ge : genus k F + 1 ≤ k_c) (hnk_ge : genus k F + 1 ≤ n - k_c) :
    TauCeti.IsMDS (goppaEvalCode hPdeg hGdisj) ↔
      ∀ B : Divisor k F, 0 ≤ B → B ≤ goppaEvalDivisor P →
        Divisor.degree B = (k_c : ℤ) → (G - B).dim = 0 := by
  classical
  rw [isMDS_goppaEvalCode_iff_forall_finset hF hex hg hPinj hPdeg hGdisj hkdim hk_ge hnk_ge]
  constructor
  · intro hall B hB0 hBD hBdeg
    let T : Finset (Fin n) := Finset.univ.filter fun i ↦ B.coeff (P i) = 1
    have hBeq : B = ∑ i ∈ T, WeilDivisor.ofPoint (P i) := by
      apply WeilDivisor.ext
      intro Q
      simp_rw [WeilDivisor.coeff]
      rw [Finsupp.finsetSum_apply]
      have hQ0 : 0 ≤ B.coeff Q := WeilDivisor.coeff_nonneg hB0 Q
      have hQD : B.coeff Q ≤ (goppaEvalDivisor P).coeff Q := WeilDivisor.coeff_le_coeff hBD Q
      by_cases hQ : ∃ i : Fin n, P i = Q
      · obtain ⟨i, rfl⟩ := hQ
        rw [Divisor.coeff_goppaEvalDivisor_apply hPinj i] at hQD
        by_cases hi1 : B.coeff (P i) = 1
        · have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩
          rw [show B (P i) = B.coeff (P i) from rfl, hi1, Finset.sum_eq_single i]
          · exact (WeilDivisor.coeff_ofPoint_self (P i)).symm
          · intro j _ hji
            exact WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm)
          · intro hmem
            exact absurd hiT hmem
        · have hi0 : B.coeff (P i) = 0 := by omega
          rw [show B (P i) = B.coeff (P i) from rfl, hi0]
          symm
          refine Finset.sum_eq_zero fun j hjT ↦ ?_
          have hji : P j ≠ P i := by
            intro heq
            have hjeq := hPinj heq
            have hj1 : B.coeff (P j) = 1 := (Finset.mem_filter.mp hjT).2
            rw [hjeq] at hj1
            exact hi1 hj1
          exact WeilDivisor.coeff_ofPoint_of_ne hji.symm
      · push Not at hQ
        rw [Divisor.coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm] at hQD
        have hQB : B.coeff Q = 0 := by omega
        rw [show B Q = B.coeff Q from rfl, hQB]
        symm
        exact Finset.sum_eq_zero fun j _ ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ j).symm
    have hTcard : T.card = k_c := by
      have hdegT : Divisor.degree (∑ i ∈ T, WeilDivisor.ofPoint (P i)) = T.card := by
        rw [map_sum]
        simp [hPdeg]
      rw [hBeq, hdegT] at hBdeg
      exact_mod_cast hBdeg
    rw [hBeq]
    exact hall T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩)
  · intro hall T hT
    rw [Finset.mem_powersetCard] at hT
    let B : Divisor k F := ∑ i ∈ T, WeilDivisor.ofPoint (P i)
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ WeilDivisor.ofPoint_nonneg (P i)
    have hBD : B ≤ goppaEvalDivisor P := by
      intro Q
      change B.coeff Q ≤ (goppaEvalDivisor P).coeff Q
      dsimp only [B]
      rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
      by_cases hQ : ∃ i : Fin n, P i = Q
      · obtain ⟨i, rfl⟩ := hQ
        rw [Divisor.coeff_goppaEvalDivisor_apply hPinj i]
        by_cases hiT : i ∈ T
        · rw [Finset.sum_eq_single i]
          · exact le_of_eq (WeilDivisor.coeff_ofPoint_self (P i))
          · intro j _ hji
            exact WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne hji.symm)
          · intro hmem
            exact absurd hiT hmem
        · have hz : ∑ j ∈ T, (WeilDivisor.ofPoint (P j)) (P i) = 0 :=
            Finset.sum_eq_zero fun j hjT ↦
              WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne fun (hij : i = j) ↦ hiT (hij ▸ hjT))
          rw [hz]
          norm_num
      · push Not at hQ
        rw [Divisor.coeff_goppaEvalDivisor_of_forall_ne fun i ↦ (hQ i).symm]
        exact (Finset.sum_eq_zero fun j _ ↦ WeilDivisor.coeff_ofPoint_of_ne (hQ j).symm).le
    have hBdeg : Divisor.degree B = (k_c : ℤ) := by
      have hdegT : Divisor.degree B = T.card := by
        rw [map_sum]
        simp [hPdeg]
      rw [hdegT, hT.2]
    exact hall B hB0 hBD hBdeg

end GoppaCodeDivisors

end Papers.arxiv_2610_39434
