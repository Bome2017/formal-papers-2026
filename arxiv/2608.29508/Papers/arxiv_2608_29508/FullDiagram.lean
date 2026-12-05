module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eliseo Sarmiento-Rosales, José Alberto
   Guzmán-Vega, Juan Carlos Jiménez-Cervantes, "Generalized Hamming Weights of AJ-Gorenstein
   One-Point Codes", arXiv:2608.29508 (v1), https://arxiv.org/abs/2608.29508v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29508.TwistedDuality

import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
import TauCeti.FieldTheory.FunctionField.Divisor.DisjointSupport

/-!
# Zero-Row Reciprocity, Prefix Reflection, and Degree-Forced Upper Tails

This module formalizes Section 5.3 of `arXiv:2608.29508v1`: divisor zero profiles
`m_G(e) = max_{|U| = e} ℓ(G - D_U)`, Riemann–Roch reciprocity, the coweight-threshold bridge on
the injective range, prefix reflection of the coweight profile and ordered terminal tail of
upper-block codes, the degree bound `M_{j, 1} ≤ λ_j`, and the degree-forced terminal segment
`[0, n - λ_j - 2]` of upper-block codes.

## Main declarations

* `Papers.arxiv_2608_29508.divisorZeroProfile`,
  `Papers.arxiv_2608_29508.divisorZeroProfile_sub_canonical`,
  `Papers.arxiv_2608_29508.divisorZeroProfile_onePointDivisor_sub_compl`,
  `Papers.arxiv_2608_29508.divisorZeroProfile_onePointDivisor_eq_coweightThreshold`,
  `Papers.arxiv_2608_29508.divisorZeroProfile_nongap_eq_card_filter`: divisor zero profiles,
  reciprocity, and the coweight-threshold bridge.
* `Papers.arxiv_2608_29508.upper_block_coweightFinset`,
  `Papers.arxiv_2608_29508.upper_prefix_coweightFinset_inter`,
  `Papers.arxiv_2608_29508.upper_prefix_next_notMem_coweightFinset`,
  `Papers.arxiv_2608_29508.card_upper_prefix_sdiff`,
  `Papers.arxiv_2608_29508.upper_prefix_ordered_tail`: prefix reflection and ordered terminal
  coweight/weight tail of upper-block codes.
* `Papers.arxiv_2608_29508.zeroRowEntry_one_le_weierstrassNongap`,
  `Papers.arxiv_2608_29508.degree_forced_upper_tail`: the degree bound `M_{j, 1} ≤ λ_j` and the
  degree-forced terminal segment of upper-block codes.

## Source correspondence

* `gHwAJG1pc.tex` (`arXiv:2608.29508v1`, Section 5.3):
  `\label{lem:divisor-zero-reciprocity}`,
  `\eqref{eq:upper-prefix-reflection}`, `\eqref{eq:upper-prefix-next-missing}`,
  `\eqref{eq:upper-prefix-ordered-tail}`, `\label{cor:degree-forced-upper-tail}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29508

open TauCeti TauCeti.AlgebraicGeometry InformationTheory

/-! ### Divisor zero profiles and reciprocity -/

section DivisorZeroReciprocity

private theorem valuation_le_exp_neg_one_of_lt_one' {k F : Type*} [Field k] [Field F] [Algebra k F]
    {Q : Place k F} {x : F} (hlt : Q.valuation x < 1) : Q.valuation x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos := (Q.valuation_lt_one_iff_ord_pos hx).mp hlt
    rw [Q.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp]; omega

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- The divisor zero profile `m_G(e) = max_{|U| = e} ℓ(G - D_U)` attached to a divisor `G`,
an evaluation place family `P : ι → Place k F`, and an integer `e : ℕ`. -/
noncomputable def divisorZeroProfile [Fintype ι] (P : ι → Place k F)
    (G : Divisor k F) (e : ℕ) : ℕ :=
  ((Finset.univ : Finset ι).powersetCard e).sup fun U ↦ (G - evalSubdivisor P U).dim

/-- Definitional formula for `divisorZeroProfile`. -/
theorem divisorZeroProfile_def [Fintype ι] (P : ι → Place k F)
    (G : Divisor k F) (e : ℕ) :
    divisorZeroProfile P G e =
      ((Finset.univ : Finset ι).powersetCard e).sup fun U ↦ (G - evalSubdivisor P U).dim :=
  rfl

/-- Lower-bound characterization `r ≤ divisorZeroProfile P G e` for `e ≤ |ι|`. -/
theorem le_divisorZeroProfile_iff [Fintype ι] (P : ι → Place k F)
    (G : Divisor k F) {r e : ℕ} (he : e ≤ Fintype.card ι) :
    r ≤ divisorZeroProfile P G e ↔
      ∃ U : Finset ι, U.card = e ∧ r ≤ (G - evalSubdivisor P U).dim := by
  have hne : ((Finset.univ : Finset ι).powersetCard e).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using he)
  obtain ⟨U₀, hU₀, hsup⟩ :=
    Finset.exists_mem_eq_sup ((Finset.univ : Finset ι).powersetCard e) hne
      (fun U : Finset ι ↦ (G - evalSubdivisor P U).dim)
  constructor
  · intro hr
    rw [divisorZeroProfile_def, hsup] at hr
    exact ⟨U₀, (Finset.mem_powersetCard.mp hU₀).2, hr⟩
  · rintro ⟨U, hUcard, hrU⟩
    rw [divisorZeroProfile_def]
    exact hrU.trans (Finset.le_sup (f := fun V : Finset ι ↦ (G - evalSubdivisor P V).dim)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hUcard⟩))

/-- Existence of an `e`-element subset `U : Finset ι` attaining `divisorZeroProfile P G e`
whenever `e ≤ |ι|`. -/
theorem exists_card_eq_dim_eq_divisorZeroProfile [Fintype ι]
    (P : ι → Place k F) (G : Divisor k F) {e : ℕ} (he : e ≤ Fintype.card ι) :
    ∃ U : Finset ι, U.card = e ∧ (G - evalSubdivisor P U).dim = divisorZeroProfile P G e := by
  obtain ⟨U, hUcard, hle⟩ := (le_divisorZeroProfile_iff P G he).mp le_rfl
  refine ⟨U, hUcard, le_antisymm ?_ hle⟩
  rw [divisorZeroProfile_def]
  exact Finset.le_sup (f := fun V : Finset ι ↦ (G - evalSubdivisor P V).dim)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hUcard⟩)

/-- **Divisor zero-profile reciprocity** (general canonical divisor form): for any Riemann–Roch
divisor `K` of `F / k`, rational evaluation places `P : ι → Place k F`, divisor `G`, and
`0 ≤ e ≤ |ι|`,
`m_G(e) - m_{K + D_P - G}(|ι| - e) = deg G + 1 - g - e`. -/
theorem divisorZeroProfile_sub_canonical [Fintype ι]
    {K : Divisor k F} (hK : K.IsRiemannRochDivisor (genus k F))
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) (G : Divisor k F) {e : ℕ}
    (he : e ≤ Fintype.card ι) :
    (divisorZeroProfile P G e : ℤ) -
        (divisorZeroProfile P (K + Divisor.goppaEvalDivisor P - G) (Fintype.card ι - e) : ℤ) =
      Divisor.degree G + 1 - (genus k F : ℤ) - (e : ℤ) := by
  classical
  have he' : Fintype.card ι - e ≤ Fintype.card ι := Nat.sub_le _ _
  have hpoint (U : Finset ι) (hUcard : U.card = e) :
      ((G - evalSubdivisor P U).dim : ℤ) -
          ((K + Divisor.goppaEvalDivisor P - G - evalSubdivisor P (Finset.univ \ U)).dim : ℤ) =
        Divisor.degree G + 1 - (genus k F : ℤ) - (e : ℤ) := by
    have hrr := Divisor.isRiemannRochDivisor_iff.mp hK (G - evalSubdivisor P U)
    have hdiv : K - (G - evalSubdivisor P U) =
        K + Divisor.goppaEvalDivisor P - G - evalSubdivisor P (Finset.univ \ U) := by
      rw [← evalSubdivisor_add_compl P U]
      abel
    have hdeg : Divisor.degree (G - evalSubdivisor P U) = Divisor.degree G - (e : ℤ) := by
      rw [Divisor.degree_sub, degree_evalSubdivisor hP U, hUcard]
    rw [hdiv, hdeg] at hrr
    omega
  have hle1 : (divisorZeroProfile P G e : ℤ) -
      (divisorZeroProfile P (K + Divisor.goppaEvalDivisor P - G) (Fintype.card ι - e) : ℤ) ≤
        Divisor.degree G + 1 - (genus k F : ℤ) - (e : ℤ) := by
    obtain ⟨U₁, hU₁card, hU₁dim⟩ := exists_card_eq_dim_eq_divisorZeroProfile P G he
    have hcompl_card : (Finset.univ \ U₁).card = Fintype.card ι - e := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U₁), Finset.card_univ, hU₁card]
    have hle_compl :
        (K + Divisor.goppaEvalDivisor P - G - evalSubdivisor P (Finset.univ \ U₁)).dim ≤
          divisorZeroProfile P (K + Divisor.goppaEvalDivisor P - G) (Fintype.card ι - e) :=
      (le_divisorZeroProfile_iff P (K + Divisor.goppaEvalDivisor P - G) he').mpr
        ⟨Finset.univ \ U₁, hcompl_card, le_rfl⟩
    have hp := hpoint U₁ hU₁card
    rw [hU₁dim] at hp
    omega
  have hle2 : Divisor.degree G + 1 - (genus k F : ℤ) - (e : ℤ) ≤
      (divisorZeroProfile P G e : ℤ) -
        (divisorZeroProfile P (K + Divisor.goppaEvalDivisor P - G) (Fintype.card ι - e) : ℤ) := by
    obtain ⟨U₂, hU₂card, hU₂dim⟩ :=
      exists_card_eq_dim_eq_divisorZeroProfile P (K + Divisor.goppaEvalDivisor P - G) he'
    let U₁ : Finset ι := Finset.univ \ U₂
    have hU₁card : U₁.card = e := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U₂), Finset.card_univ, hU₂card]
      omega
    have hcompl_eq : Finset.univ \ U₁ = U₂ :=
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ U₂)
    have hle_prim : (G - evalSubdivisor P U₁).dim ≤ divisorZeroProfile P G e :=
      (le_divisorZeroProfile_iff P G he).mpr ⟨U₁, hU₁card, le_rfl⟩
    have hp := hpoint U₁ hU₁card
    rw [hcompl_eq, hU₂dim] at hp
    omega
  exact le_antisymm hle1 hle2

/-- **One-point divisor zero-profile reciprocity**: in an AJ-Gorenstein triple `(F / k, Q, P)`,
for every `h : ℤ` and `0 ≤ e ≤ |ι|`,
`m_{h Q}(e) - m_{(N - h) Q}(|ι| - e) = h + 1 - g - e`. -/
theorem divisorZeroProfile_onePointDivisor_sub_compl [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) (h : ℤ) {e : ℕ}
    (he : e ≤ Fintype.card ι) :
    (divisorZeroProfile P (onePointDivisor Q h) e : ℤ) -
        (divisorZeroProfile P
          (onePointDivisor Q ((ajThreshold k F (Fintype.card ι) : ℤ) - h))
          (Fintype.card ι - e) : ℤ) =
      h + 1 - (genus k F : ℤ) - (e : ℤ) := by
  have hF := hAJ.isFunctionField
  have hex := hAJ.isIntegrallyClosedIn
  obtain ⟨_, _, _, hW⟩ := hAJ.exists_weilDifferential_isGreatest
  set W : Divisor k F :=
    (ajThreshold k F (Fintype.card ι) : ℤ) • WeilDivisor.ofPoint Q - Divisor.goppaEvalDivisor P
  have hWRR : W.IsRiemannRochDivisor (genus k F) :=
    isRiemannRochDivisor_of_isGreatest_mem_weilDifferentialFiltration hF hex hW
  have hcan := divisorZeroProfile_sub_canonical hWRR hAJ.degree_eval (onePointDivisor Q h) he
  have hdiv : W + Divisor.goppaEvalDivisor P - onePointDivisor Q h =
      onePointDivisor Q ((ajThreshold k F (Fintype.card ι) : ℤ) - h) := by
    simp only [W, onePointDivisor_def, sub_smul]
    abel
  rwa [hdiv, degree_onePointDivisor hAJ.degree_point h] at hcan

private theorem dim_onePointDivisor_sub_evalSubdivisor_eq_finrank_shorten [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {h : ℤ}
    (hh : h < Fintype.card ι) (U : Finset ι) :
    (onePointDivisor Q h - evalSubdivisor P U).dim =
      Module.finrank k
        (TauCeti.shorten (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) (U : Set ι)ᶜ) := by
  have hev_inj := onePointEvalLinearMap_injective_of_lt_card hAJ hh
  let ev := onePointEvalLinearMap Q P hAJ.degree_eval hAJ.ne_point h
  let C := onePointCode Q P hAJ.degree_eval hAJ.ne_point h
  let S_RR : Submodule k ↥(riemannRochSpace (onePointDivisor Q h)) :=
    (riemannRochSpace (onePointDivisor Q h - evalSubdivisor P U)).submoduleOf
      (riemannRochSpace (onePointDivisor Q h))
  have hS_dim : Module.finrank k S_RR = (onePointDivisor Q h - evalSubdivisor P U).dim := by
    rw [Divisor.dim_def]
    exact (Submodule.submoduleOfEquivOfLe
      (riemannRochSpace_mono (sub_le_self _ (evalSubdivisor_nonneg P U)))).finrank_eq
  have hcoeff_eval_in {i : ι} (hi : i ∈ U) : (evalSubdivisor P U).coeff (P i) = 1 := by
    rw [evalSubdivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · exact WeilDivisor.coeff_ofPoint_self (P i)
    · exact fun j _ hji ↦ WeilDivisor.coeff_ofPoint_of_ne (hAJ.injective_eval.ne hji.symm)
    · exact fun hni ↦ absurd hi hni
  have hcoeff_eval_out {R : Place k F} (hR : ∀ i ∈ U, P i ≠ R) :
      (evalSubdivisor P U).coeff R = 0 := by
    rw [evalSubdivisor_def, WeilDivisor.coeff, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ WeilDivisor.coeff_ofPoint_of_ne (Ne.symm (hR i hi))
  have hcoeff_in {i : ι} (hi : i ∈ U) :
      (onePointDivisor Q h - evalSubdivisor P U).coeff (P i) = -1 := by
    rw [WeilDivisor.coeff_sub, coeff_onePointDivisor_of_ne (hAJ.ne_point i) h,
      hcoeff_eval_in hi, zero_sub]
  have hcoeff_out {R : Place k F} (hR : ∀ i ∈ U, P i ≠ R) :
      (onePointDivisor Q h - evalSubdivisor P U).coeff R = (onePointDivisor Q h).coeff R := by
    rw [WeilDivisor.coeff_sub, hcoeff_eval_out hR, sub_zero]
  have hmap : S_RR.map ev = C ⊓ Submodule.pi (U : Set ι) fun _ ↦ (⊥ : Submodule k k) := by
    ext c
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Submodule.mem_bot,
      Finset.mem_coe]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hf' : f.1 ∈ riemannRochSpace (onePointDivisor Q h - evalSubdivisor P U) := hf
      refine ⟨mem_onePointCode_iff.mpr ⟨f, rfl⟩, fun i hi ↦ ?_⟩
      rw [onePointEvalLinearMap_apply,
        (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hAJ.degree_eval i)]
      have hval := mem_riemannRochSpace_iff.mp hf' (P i)
      rw [hcoeff_in hi] at hval
      exact hval.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
    · rintro ⟨hcC, hcU⟩
      obtain ⟨f, rfl⟩ := mem_onePointCode_iff.mp hcC
      refine ⟨f, ?_, rfl⟩
      change f.1 ∈ riemannRochSpace (onePointDivisor Q h - evalSubdivisor P U)
      rw [mem_riemannRochSpace_iff]
      intro R
      by_cases hR : ∃ i ∈ U, P i = R
      · obtain ⟨i, hi, rfl⟩ := hR
        rw [hcoeff_in hi]
        have h0 : ev f i = 0 := hcU i hi
        rw [onePointEvalLinearMap_apply,
          (P i).evalAtRational_eq_zero_iff_valuation_lt_one (hAJ.degree_eval i)] at h0
        exact valuation_le_exp_neg_one_of_lt_one' h0
      · push Not at hR
        rw [hcoeff_out hR]
        exact mem_riemannRochSpace_iff.mp f.2 R
  rw [TauCeti.finrank_shorten_eq, compl_compl, ← hmap,
    (Submodule.equivMapOfInjective ev hev_inj S_RR).symm.finrank_eq, hS_dim]

/-- On the injective range `h < |ι|`, the divisor zero profile `m_{h Q}(e)` equals the coweight
threshold `E_{C_X(h Q)}(e)`. -/
theorem divisorZeroProfile_onePointDivisor_eq_coweightThreshold [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {h : ℤ}
    (hh : h < Fintype.card ι) (e : ℕ) :
    divisorZeroProfile P (onePointDivisor Q h) e =
      coweightThreshold (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) e := by
  rw [divisorZeroProfile_def, coweightThreshold_def]
  refine Finset.sup_congr rfl fun U _ ↦ ?_
  exact dim_onePointDivisor_sub_evalSubdivisor_eq_finrank_shorten hAJ hh U

/-- For a nongap `λ_j < |ι|` and `e ≤ |ι|`, `m_{λ_j Q}(e)` counts the zero-row entries
`M_{j, s} ≥ e` for `1 ≤ s ≤ j + 1`. -/
theorem divisorZeroProfile_nongap_eq_card_filter [Fintype ι]
    {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap j < Fintype.card ι) {e : ℕ} (he : e ≤ Fintype.card ι) :
    divisorZeroProfile P (onePointDivisor Q (Q.weierstrassNongap j)) e =
      ((Finset.Icc 1 (j + 1)).filter
        (fun s ↦ e ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s)).card := by
  rw [divisorZeroProfile_onePointDivisor_eq_coweightThreshold hAJ (by exact_mod_cast hj) e,
    ← nongapCode_def,
    coweightThreshold_eq_card_filter (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) he,
    coweightFinset_def, finrank_nongapCode_of_lt_card hAJ hj, Finset.filter_image]
  rw [Finset.card_image_of_injOn]
  · rfl
  · intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs ht
    have hfin : Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) = j + 1 :=
      finrank_nongapCode_of_lt_card hAJ hj
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact absurd hst
        (generalizedCoweight_strictAntiOn _ hs.1.1 hlt (hfin ▸ ht.1.2)).ne'
    · rfl
    · exact absurd hst
        (generalizedCoweight_strictAntiOn _ ht.1.1 hgt (hfin ▸ hs.1.2)).ne

end DivisorZeroReciprocity

/-! ### Prefix reflection and degree-forced upper tails -/

section UpperPrefixReflection

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {Q : Place k F} {P : ι → Place k F}

private lemma le_weierstrassNongap_self (hF : IsFunctionField k F) (Q : Place k F) (m : ℕ) :
    m ≤ Q.weierstrassNongap m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt := Q.weierstrassNongap_strictMono hF (Nat.lt_add_one m)
    omega

private lemma zeroRowEntry_eq_generalizedHammingWeight (hAJ : IsAJGorenstein k F Q P) {j ν : ℕ}
    (hj : Q.weierstrassNongap (j + 1) ≤ Fintype.card ι) (hν : ν ≤ j + 1) :
    Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j ν =
      generalizedHammingWeight (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) ν := by
  have hj_lt : Q.weierstrassNongap j < Fintype.card ι :=
    (Q.weierstrassNongap_strictMono hAJ.isFunctionField (Nat.lt_succ_self j)).trans_le hj
  have hfin : Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) = j + 1 :=
    finrank_nongapCode_of_lt_card hAJ hj_lt
  have hsum := generalizedHammingWeight_add_generalizedCoweight
    (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) (s := ν) (by rw [hfin]; exact hν)
  rw [zeroRowEntry_def]
  omega

/-- Complete coweight profile of an upper-block code `C^+ = C_X(h Q)`:
`M(C^+) = {0, ..., |ι| - 1} \ {d_s - 1 | 1 ≤ s ≤ j + 1}` where `d_s = |ι| - M_{j, s}`. -/
theorem upper_block_coweightFinset (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap (j + 1) ≤ Fintype.card ι) {h : ℤ}
    (hh : h ∈ upperBlockSet k F Q (Fintype.card ι) j) :
    coweightFinset (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) =
      Finset.range (Fintype.card ι) \
        (Finset.Icc 1 (j + 1)).image
          (fun s ↦ Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s - 1) := by
  have hh' := sub_mem_lowerBlockSet_of_mem_upperBlockSet hh
  have hj_lt : Q.weierstrassNongap j < Fintype.card ι :=
    (Q.weierstrassNongap_strictMono hAJ.isFunctionField (Nat.lt_succ_self j)).trans_le hj
  have hfin : Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) = j + 1 :=
    finrank_nongapCode_of_lt_card hAJ hj_lt
  have hlow := onePointCode_eq_nongapCode Q P hAJ.degree_eval hAJ.ne_point hh'.1 hh'.2
  rw [coweightFinset_onePointCode_compl hAJ h, hlow, coweightFinset_def, hfin,
    Finset.image_image]
  congr 1
  refine Finset.image_congr fun s hs ↦ ?_
  rw [Finset.mem_coe, Finset.mem_Icc] at hs
  dsimp only [Function.comp_apply]
  rw [← zeroRowEntry_def]
  have hd_eq := zeroRowEntry_eq_generalizedHammingWeight hAJ hj (ν := s) hs.2
  have hd1 := TauCeti.one_le_generalizedHammingWeight
    (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) hs.1 (by rw [hfin]; exact hs.2)
  have hdn := TauCeti.generalizedHammingWeight_le_card
    (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) (r := s) (by rw [hfin]; exact hs.2)
  omega

/-- **Upper-block prefix reflection, part (i)**: for `1 ≤ r ≤ j + 1` and `d_ν = |ι| - M_{j, ν}`,
`M(C^+) ∩ {0, ..., d_r - 2} = {0, ..., d_r - 2} \ {d_1 - 1, ..., d_{r - 1} - 1}`. -/
theorem upper_prefix_coweightFinset_inter (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap (j + 1) ≤ Fintype.card ι) {h : ℤ}
    (hh : h ∈ upperBlockSet k F Q (Fintype.card ι) j) {r : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j + 1) :
    coweightFinset (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) ∩
        Finset.range
          (Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r - 1) =
      Finset.range (Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r - 1) \
        (Finset.Icc 1 (r - 1)).image
          (fun ν ↦ Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j ν - 1) := by
  have hj_lt : Q.weierstrassNongap j < Fintype.card ι :=
    (Q.weierstrassNongap_strictMono hAJ.isFunctionField (Nat.lt_succ_self j)).trans_le hj
  have hfin : Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) = j + 1 :=
    finrank_nongapCode_of_lt_card hAJ hj_lt
  have hdr_eq := zeroRowEntry_eq_generalizedHammingWeight hAJ hj (ν := r) hrj
  have hdr_le : Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r ≤
      Fintype.card ι := by
    rw [hdr_eq]
    exact TauCeti.generalizedHammingWeight_le_card _ (by omega)
  rw [upper_block_coweightFinset hAJ hj hh]
  ext m
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_range, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hnot⟩, hm_lt⟩
    refine ⟨hm_lt, ?_⟩
    rintro ⟨ν, ⟨hν1, hνr⟩, rfl⟩
    exact hnot ⟨ν, ⟨hν1, by omega⟩, rfl⟩
  · rintro ⟨hm_lt, hnot⟩
    refine ⟨⟨by omega, ?_⟩, hm_lt⟩
    rintro ⟨s, ⟨hs1, hsj⟩, rfl⟩
    by_cases hsr : s ≤ r - 1
    · exact hnot ⟨s, ⟨hs1, hsr⟩, rfl⟩
    · have hrs : r ≤ s := by omega
      have hds_eq := zeroRowEntry_eq_generalizedHammingWeight hAJ hj (ν := s) hsj
      have hd_mono :
          Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r ≤
            Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s := by
        rw [hdr_eq, hds_eq]
        rcases eq_or_lt_of_le hrs with rfl | hlt
        · exact le_rfl
        · exact (TauCeti.generalizedHammingWeight_strictMonoOn _ hlt (by omega)).le
      omega

/-- **Upper-block prefix reflection, part (ii)**: the next reflected value `d_r - 1` is absent
from `M(C^+)`. -/
theorem upper_prefix_next_notMem_coweightFinset (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap (j + 1) ≤ Fintype.card ι) {h : ℤ}
    (hh : h ∈ upperBlockSet k F Q (Fintype.card ι) j) {r : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j + 1) :
    Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r - 1 ∉
      coweightFinset (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) := by
  rw [upper_block_coweightFinset hAJ hj hh, Finset.mem_sdiff]
  rintro ⟨_, hnot⟩
  exact hnot (Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrj⟩, rfl⟩)

/-- Cardinality of the reflected prefix set `{0, ..., d_r - 2} \ {d_1 - 1, ..., d_{r - 1} - 1}`
is `d_r - r`. -/
theorem card_upper_prefix_sdiff (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap (j + 1) ≤ Fintype.card ι) {r : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j + 1) :
    (Finset.range (Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r - 1) \
        (Finset.Icc 1 (r - 1)).image
          (fun ν ↦ Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j ν - 1)).card =
      Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r - r := by
  have hj_lt : Q.weierstrassNongap j < Fintype.card ι :=
    (Q.weierstrassNongap_strictMono hAJ.isFunctionField (Nat.lt_succ_self j)).trans_le hj
  have hfin : Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) = j + 1 :=
    finrank_nongapCode_of_lt_card hAJ hj_lt
  have hdr_eq := zeroRowEntry_eq_generalizedHammingWeight hAJ hj (ν := r) hrj
  have hr_le_dr : r ≤ Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r := by
    rw [hdr_eq]
    exact TauCeti.le_generalizedHammingWeight_self _ (by omega)
  have hsub :
      (Finset.Icc 1 (r - 1)).image
          (fun ν ↦ Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j ν - 1) ⊆
        Finset.range (Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r - 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨ν, hν, rfl⟩
    rw [Finset.mem_Icc] at hν
    rw [Finset.mem_range]
    have hdν_eq := zeroRowEntry_eq_generalizedHammingWeight hAJ hj (ν := ν) (by omega)
    have hlt := TauCeti.generalizedHammingWeight_strictMonoOn
      (nongapCode Q P hAJ.degree_eval hAJ.ne_point j)
      (by omega : ν < r) (by omega)
    rw [← hdν_eq, ← hdr_eq] at hlt
    omega
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_image_of_injOn]
  · simp only [Nat.card_Icc]
    omega
  · intro ν₁ hν₁ ν₂ hν₂ hνeq
    dsimp only at hνeq
    rw [Finset.mem_coe, Finset.mem_Icc] at hν₁ hν₂
    have hd₁_eq := zeroRowEntry_eq_generalizedHammingWeight hAJ hj (ν := ν₁) (by omega)
    have hd₂_eq := zeroRowEntry_eq_generalizedHammingWeight hAJ hj (ν := ν₂) (by omega)
    have hd₁_pos := TauCeti.one_le_generalizedHammingWeight
      (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) hν₁.1 (by omega)
    have hd₂_pos := TauCeti.one_le_generalizedHammingWeight
      (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) hν₂.1 (by omega)
    rcases lt_trichotomy ν₁ ν₂ with hlt | rfl | hgt
    · have hlt' := TauCeti.generalizedHammingWeight_strictMonoOn
        (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) hlt (by omega)
      rw [← hd₁_eq, ← hd₂_eq] at hlt'
      omega
    · rfl
    · have hgt' := TauCeti.generalizedHammingWeight_strictMonoOn
        (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) hgt (by omega)
      rw [← hd₁_eq, ← hd₂_eq] at hgt'
      omega

/-- Every finite set `S : Finset ℕ` admits a strictly decreasing enumeration
`B : ℕ → ℕ` on `{1, ..., S.card}`. -/
theorem exists_strictAntiOn_image_eq (S : Finset ℕ) :
    ∃ B : ℕ → ℕ, StrictAntiOn B (Finset.Icc 1 S.card) ∧
      (Finset.Icc 1 S.card).image B = S := by
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let B : ℕ → ℕ := fun μ ↦
    if h : 1 ≤ μ ∧ μ ≤ S.card then e ⟨S.card - μ, by omega⟩ else 0
  have hanti : StrictAntiOn B (Finset.Icc 1 S.card) := by
    intro μ₁ hμ₁ μ₂ hμ₂ hlt
    rw [Finset.mem_coe, Finset.mem_Icc] at hμ₁ hμ₂
    simp only [B, hμ₁.1, hμ₁.2, hμ₂.1, hμ₂.2, and_self, ↓reduceDIte]
    exact e.strictMono (by simp; omega)
  have hsub : (Finset.Icc 1 S.card).image B ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨μ, hμ, rfl⟩
    rw [Finset.mem_Icc] at hμ
    simp only [B, hμ.1, hμ.2, and_self, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem S rfl ⟨S.card - μ, by omega⟩
  have hcard : S.card ≤ ((Finset.Icc 1 S.card).image B).card := by
    rw [Finset.card_image_of_injOn hanti.injOn]
    simp
  exact ⟨B, hanti, Finset.eq_of_subset_of_card_le hsub hcard⟩

/-- **Upper-block prefix reflection, part (iii)**: when `r < d_r`, the `d_r - r` elements of
`{0, ..., d_r - 2} \ {d_1 - 1, ..., d_{r - 1} - 1}`, written in decreasing order
`B_1 > ... > B_{d_r - r}`, form the terminal segment of the coweight profile of `C^+`, and
`d_{k^+ + r - d_r + μ}(C^+) = |ι| - B_μ` for `1 ≤ μ ≤ d_r - r`. -/
theorem upper_prefix_ordered_tail (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap (j + 1) ≤ Fintype.card ι) {h : ℤ}
    (hh : h ∈ upperBlockSet k F Q (Fintype.card ι) j) {r : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j + 1)
    (hrd : r < Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r)
    {B : ℕ → ℕ}
    (hB_anti : StrictAntiOn B
      (Finset.Icc 1 (Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r - r)))
    (hB_img :
      (Finset.Icc 1
          (Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r - r)).image B =
        Finset.range (Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r - 1) \
          (Finset.Icc 1 (r - 1)).image
            (fun ν ↦ Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j ν - 1))
    {μ : ℕ} (hμ1 : 1 ≤ μ)
    (hμ : μ ≤ Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r - r) :
    generalizedCoweight (onePointCode Q P hAJ.degree_eval hAJ.ne_point h)
        (Fintype.card ι - j - 1 + r -
          (Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r) + μ) =
      B μ ∧
      generalizedHammingWeight (onePointCode Q P hAJ.degree_eval hAJ.ne_point h)
        (Fintype.card ι - j - 1 + r -
          (Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r) + μ) =
        Fintype.card ι - B μ := by
  let C_plus := onePointCode Q P hAJ.degree_eval hAJ.ne_point h
  let k_plus := Fintype.card ι - j - 1
  let d_r := Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r
  let T : Finset ℕ :=
    Finset.range (d_r - 1) \
      (Finset.Icc 1 (r - 1)).image
        (fun ν ↦ Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j ν - 1)
  have hj_lt : Q.weierstrassNongap j < Fintype.card ι :=
    (Q.weierstrassNongap_strictMono hAJ.isFunctionField (Nat.lt_succ_self j)).trans_le hj
  have hj1_card : j + 1 ≤ Fintype.card ι :=
    (le_weierstrassNongap_self hAJ.isFunctionField Q (j + 1)).trans hj
  have hfin_plus : Module.finrank k C_plus = k_plus :=
    (upper_block_finrank_and_ghwFinset hAJ hj hh).1
  have hdr_le : d_r ≤ k_plus + r := by
    have hdr_eq : d_r =
        generalizedHammingWeight (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) r :=
      zeroRowEntry_eq_generalizedHammingWeight hAJ hj (ν := r) hrj
    have hfin_j : Module.finrank k (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) = j + 1 :=
      finrank_nongapCode_of_lt_card hAJ hj_lt
    have hsing := TauCeti.generalizedHammingWeight_le_card_sub_finrank_add
      (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) (r := r) (by rwa [hfin_j])
    rw [hfin_j, ← hdr_eq] at hsing
    dsimp only [k_plus]
    omega
  have hinter : coweightFinset C_plus ∩ Finset.range (d_r - 1) = T :=
    upper_prefix_coweightFinset_inter hAJ hj hh hr1 hrj
  have hT_card : T.card = d_r - r := card_upper_prefix_sdiff hAJ hj hr1 hrj
  have hT_sub : T ⊆ coweightFinset C_plus := by
    rw [← hinter]
    exact Finset.inter_subset_left
  let U : Finset ℕ := coweightFinset C_plus \ T
  have hU_card : U.card = k_plus + r - d_r := by
    rw [Finset.card_sdiff_of_subset hT_sub, card_coweightFinset, hfin_plus, hT_card]
    omega
  have htail_mem : ∀ s : ℕ, k_plus + r - d_r + 1 ≤ s → s ≤ k_plus →
      generalizedCoweight C_plus s ∈ T := by
    intro s hs_lo hs_hi
    by_contra hnotT
    have hs_mem : generalizedCoweight C_plus s ∈ U :=
      Finset.mem_sdiff.mpr ⟨mem_coweightFinset.mpr
        ⟨s, by omega, by omega, rfl⟩, hnotT⟩
    have hs_ge : d_r - 1 ≤ generalizedCoweight C_plus s := by
      by_contra hlt
      push Not at hlt
      exact hnotT (hinter ▸ Finset.mem_inter.mpr
        ⟨mem_coweightFinset.mpr ⟨s, by omega, by omega, rfl⟩, Finset.mem_range.mpr hlt⟩)
    let S_head : Finset ℕ := Finset.Icc 1 (k_plus + r - d_r)
    have hsubU : (insert s S_head).image (generalizedCoweight C_plus) ⊆ U := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      rcases Finset.mem_insert.mp ht with rfl | ht_head
      · exact hs_mem
      · rw [Finset.mem_Icc] at ht_head
        have hlt_ts : t < s := by omega
        have hgt := generalizedCoweight_strictAntiOn C_plus ht_head.1 hlt_ts
          (by omega)
        refine Finset.mem_sdiff.mpr
          ⟨mem_coweightFinset.mpr ⟨t, ht_head.1, by omega, rfl⟩, fun htT ↦ ?_⟩
        have ht_lt : generalizedCoweight C_plus t < d_r - 1 :=
          Finset.mem_range.mp (Finset.mem_sdiff.mp htT).1
        omega
    have hcard_le := Finset.card_le_card hsubU
    have hs_not_head : s ∉ S_head := by
      simp only [S_head, Finset.mem_Icc]
      omega
    rw [Finset.card_image_of_injOn, Finset.card_insert_of_notMem hs_not_head, hU_card]
      at hcard_le
    · simp only [S_head, Nat.card_Icc] at hcard_le
      omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_Icc] at ha hb
      have ha1 : 1 ≤ a := by rcases ha with rfl | ha <;> omega
      have ha2 : a ≤ Module.finrank k C_plus := by rcases ha with rfl | ha <;> omega
      have hb1 : 1 ≤ b := by rcases hb with rfl | hb <;> omega
      have hb2 : b ≤ Module.finrank k C_plus := by rcases hb with rfl | hb <;> omega
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (generalizedCoweight_strictAntiOn C_plus ha1 hlt hb2).ne'
      · rfl
      · exact absurd hab (generalizedCoweight_strictAntiOn C_plus hb1 hgt ha2).ne
  let m : ℕ := d_r - r
  let g₁ : Fin m → ℕ := fun idx ↦ B (m - idx.val)
  let g₂ : Fin m → ℕ :=
    fun idx ↦ generalizedCoweight C_plus (k_plus + r - d_r + (m - idx.val))
  have hg₁_mono : StrictMono g₁ := fun a b hab ↦
    hB_anti (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) (by omega)
  have hg₂_mono : StrictMono g₂ := fun a b hab ↦
    generalizedCoweight_strictAntiOn C_plus (by omega) (by omega) (by omega)
  have hg₁_mem : ∀ idx : Fin m, g₁ idx ∈ T := fun idx ↦ by
    dsimp only [g₁, T]
    rw [← hB_img]
    exact Finset.mem_image.mpr ⟨m - idx.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hg₂_mem : ∀ idx : Fin m, g₂ idx ∈ T := fun idx ↦
    htail_mem _ (by omega) (by omega)
  have hT_card_m : T.card = m := hT_card
  have heq_emb : g₁ = g₂ :=
    (Finset.orderEmbOfFin_unique hT_card_m hg₁_mem hg₁_mono).trans
      (Finset.orderEmbOfFin_unique hT_card_m hg₂_mem hg₂_mono).symm
  have hfun := congrFun heq_emb ⟨m - μ, by omega⟩
  have hm_sub : m - (m - μ) = μ := by omega
  dsimp only [g₁, g₂] at hfun
  rw [hm_sub] at hfun
  have hcw : generalizedCoweight C_plus (k_plus + r - d_r + μ) = B μ := hfun.symm
  have hsum := generalizedHammingWeight_add_generalizedCoweight C_plus
    (s := k_plus + r - d_r + μ) (by rw [hfin_plus]; omega)
  dsimp only [C_plus, k_plus, d_r] at hcw hsum
  exact ⟨hcw, by omega⟩

/-- **Degree bound on the first zero-row entry**: for `λ_j < |ι|`, every nonzero function in
`L(λ_j Q)` has at most `λ_j` zeros on `X`, so `M_{j, 1} ≤ λ_j`. -/
theorem zeroRowEntry_one_le_weierstrassNongap (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap j < Fintype.card ι) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j 1 ≤ Q.weierstrassNongap j := by
  classical
  by_contra hgt
  push Not at hgt
  let e : ℕ := Q.weierstrassNongap j + 1
  have he : e ≤ Fintype.card ι := by omega
  have hfilter := divisorZeroProfile_nongap_eq_card_filter hAJ hj he
  have h1_mem : 1 ∈ (Finset.Icc 1 (j + 1)).filter
      (fun s ↦ e ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩
  have hpos : 1 ≤ divisorZeroProfile P (onePointDivisor Q (Q.weierstrassNongap j)) e := by
    rw [hfilter]
    exact Finset.card_pos.mpr ⟨1, h1_mem⟩
  obtain ⟨U, hUcard, hUdim⟩ :=
    (le_divisorZeroProfile_iff P (onePointDivisor Q (Q.weierstrassNongap j)) he).mp hpos
  have hneg :
      Divisor.degree (onePointDivisor Q (Q.weierstrassNongap j) - evalSubdivisor P U) < 0 := by
    rw [Divisor.degree_sub, degree_onePointDivisor hAJ.degree_point,
      degree_evalSubdivisor hAJ.degree_eval U, hUcard]
    dsimp only [e]
    omega
  rw [Divisor.dim_eq_zero_of_degree_neg hAJ.isFunctionField hneg] at hUdim
  omega

private theorem generalizedCoweight_ge_finrank_sub {R κ : Type*} [Field R] [Finite κ]
    (C : LinearCode R κ) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ Module.finrank R C) :
    Module.finrank R C - s ≤ generalizedCoweight C s := by
  suffices ∀ t : ℕ, s + t ≤ Module.finrank R C →
      t ≤ generalizedCoweight C s by
    exact this (Module.finrank R C - s) (by omega)
  intro t ht
  induction t generalizing s with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have hstep := generalizedCoweight_succ_add_one_le C (s := s) (by omega)
    have hprev := ih (s := s + 1) (by omega) (by omega)
    omega

private theorem generalizedCoweight_eq_finrank_sub_of_range_subset {R κ : Type*} [Field R]
    [Finite κ] (C : LinearCode R κ) {L s : ℕ}
    (hrange : Finset.range L ⊆ coweightFinset C)
    (hs_lo : Module.finrank R C - L + 1 ≤ s) (hs_hi : s ≤ Module.finrank R C) :
    generalizedCoweight C s = Module.finrank R C - s := by
  let _ := Fintype.ofFinite κ
  have hL_le : L ≤ Module.finrank R C := by
    have hcard := Finset.card_le_card hrange
    rwa [Finset.card_range, card_coweightFinset] at hcard
  have hs1 : 1 ≤ s := by omega
  apply le_antisymm _ (generalizedCoweight_ge_finrank_sub C hs1 hs_hi)
  by_contra hgt
  push Not at hgt
  have hsub : Finset.range (Module.finrank R C - s + 1) ⊆
      (Finset.Icc (s + 1) (Module.finrank R C)).image (generalizedCoweight C) := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hm_cw : m ∈ coweightFinset C :=
      hrange (Finset.mem_range.mpr (by omega))
    rcases mem_coweightFinset.mp hm_cw with ⟨t, ht1, htk, rfl⟩
    refine Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨?_, htk⟩, rfl⟩
    by_contra hts
    rcases eq_or_lt_of_le (by omega : t ≤ s) with rfl | hlt
    · omega
    · have hanti := generalizedCoweight_strictAntiOn C ht1 hlt hs_hi
      omega
  have hcard := Finset.card_le_card hsub
  have hcard_img : ((Finset.Icc (s + 1) (Module.finrank R C)).image
      (generalizedCoweight C)).card ≤ Module.finrank R C - s :=
    (Finset.card_image_le).trans (by simp)
  rw [Finset.card_range] at hcard
  omega

/-- **Degree-forced upper tail**: for `λ_{j + 1} ≤ |ι|` and `h` in the `j`-th upper block
`N - λ_{j + 1} < h ≤ N - λ_j`, the coweight profile of `C^+ = C_X(h Q)` contains the entire
prefix `{0, ..., |ι| - λ_j - 2}`, and for `λ_j - j + 1 ≤ s ≤ |ι| - j - 1` one has
`M_s(C^+) = (|ι| - j - 1) - s` and `d_s(C^+) = j + 1 + s`. -/
theorem degree_forced_upper_tail (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj : Q.weierstrassNongap (j + 1) ≤ Fintype.card ι) {h : ℤ}
    (hh : h ∈ upperBlockSet k F Q (Fintype.card ι) j) :
    Finset.range (Fintype.card ι - Q.weierstrassNongap j - 1) ⊆
        coweightFinset (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) ∧
      ∀ s : ℕ, Q.weierstrassNongap j - j + 1 ≤ s → s ≤ Fintype.card ι - j - 1 →
        generalizedCoweight (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) s =
            Fintype.card ι - j - 1 - s ∧
          generalizedHammingWeight (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) s =
            j + 1 + s := by
  have hj_lt : Q.weierstrassNongap j < Fintype.card ι :=
    (Q.weierstrassNongap_strictMono hAJ.isFunctionField (Nat.lt_succ_self j)).trans_le hj
  have hj_le_nongap : j ≤ Q.weierstrassNongap j :=
    le_weierstrassNongap_self hAJ.isFunctionField Q j
  have hM1 : zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j 1 ≤ Q.weierstrassNongap j :=
    zeroRowEntry_one_le_weierstrassNongap hAJ hj_lt
  have hinter := upper_prefix_coweightFinset_inter hAJ hj hh le_rfl (by omega : 1 ≤ j + 1)
  have hrange_d1 : Finset.range
      (Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j 1 - 1) ⊆
      coweightFinset (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) := by
    have hsdiff :
        (Finset.Icc 1 (1 - 1)).image
          (fun ν ↦ Fintype.card ι - zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j ν - 1) =
          ∅ := by
      simp
    rw [hsdiff, Finset.sdiff_empty] at hinter
    rw [← hinter]
    exact Finset.inter_subset_left
  have hrange_sub : Finset.range (Fintype.card ι - Q.weierstrassNongap j - 1) ⊆
      coweightFinset (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) :=
    (Finset.range_mono (by omega)).trans hrange_d1
  refine ⟨hrange_sub, fun s hs_lo hs_hi ↦ ?_⟩
  have hfin_plus :
      Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) =
        Fintype.card ι - j - 1 :=
    (upper_block_finrank_and_ghwFinset hAJ hj hh).1
  have hs_lo' :
      Module.finrank k (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) -
        (Fintype.card ι - Q.weierstrassNongap j - 1) + 1 ≤ s := by
    rw [hfin_plus]
    omega
  have hcw := generalizedCoweight_eq_finrank_sub_of_range_subset
    (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) hrange_sub hs_lo' (by omega)
  rw [hfin_plus] at hcw
  have hsum := generalizedHammingWeight_add_generalizedCoweight
    (onePointCode Q P hAJ.degree_eval hAJ.ne_point h) (s := s) (by omega)
  exact ⟨hcw, by omega⟩

end UpperPrefixReflection

end Papers.arxiv_2608_29508
