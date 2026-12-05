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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_29508.FullDiagram
public import Papers.arxiv_2608_29508.FullSupport

import PaperLib.FieldTheory.FunctionField.Gonality

/-!
# The Postcanonical Profile, Adaptive Coverage, and Global Staircase

Formalization of Sections 6.1–6.2 of `arXiv:2608.29508v1`: the postcanonical parameter
`a_j = λ_j - 2 g + 2 = j - g + 2`, complementary linear equivalence
`(|ι| - a_j) Q - D_S ~ D_{univ \ S} - a_j Q`, the postcanonical excess identity, the adaptive
exact tail of `M_{j, s}` and generalized Hamming weights `d_s(C_j) = |ι| - j - 1 + s`
(`g + 1 ≤ s ≤ j + 1`), the canonical boundary alternative `M_{j, g} ∈ {a_j - 1, a_j}`,
residual-gonality exactness, the cell count and proportion `ρ_pc` of adaptive exact cells in the
injective zero diagram with the quadratic half-coverage criterion and linear `n > 5 g` sufficiency,
and the global postcanonical staircase attached to a full level `b ∈ Φ_X`.

## Main declarations

* `Papers.arxiv_2608_29508.postcanonicalParam`,
  `Papers.arxiv_2608_29508.postcanonicalParam_eq_sub_two_mul_genus_add_two`,
  `Papers.arxiv_2608_29508.postcanonicalParam_eq_sub_genus_add_two`.
* `Papers.arxiv_2608_29508.linearlyEquivalent_onePointDivisor_sub_compl`,
  `Papers.arxiv_2608_29508.divisorZeroProfile_onePointDivisor_card_sub_eq_sup`,
  `Papers.arxiv_2608_29508.postcanonical_excess_identity`.
* `Papers.arxiv_2608_29508.postcanonical_adaptive_tail`,
  `Papers.arxiv_2608_29508.postcanonical_generalizedHammingWeight`,
  `Papers.arxiv_2608_29508.postcanonical_canonical_boundary`,
  `Papers.arxiv_2608_29508.postcanonical_canonical_boundary_of_notMem_weierstrassSemigroup`,
  `Papers.arxiv_2608_29508.postcanonical_residual_gonality_exactness`.
* `Papers.arxiv_2608_29508.injectiveZeroDiagramFinset`,
  `Papers.arxiv_2608_29508.postcanonicalAdaptiveCells`,
  `Papers.arxiv_2608_29508.postcanonicalDensity`,
  `Papers.arxiv_2608_29508.card_injectiveZeroDiagramFinset`,
  `Papers.arxiv_2608_29508.choose_le_card_postcanonicalAdaptiveCells`,
  `Papers.arxiv_2608_29508.postcanonicalDensity_ge`,
  `Papers.arxiv_2608_29508.postcanonical_lower_bound_gt_half_iff`,
  `Papers.arxiv_2608_29508.postcanonicalDensity_gt_half_of_five_mul_genus_lt`.
* `Papers.arxiv_2608_29508.global_postcanonical_staircase`.

## Source correspondence

* `gHwAJG1pc.tex` (`arXiv:2608.29508v1`, Sections 6.1–6.2):
  `\label{thm:postcanonical-profile}`, `\eqref{eq:postcanonical-adaptive-tail}`,
  `\eqref{eq:canonical-boundary-fullness}`, `\eqref{eq:residual-configuration}`,
  `\eqref{eq:residual-gonality-exactness}`, `\eqref{eq:postcanonical-cell-count}`,
  `\eqref{eq:postcanonical-coverage}`, `\eqref{eq:half-coverage-criterion}`,
  `\eqref{eq:postcanonical-excess-identity}`,
  `\eqref{eq:global-postcanonical-staircase}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29508

open TauCeti TauCeti.AlgebraicGeometry FunctionField InformationTheory

/-! ### Postcanonical parameter -/

section PostcanonicalParam

/-- The postcanonical parameter `a_j = λ_j + 2 - 2 g` attached to a place `Q` and row index
`j : ℕ`. -/
noncomputable def postcanonicalParam (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (j : ℕ) : ℕ := Q.weierstrassNongap j + 2 - 2 * genus k F

/-- Definitional formula for `postcanonicalParam`. -/
theorem postcanonicalParam_def (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (j : ℕ) :
    postcanonicalParam k F Q j = Q.weierstrassNongap j + 2 - 2 * genus k F := rfl

/-- In the postcanonical range `2 g ≤ λ_j`, `postcanonicalParam` equals `λ_j - 2 g + 2`. -/
theorem postcanonicalParam_eq_sub_two_mul_genus_add_two {k F : Type*} [Field k] [Field F]
    [Algebra k F] {Q : Place k F} {j : ℕ} (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j) :
    postcanonicalParam k F Q j = Q.weierstrassNongap j - 2 * genus k F + 2 := by
  rw [postcanonicalParam_def]; omega

/-- In an AJ-Gorenstein triple on the postcanonical range `2 g ≤ λ_j`, one has
`a_j = j - g + 2`, `λ_j = j + g`, and `2 ≤ a_j`. -/
theorem postcanonicalParam_eq_sub_genus_add_two {k F ι : Type*} [Field k] [Field F] [Algebra k F]
    [Fintype ι] {Q : Place k F} {P : ι → Place k F} (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j) :
    postcanonicalParam k F Q j = j - genus k F + 2 ∧ Q.weierstrassNongap j = j + genus k F ∧
      2 ≤ postcanonicalParam k F Q j := by
  have hj_g :=
    (Q.two_mul_genus_le_weierstrassNongap_iff hAJ.isFunctionField hAJ.degree_point j).mp hj_ge
  rw [postcanonicalParam_def, Q.weierstrassNongap_eq_genus_add hAJ.isFunctionField hAJ.degree_point
    hj_g]
  exact ⟨by omega, by omega, by omega⟩

end PostcanonicalParam

/-! ### Complementary linear equivalence and postcanonical profile -/

section PostcanonicalProfile

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {Q : Place k F} {P : ι → Place k F}

/-- Complementary linear equivalence `(|ι| - a) Q - D_S ~ D_{univ \ S} - a Q` in an
AJ-Gorenstein triple. -/
theorem linearlyEquivalent_onePointDivisor_sub_compl [DecidableEq ι]
    (hAJ : IsAJGorenstein k F Q P) (a : ℤ) (S : Finset ι) :
    (Place.orderSystem hAJ.isFunctionField).LinearlyEquivalent
      (onePointDivisor Q ((Fintype.card ι : ℤ) - a) - evalSubdivisor P S)
      (evalSubdivisor P (Finset.univ \ S) - onePointDivisor Q a) := by
  obtain ⟨f, hf⟩ := hAJ.exists_principal_eq
  rw [Divisor.linearlyEquivalent_iff hAJ.isFunctionField]
  exact ⟨f⁻¹, by rw [Divisor.principal_inv, hf, ← evalSubdivisor_add_compl P S,
    onePointDivisor_def, onePointDivisor_def, sub_smul]; abel⟩

/-- Complementary zero-profile formula `m_{(|ι| - a) Q}(|ι| - e) = max_{|E| = e} ℓ(D_E - a Q)`
for `e ≤ |ι|` in an AJ-Gorenstein triple. -/
theorem divisorZeroProfile_onePointDivisor_card_sub_eq_sup (hAJ : IsAJGorenstein k F Q P)
    (a : ℤ) {e : ℕ} (he : e ≤ Fintype.card ι) :
    divisorZeroProfile P (onePointDivisor Q ((Fintype.card ι : ℤ) - a)) (Fintype.card ι - e) =
      ((Finset.univ : Finset ι).powersetCard e).sup fun E ↦
        (evalSubdivisor P E - onePointDivisor Q a).dim := by
  classical
  have he' : Fintype.card ι - e ≤ Fintype.card ι := Nat.sub_le _ _
  apply le_antisymm
  · obtain ⟨S, hScard, hSdim⟩ := exists_card_eq_dim_eq_divisorZeroProfile P
      (onePointDivisor Q ((Fintype.card ι : ℤ) - a)) he'
    rw [← hSdim, Divisor.dim_eq_of_linearlyEquivalent hAJ.isFunctionField
      (linearlyEquivalent_onePointDivisor_sub_compl hAJ a S)]
    have hcompl_card : (Finset.univ \ S).card = e := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]; omega
    exact Finset.le_sup (f := fun E : Finset ι ↦ (evalSubdivisor P E - onePointDivisor Q a).dim)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcompl_card⟩)
  · refine Finset.sup_le fun E hE ↦ ?_
    let S : Finset ι := Finset.univ \ E
    have hScard : S.card = Fintype.card ι - e := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ,
        (Finset.mem_powersetCard.mp hE).2]
    have hlin := linearlyEquivalent_onePointDivisor_sub_compl hAJ a S
    rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ E)] at hlin
    rw [← Divisor.dim_eq_of_linearlyEquivalent hAJ.isFunctionField hlin]
    exact (le_divisorZeroProfile_iff P _ he').mpr ⟨S, hScard, le_rfl⟩

private lemma le_divisorZeroProfile_card_sub_iff (hAJ : IsAJGorenstein k F Q P) (a : ℤ)
    {r e : ℕ} (he : e ≤ Fintype.card ι) :
    r ≤ divisorZeroProfile P (onePointDivisor Q ((Fintype.card ι : ℤ) - a))
        (Fintype.card ι - e) ↔
      ∃ E : Finset ι, E.card = e ∧ r ≤ (evalSubdivisor P E - onePointDivisor Q a).dim := by
  rw [divisorZeroProfile_onePointDivisor_card_sub_eq_sup hAJ a he]
  obtain ⟨E₀, hE₀, hsup⟩ := Finset.exists_mem_eq_sup ((Finset.univ : Finset ι).powersetCard e)
    (Finset.powersetCard_nonempty.mpr (by simpa using he))
    (fun E : Finset ι ↦ (evalSubdivisor P E - onePointDivisor Q a).dim)
  exact ⟨fun hr ↦ ⟨E₀, (Finset.mem_powersetCard.mp hE₀).2, hsup ▸ hr⟩, fun ⟨E, hEc, hrE⟩ ↦
    hrE.trans (Finset.le_sup
      (f := fun V : Finset ι ↦ (evalSubdivisor P V - onePointDivisor Q a).dim)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ E, hEc⟩))⟩

/-- **Postcanonical excess identity**: for `2 g ≤ λ_j` and `e ≤ |ι|`,
`m_{λ_j Q}(e) = j + 1 - e + m_{(|ι| - a_j) Q}(|ι| - e)`. -/
theorem postcanonical_excess_identity (hAJ : IsAJGorenstein k F Q P) {j e : ℕ}
    (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j) (he : e ≤ Fintype.card ι) :
    (divisorZeroProfile P (onePointDivisor Q (Q.weierstrassNongap j)) e : ℤ) =
      (j : ℤ) + 1 - (e : ℤ) + (divisorZeroProfile P
        (onePointDivisor Q ((Fintype.card ι : ℤ) - postcanonicalParam k F Q j))
        (Fintype.card ι - e) : ℤ) := by
  have hrec := divisorZeroProfile_onePointDivisor_sub_compl hAJ (Q.weierstrassNongap j) he
  have hN := hAJ.natCast_ajThreshold (Fintype.card ι)
  obtain ⟨_, hng, _⟩ := postcanonicalParam_eq_sub_genus_add_two hAJ hj_ge
  rw [show (ajThreshold k F (Fintype.card ι) : ℤ) - (Q.weierstrassNongap j : ℤ) =
    (Fintype.card ι : ℤ) - (postcanonicalParam k F Q j : ℤ) by
      rw [hN, postcanonicalParam_def]; omega] at hrec
  omega

private lemma le_zeroRowEntry_iff_le_divisorZeroProfile (hAJ : IsAJGorenstein k F Q P)
    {j r e : ℕ} (hj : Q.weierstrassNongap j < Fintype.card ι) (hr1 : 1 ≤ r) (hrj : r ≤ j + 1)
    (he : e ≤ Fintype.card ι) :
    e ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r ↔
      r ≤ divisorZeroProfile P (onePointDivisor Q (Q.weierstrassNongap j)) e := by
  classical
  rw [divisorZeroProfile_nongap_eq_card_filter hAJ hj he]
  have hfin := finrank_nongapCode_of_lt_card hAJ hj
  constructor
  · intro her
    have hsub : Finset.Icc 1 r ⊆ (Finset.Icc 1 (j + 1)).filter
        (fun s ↦ e ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s) := fun s hs ↦ by
      rw [Finset.mem_Icc] at hs
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs.1, hs.2.trans hrj⟩, ?_⟩
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact her
      · exact her.trans (generalizedCoweight_strictAntiOn _ hs.1 hlt (hfin ▸ hrj)).le
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hsub
  · intro hcard; by_contra hlt; push Not at hlt
    have hsub : (Finset.Icc 1 (j + 1)).filter
        (fun s ↦ e ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s) ⊆
        Finset.Icc 1 (r - 1) := fun s hs ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      refine Finset.mem_Icc.mpr ⟨hs.1.1, ?_⟩
      by_contra hsr
      have hle : zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j s ≤
          zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j r := by
        rcases eq_or_lt_of_le (by omega : r ≤ s) with rfl | hlt'
        · exact le_rfl
        · exact (generalizedCoweight_strictAntiOn _ hr1 hlt' (hfin ▸ hs.1.2)).le
      omega
    have hle := hcard.trans (Finset.card_le_card hsub)
    simp only [Nat.card_Icc] at hle
    omega

private lemma dim_evalSubdivisor_sub_eq_zero_of_card_lt_gonality
    (hAJ : IsAJGorenstein k F Q P) {E : Finset ι} (a : ℕ) (ha : 1 ≤ a)
    (hgon : E.card < gonality k F) :
    (evalSubdivisor P E - onePointDivisor Q a).dim = 0 := by
  by_contra hne
  obtain ⟨φ, hφ_mem, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hAJ.isFunctionField _).mp
      (Nat.pos_of_ne_zero hne))
  have hφE : φ ∈ riemannRochSpace (evalSubdivisor P E) := riemannRochSpace_mono
    (sub_le_self _ (by
      rw [onePointDivisor_def]
      exact zsmul_nonneg (WeilDivisor.ofPoint_nonneg Q) (Nat.cast_nonneg a))) hφ_mem
  have h1E : (1 : F) ∈ riemannRochSpace (evalSubdivisor P E) :=
    riemannRochSpace_mono (D := 0) (evalSubdivisor_nonneg P E)
      (mem_riemannRochSpace_iff.mpr fun R ↦ by
        rw [WeilDivisor.coeff_zero, WithZero.exp_zero, map_one])
  have hord_φ : (a : ℤ) ≤ Q.ord φ := by
    have h := (mem_riemannRochSpace_iff_neg_le_ord hφ0).mp hφ_mem Q
    rw [WeilDivisor.coeff_sub, coeff_evalSubdivisor_of_notMem (fun i _ ↦ (hAJ.ne_point i).symm),
      onePointDivisor_def, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self] at h; omega
  let v : Bool → riemannRochSpace (evalSubdivisor P E) := fun b ↦ cond b ⟨1, h1E⟩ ⟨φ, hφE⟩
  have hv_ne : ∀ b : Bool, (v b : F) ≠ 0 := fun b ↦ by cases b; exacts [hφ0, one_ne_zero]
  have hv_inj : Function.Injective (fun b : Bool ↦ Q.ord (v b : F)) := fun b₁ b₂ heq ↦ by
    cases b₁ <;> cases b₂
    · rfl
    · dsimp only [v, cond] at heq; rw [Q.ord_one] at heq; omega
    · dsimp only [v, cond] at heq; rw [Q.ord_one] at heq; omega
    · rfl
  have hli : LinearIndependent k v :=
    (Q.linearIndependent_of_injective_ord hv_ne hv_inj).of_comp
      (riemannRochSpace (evalSubdivisor P E)).subtype
  have _ := finiteDimensional_riemannRochSpace hAJ.isFunctionField (evalSubdivisor P E)
  have hdim2 : 2 ≤ (evalSubdivisor P E).dim := by
    rw [Divisor.dim_def]; simpa using hli.fintype_card_le_finrank
  have hE_pos : 1 ≤ E.card := by
    have hdeg := one_le_degree_of_two_le_dim hAJ.isFunctionField hAJ.isIntegrallyClosedIn hdim2
    rw [degree_evalSubdivisor hAJ.degree_eval] at hdeg; omega
  have hgon_le : gonality k F ≤ E.card :=
    (gonality_le_iff_exists_divisor hAJ.isFunctionField hAJ.isIntegrallyClosedIn hE_pos).mpr
      ⟨evalSubdivisor P E, by rw [degree_evalSubdivisor hAJ.degree_eval], hdim2⟩
  omega

/-- **Postcanonical adaptive tail**: in an AJ-Gorenstein triple with `2 g ≤ λ_j < |ι|`, for every
`ρ ≤ min j (max (j - g) (γ(F / k) - 2))` one has `M_{j, j + 1 - ρ} = ρ`. -/
theorem postcanonical_adaptive_tail (hAJ : IsAJGorenstein k F Q P) {j ρ : ℕ}
    (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j) (hj : Q.weierstrassNongap j < Fintype.card ι)
    (hρ : ρ ≤ min j (max (j - genus k F) (gonality k F - 2))) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (j + 1 - ρ) = ρ := by
  obtain ⟨ha_eq, hng, ha_ge2⟩ := postcanonicalParam_eq_sub_genus_add_two hAJ hj_ge
  have hg1 := hAJ.one_le_genus
  have hgon2 := two_le_gonality_of_one_le_genus hAJ.isFunctionField hg1
  have hρj : ρ ≤ j := (le_min_iff.mp hρ).1
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have he_le : ρ + 1 ≤ Fintype.card ι := by omega
    have hm_ge := (le_zeroRowEntry_iff_le_divisorZeroProfile hAJ hj (by omega) (by omega)
      he_le).mp hgt
    have hexcess := postcanonical_excess_identity hAJ hj_ge he_le
    obtain ⟨E, hEcard, hEdim⟩ := (le_divisorZeroProfile_card_sub_iff hAJ
      (postcanonicalParam k F Q j) he_le).mp (by omega : 1 ≤ _)
    rcases le_max_iff.mp (le_min_iff.mp hρ).2 with hdeg_case | hgon_case
    · have hneg : Divisor.degree
          (evalSubdivisor P E - onePointDivisor Q (postcanonicalParam k F Q j)) < 0 := by
        rw [Divisor.degree_sub, degree_evalSubdivisor hAJ.degree_eval,
          degree_onePointDivisor hAJ.degree_point, hEcard]; omega
      rw [Divisor.dim_eq_zero_of_degree_neg hAJ.isFunctionField hneg] at hEdim; omega
    · rw [dim_evalSubdivisor_sub_eq_zero_of_card_lt_gonality hAJ (postcanonicalParam k F Q j)
        (by omega) (by omega)] at hEdim; omega
  · simpa [Nat.sub_sub_self (by omega : ρ ≤ j + 1)] using
      sub_le_zeroRowEntry hAJ hj (s := j + 1 - ρ) (by omega)

/-- **Postcanonical generalized Hamming weights**: in an AJ-Gorenstein triple with
`2 g ≤ λ_j < |ι|`, for every `g + 1 ≤ s ≤ j + 1` one has `d_s(C_j) = |ι| - j - 1 + s`. -/
theorem postcanonical_generalizedHammingWeight (hAJ : IsAJGorenstein k F Q P) {j s : ℕ}
    (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j) (hj : Q.weierstrassNongap j < Fintype.card ι)
    (hs_lo : genus k F + 1 ≤ s) (hs_hi : s ≤ j + 1) :
    generalizedHammingWeight (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) s =
      Fintype.card ι - j - 1 + s := by
  obtain ⟨_, hng, _⟩ := postcanonicalParam_eq_sub_genus_add_two hAJ hj_ge
  have hg1 := hAJ.one_le_genus
  have hfin := finrank_nongapCode_of_lt_card hAJ hj
  have htail := postcanonical_adaptive_tail hAJ hj_ge hj (ρ := j + 1 - s)
    (le_min (by omega) (le_trans (by omega) (le_max_left _ _)))
  rw [Nat.sub_sub_self hs_hi] at htail
  rw [generalizedHammingWeight_nongapCode_eq_card_sub Q P hAJ.degree_eval hAJ.ne_point j s
    (by omega), htail]; omega

private lemma one_le_dim_evalSubdivisor_sub_iff_mem_fullSupportFamily
    (hAJ : IsAJGorenstein k F Q P) {E : Finset ι} {a : ℕ} (hEa : E.card = a) :
    1 ≤ (evalSubdivisor P E - onePointDivisor Q a).dim ↔
      E ∈ fullSupportFamily hAJ.isFunctionField Q P := by
  have hF := hAJ.isFunctionField
  constructor
  · intro hdim
    obtain ⟨φ, hφ_mem, hφ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp hdim)
    let D := evalSubdivisor P E - onePointDivisor Q a
    have h_nonneg : 0 ≤ Divisor.principal hF (Units.mk0 φ hφ0) + D :=
      WeilDivisor.le_iff.mpr fun R ↦ by
        rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
        have hord := (mem_riemannRochSpace_iff_neg_le_ord hφ0).mp hφ_mem R
        change -D.coeff R ≤ R.ord φ at hord; omega
    have h_deg : Divisor.degree (Divisor.principal hF (Units.mk0 φ hφ0) + D) = 0 := by
      rw [Divisor.degree_add, Divisor.degree_principal hF, Divisor.degree_sub,
        degree_evalSubdivisor hAJ.degree_eval, degree_onePointDivisor hAJ.degree_point, hEa]
      omega
    refine ⟨φ⁻¹, inv_ne_zero hφ0, ?_⟩
    rw [show Units.mk0 φ⁻¹ (inv_ne_zero hφ0) = (Units.mk0 φ hφ0)⁻¹ from Units.ext rfl,
      Divisor.principal_inv,
      eq_neg_of_add_eq_zero_left ((Divisor.degree_eq_zero_iff hF h_nonneg).mp h_deg), neg_neg, hEa]
    rfl
  · rintro ⟨f, hf0, hdiv⟩
    rw [Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF, Submodule.ne_bot_iff]
    refine ⟨f⁻¹, (mem_riemannRochSpace_iff_neg_le_ord (inv_ne_zero hf0)).mpr fun R ↦ ?_,
      inv_ne_zero hf0⟩
    have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff R) hdiv
    rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
      WeilDivisor.coeff_zsmul, hEa] at hcoeff
    rw [R.ord_inv, WeilDivisor.coeff_sub, onePointDivisor_def, WeilDivisor.coeff_zsmul]; omega

/-- **Canonical boundary dichotomy**: in an AJ-Gorenstein triple with `2 g ≤ λ_j < |ι|`, the
entry `M_{j, g}` equals `a_j` if `a_j ∈ Φ_X` and `a_j - 1` otherwise. -/
theorem postcanonical_canonical_boundary (hAJ : IsAJGorenstein k F Q P) {j : ℕ}
    (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j) (hj : Q.weierstrassNongap j < Fintype.card ι) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (genus k F) =
      @ite ℕ (postcanonicalParam k F Q j ∈ fullLevelSet hAJ.isFunctionField Q P)
        (Classical.propDecidable _) (postcanonicalParam k F Q j)
        (postcanonicalParam k F Q j - 1) := by
  classical
  obtain ⟨ha_eq, hng, ha_ge2⟩ := postcanonicalParam_eq_sub_genus_add_two hAJ hj_ge
  have hg1 := hAJ.one_le_genus
  rcases eq_or_lt_of_le hg1 with hg_one | hg2
  · rw [hg_one.symm, show postcanonicalParam k F Q j = Q.weierstrassNongap j by omega]
    have hhi := zeroRowEntry_one_le_weierstrassNongap hAJ hj
    have hlo : Q.weierstrassNongap j - 1 ≤ zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j 1 := by
      have h := sub_le_zeroRowEntry hAJ hj (s := 1) (by omega); omega
    have hiff := mem_fullLevelSet_iff_zeroRowEntry_one hAJ hj
    split_ifs with hfull
    · exact hiff.mp hfull
    · have hne : zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j 1 ≠ Q.weierstrassNongap j :=
        fun heq ↦ hfull (hiff.mpr heq)
      omega
  · have ha_add1_le : postcanonicalParam k F Q j + 1 ≤ Fintype.card ι := by omega
    have hlo : postcanonicalParam k F Q j - 1 ≤
        zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (genus k F) := by
      rw [le_zeroRowEntry_iff_le_divisorZeroProfile hAJ hj hg1 (by omega) (by omega)]
      have hexcess := postcanonical_excess_identity hAJ hj_ge
        (e := postcanonicalParam k F Q j - 1) (by omega)
      omega
    have hhi : zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (genus k F) ≤
        postcanonicalParam k F Q j := by
      by_contra hgt; push Not at hgt
      have hm_ge := (le_zeroRowEntry_iff_le_divisorZeroProfile hAJ hj hg1 (by omega)
        ha_add1_le).mp hgt
      have hexcess := postcanonical_excess_identity hAJ hj_ge ha_add1_le
      obtain ⟨E, hEcard, hEdim⟩ :=
        (le_divisorZeroProfile_card_sub_iff hAJ (postcanonicalParam k F Q j) ha_add1_le).mp
          (by omega : 2 ≤ _)
      have hgon2 := two_le_gonality_of_one_le_genus hAJ.isFunctionField hg1
      have hgon1 : gonality k F ≤ 1 :=
        (gonality_le_iff_exists_divisor hAJ.isFunctionField hAJ.isIntegrallyClosedIn le_rfl).mpr
          ⟨evalSubdivisor P E - onePointDivisor Q (postcanonicalParam k F Q j), by
            rw [Divisor.degree_sub, degree_evalSubdivisor hAJ.degree_eval,
              degree_onePointDivisor hAJ.degree_point, hEcard]; omega, hEdim⟩
      omega
    have ha_iff : postcanonicalParam k F Q j ≤
          zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (genus k F) ↔
        postcanonicalParam k F Q j ∈ fullLevelSet hAJ.isFunctionField Q P := by
      rw [le_zeroRowEntry_iff_le_divisorZeroProfile hAJ hj hg1 (by omega) (by omega)]
      have hexcess := postcanonical_excess_identity hAJ hj_ge
        (e := postcanonicalParam k F Q j) (by omega)
      rw [show (genus k F ≤ divisorZeroProfile P
            (onePointDivisor Q (Q.weierstrassNongap j)) (postcanonicalParam k F Q j) ↔
          1 ≤ divisorZeroProfile P
            (onePointDivisor Q ((Fintype.card ι : ℤ) - postcanonicalParam k F Q j))
            (Fintype.card ι - postcanonicalParam k F Q j)) by omega,
        le_divisorZeroProfile_card_sub_iff hAJ (postcanonicalParam k F Q j) (by omega)]
      exact ⟨fun ⟨E, hEc, hEd⟩ ↦ ⟨E,
          (one_le_dim_evalSubdivisor_sub_iff_mem_fullSupportFamily hAJ hEc).mp hEd, hEc⟩,
        fun ⟨E, hEf, hEc⟩ ↦ ⟨E, hEc,
          (one_le_dim_evalSubdivisor_sub_iff_mem_fullSupportFamily hAJ hEc).mpr hEf⟩⟩
    split_ifs with hfull
    · exact le_antisymm hhi (ha_iff.mpr hfull)
    · have hnot : ¬ postcanonicalParam k F Q j ≤
          zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (genus k F) :=
        fun h ↦ hfull (ha_iff.mp h)
      omega

/-- If `a_j` is a Weierstrass gap at `Q`, then `a_j` is not full and `M_{j, g} = a_j - 1`. -/
theorem postcanonical_canonical_boundary_of_notMem_weierstrassSemigroup
    (hAJ : IsAJGorenstein k F Q P) {j : ℕ} (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j)
    (hj : Q.weierstrassNongap j < Fintype.card ι)
    (hgap : postcanonicalParam k F Q j ∉ Q.weierstrassSemigroup) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (genus k F) =
      postcanonicalParam k F Q j - 1 := by
  rw [postcanonical_canonical_boundary hAJ hj_ge hj]
  have hnot : postcanonicalParam k F Q j ∉ fullLevelSet hAJ.isFunctionField Q P :=
    fun hmem ↦ hgap (fullLevelSet_subset_weierstrassSemigroup hAJ hmem)
  simp only [hnot, ↓reduceIte]

/-- **Postcanonical residual-gonality exactness**: in an AJ-Gorenstein triple with
`2 g ≤ λ_j < |ι|`, if `w + a_j < |ι|`, `1 ≤ g + m - w ≤ j + 1`, some subset `U` of size `a_j + w`
satisfies `ℓ(D_U - a_j Q) ≥ m + 1`, and `w + 1 < γ_{m + 1}(F / k)`, then
`M_{j, g + m - w} = a_j + w`. -/
theorem postcanonical_residual_gonality_exactness (hAJ : IsAJGorenstein k F Q P) {j m w : ℕ}
    (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j) (hj : Q.weierstrassNongap j < Fintype.card ι)
    (hw : w + postcanonicalParam k F Q j < Fintype.card ι)
    (hs1 : 1 ≤ genus k F + m - w) (hsj : genus k F + m - w ≤ j + 1)
    (hU : ∃ U : Finset ι, U.card = postcanonicalParam k F Q j + w ∧
      m + 1 ≤ (evalSubdivisor P U - onePointDivisor Q (postcanonicalParam k F Q j)).dim)
    (hgon : w + 1 < higherGonality k F (m + 1)) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (genus k F + m - w) =
      postcanonicalParam k F Q j + w := by
  obtain ⟨ha_eq, hng, _⟩ := postcanonicalParam_eq_sub_genus_add_two hAJ hj_ge
  apply le_antisymm
  · by_contra hgt; push Not at hgt
    have he2 : postcanonicalParam k F Q j + w + 1 ≤ Fintype.card ι := by omega
    have hm_ge := (le_zeroRowEntry_iff_le_divisorZeroProfile hAJ hj hs1 hsj he2).mp hgt
    have hexcess := postcanonical_excess_identity hAJ hj_ge he2
    obtain ⟨U', hU'card, hU'dim⟩ :=
      (le_divisorZeroProfile_card_sub_iff hAJ (postcanonicalParam k F Q j) he2).mp
        (by omega : m + 2 ≤ _)
    have hgon_le : higherGonality k F (m + 1) ≤ w + 1 :=
      (higherGonality_le_iff_exists_divisor hAJ.isFunctionField hAJ.isIntegrallyClosedIn
        (m + 1) (w + 1)).mpr
        ⟨evalSubdivisor P U' - onePointDivisor Q (postcanonicalParam k F Q j), hU'dim, by
          rw [Divisor.degree_sub, degree_evalSubdivisor hAJ.degree_eval,
            degree_onePointDivisor hAJ.degree_point, hU'card]; omega⟩
    omega
  · have he1 : postcanonicalParam k F Q j + w ≤ Fintype.card ι := by omega
    rw [le_zeroRowEntry_iff_le_divisorZeroProfile hAJ hj hs1 hsj he1]
    obtain ⟨U, hUcard, hUdim⟩ := hU
    have hcompl := (le_divisorZeroProfile_card_sub_iff hAJ (postcanonicalParam k F Q j) he1).mpr
      ⟨U, hUcard, hUdim⟩
    have hexcess := postcanonical_excess_identity hAJ hj_ge he1; omega

end PostcanonicalProfile

/-! ### Exact cell counts, postcanonical density, and half-coverage criterion -/

section PostcanonicalCoverage

private lemma sum_range_add_one_eq_choose (M : ℕ) :
    ∑ x ∈ Finset.range M, (x + 1) = Nat.choose (M + 1) 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (M + 1) 1, Nat.choose_one_right, add_comm]

private lemma two_mul_cast_choose_sub_add_one {n m : ℕ} (h : m ≤ n) :
    (2 : ℝ) * (Nat.choose (n - m + 1) 2 : ℝ) = ((n : ℝ) - (m : ℝ)) * ((n : ℝ) - (m : ℝ) + 1) := by
  have hnat : ∀ M : ℕ, 2 * Nat.choose (M + 1) 2 = M * (M + 1) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Nat.choose_succ_succ (M + 1) 1, Nat.choose_one_right, mul_add]; nlinarith
  have hcast : ((2 * Nat.choose (n - m + 1) 2 : ℕ) : ℝ) =
      (((n - m) * (n - m + 1) : ℕ) : ℝ) := congrArg Nat.cast (hnat (n - m))
  push_cast [Nat.cast_sub h] at hcast; linarith

/-- Finite index set of cells `(j, s)` (`λ_j < n`, `1 ≤ s ≤ j + 1`) in the injective zero
diagram truncated at `n`. -/
noncomputable def injectiveZeroDiagramFinset {k F : Type*} [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n).biUnion fun j ↦
    if Q.weierstrassNongap j < n then
      (Finset.Icc 1 (j + 1)).map ⟨fun s ↦ (j, s), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    else ∅

/-- Definitional formula for `injectiveZeroDiagramFinset`. -/
theorem injectiveZeroDiagramFinset_def {k F : Type*} [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (n : ℕ) :
    injectiveZeroDiagramFinset Q n = (Finset.range n).biUnion fun j ↦
      if Q.weierstrassNongap j < n then
        (Finset.Icc 1 (j + 1)).map ⟨fun s ↦ (j, s), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      else ∅ := rfl

/-- Over an algebraic function field, membership in `injectiveZeroDiagramFinset Q n` agrees with
`injectiveZeroDiagramCells Q n`. -/
theorem mem_injectiveZeroDiagramFinset_iff_mem_injectiveZeroDiagramCells {k F : Type*}
    [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F) (Q : Place k F) (n : ℕ)
    (p : ℕ × ℕ) :
    p ∈ injectiveZeroDiagramFinset Q n ↔ p ∈ injectiveZeroDiagramCells Q n := by
  rcases p with ⟨j₀, s₀⟩
  rw [injectiveZeroDiagramFinset_def, mem_injectiveZeroDiagramCells_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, _, hj_mem⟩; split_ifs at hj_mem with hj_lt
    · rcases Finset.mem_map.mp hj_mem with ⟨s, hs, hps⟩
      rcases Prod.mk.inj hps with ⟨rfl, rfl⟩
      rw [Finset.mem_Icc] at hs; exact ⟨hj_lt, hs.1, hs.2⟩
    · simp at hj_mem
  · rintro ⟨hj_lt, hs1, hsj⟩
    refine ⟨j₀, Finset.mem_range.mpr
      (((Q.weierstrassNongap_strictMono hF).id_le j₀).trans_lt hj_lt), ?_⟩
    simp only [hj_lt, ↓reduceIte, Finset.mem_map, Finset.mem_Icc]
    exact ⟨s₀, ⟨hs1, hsj⟩, rfl⟩

/-- Coercion of `injectiveZeroDiagramFinset Q n` to `Set (ℕ × ℕ)` equals
`injectiveZeroDiagramCells Q n`. -/
theorem coe_injectiveZeroDiagramFinset {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (Q : Place k F) (n : ℕ) :
    (injectiveZeroDiagramFinset Q n : Set (ℕ × ℕ)) = injectiveZeroDiagramCells Q n := by
  ext p; exact mem_injectiveZeroDiagramFinset_iff_mem_injectiveZeroDiagramCells hF Q n p

/-- For `2 g < n` at a rational place `Q`, the injective zero diagram has `C(n - g + 1, 2)`
cells. -/
theorem card_injectiveZeroDiagramFinset {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {Q : Place k F} (hQ : Q.degree = 1) {n : ℕ}
    (hn : 2 * genus k F < n) :
    (injectiveZeroDiagramFinset Q n).card = Nat.choose (n - genus k F + 1) 2 := by
  rw [injectiveZeroDiagramFinset_def, Finset.card_biUnion]
  · have hlt_iff (j : ℕ) : Q.weierstrassNongap j < n ↔ j < n - genus k F := by
      rcases lt_or_ge j (genus k F) with hj | hj
      · have hng_g : Q.weierstrassNongap (genus k F) = 2 * genus k F := by
          rw [Q.weierstrassNongap_eq_genus_add hF hQ le_rfl]; omega
        exact iff_of_true ((hng_g ▸ Q.weierstrassNongap_strictMono hF hj).trans hn) (by omega)
      · rw [Q.weierstrassNongap_eq_genus_add hF hQ hj]; omega
    rw [← Finset.sum_subset (Finset.range_mono (Nat.sub_le n (genus k F)))]
    · rw [Finset.sum_congr rfl (g := fun j ↦ j + 1) fun j hj ↦ by
        have hpos : Q.weierstrassNongap j < n := (hlt_iff j).mpr (Finset.mem_range.mp hj)
        simp only [hpos, ↓reduceIte, Finset.card_map, Nat.card_Icc]; omega]
      exact sum_range_add_one_eq_choose _
    · intro j _ hj_not
      have hneg : ¬ Q.weierstrassNongap j < n :=
        fun h ↦ hj_not (Finset.mem_range.mpr ((hlt_iff j).mp h))
      simp only [hneg, ↓reduceIte, Finset.card_empty]
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂; split_ifs at hp₁ hp₂
    · rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
    all_goals simp at hp₁ hp₂

/-- The finset of postcanonical cells `(j, s)` in `injectiveZeroDiagramFinset Q n` determined by
the adaptive exact tail (`2 g ≤ λ_j` and `j + 1 - min j (max (j - g) (γ - 2)) ≤ s`). -/
noncomputable def postcanonicalAdaptiveCells (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (n : ℕ) : Finset (ℕ × ℕ) :=
  (injectiveZeroDiagramFinset Q n).filter fun p ↦
    2 * genus k F ≤ Q.weierstrassNongap p.1 ∧
      p.1 + 1 - min p.1 (max (p.1 - genus k F) (gonality k F - 2)) ≤ p.2

/-- Definitional formula for `postcanonicalAdaptiveCells`. -/
theorem postcanonicalAdaptiveCells_def (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (n : ℕ) :
    postcanonicalAdaptiveCells k F Q n = (injectiveZeroDiagramFinset Q n).filter fun p ↦
      2 * genus k F ≤ Q.weierstrassNongap p.1 ∧
        p.1 + 1 - min p.1 (max (p.1 - genus k F) (gonality k F - 2)) ≤ p.2 := rfl

/-- Membership characterization for `postcanonicalAdaptiveCells`. -/
@[simp]
theorem mem_postcanonicalAdaptiveCells_iff {k F : Type*} [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (n : ℕ) (p : ℕ × ℕ) :
    p ∈ postcanonicalAdaptiveCells k F Q n ↔
      p ∈ injectiveZeroDiagramFinset Q n ∧ 2 * genus k F ≤ Q.weierstrassNongap p.1 ∧
        p.1 + 1 - min p.1 (max (p.1 - genus k F) (gonality k F - 2)) ≤ p.2 := by
  rw [postcanonicalAdaptiveCells_def, Finset.mem_filter]

/-- `postcanonicalAdaptiveCells k F Q n` is a subset of `injectiveZeroDiagramFinset Q n`. -/
theorem postcanonicalAdaptiveCells_subset (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (n : ℕ) :
    postcanonicalAdaptiveCells k F Q n ⊆ injectiveZeroDiagramFinset Q n := by
  rw [postcanonicalAdaptiveCells_def]; exact Finset.filter_subset _ _

/-- Every cell `(j, s) ∈ postcanonicalAdaptiveCells k F Q |ι|` of an AJ-Gorenstein triple has
exact zero-row entry `M_{j, s} = j + 1 - s` and generalized Hamming weight
`d_s(C_j) = |ι| - (j + 1 - s)`. -/
theorem zeroRowEntry_eq_of_mem_postcanonicalAdaptiveCells {k F ι : Type*} [Field k] [Field F]
    [Algebra k F] [Fintype ι] {Q : Place k F} {P : ι → Place k F}
    (hAJ : IsAJGorenstein k F Q P) {p : ℕ × ℕ}
    (hp : p ∈ postcanonicalAdaptiveCells k F Q (Fintype.card ι)) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point p.1 p.2 = p.1 + 1 - p.2 ∧
      generalizedHammingWeight (nongapCode Q P hAJ.degree_eval hAJ.ne_point p.1) p.2 =
        Fintype.card ι - (p.1 + 1 - p.2) := by
  rcases (mem_postcanonicalAdaptiveCells_iff Q (Fintype.card ι) p).mp hp with ⟨hmem, hj_ge, hs_lo⟩
  rcases (mem_injectiveZeroDiagramFinset_iff_mem_injectiveZeroDiagramCells
    hAJ.isFunctionField Q (Fintype.card ι) p).mp hmem with ⟨hj_lt, _, hsj⟩
  have htail := postcanonical_adaptive_tail hAJ hj_ge hj_lt (ρ := p.1 + 1 - p.2) (by omega)
  rw [Nat.sub_sub_self hsj] at htail
  have hfin := finrank_nongapCode_of_lt_card hAJ hj_lt
  have hd := generalizedHammingWeight_nongapCode_eq_card_sub Q P hAJ.degree_eval hAJ.ne_point
    p.1 p.2 (by omega)
  exact ⟨htail, htail ▸ hd⟩

/-- For `2 g < n` at a rational place `Q`, the postcanonical adaptive tail determines at least
`C(n - 2 g + 1, 2)` cells in `injectiveZeroDiagramFinset Q n`. -/
theorem choose_le_card_postcanonicalAdaptiveCells {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {Q : Place k F} (hQ : Q.degree = 1) {n : ℕ}
    (hn : 2 * genus k F < n) :
    Nat.choose (n - 2 * genus k F + 1) 2 ≤ (postcanonicalAdaptiveCells k F Q n).card := by
  let rowSet : ℕ → Finset (ℕ × ℕ) := fun x ↦
    (Finset.Icc (genus k F + 1) (genus k F + x + 1)).map
      ⟨fun s ↦ (genus k F + x, s), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let degCells : Finset (ℕ × ℕ) := (Finset.range (n - 2 * genus k F)).biUnion rowSet
  have hsub : degCells ⊆ postcanonicalAdaptiveCells k F Q n := by
    rintro ⟨j₀, s₀⟩ hp
    rcases Finset.mem_biUnion.mp hp with ⟨x, hxR, hpx⟩
    rw [Finset.mem_range] at hxR
    rcases Finset.mem_map.mp hpx with ⟨s, hs, hps⟩
    rcases Prod.mk.inj hps with ⟨rfl, rfl⟩
    rw [Finset.mem_Icc] at hs
    have hng : Q.weierstrassNongap (genus k F + x) = 2 * genus k F + x := by
      rw [Q.weierstrassNongap_eq_genus_add hF hQ (Nat.le_add_right _ _)]; omega
    rw [mem_postcanonicalAdaptiveCells_iff,
      mem_injectiveZeroDiagramFinset_iff_mem_injectiveZeroDiagramCells hF,
      mem_injectiveZeroDiagramCells_iff]
    dsimp only
    have hx_le : x ≤ min (genus k F + x)
        (max (genus k F + x - genus k F) (gonality k F - 2)) :=
      le_min (Nat.le_add_left _ _) (le_trans (by omega) (le_max_left _ _))
    exact ⟨⟨by omega, by omega, hs.2⟩, by omega, by omega⟩
  have hcard : degCells.card = Nat.choose (n - 2 * genus k F + 1) 2 := by
    dsimp only [degCells]; rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun x ↦ x + 1) fun x _ ↦ by
        dsimp only [rowSet]; rw [Finset.card_map, Nat.card_Icc]; omega]
      exact sum_range_add_one_eq_choose _
    · intro x₁ _ x₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
      exact hne (by have := (Prod.mk.inj heq).1; omega)
  exact hcard ▸ Finset.card_le_card hsub

/-- The proportion `ρ_pc` of adaptive exact postcanonical cells inside the injective zero diagram
truncated at `n`. -/
noncomputable def postcanonicalDensity (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (n : ℕ) : ℝ :=
  ((postcanonicalAdaptiveCells k F Q n).card : ℝ) / ((injectiveZeroDiagramFinset Q n).card : ℝ)

/-- Definitional formula for `postcanonicalDensity`. -/
theorem postcanonicalDensity_def (k F : Type*) [Field k] [Field F] [Algebra k F]
    (Q : Place k F) (n : ℕ) :
    postcanonicalDensity k F Q n =
      ((postcanonicalAdaptiveCells k F Q n).card : ℝ) /
        ((injectiveZeroDiagramFinset Q n).card : ℝ) := rfl

/-- **Postcanonical density bounds**: for `2 g < n` at a rational place `Q`,
`((n - 2 g) (n - 2 g + 1)) / ((n - g) (n - g + 1)) ≤ ρ_pc ≤ 1`. -/
theorem postcanonicalDensity_ge {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {Q : Place k F} (hQ : Q.degree = 1) {n : ℕ}
    (hn : 2 * genus k F < n) :
    (((n : ℝ) - 2 * (genus k F : ℝ)) * ((n : ℝ) - 2 * (genus k F : ℝ) + 1)) /
        (((n : ℝ) - (genus k F : ℝ)) * ((n : ℝ) - (genus k F : ℝ) + 1)) ≤
      postcanonicalDensity k F Q n ∧ postcanonicalDensity k F Q n ≤ 1 := by
  have htot := card_injectiveZeroDiagramFinset hF hQ hn
  have hlo := choose_le_card_postcanonicalAdaptiveCells hF hQ hn
  have hhi := Finset.card_le_card (postcanonicalAdaptiveCells_subset k F Q n)
  have h2_num := two_mul_cast_choose_sub_add_one (by omega : 2 * genus k F ≤ n)
  push_cast at h2_num
  have h2_den := two_mul_cast_choose_sub_add_one (by omega : genus k F ≤ n)
  have hng_gt : (genus k F : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
  have hden_pos : 0 < ((n : ℝ) - (genus k F : ℝ)) * ((n : ℝ) - (genus k F : ℝ) + 1) :=
    mul_pos (by linarith) (by linarith)
  have hchoose_pos : 0 < (Nat.choose (n - genus k F + 1) 2 : ℝ) := by linarith
  rw [postcanonicalDensity_def, htot]
  refine ⟨?_, (div_le_one hchoose_pos).mpr (Nat.cast_le.mpr (htot ▸ hhi))⟩
  have hlo_r : (Nat.choose (n - 2 * genus k F + 1) 2 : ℝ) ≤
      ((postcanonicalAdaptiveCells k F Q n).card : ℝ) := Nat.cast_le.mpr hlo
  rw [div_le_div_iff₀ hden_pos hchoose_pos]; nlinarith

/-- **Half-coverage quadratic criterion**: for `2 g < n`, the lower bound
`((n - 2 g) (n - 2 g + 1)) / ((n - g) (n - g + 1))` exceeds `1 / 2` if and only if
`(6 g - 1 + √(8 g^2 + 1)) / 2 < n`. -/
theorem postcanonical_lower_bound_gt_half_iff {g n : ℕ} (hn : 2 * g < n) :
    (1 : ℝ) / 2 <
        (((n : ℝ) - 2 * (g : ℝ)) * ((n : ℝ) - 2 * (g : ℝ) + 1)) /
          (((n : ℝ) - (g : ℝ)) * ((n : ℝ) - (g : ℝ) + 1)) ↔
      (6 * (g : ℝ) - 1 + Real.sqrt (8 * (g : ℝ) ^ 2 + 1)) / 2 < (n : ℝ) := by
  have hgn_nonneg : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg g
  have h2g_lt : 2 * (g : ℝ) < (n : ℝ) := by
    have h := Nat.cast_lt (α := ℝ).mpr hn; push_cast at h; exact h
  set s : ℝ := Real.sqrt (8 * (g : ℝ) ^ 2 + 1)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 8 * (g : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hden_pos : 0 < ((n : ℝ) - (g : ℝ)) * ((n : ℝ) - (g : ℝ) + 1) :=
    mul_pos (by linarith) (by linarith)
  have hfact : 2 * (((n : ℝ) - 2 * (g : ℝ)) * ((n : ℝ) - 2 * (g : ℝ) + 1)) -
        ((n : ℝ) - (g : ℝ)) * ((n : ℝ) - (g : ℝ) + 1) =
      ((n : ℝ) - (6 * (g : ℝ) - 1 - s) / 2) * ((n : ℝ) - (6 * (g : ℝ) - 1 + s) / 2) := by
    nlinarith [hs_sq]
  have hr_minus_lt : 0 < (n : ℝ) - (6 * (g : ℝ) - 1 - s) / 2 := by
    have hle_sq : (2 * (g : ℝ) - 1) ^ 2 ≤ s ^ 2 := by nlinarith
    have hle_s : 2 * (g : ℝ) - 1 ≤ s := by nlinarith
    linarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hpos_right : 0 < (n : ℝ) - (6 * (g : ℝ) - 1 + s) / 2 :=
      (mul_pos_iff_of_pos_left hr_minus_lt).mp (by linarith [hfact])
    linarith
  · have hprod_pos := mul_pos hr_minus_lt (by linarith : 0 < (n : ℝ) - (6 * (g : ℝ) - 1 + s) / 2)
    linarith [hfact]

/-- For `1 ≤ g`, the half-coverage quadratic root satisfies
`(6 g - 1 + √(8 g^2 + 1)) / 2 < (3 + √2) g < 5 g`. -/
theorem postcanonical_half_coverage_root_lt_five_mul {g : ℕ} (hg : 1 ≤ g) :
    (6 * (g : ℝ) - 1 + Real.sqrt (8 * (g : ℝ) ^ 2 + 1)) / 2 < (3 + Real.sqrt 2) * (g : ℝ) ∧
      (3 + Real.sqrt 2) * (g : ℝ) < 5 * (g : ℝ) := by
  have hg_pos : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr hg
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_nonneg : 0 ≤ Real.sqrt (8 * (g : ℝ) ^ 2 + 1) := Real.sqrt_nonneg _
  have hs_sq : (Real.sqrt (8 * (g : ℝ) ^ 2 + 1)) ^ 2 = 8 * (g : ℝ) ^ 2 + 1 :=
    Real.sq_sqrt (by positivity)
  constructor
  · have hlt_sq : (Real.sqrt (8 * (g : ℝ) ^ 2 + 1)) ^ 2 <
        (2 * Real.sqrt 2 * (g : ℝ) + 1) ^ 2 := by
      nlinarith [hs_sq, hsqrt2_sq, mul_pos hsqrt2_pos (by linarith : (0 : ℝ) < (g : ℝ))]
    have hpos_rhs : 0 ≤ 2 * Real.sqrt 2 * (g : ℝ) + 1 := by positivity
    have hlt : Real.sqrt (8 * (g : ℝ) ^ 2 + 1) < 2 * Real.sqrt 2 * (g : ℝ) + 1 := by
      nlinarith [hlt_sq, hpos_rhs]
    nlinarith [hlt]
  · have hsqrt2_lt_two : Real.sqrt 2 < 2 := by nlinarith [hsqrt2_sq, Real.sqrt_nonneg 2]
    nlinarith

/-- **Linear half-coverage sufficiency**: whenever `5 g < n` at a rational place `Q`, the
postcanonical adaptive density strictly exceeds `1 / 2`. -/
theorem postcanonicalDensity_gt_half_of_five_mul_genus_lt {k F : Type*} [Field k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {Q : Place k F} (hQ : Q.degree = 1) {n : ℕ}
    (hn : 5 * genus k F < n) :
    (1 : ℝ) / 2 < postcanonicalDensity k F Q n := by
  have hn2g : 2 * genus k F < n := by omega
  refine lt_of_lt_of_le ((postcanonical_lower_bound_gt_half_iff hn2g).mpr ?_)
    (postcanonicalDensity_ge hF hQ hn2g).1
  have h5g : 5 * (genus k F : ℝ) < (n : ℝ) := by
    have h := Nat.cast_lt (α := ℝ).mpr hn; push_cast at h; exact h
  rcases Nat.eq_zero_or_pos (genus k F) with hg0 | hg_pos
  · rw [hg0] at h5g ⊢; norm_num at h5g ⊢; exact h5g
  · have hrt := postcanonical_half_coverage_root_lt_five_mul hg_pos; linarith

end PostcanonicalCoverage

/-! ### Global postcanonical staircase -/

section GlobalPostcanonicalStaircase

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [Fintype ι]
variable {Q : Place k F} {P : ι → Place k F}

/-- **Global postcanonical staircase**: in an AJ-Gorenstein triple with `2 g ≤ λ_j < |ι|`, if
`b ∈ Φ_X` satisfies `a_j ≤ b`, then for every `w` with `b - a_j ≤ w ≤ min (g - 1) (γ(F / k) - 2)`
and `a_j + w ≤ |ι| - 1` (which in particular forces `b ≤ |ι| - 1`), one has `M_{j, g - w} = a_j + w`
and `d_{g - w}(C_j) = |ι| - λ_j + 2 g - 2 - w`. -/
theorem global_postcanonical_staircase (hAJ : IsAJGorenstein k F Q P) {j b w : ℕ}
    (hj_ge : 2 * genus k F ≤ Q.weierstrassNongap j) (hj : Q.weierstrassNongap j < Fintype.card ι)
    (hb : b ∈ fullLevelSet hAJ.isFunctionField Q P) (hab : postcanonicalParam k F Q j ≤ b)
    (hw_lo : b - postcanonicalParam k F Q j ≤ w)
    (hw_hi : w ≤ min (genus k F - 1) (gonality k F - 2))
    (hw_card : postcanonicalParam k F Q j + w ≤ Fintype.card ι - 1) :
    zeroRowEntry Q P hAJ.degree_eval hAJ.ne_point j (genus k F - w) =
        postcanonicalParam k F Q j + w ∧
      generalizedHammingWeight (nongapCode Q P hAJ.degree_eval hAJ.ne_point j) (genus k F - w) =
        Fintype.card ι - Q.weierstrassNongap j + 2 * genus k F - 2 - w := by
  classical
  have hF := hAJ.isFunctionField
  have hg1 := hAJ.one_le_genus
  have hgon2 : 2 ≤ gonality k F := two_le_gonality_of_one_le_genus hF hg1
  obtain ⟨ha_eq, hng, _⟩ := postcanonicalParam_eq_sub_genus_add_two hAJ hj_ge
  set a := postcanonicalParam k F Q j
  obtain ⟨S, hSfull, hScard⟩ := hb
  have hcompl_card : w - (b - a) ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]; omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcompl_card
  have hdisj : Disjoint S T :=
    Finset.disjoint_left.mpr fun i hiS hiT ↦ (Finset.mem_sdiff.mp (hTS hiT)).2 hiS
  let U : Finset ι := S ∪ T
  have hUcard : U.card = a + w := by
    rw [Finset.card_union_of_disjoint hdisj, hScard, hTcard]; omega
  have hUdim : 1 ≤ (evalSubdivisor P U - onePointDivisor Q a).dim :=
    ((one_le_dim_evalSubdivisor_sub_iff_mem_fullSupportFamily hAJ hScard).mpr hSfull).trans
      (Divisor.dim_mono hF (sub_le_sub
        (by rw [evalSubdivisor_def, evalSubdivisor_def]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun i _ _ ↦ WeilDivisor.ofPoint_nonneg (P i))
        (by rw [onePointDivisor_def, onePointDivisor_def]
            exact zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg Q) (Nat.cast_le.mpr hab))))
  have hw_gon : w + 1 < higherGonality k F 1 := by
    rw [higherGonality_one hF hAJ.isIntegrallyClosedIn]
    have hw_g := (le_min_iff.mp hw_hi).2; omega
  have hw_gen : w ≤ genus k F - 1 := (le_min_iff.mp hw_hi).1
  have hM := postcanonical_residual_gonality_exactness hAJ hj_ge hj (m := 0) (w := w)
    (by omega) (by omega) (by omega) ⟨U, hUcard, hUdim⟩ hw_gon
  rw [Nat.add_zero] at hM
  have hfin := finrank_nongapCode_of_lt_card hAJ hj
  have hd := generalizedHammingWeight_nongapCode_eq_card_sub Q P hAJ.degree_eval hAJ.ne_point
    j (genus k F - w) (by omega)
  rw [hM, postcanonicalParam_def] at hd
  exact ⟨hM, by omega⟩

end GlobalPostcanonicalStaircase

end Papers.arxiv_2608_29508
