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

public import Papers.arxiv_2610_39434.CoefficientEstimate
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.FiniteAbelian.Duality

/-!
# Fourier Inversion and Subset Sum Estimates (`arXiv:2610.39434v1`)

This module formalizes Subsection 2.2 of Haojie Chen, Chuangqiang Hu, and Guorui Ma,
*Length Bounds for MDS Algebraic Geometry Codes of Arbitrary Positive Genus*
(`arXiv:2610.39434v1`), establishing Fourier inversion for `m`-element subset sums over finite
abelian groups together with quantitative equidistribution and positivity bounds.

## Main declarations

* `Papers.arxiv_2610_39434.subsetSumCount`, `Papers.arxiv_2610_39434.subsetSumCount_def`
* `Papers.arxiv_2610_39434.card_mul_subsetSumCount_eq_sum_char`
* `Papers.arxiv_2610_39434.abs_card_mul_subsetSumCount_div_choose_sub_one_le_of_forall`
* `Papers.arxiv_2610_39434.subsetSumCount_pos_of_forall_of_lt`

## Source correspondence

* Subsection 2.2 (`\eqref{eq:subset-count}`,
  `\eqref{eq:Fourier-inversion}`, `\eqref{eq:subset-bound}`, `\eqref{eq:subset-positivity}`):
  `subsetSumCount`, `card_mul_subsetSumCount_eq_sum_char`,
  `abs_card_mul_subsetSumCount_div_choose_sub_one_le_of_forall`,
  `subsetSumCount_pos_of_forall_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_39434

/-- Number of `m`-element subsets `T ⊆ S` whose elements sum to `b` in an additive
commutative group `A`. -/
noncomputable def subsetSumCount {A : Type*} [AddCommGroup A] (m : ℕ) (b : A)
    (S : Finset A) : ℕ :=
  let : DecidableEq A := Classical.decEq A
  ((S.powersetCard m).filter fun T ↦ ∑ a ∈ T, a = b).card

/-- Unfolding identity for `subsetSumCount`. -/
theorem subsetSumCount_def {A : Type*} [AddCommGroup A] (m : ℕ) (b : A) (S : Finset A)
    [DecidablePred (fun T : Finset A ↦ ∑ a ∈ T, a = b)] :
    subsetSumCount m b S = ((S.powersetCard m).filter fun T ↦ ∑ a ∈ T, a = b).card := by
  dsimp only [subsetSumCount]
  exact congrArg Finset.card (Finset.filter_congr_decidable (S.powersetCard m) _ _)

private lemma sum_char_eval_one {A : Type*} [AddCommGroup A] [Fintype A] :
    let inst : Fintype (Multiplicative A →* ℂˣ) := Fintype.ofFinite _
    ∑ χ ∈ @Finset.univ _ inst, ((χ (1 : Multiplicative A) : ℂˣ) : ℂ) =
      (Fintype.card A : ℂ) := by
  intro inst
  classical
  have hexp_ne : NeZero (Monoid.exponent (Multiplicative A)) := inferInstance
  have hroots : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative A)) :=
    IsSepClosed.hasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative A))
  simp only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard : Nat.card (Multiplicative A →* ℂˣ) = Nat.card (Multiplicative A) :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) ℂ
  simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative] at hcard
  exact_mod_cast hcard

private lemma sum_char_eval_ne_one {A : Type*} [AddCommGroup A] [Finite A]
    {g : Multiplicative A} (hg : g ≠ 1) :
    let inst : Fintype (Multiplicative A →* ℂˣ) := Fintype.ofFinite _
    ∑ χ ∈ @Finset.univ _ inst, ((χ g : ℂˣ) : ℂ) = 0 := by
  intro inst
  classical
  let _ : Fintype A := Fintype.ofFinite A
  have hexp_ne : NeZero (Monoid.exponent (Multiplicative A)) := inferInstance
  have hroots : HasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative A)) :=
    IsSepClosed.hasEnoughRootsOfUnity ℂ (Monoid.exponent (Multiplicative A))
  set H : Subgroup (Multiplicative A) := Subgroup.zpowers g
  have hH_nontriv : Nontrivial H := ⟨⟨1, H.one_mem⟩, ⟨⟨g, Subgroup.mem_zpowers g⟩, by
    intro h
    exact hg (Subtype.ext_iff.mp h).symm⟩⟩
  have hH_gt : 1 < Nat.card H := Finite.one_lt_card_iff_nontrivial.mpr hH_nontriv
  have hlag : Nat.card (Multiplicative A) =
      Nat.card (Multiplicative A ⧸ H) * Nat.card H :=
    H.card_eq_card_quotient_mul_card_subgroup
  have hquot_pos : 0 < Nat.card (Multiplicative A ⧸ H) := Nat.card_pos
  have hquot_lt : Nat.card (Multiplicative A ⧸ H) < Nat.card (Multiplicative A) := by
    calc Nat.card (Multiplicative A ⧸ H)
        = Nat.card (Multiplicative A ⧸ H) * 1 := (mul_one _).symm
      _ < Nat.card (Multiplicative A ⧸ H) * Nat.card H :=
          mul_lt_mul_of_pos_left hH_gt hquot_pos
      _ = Nat.card (Multiplicative A) := hlag.symm
  have hnot_le_pos :
      0 < Nat.card {φ : Multiplicative A →* ℂˣ // ¬H ≤ φ.ker} := by
    rw [CommGroup.card_monoidHom_not_le_ker ℂ H]
    omega
  obtain ⟨⟨ψ, hψ⟩⟩ := Nat.card_pos_iff.mp hnot_le_pos
  have hψg : ((ψ g : ℂˣ) : ℂ) ≠ 1 := by
    intro heq
    apply hψ
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    exact Units.ext heq
  have hshift :
      ∑ χ : Multiplicative A →* ℂˣ, ((χ g : ℂˣ) : ℂ) =
        ((ψ g : ℂˣ) : ℂ) * ∑ χ : Multiplicative A →* ℂˣ, ((χ g : ℂˣ) : ℂ) := by
    calc ∑ χ : Multiplicative A →* ℂˣ, ((χ g : ℂˣ) : ℂ)
        = ∑ χ : Multiplicative A →* ℂˣ, (((ψ * χ) g : ℂˣ) : ℂ) :=
            (Fintype.sum_equiv (Equiv.mulLeft ψ)
              (fun χ : Multiplicative A →* ℂˣ ↦ (((ψ * χ) g : ℂˣ) : ℂ))
              (fun χ : Multiplicative A →* ℂˣ ↦ ((χ g : ℂˣ) : ℂ))
              fun χ ↦ rfl).symm
      _ = ∑ χ : Multiplicative A →* ℂˣ, ((ψ g : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ) := by
            refine Finset.sum_congr rfl fun χ _ ↦ ?_
            simp only [MonoidHom.mul_apply, Units.val_mul]
      _ = ((ψ g : ℂˣ) : ℂ) * ∑ χ : Multiplicative A →* ℂˣ, ((χ g : ℂˣ) : ℂ) := by
            rw [Finset.mul_sum]
  have hzero : (((ψ g : ℂˣ) : ℂ) - 1) * ∑ χ : Multiplicative A →* ℂˣ, ((χ g : ℂˣ) : ℂ) = 0 := by
    linear_combination -hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hψg)

/-- Fourier inversion / character orthogonality identity for `m`-element subset sums:
`(|A| : ℂ) * subsetSumCount m b S = ∑ χ, χ (-b) * elemSymm S m (fun a ↦ χ a)`. -/
theorem card_mul_subsetSumCount_eq_sum_char {A : Type*} [AddCommGroup A] [Fintype A]
    (m : ℕ) (b : A) (S : Finset A) :
    let inst : Fintype (Multiplicative A →* ℂˣ) := Fintype.ofFinite _
    (Fintype.card A : ℂ) * (subsetSumCount m b S : ℂ) =
      ∑ χ ∈ @Finset.univ _ inst,
        ((χ (Multiplicative.ofAdd (-b)) : ℂˣ) : ℂ) *
          elemSymm S m (fun a ↦ ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)) := by
  intro inst
  classical
  have hterm : ∀ χ : Multiplicative A →* ℂˣ,
      ((χ (Multiplicative.ofAdd (-b)) : ℂˣ) : ℂ) *
          elemSymm S m (fun a ↦ ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)) =
        ∑ T ∈ S.powersetCard m,
          ((χ (Multiplicative.ofAdd (∑ a ∈ T, a - b)) : ℂˣ) : ℂ) := by
    intro χ
    rw [elemSymm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hprod : ∏ a ∈ T, ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ) =
        ((χ (Multiplicative.ofAdd (∑ a ∈ T, a)) : ℂˣ) : ℂ) := by
      rw [ofAdd_sum, map_prod]
      change ∏ a ∈ T, (Units.coeHom ℂ) (χ (Multiplicative.ofAdd a)) =
        (Units.coeHom ℂ) (∏ a ∈ T, χ (Multiplicative.ofAdd a))
      rw [map_prod]
    rw [hprod, ← Units.val_mul, ← map_mul, ← ofAdd_add, neg_add_eq_sub]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ T ∈ S.powersetCard m,
      (∑ χ : Multiplicative A →* ℂˣ,
          ((χ (Multiplicative.ofAdd (∑ a ∈ T, a - b)) : ℂˣ) : ℂ)) =
        if ∑ a ∈ T, a = b then (Fintype.card A : ℂ) else 0 := by
    intro T _
    split_ifs with hsum
    · have h1 : Multiplicative.ofAdd (∑ a ∈ T, a - b) = 1 :=
        ofAdd_eq_one.mpr (sub_eq_zero.mpr hsum)
      rw [h1]
      exact sum_char_eval_one
    · have hne1 : Multiplicative.ofAdd (∑ a ∈ T, a - b) ≠ 1 := by
        rwa [ne_eq, ofAdd_eq_one, sub_eq_zero]
      exact sum_char_eval_ne_one hne1
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    subsetSumCount_def, mul_comm]

private lemma elemSymm_subtype_eq {A : Type*} (S : Finset A) (m : ℕ) (f : A → ℂ) :
    elemSymm S m f = elemSymm (Finset.univ : Finset ↥S) m (fun a ↦ f a.1) := by
  rw [elemSymm_def, elemSymm_def]
  have huniv : (Finset.univ : Finset ↥S).map (Function.Embedding.subtype _) = S := by
    ext a
    simp
  conv_lhs => rw [← huniv, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp

private lemma norm_char_ofAdd_eq_one {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (χ : Multiplicative A →* ℂˣ) (a : A) :
    ‖((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖ = 1 := by
  have hpow : ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ) ^ Fintype.card A = 1 := by
    have h1 : (Multiplicative.ofAdd a) ^ Fintype.card A = 1 := by
      have hpow_g : (Multiplicative.ofAdd a) ^ Fintype.card (Multiplicative A) = 1 :=
        pow_card_eq_one
      simpa [Fintype.card_multiplicative] using hpow_g
    calc ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ) ^ Fintype.card A
        = ((χ ((Multiplicative.ofAdd a) ^ Fintype.card A) : ℂˣ) : ℂ) := by
            rw [← Units.val_pow_eq_pow_val, ← map_pow]
      _ = 1 := by rw [h1, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow (by omega)

private lemma norm_char_mul_elemSymm_le {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) {S : Finset A} {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ S.card - 1)
    (b : A) {M : ℝ} (χ : Multiplicative A →* ℂˣ)
    (hMχ : ‖∑ a ∈ S, ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖ ≤ M) :
    ‖((χ (Multiplicative.ofAdd (-b)) : ℂˣ) : ℂ) *
        elemSymm S m (fun a ↦ ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ))‖ ≤
      (Nat.choose S.card m : ℝ) * ((S.card : ℝ) + 1) *
        Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
          ((S.card : ℝ) - M)) := by
  rw [norm_mul, norm_char_ofAdd_eq_one hA χ (-b), one_mul]
  set z : ↥S → ℂ := fun a ↦ ((χ (Multiplicative.ofAdd a.1) : ℂˣ) : ℂ)
  have hz : ∀ a : ↥S, ‖z a‖ = 1 := fun a ↦ norm_char_ofAdd_eq_one hA χ a.1
  have hmn_coe : m ≤ Fintype.card ↥S - 1 := by simpa [Fintype.card_coe] using hmn
  have hbound := norm_elemSymm_le hz hm1 hmn_coe
  rw [← elemSymm_subtype_eq S m (fun a ↦ ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ))] at hbound
  simp only [Fintype.card_coe] at hbound
  have hsum_coe : ∑ a : ↥S, z a = ∑ a ∈ S, ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ) := by
    simpa [z] using Finset.sum_coe_sort S (fun a ↦ ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ))
  rw [hsum_coe] at hbound
  have hsub : (S.card : ℝ) - M ≤
      (S.card : ℝ) - ‖∑ a ∈ S, ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖ :=
    sub_le_sub_left hMχ _
  have hexp_arg :
      -((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
          ((S.card : ℝ) - ‖∑ a ∈ S, ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖) ≤
        -((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
          ((S.card : ℝ) - M) := by
    have hfac_nonneg : 0 ≤ (m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2 := by positivity
    nlinarith
  have hexp_le :
      Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
          ((S.card : ℝ) - ‖∑ a ∈ S, ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖)) ≤
        Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
          ((S.card : ℝ) - M)) :=
    Real.exp_le_exp.mpr hexp_arg
  exact hbound.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-- Quantitative equidistribution estimate for `m`-element subset sums in a finite abelian group
`A`: if every nontrivial character `χ` of `A` satisfies `‖∑ a ∈ S, χ a‖ ≤ M`, then
`|(Fintype.card A) * subsetSumCount m b S / Nat.choose S.card m - 1|` is at most
`(Fintype.card A - 1) * (S.card + 1) * exp (- (m * (S.card - m) / S.card ^ 2) * (S.card - M))`. -/
theorem abs_card_mul_subsetSumCount_div_choose_sub_one_le_of_forall {A : Type*}
    [AddCommGroup A] [Fintype A] (hA : 2 ≤ Fintype.card A) {S : Finset A} {m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ S.card - 1) (b : A) {M : ℝ}
    (hM : ∀ χ : Multiplicative A →* ℂˣ, χ ≠ 1 →
      ‖∑ a ∈ S, ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖ ≤ M) :
    |(Fintype.card A : ℝ) * (subsetSumCount m b S : ℝ) / (Nat.choose S.card m : ℝ) - 1| ≤
      ((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1) *
        Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
          ((S.card : ℝ) - M)) := by
  let inst : Fintype (Multiplicative A →* ℂˣ) := Fintype.ofFinite _
  classical
  have hfour := card_mul_subsetSumCount_eq_sum_char m b S
  change (Fintype.card A : ℂ) * (subsetSumCount m b S : ℂ) =
    ∑ χ : Multiplicative A →* ℂˣ,
      ((χ (Multiplicative.ofAdd (-b)) : ℂˣ) : ℂ) *
        elemSymm S m (fun a ↦ ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)) at hfour
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Multiplicative A →* ℂˣ))
    (fun χ ↦ ((χ (Multiplicative.ofAdd (-b)) : ℂˣ) : ℂ) *
      elemSymm S m (fun a ↦ ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)))
    (Finset.mem_univ (1 : Multiplicative A →* ℂˣ))
  have htriv :
      (((1 : Multiplicative A →* ℂˣ) (Multiplicative.ofAdd (-b)) : ℂˣ) : ℂ) *
          elemSymm S m
            (fun a ↦ (((1 : Multiplicative A →* ℂˣ) (Multiplicative.ofAdd a) : ℂˣ) : ℂ)) =
        (Nat.choose S.card m : ℂ) := by
    simp [elemSymm_def, Finset.card_powersetCard]
  have hdiff :
      (Fintype.card A : ℂ) * (subsetSumCount m b S : ℂ) - (Nat.choose S.card m : ℂ) =
        ∑ χ ∈ Finset.univ.erase (1 : Multiplicative A →* ℂˣ),
          ((χ (Multiplicative.ofAdd (-b)) : ℂˣ) : ℂ) *
            elemSymm S m (fun a ↦ ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)) := by
    rw [hfour, ← hsplit, htriv]
    ring
  have herase_card :
      ((Finset.univ.erase (1 : Multiplicative A →* ℂˣ)).card : ℝ) =
        (Fintype.card A : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hcard : Nat.card (Multiplicative A →* ℂˣ) = Nat.card (Multiplicative A) :=
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative A) ℂ
    simp only [Nat.card_eq_fintype_card, Fintype.card_multiplicative] at hcard
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  have hnorm_diff :
      ‖(Fintype.card A : ℂ) * (subsetSumCount m b S : ℂ) - (Nat.choose S.card m : ℂ)‖ ≤
        ((Fintype.card A : ℝ) - 1) * (Nat.choose S.card m : ℝ) * ((S.card : ℝ) + 1) *
          Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
            ((S.card : ℝ) - M)) := by
    rw [hdiff]
    calc ‖∑ χ ∈ Finset.univ.erase (1 : Multiplicative A →* ℂˣ),
            ((χ (Multiplicative.ofAdd (-b)) : ℂˣ) : ℂ) *
              elemSymm S m (fun a ↦ ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ))‖
        ≤ ∑ χ ∈ Finset.univ.erase (1 : Multiplicative A →* ℂˣ),
            ‖((χ (Multiplicative.ofAdd (-b)) : ℂˣ) : ℂ) *
              elemSymm S m (fun a ↦ ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : Multiplicative A →* ℂˣ),
            (Nat.choose S.card m : ℝ) * ((S.card : ℝ) + 1) *
              Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
                ((S.card : ℝ) - M)) :=
          Finset.sum_le_sum fun χ hχ ↦
            norm_char_mul_elemSymm_le hA hm1 hmn b χ (hM χ (Finset.ne_of_mem_erase hχ))
      _ = ((Fintype.card A : ℝ) - 1) * (Nat.choose S.card m : ℝ) * ((S.card : ℝ) + 1) *
            Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
              ((S.card : ℝ) - M)) := by
          rw [Finset.sum_const, nsmul_eq_mul, herase_card]
          ring
  have hnorm_real :
      ‖(Fintype.card A : ℂ) * (subsetSumCount m b S : ℂ) - (Nat.choose S.card m : ℂ)‖ =
        |(Fintype.card A : ℝ) * (subsetSumCount m b S : ℝ) - (Nat.choose S.card m : ℝ)| := by
    have hcast :
        (Fintype.card A : ℂ) * (subsetSumCount m b S : ℂ) - (Nat.choose S.card m : ℂ) =
          (((Fintype.card A : ℝ) * (subsetSumCount m b S : ℝ) -
            (Nat.choose S.card m : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hchoose_pos : (0 : ℝ) < Nat.choose S.card m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hdiv_abs :
      |(Fintype.card A : ℝ) * (subsetSumCount m b S : ℝ) / (Nat.choose S.card m : ℝ) - 1| =
        |(Fintype.card A : ℝ) * (subsetSumCount m b S : ℝ) - (Nat.choose S.card m : ℝ)| /
          (Nat.choose S.card m : ℝ) := by
    have hsub_eq :
        (Fintype.card A : ℝ) * (subsetSumCount m b S : ℝ) / (Nat.choose S.card m : ℝ) - 1 =
          ((Fintype.card A : ℝ) * (subsetSumCount m b S : ℝ) - (Nat.choose S.card m : ℝ)) /
            (Nat.choose S.card m : ℝ) := by
      field_simp
    rw [hsub_eq, abs_div, abs_of_pos hchoose_pos]
  rw [hdiv_abs, ← hnorm_real]
  calc ‖(Fintype.card A : ℂ) * (subsetSumCount m b S : ℂ) - (Nat.choose S.card m : ℂ)‖ /
        (Nat.choose S.card m : ℝ)
      ≤ (((Fintype.card A : ℝ) - 1) * (Nat.choose S.card m : ℝ) * ((S.card : ℝ) + 1) *
          Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
            ((S.card : ℝ) - M))) / (Nat.choose S.card m : ℝ) :=
        div_le_div_of_nonneg_right hnorm_diff hchoose_pos.le
    _ = ((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1) *
          Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
            ((S.card : ℝ) - M)) := by
        field_simp

/-- Positivity of `subsetSumCount m b S` under the logarithmic character-sum threshold:
if every nontrivial character `χ` of `A` satisfies `‖∑ a ∈ S, χ a‖ ≤ M` and
`log ((|A| - 1) * (|S| + 1)) < (m * (|S| - m) / |S| ^ 2) * (|S| - M)`, then
`0 < subsetSumCount m b S`. -/
theorem subsetSumCount_pos_of_forall_of_lt {A : Type*} [AddCommGroup A] [Fintype A]
    (hA : 2 ≤ Fintype.card A) {S : Finset A} {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ S.card - 1)
    (b : A) {M : ℝ}
    (hM : ∀ χ : Multiplicative A →* ℂˣ, χ ≠ 1 →
      ‖∑ a ∈ S, ((χ (Multiplicative.ofAdd a) : ℂˣ) : ℂ)‖ ≤ M)
    (hlog : Real.log (((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1)) <
      ((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) * ((S.card : ℝ) - M)) :
    0 < subsetSumCount m b S := by
  have hA_gt : (0 : ℝ) < (Fintype.card A : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ Fintype.card A := Nat.cast_le.mpr hA
    linarith
  have hC_pos : (0 : ℝ) < ((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1) := by positivity
  have hexp_lt :
      Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) * ((S.card : ℝ) - M)) <
        (((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1))⁻¹ := by
    have hneg :
        -((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) * ((S.card : ℝ) - M) <
          -Real.log (((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1)) := by
      linarith
    calc Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) * ((S.card : ℝ) - M))
        < Real.exp (-Real.log (((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1))) :=
          Real.exp_lt_exp.mpr hneg
      _ = (((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1))⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hC_pos]
  have hrhs_lt :
      ((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1) *
          Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
            ((S.card : ℝ) - M)) < 1 := by
    calc ((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1) *
          Real.exp (-((m : ℝ) * ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ^ 2) *
            ((S.card : ℝ) - M))
        < ((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1) *
            (((Fintype.card A : ℝ) - 1) * ((S.card : ℝ) + 1))⁻¹ :=
          mul_lt_mul_of_pos_left hexp_lt hC_pos
      _ = 1 := mul_inv_cancel₀ hC_pos.ne'
  have habs_lt :
      |(Fintype.card A : ℝ) * (subsetSumCount m b S : ℝ) / (Nat.choose S.card m : ℝ) - 1| < 1 :=
    (abs_card_mul_subsetSumCount_div_choose_sub_one_le_of_forall hA hm1 hmn b hM).trans_lt hrhs_lt
  by_contra hzero
  simp only [not_lt, Nat.le_zero] at hzero
  rw [hzero] at habs_lt
  norm_num at habs_lt

end Papers.arxiv_2610_39434
