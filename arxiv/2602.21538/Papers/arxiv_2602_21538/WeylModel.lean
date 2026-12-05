module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendry M. Lim, "Normal-ordered equivalent
   of the Weyl ordering of $\hat{q}^j \hat{p}^k$", arXiv:2602.21538 (v1),
   https://arxiv.org/abs/2602.21538v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
public import Papers.arxiv_2602_21538.Defs

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forced-Ordering Equivalences and Canonical Weyl Algebra Realization

This module proves the equivalence between distinct-word and forced-ordering Weyl averages
(`§2.3`) and constructs the canonical realization in `WeylAlgebra ℂ Unit`:

- **Forced-ordering equivalence**: `weylForcedSum_two_one` (`\hat{q}^2\hat{p}` example),
  `weylOrderForced_eq_weylOrderDistinct` (Eq. (148)), and `weylOrderForced_eq_ladderSignProduct`
  (general `0 < \hbar` and natural-units `ℏ = 1` forms of Eq. (150)).
- **Canonical `WeylAlgebra ℂ Unit` realization**: `weylAnnihilation`, `weylCreation`, `weylQ`,
  `weylP`, the harmonic-oscillator involution `weylStar`, PBW linear independence of
  normal-ordered monomials (`pbw_normalMonomial_linearIndependent`), non-vacuity
  (`canonical_pair_inhabited_nondegenerate`), and a counterexample at `ℏ = 2`, `(j, k) = (1, 0)`
  (`weylOrderForced_hbar_two_ne_unit_formula`) to literal Eqs. (150)/(199) without
  `\hbar^{(j+k)/2}`.

## Main declarations

- `Papers.arxiv_2602_21538.weylOrderForced_eq_weylOrderDistinct`,
  `Papers.arxiv_2602_21538.weylOrderForced_eq_ladderSignProduct`: equivalence of Weyl-ordering
  averages and ladder-sign expansion.
- `Papers.arxiv_2602_21538.weylAnnihilation`, `Papers.arxiv_2602_21538.weylCreation`,
  `Papers.arxiv_2602_21538.weylQ`, `Papers.arxiv_2602_21538.weylP`,
  `Papers.arxiv_2602_21538.weylStar`: canonical Weyl algebra operators and adjoint.
- `Papers.arxiv_2602_21538.pbw_normalMonomial_linearIndependent`,
  `Papers.arxiv_2602_21538.canonical_pair_inhabited_nondegenerate`,
  `Papers.arxiv_2602_21538.weylOrderForced_hbar_two_ne_unit_formula`: PBW independence,
  non-vacuity witness, and `ℏ = 2` counterexample.

## Source correspondence

- `preprint_1.tex:141,148-152` — `weylForcedSum_two_one`, `weylOrderForced_eq_weylOrderDistinct`,
  `weylOrderForced_eq_ladderSignProduct`.
- `preprint_1.tex:91,135-137,218` — `weylAnnihilation`, `weylCreation`, `weylQ`, `weylP`,
  `weylStar`, `weylStar_weylQ`, `weylStar_weylP`.

## Formalization Notes

- Eqs. (150), (156), (199) (`preprint_1.tex:150,156,199`) omit `\hbar^{(j+k)/2}` after introducing
  `\hat{a} = (\hat{q} + i\hat{p})/\sqrt{2\hbar}` (`preprint_1.tex:135`); refuted for `ℏ = 2`,
  `(j, k) = (1, 0)` in `weylOrderForced_hbar_two_ne_unit_formula` and repaired via general `0 < ℏ`
  scaling / natural units `ℏ = 1`.
-/

public section

namespace Papers.arxiv_2602_21538

open scoped Nat

/-! ### 1. Equivalence of Forced and Distinct Weyl Orderings -/

section ForcedEquivalences

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Explicit forced-ordering sum for `(j, k) = (2, 1)`:
`∑ σ (q^2 p)_σ = 2 • (q * q * p + q * p * q + p * q * q)`. -/
theorem weylForcedSum_two_one (q p : A) :
    weylForcedSum q p 2 1 = (2 : ℂ) • (q * q * p + q * p * q + p * q * q) := by
  classical
  have huniv :
      (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
          Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by
    decide
  rw [weylForcedSum_def]
  simp only [forcedWord_def, stdOp_def]
  rw [huniv]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
    Function.comp_apply, Equiv.swap_apply_def, Fin.isValue]
  norm_num
  simp only [mul_assoc, two_smul]
  abel

private lemma list_map_smul_prod {B : Type*} [Ring B] [Algebra ℂ B]
    {ι : Type*} (l : List ι) (c : ι → ℂ) (f : ι → B) :
    (l.map fun r ↦ c r • f r).prod = (l.map c).prod • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons r tl ih =>
    simp only [List.map_cons, List.prod_cons, ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul]
    rw [mul_comm (List.map c tl).prod (c r)]

private def permFilterEquiv (j k : ℕ) (S : Finset (Fin (j + k))) :
    {σ : Equiv.Perm (Fin (j + k)) //
        Finset.univ.filter (fun r ↦ (σ r : ℕ) < j) = S} ≃
      (S ≃ {r : Fin (j + k) | (r : ℕ) < j}) ×
        ((Sᶜ : Finset (Fin (j + k))) ≃ {r : Fin (j + k) | ¬ (r : ℕ) < j}) where
  toFun := fun ⟨σf, hσf⟩ ↦
    ( { toFun := fun r ↦
          ⟨σf r, by
            have hr : r.1 ∈ Finset.univ.filter (fun x ↦ (σf x : ℕ) < j) := by
              rw [hσf]; exact r.2
            exact (Finset.mem_filter.mp hr).2⟩
        invFun := fun y ↦
          ⟨σf.symm y.1, by
            have hy : (σf (σf.symm y.1) : ℕ) < j := by
              rw [Equiv.apply_symm_apply]
              exact y.2
            have hmem : σf.symm y.1 ∈ Finset.univ.filter (fun x ↦ (σf x : ℕ) < j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
            simpa [hσf] using hmem⟩
        left_inv := fun r ↦ Subtype.ext (σf.symm_apply_apply r.1)
        right_inv := fun y ↦ Subtype.ext (σf.apply_symm_apply y.1) },
      { toFun := fun r ↦
          ⟨σf r, by
            have hr : r.1 ∉ S := Finset.mem_compl.mp r.2
            intro hlt
            have hmem : r.1 ∈ Finset.univ.filter (fun x ↦ (σf x : ℕ) < j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            rw [hσf] at hmem
            exact hr hmem⟩
        invFun := fun y ↦
          ⟨σf.symm y.1, by
            rw [Finset.mem_compl]
            intro hmem
            rw [← hσf, Finset.mem_filter] at hmem
            have hy : (y.1 : ℕ) < j := by
              simpa [Equiv.apply_symm_apply] using hmem.2
            exact y.2 hy⟩
        left_inv := fun r ↦ Subtype.ext (σf.symm_apply_apply r.1)
        right_inv := fun y ↦ Subtype.ext (σf.apply_symm_apply y.1) } )
  invFun fg := by
    classical
    refine ⟨
      { toFun := fun r ↦
          if hr : r ∈ S then (fg.1 ⟨r, hr⟩).1
          else (fg.2 ⟨r, Finset.mem_compl.mpr hr⟩).1
        invFun := fun y ↦
          if hy : (y : ℕ) < j then (fg.1.symm ⟨y, hy⟩).1
          else (fg.2.symm ⟨y, hy⟩).1
        left_inv := fun r ↦ by
          by_cases hr : r ∈ S
          · have hy : ((fg.1 ⟨r, hr⟩).1 : ℕ) < j := (fg.1 ⟨r, hr⟩).2
            simp [hr, hy]
          · have hy : ¬ ((fg.2 ⟨r, Finset.mem_compl.mpr hr⟩).1 : ℕ) < j :=
              (fg.2 ⟨r, Finset.mem_compl.mpr hr⟩).2
            simp [hr, hy]
        right_inv := fun y ↦ by
          by_cases hy : (y : ℕ) < j
          · have hr : (fg.1.symm ⟨y, hy⟩).1 ∈ S := (fg.1.symm ⟨y, hy⟩).2
            simp [hy, hr]
          · have hr : (fg.2.symm ⟨y, hy⟩).1 ∉ S :=
              Finset.mem_compl.mp (fg.2.symm ⟨y, hy⟩).2
            simp [hy, hr] }, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_fn_mk]
    split_ifs with hr
    · exact iff_of_true (fg.1 ⟨r, hr⟩).2 hr
    · exact iff_of_false (fg.2 ⟨r, Finset.mem_compl.mpr hr⟩).2 hr
  left_inv σ := by
    ext r
    simp only [Equiv.coe_fn_mk]
    split_ifs with hr <;> rfl
  right_inv fg := by
    ext x
    · simp only [Equiv.coe_fn_mk, Subtype.coe_eta]
      split_ifs with hx
      · rfl
      · exact (hx x.2).elim
    · simp only [Equiv.coe_fn_mk, Subtype.coe_eta]
      split_ifs with hx
      · exact (Finset.mem_compl.mp x.2 hx).elim
      · rfl

private lemma card_perm_filter_eq (j k : ℕ) (S : Finset (Fin (j + k))) (hS : S.card = j) :
    Fintype.card {σ : Equiv.Perm (Fin (j + k)) //
        Finset.univ.filter (fun r ↦ (σ r : ℕ) < j) = S} =
      j.factorial * k.factorial := by
  classical
  let Aset : Finset (Fin (j + k)) := Finset.univ.filter (fun r ↦ (r : ℕ) < j)
  have hAcard : Aset.card = j := by
    have hbij : Aset = Finset.image (Fin.castAdd k) Finset.univ := by
      ext r
      simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.castAdd_injective j k), Finset.card_fin]
  have hSc_card : Sᶜ.card = k := by
    have := Finset.card_compl S
    rw [Fintype.card_fin, hS] at this
    omega
  have hAset_type : Fintype.card {r : Fin (j + k) | (r : ℕ) < j} = j := by
    have heqv : {r : Fin (j + k) | (r : ℕ) < j} ≃ Aset :=
      Equiv.subtypeEquivRight fun r ↦ by simp [Aset]
    rw [Fintype.card_congr heqv, Fintype.card_coe, hAcard]
  have hAc_type : Fintype.card {r : Fin (j + k) | ¬ (r : ℕ) < j} = k := by
    have heqv : {r : Fin (j + k) | ¬ (r : ℕ) < j} ≃ (Asetᶜ : Finset (Fin (j + k))) :=
      Equiv.subtypeEquivRight fun r ↦ by simp [Aset]
    rw [Fintype.card_congr heqv, Fintype.card_coe]
    have := Finset.card_compl Aset
    rw [Fintype.card_fin, hAcard] at this
    omega
  have hS_type : Fintype.card S = j := by rw [Fintype.card_coe, hS]
  have hSc_type : Fintype.card (Sᶜ : Finset (Fin (j + k))) = k := by
    rw [Fintype.card_coe, hSc_card]
  have he1 : S ≃ {r : Fin (j + k) | (r : ℕ) < j} :=
    Fintype.equivOfCardEq (hS_type.trans hAset_type.symm)
  have he2 : (Sᶜ : Finset (Fin (j + k))) ≃ {r : Fin (j + k) | ¬ (r : ℕ) < j} :=
    Fintype.equivOfCardEq (hSc_type.trans hAc_type.symm)
  rw [Fintype.card_congr (permFilterEquiv j k S), Fintype.card_prod]
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl S) he1.symm), Fintype.card_perm, hS_type]
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Sᶜ : Finset _)) he2.symm),
    Fintype.card_perm, hSc_type]

/-- Equivalence between forced-ordering average and distinct-ordering average (`Eq. (148)`). -/
theorem weylOrderForced_eq_weylOrderDistinct (q p : A) (j k : ℕ) :
    weylOrderForced q p j k = weylOrderDistinct q p j k := by
  classical
  rw [weylOrderForced_def, weylOrderDistinct_def, weylForcedSum_def]
  have hfiber :
      (∑ σ : Equiv.Perm (Fin (j + k)), forcedWord q p j k σ) =
        ∑ S ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard j,
          (j.factorial * k.factorial) • weylDistinctWord q p j k S := by
    have hmap : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (j + k)))),
        Finset.univ.filter (fun r ↦ (σ r : ℕ) < j) ∈
          (Finset.univ : Finset (Fin (j + k))).powersetCard j := by
      intro σ _
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hbi : Finset.univ.filter (fun r ↦ (σ r : ℕ) < j) =
          (Finset.univ.filter (fun r : Fin (j + k) ↦ (r : ℕ) < j)).map
            σ.symm.toEmbedding := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        exact ⟨fun h ↦ ⟨σ r, h, σ.symm_apply_apply r⟩,
          fun ⟨y, hy, hyr⟩ ↦ by simpa [← hyr] using hy⟩
      rw [hbi, Finset.card_map]
      have hbij : Finset.univ.filter (fun r : Fin (j + k) ↦ (r : ℕ) < j) =
          Finset.image (Fin.castAdd k) Finset.univ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
      rw [hbij, Finset.card_image_of_injective _ (Fin.castAdd_injective j k), Finset.card_fin]
    have hfw := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin (j + k))).powersetCard j)
      (g := fun σ : Equiv.Perm (Fin (j + k)) ↦ Finset.univ.filter (fun r ↦ (σ r : ℕ) < j))
      hmap (fun σ ↦ forcedWord q p j k σ)
    rw [← hfw]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (j + k)) ↦
        Finset.univ.filter (fun r ↦ (σ r : ℕ) < j) = S),
        forcedWord q p j k σ = weylDistinctWord q p j k S := by
      intro σ hσ
      have heq : Finset.univ.filter (fun r ↦ (σ r : ℕ) < j) = S :=
        (Finset.mem_filter.mp hσ).2
      rw [forcedWord_def, weylDistinctWord_def]
      congr 1
      refine List.map_congr_left fun r _ ↦ ?_
      simp [stdOp_def, ← heq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const]
    have hcard_eq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (j + k)) ↦
        Finset.univ.filter (fun r ↦ (σ r : ℕ) < j) = S)).card =
        j.factorial * k.factorial := by
      rw [← Fintype.card_coe]
      have heqv : {σ : Equiv.Perm (Fin (j + k)) //
          σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (j + k)) ↦
            Finset.univ.filter (fun r ↦ (σ r : ℕ) < j) = S)} ≃
          {σ : Equiv.Perm (Fin (j + k)) //
            Finset.univ.filter (fun r ↦ (σ r : ℕ) < j) = S} :=
        Equiv.subtypeEquivRight fun σ ↦ by simp
      rw [Fintype.card_congr heqv, card_perm_filter_eq j k S hScard]
    rw [hcard_eq]
  rw [hfiber, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have hchoose : (j + k).factorial = (j + k).choose j * (j.factorial * k.factorial) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
    rw [Nat.add_sub_cancel_left] at this
    rw [← this]
    ring
  have hj_ne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcast : ((j + k).factorial : ℂ) =
      ((j + k).choose j : ℂ) * ((j.factorial : ℂ) * (k.factorial : ℂ)) := by
    exact_mod_cast hchoose
  rw [Nat.cast_mul, hcast, mul_inv, mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero hj_ne hk_ne), mul_one]

/-- Exact general-`ℏ` expression of `\hat{S}_{jk}` in terms of `ladderSignProduct`
(repairing Eq. (150) with the missing `\hbar^{(j+k)/2}` factor). -/
theorem weylOrderForced_eq_ladderSignProduct {ℏ : ℝ} (hℏ : 0 < ℏ) (q p : A) (j k : ℕ) :
    weylOrderForced q p j k =
      (((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k) /
          ((Real.sqrt 2 : ℂ) ^ (j + k) * ((j + k).factorial : ℂ))) •
        ∑ σ : Equiv.Perm (Fin (j + k)),
          ladderSignProduct (annihilationOfQP ℏ q p) (creationOfQP ℏ q p) j k σ := by
  classical
  let a := annihilationOfQP ℏ q p
  let aDag := creationOfQP ℏ q p
  have hq : q = (Real.sqrt (ℏ / 2) : ℂ) • (aDag + a) := by
    simpa [qOfLadder_def, a, aDag] using q_eq_of_annihilation_creation hℏ q p
  have hp : p = (Complex.I * (Real.sqrt (ℏ / 2) : ℂ)) • (aDag - a) := by
    simpa [pOfLadder_def, a, aDag] using p_eq_of_annihilation_creation hℏ q p
  have hsqrt : (Real.sqrt (ℏ / 2) : ℂ) = (Real.sqrt ℏ : ℂ) / (Real.sqrt 2 : ℂ) := by
    have hr : Real.sqrt (ℏ / 2) = Real.sqrt ℏ / Real.sqrt 2 := Real.sqrt_div hℏ.le 2
    exact_mod_cast hr
  have hterm : ∀ σ : Equiv.Perm (Fin (j + k)),
      forcedWord q p j k σ =
        (((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k) / (Real.sqrt 2 : ℂ) ^ (j + k)) •
          ladderSignProduct a aDag j k σ := by
    intro σ
    rw [forcedWord_def, ladderSignProduct_def]
    let c : Fin (j + k) → ℂ := fun r ↦
      if (σ r : ℕ) < j then (Real.sqrt (ℏ / 2) : ℂ) else Complex.I * (Real.sqrt (ℏ / 2) : ℂ)
    have hrewrite :
        (List.finRange (j + k)).map (fun r ↦ stdOp q p j k (σ r)) =
          (List.finRange (j + k)).map
            (fun r ↦ c r • (aDag + stdSign j k (σ r) • a)) := by
      refine List.map_congr_left fun r _ ↦ ?_
      rw [stdOp_def, stdSign_def]
      split_ifs with hlt
      · simp only [c, hlt, ↓reduceIte, one_smul, hq]
      · simp only [c, hlt, ↓reduceIte, neg_smul, one_smul, ← sub_eq_add_neg, hp]
    rw [hrewrite, list_map_smul_prod]
    congr 1
    have hprod_split :
        ((List.finRange (j + k)).map c).prod =
          (∏ r : Fin (j + k), (Real.sqrt (ℏ / 2) : ℂ)) *
            ∏ r : Fin (j + k), if (σ r : ℕ) < j then (1 : ℂ) else Complex.I := by
      rw [← Fin.prod_univ_def]
      have hcfun : ∀ r : Fin (j + k),
          c r = (Real.sqrt (ℏ / 2) : ℂ) * if (σ r : ℕ) < j then 1 else Complex.I := by
        intro r
        simp only [c]
        split_ifs <;> ring
      simp_rw [hcfun, Finset.prod_mul_distrib]
    have hcount :
        (Finset.univ.filter (fun r : Fin (j + k) ↦ ¬ (σ r : ℕ) < j)).card = k := by
      have hbij : Finset.univ.filter (fun r : Fin (j + k) ↦ ¬ (σ r : ℕ) < j) =
          (Finset.univ.filter (fun r : Fin (j + k) ↦ ¬ (r : ℕ) < j)).map
            σ.symm.toEmbedding := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding]
        exact ⟨fun h ↦ ⟨σ r, h, σ.symm_apply_apply r⟩,
          fun ⟨y, hy, hyr⟩ ↦ by simpa [← hyr] using hy⟩
      rw [hbij, Finset.card_map]
      have hcompl :
          Finset.univ.filter (fun r : Fin (j + k) ↦ ¬ (r : ℕ) < j) =
            Finset.image (Fin.natAdd j) Finset.univ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_lt]
        constructor
        · intro hr
          refine ⟨⟨r.1 - j, ?_⟩, Fin.ext ?_⟩
          · omega
          · exact Nat.add_sub_of_le hr
        · rintro ⟨x, rfl⟩
          simp
      have hinj : Function.Injective (Fin.natAdd j : Fin k → Fin (j + k)) := by
        intro x y hxy
        exact Fin.ext (by simp [Fin.ext_iff] at hxy; omega)
      rw [hcompl, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hI :
        (∏ r : Fin (j + k), if (σ r : ℕ) < j then (1 : ℂ) else Complex.I) = Complex.I ^ k := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcount]
    rw [hprod_split, hI, Finset.prod_const, Finset.card_fin, hsqrt, div_pow]
    ring
  rw [weylOrderForced_def, weylForcedSum_def]
  simp_rw [hterm]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  ring

/-- Natural-units (`ℏ = 1`) specialization matching Eq. (150) verbatim. -/
theorem weylOrderForced_eq_ladderSignProduct_unit (q p : A) (j k : ℕ) :
    weylOrderForced q p j k =
      (Complex.I ^ k / ((Real.sqrt 2 : ℂ) ^ (j + k) * ((j + k).factorial : ℂ))) •
        ∑ σ : Equiv.Perm (Fin (j + k)),
          ladderSignProduct (annihilationOfQP 1 q p) (creationOfQP 1 q p) j k σ := by
  have h := weylOrderForced_eq_ladderSignProduct (show (0 : ℝ) < 1 by norm_num) q p j k
  simpa using h

end ForcedEquivalences

/-! ### 2. Canonical Weyl Algebra Realization, Involution, and `ℏ = 2` Counterexample -/

section CanonicalWeylAlgebra

/-- Canonical annihilation operator `\hat{a} = D` in `WeylAlgebra ℂ Unit`. -/
def weylAnnihilation : WeylAlgebra ℂ Unit :=
  WeylAlgebra.D ℂ ()

/-- Definitional unfolding lemma for `weylAnnihilation`. -/
theorem weylAnnihilation_def : weylAnnihilation = WeylAlgebra.D ℂ () := by
  rfl

/-- Canonical creation operator `\hat{a}^\dagger = X` in `WeylAlgebra ℂ Unit`. -/
def weylCreation : WeylAlgebra ℂ Unit :=
  WeylAlgebra.X ℂ ()

/-- Definitional unfolding lemma for `weylCreation`. -/
theorem weylCreation_def : weylCreation = WeylAlgebra.X ℂ () := by
  rfl

/-- Canonical position operator `\hat{q}(\hbar)` in `WeylAlgebra ℂ Unit`. -/
noncomputable def weylQ (ℏ : ℝ) : WeylAlgebra ℂ Unit :=
  qOfLadder ℏ weylAnnihilation weylCreation

/-- Definitional unfolding lemma for `weylQ`. -/
theorem weylQ_def (ℏ : ℝ) : weylQ ℏ = qOfLadder ℏ weylAnnihilation weylCreation := by
  rfl

/-- Canonical momentum operator `\hat{p}(\hbar)` in `WeylAlgebra ℂ Unit`. -/
noncomputable def weylP (ℏ : ℝ) : WeylAlgebra ℂ Unit :=
  pOfLadder ℏ weylAnnihilation weylCreation

/-- Definitional unfolding lemma for `weylP`. -/
theorem weylP_def (ℏ : ℝ) : weylP ℏ = pOfLadder ℏ weylAnnihilation weylCreation := by
  rfl

/-- In `WeylAlgebra ℂ Unit`, `[\hat{a}, \hat{a}^\dagger] = 1`. -/
theorem weylAnnihilation_mul_weylCreation_sub :
    weylAnnihilation * weylCreation - weylCreation * weylAnnihilation = 1 := by
  rw [weylAnnihilation_def, weylCreation_def]
  exact WeylAlgebra.D_mul_X_sub_X_mul_D_self ()

/-- In `WeylAlgebra ℂ Unit`, `weylQ ℏ` and `weylP ℏ` satisfy `[\hat{q}, \hat{p}] = i \hbar` for
all `0 < ℏ`. -/
theorem weylQ_mul_weylP_sub {ℏ : ℝ} (hℏ : 0 < ℏ) :
    weylQ ℏ * weylP ℏ - weylP ℏ * weylQ ℏ = (Complex.I * (ℏ : ℂ)) • 1 :=
  ccr_qp_of_ladder hℏ weylAnnihilation_mul_weylCreation_sub

@[simp]
theorem annihilationOfQP_weylQP {ℏ : ℝ} (hℏ : 0 < ℏ) :
    annihilationOfQP ℏ (weylQ ℏ) (weylP ℏ) = weylAnnihilation :=
  annihilationOfQP_qOfLadder_pOfLadder hℏ weylAnnihilation weylCreation

@[simp]
theorem creationOfQP_weylQP {ℏ : ℝ} (hℏ : 0 < ℏ) :
    creationOfQP ℏ (weylQ ℏ) (weylP ℏ) = weylCreation :=
  creationOfQP_qOfLadder_pOfLadder hℏ weylAnnihilation weylCreation

private lemma isWeylPair_op_D_X :
    IsWeylPair (fun _ : Unit ↦ MulOpposite.op (WeylAlgebra.D ℂ ()))
      (fun _ : Unit ↦ MulOpposite.op (WeylAlgebra.X ℂ ())) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    fun _ ↦ ?_⟩
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_add]
  congr 1
  exact WeylAlgebra.D_mul_X_self ()

private noncomputable def swapOpAlgHom :
    WeylAlgebra ℂ Unit →ₐ[ℂ] (WeylAlgebra ℂ Unit)ᵐᵒᵖ :=
  WeylAlgebra.lift ℂ
    ⟨(fun _ : Unit ↦ MulOpposite.op (WeylAlgebra.D ℂ ()),
      fun _ : Unit ↦ MulOpposite.op (WeylAlgebra.X ℂ ())), isWeylPair_op_D_X⟩

private noncomputable def weylStarRingHom :
    WeylAlgebra ℂ Unit →+* (WeylAlgebra ℂ Unit)ᵐᵒᵖ :=
  swapOpAlgHom.toRingHom.comp (WeylAlgebra.mapRingHom (starRingEnd ℂ))

/-- Canonical harmonic-oscillator conjugate-linear involution `w ↦ w†` on `WeylAlgebra ℂ Unit`,
fixing `ℝ` and swapping `weylAnnihilation ↔ weylCreation`. -/
noncomputable def weylStar (w : WeylAlgebra ℂ Unit) : WeylAlgebra ℂ Unit :=
  (weylStarRingHom w).unop

@[simp]
theorem weylStar_one : weylStar 1 = 1 := by
  change (weylStarRingHom 1).unop = 1
  simp

@[simp]
theorem weylStar_add (x y : WeylAlgebra ℂ Unit) :
    weylStar (x + y) = weylStar x + weylStar y := by
  change (weylStarRingHom (x + y)).unop = (weylStarRingHom x).unop + (weylStarRingHom y).unop
  simp

@[simp]
theorem weylStar_mul (x y : WeylAlgebra ℂ Unit) :
    weylStar (x * y) = weylStar y * weylStar x := by
  change (weylStarRingHom (x * y)).unop = (weylStarRingHom y).unop * (weylStarRingHom x).unop
  simp

@[simp]
theorem weylStar_smul (c : ℂ) (w : WeylAlgebra ℂ Unit) :
    weylStar (c • w) = star c • weylStar w := by
  rw [Algebra.smul_def, weylStar_mul, Algebra.smul_def]
  have hscalar : weylStar (algebraMap ℂ (WeylAlgebra ℂ Unit) c) =
      algebraMap ℂ (WeylAlgebra ℂ Unit) (star c) := by
    change (swapOpAlgHom (WeylAlgebra.mapRingHom (starRingEnd ℂ)
      (algebraMap ℂ (WeylAlgebra ℂ Unit) c))).unop = _
    rw [WeylAlgebra.mapRingHom_algebraMap, AlgHom.commutes]
    rfl
  rw [hscalar, Algebra.commutes]

@[simp]
theorem weylStar_sub (x y : WeylAlgebra ℂ Unit) :
    weylStar (x - y) = weylStar x - weylStar y := by
  rw [sub_eq_add_neg, weylStar_add, ← neg_one_smul ℂ y, weylStar_smul]
  simp [sub_eq_add_neg]

@[simp]
theorem weylStar_annihilation : weylStar weylAnnihilation = weylCreation := by
  change (swapOpAlgHom (WeylAlgebra.mapRingHom (starRingEnd ℂ) (WeylAlgebra.D ℂ ()))).unop =
    WeylAlgebra.X ℂ ()
  rw [WeylAlgebra.mapRingHom_D]
  dsimp [swapOpAlgHom]
  rw [WeylAlgebra.lift_D]
  rfl

@[simp]
theorem weylStar_creation : weylStar weylCreation = weylAnnihilation := by
  change (swapOpAlgHom (WeylAlgebra.mapRingHom (starRingEnd ℂ) (WeylAlgebra.X ℂ ()))).unop =
    WeylAlgebra.D ℂ ()
  rw [WeylAlgebra.mapRingHom_X]
  dsimp [swapOpAlgHom]
  rw [WeylAlgebra.lift_X]
  rfl

@[simp]
theorem weylStar_involutive (w : WeylAlgebra ℂ Unit) : weylStar (weylStar w) = w := by
  induction w using WeylAlgebra.induction_on with
  | halg c =>
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  | hX i =>
    have hX : WeylAlgebra.X ℂ i = weylCreation := rfl
    rw [hX, weylStar_creation, weylStar_annihilation]
  | hD i =>
    have hD : WeylAlgebra.D ℂ i = weylAnnihilation := rfl
    rw [hD, weylStar_annihilation, weylStar_creation]
  | hadd a b ha hb => simp [ha, hb]
  | hmul a b ha hb => simp [ha, hb]

/-- `weylQ ℏ` is self-adjoint under `weylStar`. -/
@[simp]
theorem weylStar_weylQ (ℏ : ℝ) : weylStar (weylQ ℏ) = weylQ ℏ := by
  rw [weylQ_def, qOfLadder_def]
  simp [Complex.star_def, add_comm]

/-- `weylP ℏ` is self-adjoint under `weylStar`. -/
@[simp]
theorem weylStar_weylP (ℏ : ℝ) : weylStar (weylP ℏ) = weylP ℏ := by
  rw [weylP_def, pOfLadder_def, weylStar_smul, weylStar_sub, weylStar_creation,
    weylStar_annihilation, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    ← neg_sub weylCreation weylAnnihilation, smul_neg, ← neg_smul]
  congr 1
  ring

/-- The normal-ordered monomials `(a†)^m a^n` in `WeylAlgebra ℂ Unit` are `ℂ`-linearly
independent, by `WeylAlgebra.universalPbwBasis ℂ Unit`. -/
theorem pbw_normalMonomial_linearIndependent :
    LinearIndependent ℂ (fun p : ℕ × ℕ ↦ weylCreation ^ p.1 * weylAnnihilation ^ p.2) := by
  have hfn : (fun p : ℕ × ℕ ↦ weylCreation ^ p.1 * weylAnnihilation ^ p.2) =
      (WeylAlgebra.universalPbwBasis ℂ Unit) ∘
        (fun p : ℕ × ℕ ↦ (Finsupp.single () p.1, Finsupp.single () p.2)) := by
    ext1 p
    simp [WeylAlgebra.universalPbwBasis_apply, WeylAlgebra.XMonomial_single,
      WeylAlgebra.DMonomial_single, weylCreation_def, weylAnnihilation_def]
  rw [hfn]
  refine (WeylAlgebra.universalPbwBasis ℂ Unit).linearIndependent.comp _ ?_
  intro p q hpq
  have h1 : Finsupp.single () p.1 = Finsupp.single () q.1 := congrArg Prod.fst hpq
  have h2 : Finsupp.single () p.2 = Finsupp.single () q.2 := congrArg Prod.snd hpq
  exact Prod.ext (Finsupp.single_injective () h1) (Finsupp.single_injective () h2)

/-- Standing-hypothesis non-vacuity witness: `WeylAlgebra ℂ Unit` realizes a genuine canonical pair
`(q, p)` with `ℏ = 2 > 0`, `[q, p] = i\hbar`, self-adjointness under `weylStar`, and
`q ≠ 0`. -/
theorem canonical_pair_inhabited_nondegenerate :
    ∃ (ℏ : ℝ) (q p : WeylAlgebra ℂ Unit),
      0 < ℏ ∧ q * p - p * q = (Complex.I * (ℏ : ℂ)) • 1 ∧
        weylStar q = q ∧ weylStar p = p ∧ q ≠ 0 := by
  refine ⟨2, weylQ 2, weylP 2, by norm_num, weylQ_mul_weylP_sub (by norm_num),
    weylStar_weylQ 2, weylStar_weylP 2, ?_⟩
  intro hq0
  have hrepr := congrArg ((WeylAlgebra.universalPbwBasis ℂ Unit).repr) hq0
  have hq_exp : weylQ 2 = (1 : ℂ) • (weylCreation + weylAnnihilation) := by
    rw [weylQ_def, qOfLadder_def]
    norm_num
  rw [hq_exp, one_smul, map_add] at hrepr
  have h01 : weylCreation = WeylAlgebra.universalPbwBasis ℂ Unit (Finsupp.single () 1, 0) := by
    simp [WeylAlgebra.universalPbwBasis_apply, WeylAlgebra.XMonomial_single, weylCreation_def]
  have h10 : weylAnnihilation = WeylAlgebra.universalPbwBasis ℂ Unit (0, Finsupp.single () 1) := by
    simp [WeylAlgebra.universalPbwBasis_apply, WeylAlgebra.DMonomial_single, weylAnnihilation_def]
  rw [h01, h10, Module.Basis.repr_self, Module.Basis.repr_self] at hrepr
  have hval := congrArg (fun f : ((Unit →₀ ℕ) × (Unit →₀ ℕ)) →₀ ℂ ↦
    f (Finsupp.single () 1, 0)) hrepr
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hval
  have hne : (0, Finsupp.single () 1) ≠ (Finsupp.single () 1, 0) := by
    intro h
    have hfst : (0 : Unit →₀ ℕ) = Finsupp.single () 1 := congrArg Prod.fst h
    exact (Finsupp.single_ne_zero.mpr one_ne_zero) hfst.symm
  rw [Finsupp.single_eq_of_ne hne.symm, add_zero] at hval
  norm_num at hval

/-- Case-1 counterexample to literal Eq. (150) (`preprint_1.tex:150`) and Eq. (199)
(`preprint_1.tex:199`) when `ℏ ≠ 1`: for `ℏ = 2` and `(j, k) = (1, 0)` in `WeylAlgebra ℂ Unit`,
`weylOrderForced (weylQ 2) (weylP 2) 1 0` is strictly larger by `\sqrt{2}` than the `ℏ = 1`
formula. -/
theorem weylOrderForced_hbar_two_ne_unit_formula :
    weylOrderForced (weylQ 2) (weylP 2) 1 0 ≠
      (Complex.I ^ 0 / ((Real.sqrt 2 : ℂ) ^ (1 + 0) * ((1 + 0).factorial : ℂ))) •
        ∑ σ : Equiv.Perm (Fin (1 + 0)),
          ladderSignProduct (annihilationOfQP 2 (weylQ 2) (weylP 2))
            (creationOfQP 2 (weylQ 2) (weylP 2)) 1 0 σ := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hlhs : weylOrderForced (weylQ 2) (weylP 2) 1 0 = weylQ 2 := by
    rw [weylOrderForced_def, weylForcedSum_def]
    simp [forcedWord_def, stdOp_def]
  have hrhs :
      (Complex.I ^ 0 / ((Real.sqrt 2 : ℂ) ^ (1 + 0) * ((1 + 0).factorial : ℂ))) •
          ∑ σ : Equiv.Perm (Fin (1 + 0)),
            ladderSignProduct (annihilationOfQP 2 (weylQ 2) (weylP 2))
              (creationOfQP 2 (weylQ 2) (weylP 2)) 1 0 σ =
        ((Real.sqrt 2 : ℂ)⁻¹) • (weylCreation + weylAnnihilation) := by
    rw [annihilationOfQP_weylQP h2, creationOfQP_weylQP h2]
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
    simp [ladderSignProduct_def, stdSign_def, List.finRange_succ]
  have hq2 : weylQ 2 = weylCreation + weylAnnihilation := by
    rw [weylQ_def, qOfLadder_def]
    norm_num
  rw [hlhs, hrhs, hq2]
  intro heq
  have hrepr := congrArg ((WeylAlgebra.universalPbwBasis ℂ Unit).repr) heq
  have h01 : weylCreation = WeylAlgebra.universalPbwBasis ℂ Unit (Finsupp.single () 1, 0) := by
    simp [WeylAlgebra.universalPbwBasis_apply, WeylAlgebra.XMonomial_single, weylCreation_def]
  have h10 : weylAnnihilation = WeylAlgebra.universalPbwBasis ℂ Unit (0, Finsupp.single () 1) := by
    simp [WeylAlgebra.universalPbwBasis_apply, WeylAlgebra.DMonomial_single, weylAnnihilation_def]
  rw [h01, h10, map_add, map_smul, map_add, Module.Basis.repr_self, Module.Basis.repr_self]
    at hrepr
  have hval := congrArg (fun f : ((Unit →₀ ℕ) × (Unit →₀ ℕ)) →₀ ℂ ↦
    f (Finsupp.single () 1, 0)) hrepr
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.smul_apply, smul_eq_mul] at hval
  have hne : (0, Finsupp.single () 1) ≠ (Finsupp.single () 1, 0) := by
    intro h
    have hfst : (0 : Unit →₀ ℕ) = Finsupp.single () 1 := congrArg Prod.fst h
    exact (Finsupp.single_ne_zero.mpr one_ne_zero) hfst.symm
  rw [Finsupp.single_eq_of_ne hne.symm, add_zero, mul_one] at hval
  have hreal : (1 : ℝ) = Real.sqrt 2 / 2 := by
    simpa using congrArg Complex.re hval
  have hsq : (1 : ℝ) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := congrArg (· ^ 2) hreal
  rw [div_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end CanonicalWeylAlgebra

end Papers.arxiv_2602_21538

end
