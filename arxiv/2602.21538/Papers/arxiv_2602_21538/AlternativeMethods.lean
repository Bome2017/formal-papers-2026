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

public import PaperLib.RingTheory.WeylAlgebra.Simplicity
public import Papers.arxiv_2602_21538.Defs
public import Papers.arxiv_2602_21538.WeylModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternative Methods: Cahill–Glauber and Blasiak Normal-Ordering Formulas

This module formalizes the two alternative normal-ordering methods in `§3` (Concluding Remarks) of
Hendry M. Lim, *Normal-ordered equivalent of the Weyl ordering of $\hat{q}^j \hat{p}^k$*
(`arXiv:2602.21538v1`):

1. **Cahill–Glauber (1969), `Eq. (228)`**: `cahill_glauber_weylOrder` expresses
   `weylOrderDistinct a aDag m n` in normal-ordered form for any `[Ring A] [Algebra ℂ A]` with
   `a * aDag - aDag * a = 1`, via a recurrence on `m + n`.
2. **Cahill–Glauber decomposition (`preprint_1.tex:230`)**:
   `weylOrderDistinct_eq_sum_weylOrderDistinct_ladder` expands `weylOrderDistinct q p j k` into
   Cahill–Glauber terms
   `weylOrderDistinct (annihilationOfQP ℏ q p) (creationOfQP ℏ q p) d (j + k - d)`.
3. **Blasiak (2005), `Eqs. (234)–(252)`**: `bosonString`, `bosonNetShift`, `intDescFactorial`, and
   `blasiakCoeff`, with `bosonString_eq_normalOrder_nonneg` (`d_M ≥ 0`) and
   `bosonString_eq_normalOrder_neg` (`d_M < 0`), proved via
   `WeylAlgebra.toPolynomialEndAlgHom_injective` over `ℚ` and Newton's forward-difference formula,
   lifted via `WeylAlgebra.lift`, and dualized via the `X ↔ D` anti-automorphism.
4. **Boson-string decompositions (`preprint_1.tex:254`)**: `weylDistinctWord_eq_sum_bosonString`,
   `weylOrderDistinct_eq_sum_bosonString`, `weylOrderDistinct_eq_sum_bosonString_ladder`, and
   `bosonNetShift_word_eq`.

## Main declarations

- `Papers.arxiv_2602_21538.cahill_glauber_weylOrder`: Cahill–Glauber normal ordering
  (`Eq. (228)`).
- `Papers.arxiv_2602_21538.weylOrderDistinct_eq_sum_weylOrderDistinct_ladder`: ladder-Weyl
  decomposition (`preprint_1.tex:230`).
- `Papers.arxiv_2602_21538.bosonString`, `Papers.arxiv_2602_21538.bosonNetShift`,
  `Papers.arxiv_2602_21538.intDescFactorial`, `Papers.arxiv_2602_21538.blasiakCoeff`:
  Blasiak boson-string definitions (`Eqs. (234), (248), (252)`).
- `Papers.arxiv_2602_21538.bosonString_eq_normalOrder_nonneg`,
  `Papers.arxiv_2602_21538.bosonString_eq_normalOrder_neg`: Blasiak normal-ordering theorems.
- `Papers.arxiv_2602_21538.weylDistinctWord_eq_sum_bosonString`,
  `Papers.arxiv_2602_21538.weylOrderDistinct_eq_sum_bosonString`,
  `Papers.arxiv_2602_21538.weylOrderDistinct_eq_sum_bosonString_ladder`: boson-string
  decompositions (`preprint_1.tex:254`).

## Source correspondence

- `preprint_1.tex:228` — `cahill_glauber_weylOrder`.
- `preprint_1.tex:230` — `weylOrderDistinct_eq_sum_weylOrderDistinct_ladder`.
- `preprint_1.tex:234-252` — `bosonString`, `bosonNetShift`, `intDescFactorial`, `blasiakCoeff`,
  `bosonString_eq_normalOrder_nonneg`, `bosonString_eq_normalOrder_neg`.
- `preprint_1.tex:254` — `weylDistinctWord_eq_sum_bosonString`,
  `weylOrderDistinct_eq_sum_bosonString`, `weylOrderDistinct_eq_sum_bosonString_ladder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21538

open scoped Nat

/-! ### 1. List and Finset Combinatorial Helpers -/

section Helpers

private lemma list_finRange_add_one (N : ℕ) :
    List.finRange (N + 1) = (List.finRange N).map Fin.castSucc ++ [Fin.last N] := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  simp only [List.length_finRange] at hi1
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi1) with hi | rfl
  · rw [List.getElem_append_left (by simpa using hi)]
    simp
  · rw [List.getElem_append_right (by simp)]
    simp [Fin.ext_iff]

private lemma list_finRange_reverse_add_one (N : ℕ) :
    (List.finRange (N + 1)).reverse =
      Fin.last N :: ((List.finRange N).reverse.map Fin.castSucc) := by
  rw [list_finRange_add_one, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.map_reverse]

private lemma list_finRange_reverse_map_rev (M : ℕ) :
    (List.finRange M).reverse.map Fin.rev = List.finRange M := by
  apply List.ext_getElem (by simp)
  intro i hi1 _
  simp only [List.length_map, List.length_reverse, List.length_finRange] at hi1
  rw [List.getElem_map, List.getElem_reverse]
  simp only [List.length_finRange, List.getElem_finRange, Fin.ext_iff, Fin.val_cast,
    Fin.val_rev]
  omega

private lemma a_pow_mul_aDag {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) (s : ℕ) :
    a ^ s * aDag = aDag * a ^ s + (s : ℂ) • a ^ (s - 1) := by
  have hpair : IsWeylPair (fun _ : Unit ↦ aDag) (fun _ : Unit ↦ a) :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      fun _ ↦ sub_eq_iff_eq_add'.mp hccr⟩
  rw [hpair.d_pow_mul_x_self () s, Nat.cast_smul_eq_nsmul]

private lemma list_prod_add_smul {B : Type*} [Ring B] [Algebra ℂ B] (a aDag : B) :
    ∀ (n : ℕ) (c : Fin n → ℂ),
      ((List.finRange n).map fun r ↦ aDag + c r • a).prod =
        ∑ T : Finset (Fin n),
          (∏ r ∈ T, c r) • ((List.finRange n).map fun r ↦ if r ∈ T then a else aDag).prod
  | 0, _ => by
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [huniv, Finset.sum_singleton]
    simp
  | n + 1, c => by
    have ih := list_prod_add_smul a aDag n (fun r ↦ c r.castSucc)
    rw [list_finRange_add_one n, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, List.map_map]
    simp only [Function.comp_def]
    rw [ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    let e : Finset (Fin n) × Bool ≃ Finset (Fin (n + 1)) :=
      { toFun := fun p ↦
          if p.2 then insert (Fin.last n) (p.1.map Fin.castSuccEmb)
          else p.1.map Fin.castSuccEmb
        invFun := fun T ↦
          (Finset.univ.filter (fun r : Fin n ↦ r.castSucc ∈ T), decide (Fin.last n ∈ T))
        left_inv := fun ⟨T, b⟩ ↦ by
          ext x
          · cases b <;> simp [Fin.castSucc_ne_last]
          · cases b <;> simp [Fin.castSucc_ne_last]
        right_inv := fun T ↦ by
          ext y
          by_cases hy : y = Fin.last n
          · subst hy
            by_cases hmem : Fin.last n ∈ T <;> simp [hmem, Fin.castSucc_ne_last]
          · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hy
            by_cases hmem : Fin.last n ∈ T <;> simp [hmem, Fin.castSucc_ne_last] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    rw [Finset.sum_add_distrib, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun T _ ↦ ?_
    · have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      have hpc :
          (∏ r ∈ insert (Fin.last n) (T.map Fin.castSuccEmb), c r) =
            c (Fin.last n) * ∏ r ∈ T, c r.castSucc := by
        rw [Finset.prod_insert hnot, Finset.prod_map]; rfl
      have hword :
          ((List.finRange (n + 1)).map fun r ↦
              if r ∈ insert (Fin.last n) (T.map Fin.castSuccEmb) then a else aDag).prod =
            ((List.finRange n).map fun r ↦ if r ∈ T then a else aDag).prod * a := by
        rw [list_finRange_add_one n, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, List.map_map]
        simp [Function.comp_def, Fin.castSucc_ne_last]
      have he_true : e (T, true) = insert (Fin.last n) (T.map Fin.castSuccEmb) := rfl
      rw [he_true, ← list_finRange_add_one n, hpc, hword, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, mul_comm (∏ r ∈ T, c r.castSucc) (c (Fin.last n))]
    · have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      have hpc : (∏ r ∈ T.map Fin.castSuccEmb, c r) = ∏ r ∈ T, c r.castSucc := by
        rw [Finset.prod_map]; rfl
      have hword :
          ((List.finRange (n + 1)).map fun r ↦
              if r ∈ T.map Fin.castSuccEmb then a else aDag).prod =
            ((List.finRange n).map fun r ↦ if r ∈ T then a else aDag).prod * aDag := by
        rw [list_finRange_add_one n, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, List.map_map]
        simp [Function.comp_def, hnot]
      have he_false : e (T, false) = T.map Fin.castSuccEmb := rfl
      rw [he_false, ← list_finRange_add_one n, hpc, hword, Algebra.smul_mul_assoc]

private lemma perm_map_finset_exists {n : ℕ} {T₀ T : Finset (Fin n)} (hcard : T₀.card = T.card) :
    ∃ τ : Equiv.Perm (Fin n), T₀.map τ.toEmbedding = T := by
  classical
  have hcompl : (T₀ᶜ : Finset (Fin n)).card = (Tᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, hcard]
  have e₁ : T₀ ≃ T := Fintype.equivOfCardEq (by simp [hcard])
  have e₂ : (T₀ᶜ : Finset (Fin n)) ≃ (Tᶜ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcompl])
  refine ⟨
    { toFun := fun r ↦
        if hr : r ∈ T₀ then (e₁ ⟨r, hr⟩).1 else (e₂ ⟨r, Finset.mem_compl.mpr hr⟩).1
      invFun := fun y ↦
        if hy : y ∈ T then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun r ↦ by
        by_cases hr : r ∈ T₀
        · simp [hr, (e₁ ⟨r, hr⟩).2]
        · have hy : (e₂ ⟨r, Finset.mem_compl.mpr hr⟩).1 ∉ T :=
            Finset.mem_compl.mp (e₂ ⟨r, Finset.mem_compl.mpr hr⟩).2
          simp [hr, hy]
      right_inv := fun y ↦ by
        by_cases hy : y ∈ T
        · simp [hy, (e₁.symm ⟨y, hy⟩).2]
        · have hr : (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ T₀ :=
            Finset.mem_compl.mp (e₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
          simp [hy, hr] }, ?_⟩
  ext y
  simp only [Finset.mem_map]
  refine ⟨fun ⟨r, hr, h⟩ ↦ h ▸ (by simp [hr, (e₁ ⟨r, hr⟩).2]), fun hy ↦
    ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, by
      simp [(e₁.symm ⟨y, hy⟩).2]⟩⟩

private lemma sum_perm_prod_eq_choose_inv {n d : ℕ} (f : Fin n → ℂ)
    {T₀ : Finset (Fin n)} (hT₀ : T₀.card = d) :
    ((n.factorial : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), ∏ r ∈ T₀, f (σ r) =
      ((n.choose d : ℂ)⁻¹) *
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ u ∈ U, f u := by
  have hd : d ≤ n := hT₀ ▸ le_trans (Finset.card_le_univ T₀) (by simp)
  have hconst : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      (∑ σ : Equiv.Perm (Fin n), ∏ r ∈ T, f (σ r)) =
        ∑ σ : Equiv.Perm (Fin n), ∏ r ∈ T₀, f (σ r) := by
    intro T hT
    obtain ⟨τ, rfl⟩ := perm_map_finset_exists (hT₀.trans (Finset.mem_powersetCard.mp hT).2.symm)
    rw [← Equiv.sum_comp (Equiv.mulRight τ.symm)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.prod_map]
    simp [Equiv.Perm.mul_apply]
  have hsum1 :
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          ∑ σ : Equiv.Perm (Fin n), ∏ r ∈ T, f (σ r) =
        (n.choose d : ℂ) * ∑ σ : Equiv.Perm (Fin n), ∏ r ∈ T₀, f (σ r) := by
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_fin, nsmul_eq_mul]
  have hsum2 :
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          ∑ σ : Equiv.Perm (Fin n), ∏ r ∈ T, f (σ r) =
        (n.factorial : ℂ) *
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ u ∈ U, f u := by
    rw [Finset.sum_comm]
    have hperm : ∀ σ : Equiv.Perm (Fin n),
        ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ r ∈ T, f (σ r) =
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ u ∈ U, f u := fun σ ↦
      Finset.sum_bij (fun T _ ↦ T.map σ.toEmbedding)
        (fun T hT ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hT).2⟩)
        (fun _ _ _ _ h ↦ by ext r; simpa using Finset.ext_iff.mp h (σ r))
        (fun U hU ↦ ⟨U.map σ.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hU).2⟩, by ext; simp⟩)
        (fun T _ ↦ by rw [Finset.prod_map]; rfl)
    rw [Finset.sum_congr rfl (fun σ _ ↦ hperm σ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hch_ne : (n.choose d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hd)
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    ((n.factorial : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin n), ∏ r ∈ T₀, f (σ r)
        = ((n.factorial : ℂ)⁻¹) * (((n.choose d : ℂ)⁻¹) *
            ((n.choose d : ℂ) * ∑ σ : Equiv.Perm (Fin n), ∏ r ∈ T₀, f (σ r))) := by
          rw [← mul_assoc ((n.choose d : ℂ)⁻¹), inv_mul_cancel₀ hch_ne, one_mul]
    _ = ((n.factorial : ℂ)⁻¹) * (((n.choose d : ℂ)⁻¹) *
            ((n.factorial : ℂ) *
              ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ u ∈ U, f u)) := by
          rw [hsum1.symm.trans hsum2]
    _ = ((n.choose d : ℂ)⁻¹) *
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard d, ∏ u ∈ U, f u := by
          rw [mul_left_comm ((n.choose d : ℂ)⁻¹), ← mul_assoc ((n.factorial : ℂ)⁻¹),
            inv_mul_cancel₀ hfac_ne, one_mul]

private lemma sum_powersetCard_stdSign_eq_coeff (j k d : ℕ) :
    ∑ U ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard d, ∏ u ∈ U, stdSign j k u =
      ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
        (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff d : ℤ) : ℂ) := by
  classical
  let P : Polynomial ℤ :=
    ∏ r : Fin (j + k), (1 + Polynomial.C (stdSignInt j k r) * Polynomial.X)
  let Aset : Finset (Fin (j + k)) := Finset.univ.filter (fun r ↦ (r : ℕ) < j)
  have hA_card : Aset.card = j := by
    have hbij : Aset = Finset.image (Fin.castAdd k) Finset.univ := by
      ext r
      simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (Fin.castAdd_injective j k), Finset.card_fin]
  have hAc_card : Asetᶜ.card = k := by
    have := Finset.card_compl Aset
    rw [Fintype.card_fin, hA_card] at this
    omega
  have hP1 : P = (1 + Polynomial.X : Polynomial ℤ) ^ j * (1 - Polynomial.X : Polynomial ℤ) ^ k := by
    rw [show P = (∏ r ∈ Aset, (1 + Polynomial.C (stdSignInt j k r) * Polynomial.X)) *
        ∏ r ∈ Asetᶜ, (1 + Polynomial.C (stdSignInt j k r) * Polynomial.X) from
      (Finset.prod_mul_prod_compl Aset _).symm]
    have hleft :
        (∏ r ∈ Aset, (1 + Polynomial.C (stdSignInt j k r) * Polynomial.X)) =
          (1 + Polynomial.X : Polynomial ℤ) ^ j := by
      have hterm : ∀ r ∈ Aset,
          (1 + Polynomial.C (stdSignInt j k r) * Polynomial.X) = 1 + Polynomial.X := by
        intro r hr
        simp [stdSignInt_def, (Finset.mem_filter.mp hr).2]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, hA_card]
    have hright :
        (∏ r ∈ Asetᶜ, (1 + Polynomial.C (stdSignInt j k r) * Polynomial.X)) =
          (1 - Polynomial.X : Polynomial ℤ) ^ k := by
      have hterm : ∀ r ∈ Asetᶜ,
          (1 + Polynomial.C (stdSignInt j k r) * Polynomial.X) = 1 - Polynomial.X := by
        intro r hr
        have hrn : ¬ (r : ℕ) < j := by simpa [Aset] using hr
        simp [stdSignInt_def, hrn, sub_eq_add_neg]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, hAc_card]
    rw [hleft, hright]
  have hP2 : P = ∑ U : Finset (Fin (j + k)),
      Polynomial.C (∏ r ∈ U, stdSignInt j k r) * Polynomial.X ^ U.card := by
    rw [show P = ∏ r ∈ Finset.univ, (Polynomial.C (stdSignInt j k r) * Polynomial.X + 1) by
      simp [P, add_comm], Finset.prod_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, map_prod]
  have hint :
      ∑ U ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard d, ∏ u ∈ U, stdSignInt j k u =
        ((1 + Polynomial.X : Polynomial ℤ) ^ j *
          (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff d := by
    rw [← hP1, hP2, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext U; simp [Finset.mem_powersetCard, eq_comm]
  have hcast : ∀ r : Fin (j + k), stdSign j k r = ((stdSignInt j k r : ℤ) : ℂ) := fun r ↦ by
    rw [stdSign_def, stdSignInt_def]; split_ifs <;> norm_num
  simp_rw [hcast, ← Int.cast_prod, ← Int.cast_sum, hint]

end Helpers

/-! ### 2. Cahill–Glauber (1969), `Eq. (228)`, and Ladder Decomposition -/

section CahillGlauber

private def weylWordSum {B : Type*} [Ring B] (a aDag : B) (m n : ℕ) : B :=
  ∑ S ∈ (Finset.univ : Finset (Fin (m + n))).powersetCard m, weylDistinctWord a aDag m n S

private noncomputable def cahillSum {A : Type*} [Ring A] [Algebra ℂ A] (a aDag : A) (m n : ℕ) : A :=
  ∑ l ∈ Finset.range (min m n + 1),
    (((l.factorial : ℂ) / (2 : ℂ) ^ l) * (m.choose l : ℂ) * (n.choose l : ℂ)) •
      (aDag ^ (n - l) * a ^ (m - l))

private lemma list_finRange_map_const_prod {B : Type*} [Ring B] (n : ℕ) (x : B) :
    ((List.finRange n).map fun _ ↦ x).prod = x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [list_finRange_add_one, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, List.map_map]
    simp only [Function.comp_def] at ih ⊢
    rw [ih, pow_succ]

private lemma weylWordSum_zero_left {B : Type*} [Ring B] (a aDag : B) (n : ℕ) :
    weylWordSum a aDag 0 n = aDag ^ n := by
  simp only [weylWordSum, Finset.powersetCard_zero, Finset.sum_singleton, weylDistinctWord_def,
    Finset.notMem_empty, ↓reduceIte]
  exact list_finRange_map_const_prod (0 + n) aDag |>.trans (by rw [Nat.zero_add])

private lemma weylWordSum_zero_right {B : Type*} [Ring B] (a aDag : B) (m : ℕ) :
    weylWordSum a aDag m 0 = a ^ m := by
  rw [weylWordSum]
  have hpc : (Finset.univ : Finset (Fin (m + 0))).powersetCard m = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin (m + 0)))
  rw [hpc, Finset.sum_singleton, weylDistinctWord_def]
  simp only [Finset.mem_univ, ↓reduceIte, Nat.add_zero]
  exact list_finRange_map_const_prod m a

private lemma weylWordSum_succ_succ {B : Type*} [Ring B] (a aDag : B) (m n : ℕ) :
    weylWordSum a aDag (m + 1) (n + 1) =
      weylWordSum a aDag m (n + 1) * a + weylWordSum a aDag (m + 1) n * aDag := by
  classical
  let N := m + 1 + n
  let u : Finset (Fin (N + 1)) := (Finset.univ : Finset (Fin N)).map Fin.castSuccEmb
  have huniv : (Finset.univ : Finset (Fin (N + 1))) = insert (Fin.last N) u := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
      true_iff, u]
    by_cases h : r = Fin.last N
    · exact Or.inl h
    · obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.mpr h
      exact Or.inr ⟨x, trivial, rfl⟩
  have hlast_not : Fin.last N ∉ u := by simp [u, Fin.castSucc_ne_last]
  have hpc := Finset.powersetCard_succ_insert hlast_not m
  have hdisj :
      Disjoint (u.powersetCard (m + 1)) ((u.powersetCard m).image (insert (Fin.last N))) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rw [Finset.mem_powersetCard] at hS1
    rw [Finset.mem_image] at hS2
    rcases hS2 with ⟨T, _, rfl⟩
    exact hlast_not (hS1.1 (Finset.mem_insert_self _ _))
  have hinj : Set.InjOn (insert (Fin.last N)) (u.powersetCard m : Set (Finset (Fin (N + 1)))) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hn1 : Fin.last N ∉ T₁ := fun h ↦ hlast_not ((Finset.mem_powersetCard.mp hT₁).1 h)
    have hn2 : Fin.last N ∉ T₂ := fun h ↦ hlast_not ((Finset.mem_powersetCard.mp hT₂).1 h)
    ext x
    by_cases hx : x = Fin.last N
    · subst hx; exact iff_of_false hn1 hn2
    · simpa [Finset.mem_insert, hx] using Finset.ext_iff.mp heq x
  change (∑ S ∈ (Finset.univ : Finset (Fin (N + 1))).powersetCard (m + 1),
      weylDistinctWord a aDag (m + 1) (n + 1) S) = _
  rw [huniv, hpc, Finset.sum_union hdisj, Finset.sum_image hinj, add_comm]
  have hmap1 : u.powersetCard m =
      ((Finset.univ : Finset (Fin N)).powersetCard m).map
        (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding := by
    simpa [u] using Finset.powersetCard_map Fin.castSuccEmb m Finset.univ
  have hmap2 : u.powersetCard (m + 1) =
      ((Finset.univ : Finset (Fin N)).powersetCard (m + 1)).map
        (Finset.mapEmbedding Fin.castSuccEmb).toEmbedding := by
    simpa [u] using Finset.powersetCard_map Fin.castSuccEmb (m + 1) Finset.univ
  rw [hmap1, Finset.sum_map, hmap2, Finset.sum_map]
  congr 1
  · rw [weylWordSum, Finset.sum_mul]
    have hcongr :
        (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
            weylDistinctWord a aDag (m + 1) (n + 1)
              (insert (Fin.last N) ((Finset.mapEmbedding Fin.castSuccEmb).toEmbedding S))) =
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
            ((List.finRange N).map fun r ↦ if r ∈ S then a else aDag).prod * a := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp only [Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding]
      rw [weylDistinctWord_def]
      change ((List.finRange (N + 1)).map fun r ↦
          if r ∈ insert (Fin.last N) (S.map Fin.castSuccEmb) then a else aDag).prod =
        ((List.finRange N).map fun r ↦ if r ∈ S then a else aDag).prod * a
      rw [list_finRange_add_one N, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, List.map_map]
      simp [Function.comp_def, Fin.castSucc_ne_last]
    rw [hcongr]
    have hcast : ∀ (M : ℕ) (hM : m + (n + 1) = M),
        (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard m,
            ((List.finRange M).map fun r ↦ if r ∈ S then a else aDag).prod * a) =
          ∑ S ∈ (Finset.univ : Finset (Fin (m + (n + 1)))).powersetCard m,
            weylDistinctWord a aDag m (n + 1) S * a := by
      rintro _ rfl
      simp [weylDistinctWord_def]
    exact hcast N (by omega)
  · rw [weylWordSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding]
    rw [weylDistinctWord_def, weylDistinctWord_def]
    change ((List.finRange (N + 1)).map fun r ↦
        if r ∈ S.map Fin.castSuccEmb then a else aDag).prod =
      ((List.finRange N).map fun r ↦ if r ∈ S then a else aDag).prod * aDag
    rw [list_finRange_add_one N, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, List.map_map]
    simp [Function.comp_def, Fin.castSucc_ne_last]

private lemma choose_cahill_glauber_step (m n k : ℕ) :
    (m + n + 1).choose m * m.choose (k + 1) * (n + 1).choose (k + 1) +
      (m + n + 1).choose (m + 1) * (m + 1).choose (k + 1) * n.choose (k + 1) +
      2 * ((m + n + 1).choose (m + 1) * (m + 1).choose (k + 1) * n.choose k) =
    (m + n + 2).choose (m + 1) * (m + 1).choose (k + 1) * (n + 1).choose (k + 1) := by
  have hcross :
      (m + n + 1).choose m * m.choose k * (n + 1).choose (k + 1) =
        (m + n + 1).choose (m + 1) * (m + 1).choose (k + 1) * n.choose k := by
    have h1 : (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) :=
      Nat.add_one_mul_choose_eq m k
    have h2 : (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
      rw [Nat.add_one_mul_choose_eq n k]
    have h3 : (m + n + 1).choose (m + 1) * (m + 1) = (m + n + 1).choose m * (n + 1) := by
      have h := Nat.choose_succ_right_eq (m + n + 1) m
      rwa [show m + n + 1 - m = n + 1 by omega] at h
    have hmul :
        ((m + n + 1).choose m * m.choose k * (n + 1).choose (k + 1)) * ((m + 1) * (k + 1)) =
          ((m + n + 1).choose (m + 1) * (m + 1).choose (k + 1) * n.choose k) *
            ((m + 1) * (k + 1)) := by
      calc
        ((m + n + 1).choose m * m.choose k * (n + 1).choose (k + 1)) * ((m + 1) * (k + 1))
            = (m + n + 1).choose m * ((m + 1) * m.choose k) *
                ((n + 1).choose (k + 1) * (k + 1)) := by ring
        _ = (m + n + 1).choose m * ((m + 1).choose (k + 1) * (k + 1)) *
              ((n + 1) * n.choose k) := by rw [h1, h2]
        _ = ((m + n + 1).choose m * (n + 1)) * (m + 1).choose (k + 1) * n.choose k *
              (k + 1) := by ring
        _ = ((m + n + 1).choose (m + 1) * (m + 1)) * (m + 1).choose (k + 1) * n.choose k *
              (k + 1) := by rw [h3]
        _ = ((m + n + 1).choose (m + 1) * (m + 1).choose (k + 1) * n.choose k) *
              ((m + 1) * (k + 1)) := by ring
    exact Nat.mul_right_cancel (by positivity) hmul
  have hn : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
  have hm : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) := Nat.choose_succ_succ m k
  have hmn : (m + n + 2).choose (m + 1) =
      (m + n + 1).choose m + (m + n + 1).choose (m + 1) := Nat.choose_succ_succ (m + n + 1) m
  have h1 : 2 * ((m + n + 1).choose (m + 1) * (m + 1).choose (k + 1) * n.choose k) =
      (m + n + 1).choose (m + 1) * (m + 1).choose (k + 1) * n.choose k +
        (m + n + 1).choose m * m.choose k * (n + 1).choose (k + 1) := by
    rw [hcross, two_mul]
  rw [h1, hmn, hm, hn]
  ring

private lemma cahillSum_mul_a {A : Type*} [Ring A] [Algebra ℂ A] (a aDag : A) (m n : ℕ) :
    cahillSum a aDag m (n + 1) * a =
      ∑ l ∈ Finset.range (min (m + 1) (n + 1) + 1),
        (((l.factorial : ℂ) / (2 : ℂ) ^ l) * (m.choose l : ℂ) * ((n + 1).choose l : ℂ)) •
          (aDag ^ (n + 1 - l) * a ^ (m + 1 - l)) := by
  rw [cahillSum, Finset.sum_mul]
  have hsub : min m (n + 1) + 1 ≤ min (m + 1) (n + 1) + 1 := by omega
  rw [← Finset.sum_subset (Finset.range_mono hsub) fun l hl hnot ↦ by
    simp only [Finset.mem_range, not_lt] at hl hnot
    simp [Nat.choose_eq_zero_of_lt (by omega : m < l)]]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlm : l ≤ m := by simp only [Finset.mem_range] at hl; omega
  rw [Algebra.smul_mul_assoc, mul_assoc (aDag ^ (n + 1 - l)), ← pow_succ,
    show m - l + 1 = m + 1 - l by omega]

private lemma cahillSum_mul_aDag {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) (m n : ℕ) :
    cahillSum a aDag (m + 1) n * aDag =
      (∑ l ∈ Finset.range (min (m + 1) (n + 1) + 1),
        (((l.factorial : ℂ) / (2 : ℂ) ^ l) * ((m + 1).choose l : ℂ) * (n.choose l : ℂ)) •
          (aDag ^ (n + 1 - l) * a ^ (m + 1 - l))) +
      ∑ r ∈ Finset.range (min (m + 1) (n + 1) + 1),
        match r with
        | 0 => 0
        | k + 1 =>
          ((((k + 1).factorial : ℂ) / (2 : ℂ) ^ (k + 1)) * 2 *
            ((m + 1).choose (k + 1) : ℂ) * (n.choose k : ℂ)) •
            (aDag ^ (n + 1 - (k + 1)) * a ^ (m + 1 - (k + 1))) := by
  rw [cahillSum, Finset.sum_mul]
  have hterm : ∀ l ∈ Finset.range (min (m + 1) n + 1),
      (((l.factorial : ℂ) / (2 : ℂ) ^ l) * ((m + 1).choose l : ℂ) * (n.choose l : ℂ)) •
          (aDag ^ (n - l) * a ^ (m + 1 - l)) * aDag =
        (((l.factorial : ℂ) / (2 : ℂ) ^ l) * ((m + 1).choose l : ℂ) * (n.choose l : ℂ)) •
          (aDag ^ (n + 1 - l) * a ^ (m + 1 - l)) +
        (((l.factorial : ℂ) / (2 : ℂ) ^ l) * ((m + 1).choose l : ℂ) * (n.choose l : ℂ) *
          ((m + 1 - l : ℕ) : ℂ)) • (aDag ^ (n - l) * a ^ (m - l)) := by
    intro l hl
    have hln : l ≤ n := by simp only [Finset.mem_range] at hl; omega
    rw [Algebra.smul_mul_assoc, mul_assoc (aDag ^ (n - l)), a_pow_mul_aDag hccr (m + 1 - l),
      mul_add, ← mul_assoc, ← pow_succ, show n - l + 1 = n + 1 - l by omega,
      Algebra.mul_smul_comm, show m + 1 - l - 1 = m - l by omega, smul_add, smul_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_subset (Finset.range_mono (by omega)) fun l hl hnot ↦ ?_
    simp only [Finset.mem_range, not_lt] at hl hnot
    simp [Nat.choose_eq_zero_of_lt (by omega : n < l)]
  · have hpad :
        (∑ l ∈ Finset.range (min (m + 1) n + 1),
            (((l.factorial : ℂ) / (2 : ℂ) ^ l) * ((m + 1).choose l : ℂ) *
              (n.choose l : ℂ) * ((m + 1 - l : ℕ) : ℂ)) •
              (aDag ^ (n - l) * a ^ (m - l))) =
          ∑ l ∈ Finset.range (min (m + 1) (n + 1)),
            (((l.factorial : ℂ) / (2 : ℂ) ^ l) * ((m + 1).choose l : ℂ) *
              (n.choose l : ℂ) * ((m + 1 - l : ℕ) : ℂ)) •
              (aDag ^ (n - l) * a ^ (m - l)) := by
      rcases le_or_gt (min (m + 1) n + 1) (min (m + 1) (n + 1)) with hle | hgt
      · refine Finset.sum_subset (Finset.range_mono hle) fun l hl hnot ↦ ?_
        simp only [Finset.mem_range, not_lt] at hl hnot
        simp [Nat.choose_eq_zero_of_lt (by omega : n < l)]
      · have hmn_eq : min (m + 1) n = min (m + 1) (n + 1) := by omega
        rw [← hmn_eq, Finset.sum_range_succ,
          show min (m + 1) n = m + 1 by omega, Nat.sub_self, Nat.cast_zero, mul_zero,
          zero_smul, add_zero]
    rw [hpad, Finset.sum_range_succ', add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hch :
        ((m + 1).choose k : ℂ) * ((m + 1 - k : ℕ) : ℂ) =
          ((k + 1 : ℕ) : ℂ) * ((m + 1).choose (k + 1) : ℂ) := by
      exact_mod_cast (by
        rw [mul_comm ((k + 1 : ℕ))]
        exact (Nat.choose_succ_right_eq (m + 1) k).symm)
    have hfac :
        ((k.factorial : ℂ) / (2 : ℂ) ^ k) * ((k + 1 : ℕ) : ℂ) =
          (((k + 1).factorial : ℂ) / (2 : ℂ) ^ (k + 1)) * 2 := by
      rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]; ring
    simp only [Nat.succ_sub_succ]
    congr 1
    calc
      (k.factorial : ℂ) / (2 : ℂ) ^ k * ((m + 1).choose k : ℂ) * (n.choose k : ℂ) *
          ((m + 1 - k : ℕ) : ℂ)
          = ((k.factorial : ℂ) / (2 : ℂ) ^ k) *
              (((m + 1).choose k : ℂ) * ((m + 1 - k : ℕ) : ℂ)) * (n.choose k : ℂ) := by ring
      _ = (((k.factorial : ℂ) / (2 : ℂ) ^ k) * ((k + 1 : ℕ) : ℂ)) *
            ((m + 1).choose (k + 1) : ℂ) * (n.choose k : ℂ) := by rw [hch]; ring
      _ = ((k + 1).factorial : ℂ) / (2 : ℂ) ^ (k + 1) * 2 *
            ((m + 1).choose (k + 1) : ℂ) * (n.choose k : ℂ) := by rw [hfac]

private lemma weylWordSum_eq_cahill_glauber {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) :
    ∀ s m n : ℕ, m + n = s →
      weylWordSum a aDag m n = ((m + n).choose m : ℂ) • cahillSum a aDag m n := by
  intro s
  induction s with
  | zero =>
    intro m n hmn
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := ⟨by omega, by omega⟩
    simp [weylWordSum_zero_left, cahillSum]
  | succ s ih =>
    intro m n hmn
    rcases m with _ | m
    · simp [weylWordSum_zero_left, cahillSum]
    rcases n with _ | n
    · simp [weylWordSum_zero_right, cahillSum]
    rcases s with _ | s
    · omega
    rw [weylWordSum_succ_succ, ih m (n + 1) (by omega), ih (m + 1) n (by omega),
      Algebra.smul_mul_assoc, cahillSum_mul_a, Algebra.smul_mul_assoc, cahillSum_mul_aDag hccr,
      smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, cahillSum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rcases r with _ | k
    · have hc0 :
          ((m + (n + 1)).choose m : ℂ) + ((m + 1 + n).choose (m + 1) : ℂ) =
            ((m + 1 + (n + 1)).choose (m + 1) : ℂ) := by
        rw [show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega,
          show m + 1 + (n + 1) = m + n + 2 by omega]
        exact_mod_cast (Nat.choose_succ_succ (m + n + 1) m).symm
      simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.choose_zero_right,
        mul_one, smul_zero, add_zero, smul_smul, ← add_smul, hc0]
    · have hidc :
          ((m + n + 1).choose m : ℂ) * (m.choose (k + 1) : ℂ) * ((n + 1).choose (k + 1) : ℂ) +
              ((m + n + 1).choose (m + 1) : ℂ) * ((m + 1).choose (k + 1) : ℂ) *
                (n.choose (k + 1) : ℂ) +
              2 * (((m + n + 1).choose (m + 1) : ℂ) * ((m + 1).choose (k + 1) : ℂ) *
                (n.choose k : ℂ)) =
            ((m + n + 2).choose (m + 1) : ℂ) * ((m + 1).choose (k + 1) : ℂ) *
              ((n + 1).choose (k + 1) : ℂ) := by
        exact_mod_cast choose_cahill_glauber_step m n k
      dsimp only
      simp only [smul_smul]
      rw [← add_smul, ← add_smul]
      congr 1
      rw [show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega,
        show m + 1 + (n + 1) = m + n + 2 by omega]
      calc
        ((m + n + 1).choose m : ℂ) * (((k + 1).factorial : ℂ) / (2 : ℂ) ^ (k + 1) *
              (m.choose (k + 1) : ℂ) * ((n + 1).choose (k + 1) : ℂ)) +
            (((m + n + 1).choose (m + 1) : ℂ) * (((k + 1).factorial : ℂ) / (2 : ℂ) ^ (k + 1) *
              ((m + 1).choose (k + 1) : ℂ) * (n.choose (k + 1) : ℂ)) +
            ((m + n + 1).choose (m + 1) : ℂ) * (((k + 1).factorial : ℂ) / (2 : ℂ) ^ (k + 1) * 2 *
              ((m + 1).choose (k + 1) : ℂ) * (n.choose k : ℂ)))
            = (((k + 1).factorial : ℂ) / (2 : ℂ) ^ (k + 1)) *
                (((m + n + 1).choose m : ℂ) * (m.choose (k + 1) : ℂ) *
                  ((n + 1).choose (k + 1) : ℂ) +
                ((m + n + 1).choose (m + 1) : ℂ) * ((m + 1).choose (k + 1) : ℂ) *
                  (n.choose (k + 1) : ℂ) +
                2 * (((m + n + 1).choose (m + 1) : ℂ) * ((m + 1).choose (k + 1) : ℂ) *
                  (n.choose k : ℂ))) := by ring
        _ = (((k + 1).factorial : ℂ) / (2 : ℂ) ^ (k + 1)) *
              (((m + n + 2).choose (m + 1) : ℂ) * ((m + 1).choose (k + 1) : ℂ) *
                ((n + 1).choose (k + 1) : ℂ)) := by rw [hidc]
        _ = ((m + n + 2).choose (m + 1) : ℂ) * (((k + 1).factorial : ℂ) / (2 : ℂ) ^ (k + 1) *
              ((m + 1).choose (k + 1) : ℂ) * ((n + 1).choose (k + 1) : ℂ)) := by ring

/-- **Cahill–Glauber normal-ordering formula (`Eq. (228)`)**: for any ladder operators `a, a†`
satisfying `[a, a†] = 1`, the Weyl ordering `{a^m (a†)^n}_W` equals
`∑ l = 0..min m n, (l! / 2^l) C(m, l) C(n, l) (a†)^{n - l} a^{m - l}`. -/
theorem cahill_glauber_weylOrder {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) (m n : ℕ) :
    weylOrderDistinct a aDag m n =
      ∑ l ∈ Finset.range (min m n + 1),
        (((l.factorial : ℂ) / (2 : ℂ) ^ l) * (m.choose l : ℂ) * (n.choose l : ℂ)) •
          (aDag ^ (n - l) * a ^ (m - l)) := by
  have hne : ((m + n).choose m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (Nat.le_add_right m n))
  rw [weylOrderDistinct_def]
  change (((m + n).choose m : ℂ)⁻¹) • weylWordSum a aDag m n = cahillSum a aDag m n
  rw [weylWordSum_eq_cahill_glauber hccr (m + n) m n rfl, smul_smul, inv_mul_cancel₀ hne,
    one_smul]

/-- **Decomposition into Cahill–Glauber Weyl orderings (`preprint_1.tex:230`)**: for `0 < ℏ` and any
`q, p : A`, `weylOrderDistinct q p j k` expands into a linear combination of
`weylOrderDistinct (annihilationOfQP ℏ q p) (creationOfQP ℏ q p) d (j + k - d)` with coefficients
determined by `(1 + X)^j (1 - X)^k`. -/
theorem weylOrderDistinct_eq_sum_weylOrderDistinct_ladder {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) (q p : A) (j k : ℕ) :
    weylOrderDistinct q p j k =
      ∑ d ∈ Finset.range (j + k + 1),
        (((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
          ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
            (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff d : ℤ) : ℂ)) •
          weylOrderDistinct (annihilationOfQP ℏ q p) (creationOfQP ℏ q p) d (j + k - d) := by
  classical
  let a := annihilationOfQP ℏ q p
  let aDag := creationOfQP ℏ q p
  rw [← weylOrderForced_eq_weylOrderDistinct, weylOrderForced_eq_ladderSignProduct hℏ]
  have hsum_ladder :
      ∑ σ : Equiv.Perm (Fin (j + k)), ladderSignProduct a aDag j k σ =
        ∑ T : Finset (Fin (j + k)),
          (∑ σ : Equiv.Perm (Fin (j + k)), ∏ r ∈ T, stdSign j k (σ r)) •
            ((List.finRange (j + k)).map fun r ↦ if r ∈ T then a else aDag).prod := by
    have hperm : ∀ σ : Equiv.Perm (Fin (j + k)), ladderSignProduct a aDag j k σ =
        ∑ T : Finset (Fin (j + k)), (∏ r ∈ T, stdSign j k (σ r)) •
          ((List.finRange (j + k)).map fun r ↦ if r ∈ T then a else aDag).prod := fun σ ↦ by
      rw [ladderSignProduct_def]
      exact list_prod_add_smul a aDag (j + k) (fun r ↦ stdSign j k (σ r))
    simp_rw [hperm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun T _ ↦ (Finset.sum_smul).symm
  rw [hsum_ladder, Finset.smul_sum]
  have hterm : ∀ T : Finset (Fin (j + k)),
      (((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k) /
          ((Real.sqrt 2 : ℂ) ^ (j + k) * ((j + k).factorial : ℂ))) •
          ((∑ σ : Equiv.Perm (Fin (j + k)), ∏ r ∈ T, stdSign j k (σ r)) •
            ((List.finRange (j + k)).map fun r ↦ if r ∈ T then a else aDag).prod) =
        ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) •
          (((((j + k).choose T.card : ℂ)⁻¹) *
            ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
              (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff T.card : ℤ) : ℂ)) •
            ((List.finRange (j + k)).map fun r ↦ if r ∈ T then a else aDag).prod) := by
    intro T
    rw [smul_smul, smul_smul]
    congr 1
    calc
      ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k) /
          ((Real.sqrt 2 : ℂ) ^ (j + k) * ((j + k).factorial : ℂ)) *
            ∑ σ : Equiv.Perm (Fin (j + k)), ∏ r ∈ T, stdSign j k (σ r)
          = ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
              ((((j + k).factorial : ℂ)⁻¹) *
                ∑ σ : Equiv.Perm (Fin (j + k)), ∏ r ∈ T, stdSign j k (σ r)) := by ring
      _ = ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
            ((((j + k).choose T.card : ℂ)⁻¹) *
              ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
                (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff T.card : ℤ) : ℂ)) := by
          rw [sum_perm_prod_eq_choose_inv (stdSign j k) rfl, sum_powersetCard_stdSign_eq_coeff]
  simp_rw [hterm, ← Finset.smul_sum]
  have hpart :
      (Finset.univ : Finset (Finset (Fin (j + k)))) =
        (Finset.range (j + k + 1)).biUnion
          (fun d ↦ (Finset.univ : Finset (Fin (j + k))).powersetCard d) := by
    ext T
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨T.card, Nat.lt_succ_of_le (le_trans (Finset.card_le_univ T) (by simp)), rfl⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.range (j + k + 1) : Set ℕ)
        (fun d ↦ (Finset.univ : Finset (Fin (j + k))).powersetCard d) := by
    intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    exact hne ((Finset.mem_powersetCard.mp hT₁).2.symm.trans (Finset.mem_powersetCard.mp hT₂).2)
  have hsplit :
      (∑ T : Finset (Fin (j + k)),
          ((((j + k).choose T.card : ℂ)⁻¹) *
            ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
              (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff T.card : ℤ) : ℂ)) •
            ((List.finRange (j + k)).map fun r ↦ if r ∈ T then a else aDag).prod) =
        ∑ d ∈ Finset.range (j + k + 1),
          ∑ T ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard d,
            ((((j + k).choose T.card : ℂ)⁻¹) *
              ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
                (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff T.card : ℤ) : ℂ)) •
              ((List.finRange (j + k)).map fun r ↦ if r ∈ T then a else aDag).prod := by
    conv_lhs => rw [hpart, Finset.sum_biUnion hdisj]
  rw [hsplit, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : d ≤ j + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hcongr :
      ∀ T ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard d,
        ((((j + k).choose T.card : ℂ)⁻¹) *
            ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
              (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff T.card : ℤ) : ℂ)) •
            ((List.finRange (j + k)).map fun r ↦ if r ∈ T then a else aDag).prod =
          ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
              (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff d : ℤ) : ℂ) •
            ((((j + k).choose d : ℂ)⁻¹) •
              ((List.finRange (j + k)).map fun r ↦ if r ∈ T then a else aDag).prod) := by
    intro T hT
    rw [(Finset.mem_powersetCard.mp hT).2, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl hcongr, ← Finset.smul_sum, ← Finset.smul_sum, smul_smul,
    weylOrderDistinct_def, smul_smul, smul_smul]
  have hsum_cast :
      ∀ (n m : ℕ) (hm : d + m = n),
        (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
            ((List.finRange n).map fun r ↦ if r ∈ T then a else aDag).prod) =
          ∑ S ∈ (Finset.univ : Finset (Fin (d + m))).powersetCard d,
            weylDistinctWord a aDag d m S := by
    rintro _ m rfl
    simp [weylDistinctWord_def]
  have hsum_eq := hsum_cast (j + k) (j + k - d) (Nat.add_sub_of_le hd_le)
  have hch_eq : ((j + k).choose d : ℂ) = ((d + (j + k - d)).choose d : ℂ) := by
    rw [Nat.add_sub_of_le hd_le]
  rw [hsum_eq, ← hch_eq]

end CahillGlauber

/-! ### 3. Blasiak's Boson-String Normal-Ordering Formula (`Eqs. (234)–(252)`) -/

section Blasiak

/-- A boson string `\hat{X} = (a†)^{r_M} a^{s_M} \cdots (a†)^{r_1} a^{s_1}` (`Eq. (234)`),
where `r 0, s 0` sit at the rightmost position (`r_1, s_1`). -/
def bosonString {B : Type*} [Ring B] (a aDag : B) {M : ℕ} (r s : Fin M → ℕ) : B :=
  ((List.finRange M).reverse.map fun m ↦ aDag ^ r m * a ^ s m).prod

/-- Definitional unfolding lemma for `bosonString`. -/
theorem bosonString_def {B : Type*} [Ring B] (a aDag : B) {M : ℕ} (r s : Fin M → ℕ) :
    bosonString a aDag r s =
      ((List.finRange M).reverse.map fun m ↦ aDag ^ r m * a ^ s m).prod := by
  rfl

/-- Cumulative excess creation count `d_l = ∑_{m < l} (r_m - s_m)` (`Eq. (248)`). -/
def bosonNetShift {M : ℕ} (r s : Fin M → ℕ) (l : ℕ) : ℤ :=
  ∑ m : Fin M, if (m : ℕ) < l then (r m : ℤ) - (s m : ℤ) else 0

/-- Definitional unfolding lemma for `bosonNetShift`. -/
theorem bosonNetShift_def {M : ℕ} (r s : Fin M → ℕ) (l : ℕ) :
    bosonNetShift r s l =
      ∑ m : Fin M, if (m : ℕ) < l then (r m : ℤ) - (s m : ℤ) else 0 := by
  rfl

/-- Integer falling factorial `(x)_n = ∏_{t=0}^{n-1} (x - t)`. -/
def intDescFactorial (x : ℤ) (n : ℕ) : ℤ :=
  ∏ t ∈ Finset.range n, (x - (t : ℤ))

/-- Definitional unfolding lemma for `intDescFactorial`. -/
theorem intDescFactorial_def (x : ℤ) (n : ℕ) :
    intDescFactorial x n = ∏ t ∈ Finset.range n, (x - (t : ℤ)) := by
  rfl

/-- Blasiak normal-ordering coefficient `S_{r, s}(k)` (`Eq. (252)`). -/
def blasiakCoeff {M : ℕ} (r s : Fin M → ℕ) (k : ℕ) : ℚ :=
  (k.factorial : ℚ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℚ) * (-1 : ℚ) ^ (k - j) *
        ∏ m : Fin M, (intDescFactorial (bosonNetShift r s m + (j : ℤ)) (s m) : ℚ)

/-- Definitional unfolding lemma for `blasiakCoeff`. -/
theorem blasiakCoeff_def {M : ℕ} (r s : Fin M → ℕ) (k : ℕ) :
    blasiakCoeff r s k =
      (k.factorial : ℚ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℚ) * (-1 : ℚ) ^ (k - j) *
            ∏ m : Fin M, (intDescFactorial (bosonNetShift r s m + (j : ℤ)) (s m) : ℚ) := by
  rfl

private lemma intDescFactorial_cast_nat (j n : ℕ) :
    intDescFactorial (j : ℤ) n = (j.descFactorial n : ℤ) := by
  induction n with
  | zero => simp [intDescFactorial_def]
  | succ n ih =>
    rw [intDescFactorial_def, Finset.prod_range_succ, ← intDescFactorial_def, ih]
    rcases lt_or_ge j n with hlt | hle
    · have h1 : j.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      have h2 : j.descFactorial (n + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (lt_trans hlt (Nat.lt_succ_self n))
      simp [h1]
    · have hsub : (j : ℤ) - (n : ℤ) = ((j - n : ℕ) : ℤ) := by omega
      rw [hsub, ← Nat.cast_mul, mul_comm, ← Nat.descFactorial_succ]

private lemma intDescFactorial_eq_zero_of_nonneg_of_lt {x : ℤ} {n : ℕ} (hx : 0 ≤ x)
    (hxn : x < (n : ℤ)) : intDescFactorial x n = 0 := by
  lift x to ℕ using hx
  rw [intDescFactorial_cast_nat, Nat.descFactorial_eq_zero_iff_lt.mpr (by exact_mod_cast hxn),
    Nat.cast_zero]

private lemma bosonNetShift_zero {M : ℕ} (r s : Fin M → ℕ) :
    bosonNetShift r s 0 = 0 := by
  simp [bosonNetShift_def]

private lemma bosonNetShift_all {M : ℕ} (r s : Fin M → ℕ) :
    bosonNetShift r s M = ∑ m : Fin M, ((r m : ℤ) - (s m : ℤ)) := by
  rw [bosonNetShift_def]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [m.isLt]

private lemma bosonNetShift_castSucc {M : ℕ} (r s : Fin (M + 1) → ℕ) (l : ℕ) (hl : l ≤ M) :
    bosonNetShift (r ∘ Fin.castSucc) (s ∘ Fin.castSucc) l = bosonNetShift r s l := by
  rw [bosonNetShift_def, bosonNetShift_def, Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc, Fin.val_last, not_lt.mpr hl]

private lemma bosonNetShift_last {M : ℕ} (r s : Fin (M + 1) → ℕ) :
    bosonNetShift r s (M + 1) =
      bosonNetShift r s M + ((r (Fin.last M) : ℤ) - (s (Fin.last M) : ℤ)) := by
  rw [bosonNetShift_def, bosonNetShift_def, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero,
    Nat.lt_succ_self]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [m.isLt, Nat.lt_succ_of_lt m.isLt]

private lemma bosonNetShift_rev {M : ℕ} (r s : Fin M → ℕ) :
    bosonNetShift (fun m ↦ s (Fin.rev m)) (fun m ↦ r (Fin.rev m)) M = -bosonNetShift r s M := by
  rw [bosonNetShift_all, bosonNetShift_all, ← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun m _ ↦ by simp [Fin.revPerm]

private lemma polynomial_eval_nat_eq_sum_descFactorial (P : Polynomial ℚ) {N : ℕ}
    (hdeg : P.natDegree ≤ N) (j : ℕ) :
    P.eval (j : ℚ) =
      ∑ k ∈ Finset.range (N + 1),
        ((k.factorial : ℚ)⁻¹ *
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : ℚ) * (-1 : ℚ) ^ (k - l) * P.eval (l : ℚ)) *
          (j.descFactorial k : ℚ) := by
  have hshift := shift_eq_sum_fwdDiff_iter (h := (1 : ℚ)) (fun x : ℚ ↦ P.eval x) j 0
  simp only [nsmul_eq_mul, zero_add, mul_one] at hshift
  have hpad :
      (∑ k ∈ Finset.range (j + 1), (j.choose k : ℚ) * (fwdDiff (1 : ℚ))^[k] P.eval 0) =
        ∑ k ∈ Finset.range (N + 1), (j.choose k : ℚ) * (fwdDiff (1 : ℚ))^[k] P.eval 0 := by
    rcases le_or_gt j N with hjN | hNj
    · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjN)) fun k hk hnot ↦ ?_
      simp only [Finset.mem_range, not_lt] at hk hnot
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNj.le))
        fun k hk hnot ↦ ?_).symm
      simp only [Finset.mem_range, not_lt] at hk hnot
      rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (lt_of_le_of_lt hdeg (by omega)),
        Pi.zero_apply, mul_zero]
  rw [hshift, hpad]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfd := fwdDiff_iter_eq_sum_shift (h := (1 : ℚ)) (fun x : ℚ ↦ P.eval x) k 0
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    nsmul_eq_mul, zero_add, mul_one] at hfd
  have hch : (j.choose k : ℚ) = (k.factorial : ℚ)⁻¹ * (j.descFactorial k : ℚ) := by
    have hfac : (j.descFactorial k : ℚ) = (k.factorial : ℚ) * (j.choose k : ℚ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose j k
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
      one_mul]
  rw [hfd, hch]
  have hsum_congr :
      ∑ l ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - l) * (k.choose l : ℚ) * P.eval (l : ℚ) =
        ∑ l ∈ Finset.range (k + 1), (k.choose l : ℚ) * (-1 : ℚ) ^ (k - l) * P.eval (l : ℚ) :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum_congr]; ring

private noncomputable def blasiakPoly {M : ℕ} (r s : Fin M → ℕ) : Polynomial ℚ :=
  ∏ m : Fin M, ∏ t ∈ Finset.range (s m),
    (Polynomial.X + Polynomial.C ((bosonNetShift r s m : ℚ) - (t : ℚ)))

private lemma blasiakPoly_eval_nat {M : ℕ} (r s : Fin M → ℕ) (j : ℕ) :
    (blasiakPoly r s).eval (j : ℚ) =
      ∏ m : Fin M, (intDescFactorial (bosonNetShift r s m + (j : ℤ)) (s m) : ℚ) := by
  rw [blasiakPoly, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Polynomial.eval_prod, intDescFactorial_def, Int.cast_prod]
  refine Finset.prod_congr rfl fun t _ ↦ by simp; ring

private lemma blasiakPoly_natDegree {M : ℕ} (r s : Fin M → ℕ) :
    (blasiakPoly r s).natDegree = ∑ m : Fin M, s m := by
  have hmonic : ∀ m ∈ (Finset.univ : Finset (Fin M)),
      (∏ t ∈ Finset.range (s m),
        (Polynomial.X + Polynomial.C ((bosonNetShift r s m : ℚ) - (t : ℚ)))).Monic :=
    fun m _ ↦ Polynomial.monic_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_add_C _
  rw [blasiakPoly, Polynomial.natDegree_prod_of_monic _ _ hmonic]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.natDegree_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_add_C _]
  have hdeg1 : ∀ t ∈ Finset.range (s m),
      (Polynomial.X + Polynomial.C ((bosonNetShift r s m : ℚ) - (t : ℚ))).natDegree = 1 :=
    fun t _ ↦ Polynomial.natDegree_X_add_C _
  rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma blasiakCoeff_eq_zero_of_lt {M : ℕ} (hM : 0 < M) (r s : Fin M → ℕ) {k : ℕ}
    (hk : k < s ⟨0, hM⟩) : blasiakCoeff r s k = 0 := by
  rw [blasiakCoeff_def]
  have hzero : ∀ j ∈ Finset.range (k + 1),
      (k.choose j : ℚ) * (-1 : ℚ) ^ (k - j) *
        ∏ m : Fin M, (intDescFactorial (bosonNetShift r s m + (j : ℤ)) (s m) : ℚ) = 0 := by
    intro j hj
    have hjk : j < s ⟨0, hM⟩ := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk
    have hm0 : intDescFactorial (bosonNetShift r s 0 + (j : ℤ)) (s ⟨0, hM⟩) = 0 := by
      rw [bosonNetShift_zero, zero_add]
      exact intDescFactorial_eq_zero_of_nonneg_of_lt (Int.natCast_nonneg j) (by exact_mod_cast hjk)
    have hprod0 :
        ∏ m : Fin M, (intDescFactorial (bosonNetShift r s m + (j : ℤ)) (s m) : ℚ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hM⟩) (by simp only [hm0, Int.cast_zero])
    rw [hprod0, mul_zero]
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma prod_intDescFactorial_eq_sum_blasiakCoeff {M : ℕ} (hM : 0 < M) (r s : Fin M → ℕ)
    (j : ℕ) :
    (∏ m : Fin M, (intDescFactorial (bosonNetShift r s m + (j : ℤ)) (s m) : ℚ)) =
      ∑ k ∈ Finset.Icc (s ⟨0, hM⟩) (∑ m : Fin M, s m),
        blasiakCoeff r s k * (j.descFactorial k : ℚ) := by
  rw [← blasiakPoly_eval_nat,
    polynomial_eval_nat_eq_sum_descFactorial (blasiakPoly r s) (blasiakPoly_natDegree r s).le j]
  simp_rw [blasiakPoly_eval_nat, ← blasiakCoeff_def]
  have hle : s ⟨0, hM⟩ ≤ ∑ m : Fin M, s m :=
    Finset.single_le_sum (fun m _ ↦ Nat.zero_le (s m)) (Finset.mem_univ (⟨0, hM⟩ : Fin M))
  rw [← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le _) (Nat.le_succ_of_le hle)]
  have hlt_zero :
      ∑ k ∈ Finset.Ico 0 (s ⟨0, hM⟩), blasiakCoeff r s k * (j.descFactorial k : ℚ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [blasiakCoeff_eq_zero_of_lt hM r s (Finset.mem_Ico.mp hk).2, zero_mul]
  rw [hlt_zero, zero_add]
  refine Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

private lemma weylMulX_pow_X_pow (a b : ℕ) :
    (MvPolynomial.weylMulX ℚ (σ := Unit) () ^ a)
        ((MvPolynomial.X () : MvPolynomial Unit ℚ) ^ b) =
      (MvPolynomial.X () : MvPolynomial Unit ℚ) ^ (b + a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, MvPolynomial.weylMulX_apply, mul_comm (MvPolynomial.X ()),
      ← pow_succ, add_assoc]

private lemma toPoly_D_pow_X_pow (s j : ℕ) :
    WeylAlgebra.toPolynomialEndAlgHom ℚ Unit (WeylAlgebra.D ℚ () ^ s)
        ((MvPolynomial.X () : MvPolynomial Unit ℚ) ^ j) =
      (j.descFactorial s : ℚ) • (MvPolynomial.X () : MvPolynomial Unit ℚ) ^ (j - s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, ih, WeylAlgebra.toPolynomialEndAlgHom_D,
      LinearMap.map_smul, MvPolynomial.weylPderiv_apply, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, mul_one, ← MvPolynomial.C_eq_natCast,
      MvPolynomial.C_eq_algebraMap, ← Algebra.smul_def, smul_smul, ← Nat.cast_mul,
      mul_comm (j.descFactorial s) (j - s), ← Nat.descFactorial_succ, Nat.sub_sub]

private lemma toPoly_X_pow_mul_D_pow_X_pow (r s j : ℕ) :
    WeylAlgebra.toPolynomialEndAlgHom ℚ Unit (WeylAlgebra.X ℚ () ^ r * WeylAlgebra.D ℚ () ^ s)
        ((MvPolynomial.X () : MvPolynomial Unit ℚ) ^ j) =
      (intDescFactorial (j : ℤ) s : ℚ) •
        (MvPolynomial.X () : MvPolynomial Unit ℚ) ^ (j - s + r) := by
  rw [map_mul, mul_apply_eq_comp, toPoly_D_pow_X_pow, map_pow,
    WeylAlgebra.toPolynomialEndAlgHom_X, LinearMap.map_smul, weylMulX_pow_X_pow,
    intDescFactorial_cast_nat, Int.cast_natCast]

private lemma toPoly_bosonString_X_pow :
    ∀ (M : ℕ) (r s : Fin M → ℕ) (j : ℕ),
      ((∃ m : Fin M,
          0 ≤ bosonNetShift r s m + (j : ℤ) ∧ bosonNetShift r s m + (j : ℤ) < (s m : ℤ)) ∧
        WeylAlgebra.toPolynomialEndAlgHom ℚ Unit
            (bosonString (WeylAlgebra.D ℚ ()) (WeylAlgebra.X ℚ ()) r s)
            ((MvPolynomial.X () : MvPolynomial Unit ℚ) ^ j) = 0 ∧
        (∏ m : Fin M, intDescFactorial (bosonNetShift r s m + (j : ℤ)) (s m)) = 0) ∨
      (0 ≤ bosonNetShift r s M + (j : ℤ) ∧
        WeylAlgebra.toPolynomialEndAlgHom ℚ Unit
            (bosonString (WeylAlgebra.D ℚ ()) (WeylAlgebra.X ℚ ()) r s)
            ((MvPolynomial.X () : MvPolynomial Unit ℚ) ^ j) =
          (∏ m : Fin M, (intDescFactorial (bosonNetShift r s m + (j : ℤ)) (s m) : ℚ)) •
            (MvPolynomial.X () : MvPolynomial Unit ℚ) ^ (bosonNetShift r s M + (j : ℤ)).toNat)
  | 0, _, _, j =>
      Or.inr ⟨by simp [bosonNetShift_zero], by simp [bosonString_def, bosonNetShift_zero]⟩
  | M + 1, r, s, j => by
    have ih := toPoly_bosonString_X_pow M (r ∘ Fin.castSucc) (s ∘ Fin.castSucc) j
    have hsplit :
        bosonString (WeylAlgebra.D ℚ ()) (WeylAlgebra.X ℚ ()) r s =
          (WeylAlgebra.X ℚ () ^ r (Fin.last M) * WeylAlgebra.D ℚ () ^ s (Fin.last M)) *
            bosonString (WeylAlgebra.D ℚ ()) (WeylAlgebra.X ℚ ())
              (r ∘ Fin.castSucc) (s ∘ Fin.castSucc) := by
      rw [bosonString_def, list_finRange_reverse_add_one, List.map_cons, List.prod_cons,
        List.map_map, bosonString_def]
      rfl
    have hshift : ∀ m : Fin M,
        bosonNetShift (r ∘ Fin.castSucc) (s ∘ Fin.castSucc) m = bosonNetShift r s m.castSucc :=
      fun m ↦ bosonNetShift_castSucc r s m m.isLt.le
    have hshiftM :
        bosonNetShift (r ∘ Fin.castSucc) (s ∘ Fin.castSucc) M = bosonNetShift r s M :=
      bosonNetShift_castSucc r s M le_rfl
    rcases ih with ⟨⟨m, hm0, hms⟩, hact0, hprod0⟩ | ⟨hM0, hact⟩
    · left
      refine ⟨⟨m.castSucc, by rwa [← hshift m], by rwa [← hshift m]⟩, ?_, ?_⟩
      · rw [hsplit, map_mul, mul_apply_eq_comp, hact0, map_zero]
      · rw [Fin.prod_univ_castSucc]
        have hcast :
            (∏ i : Fin M, intDescFactorial (bosonNetShift r s i.castSucc + (j : ℤ))
              (s i.castSucc)) = 0 := by simpa [hshift] using hprod0
        rw [hcast, zero_mul]
    · rw [hshiftM] at hM0 hact
      set n : ℕ := (bosonNetShift r s M + (j : ℤ)).toNat
      have hn : (n : ℤ) = bosonNetShift r s M + (j : ℤ) := Int.toNat_of_nonneg hM0
      rcases lt_or_ge n (s (Fin.last M)) with hns | hsn
      · left
        refine ⟨⟨Fin.last M, by simpa [Fin.val_last] using hM0,
          by simpa [Fin.val_last, ← hn] using hns⟩, ?_, ?_⟩
        · rw [hsplit, map_mul, mul_apply_eq_comp, hact, LinearMap.map_smul,
            toPoly_X_pow_mul_D_pow_X_pow,
            intDescFactorial_eq_zero_of_nonneg_of_lt (Int.natCast_nonneg n) (by exact_mod_cast hns),
            Int.cast_zero, zero_smul, smul_zero]
        · rw [Fin.prod_univ_castSucc, Fin.val_last, ← hn,
            intDescFactorial_eq_zero_of_nonneg_of_lt (Int.natCast_nonneg n) (by exact_mod_cast hns),
            mul_zero]
      · right
        have hM1 : 0 ≤ bosonNetShift r s (M + 1) + (j : ℤ) := by
          rw [bosonNetShift_last, add_right_comm, ← hn]; omega
        have hexp : n - s (Fin.last M) + r (Fin.last M) =
            (bosonNetShift r s (M + 1) + (j : ℤ)).toNat := by
          rw [bosonNetShift_last, add_right_comm, ← hn]; omega
        refine ⟨hM1, ?_⟩
        rw [hsplit, map_mul, mul_apply_eq_comp, hact, LinearMap.map_smul,
          toPoly_X_pow_mul_D_pow_X_pow, hexp, smul_smul, Fin.prod_univ_castSucc,
          Fin.val_last, ← hn]
        congr 2
        exact Finset.prod_congr rfl fun m _ ↦ by rw [hshift m]; rfl

private lemma toPoly_bosonString_X_pow_eq {M : ℕ} (r s : Fin M → ℕ) (j : ℕ) :
    WeylAlgebra.toPolynomialEndAlgHom ℚ Unit
        (bosonString (WeylAlgebra.D ℚ ()) (WeylAlgebra.X ℚ ()) r s)
        ((MvPolynomial.X () : MvPolynomial Unit ℚ) ^ j) =
      (∏ m : Fin M, (intDescFactorial (bosonNetShift r s m + (j : ℤ)) (s m) : ℚ)) •
        (MvPolynomial.X () : MvPolynomial Unit ℚ) ^ (bosonNetShift r s M + (j : ℤ)).toNat := by
  rcases toPoly_bosonString_X_pow M r s j with ⟨_, hact0, hprod0⟩ | ⟨_, hact⟩
  · have hq0 : (∏ m : Fin M, (intDescFactorial (bosonNetShift r s m + (j : ℤ)) (s m) : ℚ)) = 0 := by
      exact_mod_cast hprod0
    rw [hact0, hq0, zero_smul]
  · exact hact

private lemma bosonString_weylRat_eq_normalOrder_nonneg {M : ℕ} (hM : 0 < M) (r s : Fin M → ℕ)
    (hd : 0 ≤ bosonNetShift r s M) :
    bosonString (WeylAlgebra.D ℚ ()) (WeylAlgebra.X ℚ ()) r s =
      ∑ k ∈ Finset.Icc (s ⟨0, hM⟩) (∑ m : Fin M, s m),
        blasiakCoeff r s k •
          (WeylAlgebra.X ℚ () ^ (bosonNetShift r s M + (k : ℤ)).toNat *
            WeylAlgebra.D ℚ () ^ k) := by
  apply WeylAlgebra.toPolynomialEndAlgHom_injective ℚ Unit
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    let j : ℕ := α ()
    have hmono : MvPolynomial.monomial α c =
        c • (MvPolynomial.X () : MvPolynomial Unit ℚ) ^ j := by
      rw [show α = Finsupp.single () j from Finsupp.unique_single α,
        ← MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.C_eq_algebraMap, Algebra.smul_def]
    rw [hmono, LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    rw [toPoly_bosonString_X_pow_eq, map_sum]
    simp only [map_smul, LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply,
      toPoly_X_pow_mul_D_pow_X_pow, intDescFactorial_cast_nat, Int.cast_natCast]
    have hterm : ∀ k ∈ Finset.Icc (s ⟨0, hM⟩) (∑ m : Fin M, s m),
        blasiakCoeff r s k • ((j.descFactorial k : ℚ) •
            (MvPolynomial.X () : MvPolynomial Unit ℚ) ^ (j - k + (bosonNetShift r s M + k).toNat)) =
          (blasiakCoeff r s k * (j.descFactorial k : ℚ)) •
            (MvPolynomial.X () : MvPolynomial Unit ℚ) ^ (bosonNetShift r s M + (j : ℤ)).toNat := by
      intro k _
      rw [smul_smul]
      rcases lt_or_ge j k with hjk | hkj
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjk, Nat.cast_zero, mul_zero, zero_smul,
          zero_smul]
      · rw [show j - k + (bosonNetShift r s M + (k : ℤ)).toNat =
          (bosonNetShift r s M + (j : ℤ)).toNat by omega]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul,
      ← prod_intDescFactorial_eq_sum_blasiakCoeff hM r s j]
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂, map_add]

private lemma isWeylPair_op_D_X_rat :
    IsWeylPair (fun _ : Unit ↦ MulOpposite.op (WeylAlgebra.D ℚ ()))
      (fun _ : Unit ↦ MulOpposite.op (WeylAlgebra.X ℚ ())) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    fun _ ↦ ?_⟩
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_one, ← MulOpposite.op_add]
  congr 1
  exact WeylAlgebra.D_mul_X_self ()

private noncomputable def swapOpRatAlgHom :
    WeylAlgebra ℚ Unit →ₐ[ℚ] (WeylAlgebra ℚ Unit)ᵐᵒᵖ :=
  WeylAlgebra.lift ℚ
    ⟨(fun _ : Unit ↦ MulOpposite.op (WeylAlgebra.D ℚ ()),
      fun _ : Unit ↦ MulOpposite.op (WeylAlgebra.X ℚ ())), isWeylPair_op_D_X_rat⟩

private noncomputable def swapOpRat (w : WeylAlgebra ℚ Unit) : WeylAlgebra ℚ Unit :=
  (swapOpRatAlgHom w).unop

private lemma swapOpRat_involutive (w : WeylAlgebra ℚ Unit) : swapOpRat (swapOpRat w) = w := by
  induction w using WeylAlgebra.induction_on with
  | halg r =>
    rw [swapOpRat, swapOpRat, AlgHom.commutes]
    change (swapOpRatAlgHom (algebraMap ℚ (WeylAlgebra ℚ Unit) r)).unop = _
    rw [AlgHom.commutes]
    rfl
  | hX i =>
    simp only [swapOpRat, swapOpRatAlgHom, WeylAlgebra.lift_X, MulOpposite.unop_op,
      WeylAlgebra.lift_D]
  | hD i =>
    simp only [swapOpRat, swapOpRatAlgHom, WeylAlgebra.lift_D, MulOpposite.unop_op,
      WeylAlgebra.lift_X]
  | hadd a b ha hb =>
    simp only [swapOpRat, map_add, MulOpposite.unop_add] at ha hb ⊢
    rw [ha, hb]
  | hmul a b ha hb =>
    simp only [swapOpRat, map_mul, MulOpposite.unop_mul] at ha hb ⊢
    rw [hb, ha]

private lemma swapOpRat_bosonString {M : ℕ} (r s : Fin M → ℕ) :
    swapOpRat (bosonString (WeylAlgebra.D ℚ ()) (WeylAlgebra.X ℚ ()) r s) =
      bosonString (WeylAlgebra.D ℚ ()) (WeylAlgebra.X ℚ ())
        (fun m ↦ s (Fin.rev m)) (fun m ↦ r (Fin.rev m)) := by
  rw [bosonString_def, bosonString_def]
  have hprod :
      swapOpRat ((List.finRange M).reverse.map fun m ↦
          WeylAlgebra.X ℚ () ^ r m * WeylAlgebra.D ℚ () ^ s m).prod =
        ((List.finRange M).map fun m ↦
          WeylAlgebra.X ℚ () ^ s m * WeylAlgebra.D ℚ () ^ r m).prod := by
    have hgen : ∀ l : List (Fin M),
        swapOpRat (l.reverse.map fun m ↦
            WeylAlgebra.X ℚ () ^ r m * WeylAlgebra.D ℚ () ^ s m).prod =
          (l.map fun m ↦ WeylAlgebra.X ℚ () ^ s m * WeylAlgebra.D ℚ () ^ r m).prod := by
      intro l
      induction l with
      | nil => simp [swapOpRat]
      | cons m tl ih =>
        rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, List.map_cons, List.prod_cons]
        simp only [swapOpRat, map_mul, map_pow, MulOpposite.unop_mul, ← MulOpposite.op_pow,
          swapOpRatAlgHom, WeylAlgebra.lift_X, WeylAlgebra.lift_D, MulOpposite.unop_op] at ih ⊢
        rw [ih]
    exact hgen (List.finRange M)
  rw [hprod]
  conv_lhs => rw [← list_finRange_reverse_map_rev M, List.map_map]
  rfl

private lemma bosonString_weylRat_eq_normalOrder_neg {M : ℕ} (hM : 0 < M) (r s : Fin M → ℕ)
    (hd : bosonNetShift r s M < 0) :
    bosonString (WeylAlgebra.D ℚ ()) (WeylAlgebra.X ℚ ()) r s =
      ∑ k ∈ Finset.Icc (r ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) (∑ m : Fin M, r m),
        blasiakCoeff (fun m ↦ s (Fin.rev m)) (fun m ↦ r (Fin.rev m)) k •
          (WeylAlgebra.X ℚ () ^ k *
            WeylAlgebra.D ℚ () ^ (-bosonNetShift r s M + (k : ℤ)).toNat) := by
  let r' : Fin M → ℕ := fun m ↦ s (Fin.rev m)
  let s' : Fin M → ℕ := fun m ↦ r (Fin.rev m)
  have hs0 : s' ⟨0, hM⟩ = r ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
    dsimp [s']
    exact congrArg r (Fin.ext (by simp [Fin.val_rev]))
  have hsum_eq : (∑ m : Fin M, s' m) = ∑ m : Fin M, r m := by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp [s', Fin.revPerm]
  have hnonneg :=
    bosonString_weylRat_eq_normalOrder_nonneg hM r' s' (by rw [bosonNetShift_rev]; omega)
  rw [hs0, hsum_eq, bosonNetShift_rev] at hnonneg
  have hinv := congrArg swapOpRat hnonneg
  rw [← swapOpRat_bosonString, swapOpRat_involutive] at hinv
  rw [hinv]
  change (swapOpRatAlgHom _).unop = _
  have hunop_sum : ∀ (t : Finset ℕ) (f : ℕ → (WeylAlgebra ℚ Unit)ᵐᵒᵖ),
      (∑ k ∈ t, f k).unop = ∑ k ∈ t, (f k).unop := fun t f ↦ by
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, MulOpposite.unop_add, ih, Finset.sum_cons]
  rw [map_sum, hunop_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_smul, map_mul, map_pow, MulOpposite.unop_smul, MulOpposite.unop_mul,
    ← MulOpposite.op_pow, swapOpRatAlgHom, WeylAlgebra.lift_X, WeylAlgebra.lift_D,
    MulOpposite.unop_op]
  rfl

private noncomputable def weylRatLift {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) : WeylAlgebra ℚ Unit →+* A :=
  let φ : WeylAlgebra ℂ Unit →ₐ[ℂ] A :=
    WeylAlgebra.lift ℂ ⟨(fun _ : Unit ↦ aDag, fun _ : Unit ↦ a),
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
        fun _ ↦ sub_eq_iff_eq_add'.mp hccr⟩⟩
  φ.toRingHom.comp (WeylAlgebra.mapRingHom (algebraMap ℚ ℂ))

private lemma weylRatLift_X {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) :
    weylRatLift hccr (WeylAlgebra.X ℚ ()) = aDag := by
  simp [weylRatLift, WeylAlgebra.mapRingHom_X, WeylAlgebra.lift_X]

private lemma weylRatLift_D {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) :
    weylRatLift hccr (WeylAlgebra.D ℚ ()) = a := by
  simp [weylRatLift, WeylAlgebra.mapRingHom_D, WeylAlgebra.lift_D]

private lemma weylRatLift_smul {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) (q : ℚ) (w : WeylAlgebra ℚ Unit) :
    weylRatLift hccr (q • w) = (q : ℂ) • weylRatLift hccr w := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  dsimp [weylRatLift]
  rw [WeylAlgebra.mapRingHom_algebraMap]
  exact AlgHom.commutes _ (q : ℂ)

private lemma weylRatLift_bosonString {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) {M : ℕ} (r s : Fin M → ℕ) :
    weylRatLift hccr (bosonString (WeylAlgebra.D ℚ ()) (WeylAlgebra.X ℚ ()) r s) =
      bosonString a aDag r s := by
  rw [bosonString_def, bosonString_def, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ ↦ by simp [weylRatLift_X, weylRatLift_D]

/-- **Blasiak's normal-ordering formula (`Eq. (240)`, case `d_M ≥ 0`)**: for
`[Ring A] [Algebra ℂ A]` with `[a, a†] = 1` and `0 < M`, whenever `0 ≤ bosonNetShift r s M`,
`bosonString a aDag r s = ∑ k ∈ Icc (s 0) (∑ m, s m), S_{r, s}(k) • (a†)^{d_M + k} a^k`. -/
theorem bosonString_eq_normalOrder_nonneg {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) {M : ℕ} (hM : 0 < M) (r s : Fin M → ℕ)
    (hd : 0 ≤ bosonNetShift r s M) :
    bosonString a aDag r s =
      ∑ k ∈ Finset.Icc (s ⟨0, hM⟩) (∑ m : Fin M, s m),
        (blasiakCoeff r s k : ℂ) • (aDag ^ (bosonNetShift r s M + k).toNat * a ^ k) := by
  have h := congrArg (weylRatLift hccr) (bosonString_weylRat_eq_normalOrder_nonneg hM r s hd)
  rw [weylRatLift_bosonString hccr r s, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weylRatLift_smul, map_mul, map_pow, map_pow, weylRatLift_X, weylRatLift_D]

/-- **Blasiak's normal-ordering formula (`Eq. (243)`, case `d_M < 0`)**: for
`[Ring A] [Algebra ℂ A]` with `[a, a†] = 1` and `0 < M`, whenever `bosonNetShift r s M < 0`,
`bosonString a aDag r s = ∑ k ∈ Icc (r (M - 1)) (∑ m, r m), S_{s̄, r̄}(k) • (a†)^k a^{-d_M + k}`. -/
theorem bosonString_eq_normalOrder_neg {A : Type*} [Ring A] [Algebra ℂ A] {a aDag : A}
    (hccr : a * aDag - aDag * a = 1) {M : ℕ} (hM : 0 < M) (r s : Fin M → ℕ)
    (hd : bosonNetShift r s M < 0) :
    bosonString a aDag r s =
      ∑ k ∈ Finset.Icc (r ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩) (∑ m : Fin M, r m),
        (blasiakCoeff (fun m ↦ s (Fin.rev m)) (fun m ↦ r (Fin.rev m)) k : ℂ) •
          (aDag ^ k * a ^ (-bosonNetShift r s M + k).toNat) := by
  have h := congrArg (weylRatLift hccr) (bosonString_weylRat_eq_normalOrder_neg hM r s hd)
  rw [weylRatLift_bosonString hccr r s, map_sum] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weylRatLift_smul, map_mul, map_pow, map_pow, weylRatLift_X, weylRatLift_D]

end Blasiak

/-! ### 4. Boson-String Decomposition of `weylOrderDistinct q p j k` (`preprint_1.tex:254`) -/

section BosonStringDecomposition

private lemma word_eq_bosonString {B : Type*} [Ring B] (a aDag : B) (n : ℕ)
    (T : Finset (Fin n)) :
    ((List.finRange n).map fun r ↦ if r ∈ T then a else aDag).prod =
      bosonString a aDag (fun m ↦ if Fin.rev m ∈ T then 0 else 1)
        (fun m ↦ if Fin.rev m ∈ T then 1 else 0) := by
  rw [bosonString_def]
  have hrev : (List.finRange n).reverse = (List.finRange n).map Fin.rev := by
    have h := congrArg (List.map Fin.rev) (list_finRange_reverse_map_rev n)
    simpa [List.map_map, Function.comp_def, Fin.rev_involutive] using h
  rw [hrev, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ ↦ ?_
  simp only [Function.comp_def]
  rw [Fin.rev_involutive r]
  by_cases hr : r ∈ T <;> simp [hr]

/-- **Boson-string expansion of a single Weyl word (`preprint_1.tex:254`)**: for `0 < ℏ` and any
`S : Finset (Fin (j + k))` with `S.card = j`, `weylDistinctWord q p j k S` expands as a linear
combination of `bosonString (annihilationOfQP ℏ q p) (creationOfQP ℏ q p)`s of `j + k`
single-operator factors (`r m + s m = 1`). -/
theorem weylDistinctWord_eq_sum_bosonString {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) (q p : A) {j k : ℕ} {S : Finset (Fin (j + k))} (hS : S.card = j) :
    weylDistinctWord q p j k S =
      ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) •
        ∑ T : Finset (Fin (j + k)),
          ((-1 : ℂ) ^ (T \ S).card) •
            bosonString (annihilationOfQP ℏ q p) (creationOfQP ℏ q p)
              (fun m ↦ if Fin.rev m ∈ T then 0 else 1)
              (fun m ↦ if Fin.rev m ∈ T then 1 else 0) := by
  classical
  let a := annihilationOfQP ℏ q p
  let aDag := creationOfQP ℏ q p
  have hq : q = (Real.sqrt (ℏ / 2) : ℂ) • (aDag + a) := by
    simpa [qOfLadder_def, a, aDag] using q_eq_of_annihilation_creation hℏ q p
  have hp : p = (Complex.I * (Real.sqrt (ℏ / 2) : ℂ)) • (aDag - a) := by
    simpa [pOfLadder_def, a, aDag] using p_eq_of_annihilation_creation hℏ q p
  have hsqrt : (Real.sqrt (ℏ / 2) : ℂ) = (Real.sqrt ℏ : ℂ) / (Real.sqrt 2 : ℂ) := by
    exact_mod_cast Real.sqrt_div hℏ.le 2
  let c : Fin (j + k) → ℂ := fun r ↦
    if r ∈ S then (Real.sqrt (ℏ / 2) : ℂ) else Complex.I * (Real.sqrt (ℏ / 2) : ℂ)
  let sgn : Fin (j + k) → ℂ := fun r ↦ if r ∈ S then 1 else -1
  have hrewrite :
      (List.finRange (j + k)).map (fun r ↦ if r ∈ S then q else p) =
        (List.finRange (j + k)).map (fun r ↦ c r • (aDag + sgn r • a)) := by
    refine List.map_congr_left fun r _ ↦ ?_
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceIte, c, sgn, one_smul, hq]
    · simp only [hr, ↓reduceIte, c, sgn, neg_smul, one_smul, ← sub_eq_add_neg, hp]
  have hlist_smul :
      ((List.finRange (j + k)).map fun r ↦ c r • (aDag + sgn r • a)).prod =
        ((List.finRange (j + k)).map c).prod •
          ((List.finRange (j + k)).map fun r ↦ aDag + sgn r • a).prod := by
    clear hrewrite
    induction (List.finRange (j + k)) with
    | nil => simp
    | cons r tl ih =>
      simp only [List.map_cons, List.prod_cons, ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul]
      rw [mul_comm (List.map c tl).prod (c r)]
  have hSc_card : Sᶜ.card = k := by
    have := Finset.card_compl S
    rw [Fintype.card_fin, hS] at this
    omega
  have hprod_c :
      ((List.finRange (j + k)).map c).prod =
        (Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k) := by
    rw [← Fin.prod_univ_def]
    have hcfun : ∀ r : Fin (j + k),
        c r = (Real.sqrt (ℏ / 2) : ℂ) * if r ∈ S then 1 else Complex.I := fun r ↦ by
      simp only [c]; split_ifs <;> ring
    simp_rw [hcfun, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
      Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hfilt : (Finset.univ.filter (fun r : Fin (j + k) ↦ r ∉ S)).card = k := by
      simpa [Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_filter] using hSc_card
    rw [hfilt, hsqrt, div_pow]
    ring
  rw [weylDistinctWord_def, hrewrite, hlist_smul, hprod_c, list_prod_add_smul a aDag (j + k) sgn]
  congr 1
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hsgn : (∏ r ∈ T, sgn r) = (-1 : ℂ) ^ (T \ S).card := by
    simp only [sgn, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 2; ext r; simp [Finset.mem_filter, Finset.mem_sdiff]
  rw [hsgn, word_eq_bosonString a aDag (j + k) T]

/-- **Boson-string expansion of `weylOrderDistinct q p j k` (`preprint_1.tex:254`)**: averaging
`weylDistinctWord_eq_sum_bosonString` over all `N_{jk}` distinct word orderings expresses
`weylOrderDistinct q p j k` as a linear combination of `bosonString`s of length `j + k`. -/
theorem weylOrderDistinct_eq_sum_bosonString {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) (q p : A) (j k : ℕ) :
    weylOrderDistinct q p j k =
      (((j + k).choose j : ℂ)⁻¹ *
          ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k))) •
        ∑ S ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard j,
          ∑ T : Finset (Fin (j + k)),
            ((-1 : ℂ) ^ (T \ S).card) •
              bosonString (annihilationOfQP ℏ q p) (creationOfQP ℏ q p)
                (fun m ↦ if Fin.rev m ∈ T then 0 else 1)
                (fun m ↦ if Fin.rev m ∈ T then 1 else 0) := by
  rw [weylOrderDistinct_def]
  have hword :
      ∀ S ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard j,
        weylDistinctWord q p j k S =
          ((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) •
            ∑ T : Finset (Fin (j + k)),
              ((-1 : ℂ) ^ (T \ S).card) •
                bosonString (annihilationOfQP ℏ q p) (creationOfQP ℏ q p)
                  (fun m ↦ if Fin.rev m ∈ T then 0 else 1)
                  (fun m ↦ if Fin.rev m ∈ T then 1 else 0) :=
    fun S hS ↦ weylDistinctWord_eq_sum_bosonString hℏ q p (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_congr rfl hword, ← Finset.smul_sum, smul_smul]

/-- **Grouped boson-string expansion of `weylOrderDistinct q p j k`**: combining
`weylOrderDistinct_eq_sum_weylOrderDistinct_ladder` with `bosonString`s grouped by ladder-weight
`d = T.card`. -/
theorem weylOrderDistinct_eq_sum_bosonString_ladder {A : Type*} [Ring A] [Algebra ℂ A]
    {ℏ : ℝ} (hℏ : 0 < ℏ) (q p : A) (j k : ℕ) :
    weylOrderDistinct q p j k =
      ∑ d ∈ Finset.range (j + k + 1),
        (((Real.sqrt ℏ : ℂ) ^ (j + k) * Complex.I ^ k / (Real.sqrt 2 : ℂ) ^ (j + k)) *
          ((((1 + Polynomial.X : Polynomial ℤ) ^ j *
            (1 - Polynomial.X : Polynomial ℤ) ^ k).coeff d : ℤ) : ℂ) *
          (((j + k).choose d : ℂ)⁻¹)) •
          ∑ T ∈ (Finset.univ : Finset (Fin (j + k))).powersetCard d,
            bosonString (annihilationOfQP ℏ q p) (creationOfQP ℏ q p)
              (fun m ↦ if Fin.rev m ∈ T then 0 else 1)
              (fun m ↦ if Fin.rev m ∈ T then 1 else 0) := by
  let a := annihilationOfQP ℏ q p
  let aDag := creationOfQP ℏ q p
  rw [weylOrderDistinct_eq_sum_weylOrderDistinct_ladder hℏ q p j k]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_le : d ≤ j + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  rw [weylOrderDistinct_def, smul_smul]
  have hsum_cast :
      ∀ (n m : ℕ) (hm : d + m = n),
        (∑ S ∈ (Finset.univ : Finset (Fin (d + m))).powersetCard d,
            weylDistinctWord a aDag d m S) =
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
            bosonString a aDag (fun m ↦ if Fin.rev m ∈ T then 0 else 1)
              (fun m ↦ if Fin.rev m ∈ T then 1 else 0) := by
    rintro _ m rfl
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [weylDistinctWord_def, word_eq_bosonString]
  have hsum_eq := hsum_cast (j + k) (j + k - d) (Nat.add_sub_of_le hd_le)
  have hch_eq : ((j + k).choose d : ℂ) = ((d + (j + k - d)).choose d : ℂ) := by
    rw [Nat.add_sub_of_le hd_le]
  rw [hsum_eq, ← hch_eq]

/-- Net shift `d_n` of the single-operator `bosonString` associated with `T : Finset (Fin n)` equals
`(n : ℤ) - 2 * T.card`, showing which Blasiak case (`nonneg` vs `neg`) applies to each term. -/
theorem bosonNetShift_word_eq {n : ℕ} (T : Finset (Fin n)) :
    bosonNetShift (fun m ↦ if Fin.rev m ∈ T then 0 else 1)
        (fun m ↦ if Fin.rev m ∈ T then 1 else 0) n =
      (n : ℤ) - 2 * (T.card : ℤ) := by
  rw [bosonNetShift_all]
  have hsum :
      (∑ m : Fin n,
          (((if Fin.rev m ∈ T then 0 else 1 : ℕ) : ℤ) -
            ((if Fin.rev m ∈ T then 1 else 0 : ℕ) : ℤ))) =
        ∑ m : Fin n, if Fin.rev m ∈ T then (-1 : ℤ) else 1 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> norm_num
  rw [hsum, ← Equiv.sum_comp Fin.revPerm]
  have hrev : ∀ x : Fin n, Fin.rev (Fin.revPerm x) = x := fun x ↦ Fin.rev_involutive x
  simp_rw [hrev]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_neg, mul_one]
  have hcard1 : (Finset.univ.filter (fun m : Fin n ↦ m ∈ T)).card = T.card := by
    congr 1; ext m; simp
  have hcard2 : (Finset.univ.filter (fun m : Fin n ↦ m ∉ T)).card = n - T.card := by
    rw [show Finset.univ.filter (fun m : Fin n ↦ m ∉ T) = Tᶜ from by ext; simp,
      Finset.card_compl, Fintype.card_fin]
  have hle : T.card ≤ n := le_trans (Finset.card_le_univ T) (by simp)
  rw [hcard1, hcard2]
  omega

end BosonStringDecomposition

end Papers.arxiv_2602_21538

end
