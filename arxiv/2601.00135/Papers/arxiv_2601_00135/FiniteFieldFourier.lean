module

public import Papers.arxiv_2601_00135.Defs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Zi Li Lim, Akshat Mudgal,
   "Generalised Fermat equations in dense variables over finite fields and rings",
   arXiv:2601.00135, https://arxiv.org/abs/2601.00135. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Finite Field Fourier Decay and Equidistribution of Powers

This module formalizes the finite-field Fourier analytic results of Chow–Lim–Mudgal
(`arXiv:2601.00135`, `DenseFermat.tex` Section 4.1–4.2):

1. **Equidistribution of powers in finite fields** (`lem4_1_equidistribution_powers`,
   `lem4_1_equidistribution_powers'`): bounding the number of `n ∈ F` such that
   `n ^ (exps j) ∈ X j` for all `j : Fin r`, via character orthogonality and the Deligne–Weil
   polynomial exponential-sum bound.
2. **Average Fourier decay for rank-1 Bohr sets and circle-arc cells**
   (`lem4_2_linearFunctional_fourier_decay`, `lem4_2_dotProduct_fourier_decay`,
   `lem4_2_dotProduct_unitAddCircle_fourier_decay`, `lem4_2_arc_fourier_decay`): bounding the dual
   `L¹` norm of indicator functions of pullbacks of unit-step progressions along linear functionals
   on finite `ZMod p`-modules, dot-product Bohr sets in `Fin m → ZMod p`, and circle-arc Bohr
   cells on finite fields `F` by `4 * Real.log p`.
3. **Average Fourier decay for `(τ, d)`-wrappers in finite fields**
   (`paperL1Norm_paperHat_image_mul_indicator`, `lem4_3_wrapper_fourier_decay`,
   `lem4_3_wrapper_image_mul_fourier_decay`): multiplicative scaling invariance of `paperL1Norm` and
   the `(Nat.ceil τ⁻¹) ^ d * (4 * Real.log p) ^ d` bound for `(τ, d)`-wrappers and their nonzero
   scalings.

## Main declarations

- `Papers.arxiv_2601_00135.lem4_1_equidistribution_powers`
- `Papers.arxiv_2601_00135.lem4_1_equidistribution_powers'`
- `Papers.arxiv_2601_00135.lem4_2_linearFunctional_fourier_decay`
- `Papers.arxiv_2601_00135.lem4_2_dotProduct_fourier_decay`
- `Papers.arxiv_2601_00135.lem4_2_dotProduct_unitAddCircle_fourier_decay`
- `Papers.arxiv_2601_00135.lem4_2_arc_fourier_decay`
- `Papers.arxiv_2601_00135.paperL1Norm_paperHat_image_mul_indicator`
- `Papers.arxiv_2601_00135.lem4_3_wrapper_fourier_decay`
- `Papers.arxiv_2601_00135.lem4_3_wrapper_image_mul_fourier_decay`

## Source correspondence

- `DenseFermat.tex` Section 4.1: `lem4_1_equidistribution_powers`,
  `lem4_1_equidistribution_powers'`.
- `DenseFermat.tex` Section 4.2:
  `lem4_2_linearFunctional_fourier_decay`, `lem4_2_dotProduct_fourier_decay`,
  `lem4_2_dotProduct_unitAddCircle_fourier_decay`, `lem4_2_arc_fourier_decay`.
- `DenseFermat.tex` Section 4.2 (`\label{wrapperfourier}` and Section 4.3 scaling):
  `paperL1Norm_paperHat_image_mul_indicator`, `lem4_3_wrapper_fourier_decay`,
  `lem4_3_wrapper_image_mul_fourier_decay`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2601_00135

/-! ### 1. Equidistribution of Powers in Finite Fields -/

section EquidistributionPowers

private noncomputable def negTraceMulShiftEquiv (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [Fintype F] [CharP F p] : F ≃ AddChar F ℂ :=
  let f : F → AddChar F ℂ := fun α ↦ (FiniteField.traceAddChar p F).mulShift (-α)
  have hf : Function.Bijective f := by
    have hinj : Function.Injective f := fun α₁ α₂ h ↦ by
      have hinj0 := AddChar.to_mulShift_inj_of_isPrimitive
        (FiniteField.isPrimitive_traceAddChar p F)
      exact neg_inj.mp (hinj0 h)
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, AddChar.card_eq.symm⟩
  Equiv.ofBijective f hf

private lemma negTraceMulShiftEquiv_apply (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p] (α : F) :
    negTraceMulShiftEquiv p F α = (FiniteField.traceAddChar p F).mulShift (-α) := rfl

private lemma addChar_map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (g : ι → A) :
    ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma paperL1Norm_paperHat_indicator_pos {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : S.Nonempty) :
    0 < paperL1Norm (paperHat (fun x : G ↦ if x ∈ S then (1 : ℂ) else 0)) := by
  rw [paperL1Norm_apply]
  have hG : (0 : ℝ) < (Fintype.card G : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  refine mul_pos hG (Finset.sum_pos' (fun _ _ ↦ norm_nonneg _) ⟨0, Finset.mem_univ _, ?_⟩)
  rw [paperHat_indicator]
  simp only [AddChar.zero_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  exact Nat.cast_pos.mpr hS.card_pos

private lemma norm_sum_traceAddChar_pow_lincomb_le (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p]
    {r : ℕ} (hr : 1 ≤ r) {exps : Fin r → ℕ} (hexps_pos : 1 ≤ exps ⟨0, hr⟩)
    (hexps_mono : StrictMono exps)
    (hexps_lt : exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ < p)
    {α : Fin r → F} (hα : α ≠ 0) :
    ‖∑ n : F, (FiniteField.traceAddChar p F (∑ j : Fin r, α j * n ^ exps j) : ℂ)‖ ≤
      ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ) - 1) *
        Real.sqrt (Fintype.card F) := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun j : Fin r ↦ α j ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let j₀ : Fin r := S.max' hS
  have hj₀_ne : α j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hα_gt : ∀ j : Fin r, j₀ < j → α j = 0 := fun j hj ↦ by
    by_contra hne
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact not_le.mpr hj (Finset.le_max' S j hj_mem)
  let P : Polynomial F := ∑ j : Fin r, Polynomial.C (α j) * Polynomial.X ^ exps j
  have hP_eval : ∀ n : F, P.eval n = ∑ j : Fin r, α j * n ^ exps j := fun n ↦ by
    dsimp [P]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp [Polynomial.coe_evalRingHom]
  have hP_coeff : ∀ k : ℕ, P.coeff k = ∑ j : Fin r, if exps j = k then α j else 0 := fun k ↦ by
    simp [P, eq_comm]
  have hP_coeff_j₀ : P.coeff (exps j₀) = α j₀ := by
    rw [hP_coeff, Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      simp [hexps_mono.injective.ne hj]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  have hP_deg_le : P.natDegree ≤ exps j₀ := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [hP_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with heq
    · have hlt : exps j₀ < exps j := heq ▸ hk
      exact hα_gt j (hexps_mono.lt_iff_lt.mp hlt)
    · rfl
  have hP_deg_eq : P.natDegree = exps j₀ :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hP_deg_le (hP_coeff_j₀ ▸ hj₀_ne)
  have hdeg_pos : 1 ≤ P.natDegree := by
    rw [hP_deg_eq]
    have h0_le : (⟨0, hr⟩ : Fin r) ≤ j₀ := Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    exact hexps_pos.trans (hexps_mono.monotone h0_le)
  have hj₀_le_last : j₀ ≤ ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ :=
    Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt j₀.2)
  have hdeg_le_last : P.natDegree ≤ exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := by
    rw [hP_deg_eq]
    exact hexps_mono.monotone hj₀_le_last
  have hdeg_lt : P.natDegree < p := lt_of_le_of_lt hdeg_le_last hexps_lt
  have hweil := ExponentialSum.norm_sum_addChar_poly_le_of_lt p
    (FiniteField.traceAddChar_ne_one p F) hdeg_pos hdeg_lt
  simp_rw [hP_eval] at hweil
  refine hweil.trans ?_
  gcongr

private lemma lem4_1_core (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [DecidableEq F]
    {r : ℕ} (hr : 1 ≤ r) (X : Fin r → Finset F)
    {exps : Fin r → ℕ} (hexps_pos : 1 ≤ exps ⟨0, hr⟩)
    (hexps_mono : StrictMono exps)
    (hexps_lt : exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ < p) :
    |(#(Finset.univ.filter fun n : F ↦ ∀ j : Fin r, n ^ exps j ∈ X j) : ℝ) -
        (∏ j : Fin r, (#(X j) : ℝ)) / (Fintype.card F : ℝ) ^ (r - 1)| ≤
      ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ) - 1) *
        (∏ j : Fin r,
          paperL1Norm (paperHat (fun x : F ↦ if x ∈ X j then (1 : ℂ) else 0))) *
        Real.sqrt (Fintype.card F) := by
  classical
  let q : ℕ := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  let ψ₀ : AddChar F ℂ := FiniteField.traceAddChar p F
  let f : Fin r → F → ℂ := fun j x ↦ if x ∈ X j then (1 : ℂ) else 0
  let M : Finset F := Finset.univ.filter fun n : F ↦ ∀ j : Fin r, n ^ exps j ∈ X j
  have hM_ind : ∀ n : F,
      (if n ∈ M then (1 : ℂ) else 0) = ∏ j : Fin r, f j (n ^ exps j) := fun n ↦ by
    by_cases hn : ∀ j : Fin r, n ^ exps j ∈ X j
    · simp [M, f, hn]
    · obtain ⟨j₀, hj₀⟩ := not_forall.mp hn
      have hprod : ∏ j : Fin r, f j (n ^ exps j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [f, hj₀])
      simp [M, hn, hprod]
  let e : F ≃ AddChar F ℂ := negTraceMulShiftEquiv p F
  have hinv_j : ∀ (j : Fin r) (y : F),
      f j y = (q : ℂ)⁻¹ * ∑ αj : F, paperHat (f j) (ψ₀.mulShift (-αj)) * ψ₀ (αj * y) :=
    fun j y ↦ by
      rw [paperInversion (f j) y]
      congr 1
      refine (Fintype.sum_equiv e _ _ fun αj ↦ ?_).symm
      rw [negTraceMulShiftEquiv_apply, AddChar.mulShift_apply, FiniteField.star_traceAddChar,
        neg_mul, neg_neg]
  have hcardM_eq : (#M : ℂ) = ((q : ℂ) ^ r)⁻¹ * ∑ α : Fin r → F,
      (∏ j : Fin r, paperHat (f j) (ψ₀.mulShift (-α j))) *
        ∑ n : F, ψ₀ (∑ j : Fin r, α j * n ^ exps j) := by
    have h1 : (#M : ℂ) = ∑ n : F, ∏ j : Fin r, f j (n ^ exps j) := by
      simp [← hM_ind]
    rw [h1]
    have h2 : ∀ n : F, ∏ j : Fin r, f j (n ^ exps j) =
        ((q : ℂ) ^ r)⁻¹ * ∑ α : Fin r → F,
          (∏ j : Fin r, paperHat (f j) (ψ₀.mulShift (-α j))) *
            ψ₀ (∑ j : Fin r, α j * n ^ exps j) := fun n ↦ by
      simp_rw [hinv_j _ (n ^ exps _), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, inv_pow, Fintype.prod_sum, Finset.prod_mul_distrib]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      congr 1
      exact (addChar_map_sum ψ₀ Finset.univ (fun j : Fin r ↦ α j * n ^ exps j)).symm
    simp_rw [h2, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
  have hzero_term : ((q : ℂ) ^ r)⁻¹ *
      ((∏ j : Fin r, paperHat (f j) (ψ₀.mulShift (-(0 : Fin r → F) j))) *
        ∑ n : F, ψ₀ (∑ j : Fin r, (0 : Fin r → F) j * n ^ exps j)) =
      (∏ j : Fin r, (#(X j) : ℂ)) / (q : ℂ) ^ (r - 1) := by
    have hhat0 : ∀ j : Fin r, paperHat (f j) (ψ₀.mulShift (-(0 : Fin r → F) j)) = (#(X j) : ℂ) :=
      fun j ↦ by
        simp only [Pi.zero_apply, neg_zero, AddChar.mulShift_zero, AddChar.one_eq_zero,
          paperHat_zero_char, f]
        simp
    have hsum_n : ∑ n : F, ψ₀ (∑ j : Fin r, (0 : Fin r → F) j * n ^ exps j) = (q : ℂ) := by
      simp [q]
    simp_rw [hhat0, hsum_n]
    have hr_eq : (q : ℂ) ^ r = (q : ℂ) ^ (r - 1) * (q : ℂ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_add, pow_one]
    rw [hr_eq, mul_inv, div_eq_mul_inv]
    calc ((q : ℂ) ^ (r - 1))⁻¹ * (q : ℂ)⁻¹ * ((∏ j : Fin r, (#(X j) : ℂ)) * (q : ℂ))
        = ((q : ℂ) * (q : ℂ)⁻¹) * ((q : ℂ) ^ (r - 1))⁻¹ * (∏ j : Fin r, (#(X j) : ℂ)) := by ring
      _ = (∏ j : Fin r, (#(X j) : ℂ)) * ((q : ℂ) ^ (r - 1))⁻¹ := by
          rw [mul_inv_cancel₀ hqC, one_mul, mul_comm]
  have hdiff_eq : (#M : ℂ) - (∏ j : Fin r, (#(X j) : ℂ)) / (q : ℂ) ^ (r - 1) =
      ((q : ℂ) ^ r)⁻¹ * ∑ α ∈ Finset.univ.erase (0 : Fin r → F),
        (∏ j : Fin r, paperHat (f j) (ψ₀.mulShift (-α j))) *
          ∑ n : F, ψ₀ (∑ j : Fin r, α j * n ^ exps j) := by
    rw [hcardM_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin r → F)), mul_add,
      hzero_term, add_sub_cancel_left]
  let errFac : ℝ := ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ) - 1) * Real.sqrt q
  have herrFac_nonneg : 0 ≤ errFac := by
    have h0_le : (⟨0, hr⟩ : Fin r) ≤ ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ :=
      Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
    have h1 : (1 : ℕ) ≤ exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ :=
      hexps_pos.trans (hexps_mono.monotone h0_le)
    have h1R : (1 : ℝ) ≤ exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := Nat.one_le_cast.mpr h1
    exact mul_nonneg (sub_nonneg.mpr h1R) (Real.sqrt_nonneg _)
  have hnorm_diff :
      |(#M : ℝ) - (∏ j : Fin r, (#(X j) : ℝ)) / (q : ℝ) ^ (r - 1)| =
        ‖(#M : ℂ) - (∏ j : Fin r, (#(X j) : ℂ)) / (q : ℂ) ^ (r - 1)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    push_cast
    rfl
  rw [hnorm_diff, hdiff_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc ((q : ℝ) ^ r)⁻¹ * ‖∑ α ∈ Finset.univ.erase (0 : Fin r → F),
          (∏ j : Fin r, paperHat (f j) (ψ₀.mulShift (-α j))) *
            ∑ n : F, ψ₀ (∑ j : Fin r, α j * n ^ exps j)‖
      ≤ ((q : ℝ) ^ r)⁻¹ * ∑ α ∈ Finset.univ.erase (0 : Fin r → F),
          ‖(∏ j : Fin r, paperHat (f j) (ψ₀.mulShift (-α j))) *
            ∑ n : F, ψ₀ (∑ j : Fin r, α j * n ^ exps j)‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ ((q : ℝ) ^ r)⁻¹ * ∑ α ∈ Finset.univ.erase (0 : Fin r → F),
          (∏ j : Fin r, ‖paperHat (f j) (ψ₀.mulShift (-α j))‖) * errFac := by
        gcongr with α hα
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_left
          (norm_sum_traceAddChar_pow_lincomb_le p hr hexps_pos hexps_mono hexps_lt
            (Finset.ne_of_mem_erase hα))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ ≤ ((q : ℝ) ^ r)⁻¹ * ∑ α : Fin r → F,
          (∏ j : Fin r, ‖paperHat (f j) (ψ₀.mulShift (-α j))‖) * errFac := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
        exact Finset.sum_le_univ_sum_of_nonneg fun α ↦
          mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) herrFac_nonneg
    _ = errFac * (((q : ℝ) ^ r)⁻¹ *
          ∏ j : Fin r, ∑ αj : F, ‖paperHat (f j) (ψ₀.mulShift (-αj))‖) := by
        rw [← Finset.sum_mul, Fintype.prod_sum]
        ring
    _ = errFac * (((q : ℝ) ^ r)⁻¹ *
          ∏ j : Fin r, ((q : ℝ) * paperL1Norm (paperHat (f j)))) := by
        congr 2
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [paperL1Norm_apply, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hq_pos.ne')]
        exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = errFac * ∏ j : Fin r, paperL1Norm (paperHat (f j)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          inv_mul_cancel_left₀ (pow_ne_zero r (Nat.cast_ne_zero.mpr hq_pos.ne'))]
    _ = ((exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ) - 1) *
          (∏ j : Fin r, paperL1Norm (paperHat (f j))) * Real.sqrt q := by
        dsimp [errFac]
        ring

/-- **Equidistribution of powers in finite fields**: for nonempty subsets `X 0, ..., X (r - 1)` of
a finite field `F` of prime characteristic `p` and strictly increasing exponents
`1 ≤ exps 0 < ... < exps (r - 1) < p`, the number of `n ∈ F` with `n ^ (exps j) ∈ X j` for all
`j` deviates from `(∏ j, #(X j)) / |F| ^ (r - 1)` by at most
`exps (r - 1) * (∏ j, paperL1Norm (paperHat 1_{X j})) * √|F|`. -/
theorem lem4_1_equidistribution_powers (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [DecidableEq F]
    {r : ℕ} (hr : 1 ≤ r) (X : Fin r → Finset F) (hX : ∀ j : Fin r, (X j).Nonempty)
    {exps : Fin r → ℕ} (hexps_pos : 1 ≤ exps ⟨0, hr⟩)
    (hexps_mono : StrictMono exps)
    (hexps_lt : exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ < p) :
    |(#(Finset.univ.filter fun n : F ↦ ∀ j : Fin r, n ^ exps j ∈ X j) : ℝ) -
        (∏ j : Fin r, (#(X j) : ℝ)) / (Fintype.card F : ℝ) ^ (r - 1)| ≤
      (exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ) *
        (∏ j : Fin r,
          paperL1Norm (paperHat (fun x : F ↦ if x ∈ X j then (1 : ℂ) else 0))) *
        Real.sqrt (Fintype.card F) := by
  have hcore := lem4_1_core p hr X hexps_pos hexps_mono hexps_lt
  have hprod_pos :
      0 < ∏ j : Fin r,
        paperL1Norm (paperHat (fun x : F ↦ if x ∈ X j then (1 : ℂ) else 0)) :=
    Finset.prod_pos fun j _ ↦ paperL1Norm_paperHat_indicator_pos (hX j)
  refine hcore.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hprod_pos.le) (Real.sqrt_nonneg _)

/-- Unconditional version of equidistribution of powers in finite fields without requiring the
subsets `X j` to be nonempty. -/
theorem lem4_1_equidistribution_powers' (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [DecidableEq F]
    {r : ℕ} (hr : 1 ≤ r) (X : Fin r → Finset F)
    {exps : Fin r → ℕ} (hexps_pos : 1 ≤ exps ⟨0, hr⟩)
    (hexps_mono : StrictMono exps)
    (hexps_lt : exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ < p) :
    |(#(Finset.univ.filter fun n : F ↦ ∀ j : Fin r, n ^ exps j ∈ X j) : ℝ) -
        (∏ j : Fin r, (#(X j) : ℝ)) / (Fintype.card F : ℝ) ^ (r - 1)| ≤
      (exps ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ : ℝ) *
        (∏ j : Fin r,
          paperL1Norm (paperHat (fun x : F ↦ if x ∈ X j then (1 : ℂ) else 0))) *
        Real.sqrt (Fintype.card F) := by
  by_cases hX : ∀ j : Fin r, (X j).Nonempty
  · exact lem4_1_equidistribution_powers p hr X hX hexps_pos hexps_mono hexps_lt
  · obtain ⟨j₀, hj₀⟩ := not_forall.mp hX
    rw [Finset.not_nonempty_iff_eq_empty] at hj₀
    have hfilt : (Finset.univ.filter fun n : F ↦ ∀ j : Fin r, n ^ exps j ∈ X j) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      have hn0 := (Finset.mem_filter.mp hn).2 j₀
      rw [hj₀] at hn0
      exact Finset.notMem_empty _ hn0
    have hprod0 : (∏ j : Fin r, (#(X j) : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    rw [hfilt, Finset.card_empty, Nat.cast_zero, hprod0, zero_div, sub_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ paperL1Norm_nonneg _)) (Real.sqrt_nonneg _)

end EquidistributionPowers

/-! ### 2. Average Fourier Decay for Rank-1 Bohr Sets in `𝔽_p^m` and `𝔽_q` -/

section RankOneFourierDecay

private lemma one_le_four_mul_log {p : ℕ} (hp : 2 ≤ p) : (1 : ℝ) ≤ 4 * Real.log p := by
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have h1 := Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num)
    have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg] at h1
    have h1' : (1 / 2 : ℝ) < (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    exact (inv_lt_inv₀ (by norm_num) hpos).mp (by simpa using h1')
  have hexp1 : Real.exp (1 : ℝ) < (2 : ℝ) ^ (2 : ℕ) := by
    calc Real.exp (1 : ℝ) = (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) := by
          rw [← Real.exp_nat_mul]
          norm_num
      _ < (2 : ℝ) ^ (2 : ℕ) := pow_lt_pow_left₀ hexp_half (Real.exp_pos _).le two_ne_zero
  have h1 : (1 : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 : ℕ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp1.le
  rw [Real.log_pow, Nat.cast_ofNat] at h1
  linarith [Real.log_le_log two_pos (by exact_mod_cast hp : (2 : ℝ) ≤ p)]

/-- **Basis-free rank-1 Fourier decay**: for any prime `p`, finite `ZMod p`-module `V`, linear
functional `φ : V →ₗ[ZMod p] ZMod p`, and unit-step progression `I : Finset (ZMod p)`, the
indicator `1_{φ x ∈ I}` has `paperL1Norm (paperHat 1_{...}) ≤ 4 * Real.log p`. -/
theorem lem4_2_linearFunctional_fourier_decay (p : ℕ) [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (φ : V →ₗ[ZMod p] ZMod p) {I : Finset (ZMod p)} (hI : ZMod.IsUnitStepProgression I) :
    paperL1Norm (paperHat (fun x : V ↦ if φ x ∈ I then (1 : ℂ) else 0)) ≤
      4 * Real.log p := by
  classical
  have hp : p.Prime := Fact.out
  have hlog : (1 : ℝ) ≤ 4 * Real.log p := one_le_four_mul_log hp.two_le
  by_cases hφ : φ = 0
  · by_cases h0 : (0 : ZMod p) ∈ I
    · have hind : (fun x : V ↦ if φ x ∈ I then (1 : ℂ) else 0) = fun _ ↦ 1 := by
        ext x
        simp [hφ, h0]
      rw [hind, paperL1Norm_paperHat_eq_spectralNorm, AddChar.spectralNorm_const, norm_one]
      exact hlog
    · have hind : (fun x : V ↦ if φ x ∈ I then (1 : ℂ) else 0) = 0 := by
        ext x
        simp [hφ, h0]
      rw [hind, paperL1Norm_paperHat_eq_spectralNorm, AddChar.spectralNorm_zero]
      linarith
  · obtain ⟨l₀, hl₀⟩ : ∃ l₀ : V, φ l₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (LinearMap.ext h)
    let l : V := (φ l₀)⁻¹ • l₀
    have hl : φ l = 1 := by
      dsimp [l]
      rw [LinearMap.map_smul, smul_eq_mul, inv_mul_cancel₀ hl₀]
    let H : AddSubgroup V := (LinearMap.ker φ).toAddSubgroup
    let e : H × ZMod p ≃ V :=
      { toFun := fun hu ↦ hu.1.1 + hu.2 • l
        invFun := fun x ↦ (⟨x - φ x • l, by
          change x - φ x • l ∈ LinearMap.ker φ
          rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul, smul_eq_mul, hl, mul_one, sub_self]⟩,
          φ x)
        left_inv := fun hu ↦ by
          have hφ_hu : φ (hu.1.1 + hu.2 • l) = hu.2 := by
            have hker : φ hu.1.1 = 0 := LinearMap.mem_ker.mp hu.1.2
            rw [map_add, hker, zero_add, LinearMap.map_smul, smul_eq_mul, hl, mul_one]
          ext
          · simp only [hφ_hu, add_sub_cancel_right]
          · exact hφ_hu
        right_inv := fun x ↦ sub_add_cancel x (φ x • l) }
    have hcardV : Fintype.card V = Fintype.card H * p := by
      rw [← Fintype.card_congr e, Fintype.card_prod, ZMod.card]
    let f : V → ℂ := fun x ↦ if φ x ∈ I then (1 : ℂ) else 0
    let resH : AddChar V ℂ → AddChar H ℂ := fun χ ↦ χ.compAddMonoidHom H.subtype
    have hhat_factor : ∀ χ : AddChar V ℂ,
        paperHat f χ = (∑ h : H, resH χ h) * ∑ u ∈ I, χ (u • l) := fun χ ↦ by
      rw [paperHat_apply]
      have heq : ∑ x : V, f x * χ x =
          ∑ hu : H × ZMod p, (if hu.2 ∈ I then (1 : ℂ) else 0) * (resH χ hu.1 * χ (hu.2 • l)) :=
        (Fintype.sum_equiv e _ _ fun hu ↦ by
          have hφ_hu : φ (hu.1.1 + hu.2 • l) = hu.2 := by
            rw [map_add, LinearMap.mem_ker.mp hu.1.2, zero_add, LinearMap.map_smul, smul_eq_mul,
              hl, mul_one]
          dsimp [f, resH, e]
          rw [hφ_hu, AddChar.map_add_eq_mul]).symm
      rw [heq, Fintype.sum_prod_type]
      calc ∑ h : H, ∑ u : ZMod p, (if u ∈ I then (1 : ℂ) else 0) * (resH χ h * χ (u • l))
          = ∑ h : H, resH χ h * ∑ u : ZMod p, if u ∈ I then χ (u • l) else 0 := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            split_ifs <;> ring
        _ = (∑ h : H, resH χ h) * ∑ u ∈ I, χ (u • l) := by
            rw [← Finset.sum_mul, Finset.sum_ite_mem, Finset.univ_inter]
    let embed : ZMod p → AddChar V ℂ := fun ξ ↦
      (ZMod.stdAddChar (N := p)).compAddMonoidHom ((AddMonoidHom.mulLeft ξ).comp φ.toAddMonoidHom)
    have hembed_apply : ∀ (ξ : ZMod p) (x : V), embed ξ x = ZMod.stdAddChar (ξ * φ x) :=
      fun _ _ ↦ rfl
    have hembed_inj : Function.Injective embed := fun ξ₁ ξ₂ h ↦ by
      have h1 := DFunLike.congr_fun h l
      rw [hembed_apply, hembed_apply, hl, mul_one, mul_one] at h1
      exact ZMod.injective_stdAddChar h1
    let ann : Finset (AddChar V ℂ) := Finset.univ.filter fun χ : AddChar V ℂ ↦ resH χ = 0
    have hembed_mem : ∀ ξ : ZMod p, embed ξ ∈ ann := fun ξ ↦ by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext h
      simp [resH, hembed_apply, LinearMap.mem_ker.mp h.2]
    have hann_surj : ∀ χ ∈ ann, ∃ ξ : ZMod p, embed ξ = χ := fun χ hχ ↦ by
      have hres0 : resH χ = 0 := (Finset.mem_filter.mp hχ).2
      let lineHom : ZMod p →+ V :=
        { toFun := fun u ↦ u • l
          map_zero' := zero_smul (ZMod p) l
          map_add' := fun u v ↦ add_smul u v l }
      let ψ : AddChar (ZMod p) ℂ := χ.compAddMonoidHom lineHom
      have hinj_shift : Function.Injective (ZMod.stdAddChar (N := p)).mulShift :=
        AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar p)
      obtain ⟨ξ, hξ⟩ :=
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_shift, AddChar.card_eq.symm⟩).2 ψ
      refine ⟨ξ, ?_⟩
      ext x
      rw [hembed_apply]
      have hker_chi : χ (x - φ x • l) = 1 := by
        have h1 := DFunLike.congr_fun hres0 ⟨x - φ x • l, by
          change x - φ x • l ∈ LinearMap.ker φ
          rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul, smul_eq_mul, hl, mul_one, sub_self]⟩
        simpa [resH] using h1
      calc ZMod.stdAddChar (ξ * φ x)
          = (ZMod.stdAddChar.mulShift ξ) (φ x) := rfl
        _ = ψ (φ x) := by rw [hξ]
        _ = χ (φ x • l) := rfl
        _ = χ (x - φ x • l) * χ (φ x • l) := by rw [hker_chi, one_mul]
        _ = χ x := by rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    have hnorm_zero : ∀ χ : AddChar V ℂ, χ ∉ ann → ‖paperHat f χ‖ = 0 := fun χ hχ ↦ by
      rw [Finset.mem_filter] at hχ
      have hne : resH χ ≠ 0 := fun h0 ↦ hχ ⟨Finset.mem_univ _, h0⟩
      rw [hhat_factor, AddChar.sum_eq_ite (resH χ), ite_eq_right hne, zero_mul, norm_zero]
    have hsum_ann : ∑ χ : AddChar V ℂ, ‖paperHat f χ‖ = ∑ χ ∈ ann, ‖paperHat f χ‖ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun χ _ hχ ↦ hnorm_zero χ hχ
    have hsum_embed : ∑ χ ∈ ann, ‖paperHat f χ‖ =
        (Fintype.card H : ℝ) * ∑ ξ : ZMod p, ‖ZMod.indicatorFourierSum I ξ‖ := by
      have hbij : ∑ χ ∈ ann, ‖paperHat f χ‖ = ∑ ξ : ZMod p, ‖paperHat f (embed ξ)‖ :=
        (Finset.sum_bij (fun ξ _ ↦ embed ξ) (fun ξ _ ↦ hembed_mem ξ)
          (fun _ _ _ _ h ↦ hembed_inj h) (fun χ hχ ↦ by
            obtain ⟨ξ, rfl⟩ := hann_surj χ hχ
            exact ⟨ξ, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hbij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      have hres0 : resH (embed ξ) = 0 := (Finset.mem_filter.mp (hembed_mem ξ)).2
      rw [hhat_factor, AddChar.sum_eq_ite (resH (embed ξ)), ite_eq_left hres0,
        norm_mul, Complex.norm_natCast]
      have hsumI : ∑ u ∈ I, embed ξ (u • l) = ZMod.indicatorFourierSum I ξ := by
        rw [ZMod.indicatorFourierSum_def]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hembed_apply, LinearMap.map_smul, smul_eq_mul, hl, mul_one]
      rw [hsumI, mul_comm]
    rw [paperL1Norm_apply, hsum_ann, hsum_embed, hcardV, Nat.cast_mul, mul_inv, mul_comm
      ((Fintype.card H : ℝ)⁻¹), mul_assoc ((p : ℝ)⁻¹) ((Fintype.card H : ℝ)⁻¹),
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card H ≠ 0))]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hbound := ZMod.sum_norm_indicatorFourierSum_le_of_isUnit hp.two_le hI
    rw [← div_eq_inv_mul, div_le_iff₀ hp_pos]
    linarith

/-- **Dot-product rank-1 Bohr set Fourier decay on `Fin m → ZMod p`** (`Real.distInt` form):
for any prime `p`, `m : ℕ`, `r : Fin m → ZMod p`, `c : ℤ`, and `δ : ℝ`, the Bohr set
`B = {x : Fin m → ZMod p | Real.distInt ((r ⬝ᵥ x).val / p - c / p) ≤ δ}` satisfies
`paperL1Norm (paperHat 1_B) ≤ 4 * Real.log p`. -/
theorem lem4_2_dotProduct_fourier_decay (p : ℕ) [Fact p.Prime] (m : ℕ)
    (r : Fin m → ZMod p) (c : ℤ) (δ : ℝ) :
    let B : Finset (Fin m → ZMod p) :=
      Finset.univ.filter fun x : Fin m → ZMod p ↦
        Real.distInt (((r ⬝ᵥ x).val : ℝ) / (p : ℝ) - (c : ℝ) / (p : ℝ)) ≤ δ
    paperL1Norm (paperHat (fun x : Fin m → ZMod p ↦ if x ∈ B then (1 : ℂ) else 0)) ≤
      4 * Real.log p := by
  intro B
  let φ : (Fin m → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x ↦ r ⬝ᵥ x
      map_add' := dotProduct_add r
      map_smul' := fun a x ↦ by simp [dotProduct_smul] }
  let I : Finset (ZMod p) :=
    Finset.univ.filter fun u : ZMod p ↦
      ‖((((1 * u).val : ℝ) / (p : ℝ) - ((c : ℝ) / (p : ℝ)) : ℝ) : UnitAddCircle)‖ ≤ δ
  have hI : ZMod.IsUnitStepProgression I :=
    ZMod.isUnitStepProgression_filter_norm_unitAddCircle_le isUnit_one ((c : ℝ) / (p : ℝ)) δ
  have hB_eq : ∀ x : Fin m → ZMod p, x ∈ B ↔ φ x ∈ I := fun x ↦ by
    simp only [B, I, φ, Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.coe_mk,
      AddHom.coe_mk, one_mul, UnitAddCircle.norm_eq, Real.distInt_def]
  have hind : (fun x : Fin m → ZMod p ↦ if x ∈ B then (1 : ℂ) else 0) =
      fun x : Fin m → ZMod p ↦ if φ x ∈ I then (1 : ℂ) else 0 := by
    ext x
    simp only [hB_eq x]
  rw [hind]
  exact lem4_2_linearFunctional_fourier_decay p φ hI

/-- **Dot-product rank-1 Bohr set Fourier decay on `Fin m → ZMod p`** (`UnitAddCircle` norm form):
for any prime `p`, `m : ℕ`, `r : Fin m → ZMod p`, `c : ℤ`, and `δ : ℝ`, the Bohr set
`B = {x : Fin m → ZMod p | ‖(((r ⬝ᵥ x).val - c) / p : UnitAddCircle)‖ ≤ δ}` satisfies
`paperL1Norm (paperHat 1_B) ≤ 4 * Real.log p`. -/
theorem lem4_2_dotProduct_unitAddCircle_fourier_decay (p : ℕ) [Fact p.Prime] (m : ℕ)
    (r : Fin m → ZMod p) (c : ℤ) (δ : ℝ) :
    let B : Finset (Fin m → ZMod p) :=
      Finset.univ.filter fun x : Fin m → ZMod p ↦
        ‖((((r ⬝ᵥ x).val : ℝ) - (c : ℝ)) / (p : ℝ) : UnitAddCircle)‖ ≤ δ
    paperL1Norm (paperHat (fun x : Fin m → ZMod p ↦ if x ∈ B then (1 : ℂ) else 0)) ≤
      4 * Real.log p := by
  intro B
  have hEq : B = Finset.univ.filter fun x : Fin m → ZMod p ↦
      Real.distInt (((r ⬝ᵥ x).val : ℝ) / (p : ℝ) - (c : ℝ) / (p : ℝ)) ≤ δ := by
    ext x
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, UnitAddCircle.norm_eq,
      Real.distInt_def, sub_div]
  rw [hEq]
  exact lem4_2_dotProduct_fourier_decay p m r c δ

/-- **Circle-arc rank-1 Bohr set Fourier decay on finite fields**: for any prime `p`, finite field
`F` of characteristic `p`, additive character `γ : AddChar F ℂ`, circle arc partition `P`, and arc
index `k : Fin P.r`, the indicator of `{x : F | γ.toCircle x ∈ P.arc k}` has dual `L¹` norm at
most `4 * Real.log p`. -/
theorem lem4_2_arc_fourier_decay (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p]
    {τ : ℝ} (γ : AddChar F ℂ) (P : Circle.ArcPartition τ) (k : Fin P.r)
    [DecidablePred fun x : F ↦ γ.toCircle x ∈ P.arc k] :
    paperL1Norm
        (paperHat (fun x : F ↦ if γ.toCircle x ∈ P.arc k then (1 : ℂ) else 0)) ≤
      4 * Real.log p := by
  classical
  obtain ⟨α, hγ, -⟩ := ExponentialSum.exists_mulShift_traceAddChar_eq p γ
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let φ : F →ₗ[ZMod p] ZMod p :=
    { toFun := fun x ↦ Algebra.trace (ZMod p) F (α * x)
      map_add' := fun x y ↦ by rw [mul_add, map_add]
      map_smul' := fun c x ↦ by simp }
  let a : ℝ := P.endpoints k.castSucc
  let b : ℝ := P.endpoints k.succ
  have ha_lt_b : a < b := sub_pos.mp (P.step_pos k)
  have hba_le_one : b - a ≤ 1 := by
    have ha0 : P.endpoints 0 ≤ a := P.strictMono_endpoints.monotone (Fin.zero_le _)
    have hb_last : b ≤ P.endpoints (Fin.last P.r) :=
      P.strictMono_endpoints.monotone (Fin.le_last _)
    linarith [P.span_eq_one]
  let I : Finset (ZMod p) :=
    Finset.univ.filter fun u : ZMod p ↦ Int.fract (((1 * u).val : ℝ) / (p : ℝ) - a) < b - a
  have hI : ZMod.IsUnitStepProgression I :=
    ZMod.isUnitStepProgression_filter_fract_lt isUnit_one a (b - a)
  have hmem_I_iff : ∀ u : ZMod p, ZMod.toCircle u ∈ P.arc k ↔ u ∈ I := fun u ↦ by
    rw [Finset.mem_filter]
    refine ⟨fun hu ↦ ⟨Finset.mem_univ _, ?_⟩, fun ⟨_, hfr⟩ ↦ ?_⟩
    · rw [one_mul]
      rcases eq_or_lt_of_le hba_le_one with h1 | h1
      · rw [h1]
        exact Int.fract_lt_one _
      · obtain ⟨t, ht, htz⟩ := (P.mem_arc_iff k (ZMod.toCircle u)).mp hu
        rw [ZMod.toCircle_eq_circleExp] at htz
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp htz
        have hm' : t = (u.val : ℝ) / (p : ℝ) + (m : ℝ) := by
          have hdiv := congrArg (fun z : ℝ ↦ z / (2 * Real.pi)) hm
          have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
          rwa [mul_div_cancel_left₀ _ h2pi, add_div, mul_div_cancel_left₀ _ h2pi,
            mul_div_cancel_right₀ _ h2pi] at hdiv
        have hfl : ⌊(u.val : ℝ) / (p : ℝ) - a⌋ = -m := by
          refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
          · push_cast
            linarith [ht.1]
          · push_cast
            linarith [ht.2]
        rw [Int.fract, hfl]
        push_cast
        linarith [ht.2]
    · rw [one_mul] at hfr
      rw [P.mem_arc_iff]
      refine ⟨a + Int.fract ((u.val : ℝ) / (p : ℝ) - a),
        ⟨by linarith [Int.fract_nonneg ((u.val : ℝ) / (p : ℝ) - a)], by linarith⟩, ?_⟩
      let m : ℤ := ⌊(u.val : ℝ) / (p : ℝ) - a⌋
      have hm : a + Int.fract ((u.val : ℝ) / (p : ℝ) - a) = (u.val : ℝ) / (p : ℝ) - (m : ℝ) := by
        simp only [Int.fract, m]
        ring
      rw [hm, mul_sub, show 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) by ring,
        Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, ZMod.toCircle_eq_circleExp]
  have hchar_eq : ∀ x : F, γ.toCircle x = ZMod.toCircle (φ x) := fun x ↦ by
    ext : 1
    rw [AddChar.coe_toCircle, hγ, AddChar.mulShift_apply, FiniteField.traceAddChar_apply,
      ZMod.stdAddChar_apply]
    rfl
  have hind : (fun x : F ↦ if γ.toCircle x ∈ P.arc k then (1 : ℂ) else 0) =
      fun x : F ↦ if φ x ∈ I then (1 : ℂ) else 0 := by
    ext x
    simp only [hchar_eq x, hmem_I_iff]
  rw [hind]
  exact lem4_2_linearFunctional_fourier_decay p φ hI

end RankOneFourierDecay

/-! ### 3. Average Fourier Decay for `(τ, d)`-Wrappers in Finite Fields -/

section WrapperFourierDecay

private lemma spectralNorm_prod_le {G ι : Type*} [AddCommGroup G] [Fintype G]
    (s : Finset ι) (f : ι → G → ℂ) :
    AddChar.spectralNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, AddChar.spectralNorm (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    change AddChar.spectralNorm (fun _ : G ↦ (1 : ℂ)) ≤ 1
    rw [AddChar.spectralNorm_const, norm_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine (AddChar.spectralNorm_mul_le (f a) (∏ i ∈ s, f i)).trans ?_
    exact mul_le_mul_of_nonneg_left ih (AddChar.spectralNorm_nonneg (f a))

/-- Multiplicative scaling invariance of `paperL1Norm (paperHat 1_W)` in any finite field: for
`c ≠ 0`, the image `W.image (c * ·)` has the exact same dual `L¹` norm as `W`. -/
theorem paperL1Norm_paperHat_image_mul_indicator {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {c : F} (hc : c ≠ 0) (W : Finset F) :
    paperL1Norm (paperHat (fun x : F ↦ if x ∈ W.image (c * ·) then (1 : ℂ) else 0)) =
      paperL1Norm (paperHat (fun x : F ↦ if x ∈ W then (1 : ℂ) else 0)) := by
  let e : AddChar F ℂ ≃ AddChar F ℂ :=
    { toFun := fun γ ↦ γ.mulShift c
      invFun := fun γ ↦ γ.mulShift c⁻¹
      left_inv := fun γ ↦ by
        dsimp only
        rw [AddChar.mulShift_mulShift, mul_inv_cancel₀ hc, AddChar.mulShift_one]
      right_inv := fun γ ↦ by
        dsimp only
        rw [AddChar.mulShift_mulShift, inv_mul_cancel₀ hc, AddChar.mulShift_one] }
  have hhat : ∀ γ : AddChar F ℂ,
      paperHat (fun x : F ↦ if x ∈ W.image (c * ·) then (1 : ℂ) else 0) γ =
        paperHat (fun x : F ↦ if x ∈ W then (1 : ℂ) else 0) (e γ) := fun γ ↦ by
    rw [paperHat_indicator, paperHat_indicator, Finset.sum_image]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rfl
    · intro y₁ _ y₂ _ heq
      exact mul_left_cancel₀ hc heq
  rw [paperL1Norm_apply, paperL1Norm_apply]
  congr 1
  simp_rw [hhat]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- **Average Fourier decay for `(τ, d)`-wrappers in finite fields**: if `W ⊆ F` is a
`(τ, d)`-wrapper in a finite field `F` of prime characteristic `p`, then
`paperL1Norm (paperHat 1_W) ≤ (Nat.ceil τ⁻¹ : ℝ) ^ d * (4 * Real.log p) ^ d`. -/
theorem lem4_3_wrapper_fourier_decay (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [DecidableEq F]
    {τ : ℝ} {d : ℕ} {W : Finset F} (hW : AddChar.IsArcWrapper τ d W) :
    paperL1Norm (paperHat (fun x : F ↦ if x ∈ W then (1 : ℂ) else 0)) ≤
      (Nat.ceil τ⁻¹ : ℝ) ^ d * (4 * Real.log p) ^ d := by
  classical
  have hp : p.Prime := Fact.out
  have hlog_nn : 0 ≤ 4 * Real.log p := (zero_le_one.trans (one_le_four_mul_log hp.two_le))
  obtain ⟨γ, P, X, _, hX_card, hdisj, hW_eq⟩ := hW.exists_disjoint_decomposition
  have hind_W : (fun x : F ↦ if x ∈ W then (1 : ℂ) else 0) =
      ∑ v ∈ X, fun x : F ↦ if x ∈ AddChar.arcBohrCell γ P v then (1 : ℂ) else 0 := by
    ext x
    rw [Finset.sum_apply]
    by_cases hxW : x ∈ W
    · have hmem : x ∈ X.biUnion (fun v ↦ AddChar.arcBohrCell γ P v) := hW_eq ▸ hxW
      obtain ⟨v₀, hv₀, hxv₀⟩ := Finset.mem_biUnion.mp hmem
      have hsum : ∑ v ∈ X, (if x ∈ AddChar.arcBohrCell γ P v then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single v₀]
        · simp [hxv₀]
        · intro v _ hv
          have hnot : x ∉ AddChar.arcBohrCell γ P v :=
            Finset.disjoint_left.mp (hdisj hv.symm) hxv₀
          simp [hnot]
        · intro hv₀_not
          exact absurd hv₀ hv₀_not
      rw [hsum]
      simp [hxW]
    · have hnot : ∀ v ∈ X, x ∉ AddChar.arcBohrCell γ P v := fun v hv hxv ↦
        hxW (hW_eq ▸ Finset.mem_biUnion.mpr ⟨v, hv, hxv⟩)
      have hsum : ∑ v ∈ X, (if x ∈ AddChar.arcBohrCell γ P v then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by simp [hnot v hv]
      rw [hsum]
      simp [hxW]
  have hcell_bound : ∀ v : ∀ j : Fin d, Fin (P j).r,
      AddChar.spectralNorm (fun x : F ↦ if x ∈ AddChar.arcBohrCell γ P v then (1 : ℂ) else 0) ≤
        (4 * Real.log p) ^ d := fun v ↦ by
    let g : Fin d → F → ℂ := fun j x ↦
      if (γ j).toCircle x ∈ (P j).arc (v j) then (1 : ℂ) else 0
    have hind_cell :
        (fun x : F ↦ if x ∈ AddChar.arcBohrCell γ P v then (1 : ℂ) else 0) =
          ∏ j : Fin d, g j := by
      ext x
      rw [Finset.prod_apply]
      by_cases hx : x ∈ AddChar.arcBohrCell γ P v
      · have hmem : ∀ j : Fin d, (γ j).toCircle x ∈ (P j).arc (v j) :=
          AddChar.mem_arcBohrCell_iff.mp hx
        simp [hx, g, hmem]
      · have hnot : ¬ ∀ j : Fin d, (γ j).toCircle x ∈ (P j).arc (v j) :=
          fun h ↦ hx (AddChar.mem_arcBohrCell_iff.mpr h)
        obtain ⟨j₀, hj₀⟩ := not_forall.mp hnot
        have hprod : ∏ j : Fin d, g j x = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g, hj₀])
        simp [hx, hprod]
    rw [hind_cell]
    calc AddChar.spectralNorm (∏ j : Fin d, g j)
        ≤ ∏ j : Fin d, AddChar.spectralNorm (g j) := spectralNorm_prod_le Finset.univ g
      _ = ∏ j : Fin d, paperL1Norm (paperHat (g j)) :=
          Finset.prod_congr rfl fun j _ ↦ (paperL1Norm_paperHat_eq_spectralNorm (g j)).symm
      _ ≤ ∏ _j : Fin d, 4 * Real.log p :=
          Finset.prod_le_prod₀ (fun _ _ ↦ paperL1Norm_nonneg _) fun j _ ↦
            lem4_2_arc_fourier_decay p (γ j) (P j) (v j)
      _ = (4 * Real.log p) ^ d := by simp
  rw [paperL1Norm_paperHat_eq_spectralNorm, hind_W]
  calc AddChar.spectralNorm
        (∑ v ∈ X, fun x : F ↦ if x ∈ AddChar.arcBohrCell γ P v then (1 : ℂ) else 0)
      ≤ ∑ v ∈ X, AddChar.spectralNorm
          (fun x : F ↦ if x ∈ AddChar.arcBohrCell γ P v then (1 : ℂ) else 0) :=
        AddChar.spectralNorm_sum_le X _
    _ ≤ ∑ _v ∈ X, (4 * Real.log p) ^ d := Finset.sum_le_sum fun v _ ↦ hcell_bound v
    _ = (#X : ℝ) * (4 * Real.log p) ^ d := by simp
    _ ≤ (Nat.ceil τ⁻¹ : ℝ) ^ d * (4 * Real.log p) ^ d := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlog_nn d)
        exact_mod_cast hX_card

/-- Scaled `(τ, d)`-wrappers `W.image (c * ·)` (`c ≠ 0`) satisfy the same average Fourier decay
bound `(Nat.ceil τ⁻¹ : ℝ) ^ d * (4 * Real.log p) ^ d`. -/
theorem lem4_3_wrapper_image_mul_fourier_decay (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [DecidableEq F]
    {τ : ℝ} {d : ℕ} {W : Finset F} (hW : AddChar.IsArcWrapper τ d W)
    {c : F} (hc : c ≠ 0) :
    paperL1Norm (paperHat (fun x : F ↦ if x ∈ W.image (c * ·) then (1 : ℂ) else 0)) ≤
      (Nat.ceil τ⁻¹ : ℝ) ^ d * (4 * Real.log p) ^ d := by
  rw [paperL1Norm_paperHat_image_mul_indicator hc W]
  exact lem4_3_wrapper_fourier_decay p hW

end WrapperFourierDecay

end Papers.arxiv_2601_00135
