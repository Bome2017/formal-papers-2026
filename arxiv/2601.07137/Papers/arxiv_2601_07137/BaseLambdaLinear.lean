module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, "Recovering polynomials
   over finite fields from noisy character values", arXiv:2601.07137 (v1),
   https://arxiv.org/abs/2601.07137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Papers.arxiv_2601_07137.Preliminaries
public import Papers.arxiv_2601_07137.Pseudopolynomials
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Positivity

/-!
# Shared Base-`Λ` Linear Maps and Unique Factorization Helpers

Shared finite-dimensional base-`Λ` (`Λ = X ^ q - X`) polynomial linear maps, Hasse-derivative
reduction maps, Hamming-distance counting helpers, and monic irreducible `normalizedFactors`
multiplicity helpers used across `QuadCharRecovery`, `TraceCharTwoRecovery`, `PowerResidueRecovery`,
and `SmallCharTraceRecovery` for Swastik Kopparty, *Recovering polynomials over finite fields from
noisy character values* (`arXiv:2601.07137v1`).

## Main declarations

* **Counting & dimension-comparison helpers**:
  - `Papers.arxiv_2601_07137.card_filter_ne_le_of_hammingDist`
  - `Papers.arxiv_2601_07137.eight_mul_three_add_half`
  - `Papers.arxiv_2601_07137.finrank_prod_fin_eq`
* **Base-`Λ` polynomial & derivative linear maps**:
  - `Papers.arxiv_2601_07137.extBaseLambdaSubPoly`,
    `Papers.arxiv_2601_07137.extBaseLambdaSubPoly_def`
  - `Papers.arxiv_2601_07137.natDegree_extBaseLambdaSubPoly_le`,
    `Papers.arxiv_2601_07137.eval_hasseDeriv_eq_extBaseLambdaSubPoly`,
    `Papers.arxiv_2601_07137.eval_hasseDeriv_mul_range`
  - `Papers.arxiv_2601_07137.extCoeffPolyLM`,
    `Papers.arxiv_2601_07137.extCoeffPolyLM_apply`,
    `Papers.arxiv_2601_07137.extSubCoeffPolyLM`,
    `Papers.arxiv_2601_07137.extSubCoeffPolyLM_apply`
  - `Papers.arxiv_2601_07137.natDegree_extSubCoeffPolyLM_le`,
    `Papers.arxiv_2601_07137.eval_hasseDeriv_extCoeffPolyLM`,
    `Papers.arxiv_2601_07137.natDegree_baseLambda_sum_lt`,
    `Papers.arxiv_2601_07137.extCoeffPolyLM_props`
* **Monic irreducible factorization multiplicity helpers**:
  - `Papers.arxiv_2601_07137.monic_of_mem_normalizedFactors`
  - `Papers.arxiv_2601_07137.count_normalizedFactors_dvd_iff`
  - `Papers.arxiv_2601_07137.count_normalizedFactors_eq_iff`
  - `Papers.arxiv_2601_07137.prod_toFinset_count_normalizedFactors_eq`
  - `Papers.arxiv_2601_07137.prod_toFinset_normalizedFactors_of_squarefree`

## Source correspondence

Supports the linear-system interpolation and factor-multiplicity steps of `Section 3`,
`Section 4`, `Appendix B`, and `Appendix C` of `main.tex`
(`arXiv:2601.07137v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_07137

open Polynomial Finset

/-! ### Counting and dimension helpers -/

section CountingHelpers

/-- Upper bound on the error set cardinality from a real Hamming-distance bound
`hammingDist r f ≤ e`. -/
theorem card_filter_ne_le_of_hammingDist {F : Type*} [Fintype F] [DecidableEq F] {e : ℕ}
    {r f : F → F} (hr : (hammingDist r f : ℝ) ≤ e) :
    (Finset.univ.filter fun α ↦ r α ≠ f α).card ≤ e := by
  exact_mod_cast (show ((Finset.univ.filter fun α ↦ r α ≠ f α).card : ℝ) ≤ e by
    rw [← hammingDist_eq_card_filter_ne]; exact hr)

/-- If `8 ∣ M`, then `(3 * (M / 8) + M / 2 : ℝ) = (7 / 8 : ℝ) * M`. -/
theorem eight_mul_three_add_half {M : ℕ} (h8 : 8 ∣ M) :
    ((3 * (M / 8) + M / 2 : ℕ) : ℝ) = (7 / 8 : ℝ) * (M : ℝ) := by
  have h1 : 8 * (3 * (M / 8) + M / 2) = 7 * M := by have := Nat.mul_div_cancel' h8; omega
  have h2 : (8 * (3 * (M / 8) + M / 2 : ℕ) : ℝ) = 7 * (M : ℝ) := by exact_mod_cast h1
  linarith

/-- Translates a natural-number parameter inequality into a strict `Module.finrank` inequality for
the Step-2 interpolation linear map. -/
theorem finrank_prod_fin_eq {F : Type*} [Field F] (t k tB kB M kT : ℕ)
    (hlt : M * (kT + 1) < t * (k + 1) + tB * (kB + 1)) :
    Module.finrank F (Fin M × Fin (kT + 1) → F) <
      Module.finrank F ((Fin t → Fin (k + 1) → F) × (Fin tB → Fin (kB + 1) → F)) := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact hlt

end CountingHelpers

/-! ### Base-`Λ` polynomial and Hasse-derivative reduction linear maps -/

section BaseLambdaMaps

/-- Explicit polynomial `∑_{i < t} (-1)^i * (E_coeff i)^[l - i]` agreeing with the `l`-th Hasse
derivative of `∑_{i < t} E_coeff i * Λ^i` on `F` for `l < q`. -/
noncomputable def extBaseLambdaSubPoly {F : Type*} [CommRing F] (t l : ℕ)
    (E_coeff : ℕ → F[X]) : F[X] :=
  ∑ i ∈ Finset.range t,
    if i ≤ l then (-1 : F[X]) ^ i * hasseDeriv (l - i) (E_coeff i) else 0

/-- Definitional unfolding of `extBaseLambdaSubPoly`. -/
theorem extBaseLambdaSubPoly_def {F : Type*} [CommRing F] (t l : ℕ) (E_coeff : ℕ → F[X]) :
    extBaseLambdaSubPoly t l E_coeff =
      ∑ i ∈ Finset.range t,
        if i ≤ l then (-1 : F[X]) ^ i * hasseDeriv (l - i) (E_coeff i) else 0 := by
  simp only [extBaseLambdaSubPoly]

/-- Degree bound `(extBaseLambdaSubPoly t l E_coeff).natDegree ≤ h` when `(E_coeff i).natDegree ≤ h`
for all `i < t`. -/
theorem natDegree_extBaseLambdaSubPoly_le {F : Type*} [Field F] {t l h : ℕ}
    {E_coeff : ℕ → F[X]} (hdeg : ∀ i < t, (E_coeff i).natDegree ≤ h) :
    (extBaseLambdaSubPoly t l E_coeff).natDegree ≤ h := by
  rw [extBaseLambdaSubPoly_def]
  refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
  rw [Finset.mem_range] at hi; dsimp only [Function.comp_def]
  split_ifs
  · refine (natDegree_mul_le).trans ?_
    rw [show ((-1 : F[X]) ^ i).natDegree = 0 by simp, zero_add]
    exact (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans (hdeg i hi))
  · simp

/-- Pointwise agreement on `F` between `hasseDeriv l (∑_{i < t} E_coeff i * Λ^i)` and
`extBaseLambdaSubPoly t l E_coeff` for `l < q`. -/
theorem eval_hasseDeriv_eq_extBaseLambdaSubPoly {F : Type*} [Field F] [Fintype F]
    {E : F[X]} {t l : ℕ} {E_coeff : ℕ → F[X]} (hl : l < Fintype.card F)
    (hE : E = ∑ i ∈ Finset.range t, E_coeff i * (X ^ Fintype.card F - X) ^ i) (α : F) :
    (hasseDeriv l E).eval α = (extBaseLambdaSubPoly t l E_coeff).eval α := by
  rw [hE, map_sum, eval_finsetSum, extBaseLambdaSubPoly_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_hasseDeriv_mul_X_pow_card_sub_X_pow (E_coeff i) i hl α]
  split_ifs <;> simp

/-- Range-indexed Leibniz formula for `(hasseDeriv l (f * g)).eval α`. -/
theorem eval_hasseDeriv_mul_range {R : Type*} [CommRing R] (l : ℕ) (f g : R[X]) (α : R) :
    (hasseDeriv l (f * g)).eval α =
      ∑ l₁ ∈ Finset.range (l + 1),
        (hasseDeriv l₁ f).eval α * (hasseDeriv (l - l₁) g).eval α := by
  rw [hasseDeriv_mul, eval_finsetSum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ (hasseDeriv x f * hasseDeriv y g).eval α) l]
  exact Finset.sum_congr rfl fun _ _ ↦ eval_mul

/-- Linear map sending a `(Fin t → Fin (k + 1) → F)` coefficient table to the base-`Λ`
pseudopolynomial `∑ i < t, (∑ j ≤ k, u i j * X^j) * Λ^i`. -/
noncomputable def extCoeffPolyLM (F : Type*) [Field F] [Fintype F] (t k : ℕ) :
    (Fin t → Fin (k + 1) → F) →ₗ[F] F[X] where
  toFun u := ∑ i : Fin t, (∑ j : Fin (k + 1), C (u i j) * X ^ (j : ℕ)) *
    (X ^ Fintype.card F - X) ^ (i : ℕ)
  map_add' _ _ := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
      smul_eq_C_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Application formula for `extCoeffPolyLM`. -/
theorem extCoeffPolyLM_apply (F : Type*) [Field F] [Fintype F] (t k : ℕ)
    (u : Fin t → Fin (k + 1) → F) :
    extCoeffPolyLM F t k u =
      ∑ i : Fin t, (∑ j : Fin (k + 1), C (u i j) * X ^ (j : ℕ)) *
        (X ^ Fintype.card F - X) ^ (i : ℕ) := by
  simp only [extCoeffPolyLM, LinearMap.coe_mk, AddHom.coe_mk]

/-- Linear map computing the degree-`≤ k` polynomial representative of the `l`-th Hasse
derivative of `extCoeffPolyLM F t k u` on `F` for `l < q`. -/
noncomputable def extSubCoeffPolyLM (F : Type*) [Field F] (t k l : ℕ) :
    (Fin t → Fin (k + 1) → F) →ₗ[F] F[X] where
  toFun u := ∑ i : Fin t, if (i : ℕ) ≤ l then
    (-1 : F[X]) ^ (i : ℕ) * hasseDeriv (l - i) (∑ j : Fin (k + 1), C (u i j) * X ^ (j : ℕ))
    else 0
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]
    · rw [add_zero]
  map_smul' a u := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · have hsum : (∑ j : Fin (k + 1), C (a * u i j) * X ^ (j : ℕ)) =
          a • ∑ j : Fin (k + 1), C (u i j) * X ^ (j : ℕ) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, smul_eq_C_mul, mul_assoc]
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hsum, map_smul, mul_smul_comm]
    · rw [smul_zero]

/-- Application formula for `extSubCoeffPolyLM`. -/
theorem extSubCoeffPolyLM_apply (F : Type*) [Field F] (t k l : ℕ)
    (u : Fin t → Fin (k + 1) → F) :
    extSubCoeffPolyLM F t k l u =
      ∑ i : Fin t, if (i : ℕ) ≤ l then
        (-1 : F[X]) ^ (i : ℕ) * hasseDeriv (l - i) (∑ j : Fin (k + 1), C (u i j) * X ^ (j : ℕ))
      else 0 := by
  simp only [extSubCoeffPolyLM, LinearMap.coe_mk, AddHom.coe_mk]

/-- Degree bound `(extSubCoeffPolyLM F t k l u).natDegree ≤ k`. -/
theorem natDegree_extSubCoeffPolyLM_le {F : Type*} [Field F]
    (t k l : ℕ) (u : Fin t → Fin (k + 1) → F) :
    (extSubCoeffPolyLM F t k l u).natDegree ≤ k := by
  rw [extSubCoeffPolyLM_apply]
  refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i _ ↦ ?_⟩
  dsimp only [Function.comp_def]
  split_ifs
  · refine (natDegree_mul_le).trans ?_
    rw [show ((-1 : F[X]) ^ (i : ℕ)).natDegree = 0 by simp, zero_add]
    refine (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans ((natDegree_sum_le _ _).trans
      ?_))
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun j _ ↦
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans (Nat.lt_succ_iff.mp j.isLt)⟩
  · simp

/-- Evaluation agreement `(hasseDeriv l (extCoeffPolyLM F t k u)).eval α =
(extSubCoeffPolyLM F t k l u).eval α` for `l < q` and `α : F`. -/
theorem eval_hasseDeriv_extCoeffPolyLM {F : Type*} [Field F] [Fintype F]
    {t k l : ℕ} (hl : l < Fintype.card F) (u : Fin t → Fin (k + 1) → F) (α : F) :
    (hasseDeriv l (extCoeffPolyLM F t k u)).eval α = (extSubCoeffPolyLM F t k l u).eval α := by
  rw [extCoeffPolyLM_apply, extSubCoeffPolyLM_apply, map_sum, eval_finsetSum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_hasseDeriv_mul_X_pow_card_sub_X_pow _ (i : ℕ) hl α]
  split_ifs <;> simp

/-- Degree bound `(∑ i < t, E_coeff i * Λ^i).natDegree < t * q` when `0 < t` and
`(E_coeff i).natDegree ≤ h < q` for all `i < t`. -/
theorem natDegree_baseLambda_sum_lt {F : Type*} [Field F] [Fintype F]
    {t h : ℕ} {E_coeff : ℕ → F[X]} (ht : 0 < t) (hhq : h < Fintype.card F)
    (hdeg : ∀ i < t, (E_coeff i).natDegree ≤ h) :
    (∑ i ∈ Finset.range t, E_coeff i * (X ^ Fintype.card F - X) ^ i).natDegree <
      t * Fintype.card F := by
  refine (natDegree_sum_le _ _).trans_lt ?_; rw [Finset.fold_max_lt]
  refine ⟨Nat.mul_pos ht Fintype.card_pos, fun i hi ↦ ?_⟩
  rw [Finset.mem_range] at hi; dsimp only [Function.comp_def]
  have hmul : (E_coeff i * (X ^ Fintype.card F - X) ^ i).natDegree ≤
      (E_coeff i).natDegree + i * Fintype.card F :=
    (natDegree_mul_le).trans (add_le_add le_rfl (by rw [natDegree_pow, natDegree_X_pow_card_sub_X]))
  have h1 := (hdeg i hi).trans_lt hhq
  have h2 : (i + 1) * Fintype.card F ≤ t * Fintype.card F := Nat.mul_le_mul_right _ hi
  rw [Nat.add_mul, one_mul] at h2; omega

/-- Bundled degree, pseudodegree, base-`Λ` expansion, and injectivity properties of
`extCoeffPolyLM F t k u` when `0 < t` and `k < q`. -/
theorem extCoeffPolyLM_props {F : Type*} [Field F] [Fintype F]
    {t k : ℕ} (ht : 0 < t) (hkq : k < Fintype.card F) (u : Fin t → Fin (k + 1) → F) :
    (extCoeffPolyLM F t k u).natDegree < t * Fintype.card F ∧
      pdeg F (extCoeffPolyLM F t k u) ≤ k ∧
      (∃ C_coeff : ℕ → F[X], (∀ i ∈ Finset.range t, (C_coeff i).natDegree ≤ k) ∧
        extCoeffPolyLM F t k u = ∑ i ∈ Finset.range t, C_coeff i * (X ^ Fintype.card F - X) ^ i) ∧
      (extCoeffPolyLM F t k u = 0 → u = 0) := by
  set Λ : F[X] := X ^ Fintype.card F - X
  let cfn : ℕ → F[X] := fun i ↦
    if hi : i < t then ∑ j : Fin (k + 1), C (u ⟨i, hi⟩ j) * X ^ (j : ℕ) else 0
  have hc_deg : ∀ i ∈ Finset.range t, (cfn i).natDegree ≤ k := fun i hi ↦ by
    rw [Finset.mem_range] at hi; dsimp only [cfn]; rw [dite_eq_left hi]
    refine (natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun j _ ↦
      ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)).trans (Nat.lt_succ_iff.mp j.isLt)⟩
  have hsum : extCoeffPolyLM F t k u = ∑ i ∈ Finset.range t, cfn i * Λ ^ i := by
    rw [extCoeffPolyLM_apply, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [cfn]; rw [dite_eq_left i.isLt]
  refine ⟨hsum ▸ natDegree_baseLambda_sum_lt ht hkq (fun i hi ↦ hc_deg i (Finset.mem_range.mpr hi)),
    ?_, ⟨cfn, hc_deg, hsum⟩, ?_⟩
  · rw [hsum, pdeg_sum_mul_pow_eq_sup t cfn (fun i hi ↦ (hc_deg i hi).trans_lt hkq)]
    exact Finset.sup_le fun i hi ↦ hc_deg i hi
  · intro h0; rw [hsum] at h0
    have hc0 := eq_zero_of_sum_mul_X_pow_card_sub_X_pow_eq_zero t cfn
      (fun i hi ↦ (hc_deg i hi).trans_lt hkq) h0
    ext i j
    have hi0 := hc0 i.1 (Finset.mem_range.mpr i.isLt)
    dsimp only [cfn] at hi0; rw [dite_eq_left i.isLt] at hi0
    have hc := congrArg (fun p : F[X] ↦ p.coeff j.1) hi0
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      coeff_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · simpa using hc
    · intro j' _ hjj'; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hjj'
    · intro hj; exact absurd (Finset.mem_univ j) hj

end BaseLambdaMaps

/-! ### Monic irreducible `normalizedFactors` helpers -/

section NormalizedFactorsHelpers

/-- Every element of `UniqueFactorizationMonoid.normalizedFactors P` is monic over a field. -/
theorem monic_of_mem_normalizedFactors {F : Type*} [Field F] [DecidableEq F] {P H : F[X]}
    (hmem : H ∈ UniqueFactorizationMonoid.normalizedFactors P) : H.Monic := by
  have h1 := congrArg leadingCoeff (UniqueFactorizationMonoid.normalize_normalized_factor H hmem)
  have hne0 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hmem
  rw [Polynomial.leadingCoeff_normalize,
    normalize_eq_one.mpr (leadingCoeff_ne_zero.mpr hne0).isUnit] at h1
  exact h1.symm

/-- For nonzero `P` and monic irreducible `H`, `H ^ k ∣ P` iff `k` is at most the multiplicity of
`H` in `normalizedFactors P`. -/
theorem count_normalizedFactors_dvd_iff {F : Type*} [Field F] [DecidableEq F]
    {P H : F[X]} (hP : P ≠ 0) (hHirr : Irreducible H) (hHmon : H.Monic) (k : ℕ) :
    H ^ k ∣ P ↔ k ≤ (UniqueFactorizationMonoid.normalizedFactors P).count H := by
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero k hHirr.ne_zero) hP, hHirr.normalizedFactors_pow, hHmon.normalize_eq_self,
    ← Multiset.le_count_iff_replicate_le]

/-- For nonzero `P` and monic irreducible `H`, the exact multiplicity of `H` dividing `P` equals
`(UniqueFactorizationMonoid.normalizedFactors P).count H`. -/
theorem count_normalizedFactors_eq_iff {F : Type*} [Field F] [DecidableEq F]
    {P H : F[X]} (hP : P ≠ 0) (hHirr : Irreducible H) (hHmon : H.Monic) (μ : ℕ) :
    (UniqueFactorizationMonoid.normalizedFactors P).count H = μ ↔
      H ^ μ ∣ P ∧ ¬ H ^ (μ + 1) ∣ P := by
  rw [count_normalizedFactors_dvd_iff hP hHirr hHmon μ,
    count_normalizedFactors_dvd_iff hP hHirr hHmon (μ + 1)]; omega

/-- A monic polynomial `g : F[X]` equals the product over `(normalizedFactors g).toFinset` of
`H ^ (normalizedFactors g).count H`. -/
theorem prod_toFinset_count_normalizedFactors_eq {F : Type*} [Field F] [DecidableEq F]
    {g : F[X]} (hg : g.Monic) :
    ∏ H ∈ (UniqueFactorizationMonoid.normalizedFactors g).toFinset,
      H ^ (UniqueFactorizationMonoid.normalizedFactors g).count H = g := by
  have hprod : ∀ s : Multiset F[X], s.prod = ∏ H ∈ s.toFinset, H ^ s.count H := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons, ih]
      by_cases ha : a ∈ s
      · rw [show (a ::ₘ s).toFinset = s.toFinset by ext x; simp [ha]]
        have ha_mem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
        rw [← Finset.mul_prod_erase s.toFinset (fun H ↦ H ^ (a ::ₘ s).count H) ha_mem,
          ← Finset.mul_prod_erase s.toFinset (fun H ↦ H ^ s.count H) ha_mem,
          Multiset.count_cons_self, pow_succ', mul_assoc]
        exact congrArg (a * ·) (congrArg (a ^ s.count a * ·) (Finset.prod_congr rfl fun x hx ↦ by
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1]))
      · rw [show (a ::ₘ s).toFinset = insert a s.toFinset by ext x; simp,
          Finset.prod_insert (by simpa using ha), Multiset.count_cons_self,
          Multiset.count_eq_zero.mpr ha, pow_one]
        exact congrArg (a * ·) (Finset.prod_congr rfl fun x hx ↦ by
          rw [Multiset.count_cons_of_ne (by rintro rfl; exact ha (Multiset.mem_toFinset.mp hx))])
  rw [← hprod, UniqueFactorizationMonoid.prod_normalizedFactors_eq hg.ne_zero, hg.normalize_eq_self]

/-- A monic squarefree polynomial `g : F[X]` equals the product of the distinct monic irreducibles
in `(normalizedFactors g).toFinset`. -/
theorem prod_toFinset_normalizedFactors_of_squarefree {F : Type*} [Field F] [DecidableEq F]
    {g : F[X]} (hg : g.Monic) (hg_sf : Squarefree g) :
    ∏ H ∈ (UniqueFactorizationMonoid.normalizedFactors g).toFinset, H = g := by
  have hcnt : ∀ H ∈ (UniqueFactorizationMonoid.normalizedFactors g).toFinset,
      (UniqueFactorizationMonoid.normalizedFactors g).count H = 1 := fun H hH ↦ by
    have hmem := Multiset.mem_toFinset.mp hH
    have hHirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor H hmem
    have hHmon := monic_of_mem_normalizedFactors hmem
    have hpos : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors g).count H :=
      Nat.succ_le_of_lt (Multiset.count_pos.mpr hmem)
    have hle1 : (UniqueFactorizationMonoid.normalizedFactors g).count H ≤ 1 := by
      by_contra hgt
      have hsq : H * H ∣ g := by
        rw [← sq]
        exact (count_normalizedFactors_dvd_iff hg.ne_zero hHirr hHmon 2).mpr (by omega)
      exact hHirr.not_isUnit (hg_sf H hsq)
    omega
  calc ∏ H ∈ (UniqueFactorizationMonoid.normalizedFactors g).toFinset, H
      = ∏ H ∈ (UniqueFactorizationMonoid.normalizedFactors g).toFinset,
          H ^ (UniqueFactorizationMonoid.normalizedFactors g).count H :=
        Finset.prod_congr rfl fun H hH ↦ by rw [hcnt H hH, pow_one]
    _ = g := prod_toFinset_count_normalizedFactors_eq hg

end NormalizedFactorsHelpers

end Papers.arxiv_2601_07137
