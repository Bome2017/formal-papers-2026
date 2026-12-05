module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Burgin, Anastasios Fragkos, David
   Kruzel, Michael Lacey, Amelia Stokolosa, "Reasonable bounds for Restricted Polynomial
   Progressions in $\mathbb F^n_p$", arXiv:2610.12831, https://arxiv.org/abs/2610.12831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12831.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finset.Union
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Qualitative Torsion-Rank Theorem for Restricted Polynomial Progressions

This module formalizes Section 5.2 of `arXiv:2610.12831`, giving
the qualitative proof of Proposition `\ref{prop:uniformTorsionRank}` together with the monicity,
tail-degree, and coefficient-sum bounds on determinant minor polynomials
shared with the quantitative proof.

## Main declarations

- `exists_place_norm_ne_one_of_not_isRootOfUnity`: Lemma `\ref{lem:kronecker}` (if $\theta \neq 0$
  in a number field is not a root of unity, some finite or infinite place has $|\theta|_v \neq 1$).
- `noetherian_polynomial`, `noetherian_polynomial_rat`: Hilbert's basis theorem for $R[X]$ and
  $\mathbb{Q}[X]$.
- `infRankMatrix_lt_implies_isRootOfUnity`: Lemma `\ref{lem:defRankImpliesUnity}`.
- `minorPoly_sub_X_pow_coeff_eq_zero`, `minorPoly_sub_X_pow_natDegree_le`,
  `minorPoly_sub_X_pow_abs_coeff_sum_le`, `minorPoly_abs_coeff_sum_le`, `minorPoly_monic`,
  `minorPoly_natDegree`, `minorPoly_monic_and_natDegree`, `minorPoly_tail_bound`: Lemma
  `\ref{lem:minorsMonic}` together with sharp tail-degree and $\ell^1$ coefficient-sum estimates.
- `exists_cutoff_generating_minors`, `exists_cutoff_rankMatrix_lt_iff_infRankMatrix_lt`:
  Lemma `\ref{lem:finitelyManyRowsSuffice}`.
- `exists_cutoff_rankMatrix_lt_implies_zero_or_isRootOfUnity`: Lemma
  `\ref{lem:fintiteDefRankImpliesUnity}` and Theorem `\ref{thm:qualitativeRankDeficiency}`.
- `exists_minor_cyclotomic_bezout`, `goodCharacteristics`, `exceptionalCharacteristics`,
  `uniformTorsionRank_qualitative`: Lemmas `\ref{lem:goodCharacteristics}`,
  `\ref{lem:exceptionalCharacteristics}`, and the qualitative proof of
  Proposition `\ref{prop:uniformTorsionRank}`.

## Source correspondence

- `final_draft_with_quantitative_bounds.tex`, Section 5.2.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2610_12831

/-! ### Kronecker's Place Criterion and Hilbert's Basis Theorem -/

section KroneckerAndNoetherian

/-- **Lemma (`lem:kronecker`)**: If $K$ is a number field and $\theta \in K^\times$ is not a root
of unity, then there exists a finite or infinite place $v$ of $K$ such that $|\theta|_v \neq 1$. -/
theorem exists_place_norm_ne_one_of_not_isRootOfUnity
    {K : Type*} [Field K] [NumberField K] {θ : K} (hθ0 : θ ≠ 0)
    (hnot : ¬ ∃ s : ℕ, 0 < s ∧ θ ^ s = 1) :
    (∃ v : NumberField.FinitePlace K, v θ ≠ 1) ∨
      (∃ w : NumberField.InfinitePlace K, w θ ≠ 1) := by
  by_contra! h
  rcases h with ⟨hfin, hinf⟩
  have hval : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.valuation K θ ≤ 1 := by
    intro v
    have h1 : (NumberField.FinitePlace.mk v) θ = 1 := hfin (NumberField.FinitePlace.mk v)
    rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding'] at h1
    have hnn : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
        (v.valuation K θ) = 1 := NNReal.coe_eq_one.mp h1
    rw [← WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)]
    exact hnn.le
  obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := NumberField.RingOfIntegers K) (K := K) θ hval
  have hθ_int : IsIntegral ℤ θ := by rw [← ha]; exact NumberField.RingOfIntegers.isIntegral_coe a
  have hemb : ∀ φ : K →+* ℂ, ‖φ θ‖ ≤ 1 := fun φ ↦ by
    have h1 : (NumberField.InfinitePlace.mk φ) θ = 1 := hinf (NumberField.InfinitePlace.mk φ)
    rw [NumberField.InfinitePlace.apply] at h1
    exact h1.le
  obtain ⟨n, hn0, hn1⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hθ0 hθ_int hemb
  exact hnot ⟨n, hn0, hn1⟩

private lemma exists_absoluteValue_ne_one_of_not_isRootOfUnity
    {K : Type*} [Field K] [NumberField K] {θ : K} (hθ0 : θ ≠ 0)
    (hnot : ¬ ∃ s : ℕ, 0 < s ∧ θ ^ s = 1) :
    ∃ abv : AbsoluteValue K ℝ, abv θ ≠ 1 := by
  rcases exists_place_norm_ne_one_of_not_isRootOfUnity hθ0 hnot with ⟨v, hv⟩ | ⟨w, hw⟩
  · exact ⟨v.1, hv⟩
  · exact ⟨w.1, hw⟩

/-- **Hilbert's basis theorem**: if $R$ is a Noetherian commutative ring, then so is $R[X]$. -/
theorem noetherian_polynomial {R : Type*} [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing R[X] :=
  inferInstance

/-- In particular, $\mathbb{Q}[X]$ is a Noetherian ring. -/
theorem noetherian_polynomial_rat : IsNoetherianRing ℚ[X] :=
  inferInstance

end KroneckerAndNoetherian

/-! ### Rank Deficiency of the Infinite Matrix (`lem:defRankImpliesUnity`) -/

section InfiniteRankDeficiency

private lemma exists_sub_pow_unbounded {a B : ℝ} (ha : 1 < a) :
    ∃ y : ℕ, 2 ≤ y ∧ B < a ^ (y - 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B ha
  exact ⟨n + 2, by omega, lt_of_lt_of_le hn (pow_le_pow_right₀ ha.le (by omega))⟩

private lemma exists_inv_pow_lt {a B : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hB : 0 < B)
    (M : ℝ) : ∃ y : ℕ, 2 ≤ y ∧ M * a ^ (y - 1) < B := by
  by_cases hM : M ≤ 0
  · exact ⟨2, le_rfl, (mul_nonpos_of_nonpos_of_nonneg hM (pow_nonneg ha0.le _)).trans_lt hB⟩
  · push Not at hM
    obtain ⟨y, hy2, hy⟩ := exists_sub_pow_unbounded (B := M / B) (one_lt_inv₀ ha0 |>.mpr ha1)
    refine ⟨y, hy2, ?_⟩
    rw [inv_pow, div_lt_iff₀ hB, lt_inv_mul_iff₀ (pow_pos ha0 _)] at hy
    simpa [mul_comm] using hy

private lemma nat_add_pred_le_mul {a y : ℕ} (ha : 1 ≤ a) (hy : 2 ≤ y) :
    a + (y - 1) ≤ a * y := by
  calc a + (y - 1) = a + 1 * (y - 1) := by rw [one_mul]
    _ ≤ a + a * (y - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ ha) a
    _ = a * (1 + (y - 1)) := by ring
    _ = a * y := by rw [Nat.add_sub_cancel' (by omega)]

private lemma false_of_sum_mul_pow_eq_const_of_abv_lt_one {K : Type*} [Field K]
    (abv : AbsoluteValue K ℝ) {ℓ : ℕ} {θ : K} (hθ0 : θ ≠ 0) (ha_lt : abv θ < 1)
    {c : Fin ℓ → K} (hc_ne : c ≠ 0)
    (heq : ∀ y : ℕ, 2 ≤ y → ∑ j : Fin ℓ, c j * θ ^ (y ^ (j.1 + 1)) = ∑ j : Fin ℓ, c j) :
    False := by
  classical
  let a : ℝ := abv θ
  have ha_pos : 0 < a := abv.pos hθ0
  let C : K := ∑ j : Fin ℓ, c j
  have hC0 : C = 0 := by
    by_contra hCne
    let M : ℝ := ∑ j : Fin ℓ, abv (c j)
    obtain ⟨y, hy2, hy_lt⟩ := exists_inv_pow_lt ha_pos ha_lt (abv.pos hCne) M
    have hbd : abv C ≤ M * a ^ (y - 1) := by
      calc abv C
          = abv (∑ j : Fin ℓ, c j * θ ^ (y ^ (j.1 + 1))) := by
              dsimp only [C]; rw [heq y hy2]
        _ ≤ ∑ j : Fin ℓ, abv (c j * θ ^ (y ^ (j.1 + 1))) := abv.sum_le _ _
        _ = ∑ j : Fin ℓ, abv (c j) * a ^ (y ^ (j.1 + 1)) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow]
        _ ≤ ∑ j : Fin ℓ, abv (c j) * a ^ (y - 1) := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abv.nonneg _)
              refine pow_le_pow_of_le_one ha_pos.le ha_lt.le ?_
              exact (Nat.sub_le y 1).trans
                ((pow_one y).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
        _ = M * a ^ (y - 1) := (Finset.sum_mul Finset.univ _ _).symm
    linarith
  let nzSet : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hnz : nzSet.Nonempty := by
    by_contra! h_empty
    apply hc_ne; ext j
    have : j ∉ nzSet := by simp [h_empty]
    simpa [nzSet] using this
  let j₁ : Fin ℓ := nzSet.min' hnz
  have hj₁_ne : c j₁ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem nzSet hnz)).2
  let tailSet : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ j₁ < j
  let M : ℝ := ∑ j ∈ tailSet, abv (c j)
  obtain ⟨y, hy2, hy_lt⟩ := exists_inv_pow_lt ha_pos ha_lt (abv.pos hj₁_ne) M
  have hsplit : ∀ j : Fin ℓ, j < j₁ → c j = 0 := by
    intro j hj; by_contra hcj
    have hj_mem : j ∈ nzSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
    exact (not_le_of_gt hj) (Finset.min'_le nzSet j hj_mem)
  have hterm : c j₁ * θ ^ (y ^ (j₁.1 + 1)) = - ∑ j ∈ tailSet, c j * θ ^ (y ^ (j.1 + 1)) := by
    rw [eq_neg_iff_add_eq_zero, ← hC0]
    dsimp only [C]
    rw [← heq y hy2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j₁ < j), add_comm]
    congr 1
    rw [Finset.sum_eq_single j₁]
    · intro j hj hne
      simp [hsplit j (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) hne)]
    · intro hj₁_not
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, lt_irrefl j₁⟩) hj₁_not
  have hkey : abv (c j₁) * a ^ (y ^ (j₁.1 + 1)) ≤
      ∑ j ∈ tailSet, abv (c j) * a ^ (y ^ (j.1 + 1)) := by
    calc abv (c j₁) * a ^ (y ^ (j₁.1 + 1))
        = abv (- ∑ j ∈ tailSet, c j * θ ^ (y ^ (j.1 + 1))) := by rw [← hterm, map_mul, map_pow]
      _ = abv (∑ j ∈ tailSet, c j * θ ^ (y ^ (j.1 + 1))) := abv.map_neg _
      _ ≤ ∑ j ∈ tailSet, abv (c j * θ ^ (y ^ (j.1 + 1))) := abv.sum_le _ _
      _ = ∑ j ∈ tailSet, abv (c j) * a ^ (y ^ (j.1 + 1)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow]
  have hpow_le : ∀ j ∈ tailSet, a ^ (y ^ (j.1 + 1)) ≤ a ^ (y ^ (j₁.1 + 1)) * a ^ (y - 1) := by
    intro j hj
    have hj_exp : j₁.1 + 2 ≤ j.1 + 1 := Nat.succ_le_succ (Finset.mem_filter.mp hj).2
    have hdiff : y ^ (j₁.1 + 1) + (y - 1) ≤ y ^ (j.1 + 1) :=
      (nat_add_pred_le_mul (Nat.one_le_pow _ _ (by omega)) hy2).trans
        ((pow_succ y (j₁.1 + 1)).symm.le.trans (Nat.pow_le_pow_right (by omega) hj_exp))
    rw [← pow_add]
    exact pow_le_pow_of_le_one ha_pos.le ha_lt.le hdiff
  have hbd : abv (c j₁) * a ^ (y ^ (j₁.1 + 1)) ≤ (M * a ^ (y - 1)) * a ^ (y ^ (j₁.1 + 1)) := by
    calc abv (c j₁) * a ^ (y ^ (j₁.1 + 1))
        ≤ ∑ j ∈ tailSet, abv (c j) * a ^ (y ^ (j.1 + 1)) := hkey
      _ ≤ ∑ j ∈ tailSet, abv (c j) * (a ^ (y ^ (j₁.1 + 1)) * a ^ (y - 1)) :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hpow_le j hj) (abv.nonneg _)
      _ = (M * a ^ (y - 1)) * a ^ (y ^ (j₁.1 + 1)) := by rw [← Finset.sum_mul]; ring
  have hle := le_of_mul_le_mul_right hbd (pow_pos ha_pos _)
  linarith

private lemma false_of_sum_mul_pow_eq_const_of_one_lt_abv {K : Type*} [Field K]
    (abv : AbsoluteValue K ℝ) {ℓ : ℕ} {θ : K} (ha_gt : 1 < abv θ)
    {c : Fin ℓ → K} (hc_ne : c ≠ 0)
    (heq : ∀ y : ℕ, 2 ≤ y → ∑ j : Fin ℓ, c j * θ ^ (y ^ (j.1 + 1)) = ∑ j : Fin ℓ, c j) :
    False := by
  classical
  let a : ℝ := abv θ
  have ha_pos : 0 < a := by linarith
  let C : K := ∑ j : Fin ℓ, c j
  let nzSet : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hnz : nzSet.Nonempty := by
    by_contra! h_empty
    apply hc_ne; ext j
    have : j ∉ nzSet := by simp [h_empty]
    simpa [nzSet] using this
  let j₀ : Fin ℓ := nzSet.max' hnz
  have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nzSet hnz)).2
  have hcj₀_pos : 0 < abv (c j₀) := abv.pos hj₀_ne
  let headSet : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ j < j₀
  let B : ℝ := abv C + ∑ j ∈ headSet, abv (c j)
  obtain ⟨y, hy2, hy_gt⟩ := exists_sub_pow_unbounded (B := (B + 1) / abv (c j₀)) ha_gt
  have hsplit : ∀ j : Fin ℓ, j₀ < j → c j = 0 := by
    intro j hj; by_contra hcj
    have hj_mem : j ∈ nzSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
    exact (not_le_of_gt hj) (Finset.le_max' nzSet j hj_mem)
  have hterm : c j₀ * θ ^ (y ^ (j₀.1 + 1)) = C - ∑ j ∈ headSet, c j * θ ^ (y ^ (j.1 + 1)) := by
    rw [eq_sub_iff_add_eq]
    dsimp only [C]
    rw [← heq y hy2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j < j₀), add_comm]
    congr 1
    rw [Finset.sum_eq_single j₀]
    · intro j hj hne
      simp [hsplit j (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) hne.symm)]
    · intro hj₀_not
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, lt_irrefl j₀⟩) hj₀_not
  have hkey : abv (c j₀) * a ^ (y ^ (j₀.1 + 1)) ≤
      abv C + ∑ j ∈ headSet, abv (c j) * a ^ (y ^ (j.1 + 1)) := by
    calc abv (c j₀) * a ^ (y ^ (j₀.1 + 1))
        = abv (C + - ∑ j ∈ headSet, c j * θ ^ (y ^ (j.1 + 1))) := by
            rw [← sub_eq_add_neg, ← hterm, map_mul, map_pow]
      _ ≤ abv C + abv (- ∑ j ∈ headSet, c j * θ ^ (y ^ (j.1 + 1))) := abv.add_le _ _
      _ = abv C + abv (∑ j ∈ headSet, c j * θ ^ (y ^ (j.1 + 1))) := by rw [abv.map_neg]
      _ ≤ abv C + ∑ j ∈ headSet, abv (c j * θ ^ (y ^ (j.1 + 1))) :=
            add_le_add le_rfl (abv.sum_le _ _)
      _ = abv C + ∑ j ∈ headSet, abv (c j) * a ^ (y ^ (j.1 + 1)) := by
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, map_pow]
  have hhead_le : ∑ j ∈ headSet, abv (c j) * a ^ (y ^ (j.1 + 1)) ≤
      (∑ j ∈ headSet, abv (c j)) * a ^ (y ^ j₀.1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (abv.nonneg _)
    exact pow_le_pow_right₀ ha_gt.le (Nat.pow_le_pow_right (by omega) (Finset.mem_filter.mp hj).2)
  have hbd1 : abv (c j₀) * a ^ (y ^ (j₀.1 + 1)) ≤ B * a ^ (y ^ j₀.1) := by
    calc abv (c j₀) * a ^ (y ^ (j₀.1 + 1))
        ≤ abv C + ∑ j ∈ headSet, abv (c j) * a ^ (y ^ (j.1 + 1)) := hkey
      _ ≤ abv C * a ^ (y ^ j₀.1) + (∑ j ∈ headSet, abv (c j)) * a ^ (y ^ j₀.1) :=
            add_le_add (le_mul_of_one_le_right (abv.nonneg _) (one_le_pow₀ ha_gt.le)) hhead_le
      _ = B * a ^ (y ^ j₀.1) := by simp [B, add_mul]
  have hexp_ge : y ^ j₀.1 + (y - 1) ≤ y ^ (j₀.1 + 1) :=
    (nat_add_pred_le_mul (Nat.one_le_pow _ _ (by omega)) hy2).trans (pow_succ y j₀.1).symm.le
  have hbd2 : abv (c j₀) * a ^ (y - 1) * a ^ (y ^ j₀.1) ≤ B * a ^ (y ^ j₀.1) := by
    calc abv (c j₀) * a ^ (y - 1) * a ^ (y ^ j₀.1)
        = abv (c j₀) * (a ^ (y ^ j₀.1) * a ^ (y - 1)) := by ring
      _ ≤ abv (c j₀) * a ^ (y ^ (j₀.1 + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (abv.nonneg _)
            rw [← pow_add]; exact pow_le_pow_right₀ ha_gt.le hexp_ge
      _ ≤ B * a ^ (y ^ j₀.1) := hbd1
  have hle := le_of_mul_le_mul_right hbd2 (pow_pos ha_pos _)
  rw [div_lt_iff₀ hcj₀_pos] at hy_gt
  linarith

private lemma exists_numberField_lift {ℓ : ℕ} (θ : AlgebraicClosure ℚ)
    (c : Fin ℓ → AlgebraicClosure ℚ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K)
      (f : K →+* AlgebraicClosure ℚ) (θK : K) (cK : Fin ℓ → K),
      Function.Injective f ∧ f θK = θ ∧ ∀ j, f (cK j) = c j := by
  obtain ⟨S, hS_fin, hSθ, hSc⟩ :
      ∃ S : Set (AlgebraicClosure ℚ), S.Finite ∧ θ ∈ S ∧ ∀ j, c j ∈ S :=
    ⟨insert θ (Set.range c), (Set.finite_range c).insert θ, Set.mem_insert θ _,
      fun j ↦ Set.mem_insert_of_mem θ ⟨j, rfl⟩⟩
  have : Finite S := hS_fin.to_subtype
  let K := IntermediateField.adjoin ℚ S
  have hS_int : ∀ x ∈ S, IsIntegral ℚ x := fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have instNF : NumberField K :=
    { to_charZero := K.charZero
      to_finiteDimensional := IntermediateField.finiteDimensional_adjoin hS_int }
  exact ⟨K, inferInstance, instNF, K.val.toRingHom,
    ⟨θ, IntermediateField.subset_adjoin ℚ S hSθ⟩,
    fun j ↦ ⟨c j, IntermediateField.subset_adjoin ℚ S (hSc j)⟩,
    fun _ _ h ↦ Subtype.ext h, rfl, fun _ ↦ rfl⟩

/-- **Lemma (`lem:defRankImpliesUnity`)**: If $\theta \in \overline{\mathbb{Q}}^\times$ and
$A_{\ell,\infty}(\theta)$ has rank strictly less than $\ell$, then $\theta$ is a root of unity. -/
theorem infRankMatrix_lt_implies_isRootOfUnity
    {ℓ : ℕ} {θ : AlgebraicClosure ℚ} (hθ0 : θ ≠ 0)
    (hrank : (infRankMatrix ℓ θ).rank < ℓ) :
    ∃ s : ℕ, 0 < s ∧ θ ^ s = 1 := by
  classical
  by_contra hnot
  have hne : (infRankMatrix ℓ θ).rank ≠ Fintype.card (Fin ℓ) := by
    rw [Fintype.card_fin]; exact hrank.ne
  have hninj : ¬ Function.Injective (infRankMatrix ℓ θ).mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective]; exact hne
  rw [Function.Injective] at hninj
  push Not at hninj
  obtain ⟨u, v, huv_eq, huv_ne⟩ := hninj
  let c : Fin ℓ → AlgebraicClosure ℚ := u - v
  have hc_ne : c ≠ 0 := sub_ne_zero.mpr huv_ne
  have hmul : (infRankMatrix ℓ θ).mulVec c = 0 := by
    change (infRankMatrix ℓ θ).mulVecLin (u - v) = 0
    rw [map_sub, sub_eq_zero]; exact huv_eq
  have heq_alg : ∀ y : ℕ, 2 ≤ y →
      ∑ j : Fin ℓ, c j * θ ^ (y ^ (j.1 + 1)) = ∑ j : Fin ℓ, c j := by
    intro y hy
    have hrow := congrFun hmul (y - 2)
    simp only [Matrix.mulVec, dotProduct, infRankMatrix_apply, Pi.zero_apply,
      Nat.sub_add_cancel hy] at hrow
    have hsub :
        (∑ j : Fin ℓ, (θ ^ (y ^ (j.1 + 1)) - 1) * c j) =
          (∑ j : Fin ℓ, c j * θ ^ (y ^ (j.1 + 1))) - ∑ j : Fin ℓ, c j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_mul, one_mul, mul_comm]
    rw [hsub, sub_eq_zero] at hrow
    exact hrow
  obtain ⟨K, instF, instNF, f, θK, cK, hf_inj, hθK, hcK⟩ := exists_numberField_lift θ c
  have hθK0 : θK ≠ 0 := fun h0 ↦ hθ0 (by rw [← hθK, h0, map_zero])
  have hnotK : ¬ ∃ s : ℕ, 0 < s ∧ θK ^ s = 1 := by
    rintro ⟨s, hs, hs1⟩
    exact hnot ⟨s, hs, by rw [← hθK, ← map_pow, hs1, map_one]⟩
  have hcK_ne : cK ≠ 0 := fun h0 ↦ hc_ne (funext fun j ↦ by
    rw [← hcK j, h0]; simp)
  have heq : ∀ y : ℕ, 2 ≤ y →
      ∑ j : Fin ℓ, cK j * θK ^ (y ^ (j.1 + 1)) = ∑ j : Fin ℓ, cK j := by
    intro y hy
    apply hf_inj
    simp only [map_sum, map_mul, map_pow, hθK, hcK]
    exact heq_alg y hy
  obtain ⟨abv, habv⟩ :=
    @exists_absoluteValue_ne_one_of_not_isRootOfUnity K instF instNF θK hθK0 hnotK
  rcases lt_or_gt_of_ne habv with ha_lt | ha_gt
  · exact false_of_sum_mul_pow_eq_const_of_abv_lt_one abv hθK0 ha_lt hcK_ne heq
  · exact false_of_sum_mul_pow_eq_const_of_one_lt_abv abv ha_gt hcK_ne heq

end InfiniteRankDeficiency

/-! ### Monicity and Coefficient Estimates for Minor Polynomials (`lem:minorsMonic`) -/

section MinorMonicAndBounds

private def permInvCount {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ)) : ℕ :=
  ((Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card

private lemma monotone_of_forall_succ_le {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ))
    (h : ∀ r : Fin ℓ, ∀ hr : r.1 + 1 < ℓ, σ r ≤ σ ⟨r.1 + 1, hr⟩) :
    Monotone (σ : Fin ℓ → Fin ℓ) := by
  intro a b hab
  suffices ∀ k (i : Fin ℓ), i.1 + k = b.1 → σ i ≤ σ b from
    this (b.1 - a.1) a (Nat.add_sub_cancel' (Fin.le_def.mp hab))
  intro k
  induction k with
  | zero => intro i hi; obtain rfl : i = b := Fin.ext (by omega); exact le_rfl
  | succ k ih =>
    intro i hi
    have hi1 : i.1 + 1 < ℓ := by omega
    exact (h i hi1).trans (ih ⟨i.1 + 1, hi1⟩ (by dsimp; omega))

private lemma perm_eq_one_of_monotone {ℓ : ℕ} (σ : Equiv.Perm (Fin ℓ))
    (hm : Monotone (σ : Fin ℓ → Fin ℓ)) : σ = 1 := by
  have hsm : StrictMono (σ : Fin ℓ → Fin ℓ) := hm.strictMono_of_injective σ.injective
  have hinv_sm : StrictMono ((σ⁻¹ : Equiv.Perm (Fin ℓ)) : Fin ℓ → Fin ℓ) := by
    intro a b hab
    by_contra hnot
    have hle := hsm.monotone (not_lt.mp hnot)
    have h1 : σ (σ⁻¹ b) = b := by change (σ * σ⁻¹) b = b; rw [mul_inv_cancel]; rfl
    have h2 : σ (σ⁻¹ a) = a := by change (σ * σ⁻¹) a = a; rw [mul_inv_cancel]; rfl
    rw [h1, h2] at hle
    exact (not_le_of_gt hab) hle
  have hid_le : ∀ (π : Equiv.Perm (Fin ℓ)), StrictMono (π : Fin ℓ → Fin ℓ) →
      ∀ i : Fin ℓ, i ≤ π i := by
    intro π hπ i
    rcases i with ⟨n, hn⟩
    induction n with
    | zero => exact Fin.le_def.mpr (Nat.zero_le _)
    | succ n ih =>
      have hn' : n < ℓ := Nat.lt_of_succ_lt hn
      have hlt := hπ (show (⟨n, hn'⟩ : Fin ℓ) < ⟨n + 1, hn⟩ from
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
      have ih' : n ≤ (π ⟨n, hn'⟩).1 := Fin.le_def.mp (ih hn')
      exact Fin.le_def.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt ih' hlt))
  ext i
  have h1 : i ≤ σ i := hid_le σ hsm i
  have h2 : σ i ≤ (σ⁻¹ : Equiv.Perm (Fin ℓ)) (σ i) := hid_le σ⁻¹ hinv_sm (σ i)
  have hinv : (σ⁻¹ : Equiv.Perm (Fin ℓ)) (σ i) = i := by
    change (σ⁻¹ * σ) i = i; rw [inv_mul_cancel]; rfl
  rw [hinv] at h2
  exact Fin.val_eq_of_eq (le_antisymm h2 h1)

private lemma exists_adjacent_descent {ℓ : ℕ} {σ : Equiv.Perm (Fin ℓ)} (hσ : σ ≠ 1) :
    ∃ r : Fin ℓ, ∃ hr : r.1 + 1 < ℓ, σ ⟨r.1 + 1, hr⟩ < σ r := by
  by_contra! hall
  exact hσ (perm_eq_one_of_monotone σ (monotone_of_forall_succ_le σ hall))

private lemma permInvCount_mul_swap_lt {ℓ : ℕ} {σ : Equiv.Perm (Fin ℓ)}
    {r : Fin ℓ} (hr : r.1 + 1 < ℓ) (hdesc : σ ⟨r.1 + 1, hr⟩ < σ r) :
    permInvCount (σ * Equiv.swap r ⟨r.1 + 1, hr⟩) < permInvCount σ := by
  let s : Fin ℓ := ⟨r.1 + 1, hr⟩
  let sw := Equiv.swap r s
  let τ := σ * sw
  let φ : Fin ℓ × Fin ℓ → Fin ℓ × Fin ℓ := fun p ↦ (sw p.1, sw p.2)
  have hφ_inj : Function.Injective φ := fun p q hpq ↦
    Prod.ext (sw.injective (congrArg Prod.fst hpq)) (sw.injective (congrArg Prod.snd hpq))
  let invσ := (Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1
  let invτ := (Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter fun p ↦ p.1 < p.2 ∧ τ p.2 < τ p.1
  have hrs_mem : (r, s) ∈ invσ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1), hdesc⟩
  have hmaps : ∀ p ∈ invτ, φ p ∈ invσ.erase (r, s) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hp12, hτp⟩
    have hp_ne_rs : p ≠ (r, s) := by
      intro hpeq; rw [hpeq] at hτp
      dsimp only [τ, sw] at hτp
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at hτp
      exact lt_asymm hdesc hτp
    have hφ_lt : sw p.1 < sw p.2 := by
      have hp12' : p.1.1 < p.2.1 := hp12
      have hne_pair : ¬(p.1.1 = r.1 ∧ p.2.1 = r.1 + 1) := fun ⟨h1, h2⟩ ↦
        hp_ne_rs (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp only [sw, Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff]
      split_ifs <;> simp_all [s] <;> omega
    have hφ_ne : φ p ≠ (r, s) := by
      intro hpeq
      have hp1 : p.1 = s :=
        sw.injective ((congrArg Prod.fst hpeq).trans (Equiv.swap_apply_right r s).symm)
      have hp2 : p.2 = r :=
        sw.injective ((congrArg Prod.snd hpeq).trans (Equiv.swap_apply_left r s).symm)
      rw [hp1, hp2] at hp12
      exact not_lt_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1)) hp12
    exact Finset.mem_erase.mpr
      ⟨hφ_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_lt, by simpa [τ] using hτp⟩⟩
  have hcard := Finset.card_le_card_of_injOn φ hmaps (fun _ _ _ _ h ↦ hφ_inj h)
  rw [Finset.card_erase_of_mem hrs_mem] at hcard
  have hpos : 0 < invσ.card := Finset.card_pos.mpr ⟨(r, s), hrs_mem⟩
  change invτ.card < invσ.card
  omega

private lemma permExponent_le_sub {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : Fin ℓ → ℕ}
    (hy0 : 2 ≤ y ⟨0, hℓ⟩) (hy_mono : StrictMono y) {σ : Equiv.Perm (Fin ℓ)} (hσ : σ ≠ 1) :
    (∑ r : Fin ℓ, (y r) ^ ((σ r).1 + 1)) + y ⟨0, hℓ⟩ ≤
      ∑ r : Fin ℓ, (y r) ^ (r.1 + 1) := by
  let e (π : Equiv.Perm (Fin ℓ)) : ℕ := ∑ r : Fin ℓ, (y r) ^ ((π r).1 + 1)
  have hmain : ∀ n : ℕ, ∀ π : Equiv.Perm (Fin ℓ), permInvCount π = n →
      (π = 1 ∧ e π = e 1) ∨ (π ≠ 1 ∧ e π + y ⟨0, hℓ⟩ ≤ e 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro π hn
      by_cases hπ : π = 1
      · left; exact ⟨hπ, by subst hπ; rfl⟩
      · right; refine ⟨hπ, ?_⟩
        obtain ⟨r, hr, hdesc⟩ := exists_adjacent_descent hπ
        let s : Fin ℓ := ⟨r.1 + 1, hr⟩
        let τ := π * Equiv.swap r s
        have hlt : permInvCount τ < n := hn ▸ permInvCount_mul_swap_lt hr hdesc
        have hrs_ne : r ≠ s := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
        have hτπ : e π + y ⟨0, hℓ⟩ ≤ e τ := by
          let T := Finset.univ.erase r |>.erase s
          have hs_mem : s ∈ Finset.univ.erase r :=
            Finset.mem_erase.mpr ⟨hrs_ne.symm, Finset.mem_univ _⟩
          have he_split (π' : Equiv.Perm (Fin ℓ)) :
              e π' = (y r) ^ ((π' r).1 + 1) + (y s) ^ ((π' s).1 + 1) +
                ∑ i ∈ T, (y i) ^ ((π' i).1 + 1) := by
            dsimp [e]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
              ← Finset.add_sum_erase (Finset.univ.erase r) _ hs_mem]
            ring
          have hT_eq : ∑ i ∈ T, (y i) ^ ((τ i).1 + 1) = ∑ i ∈ T, (y i) ^ ((π i).1 + 1) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have his : i ≠ s := (Finset.mem_erase.mp hi).1
              have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp [τ, Equiv.swap_apply_of_ne_of_ne hir his]
          rw [he_split π, he_split τ, hT_eq, show τ r = π s by simp [τ],
            show τ s = π r by simp [τ]]
          let a : ℕ := (π s).1 + 1
          let b : ℕ := (π r).1 + 1
          let k : ℕ := b - a
          have hab : a < b := Nat.succ_lt_succ hdesc
          have hb_eq : b = a + k := (Nat.add_sub_cancel' hab.le).symm
          let u : ℕ := y r
          let v : ℕ := y s
          have huv : u < v := hy_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
          have hy0_u : y ⟨0, hℓ⟩ ≤ u := hy_mono.monotone (Fin.le_def.mpr (Nat.zero_le _))
          have hu2 : 2 ≤ u := hy0.trans hy0_u
          have huk_pos : 1 ≤ u ^ k := Nat.one_le_pow k u (by omega)
          have huk_le_vk : u ^ k ≤ v ^ k := Nat.pow_le_pow_left huv.le k
          have hua_le_va : u ^ a ≤ v ^ a := Nat.pow_le_pow_left huv.le a
          have hvk_sub_pos : 1 ≤ v ^ k - u ^ k := by
            have := Nat.pow_lt_pow_left huv (by omega : k ≠ 0); omega
          have hdiff_id :
              v ^ a * (v ^ k - u ^ k) + (v ^ a - u ^ a) * (u ^ k - 1) +
                (u ^ (a + k) + v ^ a) = v ^ (a + k) + u ^ a := by
            zify [huk_le_vk, hua_le_va, huk_pos]; ring
          have hterm1 : y ⟨0, hℓ⟩ ≤ v ^ a * (v ^ k - u ^ k) :=
            ((hy0_u.trans huv.le).trans (Nat.le_self_pow (Nat.succ_ne_zero _) v)).trans
              (by simpa only [mul_one] using Nat.mul_le_mul_left (v ^ a) hvk_sub_pos)
          have hsum_le : u ^ (a + k) + v ^ a + y ⟨0, hℓ⟩ ≤ u ^ a + v ^ (a + k) := by
            calc u ^ (a + k) + v ^ a + y ⟨0, hℓ⟩
                ≤ u ^ (a + k) + v ^ a + v ^ a * (v ^ k - u ^ k) := Nat.add_le_add_left hterm1 _
              _ ≤ v ^ a * (v ^ k - u ^ k) + (v ^ a - u ^ a) * (u ^ k - 1) +
                    (u ^ (a + k) + v ^ a) := by
                  have h0 : 0 ≤ (v ^ a - u ^ a) * (u ^ k - 1) := Nat.zero_le _
                  linarith
              _ = u ^ a + v ^ (a + k) := by rw [hdiff_id, add_comm]
          change u ^ b + v ^ a + ∑ i ∈ T, (y i) ^ ((π i).1 + 1) + y ⟨0, hℓ⟩ ≤
            u ^ a + v ^ b + ∑ i ∈ T, (y i) ^ ((π i).1 + 1)
          rw [hb_eq]
          linarith
        rcases ih (permInvCount τ) hlt τ rfl with ⟨_, heτ⟩ | ⟨_, heτ⟩ <;> omega
  rcases hmain (permInvCount σ) σ rfl with ⟨h1, _⟩ | ⟨_, hle⟩
  · exact absurd h1 hσ
  · exact hle

private lemma minorPoly_eq_sum_perm_powerset (ℓ : ℕ) (y : Fin ℓ → ℕ) :
    minorPoly ℓ y =
      ∑ σ : Equiv.Perm (Fin ℓ),
        ∑ A ∈ (Finset.univ : Finset (Fin ℓ)).powerset,
          Polynomial.C ((Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ (ℓ - A.card)) *
            Polynomial.X ^ (∑ r ∈ A, (y r) ^ ((σ r).1 + 1)) := by
  rw [minorPoly_def, Matrix.det_apply', ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin ℓ)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, eq_intCast]
  have hprod :
      ∏ i : Fin ℓ, (minorMatrix ℓ y (Polynomial.X : ℤ[X])) (σ⁻¹ i) i =
        ∏ r : Fin ℓ, (Polynomial.X ^ ((y r) ^ ((σ r).1 + 1)) + (-1 : ℤ[X])) := by
    refine Fintype.prod_equiv (σ⁻¹ : Equiv.Perm (Fin ℓ)) _ _ fun i ↦ ?_
    rw [minorMatrix_apply, sub_eq_add_neg]
    have hinv : σ (σ⁻¹ i) = i := by change (σ * σ⁻¹) i = i; rw [mul_inv_cancel]; rfl
    rw [hinv]
  rw [hprod, Finset.prod_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hcard : (Finset.univ \ A).card = ℓ - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA), Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, hcard]
  have hneg : (-1 : ℤ[X]) ^ (ℓ - A.card) = (((-1 : ℤ) ^ (ℓ - A.card) : ℤ) : ℤ[X]) := by
    push_cast; rfl
  rw [hneg]; push_cast; ring

private lemma minorPoly_sub_X_pow_eq_sum_erase (ℓ : ℕ) (y : Fin ℓ → ℕ) :
    minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1)) =
      ∑ p ∈ ((Finset.univ : Finset (Equiv.Perm (Fin ℓ))) ×ˢ
          (Finset.univ : Finset (Fin ℓ)).powerset).erase (1, Finset.univ),
        Polynomial.C ((Equiv.Perm.sign p.1 : ℤ) * (-1 : ℤ) ^ (ℓ - p.2.card)) *
          Polynomial.X ^ (∑ r ∈ p.2, (y r) ^ ((p.1 r).1 + 1)) := by
  let S := (Finset.univ : Finset (Equiv.Perm (Fin ℓ))) ×ˢ
    (Finset.univ : Finset (Fin ℓ)).powerset
  let f : Equiv.Perm (Fin ℓ) × Finset (Fin ℓ) → ℤ[X] := fun p ↦
    Polynomial.C ((Equiv.Perm.sign p.1 : ℤ) * (-1 : ℤ) ^ (ℓ - p.2.card)) *
      Polynomial.X ^ (∑ r ∈ p.2, (y r) ^ ((p.1 r).1 + 1))
  have hm : minorPoly ℓ y = ∑ p ∈ S, f p := by
    rw [minorPoly_eq_sum_perm_powerset, Finset.sum_product]
  have hmem : (1, (Finset.univ : Finset (Fin ℓ))) ∈ S :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have hhead : f (1, (Finset.univ : Finset (Fin ℓ))) =
      Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1)) := by simp [f, Finset.card_univ]
  rw [hm, ← Finset.add_sum_erase S f hmem, hhead]
  ring

/-- Sharp tail-degree coefficient vanishing for `minorPoly ℓ y - X ^ d` (`lem:minorsMonic` tail
bound): every nonzero coefficient of `minorPoly ℓ y - X ^ d` has degree at most `d - y 0`. -/
theorem minorPoly_sub_X_pow_coeff_eq_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : Fin ℓ → ℕ}
    (hy0 : 2 ≤ y ⟨0, hℓ⟩) (hy_mono : StrictMono y) {k : ℕ}
    (hk : ∑ r : Fin ℓ, (y r) ^ (r.1 + 1) - y ⟨0, hℓ⟩ < k) :
    (minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))).coeff k = 0 := by
  let d : ℕ := ∑ r : Fin ℓ, (y r) ^ (r.1 + 1)
  rw [minorPoly_sub_X_pow_eq_sum_erase, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_ne : p ≠ (1, Finset.univ) := (Finset.mem_erase.mp hp).1
  have hdeg : ∑ r ∈ p.2, (y r) ^ ((p.1 r).1 + 1) ≤ d - y ⟨0, hℓ⟩ := by
    by_cases hp1 : p.1 = 1
    · have hp2 : p.2 ≠ Finset.univ := fun h ↦ hp_ne (Prod.ext hp1 h)
      have hne_sub : ¬ Finset.univ ⊆ p.2 :=
        fun h ↦ hp2 (Finset.eq_univ_iff_forall.mpr fun x ↦ h (Finset.mem_univ x))
      rw [Finset.not_subset] at hne_sub
      obtain ⟨r₀, -, hr₀_not⟩ := hne_sub
      have hsub : p.2 ⊆ Finset.univ.erase r₀ :=
        fun r hr ↦ Finset.mem_erase.mpr ⟨fun h ↦ hr₀_not (h ▸ hr), Finset.mem_univ r⟩
      have hsum_le :
          ∑ r ∈ p.2, (y r) ^ ((p.1 r).1 + 1) ≤
            ∑ r ∈ Finset.univ.erase r₀, (y r) ^ (r.1 + 1) := by
        have h1 : ∑ r ∈ p.2, (y r) ^ ((p.1 r).1 + 1) = ∑ r ∈ p.2, (y r) ^ (r.1 + 1) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hp1]; rfl
        rw [h1]; exact Finset.sum_le_sum_of_subset hsub
      have hr₀_ge : y ⟨0, hℓ⟩ ≤ (y r₀) ^ (r₀.1 + 1) :=
        (hy_mono.monotone (Fin.le_def.mpr (Nat.zero_le _))).trans
          (Nat.le_self_pow (Nat.succ_ne_zero _) _)
      have hd_split : (∑ r ∈ Finset.univ.erase r₀, (y r) ^ (r.1 + 1)) + (y r₀) ^ (r₀.1 + 1) = d :=
        Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r₀)
      omega
    · have hperm := permExponent_le_sub hℓ hy0 hy_mono hp1
      have hsub : ∑ r ∈ p.2, (y r) ^ ((p.1 r).1 + 1) ≤ ∑ r : Fin ℓ, (y r) ^ ((p.1 r).1 + 1) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
  rw [Polynomial.coeff_C_mul_X_pow]
  have hne : k ≠ ∑ r ∈ p.2, (y r) ^ ((p.1 r).1 + 1) := by omega
  simp [hne]

/-- Sharp tail-degree bound (`lem:minorsMonic`): for $\ell \ge 1$ and
$2 \le y_0 < \dots < y_{\ell-1}$, $R(X) = \Delta_y(X) - X^d$ satisfies $\deg(R) \le d - y_0$. -/
theorem minorPoly_sub_X_pow_natDegree_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : Fin ℓ → ℕ}
    (hy0 : 2 ≤ y ⟨0, hℓ⟩) (hy_mono : StrictMono y) :
    (minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))).natDegree ≤
      ∑ r : Fin ℓ, (y r) ^ (r.1 + 1) - y ⟨0, hℓ⟩ :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦
    minorPoly_sub_X_pow_coeff_eq_zero hℓ hy0 hy_mono hk

/-- $\ell^1$ tail coefficient-sum bound (`lem:minorsMonic` / `lem:smallMinors`):
for every finite $s \subset \mathbb{N}$,
$\sum_{k \in s} |(\Delta_y(X) - X^d)_k| \le 2^\ell \ell! - 1$. -/
theorem minorPoly_sub_X_pow_abs_coeff_sum_le {ℓ : ℕ} {y : Fin ℓ → ℕ} (s : Finset ℕ) :
    ∑ k ∈ s,
        |(minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))).coeff k| ≤
      (2 : ℤ) ^ ℓ * ℓ.factorial - 1 := by
  rw [minorPoly_sub_X_pow_eq_sum_erase]
  let S := (Finset.univ : Finset (Equiv.Perm (Fin ℓ))) ×ˢ
    (Finset.univ : Finset (Fin ℓ)).powerset
  let f : Equiv.Perm (Fin ℓ) × Finset (Fin ℓ) → ℤ[X] := fun p ↦
    Polynomial.C ((Equiv.Perm.sign p.1 : ℤ) * (-1 : ℤ) ^ (ℓ - p.2.card)) *
      Polynomial.X ^ (∑ r ∈ p.2, (y r) ^ ((p.1 r).1 + 1))
  have h1 : ∀ k ∈ s, |(∑ p ∈ S.erase (1, Finset.univ), f p).coeff k| ≤
      ∑ p ∈ S.erase (1, Finset.univ), |(f p).coeff k| := fun k _ ↦ by
    rw [Polynomial.finsetSum_coeff]; exact Finset.abs_sum_le_sum_abs _ _
  have hpos : 1 ≤ 2 ^ ℓ * ℓ.factorial :=
    Nat.succ_le_of_lt (Nat.mul_pos (pow_pos (by omega) ℓ) (Nat.factorial_pos ℓ))
  calc ∑ k ∈ s, |(∑ p ∈ S.erase (1, Finset.univ), f p).coeff k|
      ≤ ∑ k ∈ s, ∑ p ∈ S.erase (1, Finset.univ), |(f p).coeff k| := Finset.sum_le_sum h1
    _ = ∑ p ∈ S.erase (1, Finset.univ), ∑ k ∈ s, |(f p).coeff k| := Finset.sum_comm
    _ ≤ ∑ _p ∈ S.erase (1, Finset.univ), (1 : ℤ) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          let e := ∑ r ∈ p.2, (y r) ^ ((p.1 r).1 + 1)
          have hc_abs : |(Equiv.Perm.sign p.1 : ℤ) * (-1 : ℤ) ^ (ℓ - p.2.card)| = 1 := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
            rcases Int.units_eq_one_or (Equiv.Perm.sign p.1) with h | h <;> simp [h]
          have hterm : ∀ k ∈ s, |(f p).coeff k| = if k = e then (1 : ℤ) else 0 := fun k _ ↦ by
            dsimp only [f]; rw [Polynomial.coeff_C_mul_X_pow]
            split_ifs with h
            · exact hc_abs
            · simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          split_ifs <;> norm_num
    _ = ((S.erase (1, Finset.univ)).card : ℤ) := by simp
    _ = ((2 ^ ℓ * ℓ.factorial - 1 : ℕ) : ℤ) := by
          have hmem : (1, (Finset.univ : Finset (Fin ℓ))) ∈ S :=
            Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
          have hcard : S.card = 2 ^ ℓ * ℓ.factorial := by
            simp [S, Fintype.card_perm, mul_comm]
          rw [Finset.card_erase_of_mem hmem, hcard]
    _ = (2 : ℤ) ^ ℓ * ℓ.factorial - 1 := by rw [Int.ofNat_sub hpos]; push_cast; rfl

/-- $\ell^1$ coefficient-sum bound for `minorPoly ℓ y`:
$\sum_{k \in s} |(\Delta_y(X))_k| \le 2^\ell \ell!$ for every finset $s \subseteq \mathbb{N}$. -/
theorem minorPoly_abs_coeff_sum_le {ℓ : ℕ} {y : Fin ℓ → ℕ} (s : Finset ℕ) :
    ∑ k ∈ s, |(minorPoly ℓ y).coeff k| ≤ (2 : ℤ) ^ ℓ * ℓ.factorial := by
  have hadd : minorPoly ℓ y =
      (minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))) +
        Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1)) := (sub_add_cancel _ _).symm
  have h1 : ∀ k ∈ s, |(minorPoly ℓ y).coeff k| ≤
      |(minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))).coeff k| +
        |(Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1)) : ℤ[X]).coeff k| := fun k _ ↦ by
    conv_lhs => rw [hadd, Polynomial.coeff_add]
    exact abs_add_le _ _
  have hX : ∑ k ∈ s, |(Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1)) : ℤ[X]).coeff k| ≤ 1 := by
    let d : ℕ := ∑ r : Fin ℓ, (y r) ^ (r.1 + 1)
    have ht : ∀ k ∈ s, |(Polynomial.X ^ d : ℤ[X]).coeff k| = if k = d then (1 : ℤ) else 0 := by
      intro k _; rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
    split_ifs <;> norm_num
  have hsum := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib] at hsum
  have hR := minorPoly_sub_X_pow_abs_coeff_sum_le (ℓ := ℓ) (y := y) s
  linarith

private lemma minorPoly_sub_X_pow_degree_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : Fin ℓ → ℕ}
    (hy2 : ∀ r : Fin ℓ, 2 ≤ y r) (hy_mono : StrictMono y) :
    (minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))).degree <
      ((∑ r : Fin ℓ, (y r) ^ (r.1 + 1) : ℕ) : WithBot ℕ) := by
  let d : ℕ := ∑ r : Fin ℓ, (y r) ^ (r.1 + 1)
  let R := minorPoly ℓ y - Polynomial.X ^ d
  have hy0_pos : 0 < y ⟨0, hℓ⟩ := by have := hy2 ⟨0, hℓ⟩; omega
  have hy0_le_d : y ⟨0, hℓ⟩ ≤ d := by
    have h1 : y ⟨0, hℓ⟩ ≤ (y ⟨0, hℓ⟩) ^ 1 := (pow_one (y ⟨0, hℓ⟩)).symm.le
    have h2 : (y ⟨0, hℓ⟩) ^ ((⟨0, hℓ⟩ : Fin ℓ).1 + 1) ≤ d :=
      Finset.single_le_sum (f := fun r : Fin ℓ ↦ (y r) ^ (r.1 + 1))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hℓ⟩ : Fin ℓ))
    exact h1.trans h2
  change R.degree < (d : WithBot ℕ)
  by_cases hR0 : R = 0
  · rw [hR0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
  · rw [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt]
    have hnd : R.natDegree ≤ d - y ⟨0, hℓ⟩ :=
      minorPoly_sub_X_pow_natDegree_le hℓ (hy2 ⟨0, hℓ⟩) hy_mono
    omega

/-- **Lemma (`lem:minorsMonic`, monicity)**: For any strictly increasing sequence
$2 \le y_0 < \dots < y_{\ell-1}$, `minorPoly ℓ y` is monic. -/
theorem minorPoly_monic {ℓ : ℕ} {y : Fin ℓ → ℕ}
    (hy2 : ∀ r : Fin ℓ, 2 ≤ y r) (hy_mono : StrictMono y) :
    (minorPoly ℓ y).Monic := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [show minorPoly 0 y = 1 by rw [minorPoly_def, Matrix.det_isEmpty]]
    exact Polynomial.monic_one
  · rw [show minorPoly ℓ y = Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1)) +
      (minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))) by ring]
    exact Polynomial.monic_X_pow_add (minorPoly_sub_X_pow_degree_lt hℓ hy2 hy_mono)

/-- **Lemma (`lem:minorsMonic`, degree)**: For any strictly increasing sequence
$2 \le y_0 < \dots < y_{\ell-1}$, `minorPoly ℓ y` has `natDegree = ∑ r, (y r) ^ (r + 1)`. -/
theorem minorPoly_natDegree {ℓ : ℕ} {y : Fin ℓ → ℕ}
    (hy2 : ∀ r : Fin ℓ, 2 ≤ y r) (hy_mono : StrictMono y) :
    (minorPoly ℓ y).natDegree = ∑ r : Fin ℓ, (y r) ^ (r.1 + 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [show minorPoly 0 y = 1 by rw [minorPoly_def, Matrix.det_isEmpty]]
  · have hdeg : (minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))).degree <
        (Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1)) : ℤ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact minorPoly_sub_X_pow_degree_lt hℓ hy2 hy_mono
    rw [show minorPoly ℓ y = Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1)) +
      (minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))) by ring,
      Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]

/-- Combined monicity and degree statement for `minorPoly ℓ y` (`lem:minorsMonic`). -/
theorem minorPoly_monic_and_natDegree {ℓ : ℕ} {y : Fin ℓ → ℕ}
    (hy2 : ∀ r : Fin ℓ, 2 ≤ y r) (hy_mono : StrictMono y) :
    (minorPoly ℓ y).Monic ∧ (minorPoly ℓ y).natDegree = ∑ r : Fin ℓ, (y r) ^ (r.1 + 1) :=
  ⟨minorPoly_monic hy2 hy_mono, minorPoly_natDegree hy2 hy_mono⟩

/-- Combined tail-degree and $\ell^1$ coefficient-sum bound for `minorPoly ℓ y - X ^ d`. -/
theorem minorPoly_tail_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : Fin ℓ → ℕ}
    (hy0 : 2 ≤ y ⟨0, hℓ⟩) (hy_mono : StrictMono y) (s : Finset ℕ) :
    (minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))).natDegree ≤
        ∑ r : Fin ℓ, (y r) ^ (r.1 + 1) - y ⟨0, hℓ⟩ ∧
      ∑ k ∈ s,
          |(minorPoly ℓ y - Polynomial.X ^ (∑ r : Fin ℓ, (y r) ^ (r.1 + 1))).coeff k| ≤
        (2 : ℤ) ^ ℓ * ℓ.factorial - 1 :=
  ⟨minorPoly_sub_X_pow_natDegree_le hℓ hy0 hy_mono, minorPoly_sub_X_pow_abs_coeff_sum_le s⟩

/-- Over any `ZMod q`, the reduction of `minorPoly ℓ y` is monic. -/
theorem minorPoly_map_zmod_monic {ℓ q : ℕ} {y : Fin ℓ → ℕ}
    (hy2 : ∀ r : Fin ℓ, 2 ≤ y r) (hy_mono : StrictMono y) :
    ((minorPoly ℓ y).map (Int.castRingHom (ZMod q))).Monic :=
  (minorPoly_monic hy2 hy_mono).map (Int.castRingHom (ZMod q))

/-- For any prime `q`, the reduction of `minorPoly ℓ y` modulo `q` is nonzero. -/
theorem minorPoly_map_zmod_ne_zero {ℓ q : ℕ} (hq : Nat.Prime q) {y : Fin ℓ → ℕ}
    (hy2 : ∀ r : Fin ℓ, 2 ≤ y r) (hy_mono : StrictMono y) :
    (minorPoly ℓ y).map (Int.castRingHom (ZMod q)) ≠ 0 :=
  have : Fact q.Prime := ⟨hq⟩
  (minorPoly_map_zmod_monic hy2 hy_mono).ne_zero

/-- For any prime `q`, the reduction of `minorPoly ℓ y` modulo `q` has the same `natDegree`. -/
theorem minorPoly_map_zmod_natDegree {ℓ q : ℕ} (hq : Nat.Prime q) {y : Fin ℓ → ℕ}
    (hy2 : ∀ r : Fin ℓ, 2 ≤ y r) (hy_mono : StrictMono y) :
    ((minorPoly ℓ y).map (Int.castRingHom (ZMod q))).natDegree =
      ∑ r : Fin ℓ, (y r) ^ (r.1 + 1) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [(minorPoly_monic hy2 hy_mono).natDegree_map, minorPoly_natDegree hy2 hy_mono]

end MinorMonicAndBounds

/-! ### Finite Cutoff via Noetherianity (`lem:finitelyManyRowsSuffice`) -/

section FiniteCutoff

private lemma perm_sort_finset_to_strictMono {ℓ : ℕ} {α : Type*} [LinearOrder α]
    (r : Fin ℓ ↪ α) :
    ∃ (y : Fin ℓ → α) (σ : Equiv.Perm (Fin ℓ)), StrictMono y ∧ y = r ∘ σ := by
  let S : Finset α := Finset.univ.image r
  have hcard : S.card = ℓ := by
    rw [Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin]
  let eS : Fin ℓ ≃o S := S.orderIsoOfFin hcard
  let f : Fin ℓ → S := fun i ↦ ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ r.injective (congrArg Subtype.val hij), ?_⟩
    rintro ⟨x, hx⟩; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩
  let eRS : Fin ℓ ≃ S := Equiv.ofBijective f hf_bij
  let σ : Equiv.Perm (Fin ℓ) := eS.toEquiv.trans eRS.symm
  refine ⟨fun i ↦ (eS i).1, σ, fun _ _ hij ↦ eS.strictMono hij, ?_⟩
  ext i
  change (eS i).1 = (eRS (eRS.symm (eS i))).1
  rw [eRS.apply_symm_apply]

private lemma rank_lt_iff_span_rows_ne_top {K : Type*} [Field K] {m : Type*} {ℓ : ℕ}
    (A : Matrix m (Fin ℓ) K) :
    A.rank < ℓ ↔ Submodule.span K (Set.range A.row) ≠ ⊤ := by
  have hle : A.rank ≤ ℓ := by simpa [Fintype.card_fin] using A.rank_le_card_width
  have hcard : A.rank = ℓ ↔ Function.Injective A.mulVec := by
    simpa [Fintype.card_fin] using Matrix.rank_eq_card_iff_mulVec_injective A
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq, hcard]
  constructor
  · intro hninj htop
    apply hninj
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc; ext j
    have hj : Pi.single j (1 : K) ∈ Submodule.span K (Set.range A.row) := htop ▸ Submodule.mem_top
    have hdot : dotProduct (Pi.single j (1 : K)) c = 0 := by
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy ↦ ?_)
        (fun a _ _ hx ↦ ?_) hj
      · rintro _ ⟨r, rfl⟩; exact congrFun (LinearMap.mem_ker.mp hc) r
      · rw [add_dotProduct, hx, hy, add_zero]
      · rw [smul_dotProduct, hx, smul_zero]
    simpa using hdot
  · intro hntop hinj
    apply hntop; by_contra hW
    let W := Submodule.span K (Set.range A.row)
    have : Nontrivial ((Fin ℓ → K) ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr hW
    let b := Module.Free.chooseBasis K ((Fin ℓ → K) ⧸ W)
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : (Fin ℓ → K) ⧸ W, v₀ ≠ 0 := exists_ne 0
    obtain ⟨i₀, _⟩ : ∃ i, b.repr v₀ i ≠ 0 := by
      by_contra! hall
      exact hv₀ (b.repr.injective (Finsupp.ext fun i ↦ by simp [hall i]))
    let φ : (Fin ℓ → K) →ₗ[K] K := (b.coord i₀).comp W.mkQ
    let c : Fin ℓ → K := fun j ↦ φ (Pi.single j 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      obtain ⟨u₀, hu₀⟩ := W.mkQ_surjective (b i₀)
      have h1 : φ u₀ = 1 := by simp [φ, hu₀]
      have hu : u₀ = ∑ j : Fin ℓ, u₀ j • Pi.single j (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hu, map_sum] at h1
      simp [map_smul, show φ (Pi.single _ 1) = c _ from rfl, hc0] at h1
    have hmul : A.mulVec c = 0 := by
      ext r
      have hrow : A.row r = ∑ j : Fin ℓ, A r j • Pi.single j (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      have h0 : φ (A.row r) = 0 := by
        simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply]
        rw [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨r, rfl⟩), map_zero]
      calc (A.mulVec c) r = ∑ j, A r j • φ (Pi.single j 1) := rfl
        _ = φ (∑ j, A r j • Pi.single j (1 : K)) := by rw [map_sum]; simp [map_smul]
        _ = φ (A.row r) := by rw [← hrow]
        _ = 0 := h0
    exact hc_ne (hinj (hmul.trans (Matrix.mulVec_zero A).symm))

/-- Over any field $K$, $A_{\ell,\infty}(\theta)$ has rank $< \ell$ if and only if every
$\ell \times \ell$ minor $\Delta_y(\theta)$ vanishes (for strictly increasing
$y_0 < \dots < y_{\ell-1}$ with $y_r \ge 2$). -/
theorem infRankMatrix_rank_lt_iff_forall_minorPoly_eq_zero
    (ℓ : ℕ) {K : Type*} [Field K] (θ : K) :
    (infRankMatrix ℓ θ).rank < ℓ ↔
      ∀ y : Fin ℓ → ℕ, (∀ r : Fin ℓ, 2 ≤ y r) → StrictMono y →
        (minorPoly ℓ y).eval₂ (Int.castRingHom K) θ = 0 := by
  constructor
  · intro hrank y hy2 _
    rw [minorPoly_eval₂]
    let r : Fin ℓ → ℕ := fun i ↦ y i - 2
    have hsub : (infRankMatrix ℓ θ).submatrix r id = minorMatrix ℓ y θ := by
      ext i j; simp [r, Nat.sub_add_cancel (hy2 i)]
    by_contra hdet
    have hfull : (minorMatrix ℓ y θ).rank = Fintype.card (Fin ℓ) :=
      Matrix.rank_of_det_ne_zero hdet
    have hle : (minorMatrix ℓ y θ).rank ≤ (infRankMatrix ℓ θ).rank := by
      rw [← hsub]; exact Matrix.rank_submatrix_le (infRankMatrix ℓ θ) r id
    rw [Fintype.card_fin] at hfull; omega
  · intro hall; by_contra hnot
    have htop : Submodule.span K (Set.range (infRankMatrix ℓ θ).row) = ⊤ := by
      by_contra hntop
      exact hnot ((rank_lt_iff_span_rows_ne_top (infRankMatrix ℓ θ)).mpr hntop)
    obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' K (infRankMatrix ℓ θ).row
    have hfin_κ : Finite κ := ha_li.finite_of_isNoetherian
    have : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card κ = ℓ := by
      have h1 := linearIndependent_iff_card_eq_finrank_span.mp ha_li
      change Fintype.card κ =
        Module.finrank K (Submodule.span K (Set.range ((infRankMatrix ℓ θ).row ∘ a))) at h1
      rw [ha_span, htop, finrank_top, Module.finrank_fin_fun] at h1
      exact h1
    let e : Fin ℓ ≃ κ := (finCongr hcard.symm).trans (Fintype.equivFin κ).symm
    let rEmb : Fin ℓ ↪ ℕ := ⟨a ∘ e, ha_inj.comp e.injective⟩
    obtain ⟨r', σ, hr'_mono, hr'_eq⟩ := perm_sort_finset_to_strictMono rEmb
    let y : Fin ℓ → ℕ := fun i ↦ r' i + 2
    have hminor0 : (minorPoly ℓ y).eval₂ (Int.castRingHom K) θ = 0 :=
      hall y (fun i ↦ by dsimp [y]; omega) fun _ _ hij ↦ Nat.add_lt_add_right (hr'_mono hij) 2
    rw [minorPoly_eval₂] at hminor0
    have hsub_eq : minorMatrix ℓ y θ = (infRankMatrix ℓ θ).submatrix r' id := by
      ext i j; simp [y]
    have hsub_r : ((infRankMatrix ℓ θ).submatrix rEmb id).det ≠ 0 := by
      have hli_sub : LinearIndependent K ((infRankMatrix ℓ θ).submatrix rEmb id).row := by
        change LinearIndependent K ((infRankMatrix ℓ θ).row ∘ a ∘ e)
        exact ha_li.comp e e.injective
      obtain ⟨c, hc⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli_sub
      let τ : Equiv.Perm (Fin ℓ) :=
        Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
      have hsub_c : ((infRankMatrix ℓ θ).submatrix rEmb id).submatrix id c =
          ((infRankMatrix ℓ θ).submatrix rEmb id).submatrix id τ := rfl
      rw [hsub_c, Matrix.det_permute' τ] at hc
      exact (mul_ne_zero_iff.mp (by simpa [Units.smul_def, zsmul_eq_mul] using hc)).2
    have hdet_eq : (minorMatrix ℓ y θ).det =
        (Equiv.Perm.sign σ : K) * ((infRankMatrix ℓ θ).submatrix rEmb id).det := by
      rw [hsub_eq, hr'_eq]
      change (((infRankMatrix ℓ θ).submatrix rEmb id).submatrix σ id).det = _
      rw [Matrix.det_permute σ]
    rw [hminor0] at hdet_eq
    have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact hsub_r ((mul_eq_zero.mp hdet_eq.symm).resolve_left hsign_ne)

/-- Over any field $K$, `rankMatrix ℓ M θ` has rank $< \ell$ if and only if every $\ell \times \ell$
minor $\Delta_y(\theta)$ with $2 \le y_0 < \dots < y_{\ell-1} \le M$ vanishes. -/
theorem rankMatrix_rank_lt_iff_forall_minorPoly_eq_zero
    (ℓ M : ℕ) {K : Type*} [Field K] (θ : K) :
    (rankMatrix ℓ M θ).rank < ℓ ↔
      ∀ y : Fin ℓ → ℕ, (∀ r : Fin ℓ, 2 ≤ y r) → (∀ r : Fin ℓ, y r ≤ M) → StrictMono y →
        (minorPoly ℓ y).eval₂ (Int.castRingHom K) θ = 0 := by
  constructor
  · intro hrank y hy2 hyM _
    rw [minorPoly_eval₂]
    let r : Fin ℓ → Fin (M - 1) := fun i ↦ ⟨y i - 2, by have := hy2 i; have := hyM i; omega⟩
    have hsub : (rankMatrix ℓ M θ).submatrix r id = minorMatrix ℓ y θ := by
      rw [rankMatrix_submatrix_eq_minorMatrix]; congr 1; ext i; exact Nat.sub_add_cancel (hy2 i)
    by_contra hdet
    have hfull : (minorMatrix ℓ y θ).rank = Fintype.card (Fin ℓ) :=
      Matrix.rank_of_det_ne_zero hdet
    have hle : (minorMatrix ℓ y θ).rank ≤ (rankMatrix ℓ M θ).rank := by
      rw [← hsub]; exact Matrix.rank_submatrix_le (rankMatrix ℓ M θ) r id
    rw [Fintype.card_fin] at hfull; omega
  · intro hall
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · exfalso
      have h0 : (minorPoly 0 Fin.elim0).eval₂ (Int.castRingHom K) θ = 0 :=
        hall Fin.elim0 (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r) (fun r ↦ Fin.elim0 r)
      rw [minorPoly_eval₂] at h0; simp at h0
    · obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
      have hlt : (rankMatrix (ℓ' + 1) M θ).rank < ℓ' + 1 ↔
          (rankMatrix (ℓ' + 1) M θ).rank ≤ ℓ' := by omega
      rw [hlt, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
      intro r c
      obtain ⟨r', σ, hr'_mono, hr'_eq⟩ := perm_sort_finset_to_strictMono r
      let y : Fin (ℓ' + 1) → ℕ := fun i ↦ (r' i).1 + 2
      have hminor0 : (minorPoly (ℓ' + 1) y).eval₂ (Int.castRingHom K) θ = 0 :=
        hall y (fun i ↦ by dsimp [y]; omega) (fun i ↦ by have := (r' i).2; dsimp [y]; omega)
          (fun _ _ hij ↦ Nat.add_lt_add_right (hr'_mono hij) 2)
      rw [minorPoly_eval₂] at hminor0
      have hsub_eq : (rankMatrix (ℓ' + 1) M θ).submatrix r' id = minorMatrix (ℓ' + 1) y θ :=
        rankMatrix_submatrix_eq_minorMatrix θ r'
      let τ : Equiv.Perm (Fin (ℓ' + 1)) :=
        Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
      have h1 : ((rankMatrix (ℓ' + 1) M θ).submatrix r c).det =
          (Equiv.Perm.sign τ : K) * ((rankMatrix (ℓ' + 1) M θ).submatrix r id).det := by
        change (((rankMatrix (ℓ' + 1) M θ).submatrix r id).submatrix id τ).det = _
        rw [Matrix.det_permute' τ]
      have h2 : ((rankMatrix (ℓ' + 1) M θ).submatrix r' id).det =
          (Equiv.Perm.sign σ : K) * ((rankMatrix (ℓ' + 1) M θ).submatrix r id).det := by
        rw [hr'_eq]
        change (((rankMatrix (ℓ' + 1) M θ).submatrix r id).submatrix σ id).det = _
        rw [Matrix.det_permute σ]
      rw [hsub_eq, hminor0] at h2
      have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hdet0 : ((rankMatrix (ℓ' + 1) M θ).submatrix r id).det = 0 :=
        (mul_eq_zero.mp h2.symm).resolve_left hsign_ne
      rw [h1, hdet0, mul_zero]

/-- **Lemma (`lem:finitelyManyRowsSuffice`, generating minors)**: For every $\ell \ge 1$, there
exists a cutoff $M \ge \ell + 1$ and a nonempty finite family of strictly increasing row maps
$y_1, \dots, y_t : \mathrm{Fin}\,\ell \to \{2, \dots, M\}$ whose minors generate the ideal in
$\mathbb{Q}[X]$ of all $\ell \times \ell$ minors of $A_{\ell,\infty}(X)$. -/
theorem exists_cutoff_generating_minors (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ (M t : ℕ) (ys : Fin t → (Fin ℓ → ℕ)),
      ℓ + 1 ≤ M ∧ 0 < t ∧
      (∀ i r, 2 ≤ ys i r ∧ ys i r ≤ M) ∧
      (∀ i, StrictMono (ys i)) ∧
      (∀ y : Fin ℓ → ℕ, (∀ r, 2 ≤ y r) → StrictMono y →
        (minorPoly ℓ y).map (Int.castRingHom ℚ) ∈
          Ideal.span (Set.range fun i : Fin t ↦
            (minorPoly ℓ (ys i)).map (Int.castRingHom ℚ))) := by
  classical
  let S : Set ℚ[X] :=
    {f | ∃ y : Fin ℓ → ℕ, (∀ r, 2 ≤ y r) ∧ StrictMono y ∧
      f = (minorPoly ℓ y).map (Int.castRingHom ℚ)}
  let I : Ideal ℚ[X] := Ideal.span S
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian I
  have hmem : ∀ f : ℚ[X],
      ∃ T_f : Finset ℚ[X], f ∈ F → (T_f : Set ℚ[X]) ⊆ S ∧ f ∈ Ideal.span (T_f : Set ℚ[X]) := by
    intro f
    by_cases hf : f ∈ F
    · have hfI : f ∈ I := by rw [← hF]; exact Ideal.subset_span hf
      obtain ⟨T_f, hsub, hmem'⟩ := Submodule.mem_span_finite_of_mem_span hfI
      exact ⟨T_f, fun _ ↦ ⟨hsub, hmem'⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hf⟩
  choose Tf hTf using hmem
  let y₀ : Fin ℓ → ℕ := fun r ↦ r.1 + 2
  have hy₀2 : ∀ r : Fin ℓ, 2 ≤ y₀ r := fun r ↦ by dsimp [y₀]; omega
  have hy₀_mono : StrictMono y₀ := fun _ _ hij ↦ Nat.add_lt_add_right hij 2
  let f₀ : ℚ[X] := (minorPoly ℓ y₀).map (Int.castRingHom ℚ)
  let T : Finset ℚ[X] := insert f₀ (F.biUnion Tf)
  have hT_sub : (T : Set ℚ[X]) ⊆ S := by
    intro g hg
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hg) with rfl | hg'
    · exact ⟨y₀, hy₀2, hy₀_mono, rfl⟩
    · obtain ⟨f, hfF, hgf⟩ := Finset.mem_biUnion.mp hg'
      exact (hTf f hfF).1 hgf
  have hT_span : Ideal.span (T : Set ℚ[X]) = I := by
    refine le_antisymm (Ideal.span_le.mpr fun g hg ↦ Ideal.subset_span (hT_sub hg)) ?_
    rw [← hF, Ideal.span_le]
    intro f hfF
    refine Ideal.span_mono ?_ (show f ∈ Submodule.span ℚ[X] (Tf f : Set ℚ[X]) from (hTf f hfF).2)
    intro g hg
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨f, hfF, hg⟩))
  let t : ℕ := T.card
  let eT : Fin t ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  have hpick : ∀ i : Fin t, ∃ y : Fin ℓ → ℕ,
      (∀ r, 2 ≤ y r) ∧ StrictMono y ∧ (eT i).1 = (minorPoly ℓ y).map (Int.castRingHom ℚ) :=
    fun i ↦ hT_sub (eT i).2
  choose ys hys2 hys_mono hys_eq using hpick
  let M : ℕ := max (ℓ + 1) (Finset.univ.sup fun i : Fin t ↦ ys i ⟨ℓ - 1, by omega⟩)
  refine ⟨M, t, ys, le_max_left _ _, Finset.card_pos.mpr ⟨f₀, Finset.mem_insert_self _ _⟩, ?_,
    hys_mono, ?_⟩
  · intro i r
    refine ⟨hys2 i r, ?_⟩
    have hr_le : r ≤ ⟨ℓ - 1, by omega⟩ := Fin.le_def.mpr (by dsimp; omega)
    have h1 := (hys_mono i).monotone hr_le
    have h2 : ys i ⟨ℓ - 1, by omega⟩ ≤
        Finset.univ.sup fun j : Fin t ↦ ys j ⟨ℓ - 1, by omega⟩ :=
      Finset.le_sup (f := fun j : Fin t ↦ ys j ⟨ℓ - 1, by omega⟩) (Finset.mem_univ i)
    exact h1.trans (h2.trans (le_max_right _ _))
  · intro y hy2 hy_mono
    have hrange : (Set.range fun i : Fin t ↦ (minorPoly ℓ (ys i)).map (Int.castRingHom ℚ)) =
        (T : Set ℚ[X]) := by
      ext g
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩; rw [← hys_eq i]; exact (eT i).2
      · intro hg; refine ⟨eT.symm ⟨g, hg⟩, ?_⟩; rw [← hys_eq (eT.symm ⟨g, hg⟩)]; simp
    rw [hrange, hT_span]
    exact Ideal.subset_span ⟨y, hy2, hy_mono, rfl⟩

/-- If a finite family of minors inside $\{2, \dots, M\}$ generates the $\mathbb{Q}[X]$-ideal of all
$\ell \times \ell$ minors of $A_{\ell,\infty}(X)$, then over any characteristic-zero field $K$ and
$\theta \in K$, `rankMatrix ℓ M θ` has rank $< \ell$ iff `infRankMatrix ℓ θ` has rank $< \ell$. -/
theorem rankMatrix_lt_iff_infRankMatrix_lt_of_generating_minors
    {ℓ M t : ℕ} {ys : Fin t → (Fin ℓ → ℕ)}
    (hys2 : ∀ i r, 2 ≤ ys i r) (hysM : ∀ i r, ys i r ≤ M) (hys_mono : ∀ i, StrictMono (ys i))
    (hys_gen : ∀ y : Fin ℓ → ℕ, (∀ r, 2 ≤ y r) → StrictMono y →
      (minorPoly ℓ y).map (Int.castRingHom ℚ) ∈
        Ideal.span (Set.range fun i : Fin t ↦
          (minorPoly ℓ (ys i)).map (Int.castRingHom ℚ)))
    {K : Type*} [Field K] [CharZero K] (θ : K) :
    (rankMatrix ℓ M θ).rank < ℓ ↔ (infRankMatrix ℓ θ).rank < ℓ := by
  rw [rankMatrix_rank_lt_iff_forall_minorPoly_eq_zero,
    infRankMatrix_rank_lt_iff_forall_minorPoly_eq_zero]
  constructor
  · intro hM y hy2 hy_mono
    let ev : ℚ[X] →+* K := Polynomial.eval₂RingHom (algebraMap ℚ K) θ
    have hev_map : ∀ p : ℤ[X],
        ev (p.map (Int.castRingHom ℚ)) = p.eval₂ (Int.castRingHom K) θ := fun p ↦ by
      dsimp only [ev]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map,
        show (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K by
          apply RingHom.ext; intro n; simp]
    rw [← hev_map]
    refine Submodule.span_induction ?_ (map_zero ev) (fun _ _ _ _ ha hb ↦ ?_)
      (fun a _ _ hb ↦ ?_) (hys_gen y hy2 hy_mono)
    · rintro _ ⟨i, rfl⟩; rw [hev_map]; exact hM (ys i) (hys2 i) (hysM i) (hys_mono i)
    · rw [map_add, ha, hb, add_zero]
    · rw [smul_eq_mul, map_mul, hb, mul_zero]
  · intro hinf y hy2 _ hy_mono; exact hinf y hy2 hy_mono

/-- **Lemma (`lem:finitelyManyRowsSuffice`)**: For each $\ell \ge 1$, there exists a finite cutoff
$M \ge \ell + 1$ such that over any field $K$ of characteristic zero and $\theta \in K$,
$\mathrm{rank}(A_{\ell,M}(\theta)) < \ell$ iff $\mathrm{rank}(A_{\ell,\infty}(\theta)) < \ell$. -/
theorem exists_cutoff_rankMatrix_lt_iff_infRankMatrix_lt (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ M : ℕ, ℓ + 1 ≤ M ∧
      ∀ {K : Type*} [Field K] [CharZero K] (θ : K),
        (rankMatrix ℓ M θ).rank < ℓ ↔ (infRankMatrix ℓ θ).rank < ℓ := by
  obtain ⟨M, t, ys, hM, _, hys_b, hys_mono, hys_gen⟩ := exists_cutoff_generating_minors ℓ hℓ
  exact ⟨M, hM, fun {K} _ _ θ ↦ rankMatrix_lt_iff_infRankMatrix_lt_of_generating_minors
    (fun i r ↦ (hys_b i r).1) (fun i r ↦ (hys_b i r).2) hys_mono hys_gen θ⟩

/-- **Lemma (`lem:fintiteDefRankImpliesUnity`)** / **Theorem (`thm:qualitativeRankDeficiency`)**:
For each $\ell \ge 1$, there exists $M \ge \ell + 1$ such that if $\theta \in \overline{\mathbb{Q}}$
satisfies $\mathrm{rank}(A_{\ell,M}(\theta)) < \ell$, then $\theta = 0$ or $\theta$ is a root
of unity. -/
theorem exists_cutoff_rankMatrix_lt_implies_zero_or_isRootOfUnity (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ M : ℕ, ℓ + 1 ≤ M ∧
      ∀ θ : AlgebraicClosure ℚ, (rankMatrix ℓ M θ).rank < ℓ →
        θ = 0 ∨ ∃ s : ℕ, 0 < s ∧ θ ^ s = 1 := by
  obtain ⟨M, hM, hiff⟩ := exists_cutoff_rankMatrix_lt_iff_infRankMatrix_lt ℓ hℓ
  refine ⟨M, hM, fun θ hrank ↦ ?_⟩
  by_cases hθ0 : θ = 0
  · exact Or.inl hθ0
  · exact Or.inr (infRankMatrix_lt_implies_isRootOfUnity hθ0 ((hiff θ).mp hrank))

end FiniteCutoff

/-! ### Cyclotomic Bézout Identity, Good/Exceptional Characteristics, and Qualitative Proposition -/

section PassageToFiniteChar

/-- Construct the monic GCD $D \in \mathbb{Z}[X]$ of the generating minors, its cyclotomic
factorization via `Polynomial.IsKronecker`, and the Bézout identity
$\sum_i \Delta_i(X) V_i(X) = B D(X)$ with $B > 0$ (`\eqref{eq:charZeroFundamental}`). -/
theorem exists_minor_cyclotomic_bezout (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ (M t : ℕ) (ys : Fin t → (Fin ℓ → ℕ)) (V : Fin t → ℤ[X])
      (B r : ℕ) (E : Finset ℕ) (b : ℕ → ℕ) (D : ℤ[X]),
      ℓ + 1 ≤ M ∧ 0 < t ∧ 0 < B ∧
      (∀ i r', 2 ≤ ys i r' ∧ ys i r' ≤ M) ∧
      (∀ i, StrictMono (ys i)) ∧
      D.Monic ∧
      0 ∉ E ∧ (∀ m ∈ E, 0 < b m) ∧
      D = Polynomial.X ^ r * ∏ m ∈ E, Polynomial.cyclotomic m ℤ ^ b m ∧
      (∑ i : Fin t, minorPoly ℓ (ys i) * V i) = Polynomial.C (B : ℤ) * D := by
  classical
  obtain ⟨M, t, ys, hM, ht_pos, hys_b, hys_mono, hys_gen⟩ := exists_cutoff_generating_minors ℓ hℓ
  let Δ : Fin t → ℤ[X] := fun i ↦ minorPoly ℓ (ys i)
  let Δℚ : Fin t → ℚ[X] := fun i ↦ (Δ i).map (Int.castRingHom ℚ)
  have hΔ_monic : ∀ i : Fin t, (Δ i).Monic :=
    fun i ↦ minorPoly_monic (fun r' ↦ (hys_b i r').1) (hys_mono i)
  have hΔℚ_monic : ∀ i : Fin t, (Δℚ i).Monic := fun i ↦ (hΔ_monic i).map (Int.castRingHom ℚ)
  let i₀ : Fin t := ⟨0, ht_pos⟩
  let Dℚ_raw : ℚ[X] := Finset.univ.gcd Δℚ
  have hDℚ_raw_ne : Dℚ_raw ≠ 0 := by
    rw [Finset.gcd_ne_zero_iff]; exact ⟨i₀, Finset.mem_univ i₀, (hΔℚ_monic i₀).ne_zero⟩
  let Dℚ : ℚ[X] := Dℚ_raw * Polynomial.C (Dℚ_raw.leadingCoeff⁻¹)
  have hDℚ_monic : Dℚ.Monic := Polynomial.monic_mul_leadingCoeff_inv hDℚ_raw_ne
  have hDℚ_dvd : ∀ i : Fin t, Dℚ ∣ Δℚ i := fun i ↦ by
    have hd : Dℚ_raw ∣ Δℚ i := Finset.gcd_dvd (Finset.mem_univ i)
    have hu : IsUnit (Polynomial.C Dℚ_raw.leadingCoeff⁻¹) :=
      Polynomial.isUnit_C.mpr
        (Ne.isUnit (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hDℚ_raw_ne)))
    exact hu.mul_right_dvd.mpr hd
  obtain ⟨D, hD⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R := ℤ) ℚ (hΔ_monic i₀) (hDℚ_dvd i₀)
  rw [hDℚ_monic.leadingCoeff, Polynomial.C_1, mul_one] at hD
  have hD_map : D.map (Int.castRingHom ℚ) = Dℚ := by
    simpa only [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl] using hD
  have hD_monic : D.Monic := by
    apply Polynomial.monic_of_injective (f := Int.castRingHom ℚ) Int.cast_injective
    rw [hD_map]
    exact hDℚ_monic
  have hD_kron : PaperLib.Polynomial.IsKronecker D := by
    rw [PaperLib.Polynomial.isKronecker_def]
    refine ⟨hD_monic, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hz_rat_int : IsIntegral ℚ z := IsIntegral.tower_top ⟨D, hD_monic, hz⟩
      let p : ℚ[X] := minpoly ℚ z
      have hp_irr : Irreducible p := minpoly.irreducible hz_rat_int
      have hp_monic : p.Monic := minpoly.monic hz_rat_int
      have hp_deg : 0 < p.natDegree := minpoly.natDegree_pos hz_rat_int
      have hp_dvd_D : p ∣ Dℚ := by
        rw [← hD_map]; refine minpoly.dvd ℚ z ?_
        rw [Polynomial.aeval_def, Polynomial.eval₂_map,
          show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ by
            apply RingHom.ext; intro n; simp,
          ← Polynomial.aeval_def]
        exact hz
      have hp_dvd_Δℚ : ∀ i : Fin t, p ∣ Δℚ i := fun i ↦ hp_dvd_D.trans (hDℚ_dvd i)
      have hp_map_deg : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ _).injective,
          Polynomial.degree_eq_natDegree hp_irr.ne_zero]
        exact_mod_cast hp_deg.ne'
      obtain ⟨θ, hθ_eval⟩ := Polynomial.Splits.exists_eval_eq_zero
        (IsAlgClosed.splits (p.map (algebraMap ℚ (AlgebraicClosure ℚ)))) hp_map_deg
      have hθ_aeval : p.aeval θ = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact hθ_eval
      have hθ0 : θ ≠ 0 := by
        intro h0; rw [h0] at hθ_aeval
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hθ_aeval
        have hcoeff0 : p.coeff 0 = 0 :=
          (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by simpa using hθ_aeval)
        obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hcoeff0
        rcases hp_irr.isUnit_or_isUnit hq with ⟨u, hu⟩ | hq_unit
        · have hmul1 : (u : ℚ[X]) * (u⁻¹ : ℚ[X]ˣ) = 1 := Units.mul_inv u
          rw [hu] at hmul1
          have h0 := congrArg (Polynomial.eval 0) hmul1
          simp at h0
        · have hz_aeval : (Polynomial.X * q).aeval z = 0 := by
            rw [← hq]; exact minpoly.aeval ℚ z
          rw [map_mul, Polynomial.aeval_X, mul_eq_zero] at hz_aeval
          rcases hz_aeval with h | h
          · exact hz0 h
          · exact (hq_unit.map (Polynomial.aeval z)).ne_zero h
      have hΔ_θ : ∀ i : Fin t, (Δ i).eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) θ = 0 := by
        intro i; obtain ⟨q, hq⟩ := hp_dvd_Δℚ i
        have h1 : (Δℚ i).aeval θ = 0 := by rw [hq, map_mul, hθ_aeval, zero_mul]
        dsimp only [Δℚ] at h1
        rw [Polynomial.aeval_def, Polynomial.eval₂_map,
          show (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
            Int.castRingHom (AlgebraicClosure ℚ) by apply RingHom.ext; intro n; simp] at h1
        exact h1
      have hrank_M : (rankMatrix ℓ M θ).rank < ℓ := by
        rw [rankMatrix_rank_lt_iff_forall_minorPoly_eq_zero]
        intro y hy2 hyM hy_mono
        let ev : ℚ[X] →+* AlgebraicClosure ℚ :=
          Polynomial.eval₂RingHom (algebraMap ℚ (AlgebraicClosure ℚ)) θ
        have hev_map : ∀ f : ℤ[X],
            ev (f.map (Int.castRingHom ℚ)) = f.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) θ :=
          fun f ↦ by
            dsimp only [ev]
            rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map,
              show (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
                Int.castRingHom (AlgebraicClosure ℚ) by apply RingHom.ext; intro n; simp]
        rw [← hev_map]
        refine Submodule.span_induction ?_ (map_zero ev) (fun _ _ _ _ ha hb ↦ ?_)
          (fun a _ _ hb ↦ ?_) (hys_gen y hy2 hy_mono)
        · rintro _ ⟨i, rfl⟩; rw [hev_map]; exact hΔ_θ i
        · rw [map_add, ha, hb, add_zero]
        · rw [smul_eq_mul, map_mul, hb, mul_zero]
      have hrank_inf : (infRankMatrix ℓ θ).rank < ℓ :=
        (rankMatrix_lt_iff_infRankMatrix_lt_of_generating_minors
          (fun i r' ↦ (hys_b i r').1) (fun i r' ↦ (hys_b i r').2) hys_mono hys_gen θ).mp hrank_M
      obtain ⟨s, hs_pos, hθs⟩ := infRankMatrix_lt_implies_isRootOfUnity hθ0 hrank_inf
      have hp_dvd_Xs : p ∣ (Polynomial.X ^ s - 1 : ℚ[X]) := by
        rw [minpoly.eq_of_irreducible_of_monic hp_irr hθ_aeval hp_monic]
        exact minpoly.dvd ℚ θ (by simp [hθs])
      obtain ⟨q, hq⟩ := hp_dvd_Xs
      have hzs : z ^ s = 1 := by
        have h1 : (Polynomial.X ^ s - 1 : ℚ[X]).aeval z = 0 := by
          rw [hq, map_mul, minpoly.aeval ℚ z, zero_mul]
        simpa [sub_eq_zero] using h1
      have hnorm : ‖z‖ ^ s = 1 := by rw [← norm_pow, hzs, norm_one]
      by_contra! hgt
      have hlt : (1 : ℝ) < ‖z‖ ^ s := one_lt_pow₀ hgt hs_pos.ne'
      linarith
  obtain ⟨r, E, b, hE0, hb_pos, hD_fac⟩ := hD_kron.exists_eq_X_pow_mul_prod_cyclotomic
  obtain ⟨U', hU'⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset (Fin t)) Δℚ
  let U : Fin t → ℚ[X] := fun i ↦ U' i * Polynomial.C (Dℚ_raw.leadingCoeff⁻¹)
  have hBez_rat : (∑ i : Fin t, Δℚ i * U i) = Dℚ := by
    calc (∑ i : Fin t, Δℚ i * U i)
        = (∑ i : Fin t, Δℚ i * U' i) * Polynomial.C (Dℚ_raw.leadingCoeff⁻¹) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = Dℚ := by rw [← hU']
  let B : ℕ := ∏ i : Fin t, ∏ k ∈ (U i).support, ((U i).coeff k).den
  have hB_pos : 0 < B := Finset.prod_pos fun i _ ↦ Finset.prod_pos fun k _ ↦ ((U i).coeff k).pos
  have hB_dvd : ∀ i : Fin t, ∀ k : ℕ, ((U i).coeff k).den ∣ B := fun i k ↦ by
    by_cases hk : k ∈ (U i).support
    · exact dvd_trans (Finset.dvd_prod_of_mem (fun k ↦ ((U i).coeff k).den) hk)
        (Finset.dvd_prod_of_mem (fun j ↦ ∏ m ∈ (U j).support, ((U j).coeff m).den)
          (Finset.mem_univ i))
    · rw [Polynomial.notMem_support_iff.mp hk, Rat.den_zero]; exact one_dvd B
  have hV_coeff : ∀ i : Fin t, ∀ k : ℕ, ∃ z : ℤ, (z : ℚ) = (B : ℚ) * (U i).coeff k := by
    intro i k; obtain ⟨m, hm⟩ := hB_dvd i k; let q := (U i).coeff k
    refine ⟨q.num * (m : ℤ), ?_⟩
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    calc ((q.num * (m : ℤ) : ℤ) : ℚ)
        = (q.num : ℚ) * (m : ℚ) := by push_cast; rfl
      _ = ((q.num : ℚ) / (q.den : ℚ)) * ((q.den : ℚ) * (m : ℚ)) := by field_simp [hden_ne]
      _ = q * ((q.den * m : ℕ) : ℚ) := by rw [← hq]; push_cast; rfl
      _ = (B : ℚ) * q := by rw [← hm, mul_comm]
  choose vCoeff hvCoeff using hV_coeff
  let V : Fin t → ℤ[X] := fun i ↦ ∑ k ∈ (U i).support, Polynomial.monomial k (vCoeff i k)
  have hV_map : ∀ i : Fin t, (V i).map (Int.castRingHom ℚ) = Polynomial.C (B : ℚ) * U i := by
    intro i; ext k
    simp only [V, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial_apply, Polynomial.coeff_C_mul]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · simpa [Int.coe_castRingHom] using hvCoeff i k
    · simp [Polynomial.notMem_support_iff.mp hk]
  have hBez_int : (∑ i : Fin t, Δ i * V i) = Polynomial.C (B : ℤ) * D := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    rw [show (Int.castRingHom ℚ) (B : ℤ) = (B : ℚ) by simp]
    calc (∑ i : Fin t, (Δ i).map (Int.castRingHom ℚ) * (V i).map (Int.castRingHom ℚ))
        = ∑ i : Fin t, Δℚ i * (Polynomial.C (B : ℚ) * U i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hV_map i]
      _ = Polynomial.C (B : ℚ) * ∑ i : Fin t, Δℚ i * U i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = Polynomial.C (B : ℚ) * D.map (Int.castRingHom ℚ) := by rw [hBez_rat, hD_map]
  exact ⟨M, t, ys, V, B, r, E, b, D, hM, ht_pos, hB_pos, hys_b, hys_mono,
    hD_monic, hE0, hb_pos, hD_fac, hBez_int⟩

/-- **Lemma (`lem:goodCharacteristics`, cyclotomic root step)**: If
$D = X^r \prod_{m \in E} \Phi_m^{b(m)}$ vanishes at $\zeta \in K^\times$, then $\zeta^m = 1$
for some $m \in E$. -/
theorem goodCharacteristics_of_root_divisor {K : Type*} [Field K] {r : ℕ} {E : Finset ℕ}
    {b : ℕ → ℕ} {D : ℤ[X]}
    (hD_fac : D = Polynomial.X ^ r * ∏ m ∈ E, Polynomial.cyclotomic m ℤ ^ b m)
    {ζ : K} (hζ0 : ζ ≠ 0) (hD_root : D.eval₂ (Int.castRingHom K) ζ = 0) :
    ∃ m ∈ E, ζ ^ m = 1 := by
  let ev := Polynomial.eval₂RingHom (Int.castRingHom K) ζ
  have hev_root : ev D = 0 := hD_root
  rw [hD_fac, map_mul, map_pow, map_prod, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    at hev_root
  have hprod0 : (∏ m ∈ E, ev (Polynomial.cyclotomic m ℤ ^ b m)) = 0 :=
    (mul_eq_zero.mp hev_root).resolve_left (pow_ne_zero r hζ0)
  obtain ⟨m, hmE, hm0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  rw [map_pow] at hm0
  have hcyc0 : ev (Polynomial.cyclotomic m ℤ) = 0 := eq_zero_of_pow_eq_zero hm0
  obtain ⟨Q, hQ⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ
  have hXs : ev (Polynomial.X ^ m - 1 : ℤ[X]) = 0 := by rw [hQ, map_mul, hcyc0, zero_mul]
  rw [map_sub, map_pow, map_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hXs
  exact ⟨m, hmE, sub_eq_zero.mp hXs⟩

/-- **Lemma (`lem:goodCharacteristics`)**: If $q \nmid B$ is prime and
$\zeta \in \overline{\mathbb{F}}_q^\times$ is a common root of the generating minors modulo $q$,
then $\zeta^m = 1$ for some $m \in E$. -/
theorem goodCharacteristics {ℓ t B r : ℕ} {ys : Fin t → (Fin ℓ → ℕ)} {V : Fin t → ℤ[X]}
    {E : Finset ℕ} {b : ℕ → ℕ} {D : ℤ[X]}
    (hBez : (∑ i : Fin t, minorPoly ℓ (ys i) * V i) = Polynomial.C (B : ℤ) * D)
    (hD_fac : D = Polynomial.X ^ r * ∏ m ∈ E, Polynomial.cyclotomic m ℤ ^ b m)
    {q : ℕ} [Fact (Nat.Prime q)] (hqB : ¬ q ∣ B)
    {ζ : AlgebraicClosure (ZMod q)} (hζ0 : ζ ≠ 0)
    (hroots : ∀ i : Fin t,
      (minorPoly ℓ (ys i)).eval₂ (Int.castRingHom (AlgebraicClosure (ZMod q))) ζ = 0) :
    ∃ m ∈ E, ζ ^ m = 1 := by
  let ev := Polynomial.eval₂RingHom (Int.castRingHom (AlgebraicClosure (ZMod q))) ζ
  have h_eval := congrArg ev hBez
  rw [map_sum] at h_eval
  have hlhs : (∑ i : Fin t, ev (minorPoly ℓ (ys i) * V i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul]
    change (minorPoly ℓ (ys i)).eval₂ (Int.castRingHom (AlgebraicClosure (ZMod q))) ζ *
      ev (V i) = 0
    rw [hroots i, zero_mul]
  rw [hlhs, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at h_eval
  have hB_ne : ((B : ℤ) : AlgebraicClosure (ZMod q)) ≠ 0 := by
    have hB_nat : (B : AlgebraicClosure (ZMod q)) ≠ 0 := fun h0 ↦
      hqB ((CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod q)) q B).mp h0)
    simpa using hB_nat
  have hD_root : D.eval₂ (Int.castRingHom (AlgebraicClosure (ZMod q))) ζ = 0 :=
    (mul_eq_zero.mp h_eval.symm).resolve_left hB_ne
  exact goodCharacteristics_of_root_divisor hD_fac hζ0 hD_root

/-- **Lemma (`lem:exceptionalCharacteristics`)**: There exists a positive integer $c$ depending only
on $\ell$ (and the generating minors / $B$) such that for every prime $q \mid B$ and every common
root $\zeta \in \overline{\mathbb{F}}_q^\times$ of the reduced generating minors, $\zeta^c = 1$. -/
theorem exceptionalCharacteristics {ℓ t : ℕ} (ht : 0 < t)
    {ys : Fin t → (Fin ℓ → ℕ)}
    (hys2 : ∀ i r, 2 ≤ ys i r) (hys_mono : ∀ i, StrictMono (ys i))
    {B : ℕ} (hB : 0 < B) :
    ∃ c : ℕ, 0 < c ∧
      ∀ (q : ℕ) [Fact (Nat.Prime q)], q ∣ B →
        ∀ ζ : AlgebraicClosure (ZMod q), ζ ≠ 0 →
          (∀ i : Fin t, (minorPoly ℓ (ys i)).eval₂
            (Int.castRingHom (AlgebraicClosure (ZMod q))) ζ = 0) →
          ζ ^ c = 1 := by
  let i₀ : Fin t := ⟨0, ht⟩
  let d₀ : ℕ := (minorPoly ℓ (ys i₀)).natDegree
  let c : ℕ := B.primeFactors.lcm fun q ↦ (Finset.Icc 1 d₀).lcm fun r ↦ q ^ r - 1
  have hc_pos : 0 < c := by
    refine Nat.pos_of_ne_zero ?_
    rw [Finset.lcm_ne_zero_iff]
    intro q hq
    rw [Finset.lcm_ne_zero_iff]
    intro r hr
    have hq_prime : Nat.Prime q := (Nat.mem_primeFactors.mp hq).1
    have hr_pos : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hpow : 2 ≤ q ^ r :=
      hq_prime.two_le.trans ((pow_one q).symm.le.trans (Nat.pow_le_pow_right hq_prime.pos hr_pos))
    omega
  refine ⟨c, hc_pos, fun q _ hqB ζ hζ0 hroots ↦ ?_⟩
  have hq : Nat.Prime q := Fact.out
  let Δq : Fin t → (ZMod q)[X] := fun i ↦ (minorPoly ℓ (ys i)).map (Int.castRingHom (ZMod q))
  have hΔq_ne : ∀ i : Fin t, Δq i ≠ 0 :=
    fun i ↦ minorPoly_map_zmod_ne_zero hq (hys2 i) (hys_mono i)
  let Gq : (ZMod q)[X] := Finset.univ.gcd Δq
  have hGq_ne : Gq ≠ 0 := by
    rw [Finset.gcd_ne_zero_iff]; exact ⟨i₀, Finset.mem_univ i₀, hΔq_ne i₀⟩
  have hGq_deg : Gq.natDegree ≤ d₀ := by
    have h1 := Polynomial.natDegree_le_of_dvd (Finset.gcd_dvd (Finset.mem_univ i₀)) (hΔq_ne i₀)
    have h2 : (Δq i₀).natDegree = d₀ :=
      (minorPoly_monic (hys2 i₀) (hys_mono i₀)).natDegree_map (Int.castRingHom (ZMod q))
    exact h1.trans_eq h2
  obtain ⟨U, hU⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset (Fin t)) Δq
  have hGq_root : Gq.aeval ζ = 0 := by
    dsimp only [Gq]; rw [hU, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul]
    have hΔi_root : (Δq i).aeval ζ = 0 := by
      dsimp only [Δq]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map,
        show (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))).comp (Int.castRingHom (ZMod q)) =
          Int.castRingHom (AlgebraicClosure (ZMod q)) by apply RingHom.ext; intro n; simp]
      exact hroots i
    rw [hΔi_root, zero_mul]
  have hζ_int : IsIntegral (ZMod q) ζ := (Algebra.IsAlgebraic.isAlgebraic ζ).isIntegral
  have hmin_dvd : minpoly (ZMod q) ζ ∣ Gq := minpoly.dvd (ZMod q) ζ hGq_root
  let r : ℕ := (minpoly (ZMod q) ζ).natDegree
  have hr_pos : 1 ≤ r := minpoly.natDegree_pos hζ_int
  have hr_le : r ≤ d₀ := (Polynomial.natDegree_le_of_dvd hmin_dvd hGq_ne).trans hGq_deg
  let E := IntermediateField.adjoin (ZMod q) ({ζ} : Set (AlgebraicClosure (ZMod q)))
  have hfin_E : FiniteDimensional (ZMod q) E := IntermediateField.adjoin.finiteDimensional hζ_int
  have hfinrank_E : Module.finrank (ZMod q) E = r := IntermediateField.adjoin.finrank hζ_int
  have hfinite_E : Finite E := Module.finite_of_finite (ZMod q)
  have : Fintype E := Fintype.ofFinite E
  have hcard_E : Fintype.card E = q ^ r := by
    rw [Module.card_eq_pow_finrank (K := ZMod q) (V := E), ZMod.card, hfinrank_E]
  let ζE : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self (ZMod q) ζ⟩
  have hζE0 : ζE ≠ 0 := fun h0 ↦ hζ0 (congrArg Subtype.val h0)
  have hpow_qr : ζE ^ (q ^ r - 1) = 1 := by
    rw [← hcard_E]; exact FiniteField.pow_card_sub_one_eq_one ζE hζE0
  have hζ_qr : ζ ^ (q ^ r - 1) = 1 := congrArg Subtype.val hpow_qr
  have hq_mem : q ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqB, hB.ne'⟩
  have hr_mem : r ∈ Finset.Icc 1 d₀ := Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩
  obtain ⟨k, hk⟩ := dvd_trans (Finset.dvd_lcm hr_mem)
    (Finset.dvd_lcm (f := fun p ↦ (Finset.Icc 1 d₀).lcm fun s ↦ p ^ s - 1) hq_mem)
  have hc_eq : c = (q ^ r - 1) * k := hk
  rw [hc_eq, pow_mul, hζ_qr, one_pow]

/-- **Proposition (`prop:uniformTorsionRank`, qualitative)**: For every $\ell \ge 1$, there exist
integers $M \ge \ell + 1$ and $P$ depending only on $\ell$ such that for all distinct primes
$p, q$ with $p > P$ and every $\zeta \in \overline{\mathbb{F}}_q^\times$ of order $p$,
the matrix $A_{\ell,M}(\zeta)$ has full column rank $\ell$. -/
theorem uniformTorsionRank_qualitative (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ M P : ℕ, ℓ + 1 ≤ M ∧
      ∀ (p q : ℕ), Nat.Prime p → ∀ [Fact (Nat.Prime q)], p ≠ q → P < p →
        ∀ ζ : AlgebraicClosure (ZMod q), ζ ≠ 0 → orderOf ζ = p →
          (rankMatrix ℓ M ζ).rank = ℓ := by
  obtain ⟨M, t, ys, V, B, r, E, b, D, hM, ht_pos, hB_pos, hys_b, hys_mono,
    _, hE0, _, hD_fac, hBez⟩ := exists_minor_cyclotomic_bezout ℓ hℓ
  obtain ⟨c, hc_pos, h_exc⟩ := exceptionalCharacteristics ht_pos
    (fun i r' ↦ (hys_b i r').1) (hys_mono) hB_pos
  let P : ℕ := max c (E.sup id)
  refine ⟨M, P, hM, fun p q _ _ _ hpP ζ hζ0 hord ↦ ?_⟩
  have hle : (rankMatrix ℓ M ζ).rank ≤ ℓ := by
    simpa [Fintype.card_fin] using (rankMatrix ℓ M ζ).rank_le_card_width
  by_contra hne
  have hlt : (rankMatrix ℓ M ζ).rank < ℓ := lt_of_le_of_ne hle hne
  have hroots : ∀ i : Fin t,
      (minorPoly ℓ (ys i)).eval₂ (Int.castRingHom (AlgebraicClosure (ZMod q))) ζ = 0 := by
    intro i; rw [minorPoly_eval₂]
    let row_i : Fin ℓ → Fin (M - 1) := fun k ↦ ⟨ys i k - 2, by
      have h1 := (hys_b i k).1; have h2 := (hys_b i k).2; omega⟩
    have hsub : (rankMatrix ℓ M ζ).submatrix row_i id = minorMatrix ℓ (ys i) ζ := by
      rw [rankMatrix_submatrix_eq_minorMatrix]
      congr 1; ext k; exact Nat.sub_add_cancel (hys_b i k).1
    by_contra hdet
    have hfull : (minorMatrix ℓ (ys i) ζ).rank = Fintype.card (Fin ℓ) :=
      Matrix.rank_of_det_ne_zero hdet
    have hsub_le : (minorMatrix ℓ (ys i) ζ).rank ≤ (rankMatrix ℓ M ζ).rank := by
      rw [← hsub]; exact Matrix.rank_submatrix_le (rankMatrix ℓ M ζ) row_i id
    rw [Fintype.card_fin] at hfull; omega
  by_cases hqB : q ∣ B
  · have hζc : ζ ^ c = 1 := h_exc q hqB ζ hζ0 hroots
    have hpdvd : p ∣ c := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hζc
    have hple : p ≤ c := Nat.le_of_dvd hc_pos hpdvd
    have hcP : c ≤ P := le_max_left c (E.sup id)
    omega
  · obtain ⟨m, hmE, hζm⟩ := goodCharacteristics hBez hD_fac hqB hζ0 hroots
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hE0 (hm0 ▸ hmE)
    have hpdvd : p ∣ m := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hζm
    have hple : p ≤ m := Nat.le_of_dvd hm_pos hpdvd
    have hm_le : m ≤ E.sup id := Finset.le_sup (f := id) hmE
    have hsup_le : E.sup id ≤ P := le_max_right c (E.sup id)
    omega

end PassageToFiniteChar

end Papers.arxiv_2610_12831
