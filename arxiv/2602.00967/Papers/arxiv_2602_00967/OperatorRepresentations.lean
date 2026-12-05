module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2602_00967.MultiIndexDeriv

/-!
# Representations of Linear Operators on $\mathbb{R}[x_1, \dots, x_n]$

This module establishes the structural representations of linear operators
$T : \mathbb{R}[x_1, \dots, x_n] \to \mathbb{R}[x_1, \dots, x_n]$ from Section 3 of Philipp J.
di Dio, *"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ and
$K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`), proved under standard Lean
axioms.

## Main declarations

- **Differential series operators and canonical representation**:
  - `Papers.arxiv_2602_00967.diffSeriesOp`,
    `Papers.arxiv_2602_00967.diffSeriesOp_apply_eq_sum`,
    `Papers.arxiv_2602_00967.diffSeriesOp_monomial`,
    `Papers.arxiv_2602_00967.diffSeriesOp_single_apply`,
    `Papers.arxiv_2602_00967.diffSeriesOp_single_zero_one`,
    `Papers.arxiv_2602_00967.canonicalCoeff`,
    `Papers.arxiv_2602_00967.canonicalCoeff_id`,
    `Papers.arxiv_2602_00967.diffSeriesOp_canonicalCoeff`,
    `Papers.arxiv_2602_00967.canonicalCoeff_diffSeriesOp`,
    `Papers.arxiv_2602_00967.canonicalReprLinearEquiv`,
    `Papers.arxiv_2602_00967.existsUnique_canonicalRepr`.
- **Degree-preserving, countable rank-one tensor, and diagonal operator representations**:
  - `Papers.arxiv_2602_00967.mapsTo_restrictTotalDegree_diffSeriesOp_iff`,
    `Papers.arxiv_2602_00967.mapsTo_restrictTotalDegree_iff_canonicalCoeff`.
  - `Papers.arxiv_2602_00967.exists_countable_rankOne_repr`.
  - `Papers.arxiv_2602_00967.IsDiagonalPolyOp`,
    `Papers.arxiv_2602_00967.diagonalOp`,
    `Papers.arxiv_2602_00967.diagonalSeq`,
    `Papers.arxiv_2602_00967.isDiagonalPolyOp_iff_eq_diagonalOp`,
    `Papers.arxiv_2602_00967.isDiagonalPolyOp_iff_existsUnique_diffSeriesOp`,
    `Papers.arxiv_2602_00967.isDiagonalPolyOp_iff_exists_diffSeriesOp`,
    `Papers.arxiv_2602_00967.diagonalRepr_coeff_relations`,
    `Papers.arxiv_2602_00967.not_isDiagonalPolyOp_pderiv_zero`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`),
Section 3 (, lines 324–439):

- Theorem 3.1 (, Eq. ):
  `existsUnique_canonicalRepr`, `canonicalCoeff`, `diffSeriesOp_canonicalCoeff`,
  `canonicalCoeff_diffSeriesOp`, `canonicalReprLinearEquiv`.
- Lemma 3.2 (`\cite[Lem. 5.1]{didio25KPosPresGen}`):
  `mapsTo_restrictTotalDegree_diffSeriesOp_iff`, `mapsTo_restrictTotalDegree_iff_canonicalCoeff`.
- Lemma 3.3 (`\cite[Rem. 2.3]{didio25hadamardLanger}`, Eq. ):
  `exists_countable_rankOne_repr`.
- Diagonal operators (Eq. ):
  `IsDiagonalPolyOp`, `diagonalOp`, `diagonalSeq`, `existsUnique_diagonalSeq_of_isDiagonalPolyOp`,
  `isDiagonalPolyOp_iff_eq_diagonalOp`.
- Corollary 3.4 (, Eq. ):
  `isDiagonalPolyOp_iff_existsUnique_diffSeriesOp`, `isDiagonalPolyOp_iff_exists_diffSeriesOp`,
  `diagonalRepr_coeff_relations`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_00967

open MvPolynomial
open scoped BigOperators

/-! ### Differential series operators and canonical representation -/

section CanonicalRepresentation

private lemma sum_eq_finsum_diffSeriesTerm {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) {f : MvPolynomial (Fin n) ℝ}
    {s : Finset (Fin n →₀ ℕ)} (hs : f.support.biUnion Finset.Iic ⊆ s) :
    ∑ᶠ α : Fin n →₀ ℕ, q α * multiPDeriv α f = ∑ α ∈ s, q α * multiPDeriv α f := by
  refine finsum_eq_sum_of_support_subset _ fun α hα ↦ ?_
  rw [Function.mem_support] at hα
  rw [Finset.mem_coe]
  by_contra hnot
  rw [multiPDeriv_eq_zero_of_notMem_biUnion_Iic (fun h ↦ hnot (hs h)), mul_zero] at hα
  exact hα rfl

/-- The formal differential series operator $f \mapsto \sum_{\alpha \in \mathbb{N}_0^n} q_\alpha
\partial^\alpha f$ on `MvPolynomial (Fin n) ℝ`, well-defined as an `ℝ`-linear endomorphism for
every family $q : (\mathrm{Fin}\,n \to_0 \mathbb{N}) \to \mathbb{R}[x_1, \dots, x_n]$ because
$\partial^\alpha f = 0$ for all but finitely many $\alpha$. -/
noncomputable def diffSeriesOp {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ where
  toFun f := ∑ᶠ α : Fin n →₀ ℕ, q α * multiPDeriv α f
  map_add' f g := by
    let s : Finset (Fin n →₀ ℕ) := (f.support ∪ g.support).biUnion Finset.Iic
    have hf : f.support.biUnion Finset.Iic ⊆ s :=
      Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_left
    have hg : g.support.biUnion Finset.Iic ⊆ s :=
      Finset.biUnion_subset_biUnion_of_subset_left _ Finset.subset_union_right
    have hfg : (f + g).support.biUnion Finset.Iic ⊆ s :=
      Finset.biUnion_subset_biUnion_of_subset_left _ support_add
    rw [sum_eq_finsum_diffSeriesTerm q hfg, sum_eq_finsum_diffSeriesTerm q hf,
      sum_eq_finsum_diffSeriesTerm q hg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_add, mul_add]
  map_smul' r f := by
    have hrf : (r • f).support.biUnion Finset.Iic ⊆ f.support.biUnion Finset.Iic :=
      Finset.biUnion_subset_biUnion_of_subset_left _ support_smul
    simp only [RingHom.id_apply]
    rw [sum_eq_finsum_diffSeriesTerm q hrf, sum_eq_finsum_diffSeriesTerm q subset_rfl,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, mul_smul_comm]

theorem diffSeriesOp_def {n : ℕ} (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    ⇑(diffSeriesOp q) = fun f ↦ ∑ᶠ α : Fin n →₀ ℕ, q α * multiPDeriv α f := by rfl

theorem diffSeriesOp_apply {n : ℕ} (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    diffSeriesOp q f = ∑ᶠ α : Fin n →₀ ℕ, q α * multiPDeriv α f := by rfl

theorem diffSeriesOp_apply_of_subset {n : ℕ} (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    {f : MvPolynomial (Fin n) ℝ} {s : Finset (Fin n →₀ ℕ)}
    (hs : f.support.biUnion Finset.Iic ⊆ s) :
    diffSeriesOp q f = ∑ α ∈ s, q α * multiPDeriv α f := by
  exact sum_eq_finsum_diffSeriesTerm q hs

/-- Finite-sum formula for `diffSeriesOp q f` over `f.support.biUnion Finset.Iic`. -/
theorem diffSeriesOp_apply_eq_sum {n : ℕ} (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    diffSeriesOp q f = ∑ α ∈ f.support.biUnion Finset.Iic, q α * multiPDeriv α f := by
  exact diffSeriesOp_apply_of_subset q subset_rfl

/-- Action of `diffSeriesOp q` on a monomial `monomial β c` as a finite sum over `Finset.Iic β`. -/
theorem diffSeriesOp_monomial {n : ℕ} (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (β : Fin n →₀ ℕ) (c : ℝ) :
    diffSeriesOp q (monomial β c) =
      ∑ α ∈ Finset.Iic β,
        q α * monomial (β - α) (((Finsupp.multiChoose β α * multiFactorial α : ℕ) : ℝ) * c) := by
  have hsub : (monomial β c).support.biUnion Finset.Iic ⊆ Finset.Iic β := fun α hα ↦ by
    obtain ⟨γ, hγ, hαγ⟩ := Finset.mem_biUnion.mp hα
    exact (Finset.mem_singleton.mp (support_monomial_subset hγ)) ▸ hαγ
  rw [diffSeriesOp_apply_of_subset q hsub]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [multiPDeriv_monomial_eq_multiChoose]

@[simp, grind =]
theorem diffSeriesOp_zero {n : ℕ} :
    diffSeriesOp (0 : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) = 0 := by
  ext f; simp [diffSeriesOp_apply_eq_sum]

@[simp, grind =]
theorem diffSeriesOp_add {n : ℕ} (q₁ q₂ : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    diffSeriesOp (q₁ + q₂) = diffSeriesOp q₁ + diffSeriesOp q₂ := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.add_apply, diffSeriesOp_apply_eq_sum, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]

@[simp, grind =]
theorem diffSeriesOp_smul {n : ℕ} (r : ℝ) (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    diffSeriesOp (r • q) = r • diffSeriesOp q := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.smul_apply, diffSeriesOp_apply_eq_sum, Pi.smul_apply, smul_mul_assoc,
    Finset.smul_sum]

@[simp, grind =]
theorem diffSeriesOp_neg {n : ℕ} (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    diffSeriesOp (-q) = -diffSeriesOp q := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.neg_apply, diffSeriesOp_apply_eq_sum, Pi.neg_apply, neg_mul,
    Finset.sum_neg_distrib]

@[simp, grind =]
theorem diffSeriesOp_sub {n : ℕ} (q₁ q₂ : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    diffSeriesOp (q₁ - q₂) = diffSeriesOp q₁ - diffSeriesOp q₂ := by
  rw [sub_eq_add_neg, diffSeriesOp_add, diffSeriesOp_neg, sub_eq_add_neg]

@[simp, grind =]
theorem diffSeriesOp_single_apply {n : ℕ} (α : Fin n →₀ ℕ) (p f : MvPolynomial (Fin n) ℝ) :
    diffSeriesOp (Pi.single α p) f = p * multiPDeriv α f := by
  rw [diffSeriesOp_apply, finsum_eq_single _ α]
  · rw [Pi.single_eq_same]
  · intro β hβα
    rw [Pi.single_eq_of_ne hβα, zero_mul]

@[simp, grind =]
theorem diffSeriesOp_single_zero_one {n : ℕ} :
    diffSeriesOp (Pi.single (0 : Fin n →₀ ℕ) (1 : MvPolynomial (Fin n) ℝ)) = LinearMap.id := by
  refine LinearMap.ext fun f ↦ ?_
  rw [diffSeriesOp_single_apply, multiPDeriv_zero, LinearMap.id_apply, one_mul]

/-- Explicit coefficient polynomials $(q_\alpha)_{\alpha \in \mathbb{N}_0^n}$ in the canonical
differential representation $T = \sum_{\alpha \in \mathbb{N}_0^n} q_\alpha \partial^\alpha$ of a
linear operator $T$ on `MvPolynomial (Fin n) ℝ`, given by
$q_\alpha = \frac{1}{\alpha!} \sum_{\beta \le \alpha} (-1)^{|\alpha - \beta|} \binom{\alpha}{\beta}
x^{\alpha - \beta} T(x^\beta)$. -/
noncomputable def canonicalCoeff {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) ℝ :=
  ((multiFactorial α : ℝ)⁻¹) •
    ∑ β ∈ Finset.Iic α,
      ((-1 : ℝ) ^ ((α - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : ℝ)) •
        (monomial (α - β) 1 * T (monomial β 1))

theorem canonicalCoeff_def {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    canonicalCoeff T α =
      ((multiFactorial α : ℝ)⁻¹) •
        ∑ β ∈ Finset.Iic α,
          ((-1 : ℝ) ^ ((α - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : ℝ)) •
            (monomial (α - β) 1 * T (monomial β 1)) := by rfl

@[simp, grind =]
theorem canonicalCoeff_zero {n : ℕ} :
    canonicalCoeff (0 : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) = 0 := by
  ext α; simp [canonicalCoeff_def]

@[simp, grind =]
theorem canonicalCoeff_add {n : ℕ}
    (T₁ T₂ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    canonicalCoeff (T₁ + T₂) = canonicalCoeff T₁ + canonicalCoeff T₂ := by
  ext α
  simp only [Pi.add_apply, canonicalCoeff_def, LinearMap.add_apply, mul_add, smul_add,
    Finset.sum_add_distrib]

@[simp, grind =]
theorem canonicalCoeff_smul {n : ℕ} (r : ℝ)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    canonicalCoeff (r • T) = r • canonicalCoeff T := by
  ext α
  simp only [Pi.smul_apply, canonicalCoeff_def, LinearMap.smul_apply, mul_smul_comm,
    smul_comm _ r, Finset.smul_sum]

@[simp, grind =]
theorem canonicalCoeff_neg {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    canonicalCoeff (-T) = -canonicalCoeff T := by
  rw [← neg_one_smul ℝ T, canonicalCoeff_smul, neg_one_smul]

@[simp, grind =]
theorem canonicalCoeff_sub {n : ℕ}
    (T₁ T₂ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    canonicalCoeff (T₁ - T₂) = canonicalCoeff T₁ - canonicalCoeff T₂ := by
  rw [sub_eq_add_neg, canonicalCoeff_add, canonicalCoeff_neg, sub_eq_add_neg]

/-- Reconstructing an operator from its canonical coefficients yields the original operator:
$\sum_\alpha (\mathrm{canonicalCoeff}\,T)_\alpha \partial^\alpha = T$. -/
@[simp, grind =]
theorem diffSeriesOp_canonicalCoeff {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    diffSeriesOp (canonicalCoeff T) = T := by
  refine (basisMonomials (Fin n) ℝ).ext fun α ↦ ?_
  rw [coe_basisMonomials, diffSeriesOp_monomial]
  have hterm : ∀ γ ∈ Finset.Iic α,
      canonicalCoeff T γ *
          monomial (α - γ) (((Finsupp.multiChoose α γ * multiFactorial γ : ℕ) : ℝ) * 1) =
        ∑ β ∈ Finset.Iic γ,
          ((-1 : ℝ) ^ ((γ - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α γ : ℝ) *
            (Finsupp.multiChoose γ β : ℝ)) •
            (monomial (α - β) 1 * T (monomial β 1)) := by
    intro γ hγ
    have hγα : γ ≤ α := Finset.mem_Iic.mp hγ
    have hfac : (multiFactorial γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero γ)
    have hmon : monomial (α - γ) (((Finsupp.multiChoose α γ * multiFactorial γ : ℕ) : ℝ) * 1) =
        ((Finsupp.multiChoose α γ : ℝ) * (multiFactorial γ : ℝ)) • monomial (α - γ) 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one, mul_one, Nat.cast_mul]
    rw [canonicalCoeff_def, hmon, smul_mul_smul_comm,
      (inv_mul_eq_iff_eq_mul₀ hfac).mpr (mul_comm _ _), Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hsub_add : (γ - β) + (α - γ) = α - β :=
      (add_comm _ _).trans (tsub_add_tsub_cancel hγα (Finset.mem_Iic.mp hβ))
    have hprod : (monomial (γ - β) (1 : ℝ) * T (monomial β 1)) * monomial (α - γ) 1 =
        monomial (α - β) 1 * T (monomial β 1) := by
      rw [mul_right_comm, monomial_mul_monomial, mul_one, hsub_add]
    rw [smul_mul_assoc, hprod, smul_smul]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm, sum_Iic_sum_Iic]
  have hinner : ∀ β ∈ Finset.Iic α,
      ∑ γ ∈ Finset.Icc β α,
          ((-1 : ℝ) ^ ((γ - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α γ : ℝ) *
            (Finsupp.multiChoose γ β : ℝ)) •
            (monomial (α - β) 1 * T (monomial β 1)) =
        if β = α then T (monomial α 1) else 0 := by
    intro β hβ
    rw [← Finset.sum_smul,
      sum_Icc_neg_one_pow_sub_right_multiChoose (R := ℝ) (Finset.mem_Iic.mp hβ)]
    split_ifs with hβα
    · subst hβα; rw [one_smul, tsub_self, monomial_zero', map_one, one_mul]
    · exact zero_smul _ _
  rw [Finset.sum_congr rfl hinner]; simp

/-- Extracting the canonical coefficients of a differential series operator recovers its original
coefficient family: $\mathrm{canonicalCoeff}(\sum_\alpha q_\alpha \partial^\alpha) = q$. -/
@[simp, grind =]
theorem canonicalCoeff_diffSeriesOp {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    canonicalCoeff (diffSeriesOp q) = q := by
  ext α : 1
  rw [canonicalCoeff_def]
  have hterm : ∀ β ∈ Finset.Iic α,
      ((-1 : ℝ) ^ ((α - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : ℝ)) •
          (monomial (α - β) 1 * diffSeriesOp q (monomial β 1)) =
        ∑ γ ∈ Finset.Iic β,
          ((-1 : ℝ) ^ ((α - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : ℝ) *
            (Finsupp.multiChoose β γ : ℝ)) •
            ((multiFactorial γ : ℝ) • (q γ * monomial (α - γ) 1)) := by
    intro β hβ
    have hβα : β ≤ α := Finset.mem_Iic.mp hβ
    rw [diffSeriesOp_monomial, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hmon : monomial (β - γ) (((Finsupp.multiChoose β γ * multiFactorial γ : ℕ) : ℝ) * 1) =
        ((Finsupp.multiChoose β γ : ℝ) * (multiFactorial γ : ℝ)) • monomial (β - γ) 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one, mul_one, Nat.cast_mul]
    have hprod : monomial (α - β) (1 : ℝ) * (q γ * monomial (β - γ) 1) =
        q γ * monomial (α - γ) 1 := by
      rw [mul_left_comm, monomial_mul_monomial, mul_one,
        tsub_add_tsub_cancel hβα (Finset.mem_Iic.mp hγ)]
    rw [hmon, mul_smul_comm, mul_smul_comm, hprod, smul_smul, smul_smul]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm, sum_Iic_sum_Iic]
  have hinner : ∀ γ ∈ Finset.Iic α,
      ∑ β ∈ Finset.Icc γ α,
          ((-1 : ℝ) ^ ((α - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : ℝ) *
            (Finsupp.multiChoose β γ : ℝ)) •
            ((multiFactorial γ : ℝ) • (q γ * monomial (α - γ) 1)) =
        if γ = α then (multiFactorial α : ℝ) • q α else 0 := by
    intro γ hγ
    rw [← Finset.sum_smul,
      sum_Icc_neg_one_pow_sub_left_multiChoose (R := ℝ) (Finset.mem_Iic.mp hγ)]
    split_ifs with hγα
    · subst hγα; rw [one_smul, tsub_self, monomial_zero', map_one, mul_one]
    · exact zero_smul _ _
  rw [Finset.sum_congr rfl hinner]
  have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  simp [smul_smul, inv_mul_cancel₀ hfac]

/-- The `ℝ`-linear isomorphism between families of coefficient polynomials
$q : (\mathrm{Fin}\,n \to_0 \mathbb{N}) \to \mathbb{R}[x_1, \dots, x_n]$ and `ℝ`-linear operators
$T : \mathbb{R}[x_1, \dots, x_n] \to \mathbb{R}[x_1, \dots, x_n]$ given by the canonical
differential representation $q \mapsto \sum_\alpha q_\alpha \partial^\alpha$. -/
noncomputable def canonicalReprLinearEquiv (n : ℕ) :
    ((Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) ≃ₗ[ℝ]
      (MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) where
  toFun := diffSeriesOp
  map_add' := diffSeriesOp_add
  map_smul' := diffSeriesOp_smul
  invFun := canonicalCoeff
  left_inv := canonicalCoeff_diffSeriesOp
  right_inv := diffSeriesOp_canonicalCoeff

@[simp, grind =]
theorem canonicalReprLinearEquiv_apply {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    canonicalReprLinearEquiv n q = diffSeriesOp q := by rfl

@[simp, grind =]
theorem canonicalReprLinearEquiv_symm_apply {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    (canonicalReprLinearEquiv n).symm T = canonicalCoeff T := by rfl

/-- Canonical differential representation of linear operators on $\mathbb{R}[x_1, \dots, x_n]$:
every `ℝ`-linear operator $T$ admits a unique family of polynomials
$(q_\alpha)_{\alpha \in \mathbb{N}_0^n}$ such that
$T = \sum_{\alpha \in \mathbb{N}_0^n} q_\alpha \partial^\alpha$. -/
theorem existsUnique_canonicalRepr (n : ℕ)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    ∃! q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ, T = diffSeriesOp q := by
  refine ⟨canonicalCoeff T, (diffSeriesOp_canonicalCoeff T).symm, fun q hq ↦ ?_⟩
  rw [hq, canonicalCoeff_diffSeriesOp]

@[simp, grind =]
theorem canonicalCoeff_id {n : ℕ} (α : Fin n →₀ ℕ) :
    canonicalCoeff (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) α =
      if α = 0 then 1 else 0 := by
  rw [← diffSeriesOp_single_zero_one, canonicalCoeff_diffSeriesOp, Pi.single_apply]

end CanonicalRepresentation

/-! ### Degree-preserving linear operators -/

section DegreePreserving

/-- A differential series operator $T = \sum_\alpha q_\alpha \partial^\alpha$ preserves the
filtration of total-degree subspaces $\mathbb{R}[x_1, \dots, x_n]_{\le d}$ for all
$d \in \mathbb{N}$ if and only if $\deg q_\alpha \le |\alpha|$ for every multi-index $\alpha$. -/
theorem mapsTo_restrictTotalDegree_diffSeriesOp_iff {n : ℕ}
    (q : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) :
    (∀ d : ℕ, ∀ p ∈ restrictTotalDegree (Fin n) ℝ d,
        diffSeriesOp q p ∈ restrictTotalDegree (Fin n) ℝ d) ↔
      ∀ α : Fin n →₀ ℕ, (q α).totalDegree ≤ (α.sum fun _ k ↦ k) := by
  constructor
  · intro hdeg α
    rw [← canonicalCoeff_diffSeriesOp q, canonicalCoeff_def]
    refine (totalDegree_smul_le _ _).trans
      (totalDegree_finsetSum_le fun β hβ ↦ (totalDegree_smul_le _ _).trans ?_)
    have hβα : β ≤ α := Finset.mem_Iic.mp hβ
    have hmon_β : monomial β (1 : ℝ) ∈ restrictTotalDegree (Fin n) ℝ (β.sum fun _ k ↦ k) := by
      rw [mem_restrictTotalDegree, totalDegree_monomial _ one_ne_zero]
    have hTβ := hdeg (β.sum fun _ k ↦ k) _ hmon_β
    rw [mem_restrictTotalDegree] at hTβ
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_monomial _ one_ne_zero]
    exact (Nat.add_le_add_left hTβ _).trans_eq
      (by rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), tsub_add_cancel_of_le hβα])
  · intro hq d p hp
    rw [mem_restrictTotalDegree] at hp ⊢
    rw [diffSeriesOp_apply_eq_sum]
    refine totalDegree_finsetSum_le fun α _ ↦ ?_
    by_cases hlt : p.totalDegree < (α.sum fun _ k ↦ k)
    · rw [multiPDeriv_eq_zero_of_totalDegree_lt hlt, mul_zero, totalDegree_zero]
      exact Nat.zero_le d
    · push Not at hlt
      exact (totalDegree_mul _ _).trans
        ((Nat.add_le_add (hq α) (totalDegree_multiPDeriv_le α p)).trans
          ((Nat.add_sub_of_le hlt).trans_le hp))

/-- Any `ℝ`-linear operator $T$ on `MvPolynomial (Fin n) ℝ` preserves
`MvPolynomial.restrictTotalDegree (Fin n) ℝ d` for every $d \in \mathbb{N}$ if and only if every
canonical coefficient $q_\alpha = (\mathrm{canonicalCoeff}\,T)_\alpha$ satisfies
$\deg q_\alpha \le |\alpha|$. -/
theorem mapsTo_restrictTotalDegree_iff_canonicalCoeff {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    (∀ d : ℕ, ∀ p ∈ restrictTotalDegree (Fin n) ℝ d, T p ∈ restrictTotalDegree (Fin n) ℝ d) ↔
      ∀ α : Fin n →₀ ℕ, (canonicalCoeff T α).totalDegree ≤ (α.sum fun _ k ↦ k) := by
  conv_lhs => rw [← diffSeriesOp_canonicalCoeff T]
  exact mapsTo_restrictTotalDegree_diffSeriesOp_iff (canonicalCoeff T)

end DegreePreserving

/-! ### Countable rank-one tensor representation -/

section TensorRepresentation

/-- Countable rank-one tensor representation of linear operators on $\mathbb{R}[x_1, \dots, x_n]$:
for every `ℝ`-linear operator $T$, there exist linear functionals
$(l_i)_{i \in \mathbb{N}}$ and polynomials $(p_i)_{i \in \mathbb{N}}$ such that for every
polynomial $f$, only finitely many terms $l_i(f) p_i$ are nonzero,
$T f = \sum_{i \in \mathbb{N}} l_i(f) p_i$, and the partial sums stabilize to $T f$. -/
theorem exists_countable_rankOne_repr (n : ℕ)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    ∃ (l : ℕ → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)) (p : ℕ → MvPolynomial (Fin n) ℝ),
      ∀ f : MvPolynomial (Fin n) ℝ,
        Function.HasFiniteSupport (fun i : ℕ ↦ l i f • p i) ∧
          T f = ∑ᶠ i : ℕ, l i f • p i ∧
          ∃ N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, l i f • p i = T f := by
  classical
  have hcnt : Countable (Fin n →₀ ℕ) := Finsupp.equivFunOnFinite.injective.countable
  obtain ⟨e, he⟩ := @Countable.exists_injective_nat (Fin n →₀ ℕ) hcnt
  let l : ℕ → (MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) := fun i ↦
    if h : ∃ α : Fin n →₀ ℕ, e α = i then lcoeff ℝ h.choose else 0
  let p : ℕ → MvPolynomial (Fin n) ℝ := fun i ↦
    if h : ∃ α : Fin n →₀ ℕ, e α = i then T (monomial h.choose 1) else 0
  have hl_eq : ∀ α : Fin n →₀ ℕ, l (e α) = lcoeff ℝ α := fun α ↦ by
    have hex : ∃ α' : Fin n →₀ ℕ, e α' = e α := ⟨α, rfl⟩
    simp only [l, dite_eq_left hex]; rw [he hex.choose_spec]
  have hp_eq : ∀ α : Fin n →₀ ℕ, p (e α) = T (monomial α 1) := fun α ↦ by
    have hex : ∃ α' : Fin n →₀ ℕ, e α' = e α := ⟨α, rfl⟩
    simp only [p, dite_eq_left hex]; rw [he hex.choose_spec]
  refine ⟨l, p, fun f ↦ ?_⟩
  let S : Finset ℕ := f.support.image e
  have hvanish : ∀ i : ℕ, i ∉ S → l i f • p i = 0 := by
    intro i hi
    by_cases hex : ∃ α : Fin n →₀ ℕ, e α = i
    · obtain ⟨α, rfl⟩ := hex
      have hα : α ∉ f.support := fun hmem ↦ hi (Finset.mem_image_of_mem e hmem)
      rw [hl_eq, lcoeff_apply, notMem_support_iff.mp hα, zero_smul]
    · simp only [l, dite_eq_right hex, LinearMap.zero_apply, zero_smul]
  have hsupp : Function.support (fun i : ℕ ↦ l i f • p i) ⊆ (S : Set ℕ) := fun i hi ↦ by
    rw [Finset.mem_coe]; by_contra hnot; exact (Function.mem_support.mp hi) (hvanish i hnot)
  have hsum_S : ∑ i ∈ S, l i f • p i = T f := by
    rw [Finset.sum_image (fun α _ β _ hαβ ↦ he hαβ)]
    have hterm : ∀ α ∈ f.support,
        l (e α) f • p (e α) = T (monomial α (f.coeff α)) := fun α _ ↦ by
      rw [hl_eq, hp_eq, lcoeff_apply, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    exact congrArg T f.as_sum.symm
  refine ⟨(Finset.finite_toSet S).subset hsupp, ?_, ⟨S.sup id + 1, fun M hM ↦ ?_⟩⟩
  · rw [finsum_eq_sum_of_support_subset _ hsupp, hsum_S]
  · have hsub : S ⊆ Finset.range M := fun i hi ↦ by
      rw [Finset.mem_range]
      have hle : i ≤ S.sup id := Finset.le_sup (f := id) hi
      omega
    rw [← Finset.sum_subset hsub (fun i _ hi ↦ hvanish i hi), hsum_S]

end TensorRepresentation

/-! ### Diagonal linear operators and differential characterization -/

section DiagonalOperators

/-- A linear operator $T : \mathbb{R}[x_1, \dots, x_n] \to \mathbb{R}[x_1, \dots, x_n]$ is diagonal
if every monomial $x^\alpha$ is an eigenvector of $T$, i.e., there exists a sequence
$t : (\mathrm{Fin}\,n \to_0 \mathbb{N}) \to \mathbb{R}$ with $T(x^\alpha) = t_\alpha x^\alpha$ for
all $\alpha$. -/
def IsDiagonalPolyOp {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ t : (Fin n →₀ ℕ) → ℝ, ∀ α : Fin n →₀ ℕ, T (monomial α 1) = t α • monomial α 1

theorem isDiagonalPolyOp_def {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsDiagonalPolyOp T ↔
      ∃ t : (Fin n →₀ ℕ) → ℝ, ∀ α : Fin n →₀ ℕ, T (monomial α 1) = t α • monomial α 1 := by
  rfl

@[simp, grind =]
theorem isDiagonalPolyOp_iff {n : ℕ}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} :
    IsDiagonalPolyOp T ↔
      ∃ t : (Fin n →₀ ℕ) → ℝ, ∀ α : Fin n →₀ ℕ, T (monomial α 1) = t α • monomial α 1 := by
  rfl

/-- The diagonal linear operator on `MvPolynomial (Fin n) ℝ` associated to a real sequence
$t : (\mathrm{Fin}\,n \to_0 \mathbb{N}) \to \mathbb{R}$, sending $x^\alpha \mapsto t_\alpha
x^\alpha$. -/
noncomputable def diagonalOp {n : ℕ} (t : (Fin n →₀ ℕ) → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (basisMonomials (Fin n) ℝ).constr ℝ fun α ↦ t α • monomial α 1

theorem diagonalOp_def {n : ℕ} (t : (Fin n →₀ ℕ) → ℝ) :
    diagonalOp t = (basisMonomials (Fin n) ℝ).constr ℝ fun α ↦ t α • monomial α 1 := by rfl

@[simp, grind =]
theorem diagonalOp_monomial {n : ℕ} (t : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) (c : ℝ) :
    diagonalOp t (monomial α c) = monomial α (t α * c) := by
  have h1 : monomial α c = c • basisMonomials (Fin n) ℝ α := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h1, map_smul, diagonalOp_def, Module.Basis.constr_basis, smul_monomial,
    smul_monomial, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

theorem diagonalOp_monomial_one {n : ℕ} (t : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) :
    diagonalOp t (monomial α 1) = t α • monomial α 1 := by
  rw [diagonalOp_monomial, smul_monomial, smul_eq_mul]

@[simp, grind =]
theorem coeff_diagonalOp {n : ℕ} (t : (Fin n →₀ ℕ) → ℝ) (f : MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) :
    (diagonalOp t f).coeff α = t α * f.coeff α := by
  induction f using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [diagonalOp_monomial, coeff_monomial, coeff_monomial]
    split_ifs with hβα
    · subst hβα; rfl
    · exact (mul_zero _).symm
  | add p q hp hq => simp [hp, hq, mul_add]

theorem isDiagonalPolyOp_diagonalOp {n : ℕ} (t : (Fin n →₀ ℕ) → ℝ) :
    IsDiagonalPolyOp (diagonalOp t) := by
  exact ⟨t, diagonalOp_monomial_one t⟩

/-- The diagonal sequence $t_\alpha = [x^\alpha](T x^\alpha)$ extracted from a linear operator $T$.
When $T$ is diagonal, $T(x^\alpha) = (\mathrm{diagonalSeq}\,T)_\alpha \cdot x^\alpha$. -/
noncomputable def diagonalSeq {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) : ℝ :=
  (T (monomial α 1)).coeff α

theorem diagonalSeq_def {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (α : Fin n →₀ ℕ) :
    diagonalSeq T α = (T (monomial α 1)).coeff α := by rfl

@[simp, grind =]
theorem diagonalSeq_diagonalOp {n : ℕ} (t : (Fin n →₀ ℕ) → ℝ) :
    diagonalSeq (diagonalOp t) = t := by
  ext α; simp [diagonalSeq_def]

/-- Any sequence $t$ witnessing $T(x^\alpha) = t_\alpha x^\alpha$ coincides with `diagonalSeq T`. -/
theorem eq_diagonalSeq_of_forall_monomial {n : ℕ}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} {t : (Fin n →₀ ℕ) → ℝ}
    (ht : ∀ α : Fin n →₀ ℕ, T (monomial α 1) = t α • monomial α 1) :
    t = diagonalSeq T := by
  ext α
  simpa [diagonalSeq_def] using (congrArg (fun p ↦ p.coeff α) (ht α)).symm

/-- `diagonalOp` is injective: a diagonal operator uniquely determines its diagonal sequence. -/
theorem diagonalOp_injective (n : ℕ) :
    Function.Injective (diagonalOp (n := n)) := by
  exact Function.LeftInverse.injective diagonalSeq_diagonalOp

/-- Every diagonal operator admits a unique eigenvalue sequence $(t_\alpha)_{\alpha \in
\mathbb{N}_0^n}$. -/
theorem existsUnique_diagonalSeq_of_isDiagonalPolyOp {n : ℕ}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ} (hT : IsDiagonalPolyOp T) :
    ∃! t : (Fin n →₀ ℕ) → ℝ, ∀ α : Fin n →₀ ℕ, T (monomial α 1) = t α • monomial α 1 := by
  obtain ⟨t, ht⟩ := hT
  refine ⟨t, ht, fun t' ht' ↦ ?_⟩
  rw [eq_diagonalSeq_of_forall_monomial ht', eq_diagonalSeq_of_forall_monomial ht]

/-- Action of $\sum_{\beta} \frac{c_\beta}{\beta!} x^\beta \partial^\beta$ on the monomial
$x^\alpha$ equals $(\sum_{\beta \le \alpha} \binom{\alpha}{\beta} c_\beta) x^\alpha$. -/
theorem diffSeriesOp_monomial_div_multiFactorial_apply_monomial {n : ℕ}
    (c : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) :
    diffSeriesOp (fun β ↦ monomial β (c β / (multiFactorial β : ℝ))) (monomial α 1) =
      (∑ β ∈ Finset.Iic α, (Finsupp.multiChoose α β : ℝ) * c β) • monomial α 1 := by
  rw [diffSeriesOp_monomial, smul_monomial, smul_eq_mul, mul_one]
  have hterm : ∀ β ∈ Finset.Iic α,
      monomial β (c β / (multiFactorial β : ℝ)) *
          monomial (α - β) (((Finsupp.multiChoose α β * multiFactorial β : ℕ) : ℝ) * 1) =
        monomial α ((Finsupp.multiChoose α β : ℝ) * c β) := by
    intro β hβ
    have hfac : (multiFactorial β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero β)
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (Finset.mem_Iic.mp hβ)]
    congr 1
    rw [Nat.cast_mul, mul_one, mul_left_comm (c β / _), div_mul_cancel₀ _ hfac]
  rw [Finset.sum_congr rfl hterm, ← map_sum]

/-- If $T(x^\beta) = t_\beta x^\beta$ for all $\beta$ and $T = \sum_\beta \frac{c_\beta}{\beta!}
x^\beta \partial^\beta$, then the diagonal sequence $t$ and the differential coefficient sequence
$c$ are linked by the multi-index binomial inversion formulas
$t_\alpha = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} c_\beta$ and
$c_\alpha = \sum_{\beta \le \alpha} (-1)^{|\alpha - \beta|} \binom{\alpha}{\beta} t_\beta$. -/
theorem diagonalRepr_coeff_relations {n : ℕ}
    {T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ}
    {t c : (Fin n →₀ ℕ) → ℝ}
    (ht : ∀ α : Fin n →₀ ℕ, T (monomial α 1) = t α • monomial α 1)
    (hc : T = diffSeriesOp (fun α ↦ monomial α (c α / (multiFactorial α : ℝ)))) :
    (∀ α : Fin n →₀ ℕ, t α = ∑ β ∈ Finset.Iic α, (Finsupp.multiChoose α β : ℝ) * c β) ∧
      (∀ α : Fin n →₀ ℕ,
        c α = ∑ β ∈ Finset.Iic α,
          (-1 : ℝ) ^ ((α - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : ℝ) * t β) := by
  have ht_eq : ∀ α : Fin n →₀ ℕ,
      t α = ∑ β ∈ Finset.Iic α, (Finsupp.multiChoose α β : ℝ) * c β := by
    intro α
    have h1 := ht α
    rw [hc, diffSeriesOp_monomial_div_multiFactorial_apply_monomial] at h1
    simpa using (congrArg (fun p ↦ p.coeff α) h1).symm
  exact ⟨ht_eq, (multiChoose_inversion_iff t c).mp ht_eq⟩

private lemma eq_of_diffSeriesOp_monomial_div_eq {n : ℕ} {c₁ c₂ : (Fin n →₀ ℕ) → ℝ}
    (heq : diffSeriesOp (fun α ↦ monomial α (c₁ α / (multiFactorial α : ℝ))) =
      diffSeriesOp (fun α ↦ monomial α (c₂ α / (multiFactorial α : ℝ)))) :
    c₁ = c₂ := by
  have hq : (fun α ↦ monomial α (c₁ α / (multiFactorial α : ℝ))) =
      (fun α ↦ monomial α (c₂ α / (multiFactorial α : ℝ))) := by
    rw [← canonicalCoeff_diffSeriesOp (fun α ↦ monomial α (c₁ α / (multiFactorial α : ℝ))),
      heq, canonicalCoeff_diffSeriesOp]
  ext α
  have hfac : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  have hcoeff := congrArg (fun f : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ ↦ (f α).coeff α) hq
  simp only [coeff_monomial, ↓reduceIte] at hcoeff
  exact (div_left_inj₀ hfac).mp hcoeff

/-- Uniqueness of the coefficient sequence $c$ in the diagonal differential representation
$T = \sum_\alpha \frac{c_\alpha}{\alpha!} x^\alpha \partial^\alpha$. -/
theorem diffSeriesOp_monomial_div_multiFactorial_injective (n : ℕ) :
    Function.Injective (fun c : (Fin n →₀ ℕ) → ℝ ↦
      diffSeriesOp (fun α ↦ monomial α (c α / (multiFactorial α : ℝ)))) := by
  intro _ _ heq
  exact eq_of_diffSeriesOp_monomial_div_eq heq

/-- Characterization of diagonal linear operators on $\mathbb{R}[x_1, \dots, x_n]$: $T$ is diagonal
if and only if $T$ can be written in the form
$T = \sum_{\alpha \in \mathbb{N}_0^n} \frac{c_\alpha}{\alpha!} x^\alpha \partial^\alpha$ for a
unique real sequence $c = (c_\alpha)_{\alpha \in \mathbb{N}_0^n}$. -/
theorem isDiagonalPolyOp_iff_existsUnique_diffSeriesOp {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsDiagonalPolyOp T ↔
      ∃! c : (Fin n →₀ ℕ) → ℝ,
        T = diffSeriesOp (fun α ↦ monomial α (c α / (multiFactorial α : ℝ))) := by
  constructor
  · rintro ⟨t, ht⟩
    let c : (Fin n →₀ ℕ) → ℝ := fun α ↦
      ∑ β ∈ Finset.Iic α,
        (-1 : ℝ) ^ ((α - β).sum fun _ k ↦ k) * (Finsupp.multiChoose α β : ℝ) * t β
    have hT : T = diffSeriesOp (fun α ↦ monomial α (c α / (multiFactorial α : ℝ))) := by
      refine (basisMonomials (Fin n) ℝ).ext fun α ↦ ?_
      rw [coe_basisMonomials, ht α,
        diffSeriesOp_monomial_div_multiFactorial_apply_monomial,
        multiChoose_inversion_right t α]
    exact ⟨c, hT, fun c' hc' ↦ eq_of_diffSeriesOp_monomial_div_eq (hc'.symm.trans hT)⟩
  · rintro ⟨c, rfl, _⟩
    exact ⟨fun α ↦ ∑ β ∈ Finset.Iic α, (Finsupp.multiChoose α β : ℝ) * c β,
      diffSeriesOp_monomial_div_multiFactorial_apply_monomial c⟩

/-- Existential form of the diagonal differential operator characterization. -/
theorem isDiagonalPolyOp_iff_exists_diffSeriesOp {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsDiagonalPolyOp T ↔
      ∃ c : (Fin n →₀ ℕ) → ℝ,
        T = diffSeriesOp (fun α ↦ monomial α (c α / (multiFactorial α : ℝ))) := by
  rw [isDiagonalPolyOp_iff_existsUnique_diffSeriesOp]
  exact ⟨fun ⟨c, hc, _⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦
    ⟨c, hc, fun c' hc' ↦ eq_of_diffSeriesOp_monomial_div_eq (hc'.symm.trans hc)⟩⟩

/-- A linear operator $T$ is diagonal if and only if it equals `diagonalOp (diagonalSeq T)`. -/
theorem isDiagonalPolyOp_iff_eq_diagonalOp {n : ℕ}
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) :
    IsDiagonalPolyOp T ↔ T = diagonalOp (diagonalSeq T) := by
  constructor
  · rintro ⟨t, ht⟩
    rw [← eq_diagonalSeq_of_forall_monomial ht]
    refine (basisMonomials (Fin n) ℝ).ext fun α ↦ ?_
    rw [coe_basisMonomials, ht α, diagonalOp_monomial_one]
  · intro hT
    rw [hT]
    exact isDiagonalPolyOp_diagonalOp (diagonalSeq T)

/-- First-order partial differentiation $\partial_0$ on $\mathbb{R}[x_1, x_2]$ is not diagonal. -/
theorem not_isDiagonalPolyOp_pderiv_zero :
    ¬ IsDiagonalPolyOp ((pderiv (R := ℝ) (0 : Fin 2)).toLinearMap) := by
  rintro ⟨t, ht⟩
  have h := congrArg (fun p ↦ p.coeff 0) (ht (Finsupp.single 0 1))
  have hne : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ 0 := fun hc ↦ by
    simpa using DFunLike.congr_fun hc 0
  simp [pderiv_monomial, hne] at h

end DiagonalOperators

end Papers.arxiv_2602_00967
