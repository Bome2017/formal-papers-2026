module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
public import Papers.arxiv_2602_00967.ExponentialGenerators
public import Papers.arxiv_2602_00967.PositivityPreservers

import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Positivity-Preserving Semigroup Generators and Constant-Coefficient Cones

This module formalizes Section 6 (Definitions 6.1, 6.2, and 6.4, multi-index Cauchy convolution,
and Prokhorov infinitely-divisible subsequence limits, lines 693–770) of Philipp J. di Dio,
*"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ and
$K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`), proved under standard Lean
axioms:

1. **Semigroup generators**: `IsKPositivitySemigroupGenerator`, `IsPositivitySemigroupGenerator`.
2. **Constant-coefficient operators $\mathfrak{D}_c$ and $\mathfrak{d}_c$**: `constDiffOp`,
   `multiConv`, `multiConvPow`, `constDiffOp_mul`, `constDiffOp_commute`, `expConstSeq`,
   `polyExp_constDiffOp_of_zero`, `expConstSeq_add`, `expConstSeq_injective_of_zero`,
   `constDiffGroupSet`, and `constDiffLieAlgSet`.
3. **Positivity-preserving cones $\mathfrak{D}_{c,+}$ and $\mathfrak{d}_{c,+}$**:
   `IsConstDiffRepresentingMeasure`, `constDiffOp_representingMeasure_conv`,
   `constPosPreserverSet`, `constPosGeneratorSet`, and `HasInfDivRepresentingMeasure`.
4. **Weak-limit moment transfer and Prokhorov infinite divisibility**:
   `isKMomentRepresentingMeasure_of_weak_limit`, `tendsto_charFun_of_weak_limit`,
   `multiConvPow_expConstSeq`, and `hasInfDivRepresentingMeasure_of_mem_constPosGeneratorSet`.

## Main declarations

* `Papers.arxiv_2602_00967.IsKPositivitySemigroupGenerator`,
  `Papers.arxiv_2602_00967.IsPositivitySemigroupGenerator`.
* `Papers.arxiv_2602_00967.constDiffOp`, `Papers.arxiv_2602_00967.multiConv`,
  `Papers.arxiv_2602_00967.multiConvPow`, `Papers.arxiv_2602_00967.expConstSeq`,
  `Papers.arxiv_2602_00967.constDiffGroupSet`, `Papers.arxiv_2602_00967.constDiffLieAlgSet`.
* `Papers.arxiv_2602_00967.IsConstDiffRepresentingMeasure`,
  `Papers.arxiv_2602_00967.constPosPreserverSet`,
  `Papers.arxiv_2602_00967.constPosGeneratorSet`,
  `Papers.arxiv_2602_00967.HasInfDivRepresentingMeasure`.
* `Papers.arxiv_2602_00967.isKMomentRepresentingMeasure_of_weak_limit`,
  `Papers.arxiv_2602_00967.hasInfDivRepresentingMeasure_of_mem_constPosGeneratorSet`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`),
Section 6 (, lines 693–770).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open MvPolynomial ProbabilityTheory Filter MeasureTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal Matrix NNReal Pointwise RealInnerProductSpace

/-! ### Generators of $K$-positivity-preserving semigroups -/

section SemigroupGeneratorDefs

variable {n : ℕ}

/-- A linear operator $A : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ is a generator
of a $K$-positivity-preserving semigroup $(e^{t A})_{t \ge 0}$ if $A \in \mathfrak{g}$ and
$e^{t A}$ is a $K$-positivity preserver for all $t \ge 0$. -/
def IsKPositivitySemigroupGenerator (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) : Prop :=
  ∃ hA : A ∈ polyExpGenSet n, ∀ t : ℝ, 0 ≤ t → IsKPositivityPreserver K (polyExpSemigroup A hA t)

theorem isKPositivitySemigroupGenerator_def (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    IsKPositivitySemigroupGenerator K A ↔ ∃ hA : A ∈ polyExpGenSet n,
      ∀ t : ℝ, 0 ≤ t → IsKPositivityPreserver K (polyExpSemigroup A hA t) := by rfl

@[simp, grind =]
theorem isKPositivitySemigroupGenerator_iff {K : Set (EuclideanSpace ℝ (Fin n))}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    IsKPositivitySemigroupGenerator K A ↔ ∃ hA : A ∈ polyExpGenSet n,
      ∀ t : ℝ, 0 ≤ t → IsKPositivityPreserver K (polyExpSemigroup A hA t) := by rfl

/-- For an operator $A$ already known to lie in `polyExpGenSet n`, `IsKPositivitySemigroupGenerator`
reduces directly to $K$-positivity preservation of `polyExpSemigroup A hA t` for all $t \ge 0$. -/
theorem isKPositivitySemigroupGenerator_iff_of_mem {K : Set (EuclideanSpace ℝ (Fin n))}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ polyExpGenSet n) :
    IsKPositivitySemigroupGenerator K A ↔
      ∀ t : ℝ, 0 ≤ t → IsKPositivityPreserver K (polyExpSemigroup A hA t) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hA, h⟩⟩

/-- Global $\mathbb{R}^n$-positivity-preserving semigroup generator predicate ($K = \mathbb{R}^n$).
-/
def IsPositivitySemigroupGenerator (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) : Prop :=
  IsKPositivitySemigroupGenerator Set.univ A

theorem isPositivitySemigroupGenerator_def (A : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    IsPositivitySemigroupGenerator A ↔ IsKPositivitySemigroupGenerator Set.univ A := by rfl

@[simp, grind =]
theorem isPositivitySemigroupGenerator_iff {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    IsPositivitySemigroupGenerator A ↔ ∃ hA : A ∈ polyExpGenSet n,
      ∀ t : ℝ, 0 ≤ t → IsPositivityPreserver (polyExpSemigroup A hA t) := by
  simp [IsPositivitySemigroupGenerator]

/-- Characterization of `IsPositivitySemigroupGenerator A` given `hA : A ∈ polyExpGenSet n`. -/
theorem isPositivitySemigroupGenerator_iff_of_mem {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : A ∈ polyExpGenSet n) :
    IsPositivitySemigroupGenerator A ↔
      ∀ t : ℝ, 0 ≤ t → IsPositivityPreserver (polyExpSemigroup A hA t) := by simp [hA]

end SemigroupGeneratorDefs

/-! ### Constant-coefficient differential operators $\mathfrak{D}_c$ and $\mathfrak{d}_c$ -/

section ConstantCoeffAlgebra

variable {n : ℕ}

private lemma finsupp_degree_le_of_le {α β : Fin n →₀ ℕ} (h : α ≤ β) :
    (α.sum fun _ m ↦ m) ≤ (β.sum fun _ m ↦ m) :=
  (Finset.sum_subset (Finsupp.support_mono h)
    fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi).le.trans (Finset.sum_le_sum fun i _ ↦ h i)

private lemma finsupp_degree_pos_of_ne_zero {α : Fin n →₀ ℕ} (h : α ≠ 0) :
    0 < (α.sum fun _ m ↦ m) := by
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra hall; push Not at hall; exact h (Finsupp.ext hall)
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
    (Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hi))

/-- The constant-coefficient differential series operator
$\sum_{\alpha \in \mathbb{N}_0^n} c_\alpha \partial^\alpha$ on `MvPolynomial (Fin n) ℝ`. -/
def constDiffOp (c : (Fin n →₀ ℕ) → ℝ) : Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  diffSeriesOp (fun α ↦ MvPolynomial.C (c α))

theorem constDiffOp_def (c : (Fin n →₀ ℕ) → ℝ) :
    constDiffOp c = diffSeriesOp (fun α ↦ MvPolynomial.C (c α)) := by rfl

@[simp, grind =]
theorem canonicalCoeff_constDiffOp (c : (Fin n →₀ ℕ) → ℝ) (α : Fin n →₀ ℕ) :
    canonicalCoeff (constDiffOp c) α = MvPolynomial.C (c α) := by
  rw [constDiffOp_def, canonicalCoeff_diffSeriesOp]

/-- `constDiffOp` is injective: constant-coefficient differential operators uniquely determine
their scalar coefficient sequences. -/
theorem constDiffOp_injective : Function.Injective (constDiffOp (n := n)) := fun c₁ c₂ heq ↦ by
  ext α
  have h := congrArg (fun T ↦ MvPolynomial.eval (0 : Fin n → ℝ) (canonicalCoeff T α)) heq
  simpa [canonicalCoeff_constDiffOp] using h

@[simp]
theorem constDiffOp_inj {c₁ c₂ : (Fin n →₀ ℕ) → ℝ} :
    constDiffOp c₁ = constDiffOp c₂ ↔ c₁ = c₂ := constDiffOp_injective.eq_iff

@[simp, grind =]
theorem constDiffOp_zero : constDiffOp (0 : (Fin n →₀ ℕ) → ℝ) = 0 := by
  have h0 : (fun α : Fin n →₀ ℕ ↦ MvPolynomial.C ((0 : (Fin n →₀ ℕ) → ℝ) α)) =
      (0 : (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℝ) := by ext α; simp
  rw [constDiffOp_def, h0, diffSeriesOp_zero]

@[simp, grind =]
theorem constDiffOp_add (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) :
    constDiffOp (c₁ + c₂) = constDiffOp c₁ + constDiffOp c₂ := by
  rw [constDiffOp_def, constDiffOp_def, constDiffOp_def, ← diffSeriesOp_add]
  congr 1; ext α; simp

@[simp, grind =]
theorem constDiffOp_smul (r : ℝ) (c : (Fin n →₀ ℕ) → ℝ) :
    constDiffOp (r • c) = r • constDiffOp c := by
  rw [constDiffOp_def, constDiffOp_def, ← diffSeriesOp_smul]
  congr 1; ext α; simp [Algebra.smul_def]

@[simp, grind =]
theorem constDiffOp_neg (c : (Fin n →₀ ℕ) → ℝ) : constDiffOp (-c) = -constDiffOp c := by
  rw [← neg_one_smul ℝ c, constDiffOp_smul, neg_one_smul]

@[simp, grind =]
theorem constDiffOp_sub (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) :
    constDiffOp (c₁ - c₂) = constDiffOp c₁ - constDiffOp c₂ := by
  rw [sub_eq_add_neg, constDiffOp_add, constDiffOp_neg, sub_eq_add_neg]

@[simp, grind =]
theorem constDiffOp_single_zero_one :
    constDiffOp (Pi.single (0 : Fin n →₀ ℕ) (1 : ℝ)) = 1 := by
  have h1 : (fun α : Fin n →₀ ℕ ↦ MvPolynomial.C ((Pi.single 0 1 : (Fin n →₀ ℕ) → ℝ) α)) =
      Pi.single (0 : Fin n →₀ ℕ) (1 : MvPolynomial (Fin n) ℝ) := by
    ext α; by_cases hα : α = 0 <;> simp [hα]
  refine LinearMap.ext fun f ↦ ?_
  rw [constDiffOp_def, h1, diffSeriesOp_single_apply]; simp

/-- Every constant-coefficient differential operator belongs to `polyExpGenSet n`. -/
theorem constDiffOp_mem_polyExpGenSet (c : (Fin n →₀ ℕ) → ℝ) :
    constDiffOp c ∈ polyExpGenSet n := diffSeriesOp_C_mem_polyExpGenSet c

/-- Cauchy convolution of two multi-index real sequences:
$(c_1 \star c_2)_\gamma = \sum_{\alpha \le \gamma} c_1(\alpha)\, c_2(\gamma - \alpha)$. -/
def multiConv (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) : (Fin n →₀ ℕ) → ℝ :=
  fun γ ↦ ∑ α ∈ Finset.Iic γ, c₁ α * c₂ (γ - α)

theorem multiConv_def (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) :
    multiConv c₁ c₂ = fun γ ↦ ∑ α ∈ Finset.Iic γ, c₁ α * c₂ (γ - α) := by rfl

@[simp, grind =]
theorem multiConv_apply (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) (γ : Fin n →₀ ℕ) :
    multiConv c₁ c₂ γ = ∑ α ∈ Finset.Iic γ, c₁ α * c₂ (γ - α) := by rfl

/-- Multi-index sequence convolution is commutative. -/
theorem multiConv_comm (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) : multiConv c₁ c₂ = multiConv c₂ c₁ := by
  ext γ
  rw [multiConv_apply, multiConv_apply]
  refine Finset.sum_bij (fun α _ ↦ γ - α) (fun _ _ ↦ Finset.mem_Iic.mpr tsub_le_self) ?_ ?_ ?_
  · intro α₁ h₁ α₂ h₂ heq
    rw [← tsub_tsub_cancel_of_le (Finset.mem_Iic.mp h₁), heq,
      tsub_tsub_cancel_of_le (Finset.mem_Iic.mp h₂)]
  · exact fun β hβ ↦
      ⟨γ - β, Finset.mem_Iic.mpr tsub_le_self, tsub_tsub_cancel_of_le (Finset.mem_Iic.mp hβ)⟩
  · exact fun α hα ↦ by rw [tsub_tsub_cancel_of_le (Finset.mem_Iic.mp hα), mul_comm]

@[simp]
theorem multiConv_single_zero_left (c : (Fin n →₀ ℕ) → ℝ) : multiConv (Pi.single 0 1) c = c := by
  ext γ
  rw [multiConv_apply, Finset.sum_eq_single 0]
  · simp
  · intro α _ hα0; simp [Pi.single_eq_of_ne hα0]
  · intro h0; exact (h0 (Finset.mem_Iic.mpr bot_le)).elim

@[simp]
theorem multiConv_single_zero_right (c : (Fin n →₀ ℕ) → ℝ) : multiConv c (Pi.single 0 1) = c := by
  rw [multiConv_comm, multiConv_single_zero_left]

private lemma constDiffOp_monomial_inv_factorial (c : (Fin n →₀ ℕ) → ℝ) (γ : Fin n →₀ ℕ) :
    constDiffOp c (monomial γ ((multiFactorial γ : ℝ)⁻¹)) =
      ∑ β ∈ Finset.Iic γ, c β • monomial (γ - β) ((multiFactorial (γ - β) : ℝ)⁻¹) := by
  rw [constDiffOp_def, diffSeriesOp_monomial]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hfacγ : (multiFactorial γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero γ)
  have hfac_sub : (multiFactorial (γ - β) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_ne_zero (γ - β))
  have hmul : ((Finsupp.multiChoose γ β * multiFactorial β : ℕ) : ℝ) *
      (multiFactorial (γ - β) : ℝ) = (multiFactorial γ : ℝ) := by
    exact_mod_cast Finsupp.multiChoose_mul_multiFactorial (Finset.mem_Iic.mp hβ)
  have hid : ((Finsupp.multiChoose γ β * multiFactorial β : ℕ) : ℝ) * (multiFactorial γ : ℝ)⁻¹ =
      (multiFactorial (γ - β) : ℝ)⁻¹ := by field_simp [hfacγ, hfac_sub]; linarith
  rw [C_mul_monomial, smul_monomial, smul_eq_mul, hid]

/-- Composition/multiplication of constant-coefficient differential operators corresponds to
multi-index Cauchy convolution of their coefficient sequences. -/
theorem constDiffOp_mul (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) :
    constDiffOp c₁ * constDiffOp c₂ = constDiffOp (multiConv c₁ c₂) := by
  refine (basisMonomials (Fin n) ℝ).ext fun γ ↦ ?_
  have hfac : (multiFactorial γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero γ)
  have hscale : monomial γ (1 : ℝ) =
      (multiFactorial γ : ℝ) • monomial γ ((multiFactorial γ : ℝ)⁻¹) := by
    rw [smul_monomial, smul_eq_mul, mul_inv_cancel₀ hfac]
  rw [coe_basisMonomials]; dsimp only
  rw [hscale, map_smul, map_smul, Module.End.mul_eq_comp, LinearMap.comp_apply,
    constDiffOp_monomial_inv_factorial, map_sum, constDiffOp_monomial_inv_factorial]
  congr 1
  have hstep : ∀ β ∈ Finset.Iic γ,
      constDiffOp c₁ (c₂ β • monomial (γ - β) ((multiFactorial (γ - β) : ℝ)⁻¹)) =
        ∑ δ ∈ Finset.Icc β γ,
          (c₁ (δ - β) * c₂ β) • monomial (γ - δ) ((multiFactorial (γ - δ) : ℝ)⁻¹) := by
    intro β hβ
    have hβγ : β ≤ γ := Finset.mem_Iic.mp hβ
    rw [map_smul, constDiffOp_monomial_inv_factorial, Finset.smul_sum]
    refine Finset.sum_bij (fun α _ ↦ α + β) ?_ (fun _ _ _ _ heq ↦ add_right_cancel heq) ?_ ?_
    · exact fun α hα ↦ Finset.mem_Icc.mpr ⟨le_add_left le_rfl,
        add_le_of_le_tsub_right_of_le hβγ (Finset.mem_Iic.mp hα)⟩
    · intro δ hδ; rcases Finset.mem_Icc.mp hδ with ⟨hβδ, hδγ⟩
      exact ⟨δ - β, Finset.mem_Iic.mpr (tsub_le_tsub_right hδγ β), tsub_add_cancel_of_le hβδ⟩
    · exact fun α _ ↦ by rw [add_tsub_cancel_right, tsub_tsub, add_comm β α, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl hstep, ← sum_Iic_sum_Iic]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [multiConv_apply, ← Finset.sum_smul]; congr 1
  refine Finset.sum_bij (fun β _ ↦ δ - β) (fun _ _ ↦ Finset.mem_Iic.mpr tsub_le_self) ?_ ?_ ?_
  · intro β₁ h₁ β₂ h₂ heq
    rw [← tsub_tsub_cancel_of_le (Finset.mem_Iic.mp h₁), heq,
      tsub_tsub_cancel_of_le (Finset.mem_Iic.mp h₂)]
  · exact fun α hα ↦
      ⟨δ - α, Finset.mem_Iic.mpr tsub_le_self, tsub_tsub_cancel_of_le (Finset.mem_Iic.mp hα)⟩
  · exact fun β hβ ↦ by rw [tsub_tsub_cancel_of_le (Finset.mem_Iic.mp hβ)]

/-- Any two constant-coefficient differential operators commute. -/
theorem constDiffOp_commute (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) :
    Commute (constDiffOp c₁) (constDiffOp c₂) := by
  change constDiffOp c₁ * constDiffOp c₂ = constDiffOp c₂ * constDiffOp c₁
  rw [constDiffOp_mul, constDiffOp_mul, multiConv_comm]

/-- Iterated multi-index Cauchy convolution power $c^{\star k}$ ($k \in \mathbb{N}$). -/
def multiConvPow (c : (Fin n →₀ ℕ) → ℝ) : ℕ → (Fin n →₀ ℕ) → ℝ
  | 0 => Pi.single 0 1
  | k + 1 => multiConv (multiConvPow c k) c

@[simp, grind =]
theorem multiConvPow_zero (c : (Fin n →₀ ℕ) → ℝ) : multiConvPow c 0 = Pi.single 0 1 := by rfl

@[simp, grind =]
theorem multiConvPow_succ (c : (Fin n →₀ ℕ) → ℝ) (k : ℕ) :
    multiConvPow c (k + 1) = multiConv (multiConvPow c k) c := by rfl

theorem multiConvPow_one (c : (Fin n →₀ ℕ) → ℝ) : multiConvPow c 1 = c := by
  rw [multiConvPow_succ, multiConvPow_zero, multiConv_single_zero_left]

/-- Iterates of `constDiffOp c` are given by `multiConvPow c k`. -/
@[simp, grind =]
theorem constDiffOp_pow (c : (Fin n →₀ ℕ) → ℝ) (k : ℕ) :
    (constDiffOp c) ^ k = constDiffOp (multiConvPow c k) := by
  induction k with
  | zero => rw [pow_zero, multiConvPow_zero, constDiffOp_single_zero_one]
  | succ k ih => rw [pow_succ, ih, constDiffOp_mul, multiConvPow_succ]

theorem multiConvPow_smul (t : ℝ) (c : (Fin n →₀ ℕ) → ℝ) (k : ℕ) :
    multiConvPow (t • c) k = (t ^ k) • multiConvPow c k := by
  apply constDiffOp_injective
  rw [← constDiffOp_pow, constDiffOp_smul, smul_pow, constDiffOp_pow, constDiffOp_smul]

/-- When $d_0 = 0$, the $k$-th convolution power $d^{\star k}$ vanishes on all multi-indices of
total degree strictly less than $k$. -/
theorem multiConvPow_eq_zero_of_lt {d : (Fin n →₀ ℕ) → ℝ} (hd0 : d 0 = 0) :
    ∀ {k : ℕ} {γ : Fin n →₀ ℕ}, (γ.sum fun _ m ↦ m) < k → multiConvPow d k γ = 0
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | k + 1, γ, h => by
      rw [multiConvPow_succ, multiConv_apply]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      by_cases hγα : γ - α = 0
      · rw [hγα, hd0, mul_zero]
      · have hpos := finsupp_degree_pos_of_ne_zero hγα
        have hsum_eq : (α.sum fun _ m ↦ m) + ((γ - α).sum fun _ m ↦ m) = (γ.sum fun _ m ↦ m) := by
          rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            add_tsub_cancel_of_le (Finset.mem_Iic.mp hα)]
        rw [multiConvPow_eq_zero_of_lt hd0 (by omega), zero_mul]

/-- Local nilpotency of `constDiffOp d` when $d_0 = 0$: for every polynomial $p$ and every
$k > \deg p$, $((\mathrm{constDiffOp}\;d)^k)\,p = 0$. -/
theorem constDiffOp_pow_apply_eq_zero_of_totalDegree_lt {d : (Fin n →₀ ℕ) → ℝ} (hd0 : d 0 = 0)
    (p : MvPolynomial (Fin n) ℝ) {k : ℕ} (hk : p.totalDegree < k) :
    ((constDiffOp d) ^ k) p = 0 := by
  rw [constDiffOp_pow, constDiffOp_def, diffSeriesOp_apply_eq_sum]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  obtain ⟨β, hβ, hαβ⟩ := Finset.mem_biUnion.mp hα
  have hdegα : (α.sum fun _ m ↦ m) ≤ p.totalDegree :=
    (finsupp_degree_le_of_le (Finset.mem_Iic.mp hαβ)).trans (le_totalDegree hβ)
  rw [multiConvPow_eq_zero_of_lt hd0 (lt_of_le_of_lt hdegα hk), map_zero, zero_mul]

/-- Coefficient sequence of the formal exponential $\exp(\sum_{\alpha \neq 0} d_\alpha
\partial^\alpha)$, given at each $\gamma \in \mathbb{N}_0^n$ by the finite sum
$\sum_{k=0}^{|\gamma|} \frac{1}{k!} (d^{\star k})_\gamma$. -/
def expConstSeq (d : (Fin n →₀ ℕ) → ℝ) : (Fin n →₀ ℕ) → ℝ :=
  fun γ ↦ ∑ k ∈ Finset.range ((γ.sum fun _ m ↦ m) + 1), (1 / (k.factorial : ℝ)) * multiConvPow d k γ

theorem expConstSeq_def (d : (Fin n →₀ ℕ) → ℝ) : expConstSeq d =
    fun γ ↦ ∑ k ∈ Finset.range ((γ.sum fun _ m ↦ m) + 1),
      (1 / (k.factorial : ℝ)) * multiConvPow d k γ := by rfl

@[simp, grind =]
theorem expConstSeq_zero_index (d : (Fin n →₀ ℕ) → ℝ) : expConstSeq d 0 = 1 := by
  simp [expConstSeq_def]

@[simp]
theorem expConstSeq_zero_seq : expConstSeq (0 : (Fin n →₀ ℕ) → ℝ) = Pi.single 0 1 := by
  ext γ; rw [expConstSeq_def]; dsimp only
  by_cases hγ : γ = 0
  · subst hγ; simp
  · rw [Pi.single_eq_of_ne hγ, Finset.sum_eq_zero]; intro k _
    rcases eq_or_ne k 0 with rfl | hk
    · simp [Pi.single_eq_of_ne hγ]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; simp [multiConvPow_succ, multiConv_apply]

theorem expConstSeq_eq_sum_of_le {d : (Fin n →₀ ℕ) → ℝ} (hd0 : d 0 = 0)
    {γ : Fin n →₀ ℕ} {N : ℕ} (hN : (γ.sum fun _ m ↦ m) ≤ N) :
    expConstSeq d γ = ∑ k ∈ Finset.range (N + 1), (1 / (k.factorial : ℝ)) * multiConvPow d k γ := by
  rw [expConstSeq_def]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hN 1)) fun k _ hk ↦ ?_
  have hlt : (γ.sum fun _ m ↦ m) < k := by simp only [Finset.mem_range, not_lt] at hk; omega
  rw [multiConvPow_eq_zero_of_lt hd0 hlt, mul_zero]

/-- Explicit operator formula for `polyExp (constDiffOp d)` when $d_0 = 0$: it equals
`constDiffOp (expConstSeq d)`. -/
theorem polyExp_constDiffOp_of_zero {d : (Fin n →₀ ℕ) → ℝ} (hd0 : d 0 = 0)
    (hA : constDiffOp d ∈ polyExpGenSet n := constDiffOp_mem_polyExpGenSet d) :
    polyExp (constDiffOp d) hA = constDiffOp (expConstSeq d) := by
  refine LinearMap.ext fun p ↦ ?_
  have h1 := hasSum_polyExp (constDiffOp d) hA p
  let N := p.totalDegree
  have h2 : HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        (((1 / (k.factorial : ℝ)) • ((constDiffOp d) ^ k) p)))
      (MvPolynomialLF.ofMvPolynomial
        (∑ k ∈ Finset.range (N + 1), (1 / (k.factorial : ℝ)) • ((constDiffOp d) ^ k) p)) := by
    rw [MvPolynomialLF.ofMvPolynomial_sum]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hlt : p.totalDegree < k := by simp only [Finset.mem_range, not_lt, N] at hk; omega
    rw [constDiffOp_pow_apply_eq_zero_of_totalDegree_lt hd0 p hlt, smul_zero,
      MvPolynomialLF.ofMvPolynomial_zero]
  have hp_eq : polyExp (constDiffOp d) hA p =
      ∑ k ∈ Finset.range (N + 1), (1 / (k.factorial : ℝ)) • ((constDiffOp d) ^ k) p :=
    MvPolynomialLF.ofMvPolynomial_inj.mp (h1.unique h2)
  rw [hp_eq]
  simp_rw [constDiffOp_pow, ← LinearMap.smul_apply, ← constDiffOp_smul, ← LinearMap.sum_apply]
  have hsum_op : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, constDiffOp ((1 / (k.factorial : ℝ)) • multiConvPow d k) =
        constDiffOp (∑ k ∈ Finset.range M, (1 / (k.factorial : ℝ)) • multiConvPow d k) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, constDiffOp_add]
  rw [hsum_op, constDiffOp_def, constDiffOp_def, diffSeriesOp_apply_eq_sum,
    diffSeriesOp_apply_eq_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  obtain ⟨β, hβ, hαβ⟩ := Finset.mem_biUnion.mp hα
  have hdegα : (α.sum fun _ m ↦ m) ≤ N :=
    (finsupp_degree_le_of_le (Finset.mem_Iic.mp hαβ)).trans (le_totalDegree hβ)
  rw [expConstSeq_eq_sum_of_le hd0 hdegα]; congr 2; simp [Finset.sum_apply]

/-- Explicit operator formula for `polyExpSemigroup (constDiffOp d) hA t` when $d_0 = 0$. -/
theorem polyExpSemigroup_constDiffOp_of_zero {d : (Fin n →₀ ℕ) → ℝ} (hd0 : d 0 = 0)
    (hA : constDiffOp d ∈ polyExpGenSet n) (t : ℝ) :
    polyExpSemigroup (constDiffOp d) hA t = constDiffOp (expConstSeq (t • d)) := by
  have htd0 : (t • d) 0 = 0 := by simp [hd0]
  have hsmul : polyExp (t • constDiffOp d) (smul_mem_polyExpGenSet hA t) =
      polyExp (constDiffOp (t • d)) (constDiffOp_mem_polyExpGenSet (t • d)) := by
    refine LinearMap.ext fun p ↦ ?_
    have h1 := hasSum_polyExp (t • constDiffOp d) (smul_mem_polyExpGenSet hA t) p
    have h2 : HasSum
        (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
          (((1 / (k.factorial : ℝ)) • ((t • constDiffOp d) ^ k) p)))
        (MvPolynomialLF.ofMvPolynomial
          (polyExp (constDiffOp (t • d)) (constDiffOp_mem_polyExpGenSet (t • d)) p)) := by
      simpa only [constDiffOp_smul] using
        hasSum_polyExp (constDiffOp (t • d)) (constDiffOp_mem_polyExpGenSet (t • d)) p
    exact MvPolynomialLF.ofMvPolynomial_inj.mp (h1.unique h2)
  rw [polyExpSemigroup_def, hsmul,
    polyExp_constDiffOp_of_zero htd0 (constDiffOp_mem_polyExpGenSet (t • d))]

private lemma multiConvPow_add (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) (k : ℕ) :
    multiConvPow (c₁ + c₂) k = ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) • multiConv (multiConvPow c₁ j) (multiConvPow c₂ (k - j)) := by
  apply constDiffOp_injective
  rw [← constDiffOp_pow, constDiffOp_add, (constDiffOp_commute c₁ c₂).add_pow k]
  have hsum : ∀ (M : ℕ) (f : ℕ → (Fin n →₀ ℕ) → ℝ),
      constDiffOp (∑ j ∈ Finset.range M, f j) = ∑ j ∈ Finset.range M, constDiffOp (f j) := by
    intro M f; induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, constDiffOp_add, ih]
  rw [hsum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [constDiffOp_smul, ← constDiffOp_mul, ← constDiffOp_pow, ← constDiffOp_pow,
    Algebra.smul_def, Algebra.commutes, map_natCast]

/-- Exponential homomorphism law $\exp(d_1 + d_2) = \exp(d_1) \star \exp(d_2)$ for sequences with
zero constant term. -/
theorem expConstSeq_add {d₁ d₂ : (Fin n →₀ ℕ) → ℝ} (hd₁ : d₁ 0 = 0) (hd₂ : d₂ 0 = 0) :
    expConstSeq (d₁ + d₂) = multiConv (expConstSeq d₁) (expConstSeq d₂) := by
  ext γ
  let M := γ.sum fun _ m ↦ m
  rw [multiConv_apply]
  have hrhs : ∑ α ∈ Finset.Iic γ, expConstSeq d₁ α * expConstSeq d₂ (γ - α) =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (1 / (p.1.factorial : ℝ)) * (1 / (p.2.factorial : ℝ)) *
          multiConv (multiConvPow d₁ p.1) (multiConvPow d₂ p.2) γ := by
    have hcongr : ∑ α ∈ Finset.Iic γ, expConstSeq d₁ α * expConstSeq d₂ (γ - α) =
        ∑ α ∈ Finset.Iic γ, ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          ((1 / (p.1.factorial : ℝ)) * multiConvPow d₁ p.1 α) *
            ((1 / (p.2.factorial : ℝ)) * multiConvPow d₂ p.2 (γ - α)) := by
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [expConstSeq_eq_sum_of_le hd₁ (finsupp_degree_le_of_le (Finset.mem_Iic.mp hα)),
        expConstSeq_eq_sum_of_le hd₂ (finsupp_degree_le_of_le tsub_le_self),
        Finset.sum_mul_sum, ← Finset.sum_product']
    rw [hcongr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [multiConv_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs, expConstSeq_eq_sum_of_le (by simp [hd₁, hd₂]) (Nat.le_add_left M M)]
  have hlhs : ∑ k ∈ Finset.range (M + M + 1),
        (1 / (k.factorial : ℝ)) * multiConvPow (d₁ + d₂) k γ =
      ∑ s ∈ (Finset.range (M + M + 1)).sigma (fun k ↦ Finset.range (k + 1)),
        (1 / (s.2.factorial : ℝ)) * (1 / ((s.1 - s.2).factorial : ℝ)) *
          multiConv (multiConvPow d₁ s.2) (multiConvPow d₂ (s.1 - s.2)) γ := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [multiConvPow_add d₁ d₂ k]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hchoose : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfl : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← mul_assoc]; congr 1; field_simp [hfk, hfj, hfl]; linarith
  rw [hlhs]
  let g : (Σ _ : ℕ, ℕ) → ℝ := fun s ↦
    (1 / (s.2.factorial : ℝ)) * (1 / ((s.1 - s.2).factorial : ℝ)) *
      multiConv (multiConvPow d₁ s.2) (multiConvPow d₂ (s.1 - s.2)) γ
  let emb : ℕ × ℕ → Σ _ : ℕ, ℕ := fun p ↦ ⟨p.1 + p.2, p.1⟩
  have hemb_inj : Set.InjOn emb ↑(Finset.range (M + 1) ×ˢ Finset.range (M + 1)) := by
    rintro ⟨j₁, l₁⟩ _ ⟨j₂, l₂⟩ _ heq; injection heq with hsum hj; subst hj
    exact Prod.ext rfl (Nat.add_left_cancel hsum)
  have hemb_sub : (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).image emb ⊆
      (Finset.range (M + M + 1)).sigma (fun k ↦ Finset.range (k + 1)) := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨⟨j, l⟩, hjl, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_sigma, emb] at hjl ⊢; omega
  calc ∑ s ∈ (Finset.range (M + M + 1)).sigma (fun k ↦ Finset.range (k + 1)), g s
    _ = ∑ s ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).image emb, g s := by
        symm; refine Finset.sum_subset hemb_sub fun ⟨k, j⟩ hs hnot ↦ ?_
        rcases Finset.mem_sigma.mp hs with ⟨hk, hj⟩
        simp only [Finset.mem_range] at hk hj
        have hgt : M < j ∨ M < k - j := by
          by_contra hle; push Not at hle; apply hnot
          refine Finset.mem_image.mpr ⟨(j, k - j), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_range]; omega
          · dsimp [emb]; congr 1; omega
        dsimp [g]
        suffices multiConv (multiConvPow d₁ j) (multiConvPow d₂ (k - j)) γ = 0 by
          rw [this, mul_zero]
        rw [multiConv_apply]; refine Finset.sum_eq_zero fun α hα ↦ ?_
        rcases hgt with hjM | hlM
        · rw [multiConvPow_eq_zero_of_lt hd₁
            (lt_of_le_of_lt (finsupp_degree_le_of_le (Finset.mem_Iic.mp hα)) hjM), zero_mul]
        · rw [multiConvPow_eq_zero_of_lt hd₂
            (lt_of_le_of_lt (finsupp_degree_le_of_le tsub_le_self) hlM), mul_zero]
    _ = ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), g (emb p) := Finset.sum_image hemb_inj
    _ = _ := Finset.sum_congr rfl fun ⟨j, l⟩ _ ↦ by dsimp [g, emb]; rw [Nat.add_sub_cancel_left]

private lemma multiConvPow_congr_of_lt {d₁ d₂ : (Fin n →₀ ℕ) → ℝ} (hd₁ : d₁ 0 = 0) (hd₂ : d₂ 0 = 0)
    {M : ℕ} (heq : ∀ β : Fin n →₀ ℕ, (β.sum fun _ m ↦ m) < M → d₁ β = d₂ β) :
    ∀ {k : ℕ} {γ : Fin n →₀ ℕ}, 2 ≤ k → (γ.sum fun _ m ↦ m) ≤ M →
      multiConvPow d₁ k γ = multiConvPow d₂ k γ
  | 0, _, hk, _ => by omega
  | k + 1, γ, hk, hγM => by
    rw [multiConvPow_succ, multiConvPow_succ, multiConv_apply, multiConv_apply]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαγ : α ≤ γ := Finset.mem_Iic.mp hα
    by_cases hsub0 : γ - α = 0
    · rw [hsub0, hd₁, hd₂, mul_zero, mul_zero]
    · by_cases hα0 : α = 0
      · subst hα0; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
        rw [multiConvPow_eq_zero_of_lt hd₁ (by simp), multiConvPow_eq_zero_of_lt hd₂ (by simp),
          zero_mul, zero_mul]
      · have hpos_α := finsupp_degree_pos_of_ne_zero hα0
        have hpos_sub := finsupp_degree_pos_of_ne_zero hsub0
        have hsum_eq : (α.sum fun _ m ↦ m) + ((γ - α).sum fun _ m ↦ m) = (γ.sum fun _ m ↦ m) := by
          rw [← Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), add_tsub_cancel_of_le hαγ]
        have hα_lt : (α.sum fun _ m ↦ m) < M := by omega
        rw [heq (γ - α) (by omega)]
        rcases eq_or_ne k 1 with rfl | hk1
        · rw [multiConvPow_one, multiConvPow_one, heq α hα_lt]
        · rw [multiConvPow_congr_of_lt hd₁ hd₂ heq (by omega) hα_lt.le]

/-- `expConstSeq` is injective on sequences with zero constant term: if $d_1(0) = d_2(0) = 0$ and
$\exp(d_1) = \exp(d_2)$, then $d_1 = d_2$. -/
theorem expConstSeq_injective_of_zero {d₁ d₂ : (Fin n →₀ ℕ) → ℝ}
    (hd₁ : d₁ 0 = 0) (hd₂ : d₂ 0 = 0) (heq : expConstSeq d₁ = expConstSeq d₂) : d₁ = d₂ := by
  suffices ∀ M : ℕ, ∀ γ : Fin n →₀ ℕ, (γ.sum fun _ m ↦ m) = M → d₁ γ = d₂ γ by
    ext γ; exact this _ γ rfl
  intro M; induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro γ hγM
    rcases eq_or_ne M 0 with rfl | hM0
    · have hγ0 : γ = 0 := by
        by_contra hne; have := finsupp_degree_pos_of_ne_zero hne; omega
      rw [hγ0, hd₁, hd₂]
    · have h1 := congrFun heq γ
      rw [expConstSeq_def, expConstSeq_def] at h1; dsimp only at h1; rw [hγM] at h1
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM0
      have hsplit : ∀ d : (Fin n →₀ ℕ) → ℝ,
          ∑ k ∈ Finset.range (m + 1 + 1), (1 / (k.factorial : ℝ)) * multiConvPow d k γ =
            d γ + ∑ j ∈ Finset.range m,
              (1 / ((j + 2).factorial : ℝ)) * multiConvPow d (j + 2) γ := by
        intro d
        have hγ_ne : γ ≠ 0 := fun hc ↦ by rw [hc] at hγM; simp at hγM
        let fn : ℕ → ℝ := fun k ↦ (1 / (k.factorial : ℝ)) * multiConvPow d k γ
        change ∑ k ∈ Finset.range (m + 1 + 1), fn k = _
        rw [Finset.sum_range_succ' fn (m + 1), Finset.sum_range_succ' (fun k ↦ fn (k + 1)) m]
        dsimp only [fn]
        rw [multiConvPow_zero, Pi.single_eq_of_ne hγ_ne, mul_zero, add_zero, Nat.zero_add,
          Nat.factorial_one, Nat.cast_one, div_one, one_mul, multiConvPow_one, add_comm]
      rw [hsplit d₁, hsplit d₂] at h1
      have htail : ∑ j ∈ Finset.range m, (1 / ((j + 2).factorial : ℝ)) * multiConvPow d₁ (j + 2) γ =
          ∑ j ∈ Finset.range m, (1 / ((j + 2).factorial : ℝ)) * multiConvPow d₂ (j + 2) γ :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [multiConvPow_congr_of_lt hd₁ hd₂ (fun β hβ ↦ ih _ hβ β rfl) (by omega) hγM.le]
      linarith

/-- The commutative group carrier $\mathfrak{D}_c = \{\sum_\alpha q_\alpha \partial^\alpha \mid
q_\alpha \in \mathbb{R},\, q_0 = 1\}$ of unital constant-coefficient differential operators. -/
def constDiffGroupSet (n : ℕ) : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  {T | ∃ q : (Fin n →₀ ℕ) → ℝ, q 0 = 1 ∧ T = constDiffOp q}

theorem constDiffGroupSet_def (n : ℕ) :
    constDiffGroupSet n = {T | ∃ q : (Fin n →₀ ℕ) → ℝ, q 0 = 1 ∧ T = constDiffOp q} := by rfl

@[simp, grind =]
theorem mem_constDiffGroupSet_iff {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    T ∈ constDiffGroupSet n ↔ ∃ q : (Fin n →₀ ℕ) → ℝ, q 0 = 1 ∧ T = constDiffOp q := by rfl

theorem one_mem_constDiffGroupSet :
    (1 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) ∈ constDiffGroupSet n :=
  ⟨Pi.single 0 1, by simp, constDiffOp_single_zero_one.symm⟩

theorem mul_mem_constDiffGroupSet {T₁ T₂ : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hT₁ : T₁ ∈ constDiffGroupSet n) (hT₂ : T₂ ∈ constDiffGroupSet n) :
    T₁ * T₂ ∈ constDiffGroupSet n := by
  rcases hT₁ with ⟨q₁, hq₁, rfl⟩; rcases hT₂ with ⟨q₂, hq₂, rfl⟩
  refine ⟨multiConv q₁ q₂, ?_, constDiffOp_mul q₁ q₂⟩
  have hIic0 : Finset.Iic (0 : Fin n →₀ ℕ) = {0} := by ext α; simp
  simp [multiConv_apply, hIic0, hq₁, hq₂]

/-- The commutative Lie algebra carrier $\mathfrak{d}_c = \{\sum_{\alpha \neq 0} d_\alpha
\partial^\alpha \mid d_\alpha \in \mathbb{R}\}$ of constant-coefficient differential operators
without zero-order term. -/
def constDiffLieAlgSet (n : ℕ) : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  {A | ∃ d : (Fin n →₀ ℕ) → ℝ, d 0 = 0 ∧ A = constDiffOp d}

theorem constDiffLieAlgSet_def (n : ℕ) :
    constDiffLieAlgSet n = {A | ∃ d : (Fin n →₀ ℕ) → ℝ, d 0 = 0 ∧ A = constDiffOp d} := by rfl

@[simp, grind =]
theorem mem_constDiffLieAlgSet_iff {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ constDiffLieAlgSet n ↔ ∃ d : (Fin n →₀ ℕ) → ℝ, d 0 = 0 ∧ A = constDiffOp d := by rfl

/-- Every operator in $\mathfrak{d}_c$ belongs to $\mathfrak{g}$ (`polyExpGenSet n`). -/
theorem constDiffLieAlgSet_subset_polyExpGenSet {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : A ∈ constDiffLieAlgSet n) : A ∈ polyExpGenSet n := by
  rcases hA with ⟨d, _, rfl⟩; exact constDiffOp_mem_polyExpGenSet d

theorem zero_mem_constDiffLieAlgSet :
    (0 : Module.End ℝ (MvPolynomial (Fin n) ℝ)) ∈ constDiffLieAlgSet n :=
  ⟨0, rfl, constDiffOp_zero.symm⟩

theorem add_mem_constDiffLieAlgSet {A₁ A₂ : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (h₁ : A₁ ∈ constDiffLieAlgSet n) (h₂ : A₂ ∈ constDiffLieAlgSet n) :
    A₁ + A₂ ∈ constDiffLieAlgSet n := by
  rcases h₁ with ⟨d₁, hd₁, rfl⟩; rcases h₂ with ⟨d₂, hd₂, rfl⟩
  exact ⟨d₁ + d₂, by simp [hd₁, hd₂], (constDiffOp_add d₁ d₂).symm⟩

theorem smul_mem_constDiffLieAlgSet (r : ℝ) {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : A ∈ constDiffLieAlgSet n) : r • A ∈ constDiffLieAlgSet n := by
  rcases hA with ⟨d, hd, rfl⟩; exact ⟨r • d, by simp [hd], (constDiffOp_smul r d).symm⟩

/-- For every $A \in \mathfrak{d}_c$ and $t \in \mathbb{R}$, the exponential $e^{t A}$ lies in
$\mathfrak{D}_c$. -/
theorem polyExpSemigroup_mem_constDiffGroupSet {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : A ∈ constDiffLieAlgSet n)
    (hAg : A ∈ polyExpGenSet n := constDiffLieAlgSet_subset_polyExpGenSet hA) (t : ℝ) :
    polyExpSemigroup A hAg t ∈ constDiffGroupSet n := by
  rcases hA with ⟨d, hd0, rfl⟩
  exact ⟨expConstSeq (t • d), expConstSeq_zero_index _,
    polyExpSemigroup_constDiffOp_of_zero hd0 hAg t⟩

theorem polyExp_mem_constDiffGroupSet {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    (hA : A ∈ constDiffLieAlgSet n)
    (hAg : A ∈ polyExpGenSet n := constDiffLieAlgSet_subset_polyExpGenSet hA) :
    polyExp A hAg ∈ constDiffGroupSet n := by
  rw [← polyExpSemigroup_one A hAg]; exact polyExpSemigroup_mem_constDiffGroupSet hA hAg 1

end ConstantCoeffAlgebra

/-! ### Measure convolution, $\mathfrak{D}_{c,+}$, and $\mathfrak{d}_{c,+}$ -/

section ConstPosSetsAndMeasureConv

variable {n : ℕ}

/-- A Borel measure $\mu$ on `EuclideanSpace ℝ (Fin n)` is a constant-coefficient representing
measure for a linear operator $T$ if $T = \sum_\alpha q_\alpha \partial^\alpha$ and $\mu$ represents
the $\mathbb{R}^n$-moment sequence $(\alpha!\, q_\alpha)_{\alpha \in \mathbb{N}_0^n}$. -/
def IsConstDiffRepresentingMeasure (T : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ q : (Fin n →₀ ℕ) → ℝ, T = constDiffOp q ∧
    IsKMomentRepresentingMeasure Set.univ (fun α ↦ (multiFactorial α : ℝ) * q α) μ

theorem isConstDiffRepresentingMeasure_def (T : Module.End ℝ (MvPolynomial (Fin n) ℝ))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsConstDiffRepresentingMeasure T μ ↔ ∃ q : (Fin n →₀ ℕ) → ℝ, T = constDiffOp q ∧
      IsKMomentRepresentingMeasure Set.univ (fun α ↦ (multiFactorial α : ℝ) * q α) μ := by rfl

@[simp, grind =]
theorem isConstDiffRepresentingMeasure_iff {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsConstDiffRepresentingMeasure T μ ↔ ∃ q : (Fin n →₀ ℕ) → ℝ, T = constDiffOp q ∧
      IsKMomentRepresentingMeasure Set.univ (fun α ↦ (multiFactorial α : ℝ) * q α) μ := by rfl

@[grind =]
theorem isConstDiffRepresentingMeasure_constDiffOp_iff (q : (Fin n →₀ ℕ) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsConstDiffRepresentingMeasure (constDiffOp q) μ ↔
      IsKMomentRepresentingMeasure Set.univ (fun α ↦ (multiFactorial α : ℝ) * q α) μ :=
  ⟨fun ⟨_, hq', hμ⟩ ↦ constDiffOp_inj.mp hq' ▸ hμ, fun hμ ↦ ⟨q, rfl, hμ⟩⟩

/-- Any representing measure of an operator $T \in \mathfrak{D}_c$ ($q_0 = 1$) is a probability
measure. -/
theorem IsConstDiffRepresentingMeasure.isProbabilityMeasure
    {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hT : T ∈ constDiffGroupSet n) (hμ : IsConstDiffRepresentingMeasure T μ) :
    IsProbabilityMeasure μ := by
  rcases hT with ⟨q, hq0, rfl⟩
  rw [isConstDiffRepresentingMeasure_constDiffOp_iff] at hμ
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have h0 := hμ.eq_integral 0
  simp only [multiFactorial_zero, Nat.cast_one, hq0, euclidMonomialEval_def, Finsupp.coe_zero,
    Pi.zero_apply, pow_zero, Finset.prod_const_one, integral_const, smul_eq_mul, mul_one] at h0
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp (by simpa [measureReal_def] using h0.symm)⟩

private lemma euclidMonomialEval_add_div_factorial (γ : Fin n →₀ ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclidMonomialEval γ (x + y) / (multiFactorial γ : ℝ) = ∑ α ∈ Finset.Iic γ,
      (euclidMonomialEval (γ - α) x / (multiFactorial (γ - α) : ℝ)) *
        (euclidMonomialEval α y / (multiFactorial α : ℝ)) := by
  have hfac : (multiFactorial γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero γ)
  have htaylor := eval_add_euclideanSpace_eq_sum_multiPDeriv (monomial γ (1 : ℝ)) x y
  have hsupp : (monomial γ (1 : ℝ)).support.biUnion Finset.Iic = Finset.Iic γ := by
    rw [support_monomial, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim,
      Finset.singleton_biUnion]
  rw [eval_monomial_eq_mul_euclidMonomialEval, one_mul, hsupp] at htaylor
  rw [htaylor, Finset.sum_div]; refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [multiPDeriv_monomial_div_of_le (Finset.mem_Iic.mp hα) 1, mul_one,
    eval_monomial_eq_mul_euclidMonomialEval, ← euclidMonomialEval_apply α y]
  have hfac_sub : (multiFactorial (γ - α) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_ne_zero (γ - α))
  have hfac_α : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  field_simp [hfac, hfac_sub, hfac_α]

/-- Convolution of representing measures corresponds to multiplication of constant-coefficient
differential operators (i.e. multi-index Cauchy convolution of coefficients). -/
theorem constDiffOp_representingMeasure_conv {q₁ q₂ : (Fin n →₀ ℕ) → ℝ}
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ₁ : IsKMomentRepresentingMeasure Set.univ (fun α ↦ (multiFactorial α : ℝ) * q₁ α) μ₁)
    (hμ₂ : IsKMomentRepresentingMeasure Set.univ (fun α ↦ (multiFactorial α : ℝ) * q₂ α) μ₂) :
    IsKMomentRepresentingMeasure Set.univ
      (fun γ ↦ (multiFactorial γ : ℝ) * multiConv q₁ q₂ γ) (μ₁ ∗ μ₂) := by
  have : IsFiniteMeasure μ₁ := hμ₁.isFiniteMeasure
  have : IsFiniteMeasure μ₂ := hμ₂.isFiniteMeasure
  rw [isKMomentRepresentingMeasure_iff]; refine ⟨subset_univ _, fun γ ↦ ?_⟩
  rw [IntegrableOn, setIntegral_univ, Measure.restrict_univ]
  have hfac : (multiFactorial γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero γ)
  have hdecomp : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      euclidMonomialEval γ (p.1 + p.2)) = fun p ↦ (multiFactorial γ : ℝ) * ∑ α ∈ Finset.Iic γ,
        (euclidMonomialEval (γ - α) p.1 / (multiFactorial (γ - α) : ℝ)) *
          (euclidMonomialEval α p.2 / (multiFactorial α : ℝ)) := by
    ext ⟨x, y⟩; have := euclidMonomialEval_add_div_factorial γ x y
    rwa [div_eq_iff hfac, mul_comm] at this
  have hint_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        euclidMonomialEval γ (p.1 + p.2)) (μ₁.prod μ₂) := by
    rw [hdecomp]; refine (integrable_finsetSum _ fun α _ ↦ ?_).const_mul _
    exact ((hμ₁.integrable (γ - α)).div_const _).mul_prod ((hμ₂.integrable α).div_const _)
  have hadd_meas : AEMeasurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) (μ₁.prod μ₂) :=
    (continuous_fst.add continuous_snd).measurable.aemeasurable
  have hint_conv : Integrable (euclidMonomialEval γ) (μ₁ ∗ μ₂) :=
    (integrable_map_measure (continuous_euclidMonomialEval γ).aestronglyMeasurable hadd_meas).mpr
      hint_prod
  refine ⟨hint_conv, ?_⟩
  change (multiFactorial γ : ℝ) * multiConv q₁ q₂ γ =
    ∫ z, euclidMonomialEval γ z ∂((μ₁.prod μ₂).map (fun p ↦ p.1 + p.2))
  rw [integral_map hadd_meas (continuous_euclidMonomialEval γ).aestronglyMeasurable,
    hdecomp, integral_const_mul]; congr 1
  rw [integral_finsetSum _ fun α _ ↦
    ((hμ₁.integrable (γ - α)).div_const _).mul_prod ((hμ₂.integrable α).div_const _),
    multiConv_comm, multiConv_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hfac_sub : (multiFactorial (γ - α) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiFactorial_ne_zero (γ - α))
  have hfac_α : (multiFactorial α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
  rw [integral_prod_mul (fun x ↦ euclidMonomialEval (γ - α) x / (multiFactorial (γ - α) : ℝ))
      (fun y ↦ euclidMonomialEval α y / (multiFactorial α : ℝ)),
    integral_div, integral_div, ← hμ₁.eq_integral (γ - α),
    ← hμ₂.eq_integral α, mul_div_cancel_left₀ _ hfac_sub, mul_div_cancel_left₀ _ hfac_α, mul_comm]

/-- The Dirac measure at $0$ represents the identity constant-coefficient operator `1`. -/
theorem isKMomentRepresentingMeasure_dirac_zero :
    IsKMomentRepresentingMeasure Set.univ
      (fun α : Fin n →₀ ℕ ↦ (multiFactorial α : ℝ) * (Pi.single 0 1 : (Fin n →₀ ℕ) → ℝ) α)
      (Measure.dirac 0) := by
  rw [isKMomentRepresentingMeasure_iff]; refine ⟨subset_univ _, fun α ↦ ?_⟩
  rw [IntegrableOn, setIntegral_univ, Measure.restrict_univ]
  refine ⟨integrable_dirac (by simp), ?_⟩; rw [integral_dirac]
  by_cases hα : α = 0
  · subst hα; simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hall; push Not at hall; exact hα (Finsupp.ext hall)
    rw [Pi.single_eq_of_ne hα, mul_zero, euclidMonomialEval_apply,
      Finset.prod_eq_zero (Finset.mem_univ i)]; simp [zero_pow hi]

/-- Iterated measure convolution $\mu^{\ast m}$ represents the $m$-th power of a unital
constant-coefficient differential operator. -/
theorem constDiffOp_representingMeasure_convolutionPower {q : (Fin n →₀ ℕ) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsKMomentRepresentingMeasure Set.univ (fun α ↦ (multiFactorial α : ℝ) * q α) μ) (m : ℕ) :
    IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * multiConvPow q m α) (μ.convolutionPower m) := by
  induction m with
  | zero => rw [Measure.convolutionPower_zero, multiConvPow_zero]
            exact isKMomentRepresentingMeasure_dirac_zero
  | succ m ih => rw [Measure.convolutionPower_succ, multiConvPow_succ]
                 exact constDiffOp_representingMeasure_conv ih hμ

/-- The set $\mathfrak{D}_{c,+} = \{T \in \mathfrak{D}_c \mid T \text{ is a positivity preserver}\}$
of constant-coefficient positivity preservers. -/
def constPosPreserverSet (n : ℕ) : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  {T ∈ constDiffGroupSet n | IsPositivityPreserver T}

theorem constPosPreserverSet_def (n : ℕ) :
    constPosPreserverSet n = {T ∈ constDiffGroupSet n | IsPositivityPreserver T} := by rfl

@[simp, grind =]
theorem mem_constPosPreserverSet_iff {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    T ∈ constPosPreserverSet n ↔ T ∈ constDiffGroupSet n ∧ IsPositivityPreserver T := by rfl

/-- An operator $T \in \mathfrak{D}_c$ belongs to $\mathfrak{D}_{c,+}$ if and only if $T$ admits a
constant-coefficient representing probability measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem mem_constPosPreserverSet_iff_exists_representingMeasure
    {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hT : T ∈ constDiffGroupSet n) :
    T ∈ constPosPreserverSet n ↔ ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure μ ∧ IsConstDiffRepresentingMeasure T μ := by
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun ⟨μ, _, q, hTq, hμ⟩ ↦ ⟨hT, ?_⟩⟩
  · rcases hT with ⟨q, hq0, rfl⟩
    rw [constDiffOp_def, isPositivityPreserver_diffSeriesOp_C_iff, isKMomentSequence_iff] at hpos
    obtain ⟨μ, hμ⟩ := hpos
    have hrep := (isConstDiffRepresentingMeasure_constDiffOp_iff q μ).mpr hμ
    exact ⟨μ, hrep.isProbabilityMeasure ⟨q, hq0, rfl⟩, hrep⟩
  · rw [hTq, constDiffOp_def, isPositivityPreserver_diffSeriesOp_C_iff, isKMomentSequence_iff]
    exact ⟨μ, hμ⟩

/-- The cone $\mathfrak{d}_{c,+} = \{A \in \mathfrak{d}_c \mid \forall t \ge 0,\,
\exp(t A) \in \mathfrak{D}_{c,+}\}$ of generators of constant-coefficient positivity preservers. -/
def constPosGeneratorSet (n : ℕ) : Set (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  {A : Module.End ℝ (MvPolynomial (Fin n) ℝ) | ∃ hA : A ∈ constDiffLieAlgSet n,
    ∀ t : ℝ, 0 ≤ t →
      polyExpSemigroup A (constDiffLieAlgSet_subset_polyExpGenSet hA) t ∈ constPosPreserverSet n}

theorem constPosGeneratorSet_def (n : ℕ) : constPosGeneratorSet n =
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ) | ∃ hA : A ∈ constDiffLieAlgSet n,
      ∀ t : ℝ, 0 ≤ t → polyExpSemigroup A (constDiffLieAlgSet_subset_polyExpGenSet hA) t ∈
        constPosPreserverSet n} := by rfl

@[simp, grind =]
theorem mem_constPosGeneratorSet_iff {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ constPosGeneratorSet n ↔ ∃ hA : A ∈ constDiffLieAlgSet n, ∀ t : ℝ, 0 ≤ t →
      polyExpSemigroup A (constDiffLieAlgSet_subset_polyExpGenSet hA) t ∈
        constPosPreserverSet n := by rfl

/-- An operator $A$ belongs to $\mathfrak{d}_{c,+}$ if and only if $A \in \mathfrak{d}_c$ and $A$
is a generator of an $\mathbb{R}^n$-positivity-preserving semigroup. -/
theorem mem_constPosGeneratorSet_iff_isPositivitySemigroupGenerator
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ constPosGeneratorSet n ↔ A ∈ constDiffLieAlgSet n ∧ IsPositivitySemigroupGenerator A :=
  ⟨fun ⟨hA, hsem⟩ ↦ ⟨hA, (isPositivitySemigroupGenerator_iff_of_mem
      (constDiffLieAlgSet_subset_polyExpGenSet hA)).mpr fun t ht ↦ (hsem t ht).2⟩,
    fun ⟨hA, hgen⟩ ↦ ⟨hA, fun t ht ↦ ⟨polyExpSemigroup_mem_constDiffGroupSet hA _ t,
      (isPositivitySemigroupGenerator_iff_of_mem
        (constDiffLieAlgSet_subset_polyExpGenSet hA)).mp hgen t ht⟩⟩⟩

/-- Predicate stating that a constant-coefficient operator $T$ admits an infinitely divisible
representing measure on `EuclideanSpace ℝ (Fin n)`. -/
def HasInfDivRepresentingMeasure (T : Module.End ℝ (MvPolynomial (Fin n) ℝ)) : Prop :=
  ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
    ProbabilityTheory.IsInfinitelyDivisible μ ∧ IsConstDiffRepresentingMeasure T μ

theorem hasInfDivRepresentingMeasure_def (T : Module.End ℝ (MvPolynomial (Fin n) ℝ)) :
    HasInfDivRepresentingMeasure T ↔ ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      ProbabilityTheory.IsInfinitelyDivisible μ ∧ IsConstDiffRepresentingMeasure T μ := by rfl

@[simp, grind =]
theorem hasInfDivRepresentingMeasure_iff {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    HasInfDivRepresentingMeasure T ↔ ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      ProbabilityTheory.IsInfinitelyDivisible μ ∧ IsConstDiffRepresentingMeasure T μ := by rfl

end ConstPosSetsAndMeasureConv

/-! ### Weak-limit uniform-$L^2$ moment convergence and Prokhorov divisibility -/

section WeakMomentLimitAndProkhorov

variable {n : ℕ}

private def clampBCF (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f) (R : ℝ) :
    BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max (-R) (min R (f x)), continuous_const.max (continuous_const.min hf)⟩ (2 * |R|)
    (fun x y ↦ by
      have hb : ∀ z, |max (-R) (min R (f z))| ≤ |R| := fun z ↦ by
        rcases le_or_gt 0 R with hR | hR
        · rw [abs_of_nonneg hR, abs_le]
          exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        · rw [max_eq_left ((min_le_left R (f z)).trans (by linarith)), abs_neg]
      calc dist (max (-R) (min R (f x))) (max (-R) (min R (f y)))
        _ ≤ |max (-R) (min R (f x))| + |max (-R) (min R (f y))| := dist_le_norm_add_norm _ _
        _ ≤ |R| + |R| := add_le_add (hb x) (hb y)
        _ = 2 * |R| := by ring)

private lemma abs_sub_clampBCF_le {f : EuclideanSpace ℝ (Fin n) → ℝ} {hf : Continuous f}
    {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin n)) :
    |f x - clampBCF f hf R x| ≤ (f x) ^ 2 / R := by
  change |f x - max (-R) (min R (f x))| ≤ (f x) ^ 2 / R
  by_cases hle : |f x| ≤ R
  · rcases abs_le.mp hle with ⟨hlow, hhigh⟩
    rw [min_eq_right hhigh, max_eq_right hlow, sub_self, abs_zero]; positivity
  · push Not at hle
    have hdiff : |f x - max (-R) (min R (f x))| ≤ |f x| := by
      rcases le_total 0 (f x) with hpos | hneg
      · have hfx : R < f x := by rwa [abs_of_nonneg hpos] at hle
        rw [min_eq_left hfx.le, max_eq_right (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg hpos]; linarith
      · have hfx : f x < -R := by rw [abs_of_nonpos hneg] at hle; linarith
        rw [min_eq_right (by linarith), max_eq_left hfx.le, abs_of_nonpos (by linarith),
          abs_of_nonpos hneg]; linarith
    calc |f x - max (-R) (min R (f x))| ≤ |f x| * 1 := by linarith
      _ ≤ |f x| * (|f x| / R) :=
          mul_le_mul_of_nonneg_left ((one_le_div hR).mpr hle.le) (abs_nonneg _)
      _ = (f x) ^ 2 / R := by rw [← mul_div_assoc, ← sq, sq_abs]

/-- Squaring `euclidMonomialEval α` doubles the multi-index to `α + α`. -/
theorem euclidMonomialEval_sq (α : Fin n →₀ ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (euclidMonomialEval α x) ^ 2 = euclidMonomialEval (α + α) x := by
  rw [sq, euclidMonomialEval_add]

/-- Squared Euclidean norm expressed as a sum of quadratic monomial evaluations. -/
theorem norm_sq_eq_sum_euclidMonomialEval (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, euclidMonomialEval (Finsupp.single i 2) x := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, euclidMonomialEval_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; rw [Finsupp.single_eq_of_ne hji, pow_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Uniform-$L^2$ weak-limit moment transfer: if finite measures $\sigma_k$ represent $\mathbb{R}^n$
moment sequences $s_k$ converging pointwise to $s$ and $\sigma_k \to \mu_0$ against bounded
continuous functions, then $\mu_0$ represents $s$. -/
theorem isKMomentRepresentingMeasure_of_weak_limit
    {s_seq : ℕ → (Fin n →₀ ℕ) → ℝ} {s : (Fin n →₀ ℕ) → ℝ}
    {σ : ℕ → Measure (EuclideanSpace ℝ (Fin n))} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ₀]
    (hrep_σ : ∀ k, IsKMomentRepresentingMeasure Set.univ (s_seq k) (σ k))
    (hweak : ∀ g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ,
      Tendsto (fun k ↦ ∫ x, g x ∂(σ k)) atTop (𝓝 (∫ x, g x ∂μ₀)))
    (hmom_lim : ∀ α : Fin n →₀ ℕ, Tendsto (fun k ↦ s_seq k α) atTop (𝓝 (s α))) :
    IsKMomentRepresentingMeasure Set.univ s μ₀ := by
  have hfin_σ : ∀ k, IsFiniteMeasure (σ k) := fun k ↦ (hrep_σ k).isFiniteMeasure
  have hint_sq_μ₀ : ∀ α : Fin n →₀ ℕ, Integrable (fun x ↦ (euclidMonomialEval α x) ^ 2) μ₀ ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ k, s_seq k (α + α) ≤ B := fun α ↦ by
    obtain ⟨B', hB'⟩ := (hmom_lim (α + α)).bddAbove_range
    let B := max 0 B'
    have hB : ∀ k, s_seq k (α + α) ≤ B :=
      fun k ↦ (hB' (mem_range_self k)).trans (le_max_right 0 B')
    let f := euclidMonomialEval α
    have hf : Continuous f := continuous_euclidMonomialEval α
    let gm : ℕ → BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ :=
      fun m ↦ clampBCF (fun x ↦ (f x) ^ 2) (hf.pow 2) (m : ℝ)
    have hgm_eq : ∀ (m : ℕ) (x : EuclideanSpace ℝ (Fin n)), gm m x = min (m : ℝ) ((f x) ^ 2) :=
      fun m x ↦ max_eq_right ((neg_nonpos.mpr (Nat.cast_nonneg m)).trans
        (le_min (Nat.cast_nonneg m) (sq_nonneg _)))
    have hgm_int_le : ∀ m : ℕ, ∫ x, gm m x ∂μ₀ ≤ B := fun m ↦ by
      refine le_of_tendsto' (hweak (gm m)) fun k ↦ ?_
      have : IsFiniteMeasure (σ k) := hfin_σ k
      calc ∫ x, gm m x ∂(σ k)
        _ ≤ ∫ x, euclidMonomialEval (α + α) x ∂(σ k) :=
            integral_mono ((gm m).integrable (μ := σ k)) ((hrep_σ k).integrable (α + α))
              fun x ↦ by rw [hgm_eq, ← euclidMonomialEval_sq]; exact min_le_right _ _
        _ = s_seq k (α + α) := ((hrep_σ k).eq_integral (α + α)).symm
        _ ≤ B := hB k
    have hlint_le : ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂μ₀ ≤ ENNReal.ofReal B := by
      let hm : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun m x ↦ ENNReal.ofReal (gm m x)
      have hsup : ∀ x, ENNReal.ofReal ((f x) ^ 2) = ⨆ m : ℕ, hm m x := fun x ↦ by
        apply le_antisymm
        · obtain ⟨m, hfm⟩ := exists_nat_ge ((f x) ^ 2)
          refine le_trans ?_ (le_iSup (fun m : ℕ ↦ hm m x) m)
          dsimp [hm]; rw [hgm_eq, min_eq_right hfm]
        · exact iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (by rw [hgm_eq]; exact min_le_right _ _)
      have hmeas : ∀ m, AEMeasurable (hm m) μ₀ :=
        fun m ↦ (ENNReal.measurable_ofReal.comp (gm m).continuous.measurable).aemeasurable
      simp_rw [hsup]
      rw [lintegral_iSup' hmeas (Filter.Eventually.of_forall fun x m₁ m₂ hm_le ↦
        ENNReal.ofReal_le_ofReal (by
          rw [hgm_eq, hgm_eq]; exact min_le_min_right _ (by exact_mod_cast hm_le)))]
      refine iSup_le fun m ↦ ?_; dsimp [hm]
      rw [← ofReal_integral_eq_lintegral_ofReal ((gm m).integrable (μ := μ₀))
        (Filter.Eventually.of_forall fun x ↦ by
          rw [hgm_eq]; exact le_min (Nat.cast_nonneg m) (sq_nonneg _))]
      exact ENNReal.ofReal_le_ofReal (hgm_int_le m)
    refine ⟨⟨(hf.pow 2).aestronglyMeasurable, ?_⟩, B, le_max_left 0 B', hB⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ sq_nonneg (f x))]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  rw [isKMomentRepresentingMeasure_iff]; refine ⟨subset_univ _, fun α ↦ ?_⟩
  rw [IntegrableOn, setIntegral_univ, Measure.restrict_univ]
  obtain ⟨hint_sq, B, hB0, hB⟩ := hint_sq_μ₀ α
  let f := euclidMonomialEval α
  have hf : Continuous f := continuous_euclidMonomialEval α
  have hint_f : Integrable f μ₀ :=
    Integrable.mono' ((integrable_const (1 : ℝ)).add hint_sq) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_abs (f x), abs_nonneg (f x)])
  refine ⟨hint_f, ?_⟩; symm
  refine eq_of_forall_dist_le fun ε hε ↦ ?_; rw [Real.dist_eq]
  let M := B + max 0 (∫ x, (f x) ^ 2 ∂μ₀) + 1
  have hM_pos : 0 < M := by positivity
  let R := 4 * M / ε
  have hR_pos : 0 < R := div_pos (by positivity) hε
  have hMR : M / R = ε / 4 := by dsimp [R]; field_simp [hM_pos.ne', hε.ne']
  have htail_μ₀ : |∫ x, f x ∂μ₀ - ∫ x, clampBCF f hf R x ∂μ₀| ≤ ε / 4 := by
    rw [← integral_sub hint_f ((clampBCF f hf R).integrable (μ := μ₀))]
    calc |∫ x, (f x - clampBCF f hf R x) ∂μ₀|
      _ ≤ ∫ x, |f x - clampBCF f hf R x| ∂μ₀ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (f x) ^ 2 / R ∂μ₀ := integral_mono
          (hint_f.sub ((clampBCF f hf R).integrable (μ := μ₀))).abs (hint_sq.div_const R)
          (abs_sub_clampBCF_le hR_pos)
      _ = (∫ x, (f x) ^ 2 ∂μ₀) / R := integral_div R _
      _ ≤ M / R := div_le_div_of_nonneg_right
          (by have := le_max_right 0 (∫ x, (f x) ^ 2 ∂μ₀); dsimp [M]; linarith) hR_pos.le
      _ = ε / 4 := hMR
  have htail_σ : ∀ k, |s_seq k α - ∫ x, clampBCF f hf R x ∂(σ k)| ≤ ε / 4 := fun k ↦ by
    have : IsFiniteMeasure (σ k) := hfin_σ k
    have hint_fk : Integrable f (σ k) := (hrep_σ k).integrable α
    have hint_sqk : Integrable (fun x ↦ (f x) ^ 2) (σ k) := by
      dsimp only [f]; simp_rw [euclidMonomialEval_sq]; exact (hrep_σ k).integrable (α + α)
    rw [(hrep_σ k).eq_integral α, ← integral_sub hint_fk ((clampBCF f hf R).integrable (μ := σ k))]
    calc |∫ x, (f x - clampBCF f hf R x) ∂(σ k)|
      _ ≤ ∫ x, |f x - clampBCF f hf R x| ∂(σ k) := abs_integral_le_integral_abs
      _ ≤ ∫ x, (f x) ^ 2 / R ∂(σ k) := integral_mono
          (hint_fk.sub ((clampBCF f hf R).integrable (μ := σ k))).abs (hint_sqk.div_const R)
          (abs_sub_clampBCF_le hR_pos)
      _ = s_seq k (α + α) / R := by
          rw [integral_div R _]; dsimp only [f]
          simp_rw [euclidMonomialEval_sq, ← (hrep_σ k).eq_integral (α + α)]
      _ ≤ M / R := div_le_div_of_nonneg_right
          (by have := hB k; have := le_max_left 0 (∫ x, (f x) ^ 2 ∂μ₀); dsimp [M]; linarith)
          hR_pos.le
      _ = ε / 4 := hMR
  have hev₁ := (Metric.tendsto_nhds.mp (hweak (clampBCF f hf R))) (ε / 4) (by positivity)
  have hev₂ := (Metric.tendsto_nhds.mp (hmom_lim α)) (ε / 4) (by positivity)
  obtain ⟨k, hk₁, hk₂⟩ := (hev₁.and hev₂).exists
  rw [Real.dist_eq] at hk₁ hk₂; have htk := htail_σ k
  rw [abs_le] at htail_μ₀ htk ⊢; rw [abs_lt] at hk₁ hk₂; constructor <;> linarith

/-- Weak convergence against bounded continuous functions implies pointwise convergence of
characteristic functions. -/
theorem tendsto_charFun_of_weak_limit
    {σ : ℕ → Measure (EuclideanSpace ℝ (Fin n))} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    [∀ k, IsFiniteMeasure (σ k)] [IsFiniteMeasure μ₀]
    (hweak : ∀ g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ,
      Tendsto (fun k ↦ ∫ x, g x ∂(σ k)) atTop (𝓝 (∫ x, g x ∂μ₀)))
    (u : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ charFun (σ k) u) atTop (𝓝 (charFun μ₀ u)) := by
  let fc : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.cos ⟪x, u⟫
  let fs : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ Real.sin ⟪x, u⟫
  let gc := clampBCF fc (Real.continuous_cos.comp (continuous_id.inner continuous_const)) 1
  let gs := clampBCF fs (Real.continuous_sin.comp (continuous_id.inner continuous_const)) 1
  have hgc_eq : ∀ x, gc x = fc x := fun x ↦ by
    rcases abs_le.mp (Real.abs_cos_le_one ⟪x, u⟫) with ⟨h₁, h₂⟩
    exact (congrArg (max (-1)) (min_eq_right h₂)).trans (max_eq_right h₁)
  have hgs_eq : ∀ x, gs x = fs x := fun x ↦ by
    rcases abs_le.mp (Real.abs_sin_le_one ⟪x, u⟫) with ⟨h₁, h₂⟩
    exact (congrArg (max (-1)) (min_eq_right h₂)).trans (max_eq_right h₁)
  have hchar_eq {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ] :
      charFun μ u = ((∫ x, gc x ∂μ : ℝ) : ℂ) + ((∫ x, gs x ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [charFun_apply]
    have hexp : (fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp ((⟪x, u⟫ : ℂ) * Complex.I)) =
        fun x ↦ (gc x : ℂ) + (gs x : ℂ) * Complex.I := funext fun x ↦ by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hgc_eq, hgs_eq]
    have h1 : Integrable (fun x ↦ (gc x : ℂ)) μ := (gc.integrable (μ := μ)).ofReal
    have h2 : Integrable (fun x ↦ (gs x : ℂ) * Complex.I) μ :=
      ((gs.integrable (μ := μ)).ofReal).mul_const Complex.I
    rw [hexp, integral_add h1 h2, integral_complex_ofReal, integral_mul_const,
      integral_complex_ofReal]
  simp_rw [hchar_eq]
  exact ((Complex.continuous_ofReal.tendsto _).comp (hweak gc)).add
    (((Complex.continuous_ofReal.tendsto _).comp (hweak gs)).mul tendsto_const_nhds)

/-- Iterated convolution power of `expConstSeq c` (when $c_0 = 0$) scales the exponent by $m$. -/
theorem multiConvPow_expConstSeq {c : (Fin n →₀ ℕ) → ℝ} (hc0 : c 0 = 0) (m : ℕ) :
    multiConvPow (expConstSeq c) m = expConstSeq ((m : ℝ) • c) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [multiConvPow_succ, ih, ← expConstSeq_add (by simp [hc0]) hc0, Nat.cast_succ, add_smul,
        one_smul]

private lemma convolutionPower_mul (μ : Measure (EuclideanSpace ℝ (Fin n))) [SFinite μ]
    (q m : ℕ) : (μ.convolutionPower q).convolutionPower m = μ.convolutionPower (q * m) := by
  induction m with
  | zero => simp [Measure.convolutionPower_zero]
  | succ m ih =>
      rw [Measure.convolutionPower_succ, ih, ← Measure.convolutionPower_add, Nat.mul_succ]

private lemma isTightMeasureSet_range_of_const_moment {s : (Fin n →₀ ℕ) → ℝ}
    {σ : ℕ → Measure (EuclideanSpace ℝ (Fin n))}
    (hrep : ∀ k, IsKMomentRepresentingMeasure Set.univ s (σ k)) :
    IsTightMeasureSet (Set.range σ) := by
  have hfin : ∀ k, IsFiniteMeasure (σ k) := fun k ↦ (hrep k).isFiniteMeasure
  let M := max 0 (∑ i : Fin n, s (Finsupp.single i 2))
  have hM0 : 0 ≤ M := le_max_left _ _
  have hint_norm_sq : ∀ k, Integrable (fun x ↦ ‖x‖ ^ 2) (σ k) ∧ ∫ x, ‖x‖ ^ 2 ∂(σ k) ≤ M := by
    intro k
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) =
        fun x ↦ ∑ i : Fin n, euclidMonomialEval (Finsupp.single i 2) x :=
      funext norm_sq_eq_sum_euclidMonomialEval
    refine ⟨heq ▸ integrable_finsetSum _ fun i _ ↦ (hrep k).integrable _, ?_⟩
    rw [heq, integral_finsetSum _ fun i _ ↦ (hrep k).integrable _]
    simp_rw [← (hrep k).eq_integral]; exact le_max_right _ _
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact ⟨Metric.closedBall 0 0, isCompact_closedBall 0 0, fun _ _ ↦ by simp⟩
  · let δ := ε.toReal
    have hδ : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
    let R := Real.sqrt (M / δ) + 1
    have hR : 0 < R := by positivity
    have hMR : M / R ^ 2 ≤ δ := by
      have hsq : M / δ ≤ R ^ 2 := by
        rw [← Real.sq_sqrt (div_nonneg hM0 hδ.le)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by dsimp [R]; linarith) 2
      rw [div_le_iff₀ (sq_pos_of_pos hR)]
      nlinarith [div_mul_cancel₀ M hδ.ne']
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, fun μ hμ ↦ ?_⟩
    rcases hμ with ⟨k, rfl⟩
    have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆
        {x | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2)} := fun x hx ↦ by
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR.le hx.le 2)
    have hmarkov : ENNReal.ofReal (R ^ 2) * σ k (Metric.closedBall 0 R)ᶜ ≤ ENNReal.ofReal M := by
      calc ENNReal.ofReal (R ^ 2) * σ k (Metric.closedBall 0 R)ᶜ
        _ ≤ ENNReal.ofReal (R ^ 2) * σ k {x | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖x‖ ^ 2)} :=
            mul_le_mul_right (measure_mono hsub) _
        _ ≤ ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(σ k) :=
            mul_meas_ge_le_lintegral₀ (f := fun x ↦ ENNReal.ofReal (‖x‖ ^ 2))
              (ENNReal.measurable_ofReal.comp (continuous_norm.pow 2).measurable).aemeasurable _
        _ = ENNReal.ofReal (∫ x, ‖x‖ ^ 2 ∂(σ k)) :=
            (ofReal_integral_eq_lintegral_ofReal (hint_norm_sq k).1
              (Filter.Eventually.of_forall fun x ↦ sq_nonneg ‖x‖)).symm
        _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (hint_norm_sq k).2
    have hR2_ne0 : ENNReal.ofReal (R ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hR)).ne'
    calc σ k (Metric.closedBall 0 R)ᶜ
      _ ≤ ENNReal.ofReal M / ENNReal.ofReal (R ^ 2) :=
          (ENNReal.le_div_iff_mul_le (Or.inl hR2_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
            (by rwa [mul_comm])
      _ = ENNReal.ofReal (M / R ^ 2) := (ENNReal.ofReal_div_of_pos (sq_pos_of_pos hR)).symm
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hMR
      _ = ε := ENNReal.ofReal_toReal hε_top

/-- For every generator $A \in \mathfrak{d}_{c,+}$ and every $t > 0$, $\exp(t A)$ admits an
infinitely divisible constant-coefficient representing probability measure on
`EuclideanSpace ℝ (Fin n)`. -/
theorem hasInfDivRepresentingMeasure_of_mem_constPosGeneratorSet
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} (hA : A ∈ constPosGeneratorSet n)
    (hAg : A ∈ polyExpGenSet n :=
      constDiffLieAlgSet_subset_polyExpGenSet (mem_constPosGeneratorSet_iff.mp hA).1)
    {t : ℝ} (ht : 0 < t) :
    HasInfDivRepresentingMeasure (polyExpSemigroup A hAg t) := by
  rcases hA with ⟨⟨d, hd0, rfl⟩, hsem⟩
  let hAg := constDiffOp_mem_polyExpGenSet d
  have hexp_rep : ∀ u : ℝ, 0 ≤ u → ∃ ν : Measure (EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure ν ∧ IsKMomentRepresentingMeasure Set.univ
        (fun α ↦ (multiFactorial α : ℝ) * expConstSeq (u • d) α) ν := fun u hu ↦ by
    have hpos := hsem u hu
    rw [polyExpSemigroup_constDiffOp_of_zero hd0 _ u] at hpos
    obtain ⟨ν, hprob, hrep⟩ := (mem_constPosPreserverSet_iff_exists_representingMeasure
      ⟨expConstSeq (u • d), expConstSeq_zero_index _, rfl⟩).mp hpos
    exact ⟨ν, hprob, (isConstDiffRepresentingMeasure_constDiffOp_iff _ _).mp hrep⟩
  let N : ℕ → ℕ := fun k ↦ (k + 1).factorial
  have hN_pos : ∀ k, 0 < N k := fun k ↦ Nat.factorial_pos (k + 1)
  choose ν hν_prob hν_rep using fun k : ℕ ↦
    hexp_rep (t / (N k : ℝ)) (div_nonneg ht.le (Nat.cast_nonneg _))
  let ρ : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦ (ν k).convolutionPower (N k)
  have hρ_prob : ∀ k, IsProbabilityMeasure (ρ k) := fun _ ↦ inferInstance
  have hρ_rep : ∀ k, IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * expConstSeq (t • d) α) (ρ k) := fun k ↦ by
    have hpow := constDiffOp_representingMeasure_convolutionPower (hν_rep k) (N k)
    have hsmul : ((N k : ℝ) • ((t / (N k : ℝ)) • d)) = t • d := by
      rw [smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hN_pos k).ne')]
    rwa [multiConvPow_expConstSeq (by simp [hd0]), hsmul] at hpow
  obtain ⟨μ₀, φ, hμ₀_fin, hφ_mono, _, hweak_μ₀⟩ := TauCeti.finite_measure_subseq_limit ρ 1
    (fun k ↦ by simp [measure_univ]) (isTightMeasureSet_range_of_const_moment hρ_rep)
  have hμ₀_rep_mom : IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * expConstSeq (t • d) α) μ₀ :=
    isKMomentRepresentingMeasure_of_weak_limit (fun k ↦ hρ_rep (φ k)) hweak_μ₀
      (fun _ ↦ tendsto_const_nhds)
  have hμ₀_const_rep :
      IsConstDiffRepresentingMeasure (polyExpSemigroup (constDiffOp d) hAg t) μ₀ := by
    rw [polyExpSemigroup_constDiffOp_of_zero hd0 hAg t,
      isConstDiffRepresentingMeasure_constDiffOp_iff]; exact hμ₀_rep_mom
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    hμ₀_const_rep.isProbabilityMeasure (polyExpSemigroup_mem_constDiffGroupSet ⟨d, hd0, rfl⟩ hAg t)
  refine ⟨μ₀, (ProbabilityTheory.isInfinitelyDivisible_iff μ₀).mpr ⟨hμ₀_prob, fun m hm ↦ ?_⟩,
    hμ₀_const_rep⟩
  let j : ℕ → ℕ := fun k ↦ φ (k + m)
  let q : ℕ → ℕ := fun k ↦ N (j k) / m
  have hqm : ∀ k, q k * m = N (j k) := fun k ↦ by
    have : k + m ≤ φ (k + m) := hφ_mono.id_le (k + m)
    exact Nat.div_mul_cancel
      (Nat.dvd_factorial hm (show m ≤ j k + 1 by change m ≤ φ (k + m) + 1; omega))
  let η : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦ (ν (j k)).convolutionPower (q k)
  have hη_prob : ∀ k, IsProbabilityMeasure (η k) := fun _ ↦ inferInstance
  have hη_rep : ∀ k, IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * expConstSeq ((t / (m : ℝ)) • d) α) (η k) := fun k ↦ by
    have hpow := constDiffOp_representingMeasure_convolutionPower (hν_rep (j k)) (q k)
    have hqk_pos : 0 < q k := by
      by_contra h0; push Not at h0; have := hN_pos (j k)
      rw [← hqm k, Nat.le_zero.mp h0, zero_mul] at this; omega
    have hsmul : ((q k : ℝ) • ((t / (N (j k) : ℝ)) • d)) = (t / (m : ℝ)) • d := by
      rw [smul_smul]; congr 1
      have hN_eq : (N (j k) : ℝ) = (q k : ℝ) * (m : ℝ) := by exact_mod_cast (hqm k).symm
      rw [hN_eq]; field_simp [(Nat.cast_pos.mpr hqk_pos).ne', (Nat.cast_pos.mpr hm).ne']
    rwa [multiConvPow_expConstSeq (by simp [hd0]), hsmul] at hpow
  obtain ⟨η₀, ψ, hη₀_fin, hψ_mono, _, hweak_η₀⟩ := TauCeti.finite_measure_subseq_limit η 1
    (fun k ↦ by simp [measure_univ]) (isTightMeasureSet_range_of_const_moment hη_rep)
  have hη₀_rep_mom : IsKMomentRepresentingMeasure Set.univ
      (fun α ↦ (multiFactorial α : ℝ) * expConstSeq ((t / (m : ℝ)) • d) α) η₀ :=
    isKMomentRepresentingMeasure_of_weak_limit (fun k ↦ hη_rep (ψ k)) hweak_η₀
      (fun _ ↦ tendsto_const_nhds)
  have hη₀_prob : IsProbabilityMeasure η₀ :=
    ((isConstDiffRepresentingMeasure_constDiffOp_iff _ _).mpr hη₀_rep_mom).isProbabilityMeasure
      ⟨_, expConstSeq_zero_index _, rfl⟩
  refine ⟨η₀, hη₀_prob, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have hpow_char₁ : Tendsto (fun k ↦ charFun ((η (ψ k)).convolutionPower m) u) atTop
      (𝓝 (charFun (η₀.convolutionPower m) u)) := by
    simp_rw [Measure.charFun_convolutionPower]
    exact (tendsto_charFun_of_weak_limit (σ := fun k ↦ η (ψ k)) hweak_η₀ u).pow m
  have heq_char : (fun k ↦ charFun ((η (ψ k)).convolutionPower m) u) =
      fun k ↦ charFun (ρ (φ (ψ k + m))) u := funext fun k ↦ by
    dsimp [η, ρ, j]; rw [convolutionPower_mul, hqm]
  have hsub_mono : StrictMono (fun k ↦ ψ k + m) :=
    fun _ _ hab ↦ Nat.add_lt_add_right (hψ_mono hab) m
  have hpow_char₂ : Tendsto (fun k ↦ charFun (ρ (φ (ψ k + m))) u) atTop (𝓝 (charFun μ₀ u)) :=
    (tendsto_charFun_of_weak_limit (σ := fun k ↦ ρ (φ k)) hweak_μ₀ u).comp hsub_mono.tendsto_atTop
  rw [heq_char] at hpow_char₁; exact tendsto_nhds_unique hpow_char₁ hpow_char₂

end WeakMomentLimitAndProkhorov

end Papers.arxiv_2602_00967

end
