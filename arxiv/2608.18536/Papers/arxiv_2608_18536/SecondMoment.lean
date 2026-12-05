module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2608_18536.CircuitEnsemble

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Conjugation Superoperator and Second Moment Operator

This module formalizes the two-copy conjugation superoperator and Definition 2.4
(`\label{def:second-moment}`, lines 396–404), together with the composition law $M_{UV} = M_U M_V$
and $T$-layer iteration $M_{U_T} = M_{\mathrm{circ}, p_2}^T$ (line 408) of Emile Anand, Elia
Gorokhovsky, Jennifer Hritz, and Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford Circuits
with Random Matchings* (`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.conjPairMatrix`, `Papers.arxiv_2608_18536.projConjPairMatrix`,
  `Papers.arxiv_2608_18536.secondMomentOp`: the conjugation superoperator
  $M \mapsto (U \otimes U) M (U \otimes U)^\dagger$, its projective lift modulo $U(1)$, and the
  second moment operator $M_p[M] = \mathbb{E}_{U \sim p}[(U \otimes U) M (U \otimes U)^\dagger]$
  (Definition 2.4).
* `Papers.arxiv_2608_18536.summable_pmf_mul_bounded`,
  `Papers.arxiv_2608_18536.tsum_pmf_bind_bounded`: summability and Fubini/tower identities for
  bounded expectations over `PMF`s.
* `Papers.arxiv_2608_18536.secondMomentOp_bind_mul`,
  `Papers.arxiv_2608_18536.secondMomentOp_randomMatchingCircuitDist`: composition law
  $M_{UV} = M_U \circ M_V$ and $T$-step iteration $M_{U_T} = M_{\Gamma}^T$.

## Source correspondence

* `arxiv_ver.tex`:
  - Section 2.2, Definition 2.4 (`\label{def:second-moment}`, lines 396–404):
    `secondMomentOp`, `secondMomentOp_kronecker`, `secondMomentOp_bind_mul`.
  - Section 2.2 (line 408): `secondMomentOp_randomMatchingCircuitDist`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped ENNReal Kronecker

namespace Papers.arxiv_2608_18536

/-! ### 1. Conjugation Superoperator, Unitary Bounds, and `PMF` Expectation -/

/-- Two-copy conjugation superoperator $M \mapsto (U \otimes U) M (U \otimes U)^\dagger$. -/
def conjPairMatrix {α : Type*} [Fintype α]
    (U : Matrix α α ℂ) (M : Matrix (α × α) (α × α) ℂ) : Matrix (α × α) (α × α) ℂ :=
  (U ⊗ₖ U) * M * (U ⊗ₖ U)ᴴ

/-- Definitional expansion of `conjPairMatrix`. -/
lemma conjPairMatrix_def {α : Type*} [Fintype α]
    (U : Matrix α α ℂ) (M : Matrix (α × α) (α × α) ℂ) :
    conjPairMatrix U M = (U ⊗ₖ U) * M * (U ⊗ₖ U)ᴴ := rfl

/-- Action of `conjPairMatrix` on a Kronecker product $X \otimes Y$. -/
@[simp] lemma conjPairMatrix_kronecker {α : Type*} [Fintype α]
    (U X Y : Matrix α α ℂ) :
    conjPairMatrix U (X ⊗ₖ Y) = (U * X * Uᴴ) ⊗ₖ (U * Y * Uᴴ) := by
  rw [conjPairMatrix_def, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- Conjugating by the identity matrix fixes $M$. -/
@[simp] lemma conjPairMatrix_one {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (α × α) (α × α) ℂ) : conjPairMatrix (1 : Matrix α α ℂ) M = M := by
  simp [conjPairMatrix_def]

/-- Additivity of `conjPairMatrix` in $M$. -/
lemma conjPairMatrix_add {α : Type*} [Fintype α]
    (U : Matrix α α ℂ) (M₁ M₂ : Matrix (α × α) (α × α) ℂ) :
    conjPairMatrix U (M₁ + M₂) = conjPairMatrix U M₁ + conjPairMatrix U M₂ := by
  simp [conjPairMatrix_def, Matrix.mul_add, Matrix.add_mul]

/-- $\mathbb{C}$-linearity of `conjPairMatrix` in $M$. -/
lemma conjPairMatrix_smul {α : Type*} [Fintype α]
    (U : Matrix α α ℂ) (c : ℂ) (M : Matrix (α × α) (α × α) ℂ) :
    conjPairMatrix U (c • M) = c • conjPairMatrix U M := by
  simp [conjPairMatrix_def]

/-- `conjPairMatrix` preserves zero. -/
@[simp] lemma conjPairMatrix_zero {α : Type*} [Fintype α] (U : Matrix α α ℂ) :
    conjPairMatrix U (0 : Matrix (α × α) (α × α) ℂ) = 0 := by
  simp [conjPairMatrix_def]

/-- `conjPairMatrix` commutes with finite sums. -/
lemma conjPairMatrix_sum {α ι : Type*} [Fintype α] (s : Finset ι)
    (U : Matrix α α ℂ) (f : ι → Matrix (α × α) (α × α) ℂ) :
    conjPairMatrix U (∑ k ∈ s, f k) = ∑ k ∈ s, conjPairMatrix U (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, conjPairMatrix_add, ih]

/-- Composition law `conjPairMatrix (U * V) M = conjPairMatrix U (conjPairMatrix V M)`. -/
lemma conjPairMatrix_mul {α : Type*} [Fintype α]
    (U V : Matrix α α ℂ) (M : Matrix (α × α) (α × α) ℂ) :
    conjPairMatrix (U * V) M = conjPairMatrix U (conjPairMatrix V M) := by
  rw [conjPairMatrix_def, conjPairMatrix_def, conjPairMatrix_def,
    mul_kronecker_mul U V U V, conjTranspose_mul, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

/-- Scaling $U$ by a unit-norm phase $z \in U(1)$ leaves `conjPairMatrix U M` invariant. -/
lemma conjPairMatrix_smul_of_norm_eq_one {α : Type*} [Fintype α]
    {z : ℂ} (hz : ‖z‖ = 1) (U : Matrix α α ℂ) (M : Matrix (α × α) (α × α) ℂ) :
    conjPairMatrix (z • U) M = conjPairMatrix U M := by
  have hzz : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
      Complex.ofReal_one]
  have hkr : (z • U) ⊗ₖ (z • U) = (z * z) • (U ⊗ₖ U) := by
    rw [smul_kronecker, kronecker_smul, smul_smul]
  rw [conjPairMatrix_def, hkr, conjTranspose_smul, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_comm (star (z * z))]
  have hunit : (z * z) * star (z * z) = 1 := by
    rw [star_mul']
    calc
      z * z * (star z * star z) = (z * star z) * (z * star z) := by ring
      _ = 1 := by rw [hzz, mul_one]
  rw [hunit, one_smul, conjPairMatrix_def]

/-- Projective lift of `conjPairMatrix` to `ProjectiveMatrix α`. -/
def projConjPairMatrix {α : Type*} [Fintype α]
    (u : ProjectiveMatrix α) (M : Matrix (α × α) (α × α) ℂ) : Matrix (α × α) (α × α) ℂ :=
  Quotient.liftOn u (fun U ↦ conjPairMatrix U M) fun U _ h ↦ by
    rcases h with ⟨z, hz, rfl⟩
    exact conjPairMatrix_smul_of_norm_eq_one hz _ M

/-- Evaluation of `projConjPairMatrix` on `toProjMatrix U`. -/
@[simp] lemma projConjPairMatrix_toProjMatrix {α : Type*} [Fintype α]
    (U : Matrix α α ℂ) (M : Matrix (α × α) (α × α) ℂ) :
    projConjPairMatrix (toProjMatrix U) M = conjPairMatrix U M := rfl

/-- Projective identity acts trivially under `projConjPairMatrix`. -/
@[simp] lemma projConjPairMatrix_one {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (α × α) (α × α) ℂ) :
    projConjPairMatrix (1 : ProjectiveMatrix α) M = M :=
  conjPairMatrix_one M

/-- Multiplicativity of `projConjPairMatrix` in `u v : ProjectiveMatrix α`. -/
lemma projConjPairMatrix_mul {α : Type*} [Fintype α] [DecidableEq α]
    (u v : ProjectiveMatrix α) (M : Matrix (α × α) (α × α) ℂ) :
    projConjPairMatrix (u * v) M = projConjPairMatrix u (projConjPairMatrix v M) :=
  Quotient.inductionOn₂ u v fun U V ↦ conjPairMatrix_mul U V M

/-- Every entry of a unitary matrix has norm at most $1$. -/
lemma norm_entry_le_one_of_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (a b : α) : ‖U a b‖ ≤ 1 := by
  have hmul : U * Uᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using hU
  have hdiag : (∑ c : α, U a c * star (U a c)) = 1 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hmul a a
  have hre : (∑ c : α, ‖U a c‖ ^ 2) = 1 := by
    have hre0 := congrArg Complex.re hdiag
    simp only [Complex.re_sum, Complex.one_re] at hre0
    refine (Finset.sum_congr rfl fun c _ ↦ ?_).trans hre0
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsq : ‖U a b‖ ^ 2 ≤ 1 := by
    rw [← hre]
    exact Finset.single_le_sum (fun c _ ↦ sq_nonneg ‖U a c‖) (Finset.mem_univ b)
  nlinarith [norm_nonneg (U a b)]

/-- Entrywise norm bound for `conjPairMatrix U M` uniform over all unitaries $U$. -/
lemma norm_conjPairMatrix_le {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (M : Matrix (α × α) (α × α) ℂ)
    (i j : α × α) :
    ‖conjPairMatrix U M i j‖ ≤ ∑ p : α × α, ∑ q : α × α, ‖M p q‖ := by
  have hUU (a b : α × α) : ‖(U ⊗ₖ U) a b‖ ≤ 1 := by
    rw [kronecker_apply, norm_mul]
    calc
      ‖U a.1 b.1‖ * ‖U a.2 b.2‖ ≤ 1 * 1 :=
        mul_le_mul (norm_entry_le_one_of_mem_unitaryGroup hU a.1 b.1)
          (norm_entry_le_one_of_mem_unitaryGroup hU a.2 b.2) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hUUH (a b : α × α) : ‖((U ⊗ₖ U)ᴴ) a b‖ ≤ 1 := by
    rw [conjTranspose_apply, norm_star]; exact hUU b a
  rw [conjPairMatrix_def, Matrix.mul_apply, Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [Matrix.mul_apply, norm_mul]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [norm_mul]
  calc
    ‖(U ⊗ₖ U) i p‖ * ‖M p q‖ * ‖((U ⊗ₖ U)ᴴ) q j‖
        ≤ 1 * ‖M p q‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hUU i p) (norm_nonneg _)) (hUUH q j)
            (norm_nonneg _) (by positivity)
    _ = ‖M p q‖ := by ring

private lemma pmf_summable_toReal {α : Type*} (p : PMF α) : Summable fun a ↦ (p a).toReal :=
  ENNReal.summable_toReal (by simp [p.tsum_coe])

private lemma pmf_tsum_toReal {α : Type*} (p : PMF α) : ∑' a : α, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

/-- Summability of `fun a ↦ ((p a).toReal : ℂ) * f a` for any bounded function on `p.support`. -/
lemma summable_pmf_mul_bounded {α : Type*} (p : PMF α) (f : α → ℂ) (C : ℝ)
    (hf : ∀ a ∈ p.support, ‖f a‖ ≤ C) :
    Summable fun a ↦ ((p a).toReal : ℂ) * f a := by
  have hC : 0 ≤ C := by
    obtain ⟨a₀, ha₀⟩ := p.support_nonempty
    exact (norm_nonneg (f a₀)).trans (hf a₀ ha₀)
  refine ((pmf_summable_toReal p).mul_right C).of_norm_bounded fun a ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (hf a ha) ENNReal.toReal_nonneg
  · have h0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [h0]

/-- Fubini / tower identity for expectations of bounded functions over `PMF.bind`. -/
lemma tsum_pmf_bind_bounded {α β : Type*} (p : PMF α) (q : α → PMF β) (f : β → ℂ) (C : ℝ)
    (hf : ∀ a ∈ p.support, ∀ b ∈ (q a).support, ‖f b‖ ≤ C) :
    ∑' b : β, (((p.bind q) b).toReal : ℂ) * f b =
      ∑' a : α, ((p a).toReal : ℂ) * ∑' b : β, ((q a b).toReal : ℂ) * f b := by
  have hC : 0 ≤ C := by
    obtain ⟨a₀, ha₀⟩ := p.support_nonempty
    obtain ⟨b₀, hb₀⟩ := (q a₀).support_nonempty
    exact (norm_nonneg (f b₀)).trans (hf a₀ ha₀ b₀ hb₀)
  have hreal_nonneg : ∀ ab : α × β, 0 ≤ (p ab.1).toReal * ((q ab.1 ab.2).toReal * C) :=
    fun ⟨a, b⟩ ↦ by positivity
  have hsum_real : Summable fun ab : α × β ↦ (p ab.1).toReal * ((q ab.1 ab.2).toReal * C) := by
    refine (summable_prod_of_nonneg hreal_nonneg).mpr ⟨fun a ↦ ?_, ?_⟩
    · dsimp only
      exact ((pmf_summable_toReal (q a)).mul_right C).mul_left _
    · have hinner (a : α) : ∑' b : β, (p a).toReal * ((q a b).toReal * C) =
          (p a).toReal * C := by
        rw [tsum_mul_left, tsum_mul_right, pmf_tsum_toReal, one_mul]
      dsimp only
      simp_rw [hinner]
      exact (pmf_summable_toReal p).mul_right C
  let F : α → β → ℂ := fun a b ↦ ((p a).toReal : ℂ) * ((q a b).toReal : ℂ) * f b
  have hsum_F : Summable (Function.uncurry F) := by
    refine hsum_real.of_norm_bounded fun ⟨a, b⟩ ↦ ?_
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    by_cases ha : a ∈ p.support
    · by_cases hb : b ∈ (q a).support
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hf a ha b hb) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      · have hqb : q a b = 0 := by simpa [PMF.mem_support_iff] using hb
        simp [hqb]
    · have hpa : p a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [hpa]
  have hbind (b : β) : (((p.bind q) b).toReal : ℂ) * f b =
      ∑' a : α, F a b := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun a ↦ ENNReal.mul_ne_top (p.apply_ne_top a)
      ((q a).apply_ne_top b)]
    simp_rw [ENNReal.toReal_mul]
    have hsum_a : Summable fun a : α ↦ (p a).toReal * (q a b).toReal := by
      refine (pmf_summable_toReal p).of_nonneg_of_le (fun a ↦ by positivity) fun a ↦ ?_
      exact mul_le_of_le_one_right ENNReal.toReal_nonneg
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (q a).coe_le_one b))
    have hc : ((∑' a : α, (p a).toReal * (q a b).toReal : ℝ) : ℂ) =
        ∑' a : α, ((p a).toReal : ℂ) * ((q a b).toReal : ℂ) := by
      simpa [Complex.ofReal_mul] using Complex.ofRealCLM.map_tsum hsum_a
    rw [hc, ← tsum_mul_right]
  simp_rw [hbind]
  have hsum_row (a : α) : Summable (fun b : β ↦ F a b) :=
    hsum_F.comp_injective (i := fun b ↦ (a, b)) fun _ _ h ↦ (Prod.ext_iff.mp h).2
  have hsum_col (b : β) : Summable (fun a : α ↦ F a b) :=
    hsum_F.comp_injective (i := fun a ↦ (a, b)) fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hcomm : ∑' b : β, ∑' a : α, F a b = ∑' a : α, ∑' b : β, F a b :=
    hsum_F.tsum_comm' hsum_row hsum_col
  rw [hcomm]
  refine tsum_congr fun a ↦ ?_
  simp_rw [F, mul_assoc]
  exact tsum_mul_left

/-- `conjPairMatrix U` commutes with entrywise infinite sums. -/
lemma conjPairMatrix_tsum {α β : Type*} [Fintype α]
    (f : β → Matrix (α × α) (α × α) ℂ) (hf : ∀ a b, Summable fun x ↦ f x a b)
    (U : Matrix α α ℂ) (i j : α × α) :
    conjPairMatrix U (Matrix.of fun a b ↦ ∑' x : β, f x a b) i j =
      ∑' x : β, conjPairMatrix U (f x) i j := by
  have hs : ∀ q p, Summable fun x : β ↦ (U ⊗ₖ U) i p * f x p q * ((U ⊗ₖ U)ᴴ) q j :=
    fun q p ↦ ((hf p q).mul_left _).mul_right _
  calc
    conjPairMatrix U (Matrix.of fun a b ↦ ∑' x : β, f x a b) i j
      = ∑ q : α × α, ∑ p : α × α,
          (U ⊗ₖ U) i p * (∑' x : β, f x p q) * ((U ⊗ₖ U)ᴴ) q j := by
        simp only [conjPairMatrix_def, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    _ = ∑ q : α × α, ∑ p : α × α,
          ∑' x : β, (U ⊗ₖ U) i p * f x p q * ((U ⊗ₖ U)ᴴ) q j := by
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← tsum_mul_left, ← tsum_mul_right]
    _ = ∑ q : α × α, ∑' x : β, ∑ p : α × α,
          (U ⊗ₖ U) i p * f x p q * ((U ⊗ₖ U)ᴴ) q j :=
        Finset.sum_congr rfl fun q _ ↦ (Summable.tsum_finsetSum fun p _ ↦ hs q p).symm
    _ = ∑' x : β, ∑ q : α × α, ∑ p : α × α,
          (U ⊗ₖ U) i p * f x p q * ((U ⊗ₖ U)ᴴ) q j :=
        (Summable.tsum_finsetSum fun q _ ↦ summable_sum fun p _ ↦ hs q p).symm
    _ = ∑' x : β, conjPairMatrix U (f x) i j := by
        refine tsum_congr fun x ↦ ?_
        simp only [conjPairMatrix_def, Matrix.mul_apply, Finset.sum_mul]

/-! ### 2. Second Moment Operator (Definition 2.4) -/

/-- **Definition 2.4 (Second moment operator $M_p$, lines 396–404)**:
for a probability measure `p` on $n$-qubit matrices,
$M_p[M] = \mathbb{E}_{U \sim p}[(U \otimes U) M (U \otimes U)^\dagger]$. -/
def secondMomentOp {α : Type*} [Fintype α]
    (p : PMF (Matrix α α ℂ)) (M : Matrix (α × α) (α × α) ℂ) : Matrix (α × α) (α × α) ℂ :=
  Matrix.of fun i j ↦ ∑' U : Matrix α α ℂ, ((p U).toReal : ℂ) * conjPairMatrix U M i j

/-- Entrywise formula for `secondMomentOp`. -/
@[simp] lemma secondMomentOp_apply {α : Type*} [Fintype α]
    (p : PMF (Matrix α α ℂ)) (M : Matrix (α × α) (α × α) ℂ) (i j : α × α) :
    secondMomentOp p M i j =
      ∑' U : Matrix α α ℂ, ((p U).toReal : ℂ) * conjPairMatrix U M i j := rfl

/-- On unitary-supported distributions, `conjPairMatrix U M i j` is summable against `p`. -/
lemma summable_secondMomentOp {α : Type*} [Fintype α] [DecidableEq α]
    {p : PMF (Matrix α α ℂ)} (hp : ∀ U ∈ p.support, U ∈ Matrix.unitaryGroup α ℂ)
    (M : Matrix (α × α) (α × α) ℂ) (i j : α × α) :
    Summable fun U : Matrix α α ℂ ↦ ((p U).toReal : ℂ) * conjPairMatrix U M i j :=
  summable_pmf_mul_bounded p (fun U ↦ conjPairMatrix U M i j)
    (∑ a : α × α, ∑ b : α × α, ‖M a b‖) fun U hU ↦ norm_conjPairMatrix_le (hp U hU) M i j

/-- Additivity of `secondMomentOp p` on unitary-supported distributions. -/
lemma secondMomentOp_add {α : Type*} [Fintype α] [DecidableEq α]
    {p : PMF (Matrix α α ℂ)} (hp : ∀ U ∈ p.support, U ∈ Matrix.unitaryGroup α ℂ)
    (M₁ M₂ : Matrix (α × α) (α × α) ℂ) :
    secondMomentOp p (M₁ + M₂) = secondMomentOp p M₁ + secondMomentOp p M₂ := by
  ext i j
  simp only [secondMomentOp_apply, Matrix.add_apply, conjPairMatrix_add, mul_add]
  exact (summable_secondMomentOp hp M₁ i j).tsum_add (summable_secondMomentOp hp M₂ i j)

/-- $\mathbb{C}$-homogeneity of `secondMomentOp p`. -/
lemma secondMomentOp_smul {α : Type*} [Fintype α]
    (p : PMF (Matrix α α ℂ)) (c : ℂ) (M : Matrix (α × α) (α × α) ℂ) :
    secondMomentOp p (c • M) = c • secondMomentOp p M := by
  ext i j
  simp only [secondMomentOp_apply, Matrix.smul_apply, smul_eq_mul, conjPairMatrix_smul]
  simp_rw [mul_left_comm _ c _]
  exact tsum_mul_left

/-- `secondMomentOp` preserves zero. -/
@[simp] lemma secondMomentOp_zero {α : Type*} [Fintype α] (p : PMF (Matrix α α ℂ)) :
    secondMomentOp p (0 : Matrix (α × α) (α × α) ℂ) = 0 := by
  ext i j; simp [secondMomentOp_apply]

/-- `secondMomentOp` commutes with finite sums on unitary-supported distributions. -/
lemma secondMomentOp_sum {α ι : Type*} [Fintype α] [DecidableEq α] (s : Finset ι)
    {p : PMF (Matrix α α ℂ)} (hp : ∀ U ∈ p.support, U ∈ Matrix.unitaryGroup α ℂ)
    (f : ι → Matrix (α × α) (α × α) ℂ) :
    secondMomentOp p (∑ k ∈ s, f k) = ∑ k ∈ s, secondMomentOp p (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, secondMomentOp_add hp, ih]

/-- Action of `secondMomentOp p` on a Kronecker product $X \otimes Y$. -/
lemma secondMomentOp_kronecker {α : Type*} [Fintype α]
    (p : PMF (Matrix α α ℂ)) (X Y : Matrix α α ℂ) :
    secondMomentOp p (X ⊗ₖ Y) =
      Matrix.of fun i j ↦
        ∑' U : Matrix α α ℂ, ((p U).toReal : ℂ) * ((U * X * Uᴴ) ⊗ₖ (U * Y * Uᴴ)) i j := by
  ext i j; simp [secondMomentOp_apply]

/-- The second moment operator of a point mass `PMF.pure U` is `conjPairMatrix U`. -/
@[simp] lemma secondMomentOp_pure {α : Type*} [Fintype α]
    (U : Matrix α α ℂ) (M : Matrix (α × α) (α × α) ℂ) :
    secondMomentOp (PMF.pure U) M = conjPairMatrix U M := by
  ext i j
  rw [secondMomentOp_apply, tsum_eq_single U]
  · simp
  · intro V hV; simp [PMF.pure_apply, hV]

/-- Pushforward formula for `secondMomentOp (p.map f)`. -/
lemma secondMomentOp_map {α β : Type*} [Fintype α] [DecidableEq α]
    (p : PMF β) (f : β → Matrix α α ℂ)
    (hf : ∀ b ∈ p.support, f b ∈ Matrix.unitaryGroup α ℂ) (M : Matrix (α × α) (α × α) ℂ) :
    secondMomentOp (p.map f) M =
      Matrix.of fun i j ↦ ∑' b : β, ((p b).toReal : ℂ) * conjPairMatrix (f b) M i j := by
  ext i j
  have hmap : p.map f = p.bind fun b ↦ PMF.pure (f b) := rfl
  rw [secondMomentOp_apply, hmap]
  have hb := tsum_pmf_bind_bounded p (fun b ↦ PMF.pure (f b))
    (fun U ↦ conjPairMatrix U M i j) (∑ a : α × α, ∑ c : α × α, ‖M a c‖)
    fun b hb U hU ↦ by
      rw [PMF.mem_support_pure_iff] at hU; subst hU
      exact norm_conjPairMatrix_le (hf b hb) M i j
  refine hb.trans (tsum_congr fun b ↦ ?_)
  rw [tsum_eq_single (f b) (fun _ hne ↦ by simp [PMF.pure_apply, hne])]
  simp

/-- **Definition 2.4 composition law (line 404)**: for independent distributions `p₁` and `p₂`,
the second moment operator of the product distribution equals $M_{p_2} \circ M_{p_1}$. -/
theorem secondMomentOp_bind_mul {α : Type*} [Fintype α] [DecidableEq α]
    {p₁ p₂ : PMF (Matrix α α ℂ)}
    (hp₁ : ∀ V ∈ p₁.support, V ∈ Matrix.unitaryGroup α ℂ)
    (hp₂ : ∀ Γ ∈ p₂.support, Γ ∈ Matrix.unitaryGroup α ℂ)
    (M : Matrix (α × α) (α × α) ℂ) :
    secondMomentOp (p₁.bind fun V ↦ p₂.bind fun Γ ↦ PMF.pure (Γ * V)) M =
      secondMomentOp p₂ (secondMomentOp p₁ M) := by
  let C : ℝ := ∑ a : α × α, ∑ b : α × α, ‖M a b‖
  ext i j
  rw [secondMomentOp_apply]
  have houter := tsum_pmf_bind_bounded p₁ (fun V ↦ p₂.bind fun Γ ↦ PMF.pure (Γ * V))
    (fun U ↦ conjPairMatrix U M i j) C fun V hV U hU ↦ by
      rw [PMF.mem_support_bind_iff] at hU
      rcases hU with ⟨Γ, hΓ, hU⟩; rw [PMF.mem_support_pure_iff] at hU; subst hU
      exact norm_conjPairMatrix_le (Submonoid.mul_mem _ (hp₂ Γ hΓ) (hp₁ V hV)) M i j
  have hinner (V : Matrix α α ℂ) (hV : V ∈ p₁.support) :
      (∑' U : Matrix α α ℂ, (((p₂.bind fun Γ ↦ PMF.pure (Γ * V)) U).toReal : ℂ) *
          conjPairMatrix U M i j) =
        ∑' Γ : Matrix α α ℂ, ((p₂ Γ).toReal : ℂ) *
          conjPairMatrix Γ (conjPairMatrix V M) i j := by
    have hb := tsum_pmf_bind_bounded p₂ (fun Γ ↦ PMF.pure (Γ * V))
      (fun U ↦ conjPairMatrix U M i j) C fun Γ hΓ U hU ↦ by
        rw [PMF.mem_support_pure_iff] at hU; subst hU
        exact norm_conjPairMatrix_le (Submonoid.mul_mem _ (hp₂ Γ hΓ) (hp₁ V hV)) M i j
    refine hb.trans (tsum_congr fun Γ ↦ ?_)
    rw [tsum_eq_single (Γ * V) (fun _ hne ↦ by simp [PMF.pure_apply, hne])]
    simp [conjPairMatrix_mul]
  let F : Matrix α α ℂ → Matrix α α ℂ → ℂ := fun V Γ ↦
    ((p₁ V).toReal : ℂ) * ((p₂ Γ).toReal : ℂ) *
      conjPairMatrix Γ (conjPairMatrix V M) i j
  have hsum_real : Summable fun q : Matrix α α ℂ × Matrix α α ℂ ↦
      (p₁ q.1).toReal * ((p₂ q.2).toReal * C) := by
    refine (summable_prod_of_nonneg fun _ ↦ by positivity).mpr ⟨fun V ↦ ?_, ?_⟩
    · dsimp only
      exact ((pmf_summable_toReal p₂).mul_right C).mul_left _
    · have hi (V : Matrix α α ℂ) : ∑' Γ, (p₁ V).toReal * ((p₂ Γ).toReal * C) =
          (p₁ V).toReal * C := by
        rw [tsum_mul_left, tsum_mul_right, pmf_tsum_toReal, one_mul]
      dsimp only
      simp_rw [hi]
      exact (pmf_summable_toReal p₁).mul_right C
  have hsum_F : Summable (Function.uncurry F) := by
    refine hsum_real.of_norm_bounded fun ⟨V, Γ⟩ ↦ ?_
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    by_cases hV : V ∈ p₁.support
    · by_cases hΓ : Γ ∈ p₂.support
      · rw [← conjPairMatrix_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_conjPairMatrix_le (Submonoid.mul_mem _ (hp₂ Γ hΓ) (hp₁ V hV)) M i j)
          ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      · have h0 : p₂ Γ = 0 := by simpa [PMF.mem_support_iff] using hΓ
        simp [h0]
    · have h0 : p₁ V = 0 := by simpa [PMF.mem_support_iff] using hV
      simp [h0]
  have hL :
      (∑' V : Matrix α α ℂ, ((p₁ V).toReal : ℂ) *
          ∑' U : Matrix α α ℂ, (((p₂.bind fun Γ ↦ PMF.pure (Γ * V)) U).toReal : ℂ) *
            conjPairMatrix U M i j) =
        ∑' V, ∑' Γ, F V Γ := by
    refine tsum_congr fun V ↦ ?_
    by_cases hV : V ∈ p₁.support
    · rw [hinner V hV]; simp_rw [F, mul_assoc, tsum_mul_left]
    · have h0 : p₁ V = 0 := by simpa [PMF.mem_support_iff] using hV
      simp [F, h0]
  have hR :
      (∑' Γ : Matrix α α ℂ, ((p₂ Γ).toReal : ℂ) *
          conjPairMatrix Γ (secondMomentOp p₁ M) i j) =
        ∑' Γ, ∑' V, F V Γ := by
    refine tsum_congr fun Γ ↦ ?_
    have hsm : secondMomentOp p₁ M = Matrix.of fun a b ↦
        ∑' V : Matrix α α ℂ, (((p₁ V).toReal : ℂ) • conjPairMatrix V M) a b := by
      ext a b; simp [secondMomentOp_apply]
    have hlin := conjPairMatrix_tsum
      (fun V ↦ ((p₁ V).toReal : ℂ) • conjPairMatrix V M)
      (fun a b ↦ by simpa [Matrix.smul_apply, smul_eq_mul] using summable_secondMomentOp hp₁ M a b)
      Γ i j
    rw [← hsm] at hlin
    simp_rw [conjPairMatrix_smul, Matrix.smul_apply, smul_eq_mul] at hlin
    rw [hlin, ← tsum_mul_left]
    refine tsum_congr fun V ↦ ?_
    simp [F, mul_left_comm, mul_assoc]
  have hsum_row (V : Matrix α α ℂ) : Summable (fun Γ : Matrix α α ℂ ↦ F V Γ) :=
    hsum_F.comp_injective (i := fun Γ ↦ (V, Γ)) fun _ _ h ↦ (Prod.ext_iff.mp h).2
  have hsum_col (Γ : Matrix α α ℂ) : Summable (fun V : Matrix α α ℂ ↦ F V Γ) :=
    hsum_F.comp_injective (i := fun V ↦ (V, Γ)) fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have hcomm : ∑' Γ, ∑' V, F V Γ = ∑' V, ∑' Γ, F V Γ :=
    hsum_F.tsum_comm' hsum_row hsum_col
  rw [houter, hL, ← hcomm, ← hR, secondMomentOp_apply]

/-- The second moment operator of a depth-$T$ random matching circuit equals the $T$-fold iterate
of the single-layer second moment operator ($M_{U_T} = M_{\mathrm{circ}, p_2}^T$, line 408). -/
theorem secondMomentOp_randomMatchingCircuitDist {n : ℕ} (hn : Even n)
    {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : ∀ G ∈ p₂.support, G ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ) :
    ∀ (T : ℕ) (M : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
        ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ),
      secondMomentOp (randomMatchingCircuitDist hn p₂ T) M =
        (secondMomentOp (randomMatchingLayerDist hn p₂))^[T] M
  | 0, M => by simp
  | T + 1, M => by
    have hp₁ : ∀ V ∈ (randomMatchingCircuitDist hn p₂ T).support,
        V ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
      clear M
      induction T with
      | zero =>
        intro V hV
        rw [randomMatchingCircuitDist_zero, PMF.mem_support_pure_iff] at hV
        subst hV; exact OneMemClass.one_mem _
      | succ T ih =>
        intro V hV
        rw [randomMatchingCircuitDist_succ, PMF.mem_support_bind_iff] at hV
        rcases hV with ⟨W, hW, hV⟩
        rw [PMF.mem_support_bind_iff] at hV
        rcases hV with ⟨Γ, hΓ, hV⟩
        rw [PMF.mem_support_pure_iff] at hV; subst hV
        rw [randomMatchingLayerDist_def, PMF.mem_support_bind_iff] at hΓ
        rcases hΓ with ⟨σ, _, hΓ⟩
        rw [PMF.mem_support_map_iff] at hΓ
        rcases hΓ with ⟨G, hG, rfl⟩
        rw [pmfFinPi_mem_support_iff] at hG
        exact Submonoid.mul_mem _
          (matchingLayerMatrix_mem_unitaryGroup hn σ fun k ↦ hp₂ (G k) (hG k)) (ih W hW)
    have hlayer : ∀ Γ ∈ (randomMatchingLayerDist hn p₂).support,
        Γ ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
      intro Γ hΓ
      rw [randomMatchingLayerDist_def, PMF.mem_support_bind_iff] at hΓ
      rcases hΓ with ⟨σ, _, hΓ⟩
      rw [PMF.mem_support_map_iff] at hΓ
      rcases hΓ with ⟨G, hG, rfl⟩
      rw [pmfFinPi_mem_support_iff] at hG
      exact matchingLayerMatrix_mem_unitaryGroup hn σ fun k ↦ hp₂ (G k) (hG k)
    rw [randomMatchingCircuitDist_succ, secondMomentOp_bind_mul hp₁ hlayer,
      secondMomentOp_randomMatchingCircuitDist hn hp₂ T M, Function.iterate_succ_apply']

end Papers.arxiv_2608_18536
