module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianlong Lu, "The Type-I Seesaw as a
   Relativistic Fermionic Proximity Effect: Spectral Moments, EFT Consistency, and
   Sterile-Sector Reconstruction", arXiv:2609.00888 (v1), https://arxiv.org/abs/2609.00888.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00888.HankelPositivity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde

import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Hankel Rank Bounds, Degenerate Nambu Rank, and Scalar Trace Hankel Rank

This module formalizes the rank analysis of Section 5 (`eq:rankbound`--`eq:min-realization`) of
`arXiv:2609.00888v1`:

1. **Block-Hankel finite-rank bound and Gram span formula**: the rank upper bound
   `rank H_r^{(s)} ≤ #{i | y_i ≠ 0}` (`shiftedBlockHankel_rank_le_coupledCount`), the exact
   span-dimension identity `rank H_r^{(s)} = finrank ℂ (span ℂ (range w_i^{(r)}))` via the
   Gram factorization `H_r^{(s)} = W Wᴴ` (`shiftedBlockHankel_rank_eq_finrank_span`), and shift
   invariance `rank H_r^{(s)} = rank H_r^{(0)}` (`shiftedBlockHankel_rank_eq_zero_shift`).
2. **Degenerate-mass mixed Nambu rank witness**: an explicit two-state degenerate-mass model
   (`M_1 = M_2 = M_0 > 0`, `y_2 = i y_1`) whose anomalous moments vanish identically (`A_n = 0`),
   whose normal block-Hankel matrices have rank `1`, and whose mixed Nambu--Hankel matrices
   `ℍ_{r,q}^{NG}(μ)` have rank `2` for every `μ ≠ 0` and `q ≥ 1`.
3. **Scalar trace moments and scalar Hankel rank**: `scalarTraceMoment` (`b_n = Tr B_n`) and
   `scalarTraceHankel` (`h_r = [b_{a+c}]_{a,c=0}^r`), establishing `rank h_r ≤ K` and
   `rank h_r = K` for `K ≤ r + 1` when the `K` support points are distinct and scalar weights
   are strictly positive.
4. **Minimal realization order**: `minimalRealizationOrder R = ∑_j rank R_j`, proving
   `d_min ≤ K |α|`, `d_min = K` for rank-one residues, and `rank H_r^{(0)} ≤ d_min`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00888

open scoped Matrix ComplexOrder

private lemma matrix_rank_sum_le {ι' m n : Type*} [Fintype n] (s : Finset ι')
    (A : ι' → Matrix m n ℂ) :
    (∑ j ∈ s, A j).rank ≤ ∑ j ∈ s, (A j).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma matrix_rank_smul_le {m n : Type*} [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc
    simp
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)).le

/-! ### 1. Block-Hankel Finite-Rank Bound and Gram Factorization (`eq:rankbound`--`eq:HGram`) -/

section BlockHankelRank

variable {α ι : Type*}

private def blockVandermondeGramFactor (M : ι → ℝ) (Y : Matrix α ι ℂ) (r s : ℕ) :
    Matrix (Fin (r + 1) × α) ι ℂ :=
  Matrix.of fun p i ↦ (((M i)⁻¹ ^ (s + 1) : ℝ) : ℂ) * blockVandermondeVec M Y r i p

private lemma shiftedBlockHankel_normalMoment_eq_gram_mul [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (r s : ℕ) :
    shiftedBlockHankel (normalMoment M Y) r s =
      blockVandermondeGramFactor M Y r s * (blockVandermondeGramFactor M Y r s)ᴴ := by
  rw [shiftedBlockHankel_normalMoment_eq_sum_vecMulVec]
  ext p q
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, blockVandermondeGramFactor, Matrix.of_apply,
    star_mul, Complex.star_def, Complex.conj_ofReal, supportPoint_def, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hreal :
      ((((M i)⁻¹ ^ 2) ^ (s + 1) : ℝ) : ℂ) =
      (((M i)⁻¹ ^ (s + 1) : ℝ) : ℂ) * (((M i)⁻¹ ^ (s + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hreal]
  ring

/-- **Finite-rank bound (`eq:rankbound`)**: the rank of the shifted normal block-Hankel matrix
`H_r^{(s)}` does not exceed the number of sterile states with nonzero Yukawa column `y_i ≠ 0`. -/
theorem shiftedBlockHankel_rank_le_coupledCount [Fintype α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (r s : ℕ) :
    (shiftedBlockHankel (normalMoment M Y) r s).rank ≤
      Fintype.card {i : ι // Y.col i ≠ 0} := by
  classical
  rw [shiftedBlockHankel_normalMoment_eq_sum_vecMulVec]
  set coupled : Finset ι := Finset.univ.filter fun i ↦ Y.col i ≠ 0
  have hsum_eq :
      (∑ i : ι, (((supportPoint M i) ^ (s + 1) : ℝ) : ℂ) •
        Matrix.vecMulVec (blockVandermondeVec M Y r i)
          (star (blockVandermondeVec M Y r i))) =
      ∑ i ∈ coupled, (((supportPoint M i) ^ (s + 1) : ℝ) : ℂ) •
        Matrix.vecMulVec (blockVandermondeVec M Y r i)
          (star (blockVandermondeVec M Y r i)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    have hy : Y.col i = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hya : ∀ a : α, Y a i = 0 := fun a ↦ congrFun hy a
    have hw : blockVandermondeVec M Y r i = 0 := by
      ext p
      simp [blockVandermondeVec_apply, hya p.2]
    simp [hw]
  rw [hsum_eq]
  calc
    (∑ i ∈ coupled, (((supportPoint M i) ^ (s + 1) : ℝ) : ℂ) •
        Matrix.vecMulVec (blockVandermondeVec M Y r i)
          (star (blockVandermondeVec M Y r i))).rank
      ≤ ∑ i ∈ coupled, ((((supportPoint M i) ^ (s + 1) : ℝ) : ℂ) •
          Matrix.vecMulVec (blockVandermondeVec M Y r i)
            (star (blockVandermondeVec M Y r i))).rank :=
        matrix_rank_sum_le coupled _
    _ ≤ ∑ _i ∈ coupled, 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact (matrix_rank_smul_le _ _).trans (Matrix.rank_vecMulVec_le _ _)
    _ = Fintype.card {i : ι // Y.col i ≠ 0} := by
        simp [coupled, Fintype.card_subtype]

/-- **Exact block-Hankel rank formula (`eq:blockV`, `eq:HGram`)**: when every sterile mass is
nonzero, `rank H_r^{(s)}` equals the `ℂ`-dimension of the span of the block-Vandermonde vectors
`w_i^{(r)}`. -/
theorem shiftedBlockHankel_rank_eq_finrank_span [Fintype α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (r s : ℕ) (hM : ∀ i, M i ≠ 0) :
    (shiftedBlockHankel (normalMoment M Y) r s).rank =
      Module.finrank ℂ (Submodule.span ℂ (Set.range (blockVandermondeVec M Y r))) := by
  rw [shiftedBlockHankel_normalMoment_eq_gram_mul, Matrix.rank_self_mul_conjTranspose,
    Matrix.rank_eq_finrank_span_cols]
  have hspan :
      Submodule.span ℂ (Set.range (blockVandermondeGramFactor M Y r s).col) =
        Submodule.span ℂ (Set.range (blockVandermondeVec M Y r)) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hcol : (blockVandermondeGramFactor M Y r s).col i =
          (((M i)⁻¹ ^ (s + 1) : ℝ) : ℂ) • blockVandermondeVec M Y r i := by
        ext p
        rfl
      rw [hcol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      set c : ℂ := (((M i)⁻¹ ^ (s + 1) : ℝ) : ℂ)
      have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero (s + 1) (inv_ne_zero (hM i)))
      have hcol : blockVandermondeVec M Y r i =
          c⁻¹ • (blockVandermondeGramFactor M Y r s).col i := by
        ext p
        have hentry : (blockVandermondeGramFactor M Y r s).col i p =
            c * blockVandermondeVec M Y r i p := rfl
        rw [Pi.smul_apply, smul_eq_mul, hentry, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      rw [hcol]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hspan]

/-- Shift invariance of the normal block-Hankel rank: `rank H_r^{(s)} = rank H_r^{(0)}` for all
`s ≥ 0` when all sterile masses are nonzero. -/
theorem shiftedBlockHankel_rank_eq_zero_shift [Fintype α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (r s : ℕ) (hM : ∀ i, M i ≠ 0) :
    (shiftedBlockHankel (normalMoment M Y) r s).rank =
      (shiftedBlockHankel (normalMoment M Y) r 0).rank := by
  rw [shiftedBlockHankel_rank_eq_finrank_span M Y r s hM,
    shiftedBlockHankel_rank_eq_finrank_span M Y r 0 hM]

end BlockHankelRank

/-! ### 2. Degenerate-Mass Mixed Nambu Rank Witness (Section 5, `y_2 = i y_1`) -/

section DegenerateNambuWitness

variable {α ι : Type*}

/-- Two-flavor, two-sterile Yukawa matrix with aligned columns `y_1 = (1, 0)ᵀ` and
`y_2 = (i, 0)ᵀ = i y_1`. -/
def degenerateAlignedYukawa : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a i ↦ if a = 0 then (if i = 0 then 1 else Complex.I) else 0

/-- Entrywise formula for `degenerateAlignedYukawa`. -/
@[simp, grind =]
theorem degenerateAlignedYukawa_apply (a i : Fin 2) :
    degenerateAlignedYukawa a i = if a = 0 then (if i = 0 then 1 else Complex.I) else 0 :=
  rfl

/-- For two degenerate sterile states (`M_1 = M_2 = M_0`) with aligned Yukawa columns `y_2 = i y_1`,
every anomalous moment `A_n` vanishes identically. -/
theorem anomalousMoment_degenerateAligned_eq_zero (M₀ : ℝ) (n : ℕ) :
    anomalousMoment (fun _ : Fin 2 ↦ M₀) degenerateAlignedYukawa n = 0 := by
  ext a b
  simp only [anomalousMoment_apply, degenerateAlignedYukawa_apply, Fin.sum_univ_two,
    Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> simp [mul_assoc]

/-- In the two-state degenerate aligned witness (`M_1 = M_2 = M_0 > 0`, `y_2 = i y_1`), every
shifted normal block-Hankel matrix `H_r^{(s)}` has rank `1`. -/
theorem shiftedBlockHankel_rank_degenerateAligned {M₀ : ℝ} (hM₀ : 0 < M₀) (r s : ℕ) :
    (shiftedBlockHankel (normalMoment (fun _ : Fin 2 ↦ M₀) degenerateAlignedYukawa) r s).rank =
      1 := by
  have hM : ∀ _ : Fin 2, M₀ ≠ 0 := fun _ ↦ hM₀.ne'
  rw [shiftedBlockHankel_rank_eq_finrank_span _ _ r s hM]
  set M : Fin 2 → ℝ := fun _ ↦ M₀
  set w₀ : Fin (r + 1) × Fin 2 → ℂ := blockVandermondeVec M degenerateAlignedYukawa r 0
  have hw₁ : blockVandermondeVec M degenerateAlignedYukawa r 1 = Complex.I • w₀ := by
    ext p
    rcases p with ⟨k, a⟩
    fin_cases a <;> simp [w₀, blockVandermondeVec_apply, supportPoint_def, mul_comm, M]
  have hrange :
      Set.range (blockVandermondeVec M degenerateAlignedYukawa r) = {w₀, Complex.I • w₀} := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr hw₁
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, hw₁⟩
  have hspan :
      Submodule.span ℂ (Set.range (blockVandermondeVec M degenerateAlignedYukawa r)) =
        Submodule.span ℂ ({w₀} : Set (Fin (r + 1) × Fin 2 → ℂ)) := by
    rw [hrange]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact Submodule.subset_span (Set.mem_singleton w₀)
      · exact Submodule.smul_mem _ Complex.I (Submodule.subset_span (Set.mem_singleton w₀))
    · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hval := congrFun h0 (0, 0)
    simp [w₀, blockVandermondeVec_apply] at hval
  rw [hspan, finrank_span_singleton hw₀_ne]

private def mixedNambuGramFactor (M : ι → ℝ) (Y : Matrix α ι ℂ) (μ : ℝ) (r q : ℕ) :
    Matrix (Fin (r + 1) × (α ⊕ α)) ι ℂ :=
  Matrix.of fun p i ↦
    (((M i)⁻¹ ^ q : ℝ) : ℂ) * (((supportPoint M i) ^ p.1.val : ℝ) : ℂ) * nambuVec M Y μ i p.2

private lemma mixedNambuHankel_eq_gram_mul [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (μ : ℝ) (r : ℕ) {q : ℕ} (hq : 1 ≤ q) (hM : ∀ i, M i ≠ 0) :
    mixedNambuHankel (anomalousMoment M Y) (normalMoment M Y) μ r q =
      mixedNambuGramFactor M Y μ r q * (mixedNambuGramFactor M Y μ r q)ᴴ := by
  ext p t
  have hidx : 1 ≤ p.1.val + t.1.val + q := by omega
  simp only [mixedNambuHankel_apply, nambuMoment_eq_sum_vecMulVec M Y μ hidx hM,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, mixedNambuGramFactor, Matrix.of_apply,
    star_mul, Complex.star_def, Complex.conj_ofReal, supportPoint_def, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow :
      ((((M i)⁻¹ ^ 2) ^ (p.1.val + t.1.val + q) : ℝ) : ℂ) =
      (((M i)⁻¹ ^ q : ℝ) : ℂ) * ((((M i)⁻¹ ^ 2) ^ p.1.val : ℝ) : ℂ) *
        ((((M i)⁻¹ ^ 2) ^ t.1.val : ℝ) : ℂ) * (((M i)⁻¹ ^ q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [hpow]
  ring

/-- In the two-state degenerate aligned witness (`M_1 = M_2 = M_0 > 0`, `y_2 = i y_1`), the mixed
Nambu--Hankel matrix `ℍ_{r,q}^{NG}(μ)` has rank `2` for every `μ ≠ 0`, `r ≥ 0`, and `q ≥ 1`,
resolving both sterile directions even though `A_n = 0` and `rank H_r^{(s)} = 1`. -/
theorem mixedNambuHankel_rank_degenerateAligned {M₀ μ : ℝ} (hM₀ : 0 < M₀) (hμ : μ ≠ 0)
    (r : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (mixedNambuHankel (anomalousMoment (fun _ : Fin 2 ↦ M₀) degenerateAlignedYukawa)
      (normalMoment (fun _ : Fin 2 ↦ M₀) degenerateAlignedYukawa) μ r q).rank = 2 := by
  have hM : ∀ _ : Fin 2, M₀ ≠ 0 := fun _ ↦ hM₀.ne'
  set M : Fin 2 → ℝ := fun _ ↦ M₀
  set Z := mixedNambuGramFactor M degenerateAlignedYukawa μ r q
  rw [mixedNambuHankel_eq_gram_mul M degenerateAlignedYukawa μ r hq hM,
    Matrix.rank_self_mul_conjTranspose, Matrix.rank_eq_finrank_span_cols]
  have hli : LinearIndependent ℂ Z.col := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hc : (((M₀)⁻¹ ^ q : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero q (inv_ne_zero hM₀.ne'))
    have hμM : ((μ / M₀ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_ne_zero hμ hM₀.ne')
    have h1 := congrFun ha (0, Sum.inl 0)
    have h2 := congrFun ha (0, Sum.inr 0)
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.col_apply, Z, mixedNambuGramFactor, Matrix.of_apply, Fin.val_zero, pow_zero,
      Complex.ofReal_one, mul_one, nambuVec_inl, nambuVec_inr, degenerateAlignedYukawa_apply,
      ↓reduceIte, one_ne_zero, star_one, Complex.star_def, Complex.conj_I, M] at h1 h2
    have heq1 : a 0 + a 1 * Complex.I = 0 := by
      have h1' : (((M₀)⁻¹ ^ q : ℝ) : ℂ) * ((μ / M₀ : ℝ) : ℂ) * (a 0 + a 1 * Complex.I) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero hc hμM)
    have heq2 : a 0 - a 1 * Complex.I = 0 := by
      have h2' : (((M₀)⁻¹ ^ q : ℝ) : ℂ) * (a 0 - a 1 * Complex.I) = 0 := by
        linear_combination h2
      exact (mul_eq_zero.mp h2').resolve_left hc
    have ha0 : a 0 = 0 := by
      have h2a0 : (2 : ℂ) * a 0 = 0 := by linear_combination heq1 + heq2
      exact (mul_eq_zero.mp h2a0).resolve_left two_ne_zero
    have ha1 : a 1 = 0 := by
      have h2ia1 : (2 : ℂ) * Complex.I * a 1 = 0 := by linear_combination heq1 - heq2
      exact (mul_eq_zero.mp h2ia1).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    intro i
    fin_cases i
    · exact ha0
    · exact ha1
  have hcard := linearIndependent_iff_card_eq_finrank_span.mp hli
  rw [Set.finrank, Fintype.card_fin] at hcard
  exact hcard.symm

end DegenerateNambuWitness

/-! ### 3. Scalar Trace Moments and Scalar Hankel Rank (`eq:traceHankel`, `eq:scalar-rank`) -/

section ScalarTraceHankel

variable {α ι : Type*}

/-- Scalar trace moment `b_n = Tr B_n` of a matrix moment sequence `B : ℕ → Matrix α α ℂ`. -/
def scalarTraceMoment [Fintype α] (B : ℕ → Matrix α α ℂ) (n : ℕ) : ℂ :=
  (B n).trace

/-- Definitional characterization of `scalarTraceMoment`. -/
theorem scalarTraceMoment_def [Fintype α] (B : ℕ → Matrix α α ℂ) (n : ℕ) :
    scalarTraceMoment B n = (B n).trace :=
  rfl

/-- Expansion of the normal scalar trace moment in Stieltjes residues:
`Tr B_n = ∑_i x_iⁿ Tr R_i`. -/
theorem scalarTraceMoment_normalMoment_eq_sum [Fintype α] [Fintype ι]
    (M : ι → ℝ) (Y : Matrix α ι ℂ) (n : ℕ) :
    scalarTraceMoment (normalMoment M Y) n =
      ∑ i : ι, (((supportPoint M i) ^ n : ℝ) : ℂ) * (normalResidue M Y i).trace := by
  rw [scalarTraceMoment_def, normalMoment_eq_sum_support, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]

/-- Scalar `(r + 1) × (r + 1)` Hankel matrix `h_r = [b_{a+c}]_{a,c=0}^r` formed from a scalar
moment sequence `b : ℕ → ℂ`. -/
def scalarTraceHankel (b : ℕ → ℂ) (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Matrix.of fun a c ↦ b (a.val + c.val)

/-- Definitional characterization of `scalarTraceHankel`. -/
theorem scalarTraceHankel_def (b : ℕ → ℂ) (r : ℕ) :
    scalarTraceHankel b r = Matrix.of fun a c ↦ b (a.val + c.val) :=
  rfl

/-- Entrywise formula for `scalarTraceHankel`. -/
@[simp, grind =]
theorem scalarTraceHankel_apply (b : ℕ → ℂ) (r : ℕ) (a c : Fin (r + 1)) :
    scalarTraceHankel b r a c = b (a.val + c.val) :=
  rfl

/-- Rank upper bound for a `K`-atom scalar moment sequence:
`rank h_r ≤ K` for every Hankel order `r`. -/
theorem scalarTraceHankel_rank_le {K : ℕ} (x w : Fin K → ℝ) {b : ℕ → ℂ}
    (hb : ∀ n : ℕ, b n = ∑ j : Fin K, (((w j * (x j) ^ n : ℝ)) : ℂ)) (r : ℕ) :
    (scalarTraceHankel b r).rank ≤ K := by
  let U : Matrix (Fin (r + 1)) (Fin K) ℂ :=
    Matrix.of fun a j ↦ (((x j) ^ a.val : ℝ) : ℂ)
  let W : Matrix (Fin K) (Fin (r + 1)) ℂ :=
    Matrix.of fun j c ↦ (((w j * (x j) ^ c.val : ℝ)) : ℂ)
  have hfac : scalarTraceHankel b r = U * W := by
    ext a c
    simp only [scalarTraceHankel_apply, hb, Matrix.mul_apply, U, W, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_mul]
    congr 1
    rw [pow_add]
    ring
  rw [hfac]
  exact (Matrix.rank_mul_le_left U W).trans
    ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_fin K))

/-- **Exact scalar Hankel rank (`eq:scalar-rank`)**: for `K` distinct real support points `x_j`
and strictly positive scalar weights `w_j > 0`, `rank h_r = K` whenever `K ≤ r + 1`. -/
theorem scalarTraceHankel_rank_eq {K : ℕ} {x w : Fin K → ℝ}
    (hx : Function.Injective x) (hw : ∀ j : Fin K, 0 < w j) {b : ℕ → ℂ}
    (hb : ∀ n : ℕ, b n = ∑ j : Fin K, (((w j * (x j) ^ n : ℝ)) : ℂ))
    {r : ℕ} (hK : K ≤ r + 1) :
    (scalarTraceHankel b r).rank = K := by
  refine le_antisymm (scalarTraceHankel_rank_le x w hb r) ?_
  let emb : Fin K → Fin (r + 1) := Fin.castLE hK
  let Hsub : Matrix (Fin K) (Fin K) ℂ := (scalarTraceHankel b r).submatrix emb emb
  let V : Matrix (Fin K) (Fin K) ℂ := Matrix.vandermonde fun j : Fin K ↦ (x j : ℂ)
  let D : Matrix (Fin K) (Fin K) ℂ := Matrix.diagonal fun j : Fin K ↦ (w j : ℂ)
  have hsub_eq : Hsub = Vᵀ * D * V := by
    ext a c
    simp only [Hsub, Matrix.submatrix_apply, scalarTraceHankel_apply, emb, Fin.val_castLE, hb,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.vandermonde_apply, V, D]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1
      rw [pow_add]
      ring
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact Complex.ofReal_injective.comp hx
  have hD_det : D.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro j _
    exact Complex.ofReal_ne_zero.mpr (hw j).ne'
  have hHsub_det : Hsub.det ≠ 0 := by
    rw [hsub_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hV_det hD_det) hV_det
  have hHsub_rank : Hsub.rank = K :=
    (Matrix.rank_of_det_ne_zero hHsub_det).trans (Fintype.card_fin K)
  rw [← hHsub_rank]
  exact Matrix.rank_submatrix_le (scalarTraceHankel b r) emb emb

end ScalarTraceHankel

/-! ### 4. Minimal Realization Order (`eq:min-realization`) -/

section MinimalRealization

variable {α : Type*}

/-- Minimal realization order `d_min = ∑_{j=1}^K rank R_j` of a finite matrix-valued Stieltjes
measure with aggregate residues `R : Fin K → Matrix α α ℂ`. -/
def minimalRealizationOrder [Fintype α] {K : ℕ} (R : Fin K → Matrix α α ℂ) : ℕ :=
  ∑ j : Fin K, (R j).rank

/-- Definitional characterization of `minimalRealizationOrder`. -/
theorem minimalRealizationOrder_def [Fintype α] {K : ℕ} (R : Fin K → Matrix α α ℂ) :
    minimalRealizationOrder R = ∑ j : Fin K, (R j).rank :=
  rfl

/-- Trivial flavor-dimension bound `d_min ≤ K * |α|`. -/
theorem minimalRealizationOrder_le [Fintype α] {K : ℕ} (R : Fin K → Matrix α α ℂ) :
    minimalRealizationOrder R ≤ K * Fintype.card α := by
  rw [minimalRealizationOrder_def]
  calc
    ∑ j : Fin K, (R j).rank ≤ ∑ _j : Fin K, Fintype.card α :=
      Finset.sum_le_sum fun j _ ↦ Matrix.rank_le_card_width (R j)
    _ = K * Fintype.card α := by simp

/-- When every aggregate residue `R_j` has rank `1` (nondegenerate sterile masses with nonzero
Yukawa columns), the minimal realization order equals the support count `d_min = K`. -/
theorem minimalRealizationOrder_eq_of_rank_one [Fintype α] {K : ℕ} (R : Fin K → Matrix α α ℂ)
    (hR : ∀ j : Fin K, (R j).rank = 1) :
    minimalRealizationOrder R = K := by
  rw [minimalRealizationOrder_def]
  simp [hR]

/-- **Minimal realization order bound (`eq:min-realization`)**: the rank of every unshifted
block-Hankel matrix `H_r^{(0)}` built from `B_n = ∑_{j=1}^K x_jⁿ R_j` is bounded above by
`d_min = ∑_{j=1}^K rank R_j`. -/
theorem shiftedBlockHankel_rank_le_minimalRealizationOrder [Fintype α] {K : ℕ}
    (x : Fin K → ℝ) (R : Fin K → Matrix α α ℂ) (r : ℕ) :
    (shiftedBlockHankel (fun n ↦ ∑ j : Fin K, (((x j) ^ n : ℝ) : ℂ) • R j) r 0).rank ≤
      minimalRealizationOrder R := by
  have hdecomp :
      shiftedBlockHankel (fun n ↦ ∑ j : Fin K, (((x j) ^ n : ℝ) : ℂ) • R j) r 0 =
        ∑ j : Fin K, shiftedBlockHankel (fun n ↦ (((x j) ^ n : ℝ) : ℂ) • R j) r 0 := by
    ext p q
    simp [shiftedBlockHankel_apply, Matrix.sum_apply]
  rw [hdecomp, minimalRealizationOrder_def]
  refine (matrix_rank_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  obtain ⟨L, U, hLU⟩ := Matrix.exists_eq_mul_fin_rank (R j)
  let P : Matrix (Fin (r + 1) × α) (Fin (R j).rank) ℂ :=
    Matrix.of fun p k ↦ (((x j) ^ p.1.val : ℝ) : ℂ) * L p.2 k
  let Q : Matrix (Fin (R j).rank) (Fin (r + 1) × α) ℂ :=
    Matrix.of fun k q ↦ (((x j) ^ q.1.val : ℝ) : ℂ) * U k q.2
  have hterm :
      shiftedBlockHankel (fun n ↦ (((x j) ^ n : ℝ) : ℂ) • R j) r 0 = P * Q := by
    ext p q
    simp only [shiftedBlockHankel_apply, Matrix.smul_apply, hLU, Matrix.mul_apply,
      smul_eq_mul, add_zero, P, Q, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add, Complex.ofReal_mul]
    ring
  rw [hterm]
  exact (Matrix.rank_mul_le_left P Q).trans
    ((Matrix.rank_le_card_width P).trans_eq (Fintype.card_fin _))

end MinimalRealization

end Papers.arxiv_2609_00888
