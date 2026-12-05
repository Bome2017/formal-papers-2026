module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Anju, P. G. Romeo, "Cross-connections of
   the normed algebra of finite rank bounded operators on a Hilbert space", arXiv:2606.17796,
   https://arxiv.org/abs/2606.17796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17796.CompactOperators
public import Papers.arxiv_2606_17796.DualCones
public import Papers.arxiv_2606_17796.LinkedCones
public import PaperLib.Analysis.OperatorIdeal.FiniteRank
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.RingTheory.TwoSidedIdeal.Instances

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Case-2 Disproofs and Section 4 Obstructions (`arXiv:2606.17796`)

Standing-hypothesis non-vacuity on $\ell^2(\mathbb{N}, \mathbb{C})$, Case-2 disproofs under
standard Lean axioms of erroneous Section 4 and Section 3.1 statements in Anju–Romeo
(`arXiv:2606.17796`), algebraic/topological obstructions for the cone closure
$\overline{F\mathscr{P}(H)} \subseteq B\mathscr{P}(H)$, and the cross-connection reflection witness.

## Main declarations

- `Papers.arxiv_2606_17796.L2NatComplex`,
  `Papers.arxiv_2606_17796.standing_hypotheses_nonvacuous`,
  `Papers.arxiv_2606_17796.l2NatComplex_crossConnection_witness`.
- `Papers.arxiv_2606_17796.diagHarmonicL2`,
  `Papers.arxiv_2606_17796.diagTruncL2`,
  `Papers.arxiv_2606_17796.isCompactOperator_diagHarmonicL2`,
  `Papers.arxiv_2606_17796.isSelfAdjoint_diagHarmonicL2`,
  `Papers.arxiv_2606_17796.ker_diagHarmonicL2_eq_bot`,
  `Papers.arxiv_2606_17796.zero_mem_spectrum_diagHarmonicL2`.
- `Papers.arxiv_2606_17796.not_all_nonSurjective_induce_operatorCone`,
  `Papers.arxiv_2606_17796.exists_compact_zero_mem_spectrum_not_operatorCone`,
  `Papers.arxiv_2606_17796.not_spectrum_eq_operatorCone_adjoint`,
  `Papers.arxiv_2606_17796.not_forall_mem_spectrum_operatorCone_selfAdjoint`.
- `Papers.arxiv_2606_17796.compactConeClosure`,
  `Papers.arxiv_2606_17796.mem_compactConeClosure_iff_isCompactOperator`,
  `Papers.arxiv_2606_17796.compactConeClosureSubsemigroup`,
  `Papers.arxiv_2606_17796.diagEvenL2`,
  `Papers.arxiv_2606_17796.diagOddL2`,
  `Papers.arxiv_2606_17796.exists_compactConeClosure_add_not_boundedProperCone`,
  `Papers.arxiv_2606_17796.not_exists_add_extending_finiteRankProperCone`,
  `Papers.arxiv_2606_17796.exists_cauchySeq_finiteRankProperCone_no_limit`,
  `Papers.arxiv_2606_17796.not_complete_finiteRankProperCone`,
  `Papers.arxiv_2606_17796.not_complete_compactConeClosure`,
  `Papers.arxiv_2606_17796.isEmpty_mulEquiv_compactConeClosure_compactIdeal`,
  `Papers.arxiv_2606_17796.isEmpty_mulEquiv_compactConeClosure_compactIdeal_op`.
- `Papers.arxiv_2606_17796.not_conjLinear_dualBoundedConeOfOp_l2`.

## Source correspondence

- `sn-article.tex`:
  - Lines 249, 253 (`not_conjLinear_dualBoundedConeOfOp_l2`).
  - Line 352 (`not_all_nonSurjective_induce_operatorCone`).
  - Theorem at lines 367–369 (`not_spectrum_eq_operatorCone_adjoint`).
  - Theorem at lines 371–373, Part 2 (`not_forall_mem_spectrum_operatorCone_selfAdjoint`).
  - Definition & Theorem at lines 375–387 (`compactConeClosure`, non-additivity,
    incompleteness, `isEmpty_mulEquiv_compactConeClosure_compactIdeal`,
    `isEmpty_mulEquiv_compactConeClosure_compactIdeal_op`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_17796

open Filter Topology
open scoped InnerProduct lp

attribute [local instance] FinDimSubspaceCat.finiteDimensional
/-! ### 1. Canonical Hilbert Space $\ell^2(\mathbb{N}, \mathbb{C})$ and Diagonal Operators -/

/-- Canonical infinite-dimensional complex separable Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$.
-/
abbrev L2NatComplex : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma l2NatComplex_single_ne_zero (n : ℕ) :
    (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) : L2NatComplex) ≠ 0 := fun h ↦ by
  simpa [lp.single_apply] using congrArg (fun f : L2NatComplex ↦ f n) h

/-- `L2NatComplex` is nontrivial. -/
theorem nontrivial_l2NatComplex : Nontrivial L2NatComplex :=
  ⟨⟨lp.single 2 0 (1 : ℂ), 0, l2NatComplex_single_ne_zero 0⟩⟩

/-- Standing-hypothesis non-vacuity witness: there exists a nontrivial infinite-dimensional
complex Hilbert space (`L2NatComplex`). -/
theorem standing_hypotheses_nonvacuous :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      Nontrivial H ∧ ¬ FiniteDimensional ℂ H :=
  ⟨L2NatComplex, inferInstance, inferInstance, inferInstance,
    nontrivial_l2NatComplex, lp.not_finiteDimensional_l2_nat_complex⟩

section DiagonalHelpers

private lemma diag_memℓp (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (x : L2NatComplex) : Memℓp (fun n ↦ w n * x n) 2 := by
  refine (lp.memℓp ((C : ℂ) • x)).mono' fun n ↦ ?_
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hC]
  exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)

private noncomputable def diagBoundedL2 (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ n, ‖w n‖ ≤ C) : L2NatComplex →L[ℂ] L2NatComplex :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ w n * x n, diag_memℓp w C hC hw x⟩
      map_add' := fun x y ↦ Subtype.ext <| funext fun n ↦ by
        change w n * (x + y) n = w n * x n + w n * y n
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ Subtype.ext <| funext fun n ↦ by
        change w n * (c • x) n = c * (w n * x n)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    C
    (fun x ↦ by
      have hle : ‖(⟨fun n ↦ w n * x n, diag_memℓp w C hC hw x⟩ : L2NatComplex)‖ ≤
          ‖(C : ℂ) • x‖ := by
        refine lp.norm_mono (by norm_num) fun n ↦ ?_
        change ‖w n * x n‖ ≤ ‖((C : ℂ) • x) n‖
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)
      calc ‖(⟨fun n ↦ w n * x n, diag_memℓp w C hC hw x⟩ : L2NatComplex)‖
          ≤ ‖(C : ℂ) • x‖ := hle
        _ = ‖(C : ℂ)‖ * ‖x‖ := norm_smul _ _
        _ = C * ‖x‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hC])

private lemma diagBoundedL2_apply (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (x : L2NatComplex) (n : ℕ) : diagBoundedL2 w C hC hw x n = w n * x n := rfl

private lemma norm_diagBoundedL2_le (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C) :
    ‖diagBoundedL2 w C hC hw‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

private noncomputable def diagFiniteTruncL2 (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ n, ‖w n‖ ≤ C) (N : ℕ) : L2NatComplex →L[ℂ] L2NatComplex :=
  diagBoundedL2 (fun n ↦ if n < N then w n else 0) C hC fun n ↦ by
    split_ifs
    · exact hw n
    · simpa using hC

private lemma diagFiniteTruncL2_apply (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ n, ‖w n‖ ≤ C)
    (N : ℕ) (x : L2NatComplex) (n : ℕ) :
    diagFiniteTruncL2 w C hC hw N x n = if n < N then w n * x n else 0 := by
  rw [diagFiniteTruncL2, diagBoundedL2_apply]
  split_ifs <;> simp

private lemma diagFiniteTruncL2_hasFiniteRange (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ n, ‖w n‖ ≤ C) (N : ℕ) :
    ((diagFiniteTruncL2 w C hC hw N : L2NatComplex →L[ℂ] L2NatComplex) :
      L2NatComplex →ₗ[ℂ] L2NatComplex).HasFiniteRange := by
  let S : Set L2NatComplex := (fun n ↦ lp.single 2 n (1 : ℂ)) '' (Finset.range N : Set ℕ)
  have hSfin : S.Finite := (Finset.finite_toSet (Finset.range N)).image _
  have hle : LinearMap.range ((diagFiniteTruncL2 w C hC hw N : L2NatComplex →L[ℂ] L2NatComplex) :
      L2NatComplex →ₗ[ℂ] L2NatComplex) ≤ Submodule.span ℂ S := by
    rintro _ ⟨x, rfl⟩
    have heq : diagFiniteTruncL2 w C hC hw N x =
        ∑ n ∈ Finset.range N, (w n * x n) • lp.single 2 n (1 : ℂ) := by
      ext m
      rw [diagFiniteTruncL2_apply, lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul]
      by_cases hm : m < N
      · simp only [hm, ↓reduceIte]
        rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm
          simp [Ne.symm hbm]
        · intro hm_not
          exact False.elim (hm_not (Finset.mem_range.mpr hm))
      · simp only [hm, ↓reduceIte]
        refine (Finset.sum_eq_zero fun b hb ↦ ?_).symm
        have hbm : m ≠ b := fun h ↦ hm (h ▸ Finset.mem_range.mp hb)
        simp [hbm]
    change diagFiniteTruncL2 w C hC hw N x ∈ Submodule.span ℂ S
    rw [heq]
    exact Submodule.sum_mem _ fun n hn ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  have _ : FiniteDimensional ℂ (Submodule.span ℂ S) := FiniteDimensional.span_of_finite ℂ hSfin
  have _ : FiniteDimensional ℂ (LinearMap.range ((diagFiniteTruncL2 w C hC hw N :
      L2NatComplex →L[ℂ] L2NatComplex) : L2NatComplex →ₗ[ℂ] L2NatComplex)) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.mp inferInstance

private lemma norm_sub_diagFiniteTruncL2_le (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ n, ‖w n‖ ≤ C) (hw_harm : ∀ n, ‖w n‖ ≤ 1 / ((n : ℝ) + 1)) (N : ℕ) :
    ‖diagBoundedL2 w C hC hw - diagFiniteTruncL2 w C hC hw N‖ ≤ 1 / ((N : ℝ) + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hle : ‖(diagBoundedL2 w C hC hw - diagFiniteTruncL2 w C hC hw N) x‖ ≤
      ‖((1 / ((N : ℝ) + 1) : ℝ) : ℂ) • x‖ := by
    refine lp.norm_mono (by norm_num) fun n ↦ ?_
    change ‖diagBoundedL2 w C hC hw x n - diagFiniteTruncL2 w C hC hw N x n‖ ≤
      ‖((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * x n‖
    rw [diagBoundedL2_apply, diagFiniteTruncL2_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr hNpos.le)]
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte, sub_self, norm_zero]
      positivity
    · simp only [hn, ↓reduceIte, sub_zero, norm_mul]
      have hnle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have hNn : N ≤ n := Nat.le_of_not_lt hn
        exact_mod_cast Nat.succ_le_succ hNn
      exact mul_le_mul_of_nonneg_right
        ((hw_harm n).trans (one_div_le_one_div_of_le hNpos hnle)) (norm_nonneg _)
  calc ‖(diagBoundedL2 w C hC hw - diagFiniteTruncL2 w C hC hw N) x‖
      ≤ ‖((1 / ((N : ℝ) + 1) : ℝ) : ℂ) • x‖ := hle
    _ = ‖((1 / ((N : ℝ) + 1) : ℝ) : ℂ)‖ * ‖x‖ := norm_smul _ _
    _ = (1 / ((N : ℝ) + 1)) * ‖x‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hNpos.le)]

private lemma tendsto_diagFiniteTruncL2 (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ n, ‖w n‖ ≤ C) (hw_harm : ∀ n, ‖w n‖ ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto (diagFiniteTruncL2 w C hC hw) atTop (nhds (diagBoundedL2 w C hC hw)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [norm_sub_rev]
  exact norm_sub_diagFiniteTruncL2_le w C hC hw hw_harm N

private lemma isCompactOperator_diagBoundedL2_of_harmonic (w : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ n, ‖w n‖ ≤ C) (hw_harm : ∀ n, ‖w n‖ ≤ 1 / ((n : ℝ) + 1)) :
    IsCompactOperator (diagBoundedL2 w C hC hw) :=
  isCompactOperator_of_tendsto (tendsto_diagFiniteTruncL2 w C hC hw hw_harm)
    (Filter.Eventually.of_forall fun N ↦
      (diagFiniteTruncL2_hasFiniteRange w C hC hw N).isCompactOperator)

private lemma harmonic_weight_norm_le (n : ℕ) :
    ‖(1 : ℂ) / ((n : ℂ) + 1)‖ ≤ 1 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_div, norm_one]
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le]

private lemma harmonic_weight_norm_le_one (n : ℕ) :
    ‖(1 : ℂ) / ((n : ℂ) + 1)‖ ≤ 1 :=
  (harmonic_weight_norm_le n).trans
    (div_le_one_of_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) (by positivity))

end DiagonalHelpers

/-- Diagonal compact self-adjoint injective operator `x n ↦ (1 / (n + 1)) * x n` on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def diagHarmonicL2 : L2NatComplex →L[ℂ] L2NatComplex :=
  diagBoundedL2 (fun n ↦ 1 / ((n : ℂ) + 1)) 1 zero_le_one harmonic_weight_norm_le_one

@[simp, grind =]
theorem diagHarmonicL2_apply (x : L2NatComplex) (n : ℕ) :
    diagHarmonicL2 x n = (1 / ((n : ℂ) + 1)) * x n := by rfl

/-- Operator norm bound `‖diagHarmonicL2‖ ≤ 1`. -/
theorem norm_diagHarmonicL2_le : ‖diagHarmonicL2‖ ≤ 1 :=
  norm_diagBoundedL2_le _ 1 zero_le_one harmonic_weight_norm_le_one

/-- `diagHarmonicL2` is symmetric as a linear endomorphism. -/
theorem isSymmetric_diagHarmonicL2 :
    (diagHarmonicL2 : L2NatComplex →ₗ[ℂ] L2NatComplex).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [diagHarmonicL2_apply, diagHarmonicL2_apply]
  change inner ℂ ((1 / ((n : ℂ) + 1)) • x n) (y n) = inner ℂ (x n) ((1 / ((n : ℂ) + 1)) • y n)
  rw [inner_smul_left, inner_smul_right]
  simp only [starRingEnd_apply, star_div₀, star_one, star_add, star_natCast]

/-- `diagHarmonicL2` is self-adjoint. -/
theorem isSelfAdjoint_diagHarmonicL2 : IsSelfAdjoint diagHarmonicL2 :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr isSymmetric_diagHarmonicL2

/-- Finite-rank truncation of `diagHarmonicL2` onto coordinates `< N`. -/
noncomputable def diagTruncL2 (N : ℕ) : L2NatComplex →L[ℂ] L2NatComplex :=
  diagFiniteTruncL2 (fun n ↦ 1 / ((n : ℂ) + 1)) 1 zero_le_one harmonic_weight_norm_le_one N

@[simp, grind =]
theorem diagTruncL2_apply (N : ℕ) (x : L2NatComplex) (n : ℕ) :
    diagTruncL2 N x n = if n < N then (1 / ((n : ℂ) + 1)) * x n else 0 := by
  exact diagFiniteTruncL2_apply _ 1 zero_le_one harmonic_weight_norm_le_one N x n

/-- Each truncation `diagTruncL2 N` has finite-dimensional range. -/
theorem hasFiniteRange_diagTruncL2 (N : ℕ) :
    ((diagTruncL2 N : L2NatComplex →L[ℂ] L2NatComplex) :
      L2NatComplex →ₗ[ℂ] L2NatComplex).HasFiniteRange :=
  diagFiniteTruncL2_hasFiniteRange _ 1 zero_le_one harmonic_weight_norm_le_one N

/-- Each truncation `diagTruncL2 N` lies in `finiteRankSubalgebra ℂ L2NatComplex`. -/
theorem diagTruncL2_mem_finiteRankSubalgebra (N : ℕ) :
    diagTruncL2 N ∈ finiteRankSubalgebra ℂ L2NatComplex :=
  mem_finiteRankSubalgebra_iff.mpr (hasFiniteRange_diagTruncL2 N)

/-- Operator-norm error bound `‖diagHarmonicL2 - diagTruncL2 N‖ ≤ 1 / (N + 1)`. -/
theorem norm_diagHarmonicL2_sub_diagTruncL2_le (N : ℕ) :
    ‖diagHarmonicL2 - diagTruncL2 N‖ ≤ 1 / ((N : ℝ) + 1) :=
  norm_sub_diagFiniteTruncL2_le _ 1 zero_le_one harmonic_weight_norm_le_one
    harmonic_weight_norm_le N

/-- The finite-rank truncations `diagTruncL2 N` converge in operator norm to `diagHarmonicL2`. -/
theorem tendsto_diagTruncL2 : Filter.Tendsto diagTruncL2 Filter.atTop (nhds diagHarmonicL2) :=
  tendsto_diagFiniteTruncL2 _ 1 zero_le_one harmonic_weight_norm_le_one harmonic_weight_norm_le

/-- `diagHarmonicL2` is a compact operator on `L2NatComplex`. -/
theorem isCompactOperator_diagHarmonicL2 : IsCompactOperator diagHarmonicL2 :=
  isCompactOperator_diagBoundedL2_of_harmonic _ 1 zero_le_one harmonic_weight_norm_le_one
    harmonic_weight_norm_le

/-- `diagHarmonicL2` is injective, i.e., its kernel is trivial. -/
theorem ker_diagHarmonicL2_eq_bot :
    LinearMap.ker (diagHarmonicL2 : L2NatComplex →ₗ[ℂ] L2NatComplex) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext n
  have hx' : diagHarmonicL2 x = 0 := LinearMap.mem_ker.mp hx
  have hn := congrArg (fun f : L2NatComplex ↦ f n) hx'
  rw [diagHarmonicL2_apply, lp.coeFn_zero, Pi.zero_apply] at hn
  have hne : (1 / ((n : ℂ) + 1) : ℂ) ≠ 0 := by
    refine one_div_ne_zero fun h0 ↦ ?_
    have hre : ((n : ℂ) + 1).re = 0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re] at hre
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  exact (mul_eq_zero.mp hn).resolve_left hne

/-- `diagHarmonicL2` is not surjective because it is compact on an infinite-dimensional space. -/
theorem range_ne_top_diagHarmonicL2 :
    LinearMap.range (diagHarmonicL2 : L2NatComplex →ₗ[ℂ] L2NatComplex) ≠ ⊤ :=
  range_ne_top_of_isCompactOperator lp.not_finiteDimensional_l2_nat_complex
    isCompactOperator_diagHarmonicL2

/-- Zero belongs to the spectrum of `diagHarmonicL2`. -/
theorem zero_mem_spectrum_diagHarmonicL2 : (0 : ℂ) ∈ spectrum ℂ diagHarmonicL2 := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub]
  intro hunit
  have hunit' : IsUnit diagHarmonicL2 := by simpa using hunit.neg
  exact range_ne_top_diagHarmonicL2
    (LinearMap.range_eq_top.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hunit').2)

/-! ### 2. Case-2 Disproofs of Lines 352, 367–369, and 371–373 Part 2 -/

/-- Because `diagHarmonicL2` has trivial kernel, it induces no normal cone in $\mathscr{P}(H)$.
-/
theorem not_isOperatorCone_diagHarmonicL2 :
    ¬ IsOperatorCone (diagHarmonicL2 : L2NatComplex →ₗ[ℂ] L2NatComplex) := fun hc ↦
  (isOperatorCone_iff.mp hc).2 ker_diagHarmonicL2_eq_bot

/-- Disproof of the prose characterization at `sn-article.tex:352`: on an infinite-dimensional
Hilbert space, not every non-surjective bounded operator induces a normal cone in $\mathscr{P}(H)$.
-/
theorem not_all_nonSurjective_induce_operatorCone :
    ¬ (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ∀ T : H →L[ℂ] H, LinearMap.range (T : H →ₗ[ℂ] H) ≠ ⊤ →
          IsOperatorCone (T : H →ₗ[ℂ] H)) := fun hall ↦
  not_isOperatorCone_diagHarmonicL2 (hall diagHarmonicL2 range_ne_top_diagHarmonicL2)

/-- Concrete witness refuting `sn-article.tex:367–369` at $\lambda = 0$: `diagHarmonicL2` is a
compact operator on the infinite-dimensional Hilbert space `L2NatComplex` with $0 \in \sigma(T)$,
yet $\delta^{T^* - \bar{0} I} = \delta^T \notin T\mathscr{P}(H)$. -/
theorem exists_compact_zero_mem_spectrum_not_operatorCone :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      ¬ FiniteDimensional ℂ H ∧
      ∃ T : H →L[ℂ] H, IsCompactOperator T ∧ (0 : ℂ) ∈ spectrum ℂ T ∧
        ¬ IsOperatorCone ((T† - star (0 : ℂ) • 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
  refine ⟨L2NatComplex, inferInstance, inferInstance, inferInstance,
    lp.not_finiteDimensional_l2_nat_complex, diagHarmonicL2, isCompactOperator_diagHarmonicL2,
    zero_mem_spectrum_diagHarmonicL2, ?_⟩
  rw [star_zero, zero_smul, sub_zero, isSelfAdjoint_diagHarmonicL2.adjoint_eq]
  exact not_isOperatorCone_diagHarmonicL2

/-- **Case-2 disproof of `sn-article.tex:367–369`**: for compact operators on an
infinite-dimensional Hilbert space, $\sigma(T)$ is strictly larger than
$\{\lambda \in \mathbb{C} : \delta^{T^* - \bar\lambda I} \in T\mathscr{P}(H)\}$ because $0$ may
lie in $\sigma(T)$ while $T^*$ is injective. -/
theorem not_spectrum_eq_operatorCone_adjoint :
    ¬ (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ¬ FiniteDimensional ℂ H →
        ∀ T : H →L[ℂ] H, IsCompactOperator T →
          spectrum ℂ T =
            {lam : ℂ | IsOperatorCone ((T† - star lam • 1 : H →L[ℂ] H) : H →ₗ[ℂ] H)}) := by
  intro hall
  obtain ⟨H, _, _, _, hinf, T, hcomp, hmem, hnot⟩ :=
    exists_compact_zero_mem_spectrum_not_operatorCone
  have heq := hall hinf T hcomp
  rw [heq] at hmem
  exact hnot hmem

/-- Witness showing that for self-adjoint compact `diagHarmonicL2`, $0 \in \sigma(T)$ yet
`diagHarmonicL2 - 0 • 1` induces no normal cone in $\mathscr{P}(H)$ (`sn-article.tex:371–373`). -/
theorem diagHarmonicL2_compact_selfAdjoint_zero_spectrum_not_operatorCone :
    IsCompactOperator diagHarmonicL2 ∧ IsSelfAdjoint diagHarmonicL2 ∧
      (0 : ℂ) ∈ spectrum ℂ diagHarmonicL2 ∧
      ¬ IsOperatorCone ((diagHarmonicL2 - (0 : ℂ) • 1 :
        L2NatComplex →L[ℂ] L2NatComplex) : L2NatComplex →ₗ[ℂ] L2NatComplex) := by
  refine ⟨isCompactOperator_diagHarmonicL2, isSelfAdjoint_diagHarmonicL2,
    zero_mem_spectrum_diagHarmonicL2, ?_⟩
  simpa using not_isOperatorCone_diagHarmonicL2

/-- Dependency witness for `sn-article.tex:371–373`, Part 2: compactness and self-adjointness do
not guarantee that $\delta^{T - \lambda I} \in T\mathscr{P}(H)$ for all $\lambda \in \sigma(T)$.
-/
theorem not_forall_mem_spectrum_operatorCone_selfAdjoint :
    ¬ (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        ∀ T : H →L[ℂ] H, IsCompactOperator T → IsSelfAdjoint T →
          ∀ lam ∈ spectrum ℂ T,
            IsOperatorCone ((T - lam • 1 : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
  intro hall
  obtain ⟨hc, hsa, hmem, hnot⟩ := diagHarmonicL2_compact_selfAdjoint_zero_spectrum_not_operatorCone
  exact hnot (hall diagHarmonicL2 hc hsa 0 hmem)

/-! ### 3. Cone Closure $\overline{F\mathscr{P}(H)}$ and Obstructions to Theorem @ 385–387 -/

section CompactConeClosure

variable (𝕜 H : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Sequential closure $\overline{F\mathscr{P}(H)}$ of `FiniteRankProperCone` inside
`BoundedProperCone 𝕜 H` under `ProperConeConvergesTo` (`sn-article.tex:375–387`). -/
def compactConeClosure : Set (BoundedProperCone 𝕜 H) :=
  {δ : BoundedProperCone 𝕜 H | ∃ δseq : ℕ → FiniteRankProperCone 𝕜 H,
    ProperConeConvergesTo (fun n ↦ (δseq n).toBoundedProperCone) δ}

theorem compactConeClosure_def :
    compactConeClosure 𝕜 H =
      {δ : BoundedProperCone 𝕜 H | ∃ δseq : ℕ → FiniteRankProperCone 𝕜 H,
        ProperConeConvergesTo (fun n ↦ (δseq n).toBoundedProperCone) δ} := by rfl

variable {𝕜 H}

theorem mem_compactConeClosure_iff (δ : BoundedProperCone 𝕜 H) :
    δ ∈ compactConeClosure 𝕜 H ↔
      ∃ δseq : ℕ → FiniteRankProperCone 𝕜 H,
        ProperConeConvergesTo (fun n ↦ (δseq n).toBoundedProperCone) δ := Iff.rfl

/-- `compactConeClosure 𝕜 H` is closed under bounded normal cone multiplication. -/
theorem compactConeClosure_mul_mem {δ₁ δ₂ : BoundedProperCone 𝕜 H}
    (h₁ : δ₁ ∈ compactConeClosure 𝕜 H) (h₂ : δ₂ ∈ compactConeClosure 𝕜 H) :
    δ₁ * δ₂ ∈ compactConeClosure 𝕜 H := by
  obtain ⟨s₁, hs₁⟩ := (mem_compactConeClosure_iff δ₁).mp h₁
  obtain ⟨s₂, hs₂⟩ := (mem_compactConeClosure_iff δ₂).mp h₂
  refine ⟨fun n ↦ s₁ n * s₂ n, (properConeConvergesTo_iff_tendsto_nhds _ _).mpr ?_⟩
  have ht₁ := (properConeConvergesTo_iff_tendsto_nhds _ _).mp hs₁
  have ht₂ := (properConeConvergesTo_iff_tendsto_nhds _ _).mp hs₂
  simpa [FiniteRankProperCone.mul_toBoundedProperCone, boundedProperConeOp_mul] using ht₂.mul ht₁

variable (𝕜 H)

/-- Subsemigroup $\overline{F\mathscr{P}(H)} \subseteq B\mathscr{P}(H)$ under bounded normal cone
multiplication. -/
noncomputable def compactConeClosureSubsemigroup : Subsemigroup (BoundedProperCone 𝕜 H) where
  carrier := compactConeClosure 𝕜 H
  mul_mem' h₁ h₂ := compactConeClosure_mul_mem h₁ h₂

theorem compactConeClosureSubsemigroup_def :
    (compactConeClosureSubsemigroup 𝕜 H : Set (BoundedProperCone 𝕜 H)) =
      compactConeClosure 𝕜 H := by rfl

variable {𝕜 H}

@[simp, grind =]
theorem mem_compactConeClosureSubsemigroup_iff (δ : BoundedProperCone 𝕜 H) :
    δ ∈ compactConeClosureSubsemigroup 𝕜 H ↔ δ ∈ compactConeClosure 𝕜 H := Iff.rfl

end CompactConeClosure

/-- In infinite dimensions, `δ ∈ compactConeClosure 𝕜 H` holds iff `boundedProperConeOp δ` is
a compact operator (automatically having `range ≠ ⊤` and `ker ≠ ⊥` from `BoundedProperCone`). -/
theorem mem_compactConeClosure_iff_isCompactOperator {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional 𝕜 H) (δ : BoundedProperCone 𝕜 H) :
    δ ∈ compactConeClosure 𝕜 H ↔ IsCompactOperator (boundedProperConeOp δ) := by
  constructor
  · rintro ⟨δseq, hconv⟩
    have htend := (properConeConvergesTo_iff_tendsto_nhds _ _).mp hconv
    refine isCompactOperator_of_tendsto htend (Filter.Eventually.of_forall fun n ↦ ?_)
    exact (mem_finiteRankSubalgebra_iff.mp (δseq n).mem_finiteRankSubalgebra).isCompactOperator
  · intro hcomp
    obtain ⟨S, hr, hk, hconv⟩ :=
      exists_finiteRank_convergesTo_boundedProperCone_of_isCompactOperator hinf hcomp
        (boundedProperConeOp_ker_ne_bot δ)
    let δseq : ℕ → FiniteRankProperCone 𝕜 H := fun n ↦
      ⟨boundedProperConeOfOp (S n : H →L[𝕜] H) (hr n) (hk n), by
        rw [boundedProperConeOp_boundedProperConeOfOp]
        exact (S n).2⟩
    refine ⟨δseq, ?_⟩
    simpa only [δseq, boundedProperConeOfOp_boundedProperConeOp] using hconv

/-! #### 3a. Non-additivity of $\overline{F\mathscr{P}(H)}$ -/

private lemma harmonic_ite_norm_le (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ‖if p n then (1 : ℂ) / ((n : ℂ) + 1) else 0‖ ≤ 1 / ((n : ℝ) + 1) := by
  split_ifs
  · exact harmonic_weight_norm_le n
  · rw [norm_zero]; positivity

private lemma harmonic_ite_norm_le_one (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ‖if p n then (1 : ℂ) / ((n : ℂ) + 1) else 0‖ ≤ 1 := by
  split_ifs
  · exact harmonic_weight_norm_le_one n
  · rw [norm_zero]; exact zero_le_one

/-- Even-coordinate diagonal compact operator on `L2NatComplex`. -/
noncomputable def diagEvenL2 : L2NatComplex →L[ℂ] L2NatComplex :=
  diagBoundedL2 (fun n ↦ if Even n then 1 / ((n : ℂ) + 1) else 0) 1 zero_le_one
    (harmonic_ite_norm_le_one Even)

@[simp, grind =]
theorem diagEvenL2_apply (x : L2NatComplex) (n : ℕ) :
    diagEvenL2 x n = if Even n then (1 / ((n : ℂ) + 1)) * x n else 0 := by
  rw [diagEvenL2, diagBoundedL2_apply]
  split_ifs <;> simp

/-- Odd-coordinate diagonal compact operator on `L2NatComplex`. -/
noncomputable def diagOddL2 : L2NatComplex →L[ℂ] L2NatComplex :=
  diagBoundedL2 (fun n ↦ if Odd n then 1 / ((n : ℂ) + 1) else 0) 1 zero_le_one
    (harmonic_ite_norm_le_one Odd)

@[simp, grind =]
theorem diagOddL2_apply (x : L2NatComplex) (n : ℕ) :
    diagOddL2 x n = if Odd n then (1 / ((n : ℂ) + 1)) * x n else 0 := by
  rw [diagOddL2, diagBoundedL2_apply]
  split_ifs <;> simp

/-- `diagEvenL2 + diagOddL2` equals the injective operator `diagHarmonicL2`. -/
theorem diagEvenL2_add_diagOddL2 : diagEvenL2 + diagOddL2 = diagHarmonicL2 := by
  ext x n
  rw [FunLike.coe_add, Pi.add_apply, lp.coeFn_add, Pi.add_apply, diagEvenL2_apply,
    diagOddL2_apply, diagHarmonicL2_apply]
  by_cases hn : Even n
  · have hno : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
    simp [hn, hno]
  · have ho : Odd n := Nat.not_even_iff_odd.mp hn
    simp [hn, ho]

/-- `diagEvenL2` is a compact operator on `L2NatComplex`. -/
theorem isCompactOperator_diagEvenL2 : IsCompactOperator diagEvenL2 :=
  isCompactOperator_diagBoundedL2_of_harmonic _ 1 zero_le_one
    (harmonic_ite_norm_le_one Even) (harmonic_ite_norm_le Even)

/-- `diagOddL2` is a compact operator on `L2NatComplex`. -/
theorem isCompactOperator_diagOddL2 : IsCompactOperator diagOddL2 :=
  isCompactOperator_diagBoundedL2_of_harmonic _ 1 zero_le_one
    (harmonic_ite_norm_le_one Odd) (harmonic_ite_norm_le Odd)

/-- `diagEvenL2` has nontrivial kernel (containing the first odd basis vector). -/
theorem ker_diagEvenL2_ne_bot :
    LinearMap.ker (diagEvenL2 : L2NatComplex →ₗ[ℂ] L2NatComplex) ≠ ⊥ := by
  intro hbot
  have hmem : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) : L2NatComplex) ∈
      LinearMap.ker (diagEvenL2 : L2NatComplex →ₗ[ℂ] L2NatComplex) := by
    rw [LinearMap.mem_ker]
    ext n
    change diagEvenL2 (lp.single 2 1 (1 : ℂ)) n = 0
    rw [diagEvenL2_apply]
    by_cases hn : n = 1
    · subst hn; simp
    · simp [lp.single_apply, hn]
  rw [hbot, Submodule.mem_bot] at hmem
  exact l2NatComplex_single_ne_zero 1 hmem

/-- `diagOddL2` has nontrivial kernel (containing the zeroth basis vector). -/
theorem ker_diagOddL2_ne_bot :
    LinearMap.ker (diagOddL2 : L2NatComplex →ₗ[ℂ] L2NatComplex) ≠ ⊥ := by
  intro hbot
  have hmem : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) : L2NatComplex) ∈
      LinearMap.ker (diagOddL2 : L2NatComplex →ₗ[ℂ] L2NatComplex) := by
    rw [LinearMap.mem_ker]
    ext n
    change diagOddL2 (lp.single 2 0 (1 : ℂ)) n = 0
    rw [diagOddL2_apply]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [lp.single_apply, hn]
  rw [hbot, Submodule.mem_bot] at hmem
  exact l2NatComplex_single_ne_zero 0 hmem

/-- `diagEvenL2` is not surjective. -/
theorem range_ne_top_diagEvenL2 :
    LinearMap.range (diagEvenL2 : L2NatComplex →ₗ[ℂ] L2NatComplex) ≠ ⊤ :=
  range_ne_top_of_isCompactOperator lp.not_finiteDimensional_l2_nat_complex
    isCompactOperator_diagEvenL2

/-- `diagOddL2` is not surjective. -/
theorem range_ne_top_diagOddL2 :
    LinearMap.range (diagOddL2 : L2NatComplex →ₗ[ℂ] L2NatComplex) ≠ ⊤ :=
  range_ne_top_of_isCompactOperator lp.not_finiteDimensional_l2_nat_complex
    isCompactOperator_diagOddL2

/-- Obstruction (i) to `sn-article.tex:385–387`: $\overline{F\mathscr{P}(\ell^2)}$ is not closed
under operator addition, since `diagEvenL2` and `diagOddL2` both lie in `compactConeClosure`
while their sum `diagHarmonicL2` induces no cone in `BoundedProperCone`. -/
theorem exists_compactConeClosure_add_not_boundedProperCone :
    ∃ δ₁ ∈ compactConeClosure ℂ L2NatComplex,
      ∃ δ₂ ∈ compactConeClosure ℂ L2NatComplex,
        ¬ ∃ δ : BoundedProperCone ℂ L2NatComplex,
          boundedProperConeOp δ = boundedProperConeOp δ₁ + boundedProperConeOp δ₂ := by
  let δ₁ := boundedProperConeOfOp diagEvenL2 range_ne_top_diagEvenL2 ker_diagEvenL2_ne_bot
  let δ₂ := boundedProperConeOfOp diagOddL2 range_ne_top_diagOddL2 ker_diagOddL2_ne_bot
  have hδ₁ : δ₁ ∈ compactConeClosure ℂ L2NatComplex :=
    (mem_compactConeClosure_iff_isCompactOperator lp.not_finiteDimensional_l2_nat_complex δ₁).mpr
      (by simpa [δ₁] using isCompactOperator_diagEvenL2)
  have hδ₂ : δ₂ ∈ compactConeClosure ℂ L2NatComplex :=
    (mem_compactConeClosure_iff_isCompactOperator lp.not_finiteDimensional_l2_nat_complex δ₂).mpr
      (by simpa [δ₂] using isCompactOperator_diagOddL2)
  refine ⟨δ₁, hδ₁, δ₂, hδ₂, ?_⟩
  rintro ⟨δ, hδ⟩
  rw [boundedProperConeOp_boundedProperConeOfOp, boundedProperConeOp_boundedProperConeOfOp,
    diagEvenL2_add_diagOddL2] at hδ
  exact boundedProperConeOp_ker_ne_bot δ (hδ ▸ ker_diagHarmonicL2_eq_bot)

/-- No addition operation on `compactConeClosure ℂ L2NatComplex` can extend operator addition
compatibly with `boundedProperConeOp`. -/
theorem not_exists_add_extending_finiteRankProperCone :
    ¬ ∃ add : ↥(compactConeClosure ℂ L2NatComplex) →
        ↥(compactConeClosure ℂ L2NatComplex) →
        ↥(compactConeClosure ℂ L2NatComplex),
      ∀ δ₁ δ₂ : ↥(compactConeClosure ℂ L2NatComplex),
        boundedProperConeOp (add δ₁ δ₂).1 =
          boundedProperConeOp δ₁.1 + boundedProperConeOp δ₂.1 := by
  rintro ⟨add, hadd⟩
  obtain ⟨δ₁, h₁, δ₂, h₂, hno⟩ := exists_compactConeClosure_add_not_boundedProperCone
  exact hno ⟨(add ⟨δ₁, h₁⟩ ⟨δ₂, h₂⟩).1, hadd ⟨δ₁, h₁⟩ ⟨δ₂, h₂⟩⟩

/-! #### 3b. Incompleteness of $F\mathscr{P}(H)$ and $\overline{F\mathscr{P}(H)}$ -/

private noncomputable def diagTruncConeSeq (n : ℕ) : FiniteRankProperCone ℂ L2NatComplex :=
  let _ : Fact (¬ FiniteDimensional ℂ L2NatComplex) := ⟨lp.not_finiteDimensional_l2_nat_complex⟩
  finiteRankProperConeOfOp ⟨diagTruncL2 n, diagTruncL2_mem_finiteRankSubalgebra n⟩

private lemma diagTruncConeSeq_op (n : ℕ) :
    boundedProperConeOp (diagTruncConeSeq n).toBoundedProperCone = diagTruncL2 n := by
  let _ : Fact (¬ FiniteDimensional ℂ L2NatComplex) := ⟨lp.not_finiteDimensional_l2_nat_complex⟩
  change boundedProperConeOp (finiteRankProperConeOfOp
    ⟨diagTruncL2 n, diagTruncL2_mem_finiteRankSubalgebra n⟩).toBoundedProperCone = diagTruncL2 n
  rw [← finiteRankProperConeOp_coe, finiteRankProperConeOp_finiteRankProperConeOfOp]

private lemma cauchySeq_diagTruncConeSeq : CauchySeq diagTruncConeSeq := by
  have hc : CauchySeq diagTruncL2 := tendsto_diagTruncL2.cauchySeq
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [FiniteRankProperCone.dist_eq_norm_sub, diagTruncConeSeq_op, diagTruncConeSeq_op]
  simpa [dist_eq_norm] using hN m hm n hn

private lemma no_boundedProperCone_limit_diagTruncConeSeq
    (δlim : BoundedProperCone ℂ L2NatComplex) :
    ¬ ProperConeConvergesTo (fun n ↦ (diagTruncConeSeq n).toBoundedProperCone) δlim := by
  intro hconv
  have ht := (properConeConvergesTo_iff_tendsto_nhds _ _).mp hconv
  simp_rw [diagTruncConeSeq_op] at ht
  have heq : boundedProperConeOp δlim = diagHarmonicL2 :=
    tendsto_nhds_unique ht tendsto_diagTruncL2
  exact boundedProperConeOp_ker_ne_bot δlim (heq ▸ ker_diagHarmonicL2_eq_bot)

/-- Concrete Cauchy sequence in `FiniteRankProperCone ℂ L2NatComplex` with no limit in
`BoundedProperCone ℂ L2NatComplex`. -/
theorem exists_cauchySeq_finiteRankProperCone_no_limit :
    ∃ δseq : ℕ → FiniteRankProperCone ℂ L2NatComplex,
      CauchySeq δseq ∧
      ∀ δlim : BoundedProperCone ℂ L2NatComplex,
        ¬ ProperConeConvergesTo (fun n ↦ (δseq n).toBoundedProperCone) δlim :=
  ⟨diagTruncConeSeq, cauchySeq_diagTruncConeSeq, no_boundedProperCone_limit_diagTruncConeSeq⟩

/-- Obstruction (ii) to `sn-article.tex:385–387`: `FiniteRankProperCone ℂ L2NatComplex` is not
complete, as `diagTruncL2` yields a Cauchy sequence with no limit in `BoundedProperCone`. -/
theorem not_complete_finiteRankProperCone :
    ¬ CompleteSpace (FiniteRankProperCone ℂ L2NatComplex) := by
  intro hcomp
  let _ : Fact (¬ FiniteDimensional ℂ L2NatComplex) := ⟨lp.not_finiteDimensional_l2_nat_complex⟩
  obtain ⟨δlim, hlim⟩ := CompleteSpace.complete cauchySeq_diagTruncConeSeq
  exact no_boundedProperCone_limit_diagTruncConeSeq δlim.toBoundedProperCone
    ((tendsto_iff_properConeConvergesTo _ _).mp hlim)

/-- Obstruction (ii) on `compactConeClosureSubsemigroup`: under the operator-norm metric,
$\overline{F\mathscr{P}(\ell^2)}$ is incomplete because `diagTruncL2` has no limit in
`BoundedProperCone ℂ L2NatComplex`. -/
theorem not_complete_compactConeClosure :
    let _ : MetricSpace ↥(compactConeClosureSubsemigroup ℂ L2NatComplex) :=
      MetricSpace.induced (fun δ ↦ boundedProperConeOp δ.1)
        (fun _ _ h ↦ Subtype.ext (boundedProperConeOp_injective h)) inferInstance
    ¬ CompleteSpace ↥(compactConeClosureSubsemigroup ℂ L2NatComplex) := by
  intro _ hcomp
  let s : ℕ → ↥(compactConeClosureSubsemigroup ℂ L2NatComplex) := fun n ↦
    ⟨(diagTruncConeSeq n).toBoundedProperCone, by
      rw [mem_compactConeClosureSubsemigroup_iff, mem_compactConeClosure_iff]
      refine ⟨fun _ ↦ diagTruncConeSeq n, ?_⟩
      simp [properConeConvergesTo_iff]⟩
  have hs_cauchy : CauchySeq s := by
    have hc : CauchySeq diagTruncL2 := tendsto_diagTruncL2.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    change dist (boundedProperConeOp (s m).1) (boundedProperConeOp (s n).1) < ε
    simpa [s, diagTruncConeSeq_op, dist_eq_norm] using hN m hm n hn
  obtain ⟨δlim, hlim⟩ := CompleteSpace.complete hs_cauchy
  have hconv : ProperConeConvergesTo (fun n ↦ (diagTruncConeSeq n).toBoundedProperCone) δlim.1 := by
    rw [properConeConvergesTo_iff_tendsto_nhds]
    have hlim' := Metric.tendsto_atTop.mp hlim
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hlim' ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' := hN n hn
    change dist (boundedProperConeOp (s n).1) (boundedProperConeOp δlim.1) < ε at hn'
    simpa [s, diagTruncConeSeq_op] using hn'
  exact no_boundedProperCone_limit_diagTruncConeSeq δlim.1 hconv

/-! #### 3c. Semigroup and Algebra Non-Isomorphism with $\mathcal{K}$ and
$\mathcal{K}^{\mathrm{op}}$ -/

private lemma isEmpty_mulEquiv_of_zero_and_nonZeroDivisor {C S : Type*} [Semigroup C]
    [Semigroup S] (zC : C) (hzC : ∀ x : C, x * zC = zC ∧ zC * x = zC)
    (hdivC : ∀ x : C, ∃ b : C, b ≠ zC ∧ b * x = zC)
    (zS : S) (hzS : ∀ y : S, y * zS = zS ∧ zS * y = zS)
    (hS : S) (hhS : ∀ y : S, y * hS = zS → y = zS) :
    IsEmpty (C ≃* S) := by
  refine ⟨fun e ↦ ?_⟩
  have hezC : e zC = zS := by
    have hmul : (e zC) * zS = zS := (hzS (e zC)).1
    have hmul' : (e zC) * zS = e zC := by
      calc (e zC) * zS = e zC * e (e.symm zS) := by simp
        _ = e (zC * e.symm zS) := (map_mul e _ _).symm
        _ = e zC := by rw [(hzC (e.symm zS)).2]
    exact hmul'.symm.trans hmul
  obtain ⟨b, hbne, hbmul⟩ := hdivC (e.symm hS)
  have hzero : (e b) * hS = zS := by
    calc (e b) * hS = e b * e (e.symm hS) := by simp
      _ = e (b * e.symm hS) := (map_mul e _ _).symm
      _ = e zC := by rw [hbmul]
      _ = zS := hezC
  have heb : e b = e zC := (hhS (e b) hzero).trans hezC.symm
  exact hbne (e.injective heb)

private lemma compactConeClosureSubsemigroup_zero_and_divisors :
    ∃ zC : ↥(compactConeClosureSubsemigroup ℂ L2NatComplex),
      (∀ x, x * zC = zC ∧ zC * x = zC) ∧
      (∀ x, ∃ b : ↥(compactConeClosureSubsemigroup ℂ L2NatComplex), b ≠ zC ∧ b * x = zC) := by
  have h0r : LinearMap.range ((0 : L2NatComplex →L[ℂ] L2NatComplex) :
      L2NatComplex →ₗ[ℂ] L2NatComplex) ≠ ⊤ :=
    range_ne_top_of_isCompactOperator lp.not_finiteDimensional_l2_nat_complex isCompactOperator_zero
  have h0k : LinearMap.ker ((0 : L2NatComplex →L[ℂ] L2NatComplex) :
      L2NatComplex →ₗ[ℂ] L2NatComplex) ≠ ⊥ := fun hbot ↦ by
    have hmem : (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) : L2NatComplex) ∈
        LinearMap.ker ((0 : L2NatComplex →L[ℂ] L2NatComplex) :
          L2NatComplex →ₗ[ℂ] L2NatComplex) := by simp
    rw [hbot, Submodule.mem_bot] at hmem
    exact l2NatComplex_single_ne_zero 0 hmem
  let δ₀ : BoundedProperCone ℂ L2NatComplex := boundedProperConeOfOp 0 h0r h0k
  have hδ₀_mem : δ₀ ∈ compactConeClosureSubsemigroup ℂ L2NatComplex :=
    (mem_compactConeClosureSubsemigroup_iff _).mpr <|
      (mem_compactConeClosure_iff_isCompactOperator lp.not_finiteDimensional_l2_nat_complex _).mpr
        (by simpa [δ₀] using isCompactOperator_zero)
  let zC : ↥(compactConeClosureSubsemigroup ℂ L2NatComplex) := ⟨δ₀, hδ₀_mem⟩
  refine ⟨zC, fun x ↦ ⟨Subtype.ext (boundedProperConeOp_injective ?_),
      Subtype.ext (boundedProperConeOp_injective ?_)⟩, fun x ↦ ?_⟩
  · change boundedProperConeOp (x.1 * δ₀) = boundedProperConeOp δ₀
    rw [boundedProperConeOp_mul, boundedProperConeOp_boundedProperConeOfOp, zero_mul]
  · change boundedProperConeOp (δ₀ * x.1) = boundedProperConeOp δ₀
    rw [boundedProperConeOp_mul, boundedProperConeOp_boundedProperConeOfOp, mul_zero]
  · have hker : LinearMap.ker ((boundedProperConeOp x.1 : L2NatComplex →L[ℂ] L2NatComplex) :
        L2NatComplex →ₗ[ℂ] L2NatComplex) ≠ ⊥ := boundedProperConeOp_ker_ne_bot x.1
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hv_apply : boundedProperConeOp x.1 v = 0 := LinearMap.mem_ker.mp hv_mem
    let B : L2NatComplex →L[ℂ] L2NatComplex := InnerProductSpace.rankOne ℂ v v
    have hB_fin : (B : L2NatComplex →ₗ[ℂ] L2NatComplex).HasFiniteRange :=
      ContinuousLinearMap.hasFiniteRange_smulRight _ _
    have hBr : LinearMap.range (B : L2NatComplex →ₗ[ℂ] L2NatComplex) ≠ ⊤ :=
      range_ne_top_of_hasFiniteRange lp.not_finiteDimensional_l2_nat_complex hB_fin
    have hBk : LinearMap.ker (B : L2NatComplex →ₗ[ℂ] L2NatComplex) ≠ ⊥ :=
      ker_ne_bot_of_hasFiniteRange lp.not_finiteDimensional_l2_nat_complex hB_fin
    let δB : BoundedProperCone ℂ L2NatComplex := boundedProperConeOfOp B hBr hBk
    have hδB_mem : δB ∈ compactConeClosureSubsemigroup ℂ L2NatComplex :=
      (mem_compactConeClosureSubsemigroup_iff _).mpr <|
        (mem_compactConeClosure_iff_isCompactOperator
          lp.not_finiteDimensional_l2_nat_complex _).mpr
          (by simpa [δB] using hB_fin.isCompactOperator)
    refine ⟨⟨δB, hδB_mem⟩, fun hEq ↦ ?_, Subtype.ext (boundedProperConeOp_injective ?_)⟩
    · have hop := congrArg (fun u : ↥(compactConeClosureSubsemigroup ℂ L2NatComplex) ↦
        boundedProperConeOp u.1) hEq
      simp only [δB, zC, δ₀, boundedProperConeOp_boundedProperConeOfOp] at hop
      exact InnerProductSpace.rankOne_ne_zero (𝕜 := ℂ) hv0 hv0 hop
    · change boundedProperConeOp (δB * x.1) = boundedProperConeOp δ₀
      rw [boundedProperConeOp_mul, boundedProperConeOp_boundedProperConeOfOp,
        boundedProperConeOp_boundedProperConeOfOp]
      refine ContinuousLinearMap.ext fun y ↦ ?_
      change boundedProperConeOp x.1 (InnerProductSpace.rankOne ℂ v v y) = 0
      rw [InnerProductSpace.rankOne_apply, map_smul, hv_apply, smul_zero]

private lemma compactIdeal_diagHarmonic_left_right_cancel
    (A : ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ L2NatComplex)) :
    (A * ⟨diagHarmonicL2, ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
      isCompactOperator_diagHarmonicL2⟩ = 0 → A = 0) ∧
    (⟨diagHarmonicL2, ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr
      isCompactOperator_diagHarmonicL2⟩ * A = 0 → A = 0) := by
  have hright : ∀ C : L2NatComplex →L[ℂ] L2NatComplex,
      diagHarmonicL2 * C = 0 → C = 0 := fun C hmul ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx : diagHarmonicL2 (C x) = 0 :=
      congrArg (fun T : L2NatComplex →L[ℂ] L2NatComplex ↦ T x) hmul
    have hmem : C x ∈ LinearMap.ker (diagHarmonicL2 : L2NatComplex →ₗ[ℂ] L2NatComplex) :=
      LinearMap.mem_ker.mpr hx
    rwa [ker_diagHarmonicL2_eq_bot, Submodule.mem_bot] at hmem
  refine ⟨fun hmul ↦ Subtype.ext ?_,
    fun hmul ↦ Subtype.ext (hright A.1 (congrArg Subtype.val hmul))⟩
  have hmul' : A.1 * diagHarmonicL2 = 0 := congrArg Subtype.val hmul
  have hadj : (A.1 * diagHarmonicL2)† = 0 := by rw [hmul', map_zero]
  change (A.1.comp diagHarmonicL2)† = 0 at hadj
  rw [ContinuousLinearMap.adjoint_comp, isSelfAdjoint_diagHarmonicL2.adjoint_eq] at hadj
  have hAadj : A.1† = 0 := hright (A.1†) hadj
  simpa using congrArg ContinuousLinearMap.adjoint hAadj

/-- **Case-2 disproof of `sn-article.tex:385–387` (standard composition order)**: there is no
multiplicative semigroup isomorphism (hence no normed/Banach algebra isomorphism) between
$\overline{F\mathscr{P}(\ell^2)}$ and the ideal $\mathcal{K}(\ell^2)$ of compact operators. -/
theorem isEmpty_mulEquiv_compactConeClosure_compactIdeal :
    IsEmpty (↥(compactConeClosureSubsemigroup ℂ L2NatComplex) ≃*
      ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ L2NatComplex)) := by
  obtain ⟨zC, hzC, hdivC⟩ := compactConeClosureSubsemigroup_zero_and_divisors
  let hK : ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ L2NatComplex) :=
    ⟨diagHarmonicL2,
      ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr isCompactOperator_diagHarmonicL2⟩
  exact isEmpty_mulEquiv_of_zero_and_nonZeroDivisor zC hzC hdivC 0
    (fun y ↦ ⟨mul_zero y, zero_mul y⟩) hK
    fun y hy ↦ (compactIdeal_diagHarmonic_left_right_cancel y).1 hy

/-- **Case-2 disproof of `sn-article.tex:385–387` (opposite composition order)**: even after
reversing multiplication to match left-to-right paper composition, there is no semigroup isomorphism
between $\overline{F\mathscr{P}(\ell^2)}$ and $\mathcal{K}(\ell^2)^{\mathrm{op}}$. -/
theorem isEmpty_mulEquiv_compactConeClosure_compactIdeal_op :
    IsEmpty (↥(compactConeClosureSubsemigroup ℂ L2NatComplex) ≃*
      (↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ L2NatComplex))ᵐᵒᵖ) := by
  obtain ⟨zC, hzC, hdivC⟩ := compactConeClosureSubsemigroup_zero_and_divisors
  let hK : ↥(ContinuousLinearMap.compactTwoSidedIdeal ℂ L2NatComplex) :=
    ⟨diagHarmonicL2,
      ContinuousLinearMap.mem_compactTwoSidedIdeal_iff.mpr isCompactOperator_diagHarmonicL2⟩
  refine isEmpty_mulEquiv_of_zero_and_nonZeroDivisor zC hzC hdivC 0
    (fun y ↦ ⟨mul_zero y, zero_mul y⟩) (MulOpposite.op hK) fun y hy ↦ ?_
  have hy' : MulOpposite.op (hK * y.unop) = MulOpposite.op 0 := by
    rw [MulOpposite.op_mul, MulOpposite.op_unop, MulOpposite.op_zero]
    exact hy
  exact MulOpposite.unop_injective
    ((compactIdeal_diagHarmonic_left_right_cancel y.unop).2 (MulOpposite.op_injective hy'))

/-! ### 4. Scalar Multiplication Discrepancy for Dual Bounded Cones (Lines 249 vs 253) -/

/-- Witness on `L2NatComplex` of the `sn-article.tex:249` vs `253` discrepancy: the bijection
$T \mapsto \tau^T$ from `finiteRankSubalgebra ℂ L2NatComplex` to `DualBoundedCone ℂ L2NatComplex`
is $\mathbb{C}$-linear, not conjugate-linear. -/
theorem not_conjLinear_dualBoundedConeOfOp_l2 :
    ¬ ∃ Φ : finiteRankSubalgebra ℂ L2NatComplex →ₛₗ[starRingEnd ℂ]
        DualBoundedCone ℂ L2NatComplex,
      ∀ T, Φ T = dualBoundedConeOfOp T :=
  let _ : Nontrivial L2NatComplex := nontrivial_l2NatComplex
  not_conjLinear_dualBoundedConeOfOp L2NatComplex

/-! ### 5. Cross-Connection Non-Vacuity Reflection Witness on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

/-- Concrete nontrivial intended-domain witness on $\ell^2(\mathbb{N}, \mathbb{C})$:
reflection across $\mathrm{span}\{e_0 + e_1\}$ gives a non-scalar unitary operator $C$ swapping
$e_0$ and $e_1$, satisfying `IsCrossConnectionDuality`, non-trivial conjugation `conjOp C T ≠ T`,
and the isometric normed-algebra isomorphism `etaNonUnitalAlgEquiv C`. -/
theorem l2NatComplex_crossConnection_witness :
    let H := L2NatComplex
    ∃ (C : H ≃L[ℂ] H) (_ : (C : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H))
      (T : finiteRankSubalgebra ℂ H),
      C ≠ ContinuousLinearEquiv.refl ℂ H ∧
      conjOp C T ≠ T ∧
      Semigroup.IsCrossConnectionDuality (gammaCrossConnection C)
        (deltaCrossConnection C) (chiTransform C) ∧
      ‖etaLinked C T‖ = ‖(T : H →L[ℂ] H)‖ ∧
      ‖etaLinked C T‖ = 1 ∧
      Isometry (etaNonUnitalAlgEquiv C) := by
  intro H
  let e₀ : H := lp.single 2 0 (1 : ℂ)
  let e₁ : H := lp.single 2 1 (1 : ℂ)
  let w : H := e₀ + e₁
  let K₀ : Submodule ℂ H := Submodule.span ℂ {w}
  let U : H ≃ₗᵢ[ℂ] H := K₀.reflection
  let C : H ≃L[ℂ] H := U.toContinuousLinearEquiv
  have hU : (C : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) :=
    (Unitary.linearIsometryEquiv.symm U).property
  have he₀_norm : ‖e₀‖ = 1 := by
    simpa [e₀] using lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num) 0 (1 : ℂ)
  have he₁_norm : ‖e₁‖ = 1 := by
    simpa [e₁] using lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num) 1 (1 : ℂ)
  have he₀₁_inner : inner ℂ e₀ e₁ = 0 := by
    rw [lp.inner_eq_tsum]
    have hterm : ∀ n : ℕ, inner ℂ (e₀ n) (e₁ n) = 0 := fun n ↦ by
      simp only [e₀, e₁, lp.coeFn_single, Pi.single_apply]
      by_cases h0 : n = 0 <;> simp [h0]
    simp_rw [hterm, tsum_zero]
  have he₁₀_inner : inner ℂ e₁ e₀ = 0 := inner_eq_zero_symm.mp he₀₁_inner
  have hreal : ‖w‖ ^ 2 = 2 := by
    have hsq : ‖w‖ ^ 2 = ‖e₀‖ ^ 2 + ‖e₁‖ ^ 2 := by
      have hmul := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e₀ e₁ he₀₁_inner
      simpa only [sq] using hmul
    rw [hsq, he₀_norm, he₁_norm]
    norm_num
  have hw_norm_sq : (‖w‖ : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, hreal]
    norm_num
  have hw_inner_e₀ : inner ℂ w e₀ = 1 := by
    simp only [w, inner_add_left, he₁₀_inner]
    rw [add_zero, inner_self_eq_norm_sq_to_K, he₀_norm]
    norm_num
  have hCe₀ : C e₀ = e₁ := by
    change Submodule.reflection (ℂ ∙ w) e₀ = e₁
    rw [Submodule.reflection_singleton_apply, hw_inner_e₀]
    simp only [Complex.coe_algebraMap]
    rw [hw_norm_sq, two_smul, ← add_smul]
    have hhalf : (1 / (2 : ℂ)) + (1 / (2 : ℂ)) = 1 := by norm_num
    rw [hhalf, one_smul]
    simp [w]
  have hCe₁ : C e₁ = e₀ := by
    have hsym : C (C e₀) = e₀ := by
      change U (U e₀) = e₀
      exact K₀.reflection_reflection e₀
    rwa [hCe₀] at hsym
  have he₀₁_ne : e₀ ≠ e₁ := fun h ↦ by
    have h0 := congrArg (fun f : H ↦ f 0) h
    simp [e₀, e₁, lp.single_apply] at h0
  have hC_ne : C ≠ ContinuousLinearEquiv.refl ℂ H := fun h ↦
    he₀₁_ne.symm (hCe₀.symm.trans (congrArg (fun φ : H ≃L[ℂ] H ↦ φ e₀) h))
  let T₀ : H →L[ℂ] H := InnerProductSpace.rankOne ℂ e₀ e₁
  let T : finiteRankSubalgebra ℂ H := ⟨T₀,
    mem_finiteRankSubalgebra_iff.mpr (ContinuousLinearMap.hasFiniteRange_smulRight _ _)⟩
  have hT_e₁ : T₀ e₁ = e₀ := by
    rw [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he₁_norm]
    norm_num
  have hconj_e₀ : (conjOp C T : H →L[ℂ] H) e₀ = e₁ := by
    rw [conjOp_apply]
    have hCs : C.symm e₀ = e₁ := C.injective (by simp [hCe₁])
    rw [hCs]
    change C (T₀ e₁) = e₁
    rw [hT_e₁, hCe₀]
  have hT_e₀ : T₀ e₀ = 0 := by
    rw [InnerProductSpace.rankOne_apply, he₁₀_inner, zero_smul]
  have hconj_ne : conjOp C T ≠ T := fun h ↦ by
    have hval := congrArg (fun φ : finiteRankSubalgebra ℂ H ↦ (φ : H →L[ℂ] H) e₀) h
    rw [hconj_e₀] at hval
    change e₁ = T₀ e₀ at hval
    rw [hT_e₀] at hval
    exact (fun h0 : e₁ = 0 ↦ by
      have hh := congrArg (fun f : H ↦ f 1) h0
      simp [e₁, lp.single_apply] at hh) hval
  have hT_norm : ‖(T : H →L[ℂ] H)‖ = 1 := by
    change ‖InnerProductSpace.rankOne ℂ e₀ e₁‖ = 1
    rw [InnerProductSpace.norm_rankOne, he₀_norm, he₁_norm, mul_one]
  exact ⟨C, hU, T, hC_ne, hconj_ne, isCrossConnectionDuality_gamma_delta C,
    norm_etaLinked_of_mem_unitary hU T,
    (norm_etaLinked_of_mem_unitary hU T).trans hT_norm,
    isometry_etaNonUnitalAlgEquiv_of_mem_unitary hU⟩

end Papers.arxiv_2606_17796
