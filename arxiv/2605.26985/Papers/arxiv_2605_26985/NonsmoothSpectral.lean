module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdurakhmon Sadiev, Laurent Condat, Peter
   Richtárik, "A Unified Primal-Dual Recipe for Accelerating Three-Operator Splitting Methods",
   arXiv:2605.26985 (arXiv:2605.26985v1), https://arxiv.org/abs/2605.26985v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2605_26985.DescentLemmas
public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spectral Lower Bounds `λ_min(K K*)` and `λ_min^+(K K*)`

Defines the Rayleigh-quotient infima `lambdaMinAdj K` (`λ_min(K K*)`) and `lambdaMinPlus K`
(`λ_min^+(K K*)`, `\label{ass:minimal_eigenvalue}` in `arXiv:2605.26985v1`), establishes their
nonnegativity, quadratic coercivity, operator-norm upper bounds, non-degeneracy consequences, and
proves finite-dimensional bridges to symmetric operator eigenvalues, smallest nonzero singular
values, and Hermitian matrix eigenvalues. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2605_26985.lambdaMinAdj`, `Papers.arxiv_2605_26985.lambdaMinPlus`:
  Rayleigh-quotient infima `λ_min(K K*)` and `λ_min^+(K K*)`.
- `Papers.arxiv_2605_26985.lambdaMinAdj_mul_norm_sq_le`,
  `Papers.arxiv_2605_26985.lambdaMinPlus_mul_norm_sq_le`: quadratic lower bounds.
- `Papers.arxiv_2605_26985.lambdaMinPlus_pos_of_ne_zero`,
  `Papers.arxiv_2605_26985.lambdaMinPlus_eq_smallestNonzeroSingularValue_sq`: finite-dimensional
  positivity and singular-value bridge for `λ_min^+(K K*)`.
- `Papers.arxiv_2605_26985.lambdaMinAdj_eq_iInf_eigenvalues`,
  `Papers.arxiv_2605_26985.lambdaMinAdj_toEuclideanLin_eq_iInf_eigenvalues`: finite-dimensional
  spectral bridges for `λ_min(K K*)`.

## Source correspondence

Read against `main.tex` (`arXiv:2605.26985v1`):

- Section 5.2 (`lines 974–1005`): `lambdaMinAdj`, `lambdaMinAdj_mul_norm_sq_le`,
  `lambdaMinAdj_eq_iInf_eigenvalues`, `lambdaMinAdj_toEuclideanLin_eq_iInf_eigenvalues`.
- Section 5.3 (`\label{ass:minimal_eigenvalue}`, `line 1031`): `lambdaMinPlus`,
  `lambdaMinPlus_mul_norm_sq_le`, `lambdaMinPlus_pos_of_ne_zero`,
  `lambdaMinPlus_eq_smallestNonzeroSingularValue_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2605_26985

/-! ### Rayleigh-quotient definitions and general Hilbert-space properties -/

section SpectralLowerBounds

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Smallest Rayleigh quotient `λ_min(K K*) = inf_{u ≠ 0} ‖K† u‖² / ‖u‖²`. Returns `0` when
`H₂` is subsingleton. -/
@[expose] def lambdaMinAdj (K : H₁ →L[ℝ] H₂) : ℝ :=
  sInf {r : ℝ | ∃ u : H₂, u ≠ 0 ∧ r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2}

/-- Definitional formula for `lambdaMinAdj`. -/
theorem lambdaMinAdj_def (K : H₁ →L[ℝ] H₂) :
    lambdaMinAdj K =
      sInf {r : ℝ | ∃ u : H₂, u ≠ 0 ∧ r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2} := rfl

/-- Restricted Rayleigh quotient `λ_min^+(K K*) = inf_{u ∈ ran(K) \ {0}} ‖K† u‖² / ‖u‖²`.
Returns `0` when `K = 0`. -/
@[expose] def lambdaMinPlus (K : H₁ →L[ℝ] H₂) : ℝ :=
  sInf {r : ℝ |
    ∃ u : H₂, u ∈ K.range ∧ u ≠ 0 ∧ r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2}

/-- Definitional formula for `lambdaMinPlus`. -/
theorem lambdaMinPlus_def (K : H₁ →L[ℝ] H₂) :
    lambdaMinPlus K =
      sInf {r : ℝ |
        ∃ u : H₂, u ∈ K.range ∧ u ≠ 0 ∧ r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2} :=
  rfl

private lemma bddBelow_rayleigh (S : Set H₂) (K : H₁ →L[ℝ] H₂) :
    BddBelow
      {r : ℝ | ∃ u : H₂, u ∈ S ∧ u ≠ 0 ∧ r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2} :=
  ⟨0, by rintro _ ⟨u, -, -, rfl⟩; positivity⟩

private lemma norm_adjoint_apply_le (K : H₁ →L[ℝ] H₂) (u : H₂) :
    ‖ContinuousLinearMap.adjoint K u‖ ≤ ‖K‖ * ‖u‖ := by
  rcases eq_or_ne (ContinuousLinearMap.adjoint K u) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖ContinuousLinearMap.adjoint K u‖ := norm_pos_iff.mpr hne
    have hsq : ‖ContinuousLinearMap.adjoint K u‖ ^ 2 ≤
        ‖K‖ * ‖u‖ * ‖ContinuousLinearMap.adjoint K u‖ := by
      calc ‖ContinuousLinearMap.adjoint K u‖ ^ 2
          = ⟪u, K (ContinuousLinearMap.adjoint K u)⟫_ℝ := by
              rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
        _ ≤ ‖u‖ * ‖K (ContinuousLinearMap.adjoint K u)‖ := real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖K‖ * ‖ContinuousLinearMap.adjoint K u‖) :=
              mul_le_mul_of_nonneg_left (K.le_opNorm _) (norm_nonneg _)
        _ = ‖K‖ * ‖u‖ * ‖ContinuousLinearMap.adjoint K u‖ := by ring
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

/-- `lambdaMinAdj K` is nonnegative. -/
theorem lambdaMinAdj_nonneg (K : H₁ →L[ℝ] H₂) : 0 ≤ lambdaMinAdj K := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, -, rfl⟩
  positivity

/-- `lambdaMinPlus K` is nonnegative. -/
theorem lambdaMinPlus_nonneg (K : H₁ →L[ℝ] H₂) : 0 ≤ lambdaMinPlus K := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, -, -, rfl⟩
  positivity

/-- Quadratic lower bound `lambdaMinAdj K * ‖u‖² ≤ ‖K† u‖²` for every `u : H₂`. -/
theorem lambdaMinAdj_mul_norm_sq_le (K : H₁ →L[ℝ] H₂) (u : H₂) :
    lambdaMinAdj K * ‖u‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint K u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hb : BddBelow
        {r : ℝ | ∃ v : H₂, v ≠ 0 ∧ r = ‖ContinuousLinearMap.adjoint K v‖ ^ 2 / ‖v‖ ^ 2} :=
      ⟨0, by rintro _ ⟨v, -, rfl⟩; positivity⟩
    have hle : lambdaMinAdj K ≤ ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2 :=
      csInf_le hb ⟨u, hu, rfl⟩
    have hu_pos : 0 < ‖u‖ ^ 2 := by positivity
    exact (le_div_iff₀ hu_pos).mp hle

/-- Quadratic lower bound `lambdaMinPlus K * ‖u‖² ≤ ‖K† u‖²` for every `u ∈ K.range`. -/
theorem lambdaMinPlus_mul_norm_sq_le {K : H₁ →L[ℝ] H₂} {u : H₂} (hu_mem : u ∈ K.range) :
    lambdaMinPlus K * ‖u‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint K u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hle : lambdaMinPlus K ≤ ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2 :=
      csInf_le (bddBelow_rayleigh (K.range : Set H₂) K) ⟨u, hu_mem, hu, rfl⟩
    have hu_pos : 0 < ‖u‖ ^ 2 := by positivity
    exact (le_div_iff₀ hu_pos).mp hle

/-- Positivity of `lambdaMinAdj K` implies `Nontrivial H₂`. -/
theorem nontrivial_of_lambdaMinAdj_pos {K : H₁ →L[ℝ] H₂} (hK : 0 < lambdaMinAdj K) :
    Nontrivial H₂ := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hempty :
      {r : ℝ | ∃ u : H₂, u ≠ 0 ∧ r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro u hu
    exact False.elim (hu (Subsingleton.elim u 0))
  rw [lambdaMinAdj_def, hempty, Real.sInf_empty] at hK
  exact lt_irrefl 0 hK

/-- Positivity of `lambdaMinAdj K` implies `K ≠ 0`. -/
theorem ne_zero_of_lambdaMinAdj_pos {K : H₁ →L[ℝ] H₂} (hK : 0 < lambdaMinAdj K) : K ≠ 0 := by
  have : Nontrivial H₂ := nontrivial_of_lambdaMinAdj_pos hK
  obtain ⟨u, hu⟩ := exists_ne (0 : H₂)
  intro h0
  have hle := lambdaMinAdj_mul_norm_sq_le K u
  have hadj0 : ContinuousLinearMap.adjoint K u = 0 := by rw [h0]; simp
  rw [hadj0, norm_zero, zero_pow two_ne_zero] at hle
  have hpos : 0 < lambdaMinAdj K * ‖u‖ ^ 2 := mul_pos hK (sq_pos_of_pos (norm_pos_iff.mpr hu))
  linarith

/-- Positivity of `lambdaMinPlus K` implies `K ≠ 0`. -/
theorem ne_zero_of_lambdaMinPlus_pos {K : H₁ →L[ℝ] H₂} (hK : 0 < lambdaMinPlus K) : K ≠ 0 := by
  intro h0
  have hempty :
      {r : ℝ | ∃ u : H₂, u ∈ K.range ∧ u ≠ 0 ∧
        r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro u ⟨x, rfl⟩ hu
    exact False.elim (hu (by rw [h0]; simp))
  rw [lambdaMinPlus_def, hempty, Real.sInf_empty] at hK
  exact lt_irrefl 0 hK

/-- Upper bound `lambdaMinAdj K ≤ ‖K‖²` on any nontrivial Hilbert space `H₂`. -/
theorem lambdaMinAdj_le_opNorm_sq [Nontrivial H₂] (K : H₁ →L[ℝ] H₂) :
    lambdaMinAdj K ≤ ‖K‖ ^ 2 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : H₂)
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hle := lambdaMinAdj_mul_norm_sq_le K u
  have hadj : ‖ContinuousLinearMap.adjoint K u‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖u‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le K u) 2
    rwa [mul_pow] at hsq
  exact (mul_le_mul_iff_left₀ hu_pos).mp (hle.trans hadj)

/-- Upper bound `lambdaMinPlus K ≤ ‖K‖²` whenever `K ≠ 0`. -/
theorem lambdaMinPlus_le_opNorm_sq {K : H₁ →L[ℝ] H₂} (hK : K ≠ 0) :
    lambdaMinPlus K ≤ ‖K‖ ^ 2 := by
  have hx : ∃ x : H₁, K x ≠ 0 := by
    by_contra h
    push Not at h
    exact hK (ContinuousLinearMap.ext h)
  obtain ⟨x, hx_ne⟩ := hx
  have hmem : K x ∈ K.range := ⟨x, rfl⟩
  have hu_pos : 0 < ‖K x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hle := lambdaMinPlus_mul_norm_sq_le hmem
  have hadj : ‖ContinuousLinearMap.adjoint K (K x)‖ ^ 2 ≤ ‖K‖ ^ 2 * ‖K x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le K (K x)) 2
    rwa [mul_pow] at hsq
  exact (mul_le_mul_iff_left₀ hu_pos).mp (hle.trans hadj)

/-- Monotonicity `lambdaMinAdj K ≤ lambdaMinPlus K` whenever `K ≠ 0`. -/
theorem lambdaMinAdj_le_lambdaMinPlus {K : H₁ →L[ℝ] H₂} (hK : K ≠ 0) :
    lambdaMinAdj K ≤ lambdaMinPlus K := by
  have hx : ∃ x : H₁, K x ≠ 0 := by
    by_contra h
    push Not at h
    exact hK (ContinuousLinearMap.ext h)
  obtain ⟨x, hx_ne⟩ := hx
  refine le_csInf ⟨‖ContinuousLinearMap.adjoint K (K x)‖ ^ 2 / ‖K x‖ ^ 2,
      ⟨K x, ⟨x, rfl⟩, hx_ne, rfl⟩⟩ ?_
  rintro r ⟨u, -, hu, rfl⟩
  exact csInf_le ⟨0, by rintro _ ⟨v, -, rfl⟩; positivity⟩ ⟨u, hu, rfl⟩

/-! ### Finite-dimensional positivity and spectral bridges -/

omit [CompleteSpace H₁] in
private lemma exists_pos_mul_norm_le_of_injective_finDim {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (L : V →L[ℝ] H₁) (hinj : Function.Injective L) :
    ∃ c > 0, ∀ v : V, c * ‖v‖ ≤ ‖L v‖ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, one_pos, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
  · have : ProperSpace V := FiniteDimensional.proper ℝ V
    have hne : (Metric.sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne
      (continuous_norm.comp L.continuous).continuousOn
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      rw [h0, Metric.mem_sphere, dist_zero_right, norm_zero] at hu; norm_num at hu
    have hc_pos : 0 < ‖L u‖ :=
      norm_pos_iff.mpr fun hLu ↦ hu_ne (hinj (hLu.trans (map_zero L).symm))
    refine ⟨‖L u‖, hc_pos, fun v ↦ ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hsph : (‖v‖⁻¹ : ℝ) • v ∈ Metric.sphere (0 : V) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
          abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
      have hle : ‖L u‖ ≤ ‖L ((‖v‖⁻¹ : ℝ) • v)‖ := hmin hsph
      rw [map_smul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hv_pos,
        le_inv_mul_iff₀ hv_pos, mul_comm] at hle
      exact hle

/-- On any finite-dimensional codomain `H₂`, every nonzero operator `K ≠ 0` satisfies
`0 < lambdaMinPlus K`. -/
theorem lambdaMinPlus_pos_of_ne_zero [FiniteDimensional ℝ H₂] {K : H₁ →L[ℝ] H₂} (hK : K ≠ 0) :
    0 < lambdaMinPlus K := by
  let L : K.range →L[ℝ] H₁ := (ContinuousLinearMap.adjoint K).comp K.range.subtypeL
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro ⟨u, hu⟩ hLu
    ext
    rcases hu with ⟨x, rfl⟩
    have h0 : ContinuousLinearMap.adjoint K (K x) = 0 := hLu
    have hnorm : ‖K x‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left, h0,
        inner_zero_left]
    exact sq_eq_zero_iff.mp hnorm |> norm_eq_zero.mp
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_mul_norm_le_of_injective_finDim L hL_inj
  have hx : ∃ x : H₁, K x ≠ 0 := by
    by_contra h
    push Not at h
    exact hK (ContinuousLinearMap.ext h)
  obtain ⟨x, hx_ne⟩ := hx
  have hne :
      {r : ℝ | ∃ u : H₂, u ∈ K.range ∧ u ≠ 0 ∧
        r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2}.Nonempty :=
    ⟨_, ⟨K x, ⟨x, rfl⟩, hx_ne, rfl⟩⟩
  have hcs : c ^ 2 ≤ lambdaMinPlus K := by
    refine le_csInf hne ?_
    rintro _ ⟨u, hu_mem, hu_ne, rfl⟩
    have hcu := hc_bound ⟨u, hu_mem⟩
    have hsq : c ^ 2 * ‖u‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint K u‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) hcu 2
      simpa [L, mul_pow] using hpow
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))).mpr hsq
  exact lt_of_lt_of_le (sq_pos_of_pos hc_pos) hcs

/-- Singular-value characterization: between finite-dimensional Hilbert spaces, `lambdaMinPlus K`
equals the square of `ContinuousLinearMap.smallestNonzeroSingularValue K`. -/
theorem lambdaMinPlus_eq_smallestNonzeroSingularValue_sq
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂] (K : H₁ →L[ℝ] H₂) :
    lambdaMinPlus K = K.smallestNonzeroSingularValue ^ 2 := by
  by_cases hK : K = 0
  · subst hK
    have hempty :
        {r : ℝ | ∃ u : H₂, u ∈ (0 : H₁ →L[ℝ] H₂).range ∧ u ≠ 0 ∧
          r = ‖ContinuousLinearMap.adjoint (0 : H₁ →L[ℝ] H₂) u‖ ^ 2 / ‖u‖ ^ 2} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro u ⟨x, rfl⟩ hu
      exact False.elim (hu rfl)
    rw [lambdaMinPlus_def, hempty, Real.sInf_empty,
      ContinuousLinearMap.smallestNonzeroSingularValue_zero, zero_pow two_ne_zero]
  · have hadj_ne : ContinuousLinearMap.adjoint K ≠ 0 := fun h0 ↦
      hK (by rw [← ContinuousLinearMap.adjoint_adjoint K, h0, map_zero])
    have horth : (LinearMap.ker (ContinuousLinearMap.adjoint K).toLinearMap)ᗮ =
        LinearMap.range K.toLinearMap := by
      have hker : (LinearMap.range K.toLinearMap)ᗮ =
          LinearMap.ker (ContinuousLinearMap.adjoint K).toLinearMap := by
        ext u
        rw [Submodule.mem_orthogonal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        constructor
        · intro hu
          apply ext_inner_right ℝ
          intro x
          rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm, inner_zero_left]
          exact hu (K x) ⟨x, rfl⟩
        · rintro hu _ ⟨x, rfl⟩
          rw [ContinuousLinearMap.coe_coe, real_inner_comm,
            ← ContinuousLinearMap.adjoint_inner_left, hu, inner_zero_left]
      rw [← hker, Submodule.orthogonal_orthogonal]
    have hσ_eq : (ContinuousLinearMap.adjoint K).smallestNonzeroSingularValue =
        K.smallestNonzeroSingularValue :=
      ContinuousLinearMap.smallestNonzeroSingularValue_adjoint K
    have hx : ∃ x : H₁, K x ≠ 0 := by
      by_contra h
      push Not at h
      exact hK (ContinuousLinearMap.ext h)
    obtain ⟨x, hx_ne⟩ := hx
    have hne :
        {r : ℝ | ∃ u : H₂, u ∈ K.range ∧ u ≠ 0 ∧
          r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2}.Nonempty :=
      ⟨_, ⟨K x, ⟨x, rfl⟩, hx_ne, rfl⟩⟩
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv_orth, hv_norm, hv_val⟩ :=
        ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hadj_ne
      have hv_mem : v ∈ K.range := by
        rwa [← horth]
      have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
      have hle := csInf_le (bddBelow_rayleigh (K.range : Set H₂) K) ⟨v, hv_mem, hv_ne, rfl⟩
      rwa [hv_val, hσ_eq, hv_norm, one_pow, div_one] at hle
    · refine le_csInf hne ?_
      rintro _ ⟨u, hu_mem, hu_ne, rfl⟩
      have hu_orth : u ∈ (LinearMap.ker (ContinuousLinearMap.adjoint K).toLinearMap)ᗮ := by
        rw [horth]; exact hu_mem
      have hmul :=
        ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hu_orth
      rw [hσ_eq] at hmul
      have hsq : K.smallestNonzeroSingularValue ^ 2 * ‖u‖ ^ 2 ≤
          ‖ContinuousLinearMap.adjoint K u‖ ^ 2 := by
        have hpow := pow_le_pow_left₀ (by
          exact mul_nonneg (ContinuousLinearMap.smallestNonzeroSingularValue_nonneg K)
            (norm_nonneg u)) hmul 2
        simpa [mul_pow] using hpow
      exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))).mpr hsq

/-- The operator `K ∘ K†` on `H₂` is symmetric. -/
theorem isSymmetric_comp_adjoint (K : H₁ →L[ℝ] H₂) :
    ((K.comp (ContinuousLinearMap.adjoint K) : H₂ →L[ℝ] H₂) : H₂ →ₗ[ℝ] H₂).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- **Spectral characterization of `λ_min(K K*)`**: in finite dimension `dim H₂ = n > 0`,
`lambdaMinAdj K` equals the minimum eigenvalue of the symmetric operator `K ∘ K†`. -/
theorem lambdaMinAdj_eq_iInf_eigenvalues [FiniteDimensional ℝ H₂] (K : H₁ →L[ℝ] H₂)
    {n : ℕ} (hn0 : 0 < n) (hn : Module.finrank ℝ H₂ = n) :
    lambdaMinAdj K = ⨅ i : Fin n, (isSymmetric_comp_adjoint K).eigenvalues hn i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  let T := ((K.comp (ContinuousLinearMap.adjoint K) : H₂ →L[ℝ] H₂) : H₂ →ₗ[ℝ] H₂)
  let hT := isSymmetric_comp_adjoint K
  let b := hT.eigenvectorBasis hn
  have hinner_T (u : H₂) : ⟪u, T u⟫_ℝ = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 := by
    change ⟪u, K (ContinuousLinearMap.adjoint K u)⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hparseval (u : H₂) :
      ‖ContinuousLinearMap.adjoint K u‖ ^ 2 =
        ∑ i : Fin n, hT.eigenvalues hn i * (b.repr u i) ^ 2 := by
    rw [← hinner_T u, ← b.repr.inner_map_map u (T u), EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hT.eigenvectorBasis_apply_self_apply hn u i]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hnorm_parseval (u : H₂) : ‖u‖ ^ 2 = ∑ i : Fin n, (b.repr u i) ^ 2 := by
    rw [← b.repr.norm_map u, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hne :
      {r : ℝ | ∃ u : H₂, u ≠ 0 ∧ r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2}.Nonempty :=
    ⟨_, ⟨b ⟨0, hn0⟩, b.orthonormal.ne_zero _, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun i ↦ ?_
    have hbi_ne : b i ≠ 0 := b.orthonormal.ne_zero i
    have hbi_norm : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    have hbi_adj : ‖ContinuousLinearMap.adjoint K (b i)‖ ^ 2 = hT.eigenvalues hn i := by
      rw [← hinner_T (b i)]
      rw [hT.apply_eigenvectorBasis hn i, inner_smul_right, real_inner_self_eq_norm_sq, hbi_norm]
      simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, mul_one]
    have hb_low : BddBelow
        {r : ℝ | ∃ v : H₂, v ≠ 0 ∧ r = ‖ContinuousLinearMap.adjoint K v‖ ^ 2 / ‖v‖ ^ 2} :=
      ⟨0, by rintro _ ⟨v, -, rfl⟩; positivity⟩
    have hle : lambdaMinAdj K ≤ ‖ContinuousLinearMap.adjoint K (b i)‖ ^ 2 / ‖b i‖ ^ 2 :=
      csInf_le hb_low ⟨b i, hbi_ne, rfl⟩
    rwa [hbi_adj, hbi_norm, one_pow, div_one] at hle
  · refine le_csInf hne ?_
    rintro _ ⟨u, hu_ne, rfl⟩
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    rw [le_div_iff₀ hu_pos, hparseval u, hnorm_parseval u, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) i) (sq_nonneg _)

/-- **Matrix spectral bridge**: for `A : Matrix m n ℝ` (`[Nonempty m]`), `lambdaMinAdj` of
`A.toEuclideanLin.toContinuousLinearMap` equals the minimum eigenvalue of `A * Aᴴ`. -/
theorem lambdaMinAdj_toEuclideanLin_eq_iInf_eigenvalues {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] (A : Matrix m n ℝ) :
    lambdaMinAdj (Matrix.toEuclideanLin A).toContinuousLinearMap =
      ⨅ i : m, (Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i := by
  let K : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  change lambdaMinAdj K = _
  let hA := Matrix.isHermitian_mul_conjTranspose_self A
  let b := hA.eigenvectorBasis
  have hadj_eq : ContinuousLinearMap.adjoint K =
      (Matrix.toEuclideanLin A.conjTranspose).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro u
    apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪u, Matrix.toEuclideanLin A v⟫_ℝ = ⟪Matrix.toEuclideanLin A.conjTranspose u, v⟫_ℝ
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hT_eq (u : EuclideanSpace ℝ m) :
      K (ContinuousLinearMap.adjoint K u) = (A * A.conjTranspose).toEuclideanLin u := by
    rw [hadj_eq]
    ext i
    simp only [K, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, WithLp.ofLp_toLp]
  have hT_eig (j : m) : K (ContinuousLinearMap.adjoint K (b j)) = hA.eigenvalues j • b j := by
    rw [hT_eq]
    ext i
    have hv := congr_fun (hA.mulVec_eigenvectorBasis j) i
    simpa [b, Matrix.toLpLin_apply] using hv
  have hrepr (u : EuclideanSpace ℝ m) (j : m) :
      b.repr (K (ContinuousLinearMap.adjoint K u)) j = hA.eigenvalues j * b.repr u j := by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      hT_eig j, inner_smul_left, RCLike.conj_to_real]
  have hinner_T (u : EuclideanSpace ℝ m) :
      ⟪u, K (ContinuousLinearMap.adjoint K u)⟫_ℝ = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hparseval (u : EuclideanSpace ℝ m) :
      ‖ContinuousLinearMap.adjoint K u‖ ^ 2 =
        ∑ j : m, hA.eigenvalues j * (b.repr u j) ^ 2 := by
    rw [← hinner_T u, ← b.repr.inner_map_map u (K (ContinuousLinearMap.adjoint K u)),
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrepr u j]
    ring
  have hnorm_parseval (u : EuclideanSpace ℝ m) : ‖u‖ ^ 2 = ∑ j : m, (b.repr u j) ^ 2 := by
    rw [← b.repr.norm_map u, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  obtain ⟨i₀⟩ := ‹Nonempty m›
  have hne :
      {r : ℝ | ∃ u : EuclideanSpace ℝ m, u ≠ 0 ∧
        r = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 / ‖u‖ ^ 2}.Nonempty :=
    ⟨_, ⟨b i₀, b.orthonormal.ne_zero i₀, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun j ↦ ?_
    have hbj_ne : b j ≠ 0 := b.orthonormal.ne_zero j
    have hbj_norm : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
    have hbj_adj : ‖ContinuousLinearMap.adjoint K (b j)‖ ^ 2 = hA.eigenvalues j := by
      rw [← hinner_T (b j), hT_eig j, inner_smul_right, real_inner_self_eq_norm_sq, hbj_norm,
        one_pow, mul_one]
    have hb_low : BddBelow
        {r : ℝ | ∃ v : EuclideanSpace ℝ m, v ≠ 0 ∧
          r = ‖ContinuousLinearMap.adjoint K v‖ ^ 2 / ‖v‖ ^ 2} :=
      ⟨0, by rintro _ ⟨v, -, rfl⟩; positivity⟩
    have hle : lambdaMinAdj K ≤ ‖ContinuousLinearMap.adjoint K (b j)‖ ^ 2 / ‖b j‖ ^ 2 :=
      csInf_le hb_low ⟨b j, hbj_ne, rfl⟩
    rwa [hbj_adj, hbj_norm, one_pow, div_one] at hle
  · refine le_csInf hne ?_
    rintro _ ⟨u, hu_ne, rfl⟩
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
    rw [le_div_iff₀ hu_pos, hparseval u, hnorm_parseval u, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) j) (sq_nonneg _)

end SpectralLowerBounds

end Papers.arxiv_2605_26985
