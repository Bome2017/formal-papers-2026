module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Md. Ramiz Reza, Shanola S.
   Sequeira, "Sum of self-commutators of commuting operators", arXiv:2609.19287,
   https://arxiv.org/abs/2609.19287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.Spectral.TaylorSpectralMapping
public import Papers.arxiv_2609_19287.Splitting

import PaperLib.Analysis.CStarAlgebra.Stinespring
import PaperLib.Analysis.OperatorSpace.CompletelyPositive

/-!
# Appendix Proposition A, Normaloid Criterion (1.5), and Mixed Cohyponormality Criteria

Formalization of the appendix and Section 2–4 results of `arXiv:2609.19287v1` (*Sum of
self-commutators of commuting operators* by Sameer Chavan, Md. Ramiz Reza, and Shanola S.
Sequeira):

- **Appendix Proposition A (`\label{submultiplicativity}`, `L983–1058`)**: `cpMapPow`,
  Stinespring log-convexity of quadratic forms and operator norms (`norm_cpMap_iterate_sq_le`),
  the exact power identity `norm_cpMap_iterate_one_eq_pow`, and `tendsto_opNorm_cpMap_iterate_one`
  (`‖φ^[k] 1‖ ^ (1 / k) → ‖φ 1‖`), proved under standard Lean axioms.
- **Equation `(1.5)` (`\label{special-appendix}`, `L126–133, 1064–1067`)**:
  `IsNormaloidTuple.of_sq_tupleCPMap_one_le` and `IsHyponormalTuple.isNormaloidTuple`, deduced
  from Appendix Proposition A together with `ContinuousLinearMap.tendsto_opNorm_cpSum_pow_sq`.
- **Proposition `\label{mixed-cohypo-coro}` (`L782–871`)**:
  `IsSumHyponormal.isNormalTuple_of_adjoint_mul_selfCommutator_nonpos` (part (a)),
  `IsSumHyponormal.isNormalTuple_of_realPart_mul_eq_zero` (part (b)), and
  `IsSumHyponormal.isNormalTuple_of_mixed_cohyponormal`, using
  `IsSumHyponormal.compact_decomposition`, `(1.5)`, and
  `ContinuousLinearMap.spectrum_eq_proj_taylorSpectrum`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_19287

open Filter Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace

/-! ### 1. Appendix Proposition A: CP Map Norm & Radius -/

section AppendixPropA

section CPMapPow

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The `k`-th iterate of a completely positive self-map `φ : A →CP A` as a completely positive
map. -/
def cpMapPow (φ : A →CP A) : ℕ → A →CP A
  | 0 => CompletelyPositiveMap.id A
  | k + 1 => φ.comp (cpMapPow φ k)

/-- Base case `cpMapPow φ 0 = CompletelyPositiveMap.id A`. -/
@[simp] theorem cpMapPow_zero (φ : A →CP A) : cpMapPow φ 0 = CompletelyPositiveMap.id A := by rfl

/-- Recursive step `cpMapPow φ (k + 1) = φ.comp (cpMapPow φ k)`. -/
@[simp] theorem cpMapPow_succ (φ : A →CP A) (k : ℕ) :
    cpMapPow φ (k + 1) = φ.comp (cpMapPow φ k) := by rfl

/-- Function-level unfolding of `cpMapPow` as ordinary iteration `φ^[k]`. -/
theorem coe_cpMapPow (φ : A →CP A) (k : ℕ) : (cpMapPow φ k : A → A) = φ^[k] := by
  ext a
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [cpMapPow_succ, CompletelyPositiveMap.comp_apply, Function.iterate_succ_apply']
    exact congrArg φ (ih a)

/-- Pointwise evaluation `cpMapPow φ k a = φ^[k] a`. -/
@[simp, grind =] theorem cpMapPow_apply (φ : A →CP A) (k : ℕ) (a : A) :
    cpMapPow φ k a = φ^[k] a :=
  congrFun (coe_cpMapPow φ k) a

end CPMapPow

section LogConvexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma inner_re_cpMap_iterate_sq_le_aux (φ : (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (hsub : (φ (1 : H →L[ℂ] H) : H →L[ℂ] H) ^ 2 ≤ φ (φ (1 : H →L[ℂ] H)))
    (m : ℕ) (x : H) :
    (⟪φ^[m + 1] 1 x, x⟫_ℂ).re ^ 2 ≤
      (⟪φ^[m + 2] 1 x, x⟫_ℂ).re * (⟪φ^[m] 1 x, x⟫_ℂ).re := by
  let Ψ : (H →L[ℂ] H) →CP (H →L[ℂ] H) := cpMapPow φ m
  let π := Ψ.stinespringRep
  let V := Ψ.stinespringOp
  have hΨ_inner (a : H →L[ℂ] H) : ⟪Ψ a x, x⟫_ℂ = ⟪π a (V x), V x⟫_ℂ := by
    have hcomp := Ψ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a
    have happ : Ψ a x = V.adjoint (π a (V x)) := (DFunLike.congr_fun hcomp x).symm
    rw [happ, ContinuousLinearMap.adjoint_inner_left]
  have h1 : ⟪φ^[m + 1] 1 x, x⟫_ℂ = ⟪π (φ 1) (V x), V x⟫_ℂ := by
    rw [Function.iterate_succ_apply, ← cpMapPow_apply φ m (φ 1)]
    exact hΨ_inner (φ 1)
  have hcs : (⟪φ^[m + 1] 1 x, x⟫_ℂ).re ^ 2 ≤ ‖π (φ 1) (V x)‖ ^ 2 * ‖V x‖ ^ 2 := by
    rw [h1]
    have hre : |(⟪π (φ 1) (V x), V x⟫_ℂ).re| ≤ ‖π (φ 1) (V x)‖ * ‖V x‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have hsq := sq_le_sq' (abs_le.mp hre).1 (abs_le.mp hre).2
    simpa only [mul_pow] using hsq
  have hφ1_sa : IsSelfAdjoint (φ (1 : H →L[ℂ] H)) :=
    IsSelfAdjoint.of_nonneg (map_nonneg φ zero_le_one)
  have hπ_sa : (π (φ 1)).adjoint = π (φ 1) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hφ1_sa.star_eq]
  have hnorm_sq : ‖π (φ 1) (V x)‖ ^ 2 = (⟪π ((φ 1) ^ 2) (V x), V x⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
    congr 1
    calc ⟪π (φ 1) (V x), π (φ 1) (V x)⟫_ℂ
        = ⟪(π (φ 1)).adjoint (π (φ 1) (V x)), V x⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪(π (φ 1) * π (φ 1)) (V x), V x⟫_ℂ := by rw [hπ_sa]; rfl
      _ = ⟪π ((φ 1) ^ 2) (V x), V x⟫_ℂ := by rw [sq, map_mul]
  have hdiff_nonneg : 0 ≤ π (φ (φ 1) - (φ 1) ^ 2) := by
    obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hsub)
    rw [hy, map_mul, map_star]
    exact star_mul_self_nonneg _
  have hpos_diff := (ContinuousLinearMap.isPositive_def'.mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hdiff_nonneg)).2 (V x)
  have hπ_sub : π (φ (φ 1) - (φ 1) ^ 2) = π (φ (φ 1)) - π ((φ 1) ^ 2) := map_sub π _ _
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, hπ_sub,
    sub_apply, inner_sub_left, Complex.sub_re, sub_nonneg] at hpos_diff
  have hle_next : ‖π (φ 1) (V x)‖ ^ 2 ≤ (⟪φ^[m + 2] 1 x, x⟫_ℂ).re := by
    rw [hnorm_sq]
    refine hpos_diff.trans_eq ?_
    rw [← hΨ_inner (φ (φ 1)), cpMapPow_apply, ← Function.iterate_succ_apply φ m (φ 1),
      ← Function.iterate_succ_apply φ (m + 1) 1]
  have hVx_sq : ‖V x‖ ^ 2 = (⟪φ^[m] 1 x, x⟫_ℂ).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
    have hV1 : ⟪V x, V x⟫_ℂ = ⟪(V.adjoint.comp V) x, x⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [hV1, Ψ.stinespringOp_adjoint_comp_self, cpMapPow_apply]
  have hV_nonneg : 0 ≤ ‖V x‖ ^ 2 := sq_nonneg _
  calc (⟪φ^[m + 1] 1 x, x⟫_ℂ).re ^ 2
      ≤ ‖π (φ 1) (V x)‖ ^ 2 * ‖V x‖ ^ 2 := hcs
    _ ≤ (⟪φ^[m + 2] 1 x, x⟫_ℂ).re * ‖V x‖ ^ 2 := mul_le_mul_of_nonneg_right hle_next hV_nonneg
    _ = (⟪φ^[m + 2] 1 x, x⟫_ℂ).re * (⟪φ^[m] 1 x, x⟫_ℂ).re := by rw [hVx_sq]

/-- **Stinespring quadratic-form log-convexity** (`sum-hyponormality.tex`, `L1036`): if
`φ(I)^2 ≤ φ^2(I)` for a CP map `φ : B(H) →CP B(H)`, then for every `n ≥ 1` and `x : H`,
`(re ⟪φ^[n] 1 x, x⟫)^2 ≤ re ⟪φ^[n + 1] 1 x, x⟫ * re ⟪φ^[n - 1] 1 x, x⟫`. -/
theorem re_inner_cpMap_iterate_sq_le (φ : (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (hsub : (φ (1 : H →L[ℂ] H) : H →L[ℂ] H) ^ 2 ≤ φ (φ (1 : H →L[ℂ] H)))
    {n : ℕ} (hn : 1 ≤ n) (x : H) :
    (⟪φ^[n] 1 x, x⟫_ℂ).re ^ 2 ≤
      (⟪φ^[n + 1] 1 x, x⟫_ℂ).re * (⟪φ^[n - 1] 1 x, x⟫_ℂ).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa using inner_re_cpMap_iterate_sq_le_aux φ hsub m x

private lemma re_inner_nonneg_of_nonneg {S : H →L[ℂ] H} (hS : 0 ≤ S) (x : H) :
    0 ≤ (⟪S x, x⟫_ℂ).re := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hS
  have h1 := (ContinuousLinearMap.isPositive_def'.mp hp).2 x
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] at h1
  exact h1

omit [CompleteSpace H] in
private lemma re_inner_le_opNorm_mul_sq {S : H →L[ℂ] H} (x : H) :
    (⟪S x, x⟫_ℂ).re ≤ ‖S‖ * ‖x‖ ^ 2 := by
  calc (⟪S x, x⟫_ℂ).re ≤ ‖⟪S x, x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖S x‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ (‖S‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg x)
    _ = ‖S‖ * ‖x‖ ^ 2 := by ring

/-- **Norm log-convexity inequality (`\label{norminequality}`, `L1038`)**: if `φ(I)^2 ≤ φ^2(I)`
for a CP map `φ : B(H) →CP B(H)`, then `‖φ^[n] 1‖^2 ≤ ‖φ^[n + 1] 1‖ * ‖φ^[n - 1] 1‖` for every
`n ≥ 1`. -/
theorem norm_cpMap_iterate_sq_le (φ : (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (hsub : (φ (1 : H →L[ℂ] H) : H →L[ℂ] H) ^ 2 ≤ φ (φ (1 : H →L[ℂ] H)))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖φ^[n] (1 : H →L[ℂ] H)‖ ^ 2 ≤
      ‖φ^[n + 1] (1 : H →L[ℂ] H)‖ * ‖φ^[n - 1] (1 : H →L[ℂ] H)‖ := by
  let b : ℝ := √(‖φ^[n + 1] (1 : H →L[ℂ] H)‖ * ‖φ^[n - 1] (1 : H →L[ℂ] H)‖)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hnonneg (k : ℕ) : 0 ≤ φ^[k] (1 : H →L[ℂ] H) := by
    rw [← cpMapPow_apply φ k 1]
    exact map_nonneg (cpMapPow φ k) zero_le_one
  have hSn := hnonneg n
  have hSn_sa : IsSelfAdjoint (φ^[n] (1 : H →L[ℂ] H)) := IsSelfAdjoint.of_nonneg hSn
  have hle_smul : φ^[n] (1 : H →L[ℂ] H) ≤ b • (1 : H →L[ℂ] H) := by
    rw [ContinuousLinearMap.le_smul_one_iff_upperFormBoundOn hSn_sa,
      ContinuousLinearMap.upperFormBoundOn_iff]
    intro x _
    have hx_nonneg : 0 ≤ (⟪φ^[n] (1 : H →L[ℂ] H) x, x⟫_ℂ).re :=
      re_inner_nonneg_of_nonneg hSn x
    have h1_nonneg : 0 ≤ (⟪φ^[n + 1] (1 : H →L[ℂ] H) x, x⟫_ℂ).re :=
      re_inner_nonneg_of_nonneg (hnonneg (n + 1)) x
    have h0_nonneg : 0 ≤ (⟪φ^[n - 1] (1 : H →L[ℂ] H) x, x⟫_ℂ).re :=
      re_inner_nonneg_of_nonneg (hnonneg (n - 1)) x
    have hprod_le : (⟪φ^[n + 1] (1 : H →L[ℂ] H) x, x⟫_ℂ).re *
        (⟪φ^[n - 1] (1 : H →L[ℂ] H) x, x⟫_ℂ).re ≤ (b * ‖x‖ ^ 2) ^ 2 := by
      calc (⟪φ^[n + 1] 1 x, x⟫_ℂ).re * (⟪φ^[n - 1] 1 x, x⟫_ℂ).re
          ≤ (‖φ^[n + 1] (1 : H →L[ℂ] H)‖ * ‖x‖ ^ 2) *
              (‖φ^[n - 1] (1 : H →L[ℂ] H)‖ * ‖x‖ ^ 2) :=
            mul_le_mul (re_inner_le_opNorm_mul_sq x) (re_inner_le_opNorm_mul_sq x)
              h0_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))
        _ = (‖φ^[n + 1] (1 : H →L[ℂ] H)‖ * ‖φ^[n - 1] (1 : H →L[ℂ] H)‖) * (‖x‖ ^ 2) ^ 2 := by
            ring
        _ = b ^ 2 * (‖x‖ ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        _ = (b * ‖x‖ ^ 2) ^ 2 := by ring
    have hsq := (re_inner_cpMap_iterate_sq_le φ hsub hn x).trans hprod_le
    rw [RCLike.re_to_complex]
    exact (sq_le_sq₀ hx_nonneg (mul_nonneg hb (sq_nonneg _))).mp hsq
  have hnorm_le : ‖φ^[n] (1 : H →L[ℂ] H)‖ ≤ b :=
    (ContinuousLinearMap.opNorm_le_iff_le_smul_one_of_nonneg hSn hb).mpr hle_smul
  calc ‖φ^[n] (1 : H →L[ℂ] H)‖ ^ 2 ≤ b ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = ‖φ^[n + 1] (1 : H →L[ℂ] H)‖ * ‖φ^[n - 1] (1 : H →L[ℂ] H)‖ :=
        Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma norm_cpMap_iterate_one_le_pow (φ : (H →L[ℂ] H) →CP (H →L[ℂ] H)) (k : ℕ) :
    ‖φ^[k] (1 : H →L[ℂ] H)‖ ≤ ‖φ (1 : H →L[ℂ] H)‖ ^ k := by
  induction k with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc ‖φ (φ^[k] 1)‖ ≤ ‖φ 1‖ * ‖φ^[k] 1‖ := φ.norm_apply_le _
      _ ≤ ‖φ 1‖ * ‖φ 1‖ ^ k := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖φ 1‖ ^ k * ‖φ 1‖ := mul_comm _ _

private lemma norm_cpMap_iterate_one_lower [Nontrivial H] (φ : (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (hsub : (φ (1 : H →L[ℂ] H) : H →L[ℂ] H) ^ 2 ≤ φ (φ (1 : H →L[ℂ] H)))
    (hpos : 0 < ‖φ (1 : H →L[ℂ] H)‖) :
    ∀ n : ℕ, 0 < ‖φ^[n] (1 : H →L[ℂ] H)‖ ∧
      ‖φ (1 : H →L[ℂ] H)‖ * ‖φ^[n] (1 : H →L[ℂ] H)‖ ≤ ‖φ^[n + 1] (1 : H →L[ℂ] H)‖ := by
  intro n
  induction n with
  | zero =>
    refine ⟨by rw [Function.iterate_zero_apply, norm_one]; exact one_pos, ?_⟩
    rw [Function.iterate_zero_apply, norm_one, mul_one, Function.iterate_one]
  | succ n ih =>
    rcases ih with ⟨hn_pos, hn_mul⟩
    have hn1_pos : 0 < ‖φ^[n + 1] (1 : H →L[ℂ] H)‖ :=
      lt_of_lt_of_le (mul_pos hpos hn_pos) hn_mul
    refine ⟨hn1_pos, ?_⟩
    have hlog : ‖φ^[n + 1] (1 : H →L[ℂ] H)‖ ^ 2 ≤
        ‖φ^[n + 2] (1 : H →L[ℂ] H)‖ * ‖φ^[n] (1 : H →L[ℂ] H)‖ := by
      simpa using norm_cpMap_iterate_sq_le φ hsub (Nat.succ_le_succ (Nat.zero_le n))
    have hmul_le : ‖φ (1 : H →L[ℂ] H)‖ * ‖φ^[n + 1] (1 : H →L[ℂ] H)‖ *
        ‖φ^[n] (1 : H →L[ℂ] H)‖ ≤ ‖φ^[n + 2] (1 : H →L[ℂ] H)‖ * ‖φ^[n] (1 : H →L[ℂ] H)‖ := by
      calc ‖φ 1‖ * ‖φ^[n + 1] 1‖ * ‖φ^[n] 1‖
          = (‖φ 1‖ * ‖φ^[n] 1‖) * ‖φ^[n + 1] 1‖ := by ring
        _ ≤ ‖φ^[n + 1] 1‖ * ‖φ^[n + 1] 1‖ :=
            mul_le_mul_of_nonneg_right hn_mul hn1_pos.le
        _ = ‖φ^[n + 1] 1‖ ^ 2 := (sq _).symm
        _ ≤ ‖φ^[n + 2] 1‖ * ‖φ^[n] 1‖ := hlog
    exact le_of_mul_le_mul_right hmul_le hn_pos

/-- Exact power identity for Appendix Proposition A (`sum-hyponormality.tex`, `L1011`): if
`φ(I)^2 ≤ φ^2(I)` for a CP map `φ : B(H) →CP B(H)`, then `‖φ^[k] 1‖ = ‖φ 1‖^k` for every
`k ≥ 1`. -/
theorem norm_cpMap_iterate_one_eq_pow (φ : (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (hsub : (φ (1 : H →L[ℂ] H) : H →L[ℂ] H) ^ 2 ≤ φ (φ (1 : H →L[ℂ] H)))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖φ^[k] (1 : H →L[ℂ] H)‖ = ‖φ (1 : H →L[ℂ] H)‖ ^ k := by
  by_cases hnt : Nontrivial H
  · by_cases h0 : φ (1 : H →L[ℂ] H) = 0
    · have hφ0 : ∀ a : H →L[ℂ] H, φ a = 0 := fun a ↦ by
        have hle := φ.norm_apply_le a
        rw [h0, norm_zero, zero_mul] at hle
        exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rw [Function.iterate_succ_apply', hφ0, h0, norm_zero, zero_pow (Nat.succ_ne_zero m)]
    · have hpos : 0 < ‖φ (1 : H →L[ℂ] H)‖ := norm_pos_iff.mpr h0
      refine le_antisymm (norm_cpMap_iterate_one_le_pow φ k) ?_
      have hge : ∀ m : ℕ, ‖φ (1 : H →L[ℂ] H)‖ ^ m ≤ ‖φ^[m] (1 : H →L[ℂ] H)‖ := fun m ↦ by
        induction m with
        | zero =>
          rw [pow_zero, Function.iterate_zero_apply, norm_one]
        | succ m ih =>
          rw [pow_succ']
          calc ‖φ 1‖ * ‖φ 1‖ ^ m ≤ ‖φ 1‖ * ‖φ^[m] 1‖ := mul_le_mul_of_nonneg_left ih hpos.le
            _ ≤ ‖φ^[m + 1] 1‖ := (norm_cpMap_iterate_one_lower φ hsub hpos m).2
      exact hge k
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    have hsub1 : φ^[k] (1 : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
    have hsub2 : φ (1 : H →L[ℂ] H) = 0 := Subsingleton.elim _ _
    rw [hsub1, hsub2, norm_zero, zero_pow (Nat.ne_of_gt hk)]

/-- **Appendix Proposition A (`sum-hyponormality.tex`, `L1006–1058`)**: if `φ : B(H) →CP B(H)`
is a completely positive map satisfying `φ(I)^2 ≤ φ^2(I)`, then
`Tendsto (fun k : ℕ ↦ ‖φ^[k] 1‖ ^ (1 / (k : ℝ))) atTop (𝓝 ‖φ 1‖)`. -/
theorem tendsto_opNorm_cpMap_iterate_one (φ : (H →L[ℂ] H) →CP (H →L[ℂ] H))
    (hsub : (φ (1 : H →L[ℂ] H) : H →L[ℂ] H) ^ 2 ≤ φ (φ (1 : H →L[ℂ] H))) :
    Tendsto (fun k : ℕ ↦ ‖φ^[k] (1 : H →L[ℂ] H)‖ ^ (1 / (k : ℝ))) atTop
      (𝓝 ‖φ (1 : H →L[ℂ] H)‖) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  rw [norm_cpMap_iterate_one_eq_pow φ hsub hk, ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hk_ne, Real.rpow_one]

end LogConvexity

end AppendixPropA

/-! ### 2. Equation `(1.5)` and Hyponormal Normaloidity -/

section NormaloidCriterion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Equation `(1.5)` (`\label{special-appendix}`, `sum-hyponormality.tex:128–133, 1064–1067`)**:
if `T` is a commuting `d`-tuple satisfying `(tupleCPMap T 1)^2 ≤ tupleCPMap T (tupleCPMap T 1)`,
then `T` is normaloid (`jointSpectralRadius T = √‖tupleCPMap T 1‖`). -/
theorem IsNormaloidTuple.of_sq_tupleCPMap_one_le {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ContinuousLinearMap.IsCommutingTuple T)
    (hsub : (tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H) ^ 2 ≤
      tupleCPMap T (tupleCPMap T (1 : H →L[ℂ] H))) :
    IsNormaloidTuple T := by
  refine isNormaloidTuple_iff.mpr ⟨hT, ?_⟩
  have h1 := tendsto_opNorm_cpMap_iterate_one (tupleCPMap T) hsub
  have h2 := ContinuousLinearMap.tendsto_opNorm_cpSum_pow_sq
    (fun j k ↦ hT.apply j k)
  have hfn : (fun X : H →L[ℂ] H ↦ ∑ j : Fin d, (T j).adjoint * X * T j) =
      (tupleCPMap T : (H →L[ℂ] H) → H →L[ℂ] H) :=
    (tupleCPMap_def T).symm
  rw [hfn] at h2
  have hsq : ContinuousLinearMap.jointSpectralRadius T ^ 2 =
      ‖(tupleCPMap T (1 : H →L[ℂ] H) : H →L[ℂ] H)‖ :=
    tendsto_nhds_unique h2 h1
  rw [← hsq, Real.sqrt_sq (ContinuousLinearMap.jointSpectralRadius_nonneg T)]

/-- **Jointly hyponormal tuples are normaloid** (`sum-hyponormality.tex:126`):
`IsHyponormalTuple T → IsNormaloidTuple T`. -/
theorem IsHyponormalTuple.isNormaloidTuple {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : IsHyponormalTuple T) : IsNormaloidTuple T :=
  IsNormaloidTuple.of_sq_tupleCPMap_one_le (isHyponormalTuple_iff.mp hT).1 hT.sq_tupleCPMap_one_le

end NormaloidCriterion

/-! ### 3. Proposition `\label{mixed-cohypo-coro}`: Compact Sum-Hyponormal Pairs -/

section MixedCohyponormal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_mul_le_adjoint_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A B : E →L[ℂ] E} (X : E →L[ℂ] E) (hAB : A ≤ B) :
    X.adjoint * A * X ≤ X.adjoint * B * X := by
  rw [← sub_nonneg] at hAB ⊢
  have heq : X.adjoint * B * X - X.adjoint * A * X =
      (CompletelyPositiveMap.conj X) (B - A) := by
    rw [CompletelyPositiveMap.conj_apply, ContinuousLinearMap.star_eq_adjoint, mul_sub, sub_mul]
  rw [heq]
  exact map_nonneg (CompletelyPositiveMap.conj X) hAB

private lemma tupleRestrict_orth_adjoint_coe {ι : Type*} {T : ι → H →L[ℂ] H}
    {M : Submodule ℂ H} [CompleteSpace M] (hM_red : IsTupleReducing T M)
    (j : ι) (x : Mᗮ) :
    ((ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal j).adjoint x : H) =
      (T j).adjoint (x : H) := by
  have hM_adj : ∀ y ∈ Mᗮ, (T j).adjoint y ∈ Mᗮ :=
    (ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mp
      ((Submodule.isReducing_orthogonal_iff M _).mpr ((isTupleReducing_iff.mp hM_red) j))).2
  rw [ContinuousLinearMap.tupleRestrict_apply,
    ContinuousLinearMap.adjoint_restrict (hM_red.isTupleInvariant_orthogonal j) hM_adj,
    ContinuousLinearMap.restrict_apply]

private lemma tupleRestrict_orth_selfCommutator_coe {ι : Type*} {T : ι → H →L[ℂ] H}
    {M : Submodule ℂ H} [CompleteSpace M] (hM_red : IsTupleReducing T M)
    (j : ι) (x : Mᗮ) :
    ((selfCommutator
        (ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal j) x : Mᗮ) : H) =
      selfCommutator (T j) (x : H) := by
  rw [selfCommutator_apply, selfCommutator_apply, Submodule.coe_sub]
  change ((ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal j).adjoint
      ((ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal j) x) : H) -
      ((ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal j)
        ((ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal j).adjoint x) :
        H) =
    (T j).adjoint (T j (x : H)) - T j ((T j).adjoint (x : H))
  congr 1
  · rw [tupleRestrict_orth_adjoint_coe hM_red j, ContinuousLinearMap.coe_tupleRestrict_apply]
  · rw [ContinuousLinearMap.coe_tupleRestrict_apply, tupleRestrict_orth_adjoint_coe hM_red j x]

private lemma eq_zero_of_isNormaloid_of_taylorSpectrum_subset_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {d : ℕ} {S : Fin d → E →L[ℂ] E} (hS_comm : ContinuousLinearMap.IsCommutingTuple S)
    (hspec : ContinuousLinearMap.taylorSpectrum S ⊆ {0}) (j : Fin d)
    (hN : (S j).IsNormaloid) : S j = 0 := by
  have hproj := ContinuousLinearMap.spectrum_eq_proj_taylorSpectrum hS_comm.apply j
  have hsub : spectrum ℂ (S j) ⊆ {0} := by
    rw [← hproj]
    rintro z ⟨μ, hμ, rfl⟩
    have hμ0 : μ = 0 := hspec hμ
    simp [hμ0]
  have hsr : spectralRadius ℂ (S j) = 0 := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun z hz ↦ ?_) bot_le
    have hz0 : z = 0 := hsub hz
    simp [hz0]
  exact ContinuousLinearMap.eq_zero_of_isNormaloid_of_spectralRadius_eq_zero hN hsr

private lemma eq_zero_of_isSumHyponormal_of_adjoint_mul_selfCommutator_nonpos {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : Fin 2 → E →L[ℂ] E} (hS_sh : IsSumHyponormal S)
    (hS_spec : ContinuousLinearMap.taylorSpectrum S ⊆ {0})
    {j k : Fin 2} (hjk : j ≠ k)
    (hS_mix : (S j).adjoint * selfCommutator (S k) * S j ≤ 0) :
    ∀ i : Fin 2, S i = 0 := by
  by_cases hnt : Nontrivial E
  · obtain ⟨hS_comm, hS_pos⟩ := isSumHyponormal_iff.mp hS_sh
    have hS_sum : tupleCommutator S = selfCommutator (S j) + selfCommutator (S k) := by
      rw [tupleCommutator_def, Fin.sum_univ_two]
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · rfl
      · exact add_comm _ _
      · exact absurd rfl hjk
    have h0_le : 0 ≤ (S j).adjoint * (selfCommutator (S j) + selfCommutator (S k)) * S j := by
      have hpos : 0 ≤ selfCommutator (S j) + selfCommutator (S k) := by
        rw [← hS_sum]; exact hS_pos
      simpa using adjoint_mul_le_adjoint_mul (S j) hpos
    have h0_le_j : 0 ≤ (S j).adjoint * selfCommutator (S j) * S j := by
      have hadd : (S j).adjoint * (selfCommutator (S j) + selfCommutator (S k)) * S j =
          (S j).adjoint * selfCommutator (S j) * S j +
            (S j).adjoint * selfCommutator (S k) * S j := by
        simp only [mul_add, add_mul]
      rw [hadd] at h0_le
      simpa using add_le_add h0_le hS_mix
    have hsub1 : (tupleCPMap ![S j] (1 : E →L[ℂ] E) : E →L[ℂ] E) ^ 2 ≤
        tupleCPMap ![S j] (tupleCPMap ![S j] (1 : E →L[ℂ] E)) := by
      have heq : tupleCPMap ![S j] (tupleCPMap ![S j] (1 : E →L[ℂ] E)) -
          (tupleCPMap ![S j] (1 : E →L[ℂ] E) : E →L[ℂ] E) ^ 2 =
          (S j).adjoint * selfCommutator (S j) * S j := by
        simp only [tupleCPMap_apply, Fin.sum_univ_one, Matrix.cons_val_zero, mul_one,
          selfCommutator_eq_sub, sq, mul_sub, sub_mul, mul_assoc]
      rw [← sub_nonneg, heq]
      exact h0_le_j
    have hSj_norm : (S j).IsNormaloid := by
      have hcomm1 : ContinuousLinearMap.IsCommutingTuple ![S j] :=
        (ContinuousLinearMap.isCommutingTuple_iff _).mpr fun a b ↦ by
          fin_cases a; fin_cases b; rfl
      exact (isNormaloidTuple_fin_one_iff ![S j]).mp
        (IsNormaloidTuple.of_sq_tupleCPMap_one_le hcomm1 hsub1)
    have hSj_zero : S j = 0 :=
      eq_zero_of_isNormaloid_of_taylorSpectrum_subset_zero hS_comm hS_spec j hSj_norm
    have hSk_hypo : (S k).IsHyponormal := by
      rw [isHyponormal_iff_selfCommutator_nonneg]
      have hcomm_eq : tupleCommutator S = selfCommutator (S k) := by
        rw [hS_sum, hSj_zero, selfCommutator_zero, zero_add]
      rwa [← hcomm_eq]
    have hSk_norm : (S k).IsNormaloid :=
      (hSk_hypo.isParanormal.isKParanormal le_rfl).isNormaloid
    have hSk_zero : S k = 0 :=
      eq_zero_of_isNormaloid_of_taylorSpectrum_subset_zero hS_comm hS_spec k hSk_norm
    intro i
    by_cases hij : i = j
    · subst hij; exact hSj_zero
    · have hik : i = k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
      subst hik; exact hSk_zero
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    exact fun _ ↦ Subsingleton.elim _ _

private lemma ring_cp_sub_sq {R : Type*} [Ring R] (a₀ b₀ a₁ b₁ : R)
    (hz : b₀ * a₀ * b₁ * a₁ + b₁ * a₁ * b₀ * a₀ = 0) :
    (b₀ * (a₀ * b₀ + a₁ * b₁) * a₀ + b₁ * (a₀ * b₀ + a₁ * b₁) * a₁) -
      (b₀ * a₀ + b₁ * a₁) ^ 2 =
    (b₀ * a₁) * (b₁ * a₀) + (b₁ * a₀) * (b₀ * a₁) := by
  have h1 : (b₀ * (a₀ * b₀ + a₁ * b₁) * a₀ + b₁ * (a₀ * b₀ + a₁ * b₁) * a₁) -
      (b₀ * a₀ + b₁ * a₁) ^ 2 -
      ((b₀ * a₁) * (b₁ * a₀) + (b₁ * a₀) * (b₀ * a₁)) =
      -(b₀ * a₀ * b₁ * a₁ + b₁ * a₁ * b₀ * a₀) := by noncomm_ring
  rw [hz, neg_zero, sub_eq_zero] at h1
  exact h1

private lemma eq_zero_of_isSumHyponormal_of_realPart_mul_eq_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : Fin 2 → E →L[ℂ] E} (hS_sh : IsSumHyponormal S)
    (hS_spec : ContinuousLinearMap.taylorSpectrum S ⊆ {0})
    (hS_re : realPart ((S 0).adjoint * S 0 * (S 1).adjoint * S 1) = 0) :
    ∀ i : Fin 2, S i = 0 := by
  obtain ⟨hS_comm, hS_pos⟩ := isSumHyponormal_iff.mp hS_sh
  have hadd_adj : (S 0).adjoint * S 0 * (S 1).adjoint * S 1 +
      (S 1).adjoint * S 1 * (S 0).adjoint * S 0 = 0 := by
    have hadj_S : ((S 0).adjoint * S 0 * (S 1).adjoint * S 1).adjoint =
        (S 1).adjoint * S 1 * (S 0).adjoint * S 0 := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      simp [star_mul, ContinuousLinearMap.star_eq_adjoint, mul_assoc]
    have hre_coe : (realPart ((S 0).adjoint * S 0 * (S 1).adjoint * S 1) : E →L[ℂ] E) = 0 :=
      congrArg Subtype.val hS_re
    have h2 : (2 : ℂ) • (realPart ((S 0).adjoint * S 0 * (S 1).adjoint * S 1) : E →L[ℂ] E) =
        (S 0).adjoint * S 0 * (S 1).adjoint * S 1 +
          (S 1).adjoint * S 1 * (S 0).adjoint * S 0 := by
      rw [realPart_coe_eq_half_add, smul_smul, hadj_S]
      norm_num
    rw [← h2, hre_coe, smul_zero]
  have hcomm_order : S 0 * (S 0).adjoint + S 1 * (S 1).adjoint ≤
      (S 0).adjoint * S 0 + (S 1).adjoint * S 1 := by
    rw [← sub_nonneg]
    have heq : ((S 0).adjoint * S 0 + (S 1).adjoint * S 1) -
        (S 0 * (S 0).adjoint + S 1 * (S 1).adjoint) = tupleCommutator S := by
      rw [tupleCommutator_def, Fin.sum_univ_two, selfCommutator_eq_sub, selfCommutator_eq_sub]
      abel
    rw [heq]
    exact hS_pos
  have hstep1 : (S 0).adjoint * (S 0 * (S 0).adjoint + S 1 * (S 1).adjoint) * S 0 +
      (S 1).adjoint * (S 0 * (S 0).adjoint + S 1 * (S 1).adjoint) * S 1 ≤
      tupleCPMap S (tupleCPMap S (1 : E →L[ℂ] E)) := by
    have heq1 : (tupleCPMap S (tupleCPMap S (1 : E →L[ℂ] E)) : E →L[ℂ] E) =
        (S 0).adjoint * ((S 0).adjoint * S 0 + (S 1).adjoint * S 1) * S 0 +
          (S 1).adjoint * ((S 0).adjoint * S 0 + (S 1).adjoint * S 1) * S 1 := by
      simp [tupleCPMap_apply, Fin.sum_univ_two]
    rw [heq1]
    exact add_le_add (adjoint_mul_le_adjoint_mul (S 0) hcomm_order)
      (adjoint_mul_le_adjoint_mul (S 1) hcomm_order)
  have hstep2 : (tupleCPMap S (1 : E →L[ℂ] E) : E →L[ℂ] E) ^ 2 ≤
      (S 0).adjoint * (S 0 * (S 0).adjoint + S 1 * (S 1).adjoint) * S 0 +
        (S 1).adjoint * (S 0 * (S 0).adjoint + S 1 * (S 1).adjoint) * S 1 := by
    have ha1 : ((S 1).adjoint * S 0).adjoint = (S 0).adjoint * S 1 := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
    have ha2 : ((S 0).adjoint * S 1).adjoint = (S 1).adjoint * S 0 := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]
    have hzero : (S 0).adjoint * S 0 * (S 1).adjoint * S 1 +
        (S 1).adjoint * S 1 * (S 0).adjoint * S 0 = 0 := hadd_adj
    have hdiff : ((S 0).adjoint * (S 0 * (S 0).adjoint + S 1 * (S 1).adjoint) * S 0 +
        (S 1).adjoint * (S 0 * (S 0).adjoint + S 1 * (S 1).adjoint) * S 1) -
        (tupleCPMap S (1 : E →L[ℂ] E) : E →L[ℂ] E) ^ 2 =
        ((S 1).adjoint * S 0).adjoint * ((S 1).adjoint * S 0) +
          ((S 0).adjoint * S 1).adjoint * ((S 0).adjoint * S 1) := by
      rw [ha1, ha2, tupleCPMap_one, Fin.sum_univ_two]
      exact ring_cp_sub_sq (S 0) (S 0).adjoint (S 1) (S 1).adjoint hzero
    rw [← sub_nonneg, hdiff]
    refine add_nonneg ?_ ?_ <;>
      exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.isPositive_adjoint_comp_self _)
  have hnorm_S : IsNormaloidTuple S :=
    IsNormaloidTuple.of_sq_tupleCPMap_one_le hS_comm (hstep2.trans hstep1)
  have hjsr : ContinuousLinearMap.jointSpectralRadius S = 0 :=
    ContinuousLinearMap.jointSpectralRadius_eq_zero_of_taylorSpectrum_subset_zero hS_spec
  have hcp_zero : (tupleCPMap S (1 : E →L[ℂ] E) : E →L[ℂ] E) = 0 := by
    have hsqrt : √‖(tupleCPMap S (1 : E →L[ℂ] E) : E →L[ℂ] E)‖ = 0 := by
      rw [← (isNormaloidTuple_iff.mp hnorm_S).2, hjsr]
    have hle0 : ‖(tupleCPMap S (1 : E →L[ℂ] E) : E →L[ℂ] E)‖ ≤ 0 := Real.sqrt_eq_zero'.mp hsqrt
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  intro i
  have hle_i : 0 ≤ (S i).adjoint * S i ∧
      (S i).adjoint * S i ≤ (tupleCPMap S (1 : E →L[ℂ] E) : E →L[ℂ] E) := by
    refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.isPositive_adjoint_comp_self _), ?_⟩
    rw [tupleCPMap_one, Fin.sum_univ_two]
    fin_cases i
    · exact le_add_of_nonneg_right (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.isPositive_adjoint_comp_self _))
    · exact le_add_of_nonneg_left (ContinuousLinearMap.nonneg_iff_isPositive.mpr
        (ContinuousLinearMap.isPositive_adjoint_comp_self _))
  have hprod0 : (S i).adjoint * S i = 0 := by
    rw [hcp_zero] at hle_i
    exact le_antisymm hle_i.2 hle_i.1
  have hnorm0 : ‖S i‖ * ‖S i‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, ContinuousLinearMap.star_eq_adjoint, hprod0, norm_zero]
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm0)

private lemma isNormalTuple_of_compact_decomposition_orthogonal_eq_zero {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT : IsSumHyponormal T)
    (hM_red : IsTupleReducing T (jointEigenspaceClosure T))
    (hM_norm :
      IsNormalTuple (ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant))
    (hS_zero :
      ∀ j : Fin d,
        ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal j = 0) :
    IsNormalTuple T := by
  refine isNormalTuple_iff.mpr ⟨(isSumHyponormal_iff.mp hT).1, fun j ↦ ?_⟩
  refine (ContinuousLinearMap.isStarNormal_iff_restrict_of_isReducing
    ((isTupleReducing_iff.mp hM_red) j)).mpr ⟨?_, ?_⟩
  · simpa [ContinuousLinearMap.tupleRestrict_apply] using (isNormalTuple_iff.mp hM_norm).2 j
  · have hSj0 : (T j).restrict ((isTupleReducing_iff.mp hM_red) j).orthogonal_mapsTo = 0 := by
      simpa [ContinuousLinearMap.tupleRestrict_apply] using hS_zero j
    rw [hSj0]
    infer_instance

/-- **Proposition `\label{mixed-cohypo-coro}` (a)** (`sum-hyponormality.tex:786–808`):
if `T : Fin 2 → H →L[ℂ] H` is a sum-hyponormal pair of compact operators satisfying
`(T j)† * [T k†, T k] * T j ≤ 0` for some `j ≠ k`, then `T` is normal. -/
theorem IsSumHyponormal.isNormalTuple_of_adjoint_mul_selfCommutator_nonpos
    {T : Fin 2 → H →L[ℂ] H} (hT : IsSumHyponormal T) (hcpt : ∀ j, IsCompactOperator (T j))
    (hmix : ∃ j k : Fin 2, j ≠ k ∧ (T j).adjoint * selfCommutator (T k) * T j ≤ 0) :
    IsNormalTuple T := by
  obtain ⟨j, k, hjk, hle⟩ := hmix
  obtain ⟨hM_red, hdecomp⟩ := hT.compact_decomposition hcpt
  obtain ⟨hN, hS_sh, _, hS_spec, _⟩ := hdecomp hM_red
  let S := ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal
  have hS_mix : (S j).adjoint * selfCommutator (S k) * S j ≤ 0 := by
    have hsa_S : IsSelfAdjoint ((S j).adjoint * selfCommutator (S k) * S j) := by
      have hk := (isSelfAdjoint_selfCommutator (S k)).star_eq
      rw [ContinuousLinearMap.star_eq_adjoint] at hk
      rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint]
      simp [star_mul, ContinuousLinearMap.star_eq_adjoint, mul_assoc, hk]
    have hcoe (x : (jointEigenspaceClosure T)ᗮ) :
        (((S j).adjoint * selfCommutator (S k) * S j) x : H) =
          ((T j).adjoint * selfCommutator (T k) * T j) (x : H) := by
      change ((S j).adjoint (selfCommutator (S k) (S j x)) : H) =
        (T j).adjoint (selfCommutator (T k) (T j (x : H)))
      rw [tupleRestrict_orth_adjoint_coe hM_red j, tupleRestrict_orth_selfCommutator_coe hM_red k,
        ContinuousLinearMap.coe_tupleRestrict_apply]
    rw [← sub_nonneg, zero_sub, ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_def']
    refine ⟨hsa_S.neg, fun x ↦ ?_⟩
    have hpos_T := (ContinuousLinearMap.isPositive_def'.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hle))).2 (x : H)
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
      sub_apply, zero_apply, zero_sub,
      inner_neg_left, Complex.neg_re, neg_nonneg] at hpos_T
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
      neg_apply, inner_neg_left, Complex.neg_re, neg_nonneg, Submodule.coe_inner, hcoe x]
    exact hpos_T
  exact isNormalTuple_of_compact_decomposition_orthogonal_eq_zero hT hM_red hN
    (eq_zero_of_isSumHyponormal_of_adjoint_mul_selfCommutator_nonpos hS_sh hS_spec hjk hS_mix)

/-- **Proposition `\label{mixed-cohypo-coro}` (b)** (`sum-hyponormality.tex:791, 809–871`):
if `T : Fin 2 → H →L[ℂ] H` is a sum-hyponormal pair of compact operators satisfying
`realPart ((T 0)† * T 0 * (T 1)† * T 1) = 0`, then `T` is normal. -/
theorem IsSumHyponormal.isNormalTuple_of_realPart_mul_eq_zero
    {T : Fin 2 → H →L[ℂ] H} (hT : IsSumHyponormal T) (hcpt : ∀ j, IsCompactOperator (T j))
    (hre : realPart ((T 0).adjoint * T 0 * (T 1).adjoint * T 1) = 0) :
    IsNormalTuple T := by
  obtain ⟨hM_red, hdecomp⟩ := hT.compact_decomposition hcpt
  obtain ⟨hN, hS_sh, _, hS_spec, _⟩ := hdecomp hM_red
  let S := ContinuousLinearMap.tupleRestrict hM_red.isTupleInvariant_orthogonal
  have hS_re : realPart ((S 0).adjoint * S 0 * (S 1).adjoint * S 1) = 0 := by
    ext1
    ext x
    change ((realPart ((S 0).adjoint * S 0 * (S 1).adjoint * S 1) :
        (jointEigenspaceClosure T)ᗮ →L[ℂ] (jointEigenspaceClosure T)ᗮ) x : H) = 0
    have hcoeA (y : (jointEigenspaceClosure T)ᗮ) :
        (((S 0).adjoint * S 0 * (S 1).adjoint * S 1) y : H) =
          ((T 0).adjoint * T 0 * (T 1).adjoint * T 1) (y : H) := by
      change ((S 0).adjoint (S 0 ((S 1).adjoint (S 1 y))) : H) =
        (T 0).adjoint (T 0 ((T 1).adjoint (T 1 (y : H))))
      rw [tupleRestrict_orth_adjoint_coe hM_red 0, ContinuousLinearMap.coe_tupleRestrict_apply,
        tupleRestrict_orth_adjoint_coe hM_red 1, ContinuousLinearMap.coe_tupleRestrict_apply]
    have hadj_T : ((T 0).adjoint * T 0 * (T 1).adjoint * T 1).adjoint =
        (T 1).adjoint * T 1 * (T 0).adjoint * T 0 := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      simp [star_mul, ContinuousLinearMap.star_eq_adjoint, mul_assoc]
    have hadj_S : ((S 0).adjoint * S 0 * (S 1).adjoint * S 1).adjoint =
        (S 1).adjoint * S 1 * (S 0).adjoint * S 0 := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      simp [star_mul, ContinuousLinearMap.star_eq_adjoint, mul_assoc]
    have hcoeB (y : (jointEigenspaceClosure T)ᗮ) :
        ((((S 0).adjoint * S 0 * (S 1).adjoint * S 1).adjoint) y : H) =
          (((T 0).adjoint * T 0 * (T 1).adjoint * T 1).adjoint) (y : H) := by
      rw [hadj_S, hadj_T]
      change ((S 1).adjoint (S 1 ((S 0).adjoint (S 0 y))) : H) =
        (T 1).adjoint (T 1 ((T 0).adjoint (T 0 (y : H))))
      rw [tupleRestrict_orth_adjoint_coe hM_red 1, ContinuousLinearMap.coe_tupleRestrict_apply,
        tupleRestrict_orth_adjoint_coe hM_red 0, ContinuousLinearMap.coe_tupleRestrict_apply]
    rw [realPart_coe_eq_half_add, smul_apply, add_apply, Submodule.coe_smul, Submodule.coe_add,
      hcoeA, hcoeB]
    have hre_coe := congrArg (fun f : selfAdjoint (H →L[ℂ] H) ↦ (f : H →L[ℂ] H) (x : H)) hre
    simpa [realPart_coe_eq_half_add] using hre_coe
  exact isNormalTuple_of_compact_decomposition_orthogonal_eq_zero hT hM_red hN
    (eq_zero_of_isSumHyponormal_of_realPart_mul_eq_zero hS_sh hS_spec hS_re)

/-- **Proposition `\label{mixed-cohypo-coro}`** (`sum-hyponormality.tex:782–794`): if `T` is a
sum-hyponormal pair of compact operators satisfying either `(a)` `(T j)† * [T k†, T k] * T j ≤ 0`
for some `j ≠ k` or `(b)` `realPart ((T 0)† * T 0 * (T 1)† * T 1) = 0`, then `T` is normal. -/
theorem IsSumHyponormal.isNormalTuple_of_mixed_cohyponormal
    {T : Fin 2 → H →L[ℂ] H} (hT : IsSumHyponormal T) (hcpt : ∀ j, IsCompactOperator (T j))
    (hmix : (∃ j k : Fin 2, j ≠ k ∧ (T j).adjoint * selfCommutator (T k) * T j ≤ 0) ∨
      realPart ((T 0).adjoint * T 0 * (T 1).adjoint * T 1) = 0) :
    IsNormalTuple T := by
  rcases hmix with ha | hb
  · exact hT.isNormalTuple_of_adjoint_mul_selfCommutator_nonpos hcpt ha
  · exact hT.isNormalTuple_of_realPart_mul_eq_zero hcpt hb

end MixedCohyponormal

end Papers.arxiv_2609_19287
