module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Ordered POVMs and Residual
   Collapse", arXiv:2605.17592, https://arxiv.org/abs/2605.17592. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositiveContraction
public import PaperLib.Analysis.Normed.ClosedRangeSplitting
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Core Definitions for Ordered Discrete POVMs and Residual Collapse

Foundational definitions for discrete positive operator-valued measures (POVMs), positive
contractions, the sequential residual recursion `(R_n, T_n)`, the residual transform `Ψ` and its
iterates on index sets of order type `ω + r` (`ℕ ⊕ Fin r`), the ordered kernel filtration
`F_k = ⨅ j < k, ker (A j)`, the collapse map `𝒞`, and collapsed POVMs on a complex Hilbert
space `H`.

## Main declarations

* `Papers.arxiv_2605_17592.IsPositiveContraction`: predicate `0 ≤ T ∧ T ≤ 1` for bounded
  operators on a complex Hilbert space `H`.
* `Papers.arxiv_2605_17592.DiscretePOVM`: structure packaging a family of positive effects
  `effects : ι → (H →L[ℂ] H)` summing strongly to `1`.
* `Papers.arxiv_2605_17592.residualSeq`, `Papers.arxiv_2605_17592.extractedSeq`,
  `Papers.arxiv_2605_17592.residualLimit`: the sequential residual recursion `R_0 = 1`,
  `T_n = R_n^{1/2} A_n R_n^{1/2}`, `R_{n+1} = R_n^{1/2} (1 - A_n) R_n^{1/2}` (indexed from `n = 0`)
  and strong limit `R_∞`.
* `Papers.arxiv_2605_17592.finiteResidual`, `Papers.arxiv_2605_17592.finiteExtracted`,
  `Papers.arxiv_2605_17592.residualTransform`,
  `Papers.arxiv_2605_17592.residualTransformOmegaFin`,
  `Papers.arxiv_2605_17592.iteratedResidualTransform`,
  `Papers.arxiv_2605_17592.iteratedResidualTransformFromOmegaFin`: the residual transform `Ψ` and
  its iterates on `ℕ ⊕ Fin r`.
* `Papers.arxiv_2605_17592.orderedKernelSubspace`, `Papers.arxiv_2605_17592.orderedKernelProj`,
  `Papers.arxiv_2605_17592.collapsedEffect`, `Papers.arxiv_2605_17592.collapsedEscape`,
  `Papers.arxiv_2605_17592.collapseMap`, `Papers.arxiv_2605_17592.IsCollapsedPOVM`: ordered
  kernel filtration, the collapse map `𝒞`, and collapsed POVMs.

## Source correspondence

Cites `povm.tex` (`arXiv:2605.17592`):
* `eq:2-1`: `residualSeq`, `extractedSeq`, `residualLimit`.
* `eq:3-1`: `residualTransform`, `residualTransformOmegaFin`, `iteratedResidualTransform`,
  `iteratedResidualTransformFromOmegaFin`.
* `def:4-1`, `enu:4-1-a`, `enu:4-1-b`: `orderedKernelSubspace`, `orderedKernelProj`,
  `collapsedEffect`, `collapsedEscape`, `collapseMap`, `IsCollapsedPOVM`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2605_17592

section PositiveContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded operator `T : H →L[ℂ] H` is a positive contraction if `0 ≤ T` and `T ≤ 1` in the
Loewner order. -/
def IsPositiveContraction (T : H →L[ℂ] H) : Prop :=
  0 ≤ T ∧ T ≤ 1

/-- Definitional characterization of `IsPositiveContraction`. -/
@[simp, grind =]
theorem isPositiveContraction_iff (T : H →L[ℂ] H) :
    IsPositiveContraction T ↔ 0 ≤ T ∧ T ≤ 1 :=
  Iff.rfl

theorem IsPositiveContraction.nonneg {T : H →L[ℂ] H} (hT : IsPositiveContraction T) : 0 ≤ T :=
  hT.1

theorem IsPositiveContraction.le_one {T : H →L[ℂ] H} (hT : IsPositiveContraction T) : T ≤ 1 :=
  hT.2

theorem IsPositiveContraction.one_sub {T : H →L[ℂ] H} (hT : IsPositiveContraction T) :
    IsPositiveContraction (1 - T) :=
  ⟨sub_nonneg.mpr hT.2, sub_le_self 1 hT.1⟩

theorem IsPositiveContraction.sub_of_le {A B : H →L[ℂ] H}
    (hB : IsPositiveContraction B) (hAB : A ≤ B) (hA0 : 0 ≤ A) :
    IsPositiveContraction (B - A) :=
  ⟨sub_nonneg.mpr hAB, (sub_le_self B hA0).trans hB.2⟩

variable [CompleteSpace H]

theorem isPositiveContraction_zero : IsPositiveContraction (0 : H →L[ℂ] H) :=
  ⟨le_rfl, zero_le_one⟩

theorem isPositiveContraction_one : IsPositiveContraction (1 : H →L[ℂ] H) :=
  ⟨zero_le_one, le_rfl⟩

theorem IsPositiveContraction.isSelfAdjoint {T : H →L[ℂ] H} (hT : IsPositiveContraction T) :
    IsSelfAdjoint T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT.1).isSelfAdjoint

theorem IsPositiveContraction.norm_le_one {T : H →L[ℂ] H} (hT : IsPositiveContraction T) :
    ‖T‖ ≤ 1 := by
  have hS0 : 0 ≤ CFC.sqrt T := CFC.sqrt_nonneg T
  have hSsa0 : IsSelfAdjoint (CFC.sqrt T) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hS0).isSelfAdjoint
  have hSsa : (CFC.sqrt T).adjoint = CFC.sqrt T := hSsa0
  have hSS : CFC.sqrt T * CFC.sqrt T = T := CFC.sqrt_mul_sqrt_self T hT.1
  have hSnorm : ‖CFC.sqrt T‖ ^ 2 = ‖T‖ := by
    calc
      ‖CFC.sqrt T‖ ^ 2 = ‖CFC.sqrt T‖ * ‖CFC.sqrt T‖ := sq _
      _ = ‖star (CFC.sqrt T) * CFC.sqrt T‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖CFC.sqrt T * CFC.sqrt T‖ := by rw [hSsa0.star_eq]
      _ = ‖T‖ := by rw [hSS]
  have hbound : ∀ u : H, ‖T u‖ ≤ Real.sqrt ‖T‖ * ‖u‖ := by
    intro u
    have hre_le : RCLike.re ⟪T u, u⟫_ℂ ≤ ‖u‖ ^ 2 := by
      have hd :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hT.2)).re_inner_nonneg_left u
      rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub] at hd
      have h1u : RCLike.re ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      linarith
    have hin : RCLike.re ⟪T u, u⟫_ℂ = ‖CFC.sqrt T u‖ ^ 2 := by
      have h2 : ⟪T u, u⟫_ℂ = (‖CFC.sqrt T u‖ ^ 2 : ℂ) := by
        calc
          ⟪T u, u⟫_ℂ = ⟪CFC.sqrt T (CFC.sqrt T u), u⟫_ℂ := by
            conv_lhs => rw [← hSS]
            rfl
          _ = ⟪(CFC.sqrt T).adjoint (CFC.sqrt T u), u⟫_ℂ := by rw [hSsa]
          _ = ⟪CFC.sqrt T u, CFC.sqrt T u⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left (CFC.sqrt T) u (CFC.sqrt T u)
          _ = (‖CFC.sqrt T u‖ ^ 2 : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; rfl
      rw [h2]; norm_cast
    have hsq : ‖T u‖ ^ 2 ≤ (Real.sqrt ‖T‖ * ‖u‖) ^ 2 := by
      calc
        ‖T u‖ ^ 2 = ‖CFC.sqrt T (CFC.sqrt T u)‖ ^ 2 := by
          conv_lhs => rw [← hSS]
          rfl
        _ ≤ (‖CFC.sqrt T‖ * ‖CFC.sqrt T u‖) ^ 2 := by gcongr; exact (CFC.sqrt T).le_opNorm _
        _ = ‖CFC.sqrt T‖ ^ 2 * ‖CFC.sqrt T u‖ ^ 2 := by ring
        _ = ‖T‖ * RCLike.re ⟪T u, u⟫_ℂ := by rw [hSnorm, hin]
        _ ≤ ‖T‖ * ‖u‖ ^ 2 := by gcongr
        _ = (Real.sqrt ‖T‖ * ‖u‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (norm_nonneg T)]
    exact (abs_le_of_sq_le_sq' (by linarith) (by positivity)).2
  have hop : ‖T‖ ≤ Real.sqrt ‖T‖ :=
    T.opNorm_le_bound (Real.sqrt_nonneg ‖T‖) hbound
  have hsq_op : ‖T‖ ^ 2 ≤ ‖T‖ := by
    calc
      ‖T‖ ^ 2 ≤ (Real.sqrt ‖T‖) ^ 2 := by gcongr
      _ = ‖T‖ := Real.sq_sqrt (norm_nonneg T)
  nlinarith [norm_nonneg T]

theorem IsPositiveContraction.sqrt {T : H →L[ℂ] H} (hT : IsPositiveContraction T) :
    IsPositiveContraction (CFC.sqrt T) := by
  have hS0 : 0 ≤ CFC.sqrt T := CFC.sqrt_nonneg T
  have hSsa0 : IsSelfAdjoint (CFC.sqrt T) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hS0).isSelfAdjoint
  have hnormT : ‖T‖ ≤ 1 := hT.norm_le_one
  have hsq_norm : ‖CFC.sqrt T‖ ^ 2 = ‖T‖ := by
    calc
      ‖CFC.sqrt T‖ ^ 2 = ‖CFC.sqrt T‖ * ‖CFC.sqrt T‖ := sq _
      _ = ‖star (CFC.sqrt T) * CFC.sqrt T‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖CFC.sqrt T * CFC.sqrt T‖ := by rw [hSsa0.star_eq]
      _ = ‖T‖ := by rw [CFC.sqrt_mul_sqrt_self T hT.1]
  have hnormS : ‖CFC.sqrt T‖ ≤ 1 := by nlinarith [norm_nonneg (CFC.sqrt T)]
  have h1Ssa : IsSelfAdjoint (1 - CFC.sqrt T) :=
    IsSelfAdjoint.sub (star_one (H →L[ℂ] H)) hSsa0
  refine ⟨hS0, ?_⟩
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h1Ssa, fun u ↦ ?_⟩
  have hbound : RCLike.re ⟪CFC.sqrt T u, u⟫_ℂ ≤ ‖u‖ ^ 2 := by
    calc
      RCLike.re ⟪CFC.sqrt T u, u⟫_ℂ ≤ ‖⟪CFC.sqrt T u, u⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖CFC.sqrt T u‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ (‖CFC.sqrt T‖ * ‖u‖) * ‖u‖ := by gcongr; exact (CFC.sqrt T).le_opNorm u
      _ ≤ (1 * ‖u‖) * ‖u‖ := by gcongr
      _ = ‖u‖ ^ 2 := by ring
  have h1u : ⟪(1 : H →L[ℂ] H) u, u⟫_ℂ = (‖u‖ ^ 2 : ℂ) := by
    change ⟪u, u⟫_ℂ = (‖u‖ ^ 2 : ℂ)
    rw [inner_self_eq_norm_sq_to_K]
    rfl
  have hrealS : ⟪CFC.sqrt T u, u⟫_ℂ = (RCLike.re ⟪CFC.sqrt T u, u⟫_ℂ : ℂ) := by
    refine (RCLike.conj_eq_iff_re.mp ?_).symm
    have heq := (ContinuousLinearMap.nonneg_iff_isPositive.mp hS0).inner_left_eq_inner_right u u
    simpa [inner_conj_symm] using heq.symm
  rw [sub_apply, inner_sub_left, h1u, hrealS, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
  have hge : 0 ≤ ‖u‖ ^ 2 - RCLike.re ⟪CFC.sqrt T u, u⟫_ℂ := by linarith
  exact (RCLike.ofReal_nonneg (K := ℂ)).mpr hge

theorem IsPositiveContraction.conj_sqrt {R A : H →L[ℂ] H}
    (hR : IsPositiveContraction R) (hA : IsPositiveContraction A) :
    IsPositiveContraction (CFC.sqrt R * A * CFC.sqrt R) := by
  have hS := hR.sqrt
  have hSsa : (CFC.sqrt R).adjoint = CFC.sqrt R := hS.isSelfAdjoint
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have hconj := (ContinuousLinearMap.nonneg_iff_isPositive.mp hA.1).conj_adjoint (CFC.sqrt R)
    rwa [hSsa] at hconj
  · have hdiff : R - CFC.sqrt R * A * CFC.sqrt R =
        CFC.sqrt R * (1 - A) * CFC.sqrt R := by
      calc
        R - CFC.sqrt R * A * CFC.sqrt R =
            CFC.sqrt R * 1 * CFC.sqrt R - CFC.sqrt R * A * CFC.sqrt R := by
          rw [mul_one, CFC.sqrt_mul_sqrt_self R hR.1]
        _ = CFC.sqrt R * (1 - A) * CFC.sqrt R := by noncomm_ring
    have hsub0 : 0 ≤ R - CFC.sqrt R * A * CFC.sqrt R := by
      rw [hdiff, ContinuousLinearMap.nonneg_iff_isPositive]
      have hconj :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hA.one_sub.1).conj_adjoint (CFC.sqrt R)
      rwa [hSsa] at hconj
    exact (sub_nonneg.mp hsub0).trans hR.2

theorem IsPositiveContraction.of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    IsPositiveContraction P :=
  ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.IsPositive.of_isStarProjection hP),
    by
      rw [ContinuousLinearMap.le_def]
      exact ContinuousLinearMap.IsPositive.of_isStarProjection hP.one_sub⟩

end PositiveContraction

section DiscretePOVM

/-- A discrete positive operator-valued measure (POVM) on `H` indexed by `ι` is a family of
positive bounded operators `effects : ι → (H →L[ℂ] H)` summing strongly to `1`. -/
structure DiscretePOVM (ι : Type*) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The operator effect assigned to each measurement outcome `i : ι`. -/
  effects : ι → (H →L[ℂ] H)
  /-- Positivity `0 ≤ effects i` of every effect. -/
  nonneg : ∀ i : ι, 0 ≤ effects i
  /-- Strong normalization `∑' i, effects i x = x` for every vector `x : H`. -/
  hasSum_id : ∀ x : H, HasSum (fun i : ι ↦ effects i x) x

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
@[ext]
theorem DiscretePOVM.ext {A B : DiscretePOVM ι H} (h : A.effects = B.effects) : A = B := by
  cases A; cases B; simp only [DiscretePOVM.mk.injEq]; exact h

theorem DiscretePOVM.isSelfAdjoint (A : DiscretePOVM ι H) (i : ι) :
    IsSelfAdjoint (A.effects i) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (A.nonneg i)).isSelfAdjoint

omit [CompleteSpace H] in
theorem DiscretePOVM.hasSum_inner_self (A : DiscretePOVM ι H) (x : H) :
    HasSum (fun i : ι ↦ ⟪A.effects i x, x⟫_ℂ) ⟪x, x⟫_ℂ := by
  have h1 := ((continuous_id (X := H)).inner (𝕜 := ℂ) (continuous_const (y := x))).tendsto x |>.comp
    (A.hasSum_id x)
  simpa [HasSum, Function.comp_def, sum_inner] using h1

theorem DiscretePOVM.le_one (A : DiscretePOVM ι H) (i : ι) : A.effects i ≤ 1 := by
  classical
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  have hsa : IsSelfAdjoint (1 - A.effects i) :=
    IsSelfAdjoint.sub (star_one (H →L[ℂ] H)) (A.isSelfAdjoint i)
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa, fun x ↦ ?_⟩
  have hsum : HasSum (fun j : ι ↦ RCLike.re ⟪A.effects j x, x⟫_ℂ) (RCLike.re ⟪x, x⟫_ℂ) := by
    have h1 := ((RCLike.continuous_re (K := ℂ)).tendsto ⟪x, x⟫_ℂ).comp (A.hasSum_inner_self x)
    simpa [HasSum, Function.comp_def, map_sum] using h1
  have hterm_nonneg : ∀ j : ι, 0 ≤ RCLike.re ⟪A.effects j x, x⟫_ℂ := fun j ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (A.nonneg j)).re_inner_nonneg_left x
  have hle : RCLike.re ⟪A.effects i x, x⟫_ℂ ≤ RCLike.re ⟪x, x⟫_ℂ :=
    le_hasSum hsum i (fun j _ ↦ hterm_nonneg j)
  rw [sub_apply, one_apply_eq_self, inner_sub_left, Complex.nonneg_iff, Complex.sub_re,
    Complex.sub_im]
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  have h1im : (⟪x, x⟫_ℂ).im = 0 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2im : (⟪A.effects i x, x⟫_ℂ).im = 0 := by
    have heq :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (A.nonneg i)).inner_left_eq_inner_right x x
    conv_rhs at heq => rw [← inner_conj_symm]
    have hconj := congrArg Complex.im heq
    rw [Complex.conj_im] at hconj
    linarith
  linarith

theorem DiscretePOVM.isPositiveContraction (A : DiscretePOVM ι H) (i : ι) :
    IsPositiveContraction (A.effects i) :=
  ⟨A.nonneg i, A.le_one i⟩

/-- If `E : ℕ → (H →L[ℂ] H)` is a sequence of positive operators whose partial sums are bounded
above by `1`, then `fun n ↦ E n x` is unconditionally summable for every `x : H`. -/
theorem summable_apply_of_sum_le_one {E : ℕ → (H →L[ℂ] H)}
    (hpos : ∀ n : ℕ, 0 ≤ E n) (hle : ∀ N : ℕ, ∑ n ∈ Finset.range N, E n ≤ 1) (x : H) :
    Summable (fun n : ℕ ↦ E n x) := by
  rw [summable_iff_cauchySeq_finset, Metric.cauchySeq_iff]
  intro ε hε
  let g : ℕ → ℝ := fun N ↦ RCLike.re ⟪(∑ n ∈ Finset.range N, E n) x, x⟫_ℂ
  have hg_mono : Monotone g := by
    intro m n hmn
    have hsub0 : 0 ≤ (∑ k ∈ Finset.range n, E k) - (∑ k ∈ Finset.range m, E k) :=
      sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
        fun k _ _ ↦ hpos k)
    have hd := (ContinuousLinearMap.nonneg_iff_isPositive.mp hsub0).re_inner_nonneg_left x
    rw [sub_apply, inner_sub_left, map_sub] at hd
    change g m ≤ g n
    linarith
  have hg_bdd : BddAbove (Set.range g) := by
    refine ⟨RCLike.re ⟪x, x⟫_ℂ, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hd :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr (hle N))).re_inner_nonneg_left x
    rw [sub_apply, one_apply_eq_self, inner_sub_left, map_sub] at hd
    change g N ≤ RCLike.re ⟪x, x⟫_ℂ
    linarith
  have hg_cauchy : CauchySeq g := (tendsto_atTop_ciSup hg_mono hg_bdd).cauchySeq
  have hε2 : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hg_cauchy ((ε / 2) ^ 2) hε2
  have htail : ∀ s : Finset ℕ, Finset.range N₀ ⊆ s →
      dist (∑ n ∈ s, E n x) (∑ n ∈ Finset.range N₀, E n x) < ε / 2 := by
    intro s hs
    have hdiff_sum : ∑ n ∈ s, E n x - ∑ n ∈ Finset.range N₀, E n x =
        ∑ n ∈ s \ Finset.range N₀, E n x := by
      rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
    rw [dist_eq_norm, hdiff_sum]
    set t := s \ Finset.range N₀
    have ht_disj : Disjoint t (Finset.range N₀) := Finset.sdiff_disjoint
    let M := max N₀ (t.sup id + 1)
    have hsub_ico : t ⊆ Finset.Ico N₀ M := by
      intro n hn
      rw [Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        exact Finset.disjoint_left.mp ht_disj hn (Finset.mem_range.mpr hlt)
      · exact lt_of_le_of_lt (Finset.le_sup (f := id) hn)
          (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    set S_t := ∑ n ∈ t, E n
    have hSt0 : 0 ≤ S_t := Finset.sum_nonneg fun n _ ↦ hpos n
    have hSt_le : S_t ≤ (∑ n ∈ Finset.range M, E n) - (∑ n ∈ Finset.range N₀, E n) := by
      have hsplit : ∑ n ∈ Finset.range M, E n =
          (∑ n ∈ Finset.range N₀, E n) + ∑ n ∈ Finset.Ico N₀ M, E n :=
        (Finset.sum_range_add_sum_Ico E (le_max_left N₀ _)).symm
      rw [hsplit, add_sub_cancel_left]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun n _ _ ↦ hpos n
    have hSt_le1 : S_t ≤ 1 :=
      hSt_le.trans ((sub_le_self _ (Finset.sum_nonneg fun n _ ↦ hpos n)).trans (hle M))
    have hSt_norm : ‖S_t‖ ≤ 1 := IsPositiveContraction.norm_le_one ⟨hSt0, hSt_le1⟩
    have hinner_le : RCLike.re ⟪S_t x, x⟫_ℂ ≤ g M - g N₀ := by
      have hd := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (sub_nonneg.mpr hSt_le)).re_inner_nonneg_left x
      rw [sub_apply, sub_apply, inner_sub_left, inner_sub_left, map_sub, map_sub] at hd
      change RCLike.re ⟪S_t x, x⟫_ℂ ≤ g M - g N₀
      linarith
    have hg_diff : g M - g N₀ < (ε / 2) ^ 2 := by
      have hd := hN₀ M (le_max_left N₀ _) N₀ le_rfl
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hg_mono (le_max_left N₀ _)))] at hd
      exact hd
    have hsq_bound : ‖S_t x‖ ^ 2 ≤ ‖S_t‖ * RCLike.re ⟪S_t x, x⟫_ℂ := by
      set R := CFC.sqrt S_t
      have hR0 : 0 ≤ R := CFC.sqrt_nonneg S_t
      have hRR : R * R = S_t := CFC.sqrt_mul_sqrt_self S_t hSt0
      have hRsa0 : IsSelfAdjoint R :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hR0).isSelfAdjoint
      have hRsa : R.adjoint = R := hRsa0
      have hRnorm : ‖R‖ ^ 2 ≤ ‖S_t‖ := by
        have hsq := CStarRing.norm_star_mul_self (x := R)
        rw [hRsa0.star_eq, hRR] at hsq
        nlinarith [norm_nonneg R]
      have hin : RCLike.re ⟪S_t x, x⟫_ℂ = ‖R x‖ ^ 2 := by
        have h2 : ⟪S_t x, x⟫_ℂ = (‖R x‖ ^ 2 : ℂ) := by
          calc
            ⟪S_t x, x⟫_ℂ = ⟪R (R x), x⟫_ℂ := by rw [← hRR]; rfl
            _ = ⟪R.adjoint (R x), x⟫_ℂ := by rw [hRsa]
            _ = ⟪R x, R x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left R x (R x)
            _ = (‖R x‖ ^ 2 : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; rfl
        rw [h2, ← Complex.ofReal_pow]
        exact Complex.ofReal_re _
      calc
        ‖S_t x‖ ^ 2 = ‖R (R x)‖ ^ 2 := by rw [← hRR]; rfl
        _ ≤ (‖R‖ * ‖R x‖) ^ 2 := by gcongr; exact R.le_opNorm (R x)
        _ = ‖R‖ ^ 2 * ‖R x‖ ^ 2 := by ring
        _ ≤ ‖S_t‖ * RCLike.re ⟪S_t x, x⟫_ℂ := by rw [hin]; gcongr
    have hSt_apply : ∑ n ∈ t, E n x = S_t x := by
      simp [S_t, sum_apply]
    rw [hSt_apply]
    have hre0 : 0 ≤ RCLike.re ⟪S_t x, x⟫_ℂ :=
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hSt0).re_inner_nonneg_left x
    have hsq_lt : ‖S_t x‖ ^ 2 < (ε / 2) ^ 2 := by
      calc
        ‖S_t x‖ ^ 2 ≤ ‖S_t‖ * RCLike.re ⟪S_t x, x⟫_ℂ := hsq_bound
        _ ≤ 1 * RCLike.re ⟪S_t x, x⟫_ℂ := by gcongr
        _ = RCLike.re ⟪S_t x, x⟫_ℂ := one_mul _
        _ ≤ g M - g N₀ := hinner_le
        _ < (ε / 2) ^ 2 := hg_diff
    nlinarith [norm_nonneg (S_t x), half_pos hε]
  refine ⟨Finset.range N₀, fun s hs t ht ↦ ?_⟩
  calc
    dist (∑ n ∈ s, E n x) (∑ n ∈ t, E n x) ≤
        dist (∑ n ∈ s, E n x) (∑ n ∈ Finset.range N₀, E n x) +
          dist (∑ n ∈ Finset.range N₀, E n x) (∑ n ∈ t, E n x) := dist_triangle _ _ _
    _ = dist (∑ n ∈ s, E n x) (∑ n ∈ Finset.range N₀, E n x) +
          dist (∑ n ∈ t, E n x) (∑ n ∈ Finset.range N₀, E n x) := by
        rw [dist_comm (∑ n ∈ Finset.range N₀, E n x) (∑ n ∈ t, E n x)]
    _ < ε / 2 + ε / 2 := add_lt_add (htail s hs) (htail t ht)
    _ = ε := add_halves ε

end DiscretePOVM

section ResidualRecursion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The sequence of remainder operators `(R_n)_{n ≥ 0}` defined recursively from driving
contractions `(A_n)_{n ≥ 0}` by `R_0 = 1` and `R_{n+1} = R_n^{1/2} (1 - A_n) R_n^{1/2}`. -/
@[expose] def residualSeq (A : ℕ → (H →L[ℂ] H)) : ℕ → (H →L[ℂ] H)
  | 0 => 1
  | n + 1 => CFC.sqrt (residualSeq A n) * (1 - A n) * CFC.sqrt (residualSeq A n)

@[simp]
theorem residualSeq_zero (A : ℕ → (H →L[ℂ] H)) : residualSeq A 0 = 1 :=
  rfl

@[simp]
theorem residualSeq_succ (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    residualSeq A (n + 1) =
      CFC.sqrt (residualSeq A n) * (1 - A n) * CFC.sqrt (residualSeq A n) :=
  rfl

/-- The sequence of extracted effects `T_n = R_n^{1/2} A_n R_n^{1/2}` (`n ≥ 0`). -/
@[expose] def extractedSeq (A : ℕ → (H →L[ℂ] H)) (n : ℕ) : H →L[ℂ] H :=
  CFC.sqrt (residualSeq A n) * A n * CFC.sqrt (residualSeq A n)

theorem extractedSeq_def (A : ℕ → (H →L[ℂ] H)) (n : ℕ) :
    extractedSeq A n = CFC.sqrt (residualSeq A n) * A n * CFC.sqrt (residualSeq A n) :=
  rfl

theorem isPositiveContraction_residualSeq {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (n : ℕ) :
    IsPositiveContraction (residualSeq A n) := by
  induction n with
  | zero => exact isPositiveContraction_one
  | succ n ih => exact ih.conj_sqrt (hA n).one_sub

theorem isPositiveContraction_extractedSeq {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (n : ℕ) :
    IsPositiveContraction (extractedSeq A n) :=
  (isPositiveContraction_residualSeq hA n).conj_sqrt (hA n)

theorem residualSeq_succ_eq_sub {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (n : ℕ) :
    residualSeq A (n + 1) = residualSeq A n - extractedSeq A n := by
  have hRn := isPositiveContraction_residualSeq hA n
  rw [residualSeq_succ, extractedSeq_def]
  calc
    CFC.sqrt (residualSeq A n) * (1 - A n) * CFC.sqrt (residualSeq A n) =
        CFC.sqrt (residualSeq A n) * 1 * CFC.sqrt (residualSeq A n) -
          CFC.sqrt (residualSeq A n) * A n * CFC.sqrt (residualSeq A n) := by noncomm_ring
    _ = residualSeq A n - CFC.sqrt (residualSeq A n) * A n * CFC.sqrt (residualSeq A n) := by
      rw [mul_one, CFC.sqrt_mul_sqrt_self _ hRn.1]

theorem sum_extractedSeq_add_residualSeq {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (N : ℕ) :
    (∑ n ∈ Finset.range N, extractedSeq A n) + residualSeq A N = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, residualSeq_succ_eq_sub hA N]
    calc
      ((∑ n ∈ Finset.range N, extractedSeq A n) + extractedSeq A N) +
          (residualSeq A N - extractedSeq A N) =
          (∑ n ∈ Finset.range N, extractedSeq A n) + residualSeq A N := by abel
      _ = 1 := ih

theorem antitone_residualSeq {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) :
    Antitone (residualSeq A) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [residualSeq_succ_eq_sub hA n]
  exact sub_le_self _ (isPositiveContraction_extractedSeq hA n).1

/-- Strong operator limit `R_∞` of the decreasing remainder sequence `(R_n)_{n ≥ 0}`. -/
def residualLimit (A : ℕ → (H →L[ℂ] H)) (hA : ∀ n : ℕ, IsPositiveContraction (A n)) :
    H →L[ℂ] H :=
  Classical.choose (ContinuousLinearMap.tendsto_of_antitone_isPositive (antitone_residualSeq hA)
    fun n ↦ (isPositiveContraction_residualSeq hA n).1)

theorem residualLimit_nonneg {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) :
    0 ≤ residualLimit A hA :=
  (Classical.choose_spec
    (ContinuousLinearMap.tendsto_of_antitone_isPositive (antitone_residualSeq hA)
      fun n ↦ (isPositiveContraction_residualSeq hA n).1)).1

theorem residualLimit_le_residualSeq {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (n : ℕ) :
    residualLimit A hA ≤ residualSeq A n :=
  (Classical.choose_spec
    (ContinuousLinearMap.tendsto_of_antitone_isPositive (antitone_residualSeq hA)
      fun n ↦ (isPositiveContraction_residualSeq hA n).1)).2.1 n

theorem residualLimit_le_one {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) :
    residualLimit A hA ≤ 1 :=
  (residualLimit_le_residualSeq hA 0).trans (by simp)

theorem tendsto_residualSeq_residualLimit {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (x : H) :
    Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 (residualLimit A hA x)) :=
  (Classical.choose_spec
    (ContinuousLinearMap.tendsto_of_antitone_isPositive (antitone_residualSeq hA)
      fun n ↦ (isPositiveContraction_residualSeq hA n).1)).2.2 x

theorem hasSum_extractedSeq_sub_residualLimit {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (x : H) :
    HasSum (fun n : ℕ ↦ extractedSeq A n x) (x - residualLimit A hA x) := by
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, extractedSeq A n ≤ 1 := fun N ↦ by
    have h1 := sum_extractedSeq_add_residualSeq hA N
    have hRN0 : 0 ≤ residualSeq A N := (isPositiveContraction_residualSeq hA N).1
    calc
      ∑ n ∈ Finset.range N, extractedSeq A n ≤
          (∑ n ∈ Finset.range N, extractedSeq A n) + residualSeq A N := le_add_of_nonneg_right hRN0
      _ = 1 := h1
  have hsumm : Summable (fun n : ℕ ↦ extractedSeq A n x) :=
    summable_apply_of_sum_le_one (fun n ↦ (isPositiveContraction_extractedSeq hA n).1) hsum_le x
  have h1 := hsumm.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, extractedSeq A n x) atTop
      (𝓝 (x - residualLimit A hA x)) := by
    have heq : (fun N : ℕ ↦ ∑ n ∈ Finset.range N, extractedSeq A n x) =
        fun N ↦ x - residualSeq A N x := by
      ext N
      have hN := congrArg (fun f : H →L[ℂ] H ↦ f x) (sum_extractedSeq_add_residualSeq hA N)
      simp only [add_apply, sum_apply, one_apply_eq_self] at hN
      exact eq_sub_of_add_eq hN
    rw [heq]
    simpa using tendsto_const_nhds.sub (tendsto_residualSeq_residualLimit hA x)
  have heq_lim : ∑' n : ℕ, extractedSeq A n x = x - residualLimit A hA x :=
    tendsto_nhds_unique h1 h2
  simpa [heq_lim] using hsumm.hasSum

theorem hasSum_extractedSeq_iff_tendsto_zero {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) :
    (∀ x : H, HasSum (fun n : ℕ ↦ extractedSeq A n x) x) ↔
      ∀ x : H, Tendsto (fun n : ℕ ↦ residualSeq A n x) atTop (𝓝 0) := by
  constructor
  · intro hsum x
    have h1 := (hsum x).unique (hasSum_extractedSeq_sub_residualLimit hA x)
    have hR0 : residualLimit A hA x = 0 := by
      have : x - residualLimit A hA x = x := h1.symm
      exact sub_eq_self.mp this
    simpa [hR0] using tendsto_residualSeq_residualLimit hA x
  · intro htend x
    have hR0 : residualLimit A hA x = 0 :=
      tendsto_nhds_unique (tendsto_residualSeq_residualLimit hA x) (htend x)
    simpa [hR0] using hasSum_extractedSeq_sub_residualLimit hA x

end ResidualRecursion

section ResidualTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite residual recursion starting from an initial positive contraction `R₀` and a sequence
`B : ℕ → (H →L[ℂ] H)`. -/
@[expose] def finiteResidual (R₀ : H →L[ℂ] H) (B : ℕ → (H →L[ℂ] H)) : ℕ → (H →L[ℂ] H)
  | 0 => R₀
  | k + 1 => CFC.sqrt (finiteResidual R₀ B k) * (1 - B k) * CFC.sqrt (finiteResidual R₀ B k)

@[simp]
theorem finiteResidual_zero (R₀ : H →L[ℂ] H) (B : ℕ → (H →L[ℂ] H)) :
    finiteResidual R₀ B 0 = R₀ :=
  rfl

@[simp]
theorem finiteResidual_succ (R₀ : H →L[ℂ] H) (B : ℕ → (H →L[ℂ] H)) (k : ℕ) :
    finiteResidual R₀ B (k + 1) =
      CFC.sqrt (finiteResidual R₀ B k) * (1 - B k) * CFC.sqrt (finiteResidual R₀ B k) :=
  rfl

/-- Finite extracted effect
`finiteExtracted R₀ B k = (finiteResidual R₀ B k)^{1/2} B_k (finiteResidual R₀ B k)^{1/2}`. -/
@[expose] def finiteExtracted (R₀ : H →L[ℂ] H) (B : ℕ → (H →L[ℂ] H)) (k : ℕ) : H →L[ℂ] H :=
  CFC.sqrt (finiteResidual R₀ B k) * B k * CFC.sqrt (finiteResidual R₀ B k)

theorem finiteExtracted_def (R₀ : H →L[ℂ] H) (B : ℕ → (H →L[ℂ] H)) (k : ℕ) :
    finiteExtracted R₀ B k =
      CFC.sqrt (finiteResidual R₀ B k) * B k * CFC.sqrt (finiteResidual R₀ B k) :=
  rfl

theorem isPositiveContraction_finiteResidual {R₀ : H →L[ℂ] H} {B : ℕ → (H →L[ℂ] H)}
    (hR₀ : IsPositiveContraction R₀) (hB : ∀ k : ℕ, IsPositiveContraction (B k)) (k : ℕ) :
    IsPositiveContraction (finiteResidual R₀ B k) := by
  induction k with
  | zero => exact hR₀
  | succ k ih => exact ih.conj_sqrt (hB k).one_sub

theorem isPositiveContraction_finiteExtracted {R₀ : H →L[ℂ] H} {B : ℕ → (H →L[ℂ] H)}
    (hR₀ : IsPositiveContraction R₀) (hB : ∀ k : ℕ, IsPositiveContraction (B k)) (k : ℕ) :
    IsPositiveContraction (finiteExtracted R₀ B k) :=
  (isPositiveContraction_finiteResidual hR₀ hB k).conj_sqrt (hB k)

theorem finiteResidual_succ_eq_sub {R₀ : H →L[ℂ] H} {B : ℕ → (H →L[ℂ] H)}
    (hR₀ : IsPositiveContraction R₀) (hB : ∀ k : ℕ, IsPositiveContraction (B k)) (k : ℕ) :
    finiteResidual R₀ B (k + 1) = finiteResidual R₀ B k - finiteExtracted R₀ B k := by
  have hRk := isPositiveContraction_finiteResidual hR₀ hB k
  rw [finiteResidual_succ, finiteExtracted_def]
  calc
    CFC.sqrt (finiteResidual R₀ B k) * (1 - B k) * CFC.sqrt (finiteResidual R₀ B k) =
        CFC.sqrt (finiteResidual R₀ B k) * 1 * CFC.sqrt (finiteResidual R₀ B k) -
          CFC.sqrt (finiteResidual R₀ B k) * B k * CFC.sqrt (finiteResidual R₀ B k) := by
      noncomm_ring
    _ = finiteResidual R₀ B k - finiteExtracted R₀ B k := by
      rw [mul_one, CFC.sqrt_mul_sqrt_self _ hRk.1, finiteExtracted_def]

theorem sum_finiteExtracted_add_finiteResidual {R₀ : H →L[ℂ] H} {B : ℕ → (H →L[ℂ] H)}
    (hR₀ : IsPositiveContraction R₀) (hB : ∀ k : ℕ, IsPositiveContraction (B k)) (r : ℕ) :
    (∑ k ∈ Finset.range r, finiteExtracted R₀ B k) + finiteResidual R₀ B r = R₀ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, finiteResidual_succ_eq_sub hR₀ hB r]
    calc
      ((∑ k ∈ Finset.range r, finiteExtracted R₀ B k) + finiteExtracted R₀ B r) +
          (finiteResidual R₀ B r - finiteExtracted R₀ B r) =
          (∑ k ∈ Finset.range r, finiteExtracted R₀ B k) + finiteResidual R₀ B r := by abel
      _ = R₀ := ih

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem hasSum_sum_elim {α β : Type*} {g : α → H} {h : β → H} {a b : H}
    (hg : HasSum g a) (hh : HasSum h b) :
    HasSum (Sum.elim g h) (a + b) := by
  have hg' : HasSum (Sum.elim g (fun _ : β ↦ (0 : H))) a := by
    refine (Function.Injective.hasSum_iff (β := α ⊕ β) Sum.inl_injective ?_).mp hg
    rintro (i | j) hne
    · exact (hne ⟨i, rfl⟩).elim
    · rfl
  have hh' : HasSum (Sum.elim (fun _ : α ↦ (0 : H)) h) b := by
    refine (Function.Injective.hasSum_iff (β := α ⊕ β) Sum.inr_injective ?_).mp hh
    rintro (i | j) hne
    · rfl
    · exact (hne ⟨j, rfl⟩).elim
  have hsum := hg'.add hh'
  have heq : (fun idx : α ⊕ β ↦
      Sum.elim g (fun _ : β ↦ (0 : H)) idx + Sum.elim (fun _ : α ↦ (0 : H)) h idx) =
      Sum.elim g h := by
    ext (i | j) <;> simp
  rwa [heq] at hsum

omit [CompleteSpace H] in
private theorem hasSum_sum_elim_apply {α β : Type*}
    {G : α → (H →L[ℂ] H)} {G' : β → (H →L[ℂ] H)} {x a b : H}
    (hG : HasSum (fun i ↦ G i x) a) (hG' : HasSum (fun j ↦ G' j x) b) :
    HasSum (fun idx : α ⊕ β ↦ Sum.elim G G' idx x) (a + b) := by
  have hsum := hasSum_sum_elim hG hG'
  have heq : Sum.elim (fun i ↦ G i x) (fun j ↦ G' j x) =
      fun idx : α ⊕ β ↦ Sum.elim G G' idx x := by
    ext (i | j) <;> rfl
  rwa [heq] at hsum

/-- One application of the residual transform `Ψ` to an ordered POVM `A` indexed by `ℕ`,
producing `Ψ(A) = (T_0, T_1, …, R_∞)` indexed by `ℕ ⊕ Fin 1`. -/
@[expose] def residualTransform (A : DiscretePOVM ℕ H) : DiscretePOVM (ℕ ⊕ Fin 1) H where
  effects := Sum.elim (extractedSeq A.effects)
    (fun _ ↦ residualLimit A.effects A.isPositiveContraction)
  nonneg := by
    rintro (n | _)
    · exact (isPositiveContraction_extractedSeq A.isPositiveContraction n).1
    · exact residualLimit_nonneg A.isPositiveContraction
  hasSum_id x := by
    have hleft := hasSum_extractedSeq_sub_residualLimit A.isPositiveContraction x
    have hright : HasSum (fun _ : Fin 1 ↦ residualLimit A.effects A.isPositiveContraction x)
        (residualLimit A.effects A.isPositiveContraction x) := by
      simp
    have hsum := hasSum_sum_elim_apply hleft hright
    rwa [sub_add_cancel] at hsum

@[simp]
theorem residualTransform_effects_inl (A : DiscretePOVM ℕ H) (n : ℕ) :
    (residualTransform A).effects (Sum.inl n) = extractedSeq A.effects n :=
  rfl

@[simp]
theorem residualTransform_effects_inr (A : DiscretePOVM ℕ H) (i : Fin 1) :
    (residualTransform A).effects (Sum.inr i) =
      residualLimit A.effects A.isPositiveContraction :=
  rfl

/-- One application of the residual transform `Ψ` to an ordered POVM of order type `ω + r`
(`ℕ ⊕ Fin r`), processing the countable block `ℕ` first, then the `r` terminal coordinates
sequentially, and appending the final remainder at `Sum.inr (Fin.last r)`. -/
@[expose] def residualTransformOmegaFin {r : ℕ} (A : DiscretePOVM (ℕ ⊕ Fin r) H) :
    DiscretePOVM (ℕ ⊕ Fin (r + 1)) H where
  effects := fun idx ↦ match idx with
    | Sum.inl n => extractedSeq (fun k ↦ A.effects (Sum.inl k)) n
    | Sum.inr j =>
      if hj : j.1 < r then
        finiteExtracted
          (residualLimit (fun k ↦ A.effects (Sum.inl k))
            fun k ↦ A.isPositiveContraction (Sum.inl k))
          (fun k ↦ if hk : k < r then A.effects (Sum.inr ⟨k, hk⟩) else 0) j.1
      else
        finiteResidual
          (residualLimit (fun k ↦ A.effects (Sum.inl k))
            fun k ↦ A.isPositiveContraction (Sum.inl k))
          (fun k ↦ if hk : k < r then A.effects (Sum.inr ⟨k, hk⟩) else 0) r
  nonneg := by
    let A_inl : ℕ → (H →L[ℂ] H) := fun k ↦ A.effects (Sum.inl k)
    let hA_inl : ∀ k, IsPositiveContraction (A_inl k) := fun k ↦ A.isPositiveContraction (Sum.inl k)
    let R_omega : H →L[ℂ] H := residualLimit A_inl hA_inl
    let B_ext : ℕ → (H →L[ℂ] H) := fun k ↦ if hk : k < r then A.effects (Sum.inr ⟨k, hk⟩) else 0
    have hR_omega : IsPositiveContraction R_omega :=
      ⟨residualLimit_nonneg hA_inl, residualLimit_le_one hA_inl⟩
    have hB_ext : ∀ k, IsPositiveContraction (B_ext k) := fun k ↦ by
      dsimp [B_ext]
      split_ifs with hk
      · exact A.isPositiveContraction (Sum.inr ⟨k, hk⟩)
      · exact isPositiveContraction_zero
    rintro (n | j)
    · exact (isPositiveContraction_extractedSeq hA_inl n).1
    · dsimp only
      split_ifs with hj
      · exact (isPositiveContraction_finiteExtracted hR_omega hB_ext j.1).1
      · exact (isPositiveContraction_finiteResidual hR_omega hB_ext r).1
  hasSum_id := fun x ↦ by
    let A_inl : ℕ → (H →L[ℂ] H) := fun k ↦ A.effects (Sum.inl k)
    let hA_inl : ∀ k, IsPositiveContraction (A_inl k) := fun k ↦ A.isPositiveContraction (Sum.inl k)
    let R_omega : H →L[ℂ] H := residualLimit A_inl hA_inl
    let B_ext : ℕ → (H →L[ℂ] H) := fun k ↦ if hk : k < r then A.effects (Sum.inr ⟨k, hk⟩) else 0
    have hR_omega : IsPositiveContraction R_omega :=
      ⟨residualLimit_nonneg hA_inl, residualLimit_le_one hA_inl⟩
    have hB_ext : ∀ k, IsPositiveContraction (B_ext k) := fun k ↦ by
      dsimp [B_ext]
      split_ifs with hk
      · exact A.isPositiveContraction (Sum.inr ⟨k, hk⟩)
      · exact isPositiveContraction_zero
    have hleft := hasSum_extractedSeq_sub_residualLimit hA_inl x
    have hfin : ∑ j : Fin (r + 1),
        (if hj : j.1 < r then finiteExtracted R_omega B_ext j.1
          else finiteResidual R_omega B_ext r) = R_omega := by
      rw [Fin.sum_univ_castSucc]
      have hleft_sum : ∑ i : Fin r,
          (if hj : (Fin.castSucc i).1 < r then finiteExtracted R_omega B_ext (Fin.castSucc i).1
            else finiteResidual R_omega B_ext r) =
          ∑ k ∈ Finset.range r, finiteExtracted R_omega B_ext k := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.2]
      have hright_term :
          (if hj : (Fin.last r).1 < r then finiteExtracted R_omega B_ext (Fin.last r).1
            else finiteResidual R_omega B_ext r) = finiteResidual R_omega B_ext r := by
        simp
      rw [hleft_sum, hright_term]
      exact sum_finiteExtracted_add_finiteResidual hR_omega hB_ext r
    have hfin_x : ∑ j : Fin (r + 1),
        (if hj : j.1 < r then finiteExtracted R_omega B_ext j.1
          else finiteResidual R_omega B_ext r) x = R_omega x := by
      have := congrArg (fun f : H →L[ℂ] H ↦ f x) hfin
      simpa [sum_apply] using this
    have hhas_fin : HasSum (fun j : Fin (r + 1) ↦
        (if hj : j.1 < r then finiteExtracted R_omega B_ext j.1
          else finiteResidual R_omega B_ext r) x) (R_omega x) := by
      have h0 := hasSum_fintype (fun j : Fin (r + 1) ↦
        (if hj : j.1 < r then finiteExtracted R_omega B_ext j.1
          else finiteResidual R_omega B_ext r) x)
      rwa [hfin_x] at h0
    have hsum := hasSum_sum_elim hleft hhas_fin
    rw [sub_add_cancel] at hsum
    have heq : Sum.elim (fun n ↦ extractedSeq A_inl n x)
          (fun j : Fin (r + 1) ↦
            (if hj : j.1 < r then finiteExtracted R_omega B_ext j.1
              else finiteResidual R_omega B_ext r) x) =
        fun idx : ℕ ⊕ Fin (r + 1) ↦ (match idx with
          | Sum.inl n => extractedSeq A_inl n
          | Sum.inr j =>
            if hj : j.1 < r then finiteExtracted R_omega B_ext j.1
            else finiteResidual R_omega B_ext r) x := by
      ext (n | j) <;> rfl
    rwa [heq] at hsum

@[simp]
theorem residualTransformOmegaFin_effects_inl {r : ℕ} (A : DiscretePOVM (ℕ ⊕ Fin r) H) (n : ℕ) :
    (residualTransformOmegaFin A).effects (Sum.inl n) =
      extractedSeq (fun k ↦ A.effects (Sum.inl k)) n :=
  rfl

@[simp]
theorem residualTransformOmegaFin_effects_inr_castSucc {r : ℕ} (A : DiscretePOVM (ℕ ⊕ Fin r) H)
    (i : Fin r) :
    (residualTransformOmegaFin A).effects (Sum.inr (Fin.castSucc i)) =
      finiteExtracted
        (residualLimit (fun k ↦ A.effects (Sum.inl k))
          fun k ↦ A.isPositiveContraction (Sum.inl k))
        (fun k ↦ if hk : k < r then A.effects (Sum.inr ⟨k, hk⟩) else 0) i.1 := by
  simp [residualTransformOmegaFin, i.2]

@[simp]
theorem residualTransformOmegaFin_effects_inr_last {r : ℕ} (A : DiscretePOVM (ℕ ⊕ Fin r) H) :
    (residualTransformOmegaFin A).effects (Sum.inr (Fin.last r)) =
      finiteResidual
        (residualLimit (fun k ↦ A.effects (Sum.inl k))
          fun k ↦ A.isPositiveContraction (Sum.inl k))
        (fun k ↦ if hk : k < r then A.effects (Sum.inr ⟨k, hk⟩) else 0) r := by
  simp [residualTransformOmegaFin]

/-- The `m`-th iterate `A^{(m)}` of the residual transform `Ψ` starting from `A^{(0)} = A`,
producing an ordered POVM indexed by `ℕ ⊕ Fin m`. -/
@[expose] def iteratedResidualTransform (A : DiscretePOVM ℕ H) :
    (m : ℕ) → DiscretePOVM (ℕ ⊕ Fin m) H
  | 0 =>
    { effects := Sum.elim A.effects Fin.elim0
      nonneg := by
        rintro (n | i)
        · exact A.nonneg n
        · exact Fin.elim0 i
      hasSum_id := fun x ↦ by
        have hright : HasSum (fun i : Fin 0 ↦ (Fin.elim0 i : H →L[ℂ] H) x) 0 := by
          simp
        have hsum := hasSum_sum_elim_apply (A.hasSum_id x) hright
        rwa [add_zero] at hsum }
  | m + 1 => residualTransformOmegaFin (iteratedResidualTransform A m)

@[simp]
theorem iteratedResidualTransform_zero_inl (A : DiscretePOVM ℕ H) (n : ℕ) :
    (iteratedResidualTransform A 0).effects (Sum.inl n) = A.effects n :=
  rfl

@[simp]
theorem iteratedResidualTransform_succ_inl (A : DiscretePOVM ℕ H) (m n : ℕ) :
    (iteratedResidualTransform A (m + 1)).effects (Sum.inl n) =
      extractedSeq (fun k ↦ (iteratedResidualTransform A m).effects (Sum.inl k)) n :=
  rfl

/-- The `m`-th iterate `Ψ^m(B)` of the residual transform starting from an ordered POVM `B` of
order type `ω + r` (`ℕ ⊕ Fin r`), producing an ordered POVM indexed by `ℕ ⊕ Fin (r + m)`. -/
@[expose] def iteratedResidualTransformFromOmegaFin {r : ℕ} (B : DiscretePOVM (ℕ ⊕ Fin r) H) :
    (m : ℕ) → DiscretePOVM (ℕ ⊕ Fin (r + m)) H
  | 0 => B
  | m + 1 => residualTransformOmegaFin (iteratedResidualTransformFromOmegaFin B m)

@[simp]
theorem iteratedResidualTransformFromOmegaFin_zero {r : ℕ} (B : DiscretePOVM (ℕ ⊕ Fin r) H) :
    iteratedResidualTransformFromOmegaFin B 0 = B :=
  rfl

@[simp]
theorem iteratedResidualTransformFromOmegaFin_succ {r : ℕ} (B : DiscretePOVM (ℕ ⊕ Fin r) H)
    (m : ℕ) :
    iteratedResidualTransformFromOmegaFin B (m + 1) =
      residualTransformOmegaFin (iteratedResidualTransformFromOmegaFin B m) :=
  rfl

end ResidualTransform

section CollapseMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The ordered kernel subspace `F_k = ⨅ j < k, (A j).ker` before coordinate `k` (0-indexed). -/
@[expose] def orderedKernelSubspace (A : ℕ → (H →L[ℂ] H)) (k : ℕ) : Submodule ℂ H :=
  ⨅ j < k, (A j).ker

@[simp]
theorem orderedKernelSubspace_zero (A : ℕ → (H →L[ℂ] H)) :
    orderedKernelSubspace A 0 = ⊤ := by
  simp [orderedKernelSubspace]

theorem mem_orderedKernelSubspace_iff (A : ℕ → (H →L[ℂ] H)) (k : ℕ) (x : H) :
    x ∈ orderedKernelSubspace A k ↔ ∀ j < k, A j x = 0 := by
  simp [orderedKernelSubspace]

theorem orderedKernelSubspace_succ (A : ℕ → (H →L[ℂ] H)) (k : ℕ) :
    orderedKernelSubspace A (k + 1) = orderedKernelSubspace A k ⊓ (A k).ker := by
  ext x
  simp only [mem_orderedKernelSubspace_iff, Submodule.mem_inf]
  change (∀ j < k + 1, A j x = 0) ↔ (∀ j < k, A j x = 0) ∧ A k x = 0
  constructor
  · intro h
    exact ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact h1 j hlt
    · exact h2

theorem antitone_orderedKernelSubspace (A : ℕ → (H →L[ℂ] H)) :
    Antitone (orderedKernelSubspace A) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [orderedKernelSubspace_succ]
  exact inf_le_left

theorem isClosed_orderedKernelSubspace (A : ℕ → (H →L[ℂ] H)) (k : ℕ) :
    IsClosed (orderedKernelSubspace A k : Set H) := by
  have hcoe : (orderedKernelSubspace A k : Set H) =
      ⋂ j : ℕ, ⋂ (_ : j < k), ((A j).ker : Set H) := by
    ext x
    simp [orderedKernelSubspace]
  rw [hcoe]
  exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ (A j).isClosed_ker

instance instCompleteSpaceOrderedKernelSubspace
    [CompleteSpace H] (A : ℕ → (H →L[ℂ] H)) (k : ℕ) :
    CompleteSpace (orderedKernelSubspace A k) :=
  (isClosed_orderedKernelSubspace A k).completeSpace_coe

variable [CompleteSpace H]

/-- Orthogonal projection `P_k` onto `F_k = ⨅ j < k, ker (A j)`. -/
@[expose] def orderedKernelProj (A : ℕ → (H →L[ℂ] H)) (k : ℕ) : H →L[ℂ] H :=
  (orderedKernelSubspace A k).starProjection

theorem orderedKernelProj_def (A : ℕ → (H →L[ℂ] H)) (k : ℕ) :
    orderedKernelProj A k = (orderedKernelSubspace A k).starProjection :=
  rfl

@[simp]
theorem orderedKernelProj_zero (A : ℕ → (H →L[ℂ] H)) :
    orderedKernelProj A 0 = 1 := by
  simp only [orderedKernelProj, orderedKernelSubspace_zero]
  exact Submodule.starProjection_top

theorem isStarProjection_orderedKernelProj (A : ℕ → (H →L[ℂ] H)) (k : ℕ) :
    IsStarProjection (orderedKernelProj A k) :=
  ⟨(orderedKernelSubspace A k).isIdempotentElem_starProjection, isSelfAdjoint_starProjection _⟩

theorem orderedKernelProj_comp_of_le (A : ℕ → (H →L[ℂ] H)) {i j : ℕ} (hij : i ≤ j) :
    orderedKernelProj A i * orderedKernelProj A j = orderedKernelProj A j := by
  ext x
  have hsub : orderedKernelSubspace A j ≤ orderedKernelSubspace A i :=
    antitone_orderedKernelSubspace A hij
  have hmem : (orderedKernelSubspace A j).starProjection x ∈ orderedKernelSubspace A i :=
    hsub (Submodule.starProjection_apply_mem _ x)
  exact Submodule.starProjection_eq_self_iff.mpr hmem

theorem orderedKernelProj_comp_of_ge (A : ℕ → (H →L[ℂ] H)) {i j : ℕ} (hij : i ≤ j) :
    orderedKernelProj A j * orderedKernelProj A i = orderedKernelProj A j := by
  have h := congrArg star (orderedKernelProj_comp_of_le A hij)
  rwa [star_mul, (isStarProjection_orderedKernelProj A i).isSelfAdjoint,
    (isStarProjection_orderedKernelProj A j).isSelfAdjoint] at h

/-- The `k`-th surviving collapsed effect `B_k = P_k A_k P_k`. -/
@[expose] def collapsedEffect (A : ℕ → (H →L[ℂ] H)) (k : ℕ) : H →L[ℂ] H :=
  orderedKernelProj A k * A k * orderedKernelProj A k

theorem collapsedEffect_def (A : ℕ → (H →L[ℂ] H)) (k : ℕ) :
    collapsedEffect A k = orderedKernelProj A k * A k * orderedKernelProj A k :=
  rfl

@[simp]
theorem collapsedEffect_zero (A : ℕ → (H →L[ℂ] H)) :
    collapsedEffect A 0 = A 0 := by
  simp [collapsedEffect_def]

theorem isPositiveContraction_collapsedEffect {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (k : ℕ) :
    IsPositiveContraction (collapsedEffect A k) := by
  have hPk := isStarProjection_orderedKernelProj A k
  have hP0 := IsPositiveContraction.of_isStarProjection (H := H) hPk
  have hPk_sqrt : CFC.sqrt (orderedKernelProj A k) = orderedKernelProj A k :=
    (CFC.sqrt_eq_iff (orderedKernelProj A k) (orderedKernelProj A k) hP0.1 hP0.1).mpr
      hPk.isIdempotentElem
  have heq : collapsedEffect A k =
      CFC.sqrt (orderedKernelProj A k) * A k * CFC.sqrt (orderedKernelProj A k) := by
    rw [hPk_sqrt, collapsedEffect_def]
  rw [heq]
  exact hP0.conj_sqrt (hA k)

theorem collapsedEffect_comp_eq_zero_of_lt {A : ℕ → (H →L[ℂ] H)} {i j : ℕ} (hij : i < j) :
    collapsedEffect A i * collapsedEffect A j = 0 := by
  ext x
  have hAi0 : A i (collapsedEffect A j x) = 0 :=
    (mem_orderedKernelSubspace_iff A j _).mp (Submodule.starProjection_apply_mem _ _) i hij
  change orderedKernelProj A i (A i (orderedKernelProj A i (collapsedEffect A j x))) = 0
  have hPi_abs : orderedKernelProj A i (collapsedEffect A j x) = collapsedEffect A j x := by
    have hcomp := orderedKernelProj_comp_of_le A (le_of_lt hij)
    calc
      orderedKernelProj A i (collapsedEffect A j x) =
          ((orderedKernelProj A i * orderedKernelProj A j) *
            (A j * orderedKernelProj A j)) x := by
        simp [collapsedEffect_def, mul_assoc]
      _ = (orderedKernelProj A j * (A j * orderedKernelProj A j)) x := by rw [hcomp]
      _ = collapsedEffect A j x := by simp [collapsedEffect_def, mul_assoc]
  rw [hPi_abs, hAi0, map_zero]

theorem collapsedEffect_comp_eq_zero_of_ne {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) {i j : ℕ} (hij : i ≠ j) :
    collapsedEffect A i * collapsedEffect A j = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact collapsedEffect_comp_eq_zero_of_lt hlt
  · exact (hij rfl).elim
  · have h := congrArg star (collapsedEffect_comp_eq_zero_of_lt (A := A) hgt)
    have hsi := (isPositiveContraction_collapsedEffect hA i).isSelfAdjoint
    have hsj := (isPositiveContraction_collapsedEffect hA j).isSelfAdjoint
    rwa [star_mul, hsi, hsj, star_zero] at h

theorem sum_collapsedEffect_le_one {A : ℕ → (H →L[ℂ] H)}
    (hA : ∀ n : ℕ, IsPositiveContraction (A n)) (N : ℕ) :
    ∑ k ∈ Finset.range N, collapsedEffect A k ≤ 1 := by
  have horth : ∀ i j, i ≠ j → collapsedEffect A i * collapsedEffect A j = 0 :=
    fun i j hij ↦ collapsedEffect_comp_eq_zero_of_ne hA hij
  have hle_S : ∑ k ∈ Finset.range N, collapsedEffect A k ≤
      ∑ k ∈ Finset.range N, (collapsedEffect A k).supportProjection := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hBk := isPositiveContraction_collapsedEffect hA k
    exact ContinuousLinearMap.le_supportProjection_of_isPositive_of_norm_le_one
      hBk.1 hBk.norm_le_one
  have hS_orth : ∀ i j, i ≠ j →
      (collapsedEffect A i).supportProjection * (collapsedEffect A j).supportProjection = 0 := by
    intro i j hij
    exact (ContinuousLinearMap.supportProjection_comp_eq_zero_iff
      (isPositiveContraction_collapsedEffect hA i).isSelfAdjoint
      (isPositiveContraction_collapsedEffect hA j).isSelfAdjoint).mpr (horth i j hij)
  have hS_idem :
      IsIdempotentElem (∑ k ∈ Finset.range N, (collapsedEffect A k).supportProjection) := by
    rw [IsIdempotentElem, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (ContinuousLinearMap.isStarProjection_supportProjection _).isIdempotentElem
    · intro j _ hji; exact hS_orth i j hji.symm
    · intro hi'; exact (hi' hi).elim
  have hS_sa : IsSelfAdjoint (∑ k ∈ Finset.range N, (collapsedEffect A k).supportProjection) := by
    change star (∑ k ∈ Finset.range N, (collapsedEffect A k).supportProjection) =
      ∑ k ∈ Finset.range N, (collapsedEffect A k).supportProjection
    rw [star_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      (ContinuousLinearMap.isStarProjection_supportProjection _).isSelfAdjoint
  have hS_proj :
      IsStarProjection (∑ k ∈ Finset.range N, (collapsedEffect A k).supportProjection) :=
    ⟨hS_idem, hS_sa⟩
  have hS_le1 : ∑ k ∈ Finset.range N, (collapsedEffect A k).supportProjection ≤ 1 :=
    (IsPositiveContraction.of_isStarProjection (H := H) hS_proj).2
  exact hle_S.trans hS_le1

/-- The escape effect `B_esc = 1 - ∑_{k ≥ 0} B_k` of an ordered POVM `A`. -/
@[expose] def collapsedEscape (A : DiscretePOVM ℕ H) : H →L[ℂ] H :=
  1 - ContinuousLinearMap.strongLimitOfTendsto
    (fun N : ℕ ↦ ∑ k ∈ Finset.range N, collapsedEffect A.effects k)
    (fun x ↦ by
      have hsumm := summable_apply_of_sum_le_one
        (fun k ↦ (isPositiveContraction_collapsedEffect A.isPositiveContraction k).1)
        (sum_collapsedEffect_le_one A.isPositiveContraction) x
      refine ⟨∑' k : ℕ, collapsedEffect A.effects k x, ?_⟩
      simpa [sum_apply] using hsumm.hasSum.tendsto_sum_nat)

private theorem hasSum_collapsedEffect_sub_collapsedEscape (A : DiscretePOVM ℕ H) (x : H) :
    HasSum (fun k : ℕ ↦ collapsedEffect A.effects k x) (x - collapsedEscape A x) := by
  have hsumm := summable_apply_of_sum_le_one
    (fun k ↦ (isPositiveContraction_collapsedEffect A.isPositiveContraction k).1)
    (sum_collapsedEffect_le_one A.isPositiveContraction) x
  have hlim_eq : ContinuousLinearMap.strongLimitOfTendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, collapsedEffect A.effects k)
      (fun y ↦ by
        have hs := summable_apply_of_sum_le_one
          (fun k ↦ (isPositiveContraction_collapsedEffect A.isPositiveContraction k).1)
          (sum_collapsedEffect_le_one A.isPositiveContraction) y
        exact ⟨∑' k : ℕ, collapsedEffect A.effects k y,
          by simpa [sum_apply] using hs.hasSum.tendsto_sum_nat⟩) x =
      ∑' k : ℕ, collapsedEffect A.effects k x := by
    apply ContinuousLinearMap.strongLimitOfTendsto_apply_eq
    simpa [sum_apply] using hsumm.hasSum.tendsto_sum_nat
  have hesc : collapsedEscape A x = x - ∑' k : ℕ, collapsedEffect A.effects k x := by
    rw [collapsedEscape, sub_apply, one_apply_eq_self, hlim_eq]
  have htsum : ∑' k : ℕ, collapsedEffect A.effects k x = x - collapsedEscape A x := by
    rw [hesc, sub_sub_cancel]
  simpa [htsum] using hsumm.hasSum

theorem hasSum_collapsedEffect_add_collapsedEscape (A : DiscretePOVM ℕ H) (x : H) :
    HasSum (fun idx : ℕ ⊕ Fin 1 ↦
      Sum.elim (collapsedEffect A.effects) (fun _ ↦ collapsedEscape A) idx x) x := by
  have hleft := hasSum_collapsedEffect_sub_collapsedEscape A x
  have hright : HasSum (fun _ : Fin 1 ↦ collapsedEscape A x) (collapsedEscape A x) := by
    simp
  have hsum := hasSum_sum_elim_apply hleft hright
  rwa [sub_add_cancel] at hsum

theorem collapsedEscape_nonneg (A : DiscretePOVM ℕ H) : 0 ≤ collapsedEscape A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  have hsumm_op := hasSum_collapsedEffect_sub_collapsedEscape A
  have hsa : IsSelfAdjoint (collapsedEscape A) := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have h1 : Tendsto (fun N : ℕ ↦ ⟪(∑ k ∈ Finset.range N, collapsedEffect A.effects k) x, y⟫_ℂ)
        atTop (𝓝 ⟪x - collapsedEscape A x, y⟫_ℂ) :=
      ((continuous_id (X := H)).inner continuous_const).tendsto _ |>.comp
        (by simpa [sum_apply] using (hsumm_op x).tendsto_sum_nat)
    have h2 : Tendsto (fun N : ℕ ↦ ⟪x, (∑ k ∈ Finset.range N, collapsedEffect A.effects k) y⟫_ℂ)
        atTop (𝓝 ⟪x, y - collapsedEscape A y⟫_ℂ) :=
      (continuous_const.inner (continuous_id (X := H))).tendsto _ |>.comp
        (by simpa [sum_apply] using (hsumm_op y).tendsto_sum_nat)
    have heq : (fun N : ℕ ↦ ⟪(∑ k ∈ Finset.range N, collapsedEffect A.effects k) x, y⟫_ℂ) =
        fun N ↦ ⟪x, (∑ k ∈ Finset.range N, collapsedEffect A.effects k) y⟫_ℂ := by
      ext N
      have hSN : IsSelfAdjoint (∑ k ∈ Finset.range N, collapsedEffect A.effects k) := by
        change star (∑ k ∈ Finset.range N, collapsedEffect A.effects k) =
          ∑ k ∈ Finset.range N, collapsedEffect A.effects k
        rw [star_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (isPositiveContraction_collapsedEffect
          A.isPositiveContraction k).isSelfAdjoint
      calc
        ⟪(∑ k ∈ Finset.range N, collapsedEffect A.effects k) x, y⟫_ℂ =
            ⟪x, (∑ k ∈ Finset.range N, collapsedEffect A.effects k).adjoint y⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ x y).symm
        _ = ⟪x, (∑ k ∈ Finset.range N, collapsedEffect A.effects k) y⟫_ℂ := by
          rw [show (∑ k ∈ Finset.range N, collapsedEffect A.effects k).adjoint =
            ∑ k ∈ Finset.range N, collapsedEffect A.effects k from hSN]
    rw [heq] at h1
    have hdiff := tendsto_nhds_unique h1 h2
    rw [inner_sub_left, inner_sub_right] at hdiff
    have hinner : ⟪collapsedEscape A x, y⟫_ℂ = ⟪x, collapsedEscape A y⟫_ℂ :=
      sub_right_inj.mp hdiff
    have hinner' := congrArg (starRingEnd ℂ) hinner
    simp only [inner_conj_symm] at hinner'
    calc
      ⟪y, (star (collapsedEscape A)) x⟫_ℂ = ⟪collapsedEscape A y, x⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right (collapsedEscape A) y x
      _ = ⟪y, collapsedEscape A x⟫_ℂ := hinner'.symm
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa, fun x ↦ ?_⟩
  have h1 : Tendsto
      (fun N : ℕ ↦ RCLike.re ⟪(1 - ∑ k ∈ Finset.range N, collapsedEffect A.effects k) x, x⟫_ℂ)
      atTop (𝓝 (RCLike.re ⟪collapsedEscape A x, x⟫_ℂ)) := by
    have ht : Tendsto (fun N : ℕ ↦ (1 - ∑ k ∈ Finset.range N, collapsedEffect A.effects k) x)
        atTop (𝓝 (collapsedEscape A x)) := by
      have hsub : (fun N : ℕ ↦ (1 - ∑ k ∈ Finset.range N, collapsedEffect A.effects k) x) =
          fun N ↦ x - ∑ k ∈ Finset.range N, collapsedEffect A.effects k x := by
        ext N; simp [sum_apply]
      rw [hsub]
      have hlim : Tendsto (fun N : ℕ ↦ x - ∑ k ∈ Finset.range N, collapsedEffect A.effects k x)
          atTop (𝓝 (x - (x - collapsedEscape A x))) :=
        tendsto_const_nhds.sub (hsumm_op x).tendsto_sum_nat
      simpa using hlim
    exact (RCLike.continuous_re (K := ℂ)).tendsto _ |>.comp
      (((continuous_id (X := H)).inner continuous_const).tendsto _ |>.comp ht)
  have hre0 : 0 ≤ RCLike.re ⟪collapsedEscape A x, x⟫_ℂ :=
    ge_of_tendsto' (α := ℝ) h1 fun N ↦
      (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr
        (sum_collapsedEffect_le_one A.isPositiveContraction N))).re_inner_nonneg_left x
  have hsym : ⟪collapsedEscape A x, x⟫_ℂ = (RCLike.re ⟪collapsedEscape A x, x⟫_ℂ : ℂ) := by
    refine (RCLike.conj_eq_iff_re.mp ?_).symm
    have heq : ⟪collapsedEscape A x, x⟫_ℂ = ⟪x, collapsedEscape A x⟫_ℂ := by
      calc
        ⟪collapsedEscape A x, x⟫_ℂ = ⟪x, (collapsedEscape A).adjoint x⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ x x).symm
        _ = ⟪x, collapsedEscape A x⟫_ℂ := by
          rw [show (collapsedEscape A).adjoint = collapsedEscape A from hsa]
    simpa [inner_conj_symm] using heq.symm
  rw [hsym]
  exact (RCLike.ofReal_nonneg (K := ℂ)).mpr hre0

/-- The collapse map `𝒞(A) = (B_0, B_1, …, B_esc)` sending an ordered discrete POVM `A` to the
discrete POVM of surviving kernel compressions and escape effect. -/
@[expose] def collapseMap (A : DiscretePOVM ℕ H) : DiscretePOVM (ℕ ⊕ Fin 1) H where
  effects := Sum.elim (collapsedEffect A.effects) (fun _ ↦ collapsedEscape A)
  nonneg := by
    rintro (k | _)
    · exact (isPositiveContraction_collapsedEffect A.isPositiveContraction k).1
    · exact collapsedEscape_nonneg A
  hasSum_id := hasSum_collapsedEffect_add_collapsedEscape A

@[simp]
theorem collapseMap_effects_inl (A : DiscretePOVM ℕ H) (k : ℕ) :
    (collapseMap A).effects (Sum.inl k) = collapsedEffect A.effects k :=
  rfl

@[simp]
theorem collapseMap_effects_inr (A : DiscretePOVM ℕ H) (i : Fin 1) :
    (collapseMap A).effects (Sum.inr i) = collapsedEscape A :=
  rfl

/-- Definition 4.1 (`def:4-1`, `enu:4-1-a`, `enu:4-1-b`): a discrete POVM `(B_0, B_1, …, B_esc)`
is *collapsed* if its non-escape effects are pairwise orthogonal (`B_i B_j = 0` for `i ≠ j`) and
their support projections sum strongly to `1`. -/
def IsCollapsedPOVM (B : DiscretePOVM (ℕ ⊕ Fin 1) H) : Prop :=
  (∀ i j : ℕ, i ≠ j → B.effects (Sum.inl i) * B.effects (Sum.inl j) = 0) ∧
    ∀ x : H, HasSum (fun k : ℕ ↦ (B.effects (Sum.inl k)).supportProjection x) x

theorem isCollapsedPOVM_iff (B : DiscretePOVM (ℕ ⊕ Fin 1) H) :
    IsCollapsedPOVM B ↔
      (∀ i j : ℕ, i ≠ j → B.effects (Sum.inl i) * B.effects (Sum.inl j) = 0) ∧
        ∀ x : H, HasSum (fun k : ℕ ↦ (B.effects (Sum.inl k)).supportProjection x) x :=
  Iff.rfl

end CollapseMap

end Papers.arxiv_2605_17592
