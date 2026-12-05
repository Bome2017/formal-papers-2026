module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Ordered POVMs and Residual
   Collapse", arXiv:2605.17592, https://arxiv.org/abs/2605.17592. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17592.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Iteration of the Residual Transform: Fixed Points and Commuting Collapse

Formalization of the first half of Section 3 of James Tian, *Ordered POVMs and Residual Collapse*
(`arXiv:2605.17592`, `povm.tex`, Section 3, `prop:3-1` through
`cor:3-4`):

* Characterization of fixed points of the residual transform `Ψ` (`prop:3-1`):
  `residualTransform_eq_self_append_zero_iff`.
* Exact formula and strong convergence of the second coordinate (`prop:3-2`):
  `iteratedResidualTransform_zero_coord`, `iteratedResidualTransform_one_coord`,
  `tendsto_iteratedResidualTransform_one_coord`.
* Strong convergence of all original coordinates in the commuting case (`prop:3-3`, `cor:3-4`):
  `tendsto_iteratedResidualTransform_of_commute`, `commuting_collapsed_limit_povm`.

## Source correspondence

Cites `povm.tex` (`arXiv:2605.17592`):
* `prop:3-1` (`eq:3-1`, `eq:3-2`, `eq:3-3`): `residualTransform_eq_self_append_zero_iff`.
* `prop:3-2` (`eq:3-4`, `eq:3-5`): `iteratedResidualTransform_zero_coord`,
  `iteratedResidualTransform_one_coord`, `tendsto_iteratedResidualTransform_one_coord`.
* `prop:3-3`: `tendsto_iteratedResidualTransform_of_commute`.
* `cor:3-4`: `commuting_collapsed_limit_povm`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2605_17592

section OperatorHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem isSelfAdjoint_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) : IsSelfAdjoint T :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint

omit [CompleteSpace H] in
theorem re_inner_nonneg_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    0 ≤ RCLike.re ⟪T x, x⟫_ℂ :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).re_inner_nonneg_left x

omit [CompleteSpace H] in
theorem re_inner_le_of_le {S T : H →L[ℂ] H} (hst : S ≤ T) (x : H) :
    RCLike.re ⟪S x, x⟫_ℂ ≤ RCLike.re ⟪T x, x⟫_ℂ := by
  have hd := re_inner_nonneg_of_nonneg (sub_nonneg.mpr hst) x
  rw [sub_apply, inner_sub_left, map_sub] at hd
  exact sub_nonneg.mp hd

theorem inner_sqrt_sq_eq_re_inner {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    ‖CFC.sqrt T x‖ ^ 2 = RCLike.re ⟪T x, x⟫_ℂ := by
  set R := CFC.sqrt T
  have hR0 : 0 ≤ R := CFC.sqrt_nonneg T
  have hRsa : R.adjoint = R := isSelfAdjoint_of_nonneg hR0
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT
  have h2 : ⟪T x, x⟫_ℂ = ((‖R x‖ ^ 2 : ℝ) : ℂ) := by
    calc
      ⟪T x, x⟫_ℂ = ⟪R (R x), x⟫_ℂ := by rw [← hRR]; rfl
      _ = ⟪R.adjoint (R x), x⟫_ℂ := by rw [hRsa]
      _ = ⟪R x, R x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left R x (R x)
      _ = ((‖R x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  rw [h2]
  exact RCLike.ofReal_re (K := ℂ) (‖R x‖ ^ 2)

theorem eq_zero_of_nonneg_of_re_inner_eq_zero {T : H →L[ℂ] H}
    (hT : 0 ≤ T) {x : H} (hx : RCLike.re ⟪T x, x⟫_ℂ = 0) : T x = 0 := by
  set R := CFC.sqrt T
  have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T hT
  have hRx_sq : ‖R x‖ ^ 2 = 0 := by
    rw [inner_sqrt_sq_eq_re_inner hT x, hx]
  have hRx0 : R x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hRx_sq)
  calc
    T x = R (R x) := by rw [← hRR]; rfl
    _ = R 0 := by rw [hRx0]
    _ = 0 := map_zero R

theorem cfc_sqrt_one : CFC.sqrt (1 : H →L[ℂ] H) = 1 :=
  (CFC.sqrt_eq_iff (1 : H →L[ℂ] H) 1 zero_le_one zero_le_one).mpr (mul_one 1)

theorem cfc_sqrt_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    CFC.sqrt P = P := by
  have hP0 : 0 ≤ P := (IsPositiveContraction.of_isStarProjection hP).nonneg
  exact (CFC.sqrt_eq_iff P P hP0 hP0).mpr hP.isIdempotentElem

theorem cfc_sqrt_apply_eq_self {R : H →L[ℂ] H}
    (hR : IsPositiveContraction R) {x : H} (hx : R x = x) : CFC.sqrt R x = x := by
  set S := CFC.sqrt R
  have hS : IsPositiveContraction S := hR.sqrt
  have hSsa : IsSelfAdjoint S := hS.isSelfAdjoint
  have hSS : S * S = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  have h1S0 : 0 ≤ 1 - S := hS.one_sub.nonneg
  have h1Ssa : IsSelfAdjoint (1 - S) := hS.one_sub.isSelfAdjoint
  have hprod : (1 + S) * (1 - S) = 1 - R := by
    calc
      (1 + S) * (1 - S) = 1 - S * S := by noncomm_ring
      _ = 1 - R := by rw [hSS]
  have hcommS : Commute S (1 - S) := (Commute.one_right S).sub_right (Commute.refl S)
  have hpos_prod : 0 ≤ S * (1 - S) := by
    have hdecomp : S * (1 - S) = S * (1 - S) * S + (1 - S) * S * (1 - S) := by
      have hmid : (1 - S) * S * (1 - S) = S * (1 - S) * (1 - S) := by rw [hcommS.symm.eq]
      rw [hmid, ← mul_add, add_sub_cancel, mul_one]
    rw [hdecomp]
    have hp1 : 0 ≤ S * (1 - S) * S := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive]
      have hc := (ContinuousLinearMap.nonneg_iff_isPositive.mp h1S0).conj_adjoint S
      rwa [show S.adjoint = S from hSsa] at hc
    have hp2 : 0 ≤ (1 - S) * S * (1 - S) := by
      rw [ContinuousLinearMap.nonneg_iff_isPositive]
      have hc := (ContinuousLinearMap.nonneg_iff_isPositive.mp hS.nonneg).conj_adjoint (1 - S)
      rwa [show (1 - S).adjoint = 1 - S from h1Ssa] at hc
    exact add_nonneg hp1 hp2
  have hle : (1 - S) * (1 - S) ≤ 1 - R := by
    rw [← hprod, ContinuousLinearMap.le_def]
    have hdiff : (1 + S) * (1 - S) - (1 - S) * (1 - S) = S * (1 - S) + S * (1 - S) := by
      noncomm_ring
    rw [hdiff]
    exact ContinuousLinearMap.nonneg_iff_isPositive.mp (add_nonneg hpos_prod hpos_prod)
  have hre : RCLike.re ⟪((1 - S) * (1 - S)) x, x⟫_ℂ ≤ RCLike.re ⟪(1 - R) x, x⟫_ℂ :=
    re_inner_le_of_le hle x
  have hzero : (1 - R) x = 0 := by
    rw [sub_apply, one_apply_eq_self, hx, sub_self]
  rw [hzero, inner_zero_left, map_zero] at hre
  have hnorm_sq :
      ‖(1 - S) x‖ ^ 2 = RCLike.re ⟪((1 - S) * (1 - S)) x, x⟫_ℂ := by
    have h1 : ⟪((1 - S) * (1 - S)) x, x⟫_ℂ = ⟪(1 - S) x, (1 - S) x⟫_ℂ := by
      calc
        ⟪((1 - S) * (1 - S)) x, x⟫_ℂ = ⟪(1 - S).adjoint ((1 - S) x), x⟫_ℂ := by
          rw [show (1 - S).adjoint = 1 - S from h1Ssa]; rfl
        _ = ⟪(1 - S) x, (1 - S) x⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [h1, inner_self_eq_norm_sq_to_K, ← map_pow]
    exact (RCLike.ofReal_re (K := ℂ) (‖(1 - S) x‖ ^ 2)).symm
  have hnorm0 : ‖(1 - S) x‖ = 0 := by nlinarith [norm_nonneg ((1 - S) x)]
  have hsub0 : x - S x = 0 := by
    simpa [sub_apply] using norm_eq_zero.mp hnorm0
  exact (sub_eq_zero.mp hsub0).symm

theorem commute_cfc_sqrt {T B : H →L[ℂ] H} (hT0 : 0 ≤ T) (hcomm : Commute T B) :
    Commute (CFC.sqrt T) B := by
  have hTsa : IsSelfAdjoint T := isSelfAdjoint_of_nonneg hT0
  rw [CFC.sqrt_eq_real_sqrt T hT0, cfcₙ_eq_cfc]
  exact Commute.cfc hcomm (by rwa [hTsa.star_eq]) Real.sqrt

theorem mul_nonneg_of_commute {A B : H →L[ℂ] H}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hcomm : Commute A B) : 0 ≤ A * B := by
  have hScomm : Commute (CFC.sqrt A) B := commute_cfc_sqrt hA hcomm
  have heq : A * B = CFC.sqrt A * B * CFC.sqrt A := by
    calc
      A * B = (CFC.sqrt A * CFC.sqrt A) * B := by rw [CFC.sqrt_mul_sqrt_self A hA]
      _ = CFC.sqrt A * (CFC.sqrt A * B) := by simp only [mul_assoc]
      _ = CFC.sqrt A * (B * CFC.sqrt A) := by rw [hScomm.eq]
      _ = CFC.sqrt A * B * CFC.sqrt A := by simp only [mul_assoc]
  rw [heq, ContinuousLinearMap.nonneg_iff_isPositive]
  have hSsa : (CFC.sqrt A).adjoint = CFC.sqrt A := isSelfAdjoint_of_nonneg (CFC.sqrt_nonneg A)
  have hconj := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB).conj_adjoint (CFC.sqrt A)
  rwa [hSsa] at hconj

theorem isPositiveContraction_mul_of_commute {A B : H →L[ℂ] H}
    (hA : IsPositiveContraction A) (hB : IsPositiveContraction B) (hcomm : Commute A B) :
    IsPositiveContraction (A * B) := by
  refine (isPositiveContraction_iff _).mpr ⟨mul_nonneg_of_commute hA.nonneg hB.nonneg hcomm, ?_⟩
  have h1 : A * B ≤ A * 1 := by
    have hd : A * 1 - A * B = A * (1 - B) := by noncomm_ring
    rw [← sub_nonneg, hd]
    exact mul_nonneg_of_commute hA.nonneg hB.one_sub.nonneg
      ((Commute.one_right A).sub_right hcomm)
  exact h1.trans (by simpa using hA.le_one)

theorem conj_sqrt_eq_mul_of_commute {R B : H →L[ℂ] H}
    (hR0 : 0 ≤ R) (hcomm : Commute R B) :
    CFC.sqrt R * B * CFC.sqrt R = R * B := by
  have hScomm : Commute (CFC.sqrt R) B := commute_cfc_sqrt hR0 hcomm
  calc
    CFC.sqrt R * B * CFC.sqrt R = (CFC.sqrt R * B) * CFC.sqrt R := rfl
    _ = (B * CFC.sqrt R) * CFC.sqrt R := by rw [hScomm.eq]
    _ = B * (CFC.sqrt R * CFC.sqrt R) := by simp only [mul_assoc]
    _ = B * R := by rw [CFC.sqrt_mul_sqrt_self R hR0]
    _ = R * B := hcomm.symm.eq

theorem sqrt_pow_mul_self_mul_sqrt_pow {T : H →L[ℂ] H} (hT0 : 0 ≤ T) (m : ℕ) :
    (CFC.sqrt T) ^ m * T * (CFC.sqrt T) ^ m = T ^ (m + 1) := by
  set S := CFC.sqrt T
  have hSS : S * S = T := CFC.sqrt_mul_sqrt_self T hT0
  have hST : Commute S T := commute_cfc_sqrt hT0 (Commute.refl T)
  induction m with
  | zero => simp
  | succ m ih =>
    have hSTm : Commute S (T ^ (m + 1)) := hST.pow_right (m + 1)
    have hcomm_pow : S * S ^ m = S ^ m * S := (Commute.self_pow S m).eq
    calc
      S ^ (m + 1) * T * S ^ (m + 1) = (S * S ^ m) * T * (S * S ^ m) := by rw [pow_succ']
      _ = (S * S ^ m) * T * (S ^ m * S) := by rw [hcomm_pow]
      _ = S * (S ^ m * T * S ^ m) * S := by simp only [mul_assoc]
      _ = S * T ^ (m + 1) * S := by rw [ih]
      _ = (S * T ^ (m + 1)) * S := rfl
      _ = (T ^ (m + 1) * S) * S := by rw [hSTm.eq]
      _ = T ^ (m + 1) * (S * S) := by simp only [mul_assoc]
      _ = T ^ (m + 1) * T := by rw [hSS]
      _ = T ^ (m + 2) := (pow_succ T (m + 1)).symm

private lemma opNorm_pow_le_one {T : H →L[ℂ] H} (hT : IsPositiveContraction T) (m : ℕ) :
    ‖T ^ m‖ ≤ 1 := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact (1 : H →L[ℂ] H).opNorm_le_bound zero_le_one fun x ↦ by simp
  | succ m ih =>
    rw [pow_succ']
    exact (ContinuousLinearMap.opNorm_comp_le T (T ^ m)).trans
      ((mul_le_mul_of_nonneg_right hT.norm_le_one (norm_nonneg _)).trans (by simpa using ih))

omit [CompleteSpace H] in
private lemma tendsto_mul_apply_of_opNorm_le
    {U : ℕ → (H →L[ℂ] H)} {U_inf : H →L[ℂ] H} {C : ℝ}
    (hnorm : ∀ m : ℕ, ‖U m‖ ≤ C)
    (hstrong : ∀ v : H, Tendsto (fun m : ℕ ↦ U m v) atTop (𝓝 (U_inf v)))
    {y : ℕ → H} {y_inf : H} (hy : Tendsto y atTop (𝓝 y_inf)) :
    Tendsto (fun m : ℕ ↦ U m (y m)) atTop (𝓝 (U_inf y_inf)) := by
  have hy0 : Tendsto (fun m : ℕ ↦ y m - y_inf) atTop (𝓝 0) := by
    simpa using hy.sub_const y_inf
  have h1 : Tendsto (fun m : ℕ ↦ U m (y m - y_inf)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ ((U m).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hnorm m) (norm_nonneg _))) ?_
    have h0 : Tendsto (fun m : ℕ ↦ C * ‖y m - y_inf‖) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp hy0)
    simpa using h0
  have heq : (fun m : ℕ ↦ U m (y m)) = fun m ↦ U m (y m - y_inf) + U m y_inf := by
    ext m
    rw [← map_add, sub_add_cancel]
  rw [heq]
  have hsum := h1.add (hstrong y_inf)
  rwa [zero_add] at hsum

private lemma tendsto_apply_zero_of_le_pow {T : ℕ → (H →L[ℂ] H)} {Q : H →L[ℂ] H}
    (hT : ∀ m : ℕ, IsPositiveContraction (T m)) (hle : ∀ m : ℕ, T m ≤ Q ^ m)
    {y : H} (hQ : Tendsto (fun m : ℕ ↦ (Q ^ m) y) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ T m y) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_tend : Tendsto (fun m : ℕ ↦ ‖T m y‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun m : ℕ ↦ RCLike.re ⟪(Q ^ m) y, y⟫_ℂ)
      (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) ?_
    · have h1 := inner_sqrt_sq_eq_re_inner (hT m).nonneg y
      have hSS := CFC.sqrt_mul_sqrt_self (T m) (hT m).nonneg
      have h2 : ‖T m y‖ ^ 2 ≤ RCLike.re ⟪T m y, y⟫_ℂ := by
        calc
          ‖T m y‖ ^ 2 = ‖CFC.sqrt (T m) (CFC.sqrt (T m) y)‖ ^ 2 := by
            conv_lhs => rw [← hSS]
            rfl
          _ ≤ (‖CFC.sqrt (T m)‖ * ‖CFC.sqrt (T m) y‖) ^ 2 := by
            gcongr; exact (CFC.sqrt (T m)).le_opNorm _
          _ = ‖CFC.sqrt (T m)‖ ^ 2 * ‖CFC.sqrt (T m) y‖ ^ 2 := by ring
          _ ≤ 1 ^ 2 * ‖CFC.sqrt (T m) y‖ ^ 2 := by gcongr; exact (hT m).sqrt.norm_le_one
          _ = RCLike.re ⟪T m y, y⟫_ℂ := by rw [one_pow, one_mul, h1]
      exact h2.trans (re_inner_le_of_le (hle m) y)
    · have hlim : Tendsto (fun m : ℕ ↦ RCLike.re ⟪(Q ^ m) y, y⟫_ℂ) atTop
          (𝓝 (RCLike.re ⟪(0 : H), y⟫_ℂ)) :=
        (RCLike.continuous_re (K := ℂ)).tendsto _ |>.comp
          (hQ.inner (tendsto_const_nhds (x := y)))
      simpa using hlim
  have habs : (fun m : ℕ ↦ ‖T m y‖) = fun m ↦ Real.sqrt (‖T m y‖ ^ 2) := by
    ext m; exact (Real.sqrt_sq (norm_nonneg _)).symm
  have h0 : (Real.sqrt 0 : ℝ) = 0 := Real.sqrt_zero
  rw [habs, ← h0]
  exact (Real.continuous_sqrt.tendsto 0).comp hsq_tend

omit [CompleteSpace H] in
theorem starProjection_congr {F G : Submodule ℂ H}
    [F.HasOrthogonalProjection] [G.HasOrthogonalProjection] (h : F = G) :
    F.starProjection = G.starProjection := by
  subst h; rfl

theorem starProjection_eq_of_isStarProjection
    {F : Submodule ℂ H} [F.HasOrthogonalProjection] {P : H →L[ℂ] H}
    (hP : IsStarProjection P) (hrange : ∀ x : H, P x ∈ F) (hfix : ∀ x ∈ F, P x = x) :
    F.starProjection = P := by
  ext x
  have horth : x - P x ∈ Fᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hPy : P y = y := hfix y hy
    have hPP : P (P x) = P x := congrArg (fun f : H →L[ℂ] H ↦ f x) hP.isIdempotentElem
    have hPadj : P.adjoint = P := hP.isSelfAdjoint
    calc
      ⟪y, x - P x⟫_ℂ = ⟪P y, x - P x⟫_ℂ := by rw [hPy]
      _ = ⟪y, P.adjoint (x - P x)⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right P y (x - P x)).symm
      _ = ⟪y, P (x - P x)⟫_ℂ := by rw [hPadj]
      _ = ⟪y, P x - P (P x)⟫_ℂ := by rw [map_sub]
      _ = 0 := by rw [hPP, sub_self, inner_zero_right]
  have hproj_orth : F.starProjection (x - P x) = 0 :=
    sub_eq_self.mp ((Submodule.starProjection_orthogonal_val (x - P x)).symm.trans
      (Submodule.starProjection_eq_self_iff.mpr horth))
  have hdecomp : F.starProjection x = F.starProjection (P x + (x - P x)) := by
    rw [add_sub_cancel]
  rw [hdecomp, map_add, Submodule.starProjection_eq_self_iff.mpr (hrange x), hproj_orth, add_zero]

omit [CompleteSpace H] in
theorem orderedKernelSubspace_one (A : ℕ → (H →L[ℂ] H)) :
    orderedKernelSubspace A 1 = (A 0).ker := by
  rw [orderedKernelSubspace_succ, orderedKernelSubspace_zero, top_inf_eq]

theorem orderedKernelProj_one (A : ℕ → (H →L[ℂ] H)) :
    orderedKernelProj A 1 = (A 0).ker.starProjection := by
  rw [orderedKernelProj_def, starProjection_congr (orderedKernelSubspace_one A)]

end OperatorHelpers

section FixedPointsAndSecondCoord

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Proposition 3.1 (`prop:3-1`, `eq:3-1`): for an ordered POVM `A = (A_0, A_1, …)`,
`Ψ(A) = (A_0, A_1, …, 0)` if and only if `A` is projection-valued (a PVM after deleting zero
effects), i.e., its effects are pairwise orthogonal orthogonal projections. -/
theorem residualTransform_eq_self_append_zero_iff (A : DiscretePOVM ℕ H) :
    ((∀ n : ℕ, (residualTransform A).effects (Sum.inl n) = A.effects n) ∧
        (residualTransform A).effects (Sum.inr 0) = 0) ↔
      (∀ i j : ℕ, i ≠ j → A.effects i * A.effects j = 0) ∧
        ∀ k : ℕ, IsStarProjection (A.effects k) := by
  constructor
  · rintro ⟨hT, hRinf⟩
    have hR_eq : ∀ k : ℕ,
        residualSeq A.effects k = 1 - ∑ j ∈ Finset.range k, A.effects j := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [residualSeq_succ_eq_sub A.isPositiveContraction k, ih,
          show extractedSeq A.effects k = A.effects k from hT k,
          Finset.sum_range_succ, sub_sub]
    have hB_eq : ∀ k : ℕ, A.effects k = collapsedEffect A.effects k := by
      intro k
      set R := residualSeq A.effects k
      have hR : IsPositiveContraction R :=
        isPositiveContraction_residualSeq A.isPositiveContraction k
      set S := CFC.sqrt R
      have hSAS : S * A.effects k * S = A.effects k := hT k
      have hm_eq : ∀ m : ℕ, (S ^ m) * A.effects k * (S ^ m) = A.effects k := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hcomm_pow : S * S ^ m = S ^ m * S := (Commute.self_pow S m).eq
          calc
            S ^ (m + 1) * A.effects k * S ^ (m + 1) =
                (S * S ^ m) * A.effects k * (S * S ^ m) := by rw [pow_succ']
            _ = (S * S ^ m) * A.effects k * (S ^ m * S) := by rw [hcomm_pow]
            _ = S * (S ^ m * A.effects k * S ^ m) * S := by simp only [mul_assoc]
            _ = S * A.effects k * S := by rw [ih]
            _ = A.effects k := hSAS
      set P := (1 - R).ker.starProjection
      have hP_proj : IsStarProjection P :=
        ⟨(1 - R).ker.isIdempotentElem_starProjection, isSelfAdjoint_starProjection _⟩
      have hS_tend : ∀ v : H, Tendsto (fun m : ℕ ↦ (S ^ m) v) atTop (𝓝 (P v)) :=
        ContinuousLinearMap.tendsto_sqrt_pow_ker_one_sub_starProjection hR.nonneg hR.le_one
      have hSsa : IsSelfAdjoint S := hR.sqrt.isSelfAdjoint
      have hSm_adj : ∀ m : ℕ, (S ^ m).adjoint = S ^ m := by
        intro m
        change star (S ^ m) = S ^ m
        rw [star_pow, hSsa.star_eq]
      have hPAP : A.effects k = P * A.effects k * P := by
        ext x
        apply ext_inner_right ℂ
        intro y
        have hconst : Tendsto (fun m : ℕ ↦ ⟪(S ^ m * A.effects k * S ^ m) x, y⟫_ℂ)
            atTop (𝓝 ⟪A.effects k x, y⟫_ℂ) := by
          simp only [hm_eq]
          exact tendsto_const_nhds
        have hvar : Tendsto (fun m : ℕ ↦ ⟪(S ^ m * A.effects k * S ^ m) x, y⟫_ℂ)
            atTop (𝓝 ⟪(P * A.effects k * P) x, y⟫_ℂ) := by
          have heq : (fun m : ℕ ↦ ⟪(S ^ m * A.effects k * S ^ m) x, y⟫_ℂ) =
              fun m ↦ ⟪A.effects k ((S ^ m) x), (S ^ m) y⟫_ℂ := by
            ext m
            calc
              ⟪(S ^ m * A.effects k * S ^ m) x, y⟫_ℂ =
                  ⟪(S ^ m) (A.effects k ((S ^ m) x)), y⟫_ℂ := rfl
              _ = ⟪A.effects k ((S ^ m) x), (S ^ m).adjoint y⟫_ℂ :=
                (ContinuousLinearMap.adjoint_inner_right
                  (S ^ m) (A.effects k ((S ^ m) x)) y).symm
              _ = ⟪A.effects k ((S ^ m) x), (S ^ m) y⟫_ℂ := by rw [hSm_adj m]
          rw [heq]
          have hlim_inner : Tendsto (fun m : ℕ ↦ ⟪A.effects k ((S ^ m) x), (S ^ m) y⟫_ℂ)
              atTop (𝓝 ⟪A.effects k (P x), P y⟫_ℂ) :=
            ((A.effects k).continuous.tendsto _ |>.comp (hS_tend x)).inner (hS_tend y)
          have hP_inner : ⟪A.effects k (P x), P y⟫_ℂ = ⟪(P * A.effects k * P) x, y⟫_ℂ := by
            calc
              ⟪A.effects k (P x), P y⟫_ℂ = ⟪A.effects k (P x), P.adjoint y⟫_ℂ := by
                rw [show P.adjoint = P from hP_proj.isSelfAdjoint]
              _ = ⟪P (A.effects k (P x)), y⟫_ℂ :=
                ContinuousLinearMap.adjoint_inner_right P (A.effects k (P x)) y
              _ = ⟪(P * A.effects k * P) x, y⟫_ℂ := rfl
          rwa [hP_inner] at hlim_inner
        exact tendsto_nhds_unique hconst hvar
      have hker : (1 - R).ker = orderedKernelSubspace A.effects k := by
        ext x
        rw [LinearMap.mem_ker, mem_orderedKernelSubspace_iff]
        have h1R : 1 - R = ∑ j ∈ Finset.range k, A.effects j := by
          change 1 - residualSeq A.effects k = _
          rw [hR_eq k, sub_sub_cancel]
        rw [h1R]
        change (∑ j ∈ Finset.range k, A.effects j) x = 0 ↔ ∀ j < k, A.effects j x = 0
        simp only [FunLike.coe_sum, Finset.sum_apply]
        constructor
        · intro hsum j hj
          have hre0 : RCLike.re ⟪∑ i ∈ Finset.range k, A.effects i x, x⟫_ℂ = 0 := by
            rw [hsum, inner_zero_left, map_zero]
          rw [sum_inner, map_sum] at hre0
          have hterm0 : RCLike.re ⟪A.effects j x, x⟫_ℂ = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
              re_inner_nonneg_of_nonneg (A.nonneg i) x)).mp hre0 j (Finset.mem_range.mpr hj)
          exact eq_zero_of_nonneg_of_re_inner_eq_zero (A.nonneg j) hterm0
        · intro hall
          exact Finset.sum_eq_zero fun j hj ↦ hall j (Finset.mem_range.mp hj)
      have hP_eq : P = orderedKernelProj A.effects k := by
        rw [orderedKernelProj_def]
        exact starProjection_congr hker
      rw [hP_eq] at hPAP
      exact hPAP
    have horth : ∀ i j : ℕ, i ≠ j → A.effects i * A.effects j = 0 := by
      intro i j hij
      rw [hB_eq i, hB_eq j]
      exact collapsedEffect_comp_eq_zero_of_ne A.isPositiveContraction hij
    refine ⟨horth, fun k ↦ ⟨?_, A.isSelfAdjoint k⟩⟩
    rw [IsIdempotentElem]
    ext x
    have hsum1 : HasSum (fun j : ℕ ↦ A.effects k (A.effects j x)) (A.effects k x) :=
      HasSum.map (A.hasSum_id x) (A.effects k) (A.effects k).continuous
    have hsum2 : HasSum (fun j : ℕ ↦ A.effects k (A.effects j x))
        (A.effects k (A.effects k x)) := by
      refine hasSum_single k fun j hjk ↦ ?_
      change (A.effects k * A.effects j) x = 0
      rw [horth k j hjk.symm, zero_apply]
    exact (hsum1.unique hsum2).symm
  · rintro ⟨horth, hproj⟩
    have hrec : ∀ k : ℕ,
        residualSeq A.effects k = 1 - ∑ j ∈ Finset.range k, A.effects j ∧
          extractedSeq A.effects k = A.effects k := by
      intro k
      induction k with
      | zero =>
        refine ⟨by simp, ?_⟩
        rw [extractedSeq_def, residualSeq_zero, cfc_sqrt_one, one_mul, mul_one]
      | succ k ih =>
        have hRk1 : residualSeq A.effects (k + 1) =
            1 - ∑ j ∈ Finset.range (k + 1), A.effects j := by
          rw [residualSeq_succ_eq_sub A.isPositiveContraction k, ih.1, ih.2,
            Finset.sum_range_succ, sub_sub]
        have hQ_proj : IsStarProjection (∑ j ∈ Finset.range (k + 1), A.effects j) := by
          refine ⟨?_, ?_⟩
          · rw [IsIdempotentElem, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single i]
            · exact (hproj i).isIdempotentElem
            · intro j _ hji; exact horth i j hji.symm
            · intro hi'; exact (hi' hi).elim
          · change star (∑ j ∈ Finset.range (k + 1), A.effects j) =
              ∑ j ∈ Finset.range (k + 1), A.effects j
            rw [star_sum]
            exact Finset.sum_congr rfl fun j _ ↦ (hproj j).isSelfAdjoint
        have hRk1_proj : IsStarProjection (residualSeq A.effects (k + 1)) := by
          rw [hRk1]
          exact hQ_proj.one_sub
        have hsqrt : CFC.sqrt (residualSeq A.effects (k + 1)) =
            residualSeq A.effects (k + 1) :=
          cfc_sqrt_of_isStarProjection hRk1_proj
        have horth_left :
            residualSeq A.effects (k + 1) * A.effects (k + 1) = A.effects (k + 1) := by
          rw [hRk1, sub_mul, one_mul, Finset.sum_mul]
          have hzero : ∑ j ∈ Finset.range (k + 1), A.effects j * A.effects (k + 1) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            exact horth j (k + 1) (ne_of_lt (Finset.mem_range.mp hj))
          rw [hzero, sub_zero]
        have horth_right :
            A.effects (k + 1) * residualSeq A.effects (k + 1) = A.effects (k + 1) := by
          rw [hRk1, mul_sub, mul_one, Finset.mul_sum]
          have hzero : ∑ j ∈ Finset.range (k + 1), A.effects (k + 1) * A.effects j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            exact horth (k + 1) j (ne_of_gt (Finset.mem_range.mp hj))
          rw [hzero, sub_zero]
        refine ⟨hRk1, ?_⟩
        rw [extractedSeq_def, hsqrt, horth_left, horth_right]
    refine ⟨fun n ↦ (hrec n).2, ?_⟩
    rw [residualTransform_effects_inr]
    ext x
    have hsum_T : ∀ y : H, HasSum (fun n : ℕ ↦ extractedSeq A.effects n y) y := by
      intro y
      have heq : (fun n : ℕ ↦ extractedSeq A.effects n y) = fun n ↦ A.effects n y :=
        funext fun n ↦ congrArg (fun f : H →L[ℂ] H ↦ f y) (hrec n).2
      rw [heq]
      exact A.hasSum_id y
    have htend0 := (hasSum_extractedSeq_iff_tendsto_zero A.isPositiveContraction).mp hsum_T x
    exact tendsto_nhds_unique (tendsto_residualSeq_residualLimit A.isPositiveContraction x) htend0

/-- Proposition 3.2 (`prop:3-2`, first coordinate): the zeroth original coordinate is fixed under
all iterates of the residual transform, `A^{(m)}_0 = A_0`. -/
@[simp]
theorem iteratedResidualTransform_zero_coord (A : DiscretePOVM ℕ H) (m : ℕ) :
    (iteratedResidualTransform A m).effects (Sum.inl 0) = A.effects 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedResidualTransform_succ_inl, extractedSeq_def, residualSeq_zero,
      cfc_sqrt_one, one_mul, mul_one, ih]

/-- Proposition 3.2 (`prop:3-2`, `eq:3-4`): the first original coordinate under the `m`-th iterate
of the residual transform satisfies `A^{(m)}_1 = (1 - A_0)^{m/2} A_1 (1 - A_0)^{m/2}`. -/
theorem iteratedResidualTransform_one_coord (A : DiscretePOVM ℕ H) (m : ℕ) :
    (iteratedResidualTransform A m).effects (Sum.inl 1) =
      (CFC.sqrt (1 - A.effects 0)) ^ m * A.effects 1 * (CFC.sqrt (1 - A.effects 0)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hR1 : residualSeq (fun k ↦ (iteratedResidualTransform A m).effects (Sum.inl k)) 1 =
        1 - A.effects 0 := by
      rw [residualSeq_succ, residualSeq_zero, cfc_sqrt_one, one_mul, mul_one,
        iteratedResidualTransform_zero_coord]
    set S := CFC.sqrt (1 - A.effects 0)
    have hcomm_pow : S * S ^ m = S ^ m * S := (Commute.self_pow S m).eq
    rw [iteratedResidualTransform_succ_inl, extractedSeq_def, hR1, ih]
    change S * (S ^ m * A.effects 1 * S ^ m) * S = S ^ (m + 1) * A.effects 1 * S ^ (m + 1)
    calc
      S * (S ^ m * A.effects 1 * S ^ m) * S = (S * S ^ m) * A.effects 1 * (S ^ m * S) := by
        simp only [mul_assoc]
      _ = (S * S ^ m) * A.effects 1 * (S * S ^ m) := by rw [← hcomm_pow]
      _ = S ^ (m + 1) * A.effects 1 * S ^ (m + 1) := by rw [← pow_succ']

/-- Proposition 3.2 (`prop:3-2`, `eq:3-5`): the first original coordinate `A^{(m)}_1` converges
strongly as `m → ∞` to `P_{\ker A_0} A_1 P_{\ker A_0} = collapsedEffect A.effects 1`. -/
theorem tendsto_iteratedResidualTransform_one_coord (A : DiscretePOVM ℕ H) (x : H) :
    Tendsto (fun m : ℕ ↦ (iteratedResidualTransform A m).effects (Sum.inl 1) x)
      atTop (𝓝 (collapsedEffect A.effects 1 x)) := by
  have h1A0 : IsPositiveContraction (1 - A.effects 0) := (A.isPositiveContraction 0).one_sub
  set S := CFC.sqrt (1 - A.effects 0)
  set P₁ := orderedKernelProj A.effects 1
  have hS_tend : ∀ v : H, Tendsto (fun m : ℕ ↦ (S ^ m) v) atTop (𝓝 (P₁ v)) := by
    intro v
    have hker : (1 - (1 - A.effects 0)).ker = (A.effects 0).ker := by rw [sub_sub_cancel]
    have hP : (1 - (1 - A.effects 0)).ker.starProjection v = P₁ v := by
      dsimp only [P₁]
      rw [orderedKernelProj_one, starProjection_congr hker]
    rw [← hP]
    exact ContinuousLinearMap.tendsto_sqrt_pow_ker_one_sub_starProjection h1A0.nonneg h1A0.le_one v
  have hS_norm : ∀ m : ℕ, ‖S ^ m‖ ≤ 1 := opNorm_pow_le_one h1A0.sqrt
  have hy_tend : Tendsto (fun m : ℕ ↦ A.effects 1 ((S ^ m) x)) atTop (𝓝 (A.effects 1 (P₁ x))) :=
    ((A.effects 1).continuous.tendsto (P₁ x)).comp (hS_tend x)
  have heq : (fun m : ℕ ↦ (iteratedResidualTransform A m).effects (Sum.inl 1) x) =
      fun m ↦ (S ^ m) (A.effects 1 ((S ^ m) x)) := by
    ext m
    rw [iteratedResidualTransform_one_coord]
    rfl
  rw [heq, collapsedEffect_def]
  exact tendsto_mul_apply_of_opNorm_le hS_norm hS_tend hy_tend

end FixedPointsAndSecondCoord

section CommutingCase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def prefixProd (f : ℕ → (H →L[ℂ] H)) : ℕ → (H →L[ℂ] H)
  | 0 => 1
  | k + 1 => prefixProd f k * f k

omit [CompleteSpace H] in
private lemma prefixProd_zero (f : ℕ → (H →L[ℂ] H)) : prefixProd f 0 = 1 := rfl

omit [CompleteSpace H] in
private lemma prefixProd_succ (f : ℕ → (H →L[ℂ] H)) (k : ℕ) :
    prefixProd f (k + 1) = prefixProd f k * f k := rfl

omit [CompleteSpace H] in
private lemma commute_prefixProd_right {T : H →L[ℂ] H} {f : ℕ → (H →L[ℂ] H)} (k : ℕ)
    (hc : ∀ j < k, Commute T (f j)) : Commute T (prefixProd f k) := by
  induction k with
  | zero => exact Commute.one_right T
  | succ k ih =>
    rw [prefixProd_succ]
    exact (ih fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)).mul_right (hc k (Nat.lt_succ_self k))

omit [CompleteSpace H] in
private lemma commute_prefixProd_left {f : ℕ → (H →L[ℂ] H)} {T : H →L[ℂ] H} (k : ℕ)
    (hc : ∀ j < k, Commute (f j) T) : Commute (prefixProd f k) T :=
  (commute_prefixProd_right k fun j hj ↦ (hc j hj).symm).symm

private lemma prefixProd_nonneg {g : ℕ → (H →L[ℂ] H)} (k : ℕ)
    (hg : ∀ j < k, 0 ≤ g j)
    (hcgg : ∀ i < k, ∀ j < k, Commute (g i) (g j)) :
    0 ≤ prefixProd g k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
    rw [prefixProd_succ]
    exact mul_nonneg_of_commute
      (ih (fun j hj ↦ hg j (Nat.lt_succ_of_lt hj))
        (fun i hi j hj ↦ hcgg i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)))
      (hg k (Nat.lt_succ_self k))
      (commute_prefixProd_left k fun j hj ↦
        hcgg j (Nat.lt_succ_of_lt hj) k (Nat.lt_succ_self k))

private lemma isPositiveContraction_prefixProd {f : ℕ → (H →L[ℂ] H)} (k : ℕ)
    (hpc : ∀ j < k, IsPositiveContraction (f j))
    (hc : ∀ i < k, ∀ j < k, Commute (f i) (f j)) :
    IsPositiveContraction (prefixProd f k) := by
  induction k with
  | zero => exact isPositiveContraction_one
  | succ k ih =>
    rw [prefixProd_succ]
    refine isPositiveContraction_mul_of_commute
      (ih (fun j hj ↦ hpc j (Nat.lt_succ_of_lt hj))
        (fun i hi j hj ↦ hc i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)))
      (hpc k (Nat.lt_succ_self k)) ?_
    exact commute_prefixProd_left k fun j hj ↦
      hc j (Nat.lt_succ_of_lt hj) k (Nat.lt_succ_self k)

private lemma prefixProd_le_prefixProd {f g : ℕ → (H →L[ℂ] H)} (k : ℕ)
    (hf : ∀ j < k, 0 ≤ f j) (hg : ∀ j < k, 0 ≤ g j) (hle : ∀ j < k, f j ≤ g j)
    (hcff : ∀ i < k, ∀ j < k, Commute (f i) (f j))
    (hcgg : ∀ i < k, ∀ j < k, Commute (g i) (g j))
    (hcfg : ∀ i < k, ∀ j < k, Commute (f i) (g j)) :
    prefixProd f k ≤ prefixProd g k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [prefixProd_succ, prefixProd_succ]
    have hsub := ih
      (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hg j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hle j (Nat.lt_succ_of_lt hj))
      (fun i hi j hj ↦ hcff i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
      (fun i hi j hj ↦ hcgg i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
      (fun i hi j hj ↦ hcfg i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
    have hfk_nonneg := hf k (Nat.lt_succ_self k)
    have h1 : prefixProd f k * f k ≤ prefixProd g k * f k := by
      have hd : prefixProd g k * f k - prefixProd f k * f k =
          (prefixProd g k - prefixProd f k) * f k := by noncomm_ring
      rw [← sub_nonneg, hd]
      refine mul_nonneg_of_commute (sub_nonneg.mpr hsub) hfk_nonneg ?_
      exact (commute_prefixProd_left k fun j hj ↦
          (hcfg k (Nat.lt_succ_self k) j (Nat.lt_succ_of_lt hj)).symm).sub_left
        (commute_prefixProd_left k fun j hj ↦
          hcff j (Nat.lt_succ_of_lt hj) k (Nat.lt_succ_self k))
    have hpg_nonneg := prefixProd_nonneg k
      (fun j hj ↦ hg j (Nat.lt_succ_of_lt hj))
      (fun i hi j hj ↦ hcgg i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj))
    have h2 : prefixProd g k * f k ≤ prefixProd g k * g k := by
      have hd : prefixProd g k * g k - prefixProd g k * f k =
          prefixProd g k * (g k - f k) := by noncomm_ring
      rw [← sub_nonneg, hd]
      refine mul_nonneg_of_commute hpg_nonneg (sub_nonneg.mpr (hle k (Nat.lt_succ_self k))) ?_
      exact (commute_prefixProd_left k fun j hj ↦
          hcgg j (Nat.lt_succ_of_lt hj) k (Nat.lt_succ_self k)).sub_right
        (commute_prefixProd_left k fun j hj ↦
          (hcfg k (Nat.lt_succ_self k) j (Nat.lt_succ_of_lt hj)).symm)
    exact h1.trans h2

private lemma prefixProd_le_term {f : ℕ → (H →L[ℂ] H)} {k j : ℕ} (hjk : j < k)
    (hpc : ∀ i < k, IsPositiveContraction (f i))
    (hc : ∀ i < k, ∀ r < k, Commute (f i) (f r)) :
    prefixProd f k ≤ f j := by
  induction k with
  | zero => exact (Nat.not_lt_zero j hjk).elim
  | succ k ih =>
    rw [prefixProd_succ]
    have hpk_pc := isPositiveContraction_prefixProd k
      (fun i hi ↦ hpc i (Nat.lt_succ_of_lt hi))
      (fun i hi r hr ↦ hc i (Nat.lt_succ_of_lt hi) r (Nat.lt_succ_of_lt hr))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | hjk_eq
    · have hih := ih hlt (fun i hi ↦ hpc i (Nat.lt_succ_of_lt hi))
        (fun i hi r hr ↦ hc i (Nat.lt_succ_of_lt hi) r (Nat.lt_succ_of_lt hr))
      have hstep : prefixProd f k * f k ≤ prefixProd f k := by
        have hd : prefixProd f k - prefixProd f k * f k = prefixProd f k * (1 - f k) := by
          noncomm_ring
        rw [← sub_nonneg, hd]
        refine mul_nonneg_of_commute hpk_pc.nonneg (hpc k (Nat.lt_succ_self k)).one_sub.nonneg ?_
        exact (Commute.one_right _).sub_right
          (commute_prefixProd_left k fun i hi ↦
            hc i (Nat.lt_succ_of_lt hi) k (Nat.lt_succ_self k))
      exact hstep.trans hih
    · subst hjk_eq
      have hd : f j - prefixProd f j * f j = (1 - prefixProd f j) * f j := by noncomm_ring
      rw [← sub_nonneg, hd]
      refine mul_nonneg_of_commute hpk_pc.one_sub.nonneg (hpc j (Nat.lt_succ_self j)).nonneg ?_
      exact (Commute.one_left _).sub_left
        (commute_prefixProd_left j fun i hi ↦
          hc i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_self j))

private lemma commute_orderedKernelProj_of_commute {A : ℕ → (H →L[ℂ] H)}
    {T : H →L[ℂ] H} (hTsa : IsSelfAdjoint T)
    (k : ℕ) (hcomm : ∀ i < k, Commute T (A i)) :
    Commute T (orderedKernelProj A k) := by
  set P := orderedKernelProj A k
  have hPsa : IsSelfAdjoint P := (isStarProjection_orderedKernelProj A k).isSelfAdjoint
  have hinv : ∀ x : H, T (P x) ∈ orderedKernelSubspace A k := by
    intro x
    rw [mem_orderedKernelSubspace_iff]
    intro i hi
    have hAix : A i (P x) = 0 :=
      (mem_orderedKernelSubspace_iff A k (P x)).mp (Submodule.starProjection_apply_mem _ x) i hi
    calc
      A i (T (P x)) = (A i * T) (P x) := rfl
      _ = (T * A i) (P x) := by rw [(hcomm i hi).symm.eq]
      _ = T (A i (P x)) := rfl
      _ = 0 := by rw [hAix, map_zero]
  have hPTP : P * T * P = T * P := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (hinv x)
  have hPT : P * T = T * P := by
    calc
      P * T = star (T * P) := by rw [star_mul, hPsa.star_eq, hTsa.star_eq]
      _ = star (P * T * P) := by rw [hPTP]
      _ = P * T * P := by
        rw [star_mul, star_mul, hPsa.star_eq, hTsa.star_eq, mul_assoc]
      _ = T * P := hPTP
  exact hPT.symm

private lemma commuting_iteration_invariants (A : DiscretePOVM ℕ H)
    (hcomm : ∀ i j : ℕ, Commute (A.effects i) (A.effects j)) (m : ℕ) :
    (∀ i j : ℕ, Commute ((iteratedResidualTransform A m).effects (Sum.inl i))
      ((iteratedResidualTransform A m).effects (Sum.inl j))) ∧
    (∀ i j : ℕ, Commute ((iteratedResidualTransform A m).effects (Sum.inl i)) (A.effects j)) ∧
    (∀ k : ℕ, (iteratedResidualTransform A (m + 1)).effects (Sum.inl k) =
      (iteratedResidualTransform A m).effects (Sum.inl k) *
        prefixProd (fun j ↦ 1 - (iteratedResidualTransform A m).effects (Sum.inl j)) k) := by
  induction m with
  | zero =>
    refine ⟨hcomm, hcomm, fun k ↦ ?_⟩
    set A₀ := fun n : ℕ ↦ A.effects n
    have hR : ∀ r : ℕ, residualSeq A₀ r = prefixProd (fun j ↦ 1 - A₀ j) r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ihr =>
        have hcomm_r : Commute (residualSeq A₀ r) (1 - A₀ r) := by
          rw [ihr]
          exact commute_prefixProd_left r fun j _ ↦
            (Commute.one_right _).sub_right ((Commute.one_left _).sub_left (hcomm j r))
        rw [residualSeq_succ,
          conj_sqrt_eq_mul_of_commute
            (isPositiveContraction_residualSeq A.isPositiveContraction r).nonneg hcomm_r,
          ihr, prefixProd_succ]
    have hcomm_k : Commute (residualSeq A₀ k) (A₀ k) := by
      rw [hR k]
      exact commute_prefixProd_left k fun j _ ↦
        (Commute.one_left _).sub_left (hcomm j k)
    have hcomm_k' : Commute (prefixProd (fun j ↦ 1 - A₀ j) k) (A₀ k) := by
      rwa [hR k] at hcomm_k
    rw [iteratedResidualTransform_succ_inl, extractedSeq_def]
    change CFC.sqrt (residualSeq A₀ k) * A₀ k * CFC.sqrt (residualSeq A₀ k) =
      A₀ k * prefixProd (fun j ↦ 1 - A₀ j) k
    rw [conj_sqrt_eq_mul_of_commute
        (isPositiveContraction_residualSeq A.isPositiveContraction k).nonneg hcomm_k,
      hR k]
    exact hcomm_k'.eq
  | succ m ih =>
    obtain ⟨ih_mm, ih_mA, ih_step⟩ := ih
    set Am := fun n : ℕ ↦ (iteratedResidualTransform A m).effects (Sum.inl n)
    set Am1 := fun n : ℕ ↦ (iteratedResidualTransform A (m + 1)).effects (Sum.inl n)
    have hAm1_pc : ∀ n : ℕ, IsPositiveContraction (Am1 n) := fun n ↦
      (iteratedResidualTransform A (m + 1)).isPositiveContraction (Sum.inl n)
    have h1_mA : ∀ i j : ℕ, Commute (Am1 i) (A.effects j) := by
      intro i j
      change Commute ((iteratedResidualTransform A (m + 1)).effects (Sum.inl i)) (A.effects j)
      rw [ih_step i]
      refine (ih_mA i j).mul_left (commute_prefixProd_left i fun r _ ↦ ?_)
      exact (Commute.one_left _).sub_left (ih_mA r j)
    have h1_mm : ∀ i j : ℕ, Commute (Am1 i) (Am1 j) := by
      intro i j
      change Commute ((iteratedResidualTransform A (m + 1)).effects (Sum.inl i))
        ((iteratedResidualTransform A (m + 1)).effects (Sum.inl j))
      rw [ih_step i, ih_step j]
      refine Commute.mul_left ?_ ?_
      · refine (ih_mm i j).mul_right (commute_prefixProd_right j fun s _ ↦ ?_)
        exact (Commute.one_right _).sub_right (ih_mm i s)
      · refine commute_prefixProd_left i fun r _ ↦ ?_
        refine ((Commute.one_left _).sub_left (ih_mm r j)).mul_right
          (commute_prefixProd_right j fun s _ ↦ ?_)
        exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (ih_mm r s))
    refine ⟨h1_mm, h1_mA, fun k ↦ ?_⟩
    have hR : ∀ r : ℕ, residualSeq Am1 r = prefixProd (fun j ↦ 1 - Am1 j) r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ihr =>
        have hcomm_r : Commute (residualSeq Am1 r) (1 - Am1 r) := by
          rw [ihr]
          exact commute_prefixProd_left r fun j _ ↦
            (Commute.one_right _).sub_right ((Commute.one_left _).sub_left (h1_mm j r))
        rw [residualSeq_succ,
          conj_sqrt_eq_mul_of_commute (isPositiveContraction_residualSeq hAm1_pc r).nonneg hcomm_r,
          ihr, prefixProd_succ]
    have hcomm_k : Commute (residualSeq Am1 k) (Am1 k) := by
      rw [hR k]
      exact commute_prefixProd_left k fun j _ ↦
        (Commute.one_left _).sub_left (h1_mm j k)
    have hcomm_k' : Commute (prefixProd (fun j ↦ 1 - Am1 j) k) (Am1 k) := by
      rwa [hR k] at hcomm_k
    rw [iteratedResidualTransform_succ_inl, extractedSeq_def]
    change CFC.sqrt (residualSeq Am1 k) * Am1 k * CFC.sqrt (residualSeq Am1 k) =
      Am1 k * prefixProd (fun j ↦ 1 - Am1 j) k
    rw [conj_sqrt_eq_mul_of_commute (isPositiveContraction_residualSeq hAm1_pc k).nonneg hcomm_k,
      hR k]
    exact hcomm_k'.eq

private lemma commuting_collapsed_properties (A : DiscretePOVM ℕ H)
    (hcomm : ∀ i j : ℕ, Commute (A.effects i) (A.effects j)) :
    (∀ r j : ℕ, Commute (orderedKernelProj A.effects r) (A.effects j)) ∧
    (∀ r m n : ℕ, Commute (orderedKernelProj A.effects r)
      ((iteratedResidualTransform A m).effects (Sum.inl n))) ∧
    (∀ n : ℕ, collapsedEffect A.effects n = A.effects n * orderedKernelProj A.effects n) ∧
    (∀ j m n : ℕ, Commute (collapsedEffect A.effects j)
      ((iteratedResidualTransform A m).effects (Sum.inl n))) ∧
    (∀ i j : ℕ, Commute (collapsedEffect A.effects i) (collapsedEffect A.effects j)) := by
  have hPA : ∀ r j : ℕ, Commute (orderedKernelProj A.effects r) (A.effects j) := fun r j ↦
    (commute_orderedKernelProj_of_commute (A.isSelfAdjoint j) r fun i _ ↦ hcomm j i).symm
  have hPAm : ∀ r m n : ℕ, Commute (orderedKernelProj A.effects r)
      ((iteratedResidualTransform A m).effects (Sum.inl n)) := by
    intro r m n
    have hpc := (iteratedResidualTransform A m).isPositiveContraction (Sum.inl n)
    exact (commute_orderedKernelProj_of_commute hpc.isSelfAdjoint r
      fun i _ ↦ (commuting_iteration_invariants A hcomm m).2.1 n i).symm
  have hPP : ∀ r s : ℕ,
      Commute (orderedKernelProj A.effects r) (orderedKernelProj A.effects s) := by
    intro r s
    rcases le_total r s with hrs | hsr
    · rw [Commute, SemiconjBy, orderedKernelProj_comp_of_le A.effects hrs,
        orderedKernelProj_comp_of_ge A.effects hrs]
    · rw [Commute, SemiconjBy, orderedKernelProj_comp_of_ge A.effects hsr,
        orderedKernelProj_comp_of_le A.effects hsr]
  have hB_eq : ∀ n : ℕ, collapsedEffect A.effects n =
      A.effects n * orderedKernelProj A.effects n := by
    intro n
    have hPn := isStarProjection_orderedKernelProj A.effects n
    calc
      collapsedEffect A.effects n =
          (orderedKernelProj A.effects n * A.effects n) * orderedKernelProj A.effects n := rfl
      _ = (A.effects n * orderedKernelProj A.effects n) * orderedKernelProj A.effects n := by
        rw [(hPA n n).eq]
      _ = A.effects n * (orderedKernelProj A.effects n * orderedKernelProj A.effects n) := by
        simp only [mul_assoc]
      _ = A.effects n * orderedKernelProj A.effects n := by rw [hPn.isIdempotentElem.eq]
  refine ⟨hPA, hPAm, hB_eq, ?_, ?_⟩
  · intro j m n
    rw [hB_eq j]
    exact ((commuting_iteration_invariants A hcomm m).2.1 n j).symm.mul_left (hPAm j m n)
  · intro i j
    rw [hB_eq i, hB_eq j]
    exact ((hcomm i j).mul_right (hPA j i).symm).mul_left ((hPA i j).mul_right (hPP i j))

private lemma commuting_sandwich_bounds (A : DiscretePOVM ℕ H)
    (hcomm : ∀ i j : ℕ, Commute (A.effects i) (A.effects j)) :
    (∀ m n : ℕ,
      (iteratedResidualTransform A m).effects (Sum.inl n) ≤ A.effects n) ∧
    (∀ m n : ℕ,
      collapsedEffect A.effects n ≤ (iteratedResidualTransform A m).effects (Sum.inl n)) := by
  obtain ⟨hPA, hPAm, hB_eq, hB_Am, _⟩ := commuting_collapsed_properties A hcomm
  have hAm_le_A : ∀ m n : ℕ,
      (iteratedResidualTransform A m).effects (Sum.inl n) ≤ A.effects n := by
    intro m
    induction m with
    | zero => intro n; exact le_rfl
    | succ m ih =>
      intro n
      have hpc : ∀ j : ℕ, IsPositiveContraction
          ((iteratedResidualTransform A m).effects (Sum.inl j)) := fun j ↦
        (iteratedResidualTransform A m).isPositiveContraction (Sum.inl j)
      have hprod_pc := isPositiveContraction_prefixProd n
        (fun j _ ↦ (hpc j).one_sub)
        (fun i _ j _ ↦ (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
          ((commuting_iteration_invariants A hcomm m).1 i j)))
      have hle_m : (iteratedResidualTransform A (m + 1)).effects (Sum.inl n) ≤
          (iteratedResidualTransform A m).effects (Sum.inl n) := by
        have hd : (iteratedResidualTransform A m).effects (Sum.inl n) -
            (iteratedResidualTransform A (m + 1)).effects (Sum.inl n) =
            (iteratedResidualTransform A m).effects (Sum.inl n) *
              (1 - prefixProd (fun j ↦
                1 - (iteratedResidualTransform A m).effects (Sum.inl j)) n) := by
          rw [(commuting_iteration_invariants A hcomm m).2.2 n]; noncomm_ring
        rw [← sub_nonneg, hd]
        refine mul_nonneg_of_commute (hpc n).nonneg hprod_pc.one_sub.nonneg ?_
        refine (Commute.one_right _).sub_right (commute_prefixProd_right n fun j _ ↦ ?_)
        exact (Commute.one_right _).sub_right ((commuting_iteration_invariants A hcomm m).1 n j)
      exact hle_m.trans (ih n)
  refine ⟨hAm_le_A, fun m ↦ ?_⟩
  induction m with
  | zero =>
    intro n
    have hd : A.effects n - collapsedEffect A.effects n =
        A.effects n * (1 - orderedKernelProj A.effects n) := by
      rw [hB_eq n]; noncomm_ring
    change collapsedEffect A.effects n ≤ A.effects n
    rw [← sub_nonneg, hd]
    exact mul_nonneg_of_commute (A.nonneg n)
      (IsPositiveContraction.of_isStarProjection
        (isStarProjection_orderedKernelProj A.effects n)).one_sub.nonneg
      ((Commute.one_right _).sub_right (hPA n n).symm)
  | succ m ih =>
    intro n
    have hpc : ∀ j : ℕ, IsPositiveContraction
        ((iteratedResidualTransform A m).effects (Sum.inl j)) := fun j ↦
      (iteratedResidualTransform A m).isPositiveContraction (Sum.inl j)
    have hprod_pc := isPositiveContraction_prefixProd n
      (fun j _ ↦ (hpc j).one_sub)
      (fun i _ j _ ↦ (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
        ((commuting_iteration_invariants A hcomm m).1 i j)))
    have hB_fix : collapsedEffect A.effects n *
        prefixProd (fun j ↦ 1 - (iteratedResidualTransform A m).effects (Sum.inl j)) n =
        collapsedEffect A.effects n := by
      have hPn_fix : orderedKernelProj A.effects n *
          prefixProd (fun j ↦ 1 - (iteratedResidualTransform A m).effects (Sum.inl j)) n =
          orderedKernelProj A.effects n := by
        have hcomm_Pn : Commute (orderedKernelProj A.effects n)
            (prefixProd (fun j ↦ 1 - (iteratedResidualTransform A m).effects (Sum.inl j)) n) :=
          commute_prefixProd_right n fun j _ ↦ (Commute.one_right _).sub_right (hPAm n m j)
        rw [hcomm_Pn.eq]
        ext y
        have hmem : orderedKernelProj A.effects n y ∈ orderedKernelSubspace A.effects n :=
          Submodule.starProjection_apply_mem _ y
        have hterm : ∀ j < n,
            (1 - (iteratedResidualTransform A m).effects (Sum.inl j))
              (orderedKernelProj A.effects n y) = orderedKernelProj A.effects n y := by
          intro j hj
          have hAj0 : A.effects j (orderedKernelProj A.effects n y) = 0 :=
            (mem_orderedKernelSubspace_iff A.effects n _).mp hmem j hj
          have hAmj0 : (iteratedResidualTransform A m).effects (Sum.inl j)
              (orderedKernelProj A.effects n y) = 0 :=
            eq_zero_of_nonneg_of_re_inner_eq_zero (hpc j).nonneg
              (le_antisymm
                ((re_inner_le_of_le (hAm_le_A m j) (orderedKernelProj A.effects n y)).trans
                  (by rw [hAj0, inner_zero_left, map_zero]))
                (re_inner_nonneg_of_nonneg (hpc j).nonneg (orderedKernelProj A.effects n y)))
          rw [sub_apply, one_apply_eq_self, hAmj0, sub_zero]
        have hfix_vec : ∀ r ≤ n,
            (prefixProd (fun j ↦ 1 - (iteratedResidualTransform A m).effects (Sum.inl j)) r)
              (orderedKernelProj A.effects n y) = orderedKernelProj A.effects n y := by
          intro r
          induction r with
          | zero => intro _; rfl
          | succ r ihr =>
            intro hrn
            rw [prefixProd_succ]
            change (prefixProd _ r) ((1 - (iteratedResidualTransform A m).effects (Sum.inl r))
              (orderedKernelProj A.effects n y)) = orderedKernelProj A.effects n y
            rw [hterm r (Nat.lt_of_succ_le hrn)]
            exact ihr (Nat.le_of_succ_le hrn)
        exact hfix_vec n le_rfl
      calc
        collapsedEffect A.effects n *
            prefixProd (fun j ↦ 1 - (iteratedResidualTransform A m).effects (Sum.inl j)) n =
            (A.effects n * orderedKernelProj A.effects n) *
              prefixProd (fun j ↦ 1 - (iteratedResidualTransform A m).effects (Sum.inl j)) n := by
          rw [hB_eq n]
        _ = A.effects n * (orderedKernelProj A.effects n *
              prefixProd (fun j ↦ 1 - (iteratedResidualTransform A m).effects (Sum.inl j)) n) := by
          simp only [mul_assoc]
        _ = A.effects n * orderedKernelProj A.effects n := by rw [hPn_fix]
        _ = collapsedEffect A.effects n := (hB_eq n).symm
    have hd : (iteratedResidualTransform A (m + 1)).effects (Sum.inl n) -
        collapsedEffect A.effects n =
        ((iteratedResidualTransform A m).effects (Sum.inl n) - collapsedEffect A.effects n) *
          prefixProd (fun j ↦ 1 - (iteratedResidualTransform A m).effects (Sum.inl j)) n := by
      conv_lhs => rw [(commuting_iteration_invariants A hcomm m).2.2 n, ← hB_fix]
      rw [← sub_mul]
    rw [← sub_nonneg, hd]
    refine mul_nonneg_of_commute (sub_nonneg.mpr (ih n)) hprod_pc.nonneg ?_
    refine commute_prefixProd_right n fun j _ ↦ ?_
    exact ((Commute.one_right _).sub_right
      ((commuting_iteration_invariants A hcomm m).1 n j)).sub_left
      ((Commute.one_right _).sub_right (hB_Am n m j))

private lemma commuting_prefixProd_ker (A : DiscretePOVM ℕ H)
    (hcomm : ∀ i j : ℕ, Commute (A.effects i) (A.effects j)) (k : ℕ) :
    (1 - prefixProd (fun j ↦ 1 - collapsedEffect A.effects j) k).ker =
      orderedKernelSubspace A.effects k := by
  obtain ⟨hPA, _, hB_eq, _, hB_B⟩ := commuting_collapsed_properties A hcomm
  have hB_pc := isPositiveContraction_collapsedEffect A.isPositiveContraction
  set Q := prefixProd (fun j ↦ 1 - collapsedEffect A.effects j) k
  ext z
  rw [LinearMap.mem_ker, mem_orderedKernelSubspace_iff]
  change z - Q z = 0 ↔ ∀ j < k, A.effects j z = 0
  rw [sub_eq_zero]
  constructor
  · intro hQz
    have hBj0 : ∀ j < k, collapsedEffect A.effects j z = 0 := by
      intro j hj
      have hQ_le_1Bj : Q ≤ 1 - collapsedEffect A.effects j :=
        prefixProd_le_term hj (fun i _ ↦ (hB_pc i).one_sub)
          (fun i _ r _ ↦ (Commute.one_left _).sub_left
            ((Commute.one_right _).sub_right (hB_B i r)))
      have hre_le := re_inner_le_of_le hQ_le_1Bj z
      rw [← hQz, sub_apply, one_apply_eq_self, inner_sub_left, map_sub] at hre_le
      have hre0 : RCLike.re ⟪collapsedEffect A.effects j z, z⟫_ℂ = 0 :=
        le_antisymm (by linarith) (re_inner_nonneg_of_nonneg (hB_pc j).nonneg z)
      exact eq_zero_of_nonneg_of_re_inner_eq_zero (hB_pc j).nonneg hre0
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ihj =>
      have hz_Fj : z ∈ orderedKernelSubspace A.effects j :=
        (mem_orderedKernelSubspace_iff A.effects j z).mpr fun i hij ↦ ihj i hij (hij.trans hj)
      have hPjz : orderedKernelProj A.effects j z = z :=
        Submodule.starProjection_eq_self_iff.mpr hz_Fj
      calc
        A.effects j z = A.effects j (orderedKernelProj A.effects j z) := by rw [hPjz]
        _ = (A.effects j * orderedKernelProj A.effects j) z := rfl
        _ = collapsedEffect A.effects j z := by rw [hB_eq j]
        _ = 0 := hBj0 j hj
  · intro hall
    have hterm : ∀ j < k, (1 - collapsedEffect A.effects j) z = z := by
      intro j hj
      have hBj0 : collapsedEffect A.effects j z = 0 := by
        rw [hB_eq j]
        rw [← (hPA j j).eq]
        change orderedKernelProj A.effects j (A.effects j z) = 0
        rw [hall j hj, map_zero]
      rw [sub_apply, one_apply_eq_self, hBj0, sub_zero]
    have hfix_r : ∀ r ≤ k,
        (prefixProd (fun j ↦ 1 - collapsedEffect A.effects j) r) z = z := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ihr =>
        intro hrk
        rw [prefixProd_succ]
        change (prefixProd _ r) ((1 - collapsedEffect A.effects r) z) = z
        rw [hterm r (Nat.lt_of_succ_le hrk)]
        exact ihr (Nat.le_of_succ_le hrk)
    exact (hfix_r k le_rfl).symm

private lemma commuting_iterated_le_prefixProd_pow (A : DiscretePOVM ℕ H)
    (hcomm : ∀ i j : ℕ, Commute (A.effects i) (A.effects j)) (k m : ℕ) :
    (iteratedResidualTransform A m).effects (Sum.inl k) ≤
      (prefixProd (fun j ↦ 1 - collapsedEffect A.effects j) k) ^ m := by
  obtain ⟨_, _, _, hB_Am, hB_B⟩ := commuting_collapsed_properties A hcomm
  obtain ⟨_, hB_le_Am⟩ := commuting_sandwich_bounds A hcomm
  have hB_pc := isPositiveContraction_collapsedEffect A.isPositiveContraction
  let Q := prefixProd (fun j ↦ 1 - collapsedEffect A.effects j) k
  have hQ_pc : IsPositiveContraction Q :=
    isPositiveContraction_prefixProd k (fun j _ ↦ (hB_pc j).one_sub)
      (fun i _ j _ ↦ (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hB_B i j)))
  have hQ_comm : ∀ n : ℕ,
      Commute Q ((iteratedResidualTransform A n).effects (Sum.inl k)) := fun n ↦
    commute_prefixProd_left k fun j _ ↦ (Commute.one_left _).sub_left (hB_Am j n k)
  have hstep_Q : ∀ n : ℕ,
      (iteratedResidualTransform A (n + 1)).effects (Sum.inl k) ≤
        (iteratedResidualTransform A n).effects (Sum.inl k) * Q := by
    intro n
    rw [(commuting_iteration_invariants A hcomm n).2.2 k]
    have hpl := prefixProd_le_prefixProd k
      (fun j _ ↦ ((iteratedResidualTransform A n).isPositiveContraction (Sum.inl j)).one_sub.nonneg)
      (fun j _ ↦ (hB_pc j).one_sub.nonneg)
      (fun j _ ↦ sub_le_sub_left (hB_le_Am n j) 1)
      (fun i _ j _ ↦ (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
        ((commuting_iteration_invariants A hcomm n).1 i j)))
      (fun i _ j _ ↦ (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
        (hB_B i j)))
      (fun i _ j _ ↦ (Commute.one_left _).sub_left ((Commute.one_right _).sub_right
        (hB_Am j n i).symm))
    have hd : (iteratedResidualTransform A n).effects (Sum.inl k) * Q -
        (iteratedResidualTransform A n).effects (Sum.inl k) *
          prefixProd (fun j ↦ 1 - (iteratedResidualTransform A n).effects (Sum.inl j)) k =
        (iteratedResidualTransform A n).effects (Sum.inl k) *
          (Q - prefixProd (fun j ↦ 1 - (iteratedResidualTransform A n).effects (Sum.inl j)) k) := by
      noncomm_ring
    rw [← sub_nonneg, hd]
    refine mul_nonneg_of_commute
      ((iteratedResidualTransform A n).isPositiveContraction (Sum.inl k)).nonneg
      (sub_nonneg.mpr hpl) ?_
    refine (hQ_comm n).symm.sub_right (commute_prefixProd_right k fun j _ ↦ ?_)
    exact (Commute.one_right _).sub_right ((commuting_iteration_invariants A hcomm n).1 k j)
  change (iteratedResidualTransform A m).effects (Sum.inl k) ≤ Q ^ m
  induction m with
  | zero =>
    rw [pow_zero]
    exact ((iteratedResidualTransform A 0).isPositiveContraction (Sum.inl k)).le_one
  | succ m ih =>
    have h1 : (iteratedResidualTransform A m).effects (Sum.inl k) * Q ≤ Q ^ m * Q := by
      have hd : Q ^ m * Q - (iteratedResidualTransform A m).effects (Sum.inl k) * Q =
          (Q ^ m - (iteratedResidualTransform A m).effects (Sum.inl k)) * Q := by noncomm_ring
      rw [← sub_nonneg, hd]
      exact mul_nonneg_of_commute (sub_nonneg.mpr ih) hQ_pc.nonneg
        (((Commute.refl Q).pow_left m).sub_left (hQ_comm m).symm)
    exact (hstep_Q m).trans (by rwa [← pow_succ] at h1)

/-- Proposition 3.3 (`prop:3-3`): if the effects `A_0, A_1, …` of an ordered POVM `A` pairwise
commute, then for every `k : ℕ`, the `k`-th original coordinate `A^{(m)}_k` converges strongly
as `m → ∞` to `P_k A_k P_k = collapsedEffect A.effects k`, where `P_k` is the orthogonal
projection onto `⋂_{j < k} \ker A_j`. -/
theorem tendsto_iteratedResidualTransform_of_commute (A : DiscretePOVM ℕ H)
    (hcomm : ∀ i j : ℕ, Commute (A.effects i) (A.effects j)) (k : ℕ) (x : H) :
    Tendsto (fun m : ℕ ↦ (iteratedResidualTransform A m).effects (Sum.inl k) x)
      atTop (𝓝 (collapsedEffect A.effects k x)) := by
  obtain ⟨_, _, hB_eq, _, hB_B⟩ := commuting_collapsed_properties A hcomm
  obtain ⟨hAm_le_A, hB_le_Am⟩ := commuting_sandwich_bounds A hcomm
  have hB_pc := isPositiveContraction_collapsedEffect A.isPositiveContraction
  let Q := prefixProd (fun j ↦ 1 - collapsedEffect A.effects j) k
  have hQ_pc : IsPositiveContraction Q :=
    isPositiveContraction_prefixProd k (fun j _ ↦ (hB_pc j).one_sub)
      (fun i _ j _ ↦ (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hB_B i j)))
  let Pk := orderedKernelProj A.effects k
  let y := x - Pk x
  have hy_orth : y ∈ (orderedKernelSubspace A.effects k)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal x
  have hy_ker_orth : y ∈ (1 - Q).kerᗮ := by
    rw [commuting_prefixProd_ker A hcomm k]
    exact hy_orth
  have hQ_proj_y : (1 - Q).ker.starProjection y = 0 :=
    sub_eq_self.mp ((Submodule.starProjection_orthogonal_val y).symm.trans
      (Submodule.starProjection_eq_self_iff.mpr hy_ker_orth))
  have hQpow_y : Tendsto (fun m : ℕ ↦ (Q ^ m) y) atTop (𝓝 0) := by
    have ht := ContinuousLinearMap.tendsto_pow_ker_one_sub_starProjection
      hQ_pc.nonneg hQ_pc.le_one y
    rwa [hQ_proj_y] at ht
  have hAmy_zero : Tendsto
      (fun m : ℕ ↦ (iteratedResidualTransform A m).effects (Sum.inl k) y) atTop (𝓝 0) :=
    tendsto_apply_zero_of_le_pow
      (fun m ↦ (iteratedResidualTransform A m).isPositiveContraction (Sum.inl k))
      (commuting_iterated_le_prefixProd_pow A hcomm k) hQpow_y
  have hAmPk_eq : ∀ m : ℕ,
      (iteratedResidualTransform A m).effects (Sum.inl k) (Pk x) =
        collapsedEffect A.effects k x := by
    intro m
    have hle1 : RCLike.re
        ⟪((iteratedResidualTransform A m).effects (Sum.inl k) - collapsedEffect A.effects k) (Pk x),
          Pk x⟫_ℂ ≤
        RCLike.re ⟪(A.effects k - collapsedEffect A.effects k) (Pk x), Pk x⟫_ℂ :=
      re_inner_le_of_le (sub_le_sub_right (hAm_le_A m k) _) (Pk x)
    have h0_rhs : (A.effects k - collapsedEffect A.effects k) (Pk x) = 0 := by
      have hPk_idem : Pk (Pk x) = Pk x :=
        congrArg (fun f : H →L[ℂ] H ↦ f x)
          (isStarProjection_orderedKernelProj A.effects k).isIdempotentElem
      rw [sub_apply, hB_eq k]
      change A.effects k (Pk x) - A.effects k (Pk (Pk x)) = 0
      rw [hPk_idem, sub_self]
    rw [h0_rhs, inner_zero_left, map_zero] at hle1
    have hre0 : RCLike.re
        ⟪((iteratedResidualTransform A m).effects (Sum.inl k) - collapsedEffect A.effects k) (Pk x),
          Pk x⟫_ℂ = 0 :=
      le_antisymm hle1 (re_inner_nonneg_of_nonneg (sub_nonneg.mpr (hB_le_Am m k)) (Pk x))
    have hsub0 := eq_zero_of_nonneg_of_re_inner_eq_zero (sub_nonneg.mpr (hB_le_Am m k)) hre0
    rw [sub_apply, sub_eq_zero] at hsub0
    have hBPk : collapsedEffect A.effects k (Pk x) = collapsedEffect A.effects k x := by
      have hPk_idem : Pk (Pk x) = Pk x :=
        congrArg (fun f : H →L[ℂ] H ↦ f x)
          (isStarProjection_orderedKernelProj A.effects k).isIdempotentElem
      rw [collapsedEffect_def]
      change Pk (A.effects k (Pk (Pk x))) = Pk (A.effects k (Pk x))
      rw [hPk_idem]
    exact hsub0.trans hBPk
  have hsplit : (fun m : ℕ ↦ (iteratedResidualTransform A m).effects (Sum.inl k) x) =
      fun m ↦ collapsedEffect A.effects k x +
        (iteratedResidualTransform A m).effects (Sum.inl k) y := by
    ext m
    have hx_eq : x = Pk x + y := (add_sub_cancel (Pk x) x).symm
    conv_lhs => rw [hx_eq, map_add, hAmPk_eq m]
  rw [hsplit]
  simpa using tendsto_const_nhds.add hAmy_zero

private lemma hasSum_sum_elim {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {g : α → M} {h : β → M} {a b : M}
    (hg : HasSum g a) (hh : HasSum h b) : HasSum (Sum.elim g h) (a + b) := by
  have hg' : HasSum (Sum.elim g (fun _ : β ↦ (0 : M))) a := by
    refine (Function.Injective.hasSum_iff (β := α ⊕ β) Sum.inl_injective ?_).mp hg
    rintro (i | j) hne
    · exact (hne ⟨i, rfl⟩).elim
    · rfl
  have hh' : HasSum (Sum.elim (fun _ : α ↦ (0 : M)) h) b := by
    refine (Function.Injective.hasSum_iff (β := α ⊕ β) Sum.inr_injective ?_).mp hh
    rintro (i | j) hne
    · rfl
    · exact (hne ⟨j, rfl⟩).elim
  have hsum := hg'.add hh'
  have heq : (fun idx : α ⊕ β ↦
      Sum.elim g (fun _ : β ↦ (0 : M)) idx + Sum.elim (fun _ : α ↦ (0 : M)) h idx) =
      Sum.elim g h := by
    ext (i | j) <;> simp
  rwa [heq] at hsum

/-- Corollary 3.4 (`cor:3-4`): in the commuting case, the finite-coordinate limits `B_k = P_k A_k
P_k` together with the escape effect `B_∞ = 1 - ∑_{k ≥ 0} B_k` form the collapsed limiting POVM
`collapseMap A`. -/
theorem commuting_collapsed_limit_povm (A : DiscretePOVM ℕ H)
    (hcomm : ∀ i j : ℕ, Commute (A.effects i) (A.effects j)) :
    (∀ (k : ℕ) (x : H),
      Tendsto (fun m : ℕ ↦ (iteratedResidualTransform A m).effects (Sum.inl k) x)
        atTop (𝓝 ((collapseMap A).effects (Sum.inl k) x))) ∧
    (∀ x : H, (collapseMap A).effects (Sum.inr 0) x =
      x - ∑' k : ℕ, (collapseMap A).effects (Sum.inl k) x) ∧
    (∀ x : H, HasSum (fun idx : ℕ ⊕ Fin 1 ↦ (collapseMap A).effects idx x) x) := by
  refine ⟨fun k x ↦ tendsto_iteratedResidualTransform_of_commute A hcomm k x, fun x ↦ ?_,
    (collapseMap A).hasSum_id⟩
  have hsum := hasSum_collapsedEffect_add_collapsedEscape A x
  have hleft : HasSum (fun k : ℕ ↦ (collapseMap A).effects (Sum.inl k) x)
      (x - (collapseMap A).effects (Sum.inr 0) x) := by
    have hsumm := summable_apply_of_sum_le_one
      (fun k ↦ (isPositiveContraction_collapsedEffect A.isPositiveContraction k).nonneg)
      (sum_collapsedEffect_le_one A.isPositiveContraction) x
    have hsplit : HasSum (fun k : ℕ ↦ collapsedEffect A.effects k x)
        (∑' k : ℕ, collapsedEffect A.effects k x) := hsumm.hasSum
    have hright : HasSum (fun _ : Fin 1 ↦ collapsedEscape A x) (collapsedEscape A x) := by
      simp
    have htot' : HasSum (fun idx : ℕ ⊕ Fin 1 ↦
        Sum.elim (collapsedEffect A.effects) (fun _ ↦ collapsedEscape A) idx x)
        ((∑' k : ℕ, collapsedEffect A.effects k x) + collapsedEscape A x) := by
      have helim : (fun idx : ℕ ⊕ Fin 1 ↦
          Sum.elim (collapsedEffect A.effects) (fun _ ↦ collapsedEscape A) idx x) =
          Sum.elim (fun k : ℕ ↦ collapsedEffect A.effects k x)
            (fun _ : Fin 1 ↦ collapsedEscape A x) := by
        ext (k | j) <;> rfl
      rw [helim]
      exact hasSum_sum_elim hsplit hright
    have heq := htot'.unique hsum
    rwa [eq_sub_of_add_eq heq] at hsplit
  have h1 : (∑' k : ℕ, (collapseMap A).effects (Sum.inl k) x) +
      (collapseMap A).effects (Sum.inr 0) x = x :=
    add_eq_of_eq_sub hleft.tsum_eq
  exact eq_sub_of_add_eq' h1

end CommutingCase

end Papers.arxiv_2605_17592
