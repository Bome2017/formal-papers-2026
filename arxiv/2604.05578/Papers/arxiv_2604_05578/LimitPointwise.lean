/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.LimitPerturbation

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Pointwise Dirichlet Boundary Lemma (`[BBI2, Lemma 5.3 and Remark 5.4]`)

Proves `Lemma pointwise` from Section 7.1 of `arXiv:2604.05578`: under the uniform exterior sphere
condition `\eqref{h.3}`, coefficient regularity and nonnegativity `\eqref{h.1}`–`\eqref{h.2}`,
`\eqref{non-negative}`, boundary regularity `\eqref{h.4}`–`\eqref{h.6}`, and boundary ellipticity
`\eqref{b-positive}`, every weak viscosity subsolution (resp. supersolution) of `(D_0)` satisfies
the Dirichlet boundary condition pointwise (`u^* ≤ β(·, 0)` and `β(·, 0) ≤ u_*` on `frontier Ω`).

## Main declarations

* `Papers.«arxiv-2604.05578».limit_weak_subsolution_le_boundary`: weak viscosity subsolution of
  `(D_0)` satisfies `uscEnvelope (closure Ω) u x ≤ β (rowVecToThin x 0)` on `frontier Ω`.
* `Papers.«arxiv-2604.05578».limit_boundary_le_weak_supersolution`: weak viscosity supersolution of
  `(D_0)` satisfies `β (rowVecToThin x 0) ≤ lscEnvelope (closure Ω) u x` on `frontier Ω`.
* `Papers.«arxiv-2604.05578».isLimitWeakViscositySubsolution_implies_classical`,
  `Papers.«arxiv-2604.05578».isLimitWeakViscositySupersolution_implies_classical`:
  weak-to-classical viscosity Dirichlet implications (`Lemma pointwise`, `\label{pointwise}`).

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`
(`arXiv:2604.05578v1`), Section 7.1 (`\label{pointwise}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

section ExteriorSphereBarrier

private lemma norm_sub_sq_gt_of_exterior_ball {N : ℕ} {Ω : Set (SpatialVec N)}
    {x₀ ν : SpatialVec N} (hν : ‖ν‖ = 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hdisj : Disjoint (Metric.ball (x₀ + r₀ • ν) r₀) Ω) {x : SpatialVec N}
    (hx : x ∈ closure Ω) :
    let r₁ : ℝ := r₀ / 2
    let y₁ : SpatialVec N := x₀ + r₁ • ν
    r₁ ^ 2 + (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 ≤ ‖x - y₁‖ ^ 2 := by
  intro r₁ y₁
  let y₀ : SpatialVec N := x₀ + r₀ • ν
  have hdisj_cl : Disjoint (Metric.ball y₀ r₀) (closure Ω) :=
    hdisj.symm.closure_left isOpen_ball |>.symm
  have hx_not : x ∉ Metric.ball y₀ r₀ := Set.disjoint_right.mp hdisj_cl hx
  have hr₀_le : r₀ ≤ ‖x - y₀‖ := by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx_not; exact hx_not
  have hr₀_sq : r₀ ^ 2 ≤ ‖x - y₀‖ ^ 2 := pow_le_pow_left₀ hr₀.le hr₀_le 2
  have hdiff : y₀ - y₁ = r₁ • ν := by
    dsimp [y₀, y₁, r₁]; rw [add_sub_add_left_eq_sub, ← sub_smul]; ring_nf
  have hx₀_diff : x₀ - y₁ = -(r₁ • ν) := by dsimp [y₁]; abel
  have hnorm_νsq : ‖r₁ • ν‖ ^ 2 = r₁ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hr₀).le, hν, mul_one]
  have hpara := parallelogram_law_with_norm ℝ (x - y₁) (r₁ • ν)
  have hadd : (x - y₁) + r₁ • ν = x - x₀ := by simp only [y₁]; abel
  have hsub : (x - y₁) - r₁ • ν = x - y₀ := by simp only [y₀, y₁, r₁]; module
  rw [hadd, hsub, hnorm_νsq] at hpara
  have hr₀_sq_eq : r₀ ^ 2 = 4 * r₁ ^ 2 := by dsimp [r₁]; ring
  nlinarith

private lemma exterior_barrier_contDiffOn {N : ℕ} (r₁ : ℝ) (y₁ : SpatialVec N) (k : ℕ) :
    ContDiffOn ℝ 2 (fun x : SpatialVec N ↦ 1 - (r₁ ^ 2) ^ k / (‖x - y₁‖ ^ 2) ^ k)
      {x : SpatialVec N | x ≠ y₁} := by
  have hsq : ContDiff ℝ 2 (fun x : SpatialVec N ↦ ‖x - y₁‖ ^ 2) := by
    have hsub : ContDiff ℝ 2 (fun x : SpatialVec N ↦ x - y₁) := contDiff_id.sub contDiff_const
    simpa only [real_inner_self_eq_norm_sq] using hsub.inner ℝ hsub
  refine contDiffOn_const.sub (contDiffOn_const.div (hsq.pow k).contDiffOn fun x hx ↦ ?_)
  exact pow_ne_zero k (pow_ne_zero 2 (norm_pos_iff.mpr (sub_ne_zero.mpr hx)).ne')

private lemma hasFDerivAt_norm_sq_sub_dual {N : ℕ} (y₁ x : SpatialVec N) :
    HasFDerivAt (fun z : SpatialVec N ↦ ‖z - y₁‖ ^ 2)
      (InnerProductSpace.toDual ℝ (SpatialVec N) ((2 : ℝ) • (x - y₁))) x := by
  have h0 : HasFDerivAt (fun z : SpatialVec N ↦ ‖z - y₁‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (x - y₁)) x := by
    simpa [ContinuousLinearMap.comp_id] using ((hasFDerivAt_id x).sub_const y₁).norm_sq
  refine h0.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [innerSL_apply_apply]

private lemma gradient_exterior_barrier {N : ℕ} {r₁ : ℝ} {y₁ x : SpatialVec N} (hx : x ≠ y₁)
    (k : ℕ) :
    ∇ (fun z : SpatialVec N ↦ 1 - (r₁ ^ 2) ^ k / (‖z - y₁‖ ^ 2) ^ k) x =
      (2 * (k : ℝ) * (r₁ ^ 2) ^ k / (‖x - y₁‖ ^ 2) ^ (k + 1)) • (x - y₁) := by
  have hnsq : ‖x - y₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr (sub_ne_zero.mpr hx)).ne'
  have hsq : HasGradientAt (fun z : SpatialVec N ↦ ‖z - y₁‖ ^ 2) ((2 : ℝ) • (x - y₁)) x :=
    hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_norm_sq_sub_dual y₁ x)
  rcases k with _ | m
  · simp only [pow_zero, div_one, sub_self, Nat.cast_zero, mul_zero, zero_mul, zero_div,
      zero_smul]
    exact (hasGradientAt_const x (0 : ℝ)).gradient
  · have hd : HasDerivAt (fun t : ℝ ↦ 1 - (r₁ ^ 2) ^ (m + 1) / t ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (r₁ ^ 2) ^ (m + 1) / (‖x - y₁‖ ^ 2) ^ (m + 2)) (‖x - y₁‖ ^ 2) := by
      have hsc := (hasDerivAt_const (‖x - y₁‖ ^ 2) (1 : ℝ)).sub
        ((hasDerivAt_zpow (-((m + 1 : ℕ) : ℤ)) (‖x - y₁‖ ^ 2) (Or.inl hnsq)).const_mul
          ((r₁ ^ 2) ^ (m + 1)))
      have heq_f :
          ((fun _ : ℝ ↦ (1 : ℝ)) - fun t : ℝ ↦ (r₁ ^ 2) ^ (m + 1) * t ^ (-((m + 1 : ℕ) : ℤ))) =
          fun t : ℝ ↦ 1 - (r₁ ^ 2) ^ (m + 1) / t ^ (m + 1) := by
        ext t; rw [Pi.sub_apply, div_eq_mul_inv, zpow_neg, zpow_natCast]
      rw [heq_f] at hsc
      refine hsc.congr_deriv ?_
      rw [show (-((m + 1 : ℕ) : ℤ) - 1 : ℤ) = -((m + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      push_cast; ring
    have hcomp : HasGradientAt
        (fun z : SpatialVec N ↦ 1 - (r₁ ^ 2) ^ (m + 1) / (‖z - y₁‖ ^ 2) ^ (m + 1))
        ((((m + 1 : ℕ) : ℝ) * (r₁ ^ 2) ^ (m + 1) / (‖x - y₁‖ ^ 2) ^ (m + 2)) •
          ((2 : ℝ) • (x - y₁))) x :=
      HasDerivAt.comp_hasGradientAt (f := fun t : ℝ ↦ 1 - (r₁ ^ 2) ^ (m + 1) / t ^ (m + 1))
        (g := fun z : SpatialVec N ↦ ‖z - y₁‖ ^ 2) hd hsq
    refine hcomp.gradient.trans ?_
    rw [smul_smul]; congr 1; push_cast; ring

private lemma hessianOperator_exterior_barrier {N : ℕ} {r₁ : ℝ} {y₁ x : SpatialVec N}
    (hx : x ≠ y₁) (k : ℕ) (v : SpatialVec N) :
    ⟪TauCeti.hessianOperator (fun z : SpatialVec N ↦ 1 - (r₁ ^ 2) ^ k / (‖z - y₁‖ ^ 2) ^ k) x v,
        v⟫_ℝ =
      2 * (k : ℝ) * (r₁ ^ 2) ^ k / (‖x - y₁‖ ^ 2) ^ (k + 2) *
        (‖x - y₁‖ ^ 2 * ‖v‖ ^ 2 - 2 * ((k : ℝ) + 1) * ⟪x - y₁, v⟫_ℝ ^ 2) := by
  have hnsq : ‖x - y₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr (sub_ne_zero.mpr hx)).ne'
  have hev : ∇ (fun z : SpatialVec N ↦ 1 - (r₁ ^ 2) ^ k / (‖z - y₁‖ ^ 2) ^ k) =ᶠ[𝓝 x]
      fun z ↦ (2 * (k : ℝ) * (r₁ ^ 2) ^ k / (‖z - y₁‖ ^ 2) ^ (k + 1)) • (z - y₁) :=
    Filter.Eventually.mono ((isOpen_ne (x := y₁)).mem_nhds hx) fun z hz ↦
      gradient_exterior_barrier hz k
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq]
  have hc_at : HasDerivAt (fun t : ℝ ↦ 2 * (k : ℝ) * (r₁ ^ 2) ^ k / t ^ (k + 1))
      (-(2 * (k : ℝ) * ((k : ℝ) + 1) * (r₁ ^ 2) ^ k / (‖x - y₁‖ ^ 2) ^ (k + 2)))
      (‖x - y₁‖ ^ 2) := by
    have hsc := (hasDerivAt_zpow (-((k + 1 : ℕ) : ℤ)) (‖x - y₁‖ ^ 2) (Or.inl hnsq)).const_mul
      (2 * (k : ℝ) * (r₁ ^ 2) ^ k)
    have heq_f : (fun t : ℝ ↦ (2 * (k : ℝ) * (r₁ ^ 2) ^ k) * t ^ (-((k + 1 : ℕ) : ℤ))) =
        fun t : ℝ ↦ 2 * (k : ℝ) * (r₁ ^ 2) ^ k / t ^ (k + 1) := by
      ext t; rw [div_eq_mul_inv, zpow_neg, zpow_natCast]
    rw [heq_f] at hsc
    refine hsc.congr_deriv ?_
    rw [show (-((k + 1 : ℕ) : ℤ) - 1 : ℤ) = -((k + 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    push_cast; ring
  have hsmul := (hc_at.comp_hasFDerivAt x (hasFDerivAt_norm_sq_sub_dual y₁ x)).smul
    ((hasFDerivAt_id x).sub_const y₁)
  change HasFDerivAt (fun z ↦ (2 * (k : ℝ) * (r₁ ^ 2) ^ k / (‖z - y₁‖ ^ 2) ^ (k + 1)) • (z - y₁))
    _ x at hsmul
  rw [hsmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, id_eq, Function.comp_apply]
  rw [show (‖x - y₁‖ ^ 2) ^ (k + 2) = (‖x - y₁‖ ^ 2) ^ (k + 1) * ‖x - y₁‖ ^ 2 from pow_succ _ _,
    real_inner_comm v (x - y₁)]
  have hnorm_ne : ‖x - y₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  field_simp [hnsq, hnorm_ne]; ring

private lemma neg_trace_exterior_barrier_eq {N m : ℕ} {σtilde : Matrix (Fin m) (Fin N) ℝ}
    {r₁ : ℝ} {y₁ x : SpatialVec N} (hx : x ≠ y₁) (k : ℕ) :
    let w : SpatialVec N → ℝ := fun z ↦ 1 - (r₁ ^ 2) ^ k / (‖z - y₁‖ ^ 2) ^ k;
    -matrixTraceSpatialOp (σtildeᵀ * σtilde) (TauCeti.hessianOperator w x) =
      2 * (k : ℝ) * (r₁ ^ 2) ^ k / (‖x - y₁‖ ^ 2) ^ (k + 2) *
        (2 * ((k : ℝ) + 1) * ‖Matrix.toEuclideanLin σtilde (x - y₁)‖ ^ 2 -
          ‖x - y₁‖ ^ 2 * ‖σtilde‖ ^ 2) := by
  intro w
  rw [matrixTraceSpatialOp_transpose_mul]
  calc -∑ i : Fin m, ⟪TauCeti.hessianOperator w x (WithLp.toLp 2 (σtilde i)),
          WithLp.toLp 2 (σtilde i)⟫_ℝ
      = -∑ i : Fin m, 2 * (k : ℝ) * (r₁ ^ 2) ^ k / (‖x - y₁‖ ^ 2) ^ (k + 2) *
          (‖x - y₁‖ ^ 2 * ‖(WithLp.toLp 2 (σtilde i) : SpatialVec N)‖ ^ 2 -
            2 * ((k : ℝ) + 1) * ⟪x - y₁, WithLp.toLp 2 (σtilde i)⟫_ℝ ^ 2) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ hessianOperator_exterior_barrier hx k _
    _ = 2 * (k : ℝ) * (r₁ ^ 2) ^ k / (‖x - y₁‖ ^ 2) ^ (k + 2) *
          (2 * ((k : ℝ) + 1) * (∑ i : Fin m, ⟪x - y₁, WithLp.toLp 2 (σtilde i)⟫_ℝ ^ 2) -
            ‖x - y₁‖ ^ 2 *
              (∑ i : Fin m, ‖(WithLp.toLp 2 (σtilde i) : SpatialVec N)‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    _ = _ := by
          have hsum_row :
              ∑ i : Fin m, ‖(WithLp.toLp 2 (σtilde i) : SpatialVec N)‖ ^ 2 = ‖σtilde‖ ^ 2 := by
            rw [frobenius_norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
          have hsum_lin : ∑ i : Fin m, ⟪x - y₁, WithLp.toLp 2 (σtilde i)⟫_ℝ ^ 2 =
              ‖Matrix.toEuclideanLin σtilde (x - y₁)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show ⟪x - y₁, WithLp.toLp 2 (σtilde i)⟫_ℝ =
                (Matrix.toEuclideanLin σtilde (x - y₁)) i by
              rw [real_inner_comm]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
                Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm], Real.norm_eq_abs, sq_abs]
          rw [hsum_row, hsum_lin]

end ExteriorSphereBarrier

section PointwiseLemma

private lemma touchesFromAboveOn_add_const_of_isMaxOn {E : Type*} [TopologicalSpace E]
    {K : Set E} {u w : E → ℝ} {z : E} (hz : z ∈ K)
    (hmax : IsMaxOn (fun y ↦ u y - w y) K z) :
    TauCeti.PDE.TouchesFromAboveOn K u (fun y ↦ u z + w y - w z) z := by
  rw [TauCeti.PDE.touchesFromAboveOn_iff]
  refine ⟨hz, by ring, eventually_nhdsWithin_iff.mpr (.of_forall fun y hyK ↦ ?_)⟩
  have hmy : u y - w y ≤ u z - w z := hmax hyK
  linarith

private lemma neg_matrixTraceSpatialOp {N k : ℕ} (σtilde : Matrix (Fin k) (Fin N) ℝ)
    (X : SpatialVec N →L[ℝ] SpatialVec N) :
    matrixTraceSpatialOp (σtildeᵀ * σtilde) (-X) =
      -matrixTraceSpatialOp (σtildeᵀ * σtilde) X := by
  rw [matrixTraceSpatialOp_transpose_mul, matrixTraceSpatialOp_transpose_mul,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma one_lt_of_sInf_sSup_le_zero {L M : Type*} [Nonempty L] [Nonempty M]
    {g : L → M → ℝ}
    (hbu : BddBelow (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦ g lam mu)))
    (hbv : ∀ lam : L, BddAbove (Set.range fun mu : M ↦ g lam mu))
    (hle : sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦ g lam mu)) ≤ 0) :
    ∃ (lam : L) (mu : M), g lam mu ≤ 1 := by
  obtain ⟨r, ⟨lam, rfl⟩, hr⟩ := (csInf_lt_iff hbu (Set.range_nonempty _)).mp (hle.trans_lt one_pos)
  obtain ⟨mu₀⟩ := ‹Nonempty M›
  exact ⟨lam, mu₀, (le_csSup (hbv lam) ⟨mu₀, rfl⟩).trans hr.le⟩

private lemma exists_le_one_of_zero_le_sInf_sSup {L M : Type*} [Nonempty L] [Nonempty M]
    {g : L → M → ℝ}
    (hbu : BddBelow (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦ g lam mu)))
    (hge : 0 ≤ sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦ g lam mu))) :
    ∃ (lam : L) (mu : M), -g lam mu ≤ 1 := by
  obtain ⟨lam₀⟩ := ‹Nonempty L›
  have hsup : -1 < sSup (Set.range fun mu : M ↦ g lam₀ mu) :=
    lt_of_lt_of_le (by norm_num) (hge.trans (csInf_le hbu ⟨lam₀, rfl⟩))
  by_contra! hall
  have hle : sSup (Set.range fun mu : M ↦ g lam₀ mu) ≤ -1 :=
    csSup_le (Set.range_nonempty _) fun r ⟨mu, hr⟩ ↦ by linarith only [hall lam₀ mu, hr]
  linarith only [hsup, hle]

private lemma barrier_radius_sig_lower {N k : ℕ} {L M : Type*}
    {Ω : Set (SpatialVec N)} {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {γ₀ : SpatialVec N → SpatialVec N} {C_tilde c₁ r₁ : ℝ} (hCt_pos : 0 < C_tilde) (hc₁ : 0 < c₁)
    (hr₁ : 0 < r₁)
    (hlip_σ : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ∀ (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x - limitSigma σ γ₀ lam mu x'‖ ≤ C_tilde * ‖x - x'‖)
    (hbdd_σ : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde)
    {x₀ y₁ : SpatialVec N} (hx₀ : x₀ ∈ closure Ω) (hnorm_x₀ : ‖x₀ - y₁‖ = r₁)
    (hsig_x₀ : ∀ (lam : L) (mu : M),
      c₁ * r₁ ≤ ‖Matrix.toEuclideanLin (limitSigma σ γ₀ lam mu x₀) (x₀ - y₁)‖)
    {x : SpatialVec N} (hx : x ∈ closure Ω)
    (hdx : ‖x - x₀‖ < (c₁ * r₁) / (4 * C_tilde * (r₁ + 1) + 1)) (lam : L) (mu : M) :
    (c₁ * r₁) ^ 2 / 2 ≤ ‖Matrix.toEuclideanLin (limitSigma σ γ₀ lam mu x) (x - y₁)‖ ^ 2 := by
  set Sx := limitSigma σ γ₀ lam mu x; set S₀ := limitSigma σ γ₀ lam mu x₀
  have hid : Matrix.toEuclideanLin S₀ (x₀ - y₁) = Matrix.toEuclideanLin Sx (x - y₁) +
      Matrix.toEuclideanLin (S₀ - Sx) (x₀ - y₁) + Matrix.toEuclideanLin Sx (x₀ - x) := by
    simp only [map_sub, LinearMap.sub_apply]; abel
  have htri : ‖Matrix.toEuclideanLin S₀ (x₀ - y₁)‖ ≤ ‖Matrix.toEuclideanLin Sx (x - y₁)‖ +
      ‖Matrix.toEuclideanLin (S₀ - Sx) (x₀ - y₁)‖ + ‖Matrix.toEuclideanLin Sx (x₀ - x)‖ := by
    rw [hid]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have ht1 : ‖Matrix.toEuclideanLin (S₀ - Sx) (x₀ - y₁)‖ ≤ C_tilde * r₁ * ‖x - x₀‖ :=
    (norm_toEuclideanLin_mat_le _ _).trans <| by
      rw [hnorm_x₀, mul_right_comm C_tilde r₁ ‖x - x₀‖, norm_sub_rev S₀ Sx]
      exact mul_le_mul_of_nonneg_right (hlip_σ x hx x₀ hx₀ lam mu) hr₁.le
  have ht2 : ‖Matrix.toEuclideanLin Sx (x₀ - x)‖ ≤ C_tilde * ‖x - x₀‖ :=
    (norm_toEuclideanLin_mat_le _ _).trans <| by
      rw [norm_sub_rev x₀ x]; exact mul_le_mul_of_nonneg_right (hbdd_σ x hx lam mu) (norm_nonneg _)
  have hpos : 0 < 4 * C_tilde * (r₁ + 1) + 1 := by positivity
  have h_small : (C_tilde * r₁ + C_tilde) * ‖x - x₀‖ ≤ (c₁ * r₁) / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hdx.le (show 0 ≤ C_tilde * r₁ + C_tilde by positivity)
    have hcoeff : C_tilde * r₁ + C_tilde ≤ (4 * C_tilde * (r₁ + 1) + 1) / 4 := by linarith
    have hle1 : (C_tilde * r₁ + C_tilde) * ((c₁ * r₁) / (4 * C_tilde * (r₁ + 1) + 1)) ≤
        ((4 * C_tilde * (r₁ + 1) + 1) / 4) * ((c₁ * r₁) / (4 * C_tilde * (r₁ + 1) + 1)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    have heq : ((4 * C_tilde * (r₁ + 1) + 1) / 4) * ((c₁ * r₁) / (4 * C_tilde * (r₁ + 1) + 1)) =
        (c₁ * r₁) / 4 := by field_simp [hpos.ne']
    linarith
  have hge : (3 / 4 : ℝ) * (c₁ * r₁) ≤ ‖Matrix.toEuclideanLin Sx (x - y₁)‖ := by
    have h0 := hsig_x₀ lam mu; dsimp only [S₀] at htri; linarith
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * (c₁ * r₁)) hge 2
  nlinarith [sq_nonneg (c₁ * r₁)]

private lemma exterior_sphere_barrier_contradiction {N k : ℕ} {L M : Type*}
    {hN : 0 < N} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hext : IsExteriorSphereDomain hN Ω)
    {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
    {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
    {lPlus lMinus : SpatialVec N → ℝ} (hbell : IsBoundaryElliptic hN Ω σ γ₀)
    {C_tilde : ℝ} {ω_tilde : ℝ → ℝ}
    (hlim_reg : IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      C_tilde ω_tilde)
    {x₀ : SpatialVec N} (hx₀ : x₀ ∈ frontier Ω)
    {v : SpatialVec N → ℝ} (hv_bdd : ∃ M_v ≥ (0 : ℝ), ∀ x ∈ closure Ω, |v x| ≤ M_v)
    (hv_usc : UpperSemicontinuousOn v (closure Ω))
    {g₀ : SpatialVec N → ℝ} (hg₀_cont : ContinuousOn g₀ (closure Ω))
    (hgap : g₀ x₀ < v x₀)
    (hpde : ∀ z ∈ closure Ω, ∀ φ : SpatialVec N → ℝ, ContDiffAt ℝ 2 φ z →
      TauCeti.PDE.TouchesFromAboveOn (closure Ω) v φ z → v z > g₀ z →
        ∃ (lam : L) (mu : M),
          -matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu z)ᵀ * limitSigma σ γ₀ lam mu z)
              (TauCeti.hessianOperator φ z) -
            C_tilde * ‖∇ φ z‖ - C_tilde * |v z| - C_tilde ≤ 1) :
    False := by
  obtain ⟨hC1, r₀, hr₀, hdisj⟩ := isExteriorSphereDomain_iff.mp hext
  obtain ⟨hCF, _, _, hbddF, _⟩ := isBellmanIsaacsRegular_iff.mp hreg
  obtain ⟨hCt_pos, _, _, hbddL, hlipL⟩ := isLimitBellmanIsaacsRegular_iff.mp hlim_reg
  obtain ⟨M_v, hMv_nn, hMv_b⟩ := hv_bdd
  have hbell_fac :=
    (isBoundaryElliptic_iff_factor hCF fun x hx lam mu ↦
      (hbddF _ (mem_thinProd_zero (frontier_subset_closure hx)) lam mu).1).mp hbell
  obtain ⟨c₁, hc₁, hbell_x₀⟩ := isBoundaryEllipticFactor_iff.mp hbell_fac x₀ hx₀
  let r₁ : ℝ := r₀ / 2; have hr₁ : 0 < r₁ := half_pos hr₀
  let ν₀ : SpatialVec N := TauCeti.PDE.c1OutwardNormal hN Ω x₀
  have hν₀ : ‖ν₀‖ = 1 := TauCeti.PDE.norm_c1OutwardNormal hC1 hx₀
  let y₁ : SpatialVec N := x₀ + r₁ • ν₀
  have hdist_cl : ∀ x ∈ closure Ω, r₁ ^ 2 + (1 / 2 : ℝ) * ‖x - x₀‖ ^ 2 ≤ ‖x - y₁‖ ^ 2 :=
    fun x hx ↦ norm_sub_sq_gt_of_exterior_ball hν₀ hr₀ (hdisj x₀ hx₀) hx
  have hnorm_ge : ∀ x ∈ closure Ω, r₁ ≤ ‖x - y₁‖ := fun x hx ↦ by
    have hsq : r₁ ^ 2 ≤ ‖x - y₁‖ ^ 2 :=
      le_trans (le_add_of_nonneg_right (by positivity)) (hdist_cl x hx)
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hr₁.le, Real.sqrt_sq (norm_nonneg _)] at hrt
  have hx₀_diff : x₀ - y₁ = -(r₁ • ν₀) := by dsimp [y₁]; abel
  have hnorm_x₀ : ‖x₀ - y₁‖ = r₁ := by
    rw [hx₀_diff, norm_neg, norm_smul, Real.norm_of_nonneg hr₁.le, hν₀, mul_one]
  have hsig_x₀ : ∀ (lam : L) (mu : M),
      c₁ * r₁ ≤ ‖Matrix.toEuclideanLin (limitSigma σ γ₀ lam mu x₀) (x₀ - y₁)‖ := fun lam mu ↦ by
    have hmul : Matrix.toEuclideanLin (σ lam mu (rowVecToThin x₀ 0) * (obliqueProjMat γ₀ x₀)ᵀ) ν₀ =
        Matrix.toEuclideanLin (σ lam mu (rowVecToThin x₀ 0))
          ((thinSplitEquiv N).symm (rowVecToThin ν₀ (-⟪ν₀, γ₀ x₀⟫_ℝ))) := by
      rw [← toEuclideanLin_obliqueProjMat_transpose γ₀ x₀ ν₀]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have hν₀_norm : c₁ ≤ ‖Matrix.toEuclideanLin (limitSigma σ γ₀ lam mu x₀) ν₀‖ := by
      rw [limitSigma_apply, hmul]; exact hbell_x₀ lam mu
    rw [hx₀_diff, map_neg, map_smul, norm_neg, norm_smul, Real.norm_of_nonneg hr₁.le]
    exact (mul_le_mul_of_nonneg_right hν₀_norm hr₁.le).trans_eq (mul_comm _ _)
  let c₂ : ℝ := (c₁ * r₁) ^ 2 / 2; have hc₂ : 0 < c₂ := by positivity
  let k_nat : ℕ := Nat.ceil (max (4 * C_tilde ^ 2 * r₁ ^ 2 / c₂) (4 * C_tilde * r₁ ^ 3 / c₂)) + 2
  have hk_pos : (0 : ℝ) < (k_nat : ℝ) := by positivity
  have hk_c₂ : 4 * C_tilde ^ 2 * r₁ ^ 2 ≤ (k_nat : ℝ) * c₂ := (div_le_iff₀ hc₂).mp <|
    (le_max_left _ _).trans ((Nat.le_ceil _).trans (by dsimp [k_nat]; push_cast; linarith only []))
  have hk_drift : 4 * C_tilde * r₁ ^ 3 ≤ (k_nat : ℝ) * c₂ := (div_le_iff₀ hc₂).mp <|
    (le_max_right _ _).trans ((Nat.le_ceil _).trans (by dsimp [k_nat]; push_cast; linarith only []))
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hg₀_cont x₀ (frontier_subset_closure hx₀)).eventually
      (Metric.ball_mem_nhds (g₀ x₀) (sub_pos.mpr hgap))))
  have htend : Tendsto (fun t : ℝ ↦ (1 + t / r₁) ^ (2 * (k_nat + 2))) (𝓝 (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (1 + t / r₁) ^ (2 * (k_nat + 2))) (0 : ℝ) := by
      fun_prop
    simpa [zero_div] using hc.tendsto
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.eventually_nhds_iff.mp
    (htend.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1)))
  let r_sig : ℝ := (c₁ * r₁) / (4 * C_tilde * (r₁ + 1) + 1)
  have hr_sig : 0 < r_sig := by positivity
  let ρ : ℝ := min (min ρ₁ ρ₂) (min r_sig (r₁ / 4))
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₁_pos hρ₂_pos) (lt_min hr_sig (by positivity))
  have hg₀_ball : ∀ x ∈ closure Ω, ‖x - x₀‖ < ρ → g₀ x < v x₀ := fun x hx hdx ↦ by
    have h1 := hρ₁ (show dist x x₀ < ρ₁ by
      rw [dist_eq_norm]; exact hdx.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hx
    rw [Real.dist_eq] at h1
    have h1' : g₀ x - g₀ x₀ < v x₀ - g₀ x₀ := (abs_lt.mp h1).2
    linarith only [h1']
  have hsig_near : ∀ x ∈ closure Ω, ‖x - x₀‖ < ρ → ∀ (lam : L) (mu : M),
      c₂ ≤ ‖Matrix.toEuclideanLin (limitSigma σ γ₀ lam mu x) (x - y₁)‖ ^ 2 :=
    fun x hx hdx lam mu ↦ barrier_radius_sig_lower hCt_pos hc₁ hr₁
      (fun a ha b hb l m ↦ (hlipL a ha b hb l m).1) (fun a ha l m ↦ (hbddL a ha l m).1)
      (frontier_subset_closure hx₀) hnorm_x₀ hsig_x₀ hx
      (hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _))) lam mu
  let w : SpatialVec N → ℝ := fun x ↦ 1 - (r₁ ^ 2) ^ k_nat / (‖x - y₁‖ ^ 2) ^ k_nat
  have hw_x₀ : w x₀ = 0 := by
    dsimp [w]; rw [hnorm_x₀, div_self (pow_ne_zero k_nat (pow_ne_zero 2 hr₁.ne')), sub_self]
  have hw_nn : ∀ x ∈ closure Ω, 0 ≤ w x := fun x hx ↦ by
    have hden : 0 < (‖x - y₁‖ ^ 2) ^ k_nat :=
      pow_pos (pow_pos (hr₁.trans_le (hnorm_ge x hx)) 2) k_nat
    dsimp [w]; rw [sub_nonneg, div_le_one hden]
    exact pow_le_pow_left₀ (sq_nonneg r₁)
      (le_trans (le_add_of_nonneg_right (by positivity)) (hdist_cl x hx)) k_nat
  let m_ext : ℝ := 1 - (r₁ ^ 2 / (r₁ ^ 2 + (1 / 2 : ℝ) * ρ ^ 2)) ^ k_nat
  have hm_ext_pos : 0 < m_ext := by
    have hlt : r₁ ^ 2 / (r₁ ^ 2 + (1 / 2 : ℝ) * ρ ^ 2) < 1 :=
      (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))
    exact sub_pos.mpr (pow_lt_one₀ (by positivity : 0 ≤ r₁ ^ 2 / (r₁ ^ 2 + (1 / 2 : ℝ) * ρ ^ 2))
      hlt (by omega : k_nat ≠ 0))
  have hw_ext : ∀ x ∈ closure Ω, ρ ≤ ‖x - x₀‖ → m_ext ≤ w x := fun x hx hdx ↦ by
    have h1 : r₁ ^ 2 + (1 / 2 : ℝ) * ρ ^ 2 ≤ ‖x - y₁‖ ^ 2 :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hdx 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2))).trans (hdist_cl x hx)
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ r₁ ^ 2 / ‖x - y₁‖ ^ 2)
      (div_le_div_of_nonneg_left (sq_nonneg r₁) (by positivity) h1) k_nat
    rw [div_pow] at hpow; exact sub_le_sub_left hpow 1
  have hden_ratio : ∀ x ∈ closure Ω, ‖x - x₀‖ < ρ →
      (‖x - y₁‖ ^ 2) ^ (k_nat + 2) ≤ 2 * (r₁ ^ 2) ^ (k_nat + 2) := fun x _ hdx ↦ by
    have h1 := hρ₂ (show dist ‖x - x₀‖ 0 < ρ₂ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact hdx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq] at h1
    have hpow_b : (1 + ‖x - x₀‖ / r₁) ^ (2 * (k_nat + 2)) ≤ 2 :=
      (sub_lt_iff_lt_add.mp (abs_lt.mp h1).2).le.trans (by norm_num)
    have htri : ‖x - y₁‖ ≤ r₁ * (1 + ‖x - x₀‖ / r₁) := by
      calc ‖x - y₁‖ = ‖(x - x₀) + (x₀ - y₁)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀ - y₁‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + r₁ := by rw [hnorm_x₀]
        _ = r₁ * (1 + ‖x - x₀‖ / r₁) := by field_simp [hr₁.ne']; ring
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [mul_pow] at hsq1
    calc (‖x - y₁‖ ^ 2) ^ (k_nat + 2)
        ≤ (r₁ ^ 2 * (1 + ‖x - x₀‖ / r₁) ^ 2) ^ (k_nat + 2) :=
          pow_le_pow_left₀ (sq_nonneg _) hsq1 (k_nat + 2)
      _ = (r₁ ^ 2) ^ (k_nat + 2) * (1 + ‖x - x₀‖ / r₁) ^ (2 * (k_nat + 2)) := by
          rw [mul_pow, (pow_mul (1 + ‖x - x₀‖ / r₁) 2 (k_nat + 2)).symm]
      _ ≤ (r₁ ^ 2) ^ (k_nat + 2) * 2 := mul_le_mul_of_nonneg_left hpow_b (by positivity)
      _ = 2 * (r₁ ^ 2) ^ (k_nat + 2) := by ring
  have hnorm_upper : ∀ x ∈ closure Ω, ‖x - x₀‖ < ρ → ‖x - y₁‖ ^ 2 ≤ 2 * r₁ ^ 2 := fun x _ hdx ↦ by
    have htri : ‖x - y₁‖ ≤ (5 / 4 : ℝ) * r₁ := by
      have hsub := hdx.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc ‖x - y₁‖ = ‖(x - x₀) + (x₀ - y₁)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀ - y₁‖ := norm_add_le _ _
        _ ≤ r₁ / 4 + r₁ := by rw [hnorm_x₀]; exact add_le_add hsub le_rfl
        _ = (5 / 4 : ℝ) * r₁ := by ring
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by ring_nf; linarith only [sq_nonneg r₁])
  let c_pd : ℝ := (k_nat : ℝ) ^ 2 * c₂ / r₁ ^ 4
  have hc_pd : 0 < c_pd := by positivity
  let c_dr : ℝ := 2 * C_tilde * (k_nat : ℝ) / r₁
  have hpd_lower : ∀ x ∈ closure Ω, ‖x - x₀‖ < ρ → ∀ (lam : L) (mu : M),
      c_pd ≤ -matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu x)ᵀ * limitSigma σ γ₀ lam mu x)
        (TauCeti.hessianOperator w x) := fun x hx hdx lam mu ↦ by
    have hx_ne : x ≠ y₁ := fun h ↦ (hr₁.trans_le (hnorm_ge x hx)).ne' (by simp [h])
    rw [neg_trace_exterior_barrier_eq hx_ne k_nat]
    have hsig_b : ‖limitSigma σ γ₀ lam mu x‖ ^ 2 ≤ C_tilde ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbddL x hx lam mu).1 2
    have h1 := mul_le_mul_of_nonneg_left (hsig_near x hx hdx lam mu)
      (by positivity : 0 ≤ 2 * ((k_nat : ℝ) + 1))
    have h2 := mul_le_mul (hnorm_upper x hx hdx) hsig_b (sq_nonneg _) (by positivity)
    have hbrack : (k_nat : ℝ) * c₂ ≤
        2 * ((k_nat : ℝ) + 1) * ‖Matrix.toEuclideanLin (limitSigma σ γ₀ lam mu x) (x - y₁)‖ ^ 2 -
          ‖x - y₁‖ ^ 2 * ‖limitSigma σ γ₀ lam mu x‖ ^ 2 := by
      nlinarith only [h1, h2, hk_c₂, hk_pos, hc₂]
    have hden_pos : 0 < (‖x - y₁‖ ^ 2) ^ (k_nat + 2) :=
      pow_pos (pow_pos (hr₁.trans_le (hnorm_ge x hx)) 2) (k_nat + 2)
    have hinv_le : (2 * (r₁ ^ 2) ^ k_nat * r₁ ^ 4)⁻¹ ≤ ((‖x - y₁‖ ^ 2) ^ (k_nat + 2))⁻¹ :=
      (inv_le_inv₀ (by positivity) hden_pos).mpr
        ((show 2 * (r₁ ^ 2) ^ (k_nat + 2) = 2 * (r₁ ^ 2) ^ k_nat * r₁ ^ 4 by rw [pow_add]; ring) ▸
          hden_ratio x hx hdx)
    have hfac_ge : (k_nat : ℝ) / r₁ ^ 4 ≤
        2 * (k_nat : ℝ) * (r₁ ^ 2) ^ k_nat / (‖x - y₁‖ ^ 2) ^ (k_nat + 2) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc (k_nat : ℝ) * (r₁ ^ 4)⁻¹
          = (2 * (k_nat : ℝ) * (r₁ ^ 2) ^ k_nat) * (2 * (r₁ ^ 2) ^ k_nat * r₁ ^ 4)⁻¹ := by
              field_simp [hr₁.ne']
        _ ≤ (2 * (k_nat : ℝ) * (r₁ ^ 2) ^ k_nat) * ((‖x - y₁‖ ^ 2) ^ (k_nat + 2))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
    calc c_pd = ((k_nat : ℝ) / r₁ ^ 4) * ((k_nat : ℝ) * c₂) := by dsimp [c_pd]; ring
      _ ≤ _ := mul_le_mul hfac_ge hbrack (by positivity) (by positivity)
  have hc_eff : (c_pd / 2) ≤ c_pd - c_dr := by
    have h2 : 4 * C_tilde * r₁ ^ 3 * (k_nat : ℝ) ≤ (k_nat : ℝ) ^ 2 * c₂ := by
      nlinarith only [hk_drift, hk_pos]
    have h_dr_eq : c_dr = (4 * C_tilde * r₁ ^ 3 * (k_nat : ℝ)) / (2 * r₁ ^ 4) := by
      dsimp [c_dr]; field_simp [hr₁.ne']; ring
    have hc_dr_le : c_dr ≤ c_pd / 2 := by
      rw [h_dr_eq, show c_pd / 2 = ((k_nat : ℝ) ^ 2 * c₂) / (2 * r₁ ^ 4) by dsimp [c_pd]; ring]
      exact div_le_div_of_nonneg_right h2 (by positivity)
    linarith only [hc_dr_le]
  have hgrad_b : ∀ x ∈ closure Ω, ∀ (lam : L) (mu : M), C_tilde * ‖∇ w x‖ ≤ c_dr := by
    intro x hx _ _
    have hx_ne : x ≠ y₁ := fun h ↦ (hr₁.trans_le (hnorm_ge x hx)).ne' (by simp [h])
    rw [gradient_exterior_barrier hx_ne k_nat, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hxy_ge : r₁ ≤ ‖x - y₁‖ := hnorm_ge x hx
    have hne_norm : ‖x - y₁‖ ≠ 0 := (hr₁.trans_le hxy_ge).ne'
    have hden_ne : (‖x - y₁‖ ^ 2) ^ k_nat ≠ 0 := pow_ne_zero k_nat (pow_ne_zero 2 hne_norm)
    have hpow_le := pow_le_pow_left₀ (sq_nonneg r₁) (pow_le_pow_left₀ hr₁.le hxy_ge 2) k_nat
    have hratio : (r₁ ^ 2) ^ k_nat / ((‖x - y₁‖ ^ 2) ^ k_nat * ‖x - y₁‖) ≤ 1 / r₁ := by
      refine (div_le_div₀ (by positivity) hpow_le (mul_pos (pow_pos (pow_pos (hr₁.trans_le hxy_ge)
        2) k_nat) hr₁) (mul_le_mul_of_nonneg_left hxy_ge (by positivity))).trans_eq ?_
      field_simp [hden_ne]
    have hterm_eq : C_tilde * (2 * (k_nat : ℝ) * (r₁ ^ 2) ^ k_nat /
          (‖x - y₁‖ ^ 2) ^ (k_nat + 1) * ‖x - y₁‖) =
        2 * C_tilde * (k_nat : ℝ) *
          ((r₁ ^ 2) ^ k_nat / ((‖x - y₁‖ ^ 2) ^ k_nat * ‖x - y₁‖)) := by
      have hden_k1 : (‖x - y₁‖ ^ 2) ^ (k_nat + 1) =
          (‖x - y₁‖ ^ 2) ^ k_nat * ‖x - y₁‖ * ‖x - y₁‖ := by rw [pow_succ, sq, mul_assoc]
      rw [hden_k1]; field_simp [hne_norm, hden_ne]
    rw [hterm_eq]
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (by dsimp [c_dr]; ring)
  let A : ℝ := max ((2 * M_v + 1) / m_ext) ((2 * (C_tilde * M_v + C_tilde + 2)) / (c_pd / 2))
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hw_cont : ContinuousOn w (closure Ω) :=
    (exterior_barrier_contDiffOn r₁ y₁ k_nat).continuousOn.mono fun x hx hxy ↦
      (hr₁.trans_le (hnorm_ge x hx)).ne' (by simp [hxy])
  obtain ⟨z, hz_cl, hz_max⟩ :=
    (hv_usc.add
      ((continuousOn_const (c := A)).mul hw_cont).neg.upperSemicontinuousOn).exists_isMaxOn
      ⟨x₀, frontier_subset_closure hx₀⟩ hC1.isCompact_closure
  have hv_z_ge : v x₀ ≤ v z - A * w z := by
    have h0 : v x₀ - A * w x₀ ≤ v z - A * w z := hz_max (frontier_subset_closure hx₀)
    rwa [hw_x₀, mul_zero, sub_zero] at h0
  have hz_dx : ‖z - x₀‖ < ρ := by
    by_contra! hge
    have hv_x₀_lb : -M_v ≤ v x₀ := (abs_le.mp (hMv_b x₀ (frontier_subset_closure hx₀))).1
    have hv_z_ub : v z ≤ M_v := (abs_le.mp (hMv_b z hz_cl)).2
    have hAm : 2 * M_v + 1 ≤ A * m_ext := (div_le_iff₀ hm_ext_pos).mp (le_max_left _ _)
    have hAw : A * m_ext ≤ A * w z := mul_le_mul_of_nonneg_left (hw_ext z hz_cl hge) hA_pos.le
    linarith only [hv_z_ge, hv_x₀_lb, hv_z_ub, hAm, hAw]
  have hv_z_gt : g₀ z < v z := by
    linarith only [hv_z_ge, hg₀_ball z hz_cl hz_dx, mul_nonneg hA_pos.le (hw_nn z hz_cl)]
  let φ : SpatialVec N → ℝ := fun x ↦ v z + A * w x - A * w z
  have hU_ne : IsOpen {x : SpatialVec N | x ≠ y₁} := isOpen_ne (x := y₁)
  have hw_cdOn : ContDiffOn ℝ 2 w {x : SpatialVec N | x ≠ y₁} :=
    exterior_barrier_contDiffOn r₁ y₁ k_nat
  have hz_ne : z ≠ y₁ := fun h ↦ (hr₁.trans_le (hnorm_ge z hz_cl)).ne' (by simp [h])
  have hφ_cd : ContDiffAt ℝ 2 φ z :=
    (contDiffAt_const.add (contDiffAt_const.mul (hw_cdOn.contDiffAt (hU_ne.mem_nhds hz_ne)))).sub
      contDiffAt_const
  obtain ⟨lam, mu, hpde_z⟩ := hpde z hz_cl φ hφ_cd
    (touchesFromAboveOn_add_const_of_isMaxOn hz_cl hz_max) hv_z_gt
  have hgrad_eq : ∀ x ∈ {x : SpatialVec N | x ≠ y₁}, ∇ φ x = A • ∇ w x := fun x hx ↦ by
    have hw_diff : DifferentiableAt ℝ w x :=
      (hw_cdOn.contDiffAt (hU_ne.mem_nhds hx)).differentiableAt (by norm_num)
    have hφ_fun : φ = (A • w) + (fun _ ↦ v z - A * w z) := funext fun y ↦ by
      simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hφ_fun, TauCeti.gradient_add (hw_diff.const_smul A) (differentiableAt_const _),
      (hasGradientAt_const x (v z - A * w z)).gradient, add_zero,
      TauCeti.gradient_const_smul (f := w) (x := x) A]
    simp
  have hgrad_φ : ∇ φ z = A • ∇ w z := hgrad_eq z hz_ne
  have hhess_φ : TauCeti.hessianOperator φ z = A • TauCeti.hessianOperator w z := by
    have hev : ∇ φ =ᶠ[𝓝 z] (A • ∇ w) :=
      Filter.Eventually.mono (hU_ne.mem_nhds hz_ne) fun x hx ↦ hgrad_eq x hx
    have hgrad_w : HasFDerivAt (∇ w) (TauCeti.hessianOperator w z) z := by
      rw [← TauCeti.fderiv_gradient]
      exact (((hw_cdOn.contDiffAt (hU_ne.mem_nhds hz_ne)).gradient_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    rw [← TauCeti.fderiv_gradient, hev.fderiv_eq, (hgrad_w.const_smul A).fderiv]
  have htr_smul : matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu z)ᵀ * limitSigma σ γ₀ lam mu z)
      (TauCeti.hessianOperator φ z) =
      A * matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu z)ᵀ * limitSigma σ γ₀ lam mu z)
        (TauCeti.hessianOperator w z) := by
    rw [hhess_φ, matrixTraceSpatialOp_transpose_mul, matrixTraceSpatialOp_transpose_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [smul_apply, real_inner_smul_left]
  have hnorm_grad : ‖∇ φ z‖ = A * ‖∇ w z‖ := by
    rw [hgrad_φ, norm_smul, Real.norm_of_nonneg hA_pos.le]
  have hmain_lb : A * (c_pd / 2) ≤
      -matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu z)ᵀ * limitSigma σ γ₀ lam mu z)
          (TauCeti.hessianOperator φ z) - C_tilde * ‖∇ φ z‖ := by
    have h1 := mul_le_mul_of_nonneg_left (hpd_lower z hz_cl hz_dx lam mu) hA_pos.le
    have h2 := mul_le_mul_of_nonneg_left (hgrad_b z hz_cl lam mu) hA_pos.le
    have h3 : A * (c_pd / 2) ≤ A * c_pd - A * c_dr := by
      simpa only [mul_sub] using mul_le_mul_of_nonneg_left hc_eff hA_pos.le
    rw [htr_smul, hnorm_grad]
    calc A * (c_pd / 2) ≤ A * c_pd - A * c_dr := h3
      _ ≤ A * (-matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu z)ᵀ * limitSigma σ γ₀ lam mu z)
            (TauCeti.hessianOperator w z)) - A * (C_tilde * ‖∇ w z‖) := sub_le_sub h1 h2
      _ = -(A * matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu z)ᵀ * limitSigma σ γ₀ lam mu z)
            (TauCeti.hessianOperator w z)) - C_tilde * (A * ‖∇ w z‖) := by ring
  have hA_eff : 2 * (C_tilde * M_v + C_tilde + 2) ≤ A * (c_pd / 2) :=
    (div_le_iff₀ (by positivity : 0 < c_pd / 2)).mp (le_max_right _ _)
  have hv_mul : C_tilde * |v z| ≤ C_tilde * M_v :=
    mul_le_mul_of_nonneg_left (hMv_b z hz_cl) hCt_pos.le
  set S : ℝ := -matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu z)ᵀ * limitSigma σ γ₀ lam mu z)
      (TauCeti.hessianOperator φ z) - C_tilde * ‖∇ φ z‖
  have hpde_re : S ≤ 1 + C_tilde * M_v + C_tilde := by
    have hS : S - C_tilde * |v z| - C_tilde ≤ 1 := hpde_z
    linarith only [hS, hv_mul]
  have hcomb : 2 * (C_tilde * M_v + C_tilde + 2) ≤ 1 + C_tilde * M_v + C_tilde :=
    hA_eff.trans (hmain_lb.trans hpde_re)
  linarith only [hcomb, hCt_pos, mul_nonneg hCt_pos.le hMv_nn]

private lemma abs_uscEnvelope_le_of_bdd {N : ℕ} {Ω : Set (SpatialVec N)} {u : SpatialVec N → ℝ}
    (hbel : BddBelow (u '' closure Ω)) (habv : BddAbove (u '' closure Ω)) :
    ∃ M_v ≥ (0 : ℝ), ∀ x ∈ closure Ω, |uscEnvelope (closure Ω) u x| ≤ M_v := by
  have hbel0 : BddBelow (u '' closure Ω) := hbel
  have habv0 : BddAbove (u '' closure Ω) := habv
  obtain ⟨m, hm⟩ := hbel
  obtain ⟨M, hM⟩ := habv
  have hu_lb := isLocallyBoundedOn_of_bddBelow_of_bddAbove hbel0 habv0
  refine ⟨max |m| |M|, by positivity, fun x hx ↦ ?_⟩
  have h1 : m ≤ uscEnvelope (closure Ω) u x := by
    refine le_csInf ((hu_lb.uscNbhdSet_nonempty hx).image _) ?_
    rintro r ⟨U, ⟨_, hxU, _⟩, rfl⟩
    exact (hm ⟨x, hx, rfl⟩).trans (le_csSup (habv0.mono (image_mono inter_subset_right))
      ⟨x, ⟨hxU, hx⟩, rfl⟩)
  have h2 : uscEnvelope (closure Ω) u x ≤ M := by
    refine (uscEnvelope_le_sSup (U := univ) hx ⟨isOpen_univ, mem_univ x,
      habv0.mono (image_mono inter_subset_right)⟩).trans ?_
    refine csSup_le ⟨u x, ⟨x, ⟨mem_univ x, hx⟩, rfl⟩⟩ ?_
    rintro r ⟨y, hy, rfl⟩; exact hM ⟨y, hy.2, rfl⟩
  exact abs_le.mpr ⟨by linarith only [neg_abs_le m, le_max_left |m| |M|, h1],
    by linarith only [le_abs_self M, le_max_right |m| |M|, h2]⟩

/-- **Lemma pointwise (subsolution part)** (`[BBI2, Lemma 5.3 and Remark 5.4]`): any weak viscosity
subsolution of `(D_0)` satisfies the Dirichlet boundary condition `u^* ≤ β(·, 0)` pointwise on
`frontier Ω`. -/
theorem limit_weak_subsolution_le_boundary {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {hN : 0 < N} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (_hc_nonneg : IsCoeffNonneg Ω c) (hext : IsExteriorSphereDomain hN Ω)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hbell : IsBoundaryElliptic hN Ω σ γ₀)
    {gMinus gPlus : SpatialVec N → ℝ} (hh : IsHeightRegularity Ω gMinus gPlus)
    {u : SpatialVec N → ℝ}
    (hsub : IsLimitWeakViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
      u) :
    ∀ x ∈ frontier Ω, uscEnvelope (closure Ω) u x ≤ β (rowVecToThin x 0) := by
  intro x₀ hx₀
  by_contra! hgap
  let _ := (Classical.arbitrary L, Classical.arbitrary M)
  obtain ⟨C_tilde, _, ω_tilde, hlim_reg⟩ := exists_isLimitBellmanIsaacsRegular
    (isExteriorSphereDomain_iff.mp hext).1.isBounded hreg hbdy hh
  obtain ⟨_, _, _, hbddL, _⟩ := isLimitBellmanIsaacsRegular_iff.mp hlim_reg
  obtain ⟨hbel, habv, hsub_pde⟩ := isLimitWeakViscositySubsolution_iff.mp hsub
  have huStar_usc : UpperSemicontinuousOn (uscEnvelope (closure Ω) u) (closure Ω) :=
    upperSemicontinuousOn_uscEnvelope (isLocallyBoundedOn_of_bddBelow_of_bddAbove hbel habv)
  have hβ_cont : ContinuousOn (fun x ↦ β (rowVecToThin x 0)) (closure Ω) :=
    (isBoundaryRegularity_iff.mp hbdy).1.comp
      ((continuous_rowVecToThin.comp (continuous_id.prodMk continuous_const)).continuousOn)
      fun x hx ↦ mem_thinProd_zero hx
  refine exterior_sphere_barrier_contradiction hreg hext hbell hlim_reg
    hx₀ (abs_uscEnvelope_le_of_bdd hbel habv) huStar_usc hβ_cont hgap ?_
  intro z hz φ hφ htouch hgt
  rcases hsub_pde z hz φ hφ htouch with hp | ⟨_, hbdy_z⟩
  · rw [limitBellmanIsaacsOp_def] at hp
    obtain ⟨lam, mu, hterm⟩ := one_lt_of_sInf_sSup_le_zero
      (bddBelow_limitBellmanIsaacsOp_outer_range (hbddL z hz) (uscEnvelope (closure Ω) u z) (∇ φ z)
        (TauCeti.hessianOperator φ z))
      (fun lam ↦ bddAbove_limitBellmanIsaacsOpTerm_range (hbddL z hz) lam
        (uscEnvelope (closure Ω) u z) (∇ φ z) (TauCeti.hessianOperator φ z)) hp
    rw [limitBellmanIsaacsOpTerm_def] at hterm
    obtain ⟨_, hb_b, hc_b, hf_b⟩ := hbddL z hz lam mu
    have hbp : |⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu z, ∇ φ z⟫_ℝ| ≤
        C_tilde * ‖∇ φ z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb_b (norm_nonneg _))
    have hcr : |limitCoeffC c lam mu z * uscEnvelope (closure Ω) u z| ≤
        C_tilde * |uscEnvelope (closure Ω) u z| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc_b (abs_nonneg _)
    exact ⟨lam, mu, by linarith only [hterm, (abs_le.mp hbp).2, (abs_le.mp hcr).1,
      (abs_le.mp hf_b).2]⟩
  · linarith only [hgt, hbdy_z]

/-- **Lemma pointwise (supersolution part)** (`[BBI2, Lemma 5.3 and Remark 5.4]`): any weak
viscosity supersolution of `(D_0)` satisfies the Dirichlet boundary condition `β(·, 0) ≤ u_*`
pointwise on `frontier Ω`. -/
theorem limit_boundary_le_weak_supersolution {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {hN : 0 < N} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (_hc_nonneg : IsCoeffNonneg Ω c) (hext : IsExteriorSphereDomain hN Ω)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hbell : IsBoundaryElliptic hN Ω σ γ₀)
    {gMinus gPlus : SpatialVec N → ℝ} (hh : IsHeightRegularity Ω gMinus gPlus)
    {u : SpatialVec N → ℝ}
    (hsup : IsLimitWeakViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus u) :
    ∀ x ∈ frontier Ω, β (rowVecToThin x 0) ≤ lscEnvelope (closure Ω) u x := by
  intro x₀ hx₀
  by_contra! hgap
  obtain ⟨C_tilde, _, ω_tilde, hlim_reg⟩ := exists_isLimitBellmanIsaacsRegular
    (isExteriorSphereDomain_iff.mp hext).1.isBounded hreg hbdy hh
  obtain ⟨_, _, _, hbddL, _⟩ := isLimitBellmanIsaacsRegular_iff.mp hlim_reg
  obtain ⟨hbel, habv, hsup_pde⟩ := isLimitWeakViscositySupersolution_iff.mp hsup
  have hu_lb := isLocallyBoundedOn_of_bddBelow_of_bddAbove hbel habv
  have hv_usc : UpperSemicontinuousOn (-lscEnvelope (closure Ω) u) (closure Ω) :=
    upperSemicontinuousOn_neg_iff.mpr (lowerSemicontinuousOn_lscEnvelope hu_lb)
  have hv_bdd : ∃ M_v ≥ (0 : ℝ), ∀ x ∈ closure Ω, |(-lscEnvelope (closure Ω) u) x| ≤ M_v := by
    have hbel_neg : BddBelow ((-u) '' closure Ω) := by
      obtain ⟨M, hM⟩ := habv
      exact ⟨-M, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hM ⟨x, hx, rfl⟩)⟩
    have habv_neg : BddAbove ((-u) '' closure Ω) := by
      obtain ⟨m, hm⟩ := hbel
      exact ⟨-m, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hm ⟨x, hx, rfl⟩)⟩
    obtain ⟨M_v, hMv, hMv_b⟩ := abs_uscEnvelope_le_of_bdd hbel_neg habv_neg
    exact ⟨M_v, hMv, fun x hx ↦ by
      simpa only [Pi.neg_apply, uscEnvelope_neg] using hMv_b x hx⟩
  have hg₀_cont : ContinuousOn (fun x ↦ -β (rowVecToThin x 0)) (closure Ω) :=
    ((isBoundaryRegularity_iff.mp hbdy).1.comp
      ((continuous_rowVecToThin.comp (continuous_id.prodMk continuous_const)).continuousOn)
      fun x hx ↦ mem_thinProd_zero hx).neg
  refine exterior_sphere_barrier_contradiction hreg hext hbell hlim_reg
    hx₀ hv_bdd hv_usc hg₀_cont (by simp only [Pi.neg_apply]; linarith only [hgap]) ?_
  intro z hz φ hφ htouch hgt
  have htouch_sub :
      TauCeti.PDE.TouchesFromBelowOn (closure Ω) (lscEnvelope (closure Ω) u) (-φ) z :=
    TauCeti.PDE.touchesFromBelowOn_iff_neg.mpr (by simpa only [neg_neg] using htouch)
  rcases hsup_pde z hz (-φ) hφ.neg htouch_sub with hp | ⟨_, hbdy_z⟩
  · rw [limitBellmanIsaacsOp_def] at hp
    obtain ⟨lam, mu, hterm⟩ := exists_le_one_of_zero_le_sInf_sSup
      (bddBelow_limitBellmanIsaacsOp_outer_range (hbddL z hz) (lscEnvelope (closure Ω) u z)
        (∇ (-φ) z) (TauCeti.hessianOperator (-φ) z)) hp
    rw [limitBellmanIsaacsOpTerm_def] at hterm
    have hhess_neg : TauCeti.hessianOperator (-φ) z = -TauCeti.hessianOperator φ z := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
        show ∇ (-φ) = -∇ φ from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]
    have hgrad_neg : ∇ (-φ) z = -∇ φ z := TauCeti.gradient_neg
    rw [hhess_neg, hgrad_neg, neg_matrixTraceSpatialOp, inner_neg_right, neg_neg,
      sub_neg_eq_add] at hterm
    obtain ⟨_, hb_b, hc_b, hf_b⟩ := hbddL z hz lam mu
    have hbp : |⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu z, ∇ φ z⟫_ℝ| ≤
        C_tilde * ‖∇ φ z‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb_b (norm_nonneg _))
    have hcr : |limitCoeffC c lam mu z * lscEnvelope (closure Ω) u z| ≤
        C_tilde * |lscEnvelope (closure Ω) u z| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc_b (abs_nonneg _)
    refine ⟨lam, mu, ?_⟩
    simp only [Pi.neg_apply, abs_neg]
    linarith only [hterm, (abs_le.mp hbp).2, (abs_le.mp hcr).2, (abs_le.mp hf_b).1]
  · simp only [Pi.neg_apply] at hgt; linarith only [hgt, hbdy_z]

/-- **Lemma pointwise (subsolution implication, `[BBI2, Lemma 5.3 and Remark 5.4]`)**: every weak
viscosity subsolution of `(D_0)` is a classical-boundary viscosity subsolution of `(D_0)`. -/
theorem isLimitWeakViscositySubsolution_implies_classical {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {hN : 0 < N} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hc_nonneg : IsCoeffNonneg Ω c) (hext : IsExteriorSphereDomain hN Ω)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hbell : IsBoundaryElliptic hN Ω σ γ₀)
    {gMinus gPlus : SpatialVec N → ℝ} (hh : IsHeightRegularity Ω gMinus gPlus)
    {u : SpatialVec N → ℝ}
    (hsub : IsLimitWeakViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
      u) :
    IsLimitClassicalViscositySubsolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus lMinus
      u := by
  have hC1 := (isExteriorSphereDomain_iff.mp hext).1
  obtain ⟨hbel, habv, hsub_pde⟩ := isLimitWeakViscositySubsolution_iff.mp hsub
  rw [isLimitClassicalViscositySubsolution_iff, isLimitInteriorViscositySubsolution_iff]
  refine ⟨hbel, habv, fun x hx φ hφ htouch ↦ ?_,
    limit_weak_subsolution_le_boundary hreg hc_nonneg hext hbdy hbell hh hsub⟩
  rw [TauCeti.PDE.touchesFromAboveOn_iff, nhdsWithin_eq_nhds.mpr (hC1.isOpen.mem_nhds hx)] at htouch
  exact (hsub_pde x (subset_closure hx) φ hφ (TauCeti.PDE.touchesFromAboveOn_iff.mpr
    ⟨subset_closure hx, htouch.2.1, htouch.2.2.filter_mono nhdsWithin_le_nhds⟩)).resolve_right
      fun ⟨hfr, _⟩ ↦ Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hC1.isOpen) hfr hx

/-- **Lemma pointwise (supersolution implication, `[BBI2, Lemma 5.3 and Remark 5.4]`)**: every weak
viscosity supersolution of `(D_0)` is a classical-boundary viscosity supersolution of `(D_0)`. -/
theorem isLimitWeakViscositySupersolution_implies_classical {N k : ℕ} {L M : Type*}
    [Nonempty L] [Nonempty M] {hN : 0 < N} {Ω : Set (SpatialVec N)}
    {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
    {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
    {C_F : ℝ} {ω_F : ℝ → ℝ} (hreg : IsBellmanIsaacsRegular Ω σ b c f C_F ω_F)
    (hc_nonneg : IsCoeffNonneg Ω c) (hext : IsExteriorSphereDomain hN Ω)
    {β : ThinVec N → ℝ} {γPlus γMinus : ThinVec N → ThinVec N}
    {βPlus βMinus : ThinVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N} {β₀ : SpatialVec N → ℝ}
    {kPlus kMinus : SpatialVec N → SpatialVec N} {lPlus lMinus : SpatialVec N → ℝ}
    (hbdy : IsBoundaryRegularity Ω β γPlus γMinus βPlus βMinus γ₀ β₀ kPlus kMinus lPlus lMinus)
    (hbell : IsBoundaryElliptic hN Ω σ γ₀)
    {gMinus gPlus : SpatialVec N → ℝ} (hh : IsHeightRegularity Ω gMinus gPlus)
    {u : SpatialVec N → ℝ}
    (hsup : IsLimitWeakViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus u) :
    IsLimitClassicalViscositySupersolution Ω σ b c f gMinus gPlus β γ₀ β₀ kPlus kMinus lPlus
      lMinus u := by
  have hC1 := (isExteriorSphereDomain_iff.mp hext).1
  obtain ⟨hbel, habv, hsup_pde⟩ := isLimitWeakViscositySupersolution_iff.mp hsup
  rw [isLimitClassicalViscositySupersolution_iff, isLimitInteriorViscositySupersolution_iff]
  refine ⟨hbel, habv, fun x hx φ hφ htouch ↦ ?_,
    limit_boundary_le_weak_supersolution hreg hc_nonneg hext hbdy hbell hh hsup⟩
  rw [TauCeti.PDE.touchesFromBelowOn_iff, nhdsWithin_eq_nhds.mpr (hC1.isOpen.mem_nhds hx)] at htouch
  exact (hsup_pde x (subset_closure hx) φ hφ (TauCeti.PDE.touchesFromBelowOn_iff.mpr
    ⟨subset_closure hx, htouch.2.1, htouch.2.2.filter_mono nhdsWithin_le_nhds⟩)).resolve_right
      fun ⟨hfr, _⟩ ↦ Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hC1.isOpen) hfr hx

end PointwiseLemma

end Papers.arxiv_2604_05578
