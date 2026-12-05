module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31086.InequalityConstraints
public import Papers.arxiv_2609_31086.LinearExponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Real.Basic

/-!
# Linear-Exponential Convergence of Inequality-Constrained SPPI (§5.1)

Section 5.1 (`\label{thm:lin_exp_ineq}`) of Veronica Centorrino, Rawan Hoteit, Efe C. Balta, and
John Lygeros, *SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the
single-metric counterexample and a non-degenerate `n = 2, m = 2` joint witness.

## Main declarations

- **Global metric & weak contraction**: `ineqGlobalMetricMatrix`, `ineqGlobalMetricMatrix_posDef`,
  `ineqGlobalMetricMatrix_toEuclideanLin_ineqPack`, `ineqSPPIField_global_inner_le`,
  `ineqSPPI_global_weak_contraction`.
- **Linear-exponential convergence (`\label{thm:lin_exp_ineq}`, repaired)**: `lin_exp_ineq`.
- **Single-metric counterexample & joint witness**: `exists_ineq_no_single_metric_counterexample`,
  `ineq_convergence_witness_fin2_fin2`.

## Source correspondence

- `sections/inequality_constraints.tex`, `\label{thm:lin_exp_ineq}` (lines 165–236):
  `ineqGlobalMetricMatrix`, `ineqSPPIField_global_inner_le`, `ineqSPPI_global_weak_contraction`,
  `lin_exp_ineq`.

## Formalization Notes

- **`\label{thm:lin_exp_ineq}` (`sections/inequality_constraints.tex`, lines 165–236)**:
  requires `ContDiffAt ℝ 2` at `x⋆` and uses a global metric `P_glob` (`ineqGlobalMetricMatrix`)
  for non-expansiveness together with a local strong metric `P_loc` around `z⋆`; no single
  constant `P ≻ 0` works both globally and locally, and zero-prefactor decay in `P_glob` fails at
  `(0, 1 + Δξ)` (`exists_ineq_no_single_metric_counterexample`).
-/

public section

namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped ContDiff MatrixOrder NNReal RealInnerProductSpace

noncomputable section

/-! ### 1. Global Metric Matrix and Global Weak Contraction -/

section GlobalMetric
variable {n m : ℕ}

/-- Global block-diagonal metric matrix `P_glob = diag(I_n, (k_i^in k_p^in)⁻¹ I_m)` on
`IneqState n m` (`sections/inequality_constraints.tex`, line 172). -/
def ineqGlobalMetricMatrix (kPin kIin : ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 1 0 0 ((kIin * kPin)⁻¹ • 1)

theorem ineqGlobalMetricMatrix_def (kPin kIin : ℝ) :
    ineqGlobalMetricMatrix (n := n) (m := m) kPin kIin =
      Matrix.fromBlocks 1 0 0 ((kIin * kPin)⁻¹ • 1) := by rfl

theorem ineqGlobalMetricMatrix_posDef {kPin kIin : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    (ineqGlobalMetricMatrix (n := n) (m := m) kPin kIin).PosDef :=
  posDef_fromBlocks_diag Matrix.PosDef.one
    (Matrix.PosDef.one.smul (inv_pos.mpr (mul_pos hkIin hkPin)))

theorem ineqGlobalMetricMatrix_toEuclideanLin_ineqPack (kPin kIin : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin m)) :
    (ineqGlobalMetricMatrix kPin kIin).toEuclideanLin (ineqPack x ξ) =
      ineqPack x ((kIin * kPin)⁻¹ • ξ) := by
  ext (i | j) <;> simp [ineqGlobalMetricMatrix_def, ineqPack_def, Matrix.toEuclideanLin,
    Matrix.fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem ineqSPPIField_global_inner_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hass : Assumption1Ineq f g) {kPin kIin : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    (z₁ z₂ : IneqState n m) :
    let F := ineqSPPIField f g kPin kIin
    let P := ineqGlobalMetricMatrix (n := n) (m := m) kPin kIin
    ⟪z₁ - z₂, P.toEuclideanLin (F z₁ - F z₂)⟫ ≤ 0 := by
  have hass0 := (assumption1_zero_iff_assumption1Ineq f g 0 0).mpr hass
  have hle := sppidField_global_inner_le hass0 le_rfl one_pos le_rfl hkPin hkIin
    (ineqStateEquiv n m z₁) (ineqStateEquiv n m z₂)
  have hP : ineqStateEquiv n m ((ineqGlobalMetricMatrix kPin kIin).toEuclideanLin
      (ineqSPPIField f g kPin kIin z₁ - ineqSPPIField f g kPin kIin z₂)) =
      (sppidGlobalMetricMatrix (m := m) (0 : Matrix (Fin 0) (Fin n) ℝ) 0 1 kPin kIin).toEuclideanLin
        (sppidField f (affineEqMap 0 0) g 0 1 0 kPin kIin (ineqStateEquiv n m z₁) -
         sppidField f (affineEqMap 0 0) g 0 1 0 kPin kIin (ineqStateEquiv n m z₂)) := by
    rw [← ineqStateEquiv_ineqSPPIField f g (affineEqMap 0 0) 0 1 0 kPin kIin z₁,
      ← ineqStateEquiv_ineqSPPIField f g (affineEqMap 0 0) 0 1 0 kPin kIin z₂, ← map_sub]
    let d := ineqSPPIField f g kPin kIin z₁ - ineqSPPIField f g kPin kIin z₂
    change ineqStateEquiv n m ((ineqGlobalMetricMatrix kPin kIin).toEuclideanLin d) =
      (sppidGlobalMetricMatrix (m := m) (0 : Matrix (Fin 0) (Fin n) ℝ) 0 1 kPin kIin).toEuclideanLin
        (ineqStateEquiv n m d)
    conv_lhs => rw [← ineqPack_eta d]
    conv_rhs => rw [← ineqPack_eta d, ineqStateEquiv_ineqPack]
    rw [ineqGlobalMetricMatrix_toEuclideanLin_ineqPack, ineqStateEquiv_ineqPack,
      sppidGlobalMetricMatrix_toEuclideanLin_sppidPack]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  simpa only [← map_sub, ← hP, (ineqStateEquiv n m).inner_map_map] using hle

theorem ineqSPPI_global_weak_contraction
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hass : Assumption1Ineq f g) {kPin kIin : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin)
    {z₁ z₂ : ℝ → IneqState n m}
    (hz₁ : ∀ t ≥ 0, HasDerivWithinAt z₁ (ineqSPPIField f g kPin kIin (z₁ t)) (Set.Ici 0) t)
    (hz₂ : ∀ t ≥ 0, HasDerivWithinAt z₂ (ineqSPPIField f g kPin kIin (z₂ t)) (Set.Ici 0) t) :
    AntitoneOn (fun t ↦ (ineqGlobalMetricMatrix (n := n) (m := m) kPin kIin).weightedNorm
      (z₁ t - z₂ t)) (Set.Ici 0) := by
  have hass0 := (assumption1_zero_iff_assumption1Ineq f g 0 0).mpr hass
  let e := ineqStateEquiv n m
  let h₀ := affineEqMap (0 : Matrix (Fin 0) (Fin n) ℝ) 0
  have hanti := sppid_global_weak_contraction hass0 le_rfl one_pos le_rfl hkPin hkIin
    (z₁ := fun r ↦ e (z₁ r)) (z₂ := fun r ↦ e (z₂ r))
    (fun t ht ↦ by rw [← ineqStateEquiv_ineqSPPIField f g h₀ 0 1 0 kPin kIin (z₁ t)]
                   exact e.hasFDerivAt.comp_hasDerivWithinAt t (hz₁ t ht))
    (fun t ht ↦ by rw [← ineqStateEquiv_ineqSPPIField f g h₀ 0 1 0 kPin kIin (z₂ t)]
                   exact e.hasFDerivAt.comp_hasDerivWithinAt t (hz₂ t ht))
  have hwn : ∀ t : ℝ, (sppidGlobalMetricMatrix (m := m) (0 : Matrix (Fin 0) (Fin n) ℝ) 0 1 kPin
      kIin).weightedNorm (e (z₁ t) - e (z₂ t)) =
      (ineqGlobalMetricMatrix kPin kIin).weightedNorm (z₁ t - z₂ t) := fun t ↦ by
    refine (sq_eq_sq₀ (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _)).mp ?_
    have hP0 := sppidGlobalMetricMatrix_posDef (m := m) (0 : Matrix (Fin 0) (Fin n) ℝ)
      le_rfl one_pos hkPin hkIin
    have hP := ineqGlobalMetricMatrix_posDef (n := n) (m := m) hkPin hkIin
    rw [Matrix.weightedNorm_sq_of_posSemidef hP0.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef, ← map_sub]
    let d := z₁ t - z₂ t
    have hlin : (sppidGlobalMetricMatrix (m := m) (0 : Matrix (Fin 0) (Fin n) ℝ) 0 1 kPin
        kIin).toEuclideanLin (e d) = e ((ineqGlobalMetricMatrix kPin kIin).toEuclideanLin d) := by
      conv_lhs => rw [← ineqPack_eta d, ineqStateEquiv_ineqPack]
      conv_rhs => rw [← ineqPack_eta d]
      rw [ineqGlobalMetricMatrix_toEuclideanLin_ineqPack, ineqStateEquiv_ineqPack,
        sppidGlobalMetricMatrix_toEuclideanLin_sppidPack]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    rw [hlin, e.inner_map_map]
  simpa only [Function.comp_def, hwn] using hanti

end GlobalMetric

/-! ### 2. Linear-Exponential Convergence (`\label{thm:lin_exp_ineq}`, Repaired) -/

section LinearExponentialTheorem

private lemma isStronglyInfContractingOn_reindex {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (σ : Fin d₁ ≃ Fin d₂) (E : EuclideanSpace ℝ (Fin d₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂))
    (hE : ∀ w k, E w k = w (σ.symm k)) (hEs : ∀ u i, E.symm u i = u (σ i))
    {P₀ : Matrix (Fin d₂) (Fin d₂) ℝ} {c : ℝ} {wStar : EuclideanSpace ℝ (Fin d₁)} {r₀ : ℝ}
    {G₀ : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin d₂)}
    (hcontr : IsStronglyInfContractingOn P₀ c (Metric.ball (E wStar) r₀) (fun _ ↦ G₀)) :
    IsStronglyInfContractingOn (P₀.reindex σ.symm σ.symm) c (Metric.ball wStar r₀)
      (fun _ w ↦ E.symm (G₀ (E w))) := by
  rw [isStronglyInfContractingOn_iff] at hcontr ⊢
  obtain ⟨hP₀, hc, _, _, hcd₀, hmu₀⟩ := hcontr
  have hP' : (P₀.reindex σ.symm σ.symm).PosDef := hP₀.submatrix σ.injective
  have hball : ∀ w ∈ Metric.ball wStar r₀, E w ∈ Metric.ball (E wStar) r₀ := fun w hw ↦ by
    rwa [Metric.mem_ball, dist_eq_norm, ← map_sub, E.norm_map, ← dist_eq_norm]
  have hcd : ContDiffOn ℝ 1 (fun w ↦ E.symm (G₀ (E w))) (Metric.ball wStar r₀) :=
    E.symm.contDiff.contDiffOn.comp ((hcd₀ 0 le_rfl).comp E.contDiff.contDiffOn hball)
      fun _ _ ↦ mem_univ _
  refine ⟨hP', hc, Metric.isOpen_ball, convex_ball wStar r₀, fun _ _ ↦ hcd, fun _ _ w hw ↦ ?_⟩
  have hG0_diff : DifferentiableAt ℝ G₀ (E w) :=
    ((hcd₀ 0 le_rfl).contDiffAt (Metric.isOpen_ball.mem_nhds (hball w hw))).differentiableAt
      one_ne_zero
  have hG_fd : HasFDerivAt (fun u ↦ E.symm (G₀ (E u)))
      (E.symm.toContinuousLinearMap.comp
        ((fderiv ℝ G₀ (E w)).comp E.toContinuousLinearMap)) w :=
    E.symm.hasFDerivAt.comp w (hG0_diff.hasFDerivAt.comp w E.hasFDerivAt)
  have hjac : jacobianMatrix (fun u ↦ E.symm (G₀ (E u))) w =
      (jacobianMatrix G₀ (E w)).reindex σ.symm σ.symm := by
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
    rw [jacobianMatrix_toEuclideanLin_apply hG_fd.differentiableAt, hG_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    change E.symm ((fderiv ℝ G₀ (E w)) (E v)) = _
    rw [← jacobianMatrix_toEuclideanLin_apply hG0_diff (E v)]
    ext i
    simp only [hEs, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact (Equiv.sum_comp σ fun k ↦
      jacobianMatrix G₀ (E w) (σ i) k * E v k).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by rw [hE v (σ j), σ.symm_apply_apply])
  have hlmi0 := (weightedLogNorm_le_iff_lmi hP₀ (jacobianMatrix G₀ (E w)) (-c)).mp
    (hmu₀ 0 le_rfl (E w) (hball w hw))
  rw [hjac]
  exact (weightedLogNorm_le_iff_lmi hP' _ (-c)).mpr (lmi_reindex hlmi0 σ)

/-- **Linear-exponential convergence of inequality SPPI (`\label{thm:lin_exp_ineq}`, repaired)**:
under `Assumption1Ineq`, `ContDiffAt ℝ 2` at `x⋆`, strict complementarity, LICQ, and SOSC at
`(x⋆, ξ⋆)`, for any `k_p^in, k_i^in > 0`:
1. `z⋆ = (x⋆, ξ⋆)` is the unique KKT equilibrium (`ineqKKTStateSet = {z⋆}`).
2. SPPI is globally weakly contracting in `P_glob = diag(I_n, (k_i^in k_p^in)⁻¹ I_m)`.
3. There exists a local contraction metric `P_loc ≻ 0` and rate `c_loc > 0` such that SPPI is
   strongly infinitesimally contracting on a ball around `z⋆` in `P_loc`.
4. Every trajectory `z` on `[0, ∞)` is non-expansive in `P_glob`, converges asymptotically to
   `z⋆`, enters the `δ`-ball in finite time `T₀ ≥ 0`, and decays exponentially in `P_loc`. -/
theorem lin_exp_ineq {n m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hass : Assumption1Ineq f g) {xStar : EuclideanSpace ℝ (Fin n)}
    {ξStar : EuclideanSpace ℝ (Fin m)} (hf₂ : ContDiffAt ℝ 2 f xStar)
    (hg₂ : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar)
    (hkkt : IsIneqKKT f g xStar ξStar) (hsc : HasStrictComplementarity g xStar ξStar)
    (hlicq : HasIneqLICQ g xStar) (hsosc : HasIneqSOSC f g xStar ξStar)
    {kPin kIin : ℝ} (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    let zStar := ineqPack xStar ξStar
    let F := ineqSPPIField f g kPin kIin
    let PGlob := ineqGlobalMetricMatrix (n := n) (m := m) kPin kIin
    let e := ineqStateFinEquiv n m
    (∀ z, z ∈ ineqKKTStateSet f g ↔ z = zStar) ∧
    PGlob.PosDef ∧
    (∀ z₁ z₂ : IneqState n m, ⟪z₁ - z₂, PGlob.toEuclideanLin (F z₁ - F z₂)⟫ ≤ 0) ∧
    ∃ (PLoc : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) (c r₀ δ : ℝ),
      PLoc.PosDef ∧ 0 < c ∧ 0 < r₀ ∧ 0 < δ ∧
      IsStronglyInfContractingOn (PLoc.reindex finSumFinEquiv finSumFinEquiv) (c / 2)
        (Metric.ball (e zStar) r₀) (fun _ w ↦ e (F (e.symm w))) ∧
      ∀ z : ℝ → IneqState n m, (∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) →
        AntitoneOn (fun t ↦ PGlob.weightedNorm (z t - zStar)) (Set.Ici 0) ∧
        Tendsto z atTop (𝓝 zStar) ∧
        (∀ t₀ ≥ 0, ‖z t₀ - zStar‖ < δ → ∀ t ≥ t₀, z t ∈ Metric.ball zStar r₀ ∧
          PLoc.weightedNorm (z t - zStar) ≤
            Real.exp (-(c / 2) * (t - t₀)) * PLoc.weightedNorm (z t₀ - zStar)) ∧
        (∃ T₀ ≥ 0, ∀ t ≥ T₀, z t ∈ Metric.ball zStar r₀ ∧
          PLoc.weightedNorm (z t - zStar) ≤
            Real.exp (-(c / 2) * (t - T₀)) * PLoc.weightedNorm (z T₀ - zStar)) := by
  intro zStar F PGlob e
  have hass0 := (assumption1_zero_iff_assumption1Ineq f g 0 0).mpr hass
  let h₀ := affineEqMap (0 : Matrix (Fin 0) (Fin n) ℝ) 0
  let eIneq := ineqStateEquiv n m
  obtain ⟨huniq0, _, _, PLoc0, c, r₀, δ, hPLoc0, hc_pos, hr₀, hδ, hcontr0, htraj0⟩ :=
    lin_exp_eq_ineq hass0 hf₂ hg₂ ((isKKT_zero_eq_iff f h₀ g xStar 0 ξStar).mpr hkkt)
      hsc ((hasLICQ_zero_eq_iff h₀ g xStar).mpr hlicq)
      ((hasSOSC_zero_eq_iff f h₀ g xStar 0 ξStar).mpr hsosc) one_pos one_pos le_rfl hkPin hkIin
  let idxIneq : Fin n ⊕ Fin m ≃ Fin n ⊕ (Fin 0 ⊕ Fin m) :=
    (Equiv.refl (Fin n)).sumCongr (Equiv.emptySum (Fin 0) (Fin m)).symm
  let σ : Fin (n + m) ≃ Fin (n + (0 + m)) :=
    finSumFinEquiv.symm.trans (idxIneq.trans (equivSPPIDIdx n 0 m))
  let Eσ : EuclideanSpace ℝ (Fin (n + m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + (0 + m))) :=
    e.symm.trans (eIneq.trans (sppidStateFinEquiv n 0 m))
  have hE : ∀ w k, Eσ w k = w (σ.symm k) := fun w k ↦ by
    let z := e.symm w; let x := ineqPrimal z; let ξ := ineqXi z
    have hzw : w = e (ineqPack x ξ) := by simp [z, x, ξ]
    rw [hzw]
    dsimp only [Eσ, LinearIsometryEquiv.trans_apply]
    rw [e.symm_apply_apply,
      show eIneq (ineqPack x ξ) = sppidPack x 0 ξ from ineqStateEquiv_ineqPack x ξ,
      sppidStateFinEquiv_apply, ineqStateFinEquiv_apply]
    rcases hk : (equivSPPIDIdx n 0 m).symm k with i | (i0 | j)
    · have hσ : finSumFinEquiv.symm (σ.symm k) = Sum.inl i := by
        simp only [σ, Equiv.symm_trans_apply, Equiv.apply_symm_apply, hk, idxIneq]
        rfl
      rw [hσ]; simp
    · exact Fin.elim0 i0
    · have hσ : finSumFinEquiv.symm (σ.symm k) = Sum.inr j := by
        simp only [σ, Equiv.symm_trans_apply, Equiv.apply_symm_apply, hk, idxIneq]
        rfl
      rw [hσ]; simp
  have hEs : ∀ u i, Eσ.symm u i = u (σ i) := fun u i ↦ by
    have h1 := hE (Eσ.symm u) (σ i)
    rw [Eσ.apply_symm_apply, σ.symm_apply_apply] at h1
    exact h1.symm
  let PLoc := PLoc0.reindex idxIneq.symm idxIneq.symm
  have hPLoc_pd : PLoc.PosDef := hPLoc0.submatrix idxIneq.injective
  have : NeZero (n + m) := ⟨by have := NeZero.ne n; omega⟩
  have : NeZero (n + (0 + m)) := ⟨by have := NeZero.ne n; omega⟩
  have hP_re : PLoc.reindex finSumFinEquiv finSumFinEquiv =
      (PLoc0.reindex (equivSPPIDIdx n 0 m) (equivSPPIDIdx n 0 m)).reindex σ.symm σ.symm := by
    ext k₁ k₂
    simp only [PLoc, σ, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.trans_apply, Equiv.symm_apply_apply]
  let G₀ : EuclideanSpace ℝ (Fin (n + (0 + m))) → EuclideanSpace ℝ (Fin (n + (0 + m))) :=
    fun w' ↦ sppidStateFinEquiv n 0 m (sppidField f h₀ g 1 1 0 kPin kIin
      ((sppidStateFinEquiv n 0 m).symm w'))
  have hG_re : (fun w ↦ e (F (e.symm w))) = fun w ↦ Eσ.symm (G₀ (Eσ w)) := funext fun w ↦ by
    apply Eσ.injective
    rw [Eσ.apply_symm_apply]
    dsimp only [Eσ, G₀, eIneq, LinearIsometryEquiv.trans_apply]
    rw [e.symm_apply_apply, (sppidStateFinEquiv n 0 m).symm_apply_apply,
      ineqStateEquiv_ineqSPPIField f g h₀ 1 1 0 kPin kIin (e.symm w)]
  have hE_star : Eσ (e zStar) = sppidStateFinEquiv n 0 m (sppidPack xStar 0 ξStar) := by
    simp [Eσ, eIneq, zStar]
  have hcontr0' : IsStronglyInfContractingOn
      (PLoc0.reindex (equivSPPIDIdx n 0 m) (equivSPPIDIdx n 0 m)) (c / 2)
      (Metric.ball (Eσ (e zStar)) r₀) (fun _ ↦ G₀) := by
    rw [hE_star]
    dsimp only [G₀, h₀]
    exact hcontr0
  have hcontr : IsStronglyInfContractingOn (PLoc.reindex finSumFinEquiv finSumFinEquiv) (c / 2)
      (Metric.ball (e zStar) r₀) (fun _ w ↦ e (F (e.symm w))) := by
    rw [hP_re, hG_re]
    exact isStronglyInfContractingOn_reindex σ Eσ hE hEs hcontr0'
  have hwn_eq : ∀ u : IneqState n m,
      PLoc.weightedNorm u = PLoc0.weightedNorm (eIneq u) := fun u ↦ by
    refine (sq_eq_sq₀ (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _)).mp ?_
    rw [Matrix.weightedNorm_sq_of_posSemidef hPLoc_pd.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hPLoc0.posSemidef]
    have hu_eq : ∀ q : Fin n ⊕ Fin m, (eIneq u).ofLp (idxIneq q) = u.ofLp q := by
      rintro (i | j)
      · exact sppidPrimal_ineqStateEquiv u i
      · exact sppidXi_ineqStateEquiv u j
    have hP_eq : ∀ a b : Fin n ⊕ Fin m, PLoc a b = PLoc0 (idxIneq a) (idxIneq b) := fun a b ↦ by
      dsimp only [PLoc]; rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    have hre : PLoc0.toEuclideanLin (eIneq u) = eIneq (PLoc.toEuclideanLin u) := by
      ext (i | (i | j))
      · dsimp only [eIneq]
        rw [← sppidPrimal_apply (ineqStateEquiv n m (PLoc.toEuclideanLin u)) i,
          sppidPrimal_ineqStateEquiv]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        exact (Equiv.sum_comp idxIneq _).symm.trans
          (Finset.sum_congr rfl fun q _ ↦ by rw [hP_eq (Sum.inl i) q, hu_eq q]; rfl)
      · exact Fin.elim0 i
      · dsimp only [eIneq]
        rw [← sppidXi_apply (ineqStateEquiv n m (PLoc.toEuclideanLin u)) j,
          sppidXi_ineqStateEquiv]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        exact (Equiv.sum_comp idxIneq _).symm.trans
          (Finset.sum_congr rfl fun q _ ↦ by rw [hP_eq (Sum.inr j) q, hu_eq q]; rfl)
    rw [hre, eIneq.inner_map_map]
  have hsymm_star : eIneq.symm (sppidPack xStar 0 ξStar) = zStar :=
    (ineqStateEquiv_symm_sppidPack xStar 0 ξStar).trans (ineqPack_def xStar ξStar).symm
  refine ⟨fun z ↦ ?_, ineqGlobalMetricMatrix_posDef hkPin hkIin,
    ineqSPPIField_global_inner_le hass hkPin hkIin,
    PLoc, c, r₀, δ, hPLoc_pd, hc_pos, hr₀, hδ, hcontr, fun z hz ↦ ?_⟩
  · rw [← ineqStateEquiv_mem_kktStateSet_iff f h₀ g z, huniq0 (eIneq z)]
    exact ⟨fun h ↦ by
        have h1 := congrArg eIneq.symm h
        rwa [eIneq.symm_apply_apply, hsymm_star] at h1,
      fun h ↦ by simp [h, eIneq, zStar]⟩
  · obtain ⟨_, hlim0, hloc0, ⟨T₀, hT₀, hexp0⟩⟩ := htraj0 (fun r ↦ eIneq (z r)) fun r hr ↦ by
      rw [← ineqStateEquiv_ineqSPPIField f g h₀ 1 1 0 kPin kIin (z r)]
      exact eIneq.hasFDerivAt.comp_hasDerivWithinAt r (hz r hr)
    refine ⟨ineqSPPI_global_weak_contraction hass hkPin hkIin hz (fun s _ ↦ ?_), ?_,
      fun t₀ ht₀ hlt t ht ↦ ?_, ⟨T₀, hT₀, fun t ht ↦ ?_⟩⟩
    · have hFz : F zStar = 0 :=
        (ineqSPPIPack_eq_zero_iff_isIneqKKT f g hkPin hkIin xStar ξStar).mpr hkkt
      change HasDerivWithinAt (fun _ : ℝ ↦ zStar) (F zStar) (Set.Ici 0) s
      rw [hFz]; exact hasDerivWithinAt_const s (Set.Ici 0) zStar
    · have hlim := eIneq.symm.continuous.tendsto _ |>.comp hlim0
      simpa only [Function.comp_def, eIneq.symm_apply_apply, hsymm_star] using hlim
    · have hlt' : ‖eIneq (z t₀) - sppidPack xStar 0 ξStar‖ < δ := by
        rwa [← ineqStateEquiv_ineqPack xStar ξStar, ← map_sub, eIneq.norm_map]
      obtain ⟨hb, hexp⟩ := hloc0 t₀ ht₀ hlt' t ht
      rw [← ineqStateEquiv_ineqPack xStar ξStar, Metric.mem_ball, dist_eq_norm, ← map_sub,
        eIneq.norm_map, ← dist_eq_norm, ← Metric.mem_ball] at hb
      rw [← ineqStateEquiv_ineqPack xStar ξStar, ← map_sub, ← map_sub, ← hwn_eq, ← hwn_eq] at hexp
      exact ⟨hb, hexp⟩
    · obtain ⟨hb, hexp⟩ := hexp0 t ht
      rw [← ineqStateEquiv_ineqPack xStar ξStar, Metric.mem_ball, dist_eq_norm, ← map_sub,
        eIneq.norm_map, ← dist_eq_norm, ← Metric.mem_ball] at hb
      rw [← ineqStateEquiv_ineqPack xStar ξStar, ← map_sub, ← map_sub, ← hwn_eq, ← hwn_eq] at hexp
      exact ⟨hb, hexp⟩

end LinearExponentialTheorem

/-! ### 3. Single-Metric Counterexample and `n = 2, m = 2` Joint Witness -/

section CounterexampleAndWitness

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma hasGradientAt_err2IneqF (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * (Real.exp (y 0 ^ 2) - 1) - y 0)
      (WithLp.toLp 2 ![x 0 * Real.exp (x 0 ^ 2) - 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hs : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (r ^ 2) - 1) - r)
      (x 0 * Real.exp (x 0 ^ 2) - 1) (x 0) := by
    have hex : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2) - 1)
        ((2 * x 0) * Real.exp (x 0 ^ 2)) (x 0) := by
      simpa only [mul_comm (Real.exp (x 0 ^ 2))] using
        (((hasDerivAt_pow 2 (x 0)).congr_deriv (by simp)).exp).sub_const 1
    exact ((hex.const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id (x 0))).congr_deriv (by simp; ring)
  refine (hs.comp_hasFDerivAt x (p₀.hasFDerivAt (x := x))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  change (x 0 * Real.exp (x 0 ^ 2) - 1) * v 0 =
    ⟪WithLp.toLp 2 ![x 0 * Real.exp (x 0 ^ 2) - 1], v⟫
  simp only [PiLp.inner_apply, Fin.sum_univ_one, Matrix.cons_val_fin_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- **Single-metric counterexample (`\label{thm:lin_exp_ineq}`)**: on `n = 1, m = 1`,
`f(x) = (1/2)(exp(x₀²) - 1) - x₀`, `g(x) = x₀`, `x⋆ = 0`, `ξ⋆ = 1`, all assumptions hold at
`z⋆ = (0, 1)`, yet for any `k_p^in, k_i^in > 0`:
1. No single constant `P ≻ 0` is both globally weakly contracting (even on the nonnegative dual
   orthant) and locally strongly contracting around `z⋆`.
2. Zero-prefactor exponential decay in `P_glob` fails at `z₀ = (0, 1 + Δξ)` for `Δξ ≥ -1`,
   `Δξ ≠ 0`. -/
theorem exists_ineq_no_single_metric_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      (1 / 2 : ℝ) * (Real.exp (x 0 ^ 2) - 1) - x 0
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x 0]
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let ξStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let zStar : IneqState 1 1 := ineqPack xStar ξStar
    let e := ineqStateFinEquiv 1 1
    Assumption1Ineq f g ∧ ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧
      IsIneqKKT f g xStar ξStar ∧ HasStrictComplementarity g xStar ξStar ∧
      HasIneqLICQ g xStar ∧ HasIneqSOSC f g xStar ξStar ∧
      ∀ {kPin kIin : ℝ}, 0 < kPin → 0 < kIin →
        let F := ineqSPPIField f g kPin kIin
        let PGlob := ineqGlobalMetricMatrix (n := 1) (m := 1) kPin kIin
        (¬ ∃ (P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) (c r₀ : ℝ),
            P.PosDef ∧ 0 < c ∧ 0 < r₀ ∧
            (∀ z₁ z₂, ineqXi z₁ ∈ nonnegOrthant 1 → ineqXi z₂ ∈ nonnegOrthant 1 →
              ⟪z₁ - z₂, P.toEuclideanLin (F z₁ - F z₂)⟫ ≤ 0) ∧
            IsStronglyInfContractingOn (P.reindex finSumFinEquiv finSumFinEquiv) c
              (Metric.ball (e zStar) r₀) (fun _ w ↦ e (F (e.symm w)))) ∧
        (∀ {Δξ : ℝ}, -1 ≤ Δξ → Δξ ≠ 0 →
          let z₀ : IneqState 1 1 := ineqPack 0 (WithLp.toLp 2 ![1 + Δξ])
          ⟪z₀ - zStar, PGlob.toEuclideanLin (F z₀ - F zStar)⟫ = 0 ∧
          ∀ {z : ℝ → IneqState 1 1} {c : ℝ}, 0 < c → z 0 = z₀ →
            (∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) →
            ¬ ∀ t ≥ 0, PGlob.weightedNorm (z t - zStar) ≤
              Real.exp (-c * t) * PGlob.weightedNorm (z 0 - zStar)) := by
  intro f g xStar ξStar zStar e
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    let ψ : ℝ → ℝ := fun s ↦ s * Real.exp (s ^ 2) - 1
    have hψ_der : ∀ s : ℝ, HasDerivAt ψ ((1 + 2 * s ^ 2) * Real.exp (s ^ 2)) s := fun s ↦ by
      have hs2 : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2)) ((2 * s) * Real.exp (s ^ 2)) s := by
        simpa only [mul_comm (Real.exp (s ^ 2))] using ((hasDerivAt_pow 2 s).congr_deriv (by
          simp)).exp
      exact (((hasDerivAt_id s).mul hs2).sub_const 1).congr_deriv (by simp only [id_eq]; ring)
    have hψ_mono : Monotone ψ := monotone_of_deriv_nonneg
      (fun s ↦ (hψ_der s).differentiableAt) (fun s ↦ by rw [(hψ_der s).deriv]; positivity)
    have hφ_der : ∀ s : ℝ,
        HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (r ^ 2) - 1) - r) (ψ s) s := fun s ↦ by
      have hs2 : HasDerivAt (fun r : ℝ ↦ Real.exp (r ^ 2) - 1) ((2 * s) * Real.exp (s ^ 2)) s := by
        simpa only [mul_comm (Real.exp (s ^ 2))] using
          (((hasDerivAt_pow 2 s).congr_deriv (by simp)).exp).sub_const 1
      exact ((hs2.const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id s)).congr_deriv
        (by dsimp only [ψ]; simp; ring)
    exact (Monotone.convexOn_univ_of_deriv (fun s ↦ (hφ_der s).differentiableAt)
      (fun a b hab ↦ by rw [(hφ_der a).deriv, (hφ_der b).deriv]; exact hψ_mono hab)).comp_linearMap
      p₀.toLinearMap
  have hf_cd : ContDiff ℝ 2 f :=
    (contDiff_const.mul (((p₀.contDiff.pow 2).exp).sub contDiff_const)).sub p₀.contDiff
  have hg_cd : ContDiff ℝ 2 g := by
    rw [show g = fun x ↦ x 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from
      funext fun x ↦ by ext j; fin_cases j; simp [g, EuclideanSpace.single]]
    exact p₀.contDiff.smul contDiff_const
  have hass : Assumption1Ineq f g := (assumption1Ineq_iff f g).mpr
    ⟨hf_conv, hf_cd.of_le (by norm_num),
      fun j ↦ by fin_cases j; exact p₀.toLinearMap.convexOn convex_univ,
      hg_cd.of_le (by norm_num), WithLp.toLp 2 ![-1], fun j ↦ by fin_cases j; norm_num [g]⟩
  have hgrad_f : ∀ x, gradient f x = WithLp.toLp 2 ![x 0 * Real.exp (x 0 ^ 2) - 1] :=
    fun x ↦ (hasGradientAt_err2IneqF x).gradient
  have hgrad_g0 : ∀ x, gradient (fun y ↦ g y 0) x = WithLp.toLp 2 ![1] := fun x ↦
    HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
      ((p₀.hasFDerivAt (x := x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [p₀, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply])))
  have hkkt : IsIneqKKT f g xStar ξStar := by
    rw [isIneqKKT_iff]
    refine ⟨?_, fun j ↦ by fin_cases j; simp [g, xStar],
      fun j ↦ by fin_cases j; norm_num [ξStar], fun j ↦ by fin_cases j; simp [g, xStar]⟩
    ext i; fin_cases i
    rw [PiLp.add_apply, hgrad_f, jacobianMatrix_transpose_toEuclideanLin_eq_sum, Fin.sum_univ_one,
      hgrad_g0]
    simp [xStar, ξStar]
  have hsc : HasStrictComplementarity g xStar ξStar := fun j _ ↦ by
    fin_cases j; norm_num [ξStar]
  have hlicq : HasIneqLICQ g xStar := by
    rw [hasIneqLICQ_iff_forall_sum_eq_zero]; intro mu _ hsum
    rw [Fin.sum_univ_one, hgrad_g0] at hsum
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hsum
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one, mul_one,
      PiLp.zero_apply] at h0
    exact funext fun j ↦ by fin_cases j; exact h0
  have hsosc : HasIneqSOSC f g xStar ξStar := by
    rw [hasIneqSOSC_iff]; intro d hd hd_ne; exfalso; apply hd_ne
    rw [mem_ineqCriticalCone_iff] at hd
    have h0 := hd.2 0 (by rw [mem_activeSet_iff]; simp [g, xStar]) (by norm_num [ξStar])
    rw [hgrad_g0, PiLp.inner_apply, Fin.sum_univ_one] at h0
    simp only [Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, mul_one] at h0
    ext i; fin_cases i; exact h0
  refine ⟨hass, hf_cd, hg_cd, hkkt, hsc, hlicq, hsosc, fun {kPin kIin} hkPin hkIin ↦ ?_⟩
  intro F PGlob
  have hF_eval : ∀ x₀ ξ₀ : ℝ,
      let r := if ξ₀ + kPin * x₀ ≤ 0 then 0 else ξ₀ + kPin * x₀
      F (ineqPack (WithLp.toLp 2 ![x₀]) (WithLp.toLp 2 ![ξ₀])) =
        ineqPack (WithLp.toLp 2 ![-(x₀ * Real.exp (x₀ ^ 2) - 1 + r)])
          (WithLp.toLp 2 ![kIin * (r - ξ₀)]) := fun x₀ ξ₀ ↦ by
    intro r
    have hrel : reluVec (WithLp.toLp 2 ![ξ₀] + kPin • g (WithLp.toLp 2 ![x₀])) =
        WithLp.toLp 2 ![r] := by
      ext j; fin_cases j
      simp only [reluVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, g,
        Matrix.cons_val_fin_one, r]
      split_ifs with hle
      · exact max_eq_right hle
      · exact max_eq_left (not_le.mp hle).le
    rw [show F = ineqSPPIField f g kPin kIin from rfl, ineqSPPIField_ineqPack,
      ineqSPPIPrimalField_def, antiWindupIneqField_def, hrel, hgrad_f]
    congr 1
    · ext i; fin_cases i
      rw [PiLp.sub_apply, PiLp.neg_apply, jacobianMatrix_transpose_toEuclideanLin_eq_sum,
        Fin.sum_univ_one, hgrad_g0]
      simp [sub_eq_add_neg]; ring
    · ext j; fin_cases j; simp
  refine ⟨?_, fun {Δξ} hΔ1 hΔne ↦ ?_⟩
  · rintro ⟨P, c, r₀, hP, hc, hr₀, hweak, hcontr⟩
    let e₀ : IneqState 1 1 := ineqPack (WithLp.toLp 2 ![1]) 0
    let e₁ : IneqState 1 1 := ineqPack 0 (WithLp.toLp 2 ![1])
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        show e₀ = ineqPack (WithLp.toLp 2 ![1]) 0 from rfl, norm_sq_ineqPack]
      simp [EuclideanSpace.norm_sq_eq]
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        show e₁ = ineqPack (0 : EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![1]) from rfl,
        norm_sq_ineqPack]
      simp [EuclideanSpace.norm_sq_eq]
    have hp₀₀_pos : 0 < ⟪e₀, P.toEuclideanLin e₀⟫ := by
      have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
      have hwn := (Matrix.weightedNorm_eq_zero_iff_of_posDef hP).not.mpr he₀_ne
      rw [← Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef]
      exact sq_pos_of_pos (lt_of_le_of_ne (Matrix.weightedNorm_nonneg P e₀) (Ne.symm hwn))
    have hp₁₁_pos : 0 < ⟪e₁, P.toEuclideanLin e₁⟫ := by
      have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₁_norm; norm_num at he₁_norm
      have hwn := (Matrix.weightedNorm_eq_zero_iff_of_posDef hP).not.mpr he₁_ne
      rw [← Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef]
      exact sq_pos_of_pos (lt_of_le_of_ne (Matrix.weightedNorm_nonneg P e₁) (Ne.symm hwn))
    let p₀₀ := ⟪e₀, P.toEuclideanLin e₀⟫
    let p₀₁ := ⟪e₀, P.toEuclideanLin e₁⟫
    let p₁₁ := ⟪e₁, P.toEuclideanLin e₁⟫
    have hp₀₁_pos : 0 < p₀₁ := by
      let tEps := min (r₀ / 2) (1 / 2)
      have htEps_pos : 0 < tEps := lt_min (half_pos hr₀) (by norm_num)
      let zEps := zStar + tEps • e₁
      have hzEps_eq : zEps = ineqPack (WithLp.toLp 2 ![0]) (WithLp.toLp 2 ![1 + tEps]) := by
        ext (i | j)
        · fin_cases i; simp [zEps, zStar, xStar, e₁]
        · fin_cases j; simp [zEps, zStar, ξStar, e₁]
      have hzEps_ball : e zEps ∈ Metric.ball (e zStar) r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, ← map_sub, e.norm_map]
        simp only [zEps, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htEps_pos.le,
          he₁_norm, mul_one]
        exact (min_le_left _ _).trans_lt (half_lt_self hr₀)
      have hin := inner_sub_le_of_logNorm_ball hcontr.1 c (hcontr.2.2.2.2.1 0 le_rfl)
        (hcontr.2.2.2.2.2 0 le_rfl) (Metric.mem_ball_self hr₀) hzEps_ball
      have hFz0 : F zStar = 0 := (ineqSPPIPack_eq_zero_iff_isIneqKKT f g hkPin hkIin
        xStar ξStar).mpr hkkt
      have hFeps : F zEps = -tEps • e₀ := by
        have hgt0 : ¬ (1 + tEps + kPin * 0 ≤ 0) := by linarith
        rw [hzEps_eq, hF_eval 0 (1 + tEps)]
        dsimp only; rw [ite_eq_right hgt0]
        ext (i | j)
        · fin_cases i; simp [e₀]
        · fin_cases j; simp [e₀]
      have hP_cong : ∀ z₁ z₂ : IneqState 1 1,
          ⟪e z₁, (P.reindex finSumFinEquiv finSumFinEquiv).toEuclideanLin (e z₂)⟫ =
            ⟪z₁, P.toEuclideanLin z₂⟫ := fun z₁ z₂ ↦ by
        have hre : (P.reindex finSumFinEquiv finSumFinEquiv).toEuclideanLin (e z₂) =
            e (P.toEuclideanLin z₂) := by
          ext k; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Matrix.reindex_apply, Matrix.submatrix_apply, ineqStateFinEquiv_apply, e]
          exact Equiv.sum_comp finSumFinEquiv.symm fun j ↦ P (finSumFinEquiv.symm k) j * z₂ j
        rw [hre, e.inner_map_map]
      have hin' : ⟪zEps - zStar, P.toEuclideanLin (F zEps - F zStar)⟫ ≤
          -c * P.weightedNorm (zEps - zStar) ^ 2 := by
        dsimp only at hin
        rwa [e.symm_apply_apply, e.symm_apply_apply, ← map_sub, ← map_sub, hP_cong,
          Matrix.weightedNorm_sq_of_posSemidef hcontr.1.posSemidef, hP_cong,
          ← Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef] at hin
      rw [show zEps - zStar = tEps • e₁ from add_sub_cancel_left zStar _, hFz0, sub_zero, hFeps]
        at hin'
      simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial,
        Matrix.weightedNorm_sq_of_posSemidef hP.posSemidef] at hin'
      have hp₀₁_eq : ⟪e₁, P.toEuclideanLin e₀⟫ = p₀₁ := by
        rw [Matrix.inner_toEuclideanLin_comm hP.isHermitian, real_inner_comm]
      rw [hp₀₁_eq, show ⟪e₁, P.toEuclideanLin e₁⟫ = p₁₁ from rfl] at hin'
      have hneg_pos : 0 < c * (tEps * (tEps * p₁₁)) := by positivity
      have hmul_pos : 0 < tEps * (tEps * p₀₁) := by linarith
      exact pos_of_mul_pos_right (pos_of_mul_pos_right hmul_pos htEps_pos.le) htEps_pos.le
    let s := -(p₀₀ + 1) / p₀₁
    let C₀ := s + kPin + kIin * kPin * (p₀₁ + s * p₁₁)
    let x₀ := |C₀| + 1
    let ξBase := |s| + 2
    let b₀ := (1 + 2 * x₀ ^ 2) * Real.exp (x₀ ^ 2)
    have hx₀_ge1 : 1 ≤ x₀ := by dsimp only [x₀]; linarith [abs_nonneg C₀]
    let w₀ : IneqState 1 1 := ineqPack (WithLp.toLp 2 ![x₀]) (WithLp.toLp 2 ![ξBase])
    let v : IneqState 1 1 := e₀ + s • e₁
    let u : IneqState 1 1 := -(b₀ + s + kPin) • e₀ + (kIin * kPin) • e₁
    have hF_line : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (w₀ + t • v) =
        -((x₀ + t) * Real.exp ((x₀ + t) ^ 2) - 1 + (ξBase + t * s) + kPin * (x₀ + t)) • e₀ +
          (kIin * kPin * (x₀ + t)) • e₁ := fun t ht ↦ by
      have hw_eq : w₀ + t • v =
          ineqPack (WithLp.toLp 2 ![x₀ + t]) (WithLp.toLp 2 ![ξBase + t * s]) := by
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp [w₀, v, e₀, e₁]
      have hξ_pos : 0 < ξBase + t * s := by
        have hts : -(t * s) ≤ |s| := (neg_le_abs _).trans <| by
          rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        dsimp only [ξBase]; linarith
      have hpos : ¬ (ξBase + t * s + kPin * (x₀ + t) ≤ 0) := by
        have hxpos : 0 < x₀ + t := by linarith [ht.1]
        linarith [mul_pos hkPin hxpos]
      rw [hw_eq, hF_eval (x₀ + t) (ξBase + t * s)]
      dsimp only; rw [ite_eq_right hpos]
      ext (i | j)
      · fin_cases i; simp [e₀, e₁]; ring
      · fin_cases j; simp [e₀, e₁]; ring
    have hF_der : HasDerivWithinAt (fun t : ℝ ↦ F (w₀ + t • v)) u (Set.Icc 0 1) 0 := by
      have hx_der : HasDerivAt (fun t : ℝ ↦ (x₀ + t) * Real.exp ((x₀ + t) ^ 2)) b₀ 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ x₀ + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add x₀
        have hex : HasDerivAt (fun t : ℝ ↦ Real.exp ((x₀ + t) ^ 2))
            ((2 * x₀) * Real.exp (x₀ ^ 2)) 0 := by
          have hsq : HasDerivAt (fun t : ℝ ↦ (x₀ + t) ^ 2) (2 * x₀) 0 :=
            ((hasDerivAt_pow 2 (x₀ + 0)).comp 0 hlin).congr_deriv (by simp)
          simpa only [add_zero, mul_comm (Real.exp (x₀ ^ 2))] using hsq.exp
        exact (hlin.mul hex).congr_deriv (by dsimp only [b₀]; simp; ring)
      have hlin2 : HasDerivAt (fun t : ℝ ↦ -1 + (ξBase + t * s) + kPin * (x₀ + t))
          (s + kPin) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -1 + (ξBase + t * s)) s 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const s).const_add ξBase).const_add (-1)
        have h2 : HasDerivAt (fun t : ℝ ↦ kPin * (x₀ + t)) kPin 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add x₀).const_mul kPin
        exact h1.add h2
      have hcoef1 : HasDerivAt (fun t : ℝ ↦
          -((x₀ + t) * Real.exp ((x₀ + t) ^ 2) - 1 + (ξBase + t * s) + kPin * (x₀ + t)))
          (-(b₀ + s + kPin)) 0 := by
        have heq : (fun t : ℝ ↦ -((x₀ + t) * Real.exp ((x₀ + t) ^ 2) - 1 +
            (ξBase + t * s) + kPin * (x₀ + t))) =
            fun t ↦ -((x₀ + t) * Real.exp ((x₀ + t) ^ 2) +
              (-1 + (ξBase + t * s) + kPin * (x₀ + t))) := funext fun t ↦ by ring
        rw [heq]; exact (hx_der.add hlin2).neg.congr_deriv (by ring)
      have hcoef2 : HasDerivAt (fun t : ℝ ↦ kIin * kPin * (x₀ + t)) (kIin * kPin) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add x₀).const_mul (kIin * kPin)
      have hsm := ((hcoef1.smul_const e₀).add (hcoef2.smul_const e₁)).hasDerivWithinAt
        (s := Set.Icc (0 : ℝ) 1)
      exact hsm.congr (fun t ht ↦ hF_line t ht) (hF_line 0 ⟨le_rfl, zero_le_one⟩)
    have hP_slope : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ⟪v, P.toEuclideanLin (t⁻¹ • (F (w₀ + t • v) - F w₀))⟫ ≤ 0 := fun t ht ↦ by
      have hw₁ : ineqXi (w₀ + t • v) ∈ nonnegOrthant 1 := fun j ↦ by
        fin_cases j; simp only [w₀, v, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, ineqXi_apply,
          ineqPack_apply_inr, PiLp.zero_apply, Matrix.cons_val_fin_one, smul_eq_mul, zero_add]
        have hts : -(t * s) ≤ |s| := (neg_le_abs _).trans <| by
          rw [abs_mul, abs_of_nonneg ht.1.le]; exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        dsimp only [ξBase]; linarith
      have hw₀ : ineqXi w₀ ∈ nonnegOrthant 1 := fun j ↦ by
        fin_cases j; simp only [w₀, ineqXi_ineqPack, Matrix.cons_val_fin_one]
        dsimp only [ξBase]; linarith [abs_nonneg s]
      have hw := hweak (w₀ + t • v) w₀ hw₁ hw₀
      rw [add_sub_cancel_left, inner_smul_left] at hw
      rw [map_smul, inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
        (nonpos_of_mul_nonpos_right hw ht.1)
    have hlim : Tendsto (fun t : ℝ ↦ ⟪v, P.toEuclideanLin (t⁻¹ • (F (w₀ + t • v) - F w₀))⟫)
        (𝓝[>] 0) (𝓝 ⟪v, P.toEuclideanLin u⟫) := by
      have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 1 \ {0}] (0 : ℝ) :=
        nhdsWithin_le_iff.mpr (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, one_pos,
          fun t ⟨ht1, ht2⟩ ↦ ⟨⟨ht2.le, ht1.le⟩, ne_of_gt ht2⟩⟩)
      have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hF_der).mono_left hsub
      have hc : Continuous fun q : IneqState 1 1 ↦ ⟪v, P.toEuclideanLin q⟫ :=
        continuous_const.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) P).continuous
      exact (hc.continuousAt.tendsto.comp hsl).congr
        (fun t ↦ by simp only [Function.comp_def, slope_def_module, sub_zero, zero_smul, add_zero])
    have hle0 : ⟪v, P.toEuclideanLin u⟫ ≤ 0 :=
      le_of_tendsto hlim (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio 1, Iio_mem_nhds one_pos, fun t ⟨ht1, ht2⟩ ↦ hP_slope t ⟨ht2, ht1.le⟩⟩)
    have hv_e0 : ⟪v, P.toEuclideanLin e₀⟫ = -1 := by
      dsimp only [v]
      rw [inner_add_left, real_inner_smul_left,
        show ⟪e₁, P.toEuclideanLin e₀⟫ = p₀₁ by
          rw [Matrix.inner_toEuclideanLin_comm hP.isHermitian, real_inner_comm]]
      change p₀₀ + s * p₀₁ = -1
      dsimp only [s]; field_simp [hp₀₁_pos.ne']; ring
    have hv_e1 : ⟪v, P.toEuclideanLin e₁⟫ = p₀₁ + s * p₁₁ := by
      dsimp only [v]; rw [inner_add_left, real_inner_smul_left]
    have hvu : ⟪v, P.toEuclideanLin u⟫ = b₀ + C₀ := by
      dsimp only [u, C₀]
      rw [map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
        hv_e0, hv_e1]
      ring
    have hb₀_gt : |C₀| < b₀ := by
      have hexp : 1 ≤ Real.exp (x₀ ^ 2) := Real.one_le_exp (sq_nonneg x₀)
      have hx2 : x₀ ≤ x₀ ^ 2 := by nlinarith
      have hb_ge : 1 + 2 * x₀ ^ 2 ≤ b₀ := by
        dsimp only [b₀]; nlinarith [show 0 < 1 + 2 * x₀ ^ 2 by positivity]
      dsimp only [x₀] at hb_ge ⊢; nlinarith [abs_nonneg C₀]
    linarith [neg_abs_le C₀]
  · intro z₀
    have hFz0 : F zStar = 0 := (ineqSPPIPack_eq_zero_iff_isIneqKKT f g hkPin hkIin
      xStar ξStar).mpr hkkt
    have hz₀_eq : z₀ = ineqPack (WithLp.toLp 2 ![0]) (WithLp.toLp 2 ![1 + Δξ]) := by
      ext (i | j)
      · fin_cases i; simp [z₀]
      · fin_cases j; simp [z₀]
    have hFz₀ : F z₀ = ineqPack (WithLp.toLp 2 ![-Δξ]) 0 := by
      rw [hz₀_eq, hF_eval 0 (1 + Δξ)]
      dsimp only
      by_cases h0 : 1 + Δξ + kPin * 0 ≤ 0
      · have hΔeq : Δξ = -1 := by linarith
        subst hΔeq; rw [ite_eq_left h0]
        ext (i | j) <;> [fin_cases i; fin_cases j] <;> simp
      · rw [ite_eq_right h0]
        ext (i | j)
        · fin_cases i; simp
        · fin_cases j; simp
    have hinner0 : ⟪z₀ - zStar, PGlob.toEuclideanLin (F z₀ - F zStar)⟫ = 0 := by
      have hsub : z₀ - zStar = ineqPack 0 (WithLp.toLp 2 ![Δξ]) := by
        ext (i | j)
        · fin_cases i; simp [z₀, zStar, xStar]
        · fin_cases j; simp [z₀, zStar, ξStar]
      rw [hsub, hFz0, hFz₀, sub_zero, ineqGlobalMetricMatrix_toEuclideanLin_ineqPack,
        inner_ineqPack]
      simp
    refine ⟨hinner0, fun {z c} hc hz0_eq hzd hle ↦ ?_⟩
    have hPG := ineqGlobalMetricMatrix_posDef (n := 1) (m := 1) hkPin hkIin
    let PG_clm := Matrix.toEuclideanCLM (𝕜 := ℝ) PGlob
    let V : ℝ → ℝ := fun t ↦ PGlob.weightedNorm (z t - zStar) ^ 2
    let W : ℝ → ℝ := fun t ↦ Real.exp (-2 * c * t) * V 0
    have hV_eq : V = fun t ↦ ⟪z t - zStar, PG_clm (z t - zStar)⟫ := funext fun t ↦ by
      dsimp only [V, PG_clm]; rw [Matrix.weightedNorm_sq_of_posSemidef hPG.posSemidef,
        Matrix.toEuclideanCLM_apply]
    have hV_der0 : HasDerivWithinAt V 0 (Set.Ici 0) 0 := by
      rw [hV_eq]
      have hd := (hzd 0 le_rfl).sub_const zStar
      refine (hd.inner ℝ (PG_clm.hasFDerivAt.comp_hasDerivWithinAt 0 hd)).congr_deriv ?_
      simp only [Function.comp_def, PG_clm, Matrix.toEuclideanCLM_apply, hz0_eq]
      have h1 : ⟪z₀ - zStar, PGlob.toEuclideanLin (F z₀)⟫ = 0 := by
        rw [show F z₀ = F z₀ - F zStar by rw [hFz0, sub_zero]]; exact hinner0
      have h2 : ⟪F z₀, PGlob.toEuclideanLin (z₀ - zStar)⟫ = 0 := by
        rw [real_inner_comm, ← Matrix.inner_toEuclideanLin_comm hPG.isHermitian]; exact h1
      rw [h1, h2, add_zero]
    have hW_der0 : HasDerivWithinAt W (-2 * c * V 0) (Set.Ici 0) 0 := by
      have hex : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * c * t) * V 0) (-2 * c * V 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-2 * c)).exp.mul_const (V 0)).congr_deriv
          (by simp)
      exact hex.hasDerivWithinAt
    have hVW : ∀ t ≥ 0, V t ≤ W t := fun t ht ↦ by
      have hsq := pow_le_pow_left₀ (Matrix.weightedNorm_nonneg PGlob _) (hle t ht) 2
      rw [mul_pow, ← Real.exp_nat_mul] at hsq
      simpa only [V, W, Nat.cast_ofNat, mul_comm (2 : ℝ), mul_assoc, neg_mul, mul_neg, hz0_eq]
        using hsq
    have hslope : ∀ t > 0, (V t - V 0) / t ≤ (W t - W 0) / t := fun t ht ↦ by
      have hW0 : W 0 = V 0 := by simp [W]
      have hnum : V t - V 0 ≤ W t - W 0 := by linarith [hVW t ht.le, hW0]
      exact div_le_div_of_nonneg_right hnum ht.le
    have htV : Tendsto (fun t : ℝ ↦ t⁻¹ * (V t - V 0)) (𝓝[>] 0) (𝓝 0) := by
      have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hV_der0).mono_left
        (nhdsWithin_mono 0 (fun t ht ↦ ⟨(Set.mem_Ioi.mp ht).le, ne_of_gt ht⟩))
      exact hsl.congr fun t ↦ by simp only [slope_def_field, sub_zero, div_eq_inv_mul]
    have htW : Tendsto (fun t : ℝ ↦ t⁻¹ * (W t - W 0)) (𝓝[>] 0) (𝓝 (-2 * c * V 0)) := by
      have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hW_der0).mono_left
        (nhdsWithin_mono 0 (fun t ht ↦ ⟨(Set.mem_Ioi.mp ht).le, ne_of_gt ht⟩))
      exact hsl.congr fun t ↦ by simp only [slope_def_field, sub_zero, div_eq_inv_mul]
    have h0_le : 0 ≤ -2 * c * V 0 := le_of_tendsto_of_tendsto htV htW
      (eventually_nhdsWithin_of_forall fun t ht ↦ by
        simpa only [div_eq_inv_mul] using hslope t ht)
    have hV0_pos : 0 < V 0 := by
      have hne : z 0 - zStar ≠ 0 := fun h0 ↦ hΔne <| by
        have h1 := congrArg (fun q : IneqState 1 1 ↦ ineqXi q 0) h0
        simp only [hz0_eq, z₀, zStar, ξStar, ineqXi_apply, ineqPack_apply_inr, PiLp.sub_apply,
          Matrix.cons_val_fin_one, PiLp.zero_apply] at h1
        linarith
      have hwn := (Matrix.weightedNorm_eq_zero_iff_of_posDef hPG).not.mpr hne
      dsimp only [V]
      exact sq_pos_of_pos (lt_of_le_of_ne (Matrix.weightedNorm_nonneg PGlob _) (Ne.symm hwn))
    nlinarith

/-- **Joint intended-domain witness (`n = 2, m = 2`)** with 1 active and 1 inactive inequality
and non-diagonal objective Hessian, jointly satisfying all hypotheses of `gas_ineq_item2` and
`lin_exp_ineq`. -/
theorem ineq_convergence_witness_fin2_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2)
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0, x 1 - 2]
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let ξStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let zStar : IneqState 2 2 := ineqPack xStar ξStar
    let F := ineqSPPIField f g 1 1
    let PGlob := ineqGlobalMetricMatrix (n := 2) (m := 2) 1 1
    let e := ineqStateFinEquiv 2 2
    Assumption1Ineq f g ∧ StrictConvexOn ℝ Set.univ f ∧
      ContDiffAt ℝ 2 f xStar ∧ (∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar) ∧
      IsIneqKKT f g xStar ξStar ∧ HasStrictComplementarity g xStar ξStar ∧
      (∀ x ∈ ineqFeasibleSet g, HasIneqLICQ g x) ∧ HasIneqSOSC f g xStar ξStar ∧
      (0 ∈ activeSet g xStar ∧ 1 ∉ activeSet g xStar) ∧
      0 < ξStar 0 ∧ ξStar 1 = 0 ∧
      F zStar = 0 ∧
      (∀ z, z ∈ ineqKKTStateSet f g ↔ z = zStar) ∧
      PGlob.PosDef ∧
      (∀ z₁ z₂ : IneqState 2 2, ⟪z₁ - z₂, PGlob.toEuclideanLin (F z₁ - F z₂)⟫ ≤ 0) ∧
      ∃ (PLoc : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (c r₀ δ : ℝ),
        PLoc.PosDef ∧ 0 < c ∧ 0 < r₀ ∧ 0 < δ ∧
        IsStronglyInfContractingOn (PLoc.reindex finSumFinEquiv finSumFinEquiv) (c / 2)
          (Metric.ball (e zStar) r₀) (fun _ w ↦ e (F (e.symm w))) ∧
        ∀ z : ℝ → IneqState 2 2, (∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) →
          AntitoneOn (fun t ↦ PGlob.weightedNorm (z t - zStar)) (Set.Ici 0) ∧
          Tendsto z atTop (𝓝 zStar) ∧
          (∃ T₀ ≥ 0, ∀ t ≥ T₀, z t ∈ Metric.ball zStar r₀ ∧
            PLoc.weightedNorm (z t - zStar) ≤
              Real.exp (-(c / 2) * (t - T₀)) * PLoc.weightedNorm (z T₀ - zStar)) := by
  intro f g xStar ξStar zStar F PGlob e
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hf_sc : StrictConvexOn ℝ Set.univ f := (isStronglyConvex_iff_convex_sub.mpr ⟨one_pos, by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ f x - 1 / 2 * ‖x‖ ^ 2) =
        fun x ↦ (1 / 2 : ℝ) * (x 0 + x 1) ^ 2 + (-x 0 + 1 / 2) by
      funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [f]; ring]
    exact (((Even.convexOn_pow (by decide : Even 2)).smul
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp_linearMap (p₀ + p₁).toLinearMap).add
      (((-p₀).toLinearMap.convexOn convex_univ).add_const (1 / 2))⟩ :
    IsStronglyConvex 1 f).strictConvexOn
  have hf_cd : ContDiff ℝ 2 f := contDiff_const.mul
    ((((p₀.contDiff.sub contDiff_const).pow 2).add (p₁.contDiff.pow 2)).add
      ((p₀.contDiff.add p₁.contDiff).pow 2))
  have hg_cd : ContDiff ℝ 2 g := by
    rw [show g = fun x ↦ x 0 • EuclideanSpace.single (0 : Fin 2) 1 +
        (x 1 - 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from funext fun x ↦ by
      ext j; fin_cases j <;> simp [g, EuclideanSpace.single]]
    exact (p₀.contDiff.smul contDiff_const).add
      ((p₁.contDiff.sub contDiff_const).smul contDiff_const)
  have hass : Assumption1Ineq f g := (assumption1Ineq_iff f g).mpr
    ⟨hf_sc.convexOn, hf_cd.of_le (by norm_num),
    fun j ↦ by
      rcases fin2_eq j with rfl | rfl
      · exact p₀.toLinearMap.convexOn convex_univ
      · exact (p₁.toLinearMap.convexOn convex_univ).add_const _,
    hg_cd.of_le (by norm_num), WithLp.toLp 2 ![-1, 0], fun j ↦ by fin_cases j <;> norm_num [g]⟩
  have hgrad_f : ∀ x, gradient f x = WithLp.toLp 2 ![2 * x 0 + x 1 - 1, x 0 + 2 * x 1] := fun x ↦
    HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
      ((((((p₀.hasFDerivAt (x := x)).sub_const 1).pow 2).add
        ((p₁.hasFDerivAt (x := x)).pow 2)).add
        (((p₀.hasFDerivAt (x := x)).add (p₁.hasFDerivAt (x := x))).pow 2)).const_mul
        (1 / 2 : ℝ) |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
          simp [p₀, p₁, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
          ring)))
  have hgrad_g0 : ∀ x, gradient (fun y ↦ g y 0) x = WithLp.toLp 2 ![1, 0] := fun x ↦
    HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
      ((p₀.hasFDerivAt (x := x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [p₀, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two])))
  have hgrad_g1 : ∀ x, gradient (fun y ↦ g y 1) x = WithLp.toLp 2 ![0, 1] := fun x ↦
    HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr
      (((p₁.hasFDerivAt (x := x)).sub_const 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
        simp [p₁, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two])))
  have hkkt : IsIneqKKT f g xStar ξStar := by
    rw [isIneqKKT_iff]
    refine ⟨?_, fun j ↦ by fin_cases j <;> norm_num [g, xStar],
      fun j ↦ by fin_cases j <;> norm_num [ξStar],
      fun j ↦ by fin_cases j <;> simp [g, xStar, ξStar]⟩
    ext i; rw [PiLp.add_apply, hgrad_f, jacobianMatrix_transpose_toEuclideanLin_eq_sum,
      Fin.sum_univ_two, hgrad_g0, hgrad_g1]
    fin_cases i <;> simp [xStar, ξStar]
  have hsc : HasStrictComplementarity g xStar ξStar := fun j hj ↦ by
    fin_cases j
    · norm_num [ξStar]
    · rw [mem_activeSet_iff] at hj; norm_num [g, xStar] at hj
  have hlicq : ∀ x ∈ ineqFeasibleSet g, HasIneqLICQ g x := fun x _ ↦ by
    rw [hasIneqLICQ_iff_forall_sum_eq_zero]; intro mu _ hsum
    rw [Fin.sum_univ_two, hgrad_g0, hgrad_g1] at hsum
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hsum
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
    exact funext fun j ↦ by rcases fin2_eq j with rfl | rfl <;> change mu _ = 0 <;> linarith
  have hg₂ : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp xStar hg_cd.contDiffAt
  have hsosc : HasIneqSOSC f g xStar ξStar := by
    rw [hasIneqSOSC_iff]; intro d _ hd_ne
    have hHf : Optimization.hessianMatrix f xStar = Matrix.of ![![(2 : ℝ), 1], ![1, 2]] := by
      have hfd : HasFDerivAt (gradient f)
          (Matrix.of ![![(2 : ℝ), 1], ![1, 2]]).toEuclideanLin.toContinuousLinearMap xStar := by
        rw [show gradient f = fun x ↦ (2 * x 0 + x 1 - 1) • EuclideanSpace.single (0 : Fin 2) 1 +
            (x 0 + 2 * x 1) • EuclideanSpace.single (1 : Fin 2) 1 from funext fun x ↦ by
          ext i; rw [hgrad_f]; fin_cases i <;> simp [EuclideanSpace.single]]
        have hfd0 := (((p₀.hasFDerivAt (x := xStar)).const_mul 2).add
          (p₁.hasFDerivAt (x := xStar))).sub_const 1 |>.smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        have hfd1 := ((p₀.hasFDerivAt (x := xStar)).add
          ((p₁.hasFDerivAt (x := xStar)).const_mul 2)).smul_const
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        refine (hfd0.add hfd1).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        ext i; fin_cases i <;>
          simp [p₀, p₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
            Fin.sum_univ_two, EuclideanSpace.single]
      refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
      rw [hessianMatrix_toEuclideanLin_apply hf_cd.contDiffAt v, hfd.fderiv]; rfl
    have hHg0 : Optimization.hessianMatrix (fun y ↦ g y 0) xStar = 0 := by
      have hfd : HasFDerivAt (gradient (fun y ↦ g y 0))
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) xStar := by
        rw [show gradient (fun y ↦ g y 0) = fun _ ↦ WithLp.toLp 2 ![1, 0] from funext hgrad_g0]
        exact hasFDerivAt_const _ xStar
      refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
      rw [hessianMatrix_toEuclideanLin_apply (hg₂ 0) v, hfd.fderiv]
      simp
    have hHg1 : Optimization.hessianMatrix (fun y ↦ g y 1) xStar = 0 := by
      have hfd : HasFDerivAt (gradient (fun y ↦ g y 1))
          (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) xStar := by
        rw [show gradient (fun y ↦ g y 1) = fun _ ↦ WithLp.toLp 2 ![0, 1] from funext hgrad_g1]
        exact hasFDerivAt_const _ xStar
      refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
      rw [hessianMatrix_toEuclideanLin_apply (hg₂ 1) v, hfd.fderiv]
      simp
    rw [ineqLagrangianHessian_def, Fin.sum_univ_two, hHf, hHg0, hHg1, smul_zero, smul_zero,
      add_zero, add_zero]
    have hpos : 0 < d 0 ^ 2 + d 1 ^ 2 := by
      by_contra hle; push Not at hle; apply hd_ne
      have h00 : d 0 = 0 ∧ d 1 = 0 :=
        ⟨by nlinarith [sq_nonneg (d 1)], by nlinarith [sq_nonneg (d 0)]⟩
      ext i; fin_cases i; exacts [h00.1, h00.2]
    have hquad : ⟪d, (Matrix.of ![![(2 : ℝ), 1], ![1, 2]]).toEuclideanLin d⟫ =
        d 0 ^ 2 + d 1 ^ 2 + (d 0 + d 1) ^ 2 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      ring
    linarith [sq_nonneg (d 0 + d 1)]
  obtain ⟨huniq, hPG, hweak, PLoc, c, r₀, δ, hPLoc, hc, hr₀, hδ, hcontr, htraj⟩ :=
    lin_exp_ineq hass hf_cd.contDiffAt hg₂ hkkt hsc (hlicq xStar (by
      rw [mem_ineqFeasibleSet_iff]; intro j; fin_cases j <;> norm_num [g, xStar])) hsosc
      one_pos one_pos
  refine ⟨hass, hf_sc, hf_cd.contDiffAt, hg₂, hkkt, hsc, hlicq, hsosc,
    ⟨by rw [mem_activeSet_iff]; norm_num [g, xStar],
     by rw [mem_activeSet_iff]; norm_num [g, xStar]⟩,
    by norm_num [ξStar], by norm_num [ξStar],
    (ineqSPPIPack_eq_zero_iff_isIneqKKT f g one_pos one_pos xStar ξStar).mpr hkkt,
    huniq, hPG, hweak, PLoc, c, r₀, δ, hPLoc, hc, hr₀, hδ, hcontr, fun z hz ↦ ?_⟩
  obtain ⟨hanti, hlim, _, hT₀⟩ := htraj z hz
  exact ⟨hanti, hlim, hT₀⟩

end CounterexampleAndWitness

end

end Papers.arxiv_2609_31086
