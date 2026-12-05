module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchuan Yang, Selim Esedoglu, "A
   Phase-Field Method for Curvature Flow of Networks with Triple Junction Drag",
   arXiv:2608.00293, https://arxiv.org/abs/2608.00293. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00293.Mobility
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Geodesic Symmetry, Jacobian Change of Variables, and Spectral Asymptotics

Formalizes under standard Lean axioms the symmetry, Jacobian area, and spectral approximation
theorems of `arXiv:2608.00293`:
- $D_3$ geodesic surface-tension symmetry for `tripleWellPotential` and $S_4$ tetrahedral symmetry
  for `geodesicDistance (fourPhasePotential cBeta)` (Sections 4 and 9), plus $N = 4$ non-vacuity
  `fourPhase_mobility_nonvacuity`.
- Section 5 change-of-variables area identity for `jacobianDet` and additivity of
  `junctionCountIntegral`.
- Lemma `lem:asymptotic`: exact spectral-norm, operator-norm, and quadratic-form $O(\varepsilon)$
  bounds for $J_{u^0} B (B + \varepsilon^2 I_2)^{-2} B - J_{u^0} I_2$ (Section 7).
- Remark `\eqref{eq:simplifiedmob}`: commutation identity and $O(\varepsilon)$ spectral equivalence
  for the simplified $2 \times 2$ mobility ($N = 3$ phases), including the stretched leading-order
  connection at $\nabla u = \varepsilon^{-1} G$.

## Main declarations

- `geodesicDistance_symm`, `geodesicDistance_tripleWell_rot120`,
  `geodesicDistance_tripleWell_all_eq`, `geodesicDistance_fourPhase_perm`,
  `geodesicDistance_fourPhase_all_eq`: surface-tension equality across phase wells.
- `fourPhase_mobility_nonvacuity`: $N = 4$ ($d = 3$) witness satisfying zero potential, positive
  Jacobian determinant, and Woodbury mobility inversion.
- `jacobianDet_eq_abs_det_linearMap`, `junctionCountIntegral_eq_area_div`,
  `junctionCountIntegral_union_disjoint`: change-of-variables area identity `\eqref{eq:changeofvar}`
  and finite additivity.
- `scalar_asymptotic_ratio_le_one`, `asymptotic_eigenvalue_diff_le`,
  `asymptotic_mobility_spectralNorm_le`, `asymptotic_mobility_vec_norm_le`,
  `asymptotic_mobility_quad_abs_le`: Lemma `\ref{lem:asymptotic}` spectral norm and quadratic
  bounds.
- `gram_transpose_inv_comm`, `simplified_eigenvalue_diff_le`,
  `simplifiedMobility_asymptotic_spectralNorm_le`, `simplifiedMobility_leading_balance`:
  Remark `\eqref{eq:simplifiedmob}` commutation and `\eqref{eq:tjprofile}` leading-order balance.

## Source correspondence

- `4-ourmodel.tex` (`\eqref{triplewellpotential}`,
  `\eqref{eq:distance}`, `\eqref{eq:mobility}`, `\eqref{eq:woodbury}`).
- `5-jacobian.tex` (`\eqref{eq:changeofvar}`, `\eqref{eq:ntj}`).
- `7-asymptotics.tex` (Lemma `\ref{lem:asymptotic}`,
  `\eqref{eq:tjprofile}`, Remark `\eqref{eq:simplifiedmob}`).
- `9-generalization.tex` (`\eqref{eq:mobility4}`, lines 2--28, 72).
-/

public section

namespace Papers.arxiv_2608_00293

open scoped BigOperators Matrix

/-! ### Sections 4 & 9: Geodesic Distance $D_3$ and $S_4$ Symmetries -/

private lemma geodesicCurveEnergy_comp_linear {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hW : ∀ x, W (T x) = W x) (c : ℝ → EuclideanSpace ℝ (Fin d)) :
    geodesicCurveEnergy W (fun s ↦ T (c s)) = geodesicCurveEnergy W c := by
  rw [geodesicCurveEnergy_def, geodesicCurveEnergy_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [hW (c s)]
  congr 1
  have hderiv : deriv (fun r ↦ T (c r)) s = T (deriv c s) := by
    by_cases hc : DifferentiableAt ℝ c s
    · exact (T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        hc.hasDerivAt).deriv
    · have hnt : ¬ DifferentiableAt ℝ (fun r ↦ T (c r)) s := by
        intro htc
        have hcomp : DifferentiableAt ℝ (fun r ↦ T.symm (T (c r))) s :=
          T.symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp s htc
        have hid : (fun r ↦ T.symm (T (c r))) = c := by
          ext r a
          simp
        exact hc (hid ▸ hcomp)
      rw [deriv_zero_of_not_differentiableAt hc, deriv_zero_of_not_differentiableAt hnt, map_zero]
  rw [hderiv, T.norm_map]

private lemma geodesicDistance_le_of_isometry {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hW : ∀ x, W (T x) = W x) (α β : EuclideanSpace ℝ (Fin d)) :
    geodesicDistance W (T α) (T β) ≤ geodesicDistance W α β := by
  rw [geodesicDistance_def, geodesicDistance_def]
  have hnonneg : ∀ E ∈ { E : ℝ | ∃ c : ℝ → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 c ∧ c 0 = T α ∧ c 1 = T β ∧ E = geodesicCurveEnergy W c }, 0 ≤ E := by
    rintro E ⟨c, -, -, -, rfl⟩
    rw [geodesicCurveEnergy_def]
    exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hnonempty : { E : ℝ | ∃ c : ℝ → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ 1 c ∧ c 0 = α ∧ c 1 = β ∧ E = geodesicCurveEnergy W c }.Nonempty := by
    let c : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (1 - s) • α + s • β
    refine ⟨geodesicCurveEnergy W c, c, ?_, by simp [c], by simp [c], rfl⟩
    exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  refine le_csInf hnonempty ?_
  rintro E ⟨c, hc1, hc0, hc1', rfl⟩
  refine csInf_le ⟨0, hnonneg⟩ ⟨fun s ↦ T (c s), ?_, by simp [hc0], by simp [hc1'], ?_⟩
  · exact T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hc1
  · exact (geodesicCurveEnergy_comp_linear W T hW c).symm

private lemma geodesicDistance_eq_of_isometry {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hW : ∀ x, W (T x) = W x) (α β : EuclideanSpace ℝ (Fin d)) :
    geodesicDistance W (T α) (T β) = geodesicDistance W α β := by
  refine le_antisymm (geodesicDistance_le_of_isometry W T hW α β) ?_
  have hW_symm : ∀ x, W (T.symm x) = W x := by
    intro x
    simpa using (hW (T.symm x)).symm
  have h := geodesicDistance_le_of_isometry W T.symm hW_symm (T α) (T β)
  simpa using h

private noncomputable def rot120Isometry :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let linEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { rot120 with
      invFun := fun v ↦ !₂[-(1 / 2) * v 0 + (Real.sqrt 3 / 2) * v 1,
        -(Real.sqrt 3 / 2) * v 0 - (1 / 2) * v 1]
      left_inv := fun v ↦ by
        ext i
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        fin_cases i <;> simp [rot120_apply_zero, rot120_apply_one]
        · ring_nf; rw [hsq]; ring
        · ring_nf; rw [hsq]; ring
      right_inv := fun v ↦ by
        ext i
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        fin_cases i <;> simp [rot120_apply_zero, rot120_apply_one]
        · ring_nf; rw [hsq]; ring
        · ring_nf; rw [hsq]; ring }
  { linEquiv with
    norm_map' := fun v ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      exact rot120_norm_sq v }

private noncomputable def reflectXIsometry :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let linEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { reflectX with
      invFun := reflectX
      left_inv := fun v ↦ by
        ext i
        fin_cases i <;> simp [reflectX_apply_zero, reflectX_apply_one]
      right_inv := fun v ↦ by
        ext i
        fin_cases i <;> simp [reflectX_apply_zero, reflectX_apply_one] }
  { linEquiv with
    norm_map' := fun v ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      exact reflectX_norm_sq v }

/-- Geodesic surface tension `geodesicDistance` for any potential `W` is symmetric:
`d(α, β) = d(β, α)`. -/
theorem geodesicDistance_symm {d : ℕ} (W : EuclideanSpace ℝ (Fin d) → ℝ)
    (α β : EuclideanSpace ℝ (Fin d)) :
    geodesicDistance W α β = geodesicDistance W β α := by
  have hreverse : ∀ c : ℝ → EuclideanSpace ℝ (Fin d),
      geodesicCurveEnergy W (fun s ↦ c (1 - s)) = geodesicCurveEnergy W c := by
    intro c
    rw [geodesicCurveEnergy_def, geodesicCurveEnergy_def]
    have h1 :
        ∫ s in (0 : ℝ)..1, Real.sqrt (2 * W (c (1 - s))) * ‖deriv (fun r ↦ c (1 - r)) s‖ =
          ∫ s in (0 : ℝ)..1, Real.sqrt (2 * W (c (1 - s))) * ‖deriv c (1 - s)‖ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      congr 1
      have hd : deriv (fun r ↦ c (1 - r)) s = -deriv c (1 - s) := by
        by_cases hcs : DifferentiableAt ℝ c (1 - s)
        · have hsub : HasDerivAt (fun r : ℝ ↦ (1 : ℝ) - r) (-1) s := by
            have heq : ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) =
                -ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) := by
              ext; simp
            rw [HasDerivAt, HasDerivAtFilter, heq]
            exact (hasDerivAt_id' s).const_sub (1 : ℝ)
          have hcomp : HasDerivAt (fun r ↦ c (1 - r)) ((-1 : ℝ) • deriv c (1 - s)) s :=
            HasDerivAt.scomp s hcs.hasDerivAt hsub
          simpa using hcomp.deriv
        · have hnt : ¬ DifferentiableAt ℝ (fun r ↦ c (1 - r)) s := by
            intro hcr
            have hc_at : DifferentiableAt ℝ (fun r ↦ c (1 - r)) (1 - (1 - s)) := by
              simpa [sub_sub_cancel] using hcr
            have hsub : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) (1 - s) := by
              have heq : ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) =
                  -ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) := by
                ext; simp
              rw [HasDerivAt, HasDerivAtFilter, heq]
              exact (hasDerivAt_id' (1 - s)).const_sub (1 : ℝ)
            have hcomp : DifferentiableAt ℝ (fun u : ℝ ↦ (fun r : ℝ ↦ c (1 - r)) (1 - u))
                (1 - s) :=
              hc_at.comp (1 - s) hsub.differentiableAt
            have heq : (fun u : ℝ ↦ c (1 - (1 - u))) = c := by
              ext u a
              ring_nf
            exact hcs (heq ▸ hcomp)
          rw [deriv_zero_of_not_differentiableAt hcs, deriv_zero_of_not_differentiableAt hnt,
            neg_zero]
      rw [hd, norm_neg]
    rw [h1, intervalIntegral.integral_comp_sub_left
      (fun u ↦ Real.sqrt (2 * W (c u)) * ‖deriv c u‖) 1]
    simp
  have hle : ∀ u v : EuclideanSpace ℝ (Fin d),
      geodesicDistance W u v ≤ geodesicDistance W v u := by
    intro u v
    rw [geodesicDistance_def, geodesicDistance_def]
    have hnonneg : ∀ E ∈ { E : ℝ | ∃ c : ℝ → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ 1 c ∧ c 0 = u ∧ c 1 = v ∧ E = geodesicCurveEnergy W c }, 0 ≤ E := by
      rintro E ⟨c, -, -, -, rfl⟩
      rw [geodesicCurveEnergy_def]
      exact intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    have hnonempty : { E : ℝ | ∃ c : ℝ → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ 1 c ∧ c 0 = v ∧ c 1 = u ∧ E = geodesicCurveEnergy W c }.Nonempty := by
      let c : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (1 - s) • v + s • u
      refine ⟨geodesicCurveEnergy W c, c, ?_, by simp [c], by simp [c], rfl⟩
      exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)
    refine le_csInf hnonempty ?_
    rintro E ⟨c, hc1, hc0, hc1', rfl⟩
    refine csInf_le ⟨0, hnonneg⟩ ⟨fun s ↦ c (1 - s), ?_, by simp [hc1'], by simp [hc0], ?_⟩
    · exact hc1.comp (contDiff_const.sub contDiff_id)
    · exact (hreverse c).symm
  exact le_antisymm (hle α β) (hle β α)

/-- Cyclically permuting the cube-root wells preserves the Baldo geodesic surface tension
$d(\alpha_{i+1}, \alpha_{j+1}) = d(\alpha_i, \alpha_j)$ for `tripleWellPotential cAlpha`. -/
theorem geodesicDistance_tripleWell_rot120 (cAlpha : ℝ) (i j : Fin 3) :
    geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell (i + 1)) (cubeRootWell (j + 1)) =
      geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell i) (cubeRootWell j) := by
  have h1 : rot120Isometry (cubeRootWell i) = cubeRootWell (i + 1) := rot120_cubeRootWell i
  have h2 : rot120Isometry (cubeRootWell j) = cubeRootWell (j + 1) := rot120_cubeRootWell j
  rw [← h1, ← h2]
  exact geodesicDistance_eq_of_isometry (tripleWellPotential cAlpha) rot120Isometry
    (tripleWellPotential_rot120 cAlpha) (cubeRootWell i) (cubeRootWell j)

/-- For the symmetric triple-well potential `\eqref{triplewellpotential}`, all off-diagonal
pairwise surface tensions $\sigma_{ij} = d(\alpha_i, \alpha_j)$ are equal. -/
theorem geodesicDistance_tripleWell_all_eq (cAlpha : ℝ) {i j k l : Fin 3}
    (hij : i ≠ j) (hkl : k ≠ l) :
    geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell i) (cubeRootWell j) =
      geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell k) (cubeRootWell l) := by
  have h10 : geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 1) (cubeRootWell 0) =
      geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 0) (cubeRootWell 1) :=
    geodesicDistance_symm _ _ _
  have h02 : geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 0) (cubeRootWell 2) =
      geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 0) (cubeRootWell 1) := by
    have hr := geodesicDistance_eq_of_isometry (tripleWellPotential cAlpha) reflectXIsometry
      (tripleWellPotential_reflectX cAlpha) (cubeRootWell 0) (cubeRootWell 1)
    have hr0 : reflectXIsometry (cubeRootWell 0) = cubeRootWell 0 := reflectX_cubeRootWell.1
    have hr1 : reflectXIsometry (cubeRootWell 1) = cubeRootWell 2 := reflectX_cubeRootWell.2.1
    rw [hr0, hr1] at hr
    exact hr
  have h20 : geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 2) (cubeRootWell 0) =
      geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 0) (cubeRootWell 1) := by
    rw [geodesicDistance_symm, h02]
  have h12 : geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 1) (cubeRootWell 2) =
      geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 0) (cubeRootWell 1) := by
    simpa using geodesicDistance_tripleWell_rot120 cAlpha 0 1
  have h21 : geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 2) (cubeRootWell 1) =
      geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 0) (cubeRootWell 1) := by
    rw [geodesicDistance_symm, h12]
  have ha : ∀ a b : Fin 3, a ≠ b →
      geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell a) (cubeRootWell b) =
        geodesicDistance (tripleWellPotential cAlpha) (cubeRootWell 0) (cubeRootWell 1) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · rfl
    · exact h02
    · exact h10
    · exact absurd rfl hab
    · exact h12
    · exact h20
    · exact h21
    · exact absurd rfl hab
  rw [ha i j hij, ha k l hkl]

/-- $S_4$ tetrahedral permutation invariance (`9-generalization.tex:72`) of the Baldo geodesic
distance induced by `fourPhasePotential cBeta`. -/
theorem geodesicDistance_fourPhase_perm (cBeta : ℝ) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    geodesicDistance (fourPhasePotential cBeta)
        (tetrahedralWell (σ i)) (tetrahedralWell (σ j)) =
      geodesicDistance (fourPhasePotential cBeta) (tetrahedralWell i) (tetrahedralWell j) := by
  obtain ⟨T, hT, hW⟩ := fourPhasePotential_perm cBeta σ
  rw [← hT i, ← hT j]
  exact geodesicDistance_eq_of_isometry (fourPhasePotential cBeta) T
    hW (tetrahedralWell i) (tetrahedralWell j)

/-- All off-diagonal pairwise geodesic surface tensions $d(\beta_i, \beta_j)$ of
`fourPhasePotential cBeta` are equal (`9-generalization.tex:28, 72`). -/
theorem geodesicDistance_fourPhase_all_eq (cBeta : ℝ) {i j k l : Fin 4}
    (hij : i ≠ j) (hkl : k ≠ l) :
    geodesicDistance (fourPhasePotential cBeta) (tetrahedralWell i) (tetrahedralWell j) =
      geodesicDistance (fourPhasePotential cBeta) (tetrahedralWell k) (tetrahedralWell l) := by
  have h1 : ∀ a b : Fin 4, a ≠ b →
      geodesicDistance (fourPhasePotential cBeta) (tetrahedralWell a) (tetrahedralWell b) =
        geodesicDistance (fourPhasePotential cBeta) (tetrahedralWell 0) (tetrahedralWell 1) := by
    intro a b hab
    have hexists : ∃ τ : Equiv.Perm (Fin 4), τ 0 = a ∧ τ 1 = b := by
      fin_cases a <;> fin_cases b
      all_goals
        first
        | exact absurd rfl hab
        | (refine ⟨Equiv.swap 0 1, by decide, by decide⟩)
        | (refine ⟨Equiv.swap 0 2, by decide, by decide⟩)
        | (refine ⟨Equiv.swap 0 3, by decide, by decide⟩)
        | (refine ⟨Equiv.swap 1 2, by decide, by decide⟩)
        | (refine ⟨Equiv.swap 1 3, by decide, by decide⟩)
        | (refine ⟨Equiv.swap 2 3, by decide, by decide⟩)
        | (refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by decide, by decide⟩)
        | (refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 3), by decide, by decide⟩)
        | (refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), by decide, by decide⟩)
        | (refine ⟨(Equiv.swap 0 3).trans (Equiv.swap 1 2), by decide, by decide⟩)
        | (refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 2), by decide, by decide⟩)
        | (refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 0 3), by decide, by decide⟩)
    obtain ⟨τ, h0, h1'⟩ := hexists
    have hp := geodesicDistance_fourPhase_perm cBeta τ 0 1
    rwa [h0, h1'] at hp
  rw [h1 i j hij, h1 k l hkl]

/-- In Section 9 ($N = 4$ phases, $d = 3$), any choice of four regular tetrahedral wells
satisfies positive definiteness and exact Woodbury inversion of $M(\nabla u)$ for any gradient
matrix $G \in \mathbb{R}^{3 \times 2}$ and positive $A_W, \varepsilon, m_{TJ}$. -/
theorem fourPhase_mobility_nonvacuity :
    ∃ (G : Matrix (Fin 3) (Fin 2) ℝ),
      fourPhasePotential 0.0322 (tetrahedralWell 0) = 0 ∧
        0 < jacobianDet G ∧
          (mobilityMatrix 1.026 0.05 2 G).PosDef ∧
            mobilityMatrix 1.026 0.05 2 G * invMobilityMatrix 1.026 0.05 2 G = 1 := by
  let G : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  have hdet_gram : (gramMatrix G).det = 1 := by
    rw [gramMatrix_def, Matrix.det_fin_two]
    simp [G, Matrix.mul_apply, Fin.sum_univ_three]
  have hJ : 0 < jacobianDet G := by
    rw [jacobianDet_def, hdet_gram, Real.sqrt_one]
    exact zero_lt_one
  refine ⟨G, ?_, hJ, ?_, ?_⟩
  · rw [fourPhasePotential_eq_zero_iff (by norm_num)]
    exact ⟨0, rfl⟩
  · exact mobilityMatrix_posDef (by norm_num) (by norm_num) (by norm_num) G
  · exact mobilityMatrix_mul_invMobilityMatrix (by norm_num) (by norm_num) (by norm_num) G

/-! ### Section 5: Change of Variables for the Jacobian Detector -/

/-- For a $2 \times 2$ gradient matrix $G$, `jacobianDet G` coincides with the absolute value
of the Fréchet-derivative determinant when `G` represents `f'` in standard coordinates. -/
theorem jacobianDet_eq_abs_det_linearMap
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    jacobianDet
        (Matrix.of fun i j : Fin 2 ↦ L (EuclideanSpace.single j 1) i) =
      |LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))| := by
  let G : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ L (EuclideanSpace.single j 1) i
  have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      G.det := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))]
    congr 1
  rw [hdet, jacobianDet_fin_two]

/-- Change-of-variables area identity `\eqref{eq:changeofvar}`: for an injective differentiable
map $u : \mathbb{R}^2 \to \mathbb{R}^2$ on a measurable neighborhood $B_\varepsilon$, the
normalized Jacobian integral $\frac{1}{A_W} \int_{B_\varepsilon} J_u(x)\,dx$ equals
$\frac{\mathrm{Area}(u(B_\varepsilon))}{A_W}$. -/
theorem junctionCountIntegral_eq_area_div
    {B_eps : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B_eps)
    (A_W : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u' : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hu' : ∀ x ∈ B_eps, HasFDerivWithinAt u (u' x) B_eps x)
    (hu_inj : Set.InjOn u B_eps) :
    junctionCountIntegral MeasureTheory.volume A_W B_eps
        (fun x ↦ jacobianDet (Matrix.of fun i j : Fin 2 ↦ u' x (EuclideanSpace.single j 1) i)) =
      (MeasureTheory.volume.real (u '' B_eps)) / A_W := by
  rw [junctionCountIntegral_def]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    MeasureTheory.volume hB hu' hu_inj (fun _ ↦ (1 : ℝ))
  have hset : ∫ _ in u '' B_eps, (1 : ℝ) ∂MeasureTheory.volume =
      MeasureTheory.volume.real (u '' B_eps) := by
    simp [MeasureTheory.measureReal_def]
  have hrhs : ∫ x in B_eps, |(u' x).det| • (1 : ℝ) ∂MeasureTheory.volume =
      ∫ x in B_eps,
        jacobianDet (Matrix.of fun i j : Fin 2 ↦ u' x (EuclideanSpace.single j 1) i)
        ∂MeasureTheory.volume := by
    refine MeasureTheory.setIntegral_congr_fun hB fun x _ ↦ ?_
    rw [smul_eq_mul, mul_one, ← jacobianDet_eq_abs_det_linearMap (u' x)]
  rw [← hrhs, ← hcov, hset]
  ring

/-- Additivity of the normalized Jacobian junction count over disjoint measurable regions. -/
theorem junctionCountIntegral_union_disjoint
    (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)))
    (A_W : ℝ) {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin 2))}
    (hDisj : Disjoint Ω₁ Ω₂) (hΩ₂ : MeasurableSet Ω₂)
    (J : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hInt₁ : MeasureTheory.IntegrableOn J Ω₁ μ)
    (hInt₂ : MeasureTheory.IntegrableOn J Ω₂ μ) :
    junctionCountIntegral μ A_W (Ω₁ ∪ Ω₂) J =
      junctionCountIntegral μ A_W Ω₁ J + junctionCountIntegral μ A_W Ω₂ J := by
  rw [junctionCountIntegral_def, junctionCountIntegral_def, junctionCountIntegral_def,
    MeasureTheory.setIntegral_union hDisj hΩ₂ hInt₁ hInt₂, mul_add]

/-! ### Section 7: Lemma `lem:asymptotic` and Spectral Approximation Bounds -/

/-- Core scalar estimate from the proof of Lemma `\ref{lem:asymptotic}`:
for $z \ge 0$, $0 \le \frac{z (2 + z^2)}{(1 + z^2)^2} \le \frac{2z}{1 + z^2} \le 1$. -/
theorem scalar_asymptotic_ratio_le_one {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ z * (2 + z ^ 2) / (1 + z ^ 2) ^ 2 ∧
      z * (2 + z ^ 2) / (1 + z ^ 2) ^ 2 ≤ 2 * z / (1 + z ^ 2) ∧
        2 * z / (1 + z ^ 2) ≤ 1 := by
  have hden1 : 0 < 1 + z ^ 2 := by positivity
  have hden2 : 0 < (1 + z ^ 2) ^ 2 := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ hden2 hden1]
    have hdiff : 2 * z * (1 + z ^ 2) ^ 2 - z * (2 + z ^ 2) * (1 + z ^ 2) =
        z ^ 3 * (1 + z ^ 2) := by ring
    have hnonneg : 0 ≤ z ^ 3 * (1 + z ^ 2) := by positivity
    linarith
  · rw [div_le_one hden1]
    nlinarith [sq_nonneg (z - 1)]

/-- Eigenvalue discrepancy estimate from Lemma `\ref{lem:asymptotic}`: for $\lambda_1 \ge 0$,
$\lambda_2 \in \mathbb{R}$, and $\varepsilon \in \mathbb{R}$,
$$\left|\frac{\lambda_1^2 \sqrt{\lambda_1 \lambda_2}}{(\lambda_1 + \varepsilon^2)^2} -
  \sqrt{\lambda_1 \lambda_2}\right| \le \sqrt{\lambda_2}\,|\varepsilon|.$$ -/
theorem asymptotic_eigenvalue_diff_le {lam₁ lam₂ eps : ℝ} (h1 : 0 ≤ lam₁) :
    |lam₁ ^ 2 * Real.sqrt (lam₁ * lam₂) / (lam₁ + eps ^ 2) ^ 2 -
        Real.sqrt (lam₁ * lam₂)| ≤
      Real.sqrt lam₂ * |eps| := by
  by_cases h10 : lam₁ = 0
  · subst h10
    simp [mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)]
  have h1pos : 0 < lam₁ := lt_of_le_of_ne h1 (Ne.symm h10)
  by_cases he0 : eps = 0
  · subst he0
    have hne : lam₁ ≠ 0 := h1pos.ne'
    have heq : lam₁ ^ 2 * Real.sqrt (lam₁ * lam₂) / (lam₁ + 0 ^ 2) ^ 2 -
        Real.sqrt (lam₁ * lam₂) = 0 := by
      field_simp [hne]
      ring
    rw [heq, abs_zero, mul_zero]
  have hden_pos : 0 < (lam₁ + eps ^ 2) ^ 2 := by positivity
  have hsqrt_prod : Real.sqrt (lam₁ * lam₂) = Real.sqrt lam₁ * Real.sqrt lam₂ :=
    Real.sqrt_mul h1 lam₂
  have hfactor :
      lam₁ ^ 2 * Real.sqrt (lam₁ * lam₂) / (lam₁ + eps ^ 2) ^ 2 - Real.sqrt (lam₁ * lam₂) =
        -(Real.sqrt lam₂ * |eps| *
          ((|eps| / Real.sqrt lam₁) * (2 + (|eps| / Real.sqrt lam₁) ^ 2) /
            (1 + (|eps| / Real.sqrt lam₁) ^ 2) ^ 2)) := by
    have hs1 : Real.sqrt lam₁ ≠ 0 := (Real.sqrt_pos.mpr h1pos).ne'
    have hsq1 : Real.sqrt lam₁ ^ 2 = lam₁ := Real.sq_sqrt h1
    have habs_sq : |eps| ^ 2 = eps ^ 2 := sq_abs eps
    rw [hsqrt_prod]
    field_simp [hs1, hden_pos.ne']
    rw [hsq1, habs_sq]
    ring
  rw [hfactor, abs_neg, abs_of_nonneg]
  · set z : ℝ := |eps| / Real.sqrt lam₁
    have hz : 0 ≤ z := div_nonneg (abs_nonneg eps) (Real.sqrt_nonneg lam₁)
    have hsc := scalar_asymptotic_ratio_le_one hz
    have hratio_le : z * (2 + z ^ 2) / (1 + z ^ 2) ^ 2 ≤ 1 := hsc.2.1.trans hsc.2.2
    calc
      Real.sqrt lam₂ * |eps| * (z * (2 + z ^ 2) / (1 + z ^ 2) ^ 2)
        ≤ Real.sqrt lam₂ * |eps| * 1 :=
          mul_le_mul_of_nonneg_left hratio_le (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      _ = Real.sqrt lam₂ * |eps| := mul_one _
  · refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) ?_
    exact (scalar_asymptotic_ratio_le_one (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).1

private lemma diag_mul_diagonal_mul_transpose_pow {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (hQTQ : Qᵀ * Q = 1) (hQQT : Q * Qᵀ = 1)
    (d : n → ℝ) (k : ℕ) :
    (Q * Matrix.diagonal d * Qᵀ) ^ k = Q * Matrix.diagonal (fun i ↦ d i ^ k) * Qᵀ := by
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [Matrix.diagonal_one, Matrix.mul_one, hQQT]
  | succ k ih =>
    rw [pow_succ, ih]
    calc
      (Q * Matrix.diagonal (fun i ↦ d i ^ k) * Qᵀ) * (Q * Matrix.diagonal d * Qᵀ)
        = Q * Matrix.diagonal (fun i ↦ d i ^ k) * (Qᵀ * Q) * Matrix.diagonal d * Qᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ d i ^ k) * Matrix.diagonal d) * Qᵀ := by
            rw [hQTQ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i ↦ d i ^ (k + 1)) * Qᵀ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp [pow_succ]
            · simp [hij]

private lemma spectralNorm_orthogonal_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (hQTQ : Qᵀ * Q = 1) (d : n → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, |d i| ≤ C) :
    Matrix.spectralNorm (Q * Matrix.diagonal d * Qᵀ) ≤ C := by
  have hQnorm : Matrix.spectralNorm Q ≤ 1 := by
    have hsq : Matrix.spectralNorm Q ^ 2 ≤ 1 := by
      rw [← Matrix.spectralNorm_transpose_mul_self, hQTQ]
      rw [Matrix.spectralNorm_le_iff zero_le_one]
      intro x
      simp
    nlinarith [Matrix.spectralNorm_nonneg Q]
  have hQTnorm : Matrix.spectralNorm Qᵀ ≤ 1 := by
    simpa [Matrix.spectralNorm_transpose] using hQnorm
  have hDnorm : Matrix.spectralNorm (Matrix.diagonal d) ≤ C := by
    rw [Matrix.spectralNorm_le_iff hC]
    intro x
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : ((Matrix.diagonal d).toEuclideanLin x) i = d i * x i := by
      simp [Matrix.mulVec_diagonal]
    rw [hcoord]
    have hdi : (d i) ^ 2 ≤ C ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg (d i)) hC).mpr (hd i)
      simpa [sq_abs] using h
    calc
      (d i * x i) ^ 2 = (d i) ^ 2 * (x i) ^ 2 := by ring
      _ ≤ C ^ 2 * (x i) ^ 2 := mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
  calc
    Matrix.spectralNorm (Q * Matrix.diagonal d * Qᵀ)
      ≤ Matrix.spectralNorm (Q * Matrix.diagonal d) * Matrix.spectralNorm Qᵀ :=
        Matrix.spectralNorm_mul_le _ _
    _ ≤ (Matrix.spectralNorm Q * Matrix.spectralNorm (Matrix.diagonal d)) *
          Matrix.spectralNorm Qᵀ := by
        refine mul_le_mul_of_nonneg_right (Matrix.spectralNorm_mul_le _ _)
          (Matrix.spectralNorm_nonneg _)
    _ ≤ (1 * C) * 1 := by
        refine mul_le_mul (mul_le_mul hQnorm hDnorm (Matrix.spectralNorm_nonneg _) zero_le_one)
          hQTnorm (Matrix.spectralNorm_nonneg _) (mul_nonneg zero_le_one hC)
    _ = C := by ring

private lemma gram_eigenvalue_le_spectralNorm_sq {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ)
    (i : Fin 2) :
    (gramMatrix_isHermitian G).eigenvalues i ≤ Matrix.spectralNorm G ^ 2 := by
  let hB := gramMatrix_isHermitian G
  let v : EuclideanSpace ℝ (Fin 2) := hB.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hB.eigenvectorBasis.norm_eq_one i
  have hmul : (gramMatrix G) *ᵥ v.ofLp = (hB.eigenvalues i) • v.ofLp :=
    hB.mulVec_eigenvectorBasis i
  have hquad : hB.eigenvalues i = inner ℝ v ((gramMatrix G).toEuclideanLin v) := by
    have hinner :
        inner ℝ v ((gramMatrix G).toEuclideanLin v) = hB.eigenvalues i * inner ℝ v v := by
      rw [← inner_smul_right, eq_comm]
      have hvec : (gramMatrix G).toEuclideanLin v = (hB.eigenvalues i) • v := by
        ext a
        have ha := congrArg (fun f : Fin 2 → ℝ ↦ f a) hmul
        simpa using ha
      rw [hvec]
    rw [hinner, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  have hbound : inner ℝ v ((gramMatrix G).toEuclideanLin v) ≤
      Matrix.spectralNorm (gramMatrix G) := by
    calc
      inner ℝ v ((gramMatrix G).toEuclideanLin v)
        ≤ ‖v‖ * ‖(gramMatrix G).toEuclideanLin v‖ := real_inner_le_norm _ _
      _ ≤ ‖v‖ * (Matrix.spectralNorm (gramMatrix G) * ‖v‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm _ _) (norm_nonneg _)
      _ = Matrix.spectralNorm (gramMatrix G) := by rw [hv_norm]; ring
  rw [hquad]
  refine hbound.trans ?_
  rw [gramMatrix_def, Matrix.spectralNorm_transpose_mul_self]

private lemma smul_one_eq_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (hQQT : Q * Qᵀ = 1) (c : ℝ) :
    c • (1 : Matrix n n ℝ) = Q * Matrix.diagonal (fun _ ↦ c) * Qᵀ := by
  have hd : (Matrix.diagonal (fun _ : n ↦ c)) = c • (1 : Matrix n n ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQT]

/-- **Lemma `lem:asymptotic`** (Section 7): for any gradient matrix $G \in \mathbb{R}^{d \times 2}$
with Gram matrix $B = G^\top G$ and any $\varepsilon \ne 0$,
$$\|J_G B (B + \varepsilon^2 I_2)^{-2} B - J_G I_2\|_2 \le \|G\|_2 |\varepsilon|,$$
where $\|\cdot\|_2$ is the Euclidean spectral norm (`Matrix.spectralNorm`, the largest singular
value of $G$). -/
theorem asymptotic_mobility_spectralNorm_le {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ)
    {eps : ℝ} (heps : eps ≠ 0) :
    let B := gramMatrix G
    Matrix.spectralNorm
        (jacobianDet G • (B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B) -
          jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤
      Matrix.spectralNorm G * |eps| := by
  intro B
  let hB : B.IsHermitian := gramMatrix_isHermitian G
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
  let lam : Fin 2 → ℝ := hB.eigenvalues
  have hQTQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hQQT : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hspec : B = Q * Matrix.diagonal lam * Qᵀ := by
    simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, Matrix.mul_assoc] using
      hB.spectral_theorem
  have hlam_nonneg : ∀ i : Fin 2, 0 ≤ lam i := fun i ↦
    (gramMatrix_posSemidef G).eigenvalues_nonneg i
  have hdet : (gramMatrix G).det = lam 0 * lam 1 := by
    have hd := hB.det_eq_prod_eigenvalues
    simpa [B, lam, Fin.prod_univ_two] using hd
  have hJ_eq : jacobianDet G = Real.sqrt (lam 0 * lam 1) := by
    rw [jacobianDet_def, hdet]
  let S : Matrix (Fin 2) (Fin 2) ℝ := B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have heps_sq : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
  have hS_diag : S = Q * Matrix.diagonal (fun i ↦ lam i + eps ^ 2) * Qᵀ := by
    calc
      S = Q * Matrix.diagonal lam * Qᵀ + Q * Matrix.diagonal (fun _ ↦ eps ^ 2) * Qᵀ := by
          dsimp [S]
          rw [hspec]
          congr 1
          exact smul_one_eq_conj_diagonal Q hQQT (eps ^ 2)
      _ = Q * (Matrix.diagonal lam + Matrix.diagonal (fun _ ↦ eps ^ 2)) * Qᵀ := by
          simp only [Matrix.add_mul, Matrix.mul_add]
      _ = Q * Matrix.diagonal (fun i ↦ lam i + eps ^ 2) * Qᵀ := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]
  have hS2_diag : S ^ 2 = Q * Matrix.diagonal (fun i ↦ (lam i + eps ^ 2) ^ 2) * Qᵀ := by
    rw [hS_diag, diag_mul_diagonal_mul_transpose_pow Q hQTQ hQQT _ 2]
  have hS2_inv : (S ^ 2)⁻¹ = Q * Matrix.diagonal (fun i ↦ ((lam i + eps ^ 2) ^ 2)⁻¹) * Qᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hS2_diag]
    calc
      (Q * Matrix.diagonal (fun i ↦ (lam i + eps ^ 2) ^ 2) * Qᵀ) *
          (Q * Matrix.diagonal (fun i ↦ ((lam i + eps ^ 2) ^ 2)⁻¹) * Qᵀ)
        = Q * Matrix.diagonal (fun i ↦ (lam i + eps ^ 2) ^ 2) * (Qᵀ * Q) *
            Matrix.diagonal (fun i ↦ ((lam i + eps ^ 2) ^ 2)⁻¹) * Qᵀ := by
              simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ (lam i + eps ^ 2) ^ 2) *
              Matrix.diagonal (fun i ↦ ((lam i + eps ^ 2) ^ 2)⁻¹)) * Qᵀ := by
              rw [hQTQ, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = Q * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Qᵀ := by
              congr 2
              ext i j
              by_cases hij : i = j
              · subst hij
                have hpos : 0 < lam i + eps ^ 2 := add_pos_of_nonneg_of_pos (hlam_nonneg i) heps_sq
                have hne : (lam i + eps ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
                simp [hne]
              · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hQQT]
  have hprod :
      jacobianDet G • (B * (S ^ 2)⁻¹ * B) - jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Q * Matrix.diagonal
          (fun i ↦ lam i ^ 2 * Real.sqrt (lam 0 * lam 1) / (lam i + eps ^ 2) ^ 2 -
            Real.sqrt (lam 0 * lam 1)) * Qᵀ := by
    have hBprod :
        B * (S ^ 2)⁻¹ * B =
          Q * Matrix.diagonal (fun i ↦ lam i ^ 2 / (lam i + eps ^ 2) ^ 2) * Qᵀ := by
      rw [hspec, hS2_inv]
      calc
        (Q * Matrix.diagonal lam * Qᵀ) *
            (Q * Matrix.diagonal (fun i ↦ ((lam i + eps ^ 2) ^ 2)⁻¹) * Qᵀ) *
            (Q * Matrix.diagonal lam * Qᵀ)
          = Q * (Matrix.diagonal lam * (Qᵀ * Q) *
              Matrix.diagonal (fun i ↦ ((lam i + eps ^ 2) ^ 2)⁻¹) * (Qᵀ * Q) *
              Matrix.diagonal lam) * Qᵀ := by
                simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal lam * Matrix.diagonal (fun i ↦ ((lam i + eps ^ 2) ^ 2)⁻¹) *
              Matrix.diagonal lam) * Qᵀ := by
                rw [hQTQ, Matrix.mul_one, Matrix.mul_one]
        _ = Q * Matrix.diagonal (fun i ↦ lam i ^ 2 / (lam i + eps ^ 2) ^ 2) * Qᵀ := by
                congr 2
                ext i j
                by_cases hij : i = j
                · subst hij
                  simp [div_eq_mul_inv]
                  ring
                · simp [hij]
    rw [hBprod, hJ_eq]
    have hsmul1 :
        Real.sqrt (lam 0 * lam 1) •
            (Q * Matrix.diagonal (fun i ↦ lam i ^ 2 / (lam i + eps ^ 2) ^ 2) * Qᵀ) =
          Q * Matrix.diagonal (fun i ↦ lam i ^ 2 * Real.sqrt (lam 0 * lam 1) /
            (lam i + eps ^ 2) ^ 2) * Qᵀ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
      ring
    have hsmul2 :
        Real.sqrt (lam 0 * lam 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Q * Matrix.diagonal (fun _ ↦ Real.sqrt (lam 0 * lam 1)) * Qᵀ :=
      smul_one_eq_conj_diagonal Q hQQT (Real.sqrt (lam 0 * lam 1))
    rw [hsmul1, hsmul2, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [show (jacobianDet G • (B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B) -
      jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      jacobianDet G • (B * (S ^ 2)⁻¹ * B) - jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl]
  rw [hprod]
  refine spectralNorm_orthogonal_conj_diagonal Q hQTQ _
    (mul_nonneg (Matrix.spectralNorm_nonneg G) (abs_nonneg eps)) fun i ↦ ?_
  fin_cases i
  · have hdiff := asymptotic_eigenvalue_diff_le (hlam_nonneg 0) (lam₂ := lam 1) (eps := eps)
    have hlam1_le : Real.sqrt (lam 1) ≤ Matrix.spectralNorm G := by
      have hs := Real.sqrt_le_sqrt (gram_eigenvalue_le_spectralNorm_sq G 1)
      rwa [Real.sqrt_sq (Matrix.spectralNorm_nonneg G)] at hs
    exact hdiff.trans (mul_le_mul_of_nonneg_right hlam1_le (abs_nonneg eps))
  · have hcomm : lam 0 * lam 1 = lam 1 * lam 0 := mul_comm _ _
    rw [hcomm]
    have hdiff := asymptotic_eigenvalue_diff_le (hlam_nonneg 1) (lam₂ := lam 0) (eps := eps)
    have hlam0_le : Real.sqrt (lam 0) ≤ Matrix.spectralNorm G := by
      have hs := Real.sqrt_le_sqrt (gram_eigenvalue_le_spectralNorm_sq G 0)
      rwa [Real.sqrt_sq (Matrix.spectralNorm_nonneg G)] at hs
    exact hdiff.trans (mul_le_mul_of_nonneg_right hlam0_le (abs_nonneg eps))

/-- Operator-action error bound following directly from Lemma `\ref{lem:asymptotic}`:
for any vector $v \in \mathbb{R}^2$,
$$\left\|\big(J_G B (B + \varepsilon^2 I_2)^{-2} B - J_G I_2\big) v\right\|
  \le \|G\|_2 |\varepsilon| \|v\|.$$ -/
theorem asymptotic_mobility_vec_norm_le {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ)
    {eps : ℝ} (heps : eps ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    let B := gramMatrix G
    ‖(jacobianDet G • (B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B) -
        jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin v‖ ≤
      Matrix.spectralNorm G * |eps| * ‖v‖ := by
  intro B
  exact (Matrix.norm_toEuclideanLin_le_spectralNorm _ v).trans
    (mul_le_mul_of_nonneg_right (asymptotic_mobility_spectralNorm_le G heps) (norm_nonneg v))

/-- Quadratic-form version of Lemma `\ref{lem:asymptotic}` used in Section 6
`\eqref{eq:tjperturbation}` and Section 7:
$$\left|v^\top \big(J_G B (B + \varepsilon^2 I_2)^{-2} B - J_G I_2\big) v\right|
  \le \|G\|_2 |\varepsilon| \|v\|^2.$$ -/
theorem asymptotic_mobility_quad_abs_le {d : ℕ} (G : Matrix (Fin d) (Fin 2) ℝ)
    {eps : ℝ} (heps : eps ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    let B := gramMatrix G
    let E := jacobianDet G • (B * ((B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2)⁻¹ * B) -
        jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    |inner ℝ v (E.toEuclideanLin v)| ≤ Matrix.spectralNorm G * |eps| * ‖v‖ ^ 2 := by
  intro B E
  have hcs : |inner ℝ v (E.toEuclideanLin v)| ≤ ‖v‖ * ‖E.toEuclideanLin v‖ :=
    abs_real_inner_le_norm _ _
  have hv := asymptotic_mobility_vec_norm_le G heps v
  calc
    |inner ℝ v (E.toEuclideanLin v)| ≤ ‖v‖ * ‖E.toEuclideanLin v‖ := hcs
    _ ≤ ‖v‖ * (Matrix.spectralNorm G * |eps| * ‖v‖) :=
        mul_le_mul_of_nonneg_left hv (norm_nonneg v)
    _ = Matrix.spectralNorm G * |eps| * ‖v‖ ^ 2 := by ring

/-! ### Section 7 Remark: Simplified $2 \times 2$ Mobility for $N = 3$ Phases -/

private lemma gramMatrix_smul_asym {d : ℕ} (c : ℝ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    gramMatrix (c • G) = c ^ 2 • gramMatrix G := by
  rw [gramMatrix_def, gramMatrix_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, sq]

private lemma jacobianDet_smul_asym {d : ℕ} (c : ℝ) (G : Matrix (Fin d) (Fin 2) ℝ) :
    jacobianDet (c • G) = c ^ 2 * jacobianDet G := by
  rw [jacobianDet_def, jacobianDet_def, gramMatrix_smul_asym, Matrix.det_smul, Fintype.card_fin]
  rw [Real.sqrt_mul (sq_nonneg (c ^ 2)), Real.sqrt_sq (sq_nonneg c)]

/-- Matrix commutation $(G^\top G + \varepsilon^2 I_2) G^\top = G^\top (G G^\top +
\varepsilon^2 I_2)$ and its inverse identity for $N = 3$ phases ($d = 2$). -/
theorem gram_transpose_inv_comm (eps : ℝ) (heps : eps ≠ 0) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * G =
      gramMatrix G * (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
  have heps2 : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
  have hGGT_pos : (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    have h0 : (G * Gᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose G
    exact Matrix.PosDef.posSemidef_add h0 (Matrix.PosDef.one.smul heps2)
  have hGTG_pos : (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add (gramMatrix_posSemidef G) (Matrix.PosDef.one.smul heps2)
  have hcomm :
      (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Gᵀ =
        Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [gramMatrix_def]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hinv_comm :
      (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Gᵀ =
        Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
    have hu1 : IsUnit (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := hGTG_pos.isUnit
    have hu2 : IsUnit (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := hGGT_pos.isUnit
    calc
      (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Gᵀ
        = (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
            (Gᵀ * ((G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
              (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹)) := by
            rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu2),
              Matrix.mul_one]
      _ = ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
            ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Gᵀ)) *
            (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
            rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
            rw [← Matrix.mul_assoc _ (_ + _),
              Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu1),
              Matrix.one_mul]
  calc
    Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * G
      = (Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) * G := rfl
    _ = ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * Gᵀ) * G := by
          rw [← hinv_comm]
    _ = (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * gramMatrix G := by
          rw [Matrix.mul_assoc, ← gramMatrix_def]
    _ = gramMatrix G * (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
          have heq :
              (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * gramMatrix G =
                gramMatrix G * (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
            simp [Matrix.add_mul, Matrix.mul_add]
          have hu1 : IsUnit (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
            hGTG_pos.isUnit
          calc
            (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * gramMatrix G
              = (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
                  (gramMatrix G * ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
                    (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹)) := by
                  rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu1),
                    Matrix.mul_one]
            _ = ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
                  ((gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * gramMatrix G)) *
                  (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
                  rw [heq]; simp only [Matrix.mul_assoc]
            _ = gramMatrix G * (gramMatrix G + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
                  rw [← Matrix.mul_assoc _ (_ + _),
                    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu1),
                    Matrix.one_mul]

/-- Scalar eigenvalue estimate for Remark `\eqref{eq:simplifiedmob}`:
for $\lambda_1 \ge 0$ and $\lambda_2, \varepsilon \in \mathbb{R}$,
$$\left|\frac{\lambda_1 \sqrt{\lambda_1 \lambda_2}}{\lambda_1 + \varepsilon^2} -
  \sqrt{\lambda_1 \lambda_2}\right| \le \sqrt{\lambda_2}\,|\varepsilon|.$$ -/
theorem simplified_eigenvalue_diff_le {lam₁ lam₂ eps : ℝ} (h1 : 0 ≤ lam₁) :
    |lam₁ * Real.sqrt (lam₁ * lam₂) / (lam₁ + eps ^ 2) - Real.sqrt (lam₁ * lam₂)| ≤
      Real.sqrt lam₂ * |eps| := by
  by_cases h10 : lam₁ = 0
  · subst h10
    simp [mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)]
  have h1pos : 0 < lam₁ := lt_of_le_of_ne h1 (Ne.symm h10)
  by_cases he0 : eps = 0
  · subst he0
    have hne : lam₁ ≠ 0 := h1pos.ne'
    have heq : lam₁ * Real.sqrt (lam₁ * lam₂) / (lam₁ + 0 ^ 2) - Real.sqrt (lam₁ * lam₂) = 0 := by
      field_simp [hne]
      ring
    rw [heq, abs_zero, mul_zero]
  have hden_pos : 0 < lam₁ + eps ^ 2 := by positivity
  have hs1 : Real.sqrt lam₁ ≠ 0 := (Real.sqrt_pos.mpr h1pos).ne'
  have hsq1 : Real.sqrt lam₁ ^ 2 = lam₁ := Real.sq_sqrt h1
  have habs_sq : |eps| ^ 2 = eps ^ 2 := sq_abs eps
  have hfactor :
      lam₁ * Real.sqrt (lam₁ * lam₂) / (lam₁ + eps ^ 2) - Real.sqrt (lam₁ * lam₂) =
        -(Real.sqrt lam₂ * |eps| *
          ((|eps| / Real.sqrt lam₁) / (1 + (|eps| / Real.sqrt lam₁) ^ 2))) := by
    rw [Real.sqrt_mul h1 lam₂]
    field_simp [hs1, hden_pos.ne']
    rw [hsq1, habs_sq]
    ring
  rw [hfactor, abs_neg, abs_of_nonneg]
  · set z : ℝ := |eps| / Real.sqrt lam₁
    have hz : 0 ≤ z := div_nonneg (abs_nonneg eps) (Real.sqrt_nonneg lam₁)
    have hz_le : z / (1 + z ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (z - 1 / 2)]
    calc
      Real.sqrt lam₂ * |eps| * (z / (1 + z ^ 2)) ≤ Real.sqrt lam₂ * |eps| * 1 :=
        mul_le_mul_of_nonneg_left hz_le (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
      _ = Real.sqrt lam₂ * |eps| := mul_one _
  · positivity

/-- **Remark `\eqref{eq:simplifiedmob}`** (Section 7): for $N = 3$ phases ($d = 2$), the
simplified $2 \times 2$ inverse mobility satisfies the same $O(\varepsilon)$ asymptotic
approximation as the full Woodbury inverse:
$$\|J_G B (B + \varepsilon^2 I_2)^{-1} - J_G I_2\|_2 \le \|G\|_2 |\varepsilon|.$$ -/
theorem simplifiedMobility_asymptotic_spectralNorm_le (G : Matrix (Fin 2) (Fin 2) ℝ)
    {eps : ℝ} (heps : eps ≠ 0) :
    Matrix.spectralNorm
        (jacobianDet G • (Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * G) -
          jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤
      Matrix.spectralNorm G * |eps| := by
  let B := gramMatrix G
  rw [gram_transpose_inv_comm eps heps G]
  let hB : B.IsHermitian := gramMatrix_isHermitian G
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
  let lam : Fin 2 → ℝ := hB.eigenvalues
  have hQTQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hQQT : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hspec : B = Q * Matrix.diagonal lam * Qᵀ := by
    simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def, Matrix.mul_assoc] using
      hB.spectral_theorem
  have hlam_nonneg : ∀ i : Fin 2, 0 ≤ lam i := fun i ↦
    (gramMatrix_posSemidef G).eigenvalues_nonneg i
  have hdet : (gramMatrix G).det = lam 0 * lam 1 := by
    have hd := hB.det_eq_prod_eigenvalues
    simpa [B, lam, Fin.prod_univ_two] using hd
  have hJ_eq : jacobianDet G = Real.sqrt (lam 0 * lam 1) := by
    rw [jacobianDet_def, hdet]
  let S : Matrix (Fin 2) (Fin 2) ℝ := B + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have heps_sq : 0 < eps ^ 2 := sq_pos_of_ne_zero heps
  have hS_diag : S = Q * Matrix.diagonal (fun i ↦ lam i + eps ^ 2) * Qᵀ := by
    calc
      S = Q * Matrix.diagonal lam * Qᵀ + Q * Matrix.diagonal (fun _ ↦ eps ^ 2) * Qᵀ := by
          dsimp [S]
          rw [hspec]
          congr 1
          exact smul_one_eq_conj_diagonal Q hQQT (eps ^ 2)
      _ = Q * (Matrix.diagonal lam + Matrix.diagonal (fun _ ↦ eps ^ 2)) * Qᵀ := by
          simp only [Matrix.add_mul, Matrix.mul_add]
      _ = Q * Matrix.diagonal (fun i ↦ lam i + eps ^ 2) * Qᵀ := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]
  have hS_inv : S⁻¹ = Q * Matrix.diagonal (fun i ↦ (lam i + eps ^ 2)⁻¹) * Qᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hS_diag]
    calc
      (Q * Matrix.diagonal (fun i ↦ lam i + eps ^ 2) * Qᵀ) *
          (Q * Matrix.diagonal (fun i ↦ (lam i + eps ^ 2)⁻¹) * Qᵀ)
        = Q * Matrix.diagonal (fun i ↦ lam i + eps ^ 2) * (Qᵀ * Q) *
            Matrix.diagonal (fun i ↦ (lam i + eps ^ 2)⁻¹) * Qᵀ := by
              simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun i ↦ lam i + eps ^ 2) *
              Matrix.diagonal (fun i ↦ (lam i + eps ^ 2)⁻¹)) * Qᵀ := by
            rw [hQTQ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Q * (1 : Matrix (Fin 2) (Fin 2) ℝ) * Qᵀ := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              have hpos : 0 < lam i + eps ^ 2 := add_pos_of_nonneg_of_pos (hlam_nonneg i) heps_sq
              simp [hpos.ne']
            · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hQQT]
  have hprod :
      jacobianDet G • (B * S⁻¹) - jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Q * Matrix.diagonal
          (fun i ↦ lam i * Real.sqrt (lam 0 * lam 1) / (lam i + eps ^ 2) -
            Real.sqrt (lam 0 * lam 1)) * Qᵀ := by
    have hBS : B * S⁻¹ = Q * Matrix.diagonal (fun i ↦ lam i / (lam i + eps ^ 2)) * Qᵀ := by
      rw [hspec, hS_inv]
      calc
        (Q * Matrix.diagonal lam * Qᵀ) *
            (Q * Matrix.diagonal (fun i ↦ (lam i + eps ^ 2)⁻¹) * Qᵀ)
          = Q * (Matrix.diagonal lam * (Qᵀ * Q) *
              Matrix.diagonal (fun i ↦ (lam i + eps ^ 2)⁻¹)) * Qᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal lam * Matrix.diagonal (fun i ↦ (lam i + eps ^ 2)⁻¹)) * Qᵀ := by
              rw [hQTQ, Matrix.mul_one]
        _ = Q * Matrix.diagonal (fun i ↦ lam i / (lam i + eps ^ 2)) * Qᵀ := by
              congr 2
              ext i j
              by_cases hij : i = j
              · subst hij
                simp [div_eq_mul_inv]
              · simp [hij]
    rw [hBS, hJ_eq]
    have hsmul1 :
        Real.sqrt (lam 0 * lam 1) •
            (Q * Matrix.diagonal (fun i ↦ lam i / (lam i + eps ^ 2)) * Qᵀ) =
          Q * Matrix.diagonal (fun i ↦ lam i * Real.sqrt (lam 0 * lam 1) /
            (lam i + eps ^ 2)) * Qᵀ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
      ring
    have hsmul2 :
        Real.sqrt (lam 0 * lam 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
          Q * Matrix.diagonal (fun _ ↦ Real.sqrt (lam 0 * lam 1)) * Qᵀ :=
      smul_one_eq_conj_diagonal Q hQQT (Real.sqrt (lam 0 * lam 1))
    rw [hsmul1, hsmul2, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  change Matrix.spectralNorm (jacobianDet G • (B * S⁻¹) -
      jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ Matrix.spectralNorm G * |eps|
  rw [hprod]
  refine spectralNorm_orthogonal_conj_diagonal Q hQTQ _
    (mul_nonneg (Matrix.spectralNorm_nonneg G) (abs_nonneg eps)) fun i ↦ ?_
  fin_cases i
  · have hdiff := simplified_eigenvalue_diff_le (hlam_nonneg 0) (lam₂ := lam 1) (eps := eps)
    have hlam1_le : Real.sqrt (lam 1) ≤ Matrix.spectralNorm G := by
      have hs := Real.sqrt_le_sqrt (gram_eigenvalue_le_spectralNorm_sq G 1)
      rwa [Real.sqrt_sq (Matrix.spectralNorm_nonneg G)] at hs
    exact hdiff.trans (mul_le_mul_of_nonneg_right hlam1_le (abs_nonneg eps))
  · have hcomm : lam 0 * lam 1 = lam 1 * lam 0 := mul_comm _ _
    rw [hcomm]
    have hdiff := simplified_eigenvalue_diff_le (hlam_nonneg 1) (lam₂ := lam 0) (eps := eps)
    have hlam0_le : Real.sqrt (lam 0) ≤ Matrix.spectralNorm G := by
      have hs := Real.sqrt_le_sqrt (gram_eigenvalue_le_spectralNorm_sq G 0)
      rwa [Real.sqrt_sq (Matrix.spectralNorm_nonneg G)] at hs
    exact hdiff.trans (mul_le_mul_of_nonneg_right hlam0_le (abs_nonneg eps))

/-- Stretched leading-order asymptotic bridge (`7-asymptotics.tex:153-159`) for the simplified
$2 \times 2$ inverse mobility `simplifiedInvMobilityMatrix`: evaluating at $\nabla u =
\varepsilon^{-1} G$ and $\dot{u} = -\varepsilon^{-1} G \dot{p}$ gives the same $O(\varepsilon^{-3})$
leading term $-\frac{J_G}{\varepsilon^3 m_{TJ} A_W} \dot{p}$ with $O(\varepsilon^{-2})$ error
from $I_2$ and $O(\|G\|_2 |\varepsilon|)$ spectral error from
`simplifiedMobility_asymptotic_spectralNorm_le`. -/
theorem simplifiedMobility_leading_balance (A_W eps m_TJ : ℝ) (hA : 0 < A_W) (heps : eps ≠ 0)
    (hm : 0 < m_TJ) (G : Matrix (Fin 2) (Fin 2) ℝ) (p_dot : EuclideanSpace ℝ (Fin 2)) :
    let gradU := eps⁻¹ • G
    let lhs := (gradUᵀ).toEuclideanLin
      ((simplifiedInvMobilityMatrix A_W eps m_TJ gradU).toEuclideanLin
        (-(eps⁻¹) • G.toEuclideanLin p_dot))
    let lead := -(jacobianDet G / (eps ^ 3 * m_TJ * A_W)) •
      (Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * G).toEuclideanLin p_dot
    let subLead := -(eps⁻¹ ^ 2) • (gramMatrix G).toEuclideanLin p_dot
    lhs = lead + subLead ∧
      ‖eps ^ 3 • lead - (-(jacobianDet G / (m_TJ * A_W)) • p_dot)‖ ≤
        (Matrix.spectralNorm G * |eps| / (m_TJ * A_W)) * ‖p_dot‖ := by
  intro gradU lhs lead subLead
  have heps2 : eps ^ 2 ≠ 0 := pow_ne_zero 2 heps
  have hGGT_pos : (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    have h0 : (G * Gᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose G
    exact Matrix.PosDef.posSemidef_add h0 (Matrix.PosDef.one.smul (sq_pos_of_ne_zero heps))
  have hinv_scale :
      ((eps⁻¹ • G) * (eps⁻¹ • G)ᵀ + (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        eps ^ 2 • (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
    have hsm : (eps⁻¹ • G) * (eps⁻¹ • G)ᵀ + (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (eps ^ 2)⁻¹ • (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, smul_smul,
        inv_mul_cancel₀ heps2, one_smul]
      congr 2
      ring
    refine Matrix.inv_eq_right_inv ?_
    rw [hsm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ heps2, one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hGGT_pos.isUnit)]
  have hlhs_mat :
      gradUᵀ * simplifiedInvMobilityMatrix A_W eps m_TJ gradU * G =
        eps⁻¹ • gramMatrix G + (jacobianDet G / (eps ^ 2 * A_W * m_TJ)) •
          (Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * G) := by
    dsimp [gradU]
    rw [simplifiedInvMobilityMatrix_def, jacobianDet_smul_asym, hinv_scale]
    have hcoeff :
        (eps⁻¹ ^ 2 * jacobianDet G / (A_W * eps * m_TJ)) •
          (eps ^ 2 • (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) =
          (jacobianDet G / (A_W * eps * m_TJ)) •
            (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ := by
      rw [smul_smul]
      congr 1
      field_simp [heps]
    rw [hcoeff]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, smul_smul, ← gramMatrix_def]
    congr 2
    field_simp [heps]
  have heq : lhs = lead + subLead := by
    have hmul_app : ∀ {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
        (B : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
        (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
      intro l m n A B v
      ext i
      exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm
    have hvec : lhs = -(eps⁻¹) •
        ((gradUᵀ * simplifiedInvMobilityMatrix A_W eps m_TJ gradU * G).toEuclideanLin p_dot) := by
      dsimp [lhs]
      simp only [map_smul, ← hmul_app, ← Matrix.mul_assoc]
    rw [hvec, hlhs_mat, map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_add, smul_smul, smul_smul, add_comm]
    dsimp [lead, subLead]
    congr 1
    · congr 1
      field_simp [heps]
    · congr 1
      ring
  refine ⟨heq, ?_⟩
  have hnorm_eq : eps ^ 3 • lead - (-(jacobianDet G / (m_TJ * A_W)) • p_dot) =
      -(1 / (m_TJ * A_W)) •
        ((jacobianDet G • (Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * G) -
          jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin p_dot) := by
    dsimp [lead]
    rw [smul_smul]
    have hc : eps ^ 3 * -(jacobianDet G / (eps ^ 3 * m_TJ * A_W)) =
        -(jacobianDet G / (m_TJ * A_W)) := by
      field_simp [heps]
    rw [hc, map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply]
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin p_dot = p_dot := by
      ext i
      exact congrFun (Matrix.one_mulVec p_dot.ofLp) i
    rw [hone, smul_sub]
    ext i
    simp [div_eq_mul_inv]
    ring
  rw [hnorm_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr (mul_pos hm hA))]
  have hv := (Matrix.norm_toEuclideanLin_le_spectralNorm _ p_dot).trans
    (mul_le_mul_of_nonneg_right (simplifiedMobility_asymptotic_spectralNorm_le G heps)
      (norm_nonneg p_dot))
  calc
    (1 / (m_TJ * A_W)) *
        ‖(jacobianDet G • (Gᵀ * (G * Gᵀ + eps ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ * G) -
          jacobianDet G • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin p_dot‖
      ≤ (1 / (m_TJ * A_W)) * (Matrix.spectralNorm G * |eps| * ‖p_dot‖) :=
          mul_le_mul_of_nonneg_left hv (one_div_nonneg.mpr (mul_pos hm hA).le)
    _ = (Matrix.spectralNorm G * |eps| / (m_TJ * A_W)) * ‖p_dot‖ := by ring

end Papers.arxiv_2608_00293
