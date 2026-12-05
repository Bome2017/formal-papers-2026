module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11273.CompressionNonzeroBounds
public import Papers.arxiv_2606_11273.TwoDiskDiscretization

/-!
# Concrete Two-Disk Resistance and Mobility Pair Witnesses and Source Discrepancies

This module constructs non-degenerate two-disk resistance and mobility pair MFS witnesses built
on `twoDiskMfsCenters`, `twoDiskMfsSources`, `twoDiskMfsNodes`, `twoDiskFineNodes`,
`twoDiskFineSources`, and `twoDiskPeanutNodes` (`Papers.arxiv_2606_11273.TwoDiskDiscretization`,
with strict compression nonzeroness from `CompressionNonzeroBounds`) and proves seven concrete
theorems (under standard Lean axioms):

1. `exists_two_body_offDiag_nonzero_of_neg_pinv`: concrete counterexample to the double-minus
   schematic in Section 3.2 Remark "Symmetrizing pairs" (`main.tex:1571--1579, 1581--1595`),
   showing the cross-body residual doubles to $2 \cdot \phi_1[\mu_1](X_0) \ne 0$.
2. `exists_two_disk_same_farField_diff_individual_force_and_torque`: concrete two-disk realization
   of Section 3.4 Remark "Fine sources are needed" (`main.tex:1923--1925`), exhibiting coarse and
   fine Stokeslet flows with identical $o(1)$ far-field asymptotics and equal total pair force yet
   distinct per-disk hydrodynamic forces and torques on both disks.
3. `resEftMatrix_shape_and_sign_erratum`: concrete verification of both discrepancies in
   `\eqref{two_force}`, `\eqref{force_ext}` (`main.tex:1907--1920`), and Algorithm 2
   (`main.tex:2045--2046`)—non-matching transpose dimensions (`2*2 ≠ 3`, `2*4 ≠ 3`) and strict
   sign discrepancy `resEftMatrixNoSign *ᵥ v ≠ resEftMatrix *ᵥ v`.
4. `resPeanutAlg2PosBeta_sign_erratum`: concrete counterexample showing that the literal positive
   sign in Algorithm 2 (`main.tex:2045--2046`) violates the fine pair BVP, disagrees with
   `out.betaPairs 0 1`, and doubles the cross-body collocation residual at `X 0`.
5. `mobFMatrix_coarse_vs_fine_erratum`: concrete row-dimension mismatch (`4*3 ≠ 4*4`) in
   Section 4.4 (`main.tex:2416`) vs. the well-typed invertible fine matrix `mobFMatrix` and its
   action `mobFMatrix_mulVec`.
6. `twoDiskResistanceMfsWitness`: joint intended-domain resistance witness (`tol ≤ 0`, `tol_c ≤ 0`,
   `tol_f ≤ 0`) verifying coarse block injectivity, `IsUnit resFMatrix`, `IsReproducingOneBody`,
   `oneBodyCollocMatrix = resOneBodyPrecMatrix`, `twoBodyCollocMatrix = 1` and exact
   `twoBodyFlow` Dirichlet satisfaction, nonzero `resAMatrix`, `peanut_res_leastSquares`,
   Algorithm 3 (`resPeanutMatvec = id`), Algorithm 2 (`resPeanutPostprocess` matching exact Stokes
   Gauss hydrodynamic forces and torques), peanut neck disjointness, and exterior homogeneous
   Stokes PDE satisfaction.
7. `twoDiskMobilityPairMfsWitness`: joint intended-domain mobility pair witness (`tol ≤ 0`,
   `tol_c ≤ 0`, `tol_f ≤ 0`) verifying recompleted one-body injectivity, exact rank-3 RBM range
   equivalence of `mfsMobRbmMat`, `IsUnit mobFMatrix`, `coupledMobilityPairMatrix = 1` and
   `coupledMobilityPairOp = id`, nonzero `mobAMatrix`, `peanut_mob_leastSquares`,
   `mobPeanutMatvec = id`, `mobPeanutPostprocess` velocity/no-slip recovery, exact forcing and PDE
   satisfaction of `mobPeanutCoarseVel`, zero net hydrodynamic force/torque of the
   peanut-compressed pair flow on both disks, and exterior homogeneous Stokes PDE satisfaction.

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `exists_two_body_offDiag_nonzero_of_neg_pinv`.
* `exists_two_disk_same_farField_diff_individual_force_and_torque`.
* `resEftMatrix_shape_and_sign_erratum`, `resPeanutAlg2PosBeta_sign_erratum`.
* `mobFMatrix_coarse_vs_fine_erratum`.
* `twoDiskResistanceMfsWitness`.
* `twoDiskMobilityPairMfsWitness`.

## Source correspondence

* Section 3.2 Remark "Symmetrizing pairs" (`main.tex:1571--1579, 1581--1595`):
  `exists_two_body_offDiag_nonzero_of_neg_pinv`.
* Section 3.4 `\eqref{two_force}`, `\eqref{force_ext}`, Remark "Fine sources are needed", and
  Algorithm 2 (`main.tex:1907--1920`, `1923--1925`, `2045--2046`):
  `exists_two_disk_same_farField_diff_individual_force_and_torque`,
  `resEftMatrix_shape_and_sign_erratum`, `resPeanutAlg2PosBeta_sign_erratum`.
* Section 4.4 (`main.tex:2416`): `mobFMatrix_coarse_vs_fine_erratum`.
* Sections 3.1--3.5: `twoDiskResistanceMfsWitness`.
* Sections 4.1--4.4:
  `twoDiskMobilityPairMfsWitness`.

## Formalization Notes

See items (1), (3), (4), and (5) above, documented further in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Matrix Metric Set TauCeti.PDE
open scoped RealInnerProductSpace

section MainWitnessesAndErrata

/-- **Erratum witness for Section 3.2 Remark "Symmetrizing pairs" (`main.tex:1571--1579,
1581--1595`).**
On the concrete two-disk MFS discretization (`tol ≤ 0`), taking the negative pseudoinverse map
`lamBarNeg := -(P⁺ *ᵥ mu)` (`main.tex:1587`) together with the negated cross-evaluation map
(`main.tex:1571`) cancels the two minus signs. Solving the resulting fine pair system yields a
concrete fine strength vector `beta_bad` whose cross-body residual at `X 0` equals
`2 • sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol mu₁)` and is strictly nonzero. -/
theorem exists_two_body_offDiag_nonzero_of_neg_pinv {tol : ℝ} (htol : tol ≤ 0) :
    let X := twoDiskMfsNodes
    let Y := twoDiskMfsSources
    let Xf₁ := twoDiskFineNodes 0
    let Xf₂ := twoDiskFineNodes 1
    let Yf₁ := twoDiskFineSources 0
    let Yf₂ := twoDiskFineSources 1
    let mu₀ : Fin 3 × Fin 2 → ℝ := 0
    let mu₁ : Fin 3 × Fin 2 → ℝ := mfsBlockMatrix 1 (X 1) (Y 1) *ᵥ testCoarseForceStrengths
    ∃ beta_bad : (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) → ℝ,
      resFMatrix 1 Xf₁ Xf₂ Yf₁ Yf₂ *ᵥ beta_bad =
        -(Matrix.fromBlocks 0 (resQMatrix 1 Xf₁ (Y 1)) (resQMatrix 1 Xf₂ (Y 0)) 0 *ᵥ
          (-(Matrix.fromBlocks ((mfsBlockMatrix 1 (X 0) (Y 0)).truncSvdPinv tol) 0 0
            ((mfsBlockMatrix 1 (X 1) (Y 1)).truncSvdPinv tol) *ᵥ Sum.elim mu₀ mu₁))) ∧
      sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol mu₁) +
          sampleNodalVel (X 0) (mfsResPairCorrVel 1 Yf₁ Yf₂ beta_bad) =
        (2 : ℝ) • sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol mu₁) ∧
      sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol mu₁) +
          sampleNodalVel (X 0) (mfsResPairCorrVel 1 Yf₁ Yf₂ beta_bad) ≠ 0 := by
  intro X Y Xf₁ Xf₂ Yf₁ Yf₂ mu₀ mu₁
  set F := resFMatrix 1 Xf₁ Xf₂ Yf₁ Yf₂
  set rhs :=
    -(Matrix.fromBlocks 0 (resQMatrix 1 Xf₁ (Y 1)) (resQMatrix 1 Xf₂ (Y 0)) 0 *ᵥ
      (-(Matrix.fromBlocks ((mfsBlockMatrix 1 (X 0) (Y 0)).truncSvdPinv tol) 0 0
        ((mfsBlockMatrix 1 (X 1) (Y 1)).truncSvdPinv tol) *ᵥ Sum.elim mu₀ mu₁)))
  set beta_bad := F⁻¹ *ᵥ rhs
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).mp isUnit_resFMatrix_witness
  have h_bad : F *ᵥ beta_bad = rhs := by
    dsimp [beta_bad]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mulVec]
  have hdouble := two_body_colloc_offDiag_doubled_if_neg_pinv 1 X Y tol Xf₁ Xf₂ Yf₁ Yf₂
    (fun m ↦ twoDiskFineNodes_notMem_coarse (by decide) m)
    (fun m ↦ twoDiskFineNodes_notMem_coarse (by decide) m)
    (twoDiskFineNodes_castSucc 0) mu₀ mu₁ beta_bad h_bad
  have hlam₁ : (mfsBlockMatrix 1 (X 1) (Y 1)).truncSvdPinv tol *ᵥ mu₁ =
      testCoarseForceStrengths :=
    truncSvdPinv_coarse_mulVec_cancel 1 htol testCoarseForceStrengths
  have hpt_lt : (4 * Real.pi) *
      (sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol mu₁)) (0, 1) < -1 := by
    rw [sampleNodalVel_apply,
      mfsOneBodyResOp_apply_of_notMem _ _ _ _ _ (twoDiskMfsNodes_disjoint (by decide) 0),
      mfsOneBodyResExtOp_apply]
    have hvel : stokesletSumVel 1 (Y 1)
        (nodalVecEquiv.symm ((mfsBlockMatrix 1 (X 1) (Y 1)).truncSvdPinv tol *ᵥ mu₁))
        (X 0 0) 1 =
        (resQMatrix 1 (twoDiskFineNodes 0) (twoDiskMfsSources 1) *ᵥ
          testCoarseForceStrengths) (0, 1) := by
      rw [hlam₁, resQMatrix_def, mfsBlockMatrix_mulVec]
      change stokesletSumVel 1 (twoDiskMfsSources 1)
          (nodalVecEquiv.symm testCoarseForceStrengths) (twoDiskMfsNodes 0 0) 1 =
        stokesletSumVel 1 (twoDiskMfsSources 1)
          (nodalVecEquiv.symm testCoarseForceStrengths) (twoDiskFineNodes 0 0) 1
      rw [twoDiskFineNodes_castSucc 0 0]
      rfl
    rw [hvel]
    exact cross_rhs_bounds.2 0
  have hne : sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol mu₁) ≠ 0 := by
    intro h0
    have hcomp := congrFun h0 (0, 1)
    simp only [Pi.zero_apply] at hcomp
    rw [hcomp, mul_zero] at hpt_lt
    linarith
  refine ⟨beta_bad, h_bad, hdouble, ?_⟩
  rw [hdouble]
  exact smul_ne_zero (by norm_num) hne

/-- **Two-disk witness for Remark "Fine sources are needed" (`main.tex:1923--1925`).**
On the two unit disks centered at `(0, 0)` and `(3, 0)`, there exist interior coarse strengths
`(lam₁, lam₂)` on `twoDiskMfsSources` and interior fine strengths `(beta₁, beta₂)` on
`twoDiskFineSources` generating classical exterior homogeneous Stokes flows `(u_c, p_c)` and
`(u_f, p_f)` on `fluidDomain` such that:
1. `fun x ↦ u_c x - u_f x` is `o(1)` as `‖x‖ → ∞`;
2. both flows carry the same total pair hydrodynamic force (`-(2, 1)`, matching
   `total_pair_force_preserved_of_farField`);
3. their individual disk hydrodynamic forces and torques differ strictly on **both** disk `0` and
   disk `1`. -/
theorem exists_two_disk_same_farField_diff_individual_force_and_torque :
    let c := twoDiskMfsCenters
    let R : Fin 2 → ℝ := fun _ ↦ 1
    let Y := twoDiskMfsSources
    let Yf := twoDiskFineSources
    ∃ (lam₁ lam₂ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (beta₁ beta₂ : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      let u_c := stokesletSumVel 1 (Sum.elim (Y 0) (Y 1)) (Sum.elim lam₁ lam₂)
      let p_c := stokesletSumPress (Sum.elim (Y 0) (Y 1)) (Sum.elim lam₁ lam₂)
      let u_f := stokesletSumVel 1 (Sum.elim (Yf 0) (Yf 1)) (Sum.elim beta₁ beta₂)
      let p_f := stokesletSumPress (Sum.elim (Yf 0) (Yf 1)) (Sum.elim beta₁ beta₂)
      IsHomogeneousStokesOn (fluidDomain c R) 1 u_c p_c ∧
      IsHomogeneousStokesOn (fluidDomain c R) 1 u_f p_f ∧
      ((fun x ↦ u_c x - u_f x) =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))]
        (fun _ ↦ (1 : ℝ))) ∧
      (∑ j, lam₁ j) + (∑ j, lam₂ j) = (∑ q, beta₁ q) + (∑ q, beta₂ q) ∧
      diskHydrodynamicForce 1 u_c p_c c R 0 + diskHydrodynamicForce 1 u_c p_c c R 1 =
        diskHydrodynamicForce 1 u_f p_f c R 0 + diskHydrodynamicForce 1 u_f p_f c R 1 ∧
      diskHydrodynamicForce 1 u_c p_c c R 0 ≠ diskHydrodynamicForce 1 u_f p_f c R 0 ∧
      diskHydrodynamicForce 1 u_c p_c c R 1 ≠ diskHydrodynamicForce 1 u_f p_f c R 1 ∧
      diskHydrodynamicTorque 1 u_c p_c c R 0 ≠ diskHydrodynamicTorque 1 u_f p_f c R 0 ∧
      diskHydrodynamicTorque 1 u_c p_c c R 1 ≠ diskHydrodynamicTorque 1 u_f p_f c R 1 := by
  intro c R Y Yf
  let lam₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦
    if j = 0 then WithLp.toLp 2 ![1, 1] else 0
  let lam₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j ↦
    if j = 0 then WithLp.toLp 2 ![1, 0] else 0
  let beta₁ : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun q ↦
    if q = 0 then WithLp.toLp 2 ![2, 1] else 0
  let beta₂ : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun q ↦
    match q.1 with
    | 1 => WithLp.toLp 2 ![0, 1]
    | 2 => WithLp.toLp 2 ![0, -1]
    | _ => 0
  refine ⟨lam₁, lam₂, beta₁, beta₂, ?_⟩
  intro u_c p_c u_f p_f
  have hY_mem : ∀ q : Fin 2 ⊕ Fin 2, Sum.elim (Y 0) (Y 1) q ∈ particleClosureUnion c R := by
    rintro (j | j) <;> rw [mem_particleClosureUnion]
    · exact ⟨0, Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact (twoDiskMfsSources_geom 0).2.1 j |>.le)⟩
    · exact ⟨1, Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact (twoDiskMfsSources_geom 1).2.1 j |>.le)⟩
  have hYf_mem : ∀ q : Fin 4 ⊕ Fin 4, Sum.elim (Yf 0) (Yf 1) q ∈ particleClosureUnion c R := by
    rintro (q | q) <;> rw [mem_particleClosureUnion]
    · exact ⟨0, Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact (twoDiskFineSources_geom 0).2.1 q |>.le)⟩
    · exact ⟨1, Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact (twoDiskFineSources_geom 1).2.1 q |>.le)⟩
  have hsol_c := isHomogeneousStokesOn_stokesletSum_fluidDomain (P := 2) zero_lt_one c R
    (Sum.elim (Y 0) (Y 1)) (Sum.elim lam₁ lam₂) hY_mem
  have hsol_f := isHomogeneousStokesOn_stokesletSum_fluidDomain (P := 2) zero_lt_one c R
    (Sum.elim (Yf 0) (Yf 1)) (Sum.elim beta₁ beta₂) hYf_mem
  have hsum_lam₁ : (∑ j, lam₁ j) = WithLp.toLp 2 ![1, 1] := by
    rw [Fin.sum_univ_two]; simp [lam₁]
  have hsum_lam₂ : (∑ j, lam₂ j) = WithLp.toLp 2 ![1, 0] := by
    rw [Fin.sum_univ_two]; simp [lam₂]
  have hsum_beta₁ : (∑ q, beta₁ q) = WithLp.toLp 2 ![2, 1] := by
    rw [Fin.sum_univ_four]; simp [beta₁]
  have hsum_beta₂ : (∑ q, beta₂ q) = 0 := by
    rw [Fin.sum_univ_four]
    ext a; fin_cases a <;> simp [beta₂]
  have htot_eq : (∑ j, lam₁ j) + (∑ j, lam₂ j) = (∑ q, beta₁ q) + (∑ q, beta₂ q) := by
    rw [hsum_lam₁, hsum_lam₂, hsum_beta₁, hsum_beta₂, add_zero]
    ext a; fin_cases a <;> simp; norm_num
  have hsum_c : (∑ q : Fin 2 ⊕ Fin 2, Sum.elim lam₁ lam₂ q) =
      (∑ j, lam₁ j) + (∑ j, lam₂ j) := by rw [Fintype.sum_sum_type]; rfl
  have hsum_f : (∑ q : Fin 4 ⊕ Fin 4, Sum.elim beta₁ beta₂ q) =
      (∑ q, beta₁ q) + (∑ q, beta₂ q) := by rw [Fintype.sum_sum_type]; rfl
  have hfar : (fun x ↦ u_c x - u_f x) =o[Filter.cocompact (EuclideanSpace ℝ (Fin 2))]
      (fun _ ↦ (1 : ℝ)) := by
    have hc := isLittleO_stokesletSumVel_sub_planarStokesletVel 1
      (Sum.elim (Y 0) (Y 1)) (Sum.elim lam₁ lam₂)
    have hf := isLittleO_stokesletSumVel_sub_planarStokesletVel 1
      (Sum.elim (Yf 0) (Yf 1)) (Sum.elim beta₁ beta₂)
    rw [hsum_c] at hc
    rw [hsum_f, ← htot_eq] at hf
    exact (hc.sub hf).congr' (Filter.Eventually.of_forall fun _ ↦ by dsimp only [u_c, u_f]; abel)
      Filter.EventuallyEq.rfl
  have hne_c0 : ∀ q : Fin 2 ⊕ Fin 2, ‖Sum.elim (Y 0) (Y 1) q - c 0‖ ≠ R 0 := by
    rintro (j | j)
    · exact ((twoDiskMfsSources_geom 0).2.1 j).ne
    · exact ((twoDiskMfsSources_geom 1).2.2 (by decide) j).ne'
  have hne_c1 : ∀ q : Fin 2 ⊕ Fin 2, ‖Sum.elim (Y 0) (Y 1) q - c 1‖ ≠ R 1 := by
    rintro (j | j)
    · exact ((twoDiskMfsSources_geom 0).2.2 (by decide) j).ne'
    · exact ((twoDiskMfsSources_geom 1).2.1 j).ne
  have hne_f0 : ∀ q : Fin 4 ⊕ Fin 4, ‖Sum.elim (Yf 0) (Yf 1) q - c 0‖ ≠ R 0 := by
    rintro (q | q)
    · exact ((twoDiskFineSources_geom 0).2.1 q).ne
    · exact ((twoDiskFineSources_geom 1).2.2 (by decide) q).ne'
  have hne_f1 : ∀ q : Fin 4 ⊕ Fin 4, ‖Sum.elim (Yf 0) (Yf 1) q - c 1‖ ≠ R 1 := by
    rintro (q | q)
    · exact ((twoDiskFineSources_geom 0).2.2 (by decide) q).ne'
    · exact ((twoDiskFineSources_geom 1).2.1 q).ne
  have hfilt_c0 : Finset.univ.filter (fun q : Fin 2 ⊕ Fin 2 ↦
      ‖Sum.elim (Y 0) (Y 1) q - c 0‖ < R 0) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (j | j)
    · simp [Y, c, R, (twoDiskMfsSources_geom 0).2.1 j]
    · simp [Y, c, R, not_lt.mpr ((twoDiskMfsSources_geom 1).2.2 (k := 0) (by decide) j).le]
  have hfilt_c1 : Finset.univ.filter (fun q : Fin 2 ⊕ Fin 2 ↦
      ‖Sum.elim (Y 0) (Y 1) q - c 1‖ < R 1) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (j | j)
    · simp [Y, c, R, not_lt.mpr ((twoDiskMfsSources_geom 0).2.2 (k := 1) (by decide) j).le]
    · simp [Y, c, R, (twoDiskMfsSources_geom 1).2.1 j]
  have hfilt_f0 : Finset.univ.filter (fun q : Fin 4 ⊕ Fin 4 ↦
      ‖Sum.elim (Yf 0) (Yf 1) q - c 0‖ < R 0) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext (q | q)
    · simp [Yf, c, R, (twoDiskFineSources_geom 0).2.1 q]
    · simp [Yf, c, R, not_lt.mpr ((twoDiskFineSources_geom 1).2.2 (k := 0) (by decide) q).le]
  have hfilt_f1 : Finset.univ.filter (fun q : Fin 4 ⊕ Fin 4 ↦
      ‖Sum.elim (Yf 0) (Yf 1) q - c 1‖ < R 1) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext (q | q)
    · simp [Yf, c, R, not_lt.mpr ((twoDiskFineSources_geom 0).2.2 (k := 1) (by decide) q).le]
    · simp [Yf, c, R, (twoDiskFineSources_geom 1).2.1 q]
  have hFc0 : diskHydrodynamicForce 1 u_c p_c c R 0 = -(WithLp.toLp 2 ![1, 1]) := by
    rw [diskHydrodynamicForce_stokesletSum zero_lt_one c R 0 zero_lt_one _ _ hne_c0,
      hfilt_c0, Finset.sum_map]
    simp [hsum_lam₁]
  have hFc1 : diskHydrodynamicForce 1 u_c p_c c R 1 = -(WithLp.toLp 2 ![1, 0]) := by
    rw [diskHydrodynamicForce_stokesletSum zero_lt_one c R 1 zero_lt_one _ _ hne_c1,
      hfilt_c1, Finset.sum_map]
    simp [hsum_lam₂]
  have hFf0 : diskHydrodynamicForce 1 u_f p_f c R 0 = -(WithLp.toLp 2 ![2, 1]) := by
    rw [diskHydrodynamicForce_stokesletSum zero_lt_one c R 0 zero_lt_one _ _ hne_f0,
      hfilt_f0, Finset.sum_map]
    simp [hsum_beta₁]
  have hFf1 : diskHydrodynamicForce 1 u_f p_f c R 1 = 0 := by
    rw [diskHydrodynamicForce_stokesletSum zero_lt_one c R 1 zero_lt_one _ _ hne_f1,
      hfilt_f1, Finset.sum_map]
    simp [hsum_beta₂]
  have hFtot_eq : diskHydrodynamicForce 1 u_c p_c c R 0 + diskHydrodynamicForce 1 u_c p_c c R 1 =
      diskHydrodynamicForce 1 u_f p_f c R 0 + diskHydrodynamicForce 1 u_f p_f c R 1 := by
    rw [hFc0, hFc1, hFf0, hFf1, add_zero]
    ext a; fin_cases a <;> simp; norm_num
  have hF0_ne : diskHydrodynamicForce 1 u_c p_c c R 0 ≠ diskHydrodynamicForce 1 u_f p_f c R 0 := by
    rw [hFc0, hFf0]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  have hF1_ne : diskHydrodynamicForce 1 u_c p_c c R 1 ≠ diskHydrodynamicForce 1 u_f p_f c R 1 := by
    rw [hFc1, hFf1]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  have hTc0 : diskHydrodynamicTorque 1 u_c p_c c R 0 = -(1 / 2) := by
    rw [diskHydrodynamicTorque_stokesletSum zero_lt_one c R 0 zero_lt_one _ _ hne_c0,
      hfilt_c0, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Fin.sum_univ_two]
    have h1 : inner ℝ (lam₁ 0) (planarPerp (Y 0 0 - c 0)) = 1 / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [Y, c]
      simp [lam₁, RCLike.inner_apply, PiLp.sub_apply, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have h2 : inner ℝ (lam₁ 1) (planarPerp (Y 0 1 - c 0)) = 0 := by simp [lam₁]
    rw [h1, h2, add_zero]
  have hTc1 : diskHydrodynamicTorque 1 u_c p_c c R 1 = 0 := by
    rw [diskHydrodynamicTorque_stokesletSum zero_lt_one c R 1 zero_lt_one _ _ hne_c1,
      hfilt_c1, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Sum.elim_inr, Fin.sum_univ_two]
    have h1 : inner ℝ (lam₂ 0) (planarPerp (Y 1 0 - c 1)) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [Y, c]
      simp [lam₂, RCLike.inner_apply, PiLp.sub_apply, twoDiskMfsSources_apply,
        twoDiskMfsCenters_apply]
    have h2 : inner ℝ (lam₂ 1) (planarPerp (Y 1 1 - c 1)) = 0 := by simp [lam₂]
    rw [h1, h2, add_zero, neg_zero]
  have hTf0 : diskHydrodynamicTorque 1 u_f p_f c R 0 = -twoDiskFineRadius := by
    rw [diskHydrodynamicTorque_stokesletSum zero_lt_one c R 0 zero_lt_one _ _ hne_f0,
      hfilt_f0, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Fin.sum_univ_four]
    have h0 : inner ℝ (beta₁ 0) (planarPerp (Yf 0 0 - c 0)) = twoDiskFineRadius := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [Yf, c]
      simp [beta₁, RCLike.inner_apply, PiLp.sub_apply, twoDiskFineSources_apply,
        twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
    have h123 : inner ℝ (beta₁ 1) (planarPerp (Yf 0 1 - c 0)) = 0 ∧
        inner ℝ (beta₁ 2) (planarPerp (Yf 0 2 - c 0)) = 0 ∧
        inner ℝ (beta₁ 3) (planarPerp (Yf 0 3 - c 0)) = 0 := by simp [beta₁]
    rw [h0, h123.1, h123.2.1, h123.2.2, add_zero, add_zero, add_zero]
  have hTf1 : diskHydrodynamicTorque 1 u_f p_f c R 1 = -twoDiskFineRadius := by
    rw [diskHydrodynamicTorque_stokesletSum zero_lt_one c R 1 zero_lt_one _ _ hne_f1,
      hfilt_f1, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Sum.elim_inr, Fin.sum_univ_four]
    have h0 : inner ℝ (beta₂ 0) (planarPerp (Yf 1 0 - c 1)) = 0 := by simp [beta₂]
    have h1 : inner ℝ (beta₂ 1) (planarPerp (Yf 1 1 - c 1)) = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [Yf, c]
      simp [beta₂, RCLike.inner_apply, PiLp.sub_apply, twoDiskFineSources_apply,
        twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
    have h2 : inner ℝ (beta₂ 2) (planarPerp (Yf 1 2 - c 1)) = twoDiskFineRadius := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      dsimp only [Yf, c]
      simp [beta₂, RCLike.inner_apply, PiLp.sub_apply, twoDiskFineSources_apply,
        twoDiskFineNodes_apply, twoDiskMfsCenters_apply]
    have h3 : inner ℝ (beta₂ 3) (planarPerp (Yf 1 3 - c 1)) = 0 := by simp [beta₂]
    rw [h0, h1, h2, h3, zero_add, zero_add, add_zero]
  obtain ⟨_, hlt_half, hrf_pos, _⟩ := exp_neg_500_bounds
  have hT0_ne : diskHydrodynamicTorque 1 u_c p_c c R 0 ≠
      diskHydrodynamicTorque 1 u_f p_f c R 0 := by
    rw [hTc0, hTf0, twoDiskFineRadius_def]; linarith
  have hT1_ne : diskHydrodynamicTorque 1 u_c p_c c R 1 ≠
      diskHydrodynamicTorque 1 u_f p_f c R 1 := by
    rw [hTc1, hTf1]; linarith
  exact ⟨hsol_c, hsol_f, hfar, htot_eq, hFtot_eq, hF0_ne, hF1_ne, hT0_ne, hT1_ne⟩

/-- **Erratum witness for `\eqref{two_force}`, `\eqref{force_ext}` (`main.tex:1907--1920`), and
Algorithm 2 (`main.tex:2045--2046`).**
On the concrete two-disk discretization ($N_c = 2, N_f = 4$):
1. The raw un-transposed `rigidBodyMatrix` blocks have row/column dimensions `4 ≠ 3` and `8 ≠ 3`,
   so only the transposed `3 × 2N_c` and `3 × 2N_f` matrices match `\eqref{force_syst}` and
   `E_{ft} ∈ ℝ^{6 × 4N_c}`;
2. For `tol_f ≤ 0`, `resEftMatrixNoSign *ᵥ (0 ⊕ᵥ testCoarseForceStrengths)` disagrees strictly
   with `resEftMatrix *ᵥ (0 ⊕ᵥ testCoarseForceStrengths)` because the `(0, 1)`-force component of
   `resEftMatrix *ᵥ (0 ⊕ᵥ testCoarseForceStrengths)` is strictly positive. -/
theorem resEftMatrix_shape_and_sign_erratum {tol_f : ℝ} (htol_f : tol_f ≤ 0) :
    let Xf₁ := twoDiskFineNodes 0
    let Xf₂ := twoDiskFineNodes 1
    let Yf₁ := twoDiskFineSources 0
    let Yf₂ := twoDiskFineSources 1
    let Y₁ := twoDiskMfsSources 0
    let Y₂ := twoDiskMfsSources 1
    let c₁ := twoDiskMfsCenters 0
    let c₂ := twoDiskMfsCenters 1
    let lam := Sum.elim (0 : Fin 2 × Fin 2 → ℝ) testCoarseForceStrengths
    Fintype.card (Fin 2 × Fin 2) ≠ Fintype.card (Fin 3) ∧
      Fintype.card (Fin 4 × Fin 2) ≠ Fintype.card (Fin 3) ∧
      resEftMatrix 1 Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f *ᵥ lam ≠ 0 ∧
      resEftMatrixNoSign 1 Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f *ᵥ lam ≠
        resEftMatrix 1 Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f *ᵥ lam := by
  intro Xf₁ Xf₂ Yf₁ Yf₂ Y₁ Y₂ c₁ c₂ lam
  have hpos := resEftMatrix_testCoarse_pos_one htol_f
  have hnz : resEftMatrix 1 Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f *ᵥ lam ≠ 0 := fun h0 ↦ by
    have hpt := congrFun h0 (Sum.inl 1)
    simp only [Pi.zero_apply] at hpt
    linarith
  have hne : resEftMatrixNoSign 1 Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f *ᵥ lam ≠
      resEftMatrix 1 Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ Y₁ Y₂ tol_f *ᵥ lam := by
    rw [resEftMatrixNoSign_eq_neg, Matrix.neg_mulVec]
    intro heq
    have hpt := congrFun heq (Sum.inl 1)
    simp only [Pi.neg_apply] at hpt
    linarith
  exact ⟨by decide, by decide, hnz, hne⟩

/-- **Erratum witness for Algorithm 2 (`main.tex:2045--2046`, `arXiv:2606.11273v1`).**
On the concrete two-disk discretization (`tol ≤ 0`, `tol_f ≤ 0`), reconstructing the fine pair
strengths in `resPeanutPostprocess` with the literal positive sign `beta_pos := F⁺ *ᵥ rhs_Q` from
Algorithm 2 (`main.tex:2045--2046`, omitting the leading minus sign in `\eqref{bfm}`) violates the
pair BVP RHS (`F *ᵥ beta_pos ≠ -rhs_Q`), disagrees strictly with the corrected `out.betaPairs 0 1`,
and doubles the cross-body boundary residual at `X 0` to
`2 • sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol (mu 1)) ≠ 0`. -/
theorem resPeanutAlg2PosBeta_sign_erratum {tol tol_f : ℝ} (htol : tol ≤ 0) (htol_f : tol_f ≤ 0) :
    let c := twoDiskMfsCenters
    let X := twoDiskMfsNodes
    let Y := twoDiskMfsSources
    let Xf₁ := twoDiskFineNodes 0
    let Xf₂ := twoDiskFineNodes 1
    let Yf₁ := twoDiskFineSources 0
    let Yf₂ := twoDiskFineSources 1
    let z := twoDiskPeanutNodes
    let F := resFMatrix 1 Xf₁ Xf₂ Yf₁ Yf₂
    let mu : Fin 2 → Fin 3 × Fin 2 → ℝ :=
      fun i ↦ if i = 0 then 0 else mfsBlockMatrix 1 (X 1) (Y 1) *ᵥ testCoarseForceStrengths
    let A_pair : Fin 2 → Fin 2 →
        Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ :=
      fun _ _ ↦ resAMatrix 1 z Xf₁ Xf₂ Yf₁ Yf₂ (Y 0) (Y 1) tol tol_f
    let Xf_pair : Fin 2 → Fin 2 →
        (Fin 4 → EuclideanSpace ℝ (Fin 2)) × (Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ ↦ (Xf₁, Xf₂)
    let Yf_pair : Fin 2 → Fin 2 →
        (Fin 4 → EuclideanSpace ℝ (Fin 2)) × (Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ ↦ (Yf₁, Yf₂)
    let out := resPeanutPostprocess 1 X Y c tol tol_f {(0, 1)} Xf_pair Yf_pair A_pair mu
    let rhs_Q := Sum.elim (resQMatrix 1 Xf₁ (Y 1) *ᵥ out.lamBar 1)
      (resQMatrix 1 Xf₂ (Y 0) *ᵥ out.lamBar 0)
    let beta_pos := F.truncSvdPinv tol_f *ᵥ rhs_Q
    F *ᵥ beta_pos ≠ -rhs_Q ∧
      beta_pos ≠ out.betaPairs 0 1 ∧
      sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol (mu 1)) +
          sampleNodalVel (X 0) (mfsResPairCorrVel 1 Yf₁ Yf₂ beta_pos) =
        (2 : ℝ) • sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol (mu 1)) ∧
      sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol (mu 1)) +
          sampleNodalVel (X 0) (mfsResPairCorrVel 1 Yf₁ Yf₂ beta_pos) ≠ 0 := by
  intro c X Y Xf₁ Xf₂ Yf₁ Yf₂ z F mu A_pair Xf_pair Yf_pair out rhs_Q beta_pos
  have hunitF : IsUnit F := isUnit_resFMatrix_witness
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).mp hunitF
  have hpinvF : F.truncSvdPinv tol_f = F⁻¹ := by
    rw [Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol_f, hunitF.pinv_eq_inv]
  have hlam₀ : out.lamBar 0 = 0 := by
    change (mfsBlockMatrix 1 (X 0) (Y 0)).truncSvdPinv tol *ᵥ mu 0 = 0
    simp [mu]
  have hlam₁ : out.lamBar 1 = testCoarseForceStrengths := by
    change (mfsBlockMatrix 1 (X 1) (Y 1)).truncSvdPinv tol *ᵥ mu 1 = testCoarseForceStrengths
    simpa [mu] using truncSvdPinv_coarse_mulVec_cancel 1 htol testCoarseForceStrengths
  have hF_beta : F *ᵥ beta_pos = rhs_Q := by
    dsimp [beta_pos]
    rw [hpinvF, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mulVec]
  have hrhs_ne : rhs_Q (Sum.inl (0, 1)) ≠ 0 := by
    have hlt := cross_rhs_bounds.2 0
    intro h0
    have hq0 : (resQMatrix 1 Xf₁ (Y 1) *ᵥ testCoarseForceStrengths) (0, 1) = 0 := by
      simpa [rhs_Q, hlam₁] using h0
    rw [hq0, mul_zero] at hlt
    linarith
  have hF_ne_neg : F *ᵥ beta_pos ≠ -rhs_Q := by
    rw [hF_beta]
    intro heq
    have hpt := congrFun heq (Sum.inl (0, 1))
    simp only [Pi.neg_apply] at hpt
    exact hrhs_ne (by linarith)
  have hbeta_ne : beta_pos ≠ out.betaPairs 0 1 := by
    have hout_eq : out.betaPairs 0 1 = -beta_pos := rfl
    rw [hout_eq]
    intro heq
    have hb0 : beta_pos = 0 := by
      ext q
      have hpt := congrFun heq q
      simp only [Pi.neg_apply] at hpt
      change beta_pos q = 0
      linarith
    have hq0 : rhs_Q = 0 := by rw [← hF_beta, hb0, Matrix.mulVec_zero]
    exact hrhs_ne (congrFun hq0 (Sum.inl (0, 1)))
  have h_bad : F *ᵥ beta_pos =
      -(Matrix.fromBlocks 0 (resQMatrix 1 Xf₁ (Y 1)) (resQMatrix 1 Xf₂ (Y 0)) 0 *ᵥ
        (-(Matrix.fromBlocks ((mfsBlockMatrix 1 (X 0) (Y 0)).truncSvdPinv tol) 0 0
          ((mfsBlockMatrix 1 (X 1) (Y 1)).truncSvdPinv tol) *ᵥ Sum.elim (mu 0) (mu 1)))) := by
    rw [hF_beta, Matrix.mulVec_neg, neg_neg, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, zero_add, add_zero]
    rfl
  have hdouble := two_body_colloc_offDiag_doubled_if_neg_pinv 1 X Y tol Xf₁ Xf₂ Yf₁ Yf₂
    (fun m ↦ twoDiskFineNodes_notMem_coarse (by decide) m)
    (fun m ↦ twoDiskFineNodes_notMem_coarse (by decide) m)
    (twoDiskFineNodes_castSucc 0) (mu 0) (mu 1) beta_pos h_bad
  have hpt_lt : (4 * Real.pi) *
      (sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol (mu 1))) (0, 1) < -1 := by
    rw [sampleNodalVel_apply,
      mfsOneBodyResOp_apply_of_notMem _ _ _ _ _ (twoDiskMfsNodes_disjoint (by decide) 0),
      mfsOneBodyResExtOp_apply]
    have hvel : stokesletSumVel 1 (Y 1)
        (nodalVecEquiv.symm ((mfsBlockMatrix 1 (X 1) (Y 1)).truncSvdPinv tol *ᵥ mu 1))
        (X 0 0) 1 =
        (resQMatrix 1 (twoDiskFineNodes 0) (twoDiskMfsSources 1) *ᵥ
          testCoarseForceStrengths) (0, 1) := by
      have hlam₁' : (mfsBlockMatrix 1 (X 1) (Y 1)).truncSvdPinv tol *ᵥ mu 1 =
          testCoarseForceStrengths := hlam₁
      rw [hlam₁', resQMatrix_def, mfsBlockMatrix_mulVec]
      change stokesletSumVel 1 (twoDiskMfsSources 1)
          (nodalVecEquiv.symm testCoarseForceStrengths) (twoDiskMfsNodes 0 0) 1 =
        stokesletSumVel 1 (twoDiskMfsSources 1)
          (nodalVecEquiv.symm testCoarseForceStrengths) (twoDiskFineNodes 0 0) 1
      rw [twoDiskFineNodes_castSucc 0 0]
      rfl
    rw [hvel]
    exact cross_rhs_bounds.2 0
  have hne : sampleNodalVel (X 0) (mfsOneBodyResOp 1 (X 1) (Y 1) tol (mu 1)) ≠ 0 := by
    intro h0
    have hcomp := congrFun h0 (0, 1)
    simp only [Pi.zero_apply] at hcomp
    rw [hcomp, mul_zero] at hpt_lt
    linarith
  refine ⟨hF_ne_neg, hbeta_ne, hdouble, ?_⟩
  rw [hdouble]
  exact smul_ne_zero (by norm_num) hne

/-- **Erratum witness for Section 4.4 (`main.tex:2416`).**
In Section 4.4, the printed expression for $F^{(1\text{-}2)} \in \mathbb{R}^{4M_f \times 4N_f}$
writes the coarse rigid-body matrix $B$ (`2M_c × 3`) instead of the fine counterpart $\mathcal{B}$
(`2M_f × 3`) from `main.tex:2379`. On the concrete two-disk discretization ($M_c = 3$, $M_f = 4$,
$N_f = 4$), `4M_c = 12 ≠ 16 = 4M_f`, whereas the well-typed `mobFMatrix` uses the fine matrices
$\mathcal{B}_i = \mathrm{rigidBodyMatrix}(\mathcal{X}_{f, i}, c_i)$, is invertible (`IsUnit`), acts
nontrivially on nonzero fine vectors, and obeys `mobFMatrix_mulVec`. -/
theorem mobFMatrix_coarse_vs_fine_erratum :
    let Xf₁ := twoDiskFineNodes 0
    let Xf₂ := twoDiskFineNodes 1
    let Yf₁ := twoDiskFineSources 0
    let Yf₂ := twoDiskFineSources 1
    let c₁ := twoDiskMfsCenters 0
    let c₂ := twoDiskMfsCenters 1
    let Fm := mobFMatrix 1 Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂
    let beta0 : (Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) → ℝ :=
      Sum.elim (fun ma ↦ if ma = (0, 0) then 1 else 0) 0
    Fintype.card ((Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 2)) ≠
        Fintype.card ((Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2)) ∧
      IsUnit Fm ∧
      Fm *ᵥ beta0 ≠ 0 ∧
      Fm *ᵥ beta0 = Sum.elim
        (sampleNodalVel Xf₁ (mfsPairCorrVel 1 Yf₁ c₁ Yf₂ c₂ beta0) +
          rigidBodyMatrix Xf₁ c₁ *ᵥ ((rigidBodyMatrix Yf₁ c₁)ᵀ *ᵥ (beta0 ∘ Sum.inl)))
        (sampleNodalVel Xf₂ (mfsPairCorrVel 1 Yf₁ c₁ Yf₂ c₂ beta0) +
          rigidBodyMatrix Xf₂ c₂ *ᵥ ((rigidBodyMatrix Yf₂ c₂)ᵀ *ᵥ (beta0 ∘ Sum.inr))) := by
  intro Xf₁ Xf₂ Yf₁ Yf₂ c₁ c₂ Fm beta0
  have hunit : IsUnit Fm := isUnit_mobFMatrix_witness
  have hinj : Function.Injective Fm.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hbeta_ne : beta0 ≠ 0 := by
    intro h0
    have hpt := congrFun h0 (Sum.inl (0, 0))
    simp [beta0] at hpt
  have hnz : Fm *ᵥ beta0 ≠ 0 := fun h0 ↦ hbeta_ne (hinj (by rw [h0, Matrix.mulVec_zero]))
  exact ⟨by decide, hunit, hnz, mobFMatrix_mulVec 1 Xf₁ Xf₂ Yf₁ c₁ Yf₂ c₂ beta0⟩


/-- **Concrete non-degenerate two-disk resistance MFS witness.**
On the two unit disks centered at `c 0 = (0, 0)` and `c 1 = (3, 0)` (`R = 1`, `μ = 1`) with
coarse discretization `X = twoDiskMfsNodes` ($M_c = 3$), `Y = twoDiskMfsSources` ($N_c = 2$), fine
discretization `Xf = twoDiskFineNodes` ($M_f = 4$), `Yf = twoDiskFineSources` ($N_f = 4$), and
peanut surface `z = twoDiskPeanutNodes`, for any `tol ≤ 0`, `tol_c ≤ 0`, `tol_f ≤ 0`, and
boundary data `mu, g : Fin 2 → Fin 3 × Fin 2 → ℝ`:
1. Both coarse self-blocks `mfsBlockMatrix 1 (X i) (Y i)` have injective `.mulVec` and recover
   arbitrary coarse strengths under `truncSvdPinv tol`;
2. `IsUnit (resFMatrix 1 (Xf 0) (Xf 1) (Yf 0) (Yf 1))`, yielding explicit linear bidirectional
   fine solvers `(beta₁₂, beta₂₁)` satisfying the fine pair BVPs;
3. `mfsOneBodyResOp` satisfies `IsReproducingOneBody X`, yields
   `oneBodyCollocMatrix = resOneBodyPrecMatrix 1 X Y tol`, and matches `resOneBodyMatvec`;
4. `twoBodyCollocMatrix` equals `1` on `contacts = {1}, {0}`, so `twoBodyFlow` at `g` matches
   `sampleNodalVel (X k) (twoBodyFlow ...) = g k` identically on both disks;
5. `resAMatrix` is strictly nonzero and `A_pair 0 1 *ᵥ Sum.elim (out.lamBar 0) (out.lamBar 1)`
   solves `peanut_res_leastSquares` on `resCMatrix`;
6. Algorithm 3 `resPeanutMatvec` equals `mu` identically;
7. Algorithm 2 `out := resPeanutPostprocess ... mu` recovers forces and torques equal to minus the
   outward-normal hydrodynamic forces and torques of the uncompressed two-body MFS flow `(u_full,
   p_full)` via exact 2D Stokes Gauss's law;
8. Every velocity field (`mfsOneBodyResOp`, `mfsResPairCorrVel`, `mfsPeanutCoarseVel`,
   `twoBodyFlow`) solves `IsHomogeneousStokesOn (fluidDomain c R) 1`;
9. The two rolling unit circles of `twoDiskMfsCenters` are strictly disjoint at surface gap `1`. -/
theorem twoDiskResistanceMfsWitness {tol tol_c tol_f : ℝ} (htol : tol ≤ 0)
    (htol_c : tol_c ≤ 0) (htol_f : tol_f ≤ 0) (mu g : Fin 2 → Fin 3 × Fin 2 → ℝ) :
    let c := twoDiskMfsCenters
    let R : Fin 2 → ℝ := fun _ ↦ 1
    let X := twoDiskMfsNodes
    let Y := twoDiskMfsSources
    let Xf := twoDiskFineNodes
    let Yf := twoDiskFineSources
    let z := twoDiskPeanutNodes
    let contacts : Fin 2 → Finset (Fin 2) := fun i ↦ if i = 0 then {1} else {0}
    let F := resFMatrix 1 (Xf 0) (Xf 1) (Yf 0) (Yf 1)
    let phi : Fin 2 → (Fin 3 × Fin 2 → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ mfsOneBodyResOp 1 (X i) (Y i) tol
    let beta₁₂ : (Fin 3 × Fin 2 → ℝ) →ₗ[ℝ] ((Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) → ℝ) :=
      F⁻¹.mulVecLin.comp
        ({ toFun := fun mu₀ ↦ pairResFineRhs (phi 0) (Xf 1) mu₀
           map_add' := fun a₁ a₂ ↦ by
             ext (q | q)
             · change (0 : ℝ) = 0 + 0; ring
             · change -sampleNodalVel (Xf 1) (phi 0 (a₁ + a₂)) q =
                 -sampleNodalVel (Xf 1) (phi 0 a₁) q + -sampleNodalVel (Xf 1) (phi 0 a₂) q
               rw [map_add, sampleNodalVel_add, Pi.add_apply]; ring
           map_smul' := fun r a₀ ↦ by
             rw [RingHom.id_apply]
             ext (q | q)
             · change (0 : ℝ) = r * 0; ring
             · change -sampleNodalVel (Xf 1) (phi 0 (r • a₀)) q =
                 r * (-sampleNodalVel (Xf 1) (phi 0 a₀) q)
               rw [map_smul, sampleNodalVel_smul, Pi.smul_apply, smul_eq_mul]; ring } :
          (Fin 3 × Fin 2 → ℝ) →ₗ[ℝ] ((Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) → ℝ))
    let beta₂₁ : (Fin 3 × Fin 2 → ℝ) →ₗ[ℝ] ((Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) → ℝ) :=
      F⁻¹.mulVecLin.comp
        ({ toFun := fun mu₁ ↦ pairResFineRhs₂₁ (phi 1) (Xf 0) mu₁
           map_add' := fun a₁ a₂ ↦ by
             ext (q | q)
             · change -sampleNodalVel (Xf 0) (phi 1 (a₁ + a₂)) q =
                 -sampleNodalVel (Xf 0) (phi 1 a₁) q + -sampleNodalVel (Xf 0) (phi 1 a₂) q
               rw [map_add, sampleNodalVel_add, Pi.add_apply]; ring
             · change (0 : ℝ) = 0 + 0; ring
           map_smul' := fun r a₁ ↦ by
             rw [RingHom.id_apply]
             ext (q | q)
             · change -sampleNodalVel (Xf 0) (phi 1 (r • a₁)) q =
                 r * (-sampleNodalVel (Xf 0) (phi 1 a₁) q)
               rw [map_smul, sampleNodalVel_smul, Pi.smul_apply, smul_eq_mul]; ring
             · change (0 : ℝ) = r * 0; ring } :
          (Fin 3 × Fin 2 → ℝ) →ₗ[ℝ] ((Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) → ℝ))
    let eta : Fin 2 → Fin 2 → (Fin 3 × Fin 2 → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun a b ↦
        if a = 0 ∧ b = 1 then mfsResPairCorrOp 1 (Yf 0) (Yf 1) beta₁₂
        else if a = 1 ∧ b = 0 then mfsResPairCorrOp 1 (Yf 0) (Yf 1) beta₂₁
        else 0
    let A_pair : Fin 2 → Fin 2 →
        Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ :=
      fun _ _ ↦ resAMatrix 1 z (Xf 0) (Xf 1) (Yf 0) (Yf 1) (Y 0) (Y 1) tol_c tol_f
    let Xf_pair : Fin 2 → Fin 2 →
        (Fin 4 → EuclideanSpace ℝ (Fin 2)) × (Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ ↦ (Xf 0, Xf 1)
    let Yf_pair : Fin 2 → Fin 2 →
        (Fin 4 → EuclideanSpace ℝ (Fin 2)) × (Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ ↦ (Yf 0, Yf 1)
    let out := resPeanutPostprocess 1 X Y c tol tol_f {(0, 1)} Xf_pair Yf_pair A_pair mu
    let beta := out.betaPairs 0 1
    let C_res := resCMatrix 1 z (Y 0) (Y 1)
    let b_res := WithLp.toLp 2 (sampleNodalVel z (mfsResPairCorrVel 1 (Yf 0) (Yf 1) beta))
    let lamTilde_res := A_pair 0 1 *ᵥ Sum.elim (out.lamBar 0) (out.lamBar 1)
    let u_full : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      (∑ k : Fin 2, stokesletSumVel 1 (Y k) (nodalVecEquiv.symm (out.lamBar k)) x) +
        stokesletSumVel 1 (Yf 0) (nodalVecEquiv.symm (beta ∘ Sum.inl)) x +
        stokesletSumVel 1 (Yf 1) (nodalVecEquiv.symm (beta ∘ Sum.inr)) x
    let p_full : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (∑ k : Fin 2, stokesletSumPress (Y k) (nodalVecEquiv.symm (out.lamBar k)) x) +
        stokesletSumPress (Yf 0) (nodalVecEquiv.symm (beta ∘ Sum.inl)) x +
        stokesletSumPress (Yf 1) (nodalVecEquiv.symm (beta ∘ Sum.inr)) x
    (∀ i : Fin 2, Function.Injective (mfsBlockMatrix 1 (X i) (Y i)).mulVec ∧
        ∀ lam : Fin 2 × Fin 2 → ℝ,
          (mfsBlockMatrix 1 (X i) (Y i)).truncSvdPinv tol *ᵥ
            (mfsBlockMatrix 1 (X i) (Y i) *ᵥ lam) = lam) ∧
      IsUnit F ∧
      IsReproducingOneBody X phi ∧
      oneBodyCollocMatrix X phi = resOneBodyPrecMatrix 1 X Y tol ∧
      stackBodyVecs (resOneBodyMatvec 1 X Y tol mu) =
        resOneBodyPrecMatrix 1 X Y tol *ᵥ stackBodyVecs mu ∧
      twoBodyCollocMatrix X contacts phi eta = 1 ∧
      (∀ k : Fin 2, sampleNodalVel (X k) (twoBodyFlow contacts phi eta g) = g k) ∧
      resAMatrix 1 z (Xf 0) (Xf 1) (Yf 0) (Yf 1) (Y 0) (Y 1) tol_c tol_f ≠ 0 ∧
      ((C_res.truncSvdTol tol_c).IsLeastSquaresSol b_res (WithLp.toLp 2 lamTilde_res) ∧
        C_res.IsLeastSquaresSol b_res (WithLp.toLp 2 lamTilde_res)) ∧
      resPeanutMatvec 1 X Y tol {(0, 1)} A_pair mu = mu ∧
      (out.betaPairs 0 1 = -(F⁻¹ *ᵥ
        Sum.elim (resQMatrix 1 (Xf 0) (Y 1) *ᵥ out.lamBar 1)
          (resQMatrix 1 (Xf 1) (Y 0) *ᵥ out.lamBar 0))) ∧
      (∀ i : Fin 2,
        out.forces i = -(diskHydrodynamicForce 1 u_full p_full c R i) ∧
        out.torques i = -(diskHydrodynamicTorque 1 u_full p_full c R i)) ∧
      IsHomogeneousStokesOn (fluidDomain c R) 1
        (mfsPeanutCoarseVel 1 Y {(0, 1)} out.lamBar
          (fun i k ↦ A_pair i k *ᵥ Sum.elim (out.lamBar i) (out.lamBar k)))
        (mfsPeanutCoarsePress Y {(0, 1)} out.lamBar
          (fun i k ↦ A_pair i k *ᵥ Sum.elim (out.lamBar i) (out.lamBar k))) ∧
      IsHomogeneousStokesOn (fluidDomain c R) 1
        (twoBodyFlow contacts phi eta g)
        (fun x ↦
          ∑ i : Fin 2, (mfsOneBodyResExtPress 1 (X i) (Y i) tol (g i) x +
            ∑ k ∈ contacts i,
              if i = 0 ∧ k = 1 then mfsResPairCorrPress (Yf 0) (Yf 1) (beta₁₂ (g 0)) x
              else if i = 1 ∧ k = 0 then mfsResPairCorrPress (Yf 0) (Yf 1) (beta₂₁ (g 1)) x
              else 0)) ∧
      (‖c 0 - c 1‖ - 2 = 1 ∧
        Disjoint (closedBall (peanutRollingCenterPos 1 (c 0) (c 1)) 1)
          (closedBall (peanutRollingCenterNeg 1 (c 0) (c 1)) 1)) := by
  intro c R X Y Xf Yf z contacts F phi beta₁₂ beta₂₁ eta A_pair Xf_pair Yf_pair out beta
    C_res b_res lamTilde_res u_full p_full
  have hunitF : IsUnit F := isUnit_resFMatrix_witness
  have hdetF : IsUnit F.det := (Matrix.isUnit_iff_isUnit_det _).mp hunitF
  have hsolve₁₂ : ∀ mu₀ : Fin 3 × Fin 2 → ℝ,
      F *ᵥ beta₁₂ mu₀ = pairResFineRhs (phi 0) (Xf 1) mu₀ := fun mu₀ ↦ by
    change F *ᵥ (F⁻¹ *ᵥ pairResFineRhs (phi 0) (Xf 1) mu₀) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mulVec]
  have hsolve₂₁ : ∀ mu₁ : Fin 3 × Fin 2 → ℝ,
      F *ᵥ beta₂₁ mu₁ = pairResFineRhs₂₁ (phi 1) (Xf 0) mu₁ := fun mu₁ ↦ by
    change F *ᵥ (F⁻¹ *ᵥ pairResFineRhs₂₁ (phi 1) (Xf 0) mu₁) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mulVec]
  have hc0 : contacts 0 = {1} := by simp [contacts]
  have hc1 : contacts 1 = {0} := by simp [contacts]
  have htwo_colloc : twoBodyCollocMatrix X contacts phi eta = 1 :=
    twoBodyCollocMatrix_mfs_fin_two_eq_one 1 (fun i ↦ (twoDiskMfsNodes_geom i).1)
      Y tol contacts (Xf 0) (Xf 1) (Yf 0) (Yf 1) beta₁₂ beta₂₁ hc0 hc1
      ⟨Fin.castSucc, twoDiskFineNodes_castSucc 0⟩
      ⟨Fin.castSucc, twoDiskFineNodes_castSucc 1⟩
      hsolve₁₂ hsolve₂₁
  have htwo_bc : ∀ k : Fin 2, sampleNodalVel (X k) (twoBodyFlow contacts phi eta g) = g k := by
    intro k
    have hmul : twoBodyCollocMatrix X contacts phi eta *ᵥ stackBodyVecs g = stackBodyVecs g := by
      rw [htwo_colloc, Matrix.one_mulVec]
    exact ((twoBodyCollocMatrix_mulVec_eq_stackBodyVecs_iff X contacts phi eta g g).mp hmul) k
  have hA_res_ne : resAMatrix 1 z (Xf 0) (Xf 1) (Yf 0) (Yf 1) (Y 0) (Y 1) tol_c tol_f ≠ 0 :=
    fun h0 ↦ resAMatrix_witness_ne_zero htol_c htol_f (by rw [h0, Matrix.zero_mulVec])
  have hls_res := peanut_res_leastSquares 1 z (Xf 0) (Xf 1) (Yf 0) (Yf 1) (Y 0) (Y 1)
    tol_c tol_f (out.lamBar 0) (out.lamBar 1)
  have hbeta_eq : out.betaPairs 0 1 = -(F⁻¹ *ᵥ
      Sum.elim (resQMatrix 1 (Xf 0) (Y 1) *ᵥ out.lamBar 1)
        (resQMatrix 1 (Xf 1) (Y 0) *ᵥ out.lamBar 0)) := by
    have hout_beta : out.betaPairs 0 1 = -(F.truncSvdPinv tol_f *ᵥ
        Sum.elim (resQMatrix 1 (Xf 0) (Y 1) *ᵥ out.lamBar 1)
          (resQMatrix 1 (Xf 1) (Y 0) *ᵥ out.lamBar 0)) := rfl
    rw [hout_beta, Matrix.truncSvdPinv_eq_pinv_of_nonpos _ htol_f, hunitF.pinv_eq_inv]
  have hpost := resPeanutPostprocess_fin_two_forces_eq 1 X Y c tol tol_f Xf_pair Yf_pair A_pair mu
  dsimp only at hpost
  have hgauss0 := resBodyForceTorque_eq_neg_hydrodynamic (P := 2) zero_lt_one c R 0 zero_lt_one Y
    ({1} : Finset (Fin 2)) (fun _ ↦ Yf 0) (Yf 1)
    (twoDiskMfsSources_geom 0).2.1
    (fun k hk j ↦ (twoDiskMfsSources_geom k).2.2 (by exact Ne.symm hk) j)
    (fun _ _ j ↦ (twoDiskFineSources_geom 0).2.1 j)
    (fun j ↦ (twoDiskFineSources_geom 1).2.2 (by decide) j)
    out.lamBar (fun _ ↦ beta ∘ Sum.inl) (beta ∘ Sum.inr)
  have hgauss1 := resBodyForceTorque_eq_neg_hydrodynamic (P := 2) zero_lt_one c R 1 zero_lt_one Y
    ({0} : Finset (Fin 2)) (fun _ ↦ Yf 1) (Yf 0)
    (twoDiskMfsSources_geom 1).2.1
    (fun k hk j ↦ (twoDiskMfsSources_geom k).2.2 (by exact Ne.symm hk) j)
    (fun _ _ j ↦ (twoDiskFineSources_geom 1).2.1 j)
    (fun j ↦ (twoDiskFineSources_geom 0).2.2 (by decide) j)
    out.lamBar (fun _ ↦ beta ∘ Sum.inr) (beta ∘ Sum.inl)
  dsimp only at hgauss0 hgauss1
  have hu0_eq : (fun x ↦
      (∑ k : Fin 2, stokesletSumVel 1 (Y k) (nodalVecEquiv.symm (out.lamBar k)) x) +
        (∑ _k ∈ ({1} : Finset (Fin 2)),
          stokesletSumVel 1 (Yf 0) (nodalVecEquiv.symm (beta ∘ Sum.inl)) x) +
        stokesletSumVel 1 (Yf 1) (nodalVecEquiv.symm (beta ∘ Sum.inr)) x) = u_full := by
    ext x a; simp [u_full]
  have hp0_eq : (fun x ↦
      (∑ k : Fin 2, stokesletSumPress (Y k) (nodalVecEquiv.symm (out.lamBar k)) x) +
        (∑ _k ∈ ({1} : Finset (Fin 2)),
          stokesletSumPress (Yf 0) (nodalVecEquiv.symm (beta ∘ Sum.inl)) x) +
        stokesletSumPress (Yf 1) (nodalVecEquiv.symm (beta ∘ Sum.inr)) x) = p_full := by
    ext x; simp [p_full]
  have hu1_eq : (fun x ↦
      (∑ k : Fin 2, stokesletSumVel 1 (Y k) (nodalVecEquiv.symm (out.lamBar k)) x) +
        (∑ _k ∈ ({0} : Finset (Fin 2)),
          stokesletSumVel 1 (Yf 1) (nodalVecEquiv.symm (beta ∘ Sum.inr)) x) +
        stokesletSumVel 1 (Yf 0) (nodalVecEquiv.symm (beta ∘ Sum.inl)) x) = u_full := by
    ext x a; simp only [Finset.sum_singleton, PiLp.add_apply, u_full]; ring
  have hp1_eq : (fun x ↦
      (∑ k : Fin 2, stokesletSumPress (Y k) (nodalVecEquiv.symm (out.lamBar k)) x) +
        (∑ _k ∈ ({0} : Finset (Fin 2)),
          stokesletSumPress (Yf 1) (nodalVecEquiv.symm (beta ∘ Sum.inr)) x) +
        stokesletSumPress (Yf 0) (nodalVecEquiv.symm (beta ∘ Sum.inl)) x) = p_full := by
    ext x; simp only [Finset.sum_singleton, p_full]; ring
  rw [hu0_eq, hp0_eq] at hgauss0
  rw [hu1_eq, hp1_eq] at hgauss1
  have hforces_torques : ∀ i : Fin 2,
      out.forces i = -(diskHydrodynamicForce 1 u_full p_full c R i) ∧
        out.torques i = -(diskHydrodynamicTorque 1 u_full p_full c R i) := by
    have hpost' :
        out.forces 0 =
            WithLp.toLp 2 ![
              resBodyForceTorqueFromSources (Y 0) (c 0) {1} (fun _ ↦ Yf 0)
                (out.lamBar 0) (fun _ ↦ beta ∘ Sum.inl) 0,
              resBodyForceTorqueFromSources (Y 0) (c 0) {1} (fun _ ↦ Yf 0)
                (out.lamBar 0) (fun _ ↦ beta ∘ Sum.inl) 1] ∧
          out.torques 0 =
            resBodyForceTorqueFromSources (Y 0) (c 0) {1} (fun _ ↦ Yf 0)
              (out.lamBar 0) (fun _ ↦ beta ∘ Sum.inl) 2 ∧
          out.forces 1 =
            WithLp.toLp 2 ![
              resBodyForceTorqueFromSources (Y 1) (c 1) {0} (fun _ ↦ Yf 1)
                (out.lamBar 1) (fun _ ↦ beta ∘ Sum.inr) 0,
              resBodyForceTorqueFromSources (Y 1) (c 1) {0} (fun _ ↦ Yf 1)
                (out.lamBar 1) (fun _ ↦ beta ∘ Sum.inr) 1] ∧
          out.torques 1 =
            resBodyForceTorqueFromSources (Y 1) (c 1) {0} (fun _ ↦ Yf 1)
              (out.lamBar 1) (fun _ ↦ beta ∘ Sum.inr) 2 := hpost
    intro i
    fin_cases i
    · change out.forces 0 = -(diskHydrodynamicForce 1 u_full p_full c R 0) ∧
        out.torques 0 = -(diskHydrodynamicTorque 1 u_full p_full c R 0)
      constructor
      · rw [hpost'.1, hgauss0]
        ext a; fin_cases a <;> simp
      · rw [hpost'.2.1, hgauss0]
        simp
    · change out.forces 1 = -(diskHydrodynamicForce 1 u_full p_full c R 1) ∧
        out.torques 1 = -(diskHydrodynamicTorque 1 u_full p_full c R 1)
      constructor
      · rw [hpost'.2.2.1, hgauss1]
        ext a; fin_cases a <;> simp
      · rw [hpost'.2.2.2, hgauss1]
        simp
  have hY_mem : ∀ i j : Fin 2, Y i j ∈ particleClosureUnion c R := fun i j ↦ by
    rw [mem_particleClosureUnion]
    exact ⟨i, Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (twoDiskMfsSources_geom i).2.1 j |>.le)⟩
  have hX_mem : ∀ i (m : Fin 3), X i m ∈ particleClosureUnion c R := fun i m ↦ by
    rw [mem_particleClosureUnion]
    exact ⟨i, Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (twoDiskMfsNodes_geom i).2.1 m |>.le)⟩
  have hYf_mem : ∀ i (q : Fin 4), Yf i q ∈ particleClosureUnion c R := fun i q ↦ by
    rw [mem_particleClosureUnion]
    exact ⟨i, Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (twoDiskFineSources_geom i).2.1 q |>.le)⟩
  have hstokes_two : IsHomogeneousStokesOn (fluidDomain c R) 1
      (twoBodyFlow contacts phi eta g)
      (fun x ↦
        ∑ i : Fin 2, (mfsOneBodyResExtPress 1 (X i) (Y i) tol (g i) x +
          ∑ k ∈ contacts i,
            if i = 0 ∧ k = 1 then mfsResPairCorrPress (Yf 0) (Yf 1) (beta₁₂ (g 0)) x
            else if i = 1 ∧ k = 0 then mfsResPairCorrPress (Yf 0) (Yf 1) (beta₂₁ (g 1)) x
            else 0)) := by
    refine isHomogeneousStokesOn_twoBodyFlow (isOpen_fluidDomain c R) (contacts := contacts)
      (φ := phi) (η := eta) (μ := g)
      (pφ := fun i gi ↦ mfsOneBodyResExtPress 1 (X i) (Y i) tol gi)
      (pη := fun i k _gi x ↦
        if i = 0 ∧ k = 1 then mfsResPairCorrPress (Yf 0) (Yf 1) (beta₁₂ (g 0)) x
        else if i = 1 ∧ k = 0 then mfsResPairCorrPress (Yf 0) (Yf 1) (beta₂₁ (g 1)) x
        else 0)
      (fun i ↦ isHomogeneousStokesOn_mfsOneBodyResOp zero_lt_one c R (hX_mem i) (hY_mem i) tol
        (g i))
      (fun i k _ ↦ ?_)
    by_cases h01 : i = 0 ∧ k = 1
    · rcases h01 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, eta]
      exact isHomogeneousStokesOn_mfsResPairCorrVel zero_lt_one c R (hYf_mem 0) (hYf_mem 1) _
    · by_cases h10 : i = 1 ∧ k = 0
      · rcases h10 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, eta]
        exact isHomogeneousStokesOn_mfsResPairCorrVel zero_lt_one c R (hYf_mem 0) (hYf_mem 1) _
      · simp only [h01, ↓reduceIte, h10, eta, LinearMap.zero_apply]
        exact isHomogeneousStokesOn_const (fluidDomain c R) 1 0 0
  have hpeanut_geom : ‖c 0 - c 1‖ - 2 = 1 ∧
      Disjoint (closedBall (peanutRollingCenterPos 1 (c 0) (c 1)) 1)
        (closedBall (peanutRollingCenterNeg 1 (c 0) (c 1)) 1) := by
    obtain ⟨h1, _, h3⟩ := unitRadius_peanut_disjoint_at_gap_one
    have hc0_eq : c 0 = 0 := by
      ext a; simp [c, twoDiskMfsCenters_apply]
    have hc1_eq : c 1 = WithLp.toLp 2 ![3, 0] := by
      ext a; fin_cases a <;> simp [c, twoDiskMfsCenters_apply]
    rw [hc0_eq, hc1_eq]
    exact ⟨h1, h3⟩
  refine ⟨fun i ↦ ⟨mfsBlockMatrix_coarse_mulVec_injective i,
      fun lam ↦ truncSvdPinv_coarse_mulVec_cancel i htol lam⟩,
    hunitF,
    isReproducingOneBody_mfsOneBodyResOp 1 (fun i ↦ (twoDiskMfsNodes_geom i).1) Y tol,
    oneBodyCollocMatrix_mfsOneBodyResOp_eq 1 (fun i ↦ (twoDiskMfsNodes_geom i).1)
      (fun {_ _} hki m ↦ twoDiskMfsNodes_disjoint hki m) Y tol,
    stackBodyVecs_resOneBodyMatvec_eq 1 X Y tol mu,
    htwo_colloc, htwo_bc,
    hA_res_ne, ⟨hls_res.1, hls_res.2 htol_c⟩,
    resPeanutMatvec_fin_two_eq_id 1 X Y tol A_pair mu,
    hbeta_eq, hforces_torques,
    isHomogeneousStokesOn_mfsPeanutCoarseFlow zero_lt_one c R hY_mem {(0, 1)} _ _,
    hstokes_two, hpeanut_geom⟩

/-- **Concrete non-degenerate two-disk mobility pair MFS witness.**
On the same two-disk discretization (`c = twoDiskMfsCenters`, `R = 1`, `μ = 1`, coarse
`X = twoDiskMfsNodes` / `Y = twoDiskMfsSources`, fine `Xf = twoDiskFineNodes` /
`Yf = twoDiskFineSources`, peanut `z = twoDiskPeanutNodes`), for arbitrary `tol ≤ 0`, `tol_c ≤ 0`,
`tol_f ≤ 0`, boundary unknowns `mu : Fin 2 → Fin 3 × Fin 2 → ℝ`, coarse strengths
`lamBar : Fin 2 → Fin 2 × Fin 2 → ℝ`, and prescribed forces/torques `ft : Fin 2 → Fin 3 → ℝ`:
1. Both recompleted one-body operators `recompletedMfsMatrix 1 (X i) (Y i) (c i)` have injective
   `.mulVec`, and each `mfsMobRbmMat` has exact `rank = 3`, spans
   `LinearMap.range (rigidBodyMatrix (X i) (c i)).mulVecLin`, and is nonzero;
2. `IsUnit (mobFMatrix 1 (Xf 0) (Xf 1) (Yf 0) (c 0) (Yf 1) (c 1))`, certifying the linear
   coupled fine pair solver `betaMap`;
3. `coupledMobilityPairMatrix = 1` and `coupledMobilityPairOp ... 0 1 (mu 0, mu 1) = (mu 0, mu 1)`;
4. `mobAMatrix` is strictly nonzero and solves `peanut_mob_leastSquares` on `mobCMatrix`;
5. `mobPeanutMatvec = id`, `mobPeanutPostprocess` recovers `pairRigidBodyVelAnsatz` and enforces
   exact two-body rigid-body no-slip at `X r m`, and `mobPeanutCoarseVel` exerts exact forcing
   `-ft` and solves `IsHomogeneousStokesOn (fluidDomain c R) 1`;
6. The resulting compressed coarse flow `mfsPairCorrVel 1 (Y 0) (c 0) (Y 1) (c 1) lamTilde` exerts
   zero net hydrodynamic force and torque on both disks (`peanut_mob_compressed_hydrodynamic_zero`)
   and solves `IsHomogeneousStokesOn (fluidDomain c R) 1`, as does `mfsPairCorrVel` on the fine
   sources `betaMap (mu 0, mu 1)`. -/
theorem twoDiskMobilityPairMfsWitness {tol tol_c tol_f : ℝ} (htol : tol ≤ 0)
    (htol_c : tol_c ≤ 0) (htol_f : tol_f ≤ 0) (mu : Fin 2 → Fin 3 × Fin 2 → ℝ)
    (lamBar : Fin 2 → Fin 2 × Fin 2 → ℝ) (ft : Fin 2 → Fin 3 → ℝ) :
    let c := twoDiskMfsCenters
    let R : Fin 2 → ℝ := fun _ ↦ 1
    let X := twoDiskMfsNodes
    let Y := twoDiskMfsSources
    let Xf := twoDiskFineNodes
    let Yf := twoDiskFineSources
    let z := twoDiskPeanutNodes
    let Fm := mobFMatrix 1 (Xf 0) (Xf 1) (Yf 0) (c 0) (Yf 1) (c 1)
    let phi : Fin 2 → (Fin 3 × Fin 2 → ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ mfsOneBodyMobOp 1 (X i) (Y i) (c i) tol
    let R_mat : Fin 2 → Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ :=
      fun i ↦ mfsMobRbmMat 1 (X i) (Y i) (c i) tol
    let rhsMap : ((Fin 3 × Fin 2 → ℝ) × (Fin 3 × Fin 2 → ℝ)) →ₗ[ℝ]
        ((Fin 4 × Fin 2) ⊕ (Fin 4 × Fin 2) → ℝ) :=
      { toFun := fun p ↦ pairMobFineRhs (phi 0) (phi 1) (Xf 0) (Xf 1) p.1 p.2
        map_add' := fun p₁ p₂ ↦ by
          ext (q | q)
          · change -sampleNodalVel (Xf 0) (phi 1 (p₁.2 + p₂.2)) q =
              -sampleNodalVel (Xf 0) (phi 1 p₁.2) q + -sampleNodalVel (Xf 0) (phi 1 p₂.2) q
            rw [map_add, sampleNodalVel_add, Pi.add_apply]; ring
          · change -sampleNodalVel (Xf 1) (phi 0 (p₁.1 + p₂.1)) q =
              -sampleNodalVel (Xf 1) (phi 0 p₁.1) q + -sampleNodalVel (Xf 1) (phi 0 p₂.1) q
            rw [map_add, sampleNodalVel_add, Pi.add_apply]; ring
        map_smul' := fun r p ↦ by
          ext (q | q)
          · change -sampleNodalVel (Xf 0) (phi 1 (r • p.2)) q =
              r * (-sampleNodalVel (Xf 0) (phi 1 p.2) q)
            rw [map_smul, sampleNodalVel_smul, Pi.smul_apply, smul_eq_mul]; ring
          · change -sampleNodalVel (Xf 1) (phi 0 (r • p.1)) q =
              r * (-sampleNodalVel (Xf 1) (phi 0 p.1) q)
            rw [map_smul, sampleNodalVel_smul, Pi.smul_apply, smul_eq_mul]; ring }
    let betaMap := Fm⁻¹.mulVecLin.comp rhsMap
    let eta_pair : ((Fin 3 × Fin 2 → ℝ) × (Fin 3 × Fin 2 → ℝ)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      { toFun := fun p ↦ mfsPairCorrVel 1 (Yf 0) (c 0) (Yf 1) (c 1) (betaMap p)
        map_add' := fun p₁ p₂ ↦ by
          ext x a
          have hl : betaMap (p₁ + p₂) ∘ Sum.inl =
              betaMap p₁ ∘ Sum.inl + betaMap p₂ ∘ Sum.inl := by rw [map_add]; rfl
          have hr : betaMap (p₁ + p₂) ∘ Sum.inr =
              betaMap p₁ ∘ Sum.inr + betaMap p₂ ∘ Sum.inr := by rw [map_add]; rfl
          rw [Pi.add_apply, PiLp.add_apply, mfsPairCorrVel_eq_add, mfsPairCorrVel_eq_add,
            mfsPairCorrVel_eq_add, hl, hr, Matrix.mulVec_add, Matrix.mulVec_add, map_add, map_add]
          simp only [PiLp.add_apply, stokesletSumVel_def, Pi.add_apply,
            planarStokesletVel_add_force, Finset.sum_add_distrib]
          ring
        map_smul' := fun r p ↦ by
          rw [RingHom.id_apply]
          ext x a
          have hl : betaMap (r • p) ∘ Sum.inl = r • (betaMap p ∘ Sum.inl) := by
            rw [map_smul]; rfl
          have hr : betaMap (r • p) ∘ Sum.inr = r • (betaMap p ∘ Sum.inr) := by
            rw [map_smul]; rfl
          rw [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, mfsPairCorrVel_eq_add,
            mfsPairCorrVel_eq_add, hl, hr, Matrix.mulVec_smul, Matrix.mulVec_smul, map_smul,
            map_smul]
          simp only [PiLp.add_apply, stokesletSumVel_def, Pi.smul_apply,
            planarStokesletVel_smul_force]
          rw [← Finset.smul_sum, ← Finset.smul_sum]
          simp only [PiLp.smul_apply, smul_eq_mul]
          ring }
    let R_pair_0 : ((Fin 3 × Fin 2 → ℝ) × (Fin 3 × Fin 2 → ℝ)) →ₗ[ℝ] (Fin 3 × Fin 2 → ℝ) :=
      { toFun := fun p ↦
          rigidBodyMatrix (X 0) (c 0) *ᵥ ((rigidBodyMatrix (Yf 0) (c 0))ᵀ *ᵥ (betaMap p ∘ Sum.inl))
        map_add' := fun p₁ p₂ ↦ by
          have hl : betaMap (p₁ + p₂) ∘ Sum.inl =
              betaMap p₁ ∘ Sum.inl + betaMap p₂ ∘ Sum.inl := by rw [map_add]; rfl
          rw [hl, Matrix.mulVec_add, Matrix.mulVec_add]
        map_smul' := fun r p ↦ by
          have hl : betaMap (r • p) ∘ Sum.inl = r • (betaMap p ∘ Sum.inl) := by
            rw [map_smul]; rfl
          rw [hl, Matrix.mulVec_smul, Matrix.mulVec_smul, RingHom.id_apply] }
    let R_pair_1 : ((Fin 3 × Fin 2 → ℝ) × (Fin 3 × Fin 2 → ℝ)) →ₗ[ℝ] (Fin 3 × Fin 2 → ℝ) :=
      { toFun := fun p ↦
          rigidBodyMatrix (X 1) (c 1) *ᵥ ((rigidBodyMatrix (Yf 1) (c 1))ᵀ *ᵥ (betaMap p ∘ Sum.inr))
        map_add' := fun p₁ p₂ ↦ by
          have hr : betaMap (p₁ + p₂) ∘ Sum.inr =
              betaMap p₁ ∘ Sum.inr + betaMap p₂ ∘ Sum.inr := by rw [map_add]; rfl
          rw [hr, Matrix.mulVec_add, Matrix.mulVec_add]
        map_smul' := fun r p ↦ by
          have hr : betaMap (r • p) ∘ Sum.inr = r • (betaMap p ∘ Sum.inr) := by
            rw [map_smul]; rfl
          rw [hr, Matrix.mulVec_smul, Matrix.mulVec_smul, RingHom.id_apply] }
    let C := mobCMatrix 1 z (Y 0) (c 0) (Y 1) (c 1)
    let beta_ls := -(Fm.truncSvdPinv tol_f *ᵥ
      Sum.elim (mobQMatrix 1 (Xf 0) (Y 1) (c 1) *ᵥ lamBar 1)
        (mobQMatrix 1 (Xf 1) (Y 0) (c 0) *ᵥ lamBar 0))
    let b := WithLp.toLp 2 (sampleNodalVel z (mfsPairCorrVel 1 (Yf 0) (c 0) (Yf 1) (c 1) beta_ls))
    let lamTilde :=
      mobAMatrix 1 z (Xf 0) (Xf 1) (Yf 0) (Yf 1) (Y 0) (c 0) (Y 1) (c 1) tol_c tol_f *ᵥ
        Sum.elim (lamBar 0) (lamBar 1)
    let A_mob : Fin 2 → Fin 2 →
        Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ :=
      fun _ _ ↦ mobAMatrix 1 z (Xf 0) (Xf 1) (Yf 0) (Yf 1) (Y 0) (c 0) (Y 1) (c 1) tol_c tol_f
    let Xf_pair : Fin 2 → Fin 2 →
        (Fin 4 → EuclideanSpace ℝ (Fin 2)) × (Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ ↦ (Xf 0, Xf 1)
    let Yf_pair : Fin 2 → Fin 2 →
        (Fin 4 → EuclideanSpace ℝ (Fin 2)) × (Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
      fun _ _ ↦ (Yf 0, Yf 1)
    let u₀ : Fin 2 → Fin 3 × Fin 2 → ℝ := fun r ↦
      sampleNodalVel (X r) (fun x ↦ ∑ i : Fin 2, mfsMobCompletionFlow 1 (Y i) (c i) (ft i) x)
    let mu_ft : Fin 2 → Fin 3 × Fin 2 → ℝ := fun r ↦ -u₀ r
    let out_mob := mobPeanutPostprocess 1 X Y c tol tol_f {(0, 1)} Xf_pair Yf_pair A_mob mu_ft
    let vw := pairRigidBodyVelAnsatz (Y 0) (c 0) (Y 1) (c 1) (Yf 0) (Yf 1)
      (out_mob.lamBar 0) (out_mob.lamBar 1) (out_mob.betaPairs 0 1) 0
    let u_mob_total : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      phi 0 (mu_ft 0) x + phi 1 (mu_ft 1) x +
        mfsPairCorrVel 1 (Yf 0) (c 0) (Yf 1) (c 1) (out_mob.betaPairs 0 1) x +
        ∑ i : Fin 2, mfsMobCompletionFlow 1 (Y i) (c i) (ft i) x
    let lam0 : Fin 2 → Fin 2 × Fin 2 → ℝ := fun i ↦ mobCompletionStrengths (Y i) (c i) (ft i)
    let lamTilde_post : Fin 2 → Fin 2 → (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ :=
      fun i k ↦ A_mob i k *ᵥ Sum.elim (out_mob.lamBar i) (out_mob.lamBar k)
    (∀ i : Fin 2,
      Function.Injective (recompletedMfsMatrix 1 (X i) (Y i) (c i)).mulVec ∧
        (R_mat i).rank = 3 ∧
        LinearMap.range (R_mat i).mulVecLin =
          LinearMap.range (rigidBodyMatrix (X i) (c i)).mulVecLin ∧
        R_mat i ≠ 0) ∧
      IsUnit Fm ∧
      coupledMobilityPairMatrix X R_mat phi eta_pair R_pair_0 R_pair_1 0 1 = 1 ∧
      coupledMobilityPairOp X R_mat phi eta_pair R_pair_0 R_pair_1 0 1 (mu 0, mu 1) =
        (mu 0, mu 1) ∧
      mobAMatrix 1 z (Xf 0) (Xf 1) (Yf 0) (Yf 1) (Y 0) (c 0) (Y 1) (c 1) tol_c tol_f ≠ 0 ∧
      ((C.truncSvdTol tol_c).IsLeastSquaresSol b (WithLp.toLp 2 lamTilde) ∧
        C.IsLeastSquaresSol b (WithLp.toLp 2 lamTilde)) ∧
      mobPeanutMatvec 1 X Y c tol {(0, 1)} A_mob mu_ft = mu_ft ∧
      (out_mob.velocities 0 = WithLp.toLp 2 ![vw (Sum.inl 0), vw (Sum.inl 1)] ∧
        out_mob.angularVels 0 = vw (Sum.inl 2) ∧
        out_mob.velocities 1 = WithLp.toLp 2 ![vw (Sum.inr 0), vw (Sum.inr 1)] ∧
        out_mob.angularVels 1 = vw (Sum.inr 2)) ∧
      (∀ (r : Fin 2) (m : Fin 3),
        u_mob_total (X r m) =
          rigidBodyBoundaryVel (out_mob.velocities r) (c r) (out_mob.angularVels r) (X r m)) ∧
      (∀ r : Fin 2,
        diskHydrodynamicForce 1
            (mobPeanutCoarseVel 1 Y c {(0, 1)} out_mob.lamBar lamTilde_post lam0)
            (mobPeanutCoarsePress Y c {(0, 1)} out_mob.lamBar lamTilde_post lam0) c R r =
          -(WithLp.toLp 2 ![ft r 0, ft r 1]) ∧
        diskHydrodynamicTorque 1
            (mobPeanutCoarseVel 1 Y c {(0, 1)} out_mob.lamBar lamTilde_post lam0)
            (mobPeanutCoarsePress Y c {(0, 1)} out_mob.lamBar lamTilde_post lam0) c R r =
          -(ft r 2)) ∧
      IsHomogeneousStokesOn (fluidDomain c R) 1
        (mobPeanutCoarseVel 1 Y c {(0, 1)} out_mob.lamBar lamTilde_post lam0)
        (mobPeanutCoarsePress Y c {(0, 1)} out_mob.lamBar lamTilde_post lam0) ∧
      (diskHydrodynamicForce 1 (mfsPairCorrVel 1 (Y 0) (c 0) (Y 1) (c 1) lamTilde)
          (mfsPairCorrPress (Y 0) (c 0) (Y 1) (c 1) lamTilde) c R 0 = 0 ∧
        diskHydrodynamicTorque 1 (mfsPairCorrVel 1 (Y 0) (c 0) (Y 1) (c 1) lamTilde)
          (mfsPairCorrPress (Y 0) (c 0) (Y 1) (c 1) lamTilde) c R 0 = 0) ∧
      (diskHydrodynamicForce 1 (mfsPairCorrVel 1 (Y 0) (c 0) (Y 1) (c 1) lamTilde)
          (mfsPairCorrPress (Y 0) (c 0) (Y 1) (c 1) lamTilde) c R 1 = 0 ∧
        diskHydrodynamicTorque 1 (mfsPairCorrVel 1 (Y 0) (c 0) (Y 1) (c 1) lamTilde)
          (mfsPairCorrPress (Y 0) (c 0) (Y 1) (c 1) lamTilde) c R 1 = 0) ∧
      IsHomogeneousStokesOn (fluidDomain c R) 1
        (mfsPairCorrVel 1 (Y 0) (c 0) (Y 1) (c 1) lamTilde)
        (mfsPairCorrPress (Y 0) (c 0) (Y 1) (c 1) lamTilde) ∧
      IsHomogeneousStokesOn (fluidDomain c R) 1
        (mfsPairCorrVel 1 (Yf 0) (c 0) (Yf 1) (c 1) (betaMap (mu 0, mu 1)))
        (mfsPairCorrPress (Yf 0) (c 0) (Yf 1) (c 1) (betaMap (mu 0, mu 1))) := by
  intro c R X Y Xf Yf z Fm phi R_mat rhsMap betaMap eta_pair R_pair_0 R_pair_1
    C beta_ls b lamTilde A_mob Xf_pair Yf_pair u₀ mu_ft out_mob vw u_mob_total lam0 lamTilde_post
  have h_oneBody : ∀ i : Fin 2,
      Function.Injective (recompletedMfsMatrix 1 (X i) (Y i) (c i)).mulVec ∧
        (R_mat i).rank = 3 ∧
        LinearMap.range (R_mat i).mulVecLin =
          LinearMap.range (rigidBodyMatrix (X i) (c i)).mulVecLin ∧
        R_mat i ≠ 0 := fun i ↦ by
    have hinj := recompletedMfsMatrix_coarse_mulVec_injective i
    have hR := mfsMobRbmMat_rank_eq_three_and_range_eq 1 (X i) (c i) htol
      ⟨0, 1, (twoDiskMfsSources_geom i).1⟩ hinj
    exact ⟨hinj, hR.1, hR.2.1, hR.2.2⟩
  have hunitF : IsUnit Fm := isUnit_mobFMatrix_witness
  have hdetF : IsUnit Fm.det := (Matrix.isUnit_iff_isUnit_det _).mp hunitF
  have hsolve : ∀ mu₁ mu₂ : Fin 3 × Fin 2 → ℝ,
      Fm *ᵥ betaMap (mu₁, mu₂) =
        pairMobFineRhs (phi 0) (phi 1) (Xf 0) (Xf 1) mu₁ mu₂ := fun mu₁ mu₂ ↦ by
    change Fm *ᵥ (Fm⁻¹ *ᵥ pairMobFineRhs (phi 0) (phi 1) (Xf 0) (Xf 1) mu₁ mu₂) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mulVec]
  have hT := coupledMobilityPairMatrix_mfs_eq_one_of_fineSolve 1
    (fun i ↦ (twoDiskMfsNodes_geom i).1) Y c tol (Xf 0) (Xf 1) (Yf 0) (Yf 1) betaMap
    ⟨Fin.castSucc, twoDiskFineNodes_castSucc 0⟩ ⟨Fin.castSucc, twoDiskFineNodes_castSucc 1⟩
    hsolve
  have hT' : coupledMobilityPairMatrix X R_mat phi eta_pair R_pair_0 R_pair_1 0 1 = 1 := hT
  have hop : coupledMobilityPairOp X R_mat phi eta_pair R_pair_0 R_pair_1 0 1 (mu 0, mu 1) =
      (mu 0, mu 1) := by
    have hmul : coupledMobilityPairMatrix X R_mat phi eta_pair R_pair_0 R_pair_1 0 1 *ᵥ
        Sum.elim (mu 0) (mu 1) = Sum.elim (mu 0) (mu 1) := by
      rw [hT', Matrix.one_mulVec]
    rw [coupledMobilityPairMatrix_mulVec] at hmul
    ext ja
    · exact congrFun hmul (Sum.inl ja)
    · exact congrFun hmul (Sum.inr ja)
  have hA_mob_ne :
      mobAMatrix 1 z (Xf 0) (Xf 1) (Yf 0) (Yf 1) (Y 0) (c 0) (Y 1) (c 1) tol_c tol_f ≠ 0 :=
    fun h0 ↦ mobAMatrix_witness_ne_zero htol_c htol_f (by rw [h0, Matrix.zero_mulVec])
  have hls := peanut_mob_leastSquares 1 z (Xf 0) (Xf 1) (Yf 0) (Yf 1) (Y 0) (c 0) (Y 1) (c 1)
    tol_c tol_f (lamBar 0) (lamBar 1)
  have hvel := mobPeanutPostprocess_fin_two_velocities_eq 1 X Y c tol tol_f Xf_pair Yf_pair
    A_mob mu_ft
  have hrangeF : ∃ beta₀, Fm *ᵥ beta₀ =
      pairMobFineRhs (phi 0) (phi 1) (Xf 0) (Xf 1) (mu_ft 0) (mu_ft 1) :=
    ⟨Fm⁻¹ *ᵥ pairMobFineRhs (phi 0) (phi 1) (Xf 0) (Xf 1) (mu_ft 0) (mu_ft 1), by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mulVec]⟩
  have hnoSlip := mobPeanutPostprocess_fin_two_noSlip_eq 1 (fun i ↦ (twoDiskMfsNodes_geom i).1)
    Y c tol htol_f Xf_pair Yf_pair A_mob
    ⟨Fin.castSucc, twoDiskFineNodes_castSucc 0⟩ ⟨Fin.castSucc, twoDiskFineNodes_castSucc 1⟩
    (fun m ↦ twoDiskFineNodes_notMem_coarse (by decide) m)
    (fun m ↦ twoDiskFineNodes_notMem_coarse (by decide) m)
    ft hrangeF
  have hcoarse_ft : ∀ r : Fin 2,
      diskHydrodynamicForce 1 (mobPeanutCoarseVel 1 Y c {(0, 1)} out_mob.lamBar lamTilde_post lam0)
          (mobPeanutCoarsePress Y c {(0, 1)} out_mob.lamBar lamTilde_post lam0) c R r =
        -(WithLp.toLp 2 ![ft r 0, ft r 1]) ∧
      diskHydrodynamicTorque 1
          (mobPeanutCoarseVel 1 Y c {(0, 1)} out_mob.lamBar lamTilde_post lam0)
          (mobPeanutCoarsePress Y c {(0, 1)} out_mob.lamBar lamTilde_post lam0) c R r =
        -(ft r 2) := fun r ↦
    ⟨diskHydrodynamicForce_mobPeanutCoarseFlow zero_lt_one c R r zero_lt_one
        (twoDiskMfsSources_geom r).2.1
        (fun {i} hir j ↦ (twoDiskMfsSources_geom i).2.2 hir.symm j)
        ⟨0, 1, (twoDiskMfsSources_geom r).1⟩ {(0, 1)} out_mob.lamBar lamTilde_post ft,
      diskHydrodynamicTorque_mobPeanutCoarseFlow zero_lt_one c R r zero_lt_one
        (twoDiskMfsSources_geom r).2.1
        (fun {i} hir j ↦ (twoDiskMfsSources_geom i).2.2 hir.symm j)
        ⟨0, 1, (twoDiskMfsSources_geom r).1⟩ {(0, 1)} out_mob.lamBar lamTilde_post ft⟩
  have hY_mem : ∀ i j : Fin 2, Y i j ∈ particleClosureUnion c R := fun i j ↦ by
    rw [mem_particleClosureUnion]
    exact ⟨i, Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (twoDiskMfsSources_geom i).2.1 j |>.le)⟩
  have hzero := peanut_mob_compressed_hydrodynamic_zero (P := 2) zero_lt_one c R (i := 0) (k := 1)
    zero_lt_one zero_lt_one z (Xf 0) (Xf 1) (Yf 0) (Yf 1) (Y 0) (Y 1)
    (twoDiskMfsSources_geom 0).2.1
    (fun j ↦ (twoDiskMfsSources_geom 0).2.2 (by decide) j)
    (twoDiskMfsSources_geom 1).2.1
    (fun j ↦ (twoDiskMfsSources_geom 1).2.2 (by decide) j)
    tol_c tol_f (lamBar 0) (lamBar 1)
  have hYf_mem : ∀ i (q : Fin 4), Yf i q ∈ particleClosureUnion c R := fun i q ↦ by
    rw [mem_particleClosureUnion]
    exact ⟨i, Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (twoDiskFineSources_geom i).2.1 q |>.le)⟩
  exact ⟨h_oneBody, hunitF, hT', hop, hA_mob_ne, ⟨hls.1, hls.2 htol_c⟩,
    hnoSlip.1, hvel, hnoSlip.2, hcoarse_ft,
    isHomogeneousStokesOn_mobPeanutCoarseFlow zero_lt_one c R hY_mem {(0, 1)} _ _ _,
    hzero.1, hzero.2.1, hzero.2.2,
    isHomogeneousStokesOn_mfsPairCorrVel zero_lt_one c R (hYf_mem 0) (hYf_mem 1) (c 0) (c 1) _⟩

end MainWitnessesAndErrata

end Papers.arxiv_2606_11273

end
