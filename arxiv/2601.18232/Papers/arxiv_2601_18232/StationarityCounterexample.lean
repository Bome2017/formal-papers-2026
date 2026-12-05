module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18232.StationarityFixedPoint

/-!
# Counterexample and Complex Non-Vacuity Witness for Bethe/SPA Fixed Points (`arXiv:2601.18232v1`)

This module contains the $2 \times 2$ complex examples accompanying Appendix C, Theorem 12
(`thm:stationary:fixedpoint`, `main_long.tex:1207-1272`) of Zhou and Vontobel (`arXiv:2601.18232v1`)
using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unconstrained reverse-direction counterexample
   (`exists_nondiag_posDef_spaFixedPoint_not_stationary_two`)**:
   Explicit $2 \times 2$ counterexample with $\boldsymbol{\theta} = \begin{bmatrix} i & -i \\
   -i & i \end{bmatrix}$ (`MatrixInSlitPlane θ`) and a strictly positive-definite, non-diagonal,
   slit-plane SPA fixed point `m` whose fixed-point belief $\boldsymbol{\beta}_{\mathrm{F}}$ is
   interior and real positive, yet `¬ IsBetheStationaryPoint θ (spaFixedPointBelief θ 0 m)`
   under principal-branch `Complex.log` due to a $2\pi$ phase winding around the $4$-cycle.
2. **Complex non-vacuity witness
   (`exists_interior_stationary_and_logCompatible_spaFixedPoint_two`)**:
   Concrete $2 \times 2$ complex matrix $\boldsymbol{\theta}$ with
   $\theta_{i,j} = (3 + 4i)/5$ and explicit positive-definite SPA fixed point `m` satisfying
   `SPAMessagesLogCompatible` and `IsBetheStationaryPoint θ (spaFixedPointBelief θ 0 m)`.
-/

namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Section 2: Counterexample to the Unconstrained Reverse Direction -/

private noncomputable def ceTheta : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then Complex.I else -Complex.I

private noncomputable def ceM0 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, (1 - Complex.I) / 4], ![(1 + Complex.I) / 4, 1]]

private noncomputable def ceM1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, (-1 + Complex.I) / 4], ![(-1 - Complex.I) / 4, 1]]

private noncomputable def ceM2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, (1 + Complex.I) / 4], ![(1 - Complex.I) / 4, 1]]

private noncomputable def ceM3 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, (-1 - Complex.I) / 4], ![(-1 + Complex.I) / 4, 1]]

private noncomputable def ceMessages : SPAMessages 2 where
  muLeftL := fun i _ => if i = 0 then ceM0 else ceM1
  muRightR := fun _ j => if j = 0 then ceM0 else ceM1
  muRightL := fun i _ => if i = 0 then ceM2 else ceM3
  muLeftR := fun _ j => if j = 0 then ceM2 else ceM3

private lemma ceMessages_mem_slitPlane : SPAMessagesInSlitPlane ceMessages := by
  have hm0 : ∀ x x' : Fin 2, ceM0 x x' ∈ Complex.slitPlane := fun x x' => by
    rw [Complex.slitPlane_eq_union]; left
    fin_cases x <;> fin_cases x' <;> simp [ceM0]
  have hm1 : ∀ x x' : Fin 2, ceM1 x x' ∈ Complex.slitPlane := fun x x' => by
    rw [Complex.slitPlane_eq_union]
    fin_cases x <;> fin_cases x'
    · left; simp [ceM1]
    · right; simp [ceM1]
    · right; simp [ceM1]
    · left; simp [ceM1]
  have hm2 : ∀ x x' : Fin 2, ceM2 x x' ∈ Complex.slitPlane := fun x x' => by
    rw [Complex.slitPlane_eq_union]; left
    fin_cases x <;> fin_cases x' <;> simp [ceM2]
  have hm3 : ∀ x x' : Fin 2, ceM3 x x' ∈ Complex.slitPlane := fun x x' => by
    rw [Complex.slitPlane_eq_union]
    fin_cases x <;> fin_cases x'
    · left; simp [ceM3]
    · right; simp [ceM3]
    · right; simp [ceM3]
    · left; simp [ceM3]
  rw [spaMessagesInSlitPlane_def]
  intro i j x x'
  fin_cases i <;> fin_cases j
  · exact ⟨hm0 x x', hm0 x x', hm2 x x', hm2 x x'⟩
  · exact ⟨hm0 x x', hm1 x x', hm2 x x', hm3 x x'⟩
  · exact ⟨hm1 x x', hm0 x x', hm3 x x', hm2 x x'⟩
  · exact ⟨hm1 x x', hm1 x x', hm3 x x', hm3 x x'⟩

private lemma ceMessages_posDef : IsPosDefSPAMessages ceMessages := by
  have hp0 : ceM0.PosDef := posDef_fin2_of_unit_diag ceM0
    rfl rfl (by apply Complex.ext <;> simp [ceM0]) rfl
    (by simp [ceM0, Complex.normSq_apply]; norm_num)
  have hp1 : ceM1.PosDef := posDef_fin2_of_unit_diag ceM1
    rfl rfl (by apply Complex.ext <;> simp [ceM1]) rfl
    (by simp [ceM1, Complex.normSq_apply]; norm_num)
  have hp2 : ceM2.PosDef := posDef_fin2_of_unit_diag ceM2
    rfl rfl (by apply Complex.ext <;> simp [ceM2]) rfl
    (by simp [ceM2, Complex.normSq_apply]; norm_num)
  have hp3 : ceM3.PosDef := posDef_fin2_of_unit_diag ceM3
    rfl rfl (by apply Complex.ext <;> simp [ceM3]) rfl
    (by simp [ceM3, Complex.normSq_apply]; norm_num)
  rw [isPosDefSPAMessages_def]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [ceMessages, Fin.isValue]
  · exact ⟨hp0, hp0, hp2, hp2⟩
  · exact ⟨hp0, hp1, hp2, hp3⟩
  · exact ⟨hp1, hp0, hp3, hp2⟩
  · exact ⟨hp1, hp1, hp3, hp3⟩

private lemma ceMessages_isSPAFixedPoint : IsSPAFixedPoint ceTheta 0 ceMessages := by
  rw [isSPAFixedPoint_def]
  refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1,
    fun _ _ => ⟨one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [ceMessages, ceM0, ceM1, ceM2, ceM3, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [ceMessages, ceM0, ceM1, ceM2, ceM3, spaRightCheckUpdate_def, Fin.sum_univ_two]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [ceMessages, ceM0, ceM1, ceM2, ceM3, ceTheta, spaEdgeUpdateLeft_def,
        hadamardMul_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
      refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [ceMessages, ceM0, ceM1, ceM2, ceM3, ceTheta, spaEdgeUpdateRight_def,
        hadamardMul_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma ceDenom_eq :
    (∀ i : Fin 2, entrySum (spaUnnormLeftBelief ceMessages i) = (9 / 4 : ℂ)) ∧
    (∀ j : Fin 2, entrySum (spaUnnormRightBelief ceMessages j) = (9 / 4 : ℂ)) ∧
    (∀ i j : Fin 2, entrySum (spaUnnormEdgeBelief ceTheta 0 ceMessages i j) = (9 / 4 : ℂ)) := by
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_⟩
  · rw [entrySum_eq_sum]
    fin_cases i <;>
      simp [spaUnnormLeftBelief_apply, ceMessages, ceM0, ceM1,
        Fin.sum_univ_two, Fin.prod_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · rw [entrySum_eq_sum]
    fin_cases j <;>
      simp [spaUnnormRightBelief_apply, ceMessages, ceM0, ceM1,
        Fin.sum_univ_two, Fin.prod_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · rw [entrySum_eq_sum]
    fin_cases i <;> fin_cases j <;>
      simp [spaUnnormEdgeBelief_def, ceMessages, ceM2, ceM3, ceTheta, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num

private lemma ceBelief_eq :
    spaFixedPointBelief ceTheta 0 ceMessages =
      { bL := fun _ => ![![(4 / 9 : ℂ), (1 / 18 : ℂ)], ![(1 / 18 : ℂ), (4 / 9 : ℂ)]]
        bR := fun _ => ![![(4 / 9 : ℂ), (1 / 18 : ℂ)], ![(1 / 18 : ℂ), (4 / 9 : ℂ)]]
        bE := fun _ _ => ![![(4 / 9 : ℂ), (1 / 18 : ℂ)], ![(1 / 18 : ℂ), (4 / 9 : ℂ)]] } := by
  have ⟨hsumL, hsumR, hsumE⟩ := ceDenom_eq
  refine PseudoBelief.ext ?_ ?_ ?_
  · ext i x y
    rw [spaFixedPointBelief_bL, spaLeftBelief_def, hsumL i]
    fin_cases i <;> fin_cases x <;> fin_cases y <;>
      simp [spaUnnormLeftBelief_apply, ceMessages, ceM0, ceM1, Fin.prod_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · ext j x y
    rw [spaFixedPointBelief_bR, spaRightBelief_def, hsumR j]
    fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp [spaUnnormRightBelief_apply, ceMessages, ceM0, ceM1, Fin.prod_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · ext i j x x'
    rw [spaFixedPointBelief_bE, spaEdgeBelief_def, hsumE i j]
    fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases x' <;>
      simp [spaUnnormEdgeBelief_def, ceMessages, ceM2, ceM3, ceTheta] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- Counterexample to the unconstrained reverse direction of Appendix C, Theorem 12
(`thm:stationary:fixedpoint`, `main_long.tex:1207-1211`) under principal-branch `Complex.log`:
even when $\boldsymbol{\theta}$ is entrywise nonzero in `Complex.slitPlane`, `m` is a
non-diagonal, strictly positive-definite, slit-plane SPA fixed point, and
$\boldsymbol{\beta}_{\mathrm{F}}$ lies in the interior of $\mathcal{B}$ with positive real
entries, $\boldsymbol{\beta}_{\mathrm{F}}$ fails to be a stationary point of $F_{\mathrm{B}}$
because the phases of $\boldsymbol{\theta}$ wind by $2\pi$ around the $2 \times 2$ factor-graph
cycle. -/
theorem exists_nondiag_posDef_spaFixedPoint_not_stationary_two :
    ∃ (θ : Matrix (Fin 2) (Fin 2) ℂ) (m : SPAMessages 2),
      (∀ i j, θ i j ≠ 0) ∧
      MatrixInSlitPlane θ ∧
      IsSPAFixedPoint θ 0 m ∧
      IsNonDiagonalSPAMessages m ∧
      IsHermitianSPAMessages m ∧
      IsPosDefSPAMessages m ∧
      SPAMessagesInSlitPlane m ∧
      SPAMessagesNonzeroDenom θ m ∧
      IsInteriorBelief (spaFixedPointBelief θ 0 m) ∧
      BeliefInSlitPlane (spaFixedPointBelief θ 0 m) ∧
      ¬ IsBetheStationaryPoint θ (spaFixedPointBelief θ 0 m) := by
  have hθ0 : ∀ i j, ceTheta i j ≠ 0 := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [ceTheta]
  have hθcut : MatrixInSlitPlane ceTheta := by
    rw [matrixInSlitPlane_def]
    intro i j; rw [Complex.slitPlane_eq_union]
    fin_cases i <;> fin_cases j <;> right <;> simp [ceTheta]
  have hnd : IsNonDiagonalSPAMessages ceMessages := by
    rw [isNonDiagonalSPAMessages_def]
    intro i j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (fin_cases i <;> fin_cases j <;> intro h <;> have hre := congrArg Complex.re h <;>
        simp [ceMessages, ceM0, ceM1, ceM2, ceM3] at hre)
  have hpsd := ceMessages_posDef
  have hmHerm : IsHermitianSPAMessages ceMessages := by
    have hpsd' := (isPosDefSPAMessages_def ceMessages).mp hpsd
    rw [isHermitianSPAMessages_def]
    intro i j
    exact ⟨(hpsd' i j).1.isHermitian, (hpsd' i j).2.1.isHermitian,
      (hpsd' i j).2.2.1.isHermitian, (hpsd' i j).2.2.2.isHermitian⟩
  have hden : SPAMessagesNonzeroDenom ceTheta ceMessages := by
    rw [spaMessagesNonzeroDenom_def]
    have ⟨hL, hR, hE⟩ := ceDenom_eq
    exact ⟨fun i => by rw [hL i]; norm_num, fun j => by rw [hR j]; norm_num,
      fun i j => by rw [hE i j]; norm_num⟩
  have hpoly : spaFixedPointBelief ceTheta 0 ceMessages ∈ beliefPolytope 2 := by
    have hpsd' := (isPosDefSPAMessages_def ceMessages).mp hpsd
    have hden' := (spaMessagesNonzeroDenom_def ceTheta ceMessages).mp hden
    exact spaFixedPointBelief_mem_beliefPolytope ceMessages_isSPAFixedPoint (fun _ _ => le_rfl)
      (fun i j => (hpsd' i j).1.posSemidef) (fun i j => (hpsd' i j).2.1.posSemidef)
      (fun i j => (hpsd' i j).2.2.1.posSemidef) (fun i j => (hpsd' i j).2.2.2.posSemidef)
      hden'.1 hden'.2.1 hden'.2.2
  have hBmat : Matrix.PosDef
      (![![(4 / 9 : ℂ), (1 / 18 : ℂ)], ![(1 / 18 : ℂ), (4 / 9 : ℂ)]] :
        Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1 : (![![(4 / 9 : ℂ), (1 / 18 : ℂ)], ![(1 / 18 : ℂ), (4 / 9 : ℂ)]] :
        Matrix (Fin 2) (Fin 2) ℂ) =
        (4 / 9 : ℝ) • (![![(1 : ℂ), (1 / 8 : ℂ)], ![(1 / 8 : ℂ), 1]] :
          Matrix (Fin 2) (Fin 2) ℂ) := by
      refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
        simp [Complex.real_smul] <;> norm_num
    rw [h1]
    exact (posDef_fin2_of_unit_diag _ rfl rfl (by simp) rfl
      (by simp; norm_num)).smul (by norm_num)
  have hβint : IsInteriorBelief (spaFixedPointBelief ceTheta 0 ceMessages) := by
    rw [isInteriorBelief_def]
    refine ⟨hpoly, fun i => ?_, fun j => ?_, fun i j => ?_⟩ <;> rw [ceBelief_eq] <;> exact hBmat
  have hβcut : BeliefInSlitPlane (spaFixedPointBelief ceTheta 0 ceMessages) := by
    rw [ceBelief_eq, beliefInSlitPlane_def]
    refine ⟨fun i l k => ?_, fun j l k => ?_, fun i j x x' => ?_⟩ <;>
      rw [Complex.slitPlane_eq_union] <;> left
    · fin_cases l <;> fin_cases k <;> simp
    · fin_cases l <;> fin_cases k <;> simp
    · fin_cases x <;> fin_cases x' <;> simp
  refine ⟨ceTheta, ceMessages, hθ0, hθcut, ceMessages_isSPAFixedPoint, hnd, hmHerm, hpsd,
    ceMessages_mem_slitPlane, hden, hβint, hβcut, ?_⟩
  intro hstat
  obtain ⟨γL, γR, γE, lL, lR, hherm, hbE, hbL, hbR⟩ :=
    (isLagrangianStationary_def ceTheta _).mp
      ((isBetheStationaryPoint_iff_isLagrangianStationary hpoly hθcut hβcut).mp hstat)
  have hb_im : (Complex.log ((1 / 18 : ℝ) : ℂ)).im = 0 := by
    rw [← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 18), Complex.ofReal_im]
  have hbL_im : ∀ i : Fin 2, (lL i 0 1 0).im = (lL i 1 1 0).im := fun i => by
    have h01 := congrArg Complex.im (hbL i 1 0)
    have hL10 : (Complex.log ((spaFixedPointBelief ceTheta 0 ceMessages).bL i 1 0)).im = 0 := by
      rw [ceBelief_eq]; simpa using hb_im
    have hsimp : (∑ j : Fin 2, lL i j (if j = 1 then 1 else 0) (if j = 0 then 1 else 0)) =
        lL i 0 0 1 + lL i 1 1 0 := by rw [Fin.sum_univ_two]; simp
    have hst : (lL i 0 0 1).im = -(lL i 0 1 0).im := by
      simpa [Complex.star_def, Complex.conj_im] using
        (congrArg Complex.im ((hherm i 0).1.apply 0 1)).symm
    rw [hL10, hsimp] at h01
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, sub_zero,
      hst] at h01
    linarith
  have hbR_im : ∀ j : Fin 2, (lR 0 j 1 0).im = (lR 1 j 1 0).im := fun j => by
    have h01 := congrArg Complex.im (hbR j 1 0)
    have hR10 : (Complex.log ((spaFixedPointBelief ceTheta 0 ceMessages).bR j 1 0)).im = 0 := by
      rw [ceBelief_eq]; simpa using hb_im
    have hsimp : (∑ i : Fin 2, lR i j (if i = 1 then 1 else 0) (if i = 0 then 1 else 0)) =
        lR 0 j 0 1 + lR 1 j 1 0 := by rw [Fin.sum_univ_two]; simp
    have hst : (lR 0 j 0 1).im = -(lR 0 j 1 0).im := by
      simpa [Complex.star_def, Complex.conj_im] using
        (congrArg Complex.im ((hherm 0 j).2.apply 0 1)).symm
    rw [hR10, hsimp] at h01
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im, sub_zero,
      hst] at h01
    linarith
  have hE_im : ∀ i j : Fin 2,
      (Complex.log (ceTheta i j)).im = (lL i j 1 0).im + (lR i j 1 0).im := fun i j => by
    have h := congrArg Complex.im (hbE i j 1 0)
    have hE10 : (Complex.log ((spaFixedPointBelief ceTheta 0 ceMessages).bE i j 1 0)).im = 0 := by
      rw [ceBelief_eq]; simpa using hb_im
    rw [hE10] at h
    simp only [deEdgeWeightMat_one_zero, Complex.add_im, Complex.sub_im, Complex.neg_im,
      Complex.one_im, Complex.ofReal_im, sub_zero, add_zero] at h
    linarith
  have h00 := hE_im 0 0; have h11 := hE_im 1 1
  have h01 := hE_im 0 1; have h10 := hE_im 1 0
  have hl0 := hbL_im 0; have hl1 := hbL_im 1
  have hr0 := hbR_im 0; have hr1 := hbR_im 1
  have hwrap : (Complex.log (ceTheta 0 0)).im + (Complex.log (ceTheta 1 1)).im -
      (Complex.log (ceTheta 0 1)).im - (Complex.log (ceTheta 1 0)).im = 0 := by linarith
  have h00v : (Complex.log (ceTheta 0 0)).im = Real.pi / 2 := by simp [ceTheta, Complex.log_I]
  have h11v : (Complex.log (ceTheta 1 1)).im = Real.pi / 2 := by simp [ceTheta, Complex.log_I]
  have h01v : (Complex.log (ceTheta 0 1)).im = -(Real.pi / 2) := by
    simp [ceTheta, Complex.log_neg_I]
  have h10v : (Complex.log (ceTheta 1 0)).im = -(Real.pi / 2) := by
    simp [ceTheta, Complex.log_neg_I]
  rw [h00v, h11v, h01v, h10v] at hwrap
  linarith [Real.pi_pos]

/-! ### Section 4: Non-Vacuity Witness for Complex Repaired Theorem 12 -/

private noncomputable def witU : ℂ := (3 + 4 * Complex.I) / 5

private noncomputable def witTheta : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ => witU

private noncomputable def witML : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 1 / 2], ![1 / 2, 1]]

private noncomputable def witMR : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, star witU / 2], ![witU / 2, 1]]

private noncomputable def witMLR : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, witU / 2], ![star witU / 2, 1]]

private noncomputable def witMessages : SPAMessages 2 where
  muLeftL := fun _ _ => witML
  muRightR := fun _ _ => witMR
  muRightL := fun _ _ => witML
  muLeftR := fun _ _ => witMLR

/-- Unconditional non-vacuity witness for the repaired Theorem 12: a concrete $2 \times 2$
non-real complex matrix $\boldsymbol{\theta}$ ($\theta_{i,j} = (3 + 4i)/5$) and a
positive-definite, non-diagonal, slit-plane SPA fixed point `m` that satisfies both
`SPAMessagesLogCompatible` and `IsBetheStationaryPoint θ (spaFixedPointBelief θ 0 m)`. -/
theorem exists_interior_stationary_and_logCompatible_spaFixedPoint_two :
    ∃ (θ : Matrix (Fin 2) (Fin 2) ℂ) (m : SPAMessages 2),
      MatrixInSlitPlane θ ∧
      IsSPAFixedPoint θ 0 m ∧
      IsNonDiagonalSPAMessages m ∧
      IsHermitianSPAMessages m ∧
      IsPosDefSPAMessages m ∧
      SPAMessagesInSlitPlane m ∧
      SPAMessagesNonzeroDenom θ m ∧
      SPAMessagesLogCompatible θ m ∧
      IsInteriorBelief (spaFixedPointBelief θ 0 m) ∧
      BeliefInSlitPlane (spaFixedPointBelief θ 0 m) ∧
      IsBetheStationaryPoint θ (spaFixedPointBelief θ 0 m) := by
  have hu_norm : witU * star witU = 1 := by
    apply Complex.ext <;> simp [witU] <;> norm_num
  have hu_conj : witU * (starRingEnd ℂ) witU = 1 := by
    simpa [Complex.star_def] using hu_norm
  have hu_ne : witU ≠ 0 := by
    intro h; rw [h, zero_mul] at hu_norm; exact one_ne_zero hu_norm.symm
  have hus_ne : (starRingEnd ℂ) witU ≠ 0 := star_ne_zero.mpr hu_ne
  have hθcut : MatrixInSlitPlane witTheta := (matrixInSlitPlane_def witTheta).mpr fun _ _ => by
    rw [Complex.slitPlane_eq_union]; left; simp [witTheta, witU]
  have hmcut : SPAMessagesInSlitPlane witMessages :=
    (spaMessagesInSlitPlane_def witMessages).mpr fun i j x x' => by
      fin_cases x <;> fin_cases x' <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        rw [Complex.slitPlane_eq_union] <;> left <;>
        simp [witMessages, witML, witMR, witMLR, witU]
  have hnd : IsNonDiagonalSPAMessages witMessages :=
    (isNonDiagonalSPAMessages_def witMessages).mpr fun _ _ => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        intro h <;> have hre := congrArg Complex.re h <;>
        simp [witMessages, witML, witMR, witMLR, witU] at hre
  have hpsd : IsPosDefSPAMessages witMessages := by
    have hL : witML.PosDef := posDef_fin2_of_unit_diag witML
      rfl rfl (by simp [witML]) rfl (by simp [witML]; norm_num)
    have hR : witMR.PosDef := posDef_fin2_of_unit_diag witMR
      rfl rfl (by simp [witMR]) rfl (by simp [witMR, witU, Complex.normSq_apply]; norm_num)
    have hLR : witMLR.PosDef := posDef_fin2_of_unit_diag witMLR
      rfl rfl (by simp [witMLR]) rfl (by simp [witMLR, witU, Complex.normSq_apply]; norm_num)
    rw [isPosDefSPAMessages_def]; intro _ _; exact ⟨hL, hR, hL, hLR⟩
  have hmHerm : IsHermitianSPAMessages witMessages := by
    have hpsd' := (isPosDefSPAMessages_def witMessages).mp hpsd
    rw [isHermitianSPAMessages_def]; intro i j
    exact ⟨(hpsd' i j).1.isHermitian, (hpsd' i j).2.1.isHermitian,
      (hpsd' i j).2.2.1.isHermitian, (hpsd' i j).2.2.2.isHermitian⟩
  have hfp : IsSPAFixedPoint witTheta 0 witMessages := by
    rw [isSPAFixedPoint_def]
    refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun _ _ => 1,
      fun _ _ => ⟨one_ne_zero, one_ne_zero, one_ne_zero, one_ne_zero⟩, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases j <;> refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
        simp [witMessages, witML, Fin.sum_univ_two]
    · intro i j
      fin_cases i <;> refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
        simp [witMessages, witMR, witMLR, spaRightCheckUpdate_def, Fin.sum_univ_two]
    · intro i j
      refine matrix_fin2_ext ?_ ?_ ?_ ?_
      · simp [witMessages, witML, witMLR, witTheta, spaEdgeUpdateLeft_def, hadamardMul_apply]
      · simp only [witMessages, witML, witMLR, witTheta, spaEdgeUpdateLeft_def, hadamardMul_apply,
          Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          deEdgeWeightMat_zero_one, RCLike.star_def, one_div]
        calc (2⁻¹ : ℂ) = (witU * (starRingEnd ℂ) witU) / 2 := by rw [hu_conj]; norm_num
          _ = (starRingEnd ℂ) witU * (witU / 2) := by ring
      · simp only [witMessages, witML, witMLR, witTheta, spaEdgeUpdateLeft_def, hadamardMul_apply,
          Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          deEdgeWeightMat_one_zero, one_div]
        calc (2⁻¹ : ℂ) = (witU * (starRingEnd ℂ) witU) / 2 := by rw [hu_conj]; norm_num
          _ = witU * ((starRingEnd ℂ) witU / 2) := by ring
      · simp only [witMessages, witML, witMLR, witTheta, spaEdgeUpdateLeft_def, hadamardMul_apply,
          Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_fin_one,
          deEdgeWeightMat_one_one, RCLike.star_def, Complex.ofReal_zero, add_zero, mul_one]
        exact hu_conj.symm
    · intro i j
      refine matrix_fin2_ext ?_ ?_ ?_ ?_
      · simp [witMessages, witML, witMR, witTheta, spaEdgeUpdateRight_def, hadamardMul_apply]
      · simp only [witMessages, witML, witMR, witTheta, spaEdgeUpdateRight_def, hadamardMul_apply,
          Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          deEdgeWeightMat_zero_one, RCLike.star_def, one_div]
        ring
      · simp only [witMessages, witML, witMR, witTheta, spaEdgeUpdateRight_def, hadamardMul_apply,
          Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          deEdgeWeightMat_one_zero, one_div]
        ring
      · simp only [witMessages, witML, witMR, witTheta, spaEdgeUpdateRight_def, hadamardMul_apply,
          Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_fin_one,
          deEdgeWeightMat_one_one, RCLike.star_def, Complex.ofReal_zero, add_zero, mul_one]
        exact hu_conj.symm
  have h1 : (starRingEnd ℂ witU / 2) * (witU / 2) = 1 / 4 := by
    calc (starRingEnd ℂ witU / 2) * (witU / 2) = (witU * starRingEnd ℂ witU) / 4 := by ring
      _ = 1 / 4 := by rw [hu_conj]
  have h2 : (witU / 2) * (starRingEnd ℂ witU / 2) = 1 / 4 := by rw [mul_comm, h1]
  have h3 : (starRingEnd ℂ witU * 2⁻¹ * (witU / 2)) = 1 / 4 := by
    calc starRingEnd ℂ witU * 2⁻¹ * (witU / 2) = (witU * starRingEnd ℂ witU) / 4 := by ring
      _ = 1 / 4 := by rw [hu_conj]
  have h4 : (witU * 2⁻¹ * (starRingEnd ℂ witU / 2)) = 1 / 4 := by
    calc witU * 2⁻¹ * (starRingEnd ℂ witU / 2) = (witU * starRingEnd ℂ witU) / 4 := by ring
      _ = 1 / 4 := by rw [hu_conj]
  have hsumL : ∀ i : Fin 2, entrySum (spaUnnormLeftBelief witMessages i) = (5 / 2 : ℂ) :=
    fun i => by
    rw [entrySum_eq_sum]
    simp [spaUnnormLeftBelief_apply, witMessages, witML, Fin.sum_univ_two, Fin.prod_univ_two]
    norm_num
  have hsumR : ∀ j : Fin 2, entrySum (spaUnnormRightBelief witMessages j) = (5 / 2 : ℂ) :=
    fun j => by
      rw [entrySum_eq_sum]
      simp only [spaUnnormRightBelief_apply, witMessages, witMR, Fin.sum_univ_two,
        Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.star_def,
        mul_one]
      rw [h1, h2]; norm_num
  have hsumE : ∀ i j : Fin 2,
      entrySum (spaUnnormEdgeBelief witTheta 0 witMessages i j) = (5 / 2 : ℂ) := fun i j => by
    rw [entrySum_eq_sum]
    simp only [spaUnnormEdgeBelief_def, witMessages, witML, witMLR, witTheta, Fin.sum_univ_two,
      Fin.isValue, Matrix.zero_apply, hadamardMul_apply, deEdgeWeightMat_zero_zero,
      deEdgeWeightMat_zero_one, deEdgeWeightMat_one_zero, deEdgeWeightMat_one_one,
      Complex.ofReal_zero, add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.star_def, mul_one, one_div]
    rw [h3, h4, hu_conj]; norm_num
  have hden : SPAMessagesNonzeroDenom witTheta witMessages :=
    (spaMessagesNonzeroDenom_def witTheta witMessages).mpr
      ⟨fun i => by rw [hsumL i]; norm_num, fun j => by rw [hsumR j]; norm_num,
        fun i j => by rw [hsumE i j]; norm_num⟩
  have hpoly : spaFixedPointBelief witTheta 0 witMessages ∈ beliefPolytope 2 := by
    have hpsd' := (isPosDefSPAMessages_def witMessages).mp hpsd
    have hden' := (spaMessagesNonzeroDenom_def witTheta witMessages).mp hden
    exact spaFixedPointBelief_mem_beliefPolytope hfp (fun _ _ => le_rfl)
      (fun i j => (hpsd' i j).1.posSemidef) (fun i j => (hpsd' i j).2.1.posSemidef)
      (fun i j => (hpsd' i j).2.2.1.posSemidef) (fun i j => (hpsd' i j).2.2.2.posSemidef)
      hden'.1 hden'.2.1 hden'.2.2
  have hbel_eq :
      spaFixedPointBelief witTheta 0 witMessages =
        { bL := fun _ => ![![(2 / 5 : ℂ), (1 / 10 : ℂ)], ![(1 / 10 : ℂ), (2 / 5 : ℂ)]]
          bR := fun _ => ![![(2 / 5 : ℂ), (1 / 10 : ℂ)], ![(1 / 10 : ℂ), (2 / 5 : ℂ)]]
          bE := fun _ _ => ![![(2 / 5 : ℂ), (1 / 10 : ℂ)], ![(1 / 10 : ℂ), (2 / 5 : ℂ)]] } := by
    refine PseudoBelief.ext ?_ ?_ ?_
    · ext i x y
      rw [spaFixedPointBelief_bL, spaLeftBelief_def, hsumL i]
      fin_cases x <;> fin_cases y <;>
        simp [spaUnnormLeftBelief_apply, witMessages, witML, Fin.prod_univ_two] <;> norm_num
    · ext j x y
      rw [spaFixedPointBelief_bR, spaRightBelief_def, hsumR j]
      fin_cases x <;> fin_cases y
      · simp [spaUnnormRightBelief_apply, witMessages, witMR, Fin.prod_univ_two]
      · simp only [spaUnnormRightBelief_apply, witMessages, witMR, Fin.prod_univ_two, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, ↓reduceIte, zero_ne_one,
          one_ne_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.star_def]
        rw [h2]; norm_num
      · simp only [spaUnnormRightBelief_apply, witMessages, witMR, Fin.prod_univ_two, Fin.isValue,
          Fin.mk_one, Fin.zero_eta, Matrix.smul_apply, smul_eq_mul, zero_ne_one, ↓reduceIte,
          one_ne_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.star_def]
        rw [h1]; norm_num
      · simp [spaUnnormRightBelief_apply, witMessages, witMR, Fin.prod_univ_two]
    · ext i j x x'
      rw [spaFixedPointBelief_bE, spaEdgeBelief_def, hsumE i j]
      fin_cases x <;> fin_cases x'
      · simp [spaUnnormEdgeBelief_def, witMessages, witML, witMLR, witTheta]
      · simp only [spaUnnormEdgeBelief_def, witMessages, witML, witMLR, witTheta, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
          hadamardMul_apply, deEdgeWeightMat_zero_one, RCLike.star_def, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_div]
        calc (5 / 2 : ℂ)⁻¹ * ((starRingEnd ℂ) witU * 2⁻¹ * (witU / 2))
              = (witU * starRingEnd ℂ witU) / 10 := by ring
          _ = 10⁻¹ := by rw [hu_conj]; norm_num
      · simp only [spaUnnormEdgeBelief_def, witMessages, witML, witMLR, witTheta, Fin.isValue,
          Fin.mk_one, Fin.zero_eta, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
          hadamardMul_apply, deEdgeWeightMat_one_zero, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_div]
        calc (5 / 2 : ℂ)⁻¹ * (witU * 2⁻¹ * ((starRingEnd ℂ) witU / 2))
              = (witU * starRingEnd ℂ witU) / 10 := by ring
          _ = 10⁻¹ := by rw [hu_conj]; norm_num
      · simp only [spaUnnormEdgeBelief_def, witMessages, witML, witMLR, witTheta, Fin.isValue,
          Fin.mk_one, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, hadamardMul_apply,
          deEdgeWeightMat_one_one, RCLike.star_def, Complex.ofReal_zero, add_zero, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
        rw [hu_conj]; norm_num
  have hBmat : Matrix.PosDef
      (![![(2 / 5 : ℂ), (1 / 10 : ℂ)], ![(1 / 10 : ℂ), (2 / 5 : ℂ)]] :
        Matrix (Fin 2) (Fin 2) ℂ) := by
    have hsm : (![![(2 / 5 : ℂ), (1 / 10 : ℂ)], ![(1 / 10 : ℂ), (2 / 5 : ℂ)]] :
        Matrix (Fin 2) (Fin 2) ℂ) =
        (2 / 5 : ℝ) • (![![(1 : ℂ), (1 / 4 : ℂ)], ![(1 / 4 : ℂ), 1]] :
          Matrix (Fin 2) (Fin 2) ℂ) := by
      refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [Complex.real_smul] <;> norm_num
    rw [hsm]
    exact (posDef_fin2_of_unit_diag _ rfl rfl (by simp) rfl (by simp; norm_num)).smul (by norm_num)
  have hβint : IsInteriorBelief (spaFixedPointBelief witTheta 0 witMessages) := by
    rw [isInteriorBelief_def]
    refine ⟨hpoly, fun i => ?_, fun j => ?_, fun i j => ?_⟩ <;> rw [hbel_eq] <;> exact hBmat
  have hβcut : BeliefInSlitPlane (spaFixedPointBelief witTheta 0 witMessages) := by
    rw [hbel_eq, beliefInSlitPlane_def]
    refine ⟨fun i l k => ?_, fun j l k => ?_, fun i j x x' => ?_⟩ <;>
      rw [Complex.slitPlane_eq_union] <;> left
    · fin_cases l <;> fin_cases k <;> simp
    · fin_cases l <;> fin_cases k <;> simp
    · fin_cases x <;> fin_cases x' <;> simp
  have harg_u : |witU.arg| < Real.pi / 2 := by
    rw [Complex.abs_arg_lt_pi_div_two_iff]; left; simp [witU]
  have harg_ustar : |(star witU).arg| < Real.pi / 2 := by
    rw [Complex.abs_arg_lt_pi_div_two_iff]; left; simp [witU]
  have harg_mR : ∀ x x' : Fin 2, |(witMR x x').arg| < Real.pi / 2 := fun x x' => by
    fin_cases x <;> fin_cases x' <;>
      rw [Complex.abs_arg_lt_pi_div_two_iff] <;> left <;> simp [witMR, witU]
  have hlog : SPAMessagesLogCompatible witTheta witMessages := by
    refine spaMessagesLogCompatible_of_arg_bounds hθcut hmcut
      (fun i => by rw [hsumL i]; norm_num)
      (fun j => by rw [hsumR j]; norm_num)
      (fun i l k => ?_) (fun j l k => ?_) (fun i j x x' => ?_)
    · have hml_arg : ∀ x x' : Fin 2, (witML x x').arg = 0 := fun x x' => by
        fin_cases x <;> fin_cases x' <;> simp [witML, Complex.arg_eq_zero_iff]
      have hz : ∀ j' : Fin 2,
          (witMessages.muLeftL i j' (if j' = l then 1 else 0) (if j' = k then 1 else 0)).arg =
            0 := fun j' => hml_arg _ _
      simp only [hz, abs_zero, Finset.sum_const_zero]; exact Real.pi_pos
    · rw [Fin.sum_univ_two]
      have hi0 := harg_mR (if (0 : Fin 2) = l then 1 else 0) (if (0 : Fin 2) = k then 1 else 0)
      have hi1 := harg_mR (if (1 : Fin 2) = l then 1 else 0) (if (1 : Fin 2) = k then 1 else 0)
      simpa [witMessages] using add_lt_add hi0 hi1
    · fin_cases x <;> fin_cases x'
      · simp only [witMessages, witML, witMR, witTheta, Fin.isValue, Fin.zero_eta,
          deEdgeWeightMat_zero_zero, Complex.arg_one, abs_zero, Matrix.of_apply,
          Matrix.cons_val_zero, zero_add]
        exact Real.pi_pos
      · simp only [witMessages, witML, witMR, witTheta, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          deEdgeWeightMat_zero_one, RCLike.star_def, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, one_div]
        have harg0 : |(witMR 0 1).arg| < Real.pi / 2 := harg_mR 0 1
        simp only [witMR, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Complex.star_def] at harg0
        have harg_s : |((starRingEnd ℂ) witU).arg| < Real.pi / 2 := by
          simpa [Complex.star_def] using harg_ustar
        have harg_half : |(2⁻¹ : ℂ).arg| = 0 := by simp
        rw [harg_half, add_zero]
        linarith
      · simp only [witMessages, witML, witMR, witTheta, Fin.isValue, Fin.mk_one, Fin.zero_eta,
          deEdgeWeightMat_one_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, one_div]
        have harg1 : |(witMR 1 0).arg| < Real.pi / 2 := harg_mR 1 0
        simp only [witMR, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at harg1
        have harg_half : |(2⁻¹ : ℂ).arg| = 0 := by simp
        rw [harg_half, add_zero]
        linarith
      · simp only [witMessages, witML, witMR, witTheta, Fin.isValue, Fin.mk_one,
          deEdgeWeightMat_one_one, RCLike.star_def, Complex.ofReal_zero, add_zero, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.arg_one, abs_zero]
        have h1 : (witU * starRingEnd ℂ witU).arg = 0 := by rw [hu_conj]; simp
        rw [h1, abs_zero]
        exact Real.pi_pos
  exact ⟨witTheta, witMessages, hθcut, hfp, hnd, hmHerm, hpsd, hmcut, hden, hlog,
    hβint, hβcut, spaFixedPoint_to_betheStationaryPoint hθcut hfp hmHerm hmcut hden
      hβint hβcut hlog⟩

end

end Papers.arxiv_2601_18232
