module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiheng Zhang and Jingwei Hu, "A Separable and Asymptotic-Preserving Dynamical Low-Rank Method
for the Vlasov-Poisson-Fokker-Planck System", arXiv:2601.11900, DOI 10.1051/m2an/2026047,
https://arxiv.org/abs/2601.11900. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2601_11900.TimeSchemes
public import Papers.arxiv_2601_11900.AsymptoticPreserving

/-!
# End-to-End Asymptotic-Preserving Theorems for Algorithm 1

This module composes the first-order low-rank IMEX scheme (`IsImex1Stages`, `IsImex1Step`) from
`Papers.arxiv_2601_11900.TimeSchemes` with the Section 5.3 asymptotic-preserving estimates
(`ap_residual_and_distance_bounds`, `ap_strong_of_const_field`) from
`Papers.arxiv_2601_11900.AsymptoticPreserving` under standard Lean axioms, and provides a
concrete `smallTestGrid` witness inhabiting `IsImex1Stages`, `IsImex1Step`, `IsImex2Step`, and
`SmallFluctRegime`.

## Main declarations

* `imex1Stages_asymptotic_preserving`: end-to-end AP residual and equilibrium-distance bounds for
  explicit Algorithm 1 stages `(K1, S1, LNext)` satisfying `IsImex1Stages` and
  `SmallFluctRegime G ENext`.
* `imex1_asymptotic_preserving`: end-to-end AP theorem for `IsImex1Step`, exhibiting stages
  `(K1, S1, LNext)` tied back to `IsImex1Stages` together with the residual and distance bounds.
* `imex1Stages_strong_ap_of_const_field`: explicit-stage specialization yielding `O(ε)` strong AP
  bounds for spatially constant electric fields.
* `imex1_strong_ap_of_const_field`: `IsImex1Step` specialization tying `(K1, S1, LNext)` to
  `IsImex1Stages` together with the constant-field `O(ε)` strong AP bounds.
* `imex1_step_witness`: concrete `smallTestGrid` (`4 × 4`) inhabitation of positivity,
  `IsImex1Stages`, `IsImex1Step`, `IsImex2Step`, and `SmallFluctRegime`.

## Source correspondence

* `revised.tex` (`arXiv:2601.11900v2`):
  * Algorithm 1 +  (`\eqref{eq:residual_bound}`,
    `\eqref{eq:distance_bound}`): `imex1Stages_asymptotic_preserving`,
    `imex1_asymptotic_preserving`.
  * Section 5.3 constant-field remark (lines 772–774): `imex1Stages_strong_ap_of_const_field`,
    `imex1_strong_ap_of_const_field`.
  * Non-vacuity witness on `smallTestGrid`: `imex1_step_witness`.
-/

public section

namespace Papers.arxiv_2601_11900

open scoped BigOperators Matrix Papers.arxiv_2601_11900

/-- **End-to-end asymptotic-preserving theorem for explicit stages of Algorithm 1**
( combined with ): given explicit intermediate
stages `(K1, S1, LNext)` satisfying `IsImex1Stages` with `0 < eps` and `SmallFluctRegime G ENext`,
the post-S-step state `f2 = XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ`
and its L-step residual `GNext := lStepResidual G dt XNext f2 fNext` control both the discrete
Fokker--Planck residual `‖ℒ_h^{n+1}(f^{n+1})‖_{xv}^h` (`\eqref{eq:residual_bound}`) and the
distance to local equilibrium `‖f^{n+1} - ρ^{n+1} M^{n+1}‖_{xv}^h`
(`\eqref{eq:distance_bound}`). -/
theorem imex1Stages_asymptotic_preserving {r : ℕ} {G : PhaseGrid1D1V} {dt eps : ℝ} (heps : 0 < eps)
    {eta : Fin G.Nx → ℝ}
    {XCurr : Matrix (Fin G.Nx) (Fin r) ℝ} {SCurr : Matrix (Fin r) (Fin r) ℝ}
    {VCurr : Matrix (Fin G.Nv) (Fin r) ℝ}
    {phiNext : ZMod G.Nx → ℝ} {ENext : Fin G.Nx → ℝ}
    {K1 : Matrix (Fin G.Nx) (Fin r) ℝ} {S1 : Matrix (Fin r) (Fin r) ℝ}
    {LNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    {XNext : Matrix (Fin G.Nx) (Fin r) ℝ} {SNext : Matrix (Fin r) (Fin r) ℝ}
    {VNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    (hstep :
      IsImex1Stages G dt eps eta XCurr SCurr VCurr phiNext ENext K1 S1 LNext XNext SNext VNext)
    (hReg : SmallFluctRegime G ENext) :
    let fNext := lowRankAnsatz XNext SNext VNext
    let f2 := XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ
    let GNext := lStepResidual G dt XNext f2 fNext
    normXV (gridStepX G) (gridStepV G) (fpOp G ENext fNext) ≤
        apAmpFactor G ENext *
          (eps * normXV (gridStepX G) (gridStepV G) GNext +
            fluctuationBoundConst G ENext * maxwellianNodalMax G ENext *
              Real.sqrt (velLength G) *
              normX (gridStepX G) (densityVec (gridStepV G) fNext)) ∧
      normXV (gridStepX G) (gridStepV G) (microMacroFluct G ENext fNext) ≤
        (maxwellianNodalMax G ENext / coercivityConst G ENext) *
          apAmpFactor G ENext *
          (eps * normXV (gridStepX G) (gridStepV G) GNext +
            fluctuationBoundConst G ENext * maxwellianNodalMax G ENext *
              Real.sqrt (velLength G) *
              normX (gridStepX G) (densityVec (gridStepV G) fNext)) := by
  obtain ⟨hX, _, hf, _, hfp⟩ := projX_mul_fpOp_of_isImex1Stages heps.ne' hstep
  have hprojEq :
      projX (gridStepX G) XNext * fpOp G ENext (lowRankAnsatz XNext SNext VNext) =
        eps • lStepResidual G dt XNext
          (XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ)
          (lowRankAnsatz XNext SNext VNext) := by
    rw [lStepResidual_def]
    exact hfp
  exact ap_residual_and_distance_bounds G ENext hX hReg heps.le hf hprojEq

/-- **End-to-end asymptotic-preserving theorem for the first-order low-rank IMEX scheme**
(Algorithm 1 /  combined with ): for any
`IsImex1Step` transition with `0 < eps` whose updated electric field `ENext` satisfies
`SmallFluctRegime G ENext`, there exist intermediate stages `(K1, S1, LNext)` satisfying
`IsImex1Stages` whose post-S-step state
`f2 = XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ` and L-step residual
`GNext := lStepResidual G dt XNext f2 fNext` control both the discrete Fokker--Planck residual
`‖ℒ_h^{n+1}(f^{n+1})‖_{xv}^h` (`\eqref{eq:residual_bound}`) and the distance to local equilibrium
`‖f^{n+1} - ρ^{n+1} M^{n+1}‖_{xv}^h` (`\eqref{eq:distance_bound}`). -/
theorem imex1_asymptotic_preserving {r : ℕ} {G : PhaseGrid1D1V} {dt eps : ℝ} (heps : 0 < eps)
    {eta : Fin G.Nx → ℝ}
    {XCurr : Matrix (Fin G.Nx) (Fin r) ℝ} {SCurr : Matrix (Fin r) (Fin r) ℝ}
    {VCurr : Matrix (Fin G.Nv) (Fin r) ℝ}
    {phiNext : ZMod G.Nx → ℝ} {ENext : Fin G.Nx → ℝ}
    {XNext : Matrix (Fin G.Nx) (Fin r) ℝ} {SNext : Matrix (Fin r) (Fin r) ℝ}
    {VNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    (hstep : IsImex1Step G dt eps eta XCurr SCurr VCurr phiNext ENext XNext SNext VNext)
    (hReg : SmallFluctRegime G ENext) :
    let fNext := lowRankAnsatz XNext SNext VNext
    ∃ (K1 : Matrix (Fin G.Nx) (Fin r) ℝ) (S1 : Matrix (Fin r) (Fin r) ℝ)
      (LNext : Matrix (Fin G.Nv) (Fin r) ℝ),
      IsImex1Stages G dt eps eta XCurr SCurr VCurr phiNext ENext K1 S1 LNext
          XNext SNext VNext ∧
        let f2 := XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ
        let GNext := lStepResidual G dt XNext f2 fNext
        normXV (gridStepX G) (gridStepV G) (fpOp G ENext fNext) ≤
            apAmpFactor G ENext *
              (eps * normXV (gridStepX G) (gridStepV G) GNext +
                fluctuationBoundConst G ENext * maxwellianNodalMax G ENext *
                  Real.sqrt (velLength G) *
                  normX (gridStepX G) (densityVec (gridStepV G) fNext)) ∧
          normXV (gridStepX G) (gridStepV G) (microMacroFluct G ENext fNext) ≤
            (maxwellianNodalMax G ENext / coercivityConst G ENext) *
              apAmpFactor G ENext *
              (eps * normXV (gridStepX G) (gridStepV G) GNext +
                fluctuationBoundConst G ENext * maxwellianNodalMax G ENext *
                  Real.sqrt (velLength G) *
                  normX (gridStepX G) (densityVec (gridStepV G) fNext)) := by
  obtain ⟨K1, S1, LNext, hstages⟩ :=
    (isImex1Step_def G dt eps eta XCurr SCurr VCurr phiNext ENext XNext SNext VNext).mp hstep
  exact ⟨K1, S1, LNext, hstages, imex1Stages_asymptotic_preserving heps hstages hReg⟩

/-- **Explicit-stage strong AP specialization for spatially constant electric fields**
(Algorithm 1 /  + Section 5.3 remark): given explicit intermediate
stages `(K1, S1, LNext)` satisfying `IsImex1Stages` when `ENext p = E₀` for all `p`, the
post-S-step state `f2 = XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ` yields
`O(ε)` bounds on both the Fokker--Planck residual and the equilibrium distance with `κ_h = 0` and
`Θ = 1`. -/
theorem imex1Stages_strong_ap_of_const_field {r : ℕ} {G : PhaseGrid1D1V} {dt eps : ℝ}
    (heps : 0 < eps) {eta : Fin G.Nx → ℝ}
    {XCurr : Matrix (Fin G.Nx) (Fin r) ℝ} {SCurr : Matrix (Fin r) (Fin r) ℝ}
    {VCurr : Matrix (Fin G.Nv) (Fin r) ℝ}
    {phiNext : ZMod G.Nx → ℝ} {ENext : Fin G.Nx → ℝ} {E₀ : ℝ} (hE : ∀ p, ENext p = E₀)
    {K1 : Matrix (Fin G.Nx) (Fin r) ℝ} {S1 : Matrix (Fin r) (Fin r) ℝ}
    {LNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    {XNext : Matrix (Fin G.Nx) (Fin r) ℝ} {SNext : Matrix (Fin r) (Fin r) ℝ}
    {VNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    (hstep :
      IsImex1Stages G dt eps eta XCurr SCurr VCurr phiNext ENext K1 S1 LNext XNext SNext VNext) :
    let fNext := lowRankAnsatz XNext SNext VNext
    let f2 := XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ
    let GNext := lStepResidual G dt XNext f2 fNext
    normXV (gridStepX G) (gridStepV G) (fpOp G ENext fNext) ≤
        eps * normXV (gridStepX G) (gridStepV G) GNext ∧
      normXV (gridStepX G) (gridStepV G) (microMacroFluct G ENext fNext) ≤
        (maxwellianNodalMax G ENext / coercivityConst G ENext) *
          (eps * normXV (gridStepX G) (gridStepV G) GNext) := by
  obtain ⟨hX, _, hf, _, hfp⟩ := projX_mul_fpOp_of_isImex1Stages heps.ne' hstep
  have hprojEq :
      projX (gridStepX G) XNext * fpOp G ENext (lowRankAnsatz XNext SNext VNext) =
        eps • lStepResidual G dt XNext
          (XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ)
          (lowRankAnsatz XNext SNext VNext) := by
    rw [lStepResidual_def]
    exact hfp
  exact ap_strong_of_const_field G ENext hE hX heps.le hf hprojEq

/-- **End-to-end strong AP specialization for spatially constant electric fields**
(Algorithm 1 /  + Section 5.3 remark): when `ENext p = E₀` for all `p`,
there exist intermediate stages `(K1, S1, LNext)` satisfying `IsImex1Stages` whose post-S-step
state `f2 = XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ` yields `O(ε)`
bounds on both the Fokker--Planck residual and the equilibrium distance with `κ_h = 0` and
`Θ = 1`. -/
theorem imex1_strong_ap_of_const_field {r : ℕ} {G : PhaseGrid1D1V} {dt eps : ℝ} (heps : 0 < eps)
    {eta : Fin G.Nx → ℝ}
    {XCurr : Matrix (Fin G.Nx) (Fin r) ℝ} {SCurr : Matrix (Fin r) (Fin r) ℝ}
    {VCurr : Matrix (Fin G.Nv) (Fin r) ℝ}
    {phiNext : ZMod G.Nx → ℝ} {ENext : Fin G.Nx → ℝ} {E₀ : ℝ} (hE : ∀ p, ENext p = E₀)
    {XNext : Matrix (Fin G.Nx) (Fin r) ℝ} {SNext : Matrix (Fin r) (Fin r) ℝ}
    {VNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    (hstep : IsImex1Step G dt eps eta XCurr SCurr VCurr phiNext ENext XNext SNext VNext) :
    let fNext := lowRankAnsatz XNext SNext VNext
    ∃ (K1 : Matrix (Fin G.Nx) (Fin r) ℝ) (S1 : Matrix (Fin r) (Fin r) ℝ)
      (LNext : Matrix (Fin G.Nv) (Fin r) ℝ),
      IsImex1Stages G dt eps eta XCurr SCurr VCurr phiNext ENext K1 S1 LNext
          XNext SNext VNext ∧
        let f2 := XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ
        let GNext := lStepResidual G dt XNext f2 fNext
        normXV (gridStepX G) (gridStepV G) (fpOp G ENext fNext) ≤
            eps * normXV (gridStepX G) (gridStepV G) GNext ∧
          normXV (gridStepX G) (gridStepV G) (microMacroFluct G ENext fNext) ≤
            (maxwellianNodalMax G ENext / coercivityConst G ENext) *
              (eps * normXV (gridStepX G) (gridStepV G) GNext) := by
  obtain ⟨K1, S1, LNext, hstages⟩ :=
    (isImex1Step_def G dt eps eta XCurr SCurr VCurr phiNext ENext XNext SNext VNext).mp hstep
  exact ⟨K1, S1, LNext, hstages, imex1Stages_strong_ap_of_const_field heps hE hstages⟩

/-- **Concrete inhabitation of `IsImex1Stages`, `IsImex1Step`, `IsImex2Step`, and the
end-to-end AP theorems** on `smallTestGrid` (`4 × 4` on `[0, 1] × [-6, 6]`) with strictly
positive Maxwellian data. -/
theorem imex1_step_witness :
    let G := smallTestGrid
    let E0 : Fin G.Nx → ℝ := 0
    let mNorm := normV (gridStepV G) (discreteMaxwellian G E0 0)
    let X : Matrix (Fin G.Nx) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ mNorm
    let V : Matrix (Fin G.Nv) (Fin 1) ℝ :=
      Matrix.of fun q _ ↦ discreteMaxwellian G E0 0 q / mNorm
    let eta : Fin G.Nx → ℝ := fun _ ↦ 1
    (∀ p q, 0 < lowRankAnsatz X S V p q) ∧
      IsImex1Stages G (1 / 10) (1 / 100) eta X S V 0 E0 (X * S) S (V * Sᵀ) X S V ∧
      IsImex1Step G (1 / 10) (1 / 100) eta X S V 0 E0 X S V ∧
      IsImex2Step G (1 / 10) (1 / 100) eta E0 X S V 0 E0 X S V 0 E0 X S V ∧
      SmallFluctRegime G E0 := by
  intro G E0 mNorm X S V eta
  have hdx : gridStepX G = 1 / 4 := by
    rw [gridStepX_def]
    change (1 - 0 : ℝ) / (4 : ℕ) = 1 / 4
    norm_num
  have hdv := dv_pos G
  have hmNorm_pos : 0 < mNorm := by
    change 0 < normV (gridStepV G) (discreteMaxwellian G E0 0)
    rw [normV_def, Matrix.qNorm_def, Real.sqrt_pos, ← normSqV_def, normSqV_eq_innerV, innerV_apply]
    refine Finset.sum_pos' (fun q _ ↦
      mul_nonneg (mul_self_nonneg _) hdv.le) ⟨0, Finset.mem_univ _, ?_⟩
    have hM0 := discreteMaxwellian_pos G E0 0 0
    positivity
  have hX : IsXOrthonormal (gridStepX G) X := by
    rw [isXOrthonormal_iff_innerX]
    intro i i'
    have hi : i = 0 := Subsingleton.elim i 0
    have hi' : i' = 0 := Subsingleton.elim i' 0
    subst hi hi'
    rw [innerX_apply, hdx]
    change ∑ _p : Fin 4, (1 : ℝ) * 1 * (1 / 4) = if (0 : Fin 1) = 0 then 1 else 0
    rw [Fin.sum_univ_four]
    norm_num
  have hV : IsVOrthonormal (gridStepV G) V := by
    rw [isVOrthonormal_iff_innerV]
    intro j j'
    have hj : j = 0 := Subsingleton.elim j 0
    have hj' : j' = 0 := Subsingleton.elim j' 0
    subst hj hj'
    rw [innerV_apply]
    simp only [↓reduceIte, V, Matrix.of_apply]
    have hsum :
        (∑ q : Fin G.Nv,
            (discreteMaxwellian G E0 0 q / mNorm) *
              (discreteMaxwellian G E0 0 q / mNorm) * gridStepV G) =
          normSqV (gridStepV G) (discreteMaxwellian G E0 0) / mNorm ^ 2 := by
      rw [normSqV_eq_innerV, innerV_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    have hmNorm_sq : mNorm ^ 2 = normSqV (gridStepV G) (discreteMaxwellian G E0 0) :=
      normV_sq hdv.le _
    rw [hsum, ← hmNorm_sq, div_self (sq_pos_of_pos hmNorm_pos).ne']
  have hM_indep (p : Fin G.Nx) (q : Fin G.Nv) :
      discreteMaxwellian G E0 p q = discreteMaxwellian G E0 0 q := by
    rw [discreteMaxwellian_def, discreteMaxwellian_def]
    have hp : E0 p = 0 := rfl
    have h0 : E0 0 = 0 := rfl
    simp only [hp, h0]
  have hf_eq (p : Fin G.Nx) (q : Fin G.Nv) :
      lowRankAnsatz X S V p q = discreteMaxwellian G E0 p q := by
    rw [lowRankAnsatz_apply, Fin.sum_univ_one, Fin.sum_univ_one]
    change 1 * mNorm * (discreteMaxwellian G E0 0 q / mNorm) = discreteMaxwellian G E0 p q
    rw [one_mul, mul_div_cancel₀ _ hmNorm_pos.ne', hM_indep p q]
  have hf_pos : ∀ p q, 0 < lowRankAnsatz X S V p q := fun p q ↦ by
    rw [hf_eq p q]
    exact discreteMaxwellian_pos G E0 p q
  have hupw : upwindAdvection1D1V G (lowRankAnsatz X S V) = 0 := by
    ext p q
    rw [upwindAdvection1D1V_apply, Matrix.zero_apply, hf_eq, hf_eq, hf_eq,
      hM_indep p q, hM_indep (periodicPrev G.Nx p) q, hM_indep (periodicNext G.Nx p) q]
    simp only [sub_self, mul_zero, neg_zero, add_zero, zero_div]
  have hfp : fpOp G E0 (lowRankAnsatz X S V) = 0 := by
    rw [fpOp_def]
    exact fpOpOfProfile_eq_zero_of_mul_eq (gridStepV G)
      (fun p q ↦ (discreteMaxwellian_pos G E0 p q).ne') fun p q ↦ by
        rw [hf_eq p q, one_mul]
  have hKV : X * S * Vᵀ = lowRankAnsatz X S V := (lowRankAnsatz_def X S V).symm
  have hXL : X * (V * Sᵀ)ᵀ = lowRankAnsatz X S V := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      ← lowRankAnsatz_def]
  have hS_ut : S.IsUpperTriangular := by
    intro i j hij
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    exact absurd rfl hij.ne
  have hST_ut : Sᵀ.IsUpperTriangular := by
    intro i j hij
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    exact absurd rfl hij.ne
  have hS_nn : ∀ j : Fin 1, 0 ≤ S j j := fun _ ↦ hmNorm_pos.le
  have himex1Stages (dt' : ℝ) :
      IsImex1Stages G dt' (1 / 100) eta X S V 0 E0 (X * S) S (V * Sᵀ) X S V := by
    rw [isImex1Stages_def]
    refine ⟨?_, ?_, ?_, hX, hS_ut, hS_nn, rfl, ?_, hV, hST_ut, hS_nn, rfl⟩
    · ext i
      rw [Matrix.mulVec_zero, predictedDensity1_apply, hupw]
      have hdv_zero : densityVec (gridStepV G) (0 : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
          ((finToZModEquiv G.Nx).symm i) = 0 := by
        rw [densityVec_apply]
        simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
      have hrho : densityVec (gridStepV G) (lowRankAnsatz X S V)
          ((finToZModEquiv G.Nx).symm i) = 1 := by
        rw [densityVec_def, velInnerMatrix_eq_innerV]
        have hrow : lowRankAnsatz X S V ((finToZModEquiv G.Nx).symm i) =
            discreteMaxwellian G E0 ((finToZModEquiv G.Nx).symm i) :=
          funext fun q ↦ hf_eq _ q
        rw [hrow, innerV_discreteMaxwellian_one]
      rw [hdv_zero, mul_zero, add_zero, hrho]
      change 0 = 1 - eta ((finToZModEquiv G.Nx).symm i)
      simp only [eta, sub_self]
    · ext p
      rw [Function.comp_apply, periodicCentralGrad_apply]
      change (0 : ℝ) = -(0 - 0 : ℝ) / (2 * gridStepX G)
      norm_num
    · rw [isKStepImex1_def]
      intro p j
      rw [hKV, hupw, hfp]
      simp only [sub_self, mul_zero, velInnerMatrix_apply, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
    · have hS2 : sStepForward1 G dt' (1 / 100) E0 X S V = S := by
        ext i j
        rw [sStepForward1_apply, hupw, hfp]
        simp only [innerXV_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
          add_zero, sub_zero]
      rw [isLStepImex1_def, hS2, hXL]
      intro i q
      rw [hupw, hfp]
      simp only [sub_self, mul_zero, spaceInnerMatrix_apply, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
  have himex1 (dt' : ℝ) : IsImex1Step G dt' (1 / 100) eta X S V 0 E0 X S V :=
    (isImex1Step_def G dt' (1 / 100) eta X S V 0 E0 X S V).mpr
      ⟨X * S, S, V * Sᵀ, himex1Stages dt'⟩
  have himex2 : IsImex2Step G (1 / 10) (1 / 100) eta E0 X S V 0 E0 X S V 0 E0 X S V := by
    rw [isImex2Step_def]
    refine ⟨himex1 ((1 / 10 : ℝ) / 2), ?_, ?_,
      X * S, X * S, X, S, S, S, S, S, S, V * Sᵀ, V * Sᵀ, X * S, X * S,
      ?_, hX, hS_ut, hS_nn, rfl, ?_, ?_, hV, hST_ut, hS_nn, rfl,
      ?_, ?_, hX, hS_ut, hS_nn, rfl⟩
    · ext i
      rw [Matrix.mulVec_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hupw]
      have hdv_zero : densityVec (gridStepV G) (0 : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
          ((finToZModEquiv G.Nx).symm i) = 0 := by
        rw [densityVec_apply]
        simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
      have hrho : densityVec (gridStepV G) (lowRankAnsatz X S V)
          ((finToZModEquiv G.Nx).symm i) = 1 := by
        rw [densityVec_def, velInnerMatrix_eq_innerV]
        have hrow : lowRankAnsatz X S V ((finToZModEquiv G.Nx).symm i) =
            discreteMaxwellian G E0 ((finToZModEquiv G.Nx).symm i) :=
          funext fun q ↦ hf_eq _ q
        rw [hrow, innerV_discreteMaxwellian_one]
      rw [hdv_zero, mul_zero, add_zero, hrho]
      change 0 = 1 - eta ((finToZModEquiv G.Nx).symm i)
      simp only [eta, sub_self]
    · ext p
      rw [Function.comp_apply, periodicCentralGrad_apply]
      change (0 : ℝ) = -(0 - 0 : ℝ) / (2 * gridStepX G)
      norm_num
    · rw [isKStepImex2_def]
      refine ⟨fun p j ↦ ?_, fun p j ↦ ?_⟩ <;>
        · rw [hKV, hupw, hfp]
          simp only [sub_self, mul_zero, velInnerMatrix_apply, add_zero, Matrix.zero_apply,
            zero_mul, Finset.sum_const_zero]
    · rw [isSStepImex2_def, sStepImex2Stage_def]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
        · rw [hupw, hfp]
          simp only [sub_self, mul_zero, add_zero, innerXV_apply, Matrix.zero_apply, zero_mul,
            Finset.sum_const_zero, neg_zero]
    · rw [isLStepImex2_def]
      refine ⟨fun i q ↦ ?_, fun i q ↦ ?_⟩ <;>
        · rw [hXL, hupw, hfp]
          simp only [sub_self, mul_zero, add_zero, spaceInnerMatrix_apply, Matrix.zero_apply,
            zero_mul, Finset.sum_const_zero]
    · rw [isSStepImex2_def, sStepImex2Stage_def]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩ <;>
        · rw [hupw, hfp]
          simp only [sub_self, mul_zero, add_zero, innerXV_apply, Matrix.zero_apply, zero_mul,
            Finset.sum_const_zero, neg_zero]
    · rw [isKStepImex2_def]
      refine ⟨fun p j ↦ ?_, fun p j ↦ ?_⟩ <;>
        · rw [hKV, hupw, hfp]
          simp only [sub_self, mul_zero, velInnerMatrix_apply, add_zero, Matrix.zero_apply,
            zero_mul, Finset.sum_const_zero]
  exact ⟨hf_pos, himex1Stages (1 / 10), himex1 (1 / 10), himex2,
    smallFluctRegime_of_const_field G E0 (E₀ := 0) fun _ ↦ rfl⟩

end Papers.arxiv_2601_11900
