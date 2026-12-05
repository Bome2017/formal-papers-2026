module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kharitenko, "Existence of stable
   Lur'e systems for which the O'Shea-Zames-Falb stability test fails", arXiv:2607.23599,
   https://arxiv.org/abs/2607.23599. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_23599/README.md.
-/

public import Papers.arxiv_2607_23599.HardIQC
public import Papers.arxiv_2607_23599.CertificateData

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# Example 2 and Appendix A Rational Certificate Verification

Formalization of:
1. The discrete-time SISO counterexample plant `G₁(z) = (1.1 z + 0.6) / (z² + 1.8 z + 0.9)` and its
   loop-transformed counterpart `G = G₁ - 1/2` (`mainPlant1`, `mainPlantLoop`), together with
   exact Schur stability verification via Stein's discrete Lyapunov equation.
2. Exact trace-normalized and block-aligned Appendix A rational certificates `(piCertBlockNorm,
   xCertNorm)` for `N = 4`, `κ = 2`: symmetry, `120`-permutation SDP-relaxed copositivity, trace
   `1`, positive definiteness of `xCertNorm`, and negative definiteness of the hard IQC dissipation
   LMI (`neg_hardIQCLMI_mainExample_posDef`).
3. Unconditional robust $\ell^2$-gain stability of `G₁` against `InSlopeClass (2 : WithTop ℝ)`
   (`mainExample_robustlyStable`), proved from well-posedness and the hard IQC loop transform.
4. Disproof showing that placing the unpermuted Appendix A matrix `xCertRaw` into the `(ξ^Ψ, x^G)`
   state ordering of the Section 4 LMI violates negative definiteness
   (`not_posDef_hardIQCLMI_unpermuted`).

## Main declarations

* `Papers.arxiv_2607_23599.mainPlant1`, `Papers.arxiv_2607_23599.mainPlantLoop`,
  `Papers.arxiv_2607_23599.mainPlant1_isSchurStable`,
  `Papers.arxiv_2607_23599.mainPlantLoop_isSchurStable`: Example 2 plants and Schur stability.
* `Papers.arxiv_2607_23599.piCertBlockNorm`, `Papers.arxiv_2607_23599.xCertNorm`,
  `Papers.arxiv_2607_23599.piCertBlockNorm_copositive`,
  `Papers.arxiv_2607_23599.xCertNorm_trace_eq_one`,
  `Papers.arxiv_2607_23599.xCertNorm_posDef`,
  `Papers.arxiv_2607_23599.neg_hardIQCLMI_mainExample_posDef`: normalized, block-aligned
  Appendix A certificates.
* `Papers.arxiv_2607_23599.mainPlant1_isWellPosedFor_coe`,
  `Papers.arxiv_2607_23599.mainExample_loop_robustlyStable`,
  `Papers.arxiv_2607_23599.mainExample_robustlyStable`: unconditional robust stability of
  `mainPlant1` on `(0, 2]` and of `mainPlantLoop` on `(0, ∞)`.
* `Papers.arxiv_2607_23599.xCertRawBlock`,
  `Papers.arxiv_2607_23599.not_posDef_hardIQCLMI_unpermuted`,
  `Papers.arxiv_2607_23599.not_posDef_hardIQCLMI_unpermuted_traceNorm`: Appendix A block-order
  erratum disproofs.

## Source correspondence

Corresponds to Section 4 (Example `\label{ex:mainExample}`) and Appendix A of `counterexample.tex`
(`arXiv:2607.23599`).

## Formalization Notes

* Appendix A (`sec:counterexampleRational`) prints `xCertRaw` with `trace = 638191016 / 100000 ≠ 1`
  (`xCertRaw_trace_ne_one`) and orders rows/columns as `(x^G, ξ^Ψ)` rather than `(ξ^Ψ, x^G)`
  used in the Section 4 product realization (`not_posDef_hardIQCLMI_unpermuted`). Normalizing by
  `638191016 / 100000` and permuting by `[2, 3, 4, 5, 6, 7, 0, 1]` repairs all conditions.
-/

@[expose] public section

open Filter Finset
open scoped Matrix InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2607_23599

/-! ### Section 1: Example 2 plants and Schur stability -/

section MainPlants

/-- State-space realization of the Example 2 plant
$G_1(z) = \frac{1.1 z + 0.6}{z^2 + 1.8 z + 0.9}$ with zero feedthrough `D = 0`. -/
noncomputable def mainPlant1 : SisoSS 2 where
  A := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(9 / 5 : ℝ)
    | 0, 1 => -(9 / 10 : ℝ)
    | 1, 0 => 1
    | 1, 1 => 0
  B := fun i ↦ if i = 0 then 1 else 0
  C := fun i ↦ if i = 0 then (11 / 10 : ℝ) else (3 / 5 : ℝ)
  D := 0

/-- State-space realization of the loop-transformed Example 2 plant
$G(z) = G_1(z) - \frac{1}{2}$ at $\kappa = 2$. -/
noncomputable def mainPlantLoop : SisoSS 2 where
  A := mainPlant1.A
  B := mainPlant1.B
  C := mainPlant1.C
  D := -(1 / 2 : ℝ)

/-- Definitional unfolding of `mainPlant1`. -/
theorem mainPlant1_def : mainPlant1 =
    { A := Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -(9 / 5 : ℝ)
        | 0, 1 => -(9 / 10 : ℝ)
        | 1, 0 => 1
        | 1, 1 => 0
      B := fun i ↦ if i = 0 then 1 else 0
      C := fun i ↦ if i = 0 then (11 / 10 : ℝ) else (3 / 5 : ℝ)
      D := 0 } := rfl

/-- Definitional unfolding of `mainPlantLoop`. -/
theorem mainPlantLoop_def : mainPlantLoop =
    { A := mainPlant1.A
      B := mainPlant1.B
      C := mainPlant1.C
      D := -(1 / 2 : ℝ) } := rfl

private noncomputable def mainSteinP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => 3800
  | 0, 1 => 3240
  | 1, 0 => 3240
  | 1, 1 => 3115

private theorem mainSteinP_posDef : mainSteinP.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mainSteinP]
  · have hquad : 3800 * (x ⬝ᵥ (mainSteinP *ᵥ x)) =
        (3800 * x 0 + 3240 * x 1) ^ 2 + 1339400 * (x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mainSteinP, Matrix.of_apply]
      ring
    have hpos_scaled : 0 < 3800 * (x ⬝ᵥ (mainSteinP *ᵥ x)) := by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
        have hpos : 0 < (3800 * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hx0)
        rw [hquad, hx1]
        linarith
      · have h2 : 0 < 1339400 * (x 1) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hx1)
        have h1 : 0 ≤ (3800 * x 0 + 3240 * x 1) ^ 2 := sq_nonneg _
        linarith
    simpa only [star_trivial] using pos_of_mul_pos_right hpos_scaled (by norm_num)

private theorem mainStein_eq : Matrix.steinLinearMap mainPlant1.A mainSteinP = (37 : ℝ) • 1 := by
  ext i j
  simp only [Matrix.steinLinearMap_apply, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two,
    mainPlant1, mainSteinP, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `mainPlant1.A` is Schur stable, certified by Stein's Lyapunov equation
`steinLinearMap mainPlant1.A mainSteinP = 37 • 1`. -/
theorem mainPlant1_isSchurStable : mainPlant1.A.IsSchurStable := by
  rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
  exact ⟨mainSteinP, (37 : ℝ) • 1, mainSteinP_posDef, Matrix.PosDef.one.smul (by norm_num),
    mainStein_eq⟩

/-- `mainPlantLoop.A` is Schur stable (identical to `mainPlant1.A`). -/
theorem mainPlantLoop_isSchurStable : mainPlantLoop.A.IsSchurStable :=
  mainPlant1_isSchurStable

/-- The causal `L2` realization of `mainPlantLoop` satisfies
`(mainPlantLoop.toCausalL2System mainPlantLoop_isSchurStable).ext v =
(mainPlant1.toCausalL2System mainPlant1_isSchurStable).ext v - (1 / 2 : ℝ) • v`. -/
theorem mainPlantLoop_ext_eq (v : Seq) :
    (mainPlantLoop.toCausalL2System mainPlantLoop_isSchurStable).ext v =
      (mainPlant1.toCausalL2System mainPlant1_isSchurStable).ext v - (1 / 2 : ℝ) • v := by
  rw [SisoSS.toCausalL2System_ext_eq, SisoSS.toCausalL2System_ext_eq]
  funext t
  have hst : mainPlantLoop.stateSeq v t = mainPlant1.stateSeq v t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [SisoSS.stateSeq_succ, SisoSS.stateSeq_succ, ih]; rfl
  have hC : mainPlantLoop.C = mainPlant1.C := rfl
  have hD0 : mainPlant1.D = 0 := rfl
  have hD1 : mainPlantLoop.D = -(1 / 2 : ℝ) := rfl
  change mainPlantLoop.outSeq v t = (mainPlant1.outSeq v - (1 / 2 : ℝ) • v) t
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, SisoSS.outSeq_apply, SisoSS.outSeq_apply,
    hst, hC, hD0, hD1]
  ring

end MainPlants

/-! ### Section 2: Normalized, block-aligned Appendix A certificates -/

section CertificateVerification

/-- Exact integer trace of `xCertInt`. -/
def trXInt : ℤ := 638191016

/-- Permutation aligning Appendix A's `(x^G, ξ^Ψ)` state ordering with Section 4's
`(ξ^Ψ, x^G)` product ordering `Fin 6 ⊕ Fin 2`. -/
def statePermIdx : Fin 8 → Fin 8
  | 0 => 2 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 0 | 7 => 1

/-- Equivalence `Fin 6 ⊕ Fin 2 ≃ Fin 8` aligning `Fin 6` (filter state) with `0..5` and
`Fin 2` (plant state) with `6..7`. -/
def stateIdxEquiv : Fin 6 ⊕ Fin 2 ≃ Fin 8 where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨j.val + 6, by omega⟩
  invFun k :=
    if hk : k.val < 6 then Sum.inl ⟨k.val, hk⟩
    else Sum.inr ⟨k.val - 6, by omega⟩
  left_inv s := by
    rcases s with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

/-- Equivalence `Fin 6 ⊕ Fin 2 ≃ Fin 8` routing `Fin 6` (filter state) to indices `2..7` of
`xCertInt` and `Fin 2` (plant state) to indices `0..1`. -/
def prodStateEquiv : Fin 6 ⊕ Fin 2 ≃ Fin 8 where
  toFun
    | Sum.inl i => ⟨i.val + 2, by omega⟩
    | Sum.inr j => ⟨j.val, by omega⟩
  invFun k :=
    if hk : k.val < 2 then Sum.inr ⟨k.val, hk⟩
    else Sum.inl ⟨k.val - 2, by omega⟩
  left_inv s := by
    rcases s with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv k := by
    fin_cases k <;> rfl

private theorem prodStateEquiv_inl (i : Fin 6) :
    (prodStateEquiv (Sum.inl i)).val = i.val + 2 := rfl

private theorem prodStateEquiv_inr (j : Fin 2) :
    (prodStateEquiv (Sum.inr j)).val = j.val := rfl

/-- Raw normalized multiplier matrix `Π_norm = (1 / 638191016) • piCertInt` in `Fin 8`. -/
noncomputable def piCertNormMat : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j ↦ (piCertInt i j : ℝ) / (trXInt : ℝ)

/-- Trace-normalized Appendix A full-block multiplier `Π` in `Fin 4 ⊕ Fin 4`. -/
noncomputable def piCertBlockNorm : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  Matrix.reindex (blockEquiv 4).symm (blockEquiv 4).symm piCertNormMat

/-- Trace-normalized, block-aligned Appendix A Lyapunov matrix `𝒳` in `Fin 6 ⊕ Fin 2`. -/
noncomputable def xCertNorm : Matrix (Fin 6 ⊕ Fin 2) (Fin 6 ⊕ Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (xCertInt (prodStateEquiv i) (prodStateEquiv j) : ℝ) / (trXInt : ℝ)

/-- Definitional unfolding of `piCertBlockNorm`. -/
theorem piCertBlockNorm_def :
    piCertBlockNorm = Matrix.reindex (blockEquiv 4).symm (blockEquiv 4).symm piCertNormMat := rfl

/-- Definitional unfolding of `xCertNorm`. -/
theorem xCertNorm_def :
    xCertNorm = Matrix.of fun i j ↦
      (xCertInt (prodStateEquiv i) (prodStateEquiv j) : ℝ) / (trXInt : ℝ) := rfl

/-- Symmetry of `piCertBlockNorm`. -/
theorem piCertBlockNorm_isSymm : piCertBlockNorm.IsSymm := by
  ext a b
  simp only [piCertBlockNorm, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, piCertNormMat, Matrix.of_apply]
  have h : piCertInt (blockEquiv 4 b) (blockEquiv 4 a) =
      piCertInt (blockEquiv 4 a) (blockEquiv 4 b) :=
    piCertInt_isSymm.apply (blockEquiv 4 a) (blockEquiv 4 b)
  rw [h]

/-- Exact trace normalization `xCertNorm.trace = 1`. -/
theorem xCertNorm_trace_eq_one : xCertNorm.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, xCertNorm, Matrix.of_apply, Fintype.sum_sum_type,
    Fin.sum_univ_six, Fin.sum_univ_two]
  have hsum : (∑ k : Fin 6, xCertInt (prodStateEquiv (Sum.inl k)) (prodStateEquiv (Sum.inl k))) +
      ∑ j : Fin 2, xCertInt (prodStateEquiv (Sum.inr j)) (prodStateEquiv (Sum.inr j)) =
      trXInt := by
    have heq : (∑ k : Fin 6, xCertInt (prodStateEquiv (Sum.inl k)) (prodStateEquiv (Sum.inl k))) +
        ∑ j : Fin 2, xCertInt (prodStateEquiv (Sum.inr j)) (prodStateEquiv (Sum.inr j)) =
        xCertInt.trace := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_eight, Fin.sum_univ_six, Fin.sum_univ_two,
        prodStateEquiv]
      dsimp [Fin.castSucc, Fin.succ]
      ring
    rw [heq, xCertInt_trace_eq, trXInt]
  simp only [Fin.sum_univ_six, Fin.sum_univ_two] at hsum
  have hsumR : (xCertInt (prodStateEquiv (Sum.inl 0)) (prodStateEquiv (Sum.inl 0)) : ℝ) +
      (xCertInt (prodStateEquiv (Sum.inl 1)) (prodStateEquiv (Sum.inl 1)) : ℝ) +
      (xCertInt (prodStateEquiv (Sum.inl 2)) (prodStateEquiv (Sum.inl 2)) : ℝ) +
      (xCertInt (prodStateEquiv (Sum.inl 3)) (prodStateEquiv (Sum.inl 3)) : ℝ) +
      (xCertInt (prodStateEquiv (Sum.inl 4)) (prodStateEquiv (Sum.inl 4)) : ℝ) +
      (xCertInt (prodStateEquiv (Sum.inl 5)) (prodStateEquiv (Sum.inl 5)) : ℝ) +
      ((xCertInt (prodStateEquiv (Sum.inr 0)) (prodStateEquiv (Sum.inr 0)) : ℝ) +
      (xCertInt (prodStateEquiv (Sum.inr 1)) (prodStateEquiv (Sum.inr 1)) : ℝ)) =
      (trXInt : ℝ) := by exact_mod_cast hsum
  have htr_ne : (trXInt : ℝ) ≠ 0 := by norm_num [trXInt]
  calc
    _ = ((xCertInt (prodStateEquiv (Sum.inl 0)) (prodStateEquiv (Sum.inl 0)) : ℝ) +
        (xCertInt (prodStateEquiv (Sum.inl 1)) (prodStateEquiv (Sum.inl 1)) : ℝ) +
        (xCertInt (prodStateEquiv (Sum.inl 2)) (prodStateEquiv (Sum.inl 2)) : ℝ) +
        (xCertInt (prodStateEquiv (Sum.inl 3)) (prodStateEquiv (Sum.inl 3)) : ℝ) +
        (xCertInt (prodStateEquiv (Sum.inl 4)) (prodStateEquiv (Sum.inl 4)) : ℝ) +
        (xCertInt (prodStateEquiv (Sum.inl 5)) (prodStateEquiv (Sum.inl 5)) : ℝ) +
        ((xCertInt (prodStateEquiv (Sum.inr 0)) (prodStateEquiv (Sum.inr 0)) : ℝ) +
        (xCertInt (prodStateEquiv (Sum.inr 1)) (prodStateEquiv (Sum.inr 1)) : ℝ))) /
        (trXInt : ℝ) := by ring
    _ = (trXInt : ℝ) / (trXInt : ℝ) := by rw [hsumR]
    _ = 1 := div_self htr_ne

/-- `xCertNorm` is positive definite (and hence `xCertNorm.PosSemidef`). -/
theorem xCertNorm_posDef : xCertNorm.PosDef := by
  have hXint_R : (xCertInt.map (Int.cast : ℤ → ℝ)).PosDef := by
    have hq : (xCertInt.map (Int.cast : ℤ → ℚ)).PosDef :=
      TauCeti.Matrix.posDef_map_intCast xCertInt_posDef
    have hr : ((xCertInt.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ)).PosDef :=
      TauCeti.Matrix.posDef_map_ratCast_iff.mpr hq
    simpa [Matrix.map_map, Function.comp_def] using hr
  have hXperm_PD :
      ((xCertInt.map (Int.cast : ℤ → ℝ)).submatrix prodStateEquiv prodStateEquiv).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.map_apply, star_trivial]
      have hsym := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℤ ↦
        M (prodStateEquiv j) (prodStateEquiv i)) xCertInt_isSymm
      exact congrArg (Int.cast : ℤ → ℝ) hsym.symm
    · let y : Fin 8 → ℝ := fun a ↦ x (prodStateEquiv.symm a)
      have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by
        ext i; simpa [y] using congrFun hy0 (prodStateEquiv i))
      have hquad : x ⬝ᵥ
          ((xCertInt.map (Int.cast : ℤ → ℝ)).submatrix prodStateEquiv prodStateEquiv *ᵥ x) =
          y ⬝ᵥ ((xCertInt.map (Int.cast : ℤ → ℝ)) *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
        rw [← prodStateEquiv.sum_comp]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hy_a : x a = y (prodStateEquiv a) := by simp [y]
        rw [hy_a]
        congr 1
        rw [← prodStateEquiv.sum_comp]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [y]
      rw [star_trivial, hquad]
      simpa only [star_trivial] using hXint_R.dotProduct_mulVec_pos hy_ne
  have hsmul : xCertNorm = ((1 / (trXInt : ℝ)) •
      (xCertInt.map (Int.cast : ℤ → ℝ)).submatrix prodStateEquiv prodStateEquiv) := by
    ext i j
    simp [xCertNorm, Matrix.submatrix_apply, div_eq_mul_inv, mul_comm]
  rw [hsmul]
  exact hXperm_PD.smul (by norm_num [trXInt])

private theorem reindexBlockMat_piCertBlockNorm :
    reindexBlockMat piCertBlockNorm = piCertNormMat := by
  ext i j
  simp only [reindexBlockMat_apply, piCertBlockNorm, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]

private theorem permDiffMat_eq_permDiffMatInt (k : Fin 120) (i m : Fin 4) :
    permDiffMat (perm5Equiv k) i m = (permDiffMatInt (perm5Fun k) i m : ℝ) := by
  have heq : ∀ x : Fin 5, (perm5Equiv k).symm x =
      ⟨if perm5Fun k 0 = x then 0
        else if perm5Fun k 1 = x then 1
        else if perm5Fun k 2 = x then 2
        else if perm5Fun k 3 = x then 3
        else 4, by split_ifs <;> omega⟩ := fun x ↦ by
    apply (perm5Equiv k).symm_apply_eq.mpr
    rw [perm5Equiv_apply]
    by_cases h0 : perm5Fun k 0 = x
    · simp [h0]
    · by_cases h1 : perm5Fun k 1 = x
      · simp [h0, h1]
      · by_cases h2 : perm5Fun k 2 = x
        · simp [h0, h1, h2]
        · by_cases h3 : perm5Fun k 3 = x
          · simp [h0, h1, h2, h3]
          · have hsurj : Function.Surjective (perm5Equiv k) := (perm5Equiv k).surjective
            obtain ⟨j, hj⟩ := hsurj x
            rw [perm5Equiv_apply] at hj
            fin_cases j <;> simp_all
  have hN : ((perm5Equiv k).symm (Fin.last 4)).val =
      (if perm5Fun k 0 = 4 then 0
        else if perm5Fun k 1 = 4 then 1
        else if perm5Fun k 2 = 4 then 2
        else if perm5Fun k 3 = 4 then 3
        else 4) := congrArg Fin.val (heq 4)
  have hI : ((perm5Equiv k).symm i.castSucc).val =
      (if perm5Fun k 0 = i.castSucc then 0
        else if perm5Fun k 1 = i.castSucc then 1
        else if perm5Fun k 2 = i.castSucc then 2
        else if perm5Fun k 3 = i.castSucc then 3
        else 4) := congrArg Fin.val (heq i.castSucc)
  rw [permDiffMat_apply, permDiffMatInt_def, hN, hI]
  dsimp only
  split_ifs <;> norm_num

private theorem quad_permBlockMat_piCertBlockNorm_eq (k : Fin 120) (a b : Fin 8) :
    ((permBlockMat (perm5Equiv k))ᵀ * piCertBlockNorm * permBlockMat (perm5Equiv k))
        ((blockEquiv 4).symm a) ((blockEquiv 4).symm b) =
      (qIntMat (perm5Fun k) a b : ℝ) / (trXInt : ℝ) := by
  have hblock : ∀ r : Fin 4 ⊕ Fin 4, ∀ c : Fin 8,
      permBlockMat (perm5Equiv k) r ((blockEquiv 4).symm c) =
        match r with
        | Sum.inl r' =>
          if hc : c.val < 4 then (permDiffMatInt (perm5Fun k) r' ⟨c.val, hc⟩ : ℝ) else 0
        | Sum.inr r' =>
          if hc : 4 ≤ c.val then
            (permDiffMatInt (perm5Fun k) r' ⟨c.val - 4, by omega⟩ : ℝ)
          else 0 := fun r c ↦ by
    rcases r with r | r
    · by_cases hc : c.val < 4
      · simp only [hc, ↓reduceDIte, @blockEquiv_symm_of_lt 4 c hc, permBlockMat_def,
          Matrix.fromBlocks_apply₁₁, permDiffMat_eq_permDiffMatInt]
      · have hge : 4 ≤ c.val := by omega
        simp only [hc, ↓reduceDIte, @blockEquiv_symm_of_le 4 c hge, permBlockMat_def,
          Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    · by_cases hc : 4 ≤ c.val
      · simp only [hc, ↓reduceDIte, @blockEquiv_symm_of_le 4 c hc, permBlockMat_def,
          Matrix.fromBlocks_apply₂₂, permDiffMat_eq_permDiffMatInt]
      · have hlt : c.val < 4 := by omega
        simp only [hc, ↓reduceDIte, @blockEquiv_symm_of_lt 4 c hlt, permBlockMat_def,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  have hpi_entry : ∀ r s : Fin 4 ⊕ Fin 4,
      piCertBlockNorm r s = (piCertInt (blockEquiv 4 r) (blockEquiv 4 s) : ℝ) / (trXInt : ℝ) := by
    intro r s
    simp only [piCertBlockNorm, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      piCertNormMat, Matrix.of_apply]
  rw [Matrix.mul_apply]
  have hsum1 :
      (∑ x : Fin 4 ⊕ Fin 4,
        ((permBlockMat (perm5Equiv k))ᵀ * piCertBlockNorm) ((blockEquiv 4).symm a) x *
          permBlockMat (perm5Equiv k) x ((blockEquiv 4).symm b)) =
      ∑ r : Fin 4 ⊕ Fin 4, ∑ s : Fin 4 ⊕ Fin 4,
        permBlockMat (perm5Equiv k) r ((blockEquiv 4).symm a) * piCertBlockNorm r s *
          permBlockMat (perm5Equiv k) s ((blockEquiv 4).symm b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.transpose_apply]
  have houter :
      (∑ r : Fin 4 ⊕ Fin 4, ∑ s : Fin 4 ⊕ Fin 4,
        permBlockMat (perm5Equiv k) r ((blockEquiv 4).symm a) * piCertBlockNorm r s *
          permBlockMat (perm5Equiv k) s ((blockEquiv 4).symm b)) =
      ∑ u : Fin 8, ∑ s : Fin 4 ⊕ Fin 4,
        permBlockMat (perm5Equiv k) ((blockEquiv 4).symm u) ((blockEquiv 4).symm a) *
          piCertBlockNorm ((blockEquiv 4).symm u) s *
          permBlockMat (perm5Equiv k) s ((blockEquiv 4).symm b) :=
    ((blockEquiv 4).symm.sum_comp _).symm
  rw [hsum1, houter]
  have hinner : ∀ u : Fin 8,
      (∑ s : Fin 4 ⊕ Fin 4,
        permBlockMat (perm5Equiv k) ((blockEquiv 4).symm u) ((blockEquiv 4).symm a) *
          piCertBlockNorm ((blockEquiv 4).symm u) s *
          permBlockMat (perm5Equiv k) s ((blockEquiv 4).symm b)) =
      ∑ v : Fin 8,
        permBlockMat (perm5Equiv k) ((blockEquiv 4).symm u) ((blockEquiv 4).symm a) *
          piCertBlockNorm ((blockEquiv 4).symm u) ((blockEquiv 4).symm v) *
          permBlockMat (perm5Equiv k) ((blockEquiv 4).symm v) ((blockEquiv 4).symm b) :=
    fun u ↦ ((blockEquiv 4).symm.sum_comp _).symm
  simp_rw [hinner]
  rw [qIntMat_def, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hb_u : permBlockMat (perm5Equiv k) ((blockEquiv 4).symm u) ((blockEquiv 4).symm a) =
      (if hu : u.val < 4 then
        if ha : a.val < 4 then (permDiffMatInt (perm5Fun k) ⟨u.val, hu⟩ ⟨a.val, ha⟩ : ℝ) else 0
      else
        if ha : 4 ≤ a.val then
          (permDiffMatInt (perm5Fun k) ⟨u.val - 4, by omega⟩ ⟨a.val - 4, by omega⟩ : ℝ)
        else 0 : ℝ) := by
    rw [hblock]
    by_cases hu : u.val < 4
    · simp only [hu, ↓reduceDIte, @blockEquiv_symm_of_lt 4 u hu]
    · have hge : 4 ≤ u.val := by omega
      simp only [hu, ↓reduceDIte, @blockEquiv_symm_of_le 4 u hge]
  have hb_v : permBlockMat (perm5Equiv k) ((blockEquiv 4).symm v) ((blockEquiv 4).symm b) =
      (if hv : v.val < 4 then
        if hb : b.val < 4 then (permDiffMatInt (perm5Fun k) ⟨v.val, hv⟩ ⟨b.val, hb⟩ : ℝ) else 0
      else
        if hb : 4 ≤ b.val then
          (permDiffMatInt (perm5Fun k) ⟨v.val - 4, by omega⟩ ⟨b.val - 4, by omega⟩ : ℝ)
        else 0 : ℝ) := by
    rw [hblock]
    by_cases hv : v.val < 4
    · simp only [hv, ↓reduceDIte, @blockEquiv_symm_of_lt 4 v hv]
    · have hge : 4 ≤ v.val := by omega
      simp only [hv, ↓reduceDIte, @blockEquiv_symm_of_le 4 v hge]
  rw [hb_u, hb_v, hpi_entry]
  simp only [Equiv.apply_symm_apply]
  split_ifs <;> push_cast <;> ring

/-- Exact SDP-relaxed copositivity of `(permBlockMat σ)ᵀ * piCertBlockNorm * permBlockMat σ` for
every permutation `σ : Equiv.Perm (Fin 5)`, proved via the `120` Cholesky Gram certificates in
`CertificateData.lean`. -/
theorem piCertBlockNorm_copositive (σ : Equiv.Perm (Fin 5)) :
    ((permBlockMat σ)ᵀ * piCertBlockNorm * permBlockMat σ).IsCopositive := by
  obtain ⟨k, rfl⟩ := exists_perm5Equiv σ
  let scale : ℝ := 1 / (100000000 * (trXInt : ℝ))
  have hscale_pos : 0 < scale := by norm_num [scale, trXInt]
  let Rreal : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
    Matrix.reindex (blockEquiv 4).symm (blockEquiv 4).symm ((rCertMat k).map (Int.cast : ℤ → ℝ))
  let S : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ := scale • (Rrealᵀ * Rreal)
  have hS_psd : S.PosSemidef := by
    have hRR : (Rrealᵀ * Rreal).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self Rreal
    exact hRR.smul hscale_pos.le
  let Rem : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
    (permBlockMat (perm5Equiv k))ᵀ * piCertBlockNorm * permBlockMat (perm5Equiv k) - S
  have hRem_nn : ∀ i j, 0 ≤ Rem i j := by
    intro i j
    let a : Fin 8 := blockEquiv 4 i
    let b : Fin 8 := blockEquiv 4 j
    have hi : i = (blockEquiv 4).symm a := ((blockEquiv 4).symm_apply_apply i).symm
    have hj : j = (blockEquiv 4).symm b := ((blockEquiv 4).symm_apply_apply j).symm
    rw [hi, hj]
    simp only [Rem, S, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      quad_permBlockMat_piCertBlockNorm_eq]
    have hgram_eq : (Rrealᵀ * Rreal) ((blockEquiv 4).symm a) ((blockEquiv 4).symm b) =
        (((rCertMat k)ᵀ * rCertMat k) a b : ℝ) := by
      simp only [Rreal, Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.map_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      rw [← (blockEquiv 4).sum_comp]
      push_cast
      rfl
    rw [hgram_eq]
    have hleR : (((rCertMat k)ᵀ * rCertMat k) a b : ℝ) ≤
        100000000 * (qIntMat (perm5Fun k) a b : ℝ) := by exact_mod_cast rCertMat_gram_le k a b
    have hmul : scale * (((rCertMat k)ᵀ * rCertMat k) a b : ℝ) ≤
        scale * (100000000 * (qIntMat (perm5Fun k) a b : ℝ)) :=
      mul_le_mul_of_nonneg_left hleR hscale_pos.le
    have hsimp : scale * (100000000 * (qIntMat (perm5Fun k) a b : ℝ)) =
        (qIntMat (perm5Fun k) a b : ℝ) / (trXInt : ℝ) := by
      have htr_ne : (trXInt : ℝ) ≠ 0 := by norm_num [trXInt]
      dsimp only [scale]; field_simp [htr_ne]
    linarith [hmul, hsimp]
  have hsum : (permBlockMat (perm5Equiv k))ᵀ * piCertBlockNorm * permBlockMat (perm5Equiv k) =
      S + Rem := by
    dsimp only [Rem]; abel
  rw [hsum]
  exact isCopositive_add_of_posSemidef_of_nonneg hS_psd hRem_nn

/-- `piCertBlockNorm` belongs to `fullBlockMultCone 4`. -/
theorem piCertBlockNorm_mem_fullBlockMultCone : piCertBlockNorm ∈ fullBlockMultCone 4 :=
  (fullBlockMultCone_eq_copositive piCertBlockNorm).mpr
    ⟨piCertBlockNorm_isSymm, piCertBlockNorm_copositive⟩

/-- General diagonal dominance sufficiency for symmetric matrices over `ℝ`:
if `M.IsSymm` and `∑ j ≠ i, |M i j| < M i i` for every `i`, then `M.PosDef`. -/
private theorem posDef_of_isSymm_diagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hsym : M.IsSymm)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsym.eq)
    fun x hx ↦ ?_
  have hmargin_pos : ∀ i : ι, 0 < M i i - ∑ j ∈ Finset.univ.erase i, |M i j| :=
    fun i ↦ sub_pos.mpr (hdom i)
  have hdiag_quad :
      (∑ i : ι, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2) ≤
        x ⬝ᵥ (M *ᵥ x) := by
    have hident :
        x ⬝ᵥ (M *ᵥ x) -
          ∑ i : ι, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 =
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            (|M i j| * (x i) ^ 2 + M i j * x i * x j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hrow_split : ∀ i : ι,
          (∑ j : ι, x i * (M i j * x j)) =
            M i i * (x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, M i j * x i * x j := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ x i * (M i j * x j)) (Finset.mem_univ i)]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hrow_split, Finset.sum_add_distrib]
      have hsub_row : ∀ i : ι,
          (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 =
            M i i * (x i) ^ 2 - ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2 := fun i ↦ by
        rw [sub_mul, Finset.sum_mul]
      simp_rw [hsub_row, Finset.sum_sub_distrib]
      have hadd_sum :
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2) +
            ∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i j * x i * x j =
            ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (|M i j| * (x i) ^ 2 + M i j * x i * x j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib.symm
      linarith [hadd_sum]
    have hnonneg :
        0 ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          (|M i j| * (x i) ^ 2 + M i j * x i * x j) := by
      have hpair :
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            (|M i j| * (x i) ^ 2 + M i j * x i * x j) =
          (1 / 2 : ℝ) * ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            (|M i j| * (x i) ^ 2 + 2 * M i j * x i * x j + |M i j| * (x j) ^ 2) := by
        have hswap :
            ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2 =
              ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2 := by
          have hsym_abs : ∀ i j : ι, |M i j| = |M j i| := fun i j ↦ by
            rw [← hsym.apply j i]
          calc ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2
              = ∑ i : ι, ∑ j ∈ Finset.univ, if j ≠ i then |M i j| * (x j) ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← Finset.sum_filter]
                congr 1; ext j; simp [Finset.mem_erase, ne_comm]
            _ = ∑ j : ι, ∑ i ∈ Finset.univ, if j ≠ i then |M i j| * (x j) ^ 2 else 0 :=
                Finset.sum_comm
            _ = ∑ j : ι, ∑ i ∈ Finset.univ.erase j, |M j i| * (x j) ^ 2 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← Finset.sum_filter]
                refine (Finset.sum_congr (by ext i; simp [Finset.mem_erase, ne_comm])
                  fun i _ ↦ by rw [hsym_abs i j])
        have hsplit1 :
            ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
              (|M i j| * (x i) ^ 2 + 2 * M i j * x i * x j + |M i j| * (x j) ^ 2) =
              (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2) +
                2 * (∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i j * x i * x j) +
                ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j) ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsplit1, hswap]
        have hsum_comb :
            (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2) +
                2 * (∑ i : ι, ∑ j ∈ Finset.univ.erase i, M i j * x i * x j) +
                ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i) ^ 2 =
              2 * ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
                (|M i j| * (x i) ^ 2 + M i j * x i * x j) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_comb, ← mul_assoc, one_div_mul_cancel (by norm_num), one_mul]
      rw [hpair]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      rcases le_total 0 (M i j) with hM | hM
      · rw [abs_of_nonneg hM]
        have heq : M i j * (x i) ^ 2 + 2 * M i j * x i * x j + M i j * (x j) ^ 2 =
            M i j * (x i + x j) ^ 2 := by ring
        rw [heq]; exact mul_nonneg hM (sq_nonneg _)
      · rw [abs_of_nonpos hM]
        have heq : -M i j * (x i) ^ 2 + 2 * M i j * x i * x j + -M i j * (x j) ^ 2 =
            (-M i j) * (x i - x j) ^ 2 := by ring
        rw [heq]; exact mul_nonneg (neg_nonneg.mpr hM) (sq_nonneg _)
    linarith
  obtain ⟨k, hxk⟩ : ∃ k : ι, x k ≠ 0 := Function.ne_iff.mp hx
  have hterm_pos : 0 < (M k k - ∑ j ∈ Finset.univ.erase k, |M k j|) * (x k) ^ 2 :=
    mul_pos (hmargin_pos k) (sq_pos_of_ne_zero hxk)
  have hsum_pos : 0 < ∑ i : ι, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * (x i) ^ 2 :=
    lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun i _ ↦
      mul_nonneg (hmargin_pos i).le (sq_nonneg _)) (Finset.mem_univ k))
  simpa only [star_trivial] using lt_of_lt_of_le hsum_pos hdiag_quad

private def sum8Int (f : Fin 8 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

private def sum9Int (f : Fin 9 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8

private theorem sum8Int_eq (f : Fin 8 → ℤ) : sum8Int f = ∑ i : Fin 8, f i := by
  rw [Fin.sum_univ_eight]; rfl

private theorem sum9Int_eq (f : Fin 9 → ℤ) : sum9Int f = ∑ i : Fin 9, f i := by
  simp only [sum9Int, Fin.sum_univ_succ]
  dsimp [Fin.castSucc, Fin.succ]
  ring

private def nextEta10 : Matrix (Fin 8) (Fin 9) ℤ :=
  Matrix.of fun i j ↦
    let rows : Vector (Vector ℤ 9) 8 := #v[
      #v[0, 0, 0, 0, 0, 0, 11, 6, -5],
      #v[10, 0, 0, 0, 0, 0, 0, 0, 0],
      #v[0, 10, 0, 0, 0, 0, 0, 0, 0],
      #v[0, 0, 0, 0, 0, 0, 0, 0, 10],
      #v[0, 0, 0, 10, 0, 0, 0, 0, 0],
      #v[0, 0, 0, 0, 10, 0, 0, 0, 0],
      #v[0, 0, 0, 0, 0, 0, -18, -9, 10],
      #v[0, 0, 0, 0, 0, 0, 10, 0, 0]
    ]
    (rows[i])[j]

private def outZ10 : Matrix (Fin 8) (Fin 9) ℤ :=
  Matrix.of fun i j ↦
    let rows : Vector (Vector ℤ 9) 8 := #v[
      #v[0, 0, 0, 0, 0, 0, 11, 6, -5],
      #v[10, 0, 0, 0, 0, 0, 0, 0, 0],
      #v[0, 10, 0, 0, 0, 0, 0, 0, 0],
      #v[0, 0, 10, 0, 0, 0, 0, 0, 0],
      #v[0, 0, 0, 0, 0, 0, 0, 0, 10],
      #v[0, 0, 0, 10, 0, 0, 0, 0, 0],
      #v[0, 0, 0, 0, 10, 0, 0, 0, 0],
      #v[0, 0, 0, 0, 0, 10, 0, 0, 0]
    ]
    (rows[i])[j]

private def lmiCholR : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j ↦
    let rows : Vector (Vector ℤ 9) 9 := #v[
      #v[597739266, -901450801, -252669949, -330970293, 122341770, 41986567,
        629801965, -96823773, 17165],
      #v[0, 797939549, -397933651, -117831264, -177100813, 66142084,
        117754990, 788120030, 168626],
      #v[0, 0, 259271780, 134538042, 28725901, -43115240,
        -134499989, -270886969, -66248],
      #v[0, 0, 0, 503516, 24481, -35905, -124619, -201895, -13476],
      #v[0, 0, 0, 0, 452892, -20002, -839, -73971, -6301],
      #v[0, 0, 0, 0, 0, 444103, 20448, 60849, -1884],
      #v[0, 0, 0, 0, 0, 0, 575510, 161482, -4911],
      #v[0, 0, 0, 0, 0, 0, 0, 611700, 3659],
      #v[0, 0, 0, 0, 0, 0, 0, 0, 431995]
    ]
    (rows[i])[j]

private def lmiIdxEquiv : (Fin 6 ⊕ Fin 2) ⊕ Unit ≃ Fin 9 where
  toFun
    | Sum.inl (Sum.inl i) => ⟨i.val, by omega⟩
    | Sum.inl (Sum.inr j) => ⟨j.val + 6, by omega⟩
    | Sum.inr _ => ⟨8, by omega⟩
  invFun c :=
    if hc : c.val < 6 then Sum.inl (Sum.inl ⟨c.val, hc⟩)
    else if hc8 : c.val < 8 then Sum.inl (Sum.inr ⟨c.val - 6, by omega⟩)
    else Sum.inr ()
  left_inv s := by
    rcases s with (i | j) | ⟨⟩
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · rfl
  right_inv c := by
    fin_cases c <;> rfl

private def xCertPermInt : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun r s ↦ xCertInt (statePermIdx r) (statePermIdx s)

private def negLInt (a b : Fin 9) : ℤ :=
  (if a.val < 8 ∧ b.val < 8 then 100 * xCertPermInt ⟨a.val % 8, Nat.mod_lt _ (by decide)⟩
    ⟨b.val % 8, Nat.mod_lt _ (by decide)⟩ else 0) -
  (sum8Int fun r ↦ sum8Int fun s ↦ nextEta10 r a * xCertPermInt r s * nextEta10 s b) -
  (sum8Int fun r ↦ sum8Int fun s ↦ outZ10 r a * piCertInt r s * outZ10 s b)

private def sRemInt (a b : Fin 9) : ℤ :=
  100000000 * negLInt a b - sum9Int fun k ↦ lmiCholR k a * lmiCholR k b

private theorem sRemInt_symm : ∀ a b : Fin 9, sRemInt a b = sRemInt b a := by decide

private theorem sRemInt_diagDom : ∀ a : Fin 9,
    (sum9Int fun b ↦ if b = a then 0 else |sRemInt a b|) < sRemInt a a := by decide

private theorem prodA_nextEta10 (r : Fin 6 ⊕ Fin 2) (s : (Fin 6 ⊕ Fin 2) ⊕ Unit) :
    (match s with
    | Sum.inl i => prodA (delayFilterSS 4) mainPlantLoop r i
    | Sum.inr _ => prodB (delayFilterSS 4) mainPlantLoop r) =
      (nextEta10 (stateIdxEquiv r) (lmiIdxEquiv s) : ℝ) / 10 := by
  rcases s with i | _
  · rcases r with r | r <;> rcases i with i | i <;> fin_cases r <;> fin_cases i <;>
      simp only [prodA_def, delayFilterSS_A_apply, delayFilterSS_B_apply, mainPlantLoop_def,
        mainPlant1_def, cLift_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, Matrix.of_apply,
        Matrix.zero_apply, Fin.sum_univ_two, nextEta10, stateIdxEquiv, lmiIdxEquiv] <;> norm_num
  · rcases r with r | r <;> fin_cases r <;>
      simp only [prodB_def, delayFilterSS_B_apply, mainPlantLoop_def, mainPlant1_def, dLift_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, nextEta10,
        stateIdxEquiv, lmiIdxEquiv, Matrix.of_apply] <;> norm_num

private theorem prodC_outZ10 (k : Fin 8) (s : (Fin 6 ⊕ Fin 2) ⊕ Unit) :
    (match s with
    | Sum.inl i => prodC (delayFilterSS 4) mainPlantLoop k i
    | Sum.inr _ => prodD (delayFilterSS 4) mainPlantLoop k) =
      (outZ10 k (lmiIdxEquiv s) : ℝ) / 10 := by
  rcases s with i | _
  · rcases i with i | i <;> fin_cases k <;> fin_cases i <;>
      simp only [prodC_def, delayFilterSS_C_apply, delayFilterSS_D_apply, mainPlantLoop_def,
        mainPlant1_def, cLift_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.mul_apply, Fin.sum_univ_two, outZ10, lmiIdxEquiv] <;> norm_num
  · fin_cases k <;>
      simp only [prodD_def, delayFilterSS_D_apply, mainPlantLoop_def, mainPlant1_def, dLift_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, outZ10, lmiIdxEquiv, Matrix.of_apply] <;>
      norm_num

private theorem hardIQCLMILeft_mainExample_eq
    (r : ((Fin 6 ⊕ Fin 2) ⊕ (Fin 6 ⊕ Fin 2)) ⊕ Fin 8) (c : Fin 9) :
    hardIQCLMILeft (delayFilterSS 4) mainPlantLoop r (lmiIdxEquiv.symm c) =
      match r with
      | Sum.inl (Sum.inl i) =>
        if _ : c.val < 8 then
          if (stateIdxEquiv i).val = c.val then 1 else 0
        else 0
      | Sum.inl (Sum.inr i) => (nextEta10 (stateIdxEquiv i) c : ℝ) / 10
      | Sum.inr k => (outZ10 k c : ℝ) / 10 := by
  let s := lmiIdxEquiv.symm c
  have hs : lmiIdxEquiv s = c := lmiIdxEquiv.apply_symm_apply c
  rcases r with (i | i) | k
  · simp only [hardIQCLMILeft_def]
    cases hs_eq : lmiIdxEquiv.symm c with
    | inl j =>
      have hc : c = lmiIdxEquiv (Sum.inl j) := by simpa [s, hs_eq] using hs.symm
      have hj_val : (stateIdxEquiv j).val = c.val := by
        rw [hc]; rcases j with j | j <;> rfl
      have hc_lt : c.val < 8 := by rw [← hj_val]; exact (stateIdxEquiv j).isLt
      simp only [hc_lt, dite_true, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.one_apply]
      split_ifs with h1 h2 h3
      · simp
      · exact False.elim (h2 (by rw [h1, hj_val]))
      · exact False.elim (h1 (stateIdxEquiv.injective (Fin.ext (by rw [h3, ← hj_val]))))
      · rfl
    | inr u =>
      have hc : c.val = 8 := by
        have hce : c = lmiIdxEquiv (Sum.inr u) := by simpa [s, hs_eq] using hs.symm
        cases u; simp [hce, lmiIdxEquiv]
      simp [hc]
  · simp only [hardIQCLMILeft_def]
    cases hs_eq : lmiIdxEquiv.symm c with
    | inl j =>
      have h := prodA_nextEta10 i (Sum.inl j)
      simpa [lmiIdxEquiv, hs_eq] using h.trans (by rw [← hs_eq, hs])
    | inr u =>
      have h := prodA_nextEta10 i (Sum.inr u)
      simpa [lmiIdxEquiv, hs_eq] using h.trans (by rw [← hs_eq, hs])
  · simp only [hardIQCLMILeft_def]
    cases hs_eq : lmiIdxEquiv.symm c with
    | inl j =>
      have h := prodC_outZ10 k (Sum.inl j)
      simpa [lmiIdxEquiv, hs_eq] using h.trans (by rw [← hs_eq, hs])
    | inr u =>
      have h := prodC_outZ10 k (Sum.inr u)
      simpa [lmiIdxEquiv, hs_eq] using h.trans (by rw [← hs_eq, hs])

private theorem prodStateEquiv_eq_statePermIdx (r : Fin 6 ⊕ Fin 2) :
    prodStateEquiv r = statePermIdx (stateIdxEquiv r) := by
  rcases r with i | j <;> [fin_cases i; fin_cases j] <;> rfl

private theorem hardIQCLMI_mainExample_entry (a b : Fin 9) :
    (-hardIQCLMI (delayFilterSS 4) mainPlantLoop (reindexBlockMat piCertBlockNorm) xCertNorm)
        (lmiIdxEquiv.symm a) (lmiIdxEquiv.symm b) =
      (negLInt a b : ℝ) / (100 * (trXInt : ℝ)) := by
  let L := hardIQCLMILeft (delayFilterSS 4) mainPlantLoop
  let P := reindexBlockMat piCertBlockNorm
  have hmul :
      ((-hardIQCLMI (delayFilterSS 4) mainPlantLoop P xCertNorm)
          (lmiIdxEquiv.symm a) (lmiIdxEquiv.symm b)) =
        ∑ r, ∑ s, -(L r (lmiIdxEquiv.symm a) *
          hardIQCLMIOuter P xCertNorm r s * L s (lmiIdxEquiv.symm b)) := by
    simp only [Matrix.neg_apply, hardIQCLMI_def, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  rw [hmul]
  have hsplit_sum : ∀ f : (((Fin 6 ⊕ Fin 2) ⊕ (Fin 6 ⊕ Fin 2)) ⊕ Fin 8) → ℝ,
      (∑ r, f r) = (∑ i : Fin 6 ⊕ Fin 2, f (Sum.inl (Sum.inl i))) +
        (∑ i : Fin 6 ⊕ Fin 2, f (Sum.inl (Sum.inr i))) + ∑ k : Fin 8, f (Sum.inr k) := fun f ↦ by
    simp only [Fintype.sum_sum_type, add_assoc]
  have houter_block : ∀ r s,
      hardIQCLMIOuter P xCertNorm r s =
        match r, s with
        | Sum.inl (Sum.inl i), Sum.inl (Sum.inl j) => -xCertNorm i j
        | Sum.inl (Sum.inr i), Sum.inl (Sum.inr j) => xCertNorm i j
        | Sum.inr k, Sum.inr l => P k l
        | _, _ => 0 := fun r s ↦ by
    rcases r with (i | i) | k <;> rcases s with (j | j) | l <;>
      simp [hardIQCLMIOuter_def]
  rw [hsplit_sum]
  have t1 : (∑ i : Fin 6 ⊕ Fin 2, ∑ s,
      -(L (Sum.inl (Sum.inl i)) (lmiIdxEquiv.symm a) *
        hardIQCLMIOuter P xCertNorm (Sum.inl (Sum.inl i)) s * L s (lmiIdxEquiv.symm b))) =
      if a.val < 8 ∧ b.val < 8 then
        (xCertPermInt ⟨a.val % 8, Nat.mod_lt _ (by decide)⟩
          ⟨b.val % 8, Nat.mod_lt _ (by decide)⟩ : ℝ) / (trXInt : ℝ)
      else 0 := by
    have hinner : ∀ i : Fin 6 ⊕ Fin 2,
        (∑ s, -(L (Sum.inl (Sum.inl i)) (lmiIdxEquiv.symm a) *
          hardIQCLMIOuter P xCertNorm (Sum.inl (Sum.inl i)) s * L s (lmiIdxEquiv.symm b))) =
        ∑ j : Fin 6 ⊕ Fin 2,
          L (Sum.inl (Sum.inl i)) (lmiIdxEquiv.symm a) * xCertNorm i j *
            L (Sum.inl (Sum.inl j)) (lmiIdxEquiv.symm b) := fun i ↦ by
      rw [hsplit_sum]
      have hz2 : (∑ j : Fin 6 ⊕ Fin 2, -(L (Sum.inl (Sum.inl i)) (lmiIdxEquiv.symm a) *
          hardIQCLMIOuter P xCertNorm (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) *
          L (Sum.inl (Sum.inr j)) (lmiIdxEquiv.symm b))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [houter_block]; simp
      have hz3 : (∑ k : Fin 8, -(L (Sum.inl (Sum.inl i)) (lmiIdxEquiv.symm a) *
          hardIQCLMIOuter P xCertNorm (Sum.inl (Sum.inl i)) (Sum.inr k) *
          L (Sum.inr k) (lmiIdxEquiv.symm b))) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [houter_block]; simp
      rw [hz2, hz3, add_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [houter_block]; ring
    simp_rw [hinner]
    by_cases ha : a.val < 8 <;> by_cases hb : b.val < 8
    · simp only [ha, hb, and_self, ↓reduceIte]
      let a8 : Fin 8 := ⟨a.val, ha⟩
      let b8 : Fin 8 := ⟨b.val, hb⟩
      let ia : Fin 6 ⊕ Fin 2 := stateIdxEquiv.symm a8
      let jb : Fin 6 ⊕ Fin 2 := stateIdxEquiv.symm b8
      rw [Finset.sum_eq_single ia]
      · rw [Finset.sum_eq_single jb]
        · have hla : L (Sum.inl (Sum.inl ia)) (lmiIdxEquiv.symm a) = 1 := by
            have he : stateIdxEquiv ia = a8 := stateIdxEquiv.apply_symm_apply a8
            simp [L, hardIQCLMILeft_mainExample_eq, ha, he, a8]
          have hlb : L (Sum.inl (Sum.inl jb)) (lmiIdxEquiv.symm b) = 1 := by
            have he : stateIdxEquiv jb = b8 := stateIdxEquiv.apply_symm_apply b8
            simp [L, hardIQCLMILeft_mainExample_eq, hb, he, b8]
          rw [hla, hlb, one_mul, mul_one, xCertNorm, Matrix.of_apply,
            prodStateEquiv_eq_statePermIdx, prodStateEquiv_eq_statePermIdx,
            stateIdxEquiv.apply_symm_apply, stateIdxEquiv.apply_symm_apply]
          simp [xCertPermInt, a8, b8, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
        · intro j _ hjb
          have hne : (stateIdxEquiv j).val ≠ b.val := fun hval ↦
            hjb (stateIdxEquiv.symm_apply_eq.mpr (Fin.ext hval.symm)).symm
          simp [L, hardIQCLMILeft_mainExample_eq, hb, hne]
        · intro hmem; exact absurd (Finset.mem_univ jb) hmem
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : (stateIdxEquiv i).val ≠ a.val := fun hval ↦
          hia (stateIdxEquiv.symm_apply_eq.mpr (Fin.ext hval.symm)).symm
        simp [L, hardIQCLMILeft_mainExample_eq, ha, hne]
      · intro hmem; exact absurd (Finset.mem_univ ia) hmem
    · simp only [ha, hb, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp [L, hardIQCLMILeft_mainExample_eq, hb]
    · simp only [ha, hb, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp [L, hardIQCLMILeft_mainExample_eq, ha]
    · simp only [ha, hb, and_self, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      simp [L, hardIQCLMILeft_mainExample_eq, ha]
  have t2 : (∑ i : Fin 6 ⊕ Fin 2, ∑ s,
      -(L (Sum.inl (Sum.inr i)) (lmiIdxEquiv.symm a) *
        hardIQCLMIOuter P xCertNorm (Sum.inl (Sum.inr i)) s * L s (lmiIdxEquiv.symm b))) =
      -(∑ r : Fin 8, ∑ s : Fin 8,
        (nextEta10 r a : ℝ) * (xCertPermInt r s : ℝ) * (nextEta10 s b : ℝ)) /
        (100 * (trXInt : ℝ)) := by
    have hinner : ∀ i : Fin 6 ⊕ Fin 2,
        (∑ s, -(L (Sum.inl (Sum.inr i)) (lmiIdxEquiv.symm a) *
          hardIQCLMIOuter P xCertNorm (Sum.inl (Sum.inr i)) s * L s (lmiIdxEquiv.symm b))) =
        -(∑ j : Fin 6 ⊕ Fin 2,
          L (Sum.inl (Sum.inr i)) (lmiIdxEquiv.symm a) * xCertNorm i j *
            L (Sum.inl (Sum.inr j)) (lmiIdxEquiv.symm b)) := fun i ↦ by
      rw [hsplit_sum, ← Finset.sum_neg_distrib]
      have hz1 : (∑ j : Fin 6 ⊕ Fin 2, -(L (Sum.inl (Sum.inr i)) (lmiIdxEquiv.symm a) *
          hardIQCLMIOuter P xCertNorm (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) *
          L (Sum.inl (Sum.inl j)) (lmiIdxEquiv.symm b))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [houter_block]; simp
      have hz3 : (∑ k : Fin 8, -(L (Sum.inl (Sum.inr i)) (lmiIdxEquiv.symm a) *
          hardIQCLMIOuter P xCertNorm (Sum.inl (Sum.inr i)) (Sum.inr k) *
          L (Sum.inr k) (lmiIdxEquiv.symm b))) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [houter_block]; simp
      rw [hz1, hz3, zero_add, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [houter_block]
    simp_rw [hinner, Finset.sum_neg_distrib]
    rw [← stateIdxEquiv.sum_comp, neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← stateIdxEquiv.sum_comp, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [L, hardIQCLMILeft_mainExample_eq, xCertNorm, Matrix.of_apply,
      prodStateEquiv_eq_statePermIdx, xCertPermInt]
    ring
  have t3 : (∑ k : Fin 8, ∑ s,
      -(L (Sum.inr k) (lmiIdxEquiv.symm a) *
        hardIQCLMIOuter P xCertNorm (Sum.inr k) s * L s (lmiIdxEquiv.symm b))) =
      -(∑ r : Fin 8, ∑ s : Fin 8,
        (outZ10 r a : ℝ) * (piCertInt r s : ℝ) * (outZ10 s b : ℝ)) /
        (100 * (trXInt : ℝ)) := by
    have hinner : ∀ k : Fin 8,
        (∑ s, -(L (Sum.inr k) (lmiIdxEquiv.symm a) *
          hardIQCLMIOuter P xCertNorm (Sum.inr k) s * L s (lmiIdxEquiv.symm b))) =
        -(∑ l : Fin 8,
          L (Sum.inr k) (lmiIdxEquiv.symm a) * P k l * L (Sum.inr l) (lmiIdxEquiv.symm b)) :=
      fun k ↦ by
      rw [hsplit_sum, ← Finset.sum_neg_distrib]
      have hz1 : (∑ j : Fin 6 ⊕ Fin 2, -(L (Sum.inr k) (lmiIdxEquiv.symm a) *
          hardIQCLMIOuter P xCertNorm (Sum.inr k) (Sum.inl (Sum.inl j)) *
          L (Sum.inl (Sum.inl j)) (lmiIdxEquiv.symm b))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [houter_block]; simp
      have hz2 : (∑ j : Fin 6 ⊕ Fin 2, -(L (Sum.inr k) (lmiIdxEquiv.symm a) *
          hardIQCLMIOuter P xCertNorm (Sum.inr k) (Sum.inl (Sum.inr j)) *
          L (Sum.inl (Sum.inr j)) (lmiIdxEquiv.symm b))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [houter_block]; simp
      rw [hz1, hz2, zero_add, zero_add]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [houter_block]
    simp_rw [hinner, Finset.sum_neg_distrib]
    rw [neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [L, P, hardIQCLMILeft_mainExample_eq, reindexBlockMat_piCertBlockNorm,
      piCertNormMat, Matrix.of_apply]
    ring
  rw [t1, t2, t3, negLInt, sum8Int_eq]
  simp_rw [sum8Int_eq]
  have htr_ne : (trXInt : ℝ) ≠ 0 := by norm_num [trXInt]
  split_ifs with hab
  · push_cast; field_simp [htr_ne]; ring
  · push_cast; field_simp [htr_ne]; ring

/-- Negative definiteness of the hard IQC dissipation LMI for `delayFilterSS 4`, `mainPlantLoop`,
`piCertBlockNorm`, and `xCertNorm`. -/
theorem neg_hardIQCLMI_mainExample_posDef :
    (-hardIQCLMI (delayFilterSS 4) mainPlantLoop
      (reindexBlockMat piCertBlockNorm) xCertNorm).PosDef := by
  let S : ℝ := 10000
  let scale : ℝ := 1 / (S ^ 2 * 100 * (trXInt : ℝ))
  have hscale_pos : 0 < scale := by norm_num [scale, S, trXInt]
  let Rmat : Matrix ((Fin 6 ⊕ Fin 2) ⊕ Unit) ((Fin 6 ⊕ Fin 2) ⊕ Unit) ℝ :=
    Matrix.reindex lmiIdxEquiv.symm lmiIdxEquiv.symm (lmiCholR.map (Int.cast : ℤ → ℝ))
  let Rpart : Matrix ((Fin 6 ⊕ Fin 2) ⊕ Unit) ((Fin 6 ⊕ Fin 2) ⊕ Unit) ℝ :=
    scale • (Rmatᵀ * Rmat)
  have hRpart_psd : Rpart.PosSemidef := by
    have hRR : (Rmatᵀ * Rmat).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self Rmat
    exact hRR.smul hscale_pos.le
  let Srem : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun a b ↦ (sRemInt a b : ℝ)
  have hSrem_symm : Srem.IsSymm := by
    ext a b
    exact congrArg (Int.cast : ℤ → ℝ) (sRemInt_symm b a)
  have hSrem_dom : ∀ a : Fin 9,
      ∑ b ∈ Finset.univ.erase a, |Srem a b| < Srem a a := by
    intro a
    have hsum_eq :
        (∑ b ∈ Finset.univ.erase a, |Srem a b|) =
          ((sum9Int fun b ↦ if b = a then 0 else |sRemInt a b|) : ℤ) := by
      rw [sum9Int_eq]
      push_cast
      have hfil : Finset.univ.erase a = Finset.univ.filter (fun b : Fin 9 ↦ ¬ b = a) := by
        ext b; simp [Finset.mem_erase]
      rw [hfil, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hba : b = a
      · simp [hba]
      · simp [Srem, hba]
    rw [hsum_eq]
    dsimp only [Srem, Matrix.of_apply]
    exact_mod_cast sRemInt_diagDom a
  have hSrem_pd : Srem.PosDef := posDef_of_isSymm_diagDom hSrem_symm hSrem_dom
  let SremBlock : Matrix ((Fin 6 ⊕ Fin 2) ⊕ Unit) ((Fin 6 ⊕ Fin 2) ⊕ Unit) ℝ :=
    scale • Matrix.reindex lmiIdxEquiv.symm lmiIdxEquiv.symm Srem
  have hSremBlock_pd : SremBlock.PosDef := by
    have hreidx : (Matrix.reindex lmiIdxEquiv.symm lmiIdxEquiv.symm Srem).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, star_trivial]
        exact hSrem_symm.apply _ _
      · let y : Fin 9 → ℝ := fun a ↦ x (lmiIdxEquiv.symm a)
        have hy_ne : y ≠ 0 := fun hy0 ↦ hx (by
          ext i; simpa [y] using congrFun hy0 (lmiIdxEquiv i))
        have hq : x ⬝ᵥ (Matrix.reindex lmiIdxEquiv.symm lmiIdxEquiv.symm Srem *ᵥ x) =
            y ⬝ᵥ (Srem *ᵥ y) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_symm]
          rw [← lmiIdxEquiv.symm.sum_comp]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hy_a : x (lmiIdxEquiv.symm a) = y a := rfl
          rw [hy_a]
          congr 1
          rw [← lmiIdxEquiv.symm.sum_comp]
          simp only [Equiv.apply_symm_apply]
          rfl
        rw [star_trivial, hq]
        simpa only [star_trivial] using hSrem_pd.dotProduct_mulVec_pos hy_ne
    exact hreidx.smul hscale_pos
  have heq : (-hardIQCLMI (delayFilterSS 4) mainPlantLoop
      (reindexBlockMat piCertBlockNorm) xCertNorm) = SremBlock + Rpart := by
    ext i j
    let a : Fin 9 := lmiIdxEquiv i
    let b : Fin 9 := lmiIdxEquiv j
    have hi : i = lmiIdxEquiv.symm a := (lmiIdxEquiv.symm_apply_apply i).symm
    have hj : j = lmiIdxEquiv.symm b := (lmiIdxEquiv.symm_apply_apply j).symm
    rw [hi, hj]
    simp only [Matrix.add_apply, SremBlock, Rpart, Matrix.smul_apply, smul_eq_mul,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      hardIQCLMI_mainExample_entry]
    have hRR : (Rmatᵀ * Rmat) (lmiIdxEquiv.symm a) (lmiIdxEquiv.symm b) =
        ∑ k : Fin 9, (lmiCholR k a : ℝ) * (lmiCholR k b : ℝ) := by
      simp only [Rmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Matrix.map_apply, Equiv.apply_symm_apply]
      exact (lmiIdxEquiv.sum_comp (fun k ↦ (lmiCholR k a : ℝ) * (lmiCholR k b : ℝ)))
    rw [hRR]
    have hrem : Srem a b =
        100000000 * (negLInt a b : ℝ) - ∑ k : Fin 9, (lmiCholR k a : ℝ) * (lmiCholR k b : ℝ) := by
      simp only [Srem, Matrix.of_apply, sRemInt, sum9Int_eq]
      push_cast
      rfl
    rw [hrem]
    have htr_ne : (trXInt : ℝ) ≠ 0 := by norm_num [trXInt]
    dsimp only [scale, S]
    field_simp [htr_ne]
    ring
  rw [heq]
  exact hSremBlock_pd.add_posSemidef hRpart_psd

end CertificateVerification

/-! ### Section 3: Unconditional robust stability of Example 2 (`mainExample_robustlyStable`) -/

section MainExampleStability

private def wpRecStep {n : ℕ} (G : SisoSS n) (f : ℝ → ℝ) (u₁ u₂ : Seq) :
    ℕ → ((Fin n → ℝ) × ℝ × ℝ)
  | 0 =>
    let y0 := u₂ 0
    (0, u₁ 0 + f y0, y0)
  | t + 1 =>
    let prev := wpRecStep G f u₁ u₂ t
    let xnext := G.A *ᵥ prev.1 + prev.2.1 • G.B
    let ynext := G.C ⬝ᵥ xnext + u₂ (t + 1)
    (xnext, u₁ (t + 1) + f ynext, ynext)

@[simp]
private lemma wpRecStep_zero {n : ℕ} (G : SisoSS n) (f : ℝ → ℝ) (u₁ u₂ : Seq) :
    wpRecStep G f u₁ u₂ 0 = (0, u₁ 0 + f (u₂ 0), u₂ 0) := rfl

@[simp]
private lemma wpRecStep_succ {n : ℕ} (G : SisoSS n) (f : ℝ → ℝ) (u₁ u₂ : Seq) (t : ℕ) :
    wpRecStep G f u₁ u₂ (t + 1) =
      let prev := wpRecStep G f u₁ u₂ t
      let xnext := G.A *ᵥ prev.1 + prev.2.1 • G.B
      let ynext := G.C ⬝ᵥ xnext + u₂ (t + 1)
      (xnext, u₁ (t + 1) + f ynext, ynext) := rfl

/-- Well-posedness of any Schur-stable strictly proper `SisoSS n` realization (`G.D = 0`) against
every single-valued total relation `φ` satisfying `IsSlopeRestricted k φ`. -/
theorem isWellPosedFor_of_D_eq_zero {n : ℕ} (G : SisoSS n) (hA : G.A.IsSchurStable)
    (hD : G.D = 0) {k : ℝ} {φ : ℝ → Set ℝ} (htot : IsTotalRel φ) (hsr : IsSlopeRestricted k φ) :
    IsWellPosedFor (G.toCausalL2System hA) φ := by
  classical
  let f : ℝ → ℝ := fun x ↦ Classical.choose (htot x)
  have hf_mem : ∀ x, f x ∈ φ x := fun x ↦ Classical.choose_spec (htot x)
  have hf_uniq : ∀ x y, y ∈ φ x → y = f x := fun x y hy ↦ hsr.unique hy (hf_mem x)
  have hG_ext : (G.toCausalL2System hA).ext = G.outSeq := by
    funext v; exact G.toCausalL2System_ext_eq hA v
  have hsol_rec : ∀ u₁ u₂ e₁ e₂ : Seq, LureSolution (G.toCausalL2System hA) φ u₁ u₂ e₁ e₂ →
      ∀ t : ℕ, e₂ t = G.C ⬝ᵥ G.stateSeq e₁ t + u₂ t ∧ e₁ t = u₁ t + f (e₂ t) := by
    intro u₁ u₂ e₁ e₂ hs t
    refine ⟨?_, ?_⟩
    · have ht := congrFun hs.1 t
      rw [hG_ext, Pi.add_apply, SisoSS.outSeq_apply, hD, zero_mul, add_zero] at ht
      exact ht
    · have ht := hf_uniq (e₂ t) (e₁ t - u₁ t) (hs.2 t)
      linarith
  have hagree : ∀ (T : ℕ) (u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' : Seq),
      (∀ t < T, u₁ t = u₁' t) → (∀ t < T, u₂ t = u₂' t) →
      LureSolution (G.toCausalL2System hA) φ u₁ u₂ e₁ e₂ →
      LureSolution (G.toCausalL2System hA) φ u₁' u₂' e₁' e₂' →
      (∀ t < T, e₁ t = e₁' t) ∧ (∀ t < T, e₂ t = e₂' t) := by
    intro T u₁ u₂ u₁' u₂' e₁ e₂ e₁' e₂' hu₁ hu₂ hs hs'
    have hr := hsol_rec u₁ u₂ e₁ e₂ hs
    have hr' := hsol_rec u₁' u₂' e₁' e₂' hs'
    have hind : ∀ t : ℕ, t < T → e₁ t = e₁' t ∧ e₂ t = e₂' t := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        intro ht
        have hpre : ∀ s < t, e₁ s = e₁' s := fun s hst ↦
          (ih s hst (lt_trans hst ht)).1
        have hst_eq : G.stateSeq e₁ t = G.stateSeq e₁' t :=
          G.stateSeq_eq_of_forall_lt hpre t le_rfl
        have he2 : e₂ t = e₂' t := by
          rw [(hr t).1, (hr' t).1, hst_eq, hu₂ t ht]
        have he1 : e₁ t = e₁' t := by
          rw [(hr t).2, (hr' t).2, hu₁ t ht, he2]
        exact ⟨he1, he2⟩
    exact ⟨fun t ht ↦ (hind t ht).1, fun t ht ↦ (hind t ht).2⟩
  refine ⟨fun u₁ u₂ ↦ ?_, hagree⟩
  let e₁ : Seq := fun t ↦ (wpRecStep G f u₁ u₂ t).2.1
  let e₂ : Seq := fun t ↦ (wpRecStep G f u₁ u₂ t).2.2
  have hst_eq : ∀ t : ℕ, G.stateSeq e₁ t = (wpRecStep G f u₁ u₂ t).1 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => simp [e₁, ih]
  have hsol : LureSolution (G.toCausalL2System hA) φ u₁ u₂ e₁ e₂ := by
    refine ⟨?_, fun t ↦ ?_⟩
    · ext t
      rw [hG_ext, Pi.add_apply, SisoSS.outSeq_apply, hD, zero_mul, add_zero, hst_eq]
      cases t <;> simp [e₂]
    · have hdiff : (e₁ - u₁) t = f (e₂ t) := by
        rw [Pi.sub_apply]
        cases t <;> simp [e₁, e₂]
      rw [hdiff]
      exact hf_mem (e₂ t)
  refine ⟨(e₁, e₂), hsol, ?_⟩
  rintro ⟨e₁', e₂'⟩ hsol'
  have hall : ∀ T : ℕ, (∀ t < T, e₁' t = e₁ t) ∧ (∀ t < T, e₂' t = e₂ t) :=
    fun T ↦ hagree T u₁ u₂ u₁ u₂ e₁' e₂' e₁ e₂ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hsol' hsol
  exact Prod.ext (funext fun t ↦ (hall (t + 1)).1 t (Nat.lt_succ_self t))
    (funext fun t ↦ (hall (t + 1)).2 t (Nat.lt_succ_self t))

/-- Every nonlinearity in `InSlopeClass (2 : WithTop ℝ)` makes `mainPlant1` well-posed. -/
theorem mainPlant1_isWellPosedFor_coe {φ : ℝ → Set ℝ} (hφ : InSlopeClass (2 : WithTop ℝ) φ) :
    IsWellPosedFor (mainPlant1.toCausalL2System mainPlant1_isSchurStable) φ := by
  have hφ' := inSlopeClass_coe_iff.mp hφ
  exact isWellPosedFor_of_D_eq_zero mainPlant1 mainPlant1_isSchurStable rfl hφ'.1 hφ'.2.2.2

/-- Loop-transformed hard IQC property: for any `φ ∈ InSlopeClass (k : WithTop ℝ)` (`0 < k`), the
loop-transformed relation `(w, y) ↦ staticRel φ (w + (1 / k) • y) y` satisfies the hard IQC
defined by `(delayFilterSS N, reindexBlockMat P)` whenever `P ∈ fullBlockMultCone N`. -/
theorem delayFilterSS_satisfiesHardIQC_loop {N : ℕ} (hN : 0 < N)
    {P : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hP : P ∈ fullBlockMultCone N)
    {k : ℝ} {φ : ℝ → Set ℝ} (hφ : InSlopeClass (k : WithTop ℝ) φ) :
    SatisfiesHardIQC (delayFilterSS N) (reindexBlockMat P)
      (fun w y ↦ staticRel φ (w + (1 / k) • y) y) := by
  have hφ' := inSlopeClass_coe_iff.mp hφ
  have hiff := (isSlopeRestricted_iff_sub_inv_mul hφ'.2.2.1).mp hφ'.2.2.2
  intro w y hrel T
  refine Finset.sum_nonneg fun t _ ↦ ?_
  rw [delayFilterSS_out hN, reindexBlockMat_quadForm]
  refine hP.2 _ ((sum_elim_mem_simOrderedCone_iff).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩)
  · by_cases hit : i.val ≤ t <;> by_cases hjt : j.val ≤ t
    · have hi := hrel (t - i.val)
      have hj := hrel (t - j.val)
      have hmono := hiff (w (t - i.val) + (1 / k) * y (t - i.val))
        (w (t - j.val) + (1 / k) * y (t - j.val)) (y (t - i.val)) (y (t - j.val)) hi hj
      simp only [lagWindow_apply, hit, hjt, ↓reduceIte]
      have hid : (w (t - i.val) - w (t - j.val)) * (y (t - i.val) - y (t - j.val)) =
          ((w (t - i.val) + (1 / k) * y (t - i.val) -
            (w (t - j.val) + (1 / k) * y (t - j.val))) -
            (1 / k) * (y (t - i.val) - y (t - j.val))) * (y (t - i.val) - y (t - j.val)) := by
        ring
      linarith
    · have hi := hrel (t - i.val)
      have hmono := hiff (w (t - i.val) + (1 / k) * y (t - i.val)) 0 (y (t - i.val)) 0
        hi hφ.zero_mem
      simp only [lagWindow_apply, hit, hjt, ↓reduceIte, sub_zero]
      have hid : w (t - i.val) * y (t - i.val) =
          ((w (t - i.val) + (1 / k) * y (t - i.val) - 0) -
            (1 / k) * (y (t - i.val) - 0)) * (y (t - i.val) - 0) := by ring
      linarith
    · have hj := hrel (t - j.val)
      have hmono := hiff (w (t - j.val) + (1 / k) * y (t - j.val)) 0 (y (t - j.val)) 0
        hj hφ.zero_mem
      simp only [lagWindow_apply, hit, hjt, ↓reduceIte, zero_sub, neg_mul_neg]
      have hid : w (t - j.val) * y (t - j.val) =
          ((w (t - j.val) + (1 / k) * y (t - j.val) - 0) -
            (1 / k) * (y (t - j.val) - 0)) * (y (t - j.val) - 0) := by ring
      linarith
    · simp [lagWindow_apply, hit, hjt]
  · by_cases hit : i.val ≤ t
    · have hi := hrel (t - i.val)
      have hmono := hiff (w (t - i.val) + (1 / k) * y (t - i.val)) 0 (y (t - i.val)) 0
        hi hφ.zero_mem
      simp only [lagWindow_apply, hit, ↓reduceIte]
      have hid : w (t - i.val) * y (t - i.val) =
          ((w (t - i.val) + (1 / k) * y (t - i.val) - 0) -
            (1 / k) * (y (t - i.val) - 0)) * (y (t - i.val) - 0) := by ring
      linarith
    · simp [lagWindow_apply, hit]

/-- Unconditional robust $\ell^2$-gain stability of `mainPlantLoop` (`G = G₁ - 1 / 2`) against
every monotone nonlinearity `φ ∈ InSlopeClass ⊤ φ`, assuming well-posedness (`IsWellPosedFor`). -/
theorem mainExample_loop_robustlyStable
    (hwp : ∀ φ, InSlopeClass ⊤ φ →
      IsWellPosedFor (mainPlantLoop.toCausalL2System mainPlantLoop_isSchurStable) φ) :
    IsRobustlyStable (mainPlantLoop.toCausalL2System mainPlantLoop_isSchurStable)
      {φ | InSlopeClass ⊤ φ} :=
  stabilityTestConcrete mainPlantLoop mainPlantLoop_isSchurStable hwp (by decide)
    piCertBlockNorm_isSymm piCertBlockNorm_copositive neg_hardIQCLMI_mainExample_posDef
    xCertNorm_posDef.posSemidef xCertNorm_trace_eq_one

/-- **Main Example 2 Theorem**: the scalar discrete-time Lur'e feedback interconnection of
$G_1(z) = \frac{1.1 z + 0.6}{z^2 + 1.8 z + 0.9}$ (`mainPlant1`) is unconditionally robustly
$\ell^2$-gain stable against all total $(0, 2]$-slope-restricted nonlinearities
`{φ | InSlopeClass (2 : WithTop ℝ) φ}`. -/
theorem mainExample_robustlyStable :
    IsRobustlyStable (mainPlant1.toCausalL2System mainPlant1_isSchurStable)
      {φ | InSlopeClass (2 : WithTop ℝ) φ} := by
  have hwp : ∀ φ ∈ {φ | InSlopeClass (2 : WithTop ℝ) φ},
      IsWellPosedFor (mainPlant1.toCausalL2System mainPlant1_isSchurStable) φ :=
    fun _ hφ ↦ mainPlant1_isWellPosedFor_coe hφ
  obtain ⟨γ, hγ, hbound⟩ := stabilityHard_gain (delayFilterSS 4) mainPlantLoop
    mainPlantLoop_isSchurStable (reindexBlockMat piCertBlockNorm)
    (reindexBlockMat_isSymm piCertBlockNorm_isSymm) xCertNorm
    neg_hardIQCLMI_mainExample_posDef xCertNorm_posDef.posSemidef xCertNorm_trace_eq_one
  refine ⟨hwp, 25 / 4 * γ + 1 / 2, by positivity, 0, le_rfl, fun φ hφ u₁ u₂ e₁ e₂ hsol T ↦ ?_⟩
  let Δφ : Seq → Seq → Prop := fun w y ↦ staticRel φ (w + (1 / 2 : ℝ) • y) y
  have hIQC : SatisfiesHardIQC (delayFilterSS 4) (reindexBlockMat piCertBlockNorm) Δφ :=
    delayFilterSS_satisfiesHardIQC_loop (by decide) piCertBlockNorm_mem_fullBlockMultCone hφ
  let u₂' : Seq := u₂ + (1 / 2 : ℝ) • u₁
  let e₂' : Seq := e₂ - (1 / 2 : ℝ) • (e₁ - u₁)
  have hsol' : RelLureSolution (mainPlantLoop.toCausalL2System mainPlantLoop_isSchurStable)
      Δφ u₁ u₂' e₁ e₂' := by
    refine ⟨?_, fun t ↦ ?_⟩
    · ext t
      have he2 := congrFun hsol.1 t
      have hloop := congrFun (mainPlantLoop_ext_eq e₁) t
      simp only [e₂', u₂', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he2 hloop ⊢
      linarith
    · have hmem := hsol.2 t
      have heq : (e₂' + (1 / 2 : ℝ) • (e₁ - u₁)) t = e₂ t := by
        simp only [e₂', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hmem' : (e₁ - u₁) t ∈ φ (e₂ t) := hmem
      rw [← heq] at hmem'
      simpa only [one_div, smul_eq_mul] using hmem'
  have hbd := hbound Δφ hIQC u₁ u₂' e₁ e₂' hsol' T
  have he2_eq : truncL2 T e₂ = truncL2 T e₂' + (1 / 2 : ℝ) • (truncL2 T e₁ - truncL2 T u₁) := by
    rw [← truncL2_sub, ← truncL2_smul, ← truncL2_add]
    refine truncL2_eq_of_forall_lt fun t _ ↦ ?_
    simp only [e₂', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hu2'_le : ‖truncL2 T u₂'‖ ≤ ‖truncL2 T u₂‖ + (1 / 2 : ℝ) * ‖truncL2 T u₁‖ := by
    have hdecomp : truncL2 T u₂' = truncL2 T u₂ + (1 / 2 : ℝ) • truncL2 T u₁ := by
      simp [u₂']
    rw [hdecomp]
    calc ‖truncL2 T u₂ + (1 / 2 : ℝ) • truncL2 T u₁‖
        ≤ ‖truncL2 T u₂‖ + ‖(1 / 2 : ℝ) • truncL2 T u₁‖ := norm_add_le _ _
      _ = ‖truncL2 T u₂‖ + (1 / 2 : ℝ) * ‖truncL2 T u₁‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  set uNorm : ℝ := √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂‖ ^ 2)
  have hu1_le : ‖truncL2 T u₁‖ ≤ uNorm :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hu2_le : ‖truncL2 T u₂‖ ≤ uNorm :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hu'Norm_le : √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂'‖ ^ 2) ≤ (5 / 2 : ℝ) * uNorm := by
    have htri : √(‖truncL2 T u₁‖ ^ 2 + ‖truncL2 T u₂'‖ ^ 2) ≤
        ‖truncL2 T u₁‖ + ‖truncL2 T u₂'‖ := by
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
      nlinarith [norm_nonneg (truncL2 T u₁), norm_nonneg (truncL2 T u₂')]
    linarith
  have he'Norm_le : √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂'‖ ^ 2) ≤ γ * ((5 / 2 : ℝ) * uNorm) :=
    hbd.trans (mul_le_mul_of_nonneg_left hu'Norm_le hγ)
  have he1_le : ‖truncL2 T e₁‖ ≤ γ * ((5 / 2 : ℝ) * uNorm) :=
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))).trans he'Norm_le
  have he2'_le : ‖truncL2 T e₂'‖ ≤ γ * ((5 / 2 : ℝ) * uNorm) :=
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))).trans he'Norm_le
  have he2_le :
      ‖truncL2 T e₂‖ ≤ ‖truncL2 T e₂'‖ + (1 / 2 : ℝ) * (‖truncL2 T e₁‖ + ‖truncL2 T u₁‖) := by
    rw [he2_eq]
    calc ‖truncL2 T e₂' + (1 / 2 : ℝ) • (truncL2 T e₁ - truncL2 T u₁)‖
        ≤ ‖truncL2 T e₂'‖ + ‖(1 / 2 : ℝ) • (truncL2 T e₁ - truncL2 T u₁)‖ := norm_add_le _ _
      _ = ‖truncL2 T e₂'‖ + (1 / 2 : ℝ) * ‖truncL2 T e₁ - truncL2 T u₁‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ ‖truncL2 T e₂'‖ + (1 / 2 : ℝ) * (‖truncL2 T e₁‖ + ‖truncL2 T u₁‖) := by
          gcongr; exact norm_sub_le _ _
  have he_sum : √(‖truncL2 T e₁‖ ^ 2 + ‖truncL2 T e₂‖ ^ 2) ≤ ‖truncL2 T e₁‖ + ‖truncL2 T e₂‖ := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
    nlinarith [norm_nonneg (truncL2 T e₁), norm_nonneg (truncL2 T e₂)]
  linarith

end MainExampleStability

/-! ### Section 4: Appendix A block-order erratum disproofs -/

section AppendixAErrata

/-- Unpermuted Appendix A multiplier matrix `Π` in `Fin 4 ⊕ Fin 4` (raw `10^-5` scaling). -/
noncomputable def piCertBlockRaw : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ :=
  Matrix.reindex (blockEquiv 4).symm (blockEquiv 4).symm (piCertRaw.map (Rat.cast : ℚ → ℝ))

/-- Unpermuted Appendix A Lyapunov matrix `𝒳` placed directly into `Fin 6 ⊕ Fin 2` without
permuting the `(x^G, ξ^Ψ)` blocks into Section 4's `(ξ^Ψ, x^G)` order. -/
noncomputable def xCertRawBlock : Matrix (Fin 6 ⊕ Fin 2) (Fin 6 ⊕ Fin 2) ℝ :=
  Matrix.reindex stateIdxEquiv.symm stateIdxEquiv.symm (xCertRaw.map (Rat.cast : ℚ → ℝ))

/-- Trace-normalized but unpermuted Appendix A Lyapunov matrix `𝒳 / tr(𝒳)` in `Fin 6 ⊕ Fin 2`. -/
noncomputable def xCertUnpermNormBlock : Matrix (Fin 6 ⊕ Fin 2) (Fin 6 ⊕ Fin 2) ℝ :=
  Matrix.of fun i j ↦
    (xCertInt (stateIdxEquiv i) (stateIdxEquiv j) : ℝ) / (trXInt : ℝ)

private theorem single_dotProduct_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (k : ι) :
    Pi.single k (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single k 1) = M k k := by
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma hardIQCLMI_e1_quadForm (G : SisoSS 2)
    (P : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ) (𝒳 : Matrix (Fin 6 ⊕ Fin 2) (Fin 6 ⊕ Fin 2) ℝ) :
    let η : Fin 6 ⊕ Fin 2 → ℝ := Sum.elim (Pi.single (1 : Fin 6) 1) 0
    let ζ : (Fin 6 ⊕ Fin 2) ⊕ Unit → ℝ := Sum.elim η (fun _ ↦ 0)
    ζ ⬝ᵥ ((-hardIQCLMI (delayFilterSS 4) G (reindexBlockMat P) 𝒳) *ᵥ ζ) =
      𝒳 (Sum.inl 1) (Sum.inl 1) - 𝒳 (Sum.inl 2) (Sum.inl 2) -
        P ((blockEquiv 4).symm 2) ((blockEquiv 4).symm 2) := by
  intro η ζ
  have heta_eq : η = Pi.single (Sum.inl 1) 1 := by
    ext (i | j) <;> simp [η, Pi.single_apply]
  have hprodA : prodA (delayFilterSS 4) G *ᵥ η = Pi.single (Sum.inl (2 : Fin 6)) 1 := by
    ext (i | j)
    · simp only [prodA_def, η, Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.mulVec_zero, add_zero, Pi.single_apply]
      fin_cases i <;>
        simp [delayFilterSS_A_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    · simp only [prodA_def, η, Matrix.fromBlocks_mulVec, Sum.elim_inr, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, Matrix.mulVec_zero, Pi.zero_apply,
        Pi.single_apply]
      simp
  have hprodC : prodC (delayFilterSS 4) G *ᵥ η = Pi.single (2 : Fin 8) 1 := by
    ext k
    simp only [prodC_mulVec, η, Matrix.mulVec_zero, add_zero]
    fin_cases k <;>
      simp [delayFilterSS_C_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hX11 : η ⬝ᵥ (𝒳 *ᵥ η) = 𝒳 (Sum.inl 1) (Sum.inl 1) := by
    rw [heta_eq, single_dotProduct_mulVec_single]
  have hX22 : (prodA (delayFilterSS 4) G *ᵥ η) ⬝ᵥ
      (𝒳 *ᵥ (prodA (delayFilterSS 4) G *ᵥ η)) = 𝒳 (Sum.inl 2) (Sum.inl 2) := by
    rw [hprodA, single_dotProduct_mulVec_single]
  have hP22 : (prodC (delayFilterSS 4) G *ᵥ η) ⬝ᵥ
      (reindexBlockMat P *ᵥ (prodC (delayFilterSS 4) G *ᵥ η)) =
      P ((blockEquiv 4).symm 2) ((blockEquiv 4).symm 2) := by
    rw [hprodC, single_dotProduct_mulVec_single, reindexBlockMat_apply]
  rw [Matrix.neg_mulVec, dotProduct_neg, show ζ = Sum.elim η (fun _ ↦ 0) from rfl,
    hardIQCLMI_quadForm, zero_smul, add_zero, zero_smul, add_zero, hX11, hX22, hP22]
  ring

/-- Exact evaluation at `ζ = (Sum.inl (Pi.single 1 1), 0)` of the Section 4 hard IQC LMI when
the unpermuted Appendix A matrix `xCertRawBlock` is tested against any `G : SisoSS 2`:
the `(1, 1)` entry of `-hardIQCLMI (delayFilterSS 4) G ...` equals `-33009261 / 25000 < 0`. -/
theorem not_posDef_hardIQCLMI_unpermuted (G : SisoSS 2) :
    ¬ (-hardIQCLMI (delayFilterSS 4) G
      (reindexBlockMat piCertBlockRaw) xCertRawBlock).PosDef := by
  intro hpd
  let η : Fin 6 ⊕ Fin 2 → ℝ := Sum.elim (Pi.single (1 : Fin 6) 1) 0
  let ζ : (Fin 6 ⊕ Fin 2) ⊕ Unit → ℝ := Sum.elim η (fun _ ↦ 0)
  have hζ_ne : ζ ≠ 0 := fun hz ↦ by
    have h1 := congrFun hz (Sum.inl (Sum.inl 1))
    simp [ζ, η] at h1
  have hpos : 0 < ζ ⬝ᵥ ((-hardIQCLMI (delayFilterSS 4) G
      (reindexBlockMat piCertBlockRaw) xCertRawBlock) *ᵥ ζ) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hζ_ne
  have hquad : ζ ⬝ᵥ ((-hardIQCLMI (delayFilterSS 4) G
      (reindexBlockMat piCertBlockRaw) xCertRawBlock) *ᵥ ζ) = -33009261 / 25000 := by
    rw [hardIQCLMI_e1_quadForm G piCertBlockRaw xCertRawBlock]
    simp only [xCertRawBlock, piCertBlockRaw, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Matrix.map_apply, xCertRaw_apply, piCertRaw_apply]
    push_cast
    change (xCertInt (stateIdxEquiv (Sum.inl 1)) (stateIdxEquiv (Sum.inl 1)) : ℝ) / 100000 -
        (xCertInt (stateIdxEquiv (Sum.inl 2)) (stateIdxEquiv (Sum.inl 2)) : ℝ) / 100000 -
        (piCertInt 2 2 : ℝ) / 100000 = -33009261 / 25000
    change (xCertInt 1 1 : ℝ) / 100000 - (xCertInt 2 2 : ℝ) / 100000 -
        (piCertInt 2 2 : ℝ) / 100000 = -33009261 / 25000
    rw [xCertInt_11, xCertInt_22, piCertInt_22]
    norm_num
  linarith [hpos, hquad]

/-- Even after dividing both `piCertRaw` and unpermuted `xCertRawBlock` by `xCertRaw.trace`,
the Section 4 hard IQC LMI still fails negative definiteness for every plant `G : SisoSS 2`. -/
theorem not_posDef_hardIQCLMI_unpermuted_traceNorm (G : SisoSS 2) :
    ¬ (-hardIQCLMI (delayFilterSS 4) G
      (reindexBlockMat piCertBlockNorm) xCertUnpermNormBlock).PosDef := by
  intro hpd
  let η : Fin 6 ⊕ Fin 2 → ℝ := Sum.elim (Pi.single (1 : Fin 6) 1) 0
  let ζ : (Fin 6 ⊕ Fin 2) ⊕ Unit → ℝ := Sum.elim η (fun _ ↦ 0)
  have hζ_ne : ζ ≠ 0 := fun hz ↦ by
    have h1 := congrFun hz (Sum.inl (Sum.inl 1))
    simp [ζ, η] at h1
  have hpos : 0 < ζ ⬝ᵥ ((-hardIQCLMI (delayFilterSS 4) G
      (reindexBlockMat piCertBlockNorm) xCertUnpermNormBlock) *ᵥ ζ) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hζ_ne
  have hquad : ζ ⬝ᵥ ((-hardIQCLMI (delayFilterSS 4) G
      (reindexBlockMat piCertBlockNorm) xCertUnpermNormBlock) *ᵥ ζ) =
      -132037044 / (trXInt : ℝ) := by
    rw [hardIQCLMI_e1_quadForm G piCertBlockNorm xCertUnpermNormBlock]
    simp only [xCertUnpermNormBlock, piCertBlockNorm, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, piCertNormMat, Matrix.of_apply]
    change (xCertInt (stateIdxEquiv (Sum.inl 1)) (stateIdxEquiv (Sum.inl 1)) : ℝ) / (trXInt : ℝ) -
        (xCertInt (stateIdxEquiv (Sum.inl 2)) (stateIdxEquiv (Sum.inl 2)) : ℝ) / (trXInt : ℝ) -
        (piCertInt 2 2 : ℝ) / (trXInt : ℝ) = -132037044 / (trXInt : ℝ)
    change (xCertInt 1 1 : ℝ) / (trXInt : ℝ) - (xCertInt 2 2 : ℝ) / (trXInt : ℝ) -
        (piCertInt 2 2 : ℝ) / (trXInt : ℝ) = -132037044 / (trXInt : ℝ)
    rw [xCertInt_11, xCertInt_22, piCertInt_22]
    ring
  have hneg : (-132037044 / (trXInt : ℝ)) < 0 := by norm_num [trXInt]
  linarith [hpos, hquad, hneg]

end AppendixAErrata

end Papers.arxiv_2607_23599
