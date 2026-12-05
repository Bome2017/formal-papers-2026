module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2609_03061.ConleyZehnderBlockEval

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Reindex
import TauCeti.Analysis.Matrix.PosDef

/-!
# Conley–Zehnder Comparison Theorems (`thmlast`, `thmgen2`) and Counterexamples

This module formalizes the repaired Conley–Zehnder normal-form comparison theorems
(`Theorem \ref{thmlast}` and `Theorem \ref{thmgen2}`) from Section 6 of Sylvain E. Cappell and
Edward Y. Miller, *Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`), under
standard Lean axioms:

* **Repaired `Theorem \ref{thmlast}`** (`clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform`,
  `_of_isSymm`, `_fin_one`, and existence form `exists_smooth_path_thmlast` via
  `exists_smooth_path_conj_isCZStandardBlockSum`).
* **Repaired `Theorem \ref{thmgen2}`** (`hzMaslovIndex_sub_clmMaslovIndex_eq_conj_czBlock`,
  `_of_loxodromic_eq`, `_fin_one`, and existence form `exists_smooth_paths_thmgen2`).
* **Counterexamples** witnessing both the opposite sign on `Fin 1` (`thmlast_sign_counterexample`,
  `thmgen2_sign_counterexample`) and the nonvanishing Type 3 loxodromic term on `Fin 2` even when
  `G[M]` is complex symmetric (`thmlast_loxodromic_counterexample`,
  `thmgen2_loxodromic_counterexample`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_03061

open Complex Filter Matrix Polynomial Set Topology
open Matrix.UnitaryGroup (coe_detCircle coe_souriau detCircle souriau)
open TauCeti (coe_unitaryTorusHom unitaryTorusHom)
open scoped _root_.ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real unitInterval

/-- Real normed algebra structure on square real matrices via the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealCZC {m : Type*} [Fintype m] [DecidableEq m] :
    NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Repaired `Theorem \ref{thmlast}` and `Theorem \ref{thmgen2}` -/

section MainComparisonTheorems

/-- **Exact Conley–Zehnder comparison identity (repaired `Theorem \ref{thmlast}`)**: for any
`M ∈ Sp(2m, ℝ)` and any continuous path `P : [0, 1] → Sp(2m, ℝ)` with `P 0 = 1` conjugating
`M` to a standard block sum `IsCZStandardBlockSum (P 1 * M * (P 1)⁻¹)`,
`μ_CLM(L₀, (P·M·P⁻¹)·L₀) + μ_HZ(u ↦ H(M, u)) = -(hzEC(K(G[M])) - clmEC(G[M])) - loxCount(M)`.
Note both the opposite sign relative to the informal statement of `\ref{thmlast}` and the
loxodromic Type 3 correction `-loxodromicBlockCount M`. -/
theorem clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform {m : ℕ}
    {M : Matrix.symplecticGroup (Fin m) ℝ} {P : ℝ → Matrix.symplecticGroup (Fin m) ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hP0 : P 0 = 1)
    (hP1 : IsCZStandardBlockSum (P 1 * M * (P 1)⁻¹)) :
    (clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin m))
        (fun t ↦ symplecticAct (P t * M * (P t)⁻¹).1 (refLagrangian (Fin m))) : ℝ) +
        (hzMaslovIndex 0 1 (iwasawaDeform M) : ℝ) =
      -(hzEndpointCorrection (unitaryInclusion (unitaryRetract M)) -
          clmEndpointCorrection (unitaryRetract M)) -
        (loxodromicBlockCount M : ℝ) := by
  let γ : ℝ → Matrix.symplecticGroup (Fin m) ℝ := fun t ↦ P t * M * (P t)⁻¹
  have hPinv : ContinuousOn (fun t ↦ (P t)⁻¹) (Icc 0 1) := by
    refine ContinuousOn.comp (Continuous.continuousOn (Continuous.subtype_mk ?_ _)) hP
      (Set.mapsTo_univ _ _)
    exact ((continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
      continuous_const).congr fun A ↦ (SymplecticGroup.coe_inv A).symm
  have hγ : ContinuousOn γ (Icc 0 1) := (hP.mul continuousOn_const).mul hPinv
  have hγ_hz : hzMaslovIndex 0 1 γ = 0 := by
    rw [show γ = fun t ↦ P t * M * (P t)⁻¹ from rfl,
      hzMaslovIndex_conj zero_le_one continuousOn_const hP, hzMaslovIndex_const zero_le_one]
  have hγ0 : γ 0 = M := by simp [γ, hP0]
  have hcomp := hzMaslovIndex_sub_clmMaslovIndex_eq zero_le_one hγ
  have hIw1 : hzMaslovIndex 0 1 (iwasawaDeform (γ 1)) = 0 :=
    hzMaslovIndex_iwasawaDeform_of_isCZStandardBlockSum hP1
  have hEC1 : hzEndpointCorrection (unitaryInclusion (unitaryRetract (γ 1))) -
      clmEndpointCorrection (unitaryRetract (γ 1)) = -(loxodromicBlockCount M : ℝ) := by
    have h := endpointCorrection_diff_of_isCZStandardBlockSum hP1
    rwa [loxodromicBlockCount_conj] at h
  rw [hγ_hz, hγ0, hIw1, hEC1] at hcomp
  dsimp only [γ] at hcomp
  linarith

/-- **Symmetric-frame specialization of repaired `Theorem \ref{thmlast}`**: when `G[M]` is
complex symmetric (`G[M]ᵀ = G[M]`),
`μ_CLM(L₀, (P·M·P⁻¹)·L₀) + μ_HZ(u ↦ H(M, u)) = -(loxodromicBlockCount M : ℤ)`. -/
theorem clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform_of_isSymm {m : ℕ}
    {M : Matrix.symplecticGroup (Fin m) ℝ} {P : ℝ → Matrix.symplecticGroup (Fin m) ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hP0 : P 0 = 1)
    (hP1 : IsCZStandardBlockSum (P 1 * M * (P 1)⁻¹))
    (hSymm : (unitaryRetract M : Matrix (Fin m) (Fin m) ℂ).IsSymm) :
    clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin m))
        (fun t ↦ symplecticAct (P t * M * (P t)⁻¹).1 (refLagrangian (Fin m))) +
        hzMaslovIndex 0 1 (iwasawaDeform M) =
      -(loxodromicBlockCount M : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  have h := clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform hP hP0 hP1
  rw [hzEndpointCorrection_unitaryInclusion_of_isSymm hSymm, sub_self, neg_zero] at h
  rw [Int.cast_add, Int.cast_neg, Int.cast_natCast]
  linarith

/-- **`Fin 1` (`Sp(2, ℝ)`) specialization of repaired `Theorem \ref{thmlast}`**:
`μ_CLM(L₀, (P·M·P⁻¹)·L₀) = -μ_HZ(u ↦ H(M, u))` unconditionally. -/
theorem clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform_fin_one
    {M : Matrix.symplecticGroup (Fin 1) ℝ} {P : ℝ → Matrix.symplecticGroup (Fin 1) ℝ}
    (hP : ContinuousOn P (Icc 0 1)) (hP0 : P 0 = 1)
    (hP1 : IsCZStandardBlockSum (P 1 * M * (P 1)⁻¹)) :
    clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
        (fun t ↦ symplecticAct (P t * M * (P t)⁻¹).1 (refLagrangian (Fin 1))) =
      -hzMaslovIndex 0 1 (iwasawaDeform M) := by
  have h := clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform_of_isSymm hP hP0 hP1
    (by ext i j; rw [Subsingleton.elim i j]; rfl)
  rw [loxodromicBlockCount_fin_one] at h
  omega

/-- **Existence form of repaired `Theorem \ref{thmlast}`**: every `M ∈ Sp(2m, ℝ)` with distinct
eigenvalues admits a $C^\infty$ path `P : [0, 1] → Sp(2m, ℝ)` with `P 0 = 1` conjugating `M` to
standard Conley–Zehnder block form `IsCZStandardBlockSum (P 1 * M * (P 1)⁻¹)` and satisfying the
exact comparison identity. -/
theorem exists_smooth_path_thmlast {m : ℕ} (M : Matrix.symplecticGroup (Fin m) ℝ)
    (hnodup : (M.1.map Complex.ofReal).charpoly.roots.Nodup) :
    ∃ P : ℝ → Matrix.symplecticGroup (Fin m) ℝ,
      ContDiff ℝ ⊤ (fun t ↦ (P t : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) ∧
      P 0 = 1 ∧
      IsCZStandardBlockSum (P 1 * M * (P 1)⁻¹) ∧
      (clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin m))
          (fun t ↦ symplecticAct (P t * M * (P t)⁻¹).1 (refLagrangian (Fin m))) : ℝ) +
          (hzMaslovIndex 0 1 (iwasawaDeform M) : ℝ) =
        -(hzEndpointCorrection (unitaryInclusion (unitaryRetract M)) -
            clmEndpointCorrection (unitaryRetract M)) -
          (loxodromicBlockCount M : ℝ) := by
  obtain ⟨P, hPcd, hP0, hP1⟩ := exists_smooth_path_conj_isCZStandardBlockSum M hnodup
  have hPcont : ContinuousOn P (Icc 0 1) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hPcd.continuous.continuousOn
  exact ⟨P, hPcd, hP0, hP1,
    clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform hPcont hP0 hP1⟩

/-- **Repaired `Theorem \ref{thmgen2}`**: for any continuous path `M : [a, b] → Sp(2m, ℝ)` (`a ≤ b`)
and any continuous paths `X, Y : [0, 1] → Sp(2m, ℝ)` with `X 0 = 1`, `Y 0 = 1` conjugating `M a`
and `M b` into standard Conley–Zehnder block sums, the non-symmetric `hzEC - clmEC` endpoint
discrepancies cancel identically, leaving the reversed sign `(μ_CLM(Y) - μ_CLM(X))` plus the
loxodromic block difference `loxCount(M b) - loxCount(M a)`. -/
theorem hzMaslovIndex_sub_clmMaslovIndex_eq_conj_czBlock {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup (Fin m) ℝ} (hM : ContinuousOn M (Icc a b))
    {X Y : ℝ → Matrix.symplecticGroup (Fin m) ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hX0 : X 0 = 1)
    (hX1 : IsCZStandardBlockSum (X 1 * M a * (X 1)⁻¹))
    (hY : ContinuousOn Y (Icc 0 1)) (hY0 : Y 0 = 1)
    (hY1 : IsCZStandardBlockSum (Y 1 * M b * (Y 1)⁻¹)) :
    hzMaslovIndex a b M -
        clmMaslovIndex a b (fun _ ↦ refLagrangian (Fin m))
          (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin m))) =
      (clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin m))
          (fun u ↦ symplecticAct (Y u * M b * (Y u)⁻¹).1 (refLagrangian (Fin m))) -
        clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin m))
          (fun u ↦ symplecticAct (X u * M a * (X u)⁻¹).1 (refLagrangian (Fin m)))) +
        ((loxodromicBlockCount (M b) : ℤ) - (loxodromicBlockCount (M a) : ℤ)) := by
  apply Int.cast_injective (α := ℝ)
  have hgen := hzMaslovIndex_sub_clmMaslovIndex_eq hab hM
  have hXa := clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform hX hX0 hX1
  have hYb := clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform hY hY0 hY1
  simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast]
  linarith

/-- **Equal-loxodromic-count specialization of repaired `Theorem \ref{thmgen2}`**: when
`loxodromicBlockCount (M a) = loxodromicBlockCount (M b)`, the difference equals
`μ_CLM(Y · M(b) · Y⁻¹) - μ_CLM(X · M(a) · X⁻¹)`. -/
theorem hzMaslovIndex_sub_clmMaslovIndex_eq_conj_czBlock_of_loxodromic_eq {m : ℕ} {a b : ℝ}
    (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup (Fin m) ℝ} (hM : ContinuousOn M (Icc a b))
    {X Y : ℝ → Matrix.symplecticGroup (Fin m) ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hX0 : X 0 = 1)
    (hX1 : IsCZStandardBlockSum (X 1 * M a * (X 1)⁻¹))
    (hY : ContinuousOn Y (Icc 0 1)) (hY0 : Y 0 = 1)
    (hY1 : IsCZStandardBlockSum (Y 1 * M b * (Y 1)⁻¹))
    (hlox : loxodromicBlockCount (M a) = loxodromicBlockCount (M b)) :
    hzMaslovIndex a b M -
        clmMaslovIndex a b (fun _ ↦ refLagrangian (Fin m))
          (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin m))) =
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin m))
          (fun u ↦ symplecticAct (Y u * M b * (Y u)⁻¹).1 (refLagrangian (Fin m))) -
        clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin m))
          (fun u ↦ symplecticAct (X u * M a * (X u)⁻¹).1 (refLagrangian (Fin m))) := by
  have h := hzMaslovIndex_sub_clmMaslovIndex_eq_conj_czBlock hab hM hX hX0 hX1 hY hY0 hY1
  rw [hlox, sub_self, add_zero] at h
  exact h

/-- **`Fin 1` (`Sp(2, ℝ)`) specialization of repaired `Theorem \ref{thmgen2}`**. -/
theorem hzMaslovIndex_sub_clmMaslovIndex_eq_conj_czBlock_fin_one {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup (Fin 1) ℝ} (hM : ContinuousOn M (Icc a b))
    {X Y : ℝ → Matrix.symplecticGroup (Fin 1) ℝ}
    (hX : ContinuousOn X (Icc 0 1)) (hX0 : X 0 = 1)
    (hX1 : IsCZStandardBlockSum (X 1 * M a * (X 1)⁻¹))
    (hY : ContinuousOn Y (Icc 0 1)) (hY0 : Y 0 = 1)
    (hY1 : IsCZStandardBlockSum (Y 1 * M b * (Y 1)⁻¹)) :
    hzMaslovIndex a b M -
        clmMaslovIndex a b (fun _ ↦ refLagrangian (Fin 1))
          (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin 1))) =
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
          (fun u ↦ symplecticAct (Y u * M b * (Y u)⁻¹).1 (refLagrangian (Fin 1))) -
        clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
          (fun u ↦ symplecticAct (X u * M a * (X u)⁻¹).1 (refLagrangian (Fin 1))) :=
  hzMaslovIndex_sub_clmMaslovIndex_eq_conj_czBlock_of_loxodromic_eq hab hM hX hX0 hX1 hY hY0 hY1
    (by rw [loxodromicBlockCount_fin_one, loxodromicBlockCount_fin_one])

/-- **Existence form of repaired `Theorem \ref{thmgen2}`**: when `M a` and `M b` have distinct
eigenvalues, there exist $C^\infty$ paths `X, Y : [0, 1] → Sp(2m, ℝ)` from `1` into
`IsCZStandardBlockSum` satisfying the repaired `Theorem \ref{thmgen2}` identity. -/
theorem exists_smooth_paths_thmgen2 {m : ℕ} {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup (Fin m) ℝ} (hM : ContinuousOn M (Icc a b))
    (ha_nodup : ((M a).1.map Complex.ofReal).charpoly.roots.Nodup)
    (hb_nodup : ((M b).1.map Complex.ofReal).charpoly.roots.Nodup) :
    ∃ X Y : ℝ → Matrix.symplecticGroup (Fin m) ℝ,
      ContDiff ℝ ⊤ (fun t ↦ (X t : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) ∧
      ContDiff ℝ ⊤ (fun t ↦ (Y t : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)) ∧
      X 0 = 1 ∧ Y 0 = 1 ∧
      IsCZStandardBlockSum (X 1 * M a * (X 1)⁻¹) ∧
      IsCZStandardBlockSum (Y 1 * M b * (Y 1)⁻¹) ∧
      hzMaslovIndex a b M -
          clmMaslovIndex a b (fun _ ↦ refLagrangian (Fin m))
            (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin m))) =
        (clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin m))
            (fun u ↦ symplecticAct (Y u * M b * (Y u)⁻¹).1 (refLagrangian (Fin m))) -
          clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin m))
            (fun u ↦ symplecticAct (X u * M a * (X u)⁻¹).1 (refLagrangian (Fin m)))) +
          ((loxodromicBlockCount (M b) : ℤ) - (loxodromicBlockCount (M a) : ℤ)) := by
  obtain ⟨X, hXcd, hX0, hX1⟩ := exists_smooth_path_conj_isCZStandardBlockSum (M a) ha_nodup
  obtain ⟨Y, hYcd, hY0, hY1⟩ := exists_smooth_path_conj_isCZStandardBlockSum (M b) hb_nodup
  have hXc : ContinuousOn X (Icc 0 1) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hXcd.continuous.continuousOn
  have hYc : ContinuousOn Y (Icc 0 1) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hYcd.continuous.continuousOn
  exact ⟨X, Y, hXcd, hYcd, hX0, hY0, hX1, hY1,
    hzMaslovIndex_sub_clmMaslovIndex_eq_conj_czBlock hab hM hXc hX0 hX1 hYc hY0 hY1⟩

end MainComparisonTheorems

/-! ### 2. Counterexamples to Sign and Loxodromic Omissions in `thmlast` and `thmgen2` -/

section Counterexamples

private lemma contDiff_of_entries_czc {m : Type*} [Fintype m] [DecidableEq m]
    {f : ℝ → Matrix m m ℝ} (hf : ∀ i j, ContDiff ℝ ⊤ (fun t ↦ f t i j)) :
    ContDiff ℝ ⊤ f :=
  (({ toFun := fun g i j ↦ g (i, j), invFun := fun M p ↦ M p.1 p.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
      (m × m → ℝ) ≃ₗ[ℝ] Matrix m m ℝ).toLinearMap.toContinuousLinearMap.contDiff
    (n := (⊤ : WithTop ℕ∞))).comp (contDiff_pi.mpr fun p ↦ hf p.1 p.2)

private lemma unitary_realify_mul_iwasawa_blocks_czc {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (R R' α : Matrix n n ℝ) :
    ((unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) * Matrix.fromBlocks R 0 0 R' *
        Matrix.fromBlocks 1 α 0 1).toBlocks₁₁ = (U : Matrix n n ℂ).map Complex.re * R ∧
      ((unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) * Matrix.fromBlocks R 0 0 R' *
        Matrix.fromBlocks 1 α 0 1).toBlocks₂₁ = (U : Matrix n n ℂ).map Complex.im * R := by
  have hU : (unitaryInclusion U : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      Matrix.fromBlocks ((U : Matrix n n ℂ).map Complex.re) (-((U : Matrix n n ℂ).map Complex.im))
        ((U : Matrix n n ℂ).map Complex.im) ((U : Matrix n n ℂ).map Complex.re) := by
    ext (i | i) (j | j) <;> simp [coe_unitaryInclusion, realify_apply_inl_inl,
      realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr]
  rw [hU, fromBlocks_multiply, fromBlocks_multiply]
  simp

private lemma symplecticBlockSum_zero_right {k : ℕ} (A : Matrix.symplecticGroup (Fin k) ℝ)
    (B : Matrix.symplecticGroup (Fin 0) ℝ) : symplecticBlockSum A B = A := by
  refine Subtype.ext ?_
  have hfin (x : Fin (k + 0)) : finSumFinEquiv.symm x = Sum.inl x :=
    finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
  ext (i | i) (j | j) <;>
    simp [coe_symplecticBlockSum, Matrix.reindex_apply, Matrix.symplecticSum_def, hfin,
      Equiv.sumSumSumComm]

private lemma isCZStandardBlockSum_czHyperbolic (β : ℝ) (hβ : β ≠ 0) (habs : |β| ≠ 1) :
    IsCZStandardBlockSum (czHyperbolicBlock β hβ) := by
  rw [← symplecticBlockSum_zero_right (czHyperbolicBlock β hβ) 1]
  exact .hyperbolic β hβ habs (.zero _)

private lemma isCZStandardBlockSum_czLoxodromic {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsin : Real.sin θ ≠ 0) :
    IsCZStandardBlockSum (czLoxodromicBlock r θ hr0.ne') := by
  rw [← symplecticBlockSum_zero_right (czLoxodromicBlock r θ hr0.ne') 1]
  exact .loxodromic r θ hr0 hr1 hsin (.zero _)

private lemma clmMaslovIndex_rot_hyperbolic_path :
    let H := czHyperbolicBlock 2 (by norm_num)
    let γ : ℝ → Matrix.symplecticGroup (Fin 1) ℝ :=
      fun t ↦ planarRot (t * (Real.pi / 4)) * H * (planarRot (t * (Real.pi / 4)))⁻¹
    clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
        (fun t ↦ symplecticAct (γ t).1 (refLagrangian (Fin 1))) = 1 ∧
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
        (fun t ↦ symplecticAct (γ (1 - t)).1 (refLagrangian (Fin 1))) = -1 := by
  intro H γ
  let a : ℝ → ℝ := fun θ ↦ (section6DivergencePath 2 (by norm_num) θ).1.toBlocks₁₁ 0 0
  let c : ℝ → ℝ := fun θ ↦ (section6DivergencePath 2 (by norm_num) θ).1.toBlocks₂₁ 0 0
  have ha_pos (θ : ℝ) : 0 < a θ := by
    dsimp [a]
    rw [(coe_section6DivergencePath_blocks 2 (by norm_num) θ).1]
    have h1 := Real.cos_sq_add_sin_sq θ
    have hc2 : 0 ≤ Real.cos θ ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    nlinarith
  let φ : ℝ → ℝ := fun θ ↦ Real.arctan (c θ / a θ)
  have hφ_cont : Continuous φ := by
    have ha_cont : Continuous a := by
      rw [show a = fun θ ↦ 2 * Real.cos θ ^ 2 + 2⁻¹ * Real.sin θ ^ 2 from
        funext fun θ ↦ (coe_section6DivergencePath_blocks 2 (by norm_num) θ).1]
      fun_prop
    have hc_cont : Continuous c := by
      rw [show c = fun θ ↦ Real.cos θ * Real.sin θ * (2 - 2⁻¹) from
        funext fun θ ↦ (coe_section6DivergencePath_blocks 2 (by norm_num) θ).2.2.1]
      fun_prop
    exact Real.continuous_arctan.comp (hc_cont.div ha_cont fun θ ↦ (ha_pos θ).ne')
  have hsour_val (θ : ℝ) :
      (souriau (unitaryRetract (section6DivergencePath 2 (by norm_num) θ)) :
        Matrix (Fin 1) (Fin 1) ℂ) 0 0 = (Circle.exp (2 * φ θ) : ℂ) := by
    let r : ℝ := Real.sqrt (a θ ^ 2 + c θ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha_pos θ)) (sq_nonneg _))
    have hcos_φ : Real.cos (φ θ) = a θ / r := by
      rw [show φ θ = Real.arctan (c θ / a θ) from rfl, Real.cos_arctan, one_div]
      have hsq : Real.sqrt (1 + (c θ / a θ) ^ 2) = r / a θ := by
        rw [show 1 + (c θ / a θ) ^ 2 = (a θ ^ 2 + c θ ^ 2) / (a θ ^ 2) by
              field_simp [(ha_pos θ).ne'],
          Real.sqrt_div (by positivity), Real.sqrt_sq (ha_pos θ).le]
      rw [hsq, inv_div]
    have hsin_φ : Real.sin (φ θ) = c θ / r := by
      rw [show φ θ = Real.arctan (c θ / a θ) from rfl, Real.sin_arctan]
      have hsq : Real.sqrt (1 + (c θ / a θ) ^ 2) = r / a θ := by
        rw [show 1 + (c θ / a θ) ^ 2 = (a θ ^ 2 + c θ ^ 2) / (a θ ^ 2) by
              field_simp [(ha_pos θ).ne'],
          Real.sqrt_div (by positivity), Real.sqrt_sq (ha_pos θ).le]
      rw [hsq, div_div_div_cancel_right₀ (ha_pos θ).ne']
    let U₀ : Matrix.unitaryGroup (Fin 1) ℂ :=
      TauCeti.unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp (φ θ)
    have hmul_e : (section6DivergencePath 2 (by norm_num) θ).1 *ᵥ
          Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0 =
        r • ((unitaryInclusion U₀).1 *ᵥ Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0) := by
      have hcol : (section6DivergencePath 2 (by norm_num) θ).1 *ᵥ
          Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0 =
          Sum.elim (fun _ : Fin 1 ↦ a θ) (fun _ : Fin 1 ↦ c θ) := by
        ext (i | i) <;> rw [Subsingleton.elim i 0] <;>
          simp [a, c, toBlocks₁₁, toBlocks₂₁, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rw [hcol]
      have hU₀_re : RCLike.re ((U₀ : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = a θ / r := by
        simp [U₀, coe_unitaryTorusHom, Circle.coe_exp, hcos_φ]
      have hU₀_im : RCLike.im ((U₀ : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = c θ / r := by
        simp [U₀, coe_unitaryTorusHom, Circle.coe_exp, hsin_φ]
      ext (i | i) <;> rw [Subsingleton.elim i 0]
      · simp only [coe_unitaryInclusion, realify_apply_inl_inl, realify_apply_inl_inr,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.isValue,
          Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_one,
          mul_zero, add_zero, hU₀_re]
        field_simp [hr_pos.ne']
      · simp only [coe_unitaryInclusion, realify_apply_inr_inl, realify_apply_inr_inr,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.isValue,
          Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_one,
          mul_zero, add_zero, hU₀_im]
        field_simp [hr_pos.ne']
    have hact : symplecticAct (unitaryInclusion U₀).1 (refLagrangian (Fin 1)) =
        symplecticAct (section6DivergencePath 2 (by norm_num) θ).1 (refLagrangian (Fin 1)) := by
      ext v
      have hvec_smul (w : Fin 1 ⊕ Fin 1 → ℝ) (hw : w ∈ refLagrangian (Fin 1)) :
          w = w (.inl 0) • Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0 := by
        ext (i | i) <;> rw [Subsingleton.elim i 0]
        · simp
        · simpa using (mem_refLagrangian.mp hw) 0
      constructor
      · intro hy
        obtain ⟨w, hw, rfl⟩ := mem_symplecticAct.mp hy
        refine mem_symplecticAct.mpr
          ⟨(r⁻¹ * w (.inl 0)) • Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0,
            mem_refLagrangian.mpr (fun _ ↦ by simp), ?_⟩
        calc (section6DivergencePath 2 (by norm_num) θ).1 *ᵥ
              ((r⁻¹ * w (.inl 0)) • Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0)
            = (r⁻¹ * w (.inl 0)) • ((section6DivergencePath 2 (by norm_num) θ).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0) := mulVec_smul _ _ _
          _ = (r⁻¹ * w (.inl 0)) • (r • ((unitaryInclusion U₀).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0)) := by rw [hmul_e]
          _ = w (.inl 0) • ((unitaryInclusion U₀).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0) := by
                rw [smul_smul, mul_comm r⁻¹ (w (.inl 0)), mul_assoc, inv_mul_cancel₀ hr_pos.ne',
                  mul_one]
          _ = (unitaryInclusion U₀).1 *ᵥ w := by
                conv_rhs => rw [hvec_smul w hw]; rw [mulVec_smul]
      · intro hy
        obtain ⟨w, hw, rfl⟩ := mem_symplecticAct.mp hy
        refine mem_symplecticAct.mpr
          ⟨(r * w (.inl 0)) • Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0,
            mem_refLagrangian.mpr (fun _ ↦ by simp), ?_⟩
        calc (unitaryInclusion U₀).1 *ᵥ
              ((r * w (.inl 0)) • Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0)
            = (r * w (.inl 0)) • ((unitaryInclusion U₀).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0) := mulVec_smul _ _ _
          _ = w (.inl 0) • (r • ((unitaryInclusion U₀).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0)) := by
                rw [smul_smul, mul_comm r (w (.inl 0))]
          _ = w (.inl 0) • ((section6DivergencePath 2 (by norm_num) θ).1 *ᵥ
                Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) 0) := by rw [hmul_e]
          _ = (section6DivergencePath 2 (by norm_num) θ).1 *ᵥ w := by
                conv_rhs => rw [hvec_smul w hw]; rw [mulVec_smul]
    have hsour_eq : souriau (unitaryRetract (section6DivergencePath 2 (by norm_num) θ)) =
        souriau U₀ := by
      have hl1 := lagrangianSouriau_symplecticAct (section6DivergencePath 2 (by norm_num) θ)
      have hl2 := lagrangianSouriau_eq_souriau
        (isLagrangian_symplecticAct (section6DivergencePath 2 (by norm_num) θ).2
          (isLagrangian_refLagrangian (Fin 1))) hact
      exact hl1.symm.trans hl2
    rw [hsour_eq, coe_souriau]
    simp [U₀, coe_unitaryTorusHom, Circle.coe_exp, ← Complex.exp_add, two_mul]
  have hroots_path (f : ℝ → ℝ) (t : ℝ) :
      (souriau (unitaryRetract (section6DivergencePath 2 (by norm_num) (f t))) :
        Matrix (Fin 1) (Fin 1) ℂ).charpoly.roots =
        Finset.univ.val.map (fun _ : Fin 1 ↦ (Circle.exp (2 * φ (f t)) : ℂ)) := by
    have hmat : (souriau (unitaryRetract (section6DivergencePath 2 (by norm_num) (f t))) :
        Matrix (Fin 1) (Fin 1) ℂ) =
        Matrix.diagonal (fun _ : Fin 1 ↦ (Circle.exp (2 * φ (f t)) : ℂ)) := by
      ext i j; fin_cases i; fin_cases j; exact hsour_val (f t)
    have hcp : (souriau (unitaryRetract (section6DivergencePath 2 (by norm_num) (f t))) :
        Matrix (Fin 1) (Fin 1) ℂ).charpoly =
        ∏ _j : Fin 1, (X - C (Circle.exp (2 * φ (f t)) : ℂ)) := by
      rw [hmat, Matrix.charpoly_diagonal]
    rw [hcp, Finset.prod_eq_multiset_prod, ← Function.comp_def (fun z : ℂ ↦ X - C z),
      ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
  have hcd_sec := contDiff_section6DivergencePath 2 (by norm_num)
  have hcont_sec : Continuous (section6DivergencePath 2 (by norm_num)) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr hcd_sec.continuous
  have hφ0 : φ 0 = 0 := by
    simp [φ, c, (coe_section6DivergencePath_blocks 2 (by norm_num) 0).2.2.1]
  have hφ_pos : 0 < φ (Real.pi / 4) := by
    dsimp [φ]
    rw [Real.arctan_pos]
    refine div_pos ?_ (ha_pos _)
    dsimp [c]
    rw [(coe_section6DivergencePath_blocks 2 (by norm_num) (Real.pi / 4)).2.2.1,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    norm_num
  have hφ_ub : φ (Real.pi / 4) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hceil_pi4 : ⌈2 * φ (Real.pi / 4) / (2 * Real.pi)⌉ = 1 := by
    rw [show 2 * φ (Real.pi / 4) / (2 * Real.pi) = φ (Real.pi / 4) / Real.pi by
      field_simp [Real.pi_ne_zero], Int.ceil_eq_iff]
    exact ⟨by simp only [Int.cast_one, sub_self]; exact div_pos hφ_pos Real.pi_pos,
      by simp only [Int.cast_one]; rw [div_le_one Real.pi_pos]; linarith⟩
  have hceil_0 : ⌈2 * φ 0 / (2 * Real.pi)⌉ = 0 := by simp [hφ0]
  have hf_cont : ContinuousOn γ (Icc 0 1) :=
    (hcont_sec.comp (continuous_id.mul continuous_const)).continuousOn
  have hg_cont : ContinuousOn (fun t ↦ γ (1 - t)) (Icc 0 1) :=
    (hcont_sec.comp ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
  constructor
  · rw [clmMaslovIndex_eq_sum_souriau_crossing zero_le_one hf_cont
        (lam' := fun _ t ↦ Circle.exp (2 * φ (t * (Real.pi / 4))))
        (fun _ ↦ (Circle.isCoveringMap_exp.continuous.comp
          (continuous_const.mul (hφ_cont.comp (continuous_id.mul continuous_const)))).continuousOn)
        (fun t _ ↦ hroots_path (fun s ↦ s * (Real.pi / 4)) t),
      Fin.sum_univ_one,
      circleCrossingNumber_eq_ceil_sub_ceil zero_le_one
        (θ := fun t ↦ 2 * φ (t * (Real.pi / 4)))
        (continuous_const.mul (hφ_cont.comp (continuous_id.mul continuous_const))).continuousOn
        (fun _ _ ↦ rfl)]
    simp [hceil_0, hceil_pi4]
  · rw [clmMaslovIndex_eq_sum_souriau_crossing zero_le_one hg_cont
        (lam' := fun _ t ↦ Circle.exp (2 * φ ((1 - t) * (Real.pi / 4))))
        (fun _ ↦ (Circle.isCoveringMap_exp.continuous.comp
          (continuous_const.mul (hφ_cont.comp
            ((continuous_const.sub continuous_id).mul continuous_const)))).continuousOn)
        (fun t _ ↦ hroots_path (fun s ↦ (1 - s) * (Real.pi / 4)) t),
      Fin.sum_univ_one,
      circleCrossingNumber_eq_ceil_sub_ceil zero_le_one
        (θ := fun t ↦ 2 * φ ((1 - t) * (Real.pi / 4)))
        (continuous_const.mul (hφ_cont.comp
          ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn
        (fun _ _ ↦ rfl)]
    simp [hceil_0, hceil_pi4]

/-- **Counterexample to the sign in `Theorem \ref{thmlast}`** (`n = Fin 1`): for
`M = R(π/4) · diag(2, 2⁻¹) · R(-π/4)` and `P(t) = R(-tπ/4)`, `M` has distinct eigenvalues
`{2, 2⁻¹}` not containing `-1` and `G[M]` is symmetric, yet
`μ_CLM(L₀, (P·M·P⁻¹)·L₀) = -1` while `μ_HZ(u ↦ H(M, u)) = +1`. -/
theorem thmlast_sign_counterexample :
    ∃ (M : Matrix.symplecticGroup (Fin 1) ℝ) (P : ℝ → Matrix.symplecticGroup (Fin 1) ℝ),
      ContDiff ℝ ⊤ (fun t ↦ (P t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ∧
      P 0 = 1 ∧
      IsCZStandardBlockSum (P 1 * M * (P 1)⁻¹) ∧
      (M.1.map Complex.ofReal).charpoly.roots.Nodup ∧
      (-1 : ℂ) ∉ (M.1.map Complex.ofReal).charpoly.roots ∧
      (unitaryRetract M : Matrix (Fin 1) (Fin 1) ℂ).IsSymm ∧
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
        (fun t ↦ symplecticAct (P t * M * (P t)⁻¹).1 (refLagrangian (Fin 1))) = -1 ∧
      hzMaslovIndex 0 1 (iwasawaDeform M) = 1 := by
  let H := czHyperbolicBlock 2 (by norm_num)
  let M := planarRot (Real.pi / 4) * H * (planarRot (Real.pi / 4))⁻¹
  let P : ℝ → Matrix.symplecticGroup (Fin 1) ℝ := fun t ↦ planarRot (-(t * (Real.pi / 4)))
  have hP_cd : ContDiff ℝ ⊤ (fun t ↦ (P t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :=
    contDiff_planarRot.comp (contDiff_id.mul contDiff_const).neg
  have hP_cont : ContinuousOn P (Icc 0 1) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hP_cd.continuous.continuousOn
  have hP0 : P 0 = 1 := by dsimp [P]; rw [zero_mul, neg_zero, planarRot_zero]
  have hP_conj (t : ℝ) : P t * M * (P t)⁻¹ =
      planarRot ((1 - t) * (Real.pi / 4)) * H * (planarRot ((1 - t) * (Real.pi / 4)))⁻¹ := by
    have hmul : P t * planarRot (Real.pi / 4) = planarRot ((1 - t) * (Real.pi / 4)) := by
      dsimp [P]
      rw [← planarRot_add]
      congr 1; ring
    calc P t * (planarRot (Real.pi / 4) * H * (planarRot (Real.pi / 4))⁻¹) * (P t)⁻¹
        = (P t * planarRot (Real.pi / 4)) * H * (P t * planarRot (Real.pi / 4))⁻¹ := by group
      _ = planarRot ((1 - t) * (Real.pi / 4)) * H *
            (planarRot ((1 - t) * (Real.pi / 4)))⁻¹ := by rw [hmul]
  have hP1 : IsCZStandardBlockSum (P 1 * M * (P 1)⁻¹) := by
    rw [hP_conj 1]
    simp only [sub_self, zero_mul, planarRot_zero, one_mul, inv_one, mul_one]
    exact isCZStandardBlockSum_czHyperbolic 2 (by norm_num) (by norm_num)
  have hroots_M : (M.1.map Complex.ofReal).charpoly.roots = {(2 : ℂ), ((2 : ℝ)⁻¹ : ℂ)} := by
    have hcp : (M.1.map Complex.ofReal).charpoly = (H.1.map Complex.ofReal).charpoly := by
      have hm : M.1.map Complex.ofReal =
          ((planarRot (Real.pi / 4)).1.map Complex.ofReal) * (H.1.map Complex.ofReal) *
            (((planarRot (Real.pi / 4))⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ).1.map
              Complex.ofReal) := by
        dsimp only [M]
        rw [Submonoid.coe_mul, Submonoid.coe_mul, map_ofReal_mul_czc, map_ofReal_mul_czc]
      have hinv : (((planarRot (Real.pi / 4))⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ).1.map
          Complex.ofReal) * ((planarRot (Real.pi / 4)).1.map Complex.ofReal) = 1 := by
        rw [← map_ofReal_mul_czc,
          show ((planarRot (Real.pi / 4))⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ).1 *
            (planarRot (Real.pi / 4)).1 = 1 from
            congrArg Subtype.val (inv_mul_cancel (planarRot (Real.pi / 4)))]
        exact Matrix.map_one Complex.ofReal rfl Complex.ofReal_one
      rw [hm, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    have hdiag : H.1.map Complex.ofReal = Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (2 : ℂ))
        (fun _ : Fin 1 ↦ ((2 : ℝ)⁻¹ : ℂ))) := by
      ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [H, coe_czHyperbolicBlock])
    rw [hcp, hdiag, Matrix.charpoly_diagonal, Fintype.prod_sum_type, Finset.univ_unique,
      Finset.prod_singleton, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr]
    have hne : (X - C (2 : ℂ)) * (X - C ((2 : ℝ)⁻¹ : ℂ)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hclm : clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
      (fun t ↦ symplecticAct (P t * M * (P t)⁻¹).1 (refLagrangian (Fin 1))) = -1 := by
    rw [show (fun t ↦ symplecticAct (P t * M * (P t)⁻¹).1 (refLagrangian (Fin 1))) =
        (fun t ↦ symplecticAct (planarRot ((1 - t) * (Real.pi / 4)) * H *
          (planarRot ((1 - t) * (Real.pi / 4)))⁻¹).1 (refLagrangian (Fin 1))) from
      funext fun t ↦ by rw [hP_conj t]]
    exact clmMaslovIndex_rot_hyperbolic_path.2
  have hhz := clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform_fin_one hP_cont hP0 hP1
  refine ⟨M, P, hP_cd, hP0, hP1, ?_, ?_, ?_, hclm, by omega⟩
  · rw [hroots_M, Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton]
    exact ⟨by norm_num, Multiset.nodup_singleton _⟩
  · rw [hroots_M, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    norm_num
  · ext i j; rw [Subsingleton.elim i j]; rfl

/-- **Counterexample to the sign in `Theorem \ref{thmgen2}`** (`n = Fin 1`): for
`M(t) = R(tπ/4) · diag(2, 2⁻¹) · R(-tπ/4)`, `X(u) = 1`, `Y(u) = R(-uπ/4)`,
`μ_HZ(M) - μ_CLM(L₀, M·L₀) = -1`, whereas the informal `μ_CLM(X) - μ_CLM(Y)` equals `+1` (and the
repaired `μ_CLM(Y) - μ_CLM(X)` equals `-1`). -/
theorem thmgen2_sign_counterexample :
    ∃ (M X Y : ℝ → Matrix.symplecticGroup (Fin 1) ℝ),
      ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ∧
      ContDiff ℝ ⊤ (fun t ↦ (X t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ∧
      ContDiff ℝ ⊤ (fun t ↦ (Y t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ∧
      X 0 = 1 ∧ Y 0 = 1 ∧
      IsCZStandardBlockSum (X 1 * M 0 * (X 1)⁻¹) ∧
      IsCZStandardBlockSum (Y 1 * M 1 * (Y 1)⁻¹) ∧
      ((M 0).1.map Complex.ofReal).charpoly.roots.Nodup ∧
      ((M 1).1.map Complex.ofReal).charpoly.roots.Nodup ∧
      (-1 : ℂ) ∉ ((M 0).1.map Complex.ofReal).charpoly.roots ∧
      (-1 : ℂ) ∉ ((M 1).1.map Complex.ofReal).charpoly.roots ∧
      hzMaslovIndex 0 1 M - clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
        (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin 1))) = -1 ∧
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
        (fun u ↦ symplecticAct (X u * M 0 * (X u)⁻¹).1 (refLagrangian (Fin 1))) = 0 ∧
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
        (fun u ↦ symplecticAct (Y u * M 1 * (Y u)⁻¹).1 (refLagrangian (Fin 1))) = -1 := by
  let H := czHyperbolicBlock 2 (by norm_num)
  let M : ℝ → Matrix.symplecticGroup (Fin 1) ℝ :=
    fun t ↦ planarRot (t * (Real.pi / 4)) * H * (planarRot (t * (Real.pi / 4)))⁻¹
  let X : ℝ → Matrix.symplecticGroup (Fin 1) ℝ := fun _ ↦ 1
  let Y : ℝ → Matrix.symplecticGroup (Fin 1) ℝ := fun t ↦ planarRot (-(t * (Real.pi / 4)))
  have hM_cd : ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
    have heq : (fun t ↦ (M t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) =
        fun t ↦ (planarRot (t * (Real.pi / 4))).1 * H.1 * (planarRot (-(t * (Real.pi / 4)))).1 :=
      funext fun t ↦ by dsimp only [M]; rw [Submonoid.coe_mul, Submonoid.coe_mul, planarRot_inv]
    rw [heq]
    exact ((contDiff_planarRot.comp (contDiff_id.mul contDiff_const)).mul contDiff_const).mul
      (contDiff_planarRot.comp (contDiff_id.mul contDiff_const).neg)
  have hY_cd : ContDiff ℝ ⊤ (fun t ↦ (Y t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :=
    contDiff_planarRot.comp (contDiff_id.mul contDiff_const).neg
  have hX1 : IsCZStandardBlockSum (X 1 * M 0 * (X 1)⁻¹) := by
    simp only [X, M, zero_mul, planarRot_zero, one_mul, inv_one, mul_one]
    exact isCZStandardBlockSum_czHyperbolic 2 (by norm_num) (by norm_num)
  have hY_conj (t : ℝ) : Y t * M 1 * (Y t)⁻¹ =
      planarRot ((1 - t) * (Real.pi / 4)) * H * (planarRot ((1 - t) * (Real.pi / 4)))⁻¹ := by
    have hmul : Y t * planarRot (Real.pi / 4) = planarRot ((1 - t) * (Real.pi / 4)) := by
      dsimp [Y]
      rw [← planarRot_add]
      congr 1; ring
    calc Y t * (planarRot (1 * (Real.pi / 4)) * H * (planarRot (1 * (Real.pi / 4)))⁻¹) * (Y t)⁻¹
        = (Y t * planarRot (Real.pi / 4)) * H * (Y t * planarRot (Real.pi / 4))⁻¹ := by
          simp only [one_mul]; group
      _ = planarRot ((1 - t) * (Real.pi / 4)) * H *
            (planarRot ((1 - t) * (Real.pi / 4)))⁻¹ := by rw [hmul]
  have hY1 : IsCZStandardBlockSum (Y 1 * M 1 * (Y 1)⁻¹) := by
    rw [hY_conj 1]
    simp only [sub_self, zero_mul, planarRot_zero, one_mul, inv_one, mul_one]
    exact isCZStandardBlockSum_czHyperbolic 2 (by norm_num) (by norm_num)
  have hroots_H : (H.1.map Complex.ofReal).charpoly.roots = {(2 : ℂ), ((2 : ℝ)⁻¹ : ℂ)} := by
    have hdiag : H.1.map Complex.ofReal = Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (2 : ℂ))
        (fun _ : Fin 1 ↦ ((2 : ℝ)⁻¹ : ℂ))) := by
      ext (i | i) (j | j) <;> (fin_cases i; fin_cases j; simp [H, coe_czHyperbolicBlock])
    rw [hdiag, Matrix.charpoly_diagonal, Fintype.prod_sum_type, Finset.univ_unique,
      Finset.prod_singleton, Finset.prod_singleton, Sum.elim_inl, Sum.elim_inr]
    have hne : (Polynomial.X - C (2 : ℂ)) * (Polynomial.X - C ((2 : ℝ)⁻¹ : ℂ)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have hroots_M0 : ((M 0).1.map Complex.ofReal).charpoly.roots =
      {(2 : ℂ), ((2 : ℝ)⁻¹ : ℂ)} := by
    have hM0 : M 0 = H := by simp [M]
    rw [hM0, hroots_H]
  have hroots_M1 : ((M 1).1.map Complex.ofReal).charpoly.roots =
      {(2 : ℂ), ((2 : ℝ)⁻¹ : ℂ)} := by
    have hcp : ((M 1).1.map Complex.ofReal).charpoly = (H.1.map Complex.ofReal).charpoly := by
      have hm : (M 1).1.map Complex.ofReal =
          ((planarRot (Real.pi / 4)).1.map Complex.ofReal) * (H.1.map Complex.ofReal) *
            (((planarRot (Real.pi / 4))⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ).1.map
              Complex.ofReal) := by
        dsimp only [M]
        rw [one_mul, Submonoid.coe_mul, Submonoid.coe_mul, map_ofReal_mul_czc, map_ofReal_mul_czc]
      have hinv : (((planarRot (Real.pi / 4))⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ).1.map
          Complex.ofReal) * ((planarRot (Real.pi / 4)).1.map Complex.ofReal) = 1 := by
        rw [← map_ofReal_mul_czc,
          show ((planarRot (Real.pi / 4))⁻¹ : Matrix.symplecticGroup (Fin 1) ℝ).1 *
            (planarRot (Real.pi / 4)).1 = 1 from
            congrArg Subtype.val (inv_mul_cancel (planarRot (Real.pi / 4)))]
        exact Matrix.map_one Complex.ofReal rfl Complex.ofReal_one
      rw [hm, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
    rw [hcp, hroots_H]
  have hnodup0 : ((M 0).1.map Complex.ofReal).charpoly.roots.Nodup := by
    rw [hroots_M0, Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton]
    exact ⟨by norm_num, Multiset.nodup_singleton _⟩
  have hnodup1 : ((M 1).1.map Complex.ofReal).charpoly.roots.Nodup := by
    rw [hroots_M1, Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton]
    exact ⟨by norm_num, Multiset.nodup_singleton _⟩
  have hno_neg1_0 : (-1 : ℂ) ∉ ((M 0).1.map Complex.ofReal).charpoly.roots := by
    rw [hroots_M0, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    norm_num
  have hno_neg1_1 : (-1 : ℂ) ∉ ((M 1).1.map Complex.ofReal).charpoly.roots := by
    rw [hroots_M1, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    norm_num
  have hhz_M : hzMaslovIndex 0 1 M = 0 := by
    have hR_cont : ContinuousOn (fun t : ℝ ↦ planarRot (t * (Real.pi / 4))) (Icc 0 1) :=
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
        (contDiff_planarRot.comp (contDiff_id.mul contDiff_const)).continuous.continuousOn
    rw [show M = fun t ↦ planarRot (t * (Real.pi / 4)) * H *
        (planarRot (t * (Real.pi / 4)))⁻¹ from rfl,
      hzMaslovIndex_conj zero_le_one continuousOn_const hR_cont, hzMaslovIndex_const zero_le_one]
  have hclm_M : clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
      (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin 1))) = 1 :=
    clmMaslovIndex_rot_hyperbolic_path.1
  have hclm_X : clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
      (fun u ↦ symplecticAct (X u * M 0 * (X u)⁻¹).1 (refLagrangian (Fin 1))) = 0 := by
    simp only [X, one_mul, inv_one, mul_one, clmMaslovIndex_const]
  have hclm_Y : clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 1))
      (fun u ↦ symplecticAct (Y u * M 1 * (Y u)⁻¹).1 (refLagrangian (Fin 1))) = -1 := by
    rw [show (fun u ↦ symplecticAct (Y u * M 1 * (Y u)⁻¹).1 (refLagrangian (Fin 1))) =
        (fun u ↦ symplecticAct (planarRot ((1 - u) * (Real.pi / 4)) * H *
          (planarRot ((1 - u) * (Real.pi / 4)))⁻¹).1 (refLagrangian (Fin 1))) from
      funext fun u ↦ by rw [hY_conj u]]
    exact clmMaslovIndex_rot_hyperbolic_path.2
  exact ⟨M, X, Y, hM_cd, contDiff_const, hY_cd, rfl,
    by dsimp [Y]; rw [zero_mul, neg_zero, planarRot_zero], hX1, hY1,
    hnodup0, hnodup1, hno_neg1_0, hno_neg1_1,
    by rw [hhz_M, hclm_M]; norm_num, hclm_X, hclm_Y⟩

private def diagTorus2 (z : Circle) : Matrix.unitaryGroup (Fin 2) ℂ :=
  unitaryTorusHom (Fin 2) (fun i ↦ if i = 0 then 1 else z)

private lemma coe_diagTorus2 (z : Circle) :
    (diagTorus2 z : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else (z : ℂ)) := by
  rw [diagTorus2, coe_unitaryTorusHom]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagTorus2_one : diagTorus2 1 = 1 := by
  dsimp [diagTorus2]
  rw [← map_one (unitaryTorusHom (Fin 2))]
  congr 1; funext i; split_ifs <;> rfl

private lemma diagTorus2_inv (z : Circle) : (diagTorus2 z)⁻¹ = diagTorus2 z⁻¹ := by
  dsimp [diagTorus2]
  rw [← map_inv]
  congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]

private lemma diagTorus2_mul (z w : Circle) : diagTorus2 z * diagTorus2 w = diagTorus2 (z * w) := by
  dsimp [diagTorus2]
  rw [← map_mul]
  congr 1; funext i; fin_cases i <;> simp

private lemma loxodromic_counterexample_data :
    let B := czLoxodromicBlock (1 / 2) (Real.pi / 3) (by norm_num)
    let D := diagTorus2 (Circle.exp (Real.pi / 2))
    let M₀ := unitaryInclusion D * B * (unitaryInclusion D)⁻¹
    let P : ℝ → Matrix.symplecticGroup (Fin 2) ℝ :=
      fun t ↦ unitaryInclusion (diagTorus2 (Circle.exp (-(t * (Real.pi / 2)))))
    ContDiff ℝ ⊤ (fun t ↦ (P t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
    P 0 = 1 ∧
    IsCZStandardBlockSum (P 1 * M₀ * (P 1)⁻¹) ∧
    (M₀.1.map Complex.ofReal).charpoly.roots.Nodup ∧
    (-1 : ℂ) ∉ (M₀.1.map Complex.ofReal).charpoly.roots ∧
    (unitaryRetract M₀ : Matrix (Fin 2) (Fin 2) ℂ).IsSymm ∧
    clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
      (fun t ↦ symplecticAct (P t * M₀ * (P t)⁻¹).1 (refLagrangian (Fin 2))) = -1 ∧
    hzMaslovIndex 0 1 (iwasawaDeform M₀) = 0 := by
  intro B D M₀ P
  have hsin_pi3 : Real.sin (Real.pi / 3) ≠ 0 := by rw [Real.sin_pi_div_three]; positivity
  have hP_cd : ContDiff ℝ ⊤ (fun t ↦ (P t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) :=
    contDiff_of_entries_czc fun i j ↦ by
      rcases i with i | i <;> rcases j with j | j <;> (fin_cases i <;> fin_cases j) <;>
        simp only [P, coe_unitaryInclusion, realify_apply_inl_inl, realify_apply_inl_inr,
          realify_apply_inr_inl, realify_apply_inr_inr, coe_diagTorus2, Matrix.diagonal_apply,
          Fin.mk_zero, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
          RCLike.re_to_complex, RCLike.im_to_complex, Complex.one_re, Complex.one_im,
          Complex.zero_re, Complex.zero_im, neg_zero, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
        fun_prop
  have hP_cont : ContinuousOn P (Icc 0 1) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hP_cd.continuous.continuousOn
  have hP0 : P 0 = 1 := by
    dsimp [P]; rw [zero_mul, neg_zero, Circle.exp_zero, diagTorus2_one, map_one]
  have hP_conj (t : ℝ) : P t * M₀ * (P t)⁻¹ =
      unitaryInclusion (diagTorus2 (Circle.exp ((1 - t) * (Real.pi / 2)))) * B *
        (unitaryInclusion (diagTorus2 (Circle.exp ((1 - t) * (Real.pi / 2)))))⁻¹ := by
    have hmul : P t * unitaryInclusion D =
        unitaryInclusion (diagTorus2 (Circle.exp ((1 - t) * (Real.pi / 2)))) := by
      dsimp [P, D]
      rw [← map_mul, diagTorus2_mul, ← Circle.exp_add]
      exact congrArg (fun θ ↦ unitaryInclusion (diagTorus2 (Circle.exp θ))) (by ring)
    calc P t * (unitaryInclusion D * B * (unitaryInclusion D)⁻¹) * (P t)⁻¹
        = (P t * unitaryInclusion D) * B * (P t * unitaryInclusion D)⁻¹ := by group
      _ = unitaryInclusion (diagTorus2 (Circle.exp ((1 - t) * (Real.pi / 2)))) * B *
            (unitaryInclusion (diagTorus2 (Circle.exp ((1 - t) * (Real.pi / 2)))))⁻¹ := by
          rw [hmul]
  have hP1_eq : P 1 * M₀ * (P 1)⁻¹ = B := by
    rw [hP_conj 1]
    have h1 : diagTorus2 (Circle.exp ((1 - (1 : ℝ)) * (Real.pi / 2))) = 1 := by
      rw [sub_self, zero_mul, Circle.exp_zero, diagTorus2_one]
    rw [h1, map_one, one_mul, inv_one, mul_one]
  have hP1 : IsCZStandardBlockSum (P 1 * M₀ * (P 1)⁻¹) := by
    rw [hP1_eq]
    exact isCZStandardBlockSum_czLoxodromic (by norm_num) (by norm_num) hsin_pi3
  have hroots_B : (B.1.map Complex.ofReal).charpoly.roots =
      {((1 / 2 : ℝ) : ℂ) * Circle.exp (Real.pi / 3),
        ((1 / 2 : ℝ) : ℂ) * Circle.exp (-(Real.pi / 3)),
        ((2 : ℝ) : ℂ) * Circle.exp (Real.pi / 3),
        ((2 : ℝ) : ℂ) * Circle.exp (-(Real.pi / 3))} := by
    rw [charpoly_czLoxodromicBlock (1 / 2) (Real.pi / 3) (by norm_num),
      roots_four_linear_factors]
    norm_num
  have hcp_M0 : (M₀.1.map Complex.ofReal).charpoly = (B.1.map Complex.ofReal).charpoly := by
    have hm : M₀.1.map Complex.ofReal =
        ((unitaryInclusion D).1.map Complex.ofReal) * (B.1.map Complex.ofReal) *
          (((unitaryInclusion D)⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1.map Complex.ofReal) := by
      dsimp only [M₀]
      rw [Submonoid.coe_mul, Submonoid.coe_mul, map_ofReal_mul_czc, map_ofReal_mul_czc]
    have hinv : (((unitaryInclusion D)⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1.map
        Complex.ofReal) * ((unitaryInclusion D).1.map Complex.ofReal) = 1 := by
      rw [← map_ofReal_mul_czc,
        show ((unitaryInclusion D)⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1 *
          (unitaryInclusion D).1 = 1 from
          congrArg Subtype.val (inv_mul_cancel (unitaryInclusion D))]
      exact Matrix.map_one Complex.ofReal rfl Complex.ofReal_one
    rw [hm, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hroots_M0 : (M₀.1.map Complex.ofReal).charpoly.roots =
      (B.1.map Complex.ofReal).charpoly.roots := by rw [hcp_M0]
  let c3 := Real.cos (Real.pi / 3)
  let s3 := Real.sin (Real.pi / 3)
  have hc3 : c3 = 1 / 2 := Real.cos_pi_div_three
  have hs3 : s3 = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hnodup : (M₀.1.map Complex.ofReal).charpoly.roots.Nodup := by
    rw [hroots_M0, hroots_B]
    have hexp_p : (Circle.exp (Real.pi / 3) : ℂ) =
        (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
      rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast; ring
    have hexp_m : (Circle.exp (-(Real.pi / 3)) : ℂ) =
        (1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
      rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast; ring
    have hsqrt_pos : 0 < Real.sqrt 3 := by positivity
    simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.nodup_singleton, and_true, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals
      intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [hexp_p, hexp_m, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_one,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one] at hre him
      linarith [hsqrt_pos]
  have hno_neg1 : (-1 : ℂ) ∉ (M₀.1.map Complex.ofReal).charpoly.roots := by
    rw [hroots_M0, hroots_B]
    intro h
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
    rcases h with h | h | h | h <;> have hn := congrArg norm h <;>
      simp only [norm_mul, Circle.norm_coe, norm_neg, norm_one, Complex.norm_real,
        Real.norm_eq_abs] at hn <;> norm_num at hn
  let U₀mat : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(c3 : ℂ), Complex.I * (s3 : ℂ); Complex.I * (s3 : ℂ), (c3 : ℂ)]
  have hU₀_mem : U₀mat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hcs : (c3 : ℂ) ^ 2 + (s3 : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi / 3)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₀mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_I]
    · linear_combination hcs - (s3 : ℂ) ^ 2 * Complex.I_sq
    · ring
    · ring
    · linear_combination hcs - (s3 : ℂ) ^ 2 * Complex.I_sq
  let U₀ : Matrix.unitaryGroup (Fin 2) ℂ := ⟨U₀mat, hU₀_mem⟩
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 2]
  have hR₀_pos : R₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM₀_fac : M₀.1 = (unitaryInclusion U₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) *
      Matrix.fromBlocks R₀ 0 0 R₀⁻¹ * Matrix.fromBlocks 1 0 0 1 := by
    have hD_inv : ((unitaryInclusion D)⁻¹ : Matrix.symplecticGroup (Fin 2) ℝ).1 =
        (unitaryInclusion (diagTorus2 (Circle.exp (-(Real.pi / 2))))).1 := by
      dsimp [D]
      rw [← map_inv, diagTorus2_inv, Circle.exp_neg]
    have hR₀_inv : R₀⁻¹ = Matrix.diagonal ![2, 1 / 2] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [show R₀ = Matrix.diagonal ![1 / 2, 2] from rfl, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    have hD_i : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
      simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]
    rw [Matrix.fromBlocks_one, Matrix.mul_one, hR₀_inv]
    change (unitaryInclusion D).1 * B.1 * ((unitaryInclusion D)⁻¹ :
        Matrix.symplecticGroup (Fin 2) ℝ).1 = _
    rw [hD_inv]
    ext (i | i) (j | j) <;> (fin_cases i <;> fin_cases j) <;>
      simp [D, coe_unitaryInclusion, coe_diagTorus2, hD_i, B, coe_czLoxodromicBlock,
        rotMat2_def, U₀, U₀mat, R₀, c3, s3, hc3, hs3, realify_apply_inl_inl,
        realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr, Matrix.mul_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;>
      ring
  obtain ⟨hU₀_eq, -, -, -⟩ := eq_iwasawa_factors_of_eq_mul hR₀_pos hM₀_fac
  have hSymm0 : (unitaryRetract M₀ : Matrix (Fin 2) (Fin 2) ℂ).IsSymm := by
    rw [hU₀_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₀, U₀mat]
  let γ : ℝ → Matrix.symplecticGroup (Fin 2) ℝ := fun t ↦ P t * M₀ * (P t)⁻¹
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have hPi : ContinuousOn (fun t ↦ (P t)⁻¹) (Icc 0 1) := by
      refine ContinuousOn.comp (Continuous.continuousOn (Continuous.subtype_mk ?_ _)) hP_cont
        (Set.mapsTo_univ _ _)
      exact ((continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
        continuous_const).congr fun A ↦ (SymplecticGroup.coe_inv A).symm
    exact (hP_cont.mul continuousOn_const).mul hPi
  have hdet_re_pos (t : ℝ) :
      0 < ((detCircle (unitaryRetract (γ t)) : Circle) : ℂ).re := by
    let φ := (1 - t) * (Real.pi / 2)
    have hiw := congrArg Subtype.val (iwasawa_decomposition (γ t))
    simp only [Submonoid.coe_mul, coe_iwasawaDiag, coe_iwasawaUnipotent] at hiw
    have hZ : (γ t).1.toBlocks₁₁.map Complex.ofReal +
          Complex.I • (γ t).1.toBlocks₂₁.map Complex.ofReal =
        (unitaryRetract (γ t) : Matrix (Fin 2) (Fin 2) ℂ) *
          (gramBlock (γ t).1 ^ (1 / 2 : ℝ)).map Complex.ofReal := by
      have hb := unitary_realify_mul_iwasawa_blocks_czc (unitaryRetract (γ t))
        (gramBlock (γ t).1 ^ (1 / 2 : ℝ)) (gramBlock (γ t).1 ^ (-(1 / 2 : ℝ)))
        (symmShearBlock (γ t).1)
      rw [← hiw] at hb
      rw [hb.1, hb.2, map_ofReal_mul_czc, map_ofReal_mul_czc, ← smul_mul_assoc, ← add_mul]
      congr 1; ext i j
      simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, mul_comm Complex.I,
        Complex.re_add_im]
    have hZ_det_eq : ((γ t).1.toBlocks₁₁.map Complex.ofReal +
          Complex.I • (γ t).1.toBlocks₂₁.map Complex.ofReal).det =
        ((detCircle (unitaryRetract (γ t)) : Circle) : ℂ) *
          ((gramBlock (γ t).1 ^ (1 / 2 : ℝ)).det : ℂ) := by
      rw [hZ, Matrix.det_mul, coe_detCircle]
      congr 1
      simpa [Complex.ofRealHom] using (RingHom.map_det Complex.ofRealHom _).symm
    have hZ_calc : ((γ t).1.toBlocks₁₁.map Complex.ofReal +
          Complex.I • (γ t).1.toBlocks₂₁.map Complex.ofReal).det =
        (((1 / 4 : ℝ) * Real.cos φ ^ 2 + Real.sin φ ^ 2 : ℝ) : ℂ) +
          (((1 / 4 - 1 : ℝ) * Real.sin φ * Real.cos φ : ℝ) : ℂ) * Complex.I := by
      have hγt : γ t =
          unitaryInclusion (diagTorus2 (Circle.exp φ)) * B *
            (unitaryInclusion (diagTorus2 (Circle.exp φ)))⁻¹ := hP_conj t
      have hDinv : ((unitaryInclusion (diagTorus2 (Circle.exp φ)))⁻¹ :
          Matrix.symplecticGroup (Fin 2) ℝ).1 =
          (unitaryInclusion (diagTorus2 (Circle.exp (-φ)))).1 := by
        rw [← map_inv, diagTorus2_inv, Circle.exp_neg]
      have hUexp (θ : ℝ) :
          (unitaryInclusion (diagTorus2 (Circle.exp θ)) :
            Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
            Matrix.fromBlocks (Matrix.diagonal ![1, Real.cos θ])
              (Matrix.diagonal ![0, -Real.sin θ])
              (Matrix.diagonal ![0, Real.sin θ])
              (Matrix.diagonal ![1, Real.cos θ]) := by
        ext (i | i) (j | j) <;> (fin_cases i <;> fin_cases j) <;>
          simp only [coe_unitaryInclusion, realify_apply_inl_inl, realify_apply_inl_inr,
            realify_apply_inr_inl, realify_apply_inr_inr, coe_diagTorus2, Matrix.diagonal_apply,
            Fin.mk_zero, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte,
            RCLike.re_to_complex, RCLike.im_to_complex, Complex.one_re, Complex.one_im,
            Complex.zero_re, Complex.zero_im, neg_zero, Circle.coe_exp,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hγt, Matrix.det_fin_two]
      simp only [Submonoid.coe_mul, hDinv, hUexp, B, coe_czLoxodromicBlock]
      dsimp only [rotMat2_def]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.zero_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, zero_ne_one,
        one_ne_zero, ↓reduceIte, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_neg,
        Real.sin_neg]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, one_mul, mul_one] <;>
        · ring_nf
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
          nlinarith [Real.cos_sq_add_sin_sq φ]
    have hR_det_pos : 0 < (gramBlock (γ t).1 ^ (1 / 2 : ℝ)).det := by
      have hH := Matrix.isStrictlyPositive_iff_posDef.2 (posDef_gramBlock (γ t).2)
      exact (Matrix.isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.rpow _ _ hH)).det_pos
    have hre := congrArg Complex.re (hZ_det_eq.symm.trans hZ_calc)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero] at hre
    have hsq_pos : 0 < (1 / 4 : ℝ) * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq φ
      nlinarith [sq_nonneg (Real.cos φ), sq_nonneg (Real.sin φ)]
    have hprod_pos : 0 < ((detCircle (unitaryRetract (γ t)) : Circle) : ℂ).re *
        (gramBlock (γ t).1 ^ (1 / 2 : ℝ)).det := by linarith
    exact pos_of_mul_pos_left hprod_pos hR_det_pos.le
  have hθ_lift_cont :
      ContinuousOn (fun t ↦ 2 * Complex.arg ((detCircle (unitaryRetract (γ t)) : Circle) : ℂ))
        (Icc 0 1) := by
    refine ContinuousOn.mul continuousOn_const fun t ht ↦ ?_
    have hdet_c : ContinuousOn (fun s ↦ ((detCircle (unitaryRetract (γ s)) : Circle) : ℂ))
        (Icc 0 1) :=
      ((continuous_subtype_val : Continuous fun z : Circle ↦ (z : ℂ)).comp
        (Matrix.UnitaryGroup.continuous_detCircle.comp
          continuous_unitaryRetract)).comp_continuousOn hγ_cont
    have hcont_at : ContinuousAt Complex.arg ((detCircle (unitaryRetract (γ t)) : Circle) : ℂ) :=
      Complex.continuousAt_arg (Or.inl (hdet_re_pos t))
    exact hcont_at.comp_continuousWithinAt
      (f := fun s ↦ ((detCircle (unitaryRetract (γ s)) : Circle) : ℂ)) (hdet_c t ht)
  have hint0 : circlePullbackIntegral 0 1 (fun t ↦ detCircle (unitaryRetract (γ t)) ^ 2) = 0 := by
    rw [circlePullbackIntegral_eq_lift_sub zero_le_one hθ_lift_cont (fun t _ ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Circle.exp_natCast_mul, Circle.exp_arg])]
    have h0_det : detCircle (unitaryRetract (γ 0)) = 1 := by
      have hγ0 : γ 0 = M₀ := by simp [γ, hP0]
      rw [hγ0, hU₀_eq]
      apply Subtype.ext
      rw [coe_detCircle, Matrix.det_fin_two]
      simp only [U₀, U₀mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Circle.coe_one, c3, s3]
      calc (Real.cos (Real.pi / 3) : ℂ) * (Real.cos (Real.pi / 3) : ℂ) -
            Complex.I * (Real.sin (Real.pi / 3) : ℂ) *
              (Complex.I * (Real.sin (Real.pi / 3) : ℂ))
          = ((Real.cos (Real.pi / 3) ^ 2 : ℝ) : ℂ) -
              Complex.I ^ 2 * ((Real.sin (Real.pi / 3) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
        _ = ((Real.cos (Real.pi / 3) ^ 2 + Real.sin (Real.pi / 3) ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_sq]; push_cast; ring
        _ = 1 := by rw [Real.cos_sq_add_sin_sq]; simp
    have h1_det : detCircle (unitaryRetract (γ 1)) = 1 := by
      dsimp [γ]
      rw [hP1_eq]
      apply Subtype.ext
      rw [coe_detCircle, unitaryRetract_czLoxodromicBlock (1 / 2) (Real.pi / 3) (by norm_num)]
      have hdet_r : ((rotMat2 (Real.pi / 3)).map Complex.ofReal).det = 1 := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.map_apply, rotMat2_def, of_apply, cons_val_zero, cons_val_one]
        norm_cast; linarith [Real.cos_sq_add_sin_sq (Real.pi / 3)]
      exact hdet_r
    simp [h0_det, h1_det]
  have hsour0_mat : (souriau (unitaryRetract (γ 0)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos (2 * (Real.pi / 3)) : ℂ), Complex.I * (Real.sin (2 * (Real.pi / 3)) : ℂ);
         Complex.I * (Real.sin (2 * (Real.pi / 3)) : ℂ), (Real.cos (2 * (Real.pi / 3)) : ℂ)] := by
    have hγ0 : γ 0 = M₀ := by simp [γ, hP0]
    have hsymm_s : (unitaryRetract (γ 0) : Matrix (Fin 2) (Fin 2) ℂ).IsSymm := hγ0 ▸ hSymm0
    rw [souriau_eq_sq_of_isSymm hsymm_s, SubmonoidClass.coe_pow, sq, hγ0, hU₀_eq]
    have hc3_sq : (c3 : ℂ) ^ 2 - (s3 : ℂ) ^ 2 = (Real.cos (2 * (Real.pi / 3)) : ℂ) := by
      exact_mod_cast (by
        rw [Real.cos_two_mul]; dsimp [c3, s3]; linarith [Real.cos_sq_add_sin_sq (Real.pi / 3)])
    have h2cs : 2 * (c3 : ℂ) * (s3 : ℂ) = (Real.sin (2 * (Real.pi / 3)) : ℂ) := by
      exact_mod_cast (by rw [Real.sin_two_mul]; dsimp [c3, s3]; ring)
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [U₀, U₀mat] <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    · linear_combination hc3_sq + (s3 : ℂ) ^ 2 * Complex.I_sq
    · rw [← h2cs]; ring
    · rw [← h2cs]; ring
    · linear_combination hc3_sq + (s3 : ℂ) ^ 2 * Complex.I_sq
  have hcos23 : Real.cos (2 * (Real.pi / 3)) = -(1 / 2) := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin23 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
    rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  have hsour0_num : (souriau (unitaryRetract (γ 0)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(-(1 / 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ);
         Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ), (-(1 / 2 : ℝ) : ℂ)] := by
    rw [hsour0_mat, hcos23, hsin23, Complex.ofReal_neg]
  have hsour1 : souriau (unitaryRetract (γ 1)) = 1 := by
    dsimp [γ]
    rw [hP1_eq]
    refine Subtype.ext ?_
    rw [coe_souriau, unitaryRetract_czLoxodromicBlock (1 / 2) (Real.pi / 3) (by norm_num),
      ← Matrix.transpose_map, ← map_ofReal_mul_czc, rotMat2_mul_transpose]
    exact Matrix.map_one Complex.ofReal rfl Complex.ofReal_one
  have hclm : clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
      (fun t ↦ symplecticAct (γ t).1 (refLagrangian (Fin 2))) = -1 := by
    apply Int.cast_injective (α := ℝ)
    rw [clmMaslovIndex_eq_integral_add_endpointCorrection zero_le_one hγ_cont, hint0,
      clmEndpointCorrection_def, clmEndpointCorrection_def, hsour1,
      unitaryCanonicalAngleSum_one, unitaryOneEigenCount_one, Fintype.card_fin]
    have hcnt0 : unitaryOneEigenCount (souriau (unitaryRetract (γ 0))) = 0 := by
      rw [unitaryOneEigenCount_eq_finrank_ker, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, one_mulVec,
        sub_eq_zero, hsour0_num] at hv
      have hr0 := congrFun hv 0
      have hr1 := congrFun hv 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat] at hr0 hr1
      have he0 : (3 / 2 : ℂ) * v 0 = Complex.I * ((Real.sqrt 3 : ℂ) / 2) * v 1 := by
        linear_combination -hr0
      have his : (Complex.I * ((Real.sqrt 3 : ℂ) / 2)) ^ 2 = -(3 / 4 : ℂ) := by
        rw [mul_pow, Complex.I_sq, div_pow, ← Complex.ofReal_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      have hv1 : v 1 = 0 := by
        have h9 : (9 / 4 : ℂ) * v 1 = -(3 / 4 : ℂ) * v 1 := by
          calc (9 / 4 : ℂ) * v 1
              = (3 / 2 : ℂ) * ((3 / 2 : ℂ) * v 1) := by ring
            _ = (3 / 2 : ℂ) * (Complex.I * ((Real.sqrt 3 : ℂ) / 2) * v 0) := by
                congr 1; linear_combination -hr1
            _ = Complex.I * ((Real.sqrt 3 : ℂ) / 2) * ((3 / 2 : ℂ) * v 0) := by ring
            _ = (Complex.I * ((Real.sqrt 3 : ℂ) / 2)) ^ 2 * v 1 := by rw [he0]; ring
            _ = -(3 / 4 : ℂ) * v 1 := by rw [his]
        have h3 : (3 : ℂ) * v 1 = 0 := by linear_combination h9
        exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
      have hv0 : v 0 = 0 := by
        rw [hv1, mul_zero] at he0
        exact (mul_eq_zero.mp he0).resolve_left (by norm_num)
      ext i; fin_cases i <;> assumption
    have hang0 : unitaryCanonicalAngleSum (souriau (unitaryRetract (γ 0))) = 2 * Real.pi := by
      let w₁ : ℂ := Circle.exp (2 * (Real.pi / 3))
      let w₂ : ℂ := Circle.exp (-(2 * (Real.pi / 3)))
      have hw1 : w₁ = (-(1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
        change (Circle.exp (2 * (Real.pi / 3)) : ℂ) = _
        rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          hcos23, hsin23]
        push_cast; ring
      have hw2 : w₂ = (-(1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
        change (Circle.exp (-(2 * (Real.pi / 3))) : ℂ) = _
        rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg, hcos23, hsin23]
        push_cast; ring
      let J2 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 1, -1]
      let Qmat : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • J2
      have h2inv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hQsq : Qmat * Qmat = 1 := by
        calc Qmat * Qmat = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) • (J2 * J2) := by
              simp only [Qmat, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = (2 : ℂ)⁻¹ • (J2 * J2) := by rw [h2inv]
          _ = 1 := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [J2] <;> norm_num
      have hconj_mat : (souriau (unitaryRetract (γ 0)) : Matrix (Fin 2) (Fin 2) ℂ) =
          Qmat * Matrix.diagonal ![w₁, w₂] * Qmat := by
        have hsum : w₁ + w₂ = 2 * (Real.cos (2 * (Real.pi / 3)) : ℂ) := by
          rw [hw1, hw2, hcos23]; push_cast; ring
        have hdiff : w₁ - w₂ = 2 * Complex.I * (Real.sin (2 * (Real.pi / 3)) : ℂ) := by
          rw [hw1, hw2, hsin23]; push_cast; ring
        have hQ_eq : Qmat * Matrix.diagonal ![w₁, w₂] * Qmat =
            (2 : ℂ)⁻¹ • (J2 * Matrix.diagonal ![w₁, w₂] * J2) := by
          calc Qmat * Matrix.diagonal ![w₁, w₂] * Qmat
              = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) •
                  (J2 * Matrix.diagonal ![w₁, w₂] * J2) := by
                  simp only [Qmat, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            _ = (2 : ℂ)⁻¹ • (J2 * Matrix.diagonal ![w₁, w₂] * J2) := by rw [h2inv]
        have hJ_diag : J2 * Matrix.diagonal ![w₁, w₂] * J2 =
            !![w₁ + w₂, w₁ - w₂; w₁ - w₂, w₁ + w₂] := by
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases i <;> fin_cases j <;> simp [J2] <;> ring
        rw [hsour0_mat, hQ_eq, hJ_diag, hsum, hdiff]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      have hsp_val : Matrix.spectralAngleSum
          (souriau (unitaryRetract (γ 0)) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
        rw [hconj_mat, Matrix.spectralAngleSum_conj hQsq hQsq, Matrix.spectralAngleSum_diagonal,
          Fin.sum_univ_two]
        have hne1 : w₁ ≠ 1 := fun h ↦ by
          have hre := congrArg Complex.re h
          rw [hw1] at hre
          simp at hre
          norm_num at hre
        have hne2 : w₂ ≠ 1 := fun h ↦ by
          have hre := congrArg Complex.re h
          rw [hw2] at hre
          simp at hre
          norm_num at hre
        have hconj_eq : -w₂ = star (-w₁) := by
          rw [hw1, hw2]; apply Complex.ext <;> simp
        have hre_neg : (-w₁).re = 1 / 2 := by
          rw [hw1]; simp
        have hnotpi : (-w₁).arg ≠ Real.pi := by
          rw [ne_eq, Complex.arg_eq_pi_iff]
          rintro ⟨hlt, _⟩
          linarith [hre_neg]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hne1, hne2, ↓reduceIte]
        rw [hconj_eq, RCLike.star_def, Complex.arg_conj]
        simp only [hnotpi, ↓reduceIte]
        ring
      have hsp := spectralAngleSum_unitary_eq (souriau (unitaryRetract (γ 0)))
      rw [hsp_val, hcnt0, Fintype.card_fin] at hsp
      have hdiv : unitaryCanonicalAngleSum (souriau (unitaryRetract (γ 0))) / (2 * Real.pi) = 1 :=
        by linarith
      exact (div_eq_one_iff_eq (by positivity : (2 * Real.pi) ≠ 0)).mp hdiv
    rw [hcnt0, hang0, div_self (by positivity : (2 * Real.pi) ≠ 0)]
    norm_num
  have hth := clmMaslovIndex_conj_eq_neg_hzMaslovIndex_iwasawaDeform_of_isSymm
    hP_cont hP0 hP1 hSymm0
  have hlox0 : loxodromicBlockCount M₀ = 1 := by
    rw [show M₀ = unitaryInclusion D * B * (unitaryInclusion D)⁻¹ from rfl,
      loxodromicBlockCount_conj, loxodromicBlockCount_czLoxodromicBlock (by norm_num) (by norm_num)
        hsin_pi3]
  rw [hclm, hlox0] at hth
  exact ⟨hP_cd, hP0, hP1, hnodup, hno_neg1, hSymm0, hclm, by omega⟩

/-- **Loxodromic counterexample to `Theorem \ref{thmlast}`** (`n = Fin 2`): even when `M₀` has
distinct eigenvalues avoiding `-1` AND `G[M₀]` is complex symmetric (`G[M₀]ᵀ = G[M₀]`), the
presence of a Type 3 loxodromic quadruple forces `μ_CLM(L₀, (P·M₀·P⁻¹)·L₀) = -1` while
`μ_HZ(u ↦ H(M₀, u)) = 0`. -/
theorem thmlast_loxodromic_counterexample :
    ∃ (M₀ : Matrix.symplecticGroup (Fin 2) ℝ) (P : ℝ → Matrix.symplecticGroup (Fin 2) ℝ),
      ContDiff ℝ ⊤ (fun t ↦ (P t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
      P 0 = 1 ∧
      IsCZStandardBlockSum (P 1 * M₀ * (P 1)⁻¹) ∧
      (M₀.1.map Complex.ofReal).charpoly.roots.Nodup ∧
      (-1 : ℂ) ∉ (M₀.1.map Complex.ofReal).charpoly.roots ∧
      (unitaryRetract M₀ : Matrix (Fin 2) (Fin 2) ℂ).IsSymm ∧
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
        (fun t ↦ symplecticAct (P t * M₀ * (P t)⁻¹).1 (refLagrangian (Fin 2))) = -1 ∧
      hzMaslovIndex 0 1 (iwasawaDeform M₀) = 0 :=
  ⟨_, _, loxodromic_counterexample_data⟩

/-- **Loxodromic counterexample to `Theorem \ref{thmgen2}`** (`n = Fin 2`): connecting `M₀` (from
`thmlast_loxodromic_counterexample`) to `M₁ = czEllipticBlock (π/4) ⋄ czEllipticBlock (π/3)`
along a smooth path `M : [0, 1] → Sp(4, ℝ)` gives `μ_HZ(M) - μ_CLM(L₀, M·L₀) = 0`, whereas
`μ_CLM(X) - μ_CLM(Y) = -1` and `μ_CLM(Y) - μ_CLM(X) = +1` (both differing from `0` by
`loxodromicBlockCount M₀ = 1`). -/
theorem thmgen2_loxodromic_counterexample :
    ∃ (M X Y : ℝ → Matrix.symplecticGroup (Fin 2) ℝ),
      ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
      ContDiff ℝ ⊤ (fun t ↦ (X t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
      ContDiff ℝ ⊤ (fun t ↦ (Y t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
      X 0 = 1 ∧ Y 0 = 1 ∧
      IsCZStandardBlockSum (X 1 * M 0 * (X 1)⁻¹) ∧
      IsCZStandardBlockSum (Y 1 * M 1 * (Y 1)⁻¹) ∧
      ((M 0).1.map Complex.ofReal).charpoly.roots.Nodup ∧
      ((M 1).1.map Complex.ofReal).charpoly.roots.Nodup ∧
      (-1 : ℂ) ∉ ((M 0).1.map Complex.ofReal).charpoly.roots ∧
      (-1 : ℂ) ∉ ((M 1).1.map Complex.ofReal).charpoly.roots ∧
      hzMaslovIndex 0 1 M - clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
        (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin 2))) = 0 ∧
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
        (fun u ↦ symplecticAct (X u * M 0 * (X u)⁻¹).1 (refLagrangian (Fin 2))) = -1 ∧
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
        (fun u ↦ symplecticAct (Y u * M 1 * (Y u)⁻¹).1 (refLagrangian (Fin 2))) = 0 := by
  let B := czLoxodromicBlock (1 / 2) (Real.pi / 3) (by norm_num)
  let D := diagTorus2 (Circle.exp (Real.pi / 2))
  let M₀ := unitaryInclusion D * B * (unitaryInclusion D)⁻¹
  let X : ℝ → Matrix.symplecticGroup (Fin 2) ℝ :=
    fun t ↦ unitaryInclusion (diagTorus2 (Circle.exp (-(t * (Real.pi / 2)))))
  obtain ⟨hX_cd, hX0, hX1, hnodup0, hno_neg1_0, hSymm0, hclm_X, hhz_M0⟩ :=
    loxodromic_counterexample_data
  let M₁ : Matrix.symplecticGroup (Fin 2) ℝ :=
    symplecticBlockSum (czEllipticBlock (Real.pi / 4))
      (symplecticBlockSum (czEllipticBlock (Real.pi / 3))
        (1 : Matrix.symplecticGroup (Fin 0) ℝ))
  have hM₁_simp : M₁ = symplecticBlockSum (czEllipticBlock (Real.pi / 4))
      (czEllipticBlock (Real.pi / 3)) := by
    dsimp [M₁]; rw [symplecticBlockSum_zero_right]
  have hM₁_std : IsCZStandardBlockSum M₁ :=
    .elliptic (Real.pi / 4) (by rw [Real.sin_pi_div_four]; positivity)
      (.elliptic (Real.pi / 3) (by rw [Real.sin_pi_div_three]; positivity) (.zero _))
  have hroots_M1 : (M₁.1.map Complex.ofReal).charpoly.roots =
      {((Circle.exp (Real.pi / 4) : Circle) : ℂ),
        ((Circle.exp (-(Real.pi / 4)) : Circle) : ℂ),
        ((Circle.exp (Real.pi / 3) : Circle) : ℂ),
        ((Circle.exp (-(Real.pi / 3)) : Circle) : ℂ)} := by
    have hM₁_cp : (M₁.1.map Complex.ofReal).charpoly =
        ((czEllipticBlock (Real.pi / 4)).1.map Complex.ofReal).charpoly *
          ((czEllipticBlock (Real.pi / 3)).1.map Complex.ofReal).charpoly := by
      rw [hM₁_simp]
      change ((symplecticReindex (finSumFinEquiv (m := 1) (n := 1))
          (symplecticDiamond (czEllipticBlock (Real.pi / 4))
            (czEllipticBlock (Real.pi / 3)))).1.map Complex.ofReal).charpoly = _
      have hm : ((symplecticReindex (finSumFinEquiv (m := 1) (n := 1))
            (symplecticDiamond (czEllipticBlock (Real.pi / 4))
              (czEllipticBlock (Real.pi / 3)))).1.map Complex.ofReal) =
          Matrix.reindex (Equiv.sumCongr (finSumFinEquiv (m := 1) (n := 1))
              (finSumFinEquiv (m := 1) (n := 1)))
            (Equiv.sumCongr (finSumFinEquiv (m := 1) (n := 1))
              (finSumFinEquiv (m := 1) (n := 1)))
            ((symplecticDiamond (czEllipticBlock (Real.pi / 4))
              (czEllipticBlock (Real.pi / 3))).1.map Complex.ofReal) := by
        ext i j; simp [coe_symplecticReindex, Matrix.reindex_apply]
      rw [hm, Matrix.charpoly_reindex, charpoly_symplecticDiamond]
    have hE (α : ℝ) : ((czEllipticBlock α).1.map Complex.ofReal).charpoly =
        (Polynomial.X - C (Circle.exp α : ℂ)) * (Polynomial.X - C (Circle.exp (-α) : ℂ)) := by
      have hre : (czEllipticBlock α).1.map Complex.ofReal =
          Matrix.reindex (finSumFinEquiv (m := 1) (n := 1)).symm
            (finSumFinEquiv (m := 1) (n := 1)).symm ((rotMat2 α).map Complex.ofReal) := by
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [coe_czEllipticBlock, coe_planarRot, rotMat2_def, finSumFinEquiv]
      rw [hre, Matrix.charpoly_reindex, charpoly_rotMat2_ofReal]
    rw [hM₁_cp, hE (Real.pi / 4), hE (Real.pi / 3)]
    exact roots_four_linear_factors _ _ _ _
  have hnodup1 : (M₁.1.map Complex.ofReal).charpoly.roots.Nodup := by
    rw [hroots_M1]
    have hre4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have him4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hre3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have him3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
    have hne_re : Real.sqrt 2 / 2 ≠ 1 / 2 := by
      intro h
      have h2 := congrArg (· ^ 2) h
      rw [div_pow, Real.sq_sqrt (by norm_num)] at h2
      norm_num at h2
    have hs2 : 0 < Real.sqrt 2 / 2 := by positivity
    have hs3 : 0 < Real.sqrt 3 / 2 := by positivity
    simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.nodup_singleton, and_true, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals
      intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, hre4, him4, hre3, him3, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, zero_add] at hre him
      first | exact hne_re hre | linarith [hs2, hs3]
  have hno_neg1_1 : (-1 : ℂ) ∉ (M₁.1.map Complex.ofReal).charpoly.roots := by
    rw [hroots_M1]
    intro h
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
    rcases h with h | h | h | h <;>
      have hre := congrArg Complex.re h <;>
      rw [Complex.neg_re, Complex.one_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hre
    · rw [Real.cos_pi_div_four] at hre
      have : 0 < Real.sqrt 2 / 2 := by positivity
      linarith
    · rw [Real.cos_neg, Real.cos_pi_div_four] at hre
      have : 0 < Real.sqrt 2 / 2 := by positivity
      linarith
    · rw [Real.cos_pi_div_three] at hre
      norm_num at hre
    · rw [Real.cos_neg, Real.cos_pi_div_three] at hre
      norm_num at hre
  obtain ⟨Q, hQ_cd, hQ0, hQ1⟩ := exists_smooth_path_symplecticGroup (M₀⁻¹ * M₁)
  let M : ℝ → Matrix.symplecticGroup (Fin 2) ℝ := fun t ↦ M₀ * Q t
  let Y : ℝ → Matrix.symplecticGroup (Fin 2) ℝ := fun _ ↦ 1
  have hM_cd : ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) :=
    contDiff_const.mul hQ_cd
  have hM_cont : ContinuousOn M (Icc 0 1) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hM_cd.continuous.continuousOn
  have hM0 : M 0 = M₀ := by simp [M, hQ0]
  have hM1 : M 1 = M₁ := by simp [M, hQ1]
  have hSymm1 : (unitaryRetract M₁ : Matrix (Fin 2) (Fin 2) ℂ).IsSymm := by
    have h1 : (unitaryRetract M₁ : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.reindex (finSumFinEquiv (m := 1) (n := 1)) (finSumFinEquiv (m := 1) (n := 1))
          (Matrix.fromBlocks (unitaryRetract (czEllipticBlock (Real.pi / 4)) :
            Matrix (Fin 1) (Fin 1) ℂ) 0 0
            (unitaryRetract (czEllipticBlock (Real.pi / 3)) :
              Matrix (Fin 1) (Fin 1) ℂ)) := by
      rw [hM₁_simp]
      change (unitaryRetract (symplecticReindex (finSumFinEquiv (m := 1) (n := 1))
        (symplecticDiamond _ _)) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) = _
      rw [(iwasawa_symplecticReindex (finSumFinEquiv (m := 1) (n := 1)) _).1,
        (iwasawa_symplecticDiamond _ _).1]
    rw [h1]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases hi : (finSumFinEquiv (m := 1) (n := 1)).symm i with i₁ | i₁ <;>
      rcases hj : (finSumFinEquiv (m := 1) (n := 1)).symm j with j₁ | j₁
    · rw [Subsingleton.elim i₁ j₁]
    · simp
    · simp
    · rw [Subsingleton.elim i₁ j₁]
  have hdiff : hzMaslovIndex 0 1 M - clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
      (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin 2))) = 0 := by
    rw [hzMaslovIndex_sub_clmMaslovIndex_of_isSymm zero_le_one hM_cont
        (hM0 ▸ hSymm0) (hM1 ▸ hSymm1),
      hM0, hM1, hhz_M0, hzMaslovIndex_iwasawaDeform_of_isCZStandardBlockSum hM₁_std, sub_zero]
  have hclm_Y : clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
      (fun u ↦ symplecticAct (Y u * M 1 * (Y u)⁻¹).1 (refLagrangian (Fin 2))) = 0 := by
    simp only [Y, one_mul, inv_one, mul_one, clmMaslovIndex_const]
  exact ⟨M, X, Y, hM_cd, hX_cd, contDiff_const, hX0, rfl, hM0 ▸ hX1,
    by simpa [Y, hM1] using hM₁_std, hM0 ▸ hnodup0, hM1 ▸ hnodup1,
    hM0 ▸ hno_neg1_0, hM1 ▸ hno_neg1_1, hdiff, hM0 ▸ hclm_X, hclm_Y⟩

end Counterexamples

end Papers.arxiv_2609_03061
