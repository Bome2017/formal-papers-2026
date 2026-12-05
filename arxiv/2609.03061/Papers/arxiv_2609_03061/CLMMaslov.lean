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

public import Papers.arxiv_2609_03061.CircleCrossing
public import Papers.arxiv_2609_03061.Defs
public import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov

import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.Topology.Algebra.Matrix.Realify
import TauCeti.Topology.Instances.Matrix

/-!
# The Cappell–Lee–Miller Maslov Index, Eta Invariants, and Eigenvalue Crossing Formulas

Formalization of the Cappell–Lee–Miller Maslov index $\mu_{\mathrm{CLM}}$ on paths of pairs of
Lagrangian subspaces, its bridge to `Matrix.UnitaryGroup.maslovIndex`, symplectic-to-unitary
retraction invariance, boundary-condition eta-invariant formulas, spectral endpoint and continuous
eigenvalue crossing formulas, and real-carrier counterexamples delineating the scope of the
uncoupled two-path and non-symmetric frame formulas in Sylvain E. Cappell and Edward Y. Miller,
*Maslov Indicies In Symplectic Geometry Revisited* (`arXiv:2609.03061v1`), under standard Lean
axioms (`subspaceSouriau`, `clmMaslovIndex`, `clmMaslovIndex_eq_unitaryGroup_maslovIndex_add`,
`clmMaslovIndex_symplectic_eq_unitaryRetract`, `etaOperatorD`, `etaOperatorDSharp`,
`clmMaslovIndex_eq_integral_add_eta`, `clmMaslovIndex_pair_eq_integral_add_relEndpoint`,
`clmMaslovIndex_refLagrangian_eq_souriau_formula`, `clmMaslovIndex_eq_sum_souriau_crossing`,
`thmMain_uncoupled_endpoint_counterexample`, `thmMain_nonsymmetric_frame_counterexample`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2609_03061

open Complex Filter Matrix Polynomial Set Topology
open Matrix.UnitaryGroup (coe_detCircle coe_souriau continuous_detCircle continuous_souriau
  detCircle detCircle_souriau detSouriauPath maslovIndex maslovIndex_def souriau)
open TauCeti (coe_unitaryTorusHom exists_isConj_unitaryTorusHom unitaryTorusHom)
open scoped ComplexOrder _root_.ContDiff MatrixOrder Matrix.Norms.L2Operator unitInterval
/-- Real normed algebra structure on square real matrices via the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealCLM {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℝ) := Matrix.l2OpNormedAlgebraReal
/-- Real normed algebra structure on square complex matrices via the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraComplexCLM {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Intrinsic Souriau Map on Subspaces and Continuous Lagrangian Paths -/

section SubspaceSouriau
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Totalized Souriau matrix on real subspaces of `n ⊕ n → ℝ` (`1` off Lagrangian subspaces). -/
noncomputable def subspaceSouriau (L : Submodule ℝ (n ⊕ n → ℝ)) : Matrix n n ℂ := by
  classical exact if hL : (stdSymplecticFormSum n).IsLagrangian L then
    (lagrangianSouriau hL : Matrix n n ℂ) else 1
theorem subspaceSouriau_of_isLagrangian {L : Submodule ℝ (n ⊕ n → ℝ)}
    (hL : (stdSymplecticFormSum n).IsLagrangian L) :
    subspaceSouriau L = (lagrangianSouriau hL : Matrix n n ℂ) := by
  classical simp [subspaceSouriau, hL]
theorem subspaceSouriau_mem_unitaryGroup (L : Submodule ℝ (n ⊕ n → ℝ)) :
    subspaceSouriau L ∈ unitaryGroup n ℂ := by
  classical by_cases hL : (stdSymplecticFormSum n).IsLagrangian L <;>
    simp [subspaceSouriau, hL, OneMemClass.one_mem]
/-- Bundled unitary Souriau element associated to a subspace of `n ⊕ n → ℝ`. -/
noncomputable def subspaceSouriauUnitary (L : Submodule ℝ (n ⊕ n → ℝ)) : unitaryGroup n ℂ :=
  ⟨subspaceSouriau L, subspaceSouriau_mem_unitaryGroup L⟩
@[simp] theorem coe_subspaceSouriauUnitary (L : Submodule ℝ (n ⊕ n → ℝ)) :
    (subspaceSouriauUnitary L : Matrix n n ℂ) = subspaceSouriau L := rfl
@[simp] theorem subspaceSouriauUnitary_of_isLagrangian {L : Submodule ℝ (n ⊕ n → ℝ)}
    (hL : (stdSymplecticFormSum n).IsLagrangian L) :
    subspaceSouriauUnitary L = lagrangianSouriau hL :=
  Subtype.ext (subspaceSouriau_of_isLagrangian hL)
theorem subspaceSouriau_symplecticAct_refLagrangian (M : symplecticGroup n ℝ) :
    subspaceSouriau (symplecticAct M.1 (refLagrangian n)) =
      (souriau (unitaryRetract M) : Matrix n n ℂ) := by
  rw [subspaceSouriau_of_isLagrangian
      (isLagrangian_symplecticAct M.2 (isLagrangian_refLagrangian n)),
    lagrangianSouriau_symplecticAct]
theorem subspaceSouriau_unitaryInclusion (A : unitaryGroup n ℂ) :
    subspaceSouriau (symplecticAct (unitaryInclusion A).1 (refLagrangian n)) =
      (souriau A : Matrix n n ℂ) := by
  rw [subspaceSouriau_symplecticAct_refLagrangian, unitaryRetract_unitaryInclusion]
@[simp] theorem lagrangianSouriau_refLagrangian :
    lagrangianSouriau (isLagrangian_refLagrangian n) = 1 := by
  rw [lagrangianSouriau_eq_souriau (isLagrangian_refLagrangian n) (A := 1) (by simp)]
  ext i j; simp [coe_souriau]
@[simp] theorem subspaceSouriau_refLagrangian : subspaceSouriau (refLagrangian n) = 1 := by
  rw [subspaceSouriau_of_isLagrangian (isLagrangian_refLagrangian n),
    lagrangianSouriau_refLagrangian, Submonoid.coe_one]
@[simp] theorem subspaceSouriauUnitary_refLagrangian :
    subspaceSouriauUnitary (refLagrangian n) = 1 := Subtype.ext subspaceSouriau_refLagrangian
private lemma subspaceSouriau_symplecticAct_formula (M : symplecticGroup n ℝ)
    {L : Submodule ℝ (n ⊕ n → ℝ)} (hL : (stdSymplecticFormSum n).IsLagrangian L) :
    let C : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 0 0 (-1)
    let B := M.1 * ((2 : ℝ)⁻¹ • (1 + (subspaceSouriau L).realify * C)) * M.1ᵀ
    let Den := B + symplecticJ n ℝ * B * (symplecticJ n ℝ)ᵀ
    IsUnit Den ∧ subspaceSouriau (symplecticAct M.1 L) =
      of fun i j ↦ ((((2 : ℝ) • (B * Den⁻¹) - 1) * C) (.inl i) (.inl j) : ℂ) +
        ((((2 : ℝ) • (B * Den⁻¹) - 1) * C) (.inr i) (.inl j) : ℂ) * Complex.I := by
  intro C B Den; obtain ⟨A, rfl⟩ := exists_unitary_symplecticAct_refLagrangian hL
  set N : symplecticGroup n ℝ := M * unitaryInclusion A
  let P0 : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 0 0 0
  have hS (U : unitaryGroup n ℂ) : (2 : ℝ)⁻¹ • (1 + (souriau U : Matrix n n ℂ).realify * C) =
      (U : Matrix n n ℂ).realify * P0 * ((U : Matrix n n ℂ).realify)ᵀ := by
    have hUUt : (U : Matrix n n ℂ).realify * 1 * ((U : Matrix n n ℂ).realify)ᵀ = 1 := by
      simpa using (mem_orthogonalGroup_iff _ ℝ).1 (realify_mem_orthogonalGroup_iff.2 U.2)
    have htr : ((U : Matrix n n ℂ)ᵀ).realify * C = C * ((U : Matrix n n ℂ).realify)ᵀ := by
      ext (i | i) (j | j) <;> simp [C, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        realify_apply_inl_inl, realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr]
    have hhalf : (2 : ℝ)⁻¹ • (1 + C) = P0 := by
      dsimp [C, P0]; rw [← fromBlocks_one, fromBlocks_add, fromBlocks_smul, add_zero,
        add_neg_cancel, smul_zero, ← two_smul ℝ (1 : Matrix n n ℝ), inv_smul_smul₀ two_ne_zero]
    rw [coe_souriau, realify_mul, Matrix.mul_assoc, htr, ← Matrix.mul_assoc, ← hUUt,
      ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul, hhalf]
  set V := (unitaryRetract N : Matrix n n ℂ).realify; set D := gramBlock N.1
  have hVVt : V * Vᵀ = 1 :=
    (mem_orthogonalGroup_iff _ ℝ).1 (realify_mem_orthogonalGroup_iff.2 (unitaryRetract N).2)
  have hVtV : Vᵀ * V = 1 := mul_eq_one_comm.1 hVVt
  have hB : B = V * fromBlocks D 0 0 0 * Vᵀ := by
    have hNP : N.1 * P0 = V * fromBlocks (D ^ (1 / 2 : ℝ)) 0 0 0 := by
      have hiw := congrArg Subtype.val (iwasawa_decomposition N)
      simp only [Submonoid.coe_mul, coe_unitaryInclusion, coe_iwasawaDiag,
        coe_iwasawaUnipotent] at hiw; rw [hiw, Matrix.mul_assoc, Matrix.mul_assoc]; congr 1
      simp only [D, P0, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero]
    have hRsq : D ^ (1 / 2 : ℝ) * (D ^ (1 / 2 : ℝ))ᵀ = D := by
      have hH := isStrictlyPositive_iff_posDef.2 (posDef_gramBlock N.2)
      have hsymm : (D ^ (1 / 2 : ℝ))ᵀ = D ^ (1 / 2 : ℝ) := by
        simpa [D, IsSymm, conjTranspose_eq_transpose_of_trivial] using
          (isStrictlyPositive_iff_posDef.1 (IsStrictlyPositive.rpow _ _ hH)).1.eq
      rw [hsymm, ← CFC.rpow_add hH.isUnit]; norm_num; exact CFC.rpow_one D hH.nonneg
    have hP0 : P0 * P0ᵀ = P0 := by simp [P0, fromBlocks_transpose, fromBlocks_multiply]
    have hNcoe : N.1 = M.1 * (A : Matrix n n ℂ).realify := by simp [N]
    dsimp [B]; rw [subspaceSouriau_unitaryInclusion A, hS A,
      show M.1 * ((A : Matrix n n ℂ).realify * P0 * ((A : Matrix n n ℂ).realify)ᵀ) * M.1ᵀ =
        (N.1 * P0) * (N.1 * P0)ᵀ by
          rw [hNcoe, transpose_mul, transpose_mul]; nth_rw 1 [← hP0]; simp only [Matrix.mul_assoc],
      hNP, transpose_mul, fromBlocks_transpose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (fromBlocks _ _ _ _), fromBlocks_multiply,
      transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, hRsq]
  have hJV : symplecticJ n ℝ * V = V * symplecticJ n ℝ := by
    rw [symplecticJ_eq_neg_J, Matrix.neg_mul, Matrix.mul_neg, neg_inj]
    ext (i | i) (j | j) <;> simp [V, J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
      realify_apply_inl_inl, realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr]
  have hDen : Den = V * fromBlocks D 0 0 D * Vᵀ := by
    have hVtJt : Vᵀ * (symplecticJ n ℝ)ᵀ = (symplecticJ n ℝ)ᵀ * Vᵀ := by
      simpa only [transpose_mul] using congrArg transpose hJV
    have hJDJ : symplecticJ n ℝ * fromBlocks D 0 0 0 * (symplecticJ n ℝ)ᵀ = fromBlocks 0 0 0 D := by
      rw [symplecticJ_transpose, symplecticJ_eq_neg_J]
      simp [J, fromBlocks_multiply, fromBlocks_neg]
    dsimp [Den]; rw [hB, show symplecticJ n ℝ * (V * fromBlocks D 0 0 0 * Vᵀ) *
        (symplecticJ n ℝ)ᵀ = (symplecticJ n ℝ * V) * fromBlocks D 0 0 0 *
          (Vᵀ * (symplecticJ n ℝ)ᵀ) by simp only [Matrix.mul_assoc], hJV, hVtJt,
      show (V * symplecticJ n ℝ) * fromBlocks D 0 0 0 * ((symplecticJ n ℝ)ᵀ * Vᵀ) =
        V * (symplecticJ n ℝ * fromBlocks D 0 0 0 * (symplecticJ n ℝ)ᵀ) * Vᵀ by
          simp only [Matrix.mul_assoc], hJDJ, ← Matrix.add_mul, ← Matrix.mul_add]
    simp [fromBlocks_add]
  have hDDinv : D * D⁻¹ = 1 :=
    mul_nonsing_inv D ((isUnit_iff_isUnit_det D).1 (posDef_gramBlock N.2).isUnit)
  let Qinv : Matrix (n ⊕ n) (n ⊕ n) ℝ := V * fromBlocks D⁻¹ 0 0 D⁻¹ * Vᵀ
  have hmul_inv : Den * Qinv = 1 := by
    rw [hDen]; dsimp [Qinv]
    rw [show (V * fromBlocks D 0 0 D * Vᵀ) * (V * fromBlocks D⁻¹ 0 0 D⁻¹ * Vᵀ) =
      V * (fromBlocks D 0 0 D * (Vᵀ * V) * fromBlocks D⁻¹ 0 0 D⁻¹) * Vᵀ by
        simp only [Matrix.mul_assoc], hVtV, mul_one, fromBlocks_multiply]
    simp [hDDinv, fromBlocks_one, hVVt]
  refine ⟨(isUnit_iff_isUnit_det _).2 (IsUnit.of_mul_eq_one (det Qinv) <| by
    rw [← det_mul, hmul_inv, det_one]), ?_⟩
  have hProd : B * Den⁻¹ =
      (2 : ℝ)⁻¹ • (1 + (souriau (unitaryRetract N) : Matrix n n ℂ).realify * C) := by
    rw [inv_eq_right_inv hmul_inv, hB, hS (unitaryRetract N)]; dsimp [Qinv]
    rw [show (V * fromBlocks D 0 0 0 * Vᵀ) * (V * fromBlocks D⁻¹ 0 0 D⁻¹ * Vᵀ) =
      V * (fromBlocks D 0 0 0 * (Vᵀ * V) * fromBlocks D⁻¹ 0 0 D⁻¹) * Vᵀ by
        simp only [Matrix.mul_assoc], hVtV, mul_one, fromBlocks_multiply]; simp [hDDinv, V, P0]
  have hCsq : C * C = 1 := by simp [C, fromBlocks_multiply]
  rw [← symplecticAct_mul, show M.1 * (unitaryInclusion A).1 = N.1 from rfl,
    subspaceSouriau_symplecticAct_refLagrangian N, hProd, smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul, add_sub_cancel_left, Matrix.mul_assoc, hCsq, mul_one]
  ext i j; simp [realify_apply_inl_inl, realify_apply_inr_inl, Complex.re_add_im]
/-- Joint continuity of `subspaceSouriau (symplecticAct (M x).1 (L x))`. -/
theorem continuousOn_subspaceSouriau_symplecticAct {X : Type*} [TopologicalSpace X] {S : Set X}
    {M : X → symplecticGroup n ℝ} {L : X → Submodule ℝ (n ⊕ n → ℝ)}
    (hM : ContinuousOn M S) (hL_lag : ∀ x ∈ S, (stdSymplecticFormSum n).IsLagrangian (L x))
    (hL_cont : ContinuousOn (fun x ↦ subspaceSouriau (L x)) S) :
    ContinuousOn (fun x ↦ subspaceSouriau (symplecticAct (M x).1 (L x))) S := by
  let C : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 0 0 (-1)
  let B : X → Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    fun x ↦ (M x).1 * ((2 : ℝ)⁻¹ • (1 + (subspaceSouriau (L x)).realify * C)) * (M x).1ᵀ
  let Den : X → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun x ↦ B x + symplecticJ n ℝ * B x * (symplecticJ n ℝ)ᵀ
  have hM1 : ContinuousOn (fun x ↦ (M x : Matrix (n ⊕ n) (n ⊕ n) ℝ)) S :=
    continuous_subtype_val.comp_continuousOn hM
  have hB : ContinuousOn B S := (hM1.mul ((continuousOn_const (c := (2 : ℝ)⁻¹)).smul
    ((continuousOn_const (c := (1 : Matrix _ _ ℝ))).add
      (((isClosedEmbedding_realify (m := n) (n := n) (𝕜 := ℂ)).continuous.comp_continuousOn
        hL_cont).mul (continuousOn_const (c := C)))))).mul
    ((Continuous.matrix_transpose continuous_id).comp_continuousOn hM1)
  have hDen : ContinuousOn Den S := hB.add (((continuousOn_const (c := symplecticJ n ℝ)).mul
    hB).mul (continuousOn_const (c := (symplecticJ n ℝ)ᵀ)))
  have hInv : ContinuousOn (fun x ↦ (Den x)⁻¹) S :=
    ((((Continuous.matrix_det continuous_id).comp_continuousOn hDen).inv₀ fun x hx ↦
      ((isUnit_iff_isUnit_det _).1
        (subspaceSouriau_symplecticAct_formula (M x) (hL_lag x hx)).1).ne_zero).smul
      ((Continuous.matrix_adjugate continuous_id).comp_continuousOn hDen)).congr
      fun _ _ ↦ by simp [Matrix.inv_def]
  have hunreal : Continuous (fun R : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦
      of fun i j ↦ (R (.inl i) (.inl j) : ℂ) + (R (.inr i) (.inl j) : ℂ) * Complex.I) :=
    continuous_matrix fun i j ↦ by simp only [of_apply]; fun_prop
  exact (hunreal.comp_continuousOn ((((continuousOn_const (c := (2 : ℝ))).smul (hB.mul hInv)).sub
    (continuousOn_const (c := (1 : Matrix _ _ ℝ)))).mul (continuousOn_const (c := C)))).congr
    fun x hx ↦ (subspaceSouriau_symplecticAct_formula (M x) (hL_lag x hx)).2
/-- Continuous path of Lagrangian subspaces on `[a, b]`, via continuity of `subspaceSouriau`. -/
def IsContinuousLagrangianPath (a b : ℝ) (L : ℝ → Submodule ℝ (n ⊕ n → ℝ)) : Prop :=
  (∀ t ∈ Icc a b, (stdSymplecticFormSum n).IsLagrangian (L t)) ∧
    ContinuousOn (fun t ↦ subspaceSouriau (L t)) (Icc a b)
/-- Continuous, piecewise-smooth path of Lagrangian subspaces on `[a, b]`. -/
def IsPiecewiseSmoothLagrangianPath (a b : ℝ) (L : ℝ → Submodule ℝ (n ⊕ n → ℝ)) : Prop :=
  (∀ t ∈ Icc a b, (stdSymplecticFormSum n).IsLagrangian (L t)) ∧
    IsPiecewiseSmoothOn a b (fun t ↦ subspaceSouriau (L t))
theorem IsPiecewiseSmoothLagrangianPath.isContinuousLagrangianPath {a b : ℝ}
    {L : ℝ → Submodule ℝ (n ⊕ n → ℝ)} (hL : IsPiecewiseSmoothLagrangianPath a b L) :
    IsContinuousLagrangianPath a b L := ⟨hL.1, hL.2.continuousOn⟩
theorem IsContinuousLagrangianPath.mono {a b c d : ℝ} {L : ℝ → Submodule ℝ (n ⊕ n → ℝ)}
    (hL : IsContinuousLagrangianPath a b L) (hac : a ≤ c) (hdb : d ≤ b) :
    IsContinuousLagrangianPath c d L :=
  ⟨fun t ht ↦ hL.1 t (Icc_subset_Icc hac hdb ht), hL.2.mono (Icc_subset_Icc hac hdb)⟩
theorem isPiecewiseSmoothLagrangianPath_const (a b : ℝ) {P : Submodule ℝ (n ⊕ n → ℝ)}
    (hP : (stdSymplecticFormSum n).IsLagrangian P) :
    IsPiecewiseSmoothLagrangianPath a b (fun _ ↦ P) :=
  ⟨fun _ _ ↦ hP, isPiecewiseSmoothOn_const a b _⟩
theorem isContinuousLagrangianPath_const (a b : ℝ) {P : Submodule ℝ (n ⊕ n → ℝ)}
    (hP : (stdSymplecticFormSum n).IsLagrangian P) :
    IsContinuousLagrangianPath a b (fun _ ↦ P) :=
  (isPiecewiseSmoothLagrangianPath_const a b hP).isContinuousLagrangianPath
theorem isContinuousLagrangianPath_unitaryInclusion {a b : ℝ} {A : ℝ → unitaryGroup n ℂ}
    (hA : ContinuousOn A (Icc a b)) : IsContinuousLagrangianPath a b
      (fun t ↦ symplecticAct (unitaryInclusion (A t)).1 (refLagrangian n)) :=
  ⟨fun t _ ↦ isLagrangian_symplecticAct (unitaryInclusion (A t)).2 (isLagrangian_refLagrangian n),
    ((continuous_subtype_val.comp continuous_souriau).comp_continuousOn hA).congr
      fun t _ ↦ subspaceSouriau_unitaryInclusion (A t)⟩
theorem isContinuousLagrangianPath_symplecticAct {a b : ℝ} {M : ℝ → symplecticGroup n ℝ}
    (hM : ContinuousOn M (Icc a b)) :
    IsContinuousLagrangianPath a b (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) :=
  ⟨fun t _ ↦ isLagrangian_symplecticAct (M t).2 (isLagrangian_refLagrangian n),
    ((continuous_subtype_val.comp (continuous_souriau.comp
      continuous_unitaryRetract)).comp_continuousOn hM).congr
      fun t _ ↦ subspaceSouriau_symplecticAct_refLagrangian (M t)⟩
theorem IsContinuousLagrangianPath.symplecticAct {a b : ℝ} {M : ℝ → symplecticGroup n ℝ}
    {L : ℝ → Submodule ℝ (n ⊕ n → ℝ)} (hM : ContinuousOn M (Icc a b))
    (hL : IsContinuousLagrangianPath a b L) :
    IsContinuousLagrangianPath a b (fun t ↦ symplecticAct (M t).1 (L t)) :=
  ⟨fun t ht ↦ isLagrangian_symplecticAct (M t).2 (hL.1 t ht),
    continuousOn_subspaceSouriau_symplecticAct hM hL.1 hL.2⟩
/-- Piecewise smoothness of `G[M(t)]` along a piecewise-smooth symplectic path `M`. -/
theorem isPiecewiseSmoothOn_unitaryRetract {a b : ℝ} {M : ℝ → symplecticGroup n ℝ}
    (hM : IsPiecewiseSmoothOn a b (fun t ↦ (M t : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :
    IsPiecewiseSmoothOn a b (fun t ↦ (unitaryRetract (M t) : Matrix n n ℂ)) :=
  (hM.comp_contDiffAt (g := unitaryRetractMatrix) (k := 1) le_rfl fun t _ ↦
    contDiffAt_unitaryRetractMatrix (posDef_gramBlock (M t).2)).congr
    fun t _ ↦ (coe_unitaryRetract (M t)).symm
theorem isPiecewiseSmoothLagrangianPath_unitaryInclusion {a b : ℝ} {A : ℝ → unitaryGroup n ℂ}
    (hA : IsPiecewiseSmoothOn a b (fun t ↦ (A t : Matrix n n ℂ))) :
    IsPiecewiseSmoothLagrangianPath a b
      (fun t ↦ symplecticAct (unitaryInclusion (A t)).1 (refLagrangian n)) := by
  let trCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨fun t _ ↦ isLagrangian_symplecticAct (unitaryInclusion (A t)).2
      (isLagrangian_refLagrangian n),
    (hA.mul (ContDiff.comp_isPiecewiseSmoothOn (g := trCLM) (k := 1) le_rfl trCLM.contDiff
      hA)).congr fun t _ ↦ by
        dsimp only [Function.comp_apply, trCLM]
        rw [subspaceSouriau_unitaryInclusion, coe_souriau]; rfl⟩
theorem isPiecewiseSmoothLagrangianPath_symplecticAct {a b : ℝ} {M : ℝ → symplecticGroup n ℝ}
    (hM : IsPiecewiseSmoothOn a b (fun t ↦ (M t : Matrix (n ⊕ n) (n ⊕ n) ℝ))) :
    IsPiecewiseSmoothLagrangianPath a b (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) :=
  ⟨fun t _ ↦ isLagrangian_symplecticAct (M t).2 (isLagrangian_refLagrangian n),
    (isPiecewiseSmoothLagrangianPath_unitaryInclusion
      (isPiecewiseSmoothOn_unitaryRetract hM)).2.congr fun t _ ↦ by
      dsimp only; rw [symplecticAct_unitaryInclusion_unitaryRetract]⟩
end SubspaceSouriau

/-! ### 2. Spectral Endpoint Quantities and Integrality Formula -/

section UnitarySpectrum
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma charpoly_eq_of_isConj {W₁ W₂ : unitaryGroup n ℂ} (h : IsConj W₁ W₂) :
    (W₁ : Matrix n n ℂ).charpoly = (W₂ : Matrix n n ℂ).charpoly := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp h
  have hinv : ((Unitary.toUnits u).val : Matrix n n ℂ)⁻¹ = ((u⁻¹ : _) : Matrix n n ℂ) :=
    inv_eq_right_inv (congrArg Subtype.val (mul_inv_cancel u))
  rw [show ((u * W₁ * u⁻¹ : _) : Matrix n n ℂ) =
      (Unitary.toUnits u).val * W₁.1 * (Unitary.toUnits u).val⁻¹ by rw [hinv]; rfl,
    charpoly_units_conj]
private lemma detCircle_eq_of_isConj {W₁ W₂ : unitaryGroup n ℂ} (h : IsConj W₁ W₂) :
    detCircle W₁ = detCircle W₂ := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp h; simp [mul_comm (detCircle u)]
private lemma roots_prod_X_sub_C {ι : Type*} [Fintype ι] (d : ι → ℂ) :
    (∏ i : ι, (X - C (d i))).roots = Finset.univ.val.map d := by
  rw [Finset.prod_eq_multiset_prod, ← Function.comp_def (fun a : ℂ ↦ X - C a) d,
    ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
private lemma exists_charpoly_and_detCircle_circle (W : unitaryGroup n ℂ) :
    ∃ z : n → Circle, IsConj W (unitaryTorusHom n z) ∧
      (W : Matrix n n ℂ).charpoly = ∏ i : n, (X - C (z i : ℂ)) ∧
      (W : Matrix n n ℂ).charpoly.roots = Finset.univ.val.map (fun i ↦ (z i : ℂ)) ∧
      detCircle W = ∏ i : n, z i := by
  obtain ⟨z, hconj⟩ := exists_isConj_unitaryTorusHom W
  have hcp : (W : Matrix n n ℂ).charpoly = ∏ i : n, (X - C (z i : ℂ)) := by
    rw [charpoly_eq_of_isConj hconj, coe_unitaryTorusHom, charpoly_diagonal]
  exact ⟨z, hconj, hcp, hcp ▸ roots_prod_X_sub_C (fun i ↦ (z i : ℂ)), by
    rw [detCircle_eq_of_isConj hconj]; refine Circle.ext ?_
    rw [coe_detCircle, coe_unitaryTorusHom, det_diagonal]
    exact (map_prod Circle.coeHom z Finset.univ).symm⟩
theorem norm_eq_one_of_mem_charpoly_roots (W : unitaryGroup n ℂ) {z : ℂ}
    (hz : z ∈ (W : Matrix n n ℂ).charpoly.roots) : ‖z‖ = 1 := by
  obtain ⟨ζ, -, -, hroots, -⟩ := exists_charpoly_and_detCircle_circle W
  rw [hroots, Multiset.mem_map] at hz; obtain ⟨i, -, rfl⟩ := hz; exact Circle.norm_coe (ζ i)
theorem splits_charpoly_unitary (W : unitaryGroup n ℂ) : (W : Matrix n n ℂ).charpoly.Splits := by
  obtain ⟨ζ, -, hcp, -, -⟩ := exists_charpoly_and_detCircle_circle W
  rw [hcp]; exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
@[local simp] theorem card_charpoly_roots_unitary (W : unitaryGroup n ℂ) :
    Multiset.card (W : Matrix n n ℂ).charpoly.roots = Fintype.card n := by
  obtain ⟨ζ, -, -, hroots, -⟩ := exists_charpoly_and_detCircle_circle W
  rw [hroots, Multiset.card_map]; rfl
theorem det_eq_prod_charpoly_roots_unitary (W : unitaryGroup n ℂ) :
    (W : Matrix n n ℂ).det = (W : Matrix n n ℂ).charpoly.roots.prod := by
  obtain ⟨ζ, -, -, hroots, hdet⟩ := exists_charpoly_and_detCircle_circle W
  rw [← coe_detCircle, hdet, hroots, ← Finset.prod_eq_multiset_prod]
  exact map_prod Circle.coeHom ζ Finset.univ
/-- Sum of canonical angles `φ_j ∈ [0, 2π)` over all eigenvalues `e^{i φ_j}` of `W ∈ U(n)`. -/
noncomputable def unitaryCanonicalAngleSum (W : unitaryGroup n ℂ) : ℝ := by
  classical exact ((W : Matrix n n ℂ).charpoly.roots.map fun z ↦
    if ‖z‖ = 1 then circleCanonicalAngle (Circle.exp (Complex.arg z)) else 0).sum
/-- Multiplicity `h = #{j | λ_j = +1}` of the eigenvalue `+1` of `W ∈ U(n)`. -/
noncomputable def unitaryOneEigenCount (W : unitaryGroup n ℂ) : ℕ :=
  Multiset.count (1 : ℂ) (W : Matrix n n ℂ).charpoly.roots
private lemma unitaryCanonicalAngleSum_of_roots {W : unitaryGroup n ℂ} {z : n → Circle}
    (hroots : (W : Matrix n n ℂ).charpoly.roots = Finset.univ.val.map (fun i ↦ (z i : ℂ))) :
    unitaryCanonicalAngleSum W = ∑ i : n, circleCanonicalAngle (z i) := by
  classical rw [unitaryCanonicalAngleSum, hroots, Multiset.map_map, Finset.sum_eq_multiset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp
private lemma unitaryOneEigenCount_of_roots {W : unitaryGroup n ℂ} {z : n → Circle}
    (hroots : (W : Matrix n n ℂ).charpoly.roots = Finset.univ.val.map (fun i ↦ (z i : ℂ))) :
    unitaryOneEigenCount W = ∑ i : n, circleOneIndicator (z i) := by
  classical rw [unitaryOneEigenCount, hroots, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
    Multiset.card_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : z i = 1
  · simp [hi]
  · simp [show (1 : ℂ) ≠ (z i : ℂ) from fun h ↦ hi (Circle.ext h.symm),
      circleOneIndicator_of_ne_one hi]
private lemma roots_one_unitary : ((1 : unitaryGroup n ℂ) : Matrix n n ℂ).charpoly.roots =
    Finset.univ.val.map (fun _ : n ↦ ((1 : Circle) : ℂ)) := by
  rw [show ((1 : unitaryGroup n ℂ) : Matrix n n ℂ) =
      Matrix.diagonal fun _ : n ↦ ((1 : Circle) : ℂ) by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij],
    charpoly_diagonal, roots_prod_X_sub_C]
@[simp] theorem unitaryCanonicalAngleSum_one :
    unitaryCanonicalAngleSum (1 : unitaryGroup n ℂ) = 0 := by
  rw [unitaryCanonicalAngleSum_of_roots roots_one_unitary]; simp
@[simp] theorem unitaryOneEigenCount_one :
    unitaryOneEigenCount (1 : unitaryGroup n ℂ) = Fintype.card n := by
  rw [unitaryOneEigenCount_of_roots roots_one_unitary]; simp
/-- Exponentiating `unitaryCanonicalAngleSum W` recovers `detCircle W`. -/
@[simp] theorem exp_unitaryCanonicalAngleSum (W : unitaryGroup n ℂ) :
    Circle.exp (unitaryCanonicalAngleSum W) = detCircle W := by
  obtain ⟨z, -, -, hroots, hdet⟩ := exists_charpoly_and_detCircle_circle W
  rw [unitaryCanonicalAngleSum_of_roots hroots, hdet]
  induction (Finset.univ : Finset n) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Circle.exp_add, exp_circleCanonicalAngle, Finset.prod_insert hi, ih]
/-- For `W ∈ U(n)`, the algebraic multiplicity of `+1` equals `finrank ℂ (ker (W - 1))`. -/
theorem unitaryOneEigenCount_eq_finrank_ker (W : unitaryGroup n ℂ) : unitaryOneEigenCount W =
    Module.finrank ℂ (LinearMap.ker (((W : Matrix n n ℂ) - 1).mulVecLin)) := by
  classical
  obtain ⟨z, hconj, -, hroots, -⟩ := exists_charpoly_and_detCircle_circle W
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  set D : Matrix n n ℂ := Matrix.diagonal fun i ↦ (z i : ℂ); set ui := (u⁻¹ : unitaryGroup n ℂ).1
  have hmul : u.1 * ui = 1 := congrArg Subtype.val (mul_inv_cancel u)
  have hinv : ui * u.1 = 1 := congrArg Subtype.val (inv_mul_cancel u)
  have huW : u.1 * W.1 = D * u.1 := by
    simpa [D, coe_unitaryTorusHom, mul_assoc] using
      congrArg (fun x : unitaryGroup n ℂ ↦ (x * u : unitaryGroup n ℂ).1) hu
  have huInvW : ui * D = W.1 * ui := by
    have h1 := congrArg (fun x : unitaryGroup n ℂ ↦ (u⁻¹ * x : _).1) hu.symm
    rw [show u⁻¹ * (u * W * u⁻¹) = W * u⁻¹ by group] at h1
    simpa [D, ui, coe_unitaryTorusHom] using h1
  let e : LinearMap.ker ((W.1 - 1).mulVecLin) ≃ₗ[ℂ] ({i : n // z i = 1} → ℂ) :=
    { toFun := fun v i ↦ (u.1 *ᵥ v.1) i.1, map_add' := fun v w ↦ by ext i; simp [mulVec_add]
      map_smul' := fun c v ↦ by ext i; simp [mulVec_smul]
      invFun := fun f ↦ ⟨ui *ᵥ (fun i ↦ if hi : z i = 1 then f ⟨i, hi⟩ else 0), by
        have hd : D *ᵥ (fun i ↦ if hi : z i = 1 then f ⟨i, hi⟩ else 0) =
            (fun i ↦ if hi : z i = 1 then f ⟨i, hi⟩ else 0) := by
          ext i; by_cases hi : z i = 1 <;> simp [D, hi, mulVec_diagonal]
        rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, mulVec_mulVec, ← huInvW,
          ← mulVec_mulVec, hd, sub_self]⟩
      left_inv := fun v ↦ Subtype.ext <| by
        have hv : D *ᵥ (u.1 *ᵥ v.1) = u.1 *ᵥ v.1 := by
          have hv0 := v.2; rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec] at hv0
          rw [mulVec_mulVec, ← huW, ← mulVec_mulVec, sub_eq_zero.mp hv0]
        have hfx : (fun i ↦ if hi : z i = 1 then (u.1 *ᵥ v.1) i else 0) = u.1 *ᵥ v.1 :=
          funext fun i ↦ by
            by_cases hi : z i = 1
            · simp [hi]
            · have hci := congrFun hv i; simp only [D, mulVec_diagonal] at hci
              have h0 : ((z i : ℂ) - 1) * (u.1 *ᵥ v.1) i = 0 := by
                rw [sub_mul, one_mul, hci, sub_self]
              simp [hi, (mul_eq_zero.mp h0).resolve_left
                (sub_ne_zero.mpr fun h ↦ hi (Circle.ext h))]
        dsimp only; rw [hfx, mulVec_mulVec, hinv, one_mulVec]
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by
        dsimp only; rw [mulVec_mulVec, hmul, one_mulVec]; simp [hi] }
  rw [unitaryOneEigenCount_of_roots hroots, e.finrank_eq, Module.finrank_pi (R := ℂ),
    Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : z i = 1 <;> simp [hi, circleOneIndicator_of_ne_one]
private lemma arg_neg_circle_eq (c : Circle) (hc : c ≠ 1) :
    Complex.arg (-(c : ℂ)) = circleCanonicalAngle c - Real.pi := by
  have hmem := circleCanonicalAngle_mem_Ico c
  have hpos := lt_of_le_of_ne hmem.1 (Ne.symm ((circleCanonicalAngle_eq_zero_iff c).not.mpr hc))
  have hexp : Circle.exp (circleCanonicalAngle c - Real.pi) = -c := Circle.ext <| by
    rw [Circle.coe_exp, Circle.coe_neg, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      Complex.exp_pi_mul_I, div_neg, div_one, neg_inj, ← Circle.coe_exp, exp_circleCanonicalAngle]
  simpa [hexp] using Circle.arg_exp (x := circleCanonicalAngle c - Real.pi)
    (by linarith) (by linarith [hmem.2])
/-- Relation between `Matrix.spectralAngleSum` and `unitaryCanonicalAngleSum` on `U(n)`. -/
theorem spectralAngleSum_unitary_eq (W : unitaryGroup n ℂ) :
    spectralAngleSum (W : Matrix n n ℂ) = unitaryCanonicalAngleSum W / (2 * Real.pi) -
      ((Fintype.card n : ℝ) - (unitaryOneEigenCount W : ℝ)) / 2 := by
  obtain ⟨z, hconj, -, hroots, -⟩ := exists_charpoly_and_detCircle_circle W
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  rw [(spectralAngleSum_conj (congrArg Subtype.val (mul_inv_cancel u))
    (congrArg Subtype.val (inv_mul_cancel u)) W.1).symm,
    show u.1 * W.1 * (u⁻¹ : _).1 = Matrix.diagonal fun i ↦ (z i : ℂ) by
      rw [← coe_unitaryTorusHom, ← hu]; rfl,
    spectralAngleSum_diagonal, unitaryCanonicalAngleSum_of_roots hroots,
    unitaryOneEigenCount_of_roots hroots, show (Fintype.card n : ℝ) = ∑ _i : n, (1 : ℝ) by simp,
    Nat.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : z i = 1
  · simp [hi]
  · simp only [show (z i : ℂ) ≠ 1 from fun h ↦ hi (Circle.ext h), ↓reduceIte]
    rw [arg_neg_circle_eq (z i) hi, circleOneIndicator_of_ne_one hi]
    push_cast; field_simp [Real.pi_ne_zero]; ring
/-- **Integrality of the unitary Maslov formula** along any continuous path `W : [a, b] → U(n)`. -/
theorem exists_int_unitaryMaslov_formula {a b : ℝ} (hab : a ≤ b) {W : ℝ → unitaryGroup n ℂ}
    (hW : ContinuousOn W (Icc a b)) :
    ∃! m : ℤ, (m : ℝ) = circlePullbackIntegral a b (fun t ↦ detCircle (W t)) +
      (unitaryCanonicalAngleSum (W a) - unitaryCanonicalAngleSum (W b)) / (2 * Real.pi) +
      ((unitaryOneEigenCount (W a) : ℝ) - (unitaryOneEigenCount (W b) : ℝ)) := by
  obtain ⟨θ, hθ, hθa, hθf⟩ := exists_continuousOn_lift hab (f := fun t ↦ detCircle (W t))
    (continuous_detCircle.comp_continuousOn hW) (unitaryCanonicalAngleSum (W a))
    (exp_unitaryCanonicalAngleSum (W a))
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp
    ((hθf b (right_mem_Icc.mpr hab)).trans (exp_unitaryCanonicalAngleSum (W b)).symm)
  have hval : ((k + (unitaryOneEigenCount (W a) : ℤ) - (unitaryOneEigenCount (W b) : ℤ) : ℤ) : ℝ) =
      circlePullbackIntegral a b (fun t ↦ detCircle (W t)) +
        (unitaryCanonicalAngleSum (W a) - unitaryCanonicalAngleSum (W b)) / (2 * Real.pi) +
        ((unitaryOneEigenCount (W a) : ℝ) - (unitaryOneEigenCount (W b) : ℝ)) := by
    rw [circlePullbackIntegral_eq_lift_sub hab hθ hθf, hθa, hk]
    push_cast; field_simp [Real.pi_ne_zero]; ring
  exact ⟨_, hval, fun m' hm' ↦ Int.cast_injective (α := ℝ) (hm'.trans hval.symm)⟩
private lemma isStarNormal_unitary (W : unitaryGroup n ℂ) : IsStarNormal (W : Matrix n n ℂ) :=
  ⟨(Unitary.coe_star_mul_self W).trans (Unitary.coe_mul_star_self W).symm⟩
private lemma trace_cfc_unitary_eq_sum (W : unitaryGroup n ℂ) (f : ℂ → ℂ) {z : n → Circle}
    (hconj : IsConj W (unitaryTorusHom n z))
    (hf : ContinuousOn f (spectrum ℂ (W : Matrix n n ℂ))) :
    trace (cfc f (W : Matrix n n ℂ)) = ∑ i : n, f (z i : ℂ) := by
  have := isStarNormal_unitary W; obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  let dHom : (n → ℂ) →⋆ₐ[ℂ] Matrix n n ℂ :=
    { toFun := Matrix.diagonal, map_one' := diagonal_one
      map_mul' := fun x y ↦ (diagonal_mul_diagonal x y).symm
      map_zero' := diagonal_zero, map_add' := fun x y ↦ (diagonal_add x y).symm
      commutes' := fun c ↦ by ext i j; by_cases hij : i = j <;>
        simp [Algebra.algebraMap_eq_smul_one, Matrix.diagonal, hij]
      map_star' := fun x ↦ by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Matrix.diagonal]
        · simp [Matrix.diagonal, hij, Ne.symm hij] }
  let cHom : Matrix n n ℂ →⋆ₐ[ℂ] Matrix n n ℂ :=
    { toFun := fun A ↦ u.1 * A * star u.1, map_one' := by simp, map_zero' := by simp
      map_add' := fun A B ↦ by rw [mul_add, add_mul]
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun A ↦ by simp [star_mul, Matrix.mul_assoc]
      map_mul' := fun A B ↦ by
        simp only [Matrix.mul_assoc]; congr 2
        rw [← Matrix.mul_assoc (star u.1), Unitary.coe_star_mul_self, one_mul] }
  have hdiag_cont : Continuous dHom := continuous_matrix fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa [dHom] using continuous_apply i
    · simpa [dHom, diagonal_apply_ne _ hij] using continuous_const
  have huW : cHom W.1 = dHom (fun i : n ↦ (z i : ℂ)) := by
    dsimp [cHom, dHom]; rw [show star u.1 = (u⁻¹ : _).1 by rw [← Unitary.star_eq_inv]; rfl,
      ← Submonoid.coe_mul, ← Submonoid.coe_mul, hu, coe_unitaryTorusHom]
  have hspec_pi : ContinuousOn f (⋃ i : n, spectrum ℂ ((fun j : n ↦ (z j : ℂ)) i)) :=
    hf.mono fun c hc ↦ by
      obtain ⟨i, hci⟩ := mem_iUnion.mp hc
      rw [spectrum.mem_iff, Algebra.algebraMap_self, RingHom.id_apply, isUnit_iff_ne_zero,
        not_not, sub_eq_zero] at hci
      rw [hci, mem_spectrum_iff_isRoot_charpoly, charpoly_eq_of_isConj hconj, coe_unitaryTorusHom,
        charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hcfc_conj : cHom (cfc f W.1) = Matrix.diagonal (fun i ↦ f (z i : ℂ)) := by
    rw [StarAlgHom.map_cfc cHom f W.1 hf
        ((continuous_const.mul continuous_id).mul continuous_const),
      huW, ← StarAlgHom.map_cfc dHom f (fun i ↦ (z i : ℂ)) (by rwa [Pi.spectrum_eq]) hdiag_cont,
      cfc_map_pi (S := ℂ) f _ hspec_pi]; dsimp [dHom]; congr 1; ext i
    rw [cfc_congr (g := fun _ ↦ f (z i : ℂ)) fun c hc ↦ by
        rw [spectrum.mem_iff, Algebra.algebraMap_self, RingHom.id_apply, isUnit_iff_ne_zero,
          not_not, sub_eq_zero] at hc; rw [hc],
      cfc_const (f (z i : ℂ)) (z i : ℂ), Algebra.algebraMap_self, RingHom.id_apply]
  calc trace (cfc f W.1)
      = trace ((star u.1 * u.1) * cfc f W.1) := by rw [Unitary.coe_star_mul_self, one_mul]
    _ = trace (cHom (cfc f W.1)) := by
        dsimp [cHom]; rw [Matrix.mul_assoc, trace_mul_comm (star u.1), Matrix.mul_assoc]
    _ = ∑ i : n, f (z i : ℂ) := by rw [hcfc_conj, trace_diagonal]
private lemma continuousOn_unitaryCanonicalAngleSum_of_count_const {a b : ℝ}
    {W : ℝ → unitaryGroup n ℂ} (hW : ContinuousOn W (Icc a b)) {h₀ : ℕ}
    (hcount : ∀ t ∈ Icc a b, unitaryOneEigenCount (W t) = h₀) :
    ContinuousOn (fun t ↦ unitaryCanonicalAngleSum (W t)) (Icc a b) := by
  classical
  intro t₀ ht₀; let q : Matrix n n ℂ → ℂ := fun M ↦ (M - 1).charpoly.coeff h₀
  have hq_prod (U : unitaryGroup n ℂ) (hU : unitaryOneEigenCount U = h₀) (z : n → Circle)
      (hcp : U.1.charpoly = ∏ i : n, (X - C (z i : ℂ))) :
      q U.1 = ∏ i ∈ Finset.univ.filter (fun i : n ↦ z i ≠ 1), (1 - (z i : ℂ)) := by
    have hcard1 : (Finset.univ.filter (fun i : n ↦ z i = 1)).card = h₀ := by
      rw [← hU, unitaryOneEigenCount_of_roots (hcp ▸ roots_prod_X_sub_C _), Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hi : z i = 1 <;> simp [hi, circleOneIndicator_of_ne_one]
    have hq_comp : q U.1 = (U.1.charpoly.comp (X + 1)).coeff h₀ := by
      dsimp [q]; rw [show (1 : Matrix n n ℂ) = scalar n (1 : ℂ) from (map_one (scalar n)).symm,
        charpoly_sub_scalar, map_one]
    rw [hq_comp, hcp, Polynomial.prod_comp]
    conv_lhs => rw [(Finset.filter_union_filter_not_eq (p := fun i : n ↦ z i = 1) Finset.univ).symm]
    have hp1 : (∏ i ∈ Finset.univ.filter (fun i : n ↦ z i = 1),
        (X - C (z i : ℂ)).comp (X + 1)) = X ^ h₀ := by
      rw [← hcard1, ← Finset.prod_const]; refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2, Circle.coe_one, map_one, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_right]
    rw [Finset.prod_union (Finset.disjoint_filter_filter_not Finset.univ Finset.univ _), hp1]
    nth_rw 2 [show (h₀ : ℕ) = 0 + h₀ by omega]
    rw [Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  obtain ⟨z₀, _, hcp₀, -, -⟩ := exists_charpoly_and_detCircle_circle (W t₀)
  have hq₀_ne : q (W t₀).1 ≠ 0 := hq_prod (W t₀) (hcount t₀ ht₀) z₀ hcp₀ ▸
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr fun h ↦ (Finset.mem_filter.mp hi).2 (Circle.ext h.symm)
  set c₀ : ℝ := ‖q (W t₀).1‖; have hc₀_pos : 0 < c₀ := norm_pos_iff.mpr hq₀_ne
  set r : ℝ := (c₀ / 2) / (2 : ℝ) ^ Fintype.card n; have hr_pos : 0 < r := by positivity
  let K : Set ℂ := {(1 : ℂ)} ∪ (Metric.sphere (0 : ℂ) 1 ∩ {z : ℂ | r ≤ ‖1 - z‖})
  have hsK : IsCompact K := isCompact_singleton.union ((isCompact_sphere (0 : ℂ) 1).inter_right
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm))
  let f : ℂ → ℂ := fun z ↦
    ((if ‖z‖ = 1 then circleCanonicalAngle (Circle.exp (Complex.arg z)) else 0 : ℝ) : ℂ)
  have hfK : ContinuousOn f K := (continuousOn_union_iff_of_isClosed isClosed_singleton
      (Metric.isClosed_sphere.inter (isClosed_le continuous_const
        (continuous_const.sub continuous_id).norm))).mpr
    ⟨continuousOn_singleton f 1, ContinuousOn.congr
      (f := fun z ↦ ((Complex.arg (-z) + Real.pi : ℝ) : ℂ)) (fun z hz ↦ by
        have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz.1
        have hne : z ≠ 1 := fun h1 ↦ hr_pos.not_ge (by simpa [h1] using hz.2)
        have hslit : -z ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; by_contra! h
          have hz_re : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h.2)
          have habs : |z.re| = 1 := by rwa [hz_re, Complex.norm_real, Real.norm_eq_abs] at hnorm
          rw [abs_of_nonneg (by simpa using h.1)] at habs; exact hne (hz_re.trans (by simp [habs]))
        exact (Complex.continuous_ofReal.continuousAt.comp (((Complex.continuousAt_arg hslit).comp
          continuousAt_neg).add continuousAt_const)).continuousWithinAt)
      fun z hz ↦ by
        have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz.1
        have hne : z ≠ 1 := fun h1 ↦ hr_pos.not_ge (by simpa [h1] using hz.2)
        let c : Circle := Circle.exp (Complex.arg z)
        have hc_coe : (c : ℂ) = z := by
          simpa [c, Circle.coe_exp, hnorm] using Complex.norm_mul_exp_arg_mul_I z
        have harg_c : Complex.arg (-z) = circleCanonicalAngle c - Real.pi := by
          rw [← hc_coe]; exact arg_neg_circle_eq c fun h1 ↦ hne (hc_coe.symm.trans (congrArg _ h1))
        simp only [f, hnorm, ↓reduceIte, harg_c, c, sub_add_cancel]⟩
  have hspec_of_norm {t : ℝ} (ht : t ∈ Icc a b) (hbound : c₀ / 2 < ‖q (W t).1‖) :
      spectrum ℂ (W t).1 ⊆ K := by
    obtain ⟨z, -, hcp, -, -⟩ := exists_charpoly_and_detCircle_circle (W t)
    intro w hw; rw [mem_spectrum_iff_isRoot_charpoly, hcp, Polynomial.IsRoot.def,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hw; obtain ⟨j, -, hj0⟩ := hw
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
    subst hj0; by_cases hj1 : z j = 1
    · exact Or.inl (by simp [hj1])
    · refine Or.inr ⟨mem_sphere_zero_iff_norm.mpr (Circle.norm_coe (z j)), ?_⟩
      let S₂ := Finset.univ.filter (fun i : n ↦ z i ≠ 1)
      have hprod_norm : ‖q (W t).1‖ = ‖1 - (z j : ℂ)‖ * ∏ i ∈ S₂.erase j, ‖1 - (z i : ℂ)‖ := by
        rw [hq_prod (W t) (hcount t ht) z hcp, norm_prod,
          ← Finset.mul_prod_erase S₂ (fun i ↦ ‖1 - (z i : ℂ)‖)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩)]
      have herase_le : (∏ i ∈ S₂.erase j, ‖1 - (z i : ℂ)‖) ≤ (2 : ℝ) ^ Fintype.card n :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          (norm_sub_le _ _).trans_eq (by rw [norm_one, Circle.norm_coe]; norm_num)).trans
          ((Finset.prod_const _).le.trans (pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ _)))
      exact ((div_lt_iff₀ (by positivity)).mpr (hbound.trans_le
        (by rw [hprod_norm]; exact mul_le_mul_of_nonneg_left herase_le (norm_nonneg _)))).le
  let trRe : Matrix n n ℂ → ℝ := fun A ↦ (trace A).re
  have htrRe_cont : Continuous trRe := Complex.continuous_re.comp
    (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i))
  have hW_mat : ContinuousOn (fun t ↦ (W t).1) (Icc a b) :=
    continuous_subtype_val.comp_continuousOn hW
  let Ω : Set ℝ := {t | c₀ / 2 < ‖q (W t).1‖}
  have hΩ_nhds : Icc a b ∩ Ω ∈ 𝓝[Icc a b] t₀ :=
    inter_mem self_mem_nhdsWithin ((((continuous_charpoly_coeff h₀).comp
      (continuous_id.sub continuous_const)).norm.comp_continuousOn hW_mat t₀ ht₀).eventually
      (lt_mem_nhds (by dsimp [c₀]; linarith)))
  have htr_Icc : ContinuousWithinAt (fun t ↦ trRe (cfc f (W t).1)) (Icc a b) t₀ :=
    (htrRe_cont.continuousWithinAt.comp
      (((continuousOn_cfc (Matrix n n ℂ) hsK f hfK).comp (hW_mat.mono inter_subset_left)
        fun t ht ↦ ⟨isStarNormal_unitary (W t), hspec_of_norm ht.1 ht.2⟩) t₀
        ⟨ht₀, by dsimp [Ω, c₀]; linarith⟩) (mapsTo_image _ _)).mono_of_mem_nhdsWithin hΩ_nhds
  have heval {t : ℝ} (ht : t ∈ Icc a b) (hbnd : c₀ / 2 < ‖q (W t).1‖) :
      unitaryCanonicalAngleSum (W t) = trRe (cfc f (W t).1) := by
    obtain ⟨z, hconj, -, hroots, -⟩ := exists_charpoly_and_detCircle_circle (W t)
    rw [unitaryCanonicalAngleSum_of_roots hroots]; dsimp [trRe]
    rw [trace_cfc_unitary_eq_sum (W t) f hconj (hfK.mono (hspec_of_norm ht hbnd)), Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [f]
  exact htr_Icc.congr_of_eventuallyEq
    (Filter.eventually_of_mem hΩ_nhds fun t ht ↦ heval ht.1 ht.2)
    (heval ht₀ (by dsimp [c₀]; linarith))
end UnitarySpectrum

/-! ### 3. Relative Souriau Unitary and the Cappell–Lee–Miller Maslov Index -/

private lemma eq_on_Icc_of_continuousOn_intCast {a b : ℝ} {g : ℝ → ℤ}
    (hcont : ContinuousOn (fun s ↦ (g s : ℝ)) (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) :
    g s = g a := by
  have hpre : IsPreconnected ((fun u ↦ (g u : ℝ)) '' Icc a b) := isPreconnected_Icc.image _ hcont
  have hstep {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hlt : g p < g q) : False := by
    have h1 : ((g p + 1 : ℤ) : ℝ) ≤ (g q : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    obtain ⟨u, -, hu⟩ := hpre.Icc_subset (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)
      ⟨(by linarith : (g p : ℝ) ≤ (g p : ℝ) + 1 / 2), by push_cast at h1; linarith⟩
    have : 2 * g u = 2 * g p + 1 := Int.cast_injective (α := ℝ) (by push_cast; linarith); omega
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hstep hs ⟨le_rfl, hs.1.trans hs.2⟩ hlt
  · exact hstep ⟨le_rfl, hs.1.trans hs.2⟩ hs hgt

section CLMMaslovIndex
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Relative Souriau unitary `lagrangianSouriau h₂ * (lagrangianSouriau h₁)⁻¹`. -/
noncomputable def lagrangianRelSouriau {L₁ L₂ : Submodule ℝ (n ⊕ n → ℝ)}
    (h₁ : (stdSymplecticFormSum n).IsLagrangian L₁)
    (h₂ : (stdSymplecticFormSum n).IsLagrangian L₂) : unitaryGroup n ℂ :=
  lagrangianSouriau h₂ * (lagrangianSouriau h₁)⁻¹
/-- Totalized relative Souriau unitary on arbitrary pairs of subspaces of `n ⊕ n → ℝ`. -/
noncomputable def subspaceRelSouriau (L₁ L₂ : Submodule ℝ (n ⊕ n → ℝ)) : unitaryGroup n ℂ :=
  subspaceSouriauUnitary L₂ * (subspaceSouriauUnitary L₁)⁻¹
@[simp] theorem subspaceRelSouriau_of_isLagrangian {L₁ L₂ : Submodule ℝ (n ⊕ n → ℝ)}
    (h₁ : (stdSymplecticFormSum n).IsLagrangian L₁)
    (h₂ : (stdSymplecticFormSum n).IsLagrangian L₂) :
    subspaceRelSouriau L₁ L₂ = lagrangianRelSouriau h₁ h₂ := by
  simp [subspaceRelSouriau, lagrangianRelSouriau, h₁, h₂]
@[simp] theorem subspaceRelSouriau_self (L : Submodule ℝ (n ⊕ n → ℝ)) :
    subspaceRelSouriau L L = 1 := mul_inv_cancel _
@[simp] theorem subspaceRelSouriau_refLagrangian_left (L : Submodule ℝ (n ⊕ n → ℝ)) :
    subspaceRelSouriau (refLagrangian n) L = subspaceSouriauUnitary L := by
  simp [subspaceRelSouriau]
theorem continuousOn_subspaceRelSouriau {X : Type*} [TopologicalSpace X] {S : Set X}
    {L₁ L₂ : X → Submodule ℝ (n ⊕ n → ℝ)} (h₁ : ContinuousOn (fun x ↦ subspaceSouriau (L₁ x)) S)
    (h₂ : ContinuousOn (fun x ↦ subspaceSouriau (L₂ x)) S) :
    ContinuousOn (fun x ↦ subspaceRelSouriau (L₁ x) (L₂ x)) S := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine (h₂.mul ((Continuous.matrix_conjTranspose continuous_id).comp_continuousOn h₁)).congr
    fun x _ ↦ ?_
  have hinv : ((subspaceSouriauUnitary (L₁ x))⁻¹ : unitaryGroup n ℂ).1 =
      (subspaceSouriau (L₁ x))ᴴ := by rw [← Unitary.star_eq_inv]; rfl
  simp [subspaceRelSouriau, Function.comp_apply, hinv]
/-- Conjugating `lagrangianRelSouriau h₁ h₂` by `A₁⁻¹` yields `souriau (A₁⁻¹ * A₂)`. -/
theorem conj_lagrangianRelSouriau_eq_souriau {L₁ L₂ : Submodule ℝ (n ⊕ n → ℝ)}
    (h₁ : (stdSymplecticFormSum n).IsLagrangian L₁) (h₂ : (stdSymplecticFormSum n).IsLagrangian L₂)
    {A₁ A₂ : unitaryGroup n ℂ} (hA₁ : symplecticAct (unitaryInclusion A₁).1 (refLagrangian n) = L₁)
    (hA₂ : symplecticAct (unitaryInclusion A₂).1 (refLagrangian n) = L₂) :
    A₁⁻¹ * lagrangianRelSouriau h₁ h₂ * A₁ = souriau (A₁⁻¹ * A₂) := by
  rw [lagrangianRelSouriau, lagrangianSouriau_eq_souriau h₁ hA₁,
    lagrangianSouriau_eq_souriau h₂ hA₂]
  suffices hkey : A₁ * souriau (A₁⁻¹ * A₂) * A₁⁻¹ * souriau A₁ = souriau A₂ by rw [← hkey]; group
  refine Subtype.ext ?_; set U₁' : Matrix n n ℂ := (A₁⁻¹ : unitaryGroup n ℂ).1
  have h1 : A₁.1 * U₁' = 1 := congrArg Subtype.val (mul_inv_cancel A₁)
  have h2 : U₁' * A₁.1 = 1 := congrArg Subtype.val (inv_mul_cancel A₁)
  have h1t : U₁'ᵀ * A₁.1ᵀ = 1 := by rw [← transpose_mul, h1, transpose_one]
  simp only [Submonoid.coe_mul, coe_souriau, transpose_mul]
  rw [show A₁.1 * (U₁' * A₂.1 * (A₂.1ᵀ * U₁'ᵀ)) * U₁' * (A₁.1 * A₁.1ᵀ) =
      (A₁.1 * U₁') * A₂.1 * A₂.1ᵀ * (U₁'ᵀ * ((U₁' * A₁.1) * A₁.1ᵀ)) by
        simp only [Matrix.mul_assoc], h1, h2, one_mul, one_mul, h1t, mul_one]
theorem charpoly_lagrangianRelSouriau {L₁ L₂ : Submodule ℝ (n ⊕ n → ℝ)}
    (h₁ : (stdSymplecticFormSum n).IsLagrangian L₁) (h₂ : (stdSymplecticFormSum n).IsLagrangian L₂)
    {A₁ A₂ : unitaryGroup n ℂ} (hA₁ : symplecticAct (unitaryInclusion A₁).1 (refLagrangian n) = L₁)
    (hA₂ : symplecticAct (unitaryInclusion A₂).1 (refLagrangian n) = L₂) :
    (lagrangianRelSouriau h₁ h₂ : Matrix n n ℂ).charpoly =
      (souriau (A₁⁻¹ * A₂) : Matrix n n ℂ).charpoly :=
  charpoly_eq_of_isConj (isConj_iff.mpr ⟨A₁⁻¹, by
    simpa [inv_inv] using conj_lagrangianRelSouriau_eq_souriau h₁ h₂ hA₁ hA₂⟩)
theorem finrank_inf_symplecticAct (g : symplecticGroup n ℝ) (L₁ L₂ : Submodule ℝ (n ⊕ n → ℝ)) :
    Module.finrank ℝ ↥(symplecticAct g.1 L₁ ⊓ symplecticAct g.1 L₂) =
      Module.finrank ℝ ↥(L₁ ⊓ L₂) := by
  have h1 : (g⁻¹ : _).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  have h2 : g.1 * (g⁻¹ : _).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have hmem {y : n ⊕ n → ℝ} {L : Submodule ℝ (n ⊕ n → ℝ)} (hy : y ∈ symplecticAct g.1 L) :
      (g⁻¹ : symplecticGroup n ℝ).1 *ᵥ y ∈ L := by
    obtain ⟨v, hv, rfl⟩ := mem_symplecticAct.mp hy; rwa [mulVec_mulVec, h1, one_mulVec]
  exact (LinearEquiv.finrank_eq
    { toFun := fun x : ↥(L₁ ⊓ L₂) ↦ ⟨g.1 *ᵥ x.1, mem_symplecticAct.mpr ⟨x.1, x.2.1, rfl⟩,
        mem_symplecticAct.mpr ⟨x.1, x.2.2, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (mulVec_add g.1 x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (mulVec_smul g.1 c x.1)
      invFun := fun y ↦ ⟨(g⁻¹ : _).1 *ᵥ y.1, hmem y.2.1, hmem y.2.2⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp only; rw [mulVec_mulVec, h1, one_mulVec])
      right_inv := fun y ↦ Subtype.ext (by dsimp only; rw [mulVec_mulVec, h2, one_mulVec]) }).symm
/-- Multiplicity of `+1` in `lagrangianRelSouriau h₁ h₂` equals `finrank ℝ ↥(L₁ ⊓ L₂)`. -/
theorem unitaryOneEigenCount_lagrangianRelSouriau_eq_finrank_inf {L₁ L₂ : Submodule ℝ (n ⊕ n → ℝ)}
    (h₁ : (stdSymplecticFormSum n).IsLagrangian L₁)
    (h₂ : (stdSymplecticFormSum n).IsLagrangian L₂) :
    unitaryOneEigenCount (lagrangianRelSouriau h₁ h₂) = Module.finrank ℝ ↥(L₁ ⊓ L₂) := by
  obtain ⟨A₁, rfl⟩ := exists_unitary_symplecticAct_refLagrangian h₁
  obtain ⟨A₂, rfl⟩ := exists_unitary_symplecticAct_refLagrangian h₂
  rw [unitaryOneEigenCount, charpoly_lagrangianRelSouriau h₁ h₂ rfl rfl, ← unitaryOneEigenCount,
    unitaryOneEigenCount_eq_finrank_ker, ← finrank_inf_unitaryInclusion_eq_ker_souriau (A₁⁻¹ * A₂),
    ← finrank_inf_symplecticAct (unitaryInclusion A₁), ← symplecticAct_mul, ← Submonoid.coe_mul,
    ← map_mul, mul_inv_cancel_left]
/-- **Cappell–Lee–Miller Maslov index** `μ_CLM(L₁, L₂) ∈ ℤ` on `[a, b]` (`a ≤ b`). -/
noncomputable def clmMaslovIndex (a b : ℝ) (L₁ L₂ : ℝ → Submodule ℝ (n ⊕ n → ℝ)) : ℤ := by
  classical exact if hab : a ≤ b then
    if h : IsContinuousLagrangianPath a b L₁ ∧ IsContinuousLagrangianPath a b L₂ then
      (exists_int_unitaryMaslov_formula hab (continuousOn_subspaceRelSouriau h.1.2 h.2.2)).choose
    else 0 else 0
theorem clmMaslovIndex_eq_relSouriau_formula {a b : ℝ} (hab : a ≤ b)
    {L₁ L₂ : ℝ → Submodule ℝ (n ⊕ n → ℝ)} (hL₁ : IsContinuousLagrangianPath a b L₁)
    (hL₂ : IsContinuousLagrangianPath a b L₂) :
    (clmMaslovIndex a b L₁ L₂ : ℝ) =
      circlePullbackIntegral a b (fun t ↦ detCircle (subspaceRelSouriau (L₁ t) (L₂ t))) +
      (unitaryCanonicalAngleSum (subspaceRelSouriau (L₁ a) (L₂ a)) -
        unitaryCanonicalAngleSum (subspaceRelSouriau (L₁ b) (L₂ b))) / (2 * Real.pi) +
      ((Module.finrank ℝ ↥(L₁ a ⊓ L₂ a) : ℝ) - (Module.finrank ℝ ↥(L₁ b ⊓ L₂ b) : ℝ)) := by
  classical
  have hclm : clmMaslovIndex a b L₁ L₂ = (exists_int_unitaryMaslov_formula hab
      (continuousOn_subspaceRelSouriau hL₁.2 hL₂.2)).choose := by
    simp [clmMaslovIndex, hab, hL₁, hL₂]
  rw [hclm, (exists_int_unitaryMaslov_formula hab
      (continuousOn_subspaceRelSouriau hL₁.2 hL₂.2)).choose_spec.1,
    subspaceRelSouriau_of_isLagrangian (hL₁.1 a (left_mem_Icc.mpr hab))
      (hL₂.1 a (left_mem_Icc.mpr hab)),
    subspaceRelSouriau_of_isLagrangian (hL₁.1 b (right_mem_Icc.mpr hab))
      (hL₂.1 b (right_mem_Icc.mpr hab)),
    unitaryOneEigenCount_lagrangianRelSouriau_eq_finrank_inf,
    unitaryOneEigenCount_lagrangianRelSouriau_eq_finrank_inf]
/-- Explicit integral-and-endpoint characterization of `clmMaslovIndex`. -/
theorem clmMaslovIndex_spec {a b : ℝ} (hab : a ≤ b) {L₁ L₂ : ℝ → Submodule ℝ (n ⊕ n → ℝ)}
    (hL₁ : IsContinuousLagrangianPath a b L₁) (hL₂ : IsContinuousLagrangianPath a b L₂) :
    (clmMaslovIndex a b L₁ L₂ : ℝ) =
      (circlePullbackIntegral a b (fun t ↦ detCircle (subspaceSouriauUnitary (L₂ t))) -
        circlePullbackIntegral a b (fun t ↦ detCircle (subspaceSouriauUnitary (L₁ t)))) +
      (unitaryCanonicalAngleSum (lagrangianRelSouriau (hL₁.1 a (left_mem_Icc.mpr hab))
          (hL₂.1 a (left_mem_Icc.mpr hab))) -
        unitaryCanonicalAngleSum (lagrangianRelSouriau (hL₁.1 b (right_mem_Icc.mpr hab))
          (hL₂.1 b (right_mem_Icc.mpr hab)))) / (2 * Real.pi) +
      ((Module.finrank ℝ ↥(L₁ a ⊓ L₂ a) : ℝ) - (Module.finrank ℝ ↥(L₁ b ⊓ L₂ b) : ℝ)) := by
  have hd (L : ℝ → Submodule ℝ (n ⊕ n → ℝ)) (hL : IsContinuousLagrangianPath a b L) :
      ContinuousOn (fun t ↦ detCircle (subspaceSouriauUnitary (L t))) (Icc a b) :=
    continuous_detCircle.comp_continuousOn
      (Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hL.2)
  have hint : circlePullbackIntegral a b (fun t ↦ detCircle (subspaceRelSouriau (L₁ t) (L₂ t))) =
      circlePullbackIntegral a b (fun t ↦ detCircle (subspaceSouriauUnitary (L₂ t))) -
      circlePullbackIntegral a b (fun t ↦ detCircle (subspaceSouriauUnitary (L₁ t))) := by
    rw [circlePullbackIntegral_congr hab (g := fun t ↦ detCircle (subspaceSouriauUnitary (L₂ t)) *
          (detCircle (subspaceSouriauUnitary (L₁ t)))⁻¹) (fun _ _ ↦ by simp [subspaceRelSouriau]),
      circlePullbackIntegral_mul hab (hd L₂ hL₂)
        (g := fun t ↦ (detCircle (subspaceSouriauUnitary (L₁ t)))⁻¹) (hd L₁ hL₁).inv,
      circlePullbackIntegral_inv hab (hd L₁ hL₁), sub_eq_add_neg]
  rw [clmMaslovIndex_eq_relSouriau_formula hab hL₁ hL₂, hint,
    subspaceRelSouriau_of_isLagrangian (hL₁.1 a (left_mem_Icc.mpr hab))
      (hL₂.1 a (left_mem_Icc.mpr hab)),
    subspaceRelSouriau_of_isLagrangian (hL₁.1 b (right_mem_Icc.mpr hab))
      (hL₂.1 b (right_mem_Icc.mpr hab))]
private lemma isContinuousLagrangianPath_congr {a b : ℝ} {L L' : ℝ → Submodule ℝ (n ⊕ n → ℝ)}
    (h : EqOn L L' (Icc a b)) :
    IsContinuousLagrangianPath a b L ↔ IsContinuousLagrangianPath a b L' :=
  ⟨fun hc ↦ ⟨fun t ht ↦ h ht ▸ hc.1 t ht, hc.2.congr fun t ht ↦ by dsimp only; rw [h ht]⟩,
    fun hc ↦ ⟨fun t ht ↦ (h ht).symm ▸ hc.1 t ht, hc.2.congr fun t ht ↦ by dsimp only; rw [h ht]⟩⟩
theorem clmMaslovIndex_congr {a b : ℝ} {L₁ L₂ L₁' L₂' : ℝ → Submodule ℝ (n ⊕ n → ℝ)}
    (h₁ : EqOn L₁ L₁' (Icc a b)) (h₂ : EqOn L₂ L₂' (Icc a b)) :
    clmMaslovIndex a b L₁ L₂ = clmMaslovIndex a b L₁' L₂' := by
  classical by_cases hab : a ≤ b
  · by_cases hc : IsContinuousLagrangianPath a b L₁ ∧ IsContinuousLagrangianPath a b L₂
    · have hc' : IsContinuousLagrangianPath a b L₁' ∧ IsContinuousLagrangianPath a b L₂' :=
        ⟨(isContinuousLagrangianPath_congr h₁).mp hc.1,
          (isContinuousLagrangianPath_congr h₂).mp hc.2⟩
      apply Int.cast_injective (α := ℝ); rw [clmMaslovIndex_eq_relSouriau_formula hab hc.1 hc.2,
        clmMaslovIndex_eq_relSouriau_formula hab hc'.1 hc'.2,
        circlePullbackIntegral_congr hab fun t ht ↦ by rw [h₁ ht, h₂ ht],
        h₁ (left_mem_Icc.mpr hab), h₂ (left_mem_Icc.mpr hab),
        h₁ (right_mem_Icc.mpr hab), h₂ (right_mem_Icc.mpr hab)]
    · have hc' : ¬ (IsContinuousLagrangianPath a b L₁' ∧ IsContinuousLagrangianPath a b L₂') :=
        fun h' ↦ hc ⟨(isContinuousLagrangianPath_congr h₁).mpr h'.1,
          (isContinuousLagrangianPath_congr h₂).mpr h'.2⟩
      simp [clmMaslovIndex, hab, hc, hc']
  · simp [clmMaslovIndex, hab]
/-- **Bridge to `Matrix.UnitaryGroup.maslovIndex`** along a unitary path `γ : Path U V`. -/
theorem clmMaslovIndex_eq_unitaryGroup_maslovIndex_add {U V : unitaryGroup n ℂ} (γ : Path U V) :
    (clmMaslovIndex 0 1 (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (unitaryInclusion (γ (projIcc 0 1 zero_le_one t))).1
          (refLagrangian n)) : ℝ) = maslovIndex γ +
      ((Module.finrank ℝ ↥(refLagrangian n ⊓
          symplecticAct (unitaryInclusion U).1 (refLagrangian n)) : ℝ) -
        (Module.finrank ℝ ↥(refLagrangian n ⊓
          symplecticAct (unitaryInclusion V).1 (refLagrangian n)) : ℝ)) / 2 := by
  let A : ℝ → unitaryGroup n ℂ := fun t ↦ γ (projIcc 0 1 zero_le_one t)
  have hA_cont : Continuous A := γ.continuous.comp continuous_projIcc
  let L₂ : ℝ → Submodule ℝ (n ⊕ n → ℝ) :=
    fun t ↦ symplecticAct (unitaryInclusion (A t)).1 (refLagrangian n)
  have hW_eq (t : ℝ) : subspaceRelSouriau (refLagrangian n) (L₂ t) = souriau (A t) :=
    (subspaceRelSouriau_refLagrangian_left _).trans
      (Subtype.ext (subspaceSouriau_unitaryInclusion _))
  have hint : circlePullbackIntegral 0 1
      (fun t ↦ detCircle (subspaceRelSouriau (refLagrangian n) (L₂ t))) =
      Circle.angleChange (detSouriauPath γ) / (2 * Real.pi) := by
    rw [circlePullbackIntegral_congr zero_le_one (fun t _ ↦ by rw [hW_eq t]),
      circlePullbackIntegral_of_le zero_le_one (f := fun t ↦ detCircle (souriau (A t)))
        (continuous_detCircle.comp (continuous_souriau.comp hA_cont)).continuousOn]
    congr 1; refine Circle.angleChange_congr _ _ fun s ↦ ?_
    have hs : projIcc (0 : ℝ) 1 zero_le_one ((1 - (s : ℝ)) * 0 + (s : ℝ) * 1) = s :=
      Subtype.ext (by simp)
    dsimp [A]; rw [hs]; simp
  have hsU := spectralAngleSum_unitary_eq (souriau U)
  have hsV := spectralAngleSum_unitary_eq (souriau V)
  have hc (W : unitaryGroup n ℂ) : unitaryOneEigenCount (souriau W) = Module.finrank ℝ
      ↥(refLagrangian n ⊓ symplecticAct (unitaryInclusion W).1 (refLagrangian n)) :=
    (unitaryOneEigenCount_eq_finrank_ker _).trans
      (finrank_inf_unitaryInclusion_eq_ker_souriau W).symm
  rw [clmMaslovIndex_eq_relSouriau_formula zero_le_one
      (isContinuousLagrangianPath_const 0 1 (isLagrangian_refLagrangian n))
      (isContinuousLagrangianPath_unitaryInclusion hA_cont.continuousOn),
    hint, hW_eq 0, hW_eq 1, show A 0 = U by simp [A], show A 1 = V by simp [A], maslovIndex_def,
    sub_div]
  rw [hc U] at hsU; rw [hc V] at hsV; linarith
@[simp] theorem clmMaslovIndex_self (a : ℝ) (L₁ L₂ : ℝ → Submodule ℝ (n ⊕ n → ℝ)) :
    clmMaslovIndex a a L₁ L₂ = 0 := by
  classical by_cases hc : IsContinuousLagrangianPath a a L₁ ∧ IsContinuousLagrangianPath a a L₂
  · apply Int.cast_injective (α := ℝ)
    rw [clmMaslovIndex_eq_relSouriau_formula le_rfl hc.1 hc.2, circlePullbackIntegral_self]; ring
  · simp [clmMaslovIndex, hc]
@[simp] theorem clmMaslovIndex_const (a b : ℝ) (P₁ P₂ : Submodule ℝ (n ⊕ n → ℝ)) :
    clmMaslovIndex a b (fun _ ↦ P₁) (fun _ ↦ P₂) = 0 := by
  classical by_cases hab : a ≤ b
  · by_cases hc : IsContinuousLagrangianPath a b (fun _ ↦ P₁) ∧
        IsContinuousLagrangianPath a b (fun _ ↦ P₂)
    · apply Int.cast_injective (α := ℝ)
      rw [clmMaslovIndex_eq_relSouriau_formula hab hc.1 hc.2, circlePullbackIntegral_const]; ring
    · simp [clmMaslovIndex, hab, hc]
  · simp [clmMaslovIndex, hab]
@[simp] theorem clmMaslovIndex_diag (a b : ℝ) (L : ℝ → Submodule ℝ (n ⊕ n → ℝ)) :
    clmMaslovIndex a b L L = 0 := by
  classical by_cases hab : a ≤ b
  · by_cases hL : IsContinuousLagrangianPath a b L
    · apply Int.cast_injective (α := ℝ)
      have hfin {P : Submodule ℝ (n ⊕ n → ℝ)} (hP : (stdSymplecticFormSum n).IsLagrangian P) :
          Module.finrank ℝ P = Fintype.card n := by
        have h2 := hP.two_mul_finrank
        rw [Module.finrank_pi, Fintype.card_sum, ← two_mul] at h2; omega
      rw [clmMaslovIndex_eq_relSouriau_formula hab hL hL, inf_idem (a := L a), inf_idem (a := L b),
        hfin (hL.1 a (left_mem_Icc.mpr hab)), hfin (hL.1 b (right_mem_Icc.mpr hab))]
      simp only [subspaceRelSouriau_self, map_one, circlePullbackIntegral_const]; ring
    · simp [clmMaslovIndex, hab, hL]
  · simp [clmMaslovIndex, hab]
/-- **Concatenation additivity** of `clmMaslovIndex` across `[a, c]` and `[c, b]`. -/
theorem clmMaslovIndex_add_adjacent {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {L₁ L₂ : ℝ → Submodule ℝ (n ⊕ n → ℝ)} (hL₁ : IsContinuousLagrangianPath a b L₁)
    (hL₂ : IsContinuousLagrangianPath a b L₂) :
    clmMaslovIndex a c L₁ L₂ + clmMaslovIndex c b L₁ L₂ = clmMaslovIndex a b L₁ L₂ := by
  apply Int.cast_injective (α := ℝ); push_cast
  rw [clmMaslovIndex_eq_relSouriau_formula hac (hL₁.mono le_rfl hcb) (hL₂.mono le_rfl hcb),
    clmMaslovIndex_eq_relSouriau_formula hcb (hL₁.mono hac le_rfl) (hL₂.mono hac le_rfl),
    clmMaslovIndex_eq_relSouriau_formula (hac.trans hcb) hL₁ hL₂,
    ← circlePullbackIntegral_add_adjacent hac hcb
      (f := fun t ↦ detCircle (subspaceRelSouriau (L₁ t) (L₂ t)))
      (continuous_detCircle.comp_continuousOn (continuousOn_subspaceRelSouriau hL₁.2 hL₂.2))]; ring
/-- **Constant-intersection-dimension vanishing** of `clmMaslovIndex` along `[a, b]`. -/
theorem clmMaslovIndex_eq_zero_of_finrank_inf_const {a b : ℝ} (hab : a ≤ b)
    {L₁ L₂ : ℝ → Submodule ℝ (n ⊕ n → ℝ)} (hL₁ : IsContinuousLagrangianPath a b L₁)
    (hL₂ : IsContinuousLagrangianPath a b L₂) {h₀ : ℕ}
    (hconst : ∀ t ∈ Icc a b, Module.finrank ℝ ↥(L₁ t ⊓ L₂ t) = h₀) :
    clmMaslovIndex a b L₁ L₂ = 0 := by
  let W : ℝ → unitaryGroup n ℂ := fun t ↦ subspaceRelSouriau (L₁ t) (L₂ t)
  have hW : ContinuousOn W (Icc a b) := continuousOn_subspaceRelSouriau hL₁.2 hL₂.2
  have hφ_cont := continuousOn_unitaryCanonicalAngleSum_of_count_const hW fun t ht ↦ by
    dsimp [W]; rw [subspaceRelSouriau_of_isLagrangian (hL₁.1 t ht) (hL₂.1 t ht),
      unitaryOneEigenCount_lagrangianRelSouriau_eq_finrank_inf, hconst t ht]
  obtain ⟨θ, hθ_cont, -, hθ_exp⟩ := exists_continuousOn_lift hab (f := fun t ↦ detCircle (W t))
    (continuous_detCircle.comp_continuousOn hW) (Complex.arg (detCircle (W a)))
    (Circle.exp_arg (detCircle (W a)))
  have hg_cont : ContinuousOn (fun s ↦ (clmMaslovIndex a s L₁ L₂ : ℝ)) (Icc a b) :=
    (((hθ_cont.sub (continuousOn_const (c := θ a))).div_const (2 * Real.pi)).add
      (((continuousOn_const (c := unitaryCanonicalAngleSum (W a))).sub hφ_cont).div_const
        (2 * Real.pi))).congr fun s hs ↦ by
      rw [clmMaslovIndex_eq_relSouriau_formula hs.1 (hL₁.mono le_rfl hs.2) (hL₂.mono le_rfl hs.2),
        circlePullbackIntegral_eq_lift_sub hs.1
          (f := fun t ↦ detCircle (subspaceRelSouriau (L₁ t) (L₂ t)))
          (hθ_cont.mono (Icc_subset_Icc_right hs.2))
          (fun t ht ↦ hθ_exp t (Icc_subset_Icc_right hs.2 ht)),
        hconst a (left_mem_Icc.mpr hab), hconst s hs]; dsimp [W]; ring
  simpa using eq_on_Icc_of_continuousOn_intCast hg_cont (right_mem_Icc.mpr hab)
/-- **Stratum homotopy invariance** of `clmMaslovIndex` when endpoint intersections have constant
dimension along `u ∈ [0, 1]`. -/
theorem clmMaslovIndex_eq_of_homotopy_const_inf {a b : ℝ} (hab : a ≤ b)
    {L₁ L₂ : ℝ × ℝ → Submodule ℝ (n ⊕ n → ℝ)}
    (h₁_lag : ∀ p ∈ Icc a b ×ˢ Icc 0 1, (stdSymplecticFormSum n).IsLagrangian (L₁ p))
    (h₂_lag : ∀ p ∈ Icc a b ×ˢ Icc 0 1, (stdSymplecticFormSum n).IsLagrangian (L₂ p))
    (h₁_cont : ContinuousOn (fun p ↦ subspaceSouriau (L₁ p)) (Icc a b ×ˢ Icc 0 1))
    (h₂_cont : ContinuousOn (fun p ↦ subspaceSouriau (L₂ p)) (Icc a b ×ˢ Icc 0 1))
    (ha_inf : ∀ u ∈ Icc (0 : ℝ) 1,
      Module.finrank ℝ ↥(L₁ (a, u) ⊓ L₂ (a, u)) = Module.finrank ℝ ↥(L₁ (a, 0) ⊓ L₂ (a, 0)))
    (hb_inf : ∀ u ∈ Icc (0 : ℝ) 1,
      Module.finrank ℝ ↥(L₁ (b, u) ⊓ L₂ (b, u)) = Module.finrank ℝ ↥(L₁ (b, 0) ⊓ L₂ (b, 0))) :
    clmMaslovIndex a b (fun t ↦ L₁ (t, 0)) (fun t ↦ L₂ (t, 0)) =
      clmMaslovIndex a b (fun t ↦ L₁ (t, 1)) (fun t ↦ L₂ (t, 1)) := by
  have hH₁ {u} (hu : u ∈ Icc (0 : ℝ) 1) : IsContinuousLagrangianPath a b (fun t ↦ L₁ (t, u)) :=
    ⟨fun t ht ↦ h₁_lag _ ⟨ht, hu⟩, h₁_cont.comp (by fun_prop) fun _ ht ↦ ⟨ht, hu⟩⟩
  have hH₂ {u} (hu : u ∈ Icc (0 : ℝ) 1) : IsContinuousLagrangianPath a b (fun t ↦ L₂ (t, u)) :=
    ⟨fun t ht ↦ h₂_lag _ ⟨ht, hu⟩, h₂_cont.comp (by fun_prop) fun _ ht ↦ ⟨ht, hu⟩⟩
  have hV₁ {t} (ht : t ∈ Icc a b) : IsContinuousLagrangianPath 0 1 (fun u ↦ L₁ (t, u)) :=
    ⟨fun u hu ↦ h₁_lag _ ⟨ht, hu⟩, h₁_cont.comp (by fun_prop) fun _ hu ↦ ⟨ht, hu⟩⟩
  have hV₂ {t} (ht : t ∈ Icc a b) : IsContinuousLagrangianPath 0 1 (fun u ↦ L₂ (t, u)) :=
    ⟨fun u hu ↦ h₂_lag _ ⟨ht, hu⟩, h₂_cont.comp (by fun_prop) fun _ hu ↦ ⟨ht, hu⟩⟩
  have ha := left_mem_Icc.mpr hab; have hb := right_mem_Icc.mpr hab
  have hu0 := left_mem_Icc.mpr (zero_le_one' ℝ); have hu1 := right_mem_Icc.mpr (zero_le_one' ℝ)
  have hrect : clmMaslovIndex a b (fun t ↦ L₁ (t, 0)) (fun t ↦ L₂ (t, 0)) +
      clmMaslovIndex 0 1 (fun u ↦ L₁ (b, u)) (fun u ↦ L₂ (b, u)) =
      clmMaslovIndex a b (fun t ↦ L₁ (t, 1)) (fun t ↦ L₂ (t, 1)) +
      clmMaslovIndex 0 1 (fun u ↦ L₁ (a, u)) (fun u ↦ L₂ (a, u)) := by
    have h0 := circlePullbackIntegral_rectangle_eq_zero hab zero_le_one
      (S := fun p ↦ detCircle (subspaceRelSouriau (L₁ p) (L₂ p)))
      (continuous_detCircle.comp_continuousOn (continuousOn_subspaceRelSouriau h₁_cont h₂_cont))
    apply Int.cast_injective (α := ℝ); push_cast
    rw [clmMaslovIndex_eq_relSouriau_formula hab (hH₁ hu0) (hH₂ hu0),
      clmMaslovIndex_eq_relSouriau_formula zero_le_one (hV₁ hb) (hV₂ hb),
      clmMaslovIndex_eq_relSouriau_formula hab (hH₁ hu1) (hH₂ hu1),
      clmMaslovIndex_eq_relSouriau_formula zero_le_one (hV₁ ha) (hV₂ ha),
      sub_div, sub_div, sub_div, sub_div]; linarith
  have hleft := clmMaslovIndex_eq_zero_of_finrank_inf_const zero_le_one (hV₁ ha) (hV₂ ha) ha_inf
  have hright := clmMaslovIndex_eq_zero_of_finrank_inf_const zero_le_one (hV₁ hb) (hV₂ hb) hb_inf
  omega
/-- **Homotopy invariance with fixed endpoints** for `clmMaslovIndex`. -/
theorem clmMaslovIndex_eq_of_homotopy_rel {a b : ℝ} (hab : a ≤ b)
    {L₁ L₂ : ℝ × ℝ → Submodule ℝ (n ⊕ n → ℝ)}
    (h₁_lag : ∀ p ∈ Icc a b ×ˢ Icc 0 1, (stdSymplecticFormSum n).IsLagrangian (L₁ p))
    (h₂_lag : ∀ p ∈ Icc a b ×ˢ Icc 0 1, (stdSymplecticFormSum n).IsLagrangian (L₂ p))
    (h₁_cont : ContinuousOn (fun p ↦ subspaceSouriau (L₁ p)) (Icc a b ×ˢ Icc 0 1))
    (h₂_cont : ContinuousOn (fun p ↦ subspaceSouriau (L₂ p)) (Icc a b ×ˢ Icc 0 1))
    (ha₁ : ∀ u ∈ Icc (0 : ℝ) 1, L₁ (a, u) = L₁ (a, 0))
    (ha₂ : ∀ u ∈ Icc (0 : ℝ) 1, L₂ (a, u) = L₂ (a, 0))
    (hb₁ : ∀ u ∈ Icc (0 : ℝ) 1, L₁ (b, u) = L₁ (b, 0))
    (hb₂ : ∀ u ∈ Icc (0 : ℝ) 1, L₂ (b, u) = L₂ (b, 0)) :
    clmMaslovIndex a b (fun t ↦ L₁ (t, 0)) (fun t ↦ L₂ (t, 0)) =
      clmMaslovIndex a b (fun t ↦ L₁ (t, 1)) (fun t ↦ L₂ (t, 1)) :=
  clmMaslovIndex_eq_of_homotopy_const_inf hab h₁_lag h₂_lag h₁_cont h₂_cont
    (fun u hu ↦ by rw [ha₁ u hu, ha₂ u hu]) (fun u hu ↦ by rw [hb₁ u hu, hb₂ u hu])
/-- **Symplectic invariance** of `clmMaslovIndex` under `symplecticGroup n ℝ`. -/
theorem clmMaslovIndex_symplecticAct (g : symplecticGroup n ℝ) (a b : ℝ)
    (L₁ L₂ : ℝ → Submodule ℝ (n ⊕ n → ℝ)) :
    clmMaslovIndex a b (fun t ↦ symplecticAct g.1 (L₁ t)) (fun t ↦ symplecticAct g.1 (L₂ t)) =
      clmMaslovIndex a b L₁ L₂ := by
  classical
  have hiff (L : ℝ → Submodule ℝ (n ⊕ n → ℝ)) :
      IsContinuousLagrangianPath a b (fun t ↦ symplecticAct g.1 (L t)) ↔
        IsContinuousLagrangianPath a b L := by
    refine ⟨fun hg ↦ ?_, fun hL ↦ hL.symplecticAct continuousOn_const⟩
    have hinv := hg.symplecticAct (M := fun _ ↦ g⁻¹) continuousOn_const
    have hcan (t : ℝ) : symplecticAct (g⁻¹ : _).1 (symplecticAct g.1 (L t)) = L t := by
      rw [← symplecticAct_mul, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
        symplecticAct_one]
    exact ⟨fun t ht ↦ hcan t ▸ hinv.1 t ht, hinv.2.congr fun t _ ↦ by dsimp only; rw [hcan t]⟩
  by_cases hab : a ≤ b
  · by_cases hc : IsContinuousLagrangianPath a b L₁ ∧ IsContinuousLagrangianPath a b L₂
    · have hIw : ContinuousOn (fun p : ℝ × ℝ ↦ iwasawaDeform g p.2) (Icc a b ×ˢ Icc 0 1) :=
        (continuous_iwasawaDeform.comp (continuous_const.prodMk continuous_snd)).continuousOn
      have hhom := clmMaslovIndex_eq_of_homotopy_const_inf hab
        (L₁ := fun p ↦ symplecticAct (iwasawaDeform g p.2).1 (L₁ p.1))
        (L₂ := fun p ↦ symplecticAct (iwasawaDeform g p.2).1 (L₂ p.1))
        (fun p hp ↦ isLagrangian_symplecticAct (iwasawaDeform g p.2).2 (hc.1.1 p.1 hp.1))
        (fun p hp ↦ isLagrangian_symplecticAct (iwasawaDeform g p.2).2 (hc.2.1 p.1 hp.1))
        (continuousOn_subspaceSouriau_symplecticAct hIw (fun p hp ↦ hc.1.1 p.1 hp.1)
          (hc.1.2.comp continuousOn_fst fun _ hp ↦ hp.1))
        (continuousOn_subspaceSouriau_symplecticAct hIw (fun p hp ↦ hc.2.1 p.1 hp.1)
          (hc.2.2.comp continuousOn_fst fun _ hp ↦ hp.1))
        (fun _ _ ↦ by rw [finrank_inf_symplecticAct, finrank_inf_symplecticAct])
        (fun _ _ ↦ by rw [finrank_inf_symplecticAct, finrank_inf_symplecticAct])
      simp only [iwasawaDeform_zero, iwasawaDeform_one] at hhom; set U := unitaryRetract g
      have h₁' := hc.1.symplecticAct (M := fun _ ↦ unitaryInclusion U) continuousOn_const
      have h₂' := hc.2.symplecticAct (M := fun _ ↦ unitaryInclusion U) continuousOn_const
      have hconj_at {t : ℝ} (ht : t ∈ Icc a b) : IsConj (subspaceRelSouriau (L₁ t) (L₂ t))
          (subspaceRelSouriau (symplecticAct (unitaryInclusion U).1 (L₁ t))
            (symplecticAct (unitaryInclusion U).1 (L₂ t))) := by
        rw [subspaceRelSouriau_of_isLagrangian (hc.1.1 t ht) (hc.2.1 t ht),
          subspaceRelSouriau_of_isLagrangian (h₁'.1 t ht) (h₂'.1 t ht)]
        obtain ⟨A₁, hA₁⟩ := exists_unitary_symplecticAct_refLagrangian (hc.1.1 t ht)
        obtain ⟨A₂, hA₂⟩ := exists_unitary_symplecticAct_refLagrangian (hc.2.1 t ht)
        have hc₁ := conj_lagrangianRelSouriau_eq_souriau (h₁'.1 t ht) (h₂'.1 t ht)
          (A₁ := U * A₁) (A₂ := U * A₂)
          (by rw [map_mul, Submonoid.coe_mul, symplecticAct_mul, hA₁])
          (by rw [map_mul, Submonoid.coe_mul, symplecticAct_mul, hA₂])
        rw [show (U * A₁)⁻¹ * (U * A₂) = A₁⁻¹ * A₂ by group,
          ← conj_lagrangianRelSouriau_eq_souriau (hc.1.1 t ht) (hc.2.1 t ht) hA₁ hA₂] at hc₁
        exact isConj_iff.mpr ⟨U, by
          calc U * lagrangianRelSouriau (hc.1.1 t ht) (hc.2.1 t ht) * U⁻¹
              = (U * A₁) * (A₁⁻¹ * lagrangianRelSouriau (hc.1.1 t ht) (hc.2.1 t ht) * A₁) *
                  (U * A₁)⁻¹ := by group
            _ = (U * A₁) * ((U * A₁)⁻¹ * lagrangianRelSouriau (h₁'.1 t ht) (h₂'.1 t ht) *
                  (U * A₁)) * (U * A₁)⁻¹ := by rw [← hc₁]
            _ = lagrangianRelSouriau (h₁'.1 t ht) (h₂'.1 t ht) := by group⟩
      refine hhom.trans (Int.cast_injective (α := ℝ) ?_)
      rw [clmMaslovIndex_eq_relSouriau_formula hab h₁' h₂',
        clmMaslovIndex_eq_relSouriau_formula hab hc.1 hc.2,
        circlePullbackIntegral_congr hab (fun t ht ↦ (detCircle_eq_of_isConj (hconj_at ht)).symm),
        unitaryCanonicalAngleSum, unitaryCanonicalAngleSum,
        ← charpoly_eq_of_isConj (hconj_at (left_mem_Icc.mpr hab)),
        ← charpoly_eq_of_isConj (hconj_at (right_mem_Icc.mpr hab)),
        ← unitaryCanonicalAngleSum, ← unitaryCanonicalAngleSum,
        finrank_inf_symplecticAct (unitaryInclusion U),
        finrank_inf_symplecticAct (unitaryInclusion U)]
    · have hc' : ¬ (IsContinuousLagrangianPath a b (fun t ↦ symplecticAct g.1 (L₁ t)) ∧
          IsContinuousLagrangianPath a b (fun t ↦ symplecticAct g.1 (L₂ t))) :=
        fun h ↦ hc ⟨(hiff L₁).mp h.1, (hiff L₂).mp h.2⟩
      simp [clmMaslovIndex, hab, hc, hc']
  · simp [clmMaslovIndex, hab]
end CLMMaslovIndex

/-! ### 4. Paper Theorems, Eta Invariants, Crossing Formulas, and Counterexamples -/

section PaperTheorems
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Symplectic-to-unitary reduction**: `μ_CLM(L₀, M(t)·L₀) = μ_CLM(L₀, K(G[M(t)])·L₀)`. -/
theorem clmMaslovIndex_symplectic_eq_unitaryRetract (a b : ℝ) (M : ℝ → symplecticGroup n ℝ) :
    clmMaslovIndex a b (fun _ ↦ refLagrangian n) (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) =
      clmMaslovIndex a b (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (unitaryInclusion (unitaryRetract (M t))).1 (refLagrangian n)) :=
  clmMaslovIndex_congr (fun _ _ ↦ rfl) fun t _ ↦
    (symplecticAct_unitaryInclusion_unitaryRetract (M t)).symm
/-- **Pair symplectic-to-unitary reduction** for `(M₁(t)·L₀, M₂(t)·L₀)`. -/
theorem clmMaslovIndex_pair_symplectic_eq_unitaryRetract (a b : ℝ)
    (M₁ M₂ : ℝ → symplecticGroup n ℝ) :
    clmMaslovIndex a b (fun t ↦ symplecticAct (M₁ t).1 (refLagrangian n))
        (fun t ↦ symplecticAct (M₂ t).1 (refLagrangian n)) =
      clmMaslovIndex a b
        (fun t ↦ symplecticAct (unitaryInclusion (unitaryRetract (M₁ t))).1 (refLagrangian n))
        (fun t ↦ symplecticAct (unitaryInclusion (unitaryRetract (M₂ t))).1 (refLagrangian n)) :=
  clmMaslovIndex_congr (fun t _ ↦ (symplecticAct_unitaryInclusion_unitaryRetract (M₁ t)).symm)
    fun t _ ↦ (symplecticAct_unitaryInclusion_unitaryRetract (M₂ t)).symm
/-- Sum of `2 θ_j ∈ [0, 2π)` (`circleCanonicalAngle (λ_j ^ 2)`) over eigenvalues `λ_j` of `A`. -/
noncomputable def unitarySqAngleSum (A : unitaryGroup n ℂ) : ℝ := by
  classical exact ((A : Matrix n n ℂ).charpoly.roots.map fun z ↦
    if ‖z‖ = 1 then circleCanonicalAngle (Circle.exp (Complex.arg z) ^ 2) else 0).sum
/-- Multiplicity `#{j | λ_j ^ 2 = +1}` of eigenvalues `±1` of `A ∈ U(n)`. -/
noncomputable def unitarySqOneCount (A : unitaryGroup n ℂ) : ℕ :=
  Multiset.count (1 : ℂ) ((A : Matrix n n ℂ).charpoly.roots.map (· ^ 2))
private lemma unitarySqAngleSum_of_roots {A : unitaryGroup n ℂ} {z : n → Circle}
    (hroots : (A : Matrix n n ℂ).charpoly.roots = Finset.univ.val.map (fun i ↦ (z i : ℂ))) :
    unitarySqAngleSum A = ∑ i : n, circleCanonicalAngle (z i ^ 2) := by
  classical rw [unitarySqAngleSum, hroots, Multiset.map_map, Finset.sum_eq_multiset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp
private lemma unitarySqOneCount_of_roots {A : unitaryGroup n ℂ} {z : n → Circle}
    (hroots : (A : Matrix n n ℂ).charpoly.roots = Finset.univ.val.map (fun i ↦ (z i : ℂ))) :
    unitarySqOneCount A = ∑ i : n, circleOneIndicator (z i ^ 2) := by
  classical rw [unitarySqOneCount, hroots, Multiset.map_map, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, ← Finset.card_def,
    Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : z i ^ 2 = 1
  · simp [Function.comp_apply, ← Circle.coe_pow, hi]
  · simp [Function.comp_apply, ← Circle.coe_pow,
      show (1 : ℂ) ≠ ((z i ^ 2 : Circle) : ℂ) from fun h ↦ hi (Circle.ext h.symm),
      circleOneIndicator_of_ne_one hi]
/-- When `A ∈ U(n)` is complex symmetric (`Aᵀ = A`), `souriau A = A ^ 2`. -/
theorem souriau_eq_sq_of_isSymm {A : unitaryGroup n ℂ} (hA : (A : Matrix n n ℂ).IsSymm) :
    souriau A = A ^ 2 :=
  Subtype.ext (by rw [coe_souriau, hA.eq, SubmonoidClass.coe_pow, sq])
private lemma roots_souriau_of_isSymm {A : unitaryGroup n ℂ} (hA : (A : Matrix n n ℂ).IsSymm)
    {z : n → Circle} (hconj : IsConj A (unitaryTorusHom n z)) :
    (souriau A : Matrix n n ℂ).charpoly.roots =
      Finset.univ.val.map (fun i ↦ ((z i ^ 2 : Circle) : ℂ)) := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj
  have hconj2 : IsConj (A ^ 2) (unitaryTorusHom n fun i ↦ z i ^ 2) := isConj_iff.mpr ⟨u, by
    rw [show u * A ^ 2 * u⁻¹ = (u * A * u⁻¹) ^ 2 by simp only [sq, mul_assoc, inv_mul_cancel_left],
      hu, ← map_pow]; congr 1⟩
  rw [souriau_eq_sq_of_isSymm hA, charpoly_eq_of_isConj hconj2, coe_unitaryTorusHom,
    Matrix.charpoly_diagonal, roots_prod_X_sub_C]
theorem unitaryCanonicalAngleSum_souriau_of_isSymm {A : unitaryGroup n ℂ}
    (hA : (A : Matrix n n ℂ).IsSymm) :
    unitaryCanonicalAngleSum (souriau A) = unitarySqAngleSum A := by
  obtain ⟨z, hconj, -, hroots, -⟩ := exists_charpoly_and_detCircle_circle A
  rw [unitaryCanonicalAngleSum_of_roots (roots_souriau_of_isSymm hA hconj),
    unitarySqAngleSum_of_roots hroots]
theorem unitaryOneEigenCount_souriau_of_isSymm {A : unitaryGroup n ℂ}
    (hA : (A : Matrix n n ℂ).IsSymm) :
    unitaryOneEigenCount (souriau A) = unitarySqOneCount A := by
  obtain ⟨z, hconj, -, hroots, -⟩ := exists_charpoly_and_detCircle_circle A
  rw [unitaryOneEigenCount_of_roots (roots_souriau_of_isSymm hA hconj),
    unitarySqOneCount_of_roots hroots]
/-- Spectral eta invariant `η(D(L₁, L₂)) = ∑_{0 < θ_j < π} (1 - 2 θ_j / π)` of `D = -J d/dt`. -/
noncomputable def etaOperatorD (A : unitaryGroup n ℂ) : ℝ := by
  classical exact ((A : Matrix n n ℂ).charpoly.roots.map fun z ↦ if ‖z‖ = 1 ∧ z ^ 2 ≠ 1 then
    1 - circleCanonicalAngle (Circle.exp (Complex.arg z) ^ 2) / Real.pi else 0).sum
/-- Spectral eta invariant `η(D#(L₁, L₂)) = ∑_{0 < φ_j < 2π} (1 - φ_j / π)` via `souriau A`. -/
noncomputable def etaOperatorDSharp (A : unitaryGroup n ℂ) : ℝ := by
  classical exact ((souriau A : Matrix n n ℂ).charpoly.roots.map fun z ↦ if ‖z‖ = 1 ∧ z ≠ 1 then
    1 - circleCanonicalAngle (Circle.exp (Complex.arg z)) / Real.pi else 0).sum
theorem etaOperatorD_eq_card_sub (A : unitaryGroup n ℂ) :
    etaOperatorD A = (Fintype.card n : ℝ) - (unitarySqOneCount A : ℝ) -
      unitarySqAngleSum A / Real.pi := by
  classical obtain ⟨z, -, -, hroots, -⟩ := exists_charpoly_and_detCircle_circle A
  rw [etaOperatorD, hroots, Multiset.map_map, ← Finset.sum_eq_multiset_sum,
    unitarySqOneCount_of_roots hroots, unitarySqAngleSum_of_roots hroots,
    show (Fintype.card n : ℝ) = ∑ _i : n, (1 : ℝ) by simp, Nat.cast_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : (z i : ℂ) ^ 2 = ((z i ^ 2 : Circle) : ℂ) := (Circle.coe_pow (z i) 2).symm
  by_cases hi : z i ^ 2 = 1
  · simp only [Function.comp_apply, Circle.norm_coe, hsq, hi, Circle.coe_one, ne_eq,
      not_true_eq_false, and_false, ↓reduceIte, circleOneIndicator_one, Nat.cast_one, sub_self,
      circleCanonicalAngle_one, zero_div]
  · have hne : ((z i ^ 2 : Circle) : ℂ) ≠ 1 := fun h ↦ hi (Circle.ext h)
    rw [Function.comp_apply, ite_eq_left_iff.mpr fun h ↦ absurd ⟨Circle.norm_coe _, hsq ▸ hne⟩ h,
      Circle.exp_arg, circleOneIndicator_of_ne_one hi]; ring
theorem etaOperatorDSharp_eq_card_sub (A : unitaryGroup n ℂ) :
    etaOperatorDSharp A = (Fintype.card n : ℝ) - (unitaryOneEigenCount (souriau A) : ℝ) -
      unitaryCanonicalAngleSum (souriau A) / Real.pi := by
  classical obtain ⟨z, -, -, hroots, -⟩ := exists_charpoly_and_detCircle_circle (souriau A)
  rw [etaOperatorDSharp, hroots, Multiset.map_map, ← Finset.sum_eq_multiset_sum,
    unitaryOneEigenCount_of_roots hroots, unitaryCanonicalAngleSum_of_roots hroots,
    show (Fintype.card n : ℝ) = ∑ _i : n, (1 : ℝ) by simp, Nat.cast_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : z i = 1
  · simp [Function.comp_apply, hi]
  · simp [Function.comp_apply, show (z i : ℂ) ≠ 1 from fun h ↦ hi (Circle.ext h),
      circleOneIndicator_of_ne_one hi]
/-- For a complex symmetric unitary frame `A` (`Aᵀ = A`), `etaOperatorD A = etaOperatorDSharp A`. -/
theorem etaOperatorD_eq_etaOperatorDSharp_of_isSymm {A : unitaryGroup n ℂ}
    (hA : (A : Matrix n n ℂ).IsSymm) : etaOperatorD A = etaOperatorDSharp A := by
  rw [etaOperatorD_eq_card_sub, etaOperatorDSharp_eq_card_sub,
    unitaryCanonicalAngleSum_souriau_of_isSymm hA, unitaryOneEigenCount_souriau_of_isSymm hA]
private lemma unitaryOneEigenCount_souriau_rel (A₁ A₂ : unitaryGroup n ℂ) :
    unitaryOneEigenCount (souriau (A₁⁻¹ * A₂)) = Module.finrank ℝ
      ↥(symplecticAct (unitaryInclusion A₁).1 (refLagrangian n) ⊓
        symplecticAct (unitaryInclusion A₂).1 (refLagrangian n)) := by
  have h₁ := isLagrangian_symplecticAct (unitaryInclusion A₁).2 (isLagrangian_refLagrangian n)
  have h₂ := isLagrangian_symplecticAct (unitaryInclusion A₂).2 (isLagrangian_refLagrangian n)
  rw [← unitaryOneEigenCount_lagrangianRelSouriau_eq_finrank_inf h₁ h₂]
  simp only [unitaryOneEigenCount, charpoly_lagrangianRelSouriau h₁ h₂ rfl rfl]
/-- **Eta-invariant formula for `μ_CLM`** along continuous unitary frame paths `A₁, A₂`. -/
theorem clmMaslovIndex_eq_integral_add_eta {a b : ℝ} (hab : a ≤ b) {A₁ A₂ : ℝ → unitaryGroup n ℂ}
    (hA₁ : ContinuousOn A₁ (Icc a b)) (hA₂ : ContinuousOn A₂ (Icc a b)) :
    (clmMaslovIndex a b (fun t ↦ symplecticAct (unitaryInclusion (A₁ t)).1 (refLagrangian n))
        (fun t ↦ symplecticAct (unitaryInclusion (A₂ t)).1 (refLagrangian n)) : ℝ) =
      (circlePullbackIntegral a b (fun t ↦ detCircle (A₂ t) ^ 2) -
        circlePullbackIntegral a b (fun t ↦ detCircle (A₁ t) ^ 2)) +
      (1 / 2 : ℝ) * (etaOperatorDSharp ((A₁ b)⁻¹ * A₂ b) - etaOperatorDSharp ((A₁ a)⁻¹ * A₂ a)) +
      (1 / 2 : ℝ) * ((Module.finrank ℝ ↥(symplecticAct (unitaryInclusion (A₁ a)).1
          (refLagrangian n) ⊓ symplecticAct (unitaryInclusion (A₂ a)).1 (refLagrangian n)) : ℝ) -
        (Module.finrank ℝ ↥(symplecticAct (unitaryInclusion (A₁ b)).1 (refLagrangian n) ⊓
          symplecticAct (unitaryInclusion (A₂ b)).1 (refLagrangian n)) : ℝ)) := by
  have hL₁ := isContinuousLagrangianPath_unitaryInclusion hA₁
  have hL₂ := isContinuousLagrangianPath_unitaryInclusion hA₂
  have hang (t : ℝ) (ht : t ∈ Icc a b) :
      unitaryCanonicalAngleSum (lagrangianRelSouriau (hL₁.1 t ht) (hL₂.1 t ht)) =
        unitaryCanonicalAngleSum (souriau ((A₁ t)⁻¹ * A₂ t)) := by
    unfold unitaryCanonicalAngleSum
    rw [charpoly_lagrangianRelSouriau (hL₁.1 t ht) (hL₂.1 t ht) rfl rfl]
  have hdet (A : ℝ → unitaryGroup n ℂ) (t : ℝ) : detCircle
      (subspaceSouriauUnitary (symplecticAct (unitaryInclusion (A t)).1 (refLagrangian n))) =
        detCircle (A t) ^ 2 := by
    rw [show subspaceSouriauUnitary (symplecticAct (unitaryInclusion (A t)).1 (refLagrangian n)) =
        souriau (A t) from Subtype.ext (subspaceSouriau_unitaryInclusion _), detCircle_souriau]
  rw [clmMaslovIndex_spec hab hL₁ hL₂, circlePullbackIntegral_congr hab (fun t _ ↦ hdet A₂ t),
    circlePullbackIntegral_congr hab (fun t _ ↦ hdet A₁ t), hang a (left_mem_Icc.mpr hab),
    hang b (right_mem_Icc.mpr hab), etaOperatorDSharp_eq_card_sub, etaOperatorDSharp_eq_card_sub,
    unitaryOneEigenCount_souriau_rel, unitaryOneEigenCount_souriau_rel]; ring
/-- **Repaired general two-path spectral formula for `μ_CLM`** using `G[M₁(t)]⁻¹ G[M₂(t)]`. -/
theorem clmMaslovIndex_pair_eq_integral_add_relEndpoint {a b : ℝ} (hab : a ≤ b)
    {M₁ M₂ : ℝ → symplecticGroup n ℝ} (hM₁ : ContinuousOn M₁ (Icc a b))
    (hM₂ : ContinuousOn M₂ (Icc a b)) :
    (clmMaslovIndex a b (fun t ↦ symplecticAct (M₁ t).1 (refLagrangian n))
        (fun t ↦ symplecticAct (M₂ t).1 (refLagrangian n)) : ℝ) =
      (circlePullbackIntegral a b (fun t ↦ detCircle (unitaryRetract (M₂ t)) ^ 2) -
        circlePullbackIntegral a b (fun t ↦ detCircle (unitaryRetract (M₁ t)) ^ 2)) +
      (unitaryCanonicalAngleSum (souriau ((unitaryRetract (M₁ a))⁻¹ * unitaryRetract (M₂ a))) -
        unitaryCanonicalAngleSum (souriau ((unitaryRetract (M₁ b))⁻¹ * unitaryRetract (M₂ b)))) /
          (2 * Real.pi) +
      ((unitaryOneEigenCount (souriau ((unitaryRetract (M₁ a))⁻¹ * unitaryRetract (M₂ a))) : ℝ) -
        (unitaryOneEigenCount (souriau ((unitaryRetract (M₁ b))⁻¹ * unitaryRetract (M₂ b))) :
          ℝ)) := by
  have hA₁ : ContinuousOn (fun t ↦ unitaryRetract (M₁ t)) (Icc a b) :=
    continuous_unitaryRetract.comp_continuousOn hM₁
  have hA₂ : ContinuousOn (fun t ↦ unitaryRetract (M₂ t)) (Icc a b) :=
    continuous_unitaryRetract.comp_continuousOn hM₂
  rw [clmMaslovIndex_pair_symplectic_eq_unitaryRetract,
    clmMaslovIndex_eq_integral_add_eta hab hA₁ hA₂, etaOperatorDSharp_eq_card_sub,
    etaOperatorDSharp_eq_card_sub, ← unitaryOneEigenCount_souriau_rel,
    ← unitaryOneEigenCount_souriau_rel]; ring
/-- **Unconditional single-path Souriau-eigenvalue formula** for `μ_CLM(L₀, M(t) · L₀)`. -/
theorem clmMaslovIndex_refLagrangian_eq_souriau_formula {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b)) :
    (clmMaslovIndex a b (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) : ℝ) =
      circlePullbackIntegral a b (fun t ↦ detCircle (unitaryRetract (M t)) ^ 2) +
        (unitaryCanonicalAngleSum (souriau (unitaryRetract (M a))) -
          unitaryCanonicalAngleSum (souriau (unitaryRetract (M b)))) / (2 * Real.pi) +
        ((unitaryOneEigenCount (souriau (unitaryRetract (M a))) : ℝ) -
          (unitaryOneEigenCount (souriau (unitaryRetract (M b))) : ℝ)) := by
  have hret1 : unitaryRetract (1 : symplecticGroup n ℝ) = 1 := by
    simpa [map_one] using unitaryRetract_unitaryInclusion (1 : unitaryGroup n ℂ)
  simpa [hret1] using clmMaslovIndex_pair_eq_integral_add_relEndpoint hab
    (M₁ := fun _ ↦ (1 : symplecticGroup n ℝ)) continuousOn_const hM
/-- **Symmetric-frame squared-eigenvalue formula** when `G[M(a)]` and `G[M(b)]` are symmetric. -/
theorem clmMaslovIndex_refLagrangian_eq_sqEigen_formula {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    (ha : (unitaryRetract (M a) : Matrix n n ℂ).IsSymm)
    (hb : (unitaryRetract (M b) : Matrix n n ℂ).IsSymm) :
    (clmMaslovIndex a b (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) : ℝ) =
      circlePullbackIntegral a b (fun t ↦ detCircle (unitaryRetract (M t)) ^ 2) +
        (unitarySqAngleSum (unitaryRetract (M a)) - unitarySqAngleSum (unitaryRetract (M b))) /
          (2 * Real.pi) +
        ((unitarySqOneCount (unitaryRetract (M a)) : ℝ) -
          (unitarySqOneCount (unitaryRetract (M b)) : ℝ)) := by
  rw [clmMaslovIndex_refLagrangian_eq_souriau_formula hab hM,
    unitaryCanonicalAngleSum_souriau_of_isSymm ha, unitaryCanonicalAngleSum_souriau_of_isSymm hb,
    unitaryOneEigenCount_souriau_of_isSymm ha, unitaryOneEigenCount_souriau_of_isSymm hb]
/-- Unconditional squared-eigenvalue formula for `Subsingleton n` (e.g. `n = Fin 1`). -/
theorem clmMaslovIndex_refLagrangian_eq_sqEigen_formula_of_subsingleton [Subsingleton n] {a b : ℝ}
    (hab : a ≤ b) {M : ℝ → symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b)) :
    (clmMaslovIndex a b (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) : ℝ) =
      circlePullbackIntegral a b (fun t ↦ detCircle (unitaryRetract (M t)) ^ 2) +
        (unitarySqAngleSum (unitaryRetract (M a)) - unitarySqAngleSum (unitaryRetract (M b))) /
          (2 * Real.pi) +
        ((unitarySqOneCount (unitaryRetract (M a)) : ℝ) -
          (unitarySqOneCount (unitaryRetract (M b)) : ℝ)) :=
  clmMaslovIndex_refLagrangian_eq_sqEigen_formula hab hM
    (by ext i j; rw [Subsingleton.elim i j]; rfl) (by ext i j; rw [Subsingleton.elim i j]; rfl)
private lemma detCircle_eq_prod_of_roots {W : unitaryGroup n ℂ} {z : n → Circle}
    (hroots : (W : Matrix n n ℂ).charpoly.roots = Finset.univ.val.map (fun j ↦ (z j : ℂ))) :
    detCircle W = ∏ j : n, z j := Circle.ext <| by
  rw [coe_detCircle, det_eq_prod_charpoly_roots_unitary, hroots, ← Finset.prod_eq_multiset_prod]
  exact (map_prod Circle.coeHom z Finset.univ).symm
/-- **Continuous eigenvalue crossing formula** for the eigenvalues of `souriau (G[M(t)])`. -/
theorem clmMaslovIndex_eq_sum_souriau_crossing {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b)) {lam' : n → ℝ → Circle}
    (hlam' : ∀ j : n, ContinuousOn (lam' j) (Icc a b)) (hroots : ∀ t ∈ Icc a b,
      (souriau (unitaryRetract (M t)) : Matrix n n ℂ).charpoly.roots =
        Finset.univ.val.map (fun j ↦ (lam' j t : ℂ))) :
    clmMaslovIndex a b (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) =
      ∑ j : n, circleCrossingNumber a b (lam' j) := by
  have ha := left_mem_Icc.mpr hab; have hb := right_mem_Icc.mpr hab
  apply Int.cast_injective (α := ℝ); rw [clmMaslovIndex_refLagrangian_eq_souriau_formula hab hM,
    ← torusCrossingNumber_def a b (fun t j ↦ lam' j t),
    torusCrossingNumber_eq_prod_integral_add_endpoint hab hlam',
    circlePullbackIntegral_congr hab (g := fun t ↦ ∏ j : n, lam' j t) (fun t ht ↦ by
      rw [← detCircle_souriau]; exact detCircle_eq_prod_of_roots (hroots t ht)),
    unitaryCanonicalAngleSum_of_roots (hroots a ha),
    unitaryCanonicalAngleSum_of_roots (hroots b hb),
    unitaryOneEigenCount_of_roots (hroots a ha), unitaryOneEigenCount_of_roots (hroots b hb)]
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
/-- **Continuous squared-eigenvalue crossing formula** when `G[M(a)], G[M(b)]` are symmetric. -/
theorem clmMaslovIndex_eq_sum_sq_crossing_of_isSymm {a b : ℝ} (hab : a ≤ b)
    {M : ℝ → symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    (ha_symm : (unitaryRetract (M a) : Matrix n n ℂ).IsSymm)
    (hb_symm : (unitaryRetract (M b) : Matrix n n ℂ).IsSymm) {lam : n → ℝ → Circle}
    (hlam : ∀ j : n, ContinuousOn (lam j) (Icc a b)) (hroots : ∀ t ∈ Icc a b,
      (unitaryRetract (M t) : Matrix n n ℂ).charpoly.roots =
        Finset.univ.val.map (fun j ↦ (lam j t : ℂ))) :
    clmMaslovIndex a b (fun _ ↦ refLagrangian n)
        (fun t ↦ symplecticAct (M t).1 (refLagrangian n)) =
      ∑ j : n, circleCrossingNumber a b (fun t ↦ lam j t ^ 2) := by
  have ha := left_mem_Icc.mpr hab; have hb := right_mem_Icc.mpr hab
  have ht := torusCrossingNumber_eq_prod_integral_add_endpoint hab
    (f := fun t j ↦ lam j t ^ 2) (fun j ↦ (hlam j).pow 2)
  apply Int.cast_injective (α := ℝ)
  rw [clmMaslovIndex_refLagrangian_eq_sqEigen_formula hab hM ha_symm hb_symm,
    ← torusCrossingNumber_def a b (fun t j ↦ lam j t ^ 2), ht,
    circlePullbackIntegral_congr hab (g := fun t ↦ ∏ j : n, lam j t ^ 2) (fun t ht ↦ by
      rw [detCircle_eq_prod_of_roots (hroots t ht), ← Finset.prod_pow]),
    unitarySqAngleSum_of_roots (hroots a ha), unitarySqAngleSum_of_roots (hroots b hb),
    unitarySqOneCount_of_roots (hroots a ha), unitarySqOneCount_of_roots (hroots b hb)]
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
private lemma contDiff_of_entries {m : Type*} [Fintype m] [DecidableEq m] {f : ℝ → Matrix m m ℝ}
    (hf : ∀ i j, ContDiff ℝ ⊤ (fun t ↦ f t i j)) : ContDiff ℝ ⊤ f :=
  (({ toFun := fun g i j ↦ g (i, j), invFun := fun M p ↦ M p.1 p.2, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
      (m × m → ℝ) ≃ₗ[ℝ] Matrix m m ℝ).toLinearMap.toContinuousLinearMap.contDiff
    (n := (⊤ : WithTop ℕ∞))).comp (contDiff_pi.mpr fun p ↦ hf p.1 p.2)
private def scalarUnitary1 (c : Circle) : unitaryGroup (Fin 1) ℂ :=
  unitaryTorusHom (Fin 1) fun _ ↦ c
private lemma roots_scalarUnitary1 (c : Circle) :
    (scalarUnitary1 c : Matrix (Fin 1) (Fin 1) ℂ).charpoly.roots =
      Finset.univ.val.map (fun _ : Fin 1 ↦ (c : ℂ)) := by
  simpa [scalarUnitary1, coe_unitaryTorusHom] using
    (Matrix.charpoly_diagonal (fun _ : Fin 1 ↦ (c : ℂ))).symm ▸
      roots_prod_X_sub_C (fun _ : Fin 1 ↦ (c : ℂ))
private def rot2Orth (α : ℝ) : orthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos α, -Real.sin α; Real.sin α, Real.cos α], by
    rw [mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, of_apply, cons_val_zero,
        cons_val_one, cons_val_fin_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        one_ne_zero, zero_ne_one, ↓reduceIte] <;> linarith [Real.cos_sq_add_sin_sq α]⟩
/-- **Counterexample to uncoupled two-path endpoint subtraction** (`n = Fin 1`, `[0, 1]`):
`M₁(t) = K(e^{iπ/4})`, `M₂(t) = K(e^{itπ/8})` have `L₁(t) ∩ L₂(t) = ⊥` and `μ_CLM = 0`, while the
uncoupled subtraction of single-path endpoint formulas evaluates to `1 ≠ 0`. -/
theorem thmMain_uncoupled_endpoint_counterexample : ∃ M₁ M₂ : ℝ → symplecticGroup (Fin 1) ℝ,
    ContDiff ℝ ⊤ (fun t ↦ (M₁ t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ∧
    ContDiff ℝ ⊤ (fun t ↦ (M₂ t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, symplecticAct (M₁ t).1 (refLagrangian (Fin 1)) ⊓
        symplecticAct (M₂ t).1 (refLagrangian (Fin 1)) = ⊥) ∧
    clmMaslovIndex 0 1 (fun t ↦ symplecticAct (M₁ t).1 (refLagrangian (Fin 1)))
      (fun t ↦ symplecticAct (M₂ t).1 (refLagrangian (Fin 1))) = 0 ∧
    (circlePullbackIntegral 0 1 (fun t ↦ detCircle (unitaryRetract (M₂ t)) ^ 2) -
      circlePullbackIntegral 0 1 (fun t ↦ detCircle (unitaryRetract (M₁ t)) ^ 2)) +
      ((unitaryCanonicalAngleSum (souriau (unitaryRetract (M₂ 0))) -
        unitaryCanonicalAngleSum (souriau (unitaryRetract (M₂ 1)))) / (2 * Real.pi) -
      (unitaryCanonicalAngleSum (souriau (unitaryRetract (M₁ 0))) -
        unitaryCanonicalAngleSum (souriau (unitaryRetract (M₁ 1)))) / (2 * Real.pi)) +
      (((unitaryOneEigenCount (souriau (unitaryRetract (M₂ 0))) : ℝ) -
        (unitaryOneEigenCount (souriau (unitaryRetract (M₂ 1))) : ℝ)) -
      ((unitaryOneEigenCount (souriau (unitaryRetract (M₁ 0))) : ℝ) -
        (unitaryOneEigenCount (souriau (unitaryRetract (M₁ 1))) : ℝ))) = 1 := by
  let A₁ : ℝ → unitaryGroup (Fin 1) ℂ := fun _ ↦ scalarUnitary1 (Circle.exp (Real.pi / 4))
  let A₂ : ℝ → unitaryGroup (Fin 1) ℂ := fun t ↦ scalarUnitary1 (Circle.exp (t * (Real.pi / 8)))
  let M₁ := fun t ↦ unitaryInclusion (A₁ t); let M₂ := fun t ↦ unitaryInclusion (A₂ t)
  have hM₂_cd : ContDiff ℝ ⊤ (fun t ↦ (M₂ t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :=
    contDiff_of_entries fun i j ↦ by
      rcases i with i | i <;> rcases j with j | j <;> (fin_cases i; fin_cases j) <;>
        simp only [M₂, A₂, coe_unitaryInclusion, realify_apply_inl_inl, realify_apply_inl_inr,
          realify_apply_inr_inl, realify_apply_inr_inr, scalarUnitary1, coe_unitaryTorusHom,
          Matrix.diagonal_apply_eq, Circle.coe_exp, RCLike.re_to_complex, RCLike.im_to_complex,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> fun_prop
  have hsour (c : Circle) : souriau (scalarUnitary1 c) = scalarUnitary1 (c ^ 2) :=
    Subtype.ext (by ext i j; fin_cases i; fin_cases j; simp [coe_souriau, scalarUnitary1,
      coe_unitaryTorusHom, sq])
  have hinf : ∀ t ∈ Icc (0 : ℝ) 1, symplecticAct (M₁ t).1 (refLagrangian (Fin 1)) ⊓
      symplecticAct (M₂ t).1 (refLagrangian (Fin 1)) = ⊥ := fun t ht ↦ by
    rw [Submodule.eq_bot_iff]; intro v hv
    have hfin : Module.finrank ℝ ↥(symplecticAct (M₁ t).1 (refLagrangian (Fin 1)) ⊓
        symplecticAct (M₂ t).1 (refLagrangian (Fin 1))) = 0 := by
      dsimp only [M₁, M₂]; rw [← unitaryOneEigenCount_souriau_rel]
      have hrel : souriau ((A₁ t)⁻¹ * A₂ t) =
          scalarUnitary1 (Circle.exp (2 * (t * (Real.pi / 8) - Real.pi / 4))) := by
        have hmulA : (A₁ t)⁻¹ * A₂ t =
            scalarUnitary1 ((Circle.exp (Real.pi / 4))⁻¹ * Circle.exp (t * (Real.pi / 8))) := by
          dsimp [A₁, A₂, scalarUnitary1]; rw [← map_inv, ← map_mul]; rfl
        rw [hmulA, hsour]; congr 1
        simp only [← Circle.exp_neg, ← Circle.exp_add, sq]; congr 1; ring
      rw [hrel, unitaryOneEigenCount_of_roots (roots_scalarUnitary1 _), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, one_smul]
      refine circleOneIndicator_of_ne_one fun h ↦ ?_
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp (h.trans Circle.exp_zero.symm)
      have hk1 : (-1 : ℤ) < k := by
        exact_mod_cast (by nlinarith [ht.1, ht.2, hk, Real.pi_pos] : (-1 : ℝ) < k)
      have hk2 : k < (0 : ℤ) := by
        exact_mod_cast (by nlinarith [ht.1, ht.2, hk, Real.pi_pos] : (k : ℝ) < 0)
      omega
    exact (Submodule.finrank_eq_zero.mp hfin ▸ hv : v ∈ (⊥ : Submodule ℝ _))
  have hclm0 : clmMaslovIndex 0 1 (fun t ↦ symplecticAct (M₁ t).1 (refLagrangian (Fin 1)))
      (fun t ↦ symplecticAct (M₂ t).1 (refLagrangian (Fin 1))) = 0 :=
    clmMaslovIndex_eq_zero_of_finrank_inf_const zero_le_one
      (isContinuousLagrangianPath_symplecticAct (M := M₁)
        (by dsimp [M₁, A₁]; exact continuousOn_const))
      (isContinuousLagrangianPath_symplecticAct
        (Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hM₂_cd.continuous.continuousOn))
      fun t ht ↦ by rw [hinf t ht, finrank_bot]
  have hret1 (t : ℝ) : unitaryRetract (M₁ t) = A₁ t := unitaryRetract_unitaryInclusion _
  have hret2 (t : ℝ) : unitaryRetract (M₂ t) = A₂ t := unitaryRetract_unitaryInclusion _
  have hint2 : circlePullbackIntegral 0 1 (fun t ↦ detCircle (A₂ t) ^ 2) = 1 / 8 := by
    rw [circlePullbackIntegral_eq_lift_sub zero_le_one (θ := fun t ↦ t * (Real.pi / 4))
      (by fun_prop) fun t _ ↦ by
        rw [detCircle_eq_prod_of_roots (roots_scalarUnitary1 _), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, pow_one, sq, ← Circle.exp_add]; congr 1; ring]
    field_simp [Real.pi_ne_zero]; ring
  have hpi_pos := Real.pi_pos; have hang20 : unitaryCanonicalAngleSum (souriau (A₂ 0)) = 0 := by
    simp [A₂, hsour, unitaryCanonicalAngleSum_of_roots (roots_scalarUnitary1 _)]
  have hang21 : unitaryCanonicalAngleSum (souriau (A₂ 1)) = Real.pi / 4 := by
    rw [show A₂ 1 = scalarUnitary1 (Circle.exp (Real.pi / 8)) by simp [A₂], hsour,
      unitaryCanonicalAngleSum_of_roots (roots_scalarUnitary1 _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, one_smul, sq, ← Circle.exp_add,
      show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring,
      circleCanonicalAngle_eq_of_mem_Ico ⟨by linarith, by linarith⟩ rfl]
  have hcnt20 : unitaryOneEigenCount (souriau (A₂ 0)) = 1 := by
    simp [A₂, hsour, unitaryOneEigenCount_of_roots (roots_scalarUnitary1 _)]
  have hcnt21 : unitaryOneEigenCount (souriau (A₂ 1)) = 0 := by
    rw [show A₂ 1 = scalarUnitary1 (Circle.exp (Real.pi / 8)) by simp [A₂], hsour,
      unitaryOneEigenCount_of_roots (roots_scalarUnitary1 _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, one_smul]
    refine circleOneIndicator_of_ne_one fun h ↦ ?_
    rw [sq, ← Circle.exp_add, show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring] at h
    have h0 := circleCanonicalAngle_eq_of_mem_Ico (z := 1) ⟨by linarith, by linarith⟩ h
    rw [circleCanonicalAngle_one] at h0; linarith
  have hint1 : circlePullbackIntegral 0 1 (fun t ↦ detCircle (A₁ t) ^ 2) = 0 := by
    dsimp [A₁]; exact circlePullbackIntegral_const 0 1 _
  refine ⟨M₁, M₂, by dsimp [M₁, A₁]; exact contDiff_const, hM₂_cd, hinf, hclm0, ?_⟩
  simp only [hret1, hret2, hint1, hint2, hang20, hang21, hcnt20, hcnt21, A₁]
  field_simp [Real.pi_ne_zero]; ring
/-- **Counterexample to the non-symmetric squared-eigenvalue formula** (`n = Fin 2`, `[0, 1]`):
`M(t) = K(R(tπ/3))` fixes `L₀` so `μ_CLM = 0`, while both the squared-eigenvalue endpoint formula
and the sum of squared-eigenvalue crossing numbers evaluate to `1 ≠ 0`. -/
theorem thmMain_nonsymmetric_frame_counterexample :
    ∃ (M : ℝ → symplecticGroup (Fin 2) ℝ) (lam : Fin 2 → ℝ → Circle),
      ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, symplecticAct (M t).1 (refLagrangian (Fin 2)) = refLagrangian (Fin 2)) ∧
      (∀ j : Fin 2, ContinuousOn (lam j) (Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (unitaryRetract (M t) : Matrix (Fin 2) (Fin 2) ℂ).charpoly.roots =
        Finset.univ.val.map (fun j ↦ (lam j t : ℂ))) ∧
      clmMaslovIndex 0 1 (fun _ ↦ refLagrangian (Fin 2))
        (fun t ↦ symplecticAct (M t).1 (refLagrangian (Fin 2))) = 0 ∧
      circlePullbackIntegral 0 1 (fun t ↦ detCircle (unitaryRetract (M t)) ^ 2) +
        (unitarySqAngleSum (unitaryRetract (M 0)) - unitarySqAngleSum (unitaryRetract (M 1))) /
          (2 * Real.pi) +
        ((unitarySqOneCount (unitaryRetract (M 0)) : ℝ) -
          (unitarySqOneCount (unitaryRetract (M 1)) : ℝ)) = 1 ∧
      (∑ j : Fin 2, circleCrossingNumber 0 1 (fun t ↦ lam j t ^ 2)) = 1 := by
  let A : ℝ → unitaryGroup (Fin 2) ℂ := fun t ↦ orthogonalToUnitary (rot2Orth (t * (Real.pi / 3)))
  let M : ℝ → symplecticGroup (Fin 2) ℝ := fun t ↦ unitaryInclusion (A t)
  let lam : Fin 2 → ℝ → Circle := fun j t ↦
    if j = 0 then Circle.exp (t * (Real.pi / 3)) else Circle.exp (-(t * (Real.pi / 3)))
  have hM_cd : ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)) :=
    contDiff_of_entries fun i j ↦ by
      rcases i with i | i <;> rcases j with j | j <;> (fin_cases i <;> fin_cases j) <;>
        simp only [M, A, coe_unitaryInclusion, coe_orthogonalToUnitary, realify_apply_inl_inl,
          realify_apply_inl_inr, realify_apply_inr_inl, realify_apply_inr_inr, rot2Orth,
          Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.re_to_complex, RCLike.im_to_complex,
          Complex.ofReal_re, Complex.ofReal_im, neg_zero, Fin.mk_zero, Fin.mk_one] <;> fun_prop
  have hfix (t : ℝ) : symplecticAct (M t).1 (refLagrangian (Fin 2)) = refLagrangian (Fin 2) := by
    simpa [M] using ((symplecticAct_unitaryInclusion_eq_iff 1 (A t)).2
      ⟨rot2Orth (t * (Real.pi / 3)), (one_mul _).symm⟩).symm
  have hret (t : ℝ) : unitaryRetract (M t) = A t := unitaryRetract_unitaryInclusion _
  have hroots (t : ℝ) : (A t : Matrix (Fin 2) (Fin 2) ℂ).charpoly.roots =
      Finset.univ.val.map (fun j : Fin 2 ↦ (lam j t : ℂ)) := by
    have hcp : (A t : Matrix (Fin 2) (Fin 2) ℂ).charpoly = ∏ j : Fin 2, (X - C (lam j t : ℂ)) := by
      rw [charpoly_fin_two, Fin.prod_univ_two]
      have htr : (A t : Matrix (Fin 2) (Fin 2) ℂ).trace = (lam 0 t : ℂ) + (lam 1 t : ℂ) := by
        simp only [trace, diag, Fin.sum_univ_two, A, coe_orthogonalToUnitary, rot2Orth, map_apply,
          of_apply, cons_val_zero, cons_val_one, lam, ↓reduceIte, one_ne_zero, Circle.coe_exp,
          Complex.ofReal_neg, neg_mul]
        rw [show -(↑(t * (Real.pi / 3)) * Complex.I) = ((-(t * (Real.pi / 3)) : ℝ) : ℂ) * Complex.I
            by push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I]
        push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
      have hdet : (A t : Matrix (Fin 2) (Fin 2) ℂ).det = (lam 0 t : ℂ) * (lam 1 t : ℂ) := by
        rw [det_fin_two]
        simp only [A, coe_orthogonalToUnitary, rot2Orth, map_apply, of_apply, cons_val_zero,
          cons_val_one, lam, ↓reduceIte, one_ne_zero, ← Circle.coe_mul, ← Circle.exp_add,
          add_neg_cancel, Circle.exp_zero, Circle.coe_one]
        norm_cast; linarith [Real.cos_sq_add_sin_sq (t * (Real.pi / 3))]
      rw [htr, hdet, map_add, map_mul]; ring
    rw [hcp, roots_prod_X_sub_C]
  have hlam_cont : ∀ j : Fin 2, ContinuousOn (lam j) (Icc (0 : ℝ) 1) := fun j ↦ by
    fin_cases j <;> exact (Circle.isCoveringMap_exp.continuous.comp (by fun_prop)).continuousOn
  have hcross : (∑ j : Fin 2, circleCrossingNumber 0 1 (fun t ↦ lam j t ^ 2)) = 1 := by
    rw [Fin.sum_univ_two,
      circleCrossingNumber_eq_ceil_sub_ceil zero_le_one (θ := fun t ↦ 2 * (t * (Real.pi / 3)))
        (by fun_prop) (fun t _ ↦ by dsimp [lam]; rw [sq, ← Circle.exp_add]; congr 1; ring),
      circleCrossingNumber_eq_ceil_sub_ceil zero_le_one (θ := fun t ↦ -(2 * (t * (Real.pi / 3))))
        (by fun_prop) (fun t _ ↦ by dsimp [lam]; rw [sq, ← Circle.exp_add]; congr 1; ring),
      show 2 * (0 * (Real.pi / 3)) / (2 * Real.pi) = 0 by ring,
      show -(2 * (0 * (Real.pi / 3))) / (2 * Real.pi) = 0 by ring,
      show 2 * (1 * (Real.pi / 3)) / (2 * Real.pi) = 1 / 3 by field_simp [Real.pi_ne_zero],
      show -(2 * (1 * (Real.pi / 3))) / (2 * Real.pi) = -(1 / 3) by field_simp [Real.pi_ne_zero],
      show ⌈(1 / 3 : ℝ)⌉ = 1 from Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
      show ⌈-(1 / 3 : ℝ)⌉ = 0 from Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩]; norm_num
  have hrhs : circlePullbackIntegral 0 1 (fun t ↦ detCircle (A t) ^ 2) +
      (unitarySqAngleSum (A 0) - unitarySqAngleSum (A 1)) / (2 * Real.pi) +
      ((unitarySqOneCount (A 0) : ℝ) - (unitarySqOneCount (A 1) : ℝ)) = 1 := by
    have ht := torusCrossingNumber_eq_prod_integral_add_endpoint zero_le_one
      (f := fun t j ↦ lam j t ^ 2) (fun j ↦ (hlam_cont j).pow 2)
    rw [torusCrossingNumber_def, hcross, Int.cast_one] at ht
    rw [circlePullbackIntegral_congr zero_le_one (g := fun t ↦ ∏ j : Fin 2, lam j t ^ 2)
        (fun t _ ↦ by rw [detCircle_eq_prod_of_roots (hroots t), ← Finset.prod_pow]),
      unitarySqAngleSum_of_roots (hroots 0), unitarySqAngleSum_of_roots (hroots 1),
      unitarySqOneCount_of_roots (hroots 0), unitarySqOneCount_of_roots (hroots 1)]
    simpa only [Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div] using ht.symm
  refine ⟨M, lam, hM_cd, fun t _ ↦ hfix t, hlam_cont, fun t _ ↦ hret t ▸ hroots t, ?_,
    by simpa only [hret] using hrhs, hcross⟩
  rw [clmMaslovIndex_congr (fun _ _ ↦ rfl) (fun t _ ↦ hfix t), clmMaslovIndex_const]
end PaperTheorems

end Papers.arxiv_2609_03061
