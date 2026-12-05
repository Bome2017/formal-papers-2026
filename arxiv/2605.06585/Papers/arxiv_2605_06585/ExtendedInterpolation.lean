module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Jisun Park, Bartolomeo
   Stellato, "Learning Distributionally Robust First-Order Methods for Convex Optimization",
   arXiv:2605.06585 (v2), https://arxiv.org/abs/2605.06585. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ParrottCompletion
public import Papers.arxiv_2605_06585.ConicEngine
import Mathlib.LinearAlgebra.Vandermonde

/-! # Extended `(DRO-PEP)` with Linear Operator and Quadratic Interpolations (Appendix A.4)
Formalizes Appendix A.4 (`appendix:extended_dual_dro_pep`) of Ranjan, Park, and Stellato
(*Learning Distributionally Robust First-Order Methods for Convex Optimization*,
`arXiv:2605.06585v2`).
## Main declarations
* `counterexample_eq_linear_supp_transposed_dims`, `linear_operator_interpolation_iff`,
  `quadSuppSet`, `mem_quadSuppSet_iff_exists_symm_quad`, `extHMat`, `quadPepC`, `quadPepD`,
  `toMatrix_extHMat_quadPep_eq`: Example 1 (`\label{eq:linear_supp}`, `\label{eq:quad_supp}`).
* `extXiSet`, `ExtDroPepDualVar`, `IsExtDroPepDualFeasible`, `extDroPepDualObj`,
  `extDroPepDualVal`, `IsExtDroPepPrimalFeasible`, `extDroPepPrimalObj`, `extDroPepPrimalVal`,
  `IsExtDroPepPrimalOptimal`, `fenchelConj_neg_pepObj`, `extXiSet_support_strong_duality`,
  `exists_quadPep_slater`, `extDroPep_strong_duality`, `quadDroPep_strong_duality`:
  Extended `(DRO-PEP)` Strong Duality Lemma and quadratic specialization.
## Source correspondence
* Appendix A.4 (`\label{appendix:extended_dual_dro_pep}`, Example 1 `\label{eq:linear_supp}`,
  `\label{eq:quad_supp}`, and the unnumbered Extended `(DRO-PEP)` Lemma).
## Formalization notes
* In Example 1 (`eq:linear_supp`, corrected in `arXiv:2605.06585v2`), an earlier `v1` draft wrote
  `M ∈ ℝ^{n × m}` with `V = M X` and `U = Mᵀ Y` for `X ∈ ℝ^{n × N₁}`, `Y ∈ ℝ^{m × N₁}`,
  `U ∈ ℝ^{m × N₂}`, and `V ∈ ℝ^{n × N₂}`. For `N₁ ≠ N₂` the products are ill-typed, and even for
  `n = m = N₁ = N₂ = 1` the equivalence fails (`counterexample_eq_linear_supp_transposed_dims`);
  the cited result (Bousselmi–Hendrickx–Glineur, *SIAM J. Optim.* 2024, Theorem 3.1) and
  `arXiv:2605.06585v2` use `M ∈ ℝ^{m × n}` satisfying `Y = M X` and `V = Mᵀ U`
  (`linear_operator_interpolation_iff`). -/
public section
open Filter MeasureTheory Topology
open Matrix (SymmFrobenius)
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
namespace Papers.arxiv_2605_06585

/-- Concrete `1 × 1` counterexample to the swapped equations `V = M * X` and `U = Mᵀ * Y` in
Example 1 (`\label{eq:linear_supp}`). -/
theorem counterexample_eq_linear_supp_transposed_dims :
    let L : ℝ := 1
    let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let U : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let V : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    Xᵀ * V = Yᵀ * U ∧ (L ^ 2 • (Xᵀ * X) - Yᵀ * Y).PosSemidef ∧
      (L ^ 2 • (Uᵀ * U) - Vᵀ * V).PosSemidef ∧
      ¬ ∃ M : Matrix (Fin 1) (Fin 1) ℝ, ‖M‖ ≤ L ∧ V = M * X ∧ U = Mᵀ * Y := by
  intro L X Y U V
  have hmat : L ^ 2 • (Xᵀ * X) - Yᵀ * Y = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [L, X, Y, Matrix.mul_apply, Function.swap]; norm_num
  have hpsd : (L ^ 2 • (Xᵀ * X) - Yᵀ * Y).PosSemidef :=
    hmat ▸ Matrix.PosSemidef.one.smul (by norm_num)
  refine ⟨?_, hpsd, hpsd, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [X, Y, U, V, Matrix.mul_apply]
  · rintro ⟨M, -, hV, hU⟩
    have h1 := congr_fun₂ hV 0 0; have h2 := congr_fun₂ hU 0 0
    simp [X, Y, U, V, Matrix.mul_apply] at h1 h2; linarith

/-- **Repaired Linear Operator Interpolation** (Example 1, Bousselmi–Hendrickx–Glineur
Theorem 3.1): for `0 ≤ L`, there exists `M : Matrix m n ℝ` with spectral norm `‖M‖ ≤ L` satisfying
`M * X = Y` and `Mᵀ * U = V` iff `Xᵀ * V = Yᵀ * U`, `Yᵀ * Y ≤ L² • (Xᵀ * X)`, and
`Vᵀ * V ≤ L² • (Uᵀ * U)`. -/
theorem linear_operator_interpolation_iff {m n p q : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Finite p] [Finite q] {L : ℝ} (hL : 0 ≤ L)
    (X : Matrix n p ℝ) (Y : Matrix m p ℝ) (U : Matrix m q ℝ) (V : Matrix n q ℝ) :
    (∃ M : Matrix m n ℝ, ‖M‖ ≤ L ∧ M * X = Y ∧ Mᵀ * U = V) ↔
      Xᵀ * V = Yᵀ * U ∧ (L ^ 2 • (Xᵀ * X) - Yᵀ * Y).PosSemidef ∧
        (L ^ 2 • (Uᵀ * U) - Vᵀ * V).PosSemidef :=
  Matrix.exists_norm_le_and_mul_eq_and_transpose_mul_eq_iff hL X Y U V

/-- Convex quadratic interpolation set `𝒬_{μ, L}` (`\label{eq:quad_supp}`) of triples `(X, P, F)`
satisfying `Xᵀ P = Pᵀ X`, `(P - μ X)ᵀ (L X - P) ⪰ 0`, and `F_i = (1 / 2) ⟨x_i, g_i⟩`. -/
def quadSuppSet (d K : ℕ) (μ L : ℝ) :
    Set (Matrix (Fin d) (Fin (K + 1)) ℝ × Matrix (Fin d) (Fin (K + 1)) ℝ ×
      EuclideanSpace ℝ (Fin (K + 1))) :=
  {t | t.1ᵀ * t.2.1 = t.2.1ᵀ * t.1 ∧
    ((t.2.1 - μ • t.1)ᵀ * (L • t.1 - t.2.1)).PosSemidef ∧
    ∀ i : Fin (K + 1), t.2.2.ofLp i = (1 / 2 : ℝ) * (t.1.col i ⬝ᵥ t.2.1.col i)}

lemma quadSuppSet_def (d K : ℕ) (μ L : ℝ) :
    quadSuppSet d K μ L =
      {t | t.1ᵀ * t.2.1 = t.2.1ᵀ * t.1 ∧
        ((t.2.1 - μ • t.1)ᵀ * (L • t.1 - t.2.1)).PosSemidef ∧
        ∀ i : Fin (K + 1), t.2.2.ofLp i = (1 / 2 : ℝ) * (t.1.col i ⬝ᵥ t.2.1.col i)} := by rfl

@[simp, grind =] lemma mem_quadSuppSet_iff {d K : ℕ} {μ L : ℝ}
    {X P : Matrix (Fin d) (Fin (K + 1)) ℝ} {F : EuclideanSpace ℝ (Fin (K + 1))} :
    (X, P, F) ∈ quadSuppSet d K μ L ↔
      Xᵀ * P = Pᵀ * X ∧ ((P - μ • X)ᵀ * (L • X - P)).PosSemidef ∧
        ∀ i : Fin (K + 1), F.ofLp i = (1 / 2 : ℝ) * (X.col i ⬝ᵥ P.col i) := by rfl

/-- **Convex Quadratic Interpolation Characterization** (`\label{eq:quad_supp}`): for `μ ≤ L`,
`(X, P, F) ∈ quadSuppSet d K μ L` iff there exists symmetric `Q : Matrix (Fin d) (Fin d) ℝ` with
`μ • 1 ≤ Q ≤ L • 1` such that `g_i = Q x_i` and `f_i = (1 / 2) x_iᵀ Q x_i` for all `i`. -/
theorem mem_quadSuppSet_iff_exists_symm_quad {d K : ℕ} {μ L : ℝ} (hμL : μ ≤ L)
    {X P : Matrix (Fin d) (Fin (K + 1)) ℝ} {F : EuclideanSpace ℝ (Fin (K + 1))} :
    (X, P, F) ∈ quadSuppSet d K μ L ↔
      ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.IsSymm ∧
        (Q - μ • 1).PosSemidef ∧ (L • 1 - Q).PosSemidef ∧
        ∀ i : Fin (K + 1), P.col i = Q *ᵥ X.col i ∧
          F.ofLp i = (1 / 2 : ℝ) * (X.col i ⬝ᵥ (Q *ᵥ X.col i)) := by
  have hmul_iff (Q : Matrix (Fin d) (Fin d) ℝ) :
      Q * X = P ↔ ∀ i : Fin (K + 1), P.col i = Q *ᵥ X.col i := by
    refine ⟨fun hEq i ↦ ?_, fun hcol ↦ ?_⟩
    · ext r; simpa [Matrix.col, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        (congr_fun₂ hEq r i).symm
    · ext r i; simpa [Matrix.col, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        (congrFun (hcol i) r).symm
  rw [mem_quadSuppSet_iff, ← and_assoc,
    ← Matrix.exists_isSymm_and_posSemidef_sub_and_mul_eq_iff hμL X P]
  constructor
  · rintro ⟨⟨Q, hSymm, hQμ, hLQ, hQX⟩, hF⟩; have hcols := (hmul_iff Q).mp hQX
    exact ⟨Q, hSymm, hQμ, hLQ, fun i ↦ ⟨hcols i, by rw [← hcols i]; exact hF i⟩⟩
  · rintro ⟨Q, hSymm, hQμ, hLQ, hQF⟩
    exact ⟨⟨Q, hSymm, hQμ, hLQ, (hmul_iff Q).mpr fun i ↦ (hQF i).1⟩,
      fun i ↦ by rw [(hQF i).1]; exact (hQF i).2⟩
/-- Continuous linear PSD-constraint operator `H : LiftedSpace K →L[ℝ] SymmFrobenius (Fin (K + 1))`
associated with `(C, dVec)`, symmetrized across `(k, l)` and agreeing entrywise with
`Tr(C_{kl}ᵀ G) + d_{kl}ᵀ F` whenever `(C, dVec)` is symmetric in `(k, l)`. -/
noncomputable def extHMat {K : ℕ} (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1))) :
    LiftedSpace K →L[ℝ] SymmFrobenius (Fin (K + 1)) := LinearMap.toContinuousLinearMap
  { toFun ξ := SymmFrobenius.ofIsSymm
      (Matrix.of fun k l ↦ (1 / 2 : ℝ) * (inner ℝ (WithLp.toLp 2 (C k l, dVec k l)) ξ +
        inner ℝ (WithLp.toLp 2 (C l k, dVec l k)) ξ))
      (Matrix.IsSymm.ext_iff.mpr fun k l ↦ by simp [Matrix.of_apply, add_comm])
    map_add' ξ₁ ξ₂ := SymmFrobenius.toMatrix_injective <| by
      rw [map_add, SymmFrobenius.toMatrix_ofIsSymm, SymmFrobenius.toMatrix_ofIsSymm,
        SymmFrobenius.toMatrix_ofIsSymm]
      ext k l; simp only [Matrix.add_apply, Matrix.of_apply, inner_add_right]; ring
    map_smul' r ξ := SymmFrobenius.toMatrix_injective <| by
      rw [RingHom.id_apply, map_smul, SymmFrobenius.toMatrix_ofIsSymm,
        SymmFrobenius.toMatrix_ofIsSymm]
      ext k l; simp only [Matrix.smul_apply, Matrix.of_apply, inner_smul_right, smul_eq_mul]; ring }
@[simp, grind =] lemma toMatrix_extHMat_apply {K : ℕ}
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξ : LiftedSpace K) (k l : Fin (K + 1)) : (extHMat C dVec ξ).toMatrix k l = (1 / 2 : ℝ) *
      (inner ℝ (WithLp.toLp 2 (C k l, dVec k l)) ξ +
        inner ℝ (WithLp.toLp 2 (C l k, dVec l k)) ξ) := by simp [extHMat]
/-- When `C k l = C l k` and `dVec k l = dVec l k`, entry `(k, l)` of `extHMat C dVec ξ` equals
`Tr(C_{kl}ᵀ G) + d_{kl}ᵀ F` (`main.tex:1352, 1388`). -/
theorem toMatrix_extHMat_of_symm {K : ℕ}
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξ : LiftedSpace K) {k l : Fin (K + 1)} (hC : C k l = C l k) (hd : dVec k l = dVec l k) :
    (extHMat C dVec ξ).toMatrix k l =
      ((C k l).toMatrixᵀ * ξ.fst.toMatrix).trace + (dVec k l).ofLp ⬝ᵥ ξ.snd.ofLp := by
  rw [toMatrix_extHMat_apply, ← hC, ← hd, ← two_mul,
    show (1 / 2 : ℝ) * (2 * inner ℝ (WithLp.toLp 2 (C k l, dVec k l)) ξ) =
      inner ℝ (WithLp.toLp 2 (C k l, dVec k l)) ξ by ring,
    liftedSpace_inner_eq_trace_dotProduct, (C k l).transpose_toMatrix]; rfl
/-- Exact adjoint formula `(extHMat C dVec).adjoint H = ∑ k, ∑ l, H_{kl} • (C_{kl}, d_{kl})`. -/
theorem extHMat_adjoint_apply {K : ℕ} (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (H : SymmFrobenius (Fin (K + 1))) : (extHMat C dVec).adjoint H =
      ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), H.toMatrix k l • WithLp.toLp 2 (C k l, dVec k l) := by
  refine ext_inner_right ℝ fun ξ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, SymmFrobenius.inner_eq_sum]
  simp only [toMatrix_extHMat_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
  have hswap : ∑ k : Fin (K + 1), ∑ l : Fin (K + 1),
      H.toMatrix k l * inner ℝ (WithLp.toLp 2 (C l k, dVec l k)) ξ =
      ∑ k : Fin (K + 1), ∑ l : Fin (K + 1),
        H.toMatrix k l * inner ℝ (WithLp.toLp 2 (C k l, dVec k l)) ξ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [H.toMatrix_apply_comm l k]
  have hlhs : ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), H.toMatrix k l * ((1 / 2 : ℝ) *
      (inner ℝ (WithLp.toLp 2 (C k l, dVec k l)) ξ +
        inner ℝ (WithLp.toLp 2 (C l k, dVec l k)) ξ)) =
      (1 / 2 : ℝ) * ∑ k : Fin (K + 1), ∑ l : Fin (K + 1),
        H.toMatrix k l * inner ℝ (WithLp.toLp 2 (C k l, dVec k l)) ξ +
      (1 / 2 : ℝ) * ∑ k : Fin (K + 1), ∑ l : Fin (K + 1),
        H.toMatrix k l * inner ℝ (WithLp.toLp 2 (C l k, dVec l k)) ξ := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext k; congr 1; ext l; ring
  rw [hlhs, hswap]; ring
/-- Explicit Gram-matrix coefficient family `C_{kl} ∈ S^{K+2}` expressing the symmetrized quadratic
interpolation matrix when `X = S * W_X` and `P = S * W_P`. -/
noncomputable def quadPepC {K : ℕ} (W_X W_P : Matrix (Fin (K + 2)) (Fin (K + 1)) ℝ) (μ L : ℝ)
    (k l : Fin (K + 1)) : SymmFrobenius (Fin (K + 2)) :=
  let U := W_P - μ • W_X; let V := L • W_X - W_P
  SymmFrobenius.ofIsSymm
    (Matrix.of fun a b ↦ (1 / 4 : ℝ) *
      (U a k * V b l + U b k * V a l + U a l * V b k + U b l * V a k))
    (Matrix.IsSymm.ext_iff.mpr fun a b ↦ by simp [Matrix.of_apply]; ring)
/-- Zero function-value coefficient family `d_{kl} = 0` accompanying `quadPepC`. -/
def quadPepD (K : ℕ) : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)) := fun _ _ ↦ 0
private lemma toMatrix_quadPepC_apply {K : ℕ} (W_X W_P : Matrix (Fin (K + 2)) (Fin (K + 1)) ℝ)
    (μ L : ℝ) (k l : Fin (K + 1)) (a b : Fin (K + 2)) :
    (quadPepC W_X W_P μ L k l).toMatrix a b = (1 / 4 : ℝ) *
      ((W_P - μ • W_X) a k * (L • W_X - W_P) b l + (W_P - μ • W_X) b k * (L • W_X - W_P) a l +
        (W_P - μ • W_X) a l * (L • W_X - W_P) b k + (W_P - μ • W_X) b l * (L • W_X - W_P) a k) := by
  simp [quadPepC]
lemma quadPepC_symm {K : ℕ} (W_X W_P : Matrix (Fin (K + 2)) (Fin (K + 1)) ℝ) (μ L : ℝ)
    (k l : Fin (K + 1)) : quadPepC W_X W_P μ L k l = quadPepC W_X W_P μ L l k :=
  SymmFrobenius.ext fun a b ↦ by rw [toMatrix_quadPepC_apply, toMatrix_quadPepC_apply]; ring

/-- On any lifted pair `(gramMatrix S, F)` with `X = S * W_X`, `P = S * W_P`, and `Xᵀ P = Pᵀ X`,
`extHMat (quadPepC W_X W_P μ L) (quadPepD K)` evaluates to `(P - μ • X)ᵀ * (L • X - P)`. -/
theorem toMatrix_extHMat_quadPep_eq {d K : ℕ}
    (S : Matrix (Fin d) (Fin (K + 2)) ℝ) (W_X W_P : Matrix (Fin (K + 2)) (Fin (K + 1)) ℝ)
    (F : EuclideanSpace ℝ (Fin (K + 1))) (μ L : ℝ)
    (hsym : (S * W_X)ᵀ * (S * W_P) = (S * W_P)ᵀ * (S * W_X)) :
    (extHMat (quadPepC W_X W_P μ L) (quadPepD K)
      (WithLp.toLp 2 (gramMatrix S, F))).toMatrix =
      (S * W_P - μ • (S * W_X))ᵀ * (L • (S * W_X) - S * W_P) := by
  let X := S * W_X; let P := S * W_P
  let U := W_P - μ • W_X; let V := L • W_X - W_P; let G := gramMatrix S
  have hPU : P - μ • X = S * U := by dsimp only [X, P, U]; rw [Matrix.mul_sub, Matrix.mul_smul]
  have hPV : L • X - P = S * V := by dsimp only [X, P, V]; rw [Matrix.mul_sub, Matrix.mul_smul]
  have hM_symm : ((P - μ • X)ᵀ * (L • X - P))ᵀ = (P - μ • X)ᵀ * (L • X - P) := by
    have hXP : Xᵀ * P = Pᵀ * X := hsym
    simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, hXP]
  have hUV (k l : Fin (K + 1)) :
      ∑ a : Fin (K + 2), ∑ b : Fin (K + 2), U a k * V b l * G.toMatrix a b =
        ((P - μ • X)ᵀ * (L • X - P)) k l := by
    rw [hPU, hPV, Matrix.transpose_mul, Matrix.mul_assoc,
      show Sᵀ * (S * V) = G.toMatrix * V by rw [← Matrix.mul_assoc, ← toMatrix_gramMatrix],
      Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_; ring
  refine Matrix.ext fun k l ↦ ?_
  rw [toMatrix_extHMat_apply, ← quadPepC_symm W_X W_P μ L k l,
    show quadPepD K l k = quadPepD K k l from rfl, ← two_mul,
    show (1 / 2 : ℝ) * (2 * inner ℝ (WithLp.toLp 2 (quadPepC W_X W_P μ L k l, quadPepD K k l))
      (WithLp.toLp 2 (G, F))) = inner ℝ (WithLp.toLp 2 (quadPepC W_X W_P μ L k l, quadPepD K k l))
        (WithLp.toLp 2 (G, F)) by ring,
    liftedSpace_inner_eq, SymmFrobenius.inner_eq_sum]
  dsimp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hd0 : inner ℝ (quadPepD K k l) F = 0 := by simp [quadPepD]
  rw [hd0, add_zero]
  have hswap (U' V' : Fin (K + 2) → ℝ) :
      ∑ a : Fin (K + 2), ∑ b : Fin (K + 2), U' b * V' a * G.toMatrix a b =
        ∑ a : Fin (K + 2), ∑ b : Fin (K + 2), U' a * V' b * G.toMatrix a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [G.toMatrix_apply_comm b a]
  have hexp : ∑ a : Fin (K + 2), ∑ b : Fin (K + 2),
      (quadPepC W_X W_P μ L k l).toMatrix a b * G.toMatrix a b =
      (1 / 4 : ℝ) * (∑ a, ∑ b, U a k * V b l * G.toMatrix a b +
        ∑ a, ∑ b, U b k * V a l * G.toMatrix a b +
        ∑ a, ∑ b, U a l * V b k * G.toMatrix a b +
        ∑ a, ∑ b, U b l * V a k * G.toMatrix a b) := by
    simp only [toMatrix_quadPepC_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [U, V]; ring
  rw [hexp, hswap (fun a ↦ U a k) (fun b ↦ V b l), hswap (fun a ↦ U a l) (fun b ↦ V b k),
    hUV k l, hUV l k]
  have hkl : ((P - μ • X)ᵀ * (L • X - P)) l k = ((P - μ • X)ᵀ * (L • X - P)) k l := by
    simpa [Matrix.transpose_apply] using congr_fun₂ hM_symm k l
  linarith

/-- Extended PEP support set `Ξ = {ξ ∈ P.xiSet | extHMat C dVec ξ ∈ psdCone (Fin (K + 1))}`
(`main.tex:1343–1355`). -/
noncomputable def extXiSet {K M : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1))) : Set (LiftedSpace K) :=
  genPepXiSet P (extHMat C dVec)
lemma extXiSet_def {K M : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1))) :
    extXiSet P C dVec = genPepXiSet P (extHMat C dVec) := by rfl
@[simp, grind =] lemma mem_extXiSet_iff {K M : ℕ} {P : PepProgram K M}
    {C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2))}
    {dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1))} {ξ : LiftedSpace K} :
    ξ ∈ extXiSet P C dVec ↔
      ξ ∈ P.xiSet ∧ extHMat C dVec ξ ∈ ProperCone.psdCone (Fin (K + 1)) := by
  rw [extXiSet_def, mem_genPepXiSet_iff]
/-- Optimization variables `(s, τ, X, Y, y, H, lam)` for extended `(DRO-PEP)` (`main.tex:1427`). -/
@[ext] structure ExtDroPepDualVar (K M N : ℕ) where
  /-- Epigraph variables `s_i ∈ ℝ`. -/ s : Fin N → ℝ
  /-- Initial-condition multipliers `τ_i ≥ 0`. -/ τ : Fin N → ℝ
  /-- Matrix Wasserstein duals `X_i ∈ S^{K+2}`. -/ X : Fin N → SymmFrobenius (Fin (K + 2))
  /-- Vector Wasserstein duals `Y_i ∈ ℝ^{K+1}`. -/ Y : Fin N → EuclideanSpace ℝ (Fin (K + 1))
  /-- Nonnegative linear LMI multipliers `y_i ∈ ℝ_+^M`. -/ y : Fin N → EuclideanSpace ℝ (Fin M)
  /-- Positive-semidefinite multipliers `H̃_i ∈ S_+^{K+1}`. -/
  H : Fin N → SymmFrobenius (Fin (K + 1))
  /-- Wasserstein norm-ball multiplier `λ ≥ 0`. -/ lam : ℝ
/-- Dual feasibility predicate for extended `(DRO-PEP)` (`main.tex:1430–1447`). -/
def IsExtDroPepDualFeasible {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : ExtDroPepDualVar K M N) : Prop :=
  0 ≤ v.lam ∧ (∀ i, 0 ≤ v.τ i) ∧ (∀ i, v.y i ∈ ProperCone.nonnegOrthant (Fin M)) ∧
    (∀ i, v.H i ∈ ProperCone.psdCone (Fin (K + 1))) ∧
    (∀ i, -P.c0 * v.τ i - inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) + v.lam * ε ≤ v.s i) ∧
    (∀ i, v.τ i • P.A0 + ∑ m : Fin M, (v.y i).ofLp m • P.A m -
        ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), (v.H i).toMatrix k l • C k l -
          P.Aobj - v.X i ∈ ProperCone.psdCone (Fin (K + 2)) ∧
      v.τ i • P.b0 + ∑ m : Fin M, (v.y i).ofLp m • P.b m -
        ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), (v.H i).toMatrix k l • dVec k l -
          P.bobj - v.Y i = 0) ∧ (∀ i, ‖WithLp.toLp 2 (v.X i, v.Y i)‖ ≤ v.lam)
@[simp, grind =] lemma isExtDroPepDualFeasible_iff {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : ExtDroPepDualVar K M N) :
    IsExtDroPepDualFeasible P C dVec ξHat ε v ↔
      0 ≤ v.lam ∧ (∀ i, 0 ≤ v.τ i) ∧ (∀ i, v.y i ∈ ProperCone.nonnegOrthant (Fin M)) ∧
        (∀ i, v.H i ∈ ProperCone.psdCone (Fin (K + 1))) ∧
        (∀ i, -P.c0 * v.τ i - inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) +
          v.lam * ε ≤ v.s i) ∧
        (∀ i, v.τ i • P.A0 + ∑ m : Fin M, (v.y i).ofLp m • P.A m -
            ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), (v.H i).toMatrix k l • C k l -
              P.Aobj - v.X i ∈ ProperCone.psdCone (Fin (K + 2)) ∧
          v.τ i • P.b0 + ∑ m : Fin M, (v.y i).ofLp m • P.b m -
            ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), (v.H i).toMatrix k l • dVec k l -
              P.bobj - v.Y i = 0) ∧ (∀ i, ‖WithLp.toLp 2 (v.X i, v.Y i)‖ ≤ v.lam) := by rfl
/-- Objective value `(1 / N) ∑ i, s_i` of the extended `(DRO-PEP)` dual. -/
noncomputable def extDroPepDualObj {K M N : ℕ} (v : ExtDroPepDualVar K M N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, v.s i
@[simp, grind =] lemma extDroPepDualObj_apply {K M N : ℕ} (v : ExtDroPepDualVar K M N) :
    extDroPepDualObj v = (N : ℝ)⁻¹ * ∑ i, v.s i := by rfl
/-- Optimal value of the extended `(DRO-PEP)` dual (`main.tex:1427–1447`). -/
noncomputable def extDroPepDualVal {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) : ℝ :=
  sInf (extDroPepDualObj ''
    {v : ExtDroPepDualVar K M N | IsExtDroPepDualFeasible P C dVec ξHat ε v})
lemma extDroPepDualVal_def {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) :
    extDroPepDualVal P C dVec ξHat ε = sInf (extDroPepDualObj ''
      {v : ExtDroPepDualVar K M N | IsExtDroPepDualFeasible P C dVec ξHat ε v}) := by rfl
/-- Finite-dimensional primal feasibility for extended `(DRO-PEP-P)`. -/
def IsExtDroPepPrimalFeasible {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (ξ : Fin N → LiftedSpace K) : Prop :=
  (∀ i, ξ i ∈ extXiSet P C dVec) ∧ (N : ℝ)⁻¹ * ∑ i, ‖ξ i - ξHat i‖ ≤ ε
@[simp, grind =] lemma isExtDroPepPrimalFeasible_iff {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (ξ : Fin N → LiftedSpace K) :
    IsExtDroPepPrimalFeasible P C dVec ξHat ε ξ ↔
      (∀ i, ξ i ∈ extXiSet P C dVec) ∧ (N : ℝ)⁻¹ * ∑ i, ‖ξ i - ξHat i‖ ≤ ε := by rfl
/-- Primal objective `(1 / N) ∑ i, P.obj (ξ_i)` for extended `(DRO-PEP-P)`. -/
noncomputable def extDroPepPrimalObj {K M N : ℕ} (P : PepProgram K M)
    (ξ : Fin N → LiftedSpace K) : ℝ := (N : ℝ)⁻¹ * ∑ i, P.obj (ξ i)
@[simp, grind =] lemma extDroPepPrimalObj_apply {K M N : ℕ} (P : PepProgram K M)
    (ξ : Fin N → LiftedSpace K) : extDroPepPrimalObj P ξ = (N : ℝ)⁻¹ * ∑ i, P.obj (ξ i) := by rfl
/-- Optimal value of extended `(DRO-PEP-P)`. -/
noncomputable def extDroPepPrimalVal {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) : ℝ :=
  sSup (extDroPepPrimalObj P '' {ξ | IsExtDroPepPrimalFeasible P C dVec ξHat ε ξ})
lemma extDroPepPrimalVal_def {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) : extDroPepPrimalVal P C dVec ξHat ε =
      sSup (extDroPepPrimalObj P '' {ξ | IsExtDroPepPrimalFeasible P C dVec ξHat ε ξ}) := by rfl
/-- Optimality predicate for extended `(DRO-PEP-P)`. -/
def IsExtDroPepPrimalOptimal {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (ξ : Fin N → LiftedSpace K) : Prop :=
  IsExtDroPepPrimalFeasible P C dVec ξHat ε ξ ∧
    ∀ ξ', IsExtDroPepPrimalFeasible P C dVec ξHat ε ξ' →
      extDroPepPrimalObj P ξ' ≤ extDroPepPrimalObj P ξ

/-- **Fenchel Conjugate of `-P.obj`** (`main.tex:1480–1496`): the Fenchel conjugate of `-ℓ` on
`LiftedSpace K` equals `0` when `W + P.cObj = 0` and `⊤` when `W + P.cObj ≠ 0`. -/
theorem fenchelConj_neg_pepObj {K M : ℕ} (P : PepProgram K M) (W : LiftedSpace K) :
    (W + P.cObj = 0 →
      TauCeti.fenchelConjugate (innerₗ (LiftedSpace K))
        (fun ξ ↦ ((-P.obj ξ : ℝ) : EReal)) W = 0) ∧
    (W + P.cObj ≠ 0 →
      TauCeti.fenchelConjugate (innerₗ (LiftedSpace K))
        (fun ξ ↦ ((-P.obj ξ : ℝ) : EReal)) W = ⊤) := by
  have hint (ξ : LiftedSpace K) :
      ((innerₗ (LiftedSpace K) ξ W : ℝ) : EReal) - ((-P.obj ξ : ℝ) : EReal) =
        ((inner ℝ (W + P.cObj) ξ : ℝ) : EReal) := by
    rw [← EReal.coe_sub, innerₗ_apply_apply, real_inner_comm, PepProgram.obj_apply,
      sub_neg_eq_add, ← inner_add_left]
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [TauCeti.fenchelConjugate_apply]; simp_rw [hint, h0]; simp
  · rw [TauCeti.fenchelConjugate_apply]; simp_rw [hint]
    let s : EReal := ⨆ ξ : LiftedSpace K, ((inner ℝ (W + P.cObj) ξ : ℝ) : EReal)
    change s = ⊤
    have hnorm : 0 < ‖W + P.cObj‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
    have hM (r : ℝ) : (r : EReal) ≤ s := by
      refine le_trans ?_ (le_iSup (fun ξ : LiftedSpace K ↦ ((inner ℝ (W + P.cObj) ξ : ℝ) : EReal))
        ((r / ‖W + P.cObj‖ ^ 2) • (W + P.cObj)))
      rw [EReal.coe_le_coe_iff, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ r hnorm.ne']
    revert hM; refine EReal.rec ?_ ?_ ?_ s
    · intro hM; exact False.elim (by simpa using hM 0)
    · intro x hM; exact False.elim (by linarith [EReal.coe_le_coe_iff.mp (hM (x + 1))])
    · intro _; rfl

private lemma lifted_fst_sum {ι : Type*} {K : ℕ} (s : Finset ι) (f : ι → LiftedSpace K) :
    (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lifted_snd_sum {ι : Type*} {K : ℕ} (s : Finset ι) (f : ι → LiftedSpace K) :
    (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma adjoint_slack_fst_snd {K M : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (τ : ℝ) (y : EuclideanSpace ℝ (Fin M)) (H : SymmFrobenius (Fin (K + 1)))
    (W : LiftedSpace K) :
    (-P.lmi.adjoint y - (extHMat C dVec).adjoint H + τ • P.cInit - W).fst =
        τ • P.A0 + ∑ m : Fin M, y.ofLp m • P.A m -
          ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), H.toMatrix k l • C k l - W.fst ∧
      (-P.lmi.adjoint y - (extHMat C dVec).adjoint H + τ • P.cInit - W).snd =
        τ • P.b0 + ∑ m : Fin M, y.ofLp m • P.b m -
          ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), H.toMatrix k l • dVec k l - W.snd := by
  rw [PepProgram.lmi_adjoint_apply, neg_neg, extHMat_adjoint_apply]; refine ⟨?_, ?_⟩
  · simp only [WithLp.sub_fst, WithLp.add_fst, WithLp.smul_fst, PepProgram.cInit_fst,
      lifted_fst_sum, PepProgram.cLmi_fst, WithLp.toLp_fst]; abel
  · simp only [WithLp.sub_snd, WithLp.add_snd, WithLp.smul_snd, PepProgram.cInit_snd,
      lifted_snd_sum, PepProgram.cLmi_snd, WithLp.toLp_snd]; abel

/-- **Support-Function Strong Duality for `extXiSet`** (`main.tex:1499–1538`): under strict Slater
feasibility `genPepSlater P (extHMat C dVec)` and boundedness above of `⟪(U, V), ·⟫` on
`extXiSet P C dVec`, the support function `σ_Ξ(U, V)` equals its conic dual value and attains it. -/
theorem extXiSet_support_strong_duality {K M : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (U : SymmFrobenius (Fin (K + 2))) (V : EuclideanSpace ℝ (Fin (K + 1)))
    (hS : genPepSlater P (extHMat C dVec))
    (hbdd : BddAbove ((fun ξ ↦ inner ℝ (WithLp.toLp 2 (U, V)) ξ) '' extXiSet P C dVec)) :
    let dualFeas := {q : ℝ × EuclideanSpace ℝ (Fin M) × SymmFrobenius (Fin (K + 1)) |
      0 ≤ q.1 ∧ q.2.1 ∈ ProperCone.nonnegOrthant (Fin M) ∧
        q.2.2 ∈ ProperCone.psdCone (Fin (K + 1)) ∧
        q.1 • P.A0 + ∑ m : Fin M, q.2.1.ofLp m • P.A m -
          ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), q.2.2.toMatrix k l • C k l - U ∈
            ProperCone.psdCone (Fin (K + 2)) ∧
        q.1 • P.b0 + ∑ m : Fin M, q.2.1.ofLp m • P.b m -
          ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), q.2.2.toMatrix k l • dVec k l - V = 0}
    ∃ q ∈ dualFeas,
      -P.c0 * q.1 = sSup ((fun ξ ↦ inner ℝ (WithLp.toLp 2 (U, V)) ξ) '' extXiSet P C dVec) ∧
        sSup ((fun ξ ↦ inner ℝ (WithLp.toLp 2 (U, V)) ξ) '' extXiSet P C dVec) =
          sInf ((fun q ↦ -P.c0 * q.1) '' dualFeas) := by
  intro dualFeas
  let P' : PepProgram K M := { P with Aobj := U, bobj := V }
  have hXi : genPepXiSet P' (extHMat C dVec) = extXiSet P C dVec := by
    ext ξ; simp [extXiSet_def, mem_genPepXiSet_iff, PepProgram.mem_xiSet_iff, P',
      PepProgram.lmi_def, PepProgram.cInit_def]
  have hS' : genPepSlater P' (extHMat C dVec) := by
    simpa [genPepSlater_iff, P', PepProgram.lmi_def, PepProgram.cInit_def] using hS
  have hobj : P'.obj = fun ξ ↦ inner ℝ (WithLp.toLp 2 (U, V)) ξ := by rfl
  have hfeas_iff (q : ℝ × EuclideanSpace ℝ (Fin M) × SymmFrobenius (Fin (K + 1))) :
      genPepDualFeasible P' (extHMat C dVec) q.1 q.2.1 q.2.2 ↔ q ∈ dualFeas := by
    obtain ⟨hfst, hsnd⟩ := adjoint_slack_fst_snd P' C dVec q.1 q.2.1 q.2.2 P'.cObj
    simp only [genPepDualFeasible_iff, hfst, hsnd, P', PepProgram.cObj_fst, PepProgram.cObj_snd]
    rfl
  obtain ⟨τ, y, H, hq_feas, hq_val, hq_eq⟩ :=
    genPep_strong_duality_core P' (extHMat C dVec) hS' (by simpa [hXi, hobj] using hbdd)
  have hset : {q : ℝ × EuclideanSpace ℝ (Fin M) × SymmFrobenius (Fin (K + 1)) |
      genPepDualFeasible P' (extHMat C dVec) q.1 q.2.1 q.2.2} = dualFeas := by
    ext q; exact hfeas_iff q
  rw [hXi, hobj] at hq_val; rw [hXi, hobj, hset] at hq_eq
  exact ⟨(τ, y, H), (hfeas_iff (τ, y, H)).mp hq_feas, hq_val, hq_eq⟩

/-- **Explicit Quadratic PEP Slater Witness** (`main.tex:1535–1538`): for every horizon `K : ℕ` and
`0 ≤ μ < L`, there exist fixed-step gradient-descent column weights `W_X, W_P`, a smooth PEP
program `P : PepProgram K (K + 1)`, and a trajectory `(v0, g, X, P_mat, F)` on `ℝ^{K+2}` lying in
`quadSuppSet (K + 2) K μ L` such that `ξ₀ = (gramMatrix (stackCols v0 g), F)` certifies
`genPepSlater P (extHMat (quadPepC W_X W_P μ L) (quadPepD K))`. -/
theorem exists_quadPep_slater (K : ℕ) {μ L : ℝ} (hμ : 0 ≤ μ) (hμL : μ < L) :
    ∃ (W_X W_P : Matrix (Fin (K + 2)) (Fin (K + 1)) ℝ) (P : PepProgram K (K + 1))
      (v0 : EuclideanSpace ℝ (Fin (K + 2)))
      (g : Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 2)))
      (F : EuclideanSpace ℝ (Fin (K + 1))),
      (stackCols v0 g * W_X, stackCols v0 g * W_P, F) ∈ quadSuppSet (K + 2) K μ L ∧
        genPepSlater P (extHMat (quadPepC W_X W_P μ L) (quadPepD K)) := by
  have hL_pos : 0 < L := by linarith
  have hK3_pos : (0 : ℝ) < (K + 3 : ℝ) := by positivity
  let lam : Fin (K + 2) → ℝ := fun r ↦ μ + ((r.1 + 1 : ℝ) / (K + 3 : ℝ)) * (L - μ)
  have hlam_gt (r : Fin (K + 2)) : μ < lam r := by
    dsimp only [lam]; have : (0 : ℝ) < ((r.1 + 1 : ℝ) / (K + 3 : ℝ)) * (L - μ) :=
      mul_pos (div_pos (by positivity) hK3_pos) (sub_pos.mpr hμL)
    linarith
  have hlam_lt (r : Fin (K + 2)) : lam r < L := by
    dsimp only [lam]
    have hfrac : (r.1 + 1 : ℝ) / (K + 3 : ℝ) < 1 := by
      rw [div_lt_one hK3_pos]; exact_mod_cast Nat.lt_of_lt_of_le (Nat.add_lt_add_right r.isLt 1)
        (Nat.le_refl (K + 3))
    nlinarith
  have hlam_pos (r : Fin (K + 2)) : 0 < lam r := lt_of_le_of_lt hμ (hlam_gt r)
  let ρ : Fin (K + 2) → ℝ := fun r ↦ 1 - lam r / L
  have hρ_pos (r : Fin (K + 2)) : 0 < ρ r := by
    dsimp only [ρ]; rw [sub_pos, div_lt_one hL_pos]; exact hlam_lt r
  have hρ_inj : Function.Injective ρ := by
    intro r₁ r₂ hEq
    have h1 : lam r₁ = lam r₂ := by
      dsimp only [ρ] at hEq
      have hmul := congrArg (fun z ↦ L * (1 - z)) hEq
      change L * (1 - (1 - lam r₁ / L)) = L * (1 - (1 - lam r₂ / L)) at hmul
      rwa [sub_sub_cancel, sub_sub_cancel, mul_div_cancel₀ _ hL_pos.ne',
        mul_div_cancel₀ _ hL_pos.ne'] at hmul
    dsimp only [lam] at h1
    have h2 : (r₁.1 + 1 : ℝ) / (K + 3 : ℝ) = (r₂.1 + 1 : ℝ) / (K + 3 : ℝ) :=
      mul_right_cancel₀ (sub_pos.mpr hμL).ne' (by linarith)
    have h3 : (r₁.1 : ℝ) = (r₂.1 : ℝ) := by
      have hmul := congrArg (fun z ↦ z * (K + 3 : ℝ)) h2
      change (r₁.1 + 1 : ℝ) / (K + 3 : ℝ) * (K + 3 : ℝ) =
        (r₂.1 + 1 : ℝ) / (K + 3 : ℝ) * (K + 3 : ℝ) at hmul
      rw [div_mul_cancel₀ _ hK3_pos.ne', div_mul_cancel₀ _ hK3_pos.ne'] at hmul; linarith
    exact Fin.ext (Nat.cast_injective h3)
  let v0 : EuclideanSpace ℝ (Fin (K + 2)) := WithLp.toLp 2 (fun _ ↦ 1)
  let g : Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 2)) :=
    fun k ↦ WithLp.toLp 2 fun r ↦ lam r * ρ r ^ (k : ℕ)
  let W_X : Matrix (Fin (K + 2)) (Fin (K + 1)) ℝ :=
    Matrix.of fun j k ↦ Fin.cases 1 (fun i ↦ if (i : ℕ) < (k : ℕ) then -(1 / L) else 0) j
  let W_P : Matrix (Fin (K + 2)) (Fin (K + 1)) ℝ :=
    Matrix.of fun j k ↦ Fin.cases 0 (fun i ↦ if i = k then 1 else 0) j
  let S := stackCols v0 g; let X := S * W_X; let P_mat := S * W_P
  have hX_apply (r : Fin (K + 2)) (k : Fin (K + 1)) : X r k = ρ r ^ (k : ℕ) := by
    dsimp only [X, S]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [stackCols_apply_zero, stackCols_apply_succ, v0, g, W_X, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, mul_one]
    have hstep (i : Fin (K + 1)) :
        lam r * ρ r ^ (i : ℕ) * (if (i : ℕ) < (k : ℕ) then -(1 / L) else 0) =
          if (i : ℕ) < (k : ℕ) then -(ρ r ^ (i : ℕ) - ρ r ^ ((i : ℕ) + 1)) else 0 := by
      split_ifs
      · dsimp only [ρ]; rw [pow_succ]; field_simp [hL_pos.ne']; ring
      · ring
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦
      if n < (k : ℕ) then -(ρ r ^ n - ρ r ^ (n + 1)) else 0), ← Finset.sum_filter,
      show (Finset.range (K + 1)).filter (· < (k : ℕ)) = Finset.range (k : ℕ) by
        ext n; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_trans h k.isLt, h⟩⟩,
      Finset.sum_neg_distrib, Finset.sum_range_sub' (fun n ↦ ρ r ^ n) (k : ℕ)]
    simp
  have hP_apply (r : Fin (K + 2)) (k : Fin (K + 1)) : P_mat r k = lam r * ρ r ^ (k : ℕ) := by
    dsimp only [P_mat, S]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [stackCols_apply_zero, stackCols_apply_succ, v0, g, W_P]
  let F : EuclideanSpace ℝ (Fin (K + 1)) :=
    WithLp.toLp 2 fun k ↦ (1 / 2 : ℝ) * (X.col k ⬝ᵥ P_mat.col k)
  let Q : Matrix (Fin (K + 2)) (Fin (K + 2)) ℝ := Matrix.diagonal lam
  have hQX (k : Fin (K + 1)) : P_mat.col k = Q *ᵥ X.col k := by
    ext r; simp [Matrix.col, Q, hP_apply, hX_apply, Matrix.mulVec_diagonal]
  have hQ_mem : (X, P_mat, F) ∈ quadSuppSet (K + 2) K μ L := by
    rw [mem_quadSuppSet_iff_exists_symm_quad hμL.le]
    refine ⟨Q, Matrix.isSymm_diagonal lam, ?_, ?_, fun k ↦ ⟨hQX k, by rw [← hQX k]⟩⟩
    · have h1 : Q - μ • 1 = Matrix.diagonal (fun r ↦ lam r - μ) := by
        ext i j; by_cases hij : i = j <;> simp [Q, hij]
      rw [h1, Matrix.posSemidef_diagonal_iff]; intro r; exact (sub_pos.mpr (hlam_gt r)).le
    · have h2 : L • 1 - Q = Matrix.diagonal (fun r ↦ L - lam r) := by
        ext i j; by_cases hij : i = j <;> simp [Q, hij]
      rw [h2, Matrix.posSemidef_diagonal_iff]; intro r; exact (sub_pos.mpr (hlam_lt r)).le
  let V_mat := Matrix.vandermonde ρ
  have hV_det : V_mat.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hρ_inj
  let B : Matrix (Fin (K + 2)) (Fin (K + 2)) ℝ := Matrix.of fun i j ↦
    Fin.cases (if i = 0 then 1 else 0)
      (fun k ↦ if i = k.castSucc then L else if i = k.succ then -L else 0) j
  have hB_tri : B.BlockTriangular id := by
    intro i j hij; change (j : ℕ) < (i : ℕ) at hij; dsimp only [B, Matrix.of_apply]
    cases j using Fin.cases with
    | zero => have hi : i ≠ 0 := fun h ↦ by simp [h] at hij
              simp [hi]
    | succ k =>
      have h1 : i ≠ k.castSucc := fun h ↦ by subst h; exact Nat.lt_irrefl _ (Nat.lt_of_succ_lt hij)
      have h2 : i ≠ k.succ := fun h ↦ by simp [h] at hij
      simp [h1, h2]
  have hB_det : B.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hB_tri, Fin.prod_univ_succ]
    have h0 : B 0 0 = 1 := by simp [B]
    have hs (k : Fin (K + 1)) : B k.succ k.succ = -L := by
      have hne : k.succ ≠ k.castSucc := fun h ↦ by simp [Fin.ext_iff] at h
      simp [B, hne]
    simp_rw [h0, hs, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_ne_zero _ (neg_ne_zero.mpr hL_pos.ne')
  have hS_eq_VB : S = V_mat * B := by
    refine Matrix.ext fun r j ↦ ?_; rw [Matrix.mul_apply]
    cases j using Fin.cases with
    | zero => rw [Fin.sum_univ_succ]; simp [S, V_mat, B, v0, Matrix.vandermonde_apply]
    | succ k =>
      have hsum : ∑ i : Fin (K + 2), V_mat r i * B i k.succ =
          V_mat r k.castSucc * L + V_mat r k.succ * (-L) := by
        have hterm (i : Fin (K + 2)) : V_mat r i * B i k.succ =
            (if i = k.castSucc then V_mat r k.castSucc * L else 0) +
              (if i = k.succ then V_mat r k.succ * (-L) else 0) := by
          have hne : k.castSucc ≠ k.succ := fun h ↦ by simp [Fin.ext_iff] at h
          by_cases h1 : i = k.castSucc
          · subst h1; simp [B, hne]
          · by_cases h2 : i = k.succ
            · subst h2; simp [B, h1]
            · simp [B, h1, h2]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp only [S]; rw [hsum, stackCols_apply_succ]
      simp only [g, V_mat, Matrix.vandermonde_apply, Fin.val_castSucc, Fin.val_succ, pow_succ]
      dsimp only [ρ]; field_simp [hL_pos.ne']; ring
  have hG_posDef : (gramMatrix S).toMatrix.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(gramMatrix S).isHermitian_toMatrix, fun x hx ↦ ?_⟩
    have hSx_ne : S *ᵥ x ≠ 0 := by
      intro h0
      have hS_det : S.det ≠ 0 := by rw [hS_eq_VB, Matrix.det_mul]; exact mul_ne_zero hV_det hB_det
      exact hx (Matrix.eq_zero_of_mulVec_eq_zero hS_det h0)
    obtain ⟨r, hr⟩ : ∃ r, (S *ᵥ x) r ≠ 0 := Function.ne_iff.mp hSx_ne
    have hquad : star x ⬝ᵥ ((gramMatrix S).toMatrix *ᵥ x) = ∑ i : Fin (K + 2), (S *ᵥ x) i ^ 2 := by
      rw [toMatrix_gramMatrix, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial,
        Matrix.vecMul_transpose, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad]
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨r, Finset.mem_univ r, sq_pos_of_ne_zero hr⟩
  have hH_posDef : ((P_mat - μ • X)ᵀ * (L • X - P_mat)).PosDef := by
    have hsym_X : Xᵀ * P_mat = P_matᵀ * X := (mem_quadSuppSet_iff.mp hQ_mem).1
    have hHerm : ((P_mat - μ • X)ᵀ * (L • X - P_mat)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, hsym_X]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun w hw ↦ ?_⟩
    have hXw_ne : X *ᵥ w ≠ 0 := by
      intro h0; let w' : Fin (K + 2) → ℝ := Fin.snoc w 0
      have hVw : V_mat *ᵥ w' = 0 := by
        ext r; rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
        have hlast : V_mat r (Fin.last (K + 1)) * w' (Fin.last (K + 1)) = 0 := by
          simp [w', Fin.snoc_last]
        have hinit : ∑ k : Fin (K + 1), V_mat r k.castSucc * w' k.castSucc = (X *ᵥ w) r := by
          simp [w', Fin.snoc_castSucc, V_mat, Matrix.vandermonde_apply, hX_apply,
            Matrix.mulVec, dotProduct]
        rw [hlast, add_zero, hinit, h0, Pi.zero_apply]
      have hw'0 := Matrix.eq_zero_of_mulVec_eq_zero hV_det hVw
      exact hw (funext fun k : Fin (K + 1) ↦ by
        simpa [w', Fin.snoc_castSucc] using congrFun hw'0 k.castSucc)
    obtain ⟨r₀, hr₀⟩ : ∃ r, (X *ᵥ w) r ≠ 0 := Function.ne_iff.mp hXw_ne
    have hquad : star w ⬝ᵥ (((P_mat - μ • X)ᵀ * (L • X - P_mat)) *ᵥ w) =
        ∑ r : Fin (K + 2), (lam r - μ) * (L - lam r) * (X *ᵥ w) r ^ 2 := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial,
        Matrix.vecMul_transpose, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : ((P_mat - μ • X) *ᵥ w) r = (lam r - μ) * (X *ᵥ w) r := by
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          hP_apply, hX_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 : ((L • X - P_mat) *ᵥ w) r = (L - lam r) * (X *ᵥ w) r := by
        simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          hP_apply, hX_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, h2]; ring
    rw [hquad]
    exact Finset.sum_pos'
      (fun r _ ↦ mul_nonneg (mul_nonneg (sub_pos.mpr (hlam_gt r)).le (sub_pos.mpr (hlam_lt r)).le)
        (sq_nonneg _))
      ⟨r₀, Finset.mem_univ r₀, mul_pos (mul_pos (sub_pos.mpr (hlam_gt r₀))
        (sub_pos.mpr (hlam_lt r₀))) (sq_pos_of_ne_zero hr₀)⟩
  let P : PepProgram K (K + 1) :=
    { Aobj := 0, bobj := 0, A0 := SymmFrobenius.symmSingle 0 0, b0 := 0, c0 := -((K + 3 : ℝ))
      A := fun m ↦ (1 / (2 * L)) • SymmFrobenius.symmSingle m.succ m.succ
      b := fun m ↦ WithLp.toLp 2 fun k ↦ if k = m then -1 else 0 }
  let ξ₀ : LiftedSpace K := WithLp.toLp 2 (gramMatrix S, F)
  refine ⟨W_X, W_P, P, v0, g, F, hQ_mem, genPepSlater_iff.mpr ⟨ξ₀, hG_posDef, ?_, ?_, ?_⟩⟩
  · intro m; rw [PepProgram.lmi_apply, liftedSpace_inner_eq]
    have hA : inner ℝ (P.cLmi m).fst ξ₀.fst =
        (1 / (2 * L)) * ∑ r : Fin (K + 2), (lam r * ρ r ^ (m : ℕ)) ^ 2 := by
      dsimp only [P, ξ₀, S, PepProgram.cLmi_fst, WithLp.toLp_fst]
      rw [inner_smul_left, RCLike.conj_to_real, SymmFrobenius.inner_symmSingle_self_left,
        toMatrix_gramMatrix_stackCols_succ_succ, real_inner_self_eq_norm_sq,
        EuclideanSpace.norm_sq_eq]
      simp only [g, Real.norm_eq_abs, sq_abs]
    have hb : inner ℝ (P.cLmi m).snd ξ₀.snd = -F.ofLp m := by
      simp only [P, ξ₀, PepProgram.cLmi_snd, WithLp.toLp_snd, PiLp.inner_apply,
        RCLike.inner_apply, RCLike.conj_to_real]
      rw [Finset.sum_eq_single m]; · simp
      · intro k _ hkm; simp [hkm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have hFm : F.ofLp m = (1 / 2 : ℝ) * ∑ r : Fin (K + 2), lam r * (ρ r ^ (m : ℕ)) ^ 2 := by
      simp only [F, Matrix.col, Matrix.transpose_apply, dotProduct, hX_apply, hP_apply]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hA, hb, hFm]
    have hdiff : -((1 / (2 * L)) * ∑ r : Fin (K + 2), (lam r * ρ r ^ (m : ℕ)) ^ 2 +
        -((1 / 2 : ℝ) * ∑ r : Fin (K + 2), lam r * (ρ r ^ (m : ℕ)) ^ 2)) =
        ∑ r : Fin (K + 2), (1 / (2 * L)) * lam r * (L - lam r) * (ρ r ^ (m : ℕ)) ^ 2 := by
      rw [neg_add, neg_neg, add_comm, ← sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      field_simp [hL_pos.ne']
    rw [hdiff]
    exact Finset.sum_pos (fun r _ ↦ mul_pos (mul_pos (mul_pos (by positivity) (hlam_pos r))
      (sub_pos.mpr (hlam_lt r))) (sq_pos_of_pos (pow_pos (hρ_pos r) _))) Finset.univ_nonempty
  · rw [liftedSpace_inner_eq]
    dsimp only [P, ξ₀, S, PepProgram.cInit_fst, PepProgram.cInit_snd, WithLp.toLp_fst,
      WithLp.toLp_snd]
    rw [SymmFrobenius.inner_symmSingle_self_left, inner_zero_left, add_zero,
      toMatrix_gramMatrix_stackCols_zero_zero, EuclideanSpace.norm_sq_eq]
    simp only [v0, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; linarith
  · dsimp only [ξ₀]
    rw [toMatrix_extHMat_quadPep_eq S W_X W_P F μ L (mem_quadSuppSet_iff.mp hQ_mem).1]
    exact hH_posDef

private def toExtGenDroDualTuple {K M N : ℕ} (v : ExtDroPepDualVar K M N) :
    GenDroDualTuple K M N (K + 1) := ⟨v.s, v.τ, v.X, v.Y, v.y, v.H, v.lam⟩

private def ofExtGenDroDualTuple {K M N : ℕ} (v : GenDroDualTuple K M N (K + 1)) :
    ExtDroPepDualVar K M N := ⟨v.s, v.τ, v.X, v.Y, v.y, v.H, v.lam⟩

private lemma genDroDualFeasible_ext_iff {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (v : GenDroDualTuple K M N (K + 1)) :
    genDroDualFeasible P (extHMat C dVec) ξHat ε v ↔
      IsExtDroPepDualFeasible P C dVec ξHat ε (ofExtGenDroDualTuple v) := by
  have hslack (i : Fin N) :
      ((-P.lmi.adjoint (v.y i) - (extHMat C dVec).adjoint (v.H i) -
          WithLp.toLp 2 (v.X i, v.Y i) + v.τ i • P.cInit - P.cObj).fst ∈
            ProperCone.psdCone (Fin (K + 2)) ∧
        (-P.lmi.adjoint (v.y i) - (extHMat C dVec).adjoint (v.H i) -
          WithLp.toLp 2 (v.X i, v.Y i) + v.τ i • P.cInit - P.cObj).snd = 0) ↔
      (v.τ i • P.A0 + ∑ m : Fin M, (v.y i).ofLp m • P.A m -
          ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), (v.H i).toMatrix k l • C k l -
            P.Aobj - v.X i ∈ ProperCone.psdCone (Fin (K + 2)) ∧
        v.τ i • P.b0 + ∑ m : Fin M, (v.y i).ofLp m • P.b m -
          ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), (v.H i).toMatrix k l • dVec k l -
            P.bobj - v.Y i = 0) := by
    have hrew : -P.lmi.adjoint (v.y i) - (extHMat C dVec).adjoint (v.H i) -
        WithLp.toLp 2 (v.X i, v.Y i) + v.τ i • P.cInit - P.cObj =
        -P.lmi.adjoint (v.y i) - (extHMat C dVec).adjoint (v.H i) +
          v.τ i • P.cInit - (P.cObj + WithLp.toLp 2 (v.X i, v.Y i)) := by abel
    obtain ⟨hfst, hsnd⟩ := adjoint_slack_fst_snd P C dVec (v.τ i) (v.y i) (v.H i)
      (P.cObj + WithLp.toLp 2 (v.X i, v.Y i))
    rw [hrew, hfst, hsnd]
    simp only [WithLp.add_fst, WithLp.add_snd, PepProgram.cObj_fst, PepProgram.cObj_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, sub_add_eq_sub_sub]
  simp only [genDroDualFeasible_iff, isExtDroPepDualFeasible_iff, ofExtGenDroDualTuple, hslack]

/-- **Extended `(DRO-PEP)` Strong Duality Lemma** (`main.tex:1412–1448`): for `0 < N`, `0 ≤ ε`, and
any empirical samples `ξHat : Fin N → LiftedSpace K` in `extXiSet P C dVec`, the finite-dimensional
primal value `extDroPepPrimalVal`, the 1-Wasserstein worst-case expected loss `droRisk`, and the
extended conic dual value `extDroPepDualVal` all coincide, and the primal supremum is attained. -/
theorem extDroPep_strong_duality {K M N : ℕ} (P : PepProgram K M)
    (C : Fin (K + 1) → Fin (K + 1) → SymmFrobenius (Fin (K + 2)))
    (dVec : Fin (K + 1) → Fin (K + 1) → EuclideanSpace ℝ (Fin (K + 1)))
    {ξHat : Fin N → LiftedSpace K} {ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hξ : ∀ i, ξHat i ∈ extXiSet P C dVec) :
    extDroPepPrimalVal P C dVec ξHat ε =
        droRisk (extXiSet P C dVec) (liftedEmpMeasure ξHat) ε P.obj ∧
      droRisk (extXiSet P C dVec) (liftedEmpMeasure ξHat) ε P.obj =
        extDroPepDualVal P C dVec ξHat ε ∧
      ∃ ξStar, IsExtDroPepPrimalOptimal P C dVec ξHat ε ξStar := by
  have hξ' : ∀ i, ξHat i ∈ genPepXiSet P (extHMat C dVec) :=
    fun i ↦ extXiSet_def P C dVec ▸ hξ i
  have hP_iff (ξ : Fin N → LiftedSpace K) :
      IsExtDroPepPrimalFeasible P C dVec ξHat ε ξ ↔
        genDroPrimalFeasible P (extHMat C dVec) ξHat ε ξ := by
    simp [isExtDroPepPrimalFeasible_iff, genDroPrimalFeasible_iff, extXiSet_def]
  obtain ⟨hEq, ξStar, hξStar⟩ := genDro_strong_duality_core P (extHMat C dVec) hN hε hξ'
  have hP_le := genDro_primalVal_le_droRisk P (extHMat C dVec) hN hε hξ'
  obtain ⟨v₁, hv₁⟩ := exists_genDroDualFeasible P (extHMat C dVec) ξHat ε
  have hR_le : droRisk (genPepXiSet P (extHMat C dVec)) (liftedEmpMeasure ξHat) ε P.obj ≤
      sInf (genDroDualObj ''
        {v : GenDroDualTuple K M N (K + 1) |
          genDroDualFeasible P (extHMat C dVec) ξHat ε v}) :=
    le_csInf ⟨genDroDualObj v₁, v₁, hv₁, rfl⟩ fun _ ⟨v, hv, hEq'⟩ ↦
      hEq' ▸ genDro_droRisk_le_of_feasible P (extHMat C dVec) hN hε hξ' hv
  have hPrimal_eq : extDroPepPrimalVal P C dVec ξHat ε =
      sSup (genDroPrimalObj P ''
        {ξ | genDroPrimalFeasible P (extHMat C dVec) ξHat ε ξ}) := by
    rw [extDroPepPrimalVal_def]; congr 1; ext r; constructor
    · rintro ⟨ξ, h, rfl⟩; exact ⟨ξ, (hP_iff ξ).mp h, by simp⟩
    · rintro ⟨ξ, h, rfl⟩; exact ⟨ξ, (hP_iff ξ).mpr h, by simp⟩
  have hDual_eq : extDroPepDualVal P C dVec ξHat ε =
      sInf (genDroDualObj ''
        {v : GenDroDualTuple K M N (K + 1) |
          genDroDualFeasible P (extHMat C dVec) ξHat ε v}) := by
    rw [extDroPepDualVal_def]; congr 1; ext r; constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨toExtGenDroDualTuple v, (genDroDualFeasible_ext_iff P C dVec ξHat ε _).mpr hv,
        by simp [toExtGenDroDualTuple]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨ofExtGenDroDualTuple v, (genDroDualFeasible_ext_iff P C dVec ξHat ε v).mp hv,
        by simp [ofExtGenDroDualTuple]⟩
  rw [extXiSet_def]
  rw [genDroPrimalOptimal_iff] at hξStar
  refine ⟨by linarith, by linarith, ξStar, (hP_iff ξStar).mpr hξStar.1, fun ξ' hξ' ↦ ?_⟩
  simpa using hξStar.2 ξ' ((hP_iff ξ').mp hξ')

/-- **Quadratic Function Class `(DRO-PEP)` Strong Duality Specialization**
(`main.tex:1399, 1412–1448`): for `0 < N`, `0 ≤ ε`, column-weight matrices `W_X, W_P`,
factor matrices `S i`, and function-value vectors `F i` such that
`(S i * W_X, S i * W_P, F i) ∈ quadSuppSet d K μ L` and
`WithLp.toLp 2 (gramMatrix (S i), F i) ∈ P.xiSet` for all `i`, every empirical sample
`ξHat i := WithLp.toLp 2 (gramMatrix (S i), F i)` lies in
`extXiSet P (quadPepC W_X W_P μ L) (quadPepD K)` and extended `(DRO-PEP)` strong duality
and primal attainment hold. -/
theorem quadDroPep_strong_duality {d K M N : ℕ} (P : PepProgram K M)
    (W_X W_P : Matrix (Fin (K + 2)) (Fin (K + 1)) ℝ)
    (S : Fin N → Matrix (Fin d) (Fin (K + 2)) ℝ)
    (F : Fin N → EuclideanSpace ℝ (Fin (K + 1)))
    {μ L ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hquad : ∀ i, (S i * W_X, S i * W_P, F i) ∈ quadSuppSet d K μ L)
    (hxi : ∀ i, WithLp.toLp 2 (gramMatrix (S i), F i) ∈ P.xiSet) :
    let C := quadPepC W_X W_P μ L
    let dVec := quadPepD K
    let ξHat : Fin N → LiftedSpace K := fun i ↦ WithLp.toLp 2 (gramMatrix (S i), F i)
    (∀ i, ξHat i ∈ extXiSet P C dVec) ∧
      extDroPepPrimalVal P C dVec ξHat ε =
          droRisk (extXiSet P C dVec) (liftedEmpMeasure ξHat) ε P.obj ∧
        droRisk (extXiSet P C dVec) (liftedEmpMeasure ξHat) ε P.obj =
          extDroPepDualVal P C dVec ξHat ε ∧
        ∃ ξStar, IsExtDroPepPrimalOptimal P C dVec ξHat ε ξStar := by
  intro C dVec ξHat
  have hξ_ext : ∀ i, ξHat i ∈ extXiSet P C dVec := fun i ↦ by
    obtain ⟨hsym, hpsd, _⟩ := mem_quadSuppSet_iff.mp (hquad i)
    refine mem_extXiSet_iff.mpr ⟨hxi i, ProperCone.mem_psdCone_iff.mpr ?_⟩
    rw [toMatrix_extHMat_quadPep_eq (S i) W_X W_P (F i) μ L hsym]
    exact hpsd
  exact ⟨hξ_ext, extDroPep_strong_duality P C dVec hN hε hξ_ext⟩

end Papers.arxiv_2605_06585
