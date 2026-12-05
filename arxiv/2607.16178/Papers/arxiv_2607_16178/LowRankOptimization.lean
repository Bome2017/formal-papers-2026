module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Samberg, YoonHaeng Hur, Yuehaw
   Khoo, Nir Sharon, "Cluster-Aware Matching via Laplacian Optimal Transport", arXiv:2607.16178
   (v1), https://arxiv.org/abs/2607.16178. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanProjection.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_16178.LowRank
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Optimization Scheme for Low-Rank Laplacian Optimal Transport

Formalizes Appendix A (`\ref{sec:lr_LapOT_optimization}`, `main.tex` L752–877) of Samberg, Hur,
Khoo, and Sharon, `arXiv:2607.16178v1`, under standard Lean axioms.

## Main declarations

- **Generalized KL divergence**: `genKLVec` (bridged directly to
  `Optimization.BregmanProjection.vecKL`), `genKLMat`, `genKLTriple`, `genKLVec_nonneg`,
  `genKLVec_eq_zero_iff`, `genKLMat_nonneg`, `genKLMat_eq_zero_iff`, `genKLTriple_nonneg`,
  `genKLTriple_eq_zero_iff`, `genKLMat_eq_relEntropy_sub_add`, `genKLMat_eq_relEntropy`.
- **Exact gradients (`main.tex` L766–775)**: `lrLapOTGradM`, `lrLapOTGradU`, `lrLapOTGradV`,
  `lrLapOTGradG`, `lrLapOTGradTriple`, `hasDerivAt_lrLapOTObjective`,
  `hasDerivAt_lrLapOTObjective_U`, `hasDerivAt_lrLapOTObjective_V`,
  `hasDerivAt_lrLapOTObjective_g`.
- **Mirror-descent KL equivalence (`\eqref{eq:mirror_descent_update}`,
  `\eqref{eq:mirror_descent_update_simplified}`)**: `tripleInner`, `expScaledTriple`,
  `mirrorDescentObjective`, `mirrorDescentObjective_eq_genKLTriple_add`,
  `isMinOn_mirrorDescentObjective_iff`.
- **Dykstra KL projections and Algorithm 3 (`alg:dykstra`, `alg:lot_quad`)**: `dykstraProjC1`,
  `dykstraProjC1_mem`, `isMinOn_dykstraProjC1`, `dykstraProjC1_mem_and_isMinOn`,
  `eq_dykstraProjC1_of_isMinOn`, `dykstraProjC2`, `dykstraProjC2_mem`, `isMinOn_dykstraProjC2`,
  `eq_dykstraProjC2_of_isMinOn`, `dykstraStateStep`, `dykstraIter`, `dykstraUntil`,
  `tripleInfNorm`, `adaptiveStepSize`, `lowRankLapOTStep`, `lowRankLapOTIter`,
  `lowRankLapOTUntilIter`, `isPosTriple_dykstraIter`, `isPosTriple_lowRankLapOTIter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16178

open Matrix PaperLib
open scoped Matrix.Norms.Frobenius RealInnerProductSpace NNReal

/-- Product space of low-rank factor triples `(U, V, g)` with `r` components. -/
abbrev LRTriple (ι κ : Type*) (r : ℕ) :=
  Matrix ι (Fin r) ℝ × Matrix κ (Fin r) ℝ × (Fin r → ℝ)

/-! ### 1. Generalized Kullback-Leibler Divergence -/

private lemma scalarKL_eq_of_pos_right {u v : ℝ} (hv : 0 < v) :
    InformationTheory.scalarBregmanDivReal InformationTheory.klGen u v =
      u * Real.log (u / v) - u + v := by
  rw [InformationTheory.scalarBregmanDivReal_of_pos _ u hv,
    InformationTheory.deriv_klGen_of_pos hv, InformationTheory.klGen_def,
    InformationTheory.klGen_def]
  by_cases hu : u = 0
  · simp [hu]; ring
  · rw [Real.log_div hu hv.ne']; ring

/-- Generalized KL divergence $\sum_k (p_k \log(p_k / q_k) - p_k + q_k)$ on finite vectors,
defined directly via canonical `Optimization.BregmanProjection.vecKL`. -/
noncomputable def genKLVec {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  Optimization.BregmanProjection.vecKL p q

theorem genKLVec_def {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    genKLVec p q = Optimization.BregmanProjection.vecKL p q := by rfl

theorem genKLVec_eq_sum_scalarKL {ι : Type*} [Fintype ι] (p q : ι → ℝ) :
    genKLVec p q =
      ∑ k, InformationTheory.scalarBregmanDivReal InformationTheory.klGen (p k) (q k) := by
  rw [genKLVec_def, Optimization.BregmanProjection.vecKL_def]

theorem genKLVec_eq_sum_log_sub_add {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 < q k) :
    genKLVec p q = ∑ k, (p k * Real.log (p k / q k) - p k + q k) :=
  Optimization.BregmanProjection.vecKL_eq_sum_log_sub_add hp hq

/-- Generalized KL divergence $\sum_{i, j} (P_{ij} \log(P_{ij} / Q_{ij}) - P_{ij} + Q_{ij})$ on
matrices, built directly from row-wise `Optimization.BregmanProjection.vecKL`. -/
noncomputable def genKLMat {ι κ : Type*} [Fintype ι] [Fintype κ] (P Q : Matrix ι κ ℝ) : ℝ :=
  ∑ i, Optimization.BregmanProjection.vecKL (P i) (Q i)

theorem genKLMat_def {ι κ : Type*} [Fintype ι] [Fintype κ] (P Q : Matrix ι κ ℝ) :
    genKLMat P Q = ∑ i, Optimization.BregmanProjection.vecKL (P i) (Q i) := by rfl

theorem genKLMat_eq_sum_scalarKL {ι κ : Type*} [Fintype ι] [Fintype κ] (P Q : Matrix ι κ ℝ) :
    genKLMat P Q =
      ∑ i, ∑ j,
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen (P i j) (Q i j) := by
  simp only [genKLMat_def, Optimization.BregmanProjection.vecKL_def]

/-- Generalized KL divergence on low-rank factor triples `(U, V, g)`. -/
noncomputable def genKLTriple {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (x y : LRTriple ι κ r) : ℝ :=
  genKLMat x.1 y.1 + genKLMat x.2.1 y.2.1 + genKLVec x.2.2 y.2.2

theorem genKLTriple_def {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ} (x y : LRTriple ι κ r) :
    genKLTriple x y = genKLMat x.1 y.1 + genKLMat x.2.1 y.2.1 + genKLVec x.2.2 y.2.2 := by rfl

theorem genKLVec_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 < q k) : 0 ≤ genKLVec p q :=
  Optimization.BregmanProjection.vecKL_nonneg hp hq

theorem genKLVec_eq_zero_iff {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 < q k) : genKLVec p q = 0 ↔ p = q :=
  Optimization.BregmanProjection.vecKL_eq_zero_iff hp hq

theorem genKLMat_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {P Q : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 < Q i j) : 0 ≤ genKLMat P Q :=
  Finset.sum_nonneg fun i _ ↦ genKLVec_nonneg (hP i) (hQ i)

theorem genKLMat_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {P Q : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 < Q i j) : genKLMat P Q = 0 ↔ P = Q := by
  change (∑ i, genKLVec (P i) (Q i) = 0) ↔ P = Q
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ genKLVec_nonneg (hP i) (hQ i)]
  simpa [Matrix.ext_iff, funext_iff] using forall_congr' fun i ↦ genKLVec_eq_zero_iff (hP i) (hQ i)

theorem genKLTriple_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ} {x y : LRTriple ι κ r}
    (hx1 : ∀ i k, 0 ≤ x.1 i k) (hx2 : ∀ j k, 0 ≤ x.2.1 j k) (hx3 : ∀ k, 0 ≤ x.2.2 k)
    (hy1 : ∀ i k, 0 < y.1 i k) (hy2 : ∀ j k, 0 < y.2.1 j k) (hy3 : ∀ k, 0 < y.2.2 k) :
    0 ≤ genKLTriple x y :=
  add_nonneg (add_nonneg (genKLMat_nonneg hx1 hy1) (genKLMat_nonneg hx2 hy2))
    (genKLVec_nonneg hx3 hy3)

theorem genKLTriple_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {x y : LRTriple ι κ r}
    (hx1 : ∀ i k, 0 ≤ x.1 i k) (hx2 : ∀ j k, 0 ≤ x.2.1 j k) (hx3 : ∀ k, 0 ≤ x.2.2 k)
    (hy1 : ∀ i k, 0 < y.1 i k) (hy2 : ∀ j k, 0 < y.2.1 j k) (hy3 : ∀ k, 0 < y.2.2 k) :
    genKLTriple x y = 0 ↔ x = y := by
  have h1 := genKLMat_nonneg hx1 hy1; have h2 := genKLMat_nonneg hx2 hy2
  have h3 := genKLVec_nonneg hx3 hy3; rw [genKLTriple_def]
  refine ⟨fun h0 ↦ Prod.ext ((genKLMat_eq_zero_iff hx1 hy1).mp (by linarith))
    (Prod.ext ((genKLMat_eq_zero_iff hx2 hy2).mp (by linarith))
      ((genKLVec_eq_zero_iff hx3 hy3).mp (by linarith))), fun hxy ↦ ?_⟩
  subst hxy; rw [(genKLMat_eq_zero_iff hx1 hy1).mpr rfl, (genKLMat_eq_zero_iff hx2 hy2).mpr rfl,
    (genKLVec_eq_zero_iff hx3 hy3).mpr rfl]; norm_num

/-- Decomposition of `genKLMat P Q` via `Matrix.relEntropy P Q` and total entry sums. -/
theorem genKLMat_eq_relEntropy_sub_add {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι κ ℝ) {Q : Matrix ι κ ℝ} (hQ : ∀ i j, 0 < Q i j) :
    genKLMat P Q = P.relEntropy Q - (∑ i, ∑ j, P i j) + ∑ i, ∑ j, Q i j := by
  rw [genKLMat_eq_sum_scalarKL, Matrix.relEntropy_def]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [scalarKL_eq_of_pos_right (hQ i j)]
  by_cases hPij : P i j = 0
  · simp [hPij]
  · rw [Real.log_div hPij (hQ i j).ne']; ring

/-- Equal-mass bridge from `genKLMat` to `Matrix.relEntropy`. -/
theorem genKLMat_eq_relEntropy {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P Q : Matrix ι κ ℝ} (hQ : ∀ i j, 0 < Q i j)
    (hmass : ∑ i, ∑ j, P i j = ∑ i, ∑ j, Q i j) : genKLMat P Q = P.relEntropy Q := by
  rw [genKLMat_eq_relEntropy_sub_add P hQ, hmass, sub_add_cancel]

/-! ### 2. Exact Gradients of `lrLapOTObjective` -/

/-- Auxiliary matrix $M = 2 \lambda_x L_X P + 2 \lambda_y P L_Y + C$ (`main.tex` L774). -/
noncomputable def lrLapOTGradM {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) : Matrix ι κ ℝ :=
  (2 * lamX) • (L_X * lrFactoredMatrix U V g) + (2 * lamY) • (lrFactoredMatrix U V g * L_Y) + C

theorem lrLapOTGradM_def {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) :
    lrLapOTGradM lamX lamY C L_X L_Y U V g =
      (2 * lamX) • (L_X * lrFactoredMatrix U V g) +
        (2 * lamY) • (lrFactoredMatrix U V g * L_Y) + C := by rfl

/-- Partial gradient $\nabla_U f = M V \mathrm{diag}(1_r / g) + \lambda \log(U)$ (`main.tex`
L768). -/
noncomputable def lrLapOTGradU {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) : Matrix ι (Fin r) ℝ :=
  lrLapOTGradM lamX lamY C L_X L_Y U V g * V * Matrix.diagonal (fun k ↦ (g k)⁻¹) +
    lam • U.map Real.log

theorem lrLapOTGradU_def {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) :
    lrLapOTGradU lamX lamY lam C L_X L_Y U V g =
      lrLapOTGradM lamX lamY C L_X L_Y U V g * V * Matrix.diagonal (fun k ↦ (g k)⁻¹) +
        lam • U.map Real.log := by rfl

/-- Partial gradient $\nabla_V f = M^\top U \mathrm{diag}(1_r / g) + \lambda \log(V)$ (`main.tex`
L769). -/
noncomputable def lrLapOTGradV {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) : Matrix κ (Fin r) ℝ :=
  (lrLapOTGradM lamX lamY C L_X L_Y U V g)ᵀ * U * Matrix.diagonal (fun k ↦ (g k)⁻¹) +
    lam • V.map Real.log

theorem lrLapOTGradV_def {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) :
    lrLapOTGradV lamX lamY lam C L_X L_Y U V g =
      (lrLapOTGradM lamX lamY C L_X L_Y U V g)ᵀ * U * Matrix.diagonal (fun k ↦ (g k)⁻¹) +
        lam • V.map Real.log := by rfl

/-- Partial gradient $\nabla_g f = -\mathrm{diag}(U^\top M V) / g^2 + \lambda \log(g)$ (`main.tex`
L770). -/
noncomputable def lrLapOTGradG {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) : Fin r → ℝ :=
  fun k ↦ -(Uᵀ * lrLapOTGradM lamX lamY C L_X L_Y U V g * V).diag k / (g k) ^ 2 +
    lam * Real.log (g k)

theorem lrLapOTGradG_def {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (U : Matrix ι (Fin r) ℝ) (V : Matrix κ (Fin r) ℝ) (g : Fin r → ℝ) :
    lrLapOTGradG lamX lamY lam C L_X L_Y U V g = fun k ↦
      -(Uᵀ * lrLapOTGradM lamX lamY C L_X L_Y U V g * V).diag k / (g k) ^ 2 +
        lam * Real.log (g k) := by rfl

/-- Combined gradient triple $\nabla f(U, V, g) = (\nabla_U f, \nabla_V f, \nabla_g f)$. -/
noncomputable def lrLapOTGradTriple {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (x : LRTriple ι κ r) : LRTriple ι κ r :=
  (lrLapOTGradU lamX lamY lam C L_X L_Y x.1 x.2.1 x.2.2,
    lrLapOTGradV lamX lamY lam C L_X L_Y x.1 x.2.1 x.2.2,
    lrLapOTGradG lamX lamY lam C L_X L_Y x.1 x.2.1 x.2.2)

private lemma hasDerivAt_rowLaplacianQuad_comp {ι κ : Type*} [Fintype ι] [Fintype κ]
    {L_X : Matrix ι ι ℝ} (hLX : L_X.IsSymm) {P : ℝ → Matrix ι κ ℝ} {ΔP : Matrix ι κ ℝ}
    (hP : ∀ i j, HasDerivAt (fun t ↦ P t i j) (ΔP i j) 0) :
    HasDerivAt (fun t ↦ rowLaplacianQuad L_X (P t)) (2 * ⟪L_X * P 0, ΔP⟫) 0 := by
  simp_rw [rowLaplacianQuad_def, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply]
  refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hP i j).fun_mul
    (HasDerivAt.fun_sum fun i' _ ↦ (hP i' j).const_mul (L_X i i'))).congr_deriv ?_
  simp only [Finset.sum_add_distrib]
  have hsym : ∑ i, ∑ j, P 0 i j * ∑ i', L_X i i' * ΔP i' j =
      ∑ i', ∑ j, (∑ i, L_X i' i * P 0 i j) * ΔP i' j := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι)),
      Finset.sum_comm (s := (Finset.univ : Finset ι))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ by
      rw [hLX.apply i i']; ring
  have hcomm : ∑ i, ∑ j, ΔP i j * ∑ i', L_X i i' * P 0 i' j =
      ∑ i, ∑ j, (∑ i', L_X i i' * P 0 i' j) * ΔP i j :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith

private lemma hasDerivAt_lapOTQuadObjective_comp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lamX lamY : ℝ) (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.IsSymm) (hLY : L_Y.IsSymm) {P : ℝ → Matrix ι κ ℝ} {ΔP : Matrix ι κ ℝ}
    (hP : ∀ i j, HasDerivAt (fun t ↦ P t i j) (ΔP i j) 0) :
    HasDerivAt (fun t ↦ lapOTQuadObjective lamX lamY C L_X L_Y (P t))
      ⟪(2 * lamX) • (L_X * P 0) + (2 * lamY) • (P 0 * L_Y) + C, ΔP⟫ 0 := by
  simp_rw [lapOTQuadObjective_def]
  have hlin : HasDerivAt (fun t ↦ ⟪P t, C⟫) ⟪C, ΔP⟫ 0 := by
    simp_rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hP i j).mul_const (C i j)).congr_deriv
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  have hrow := hasDerivAt_rowLaplacianQuad_comp hLX hP
  have hcol : HasDerivAt (fun t ↦ colLaplacianQuad L_Y (P t)) (2 * ⟪P 0 * L_Y, ΔP⟫) 0 := by
    simp_rw [colLaplacianQuad_eq_rowLaplacianQuad_transpose hLY]
    refine (hasDerivAt_rowLaplacianQuad_comp hLY (ΔP := ΔPᵀ) fun j i ↦ hP i j).congr_deriv ?_
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    exact congrArg (· * ΔP i j) (Finset.sum_congr rfl fun j' _ ↦ by rw [hLY.apply j j', mul_comm])
  refine ((hlin.fun_add (hrow.const_mul lamX)).fun_add (hcol.const_mul lamY)).congr_deriv ?_
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; ring

private lemma hasDerivAt_scalar_entropy {x : ℝ} (hx : x ≠ 0) (dx : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (x + t * dx) * (Real.log (x + t * dx) - 1))
      (Real.log x * dx) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x + t * dx) dx 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const dx).const_add x).congr_deriv (by ring)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (x + t * dx) - 1) (dx / x) 0 :=
    ((hlin.log (by simpa using hx)).sub_const 1).congr_deriv (by simp)
  refine (hlin.fun_mul hlog).congr_deriv ?_
  have h0 : x + 0 * dx = x := by ring
  rw [h0]; field_simp [hx]; ring

/-- Joint directional derivative of `lrLapOTObjective` along `(U + t • ΔU, V + t • ΔV, g + t • Δg)`
for positive `U, V, g` and symmetric `L_X, L_Y`. -/
theorem hasDerivAt_lrLapOTObjective {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.IsSymm) (hLY : L_Y.IsSymm) {U : Matrix ι (Fin r) ℝ} {V : Matrix κ (Fin r) ℝ}
    {g : Fin r → ℝ} (hU : ∀ i k, 0 < U i k) (hV : ∀ j k, 0 < V j k) (hg : ∀ k, 0 < g k)
    (ΔU : Matrix ι (Fin r) ℝ) (ΔV : Matrix κ (Fin r) ℝ) (Δg : Fin r → ℝ) :
    HasDerivAt (fun t : ℝ ↦
        lrLapOTObjective lamX lamY lam C L_X L_Y (U + t • ΔU) (V + t • ΔV) (g + t • Δg))
      (⟪lrLapOTGradU lamX lamY lam C L_X L_Y U V g, ΔU⟫ +
        ⟪lrLapOTGradV lamX lamY lam C L_X L_Y U V g, ΔV⟫ +
        lrLapOTGradG lamX lamY lam C L_X L_Y U V g ⬝ᵥ Δg) 0 := by
  let ΔP : Matrix ι κ ℝ := Matrix.of fun i j ↦
    ∑ k, (ΔU i k * (g k)⁻¹ * V j k + U i k * (-Δg k / (g k) ^ 2) * V j k +
      U i k * (g k)⁻¹ * ΔV j k)
  have hP : ∀ i j, HasDerivAt
      (fun t : ℝ ↦ lrFactoredMatrix (U + t • ΔU) (V + t • ΔV) (g + t • Δg) i j)
      (ΔP i j) 0 := fun i j ↦ by
    simp_rw [lrFactoredMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, ΔP, Matrix.of_apply]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hUk : HasDerivAt (fun t : ℝ ↦ U i k + t * ΔU i k) (ΔU i k) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (ΔU i k)).const_add (U i k)).congr_deriv (by ring)
    have hVk : HasDerivAt (fun t : ℝ ↦ V j k + t * ΔV j k) (ΔV j k) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (ΔV j k)).const_add (V j k)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t : ℝ ↦ g k + t * Δg k) (Δg k) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (Δg k)).const_add (g k)).congr_deriv (by ring)
    have hgk : HasDerivAt (fun t : ℝ ↦ (g k + t * Δg k)⁻¹) (-Δg k / (g k) ^ 2) 0 :=
      (h1.fun_inv (by simpa using (hg k).ne')).congr_deriv (by simp)
    exact ((hUk.fun_mul hgk).fun_mul hVk).congr_deriv (by simp only [zero_mul, add_zero]; ring)
  have hquad := hasDerivAt_lapOTQuadObjective_comp lamX lamY C hLX hLY hP
  have hentU : HasDerivAt (fun t : ℝ ↦ matrixEntropy (U + t • ΔU))
      (-∑ i, ∑ k, Real.log (U i k) * ΔU i k) 0 := by
    simp_rw [matrixEntropy_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_neg (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦
      hasDerivAt_scalar_entropy (hU i k).ne' (ΔU i k))
  have hentV : HasDerivAt (fun t : ℝ ↦ matrixEntropy (V + t • ΔV))
      (-∑ j, ∑ k, Real.log (V j k) * ΔV j k) 0 := by
    simp_rw [matrixEntropy_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_neg (HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦
      hasDerivAt_scalar_entropy (hV j k).ne' (ΔV j k))
  have hentg : HasDerivAt (fun t : ℝ ↦ vecEntropy (g + t • Δg))
      (-∑ k, Real.log (g k) * Δg k) 0 := by
    simp_rw [vecEntropy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_neg (HasDerivAt.fun_sum fun k _ ↦
      hasDerivAt_scalar_entropy (hg k).ne' (Δg k))
  simp_rw [lrLapOTObjective_def]
  refine (hquad.fun_sub (((hentU.fun_add hentV).fun_add hentg).const_mul lam)).congr_deriv ?_
  have h0 : lrFactoredMatrix (U + (0 : ℝ) • ΔU) (V + (0 : ℝ) • ΔV) (g + (0 : ℝ) • Δg) =
      lrFactoredMatrix U V g := by simp
  rw [h0, ← lrLapOTGradM_def]
  set M := lrLapOTGradM lamX lamY C L_X L_Y U V g
  rw [lrLapOTGradU_def, lrLapOTGradV_def, lrLapOTGradG_def]
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, dotProduct, ΔP, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_diagonal,
    Matrix.diag_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  have h1 : ∑ i, ∑ j, ∑ k, M i j * (ΔU i k * (g k)⁻¹ * V j k) =
      ∑ i, ∑ k, ∑ j, M i j * V j k * (g k)⁻¹ * ΔU i k :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h2 : ∑ i, ∑ j, ∑ k, M i j * (U i k * (-Δg k / (g k) ^ 2) * V j k) =
      ∑ k, -((∑ j, ∑ i, U i k * M i j * V j k) / (g k) ^ 2) * Δg k :=
    calc ∑ i, ∑ j, ∑ k, M i j * (U i k * (-Δg k / (g k) ^ 2) * V j k)
        = ∑ i, ∑ k, ∑ j, M i j * (U i k * (-Δg k / (g k) ^ 2) * V j k) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, M i j * (U i k * (-Δg k / (g k) ^ 2) * V j k) := Finset.sum_comm
      _ = ∑ k, -((∑ j, ∑ i, U i k * M i j * V j k) / (g k) ^ 2) * Δg k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_comm]
            simp_rw [show ∀ j i, M i j * (U i k * (-Δg k / (g k) ^ 2) * V j k) =
                -((U i k * M i j * V j k) / (g k) ^ 2 * Δg k) from fun _ _ ↦ by ring]
            simp only [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul, neg_mul]
  have h3 : ∑ i, ∑ j, ∑ k, M i j * (U i k * (g k)⁻¹ * ΔV j k) =
      ∑ j, ∑ k, ∑ i, M i j * U i k * (g k)⁻¹ * ΔV j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h2'' : ∑ k, -((∑ j, ∑ i, U i k * M i j * V j k) / (g k) ^ 2) * Δg k =
      ∑ k, (-∑ j, ∑ i, U i k * M i j * V j k) / (g k) ^ 2 * Δg k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [← neg_div]
  have hlamU : lam * ∑ i, ∑ k, Real.log (U i k) * ΔU i k =
      ∑ i, ∑ k, lam * Real.log (U i k) * ΔU i k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  have hlamV : lam * ∑ j, ∑ k, Real.log (V j k) * ΔV j k =
      ∑ j, ∑ k, lam * Real.log (V j k) * ΔV j k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  have hlamg : lam * ∑ k, Real.log (g k) * Δg k = ∑ k, lam * Real.log (g k) * Δg k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [h1, h2, h2'', h3, mul_neg, mul_neg, mul_neg, ← neg_add, ← neg_add, sub_neg_eq_add,
    hlamU, hlamV, hlamg]
  dsimp only [M]; ring

/-- Exact directional derivative of `lrLapOTObjective` with respect to `U` (`main.tex` L768). -/
theorem hasDerivAt_lrLapOTObjective_U {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.IsSymm) (hLY : L_Y.IsSymm) {U : Matrix ι (Fin r) ℝ} {V : Matrix κ (Fin r) ℝ}
    {g : Fin r → ℝ} (hU : ∀ i k, 0 < U i k) (hV : ∀ j k, 0 < V j k) (hg : ∀ k, 0 < g k)
    (ΔU : Matrix ι (Fin r) ℝ) :
    HasDerivAt (fun t : ℝ ↦ lrLapOTObjective lamX lamY lam C L_X L_Y (U + t • ΔU) V g)
      ⟪lrLapOTGradU lamX lamY lam C L_X L_Y U V g, ΔU⟫ 0 := by
  simpa using hasDerivAt_lrLapOTObjective lamX lamY lam C hLX hLY hU hV hg ΔU 0 0

/-- Exact directional derivative of `lrLapOTObjective` with respect to `V` (`main.tex` L769). -/
theorem hasDerivAt_lrLapOTObjective_V {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.IsSymm) (hLY : L_Y.IsSymm) {U : Matrix ι (Fin r) ℝ} {V : Matrix κ (Fin r) ℝ}
    {g : Fin r → ℝ} (hU : ∀ i k, 0 < U i k) (hV : ∀ j k, 0 < V j k) (hg : ∀ k, 0 < g k)
    (ΔV : Matrix κ (Fin r) ℝ) :
    HasDerivAt (fun t : ℝ ↦ lrLapOTObjective lamX lamY lam C L_X L_Y U (V + t • ΔV) g)
      ⟪lrLapOTGradV lamX lamY lam C L_X L_Y U V g, ΔV⟫ 0 := by
  simpa using hasDerivAt_lrLapOTObjective lamX lamY lam C hLX hLY hU hV hg 0 ΔV 0

/-- Exact directional derivative of `lrLapOTObjective` with respect to `g` (`main.tex` L770). -/
theorem hasDerivAt_lrLapOTObjective_g {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) (C : Matrix ι κ ℝ) {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ}
    (hLX : L_X.IsSymm) (hLY : L_Y.IsSymm) {U : Matrix ι (Fin r) ℝ} {V : Matrix κ (Fin r) ℝ}
    {g : Fin r → ℝ} (hU : ∀ i k, 0 < U i k) (hV : ∀ j k, 0 < V j k) (hg : ∀ k, 0 < g k)
    (Δg : Fin r → ℝ) :
    HasDerivAt (fun t : ℝ ↦ lrLapOTObjective lamX lamY lam C L_X L_Y U V (g + t • Δg))
      (lrLapOTGradG lamX lamY lam C L_X L_Y U V g ⬝ᵥ Δg) 0 := by
  simpa using hasDerivAt_lrLapOTObjective lamX lamY lam C hLX hLY hU hV hg 0 0 Δg

/-! ### 3. Mirror-Descent KL Equivalence -/

/-- Entrywise inner product on factor triples. -/
noncomputable def tripleInner {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (x y : LRTriple ι κ r) : ℝ :=
  ⟪x.1, y.1⟫ + ⟪x.2.1, y.2.1⟫ + x.2.2 ⬝ᵥ y.2.2

theorem tripleInner_def {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ} (x y : LRTriple ι κ r) :
    tripleInner x y = ⟪x.1, y.1⟫ + ⟪x.2.1, y.2.1⟫ + x.2.2 ⬝ᵥ y.2.2 := by rfl

/-- Exponentially scaled mirror-descent target $x_k \odot \exp(-\gamma_k \nabla f(x_k))$
(`main.tex` L764, L778–780). -/
noncomputable def expScaledTriple {ι κ : Type*} {r : ℕ} (gamma : ℝ)
    (xk grad : LRTriple ι κ r) : LRTriple ι κ r :=
  (Matrix.of fun i k ↦ xk.1 i k * Real.exp (-gamma * grad.1 i k),
    Matrix.of fun j k ↦ xk.2.1 j k * Real.exp (-gamma * grad.2.1 j k),
    fun k ↦ xk.2.2 k * Real.exp (-gamma * grad.2.2 k))

theorem expScaledTriple_def {ι κ : Type*} {r : ℕ} (gamma : ℝ) (xk grad : LRTriple ι κ r) :
    expScaledTriple gamma xk grad =
      (Matrix.of fun i k ↦ xk.1 i k * Real.exp (-gamma * grad.1 i k),
        Matrix.of fun j k ↦ xk.2.1 j k * Real.exp (-gamma * grad.2.1 j k),
        fun k ↦ xk.2.2 k * Real.exp (-gamma * grad.2.2 k)) := by rfl

/-- Proximal KL mirror-descent objective $\langle \mathrm{grad}, x \rangle +
\frac{1}{\gamma} \mathsf{KL}(x \,\|\, x_k)$ (`main.tex` L759). -/
noncomputable def mirrorDescentObjective {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (gamma : ℝ) (xk grad x : LRTriple ι κ r) : ℝ :=
  tripleInner grad x + (1 / gamma) * genKLTriple x xk

theorem mirrorDescentObjective_def {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (gamma : ℝ) (xk grad x : LRTriple ι κ r) :
    mirrorDescentObjective gamma xk grad x =
      tripleInner grad x + (1 / gamma) * genKLTriple x xk := by rfl

private lemma vec_mirror_kl_eq {ι : Type*} [Fintype ι] {gamma : ℝ} (hgamma : gamma ≠ 0)
    {y : ι → ℝ} (hy : ∀ i, 0 < y i) (g u : ι → ℝ) :
    (∑ i, g i * u i) + (1 / gamma) * genKLVec u y =
      (1 / gamma) * genKLVec u (fun i ↦ y i * Real.exp (-gamma * g i)) +
        (1 / gamma) * ∑ i, (y i - y i * Real.exp (-gamma * g i)) := by
  simp only [genKLVec_eq_sum_scalarKL, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarKL_eq_of_pos_right (hy i),
    scalarKL_eq_of_pos_right (mul_pos (hy i) (Real.exp_pos _))]
  by_cases hui : u i = 0
  · simp [hui]; ring
  · have hdiv : u i / (y i * Real.exp (-gamma * g i)) = (u i / y i) * Real.exp (gamma * g i) := by
      rw [show -gamma * g i = -(gamma * g i) by ring, Real.exp_neg, div_mul_eq_div_div,
        div_inv_eq_mul]
    rw [hdiv, Real.log_mul (div_ne_zero hui (hy i).ne') (Real.exp_ne_zero _), Real.log_exp]
    field_simp [hgamma]; ring

/-- Algebraic equivalence between the mirror-descent subproblem (`main.tex` L759) and the KL
projection `\eqref{eq:mirror_descent_update}` / `\eqref{eq:mirror_descent_update_simplified}`
up to an `x`-independent constant. -/
theorem mirrorDescentObjective_eq_genKLTriple_add {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {gamma : ℝ} (hgamma : 0 < gamma) {xk : LRTriple ι κ r}
    (hxk1 : ∀ i k, 0 < xk.1 i k) (hxk2 : ∀ j k, 0 < xk.2.1 j k) (hxk3 : ∀ k, 0 < xk.2.2 k)
    (grad x : LRTriple ι κ r) :
    mirrorDescentObjective gamma xk grad x =
      (1 / gamma) * genKLTriple x (expScaledTriple gamma xk grad) +
        (1 / gamma) * ((∑ i, ∑ k, (xk.1 i k - (expScaledTriple gamma xk grad).1 i k)) +
          (∑ j, ∑ k, (xk.2.1 j k - (expScaledTriple gamma xk grad).2.1 j k)) +
          ∑ k, (xk.2.2 k - (expScaledTriple gamma xk grad).2.2 k)) := by
  have hU : ⟪grad.1, x.1⟫ + (1 / gamma) * genKLMat x.1 xk.1 =
      (1 / gamma) * genKLMat x.1 (expScaledTriple gamma xk grad).1 +
        (1 / gamma) * ∑ i, ∑ k, (xk.1 i k - (expScaledTriple gamma xk grad).1 i k) := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, expScaledTriple_def, Matrix.of_apply]
    change (∑ i, ∑ k, grad.1 i k * x.1 i k) + (1 / gamma) * ∑ i, genKLVec (x.1 i) (xk.1 i) =
      (1 / gamma) * ∑ i, genKLVec (x.1 i) (fun k ↦ xk.1 i k * Real.exp (-gamma * grad.1 i k)) + _
    rw [Finset.mul_sum (a := 1 / gamma), ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦
      vec_mirror_kl_eq hgamma.ne' (hxk1 i) (grad.1 i) (x.1 i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hV : ⟪grad.2.1, x.2.1⟫ + (1 / gamma) * genKLMat x.2.1 xk.2.1 =
      (1 / gamma) * genKLMat x.2.1 (expScaledTriple gamma xk grad).2.1 +
        (1 / gamma) * ∑ j, ∑ k, (xk.2.1 j k - (expScaledTriple gamma xk grad).2.1 j k) := by
    simp only [Matrix.frobenius_real_inner_eq_sum_mul, expScaledTriple_def, Matrix.of_apply]
    change (∑ j, ∑ k, grad.2.1 j k * x.2.1 j k) +
      (1 / gamma) * ∑ j, genKLVec (x.2.1 j) (xk.2.1 j) =
      (1 / gamma) * ∑ j, genKLVec (x.2.1 j)
        (fun k ↦ xk.2.1 j k * Real.exp (-gamma * grad.2.1 j k)) + _
    rw [Finset.mul_sum (a := 1 / gamma), ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun j _ ↦
      vec_mirror_kl_eq hgamma.ne' (hxk2 j) (grad.2.1 j) (x.2.1 j)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hg : ∑ k, grad.2.2 k * x.2.2 k + (1 / gamma) * genKLVec x.2.2 xk.2.2 =
      (1 / gamma) * genKLVec x.2.2 (expScaledTriple gamma xk grad).2.2 +
        (1 / gamma) * ∑ k, (xk.2.2 k - (expScaledTriple gamma xk grad).2.2 k) :=
    vec_mirror_kl_eq hgamma.ne' hxk3 grad.2.2 x.2.2
  simp only [mirrorDescentObjective_def, tripleInner_def, genKLTriple_def, dotProduct]
  linarith

/-- Minimizer equivalence `\eqref{eq:mirror_descent_update}` between `mirrorDescentObjective` and
KL projection onto `S`. -/
theorem isMinOn_mirrorDescentObjective_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {gamma : ℝ} (hgamma : 0 < gamma) {xk : LRTriple ι κ r}
    (hxk1 : ∀ i k, 0 < xk.1 i k) (hxk2 : ∀ j k, 0 < xk.2.1 j k) (hxk3 : ∀ k, 0 < xk.2.2 k)
    (grad : LRTriple ι κ r) (S : Set (LRTriple ι κ r)) (x₀ : LRTriple ι κ r) :
    IsMinOn (mirrorDescentObjective gamma xk grad) S x₀ ↔
      IsMinOn (fun x ↦ genKLTriple x (expScaledTriple gamma xk grad)) S x₀ := by
  have hpos : 0 < 1 / gamma := one_div_pos.mpr hgamma
  simp only [isMinOn_iff, mirrorDescentObjective_eq_genKLTriple_add hgamma hxk1 hxk2 hxk3 grad]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ le_of_mul_le_mul_left (by linarith) hpos,
      fun h ↦ by linarith [mul_le_mul_of_nonneg_left h hpos.le]⟩

/-! ### 4. Dykstra KL Projections and Low-Rank LapOT Algorithm -/

/-- Entrywise strict positivity predicate on factor triples `(U, V, g)`. -/
def IsPosTriple {ι κ : Type*} {r : ℕ} (x : LRTriple ι κ r) : Prop :=
  (∀ i k, 0 < x.1 i k) ∧ (∀ j k, 0 < x.2.1 j k) ∧ ∀ k, 0 < x.2.2 k

@[simp] theorem isPosTriple_iff {ι κ : Type*} {r : ℕ} {x : LRTriple ι κ r} :
    IsPosTriple x ↔ (∀ i k, 0 < x.1 i k) ∧ (∀ j k, 0 < x.2.1 j k) ∧ ∀ k, 0 < x.2.2 k := by rfl

theorem isPosTriple_expScaledTriple {ι κ : Type*} {r : ℕ} (gamma : ℝ)
    {xk : LRTriple ι κ r} (hxk : IsPosTriple xk) (grad : LRTriple ι κ r) :
    IsPosTriple (expScaledTriple gamma xk grad) :=
  ⟨fun i k ↦ mul_pos (hxk.1 i k) (Real.exp_pos _),
    fun j k ↦ mul_pos (hxk.2.1 j k) (Real.exp_pos _),
    fun k ↦ mul_pos (hxk.2.2 k) (Real.exp_pos _)⟩

/-- Closed-form KL projection onto $\mathcal{C}_1(a, b, r, \alpha)$
(`\eqref{eq:dykstra_projection1}`, `main.tex` L820–825). -/
noncomputable def dykstraProjC1 {ι κ : Type*} {r : ℕ}
    (eta1 : Matrix ι (Fin r) ℝ) (eta2 : Matrix κ (Fin r) ℝ) (eta3 : Fin r → ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (alpha : ℝ) : LRTriple ι κ r :=
  (Matrix.of fun i k ↦ (a i / (eta1 *ᵥ 1) i) * eta1 i k,
    Matrix.of fun j k ↦ (b j / (eta2 *ᵥ 1) j) * eta2 j k, fun k ↦ max (eta3 k) alpha)

theorem dykstraProjC1_def {ι κ : Type*} {r : ℕ}
    (eta1 : Matrix ι (Fin r) ℝ) (eta2 : Matrix κ (Fin r) ℝ) (eta3 : Fin r → ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (alpha : ℝ) :
    dykstraProjC1 eta1 eta2 eta3 a b alpha =
      (Matrix.of fun i k ↦ (a i / (eta1 *ᵥ 1) i) * eta1 i k,
        Matrix.of fun j k ↦ (b j / (eta2 *ᵥ 1) j) * eta2 j k, fun k ↦ max (eta3 k) alpha) := by rfl

/-- Diagonal-matrix form $\mathrm{diag}(a / r(\eta^{(1)})) \eta^{(1)}$ of `dykstraProjC1`. -/
theorem dykstraProjC1_eq_diagonal_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {r : ℕ}
    (eta1 : Matrix ι (Fin r) ℝ) (eta2 : Matrix κ (Fin r) ℝ) (eta3 : Fin r → ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (alpha : ℝ) :
    dykstraProjC1 eta1 eta2 eta3 a b alpha =
      (Matrix.diagonal (fun i ↦ a i / (eta1 *ᵥ 1) i) * eta1,
        Matrix.diagonal (fun j ↦ b j / (eta2 *ᵥ 1) j) * eta2, fun k ↦ max (eta3 k) alpha) := by
  refine Prod.ext (Matrix.ext fun _ _ ↦ ?_) (Prod.ext (Matrix.ext fun _ _ ↦ ?_) rfl) <;>
    simp [dykstraProjC1_def, Matrix.diagonal_mul]

theorem dykstraProjC1_mem {ι κ : Type*} {r : ℕ} (hr : 0 < r)
    {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} (eta3 : Fin r → ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (halpha : 0 ≤ alpha) :
    dykstraProjC1 eta1 eta2 eta3 a b alpha ∈ lrLapOTC1 a b r alpha := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hrow1 : ∀ i, 0 < ∑ k, eta1 i k := fun i ↦ Finset.sum_pos (fun k _ ↦ heta1 i k) hne
  have hrow2 : ∀ j, 0 < ∑ k, eta2 j k := fun j ↦ Finset.sum_pos (fun k _ ↦ heta2 j k) hne
  rw [dykstraProjC1_def, mem_lrLapOTC1_iff]
  refine ⟨fun i k ↦ ?_, fun j k ↦ ?_, fun _ ↦ halpha.trans (le_max_right _ _),
    funext fun i ↦ ?_, funext fun j ↦ ?_, fun _ ↦ le_max_right _ _⟩
  · simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact mul_nonneg (div_nonneg (ha i) (hrow1 i).le) (heta1 i k).le
  · simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
    exact mul_nonneg (div_nonneg (hb j) (hrow2 j).le) (heta2 j k).le
  · simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.of_apply, ← Finset.mul_sum]
    exact div_mul_cancel₀ (a i) (hrow1 i).ne'
  · simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.of_apply, ← Finset.mul_sum]
    exact div_mul_cancel₀ (b j) (hrow2 j).ne'

theorem isPosTriple_dykstraProjC1 {ι κ : Type*} {r : ℕ} (hr : 0 < r)
    {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} (eta3 : Fin r → ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (halpha : 0 < alpha) :
    IsPosTriple (dykstraProjC1 eta1 eta2 eta3 a b alpha) := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  rw [dykstraProjC1_def, isPosTriple_iff]
  exact ⟨fun i k ↦ mul_pos (div_pos (ha i) (Finset.sum_pos (fun k' _ ↦ by simpa using heta1 i k')
      hne)) (heta1 i k),
    fun j k ↦ mul_pos (div_pos (hb j) (Finset.sum_pos (fun k' _ ↦ by simpa using heta2 j k')
      hne)) (heta2 j k), fun _ ↦ lt_of_lt_of_le halpha (le_max_right _ _)⟩

private lemma genKLVec_scale_pythagorean {ι : Type*} [Fintype ι] {u q : ι → ℝ} {m : ℝ}
    (hq : ∀ i, 0 < q i) (hm : 0 < m) (hsum : ∑ i, u i = m) :
    let uStar : ι → ℝ := fun i ↦ (m / ∑ i', q i') * q i
    genKLVec u q =
      genKLVec u uStar +
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen m (∑ i', q i') := by
  intro uStar
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset ι) with hemp | hne
  · rw [hemp, Finset.sum_empty] at hsum; linarith
  have hs : 0 < ∑ i', q i' := Finset.sum_pos (fun i _ ↦ hq i) hne
  have huStar_pos : ∀ i, 0 < uStar i := fun i ↦ mul_pos (div_pos hm hs) (hq i)
  have hsum_star : ∑ i, uStar i = m := by
    dsimp [uStar]; rw [← Finset.mul_sum]; exact div_mul_cancel₀ m hs.ne'
  have hterm : ∀ i, u i * Real.log (u i / q i) =
      u i * Real.log (u i / uStar i) + u i * Real.log (m / ∑ i', q i') := fun i ↦ by
    by_cases hui : u i = 0
    · simp [hui]
    · have hdiv : u i / q i = (u i / uStar i) * (m / ∑ i', q i') := by
        dsimp [uStar]; field_simp [hm.ne', hs.ne', (hq i).ne']
      rw [hdiv, Real.log_mul (div_ne_zero hui (huStar_pos i).ne') (div_ne_zero hm.ne' hs.ne')]; ring
  calc genKLVec u q
      = ∑ i, (u i * Real.log (u i / q i) - u i + q i) := by
        rw [genKLVec_eq_sum_scalarKL]
        exact Finset.sum_congr rfl fun i _ ↦ scalarKL_eq_of_pos_right (hq i)
    _ = ∑ i, ((u i * Real.log (u i / uStar i) - u i + uStar i) +
          (u i * Real.log (m / ∑ i', q i') - uStar i + q i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]; ring
    _ = genKLVec u uStar +
          ((∑ i, u i) * Real.log (m / ∑ i', q i') - ∑ i, uStar i + ∑ i, q i) := by
        rw [Finset.sum_add_distrib, genKLVec_eq_sum_scalarKL]
        simp_rw [fun i ↦ scalarKL_eq_of_pos_right (huStar_pos i)]
        simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = genKLVec u uStar +
          InformationTheory.scalarBregmanDivReal InformationTheory.klGen m (∑ i', q i') := by
        rw [hsum, hsum_star, scalarKL_eq_of_pos_right hs]

private lemma row_kl_le_and_eq_iff {ι : Type*} [Fintype ι] {r : ℕ} (hr : 0 < r)
    {U eta : Matrix ι (Fin r) ℝ} {a : ι → ℝ}
    (hU : ∀ i k, 0 ≤ U i k) (heta : ∀ i k, 0 < eta i k) (ha : ∀ i, 0 ≤ a i) (hUa : U *ᵥ 1 = a) :
    let UStar : Matrix ι (Fin r) ℝ := Matrix.of fun i k ↦ (a i / (eta *ᵥ 1) i) * eta i k
    genKLMat UStar eta ≤ genKLMat U eta ∧ (genKLMat U eta = genKLMat UStar eta ↔ U = UStar) := by
  intro UStar
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hrow : ∀ i, (genKLVec (UStar i) (eta i) ≤ genKLVec (U i) (eta i)) ∧
      (genKLVec (U i) (eta i) = genKLVec (UStar i) (eta i) ↔ U i = UStar i) := fun i ↦ by
    have hUi_sum : ∑ k, U i k = a i := by simpa [Matrix.mulVec, dotProduct] using congrFun hUa i
    rcases eq_or_lt_of_le (ha i) with hai0 | haipos
    · have hU0 : U i = 0 := funext fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
        hU i k').mp (hUi_sum.trans hai0.symm) k (Finset.mem_univ k)
      have hUS0 : UStar i = 0 := funext fun k ↦ by simp [UStar, ← hai0]
      simp [hU0, hUS0]
    · have hs : 0 < ∑ k, eta i k := Finset.sum_pos (fun k _ ↦ heta i k) hne
      have huStar_eq : UStar i = fun k ↦ (a i / ∑ k', eta i k') * eta i k :=
        funext fun k ↦ by simp [UStar, Matrix.mulVec, dotProduct]
      have huStar_pos : ∀ k, 0 < UStar i k := fun k ↦ by
        rw [congrFun huStar_eq k]; exact mul_pos (div_pos haipos hs) (heta i k)
      have huStar_sum : ∑ k, UStar i k = a i := by
        simp_rw [congrFun huStar_eq, ← Finset.mul_sum]; exact div_mul_cancel₀ (a i) hs.ne'
      have hpyU := genKLVec_scale_pythagorean (heta i) haipos hUi_sum
      have hpyS := genKLVec_scale_pythagorean (heta i) haipos huStar_sum
      dsimp only at hpyU hpyS; rw [← huStar_eq] at hpyU hpyS
      rw [(genKLVec_eq_zero_iff (fun k ↦ (huStar_pos k).le) huStar_pos).mpr rfl, zero_add] at hpyS
      rw [hpyU, ← hpyS, ← genKLVec_eq_zero_iff (hU i) huStar_pos]
      have hnn := genKLVec_nonneg (hU i) huStar_pos
      exact ⟨by linarith, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
  refine ⟨Finset.sum_le_sum fun i _ ↦ (hrow i).1, ⟨fun heq ↦ Matrix.ext fun i k ↦ ?_,
    fun h ↦ by rw [h]⟩⟩
  have hsub : ∑ i', (genKLVec (U i') (eta i') - genKLVec (UStar i') (eta i')) = 0 := by
    rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr heq
  exact congrFun ((hrow i).2.mp (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
    sub_nonneg.mpr (hrow i').1).mp hsub i (Finset.mem_univ i)))) k

private lemma scalarKL_max_le_and_eq_iff {y alpha x : ℝ}
    (hy : 0 < y) (halpha : 0 < alpha) (hx : alpha ≤ x) :
    InformationTheory.scalarBregmanDivReal InformationTheory.klGen (max y alpha) y ≤
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen x y ∧
      (InformationTheory.scalarBregmanDivReal InformationTheory.klGen x y =
          InformationTheory.scalarBregmanDivReal InformationTheory.klGen (max y alpha) y ↔
        x = max y alpha) := by
  have hxpos : 0 < x := lt_of_lt_of_le halpha hx
  rcases le_or_gt alpha y with hle | hgt
  · rw [max_eq_left hle, InformationTheory.scalarBregmanDivReal_self _ hy.le]
    refine ⟨InformationTheory.scalarBregmanDivReal_nonneg
        InformationTheory.isStrictBregmanGenerator_klGen.isBregmanGenerator
        hxpos.le hy.le (Or.inl hy),
      ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact InformationTheory.scalarBregmanDivReal_self _ hy.le⟩⟩
    by_contra hne
    have hpos := InformationTheory.scalarBregmanDivReal_pos_of_ne
      InformationTheory.isStrictBregmanGenerator_klGen hxpos.le hy.le hne (Or.inl hy)
    linarith
  · rw [max_eq_right hgt.le]
    have hid :
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen x y -
            InformationTheory.scalarBregmanDivReal InformationTheory.klGen alpha y =
          InformationTheory.scalarBregmanDivReal InformationTheory.klGen x alpha +
            (x - alpha) * Real.log (alpha / y) := by
      rw [scalarKL_eq_of_pos_right hy, scalarKL_eq_of_pos_right hy,
        scalarKL_eq_of_pos_right halpha, Real.log_div hxpos.ne' hy.ne',
        Real.log_div halpha.ne' hy.ne', Real.log_div hxpos.ne' halpha.ne']
      ring
    have h1 := InformationTheory.scalarBregmanDivReal_nonneg
      InformationTheory.isStrictBregmanGenerator_klGen.isBregmanGenerator
      hxpos.le halpha.le (Or.inl halpha)
    have h2 := mul_nonneg (sub_nonneg.mpr hx) (Real.log_nonneg ((one_le_div hy).mpr hgt.le))
    refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
    by_contra hne
    have hpos := InformationTheory.scalarBregmanDivReal_pos_of_ne
      InformationTheory.isStrictBregmanGenerator_klGen hxpos.le halpha.le hne (Or.inl halpha)
    linarith

private lemma dykstraProjC1_le_and_eq_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (hr : 0 < r) {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} {eta3 : Fin r → ℝ}
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (halpha : 0 < alpha) (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k)
    (heta3 : ∀ k, 0 < eta3 k) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {x : LRTriple ι κ r} (hx : x ∈ lrLapOTC1 a b r alpha) :
    let xStar := dykstraProjC1 eta1 eta2 eta3 a b alpha
    genKLTriple xStar (eta1, eta2, eta3) ≤ genKLTriple x (eta1, eta2, eta3) ∧
      (genKLTriple x (eta1, eta2, eta3) = genKLTriple xStar (eta1, eta2, eta3) → x = xStar) := by
  intro xStar
  rcases mem_lrLapOTC1_iff.mp hx with ⟨hxU, hxV, _, hxUa, hxVb, hxg⟩
  have h1 := row_kl_le_and_eq_iff hr hxU heta1 ha hxUa
  have h2 := row_kl_le_and_eq_iff hr hxV heta2 hb hxVb
  dsimp only at h1 h2
  have h3 : genKLVec (fun k ↦ max (eta3 k) alpha) eta3 ≤ genKLVec x.2.2 eta3 := by
    rw [genKLVec_eq_sum_scalarKL, genKLVec_eq_sum_scalarKL]
    exact Finset.sum_le_sum fun k _ ↦ (scalarKL_max_le_and_eq_iff (heta3 k) halpha (hxg k)).1
  dsimp only [xStar]; rw [dykstraProjC1_def, genKLTriple_def, genKLTriple_def]; dsimp only
  refine ⟨by linarith [h1.1, h2.1], fun heq ↦ Prod.ext (h1.2.mp (by linarith [h1.1, h2.1]))
    (Prod.ext (h2.2.mp (by linarith [h1.1, h2.1])) (funext fun k ↦ ?_))⟩
  have h3eq : genKLVec x.2.2 eta3 = genKLVec (fun k ↦ max (eta3 k) alpha) eta3 := by
    linarith [h1.1, h2.1]
  have hsub :
      ∑ k', (InformationTheory.scalarBregmanDivReal InformationTheory.klGen (x.2.2 k') (eta3 k') -
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen
          (max (eta3 k') alpha) (eta3 k')) = 0 := by
    rw [Finset.sum_sub_distrib]
    simpa [genKLVec_eq_sum_scalarKL] using sub_eq_zero.mpr h3eq
  exact (scalarKL_max_le_and_eq_iff (heta3 k) halpha (hxg k)).2.mp (sub_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      sub_nonneg.mpr (scalarKL_max_le_and_eq_iff (heta3 k') halpha (hxg k')).1).mp
      hsub k (Finset.mem_univ k)))

/-- Proposition 2 of Scetbon et al. (`main.tex` L806, `\eqref{eq:dykstra_projection1}`):
`dykstraProjC1` minimizes `genKLTriple · (eta1, eta2, eta3)` over `lrLapOTC1 a b r alpha`. -/
theorem isMinOn_dykstraProjC1 {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ} (hr : 0 < r)
    {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} {eta3 : Fin r → ℝ}
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (halpha : 0 < alpha) (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k)
    (heta3 : ∀ k, 0 < eta3 k) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    IsMinOn (fun x ↦ genKLTriple x (eta1, eta2, eta3)) (lrLapOTC1 a b r alpha)
      (dykstraProjC1 eta1 eta2 eta3 a b alpha) :=
  fun _ hx ↦ (dykstraProjC1_le_and_eq_iff hr halpha heta1 heta2 heta3 ha hb hx).1

/-- Joint feasibility and KL-projection optimality of `dykstraProjC1` on `lrLapOTC1 a b r alpha`
when `0 < r`. -/
theorem dykstraProjC1_mem_and_isMinOn {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (hr : 0 < r) {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} {eta3 : Fin r → ℝ}
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (halpha : 0 < alpha) (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k)
    (heta3 : ∀ k, 0 < eta3 k) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    dykstraProjC1 eta1 eta2 eta3 a b alpha ∈ lrLapOTC1 a b r alpha ∧
      IsMinOn (fun x ↦ genKLTriple x (eta1, eta2, eta3)) (lrLapOTC1 a b r alpha)
        (dykstraProjC1 eta1 eta2 eta3 a b alpha) :=
  ⟨dykstraProjC1_mem hr eta3 heta1 heta2 ha hb halpha.le,
    isMinOn_dykstraProjC1 hr halpha heta1 heta2 heta3 ha hb⟩

/-- Strict uniqueness of the KL projection `dykstraProjC1` on `lrLapOTC1 a b r alpha`. -/
theorem eq_dykstraProjC1_of_isMinOn {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} {eta3 : Fin r → ℝ}
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ} (hr : 0 < r)
    (halpha : 0 < alpha) (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k)
    (heta3 : ∀ k, 0 < eta3 k) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {x : LRTriple ι κ r} (hx : x ∈ lrLapOTC1 a b r alpha)
    (hmin : IsMinOn (fun y ↦ genKLTriple y (eta1, eta2, eta3)) (lrLapOTC1 a b r alpha) x) :
    x = dykstraProjC1 eta1 eta2 eta3 a b alpha := by
  have h := dykstraProjC1_le_and_eq_iff hr halpha heta1 heta2 heta3 ha hb hx
  exact h.2 (le_antisymm (isMinOn_iff.mp hmin _
    (dykstraProjC1_mem hr eta3 heta1 heta2 ha hb halpha.le)) h.1)

private noncomputable def dykstraXi3 {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (eta1 : Matrix ι (Fin r) ℝ) (eta2 : Matrix κ (Fin r) ℝ) (eta3 : Fin r → ℝ) : Fin r → ℝ :=
  fun k ↦ (eta3 k * (eta1ᵀ *ᵥ 1) k * (eta2ᵀ *ᵥ 1) k) ^ (1 / 3 : ℝ)

/-- Closed-form KL projection onto $\mathcal{C}_2(r)$ (`\eqref{eq:dykstra_projection2}`,
`main.tex` L829–835). -/
noncomputable def dykstraProjC2 {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (eta1 : Matrix ι (Fin r) ℝ) (eta2 : Matrix κ (Fin r) ℝ) (eta3 : Fin r → ℝ) : LRTriple ι κ r :=
  (eta1 * Matrix.diagonal (fun k ↦ dykstraXi3 eta1 eta2 eta3 k / (eta1ᵀ *ᵥ 1) k),
    eta2 * Matrix.diagonal (fun k ↦ dykstraXi3 eta1 eta2 eta3 k / (eta2ᵀ *ᵥ 1) k),
    dykstraXi3 eta1 eta2 eta3)

theorem dykstraProjC2_def {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (eta1 : Matrix ι (Fin r) ℝ) (eta2 : Matrix κ (Fin r) ℝ) (eta3 : Fin r → ℝ) :
    dykstraProjC2 eta1 eta2 eta3 =
      let c1 : Fin r → ℝ := eta1ᵀ *ᵥ 1
      let c2 : Fin r → ℝ := eta2ᵀ *ᵥ 1
      let xi3 : Fin r → ℝ := fun k ↦ (eta3 k * c1 k * c2 k) ^ (1 / 3 : ℝ)
      (eta1 * Matrix.diagonal (fun k ↦ xi3 k / c1 k),
        eta2 * Matrix.diagonal (fun k ↦ xi3 k / c2 k), xi3) := by rfl

theorem dykstraProjC2_mem {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} {eta3 : Fin r → ℝ}
    (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k) (heta3 : ∀ k, 0 < eta3 k) :
    dykstraProjC2 eta1 eta2 eta3 ∈ lrLapOTC2 r := by
  have hc1 : ∀ k, 0 ≤ (eta1ᵀ *ᵥ 1) k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ by simpa using (heta1 i k).le
  have hc2 : ∀ k, 0 ≤ (eta2ᵀ *ᵥ 1) k := fun k ↦
    Finset.sum_nonneg fun j _ ↦ by simpa using (heta2 j k).le
  have hxi3 : ∀ k, 0 ≤ dykstraXi3 eta1 eta2 eta3 k := fun k ↦
    Real.rpow_nonneg (mul_nonneg (mul_nonneg (heta3 k).le (hc1 k)) (hc2 k)) _
  refine mem_lrLapOTC2_iff.mpr ⟨fun i k ↦ ?_, fun j k ↦ ?_, hxi3, funext fun k ↦ ?_,
    funext fun k ↦ ?_⟩
  · dsimp only [dykstraProjC2]; rw [Matrix.mul_diagonal]
    exact mul_nonneg (heta1 i k).le (div_nonneg (hxi3 k) (hc1 k))
  · dsimp only [dykstraProjC2]; rw [Matrix.mul_diagonal]
    exact mul_nonneg (heta2 j k).le (div_nonneg (hxi3 k) (hc2 k))
  · dsimp only [dykstraProjC2, dykstraXi3]
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.transpose_apply,
      Matrix.mul_diagonal, ← Finset.sum_mul]
    by_cases hk : (∑ i, eta1 i k) = 0
    · simp [hk]
    · exact mul_div_cancel₀ _ hk
  · dsimp only [dykstraProjC2, dykstraXi3]
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.transpose_apply,
      Matrix.mul_diagonal, ← Finset.sum_mul]
    by_cases hk : (∑ j, eta2 j k) = 0
    · simp [hk]
    · exact mul_div_cancel₀ _ hk

theorem isPosTriple_dykstraProjC2 {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {r : ℕ}
    {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} {eta3 : Fin r → ℝ}
    (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k) (heta3 : ∀ k, 0 < eta3 k) :
    IsPosTriple (dykstraProjC2 eta1 eta2 eta3) := by
  have hc1 : ∀ k, 0 < (eta1ᵀ *ᵥ 1) k := fun k ↦
    Finset.sum_pos (fun i _ ↦ by simpa using heta1 i k) Finset.univ_nonempty
  have hc2 : ∀ k, 0 < (eta2ᵀ *ᵥ 1) k := fun k ↦
    Finset.sum_pos (fun j _ ↦ by simpa using heta2 j k) Finset.univ_nonempty
  have hxi3 : ∀ k, 0 < dykstraXi3 eta1 eta2 eta3 k := fun k ↦
    Real.rpow_pos_of_pos (mul_pos (mul_pos (heta3 k) (hc1 k)) (hc2 k)) _
  refine ⟨fun i k ↦ ?_, fun j k ↦ ?_, hxi3⟩
  · dsimp only [dykstraProjC2]; rw [Matrix.mul_diagonal]
    exact mul_pos (heta1 i k) (div_pos (hxi3 k) (hc1 k))
  · dsimp only [dykstraProjC2]; rw [Matrix.mul_diagonal]
    exact mul_pos (heta2 j k) (div_pos (hxi3 k) (hc2 k))

private lemma col_c2_kl_le_and_eq_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {u : ι → ℝ} {v : κ → ℝ} {g : ℝ} {q1 : ι → ℝ} {q2 : κ → ℝ} {q3 : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (hg : 0 ≤ g)
    (hq1 : ∀ i, 0 < q1 i) (hq2 : ∀ j, 0 < q2 j) (hq3 : 0 < q3)
    (husum : ∑ i, u i = g) (hvsum : ∑ j, v j = g) :
    let c1 := ∑ i, q1 i; let c2 := ∑ j, q2 j
    let gStar := (q3 * c1 * c2) ^ (1 / 3 : ℝ)
    let uStar : ι → ℝ := fun i ↦ q1 i * (gStar / c1)
    let vStar : κ → ℝ := fun j ↦ q2 j * (gStar / c2)
    genKLVec uStar q1 + genKLVec vStar q2 +
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen gStar q3 ≤
      genKLVec u q1 + genKLVec v q2 +
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen g q3 ∧
      (genKLVec u q1 + genKLVec v q2 +
          InformationTheory.scalarBregmanDivReal InformationTheory.klGen g q3 =
        genKLVec uStar q1 + genKLVec vStar q2 +
          InformationTheory.scalarBregmanDivReal InformationTheory.klGen gStar q3 →
        u = uStar ∧ v = vStar ∧ g = gStar) := by
  intro c1 c2 gStar uStar vStar
  by_cases hne : Nonempty ι ∧ Nonempty κ
  · rcases hne with ⟨_, _⟩
    have hc1 : 0 < c1 := Finset.sum_pos (fun i _ ↦ hq1 i) Finset.univ_nonempty
    have hc2 : 0 < c2 := Finset.sum_pos (fun j _ ↦ hq2 j) Finset.univ_nonempty
    have hprod : 0 < q3 * c1 * c2 := mul_pos (mul_pos hq3 hc1) hc2
    have hgS : 0 < gStar := Real.rpow_pos_of_pos hprod _
    have hcube : gStar ^ 3 = q3 * c1 * c2 := calc
      gStar ^ (3 : ℕ) = gStar ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast gStar 3).symm
      _ = (q3 * c1 * c2) ^ ((1 / 3 : ℝ) * (3 : ℕ)) := (Real.rpow_mul hprod.le _ _).symm
      _ = (q3 * c1 * c2) ^ (1 : ℝ) := by norm_num
      _ = q3 * c1 * c2 := Real.rpow_one _
    have hdecomp_pos : ∀ (u' : ι → ℝ) (v' : κ → ℝ) (g' : ℝ), 0 < g' →
        ∑ i, u' i = g' → ∑ j, v' j = g' →
        genKLVec u' q1 + genKLVec v' q2 +
            InformationTheory.scalarBregmanDivReal InformationTheory.klGen g' q3 =
          genKLVec u' (fun i ↦ (g' / c1) * q1 i) + genKLVec v' (fun j ↦ (g' / c2) * q2 j) +
            3 * InformationTheory.scalarBregmanDivReal InformationTheory.klGen g' gStar +
            (c1 + c2 + q3 - 3 * gStar) := fun u' v' g' hg' hu' hv' ↦ by
      have hp1 := genKLVec_scale_pythagorean hq1 hg' hu'
      have hp2 := genKLVec_scale_pythagorean hq2 hg' hv'
      dsimp only at hp1 hp2
      change genKLVec u' q1 = genKLVec u' (fun i ↦ (g' / c1) * q1 i) +
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen g' c1 at hp1
      change genKLVec v' q2 = genKLVec v' (fun j ↦ (g' / c2) * q2 j) +
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen g' c2 at hp2
      have hlog3 : Real.log (g' / c1) + Real.log (g' / c2) + Real.log (g' / q3) =
          3 * Real.log (g' / gStar) := by
        rw [← Real.log_mul (div_ne_zero hg'.ne' hc1.ne') (div_ne_zero hg'.ne' hc2.ne'),
          ← Real.log_mul (mul_ne_zero (div_ne_zero hg'.ne' hc1.ne')
            (div_ne_zero hg'.ne' hc2.ne')) (div_ne_zero hg'.ne' hq3.ne')]
        have hpow : g' / c1 * (g' / c2) * (g' / q3) = (g' / gStar) ^ 3 := calc
          g' / c1 * (g' / c2) * (g' / q3) = g' ^ 3 / (q3 * c1 * c2) := by ring
          _ = g' ^ 3 / gStar ^ 3 := by rw [hcube]
          _ = (g' / gStar) ^ 3 := by ring
        rw [hpow, Real.log_pow]; norm_num
      rw [hp1, hp2, scalarKL_eq_of_pos_right hc1, scalarKL_eq_of_pos_right hc2,
        scalarKL_eq_of_pos_right hq3, scalarKL_eq_of_pos_right hgS]
      linarith [congrArg (g' * ·) hlog3]
    have huS_eq : uStar = fun i ↦ (gStar / c1) * q1 i := funext fun _ ↦ mul_comm _ _
    have hvS_eq : vStar = fun j ↦ (gStar / c2) * q2 j := funext fun _ ↦ mul_comm _ _
    have huS_pos : ∀ i, 0 < uStar i := fun i ↦ mul_pos (hq1 i) (div_pos hgS hc1)
    have hvS_pos : ∀ j, 0 < vStar j := fun j ↦ mul_pos (hq2 j) (div_pos hgS hc2)
    have hopt_val :
        genKLVec uStar q1 + genKLVec vStar q2 +
          InformationTheory.scalarBregmanDivReal InformationTheory.klGen gStar q3 =
          c1 + c2 + q3 - 3 * gStar := by
      rw [hdecomp_pos uStar vStar gStar hgS
        (by dsimp [uStar]; rw [← Finset.sum_mul]; exact mul_div_cancel₀ gStar hc1.ne')
        (by dsimp [vStar]; rw [← Finset.sum_mul]; exact mul_div_cancel₀ gStar hc2.ne'),
        ← huS_eq, ← hvS_eq, (genKLVec_eq_zero_iff (fun i ↦ (huS_pos i).le) huS_pos).mpr rfl,
        (genKLVec_eq_zero_iff (fun j ↦ (hvS_pos j).le) hvS_pos).mpr rfl,
        InformationTheory.scalarBregmanDivReal_self _ hgS.le]; ring
    rcases eq_or_lt_of_le hg with rfl | hgpos
    · have hu0 : ∀ i, u i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hu i').mp husum i (Finset.mem_univ i)
      have hv0 : ∀ j, v j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hv j').mp hvsum j (Finset.mem_univ j)
      have hval0 :
          genKLVec u q1 + genKLVec v q2 +
            InformationTheory.scalarBregmanDivReal InformationTheory.klGen 0 q3 =
            c1 + c2 + q3 := by
        have hu_sum : genKLVec u q1 = c1 := by
          rw [genKLVec_eq_sum_scalarKL]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [hu0 i, scalarKL_eq_of_pos_right (hq1 i)]; simp
        have hv_sum : genKLVec v q2 = c2 := by
          rw [genKLVec_eq_sum_scalarKL]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [hv0 j, scalarKL_eq_of_pos_right (hq2 j)]; simp
        rw [hu_sum, hv_sum, scalarKL_eq_of_pos_right hq3]
        simp
      rw [hopt_val, hval0]; exact ⟨by linarith, fun _ ↦ by linarith⟩
    · have huH_pos : ∀ i, 0 < (g / c1) * q1 i := fun i ↦ mul_pos (div_pos hgpos hc1) (hq1 i)
      have hvH_pos : ∀ j, 0 < (g / c2) * q2 j := fun j ↦ mul_pos (div_pos hgpos hc2) (hq2 j)
      have hnn1 := genKLVec_nonneg hu huH_pos; have hnn2 := genKLVec_nonneg hv hvH_pos
      have hnn3 := InformationTheory.scalarBregmanDivReal_nonneg
        InformationTheory.isStrictBregmanGenerator_klGen.isBregmanGenerator
        hgpos.le hgS.le (Or.inl hgS)
      have hdec := hdecomp_pos u v g hgpos husum hvsum
      rw [← hopt_val] at hdec
      refine ⟨by linarith, fun heq ↦ ?_⟩
      have hg_eq : g = gStar := by
        by_contra hne
        have hpos := InformationTheory.scalarBregmanDivReal_pos_of_ne
          InformationTheory.isStrictBregmanGenerator_klGen hgpos.le hgS.le hne (Or.inl hgS)
        linarith
      have hu_eq := (genKLVec_eq_zero_iff hu huH_pos).mp (by linarith)
      have hv_eq := (genKLVec_eq_zero_iff hv hvH_pos).mp (by linarith)
      exact ⟨hu_eq.trans (funext fun _ ↦ by simp [uStar, hg_eq, mul_comm]),
        hv_eq.trans (funext fun _ ↦ by simp [vStar, hg_eq, mul_comm]), hg_eq⟩
  · rw [not_and_or, not_nonempty_iff, not_nonempty_iff] at hne
    have hg0 : g = 0 ∧ gStar = 0 := by
      rcases hne with h1 | h2
      · exact ⟨by simpa using husum.symm, by simp [gStar, show c1 = 0 by simp [c1]]⟩
      · exact ⟨by simpa using hvsum.symm, by simp [gStar, show c2 = 0 by simp [c2]]⟩
    have hu_eq : u = uStar := funext fun i ↦ by
      simp [uStar, hg0.2, (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hu i').mp
        (husum.trans hg0.1) i (Finset.mem_univ i)]
    have hv_eq : v = vStar := funext fun j ↦ by
      simp [vStar, hg0.2, (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hv j').mp
        (hvsum.trans hg0.1) j (Finset.mem_univ j)]
    simp [hu_eq, hv_eq, hg0.1.trans hg0.2.symm]

private lemma genKLTriple_eq_col_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (x y : LRTriple ι κ r) :
    genKLTriple x y = ∑ k : Fin r, (genKLVec (fun i ↦ x.1 i k) (fun i ↦ y.1 i k) +
      genKLVec (fun j ↦ x.2.1 j k) (fun j ↦ y.2.1 j k) +
      InformationTheory.scalarBregmanDivReal InformationTheory.klGen (x.2.2 k) (y.2.2 k)) := by
  rw [genKLTriple_def, genKLMat_eq_sum_scalarKL, genKLMat_eq_sum_scalarKL,
    Finset.sum_comm (s := (Finset.univ : Finset ι)),
    Finset.sum_comm (s := (Finset.univ : Finset κ))]
  simp only [genKLVec_eq_sum_scalarKL, ← Finset.sum_add_distrib]

private lemma dykstraProjC2_le_and_eq_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} {eta3 : Fin r → ℝ}
    (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k) (heta3 : ∀ k, 0 < eta3 k)
    {x : LRTriple ι κ r} (hx : x ∈ lrLapOTC2 r) :
    let xStar := dykstraProjC2 eta1 eta2 eta3
    genKLTriple xStar (eta1, eta2, eta3) ≤ genKLTriple x (eta1, eta2, eta3) ∧
      (genKLTriple x (eta1, eta2, eta3) = genKLTriple xStar (eta1, eta2, eta3) → x = xStar) := by
  intro xStar
  rcases mem_lrLapOTC2_iff.mp hx with ⟨hxU, hxV, hxg, hxUg, hxVg⟩
  have hcol : ∀ k : Fin r,
      (genKLVec (fun i ↦ xStar.1 i k) (fun i ↦ eta1 i k) +
        genKLVec (fun j ↦ xStar.2.1 j k) (fun j ↦ eta2 j k) +
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen (xStar.2.2 k) (eta3 k) ≤
        genKLVec (fun i ↦ x.1 i k) (fun i ↦ eta1 i k) +
          genKLVec (fun j ↦ x.2.1 j k) (fun j ↦ eta2 j k) +
          InformationTheory.scalarBregmanDivReal InformationTheory.klGen (x.2.2 k) (eta3 k)) ∧
      (genKLVec (fun i ↦ x.1 i k) (fun i ↦ eta1 i k) +
        genKLVec (fun j ↦ x.2.1 j k) (fun j ↦ eta2 j k) +
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen (x.2.2 k) (eta3 k) =
        genKLVec (fun i ↦ xStar.1 i k) (fun i ↦ eta1 i k) +
          genKLVec (fun j ↦ xStar.2.1 j k) (fun j ↦ eta2 j k) +
          InformationTheory.scalarBregmanDivReal InformationTheory.klGen (xStar.2.2 k) (eta3 k) →
        (fun i ↦ x.1 i k) = (fun i ↦ xStar.1 i k) ∧
          (fun j ↦ x.2.1 j k) = (fun j ↦ xStar.2.1 j k) ∧ x.2.2 k = xStar.2.2 k) := fun k ↦ by
    have hUk : ∑ i, x.1 i k = x.2.2 k := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hxUg k
    have hVk : ∑ j, x.2.1 j k = x.2.2 k := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hxVg k
    have hc := col_c2_kl_le_and_eq_iff (fun i ↦ hxU i k) (fun j ↦ hxV j k) (hxg k)
      (fun i ↦ heta1 i k) (fun j ↦ heta2 j k) (heta3 k) hUk hVk
    dsimp only [xStar, dykstraProjC2, dykstraXi3]; simp_rw [Matrix.mul_diagonal]
    have hc1k : (eta1ᵀ *ᵥ 1) k = ∑ i, eta1 i k := by simp [Matrix.mulVec, dotProduct]
    have hc2k : (eta2ᵀ *ᵥ 1) k = ∑ j, eta2 j k := by simp [Matrix.mulVec, dotProduct]
    rw [hc1k, hc2k]; exact hc
  rw [genKLTriple_eq_col_sum xStar, genKLTriple_eq_col_sum x]
  refine ⟨Finset.sum_le_sum fun k _ ↦ (hcol k).1, fun heq ↦ ?_⟩
  have hsub : ∑ k : Fin r, ((genKLVec (fun i ↦ x.1 i k) (fun i ↦ eta1 i k) +
      genKLVec (fun j ↦ x.2.1 j k) (fun j ↦ eta2 j k) +
      InformationTheory.scalarBregmanDivReal InformationTheory.klGen (x.2.2 k) (eta3 k)) -
      (genKLVec (fun i ↦ xStar.1 i k) (fun i ↦ eta1 i k) +
        genKLVec (fun j ↦ xStar.2.1 j k) (fun j ↦ eta2 j k) +
        InformationTheory.scalarBregmanDivReal InformationTheory.klGen
          (xStar.2.2 k) (eta3 k))) = 0 := by
    rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr heq
  have hall : ∀ k : Fin r, (fun i ↦ x.1 i k) = (fun i ↦ xStar.1 i k) ∧
      (fun j ↦ x.2.1 j k) = (fun j ↦ xStar.2.1 j k) ∧ x.2.2 k = xStar.2.2 k := fun k ↦
    (hcol k).2 (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      sub_nonneg.mpr (hcol k').1).mp hsub k (Finset.mem_univ k)))
  exact Prod.ext (Matrix.ext fun i k ↦ congrFun (hall k).1 i)
    (Prod.ext (Matrix.ext fun j k ↦ congrFun (hall k).2.1 j) (funext fun k ↦ (hall k).2.2))

/-- Proposition 3 of Scetbon et al. (`main.tex` L806, `\eqref{eq:dykstra_projection2}`):
`dykstraProjC2` minimizes `genKLTriple · (eta1, eta2, eta3)` over `lrLapOTC2 r`. -/
theorem isMinOn_dykstraProjC2 {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} {eta3 : Fin r → ℝ}
    (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k) (heta3 : ∀ k, 0 < eta3 k) :
    IsMinOn (fun x ↦ genKLTriple x (eta1, eta2, eta3)) (lrLapOTC2 r)
      (dykstraProjC2 eta1 eta2 eta3) :=
  fun _ hx ↦ (dykstraProjC2_le_and_eq_iff heta1 heta2 heta3 hx).1

/-- Strict uniqueness of the KL projection `dykstraProjC2` on `lrLapOTC2 r`. -/
theorem eq_dykstraProjC2_of_isMinOn {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} {eta3 : Fin r → ℝ}
    (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k) (heta3 : ∀ k, 0 < eta3 k)
    {x : LRTriple ι κ r} (hx : x ∈ lrLapOTC2 r)
    (hmin : IsMinOn (fun y ↦ genKLTriple y (eta1, eta2, eta3)) (lrLapOTC2 r) x) :
    x = dykstraProjC2 eta1 eta2 eta3 := by
  have h := dykstraProjC2_le_and_eq_iff heta1 heta2 heta3 hx
  exact h.2 (le_antisymm (isMinOn_iff.mp hmin _ (dykstraProjC2_mem heta1 heta2 heta3)) h.1)

private noncomputable def hadamardTriple {ι κ : Type*} {r : ℕ}
    (x y : LRTriple ι κ r) : LRTriple ι κ r :=
  (Matrix.of fun i k ↦ x.1 i k * y.1 i k, Matrix.of fun j k ↦ x.2.1 j k * y.2.1 j k,
    fun k ↦ x.2.2 k * y.2.2 k)

private noncomputable def divTriple {ι κ : Type*} {r : ℕ}
    (x y : LRTriple ι κ r) : LRTriple ι κ r :=
  (Matrix.of fun i k ↦ x.1 i k / y.1 i k, Matrix.of fun j k ↦ x.2.1 j k / y.2.1 j k,
    fun k ↦ x.2.2 k / y.2.2 k)

/-- All-ones factor triple `(1, 1, 1)` initializing Dykstra dual variables (`alg:dykstra`). -/
def oneTriple {ι κ : Type*} {r : ℕ} : LRTriple ι κ r :=
  (Matrix.of fun _ _ ↦ 1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 1)

/-- One full Dykstra cycle updating $(\xi_{2k}, q_{2k-1}, q_{2k}) \mapsto
(\xi_{2k+2}, q_{2k+1}, q_{2k+2})$ (`main.tex` L801–805, Algorithm 2 `alg:dykstra`). -/
noncomputable def dykstraStateStep {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (a : ι → ℝ) (b : κ → ℝ) (alpha : ℝ)
    (state : LRTriple ι κ r × LRTriple ι κ r × LRTriple ι κ r) :
    LRTriple ι κ r × LRTriple ι κ r × LRTriple ι κ r :=
  let etaOdd := hadamardTriple state.1 state.2.1
  let xiOdd := dykstraProjC1 etaOdd.1 etaOdd.2.1 etaOdd.2.2 a b alpha
  let etaEven := hadamardTriple xiOdd state.2.2
  let xiEven := dykstraProjC2 etaEven.1 etaEven.2.1 etaEven.2.2
  (xiEven, divTriple etaOdd xiOdd, divTriple etaEven xiEven)

/-- `K`-cycle Dykstra KL projection operator (`alg:dykstra`, `main.tex` L809–840). -/
noncomputable def dykstraIter {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (a : ι → ℝ) (b : κ → ℝ) (alpha : ℝ) (K : ℕ) (xi : LRTriple ι κ r) : LRTriple ι κ r :=
  ((dykstraStateStep a b alpha)^[K] (xi, oneTriple, oneTriple)).1

/-- Stopping-criterion marginal $\ell_1$ residual $\|\xi^{(1)} 1_r - a\|_1 +
\|\xi^{(2)} 1_r - b\|_1$ from Algorithm 2 (`alg:dykstra`, `main.tex` L817). -/
noncomputable def dykstraMarginalError {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (a : ι → ℝ) (b : κ → ℝ) (xi : LRTriple ι κ r) : ℝ :=
  (∑ i, |(xi.1 *ᵥ 1) i - a i|) + ∑ j, |(xi.2.1 *ᵥ 1) j - b j|

theorem dykstraMarginalError_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (a : ι → ℝ) (b : κ → ℝ) (xi : LRTriple ι κ r) :
    0 ≤ dykstraMarginalError a b xi :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem dykstraMarginalError_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (a : ι → ℝ) (b : κ → ℝ) (xi : LRTriple ι κ r) :
    dykstraMarginalError a b xi = 0 ↔ xi.1 *ᵥ 1 = a ∧ xi.2.1 *ᵥ 1 = b := by
  have h1 : 0 ≤ ∑ i, |(xi.1 *ᵥ 1) i - a i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ ∑ j, |(xi.2.1 *ᵥ 1) j - b j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [dykstraMarginalError]
  refine ⟨fun h0 ↦ ⟨funext fun i ↦ sub_eq_zero.mp (abs_eq_zero.mp ?_),
      funext fun j ↦ sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩,
    fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  · have hs1 : ∑ i', |(xi.1 *ᵥ 1) i' - a i'| = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ ↦ abs_nonneg _)).mp hs1 i
      (Finset.mem_univ i)
  · have hs2 : ∑ j', |(xi.2.1 *ᵥ 1) j' - b j'| = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ ↦ abs_nonneg _)).mp hs2 j
      (Finset.mem_univ j)

theorem dykstraMarginalError_dykstraProjC1_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (hr : 0 < r) {eta1 : Matrix ι (Fin r) ℝ} {eta2 : Matrix κ (Fin r) ℝ} (eta3 : Fin r → ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (heta1 : ∀ i k, 0 < eta1 i k) (heta2 : ∀ j k, 0 < eta2 j k)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (halpha : 0 ≤ alpha) :
    dykstraMarginalError a b (dykstraProjC1 eta1 eta2 eta3 a b alpha) = 0 := by
  have hmem := mem_lrLapOTC1_iff.mp (dykstraProjC1_mem hr eta3 heta1 heta2 ha hb halpha)
  exact (dykstraMarginalError_eq_zero_iff a b _).mpr ⟨hmem.2.2.2.1, hmem.2.2.2.2.1⟩

private lemma hadamardTriple_oneTriple {ι κ : Type*} {r : ℕ} (x : LRTriple ι κ r) :
    hadamardTriple x oneTriple = x := by
  ext i k <;> simp [hadamardTriple, oneTriple]

private lemma divTriple_self_of_pos {ι κ : Type*} {r : ℕ} {x : LRTriple ι κ r}
    (hx : IsPosTriple x) : divTriple x x = oneTriple := by
  refine Prod.ext (Matrix.ext fun i k ↦ ?_) (Prod.ext (Matrix.ext fun j k ↦ ?_) (funext fun k ↦ ?_))
  · exact div_self (hx.1 i k).ne'
  · exact div_self (hx.2.1 j k).ne'
  · exact div_self (hx.2.2 k).ne'

theorem dykstraProjC1_eq_self_of_mem {ι κ : Type*} [Finite ι] [Finite κ] {r : ℕ} (hr : 0 < r)
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ} (halpha : 0 < alpha)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {x : LRTriple ι κ r} (hx : x ∈ lrLapOTC1 a b r alpha) (hpos : IsPosTriple x) :
    dykstraProjC1 x.1 x.2.1 x.2.2 a b alpha = x := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine (eq_dykstraProjC1_of_isMinOn hr halpha hpos.1 hpos.2.1 hpos.2.2 ha hb hx ?_).symm
  refine isMinOn_iff.mpr fun y hy ↦ ?_
  have hy0 := mem_lrLapOTC1_iff.mp hy
  rw [genKLTriple_def, (genKLMat_eq_zero_iff (fun i k ↦ (hpos.1 i k).le) hpos.1).mpr rfl,
    (genKLMat_eq_zero_iff (fun j k ↦ (hpos.2.1 j k).le) hpos.2.1).mpr rfl,
    (genKLVec_eq_zero_iff (fun k ↦ (hpos.2.2 k).le) hpos.2.2).mpr rfl, zero_add, zero_add]
  exact genKLTriple_nonneg hy0.1 hy0.2.1 hy0.2.2.1 hpos.1 hpos.2.1 hpos.2.2

theorem dykstraProjC2_eq_self_of_mem {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {x : LRTriple ι κ r} (hx : x ∈ lrLapOTC2 r) (hpos : IsPosTriple x) :
    dykstraProjC2 x.1 x.2.1 x.2.2 = x := by
  refine (eq_dykstraProjC2_of_isMinOn hpos.1 hpos.2.1 hpos.2.2 hx ?_).symm
  refine isMinOn_iff.mpr fun y hy ↦ ?_
  have hy0 := mem_lrLapOTC2_iff.mp hy
  rw [genKLTriple_def, (genKLMat_eq_zero_iff (fun i k ↦ (hpos.1 i k).le) hpos.1).mpr rfl,
    (genKLMat_eq_zero_iff (fun j k ↦ (hpos.2.1 j k).le) hpos.2.1).mpr rfl,
    (genKLVec_eq_zero_iff (fun k ↦ (hpos.2.2 k).le) hpos.2.2).mpr rfl, zero_add, zero_add]
  exact genKLTriple_nonneg hy0.1 hy0.2.1 hy0.2.2.1 hpos.1 hpos.2.1 hpos.2.2

theorem dykstraStateStep_fixed_of_mem {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (hr : 0 < r) {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ} (halpha : 0 < alpha)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    {x : LRTriple ι κ r} (hx1 : x ∈ lrLapOTC1 a b r alpha) (hx2 : x ∈ lrLapOTC2 r)
    (hpos : IsPosTriple x) :
    dykstraStateStep a b alpha (x, oneTriple, oneTriple) = (x, oneTriple, oneTriple) ∧
      dykstraMarginalError a b x = 0 := by
  have hc1 := dykstraProjC1_eq_self_of_mem hr halpha ha hb hx1 hpos
  have hc2 := dykstraProjC2_eq_self_of_mem hx2 hpos
  have hst : dykstraStateStep a b alpha (x, oneTriple, oneTriple) = (x, oneTriple, oneTriple) := by
    simp only [dykstraStateStep, hadamardTriple_oneTriple, hc1, hc2, divTriple_self_of_pos hpos]
  have herr := (dykstraMarginalError_eq_zero_iff a b x).mpr
    ⟨(mem_lrLapOTC1_iff.mp hx1).2.2.2.1, (mem_lrLapOTC1_iff.mp hx1).2.2.2.2.1⟩
  exact ⟨hst, herr⟩

theorem dykstraIter_fixed_of_mem {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ} (hr : 0 < r)
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ} (halpha : 0 < alpha)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (K : ℕ)
    {x : LRTriple ι κ r} (hx1 : x ∈ lrLapOTC1 a b r alpha) (hx2 : x ∈ lrLapOTC2 r)
    (hpos : IsPosTriple x) :
    dykstraIter a b alpha K x = x := by
  have hfix := (dykstraStateStep_fixed_of_mem hr halpha ha hb hx1 hx2 hpos).1
  rw [dykstraIter, Function.iterate_fixed hfix]

theorem isPosTriple_dykstraStateStep {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {r : ℕ} (hr : 0 < r) {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (halpha : 0 < alpha)
    {state : LRTriple ι κ r × LRTriple ι κ r × LRTriple ι κ r}
    (h1 : IsPosTriple state.1) (h2 : IsPosTriple state.2.1) (h3 : IsPosTriple state.2.2) :
    IsPosTriple (dykstraStateStep a b alpha state).1 ∧
      IsPosTriple (dykstraStateStep a b alpha state).2.1 ∧
      IsPosTriple (dykstraStateStep a b alpha state).2.2 := by
  have hetaOdd : IsPosTriple (hadamardTriple state.1 state.2.1) :=
    ⟨fun i k ↦ mul_pos (h1.1 i k) (h2.1 i k), fun j k ↦ mul_pos (h1.2.1 j k) (h2.2.1 j k),
      fun k ↦ mul_pos (h1.2.2 k) (h2.2.2 k)⟩
  have hxiOdd := isPosTriple_dykstraProjC1 hr (hadamardTriple state.1 state.2.1).2.2
    hetaOdd.1 hetaOdd.2.1 ha hb halpha
  let etaEven := hadamardTriple
    (dykstraProjC1 (hadamardTriple state.1 state.2.1).1 (hadamardTriple state.1 state.2.1).2.1
      (hadamardTriple state.1 state.2.1).2.2 a b alpha) state.2.2
  have hetaEven : IsPosTriple etaEven :=
    ⟨fun i k ↦ mul_pos (hxiOdd.1 i k) (h3.1 i k), fun j k ↦ mul_pos (hxiOdd.2.1 j k) (h3.2.1 j k),
      fun k ↦ mul_pos (hxiOdd.2.2 k) (h3.2.2 k)⟩
  have hxiEven := isPosTriple_dykstraProjC2 hetaEven.1 hetaEven.2.1 hetaEven.2.2
  exact ⟨hxiEven, ⟨fun i k ↦ div_pos (hetaOdd.1 i k) (hxiOdd.1 i k),
      fun j k ↦ div_pos (hetaOdd.2.1 j k) (hxiOdd.2.1 j k),
      fun k ↦ div_pos (hetaOdd.2.2 k) (hxiOdd.2.2 k)⟩,
    ⟨fun i k ↦ div_pos (hetaEven.1 i k) (hxiEven.1 i k),
      fun j k ↦ div_pos (hetaEven.2.1 j k) (hxiEven.2.1 j k),
      fun k ↦ div_pos (hetaEven.2.2 k) (hxiEven.2.2 k)⟩⟩

theorem isPosTriple_dykstraIter {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {r : ℕ} (hr : 0 < r) {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (halpha : 0 < alpha) (K : ℕ)
    {xi : LRTriple ι κ r} (hxi : IsPosTriple xi) :
    IsPosTriple (dykstraIter a b alpha K xi) := by
  suffices h : ∀ n : ℕ,
      let st := (dykstraStateStep a b alpha)^[n] (xi, oneTriple, oneTriple)
      IsPosTriple st.1 ∧ IsPosTriple st.2.1 ∧ IsPosTriple st.2.2 from (h K).1
  intro n; induction n with
  | zero => exact ⟨hxi, ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩,
      ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩⟩
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact isPosTriple_dykstraStateStep hr ha hb halpha ih.1 ih.2.1 ih.2.2

/-- Tolerance-guarded Dykstra step from Algorithm 2 (`alg:dykstra`, `main.tex` L817): stops
updating once `dykstraMarginalError a b state.1 < delta`. -/
noncomputable def dykstraUntilStep {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (a : ι → ℝ) (b : κ → ℝ) (alpha delta : ℝ)
    (state : LRTriple ι κ r × LRTriple ι κ r × LRTriple ι κ r) :
    LRTriple ι κ r × LRTriple ι κ r × LRTriple ι κ r :=
  if dykstraMarginalError a b state.1 < delta then state else dykstraStateStep a b alpha state

/-- Tolerance-stopped Dykstra KL projection (`alg:dykstra`, `main.tex` L809–838) running at most
`maxSteps` cycles and halting early as soon as `dykstraMarginalError a b · < delta`. -/
noncomputable def dykstraUntil {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (a : ι → ℝ) (b : κ → ℝ) (alpha delta : ℝ) (maxSteps : ℕ) (xi : LRTriple ι κ r) :
    LRTriple ι κ r :=
  ((dykstraUntilStep a b alpha delta)^[maxSteps] (xi, oneTriple, oneTriple)).1

theorem isPosTriple_dykstraUntil {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {r : ℕ} (hr : 0 < r) {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (halpha : 0 < alpha) (delta : ℝ) (maxSteps : ℕ)
    {xi : LRTriple ι κ r} (hxi : IsPosTriple xi) :
    IsPosTriple (dykstraUntil a b alpha delta maxSteps xi) := by
  suffices h : ∀ n : ℕ,
      let st := (dykstraUntilStep a b alpha delta)^[n] (xi, oneTriple, oneTriple)
      IsPosTriple st.1 ∧ IsPosTriple st.2.1 ∧ IsPosTriple st.2.2 from (h maxSteps).1
  intro n; induction n with
  | zero => exact ⟨hxi, ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩,
      ⟨fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩⟩
  | succ _ ih =>
    rw [Function.iterate_succ_apply', dykstraUntilStep]
    split_ifs
    · exact ih
    · exact isPosTriple_dykstraStateStep hr ha hb halpha ih.1 ih.2.1 ih.2.2

/-- If the Dykstra stopping condition `dykstraMarginalError < delta` holds within `maxSteps`
cycles, then `dykstraUntil` preserves `dykstraMarginalError < delta` at termination. -/
theorem dykstraMarginalError_dykstraUntil_lt {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (a : ι → ℝ) (b : κ → ℝ) (alpha delta : ℝ) (maxSteps : ℕ) (xi : LRTriple ι κ r)
    (hreach : ∃ k ≤ maxSteps, dykstraMarginalError a b (dykstraIter a b alpha k xi) < delta) :
    dykstraMarginalError a b (dykstraUntil a b alpha delta maxSteps xi) < delta := by
  classical
  rcases hreach with ⟨k, hk, hlt⟩
  let st0 : LRTriple ι κ r × LRTriple ι κ r × LRTriple ι κ r :=
    (xi, oneTriple, oneTriple)
  let P : ℕ → Prop := fun j ↦
    dykstraMarginalError a b ((dykstraStateStep a b alpha)^[j] st0).1 < delta
  have hP : ∃ j, P j := ⟨k, hlt⟩
  let s₀ := Nat.find hP
  have hs₀_le : s₀ ≤ maxSteps := (Nat.find_le hlt).trans hk
  have hbefore : ∀ q ≤ s₀,
      (dykstraUntilStep a b alpha delta)^[q] st0 = (dykstraStateStep a b alpha)^[q] st0 := by
    intro q hq
    induction q with
    | zero => rfl
    | succ q ihq =>
      have hnot : ¬ P q := Nat.find_min hP (Nat.lt_of_succ_le hq)
      rw [Function.iterate_succ_apply', ihq (Nat.le_of_succ_le hq), dykstraUntilStep]
      split_ifs with h
      · exact absurd h hnot
      · exact (Function.iterate_succ_apply' _ _ _).symm
  have hs₀_lt : dykstraMarginalError a b
      ((dykstraUntilStep a b alpha delta)^[s₀] st0).1 < delta := by
    rw [hbefore s₀ le_rfl]; exact Nat.find_spec hP
  have hafter : ∀ t : ℕ,
      dykstraMarginalError a b ((dykstraUntilStep a b alpha delta)^[s₀ + t] st0).1 < delta := by
    intro t; induction t with
    | zero => simpa using hs₀_lt
    | succ t iht =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', dykstraUntilStep]
      split_ifs with h
      · exact iht
      · exact absurd iht h
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hs₀_le
  simpa [dykstraUntil, st0, ht] using hafter t

/-- Entrywise $\ell_\infty$ norm $\|z\|_\infty$ across all coordinates of a factor triple. -/
noncomputable def tripleInfNorm {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (z : LRTriple ι κ r) : ℝ :=
  ↑((Finset.univ.sup fun p : ι × Fin r ↦ ‖z.1 p.1 p.2‖₊) ⊔
    (Finset.univ.sup fun p : κ × Fin r ↦ ‖z.2.1 p.1 p.2‖₊) ⊔
    (Finset.univ.sup fun k : Fin r ↦ ‖z.2.2 k‖₊))

theorem tripleInfNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (z : LRTriple ι κ r) : 0 ≤ tripleInfNorm z :=
  NNReal.coe_nonneg _

theorem tripleInfNorm_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (z : LRTriple ι κ r) : tripleInfNorm z = 0 ↔ z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hz ↦ by subst hz; simp [tripleInfNorm]⟩
  have hz : ((Finset.univ.sup fun p : ι × Fin r ↦ ‖z.1 p.1 p.2‖₊) ⊔
      (Finset.univ.sup fun p : κ × Fin r ↦ ‖z.2.1 p.1 p.2‖₊) ⊔
      (Finset.univ.sup fun k : Fin r ↦ ‖z.2.2 k‖₊)) = 0 := NNReal.coe_eq_zero.mp h0
  refine Prod.ext (Matrix.ext fun i k ↦ ?_) (Prod.ext (Matrix.ext fun j k ↦ ?_) (funext fun k ↦ ?_))
  · exact nnNorm_eq_zero.mp (le_antisymm ((Finset.le_sup (f := fun p : ι × Fin r ↦
      ‖z.1 p.1 p.2‖₊) (Finset.mem_univ (i, k))).trans
      (le_sup_left.trans (le_sup_left.trans hz.le))) zero_le)
  · exact nnNorm_eq_zero.mp (le_antisymm ((Finset.le_sup (f := fun p : κ × Fin r ↦
      ‖z.2.1 p.1 p.2‖₊) (Finset.mem_univ (j, k))).trans
      (le_sup_right.trans (le_sup_left.trans hz.le))) zero_le)
  · exact nnNorm_eq_zero.mp (le_antisymm ((Finset.le_sup (f := fun k' : Fin r ↦
      ‖z.2.2 k'‖₊) (Finset.mem_univ k)).trans (le_sup_right.trans hz.le)) zero_le)

/-- Adaptive mirror-descent step size $\gamma_k = \gamma / \|\nabla f(x_k)\|_\infty^2$
(`main.tex` L846, L861). -/
noncomputable def adaptiveStepSize {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (gamma : ℝ) (grad : LRTriple ι κ r) : ℝ :=
  gamma / (tripleInfNorm grad) ^ 2

theorem adaptiveStepSize_def {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (gamma : ℝ) (grad : LRTriple ι κ r) :
    adaptiveStepSize gamma grad = gamma / (tripleInfNorm grad) ^ 2 := by rfl

theorem adaptiveStepSize_pos {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {gamma : ℝ} (hgamma : 0 < gamma) {grad : LRTriple ι κ r} (hgrad : grad ≠ 0) :
    0 < adaptiveStepSize gamma grad := by
  refine div_pos hgamma (sq_pos_of_pos (lt_of_le_of_ne (tripleInfNorm_nonneg grad) fun h0 ↦
    hgrad ((tripleInfNorm_eq_zero_iff grad).mp h0.symm)))

theorem adaptiveStepSize_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    {gamma : ℝ} (hgamma : 0 < gamma) (grad : LRTriple ι κ r) :
    adaptiveStepSize gamma grad = 0 ↔ grad = 0 := by
  rw [adaptiveStepSize_def, div_eq_zero_iff, sq_eq_zero_iff, tripleInfNorm_eq_zero_iff]
  exact or_iff_right hgamma.ne'

/-- Single outer iteration of Algorithm 3 (`alg:lot_quad`, `main.tex` L860–873). -/
noncomputable def lowRankLapOTStep {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam gamma : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (alpha : ℝ) (K : ℕ) (xk : LRTriple ι κ r) : LRTriple ι κ r :=
  let grad := lrLapOTGradTriple lamX lamY lam C L_X L_Y xk
  dykstraIter a b alpha K (expScaledTriple (adaptiveStepSize gamma grad) xk grad)

/-- Tolerance-stopped single outer iteration of Algorithm 3 (`alg:lot_quad`) using `dykstraUntil`.
-/
noncomputable def lowRankLapOTUntilStep {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam gamma : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (alpha delta : ℝ) (maxSteps : ℕ) (xk : LRTriple ι κ r) :
    LRTriple ι κ r :=
  let grad := lrLapOTGradTriple lamX lamY lam C L_X L_Y xk
  dykstraUntil a b alpha delta maxSteps (expScaledTriple (adaptiveStepSize gamma grad) xk grad)

/-- `T`-step Low-Rank LapOT solver (`alg:lot_quad`, `main.tex` L851–877). -/
noncomputable def lowRankLapOTIter {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam gamma : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (alpha : ℝ) (K T : ℕ) (x0 : LRTriple ι κ r) : LRTriple ι κ r :=
  (lowRankLapOTStep lamX lamY lam gamma C L_X L_Y a b alpha K)^[T] x0

/-- `T`-step tolerance-stopped Low-Rank LapOT solver (`alg:lot_quad`, `main.tex` L851–877). -/
noncomputable def lowRankLapOTUntilIter {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam gamma : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (alpha delta : ℝ) (maxSteps T : ℕ) (x0 : LRTriple ι κ r) :
    LRTriple ι κ r :=
  (lowRankLapOTUntilStep lamX lamY lam gamma C L_X L_Y a b alpha delta maxSteps)^[T] x0

/-- Strictly positive adaptive step size in `lowRankLapOTStep` whenever `0 < gamma` and
`lrLapOTGradTriple ≠ 0`. -/
theorem lowRankLapOTStep_stepSize_pos {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (lamX lamY lam : ℝ) {gamma : ℝ} (hgamma : 0 < gamma)
    (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ) (xk : LRTriple ι κ r)
    (hgrad : lrLapOTGradTriple lamX lamY lam C L_X L_Y xk ≠ 0) :
    0 < adaptiveStepSize gamma (lrLapOTGradTriple lamX lamY lam C L_X L_Y xk) :=
  adaptiveStepSize_pos hgamma hgrad

/-- First-order stationarity and fixed-point invariance at `lrLapOTGradTriple = 0` for
feasible positive `xk ∈ lrLapOTC1 a b r alpha ∩ lrLapOTC2 r`. -/
theorem lowRankLapOTStep_eq_self_of_grad_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] {r : ℕ}
    (hr : 0 < r) (lamX lamY lam gamma : ℝ) (C : Matrix ι κ ℝ)
    {L_X : Matrix ι ι ℝ} {L_Y : Matrix κ κ ℝ} (hLX : L_X.IsSymm) (hLY : L_Y.IsSymm)
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ} (halpha : 0 < alpha)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (K : ℕ) {xk : LRTriple ι κ r}
    (hx1 : xk ∈ lrLapOTC1 a b r alpha) (hx2 : xk ∈ lrLapOTC2 r) (hpos : IsPosTriple xk)
    (hgrad : lrLapOTGradTriple lamX lamY lam C L_X L_Y xk = 0) :
    (∀ ΔU ΔV Δg,
      HasDerivAt (fun t : ℝ ↦
        lrLapOTObjective lamX lamY lam C L_X L_Y
          (xk.1 + t • ΔU) (xk.2.1 + t • ΔV) (xk.2.2 + t • Δg)) 0 0) ∧
      lowRankLapOTStep lamX lamY lam gamma C L_X L_Y a b alpha K xk = xk := by
  have hgU : lrLapOTGradU lamX lamY lam C L_X L_Y xk.1 xk.2.1 xk.2.2 = 0 :=
    congrArg Prod.fst hgrad
  have hgV : lrLapOTGradV lamX lamY lam C L_X L_Y xk.1 xk.2.1 xk.2.2 = 0 :=
    congrArg (fun p ↦ p.2.1) hgrad
  have hgG : lrLapOTGradG lamX lamY lam C L_X L_Y xk.1 xk.2.1 xk.2.2 = 0 :=
    congrArg (fun p ↦ p.2.2) hgrad
  refine ⟨fun ΔU ΔV Δg ↦ ?_, ?_⟩
  · simpa [hgU, hgV, hgG] using
      hasDerivAt_lrLapOTObjective lamX lamY lam C hLX hLY hpos.1 hpos.2.1 hpos.2.2 ΔU ΔV Δg
  · have hexp : expScaledTriple (adaptiveStepSize gamma
          (lrLapOTGradTriple lamX lamY lam C L_X L_Y xk)) xk
          (lrLapOTGradTriple lamX lamY lam C L_X L_Y xk) = xk := by
      refine Prod.ext (Matrix.ext fun _ _ ↦ by simp [expScaledTriple, hgrad])
        (Prod.ext (Matrix.ext fun _ _ ↦ by simp [expScaledTriple, hgrad])
          (funext fun _ ↦ by simp [expScaledTriple, hgrad]))
    rw [lowRankLapOTStep, hexp]
    exact dykstraIter_fixed_of_mem hr halpha ha hb K hx1 hx2 hpos

theorem isPosTriple_lowRankLapOTStep {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {r : ℕ} (hr : 0 < r)
    (lamX lamY lam gamma : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (halpha : 0 < alpha) (K : ℕ)
    {xk : LRTriple ι κ r} (hxk : IsPosTriple xk) :
    IsPosTriple (lowRankLapOTStep lamX lamY lam gamma C L_X L_Y a b alpha K xk) :=
  isPosTriple_dykstraIter hr ha hb halpha K (isPosTriple_expScaledTriple _ hxk _)

theorem isPosTriple_lowRankLapOTIter {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {r : ℕ} (hr : 0 < r)
    (lamX lamY lam gamma : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (halpha : 0 < alpha) (K T : ℕ)
    {x0 : LRTriple ι κ r} (hx0 : IsPosTriple x0) :
    IsPosTriple (lowRankLapOTIter lamX lamY lam gamma C L_X L_Y a b alpha K T x0) := by
  induction T with
  | zero => exact hx0
  | succ _ ih =>
    rw [lowRankLapOTIter, Function.iterate_succ_apply']
    exact isPosTriple_lowRankLapOTStep hr lamX lamY lam gamma C L_X L_Y ha hb halpha K ih

theorem isPosTriple_lowRankLapOTUntilIter {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {r : ℕ} (hr : 0 < r)
    (lamX lamY lam gamma : ℝ) (C : Matrix ι κ ℝ) (L_X : Matrix ι ι ℝ) (L_Y : Matrix κ κ ℝ)
    {a : ι → ℝ} {b : κ → ℝ} {alpha : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (halpha : 0 < alpha)
    (delta : ℝ) (maxSteps T : ℕ) {x0 : LRTriple ι κ r} (hx0 : IsPosTriple x0) :
    IsPosTriple
      (lowRankLapOTUntilIter lamX lamY lam gamma C L_X L_Y a b alpha delta maxSteps T x0) := by
  induction T with
  | zero => exact hx0
  | succ _ ih =>
    rw [lowRankLapOTUntilIter, Function.iterate_succ_apply', lowRankLapOTUntilStep]
    exact isPosTriple_dykstraUntil hr ha hb halpha delta maxSteps
      (isPosTriple_expScaledTriple _ ih _)

end Papers.arxiv_2607_16178
