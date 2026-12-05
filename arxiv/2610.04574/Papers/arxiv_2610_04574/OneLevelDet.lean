module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Yesypenko, "Quasi-Optimal Randomized
   Recovery of $\mathcal{H}^2$ Matrices", arXiv:2610.04574, https://arxiv.org/abs/2610.04574.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Papers.arxiv_2610_04574.Multilevel
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Deterministic and Borel-Measurable Linear-Algebra Primitives

Deterministic and Borel-measurable linear-algebra primitives for one-level recovery in Lean with
standard axioms: Moore–Penrose pseudoinverse measurability (`measurable_matrix_pinv`), orthonormal
nullspace and co-range basis extractors (`orthonormalNullCols`, `orthonormalRangeCols`), and
measurable truncated left singular-vector extractors achieving the Eckart–Young Frobenius tail
error (`topLeftSingularCols`, `complLeftSingularCols`).

## Main declarations

* `Papers.arxiv_2610_04574.measurable_matrix_pinv`: Borel measurability of `Matrix.pinv` over
  `[RCLike 𝕜]`.
* `Papers.arxiv_2610_04574.orthonormalNullCols`,
  `Papers.arxiv_2610_04574.orthonormalRangeCols`: Borel-measurable orthonormal nullspace and
  co-range extractors over `[RCLike 𝕜]`.
* `Papers.arxiv_2610_04574.topLeftSingularCols`,
  `Papers.arxiv_2610_04574.complLeftSingularCols`,
  `Papers.arxiv_2610_04574.frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le`: Borel-measurable
  truncated left singular-vector extractors and optimal Eckart–Young Frobenius tail bound.
* `Papers.arxiv_2610_04574.frobenius_norm_sq_eq_sum`: Frobenius norm squared entrywise sum
  identity.

## Source correspondence

Corresponds to `main_flat.tex`, providing the
measurable `\mathrm{null}_r` and `\mathrm{orth}_r` operators used in `\label{alg:recover-boxwise}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
  Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2610_04574

/-! ### 1. Measurable Deterministic Linear-Algebra Primitives -/

section MeasurablePrimitives

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma rank_add_le_matrix {m n : Type*} [Fintype n] (A B : Matrix m n 𝕜) :
    (A + B).rank ≤ A.rank + B.rank := by
  classical
  have h1 := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]; omega

private lemma isUnitaryMatrix_of_isOrthonormalCols_card_eq {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U : Matrix m n 𝕜} (hU : IsOrthonormalCols U) (hcard : Fintype.card m = Fintype.card n) :
    IsUnitaryMatrix U := by
  let e : m ≃ n := Fintype.equivOfCardEq hcard
  let W : Matrix m m 𝕜 := U.submatrix id e
  have hWW' : W * Wᴴ = 1 := mul_eq_one_comm.mp
    (isOrthonormalCols_iff.mp (hU.submatrix_equiv (Equiv.refl m) e))
  refine ⟨hU, ?_⟩
  have hU_eq : U = W.submatrix (Equiv.refl m) e.symm := by ext i j; simp [W]
  rw [hU_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hWW']; rfl

private lemma measurable_conjTranspose {m n : Type*} :
    Measurable (Matrix.conjTranspose : Matrix m n 𝕜 → Matrix n m 𝕜) :=
  Measurable.of_eval_matrix _ fun i j ↦
    RCLike.continuous_conj.measurable.comp (Matrix.measurable_apply (i := j) (j := i))

private lemma measurable_tikhonovMatrix_rclike {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (lam : ℝ) : Measurable fun A : Matrix m n 𝕜 ↦ A.tikhonovMatrix lam := by
  have hfun : (fun A : Matrix m n 𝕜 ↦ A.tikhonovMatrix lam) =
      fun A ↦ (Aᴴ * A + (lam : 𝕜) • (1 : Matrix n n 𝕜))⁻¹ * Aᴴ := funext fun _ ↦ rfl
  rw [hfun]
  have hgram : Measurable fun A : Matrix m n 𝕜 ↦ Aᴴ * A :=
    TauCeti.measurable_matrix_mul.comp (measurable_conjTranspose.prodMk measurable_id)
  have hshift : Measurable fun A : Matrix m n 𝕜 ↦ Aᴴ * A + (lam : 𝕜) • (1 : Matrix n n 𝕜) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ (Matrix.measurable_apply.comp hgram).add measurable_const
  exact TauCeti.measurable_matrix_mul.comp
    ((TauCeti.measurable_matrix_inv.comp hshift).prodMk measurable_conjTranspose)

/-- Borel measurability of the Moore–Penrose pseudoinverse over `[RCLike 𝕜]`. -/
@[fun_prop]
theorem measurable_matrix_pinv {m n : Type*} [Fintype m] [Fintype n] :
    Measurable (Matrix.pinv : Matrix m n 𝕜 → Matrix n m 𝕜) := by
  classical
  refine Measurable.of_eval_matrix _ fun i j ↦ measurable_of_tendsto_metrizable
    (f := fun (k : ℕ) (A : Matrix m n 𝕜) ↦ A.tikhonovMatrix (1 / ((k : ℝ) + 1)) i j)
    (fun k ↦ Matrix.measurable_apply.comp (measurable_tikhonovMatrix_rclike (1 / ((k : ℝ) + 1))))
    (tendsto_pi_nhds.mpr fun A ↦ ?_)
  have hseq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity))
  exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp
    (A.tendsto_tikhonovMatrix_nhdsWithin_zero.comp hseq)

private def firstNormalizedColAux {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) :
    List (Fin n) → (Fin n → 𝕜)
  | [] => 0
  | t :: ts =>
    let nv : ℝ := Real.sqrt (∑ i : Fin n, ‖M i t‖ ^ 2)
    if nv = 0 then firstNormalizedColAux M ts else fun i ↦ ((nv⁻¹ : ℝ) : 𝕜) * M i t

private def firstNormalizedCol {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) : Fin n → 𝕜 :=
  firstNormalizedColAux M (List.finRange n)

private lemma measurable_firstNormalizedColAux {n : ℕ} :
    ∀ l : List (Fin n), Measurable fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ firstNormalizedColAux M l
  | [] => measurable_const
  | t :: ts => by
    have hnv : Measurable fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ Real.sqrt (∑ i : Fin n, ‖M i t‖ ^ 2) :=
      Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        (Matrix.measurable_apply (i := i) (j := t)).norm.pow_const 2)
    exact Measurable.ite ((isClosed_singleton (x := (0 : ℝ))).measurableSet.preimage hnv)
      (measurable_firstNormalizedColAux ts)
      (measurable_pi_iff.mpr fun i ↦ (RCLike.continuous_ofReal.measurable.comp hnv.inv).mul
        (Matrix.measurable_apply (i := i) (j := t)))

private lemma firstNormalizedColAux_exists {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) :
    ∀ l : List (Fin n), (∃ t ∈ l, ∃ i : Fin n, M i t ≠ 0) →
      ∃ (t₀ : Fin n) (nv : ℝ), 0 < nv ∧ nv ^ 2 = ∑ i : Fin n, ‖M i t₀‖ ^ 2 ∧
        firstNormalizedColAux M l = fun i ↦ ((nv⁻¹ : ℝ) : 𝕜) * M i t₀
  | [], ⟨_, hmem, _⟩ => False.elim (List.not_mem_nil hmem)
  | t :: ts, hex => by
    have hS_nn : 0 ≤ ∑ i : Fin n, ‖M i t‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simp only [firstNormalizedColAux]; split_ifs with hnv
    · rcases hex with ⟨t', ht', i₀, hne⟩
      rcases List.mem_cons.mp ht' with rfl | hts
      · exfalso
        have hS0 := le_antisymm (Real.sqrt_eq_zero'.mp hnv) hS_nn
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hS0 i₀
          (Finset.mem_univ i₀)
        exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hi0))
      · exact firstNormalizedColAux_exists M ts ⟨t', hts, i₀, hne⟩
    · exact ⟨t, _, lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hnv), Real.sq_sqrt hS_nn, rfl⟩

private lemma firstNormalizedCol_spec {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜}
    (hIdem : M * M = M) (hne : M ≠ 0) :
    dotProduct (star (firstNormalizedCol M)) (firstNormalizedCol M) = 1 ∧
      M *ᵥ firstNormalizedCol M = firstNormalizedCol M := by
  have hex : ∃ t ∈ List.finRange n, ∃ i : Fin n, M i t ≠ 0 := by
    by_contra h; push Not at h; exact hne (Matrix.ext fun i t ↦ h t (List.mem_finRange t) i)
  obtain ⟨t₀, nv, hnv_pos, hnv_sq, hq⟩ := firstNormalizedColAux_exists M (List.finRange n) hex
  change dotProduct (star (firstNormalizedColAux M (List.finRange n)))
      (firstNormalizedColAux M (List.finRange n)) = 1 ∧
    M *ᵥ firstNormalizedColAux M (List.finRange n) = firstNormalizedColAux M (List.finRange n)
  rw [hq]; refine ⟨?_, ?_⟩
  · simp only [dotProduct, Pi.star_apply, star_mul', RCLike.star_def, RCLike.conj_ofReal]
    have hterm (i : Fin n) : ((nv⁻¹ : ℝ) : 𝕜) * conj (M i t₀) * (((nv⁻¹ : ℝ) : 𝕜) * M i t₀) =
        (((nv⁻¹ ^ 2 * ‖M i t₀‖ ^ 2 : ℝ)) : 𝕜) := by
      have hc : conj (M i t₀) * M i t₀ = ((‖M i t₀‖ ^ 2 : ℝ) : 𝕜) := by
        simpa [RCLike.ofReal_pow] using RCLike.conj_mul (M i t₀)
      calc ((nv⁻¹ : ℝ) : 𝕜) * conj (M i t₀) * (((nv⁻¹ : ℝ) : 𝕜) * M i t₀)
          = ((nv⁻¹ : ℝ) : 𝕜) * ((nv⁻¹ : ℝ) : 𝕜) * (conj (M i t₀) * M i t₀) := by ring
        _ = (((nv⁻¹ ^ 2 * ‖M i t₀‖ ^ 2 : ℝ)) : 𝕜) := by rw [hc]; push_cast; ring
    simp_rw [hterm, ← RCLike.ofReal_sum, ← Finset.mul_sum, ← hnv_sq]
    exact_mod_cast (by field_simp [hnv_pos.ne'] : nv⁻¹ ^ 2 * nv ^ 2 = 1)
  · have hcol : (fun i : Fin n ↦ M i t₀) = M *ᵥ Pi.single t₀ 1 := by
      ext i; simp
    have hMcol : M *ᵥ (fun i : Fin n ↦ M i t₀) = fun i : Fin n ↦ M i t₀ := by
      rw [hcol, Matrix.mulVec_mulVec, hIdem]
    exact (Matrix.mulVec_smul M ((nv⁻¹ : ℝ) : 𝕜) (fun i ↦ M i t₀)).trans (congrArg _ hMcol)

private def appendCol {n j : ℕ} (Q : Matrix (Fin n) (Fin j) 𝕜) (q : Fin n → 𝕜) :
    Matrix (Fin n) (Fin (j + 1)) 𝕜 :=
  Matrix.of fun i c ↦ if h : c.1 < j then Q i ⟨c.1, h⟩ else q i

private lemma measurable_appendCol {n j : ℕ} :
    Measurable fun x : Matrix (Fin n) (Fin j) 𝕜 × (Fin n → 𝕜) ↦ appendCol x.1 x.2 := by
  refine Measurable.of_eval_matrix _ fun i c ↦ ?_
  simp only [appendCol, Matrix.of_apply]; by_cases hc : c.1 < j <;> simp only [hc, ↓reduceDIte]
  · exact (Matrix.measurable_apply (i := i) (j := (⟨c.1, hc⟩ : Fin j))).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

private lemma isOrthonormalCols_appendCol {n j : ℕ} {Q : Matrix (Fin n) (Fin j) 𝕜}
    {q : Fin n → 𝕜} (hQ : IsOrthonormalCols Q) (hq_norm : dotProduct (star q) q = 1)
    (hQq : Qᴴ *ᵥ q = 0) : IsOrthonormalCols (appendCol Q q) := by
  rw [isOrthonormalCols_iff]; ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, appendCol, Matrix.of_apply,
    Matrix.one_apply]
  by_cases ha : a.1 < j <;> by_cases hb : b.1 < j
  · simp only [ha, hb, ↓reduceDIte]
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
      congrArg (fun M ↦ M ⟨a.1, ha⟩ ⟨b.1, hb⟩) (isOrthonormalCols_iff.mp hQ)
  · simpa [ha, hb, show a ≠ b from fun h ↦ hb (h ▸ ha), Matrix.mulVec, dotProduct] using
      congrFun hQq ⟨a.1, ha⟩
  · simpa [ha, hb, show a ≠ b from fun h ↦ ha (h ▸ hb), Matrix.mulVec, dotProduct, mul_comm] using
      congrArg star (congrFun hQq ⟨b.1, hb⟩)
  · simpa [ha, hb, show a = b from Fin.ext (by omega), dotProduct] using hq_norm

private lemma mul_appendCol {m n j : ℕ} (P : Matrix (Fin m) (Fin n) 𝕜)
    (Q : Matrix (Fin n) (Fin j) 𝕜) (q : Fin n → 𝕜) :
    P * appendCol Q q = appendCol (P * Q) (P *ᵥ q) := by
  ext i c; simp only [Matrix.mul_apply, appendCol, Matrix.of_apply, Matrix.mulVec, dotProduct]
  split_ifs <;> rfl

private lemma appendCol_mul_conjTranspose {n j : ℕ} (Q : Matrix (Fin n) (Fin j) 𝕜) (q : Fin n → 𝕜) :
    appendCol Q q * (appendCol Q q)ᴴ = Q * Qᴴ + Matrix.vecMulVec q (star q) := by
  ext i₁ i₂; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, appendCol, Matrix.of_apply,
    Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_irrefl]

private def twoProjColsFin {n : ℕ} (P₁ P₂ : Matrix (Fin n) (Fin n) 𝕜) :
    (r : ℕ) → Matrix (Fin n) (Fin r) 𝕜
  | 0 => 0
  | j + 1 =>
    let Q := twoProjColsFin P₁ P₂ j
    let A := P₁ - (P₁ * Q) * (P₁ * Q)ᴴ
    appendCol Q (if A = 0 then firstNormalizedCol (P₂ - Q * Qᴴ) else firstNormalizedCol A)

private lemma measurable_twoProjColsFin {n : ℕ} :
    ∀ r : ℕ, Measurable fun x : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜 ↦
      twoProjColsFin x.1 x.2 r
  | 0 => measurable_const
  | j + 1 => by
    have hQ := measurable_twoProjColsFin (n := n) j
    have hPQ := TauCeti.measurable_matrix_mul.comp (measurable_fst.prodMk hQ)
    have hPQ2 := TauCeti.measurable_matrix_mul.comp (hPQ.prodMk (measurable_conjTranspose.comp hPQ))
    have hA : Measurable fun x : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜 ↦
        x.1 - (x.1 * twoProjColsFin x.1 x.2 j) * (x.1 * twoProjColsFin x.1 x.2 j)ᴴ :=
      Measurable.of_eval_matrix _ fun _ _ ↦
        (Matrix.measurable_apply.comp measurable_fst).sub (Matrix.measurable_apply.comp hPQ2)
    have hQQ := TauCeti.measurable_matrix_mul.comp (hQ.prodMk (measurable_conjTranspose.comp hQ))
    have hB : Measurable fun x : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜 ↦
        x.2 - twoProjColsFin x.1 x.2 j * (twoProjColsFin x.1 x.2 j)ᴴ :=
      Measurable.of_eval_matrix _ fun _ _ ↦
        (Matrix.measurable_apply.comp measurable_snd).sub (Matrix.measurable_apply.comp hQQ)
    have hset :=
      (isClosed_singleton (x := (0 : Matrix (Fin n) (Fin n) 𝕜))).measurableSet.preimage hA
    exact measurable_appendCol.comp (hQ.prodMk (Measurable.ite hset
      ((measurable_firstNormalizedColAux (List.finRange n)).comp hB)
      ((measurable_firstNormalizedColAux (List.finRange n)).comp hA)))

private lemma residual_proj_idem {m : Type*} [Fintype m] {r : Type*} [Fintype r] [DecidableEq r]
    {P : Matrix m m 𝕜} {Q : Matrix m r 𝕜} (hPh : P.IsHermitian) (hPi : P * P = P)
    (hQ : IsOrthonormalCols Q) (hPQ : P * Q = Q) :
    (P - Q * Qᴴ).IsHermitian ∧ (P - Q * Qᴴ) * (P - Q * Qᴴ) = P - Q * Qᴴ := by
  have hQP : Qᴴ * P = Qᴴ := by rw [← hPh.eq, ← Matrix.conjTranspose_mul, hPQ]
  refine ⟨hPh.sub (Matrix.isHermitian_mul_conjTranspose_self Q), ?_⟩
  calc (P - Q * Qᴴ) * (P - Q * Qᴴ)
      = P * P - (P * Q) * Qᴴ - Q * (Qᴴ * P) + Q * (Qᴴ * Q) * Qᴴ := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    _ = P - Q * Qᴴ := by rw [hPi, hPQ, hQP, isOrthonormalCols_iff.mp hQ, Matrix.mul_one]; abel

private lemma residual_proj_ne_zero {n j : ℕ} {P : Matrix (Fin n) (Fin n) 𝕜}
    (Q : Matrix (Fin n) (Fin j) 𝕜) (hj : j < P.rank) : P - Q * Qᴴ ≠ 0 := fun h0 ↦ by
  have hr : P.rank ≤ j := by
    rw [sub_eq_zero.mp h0]
    exact (Matrix.rank_mul_le_left Q Qᴴ).trans (Q.rank_le_card_width.trans_eq (Fintype.card_fin j))
  omega

private lemma proj_eq_mul_conjTranspose_of_rank {n r : ℕ} {P : Matrix (Fin n) (Fin n) 𝕜}
    {Q : Matrix (Fin n) (Fin r) 𝕜} (hPh : P.IsHermitian) (hPi : P * P = P)
    (hQ : IsOrthonormalCols Q) (hPQ : P * Q = Q) (hr : P.rank = r) : P = Q * Qᴴ := by
  set B : Matrix (Fin n) (Fin n) 𝕜 := P - Q * Qᴴ
  obtain ⟨_, hBi⟩ := residual_proj_idem hPh hPi hQ hPQ
  have hBQ : B * Q = 0 := by
    simp only [B, Matrix.sub_mul, hPQ, Matrix.mul_assoc, isOrthonormalCols_iff.mp hQ,
      Matrix.mul_one, sub_self]
  have hdisj : Disjoint (LinearMap.range B.mulVecLin) (LinearMap.range Q.mulVecLin) := by
    rw [Submodule.disjoint_def]; rintro x ⟨u, rfl⟩ ⟨v, hv⟩
    change B *ᵥ u = 0; change Q *ᵥ v = B *ᵥ u at hv
    have hBBu : B *ᵥ (B *ᵥ u) = B *ᵥ u := by rw [Matrix.mulVec_mulVec, hBi]
    rw [← hBBu, ← hv, Matrix.mulVec_mulVec, hBQ, Matrix.zero_mulVec]
  have hsup_le : LinearMap.range B.mulVecLin ⊔ LinearMap.range Q.mulVecLin ≤
      LinearMap.range P.mulVecLin := sup_le
    (by rintro _ ⟨u, rfl⟩; refine ⟨u - Q *ᵥ (Qᴴ *ᵥ u), ?_⟩
        change P *ᵥ (u - Q *ᵥ (Qᴴ *ᵥ u)) = B *ᵥ u; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPQ]
        simp only [B, Matrix.sub_mulVec, Matrix.mulVec_mulVec])
    (by rintro _ ⟨v, rfl⟩; refine ⟨Q *ᵥ v, ?_⟩
        change P *ᵥ (Q *ᵥ v) = Q *ᵥ v; rw [Matrix.mulVec_mulVec, hPQ])
  have hQ_inj : Function.Injective Q.mulVecLin := fun x y hxy ↦ by
    simpa [Matrix.mulVec_mulVec, isOrthonormalCols_iff.mp hQ] using congrArg (Qᴴ *ᵥ ·) hxy
  have hQ_rank : Module.finrank 𝕜 (LinearMap.range Q.mulVecLin) = r := by
    rw [LinearMap.finrank_range_of_inj hQ_inj, Module.finrank_pi, Fintype.card_fin]
  have hinf : Module.finrank 𝕜 ↥(LinearMap.range B.mulVecLin ⊓ LinearMap.range Q.mulVecLin) = 0 :=
    Submodule.finrank_eq_zero.mpr hdisj.eq_bot
  have hsup_rank := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range B.mulVecLin) (LinearMap.range Q.mulVecLin)
  rw [hinf, add_zero, hQ_rank] at hsup_rank
  have hle_P : Module.finrank 𝕜 ↥(LinearMap.range B.mulVecLin ⊔ LinearMap.range Q.mulVecLin) ≤ r :=
    (Submodule.finrank_mono hsup_le).trans (by rw [← Matrix.rank, hr])
  have hB_bot : LinearMap.range B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine sub_eq_zero.mp (show B = 0 from Matrix.ext fun i j ↦ ?_)
  have hmem : B.mulVecLin (Pi.single j 1) ∈ LinearMap.range B.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hB_bot, Submodule.mem_bot] at hmem
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using congrFun hmem i

private lemma twoProjColsFin_spec {n : ℕ} {P₁ P₂ : Matrix (Fin n) (Fin n) 𝕜}
    (hP₁h : P₁.IsHermitian) (hP₁i : P₁ * P₁ = P₁) (hP₂h : P₂.IsHermitian) (hP₂i : P₂ * P₂ = P₂)
    (h21 : P₂ * P₁ = P₁) {k : ℕ} (hk₁ : P₁.rank ≤ k) (hk₂ : k ≤ P₂.rank) :
    let Q := twoProjColsFin P₁ P₂ k
    IsOrthonormalCols Q ∧ P₂ * Q = Q ∧ P₁ * (Q * Qᴴ) = P₁ := by
  have h12 : P₁ * P₂ = P₁ := by simpa [hP₁h.eq, hP₂h.eq] using congrArg Matrix.conjTranspose h21
  have hlow : ∀ {j : ℕ}, j ≤ P₁.rank →
      IsOrthonormalCols (twoProjColsFin P₁ P₂ j) ∧
        P₁ * twoProjColsFin P₁ P₂ j = twoProjColsFin P₁ P₂ j ∧
        P₂ * twoProjColsFin P₁ P₂ j = twoProjColsFin P₁ P₂ j := by
    intro j; induction j with
    | zero => exact fun _ ↦ ⟨by ext i; exact Fin.elim0 i, by simp [twoProjColsFin],
        by simp [twoProjColsFin]⟩
    | succ j ih =>
      intro hj; obtain ⟨hQ, hP₁Q, hP₂Q⟩ := ih (Nat.le_of_succ_le hj)
      set Q := twoProjColsFin P₁ P₂ j
      have hA_eq : P₁ - (P₁ * Q) * (P₁ * Q)ᴴ = P₁ - Q * Qᴴ := by rw [hP₁Q]
      set A := P₁ - Q * Qᴴ
      have hAne : A ≠ 0 := residual_proj_ne_zero Q (by omega)
      obtain ⟨hq_norm, hAq⟩ := firstNormalizedCol_spec
        (residual_proj_idem hP₁h hP₁i hQ hP₁Q).2 hAne
      set q := firstNormalizedCol A
      have hQP₁ : Qᴴ * P₁ = Qᴴ := by rw [← hP₁h.eq, ← Matrix.conjTranspose_mul, hP₁Q]
      have hQq : Qᴴ *ᵥ q = 0 := by
        rw [← hAq, Matrix.mulVec_mulVec, Matrix.mul_sub, hQP₁, ← Matrix.mul_assoc,
          isOrthonormalCols_iff.mp hQ, Matrix.one_mul, sub_self, Matrix.zero_mulVec]
      have hP₁q : P₁ *ᵥ q = q := by
        have hexp : A *ᵥ q = P₁ *ᵥ q - Q *ᵥ (Qᴴ *ᵥ q) := by
          simp only [A, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
        rw [hAq, hQq, Matrix.mulVec_zero, sub_zero] at hexp; exact hexp.symm
      have hstep : twoProjColsFin P₁ P₂ (j + 1) = appendCol Q q := by
        simp only [twoProjColsFin, Q, hA_eq, A, q, hAne, ↓reduceIte]
      rw [hstep]
      exact ⟨isOrthonormalCols_appendCol hQ hq_norm hQq, by rw [mul_appendCol, hP₁Q, hP₁q],
        by rw [mul_appendCol, hP₂Q, ← hP₁q, Matrix.mulVec_mulVec, h21, hP₁q]⟩
  have hhigh : ∀ {m : ℕ}, P₁.rank ≤ m → m ≤ k →
      let Q := twoProjColsFin P₁ P₂ m
      IsOrthonormalCols Q ∧ P₂ * Q = Q ∧ (P₁ * Q) * (P₁ * Q)ᴴ = P₁ ∧ P₁ * (Q * Qᴴ) = P₁ := by
    intro m hm₁; induction hm₁ with
    | refl =>
      intro _; obtain ⟨hQ, hP₁Q, hP₂Q⟩ := hlow le_rfl
      have hP₁_eq := proj_eq_mul_conjTranspose_of_rank hP₁h hP₁i hQ hP₁Q rfl
      exact ⟨hQ, hP₂Q, by rw [hP₁Q, ← hP₁_eq], by rw [← hP₁_eq, hP₁i]⟩
    | @step j _ ih =>
      intro hjk; obtain ⟨hQ, hP₂Q, hPQ_proj, hP₁_QQ⟩ := ih (Nat.le_of_succ_le hjk)
      set Q := twoProjColsFin P₁ P₂ j
      have hA0 : P₁ - (P₁ * Q) * (P₁ * Q)ᴴ = 0 := sub_eq_zero.mpr hPQ_proj.symm
      set B := P₂ - Q * Qᴴ
      have hBne : B ≠ 0 := residual_proj_ne_zero Q (by omega)
      obtain ⟨hq_norm, hBq⟩ := firstNormalizedCol_spec
        (residual_proj_idem hP₂h hP₂i hQ hP₂Q).2 hBne
      set q := firstNormalizedCol B
      have hQP₂ : Qᴴ * P₂ = Qᴴ := by rw [← hP₂h.eq, ← Matrix.conjTranspose_mul, hP₂Q]
      have hQq : Qᴴ *ᵥ q = 0 := by
        rw [← hBq, Matrix.mulVec_mulVec, Matrix.mul_sub, hQP₂, ← Matrix.mul_assoc,
          isOrthonormalCols_iff.mp hQ, Matrix.one_mul, sub_self, Matrix.zero_mulVec]
      have hP₂q : P₂ *ᵥ q = q := by
        have hexp : B *ᵥ q = P₂ *ᵥ q - Q *ᵥ (Qᴴ *ᵥ q) := by
          simp only [B, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
        rw [hBq, hQq, Matrix.mulVec_zero, sub_zero] at hexp; exact hexp.symm
      have hP₁q : P₁ *ᵥ q = 0 := by
        rw [← hBq, Matrix.mulVec_mulVec, Matrix.mul_sub, h12, hP₁_QQ, sub_self, Matrix.zero_mulVec]
      have hstep : twoProjColsFin P₁ P₂ (j + 1) = appendCol Q q := by
        simp only [twoProjColsFin, Q, hA0, ↓reduceIte, B, q]
      rw [hstep]
      refine ⟨isOrthonormalCols_appendCol hQ hq_norm hQq,
        by rw [mul_appendCol, hP₂Q, hP₂q], ?_, ?_⟩
      · rw [mul_appendCol, hP₁q, appendCol_mul_conjTranspose, hPQ_proj]
        have hz : Matrix.vecMulVec (0 : Fin n → 𝕜) (star (0 : Fin n → 𝕜)) = 0 := by ext; simp
        rw [hz, add_zero]
      · rw [appendCol_mul_conjTranspose, Matrix.mul_add, hP₁_QQ]
        have hzero : P₁ * Matrix.vecMulVec q (star q) = 0 := by
          ext i₁ i₂; have hi₁ := congrFun hP₁q i₁
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi₁
          calc ∑ a : Fin n, P₁ i₁ a * (q a * star (q i₂))
              = (∑ a : Fin n, P₁ i₁ a * q a) * star (q i₂) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = 0 := by rw [hi₁, zero_mul]
        rw [hzero, add_zero]
  obtain ⟨h1, h2, _, h4⟩ := hhigh hk₁ le_rfl; exact ⟨h1, h2, h4⟩

private def twoProjCols {m : Type*} [Fintype m] (P₁ P₂ : Matrix m m 𝕜) (r : ℕ) :
    Matrix m (Fin r) 𝕜 :=
  let e := Fintype.equivFin m
  (twoProjColsFin (P₁.submatrix e.symm e.symm) (P₂.submatrix e.symm e.symm) r).submatrix e id

private lemma measurable_twoProjCols {m : Type*} [Fintype m] (r : ℕ) :
    Measurable fun x : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ twoProjCols x.1 x.2 r := by
  let e := Fintype.equivFin m
  have h1 : Measurable fun x : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ x.1.submatrix e.symm e.symm :=
    Measurable.of_eval_matrix _ fun i j ↦
      (Matrix.measurable_apply (i := e.symm i) (j := e.symm j)).comp measurable_fst
  have h2 : Measurable fun x : Matrix m m 𝕜 × Matrix m m 𝕜 ↦ x.2.submatrix e.symm e.symm :=
    Measurable.of_eval_matrix _ fun i j ↦
      (Matrix.measurable_apply (i := e.symm i) (j := e.symm j)).comp measurable_snd
  have htwo := (measurable_twoProjColsFin r).comp (h1.prodMk h2)
  exact Measurable.of_eval_matrix _ fun i j ↦
    (Matrix.measurable_apply (i := e i) (j := j)).comp htwo

private lemma twoProjCols_spec {m : Type*} [Fintype m]
    {P₁ P₂ : Matrix m m 𝕜} (hP₁h : P₁.IsHermitian) (hP₁i : P₁ * P₁ = P₁)
    (hP₂h : P₂.IsHermitian) (hP₂i : P₂ * P₂ = P₂)
    (h21 : P₂ * P₁ = P₁) {k : ℕ} (hk₁ : P₁.rank ≤ k) (hk₂ : k ≤ P₂.rank) :
    let Q := twoProjCols P₁ P₂ k
    IsOrthonormalCols Q ∧ P₂ * Q = Q ∧ P₁ * (Q * Qᴴ) = P₁ := by
  classical
  let e := Fintype.equivFin m
  have hP₁h' : (P₁.submatrix e.symm e.symm).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, hP₁h.eq]
  have hP₁i' : P₁.submatrix e.symm e.symm * P₁.submatrix e.symm e.symm =
      P₁.submatrix e.symm e.symm := by rw [Matrix.submatrix_mul_equiv, hP₁i]
  have hP₂h' : (P₂.submatrix e.symm e.symm).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, hP₂h.eq]
  have hP₂i' : P₂.submatrix e.symm e.symm * P₂.submatrix e.symm e.symm =
      P₂.submatrix e.symm e.symm := by rw [Matrix.submatrix_mul_equiv, hP₂i]
  have h21' : P₂.submatrix e.symm e.symm * P₁.submatrix e.symm e.symm =
      P₁.submatrix e.symm e.symm := by rw [Matrix.submatrix_mul_equiv, h21]
  have hk₁' : (P₁.submatrix e.symm e.symm).rank ≤ k := by rwa [P₁.rank_submatrix e.symm e.symm]
  have hk₂' : k ≤ (P₂.submatrix e.symm e.symm).rank := by rwa [P₂.rank_submatrix e.symm e.symm]
  obtain ⟨hQ, hP₂Q, hP₁QQ⟩ := twoProjColsFin_spec hP₁h' hP₁i' hP₂h' hP₂i' h21' hk₁' hk₂'
  refine ⟨hQ.submatrix_equiv e (Equiv.refl _), ?_, ?_⟩
  · have hp : (P₂.submatrix e.symm e.symm).submatrix e e = P₂ := by simp
    calc P₂ * twoProjCols P₁ P₂ k
        = (P₂.submatrix e.symm e.symm).submatrix e e *
            (twoProjColsFin (P₁.submatrix e.symm e.symm)
              (P₂.submatrix e.symm e.symm) k).submatrix e (Equiv.refl _) := by rw [hp]; rfl
      _ = twoProjCols P₁ P₂ k := by rw [Matrix.submatrix_mul_equiv, hP₂Q]; rfl
  · have hp : (P₁.submatrix e.symm e.symm).submatrix e e = P₁ := by simp
    have hQQ : twoProjCols P₁ P₂ k * (twoProjCols P₁ P₂ k)ᴴ =
        (twoProjColsFin (P₁.submatrix e.symm e.symm) (P₂.submatrix e.symm e.symm) k *
          (twoProjColsFin (P₁.submatrix e.symm e.symm)
            (P₂.submatrix e.symm e.symm) k)ᴴ).submatrix e e := by
      rw [twoProjCols, Matrix.conjTranspose_submatrix]
      change (twoProjColsFin _ _ k).submatrix e (Equiv.refl _) *
        ((twoProjColsFin _ _ k)ᴴ).submatrix (Equiv.refl _) e = _; rw [Matrix.submatrix_mul_equiv]
    calc P₁ * (twoProjCols P₁ P₂ k * (twoProjCols P₁ P₂ k)ᴴ)
        = (P₁.submatrix e.symm e.symm).submatrix e e *
            (twoProjColsFin (P₁.submatrix e.symm e.symm) (P₂.submatrix e.symm e.symm) k *
              (twoProjColsFin (P₁.submatrix e.symm e.symm)
                (P₂.submatrix e.symm e.symm) k)ᴴ).submatrix e e := by rw [hp, hQQ]
      _ = P₁ := by rw [Matrix.submatrix_mul_equiv, hP₁QQ, hp]

private lemma singleProjCols_spec {m : Type*} [Fintype m]
    {P : Matrix m m 𝕜} (hPh : P.IsHermitian) (hPi : P * P = P) {r : ℕ} (hr : r ≤ P.rank) :
    IsOrthonormalCols (twoProjCols 0 P r) ∧ P * twoProjCols 0 P r = twoProjCols 0 P r := by
  obtain ⟨h1, h2, _⟩ := twoProjCols_spec Matrix.isHermitian_zero (Matrix.zero_mul 0)
    hPh hPi (Matrix.mul_zero P) (by simp) hr
  exact ⟨h1, h2⟩

/-- Borel-measurable extractor producing `r` orthonormal columns in the nullspace of `G`
whenever `Fintype.card m + r ≤ Fintype.card s`. -/
def orthonormalNullCols {m s : Type*} [Fintype m] [Fintype s] [DecidableEq s]
    (G : Matrix m s 𝕜) (r : ℕ) : Matrix s (Fin r) 𝕜 := twoProjCols 0 (1 - G.pinv * G) r

@[fun_prop]
theorem measurable_orthonormalNullCols {m s : Type*} [Fintype m] [Fintype s] [DecidableEq s]
    (r : ℕ) : Measurable fun G : Matrix m s 𝕜 ↦ orthonormalNullCols G r := by
  have hPG := TauCeti.measurable_matrix_mul.comp
    ((measurable_matrix_pinv (m := m) (n := s) (𝕜 := 𝕜)).prodMk measurable_id)
  have hP : Measurable fun G : Matrix m s 𝕜 ↦ (1 : Matrix s s 𝕜) - G.pinv * G :=
    Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.sub (Matrix.measurable_apply.comp hPG)
  exact (measurable_twoProjCols r).comp
    ((measurable_const : Measurable fun _ : Matrix m s 𝕜 ↦ (0 : Matrix s s 𝕜)).prodMk hP)

private lemma nullProjector_spec {m s : Type*} [Fintype m] [Fintype s] [DecidableEq s]
    (G : Matrix m s 𝕜) {r : ℕ} (hr : Fintype.card m + r ≤ Fintype.card s) :
    IsOrthonormalCols (orthonormalNullCols G r) ∧
      (1 - G.pinv * G) * orthonormalNullCols G r = orthonormalNullCols G r := by
  set P : Matrix s s 𝕜 := 1 - G.pinv * G
  have hPGi : (G.pinv * G) * (G.pinv * G) = G.pinv * G := by
    rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  have hPi : P * P = P := by
    calc (1 - G.pinv * G) * (1 - G.pinv * G)
        = 1 - G.pinv * G - G.pinv * G + (G.pinv * G) * (G.pinv * G) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]; abel
      _ = 1 - G.pinv * G := by rw [hPGi]; abel
  have hrank_sum : Fintype.card s ≤ P.rank + (G.pinv * G).rank := by
    have h1 : (1 : Matrix s s 𝕜) = P + G.pinv * G := by simp [P]
    have hadd := rank_add_le_matrix P (G.pinv * G); rwa [← h1, Matrix.rank_one] at hadd
  have hrank_G := (Matrix.rank_mul_le_right G.pinv G).trans G.rank_le_card_height
  exact singleProjCols_spec (Matrix.isHermitian_one.sub (Matrix.isHermitian_pinv_mul G))
    hPi (show r ≤ P.rank by omega)

theorem isOrthonormalCols_orthonormalNullCols {m s : Type*} [Fintype m]
    [Fintype s] [DecidableEq s] {G : Matrix m s 𝕜} {r : ℕ}
    (hr : Fintype.card m + r ≤ Fintype.card s) :
    IsOrthonormalCols (orthonormalNullCols G r) := (nullProjector_spec G hr).1

theorem mul_orthonormalNullCols_eq_zero {m s : Type*} [Fintype m] [Fintype s] [DecidableEq s]
    {G : Matrix m s 𝕜} {r : ℕ} (hr : Fintype.card m + r ≤ Fintype.card s) :
    G * orthonormalNullCols G r = 0 := by
  rw [← (nullProjector_spec G hr).2, ← Matrix.mul_assoc]
  have hGP : G * (1 - G.pinv * G) = 0 := by
    simp only [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self,
      sub_self]
  rw [hGP, Matrix.zero_mul]

/-- Borel-measurable extractor producing `Fintype.card m` columns spanning `range(Gᴴ)`,
orthonormal whenever `(G * Gᴴ).PosDef`. -/
def orthonormalRangeCols {m s : Type*} [Fintype m] [DecidableEq m] [Fintype s]
    (G : Matrix m s 𝕜) : Matrix s (Fin (Fintype.card m)) 𝕜 :=
  (Gᴴ * (cfc Real.sqrt (G * Gᴴ))⁻¹).submatrix id (Fintype.equivFin m).symm

theorem orthonormalRangeCols_def {m s : Type*} [Fintype m] [DecidableEq m] [Fintype s]
    (G : Matrix m s 𝕜) : orthonormalRangeCols G =
      (Gᴴ * (cfc Real.sqrt (G * Gᴴ))⁻¹).submatrix id (Fintype.equivFin m).symm := (rfl)

@[fun_prop]
theorem measurable_orthonormalRangeCols {m s : Type*} [Fintype m] [DecidableEq m] [Fintype s] :
    Measurable (orthonormalRangeCols : Matrix m s 𝕜 → Matrix s (Fin (Fintype.card m)) 𝕜) := by
  have hgram : Measurable fun G : Matrix m s 𝕜 ↦ G * Gᴴ :=
    TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_conjTranspose)
  have hsqrt := (TauCeti.measurable_matrix_cfc Real.continuous_sqrt).comp hgram
  have hprod := TauCeti.measurable_matrix_mul.comp
    (measurable_conjTranspose.prodMk (TauCeti.measurable_matrix_inv.comp hsqrt))
  exact Measurable.of_eval_matrix _ fun i j ↦
    (Matrix.measurable_apply (i := i) (j := (Fintype.equivFin m).symm j)).comp hprod

private lemma cfc_sqrt_gram_props {m s : Type*} [Fintype m] [DecidableEq m] [Fintype s]
    {G : Matrix m s 𝕜} (hG : (G * Gᴴ).PosDef) :
    let S : Matrix m m 𝕜 := cfc Real.sqrt (G * Gᴴ)
    S * S = G * Gᴴ ∧ IsUnit S.det ∧ (S⁻¹)ᴴ = S⁻¹ := by
  let A : Matrix m m 𝕜 := G * Gᴴ
  have hA : A.IsHermitian := hG.isHermitian
  set S : Matrix m m 𝕜 := cfc Real.sqrt A
  have hS_herm : Sᴴ = S :=
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.sqrt A)).eq
  have hS_sq : S * S = A := by
    let U : Matrix m m 𝕜 := hA.eigenvectorUnitary
    have hUtU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hS_eq : S = U * Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hA.eigenvalues) * Uᴴ := by
      simpa [S, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, U,
        Matrix.star_eq_conjTranspose] using hA.cfc_eq Real.sqrt
    have hA_eq : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose] using
        hA.spectral_theorem
    rw [hA_eq]
    calc S * S
        = U * Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hA.eigenvalues) * (Uᴴ * U) *
            Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hA.eigenvalues) * Uᴴ := by
              rw [hS_eq]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Uᴴ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
            refine congrArg (fun d ↦ U * Matrix.diagonal d * Uᴴ) (funext fun i ↦ ?_)
            simp only [Function.comp_apply]
            rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hG.posSemidef.eigenvalues_nonneg i)]
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hG.isUnit
  have hS_det : IsUnit S.det := by
    rw [isUnit_iff_ne_zero] at hA_det ⊢
    intro h0; apply hA_det; rw [← hS_sq, Matrix.det_mul, h0, zero_mul]
  exact ⟨hS_sq, hS_det, by rw [Matrix.conjTranspose_nonsing_inv, hS_herm]⟩

theorem isOrthonormalCols_orthonormalRangeCols {m s : Type*} [Fintype m] [DecidableEq m]
    [Fintype s] {G : Matrix m s 𝕜} (hG : (G * Gᴴ).PosDef) :
    IsOrthonormalCols (orthonormalRangeCols G) := by
  obtain ⟨hS_sq, hS_det, hS_inv_herm⟩ := cfc_sqrt_gram_props hG
  set S : Matrix m m 𝕜 := cfc Real.sqrt (G * Gᴴ)
  have hcore : IsOrthonormalCols (Gᴴ * S⁻¹) := by
    rw [isOrthonormalCols_iff, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hS_inv_herm]
    calc S⁻¹ * G * (Gᴴ * S⁻¹) = (S⁻¹ * S) * (S * S⁻¹) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc G, ← hS_sq]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul S hS_det, Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
  exact hcore.submatrix_equiv (Equiv.refl _) (Fintype.equivFin m).symm

theorem conjTranspose_mul_orthonormalRangeCols_eq_zero {m s l : Type*} [Fintype m] [DecidableEq m]
    [Fintype s] {G : Matrix m s 𝕜} {K : Matrix s l 𝕜} (hGK : G * K = 0) :
    Kᴴ * orthonormalRangeCols G = 0 := by
  have hKG : Kᴴ * Gᴴ = 0 := by rw [← Matrix.conjTranspose_mul, hGK, Matrix.conjTranspose_zero]
  have h0 : Kᴴ * (Gᴴ * (cfc Real.sqrt (G * Gᴴ))⁻¹) = 0 := by
    rw [← Matrix.mul_assoc, hKG, Matrix.zero_mul]
  ext i j
  simpa [orthonormalRangeCols, Matrix.mul_apply] using
    congrArg (fun M ↦ M i ((Fintype.equivFin m).symm j)) h0

theorem orthonormalNullCols_conjTranspose_mul_orthonormalRangeCols {m s : Type*}
    [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s] {G : Matrix m s 𝕜} {r : ℕ}
    (hr : Fintype.card m + r ≤ Fintype.card s) :
    (orthonormalNullCols G r)ᴴ * orthonormalRangeCols G = 0 :=
  conjTranspose_mul_orthonormalRangeCols_eq_zero (mul_orthonormalNullCols_eq_zero hr)

theorem isOrthonormalCols_fromCols_null_range {m s : Type*} [Fintype m] [DecidableEq m]
    [Fintype s] [DecidableEq s] {G : Matrix m s 𝕜} {r : ℕ}
    (hr : Fintype.card m + r ≤ Fintype.card s) (hG : (G * Gᴴ).PosDef) :
    IsOrthonormalCols (Matrix.fromCols (orthonormalNullCols G r) (orthonormalRangeCols G)) :=
  (isOrthonormalCols_fromCols_iff _ _).mpr
    ⟨isOrthonormalCols_orthonormalNullCols hr,
      orthonormalNullCols_conjTranspose_mul_orthonormalRangeCols hr,
      isOrthonormalCols_orthonormalRangeCols hG⟩

theorem orthonormalRangeCols_mul_conjTranspose {m s : Type*} [Fintype m] [DecidableEq m]
    [Fintype s] {G : Matrix m s 𝕜} (hG : (G * Gᴴ).PosDef) :
    orthonormalRangeCols G * (orthonormalRangeCols G)ᴴ = G.pinv * G := by
  classical
  obtain ⟨hS_sq, hS_det, hS_inv_herm⟩ := cfc_sqrt_gram_props hG
  set S : Matrix m m 𝕜 := cfc Real.sqrt (G * Gᴴ)
  have hSS_inv : S⁻¹ * S⁻¹ = (G * Gᴴ)⁻¹ := by
    rw [← hS_sq]; refine (Matrix.inv_eq_right_inv ?_).symm
    calc (S * S) * (S⁻¹ * S⁻¹) = S * (S * S⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one, Matrix.mul_nonsing_inv S hS_det]
  have hpinv : G.pinv = Gᴴ * (G * Gᴴ)⁻¹ := Matrix.pinv_eq_of_vecMul_injective
    ((Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective G).mp hG.isUnit)
  rw [orthonormalRangeCols_def, Matrix.conjTranspose_submatrix]
  change (Gᴴ * S⁻¹).submatrix (Equiv.refl _) (Fintype.equivFin m).symm *
      ((Gᴴ * S⁻¹)ᴴ).submatrix (Fintype.equivFin m).symm (Equiv.refl _) = _
  rw [Matrix.submatrix_mul_equiv]
  change (Gᴴ * S⁻¹) * (Gᴴ * S⁻¹)ᴴ = G.pinv * G
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS_inv_herm, hpinv]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹, hSS_inv]

theorem orthonormalRangeCols_mul_conjTranspose_mul_pinv {m s : Type*} [Fintype m] [DecidableEq m]
    [Fintype s] {G : Matrix m s 𝕜} (hG : (G * Gᴴ).PosDef) :
    orthonormalRangeCols G * ((orthonormalRangeCols G)ᴴ * G.pinv) = G.pinv := by
  rw [← Matrix.mul_assoc, orthonormalRangeCols_mul_conjTranspose hG, Matrix.pinv_mul_self_mul_pinv]

theorem frobenius_norm_orthonormalRangeCols_conjTranspose_mul_pinv {m s : Type*}
    [Fintype m] [DecidableEq m] [Fintype s] {G : Matrix m s 𝕜} (hG : (G * Gᴴ).PosDef) :
    ‖(orthonormalRangeCols G)ᴴ * G.pinv‖ = ‖G.pinv‖ := by
  rw [← (isOrthonormalCols_orthonormalRangeCols hG).frobenius_norm_mul,
    orthonormalRangeCols_mul_conjTranspose_mul_pinv hG]

/-! #### Measurable Truncated Left Singular Vector Extractors -/

private def shiftedGram {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    (M : Matrix m l 𝕜) {k : ℕ} (hk_lt : k < Fintype.card m) : Matrix m m 𝕜 :=
  M * Mᴴ - (((Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ ⟨k, hk_lt⟩ : ℝ) : 𝕜) • 1

private lemma continuous_shiftedGram {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    {k : ℕ} (hk_lt : k < Fintype.card m) :
    Continuous fun M : Matrix m l 𝕜 ↦ shiftedGram M hk_lt := by
  have hH_cont : Continuous fun M : Matrix m l 𝕜 ↦
      (⟨M * Mᴴ, Matrix.isHermitian_mul_conjTranspose_self M⟩ :
        {A : Matrix m m 𝕜 // A.IsHermitian}) :=
    (continuous_id.matrix_mul (Continuous.matrix_conjTranspose continuous_id)).subtype_mk _
  have hμ_cont := RCLike.continuous_ofReal (K := 𝕜).comp ((continuous_apply ⟨k, hk_lt⟩).comp
    ((Matrix.continuous_eigenvalues₀ (n := m) (𝕜 := 𝕜)).comp hH_cont))
  have hMM_cont : Continuous fun M : Matrix m l 𝕜 ↦ M * Mᴴ :=
    continuous_id.matrix_mul (Continuous.matrix_conjTranspose continuous_id)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  exact ((continuous_apply j).comp ((continuous_apply i).comp hMM_cont)).sub
    (hμ_cont.mul continuous_const)

/-- Borel-measurable leading `k` left singular vectors of `M : Matrix m l 𝕜` (`k ≤ Fintype.card m`),
achieving the optimal Eckart–Young Frobenius tail error. -/
def topLeftSingularCols {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    (M : Matrix m l 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m) : Matrix m (Fin k) 𝕜 :=
  if hk_eq : k = Fintype.card m then
    (1 : Matrix m m 𝕜).submatrix id ((Fintype.equivFin m).symm ∘ Fin.cast hk_eq)
  else
    let H' := shiftedGram M (lt_of_le_of_ne hk hk_eq)
    twoProjCols (1 - cfc ((Set.Iic (0 : ℝ)).indicator 1) H')
      (cfc ((Set.Ici (0 : ℝ)).indicator 1) H') k

/-- Borel-measurable complementary `Fintype.card m - k` left singular vectors completing
`topLeftSingularCols M k hk` to a square unitary matrix. -/
def complLeftSingularCols {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    (M : Matrix m l 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m) :
    Matrix m (Fin (Fintype.card m - k)) 𝕜 :=
  let Q := topLeftSingularCols M k hk
  twoProjCols 0 (1 - Q * Qᴴ) (Fintype.card m - k)

@[fun_prop]
theorem measurable_topLeftSingularCols {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    (k : ℕ) (hk : k ≤ Fintype.card m) :
    Measurable fun M : Matrix m l 𝕜 ↦ topLeftSingularCols M k hk := by
  by_cases hk_eq : k = Fintype.card m <;> simp only [topLeftSingularCols, hk_eq, ↓reduceDIte]
  · exact measurable_const
  · let hk_lt : k < Fintype.card m := lt_of_le_of_ne hk hk_eq
    have hH' := (continuous_shiftedGram (𝕜 := 𝕜) (m := m) (l := l) hk_lt).measurable
    have hIic := (TauCeti.measurable_matrix_cfc_indicator
      (n := m) (𝕜 := 𝕜) (Ω := Set.Iic (0 : ℝ)) isClosed_Iic).comp hH'
    have hIci := (TauCeti.measurable_matrix_cfc_indicator
      (n := m) (𝕜 := 𝕜) (Ω := Set.Ici (0 : ℝ)) isClosed_Ici).comp hH'
    have hP₁ : Measurable fun M : Matrix m l 𝕜 ↦
        (1 : Matrix m m 𝕜) - cfc ((Set.Iic (0 : ℝ)).indicator 1) (shiftedGram M hk_lt) :=
      Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.sub (Matrix.measurable_apply.comp hIic)
    exact (measurable_twoProjCols k).comp (hP₁.prodMk hIci)

@[fun_prop]
theorem measurable_complLeftSingularCols {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    (k : ℕ) (hk : k ≤ Fintype.card m) :
    Measurable fun M : Matrix m l 𝕜 ↦ complLeftSingularCols M k hk := by
  have hQ := measurable_topLeftSingularCols (m := m) (l := l) (𝕜 := 𝕜) k hk
  have hQQ := TauCeti.measurable_matrix_mul.comp (hQ.prodMk (measurable_conjTranspose.comp hQ))
  have hP : Measurable fun M : Matrix m l 𝕜 ↦
      (1 : Matrix m m 𝕜) - topLeftSingularCols M k hk * (topLeftSingularCols M k hk)ᴴ :=
    Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.sub (Matrix.measurable_apply.comp hQQ)
  exact (measurable_twoProjCols (Fintype.card m - k)).comp
    ((measurable_const : Measurable fun _ : Matrix m l 𝕜 ↦ (0 : Matrix m m 𝕜)).prodMk hP)

private lemma cfc_diagonal_real {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i ↦ ((d i : ℝ) : 𝕜)) =
      Matrix.diagonal fun i ↦ ((f (d i) : ℝ) : 𝕜) := by
  set D : Matrix m m 𝕜 := Matrix.diagonal fun i ↦ ((d i : ℝ) : 𝕜)
  have hD : D.IsHermitian := by ext i j; by_cases hij : i = j <;> simp [D, hij, eq_comm]
  apply Matrix.toEuclideanLin.injective
  let b := EuclideanSpace.basisFun m 𝕜
  refine b.toBasis.ext fun i ↦ ?_; rw [OrthonormalBasis.coe_toBasis]
  have heig : Matrix.toEuclideanLin D (b i) = ((d i : ℝ) : 𝕜) • b i := by
    ext j; simp only [D, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      EuclideanSpace.basisFun_apply]; by_cases hji : j = i <;> simp [hji, Algebra.smul_def]
  rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j; simp only [b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
    EuclideanSpace.basisFun_apply]; by_cases hji : j = i <;> simp [hji, Algebra.smul_def]

private lemma cfc_shifted_hermitian {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m 𝕜} (hH : H.IsHermitian) (μ : ℝ) (f : ℝ → ℝ) :
    cfc f (H - (μ : 𝕜) • 1) =
      (hH.eigenvectorUnitary : Matrix m m 𝕜) *
        Matrix.diagonal (fun i ↦ ((f (hH.eigenvalues i - μ) : ℝ) : 𝕜)) *
        ((hH.eigenvectorUnitary : Matrix m m 𝕜))ᴴ := by
  let U : Matrix m m 𝕜 := hH.eigenvectorUnitary
  have hUtU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUt : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : H = U * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℝ) : 𝕜)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  set D' : Matrix m m 𝕜 := Matrix.diagonal fun i ↦ ((hH.eigenvalues i - μ : ℝ) : 𝕜)
  have hD' : D'.IsHermitian := by ext i j; by_cases hij : i = j <;> simp [D', hij, eq_comm]
  have hμ1 : (((μ : 𝕜) • (1 : Matrix m m 𝕜))).IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, RCLike.star_def,
      map_mul, RCLike.conj_ofReal]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, eq_comm]
  have hH' : (H - (μ : 𝕜) • 1).IsHermitian := hH.sub hμ1
  have hinter : (H - (μ : 𝕜) • 1) * U = U * D' := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hspec, Matrix.mul_assoc,
      Matrix.mul_assoc U _ (Uᴴ * U), hUtU, Matrix.mul_one]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, D',
      RCLike.ofReal_sub]; ring
  calc cfc f (H - (μ : 𝕜) • 1)
      = (cfc f (H - (μ : 𝕜) • 1) * U) * Uᴴ := by rw [Matrix.mul_assoc, hUUt, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i ↦ ((f (hH.eigenvalues i - μ) : ℝ) : 𝕜)) * Uᴴ := by
        rw [hH'.cfc_mul_eq_mul_cfc hD' hinter f, cfc_diagonal_real]

private lemma rank_unitary_conj_diagonal_indicator {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m 𝕜} (hU : IsUnitaryMatrix U) (p : m → Prop) [DecidablePred p] :
    (U * Matrix.diagonal (fun i ↦ if p i then (1 : 𝕜) else 0) * Uᴴ).rank =
      Fintype.card {i : m // p i} := by
  set D : Matrix m m 𝕜 := Matrix.diagonal fun i ↦ if p i then (1 : 𝕜) else 0
  have hUD : (U * D * Uᴴ).rank = D.rank := le_antisymm
    ((Matrix.rank_mul_le_left (U * D) Uᴴ).trans (Matrix.rank_mul_le_right U D))
    (by
      have hD_eq : D = Uᴴ * (U * D * Uᴴ) * U := (calc
        Uᴴ * (U * D * Uᴴ) * U = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = D := by rw [hU.1, Matrix.one_mul, Matrix.mul_one]).symm
      conv_lhs => rw [hD_eq]
      exact (Matrix.rank_mul_le_left _ U).trans (Matrix.rank_mul_le_right Uᴴ _))
  rw [hUD, Matrix.rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ by split_ifs with h <;> simp [h])

private lemma topLeftSingularCols_lt_spec {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l]
    (M : Matrix m l 𝕜) {k : ℕ} (hk_lt : k < Fintype.card m) :
    let hH := Matrix.isHermitian_mul_conjTranspose_self M
    let Q := topLeftSingularCols M k hk_lt.le
    IsOrthonormalCols Q ∧
      RCLike.re ((M * Mᴴ).trace) - RCLike.re ((Q * Qᴴ * (M * Mᴴ)).trace) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin (Fintype.card m) ↦ k ≤ (t : ℕ)),
          hH.eigenvalues₀ t := by
  classical
  let H : Matrix m m 𝕜 := M * Mᴴ
  let hH := Matrix.isHermitian_mul_conjTranspose_self M
  let μ : ℝ := hH.eigenvalues₀ ⟨k, hk_lt⟩
  let U : Matrix m m 𝕜 := hH.eigenvectorUnitary
  have hUtU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUUt : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU : IsUnitaryMatrix U := ⟨hUtU, hUUt⟩
  have hspec : H = U * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i : ℝ) : 𝕜)) * Uᴴ := by
    simpa [H, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  let d₁ : m → 𝕜 := fun i ↦ if μ < hH.eigenvalues i then 1 else 0
  let d₂ : m → 𝕜 := fun i ↦ if μ ≤ hH.eigenvalues i then 1 else 0
  set P₁ := 1 - cfc ((Set.Iic (0 : ℝ)).indicator 1) (shiftedGram M hk_lt)
  set P₂ := cfc ((Set.Ici (0 : ℝ)).indicator 1) (shiftedGram M hk_lt)
  have hP₁_eq : P₁ = U * Matrix.diagonal d₁ * Uᴴ := by
    change 1 - cfc ((Set.Iic (0 : ℝ)).indicator 1) (H - (μ : 𝕜) • 1) = _
    rw [cfc_shifted_hermitian hH μ, show (1 : Matrix m m 𝕜) = U * Matrix.diagonal 1 * Uᴴ by
      simp [hUUt], ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Pi.one_apply, d₁]
      by_cases hle : hH.eigenvalues i - μ ≤ 0
      · simp [hle, show ¬ μ < hH.eigenvalues i by linarith]
      · simp [hle, show μ < hH.eigenvalues i by linarith]
    · simp [hij]
  have hP₂_eq : P₂ = U * Matrix.diagonal d₂ * Uᴴ := by
    change cfc ((Set.Ici (0 : ℝ)).indicator 1) (H - (μ : 𝕜) • 1) = _
    rw [cfc_shifted_hermitian hH μ]; congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, d₂]
      by_cases hge : 0 ≤ hH.eigenvalues i - μ
      · simp [hge, show μ ≤ hH.eigenvalues i by linarith]
      · simp [hge, show ¬ μ ≤ hH.eigenvalues i by linarith]
    · simp [hij]
  have hconj_mul (a b : m → 𝕜) :
      (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ) =
        U * Matrix.diagonal (fun i ↦ a i * b i) * Uᴴ := by
    calc (U * Matrix.diagonal a * Uᴴ) * (U * Matrix.diagonal b * Uᴴ)
        = U * Matrix.diagonal a * (Uᴴ * U) * Matrix.diagonal b * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ a i * b i) * Uᴴ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  have hconj_herm (a : m → 𝕜) (ha : ∀ i, star (a i) = a i) :
      (U * Matrix.diagonal a * Uᴴ).IsHermitian := by
    have hstar : star a = a := funext ha
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, hstar,
      ← Matrix.mul_assoc]
  have hconj_trace (a : m → 𝕜) : (U * Matrix.diagonal a * Uᴴ).trace = ∑ i : m, a i := by
    rw [Matrix.trace_mul_cycle, hUtU, Matrix.one_mul, Matrix.trace_diagonal]
  have hP₁h : P₁.IsHermitian := hP₁_eq ▸ hconj_herm d₁ fun i ↦ by dsimp [d₁]; split_ifs <;> simp
  have hP₂h : P₂.IsHermitian := hP₂_eq ▸ hconj_herm d₂ fun i ↦ by dsimp [d₂]; split_ifs <;> simp
  have hP₁i : P₁ * P₁ = P₁ := by
    rw [hP₁_eq, hconj_mul]
    exact congrArg (fun d ↦ U * Matrix.diagonal d * Uᴴ)
      (funext fun i ↦ by dsimp [d₁]; split_ifs <;> simp)
  have hP₂i : P₂ * P₂ = P₂ := by
    rw [hP₂_eq, hconj_mul]
    exact congrArg (fun d ↦ U * Matrix.diagonal d * Uᴴ)
      (funext fun i ↦ by dsimp [d₂]; split_ifs <;> simp)
  have h21 : P₂ * P₁ = P₁ := by
    rw [hP₁_eq, hP₂_eq, hconj_mul]
    refine congrArg (fun d ↦ U * Matrix.diagonal d * Uᴴ) (funext fun i ↦ ?_)
    dsimp [d₁, d₂]; by_cases h : μ < hH.eigenvalues i <;> [simp [h, h.le]; simp [h]]
  let e₀ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  have heig_e₀ (t : Fin (Fintype.card m)) : hH.eigenvalues (e₀ t) = hH.eigenvalues₀ t :=
    hH.eigenvalues_apply_equivOfCardEq t
  have hP₁_card : P₁.rank = Fintype.card {t : Fin (Fintype.card m) // μ < hH.eigenvalues₀ t} := by
    rw [hP₁_eq, rank_unitary_conj_diagonal_indicator hU]
    exact Fintype.card_congr (e₀.symm.subtypeEquiv fun t ↦ by
      rw [← heig_e₀ (e₀.symm t), Equiv.apply_symm_apply])
  have hk₁ : P₁.rank ≤ k := by
    rw [hP₁_card]
    let f : {t : Fin (Fintype.card m) // μ < hH.eigenvalues₀ t} → Fin k := fun t ↦
      ⟨t.1.1, lt_of_not_ge fun hge ↦
        (not_lt_of_ge (hH.eigenvalues₀_antitone (Fin.le_def.mpr hge))) t.2⟩
    simpa using Fintype.card_le_of_injective f fun a b hab ↦
      Subtype.ext (Fin.ext (by simpa [f] using congrArg Fin.val hab))
  have hk₂ : k ≤ P₂.rank := by
    rw [hP₂_eq, rank_unitary_conj_diagonal_indicator hU]
    let g : Fin k → {i : m // μ ≤ hH.eigenvalues i} := fun s ↦
      ⟨e₀ ⟨s.1, lt_trans s.2 hk_lt⟩,
        heig_e₀ _ ▸ hH.eigenvalues₀_antitone (Fin.le_def.mpr s.2.le)⟩
    simpa using Fintype.card_le_of_injective g fun a b hab ↦
      Fin.ext (by simpa using congrArg Fin.val (e₀.injective (congrArg Subtype.val hab)))
  obtain ⟨hQ, hP₂Q, hP₁QQ⟩ := twoProjCols_spec hP₁h hP₁i hP₂h hP₂i h21 hk₁ hk₂
  have hQ_eq : topLeftSingularCols M k hk_lt.le = twoProjCols P₁ P₂ k := by
    simp [topLeftSingularCols, hk_lt.ne, P₁, P₂]
  rw [← hQ_eq] at hQ hP₂Q hP₁QQ; refine ⟨hQ, ?_⟩
  set Q := topLeftSingularCols M k hk_lt.le
  set P_Q : Matrix m m 𝕜 := Q * Qᴴ
  have hP₂Q' : P₂ * P_Q = P_Q := by rw [← Matrix.mul_assoc, hP₂Q]
  have hPQ_sub : (P_Q - P₁) * (P₂ - P₁) = P_Q - P₁ := by
    have hleft : (P₂ - P₁) * (P_Q - P₁) = P_Q - P₁ := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, hP₂Q', h21, hP₁QQ, hP₁i]; abel
    simpa [hP₁h.eq, hP₂h.eq, P_Q] using congrArg Matrix.conjTranspose hleft
  have hP_eq_H : (P₂ - P₁) * H = (μ : 𝕜) • (P₂ - P₁) := by
    have hsub_d : Matrix.diagonal d₂ - Matrix.diagonal d₁ = Matrix.diagonal (d₂ - d₁) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hP₁_eq, hP₂_eq, ← Matrix.sub_mul, ← Matrix.mul_sub, hsub_d, hspec,
      hconj_mul, ← Matrix.smul_mul, ← Matrix.mul_smul U]
    refine congrArg (fun D ↦ U * D * Uᴴ) (Matrix.ext fun i j ↦ ?_)
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Pi.sub_apply, smul_eq_mul, d₁, d₂]
      by_cases hlt : μ < hH.eigenvalues i
      · simp [hlt, hlt.le]
      · by_cases hle : μ ≤ hH.eigenvalues i
        · simp [le_antisymm (not_lt.mp hlt) hle]
        · simp [hlt, hle]
    · simp [hij]
  have hPQ_tr : P_Q.trace = (k : 𝕜) := by
    rw [show P_Q = Q * Qᴴ from rfl, Matrix.trace_mul_comm, isOrthonormalCols_iff.mp hQ,
      Matrix.trace_one, Fintype.card_fin]
  have hP₁_tr : P₁.trace = (P₁.rank : 𝕜) := by
    rw [hP₁_card, hP₁_eq, hconj_trace, ← e₀.sum_comp]
    simp only [d₁, heig_e₀]; rw [Finset.sum_boole, Fintype.card_subtype]
  have hP₁H_tr : (P₁ * H).trace = ∑ t : Fin (Fintype.card m),
      if μ < hH.eigenvalues₀ t then ((hH.eigenvalues₀ t : ℝ) : 𝕜) else 0 := by
    rw [hP₁_eq, hspec, hconj_mul, hconj_trace, ← e₀.sum_comp]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [d₁, heig_e₀]; split_ifs <;> simp
  have hdiff_H_tr : ((P_Q - P₁) * H).trace = (μ : 𝕜) * ((k : 𝕜) - (P₁.rank : 𝕜)) := by
    calc ((P_Q - P₁) * H).trace
        = (((P_Q - P₁) * (P₂ - P₁)) * H).trace := by rw [hPQ_sub]
      _ = ((P_Q - P₁) * ((P₂ - P₁) * H)).trace := by rw [Matrix.mul_assoc]
      _ = (μ : 𝕜) * ((P_Q - P₁) * (P₂ - P₁)).trace := by
          rw [hP_eq_H, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      _ = (μ : 𝕜) * ((k : 𝕜) - (P₁.rank : 𝕜)) := by rw [hPQ_sub, Matrix.trace_sub, hPQ_tr, hP₁_tr]
  have hPQH_re : RCLike.re (P_Q * H).trace =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (Fintype.card m) ↦ (t : ℕ) < k),
        hH.eigenvalues₀ t := by
    rw [show P_Q * H = P₁ * H + (P_Q - P₁) * H by rw [← Matrix.add_mul, add_sub_cancel],
      Matrix.trace_add, map_add, hP₁H_tr, hdiff_H_tr]
    have hre1 : RCLike.re (∑ t : Fin (Fintype.card m),
        if μ < hH.eigenvalues₀ t then ((hH.eigenvalues₀ t : ℝ) : 𝕜) else 0) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin (Fintype.card m) ↦ μ < hH.eigenvalues₀ t),
          hH.eigenvalues₀ t := by
      rw [map_sum, Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hre2 : RCLike.re ((μ : 𝕜) * ((k : 𝕜) - (P₁.rank : 𝕜))) =
        μ * ((k : ℝ) - (P₁.rank : ℝ)) := by
      rw [show ((μ : 𝕜) * ((k : 𝕜) - (P₁.rank : 𝕜))) =
        (((μ * ((k : ℝ) - (P₁.rank : ℝ)) : ℝ)) : 𝕜) by push_cast; ring, RCLike.ofReal_re]
    rw [hre1, hre2]
    set S_lt := Finset.univ.filter (fun t : Fin (Fintype.card m) ↦ (t : ℕ) < k)
    set S_gt := Finset.univ.filter (fun t : Fin (Fintype.card m) ↦ μ < hH.eigenvalues₀ t)
    have hsub_S : S_gt ⊆ S_lt := fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ t,
      lt_of_not_ge fun hge ↦ (not_lt_of_ge (hH.eigenvalues₀_antitone (Fin.le_def.mpr hge)))
        (Finset.mem_filter.mp ht).2⟩
    have hcard_lt : S_lt.card = k := by rw [Fin.card_filter_val_lt, min_eq_right hk_lt.le]
    have hcard_gt : S_gt.card = P₁.rank := by rw [hP₁_card, Fintype.card_subtype]
    have hsdiff_eq : ∑ t ∈ S_lt \ S_gt, hH.eigenvalues₀ t = μ * ((k : ℝ) - (P₁.rank : ℝ)) := by
      have hconst : ∀ t ∈ S_lt \ S_gt, hH.eigenvalues₀ t = μ := fun t ht ↦ by
        obtain ⟨ht_lt, ht_not⟩ := Finset.mem_sdiff.mp ht
        exact le_antisymm (not_lt.mp fun h ↦ ht_not (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩))
          (hH.eigenvalues₀_antitone (Fin.le_def.mpr (Finset.mem_filter.mp ht_lt).2.le))
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset hsub_S, Nat.cast_sub (hcard_gt ▸ hcard_lt ▸ hk₁),
        hcard_lt, hcard_gt, mul_comm]
    rw [← hsdiff_eq, add_comm, Finset.sum_sdiff_eq_sub hsub_S, sub_add_cancel]
  have hH_re : RCLike.re H.trace = ∑ t : Fin (Fintype.card m), hH.eigenvalues₀ t := by
    have hcast : H.trace = ((∑ t : Fin (Fintype.card m), hH.eigenvalues₀ t : ℝ) : 𝕜) := by
      rw [hH.trace_eq_sum_eigenvalues, ← e₀.sum_comp, RCLike.ofReal_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [heig_e₀]
    rw [hcast, RCLike.ofReal_re]
  change RCLike.re H.trace - RCLike.re (P_Q * H).trace = _; rw [hH_re, hPQH_re]
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (Fintype.card m)))
    (fun t : Fin (Fintype.card m) ↦ (t : ℕ) < k) hH.eigenvalues₀
  have hnot : Finset.univ.filter (fun t : Fin (Fintype.card m) ↦ ¬ (t : ℕ) < k) =
      Finset.univ.filter (fun t : Fin (Fintype.card m) ↦ k ≤ (t : ℕ)) := by ext t; simp
  rw [hnot] at hpart; linarith

theorem isOrthonormalCols_topLeftSingularCols {m l : Type*} [Fintype m] [DecidableEq m]
    [Fintype l] (M : Matrix m l 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m) :
    IsOrthonormalCols (topLeftSingularCols M k hk) := by
  by_cases hk_eq : k = Fintype.card m
  · simp only [topLeftSingularCols, hk_eq, ↓reduceDIte]
    exact (isOrthonormalCols_one m).submatrix_equiv (Equiv.refl m)
      ((Fin.castOrderIso hk_eq).toEquiv.trans (Fintype.equivFin m).symm)
  · exact (topLeftSingularCols_lt_spec M (lt_of_le_of_ne hk hk_eq)).1

theorem isUnitaryMatrix_fromCols_leftSingularCols {m l : Type*} [Fintype m] [DecidableEq m]
    [Fintype l] (M : Matrix m l 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m) :
    IsUnitaryMatrix
      (Matrix.fromCols (topLeftSingularCols M k hk) (complLeftSingularCols M k hk)) := by
  set Q := topLeftSingularCols M k hk
  have hQ : IsOrthonormalCols Q := isOrthonormalCols_topLeftSingularCols M k hk
  obtain ⟨hPh, hPi⟩ := residual_proj_idem Matrix.isHermitian_one (Matrix.one_mul 1) hQ
    (Matrix.one_mul Q)
  set P : Matrix m m 𝕜 := 1 - Q * Qᴴ
  have hrank : Fintype.card m - k ≤ P.rank := by
    have h1 : (1 : Matrix m m 𝕜) = P + Q * Qᴴ := by simp [P]
    have hadd := rank_add_le_matrix P (Q * Qᴴ); rw [← h1, Matrix.rank_one] at hadd
    have hQrk := (Matrix.rank_mul_le_left Q Qᴴ).trans
      (Q.rank_le_card_width.trans_eq (Fintype.card_fin k))
    omega
  obtain ⟨hQp, hPQp⟩ := singleProjCols_spec hPh hPi hrank
  have hQQp : Qᴴ * complLeftSingularCols M k hk = 0 := by
    change Qᴴ * twoProjCols 0 P (Fintype.card m - k) = 0; rw [← hPQp, ← Matrix.mul_assoc]
    have hQP : Qᴴ * P = 0 := by
      simp only [P, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        isOrthonormalCols_iff.mp hQ, Matrix.one_mul, sub_self]
    rw [hQP, Matrix.zero_mul]
  refine isUnitaryMatrix_of_isOrthonormalCols_card_eq
    ((isOrthonormalCols_fromCols_iff _ _).mpr ⟨hQ, hQQp, hQp⟩) ?_
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega

theorem isOrthonormalCols_complLeftSingularCols {m l : Type*} [Fintype m] [DecidableEq m]
    [Fintype l] (M : Matrix m l 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m) :
    IsOrthonormalCols (complLeftSingularCols M k hk) :=
  ((isUnitaryMatrix_fromCols_iff _ _).mp (isUnitaryMatrix_fromCols_leftSingularCols M k hk)).2.2.1

theorem frobenius_norm_complLeftSingularCols_conjTranspose_mul_eq {m l : Type*}
    [Fintype m] [DecidableEq m] [Fintype l]
    (M : Matrix m l 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m) :
    ‖(complLeftSingularCols M k hk)ᴴ * M‖ =
      ‖(1 - topLeftSingularCols M k hk * (topLeftSingularCols M k hk)ᴴ) * M‖ := by
  obtain ⟨_, _, hQp, hsum⟩ :=
    (isUnitaryMatrix_fromCols_iff _ _).mp (isUnitaryMatrix_fromCols_leftSingularCols M k hk)
  rw [(eq_sub_of_add_eq' hsum).symm, Matrix.mul_assoc, hQp.frobenius_norm_mul]

theorem frobenius_norm_sq_one_sub_topLeftSingularCols_mul {m l : Type*}
    [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    (M : Matrix m l 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m) :
    ‖(1 - topLeftSingularCols M k hk * (topLeftSingularCols M k hk)ᴴ) * M‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card l) (Fintype.card m)) ↦ k ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin M).singularValues j) ^ 2 := by
  by_cases hk_eq : k = Fintype.card m
  · have hU : IsUnitaryMatrix (topLeftSingularCols M k hk) := by
      simp only [topLeftSingularCols, hk_eq, ↓reduceDIte]
      exact (isUnitaryMatrix_one m).submatrix_equiv (Equiv.refl m)
        ((Fin.castOrderIso hk_eq).toEquiv.trans (Fintype.equivFin m).symm)
    rw [hU.2, sub_self, Matrix.zero_mul, norm_zero, sq, mul_zero]
    symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt := lt_of_lt_of_le j.2 (min_le_right _ _)
    have hj_ge := (Finset.mem_filter.mp hj).2; omega
  · let hk_lt : k < Fintype.card m := lt_of_le_of_ne hk hk_eq
    let H : Matrix m m 𝕜 := M * Mᴴ
    let hH := Matrix.isHermitian_mul_conjTranspose_self M
    set Q := topLeftSingularCols M k hk
    have hQ : IsOrthonormalCols Q := isOrthonormalCols_topLeftSingularCols M k hk
    obtain ⟨h1PQ_herm, h1PQ_idem⟩ := residual_proj_idem Matrix.isHermitian_one (Matrix.one_mul 1)
      hQ (Matrix.one_mul Q)
    set P_Q : Matrix m m 𝕜 := Q * Qᴴ
    have hlhs_re : ‖(1 - P_Q) * M‖ ^ 2 = RCLike.re H.trace - RCLike.re (P_Q * H).trace := by
      have hcast := ofReal_frobenius_norm_sq ((1 - P_Q) * M)
      have htr_eq : (((1 - P_Q) * M)ᴴ * ((1 - P_Q) * M)).trace =
          H.trace - (P_Q * H).trace := by
        calc (((1 - P_Q) * M)ᴴ * ((1 - P_Q) * M)).trace
            = (Mᴴ * (((1 - P_Q) * (1 - P_Q)) * M)).trace := by
                rw [Matrix.conjTranspose_mul, h1PQ_herm.eq]; simp only [Matrix.mul_assoc]
          _ = (Mᴴ * ((1 - P_Q) * M)).trace := by rw [h1PQ_idem]
          _ = ((1 - P_Q) * H).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          _ = H.trace - (P_Q * H).trace := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
      rw [htr_eq] at hcast; simpa using congrArg RCLike.re hcast
    rw [hlhs_re, (topLeftSingularCols_lt_spec M hk_lt).2]
    have heig_sv (t : Fin (Fintype.card m)) :
        hH.eigenvalues₀ t = ((Matrix.toEuclideanLin M).singularValues t.1) ^ 2 := by
      rw [(Matrix.toEuclideanLin M).sq_singularValues_eq_eigenvalues_self_comp_adjoint
        (finrank_euclideanSpace (𝕜 := 𝕜) (ι := m)) t.2, Fin.eta]
      have hMM : (Matrix.toEuclideanLin M).comp (LinearMap.adjoint (Matrix.toEuclideanLin M)) =
          Matrix.toEuclideanLin H := by
        rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        ext x; simp [H, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      have heq_op : ∀ (T₁ T₂ : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 m)
          (h₁ : T₁.IsSymmetric) (h₂ : T₂.IsSymmetric), T₁ = T₂ →
          h₁.eigenvalues finrank_euclideanSpace t = h₂.eigenvalues finrank_euclideanSpace t := by
        rintro T₁ _ h₁ h₂ rfl; rfl
      exact heq_op _ _ (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) _ hMM.symm
    simp_rw [heig_sv]
    have hle_min : min (Fintype.card l) (Fintype.card m) ≤ Fintype.card m := min_le_right _ _
    symm; refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hle_min j)
      (fun j hj _ ↦ by simpa using hj) (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective hle_min h) ?_
      fun _ _ _ ↦ rfl
    intro t ht hne
    have htl : (t : ℕ) < Fintype.card l := lt_of_not_ge fun hge ↦ hne <| by
      have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 l) ≤ (t : ℕ) := by
        simpa [finrank_euclideanSpace] using hge
      rw [(Matrix.toEuclideanLin M).singularValues_of_finrank_le hfin, sq, mul_zero]
    exact ⟨⟨t.1, lt_min htl t.2⟩, by simp [(Finset.mem_filter.mp ht).2], hne, by ext; rfl⟩

theorem frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le {m l : Type*}
    [Fintype m] [DecidableEq m] [Fintype l]
    (M : Matrix m l 𝕜) (k : ℕ) (hk : k ≤ Fintype.card m)
    {B : Matrix m l 𝕜} (hB : B.rank ≤ k) :
    ‖(1 - topLeftSingularCols M k hk * (topLeftSingularCols M k hk)ᴴ) * M‖ ^ 2 ≤
      ‖M - B‖ ^ 2 := by
  classical
  rw [frobenius_norm_sq_one_sub_topLeftSingularCols_mul M k hk]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le M hB

theorem frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n 𝕜) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.sq_sqrt hnn]

end MeasurablePrimitives

end Papers.arxiv_2610_04574
