module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjukta Krishnagopal, "Spectral Graph
   Sparsification Preserves Representation Geometry in Graph Neural Networks", arXiv:2605.01136
   (v2), https://arxiv.org/abs/2605.01136. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Papers.arxiv_2605_01136.RepresentationGeometry

/-!
# Class-Statistics Stability and Empirical Representation-Geometry Metrics

This module formalizes empirical class centroids, empirical class covariances, class-statistics
stability under spectral sparsification (Corollary 2), empirical representation-geometry evaluation
metrics, and a concrete non-degenerate 2-layer GNN witness from Sanjukta Krishnagopal, *Spectral
Graph Sparsification Preserves Representation Geometry in Graph Neural Networks*
(`arXiv:2605.01136v2`), under standard Lean axioms.

## Main declarations

* `classMean`, `outerSelf`, `classCov`, `norm_classMean_sub_le`, `opNorm_classCov_sub_le`,
  `class_mean_stability_gnnFinal`, `class_cov_stability_gnnFinal`,
  `class_cov_stability_gnnFinal_uniform`, `class_stats_stability`:
  class centroids $\mu_c$, empirical class covariances $\Sigma_c$, and their
  $O(\varepsilon / \sqrt{n_c})$ and $O(\varepsilon)$ stability bounds.
* `relativeGramDistortion`, `embeddingCosineSim`, `knnOverlap`, `IsKNNSet`,
  `knnOverlap_self_eq_one`, `knnOverlap_self_eq_one_of_isKNNSet`:
  empirical representation-geometry diagnostic metrics, the top-$k$ cosine-similarity neighborhood
  predicate, and the zero-distortion overlap baseline.
* `witness_gnnHidden_one_ne`, `witness_gnn_geometry_stability`: concrete non-degenerate 2-layer
  `Fin 3` GNN witness and non-trivial layer-1 embedding separation.

## Source correspondence

* Section 2.4, Equation (7) (`\label{eq:class_cov}`), Corollary 2 (`\label{cor:class_stats}`),
  Equations (8)–(9) (`\label{eq:mean_stability}`, `\label{eq:cov_stability}`), and Appendix A.5
  (`\label{app:geometry_corollaries}`): `classMean`, `outerSelf`, `classCov`,
  `norm_classMean_sub_le`, `opNorm_classCov_sub_le`, `class_mean_stability_gnnFinal`,
  `class_cov_stability_gnnFinal`, `class_cov_stability_gnnFinal_uniform`, `class_stats_stability`.
* Section 3.4 and Appendix B.4 (`\label{app:metrics}`, Equations (23)–(24)):
  `relativeGramDistortion`, `embeddingCosineSim`, `IsKNNSet`, `knnOverlap`,
  `knnOverlap_self_eq_one`, `knnOverlap_self_eq_one_of_isKNNSet`.
* Section 3.2 and Appendix B.2–B.3 (`\label{app:impl}`, `\label{app:sparsifier}`):
  `witness_gnnHidden_one_ne`, `witness_gnn_geometry_stability`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_01136

open Matrix WithLp
open scoped BigOperators Matrix InnerProductSpace

/-! ### Class-Statistics Stability -/

/-- If a scalar function `σ : ℝ → ℝ` is `L_σ`-Lipschitz, then `0 ≤ L_σ`. -/
private theorem lipschitz_const_nonneg {σ : ℝ → ℝ} {L_σ : ℝ}
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) : 0 ≤ L_σ := by
  have h := hσ 1 0; rw [sub_zero, abs_one, mul_one] at h; exact (abs_nonneg _).trans h

/-- The empirical class centroid `μ_c = (1 / |S|) ∑_{i ∈ S} z_i` of `S : Finset V`. -/
def classMean {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (S : Finset V) :
    EuclideanSpace ℝ (Fin d) := (S.card : ℝ)⁻¹ • ∑ i ∈ S, rowVec Z i

/-- Definitional unfolding of `classMean`. -/
theorem classMean_def {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (S : Finset V) :
    classMean Z S = (S.card : ℝ)⁻¹ • ∑ i ∈ S, rowVec Z i := by rfl

/-- The rank-one symmetric outer product `v vᵀ : Matrix (Fin d) (Fin d) ℝ` of `v` with itself. -/
def outerSelf {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.vecMulVec v.ofLp v.ofLp

/-- Definitional unfolding of `outerSelf`. -/
theorem outerSelf_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    outerSelf v = Matrix.vecMulVec v.ofLp v.ofLp := by rfl

/-- Entrywise evaluation of `outerSelf v` at `(a, b)`. -/
@[simp, grind =]
theorem outerSelf_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    outerSelf v a b = v.ofLp a * v.ofLp b := by rfl

/-- The empirical within-class covariance matrix
`Σ_c = (1 / |S|) ∑_{i ∈ S} (z_i - μ_c)(z_i - μ_c)ᵀ` for `S : Finset V`. -/
def classCov {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (S : Finset V) :
    Matrix (Fin d) (Fin d) ℝ :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, outerSelf (rowVec Z i - classMean Z S)

/-- Definitional unfolding of `classCov`. -/
theorem classCov_def {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (S : Finset V) :
    classCov Z S = (S.card : ℝ)⁻¹ • ∑ i ∈ S, outerSelf (rowVec Z i - classMean Z S) := by rfl

/-- The Frobenius norm of a rank-one outer product `u vᵀ` equals `‖u‖ ‖v‖`. -/
theorem frobNorm_vecMulVec {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    frobNorm (Matrix.vecMulVec u.ofLp v.ofLp) = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (frobNorm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp ?_
  rw [frobNorm_sq_eq_sum, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]; ring

/-- The Euclidean operator norm of a rank-one outer product `u vᵀ` is at most `‖u‖ ‖v‖`. -/
theorem opNorm_vecMulVec_le {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    opNorm (Matrix.vecMulVec u.ofLp v.ofLp) ≤ ‖u‖ * ‖v‖ :=
  (opNorm_le_frobNorm _).trans_eq (frobNorm_vecMulVec u v)

/-- Algebraic decomposition: `a aᵀ - ã ãᵀ = a (a - ã)ᵀ + (a - ã) ãᵀ`. -/
theorem outerSelf_sub_outerSelf {d : ℕ} (a atilde : EuclideanSpace ℝ (Fin d)) :
    outerSelf a - outerSelf atilde =
      Matrix.vecMulVec a.ofLp (a - atilde).ofLp +
        Matrix.vecMulVec (a - atilde).ofLp atilde.ofLp := by
  ext i j
  simp only [outerSelf_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    PiLp.sub_apply]; ring

/-- Operator-norm perturbation inequality for rank-one self-outer products:
`‖a aᵀ - ã ãᵀ‖₂ ≤ (‖a‖ + ‖ã‖) ‖a - ã‖`. -/
theorem opNorm_outerSelf_sub_le {d : ℕ} (a atilde : EuclideanSpace ℝ (Fin d)) :
    opNorm (outerSelf a - outerSelf atilde) ≤ (‖a‖ + ‖atilde‖) * ‖a - atilde‖ := by
  rw [outerSelf_sub_outerSelf]
  have h1 := (opNorm_add_le _ _).trans
    (add_le_add (opNorm_vecMulVec_le a (a - atilde)) (opNorm_vecMulVec_le (a - atilde) atilde))
  exact h1.trans_eq (by ring)

/-- Cauchy-Schwarz inequality bounding the sum of row-vector differences over `S : Finset V`
by `√|S| ‖Z - Z̃‖_F`. -/
theorem sum_norm_rowVec_sub_le_sqrt_card_mul_frobNorm {V : Type*} [Fintype V] {d : ℕ}
    (Z Ztilde : Matrix V (Fin d) ℝ) (S : Finset V) :
    ∑ i ∈ S, ‖rowVec Z i - rowVec Ztilde i‖ ≤ Real.sqrt (S.card : ℝ) * frobNorm (Z - Ztilde) := by
  have hLHS : 0 ≤ ∑ i ∈ S, ‖rowVec Z i - rowVec Ztilde i‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hRHS : 0 ≤ Real.sqrt (S.card : ℝ) * frobNorm (Z - Ztilde) :=
    mul_nonneg (Real.sqrt_nonneg _) (frobNorm_nonneg _)
  refine (sq_le_sq₀ hLHS hRHS).mp ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
    (fun i ↦ ‖rowVec Z i - rowVec Ztilde i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsub : ∑ i ∈ S, ‖rowVec Z i - rowVec Ztilde i‖ ^ 2 ≤ frobNorm (Z - Ztilde) ^ 2 := by
    rw [← sum_norm_rowVec_sq_eq_frobNorm_sq (Z - Ztilde)]; simp only [rowVec_sub]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  exact (hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg S.card))).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg S.card)])

/-- Helper simplifying `n⁻¹ * √n = 1 / √n` for every positive `n : ℕ`. -/
private theorem inv_natCast_mul_sqrt {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ * Real.sqrt (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hpos.le).symm
  nth_rw 1 [hsq]; rw [_root_.mul_inv_rev, inv_mul_cancel_right₀ hsqrt, one_div]

/-- Class-mean perturbation bound for nonempty `S`: `‖μ_c - μ̃_c‖₂ ≤ (1 / √|S|) ‖Z - Z̃‖_F`. -/
theorem norm_classMean_sub_le {V : Type*} [Fintype V] {d : ℕ}
    (Z Ztilde : Matrix V (Fin d) ℝ) (S : Finset V) (hS : S.Nonempty) :
    ‖classMean Z S - classMean Ztilde S‖ ≤
      (1 / Real.sqrt (S.card : ℝ)) * frobNorm (Z - Ztilde) := by
  rw [classMean_def, classMean_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S.card))]
  have h1 := mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (sum_norm_rowVec_sub_le_sqrt_card_mul_frobNorm Z Ztilde S))
    (inv_nonneg.mpr (Nat.cast_nonneg S.card))
  exact h1.trans_eq (by rw [← mul_assoc, inv_natCast_mul_sqrt hS.card_pos])

/-- For a nonempty class `S : Finset V`, `0 < √|S|` and
`‖μ_c - μ̃_c‖₂ ≤ (1 / √|S|) ‖Z - Z̃‖_F`. -/
theorem norm_classMean_sub_le_of_nonempty {V : Type*} [Fintype V] {d : ℕ}
    (Z Ztilde : Matrix V (Fin d) ℝ) {S : Finset V} (hS : S.Nonempty) :
    0 < Real.sqrt (S.card : ℝ) ∧
      ‖classMean Z S - classMean Ztilde S‖ ≤
        (1 / Real.sqrt (S.card : ℝ)) * frobNorm (Z - Ztilde) :=
  ⟨Real.sqrt_pos.mpr (Nat.cast_pos.mpr hS.card_pos), norm_classMean_sub_le Z Ztilde S hS⟩

/-- If every row vector of `Z` in a nonempty class `S` has norm at most `B_Z`, then the class mean
`μ_c` also has norm at most `B_Z`. -/
theorem norm_classMean_le {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) {S : Finset V} {B_Z : ℝ}
    (hS : S.Nonempty) (hZ : ∀ i ∈ S, ‖rowVec Z i‖ ≤ B_Z) : ‖classMean Z S‖ ≤ B_Z := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [classMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S.card))]
  have h1 := mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hZ))
    (inv_nonneg.mpr (Nat.cast_nonneg S.card))
  exact h1.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard])

/-- Empirical within-class covariance perturbation bound for a nonempty class `S`:
if all row vectors of `Z` and `Ztilde` in `S` have Euclidean norm bounded by `B_Z`, then
`‖Σ_c - Σ̃_c‖₂ ≤ (8 B_Z / √|S|) ‖Z - Z̃‖_F`. -/
theorem opNorm_classCov_sub_le {V : Type*} [Fintype V] {d : ℕ}
    (Z Ztilde : Matrix V (Fin d) ℝ) (S : Finset V) (hS : S.Nonempty) {B_Z : ℝ}
    (hZ : ∀ i ∈ S, ‖rowVec Z i‖ ≤ B_Z) (hZtilde : ∀ i ∈ S, ‖rowVec Ztilde i‖ ≤ B_Z) :
    opNorm (classCov Z S - classCov Ztilde S) ≤
      (8 * B_Z / Real.sqrt (S.card : ℝ)) * frobNorm (Z - Ztilde) := by
  have ⟨i₀, hi₀⟩ := hS; have hBZ : 0 ≤ B_Z := (norm_nonneg _).trans (hZ i₀ hi₀)
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hμZ : ‖classMean Z S‖ ≤ B_Z := norm_classMean_le Z hS hZ
  have hμZtilde : ‖classMean Ztilde S‖ ≤ B_Z := norm_classMean_le Ztilde hS hZtilde
  let a : V → EuclideanSpace ℝ (Fin d) := fun i ↦ rowVec Z i - classMean Z S
  let atilde : V → EuclideanSpace ℝ (Fin d) := fun i ↦ rowVec Ztilde i - classMean Ztilde S
  have hterm : ∀ i ∈ S, opNorm (outerSelf (a i) - outerSelf (atilde i)) ≤
      4 * B_Z * (‖rowVec Z i - rowVec Ztilde i‖ + ‖classMean Z S - classMean Ztilde S‖) := by
    intro i hi
    have hai : ‖a i‖ ≤ 2 * B_Z :=
      (norm_sub_le _ _).trans ((add_le_add (hZ i hi) hμZ).trans_eq (by ring))
    have hatildei : ‖atilde i‖ ≤ 2 * B_Z :=
      (norm_sub_le _ _).trans ((add_le_add (hZtilde i hi) hμZtilde).trans_eq (by ring))
    have hdiff_i : ‖a i - atilde i‖ ≤
        ‖rowVec Z i - rowVec Ztilde i‖ + ‖classMean Z S - classMean Ztilde S‖ := by
      have hrew : a i - atilde i =
          (rowVec Z i - rowVec Ztilde i) - (classMean Z S - classMean Ztilde S) := by
        dsimp [a, atilde]; abel
      rw [hrew]; exact norm_sub_le _ _
    have hsum_i : ‖a i‖ + ‖atilde i‖ ≤ 4 * B_Z := by linarith
    exact ((opNorm_outerSelf_sub_le _ _).trans
      (mul_le_mul hsum_i hdiff_i (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hsum_row : (S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖rowVec Z i - rowVec Ztilde i‖ ≤
      (1 / Real.sqrt (S.card : ℝ)) * frobNorm (Z - Ztilde) :=
    (mul_le_mul_of_nonneg_left (sum_norm_rowVec_sub_le_sqrt_card_mul_frobNorm Z Ztilde S)
      (inv_nonneg.mpr (Nat.cast_nonneg S.card))).trans_eq
      (by rw [← mul_assoc, inv_natCast_mul_sqrt hS.card_pos])
  have hmean := norm_classMean_sub_le Z Ztilde S hS
  rw [classCov_def, classCov_def, ← smul_sub, ← Finset.sum_sub_distrib, opNorm_smul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S.card))]
  have h1 := mul_le_mul_of_nonneg_left ((opNorm_sum_le _ _).trans (Finset.sum_le_sum hterm))
    (inv_nonneg.mpr (Nat.cast_nonneg S.card))
  have h2 : (S.card : ℝ)⁻¹ * ∑ i ∈ S,
      (4 * B_Z * (‖rowVec Z i - rowVec Ztilde i‖ + ‖classMean Z S - classMean Ztilde S‖)) =
      4 * B_Z * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖rowVec Z i - rowVec Ztilde i‖ +
        ‖classMean Z S - classMean Ztilde S‖) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hring : (S.card : ℝ)⁻¹ * (4 * B_Z * ((∑ i ∈ S, ‖rowVec Z i - rowVec Ztilde i‖) +
        (S.card : ℝ) * ‖classMean Z S - classMean Ztilde S‖)) =
        4 * B_Z * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, ‖rowVec Z i - rowVec Ztilde i‖ +
          (S.card : ℝ)⁻¹ * ((S.card : ℝ) * ‖classMean Z S - classMean Ztilde S‖)) := by ring
    rw [hring, inv_mul_cancel_left₀ hcard]
  exact ((h1.trans_eq h2).trans
    (mul_le_mul_of_nonneg_left (add_le_add hsum_row hmean) (by positivity))).trans_eq (by ring)

/-- Class-mean stability for final GNN embeddings `Z, Z̃` on nonempty `S`:
`‖μ_c - μ̃_c‖₂ ≤ (1 / √|S|) repStabilitySeq (|V|) d p σ L_σ B_X B_W B_L K * ε`. -/
theorem class_mean_stability_gnnFinal {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ)
    (S : Finset V) (hS : S.Nonempty) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L) (hX : frobNorm X ≤ B_X)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) :
    ‖classMean (gnnFinal d p σ W K L X) S - classMean (gnnFinal d p σ W K Ltilde X) S‖ ≤
      (1 / Real.sqrt (S.card : ℝ)) *
        repStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε := by
  have h1 := norm_classMean_sub_le (gnnFinal d p σ W K L X) (gnnFinal d p σ W K Ltilde X) S hS
  have h2 := frobNorm_gnnFinal_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hσ hW
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

/-- Empirical class-covariance stability for final GNN embeddings `Z, Z̃` on nonempty `S` with
row-norm bound `B_Z`: `‖Σ_c - Σ̃_c‖₂ ≤ (8 B_Z / √|S|) repStabilitySeq ... * ε`. -/
theorem class_cov_stability_gnnFinal {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ)
    (S : Finset V) (hS : S.Nonempty) {B_X B_W B_L B_Z : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L) (hX : frobNorm X ≤ B_X)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W)
    (hZ : ∀ i ∈ S, ‖rowVec (gnnFinal d p σ W K L X) i‖ ≤ B_Z)
    (hZtilde : ∀ i ∈ S, ‖rowVec (gnnFinal d p σ W K Ltilde X) i‖ ≤ B_Z) :
    opNorm (classCov (gnnFinal d p σ W K L X) S - classCov (gnnFinal d p σ W K Ltilde X) S) ≤
      (8 * B_Z / Real.sqrt (S.card : ℝ)) *
        repStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε := by
  have ⟨i₀, hi₀⟩ := hS; have hBZ : 0 ≤ B_Z := (norm_nonneg _).trans (hZ i₀ hi₀)
  have h1 := opNorm_classCov_sub_le
    (gnnFinal d p σ W K L X) (gnnFinal d p σ W K Ltilde X) S hS hZ hZtilde
  have h2 := frobNorm_gnnFinal_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hσ hW
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)

/-- Empirical class-covariance stability for final GNN embeddings `Z, Z̃` on nonempty `S` using
the automatic forward Frobenius bound `B_Z = B'_K`. -/
theorem class_cov_stability_gnnFinal_uniform {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ)
    (S : Finset V) (hS : S.Nonempty) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L) (hX : frobNorm X ≤ B_X) (hBW : 0 ≤ B_W)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) :
    opNorm (classCov (gnnFinal d p σ W K L X) S - classCov (gnnFinal d p σ W K Ltilde X) S) ≤
      (8 * hiddenFrobBound (Fintype.card V) d p σ L_σ B_X B_W B_L K / Real.sqrt (S.card : ℝ)) *
        repStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε := by
  have hLσ : ∀ j < K, 0 ≤ L_σ j := fun j hj ↦ lipschitz_const_nonneg (hσ j hj)
  have hZ : ∀ i ∈ S, ‖rowVec (gnnFinal d p σ W K L X) i‖ ≤
      hiddenFrobBound (Fintype.card V) d p σ L_σ B_X B_W B_L K := fun i _ ↦ by
    rw [gnnFinal_def]; exact (norm_rowVec_le_frobNorm _ i).trans
      (frobNorm_gnnHidden_le d p σ L_σ W L X hX hBW hBL hLσ hσ hW)
  have hZtilde : ∀ i ∈ S, ‖rowVec (gnnFinal d p σ W K Ltilde X) i‖ ≤
      hiddenFrobBound (Fintype.card V) d p σ L_σ B_X B_W B_L K := fun i _ ↦ by
    rw [gnnFinal_def]; exact (norm_rowVec_le_frobNorm _ i).trans
      (frobNorm_gnnHidden_le d p σ L_σ W Ltilde X hX hBW hBLtilde hLσ hσ hW)
  exact class_cov_stability_gnnFinal d p σ L_σ W K X S hS hL hsp hBL hBLtilde hX hσ hW hZ hZtilde

/-- Existential class-statistics stability under spectral sparsification (Corollary 2):
under the assumptions of Theorem 2, for any nonempty class `S`, there exist constants
`C_mean > 0` and `C_cov > 0` such that both `‖μ_c - μ̃_c‖₂ ≤ C_mean ε` and
`‖Σ_c - Σ̃_c‖₂ ≤ C_cov ε`. -/
theorem class_stats_stability {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (K : ℕ) (S : Finset V) (hS : S.Nonempty) {B_X B_W B_L : ℝ}
    (hBX : 0 ≤ B_X) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|) :
    ∃ C_mean > 0, ∃ C_cov > 0,
      ∀ {L Ltilde : Matrix V V ℝ} {ε : ℝ} {X : Matrix V (Fin (d 0)) ℝ}
        {W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ},
        L.PosSemidef → IsSpectralSparsifier L Ltilde ε →
        opNorm L ≤ B_L → opNorm Ltilde ≤ B_L →
        frobNorm X ≤ B_X → (∀ j < K, opNorm (W j) ≤ B_W) →
        ‖classMean (gnnFinal d p σ W K L X) S -
            classMean (gnnFinal d p σ W K Ltilde X) S‖ ≤ C_mean * ε ∧
        opNorm (classCov (gnnFinal d p σ W K L X) S -
            classCov (gnnFinal d p σ W K Ltilde X) S) ≤ C_cov * ε := by
  have hLσ : ∀ j < K, 0 ≤ L_σ j := fun j hj ↦ lipschitz_const_nonneg (hσ j hj)
  have hsqrt : 0 < Real.sqrt (S.card : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hS.card_pos)
  let C_rep := repStabilityConst (Fintype.card V) d p σ L_σ B_X B_W B_L K
  let B_Z := hiddenFrobBound (Fintype.card V) d p σ L_σ B_X B_W B_L K
  have hCrep : 0 < C_rep := repStabilityConst_pos (Fintype.card V) d p σ L_σ hBX hBW hBL hLσ
  have hBZ : 0 ≤ B_Z := hiddenFrobBound_nonneg (Fintype.card V) d p σ L_σ hBX hBW hBL hLσ
  have hle : repStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K ≤ C_rep := by
    dsimp [C_rep]; rw [repStabilityConst_def]; linarith
  refine ⟨(1 / Real.sqrt (S.card : ℝ)) * C_rep, by positivity,
    (8 * (B_Z + 1) / Real.sqrt (S.card : ℝ)) * C_rep, by positivity, ?_⟩
  intro L Ltilde ε X W hL hsp hOpL hOpLtilde hX hW
  have h1 := class_mean_stability_gnnFinal d p σ L_σ W K X S hS
    hL hsp hOpL hOpLtilde hX hσ hW
  have h2 := class_cov_stability_gnnFinal_uniform d p σ L_σ W K X S hS
    hL hsp hOpL hOpLtilde hX hBW hσ hW
  refine ⟨?_, ?_⟩
  · have hmul : (1 / Real.sqrt (S.card : ℝ)) *
        repStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε ≤
        (1 / Real.sqrt (S.card : ℝ)) * C_rep * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hsp.eps_nonneg
    exact h1.trans hmul
  · have hcov_const : (8 * B_Z / Real.sqrt (S.card : ℝ)) *
        repStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K ≤
        (8 * (B_Z + 1) / Real.sqrt (S.card : ℝ)) * C_rep := by
      have h1' : 8 * B_Z / Real.sqrt (S.card : ℝ) ≤ 8 * (B_Z + 1) / Real.sqrt (S.card : ℝ) := by
        gcongr; linarith
      exact mul_le_mul h1' hle
        (repStabilitySeq_nonneg (Fintype.card V) d p σ L_σ hBX hBW hBL hLσ) (by positivity)
    exact h2.trans (mul_le_mul_of_nonneg_right hcov_const hsp.eps_nonneg)

/-! ### Empirical Geometry Metrics -/

/-- The relative hidden Gram distortion `D_Gram(Z, Z̃) = ‖Z Zᵀ - Z̃ Z̃ᵀ‖_F / ‖Z Zᵀ‖_F`. -/
def relativeGramDistortion {V D : Type*} [Fintype V] [Fintype D] (Z Ztilde : Matrix V D ℝ) : ℝ :=
  frobNorm (gramMatrix Z - gramMatrix Ztilde) / frobNorm (gramMatrix Z)

/-- Definitional unfolding of `relativeGramDistortion`. -/
theorem relativeGramDistortion_def {V D : Type*} [Fintype V] [Fintype D] (Z Ztilde : Matrix V D ℝ) :
    relativeGramDistortion Z Ztilde =
      frobNorm (gramMatrix Z - gramMatrix Ztilde) / frobNorm (gramMatrix Z) := by rfl

/-- The relative hidden Gram distortion is always nonnegative. -/
theorem relativeGramDistortion_nonneg {V D : Type*} [Fintype V] [Fintype D]
    (Z Ztilde : Matrix V D ℝ) : 0 ≤ relativeGramDistortion Z Ztilde := by
  rw [relativeGramDistortion_def]; exact div_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)

/-- The relative hidden Gram distortion of any embedding matrix with itself is zero. -/
@[simp, grind =]
theorem relativeGramDistortion_self {V D : Type*} [Fintype V] [Fintype D] (Z : Matrix V D ℝ) :
    relativeGramDistortion Z Z = 0 := by simp [relativeGramDistortion]

/-- The cosine similarity `⟪z_i, z_j⟫ / (‖z_i‖₂ ‖z_j‖₂)` between rows `i` and `j` of `Z`. -/
def embeddingCosineSim {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i j : V) : ℝ :=
  ⟪rowVec Z i, rowVec Z j⟫_ℝ / (‖rowVec Z i‖ * ‖rowVec Z j‖)

/-- Definitional unfolding of `embeddingCosineSim`. -/
theorem embeddingCosineSim_def {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i j : V) :
    embeddingCosineSim Z i j = ⟪rowVec Z i, rowVec Z j⟫_ℝ / (‖rowVec Z i‖ * ‖rowVec Z j‖) := by rfl

/-- Cosine similarity between node embeddings is symmetric in `i` and `j`. -/
theorem embeddingCosineSim_comm {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i j : V) :
    embeddingCosineSim Z i j = embeddingCosineSim Z j i := by
  rw [embeddingCosineSim, embeddingCosineSim, real_inner_comm (rowVec Z i) (rowVec Z j),
    mul_comm ‖rowVec Z i‖ ‖rowVec Z j‖]

/-- The cosine similarity between any two nonzero node embeddings has absolute value
at most `1`. -/
theorem abs_embeddingCosineSim_le_one {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i j : V)
    (hi : rowVec Z i ≠ 0) (hj : rowVec Z j ≠ 0) : |embeddingCosineSim Z i j| ≤ 1 := by
  have hpos : 0 < ‖rowVec Z i‖ * ‖rowVec Z j‖ :=
    mul_pos (norm_pos_iff.mpr hi) (norm_pos_iff.mpr hj)
  rw [embeddingCosineSim_def, abs_div, abs_of_pos hpos]
  exact (div_le_one hpos).mpr (abs_real_inner_le_norm (rowVec Z i) (rowVec Z j))

/-- The mean `k`-nearest-neighbor overlap
`D_{NN@k}(Z, Z̃) = (1 / |S|) ∑_{i ∈ S} |N_k(i; Z) ∩ N_k(i; Z̃)| / k` over `S : Finset V`. -/
def knnOverlap {V : Type*} [DecidableEq V]
    (N_Z N_Ztilde : V → Finset V) (S : Finset V) (k : ℕ) : ℝ :=
  (1 / (S.card : ℝ)) * ∑ i ∈ S, ((N_Z i ∩ N_Ztilde i).card : ℝ) / (k : ℝ)

/-- Definitional unfolding of `knnOverlap`. -/
theorem knnOverlap_def {V : Type*} [DecidableEq V]
    (N_Z N_Ztilde : V → Finset V) (S : Finset V) (k : ℕ) :
    knnOverlap N_Z N_Ztilde S k =
      (1 / (S.card : ℝ)) * ∑ i ∈ S, ((N_Z i ∩ N_Ztilde i).card : ℝ) / (k : ℝ) := by rfl

/-- The `k`-nearest-neighbor overlap is always nonnegative. -/
theorem knnOverlap_nonneg {V : Type*} [DecidableEq V]
    (N_Z N_Ztilde : V → Finset V) (S : Finset V) (k : ℕ) : 0 ≤ knnOverlap N_Z N_Ztilde S k := by
  rw [knnOverlap]; refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- The `k`-nearest-neighbor overlap is symmetric in `N_Z` and `N_Ztilde`. -/
theorem knnOverlap_comm {V : Type*} [DecidableEq V]
    (N_Z N_Ztilde : V → Finset V) (S : Finset V) (k : ℕ) :
    knnOverlap N_Z N_Ztilde S k = knnOverlap N_Ztilde N_Z S k := by
  rw [knnOverlap, knnOverlap]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.inter_comm]

/-- If `S` is nonempty, `0 < k`, and every neighborhood `N_Z i` for `i ∈ S` has cardinality at
most `k`, then the mean `k`-nearest-neighbor overlap is at most `1`. -/
theorem knnOverlap_le_one {V : Type*} [DecidableEq V]
    (N_Z N_Ztilde : V → Finset V) (S : Finset V) (k : ℕ)
    (hS : S.Nonempty) (hk : 0 < k) (hN : ∀ i ∈ S, (N_Z i).card ≤ k) :
    knnOverlap N_Z N_Ztilde S k ≤ 1 := by
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hterm : ∀ i ∈ S, ((N_Z i ∩ N_Ztilde i).card : ℝ) / (k : ℝ) ≤ 1 := fun i hi ↦
    (div_le_one hk_pos).mpr
      (Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans (hN i hi)))
  rw [knnOverlap_def]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel₀ hcard])

/-- Predicate characterizing a set `N : Finset V` of `k` nodes with largest cosine similarity to
node `i` in embedding matrix `Z` (Appendix B.4): `|N| = k` and every `u ∈ N` has cosine similarity
to `i` at least as large as every `v ∉ N`. -/
def IsKNNSet {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i : V) (k : ℕ) (N : Finset V) :
    Prop :=
  N.card = k ∧ ∀ u ∈ N, ∀ v ∉ N, embeddingCosineSim Z i v ≤ embeddingCosineSim Z i u

/-- Definitional unfolding of `IsKNNSet`. -/
theorem isKNNSet_def {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i : V) (k : ℕ)
    (N : Finset V) :
    IsKNNSet Z i k N =
      (N.card = k ∧ ∀ u ∈ N, ∀ v ∉ N, embeddingCosineSim Z i v ≤ embeddingCosineSim Z i u) := by
  rfl

/-- Characterization of `IsKNNSet` as cardinality `k` together with top-`k` cosine-similarity
dominance. -/
@[simp, grind =]
theorem isKNNSet_iff {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i : V) (k : ℕ)
    (N : Finset V) :
    IsKNNSet Z i k N ↔
      N.card = k ∧ ∀ u ∈ N, ∀ v ∉ N, embeddingCosineSim Z i v ≤ embeddingCosineSim Z i u := by
  rfl

/-- Zero-distortion baseline for `k`-nearest-neighbor overlap: when `S` is nonempty, `0 < k`,
and every neighborhood `N_Z i` for `i ∈ S` has cardinality `k`, `knnOverlap N_Z N_Z S k = 1`. -/
theorem knnOverlap_self_eq_one {V : Type*} [DecidableEq V]
    (N_Z : V → Finset V) (S : Finset V) (k : ℕ)
    (hS : S.Nonempty) (hk : 0 < k) (hcard : ∀ i ∈ S, (N_Z i).card = k) :
    knnOverlap N_Z N_Z S k = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [knnOverlap_def]
  have hsum : ∑ i ∈ S, ((N_Z i ∩ N_Z i).card : ℝ) / (k : ℝ) = (S.card : ℝ) := by
    calc
      ∑ i ∈ S, ((N_Z i ∩ N_Z i).card : ℝ) / (k : ℝ)
          = ∑ _i ∈ S, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.inter_self, hcard i hi, div_self hk_ne]
      _ = (S.card : ℝ) := by simp
  rw [hsum, one_div, inv_mul_cancel₀ hS_ne]

/-- Zero-distortion baseline for `k`-nearest-neighbor overlap when each `N_Z i` (`i ∈ S`) is a
top-`k` cosine-similarity neighborhood under `Z`. -/
theorem knnOverlap_self_eq_one_of_isKNNSet {V : Type*} [DecidableEq V] {d : ℕ}
    {Z : Matrix V (Fin d) ℝ} (N_Z : V → Finset V) (S : Finset V) (k : ℕ)
    (hS : S.Nonempty) (hk : 0 < k) (hknn : ∀ i ∈ S, IsKNNSet Z i k (N_Z i)) :
    knnOverlap N_Z N_Z S k = 1 :=
  knnOverlap_self_eq_one N_Z S k hS hk fun i hi ↦ (hknn i hi).1

/-! ### Concrete Intended-Domain 2-Layer GNN Non-Vacuity Witness -/

/-- Layer dimension sequence `d_k = 2` for the concrete 2-layer `Fin 3` GNN witness. -/
abbrev witnessDim : ℕ → ℕ := fun _ ↦ 2

/-- Filter polynomial sequence `p_k = syntheticFilterPoly` for the concrete 2-layer GNN witness. -/
def witnessFilterSeq : ℕ → Polynomial ℝ := fun _ ↦ syntheticFilterPoly

/-- Nonlinear activation sequence `σ_k(x) = sin x` for the concrete 2-layer GNN witness. -/
def witnessActivationSeq : ℕ → ℝ → ℝ := fun _ ↦ Real.sin

/-- Lipschitz constant sequence `L_{σ_k} = 1` for `witnessActivationSeq`. -/
def witnessLipschitzSeq : ℕ → ℝ := fun _ ↦ 1

/-- Each activation in `witnessActivationSeq` is `1`-Lipschitz. -/
theorem witnessActivationSeq_lipschitz (j : ℕ) (x y : ℝ) :
    |witnessActivationSeq j x - witnessActivationSeq j y| ≤ witnessLipschitzSeq j * |x - y| := by
  simp only [witnessActivationSeq, witnessLipschitzSeq, one_mul]; exact Real.abs_sin_sub_sin_le x y

/-- Concrete non-constant nonzero `3 × 2` input feature matrix with `X_{i,j} = 1` if `i = j`
and `0` otherwise. -/
def witnessInput : Matrix (Fin 3) (Fin (witnessDim 0)) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0

/-- The concrete input feature matrix `witnessInput` is non-zero. -/
theorem witnessInput_ne_zero : witnessInput ≠ 0 := by
  intro h; have h00 := congrFun (congrFun h 0) 0; simp [witnessInput] at h00

/-- The Frobenius norm of `witnessInput` is bounded by `2` (its squared Frobenius norm is `2`). -/
theorem frobNorm_witnessInput_le : frobNorm witnessInput ≤ 2 := by
  refine (sq_le_sq₀ (frobNorm_nonneg _) (by norm_num)).mp ?_
  rw [frobNorm_sq_eq_sum, Fin.sum_univ_three]
  simp only [witnessDim, Fin.sum_univ_two, witnessInput, Matrix.of_apply]; norm_num

/-- The witness input distinguishes `witnessLaplacian` from `witnessSparsifier`:
`witnessLaplacian * witnessInput ≠ witnessSparsifier * witnessInput`. -/
theorem witnessLaplacian_mul_witnessInput_ne :
    witnessLaplacian * witnessInput ≠ witnessSparsifier * witnessInput := by
  intro h; apply witnessLaplacian_ne_witnessSparsifier
  have hcol0 : ∀ i : Fin 3, witnessLaplacian i 0 = witnessSparsifier i 0 := fun i ↦ by
    have hi := congrFun (congrFun h i) 0
    simp only [Matrix.mul_apply, witnessInput, Matrix.of_apply, Fin.sum_univ_three] at hi
    simpa using hi
  have hcol1 : ∀ i : Fin 3, witnessLaplacian i 1 = witnessSparsifier i 1 := fun i ↦ by
    have hi := congrFun (congrFun h i) 1
    simp only [Matrix.mul_apply, witnessInput, Matrix.of_apply, Fin.sum_univ_three] at hi
    simpa using hi
  ext i j; fin_cases j
  · exact hcol0 i
  · exact hcol1 i
  · have hL := congrFun witnessLaplacian_mulVec_one i
    have hLt := congrFun witnessSparsifier_mulVec_one i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_one, Pi.zero_apply] at hL hLt
    have h0 := hcol0 i; have h1 := hcol1 i
    change witnessLaplacian i 2 = witnessSparsifier i 2; linarith

/-- Concrete non-zero weight matrix sequence `W_k = I_2` for the 2-layer GNN witness. -/
def witnessWeights : ∀ k : ℕ, Matrix (Fin (witnessDim k)) (Fin (witnessDim (k + 1))) ℝ := fun _ ↦ 1

/-- Every weight matrix in `witnessWeights` is non-zero. -/
theorem witnessWeights_ne_zero (k : ℕ) : witnessWeights k ≠ 0 := by
  intro h; have h00 := congrFun (congrFun h 0) 0; simp [witnessWeights] at h00

/-- Every weight matrix in `witnessWeights` has Euclidean operator norm at most `1`. -/
theorem opNorm_witnessWeights_le (k : ℕ) : opNorm (witnessWeights k) ≤ 1 := by
  dsimp [witnessWeights]; exact opNorm_one_le

/-- Concrete nonempty 2-node class subset `S = {0, 1} ⊆ Fin 3`. -/
def witnessClass : Finset (Fin 3) := {0, 1}

/-- The concrete class subset `witnessClass` is nonempty. -/
theorem witnessClass_nonempty : witnessClass.Nonempty := ⟨0, by simp [witnessClass]⟩

/-- The depth-1 hidden representations produced by `witnessLaplacian` and `witnessSparsifier` on
`witnessInput` are distinct: `H^{(1)}(L) ≠ H^{(1)}(L̃)`. -/
theorem witness_gnnHidden_one_ne :
    gnnHidden witnessDim witnessFilterSeq witnessActivationSeq
        witnessWeights witnessLaplacian witnessInput 1 ≠
      gnnHidden witnessDim witnessFilterSeq witnessActivationSeq
        witnessWeights witnessSparsifier witnessInput 1 := by
  intro h
  have h00 :
      (gnnHidden witnessDim witnessFilterSeq witnessActivationSeq
          witnessWeights witnessLaplacian witnessInput 1) 0 0 =
        (gnnHidden witnessDim witnessFilterSeq witnessActivationSeq
          witnessWeights witnessSparsifier witnessInput 1) 0 0 :=
    congrFun (congrFun h 0) 0
  have hL :
      (polyFilter syntheticFilterPoly witnessLaplacian * witnessInput * witnessWeights 0) 0 0 =
        (7 / 10 : ℝ) := by
    rw [polyFilter_syntheticFilterPoly, witnessLaplacian_eq]
    simp [witnessWeights, witnessInput, Fin.sum_univ_three, sq, Matrix.mul_apply]
    norm_num
  have hLt :
      (polyFilter syntheticFilterPoly witnessSparsifier * witnessInput * witnessWeights 0) 0 0 =
        (127 / 160 : ℝ) := by
    rw [polyFilter_syntheticFilterPoly, witnessSparsifier_eq]
    simp [witnessWeights, witnessInput, Fin.sum_univ_three, sq, Matrix.mul_apply]
    norm_num
  simp only [gnnHidden_succ, gnnHidden_zero, Matrix.map_apply, witnessFilterSeq,
    witnessActivationSeq] at h00
  rw [hL, hLt] at h00
  have hlt : Real.sin (7 / 10 : ℝ) < Real.sin (127 / 160 : ℝ) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
      (by norm_num)
  exact hlt.ne h00

/-- Joint non-vacuous instantiation of multilayer representation stability, Gram matrix stability,
pairwise squared-distance preservation, and class-statistics stability on the concrete 2-layer
`Fin 3` polynomial-filter GNN over `witnessLaplacian` and `witnessSparsifier`. -/
theorem witness_gnn_geometry_stability :
    let Z := gnnFinal witnessDim witnessFilterSeq witnessActivationSeq
      witnessWeights 2 witnessLaplacian witnessInput
    let Ztilde := gnnFinal witnessDim witnessFilterSeq witnessActivationSeq
      witnessWeights 2 witnessSparsifier witnessInput
    let C_rep := repStabilitySeq 3 witnessDim witnessFilterSeq witnessActivationSeq
      witnessLipschitzSeq 2 1 5 2
    let C_gram := gramStabilitySeq 3 witnessDim witnessFilterSeq witnessActivationSeq
      witnessLipschitzSeq 2 1 5 2
    let B_Z := hiddenFrobBound 3 witnessDim witnessFilterSeq witnessActivationSeq
      witnessLipschitzSeq 2 1 5 2
    frobNorm (Z - Ztilde) ≤ C_rep * (1 / 4 : ℝ) ∧
    opNorm (gramMatrix Z - gramMatrix Ztilde) ≤ C_gram * (1 / 4 : ℝ) ∧
    frobNorm (gramMatrix Z - gramMatrix Ztilde) ≤ C_gram * (1 / 4 : ℝ) ∧
    (∀ i j : Fin 3, |‖rowVec Z i - rowVec Z j‖ ^ 2 - ‖rowVec Ztilde i - rowVec Ztilde j‖ ^ 2| ≤
      4 * C_gram * (1 / 4 : ℝ)) ∧
    ‖classMean Z witnessClass - classMean Ztilde witnessClass‖ ≤
      (1 / Real.sqrt (witnessClass.card : ℝ)) * C_rep * (1 / 4 : ℝ) ∧
    opNorm (classCov Z witnessClass - classCov Ztilde witnessClass) ≤
      (8 * B_Z / Real.sqrt (witnessClass.card : ℝ)) * C_rep * (1 / 4 : ℝ) := by
  dsimp only; have hBW : (0 : ℝ) ≤ 1 := by norm_num
  have hσ : ∀ j < 2, ∀ x y : ℝ,
      |witnessActivationSeq j x - witnessActivationSeq j y| ≤ witnessLipschitzSeq j * |x - y| :=
    fun j _ ↦ witnessActivationSeq_lipschitz j
  have hW : ∀ j < 2, opNorm (witnessWeights j) ≤ 1 := fun j _ ↦ opNorm_witnessWeights_le j
  have hG := opNorm_and_frobNorm_gramMatrix_gnnFinal_sub_le witnessDim witnessFilterSeq
    witnessActivationSeq witnessLipschitzSeq witnessWeights 2 witnessInput
    witnessLaplacian_posSemidef witness_isSpectralSparsifier opNorm_witnessLaplacian_le
    opNorm_witnessSparsifier_le frobNorm_witnessInput_le hBW hσ hW
  simp only [Fintype.card_fin] at hG
  refine ⟨?_, hG.1, hG.2, fun i j ↦ ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using frobNorm_gnnFinal_sub_le witnessDim witnessFilterSeq
      witnessActivationSeq witnessLipschitzSeq witnessWeights 2 witnessInput
      witnessLaplacian_posSemidef witness_isSpectralSparsifier opNorm_witnessLaplacian_le
      opNorm_witnessSparsifier_le frobNorm_witnessInput_le hσ hW
  · simpa only [Fintype.card_fin] using pairwise_distance_preservation witnessDim witnessFilterSeq
      witnessActivationSeq witnessLipschitzSeq witnessWeights 2 witnessInput
      witnessLaplacian_posSemidef witness_isSpectralSparsifier opNorm_witnessLaplacian_le
      opNorm_witnessSparsifier_le frobNorm_witnessInput_le hBW hσ hW i j
  · simpa only [Fintype.card_fin] using class_mean_stability_gnnFinal witnessDim witnessFilterSeq
      witnessActivationSeq witnessLipschitzSeq witnessWeights 2 witnessInput witnessClass
      witnessClass_nonempty witnessLaplacian_posSemidef witness_isSpectralSparsifier
      opNorm_witnessLaplacian_le opNorm_witnessSparsifier_le frobNorm_witnessInput_le hσ hW
  · simpa only [Fintype.card_fin] using class_cov_stability_gnnFinal_uniform witnessDim
      witnessFilterSeq witnessActivationSeq witnessLipschitzSeq witnessWeights 2 witnessInput
      witnessClass witnessClass_nonempty witnessLaplacian_posSemidef witness_isSpectralSparsifier
      opNorm_witnessLaplacian_le opNorm_witnessSparsifier_le frobNorm_witnessInput_le hBW hσ hW

end Papers.arxiv_2605_01136
