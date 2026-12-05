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

public import Papers.arxiv_2605_01136.OperatorStability

/-!
# Multilayer Representation Stability, Gram Stability, and Pairwise Distance Preservation

This module formalizes multilayer representation stability (Theorem 2), Gram-matrix perturbation
bounds in the Euclidean operator and Frobenius norms (Theorem 3), and pairwise squared-distance
preservation (Corollary 1) from Sanjukta Krishnagopal, *Spectral Graph Sparsification
Preserves Representation Geometry in Graph Neural Networks* (`arXiv:2605.01136v2`), under
standard Lean axioms.

## Main declarations

* `hiddenFrobBound`, `frobNorm_gnnHidden_le`, `opNorm_gnnHidden_le`: forward norm bounds $B'_k$.
* `layerAlpha`, `layerBeta`, `repStabilitySeq`, `repStabilitySeq_eq_sum_prod`,
  `frobNorm_gnnFinal_sub_le_sum_prod`, `repStabilityConst`,
  `multilayer_representation_stability_explicit`, `multilayer_representation_stability`:
  layerwise perturbation recursion, closed-form expansion, and
  $\|Z - \widetilde{Z}\|_F \le C_{\mathrm{rep}} \varepsilon$.
* `hiddenFrobScaleConst`, `repStabilityScaleConst`, `hiddenFrobBound_le_mul_sqrt`,
  `repStabilitySeq_le_mul_sqrt`, `frobNorm_gnnFinal_sub_le_mul_sqrt`:
  node-count-independent $O(\sqrt{n})$ graph-size scaling bounds.
* `gramMatrix`, `opNorm_gramMatrix_sub_le`, `frobNorm_gramMatrix_sub_le`, `gramStabilitySeq`,
  `gramStabilityConst`, `opNorm_and_frobNorm_gramMatrix_gnnFinal_sub_le`, `gram_matrix_stability`:
  Gram matrix $Z Z^\top$ and its spectral and Frobenius stability bounds.
* `rowVec`, `abs_norm_rowVec_sub_sq_sub_le`, `abs_norm_rowVec_sub_sq_sub_le_of_gram_bound`,
  `pairwise_distance_preservation`, `pairwise_distance_preservation_const`,
  `pairwise_distance_preservation_exists`, `gram_and_pairwise_distance_stability`:
  node embeddings $z_i$ and pairwise squared-distance preservation ($4 C_{\mathrm{gram},2}
  \varepsilon$).

## Source correspondence

* Section 2.3, Theorem 2 (`\label{thm:multilayer_stability}`) and Appendix A.3
  (`\label{app:multilayer_stability}`): `hiddenFrobBound`, `frobNorm_gnnHidden_le`, `layerAlpha`,
  `layerBeta`, `repStabilitySeq`, `repStabilitySeq_eq_sum_prod`, `frobNorm_gnnFinal_sub_le`,
  `frobNorm_gnnFinal_sub_le_sum_prod`, `repStabilityConst`,
  `multilayer_representation_stability_explicit`, `multilayer_representation_stability`,
  `hiddenFrobScaleConst`, `repStabilityScaleConst`, `hiddenFrobBound_le_mul_sqrt`,
  `repStabilitySeq_le_mul_sqrt`, `frobNorm_gnnFinal_sub_le_mul_sqrt`.
* Section 2.4, Theorem 3 (`\label{thm:gram_stability}`) and Appendix A.4
  (`\label{app:gram_stability}`): `gramMatrix`, `opNorm_gramMatrix_sub_le`,
  `frobNorm_gramMatrix_sub_le`, `gramStabilitySeq`, `gramStabilityConst`, `gram_matrix_stability`.
* Section 2.4, Corollary 1 (`\label{cor:distance_preservation}`) and Appendix A.5
  (`\label{app:geometry_corollaries}`): `rowVec`, `norm_rowVec_sub_sq_eq_gramMatrix`,
  `abs_norm_rowVec_sub_sq_sub_le`, `abs_norm_rowVec_sub_sq_sub_le_of_gram_bound`,
  `pairwise_distance_preservation`, `pairwise_distance_preservation_const`,
  `pairwise_distance_preservation_exists`, `gram_and_pairwise_distance_stability`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_01136

open Matrix WithLp
open scoped BigOperators Matrix InnerProductSpace

/-! ### Multilayer Representation Stability -/

/-- If a scalar function `σ : ℝ → ℝ` is `L_σ`-Lipschitz, then `0 ≤ L_σ`. -/
private theorem lipschitz_const_nonneg {σ : ℝ → ℝ} {L_σ : ℝ}
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) : 0 ≤ L_σ := by
  have h := hσ 1 0; rw [sub_zero, abs_one, mul_one] at h; exact (abs_nonneg _).trans h

/-- Recursive uniform Frobenius-norm upper bound `B'_k` on the layer-`k` hidden representation
`H^{(k)}` of an `n`-node multilayer polynomial-filter GNN. -/
def hiddenFrobBound (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) : ℕ → ℝ
  | 0 => B_X
  | k + 1 =>
    L_σ k * polyNormBound (p k) B_L * B_W * hiddenFrobBound n d p σ L_σ B_X B_W B_L k +
      |σ k 0| * Real.sqrt ((n : ℝ) * (d (k + 1) : ℝ))

/-- At layer `0`, the uniform hidden Frobenius bound `B'_0` equals `B_X`. -/
@[simp, grind =]
theorem hiddenFrobBound_zero (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) :
    hiddenFrobBound n d p σ L_σ B_X B_W B_L 0 = B_X := by rfl

/-- At layer `k + 1`, `B'_{k+1} = L_{σ_k} M_k B_W B'_k + |σ_k(0)| √(n d_{k+1})`. -/
@[simp, grind =]
theorem hiddenFrobBound_succ (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) (k : ℕ) :
    hiddenFrobBound n d p σ L_σ B_X B_W B_L (k + 1) =
      L_σ k * polyNormBound (p k) B_L * B_W * hiddenFrobBound n d p σ L_σ B_X B_W B_L k +
        |σ k 0| * Real.sqrt ((n : ℝ) * (d (k + 1) : ℝ)) := by rfl

/-- The uniform hidden Frobenius bound `B'_k` is nonnegative whenever `B_X, B_W, B_L ≥ 0` and
`L_σ j ≥ 0` for all `j < k`. -/
theorem hiddenFrobBound_nonneg (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {B_X B_W B_L : ℝ}
    (hBX : 0 ≤ B_X) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L) {k : ℕ} (hLσ : ∀ j < k, 0 ≤ L_σ j) :
    0 ≤ hiddenFrobBound n d p σ L_σ B_X B_W B_L k := by
  induction k with
  | zero => exact hBX
  | succ k ih =>
    rw [hiddenFrobBound_succ]; have hLk := hLσ k (Nat.lt_succ_self k)
    have hMk := polyNormBound_nonneg (p k) hBL
    have hih := ih fun j hj ↦ hLσ j (Nat.lt_succ_of_lt hj); positivity

/-- Uniform forward Frobenius-norm bound across layers of a polynomial-filter GNN:
if `‖X‖_F ≤ B_X`, `‖L‖₂ ≤ B_L`, and for all `j < k` the activation `σ j` is `L_σ j`-Lipschitz and
`‖W j‖₂ ≤ B_W` (with `0 ≤ B_W`), then `‖H^{(k)}‖_F ≤ B'_k`. -/
theorem frobNorm_gnnHidden_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ)
    {B_X B_W B_L : ℝ} (hX : frobNorm X ≤ B_X) (hBW : 0 ≤ B_W) (hBL : opNorm L ≤ B_L)
    {k : ℕ} (hLσ : ∀ j < k, 0 ≤ L_σ j)
    (hσ : ∀ j < k, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < k, opNorm (W j) ≤ B_W) :
    frobNorm (gnnHidden d p σ W L X k) ≤
      hiddenFrobBound (Fintype.card V) d p σ L_σ B_X B_W B_L k := by
  have hBX : 0 ≤ B_X := (frobNorm_nonneg X).trans hX
  have hBL_nonneg : 0 ≤ B_L := (opNorm_nonneg L).trans hBL
  induction k with
  | zero => simpa only [gnnHidden_zero, hiddenFrobBound_zero] using hX
  | succ k ih =>
    rw [gnnHidden_succ, hiddenFrobBound_succ]
    have hLk := hLσ k (Nat.lt_succ_self k); have hσk := hσ k (Nat.lt_succ_self k)
    have hWk := hW k (Nat.lt_succ_self k)
    have hLσ_lt : ∀ j < k, 0 ≤ L_σ j := fun j hj ↦ hLσ j (Nat.lt_succ_of_lt hj)
    have hih := ih hLσ_lt (fun j hj ↦ hσ j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hW j (Nat.lt_succ_of_lt hj))
    have hBk_nonneg := hiddenFrobBound_nonneg (Fintype.card V) d p σ L_σ hBX hBW hBL_nonneg hLσ_lt
    have hmap := frobNorm_map_le hLk hσk (polyFilter (p k) L * gnnHidden d p σ W L X k * W k)
    simp only [Fintype.card_fin] at hmap
    have hA := opNorm_polyFilter_le (p k) hBL; have hM := polyNormBound_nonneg (p k) hBL_nonneg
    have hprod : frobNorm (polyFilter (p k) L * gnnHidden d p σ W L X k * W k) ≤
        polyNormBound (p k) B_L * B_W *
          hiddenFrobBound (Fintype.card V) d p σ L_σ B_X B_W B_L k := by
      have h1 := (frobNorm_mul_opNorm_le
        (polyFilter (p k) L * gnnHidden d p σ W L X k) (W k)).trans
        (mul_le_mul_of_nonneg_right (frobNorm_opNorm_mul_le _ _) (opNorm_nonneg (W k)))
      have h2 := mul_le_mul (mul_le_mul hA hih (frobNorm_nonneg _) hM) hWk
        (opNorm_nonneg _) (mul_nonneg hM hBk_nonneg)
      exact (h1.trans h2).trans_eq (by ring)
    have hstep := add_le_add_left (mul_le_mul_of_nonneg_left hprod hLk)
      (|σ k 0| * Real.sqrt ((Fintype.card V : ℝ) * (d (k + 1) : ℝ)))
    exact (hmap.trans hstep).trans_eq (by ring)

/-- Uniform forward Euclidean operator-norm bound across layers: `‖H^{(k)}‖₂ ≤ B'_k`. -/
theorem opNorm_gnnHidden_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ)
    (L : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ)
    {B_X B_W B_L : ℝ} (hX : frobNorm X ≤ B_X) (hBW : 0 ≤ B_W) (hBL : opNorm L ≤ B_L)
    {k : ℕ} (hLσ : ∀ j < k, 0 ≤ L_σ j)
    (hσ : ∀ j < k, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < k, opNorm (W j) ≤ B_W) :
    opNorm (gnnHidden d p σ W L X k) ≤
      hiddenFrobBound (Fintype.card V) d p σ L_σ B_X B_W B_L k :=
  (opNorm_le_frobNorm _).trans (frobNorm_gnnHidden_le d p σ L_σ W L X hX hBW hBL hLσ hσ hW)

/-- The additive layerwise perturbation coefficient `α_k = L_{σ_k} B_W C_{p_k} B'_k`. -/
def layerAlpha (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) (k : ℕ) : ℝ :=
  L_σ k * B_W * polyStabilityConst (p k) B_L * hiddenFrobBound n d p σ L_σ B_X B_W B_L k

/-- The multiplicative layerwise amplification factor `β_k = L_{σ_k} B_W M_k`. -/
def layerBeta (p : ℕ → Polynomial ℝ) (L_σ : ℕ → ℝ) (B_W B_L : ℝ) (k : ℕ) : ℝ :=
  L_σ k * B_W * polyNormBound (p k) B_L

/-- The recursive layer-`k` representation stability coefficient sequence satisfying
`c_0 = 0` and `c_{k+1} = α_k + β_k c_k`. -/
def repStabilitySeq (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    layerAlpha n d p σ L_σ B_X B_W B_L k +
      layerBeta p L_σ B_W B_L k * repStabilitySeq n d p σ L_σ B_X B_W B_L k

/-- At layer `0`, the representation stability coefficient is `0`. -/
@[simp, grind =]
theorem repStabilitySeq_zero (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) :
    repStabilitySeq n d p σ L_σ B_X B_W B_L 0 = 0 := by rfl

/-- At layer `k + 1`, `c_{k+1} = α_k + β_k c_k`. -/
@[simp, grind =]
theorem repStabilitySeq_succ (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) (k : ℕ) :
    repStabilitySeq n d p σ L_σ B_X B_W B_L (k + 1) =
      layerAlpha n d p σ L_σ B_X B_W B_L k +
        layerBeta p L_σ B_W B_L k * repStabilitySeq n d p σ L_σ B_X B_W B_L k := by rfl

/-- The layerwise representation stability coefficient `repStabilitySeq` is nonnegative whenever
`B_X, B_W, B_L ≥ 0` and `L_σ j ≥ 0` for all `j < k`. -/
theorem repStabilitySeq_nonneg (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {B_X B_W B_L : ℝ}
    (hBX : 0 ≤ B_X) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L) {k : ℕ} (hLσ : ∀ j < k, 0 ≤ L_σ j) :
    0 ≤ repStabilitySeq n d p σ L_σ B_X B_W B_L k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [repStabilitySeq_succ, layerAlpha, layerBeta]
    have hLk := hLσ k (Nat.lt_succ_self k); have hCp := polyStabilityConst_nonneg (p k) hBL
    have hMk := polyNormBound_nonneg (p k) hBL
    have hBk := hiddenFrobBound_nonneg n d p σ L_σ hBX hBW hBL
      fun j hj ↦ hLσ j (Nat.lt_succ_of_lt hj)
    have hih := ih fun j hj ↦ hLσ j (Nat.lt_succ_of_lt hj); positivity

/-- Explicit closed-form expansion of `repStabilitySeq` (Section 2.3):
`repStabilitySeq n d p σ L_σ B_X B_W B_L K` equals
`∑ j ∈ Finset.range K, α_j ∏ l ∈ Finset.Ico (j + 1) K, β_l`. -/
theorem repStabilitySeq_eq_sum_prod (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) (K : ℕ) :
    repStabilitySeq n d p σ L_σ B_X B_W B_L K =
      ∑ j ∈ Finset.range K,
        layerAlpha n d p σ L_σ B_X B_W B_L j *
          ∏ l ∈ Finset.Ico (j + 1) K, layerBeta p L_σ B_W B_L l := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [repStabilitySeq_succ, ih, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
      mul_one, Finset.mul_sum, add_comm]
    refine congrArg (· + layerAlpha n d p σ L_σ B_X B_W B_L K) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [Finset.prod_Ico_succ_top (Finset.mem_range.mp hj)]; ring

/-- One-step layerwise Frobenius perturbation inequality:
`‖H^{(k+1)} - H̃^{(k+1)}‖_F ≤ L_{σ_k} B_W (‖p_k(L) - p_k(L̃)‖₂ ‖H^{(k)}‖_F +
‖p_k(L̃)‖₂ ‖H^{(k)} - H̃^{(k)}‖_F)`. -/
theorem frobNorm_gnnHidden_succ_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ)
    (L Ltilde : Matrix V V ℝ) (X : Matrix V (Fin (d 0)) ℝ)
    {B_W : ℝ} (k : ℕ) (hLk : 0 ≤ L_σ k)
    (hσk : ∀ x y : ℝ, |σ k x - σ k y| ≤ L_σ k * |x - y|) (hWk : opNorm (W k) ≤ B_W) :
    frobNorm (gnnHidden d p σ W L X (k + 1) - gnnHidden d p σ W Ltilde X (k + 1)) ≤
      L_σ k * B_W *
        (opNorm (polyFilter (p k) L - polyFilter (p k) Ltilde) *
          frobNorm (gnnHidden d p σ W L X k) +
          opNorm (polyFilter (p k) Ltilde) *
            frobNorm (gnnHidden d p σ W L X k - gnnHidden d p σ W Ltilde X k)) := by
  rw [gnnHidden_succ, gnnHidden_succ]
  let A : Matrix V V ℝ := polyFilter (p k) L; let Atilde : Matrix V V ℝ := polyFilter (p k) Ltilde
  let H : Matrix V (Fin (d k)) ℝ := gnnHidden d p σ W L X k
  let Htilde : Matrix V (Fin (d k)) ℝ := gnnHidden d p σ W Ltilde X k
  have hsplit : A * H * W k - Atilde * Htilde * W k =
      (A - Atilde) * H * W k + Atilde * (H - Htilde) * W k := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
  have hterm1 : frobNorm ((A - Atilde) * H * W k) ≤ B_W * (opNorm (A - Atilde) * frobNorm H) :=
    ((frobNorm_mul_opNorm_le _ _).trans (mul_le_mul (frobNorm_opNorm_mul_le _ _) hWk
      (opNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (frobNorm_nonneg _)))).trans_eq (by ring)
  have hterm2 : frobNorm (Atilde * (H - Htilde) * W k) ≤
      B_W * (opNorm Atilde * frobNorm (H - Htilde)) :=
    ((frobNorm_mul_opNorm_le _ _).trans (mul_le_mul (frobNorm_opNorm_mul_le _ _) hWk
      (opNorm_nonneg _) (mul_nonneg (opNorm_nonneg _) (frobNorm_nonneg _)))).trans_eq (by ring)
  have hmap := frobNorm_map_sub_map_le hLk hσk (A * H * W k) (Atilde * Htilde * W k)
  rw [hsplit] at hmap
  exact (hmap.trans (mul_le_mul_of_nonneg_left
    ((frobNorm_add_le _ _).trans (add_le_add hterm1 hterm2)) hLk)).trans_eq (by ring)

/-- Layerwise representation perturbation bound across all layers `k`:
`‖H^{(k)} - H̃^{(k)}‖_F ≤ repStabilitySeq (|V|) d p σ L_σ B_X B_W B_L k * ε`. -/
theorem frobNorm_gnnHidden_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ)
    {B_X B_W B_L : ℝ} (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L) (hX : frobNorm X ≤ B_X) {k : ℕ}
    (hσ : ∀ j < k, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < k, opNorm (W j) ≤ B_W) :
    frobNorm (gnnHidden d p σ W L X k - gnnHidden d p σ W Ltilde X k) ≤
      repStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L k * ε := by
  have hBL_nonneg : 0 ≤ B_L := (opNorm_nonneg L).trans hBL
  induction k with
  | zero => simp
  | succ k ih =>
    have hWk := hW k (Nat.lt_succ_self k); have hBW : 0 ≤ B_W := (opNorm_nonneg (W k)).trans hWk
    have hσk := hσ k (Nat.lt_succ_self k); have hLk := lipschitz_const_nonneg hσk
    have hLσ_lt : ∀ j < k, 0 ≤ L_σ j := fun j hj ↦
      lipschitz_const_nonneg (hσ j (Nat.lt_succ_of_lt hj))
    have hσ_lt : ∀ j < k, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y| := fun j hj ↦
      hσ j (Nat.lt_succ_of_lt hj)
    have hW_lt : ∀ j < k, opNorm (W j) ≤ B_W := fun j hj ↦ hW j (Nat.lt_succ_of_lt hj)
    have hih := ih hσ_lt hW_lt
    have hstep := frobNorm_gnnHidden_succ_sub_le d p σ L_σ W L Ltilde X k hLk hσk hWk
    have hpoly := poly_filter_stability (p k) hL hsp hBL hBLtilde
    have hHk := frobNorm_gnnHidden_le d p σ L_σ W L X hX hBW hBL hLσ_lt hσ_lt hW_lt
    have hAtilde := opNorm_polyFilter_le (p k) hBLtilde
    have h1 := mul_le_mul hpoly hHk (frobNorm_nonneg _)
      (mul_nonneg (polyStabilityConst_nonneg (p k) hBL_nonneg) hsp.eps_nonneg)
    have h2 := mul_le_mul hAtilde hih (frobNorm_nonneg _) (polyNormBound_nonneg (p k) hBL_nonneg)
    rw [repStabilitySeq_succ, layerAlpha, layerBeta]
    exact (hstep.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
      (mul_nonneg hLk hBW))).trans_eq (by ring)

/-- Multilayer representation stability bound at the final depth `K`:
`‖Z - Z̃‖_F ≤ repStabilitySeq (|V|) d p σ L_σ B_X B_W B_L K * ε`. -/
theorem frobNorm_gnnFinal_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L) (hX : frobNorm X ≤ B_X)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) :
    frobNorm (gnnFinal d p σ W K L X - gnnFinal d p σ W K Ltilde X) ≤
      repStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε := by
  simpa only [gnnFinal_def] using
    frobNorm_gnnHidden_sub_le d p σ L_σ W X hL hsp hBL hBLtilde hX hσ hW

/-- Explicit closed-form multilayer representation stability bound at depth `K` (Section 2.3):
`‖Z - Z̃‖_F ≤ (∑_{j=0}^{K-1} α_j ∏_{l=j+1}^{K-1} β_l) ε`. -/
theorem frobNorm_gnnFinal_sub_le_sum_prod {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L) (hX : frobNorm X ≤ B_X)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) :
    frobNorm (gnnFinal d p σ W K L X - gnnFinal d p σ W K Ltilde X) ≤
      (∑ j ∈ Finset.range K,
        layerAlpha (Fintype.card V) d p σ L_σ B_X B_W B_L j *
          ∏ l ∈ Finset.Ico (j + 1) K, layerBeta p L_σ B_W B_L l) * ε := by
  rw [← repStabilitySeq_eq_sum_prod]
  exact frobNorm_gnnFinal_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hσ hW

/-- Strictly positive multilayer representation stability constant
`C_rep = repStabilitySeq n d p σ L_σ B_X B_W B_L K + 1`. -/
def repStabilityConst (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) (K : ℕ) : ℝ :=
  repStabilitySeq n d p σ L_σ B_X B_W B_L K + 1

/-- Definitional unfolding of `repStabilityConst`. -/
theorem repStabilityConst_def (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) (K : ℕ) :
    repStabilityConst n d p σ L_σ B_X B_W B_L K =
      repStabilitySeq n d p σ L_σ B_X B_W B_L K + 1 := by rfl

/-- `repStabilityConst` is strictly positive whenever `B_X, B_W, B_L ≥ 0` and `L_σ j ≥ 0`
for all `j < K`. -/
theorem repStabilityConst_pos (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {B_X B_W B_L : ℝ}
    (hBX : 0 ≤ B_X) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L) {K : ℕ} (hLσ : ∀ j < K, 0 ≤ L_σ j) :
    0 < repStabilityConst n d p σ L_σ B_X B_W B_L K := by
  have h0 := repStabilitySeq_nonneg n d p σ L_σ hBX hBW hBL hLσ; rw [repStabilityConst]; linarith

/-- Explicit multilayer representation stability with `repStabilityConst`:
`0 < C_rep` and `‖Z - Z̃‖_F ≤ C_rep ε`. -/
theorem multilayer_representation_stability_explicit {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L)
    (hX : frobNorm X ≤ B_X) (hBW : 0 ≤ B_W)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) :
    0 < repStabilityConst (Fintype.card V) d p σ L_σ B_X B_W B_L K ∧
      frobNorm (gnnFinal d p σ W K L X - gnnFinal d p σ W K Ltilde X) ≤
        repStabilityConst (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε := by
  have hBX : 0 ≤ B_X := (frobNorm_nonneg X).trans hX
  have hBL_nonneg : 0 ≤ B_L := (opNorm_nonneg L).trans hBL
  have hLσ : ∀ j < K, 0 ≤ L_σ j := fun j hj ↦ lipschitz_const_nonneg (hσ j hj)
  refine ⟨repStabilityConst_pos (Fintype.card V) d p σ L_σ hBX hBW hBL_nonneg hLσ, ?_⟩
  have hseq := frobNorm_gnnFinal_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hσ hW
  have hle : repStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K ≤
      repStabilityConst (Fintype.card V) d p σ L_σ B_X B_W B_L K := by
    rw [repStabilityConst]; linarith
  exact hseq.trans (mul_le_mul_of_nonneg_right hle hsp.eps_nonneg)

/-- Multilayer representation stability: there exists a constant `C_rep > 0`, depending only on the
network depth `K`, node count, layer dimensions `d`, filter polynomials `p`, activations `σ`,
Lipschitz constants `L_σ`, and bounds `B_X, B_W, B_L`, such that for all positive-semidefinite
graph operators `L`, `ε`-spectral sparsifiers `Ltilde`, inputs `X`, and weight sequences `W`
satisfying the boundedness assumptions, `‖Z - Z̃‖_F ≤ C_rep ε`. -/
theorem multilayer_representation_stability {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (K : ℕ) {B_X B_W B_L : ℝ} (hBX : 0 ≤ B_X) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|) :
    ∃ C_rep > 0,
      ∀ {L Ltilde : Matrix V V ℝ} {ε : ℝ} {X : Matrix V (Fin (d 0)) ℝ}
        {W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ},
        L.PosSemidef → IsSpectralSparsifier L Ltilde ε →
        opNorm L ≤ B_L → opNorm Ltilde ≤ B_L →
        frobNorm X ≤ B_X → (∀ j < K, opNorm (W j) ≤ B_W) →
        frobNorm (gnnFinal d p σ W K L X - gnnFinal d p σ W K Ltilde X) ≤ C_rep * ε := by
  have hLσ : ∀ j < K, 0 ≤ L_σ j := fun j hj ↦ lipschitz_const_nonneg (hσ j hj)
  refine ⟨repStabilityConst (Fintype.card V) d p σ L_σ B_X B_W B_L K,
    repStabilityConst_pos (Fintype.card V) d p σ L_σ hBX hBW hBL hLσ, ?_⟩
  intro L Ltilde ε X W hL hsp hOpL hOpLtilde hX hW
  exact (multilayer_representation_stability_explicit d p σ L_σ W K X
    hL hsp hOpL hOpLtilde hX hBW hσ hW).2

/-! #### Graph-Size Scaling ($O(\sqrt{n})$ Dependence) -/

/-- Node-count-independent forward Frobenius scaling constant `B'_{k,\mathrm{scale}}` satisfying
`B'_k ≤ B'_{k,\mathrm{scale}} √n` whenever `B_X ≤ c_X √n`. -/
def hiddenFrobScaleConst (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (c_X B_W B_L : ℝ) : ℕ → ℝ
  | 0 => c_X
  | k + 1 =>
    L_σ k * polyNormBound (p k) B_L * B_W * hiddenFrobScaleConst d p σ L_σ c_X B_W B_L k +
      |σ k 0| * Real.sqrt (d (k + 1) : ℝ)

/-- At layer `0`, `hiddenFrobScaleConst` equals `c_X`. -/
@[simp, grind =]
theorem hiddenFrobScaleConst_zero (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (c_X B_W B_L : ℝ) :
    hiddenFrobScaleConst d p σ L_σ c_X B_W B_L 0 = c_X := by rfl

/-- Recursion step for `hiddenFrobScaleConst`. -/
@[simp, grind =]
theorem hiddenFrobScaleConst_succ (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (c_X B_W B_L : ℝ) (k : ℕ) :
    hiddenFrobScaleConst d p σ L_σ c_X B_W B_L (k + 1) =
      L_σ k * polyNormBound (p k) B_L * B_W * hiddenFrobScaleConst d p σ L_σ c_X B_W B_L k +
        |σ k 0| * Real.sqrt (d (k + 1) : ℝ) := by rfl

/-- `hiddenFrobScaleConst` is nonnegative when `c_X, B_W, B_L ≥ 0` and `L_σ j ≥ 0` (`j < k`). -/
theorem hiddenFrobScaleConst_nonneg (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {c_X B_W B_L : ℝ} (hcX : 0 ≤ c_X) (hBW : 0 ≤ B_W)
    (hBL : 0 ≤ B_L) {k : ℕ} (hLσ : ∀ j < k, 0 ≤ L_σ j) :
    0 ≤ hiddenFrobScaleConst d p σ L_σ c_X B_W B_L k := by
  induction k with
  | zero => exact hcX
  | succ k ih =>
    have hLk := hLσ k (Nat.lt_succ_self k); have hMk := polyNormBound_nonneg (p k) hBL
    have hih := ih fun j hj ↦ hLσ j (Nat.lt_succ_of_lt hj)
    rw [hiddenFrobScaleConst_succ]; positivity

/-- Node-count-independent representation stability scaling constant `C_{\mathrm{rep}}` for
`O(√n)` scaling: `repStabilitySeq n ... K ≤ C * √n` whenever `B_X ≤ c_X √n`. -/
def repStabilityScaleConst (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (c_X B_W B_L : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    L_σ k * B_W * polyStabilityConst (p k) B_L *
        hiddenFrobScaleConst d p σ L_σ c_X B_W B_L k +
      layerBeta p L_σ B_W B_L k * repStabilityScaleConst d p σ L_σ c_X B_W B_L k

/-- At layer `0`, `repStabilityScaleConst` equals `0`. -/
@[simp, grind =]
theorem repStabilityScaleConst_zero (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (c_X B_W B_L : ℝ) :
    repStabilityScaleConst d p σ L_σ c_X B_W B_L 0 = 0 := by rfl

/-- Recursion step for `repStabilityScaleConst`. -/
@[simp, grind =]
theorem repStabilityScaleConst_succ (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (c_X B_W B_L : ℝ) (k : ℕ) :
    repStabilityScaleConst d p σ L_σ c_X B_W B_L (k + 1) =
      L_σ k * B_W * polyStabilityConst (p k) B_L *
          hiddenFrobScaleConst d p σ L_σ c_X B_W B_L k +
        layerBeta p L_σ B_W B_L k * repStabilityScaleConst d p σ L_σ c_X B_W B_L k := by rfl

/-- `repStabilityScaleConst` is nonnegative when `c_X, B_W, B_L ≥ 0` and `L_σ j ≥ 0` (`j < K`). -/
theorem repStabilityScaleConst_nonneg (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {c_X B_W B_L : ℝ} (hcX : 0 ≤ c_X) (hBW : 0 ≤ B_W)
    (hBL : 0 ≤ B_L) {K : ℕ} (hLσ : ∀ j < K, 0 ≤ L_σ j) :
    0 ≤ repStabilityScaleConst d p σ L_σ c_X B_W B_L K := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hLk := hLσ k (Nat.lt_succ_self k); have hCp := polyStabilityConst_nonneg (p k) hBL
    have hMk := polyNormBound_nonneg (p k) hBL
    have hBk := hiddenFrobScaleConst_nonneg d p σ L_σ hcX hBW hBL
      fun j hj ↦ hLσ j (Nat.lt_succ_of_lt hj)
    have hih := ih fun j hj ↦ hLσ j (Nat.lt_succ_of_lt hj)
    rw [repStabilityScaleConst_succ, layerBeta]; positivity

/-- Explicit $O(\sqrt{n})$ forward bound scaling: under `B_X ≤ c_X √n`, `0 ≤ B_W, B_L`, and
`0 ≤ L_σ j` (`j < k`), `hiddenFrobBound n ... k ≤ hiddenFrobScaleConst ... k * √n`. -/
theorem hiddenFrobBound_le_mul_sqrt (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {B_X c_X B_W B_L : ℝ}
    (hBX : B_X ≤ c_X * Real.sqrt (n : ℝ)) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L)
    {k : ℕ} (hLσ : ∀ j < k, 0 ≤ L_σ j) :
    hiddenFrobBound n d p σ L_σ B_X B_W B_L k ≤
      hiddenFrobScaleConst d p σ L_σ c_X B_W B_L k * Real.sqrt (n : ℝ) := by
  induction k with
  | zero => simpa only [hiddenFrobBound_zero, hiddenFrobScaleConst_zero] using hBX
  | succ k ih =>
    rw [hiddenFrobBound_succ, hiddenFrobScaleConst_succ, Real.sqrt_mul (Nat.cast_nonneg n)]
    have hLk := hLσ k (Nat.lt_succ_self k); have hMk := polyNormBound_nonneg (p k) hBL
    have h1 := mul_le_mul_of_nonneg_left (ih fun j hj ↦ hLσ j (Nat.lt_succ_of_lt hj))
      (mul_nonneg (mul_nonneg hLk hMk) hBW)
    refine (add_le_add_left h1 _).trans_eq ?_
    ring

/-- Explicit $O(\sqrt{n})$ representation stability scaling (Section 2.3): under `B_X ≤ c_X √n`,
`0 ≤ B_W, B_L`, `0 ≤ L_σ j` (`j < K`), `repStabilitySeq ≤ repStabilityScaleConst * √n`. -/
theorem repStabilitySeq_le_mul_sqrt (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {B_X c_X B_W B_L : ℝ}
    (hBX : B_X ≤ c_X * Real.sqrt (n : ℝ)) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L)
    {K : ℕ} (hLσ : ∀ j < K, 0 ≤ L_σ j) :
    repStabilitySeq n d p σ L_σ B_X B_W B_L K ≤
      repStabilityScaleConst d p σ L_σ c_X B_W B_L K * Real.sqrt (n : ℝ) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [repStabilitySeq_succ, repStabilityScaleConst_succ, layerAlpha]
    have hLσ_lt : ∀ j < k, 0 ≤ L_σ j := fun j hj ↦ hLσ j (Nat.lt_succ_of_lt hj)
    have hLk := hLσ k (Nat.lt_succ_self k); have hCp := polyStabilityConst_nonneg (p k) hBL
    have hMk := polyNormBound_nonneg (p k) hBL
    have h1 := mul_le_mul_of_nonneg_left
      (hiddenFrobBound_le_mul_sqrt n d p σ L_σ hBX hBW hBL hLσ_lt)
      (mul_nonneg (mul_nonneg hLk hBW) hCp)
    have h2 := mul_le_mul_of_nonneg_left (ih hLσ_lt)
      (show 0 ≤ layerBeta p L_σ B_W B_L k by rw [layerBeta]; positivity)
    exact (add_le_add h1 h2).trans_eq (by ring)

/-- Graph-size scaling of multilayer representation stability (Section 2.3): when
`‖X‖_F ≤ c_X √n` with `n = |V|`, `‖Z - Z̃‖_F ≤ repStabilityScaleConst ... K * √n * ε`. -/
theorem frobNorm_gnnFinal_sub_le_mul_sqrt {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ) {c_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L)
    (hX : frobNorm X ≤ c_X * Real.sqrt (Fintype.card V : ℝ)) (hBW : 0 ≤ B_W)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) :
    frobNorm (gnnFinal d p σ W K L X - gnnFinal d p σ W K Ltilde X) ≤
      repStabilityScaleConst d p σ L_σ c_X B_W B_L K *
        Real.sqrt (Fintype.card V : ℝ) * ε := by
  have hscale := repStabilitySeq_le_mul_sqrt (Fintype.card V) d p σ L_σ
    (B_X := c_X * Real.sqrt (Fintype.card V : ℝ)) (c_X := c_X) le_rfl hBW
    ((opNorm_nonneg L).trans hBL) fun j hj ↦ lipschitz_const_nonneg (hσ j hj)
  exact (frobNorm_gnnFinal_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hσ hW).trans
    (mul_le_mul_of_nonneg_right hscale hsp.eps_nonneg)

/-! ### Gram Matrix Stability -/

/-- The node-embedding Gram matrix `Z Zᵀ : Matrix V V ℝ` of `Z : Matrix V D ℝ`. -/
def gramMatrix {V D : Type*} [Fintype D] (Z : Matrix V D ℝ) : Matrix V V ℝ := Z * Zᵀ

/-- Definitional unfolding of `gramMatrix Z` as `Z * Zᵀ`. -/
theorem gramMatrix_def {V D : Type*} [Fintype D] (Z : Matrix V D ℝ) :
    gramMatrix Z = Z * Zᵀ := by rfl

/-- The `(i, j)` entry of `gramMatrix Z` is the row dot product `∑ a, Z i a * Z j a`. -/
@[simp, grind =]
theorem gramMatrix_apply {V D : Type*} [Fintype D] (Z : Matrix V D ℝ) (i j : V) :
    gramMatrix Z i j = ∑ a : D, Z i a * Z j a := by simp [gramMatrix, Matrix.mul_apply]

/-- Algebraic decomposition: `Z Zᵀ - Z̃ Z̃ᵀ = Z (Z - Z̃)ᵀ + (Z - Z̃) Z̃ᵀ`. -/
theorem gramMatrix_sub_gramMatrix {V D : Type*} [Fintype D] (Z Ztilde : Matrix V D ℝ) :
    gramMatrix Z - gramMatrix Ztilde = Z * (Z - Ztilde)ᵀ + (Z - Ztilde) * Ztildeᵀ := by
  rw [gramMatrix_def, gramMatrix_def, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]; abel

/-- Spectral-norm Gram perturbation bound: `‖Z Zᵀ - Z̃ Z̃ᵀ‖₂ ≤ (‖Z‖₂ + ‖Z̃‖₂) ‖Z - Z̃‖_F`. -/
theorem opNorm_gramMatrix_sub_le {V D : Type*} [Fintype V] [DecidableEq V]
    [Fintype D] [DecidableEq D] (Z Ztilde : Matrix V D ℝ) :
    opNorm (gramMatrix Z - gramMatrix Ztilde) ≤
      (opNorm Z + opNorm Ztilde) * frobNorm (Z - Ztilde) := by
  rw [gramMatrix_sub_gramMatrix]
  have h1 := (opNorm_add_le (Z * (Z - Ztilde)ᵀ) ((Z - Ztilde) * Ztildeᵀ)).trans
    (add_le_add (opNorm_mul_le _ _) (opNorm_mul_le _ _))
  rw [opNorm_transpose, opNorm_transpose] at h1
  exact (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left (opNorm_le_frobNorm _)
    (add_nonneg (opNorm_nonneg Z) (opNorm_nonneg Ztilde)))

/-- Frobenius-norm Gram perturbation bound: `‖Z Zᵀ - Z̃ Z̃ᵀ‖_F ≤ (‖Z‖₂ + ‖Z̃‖₂) ‖Z - Z̃‖_F`. -/
theorem frobNorm_gramMatrix_sub_le {V D : Type*} [Fintype V]
    [Fintype D] [DecidableEq D] (Z Ztilde : Matrix V D ℝ) :
    frobNorm (gramMatrix Z - gramMatrix Ztilde) ≤
      (opNorm Z + opNorm Ztilde) * frobNorm (Z - Ztilde) := by
  classical
  rw [gramMatrix_sub_gramMatrix]
  have h1 := (frobNorm_add_le (Z * (Z - Ztilde)ᵀ) ((Z - Ztilde) * Ztildeᵀ)).trans
    (add_le_add (frobNorm_opNorm_mul_le _ _) (frobNorm_mul_opNorm_le _ _))
  rw [frobNorm_transpose, opNorm_transpose] at h1
  exact h1.trans_eq (by ring)

/-- Explicit Gram-matrix perturbation coefficient
`2 B'_K repStabilitySeq n d p σ L_σ B_X B_W B_L K`. -/
def gramStabilitySeq (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) (K : ℕ) : ℝ :=
  2 * hiddenFrobBound n d p σ L_σ B_X B_W B_L K * repStabilitySeq n d p σ L_σ B_X B_W B_L K

/-- Strictly positive Gram-matrix stability constant
`C_gram = gramStabilitySeq n d p σ L_σ B_X B_W B_L K + 1`. -/
def gramStabilityConst (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) (K : ℕ) : ℝ :=
  gramStabilitySeq n d p σ L_σ B_X B_W B_L K + 1

/-- Definitional unfolding of `gramStabilityConst`. -/
theorem gramStabilityConst_def (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) (B_X B_W B_L : ℝ) (K : ℕ) :
    gramStabilityConst n d p σ L_σ B_X B_W B_L K =
      gramStabilitySeq n d p σ L_σ B_X B_W B_L K + 1 := by rfl

/-- `gramStabilitySeq` is nonnegative whenever `B_X, B_W, B_L ≥ 0` and `L_σ j ≥ 0`
for all `j < K`. -/
theorem gramStabilitySeq_nonneg (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {B_X B_W B_L : ℝ}
    (hBX : 0 ≤ B_X) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L) {K : ℕ} (hLσ : ∀ j < K, 0 ≤ L_σ j) :
    0 ≤ gramStabilitySeq n d p σ L_σ B_X B_W B_L K := by
  rw [gramStabilitySeq]
  have h1 := hiddenFrobBound_nonneg n d p σ L_σ hBX hBW hBL hLσ
  have h2 := repStabilitySeq_nonneg n d p σ L_σ hBX hBW hBL hLσ; positivity

/-- `gramStabilityConst` is strictly positive whenever `B_X, B_W, B_L ≥ 0` and `L_σ j ≥ 0`
for all `j < K`. -/
theorem gramStabilityConst_pos (n : ℕ) (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ)
    (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ) {B_X B_W B_L : ℝ}
    (hBX : 0 ≤ B_X) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L) {K : ℕ} (hLσ : ∀ j < K, 0 ≤ L_σ j) :
    0 < gramStabilityConst n d p σ L_σ B_X B_W B_L K := by
  have h0 := gramStabilitySeq_nonneg n d p σ L_σ hBX hBW hBL hLσ; rw [gramStabilityConst]; linarith

/-- Helper bounding `(‖Z‖₂ + ‖Z̃‖₂) ‖Z - Z̃‖_F ≤ gramStabilitySeq (|V|) d p σ L_σ B_X B_W B_L K * ε`
for the final GNN embeddings `Z` and `Z̃`. -/
private theorem gnnFinal_opNorm_add_mul_frobNorm_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L)
    (hX : frobNorm X ≤ B_X) (hBW : 0 ≤ B_W)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) :
    (opNorm (gnnFinal d p σ W K L X) + opNorm (gnnFinal d p σ W K Ltilde X)) *
        frobNorm (gnnFinal d p σ W K L X - gnnFinal d p σ W K Ltilde X) ≤
      gramStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε := by
  have hBX : 0 ≤ B_X := (frobNorm_nonneg X).trans hX
  have hBL_nonneg : 0 ≤ B_L := (opNorm_nonneg L).trans hBL
  have hLσ : ∀ j < K, 0 ≤ L_σ j := fun j hj ↦ lipschitz_const_nonneg (hσ j hj)
  have hZ : opNorm (gnnFinal d p σ W K L X) ≤
      hiddenFrobBound (Fintype.card V) d p σ L_σ B_X B_W B_L K := by
    rw [gnnFinal_def]; exact opNorm_gnnHidden_le d p σ L_σ W L X hX hBW hBL hLσ hσ hW
  have hZtilde : opNorm (gnnFinal d p σ W K Ltilde X) ≤
      hiddenFrobBound (Fintype.card V) d p σ L_σ B_X B_W B_L K := by
    rw [gnnFinal_def]; exact opNorm_gnnHidden_le d p σ L_σ W Ltilde X hX hBW hBLtilde hLσ hσ hW
  have hdiff := frobNorm_gnnFinal_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hσ hW
  have h0 := hiddenFrobBound_nonneg (Fintype.card V) d p σ L_σ hBX hBW hBL_nonneg hLσ
  have hsum : opNorm (gnnFinal d p σ W K L X) + opNorm (gnnFinal d p σ W K Ltilde X) ≤
      2 * hiddenFrobBound (Fintype.card V) d p σ L_σ B_X B_W B_L K := by linarith
  rw [gramStabilitySeq]
  exact (mul_le_mul hsum hdiff (frobNorm_nonneg _) (by linarith)).trans_eq (by ring)

/-- Spectral-norm Gram matrix perturbation bound for the final GNN embeddings `Z` and `Z̃`:
`‖Z Zᵀ - Z̃ Z̃ᵀ‖₂ ≤ gramStabilitySeq (|V|) d p σ L_σ B_X B_W B_L K * ε`. -/
theorem opNorm_gramMatrix_gnnFinal_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L)
    (hX : frobNorm X ≤ B_X) (hBW : 0 ≤ B_W)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) :
    opNorm (gramMatrix (gnnFinal d p σ W K L X) - gramMatrix (gnnFinal d p σ W K Ltilde X)) ≤
      gramStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε :=
  (opNorm_gramMatrix_sub_le _ _).trans
    (gnnFinal_opNorm_add_mul_frobNorm_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hBW hσ hW)

/-- Frobenius-norm Gram matrix perturbation bound for the final GNN embeddings `Z` and `Z̃`:
`‖Z Zᵀ - Z̃ Z̃ᵀ‖_F ≤ gramStabilitySeq (|V|) d p σ L_σ B_X B_W B_L K * ε`. -/
theorem frobNorm_gramMatrix_gnnFinal_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L)
    (hX : frobNorm X ≤ B_X) (hBW : 0 ≤ B_W)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) :
    frobNorm (gramMatrix (gnnFinal d p σ W K L X) - gramMatrix (gnnFinal d p σ W K Ltilde X)) ≤
      gramStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε :=
  (frobNorm_gramMatrix_sub_le _ _).trans
    (gnnFinal_opNorm_add_mul_frobNorm_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hBW hσ hW)

/-- Combined spectral- and Frobenius-norm Gram matrix stability bounds with `gramStabilitySeq`. -/
theorem opNorm_and_frobNorm_gramMatrix_gnnFinal_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L)
    (hX : frobNorm X ≤ B_X) (hBW : 0 ≤ B_W)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) :
    opNorm (gramMatrix (gnnFinal d p σ W K L X) - gramMatrix (gnnFinal d p σ W K Ltilde X)) ≤
      gramStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε ∧
    frobNorm (gramMatrix (gnnFinal d p σ W K L X) - gramMatrix (gnnFinal d p σ W K Ltilde X)) ≤
      gramStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε :=
  ⟨opNorm_gramMatrix_gnnFinal_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hBW hσ hW,
   frobNorm_gramMatrix_gnnFinal_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hBW hσ hW⟩

/-- Gram matrix stability: there exist constants `C_gram2 > 0` and `C_gramF > 0`, depending only on
the network architecture and uniform bounds, such that for all positive-semidefinite graph operators
`L`, `ε`-spectral sparsifiers `Ltilde`, inputs `X`, and weight sequences `W` satisfying the
boundedness assumptions, both `‖Z Zᵀ - Z̃ Z̃ᵀ‖₂ ≤ C_gram2 ε` and `‖Z Zᵀ - Z̃ Z̃ᵀ‖_F ≤ C_gramF ε`. -/
theorem gram_matrix_stability {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (K : ℕ) {B_X B_W B_L : ℝ} (hBX : 0 ≤ B_X) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|) :
    ∃ C_gram2 > 0, ∃ C_gramF > 0,
      ∀ {L Ltilde : Matrix V V ℝ} {ε : ℝ} {X : Matrix V (Fin (d 0)) ℝ}
        {W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ},
        L.PosSemidef → IsSpectralSparsifier L Ltilde ε →
        opNorm L ≤ B_L → opNorm Ltilde ≤ B_L →
        frobNorm X ≤ B_X → (∀ j < K, opNorm (W j) ≤ B_W) →
        opNorm (gramMatrix (gnnFinal d p σ W K L X) -
            gramMatrix (gnnFinal d p σ W K Ltilde X)) ≤ C_gram2 * ε ∧
        frobNorm (gramMatrix (gnnFinal d p σ W K L X) -
            gramMatrix (gnnFinal d p σ W K Ltilde X)) ≤ C_gramF * ε := by
  have hLσ : ∀ j < K, 0 ≤ L_σ j := fun j hj ↦ lipschitz_const_nonneg (hσ j hj)
  let C := gramStabilityConst (Fintype.card V) d p σ L_σ B_X B_W B_L K
  have hC : 0 < C := gramStabilityConst_pos (Fintype.card V) d p σ L_σ hBX hBW hBL hLσ
  have hle : gramStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K ≤ C := by
    dsimp [C, gramStabilityConst]; linarith
  refine ⟨C, hC, C, hC, ?_⟩
  intro L Ltilde ε X W hL hsp hOpL hOpLtilde hX hW
  obtain ⟨h1, h2⟩ := opNorm_and_frobNorm_gramMatrix_gnnFinal_sub_le d p σ L_σ W K X
    hL hsp hOpL hOpLtilde hX hBW hσ hW
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hle hsp.eps_nonneg),
    h2.trans (mul_le_mul_of_nonneg_right hle hsp.eps_nonneg)⟩

/-! ### Pairwise Distance Preservation -/

/-- The `i`-th node embedding row vector `z_i ∈ EuclideanSpace ℝ (Fin d)` of `Z`. -/
def rowVec {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i : V) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Z i)

/-- Definitional unfolding of `rowVec Z i` as `WithLp.toLp 2 (Z i)`. -/
theorem rowVec_def {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i : V) :
    rowVec Z i = WithLp.toLp 2 (Z i) := by rfl

/-- Coordinate projection of `rowVec Z i` at feature index `a`. -/
@[simp, grind =]
theorem rowVec_apply {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i : V) (a : Fin d) :
    (rowVec Z i).ofLp a = Z i a := by rfl

/-- Taking the `i`-th row vector commutes with matrix subtraction. -/
@[simp, grind =]
theorem rowVec_sub {V : Type*} {d : ℕ} (Z Ztilde : Matrix V (Fin d) ℝ) (i : V) :
    rowVec (Z - Ztilde) i = rowVec Z i - rowVec Ztilde i := by rfl

/-- The Euclidean inner product `⟪z_i, z_j⟫` of rows `i` and `j` equals `(Z Zᵀ)_{ij}`. -/
theorem inner_rowVec_eq_gramMatrix {V : Type*} {d : ℕ}
    (Z : Matrix V (Fin d) ℝ) (i j : V) : ⟪rowVec Z i, rowVec Z j⟫_ℝ = gramMatrix Z i j := by
  simp [rowVec, gramMatrix_apply, PiLp.inner_apply, mul_comm]

/-- The squared Euclidean norm of the `i`-th row vector `z_i` is the sum of its squared entries. -/
theorem norm_rowVec_sq_eq_sum {V : Type*} {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i : V) :
    ‖rowVec Z i‖ ^ 2 = ∑ a : Fin d, Z i a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [rowVec]

/-- The sum of the squared Euclidean row norms of `Z` equals its squared Frobenius norm `‖Z‖_F²`. -/
theorem sum_norm_rowVec_sq_eq_frobNorm_sq {V : Type*} [Fintype V] {d : ℕ} (Z : Matrix V (Fin d) ℝ) :
    ∑ i : V, ‖rowVec Z i‖ ^ 2 = frobNorm Z ^ 2 := by
  rw [frobNorm_sq_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ norm_rowVec_sq_eq_sum Z i

/-- Every row vector of `Z` has Euclidean norm bounded by the Frobenius norm `‖Z‖_F`. -/
theorem norm_rowVec_le_frobNorm {V : Type*} [Fintype V] {d : ℕ} (Z : Matrix V (Fin d) ℝ) (i : V) :
    ‖rowVec Z i‖ ≤ frobNorm Z := by
  refine (sq_le_sq₀ (norm_nonneg _) (frobNorm_nonneg Z)).mp ?_
  rw [← sum_norm_rowVec_sq_eq_frobNorm_sq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖rowVec Z j‖) (Finset.mem_univ i)

/-- Polarization identity: `‖z_i - z_j‖₂² = (Z Zᵀ)_{ii} + (Z Zᵀ)_{jj} - 2 (Z Zᵀ)_{ij}`. -/
theorem norm_rowVec_sub_sq_eq_gramMatrix {V : Type*} {d : ℕ}
    (Z : Matrix V (Fin d) ℝ) (i j : V) :
    ‖rowVec Z i - rowVec Z j‖ ^ 2 = gramMatrix Z i i + gramMatrix Z j j - 2 * gramMatrix Z i j := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm (rowVec Z i) (rowVec Z j), inner_rowVec_eq_gramMatrix,
    inner_rowVec_eq_gramMatrix, inner_rowVec_eq_gramMatrix]; ring

/-- General Gram-to-distance perturbation inequality: for any two embedding matrices `Z, Ztilde` and
any nodes `i, j`, `|‖z_i - z_j‖₂² - ‖z̃_i - z̃_j‖₂²| ≤ 4 ‖Z Zᵀ - Z̃ Z̃ᵀ‖₂`. -/
theorem abs_norm_rowVec_sub_sq_sub_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (Z Ztilde : Matrix V (Fin d) ℝ) (i j : V) :
    |‖rowVec Z i - rowVec Z j‖ ^ 2 - ‖rowVec Ztilde i - rowVec Ztilde j‖ ^ 2| ≤
      4 * opNorm (gramMatrix Z - gramMatrix Ztilde) := by
  let G : Matrix V V ℝ := gramMatrix Z - gramMatrix Ztilde
  have hrew : ‖rowVec Z i - rowVec Z j‖ ^ 2 - ‖rowVec Ztilde i - rowVec Ztilde j‖ ^ 2 =
      G i i + G j j - 2 * G i j := by
    rw [norm_rowVec_sub_sq_eq_gramMatrix Z i j, norm_rowVec_sub_sq_eq_gramMatrix Ztilde i j]
    simp only [G, Matrix.sub_apply]; ring
  rw [hrew]
  have hii := abs_apply_le_opNorm G i i; have hjj := abs_apply_le_opNorm G j j
  have hij := abs_apply_le_opNorm G i j; have habs1 := abs_sub (G i i + G j j) (2 * G i j)
  have habs2 := abs_add_le (G i i) (G j j)
  have habs3 : |2 * G i j| = 2 * |G i j| := by rw [abs_mul, abs_of_pos (by norm_num)]
  linarith

/-- Pairwise squared-distance bound implied by a spectral-norm Gram matrix perturbation bound
(Corollary 1, $4 C_{\mathrm{gram},2} \varepsilon$): if `‖Z Zᵀ - Z̃ Z̃ᵀ‖₂ ≤ C_gram2 * ε`, then
`|‖z_i - z_j‖₂² - ‖z̃_i - z̃_j‖₂²| ≤ 4 C_gram2 ε`. -/
theorem abs_norm_rowVec_sub_sq_sub_le_of_gram_bound {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {Z Ztilde : Matrix V (Fin d) ℝ} {C_gram2 ε : ℝ}
    (hgram : opNorm (gramMatrix Z - gramMatrix Ztilde) ≤ C_gram2 * ε) (i j : V) :
    |‖rowVec Z i - rowVec Z j‖ ^ 2 - ‖rowVec Ztilde i - rowVec Ztilde j‖ ^ 2| ≤
      4 * C_gram2 * ε :=
  (abs_norm_rowVec_sub_sq_sub_le Z Ztilde i j).trans (by linarith)

/-- Pairwise squared-distance preservation under spectral sparsification with `gramStabilitySeq`:
`|‖z_i - z_j‖₂² - ‖z̃_i - z̃_j‖₂²| ≤ 4 gramStabilitySeq (|V|) d p σ L_σ B_X B_W B_L K * ε`. -/
theorem pairwise_distance_preservation {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L)
    (hX : frobNorm X ≤ B_X) (hBW : 0 ≤ B_W)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) (i j : V) :
    |‖rowVec (gnnFinal d p σ W K L X) i - rowVec (gnnFinal d p σ W K L X) j‖ ^ 2 -
        ‖rowVec (gnnFinal d p σ W K Ltilde X) i -
          rowVec (gnnFinal d p σ W K Ltilde X) j‖ ^ 2| ≤
      4 * gramStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε := by
  have h2 := opNorm_gramMatrix_gnnFinal_sub_le d p σ L_σ W K X hL hsp hBL hBLtilde hX hBW hσ hW
  exact abs_norm_rowVec_sub_sq_sub_le_of_gram_bound h2 i j

/-- Pairwise squared-distance preservation under spectral sparsification with `gramStabilityConst`
(Corollary 1, $4 C_{\mathrm{gram},2} \varepsilon$):
`|‖z_i - z_j‖₂² - ‖z̃_i - z̃_j‖₂²| ≤ 4 gramStabilityConst (|V|) d p σ L_σ B_X B_W B_L K * ε`. -/
theorem pairwise_distance_preservation_const {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ) (K : ℕ)
    {L Ltilde : Matrix V V ℝ} {ε : ℝ} (X : Matrix V (Fin (d 0)) ℝ) {B_X B_W B_L : ℝ}
    (hL : L.PosSemidef) (hsp : IsSpectralSparsifier L Ltilde ε)
    (hBL : opNorm L ≤ B_L) (hBLtilde : opNorm Ltilde ≤ B_L)
    (hX : frobNorm X ≤ B_X) (hBW : 0 ≤ B_W)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|)
    (hW : ∀ j < K, opNorm (W j) ≤ B_W) (i j : V) :
    |‖rowVec (gnnFinal d p σ W K L X) i - rowVec (gnnFinal d p σ W K L X) j‖ ^ 2 -
        ‖rowVec (gnnFinal d p σ W K Ltilde X) i -
          rowVec (gnnFinal d p σ W K Ltilde X) j‖ ^ 2| ≤
      4 * gramStabilityConst (Fintype.card V) d p σ L_σ B_X B_W B_L K * ε := by
  have h := pairwise_distance_preservation d p σ L_σ W K X hL hsp hBL hBLtilde hX hBW hσ hW i j
  have hle : gramStabilitySeq (Fintype.card V) d p σ L_σ B_X B_W B_L K ≤
      gramStabilityConst (Fintype.card V) d p σ L_σ B_X B_W B_L K := by
    rw [gramStabilityConst]; linarith
  exact h.trans (by nlinarith [hsp.eps_nonneg])

/-- Existential pairwise squared-distance preservation under spectral sparsification (Corollary 1):
there exists `C_gram2 > 0`, matching $C_{\mathrm{gram},2}$ from Theorem 3 and depending only on
the network architecture and uniform bounds, such that for all positive-semidefinite graph operators
`L`, `ε`-spectral sparsifiers `Ltilde`, inputs `X`, weight sequences `W`, and node pairs `(i, j)`,
`|‖z_i - z_j‖₂² - ‖z̃_i - z̃_j‖₂²| ≤ 4 C_gram2 ε` ($4 C_{\mathrm{gram},2} \varepsilon$). -/
theorem pairwise_distance_preservation_exists {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (K : ℕ) {B_X B_W B_L : ℝ} (hBX : 0 ≤ B_X) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|) :
    ∃ C_gram2 > 0,
      ∀ {L Ltilde : Matrix V V ℝ} {ε : ℝ} {X : Matrix V (Fin (d 0)) ℝ}
        {W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ},
        L.PosSemidef → IsSpectralSparsifier L Ltilde ε →
        opNorm L ≤ B_L → opNorm Ltilde ≤ B_L →
        frobNorm X ≤ B_X → (∀ j < K, opNorm (W j) ≤ B_W) →
        ∀ i j : V,
          |‖rowVec (gnnFinal d p σ W K L X) i - rowVec (gnnFinal d p σ W K L X) j‖ ^ 2 -
              ‖rowVec (gnnFinal d p σ W K Ltilde X) i -
                rowVec (gnnFinal d p σ W K Ltilde X) j‖ ^ 2| ≤
            4 * C_gram2 * ε := by
  have hLσ : ∀ j < K, 0 ≤ L_σ j := fun j hj ↦ lipschitz_const_nonneg (hσ j hj)
  refine ⟨gramStabilityConst (Fintype.card V) d p σ L_σ B_X B_W B_L K,
    gramStabilityConst_pos (Fintype.card V) d p σ L_σ hBX hBW hBL hLσ, ?_⟩
  intro L Ltilde ε X W hL hsp hOpL hOpLtilde hX hW i j
  exact pairwise_distance_preservation_const d p σ L_σ W K X hL hsp hOpL hOpLtilde hX hBW hσ hW i j

/-- Combined Gram matrix stability (Theorem 3) and pairwise squared-distance preservation
(Corollary 1) with shared `C_gram2 > 0` (and `C_gramF > 0`): simultaneously `‖Z Zᵀ - Z̃ Z̃ᵀ‖₂ ≤
C_gram2 ε`, `‖Z Zᵀ - Z̃ Z̃ᵀ‖_F ≤ C_gramF ε`, and
`|‖z_i - z_j‖₂² - ‖z̃_i - z̃_j‖₂²| ≤ 4 C_gram2 ε` ($4 C_{\mathrm{gram},2} \varepsilon$). -/
theorem gram_and_pairwise_distance_stability {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ → ℕ) (p : ℕ → Polynomial ℝ) (σ : ℕ → ℝ → ℝ) (L_σ : ℕ → ℝ)
    (K : ℕ) {B_X B_W B_L : ℝ} (hBX : 0 ≤ B_X) (hBW : 0 ≤ B_W) (hBL : 0 ≤ B_L)
    (hσ : ∀ j < K, ∀ x y : ℝ, |σ j x - σ j y| ≤ L_σ j * |x - y|) :
    ∃ C_gram2 > 0, ∃ C_gramF > 0,
      ∀ {L Ltilde : Matrix V V ℝ} {ε : ℝ} {X : Matrix V (Fin (d 0)) ℝ}
        {W : ∀ j : ℕ, Matrix (Fin (d j)) (Fin (d (j + 1))) ℝ},
        L.PosSemidef → IsSpectralSparsifier L Ltilde ε →
        opNorm L ≤ B_L → opNorm Ltilde ≤ B_L →
        frobNorm X ≤ B_X → (∀ j < K, opNorm (W j) ≤ B_W) →
        opNorm (gramMatrix (gnnFinal d p σ W K L X) -
            gramMatrix (gnnFinal d p σ W K Ltilde X)) ≤ C_gram2 * ε ∧
        frobNorm (gramMatrix (gnnFinal d p σ W K L X) -
            gramMatrix (gnnFinal d p σ W K Ltilde X)) ≤ C_gramF * ε ∧
        ∀ i j : V, |‖rowVec (gnnFinal d p σ W K L X) i - rowVec (gnnFinal d p σ W K L X) j‖ ^ 2 -
          ‖rowVec (gnnFinal d p σ W K Ltilde X) i - rowVec (gnnFinal d p σ W K Ltilde X) j‖ ^ 2| ≤
            4 * C_gram2 * ε := by
  obtain ⟨C_gram2, hC2, C_gramF, hCF, hgram⟩ :=
    gram_matrix_stability (V := V) d p σ L_σ K hBX hBW hBL hσ
  refine ⟨C_gram2, hC2, C_gramF, hCF, ?_⟩
  intro L Ltilde ε X W hL hsp hOpL hOpLtilde hX hW
  obtain ⟨h2, hF⟩ := hgram hL hsp hOpL hOpLtilde hX hW
  exact ⟨h2, hF, fun i j ↦ abs_norm_rowVec_sub_sq_sub_le_of_gram_bound h2 i j⟩

end Papers.arxiv_2605_01136
