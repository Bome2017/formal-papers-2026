module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, "Structure-Preserving
   Reconstruction of Convex Lipschitz Functionals on Hilbert Spaces from Finite Samples",
   arXiv:2605.08559, https://arxiv.org/abs/2605.08559. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2605_08559.Defs
public import Papers.arxiv_2605_08559.PrimalDual

/-!
# Finite-Sample ReLU-MLP Representability and Convex Neural Functional Certificate

This module formalizes the finite-sample neural-network representability theorem and the
convexity-and-Lipschitzness certification theorem for `arXiv:2605.08559` under standard Lean
axioms:

1. **Sparse binary-tree `ReLU`-MLP realizations of coordinatewise `max` and `min`**:
   Explicit `NeuralNetwork.ANN` constructions `maxReluANN q` and `minReluANN q` realizing the
   exact coordinatewise maximum and minimum on `Fin q → ℝ` for every `q ≥ 1` with positive layer
   dimensions, hidden-layer depth `Nat.clog 2 q` (affine-layer count `Nat.clog 2 q + 1`),
   hidden width at most `3 * q`, sparse nonzero parameter count `nnzCount ≤ 16 * q`, and
   global convexity/concavity, together with `q = 2` affine-depth sharpness witnesses
   (`not_exists_length_one_realize_max_two`, `not_exists_length_one_realize_min_two`).
2. **Finite-sample `ReLU`-MLP representability and uniform net upgrade**:
   The in-context neural functional `reluMLPFormula` and `reluMLPReconstruction`, exact identity
   with `discretizedDual` when instantiated with `maxReluANN M` and `minReluANN N`, and
   `relu_mlp_computation` establishing both `< ε` accuracy across arbitrary finite sample pairs
   and `< ε` uniform `sSup` accuracy over `C` whenever the sample inputs contain an
   `ε / (4 * L)`-net of `C`.
3. **Convexity and Lipschitzness certificate for Convex Neural Functionals (CNFs)**:
   Global convexity (`ConvexNeuralFunctional.convexOn_eval`), explicit Euclidean-operator-norm
   times Hilbert-direction `ℓ²` Lipschitz bound (`ConvexNeuralFunctional.lipschitzWith_eval`,
   `ConvexNeuralFunctional.optimalLip_eval_le`), structural preservation for `IsCNF`
   (`IsCNF.convexOn_univ`, `IsCNF.exists_lipschitzWith`), exact CNF computability of every
   max-envelope reconstruction `discretizedDual` and `reluMLPReconstruction` on any nontrivial
   Hilbert space (`maxAffineCNF`, `isCNF_discretizedDual`, `isCNF_reluMLPReconstruction_max_min`),
   and the combined certificate (`certificate_convex_lipschitz_and_computable`).

## Main declarations

- `Papers.arxiv_2605_08559.maxReluANN`, `Papers.arxiv_2605_08559.minReluANN`: explicit
  binary-tree `ReLU`-MLPs realizing coordinatewise `max` and `min` on `ℝ^q` with sparse complexity
  bounds `hiddenLength = Nat.clog 2 q`, `length = Nat.clog 2 q + 1`, `maxHiddenWidth ≤ 3 * q`,
  and `nnzCount ≤ 16 * q`.
- `Papers.arxiv_2605_08559.not_exists_length_one_realize_max_two`,
  `Papers.arxiv_2605_08559.not_exists_length_one_realize_min_two`: proof that no single-affine
  (`length = 1`) MLP can realize binary `max` or `min` on `ℝ²`.
- `Papers.arxiv_2605_08559.reluMLPFormula`, `Papers.arxiv_2605_08559.reluMLPReconstruction`,
  `Papers.arxiv_2605_08559.relu_mlp_computation`: finite-sample `ReLU`-MLP representability and
  uniform `ε / (4 * L)`-net error guarantee.
- `Papers.arxiv_2605_08559.ConvexNeuralFunctional.convexOn_eval`,
  `Papers.arxiv_2605_08559.ConvexNeuralFunctional.lipschitzWith_eval`,
  `Papers.arxiv_2605_08559.ConvexNeuralFunctional.optimalLip_eval_le`,
  `Papers.arxiv_2605_08559.IsCNF.convexOn_univ`,
  `Papers.arxiv_2605_08559.IsCNF.exists_lipschitzWith`: global convexity and quantitative
  Lipschitz certificate for admissible CNFs.
- `Papers.arxiv_2605_08559.maxAffineCNF`, `Papers.arxiv_2605_08559.isCNF_discretizedDual`,
  `Papers.arxiv_2605_08559.isCNF_reluMLPReconstruction_max_min`,
  `Papers.arxiv_2605_08559.certificate_convex_lipschitz_and_computable`: exact CNF realization
  of finite-sample reconstructions and full certification theorem.

## Source correspondence

From `Main.tex`:

- `\label{thrm:relu_MLP_computation}`,
  `\label{s:RepresentationGuarantee}`: `maxReluANN`, `minReluANN`, `reluMLPFormula`,
  `reluMLPReconstruction`, `reluMLPReconstruction_max_min_eq_discretizedDual`,
  `relu_mlp_computation`.
- `\label{thrm:certificate}`, `\label{s:Proof__ss:certificate}`:
  `ConvexNeuralFunctional.norm_toLp_inputLayer_sub_le`,
  `ConvexNeuralFunctional.convexOn_eval`, `ConvexNeuralFunctional.lipschitzWith_eval`,
  `ConvexNeuralFunctional.optimalLip_eval_le`, `IsCNF.convexOn_univ`,
  `IsCNF.exists_lipschitzWith`, `maxAffineCNF`, `isCNF_discretizedDual`,
  `isCNF_reluMLPReconstruction_max_min`, `certificate_convex_lipschitz_and_computable`.

## Formalization Notes

In the proof of `\label{thrm:relu_MLP_computation}` (`Main.tex` lines 1815–1819), citing Lemma 5.11
of Petersen and Zech (2024), the bound `\lceil \log_2(q) \rceil` counts *hidden* `ReLU` layers
(`ANN.hiddenLength = Nat.clog 2 q`), corresponding to `ANN.length = Nat.clog 2 q + 1` affine maps
under the affine-layer indexing `j = 0, \dots, L - 1` of `\label{s:Prelims__ss:DeepLearningModels}`;
for `q = 2`, `\lceil \log_2(2) \rceil = 1`, and a single affine layer (`ANN.length = 1`) cannot
realize `max` or `min` on `ℝ²` (`not_exists_length_one_realize_max_two`,
`not_exists_length_one_realize_min_two`). Both `hiddenLength = Nat.clog 2 q` and
`length = Nat.clog 2 q + 1` are recorded explicitly. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2605_08559

open scoped Function InnerProductSpace NNReal

/-! ### 1. Sparse Row Bounds and Binary-Tree `ReLU`-MLP Realizations of `max` and `min` -/

section MaxMinReluMLP

private lemma nnzVec_eq_sum_ite {n : ℕ} (v : Fin n → ℝ) :
    nnzVec v = ∑ i : Fin n, if v i ≠ 0 then 1 else 0 := by
  classical
  have hset : { i : Fin n | v i ≠ 0 } = ↑(Finset.univ.filter fun i : Fin n ↦ v i ≠ 0) := by
    ext i; simp
  rw [nnzVec_def, hset, Set.ncard_coe_finset, Finset.card_filter]

private lemma nnzMatrix_eq_sum_nnzVec {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    nnzMatrix W = ∑ i : Fin n, nnzVec (fun j ↦ W i j) := by
  classical
  have hset : { p : Fin n × Fin m | W p.1 p.2 ≠ 0 } =
      ↑(Finset.univ.filter fun p : Fin n × Fin m ↦ W p.1 p.2 ≠ 0) := by
    ext p; simp
  rw [nnzMatrix_def, hset, Set.ncard_coe_finset, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nnzVec_eq_sum_ite]

private lemma nnzVec_sum_le {ι : Type*} {n : ℕ} (s : Finset ι) (f : ι → Fin n → ℝ) :
    nnzVec (∑ a ∈ s, f a) ≤ ∑ a ∈ s, nnzVec (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact (nnzVec_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma nnzMatrix_mul_le_of_row_le {l m n : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin l) ℝ) {c : ℕ} (hB : ∀ r : Fin m, nnzVec (fun k ↦ B r k) ≤ c) :
    nnzMatrix (A * B) ≤ c * nnzMatrix A := by
  classical
  rw [nnzMatrix_eq_sum_nnzVec, nnzMatrix_eq_sum_nnzVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow : (fun j ↦ (A * B) i j) =
      ∑ r : Fin m, if A i r ≠ 0 then A i r • (fun j ↦ B r j) else 0 := by
    ext j
    simp only [Matrix.mul_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h
    · simp [smul_eq_mul]
    · push Not at h; simp [h]
  calc nnzVec (fun j ↦ (A * B) i j)
      ≤ ∑ r : Fin m, nnzVec (if A i r ≠ 0 then A i r • (fun j ↦ B r j) else 0) := by
        rw [hrow]; exact nnzVec_sum_le Finset.univ _
    _ ≤ ∑ r : Fin m, if A i r ≠ 0 then c else 0 := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        split_ifs
        · exact (nnzVec_smul_le _ _).trans (hB r)
        · simp
    _ = c * nnzVec (fun r ↦ A i r) := by
        rw [nnzVec_eq_sum_ite, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> simp

private lemma nnzVec_neg {n : ℕ} (v : Fin n → ℝ) : nnzVec (-v) = nnzVec v := by
  rw [nnzVec_def, nnzVec_def]
  congr 1; ext i; simp

private lemma nnzMatrix_neg {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    nnzMatrix (-W) = nnzMatrix W := by
  rw [nnzMatrix_def, nnzMatrix_def]
  congr 1; ext p; simp

private lemma piSingle_castAdd_one {m₁ m₂ : ℕ} (j₁ : Fin m₁) :
    Pi.single (Fin.castAdd m₂ j₁) (1 : ℝ) = Fin.append (Pi.single j₁ 1) (0 : Fin m₂ → ℝ) := by
  ext k; refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
  · simp [Pi.single_apply, Fin.ext_iff]
  · rw [Fin.append_right, Pi.zero_apply, Pi.single_eq_of_ne]
    intro h; have hv := congrArg Fin.val h; simp at hv; omega

private lemma piSingle_natAdd_one {m₁ m₂ : ℕ} (j₂ : Fin m₂) :
    Pi.single (Fin.natAdd m₁ j₂) (1 : ℝ) = Fin.append (0 : Fin m₁ → ℝ) (Pi.single j₂ 1) := by
  ext k; refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
  · rw [Fin.append_left, Pi.zero_apply, Pi.single_eq_of_ne]
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  · simp [Pi.single_apply, Fin.ext_iff]

private lemma blockDiag₂Matrix_row_castAdd {m₁ n₁ m₂ n₂ : ℕ}
    (W₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (W₂ : Matrix (Fin n₂) (Fin m₂) ℝ) (i₁ : Fin n₁) :
    (fun j ↦ NeuralNetwork.blockDiag₂Matrix W₁ W₂ (Fin.castAdd n₂ i₁) j) =
      Fin.append (fun j₁ ↦ W₁ i₁ j₁) (0 : Fin m₂ → ℝ) := by
  ext j; refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · calc NeuralNetwork.blockDiag₂Matrix W₁ W₂ (Fin.castAdd n₂ i₁) (Fin.castAdd m₂ j₁)
        = ((NeuralNetwork.blockDiag₂Matrix W₁ W₂).mulVec
            (Pi.single (Fin.castAdd m₂ j₁) 1)) (Fin.castAdd n₂ i₁) := by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      _ = Fin.append (fun k ↦ W₁ i₁ k) (0 : Fin m₂ → ℝ) (Fin.castAdd m₂ j₁) := by
              rw [piSingle_castAdd_one, NeuralNetwork.mulVec_blockDiag₂Matrix,
                Fin.append_left, Fin.append_left]
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  · calc NeuralNetwork.blockDiag₂Matrix W₁ W₂ (Fin.castAdd n₂ i₁) (Fin.natAdd m₁ j₂)
        = ((NeuralNetwork.blockDiag₂Matrix W₁ W₂).mulVec
            (Pi.single (Fin.natAdd m₁ j₂) 1)) (Fin.castAdd n₂ i₁) := by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      _ = Fin.append (fun k ↦ W₁ i₁ k) (0 : Fin m₂ → ℝ) (Fin.natAdd m₁ j₂) := by
              rw [piSingle_natAdd_one, NeuralNetwork.mulVec_blockDiag₂Matrix,
                Fin.append_left, Fin.append_right]
              simp

private lemma blockDiag₂Matrix_row_natAdd {m₁ n₁ m₂ n₂ : ℕ}
    (W₁ : Matrix (Fin n₁) (Fin m₁) ℝ) (W₂ : Matrix (Fin n₂) (Fin m₂) ℝ) (i₂ : Fin n₂) :
    (fun j ↦ NeuralNetwork.blockDiag₂Matrix W₁ W₂ (Fin.natAdd n₁ i₂) j) =
      Fin.append (0 : Fin m₁ → ℝ) (fun j₂ ↦ W₂ i₂ j₂) := by
  ext j; refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
  · calc NeuralNetwork.blockDiag₂Matrix W₁ W₂ (Fin.natAdd n₁ i₂) (Fin.castAdd m₂ j₁)
        = ((NeuralNetwork.blockDiag₂Matrix W₁ W₂).mulVec
            (Pi.single (Fin.castAdd m₂ j₁) 1)) (Fin.natAdd n₁ i₂) := by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      _ = Fin.append (0 : Fin m₁ → ℝ) (fun k ↦ W₂ i₂ k) (Fin.castAdd m₂ j₁) := by
              rw [piSingle_castAdd_one, NeuralNetwork.mulVec_blockDiag₂Matrix,
                Fin.append_right, Fin.append_left]
              simp
  · calc NeuralNetwork.blockDiag₂Matrix W₁ W₂ (Fin.natAdd n₁ i₂) (Fin.natAdd m₁ j₂)
        = ((NeuralNetwork.blockDiag₂Matrix W₁ W₂).mulVec
            (Pi.single (Fin.natAdd m₁ j₂) 1)) (Fin.natAdd n₁ i₂) := by
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      _ = Fin.append (0 : Fin m₁ → ℝ) (fun k ↦ W₂ i₂ k) (Fin.natAdd m₁ j₂) := by
              rw [piSingle_natAdd_one, NeuralNetwork.mulVec_blockDiag₂Matrix,
                Fin.append_right, Fin.append_right]
              simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma nnzLayer_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (L : NeuralNetwork.AffineLayer m n) :
    nnzLayer (L.cast hm hn) = nnzLayer L := by
  subst hm; subst hn; simp

private lemma nnzMatrix_weight_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (L : NeuralNetwork.AffineLayer m n) :
    nnzMatrix (L.cast hm hn).weight = nnzMatrix L.weight := by
  subst hm; subst hn; simp

private lemma bias_cast_eq_zero {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    {L : NeuralNetwork.AffineLayer m n} (h : L.bias = 0) :
    (L.cast hm hn).bias = 0 := by
  subst hm; subst hn; simpa using h

private lemma row_nnzVec_weight_cast_le {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    {L : NeuralNetwork.AffineLayer m n} {c : ℕ}
    (h : ∀ i : Fin n, nnzVec (fun j ↦ L.weight i j) ≤ c) (i' : Fin n') :
    nnzVec (fun j' ↦ (L.cast hm hn).weight i' j') ≤ c := by
  subst hm; subst hn; simpa using h i'

/-- First affine layer of the depth-`2`, width-`2` scalar identity block `x₀ ↦ (x₀, -x₀)`. -/
def id₁Head : NeuralNetwork.AffineLayer 1 2 where
  weight := Matrix.of fun i _ ↦ if i = (0 : Fin 2) then 1 else -1
  bias := 0

/-- Second affine layer of the depth-`2`, width-`2` scalar identity block `(u₀, u₁) ↦ u₀ - u₁`. -/
def id₁Readout : NeuralNetwork.AffineLayer 2 1 where
  weight := Matrix.of fun _ j ↦ if j = (0 : Fin 2) then 1 else -1
  bias := 0

private lemma eval_id₁_relu (x : Fin 1 → ℝ) :
    id₁Readout.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (id₁Head.eval x)) = x := by
  ext i; fin_cases i
  simp only [NeuralNetwork.AffineLayer.eval_def, id₁Head, id₁Readout, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Pi.add_apply, Pi.zero_apply, add_zero,
    NeuralNetwork.multidimAct_apply, Fin.isValue, ↓reduceIte, one_mul, neg_mul,
    Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  rw [← sub_eq_add_neg, NeuralNetwork.relu_sub_relu_neg]; rfl

/-- First affine layer of the depth-`2`, width-`3` pairwise maximum block on `ℝ²`, computing
`(x₀ - x₁, x₁, -x₁)`. -/
def max₂Head : NeuralNetwork.AffineLayer 2 3 where
  weight := Matrix.of fun i j ↦
    if i = (0 : Fin 3) then (if j = (0 : Fin 2) then 1 else -1)
    else if i = (1 : Fin 3) then (if j = (0 : Fin 2) then 0 else 1)
    else (if j = (0 : Fin 2) then 0 else -1)
  bias := 0

/-- Second affine layer of the depth-`2`, width-`3` pairwise maximum block on `ℝ²`, computing
`u₀ + u₁ - u₂`. -/
def max₂Readout : NeuralNetwork.AffineLayer 3 1 where
  weight := Matrix.of fun _ j ↦
    if j = (0 : Fin 3) then 1 else if j = (1 : Fin 3) then 1 else -1
  bias := 0

private lemma nnzMatrix_max₂Head : nnzMatrix max₂Head.weight = 4 := by
  rw [nnzMatrix_eq_sum_nnzVec, Fin.sum_univ_three]
  simp [max₂Head, nnzVec_eq_sum_ite, Fin.sum_univ_two]

private lemma nnzMatrix_max₂Readout : nnzMatrix max₂Readout.weight = 3 := by
  rw [nnzMatrix_eq_sum_nnzVec, Fin.sum_univ_one]
  simp [max₂Readout, nnzVec_eq_sum_ite, Fin.sum_univ_three]

private lemma row_nnzVec_max₂Readout_le (i : Fin 1) :
    nnzVec (fun j ↦ max₂Readout.weight i j) ≤ 3 :=
  nnzVec_le _

private lemma eval_max₂_relu (x : Fin 2 → ℝ) :
    (max₂Readout.eval (NeuralNetwork.multidimAct NeuralNetwork.relu (max₂Head.eval x))) 0 =
      max (x 0) (x 1) := by
  simp only [NeuralNetwork.AffineLayer.eval_def, max₂Head, max₂Readout, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_three, Matrix.of_apply, Pi.add_apply, Pi.zero_apply, add_zero,
    NeuralNetwork.multidimAct_apply, Fin.isValue, ↓reduceIte, one_mul, neg_mul, zero_mul,
    zero_add, Fin.one_eq_zero_iff, Fin.reduceEq, Nat.reduceEqDiff]
  have hid := NeuralNetwork.relu_sub_relu_neg (x 1)
  have hmax : NeuralNetwork.relu (x 0 + -x 1) + x 1 = max (x 0) (x 1) := by
    rw [NeuralNetwork.relu_def, ← sub_eq_add_neg]
    rcases le_total (x 1) (x 0) with hle | hle
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_left hle]; ring
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_right hle]; ring
  linarith

/-- Hidden width `3 * (q / 2) + 2 * (q % 2)` of the single-step pairwise maximum reduction from
`ℝ^q` to `ℝ^{(q + 1) / 2}`. -/
def pairHiddenDim : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | q + 2 => 3 + pairHiddenDim q

private lemma pairHiddenDim_pos {q : ℕ} (hq : 0 < q) : 0 < pairHiddenDim q := by
  match q with
  | 0 => omega
  | 1 => decide
  | _ + 2 => change 0 < 3 + pairHiddenDim _; omega

private lemma pairHiddenDim_le_two_mul (q : ℕ) : pairHiddenDim q ≤ 2 * q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 => rfl
    | 1 => decide
    | q' + 2 =>
      have h := ih q' (by omega)
      change 3 + pairHiddenDim q' ≤ 2 * (q' + 2)
      omega

lemma pairHiddenDim_one : 2 = pairHiddenDim 1 := rfl

lemma pairHiddenDim_add_two (q : ℕ) : 3 + pairHiddenDim q = pairHiddenDim (q + 2) := rfl

/-- First affine layer of the single-step pairwise maximum reduction `ℝ^q → ℝ^{(q + 1) / 2}`. -/
def pairMaxHead : (q : ℕ) → NeuralNetwork.AffineLayer q (pairHiddenDim q)
  | 0 => ⟨0, 0⟩
  | 1 => id₁Head.cast rfl pairHiddenDim_one
  | q + 2 =>
    (max₂Head.parallel₂ (pairMaxHead q)).cast (Nat.add_comm 2 q) (pairHiddenDim_add_two q)

/-- Readout affine layer of the single-step pairwise maximum reduction `ℝ^q → ℝ^{(q + 1) / 2}`. -/
def pairMaxReadout : (q : ℕ) → NeuralNetwork.AffineLayer (pairHiddenDim q) ((q + 1) / 2)
  | 0 => ⟨0, 0⟩
  | 1 => id₁Readout.cast pairHiddenDim_one rfl
  | q + 2 =>
    (max₂Readout.parallel₂ (pairMaxReadout q)).cast (pairHiddenDim_add_two q) (by omega)

/-- Depth-`2` chain reducing `q` inputs pairwise to `(q + 1) / 2` outputs while preserving the
coordinatewise maximum. -/
def pairMaxChain (q : ℕ) : NeuralNetwork.ANNChain q ((q + 1) / 2) :=
  NeuralNetwork.ANNChain.cons (pairMaxHead q)
    (NeuralNetwork.ANNChain.single (pairMaxReadout q))

private lemma bias_pairMaxHead (q : ℕ) : (pairMaxHead q).bias = 0 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 => rfl
    | 1 => rw [pairMaxHead]; exact bias_cast_eq_zero rfl pairHiddenDim_one rfl
    | q' + 2 =>
      rw [pairMaxHead]
      refine bias_cast_eq_zero (Nat.add_comm 2 q') (pairHiddenDim_add_two q') ?_
      have h : (max₂Head.parallel₂ (pairMaxHead q')).bias =
          Fin.append max₂Head.bias (pairMaxHead q').bias := rfl
      rw [h, ih q' (by omega)]
      ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [max₂Head]

private lemma bias_pairMaxReadout (q : ℕ) : (pairMaxReadout q).bias = 0 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 => rfl
    | 1 => rw [pairMaxReadout]; exact bias_cast_eq_zero pairHiddenDim_one rfl rfl
    | q' + 2 =>
      rw [pairMaxReadout]
      refine bias_cast_eq_zero (pairHiddenDim_add_two q') (by omega) ?_
      have h : (max₂Readout.parallel₂ (pairMaxReadout q')).bias =
          Fin.append max₂Readout.bias (pairMaxReadout q').bias := rfl
      rw [h, ih q' (by omega)]
      ext i; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i <;> simp [max₂Readout]

private lemma nnzMatrix_pairMaxHead (q : ℕ) : nnzMatrix (pairMaxHead q).weight = 2 * q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 => simp [pairMaxHead]
    | 1 =>
      rw [pairMaxHead, nnzMatrix_weight_cast, nnzMatrix_eq_sum_nnzVec, Fin.sum_univ_two]
      simp [id₁Head, nnzVec_eq_sum_ite]
    | q' + 2 =>
      rw [pairMaxHead, nnzMatrix_weight_cast]
      have hw : (max₂Head.parallel₂ (pairMaxHead q')).weight =
          NeuralNetwork.blockDiag₂Matrix max₂Head.weight (pairMaxHead q').weight := rfl
      rw [hw, nnzMatrix_blockDiag₂, nnzMatrix_max₂Head, ih q' (by omega)]
      omega

private lemma nnzLayer_pairMaxHead (q : ℕ) : nnzLayer (pairMaxHead q) = 2 * q := by
  rw [nnzLayer_def, nnzMatrix_pairMaxHead, bias_pairMaxHead, nnzVec_zero, add_zero]

private lemma row_nnzVec_pairMaxReadout_le (q : ℕ) (i : Fin ((q + 1) / 2)) :
    nnzVec (fun j ↦ (pairMaxReadout q).weight i j) ≤ 3 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 => exact Fin.elim0 i
    | 1 =>
      rw [pairMaxReadout]
      exact row_nnzVec_weight_cast_le pairHiddenDim_one rfl
        (fun _ ↦ (nnzVec_le _).trans (by decide)) i
    | q' + 2 =>
      rw [pairMaxReadout]
      refine row_nnzVec_weight_cast_le (pairHiddenDim_add_two q') (by omega) (fun k ↦ ?_) i
      have hw : (max₂Readout.parallel₂ (pairMaxReadout q')).weight =
          NeuralNetwork.blockDiag₂Matrix max₂Readout.weight (pairMaxReadout q').weight := rfl
      rw [hw]
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) k
      · rw [congrArg nnzVec (blockDiag₂Matrix_row_castAdd max₂Readout.weight
            (pairMaxReadout q').weight i₁), nnzVec_append, nnzVec_zero, add_zero]
        exact row_nnzVec_max₂Readout_le i₁
      · rw [congrArg nnzVec (blockDiag₂Matrix_row_natAdd max₂Readout.weight
            (pairMaxReadout q').weight i₂), nnzVec_append, nnzVec_zero, zero_add]
        exact ih q' (by omega) i₂

private lemma nnzChain_pairMaxChain_two : nnzChain (pairMaxChain 2) = 7 := by
  change nnzLayer (pairMaxHead 2) + nnzLayer (pairMaxReadout 2) = 7
  rw [nnzLayer_pairMaxHead]
  have hr : nnzLayer (pairMaxReadout 2) = 3 := by
    rw [pairMaxReadout, nnzLayer_cast, nnzLayer_parallel₂, nnzLayer_def, nnzMatrix_max₂Readout]
    have hb : max₂Readout.bias = 0 := rfl
    have h0 : nnzLayer (pairMaxReadout 0) = 0 := by simp [pairMaxReadout, nnzLayer_def]
    rw [hb, nnzVec_zero, h0]
  omega

/-- Witness of nonemptiness of `Finset.univ : Finset (Fin q)` for `0 < q`. -/
lemma univ_fin_nonempty {q : ℕ} (hq : 0 < q) : (Finset.univ : Finset (Fin q)).Nonempty :=
  ⟨⟨0, hq⟩, Finset.mem_univ _⟩

private lemma sup'_univ_castVec {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m = n)
    (v : Fin n → ℝ) :
    Finset.univ.sup' (univ_fin_nonempty hm) (NeuralNetwork.castVec h v) =
      Finset.univ.sup' (univ_fin_nonempty hn) v := by
  subst h; rfl

private lemma sup'_univ_append {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (u : Fin m₁ → ℝ) (v : Fin m₂ → ℝ) :
    Finset.univ.sup' (univ_fin_nonempty (by omega)) (Fin.append u v) =
      max (Finset.univ.sup' (univ_fin_nonempty hm₁) u)
        (Finset.univ.sup' (univ_fin_nonempty hm₂) v) := by
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) (max_le ?_ ?_)
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [Fin.append_left]
      exact (Finset.le_sup' u (Finset.mem_univ i)).trans (le_max_left _ _)
    · rw [Fin.append_right]
      exact (Finset.le_sup' v (Finset.mem_univ j)).trans (le_max_right _ _)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have h := Finset.le_sup' (Fin.append u v) (Finset.mem_univ (Fin.castAdd m₂ i))
    rwa [Fin.append_left] at h
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have h := Finset.le_sup' (Fin.append u v) (Finset.mem_univ (Fin.natAdd m₁ j))
    rwa [Fin.append_right] at h

private lemma sup'_univ_two (u : Fin 2 → ℝ) :
    Finset.univ.sup' (univ_fin_nonempty (by decide)) u = max (u 0) (u 1) := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
    (max_le (Finset.le_sup' u (Finset.mem_univ 0)) (Finset.le_sup' u (Finset.mem_univ 1)))
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

private lemma sup'_univ_one (u : Fin 1 → ℝ) :
    Finset.univ.sup' (univ_fin_nonempty (by decide)) u = u 0 := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.le_sup' u (Finset.mem_univ 0))
  fin_cases i; exact le_rfl

private lemma realize_pairMaxChain_append {q : ℕ} (x : Fin (q + 2) → ℝ) :
    (pairMaxChain (q + 2)).realize NeuralNetwork.relu x =
      NeuralNetwork.castVec (by omega : (q + 2 + 1) / 2 = 1 + (q + 1) / 2)
        (Fin.append
          (fun _ : Fin 1 ↦
            (max₂Readout.eval (NeuralNetwork.multidimAct NeuralNetwork.relu
              (max₂Head.eval (fun i : Fin 2 ↦ x ⟨i.val, by omega⟩)))) 0)
          ((pairMaxChain q).realize NeuralNetwork.relu
            (fun j : Fin q ↦ x ⟨j.val + 2, by omega⟩))) := by
  let x₁ : Fin 2 → ℝ := fun i ↦ x ⟨i.val, by omega⟩
  let x₂ : Fin q → ℝ := fun j ↦ x ⟨j.val + 2, by omega⟩
  have hx : NeuralNetwork.castVec (Nat.add_comm 2 q) x = Fin.append x₁ x₂ := by
    ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · rw [NeuralNetwork.castVec_apply, Fin.append_left]; rfl
    · rw [NeuralNetwork.castVec_apply, Fin.append_right]
      congr 1; apply Fin.ext; simp
  rw [pairMaxChain, NeuralNetwork.ANNChain.realize_cons, NeuralNetwork.ANNChain.realize_single,
    pairMaxHead, pairMaxReadout,
    NeuralNetwork.AffineLayer.eval_cast, NeuralNetwork.AffineLayer.eval_cast, hx,
    NeuralNetwork.AffineLayer.eval_parallel₂, NeuralNetwork.castVec_multidimAct,
    NeuralNetwork.castVec_castVec, NeuralNetwork.castVec_rfl,
    NeuralNetwork.multidimAct_append, NeuralNetwork.AffineLayer.eval_parallel₂]
  congr 2

private lemma sup'_realize_pairMaxChain {q : ℕ} (hq : 0 < q) (x : Fin q → ℝ) :
    Finset.univ.sup' (univ_fin_nonempty (by omega))
      ((pairMaxChain q).realize NeuralNetwork.relu x) =
      Finset.univ.sup' (univ_fin_nonempty hq) x := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 => omega
    | 1 =>
      have hid : (pairMaxChain 1).realize NeuralNetwork.relu x = x := by
        rw [pairMaxChain, NeuralNetwork.ANNChain.realize_cons,
          NeuralNetwork.ANNChain.realize_single, pairMaxHead, pairMaxReadout]
        simp only [NeuralNetwork.AffineLayer.eval_cast, NeuralNetwork.castVec_rfl,
          NeuralNetwork.castVec_multidimAct, NeuralNetwork.castVec_castVec]
        exact eval_id₁_relu x
      rw [hid]
    | 2 =>
      rw [sup'_univ_one, sup'_univ_two]
      have h2 := congrFun (realize_pairMaxChain_append (q := 0) x) 0
      have hc : (0 : Fin ((0 + 2 + 1) / 2)).cast
          (by omega : (0 + 2 + 1) / 2 = 1 + (0 + 1) / 2) = Fin.castAdd 0 (0 : Fin 1) := rfl
      have hxid : (fun i : Fin 2 ↦ x ⟨i.val, by omega⟩) = x := by ext i; rfl
      rw [h2, NeuralNetwork.castVec_apply, hc, Fin.append_left, hxid]
      exact eval_max₂_relu x
    | q' + 3 =>
      let x₁ : Fin 2 → ℝ := fun i ↦ x ⟨i.val, by omega⟩
      let x₂ : Fin (q' + 1) → ℝ := fun j ↦ x ⟨j.val + 2, by omega⟩
      have hx : NeuralNetwork.castVec (Nat.add_comm 2 (q' + 1)) x = Fin.append x₁ x₂ := by
        ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · rw [NeuralNetwork.castVec_apply, Fin.append_left]; rfl
        · rw [NeuralNetwork.castVec_apply, Fin.append_right]
          congr 1; apply Fin.ext; simp
      rw [realize_pairMaxChain_append (q := q' + 1),
        sup'_univ_castVec (by omega) (by omega),
        sup'_univ_append zero_lt_one (by omega),
        sup'_univ_one, eval_max₂_relu, ih (q' + 1) (by omega) (by omega) x₂,
        ← sup'_univ_two x₁, ← sup'_univ_append (by decide) (by omega) x₁ x₂, ← hx,
        sup'_univ_castVec (by omega) hq]

/-- Recursive binary-tree `ANNChain` realizing coordinatewise `max` on `Fin q → ℝ` for `q ≥ 1`. -/
def maxReluChain : (q : ℕ) → NeuralNetwork.ANNChain q 1
  | 0 => NeuralNetwork.ANNChain.single ⟨0, 0⟩
  | 1 => NeuralNetwork.ANNChain.single ⟨Matrix.of fun _ _ ↦ 1, 0⟩
  | 2 => pairMaxChain 2
  | q + 3 =>
    have _hdec : (q + 3 + 1) / 2 < q + 3 := by omega
    (maxReluChain ((q + 3 + 1) / 2)).comp (pairMaxChain (q + 3))
termination_by q => q

/-- Explicit sparse binary-tree `ReLU`-MLP realizing the coordinatewise maximum
`x ↦ max_{0 ≤ i < q} x_i` on `Fin q → ℝ` for every `q ≥ 1`. -/
def maxReluANN (q : ℕ) : NeuralNetwork.ANN :=
  ⟨q, 1, maxReluChain q⟩

lemma maxReluANN_def (q : ℕ) : maxReluANN q = ⟨q, 1, maxReluChain q⟩ := rfl

@[simp, grind =] lemma inDim_maxReluANN (q : ℕ) : (maxReluANN q).inDim = q := rfl
@[simp, grind =] lemma outDim_maxReluANN (q : ℕ) : (maxReluANN q).outDim = 1 := rfl

/-- Negate the input weights of the first affine layer of an `ANNChain`. -/
def negInChain : {m n : ℕ} → NeuralNetwork.ANNChain m n → NeuralNetwork.ANNChain m n
  | _, _, .single L => .single ⟨-L.weight, L.bias⟩
  | _, _, .cons head tail => .cons ⟨-head.weight, head.bias⟩ tail

/-- Negate the output weights and biases of the final affine layer of an `ANNChain`. -/
def negOutChain : {m n : ℕ} → NeuralNetwork.ANNChain m n → NeuralNetwork.ANNChain m n
  | _, _, .single L => .single ⟨-L.weight, -L.bias⟩
  | _, _, .cons head tail => .cons head (negOutChain tail)

/-- Explicit sparse binary-tree `ReLU`-MLP realizing the coordinatewise minimum
`x ↦ min_{0 ≤ i < q} x_i` on `Fin q → ℝ` for every `q ≥ 1` via `- max_i (-x_i)`. -/
def minReluANN (q : ℕ) : NeuralNetwork.ANN :=
  ⟨q, 1, negOutChain (negInChain (maxReluChain q))⟩

lemma minReluANN_def (q : ℕ) :
    minReluANN q = ⟨q, 1, negOutChain (negInChain (maxReluChain q))⟩ := rfl

@[simp, grind =] lemma inDim_minReluANN (q : ℕ) : (minReluANN q).inDim = q := rfl
@[simp, grind =] lemma outDim_minReluANN (q : ℕ) : (minReluANN q).outDim = 1 := rfl

private lemma dims_negInChain {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    (negInChain c).dims = c.dims := by
  cases c <;> rfl

private lemma dims_negOutChain {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    (negOutChain c).dims = c.dims := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [negOutChain, ih]

private lemma nnzChain_negInChain {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    nnzChain (negInChain c) = nnzChain c := by
  cases c with
  | single L => simp [negInChain, nnzLayer_def, nnzMatrix_neg]
  | cons head _ => simp [negInChain, nnzLayer_def, nnzMatrix_neg]

private lemma nnzChain_negOutChain {m n : ℕ} (c : NeuralNetwork.ANNChain m n) :
    nnzChain (negOutChain c) = nnzChain c := by
  induction c with
  | single L => simp [negOutChain, nnzLayer_def, nnzMatrix_neg, nnzVec_neg]
  | cons _ _ ih => simp [negOutChain, ih]

private lemma realize_negInChain {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ)
    (x : Fin m → ℝ) : (negInChain c).realize a x = c.realize a (-x) := by
  cases c <;> simp [negInChain, NeuralNetwork.AffineLayer.eval_def, Matrix.neg_mulVec,
    Matrix.mulVec_neg]

private lemma realize_negOutChain {m n : ℕ} (c : NeuralNetwork.ANNChain m n) (a : ℝ → ℝ)
    (x : Fin m → ℝ) : (negOutChain c).realize a x = -(c.realize a x) := by
  induction c with
  | single L =>
    ext i
    simp only [negOutChain, NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply, Matrix.neg_mulVec, Pi.neg_apply]
    ring
  | cons _ _ ih => simp [negOutChain, ih]

@[simp, grind =] lemma dims_minReluANN (q : ℕ) : (minReluANN q).dims = (maxReluANN q).dims := by
  rw [minReluANN_def, maxReluANN_def, NeuralNetwork.ANN.dims_mk, NeuralNetwork.ANN.dims_mk,
    dims_negOutChain, dims_negInChain]

@[simp, grind =] lemma length_minReluANN (q : ℕ) :
    (minReluANN q).length = (maxReluANN q).length :=
  NeuralNetwork.ANN.length_eq_of_dims_eq (dims_minReluANN q)

@[simp, grind =] lemma hiddenLength_minReluANN (q : ℕ) :
    (minReluANN q).hiddenLength = (maxReluANN q).hiddenLength := by
  rw [NeuralNetwork.ANN.hiddenLength_def, NeuralNetwork.ANN.hiddenLength_def, length_minReluANN]

@[simp, grind =] lemma maxHiddenWidth_minReluANN (q : ℕ) :
    (minReluANN q).maxHiddenWidth = (maxReluANN q).maxHiddenWidth := by
  rw [NeuralNetwork.ANN.maxHiddenWidth_def, NeuralNetwork.ANN.maxHiddenWidth_def,
    length_minReluANN]
  exact Finset.sup_congr rfl fun k _ ↦
    NeuralNetwork.ANN.dimAt_eq_of_dims_eq (dims_minReluANN q) k

@[simp, grind =] lemma nnzCount_minReluANN (q : ℕ) :
    nnzCount (minReluANN q) = nnzCount (maxReluANN q) := by
  rw [minReluANN_def, maxReluANN_def, nnzCount_mk, nnzCount_mk, nnzChain_negOutChain,
    nnzChain_negInChain]

/-- For `1 ≤ q`, `maxReluANN q` has affine-layer depth `Nat.clog 2 q + 1`. -/
theorem length_maxReluANN {q : ℕ} (hq : 1 ≤ q) :
    (maxReluANN q).length = Nat.clog 2 q + 1 := by
  rw [maxReluANN_def, NeuralNetwork.ANN.length_mk]
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 => omega
    | 1 => rw [maxReluChain.eq_2, Nat.clog_one_right]; rfl
    | 2 =>
      rw [maxReluChain.eq_3, Nat.clog_eq_one (by decide) le_rfl]
      rfl
    | q' + 3 =>
      have hm_ge : 1 ≤ (q' + 3 + 1) / 2 := by omega
      have hlen_pair : (pairMaxChain (q' + 3)).length = 2 := rfl
      rw [maxReluChain.eq_4, NeuralNetwork.ANNChain.length_comp, hlen_pair,
        ih ((q' + 3 + 1) / 2) (by omega) hm_ge,
        Nat.clog_of_two_le (by decide : 1 < 2) (by omega : 2 ≤ q' + 3)]
      have hdiv : (q' + 3 + 2 - 1) / 2 = (q' + 3 + 1) / 2 := by omega
      rw [hdiv]; omega

/-- For `1 ≤ q`, `maxReluANN q` has hidden-layer depth `Nat.clog 2 q`. -/
theorem hiddenLength_maxReluANN {q : ℕ} (hq : 1 ≤ q) :
    (maxReluANN q).hiddenLength = Nat.clog 2 q := by
  rw [NeuralNetwork.ANN.hiddenLength_def, length_maxReluANN hq]; omega

/-- For `1 ≤ q`, `maxReluANN q` has strictly positive dimensions at every layer. -/
theorem hasPosDims_maxReluANN {q : ℕ} (hq : 1 ≤ q) : (maxReluANN q).HasPosDims := by
  rw [maxReluANN_def, NeuralNetwork.ANN.hasPosDims_mk]
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 => omega
    | 1 => rw [maxReluChain.eq_2]; simp
    | 2 =>
      rw [maxReluChain.eq_3]
      simp [pairMaxChain, pairHiddenDim_pos (by decide : 0 < 2)]
    | q' + 3 =>
      rw [maxReluChain.eq_4]
      refine NeuralNetwork.ANNChain.hasPosDims_comp
        (ih ((q' + 3 + 1) / 2) (by omega) (by omega)) ?_
      simp only [pairMaxChain, NeuralNetwork.ANNChain.hasPosDims_cons,
        NeuralNetwork.ANNChain.hasPosDims_single]
      exact ⟨by omega, pairHiddenDim_pos (by omega), by omega⟩

/-- For `1 ≤ q`, `minReluANN q` has strictly positive dimensions at every layer. -/
theorem hasPosDims_minReluANN {q : ℕ} (hq : 1 ≤ q) : (minReluANN q).HasPosDims := by
  rw [NeuralNetwork.ANN.hasPosDims_def, dims_minReluANN, ← NeuralNetwork.ANN.hasPosDims_def]
  exact hasPosDims_maxReluANN hq

/-- Maximal hidden width of `maxReluANN q` is at most `3 * q` for every `q`. -/
theorem maxHiddenWidth_maxReluANN_le (q : ℕ) : (maxReluANN q).maxHiddenWidth ≤ 3 * q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 =>
      rw [maxReluANN_def, maxReluChain.eq_1]
      simp
    | 1 =>
      rw [maxReluANN_def, maxReluChain.eq_2]
      simp
    | 2 =>
      rw [NeuralNetwork.ANN.maxHiddenWidth_le_iff]
      intro k hk₁ hk₂
      have hlen : (maxReluANN 2).length = 2 := length_maxReluANN (by decide)
      have hk : k = 1 := by omega
      subst hk
      rw [maxReluANN_def, NeuralNetwork.ANN.dimAt_mk, maxReluChain.eq_3]
      change pairHiddenDim 2 ≤ 3 * 2
      decide
    | q' + 3 =>
      let m := (q' + 3 + 1) / 2
      let stepNet : NeuralNetwork.ANN := ⟨q' + 3, m, pairMaxChain (q' + 3)⟩
      have heq : maxReluANN (q' + 3) =
          (maxReluANN m).comp stepNet (inDim_maxReluANN m) := by
        rw [maxReluANN_def, maxReluChain.eq_4]; rfl
      rw [heq, NeuralNetwork.ANN.maxHiddenWidth_comp]
      refine max_le ((ih m (by omega)).trans (by omega)) ?_
      rw [NeuralNetwork.ANN.maxHiddenWidth_le_iff]
      intro k hk₁ hk₂
      have hlen : stepNet.length = 2 := rfl
      have hk : k = 1 := by omega
      subst hk
      change pairHiddenDim (q' + 3) ≤ 3 * (q' + 3)
      have hp := pairHiddenDim_le_two_mul (q' + 3)
      omega

private lemma maxReluChain_head_and_nnz :
    ∀ {q : ℕ}, 2 ≤ q →
      (∃ tail : NeuralNetwork.ANNChain (pairHiddenDim q) 1,
        maxReluChain q = NeuralNetwork.ANNChain.cons (pairMaxHead q) tail) ∧
      (q = 2 → nnzChain (maxReluChain q) = 7) ∧
      (3 ≤ q → nnzChain (maxReluChain q) + 24 ≤ 16 * q) := by
  intro q hq
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 | 1 => omega
    | 2 =>
      refine ⟨⟨NeuralNetwork.ANNChain.single (pairMaxReadout 2), ?_⟩,
        fun _ ↦ ?_, fun h ↦ by omega⟩
      · rw [maxReluChain.eq_3]; rfl
      · rw [maxReluChain.eq_3]; exact nnzChain_pairMaxChain_two
    | q' + 3 =>
      let m := (q' + 3 + 1) / 2
      have hm_lt : m < q' + 3 := by omega
      have hm_ge : 2 ≤ m := by omega
      obtain ⟨⟨tail_m, hform_m⟩, h2_m, h3_m⟩ := ih m hm_lt hm_ge
      have hexp : maxReluChain (q' + 3) =
          NeuralNetwork.ANNChain.cons (pairMaxHead (q' + 3))
            (NeuralNetwork.ANNChain.cons
              ((pairMaxHead m).comp (pairMaxReadout (q' + 3))) tail_m) := by
        rw [maxReluChain.eq_4]
        change (maxReluChain m).comp
          (NeuralNetwork.ANNChain.cons (pairMaxHead (q' + 3))
            (NeuralNetwork.ANNChain.single (pairMaxReadout (q' + 3)))) = _
        rw [NeuralNetwork.ANNChain.comp_cons, NeuralNetwork.ANNChain.comp_single, hform_m,
          NeuralNetwork.ANNChain.prependComp_cons]
      refine ⟨⟨_, hexp⟩, fun h ↦ by omega, fun _ ↦ ?_⟩
      have hspliced : nnzLayer ((pairMaxHead m).comp (pairMaxReadout (q' + 3))) ≤ 6 * m := by
        rw [nnzLayer_def, NeuralNetwork.AffineLayer.weight_comp,
          NeuralNetwork.AffineLayer.bias_comp, bias_pairMaxHead, bias_pairMaxReadout,
          Matrix.mulVec_zero, add_zero, nnzVec_zero, add_zero]
        exact (nnzMatrix_mul_le_of_row_le _ _ (row_nnzVec_pairMaxReadout_le (q' + 3))).trans
          (by rw [nnzMatrix_pairMaxHead]; omega)
      have hchain_m : nnzChain (maxReluChain m) = 2 * m + nnzChain tail_m := by
        rw [hform_m, nnzChain_cons, nnzLayer_pairMaxHead]
      have hstep : nnzChain (maxReluChain (q' + 3)) ≤
          2 * (q' + 3) + 4 * m + nnzChain (maxReluChain m) := by
        rw [hexp, nnzChain_cons, nnzChain_cons, nnzLayer_pairMaxHead]
        omega
      rcases eq_or_lt_of_le hm_ge with hm_eq | hm_gt
      · have hcm : nnzChain (maxReluChain m) = 7 := h2_m hm_eq.symm
        omega
      · have hcm := h3_m hm_gt
        omega

/-- Sparse nonzero parameter bound `nnzCount (maxReluANN q) ≤ 16 * q` for every `1 ≤ q`. -/
theorem nnzCount_maxReluANN_le {q : ℕ} (hq : 1 ≤ q) :
    nnzCount (maxReluANN q) ≤ 16 * q := by
  match q with
  | 0 => omega
  | 1 =>
    rw [maxReluANN_def, maxReluChain.eq_2, nnzCount_mk, nnzChain_single, nnzLayer_def,
      nnzMatrix_eq_sum_nnzVec, Fin.sum_univ_one, nnzVec_zero]
    simp [nnzVec_eq_sum_ite]
  | 2 =>
    have h := (maxReluChain_head_and_nnz (q := 2) le_rfl).2.1 rfl
    rw [maxReluANN_def, nnzCount_mk, h]; omega
  | q' + 3 =>
    have h := (maxReluChain_head_and_nnz (q := q' + 3) (by omega)).2.2 (by omega)
    rw [maxReluANN_def, nnzCount_mk]
    omega

/-- Exact realization of `maxReluANN q` under `NeuralNetwork.relu` as the coordinatewise maximum
`Finset.univ.sup'` on `Fin q → ℝ` for every `0 < q`. -/
theorem realizeAt_maxReluANN {q : ℕ} (hq : 0 < q) (x : Fin q → ℝ) :
    (maxReluANN q).realizeAt NeuralNetwork.relu (inDim_maxReluANN q) (outDim_maxReluANN q) x 0 =
      Finset.univ.sup' (univ_fin_nonempty hq) x := by
  rw [show (maxReluANN q).realizeAt NeuralNetwork.relu (inDim_maxReluANN q) (outDim_maxReluANN q)
    x 0 = (maxReluChain q).realize NeuralNetwork.relu x 0 from rfl]
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 => omega
    | 1 =>
      rw [maxReluChain.eq_2, sup'_univ_one]
      simp [Matrix.mulVec, dotProduct]
    | 2 =>
      rw [maxReluChain.eq_3, ← sup'_univ_one ((pairMaxChain 2).realize NeuralNetwork.relu x)]
      exact sup'_realize_pairMaxChain (by decide) x
    | q' + 3 =>
      rw [maxReluChain.eq_4, NeuralNetwork.ANNChain.realize_comp,
        ih ((q' + 3 + 1) / 2) (by omega) (by omega),
        sup'_realize_pairMaxChain hq]

/-- Exact realization of `minReluANN q` under `NeuralNetwork.relu` as the coordinatewise minimum
`Finset.univ.inf'` on `Fin q → ℝ` for every `0 < q`. -/
theorem realizeAt_minReluANN {q : ℕ} (hq : 0 < q) (x : Fin q → ℝ) :
    (minReluANN q).realizeAt NeuralNetwork.relu (inDim_minReluANN q) (outDim_minReluANN q) x 0 =
      Finset.univ.inf' (univ_fin_nonempty hq) x := by
  have hval :
      (minReluANN q).realizeAt NeuralNetwork.relu (inDim_minReluANN q) (outDim_minReluANN q) x 0 =
        -((maxReluANN q).realizeAt NeuralNetwork.relu (inDim_maxReluANN q) (outDim_maxReluANN q)
          (-x) 0) := by
    have hmin : (minReluANN q).realizeAt NeuralNetwork.relu
        (inDim_minReluANN q) (outDim_minReluANN q) x 0 =
        (negOutChain (negInChain (maxReluChain q))).realize NeuralNetwork.relu x 0 := rfl
    have hmax : (maxReluANN q).realizeAt NeuralNetwork.relu
        (inDim_maxReluANN q) (outDim_maxReluANN q) (-x) 0 =
        (maxReluChain q).realize NeuralNetwork.relu (-x) 0 := rfl
    rw [hmin, hmax, realize_negOutChain, realize_negInChain, Pi.neg_apply]
  rw [hval, realizeAt_maxReluANN hq (-x)]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' (univ_fin_nonempty hq) x fun i hi ↦ ?_
    have hle : (-x) i ≤ Finset.univ.sup' (univ_fin_nonempty hq) (-x) := Finset.le_sup' (-x) hi
    have hneg : (-x) i = -(x i) := rfl
    linarith
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' (univ_fin_nonempty hq) (-x)
    have hinf : Finset.univ.inf' (univ_fin_nonempty hq) x ≤ x i := Finset.inf'_le x hi
    have hneg : (-x) i = -(x i) := rfl
    linarith

/-- Global convexity on `Fin q → ℝ` of the scalar map realized by `maxReluANN q` for `0 < q`. -/
theorem convexOn_realizeAt_maxReluANN {q : ℕ} (hq : 0 < q) :
    ConvexOn ℝ Set.univ (fun x : Fin q → ℝ ↦
      (maxReluANN q).realizeAt NeuralNetwork.relu (inDim_maxReluANN q) (outDim_maxReluANN q) x 0) :=
  by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [realizeAt_maxReluANN hq, smul_eq_mul]
  refine Finset.sup'_le _ _ fun i hi ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' x hi) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' y hi) hb)

/-- Global concavity on `Fin q → ℝ` of the scalar map realized by `minReluANN q` for `0 < q`. -/
theorem concaveOn_realizeAt_minReluANN {q : ℕ} (hq : 0 < q) :
    ConcaveOn ℝ Set.univ (fun x : Fin q → ℝ ↦
      (minReluANN q).realizeAt NeuralNetwork.relu (inDim_minReluANN q) (outDim_minReluANN q) x 0) :=
  by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [realizeAt_minReluANN hq, smul_eq_mul]
  refine Finset.le_inf' (univ_fin_nonempty hq) (a • x + b • y) fun i hi ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.inf'_le x hi) ha)
    (mul_le_mul_of_nonneg_left (Finset.inf'_le y hi) hb)

/-- Bundled complexity and realization guarantee for coordinatewise `max` and `min` on `ℝ^q`
(`1 ≤ q`): hidden-layer depth `Nat.clog 2 q`, affine-layer depth `Nat.clog 2 q + 1`, hidden width
at most `3 * q`, sparse parameter count `nnzCount ≤ 16 * q`, and global convexity/concavity. -/
theorem exists_max_min_relu_mlp {q : ℕ} (hq : 1 ≤ q) :
    ∃ (Φ Ψ : NeuralNetwork.ANN) (hinΦ : Φ.inDim = q) (houtΦ : Φ.outDim = 1)
      (hinΨ : Ψ.inDim = q) (houtΨ : Ψ.outDim = 1),
      Φ.HasPosDims ∧ Ψ.HasPosDims ∧
      Φ.hiddenLength ≤ Nat.clog 2 q ∧ Φ.length ≤ Nat.clog 2 q + 1 ∧
      Φ.maxHiddenWidth ≤ 3 * q ∧ nnzCount Φ ≤ 16 * q ∧
      Ψ.hiddenLength ≤ Nat.clog 2 q ∧ Ψ.length ≤ Nat.clog 2 q + 1 ∧
      Ψ.maxHiddenWidth ≤ 3 * q ∧ nnzCount Ψ ≤ 16 * q ∧
      ConvexOn ℝ Set.univ (fun x : Fin q → ℝ ↦ Φ.realizeAt NeuralNetwork.relu hinΦ houtΦ x 0) ∧
      ConcaveOn ℝ Set.univ (fun x : Fin q → ℝ ↦ Ψ.realizeAt NeuralNetwork.relu hinΨ houtΨ x 0) ∧
      (∀ x : Fin q → ℝ,
        Φ.realizeAt NeuralNetwork.relu hinΦ houtΦ x 0 =
          Finset.univ.sup' (univ_fin_nonempty hq) x) ∧
      (∀ x : Fin q → ℝ,
        Ψ.realizeAt NeuralNetwork.relu hinΨ houtΨ x 0 =
          Finset.univ.inf' (univ_fin_nonempty hq) x) :=
  ⟨maxReluANN q, minReluANN q, rfl, rfl, rfl, rfl,
    hasPosDims_maxReluANN hq, hasPosDims_minReluANN hq,
    (hiddenLength_maxReluANN hq).le, (length_maxReluANN hq).le,
    maxHiddenWidth_maxReluANN_le q, nnzCount_maxReluANN_le hq,
    (by rw [hiddenLength_minReluANN, hiddenLength_maxReluANN hq]),
    (by rw [length_minReluANN, length_maxReluANN hq]),
    (by rw [maxHiddenWidth_minReluANN]; exact maxHiddenWidth_maxReluANN_le q),
    (by rw [nnzCount_minReluANN]; exact nnzCount_maxReluANN_le hq),
    convexOn_realizeAt_maxReluANN hq, concaveOn_realizeAt_minReluANN hq,
    realizeAt_maxReluANN hq, realizeAt_minReluANN hq⟩

private lemma affine_parallelogram_of_length_one {Φ : NeuralNetwork.ANN} (hL : Φ.length = 1)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 1) (a : ℝ → ℝ) (u v : Fin 2 → ℝ) :
    Φ.realizeAt a hin hout 0 0 + Φ.realizeAt a hin hout (u + v) 0 =
      Φ.realizeAt a hin hout u 0 + Φ.realizeAt a hin hout v 0 := by
  rcases Φ with ⟨m, n, c⟩
  change m = 2 at hin; subst hin
  change n = 1 at hout; subst hout
  cases c with
  | single L =>
    simp only [NeuralNetwork.ANN.realizeAt_rfl, NeuralNetwork.ANN.realize_mk,
      NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
      Matrix.mulVec_zero, Matrix.mulVec_add, Pi.zero_apply, Pi.add_apply]
    ring
  | cons _ tail =>
    have ht := tail.one_le_length
    simp only [NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_cons] at hL
    omega

/-- Affine-depth sharpness for `q = 2`: no single-affine-layer network (`Φ.length = 1`, where
`Nat.clog 2 2 = 1`) can realize the binary maximum `x ↦ max (x 0) (x 1)` on `Fin 2 → ℝ`. -/
theorem not_exists_length_one_realize_max_two :
    ¬ ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 1),
      Φ.length = 1 ∧
      ∀ x : Fin 2 → ℝ, Φ.realizeAt NeuralNetwork.relu hin hout x 0 = max (x 0) (x 1) := by
  rintro ⟨Φ, hin, hout, hL, hreal⟩
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have hpar := affine_parallelogram_of_length_one hL hin hout NeuralNetwork.relu e₀ e₁
  rw [hreal 0, hreal (e₀ + e₁), hreal e₀, hreal e₁] at hpar
  simp [e₀, e₁] at hpar

/-- Affine-depth sharpness for `q = 2`: no single-affine-layer network (`Ψ.length = 1`, where
`Nat.clog 2 2 = 1`) can realize the binary minimum `x ↦ min (x 0) (x 1)` on `Fin 2 → ℝ`. -/
theorem not_exists_length_one_realize_min_two :
    ¬ ∃ (Ψ : NeuralNetwork.ANN) (hin : Ψ.inDim = 2) (hout : Ψ.outDim = 1),
      Ψ.length = 1 ∧
      ∀ x : Fin 2 → ℝ, Ψ.realizeAt NeuralNetwork.relu hin hout x 0 = min (x 0) (x 1) := by
  rintro ⟨Ψ, hin, hout, hL, hreal⟩
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  have hpar := affine_parallelogram_of_length_one hL hin hout NeuralNetwork.relu e₀ e₁
  rw [hreal 0, hreal (e₀ + e₁), hreal e₀, hreal e₁] at hpar
  simp [e₀, e₁] at hpar

end MaxMinReluMLP

/-! ### 2. Finite-Sample `ReLU`-MLP Representability and Uniform Net Upgrade -/

section ReluMLPComputation

/-- Abstract in-context dual-envelope formula
`x ↦ Φ_M (fun m ↦ ⟪p m, x⟫_ℝ + Ψ_N (fun n ↦ y n - ⟪p m, ξ n⟫_ℝ))` combining `M` Hilbert-space
inner products and `N` paired context samples `(ξ_n, y_n)`. -/
def reluMLPFormula {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M N : ℕ} (p : Fin M → H) (ξ : Fin N → H) (y : Fin N → ℝ)
    (Φ_M : (Fin M → ℝ) → ℝ) (Ψ_N : (Fin N → ℝ) → ℝ) (x : H) : ℝ :=
  Φ_M (fun m ↦ ⟪p m, x⟫_ℝ + Ψ_N (fun n ↦ y n - ⟪p m, ξ n⟫_ℝ))

lemma reluMLPFormula_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M N : ℕ} (p : Fin M → H) (ξ : Fin N → H) (y : Fin N → ℝ)
    (Φ_M : (Fin M → ℝ) → ℝ) (Ψ_N : (Fin N → ℝ) → ℝ) (x : H) :
    reluMLPFormula p ξ y Φ_M Ψ_N x =
      Φ_M (fun m ↦ ⟪p m, x⟫_ℝ + Ψ_N (fun n ↦ y n - ⟪p m, ξ n⟫_ℝ)) := rfl

@[simp, grind =]
lemma reluMLPFormula_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M N : ℕ} (p : Fin M → H) (ξ : Fin N → H) (y : Fin N → ℝ)
    (Φ_M : (Fin M → ℝ) → ℝ) (Ψ_N : (Fin N → ℝ) → ℝ) (x : H) :
    reluMLPFormula p ξ y Φ_M Ψ_N x =
      Φ_M (fun m ↦ ⟪p m, x⟫_ℝ + Ψ_N (fun n ↦ y n - ⟪p m, ξ n⟫_ℝ)) := rfl

/-- In-context `ReLU`-MLP reconstruction functional induced by concrete `NeuralNetwork.ANN`
architectures `Φ_M : ℝ^M → ℝ` and `Ψ_N : ℝ^N → ℝ`, directions `p : Fin M → H`, and sample context
`(ξ, y)`. -/
def reluMLPReconstruction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M N : ℕ} (p : Fin M → H) (ξ : Fin N → H) (y : Fin N → ℝ)
    (Φ_M Ψ_N : NeuralNetwork.ANN) (hinM : Φ_M.inDim = M) (houtM : Φ_M.outDim = 1)
    (hinN : Ψ_N.inDim = N) (houtN : Ψ_N.outDim = 1) (x : H) : ℝ :=
  reluMLPFormula p ξ y
    (fun z ↦ Φ_M.realizeAt NeuralNetwork.relu hinM houtM z 0)
    (fun u ↦ Ψ_N.realizeAt NeuralNetwork.relu hinN houtN u 0) x

lemma reluMLPReconstruction_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M N : ℕ} (p : Fin M → H) (ξ : Fin N → H) (y : Fin N → ℝ)
    (Φ_M Ψ_N : NeuralNetwork.ANN) (hinM : Φ_M.inDim = M) (houtM : Φ_M.outDim = 1)
    (hinN : Ψ_N.inDim = N) (houtN : Ψ_N.outDim = 1) (x : H) :
    reluMLPReconstruction p ξ y Φ_M Ψ_N hinM houtM hinN houtN x =
      Φ_M.realizeAt NeuralNetwork.relu hinM houtM
        (fun m ↦ ⟪p m, x⟫_ℝ +
          Ψ_N.realizeAt NeuralNetwork.relu hinN houtN (fun n ↦ y n - ⟪p m, ξ n⟫_ℝ) 0) 0 := rfl

/-- Instantiating `reluMLPReconstruction` with `maxReluANN M` and `minReluANN N` recovers
`discretizedDual y ξ p` identically at every point of `H`. -/
theorem reluMLPReconstruction_max_min_eq_discretizedDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M N : ℕ} [NeZero M] [NeZero N]
    (p : Fin M → H) (ξ : Fin N → H) (y : Fin N → ℝ) (x : H) :
    reluMLPReconstruction p ξ y (maxReluANN M) (minReluANN N)
      (inDim_maxReluANN M) (outDim_maxReluANN M)
      (inDim_minReluANN N) (outDim_minReluANN N) x = discretizedDual y ξ p x := by
  rw [reluMLPReconstruction_def, realizeAt_maxReluANN (NeZero.pos M), discretizedDual_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun m _ ↦ ?_
  rw [realizeAt_minReluANN (NeZero.pos N)]

/-- Finite-sample `ReLU`-MLP representability and uniform net upgrade: given any convex
`L`-Lipschitz functional `ρ : H → ℝ` on a convex subset `C ⊆ H` (`L > 0`), paired sample data
`(ξ_n, y_n)` in `C × ℝ` with `y_n = ρ (ξ_n)`, and accuracy `ε > 0`, there exist `M > 0`, dual
directions `p : Fin M → H` in `closedBall 0 L`, a convex `ReLU`-MLP `Φ_M : ℝ^M → ℝ`, and a
concave `ReLU`-MLP `Ψ_N : ℝ^N → ℝ` satisfying the sparse Petersen–Zech complexity bounds such that
the realized network `f` is convex on `H`, `L`-Lipschitz on `H`, approximates `ρ` strictly within
`ε` on all `N` samples, and satisfies `sSup ((fun ξ' ↦ |ρ ξ' - f ξ'|) '' C) < ε` whenever
`Set.range ξ` contains an `ε / (4 * L)`-net of `C`. -/
theorem relu_mlp_computation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} (hC : Convex ℝ C) {L : ℝ} (hL : 0 < L) {ρ : H → ℝ}
    (hρConv : ConvexOn ℝ C ρ) (hρLip : LipschitzOnWith L.toNNReal ρ C)
    {N : ℕ} [NeZero N] {ξ : Fin N → H} {y : Fin N → ℝ}
    (hξ : ∀ n, ξ n ∈ C) (hy : ∀ n, y n = ρ (ξ n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (hM : 0 < M) (p : Fin M → H) (Φ_M Ψ_N : NeuralNetwork.ANN)
      (hinM : Φ_M.inDim = M) (houtM : Φ_M.outDim = 1)
      (hinN : Ψ_N.inDim = N) (houtN : Ψ_N.outDim = 1),
      let f := reluMLPReconstruction p ξ y Φ_M Ψ_N hinM houtM hinN houtN
      (∀ m, p m ∈ Metric.closedBall (0 : H) L) ∧
      Φ_M.HasPosDims ∧ Ψ_N.HasPosDims ∧
      ConvexOn ℝ Set.univ (fun z : Fin M → ℝ ↦ Φ_M.realizeAt NeuralNetwork.relu hinM houtM z 0) ∧
      ConcaveOn ℝ Set.univ (fun u : Fin N → ℝ ↦ Ψ_N.realizeAt NeuralNetwork.relu hinN houtN u 0) ∧
      nnzCount Φ_M ≤ 16 * M ∧ Φ_M.maxHiddenWidth ≤ 3 * M ∧
      Φ_M.hiddenLength ≤ Nat.clog 2 M ∧ Φ_M.length ≤ Nat.clog 2 M + 1 ∧
      nnzCount Ψ_N ≤ 16 * N ∧ Ψ_N.maxHiddenWidth ≤ 3 * N ∧
      Ψ_N.hiddenLength ≤ Nat.clog 2 N ∧ Ψ_N.length ≤ Nat.clog 2 N + 1 ∧
      (∀ z : Fin M → ℝ,
        Φ_M.realizeAt NeuralNetwork.relu hinM houtM z 0 =
          Finset.univ.sup' (univ_fin_nonempty hM) z) ∧
      (∀ u : Fin N → ℝ,
        Ψ_N.realizeAt NeuralNetwork.relu hinN houtN u 0 =
          Finset.univ.inf' Finset.univ_nonempty u) ∧
      ConvexOn ℝ Set.univ f ∧ LipschitzWith L.toNNReal f ∧
      Finset.univ.sup' Finset.univ_nonempty (fun n ↦ |ρ (ξ n) - f (ξ n)|) < ε ∧
      ((∃ X ⊆ Set.range ξ, IsNet (ε / (4 * L)) C X) →
        (∀ x ∈ C, |ρ x - f x| < ε) ∧ sSup ((fun x ↦ |ρ x - f x|) '' C) < ε) := by
  have hK_ne : (Set.range ξ).Nonempty := ⟨ξ 0, 0, rfl⟩
  have hK_comp : IsCompact (Set.range ξ) := (Set.finite_range ξ).isCompact
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨_, _, _, _, _, _, M, hM, p, hp_net, herrK, _, hconv_disc, hlip_disc⟩ :=
    exists_discretizedDual_approx_of_isCompact hL.le ρ ξ hK_ne hK_comp hε2
  let instM : NeZero M := ⟨hM.ne'⟩
  have hy_eq : y = fun n ↦ ρ (ξ n) := funext hy
  have hp_ball : ∀ m, p m ∈ Metric.closedBall (0 : H) L := fun m ↦ (hp_net.subset ⟨m, rfl⟩).2
  have hfeq : reluMLPReconstruction p ξ y (maxReluANN M) (minReluANN N)
      (inDim_maxReluANN M) (outDim_maxReluANN M)
      (inDim_minReluANN N) (outDim_minReluANN N) =
      discretizedDual (fun n ↦ ρ (ξ n)) ξ p := by
    ext x
    rw [reluMLPReconstruction_max_min_eq_discretizedDual, hy_eq]
  have hsample_lt : ∀ n : Fin N,
      |ρ (ξ n) - discretizedDual (fun k ↦ ρ (ξ k)) ξ p (ξ n)| < ε / 2 := by
    intro n
    have hinterp := whitneyMcShaneExt_eval_sample hC hL.le hρConv hρLip hξ n
    rw [← hinterp]
    exact herrK (ξ n) ⟨n, rfl⟩
  let μ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun n ↦
    |ρ (ξ n) - discretizedDual (fun k ↦ ρ (ξ k)) ξ p (ξ n)|
  have hμ_lt : μ < ε / 2 := (Finset.sup'_lt_iff Finset.univ_nonempty).2 fun n _ ↦ hsample_lt n
  have hN1 : 1 ≤ N := NeZero.pos N
  refine ⟨M, hM, p, maxReluANN M, minReluANN N, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  refine ⟨hp_ball, hasPosDims_maxReluANN hM, hasPosDims_minReluANN hN1,
    convexOn_realizeAt_maxReluANN hM, concaveOn_realizeAt_minReluANN hN1,
    nnzCount_maxReluANN_le hM, maxHiddenWidth_maxReluANN_le M,
    (hiddenLength_maxReluANN hM).le, (length_maxReluANN hM).le,
    by rw [nnzCount_minReluANN]; exact nnzCount_maxReluANN_le hN1,
    by rw [maxHiddenWidth_minReluANN]; exact maxHiddenWidth_maxReluANN_le N,
    by rw [hiddenLength_minReluANN, hiddenLength_maxReluANN hN1],
    by rw [length_minReluANN, length_maxReluANN hN1],
    realizeAt_maxReluANN hM,
    fun u ↦ realizeAt_minReluANN hN1 u,
    hfeq ▸ hconv_disc, hfeq ▸ hlip_disc, ?_, ?_⟩
  · rw [hfeq]
    exact hμ_lt.trans (half_lt_self hε)
  · rintro ⟨X, hXsub, hXnet⟩
    rw [hfeq]
    set g := discretizedDual (fun k ↦ ρ (ξ k)) ξ p
    have hpt : ∀ x ∈ C, |ρ x - g x| ≤ ε / 2 + μ := by
      intro x hx
      obtain ⟨z, hzX, hxz⟩ := hXnet.exists_norm_sub_le hx
      obtain ⟨n₀, rfl⟩ := hXsub hzX
      have hρ_step : |ρ x - ρ (ξ n₀)| ≤ L * ‖x - ξ n₀‖ := by
        have hd := hρLip.dist_le_mul x hx (ξ n₀) (hξ n₀)
        rwa [Real.coe_toNNReal L hL.le, Real.dist_eq, dist_eq_norm] at hd
      have hg_step : |g (ξ n₀) - g x| ≤ L * ‖x - ξ n₀‖ := by
        have hd := hlip_disc.dist_le_mul (ξ n₀) x
        rwa [Real.coe_toNNReal L hL.le, Real.dist_eq, dist_eq_norm, norm_sub_rev] at hd
      have hmid : |ρ (ξ n₀) - g (ξ n₀)| ≤ μ :=
        Finset.le_sup' (fun n ↦ |ρ (ξ n) - g (ξ n)|) (Finset.mem_univ n₀)
      have hLnet : L * ‖x - ξ n₀‖ ≤ ε / 4 := by
        calc L * ‖x - ξ n₀‖ ≤ L * (ε / (4 * L)) := mul_le_mul_of_nonneg_left hxz hL.le
          _ = ε / 4 := by field_simp [hL.ne']
      have hsum_eq : ρ x - g x = (ρ x - ρ (ξ n₀)) + (ρ (ξ n₀) - g (ξ n₀)) + (g (ξ n₀) - g x) := by
        ring
      have h1 := abs_add_le ((ρ x - ρ (ξ n₀)) + (ρ (ξ n₀) - g (ξ n₀))) (g (ξ n₀) - g x)
      have h2 := abs_add_le (ρ x - ρ (ξ n₀)) (ρ (ξ n₀) - g (ξ n₀))
      rw [← hsum_eq] at h1
      linarith
    refine ⟨fun x hx ↦ (hpt x hx).trans_lt (by linarith), ?_⟩
    have himg_ne : ((fun x ↦ |ρ x - g x|) '' C).Nonempty := ⟨|ρ (ξ 0) - g (ξ 0)|, ξ 0, hξ 0, rfl⟩
    exact lt_of_le_of_lt (csSup_le himg_ne (by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx)) (by linarith)

end ReluMLPComputation

/-! ### 3. Convexity and Lipschitzness Certificate for Convex Neural Functionals -/

section Certificate

namespace ConvexNeuralFunctional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cauchy–Schwarz Euclidean norm bound on the affine input feature map of a
`ConvexNeuralFunctional`:
`‖inputLayer x - inputLayer y‖_2 ≤ (∑_m ‖p_m‖_H^2)^{1/2} ‖x - y‖_H`. -/
theorem norm_toLp_inputLayer_sub_le (Φ : ConvexNeuralFunctional H) (x y : H) :
    ‖WithLp.toLp 2 (Φ.inputLayer x) - WithLp.toLp 2 (Φ.inputLayer y)‖ ≤
      Real.sqrt (∑ m : Fin Φ.inFeatures, ‖Φ.directions m‖ ^ 2) * ‖x - y‖ := by
  have hsum_nonneg : 0 ≤ ∑ m : Fin Φ.inFeatures, ‖Φ.directions m‖ ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  have hrhs_nonneg : 0 ≤ Real.sqrt (∑ m : Fin Φ.inFeatures, ‖Φ.directions m‖ ^ 2) * ‖x - y‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hsum_nonneg, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hdiff : (WithLp.toLp 2 (Φ.inputLayer x) - WithLp.toLp 2 (Φ.inputLayer y)).ofLp m =
      ⟪Φ.directions m, x - y⟫_ℝ := by
    simp only [PiLp.sub_apply, inputLayer_apply, inner_sub_right]
    ring
  rw [hdiff, Real.norm_eq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (Φ.directions m) (x - y)) 2

/-- Every admissible `ConvexNeuralFunctional` defines a globally convex functional on `H`. -/
theorem convexOn_eval {Φ : ConvexNeuralFunctional H} (hΦ : Φ.IsAdmissible) :
    ConvexOn ℝ Set.univ Φ.eval := by
  have hhead := Φ.headNet.convexOn_eval ((isAdmissible_iff Φ).mp hΦ).2.2.2.2.2.2
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have haff : Φ.inputLayer (a • x + b • y) = a • Φ.inputLayer x + b • Φ.inputLayer y := by
    ext m
    simp only [inputLayer_apply, inner_add_right, inner_smul_right, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    calc a * ⟪Φ.directions m, x⟫_ℝ + b * ⟪Φ.directions m, y⟫_ℝ + Φ.offsets m
        = a * ⟪Φ.directions m, x⟫_ℝ + b * ⟪Φ.directions m, y⟫_ℝ + (a + b) * Φ.offsets m := by
            rw [hab, one_mul]
      _ = a * (⟪Φ.directions m, x⟫_ℝ + Φ.offsets m) +
            b * (⟪Φ.directions m, y⟫_ℝ + Φ.offsets m) := by ring
  rw [eval_def, eval_def, eval_def, haff]
  exact hhead.2 trivial trivial ha hb hab

/-- Explicit Lipschitz constant bound for an admissible `ConvexNeuralFunctional`:
`Φ.eval` is Lipschitz with constant
`Φ.headNet.opNormProd * (∑_m ‖p_m‖_H^2)^{1/2}`. -/
theorem lipschitzWith_eval {Φ : ConvexNeuralFunctional H} (hΦ : Φ.IsAdmissible) :
    LipschitzWith
      (Φ.headNet.opNormProd * Real.sqrt (∑ m : Fin Φ.inFeatures, ‖Φ.directions m‖ ^ 2)).toNNReal
      Φ.eval := by
  have hhead := Φ.headNet.lipschitzWith_evalEuclid ((isAdmissible_iff Φ).mp hΦ).2.2.2.2.2.2
  have hK_nonneg : 0 ≤
      Φ.headNet.opNormProd * Real.sqrt (∑ m : Fin Φ.inFeatures, ‖Φ.directions m‖ ^ 2) :=
    mul_nonneg Φ.headNet.opNormProd_nonneg (Real.sqrt_nonneg _)
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal _ hK_nonneg]
  intro x y
  have hstep := (lipschitzWith_iff_dist_le_mul.mp hhead)
    (WithLp.toLp 2 (Φ.inputLayer x)) (WithLp.toLp 2 (Φ.inputLayer y))
  rw [Real.coe_toNNReal _ Φ.headNet.opNormProd_nonneg, PReLUMaxChain.evalEuclid_toLp,
    PReLUMaxChain.evalEuclid_toLp, ← eval_def, ← eval_def, dist_eq_norm] at hstep
  rw [dist_eq_norm x y]
  exact hstep.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Φ.norm_toLp_inputLayer_sub_le x y)
      Φ.headNet.opNormProd_nonneg)

/-- Optimal Lipschitz bound
`\mathrm{Lip}(Φ.eval) ≤ Φ.headNet.opNormProd * (∑_m ‖p_m‖_H^2)^{1/2}` for any admissible
`ConvexNeuralFunctional`. -/
theorem optimalLip_eval_le {Φ : ConvexNeuralFunctional H} (hΦ : Φ.IsAdmissible) :
    optimalLip Φ.eval ≤
      Φ.headNet.opNormProd * Real.sqrt (∑ m : Fin Φ.inFeatures, ‖Φ.directions m‖ ^ 2) :=
  optimalLip_le_of_lipschitzWith
    (mul_nonneg Φ.headNet.opNormProd_nonneg (Real.sqrt_nonneg _))
    (Φ.lipschitzWith_eval hΦ)

end ConvexNeuralFunctional

/-- Every functional `f : H → ℝ` belonging to `IsCNF` is globally convex on `H`. -/
theorem IsCNF.convexOn_univ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} (hf : IsCNF f) : ConvexOn ℝ Set.univ f := by
  obtain ⟨Φ, hΦ, rfl⟩ := (isCNF_iff f).mp hf
  exact Φ.convexOn_eval hΦ

/-- Every functional `f : H → ℝ` belonging to `IsCNF` is globally Lipschitz on `H`. -/
theorem IsCNF.exists_lipschitzWith {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} (hf : IsCNF f) : ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨Φ, hΦ, rfl⟩ := (isCNF_iff f).mp hf
  exact ⟨_, Φ.lipschitzWith_eval hΦ⟩

/-- Canonical finite-dimensional feature subspace associated to a direction tuple `p : Fin M → H`
in a nontrivial space `H`: equals `Submodule.span ℝ (Set.range p)` whenever at least one direction
is nonzero, and a `1`-dimensional line otherwise. -/
noncomputable def directionSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {M : ℕ} (p : Fin M → H) : Submodule ℝ H :=
  by
    classical
    exact if (Submodule.span ℝ (Set.range p) : Submodule ℝ H) ≠ ⊥
      then Submodule.span ℝ (Set.range p)
      else Submodule.span ℝ {(exists_ne (0 : H)).choose}

private lemma directionSubspace_of_ne_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {M : ℕ} {p : Fin M → H}
    (h : (Submodule.span ℝ (Set.range p) : Submodule ℝ H) ≠ ⊥) :
    directionSubspace p = Submodule.span ℝ (Set.range p) := by
  classical
  change (if (Submodule.span ℝ (Set.range p) : Submodule ℝ H) ≠ ⊥ then _ else _) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

private lemma directionSubspace_of_eq_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {M : ℕ} {p : Fin M → H}
    (h : (Submodule.span ℝ (Set.range p) : Submodule ℝ H) = ⊥) :
    directionSubspace p = Submodule.span ℝ {(exists_ne (0 : H)).choose} := by
  classical
  change (if (Submodule.span ℝ (Set.range p) : Submodule ℝ H) ≠ ⊥ then _ else _) = _
  exact ite_eq_right_iff.mpr fun hne ↦ absurd h hne

private lemma finiteDimensional_directionSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {M : ℕ} (p : Fin M → H) :
    FiniteDimensional ℝ (directionSubspace p) := by
  by_cases h : (Submodule.span ℝ (Set.range p) : Submodule ℝ H) = ⊥
  · rw [directionSubspace_of_eq_bot h]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  · rw [directionSubspace_of_ne_bot h]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range p)

private lemma finrank_directionSubspace_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {M : ℕ} (p : Fin M → H) :
    0 < Module.finrank ℝ (directionSubspace p) := by
  let _ : FiniteDimensional ℝ (directionSubspace p) := finiteDimensional_directionSubspace p
  have hnt : Nontrivial (directionSubspace p) := by
    by_cases h : (Submodule.span ℝ (Set.range p) : Submodule ℝ H) = ⊥
    · rw [directionSubspace_of_eq_bot h]
      let v₀ := (exists_ne (0 : H)).choose
      have hv₀ : v₀ ≠ 0 := (exists_ne (0 : H)).choose_spec
      exact ⟨⟨0, Submodule.zero_mem _⟩, ⟨v₀, Submodule.mem_span_singleton_self v₀⟩,
        fun heq ↦ hv₀ (congrArg Subtype.val heq).symm⟩
    · rw [directionSubspace_of_ne_bot h]
      exact (Submodule.nontrivial_iff_ne_bot).mpr h
  exact Module.finrank_pos

private lemma mem_directionSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {M : ℕ} (p : Fin M → H) (m : Fin M) :
    p m ∈ directionSubspace p := by
  by_cases h : (Submodule.span ℝ (Set.range p) : Submodule ℝ H) = ⊥
  · rw [directionSubspace_of_eq_bot h]
    have hmem : p m ∈ (Submodule.span ℝ (Set.range p) : Submodule ℝ H) :=
      Submodule.subset_span ⟨m, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    rw [hmem]
    exact Submodule.zero_mem _
  · rw [directionSubspace_of_ne_bot h]
    exact Submodule.subset_span ⟨m, rfl⟩

/-- Canonical depth-`2`, width-`1` `ConvexNeuralFunctional` realizing the upper envelope
`x ↦ max_{m} (⟪p m, x⟫_ℝ + q m)` on a nontrivial real Hilbert space `H`. -/
noncomputable def maxAffineCNF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {M : ℕ} (p : Fin M → H) (q : Fin M → ℝ) : ConvexNeuralFunctional H where
  rankDim := Module.finrank ℝ (directionSubspace p)
  inFeatures := M
  subspace := directionSubspace p
  directions := p
  offsets := q
  headNet := maxAffineHeadChain M

@[simp, grind =]
lemma depth_maxAffineCNF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {M : ℕ} (p : Fin M → H) (q : Fin M → ℝ) :
    (maxAffineCNF p q).depth = 2 := rfl

@[simp, grind =]
lemma width_maxAffineCNF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {M : ℕ} (p : Fin M → H) (q : Fin M → ℝ) :
    (maxAffineCNF p q).width = 1 := rfl

/-- `maxAffineCNF p q` satisfies all CNF admissibility requirements whenever `0 < M`. -/
theorem isAdmissible_maxAffineCNF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {M : ℕ} (hM : 0 < M) (p : Fin M → H) (q : Fin M → ℝ) :
    (maxAffineCNF p q).IsAdmissible :=
  ⟨finrank_directionSubspace_pos p, hM, le_rfl, finiteDimensional_directionSubspace p, rfl,
    mem_directionSubspace p, isAdmissible_maxAffineHeadChain hM⟩

/-- Pointwise evaluation of `maxAffineCNF p q` for `0 < M`. -/
theorem eval_maxAffineCNF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {M : ℕ} (hM : 0 < M) (p : Fin M → H) (q : Fin M → ℝ) (x : H) :
    (maxAffineCNF p q).eval x =
      Finset.univ.sup' (univ_fin_nonempty hM) (fun m ↦ ⟪p m, x⟫_ℝ + q m) := by
  rw [ConvexNeuralFunctional.eval_apply]
  exact eval_maxAffineHeadChain hM _

/-- Every finite-dimensional discretized dual functional `discretizedDual y ξ p` on a nontrivial
Hilbert space `H` is exactly computable by an admissible depth-`2`, width-`1` CNF. -/
theorem isCNF_discretizedDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {N M : ℕ} [NeZero N] [NeZero M]
    (y : Fin N → ℝ) (ξ : Fin N → H) (p : Fin M → H) :
    IsCNF (discretizedDual y ξ p) := by
  refine (isCNF_iff _).mpr
    ⟨maxAffineCNF p (fun m ↦ Finset.univ.inf' Finset.univ_nonempty fun n ↦ y n - ⟪p m, ξ n⟫_ℝ),
      isAdmissible_maxAffineCNF (NeZero.pos M) _ _, ?_⟩
  ext x
  rw [eval_maxAffineCNF (NeZero.pos M), discretizedDual_def]

/-- Every `reluMLPFormula p ξ y Φ_M Ψ_N` whose outer map `Φ_M` computes the coordinatewise maximum
on `Fin M → ℝ` (`0 < M`) is exactly computable by an admissible CNF, regardless of the inner
context network `Ψ_N`. -/
theorem isCNF_reluMLPFormula_of_max {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Nontrivial H] {M N : ℕ} (hM : 0 < M) (p : Fin M → H) (ξ : Fin N → H) (y : Fin N → ℝ)
    {Φ_M : (Fin M → ℝ) → ℝ} (Ψ_N : (Fin N → ℝ) → ℝ)
    (hΦ : ∀ z : Fin M → ℝ, Φ_M z = Finset.univ.sup' (univ_fin_nonempty hM) z) :
    IsCNF (reluMLPFormula p ξ y Φ_M Ψ_N) := by
  refine (isCNF_iff _).mpr
    ⟨maxAffineCNF p (fun m ↦ Ψ_N (fun n ↦ y n - ⟪p m, ξ n⟫_ℝ)),
      isAdmissible_maxAffineCNF hM _ _, ?_⟩
  ext x
  rw [reluMLPFormula_apply, hΦ, eval_maxAffineCNF hM]

/-- Every canonical `ReLU`-MLP reconstruction `reluMLPReconstruction p ξ y (maxReluANN M)
(minReluANN N)` (`M ≥ 1`, `N : ℕ`) on a nontrivial Hilbert space `H` is exactly computable by an
admissible CNF. -/
theorem isCNF_reluMLPReconstruction_max_min {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {M N : ℕ} [NeZero M]
    (p : Fin M → H) (ξ : Fin N → H) (y : Fin N → ℝ) :
    IsCNF (reluMLPReconstruction p ξ y (maxReluANN M) (minReluANN N)
      (inDim_maxReluANN M) (outDim_maxReluANN M)
      (inDim_minReluANN N) (outDim_minReluANN N)) :=
  isCNF_reluMLPFormula_of_max (NeZero.pos M) p ξ y
    (fun u ↦ (minReluANN N).realizeAt NeuralNetwork.relu (inDim_minReluANN N)
      (outDim_minReluANN N) u 0)
    (realizeAt_maxReluANN (NeZero.pos M))

/-- Full convexity-and-Lipschitzness certification theorem:
(1) every admissible `ConvexNeuralFunctional` on a real inner product space `H` defines a convex
and Lipschitz functional on `H` with explicit Lipschitz bound; and
(2) on any nontrivial Hilbert space `H`, every canonical `ReLU`-MLP reconstruction produced by
`maxReluANN M` (`M ≥ 1`) and `minReluANN N` is itself an admissible `IsCNF` functional. -/
theorem certificate_convex_lipschitz_and_computable {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    (∀ Φ : ConvexNeuralFunctional H, Φ.IsAdmissible →
      ConvexOn ℝ Set.univ Φ.eval ∧
      LipschitzWith
        (Φ.headNet.opNormProd * Real.sqrt (∑ m : Fin Φ.inFeatures, ‖Φ.directions m‖ ^ 2)).toNNReal
        Φ.eval ∧
      optimalLip Φ.eval ≤
        Φ.headNet.opNormProd * Real.sqrt (∑ m : Fin Φ.inFeatures, ‖Φ.directions m‖ ^ 2)) ∧
    (Nontrivial H → ∀ {M N : ℕ} [NeZero M] (p : Fin M → H) (ξ : Fin N → H)
      (y : Fin N → ℝ),
      IsCNF (reluMLPReconstruction p ξ y (maxReluANN M) (minReluANN N)
        (inDim_maxReluANN M) (outDim_maxReluANN M)
        (inDim_minReluANN N) (outDim_minReluANN N))) :=
  ⟨fun Φ hΦ ↦ ⟨Φ.convexOn_eval hΦ, Φ.lipschitzWith_eval hΦ, Φ.optimalLip_eval_le hΦ⟩,
    fun hnt _ _ _ p ξ y ↦ @isCNF_reluMLPReconstruction_max_min H _ _ hnt _ _ _ p ξ y⟩

/-! ### 4. Concrete Hilbert-Space Benchmark -/

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for the `1`-Lipschitz convex norm functional
`ρ(x) = ‖x‖` on the unit disk `closedBall 0 1` and three non-collinear sample points, there exists
an admissible `IsCNF` `ReLU`-MLP reconstruction approximating `ρ` within `1 / 10` on all samples. -/
theorem exists_norm_disk_cnf_relu_reconstruction :
    let H := EuclideanSpace ℝ (Fin 2)
    let ξ : Fin 3 → H := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    ∃ f : H → ℝ, IsCNF f ∧ ConvexOn ℝ Set.univ f ∧ LipschitzWith 1 f ∧
      ∀ n : Fin 3, |‖ξ n‖ - f (ξ n)| < (1 / 10 : ℝ) := by
  let H := EuclideanSpace ℝ (Fin 2)
  let C : Set H := Metric.closedBall 0 1
  let ξ : Fin 3 → H := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  have hC : Convex ℝ C := convex_closedBall 0 1
  have hρConv : ConvexOn ℝ C (fun x : H ↦ ‖x‖) := convexOn_univ_norm.subset (Set.subset_univ C) hC
  have hρLip : LipschitzOnWith (1 : ℝ).toNNReal (fun x : H ↦ ‖x‖) C := by
    simpa using lipschitzWith_one_norm.lipschitzOnWith (s := C)
  have hξ : ∀ n : Fin 3, ξ n ∈ C := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      PiLp.norm_sq_eq_of_L2]
    fin_cases n <;> simp [ξ]
  obtain ⟨M, hM, p, Φ_M, Ψ_N, hinM, houtM, hinN, houtN, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hΦmax, _, hconv, hlip, hsup, -⟩ :=
    relu_mlp_computation hC zero_lt_one hρConv hρLip hξ (y := fun n ↦ ‖ξ n‖) (fun _ ↦ rfl)
      (ε := (1 / 10 : ℝ)) (by norm_num)
  let f := reluMLPReconstruction p ξ (fun n ↦ ‖ξ n‖) Φ_M Ψ_N hinM houtM hinN houtN
  have _hnt : Nontrivial H :=
    ⟨0, EuclideanSpace.single 0 1, fun h ↦ by
      have hv := congrArg (fun u : H ↦ u 0) h; simp at hv⟩
  have hcnf : IsCNF f :=
    isCNF_reluMLPFormula_of_max hM p ξ (fun n ↦ ‖ξ n‖)
      (fun u ↦ Ψ_N.realizeAt NeuralNetwork.relu hinN houtN u 0) hΦmax
  refine ⟨f, hcnf, hconv, by simpa using hlip, fun n ↦ ?_⟩
  exact (Finset.le_sup' (fun k : Fin 3 ↦ |‖ξ k‖ - f (ξ k)|) (Finset.mem_univ n)).trans_lt hsup

end Certificate

end Papers.arxiv_2605_08559
