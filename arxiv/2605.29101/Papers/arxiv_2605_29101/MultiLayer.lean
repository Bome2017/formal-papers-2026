module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bethan Evans, Benjamin Etheridge, Stephen Roberts, and Jared Tanner, "Model Merging by
Output-Space Projection", arXiv:2605.29101 (v1), https://arxiv.org/abs/2605.29101. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2605_29101.DiagonalQP

/-!
# Multi-Layer Merging: Cross-Layer Interactions, Non-Convexity, Sequential & Hybrid QP

Formalizes Appendix F (`multi_layer.tex`, lines 1–51) of Evans,
Etheridge, Roberts, and Tanner (*Model Merging by Output-Space Projection*, `arXiv:2605.29101v1`):

1. **Multi-layer simultaneous updates and $\delta_2 \delta_1$ interaction expansion
   (`multiPerturbedEval`, `twoLayer_perturbation_expansion`, `norm_interaction_term_le`)**:
   simultaneous weight updates $\Delta_\ell$ across all $M$ layers yield
   $(W_2 + \delta_2)(W_1 + \delta_1) x = W_2 W_1 x + W_2 \delta_1 x + \delta_2 W_1 x +
   \delta_2 \delta_1 x$ in two layers (and the full $2^M$ subset expansion in $M$ layers), with
   the cross-layer interaction term bounded by $\|\delta_2 (\delta_1 x)\| \le
   \|\delta_2\| \|\delta_1\| \|x\| = O(\varepsilon^2)$.
2. **Non-convexity of joint multi-layer merging (`not_convexOn_twoLayerJointLoss_box`)**:
   explicit proof that the joint two-layer squared-output objective over diagonal masks
   $(d_1, d_2)$ is non-convex even when restricted to the unit box $[0, 1]^2$ (and hence on
   $\mathbb{R}^2$), with $f(1, 0) = 0$, $f(0, 1) = 0$, and $f(1/2, 1/2) = 1/16 > 0$.
3. **Sequential layer-wise merging (`sequentialMerge`, `sequentialMergePrefix_loss_le`,
   `sequentialMerge_loss_le`, `sequentialMerge_strictly_suboptimal_vs_joint`)**:
   inductive layer-by-layer QP updates that recompute the upstream/downstream maps $Z_\ell, L_\ell$
   at each stage so every subproblem is an exact convex single-layer QP and calibration loss
   decreases monotonically, together with an explicit witness showing greedy sequential merging can
   be strictly suboptimal compared to joint optimization.
4. **Hybrid merging with QP refinement (`hybridRefineLayers`, `hybridRefineLayers_loss_le`)**:
   initializing from any multi-layer merged weights (e.g., Model Soup or Task Arithmetic) and
   refining selected layers via the single-layer QP guarantees calibration loss no worse than the
   initial heuristic merge.

## Main declarations

- `Papers.arxiv_2605_29101.ModelMerging.multiPerturbedEval`,
  `Papers.arxiv_2605_29101.ModelMerging.multiLayerLoss`,
  `Papers.arxiv_2605_29101.ModelMerging.twoLayer_perturbation_expansion`,
  `Papers.arxiv_2605_29101.ModelMerging.norm_interaction_term_le`,
  `Papers.arxiv_2605_29101.ModelMerging.networkMatrix_add_eq_sum_powerset`.
- `Papers.arxiv_2605_29101.ModelMerging.not_convexOn_twoLayerJointLoss_box`.
- `Papers.arxiv_2605_29101.ModelMerging.sequentialLayerStep`,
  `Papers.arxiv_2605_29101.ModelMerging.sequentialMerge`,
  `Papers.arxiv_2605_29101.ModelMerging.sequentialMergePrefix_loss_le`,
  `Papers.arxiv_2605_29101.ModelMerging.sequentialMerge_loss_le`,
  `Papers.arxiv_2605_29101.ModelMerging.sequentialMerge_strictly_suboptimal_vs_joint`.
- `Papers.arxiv_2605_29101.ModelMerging.hybridRefineLayers`,
  `Papers.arxiv_2605_29101.ModelMerging.hybridRefineLayers_loss_le`.

## Source correspondence

- `multi_layer.tex`, Appendix F (lines 1–51).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2605_29101.ModelMerging

section MultiLayerExpansion

variable {M : ℕ} {dims : ℕ → ℕ}

/-- Multi-layer perturbed model evaluation `h(x; θ + Δ)` obtained by adding weight residuals
`Δ ℓ` simultaneously at every layer `ℓ : Fin M`. -/
noncomputable def multiPerturbedEval
    (W Δ : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) : EuclideanSpace ℝ (Fin (dims M)) :=
  baseEval (fun ℓ ↦ W ℓ + Δ ℓ) x

theorem multiPerturbedEval_def
    (W Δ : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    multiPerturbedEval W Δ x = baseEval (fun ℓ ↦ W ℓ + Δ ℓ) x := rfl

/-- Multi-layer squared-output calibration loss `∑ j, ‖h(x_j; W) - y_j‖²`. -/
noncomputable def multiLayerLoss {n : ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M))) : ℝ :=
  ∑ j : Fin n, ‖baseEval W (x j) - y j‖ ^ 2

theorem multiLayerLoss_def {n : ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M))) :
    multiLayerLoss W x y = ∑ j : Fin n, ‖baseEval W (x j) - y j‖ ^ 2 := rfl

/-- Updating a single layer `N` of `W` by `diagMaskResidual δ d` reduces `multiLayerLoss` to
`diagLoss` around layer `N`. -/
theorem multiLayerLoss_update_eq_diagLoss {K n : ℕ}
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) (δ : Fin K → Matrix (Fin (dims (N.val + 1))) (Fin (dims N.val)) ℝ)
    (d : EuclideanSpace ℝ (Fin K × Fin (dims (N.val + 1))))
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M))) :
    multiLayerLoss (Function.update W N (W N + diagMaskResidual δ d)) x y =
      diagLoss (fun j ↦ diagSampleMatrix (upperComp W N) (lowerComp W N) δ (x j))
        (fun j ↦ baseEval W (x j) - y j) d := by
  rw [multiLayerLoss_def, ← sum_norm_sq_diagMergedEval_sub_eq]
  rfl

private lemma mul_toEuclideanLin {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin b) (Fin c) ℝ)
    (x : EuclideanSpace ℝ (Fin c)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-- Exact two-layer perturbation expansion (`multi_layer.tex` line 47):
`(W₂ + δ₂)(W₁ + δ₁) x = W₂ W₁ x + W₂ δ₁ x + δ₂ W₁ x + δ₂ δ₁ x`,
isolating the first-order linearisation and the cross-layer interaction term `δ₂ δ₁ x`. -/
theorem twoLayer_perturbation_expansion {d₀ r₁ c : ℕ}
    (W₁ : Matrix (Fin r₁) (Fin d₀) ℝ) (W₂ : Matrix (Fin c) (Fin r₁) ℝ)
    (δ₁ : Matrix (Fin r₁) (Fin d₀) ℝ) (δ₂ : Matrix (Fin c) (Fin r₁) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    ((W₂ + δ₂) * (W₁ + δ₁)).toEuclideanLin x =
      (W₂ * W₁).toEuclideanLin x +
        W₂.toEuclideanLin (δ₁.toEuclideanLin x) +
        δ₂.toEuclideanLin (W₁.toEuclideanLin x) +
        δ₂.toEuclideanLin (δ₁.toEuclideanLin x) := by
  have hmat : (W₂ + δ₂) * (W₁ + δ₁) = W₂ * W₁ + W₂ * δ₁ + δ₂ * W₁ + δ₂ * δ₁ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    abel
  rw [hmat, Matrix.toEuclideanLin, map_add, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.add_apply]
  change (W₂ * W₁).toEuclideanLin x + (W₂ * δ₁).toEuclideanLin x +
      (δ₂ * W₁).toEuclideanLin x + (δ₂ * δ₁).toEuclideanLin x = _
  rw [mul_toEuclideanLin W₂ δ₁ x, mul_toEuclideanLin δ₂ W₁ x, mul_toEuclideanLin δ₂ δ₁ x]

/-- Second-order norm bound on the cross-layer interaction term `δ₂ (δ₁ x)`:
`‖δ₂ (δ₁ x)‖ ≤ ‖δ₂.toEuclideanLin‖ * ‖δ₁.toEuclideanLin‖ * ‖x‖` (and `≤ ε² * ‖x‖` when
`‖δ₁.toEuclideanLin‖ ≤ ε` and `‖δ₂.toEuclideanLin‖ ≤ ε`). -/
theorem norm_interaction_term_le {d₀ r₁ c : ℕ}
    (δ₁ : Matrix (Fin r₁) (Fin d₀) ℝ) (δ₂ : Matrix (Fin c) (Fin r₁) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) :
    ‖δ₂.toEuclideanLin (δ₁.toEuclideanLin x)‖ ≤
      ‖δ₂.toEuclideanLin.toContinuousLinearMap‖ *
        ‖δ₁.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ := by
  have h2 := δ₂.toEuclideanLin.toContinuousLinearMap.le_opNorm (δ₁.toEuclideanLin x)
  have h1 := δ₁.toEuclideanLin.toContinuousLinearMap.le_opNorm x
  have hmul : ‖δ₂.toEuclideanLin.toContinuousLinearMap‖ * ‖δ₁.toEuclideanLin x‖ ≤
      ‖δ₂.toEuclideanLin.toContinuousLinearMap‖ *
        (‖δ₁.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖) :=
    mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  exact h2.trans (by simpa only [mul_assoc] using hmul)

/-- Quadratic `O(ε²)` norm bound on the cross-layer interaction term `δ₂ (δ₁ x)` when
`‖δ₁.toEuclideanLin‖ ≤ ε` and `‖δ₂.toEuclideanLin‖ ≤ ε` (`0 ≤ ε`). -/
theorem norm_interaction_term_le_sq {d₀ r₁ c : ℕ}
    (δ₁ : Matrix (Fin r₁) (Fin d₀) ℝ) (δ₂ : Matrix (Fin c) (Fin r₁) ℝ)
    (x : EuclideanSpace ℝ (Fin d₀)) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ‖δ₁.toEuclideanLin.toContinuousLinearMap‖ ≤ ε)
    (h2 : ‖δ₂.toEuclideanLin.toContinuousLinearMap‖ ≤ ε) :
    ‖δ₂.toEuclideanLin (δ₁.toEuclideanLin x)‖ ≤ ε ^ 2 * ‖x‖ := by
  have hbase := norm_interaction_term_le δ₁ δ₂ x
  have hprod : ‖δ₂.toEuclideanLin.toContinuousLinearMap‖ *
      ‖δ₁.toEuclideanLin.toContinuousLinearMap‖ ≤ ε ^ 2 := by
    rw [sq]
    exact mul_le_mul h2 h1 (norm_nonneg _) hε
  have hmul : ‖δ₂.toEuclideanLin.toContinuousLinearMap‖ *
      ‖δ₁.toEuclideanLin.toContinuousLinearMap‖ * ‖x‖ ≤ ε ^ 2 * ‖x‖ :=
    mul_le_mul_of_nonneg_right hprod (norm_nonneg x)
  exact hbase.trans hmul

/-- Layer-wise selection `if ℓ ∈ S then Δ ℓ else W ℓ` indexed by subset `S : Finset (Fin M)`. -/
def layerSubsetChoice
    (W Δ : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (S : Finset (Fin M)) (ℓ : Fin M) :
    Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ :=
  if ℓ ∈ S then Δ ℓ else W ℓ

private lemma prefixProd_layerSubsetChoice_insert_of_le
    (W Δ : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (S : Finset (Fin M)) (ℓk : Fin M) (m : ℕ) (hm : m ≤ M) (hmlt : m ≤ ℓk.val) :
    prefixProd (layerSubsetChoice W Δ (insert ℓk S)) m hm =
      prefixProd (layerSubsetChoice W Δ S) m hm := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [prefixProd_succ, prefixProd_succ]
    have hne : (⟨m, hm⟩ : Fin M) ≠ ℓk := Fin.ne_of_val_ne (Nat.ne_of_lt hmlt)
    have hch : layerSubsetChoice W Δ (insert ℓk S) ⟨m, hm⟩ =
        layerSubsetChoice W Δ S ⟨m, hm⟩ := by
      simp [layerSubsetChoice, Finset.mem_insert, hne]
    rw [hch, ihm (Nat.le_of_lt hm) (Nat.le_of_lt hmlt)]

private lemma prefixProd_add_eq_sum_powerset
    (W Δ : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (k : ℕ) (hk : k ≤ M) :
    prefixProd (fun ℓ ↦ W ℓ + Δ ℓ) k hk =
      ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset.filter
        (fun S ↦ ∀ ℓ ∈ S, ℓ.val < k),
        prefixProd (layerSubsetChoice W Δ S) k hk := by
  induction k with
  | zero =>
    have hsingleton : (Finset.univ : Finset (Fin M)).powerset.filter
        (fun S ↦ ∀ ℓ ∈ S, ℓ.val < 0) = {∅} := by
      ext S
      simp [Finset.eq_empty_iff_forall_notMem]
    rw [hsingleton, Finset.sum_singleton, prefixProd_zero, prefixProd_zero]
  | succ k ih =>
    have hk_le : k ≤ M := Nat.le_of_lt hk
    let ℓk : Fin M := ⟨k, hk⟩
    let prevFilter := (Finset.univ : Finset (Fin M)).powerset.filter
      (fun S ↦ ∀ ℓ ∈ S, ℓ.val < k)
    let currFilter := (Finset.univ : Finset (Fin M)).powerset.filter
      (fun S ↦ ∀ ℓ ∈ S, ℓ.val < k + 1)
    have hcurr_split : currFilter = prevFilter ∪ prevFilter.image (insert ℓk) := by
      ext S
      simp only [currFilter, prevFilter, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_powerset, Finset.subset_univ, true_and]
      constructor
      · intro hS
        by_cases hkmem : ℓk ∈ S
        · right
          refine ⟨S.erase ℓk, fun ℓ hℓ ↦ ?_, Finset.insert_erase hkmem⟩
          have hlt := hS ℓ (Finset.erase_subset _ _ hℓ)
          have hne : ℓ.val ≠ k := fun hval ↦ (Finset.ne_of_mem_erase hℓ) (Fin.ext hval)
          omega
        · left
          intro ℓ hℓ
          have hlt := hS ℓ hℓ
          have hne : ℓ.val ≠ k := fun hval ↦ hkmem ((show ℓ = ℓk from Fin.ext hval) ▸ hℓ)
          omega
      · rintro (hS | ⟨T, hT, rfl⟩)
        · exact fun ℓ hℓ ↦ Nat.lt_trans (hS ℓ hℓ) (Nat.lt_succ_self k)
        · intro ℓ hℓ
          rcases Finset.mem_insert.mp hℓ with rfl | hℓT
          · exact Nat.lt_succ_self k
          · exact Nat.lt_trans (hT ℓ hℓT) (Nat.lt_succ_self k)
    have hdisj : Disjoint prevFilter (prevFilter.image (insert ℓk)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact (Nat.lt_irrefl k) ((Finset.mem_filter.mp hS1).2 ℓk (Finset.mem_insert_self ℓk T))
    have hinj : Set.InjOn (insert ℓk) (prevFilter : Set (Finset (Fin M))) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : ℓk ∉ S₁ := fun hm ↦ (Nat.lt_irrefl k) ((Finset.mem_filter.mp hS₁).2 ℓk hm)
      have h2 : ℓk ∉ S₂ := fun hm ↦ (Nat.lt_irrefl k) ((Finset.mem_filter.mp hS₂).2 ℓk hm)
      rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2]
    rw [prefixProd_succ, ih hk_le, Matrix.add_mul, Matrix.mul_sum, Matrix.mul_sum]
    change _ = ∑ S ∈ currFilter, prefixProd (layerSubsetChoice W Δ S) (k + 1) hk
    rw [hcurr_split, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hnot : ℓk ∉ S := fun hm ↦ (Nat.lt_irrefl k) ((Finset.mem_filter.mp hS).2 ℓk hm)
      rw [prefixProd_succ]
      congr 1
      dsimp only [layerSubsetChoice]
      split_ifs with h
      · exact absurd h hnot
      · rfl
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [prefixProd_succ,
        prefixProd_layerSubsetChoice_insert_of_le W Δ S ℓk k hk_le le_rfl]
      simp [layerSubsetChoice, ℓk]

/-- Exact $2^M$ subset expansion of multi-layer perturbed network matrix:
`networkMatrix (fun ℓ ↦ W ℓ + Δ ℓ) = ∑ S ∈ powerset univ, networkMatrix (layerSubsetChoice W Δ S)`.
-/
theorem networkMatrix_add_eq_sum_powerset
    (W Δ : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    networkMatrix (fun ℓ ↦ W ℓ + Δ ℓ) =
      ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset,
        networkMatrix (layerSubsetChoice W Δ S) := by
  rw [networkMatrix_def, prefixProd_add_eq_sum_powerset W Δ M le_rfl]
  have hfilt : (Finset.univ : Finset (Fin M)).powerset.filter (fun S ↦ ∀ ℓ ∈ S, ℓ.val < M) =
      (Finset.univ : Finset (Fin M)).powerset := by
    ext S
    simp
  rw [hfilt]
  rfl

/-- Higher-order cross-layer interaction matrix (sum over subsets `S` of size `≥ 2`). -/
def multiLayerInteractionMatrix
    (W Δ : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ) :
    Matrix (Fin (dims M)) (Fin (dims 0)) ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin M)).powerset.filter (fun S ↦ 2 ≤ S.card),
    networkMatrix (layerSubsetChoice W Δ S)

private lemma layerSubsetChoice_singleton
    (W Δ : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (N : Fin M) :
    layerSubsetChoice W Δ {N} = Function.update W N (Δ N) := by
  ext ℓ i j
  by_cases h : ℓ = N
  · subst h
    simp [layerSubsetChoice]
  · simp [layerSubsetChoice, h]

/-- Full $M$-layer decomposition into base output, sum of single-layer linearisations, and
higher-order (`≥ 2` layers) interaction term (`multi_layer.tex` line 47). -/
theorem multiPerturbedEval_eq_baseEval_add_linear_add_interaction
    (W Δ : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) :
    multiPerturbedEval W Δ x =
      baseEval W x +
        (∑ ℓ : Fin M,
          (upperComp W ℓ).toEuclideanLin
            ((Δ ℓ).toEuclideanLin ((lowerComp W ℓ).toEuclideanLin x))) +
        (multiLayerInteractionMatrix W Δ).toEuclideanLin x := by
  have hpart : (Finset.univ : Finset (Fin M)).powerset =
      insert ∅ (((Finset.univ : Finset (Fin M)).image singleton) ∪
        ((Finset.univ : Finset (Fin M)).powerset.filter (fun S ↦ 2 ≤ S.card))) := by
    ext S
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, true_and, true_iff]
    rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | h2
    · left
      exact Finset.card_eq_zero.mp (by omega)
    · right; left
      obtain ⟨ℓ, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨ℓ, Finset.mem_univ ℓ, rfl⟩
    · right; right
      omega
  have hnot0 : (∅ : Finset (Fin M)) ∉ ((Finset.univ : Finset (Fin M)).image singleton) ∪
      ((Finset.univ : Finset (Fin M)).powerset.filter (fun S ↦ 2 ≤ S.card)) := by
    simp
  have hdisj : Disjoint ((Finset.univ : Finset (Fin M)).image singleton)
      ((Finset.univ : Finset (Fin M)).powerset.filter (fun S ↦ 2 ≤ S.card)) := by
    rw [Finset.disjoint_left]
    rintro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨ℓ, _, rfl⟩
    have h2 := (Finset.mem_filter.mp hS2).2
    simp at h2
  have hinj : Set.InjOn (singleton : Fin M → Finset (Fin M))
      (Finset.univ : Finset (Fin M)) := by
    intro a _ b _ h
    exact Finset.singleton_injective h
  have hnet : networkMatrix (fun ℓ ↦ W ℓ + Δ ℓ) =
      networkMatrix W +
        (∑ ℓ : Fin M, upperComp W ℓ * Δ ℓ * lowerComp W ℓ) +
        multiLayerInteractionMatrix W Δ := by
    rw [networkMatrix_add_eq_sum_powerset, hpart, Finset.sum_insert hnot0,
      Finset.sum_union hdisj, Finset.sum_image hinj]
    have h0 : networkMatrix (layerSubsetChoice W Δ ∅) = networkMatrix W := by
      have hfn : layerSubsetChoice W Δ ∅ = W := by
        funext ℓ
        simp [layerSubsetChoice]
      rw [hfn]
    have h1 : (∑ ℓ : Fin M, networkMatrix (layerSubsetChoice W Δ {ℓ})) =
        ∑ ℓ : Fin M, upperComp W ℓ * Δ ℓ * lowerComp W ℓ := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [layerSubsetChoice_singleton,
        networkMatrix_eq_upperComp_mul_weight_mul_lowerComp (Function.update W ℓ (Δ ℓ)) ℓ,
        upperComp_update, lowerComp_update, Function.update_self]
    rw [h0, h1, multiLayerInteractionMatrix]
    abel
  rw [multiPerturbedEval_def, baseEval_def, hnet, Matrix.toEuclideanLin, map_add, map_add,
    map_sum, LinearMap.add_apply, LinearMap.add_apply, LinearMap.sum_apply]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change (upperComp W ℓ * Δ ℓ * lowerComp W ℓ).toEuclideanLin x = _
  rw [mul_toEuclideanLin, mul_toEuclideanLin]

end MultiLayerExpansion

section NonConvexity

/-- Joint two-layer squared-output loss `f(d₁, d₂) = ((W₂ + d₂ δ₂)(W₁ + d₁ δ₁) x - y)²` for scalar
weights `W₁, W₂, δ₁, δ₂, x, y : ℝ`. -/
def twoLayerScalarLoss (W₁ W₂ δ₁ δ₂ x y : ℝ) (d : ℝ × ℝ) : ℝ :=
  ((W₂ + d.2 * δ₂) * (W₁ + d.1 * δ₁) * x - y) ^ 2

/-- **Non-convexity of multi-layer merging (`multi_layer.tex` line 43)**:
for `W₁ = 1, W₂ = 1, δ₁ = 1, δ₂ = 1, x = 1, y = 2`, the joint two-layer squared-output objective
is NOT convex even on the compact box `[0, 1] × [0, 1]` (and hence not convex on `ℝ × ℝ`):
`(1, 0)` and `(0, 1)` achieve loss `0`, whereas their midpoint `(1/2, 1/2)` has loss `1/16 > 0`. -/
theorem not_convexOn_twoLayerJointLoss_box :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (twoLayerScalarLoss 1 1 1 1 1 2) := by
  intro hconv
  have hu : ((1 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by norm_num
  have hv : ((0 : ℝ), (1 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by norm_num
  have hineq := hconv.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  norm_num [twoLayerScalarLoss] at hineq

end NonConvexity

section SequentialAndHybridMerging

variable {K M n : ℕ} {dims : ℕ → ℕ}

/-- Single sequential layer-wise merging step at layer `N`: given current multi-layer weights `W`,
choose a box-constrained optimal diagonal mask `d*_N` minimizing the exact layer-`N` single-layer QP
with recomputed upstream/downstream maps `lowerComp W N` and `upperComp W N`, and update `W N`. -/
noncomputable def sequentialLayerStep
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (δ : ∀ ℓ : Fin M, Fin K → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M)))
    (N : Fin M) :
    ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ :=
  let A : Fin n → Matrix (Fin (dims M)) (Fin K × Fin (dims (N.val + 1))) ℝ :=
    fun j ↦ diagSampleMatrix (upperComp W N) (lowerComp W N) (δ N) (x j)
  let b : Fin n → EuclideanSpace ℝ (Fin (dims M)) := fun j ↦ baseEval W (x j) - y j
  let dStar := (exists_isMinOn_diagLoss_box A b).choose
  Function.update W N (W N + diagMaskResidual (δ N) dStar)

/-- Each sequential layer step solves an exact single-layer convex QP with recomputed maps and
never increases calibration loss (`multi_layer.tex` line 46). -/
theorem sequentialLayerStep_loss_le
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (δ : ∀ ℓ : Fin M, Fin K → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M)))
    (N : Fin M) :
    multiLayerLoss (sequentialLayerStep W δ x y N) x y ≤ multiLayerLoss W x y := by
  let A : Fin n → Matrix (Fin (dims M)) (Fin K × Fin (dims (N.val + 1))) ℝ :=
    fun j ↦ diagSampleMatrix (upperComp W N) (lowerComp W N) (δ N) (x j)
  let b : Fin n → EuclideanSpace ℝ (Fin (dims M)) := fun j ↦ baseEval W (x j) - y j
  have hspec := (exists_isMinOn_diagLoss_box A b).choose_spec
  have hmin : diagLoss A b (exists_isMinOn_diagLoss_box A b).choose ≤ diagLoss A b 0 :=
    hspec.2 (zero_mem_boxConstraintSet _)
  have hlhs : multiLayerLoss (sequentialLayerStep W δ x y N) x y =
      diagLoss A b (exists_isMinOn_diagLoss_box A b).choose :=
    multiLayerLoss_update_eq_diagLoss W N (δ N) _ x y
  have hrhs : multiLayerLoss W x y = diagLoss A b 0 := by
    have h0 := multiLayerLoss_update_eq_diagLoss W N (δ N) 0 x y
    simpa [diagMaskResidual_zero] using h0
  rw [hlhs, hrhs]
  exact hmin

/-- Inductive sequential layer-wise merging over layers `0, 1, ..., k - 1` (`k ≤ M`). -/
noncomputable def sequentialMergePrefix
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (δ : ∀ ℓ : Fin M, Fin K → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M))) :
    (k : ℕ) → k ≤ M → ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ
  | 0, _ => W
  | k + 1, hk =>
    sequentialLayerStep (sequentialMergePrefix W δ x y k (Nat.le_of_lt hk)) δ x y ⟨k, hk⟩

/-- Full sequential layer-wise merge across all `M` layers. -/
noncomputable def sequentialMerge
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (δ : ∀ ℓ : Fin M, Fin K → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M))) :
    ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ :=
  sequentialMergePrefix W δ x y M le_rfl

/-- Calibration loss is monotonically non-increasing along sequential layer-wise merging, and in
particular `multiLayerLoss (sequentialMerge W δ x y) x y ≤ multiLayerLoss W x y`. -/
theorem sequentialMergePrefix_loss_le
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (δ : ∀ ℓ : Fin M, Fin K → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M)))
    (k : ℕ) (hk : k ≤ M) :
    multiLayerLoss (sequentialMergePrefix W δ x y k hk) x y ≤ multiLayerLoss W x y := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (sequentialLayerStep_loss_le _ δ x y ⟨k, hk⟩).trans (ih (Nat.le_of_lt hk))

/-- Full `M`-layer sequential merging never increases calibration loss relative to `W`. -/
theorem sequentialMerge_loss_le
    (W : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (δ : ∀ ℓ : Fin M, Fin K → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M))) :
    multiLayerLoss (sequentialMerge W δ x y) x y ≤ multiLayerLoss W x y :=
  sequentialMergePrefix_loss_le W δ x y M le_rfl

/-- Greedy suboptimality of sequential layer-wise merging (`multi_layer.tex` line 47):
in a 2-layer network (`W₁ = 1, W₂ = 0, δ₁ = 1, δ₂ = 1, x = 1, y = 2`), optimizing layer 0 first
while layer 1 has `W₂ = 0` gives gradient `0` and leaves `d₁* = 0`, after which layer 1 chooses
`d₂* = 1` for loss `(1 * 1 - 2)² = 1`, whereas joint choice `(d₁, d₂) = (1, 1)` achieves loss
`(1 * 2 - 2)² = 0`. -/
theorem sequentialMerge_strictly_suboptimal_vs_joint :
    ∃ (dSeq dJoint : ℝ × ℝ),
      dSeq.1 ∈ Set.Icc (0 : ℝ) 1 ∧ dSeq.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      dJoint.1 ∈ Set.Icc (0 : ℝ) 1 ∧ dJoint.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMinOn (fun d₁ : ℝ ↦ twoLayerScalarLoss 1 0 1 1 1 2 (d₁, 0)) (Set.Icc 0 1) dSeq.1 ∧
      IsMinOn (fun d₂ : ℝ ↦ twoLayerScalarLoss 1 0 1 1 1 2 (dSeq.1, d₂))
        (Set.Icc 0 1) dSeq.2 ∧
      twoLayerScalarLoss 1 0 1 1 1 2 dJoint < twoLayerScalarLoss 1 0 1 1 1 2 dSeq := by
  refine ⟨(0, 1), (1, 1), ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩,
    ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, ?_, ?_, ?_⟩
  · intro d₁ _
    norm_num [twoLayerScalarLoss]
  · intro d₂ hd₂
    have hle : d₂ ≤ 1 := hd₂.2
    have hsq : (1 : ℝ) ≤ (2 - d₂) ^ 2 := by nlinarith
    calc twoLayerScalarLoss 1 0 1 1 1 2 (0, 1)
        = 1 := by norm_num [twoLayerScalarLoss]
      _ ≤ (2 - d₂) ^ 2 := hsq
      _ = twoLayerScalarLoss 1 0 1 1 1 2 (0, d₂) := by
          simp only [twoLayerScalarLoss]
          ring
  · norm_num [twoLayerScalarLoss]

/-- Hybrid merging with QP refinement (`multi_layer.tex` lines 49–51):
given an initial multi-layer merged network `W_init` (such as Model Soup or Task Arithmetic across
all layers), refining a list `layers : List (Fin M)` of selected layers sequentially via the
single-layer QP yields calibration loss no greater than `W_init`. -/
noncomputable def hybridRefineLayers
    (W_init : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (δ : ∀ ℓ : Fin M, Fin K → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M)))
    (layers : List (Fin M)) :
    ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ :=
  layers.foldl (fun W ℓ ↦ sequentialLayerStep W δ x y ℓ) W_init

/-- Refining selected layers sequentially via `hybridRefineLayers` yields calibration loss no
greater than the initial multi-layer merged network `W_init`. -/
theorem hybridRefineLayers_loss_le
    (W_init : ∀ ℓ : Fin M, Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (δ : ∀ ℓ : Fin M, Fin K → Matrix (Fin (dims (ℓ.val + 1))) (Fin (dims ℓ.val)) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : Fin n → EuclideanSpace ℝ (Fin (dims M)))
    (layers : List (Fin M)) :
    multiLayerLoss (hybridRefineLayers W_init δ x y layers) x y ≤ multiLayerLoss W_init x y := by
  induction layers generalizing W_init with
  | nil => exact le_rfl
  | cons ℓ rest ih =>
    rw [hybridRefineLayers, List.foldl_cons]
    exact (ih (sequentialLayerStep W_init δ x y ℓ)).trans
      (sequentialLayerStep_loss_le W_init δ x y ℓ)

end SequentialAndHybridMerging

end Papers.arxiv_2605_29101.ModelMerging
