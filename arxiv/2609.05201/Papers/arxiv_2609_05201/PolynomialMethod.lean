module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Escudero Gutiérrez, Miquel
   Saucedo, Carlos Palazuelos, "Optimal inequalities for completely bounded polynomials and the
   limitations of quantum query algorithms", arXiv:2609.05201 (v1),
   https://arxiv.org/abs/2609.05201. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05201.Defs

/-!
# Completely Bounded Refinements of the Polynomial Method and Linear CB Duality

Tensor-amplification operator-chain bounds and completely bounded multilinear representations for
standard, block-disjoint, bounded-adaptivity, and non-adaptive quantum query algorithms, together
with the block-multilinear restriction inequality and exact $\ell_\infty = \mathrm{cb} = \ell_1$
duality for linear forms, formalizing Section 2.1 and Fact 5.1 of `arXiv:2609.05201v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_05201.diagProjLinear`, `Papers.arxiv_2609_05201.opChainVec`,
  `Papers.arxiv_2609_05201.opChainForm`,
  `Papers.arxiv_2609_05201.multilinearCBNorm_opChainForm_le_one`: general operator-chain
  $k$-linear form $\langle u_0, B_0 D_0(y_0) B_1 \cdots D_{k-1}(y_{k-1}) B_k v_0 \rangle$ and its
  completely bounded norm bound $\|T\|_{\mathrm{cb}} \le 1$ via Hilbert-space tensor amplification.
- `Papers.arxiv_2609_05201.StandardQQA.acceptProb_eq_opChainForm`,
  `Papers.arxiv_2609_05201.StandardQQA.exists_cb_multilinear`: completely bounded $2t$-linear
  representation of standard quantum query acceptance probabilities.
- `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_cb_multilinear`,
  `Papers.arxiv_2609_05201.isBlockMultilinear_of_multilinear_oracleVec`,
  `Papers.arxiv_2609_05201.blockCBNorm_le_multilinearCBNorm_of_oracleVec`,
  `Papers.arxiv_2609_05201.BlockDisjointQQA.isBlockMultilinear_amplitude`,
  `Papers.arxiv_2609_05201.BlockDisjointQQA.blockCBNorm_amplitude_le_one`: completely bounded
  $t$-linear and block-multilinear representations for disjoint-block query amplitudes.
- `Papers.arxiv_2609_05201.symmRoundQueries`,
  `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.acceptProb_eq_opChainForm`,
  `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.exists_cb_multilinear`: completely bounded
  $2r$-linear representation for quantum query algorithms with bounded adaptivity.
- `Papers.arxiv_2609_05201.NonAdaptiveQQA.exists_cb_linear`: completely bounded linear
  representation of non-adaptive quantum query amplitudes.
- `Papers.arxiv_2609_05201.multilinearCBNorm_fin_one_eq_sum_abs`,
  `Papers.arxiv_2609_05201.csSup_abs_boolSign_eq_multilinearCBNorm`,
  `Papers.arxiv_2609_05201.csSup_abs_boolSign_eq_sum_abs`: exact equality of Boolean
  $\ell_\infty$, completely bounded, and coefficient $\ell_1$ norms for linear forms.

## Source correspondence

- `paper.tex` (`arXiv:2609.05201v1`):
  - Theorem 2.1 (and Equation (12) in Section 2.1.1):
    `Papers.arxiv_2609_05201.StandardQQA.acceptProb_eq_opChainForm`,
    `Papers.arxiv_2609_05201.StandardQQA.exists_cb_multilinear`.
  - Proposition 2.2 (Section 2.1.2):
    `Papers.arxiv_2609_05201.BlockDisjointQQA.exists_cb_multilinear`,
    `Papers.arxiv_2609_05201.BlockDisjointQQA.isBlockMultilinear_amplitude`,
    `Papers.arxiv_2609_05201.BlockDisjointQQA.blockCBNorm_amplitude_le_one`.
  - Proposition 2.3 (and Equation (13) in Section 2.1.3):
    `Papers.arxiv_2609_05201.symmRoundQueries`,
    `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.acceptProb_eq_opChainForm`,
    `Papers.arxiv_2609_05201.BoundedAdaptivityQQA.exists_cb_multilinear`.
  - Proposition 2.4 and Remark 2.5 (Section 2.1.4):
    `Papers.arxiv_2609_05201.NonAdaptiveQQA.exists_cb_linear`,
    `Papers.arxiv_2609_05201.csSup_abs_boolSign_eq_multilinearCBNorm`.
  - Fact 5.1 (Section 5):
    `Papers.arxiv_2609_05201.multilinearCBNorm_fin_one_eq_sum_abs`,
    `Papers.arxiv_2609_05201.csSup_abs_boolSign_eq_sum_abs`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_05201

open scoped BigOperators

/-! ### Section 1: General Operator-Chain Multilinear Form and Tensor-Amplification CB Bound -/

section OperatorChainCB

/-- Linear map assigning to $y : \beta \to \mathbb{R}$ the diagonal operator on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\alpha$ acting at coordinate $a \in \alpha$ by $y(p(a))$. -/
def diagProjLinear {α β : Type*} [Fintype α] (p : α → β) :
    (β → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α) where
  toFun y := LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun a : α ↦ y (p a) * ψ a)
      map_add' := fun ψ₁ ψ₂ ↦ by ext a; simp [mul_add]
      map_smul' := fun c ψ ↦ by ext a; simp [mul_left_comm] }
  map_add' y₁ y₂ := by ext ψ a; simp [add_mul]
  map_smul' c y := by ext ψ a; simp [mul_assoc]

@[simp, grind =] lemma diagProjLinear_apply {α β : Type*} [Fintype α] (p : α → β) (y : β → ℝ)
    (ψ : EuclideanSpace ℝ α) (a : α) :
    diagProjLinear p y ψ a = y (p a) * ψ a := by rfl

lemma diagProjLinear_fst_eq_diagTensorId {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) :
    diagProjLinear (Prod.fst : ι × κ → ι) w = diagTensorId w := by
  ext ψ q; simp

/-- Vector-valued $k$-linear map $y \mapsto B_0 D_0(y_0) B_1 \cdots D_{k-1}(y_{k-1}) B_k v_0$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,\alpha$. -/
def opChainVec {α : Type*} [Fintype α] :
    ∀ {k : ℕ} {ι : Fin k → Type*},
      (∀ r : Fin k, α → ι r) →
      (Fin (k + 1) → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)) →
      EuclideanSpace ℝ α →
      MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) (EuclideanSpace ℝ α)
  | 0, _, _, B, v₀ =>
    MultilinearMap.mk' (fun _ ↦ B 0 v₀) (fun _ i ↦ Fin.elim0 i) (fun _ i ↦ Fin.elim0 i)
  | k + 1, _, proj, B, v₀ =>
    let Mtail := opChainVec (Fin.tail proj) (Fin.tail B) v₀
    MultilinearMap.mk'
      (fun y ↦ B 0 (diagProjLinear (proj 0) (y 0) (Mtail (Fin.tail y))))
      (fun m i x z ↦ by
        cases i using Fin.cases with
        | zero =>
          have ht : ∀ w, Fin.tail (Function.update m 0 w) = Fin.tail m := fun _ ↦ by
            funext r; simp [Fin.tail]
          simp only [Function.update_self, ht, map_add, add_apply]
        | succ r =>
          have h0 : ∀ w, Function.update m r.succ w 0 = m 0 := fun _ ↦
            Function.update_of_ne (Fin.succ_ne_zero r).symm _ _
          have ht : ∀ w, Fin.tail (Function.update m r.succ w) =
              Function.update (Fin.tail m) r w := fun _ ↦ by
            funext s
            by_cases hs : s = r
            · subst hs; simp [Fin.tail]
            · simp [Fin.tail, hs, (Fin.succ_injective _).ne hs]
          simp only [h0, ht, Mtail.map_update_add, map_add])
      (fun m i c x ↦ by
        cases i using Fin.cases with
        | zero =>
          have ht : ∀ w, Fin.tail (Function.update m 0 w) = Fin.tail m := fun _ ↦ by
            funext r; simp [Fin.tail]
          simp only [Function.update_self, ht, map_smul, smul_apply, RingHom.id_apply]
        | succ r =>
          have h0 : ∀ w, Function.update m r.succ w 0 = m 0 := fun _ ↦
            Function.update_of_ne (Fin.succ_ne_zero r).symm _ _
          have ht : ∀ w, Fin.tail (Function.update m r.succ w) =
              Function.update (Fin.tail m) r w := fun _ ↦ by
            funext s
            by_cases hs : s = r
            · subst hs; simp [Fin.tail]
            · simp [Fin.tail, hs, (Fin.succ_injective _).ne hs]
          simp only [h0, ht, Mtail.map_update_smul, map_smul])

@[simp, grind =] lemma opChainVec_zero {α : Type*} [Fintype α] {ι : Fin 0 → Type*}
    (proj : ∀ r : Fin 0, α → ι r)
    (B : Fin 1 → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α))
    (v₀ : EuclideanSpace ℝ α) (y : ∀ r : Fin 0, ι r → ℝ) :
    opChainVec proj B v₀ y = B 0 v₀ := by rfl

@[simp, grind =] lemma opChainVec_succ {α : Type*} [Fintype α] {k : ℕ} {ι : Fin (k + 1) → Type*}
    (proj : ∀ r : Fin (k + 1), α → ι r)
    (B : Fin (k + 2) → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α))
    (v₀ : EuclideanSpace ℝ α) (y : ∀ r : Fin (k + 1), ι r → ℝ) :
    opChainVec proj B v₀ y =
      B 0 (diagProjLinear (proj 0) (y 0)
        (opChainVec (Fin.tail proj) (Fin.tail B) v₀ (Fin.tail y))) := by rfl

lemma opChainVec_eq_clmFinProd {α : Type*} [Fintype α] :
    ∀ {k : ℕ} {ι : Fin k → Type*} (proj : ∀ r : Fin k, α → ι r)
      (B : Fin (k + 1) → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α))
      (v₀ : EuclideanSpace ℝ α) (y : ∀ r : Fin k, ι r → ℝ),
      opChainVec proj B v₀ y =
        clmFinProd (fun r : Fin k ↦ (B r.castSucc).comp (diagProjLinear (proj r) (y r)))
          (B (Fin.last k) v₀)
  | 0, _, _, B, v₀, _ => by simp
  | k + 1, _, proj, B, v₀, y => by
    rw [opChainVec_succ, opChainVec_eq_clmFinProd (Fin.tail proj) (Fin.tail B) v₀ (Fin.tail y),
      clmFinProd_succ]
    rfl

/-- Scalar-valued $k$-linear form $T(y) := \langle u_0, B_0 D_0(y_0) B_1 \cdots D_{k-1}(y_{k-1})
B_k v_0 \rangle$ induced by an alternating chain of contractions and diagonal projections. -/
def opChainForm {α : Type*} [Fintype α] {k : ℕ} {ι : Fin k → Type*}
    (u₀ : EuclideanSpace ℝ α) (proj : ∀ r : Fin k, α → ι r)
    (B : Fin (k + 1) → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α))
    (v₀ : EuclideanSpace ℝ α) :
    MultilinearMap (RingHom.id ℝ) (fun r : Fin k ↦ ι r → ℝ) ℝ :=
  LinearMap.compMultilinearMap
    { toFun := fun w ↦ inner ℝ u₀ w
      map_add' := inner_add_right u₀
      map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
    (opChainVec proj B v₀)

lemma opChainForm_def {α : Type*} [Fintype α] {k : ℕ} {ι : Fin k → Type*}
    (u₀ : EuclideanSpace ℝ α) (proj : ∀ r : Fin k, α → ι r)
    (B : Fin (k + 1) → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α))
    (v₀ : EuclideanSpace ℝ α) :
    opChainForm u₀ proj B v₀ =
      LinearMap.compMultilinearMap
        { toFun := fun w ↦ inner ℝ u₀ w
          map_add' := inner_add_right u₀
          map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
        (opChainVec proj B v₀) := by rfl

@[simp, grind =] lemma opChainForm_apply {α : Type*} [Fintype α] {k : ℕ} {ι : Fin k → Type*}
    (u₀ : EuclideanSpace ℝ α) (proj : ∀ r : Fin k, α → ι r)
    (B : Fin (k + 1) → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α))
    (v₀ : EuclideanSpace ℝ α) (y : ∀ r : Fin k, ι r → ℝ) :
    opChainForm u₀ proj B v₀ y = inner ℝ u₀ (opChainVec proj B v₀ y) := by rfl

private def pureTensor {α : Type*} {m : ℕ} (u : EuclideanSpace ℝ α)
    (ξ : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (α × Fin m) :=
  WithLp.toLp 2 fun p : α × Fin m ↦ u p.1 * ξ p.2

private lemma pureTensor_apply {α : Type*} {m : ℕ} (u : EuclideanSpace ℝ α)
    (ξ : EuclideanSpace ℝ (Fin m)) (p : α × Fin m) :
    pureTensor u ξ p = u p.1 * ξ p.2 := rfl

private lemma norm_pureTensor {α : Type*} [Fintype α] {m : ℕ} (u : EuclideanSpace ℝ α)
    (ξ : EuclideanSpace ℝ (Fin m)) : ‖pureTensor u ξ‖ = ‖u‖ * ‖ξ‖ := by
  have hsq : ‖pureTensor u ξ‖ ^ 2 = (‖u‖ * ‖ξ‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      simp [pureTensor_apply, mul_pow]
  have hnn : 0 ≤ ‖u‖ * ‖ξ‖ := mul_nonneg (norm_nonneg u) (norm_nonneg ξ)
  nlinarith [norm_nonneg (pureTensor u ξ), hnn, hsq]

private lemma inner_pureTensor {α : Type*} [Fintype α] {m : ℕ} (u₁ u₂ : EuclideanSpace ℝ α)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (pureTensor u₁ ξ₁) (pureTensor u₂ ξ₂) = inner ℝ u₁ u₂ * inner ℝ ξ₁ ξ₂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [pureTensor_apply, RCLike.inner_apply, conj_trivial]
  ring

private def liftLeftCLM {α : Type*} [Fintype α] (m : ℕ)
    (A : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α) :
    EuclideanSpace ℝ (α × Fin m) →L[ℝ] EuclideanSpace ℝ (α × Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦
        WithLp.toLp 2 fun p : α × Fin m ↦ A (WithLp.toLp 2 fun a' ↦ z (a', p.2)) p.1
      map_add' := fun z₁ z₂ ↦ by
        ext ⟨a, b⟩
        have h : (WithLp.toLp 2 fun a' : α ↦ (z₁ + z₂) (a', b)) =
            (WithLp.toLp 2 fun a' ↦ z₁ (a', b)) + (WithLp.toLp 2 fun a' ↦ z₂ (a', b)) := rfl
        change A (WithLp.toLp 2 fun a' : α ↦ (z₁ + z₂) (a', b)) a =
          A (WithLp.toLp 2 fun a' ↦ z₁ (a', b)) a + A (WithLp.toLp 2 fun a' ↦ z₂ (a', b)) a
        rw [h, map_add]; rfl
      map_smul' := fun c z ↦ by
        ext ⟨a, b⟩
        have h : (WithLp.toLp 2 fun a' : α ↦ (c • z) (a', b)) =
            c • (WithLp.toLp 2 fun a' ↦ z (a', b)) := rfl
        change A (WithLp.toLp 2 fun a' : α ↦ (c • z) (a', b)) a =
          c * A (WithLp.toLp 2 fun a' ↦ z (a', b)) a
        rw [h, map_smul]; rfl }

private lemma norm_liftLeftCLM_le {α : Type*} [Fintype α] (m : ℕ)
    (A : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α) :
    ‖liftLeftCLM m A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_
  have hsq : ‖liftLeftCLM m A z‖ ^ 2 ≤ (‖A‖ * ‖z‖) ^ 2 := by
    have hl : ‖liftLeftCLM m A z‖ ^ 2 = ∑ b : Fin m, ∑ a : α, (liftLeftCLM m A z (a, b)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    have hr : (‖A‖ * ‖z‖) ^ 2 = ∑ b : Fin m, ‖A‖ ^ 2 * ∑ a : α, z (a, b) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.mul_sum]
    rw [hl, hr]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    let slice : EuclideanSpace ℝ α := WithLp.toLp 2 fun a' ↦ z (a', b)
    have hlhs : (∑ a : α, (liftLeftCLM m A z (a, b)) ^ 2) = ‖A slice‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have hrhs : (∑ a : α, z (a, b) ^ 2) = ‖slice‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [hlhs, hrhs, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm slice) 2
  nlinarith [norm_nonneg (liftLeftCLM m A z), mul_nonneg (norm_nonneg A) (norm_nonneg z), hsq]

private lemma liftLeftCLM_pureTensor {α : Type*} [Fintype α] {m : ℕ}
    (A : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α) (u : EuclideanSpace ℝ α)
    (ξ : EuclideanSpace ℝ (Fin m)) :
    liftLeftCLM m A (pureTensor u ξ) = pureTensor (A u) ξ := by
  ext ⟨a, b⟩
  have hslice : (WithLp.toLp 2 fun a' : α ↦ pureTensor u ξ (a', b)) = (ξ b) • u := by
    ext a'; simp [pureTensor_apply, mul_comm]
  change A (WithLp.toLp 2 fun a' : α ↦ pureTensor u ξ (a', b)) a = A u a * ξ b
  rw [hslice, map_smul]; simp [mul_comm]

private def blockDiagCLM {α β : Type*} [Fintype α] {m : ℕ} (p : α → β)
    (Y : β → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) :
    EuclideanSpace ℝ (α × Fin m) →L[ℝ] EuclideanSpace ℝ (α × Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦
        WithLp.toLp 2 fun q : α × Fin m ↦ Y (p q.1) (WithLp.toLp 2 fun b' ↦ z (q.1, b')) q.2
      map_add' := fun z₁ z₂ ↦ by
        ext ⟨a, b⟩
        have h : (WithLp.toLp 2 fun b' : Fin m ↦ (z₁ + z₂) (a, b')) =
            (WithLp.toLp 2 fun b' ↦ z₁ (a, b')) + (WithLp.toLp 2 fun b' ↦ z₂ (a, b')) := rfl
        change Y (p a) (WithLp.toLp 2 fun b' : Fin m ↦ (z₁ + z₂) (a, b')) b =
          Y (p a) (WithLp.toLp 2 fun b' ↦ z₁ (a, b')) b +
            Y (p a) (WithLp.toLp 2 fun b' ↦ z₂ (a, b')) b
        rw [h, map_add]; rfl
      map_smul' := fun c z ↦ by
        ext ⟨a, b⟩
        have h : (WithLp.toLp 2 fun b' : Fin m ↦ (c • z) (a, b')) =
            c • (WithLp.toLp 2 fun b' ↦ z (a, b')) := rfl
        change Y (p a) (WithLp.toLp 2 fun b' : Fin m ↦ (c • z) (a, b')) b =
          c * Y (p a) (WithLp.toLp 2 fun b' ↦ z (a, b')) b
        rw [h, map_smul]; rfl }

private lemma norm_blockDiagCLM_le_one {α β : Type*} [Fintype α] {m : ℕ} (p : α → β)
    {Y : β → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))}
    (hY : ∀ j, ‖Y j‖ ≤ 1) : ‖blockDiagCLM p Y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  have hsq : ‖blockDiagCLM p Y z‖ ^ 2 ≤ (1 * ‖z‖) ^ 2 := by
    rw [one_mul, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    let row : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun b' ↦ z (a, b')
    have hlhs : (∑ b : Fin m, (blockDiagCLM p Y z (a, b)) ^ 2) = ‖Y (p a) row‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have hrhs : (∑ b : Fin m, z (a, b) ^ 2) = ‖row‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    rw [hlhs, hrhs]
    have h1 : ‖Y (p a) row‖ ≤ ‖row‖ :=
      ((Y (p a)).le_opNorm row).trans (by nlinarith [hY (p a), norm_nonneg row])
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [norm_nonneg (blockDiagCLM p Y z), norm_nonneg z, hsq]

private lemma blockDiagCLM_pureTensor {α β : Type*} [Fintype α] [Fintype β] {m : ℕ} (p : α → β)
    (Y : β → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (w : EuclideanSpace ℝ α) (ξ : EuclideanSpace ℝ (Fin m)) :
    blockDiagCLM p Y (pureTensor w ξ) =
      ∑ j : β, pureTensor
        (diagProjLinear p (by classical exact Pi.single (M := fun _ : β ↦ ℝ) j 1) w) (Y j ξ) := by
  classical
  ext ⟨a, b⟩
  have hrow : (WithLp.toLp 2 fun b' : Fin m ↦ pureTensor w ξ (a, b')) = (w a) • ξ := by
    ext b'; simp [pureTensor_apply]
  change Y (p a) (WithLp.toLp 2 fun b' : Fin m ↦ pureTensor w ξ (a, b')) b =
    (∑ j : β, pureTensor
      (diagProjLinear p (Pi.single (M := fun _ : β ↦ ℝ) j 1) w) (Y j ξ)) (a, b)
  rw [hrow, map_smul, PiLp.smul_apply, smul_eq_mul]
  have hsum : (∑ j : β, pureTensor
      (diagProjLinear p (Pi.single (M := fun _ : β ↦ ℝ) j 1) w) (Y j ξ)) (a, b) =
      ∑ j : β, ((Pi.single (M := fun _ : β ↦ ℝ) j 1) (p a) * w a) * (Y j ξ b) := by
    simp [pureTensor_apply]
  rw [hsum, Finset.sum_eq_single (p a)]
  · simp
  · intro j _ hne; simp [Pi.single_eq_of_ne' hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def liftedChain {α : Type*} [Fintype α] {m : ℕ} :
    ∀ {k : ℕ} {ι : Fin k → Type*},
      (∀ r : Fin k, α → ι r) →
      (Fin (k + 1) → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)) →
      (∀ r : Fin k, ι r → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) →
      (EuclideanSpace ℝ (α × Fin m) →L[ℝ] EuclideanSpace ℝ (α × Fin m))
  | 0, _, _, B, _ => liftLeftCLM m (B 0)
  | _ + 1, _, proj, B, X =>
    (liftLeftCLM m (B 0)).comp
      ((blockDiagCLM (proj 0) (X 0)).comp
        (liftedChain (Fin.tail proj) (Fin.tail B) (Fin.tail X)))

private lemma norm_liftedChain_le_one {α : Type*} [Fintype α] {m : ℕ} :
    ∀ {k : ℕ} {ι : Fin k → Type*} (proj : ∀ r : Fin k, α → ι r)
      {B : Fin (k + 1) → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)}
      {X : ∀ r : Fin k, ι r → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))},
      (∀ s, ‖B s‖ ≤ 1) → (∀ r j, ‖X r j‖ ≤ 1) → ‖liftedChain proj B X‖ ≤ 1
  | 0, _, _, B, _, hB, _ => (norm_liftLeftCLM_le m (B 0)).trans (hB 0)
  | _ + 1, _, proj, B, X, hB, hX => by
    unfold liftedChain
    have h1 : ‖liftLeftCLM m (B 0)‖ ≤ 1 := (norm_liftLeftCLM_le m (B 0)).trans (hB 0)
    have h2 : ‖blockDiagCLM (proj 0) (X 0)‖ ≤ 1 := norm_blockDiagCLM_le_one (proj 0) (hX 0)
    have h3 : ‖liftedChain (Fin.tail proj) (Fin.tail B) (Fin.tail X)‖ ≤ 1 :=
      norm_liftedChain_le_one (Fin.tail proj) (fun s ↦ hB s.succ) (fun r j ↦ hX r.succ j)
    have h23 : ‖(blockDiagCLM (proj 0) (X 0)).comp
        (liftedChain (Fin.tail proj) (Fin.tail B) (Fin.tail X))‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [h2, h3, norm_nonneg (blockDiagCLM (proj 0) (X 0)),
          norm_nonneg (liftedChain (Fin.tail proj) (Fin.tail B) (Fin.tail X))])
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [h1, h23, norm_nonneg (liftLeftCLM m (B 0)),
        norm_nonneg ((blockDiagCLM (proj 0) (X 0)).comp
          (liftedChain (Fin.tail proj) (Fin.tail B) (Fin.tail X)))])

private lemma liftedChain_pureTensor {α : Type*} [Fintype α] {m : ℕ} :
    ∀ {k : ℕ} {ι : Fin k → Type*} [∀ r, Fintype (ι r)] (proj : ∀ r : Fin k, α → ι r)
      (B : Fin (k + 1) → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α))
      (X : ∀ r : Fin k, ι r → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
      (v₀ : EuclideanSpace ℝ α) (η : EuclideanSpace ℝ (Fin m)),
      liftedChain proj B X (pureTensor v₀ η) =
        ∑ i : (∀ r : Fin k, ι r),
          pureTensor (opChainVec proj B v₀ (fun r ↦ by classical exact Pi.single (i r) 1))
            (clmFinProd (fun r ↦ X r (i r)) η)
  | 0, ι, _, proj, B, X, v₀, η => by
    unfold liftedChain
    rw [liftLeftCLM_pureTensor, Fintype.sum_unique]
    simp
  | k + 1, ι, _, proj, B, X, v₀, η => by
    classical
    unfold liftedChain
    simp only [ContinuousLinearMap.comp_apply,
      liftedChain_pureTensor (Fin.tail proj) (Fin.tail B) (Fin.tail X) v₀ η, map_sum,
      blockDiagCLM_pureTensor, liftLeftCLM_pureTensor]
    rw [Finset.sum_comm]
    refine ((Fintype.sum_prod_type fun p : ι 0 × (∀ r : Fin k, ι r.succ) ↦
      pureTensor
        (B 0 (diagProjLinear (proj 0) (Pi.single p.1 1)
          (opChainVec (Fin.tail proj) (Fin.tail B) v₀ fun r ↦ Pi.single (p.2 r) 1)))
        (X 0 p.1 (clmFinProd (fun r ↦ Fin.tail X r (p.2 r)) η))).symm).trans ?_
    let e : (ι 0 × (∀ r : Fin k, ι r.succ)) ≃ (∀ r : Fin (k + 1), ι r) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun ⟨i₀, itail⟩ ↦
          Prod.ext (Fin.cons_zero i₀ itail) (funext fun r ↦ Fin.cons_succ i₀ itail r)
        right_inv := fun f ↦ by funext r; cases r using Fin.cases <;> rfl }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨i₀, itail⟩
    dsimp only
    let i : ∀ r : Fin (k + 1), ι r := Fin.cons i₀ itail
    have hi0 : i 0 = i₀ := Fin.cons_zero i₀ itail
    have hitail : ∀ r : Fin k, i r.succ = itail r := fun r ↦ Fin.cons_succ i₀ itail r
    have harg0 : (by classical exact Pi.single (M := fun _ : ι 0 ↦ ℝ) (i 0) 1) =
        (by classical exact Pi.single (M := fun _ : ι 0 ↦ ℝ) i₀ 1) := by
      funext j; simp [hi0, Pi.single_apply]
    have harg_tail : (Fin.tail fun r : Fin (k + 1) ↦
        (by classical exact Pi.single (M := fun _ : ι r ↦ ℝ) (i r) 1)) =
        (fun r : Fin k ↦
          (by classical exact Pi.single (M := fun _ : ι r.succ ↦ ℝ) (itail r) 1)) := by
      funext r j; simp [Fin.tail, hitail r, Pi.single_apply]
    have hclm : clmFinProd (fun r : Fin (k + 1) ↦ X r (i r)) η =
        X 0 i₀ (clmFinProd (fun r : Fin k ↦ X r.succ (itail r)) η) := by
      rw [clmFinProd_succ]
      have hxt : (Fin.tail fun r : Fin (k + 1) ↦ X r (i r)) =
          fun r : Fin k ↦ X r.succ (itail r) := by
        funext r; simp [Fin.tail, hitail r]
      simp [hi0, hxt]
    change _ = pureTensor
      (opChainVec proj B v₀ (fun r ↦ by classical exact Pi.single (M := fun _ ↦ ℝ) (i r) 1))
      (clmFinProd (fun r ↦ X r (i r)) η)
    rw [opChainVec_succ, harg0, harg_tail, hclm]
    rfl

/-- Tensor-amplification bound: for sub-unit vectors $u_0, v_0$ and contractions $B_0, \dots, B_k$
on $\mathrm{EuclideanSpace}\,\mathbb{R}\,\alpha$, the operator-chain $k$-linear form
$T(y) = \langle u_0, B_0 D_0(y_0) \cdots D_{k-1}(y_{k-1}) B_k v_0 \rangle$ satisfies
$\|T\|_{\mathrm{cb}} \le 1$. -/
theorem multilinearCBNorm_opChainForm_le_one {α : Type*} [Fintype α] {k : ℕ}
    {ι : Fin k → Type*} [∀ r, Fintype (ι r)] {u₀ v₀ : EuclideanSpace ℝ α}
    (hu₀ : ‖u₀‖ ≤ 1) (hv₀ : ‖v₀‖ ≤ 1) (proj : ∀ r : Fin k, α → ι r)
    {B : Fin (k + 1) → (EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)}
    (hB : ∀ s, ‖B s‖ ≤ 1) :
    multilinearCBNorm (opChainForm u₀ proj B v₀) ≤ 1 := by
  rw [multilinearCBNorm_le_iff]
  intro m X hX
  set T := opChainForm u₀ proj B v₀
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun η ↦ ?_
  set ξ := multilinearOpEval T X η
  have hident : inner ℝ ξ (multilinearOpEval T X η) =
      inner ℝ (pureTensor u₀ ξ) (liftedChain proj B X (pureTensor v₀ η)) := by
    rw [liftedChain_pureTensor, inner_sum, multilinearOpEval_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_pureTensor, inner_smul_right, multilinearCoeff_def, opChainForm_apply]
  have hcs : |inner ℝ (pureTensor u₀ ξ) (liftedChain proj B X (pureTensor v₀ η))| ≤
      ‖ξ‖ * ‖η‖ := by
    have h1 := abs_real_inner_le_norm (pureTensor u₀ ξ) (liftedChain proj B X (pureTensor v₀ η))
    have h2 : ‖pureTensor u₀ ξ‖ ≤ ‖ξ‖ := by
      rw [norm_pureTensor]; nlinarith [hu₀, norm_nonneg ξ]
    have h3 : ‖liftedChain proj B X (pureTensor v₀ η)‖ ≤ ‖η‖ := by
      calc ‖liftedChain proj B X (pureTensor v₀ η)‖
          ≤ ‖liftedChain proj B X‖ * ‖pureTensor v₀ η‖ :=
            (liftedChain proj B X).le_opNorm _
        _ ≤ 1 * ‖pureTensor v₀ η‖ :=
            mul_le_mul_of_nonneg_right (norm_liftedChain_le_one proj hB hX) (norm_nonneg _)
        _ = ‖v₀‖ * ‖η‖ := by rw [one_mul, norm_pureTensor]
        _ ≤ ‖η‖ := by nlinarith [hv₀, norm_nonneg η]
    calc |inner ℝ (pureTensor u₀ ξ) (liftedChain proj B X (pureTensor v₀ η))|
        ≤ ‖pureTensor u₀ ξ‖ * ‖liftedChain proj B X (pureTensor v₀ η)‖ := h1
      _ ≤ ‖ξ‖ * ‖η‖ := mul_le_mul h2 h3 (norm_nonneg _) (norm_nonneg ξ)
  have hsq : ‖ξ‖ ^ 2 ≤ ‖ξ‖ * ‖η‖ := by
    have hself : ‖ξ‖ ^ 2 = inner ℝ ξ ξ := (real_inner_self_eq_norm_sq ξ).symm
    rw [hself]
    exact (le_abs_self _).trans (hident ▸ hcs)
  nlinarith [norm_nonneg ξ, norm_nonneg η, hsq]

end OperatorChainCB

/-! ### Section 2: Symmetric Circuit Decomposition and Quantum Query CB Representations -/

section QuantumQueryCB

private lemma clmFinProd_comp_shift {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ {k : ℕ} (D G : Fin k → (H →L[ℝ] H)) (v : H),
      let G' : Fin (k + 1) → (H →L[ℝ] H) := Fin.cons (ContinuousLinearMap.id ℝ H) G
      clmFinProd (fun r : Fin k ↦ (D r).comp (G r)) v =
        clmFinProd (fun r : Fin k ↦ (G' r.castSucc).comp (D r)) (G' (Fin.last k) v)
  | 0, _, _, v => by simp
  | k + 1, D, G, v => by
    dsimp only
    rw [clmFinProd_succ (fun r : Fin (k + 1) ↦ (D r).comp (G r)),
      clmFinProd_succ (fun r : Fin (k + 1) ↦
        ((Fin.cons (ContinuousLinearMap.id ℝ H) G : Fin (k + 2) → _) r.castSucc).comp (D r)),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have htail : (Fin.tail fun r : Fin (k + 1) ↦ (D r).comp (G r)) =
        fun r : Fin k ↦ (Fin.tail D r).comp (Fin.tail G r) := rfl
    rw [htail, clmFinProd_comp_shift (Fin.tail D) (Fin.tail G) v]
    simp only [Fin.castSucc_zero, Fin.cons_zero, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.comp_apply]
    congr 1
    cases k with
    | zero => simp [Fin.last]
    | succ m =>
      rw [clmFinProd_succ, clmFinProd_succ]
      simp only [Fin.castSucc_zero, Fin.cons_zero, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_apply, Fin.tail]
      rfl

private def spliceChainOps {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {k₁ k₂ : ℕ}
    (B₁ : Fin (k₁ + 1) → (H →L[ℝ] H)) (M : H →L[ℝ] H) (B₂ : Fin (k₂ + 1) → (H →L[ℝ] H))
    (s : Fin (k₁ + k₂ + 1)) : H →L[ℝ] H :=
  if hlt : s.val < k₁ then B₁ ⟨s.val, by omega⟩
  else if s.val = k₁ then (B₁ (Fin.last k₁)).comp (M.comp (B₂ 0))
  else B₂ ⟨s.val - k₁, by omega⟩

private lemma norm_spliceChainOps_le_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k₁ k₂ : ℕ} {B₁ : Fin (k₁ + 1) → (H →L[ℝ] H)} {M : H →L[ℝ] H}
    {B₂ : Fin (k₂ + 1) → (H →L[ℝ] H)} (hB₁ : ∀ i, ‖B₁ i‖ ≤ 1) (hM : ‖M‖ ≤ 1)
    (hB₂ : ∀ j, ‖B₂ j‖ ≤ 1) (s : Fin (k₁ + k₂ + 1)) :
    ‖spliceChainOps B₁ M B₂ s‖ ≤ 1 := by
  unfold spliceChainOps
  split_ifs with hlt heq
  · exact hB₁ _
  · have hMB₂ : ‖M.comp (B₂ 0)‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [hM, hB₂ 0, norm_nonneg M, norm_nonneg (B₂ 0)])
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by nlinarith [hB₁ (Fin.last k₁), hMB₂, norm_nonneg (B₁ (Fin.last k₁)),
        norm_nonneg (M.comp (B₂ 0))])
  · exact hB₂ _

private lemma clmFinProd_congr_cast {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (F₁ : Fin m₁ → (H →L[ℝ] H)) (F₂ : Fin m₂ → (H →L[ℝ] H))
    (hF : ∀ i : Fin m₁, F₁ i = F₂ ⟨i.val, by omega⟩) (v₁ v₂ : H) (hv : v₁ = v₂) :
    clmFinProd F₁ v₁ = clmFinProd F₂ v₂ := by
  subst hm; subst hv; congr 2; funext i; exact hF i

private lemma clmFinProd_splice {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ {k₁ k₂ : ℕ} (B₁ : Fin (k₁ + 1) → (H →L[ℝ] H)) (M : H →L[ℝ] H)
      (B₂ : Fin (k₂ + 1) → (H →L[ℝ] H))
      (D₁ : Fin k₁ → (H →L[ℝ] H)) (D₂ : Fin k₂ → (H →L[ℝ] H))
      (D : Fin (k₁ + k₂) → (H →L[ℝ] H)),
      (∀ (i : Fin (k₁ + k₂)) (h : i.val < k₁), D i = D₁ ⟨i.val, h⟩) →
      (∀ (i : Fin (k₁ + k₂)) (_ : ¬ i.val < k₁), D i = D₂ ⟨i.val - k₁, by omega⟩) →
      ∀ v₀ : H,
        clmFinProd (fun i : Fin (k₁ + k₂) ↦ (spliceChainOps B₁ M B₂ i.castSucc).comp (D i))
            (spliceChainOps B₁ M B₂ (Fin.last (k₁ + k₂)) v₀) =
          clmFinProd (fun i : Fin k₁ ↦ (B₁ i.castSucc).comp (D₁ i))
            (B₁ (Fin.last k₁)
              (M (clmFinProd (fun j : Fin k₂ ↦ (B₂ j.castSucc).comp (D₂ j))
                (B₂ (Fin.last k₂) v₀))))
  | 0, k₂, B₁, M, B₂, _, D₂, D, _, hd₂, v₀ => by
    refine (clmFinProd_congr_cast (Nat.zero_add k₂) _
      (fun j : Fin k₂ ↦ (spliceChainOps B₁ M B₂ ⟨j.val, by omega⟩).comp (D₂ j))
      (fun i ↦ by rw [hd₂ i (by omega)]; rfl) _
      (spliceChainOps B₁ M B₂ ⟨k₂, by omega⟩ v₀) (by congr 2; ext; simp)).trans ?_
    cases k₂ with
    | zero => simp [spliceChainOps]
    | succ k =>
      rw [clmFinProd_succ, clmFinProd_succ]
      have h0 : spliceChainOps B₁ M B₂ ⟨(0 : Fin (k + 1)).val, by omega⟩ =
          (B₁ 0).comp (M.comp (B₂ 0)) := by simp [spliceChainOps]
      have hlast : spliceChainOps B₁ M B₂ ⟨k + 1, by omega⟩ = B₂ (Fin.last (k + 1)) := by
        simp [spliceChainOps]; rfl
      have htail : (Fin.tail fun j : Fin (k + 1) ↦
          (spliceChainOps B₁ M B₂ ⟨j.val, by omega⟩).comp (D₂ j)) =
          Fin.tail fun j : Fin (k + 1) ↦ (B₂ j.castSucc).comp (D₂ j) := by
        funext s; simp [Fin.tail, spliceChainOps]; rfl
      rw [h0, hlast, htail]; simp [ContinuousLinearMap.comp_apply]
  | k₁ + 1, k₂, B₁, M, B₂, D₁, D₂, D, hd₁, hd₂, v₀ => by
    let D' : Fin (k₁ + k₂) → (H →L[ℝ] H) := fun i ↦ D ⟨i.val + 1, by omega⟩
    refine (clmFinProd_congr_cast (Nat.succ_add k₁ k₂) _
      (Fin.cons ((B₁ 0).comp (D₁ 0))
        (fun i : Fin (k₁ + k₂) ↦ (spliceChainOps (Fin.tail B₁) M B₂ i.castSucc).comp (D' i)))
      (fun r ↦ ?_) _
      (spliceChainOps (Fin.tail B₁) M B₂ (Fin.last (k₁ + k₂)) v₀) ?_).trans ?_
    · rcases Nat.eq_zero_or_pos r.val with hr | hpos
      · have hlt : r.val < k₁ + 1 := by omega
        have hr0 : (⟨r.val, hlt⟩ : Fin (k₁ + 1)) = 0 := Fin.ext hr
        have hs0 : spliceChainOps B₁ M B₂ r.castSucc = B₁ 0 := by simp [spliceChainOps, hr]
        have hd0 : D r = D₁ 0 := (hd₁ r hlt).trans (congrArg D₁ hr0)
        have hc0 : (⟨r.val, by omega⟩ : Fin ((k₁ + k₂) + 1)) = 0 := Fin.ext hr
        rw [hs0, hd0, hc0, Fin.cons_zero]
      · obtain ⟨m, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
        have hc : (⟨r.val, by omega⟩ : Fin ((k₁ + k₂) + 1)) =
            (⟨m, by omega⟩ : Fin (k₁ + k₂)).succ := Fin.ext hr
        rw [hc, Fin.cons_succ]
        have hs : spliceChainOps B₁ M B₂ r.castSucc =
            spliceChainOps (Fin.tail B₁) M B₂ (⟨m, by omega⟩ : Fin (k₁ + k₂)).castSucc := by
          simp only [spliceChainOps, Fin.tail, Fin.val_castSucc, hr]
          by_cases h1 : m < k₁
          · have h1' : m + 1 < k₁ + 1 := by omega
            simp [h1, h1']
          · by_cases h2 : m = k₁
            · subst h2; simp
            · have h3 : ¬ m + 1 < k₁ + 1 := by omega
              have hsub : m + 1 - (k₁ + 1) = m - k₁ := by omega
              simp [h1, h2, h3, hsub]
        have hd : D r = D' ⟨m, by omega⟩ := congrArg D (Fin.ext hr)
        rw [hs, hd]
    · simp only [spliceChainOps, Fin.val_last, Fin.tail]
      by_cases hk₂ : k₂ = 0
      · subst hk₂; simp
      · have h1 : ¬ (k₁ + 1 + k₂ < k₁ + 1) := by omega
        have h3 : ¬ (k₁ + k₂ < k₁) := by omega
        have hsub : k₁ + 1 + k₂ - (k₁ + 1) = k₁ + k₂ - k₁ := by omega
        simp [h1, h3, hk₂, hsub]
    · rw [clmFinProd_succ (Fin.cons ((B₁ 0).comp (D₁ 0)) _),
        clmFinProd_succ (fun i : Fin (k₁ + 1) ↦ (B₁ i.castSucc).comp (D₁ i)),
        Fin.cons_zero, Fin.tail_cons, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      change (B₁ 0) ((D₁ 0) _) = (B₁ 0) ((D₁ 0) _)
      congr 2
      refine clmFinProd_splice (Fin.tail B₁) M B₂ (Fin.tail D₁) D₂ D'
        (fun i hi ↦ ?_) (fun i hi ↦ ?_) v₀
      · simp only [D', Fin.tail]
        exact hd₁ ⟨i.val + 1, by omega⟩ (Nat.add_lt_add_right hi 1)
      · simp only [D']
        refine (hd₂ ⟨i.val + 1, by omega⟩ (fun hlt ↦ hi (Nat.lt_of_add_lt_add_right hlt))).trans ?_
        congr 1; ext; simp

/-- Symmetric query-round schedule $\widetilde{t}_j$ for a $2r$-step unfolded circuit:
$\widetilde{t}_j = t_j$ for $j < r$ and $\widetilde{t}_j = t_{2r - 1 - j}$ for $r \le j < 2r$. -/
def symmRoundQueries {r : ℕ} (tRound : Fin r → ℕ) (j : Fin (2 * r)) : ℕ :=
  if h : j.val < r then tRound ⟨j.val, h⟩ else tRound ⟨2 * r - 1 - j.val, by omega⟩

lemma symmRoundQueries_def {r : ℕ} (tRound : Fin r → ℕ) (j : Fin (2 * r)) :
    symmRoundQueries tRound j =
      if h : j.val < r then tRound ⟨j.val, h⟩ else tRound ⟨2 * r - 1 - j.val, by omega⟩ := by rfl

@[simp, grind =] lemma symmRoundQueries_apply_lt {r : ℕ} (tRound : Fin r → ℕ) {j : Fin (2 * r)}
    (hj : j.val < r) : symmRoundQueries tRound j = tRound ⟨j.val, hj⟩ := by
  simp [symmRoundQueries_def, hj]

@[simp, grind =] lemma symmRoundQueries_apply_ge {r : ℕ} (tRound : Fin r → ℕ) {j : Fin (2 * r)}
    (hj : r ≤ j.val) : symmRoundQueries tRound j = tRound ⟨2 * r - 1 - j.val, by omega⟩ := by
  simp [symmRoundQueries_def, not_lt.mpr hj]

private def symmRoundOps {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (U : Fin m → (H →L[ℝ] H)) (P : H →L[ℝ] H) :
    Fin (2 * m + 1) → (H →L[ℝ] H) :=
  let B₁ : Fin (m + 1) → (H →L[ℝ] H) :=
    Fin.cons (ContinuousLinearMap.id ℝ H) (fun s : Fin m ↦ ContinuousLinearMap.adjoint (U s))
  let B₂ : Fin (m + 1) → (H →L[ℝ] H) :=
    Fin.snoc (fun s : Fin m ↦ U (Fin.rev s)) (ContinuousLinearMap.id ℝ H)
  fun s ↦ spliceChainOps B₁ P B₂ (Fin.cast (by omega) s)

private lemma norm_symmRoundOps_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {U : Fin m → (H →L[ℝ] H)} {P : H →L[ℝ] H}
    (hU : ∀ s, ‖U s‖ ≤ 1) (hP : ‖P‖ ≤ 1) (s : Fin (2 * m + 1)) :
    ‖symmRoundOps U P s‖ ≤ 1 := by
  unfold symmRoundOps
  refine norm_spliceChainOps_le_one ?_ hP ?_ _
  · intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact ContinuousLinearMap.norm_id_le
    | succ s' => simp [ContinuousLinearMap.adjoint.norm_map, hU s']
  · intro j
    refine Fin.lastCases ?_ (fun s' ↦ ?_) j
    · simp only [Fin.snoc_last]; exact ContinuousLinearMap.norm_id_le
    · simpa [Fin.snoc_castSucc] using hU (Fin.rev s')

private lemma clmFinProd_symmRoundOps {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} (U : Fin m → (H →L[ℝ] H)) (P : H →L[ℝ] H)
    (D : Fin m → (H →L[ℝ] H)) (Dsymm : Fin (2 * m) → (H →L[ℝ] H))
    (hD_lt : ∀ (j : Fin (2 * m)) (hj : j.val < m), Dsymm j = D ⟨j.val, hj⟩)
    (hD_ge : ∀ (j : Fin (2 * m)) (_ : m ≤ j.val), Dsymm j = D ⟨2 * m - 1 - j.val, by omega⟩)
    (v₀ : H) :
    clmFinProd (fun s : Fin m ↦ (D s).comp (ContinuousLinearMap.adjoint (U s)))
        (P (clmFinProd (fun s : Fin m ↦ (U (Fin.rev s)).comp (D (Fin.rev s))) v₀)) =
      clmFinProd (fun j : Fin (2 * m) ↦ (symmRoundOps U P j.castSucc).comp (Dsymm j))
        (symmRoundOps U P (Fin.last (2 * m)) v₀) := by
  let B₁ : Fin (m + 1) → (H →L[ℝ] H) :=
    Fin.cons (ContinuousLinearMap.id ℝ H) (fun s : Fin m ↦ ContinuousLinearMap.adjoint (U s))
  let B₂ : Fin (m + 1) → (H →L[ℝ] H) :=
    Fin.snoc (fun s : Fin m ↦ U (Fin.rev s)) (ContinuousLinearMap.id ℝ H)
  have hright : clmFinProd (fun s : Fin m ↦ (U (Fin.rev s)).comp (D (Fin.rev s))) v₀ =
      clmFinProd (fun s : Fin m ↦ (B₂ s.castSucc).comp (D (Fin.rev s))) (B₂ (Fin.last m) v₀) := by
    simp only [B₂, Fin.snoc_last, ContinuousLinearMap.id_apply]
    congr 2; funext s; simp [Fin.snoc_castSucc]
  have hleft : ∀ w : H,
      clmFinProd (fun s : Fin m ↦ (D s).comp (ContinuousLinearMap.adjoint (U s))) w =
        clmFinProd (fun s : Fin m ↦ (B₁ s.castSucc).comp (D s)) (B₁ (Fin.last m) w) := fun w ↦
    clmFinProd_comp_shift D (fun s ↦ ContinuousLinearMap.adjoint (U s)) w
  rw [hleft, hright, ← clmFinProd_splice B₁ P B₂ D (fun s ↦ D (Fin.rev s))
    (fun i : Fin (m + m) ↦ Dsymm ⟨i.val, by omega⟩)
    (fun i hi ↦ hD_lt ⟨i.val, by omega⟩ hi)
    (fun i hi ↦ (hD_ge ⟨i.val, by omega⟩ (not_lt.mp hi)).trans
      (congrArg D (Fin.ext (by simp [Fin.rev]; omega)))) v₀]
  symm
  exact clmFinProd_congr_cast (Nat.two_mul m) _ _
    (fun j ↦ by dsimp only [symmRoundOps, B₁, B₂]; congr 2) _ _
    (by simp [symmRoundOps, B₁, B₂])

/-- Operator-chain representation of the acceptance probability of a `BoundedAdaptivityQQA`. -/
theorem BoundedAdaptivityQQA.acceptProb_eq_opChainForm {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) :
    ∃ (proj : ∀ j : Fin (2 * r), Fin A.d → (Fin (symmRoundQueries tRound j) → Fin (2 * n)))
      (B : Fin (2 * r + 1) → (EuclideanSpace ℝ (Fin A.d) →L[ℝ] EuclideanSpace ℝ (Fin A.d))),
      (∀ s, ‖B s‖ ≤ 1) ∧
      ∀ x : Fin n → Bool,
        A.acceptProb x =
          opChainForm A.initState proj B A.initState
            (fun j ↦ tensorDiagPow (oracleVec x) (symmRoundQueries tRound j)) := by
  let proj : ∀ j : Fin (2 * r), Fin A.d → (Fin (symmRoundQueries tRound j) → Fin (2 * n)) :=
    fun j a k ↦
      if h : j.val < r then
        (A.stateEquiv ⟨j.val, h⟩ a).1 (Fin.cast (symmRoundQueries_apply_lt tRound h) k)
      else
        (A.stateEquiv ⟨2 * r - 1 - j.val, by omega⟩ a).1
          (Fin.cast (symmRoundQueries_apply_ge tRound (not_lt.mp h)) k)
  let B := symmRoundOps A.unitaries A.measProj
  refine ⟨proj, B, norm_symmRoundOps_le_one A.norm_unitaries A.norm_measProj, fun x ↦ ?_⟩
  rw [acceptProb_apply, finalState_apply, opChainForm_apply, opChainVec_eq_clmFinProd]
  set G : Fin r → (EuclideanSpace ℝ (Fin A.d) →L[ℝ] EuclideanSpace ℝ (Fin A.d)) :=
    fun s ↦ (A.unitaries (Fin.rev s)).comp (A.roundOracleOp (Fin.rev s) x)
  have hsq : ‖A.measProj (clmFinProd G A.initState)‖ ^ 2 =
      inner ℝ A.initState
        ((ContinuousLinearMap.adjoint (clmFinProd G))
          (A.measProj (clmFinProd G A.initState))) := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      show ContinuousLinearMap.adjoint A.measProj = A.measProj from A.isSelfAdjoint_measProj,
      ← ContinuousLinearMap.comp_apply, A.isIdempotent_measProj,
      ContinuousLinearMap.adjoint_inner_right]
  have hadj : ContinuousLinearMap.adjoint (clmFinProd G) =
      clmFinProd (fun s : Fin r ↦ (A.roundOracleOp s x).comp
        (ContinuousLinearMap.adjoint (A.unitaries s))) := by
    rw [adjoint_clmFinProd]; congr 1; funext s
    simp only [G, Fin.rev_rev, ContinuousLinearMap.adjoint_comp]
    rw [show ContinuousLinearMap.adjoint (A.roundOracleOp s x) = A.roundOracleOp s x from
      A.isSelfAdjoint_roundOracleOp s x]
  rw [hsq, hadj]
  congr 1
  refine clmFinProd_symmRoundOps A.unitaries A.measProj (fun s ↦ A.roundOracleOp s x)
    (fun j ↦ diagProjLinear (proj j) (tensorDiagPow (oracleVec x) (symmRoundQueries tRound j)))
    (fun j hj ↦ ?_) (fun j hge ↦ ?_) A.initState
  · ext ψ a; simp only [diagProjLinear_apply, roundOracleOp_apply, tensorDiagPow_apply]
    congr 1
    have hp : proj j a = fun k ↦
        (A.stateEquiv ⟨j.val, hj⟩ a).1 (Fin.cast (symmRoundQueries_apply_lt tRound hj) k) := by
      funext k; simp [proj, hj]
    rw [hp, ← Equiv.prod_comp (Fin.castOrderIso (symmRoundQueries_apply_lt tRound hj)).toEquiv]
    rfl
  · ext ψ a; simp only [diagProjLinear_apply, roundOracleOp_apply, tensorDiagPow_apply]
    congr 1
    have hnot : ¬ j.val < r := not_lt.mpr hge
    have hp : proj j a = fun k ↦
        (A.stateEquiv ⟨2 * r - 1 - j.val, by omega⟩ a).1
          (Fin.cast (symmRoundQueries_apply_ge tRound hge) k) := by
      funext k; simp [proj, hnot]
    rw [hp, ← Equiv.prod_comp (Fin.castOrderIso (symmRoundQueries_apply_ge tRound hge)).toEquiv]
    rfl

/-- Completely bounded $2r$-linear polynomial-method refinement for quantum query algorithms with
at most $r - 1$ rounds of adaptivity. -/
theorem BoundedAdaptivityQQA.exists_cb_multilinear {n r : ℕ} {tRound : Fin r → ℕ}
    (A : BoundedAdaptivityQQA n r tRound) :
    ∃ T : MultilinearMap (RingHom.id ℝ)
        (fun j : Fin (2 * r) ↦ (Fin (symmRoundQueries tRound j) → Fin (2 * n)) → ℝ) ℝ,
      (∀ x : Fin n → Bool,
        A.acceptProb x = T (fun j ↦ tensorDiagPow (oracleVec x) (symmRoundQueries tRound j))) ∧
      multilinearCBNorm T ≤ 1 := by
  rcases A.acceptProb_eq_opChainForm with ⟨proj, B, hB, hprob⟩
  refine ⟨opChainForm A.initState proj B A.initState, hprob,
    multilinearCBNorm_opChainForm_le_one A.norm_initState A.norm_initState proj hB⟩

/-- Operator-chain representation of the acceptance probability of a `StandardQQA`. -/
theorem StandardQQA.acceptProb_eq_opChainForm {n t : ℕ} (A : StandardQQA n t) :
    ∃ B : Fin (2 * t + 1) →
        (EuclideanSpace ℝ (Fin (2 * n) × Fin A.d) →L[ℝ]
           EuclideanSpace ℝ (Fin (2 * n) × Fin A.d)),
      (∀ s, ‖B s‖ ≤ 1) ∧
      ∀ x : Fin n → Bool,
        A.acceptProb x =
          opChainForm A.initState (fun _ : Fin (2 * t) ↦ Prod.fst) B A.initState
            (fun _ ↦ oracleVec x) := by
  let B := symmRoundOps A.unitaries A.measProj
  refine ⟨B, norm_symmRoundOps_le_one A.norm_unitaries A.norm_measProj, fun x ↦ ?_⟩
  rw [acceptProb_apply, finalState_apply, opChainForm_apply, opChainVec_eq_clmFinProd]
  set G : Fin t →
      (EuclideanSpace ℝ (Fin (2 * n) × Fin A.d) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 * n) × Fin A.d)) :=
    fun s ↦ (A.unitaries (Fin.rev s)).comp (diagTensorId (oracleVec x))
  have hsq : ‖A.measProj (clmFinProd G A.initState)‖ ^ 2 =
      inner ℝ A.initState
        ((ContinuousLinearMap.adjoint (clmFinProd G))
          (A.measProj (clmFinProd G A.initState))) := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      show ContinuousLinearMap.adjoint A.measProj = A.measProj from A.isSelfAdjoint_measProj,
      ← ContinuousLinearMap.comp_apply, A.isIdempotent_measProj,
      ContinuousLinearMap.adjoint_inner_right]
  have hadj : ContinuousLinearMap.adjoint (clmFinProd G) =
      clmFinProd (fun s : Fin t ↦ (diagTensorId (oracleVec x)).comp
        (ContinuousLinearMap.adjoint (A.unitaries s))) := by
    rw [adjoint_clmFinProd]; congr 1; funext s
    simp [G, Fin.rev_rev, ContinuousLinearMap.adjoint_comp]
  rw [hsq, hadj]
  congr 1
  exact clmFinProd_symmRoundOps A.unitaries A.measProj (fun _ ↦ diagTensorId (oracleVec x))
    (fun _ ↦ diagProjLinear (Prod.fst : Fin (2 * n) × Fin A.d → Fin (2 * n)) (oracleVec x))
    (fun _ _ ↦ diagProjLinear_fst_eq_diagTensorId (oracleVec x))
    (fun _ _ ↦ diagProjLinear_fst_eq_diagTensorId (oracleVec x)) A.initState

/-- Completely bounded $2t$-linear polynomial-method characterization of standard $t$-query quantum
acceptance probabilities. -/
theorem StandardQQA.exists_cb_multilinear {n t : ℕ} (A : StandardQQA n t) :
    ∃ T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin (2 * t) ↦ Fin (2 * n) → ℝ) ℝ,
      (∀ x : Fin n → Bool, A.acceptProb x = T (fun _ ↦ oracleVec x)) ∧
      multilinearCBNorm T ≤ 1 := by
  rcases A.acceptProb_eq_opChainForm with ⟨B, hB, hprob⟩
  refine ⟨opChainForm A.initState (fun _ : Fin (2 * t) ↦ Prod.fst) B A.initState, hprob,
    multilinearCBNorm_opChainForm_le_one A.norm_initState A.norm_initState _ hB⟩

/-- Completely bounded $t$-linear representation of amplitudes prepared by a `BlockDisjointQQA`. -/
theorem BlockDisjointQQA.exists_cb_multilinear {n t : ℕ} (A : BlockDisjointQQA n t) :
    ∃ T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin t ↦ Fin (2 * n) → ℝ) ℝ,
      (∀ x : Fin t × Fin n → Bool, A.amplitude x = T (fun s ↦ oracleVec (fun j ↦ x (s, j)))) ∧
      multilinearCBNorm T ≤ 1 := by
  let B : Fin (t + 1) →
      (EuclideanSpace ℝ (Fin (2 * n) × Fin A.d) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 * n) × Fin A.d)) :=
    Fin.cons (ContinuousLinearMap.id ℝ _) A.ops
  have hB : ∀ s, ‖B s‖ ≤ 1 := fun s ↦ by
    cases s using Fin.cases with
    | zero => simp only [B, Fin.cons_zero]; exact ContinuousLinearMap.norm_id_le
    | succ s' => exact A.norm_ops s'
  refine ⟨opChainForm A.u (fun _ : Fin t ↦ Prod.fst) B A.v, fun x ↦ ?_,
    multilinearCBNorm_opChainForm_le_one A.norm_u A.norm_v _ hB⟩
  rw [amplitude_apply, opChainForm_apply, opChainVec_eq_clmFinProd, clmFinProd_comp_shift]
  congr 3; funext s; rw [diagProjLinear_fst_eq_diagTensorId]

private def oracleToBlockIdx {n : ℕ} (m : Fin (2 * n)) : Fin (n + 1) :=
  if h : m.val < n then (⟨m.val, h⟩ : Fin n).succ else 0

private lemma oracleVec_eq_blockVarEval {t n : ℕ} (x : Fin t × Fin n → Bool) (s : Fin t)
    (m : Fin (2 * n)) :
    oracleVec (fun j ↦ x (s, j)) m = blockVarEval x s (oracleToBlockIdx m) := by
  unfold oracleToBlockIdx
  split_ifs with h
  · rw [oracleVec_apply_lt _ h, blockVarEval_succ]
  · rw [oracleVec_apply_ge _ (not_lt.mp h), blockVarEval_zero]

/-- Restricting any $t$-linear form $T : (\mathbb{R}^{2n})^t \to \mathbb{R}$ to block-wise extended
phase-oracle vectors $(x_0, 1^n), \dots, (x_{t-1}, 1^n)$ produces a block-multilinear polynomial. -/
theorem isBlockMultilinear_of_multilinear_oracleVec {t n : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin t ↦ Fin (2 * n) → ℝ) ℝ) :
    IsBlockMultilinear (fun x : Fin t × Fin n → Bool ↦
      T (fun s ↦ oracleVec (fun j ↦ x (s, j)))) := by
  let c : (Fin t → Fin (n + 1)) → ℝ := fun idx ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin t → Fin (2 * n) ↦
      (fun s ↦ oracleToBlockIdx (k s)) = idx), multilinearCoeff T k
  refine (isBlockMultilinear_and_blockCoeff_of_eq_sum (c := c) fun x ↦ ?_).1
  rw [multilinear_apply_eq_sum]
  simp_rw [oracleVec_eq_blockVarEval]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun k : Fin t → Fin (2 * n) ↦ fun s ↦ oracleToBlockIdx (k s))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [congrFun (Finset.mem_filter.mp hk).2 r]

/-- Restricting any $t$-linear form $T : (\mathbb{R}^{2n})^t \to \mathbb{R}$ to block-wise extended
phase-oracle vectors yields a block-multilinear polynomial with $\|a\|_{\mathrm{cb}} \le
\|T\|_{\mathrm{cb}}$. -/
theorem blockCBNorm_le_multilinearCBNorm_of_oracleVec {t n : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin t ↦ Fin (2 * n) → ℝ) ℝ) :
    blockCBNorm (fun x : Fin t × Fin n → Bool ↦
      T (fun s ↦ oracleVec (fun j ↦ x (s, j)))) ≤ multilinearCBNorm T := by
  set a : (Fin t × Fin n → Bool) → ℝ := fun x ↦ T (fun s ↦ oracleVec (fun j ↦ x (s, j)))
  let c : (Fin t → Fin (n + 1)) → ℝ := fun idx ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin t → Fin (2 * n) ↦
      (fun s ↦ oracleToBlockIdx (k s)) = idx), multilinearCoeff T k
  have hcoeff : ∀ idx, blockCoeff a idx = c idx := by
    refine (isBlockMultilinear_and_blockCoeff_of_eq_sum (p := a) (c := c) fun x ↦ ?_).2
    dsimp only [a]
    rw [multilinear_apply_eq_sum]
    simp_rw [oracleVec_eq_blockVarEval]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun k : Fin t → Fin (2 * n) ↦ fun s ↦ oracleToBlockIdx (k s))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [congrFun (Finset.mem_filter.mp hk).2 r]
  rw [blockCBNorm_le_iff]
  intro m X hX _
  let Y : ∀ _ : Fin t, Fin (2 * n) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    fun s j ↦ X s (oracleToBlockIdx j)
  have hY : ∀ s j, ‖Y s j‖ ≤ 1 := fun s j ↦ hX s (oracleToBlockIdx j)
  have heval : blockOpEval a X = multilinearOpEval T Y := by
    rw [blockOpEval_def, multilinearOpEval_def]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun k : Fin t → Fin (2 * n) ↦ fun s ↦ oracleToBlockIdx (k s))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [hcoeff idx, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkeq := (Finset.mem_filter.mp hk).2
    congr 2; funext s; exact (congrFun hkeq s).symm ▸ rfl
  rw [heval]
  exact norm_multilinearOpEval_le_multilinearCBNorm T hY

/-- Every amplitude of a `BlockDisjointQQA` is a block-multilinear polynomial. -/
theorem BlockDisjointQQA.isBlockMultilinear_amplitude {n t : ℕ} (A : BlockDisjointQQA n t) :
    IsBlockMultilinear A.amplitude := by
  rcases A.exists_cb_multilinear with ⟨T, hT, _⟩
  have heq : A.amplitude = fun x ↦ T (fun s ↦ oracleVec (fun j ↦ x (s, j))) := funext hT
  rw [heq]
  exact isBlockMultilinear_of_multilinear_oracleVec T

/-- Every amplitude of a `BlockDisjointQQA` has block-multilinear completely bounded norm at most
$1$. -/
theorem BlockDisjointQQA.blockCBNorm_amplitude_le_one {n t : ℕ} (A : BlockDisjointQQA n t) :
    blockCBNorm A.amplitude ≤ 1 := by
  rcases A.exists_cb_multilinear with ⟨T, hT, hcb⟩
  have heq : A.amplitude = fun x ↦ T (fun s ↦ oracleVec (fun j ↦ x (s, j))) := funext hT
  rw [heq]
  exact (blockCBNorm_le_multilinearCBNorm_of_oracleVec T).trans hcb

/-- Completely bounded linear representation of amplitudes prepared by a `NonAdaptiveQQA`. -/
theorem NonAdaptiveQQA.exists_cb_linear {n t : ℕ} (A : NonAdaptiveQQA n t)
    {v : EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d)} (hv : ‖v‖ ≤ 1) :
    ∃ T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ (Fin t → Fin (2 * n)) → ℝ) ℝ,
      (∀ x : Fin n → Bool, A.amplitude v x = T (fun _ ↦ tensorDiagPow (oracleVec x) t)) ∧
      multilinearCBNorm T ≤ 1 := by
  let B : Fin 2 →
      (EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d) →L[ℝ]
        EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d)) :=
    Fin.cons A.unitaryOp (fun _ ↦ ContinuousLinearMap.id ℝ _)
  have hB : ∀ s, ‖B s‖ ≤ 1 := fun s ↦ by
    cases s using Fin.cases with
    | zero => exact A.norm_unitaryOp
    | succ _ => simp only [B, Fin.cons_succ]; exact ContinuousLinearMap.norm_id_le
  refine ⟨opChainForm v (fun _ : Fin 1 ↦ Prod.fst) B A.initState, fun x ↦ ?_,
    multilinearCBNorm_opChainForm_le_one hv A.norm_initState _ hB⟩
  rw [amplitude_apply, finalState_apply, opChainForm_apply, opChainVec_succ, opChainVec_zero]
  simp [B, diagProjLinear_fst_eq_diagTensorId]

end QuantumQueryCB

/-! ### Section 3: Exact $\ell_\infty = \mathrm{cb} = \ell_1$ Identity for Linear Forms -/

section LinearFormsCB

private lemma sum_fin_one_multilinearCoeff {α : Type*} [Fintype α]
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ α → ℝ) ℝ) (g : α → ℝ) :
    (∑ f : (Fin 1 → α), multilinearCoeff T f * g (f 0)) =
      ∑ i : α, multilinearCoeff T (fun _ ↦ i) * g i := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) α).symm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    have hfn : (Equiv.funUnique (Fin 1) α).symm i = fun _ ↦ i := rfl
    rw [hfn]

private lemma csSup_abs_boolSign_le_multilinearCBNorm {α : Type*} [Fintype α]
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ α → ℝ) ℝ) :
    sSup (Set.range fun x : α → Bool ↦
      |T (fun _ i ↦ CommunicationComplexity.boolSign (x i))|) ≤ multilinearCBNorm T := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  dsimp only
  let X : ∀ _ : Fin 1, α → (EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    fun _ i ↦ CommunicationComplexity.boolSign (x i) • ContinuousLinearMap.id ℝ _
  have hX : ∀ r i, ‖X r i‖ ≤ 1 := fun _ i ↦ by
    rw [norm_smul, Real.norm_eq_abs, CommunicationComplexity.abs_boolSign, one_mul]
    exact ContinuousLinearMap.norm_id_le
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ ≤ 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_unique]
      simp [e₀]
    nlinarith [norm_nonneg e₀, hsq]
  have heval : inner ℝ e₀ (multilinearOpEval T X e₀) =
      T (fun _ i ↦ CommunicationComplexity.boolSign (x i)) := by
    rw [multilinearOpEval_apply, inner_sum, multilinear_apply_eq_sum T]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Fin.prod_univ_one, clmFinProd_one, inner_smul_right]
    simp [X, e₀, EuclideanSpace.inner_single_left]
  rw [← heval]
  exact abs_inner_multilinearOpEval_le_multilinearCBNorm T hX he₀ he₀

private lemma sum_abs_le_csSup_abs_boolSign {α : Type*} [Fintype α]
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ α → ℝ) ℝ) :
    (∑ i : α, |multilinearCoeff T (fun _ ↦ i)|) ≤
      sSup (Set.range fun x : α → Bool ↦
        |T (fun _ i ↦ CommunicationComplexity.boolSign (x i))|) := by
  let x₀ : α → Bool := fun i ↦ decide (multilinearCoeff T (fun _ ↦ i) < 0)
  have hx₀ : T (fun _ i ↦ CommunicationComplexity.boolSign (x₀ i)) =
      ∑ i : α, |multilinearCoeff T (fun _ ↦ i)| := by
    rw [multilinear_apply_eq_sum]
    simp_rw [Fin.prod_univ_one]
    rw [sum_fin_one_multilinearCoeff T (fun j ↦ CommunicationComplexity.boolSign (x₀ j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hneg : multilinearCoeff T (fun _ ↦ i) < 0
    · simp only [x₀, hneg, decide_true, CommunicationComplexity.boolSign_true, abs_of_neg hneg]
      ring
    · simp only [x₀, hneg, decide_false, CommunicationComplexity.boolSign_false,
        abs_of_nonneg (not_lt.mp hneg)]
      ring
  have hnonneg : 0 ≤ ∑ i : α, |multilinearCoeff T (fun _ ↦ i)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbdd : BddAbove (Set.range fun x : α → Bool ↦
      |T (fun _ i ↦ CommunicationComplexity.boolSign (x i))|) :=
    (Set.finite_range _).bddAbove
  calc ∑ i : α, |multilinearCoeff T (fun _ ↦ i)|
      = |T (fun _ i ↦ CommunicationComplexity.boolSign (x₀ i))| := by
        rw [hx₀, abs_of_nonneg hnonneg]
    _ ≤ sSup (Set.range fun x : α → Bool ↦
          |T (fun _ i ↦ CommunicationComplexity.boolSign (x i))|) :=
        le_csSup hbdd ⟨x₀, rfl⟩

/-- For any $1$-linear form $T$ on $\alpha \to \mathbb{R}$, the completely bounded norm coincides
with the $\ell_1$ norm of its coefficients: $\|T\|_{\mathrm{cb}} = \sum_{i \in \alpha} |T_i|$. -/
theorem multilinearCBNorm_fin_one_eq_sum_abs {α : Type*} [Fintype α]
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ α → ℝ) ℝ) :
    multilinearCBNorm T = ∑ i : α, |multilinearCoeff T (fun _ ↦ i)| := by
  have hupper : multilinearCBNorm T ≤ ∑ i : α, |multilinearCoeff T (fun _ ↦ i)| := by
    refine (multilinearCBNorm_le_sum_abs T).trans_eq ?_
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) α).symm]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  exact le_antisymm hupper
    ((sum_abs_le_csSup_abs_boolSign T).trans (csSup_abs_boolSign_le_multilinearCBNorm T))

/-- For any $1$-linear form $T$ on $\alpha \to \mathbb{R}$, the Boolean hypercube $\ell_\infty$
supremum equals the completely bounded norm $\|T\|_{\mathrm{cb}}$. -/
theorem csSup_abs_boolSign_eq_multilinearCBNorm {α : Type*} [Fintype α]
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ α → ℝ) ℝ) :
    sSup (Set.range fun x : α → Bool ↦
      |T (fun _ i ↦ CommunicationComplexity.boolSign (x i))|) = multilinearCBNorm T := by
  refine le_antisymm (csSup_abs_boolSign_le_multilinearCBNorm T) ?_
  rw [multilinearCBNorm_fin_one_eq_sum_abs]
  exact sum_abs_le_csSup_abs_boolSign T

/-- For any $1$-linear form $T$ on $\alpha \to \mathbb{R}$, the Boolean hypercube $\ell_\infty$
supremum equals $\sum_{i \in \alpha} |T_i|$. -/
theorem csSup_abs_boolSign_eq_sum_abs {α : Type*} [Fintype α]
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ α → ℝ) ℝ) :
    sSup (Set.range fun x : α → Bool ↦
      |T (fun _ i ↦ CommunicationComplexity.boolSign (x i))|) =
      ∑ i : α, |multilinearCoeff T (fun _ ↦ i)| := by
  rw [csSup_abs_boolSign_eq_multilinearCBNorm, multilinearCBNorm_fin_one_eq_sum_abs]

/-- Companion identity for linear maps $L : (\alpha \to \mathbb{R}) \to_{\mathbb{R}} \mathbb{R}$,
equating the Boolean hypercube supremum, the $1$-linear completely bounded norm, and the $\ell_1$
coefficient sum. -/
theorem linearForm_sup_eq_cb_eq_l1 {α : Type*} [Fintype α] (L : (α → ℝ) →ₗ[ℝ] ℝ) :
    let T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ α → ℝ) ℝ :=
      MultilinearMap.mk' (fun y ↦ L (y 0))
        (fun m i x z ↦ by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; simp [Function.update_self, L.map_add])
        (fun m i c x ↦ by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; simp [Function.update_self, L.map_smul])
    sSup (Set.range fun x : α → Bool ↦
      |L (fun i ↦ CommunicationComplexity.boolSign (x i))|) = multilinearCBNorm T ∧
    multilinearCBNorm T = ∑ i : α, |L (by classical exact Pi.single i 1)| := by
  intro T
  have happ : ∀ x : α → Bool,
      L (fun i ↦ CommunicationComplexity.boolSign (x i)) =
        T (fun _ i ↦ CommunicationComplexity.boolSign (x i)) := fun _ ↦ rfl
  have hcoeff : ∀ i : α, multilinearCoeff T (fun _ ↦ i) =
      L (by classical exact Pi.single i 1) := fun i ↦ by
    rw [multilinearCoeff_def]; rfl
  simp_rw [happ, ← hcoeff]
  exact ⟨csSup_abs_boolSign_eq_multilinearCBNorm T, multilinearCBNorm_fin_one_eq_sum_abs T⟩

end LinearFormsCB

end Papers.arxiv_2609_05201
