module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15531.GraphDistributedFB

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Relocated Davis–Yin Three-Operator Splitting Method

Formalization of Section 5.2 of Atenas, Dao, and Tam (`arXiv:2601.15531v2`,
*Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
Iterations*), under standard Lean axioms:

1. **Davis–Yin operators and relocator (`\eqref{e:FPR-DY}`)**: `dyX₁`, `dyX₂`, `dyOp`,
   `dyRelocator`, and `dyRelocatorLipConst`.
2. **Exact `n = 2` graph forward-backward bridge**: ordered digraph `dyDigraph` (`0 ↠ 1`),
   degree and cocoercivity constant evaluations (`dyCocoConstant_eq`), isometric identification
   `dyPiEquiv`, operator agreement `dyOp_eq_graphFBOp`, fixed-point relocator agreement
   `dyRelocator_eq_graphRelocator_on_fixedPoints`, conical averagedness `dyOp_isConicallyAveraged`,
   zero-set correspondence `nonempty_fixedPoints_dyOp_iff_nonempty_zeroSet`, and relocator validity
   `dyRelocator_isFixedPointRelocator`.
3. **Algorithm 1**: coupled iterates `dyAlgoState` (`dyAlgoZ`, `dyAlgoX`,
   `dyAlgoY`, `dyAlgoW`), inductive resolvent/relocator identities (`dyAlgoX_eq_dyX₁`,
   `dyAlgoY_eq_dyX₂`, `dyAlgoZ_succ_eq_dyRelocator`), and bridge to `graphIterZ` / `graphIterW` /
   `graphIterX`.
4. **Convergence theorems**: both the sharp `(0, 4/\beta)` convergence regime
   (`dyIter_convergence_sharp`, `dyIter_convergence_sharp_of_finiteDimensional`) and the source
   `(0, 2/\beta)` statement (`dyIter_convergence`, `dyIter_convergence_of_finiteDimensional`),
   including positivity and fixed-point membership at $\liminf_k \theta_k$.
5. **Safeguard stepsize rule**: `safeguardStepsize`, invariant interval
   bounds, convergence with summable variation (`safeguardStepsize_tendsto_and_summable_posPart`),
   and the joint non-vacuity witness `dy_nonempty_witness`.

## Main declarations

- `dyX₁`, `dyX₂`, `dyOp`, `dyRelocator`, `dyRelocatorLipConst`, `one_le_dyRelocatorLipConst`
- `dyDigraph`, `dyArcEquiv`, `dyPred`, `dyPiEquiv`, `dyOp_eq_graphFBOp`, `dyCocoConstant_eq`,
  `dyOp_isConicallyAveraged`, `dyOp_mem_fixedPoints_iff`,
  `nonempty_fixedPoints_dyOp_iff_nonempty_zeroSet`, `dyRelocator_isFixedPointRelocator`
- `dyAlgoState`, `dyAlgoZ`, `dyAlgoX`, `dyAlgoY`, `dyAlgoW`, `dyAlgoX_eq_dyX₁`,
  `dyAlgoY_eq_dyX₂`, `dyAlgoZ_succ_eq_dyRelocator`
- `dyIter_convergence_sharp`, `dyIter_convergence`, `dyIter_convergence_sharp_of_finiteDimensional`,
  `dyIter_convergence_of_finiteDimensional`
- `safeguardStepsize`, `safeguardStepsize_mem_Icc_of_pos`, `safeguardStepsize_mem_Icc`,
  `safeguardStepsize_tendsto_and_summable_posPart`, `dy_nonempty_witness`

## Source correspondence

- Section 5.2: $T^{DY}_{\theta,\gamma}$ (`dyOp`), `\eqref{e:FPR-DY}`
  (`dyRelocator`), Algorithm `\ref{a:DY}` (`dyAlgoState`, `dyAlgoZ`, `dyAlgoX`, `dyAlgoY`,
  `dyAlgoW`), Corollary `\label{a:gamma}` (`dyIter_convergence`, `dyIter_convergence_sharp`,
  `dyIter_convergence_of_finiteDimensional`), and Remark `\label{r:stepsize}`
  (`safeguardStepsize`, `safeguardStepsize_tendsto_and_summable_posPart`).

## Formalization notes

- Corollary `\label{a:gamma}` states the conservative interval $\Gamma \subseteq (0, 2/\beta)$ and
  $\liminf_k (2 - \beta \gamma_k - 2 \theta_k) > 0$, whereas conical averagedness of
  `graphFBOp` at $\mu = \beta$ (`dyCocoConstant_eq`, `dyOp_isConicallyAveraged`) yields the sharp
  bound $\Gamma \subseteq (0, 4/\beta)$ and
  $\liminf_k (4 - \beta \gamma_k - 2 \theta_k) > 0$. Both the sharp theorem
  (`dyIter_convergence_sharp`) and the source `(0, 2/\beta)` statement (`dyIter_convergence`) are
  proved.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_15531

open MonotoneOperator

/-! ### Davis–Yin Operators and Fixed-Point Relocator -/

section DavisYinOperators

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- First Davis–Yin resolvent coordinate $x_1^\gamma(z) = J_{\gamma A_1}(z)$
(Section 5.2 `\label{s:FPR-DY}`, Algorithm `\ref{a:DY}`). -/
@[expose] noncomputable def dyX₁ (A₁ : X → Set X) (γ : ℝ) (z : X) : X :=
  resolvent A₁ γ z

/-- Definitional unfolding of `dyX₁`. -/
theorem dyX₁_def (A₁ : X → Set X) (γ : ℝ) (z : X) :
    dyX₁ A₁ γ z = resolvent A₁ γ z :=
  rfl

/-- Second Davis–Yin resolvent coordinate
$x_2^\gamma(z) = J_{\gamma A_2}(2 x_1^\gamma(z) - z - \gamma B(x_1^\gamma(z)))$
(Section 5.2 `\label{s:FPR-DY}`, Algorithm `\ref{a:DY}`). -/
@[expose] noncomputable def dyX₂ (A₁ A₂ : X → Set X) (B : X → X) (γ : ℝ) (z : X) : X :=
  resolvent A₂ γ ((2 : ℝ) • dyX₁ A₁ γ z - z - γ • B (dyX₁ A₁ γ z))

/-- Definitional unfolding of `dyX₂`. -/
theorem dyX₂_def (A₁ A₂ : X → Set X) (B : X → X) (γ : ℝ) (z : X) :
    dyX₂ A₁ A₂ B γ z = resolvent A₂ γ ((2 : ℝ) • dyX₁ A₁ γ z - z - γ • B (dyX₁ A₁ γ z)) :=
  rfl

/-- Davis–Yin iteration operator
$T^{DY}_{\theta, \gamma}(z) = z - \theta (x_1^\gamma(z) - x_2^\gamma(z))$. -/
@[expose] noncomputable def dyOp (A₁ A₂ : X → Set X) (B : X → X) (θ γ : ℝ) (z : X) : X :=
  z - θ • (dyX₁ A₁ γ z - dyX₂ A₁ A₂ B γ z)

/-- Definitional unfolding of `dyOp`. -/
theorem dyOp_def (A₁ A₂ : X → Set X) (B : X → X) (θ γ : ℝ) (z : X) :
    dyOp A₁ A₂ B θ γ z = z - θ • (dyX₁ A₁ γ z - dyX₂ A₁ A₂ B γ z) :=
  rfl

/-- Fixed-point relocator for the Davis–Yin operator (`\eqref{e:FPR-DY}`):
$\bar{Q}_{\delta \gets \gamma}(z) = \frac{\delta}{\gamma} z +
\bigl(1 - \frac{\delta}{\gamma}\bigr) x_1^\gamma(z)$. -/
@[expose] noncomputable def dyRelocator (A₁ : X → Set X) (δ γ : ℝ) (z : X) : X :=
  (δ / γ) • z + (1 - δ / γ) • dyX₁ A₁ γ z

/-- Definitional unfolding of `dyRelocator`. -/
theorem dyRelocator_def (A₁ : X → Set X) (δ γ : ℝ) (z : X) :
    dyRelocator A₁ δ γ z = (δ / γ) • z + (1 - δ / γ) • dyX₁ A₁ γ z :=
  rfl

/-- Lipschitz constant $\mathcal{L}_{\delta \gets \gamma} = \frac{\delta}{\gamma} +
\left|1 - \frac{\delta}{\gamma}\right|$ for `dyRelocator`. -/
@[expose] noncomputable def dyRelocatorLipConst (δ γ : ℝ) : ℝ :=
  δ / γ + |1 - δ / γ|

/-- Definitional unfolding of `dyRelocatorLipConst`. -/
theorem dyRelocatorLipConst_def (δ γ : ℝ) :
    dyRelocatorLipConst δ γ = δ / γ + |1 - δ / γ| :=
  rfl

/-- Lower bound $1 \le \mathcal{L}_{\delta \gets \gamma}$ for $\delta, \gamma > 0$. -/
theorem one_le_dyRelocatorLipConst {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    1 ≤ dyRelocatorLipConst δ γ := by
  rw [dyRelocatorLipConst_def]
  rcases le_or_gt (δ / γ) 1 with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · have hpos : 0 < δ / γ := div_pos hδ hγ
    rw [abs_of_neg (sub_neg.mpr h)]
    linarith

/-- Excess identity $\mathcal{L}_{\delta \gets \gamma} - 1 =
\frac{2 \max(\delta - \gamma, 0)}{\gamma}$ for $\gamma > 0$. -/
theorem dyRelocatorLipConst_sub_one_eq {δ γ : ℝ} (hγ : 0 < γ) :
    dyRelocatorLipConst δ γ - 1 = 2 * max (δ - γ) 0 / γ := by
  rw [dyRelocatorLipConst_def]
  rcases le_total δ γ with h | h
  · have hdiv : δ / γ ≤ 1 := (div_le_one hγ).mpr h
    rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr hdiv)]
    ring
  · have hdiv : 1 ≤ δ / γ := (one_le_div hγ).mpr h
    rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr hdiv)]
    field_simp [hγ.ne']
    ring

end DavisYinOperators

/-! ### Exact Bridge to `n = 2` Graph Forward-Backward Splitting -/

section GraphBridge

/-- Two-vertex directed graph $0 \twoheadrightarrow 1$ realizing Davis–Yin splitting. -/
@[expose] def dyDigraph : Digraph (Fin 2) where
  Adj i j := (i : ℕ) = 0 ∧ (j : ℕ) = 1

/-- Definitional unfolding of `dyDigraph`. -/
theorem dyDigraph_def : dyDigraph = ⟨fun i j : Fin 2 ↦ (i : ℕ) = 0 ∧ (j : ℕ) = 1⟩ :=
  rfl

/-- Adjacency characterization for `dyDigraph`. -/
@[simp, grind =]
theorem dyDigraph_adj (i j : Fin 2) : dyDigraph.Adj i j ↔ (i : ℕ) = 0 ∧ (j : ℕ) = 1 :=
  Iff.rfl

@[instance_reducible]
private def instDecidableRelDyDigraphAdj : DecidableRel dyDigraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i : ℕ) = 0 ∧ (j : ℕ) = 1))

attribute [local instance] instDecidableRelDyDigraphAdj

/-- Canonical enumeration of the unique arc `(0, 1)` of `dyDigraph`. -/
@[expose] def dyArcEquiv : Fin 1 ≃ {p : Fin 2 × Fin 2 // dyDigraph.Adj p.1 p.2} where
  toFun _ := ⟨(0, 1), ⟨rfl, rfl⟩⟩
  invFun _ := 0
  left_inv i := Fin.ext (by omega)
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hi, hj⟩
    exact Subtype.ext (Prod.ext (Fin.ext hi.symm) (Fin.ext hj.symm))

/-- Evaluation of `dyArcEquiv`. -/
@[simp]
theorem dyArcEquiv_apply (j : Fin 1) : (dyArcEquiv j).1 = (0, 1) :=
  rfl

/-- Causal predecessor map for `dyDigraph`, constantly `0`. -/
@[expose] def dyPred : Fin 2 → Fin 2 := fun _ ↦ 0

/-- Evaluation of `dyPred`. -/
@[simp]
theorem dyPred_apply (i : Fin 2) : dyPred i = 0 :=
  rfl

/-- Causality condition `0 < i → dyPred i < i` on `Fin 2`. -/
theorem dyPred_lt : ∀ i : Fin 2, 0 < (i : ℕ) → (dyPred i : ℕ) < (i : ℕ) :=
  fun _ hi ↦ hi

/-- `dyDigraph` is topologically ordered (`\eqref{e:diG-a1}`). -/
theorem dyDigraph_isOrderedDigraph : IsOrderedDigraph dyDigraph :=
  fun _ _ ⟨hi, hj⟩ ↦ Fin.lt_def.mpr (by omega)

/-- The inclusive underlying simple graph of `dyDigraph` is connected. -/
theorem dyDigraph_connected : dyDigraph.toSimpleGraphInclusive.Connected := by
  have hadj01 : dyDigraph.toSimpleGraphInclusive.Adj 0 1 := ⟨by decide, .inl ⟨rfl, rfl⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact hadj01.reachable
  · exact hadj01.symm.reachable
  · exact SimpleGraph.Reachable.refl 1

private lemma dyDigraph_inDegree_zero : dyDigraph.inDegree 0 = 0 := by
  rw [Digraph.inDegree_eq_card_filter,
    show Finset.univ.filter (fun u : Fin 2 ↦ dyDigraph.Adj u 0) = ∅ by ext u; fin_cases u <;> simp,
    Finset.card_empty]

private lemma dyDigraph_inDegree_one : dyDigraph.inDegree 1 = 1 := by
  rw [Digraph.inDegree_eq_card_filter,
    show Finset.univ.filter (fun u : Fin 2 ↦ dyDigraph.Adj u 1) = {0} by
      ext u; fin_cases u <;> simp,
    Finset.card_singleton]

/-- Vertex `0` of `dyDigraph` has total degree `1`. -/
theorem digraphDegree_dyDigraph_zero : digraphDegree dyDigraph 0 = 1 := by
  have hout : dyDigraph.outDegree 0 = 1 := by
    rw [Digraph.outDegree_eq_card_filter,
      show Finset.univ.filter (fun j : Fin 2 ↦ dyDigraph.Adj 0 j) = {1} by
        ext j; fin_cases j <;> simp, Finset.card_singleton]
  rw [digraphDegree_def, hout, dyDigraph_inDegree_zero]
  norm_num

/-- Vertex `1` of `dyDigraph` has total degree `1`. -/
theorem digraphDegree_dyDigraph_one : digraphDegree dyDigraph 1 = 1 := by
  have hout : dyDigraph.outDegree 1 = 0 := by
    rw [Digraph.outDegree_eq_card_filter,
      show Finset.univ.filter (fun j : Fin 2 ↦ dyDigraph.Adj 1 j) = ∅ by
        ext j; fin_cases j <;> simp, Finset.card_empty]
  rw [digraphDegree_def, hout, dyDigraph_inDegree_one]
  norm_num

/-- Canonical linear isometry equivalence identifying `X` with `PiLp 2 (fun _ : Fin 1 ↦ X)`. -/
@[expose] def dyPiEquiv (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    X ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 1 ↦ X) where
  toFun x := WithLp.toLp 2 (fun _ ↦ x)
  invFun z := z 0
  left_inv _ := rfl
  right_inv z := by
    ext i
    exact congrArg z (Fin.ext (by omega))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `dyPiEquiv`. -/
@[simp]
theorem dyPiEquiv_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x : X) (i : Fin 1) : dyPiEquiv X x i = x :=
  rfl

/-- Inverse evaluation of `dyPiEquiv`. -/
@[simp]
theorem dyPiEquiv_symm_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (z : PiLp 2 (fun _ : Fin 1 ↦ X)) : (dyPiEquiv X).symm z = z 0 :=
  rfl

private lemma dyIncMatrix_apply_zero :
    digraphIncMatrix dyDigraph dyArcEquiv 0 0 = 1 := by
  simp [digraphIncMatrix_apply]

private lemma dyIncMatrix_apply_one :
    digraphIncMatrix dyDigraph dyArcEquiv 1 0 = -1 := by
  simp [digraphIncMatrix_apply]

private lemma dyIncMatrix_transpose_mul_pinv :
    (digraphIncMatrix dyDigraph dyArcEquiv)ᵀ *
      (digraphIncMatrix dyDigraph dyArcEquiv)ᵀ.pinv =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let M := digraphIncMatrix dyDigraph dyArcEquiv
  have h00 : ((Mᵀ * Mᵀ.pinv) * Mᵀ) 0 0 = Mᵀ 0 0 :=
    congrArg (fun A : Matrix (Fin 1) (Fin 2) ℝ ↦ A 0 0) (Matrix.mul_pinv_mul_self Mᵀ)
  rw [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.transpose_apply] at h00
  dsimp only [M] at h00
  rw [dyIncMatrix_apply_zero, mul_one] at h00
  ext i j
  have hi : i = 0 := Fin.ext (by omega)
  have hj : j = 0 := Fin.ext (by omega)
  subst hi hj
  simpa using h00

private lemma dyIncMatrix_pinv_mul :
    (digraphIncMatrix dyDigraph dyArcEquiv).pinv *
      digraphIncMatrix dyDigraph dyArcEquiv =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hpinvT : (digraphIncMatrix dyDigraph dyArcEquiv).pinvᵀ =
      (digraphIncMatrix dyDigraph dyArcEquiv)ᵀ.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.pinv_conjTranspose (digraphIncMatrix dyDigraph dyArcEquiv)).symm
  have hT := congrArg Matrix.transpose dyIncMatrix_transpose_mul_pinv
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, ← hpinvT, Matrix.transpose_one] at hT

private lemma kroneckerActLp_dyIncMatrix {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (z : X) :
    kroneckerActLp (digraphIncMatrix dyDigraph dyArcEquiv) (dyPiEquiv X z) 0 = z ∧
      kroneckerActLp (digraphIncMatrix dyDigraph dyArcEquiv) (dyPiEquiv X z) 1 = -z := by
  constructor
  · rw [kroneckerActLp_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      dyIncMatrix_apply_zero, one_smul]
    rfl
  · rw [kroneckerActLp_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      dyIncMatrix_apply_one, neg_one_smul]
    rfl

private lemma kroneckerActLp_dyIncMatrix_transpose {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x : PiLp 2 (fun _ : Fin 2 ↦ X)) :
    kroneckerActLp (digraphIncMatrix dyDigraph dyArcEquiv)ᵀ x 0 = x 0 - x 1 := by
  rw [kroneckerActLp_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
    dyIncMatrix_apply_zero, dyIncMatrix_apply_one, one_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma opAdd_dyDigraph_eq {X : Type*} [AddCommMonoid X]
    (A₁ A₂ : X → Set X) (B : X → X) :
    opAdd (opSum Finset.univ ![A₁, A₂]) (ofFun fun x ↦ ∑ _ : Fin 1, B x) =
      opAdd (opAdd A₁ A₂) (ofFun B) := by
  have hsumA : opSum Finset.univ ![A₁, A₂] = opAdd A₁ A₂ := by
    funext x; ext w
    simp only [mem_opSum_iff, Finset.mem_univ, forall_true_left, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, mem_opAdd_iff]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ ⟨u 0, hu.1, u 1, hu.2, heq⟩,
      fun ⟨u₀, hu₀, u₁, hu₁, heq⟩ ↦ ⟨![u₀, u₁], ⟨hu₀, hu₁⟩, heq⟩⟩
  have hsumB : (fun x ↦ ∑ _ : Fin 1, B x) = B := by funext x; simp
  rw [hsumA, hsumB]

section OperatorsAndBridge

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Coordinate `0` of the `n = 2` graph forward-backward resolvent equals `dyX₁`. -/
theorem graphFBResolvent_dyDigraph_zero (A₁ A₂ : X → Set X) (B : X → X) (γ : ℝ) (z : X) :
    graphFBResolvent dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B) γ
        (dyPiEquiv X z) 0 =
      dyX₁ A₁ γ z := by
  rw [graphFBResolvent_apply dyDigraph dyDigraph dyDigraph_isOrderedDigraph dyArcEquiv dyPred_lt,
    graphFBResolventStep_def]
  simp only [Fin.val_zero, ↓reduceDIte, Matrix.cons_val_zero, digraphDegree_dyDigraph_zero,
    div_one, inv_one, one_smul, (kroneckerActLp_dyIncMatrix z).1, dyX₁_def]

/-- Coordinate `1` of the `n = 2` graph forward-backward resolvent equals `dyX₂`. -/
theorem graphFBResolvent_dyDigraph_one (A₁ A₂ : X → Set X) (B : X → X) (γ : ℝ) (z : X) :
    graphFBResolvent dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B) γ
        (dyPiEquiv X z) 1 =
      dyX₂ A₁ A₂ B γ z := by
  rw [graphFBResolvent_apply dyDigraph dyDigraph dyDigraph_isOrderedDigraph dyArcEquiv dyPred_lt,
    graphFBResolventStep_def]
  have hf : Finset.univ.filter (fun j : Fin 2 ↦ dyDigraph.Adj j 1) = {0} := by
    ext j; fin_cases j <;> simp
  simp only [Fin.val_one, Nat.one_ne_zero, ↓reduceDIte, Matrix.cons_val_one, Matrix.cons_val_zero,
    digraphDegree_dyDigraph_one, div_one, inv_one, one_smul, hf, Finset.sum_singleton,
    graphFBResolvent_dyDigraph_zero, dyPred_apply, (kroneckerActLp_dyIncMatrix z).2, dyX₂_def]
  congr 2
  abel

/-- Exact identification between `dyOp` and `n = 2` `graphFBOp` under `dyPiEquiv`. -/
theorem dyOp_eq_graphFBOp (A₁ A₂ : X → Set X) (B : X → X) (θ γ : ℝ) (z : X) :
    dyPiEquiv X (dyOp A₁ A₂ B θ γ z) =
      graphFBOp dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B) θ γ
        (dyPiEquiv X z) := by
  ext j
  have hj : j = 0 := Fin.ext (by omega)
  subst hj
  rw [dyPiEquiv_apply, graphFBOp_apply, Fin.sum_univ_two, dyIncMatrix_apply_zero,
    dyIncMatrix_apply_one, one_smul, neg_one_smul, graphFBResolvent_dyDigraph_zero,
    graphFBResolvent_dyDigraph_one, dyPiEquiv_apply, dyOp_def, ← sub_eq_add_neg]

/-- Exact evaluation `graphCocoConstant dyDigraph dyArcEquiv dyPred β = β`. -/
theorem dyCocoConstant_eq (β : ℝ) :
    graphCocoConstant dyDigraph dyArcEquiv dyPred β = β := by
  rw [graphCocoConstant_def, fbCocoConstant_def]
  have hPR : (graphMatrixP 2)ᵀ - graphMatrixR 2 dyPred =
      -(digraphIncMatrix dyDigraph dyArcEquiv)ᵀ := by
    ext i j
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    fin_cases j <;> simp [graphMatrixP_apply, graphMatrixR_apply]
  have hK : ((graphMatrixP 2)ᵀ - graphMatrixR 2 dyPred) *
      (digraphIncMatrix dyDigraph dyArcEquiv)ᵀ.pinv =
      -(1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hPR, Matrix.neg_mul, dyIncMatrix_transpose_mul_pinv]
  have hact_neg : ∀ u : PiLp 2 (fun _ : Fin 1 ↦ ℝ),
      kroneckerActCLM (H := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) u = -u := fun u ↦ by
    ext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    simp [kroneckerActCLM_apply]
  have hnorm : ‖kroneckerActCLM (H := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ))‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [hact_neg u, norm_neg, one_mul]
    · let x₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 1)
      have hx₀ : ‖x₀‖ = 1 := by
        have hsq : ‖x₀‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [x₀]
        nlinarith [norm_nonneg x₀]
      have hle := (kroneckerActCLM (H := ℝ) (-(1 : Matrix (Fin 1) (Fin 1) ℝ))).le_opNorm x₀
      rwa [hact_neg x₀, norm_neg, hx₀, mul_one] at hle
  rw [hK, hnorm, one_pow, mul_one]

/-- Fixed-point characterization of `dyOp`: `z ∈ Fix(dyOp θ γ)` iff `dyX₁ γ z = dyX₂ γ z`. -/
theorem dyOp_mem_fixedPoints_iff (A₁ A₂ : X → Set X) (B : X → X) {θ γ : ℝ} (hθ : 0 < θ)
    {z : X} :
    z ∈ Function.fixedPoints (dyOp A₁ A₂ B θ γ) ↔ dyX₁ A₁ γ z = dyX₂ A₁ A₂ B γ z := by
  rw [Function.mem_fixedPoints_iff, dyOp_def, sub_eq_self, smul_eq_zero, or_iff_right hθ.ne',
    sub_eq_zero]

/-- Fixed-point correspondence between `dyOp` and `n = 2` `graphFBOp`. -/
theorem dyOp_mem_fixedPoints_iff_graphFBOp (A₁ A₂ : X → Set X) (B : X → X) (θ γ : ℝ) (z : X) :
    z ∈ Function.fixedPoints (dyOp A₁ A₂ B θ γ) ↔
      dyPiEquiv X z ∈
        Function.fixedPoints
          (graphFBOp dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B) θ γ) := by
  rw [Function.mem_fixedPoints_iff, Function.mem_fixedPoints_iff, ← dyOp_eq_graphFBOp]
  exact (dyPiEquiv X).injective.eq_iff.symm

/-- On fixed points of `dyOp`, `dyRelocator` coincides with `graphRelocator` under `dyPiEquiv`. -/
theorem dyRelocator_eq_graphRelocator_on_fixedPoints
    (A₁ A₂ : X → Set X) (B : X → X) {θ δ γ : ℝ} (hθ : 0 < θ) {z : X}
    (hz : z ∈ Function.fixedPoints (dyOp A₁ A₂ B θ γ)) :
    dyPiEquiv X (dyRelocator A₁ δ γ z) =
      graphRelocator dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B) δ γ
        (dyPiEquiv X z) := by
  have hz_graph := (dyOp_mem_fixedPoints_iff_graphFBOp A₁ A₂ B θ γ z).mp hz
  obtain ⟨xBar, hxBar, heT⟩ := graphEMapTilde_eq_of_mem_fixedPoints dyDigraph_isOrderedDigraph
    le_rfl dyDigraph_connected dyArcEquiv dyPred_lt ![A₁, A₂] (fun _ ↦ B) hθ hz_graph
  have hxBar_eq : xBar = dyX₁ A₁ γ z := by
    rw [← hxBar 0, graphFBResolvent_dyDigraph_zero]
  have he_eq : graphEMapTilde dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B) γ
      (dyPiEquiv X z) =
      kroneckerActLp (digraphIncMatrix dyDigraph dyArcEquiv) (dyPiEquiv X xBar) := by
    ext i
    rw [heT i]
    fin_cases i
    · change (digraphDegree dyDigraph 0 - 2 * (dyDigraph.inDegree 0 : ℝ)) • xBar =
        kroneckerActLp (digraphIncMatrix dyDigraph dyArcEquiv) (dyPiEquiv X xBar) 0
      rw [digraphDegree_dyDigraph_zero, dyDigraph_inDegree_zero, Nat.cast_zero, mul_zero,
        sub_zero, one_smul, (kroneckerActLp_dyIncMatrix xBar).1]
    · change (digraphDegree dyDigraph 1 - 2 * (dyDigraph.inDegree 1 : ℝ)) • xBar =
        kroneckerActLp (digraphIncMatrix dyDigraph dyArcEquiv) (dyPiEquiv X xBar) 1
      rw [digraphDegree_dyDigraph_one, dyDigraph_inDegree_one, Nat.cast_one, mul_one,
        show (1 : ℝ) - 2 = -1 by ring, neg_one_smul, (kroneckerActLp_dyIncMatrix xBar).2]
  rw [graphRelocator_def, he_eq, ← kroneckerActLp_mul, dyIncMatrix_pinv_mul, kroneckerActLp_one,
    hxBar_eq, dyRelocator_def, map_add, map_smul, map_smul]

/-- Conical `(2 * θ / (4 - γ * β))`-averagedness of `dyOp ... θ γ` when `γ * β < 4`. -/
theorem dyOp_isConicallyAveraged [CompleteSpace X]
    {A₁ A₂ : X → Set X} {B : X → X} {β θ γ : ℝ}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    (hβ : 0 < β) (hB : IsCocoercive β⁻¹ B) (hθ : 0 < θ) (hγ : 0 < γ) (hγβ : γ * β < 4) :
    IsConicallyAveraged (2 * θ / (4 - γ * β)) (dyOp A₁ A₂ B θ γ) := by
  have hγμ : γ * graphCocoConstant dyDigraph dyArcEquiv dyPred β < 4 := by
    simpa only [dyCocoConstant_eq] using hγβ
  have hca := graphFBOp_isConicallyAveraged (n := 2) (A := ![A₁, A₂]) le_rfl
    dyDigraph_isOrderedDigraph le_rfl dyDigraph_connected dyArcEquiv dyPred_lt
    (Fin.forall_fin_two.mpr ⟨hA₁, hA₂⟩) hβ (fun _ ↦ hB) hθ hγ hγμ
  rw [dyCocoConstant_eq] at hca
  refine ⟨hca.1, fun z w ↦ ?_⟩
  have hineq := hca.2 (dyPiEquiv X z) (dyPiEquiv X w)
  simp only [← dyOp_eq_graphFBOp, ← map_sub, (dyPiEquiv X).norm_map] at hineq
  exact hineq

/-- Fixed points of `dyOp` exist if and only if $\mathrm{zer}(A_1 + A_2 + B) \neq \varnothing$. -/
theorem nonempty_fixedPoints_dyOp_iff_nonempty_zeroSet [CompleteSpace X]
    {A₁ A₂ : X → Set X} (B : X → X) (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    {θ γ : ℝ} (hθ : 0 < θ) (hγ : 0 < γ) :
    (Function.fixedPoints (dyOp A₁ A₂ B θ γ)).Nonempty ↔
      (zeroSet (opAdd (opAdd A₁ A₂) (ofFun B))).Nonempty := by
  have heq : (Function.fixedPoints (dyOp A₁ A₂ B θ γ)).Nonempty ↔
      (Function.fixedPoints
        (graphFBOp dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B) θ γ)).Nonempty :=
    ⟨fun ⟨z, hz⟩ ↦ ⟨dyPiEquiv X z, (dyOp_mem_fixedPoints_iff_graphFBOp A₁ A₂ B θ γ z).mp hz⟩,
      fun ⟨u, hu⟩ ↦ ⟨(dyPiEquiv X).symm u, by
        rw [dyOp_mem_fixedPoints_iff_graphFBOp, (dyPiEquiv X).apply_symm_apply]
        exact hu⟩⟩
  rw [heq, ← opAdd_dyDigraph_eq A₁ A₂ B]
  exact nonempty_fixedPoints_graphFBOp_iff_nonempty_zeroSet (n := 2) le_rfl
    dyDigraph_isOrderedDigraph le_rfl dyDigraph_connected dyArcEquiv dyPred_lt
    (Fin.forall_fin_two.mpr ⟨hA₁, hA₂⟩) hθ hγ

/-- Global Lipschitz bound for `dyRelocator` with constant `dyRelocatorLipConst`. -/
theorem dyRelocator_norm_sub_le [CompleteSpace X] {A₁ : X → Set X} (hA₁ : IsMaximalMonotone A₁)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (z w : X) :
    ‖dyRelocator A₁ δ γ z - dyRelocator A₁ δ γ w‖ ≤ dyRelocatorLipConst δ γ * ‖z - w‖ := by
  have hres : ‖dyX₁ A₁ γ z - dyX₁ A₁ γ w‖ ≤ ‖z - w‖ := by
    have hlip := (hA₁.isFirmlyNonexpansive_resolvent hγ).lipschitzWith_one
    simpa [dyX₁_def, dist_eq_norm] using hlip.dist_le_mul z w
  have hdiff : dyRelocator A₁ δ γ z - dyRelocator A₁ δ γ w =
      (δ / γ) • (z - w) + (1 - δ / γ) • (dyX₁ A₁ γ z - dyX₁ A₁ γ w) := by
    rw [dyRelocator_def, dyRelocator_def, smul_sub, smul_sub]
    abel
  rw [hdiff, dyRelocatorLipConst_def]
  calc ‖(δ / γ) • (z - w) + (1 - δ / γ) • (dyX₁ A₁ γ z - dyX₁ A₁ γ w)‖
      ≤ ‖(δ / γ) • (z - w)‖ + ‖(1 - δ / γ) • (dyX₁ A₁ γ z - dyX₁ A₁ γ w)‖ := norm_add_le _ _
    _ = (δ / γ) * ‖z - w‖ + |1 - δ / γ| * ‖dyX₁ A₁ γ z - dyX₁ A₁ γ w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hγ.le), Real.norm_eq_abs]
    _ ≤ (δ / γ) * ‖z - w‖ + |1 - δ / γ| * ‖z - w‖ := by gcongr
    _ = (δ / γ + |1 - δ / γ|) * ‖z - w‖ := by ring

/-- `dyRelocator` defines a fixed-point relocator for `dyOp` on any `Γ ⊆ (0, ∞)` with Lipschitz
constants `dyRelocatorLipConst`. -/
theorem dyRelocator_isFixedPointRelocator [CompleteSpace X]
    {A₁ A₂ : X → Set X} (B : X → X) (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    {θ : ℝ} {Γ : Set ℝ} (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ (fun γ ↦ dyOp A₁ A₂ B θ γ) (dyRelocator A₁)
      dyRelocatorLipConst := by
  have hfix_prop : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ z ∈ Function.fixedPoints (dyOp A₁ A₂ B θ γ),
      dyRelocator A₁ δ γ z ∈ Function.fixedPoints (dyOp A₁ A₂ B θ δ) ∧
        dyX₁ A₁ δ (dyRelocator A₁ δ γ z) = dyX₁ A₁ γ z := by
    intro γ hγ δ hδ z hz
    have hγ_pos : 0 < γ := hΓ hγ
    have hδ_pos : 0 < δ := hΓ hδ
    have hx_eq : dyX₁ A₁ γ z = dyX₂ A₁ A₂ B γ z :=
      (dyOp_mem_fixedPoints_iff A₁ A₂ B hθ).mp hz
    set xBar : X := dyX₁ A₁ γ z
    have hx₁ : dyX₁ A₁ δ (dyRelocator A₁ δ γ z) = xBar := by
      rw [dyX₁_def, dyRelocator_def, dyX₁_def]
      exact hA₁.resolvent_relocate hδ_pos hγ_pos z
    have harg : (2 : ℝ) • dyX₁ A₁ δ (dyRelocator A₁ δ γ z) - dyRelocator A₁ δ γ z -
          δ • B (dyX₁ A₁ δ (dyRelocator A₁ δ γ z)) =
        (δ / γ) • ((2 : ℝ) • xBar - z - γ • B xBar) + (1 - δ / γ) • xBar := by
      rw [hx₁, dyRelocator_def, show δ • B xBar = (δ / γ) • (γ • B xBar) by
        rw [smul_smul, div_mul_cancel₀ _ hγ_pos.ne']]
      module
    have hx₂_eq : resolvent A₂ γ ((2 : ℝ) • xBar - z - γ • B xBar) = xBar := by
      simpa [dyX₂_def] using hx_eq.symm
    have hx₂ : dyX₂ A₁ A₂ B δ (dyRelocator A₁ δ γ z) = xBar := by
      rw [dyX₂_def, harg]
      have hrel := hA₂.resolvent_relocate hδ_pos hγ_pos ((2 : ℝ) • xBar - z - γ • B xBar)
      rwa [hx₂_eq] at hrel
    exact ⟨(dyOp_mem_fixedPoints_iff A₁ A₂ B hθ).mpr (hx₁.trans hx₂.symm), hx₁⟩
  have hcomp : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ,
      ∀ z ∈ Function.fixedPoints (dyOp A₁ A₂ B θ γ),
        dyRelocator A₁ ε δ (dyRelocator A₁ δ γ z) = dyRelocator A₁ ε γ z := by
    intro γ hγ δ hδ ε _ z hz
    have hδ_pos : 0 < δ := hΓ hδ
    rw [dyRelocator_def, (hfix_prop γ hγ δ hδ z hz).2, dyRelocator_def, dyRelocator_def,
      smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
      show (ε / δ) * (δ / γ) = ε / γ by field_simp [hδ_pos.ne'],
      show (ε / δ) * (1 - δ / γ) + (1 - ε / δ) = 1 - ε / γ by field_simp [hδ_pos.ne']; ring]
  have hself : ∀ γ ∈ Γ, ∀ z ∈ Function.fixedPoints (dyOp A₁ A₂ B θ γ),
      dyRelocator A₁ γ γ z = z := fun γ hγ z _ ↦ by
    rw [dyRelocator_def, div_self (hΓ hγ).ne', one_smul, sub_self, zero_smul, add_zero]
  refine ⟨fun γ hγ δ hδ ↦ ⟨fun z hz ↦ (hfix_prop γ hγ δ hδ z hz).1, ?_, ?_⟩, ?_, hcomp, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hback := congrArg (dyRelocator A₁ γ δ) hEq
    rwa [hcomp γ hγ δ hδ γ hγ z₁ hz₁, hcomp γ hγ δ hδ γ hγ z₂ hz₂,
      hself γ hγ z₁ hz₁, hself γ hγ z₂ hz₂] at hback
  · intro y hy
    exact ⟨dyRelocator A₁ γ δ y, (hfix_prop δ hδ γ hγ y hy).1,
      (hcomp δ hδ γ hγ δ hδ y hy).trans (hself δ hδ y hy)⟩
  · intro γ _ z _
    exact (by fun_prop :
      Continuous fun δ : ℝ ↦ (δ / γ) • z + (1 - δ / γ) • dyX₁ A₁ γ z).continuousOn
  · intro γ hγ δ hδ
    exact ⟨one_le_dyRelocatorLipConst (hΓ hδ) (hΓ hγ), fun z w ↦
      dyRelocator_norm_sub_le hA₁ (hΓ hδ) (hΓ hγ) z w⟩

end OperatorsAndBridge

end GraphBridge

/-! ### Algorithm 1: Relocated Davis–Yin Iteration -/

section AlgorithmOne

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Coupled state `(z_k, x_k, y_k, w_k)` generated by Algorithm `\ref{a:DY}`. -/
@[expose] noncomputable def dyAlgoState (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) :
    ℕ → X × X × X × X
  | 0 =>
      let x₀ := resolvent A₁ (γ 0) z₀
      let y₀ := resolvent A₂ (γ 0) ((2 : ℝ) • x₀ - z₀ - γ 0 • B x₀)
      let w₀ := z₀ + (lam 0 * θ 0) • (y₀ - x₀)
      (z₀, x₀, y₀, w₀)
  | k + 1 =>
      let wPrev := (dyAlgoState A₁ A₂ B θ γ lam z₀ k).2.2.2
      let xNext := resolvent A₁ (γ k) wPrev
      let zNext := (γ (k + 1) / γ k) • wPrev + (1 - γ (k + 1) / γ k) • xNext
      let yNext := resolvent A₂ (γ (k + 1)) ((2 : ℝ) • xNext - zNext - γ (k + 1) • B xNext)
      let wNext := zNext + (lam (k + 1) * θ (k + 1)) • (yNext - xNext)
      (zNext, xNext, yNext, wNext)

/-- Governing sequence `(z_k)` of Algorithm `\ref{a:DY}`. -/
@[expose]
noncomputable def dyAlgoZ (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    X :=
  (dyAlgoState A₁ A₂ B θ γ lam z₀ k).1

/-- Definitional unfolding of `dyAlgoZ`. -/
theorem dyAlgoZ_def (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    dyAlgoZ A₁ A₂ B θ γ lam z₀ k = (dyAlgoState A₁ A₂ B θ γ lam z₀ k).1 :=
  rfl

/-- Primal first-operator sequence `(x_k)` of Algorithm `\ref{a:DY}`. -/
@[expose]
noncomputable def dyAlgoX (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    X :=
  (dyAlgoState A₁ A₂ B θ γ lam z₀ k).2.1

/-- Definitional unfolding of `dyAlgoX`. -/
theorem dyAlgoX_def (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    dyAlgoX A₁ A₂ B θ γ lam z₀ k = (dyAlgoState A₁ A₂ B θ γ lam z₀ k).2.1 :=
  rfl

/-- Primal second-operator sequence `(y_k)` of Algorithm `\ref{a:DY}`. -/
@[expose]
noncomputable def dyAlgoY (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    X :=
  (dyAlgoState A₁ A₂ B θ γ lam z₀ k).2.2.1

/-- Definitional unfolding of `dyAlgoY`. -/
theorem dyAlgoY_def (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    dyAlgoY A₁ A₂ B θ γ lam z₀ k = (dyAlgoState A₁ A₂ B θ γ lam z₀ k).2.2.1 :=
  rfl

/-- Intermediate relaxed sequence `(w_k)` of Algorithm `\ref{a:DY}`. -/
@[expose]
noncomputable def dyAlgoW (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    X :=
  (dyAlgoState A₁ A₂ B θ γ lam z₀ k).2.2.2

/-- Definitional unfolding of `dyAlgoW`. -/
theorem dyAlgoW_def (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    dyAlgoW A₁ A₂ B θ γ lam z₀ k = (dyAlgoState A₁ A₂ B θ γ lam z₀ k).2.2.2 :=
  rfl

/-- Initial value `z_0` in Algorithm `\ref{a:DY}`. -/
@[simp, grind =]
theorem dyAlgoZ_zero (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) :
    dyAlgoZ A₁ A₂ B θ γ lam z₀ 0 = z₀ :=
  rfl

/-- Initial resolvent step `x_0 = J_{γ_0 A_1}(z_0)` in Algorithm `\ref{a:DY}`. -/
@[simp, grind =]
theorem dyAlgoX_zero (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) :
    dyAlgoX A₁ A₂ B θ γ lam z₀ 0 = resolvent A₁ (γ 0) z₀ :=
  rfl

/-- Initial step `y_0 = J_{γ_0 A_2}(2 x_0 - z_0 - γ_0 B x_0)` in Algorithm `\ref{a:DY}`. -/
@[simp, grind =]
theorem dyAlgoY_zero (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) :
    dyAlgoY A₁ A₂ B θ γ lam z₀ 0 =
      resolvent A₂ (γ 0)
        ((2 : ℝ) • dyAlgoX A₁ A₂ B θ γ lam z₀ 0 - z₀ - γ 0 • B (dyAlgoX A₁ A₂ B θ γ lam z₀ 0)) :=
  rfl

/-- Initial step `w_0 = z_0 + λ_0 θ_0 (y_0 - x_0)` in Algorithm `\ref{a:DY}`. -/
@[simp, grind =]
theorem dyAlgoW_zero (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) :
    dyAlgoW A₁ A₂ B θ γ lam z₀ 0 =
      z₀ + (lam 0 * θ 0) • (dyAlgoY A₁ A₂ B θ γ lam z₀ 0 - dyAlgoX A₁ A₂ B θ γ lam z₀ 0) :=
  rfl

/-- Inductive update `x_{k+1} = J_{γ_k A_1}(w_k)` in Algorithm `\ref{a:DY}`. -/
@[simp, grind =]
theorem dyAlgoX_succ (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    dyAlgoX A₁ A₂ B θ γ lam z₀ (k + 1) =
      resolvent A₁ (γ k) (dyAlgoW A₁ A₂ B θ γ lam z₀ k) :=
  rfl

/-- Inductive update `z_{k+1} = (γ_{k+1}/γ_k) w_k + (1 - γ_{k+1}/γ_k) x_{k+1}` in Algorithm
`\ref{a:DY}`. -/
@[simp, grind =]
theorem dyAlgoZ_succ (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    dyAlgoZ A₁ A₂ B θ γ lam z₀ (k + 1) =
      (γ (k + 1) / γ k) • dyAlgoW A₁ A₂ B θ γ lam z₀ k +
        (1 - γ (k + 1) / γ k) • dyAlgoX A₁ A₂ B θ γ lam z₀ (k + 1) :=
  rfl

/-- Inductive update `y_{k+1} = J_{γ_{k+1} A_2}(2 x_{k+1} - z_{k+1} - γ_{k+1} B x_{k+1})` in
Algorithm `\ref{a:DY}`. -/
@[simp, grind =]
theorem dyAlgoY_succ (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    dyAlgoY A₁ A₂ B θ γ lam z₀ (k + 1) =
      resolvent A₂ (γ (k + 1))
        ((2 : ℝ) • dyAlgoX A₁ A₂ B θ γ lam z₀ (k + 1) - dyAlgoZ A₁ A₂ B θ γ lam z₀ (k + 1) -
          γ (k + 1) • B (dyAlgoX A₁ A₂ B θ γ lam z₀ (k + 1))) :=
  rfl

/-- Inductive update `w_{k+1} = z_{k+1} + λ_{k+1} θ_{k+1} (y_{k+1} - x_{k+1})` in Algorithm
`\ref{a:DY}`. -/
@[simp, grind =]
theorem dyAlgoW_succ (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    dyAlgoW A₁ A₂ B θ γ lam z₀ (k + 1) =
      dyAlgoZ A₁ A₂ B θ γ lam z₀ (k + 1) +
        (lam (k + 1) * θ (k + 1)) •
          (dyAlgoY A₁ A₂ B θ γ lam z₀ (k + 1) - dyAlgoX A₁ A₂ B θ γ lam z₀ (k + 1)) :=
  rfl

/-- By resolvent relocation, `dyAlgoX ... k = dyX₁ A₁ (γ k) (dyAlgoZ ... k)` for all `k`. -/
theorem dyAlgoX_eq_dyX₁ [CompleteSpace X] {A₁ : X → Set X} (A₂ : X → Set X) (B : X → X)
    (hA₁ : IsMaximalMonotone A₁) {θ γ lam : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (z₀ : X) (k : ℕ) :
    dyAlgoX A₁ A₂ B θ γ lam z₀ k = dyX₁ A₁ (γ k) (dyAlgoZ A₁ A₂ B θ γ lam z₀ k) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [dyX₁_def, dyAlgoZ_succ, dyAlgoX_succ]
    exact (hA₁.resolvent_relocate (hγ_pos (k + 1)) (hγ_pos k) _).symm

/-- `dyAlgoY ... k = dyX₂ A₁ A₂ B (γ k) (dyAlgoZ ... k)` for all `k`. -/
theorem dyAlgoY_eq_dyX₂ [CompleteSpace X] {A₁ : X → Set X} (A₂ : X → Set X) (B : X → X)
    (hA₁ : IsMaximalMonotone A₁) {θ γ lam : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (z₀ : X) (k : ℕ) :
    dyAlgoY A₁ A₂ B θ γ lam z₀ k = dyX₂ A₁ A₂ B (γ k) (dyAlgoZ A₁ A₂ B θ γ lam z₀ k) := by
  cases k with
  | zero => rw [dyAlgoY_zero, dyX₂_def, dyAlgoZ_zero, dyAlgoX_zero, dyX₁_def]
  | succ k => rw [dyAlgoY_succ, dyX₂_def, dyAlgoX_eq_dyX₁ A₂ B hA₁ hγ_pos]

/-- `dyAlgoZ ... (k + 1) = dyRelocator A₁ (γ (k + 1)) (γ k) (dyAlgoW ... k)`. -/
theorem dyAlgoZ_succ_eq_dyRelocator (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X)
    (k : ℕ) :
    dyAlgoZ A₁ A₂ B θ γ lam z₀ (k + 1) =
      dyRelocator A₁ (γ (k + 1)) (γ k) (dyAlgoW A₁ A₂ B θ γ lam z₀ k) := by
  rw [dyAlgoZ_succ, dyAlgoX_succ, dyRelocator_def, dyX₁_def]

private lemma dyAlgoW_eq (A₁ A₂ : X → Set X) (B : X → X) (θ γ lam : ℕ → ℝ) (z₀ : X) (k : ℕ) :
    dyAlgoW A₁ A₂ B θ γ lam z₀ k =
      dyAlgoZ A₁ A₂ B θ γ lam z₀ k + (lam k * θ k) •
        (dyAlgoY A₁ A₂ B θ γ lam z₀ k - dyAlgoX A₁ A₂ B θ γ lam z₀ k) := by
  cases k with
  | zero => rfl
  | succ r => exact dyAlgoW_succ A₁ A₂ B θ γ lam z₀ r

private lemma dyPiEquiv_dyAlgoW_eq_step [CompleteSpace X] {A₁ : X → Set X} (A₂ : X → Set X)
    (B : X → X) (hA₁ : IsMaximalMonotone A₁) {θ γ lam : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (z₀ : X)
    (k : ℕ) :
    dyPiEquiv X (dyAlgoW A₁ A₂ B θ γ lam z₀ k) =
      graphIterStepW dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B) (θ k) (γ k)
        (lam k) (dyPiEquiv X (dyAlgoZ A₁ A₂ B θ γ lam z₀ k)) := by
  ext j
  have hj : j = 0 := Fin.ext (by omega)
  subst hj
  rw [graphIterStepW_def, PiLp.sub_apply, PiLp.smul_apply, kroneckerActLp_dyIncMatrix_transpose,
    graphFBResolvent_dyDigraph_zero, graphFBResolvent_dyDigraph_one,
    ← dyAlgoX_eq_dyX₁ A₂ B hA₁ hγ_pos, ← dyAlgoY_eq_dyX₂ A₂ B hA₁ hγ_pos,
    dyPiEquiv_apply, dyPiEquiv_apply, dyAlgoW_eq]
  module

/-- Exact equivalence between `dyAlgoZ` and the `n = 2` graph iteration `graphIterZ`. -/
theorem dyPiEquiv_dyAlgoZ_eq_graphIterZ [CompleteSpace X] {A₁ : X → Set X} (A₂ : X → Set X)
    (B : X → X) (hA₁ : IsMaximalMonotone A₁) {θ γ lam : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (z₀ : X)
    (k : ℕ) :
    dyPiEquiv X (dyAlgoZ A₁ A₂ B θ γ lam z₀ k) =
      graphIterZ dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B)
        (fun δ γ' u ↦ dyPiEquiv X (dyRelocator A₁ δ γ' ((dyPiEquiv X).symm u)))
        θ γ lam (dyPiEquiv X z₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dyAlgoZ_succ_eq_dyRelocator, graphIterZ_succ, ← ih,
      ← dyPiEquiv_dyAlgoW_eq_step A₂ B hA₁ hγ_pos, (dyPiEquiv X).symm_apply_apply]

/-- Exact equivalence between `dyAlgoW` and `graphIterW` under `dyPiEquiv`. -/
theorem dyPiEquiv_dyAlgoW_eq_graphIterW [CompleteSpace X] {A₁ : X → Set X} (A₂ : X → Set X)
    (B : X → X) (hA₁ : IsMaximalMonotone A₁) {θ γ lam : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (z₀ : X)
    (k : ℕ) :
    dyPiEquiv X (dyAlgoW A₁ A₂ B θ γ lam z₀ k) =
      graphIterW dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B)
        (fun δ γ' u ↦ dyPiEquiv X (dyRelocator A₁ δ γ' ((dyPiEquiv X).symm u)))
        θ γ lam (dyPiEquiv X z₀) k := by
  rw [graphIterW_def, ← dyPiEquiv_dyAlgoZ_eq_graphIterZ A₂ B hA₁ hγ_pos,
    dyPiEquiv_dyAlgoW_eq_step A₂ B hA₁ hγ_pos]

/-- Coordinate `0` of `graphIterX` equals `dyAlgoX`. -/
theorem graphIterX_dyDigraph_zero [CompleteSpace X] {A₁ : X → Set X} (A₂ : X → Set X) (B : X → X)
    (hA₁ : IsMaximalMonotone A₁) {θ γ lam : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (z₀ : X) (k : ℕ) :
    graphIterX dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B)
        (fun δ γ' u ↦ dyPiEquiv X (dyRelocator A₁ δ γ' ((dyPiEquiv X).symm u)))
        θ γ lam (dyPiEquiv X z₀) k 0 =
      dyAlgoX A₁ A₂ B θ γ lam z₀ k := by
  rw [graphIterX_def, ← dyPiEquiv_dyAlgoZ_eq_graphIterZ A₂ B hA₁ hγ_pos,
    graphFBResolvent_dyDigraph_zero, ← dyAlgoX_eq_dyX₁ A₂ B hA₁ hγ_pos]

/-- Coordinate `1` of `graphIterX` equals `dyAlgoY`. -/
theorem graphIterX_dyDigraph_one [CompleteSpace X] {A₁ : X → Set X} (A₂ : X → Set X) (B : X → X)
    (hA₁ : IsMaximalMonotone A₁) {θ γ lam : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (z₀ : X) (k : ℕ) :
    graphIterX dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B)
        (fun δ γ' u ↦ dyPiEquiv X (dyRelocator A₁ δ γ' ((dyPiEquiv X).symm u)))
        θ γ lam (dyPiEquiv X z₀) k 1 =
      dyAlgoY A₁ A₂ B θ γ lam z₀ k := by
  rw [graphIterX_def, ← dyPiEquiv_dyAlgoZ_eq_graphIterZ A₂ B hA₁ hγ_pos,
    graphFBResolvent_dyDigraph_one, ← dyAlgoY_eq_dyX₂ A₂ B hA₁ hγ_pos]

end AlgorithmOne

/-! ### Convergence of the Relocated Davis–Yin Method -/

section Convergence

/-- Any real sequence bounded in `[θMin, θMax]` has finite `liminf` lying in `[θMin, θMax]`. -/
theorem toReal_liminf_mem_Icc {θ : ℕ → ℝ} {θMin θMax : ℝ}
    (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax) :
    (Filter.liminf (fun k ↦ ((θ k : ℝ) : EReal)) atTop).toReal ∈ Set.Icc θMin θMax := by
  have hlo : (θMin : EReal) ≤ Filter.liminf (fun k ↦ ((θ k : ℝ) : EReal)) atTop :=
    Filter.le_liminf_of_le ⟨⊤, by simp⟩
      (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hθ_bounds k).1)
  have hhi : Filter.liminf (fun k ↦ ((θ k : ℝ) : EReal)) atTop ≤ (θMax : EReal) :=
    (Filter.liminf_le_liminf
      (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hθ_bounds k).2)).trans_eq
      (Filter.liminf_const _)
  have htop : Filter.liminf (fun k ↦ ((θ k : ℝ) : EReal)) atTop ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hhi (EReal.coe_lt_top θMax))
  have hbot : Filter.liminf (fun k ↦ ((θ k : ℝ) : EReal)) atTop ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe θMin) hlo)
  have heq := EReal.coe_toReal htop hbot
  exact ⟨EReal.coe_le_coe_iff.mp (heq.symm ▸ hlo), EReal.coe_le_coe_iff.mp (heq.symm ▸ hhi)⟩

/-- If `0 < θMin ≤ θ k ≤ θMax`, then `(Filter.liminf (fun k ↦ (θ k : EReal)) atTop).toReal > 0`.
-/
theorem pos_toReal_liminf_of_bounds {θ : ℕ → ℝ} {θMin θMax : ℝ}
    (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax) :
    0 < (Filter.liminf (fun k ↦ ((θ k : ℝ) : EReal)) atTop).toReal :=
  lt_of_lt_of_le hθMin (toReal_liminf_mem_Icc hθ_bounds).1

private lemma summable_dyRelocatorLipConst_sub_one {γ : ℕ → ℝ} {γBar : ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγBar_pos : 0 < γBar) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hpos : Summable (fun k ↦ max (γ (k + 1) - γ k) 0)) :
    Summable (fun k ↦ dyRelocatorLipConst (γ (k + 1)) (γ k) - 1) := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hγ_lim).1 (γBar / 2) (half_lt_self hγBar_pos))
  have htail : Summable (fun k ↦ dyRelocatorLipConst (γ (k + K₀ + 1)) (γ (k + K₀)) - 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr
      (one_le_dyRelocatorLipConst (hγ_pos _) (hγ_pos _))) (fun k ↦ ?_)
      (((summable_nat_add_iff K₀).mpr hpos).mul_left (4 / γBar))
    rw [dyRelocatorLipConst_sub_one_eq (hγ_pos (k + K₀))]
    have hlow : γBar / 2 < γ (k + K₀) := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    have hmax_nn : 0 ≤ max (γ (k + K₀ + 1) - γ (k + K₀)) 0 := le_max_right _ _
    calc 2 * max (γ (k + K₀ + 1) - γ (k + K₀)) 0 / γ (k + K₀)
        ≤ 2 * max (γ (k + K₀ + 1) - γ (k + K₀)) 0 / (γBar / 2) :=
          div_le_div_of_nonneg_left (mul_nonneg zero_le_two hmax_nn) (half_pos hγBar_pos) hlow.le
      _ = (4 / γBar) * max (γ (k + K₀ + 1) - γ (k + K₀)) 0 := by ring
  exact (summable_nat_add_iff K₀).mp
    (by simpa only [Nat.add_right_comm] using htail)

private lemma isFixedPointRelocator_dyPiEquiv {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {A₁ A₂ : X → Set X} (B : X → X)
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    {θ : ℝ} {Γ : Set ℝ} (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ
      (fun δ ↦ graphFBOp dyDigraph dyDigraph dyArcEquiv dyPred ![A₁, A₂] (fun _ ↦ B) θ δ)
      (fun δ γ u ↦ dyPiEquiv X (dyRelocator A₁ δ γ ((dyPiEquiv X).symm u)))
      dyRelocatorLipConst := by
  have hQ := dyRelocator_isFixedPointRelocator B hA₁ hA₂ hθ hΓ
  let e := dyPiEquiv X
  let Q := fun δ γ u ↦ e (dyRelocator A₁ δ γ (e.symm u))
  refine ⟨fun γ hγ δ hδ ↦ ?_, fun γ hγ u hu ↦ ?_, fun γ hγ δ hδ ε hε u hu ↦ ?_,
      fun γ hγ δ hδ ↦ ⟨hQ.one_le_lip hγ hδ, fun u v ↦ ?_⟩⟩
  · have hb := hQ.bijOn hγ hδ
    refine ⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ hEq ↦ ?_, fun v hv ↦ ?_⟩
    · rw [← e.apply_symm_apply u, ← dyOp_mem_fixedPoints_iff_graphFBOp] at hu
      exact (dyOp_mem_fixedPoints_iff_graphFBOp A₁ A₂ B θ δ _).mp (hb.mapsTo hu)
    · rw [← e.apply_symm_apply u₁, ← dyOp_mem_fixedPoints_iff_graphFBOp] at hu₁
      rw [← e.apply_symm_apply u₂, ← dyOp_mem_fixedPoints_iff_graphFBOp] at hu₂
      exact e.symm.injective (hb.injOn hu₁ hu₂ (e.injective hEq))
    · rw [← e.apply_symm_apply v, ← dyOp_mem_fixedPoints_iff_graphFBOp] at hv
      obtain ⟨x, hx, hfx⟩ := hb.surjOn hv
      refine ⟨e x, (dyOp_mem_fixedPoints_iff_graphFBOp A₁ A₂ B θ γ x).mp hx, ?_⟩
      dsimp only [Q]
      rw [e.symm_apply_apply, hfx, e.apply_symm_apply]
  · rw [← e.apply_symm_apply u, ← dyOp_mem_fixedPoints_iff_graphFBOp] at hu
    exact e.continuous.comp_continuousOn (hQ.continuousOn hγ hu)
  · rw [← e.apply_symm_apply u, ← dyOp_mem_fixedPoints_iff_graphFBOp] at hu
    dsimp only [Q]
    rw [e.symm_apply_apply]
    exact congrArg e (hQ.comp_eq hγ hδ hε hu)
  · dsimp only [Q, e]
    rw [← map_sub, (dyPiEquiv X).norm_map, ← (dyPiEquiv X).symm.norm_map (u - v), map_sub]
    exact hQ.norm_sub_le hγ hδ ((dyPiEquiv X).symm u) ((dyPiEquiv X).symm v)

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Sharp convergence theorem for the relocated Davis–Yin method** under the optimal stepsize
bound $\Gamma \subseteq (0, 4/\beta)$ and $\liminf_k (4 - \beta \gamma_k - 2 \lambda_k \theta_k)
> 0$. -/
theorem dyIter_convergence_sharp [CompleteSpace X]
    {A₁ A₂ : X → Set X} {B : X → X} {β : ℝ}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    (hβ : 0 < β) (hB : IsCocoercive β⁻¹ B)
    (hzer : (zeroSet (opAdd (opAdd A₁ A₂) (ofFun B))).Nonempty)
    {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ioo 0 (4 / β))
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : X) {θMin θMax lamMin : ℝ}
    (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - β * γ k - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : X,
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (dyOp A₁ A₂ B θBar γBar)) ∧
      zBar ∈ Function.fixedPoints
        (dyOp A₁ A₂ B ((Filter.liminf (fun k ↦ ((θ k : ℝ) : EReal)) atTop).toReal) γBar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (dyAlgoZ A₁ A₂ B θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ X zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (dyAlgoW A₁ A₂ B θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ X zBar)) ∧
      (let xBar := dyX₁ A₁ γBar zBar;
        xBar ∈ zeroSet (opAdd (opAdd A₁ A₂) (ofFun B)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ X (dyAlgoX A₁ A₂ B θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ X xBar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ X (dyAlgoY A₁ A₂ B θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ X xBar))) := by
  have hΓ_pos : ∀ δ ∈ Γ, 0 < δ := fun δ hδ ↦ (hΓ hδ).1
  have hΓ_upper : ∀ δ ∈ Γ, δ * graphCocoConstant dyDigraph dyArcEquiv dyPred β < 4 :=
    fun δ hδ ↦ by rw [dyCocoConstant_eq]; exact (lt_div_iff₀ hβ).mp (hΓ hδ).2
  have hzer_graph : (zeroSet (opAdd (opSum Finset.univ ![A₁, A₂])
      (ofFun fun x ↦ ∑ _ : Fin 1, B x))).Nonempty := by
    rwa [opAdd_dyDigraph_eq]
  have hQ := isFixedPointRelocator_dyPiEquiv B hA₁ hA₂ hθMin hΓ_pos
  have hL_sum := summable_dyRelocatorLipConst_sub_one (fun k ↦ hΓ_pos _ (hγ_mem k))
    (hΓ_pos _ hγBar_mem) hγ_lim hγ_posPart
  have hliminf' : (0 : EReal) < Filter.liminf (fun k ↦
      ((4 - γ k * graphCocoConstant dyDigraph dyArcEquiv dyPred β -
        2 * lam k * θ k : ℝ) : EReal)) atTop := by
    simpa only [dyCocoConstant_eq, mul_comm (γ _)] using hliminf
  obtain ⟨zBar', hzBar'_fix, hz_weak, hw_weak, hxBar_mem, hx_weak⟩ :=
    graphIter_convergence_of_relocator (n := 2) le_rfl dyDigraph_isOrderedDigraph le_rfl
      dyDigraph_connected dyArcEquiv dyPred_lt (Fin.forall_fin_two.mpr ⟨hA₁, hA₂⟩) hβ
      (fun _ ↦ hB) hzer_graph hΓ_pos hΓ_upper (dyPiEquiv X z₀) hθMin hθ_bounds hlamMin hlam_ge
      hγ_mem hγBar_mem hγ_lim hQ hL_sum hliminf'
  let zBar : X := (dyPiEquiv X).symm zBar'
  have hzBar_eq : dyPiEquiv X zBar = zBar' := (dyPiEquiv X).apply_symm_apply zBar'
  have hfix : ∀ θBar > 0, zBar ∈ Function.fixedPoints (dyOp A₁ A₂ B θBar γBar) := fun θBar hθBar ↦
    (dyOp_mem_fixedPoints_iff_graphFBOp A₁ A₂ B θBar γBar zBar).mpr
      (hzBar_eq ▸ hzBar'_fix θBar hθBar)
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ hΓ_pos _ (hγ_mem k)
  have hz_coord := (tendsto_toWeakSpace_piLp_iff.mp hz_weak) 0
  have hw_coord := (tendsto_toWeakSpace_piLp_iff.mp hw_weak) 0
  have hx_coord0 := (tendsto_toWeakSpace_piLp_iff.mp hx_weak) 0
  have hx_coord1 := (tendsto_toWeakSpace_piLp_iff.mp hx_weak) 1
  simp_rw [← dyPiEquiv_dyAlgoZ_eq_graphIterZ A₂ B hA₁ hγ_pos, dyPiEquiv_apply] at hz_coord
  simp_rw [← dyPiEquiv_dyAlgoW_eq_graphIterW A₂ B hA₁ hγ_pos, dyPiEquiv_apply] at hw_coord
  simp_rw [graphIterX_dyDigraph_zero A₂ B hA₁ hγ_pos] at hx_coord0
  simp_rw [graphIterX_dyDigraph_one A₂ B hA₁ hγ_pos] at hx_coord1
  have hxBar_eq : resolvent (![A₁, A₂] ⟨0, by omega⟩) (γBar / digraphDegree dyDigraph ⟨0, by omega⟩)
      ((digraphDegree dyDigraph ⟨0, by omega⟩)⁻¹ •
        kroneckerActLp (digraphIncMatrix dyDigraph dyArcEquiv) zBar' ⟨0, by omega⟩) =
      dyX₁ A₁ γBar zBar := by
    change resolvent A₁ (γBar / digraphDegree dyDigraph 0) ((digraphDegree dyDigraph 0)⁻¹ •
      kroneckerActLp (digraphIncMatrix dyDigraph dyArcEquiv) zBar' 0) = dyX₁ A₁ γBar zBar
    rw [← hzBar_eq, digraphDegree_dyDigraph_zero, div_one, inv_one, one_smul,
      (kroneckerActLp_dyIncMatrix zBar).1, dyX₁_def]
  rw [hxBar_eq, opAdd_dyDigraph_eq] at hxBar_mem
  rw [hxBar_eq] at hx_coord0 hx_coord1
  refine ⟨zBar, hfix, hfix _ (pos_toReal_liminf_of_bounds hθMin hθ_bounds), hz_coord, hw_coord,
    hxBar_mem, hx_coord0, hx_coord1⟩

/-- **Corollary** — convergence of the relocated Davis–Yin method under the
source stepsize regime $\Gamma \subseteq (0, 2/\beta)$ and
$\liminf_k (2 - \beta \gamma_k - 2 \lambda_k \theta_k) > 0$. -/
theorem dyIter_convergence [CompleteSpace X]
    {A₁ A₂ : X → Set X} {B : X → X} {β : ℝ}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    (hβ : 0 < β) (hB : IsCocoercive β⁻¹ B)
    (hzer : (zeroSet (opAdd (opAdd A₁ A₂) (ofFun B))).Nonempty)
    {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ioo 0 (2 / β))
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : X) {θMin θMax lamMin : ℝ}
    (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - β * γ k - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : X,
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (dyOp A₁ A₂ B θBar γBar)) ∧
      zBar ∈ Function.fixedPoints
        (dyOp A₁ A₂ B ((Filter.liminf (fun k ↦ ((θ k : ℝ) : EReal)) atTop).toReal) γBar) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (dyAlgoZ A₁ A₂ B θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ X zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ X (dyAlgoW A₁ A₂ B θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ X zBar)) ∧
      (let xBar := dyX₁ A₁ γBar zBar;
        xBar ∈ zeroSet (opAdd (opAdd A₁ A₂) (ofFun B)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ X (dyAlgoX A₁ A₂ B θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ X xBar)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ X (dyAlgoY A₁ A₂ B θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ X xBar))) := by
  have hΓ_sharp : Γ ⊆ Set.Ioo 0 (4 / β) := fun δ hδ ↦
    ⟨(hΓ hδ).1, (hΓ hδ).2.trans (div_lt_div_of_pos_right (by norm_num) hβ)⟩
  have hliminf_sharp : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - β * γ k - 2 * lam k * θ k : ℝ) : EReal)) atTop :=
    lt_of_lt_of_le hliminf
      (Filter.liminf_le_liminf
        (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (by linarith)))
  exact dyIter_convergence_sharp hA₁ hA₂ hβ hB hzer hΓ_sharp z₀ hθMin hθ_bounds hlamMin hlam_ge
    hγ_mem hγBar_mem hγ_lim hγ_posPart hliminf_sharp

/-- Strong convergence specialization of `dyIter_convergence_sharp` when `X` is
finite-dimensional. -/
theorem dyIter_convergence_sharp_of_finiteDimensional [FiniteDimensional ℝ X]
    {A₁ A₂ : X → Set X} {B : X → X} {β : ℝ}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    (hβ : 0 < β) (hB : IsCocoercive β⁻¹ B)
    (hzer : (zeroSet (opAdd (opAdd A₁ A₂) (ofFun B))).Nonempty)
    {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ioo 0 (4 / β))
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : X) {θMin θMax lamMin : ℝ}
    (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - β * γ k - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : X,
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (dyOp A₁ A₂ B θBar γBar)) ∧
      zBar ∈ Function.fixedPoints
        (dyOp A₁ A₂ B ((Filter.liminf (fun k ↦ ((θ k : ℝ) : EReal)) atTop).toReal) γBar) ∧
      Tendsto (dyAlgoZ A₁ A₂ B θ γ lam z₀) atTop (𝓝 zBar) ∧
      Tendsto (dyAlgoW A₁ A₂ B θ γ lam z₀) atTop (𝓝 zBar) ∧
      (let xBar := dyX₁ A₁ γBar zBar;
        xBar ∈ zeroSet (opAdd (opAdd A₁ A₂) (ofFun B)) ∧
        Tendsto (dyAlgoX A₁ A₂ B θ γ lam z₀) atTop (𝓝 xBar) ∧
        Tendsto (dyAlgoY A₁ A₂ B θ γ lam z₀) atTop (𝓝 xBar)) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨zBar, hfix, hfix_lim, hz, hw, hxBar, hx, hy⟩ :=
    dyIter_convergence_sharp hA₁ hA₂ hβ hB hzer hΓ z₀ hθMin hθ_bounds hlamMin hlam_ge
      hγ_mem hγBar_mem hγ_lim hγ_posPart hliminf
  exact ⟨zBar, hfix, hfix_lim,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hw,
    hxBar,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hy⟩

/-- Strong convergence specialization of `dyIter_convergence` (Corollary `\label{a:gamma}`) when
`X` is finite-dimensional. -/
theorem dyIter_convergence_of_finiteDimensional [FiniteDimensional ℝ X]
    {A₁ A₂ : X → Set X} {B : X → X} {β : ℝ}
    (hA₁ : IsMaximalMonotone A₁) (hA₂ : IsMaximalMonotone A₂)
    (hβ : 0 < β) (hB : IsCocoercive β⁻¹ B)
    (hzer : (zeroSet (opAdd (opAdd A₁ A₂) (ofFun B))).Nonempty)
    {Γ : Set ℝ} (hΓ : Γ ⊆ Set.Ioo 0 (2 / β))
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : X) {θMin θMax lamMin : ℝ}
    (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - β * γ k - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : X,
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (dyOp A₁ A₂ B θBar γBar)) ∧
      zBar ∈ Function.fixedPoints
        (dyOp A₁ A₂ B ((Filter.liminf (fun k ↦ ((θ k : ℝ) : EReal)) atTop).toReal) γBar) ∧
      Tendsto (dyAlgoZ A₁ A₂ B θ γ lam z₀) atTop (𝓝 zBar) ∧
      Tendsto (dyAlgoW A₁ A₂ B θ γ lam z₀) atTop (𝓝 zBar) ∧
      (let xBar := dyX₁ A₁ γBar zBar;
        xBar ∈ zeroSet (opAdd (opAdd A₁ A₂) (ofFun B)) ∧
        Tendsto (dyAlgoX A₁ A₂ B θ γ lam z₀) atTop (𝓝 xBar) ∧
        Tendsto (dyAlgoY A₁ A₂ B θ γ lam z₀) atTop (𝓝 xBar)) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨zBar, hfix, hfix_lim, hz, hw, hxBar, hx, hy⟩ :=
    dyIter_convergence hA₁ hA₂ hβ hB hzer hΓ z₀ hθMin hθ_bounds hlamMin hlam_ge
      hγ_mem hγBar_mem hγ_lim hγ_posPart hliminf
  exact ⟨zBar, hfix, hfix_lim,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hw,
    hxBar,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hy⟩

end Convergence

/-! ### Safeguard Stepsize Rule and Joint Non-Vacuity Witness -/

section SafeguardStepsize

/-- Safeguard stepsize update $\gamma_{k+1} = (1 - \zeta_k)\gamma_k + \zeta_k \tau_k$ from
Remark `\label{r:stepsize}`. -/
@[expose] def safeguardStepsize (γ₀ : ℝ) (ζ τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => γ₀
  | k + 1 => (1 - ζ k) * safeguardStepsize γ₀ ζ τ k + ζ k * τ k

/-- Initial value `safeguardStepsize γ₀ ζ τ 0 = γ₀`. -/
@[simp, grind =]
theorem safeguardStepsize_zero (γ₀ : ℝ) (ζ τ : ℕ → ℝ) :
    safeguardStepsize γ₀ ζ τ 0 = γ₀ :=
  rfl

/-- Inductive step of `safeguardStepsize`. -/
@[simp, grind =]
theorem safeguardStepsize_succ (γ₀ : ℝ) (ζ τ : ℕ → ℝ) (k : ℕ) :
    safeguardStepsize γ₀ ζ τ (k + 1) =
      (1 - ζ k) * safeguardStepsize γ₀ ζ τ k + ζ k * τ k :=
  rfl

private lemma mem_Icc_convex_comb {a b x y t : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1 - t) * x + t * y ∈ Set.Icc a b := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hx.1 h1, mul_le_mul_of_nonneg_left hy.1 ht.1],
    by linarith [mul_le_mul_of_nonneg_left hx.2 h1, mul_le_mul_of_nonneg_left hy.2 ht.1]⟩

/-- For `k ≥ 1`, if `ζ 0 = 1`, `ζ k ∈ [0, 1]`, and `τ k ∈ [γMin, γMax]`, then
`safeguardStepsize γ₀ ζ τ k ∈ [γMin, γMax]`. -/
theorem safeguardStepsize_mem_Icc_of_pos (γ₀ : ℝ) {ζ τ : ℕ → ℝ} {γMin γMax : ℝ}
    (hζ0 : ζ 0 = 1) (hζ : ∀ k, ζ k ∈ Set.Icc 0 1) (hτ : ∀ k, τ k ∈ Set.Icc γMin γMax)
    {k : ℕ} (hk : 1 ≤ k) :
    safeguardStepsize γ₀ ζ τ k ∈ Set.Icc γMin γMax := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa [safeguardStepsize_succ, hζ0] using hτ 0
    | succ r =>
      exact mem_Icc_convex_comb (ih (Nat.succ_pos r)) (hτ (r + 1)) (hζ (r + 1))

/-- If `γ₀ ∈ [γMin, γMax]`, `ζ k ∈ [0, 1]`, and `τ k ∈ [γMin, γMax]`, then
`safeguardStepsize γ₀ ζ τ k ∈ [γMin, γMax]` for all `k`. -/
theorem safeguardStepsize_mem_Icc {γ₀ : ℝ} {ζ τ : ℕ → ℝ} {γMin γMax : ℝ}
    (hγ₀ : γ₀ ∈ Set.Icc γMin γMax) (hζ : ∀ k, ζ k ∈ Set.Icc 0 1)
    (hτ : ∀ k, τ k ∈ Set.Icc γMin γMax) (k : ℕ) :
    safeguardStepsize γ₀ ζ τ k ∈ Set.Icc γMin γMax := by
  induction k with
  | zero => exact hγ₀
  | succ r ih => exact mem_Icc_convex_comb ih (hτ r) (hζ r)

/-- **Remark `\label{r:stepsize}`**: whenever `Summable ζ`, `ζ 0 = 1`, `ζ k ∈ [0, 1]`, and
`τ k ∈ [γMin, γMax]`, the safeguard stepsize sequence `γ := safeguardStepsize γ₀ ζ τ` satisfies
`Summable (fun k ↦ |γ (k + 1) - γ k|)`, `Summable (fun k ↦ max (γ (k + 1) - γ k) 0)`, and
converges to a limit `γBar ∈ [γMin, γMax]`. -/
theorem safeguardStepsize_tendsto_and_summable_posPart (γ₀ : ℝ) {ζ τ : ℕ → ℝ} {γMin γMax : ℝ}
    (hζ_sum : Summable ζ) (hζ0 : ζ 0 = 1) (hζ : ∀ k, ζ k ∈ Set.Icc 0 1)
    (hτ : ∀ k, τ k ∈ Set.Icc γMin γMax) :
    let γ := safeguardStepsize γ₀ ζ τ
    Summable (fun k ↦ |γ (k + 1) - γ k|) ∧
      Summable (fun k ↦ max (γ (k + 1) - γ k) 0) ∧
      ∃ γBar ∈ Set.Icc γMin γMax, Tendsto γ atTop (𝓝 γBar) := by
  intro γ
  have habs_tail : Summable (fun k ↦ |γ (k + 1 + 1) - γ (k + 1)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      (((summable_nat_add_iff 1).mpr hζ_sum).mul_left (γMax - γMin))
    have hdiff : γ (k + 1 + 1) - γ (k + 1) = ζ (k + 1) * (τ (k + 1) - γ (k + 1)) := by
      dsimp only [γ]; rw [safeguardStepsize_succ]; ring
    have hγ_mem := safeguardStepsize_mem_Icc_of_pos γ₀ hζ0 hζ hτ (Nat.succ_pos k)
    have hτ_mem := hτ (k + 1)
    have habs_le : |τ (k + 1) - γ (k + 1)| ≤ γMax - γMin := by
      rw [abs_le]
      exact ⟨by linarith [hτ_mem.1, hγ_mem.2], by linarith [hτ_mem.2, hγ_mem.1]⟩
    rw [hdiff, abs_mul, abs_of_nonneg (hζ (k + 1)).1, mul_comm (γMax - γMin)]
    exact mul_le_mul_of_nonneg_left habs_le (hζ (k + 1)).1
  have habs_sum : Summable (fun k ↦ |γ (k + 1) - γ k|) :=
    (summable_nat_add_iff 1).mp (by simpa only [Nat.add_comm 1] using habs_tail)
  have hpos_sum : Summable (fun k ↦ max (γ (k + 1) - γ k) 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
      (fun k ↦ max_le (le_abs_self _) (abs_nonneg _)) habs_sum
  have hdiff_sum : Summable (fun k ↦ γ (k + 1) - γ k) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using habs_sum)
  let γBar : ℝ := γ 0 + ∑' k, (γ (k + 1) - γ k)
  have hγ_lim : Tendsto γ atTop (𝓝 γBar) := by
    have hsum_lim : Tendsto (fun N ↦ γ 0 + ∑ k ∈ Finset.range N, (γ (k + 1) - γ k)) atTop
        (𝓝 (γ 0 + ∑' k, (γ (k + 1) - γ k))) :=
      tendsto_const_nhds.add hdiff_sum.hasSum.tendsto_sum_nat
    exact hsum_lim.congr fun N ↦ by rw [Finset.sum_range_sub γ N]; ring
  have hγBar_mem : γBar ∈ Set.Icc γMin γMax :=
    isClosed_Icc.mem_of_tendsto hγ_lim
      (eventually_atTop.mpr ⟨1, fun k hk ↦ safeguardStepsize_mem_Icc_of_pos γ₀ hζ0 hζ hτ hk⟩)
  exact ⟨habs_sum, hpos_sum, γBar, hγBar_mem, hγ_lim⟩

/-- Joint non-vacuity sanity check verifying all hypotheses of `dyIter_convergence` and
`safeguardStepsize` on `ℝ` with $A_1(x) = \{x\}$, $A_2(x) = \{0\}$, $B(x) = x$, and $\beta = 1$. -/
theorem dy_nonempty_witness (z₀ : ℝ) :
    let A₁ : ℝ → Set ℝ := ofFun id
    let A₂ : ℝ → Set ℝ := ofFun (0 : ℝ → ℝ)
    let B : ℝ → ℝ := id
    let ζ : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let τ : ℕ → ℝ := fun k ↦ if k = 0 then (1 / 2 : ℝ) else 1
    let γ : ℕ → ℝ := safeguardStepsize 1 ζ τ
    let θ : ℕ → ℝ := fun _ ↦ 1 / 4
    let lam : ℕ → ℝ := fun _ ↦ 1
    ∃ zBar : ℝ,
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (dyOp A₁ A₂ B θBar
        (1 + ∑' k, (γ (k + 1) - γ k)))) ∧
      Tendsto (dyAlgoZ A₁ A₂ B θ γ lam z₀) atTop (𝓝 zBar) ∧
      Tendsto (dyAlgoW A₁ A₂ B θ γ lam z₀) atTop (𝓝 zBar) := by
  intro A₁ A₂ B ζ τ γ θ lam
  have hA₁ : IsMaximalMonotone A₁ := isMaximalMonotone_ofFun_id
  have hA₂ : IsMaximalMonotone A₂ := isMaximalMonotone_zero
  have hB : IsCocoercive (1 : ℝ)⁻¹ B := fun x y ↦ by simp [B, sq]
  have hzer : (zeroSet (opAdd (opAdd A₁ A₂) (ofFun B))).Nonempty :=
    ⟨0, 0, ⟨0, rfl, 0, rfl, add_zero 0⟩, 0, rfl, add_zero 0⟩
  have hζ0 : ζ 0 = 1 := pow_zero _
  have hζ_mem : ∀ k, ζ k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨pow_nonneg (by positivity) _, pow_le_one₀ (by positivity) (by norm_num)⟩
  have hτ_mem : ∀ k, τ k ∈ Set.Icc (1 / 2 : ℝ) 1 := fun k ↦ by
    dsimp only [τ]; split_ifs <;> constructor <;> norm_num
  obtain ⟨habs_sum, hpos_sum, γBar, hγBar_Icc, hγ_lim⟩ :=
    safeguardStepsize_tendsto_and_summable_posPart 1 summable_geometric_two hζ0 hζ_mem hτ_mem
  have hγ_Icc : ∀ k, γ k ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    safeguardStepsize_mem_Icc ⟨by norm_num, le_rfl⟩ hζ_mem hτ_mem
  have hΓ_sub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Ioo 0 (2 / 1) := fun t ht ↦
    ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
  have hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - 1 * γ k - 2 * lam k * θ k : ℝ) : EReal)) atTop :=
    lt_of_lt_of_le (EReal.coe_pos.mpr (show (0 : ℝ) < 1 / 2 by norm_num))
      (Filter.le_liminf_of_le ⟨⊤, by simp⟩
        (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr <| by
          dsimp only [lam, θ]; linarith [(hγ_Icc k).2]))
  have hγBar_tel : γBar = 1 + ∑' k, (γ (k + 1) - γ k) := by
    have hdiff_sum : Summable (fun k ↦ γ (k + 1) - γ k) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using habs_sum)
    have hsum_lim : Tendsto (fun N ↦ 1 + ∑ k ∈ Finset.range N, (γ (k + 1) - γ k)) atTop
        (𝓝 (1 + ∑' k, (γ (k + 1) - γ k))) :=
      tendsto_const_nhds.add hdiff_sum.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique hγ_lim (hsum_lim.congr fun N ↦ by
      rw [Finset.sum_range_sub γ N, show γ 0 = 1 from rfl]; ring)
  obtain ⟨zBar, hfix, _, hz, hw, _⟩ :=
    dyIter_convergence_of_finiteDimensional hA₁ hA₂ zero_lt_one hB hzer hΓ_sub z₀
      (θMin := 1 / 4) (θMax := 1 / 4) (lamMin := 1) (by norm_num)
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) zero_lt_one (fun _ ↦ le_rfl) hγ_Icc hγBar_Icc hγ_lim
      hpos_sum hliminf
  exact ⟨zBar, hγBar_tel ▸ hfix, hz, hw⟩

end SafeguardStepsize

end Papers.arxiv_2601_15531
