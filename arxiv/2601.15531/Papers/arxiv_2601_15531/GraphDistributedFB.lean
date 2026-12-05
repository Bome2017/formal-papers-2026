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

public import Papers.arxiv_2601_15531.GraphOperator

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Graph-Based Forward-Backward Relocator and General Convergence

Formalization of the spanning-tree specialization ($S = \mathrm{Inc}(G')$) of the general
graph-based fixed-point relocator (Remark `\label{r:matrix-to-graph}`, `\eqref{e:graph-FPR}`;
see `GraphOntoRelocators` for general onto decompositions $S$) and generic relocated iteration
convergence (`graphIter_convergence_of_relocator` and `graphIter_convergence`, Remark
`\label{r:matrix-to-graph}` and Remark `\label{rema:cheap-Qname}`) in Section 5.1 of Atenas,
Dao, and Tam (`arXiv:2601.15531v2`):

1. **Graph-based fixed-point relocator (`\label{r:matrix-to-graph}`, `\eqref{e:graph-FPR}`)**:
   `graphEMapTilde`, `graphRelocator`, Lipschitz constant `graphRelocatorLipConst` (inherited from
   Proposition `\label{p:FPR-Q}`), fixed-point agreement `graphRelocator_eqOn_fixedPoints`,
   Lipschitz bound `graphRelocator_norm_sub_le`, and relocator validity
   `graphRelocator_isFixedPointRelocator`.
2. **Relocated graph-based iterations (`\eqref{e:var-FB}`, Remark `\label{r:matrix-to-graph}`,
   Remark `\label{rema:cheap-Qname}`)**: sequences `graphIterStepW`, `graphIterZ`, `graphIterX`,
   `graphIterW`, generic convergence under any relocator family
   `graphIter_convergence_of_relocator`, convergence for `graphRelocator`
   (`graphIter_convergence`), and finite-dimensional strong convergence.

## Main declarations

- `graphEMapTilde`, `graphRelocator`, `graphRelocatorLipConst`
- `graphRelocator_eqOn_fixedPoints`, `graphRelocator_norm_sub_le`,
  `graphRelocator_isFixedPointRelocator`
- `graphIterStepW`, `graphIterZ`, `graphIterX`, `graphIterW`
- `graphIter_convergence_of_relocator`, `graphIter_convergence`,
  `graphIter_convergence_of_finiteDimensional`

## Source correspondence

- Section 5.1: Remark `\label{r:matrix-to-graph}` (`\eqref{e:graph-FPR}`,
  spanning-tree specialization $S = \mathrm{Inc}(G')$: `graphRelocator`,
  `graphRelocator_isFixedPointRelocator`, `graphIter_convergence`; see `GraphOntoRelocators` for
  general onto decompositions $S$) and Remark `\label{rema:cheap-Qname}` (generic relocated
  iteration framework `graphIter_convergence_of_relocator` supporting the Corollary 5.4
  `\label{p:graph-FPR-cheap}` implementations).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_15531

open MonotoneOperator

section GraphRelocatorAndConvergence

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma eventually_ge_of_pos_lt_liminf_graph {f : ℕ → ℝ}
    (hlim : (0 : EReal) < Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop) :
    ∃ δ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, δ ≤ f k := by
  by_cases htop : Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop = ⊤
  · refine ⟨1, zero_lt_one, ?_⟩
    have hev : ∀ᶠ k in atTop, ((1 : ℝ) : EReal) < ((f k : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf (by rw [htop]; exact EReal.coe_lt_top 1)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    exact ⟨k₀, fun k hk ↦ (EReal.coe_lt_coe_iff.mp (hk₀ k hk)).le⟩
  · have hbot : Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop ≠ ⊥ := by
      intro hb; rw [hb] at hlim; exact not_lt_bot hlim
    set L : ℝ := (Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop).toReal
    have hL_eq : (L : EReal) = Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop :=
      EReal.coe_toReal htop hbot
    have hL_pos : 0 < L := by rw [← EReal.coe_lt_coe_iff, hL_eq]; exact hlim
    have hev : ∀ᶠ k in atTop, ((L / 2 : ℝ) : EReal) < ((f k : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf (by rw [← hL_eq, EReal.coe_lt_coe_iff]; linarith)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    exact ⟨L / 2, half_pos hL_pos, k₀, fun k hk ↦ (EReal.coe_lt_coe_iff.mp (hk₀ k hk)).le⟩

/-- Rescaled auxiliary mapping $\tilde{\mathbf{e}}^\gamma(\mathbf{z}) =
P_{\mathrm{ran}(\mathrm{Inc}(G'))}\bigl((\kappa_i - 2\kappa_i^+) \mathbf{x}_i^\gamma(\mathbf{z})
\bigr)_{i=1}^n \in X^n$ from Remark `\label{r:matrix-to-graph}` (`\eqref{e:graph-FPR}`,
spanning-tree specialization $S = \mathrm{Inc}(G')$). -/
@[expose] noncomputable def graphEMapTilde (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) : PiLp 2 (fun _ : Fin n ↦ X) :=
  Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) (digraphIncMatrix G' e)))
    (WithLp.toLp 2 fun i : Fin n ↦
      (digraphDegree G i - 2 * (G.inDegree i : ℝ)) • graphFBResolvent G G' e h A B γ z i)

/-- Definitional unfolding of `graphEMapTilde`. -/
theorem graphEMapTilde_def (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphEMapTilde G G' e h A B γ z =
      Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) (digraphIncMatrix G' e)))
        (WithLp.toLp 2 fun i : Fin n ↦
          (digraphDegree G i - 2 * (G.inDegree i : ℝ)) • graphFBResolvent G G' e h A B γ z i) :=
  rfl

/-- Graph-based fixed-point relocator `\eqref{e:graph-FPR}` (Remark `\label{r:matrix-to-graph}`,
spanning-tree specialization $S = \mathrm{Inc}(G')$):
$\tilde{Q}_{\delta \gets \gamma}(\mathbf{z}) = \frac{\delta}{\gamma} \mathbf{z} +
\bigl(1 - \frac{\delta}{\gamma}\bigr)\mathrm{Inc}(G')^\dagger
\tilde{\mathbf{e}}^\gamma(\mathbf{z})$. -/
@[expose] noncomputable def graphRelocator (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) : PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
  (δ / γ) • z + (1 - δ / γ) •
    kroneckerActLp (digraphIncMatrix G' e).pinv (graphEMapTilde G G' e h A B γ z)

/-- Definitional unfolding of `graphRelocator`. -/
theorem graphRelocator_def (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphRelocator G G' e h A B δ γ z =
      (δ / γ) • z + (1 - δ / γ) •
        kroneckerActLp (digraphIncMatrix G' e).pinv (graphEMapTilde G G' e h A B γ z) :=
  rfl

/-- Lipschitz constant for `graphRelocator` inherited from Proposition `\label{p:FPR-Q}`
(Remark `\label{r:matrix-to-graph}`, incorporating `‖N‖`, `‖P‖`, `‖R‖`, the diagonal index
`t ≤ j`, and the `γ / 2` rescaling). -/
@[expose] noncomputable def graphRelocatorLipConst {n : ℕ} (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (β δ γ : ℝ) : ℝ :=
  max 1 (δ / γ + |1 - δ / γ| * ‖kroneckerActCLM (H := ℝ) (digraphIncMatrix G' e).pinv‖ *
    Real.sqrt (∑ i : Fin n, fbResolventLipCoeff (digraphHalfDegree G) (digraphIncMatrix G' e)
      (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ / 2) i ^ 2))

/-- Definitional unfolding of `graphRelocatorLipConst`. -/
theorem graphRelocatorLipConst_def {n : ℕ} (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (β δ γ : ℝ) :
    graphRelocatorLipConst G G' e h β δ γ =
      max 1 (δ / γ + |1 - δ / γ| * ‖kroneckerActCLM (H := ℝ) (digraphIncMatrix G' e).pinv‖ *
        Real.sqrt (∑ i : Fin n, fbResolventLipCoeff (digraphHalfDegree G) (digraphIncMatrix G' e)
          (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ / 2) i ^ 2)) :=
  rfl

private lemma nearestPointProj_range_mem {m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) {y : PiLp 2 (fun _ : Fin n ↦ X)}
    (hy : y ∈ Set.range (kroneckerActLp (H := X) M)) :
    Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) M)) y = y :=
  Metric.nearestPointProj_of_mem hy

private lemma nearestPointProj_range_nonexpansive {m : ℕ} [CompleteSpace X]
    (M : Matrix (Fin n) (Fin m) ℝ) (y₁ y₂ : PiLp 2 (fun _ : Fin n ↦ X)) :
    ‖Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) M)) y₁ -
      Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) M)) y₂‖ ≤ ‖y₁ - y₂‖ := by
  let S : Set (PiLp 2 (fun _ : Fin n ↦ X)) := Set.range (kroneckerActLp (H := X) M)
  have hS_ne : S.Nonempty := ⟨0, 0, kroneckerActLp_zero_vec M⟩
  have hS_closed : IsClosed S := by
    have heq : S = {y : PiLp 2 (fun _ : Fin n ↦ X) |
        kroneckerActCLM (H := X) (M * M.pinv) y = y} := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨kroneckerActLp M.pinv y, ?_⟩⟩
      · rintro ⟨z, rfl⟩
        simp only [Set.mem_ofPred_eq, kroneckerActCLM_apply]
        rw [← kroneckerActLp_mul, Matrix.mul_pinv_mul_self]
      · simp only [Set.mem_ofPred_eq, kroneckerActCLM_apply] at hy
        exact (kroneckerActLp_mul M M.pinv y).symm.trans hy
    rw [heq]
    exact isClosed_eq (kroneckerActCLM (M * M.pinv)).continuous continuous_id
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ a b _ _ _
    exact ⟨a • u + b • v, by rw [kroneckerActLp_add, kroneckerActLp_smul, kroneckerActLp_smul]⟩
  have hfirm : IsFirmlyNonexpansive (Metric.nearestPointProj S) := by
    rw [← funext (resolvent_convexNormalCone_eq_nearestPointProj hS_ne hS_closed hS_conv one_pos)]
    exact (isMaximalMonotone_convexNormalCone hS_ne hS_closed
      hS_conv).isFirmlyNonexpansive_resolvent one_pos
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    hfirm.lipschitzWith_one.dist_le_mul y₁ y₂

/-- At a fixed point of `graphFBOp`, all resolvent coordinates equal a consensus vector `xBar` and
`graphEMapTilde` drops the projection onto `ran(Inc(G'))`. -/
theorem graphEMapTilde_eq_of_mem_fixedPoints [NeZero n]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) {θ γ : ℝ} (hθ : 0 < θ)
    {z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)}
    (hz : z ∈ Function.fixedPoints (graphFBOp G G' e h A B θ γ)) :
    ∃ xBar : X, (∀ i : Fin n, graphFBResolvent G G' e h A B γ z i = xBar) ∧
      ∀ i : Fin n, graphEMapTilde G G' e h A B γ z i =
        (digraphDegree G i - 2 * (G.inDegree i : ℝ)) • xBar := by
  obtain ⟨xBar, hx⟩ := (mem_fixedPoints_graphFBOp_iff_const hG hG'_le hG'_conn e hh A B hθ).mp hz
  refine ⟨xBar, hx, fun i ↦ ?_⟩
  let v : PiLp 2 (fun _ : Fin n ↦ X) :=
    WithLp.toLp 2 fun k : Fin n ↦
      (digraphDegree G k - 2 * (G.inDegree k : ℝ)) • graphFBResolvent G G' e h A B γ z k
  have hv_sum : ∑ k : Fin n, v k = 0 := by
    simp_rw [show ∀ k, v k = (digraphDegree G k - 2 * (G.inDegree k : ℝ)) • xBar from
      fun k ↦ by dsimp [v]; rw [hx k], ← Finset.sum_smul,
      sum_digraphDegree_sub_two_inDegree, zero_smul]
  have hker := ker_transpose_digraphIncMatrix_eq_span (hG.mono hG'_le).isLoopless hG'_conn e
  have hv_mem := (mem_range_kroneckerActLp_iff hker).mpr hv_sum
  rw [graphEMapTilde_def, nearestPointProj_range_mem _ hv_mem]
  change (digraphDegree G i - 2 * (G.inDegree i : ℝ)) • graphFBResolvent G G' e h A B γ z i = _
  rw [hx i]

/-- On fixed points of `graphFBOp`, `graphRelocator` matches `2 • fbRelocator` under the repaired
`(1/2)` change of variables. -/
theorem graphRelocator_eqOn_fixedPoints [NeZero n] [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) {θ δ γ : ℝ} (hθ : 0 < θ)
    {z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)}
    (hz : z ∈ Function.fixedPoints (graphFBOp G G' e h A B θ γ)) :
    graphRelocator G G' e h A B δ γ z =
      (2 : ℝ) • fbRelocator (digraphHalfDegree G) (digraphIncMatrix G' e) (digraphInAdjMatrix G)
        (graphMatrixP n) (graphMatrixR n h) A B (δ / 2) (γ / 2) ((1 / 2 : ℝ) • z) := by
  classical
  have hker := ker_transpose_digraphIncMatrix_eq_span (hG.mono hG'_le).isLoopless hG'_conn e
  have hStand := graphFB_isDistFBStand hG hG'_le hG'_conn e hh
  obtain ⟨xBar, hxG, heT⟩ := graphEMapTilde_eq_of_mem_fixedPoints hG hG'_le hG'_conn e hh A B hθ hz
  have hz' : (1 / 2 : ℝ) • z ∈ Function.fixedPoints (fbOp (digraphHalfDegree G)
      (digraphIncMatrix G' e) (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h)
      A B (θ / 2) (γ / 2)) :=
    (mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh A B θ γ z).mp hz
  obtain ⟨xBar', hxFB, heFB⟩ := eMap_eq_of_mem_fixedPoints_fbOp hker
    hStand.strictlyLowerTriangular_N hStand.sum_N_eq_sum_d (half_pos hθ) hz'
  have hxBar_eq : xBar' = xBar := by
    have h0 := hxFB ⟨0, NeZero.pos n⟩
    rw [← graphFBResolvent_eq_fbResolvent_half hG e hh] at h0
    exact h0.symm.trans (hxG ⟨0, NeZero.pos n⟩)
  have he_scale : graphEMapTilde G G' e h A B γ z =
      (2 : ℝ) • eMap (digraphHalfDegree G) (digraphIncMatrix G' e) (digraphInAdjMatrix G)
        (graphMatrixP n) (graphMatrixR n h) A B (γ / 2) ((1 / 2 : ℝ) • z) := by
    ext i
    rw [PiLp.smul_apply, heT i, heFB i, hxBar_eq, smul_smul]
    congr 1
    have hN_in : ∑ j ∈ Finset.Iio i, digraphInAdjMatrix G i j = (G.inDegree i : ℝ) := by
      have h1 : ∑ j ∈ Finset.Iio i, digraphInAdjMatrix G i j =
          ∑ j : Fin n, digraphInAdjMatrix G i j := by
        simpa only [smul_eq_mul, mul_one] using
          (hStand.strictlyLowerTriangular_N.sum_eq_sum_lt (fun _ ↦ (1 : ℝ)) i).symm
      rw [h1]
      simp_rw [digraphInAdjMatrix_apply]
      rw [Digraph.inDegree_eq_card_filter, Finset.sum_boole]
    rw [hN_in, digraphHalfDegree_def]
    ring
  have hdg : δ / 2 / (γ / 2) = δ / γ := by
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ two_ne_zero]
  rw [graphRelocator_def, fbRelocator_def, he_scale, kroneckerActLp_smul, smul_add]
  simp only [smul_smul, hdg]
  rw [show (2 : ℝ) * (δ / γ * (1 / 2)) = δ / γ by ring,
    show (2 : ℝ) * (1 - δ / γ) = (1 - δ / γ) * 2 by ring]

/-- Global Lipschitz bound for `graphRelocator` with constant `graphRelocatorLipConst`. -/
theorem graphRelocator_norm_sub_le (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β δ γ : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hδ : 0 < δ) (hγ : 0 < γ) (z w : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    ‖graphRelocator G G' e h A B δ γ z - graphRelocator G G' e h A B δ γ w‖ ≤
      graphRelocatorLipConst G G' e h β δ γ * ‖z - w‖ := by
  have hd_pos : ∀ i : Fin n, 0 < digraphHalfDegree G i := fun i ↦
    digraphHalfDegree_pos_of_connected hn (hG'_conn.mono
      (fun (u v : Fin n) (huv : G'.toSimpleGraphInclusive.Adj u v) ↦
        ⟨huv.1, huv.2.elim (fun a ↦ .inl (hG'_le a)) (fun a ↦ .inr (hG'_le a))⟩)) i
  have hB_lip : ∀ j, ∀ x y : X, ‖B j x - B j y‖ ≤ β * ‖x - y‖ := fun j x y ↦ by
    simpa [inv_inv] using (hB j).norm_sub_le (inv_pos.mpr hβ) x y
  let M := digraphIncMatrix G' e
  let Le := Real.sqrt (∑ i : Fin n, fbResolventLipCoeff (digraphHalfDegree G) M
    (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ / 2) i ^ 2)
  have he_lip : ‖graphEMapTilde G G' e h A B γ z - graphEMapTilde G G' e h A B γ w‖ ≤
      Le * ‖z - w‖ := by
    have hproj := nearestPointProj_range_nonexpansive M
      (WithLp.toLp 2 fun i : Fin n ↦
        (digraphDegree G i - 2 * (G.inDegree i : ℝ)) • graphFBResolvent G G' e h A B γ z i)
      (WithLp.toLp 2 fun i : Fin n ↦
        (digraphDegree G i - 2 * (G.inDegree i : ℝ)) • graphFBResolvent G G' e h A B γ w i)
    refine hproj.trans ?_
    have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦
          (digraphDegree G i - 2 * (G.inDegree i : ℝ)) • graphFBResolvent G G' e h A B γ z i) -
        WithLp.toLp 2 (fun i : Fin n ↦
          (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
            graphFBResolvent G G' e h A B γ w i)‖ ^ 2 ≤
        (Le * ‖z - w‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : ‖(digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
          (graphFBResolvent G G' e h A B γ z i - graphFBResolvent G G' e h A B γ w i)‖ ≤
          fbResolventLipCoeff (digraphHalfDegree G) M (digraphInAdjMatrix G) (graphMatrixP n)
            (graphMatrixR n h) β (γ / 2) i * ‖z - w‖ := by
        rw [norm_smul, Real.norm_eq_abs, graphFBResolvent_eq_fbResolvent_half hG e hh,
          graphFBResolvent_eq_fbResolvent_half hG e hh]
        have hres := norm_fbResolvent_sub_le (M := M) (N := digraphInAdjMatrix G)
          (P := graphMatrixP n) (R := graphMatrixR n h) hA hd_pos hβ.le hB_lip (half_pos hγ)
          ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • w) i
        have hzw : ‖(1 / 2 : ℝ) • z - (1 / 2 : ℝ) • w‖ = (1 / 2 : ℝ) * ‖z - w‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [hzw] at hres
        have hdeg_le := abs_digraphDegree_sub_two_inDegree_le G i
        have hpos_deg : 0 ≤ digraphDegree G i := by
          linarith [hd_pos i, digraphHalfDegree_def G i]
        calc |digraphDegree G i - 2 * (G.inDegree i : ℝ)| * _
            ≤ digraphDegree G i * ((fbResolventLipCoeff (digraphHalfDegree G) M
                (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ / 2) i /
                digraphHalfDegree G i) * ((1 / 2 : ℝ) * ‖z - w‖)) :=
              mul_le_mul hdeg_le hres (norm_nonneg _) hpos_deg
          _ = fbResolventLipCoeff (digraphHalfDegree G) M (digraphInAdjMatrix G)
                (graphMatrixP n) (graphMatrixR n h) β (γ / 2) i * ‖z - w‖ := by
              have hd_eq : digraphHalfDegree G i = digraphDegree G i / 2 :=
                digraphHalfDegree_def G i
              have hk_pos : digraphDegree G i ≠ 0 := by linarith [hd_pos i]
              rw [hd_eq]; field_simp [hk_pos]
      simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, ← smul_sub, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) hcoord 2
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hpinv : ‖kroneckerActLp M.pinv (graphEMapTilde G G' e h A B γ z -
      graphEMapTilde G G' e h A B γ w)‖ ≤
      ‖kroneckerActCLM (H := ℝ) M.pinv‖ * (Le * ‖z - w‖) := by
    rw [← kroneckerActCLM_apply]
    exact ((kroneckerActCLM (H := X) M.pinv).le_opNorm _).trans
      (mul_le_mul (opNorm_kroneckerActCLM_le_spectral M.pinv) he_lip (norm_nonneg _)
        (norm_nonneg _))
  have hdiff : graphRelocator G G' e h A B δ γ z - graphRelocator G G' e h A B δ γ w =
      (δ / γ) • (z - w) + (1 - δ / γ) • kroneckerActLp M.pinv
        (graphEMapTilde G G' e h A B γ z - graphEMapTilde G G' e h A B γ w) := by
    dsimp only [graphRelocator, M]
    rw [kroneckerActLp_sub, smul_sub, smul_sub]
    abel
  rw [hdiff, graphRelocatorLipConst_def]
  calc ‖(δ / γ) • (z - w) + (1 - δ / γ) • kroneckerActLp M.pinv
          (graphEMapTilde G G' e h A B γ z - graphEMapTilde G G' e h A B γ w)‖
      ≤ ‖(δ / γ) • (z - w)‖ + ‖(1 - δ / γ) • kroneckerActLp M.pinv
          (graphEMapTilde G G' e h A B γ z - graphEMapTilde G G' e h A B γ w)‖ :=
        norm_add_le _ _
    _ = (δ / γ) * ‖z - w‖ + |1 - δ / γ| * ‖kroneckerActLp M.pinv
          (graphEMapTilde G G' e h A B γ z - graphEMapTilde G G' e h A B γ w)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hγ.le), Real.norm_eq_abs]
    _ ≤ (δ / γ) * ‖z - w‖ +
          |1 - δ / γ| * (‖kroneckerActCLM (H := ℝ) M.pinv‖ * (Le * ‖z - w‖)) := by
        gcongr
    _ = (δ / γ + |1 - δ / γ| * ‖kroneckerActCLM (H := ℝ) M.pinv‖ * Le) * ‖z - w‖ := by ring
    _ ≤ max 1 (δ / γ + |1 - δ / γ| * ‖kroneckerActCLM (H := ℝ) M.pinv‖ * Le) * ‖z - w‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- **Remark `\label{r:matrix-to-graph}` (`\eqref{e:graph-FPR}`, spanning-tree specialization)**:
`graphRelocator` defines fixed-point relocators for `graphFBOp` on any `Γ ⊆ (0, ∞)` with
Lipschitz constants `graphRelocatorLipConst` inherited from Proposition `\label{p:FPR-Q}`. -/
theorem graphRelocator_isFixedPointRelocator (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ (fun γ ↦ graphFBOp G G' e h A B θ γ)
      (graphRelocator G G' e h A B) (graphRelocatorLipConst G G' e h β) := by
  have : NeZero n := ⟨by omega⟩
  have hStand := graphFB_isDistFBStand hG hG'_le hG'_conn e hh
  let M := digraphIncMatrix G' e
  let N := digraphInAdjMatrix G
  let P := graphMatrixP n
  let R := graphMatrixR n h
  let d := digraphHalfDegree G
  let Γ' : Set ℝ := (fun γ ↦ γ / 2) '' Γ
  have hΓ'_pos : Γ' ⊆ Set.Ioi 0 := by
    rintro _ ⟨γ, hγ, rfl⟩; exact half_pos (hΓ hγ)
  have hfb := fbRelocator_isFixedPointRelocator_of_stand hn hStand hA hβ hB (half_pos hθ) hΓ'_pos
  let Q₀ : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
    fun δ γ z ↦ (2 : ℝ) • fbRelocator d M N P R A B (δ / 2) (γ / 2) ((1 / 2 : ℝ) • z)
  have hQ₀_bij : ∀ γ ∈ Γ, ∀ δ ∈ Γ, Set.BijOn (Q₀ δ γ)
      (Function.fixedPoints (graphFBOp G G' e h A B θ γ))
      (Function.fixedPoints (graphFBOp G G' e h A B θ δ)) := by
    intro γ hγ δ hδ
    have hb := hfb.bijOn ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, fun y hy ↦ ?_⟩
    · rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh] at hz ⊢
      dsimp only [Q₀]
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      exact hb.mapsTo hz
    · rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh] at hz₁ hz₂
      have hEq' := congrArg (fun u : PiLp 2 (fun _ : Fin (n - 1) ↦ X) ↦ (1 / 2 : ℝ) • u) hEq
      dsimp only [Q₀] at hEq'
      simp only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hEq'
      have hinj := hb.injOn hz₁ hz₂ hEq'
      have hmul2 := congrArg (fun u : PiLp 2 (fun _ : Fin (n - 1) ↦ X) ↦ (2 : ℝ) • u) hinj
      simpa only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using hmul2
    · rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh] at hy
      obtain ⟨x', hx', hfx'⟩ := hb.surjOn hy
      refine ⟨(2 : ℝ) • x', ?_, ?_⟩
      · rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh, smul_smul]
        simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hx'
      · dsimp only [Q₀]
        rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, hfx', smul_smul,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  have hQ₀_cont : ∀ γ ∈ Γ, ∀ z ∈ Function.fixedPoints (graphFBOp G G' e h A B θ γ),
      ContinuousOn (fun δ ↦ Q₀ δ γ z) Γ := by
    intro γ hγ z hz
    rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh] at hz
    have hc : ContinuousOn
        (fun δ ↦ fbRelocator d M N P R A B (δ / 2) (γ / 2) ((1 / 2 : ℝ) • z)) Γ :=
      (hfb.continuousOn ⟨γ, hγ, rfl⟩ hz).comp
        (continuous_id.div_const (2 : ℝ)).continuousOn (fun δ hδ ↦ ⟨δ, hδ, rfl⟩)
    exact hc.const_smul (2 : ℝ)
  have hQ₀_comp : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ,
      ∀ z ∈ Function.fixedPoints (graphFBOp G G' e h A B θ γ),
        Q₀ ε δ (Q₀ δ γ z) = Q₀ ε γ z := by
    intro γ hγ δ hδ ε hε z hz
    rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh] at hz
    dsimp only [Q₀]
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      hfb.comp_eq ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩ ⟨ε, hε, rfl⟩ hz]
  have hQ₀_reloc : IsFixedPointRelocator Γ (fun γ ↦ graphFBOp G G' e h A B θ γ)
      Q₀ (fun δ γ ↦ fbRelocatorLipConst d M N P R β (δ / 2) (γ / 2)) :=
    ⟨hQ₀_bij, hQ₀_cont, hQ₀_comp, fun γ hγ δ hδ ↦
      ⟨hfb.one_le_lip ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩, fun z w ↦ by
        dsimp only [Q₀]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        have hle := hfb.norm_sub_le ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩ ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • w)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at hle
        linarith⟩⟩
  refine hQ₀_reloc.of_eqOn ?_ ?_
  · intro γ _ δ _ z hz
    exact graphRelocator_eqOn_fixedPoints hG hG'_le hG'_conn e hh A B hθ hz
  · intro γ hγ δ hδ
    refine ⟨?_, fun z w ↦
      graphRelocator_norm_sub_le hn hG hG'_le hG'_conn e hh hA hβ hB (hΓ hδ) (hΓ hγ) z w⟩
    rw [graphRelocatorLipConst_def]
    exact le_max_left _ _

/-- Intermediate relaxed step for graph-based forward-backward iterations (`\eqref{e:var-FB}`). -/
@[expose] noncomputable def graphIterStepW {n : ℕ} (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (θ γ lam : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) : PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
  z - (lam * θ) • kroneckerActLp (digraphIncMatrix G' e)ᵀ (graphFBResolvent G G' e h A B γ z)

/-- Definitional unfolding of `graphIterStepW`. -/
theorem graphIterStepW_def {n : ℕ} (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (θ γ lam : ℝ)
    (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphIterStepW G G' e h A B θ γ lam z =
      z - (lam * θ) • kroneckerActLp (digraphIncMatrix G' e)ᵀ (graphFBResolvent G G' e h A B γ z) :=
  rfl

/-- Governing sequence $(\mathbf{z}_k)$ for relocated graph-based forward-backward methods
(`\eqref{e:var-FB}`) with relocator family `Q`. -/
@[expose] noncomputable def graphIterZ {n : ℕ} (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    ℕ → PiLp 2 (fun _ : Fin (n - 1) ↦ X)
  | 0 => z₀
  | k + 1 => Q (γ (k + 1)) (γ k)
      (graphIterStepW G G' e h A B (θ k) (γ k) (lam k)
        (graphIterZ G G' e h A B Q θ γ lam z₀ k))

/-- Initial iterate `graphIterZ ... 0 = z₀`. -/
@[simp, grind =]
theorem graphIterZ_zero (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphIterZ G G' e h A B Q θ γ lam z₀ 0 = z₀ :=
  rfl

/-- Inductive step of `graphIterZ`. -/
@[simp, grind =]
theorem graphIterZ_succ (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (k : ℕ) :
    graphIterZ G G' e h A B Q θ γ lam z₀ (k + 1) = Q (γ (k + 1)) (γ k)
      (graphIterStepW G G' e h A B (θ k) (γ k) (lam k)
        (graphIterZ G G' e h A B Q θ γ lam z₀ k)) :=
  rfl

/-- Shadow resolvent sequence $(\mathbf{x}_k)$ (`\eqref{e:var-FB}`). -/
@[expose] noncomputable def graphIterX (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (k : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ X) :=
  graphFBResolvent G G' e h A B (γ k) (graphIterZ G G' e h A B Q θ γ lam z₀ k)

/-- Definitional unfolding of `graphIterX`. -/
theorem graphIterX_def (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (k : ℕ) :
    graphIterX G G' e h A B Q θ γ lam z₀ k =
      graphFBResolvent G G' e h A B (γ k) (graphIterZ G G' e h A B Q θ γ lam z₀ k) :=
  rfl

/-- Intermediate sequence $(\mathbf{w}_k)$ (`\eqref{e:var-FB}`). -/
@[expose] noncomputable def graphIterW (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (k : ℕ) :
    PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
  graphIterStepW G G' e h A B (θ k) (γ k) (lam k) (graphIterZ G G' e h A B Q θ γ lam z₀ k)

/-- Definitional unfolding of `graphIterW`. -/
theorem graphIterW_def (G G' : Digraph (Fin n))
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (k : ℕ) :
    graphIterW G G' e h A B Q θ γ lam z₀ k =
      graphIterStepW G G' e h A B (θ k) (γ k) (lam k)
        (graphIterZ G G' e h A B Q θ γ lam z₀ k) :=
  rfl

/-- **Generic convergence theorem for relocated graph-based forward-backward methods** (covering
Remark `\label{r:matrix-to-graph}` and Corollary `\label{p:graph-FPR-cheap}` / Remark
`\label{rema:cheap-Qname}`): under any fixed-point relocator `(Q, L)` with summable Lipschitz
excess $\sum_k (L_{\gamma_{k+1} \gets \gamma_k} - 1) < \infty$ on $\Gamma \subseteq (0, 4/\mu)$
and $\liminf_k (4 - \gamma_k \mu - 2 \lambda_k \theta_k) > 0$, the iterates $(\mathbf{z}_k)$,
$(\mathbf{w}_k)$, and $(\mathbf{x}_k)$ converge weakly to a fixed point and consensus zero
respectively. -/
theorem graphIter_convergence_of_relocator (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * graphCocoConstant G' e h β < 4)
    {Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X)}
    {L : ℝ → ℝ → ℝ} {θ γ lam : ℕ → ℝ} {γBar : ℝ}
    (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) {θMin θMax lamMin : ℝ}
    (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hQ : IsFixedPointRelocator Γ (fun δ ↦ graphFBOp G G' e h A B θMin δ) Q L)
    (hL_sum : Summable (fun k ↦ L (γ (k + 1)) (γ k) - 1))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - γ k * graphCocoConstant G' e h β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (graphFBOp G G' e h A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
          (graphIterZ G G' e h A B Q θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
          (graphIterW G G' e h A B Q θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
            kroneckerActLp (digraphIncMatrix G' e) zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (graphIterX G G' e h A B Q θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  have : NeZero n := ⟨by omega⟩
  have hStand := graphFB_isDistFBStand hG hG'_le hG'_conn e hh
  let M := digraphIncMatrix G' e
  let N := digraphInAdjMatrix G
  let P := graphMatrixP n
  let R := graphMatrixR n h
  let d := digraphHalfDegree G
  let Γ' : Set ℝ := (fun δ ↦ δ / 2) '' Γ
  let Q' : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
    fun δ γ' z ↦ (1 / 2 : ℝ) • Q (2 * δ) (2 * γ') ((2 : ℝ) • z)
  let L' : ℝ → ℝ → ℝ := fun δ γ' ↦ L (2 * δ) (2 * γ')
  let θ' : ℕ → ℝ := fun k ↦ θ k / 2
  let γ' : ℕ → ℝ := fun k ↦ γ k / 2
  let z₀' : PiLp 2 (fun _ : Fin (n - 1) ↦ X) := (1 / 2 : ℝ) • z₀
  have hΓ'_pos : ∀ δ ∈ Γ', 0 < δ := by rintro _ ⟨δ, hδ, rfl⟩; exact half_pos (hΓ_pos δ hδ)
  have hΓ'_upper : ∀ δ ∈ Γ', δ * fbCocoConstant P R M β < 2 := by
    rintro _ ⟨δ, hδ, rfl⟩
    rw [← graphCocoConstant_def]
    linarith [hΓ_upper δ hδ]
  have hQ' : IsFixedPointRelocator Γ' (fun δ ↦ fbOp d M N P R A B (θMin / 2) δ) Q' L' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨γ₁, hγ₁, rfl⟩ _ ⟨γ₂, hγ₂, rfl⟩
      have hb := hQ.bijOn hγ₁ hγ₂
      refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, fun y hy ↦ ?_⟩
      · have hz2 : (2 : ℝ) • z ∈ Function.fixedPoints (graphFBOp G G' e h A B θMin γ₁) := by
          rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh, smul_smul]
          simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hz
        have hmem := hb.mapsTo hz2
        rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh] at hmem
        dsimp only [Q']
        simpa [show 2 * (γ₁ / 2) = γ₁ by ring,
          show 2 * (γ₂ / 2) = γ₂ by ring] using hmem
      · have h1 : (2 : ℝ) • z₁ ∈ Function.fixedPoints (graphFBOp G G' e h A B θMin γ₁) := by
          rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh, smul_smul]
          simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hz₁
        have h2 : (2 : ℝ) • z₂ ∈ Function.fixedPoints (graphFBOp G G' e h A B θMin γ₁) := by
          rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh, smul_smul]
          simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hz₂
        have hEq2 := congrArg
          (fun u : PiLp 2 (fun _ : Fin (n - 1) ↦ X) ↦ (2 : ℝ) • u) hEq
        dsimp only [Q'] at hEq2
        simp only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
          show 2 * (γ₁ / 2) = γ₁ by ring, show 2 * (γ₂ / 2) = γ₂ by ring] at hEq2
        have hinj := hb.injOn h1 h2 hEq2
        have h12 := congrArg
          (fun u : PiLp 2 (fun _ : Fin (n - 1) ↦ X) ↦ (1 / 2 : ℝ) • u) hinj
        simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using h12
      · have hy2 : (2 : ℝ) • y ∈ Function.fixedPoints (graphFBOp G G' e h A B θMin γ₂) := by
          rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh, smul_smul]
          simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hy
        obtain ⟨x, hx, hfx⟩ := hb.surjOn hy2
        refine ⟨(1 / 2 : ℝ) • x, ?_, ?_⟩
        · rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh] at hx
          exact hx
        · dsimp only [Q']
          simp only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
            show 2 * (γ₁ / 2) = γ₁ by ring, show 2 * (γ₂ / 2) = γ₂ by ring, hfx,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num]
    · rintro _ ⟨γ₁, hγ₁, rfl⟩ z hz
      have hz2 : (2 : ℝ) • z ∈ Function.fixedPoints (graphFBOp G G' e h A B θMin γ₁) := by
        rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh, smul_smul]
        simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hz
      have hc : ContinuousOn (fun δ ↦ Q (2 * δ) γ₁ ((2 : ℝ) • z)) Γ' :=
        (hQ.continuousOn hγ₁ hz2).comp (continuous_const.mul continuous_id).continuousOn
          fun δ (hδ : δ ∈ Γ') ↦ by
            rcases hδ with ⟨u, hu, rfl⟩
            simpa [show 2 * (u / 2) = u by ring] using hu
      dsimp only [Q']
      rw [show 2 * (γ₁ / 2) = γ₁ by ring]
      exact hc.const_smul (1 / 2 : ℝ)
    · rintro _ ⟨γ₁, hγ₁, rfl⟩ _ ⟨γ₂, hγ₂, rfl⟩ _ ⟨γ₃, hγ₃, rfl⟩ z hz
      have hz2 : (2 : ℝ) • z ∈ Function.fixedPoints (graphFBOp G G' e h A B θMin γ₁) := by
        rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh, smul_smul]
        simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hz
      dsimp only [Q']
      simp only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
        show 2 * (γ₁ / 2) = γ₁ by ring, show 2 * (γ₂ / 2) = γ₂ by ring,
        show 2 * (γ₃ / 2) = γ₃ by ring]
      rw [hQ.comp_eq hγ₁ hγ₂ hγ₃ hz2]
    · rintro _ ⟨γ₁, hγ₁, rfl⟩ _ ⟨γ₂, hγ₂, rfl⟩
      refine ⟨?_, fun z w ↦ ?_⟩
      · simpa only [L', show 2 * (γ₁ / 2) = γ₁ by ring,
          show 2 * (γ₂ / 2) = γ₂ by ring] using hQ.one_le_lip hγ₁ hγ₂
      · dsimp only [Q', L']
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          show 2 * (γ₁ / 2) = γ₁ by ring, show 2 * (γ₂ / 2) = γ₂ by ring]
        have hle := hQ.norm_sub_le hγ₁ hγ₂ ((2 : ℝ) • z) ((2 : ℝ) • w)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] at hle
        linarith
  have hL'_sum : Summable (fun k ↦ L' (γ' (k + 1)) (γ' k) - 1) := by
    simpa only [L', γ', show ∀ k, 2 * (γ k / 2) = γ k from fun _ ↦ by ring] using hL_sum
  have hliminf' : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - γ' k * fbCocoConstant P R M β - 2 * lam k * θ' k : ℝ) : EReal)) atTop := by
    obtain ⟨δ₀, hδ₀_pos, k₀, hk₀⟩ := eventually_ge_of_pos_lt_liminf_graph hliminf
    refine lt_of_lt_of_le (EReal.coe_pos.mpr (half_pos hδ₀_pos))
      (Filter.le_liminf_of_le ⟨⊤, by simp⟩ (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩))
    rw [EReal.coe_le_coe_iff]
    dsimp only [γ', θ']
    rw [← graphCocoConstant_def]
    linarith [hk₀ k hk]
  obtain ⟨zBar', hzBar'_fix, hz'_weak, hw'_weak, _, _, _, _, hxBar_mem, hx_weak⟩ :=
    distFBIter_resolvent_asymptotics hn hStand hA hβ hB hzer hΓ'_pos hΓ'_upper z₀'
      (half_pos hθMin) (θMax := θMax / 2)
      (fun k ↦ ⟨by dsimp only [θ']; linarith [(hθ_bounds k).1],
        by dsimp only [θ']; linarith [(hθ_bounds k).2]⟩)
      hlamMin hlam_ge (fun k ↦ ⟨γ k, hγ_mem k, rfl⟩) ⟨γBar, hγBar_mem, rfl⟩
      (hγ_lim.div_const 2) hQ' hL'_sum hliminf'
  have hz_eq : ∀ k, distFBIterZ d M N P R A B Q' θ' γ' lam z₀' k =
      (1 / 2 : ℝ) • graphIterZ G G' e h A B Q θ γ lam z₀ k := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
      rw [distFBIterZ_succ, graphIterZ_succ, ih, distFBStepW_eq_affine]
      have hw_eq : (1 - lam r) • ((1 / 2 : ℝ) • graphIterZ G G' e h A B Q θ γ lam z₀ r) +
          lam r • fbOp d M N P R A B (θ' r) (γ' r)
            ((1 / 2 : ℝ) • graphIterZ G G' e h A B Q θ γ lam z₀ r) =
          (1 / 2 : ℝ) • graphIterStepW G G' e h A B (θ r) (γ r) (lam r)
            (graphIterZ G G' e h A B Q θ γ lam z₀ r) := by
        rw [← distFBStepW_eq_affine, distFBStepW_def, graphIterStepW_def,
          ← graphFBResolvent_eq_fbResolvent_half hG e hh, smul_sub]
        congr 1
        dsimp only [θ']
        rw [smul_smul]
        congr 1
        ring
      dsimp only [Q', γ']
      rw [hw_eq, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
        show 2 * (γ (r + 1) / 2) = γ (r + 1) by ring, show 2 * (γ r / 2) = γ r by ring]
  have hw_eq : ∀ k, distFBIterW d M N P R A B Q' θ' γ' lam z₀' k =
      (1 / 2 : ℝ) • graphIterW G G' e h A B Q θ γ lam z₀ k := fun k ↦ by
    rw [distFBIterW_def, graphIterW_def, hz_eq k, distFBStepW_def, graphIterStepW_def,
      ← graphFBResolvent_eq_fbResolvent_half hG e hh, smul_sub]
    congr 1
    dsimp only [θ']
    rw [smul_smul]
    congr 1
    ring
  have hx_eq : ∀ k, distFBIterX d M N P R A B Q' θ' γ' lam z₀' k =
      graphIterX G G' e h A B Q θ γ lam z₀ k := fun k ↦ by
    rw [distFBIterX_def, graphIterX_def, hz_eq k,
      ← graphFBResolvent_eq_fbResolvent_half hG e hh]
  refine ⟨(2 : ℝ) • zBar', fun θBar hθBar ↦ ?_, ?_, ?_, ?_⟩
  · rw [mem_fixedPoints_graphFBOp_iff_mem_fixedPoints_fbOp hG e hh, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    exact hzBar'_fix (θBar / 2) (half_pos hθBar)
  · have h2 : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
        ((2 : ℝ) • distFBIterZ d M N P R A B Q' θ' γ' lam z₀' k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) ((2 : ℝ) • zBar'))) := by
      simpa only [map_smul] using hz'_weak.const_smul (2 : ℝ)
    simpa only [hz_eq, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using h2
  · have h2 : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
        ((2 : ℝ) • distFBIterW d M N P R A B Q' θ' γ' lam z₀' k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) ((2 : ℝ) • zBar'))) := by
      simpa only [map_smul] using hw'_weak.const_smul (2 : ℝ)
    simpa only [hw_eq, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using h2
  · have hx_rew : resolvent (A ⟨0, by omega⟩) (γBar / 2 / d ⟨0, by omega⟩)
        ((d ⟨0, by omega⟩)⁻¹ • kroneckerActLp M zBar' ⟨0, by omega⟩) =
        resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
            kroneckerActLp M ((2 : ℝ) • zBar') ⟨0, by omega⟩) := by
      rw [kroneckerActLp_smul, PiLp.smul_apply, smul_smul]
      congr 1
      · dsimp only [d]; rw [digraphHalfDegree_def]; ring
      · congr 1; dsimp only [d]; rw [digraphHalfDegree_def, inv_div]; ring
    rw [hx_rew] at hxBar_mem hx_weak
    have hx_weak' : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
        (distFBIterX d M N P R A B Q' θ' γ' lam z₀' k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
          (WithLp.toLp 2 fun _ : Fin n ↦
            resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
              ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
                kroneckerActLp M ((2 : ℝ) • zBar') ⟨0, by omega⟩)))) := hx_weak
    simp_rw [hx_eq] at hx_weak'
    exact ⟨hxBar_mem, hx_weak'⟩

private lemma summable_graphRelocatorLipConst_sub_one (hn : 2 ≤ n)
    {G G' : Digraph (Fin n)} (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) (h : Fin n → Fin n)
    {β : ℝ} (hβ : 0 ≤ β) {γ : ℕ → ℝ} {γBar : ℝ} (hγ_pos : ∀ k, 0 < γ k)
    (hγBar_pos : 0 < γBar) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hpos : Summable (fun k ↦ max (γ (k + 1) - γ k) 0)) :
    Summable (fun k ↦ graphRelocatorLipConst G G' e h β (γ (k + 1)) (γ k) - 1) := by
  have hd_pos : ∀ i : Fin n, 0 < digraphHalfDegree G i := fun i ↦
    digraphHalfDegree_pos_of_connected hn (hG'_conn.mono
      (fun (u v : Fin n) (huv : G'.toSimpleGraphInclusive.Adj u v) ↦
        ⟨huv.1, huv.2.elim (fun a ↦ .inl (hG'_le a)) (fun a ↦ .inr (hG'_le a))⟩)) i
  let M := digraphIncMatrix G' e
  have hle : ∀ k : ℕ, graphRelocatorLipConst G G' e h β (γ (k + 1)) (γ k) - 1 ≤
      fbRelocatorLipConst (digraphHalfDegree G) M (digraphInAdjMatrix G) (graphMatrixP n)
        (graphMatrixR n h) β (γ (k + 1) / 2) (γ k / 2) - 1 := fun k ↦ by
    rw [graphRelocatorLipConst_def, fbRelocatorLipConst_def]
    refine sub_le_sub_right (max_le_max_left 1 ?_) 1
    rw [show (γ (k + 1) / 2) / (γ k / 2) = γ (k + 1) / γ k by ring]
    have he_le : Real.sqrt (∑ i : Fin n, fbResolventLipCoeff (digraphHalfDegree G) M
        (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ k / 2) i ^ 2) ≤
        eMapLipConst (digraphHalfDegree G) M (digraphInAdjMatrix G) (graphMatrixP n)
          (graphMatrixR n h) β (γ k / 2) := by
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      have hcoeff_nn : 0 ≤ fbResolventLipCoeff (digraphHalfDegree G) M (digraphInAdjMatrix G)
          (graphMatrixP n) (graphMatrixR n h) β (γ k / 2) i :=
        fbResolventLipCoeff_nonneg hd_pos M _ _ _ hβ (half_pos (hγ_pos k)).le i
      have hsum_nn : 0 ≤ ‖kroneckerActCLM (H := ℝ) (digraphInAdjMatrix G)‖ *
          ∑ j ∈ Finset.Iio i, fbResolventLipCoeff (digraphHalfDegree G) M
            (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ k / 2) j /
            digraphHalfDegree G j :=
        mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦
          div_nonneg (fbResolventLipCoeff_nonneg hd_pos M _ _ _ hβ (half_pos (hγ_pos k)).le j)
            (hd_pos j).le)
      exact pow_le_pow_left₀ hcoeff_nn (le_add_of_nonneg_right hsum_nn) 2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he_le
      (mul_nonneg (abs_nonneg _) (norm_nonneg (kroneckerActCLM (H := ℝ) M.pinv))))
  have hsum_fb := summable_fbRelocatorLipConst_sub_one hd_pos M (digraphInAdjMatrix G)
    (graphMatrixP n) (graphMatrixR n h) hβ
    (fun k ↦ half_pos (hγ_pos k)) (half_pos hγBar_pos) (hγ_lim.div_const 2)
    (by
      have hrew : (fun k ↦ max (γ (k + 1) / 2 - γ k / 2) 0) =
          fun k ↦ (1 / 2 : ℝ) * max (γ (k + 1) - γ k) 0 := by
        ext k
        rw [← sub_div, div_eq_mul_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, mul_comm _ (1 / 2),
          mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2), mul_zero]
      rw [hrew]
      exact hpos.mul_left _)
  have hnn : ∀ k : ℕ, 0 ≤ graphRelocatorLipConst G G' e h β (γ (k + 1)) (γ k) - 1 := fun k ↦ by
    rw [graphRelocatorLipConst_def]
    exact sub_nonneg.mpr (le_max_left _ _)
  exact Summable.of_nonneg_of_le hnn hle hsum_fb

/-- **Convergence of relocated graph-based forward-backward methods** (Remark
`\label{r:matrix-to-graph}`, `\eqref{e:graph-FPR}`) using the spanning-tree graph relocator
`graphRelocator`. -/
theorem graphIter_convergence (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * graphCocoConstant G' e h β < 4)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - γ k * graphCocoConstant G' e h β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (graphFBOp G G' e h A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
          (graphIterZ G G' e h A B (graphRelocator G G' e h A B) θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
          (graphIterW G G' e h A B (graphRelocator G G' e h A B) θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
            kroneckerActLp (digraphIncMatrix G' e) zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (graphIterX G G' e h A B (graphRelocator G G' e h A B) θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  have hQ := graphRelocator_isFixedPointRelocator hn hG hG'_le hG'_conn e hh hA hβ hB hθMin hΓ_pos
  have hL_sum := summable_graphRelocatorLipConst_sub_one hn hG'_le hG'_conn e h hβ.le
    (fun k ↦ hΓ_pos (γ k) (hγ_mem k)) (hΓ_pos γBar hγBar_mem) hγ_lim hγ_posPart
  exact graphIter_convergence_of_relocator hn hG hG'_le hG'_conn e hh hA hβ hB hzer hΓ_pos
    hΓ_upper z₀ hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hQ hL_sum hliminf

/-- Strong convergence specialization of `graphIter_convergence` when `X` is
finite-dimensional. -/
theorem graphIter_convergence_of_finiteDimensional (hn : 2 ≤ n) [FiniteDimensional ℝ X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected)
    (e : Fin (n - 1) ≃ {p : Fin n × Fin n // G'.Adj p.1 p.2}) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * graphCocoConstant G' e h β < 4)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - γ k * graphCocoConstant G' e h β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (graphFBOp G G' e h A B θBar γBar)) ∧
      Tendsto (graphIterZ G G' e h A B (graphRelocator G G' e h A B) θ γ lam z₀)
        atTop (𝓝 zBar) ∧
      Tendsto (graphIterW G G' e h A B (graphRelocator G G' e h A B) θ γ lam z₀)
        atTop (𝓝 zBar) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
            kroneckerActLp (digraphIncMatrix G' e) zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (graphIterX G G' e h A B (graphRelocator G G' e h A B) θ γ lam z₀)
          atTop (𝓝 (WithLp.toLp 2 fun _ : Fin n ↦ xBar))) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨zBar, hzBar_fix, hz_weak, hw_weak, hxBar_mem, hx_weak⟩ :=
    graphIter_convergence hn hG hG'_le hG'_conn e hh hA hβ hB hzer hΓ_pos hΓ_upper z₀
      hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hγ_posPart hliminf
  exact ⟨zBar, hzBar_fix,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz_weak,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hw_weak,
    hxBar_mem,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak⟩

end GraphRelocatorAndConvergence

end Papers.arxiv_2601_15531
