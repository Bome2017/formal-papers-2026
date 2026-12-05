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

public import Papers.arxiv_2601_15531.DistributedCheapRelocator
public import Papers.arxiv_2601_15531.GraphOperator

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# General Onto-Decomposition Graph Relocators and Convergence

Formalization of Remark `\label{r:matrix-to-graph}` (`\eqref{e:graph-FPR}` and
`\eqref{e:cheap-FPR-graph}`, `final-arxiv.tex` L769–779) in full generality for any connected
spanning subdigraph $G' \le G$ and any onto Laplacian decomposition $S \in \mathbb{R}^{n \times
(n-1)}$ (`IsOntoLapDecomp G' S`) of Atenas, Dao, and Tam (`arXiv:2601.15531v2`, *Variable Stepsize
Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point Iterations*):

1. **General onto-decomposition relocator `\eqref{e:graph-FPR}`**: `graphEMapTildeOfMatrix`,
   `graphRelocatorOfMatrix`, `graphRelocatorOfMatrixLipConst`, fixed-point agreement, global
   Lipschitz bound, and `graphRelocatorOfMatrix_isFixedPointRelocator`.
2. **Inexpensive onto-decomposition relocator `\eqref{e:cheap-FPR-graph}`**:
   `graphCheapRelocatorOfMatrix`, `graphCheapRelocatorOfMatrixLipConst`, fixed-point agreement,
   global Lipschitz bound, `graphCheapRelocatorOfMatrix_isFixedPointRelocator`, and resolvent
   recycling `graphCheapRelocatorOfMatrix_recycle` (`\eqref{e:recycle}`).
3. **General onto-decomposition relocated iterations and convergence**:
   `graphIterOfMatrixStepW`, `graphIterOfMatrixZ`, `graphIterOfMatrixX`, `graphIterOfMatrixW`,
   generic convergence `graphIterOfMatrix_convergence_of_relocator`, convergence for
   `graphRelocatorOfMatrix` (`graphIterOfMatrix_convergence`), convergence and resolvent recycling
   for `graphCheapRelocatorOfMatrix` (`graphIterOfMatrix_cheap_convergence`,
   `graphIterOfMatrixX_succ_zero_cheap`), and finite-dimensional strong specializations.
4. **Non-tree witness**: `graphOntoRelocators_nontree_witness` constructing a non-tree connected
   ordered digraph $G' = K_3^<$ (3 arcs on 3 vertices) together with an onto Laplacian
   decomposition `IsOntoLapDecomp G' S` (via `exists_isOntoLapDecomp`) and simultaneously
   inhabiting both `\eqref{e:graph-FPR}` and `\eqref{e:cheap-FPR-graph}` and `\eqref{e:recycle}`.

## Main definitions

- `graphEMapTildeOfMatrix`, `graphRelocatorOfMatrix`, `graphRelocatorOfMatrixLipConst`
- `graphCheapRelocatorOfMatrix`, `graphCheapRelocatorOfMatrixLipConst`
- `graphIterOfMatrixStepW`, `graphIterOfMatrixZ`, `graphIterOfMatrixX`, `graphIterOfMatrixW`

## Main results

- `graphRelocatorOfMatrix_isFixedPointRelocator`
- `graphCheapRelocatorOfMatrix_isFixedPointRelocator`, `graphCheapRelocatorOfMatrix_recycle`
- `graphIterOfMatrix_convergence_of_relocator`, `graphIterOfMatrix_convergence`,
  `graphIterOfMatrix_cheap_convergence`, `graphIterOfMatrixX_succ_zero_cheap`,
  `graphIterOfMatrix_convergence_of_finiteDimensional`,
  `graphIterOfMatrix_cheap_convergence_of_finiteDimensional`
- `graphOntoRelocators_nontree_witness`

## Source correspondence

- Section 5.1, Remark `\label{r:matrix-to-graph}` (`final-arxiv.tex`
  L769–779): `\eqref{e:graph-FPR}` (`graphRelocatorOfMatrix`,
  `graphRelocatorOfMatrix_isFixedPointRelocator`, `graphIterOfMatrix_convergence`) and
  `\eqref{e:cheap-FPR-graph}` (`graphCheapRelocatorOfMatrix`,
  `graphCheapRelocatorOfMatrix_isFixedPointRelocator`, `graphCheapRelocatorOfMatrix_recycle`,
  `graphIterOfMatrix_cheap_convergence`) for arbitrary connected spanning subgraphs $G' \le G$
  and arbitrary onto Laplacian decompositions $S$.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_15531

open MonotoneOperator

section OntoRelocators

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private lemma eventually_ge_of_pos_lt_liminf_onto {f : ℕ → ℝ}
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

private lemma nearestPointProj_range_nonexpansive_onto {m : ℕ} [CompleteSpace X]
    (S : Matrix (Fin n) (Fin m) ℝ) (y₁ y₂ : PiLp 2 (fun _ : Fin n ↦ X)) :
    ‖Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) S)) y₁ -
      Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) S)) y₂‖ ≤ ‖y₁ - y₂‖ := by
  let R : Set (PiLp 2 (fun _ : Fin n ↦ X)) := Set.range (kroneckerActLp (H := X) S)
  have hR_ne : R.Nonempty := ⟨0, 0, kroneckerActLp_zero_vec S⟩
  have hR_closed : IsClosed R := by
    have heq : R = {y : PiLp 2 (fun _ : Fin n ↦ X) |
        kroneckerActCLM (H := X) (S * S.pinv) y = y} := by
      ext y
      refine ⟨?_, fun hy ↦ ⟨kroneckerActLp S.pinv y, ?_⟩⟩
      · rintro ⟨z, rfl⟩
        simp only [Set.mem_ofPred_eq, kroneckerActCLM_apply]
        rw [← kroneckerActLp_mul, Matrix.mul_pinv_mul_self]
      · simp only [Set.mem_ofPred_eq, kroneckerActCLM_apply] at hy
        exact (kroneckerActLp_mul S S.pinv y).symm.trans hy
    rw [heq]
    exact isClosed_eq (kroneckerActCLM (S * S.pinv)).continuous continuous_id
  have hR_conv : Convex ℝ R := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ a b _ _ _
    exact ⟨a • u + b • v, by rw [kroneckerActLp_add, kroneckerActLp_smul, kroneckerActLp_smul]⟩
  have hfirm : IsFirmlyNonexpansive (Metric.nearestPointProj R) := by
    rw [← funext (resolvent_convexNormalCone_eq_nearestPointProj hR_ne hR_closed hR_conv one_pos)]
    exact (isMaximalMonotone_convexNormalCone hR_ne hR_closed
      hR_conv).isFirmlyNonexpansive_resolvent one_pos
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    hfirm.lipschitzWith_one.dist_le_mul y₁ y₂

private lemma halfDegree_sub_sum_inAdj {G : Digraph (Fin n)} (hG : IsOrderedDigraph G)
    (i : Fin n) :
    digraphHalfDegree G i - ∑ j ∈ Finset.Iio i, digraphInAdjMatrix G i j =
      (digraphDegree G i - 2 * (G.inDegree i : ℝ)) / 2 := by
  classical
  have htri : IsStrictlyLowerTriangular (digraphInAdjMatrix G) := fun a b hab ↦ by
    simp only [digraphInAdjMatrix_apply]
    rw [ite_eq_right_iff]
    intro hadj
    exact absurd (Fin.lt_def.mp (hG.lt hadj)) (not_lt.mpr hab)
  have hN_in : ∑ j ∈ Finset.Iio i, digraphInAdjMatrix G i j = (G.inDegree i : ℝ) := by
    have h1 : ∑ j ∈ Finset.Iio i, digraphInAdjMatrix G i j =
        ∑ j : Fin n, digraphInAdjMatrix G i j := by
      simpa only [smul_eq_mul, mul_one] using
        (htri.sum_eq_sum_lt (fun _ ↦ (1 : ℝ)) i).symm
    rw [h1]
    simp_rw [digraphInAdjMatrix_apply]
    rw [Digraph.inDegree_eq_card_filter, Finset.sum_boole]
  rw [hN_in, digraphHalfDegree_def]
  ring

/-! ### 1. General Onto-Decomposition Relocator (`\eqref{e:graph-FPR}`) -/

/-- Rescaled auxiliary mapping $\tilde{\mathbf{e}}^\gamma(\mathbf{z}) =
P_{\mathrm{ran}(\mathbf{S})}\bigl((\kappa_i - 2\kappa_i^+)\mathbf{x}_i^\gamma(\mathbf{z})
\bigr)_{i=1}^n \in X^n$ from Remark `\label{r:matrix-to-graph}` (`\eqref{e:graph-FPR}`) for an
arbitrary matrix $S \in \mathbb{R}^{n \times m}$. -/
@[expose] noncomputable def graphEMapTildeOfMatrix {m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (γ : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    PiLp 2 (fun _ : Fin n ↦ X) :=
  Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) S))
    (WithLp.toLp 2 fun i : Fin n ↦
      (digraphDegree G i - 2 * (G.inDegree i : ℝ)) • graphFBResolventOfMatrix G S h A B γ z i)

/-- General onto-decomposition graph fixed-point relocator `\eqref{e:graph-FPR}` (Remark
`\label{r:matrix-to-graph}`):
$\tilde{Q}_{\delta \gets \gamma}(\mathbf{z}) = \frac{\delta}{\gamma} \mathbf{z} +
\bigl(1 - \frac{\delta}{\gamma}\bigr)\mathbf{S}^\dagger \tilde{\mathbf{e}}^\gamma(\mathbf{z})$. -/
@[expose] noncomputable def graphRelocatorOfMatrix {m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (δ γ : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    PiLp 2 (fun _ : Fin m ↦ X) :=
  (δ / γ) • z + (1 - δ / γ) •
    kroneckerActLp S.pinv (graphEMapTildeOfMatrix G S h A B γ z)

/-- Lipschitz constant for `graphRelocatorOfMatrix` inherited from Proposition `\label{p:FPR-Q}`
(Remark `\label{r:matrix-to-graph}`). -/
@[expose] noncomputable def graphRelocatorOfMatrixLipConst {n m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (β δ γ : ℝ) : ℝ :=
  max 1 (δ / γ + |1 - δ / γ| * ‖kroneckerActCLM (H := ℝ) S.pinv‖ *
    Real.sqrt (∑ i : Fin n, fbResolventLipCoeff (digraphHalfDegree G) S
      (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ / 2) i ^ 2))

/-- At a fixed point of `graphFBOpOfMatrix`, all resolvent coordinates agree and
`graphEMapTildeOfMatrix` drops the orthogonal projection onto $\mathrm{ran}(\mathbf{S})$. -/
theorem graphEMapTildeOfMatrix_eq_of_mem_fixedPoints [NeZero n]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) {θ γ : ℝ} (hθ : 0 < θ)
    {z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)}
    (hz : z ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θ γ)) :
    ∃ xBar : X, (∀ i : Fin n, graphFBResolventOfMatrix G S h A B γ z i = xBar) ∧
      ∀ i : Fin n, graphEMapTildeOfMatrix G S h A B γ z i =
        (digraphDegree G i - 2 * (G.inDegree i : ℝ)) • xBar := by
  classical
  obtain ⟨xBar, hx⟩ :=
    (mem_fixedPoints_graphFBOpOfMatrix_iff_const hG hG'_le hG'_conn hS hh A B hθ).mp hz
  refine ⟨xBar, hx, fun i ↦ ?_⟩
  let v : PiLp 2 (fun _ : Fin n ↦ X) :=
    WithLp.toLp 2 fun k : Fin n ↦
      (digraphDegree G k - 2 * (G.inDegree k : ℝ)) • graphFBResolventOfMatrix G S h A B γ z k
  have hv_sum : ∑ k : Fin n, v k = 0 := by
    simp_rw [show ∀ k, v k = (digraphDegree G k - 2 * (G.inDegree k : ℝ)) • xBar from
      fun k ↦ by dsimp [v]; rw [hx k], ← Finset.sum_smul,
      sum_digraphDegree_sub_two_inDegree, zero_smul]
  have hker := ker_transpose_eq_span_of_mul_transpose_eq_lapMatrix (hG.mono hG'_le).isOriented
    hG'_conn hS.mul_transpose_eq_lapMatrix
  have hv_mem := (mem_range_kroneckerActLp_iff hker).mpr hv_sum
  change Metric.nearestPointProj (Set.range (kroneckerActLp (H := X) S)) v i = _
  rw [Metric.nearestPointProj_of_mem hv_mem]
  change (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
    graphFBResolventOfMatrix G S h A B γ z i = _
  rw [hx i]

/-- On fixed points of `graphFBOpOfMatrix`, `graphRelocatorOfMatrix` matches `2 • fbRelocator`
under the `(1/2)` change of variables. -/
theorem graphRelocatorOfMatrix_eqOn_fixedPoints [NeZero n] [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) {θ δ γ : ℝ} (hθ : 0 < θ)
    {z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)}
    (hz : z ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θ γ)) :
    graphRelocatorOfMatrix G S h A B δ γ z =
      (2 : ℝ) • fbRelocator (digraphHalfDegree G) S (digraphInAdjMatrix G)
        (graphMatrixP n) (graphMatrixR n h) A B (δ / 2) (γ / 2) ((1 / 2 : ℝ) • z) := by
  classical
  have hker := ker_transpose_eq_span_of_mul_transpose_eq_lapMatrix (hG.mono hG'_le).isOriented
    hG'_conn hS.mul_transpose_eq_lapMatrix
  have hStand := graphFB_isDistFBStand_of_ontoDecomp hG hG'_le hG'_conn hS hh
  obtain ⟨xBar, hxG, heT⟩ :=
    graphEMapTildeOfMatrix_eq_of_mem_fixedPoints hG hG'_le hG'_conn hS hh A B hθ hz
  have hz' : (1 / 2 : ℝ) • z ∈ Function.fixedPoints (fbOp (digraphHalfDegree G) S
      (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) A B (θ / 2) (γ / 2)) :=
    (mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh A B θ γ z).mp hz
  obtain ⟨xBar', hxFB, heFB⟩ := eMap_eq_of_mem_fixedPoints_fbOp hker
    hStand.strictlyLowerTriangular_N hStand.sum_N_eq_sum_d (half_pos hθ) hz'
  have hxBar_eq : xBar' = xBar := by
    have h0 := hxFB ⟨0, NeZero.pos n⟩
    rw [← graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh] at h0
    exact h0.symm.trans (hxG ⟨0, NeZero.pos n⟩)
  have he_scale : graphEMapTildeOfMatrix G S h A B γ z =
      (2 : ℝ) • eMap (digraphHalfDegree G) S (digraphInAdjMatrix G)
        (graphMatrixP n) (graphMatrixR n h) A B (γ / 2) ((1 / 2 : ℝ) • z) := by
    ext i
    rw [PiLp.smul_apply, heT i, heFB i, hxBar_eq, smul_smul, halfDegree_sub_sum_inAdj hG i]
    congr 1
    ring
  have hdg : δ / 2 / (γ / 2) = δ / γ := by
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ two_ne_zero]
  dsimp only [graphRelocatorOfMatrix]
  rw [fbRelocator_def, he_scale, kroneckerActLp_smul, smul_add]
  simp only [smul_smul, hdg]
  rw [show (2 : ℝ) * (δ / γ * (1 / 2)) = δ / γ by ring,
    show (2 : ℝ) * (1 - δ / γ) = (1 - δ / γ) * 2 by ring]

/-- Global Lipschitz bound for `graphRelocatorOfMatrix` with constant
`graphRelocatorOfMatrixLipConst`. -/
theorem graphRelocatorOfMatrix_norm_sub_le (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) (S : Matrix (Fin n) (Fin (n - 1)) ℝ)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β δ γ : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hδ : 0 < δ) (hγ : 0 < γ) (z w : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    ‖graphRelocatorOfMatrix G S h A B δ γ z - graphRelocatorOfMatrix G S h A B δ γ w‖ ≤
      graphRelocatorOfMatrixLipConst G S h β δ γ * ‖z - w‖ := by
  have hd_pos : ∀ i : Fin n, 0 < digraphHalfDegree G i := fun i ↦
    digraphHalfDegree_pos_of_connected hn (hG'_conn.mono
      (fun (u v : Fin n) (huv : G'.toSimpleGraphInclusive.Adj u v) ↦
        ⟨huv.1, huv.2.elim (fun a ↦ .inl (hG'_le a)) (fun a ↦ .inr (hG'_le a))⟩)) i
  have hB_lip : ∀ j, ∀ x y : X, ‖B j x - B j y‖ ≤ β * ‖x - y‖ := fun j x y ↦ by
    simpa [inv_inv] using (hB j).norm_sub_le (inv_pos.mpr hβ) x y
  let Le := Real.sqrt (∑ i : Fin n, fbResolventLipCoeff (digraphHalfDegree G) S
    (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ / 2) i ^ 2)
  have he_lip : ‖graphEMapTildeOfMatrix G S h A B γ z -
      graphEMapTildeOfMatrix G S h A B γ w‖ ≤ Le * ‖z - w‖ := by
    have hproj := nearestPointProj_range_nonexpansive_onto S
      (WithLp.toLp 2 fun i : Fin n ↦
        (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
          graphFBResolventOfMatrix G S h A B γ z i)
      (WithLp.toLp 2 fun i : Fin n ↦
        (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
          graphFBResolventOfMatrix G S h A B γ w i)
    refine hproj.trans ?_
    have hsq : ‖WithLp.toLp 2 (fun i : Fin n ↦
          (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
            graphFBResolventOfMatrix G S h A B γ z i) -
        WithLp.toLp 2 (fun i : Fin n ↦
          (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
            graphFBResolventOfMatrix G S h A B γ w i)‖ ^ 2 ≤
        (Le * ‖z - w‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : ‖(digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
          (graphFBResolventOfMatrix G S h A B γ z i -
            graphFBResolventOfMatrix G S h A B γ w i)‖ ≤
          fbResolventLipCoeff (digraphHalfDegree G) S (digraphInAdjMatrix G) (graphMatrixP n)
            (graphMatrixR n h) β (γ / 2) i * ‖z - w‖ := by
        rw [norm_smul, Real.norm_eq_abs, graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh,
          graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh]
        have hres := norm_fbResolvent_sub_le (M := S) (N := digraphInAdjMatrix G)
          (P := graphMatrixP n) (R := graphMatrixR n h) hA hd_pos hβ.le hB_lip (half_pos hγ)
          ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • w) i
        have hzw : ‖(1 / 2 : ℝ) • z - (1 / 2 : ℝ) • w‖ = (1 / 2 : ℝ) * ‖z - w‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [hzw] at hres
        have hdeg_le := abs_digraphDegree_sub_two_inDegree_le G i
        have hpos_deg : 0 ≤ digraphDegree G i := by
          linarith [hd_pos i, digraphHalfDegree_def G i]
        calc |digraphDegree G i - 2 * (G.inDegree i : ℝ)| * _
            ≤ digraphDegree G i * ((fbResolventLipCoeff (digraphHalfDegree G) S
                (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ / 2) i /
                digraphHalfDegree G i) * ((1 / 2 : ℝ) * ‖z - w‖)) :=
              mul_le_mul hdeg_le hres (norm_nonneg _) hpos_deg
          _ = fbResolventLipCoeff (digraphHalfDegree G) S (digraphInAdjMatrix G)
                (graphMatrixP n) (graphMatrixR n h) β (γ / 2) i * ‖z - w‖ := by
              have hd_eq : digraphHalfDegree G i = digraphDegree G i / 2 :=
                digraphHalfDegree_def G i
              have hk_pos : digraphDegree G i ≠ 0 := by linarith [hd_pos i]
              rw [hd_eq]; field_simp [hk_pos]
      simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, ← smul_sub, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) hcoord 2
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hpinv : ‖kroneckerActLp S.pinv (graphEMapTildeOfMatrix G S h A B γ z -
      graphEMapTildeOfMatrix G S h A B γ w)‖ ≤
      ‖kroneckerActCLM (H := ℝ) S.pinv‖ * (Le * ‖z - w‖) := by
    rw [← kroneckerActCLM_apply]
    exact ((kroneckerActCLM (H := X) S.pinv).le_opNorm _).trans
      (mul_le_mul (opNorm_kroneckerActCLM_le_spectral S.pinv) he_lip (norm_nonneg _)
        (norm_nonneg _))
  have hdiff : graphRelocatorOfMatrix G S h A B δ γ z - graphRelocatorOfMatrix G S h A B δ γ w =
      (δ / γ) • (z - w) + (1 - δ / γ) • kroneckerActLp S.pinv
        (graphEMapTildeOfMatrix G S h A B γ z - graphEMapTildeOfMatrix G S h A B γ w) := by
    dsimp only [graphRelocatorOfMatrix]
    rw [kroneckerActLp_sub, smul_sub, smul_sub]
    abel
  rw [hdiff]
  calc ‖(δ / γ) • (z - w) + (1 - δ / γ) • kroneckerActLp S.pinv
          (graphEMapTildeOfMatrix G S h A B γ z - graphEMapTildeOfMatrix G S h A B γ w)‖
      ≤ ‖(δ / γ) • (z - w)‖ + ‖(1 - δ / γ) • kroneckerActLp S.pinv
          (graphEMapTildeOfMatrix G S h A B γ z - graphEMapTildeOfMatrix G S h A B γ w)‖ :=
        norm_add_le _ _
    _ = (δ / γ) * ‖z - w‖ + |1 - δ / γ| * ‖kroneckerActLp S.pinv
          (graphEMapTildeOfMatrix G S h A B γ z - graphEMapTildeOfMatrix G S h A B γ w)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hγ.le), Real.norm_eq_abs]
    _ ≤ (δ / γ) * ‖z - w‖ +
          |1 - δ / γ| * (‖kroneckerActCLM (H := ℝ) S.pinv‖ * (Le * ‖z - w‖)) := by
        gcongr
    _ = (δ / γ + |1 - δ / γ| * ‖kroneckerActCLM (H := ℝ) S.pinv‖ * Le) * ‖z - w‖ := by ring
    _ ≤ graphRelocatorOfMatrixLipConst G S h β δ γ * ‖z - w‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- **Remark `\label{r:matrix-to-graph}` (`\eqref{e:graph-FPR}`)**: for any connected spanning
subdigraph `G' ≤ G` and any onto Laplacian decomposition `S` of `G'`, `graphRelocatorOfMatrix`
defines fixed-point relocators for `graphFBOpOfMatrix` on any `Γ ⊆ (0, ∞)`. -/
theorem graphRelocatorOfMatrix_isFixedPointRelocator (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ (fun γ ↦ graphFBOpOfMatrix G S h A B θ γ)
      (graphRelocatorOfMatrix G S h A B) (graphRelocatorOfMatrixLipConst G S h β) := by
  have : NeZero n := ⟨by omega⟩
  have hStand := graphFB_isDistFBStand_of_ontoDecomp hG hG'_le hG'_conn hS hh
  let N := digraphInAdjMatrix G
  let P := graphMatrixP n
  let R := graphMatrixR n h
  let d := digraphHalfDegree G
  let Γ' : Set ℝ := (fun γ ↦ γ / 2) '' Γ
  have hΓ'_pos : Γ' ⊆ Set.Ioi 0 := by
    rintro _ ⟨γ, hγ, rfl⟩; exact half_pos (hΓ hγ)
  have hfb := fbRelocator_isFixedPointRelocator_of_stand hn hStand hA hβ hB (half_pos hθ) hΓ'_pos
  let Q₀ : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X) :=
    fun δ γ z ↦ (2 : ℝ) • fbRelocator d S N P R A B (δ / 2) (γ / 2) ((1 / 2 : ℝ) • z)
  have hQ₀_bij : ∀ γ ∈ Γ, ∀ δ ∈ Γ, Set.BijOn (Q₀ δ γ)
      (Function.fixedPoints (graphFBOpOfMatrix G S h A B θ γ))
      (Function.fixedPoints (graphFBOpOfMatrix G S h A B θ δ)) := by
    intro γ hγ δ hδ
    have hb := hfb.bijOn ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, fun y hy ↦ ?_⟩
    · rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh] at hz ⊢
      dsimp only [Q₀]
      rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      exact hb.mapsTo hz
    · rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh] at hz₁ hz₂
      have hEq' := congrArg (fun u : PiLp 2 (fun _ : Fin (n - 1) ↦ X) ↦ (1 / 2 : ℝ) • u) hEq
      dsimp only [Q₀] at hEq'
      simp only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hEq'
      have hinj := hb.injOn hz₁ hz₂ hEq'
      have hmul2 := congrArg (fun u : PiLp 2 (fun _ : Fin (n - 1) ↦ X) ↦ (2 : ℝ) • u) hinj
      simpa only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using hmul2
    · rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh] at hy
      obtain ⟨x', hx', hfx'⟩ := hb.surjOn hy
      refine ⟨(2 : ℝ) • x', ?_, ?_⟩
      · rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh, smul_smul]
        simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hx'
      · dsimp only [Q₀]
        rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, hfx', smul_smul,
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  have hQ₀_cont : ∀ γ ∈ Γ, ∀ z ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θ γ),
      ContinuousOn (fun δ ↦ Q₀ δ γ z) Γ := by
    intro γ hγ z hz
    rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh] at hz
    have hc : ContinuousOn
        (fun δ ↦ fbRelocator d S N P R A B (δ / 2) (γ / 2) ((1 / 2 : ℝ) • z)) Γ :=
      (hfb.continuousOn ⟨γ, hγ, rfl⟩ hz).comp
        (continuous_id.div_const (2 : ℝ)).continuousOn (fun δ hδ ↦ ⟨δ, hδ, rfl⟩)
    exact hc.const_smul (2 : ℝ)
  have hQ₀_comp : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ ε ∈ Γ,
      ∀ z ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θ γ),
        Q₀ ε δ (Q₀ δ γ z) = Q₀ ε γ z := by
    intro γ hγ δ hδ ε hε z hz
    rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh] at hz
    dsimp only [Q₀]
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      hfb.comp_eq ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩ ⟨ε, hε, rfl⟩ hz]
  have hQ₀_reloc : IsFixedPointRelocator Γ (fun γ ↦ graphFBOpOfMatrix G S h A B θ γ)
      Q₀ (fun δ γ ↦ fbRelocatorLipConst d S N P R β (δ / 2) (γ / 2)) :=
    ⟨hQ₀_bij, hQ₀_cont, hQ₀_comp, fun γ hγ δ hδ ↦
      ⟨hfb.one_le_lip ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩, fun z w ↦ by
        dsimp only [Q₀]
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        have hle := hfb.norm_sub_le ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩ ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • w)
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at hle
        linarith⟩⟩
  refine hQ₀_reloc.of_eqOn ?_ ?_
  · intro γ _ δ _ z hz
    exact graphRelocatorOfMatrix_eqOn_fixedPoints hG hG'_le hG'_conn hS hh A B hθ hz
  · intro γ hγ δ hδ
    exact ⟨le_max_left _ _, fun z w ↦
      graphRelocatorOfMatrix_norm_sub_le hn hG hG'_le hG'_conn S hh hA hβ hB
        (hΓ hδ) (hΓ hγ) z w⟩

/-! ### 2. Inexpensive Onto-Decomposition Relocator (`\eqref{e:cheap-FPR-graph}`) -/

/-- Inexpensive onto-decomposition graph fixed-point relocator `\eqref{e:cheap-FPR-graph}`
(Remark `\label{r:matrix-to-graph}` + Proposition `\label{p:graph-FPR-cheap-gen}`):
$Q'_{\delta \gets \gamma}(\mathbf{z}) = \frac{\delta}{\gamma} \mathbf{z} +
\bigl(1 - \frac{\delta}{\gamma}\bigr)\mathbf{S}^\dagger\bigl[(\kappa_i - 2\kappa_i^+)_{i=1}^n
\otimes \mathbf{x}_1^\gamma(\mathbf{z})\bigr]$. -/
@[expose] noncomputable def graphCheapRelocatorOfMatrix [NeZero n] {m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (δ γ : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    PiLp 2 (fun _ : Fin m ↦ X) :=
  (δ / γ) • z + (1 - δ / γ) • kroneckerActLp S.pinv
    (WithLp.toLp 2 fun i : Fin n ↦
      (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
        graphFBResolventOfMatrix G S h A B γ z 0)

/-- Closed-form Lipschitz constant for `graphCheapRelocatorOfMatrix` (`\eqref{eq:cheap-Lip}` under
the graph change of variables):
$\mathcal{L}_{\delta \gets \gamma} = \max\Bigl\{1, \frac{\delta}{\gamma} +
\bigl|1 - \frac{\delta}{\gamma}\bigr| \frac{\|(S_{1j})_{j=1}^m\|
\|S^\dagger(\kappa_i - 2\kappa_i^+)_{i=1}^n\|}{\kappa_1}\Bigr\}$. -/
@[expose] noncomputable def graphCheapRelocatorOfMatrixLipConst {n m : ℕ} [NeZero n]
    (G : Digraph (Fin n)) (S : Matrix (Fin n) (Fin m) ℝ) (δ γ : ℝ) : ℝ :=
  max 1 (δ / γ + |1 - δ / γ| *
    (‖WithLp.toLp 2 (fun j : Fin m ↦ S 0 j)‖ *
      ‖WithLp.toLp 2 (S.pinv *ᵥ fun i : Fin n ↦
        digraphDegree G i - 2 * (G.inDegree i : ℝ))‖ / digraphDegree G 0))

/-- Change-of-variables bridge: `graphCheapRelocatorOfMatrix` equals `2 • fbCheapRelocator` at
`(δ / 2, γ / 2, (1 / 2) • z)` for any ordered digraph `G` and matrix `S`. -/
theorem graphCheapRelocatorOfMatrix_eq_two_smul_fbCheapRelocator_half [NeZero n] {m : ℕ}
    {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) (S : Matrix (Fin n) (Fin m) ℝ)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X) (δ γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    graphCheapRelocatorOfMatrix G S h A B δ γ z =
      (2 : ℝ) • fbCheapRelocator (digraphHalfDegree G) S (digraphInAdjMatrix G)
        (graphMatrixP n) (graphMatrixR n h) A B (δ / 2) (γ / 2) ((1 / 2 : ℝ) • z) := by
  have hvec : (WithLp.toLp 2 fun i : Fin n ↦
        (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
          graphFBResolventOfMatrix G S h A B γ z 0) =
      (2 : ℝ) • WithLp.toLp 2 fun i : Fin n ↦
        (digraphHalfDegree G i - ∑ j ∈ Finset.Iio i, digraphInAdjMatrix G i j) •
          fbResolvent (digraphHalfDegree G) S (digraphInAdjMatrix G)
            (graphMatrixP n) (graphMatrixR n h) A B (γ / 2) ((1 / 2 : ℝ) • z) 0 := by
    ext i
    rw [PiLp.smul_apply]
    change (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
        graphFBResolventOfMatrix G S h A B γ z 0 =
      (2 : ℝ) • ((digraphHalfDegree G i - ∑ j ∈ Finset.Iio i, digraphInAdjMatrix G i j) •
        fbResolvent (digraphHalfDegree G) S (digraphInAdjMatrix G)
          (graphMatrixP n) (graphMatrixR n h) A B (γ / 2) ((1 / 2 : ℝ) • z) 0)
    rw [graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh, halfDegree_sub_sum_inAdj hG i,
      smul_smul]
    congr 1
    ring
  have hdg : δ / 2 / (γ / 2) = δ / γ := by
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ two_ne_zero]
  dsimp only [graphCheapRelocatorOfMatrix]
  rw [fbCheapRelocator_eq, hvec, kroneckerActLp_smul, smul_add]
  simp only [smul_smul, hdg]
  rw [show (2 : ℝ) * (δ / γ * (1 / 2)) = δ / γ by ring,
    show (2 : ℝ) * (1 - δ / γ) = (1 - δ / γ) * 2 by ring]

/-- Exact Lipschitz-constant identity: `graphCheapRelocatorOfMatrixLipConst G S δ γ` equals
`fbCheapRelocatorLipConst (digraphHalfDegree G) S (digraphInAdjMatrix G) (δ / 2) (γ / 2)`. -/
theorem graphCheapRelocatorOfMatrixLipConst_eq_fbCheap [NeZero n] {m : ℕ}
    {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) (S : Matrix (Fin n) (Fin m) ℝ) (δ γ : ℝ) :
    graphCheapRelocatorOfMatrixLipConst G S δ γ =
      fbCheapRelocatorLipConst (digraphHalfDegree G) S (digraphInAdjMatrix G) (δ / 2) (γ / 2) := by
  have hvec : (fun i : Fin n ↦ digraphHalfDegree G i - ∑ j ∈ Finset.Iio i,
        digraphInAdjMatrix G i j) =
      (1 / 2 : ℝ) • fun i : Fin n ↦ digraphDegree G i - 2 * (G.inDegree i : ℝ) := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul, halfDegree_sub_sum_inAdj hG i]
    ring
  have hmul : WithLp.toLp 2 (S.pinv *ᵥ fun i : Fin n ↦
        digraphHalfDegree G i - ∑ j ∈ Finset.Iio i, digraphInAdjMatrix G i j) =
      (1 / 2 : ℝ) • WithLp.toLp 2 (S.pinv *ᵥ fun i : Fin n ↦
        digraphDegree G i - 2 * (G.inDegree i : ℝ)) := by
    rw [hvec, Matrix.mulVec_smul]
    rfl
  have hnorm : ‖WithLp.toLp 2 (S.pinv *ᵥ fun i : Fin n ↦
        digraphHalfDegree G i - ∑ j ∈ Finset.Iio i, digraphInAdjMatrix G i j)‖ =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (S.pinv *ᵥ fun i : Fin n ↦
        digraphDegree G i - 2 * (G.inDegree i : ℝ))‖ := by
    rw [hmul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hdg : δ / 2 / (γ / 2) = δ / γ := by
    rw [div_div_eq_mul_div, div_mul_cancel₀ _ two_ne_zero]
  dsimp only [graphCheapRelocatorOfMatrixLipConst]
  rw [fbCheapRelocatorLipConst_eq, hnorm, hdg, digraphHalfDegree_def]
  congr 2
  ring

/-- Global Lipschitz bound for `graphCheapRelocatorOfMatrix` with constant
`graphCheapRelocatorOfMatrixLipConst`. -/
theorem graphCheapRelocatorOfMatrix_norm_sub_le [NeZero n] {m : ℕ} [CompleteSpace X]
    {G : Digraph (Fin n)} (hG : IsOrderedDigraph G) (S : Matrix (Fin n) (Fin m) ℝ)
    {h : Fin n → Fin n} (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} (hA₀ : IsMaximalMonotone (A 0)) (hκ₀ : 0 < digraphDegree G 0)
    (B : Fin (n - 1) → X → X) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (z w : PiLp 2 (fun _ : Fin m ↦ X)) :
    ‖graphCheapRelocatorOfMatrix G S h A B δ γ z -
        graphCheapRelocatorOfMatrix G S h A B δ γ w‖ ≤
      graphCheapRelocatorOfMatrixLipConst G S δ γ * ‖z - w‖ := by
  rw [graphCheapRelocatorOfMatrix_eq_two_smul_fbCheapRelocator_half hG S hh,
    graphCheapRelocatorOfMatrix_eq_two_smul_fbCheapRelocator_half hG S hh,
    graphCheapRelocatorOfMatrixLipConst_eq_fbCheap hG S, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have hd₀ : 0 < digraphHalfDegree G 0 := by rw [digraphHalfDegree_def]; linarith
  have hle := fbCheapRelocator_norm_sub_le (M := S) (N := digraphInAdjMatrix G)
    (P := graphMatrixP n) (R := graphMatrixR n h) (B := B) hA₀ hd₀ (half_pos hδ) (half_pos hγ)
    ((1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • w)
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at hle
  linarith

/-- **Remark `\label{r:matrix-to-graph}` (`\eqref{e:cheap-FPR-graph}`)**: for any connected
spanning subdigraph `G' ≤ G` and any onto Laplacian decomposition `S` of `G'`,
`graphCheapRelocatorOfMatrix` defines inexpensive fixed-point relocators for
`graphFBOpOfMatrix` on any `Γ ⊆ (0, ∞)`. -/
theorem graphCheapRelocatorOfMatrix_isFixedPointRelocator [NeZero n] (hn : 2 ≤ n)
    [CompleteSpace X] {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β θ : ℝ} {Γ : Set ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hθ : 0 < θ) (hΓ : Γ ⊆ Set.Ioi 0) :
    IsFixedPointRelocator Γ (fun γ ↦ graphFBOpOfMatrix G S h A B θ γ)
      (graphCheapRelocatorOfMatrix G S h A B) (graphCheapRelocatorOfMatrixLipConst G S) := by
  have hκ₀ : 0 < digraphDegree G 0 :=
    digraphDegree_pos_of_connected hn (hG'_conn.mono
      (fun (u v : Fin n) (huv : G'.toSimpleGraphInclusive.Adj u v) ↦
        ⟨huv.1, huv.2.elim (fun a ↦ .inl (hG'_le a)) (fun a ↦ .inr (hG'_le a))⟩)) 0
  refine (graphRelocatorOfMatrix_isFixedPointRelocator hn hG hG'_le hG'_conn hS hh hA hβ hB
    hθ hΓ).of_eqOn ?_ ?_
  · intro γ _ δ _ z hz
    obtain ⟨xBar, hxG, heT⟩ :=
      graphEMapTildeOfMatrix_eq_of_mem_fixedPoints hG hG'_le hG'_conn hS hh A B hθ hz
    have harg : graphEMapTildeOfMatrix G S h A B γ z =
        WithLp.toLp 2 fun i : Fin n ↦
          (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
            graphFBResolventOfMatrix G S h A B γ z 0 := by
      ext i
      rw [heT i]
      change (digraphDegree G i - 2 * (G.inDegree i : ℝ)) • xBar =
        (digraphDegree G i - 2 * (G.inDegree i : ℝ)) •
          graphFBResolventOfMatrix G S h A B γ z 0
      rw [hxG 0]
    dsimp only [graphRelocatorOfMatrix, graphCheapRelocatorOfMatrix]
    rw [harg]
  · intro γ hγ δ hδ
    exact ⟨le_max_left _ _, fun z w ↦
      graphCheapRelocatorOfMatrix_norm_sub_le hG S hh (hA 0) hκ₀ B (hΓ hδ) (hΓ hγ) z w⟩

/-- **Resolvent recycling identity `\eqref{e:recycle}`** for `graphCheapRelocatorOfMatrix`
(Remark `\label{r:matrix-to-graph}` + Proposition `\label{p:graph-FPR-cheap-gen}`): evaluating the
first resolvent at stepsize $\delta$ on $Q'_{\delta \gets \gamma}(\mathbf{z})$ recovers
$\mathbf{x}_1^\gamma(\mathbf{z})$. -/
theorem graphCheapRelocatorOfMatrix_recycle [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} (hA₀ : IsMaximalMonotone (A 0)) (B : Fin (n - 1) → X → X)
    {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) (z : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) :
    graphFBResolventOfMatrix G S h A B δ (graphCheapRelocatorOfMatrix G S h A B δ γ z) 0 =
      graphFBResolventOfMatrix G S h A B γ z 0 := by
  have hStand := graphFB_isDistFBStand_of_ontoDecomp hG hG'_le hG'_conn hS hh
  rw [graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh,
    graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh,
    graphCheapRelocatorOfMatrix_eq_two_smul_fbCheapRelocator_half hG S hh,
    smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  exact fbCheapRelocator_recycle hA₀ (hStand.pos_diag hn) hStand.ker_transpose
    hStand.sum_N_eq_sum_d hStand.strictlyLowerTriangular_N (half_pos hδ) (half_pos hγ)
    ((1 / 2 : ℝ) • z)

/-! ### 3. Relocated Iterations and Convergence for Arbitrary Onto Decompositions -/

/-- Intermediate relaxed step for general onto-decomposition graph forward-backward iterations
(`\eqref{e:var-FB}`, Remark `\label{r:matrix-to-graph}`). -/
@[expose] noncomputable def graphIterOfMatrixStepW {n m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X) (θ γ lam : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    PiLp 2 (fun _ : Fin m ↦ X) :=
  z - (lam * θ) • kroneckerActLp Sᵀ (graphFBResolventOfMatrix G S h A B γ z)

/-- Governing sequence $(\mathbf{z}_k)$ for general onto-decomposition graph forward-backward
iterations (`\eqref{e:var-FB}`) with relocator family `Q`. -/
@[expose] noncomputable def graphIterOfMatrixZ {n m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    ℕ → PiLp 2 (fun _ : Fin m ↦ X)
  | 0 => z₀
  | k + 1 => Q (γ (k + 1)) (γ k)
      (graphIterOfMatrixStepW G S h A B (θ k) (γ k) (lam k)
        (graphIterOfMatrixZ G S h A B Q θ γ lam z₀ k))

/-- Initial iterate `graphIterOfMatrixZ ... 0 = z₀`. -/
@[simp, grind =]
theorem graphIterOfMatrixZ_zero {m : ℕ} (G : Digraph (Fin n)) (S : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin n) (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    graphIterOfMatrixZ G S h A B Q θ γ lam z₀ 0 = z₀ :=
  rfl

/-- Inductive step of `graphIterOfMatrixZ`. -/
@[simp, grind =]
theorem graphIterOfMatrixZ_succ {m : ℕ} (G : Digraph (Fin n)) (S : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin n) (A : Fin n → X → Set X) (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) (k : ℕ) :
    graphIterOfMatrixZ G S h A B Q θ γ lam z₀ (k + 1) = Q (γ (k + 1)) (γ k)
      (graphIterOfMatrixStepW G S h A B (θ k) (γ k) (lam k)
        (graphIterOfMatrixZ G S h A B Q θ γ lam z₀ k)) :=
  rfl

/-- Shadow resolvent sequence $(\mathbf{x}_k)$ for general onto-decomposition graph iterations. -/
@[expose] noncomputable def graphIterOfMatrixX {m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) (k : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ X) :=
  graphFBResolventOfMatrix G S h A B (γ k) (graphIterOfMatrixZ G S h A B Q θ γ lam z₀ k)

/-- Intermediate sequence $(\mathbf{w}_k)$ for general onto-decomposition graph iterations. -/
@[expose] noncomputable def graphIterOfMatrixW {m : ℕ} (G : Digraph (Fin n))
    (S : Matrix (Fin n) (Fin m) ℝ) (h : Fin n → Fin n) (A : Fin n → X → Set X)
    (B : Fin (n - 1) → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) (k : ℕ) :
    PiLp 2 (fun _ : Fin m ↦ X) :=
  graphIterOfMatrixStepW G S h A B (θ k) (γ k) (lam k)
    (graphIterOfMatrixZ G S h A B Q θ γ lam z₀ k)

/-- **One-step resolvent recycling for `graphCheapRelocatorOfMatrix`** (Remark
`\label{r:matrix-to-graph}` + Remark 4.12): $\mathbf{x}_{1, k+1} =
\mathbf{x}_1^{\gamma_{k+1}}(\mathbf{z}_{k+1}) = \mathbf{x}_1^{\gamma_k}(\mathbf{w}_k)$. -/
theorem graphIterOfMatrixX_succ_zero_cheap [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} (hA₀ : IsMaximalMonotone (A 0)) (B : Fin (n - 1) → X → X)
    {θ γ lam : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) (k : ℕ) :
    graphIterOfMatrixX G S h A B (graphCheapRelocatorOfMatrix G S h A B) θ γ lam z₀ (k + 1) 0 =
      graphFBResolventOfMatrix G S h A B (γ k)
        (graphIterOfMatrixW G S h A B (graphCheapRelocatorOfMatrix G S h A B) θ γ lam z₀ k) 0 := by
  dsimp only [graphIterOfMatrixX, graphIterOfMatrixW]
  rw [graphIterOfMatrixZ_succ]
  exact graphCheapRelocatorOfMatrix_recycle hn hG hG'_le hG'_conn hS hh hA₀ B
    (hγ (k + 1)) (hγ k) _

/-- **Generic convergence theorem for relocated graph-based forward-backward methods with an
arbitrary onto Laplacian decomposition** (Remark `\label{r:matrix-to-graph}`): under any
fixed-point relocator `(Q, L)` with summable Lipschitz excess
$\sum_k (L_{\gamma_{k+1} \gets \gamma_k} - 1) < \infty$ on $\Gamma \subseteq (0, 4/\mu)$ and
$\liminf_k (4 - \gamma_k \mu - 2 \lambda_k \theta_k) > 0$, the iterates $(\mathbf{z}_k)$,
$(\mathbf{w}_k)$, and $(\mathbf{x}_k)$ converge weakly to a fixed point and consensus zero. -/
theorem graphIterOfMatrix_convergence_of_relocator (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * graphCocoConstantOfMatrix S h β < 4)
    {Q : ℝ → ℝ → PiLp 2 (fun _ : Fin (n - 1) ↦ X) → PiLp 2 (fun _ : Fin (n - 1) ↦ X)}
    {L : ℝ → ℝ → ℝ} {θ γ lam : ℕ → ℝ} {γBar : ℝ}
    (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X)) {θMin θMax lamMin : ℝ}
    (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hQ : IsFixedPointRelocator Γ (fun δ ↦ graphFBOpOfMatrix G S h A B θMin δ) Q L)
    (hL_sum : Summable (fun k ↦ L (γ (k + 1)) (γ k) - 1))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - γ k * graphCocoConstantOfMatrix S h β - 2 * lam k * θ k : ℝ) : EReal))
        atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
          (graphIterOfMatrixZ G S h A B Q θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
          (graphIterOfMatrixW G S h A B Q θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
            kroneckerActLp S zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (graphIterOfMatrixX G S h A B Q θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  have : NeZero n := ⟨by omega⟩
  have hStand := graphFB_isDistFBStand_of_ontoDecomp hG hG'_le hG'_conn hS hh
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
  have hΓ'_upper : ∀ δ ∈ Γ', δ * fbCocoConstant P R S β < 2 := by
    rintro _ ⟨δ, hδ, rfl⟩
    rw [← graphCocoConstantOfMatrix_def]
    linarith [hΓ_upper δ hδ]
  have hQ' : IsFixedPointRelocator Γ' (fun δ ↦ fbOp d S N P R A B (θMin / 2) δ) Q' L' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨γ₁, hγ₁, rfl⟩ _ ⟨γ₂, hγ₂, rfl⟩
      have hb := hQ.bijOn hγ₁ hγ₂
      refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_, fun y hy ↦ ?_⟩
      · have hz2 : (2 : ℝ) • z ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θMin γ₁) := by
          rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh, smul_smul]
          simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hz
        have hmem := hb.mapsTo hz2
        rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh] at hmem
        dsimp only [Q']
        simpa [show 2 * (γ₁ / 2) = γ₁ by ring,
          show 2 * (γ₂ / 2) = γ₂ by ring] using hmem
      · have h1 : (2 : ℝ) • z₁ ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θMin γ₁) := by
          rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh, smul_smul]
          simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hz₁
        have h2 : (2 : ℝ) • z₂ ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θMin γ₁) := by
          rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh, smul_smul]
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
      · have hy2 : (2 : ℝ) • y ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θMin γ₂) := by
          rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh, smul_smul]
          simpa [show (1 / 2 : ℝ) * 2 = 1 by norm_num] using hy
        obtain ⟨x, hx, hfx⟩ := hb.surjOn hy2
        refine ⟨(1 / 2 : ℝ) • x, ?_, ?_⟩
        · rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh] at hx
          exact hx
        · dsimp only [Q']
          simp only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
            show 2 * (γ₁ / 2) = γ₁ by ring, show 2 * (γ₂ / 2) = γ₂ by ring, hfx,
            show (1 / 2 : ℝ) * 2 = 1 by norm_num]
    · rintro _ ⟨γ₁, hγ₁, rfl⟩ z hz
      have hz2 : (2 : ℝ) • z ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θMin γ₁) := by
        rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh, smul_smul]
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
      have hz2 : (2 : ℝ) • z ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θMin γ₁) := by
        rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh, smul_smul]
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
      (fun k ↦ ((2 - γ' k * fbCocoConstant P R S β - 2 * lam k * θ' k : ℝ) : EReal)) atTop := by
    obtain ⟨δ₀, hδ₀_pos, k₀, hk₀⟩ := eventually_ge_of_pos_lt_liminf_onto hliminf
    refine lt_of_lt_of_le (EReal.coe_pos.mpr (half_pos hδ₀_pos))
      (Filter.le_liminf_of_le ⟨⊤, by simp⟩ (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩))
    rw [EReal.coe_le_coe_iff]
    dsimp only [γ', θ']
    rw [← graphCocoConstantOfMatrix_def]
    linarith [hk₀ k hk]
  obtain ⟨zBar', hzBar'_fix, hz'_weak, hw'_weak, _, _, _, _, hxBar_mem, hx_weak⟩ :=
    distFBIter_resolvent_asymptotics hn hStand hA hβ hB hzer hΓ'_pos hΓ'_upper z₀'
      (half_pos hθMin) (θMax := θMax / 2)
      (fun k ↦ ⟨by dsimp only [θ']; linarith [(hθ_bounds k).1],
        by dsimp only [θ']; linarith [(hθ_bounds k).2]⟩)
      hlamMin hlam_ge (fun k ↦ ⟨γ k, hγ_mem k, rfl⟩) ⟨γBar, hγBar_mem, rfl⟩
      (hγ_lim.div_const 2) hQ' hL'_sum hliminf'
  have hz_eq : ∀ k, distFBIterZ d S N P R A B Q' θ' γ' lam z₀' k =
      (1 / 2 : ℝ) • graphIterOfMatrixZ G S h A B Q θ γ lam z₀ k := by
    intro k
    induction k with
    | zero => rfl
    | succ r ih =>
      rw [distFBIterZ_succ, graphIterOfMatrixZ_succ, ih, distFBStepW_eq_affine]
      have hw_eq : (1 - lam r) • ((1 / 2 : ℝ) • graphIterOfMatrixZ G S h A B Q θ γ lam z₀ r) +
          lam r • fbOp d S N P R A B (θ' r) (γ' r)
            ((1 / 2 : ℝ) • graphIterOfMatrixZ G S h A B Q θ γ lam z₀ r) =
          (1 / 2 : ℝ) • graphIterOfMatrixStepW G S h A B (θ r) (γ r) (lam r)
            (graphIterOfMatrixZ G S h A B Q θ γ lam z₀ r) := by
        rw [← distFBStepW_eq_affine, distFBStepW_def]
        dsimp only [graphIterOfMatrixStepW]
        rw [← graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh, smul_sub]
        congr 1
        dsimp only [θ']
        rw [smul_smul]
        congr 1
        ring
      dsimp only [Q', γ']
      rw [hw_eq, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul,
        show 2 * (γ (r + 1) / 2) = γ (r + 1) by ring, show 2 * (γ r / 2) = γ r by ring]
  have hw_eq : ∀ k, distFBIterW d S N P R A B Q' θ' γ' lam z₀' k =
      (1 / 2 : ℝ) • graphIterOfMatrixW G S h A B Q θ γ lam z₀ k := fun k ↦ by
    rw [distFBIterW_def, distFBStepW_def, hz_eq k]
    dsimp only [graphIterOfMatrixW, graphIterOfMatrixStepW]
    rw [← graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh, smul_sub]
    congr 1
    dsimp only [θ']
    rw [smul_smul]
    congr 1
    ring
  have hx_eq : ∀ k, distFBIterX d S N P R A B Q' θ' γ' lam z₀' k =
      graphIterOfMatrixX G S h A B Q θ γ lam z₀ k := fun k ↦ by
    rw [distFBIterX_def, hz_eq k]
    dsimp only [graphIterOfMatrixX]
    rw [← graphFBResolventOfMatrix_eq_fbResolvent_half hG S hh]
  refine ⟨(2 : ℝ) • zBar', fun θBar hθBar ↦ ?_, ?_, ?_, ?_⟩
  · rw [mem_fixedPoints_graphFBOpOfMatrix_iff_mem_fixedPoints_fbOp hG S hh, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    exact hzBar'_fix (θBar / 2) (half_pos hθBar)
  · have h2 : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
        ((2 : ℝ) • distFBIterZ d S N P R A B Q' θ' γ' lam z₀' k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) ((2 : ℝ) • zBar'))) := by
      simpa only [map_smul] using hz'_weak.const_smul (2 : ℝ)
    simpa only [hz_eq, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using h2
  · have h2 : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
        ((2 : ℝ) • distFBIterW d S N P R A B Q' θ' γ' lam z₀' k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) ((2 : ℝ) • zBar'))) := by
      simpa only [map_smul] using hw'_weak.const_smul (2 : ℝ)
    simpa only [hw_eq, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using h2
  · have hx_rew : resolvent (A ⟨0, by omega⟩) (γBar / 2 / d ⟨0, by omega⟩)
        ((d ⟨0, by omega⟩)⁻¹ • kroneckerActLp S zBar' ⟨0, by omega⟩) =
        resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
            kroneckerActLp S ((2 : ℝ) • zBar') ⟨0, by omega⟩) := by
      rw [kroneckerActLp_smul, PiLp.smul_apply, smul_smul]
      congr 1
      · dsimp only [d]; rw [digraphHalfDegree_def]; ring
      · congr 1; dsimp only [d]; rw [digraphHalfDegree_def, inv_div]; ring
    rw [hx_rew] at hxBar_mem hx_weak
    have hx_weak' : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
        (distFBIterX d S N P R A B Q' θ' γ' lam z₀' k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
          (WithLp.toLp 2 fun _ : Fin n ↦
            resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
              ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
                kroneckerActLp S ((2 : ℝ) • zBar') ⟨0, by omega⟩)))) := hx_weak
    simp_rw [hx_eq] at hx_weak'
    exact ⟨hxBar_mem, hx_weak'⟩

private lemma summable_graphRelocatorOfMatrixLipConst_sub_one (hn : 2 ≤ n)
    {G G' : Digraph (Fin n)} (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) (S : Matrix (Fin n) (Fin (n - 1)) ℝ)
    (h : Fin n → Fin n) {β : ℝ} (hβ : 0 ≤ β) {γ : ℕ → ℝ} {γBar : ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγBar_pos : 0 < γBar) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hpos : Summable (fun k ↦ max (γ (k + 1) - γ k) 0)) :
    Summable (fun k ↦ graphRelocatorOfMatrixLipConst G S h β (γ (k + 1)) (γ k) - 1) := by
  have hd_pos : ∀ i : Fin n, 0 < digraphHalfDegree G i := fun i ↦
    digraphHalfDegree_pos_of_connected hn (hG'_conn.mono
      (fun (u v : Fin n) (huv : G'.toSimpleGraphInclusive.Adj u v) ↦
        ⟨huv.1, huv.2.elim (fun a ↦ .inl (hG'_le a)) (fun a ↦ .inr (hG'_le a))⟩)) i
  have hle : ∀ k : ℕ, graphRelocatorOfMatrixLipConst G S h β (γ (k + 1)) (γ k) - 1 ≤
      fbRelocatorLipConst (digraphHalfDegree G) S (digraphInAdjMatrix G) (graphMatrixP n)
        (graphMatrixR n h) β (γ (k + 1) / 2) (γ k / 2) - 1 := fun k ↦ by
    dsimp only [graphRelocatorOfMatrixLipConst]
    rw [fbRelocatorLipConst_def]
    refine sub_le_sub_right (max_le_max_left 1 ?_) 1
    rw [show (γ (k + 1) / 2) / (γ k / 2) = γ (k + 1) / γ k by ring]
    have he_le : Real.sqrt (∑ i : Fin n, fbResolventLipCoeff (digraphHalfDegree G) S
        (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ k / 2) i ^ 2) ≤
        eMapLipConst (digraphHalfDegree G) S (digraphInAdjMatrix G) (graphMatrixP n)
          (graphMatrixR n h) β (γ k / 2) := by
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      have hcoeff_nn : 0 ≤ fbResolventLipCoeff (digraphHalfDegree G) S (digraphInAdjMatrix G)
          (graphMatrixP n) (graphMatrixR n h) β (γ k / 2) i :=
        fbResolventLipCoeff_nonneg hd_pos S _ _ _ hβ (half_pos (hγ_pos k)).le i
      have hsum_nn : 0 ≤ ‖kroneckerActCLM (H := ℝ) (digraphInAdjMatrix G)‖ *
          ∑ j ∈ Finset.Iio i, fbResolventLipCoeff (digraphHalfDegree G) S
            (digraphInAdjMatrix G) (graphMatrixP n) (graphMatrixR n h) β (γ k / 2) j /
            digraphHalfDegree G j :=
        mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦
          div_nonneg (fbResolventLipCoeff_nonneg hd_pos S _ _ _ hβ (half_pos (hγ_pos k)).le j)
            (hd_pos j).le)
      exact pow_le_pow_left₀ hcoeff_nn (le_add_of_nonneg_right hsum_nn) 2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he_le
      (mul_nonneg (abs_nonneg _) (norm_nonneg (kroneckerActCLM (H := ℝ) S.pinv))))
  have hsum_fb := summable_fbRelocatorLipConst_sub_one hd_pos S (digraphInAdjMatrix G)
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
  exact Summable.of_nonneg_of_le (fun _ ↦ sub_nonneg.mpr (le_max_left _ _)) hle hsum_fb

/-- **Convergence of relocated graph-based forward-backward methods with `graphRelocatorOfMatrix`**
(Remark `\label{r:matrix-to-graph}`, `\eqref{e:graph-FPR}`) for any connected spanning subdigraph
`G' ≤ G` and any onto Laplacian decomposition `S` of `G'`. -/
theorem graphIterOfMatrix_convergence (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * graphCocoConstantOfMatrix S h β < 4)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - γ k * graphCocoConstantOfMatrix S h β - 2 * lam k * θ k : ℝ) : EReal))
        atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
          (graphIterOfMatrixZ G S h A B (graphRelocatorOfMatrix G S h A B) θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
          (graphIterOfMatrixW G S h A B (graphRelocatorOfMatrix G S h A B) θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
            kroneckerActLp S zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (graphIterOfMatrixX G S h A B (graphRelocatorOfMatrix G S h A B) θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  have hQ := graphRelocatorOfMatrix_isFixedPointRelocator hn hG hG'_le hG'_conn hS hh
    hA hβ hB hθMin hΓ_pos
  have hL_sum := summable_graphRelocatorOfMatrixLipConst_sub_one hn hG'_le hG'_conn S h hβ.le
    (fun k ↦ hΓ_pos (γ k) (hγ_mem k)) (hΓ_pos γBar hγBar_mem) hγ_lim hγ_posPart
  exact graphIterOfMatrix_convergence_of_relocator hn hG hG'_le hG'_conn hS hh hA hβ hB hzer
    hΓ_pos hΓ_upper z₀ hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hQ hL_sum hliminf

/-- Strong convergence specialization of `graphIterOfMatrix_convergence` when `X` is
finite-dimensional. -/
theorem graphIterOfMatrix_convergence_of_finiteDimensional (hn : 2 ≤ n) [FiniteDimensional ℝ X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * graphCocoConstantOfMatrix S h β < 4)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - γ k * graphCocoConstantOfMatrix S h β - 2 * lam k * θ k : ℝ) : EReal))
        atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θBar γBar)) ∧
      Tendsto (graphIterOfMatrixZ G S h A B (graphRelocatorOfMatrix G S h A B) θ γ lam z₀)
        atTop (𝓝 zBar) ∧
      Tendsto (graphIterOfMatrixW G S h A B (graphRelocatorOfMatrix G S h A B) θ γ lam z₀)
        atTop (𝓝 zBar) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
            kroneckerActLp S zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (graphIterOfMatrixX G S h A B (graphRelocatorOfMatrix G S h A B) θ γ lam z₀)
          atTop (𝓝 (WithLp.toLp 2 fun _ : Fin n ↦ xBar))) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨zBar, hzBar_fix, hz_weak, hw_weak, hxBar_mem, hx_weak⟩ :=
    graphIterOfMatrix_convergence hn hG hG'_le hG'_conn hS hh hA hβ hB hzer hΓ_pos hΓ_upper z₀
      hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hγ_posPart hliminf
  exact ⟨zBar, hzBar_fix,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz_weak,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hw_weak,
    hxBar_mem,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak⟩

/-- **Convergence of relocated graph-based forward-backward methods with
`graphCheapRelocatorOfMatrix`** (Remark `\label{r:matrix-to-graph}`, `\eqref{e:cheap-FPR-graph}`)
for any connected spanning subdigraph `G' ≤ G` and any onto Laplacian decomposition `S` of `G'`. -/
theorem graphIterOfMatrix_cheap_convergence [NeZero n] (hn : 2 ≤ n) [CompleteSpace X]
    {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * graphCocoConstantOfMatrix S h β < 4)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - γ k * graphCocoConstantOfMatrix S h β - 2 * lam k * θ k : ℝ) : EReal))
        atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
          (graphIterOfMatrixZ G S h A B (graphCheapRelocatorOfMatrix G S h A B) θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X))
          (graphIterOfMatrixW G S h A B (graphCheapRelocatorOfMatrix G S h A B) θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin (n - 1) ↦ X)) zBar)) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
            kroneckerActLp S zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (graphIterOfMatrixX G S h A B (graphCheapRelocatorOfMatrix G S h A B) θ γ lam z₀ k))
          atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin n ↦ X))
            (WithLp.toLp 2 fun _ : Fin n ↦ xBar)))) := by
  have hQ := graphCheapRelocatorOfMatrix_isFixedPointRelocator hn hG hG'_le hG'_conn hS hh
    hA hβ hB hθMin hΓ_pos
  have hL_sum : Summable (fun k ↦
      graphCheapRelocatorOfMatrixLipConst G S (γ (k + 1)) (γ k) - 1) := by
    have hfun : (fun k ↦ graphCheapRelocatorOfMatrixLipConst G S (γ (k + 1)) (γ k) - 1) =
        fun k ↦ fbCheapRelocatorLipConst (digraphHalfDegree G) S (digraphInAdjMatrix G)
          ((fun j ↦ γ j / 2) (k + 1)) ((fun j ↦ γ j / 2) k) - 1 :=
      funext fun k ↦ by rw [graphCheapRelocatorOfMatrixLipConst_eq_fbCheap hG S]
    rw [hfun]
    exact summable_fbCheapRelocatorLipConst_sub_one (digraphHalfDegree G) S (digraphInAdjMatrix G)
      (γ := fun j ↦ γ j / 2) (γBar := γBar / 2)
      (fun k ↦ half_pos (hΓ_pos (γ k) (hγ_mem k))) (half_pos (hΓ_pos γBar hγBar_mem))
      (hγ_lim.div_const 2) (by
        have hrew : (fun k ↦ max (γ (k + 1) / 2 - γ k / 2) 0) =
            fun k ↦ (1 / 2 : ℝ) * max (γ (k + 1) - γ k) 0 := by
          ext k
          rw [← sub_div, div_eq_mul_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, mul_comm _ (1 / 2),
            mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2), mul_zero]
        rw [hrew]
        exact hγ_posPart.mul_left _)
  exact graphIterOfMatrix_convergence_of_relocator hn hG hG'_le hG'_conn hS hh hA hβ hB hzer
    hΓ_pos hΓ_upper z₀ hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hQ hL_sum hliminf

/-- Strong convergence specialization of `graphIterOfMatrix_cheap_convergence` when `X` is
finite-dimensional. -/
theorem graphIterOfMatrix_cheap_convergence_of_finiteDimensional [NeZero n] (hn : 2 ≤ n)
    [FiniteDimensional ℝ X] {G G' : Digraph (Fin n)} (hG : IsOrderedDigraph G) (hG'_le : G' ≤ G)
    (hG'_conn : G'.toSimpleGraphInclusive.Connected) {S : Matrix (Fin n) (Fin (n - 1)) ℝ}
    (hS : IsOntoLapDecomp G' S) {h : Fin n → Fin n}
    (hh : ∀ i : Fin n, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ))
    {A : Fin n → X → Set X} {B : Fin (n - 1) → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A)
      (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * graphCocoConstantOfMatrix S h β < 4)
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin (n - 1) ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin) (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ) (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hγ_posPart : Summable (fun k ↦ max (γ (k + 1) - γ k) 0))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((4 - γ k * graphCocoConstantOfMatrix S h β - 2 * lam k * θ k : ℝ) : EReal))
        atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin (n - 1) ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (graphFBOpOfMatrix G S h A B θBar γBar)) ∧
      Tendsto (graphIterOfMatrixZ G S h A B (graphCheapRelocatorOfMatrix G S h A B) θ γ lam z₀)
        atTop (𝓝 zBar) ∧
      Tendsto (graphIterOfMatrixW G S h A B (graphCheapRelocatorOfMatrix G S h A B) θ γ lam z₀)
        atTop (𝓝 zBar) ∧
      (let xBar := resolvent (A ⟨0, by omega⟩) (γBar / digraphDegree G ⟨0, by omega⟩)
          ((digraphDegree G ⟨0, by omega⟩)⁻¹ •
            kroneckerActLp S zBar ⟨0, by omega⟩);
        xBar ∈ zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin (n - 1), B j x)) ∧
        Tendsto (graphIterOfMatrixX G S h A B (graphCheapRelocatorOfMatrix G S h A B) θ γ lam z₀)
          atTop (𝓝 (WithLp.toLp 2 fun _ : Fin n ↦ xBar))) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  obtain ⟨zBar, hzBar_fix, hz_weak, hw_weak, hxBar_mem, hx_weak⟩ :=
    graphIterOfMatrix_cheap_convergence hn hG hG'_le hG'_conn hS hh hA hβ hB hzer hΓ_pos
      hΓ_upper z₀ hθMin hθ_bounds hlamMin hlam_ge hγ_mem hγBar_mem hγ_lim hγ_posPart hliminf
  exact ⟨zBar, hzBar_fix,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hz_weak,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hw_weak,
    hxBar_mem,
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hx_weak⟩

end OntoRelocators

section NonTreeWitness

/-- Non-tree witness on the complete ordered triangle $K_3^<$ (`n = 3`, `|E'| = 3 > n - 1 = 2`,
non-tree connected spanning subdigraph $G' = G = K_3^<$): inhabits `IsOntoLapDecomp G' S` via
`exists_isOntoLapDecomp` and simultaneously verifies `graphRelocatorOfMatrix_isFixedPointRelocator`,
`graphCheapRelocatorOfMatrix_isFixedPointRelocator`, and `graphCheapRelocatorOfMatrix_recycle`
on `ℝ` with nonzero identity operators `A_i = id`, `B_j = id`. -/
theorem graphOntoRelocators_nontree_witness :
    ∃ (G : Digraph (Fin 3)) (S : Matrix (Fin 3) (Fin 2) ℝ) (h : Fin 3 → Fin 3)
      (A : Fin 3 → ℝ → Set ℝ) (B : Fin 2 → ℝ → ℝ) (β θ : ℝ) (Γ : Set ℝ),
      IsOrderedDigraph G ∧
      G.toSimpleGraphInclusive.Connected ∧
      G.arcCount = 3 ∧
      IsOntoLapDecomp G S ∧
      (∀ i : Fin 3, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ)) ∧
      (∀ i, IsMaximalMonotone (A i)) ∧
      0 < β ∧
      (∀ j, IsCocoercive β⁻¹ (B j)) ∧
      0 < θ ∧
      Γ ⊆ Set.Ioi 0 ∧
      Γ.Nonempty ∧
      IsFixedPointRelocator Γ (fun γ ↦ graphFBOpOfMatrix G S h A B θ γ)
        (graphRelocatorOfMatrix G S h A B) (graphRelocatorOfMatrixLipConst G S h β) ∧
      IsFixedPointRelocator Γ (fun γ ↦ graphFBOpOfMatrix G S h A B θ γ)
        (graphCheapRelocatorOfMatrix G S h A B) (graphCheapRelocatorOfMatrixLipConst G S) ∧
      (∀ δ ∈ Γ, ∀ γ ∈ Γ, ∀ z : PiLp 2 (fun _ : Fin 2 ↦ ℝ),
        graphFBResolventOfMatrix G S h A B δ (graphCheapRelocatorOfMatrix G S h A B δ γ z) 0 =
          graphFBResolventOfMatrix G S h A B γ z 0) := by
  let G : Digraph (Fin 3) := { Adj := fun i j ↦ i < j }
  have hG_ord : IsOrderedDigraph G := fun _ _ hij ↦ hij
  have hG_conn : G.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ⟨huv, ?_⟩
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
  have hG_arcs : G.arcCount = 3 := by
    let : DecidableRel G.Adj := fun i j ↦ inferInstanceAs (Decidable (i < j))
    rw [← Digraph.sum_inDegree_eq_arcCount G]
    simp_rw [Digraph.inDegree_eq_card_filter]
    have h0 : (Finset.univ.filter fun u : Fin 3 ↦ G.Adj u 0).card = 0 := by decide
    have h1 : (Finset.univ.filter fun u : Fin 3 ↦ G.Adj u 1).card = 1 := by decide
    have h2 : (Finset.univ.filter fun u : Fin 3 ↦ G.Adj u 2).card = 2 := by decide
    rw [Fin.sum_univ_three, h0, h1, h2]
  obtain ⟨S, hS⟩ := exists_isOntoLapDecomp (le_of_lt (by omega : 2 < 3)) hG_ord.isOriented hG_conn
  let h : Fin 3 → Fin 3 := fun _ ↦ 0
  have hh : ∀ i : Fin 3, 0 < (i : ℕ) → (h i : ℕ) < (i : ℕ) := fun _ hi ↦ hi
  let A : Fin 3 → ℝ → Set ℝ := fun _ ↦ ofFun (id : ℝ → ℝ)
  let B : Fin 2 → ℝ → ℝ := fun _ ↦ id
  have hid_coco : IsCocoercive (1 : ℝ)⁻¹ (id : ℝ → ℝ) := fun x y ↦ by simp [sq]
  have hA : ∀ i, IsMaximalMonotone (A i) :=
    fun _ ↦ isMaximalMonotone_ofFun_of_isCocoercive hid_coco (inv_pos.mpr zero_lt_one)
  have hB : ∀ j, IsCocoercive (1 : ℝ)⁻¹ (B j) := fun _ ↦ hid_coco
  have hrel1 := graphRelocatorOfMatrix_isFixedPointRelocator (le_of_lt (by omega : 2 < 3))
    hG_ord le_rfl hG_conn hS hh hA zero_lt_one hB zero_lt_one Set.Subset.rfl
  have hrel2 := graphCheapRelocatorOfMatrix_isFixedPointRelocator (le_of_lt (by omega : 2 < 3))
    hG_ord le_rfl hG_conn hS hh hA zero_lt_one hB zero_lt_one Set.Subset.rfl
  refine ⟨G, S, h, A, B, 1, 1, Set.Ioi 0, hG_ord, hG_conn, hG_arcs, hS, hh, hA, zero_lt_one,
    hB, zero_lt_one, Set.Subset.rfl, ⟨1, zero_lt_one⟩, hrel1, hrel2, fun δ hδ γ hγ z ↦ ?_⟩
  exact graphCheapRelocatorOfMatrix_recycle (le_of_lt (by omega : 2 < 3)) hG_ord le_rfl hG_conn
    hS hh (hA 0) B hδ hγ z

end NonTreeWitness

end Papers.arxiv_2601_15531
