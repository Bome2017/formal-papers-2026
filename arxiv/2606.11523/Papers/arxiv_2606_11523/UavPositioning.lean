module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Saif, Shahrokh Valaee, "Maximizing
   Connectivity of Uplink RIS-Assisted UAV Networks", arXiv:2606.11523 (v1),
   https://arxiv.org/abs/2606.11523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2606_11523.NetworkModel

import Mathlib.Tactic.Positivity

/-!
# UAV Positioning Optimization, Convexity, SDP Reformulation, and Top-$K_{\mathrm{RIS}}$ Rounding

Formalization of Section IV-C (`\eqref{UAV}`, `\eqref{L}`–`\eqref{SDP}`, Proposition 3, and
top-$K_{\mathrm{RIS}}$ rounding at line 541) of Mohammed Saif and Shahrokh Valaee, *Maximizing
Connectivity of Uplink RIS-Assisted UAV Networks* (`arXiv:2606.11523v1`), building on
`Papers.arxiv_2606_11523.NetworkModel` and
`PaperLib.Combinatorics.SpectralGraph.WeightedConnectivity`:

1. **3D grid discretization & linear matrix pencil (`\eqref{UAV}`, `\eqref{L}`, `\eqref{Lnew}`)**:
   cell-center grid `uniformGrid3D`, continuous feasibility `uavPositionFeasible`, and affine
   pencil `gridLaplacian` matching $\mathbf{L}'(\mathbf{x}) = \mathbf{L} + \sum_i x_i
   \mathbf{L}_i$ with symmetry, zero-sum kernel, incidence-matrix form, and reindexing.
2. **Binary vs. relaxed problems (`\eqref{UAVnewnew}`, `\eqref{cnovex1}`)**: `binaryPositionSet`,
   `relaxedPositionSet`, inclusion, cardinality bridge, Fiedler upper bound, and relaxation bound.
3. **Proposition 3 (`\eqref{SDP}`)**: `convex_relaxedPositionSet`, concavity
   `concaveOn_fiedlerValue_gridLaplacian`, spectrahedral SDP set `sdpFeasibleSet`,
   `mem_sdpFeasibleSet_iff`, `convex_sdpFeasibleSet`, equivalence `sdp_equiv_relaxedPosition`,
   and centering-denominator sharpness `sdp_centering_denominator_sharpness`.
4. **Top-$K_{\mathrm{RIS}}$ rounding (line 541)**: `topKSortPerm`, `roundTopK`,
   `roundTopK_binary`, `sum_roundTopK`, and inner-product / $\ell_1$ optimality.
5. **Concrete witness**: `samplePositioning_joint_witness` on a 3-vertex path and 3-point grid.

## Formalization Notes

1. `Globecom2027.tex` line 536 (`\eqref{SDP}`) writes $s(\mathbf{I} - \frac{1}{|\mathbf{x}|}
   \mathbf{1}\mathbf{1}^T) \preceq \mathbf{L}'(\mathbf{x})$ with grid dimension $|\mathbf{x}| =
   J$ rather than vertex count $|V|$ (`Matrix.centeringProj V`). Whenever $|V| < J$, this LMI
   is infeasible for every $s > 0$ (`sdp_centering_denominator_sharpness`).
2. `Globecom2027.tex` lines 495 (`\eqref{L}`), 503 (`\eqref{Lnew}`), and 507 omit the transpose
   ${}^T$ on the trailing factor $\mathbf{A}_j^{(k)} \mathrm{diag}(w_j^{(k)}) \mathbf{A}_j^{(k)}$
   (cf. `\eqref{lap}` at line 349), and line 504 writes $(\mathbf{x} \otimes \mathbf{1}_V)\Delta$
   in place of $(\mathbf{x}^T \otimes \mathbf{I}_V)\Delta = \sum_i x_i \mathbf{L}_i$.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2606_11523

/-! ### 1. 3D Grid Discretization, `\eqref{UAV}`, and Linear Matrix Pencil -/

section GridAndPencil

/-- Uniform 3D grid cell centers inside $[0, n_{\mathrm{axis}} \delta]^3$ with step size `step`
($\delta$), mapping `(ix, iy, iz)` to `((ix + 1/2) * step, (iy + 1/2) * step,
(iz + 1/2) * step)`. -/
noncomputable def uniformGrid3D (nAxis : ℕ) (step : ℝ) :
    Fin nAxis × Fin nAxis × Fin nAxis → EuclideanSpace ℝ (Fin 3) :=
  fun p ↦ WithLp.toLp 2
    ![((p.1 : ℝ) + 1 / 2) * step, ((p.2.1 : ℝ) + 1 / 2) * step,
      ((p.2.2 : ℝ) + 1 / 2) * step]

/-- Definitional unfolding of `uniformGrid3D`. -/
lemma uniformGrid3D_def (nAxis : ℕ) (step : ℝ) :
    uniformGrid3D nAxis step = fun p ↦ WithLp.toLp 2
      ![((p.1 : ℝ) + 1 / 2) * step, ((p.2.1 : ℝ) + 1 / 2) * step,
        ((p.2.2 : ℝ) + 1 / 2) * step] := rfl

/-- Pointwise coordinate evaluation of `uniformGrid3D`. -/
@[simp, grind =]
lemma uniformGrid3D_apply (nAxis : ℕ) (step : ℝ)
    (p : Fin nAxis × Fin nAxis × Fin nAxis) (c : Fin 3) :
    uniformGrid3D nAxis step p c =
      ![((p.1 : ℝ) + 1 / 2) * step, ((p.2.1 : ℝ) + 1 / 2) * step,
        ((p.2.2 : ℝ) + 1 / 2) * step] c := rfl

/-- Whenever `0 ≤ step` and `nAxis * step ≤ boxHeight`, every coordinate of `uniformGrid3D` lies
in `[0, boxHeight]` (inside the $h \times h \times h$ volume). -/
theorem uniformGrid3D_mem_cube {nAxis : ℕ} {step boxHeight : ℝ}
    (hstep : 0 ≤ step) (hbound : (nAxis : ℝ) * step ≤ boxHeight)
    (p : Fin nAxis × Fin nAxis × Fin nAxis) (c : Fin 3) :
    0 ≤ uniformGrid3D nAxis step p c ∧ uniformGrid3D nAxis step p c ≤ boxHeight := by
  have haxis : ∀ i : Fin nAxis, 0 ≤ ((i : ℝ) + 1 / 2) * step ∧
      ((i : ℝ) + 1 / 2) * step ≤ boxHeight := fun i ↦ by
    have hi_le : (i : ℝ) + 1 ≤ (nAxis : ℝ) := by exact_mod_cast i.isLt
    have hle : ((i : ℝ) + 1 / 2) * step ≤ (nAxis : ℝ) * step :=
      mul_le_mul_of_nonneg_right (by linarith) hstep
    exact ⟨mul_nonneg (by positivity) hstep, hle.trans hbound⟩
  fin_cases c
  · simpa using haxis p.1
  · simpa using haxis p.2.1
  · simpa using haxis p.2.2

/-- For `step ≠ 0`, `uniformGrid3D nAxis step` is injective. -/
theorem uniformGrid3D_injective (nAxis : ℕ) {step : ℝ} (hstep : step ≠ 0) :
    Function.Injective (uniformGrid3D nAxis step) := by
  rintro ⟨ix₁, iy₁, iz₁⟩ ⟨ix₂, iy₂, iz₂⟩ heq
  have hcoord : ∀ c : Fin 3, uniformGrid3D nAxis step (ix₁, iy₁, iz₁) c =
      uniformGrid3D nAxis step (ix₂, iy₂, iz₂) c := fun c ↦ congrArg (fun v ↦ v c) heq
  have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2
  simp only [uniformGrid3D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at h0 h1 h2
  have hix : ix₁ = ix₂ := Fin.ext (Nat.cast_injective (R := ℝ) (by
    have := mul_right_cancel₀ hstep h0; linarith))
  have hiy : iy₁ = iy₂ := Fin.ext (Nat.cast_injective (R := ℝ) (by
    have := mul_right_cancel₀ hstep h1; linarith))
  have hiz : iz₁ = iz₂ := Fin.ext (Nat.cast_injective (R := ℝ) (by
    have := mul_right_cancel₀ hstep h2; linarith))
  simp [hix, hiy, hiz]

/-- For `step ≠ 0`, `uniformGrid3D nAxis step` generates `nAxis ^ 3` distinct grid points. -/
theorem uniformGrid3D_image_card (nAxis : ℕ) {step : ℝ} (hstep : step ≠ 0) :
    (Finset.univ.image (uniformGrid3D nAxis step)).card = nAxis ^ 3 := by
  rw [Finset.card_image_of_injective _ (uniformGrid3D_injective nAxis hstep), Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Feasibility predicate for the continuous UAV positioning problem `\eqref{UAV}` within the
$h \times h \times h$ volume: each UAV lies in `[0, boxHeight]^3` and satisfies
`req k ≤ sinrAtPos k u` for all `k : Fin K_RIS`. -/
def uavPositionFeasible {K_RIS : ℕ} (boxHeight : ℝ)
    (sinrAtPos : Fin K_RIS → (Fin K_RIS → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (req : Fin K_RIS → ℝ) (u : Fin K_RIS → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ k c, 0 ≤ u k c ∧ u k c ≤ boxHeight) ∧ ∀ k, req k ≤ sinrAtPos k u

/-- Definitional unfolding of `uavPositionFeasible`. -/
lemma uavPositionFeasible_def {K_RIS : ℕ} (boxHeight : ℝ)
    (sinrAtPos : Fin K_RIS → (Fin K_RIS → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (req : Fin K_RIS → ℝ) (u : Fin K_RIS → EuclideanSpace ℝ (Fin 3)) :
    uavPositionFeasible boxHeight sinrAtPos req u =
      ((∀ k c, 0 ≤ u k c ∧ u k c ≤ boxHeight) ∧ ∀ k, req k ≤ sinrAtPos k u) := rfl

/-- Any UAV placement selected from `uniformGrid3D` inside `[0, boxHeight]^3` satisfying the
SINR thresholds is feasible for `uavPositionFeasible`. -/
theorem uniformGrid3D_mem_uavPositionFeasible {K_RIS nAxis : ℕ} {step boxHeight : ℝ}
    (hstep : 0 ≤ step) (hbound : (nAxis : ℝ) * step ≤ boxHeight)
    (sinrAtPos : Fin K_RIS → (Fin K_RIS → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (req : Fin K_RIS → ℝ) (sel : Fin K_RIS → Fin nAxis × Fin nAxis × Fin nAxis)
    (hsinr : ∀ k, req k ≤ sinrAtPos k (fun j ↦ uniformGrid3D nAxis step (sel j))) :
    uavPositionFeasible boxHeight sinrAtPos req
      (fun j ↦ uniformGrid3D nAxis step (sel j)) :=
  ⟨fun k c ↦ uniformGrid3D_mem_cube hstep hbound (sel k) c, hsinr⟩

variable {V ι : Type*}

/-- Discretized augmented graph Laplacian `\eqref{L}`–`\eqref{Lnew}`:
$\mathbf{L}'(\mathbf{x}) = \mathbf{L} + \sum_i x_i \mathbf{L}_i$, evaluated via
`Matrix.lmiEval`. -/
def gridLaplacian [Fintype V] [DecidableEq V] [Fintype ι]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V) (x : ι → ℝ) : Matrix V V ℝ :=
  Matrix.lmiEval baseNet.laplacianMatrix (fun i ↦ (candNet i).laplacianMatrix) x

/-- Definitional unfolding of `gridLaplacian`. -/
lemma gridLaplacian_def [Fintype V] [DecidableEq V] [Fintype ι]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V) (x : ι → ℝ) :
    gridLaplacian baseNet candNet x =
      Matrix.lmiEval baseNet.laplacianMatrix (fun i ↦ (candNet i).laplacianMatrix) x := rfl

/-- Entrywise evaluation of `gridLaplacian`. -/
@[simp, grind =]
lemma gridLaplacian_apply [Fintype V] [DecidableEq V] [Fintype ι]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V) (x : ι → ℝ) (u v : V) :
    gridLaplacian baseNet candNet x u v =
      baseNet.laplacianMatrix u v + ∑ i : ι, x i * (candNet i).laplacianMatrix u v := by
  simp [gridLaplacian_def]

/-- `gridLaplacian baseNet candNet x` is symmetric for every `x : ι → ℝ`. -/
theorem isSymm_gridLaplacian [Fintype V] [DecidableEq V] [Fintype ι]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V) (x : ι → ℝ) :
    (gridLaplacian baseNet candNet x).IsSymm :=
  Matrix.isSymm_lmiEval baseNet.laplacianMatrix_transpose
    (fun i ↦ (candNet i).laplacianMatrix_transpose) x

/-- The all-ones vector lies in the kernel of `gridLaplacian baseNet candNet x`. -/
theorem gridLaplacian_mulVec_one [Fintype V] [DecidableEq V] [Fintype ι]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V) (x : ι → ℝ) :
    (gridLaplacian baseNet candNet x).mulVec (1 : V → ℝ) = 0 := by
  have hc : ∀ N : ElectricalNetwork.ResistorNetwork V, N.laplacianMatrix.mulVec (1 : V → ℝ) = 0 :=
    fun N ↦ N.laplacianMatrix_mulVec_const 1
  rw [gridLaplacian_def, Matrix.lmiEval_def, Matrix.add_mulVec, Matrix.sum_mulVec, hc baseNet]
  have hsum : (∑ i : ι, (x i • (candNet i).laplacianMatrix).mulVec (1 : V → ℝ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [Matrix.smul_mulVec, hc (candNet i), smul_zero]
  rw [hsum, add_zero]

/-- Bridge between `gridLaplacian` and the oriented incidence-matrix representation
$\mathbf{A} \mathrm{diag}(\mathbf{w}) \mathbf{A}^T$ from `NetworkModel.lean`. -/
theorem gridLaplacian_eq_weightedEdgeList_sum [Fintype V] [DecidableEq V] [Fintype ι]
    (baseEdges : WeightedEdgeList V) (candEdges : ι → WeightedEdgeList V) (x : ι → ℝ) :
    gridLaplacian (networkOfEdgeList baseEdges)
        (fun i ↦ networkOfEdgeList (candEdges i)) x =
      edgeIncidenceMatrix baseEdges * Matrix.diagonal baseEdges.weight *
          (edgeIncidenceMatrix baseEdges)ᵀ +
        ∑ i : ι, x i •
          (edgeIncidenceMatrix (candEdges i) * Matrix.diagonal (candEdges i).weight *
            (edgeIncidenceMatrix (candEdges i))ᵀ) := by
  rw [gridLaplacian_def, Matrix.lmiEval_def,
    ← incidence_mul_diagonal_mul_transpose_eq_laplacianMatrix baseEdges]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← incidence_mul_diagonal_mul_transpose_eq_laplacianMatrix (candEdges i)]

/-- Double-sum expansion `\eqref{L}` over UAV index `k : Fin K_RIS` and grid index `j : Fin J`. -/
theorem gridLaplacian_prod_eq_double_sum [Fintype V] [DecidableEq V] {K_RIS J : ℕ}
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : Fin K_RIS → Fin J → ElectricalNetwork.ResistorNetwork V)
    (x : Fin K_RIS → Fin J → ℝ) :
    gridLaplacian baseNet (Function.uncurry candNet) (Function.uncurry x) =
      baseNet.laplacianMatrix +
        ∑ k : Fin K_RIS, ∑ j : Fin J, x k j • (candNet k j).laplacianMatrix := by
  rw [gridLaplacian_def, Matrix.lmiEval_def, Fintype.sum_prod_type]
  rfl

/-- Relabelling equivalence for `gridLaplacian` (e.g., flattening `Fin K_RIS × Fin J` to
`Fin (K_RIS * J)` in `\eqref{Lnew}`). -/
theorem gridLaplacian_reindex [Fintype V] [DecidableEq V] {ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V) (x : ι → ℝ) :
    gridLaplacian baseNet candNet x = gridLaplacian baseNet (candNet ∘ e) (x ∘ e) := by
  rw [gridLaplacian_def, gridLaplacian_def, Matrix.lmiEval_def, Matrix.lmiEval_def]
  congr 1
  exact (Equiv.sum_comp e fun i ↦ x i • (candNet i).laplacianMatrix).symm

/-- For nonnegative weights `0 ≤ x i`, `gridLaplacian baseNet candNet x` is positive
semidefinite. -/
theorem posSemidef_gridLaplacian_of_nonneg [Fintype V] [DecidableEq V] [Fintype ι]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (gridLaplacian baseNet candNet x).PosSemidef := by
  rw [gridLaplacian_def, Matrix.lmiEval_def]
  exact baseNet.posSemidef_laplacianMatrix.add <|
    Finset.sum_induction (fun i ↦ x i • (candNet i).laplacianMatrix)
      (fun M ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
      fun i _ ↦ (candNet i).posSemidef_laplacianMatrix.smul (hx i)

/-- Adding candidate Laplacians with `0 ≤ x i` cannot decrease the Fiedler value. -/
theorem fiedlerValue_gridLaplacian_ge_of_nonneg [Fintype V] [DecidableEq V] [Fintype ι]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    baseNet.algebraicConnectivity ≤ Matrix.fiedlerValue (gridLaplacian baseNet candNet x) := by
  by_cases hsub : Subsingleton V
  · rw [baseNet.algebraicConnectivity_of_subsingleton, Matrix.fiedlerValue_of_subsingleton]
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    rw [← Matrix.smul_centeringProj_le_iff_le_fiedlerValue
      (isSymm_gridLaplacian baseNet candNet x) (gridLaplacian_mulVec_one baseNet candNet x)]
    have hbase := (baseNet.smul_centeringProj_le_laplacianMatrix_iff
      baseNet.algebraicConnectivity).mpr le_rfl
    have hdiff : (gridLaplacian baseNet candNet x - baseNet.laplacianMatrix).PosSemidef := by
      rw [gridLaplacian_def, Matrix.lmiEval_def, add_sub_cancel_left]
      exact Finset.sum_induction (fun i ↦ x i • (candNet i).laplacianMatrix)
        (fun M ↦ M.PosSemidef) (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
        fun i _ ↦ (candNet i).posSemidef_laplacianMatrix.smul (hx i)
    exact hbase.trans (Matrix.le_iff.mpr hdiff)

end GridAndPencil

/-! ### 2. Binary (`\eqref{UAVnewnew}`) vs. Relaxed (`\eqref{cnovex1}`) Positioning Problems -/

section BinaryAndRelaxed

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- Feasible set of the binary grid-selection problem `\eqref{UAVnewnew}`:
$\{\mathbf{x} \in \{0, 1\}^\iota : \mathbf{1}^T \mathbf{x} = K_{\mathrm{RIS}},\;
\mathbf{x}^T \mathbf{y}_k \ge \mathrm{req}_k\;\forall k\}$. -/
def binaryPositionSet (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i = K_RIS ∧ ∀ k, req k ≤ ∑ i, x i * y k i}

/-- Definitional unfolding of `binaryPositionSet`. -/
lemma binaryPositionSet_def (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) :
    binaryPositionSet y req K_RIS =
      {x | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i = K_RIS ∧ ∀ k, req k ≤ ∑ i, x i * y k i} := rfl

/-- Membership characterization of `binaryPositionSet`. -/
@[simp, grind =]
lemma mem_binaryPositionSet_iff (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ)
    (x : ι → ℝ) :
    x ∈ binaryPositionSet y req K_RIS ↔
      (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i = K_RIS ∧ ∀ k, req k ≤ ∑ i, x i * y k i :=
  Iff.rfl

/-- Feasible set of the continuous box-relaxed problem `\eqref{cnovex1}`:
$\{\mathbf{x} \in [0, 1]^\iota : \mathbf{1}^T \mathbf{x} = K_{\mathrm{RIS}},\;
\mathbf{x}^T \mathbf{y}_k \ge \mathrm{req}_k\;\forall k\}$. -/
def relaxedPositionSet (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = K_RIS ∧ ∀ k, req k ≤ ∑ i, x i * y k i}

/-- Definitional unfolding of `relaxedPositionSet`. -/
lemma relaxedPositionSet_def (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) :
    relaxedPositionSet y req K_RIS =
      {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = K_RIS ∧ ∀ k, req k ≤ ∑ i, x i * y k i} := rfl

/-- Membership characterization of `relaxedPositionSet`. -/
@[simp, grind =]
lemma mem_relaxedPositionSet_iff (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ)
    (x : ι → ℝ) :
    x ∈ relaxedPositionSet y req K_RIS ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i = K_RIS ∧ ∀ k, req k ≤ ∑ i, x i * y k i :=
  Iff.rfl

/-- Every binary feasible vector belongs to `relaxedPositionSet y req K_RIS`. -/
theorem binaryPositionSet_subset_relaxedPositionSet (y : Fin m → ι → ℝ) (req : Fin m → ℝ)
    (K_RIS : ℝ) :
    binaryPositionSet y req K_RIS ⊆ relaxedPositionSet y req K_RIS := by
  rintro x ⟨hbin, hsum, hsinr⟩
  refine ⟨fun i ↦ ?_, hsum, hsinr⟩
  rcases hbin i with h0 | h1
  · rw [h0]; norm_num
  · rw [h1]; norm_num

/-- A binary vector `x ∈ binaryPositionSet y req (K : ℝ)` selects `K` candidates. -/
theorem card_filter_eq_of_mem_binaryPositionSet (y : Fin m → ι → ℝ)
    (req : Fin m → ℝ) (K : ℕ) {x : ι → ℝ} (hx : x ∈ binaryPositionSet y req (K : ℝ)) :
    (Finset.univ.filter fun i : ι ↦ x i = 1).card = K := by
  classical
  rcases hx with ⟨hbin, hsum, _⟩
  have hcast : ((Finset.univ.filter fun i : ι ↦ x i = 1).card : ℝ) = (K : ℝ) := by
    rw [← hsum, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hbin i with h0 | h1
    · simp [h0]
    · simp [h1]
  exact Nat.cast_injective hcast

/-- For binary `x`, `gridLaplacian` equals the base Laplacian plus the selected candidate sum. -/
theorem gridLaplacian_eq_sum_of_binary {V : Type*} [Fintype V] [DecidableEq V]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    {x : ι → ℝ} (hbin : ∀ i, x i = 0 ∨ x i = 1) :
    gridLaplacian baseNet candNet x =
      baseNet.laplacianMatrix +
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i = 1), (candNet i).laplacianMatrix := by
  classical
  rw [gridLaplacian_def, Matrix.lmiEval_def, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hbin i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- On any nontrivial finite vertex set, the Fiedler objective on `relaxedPositionSet` is bounded
above. -/
theorem bddAbove_fiedlerValue_relaxedPositionSet {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) :
    BddAbove ((fun x ↦ Matrix.fiedlerValue (gridLaplacian baseNet candNet x)) ''
      relaxedPositionSet y req K_RIS) := by
  obtain ⟨u, hu1, hu0, _⟩ := Matrix.exists_unit_eigenvector_fiedlerValue
    baseNet.laplacianMatrix_transpose (baseNet.laplacianMatrix_mulVec_const 1)
  refine ⟨u ⬝ᵥ baseNet.laplacianMatrix.mulVec u +
      ∑ i : ι, u ⬝ᵥ (candNet i).laplacianMatrix.mulVec u, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hle := Matrix.fiedlerValue_le_dotProduct (gridLaplacian baseNet candNet x) hu1 hu0
  have hquad : u ⬝ᵥ (gridLaplacian baseNet candNet x).mulVec u =
      u ⬝ᵥ baseNet.laplacianMatrix.mulVec u +
        ∑ i : ι, x i * (u ⬝ᵥ (candNet i).laplacianMatrix.mulVec u) := by
    rw [gridLaplacian_def, Matrix.lmiEval_def, Matrix.add_mulVec, Matrix.sum_mulVec,
      dotProduct_add, dotProduct_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hquad] at hle
  refine hle.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_))
  have hpsd : 0 ≤ u ⬝ᵥ (candNet i).laplacianMatrix.mulVec u := by
    simpa only [star_trivial] using
      (candNet i).posSemidef_laplacianMatrix.dotProduct_mulVec_nonneg u
  exact mul_le_of_le_one_left hpsd (hx.1 i).2

/-- Relaxation upper bound: when `binaryPositionSet` is nonempty, the optimal binary Fiedler value
`\eqref{UAVnewnew}` is bounded above by the optimal relaxed Fiedler value `\eqref{cnovex1}`. -/
theorem binaryPositionSet_sSup_le_relaxedPositionSet_sSup {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ)
    (hne : (binaryPositionSet y req K_RIS).Nonempty) :
    sSup ((fun x ↦ Matrix.fiedlerValue (gridLaplacian baseNet candNet x)) ''
        binaryPositionSet y req K_RIS) ≤
      sSup ((fun x ↦ Matrix.fiedlerValue (gridLaplacian baseNet candNet x)) ''
        relaxedPositionSet y req K_RIS) :=
  csSup_le_csSup (bddAbove_fiedlerValue_relaxedPositionSet baseNet candNet y req K_RIS)
    (hne.image _) (Set.image_mono (binaryPositionSet_subset_relaxedPositionSet y req K_RIS))

end BinaryAndRelaxed

/-! ### 3. Proposition 3: Convexity and Equivalent SDP Reformulation (`\eqref{SDP}`) -/

section PropositionThree

variable {V ι : Type*} [Fintype V] [Fintype ι] {m : ℕ}

/-- The relaxed feasible set `relaxedPositionSet y req K_RIS` is convex in `ι → ℝ`. -/
theorem convex_relaxedPositionSet (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) :
    Convex ℝ (relaxedPositionSet y req K_RIS) := by
  rintro x ⟨hx_box, hx_sum, hx_sinr⟩ z ⟨hz_box, hz_sum, hz_sinr⟩ a b ha hb hab
  refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hx_box i).1) (mul_nonneg hb (hz_box i).1), ?_⟩,
    ?_, fun k ↦ ?_⟩
  · calc (a • x + b • z) i = a * x i + b * z i := rfl
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx_box i).2 ha)
          (mul_le_mul_of_nonneg_left (hz_box i).2 hb)
      _ = 1 := by linarith
  · calc ∑ i : ι, (a • x + b • z) i
        = a * (∑ i : ι, x i) + b * (∑ i : ι, z i) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ = K_RIS := by rw [hx_sum, hz_sum]; linear_combination K_RIS * hab
  · calc req k = a * req k + b * req k := by linear_combination -(req k * hab)
      _ ≤ a * (∑ i : ι, x i * y k i) + b * (∑ i : ι, z i * y k i) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx_sinr k) ha)
            (mul_le_mul_of_nonneg_left (hz_sinr k) hb)
      _ = ∑ i : ι, (a • x + b • z) i * y k i := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
            Finset.sum_add_distrib, ← Finset.mul_sum]

variable [DecidableEq V]

/-- **Proposition 3 (part 1, concavity)**: on any nontrivial finite vertex set, the Fiedler value
$\mathbf{x} \mapsto \lambda_2(\mathbf{L}'(\mathbf{x}))$ is concave on the convex set
`relaxedPositionSet y req K_RIS`, so `\eqref{cnovex1}` is a convex maximization problem. -/
theorem concaveOn_fiedlerValue_gridLaplacian [Nontrivial V]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) :
    ConcaveOn ℝ (relaxedPositionSet y req K_RIS)
      (fun x ↦ Matrix.fiedlerValue (gridLaplacian baseNet candNet x)) :=
  Matrix.concaveOn_fiedlerValue_lmiEval baseNet.laplacianMatrix
    (fun i ↦ (candNet i).laplacianMatrix) (convex_relaxedPositionSet y req K_RIS)

/-- Feasible set of the equivalent SDP reformulation `\eqref{SDP}`:
$\{(\mathbf{x}, s) : \mathbf{x} \in \mathcal{X}_{\mathrm{rel}},\;
s(\mathbf{I} - \frac{1}{|V|}\mathbf{1}\mathbf{1}^T) \preceq \mathbf{L}'(\mathbf{x})\}$. -/
def sdpFeasibleSet (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) : Set ((ι → ℝ) × ℝ) :=
  {p | p.1 ∈ relaxedPositionSet y req K_RIS ∧
    p.2 • Matrix.centeringProj V ≤ gridLaplacian baseNet candNet p.1}

/-- Definitional unfolding of `sdpFeasibleSet`. -/
lemma sdpFeasibleSet_def (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) :
    sdpFeasibleSet baseNet candNet y req K_RIS =
      {p | p.1 ∈ relaxedPositionSet y req K_RIS ∧
        p.2 • Matrix.centeringProj V ≤ gridLaplacian baseNet candNet p.1} := rfl

/-- Raw LMI membership characterization of `sdpFeasibleSet`. -/
lemma mem_sdpFeasibleSet_raw_iff (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) (p : (ι → ℝ) × ℝ) :
    p ∈ sdpFeasibleSet baseNet candNet y req K_RIS ↔
      p.1 ∈ relaxedPositionSet y req K_RIS ∧
        p.2 • Matrix.centeringProj V ≤ gridLaplacian baseNet candNet p.1 :=
  Iff.rfl

/-- Exact hypograph characterization of `sdpFeasibleSet`: `(x, s) ∈ sdpFeasibleSet ...` iff
`x ∈ relaxedPositionSet ...` and `s ≤ Matrix.fiedlerValue (gridLaplacian baseNet candNet x)`. -/
theorem mem_sdpFeasibleSet_iff [Nontrivial V]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) (x : ι → ℝ) (s : ℝ) :
    (x, s) ∈ sdpFeasibleSet baseNet candNet y req K_RIS ↔
      x ∈ relaxedPositionSet y req K_RIS ∧
        s ≤ Matrix.fiedlerValue (gridLaplacian baseNet candNet x) := by
  rw [mem_sdpFeasibleSet_raw_iff]
  exact and_congr_right fun _ ↦
    Matrix.smul_centeringProj_le_iff_le_fiedlerValue
      (isSymm_gridLaplacian baseNet candNet x) (gridLaplacian_mulVec_one baseNet candNet x) s

/-- The SDP feasible set `sdpFeasibleSet baseNet candNet y req K_RIS` is convex in
`(ι → ℝ) × ℝ`. -/
theorem convex_sdpFeasibleSet (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) :
    Convex ℝ (sdpFeasibleSet baseNet candNet y req K_RIS) := by
  rintro ⟨x₁, s₁⟩ hx₁ ⟨x₂, s₂⟩ hx₂ a b ha hb hab
  rw [mem_sdpFeasibleSet_raw_iff] at hx₁ hx₂ ⊢
  refine ⟨convex_relaxedPositionSet y req K_RIS hx₁.1 hx₂.1 ha hb hab, ?_⟩
  have h1 := Matrix.le_iff.mp hx₁.2
  have h2 := Matrix.le_iff.mp hx₂.2
  dsimp only at h1 h2
  refine Matrix.le_iff.mpr ?_
  have heq : gridLaplacian baseNet candNet (a • x₁ + b • x₂) -
        (a * s₁ + b * s₂) • Matrix.centeringProj V =
      a • (gridLaplacian baseNet candNet x₁ - s₁ • Matrix.centeringProj V) +
        b • (gridLaplacian baseNet candNet x₂ - s₂ • Matrix.centeringProj V) := by
    simp only [gridLaplacian_def, Matrix.lmiEval_affine_combo hab, smul_sub, add_smul, smul_smul]
    abel
  change (gridLaplacian baseNet candNet (a • x₁ + b • x₂) -
      (a * s₁ + b * s₂) • Matrix.centeringProj V).PosSemidef
  rw [heq]
  exact (h1.smul ha).add (h2.smul hb)

/-- **Proposition 3 (part 2a, optimal-solution correspondence)**: `xStar` maximizes
`Matrix.fiedlerValue (gridLaplacian baseNet candNet x)` on `relaxedPositionSet y req K_RIS` iff
`(xStar, Matrix.fiedlerValue (gridLaplacian baseNet candNet xStar))` maximizes `s` on
`sdpFeasibleSet baseNet candNet y req K_RIS`. -/
theorem sdp_isMaxOn_iff [Nontrivial V]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) (xStar : ι → ℝ) :
    IsMaxOn (fun x ↦ Matrix.fiedlerValue (gridLaplacian baseNet candNet x))
        (relaxedPositionSet y req K_RIS) xStar ↔
      IsMaxOn Prod.snd (sdpFeasibleSet baseNet candNet y req K_RIS)
        (xStar, Matrix.fiedlerValue (gridLaplacian baseNet candNet xStar)) := by
  constructor
  · rintro hmax ⟨x, s⟩ hxs
    rw [mem_sdpFeasibleSet_iff] at hxs
    exact hxs.2.trans (hmax hxs.1)
  · intro hmax x hx
    exact hmax ((mem_sdpFeasibleSet_iff baseNet candNet y req K_RIS x _).mpr ⟨hx, le_rfl⟩)

/-- Any feasible SDP maximizer `p = (x*, s*)` attains `s* = λ₂(L'(x*))` and yields an optimal
solution `x*` of `\eqref{cnovex1}` (and conversely). -/
theorem mem_sdpFeasibleSet_and_isMaxOn_iff [Nontrivial V]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ) (p : (ι → ℝ) × ℝ) :
    (p ∈ sdpFeasibleSet baseNet candNet y req K_RIS ∧
        IsMaxOn Prod.snd (sdpFeasibleSet baseNet candNet y req K_RIS) p) ↔
      (p.1 ∈ relaxedPositionSet y req K_RIS ∧
        IsMaxOn (fun x ↦ Matrix.fiedlerValue (gridLaplacian baseNet candNet x))
          (relaxedPositionSet y req K_RIS) p.1 ∧
        p.2 = Matrix.fiedlerValue (gridLaplacian baseNet candNet p.1)) := by
  rcases p with ⟨x, s⟩
  constructor
  · rintro ⟨hp, hmax⟩
    rw [mem_sdpFeasibleSet_iff] at hp
    have hge := hmax ((mem_sdpFeasibleSet_iff baseNet candNet y req K_RIS x _).mpr ⟨hp.1, le_rfl⟩)
    have heq : s = Matrix.fiedlerValue (gridLaplacian baseNet candNet x) := le_antisymm hp.2 hge
    refine ⟨hp.1, ?_, heq⟩
    rw [heq] at hmax
    exact (sdp_isMaxOn_iff baseNet candNet y req K_RIS x).mpr hmax
  · rintro ⟨hx, hmax, hs⟩
    dsimp only at hx hmax hs
    subst hs
    exact ⟨(mem_sdpFeasibleSet_iff baseNet candNet y req K_RIS x _).mpr ⟨hx, le_rfl⟩,
      (sdp_isMaxOn_iff baseNet candNet y req K_RIS x).mp hmax⟩

/-- **Proposition 3 (part 2b, optimal-value equality)**: when `relaxedPositionSet y req K_RIS` is
nonempty, the supremum of `Matrix.fiedlerValue (gridLaplacian baseNet candNet x)` over
`relaxedPositionSet y req K_RIS` equals the supremum of `s` over `sdpFeasibleSet`. -/
theorem sSup_sdpFeasibleSet_eq [Nontrivial V]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ)
    (hne : (relaxedPositionSet y req K_RIS).Nonempty) :
    sSup ((fun x ↦ Matrix.fiedlerValue (gridLaplacian baseNet candNet x)) ''
        relaxedPositionSet y req K_RIS) =
      sSup (Prod.snd '' sdpFeasibleSet baseNet candNet y req K_RIS) := by
  have hBddC := bddAbove_fiedlerValue_relaxedPositionSet baseNet candNet y req K_RIS
  have hBddS : BddAbove (Prod.snd '' sdpFeasibleSet baseNet candNet y req K_RIS) := by
    obtain ⟨M, hM⟩ := hBddC
    refine ⟨M, ?_⟩
    rintro s ⟨⟨x, s'⟩, hxs, rfl⟩
    rw [mem_sdpFeasibleSet_iff] at hxs
    exact hxs.2.trans (hM ⟨x, hxs.1, rfl⟩)
  have hneS : (Prod.snd '' sdpFeasibleSet baseNet candNet y req K_RIS).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨Matrix.fiedlerValue (gridLaplacian baseNet candNet x₀),
      ⟨x₀, Matrix.fiedlerValue (gridLaplacian baseNet candNet x₀)⟩, ?_, rfl⟩
    exact (mem_sdpFeasibleSet_iff baseNet candNet y req K_RIS x₀ _).mpr ⟨hx₀, le_rfl⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) (csSup_le hneS ?_)
  · rintro _ ⟨x, hx, rfl⟩
    refine le_csSup hBddS ⟨⟨x, Matrix.fiedlerValue (gridLaplacian baseNet candNet x)⟩, ?_, rfl⟩
    exact (mem_sdpFeasibleSet_iff baseNet candNet y req K_RIS x _).mpr ⟨hx, le_rfl⟩
  · rintro s ⟨⟨x, s'⟩, hxs, rfl⟩
    rw [mem_sdpFeasibleSet_iff] at hxs
    exact hxs.2.trans (le_csSup hBddC ⟨x, hxs.1, rfl⟩)

/-- **Proposition 3 (part 2, exact SDP equivalence)**: combined equivalence of optimal feasible
solutions and optimal objective values between `\eqref{cnovex1}` and `\eqref{SDP}`. -/
theorem sdp_equiv_relaxedPosition [Nontrivial V]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (y : Fin m → ι → ℝ) (req : Fin m → ℝ) (K_RIS : ℝ)
    (hne : (relaxedPositionSet y req K_RIS).Nonempty) :
    (∀ xStar : ι → ℝ,
        (xStar ∈ relaxedPositionSet y req K_RIS ∧
          IsMaxOn (fun x ↦ Matrix.fiedlerValue (gridLaplacian baseNet candNet x))
            (relaxedPositionSet y req K_RIS) xStar) ↔
        ((xStar, Matrix.fiedlerValue (gridLaplacian baseNet candNet xStar)) ∈
            sdpFeasibleSet baseNet candNet y req K_RIS ∧
          IsMaxOn Prod.snd (sdpFeasibleSet baseNet candNet y req K_RIS)
            (xStar, Matrix.fiedlerValue (gridLaplacian baseNet candNet xStar)))) ∧
      sSup ((fun x ↦ Matrix.fiedlerValue (gridLaplacian baseNet candNet x)) ''
          relaxedPositionSet y req K_RIS) =
        sSup (Prod.snd '' sdpFeasibleSet baseNet candNet y req K_RIS) :=
  ⟨fun xStar ↦ and_congr
      (by simp only [mem_sdpFeasibleSet_iff, le_rfl, and_true])
      (sdp_isMaxOn_iff baseNet candNet y req K_RIS xStar),
    sSup_sdpFeasibleSet_eq baseNet candNet y req K_RIS hne⟩

/-- **Dimensionality sharpness of `\eqref{SDP}`**: whenever `|V| < J_card`, replacing `|V|⁻¹` by
`J_card⁻¹` in `s • (I - J_card⁻¹ • 1 1^T) ≤ L'(x)` fails for every `s > 0`. -/
theorem sdp_centering_denominator_sharpness [Nontrivial V]
    (baseNet : ElectricalNetwork.ResistorNetwork V)
    (candNet : ι → ElectricalNetwork.ResistorNetwork V)
    (x : ι → ℝ) {J_card s : ℝ} (hJ : (Fintype.card V : ℝ) < J_card) (hs : 0 < s) :
    ¬ (s • ((1 : Matrix V V ℝ) - J_card⁻¹ • ElectricalNetwork.allOnesMatrix V) ≤
      gridLaplacian baseNet candNet x) :=
  Matrix.not_smul_one_sub_inv_allOnes_le_of_lt (gridLaplacian_mulVec_one baseNet candNet x) hJ hs

end PropositionThree

/-! ### 4. Top-$K_{\mathrm{RIS}}$ Rounding Procedure (Line 541) -/

section TopKRounding

/-- Descending-order sorting permutation of `Fin J` for `x : Fin J → ℝ` via `Tuple.sortDesc`. -/
noncomputable def topKSortPerm {J : ℕ} (x : Fin J → ℝ) : Equiv.Perm (Fin J) :=
  Tuple.sortDesc x

/-- Definitional unfolding of `topKSortPerm`. -/
lemma topKSortPerm_def {J : ℕ} (x : Fin J → ℝ) : topKSortPerm x = Tuple.sortDesc x := rfl

/-- `x ∘ topKSortPerm x` is antitone (non-increasing). -/
theorem antitone_comp_topKSortPerm {J : ℕ} (x : Fin J → ℝ) : Antitone (x ∘ topKSortPerm x) :=
  Tuple.antitone_sortDesc x

/-- Top-$K_{\mathrm{RIS}}$ rounding operator (line 541): sets the `K` largest entries under
`topKSortPerm x` to `1` and the remaining entries to `0`. -/
noncomputable def roundTopK {J : ℕ} (x : Fin J → ℝ) (K : ℕ) : Fin J → ℝ :=
  fun i ↦ if ((topKSortPerm x).symm i).val < K then 1 else 0

/-- Definitional unfolding of `roundTopK`. -/
lemma roundTopK_def {J : ℕ} (x : Fin J → ℝ) (K : ℕ) :
    roundTopK x K = fun i ↦ if ((topKSortPerm x).symm i).val < K then 1 else 0 := rfl

/-- Pointwise evaluation of `roundTopK`. -/
@[simp, grind =]
lemma roundTopK_apply {J : ℕ} (x : Fin J → ℝ) (K : ℕ) (i : Fin J) :
    roundTopK x K i = if ((topKSortPerm x).symm i).val < K then 1 else 0 := rfl

/-- Every entry of `roundTopK x K` is binary (`0` or `1`). -/
theorem roundTopK_binary {J : ℕ} (x : Fin J → ℝ) (K : ℕ) :
    ∀ i : Fin J, roundTopK x K i = 0 ∨ roundTopK x K i = 1 := fun i ↦ by
  rw [roundTopK_apply]; split_ifs <;> simp

/-- Whenever `K ≤ J`, `roundTopK x K` sums to `K`. -/
theorem sum_roundTopK {J : ℕ} (x : Fin J → ℝ) {K : ℕ} (hK : K ≤ J) :
    ∑ i : Fin J, roundTopK x K i = (K : ℝ) := by
  let σ : Equiv.Perm (Fin J) := topKSortPerm x
  rw [(Equiv.sum_comp σ (fun i ↦ roundTopK x K i)).symm]
  have hterm : ∀ r : Fin J, roundTopK x K (σ r) = if r.val < K then (1 : ℝ) else 0 := fun r ↦ by
    simp [roundTopK_apply, σ]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have himg : (Finset.univ.filter fun r : Fin J ↦ r.val < K) =
      Finset.image (Fin.castLE hK) Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  have hinj : Function.Injective (Fin.castLE hK) := fun _ _ h ↦
    Fin.ext (by simpa using congrArg Fin.val h)
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Every entry selected by `roundTopK x K` is at least as large as every unselected entry. -/
theorem roundTopK_le_of_eq_one_eq_zero {J : ℕ} (x : Fin J → ℝ) (K : ℕ) {i j : Fin J}
    (hi : roundTopK x K i = 1) (hj : roundTopK x K j = 0) :
    x j ≤ x i := by
  have hi_lt : ((topKSortPerm x).symm i).val < K := by
    by_contra h; simp [roundTopK_apply, h] at hi
  have hj_ge : K ≤ ((topKSortPerm x).symm j).val := by
    by_contra h; simp [roundTopK_apply, lt_of_not_ge h] at hj
  simpa using antitone_comp_topKSortPerm x
    (show (topKSortPerm x).symm i ≤ (topKSortPerm x).symm j by
      change ((topKSortPerm x).symm i).val ≤ ((topKSortPerm x).symm j).val; omega)

/-- `roundTopK x K` maximizes `∑ i, b i * x i` over all binary vectors `b` summing to `K`. -/
theorem sum_mul_roundTopK_ge {J : ℕ} (x : Fin J → ℝ) {K : ℕ} (hK : K ≤ J)
    {b : Fin J → ℝ} (hb_bin : ∀ i, b i = 0 ∨ b i = 1) (hb_sum : ∑ i : Fin J, b i = (K : ℝ)) :
    ∑ i : Fin J, b i * x i ≤ ∑ i : Fin J, roundTopK x K i * x i := by
  by_cases hK0 : K = 0
  · subst hK0
    have hb_nn : ∀ i ∈ (Finset.univ : Finset (Fin J)), 0 ≤ b i := fun i _ ↦ by
      rcases hb_bin i with h0 | h1 <;> linarith
    have hb0 : ∀ i ∈ (Finset.univ : Finset (Fin J)), b i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hb_nn).mp (by simpa using hb_sum)
    simp [hb0]
  · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
    let k₀ : Fin J := ⟨K - 1, by omega⟩
    let t : ℝ := x (topKSortPerm x k₀)
    have hterm : ∀ i : Fin J, 0 ≤ (roundTopK x K i - b i) * (x i - t) := fun i ↦ by
      rcases roundTopK_binary x K i with hr0 | hr1
      · have hrank : K ≤ ((topKSortPerm x).symm i).val := by
          by_contra hlt; simp [roundTopK_apply, lt_of_not_ge hlt] at hr0
        have hx_le : x i ≤ t := by
          simpa [t] using antitone_comp_topKSortPerm x
            (show k₀ ≤ (topKSortPerm x).symm i by
              change K - 1 ≤ ((topKSortPerm x).symm i).val; omega)
        have hb_nn : 0 ≤ b i := by rcases hb_bin i with h0 | h1 <;> linarith
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have hrank : ((topKSortPerm x).symm i).val < K := by
          by_contra hge; simp [roundTopK_apply, hge] at hr1
        have hx_ge : t ≤ x i := by
          simpa [t] using antitone_comp_topKSortPerm x
            (show (topKSortPerm x).symm i ≤ k₀ by
              change ((topKSortPerm x).symm i).val ≤ K - 1; omega)
        have hb_le : b i ≤ 1 := by rcases hb_bin i with h0 | h1 <;> linarith
        exact mul_nonneg (by linarith) (by linarith)
    have hsum_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hpt : ∀ i : Fin J, (roundTopK x K i - b i) * (x i - t) =
        (roundTopK x K i * x i - b i * x i) - t * (roundTopK x K i - b i) := fun i ↦ by ring
    have hsum_eq :
        ∑ i : Fin J, (roundTopK x K i - b i) * (x i - t) =
          (∑ i : Fin J, roundTopK x K i * x i - ∑ i : Fin J, b i * x i) -
            t * (∑ i : Fin J, roundTopK x K i - ∑ i : Fin J, b i) := by
      calc ∑ i : Fin J, (roundTopK x K i - b i) * (x i - t)
          = ∑ i : Fin J, ((roundTopK x K i * x i - b i * x i) -
              t * (roundTopK x K i - b i)) := Finset.sum_congr rfl fun i _ ↦ hpt i
        _ = (∑ i : Fin J, (roundTopK x K i * x i - b i * x i)) -
              ∑ i : Fin J, t * (roundTopK x K i - b i) := Finset.sum_sub_distrib _ _
        _ = (∑ i : Fin J, roundTopK x K i * x i - ∑ i : Fin J, b i * x i) -
              t * (∑ i : Fin J, roundTopK x K i - ∑ i : Fin J, b i) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hsum_eq, sum_roundTopK x hK, hb_sum, sub_self, mul_zero, sub_zero] at hsum_nn
    linarith

/-- For any fractional vector `x ∈ [0, 1]^J`, `roundTopK x K` minimizes the $\ell_1$ rounding
distance `∑ i, |b i - x i|` over all binary vectors `b` summing to `K`. -/
theorem l1Dist_roundTopK_le {J : ℕ} {x : Fin J → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {K : ℕ} (hK : K ≤ J) {b : Fin J → ℝ} (hb_bin : ∀ i, b i = 0 ∨ b i = 1)
    (hb_sum : ∑ i : Fin J, b i = (K : ℝ)) :
    ∑ i : Fin J, |roundTopK x K i - x i| ≤ ∑ i : Fin J, |b i - x i| := by
  have hl1_id : ∀ {c : Fin J → ℝ}, (∀ i, c i = 0 ∨ c i = 1) →
      ∑ i : Fin J, |c i - x i| = ∑ i : Fin J, x i + ∑ i : Fin J, c i -
        2 * ∑ i : Fin J, c i * x i := fun {c} hc ↦ by
    have hpt : ∀ i : Fin J, |c i - x i| = x i + c i - 2 * (c i * x i) := fun i ↦ by
      rcases hc i with h0 | h1
      · rw [h0, zero_sub, abs_neg, abs_of_nonneg (hx i).1]; ring
      · rw [h1, abs_of_nonneg (sub_nonneg.mpr (hx i).2)]; ring
    calc ∑ i : Fin J, |c i - x i|
        = ∑ i : Fin J, (x i + c i - 2 * (c i * x i)) := Finset.sum_congr rfl fun i _ ↦ hpt i
      _ = ∑ i : Fin J, (x i + c i) - ∑ i : Fin J, 2 * (c i * x i) := Finset.sum_sub_distrib _ _
      _ = ∑ i : Fin J, x i + ∑ i : Fin J, c i - 2 * ∑ i : Fin J, c i * x i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hl1_id (roundTopK_binary x K), hl1_id hb_bin, sum_roundTopK x hK, hb_sum]
  linarith [sum_mul_roundTopK_ge x hK hb_bin hb_sum]

end TopKRounding

/-! ### 5. Concrete 3D Grid and Network Witness -/

section ConcreteWitness

/-- Base 3-vertex path resistor network $0 - 2 - 1$ for the positioning witness. -/
noncomputable def sampleBaseNet : ElectricalNetwork.ResistorNetwork (Fin 3) :=
  (ElectricalNetwork.singleEdgeNetwork (Fin 3) 0 2 1 (by norm_num)).add
    (ElectricalNetwork.singleEdgeNetwork (Fin 3) 1 2 1 (by norm_num))

/-- Pointwise conductance of `sampleBaseNet`. -/
@[simp, grind =]
lemma sampleBaseNet_conductance (i j : Fin 3) :
    sampleBaseNet.conductance i j =
      (ElectricalNetwork.singleEdgeNetwork (Fin 3) 0 2 1 (by norm_num)).conductance i j +
        (ElectricalNetwork.singleEdgeNetwork (Fin 3) 1 2 1 (by norm_num)).conductance i j :=
  rfl

/-- Candidate single-edge grid networks on `Fin 3`. -/
noncomputable def sampleCandNet : Fin 3 → ElectricalNetwork.ResistorNetwork (Fin 3)
  | 0 => ElectricalNetwork.singleEdgeNetwork (Fin 3) 0 1 1 (by norm_num)
  | 1 => ElectricalNetwork.singleEdgeNetwork (Fin 3) 0 1 2 (by norm_num)
  | 2 => ElectricalNetwork.singleEdgeNetwork (Fin 3) 1 2 1 (by norm_num)

/-- Candidate SINR vectors for `K_RIS = 2` UAVs across `J = 3` grid points. -/
noncomputable def sampleSinrVec : Fin 2 → Fin 3 → ℝ
  | 0 => ![3, 2, 1]
  | 1 => ![2, 3, 1]

/-- Required SINR thresholds for the witness. -/
noncomputable def sampleReqVec : Fin 2 → ℝ := ![4, 4]

/-- Strictly fractional feasible point in `relaxedPositionSet` whose top-2 rounding is
`![1, 1, 0]`. -/
noncomputable def sampleFractionalX : Fin 3 → ℝ := ![4 / 5, 7 / 10, 1 / 2]

/-- Joint non-vacuity witness on `sampleBaseNet` (`Fin 3`, 3 candidate grid links):
`sampleFractionalX ∈ relaxedPositionSet`, `roundTopK sampleFractionalX 2 = ![1, 1, 0] ∈
binaryPositionSet`, `(![1, 1, 0], 1) ∈ sdpFeasibleSet`, and `sdp_centering_denominator_sharpness`
refutes the $J = 40$ denominator at `s = 1`. -/
theorem samplePositioning_joint_witness :
    sampleFractionalX ∈ relaxedPositionSet sampleSinrVec sampleReqVec 2 ∧
      roundTopK sampleFractionalX 2 = ![1, 1, 0] ∧
      roundTopK sampleFractionalX 2 ∈ binaryPositionSet sampleSinrVec sampleReqVec 2 ∧
      ((![1, 1, 0] : Fin 3 → ℝ), (1 : ℝ)) ∈
        sdpFeasibleSet sampleBaseNet sampleCandNet sampleSinrVec sampleReqVec 2 ∧
      1 ≤ Matrix.fiedlerValue (gridLaplacian sampleBaseNet sampleCandNet ![1, 1, 0]) ∧
      ¬ ((1 : ℝ) • ((1 : Matrix (Fin 3) (Fin 3) ℝ) -
            (40 : ℝ)⁻¹ • ElectricalNetwork.allOnesMatrix (Fin 3)) ≤
          gridLaplacian sampleBaseNet sampleCandNet ![1, 1, 0]) := by
  have hfrac : sampleFractionalX ∈ relaxedPositionSet sampleSinrVec sampleReqVec 2 := by
    rw [mem_relaxedPositionSet_iff]
    refine ⟨fun i ↦ ?_, ?_, fun k ↦ ?_⟩
    · fin_cases i <;> simp [sampleFractionalX] <;> norm_num
    · simp [sampleFractionalX, Fin.sum_univ_three]; norm_num
    · fin_cases k <;>
        simp [sampleFractionalX, sampleSinrVec, sampleReqVec, Fin.sum_univ_three] <;> norm_num
  have hround : roundTopK sampleFractionalX 2 = ![1, 1, 0] := by
    have hsort : topKSortPerm sampleFractionalX = Equiv.refl (Fin 3) := by
      rw [topKSortPerm_def, eq_comm, Tuple.eq_sortDesc_iff]
      refine ⟨fun i j hij ↦ ?_, fun i j hij _ ↦ hij⟩
      fin_cases i <;> fin_cases j <;> simp_all [sampleFractionalX] <;> norm_num
    ext i; fin_cases i <;> simp [roundTopK_apply, hsort]
  have hbin : (![1, 1, 0] : Fin 3 → ℝ) ∈ binaryPositionSet sampleSinrVec sampleReqVec 2 := by
    rw [mem_binaryPositionSet_iff]
    refine ⟨fun i ↦ ?_, ?_, fun k ↦ ?_⟩
    · fin_cases i <;> simp
    · simp [Fin.sum_univ_three]; norm_num
    · fin_cases k <;> simp [sampleSinrVec, sampleReqVec, Fin.sum_univ_three] <;> norm_num
  have hrel := binaryPositionSet_subset_relaxedPositionSet _ _ _ hbin
  have hfiedler : 1 ≤ Matrix.fiedlerValue
      (gridLaplacian sampleBaseNet sampleCandNet ![1, 1, 0]) := by
    refine le_trans ?_ (fiedlerValue_gridLaplacian_ge_of_nonneg sampleBaseNet sampleCandNet
      (fun i ↦ by fin_cases i <;> norm_num))
    rw [← sampleBaseNet.smul_centeringProj_le_laplacianMatrix_iff 1, Matrix.le_iff,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨sampleBaseNet.isHermitian_laplacianMatrix.sub
      (by simpa using Matrix.isHermitian_centeringProj (Fin 3)), fun u ↦ ?_⟩
    have hL : u ⬝ᵥ sampleBaseNet.laplacianMatrix.mulVec u =
        (u 0 - u 2) ^ 2 + (u 2 - u 1) ^ 2 := by
      rw [sampleBaseNet.dotProduct_laplacianMatrix_mulVec_eq_half_sum_sq]
      simp only [sampleBaseNet_conductance, ElectricalNetwork.singleEdgeNetwork_conductance,
        Fin.sum_univ_three]
      norm_num; ring
    have hM : u ⬝ᵥ ((1 : ℝ) • Matrix.centeringProj (Fin 3)).mulVec u =
        ((u 0 - u 1) ^ 2 + (u 1 - u 2) ^ 2 + (u 2 - u 0) ^ 2) / 3 := by
      simp only [one_smul, dotProduct, Matrix.mulVec, Matrix.centeringProj_apply,
        Fin.sum_univ_three]
      norm_num; ring
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hL, hM, sub_nonneg]
    nlinarith [sq_nonneg (u 0 - u 1), sq_nonneg (u 0 + u 1 - 2 * u 2)]
  exact ⟨hfrac, hround, hround ▸ hbin,
    (mem_sdpFeasibleSet_iff sampleBaseNet sampleCandNet sampleSinrVec sampleReqVec 2
      ![1, 1, 0] 1).mpr ⟨hrel, hfiedler⟩,
    hfiedler,
    sdp_centering_denominator_sharpness sampleBaseNet sampleCandNet ![1, 1, 0]
      (by norm_num : (Fintype.card (Fin 3) : ℝ) < 40) (by norm_num)⟩

end ConcreteWitness

end Papers.arxiv_2606_11523
