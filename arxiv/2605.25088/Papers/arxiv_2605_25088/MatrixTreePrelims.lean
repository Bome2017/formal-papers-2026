/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, "The size of the
   spanning-tree spectrum of simple graphs", arXiv:2605.25088 (v1),
   https://arxiv.org/abs/2605.25088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.Combinatorics.LabeledTree.Cayley
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Matrix-Tree, Divisor, and Two-Copy Block-Determinant Preliminaries (`arXiv:2605.25088`)

Foundational preliminaries for the spanning-tree spectrum lower bound of `arXiv:2605.25088`
(Section 2):

1. **Simple-graph spanning-tree counts and spectrum**:
   `spanningTreeCount`, positivity for connected finite graphs, monotonicity under
   subgraph inclusion, Cayley's `n ^ (n - 2)` upper bound, isomorphism invariance, and the
   spanning-tree spectrum `spanningTreeSpectrum` with its finiteness and
   `n ^ (n - 2) + 1` cardinality bound.
2. **Kirchhoff's Matrix-Tree Theorem (`Graph` and `SimpleGraph`)**:
   Integer cofactor specialization `det_reducedLaplacian_one_int` for multigraphs, and the
   unpinned cofactor deletion interface `reducedLapMatrix` with weighted and unweighted
   Kirchhoff determinant identities (`det_reducedLapMatrix_eq_sum_spanningTree`,
   `det_reducedLapMatrix_one`, `det_reducedLapMatrix_one_int`).
3. **Divisor-function and factorization-fiber bounds**:
   Uniform asymptotic divisor bounds `card_divisors_le_rpow_of_le` and
   `sigma_zero_le_rpow_of_le`, plus the positive product-fiber bound
   `ncard_mul_eq_le_card_divisors`.
4. **Two-copy block-determinant identity**:
   The twin-copy block matrix `twoCopyBlockMatrix`, the reduced matrix
   `twoCopyReducedBlockMatrix`, the general commutative-ring identity
   `det_twoCopyBlockMatrix`, and its integer specialization
   `det_twoCopyBlockMatrix_fin_int`.
5. **Non-vacuity and sharpness witnesses**:
   Concrete evaluations on `⊤ : SimpleGraph (Fin 3)` (`τ(K₃) = 3`), nontrivial twin-copy coupling
   over `Fin 1`, `Fin 1`, `ℤ`, and failure of finiteness for `D = 0` in the product-fiber bound.

## Main declarations

- **Simple-graph spanning-tree counts & spectrum**:
  `Papers.arxiv_2605_25088.spanningTreeCount`, `Papers.arxiv_2605_25088.spanningTreeCount_def`,
  `Papers.arxiv_2605_25088.spanningTreeCount_pos`,
  `Papers.arxiv_2605_25088.spanningTreeCount_le_of_le`,
  `Papers.arxiv_2605_25088.spanningTreeCount_le_cayley`,
  `Papers.arxiv_2605_25088.spanningTreeCount_iso`,
  `Papers.arxiv_2605_25088.spanningTreeSpectrum`,
  `Papers.arxiv_2605_25088.mem_spanningTreeSpectrum_iff`,
  `Papers.arxiv_2605_25088.mem_spanningTreeSpectrum_of_card_eq`,
  `Papers.arxiv_2605_25088.mem_spanningTreeSpectrum_iff_exists_fintype`,
  `Papers.arxiv_2605_25088.finite_spanningTreeSpectrum`,
  `Papers.arxiv_2605_25088.ncard_spanningTreeSpectrum_le_cayley_add_one`.
- **Kirchhoff's Matrix-Tree Theorem**:
  `Papers.arxiv_2605_25088.det_reducedLaplacian_one_int`,
  `Papers.arxiv_2605_25088.reducedLapMatrix`, `Papers.arxiv_2605_25088.reducedLapMatrix_def`,
  `Papers.arxiv_2605_25088.reducedLapMatrix_apply`,
  `Papers.arxiv_2605_25088.det_reducedLapMatrix_eq_sum_spanningTree`,
  `Papers.arxiv_2605_25088.det_reducedLapMatrix_one`,
  `Papers.arxiv_2605_25088.det_reducedLapMatrix_one_int`.
- **Divisor & factorization bounds**:
  `Papers.arxiv_2605_25088.card_divisors_le_rpow_of_le`,
  `Papers.arxiv_2605_25088.card_divisors_le_rpow_of_le_real`,
  `Papers.arxiv_2605_25088.sigma_zero_le_rpow_of_le`,
  `Papers.arxiv_2605_25088.sigma_zero_le_rpow_of_le_real`,
  `Papers.arxiv_2605_25088.finite_mul_eq`,
  `Papers.arxiv_2605_25088.ncard_mul_eq_le_card_divisors`.
- **Two-copy block determinant**:
  `Papers.arxiv_2605_25088.twoCopyBlockMatrix`, `Papers.arxiv_2605_25088.twoCopyBlockMatrix_def`,
  `Papers.arxiv_2605_25088.twoCopyReducedBlockMatrix`,
  `Papers.arxiv_2605_25088.twoCopyReducedBlockMatrix_def`,
  `Papers.arxiv_2605_25088.det_twoCopyBlockMatrix`,
  `Papers.arxiv_2605_25088.det_twoCopyBlockMatrix_fin_int`.
- **Witnesses**:
  `Papers.arxiv_2605_25088.spanningTreeCount_top_fin_three`,
  `Papers.arxiv_2605_25088.det_reducedLapMatrix_top_fin_three`,
  `Papers.arxiv_2605_25088.three_mem_spanningTreeSpectrum_three`,
  `Papers.arxiv_2605_25088.witness_twoCopyBlockMatrix_fin_one_int`,
  `Papers.arxiv_2605_25088.infinite_mul_eq_zero`.

## Source correspondence

- `main.tex`:
  - Section 1 (Introduction): `spanningTreeCount*`, `spanningTreeSpectrum*`,
    `ncard_spanningTreeSpectrum_le_cayley_add_one`.
  - Section 2 (Preliminaries):
    - Theorem 2.1 (Matrix-Tree Theorem): `det_reducedLaplacian_one_int`, `reducedLapMatrix*`,
      `det_reducedLapMatrix*`.
    - Lemma 2.2 (divisor bound): `card_divisors_le_rpow_of_le`, `card_divisors_le_rpow_of_le_real`,
      `sigma_zero_le_rpow_of_le`, `sigma_zero_le_rpow_of_le_real`.
    - Lemma 2.6 (two-copy block determinant): `twoCopyBlockMatrix*`, `det_twoCopyBlockMatrix`,
      `det_twoCopyBlockMatrix_fin_int` (generalized in `det_twoCopyBlockMatrix` to
      arbitrary finite index types and commutative rings without unused `1 ≤ s`, `1 ≤ t` binders).
  - Section 5 (Proof of Theorem 1.1): `ncard_mul_eq_le_card_divisors`.
-/

@[expose] public section

open scoped BigOperators Graph

namespace Papers.arxiv_2605_25088

/-! ### 1. Simple-Graph Spanning-Tree Counts and Spectrum -/

section SpanningTreeCount

/-- The number of spanning trees `τ(G)` of a simple graph `G`. -/
noncomputable def spanningTreeCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.SpanningTree

/-- Definitional expansion of `spanningTreeCount`. -/
theorem spanningTreeCount_def {V : Type*} (G : SimpleGraph V) :
    spanningTreeCount G = Nat.card G.SpanningTree := rfl

/-- Every finite connected simple graph has a positive number of spanning trees. -/
theorem spanningTreeCount_pos {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : 0 < spanningTreeCount G := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [spanningTreeCount_def]
  exact Nat.card_pos_iff.mpr ⟨hG.nonempty_spanningTree, inferInstance⟩

/-- Spanning-tree count is monotone with respect to subgraph inclusion on finite vertex types. -/
theorem spanningTreeCount_le_of_le {V : Type*} [Finite V] {G H : SimpleGraph V}
    (hGH : G ≤ H) : spanningTreeCount G ≤ spanningTreeCount H := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [spanningTreeCount_def, spanningTreeCount_def]
  refine Nat.card_le_card_of_injective
    (fun T ↦ ⟨T.toSimpleGraph, T.le.trans hGH, T.isTree⟩) ?_
  intro T₁ T₂ h
  exact SimpleGraph.SpanningTree.ext (congrArg (fun T : H.SpanningTree ↦ T.toSimpleGraph) h)

/-- Cayley upper bound: a simple graph on `n = Fintype.card V` vertices has at most
`n ^ (n - 2)` spanning trees. -/
theorem spanningTreeCount_le_cayley {V : Type*} [Fintype V] (G : SimpleGraph V) :
    spanningTreeCount G ≤ (Fintype.card V) ^ (Fintype.card V - 2) := by
  by_cases hV : Nonempty V
  · have hfinV : Finite (SimpleGraph V) :=
      Finite.of_injective SimpleGraph.edgeSet SimpleGraph.edgeSet_injective
    have hfinTree : Finite {T : SimpleGraph V // T.IsTree} := Subtype.finite
    rw [spanningTreeCount_def, ← Nat.card_eq_fintype_card (α := V),
      ← SimpleGraph.natCard_isTree V]
    refine Nat.card_le_card_of_injective (fun T ↦ ⟨T.toSimpleGraph, T.isTree⟩) ?_
    intro T₁ T₂ h
    exact SimpleGraph.SpanningTree.ext (congrArg Subtype.val h)
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    have hEmptyST : IsEmpty G.SpanningTree := ⟨fun T ↦ hEmpty.false T.nonempty.some⟩
    rw [spanningTreeCount_def, @Nat.card_of_isEmpty _ hEmptyST]
    exact Nat.zero_le _

/-- Isomorphic simple graphs have the same number of spanning trees. -/
theorem spanningTreeCount_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : spanningTreeCount G = spanningTreeCount H := by
  let eqv : G.SpanningTree ≃ H.SpanningTree :=
    { toFun := fun T ↦
        { toSimpleGraph := T.toSimpleGraph.comap e.symm
          le := fun w₁ w₂ hw ↦ e.symm.map_rel_iff.mp (T.le hw)
          isTree :=
            (SimpleGraph.Iso.isTree_iff (SimpleGraph.Iso.comap e.symm.toEquiv T.toSimpleGraph)).mpr
              T.isTree }
      invFun := fun T' ↦
        { toSimpleGraph := T'.toSimpleGraph.comap e
          le := fun v₁ v₂ hv ↦ e.map_rel_iff.mp (T'.le hv)
          isTree :=
            (SimpleGraph.Iso.isTree_iff (SimpleGraph.Iso.comap e.toEquiv T'.toSimpleGraph)).mpr
              T'.isTree }
      left_inv := fun T ↦ SimpleGraph.SpanningTree.ext <| by
        ext v₁ v₂
        simp
      right_inv := fun T' ↦ SimpleGraph.SpanningTree.ext <| by
        ext w₁ w₂
        simp }
  rw [spanningTreeCount_def, spanningTreeCount_def]
  exact Nat.card_congr eqv

/-- The spanning-tree spectrum `𝓣_n = {τ(G) : G is a simple graph on Fin n}`. -/
def spanningTreeSpectrum (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ G : SimpleGraph (Fin n), k = spanningTreeCount G}

/-- Membership characterization for `spanningTreeSpectrum`. -/
@[simp, grind =]
theorem mem_spanningTreeSpectrum_iff (n k : ℕ) :
    k ∈ spanningTreeSpectrum n ↔ ∃ G : SimpleGraph (Fin n), k = spanningTreeCount G :=
  Iff.rfl

/-- Any simple graph on a finite vertex type of cardinality `n` contributes its spanning-tree count
to `spanningTreeSpectrum n`. -/
theorem mem_spanningTreeSpectrum_of_card_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n : ℕ} (hn : Fintype.card V = n) : spanningTreeCount G ∈ spanningTreeSpectrum n :=
  ⟨G.overFin hn, spanningTreeCount_iso (G.overFinIso hn)⟩

/-- Characterization of `spanningTreeSpectrum n` over all `n`-vertex finite simple graphs in any
fixed universe `u`. -/
theorem mem_spanningTreeSpectrum_iff_exists_fintype.{u} (n k : ℕ) :
    k ∈ spanningTreeSpectrum n ↔
      ∃ (V : Type u) (_ : Fintype V) (G : SimpleGraph V),
        Fintype.card V = n ∧ k = spanningTreeCount G := by
  constructor
  · rintro ⟨G, rfl⟩
    refine ⟨ULift.{u} (Fin n), inferInstance, G.comap Equiv.ulift, ?_, ?_⟩
    · simp [Fintype.card_ulift]
    · exact spanningTreeCount_iso (SimpleGraph.Iso.comap Equiv.ulift G).symm
  · rintro ⟨V, hV, G, hcard, rfl⟩
    let _ : Fintype V := hV
    exact mem_spanningTreeSpectrum_of_card_eq hcard

private theorem spanningTreeSpectrum_subset_range (n : ℕ) :
    spanningTreeSpectrum n ⊆ (Finset.range (n ^ (n - 2) + 1) : Set ℕ) := by
  rintro k ⟨G, rfl⟩
  rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
  simpa using spanningTreeCount_le_cayley G

/-- The spanning-tree spectrum on `n` vertices is finite. -/
theorem finite_spanningTreeSpectrum (n : ℕ) : (spanningTreeSpectrum n).Finite :=
  (Finset.range (n ^ (n - 2) + 1)).finite_toSet.subset (spanningTreeSpectrum_subset_range n)

/-- Cayley upper bound on the spanning-tree spectrum: `|𝓣_n| ≤ n ^ (n - 2) + 1`. -/
theorem ncard_spanningTreeSpectrum_le_cayley_add_one (n : ℕ) :
    (spanningTreeSpectrum n).ncard ≤ n ^ (n - 2) + 1 := by
  have hle := Set.ncard_le_ncard (spanningTreeSpectrum_subset_range n)
    (Finset.range (n ^ (n - 2) + 1)).finite_toSet
  rw [Set.ncard_coe_finset, Finset.card_range] at hle
  exact hle

end SpanningTreeCount

/-! ### 2. Kirchhoff's Matrix-Tree Theorem (Multigraph and Simple-Graph Reduced Laplacians) -/

section MultigraphLaplacian

/-- Integer specialization of Kirchhoff's unweighted matrix-tree theorem for multigraphs. -/
theorem det_reducedLaplacian_one_int {α β : Type*} [DecidableEq α] (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (v₀ : V(G)) :
    (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) v₀).det = (G.spanningTreeCount : ℤ) :=
  G.det_reducedLaplacian_one (R := ℤ) v₀

end MultigraphLaplacian

section ReducedLapMatrix

/-- The reduced weighted Laplacian matrix `L_{G, v₀}(w)` obtained from
`SimpleGraph.weightedLapMatrix G w` by deleting the row and column indexed by `v₀`. -/
noncomputable def reducedLapMatrix {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
    (G : SimpleGraph V) (w : V → V → R) (v₀ : V) :
    Matrix {x : V // x ≠ v₀} {x : V // x ≠ v₀} R :=
  (SimpleGraph.weightedLapMatrix G w).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `reducedLapMatrix`. -/
theorem reducedLapMatrix_def {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
    (G : SimpleGraph V) (w : V → V → R) (v₀ : V) :
    reducedLapMatrix G w v₀ =
      (SimpleGraph.weightedLapMatrix G w).submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `reducedLapMatrix`. -/
@[simp, grind =]
theorem reducedLapMatrix_apply {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
    (G : SimpleGraph V) (w : V → V → R) (v₀ : V) (x y : {x : V // x ≠ v₀}) :
    reducedLapMatrix G w v₀ x y = SimpleGraph.weightedLapMatrix G w x.1 y.1 := rfl

private theorem det_reducedLapMatrix_eq_sum_spanningTree_of_linearOrder
    {V R : Type*} [Fintype V] [LinearOrder V] [CommRing R] (G : SimpleGraph V)
    {w : V → V → R} (hw : ∀ i j, w i j = w j i) (v₀ : V) :
    (reducedLapMatrix G w v₀).det =
      ∑ F : G.SpanningTree,
        ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, SimpleGraph.sym2Weight w e := by
  let φ : Fin (Fintype.card V - 1) ≃ {x : V // x ≠ v₀} :=
    Equiv.ofBijective
      (fun k ↦ ⟨SimpleGraph.eraseOrderEmb v₀ k, SimpleGraph.eraseOrderEmb_ne v₀ k⟩)
      ⟨fun _ _ h ↦ (SimpleGraph.eraseOrderEmb v₀).injective (Subtype.mk.inj h),
       fun ⟨x, hx⟩ ↦ by
         have hximg : x ∈ Finset.univ.image (SimpleGraph.eraseOrderEmb v₀) := by
           rw [SimpleGraph.image_eraseOrderEmb v₀]
           exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
         obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hximg
         exact ⟨k, Subtype.ext hk⟩⟩
  have hsub : (reducedLapMatrix G w v₀).submatrix φ φ =
      (SimpleGraph.weightedLapMatrix G w).submatrix
        (SimpleGraph.eraseOrderEmb v₀) (SimpleGraph.eraseOrderEmb v₀) := rfl
  have hminor := SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate
    (SimpleGraph.weightedLapMatrix G w) v₀ v₀
  have hsign : (-1 : R) ^ (SimpleGraph.ordRank v₀ + SimpleGraph.ordRank v₀) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  rw [← Matrix.det_submatrix_equiv_self φ (reducedLapMatrix G w v₀), hsub, hminor, hsign, one_mul]
  exact SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree G hw v₀ v₀

/-- **Kirchhoff's Weighted Matrix-Tree Theorem** for `reducedLapMatrix`: over any commutative ring
`R`, for symmetric edge weights `w` and any root `v₀`, the determinant of
`reducedLapMatrix G w v₀` equals the sum of edge-weight products over all spanning trees of `G`.
-/
theorem det_reducedLapMatrix_eq_sum_spanningTree {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (G : SimpleGraph V) {w : V → V → R} (hw : ∀ i j, w i j = w j i) (v₀ : V) :
    (reducedLapMatrix G w v₀).det =
      ∑ F : G.SpanningTree,
        ∏ e ∈ F.toSimpleGraph.edgeFinsetClassical, SimpleGraph.sym2Weight w e := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let lo : LinearOrder V := LinearOrder.lift' eV eV.injective
  convert @det_reducedLapMatrix_eq_sum_spanningTree_of_linearOrder V R _ lo _ G w hw v₀

/-- **Kirchhoff's Unweighted Matrix-Tree Theorem** for `reducedLapMatrix` over any commutative
ring `R`. -/
theorem det_reducedLapMatrix_one {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) (v₀ : V) :
    (reducedLapMatrix G (fun _ _ ↦ (1 : R)) v₀).det = (spanningTreeCount G : R) := by
  rw [det_reducedLapMatrix_eq_sum_spanningTree G (fun _ _ ↦ rfl) v₀]
  have hunit : ∀ e : Sym2 V, SimpleGraph.sym2Weight (fun _ _ ↦ (1 : R)) e = 1 := fun e ↦ by
    induction e using Sym2.ind with
    | _ i j => exact SimpleGraph.sym2Weight_mk_of_symm (fun _ _ ↦ rfl) i j
  simp [hunit, spanningTreeCount_def]

/-- Integer specialization of Kirchhoff's unweighted matrix-tree theorem for simple graphs. -/
theorem det_reducedLapMatrix_one_int {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v₀ : V) :
    (reducedLapMatrix G (fun _ _ ↦ (1 : ℤ)) v₀).det = (spanningTreeCount G : ℤ) :=
  det_reducedLapMatrix_one G (R := ℤ) v₀

end ReducedLapMatrix

/-! ### 3. Divisor-Function Bound and Product-Factorization Fiber Bound -/

section DivisorBounds

/-- Uniform divisor-count bound: for every `η > 0`, there exists `X₀ ≥ 1` such that
`M.divisors.card ≤ X ^ η` whenever `X₀ ≤ X` and `1 ≤ M ≤ X`. -/
theorem card_divisors_le_rpow_of_le {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ {X M : ℕ}, X₀ ≤ X → 1 ≤ M → M ≤ X →
      (M.divisors.card : ℝ) ≤ (X : ℝ) ^ η := by
  obtain ⟨C, -, hC⟩ := TauCeti.exists_pos_card_divisors_le_rpow (by positivity : 0 < η / 2)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop (by positivity : 0 < η / 2)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop C))
  refine ⟨max 1 N, le_max_left 1 N, fun {X M} hX hM1 hMX ↦ ?_⟩
  have hNX : N ≤ X := (le_max_right 1 N).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.zero_lt_one) ((le_max_left 1 N).trans hX)
  have hMpow : (M : ℝ) ^ (η / 2) ≤ (X : ℝ) ^ (η / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg M) (by exact_mod_cast hMX) (by positivity)
  have hCX : C ≤ (X : ℝ) ^ (η / 2) := hN X hNX
  calc
    (M.divisors.card : ℝ) ≤ C * (M : ℝ) ^ (η / 2) := hC M
    _ ≤ (X : ℝ) ^ (η / 2) * (X : ℝ) ^ (η / 2) :=
      mul_le_mul hCX hMpow (by positivity) (by positivity)
    _ = (X : ℝ) ^ (η / 2 + η / 2) := (Real.rpow_add hXpos _ _).symm
    _ = (X : ℝ) ^ η := by ring_nf

/-- Arithmetic-function `σ₀(M)` form of the uniform divisor bound: for every `η > 0`, there
exists `X₀ ≥ 1` such that `σ₀(M) ≤ X ^ η` whenever `X₀ ≤ X` and `1 ≤ M ≤ X`. -/
theorem sigma_zero_le_rpow_of_le {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ {X M : ℕ}, X₀ ≤ X → 1 ≤ M → M ≤ X →
      ((ArithmeticFunction.sigma 0 M : ℕ) : ℝ) ≤ (X : ℝ) ^ η := by
  obtain ⟨X₀, hX₀, hbound⟩ := card_divisors_le_rpow_of_le hη
  refine ⟨X₀, hX₀, fun hX hM1 hMX ↦ ?_⟩
  rw [ArithmeticFunction.sigma_zero_apply]
  exact hbound hX hM1 hMX

/-- Real-parameterized uniform divisor-count bound: for every `η > 0`, there exists `X₀ : ℕ` with
`1 ≤ X₀` such that for every real `X ≥ X₀` and integer `1 ≤ M` with `(M : ℝ) ≤ X`,
`(M.divisors.card : ℝ) ≤ X ^ η`. -/
theorem card_divisors_le_rpow_of_le_real {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ {X : ℝ} {M : ℕ}, (X₀ : ℝ) ≤ X → 1 ≤ M → (M : ℝ) ≤ X →
      (M.divisors.card : ℝ) ≤ X ^ η := by
  obtain ⟨X₀, hX₀, hbound⟩ := card_divisors_le_rpow_of_le hη
  refine ⟨X₀, hX₀, fun {X M} hX hM1 hMX ↦ ?_⟩
  have hXnonneg : 0 ≤ X := (Nat.cast_nonneg X₀).trans hX
  have hX₀_floor : X₀ ≤ ⌊X⌋₊ := (Nat.le_floor_iff hXnonneg).mpr hX
  have hM_floor : M ≤ ⌊X⌋₊ := (Nat.le_floor_iff hXnonneg).mpr hMX
  calc
    (M.divisors.card : ℝ) ≤ ((⌊X⌋₊ : ℕ) : ℝ) ^ η := hbound hX₀_floor hM1 hM_floor
    _ ≤ X ^ η := Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hXnonneg) hη.le

/-- Real-parameterized `σ₀(M)` form of the uniform divisor bound: for every `η > 0`, there exists
`X₀ : ℕ` with `1 ≤ X₀` such that `σ₀(M) ≤ X ^ η` whenever `(X₀ : ℝ) ≤ X`, `1 ≤ M`, and
`(M : ℝ) ≤ X`. -/
theorem sigma_zero_le_rpow_of_le_real {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, 1 ≤ X₀ ∧ ∀ {X : ℝ} {M : ℕ}, (X₀ : ℝ) ≤ X → 1 ≤ M → (M : ℝ) ≤ X →
      ((ArithmeticFunction.sigma 0 M : ℕ) : ℝ) ≤ X ^ η := by
  obtain ⟨X₀, hX₀, hbound⟩ := card_divisors_le_rpow_of_le_real hη
  refine ⟨X₀, hX₀, fun hX hM1 hMX ↦ ?_⟩
  rw [ArithmeticFunction.sigma_zero_apply]
  exact hbound hX hM1 hMX

private theorem mapsTo_fst_mul_eq_divisors {D : ℕ} (hD : 1 ≤ D) :
    Set.MapsTo Prod.fst {p : ℕ × ℕ | p.1 * p.2 = D} (D.divisors : Set ℕ) := by
  intro p hp
  rw [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨⟨p.2, hp.symm⟩, by omega⟩

private theorem injOn_fst_mul_eq {D : ℕ} (hD : 1 ≤ D) :
    Set.InjOn Prod.fst {p : ℕ × ℕ | p.1 * p.2 = D} := by
  intro p hp q hq hfst
  change p.1 * p.2 = D at hp
  change q.1 * q.2 = D at hq
  have hp1_pos : 0 < p.1 := by
    by_contra hp0
    have h0 : p.1 = 0 := by omega
    rw [h0, zero_mul] at hp
    omega
  have hmul : p.1 * p.2 = p.1 * q.2 := by
    calc
      p.1 * p.2 = D := hp
      _ = q.1 * q.2 := hq.symm
      _ = p.1 * q.2 := by rw [hfst]
  exact Prod.ext hfst (Nat.mul_left_cancel hp1_pos hmul)

/-- For `D ≥ 1`, the set of ordered factor pairs `(a, b)` with `a * b = D` is finite. -/
theorem finite_mul_eq {D : ℕ} (hD : 1 ≤ D) :
    {p : ℕ × ℕ | p.1 * p.2 = D}.Finite :=
  Set.Finite.of_finite_image
    (D.divisors.finite_toSet.subset (Set.image_subset_iff.mpr (mapsTo_fst_mul_eq_divisors hD)))
    (injOn_fst_mul_eq hD)

/-- For `D ≥ 1`, the number of ordered factor pairs `(a, b)` with `a * b = D` is at most
`D.divisors.card`. -/
theorem ncard_mul_eq_le_card_divisors {D : ℕ} (hD : 1 ≤ D) :
    {p : ℕ × ℕ | p.1 * p.2 = D}.ncard ≤ D.divisors.card := by
  have hle := Set.ncard_le_ncard_of_injOn Prod.fst
    (mapsTo_fst_mul_eq_divisors hD) (injOn_fst_mul_eq hD) D.divisors.finite_toSet
  simpa [Set.ncard_coe_finset] using hle

end DivisorBounds

/-! ### 4. Two-Copy Block Determinant Identity -/

section TwoCopy

/-- The twin-copy block matrix
`[[A, 0, E], [0, A, E], [G, G, H]]` on `((α ⊕ α) ⊕ β)`. -/
def twoCopyBlockMatrix {α β R : Type*} [Zero R] (A : Matrix α α R) (E : Matrix α β R)
    (G : Matrix β α R) (H : Matrix β β R) : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) R :=
  Matrix.fromBlocks (Matrix.fromBlocks A 0 0 A) (Matrix.of (Sum.elim E E))
    (Matrix.of (fun b ↦ Sum.elim (G b) (G b))) H

/-- Definitional expansion of `twoCopyBlockMatrix`. -/
theorem twoCopyBlockMatrix_def {α β R : Type*} [Zero R] (A : Matrix α α R) (E : Matrix α β R)
    (G : Matrix β α R) (H : Matrix β β R) :
    twoCopyBlockMatrix A E G H =
      Matrix.fromBlocks (Matrix.fromBlocks A 0 0 A) (Matrix.of (Sum.elim E E))
        (Matrix.of (fun b ↦ Sum.elim (G b) (G b))) H := rfl

@[simp]
theorem twoCopyBlockMatrix_apply_inl_inl_inl_inl {α β R : Type*} [Zero R]
    (A : Matrix α α R) (E : Matrix α β R) (G : Matrix β α R) (H : Matrix β β R) (i j : α) :
    twoCopyBlockMatrix A E G H (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) = A i j := rfl

@[simp]
theorem twoCopyBlockMatrix_apply_inl_inl_inl_inr {α β R : Type*} [Zero R]
    (A : Matrix α α R) (E : Matrix α β R) (G : Matrix β α R) (H : Matrix β β R) (i j : α) :
    twoCopyBlockMatrix A E G H (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) = 0 := rfl

@[simp]
theorem twoCopyBlockMatrix_apply_inl_inl_inr {α β R : Type*} [Zero R]
    (A : Matrix α α R) (E : Matrix α β R) (G : Matrix β α R) (H : Matrix β β R) (i : α) (b : β) :
    twoCopyBlockMatrix A E G H (Sum.inl (Sum.inl i)) (Sum.inr b) = E i b := rfl

@[simp]
theorem twoCopyBlockMatrix_apply_inl_inr_inl_inl {α β R : Type*} [Zero R]
    (A : Matrix α α R) (E : Matrix α β R) (G : Matrix β α R) (H : Matrix β β R) (i j : α) :
    twoCopyBlockMatrix A E G H (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inl j)) = 0 := rfl

@[simp]
theorem twoCopyBlockMatrix_apply_inl_inr_inl_inr {α β R : Type*} [Zero R]
    (A : Matrix α α R) (E : Matrix α β R) (G : Matrix β α R) (H : Matrix β β R) (i j : α) :
    twoCopyBlockMatrix A E G H (Sum.inl (Sum.inr i)) (Sum.inl (Sum.inr j)) = A i j := rfl

@[simp]
theorem twoCopyBlockMatrix_apply_inl_inr_inr {α β R : Type*} [Zero R]
    (A : Matrix α α R) (E : Matrix α β R) (G : Matrix β α R) (H : Matrix β β R) (i : α) (b : β) :
    twoCopyBlockMatrix A E G H (Sum.inl (Sum.inr i)) (Sum.inr b) = E i b := rfl

@[simp]
theorem twoCopyBlockMatrix_apply_inr_inl_inl {α β R : Type*} [Zero R]
    (A : Matrix α α R) (E : Matrix α β R) (G : Matrix β α R) (H : Matrix β β R) (b : β) (j : α) :
    twoCopyBlockMatrix A E G H (Sum.inr b) (Sum.inl (Sum.inl j)) = G b j := rfl

@[simp]
theorem twoCopyBlockMatrix_apply_inr_inl_inr {α β R : Type*} [Zero R]
    (A : Matrix α α R) (E : Matrix α β R) (G : Matrix β α R) (H : Matrix β β R) (b : β) (j : α) :
    twoCopyBlockMatrix A E G H (Sum.inr b) (Sum.inl (Sum.inr j)) = G b j := rfl

@[simp]
theorem twoCopyBlockMatrix_apply_inr_inr {α β R : Type*} [Zero R]
    (A : Matrix α α R) (E : Matrix α β R) (G : Matrix β α R) (H : Matrix β β R) (b b' : β) :
    twoCopyBlockMatrix A E G H (Sum.inr b) (Sum.inr b') = H b b' := rfl

/-- The reduced `2 × 2` block matrix `Matrix.fromBlocks A E G H` on `α ⊕ β`. -/
def twoCopyReducedBlockMatrix {α β R : Type*} (A : Matrix α α R) (E : Matrix α β R)
    (G : Matrix β α R) (H : Matrix β β R) : Matrix (α ⊕ β) (α ⊕ β) R :=
  Matrix.fromBlocks A E G H

/-- Definitional expansion of `twoCopyReducedBlockMatrix`. -/
theorem twoCopyReducedBlockMatrix_def {α β R : Type*} (A : Matrix α α R) (E : Matrix α β R)
    (G : Matrix β α R) (H : Matrix β β R) :
    twoCopyReducedBlockMatrix A E G H = Matrix.fromBlocks A E G H := rfl

/-- **Two-copy block-determinant identity**: over any commutative ring `R` and any finite index
types `α` and `β`,
`det [[A, 0, E], [0, A, E], [G, G, H]] = det A * det [[A, E], [2 • G, H]]`. -/
theorem det_twoCopyBlockMatrix {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    (A : Matrix α α R) (E : Matrix α β R) (G : Matrix β α R) (H : Matrix β β R) :
    (twoCopyBlockMatrix A E G H).det =
      A.det * (Matrix.fromBlocks A E ((2 : R) • G) H).det := by
  let L₁ : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) R :=
    Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix α α R) (-1) 0 1) 0 0 1
  let R₁ : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) R :=
    Matrix.fromBlocks (Matrix.fromBlocks (1 : Matrix α α R) 1 0 1) 0 0 1
  let N : Matrix (α ⊕ (α ⊕ β)) (α ⊕ (α ⊕ β)) R :=
    Matrix.fromBlocks A 0 (Matrix.of (Sum.elim (0 : Matrix α α R) G))
      (Matrix.fromBlocks A E ((2 : R) • G) H)
  have hL₁_det : L₁.det = 1 := by
    simp [L₁, Matrix.det_fromBlocks_zero₂₁]
  have hR₁_det : R₁.det = 1 := by
    simp [R₁, Matrix.det_fromBlocks_zero₂₁]
  have hprod : L₁ * twoCopyBlockMatrix A E G H * R₁ =
      N.submatrix (Equiv.sumAssoc α α β) (Equiv.sumAssoc α α β) := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
      simp [L₁, R₁, N, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        Matrix.of_apply, two_smul] <;> rfl
  calc
    (twoCopyBlockMatrix A E G H).det
        = L₁.det * (twoCopyBlockMatrix A E G H).det * R₁.det := by
          rw [hL₁_det, hR₁_det, one_mul, mul_one]
    _ = (L₁ * twoCopyBlockMatrix A E G H * R₁).det := by
          rw [Matrix.det_mul, Matrix.det_mul]
    _ = (N.submatrix (Equiv.sumAssoc α α β) (Equiv.sumAssoc α α β)).det := by
          rw [hprod]
    _ = N.det := Matrix.det_submatrix_equiv_self (Equiv.sumAssoc α α β) N
    _ = A.det * (Matrix.fromBlocks A E ((2 : R) • G) H).det := by
          simp [N, Matrix.det_fromBlocks_zero₁₂]

/-- Integer matrix specialization of the two-copy block-determinant identity on `Fin s` and
`Fin t`. -/
theorem det_twoCopyBlockMatrix_fin_int {s t : ℕ}
    (A : Matrix (Fin s) (Fin s) ℤ) (E : Matrix (Fin s) (Fin t) ℤ)
    (G : Matrix (Fin t) (Fin s) ℤ) (H : Matrix (Fin t) (Fin t) ℤ) :
    (twoCopyBlockMatrix A E G H).det =
      A.det * (Matrix.fromBlocks A E ((2 : ℤ) • G) H).det :=
  det_twoCopyBlockMatrix A E G H

end TwoCopy

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete Matrix-Tree witness on `K₃ = (⊤ : SimpleGraph (Fin 3))`: the reduced Laplacian at
vertex `0` has determinant `3`. -/
theorem det_reducedLapMatrix_top_fin_three :
    (reducedLapMatrix (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ (1 : ℤ)) 0).det = 3 := by
  let φ : Fin 2 ≃ {x : Fin 3 // x ≠ 0} :=
    { toFun := fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x ↦ x.1.pred x.2
      left_inv := fun i ↦ Fin.pred_succ i
      right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2) }
  have hsub :
      (reducedLapMatrix (⊤ : SimpleGraph (Fin 3)) (fun _ _ ↦ (1 : ℤ)) 0).submatrix φ φ =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℤ) else -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [φ, reducedLapMatrix_apply, SimpleGraph.weightedLapMatrix_def,
        Fin.sum_univ_three]
  rw [← Matrix.det_submatrix_equiv_self φ, hsub, Matrix.det_fin_two]
  norm_num

/-- Concrete spanning-tree count witness on `K₃`:
`spanningTreeCount (⊤ : SimpleGraph (Fin 3)) = 3`. -/
theorem spanningTreeCount_top_fin_three :
    spanningTreeCount (⊤ : SimpleGraph (Fin 3)) = 3 := by
  have hdet := det_reducedLapMatrix_one_int (⊤ : SimpleGraph (Fin 3)) 0
  rw [det_reducedLapMatrix_top_fin_three] at hdet
  exact_mod_cast hdet.symm

/-- Non-vacuity witness for `spanningTreeSpectrum`: `3 ∈ spanningTreeSpectrum 3`. -/
theorem three_mem_spanningTreeSpectrum_three :
    3 ∈ spanningTreeSpectrum 3 :=
  ⟨⊤, spanningTreeCount_top_fin_three.symm⟩

/-- Non-vacuity witness for `twoCopyBlockMatrix` over `Fin 1`, `Fin 1`, `ℤ` with
nontrivial off-diagonal coupling blocks `E ≠ 0` and `G ≠ 0`. -/
theorem witness_twoCopyBlockMatrix_fin_one_int :
    let A : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 3
    let E : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1
    let G : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 2
    let H : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 5
    E ≠ 0 ∧ G ≠ 0 ∧ (twoCopyBlockMatrix A E G H).det = 33 := by
  intro A E G H
  have hE : E ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [E] at h0
  have hG : G ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 0
    simp [G] at h0
  let M₂ : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℤ := Matrix.of fun i j : Fin (1 + 1) ↦
    if i = 0 then (if j = 0 then 3 else 1) else (if j = 0 then 4 else 5)
  have hsub : M₂.submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A E ((2 : ℤ) • G) H := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> decide
  have hred : (Matrix.fromBlocks A E ((2 : ℤ) • G) H).det = 11 := by
    rw [← hsub, Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 1) (n := 1)) M₂,
      Matrix.det_fin_two]
    simp [M₂]
  have hA : A.det = 3 := by
    rw [Matrix.det_fin_one]
    rfl
  refine ⟨hE, hG, ?_⟩
  rw [det_twoCopyBlockMatrix, hA, hred]
  norm_num

/-- Sharpness witness for `ncard_mul_eq_le_card_divisors`: when `D = 0`, the factor-pair set
`{p : ℕ × ℕ | p.1 * p.2 = 0}` is infinite. -/
theorem infinite_mul_eq_zero : ¬ {p : ℕ × ℕ | p.1 * p.2 = 0}.Finite :=
  Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (0, n))
    (fun _ _ h ↦ (Prod.mk.inj h).2) (fun n ↦ by simp)

end Witnesses

end Papers.arxiv_2605_25088
