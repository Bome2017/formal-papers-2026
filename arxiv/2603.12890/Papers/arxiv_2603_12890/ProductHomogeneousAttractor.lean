module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alamgir Hossain, "Study of attractors and
   fractal functions on the product spaces and Dimensional aspects", arXiv:2603.12890,
   https://arxiv.org/abs/2603.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Dynamics.IteratedFunctionSystem.SelfSimilarDimension
public import PaperLib.MeasureTheory.Geometric.ProductDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Homogeneous Attractors on Product Spaces and Dimension Bounds

Formalization of Section 3 of Alamgir Hossain, *Study of attractors and fractal
functions on the product spaces and Dimensional aspects*, `arXiv:2603.12890v1`.

## Main declarations

- `ProdNonemptyCompacts`, `prodHausdorffDist_eq`, `prodNonemptyCompactsToCompacts`,
  `injective_prodNonemptyCompactsToCompacts`, `prodHausdorffDist_equiv`: product Hausdorff space
  $\mathscr{H} = \prod_{k=1}^m \mathscr{H}(X_k)$ with the $\ell^2$ product Hausdorff metric
  $H_0$, canonical embedding into $\mathscr{H}(X)$, and metric equivalence
  $m^{-1/2} H_0(A, B) \le H'(A, B) \le H_0(A, B)$.
- `prodIFSMap`, `continuous_prodIFSMap`, `lipschitzWith_prodIFSMap`,
  `isHyperbolicIFSWith_prodIFSMap`, `isHyperbolicIFSWith_prodIFSMap_of_branch`, `example_expifs`:
  coordinatewise product IFS maps $T_{i_1 \dots i_m}$, Lipschitz and hyperbolicity bounds, and
  concrete $[0, 1]^2$ contraction example.
- `union_prod_union_eq`, `iUnion_pi_eq_pi_iUnion`, `prodHutchinsonOp`,
  `prodNonemptyCompactsToCompacts_prodHutchinsonOp`, `contractingWith_prodHutchinsonOp`,
  `prodAttractor_eq_pi_attractors`, `isFixedPt_prodHutchinsonOp_iff`, `affineExamW`,
  `not_isContractingSimilarity_affineExam_zero`: distributive union-product identities, product
  Hutchinson operator $T_0$, contractivity on $(\mathscr{H}, H_0)$, Cartesian product factorization
  of the homogeneous product attractor, and self-affine non-similarity witness.
- `satisfiesOSC_prodIFSMap`, `satisfiesOSC_prodIFSMap_pi_iff`,
  `not_satisfiesOSC_coord_of_satisfiesOSC_prodIFSMap`: Open Set Condition preservation under
  products, product-open-set equivalence, and counterexample to the unrestricted converse.
- `dimH_and_boxDim_prodSelfSimilarAttractor`, `dimH_and_boxDim_attractor_prodIFSMap`,
  `cantor_prod_cantor_dim`: Hausdorff, lower box-counting, and upper box-counting dimensions of
  self-similar homogeneous product attractors and the Cartesian square of the middle-third Cantor
  set.

## Source correspondence

- Section 3:
  - Equations `\eqref{p of h}` & `\eqref{phm}`: `ProdNonemptyCompacts`, `prodHausdorffDist_eq`,
    `prodNonemptyCompactsToCompacts`
  - Theorem `\label{evt}`: `prodHausdorffDist_equiv`
  - Equations `\eqref{pifs}` & `\eqref{pho}`: `prodIFSMap`, `lipschitzWith_prodIFSMap`,
    `isHyperbolicIFSWith_prodIFSMap`, `isHyperbolicIFSWith_prodIFSMap_of_branch`
  - Example `\label{expifs}`: `expifsF`, `expifsG`, `expifsW`, `example_expifs`
  - Lemma 3.2 & Lemma `\label{pl}`: `union_prod_union_eq`, `iUnion_pi_eq_pi_iUnion`
  - Theorem `\label{rbho}`: `prodHutchinsonOp`, `prodNonemptyCompactsToCompacts_prodHutchinsonOp`
  - Theorem `\label{conofpho}`: `contractingWith_prodHutchinsonOp`
  - Theorem `\label{rbtaoifs}` & Corollary `\label{corat}`: `prodAttractor_eq_pi_attractors`,
    `isFixedPt_prodHutchinsonOp_iff`, `prodNonemptyCompactsToCompacts_eq_attractor_iff`
  - Example `\label{affine exam}` & Remark: `affineExamF`, `affineExamG`, `affineExamW`,
    `attractor_affineExamF_eq_Icc`, `not_isContractingSimilarity_affineExam_zero`
  - Theorem `\label{osc}`: `satisfiesOSC_prodIFSMap`, `satisfiesOSC_prodIFSMap_pi_iff`,
    `exists_nonProduct_osc_openSet_prodIFSMap`
  - Theorem 3.7: `dimH_and_boxDim_prodSelfSimilarAttractor`,
    `dimH_and_boxDim_attractor_prodIFSMap`
  - Example `\label{fig2}`: `cantorProdCantorW`, `cantor_prod_cantor_dim`

## Formalization Notes

- **Theorem `osc` (Section 3, lines 405–426)**: In `arXiv:2603.12890v1`, Theorem `osc` states an
  equivalence between the Open Set Condition (OSC) on all coordinate IFSs and OSC on the product
  IFS. The forward implication (`satisfiesOSC_prodIFSMap`) holds via $V = \prod_{k=1}^m V_k$.
  However, in the proof of the converse (lines 420–425), an arbitrary open witness
  $U \subseteq \prod_{k=1}^m X_k$ for the product IFS need not be a Cartesian product set, so
  $T_0(U) \subseteq U$ does not imply $\prod_{k=1}^m W_k(\pi_k(U)) \subseteq U$ and disjointness
  of $T_{l_1 \dots i_k \dots l_m}(U)$ and $T_{l_1 \dots j_k \dots l_m}(U)$ does not force
  $w_{k i_k}(\pi_k(U)) \cap w_{k j_k}(\pi_k(U)) = \emptyset$. Indeed,
  `exists_nonProduct_osc_openSet_prodIFSMap` constructs a two-factor Cantor product IFS
  `tiltedOscProdW` on $\mathbb{R} \times \mathbb{R}$ that satisfies OSC on the tilted open
  parallelogram $U = \{(x, y) : 0 < x < 1 \;\wedge\; 0 < y + \frac{1}{4} x < \frac{5}{4}\}$,
  whereas $U$ is not a Cartesian product $\prod_{k=1}^2 V_k$ (witnessed by $(1/10, 6/5) \in U$ and
  $(9/10, 1/10) \in U$ with $(9/10, 6/5) \notin U$). The equivalence holds when $U$ is
  restricted to product open sets (`satisfiesOSC_prodIFSMap_pi_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2603_12890

open Set Filter TopologicalSpace Metric
open scoped ENNReal NNReal Topology

/-! ### Section 3.1: Product Hausdorff Space and Product Hausdorff Metric -/

section ProductHausdorffSpace

private lemma piLp_dist_sq_eq {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    (u v : PiLp 2 X) :
    dist u v ^ 2 = ∑ k : Fin m, dist (u.ofLp k) (v.ofLp k) ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [PiLp.dist_eq_sum hp]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)]

/-- The product Hausdorff space $\mathscr{H} = \prod_{k=1}^m \mathscr{H}(X_k)$ endowed with the
Euclidean $\ell^2$ product Hausdorff metric
$H_0(A, B) = \bigl(\sum_{k=1}^m H_k(A_k, B_k)^2\bigr)^{1/2}$. -/
abbrev ProdNonemptyCompacts {m : ℕ} (X : Fin m → Type*) [∀ k, TopologicalSpace (X k)] :=
  PiLp 2 (fun k : Fin m ↦ TopologicalSpace.NonemptyCompacts (X k))

/-- Explicit $\ell^2$ formula for the product Hausdorff metric $H_0(A, B)$ on
`ProdNonemptyCompacts X`. -/
theorem prodHausdorffDist_eq {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    (A B : ProdNonemptyCompacts X) :
    dist A B = (∑ k : Fin m, dist (A.ofLp k) (B.ofLp k) ^ 2) ^ ((1 : ℝ) / 2) := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [PiLp.dist_eq_sum hp]
  simp

/-- Squared product Hausdorff distance $H_0(A, B)^2 = \sum_{k=1}^m H_k(A_k, B_k)^2$. -/
theorem prodHausdorffDist_sq_eq {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    (A B : ProdNonemptyCompacts X) :
    dist A B ^ 2 = ∑ k : Fin m, dist (A.ofLp k) (B.ofLp k) ^ 2 :=
  piLp_dist_sq_eq A B

/-- Canonical embedding of $\mathscr{H} = \prod_{k=1}^m \mathscr{H}(X_k)$ into
$\mathscr{H}(\mathrm{PiLp}\;2\;X)$, sending $(A_1, \dots, A_m)$ to the compact Cartesian
product $\prod_{k=1}^m A_k$. -/
def prodNonemptyCompactsToCompacts {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    (A : ProdNonemptyCompacts X) : TopologicalSpace.NonemptyCompacts (PiLp 2 X) where
  carrier := (WithLp.equiv 2 (∀ k, X k)).symm '' Set.univ.pi (fun k ↦ (A.ofLp k : Set (X k)))
  isCompact' :=
    (isCompact_univ_pi fun k ↦ (A.ofLp k).isCompact).image (PiLp.homeomorph 2 X).symm.continuous
  nonempty' :=
    (Set.univ_pi_nonempty_iff.mpr fun k ↦ (A.ofLp k).nonempty).image _

/-- Definitional equality for `prodNonemptyCompactsToCompacts`. -/
lemma prodNonemptyCompactsToCompacts_def {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    (A : ProdNonemptyCompacts X) :
    prodNonemptyCompactsToCompacts A =
      ⟨⟨(WithLp.equiv 2 (∀ k, X k)).symm '' Set.univ.pi (fun k ↦ (A.ofLp k : Set (X k))),
          (isCompact_univ_pi fun k ↦ (A.ofLp k).isCompact).image
            (PiLp.homeomorph 2 X).symm.continuous⟩,
        (Set.univ_pi_nonempty_iff.mpr fun k ↦ (A.ofLp k).nonempty).image _⟩ :=
  rfl

/-- Coercion of `prodNonemptyCompactsToCompacts A` to `Set (PiLp 2 X)`. -/
@[simp, norm_cast, grind =]
lemma coe_prodNonemptyCompactsToCompacts {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    (A : ProdNonemptyCompacts X) :
    (prodNonemptyCompactsToCompacts A : Set (PiLp 2 X)) =
      (WithLp.equiv 2 (∀ k, X k)).symm '' Set.univ.pi (fun k ↦ (A.ofLp k : Set (X k))) :=
  rfl

/-- Membership characterization for `prodNonemptyCompactsToCompacts A`. -/
@[simp, grind =]
lemma mem_prodNonemptyCompactsToCompacts {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    {A : ProdNonemptyCompacts X} {u : PiLp 2 X} :
    u ∈ prodNonemptyCompactsToCompacts A ↔ ∀ k : Fin m, u.ofLp k ∈ A.ofLp k := by
  change u ∈ (prodNonemptyCompactsToCompacts A : Set (PiLp 2 X)) ↔ _
  rw [coe_prodNonemptyCompactsToCompacts, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩ k
    exact hx k (Set.mem_univ k)
  · intro hu
    exact ⟨u.ofLp, fun k _ ↦ hu k, rfl⟩

/-- Injectivity of the canonical embedding $\mathscr{H} \hookrightarrow \mathscr{H}(X)$. -/
theorem injective_prodNonemptyCompactsToCompacts {m : ℕ} {X : Fin m → Type*}
    [∀ k, TopologicalSpace (X k)] :
    Function.Injective (prodNonemptyCompactsToCompacts (X := X)) := by
  intro A B hAB
  ext k x
  have hmem : ∀ C : ProdNonemptyCompacts X,
      (WithLp.toLp 2 fun j : Fin m ↦
        if h : j = k then h ▸ x else (C.ofLp j).nonempty.some) ∈
        prodNonemptyCompactsToCompacts C ↔ x ∈ C.ofLp k := by
    intro C
    rw [mem_prodNonemptyCompactsToCompacts]
    constructor
    · intro h
      simpa using h k
    · intro hx j
      dsimp only
      split_ifs with h
      · subst h; exact hx
      · exact (C.ofLp j).nonempty.some_mem
  have hAB_set : (prodNonemptyCompactsToCompacts A : Set (PiLp 2 X)) =
      (prodNonemptyCompactsToCompacts B : Set (PiLp 2 X)) :=
    congrArg SetLike.coe hAB
  constructor
  · intro hx
    have hu : (WithLp.toLp 2 fun j : Fin m ↦
        if h : j = k then h ▸ x else (A.ofLp j).nonempty.some) ∈
        prodNonemptyCompactsToCompacts A := (hmem A).mpr hx
    have huB : (WithLp.toLp 2 fun j : Fin m ↦
        if h : j = k then h ▸ x else (A.ofLp j).nonempty.some) ∈
        prodNonemptyCompactsToCompacts B := by
      change _ ∈ (prodNonemptyCompactsToCompacts B : Set (PiLp 2 X))
      rw [← hAB_set]
      exact hu
    simpa using (mem_prodNonemptyCompactsToCompacts.mp huB k)
  · intro hx
    have hu : (WithLp.toLp 2 fun j : Fin m ↦
        if h : j = k then h ▸ x else (B.ofLp j).nonempty.some) ∈
        prodNonemptyCompactsToCompacts B := (hmem B).mpr hx
    have huA : (WithLp.toLp 2 fun j : Fin m ↦
        if h : j = k then h ▸ x else (B.ofLp j).nonempty.some) ∈
        prodNonemptyCompactsToCompacts A := by
      change _ ∈ (prodNonemptyCompactsToCompacts A : Set (PiLp 2 X))
      rw [hAB_set]
      exact hu
    simpa using (mem_prodNonemptyCompactsToCompacts.mp huA k)

private lemma dist_coord_le_piLp {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    (u v : PiLp 2 X) (k : Fin m) :
    dist (u.ofLp k) (v.ofLp k) ≤ dist u v := by
  have hsq : dist (u.ofLp k) (v.ofLp k) ^ 2 ≤ dist u v ^ 2 := by
    rw [piLp_dist_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (u.ofLp j) (v.ofLp j)))
      (Finset.mem_univ k)
  nlinarith [dist_nonneg (x := u.ofLp k) (y := v.ofLp k), dist_nonneg (x := u) (y := v)]

/-- **Metric Equivalence on $\mathscr{H}$** (Theorem `\label{evt}`): the product Hausdorff metric
$H_0(A, B) = \mathrm{dist}\;A\;B$ and the restricted Hausdorff metric $H'(A, B)$ on
$\mathscr{H}(\mathrm{PiLp}\;2\;X)$ satisfy
$$m^{-1/2} H_0(A, B) \le H'(A, B) \le H_0(A, B)$$
for all $A, B \in \mathscr{H}$ (including $m = 0$, where $1 / \sqrt{0} = 0$). -/
theorem prodHausdorffDist_equiv {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    (A B : ProdNonemptyCompacts X) :
    (1 / Real.sqrt m) * dist A B ≤
        dist (prodNonemptyCompactsToCompacts A) (prodNonemptyCompactsToCompacts B) ∧
      dist (prodNonemptyCompactsToCompacts A) (prodNonemptyCompactsToCompacts B) ≤ dist A B := by
  let ιA := prodNonemptyCompactsToCompacts A
  let ιB := prodNonemptyCompactsToCompacts B
  constructor
  · have hcoord : ∀ k : Fin m, dist (A.ofLp k) (B.ofLp k) ≤ dist ιA ιB := by
      intro k
      rw [TopologicalSpace.NonemptyCompacts.dist_eq]
      refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
      · intro ak hak
        let a : ∀ j : Fin m, X j := fun j ↦
          if h : j = k then h ▸ ak else (A.ofLp j).nonempty.some
        have huA : WithLp.toLp 2 a ∈ prodNonemptyCompactsToCompacts A := by
          rw [mem_prodNonemptyCompactsToCompacts]
          intro j
          dsimp [a]
          split_ifs with h
          · subst h; exact hak
          · exact (A.ofLp j).nonempty.some_mem
        obtain ⟨v, hvB, hdist_uv⟩ :=
          ιB.isCompact.exists_infDist_eq_dist ιB.nonempty (WithLp.toLp 2 a)
        refine ⟨v.ofLp k, mem_prodNonemptyCompactsToCompacts.mp hvB k, ?_⟩
        have h1 : dist (a k) (v.ofLp k) ≤ dist (WithLp.toLp 2 a) v :=
          dist_coord_le_piLp (WithLp.toLp 2 a) v k
        have h1' : dist ak (v.ofLp k) ≤ dist (WithLp.toLp 2 a) v := by
          simpa [a] using h1
        exact h1'.trans (hdist_uv.symm.trans_le
          ((Metric.infDist_le_hausdorffDist_of_mem huA (edist_ne_top ιA ιB)).trans_eq
            (TopologicalSpace.NonemptyCompacts.dist_eq).symm))
      · intro bk hbk
        let b : ∀ j : Fin m, X j := fun j ↦
          if h : j = k then h ▸ bk else (B.ofLp j).nonempty.some
        have hvB : WithLp.toLp 2 b ∈ prodNonemptyCompactsToCompacts B := by
          rw [mem_prodNonemptyCompactsToCompacts]
          intro j
          dsimp [b]
          split_ifs with h
          · subst h; exact hbk
          · exact (B.ofLp j).nonempty.some_mem
        obtain ⟨u, huA, hdist_vu⟩ :=
          ιA.isCompact.exists_infDist_eq_dist ιA.nonempty (WithLp.toLp 2 b)
        refine ⟨u.ofLp k, mem_prodNonemptyCompactsToCompacts.mp huA k, ?_⟩
        have h1 : dist (b k) (u.ofLp k) ≤ dist (WithLp.toLp 2 b) u :=
          dist_coord_le_piLp (WithLp.toLp 2 b) u k
        have h1' : dist bk (u.ofLp k) ≤ dist (WithLp.toLp 2 b) u := by
          simpa [b] using h1
        have h2 : dist (WithLp.toLp 2 b) u ≤ dist ιA ιB := by
          rw [dist_comm ιA ιB, TopologicalSpace.NonemptyCompacts.dist_eq, ← hdist_vu]
          exact Metric.infDist_le_hausdorffDist_of_mem hvB (edist_ne_top ιB ιA)
        exact h1'.trans h2
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hsq_sum : dist A B ^ 2 ≤ (m : ℝ) * dist ιA ιB ^ 2 := by
        rw [prodHausdorffDist_sq_eq]
        calc ∑ k : Fin m, dist (A.ofLp k) (B.ofLp k) ^ 2
            ≤ ∑ _k : Fin m, dist ιA ιB ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ sq_le_sq.mpr
                (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact hcoord k)
          _ = (m : ℝ) * dist ιA ιB ^ 2 := by simp
      have hsqrt_le : dist A B ≤ Real.sqrt m * dist ιA ιB := by
        rw [← Real.sqrt_sq dist_nonneg,
          ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg),
          mul_pow, Real.sq_sqrt hm_pos.le]
        exact Real.sqrt_le_sqrt hsq_sum
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr hm_pos), mul_comm]
      exact hsqrt_le
  · rw [TopologicalSpace.NonemptyCompacts.dist_eq]
    refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
    · intro u huA
      have hu_coord := mem_prodNonemptyCompactsToCompacts.mp huA
      choose b hbB hdist_b using fun k : Fin m ↦
        (B.ofLp k).isCompact.exists_infDist_eq_dist (B.ofLp k).nonempty (u.ofLp k)
      refine ⟨WithLp.toLp 2 b, mem_prodNonemptyCompactsToCompacts.mpr hbB, ?_⟩
      have hcoord_le : ∀ k : Fin m, dist (u.ofLp k) (b k) ≤ dist (A.ofLp k) (B.ofLp k) := by
        intro k
        rw [← hdist_b k, TopologicalSpace.NonemptyCompacts.dist_eq]
        exact Metric.infDist_le_hausdorffDist_of_mem (hu_coord k)
          (edist_ne_top (A.ofLp k) (B.ofLp k))
      have hsq : dist u (WithLp.toLp 2 b) ^ 2 ≤ dist A B ^ 2 := by
        rw [prodHausdorffDist_sq_eq, piLp_dist_sq_eq]
        refine Finset.sum_le_sum fun k _ ↦ sq_le_sq.mpr ?_
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
        exact hcoord_le k
      nlinarith [dist_nonneg (x := u) (y := WithLp.toLp 2 b), dist_nonneg (x := A) (y := B)]
    · intro v hvB
      have hv_coord := mem_prodNonemptyCompactsToCompacts.mp hvB
      choose a haA hdist_a using fun k : Fin m ↦
        (A.ofLp k).isCompact.exists_infDist_eq_dist (A.ofLp k).nonempty (v.ofLp k)
      refine ⟨WithLp.toLp 2 a, mem_prodNonemptyCompactsToCompacts.mpr haA, ?_⟩
      have hcoord_le : ∀ k : Fin m, dist (v.ofLp k) (a k) ≤ dist (A.ofLp k) (B.ofLp k) := by
        intro k
        rw [← hdist_a k, TopologicalSpace.NonemptyCompacts.dist_eq, Metric.hausdorffDist_comm]
        exact Metric.infDist_le_hausdorffDist_of_mem (hv_coord k)
          (edist_ne_top (B.ofLp k) (A.ofLp k))
      have hsq : dist v (WithLp.toLp 2 a) ^ 2 ≤ dist A B ^ 2 := by
        rw [prodHausdorffDist_sq_eq, piLp_dist_sq_eq]
        refine Finset.sum_le_sum fun k _ ↦ sq_le_sq.mpr ?_
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
        exact hcoord_le k
      nlinarith [dist_nonneg (x := v) (y := WithLp.toLp 2 a), dist_nonneg (x := A) (y := B)]

end ProductHausdorffSpace

/-! ### Section 3.2: Product IFS Maps and Contractivity -/

section ProductIFSMaps

/-- Coordinatewise product IFS map $T_{i_1 \dots i_m}(x_1, \dots, x_m) =
(w_{1, i_1}(x_1), \dots, w_{m, i_m}(x_m))$ on `PiLp 2 X`. -/
def prodIFSMap {m : ℕ} {X : Fin m → Type*} {N : Fin m → ℕ}
    (w : ∀ k : Fin m, Fin (N k) → X k → X k)
    (idx : ∀ k : Fin m, Fin (N k)) (u : PiLp 2 X) : PiLp 2 X :=
  WithLp.toLp 2 fun k ↦ w k (idx k) (u.ofLp k)

/-- Definitional equality for `prodIFSMap`. -/
lemma prodIFSMap_def {m : ℕ} {X : Fin m → Type*} {N : Fin m → ℕ}
    (w : ∀ k : Fin m, Fin (N k) → X k → X k) :
    prodIFSMap w = fun idx u ↦ WithLp.toLp 2 fun k ↦ w k (idx k) (u.ofLp k) :=
  rfl

/-- Evaluation of `prodIFSMap` on `PiLp 2 X`. -/
@[simp, grind =]
lemma prodIFSMap_apply {m : ℕ} {X : Fin m → Type*} {N : Fin m → ℕ}
    (w : ∀ k : Fin m, Fin (N k) → X k → X k)
    (idx : ∀ k : Fin m, Fin (N k)) (u : PiLp 2 X) :
    prodIFSMap w idx u = WithLp.toLp 2 fun k ↦ w k (idx k) (u.ofLp k) :=
  rfl

/-- Coordinate projection of `prodIFSMap`. -/
@[simp, grind =]
lemma prodIFSMap_ofLp {m : ℕ} {X : Fin m → Type*} {N : Fin m → ℕ}
    (w : ∀ k : Fin m, Fin (N k) → X k → X k)
    (idx : ∀ k : Fin m, Fin (N k)) (u : PiLp 2 X) (k : Fin m) :
    (prodIFSMap w idx u).ofLp k = w k (idx k) (u.ofLp k) :=
  rfl

/-- Continuity of each branch of `prodIFSMap` when every coordinate map $w_{k, i_k}$ is
continuous. -/
theorem continuous_prodIFSMap {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    {N : Fin m → ℕ} {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hw : ∀ k : Fin m, ∀ i : Fin (N k), Continuous (w k i))
    (idx : ∀ k : Fin m, Fin (N k)) :
    Continuous (prodIFSMap w idx) :=
  (PiLp.homeomorph 2 X).symm.continuous.comp
    (continuous_pi fun k ↦ (hw k (idx k)).comp
      ((continuous_apply k).comp (PiLp.homeomorph 2 X).continuous))

/-- Each multi-indexed map $T_{i_1 \dots i_m}$ is Lipschitz with factor
$\max_{1 \le k \le m} c_{k, i_k}$. -/
theorem lipschitzWith_prodIFSMap {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    {N : Fin m → ℕ} {c : ∀ k : Fin m, Fin (N k) → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hw : ∀ k : Fin m, ∀ i : Fin (N k), LipschitzWith (c k i) (w k i))
    (idx : ∀ k : Fin m, Fin (N k)) :
    LipschitzWith (Finset.univ.sup fun k : Fin m ↦ c k (idx k)) (prodIFSMap w idx) := by
  let r : ℝ≥0 := Finset.univ.sup fun k : Fin m ↦ c k (idx k)
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hsq : dist (prodIFSMap w idx u) (prodIFSMap w idx v) ^ 2 ≤ ((r : ℝ) * dist u v) ^ 2 := by
    rw [piLp_dist_sq_eq (prodIFSMap w idx u), mul_pow, piLp_dist_sq_eq u v, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : (c k (idx k) : ℝ) ≤ (r : ℝ) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ c j (idx j)) (Finset.mem_univ k))
    have hdist_k : dist (w k (idx k) (u.ofLp k)) (w k (idx k) (v.ofLp k)) ≤
        (r : ℝ) * dist (u.ofLp k) (v.ofLp k) :=
      ((hw k (idx k)).dist_le_mul (u.ofLp k) (v.ofLp k)).trans
        (mul_le_mul_of_nonneg_right hk_le dist_nonneg)
    calc dist ((prodIFSMap w idx u).ofLp k) ((prodIFSMap w idx v).ofLp k) ^ 2
        = dist (w k (idx k) (u.ofLp k)) (w k (idx k) (v.ofLp k)) ^ 2 := rfl
      _ ≤ ((r : ℝ) * dist (u.ofLp k) (v.ofLp k)) ^ 2 :=
          sq_le_sq.mpr
            (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]; exact hdist_k)
      _ = (r : ℝ) ^ 2 * dist (u.ofLp k) (v.ofLp k) ^ 2 := mul_pow _ _ _
  nlinarith [dist_nonneg (x := prodIFSMap w idx u) (y := prodIFSMap w idx v),
    mul_nonneg r.coe_nonneg (dist_nonneg (x := u) (y := v))]

/-- Hyperbolicity of the product IFS `prodIFSMap w` from coordinate hyperbolicity witnesses
`Dynamics.IsHyperbolicIFSWith (c k) (w k)`. -/
theorem isHyperbolicIFSWith_prodIFSMap {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k) {c : Fin m → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k : Fin m, Dynamics.IsHyperbolicIFSWith (c k) (w k)) :
    Dynamics.IsHyperbolicIFSWith (Finset.univ.sup c) (prodIFSMap w) := by
  have _ := hN
  refine ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun k _ ↦ (hr k).lt_one,
    fun idx ↦ ?_⟩
  simpa using lipschitzWith_prodIFSMap (c := fun k _ ↦ c k) (fun k i ↦ (hr k).lipschitzWith i) idx

/-- Hyperbolicity of `prodIFSMap w` from branch-dependent contractivity factors
$c_{k, i_k} < 1$. -/
theorem isHyperbolicIFSWith_prodIFSMap_of_branch {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k)
    {c : ∀ k : Fin m, Fin (N k) → ℝ≥0} {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hc : ∀ k : Fin m, ∀ i : Fin (N k), c k i < 1)
    (hw : ∀ k : Fin m, ∀ i : Fin (N k), LipschitzWith (c k i) (w k i)) :
    Dynamics.IsHyperbolicIFSWith
      (Finset.univ.sup fun k : Fin m ↦ Finset.univ.sup (c k)) (prodIFSMap w) := by
  have _ := hN
  refine ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun k _ ↦
      (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun i _ ↦ hc k i,
    fun idx ↦ (lipschitzWith_prodIFSMap hw idx).weaken ?_⟩
  refine Finset.sup_le fun k _ ↦ ?_
  exact (Finset.le_sup (f := c k) (Finset.mem_univ (idx k))).trans
    (Finset.le_sup (f := fun j ↦ Finset.univ.sup (c j)) (Finset.mem_univ k))

/-- First coordinate IFS of Example `\label{expifs}` on $[0, 1]$: $f_0(x) = x/3$ and
$f_1(x) = x/3 + 2/3$. -/
noncomputable def expifsF (i : Fin 2) (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 / 3 : ℝ) * x.1 + if i = 0 then 0 else 2 / 3, by
    rcases x with ⟨x, hx0, hx1⟩
    fin_cases i <;> simp <;> constructor <;> linarith⟩

/-- Second coordinate IFS of Example `\label{expifs}` on $[0, 1]$: $g_0(y) = y/2$ and
$g_1(y) = y/2 + 1/2$. -/
noncomputable def expifsG (j : Fin 2) (y : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 / 2 : ℝ) * y.1 + if j = 0 then 0 else 1 / 2, by
    rcases y with ⟨y, hy0, hy1⟩
    fin_cases j <;> simp <;> constructor <;> linarith⟩

/-- Two-dimensional product IFS family of Example `\label{expifs}` on $[0, 1]^2$. -/
noncomputable def expifsW : ∀ _k : Fin 2, Fin 2 → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  Fin.cases expifsF (fun _ ↦ expifsG)

lemma isHyperbolicIFSWith_expifsF : Dynamics.IsHyperbolicIFSWith (1 / 3) expifsF := by
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [Subtype.dist_eq, expifsF, Real.dist_eq, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  have hsub :
      (1 / 3 : ℝ) * x.1 + (if i = 0 then 0 else 2 / 3) -
        ((1 / 3 : ℝ) * y.1 + (if i = 0 then 0 else 2 / 3)) = (1 / 3) * (x.1 - y.1) := by
    ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

lemma isHyperbolicIFSWith_expifsG : Dynamics.IsHyperbolicIFSWith (1 / 2) expifsG := by
  refine ⟨by norm_num, fun j ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [Subtype.dist_eq, expifsG, Real.dist_eq, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  have hsub :
      (1 / 2 : ℝ) * x.1 + (if j = 0 then 0 else 1 / 2) -
        ((1 / 2 : ℝ) * y.1 + (if j = 0 then 0 else 1 / 2)) = (1 / 2) * (x.1 - y.1) := by
    ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

/-- Concrete verification of Example `\label{expifs}`: the product maps $T_{i, j}(x, y) =
(f_i(x), g_j(y))$ on $[0, 1]^2$ are $(1/2)$-Lipschitz with respect to the Euclidean product metric
$d_0$, where $1/2 = \max\{1/3, 1/2\}$. -/
theorem example_expifs (idx : Fin 2 → Fin 2) :
    LipschitzWith (1 / 2) (prodIFSMap expifsW idx) := by
  have hr : ∀ k : Fin 2, Dynamics.IsHyperbolicIFSWith (Fin.cases (1 / 3) (fun _ ↦ 1 / 2) k)
      (expifsW k) := by
    intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · exact isHyperbolicIFSWith_expifsF
    · fin_cases j; exact isHyperbolicIFSWith_expifsG
  have hsup : (Finset.univ.sup fun k : Fin 2 ↦ Fin.cases (1 / 3) (fun _ ↦ 1 / 2) k) =
      (1 / 2 : ℝ≥0) := by
    refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) ?_
    · fin_cases k
      · exact NNReal.coe_le_coe.mp (by norm_num)
      · exact le_rfl
    · have h1 := Finset.le_sup
        (f := fun k : Fin 2 ↦ (Fin.cases (1 / 3 : ℝ≥0) (fun _ ↦ (1 / 2 : ℝ≥0)) k : ℝ≥0))
        (Finset.mem_univ (1 : Fin 2))
      exact h1
  have hhyp := isHyperbolicIFSWith_prodIFSMap (fun _ ↦ Nat.zero_lt_two) hr
  rw [hsup] at hhyp
  exact hhyp.lipschitzWith idx

end ProductIFSMaps

/-! ### Section 3.3: Product Hutchinson Operator and Factorized Attractor -/

section ProductHutchinsonAndAttractor

/-- Binary union distributivity over Cartesian products (Lemma 3.2):
$(A_1 \cup B_1) \times (A_2 \cup B_2) = (A_1 \times A_2) \cup (A_1 \times B_2) \cup
(B_1 \times A_2) \cup (B_1 \times B_2)$. -/
theorem union_prod_union_eq {X₁ X₂ : Type*} (A₁ B₁ : Set X₁) (A₂ B₂ : Set X₂) :
    (A₁ ∪ B₁) ×ˢ (A₂ ∪ B₂) =
      (A₁ ×ˢ A₂) ∪ (A₁ ×ˢ B₂) ∪ (B₁ ×ˢ A₂) ∪ (B₁ ×ˢ B₂) := by
  ext ⟨x, y⟩
  simp only [mem_prod, mem_union]
  tauto

/-- Finite multi-indexed union-product distributivity (Lemma `\label{pl}`):
$\bigcup_{i_1, \dots, i_m} \prod_{k=1}^m A_{k, i_k} =
\prod_{k=1}^m \bigcup_{i_k} A_{k, i_k}$. -/
theorem iUnion_pi_eq_pi_iUnion {m : ℕ} {X : Fin m → Type*} {N : Fin m → ℕ}
    (A : ∀ k : Fin m, Fin (N k) → Set (X k)) :
    (⋃ idx : ∀ k : Fin m, Fin (N k), Set.univ.pi fun k ↦ A k (idx k)) =
      Set.univ.pi fun k ↦ ⋃ i : Fin (N k), A k i := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_true_left]
  exact ⟨fun ⟨idx, h⟩ k ↦ ⟨idx k, h k⟩,
    fun h ↦ ⟨fun k ↦ (h k).choose, fun k ↦ (h k).choose_spec⟩⟩

/-- The product Hutchinson operator $T_0 : \mathscr{H} \to \mathscr{H}$ acting coordinatewise by
$T_0(B_1, \dots, B_m) = (W_1(B_1), \dots, W_m(B_m))$. -/
def prodHutchinsonOp {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k)
    (w : ∀ k : Fin m, Fin (N k) → X k → X k)
    (hw : ∀ k : Fin m, ∀ i : Fin (N k), Continuous (w k i))
    (B : ProdNonemptyCompacts X) : ProdNonemptyCompacts X :=
  let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
  WithLp.toLp 2 fun k ↦ Dynamics.hutchinsonOp (w k) (hw k) (B.ofLp k)

/-- Definitional equality for `prodHutchinsonOp`. -/
lemma prodHutchinsonOp_def {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k)
    (w : ∀ k : Fin m, Fin (N k) → X k → X k)
    (hw : ∀ k : Fin m, ∀ i : Fin (N k), Continuous (w k i)) :
    prodHutchinsonOp hN w hw = fun B ↦
      let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
      WithLp.toLp 2 fun k ↦ Dynamics.hutchinsonOp (w k) (hw k) (B.ofLp k) :=
  rfl

/-- Coordinatewise evaluation of `prodHutchinsonOp`. -/
@[simp]
lemma prodHutchinsonOp_ofLp {m : ℕ} {X : Fin m → Type*} [∀ k, TopologicalSpace (X k)]
    {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k)
    (w : ∀ k : Fin m, Fin (N k) → X k → X k)
    (hw : ∀ k : Fin m, ∀ i : Fin (N k), Continuous (w k i))
    (B : ProdNonemptyCompacts X) (k : Fin m) :
    let _ : NeZero (N k) := ⟨(hN k).ne'⟩
    (prodHutchinsonOp hN w hw B).ofLp k = Dynamics.hutchinsonOp (w k) (hw k) (B.ofLp k) :=
  rfl

/-- **Commutation of Product Hutchinson Operator with Embedding** (Theorem `\label{rbho}`):
for every $B = \prod_{k=1}^m B_k \in \mathscr{H}$, embedding $T_0(B)$ into $\mathscr{H}(X)$
coincides with applying the product IFS Hutchinson operator $T$ to $\prod_{k=1}^m B_k$. -/
theorem prodNonemptyCompactsToCompacts_prodHutchinsonOp {m : ℕ} {X : Fin m → Type*}
    [∀ k, TopologicalSpace (X k)] {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k)
    (w : ∀ k : Fin m, Fin (N k) → X k → X k)
    (hw : ∀ k : Fin m, ∀ i : Fin (N k), Continuous (w k i))
    (B : ProdNonemptyCompacts X) :
    let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
    prodNonemptyCompactsToCompacts (prodHutchinsonOp hN w hw B) =
      Dynamics.hutchinsonOp (prodIFSMap w) (continuous_prodIFSMap hw)
        (prodNonemptyCompactsToCompacts B) := by
  let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
  apply TopologicalSpace.NonemptyCompacts.ext
  rw [coe_prodNonemptyCompactsToCompacts, Dynamics.coe_hutchinsonOp]
  have hpi :
      Set.univ.pi (fun k : Fin m ↦ ((prodHutchinsonOp hN w hw B).ofLp k : Set (X k))) =
        ⋃ idx : ∀ k : Fin m, Fin (N k),
          Set.univ.pi fun k : Fin m ↦ w k (idx k) '' (B.ofLp k : Set (X k)) := by
    simp only [prodHutchinsonOp_ofLp, Dynamics.coe_hutchinsonOp]
    rw [← iUnion_pi_eq_pi_iUnion]
  rw [hpi, Set.image_iUnion]
  refine iUnion_congr fun idx ↦ ?_
  ext u
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left,
    coe_prodNonemptyCompactsToCompacts]
  constructor
  · rintro ⟨y, hy, rfl⟩
    choose x hxB hxy using hy
    refine ⟨WithLp.toLp 2 x, ⟨x, hxB, rfl⟩, ?_⟩
    ext k
    exact hxy k
  · rintro ⟨_, ⟨x, hxB, rfl⟩, rfl⟩
    exact ⟨fun k ↦ w k (idx k) (x k), fun k ↦ ⟨x k, hxB k, rfl⟩, rfl⟩

/-- **Contractivity of the Product Hutchinson Operator** (Theorem `\label{conofpho}`):
$T_0 : \mathscr{H} \to \mathscr{H}$ is a strict contraction with respect to the product Hausdorff
metric $H_0$ with factor $C = \max_{1 \le k \le m} C_k < 1$. -/
theorem contractingWith_prodHutchinsonOp {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k) {c : Fin m → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k : Fin m, Dynamics.IsHyperbolicIFSWith (c k) (w k)) :
    ContractingWith (Finset.univ.sup c) (prodHutchinsonOp hN w fun k ↦ (hr k).continuous) := by
  let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
  let C : ℝ≥0 := Finset.univ.sup c
  refine ⟨(Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr fun k _ ↦ (hr k).lt_one,
    LipschitzWith.of_dist_le_mul fun A B ↦ ?_⟩
  have hsq :
      dist (prodHutchinsonOp hN w (fun k ↦ (hr k).continuous) A)
          (prodHutchinsonOp hN w (fun k ↦ (hr k).continuous) B) ^ 2 ≤
        ((C : ℝ) * dist A B) ^ 2 := by
    rw [prodHausdorffDist_sq_eq (prodHutchinsonOp hN w (fun k ↦ (hr k).continuous) A),
      mul_pow, prodHausdorffDist_sq_eq A B, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le : (c k : ℝ) ≤ (C : ℝ) :=
      NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ k))
    have hdist_k :
        dist ((prodHutchinsonOp hN w (fun j ↦ (hr j).continuous) A).ofLp k)
          ((prodHutchinsonOp hN w (fun j ↦ (hr j).continuous) B).ofLp k) ≤
          (C : ℝ) * dist (A.ofLp k) (B.ofLp k) := by
      rw [prodHutchinsonOp_ofLp, prodHutchinsonOp_ofLp]
      exact (Dynamics.dist_hutchinsonOp_le (hr k) (A.ofLp k) (B.ofLp k)).trans
        (mul_le_mul_of_nonneg_right hk_le dist_nonneg)
    calc dist ((prodHutchinsonOp hN w (fun j ↦ (hr j).continuous) A).ofLp k)
            ((prodHutchinsonOp hN w (fun j ↦ (hr j).continuous) B).ofLp k) ^ 2
        ≤ ((C : ℝ) * dist (A.ofLp k) (B.ofLp k)) ^ 2 :=
          sq_le_sq.mpr
            (by rw [abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]; exact hdist_k)
      _ = (C : ℝ) ^ 2 * dist (A.ofLp k) (B.ofLp k) ^ 2 := mul_pow _ _ _
  nlinarith [dist_nonneg (x := prodHutchinsonOp hN w (fun k ↦ (hr k).continuous) A)
      (y := prodHutchinsonOp hN w (fun k ↦ (hr k).continuous) B),
    mul_nonneg C.coe_nonneg (dist_nonneg (x := A) (y := B))]

/-- **Factorization of the Homogeneous Product Attractor** (Theorem `\label{rbtaoifs}`):
the unique attractor of the product IFS `prodIFSMap w` in $\mathscr{H}(\mathrm{PiLp}\;2\;X)$ is
the image under `prodNonemptyCompactsToCompacts` of the tuple of coordinate attractors
$(F_1, \dots, F_m)$. -/
theorem prodAttractor_eq_pi_attractors {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] [∀ k, CompleteSpace (X k)] [∀ k, Nonempty (X k)]
    {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k) {c : Fin m → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k : Fin m, Dynamics.IsHyperbolicIFSWith (c k) (w k)) :
    let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
    let _ : Nonempty (PiLp 2 X) := ⟨WithLp.toLp 2 fun k ↦ Classical.arbitrary (X k)⟩
    (isHyperbolicIFSWith_prodIFSMap hN hr).attractor =
      prodNonemptyCompactsToCompacts (WithLp.toLp 2 fun k : Fin m ↦ (hr k).attractor) := by
  let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
  let _ : Nonempty (PiLp 2 X) := ⟨WithLp.toLp 2 fun k ↦ Classical.arbitrary (X k)⟩
  let F_coord : ProdNonemptyCompacts X := WithLp.toLp 2 fun k : Fin m ↦ (hr k).attractor
  have hfix_coord : prodHutchinsonOp hN w (fun k ↦ (hr k).continuous) F_coord = F_coord := by
    ext k : 2
    rw [prodHutchinsonOp_ofLp]
    simp [F_coord]
  have hfix_prod :
      Dynamics.hutchinsonOp (prodIFSMap w) (isHyperbolicIFSWith_prodIFSMap hN hr).continuous
        (prodNonemptyCompactsToCompacts F_coord) = prodNonemptyCompactsToCompacts F_coord := by
    rw [← prodNonemptyCompactsToCompacts_prodHutchinsonOp hN w (fun k ↦ (hr k).continuous) F_coord,
      hfix_coord]
  exact (ContractingWith.fixedPoint_unique
    (Dynamics.contractingWith_hutchinsonOp (isHyperbolicIFSWith_prodIFSMap hN hr)) hfix_prod).symm

/-- **Characterization of Product Hutchinson Fixed Points** (Corollary `\label{corat}`):
$F = (F_1, \dots, F_m) \in \mathscr{H}$ is a fixed point of $T_0$ if and only if each $F_k$ is
the unique attractor of the $k$-th coordinate IFS $w_k$. -/
theorem isFixedPt_prodHutchinsonOp_iff {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] [∀ k, CompleteSpace (X k)] [∀ k, Nonempty (X k)]
    {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k) {c : Fin m → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k : Fin m, Dynamics.IsHyperbolicIFSWith (c k) (w k))
    (F : ProdNonemptyCompacts X) :
    let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
    Function.IsFixedPt (prodHutchinsonOp hN w fun k ↦ (hr k).continuous) F ↔
      ∀ k : Fin m, F.ofLp k = (hr k).attractor := by
  let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
  constructor
  · intro hF k
    have hk : Dynamics.hutchinsonOp (w k) (hr k).continuous (F.ofLp k) = F.ofLp k := by
      simpa [prodHutchinsonOp_ofLp] using congrArg (fun B : ProdNonemptyCompacts X ↦ B.ofLp k) hF
    exact ContractingWith.fixedPoint_unique
      (Dynamics.contractingWith_hutchinsonOp (hr k)) hk
  · intro hF
    ext k : 2
    rw [prodHutchinsonOp_ofLp, hF k]
    simp

/-- Equivalence between `prodNonemptyCompactsToCompacts F` being the product IFS attractor and
each coordinate $F_k$ being the $k$-th coordinate attractor (Corollary `\label{corat}`). -/
theorem prodNonemptyCompactsToCompacts_eq_attractor_iff {m : ℕ} {X : Fin m → Type*}
    [∀ k, MetricSpace (X k)] [∀ k, CompleteSpace (X k)] [∀ k, Nonempty (X k)]
    {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k) {c : Fin m → ℝ≥0}
    {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hr : ∀ k : Fin m, Dynamics.IsHyperbolicIFSWith (c k) (w k))
    (F : ProdNonemptyCompacts X) :
    let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
    let _ : Nonempty (PiLp 2 X) := ⟨WithLp.toLp 2 fun k ↦ Classical.arbitrary (X k)⟩
    prodNonemptyCompactsToCompacts F = (isHyperbolicIFSWith_prodIFSMap hN hr).attractor ↔
      ∀ k : Fin m, F.ofLp k = (hr k).attractor := by
  let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
  let _ : Nonempty (PiLp 2 X) := ⟨WithLp.toLp 2 fun k ↦ Classical.arbitrary (X k)⟩
  dsimp only
  rw [prodAttractor_eq_pi_attractors hN hr,
    injective_prodNonemptyCompactsToCompacts.eq_iff]
  constructor
  · intro h k
    simpa using congrArg (fun B : ProdNonemptyCompacts X ↦ B.ofLp k) h
  · intro h
    ext k : 2
    exact congrArg SetLike.coe (h k)

/-- First coordinate IFS of Example `\label{affine exam}` on $[0, 1]$: $f_0(x) = x/2$ and
$f_1(x) = x/2 + 1/2$. -/
noncomputable def affineExamF (i : Fin 2) (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 / 2 : ℝ) * x.1 + if i = 0 then 0 else 1 / 2, by
    rcases x with ⟨x, hx0, hx1⟩
    fin_cases i <;> simp <;> constructor <;> linarith⟩

/-- Second coordinate IFS of Example `\label{affine exam}` on $[0, 1]$: $g_0(y) = y/6$,
$g_1(y) = y/6 + 3/6$, and $g_2(y) = y/6 + 5/6$. -/
noncomputable def affineExamG (j : Fin 3) (y : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨(1 / 6 : ℝ) * y.1 + if j = 0 then 0 else if j = 1 then 3 / 6 else 5 / 6, by
    rcases y with ⟨y, hy0, hy1⟩
    fin_cases j <;> simp <;> constructor <;> linarith⟩

/-- Product IFS family of Example `\label{affine exam}` on $[0, 1]^2$. -/
noncomputable def affineExamW :
    ∀ k : Fin 2, Fin (Fin.cases 2 (fun _ ↦ 3) k) → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 :=
  Fin.cases affineExamF (fun _ ↦ affineExamG)

lemma isHyperbolicIFSWith_affineExamF : Dynamics.IsHyperbolicIFSWith (1 / 2) affineExamF := by
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [Subtype.dist_eq, affineExamF, Real.dist_eq, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  have hsub :
      (1 / 2 : ℝ) * x.1 + (if i = 0 then 0 else 1 / 2) -
        ((1 / 2 : ℝ) * y.1 + (if i = 0 then 0 else 1 / 2)) = (1 / 2) * (x.1 - y.1) := by
    ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

lemma isHyperbolicIFSWith_affineExamG : Dynamics.IsHyperbolicIFSWith (1 / 6) affineExamG := by
  refine ⟨by norm_num, fun j ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [Subtype.dist_eq, affineExamG, Real.dist_eq, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  have hsub :
      (1 / 6 : ℝ) * x.1 + (if j = 0 then 0 else if j = 1 then 3 / 6 else 5 / 6) -
        ((1 / 6 : ℝ) * y.1 + (if j = 0 then 0 else if j = 1 then 3 / 6 else 5 / 6)) =
        (1 / 6) * (x.1 - y.1) := by
    ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]

/-- The attractor of `affineExamF` on $[0, 1]$ is the entire interval $[0, 1]$ (Example
`\label{affine exam}`). -/
theorem attractor_affineExamF_eq_Icc :
    (isHyperbolicIFSWith_affineExamF.attractor : Set (Icc (0 : ℝ) 1)) = Set.univ := by
  let B : NonemptyCompacts (Icc (0 : ℝ) 1) :=
    ⟨⟨Set.univ, isCompact_univ⟩, Set.univ_nonempty⟩
  have hB : (⋃ i : Fin 2, affineExamF i '' (B : Set (Icc (0 : ℝ) 1))) = (B : Set _) := by
    ext ⟨x, hx0, hx1⟩
    simp only [B, NonemptyCompacts.coe_mk, Compacts.coe_mk, Set.mem_iUnion, Set.mem_image,
      Set.mem_univ, true_and, iff_true]
    by_cases hxhalf : x ≤ 1 / 2
    · refine ⟨0, ⟨⟨2 * x, by linarith, by linarith⟩, ?_⟩⟩
      ext
      simp [affineExamF]
    · refine ⟨1, ⟨⟨2 * x - 1, by linarith, by linarith⟩, ?_⟩⟩
      ext
      simp [affineExamF]
      ring
  have heq := Dynamics.eq_attractor_of_iUnion_image_eq
    isHyperbolicIFSWith_affineExamF.isHyperbolicIFS hB
  rw [← isHyperbolicIFSWith_affineExamF.attractor_eq] at heq
  exact congrArg SetLike.coe heq.symm

/-- **Remark after Example `\label{affine exam}`**: although every coordinate map in `affineExamW`
is a contracting similarity, the product map $T_{0, 0}(x, y) = (x/2, y/6)$ is self-affine and
**not** a contracting similarity for any ratio $r \in \mathbb{R}$. -/
theorem not_isContractingSimilarity_affineExam_zero (r : ℝ) :
    ¬ Dynamics.IsContractingSimilarity r
      (prodIFSMap affineExamW (Fin.cases (0 : Fin 2) fun _ ↦ (0 : Fin 3))) := by
  rintro ⟨_, _, hdist⟩
  let idx₀ : ∀ k : Fin 2, Fin (Fin.cases 2 (fun _ ↦ 3) k) :=
    Fin.cases (0 : Fin 2) fun _ ↦ (0 : Fin 3)
  let x₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let u₀ : PiLp 2 (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := WithLp.toLp 2 ![x₀, x₀]
  let u₁ : PiLp 2 (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := WithLp.toLp 2 ![x₁, x₀]
  let u₂ : PiLp 2 (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1) := WithLp.toLp 2 ![x₀, x₁]
  have h1 : dist u₁ u₀ ^ 2 = 1 := by
    rw [piLp_dist_sq_eq, Fin.sum_univ_two]
    simp [u₀, u₁, x₀, x₁, Subtype.dist_eq]
  have h2 : dist u₂ u₀ ^ 2 = 1 := by
    rw [piLp_dist_sq_eq, Fin.sum_univ_two]
    simp [u₀, u₂, x₀, x₁, Subtype.dist_eq]
  have hval0_0 : ((prodIFSMap affineExamW idx₀ u₀).ofLp 0 : ℝ) = 0 := by
    change (affineExamF 0 x₀ : ℝ) = 0
    simp [affineExamF, x₀]
  have hval0_1 : ((prodIFSMap affineExamW idx₀ u₀).ofLp 1 : ℝ) = 0 := by
    change (affineExamG 0 x₀ : ℝ) = 0
    simp [affineExamG, x₀]
  have hval1_0 : ((prodIFSMap affineExamW idx₀ u₁).ofLp 0 : ℝ) = 1 / 2 := by
    change (affineExamF 0 x₁ : ℝ) = 1 / 2
    simp [affineExamF, x₁]
  have hval1_1 : ((prodIFSMap affineExamW idx₀ u₁).ofLp 1 : ℝ) = 0 := by
    change (affineExamG 0 x₀ : ℝ) = 0
    simp [affineExamG, x₀]
  have hval2_0 : ((prodIFSMap affineExamW idx₀ u₂).ofLp 0 : ℝ) = 0 := by
    change (affineExamF 0 x₀ : ℝ) = 0
    simp [affineExamF, x₀]
  have hval2_1 : ((prodIFSMap affineExamW idx₀ u₂).ofLp 1 : ℝ) = 1 / 6 := by
    change (affineExamG 0 x₁ : ℝ) = 1 / 6
    simp [affineExamG, x₁]
  have hd1 :
      dist (prodIFSMap affineExamW idx₀ u₁) (prodIFSMap affineExamW idx₀ u₀) ^ 2 = r ^ 2 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) (hdist u₁ u₀)
    simpa [mul_pow, h1] using h
  have hd2 :
      dist (prodIFSMap affineExamW idx₀ u₂) (prodIFSMap affineExamW idx₀ u₀) ^ 2 = r ^ 2 := by
    have h := congrArg (fun t : ℝ ↦ t ^ 2) (hdist u₂ u₀)
    simpa [mul_pow, h2] using h
  rw [piLp_dist_sq_eq, Fin.sum_univ_two, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, hval0_0, hval0_1, hval1_0, hval1_1] at hd1
  rw [piLp_dist_sq_eq, Fin.sum_univ_two, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, Real.dist_eq, hval0_0, hval0_1, hval2_0, hval2_1] at hd2
  norm_num at hd1 hd2
  linarith

end ProductHutchinsonAndAttractor

/-! ### Section 3.4: Open Set Condition for Product IFSs -/

section ProductOpenSetCondition

private lemma toLp_image_pi_eq_preimage {m : ℕ} {X : Fin m → Type*}
    [∀ k, TopologicalSpace (X k)] (V : ∀ k : Fin m, Set (X k)) :
    (WithLp.equiv 2 (∀ k, X k)).symm '' Set.univ.pi V =
      (PiLp.homeomorph 2 X) ⁻¹' Set.univ.pi V := by
  ext u
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_preimage]
  exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx, fun hu ↦ ⟨u.ofLp, hu, rfl⟩⟩

/-- **Forward Open Set Condition for Product IFSs** (Theorem `\label{osc}`, forward direction):
if each coordinate IFS $w_k$ ($1 \le k \le m$) satisfies the Open Set Condition with open witness
$V_k \subseteq X_k$, then the product IFS `prodIFSMap w` satisfies the Open Set Condition with
product open witness $V = \prod_{k=1}^m V_k$. -/
theorem satisfiesOSC_prodIFSMap {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    {N : Fin m → ℕ} {w : ∀ k : Fin m, Fin (N k) → X k → X k}
    (hosc : ∀ k : Fin m, Dynamics.SatisfiesOSC (w k)) :
    Dynamics.SatisfiesOSC (prodIFSMap w) := by
  choose V hV_open hV_bdd hV_ne hV_sub hV_disj using hosc
  refine ⟨(WithLp.equiv 2 (∀ k, X k)).symm '' Set.univ.pi V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toLp_image_pi_eq_preimage]
    exact (isOpen_set_pi Set.finite_univ fun k _ ↦ hV_open k).preimage
      (PiLp.homeomorph 2 X).continuous
  · exact (PiLp.lipschitzWith_toLp 2 X).isBounded_image
      (Bornology.isBounded_pi.mpr (Or.inr hV_bdd))
  · exact (Set.univ_pi_nonempty_iff.mpr hV_ne).image _
  · intro idx
    rintro _ ⟨_, ⟨x, hxV, rfl⟩, rfl⟩
    refine ⟨fun k ↦ w k (idx k) (x k), fun k _ ↦ hV_sub k (idx k) ⟨x k, hxV k trivial, rfl⟩, rfl⟩
  · intro idx₁ idx₂ hne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨x₁, hx₁V, rfl⟩, rfl⟩ ⟨_, ⟨x₂, hx₂V, rfl⟩, hEq⟩
    have hk_eq : w k (idx₂ k) (x₂ k) = w k (idx₁ k) (x₁ k) := by
      simpa using congrArg (fun u : PiLp 2 X ↦ u.ofLp k) hEq
    exact Set.disjoint_left.mp (hV_disj k hk)
      ⟨x₁ k, hx₁V k trivial, rfl⟩ ⟨x₂ k, hx₂V k trivial, hk_eq⟩

/-- **Product-Open-Set Characterization of OSC** (sharp repaired form of Theorem `\label{osc}`):
the product IFS `prodIFSMap w` satisfies the Open Set Condition with a Cartesian product open set
$\prod_{k=1}^m V_k$ if and only if each coordinate IFS $w_k$ satisfies the Open Set Condition
with $V_k$. -/
theorem satisfiesOSC_prodIFSMap_pi_iff {m : ℕ} {X : Fin m → Type*} [∀ k, MetricSpace (X k)]
    {N : Fin m → ℕ} (hN : ∀ k : Fin m, 0 < N k)
    (w : ∀ k : Fin m, Fin (N k) → X k → X k) (V : ∀ k : Fin m, Set (X k)) :
    (let U : Set (PiLp 2 X) := (WithLp.equiv 2 (∀ k, X k)).symm '' Set.univ.pi V
     IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
       (∀ idx, prodIFSMap w idx '' U ⊆ U) ∧
       Pairwise fun idx₁ idx₂ ↦ Disjoint (prodIFSMap w idx₁ '' U) (prodIFSMap w idx₂ '' U)) ↔
      ∀ k : Fin m, IsOpen (V k) ∧ Bornology.IsBounded (V k) ∧ (V k).Nonempty ∧
        (∀ i : Fin (N k), w k i '' V k ⊆ V k) ∧
        Pairwise fun i j : Fin (N k) ↦ Disjoint (w k i '' V k) (w k j '' V k) := by
  dsimp only
  constructor
  · rintro ⟨hU_open, hU_bdd, hU_ne, hU_sub, hU_disj⟩ k
    have hV_ne_all : ∀ j : Fin m, (V j).Nonempty := by
      obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hU_ne
      exact fun j ↦ ⟨x j, hx j trivial⟩
    have hproj_eq : ∀ j : Fin m,
        (fun u : PiLp 2 X ↦ u.ofLp j) '' ((WithLp.equiv 2 (∀ l, X l)).symm '' Set.univ.pi V) =
          V j := by
      intro j
      ext y
      simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact hx j
      · intro hy
        let x : ∀ l : Fin m, X l := fun l ↦ if h : l = j then h ▸ y else (hV_ne_all l).some
        refine ⟨WithLp.toLp 2 x, ⟨x, fun l ↦ ?_, rfl⟩, ?_⟩
        · dsimp [x]; split_ifs with h
          · subst h; exact hy
          · exact (hV_ne_all l).some_mem
        · simp [x]
    have hproj_open : IsOpenMap (fun u : PiLp 2 X ↦ u.ofLp k) :=
      (isOpenMap_eval k).comp (PiLp.homeomorph 2 X).isOpenMap
    have hproj_lip : LipschitzWith 1 (fun u : PiLp 2 X ↦ u.ofLp k) :=
      LipschitzWith.of_dist_le_mul fun u v ↦ by simpa using dist_coord_le_piLp u v k
    refine ⟨?_, ?_, hV_ne_all k, ?_, ?_⟩
    · rw [← hproj_eq k]
      exact hproj_open _ hU_open
    · rw [← hproj_eq k]
      exact hproj_lip.isBounded_image hU_bdd
    · intro i
      rintro _ ⟨y, hyV, rfl⟩
      let x : ∀ l : Fin m, X l := fun l ↦ if h : l = k then h ▸ y else (hV_ne_all l).some
      have huU : WithLp.toLp 2 x ∈ (WithLp.equiv 2 (∀ l, X l)).symm '' Set.univ.pi V := by
        refine ⟨x, fun l _ ↦ ?_, rfl⟩
        dsimp [x]; split_ifs with h
        · subst h; exact hyV
        · exact (hV_ne_all l).some_mem
      let idx : ∀ l : Fin m, Fin (N l) :=
        fun l ↦ if h : l = k then h ▸ i else ⟨0, hN l⟩
      have hmap := hU_sub idx ⟨WithLp.toLp 2 x, huU, rfl⟩
      rw [← hproj_eq k]
      refine ⟨prodIFSMap w idx (WithLp.toLp 2 x), hmap, ?_⟩
      simp [idx, x]
    · intro i j hij
      rw [Set.disjoint_left]
      rintro _ ⟨y₁, hy₁V, rfl⟩ ⟨y₂, hy₂V, hEq⟩
      let x₁ : ∀ l : Fin m, X l := fun l ↦ if h : l = k then h ▸ y₁ else (hV_ne_all l).some
      let x₂ : ∀ l : Fin m, X l := fun l ↦ if h : l = k then h ▸ y₂ else (hV_ne_all l).some
      have hu₁ : WithLp.toLp 2 x₁ ∈ (WithLp.equiv 2 (∀ l, X l)).symm '' Set.univ.pi V := by
        refine ⟨x₁, fun l _ ↦ ?_, rfl⟩
        dsimp [x₁]; split_ifs with h
        · subst h; exact hy₁V
        · exact (hV_ne_all l).some_mem
      have hu₂ : WithLp.toLp 2 x₂ ∈ (WithLp.equiv 2 (∀ l, X l)).symm '' Set.univ.pi V := by
        refine ⟨x₂, fun l _ ↦ ?_, rfl⟩
        dsimp [x₂]; split_ifs with h
        · subst h; exact hy₂V
        · exact (hV_ne_all l).some_mem
      let idx₁ : ∀ l : Fin m, Fin (N l) := fun l ↦ if h : l = k then h ▸ i else ⟨0, hN l⟩
      let idx₂ : ∀ l : Fin m, Fin (N l) := fun l ↦ if h : l = k then h ▸ j else ⟨0, hN l⟩
      have hidx_ne : idx₁ ≠ idx₂ := by
        intro heq
        have hk := congrFun heq k
        simp only [idx₁, idx₂, ↓reduceDIte] at hk
        exact hij hk
      have hpt_eq :
          prodIFSMap w idx₁ (WithLp.toLp 2 x₁) = prodIFSMap w idx₂ (WithLp.toLp 2 x₂) := by
        ext l
        by_cases hlk : l = k
        · subst hlk
          simpa [idx₁, idx₂, x₁, x₂] using hEq.symm
        · simp [idx₁, idx₂, x₁, x₂, hlk]
      exact Set.disjoint_left.mp (hU_disj hidx_ne)
        ⟨WithLp.toLp 2 x₁, hu₁, rfl⟩ ⟨WithLp.toLp 2 x₂, hu₂, hpt_eq.symm⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [toLp_image_pi_eq_preimage]
      exact (isOpen_set_pi Set.finite_univ fun k _ ↦ (h k).1).preimage
        (PiLp.homeomorph 2 X).continuous
    · exact (PiLp.lipschitzWith_toLp 2 X).isBounded_image
        (Bornology.isBounded_pi.mpr (Or.inr fun k ↦ (h k).2.1))
    · exact (Set.univ_pi_nonempty_iff.mpr fun k ↦ (h k).2.2.1).image _
    · intro idx
      rintro _ ⟨_, ⟨x, hxV, rfl⟩, rfl⟩
      exact ⟨fun k ↦ w k (idx k) (x k),
        fun k _ ↦ (h k).2.2.2.1 (idx k) ⟨x k, hxV k trivial, rfl⟩, rfl⟩
    · intro idx₁ idx₂ hne
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨x₁, hx₁V, rfl⟩, rfl⟩ ⟨_, ⟨x₂, hx₂V, rfl⟩, hEq⟩
      have hk_eq : w k (idx₂ k) (x₂ k) = w k (idx₁ k) (x₁ k) := by
        simpa using congrArg (fun u : PiLp 2 X ↦ u.ofLp k) hEq
      exact Set.disjoint_left.mp ((h k).2.2.2.2 hk)
        ⟨x₁ k, hx₁V k trivial, rfl⟩ ⟨x₂ k, hx₂V k trivial, hk_eq⟩

private lemma euclideanFin1_dist_eq (u v : EuclideanSpace ℝ (Fin 1)) :
    dist u v = |u 0 - v 0| := by
  rw [EuclideanSpace.dist_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.dist_eq, Real.sqrt_sq_eq_abs, abs_abs]

private lemma euclideanFin1_single_apply (a : ℝ) (k : Fin 1) :
    (EuclideanSpace.single (0 : Fin 1) a) k = a := by
  fin_cases k
  simp

private lemma euclideanFin3_dist_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, Real.dist_eq, Real.dist_eq,
    Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)),
    sq_abs, sq_abs, sq_abs]

/-- Coordinate Cantor-like contractions $w_i(x) = x/3 + 2i/3$ ($i \in \{0, 1\}$) on
`EuclideanSpace ℝ (Fin 1)`, used to construct a product IFS admitting a non-product OSC open
set in `exists_nonProduct_osc_openSet_prodIFSMap`. -/
noncomputable def tiltedOscCoordMap (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(1 / 3 : ℝ) * x 0 + 2 * (i : ℝ) / 3]

/-- Two-factor product IFS `(tiltedOscCoordMap, tiltedOscCoordMap)` on
`PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))`. -/
noncomputable def tiltedOscProdW :
    ∀ _k : Fin 2, Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ tiltedOscCoordMap

private lemma isHyperbolicIFSWith_tiltedOscCoordMap :
    Dynamics.IsHyperbolicIFSWith (1 / 3) tiltedOscCoordMap := by
  refine ⟨by norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [euclideanFin1_dist_eq, euclideanFin1_dist_eq]
  simp only [tiltedOscCoordMap, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
  have h13 : |(1 / 3 : ℝ)| = 1 / 3 := abs_of_pos (by norm_num)
  rw [h13]
  rfl

/-- Hyperbolicity of `prodIFSMap tiltedOscProdW` with contraction factor `1 / 3`. -/
theorem isHyperbolicIFSWith_tiltedOscProdW :
    Dynamics.IsHyperbolicIFSWith (1 / 3) (prodIFSMap tiltedOscProdW) := by
  have hsup : (Finset.univ.sup fun _k : Fin 2 ↦ (1 / 3 : ℝ≥0)) = (1 / 3 : ℝ≥0) := by
    refine le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl) ?_
    exact Finset.le_sup (f := fun _k : Fin 2 ↦ (1 / 3 : ℝ≥0)) (Finset.mem_univ (0 : Fin 2))
  have hhyp := isHyperbolicIFSWith_prodIFSMap (fun _ : Fin 2 ↦ by decide)
    (fun _ : Fin 2 ↦ isHyperbolicIFSWith_tiltedOscCoordMap)
  rwa [hsup] at hhyp

/-- **Counterexample to Cartesian-Product Decomposition of OSC Open Sets** (Section 3, proof of
Theorem `\label{osc}`, lines 420–425): the product IFS `prodIFSMap tiltedOscProdW` on
$\mathbb{R} \times \mathbb{R}$ satisfies the Open Set Condition via the tilted open parallelogram
$U = \{(x, y) : 0 < x < 1 \;\wedge\; 0 < y + \frac{1}{4} x < \frac{5}{4}\}$, which is **not** of
the Cartesian product form $\prod_{k=1}^2 V_k$. -/
theorem exists_nonProduct_osc_openSet_prodIFSMap :
    let E2 := PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))
    ∃ U : Set E2,
      IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧
        (∀ idx, prodIFSMap tiltedOscProdW idx '' U ⊆ U) ∧
        (Pairwise fun idx₁ idx₂ ↦
          Disjoint (prodIFSMap tiltedOscProdW idx₁ '' U) (prodIFSMap tiltedOscProdW idx₂ '' U)) ∧
        ¬ ∃ V : Fin 2 → Set (EuclideanSpace ℝ (Fin 1)),
          U = (WithLp.equiv 2 (∀ _k : Fin 2, EuclideanSpace ℝ (Fin 1))).symm '' Set.univ.pi V := by
  intro E2
  let U : Set E2 :=
    {u | 0 < (u.ofLp 0) 0 ∧ (u.ofLp 0) 0 < 1 ∧
      0 < (u.ofLp 1) 0 + (1 / 4 : ℝ) * (u.ofLp 0) 0 ∧
      (u.ofLp 1) 0 + (1 / 4 : ℝ) * (u.ofLp 0) 0 < 5 / 4}
  have hcoord_cont : ∀ k : Fin 2, Continuous (fun u : E2 ↦ (u.ofLp k) 0) :=
    fun k ↦ (PiLp.continuous_apply (p := 2) (fun _ : Fin 1 ↦ ℝ) 0).comp
      ((continuous_apply k).comp (PiLp.homeomorph 2 _).continuous)
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (hcoord_cont 0)).and
      ((isOpen_lt (hcoord_cont 0) continuous_const).and
        ((isOpen_lt continuous_const
            ((hcoord_cont 1).add (continuous_const.mul (hcoord_cont 0)))).and
          (isOpen_lt
            ((hcoord_cont 1).add (continuous_const.mul (hcoord_cont 0))) continuous_const)))
  have hU_bdd : Bornology.IsBounded U := by
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨4, fun u hu ↦ ?_⟩
    rw [Metric.mem_closedBall]
    rcases hu with ⟨hx0, hx1, hz0, hz1⟩
    have hy_lo : -(1 / 4 : ℝ) < (u.ofLp 1) 0 := by linarith
    have hy_hi : (u.ofLp 1) 0 < 5 / 4 := by linarith
    have hsq : dist u (0 : E2) ^ 2 ≤ 4 ^ 2 := by
      rw [piLp_dist_sq_eq, Fin.sum_univ_two]
      simp only [WithLp.ofLp_zero, Pi.zero_apply, euclideanFin1_dist_eq, sub_zero, sq_abs]
      nlinarith
    nlinarith [dist_nonneg (x := u) (y := (0 : E2))]
  refine ⟨U, hU_open, hU_bdd, ?_, ?_, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![EuclideanSpace.single 0 (1 / 2), EuclideanSpace.single 0 (1 / 2)], ?_⟩
    change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
      0 < (1 / 2 : ℝ) + (1 / 4 : ℝ) * (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) + (1 / 4 : ℝ) * (1 / 2 : ℝ) < 5 / 4
    norm_num
  · intro idx
    rintro _ ⟨u, hu, rfl⟩
    rcases hu with ⟨hx0, hx1, hz0, hz1⟩
    have hi_bounds : 0 ≤ ((idx 0).1 : ℝ) ∧ ((idx 0).1 : ℝ) ≤ 1 := by
      have hlt := (idx 0).2
      interval_cases (idx 0).1 <;> norm_num
    have hj_bounds : 0 ≤ ((idx 1).1 : ℝ) ∧ ((idx 1).1 : ℝ) ≤ 1 := by
      have hlt := (idx 1).2
      interval_cases (idx 1).1 <;> norm_num
    change 0 < (tiltedOscCoordMap (idx 0) (u.ofLp 0)) 0 ∧
      (tiltedOscCoordMap (idx 0) (u.ofLp 0)) 0 < 1 ∧
      0 < (tiltedOscCoordMap (idx 1) (u.ofLp 1)) 0 +
        (1 / 4 : ℝ) * (tiltedOscCoordMap (idx 0) (u.ofLp 0)) 0 ∧
      (tiltedOscCoordMap (idx 1) (u.ofLp 1)) 0 +
        (1 / 4 : ℝ) * (tiltedOscCoordMap (idx 0) (u.ofLp 0)) 0 < 5 / 4
    simp only [tiltedOscCoordMap, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro idx₁ idx₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hEq⟩
    rcases hu₁ with ⟨ax0, ax1, az0, az1⟩
    rcases hu₂ with ⟨bx0, bx1, bz0, bz1⟩
    have h0Eq : (tiltedOscCoordMap (idx₁ 0) (u₁.ofLp 0)) 0 =
        (tiltedOscCoordMap (idx₂ 0) (u₂.ofLp 0)) 0 :=
      congrArg (fun z : E2 ↦ (z.ofLp 0) 0) hEq.symm
    have h1Eq : (tiltedOscCoordMap (idx₁ 1) (u₁.ofLp 1)) 0 =
        (tiltedOscCoordMap (idx₂ 1) (u₂.ofLp 1)) 0 :=
      congrArg (fun z : E2 ↦ (z.ofLp 1) 0) hEq.symm
    simp only [tiltedOscCoordMap, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0Eq h1Eq
    have hi_eq : idx₁ 0 = idx₂ 0 := by
      revert h0Eq
      generalize idx₁ 0 = i₁, idx₂ 0 = i₂
      intro h0Eq
      fin_cases i₁ <;> fin_cases i₂ <;> simp at h0Eq <;>
        first | exact Fin.ext rfl | (exfalso; linarith)
    have hj_eq : idx₁ 1 = idx₂ 1 := by
      revert h1Eq
      generalize idx₁ 1 = j₁, idx₂ 1 = j₂
      intro h1Eq
      fin_cases j₁ <;> fin_cases j₂ <;> simp at h1Eq <;>
        first | exact Fin.ext rfl | (exfalso; linarith)
    apply hne
    ext k
    fin_cases k
    · exact congrArg Fin.val hi_eq
    · exact congrArg Fin.val hj_eq
  · rintro ⟨V, hUV⟩
    let p₁ : E2 := WithLp.toLp 2
      ![EuclideanSpace.single 0 (1 / 10), EuclideanSpace.single 0 (6 / 5)]
    let p₂ : E2 := WithLp.toLp 2
      ![EuclideanSpace.single 0 (9 / 10), EuclideanSpace.single 0 (1 / 10)]
    let p₃ : E2 := WithLp.toLp 2
      ![EuclideanSpace.single 0 (9 / 10), EuclideanSpace.single 0 (6 / 5)]
    have hp₁ : p₁ ∈ U := by
      change 0 < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) < 1 ∧
        0 < (6 / 5 : ℝ) + (1 / 4 : ℝ) * (1 / 10 : ℝ) ∧
        (6 / 5 : ℝ) + (1 / 4 : ℝ) * (1 / 10 : ℝ) < 5 / 4
      norm_num
    have hp₂ : p₂ ∈ U := by
      change 0 < (9 / 10 : ℝ) ∧ (9 / 10 : ℝ) < 1 ∧
        0 < (1 / 10 : ℝ) + (1 / 4 : ℝ) * (9 / 10 : ℝ) ∧
        (1 / 10 : ℝ) + (1 / 4 : ℝ) * (9 / 10 : ℝ) < 5 / 4
      norm_num
    rw [hUV] at hp₁ hp₂
    rcases hp₁ with ⟨x₁, hx₁V, hx₁_eq⟩
    rcases hp₂ with ⟨x₂, hx₂V, hx₂_eq⟩
    have hx₁_1 : x₁ 1 = EuclideanSpace.single 0 (6 / 5) := by
      simpa [p₁] using congrArg (fun z : E2 ↦ z.ofLp 1) hx₁_eq
    have hx₂_0 : x₂ 0 = EuclideanSpace.single 0 (9 / 10) := by
      simpa [p₂] using congrArg (fun z : E2 ↦ z.ofLp 0) hx₂_eq
    have hp₃_mem : p₃ ∈ (WithLp.equiv 2 (∀ _k : Fin 2, EuclideanSpace ℝ (Fin 1))).symm ''
        Set.univ.pi V := by
      refine ⟨fun k ↦ if k = 0 then x₂ 0 else x₁ 1, fun k _ ↦ ?_, ?_⟩
      · fin_cases k
        · simpa using hx₂V 0 trivial
        · simpa using hx₁V 1 trivial
      · ext k
        fin_cases k
        · simp [p₃, hx₂_0]
        · simp [p₃, hx₁_1]
    rw [← hUV] at hp₃_mem
    rcases hp₃_mem with ⟨_, _, _, hbad⟩
    change (6 / 5 : ℝ) + (1 / 4 : ℝ) * (9 / 10 : ℝ) < 5 / 4 at hbad
    norm_num at hbad

end ProductOpenSetCondition

/-! ### Section 3.5: Dimension of Self-Similar Homogeneous Product Attractors -/

section ProductSelfSimilarDimension

/-- **Dimension of Self-Similar Homogeneous Product Attractors** (Theorem 3.7):
for finite nonempty families of contracting similarities $w_k$ on $\mathbb{R}^{M_k}$ with
similarity ratios $c_{k, i_k} \in (0, 1)$ satisfying the Open Set Condition, the Hausdorff
dimension, lower box-counting dimension, and upper box-counting dimension of the product
attractor $F = \prod_{k=1}^m F_k$ all equal $\sum_{k=1}^m s_k$, where $s_k$ is the unique
similarity dimension satisfying $\sum_{i_k=1}^{N_k} c_{k, i_k}^{s_k} = 1$. -/
theorem dimH_and_boxDim_prodSelfSimilarAttractor {m : ℕ} {M : Fin m → ℕ} {N : Fin m → ℕ}
    (hN : ∀ k : Fin m, 0 < N k) {c : ∀ k : Fin m, Fin (N k) → ℝ}
    {w : ∀ k : Fin m, Fin (N k) → EuclideanSpace ℝ (Fin (M k)) → EuclideanSpace ℝ (Fin (M k))}
    (hsim : ∀ k : Fin m, ∀ i : Fin (N k), Dynamics.IsContractingSimilarity (c k i) (w k i))
    (hosc : ∀ k : Fin m, Dynamics.SatisfiesOSC (w k)) :
    let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
    let hr := fun k : Fin m ↦ Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity (hsim k)
    let F := prodNonemptyCompactsToCompacts (WithLp.toLp 2 fun k : Fin m ↦ (hr k).attractor)
    let s : Fin m → ℝ := fun k ↦ Dynamics.similarityDim (c k)
    dimH (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k))))) =
        ENNReal.ofReal (∑ k : Fin m, s k) ∧
      Metric.lowerBoxDim (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k))))) =
        ENNReal.ofReal (∑ k : Fin m, s k) ∧
      Metric.upperBoxDim (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k))))) =
        ENNReal.ofReal (∑ k : Fin m, s k) := by
  let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
  dsimp only
  let hr := fun k : Fin m ↦ Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity (hsim k)
  let F := prodNonemptyCompactsToCompacts (WithLp.toLp 2 fun k : Fin m ↦ (hr k).attractor)
  let s : Fin m → ℝ := fun k ↦ Dynamics.similarityDim (c k)
  let E : ∀ k : Fin m, Set (EuclideanSpace ℝ (Fin (M k))) := fun k ↦ ((hr k).attractor : Set _)
  have hF_eq : (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k))))) =
      (WithLp.equiv 2 (∀ k, EuclideanSpace ℝ (Fin (M k)))).symm '' Set.univ.pi E := by
    ext u
    simp [F, E]
  have hsum_enn :
      (∑ k : Fin m, ENNReal.ofReal (s k)) = ENNReal.ofReal (∑ k : Fin m, s k) :=
    (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Dynamics.similarityDim_nonneg (c k)).symm
  have hlow : ENNReal.ofReal (∑ k : Fin m, s k) ≤
      dimH (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k))))) := by
    rw [← hsum_enn, hF_eq]
    calc ∑ k : Fin m, ENNReal.ofReal (s k)
        = ∑ k : Fin m, dimH (E k) :=
          Finset.sum_congr rfl fun k _ ↦
            (Dynamics.dimH_attractor_eq_similarityDim_of_satisfiesOSC (hsim k) (hosc k)).symm
      _ ≤ dimH ((WithLp.equiv 2 (∀ k, EuclideanSpace ℝ (Fin (M k)))).symm '' Set.univ.pi E) :=
          MeasureTheory.sum_dimH_le_dimH_piLp E fun k ↦ (hr k).attractor.nonempty
  have hhigh :
      Metric.upperBoxDim (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k))))) ≤
        ENNReal.ofReal (∑ k : Fin m, s k) := by
    rw [← hsum_enn, hF_eq]
    calc Metric.upperBoxDim
            ((WithLp.equiv 2 (∀ k, EuclideanSpace ℝ (Fin (M k)))).symm '' Set.univ.pi E)
        ≤ ∑ k : Fin m, Metric.upperBoxDim (E k) := Metric.upperBoxDim_piLp_le_sum E
      _ = ∑ k : Fin m, ENNReal.ofReal (s k) :=
          Finset.sum_congr rfl fun k _ ↦
            Dynamics.upperBoxDim_attractor_eq_similarityDim_of_satisfiesOSC (hsim k) (hosc k)
  have h1 := Metric.dimH_le_lowerBoxDim
    (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k)))))
  have h2 := Metric.lowerBoxDim_le_upperBoxDim
    (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k)))))
  exact ⟨le_antisymm (h1.trans (h2.trans hhigh)) hlow,
    le_antisymm (h2.trans hhigh) (hlow.trans h1),
    le_antisymm hhigh (hlow.trans (h1.trans h2))⟩

/-- Dimension formula stated directly for the attractor of `prodIFSMap w` in
$\mathrm{PiLp}\;2\;(\prod_{k=1}^m \mathbb{R}^{M_k})$ (Theorem 3.7 combined with Theorem
`\label{rbtaoifs}`). -/
theorem dimH_and_boxDim_attractor_prodIFSMap {m : ℕ} {M : Fin m → ℕ} {N : Fin m → ℕ}
    (hN : ∀ k : Fin m, 0 < N k) {c : ∀ k : Fin m, Fin (N k) → ℝ}
    {w : ∀ k : Fin m, Fin (N k) → EuclideanSpace ℝ (Fin (M k)) → EuclideanSpace ℝ (Fin (M k))}
    (hsim : ∀ k : Fin m, ∀ i : Fin (N k), Dynamics.IsContractingSimilarity (c k i) (w k i))
    (hosc : ∀ k : Fin m, Dynamics.SatisfiesOSC (w k)) :
    let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
    let hr := fun k : Fin m ↦ Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity (hsim k)
    let F := (isHyperbolicIFSWith_prodIFSMap hN hr).attractor
    let s : Fin m → ℝ := fun k ↦ Dynamics.similarityDim (c k)
    dimH (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k))))) =
        ENNReal.ofReal (∑ k : Fin m, s k) ∧
      Metric.lowerBoxDim (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k))))) =
        ENNReal.ofReal (∑ k : Fin m, s k) ∧
      Metric.upperBoxDim (F : Set (PiLp 2 (fun k : Fin m ↦ EuclideanSpace ℝ (Fin (M k))))) =
        ENNReal.ofReal (∑ k : Fin m, s k) := by
  let _ : ∀ k : Fin m, NeZero (N k) := fun k ↦ ⟨(hN k).ne'⟩
  dsimp only
  let hr := fun k : Fin m ↦ Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity (hsim k)
  rw [prodAttractor_eq_pi_attractors hN hr]
  exact dimH_and_boxDim_prodSelfSimilarAttractor hN hsim hosc

/-- Two-dimensional product IFS generating the Cartesian square $C \times C$ of the middle-third
Cantor set on `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))` (Example `\label{fig2}`). -/
noncomputable def cantorProdCantorW :
    ∀ _k : Fin 2, Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ Dynamics.cantorEuclideanIFS

/-- **Example `\label{fig2}`**: the Cartesian square $C \times C$ of the middle-third Cantor set
on `PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1))` has Hausdorff dimension, lower
box-counting dimension, and upper box-counting dimension all equal to $2 \log 2 / \log 3$. -/
theorem cantor_prod_cantor_dim :
    let hr := fun _ : Fin 2 ↦
      Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
        Dynamics.isContractingSimilarity_cantorEuclideanIFS
    let F := prodNonemptyCompactsToCompacts (WithLp.toLp 2 fun k : Fin 2 ↦ (hr k).attractor)
    dimH (F : Set (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)))) =
        ENNReal.ofReal (2 * Real.log 2 / Real.log 3) ∧
      Metric.lowerBoxDim (F : Set (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)))) =
        ENNReal.ofReal (2 * Real.log 2 / Real.log 3) ∧
      Metric.upperBoxDim (F : Set (PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)))) =
        ENNReal.ofReal (2 * Real.log 2 / Real.log 3) := by
  have hmain := dimH_and_boxDim_prodSelfSimilarAttractor
    (m := 2) (M := fun _ ↦ 1) (N := fun _ ↦ 2)
    (fun _ ↦ Nat.zero_lt_two)
    (c := fun _ _ ↦ (1 / 3 : ℝ))
    (w := cantorProdCantorW)
    (fun _ i ↦ Dynamics.isContractingSimilarity_cantorEuclideanIFS i)
    (fun _ ↦ Dynamics.satisfiesOSC_cantorEuclideanIFS)
  have hsim_eq :
      (∑ _ : Fin 2, Dynamics.similarityDim (fun _ : Fin 2 ↦ (1 / 3 : ℝ))) =
        2 * Real.log 2 / Real.log 3 := by
    rw [Dynamics.similarityDim_const
      (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)]
    have hlog : -Real.log (1 / 3 : ℝ) = Real.log 3 := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [Fin.sum_univ_two, hlog, Fintype.card_fin, Nat.cast_ofNat]
    ring
  dsimp only at hmain ⊢
  rw [hsim_eq] at hmain
  simpa [cantorProdCantorW] using hmain

end ProductSelfSimilarDimension

end Papers.arxiv_2603_12890
