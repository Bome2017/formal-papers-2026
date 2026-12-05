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

public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2603_12890.UnivariateNonlinearFIF

/-!
# Product IFS Setup, Weighted Skew-Product Hyperbolicity, and Function Spaces

Formalization of the product box domain, boundary join-up identities, Euclidean Lipschitz bounds,
weighted skew-product hyperbolicity (Lemma 5.1), and product continuous function spaces
$\mathscr{C}$ and $\mathscr{T}$ (Theorem `rbnonfs`) from Section 5 of Alamgir Hossain, *Study of
attractors and fractal functions on the product spaces and Dimensional aspects*,
`arXiv:2603.12890v1`.

## Main declarations

- `sigmaIdx`, `boundaryFinIdx`, `L_boundaryFinIdx_eq`, `F_boundaryFinIdx_eq`: boundary-index
  helper and univariate endpoint join-up identities.
- `prodDom`, `prodL`, `prodF`, `prodW`, `prodWeightedW`, `prodGridX`, `prodGridY`,
  `prodL_boundaryFinIdx_eq`, `prodF_boundaryFinIdx_eq`, `prodW_boundaryFinIdx_eq`: product box
  domain $I = \prod_{k=1}^m I_k$, product IFS maps, and boundary-vertex join-up equations.
- `prodBranchC`, `prodBranchA`, `prodBranchB`, `prodCInf`, `prodAInf`, `prodBInf`,
  `dist_prodL_le`, `dist_prodL_le_inf`, `dist_prodF_left_le`, `dist_prodF_left_le_inf`,
  `dist_prodF_right_le`, `dist_prodF_right_le_inf`: per-branch and global Euclidean Lipschitz
  bounds.
- `isHyperbolicIFSWith_prodWeightedW`, `isHyperbolicIFSWith_prodWeightedW_inf`,
  `prod_skew_bound_of_lt_div`, `prod_skew_bound_of_max_eq_zero`, `exists_prod_skew_weight`:
  hyperbolicity of the product weighted skew-product IFS.
- `prodCMap`, `prodCNormZero`, `norm_prodCMap_eq`, `norm_prodCMap_equiv`, `mathscrC`,
  `isClosed_mathscrC`, `completeSpace_mathscrC`, `mathscrT`, `mathscrT_eq_inter`,
  `isClosed_mathscrT`, `completeSpace_mathscrT`, `nonempty_mathscrT`: product function spaces
  $\mathscr{C}$ and $\mathscr{T}$ and norm equivalence.

## Source correspondence

- Section 5 (`secpfs`, `contpoint`, `prodofL`, `ccoflt`, `prod of F`, `prodofF`, `cont.of F`,
  `noforpdifew`, Lemma 5.1, `rbnonfs`):
  - `sigmaIdx`, `boundaryFinIdx`, `L_boundaryFinIdx_eq`, `F_boundaryFinIdx_eq` (`contpoint`)
  - `prodDom`, `prodL`, `prodL_boundaryFinIdx_eq` (`prodofL`), `dist_prodL_le`,
    `dist_prodL_le_inf` (`ccoflt`)
  - `prodF`, `prodF_boundaryFinIdx_eq` (`prodofF`), `dist_prodF_left_le`, `dist_prodF_right_le`,
    `dist_prodF_left_le_inf`, `dist_prodF_right_le_inf` (`cont.of F`)
  - `prodW`, `prodWeightedW`, `prodW_boundaryFinIdx_eq`
  - Lemma 5.1 (lines 604–620): `isHyperbolicIFSWith_prodWeightedW`,
    `isHyperbolicIFSWith_prodWeightedW_inf`, `prod_skew_bound_of_lt_div`,
    `prod_skew_bound_of_max_eq_zero`, `exists_prod_skew_weight`
  - Theorem `rbnonfs`: `prodCMap`, `prodCNormZero`, `norm_prodCMap_eq`, `norm_prodCMap_equiv`,
    `mathscrC`, `isClosed_mathscrC`, `completeSpace_mathscrC`, `mathscrT`, `isClosed_mathscrT`,
    `completeSpace_mathscrT`, `nonempty_mathscrT`

## Formalization Notes

- **Lemma 5.1 (Section 5)**: In `arXiv:2603.12890v1`, Lemma 5.1 states equality
  $\theta = \min (1 - |c_{i_1 \dots i_m}|_\infty) / \max |a_{i_1 \dots i_m}|_\infty$ in the
  hypothesis, whereas strict contractivity requires strict inequality
  $\theta < \min (1 - |c_{i_1 \dots i_m}|_\infty) / \max |a_{i_1 \dots i_m}|_\infty$ (used in
  line 619 of the proof); at equality, when the same multi-index minimizes $1 - |c|$ and
  maximizes $|a| > 0$, one gets $|c| + \theta |a| = 1$. Moreover, when $\max |a| = 0$, the
  denominator vanishes and any $\theta > 0$ yields strict contraction.
-/

@[expose] public section

namespace Papers.arxiv_2603_12890

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

section ProductSetup

/-- Boundary-index selector $\sigma(i, j) = i - 1$ for $j = 0$ and $\sigma(i, j) = i$ for
$j \ne 0$. -/
def sigmaIdx (i j : ℤ) : ℤ :=
  if j = 0 then i - 1 else i

lemma sigmaIdx_zero (i : ℤ) : sigmaIdx i 0 = i - 1 := rfl

lemma sigmaIdx_of_ne_zero (i : ℤ) {j : ℤ} (hj : j ≠ 0) : sigmaIdx i j = i := by
  dsimp [sigmaIdx]
  split_ifs with h
  · exact False.elim (hj h)
  · rfl

/-- Fin-valued boundary-index map sending $j = 0 \mapsto i$ and $j = M \mapsto i + 1$ in
$\mathrm{Fin}(M + 1)$ for $1 \le i \le M$ (represented by `0 ≤ i.1 < M`). -/
def boundaryFinIdx {M : ℕ} (hM : 0 < M) (i : Fin M) (j : Fin (M + 1))
    (hj : j = 0 ∨ j = Fin.last M) : Fin (M + 1) :=
  ⟨(sigmaIdx ((i : ℤ) + 1) (j : ℤ)).toNat, by
    rcases hj with rfl | rfl
    · simp [sigmaIdx_zero]
    · have hj_ne : ((Fin.last M : Fin (M + 1)) : ℤ) ≠ 0 := by simp [hM.ne']
      rw [sigmaIdx_of_ne_zero _ hj_ne]
      omega⟩

lemma boundaryFinIdx_zero {M : ℕ} (hM : 0 < M) (i : Fin M) :
    boundaryFinIdx hM i 0 (Or.inl rfl) = i.castSucc := by
  ext
  simp [boundaryFinIdx, sigmaIdx_zero]

lemma boundaryFinIdx_last {M : ℕ} (hM : 0 < M) (i : Fin M) :
    boundaryFinIdx hM i (Fin.last M) (Or.inr rfl) = i.succ := by
  ext
  have hj_ne : (M : ℤ) ≠ 0 := by omega
  dsimp [boundaryFinIdx]
  rw [sigmaIdx_of_ne_zero _ hj_ne]
  omega

/-- Univariate boundary join-up identity for $L_{k, i_k}$ at endpoints $j_k \in \{0, N_k\}$. -/
lemma L_boundaryFinIdx_eq {M : ℕ} (hM : 0 < M) (x : Fin (M + 1) → ℝ) (L : Fin M → ℝ → ℝ)
    (hL0 : ∀ i, L i (x 0) = x i.castSucc) (hLN : ∀ i, L i (x (Fin.last M)) = x i.succ)
    (i : Fin M) (j : Fin (M + 1)) (hj : j = 0 ∨ j = Fin.last M) :
    L i (x j) = x (boundaryFinIdx hM i j hj) := by
  rcases hj with rfl | rfl
  · rw [boundaryFinIdx_zero, hL0 i]
  · rw [boundaryFinIdx_last, hLN i]

/-- Univariate boundary join-up identity for $F_{k, i_k}$ at endpoints $j_k \in \{0, N_k\}$. -/
lemma F_boundaryFinIdx_eq {M : ℕ} (hM : 0 < M) (x y : Fin (M + 1) → ℝ)
    (F : Fin M → ℝ → ℝ → ℝ)
    (hF0 : ∀ i, F i (x 0) (y 0) = y i.castSucc)
    (hFN : ∀ i, F i (x (Fin.last M)) (y (Fin.last M)) = y i.succ)
    (i : Fin M) (j : Fin (M + 1)) (hj : j = 0 ∨ j = Fin.last M) :
    F i (x j) (y j) = y (boundaryFinIdx hM i j hj) := by
  rcases hj with rfl | rfl
  · rw [boundaryFinIdx_zero, hF0 i]
  · rw [boundaryFinIdx_last, hFN i]

/-- Product box domain $I = \prod_{k=1}^m I_k$ endowed with the Euclidean $L^2$ product metric. -/
abbrev prodDom {m : ℕ} (N : Fin m → ℕ) (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) : Type :=
  PiLp 2 (fun k : Fin m ↦ {u : ℝ // u ∈ Icc (x k 0) (x k (Fin.last (N k)))})

instance compactSpace_prodDom {m : ℕ} (N : Fin m → ℕ) (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) :
    CompactSpace (prodDom N x) :=
  (PiLp.homeomorph 2
    (fun k : Fin m ↦ {u : ℝ // u ∈ Icc (x k 0) (x k (Fin.last (N k)))})).symm.compactSpace

/-- Product horizontal contraction $L_{i_1 \dots i_m} : I \to I$. -/
def prodL {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) : prodDom N x :=
  WithLp.toLp 2 fun k ↦
    ⟨L k (idx k) (u k).1, subinterval_subset_domain (hx k) (idx k) (hLmaps k (idx k) (u k).2)⟩

@[simp, grind =]
lemma prodL_apply {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) (k : Fin m) :
    (prodL x hx L hLmaps idx u k).1 = L k (idx k) (u k).1 :=
  rfl

/-- Product vertical map $F_{i_1 \dots i_m} : I \times \mathbb{R}^m \to \mathbb{R}^m$. -/
def prodF {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦ F k (idx k) (u k).1 (v k)

@[simp, grind =]
lemma prodF_apply {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) (v : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    prodF x F idx u v k = F k (idx k) (u k).1 (v k) :=
  rfl

/-- Product skew-product IFS map $W_{i_1 \dots i_m}(u, v) = (L_{i_1 \dots i_m}(u),
F_{i_1 \dots i_m}(u, v))$ on $I \times \mathbb{R}^m$. -/
def prodW {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (idx : ∀ k : Fin m, Fin (N k)) (p : prodDom N x × EuclideanSpace ℝ (Fin m)) :
    prodDom N x × EuclideanSpace ℝ (Fin m) :=
  (prodL x hx L hLmaps idx p.1, prodF x F idx p.1 p.2)

@[simp, grind =]
lemma prodW_apply {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (idx : ∀ k : Fin m, Fin (N k)) (p : prodDom N x × EuclideanSpace ℝ (Fin m)) :
    prodW x hx L F hLmaps idx p = (prodL x hx L hLmaps idx p.1, prodF x F idx p.1 p.2) :=
  rfl

/-- Lift of `prodW` to `Dynamics.WeightedSkewProd I (EuclideanSpace ℝ (Fin m)) θ`. -/
def prodWeightedW {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (θ : ℝ) (idx : ∀ k : Fin m, Fin (N k))
    (p : Dynamics.WeightedSkewProd (prodDom N x) (EuclideanSpace ℝ (Fin m)) θ) :
    Dynamics.WeightedSkewProd (prodDom N x) (EuclideanSpace ℝ (Fin m)) θ :=
  Dynamics.WeightedSkewProd.ofProd (prodW x hx L F hLmaps idx p.toProd)

@[simp, grind =]
lemma prodWeightedW_apply {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (θ : ℝ) (idx : ∀ k : Fin m, Fin (N k))
    (p : Dynamics.WeightedSkewProd (prodDom N x) (EuclideanSpace ℝ (Fin m)) θ) :
    prodWeightedW x hx L F hLmaps θ idx p =
      Dynamics.WeightedSkewProd.ofProd (prodW x hx L F hLmaps idx p.toProd) :=
  rfl

/-- Grid vertex $(x_{1, j_1}, \dots, x_{m, j_m}) \in I$ indexed by
$j : \forall k,\, \mathrm{Fin}(N_k + 1)$. -/
def prodGridX {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (j : ∀ k : Fin m, Fin (N k + 1)) : prodDom N x :=
  WithLp.toLp 2 fun k ↦ ⟨x k (j k), mem_Icc_domain (hx k) (j k)⟩

@[simp, grind =]
lemma prodGridX_apply {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (j : ∀ k : Fin m, Fin (N k + 1)) (k : Fin m) :
    (prodGridX x hx j k).1 = x k (j k) :=
  rfl

/-- Grid value vector $(y_{1, j_1}, \dots, y_{m, j_m}) \in \mathbb{R}^m$ indexed by
$j : \forall k,\, \mathrm{Fin}(N_k + 1)$. -/
def prodGridY {m : ℕ} {N : Fin m → ℕ} (y : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (j : ∀ k : Fin m, Fin (N k + 1)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦ y k (j k)

@[simp, grind =]
lemma prodGridY_apply {m : ℕ} {N : Fin m → ℕ} (y : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (j : ∀ k : Fin m, Fin (N k + 1)) (k : Fin m) :
    prodGridY y j k = y k (j k) :=
  rfl

/-- Product join-up equation for $L_{i_1 \dots i_m}$ on boundary vertices $j_k \in \{0, N_k\}$. -/
theorem prodL_boundaryFinIdx_eq {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (idx : ∀ k : Fin m, Fin (N k)) (j : ∀ k : Fin m, Fin (N k + 1))
    (hj : ∀ k, j k = 0 ∨ j k = Fin.last (N k)) :
    prodL x hx L hLmaps idx (prodGridX x hx j) =
      prodGridX x hx (fun k ↦ boundaryFinIdx (hN k) (idx k) (j k) (hj k)) := by
  ext k
  exact L_boundaryFinIdx_eq (hN k) (x k) (L k) (hL0 k) (hLN k) (idx k) (j k) (hj k)

/-- Product join-up equation for $F_{i_1 \dots i_m}$ on boundary vertices $j_k \in \{0, N_k\}$. -/
theorem prodF_boundaryFinIdx_eq {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (idx : ∀ k : Fin m, Fin (N k)) (j : ∀ k : Fin m, Fin (N k + 1))
    (hj : ∀ k, j k = 0 ∨ j k = Fin.last (N k)) :
    prodF x F idx (prodGridX x hx j) (prodGridY y j) =
      prodGridY y (fun k ↦ boundaryFinIdx (hN k) (idx k) (j k) (hj k)) := by
  ext k
  exact F_boundaryFinIdx_eq (hN k) (x k) (y k) (F k) (hF0 k) (hFN k) (idx k) (j k) (hj k)

/-- Product join-up equation for $W_{i_1 \dots i_m}$ on boundary vertices $j_k \in \{0, N_k\}$. -/
theorem prodW_boundaryFinIdx_eq {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (idx : ∀ k : Fin m, Fin (N k)) (j : ∀ k : Fin m, Fin (N k + 1))
    (hj : ∀ k, j k = 0 ∨ j k = Fin.last (N k)) :
    prodW x hx L F hLmaps idx (prodGridX x hx j, prodGridY y j) =
      (prodGridX x hx (fun k ↦ boundaryFinIdx (hN k) (idx k) (j k) (hj k)),
       prodGridY y (fun k ↦ boundaryFinIdx (hN k) (idx k) (j k) (hj k))) :=
  Prod.ext (prodL_boundaryFinIdx_eq hN x hx L hL0 hLN hLmaps idx j hj)
    (prodF_boundaryFinIdx_eq hN x y hx F hF0 hFN idx j hj)

/-- Per-multi-index horizontal Lipschitz bound $|c_{\mathrm{idx}}|_\infty = \max_k c_{k, i_k}$. -/
def prodBranchC {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (c : ∀ k : Fin m, Fin (N k) → ℝ) (idx : ∀ k : Fin m, Fin (N k)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦ c k (idx k)

/-- Per-multi-index horizontal-to-vertical Lipschitz bound
$|a_{\mathrm{idx}}|_\infty = \max_k |a_{k, i_k}|$. -/
def prodBranchA {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (a : ∀ k : Fin m, Fin (N k) → ℝ) (idx : ∀ k : Fin m, Fin (N k)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦ |a k (idx k)|

/-- Per-multi-index vertical Lipschitz bound
$|b_{\mathrm{idx}}|_\infty = \max_k |b_{k, i_k}|$. -/
def prodBranchB {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (b : ∀ k : Fin m, Fin (N k) → ℝ) (idx : ∀ k : Fin m, Fin (N k)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦ |b k (idx k)|

/-- Global horizontal supremum $|c|_\infty = \max_{k, i_k} c_{k, i_k}$. -/
def prodCInf {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (c : ∀ k : Fin m, Fin (N k) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦
    Finset.univ.sup' ⟨⟨0, hN k⟩, Finset.mem_univ _⟩ fun i : Fin (N k) ↦ c k i

/-- Global horizontal-to-vertical supremum $|a|_\infty = \max_{k, i_k} |a_{k, i_k}|$. -/
def prodAInf {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (a : ∀ k : Fin m, Fin (N k) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦
    Finset.univ.sup' ⟨⟨0, hN k⟩, Finset.mem_univ _⟩ fun i : Fin (N k) ↦ |a k i|

/-- Global vertical supremum $|b|_\infty = \max_{k, i_k} |b_{k, i_k}|$. -/
def prodBInf {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (b : ∀ k : Fin m, Fin (N k) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦
    Finset.univ.sup' ⟨⟨0, hN k⟩, Finset.mem_univ _⟩ fun i : Fin (N k) ↦ |b k i|

lemma prodBranchC_nonneg {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    {c : ∀ k : Fin m, Fin (N k) → ℝ} (hc0 : ∀ k i, 0 ≤ c k i)
    (idx : ∀ k : Fin m, Fin (N k)) : 0 ≤ prodBranchC c idx :=
  (hc0 0 (idx 0)).trans
    (Finset.le_sup' (fun k : Fin m ↦ c k (idx k)) (Finset.mem_univ 0))

lemma prodBranchC_lt_one {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    {c : ∀ k : Fin m, Fin (N k) → ℝ} (hc1 : ∀ k i, c k i < 1)
    (idx : ∀ k : Fin m, Fin (N k)) : prodBranchC c idx < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ hc1 k (idx k)

lemma prodBranchA_nonneg {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (a : ∀ k : Fin m, Fin (N k) → ℝ) (idx : ∀ k : Fin m, Fin (N k)) :
    0 ≤ prodBranchA a idx :=
  (abs_nonneg (a 0 (idx 0))).trans
    (Finset.le_sup' (fun k : Fin m ↦ |a k (idx k)|) (Finset.mem_univ 0))

lemma prodBranchB_nonneg {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (b : ∀ k : Fin m, Fin (N k) → ℝ) (idx : ∀ k : Fin m, Fin (N k)) :
    0 ≤ prodBranchB b idx :=
  (abs_nonneg (b 0 (idx 0))).trans
    (Finset.le_sup' (fun k : Fin m ↦ |b k (idx k)|) (Finset.mem_univ 0))

lemma prodBranchB_lt_one {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    {b : ∀ k : Fin m, Fin (N k) → ℝ} (hb1 : ∀ k i, |b k i| < 1)
    (idx : ∀ k : Fin m, Fin (N k)) : prodBranchB b idx < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ hb1 k (idx k)

lemma prodBranchC_le_inf {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (c : ∀ k : Fin m, Fin (N k) → ℝ) (idx : ∀ k : Fin m, Fin (N k)) :
    prodBranchC c idx ≤ prodCInf hN c :=
  Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
    (Finset.le_sup' (fun i : Fin (N k) ↦ c k i) (Finset.mem_univ (idx k))).trans
      (Finset.le_sup' (fun j : Fin m ↦
        Finset.univ.sup' ⟨⟨0, hN j⟩, Finset.mem_univ _⟩ fun i : Fin (N j) ↦ c j i)
        (Finset.mem_univ k))

lemma prodBranchA_le_inf {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (a : ∀ k : Fin m, Fin (N k) → ℝ) (idx : ∀ k : Fin m, Fin (N k)) :
    prodBranchA a idx ≤ prodAInf hN a :=
  Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
    (Finset.le_sup' (fun i : Fin (N k) ↦ |a k i|) (Finset.mem_univ (idx k))).trans
      (Finset.le_sup' (fun j : Fin m ↦
        Finset.univ.sup' ⟨⟨0, hN j⟩, Finset.mem_univ _⟩ fun i : Fin (N j) ↦ |a j i|)
        (Finset.mem_univ k))

lemma prodBranchB_le_inf {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (b : ∀ k : Fin m, Fin (N k) → ℝ) (idx : ∀ k : Fin m, Fin (N k)) :
    prodBranchB b idx ≤ prodBInf hN b :=
  Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦
    (Finset.le_sup' (fun i : Fin (N k) ↦ |b k i|) (Finset.mem_univ (idx k))).trans
      (Finset.le_sup' (fun j : Fin m ↦
        Finset.univ.sup' ⟨⟨0, hN j⟩, Finset.mem_univ _⟩ fun i : Fin (N j) ↦ |b j i|)
        (Finset.mem_univ k))

lemma prodCInf_nonneg {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    {c : ∀ k : Fin m, Fin (N k) → ℝ} (hc0 : ∀ k i, 0 ≤ c k i) : 0 ≤ prodCInf hN c :=
  (prodBranchC_nonneg hc0 fun k ↦ ⟨0, hN k⟩).trans (prodBranchC_le_inf hN c _)

lemma prodAInf_nonneg {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (a : ∀ k : Fin m, Fin (N k) → ℝ) : 0 ≤ prodAInf hN a :=
  (prodBranchA_nonneg a fun k ↦ ⟨0, hN k⟩).trans (prodBranchA_le_inf hN a _)

lemma prodBInf_nonneg {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (b : ∀ k : Fin m, Fin (N k) → ℝ) : 0 ≤ prodBInf hN b :=
  (prodBranchB_nonneg b fun k ↦ ⟨0, hN k⟩).trans (prodBranchB_le_inf hN b _)

lemma prodBInf_lt_one {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    {b : ∀ k : Fin m, Fin (N k) → ℝ} (hb1 : ∀ k i, |b k i| < 1) : prodBInf hN b < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦
    (Finset.sup'_lt_iff ⟨⟨0, hN k⟩, Finset.mem_univ _⟩).mpr fun i _ ↦ hb1 k i

lemma prodCInf_lt_one {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    {c : ∀ k : Fin m, Fin (N k) → ℝ} (hc1 : ∀ k i, c k i < 1) : prodCInf hN c < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦
    (Finset.sup'_lt_iff ⟨⟨0, hN k⟩, Finset.mem_univ _⟩).mpr fun i _ ↦ hc1 k i

lemma piLp_two_dist_le_mul {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ k, PseudoMetricSpace (α k)] [∀ k, PseudoMetricSpace (β k)]
    {p q : PiLp 2 α} {u v : PiLp 2 β} {M : ℝ} (hM : 0 ≤ M)
    (hcoord : ∀ k, dist (p k) (q k) ≤ M * dist (u k) (v k)) :
    dist p q ≤ M * dist u v := by
  rw [PiLp.dist_eq_sum (by norm_num), PiLp.dist_eq_sum (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [← mul_pow]
  have hpq : 0 ≤ dist (p k) (q k) := dist_nonneg
  have huv : 0 ≤ dist (u k) (v k) := dist_nonneg
  exact sq_le_sq' (by nlinarith) (hcoord k)

/-- Per-branch Euclidean Lipschitz bound on $L_{i_1 \dots i_m}$. -/
theorem dist_prodL_le {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (c : ∀ k : Fin m, Fin (N k) → ℝ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLlip : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))),
      ∀ v ∈ Icc (x k 0) (x k (Fin.last (N k))), |L k i u - L k i v| ≤ c k i * |u - v|)
    (hc0 : ∀ k i, 0 ≤ c k i) (idx : ∀ k : Fin m, Fin (N k)) (u u' : prodDom N x) :
    dist (prodL x hx L hLmaps idx u) (prodL x hx L hLmaps idx u') ≤
      prodBranchC c idx * dist u u' := by
  refine piLp_two_dist_le_mul (prodBranchC_nonneg hc0 idx) fun k ↦ ?_
  change |L k (idx k) (u k).1 - L k (idx k) (u' k).1| ≤ prodBranchC c idx * |(u k).1 - (u' k).1|
  refine (hLlip k (idx k) (u k).1 (u k).2 (u' k).1 (u' k).2).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.le_sup' (fun j : Fin m ↦ c j (idx j)) (Finset.mem_univ k)) (abs_nonneg _)

/-- Global Euclidean Lipschitz bound $\|L_{i_1 \dots i_m}(\vec{x}) -
L_{i_1 \dots i_m}(\vec{x}')\|_2 \le |c|_\infty \|\vec{x} - \vec{x}'\|_2$. -/
theorem dist_prodL_le_inf {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (c : ∀ k : Fin m, Fin (N k) → ℝ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLlip : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))),
      ∀ v ∈ Icc (x k 0) (x k (Fin.last (N k))), |L k i u - L k i v| ≤ c k i * |u - v|)
    (hc0 : ∀ k i, 0 ≤ c k i) (idx : ∀ k : Fin m, Fin (N k)) (u u' : prodDom N x) :
    dist (prodL x hx L hLmaps idx u) (prodL x hx L hLmaps idx u') ≤
      prodCInf hN c * dist u u' :=
  (dist_prodL_le x hx L c hLmaps hLlip hc0 idx u u').trans
    (mul_le_mul_of_nonneg_right (prodBranchC_le_inf hN c idx) dist_nonneg)

/-- Per-branch horizontal Euclidean Lipschitz bound on $F_{i_1 \dots i_m}$. -/
theorem dist_prodF_left_le {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (a : ∀ k : Fin m, Fin (N k) → ℝ)
    (hFlip1 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))),
      ∀ u' ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z : ℝ,
      |F k i u z - F k i u' z| ≤ |a k i| * |u - u'|)
    (idx : ∀ k : Fin m, Fin (N k)) (u u' : prodDom N x) (v : EuclideanSpace ℝ (Fin m)) :
    dist (prodF x F idx u v) (prodF x F idx u' v) ≤ prodBranchA a idx * dist u u' := by
  refine piLp_two_dist_le_mul (prodBranchA_nonneg a idx) fun k ↦ ?_
  change |F k (idx k) (u k).1 (v k) - F k (idx k) (u' k).1 (v k)| ≤
    prodBranchA a idx * |(u k).1 - (u' k).1|
  refine (hFlip1 k (idx k) (u k).1 (u k).2 (u' k).1 (u' k).2 (v k)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.le_sup' (fun j : Fin m ↦ |a j (idx j)|) (Finset.mem_univ k)) (abs_nonneg _)

/-- Global horizontal Euclidean Lipschitz bound $\|F_{i_1 \dots i_m}(\vec{x}, \vec{y}) -
F_{i_1 \dots i_m}(\vec{x}', \vec{y})\|_2 \le |a|_\infty \|\vec{x} - \vec{x}'\|_2$. -/
theorem dist_prodF_left_le_inf {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (a : ∀ k : Fin m, Fin (N k) → ℝ)
    (hFlip1 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))),
      ∀ u' ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z : ℝ,
      |F k i u z - F k i u' z| ≤ |a k i| * |u - u'|)
    (idx : ∀ k : Fin m, Fin (N k)) (u u' : prodDom N x) (v : EuclideanSpace ℝ (Fin m)) :
    dist (prodF x F idx u v) (prodF x F idx u' v) ≤ prodAInf hN a * dist u u' :=
  (dist_prodF_left_le x F a hFlip1 idx u u' v).trans
    (mul_le_mul_of_nonneg_right (prodBranchA_le_inf hN a idx) dist_nonneg)

/-- Per-branch vertical Euclidean Lipschitz bound on $F_{i_1 \dots i_m}$. -/
theorem dist_prodF_right_le {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) (v v' : EuclideanSpace ℝ (Fin m)) :
    dist (prodF x F idx u v) (prodF x F idx u v') ≤ prodBranchB b idx * dist v v' := by
  refine piLp_two_dist_le_mul (prodBranchB_nonneg b idx) fun k ↦ ?_
  change |F k (idx k) (u k).1 (v k) - F k (idx k) (u k).1 (v' k)| ≤
    prodBranchB b idx * |v k - v' k|
  refine (hFlip2 k (idx k) (u k).1 (u k).2 (v k) (v' k)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.le_sup' (fun j : Fin m ↦ |b j (idx j)|) (Finset.mem_univ k)) (abs_nonneg _)

/-- Global vertical Euclidean Lipschitz bound $\|F_{i_1 \dots i_m}(\vec{x}, \vec{y}) -
F_{i_1 \dots i_m}(\vec{x}, \vec{y}')\|_2 \le |b|_\infty \|\vec{y} - \vec{y}'\|_2$. -/
theorem dist_prodF_right_le_inf {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) (v v' : EuclideanSpace ℝ (Fin m)) :
    dist (prodF x F idx u v) (prodF x F idx u v') ≤ prodBInf hN b * dist v v' :=
  (dist_prodF_right_le x F b hFlip2 idx u v v').trans
    (mul_le_mul_of_nonneg_right (prodBranchB_le_inf hN b idx) dist_nonneg)

/-- Product weight-selection helper when $\max_{\mathrm{idx}} |a_{\mathrm{idx}}|_\infty > 0$: any
$0 < \theta < \min_{\mathrm{idx}} (1 - |c_{\mathrm{idx}}|_\infty) /
\max_{\mathrm{idx}} |a_{\mathrm{idx}}|_\infty$ satisfies
$|c_{\mathrm{idx}}|_\infty + \theta |a_{\mathrm{idx}}|_\infty < 1$ for all multi-indices. -/
lemma prod_skew_bound_of_lt_div {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    [Nonempty (∀ k : Fin m, Fin (N k))] {c a : ∀ k : Fin m, Fin (N k) → ℝ} {θ : ℝ}
    (ha_pos : 0 < Finset.univ.sup' Finset.univ_nonempty (fun idx ↦ prodBranchA a idx))
    (hθ_pos : 0 < θ)
    (hθ_lt : θ <
      Finset.univ.inf' Finset.univ_nonempty (fun idx ↦ 1 - prodBranchC c idx) /
      Finset.univ.sup' Finset.univ_nonempty (fun idx ↦ prodBranchA a idx)) :
    ∀ idx : ∀ k : Fin m, Fin (N k), prodBranchC c idx + θ * prodBranchA a idx < 1 := by
  intro idx
  have ha : prodBranchA a idx ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ prodBranchA a j) :=
    Finset.le_sup' (fun j ↦ prodBranchA a j) (Finset.mem_univ idx)
  have hc : Finset.univ.inf' Finset.univ_nonempty (fun j ↦ 1 - prodBranchC c j) ≤
      1 - prodBranchC c idx :=
    Finset.inf'_le (fun j ↦ 1 - prodBranchC c j) (Finset.mem_univ idx)
  have hmul1 : θ * prodBranchA a idx ≤
      θ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ prodBranchA a j) :=
    mul_le_mul_of_nonneg_left ha hθ_pos.le
  have hmul2 : θ * Finset.univ.sup' Finset.univ_nonempty (fun j ↦ prodBranchA a j) <
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ 1 - prodBranchC c j) :=
    (lt_div_iff₀ ha_pos).mp hθ_lt
  linarith

/-- Product weight-selection helper when $\max_{\mathrm{idx}} |a_{\mathrm{idx}}|_\infty = 0$: any
$\theta > 0$ satisfies $|c_{\mathrm{idx}}|_\infty + \theta |a_{\mathrm{idx}}|_\infty < 1$. -/
lemma prod_skew_bound_of_max_eq_zero {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    [Nonempty (∀ k : Fin m, Fin (N k))] {c a : ∀ k : Fin m, Fin (N k) → ℝ}
    (hc1 : ∀ k i, c k i < 1)
    (ha_zero : Finset.univ.sup' Finset.univ_nonempty (fun idx ↦ prodBranchA a idx) = 0)
    (θ : ℝ) :
    ∀ idx : ∀ k : Fin m, Fin (N k), prodBranchC c idx + θ * prodBranchA a idx < 1 := by
  intro idx
  have ha_le : prodBranchA a idx ≤ 0 :=
    ha_zero ▸ Finset.le_sup' (fun j ↦ prodBranchA a j) (Finset.mem_univ idx)
  have ha : prodBranchA a idx = 0 := le_antisymm ha_le (prodBranchA_nonneg a idx)
  rw [ha, mul_zero, add_zero]
  exact prodBranchC_lt_one hc1 idx

/-- Existence of a positive weight $\theta > 0$ satisfying $|c|_\infty + \theta |a|_\infty < 1$
and hence $\forall \mathrm{idx},\, |c_{\mathrm{idx}}|_\infty + \theta |a_{\mathrm{idx}}|_\infty <
1$. -/
lemma exists_prod_skew_weight {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    {c a : ∀ k : Fin m, Fin (N k) → ℝ} (hc1 : ∀ k i, c k i < 1) :
    ∃ θ : ℝ, 0 < θ ∧ prodCInf hN c + θ * prodAInf hN a < 1 := by
  have hc_pos : 0 < 1 - prodCInf hN c := sub_pos.mpr (prodCInf_lt_one hN hc1)
  have ha_nonneg : 0 ≤ prodAInf hN a := prodAInf_nonneg hN a
  refine ⟨(1 - prodCInf hN c) / (2 * (prodAInf hN a + 1)), by positivity, ?_⟩
  have hstep : (1 - prodCInf hN c) / (2 * (prodAInf hN a + 1)) * prodAInf hN a <
      1 - prodCInf hN c := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Hyperbolicity of the product skew-product IFS on
`Dynamics.WeightedSkewProd I (EuclideanSpace ℝ (Fin m)) θ` for any $\theta > 0$ with
$\forall \mathrm{idx},\, |c_{\mathrm{idx}}|_\infty + \theta |a_{\mathrm{idx}}|_\infty < 1$, with
contractivity factor $s = \max(a, b) < 1$. -/
theorem isHyperbolicIFSWith_prodWeightedW {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    [Nonempty (∀ k : Fin m, Fin (N k))]
    {x : ∀ k : Fin m, Fin (N k + 1) → ℝ} (hx : ∀ k, StrictMono (x k))
    {L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ} {c : ∀ k : Fin m, Fin (N k) → ℝ}
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLlip : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))),
      ∀ v ∈ Icc (x k 0) (x k (Fin.last (N k))), |L k i u - L k i v| ≤ c k i * |u - v|)
    (hc0 : ∀ k i, 0 ≤ c k i)
    {F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ} {a b : ∀ k : Fin m, Fin (N k) → ℝ}
    (hFlip1 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))),
      ∀ u' ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z : ℝ,
      |F k i u z - F k i u' z| ≤ |a k i| * |u - u'|)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1)
    {θ : ℝ} [Fact (0 < θ)]
    (hθ : ∀ idx : ∀ k : Fin m, Fin (N k), prodBranchC c idx + θ * prodBranchA a idx < 1) :
    Dynamics.IsHyperbolicIFSWith
      ⟨max (Finset.univ.sup' Finset.univ_nonempty
              (fun idx ↦ prodBranchC c idx + θ * prodBranchA a idx))
           (Finset.univ.sup' Finset.univ_nonempty (fun idx ↦ prodBranchB b idx)),
        le_trans (prodBranchB_nonneg b (Classical.arbitrary _))
          (le_trans (Finset.le_sup' (fun idx ↦ prodBranchB b idx) (Finset.mem_univ _))
            (le_max_right _ _))⟩
      (prodWeightedW x hx L F hLmaps θ) := by
  set aFac := Finset.univ.sup' Finset.univ_nonempty
    (fun idx ↦ prodBranchC c idx + θ * prodBranchA a idx)
  set bFac := Finset.univ.sup' Finset.univ_nonempty (fun idx ↦ prodBranchB b idx)
  have haFac_lt : aFac < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun idx _ ↦ hθ idx
  have hbFac_lt : bFac < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun idx _ ↦ prodBranchB_lt_one hb1 idx
  have hs_nonneg : 0 ≤ max aFac bFac :=
    le_trans (prodBranchB_nonneg b (Classical.arbitrary _))
      (le_trans (Finset.le_sup' (fun idx ↦ prodBranchB b idx) (Finset.mem_univ _))
        (le_max_right _ _))
  refine ⟨Subtype.mk_lt_mk.mpr (max_lt haFac_lt hbFac_lt), fun idx ↦ ?_⟩
  have hcw := Dynamics.WeightedSkewProd.contractingWith_skewCoupling
    (X := prodDom N x) (Y := EuclideanSpace ℝ (Fin m))
    (L := prodL x hx L hLmaps idx) (F := prodF x F idx)
    (c := prodBranchC c idx) (α := prodBranchB b idx) (θ := θ) (K := prodBranchA a idx)
    (hθ idx) (by rw [abs_of_nonneg (prodBranchB_nonneg b idx)]; exact prodBranchB_lt_one hb1 idx)
    (dist_prodL_le x hx L c hLmaps hLlip hc0 idx)
    (fun u₁ u₂ z₁ z₂ ↦ by
      rw [abs_of_nonneg (prodBranchB_nonneg b idx)]
      calc dist (prodF x F idx u₁ z₁) (prodF x F idx u₂ z₂)
          ≤ dist (prodF x F idx u₁ z₁) (prodF x F idx u₁ z₂) +
            dist (prodF x F idx u₁ z₂) (prodF x F idx u₂ z₂) := dist_triangle _ _ _
        _ ≤ prodBranchB b idx * dist z₁ z₂ + prodBranchA a idx * dist u₁ u₂ :=
            add_le_add (dist_prodF_right_le x F b hFlip2 idx u₁ z₁ z₂)
              (dist_prodF_left_le x F a hFlip1 idx u₁ u₂ z₂))
  have hle : (⟨Dynamics.skewContractionFactor
      (prodBranchC c idx) (prodBranchB b idx) θ (prodBranchA a idx),
      Dynamics.skewContractionFactor_nonneg
        (prodBranchC c idx) (prodBranchB b idx) θ (prodBranchA a idx)⟩ : ℝ≥0) ≤
      ⟨max aFac bFac, hs_nonneg⟩ := by
    rw [Subtype.mk_le_mk, Dynamics.skewContractionFactor_apply,
      abs_of_nonneg (prodBranchB_nonneg b idx)]
    exact max_le
      ((Finset.le_sup' (fun j ↦ prodBranchC c j + θ * prodBranchA a j) (Finset.mem_univ idx)).trans
        (le_max_left _ _))
      ((Finset.le_sup' (fun j ↦ prodBranchB b j) (Finset.mem_univ idx)).trans
        (le_max_right _ _))
  exact (hcw.2.weaken hle : LipschitzWith ⟨max aFac bFac, hs_nonneg⟩
    (prodWeightedW x hx L F hLmaps θ idx))

/-- Global supremum version of weighted skew-product hyperbolicity on
`Dynamics.WeightedSkewProd I (EuclideanSpace ℝ (Fin m)) θ` when $|c|_\infty + \theta |a|_\infty <
1$. -/
theorem isHyperbolicIFSWith_prodWeightedW_inf {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (hN : ∀ k, 0 < N k) {x : ∀ k : Fin m, Fin (N k + 1) → ℝ} (hx : ∀ k, StrictMono (x k))
    {L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ} {c : ∀ k : Fin m, Fin (N k) → ℝ}
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLlip : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))),
      ∀ v ∈ Icc (x k 0) (x k (Fin.last (N k))), |L k i u - L k i v| ≤ c k i * |u - v|)
    (hc0 : ∀ k i, 0 ≤ c k i)
    {F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ} {a b : ∀ k : Fin m, Fin (N k) → ℝ}
    (hFlip1 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))),
      ∀ u' ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z : ℝ,
      |F k i u z - F k i u' z| ≤ |a k i| * |u - u'|)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) {θ : ℝ} [Fact (0 < θ)]
    (hθ : prodCInf hN c + θ * prodAInf hN a < 1) :
    Dynamics.IsHyperbolicIFSWith
      ⟨max (prodCInf hN c + θ * prodAInf hN a) (prodBInf hN b),
        (prodBInf_nonneg hN b).trans (le_max_right _ _)⟩
      (prodWeightedW x hx L F hLmaps θ) := by
  have hs_nonneg : 0 ≤ max (prodCInf hN c + θ * prodAInf hN a) (prodBInf hN b) :=
    (prodBInf_nonneg hN b).trans (le_max_right _ _)
  refine ⟨Subtype.mk_lt_mk.mpr (max_lt hθ (prodBInf_lt_one hN hb1)), fun idx ↦ ?_⟩
  have hcw := Dynamics.WeightedSkewProd.contractingWith_skewCoupling
    (X := prodDom N x) (Y := EuclideanSpace ℝ (Fin m))
    (L := prodL x hx L hLmaps idx) (F := prodF x F idx)
    (c := prodCInf hN c) (α := prodBInf hN b) (θ := θ) (K := prodAInf hN a)
    hθ (by rw [abs_of_nonneg (prodBInf_nonneg hN b)]; exact prodBInf_lt_one hN hb1)
    (dist_prodL_le_inf hN x hx L c hLmaps hLlip hc0 idx)
    (fun u₁ u₂ z₁ z₂ ↦ by
      rw [abs_of_nonneg (prodBInf_nonneg hN b)]
      calc dist (prodF x F idx u₁ z₁) (prodF x F idx u₂ z₂)
          ≤ dist (prodF x F idx u₁ z₁) (prodF x F idx u₁ z₂) +
            dist (prodF x F idx u₁ z₂) (prodF x F idx u₂ z₂) := dist_triangle _ _ _
        _ ≤ prodBInf hN b * dist z₁ z₂ + prodAInf hN a * dist u₁ u₂ :=
            add_le_add (dist_prodF_right_le_inf hN x F b hFlip2 idx u₁ z₁ z₂)
              (dist_prodF_left_le_inf hN x F a hFlip1 idx u₁ u₂ z₂))
  have hle : (⟨Dynamics.skewContractionFactor
      (prodCInf hN c) (prodBInf hN b) θ (prodAInf hN a),
      Dynamics.skewContractionFactor_nonneg
        (prodCInf hN c) (prodBInf hN b) θ (prodAInf hN a)⟩ : ℝ≥0) ≤
      ⟨max (prodCInf hN c + θ * prodAInf hN a) (prodBInf hN b), hs_nonneg⟩ := by
    rw [Subtype.mk_le_mk, Dynamics.skewContractionFactor_apply,
      abs_of_nonneg (prodBInf_nonneg hN b)]
  exact (hcw.2.weaken hle :
    LipschitzWith ⟨max (prodCInf hN c + θ * prodAInf hN a) (prodBInf hN b), hs_nonneg⟩
      (prodWeightedW x hx L F hLmaps θ idx))

/-- Cartesian product continuous map $(f_1 \times \dots \times f_m)(u_1, \dots, u_m) =
(f_1(u_1), \dots, f_m(u_m))$ from $I$ into $\mathbb{R}^m$. -/
def prodCMap {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (f : ∀ k : Fin m, C(Icc (x k 0) (x k (Fin.last (N k))), ℝ)) :
    C(prodDom N x, EuclideanSpace ℝ (Fin m)) where
  toFun u := WithLp.toLp 2 fun k ↦ f k (u k)
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
      (continuous_pi fun k ↦ (f k).continuous.comp (PiLp.continuous_apply 2 _ k))

@[simp, grind =]
lemma prodCMap_apply {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (f : ∀ k : Fin m, C(Icc (x k 0) (x k (Fin.last (N k))), ℝ))
    (u : prodDom N x) (k : Fin m) :
    prodCMap x f u k = f k (u k) :=
  rfl

lemma prodCMap_sub {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (f g : ∀ k : Fin m, C(Icc (x k 0) (x k (Fin.last (N k))), ℝ)) :
    prodCMap x f - prodCMap x g = prodCMap x (fun k ↦ f k - g k) := by
  ext u k
  simp

/-- Auxiliary product norm $\|f_1 \times \dots \times f_m\|_0 = \bigl(\sum_{k=1}^m
\|f_k\|_\infty^2\bigr)^{1/2}$. -/
noncomputable def prodCNormZero {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (f : ∀ k : Fin m, C(Icc (x k 0) (x k (Fin.last (N k))), ℝ)) : ℝ :=
  Real.sqrt (∑ k : Fin m, ‖f k‖ ^ 2)

private lemma norm_prodCMap_eq_of_nonempty {m : ℕ} {N : Fin m → ℕ}
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) [Nonempty (prodDom N x)]
    (f : ∀ k : Fin m, C(Icc (x k 0) (x k (Fin.last (N k))), ℝ)) :
    ‖prodCMap x f‖ = prodCNormZero x f := by
  let ⟨u₀⟩ := ‹Nonempty (prodDom N x)›
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun u ↦ ?_
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [prodCMap_apply]
    exact sq_le_sq' (by linarith [norm_nonneg (f k (u k)), norm_nonneg (f k)])
      ((f k).norm_coe_le_norm (u k))
  · have hex : ∀ k : Fin m, ∃ u ∈ univ, IsMaxOn (fun t ↦ ‖f k t‖) univ u := fun k ↦
      isCompact_univ.exists_isMaxOn ⟨u₀ k, mem_univ _⟩
        (f k).continuous.norm.continuousOn
    choose u _ hu using hex
    let uProd : prodDom N x := WithLp.toLp 2 u
    have hle_k : ∀ k : Fin m, ‖f k‖ ^ 2 ≤ ‖f k (u k)‖ ^ 2 := fun k ↦ by
      have hnorm : ‖f k‖ ≤ ‖f k (u k)‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ hu k (mem_univ t)
      exact sq_le_sq' (by linarith [norm_nonneg (f k), norm_nonneg (f k (u k))]) hnorm
    calc prodCNormZero x f
        ≤ Real.sqrt (∑ k : Fin m, ‖f k (u k)‖ ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ hle_k k)
      _ = ‖prodCMap x f uProd‖ := by rw [PiLp.norm_eq_of_L2]; rfl
      _ ≤ ‖prodCMap x f‖ := (prodCMap x f).norm_coe_le_norm uProd

/-- Exact equality $\|f_1 \times \dots \times f_m\|_\infty = \|f_1 \times \dots \times f_m\|_0$
on the Cartesian product domain $I = \prod_{k=1}^m I_k$. -/
theorem norm_prodCMap_eq {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k))
    (f : ∀ k : Fin m, C(Icc (x k 0) (x k (Fin.last (N k))), ℝ)) :
    ‖prodCMap x f‖ = prodCNormZero x f := by
  let _ : Nonempty (prodDom N x) := ⟨prodGridX x hx (fun _ ↦ 0)⟩
  exact norm_prodCMap_eq_of_nonempty x f

/-- Equivalence of $\|\cdot\|_\infty$ and $\|\cdot\|_0$ on $\mathscr{C}$:
$\frac{1}{\sqrt{m}} \|f_1 \times \dots \times f_m\|_0 \le \|f_1 \times \dots \times f_m\|_\infty
\le \|f_1 \times \dots \times f_m\|_0$. -/
theorem norm_prodCMap_equiv {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (f : ∀ k : Fin m, C(Icc (x k 0) (x k (Fin.last (N k))), ℝ)) :
    (1 / Real.sqrt m) * prodCNormZero x f ≤ ‖prodCMap x f‖ ∧
      ‖prodCMap x f‖ ≤ prodCNormZero x f := by
  rw [norm_prodCMap_eq x hx f]
  refine ⟨?_, le_rfl⟩
  have h1 : (1 : ℝ) ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos m)
  rw [one_div_mul_eq_div]
  exact div_le_self (Real.sqrt_nonneg _) h1

/-- Product function subspace $\mathscr{C} = \{f_1 \times \dots \times f_m : f_k \in C(I_k)\}$
in $C(I, \mathbb{R}^m)$. -/
def mathscrC {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) :
    Set C(prodDom N x, EuclideanSpace ℝ (Fin m)) :=
  range (prodCMap x)

/-- $\mathscr{C}$ is closed in $C(I, \mathbb{R}^m)$. -/
theorem isClosed_mathscrC {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    [Nonempty (prodDom N x)] :
    IsClosed (mathscrC x) := by
  have hcomp : ∀ k : Fin m, CompleteSpace C(Icc (x k 0) (x k (Fin.last (N k))), ℝ) := fun k ↦
    (ContinuousMap.isometryEquivBoundedOfCompact _ ℝ).completeSpace_iff.mpr inferInstance
  let Φ : PiLp 2 (fun k : Fin m ↦ C(Icc (x k 0) (x k (Fin.last (N k))), ℝ)) →
      C(prodDom N x, EuclideanSpace ℝ (Fin m)) :=
    fun f ↦ prodCMap x (WithLp.ofLp f)
  have hiso : Isometry Φ := Isometry.of_dist_eq fun f g ↦ by
    change dist (prodCMap x (WithLp.ofLp f)) (prodCMap x (WithLp.ofLp g)) = dist f g
    rw [dist_eq_norm, prodCMap_sub, norm_prodCMap_eq_of_nonempty x, prodCNormZero,
      dist_eq_norm, PiLp.norm_eq_of_L2]
    rfl
  have hrange : range Φ = mathscrC x := by
    ext g
    simp only [mathscrC, mem_range, Φ]
    exact ⟨fun ⟨f, hf⟩ ↦ ⟨WithLp.ofLp f, hf⟩, fun ⟨f, hf⟩ ↦ ⟨WithLp.toLp 2 f, hf⟩⟩
  rw [← hrange]
  exact hiso.isUniformInducing.isComplete_range.isClosed

/-- $\mathscr{C}$ is a complete metric space. -/
instance completeSpace_mathscrC {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    [Nonempty (prodDom N x)] :
    CompleteSpace (mathscrC x) := by
  have hcomp : CompleteSpace C(prodDom N x, EuclideanSpace ℝ (Fin m)) :=
    (ContinuousMap.isometryEquivBoundedOfCompact _ _).completeSpace_iff.mpr inferInstance
  exact (isClosed_mathscrC x).completeSpace_coe

/-- Interpolation subspace $\mathscr{T} = \{f_1 \times \dots \times f_m :
f_k \in C_{y_{k, 0}, y_{k, N_k}}[I_k]\}$ of $\mathscr{C}$. -/
def mathscrT {m : ℕ} {N : Fin m → ℕ} (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) :
    Set C(prodDom N x, EuclideanSpace ℝ (Fin m)) :=
  {g | ∃ f : ∀ k : Fin m, univariateInterpSpace (x k) (y k) (hx k),
    g = prodCMap x (fun k ↦ (f k).1)}

/-- Characterization of $\mathscr{T}$ as the intersection of $\mathscr{C}$ with the endpoint
constraints at $(x_{1, 0}, \dots, x_{m, 0})$ and $(x_{1, N_1}, \dots, x_{m, N_m})$. -/
theorem mathscrT_eq_inter {m : ℕ} {N : Fin m → ℕ} (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) :
    mathscrT x y hx = mathscrC x ∩
      ({g | ∀ k : Fin m, g (prodGridX x hx (fun _ ↦ 0)) k = y k 0} ∩
       {g | ∀ k : Fin m,
         g (prodGridX x hx (fun k ↦ Fin.last (N k))) k = y k (Fin.last (N k))}) := by
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨⟨fun k ↦ (f k).1, rfl⟩, fun k ↦ (f k).2.1, fun k ↦ (f k).2.2⟩
  · rintro ⟨⟨f, rfl⟩, h0, hN⟩
    exact ⟨fun k ↦ ⟨f k, h0 k, hN k⟩, rfl⟩

/-- $\mathscr{T}$ is closed in $C(I, \mathbb{R}^m)$. -/
theorem isClosed_mathscrT {m : ℕ} {N : Fin m → ℕ} (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) :
    IsClosed (mathscrT x y hx) := by
  let _ : Nonempty (prodDom N x) := ⟨prodGridX x hx (fun _ ↦ 0)⟩
  rw [mathscrT_eq_inter x y hx]
  refine (isClosed_mathscrC x).inter (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦
      isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).comp
        (continuous_eval_const _)) continuous_const
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun k ↦
      isClosed_eq ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) k).comp
        (continuous_eval_const _)) continuous_const

/-- $\mathscr{T}$ is a complete metric space. -/
instance completeSpace_mathscrT {m : ℕ} {N : Fin m → ℕ} (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) :
    CompleteSpace (mathscrT x y hx) := by
  have hcomp : CompleteSpace C(prodDom N x, EuclideanSpace ℝ (Fin m)) :=
    (ContinuousMap.isometryEquivBoundedOfCompact _ _).completeSpace_iff.mpr inferInstance
  exact (isClosed_mathscrT x y hx).completeSpace_coe

/-- $\mathscr{T}$ is nonempty when $N_k \ge 1$ for all $k$. -/
theorem nonempty_mathscrT {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k)) :
    Nonempty (mathscrT x y hx) := by
  have hf : ∀ k : Fin m, Nonempty (univariateInterpSpace (x k) (y k) (hx k)) := fun k ↦ by
    let : NeZero (N k) := ⟨(hN k).ne'⟩
    exact nonempty_univariateInterpSpace (x k) (y k) (hx k)
  exact ⟨⟨prodCMap x (fun k ↦ (Classical.choice (hf k)).1),
    ⟨fun k ↦ Classical.choice (hf k), rfl⟩⟩⟩

end ProductSetup

end Papers.arxiv_2603_12890
