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
public import PaperLib.Dynamics.IteratedFunctionSystem.WeightedSkewProd
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2603_12890.ProductSetup
public import Papers.arxiv_2603_12890.UnivariateNonlinearFIF

import TauCeti.Data.Fin.Basic

/-!
# Product Fractal Interpolation Functions

Formalization of Theorem `graphofcpf` and Corollary `proditerfs` (together with Section 2.7 and
the product setup from Section 5 re-exported via `UnivariateNonlinearFIF` and `ProductSetup`) of
Alamgir Hossain, *Study of attractors and fractal functions on the product spaces and Dimensional
aspects*, `arXiv:2603.12890v1`.

## Main declarations

- `prodBox`, `isClosed_prodBox`, `iUnion_prodBox_eq_univ`: closed sub-box cover
  $I_{i_1 \dots i_m} \subseteq I$.
- `prodLinv`, `prodLinv_prodL`, `prodL_prodLinv`: product inverse sub-box maps
  $L_{i_1 \dots i_m}^{-1} : I \to I$.
- `prodRBBranch`, `prodRBBranch_overlap`, `prodRBOp_adjacent_four_cases`: Read–Bajraktarević
  branch gluing across shared sub-box faces and four-case adjacent-box boundary agreement.
- `prodRBOp`, `prodRBOp_prodCMap`, `prodRBOp_gridVertex`, `contractingWith_prodRBOp`:
  product Read–Bajraktarević contraction operator on $\mathscr{T}$, Cartesian factorization
  $T(f_1 \times \dots \times f_m) = (T_1 f_1) \times \dots \times (T_m f_m)$, and grid-vertex
  interpolation.
- `pfif`, `pfif_gridVertex`, `pfif_prodL_eq`, `pfifGraph`, `pfifGraphCompacts`,
  `existsUnique_attractor_prodW`, `pfifGraphCompacts_eq_attractor`: unique Product Fractal
  Interpolation Function (PFIF) $f \in C(I, \mathbb{R}^m)$ and its graph attractor in
  $\mathcal{K}(I \times \mathbb{R}^m)$.
- `pfif_eq_prodCMap_univariateNonlinearFIF`, `pfif_apply_eq_univariateNonlinearFIF`: product
  factorization of the PFIF into coordinate univariate nonlinear FIFs.

## Source correspondence

- Section 2.7 (`lmaps`, `fnmaps`, `contlm`, `ftoff`): re-exported via
  `Papers.arxiv_2603_12890.UnivariateNonlinearFIF`.
- Section 5 (`secpfs` through `rbnonfs`): re-exported via
  `Papers.arxiv_2603_12890.ProductSetup`.
- Section 5 (`graphofcpf`, `Rbop`, `pofrboper`, `proditerfs`):
  - Theorem `graphofcpf`: `prodBox`, `prodLinv`, `prodRBOp`, `prodRBBranch_overlap`,
    `prodRBOp_adjacent_four_cases`, `prodRBOp_prodCMap` (`pofrboper`), `prodRBOp_gridVertex`,
    `contractingWith_prodRBOp`, `pfif`, `pfif_gridVertex`, `pfif_prodL_eq` (`Rbop`),
    `existsUnique_attractor_prodW`, `pfifGraphCompacts_eq_attractor`
  - Corollary `proditerfs`: `pfif_eq_prodCMap_univariateNonlinearFIF`,
    `pfif_apply_eq_univariateNonlinearFIF`

## Formalization Notes

- **Grid-vertex endpoint index in Theorem `graphofcpf` (Section 5)**: Line 707 of
  `arXiv:2603.12890v1` writes $L_{k, i_k}^{-1}(x_{k, i_k}) = x_{k, 0}$ for $1 \le i_k \le N_k$;
  by (5.1) (`equ8`), $L_{k, i_k}^{-1}(x_{k, i_k}) = x_{k, N_k}$ and
  $F_{k, i_k}(x_{k, N_k}, y_{k, N_k}) = y_{k, i_k}$, while at $i_k = 0$ one uses $L_{k, 1}^{-1}
  (x_{k, 0}) = x_{k, 0}$ and $F_{k, 1}(x_{k, 0}, y_{k, 0}) = y_{k, 0}$.
-/

@[expose] public section

namespace Papers.arxiv_2603_12890

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

section ProductFIFMain

/-- Closed sub-box $I_{i_1 \dots i_m} = \prod_{k=1}^m [x_{k, i_k - 1}, x_{k, i_k}] \subseteq
I$. -/
def prodBox {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (idx : ∀ k : Fin m, Fin (N k)) : Set (prodDom N x) :=
  {u | ∀ k : Fin m, (u k).1 ∈ Icc (x k (idx k).castSucc) (x k (idx k).succ)}

lemma isClosed_prodBox {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (idx : ∀ k : Fin m, Fin (N k)) :
    IsClosed (prodBox x idx) := by
  rw [prodBox, Set.ofPred_forall]
  exact isClosed_iInter fun k ↦
    isClosed_Icc.preimage (continuous_subtype_val.comp (PiLp.continuous_apply 2 _ k))

lemma iUnion_prodBox_eq_univ {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) :
    (⋃ idx : ∀ k : Fin m, Fin (N k), prodBox x idx) = univ := by
  ext u
  simp only [mem_iUnion, prodBox, Set.mem_ofPred_eq, mem_univ, iff_true]
  have hk : ∀ k : Fin m, ∃ i : Fin (N k),
      (u k).1 ∈ Icc (x k i.castSucc) (x k i.succ) := fun k ↦
    TauCeti.exists_mem_Icc_castSucc_succ (x k) (hN k).ne' (u k).2
  exact ⟨fun k ↦ Classical.choose (hk k), fun k ↦ Classical.choose_spec (hk k)⟩

/-- Product inverse sub-box map $L_{i_1 \dots i_m}^{-1} : I \to I$. -/
noncomputable def prodLinv {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) : prodDom N x :=
  WithLp.toLp 2 fun k ↦
    ⟨univariateLinv (x k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k) (hLinj k)
      (idx k) (u k).1,
     univariateLinv_mem_Icc (x k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k) (hLinj k)
      (idx k) (u k).1⟩

lemma prodLinv_prodL {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) :
    prodLinv x hx L hL0 hLN hLmaps hLcont hLinj idx (prodL x hx L hLmaps idx u) = u := by
  ext k
  exact univariateLinv_L (x k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k) (hLinj k)
    (idx k) (u k).2

lemma prodL_prodLinv {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (idx : ∀ k : Fin m, Fin (N k)) {u : prodDom N x} (hu : u ∈ prodBox x idx) :
    prodL x hx L hLmaps idx (prodLinv x hx L hL0 hLN hLmaps hLcont hLinj idx u) = u := by
  ext k
  exact L_univariateLinv (x k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k) (hLinj k)
    (idx k) (hu k)

/-- Branch expression $F_{i_1 \dots i_m}(L_{i_1 \dots i_m}^{-1}(u),
g(L_{i_1 \dots i_m}^{-1}(u)))$ on sub-box $I_{i_1 \dots i_m}$. -/
noncomputable def prodRBBranch {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (g : C(prodDom N x, EuclideanSpace ℝ (Fin m)))
    (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) :
    EuclideanSpace ℝ (Fin m) :=
  let v := prodLinv x hx L hL0 hLN hLmaps hLcont hLinj idx u
  prodF x F idx v (g v)

lemma prodRBBranch_apply_prodCMap {m : ℕ} {N : Fin m → ℕ}
    (x : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (f : ∀ k : Fin m, C(Icc (x k 0) (x k (Fin.last (N k))), ℝ))
    (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) (k : Fin m) :
    prodRBBranch x hx L F hL0 hLN hLmaps hLcont hLinj (prodCMap x f) idx u k =
      univariateRBBranch (x k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k) (hLinj k)
        (F k) (f k) (idx k) (u k).1 :=
  rfl

/-- Overlap agreement of `prodRBBranch` on shared boundaries of any two sub-boxes
$I_{i_1 \dots i_m}$ and $I_{j_1 \dots j_m}$ for $g \in \mathscr{T}$. -/
theorem prodRBBranch_overlap {m : ℕ} {N : Fin m → ℕ}
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (g : mathscrT x y hx) {idx₁ idx₂ : ∀ k : Fin m, Fin (N k)} {u : prodDom N x}
    (hu₁ : u ∈ prodBox x idx₁) (hu₂ : u ∈ prodBox x idx₂) :
    prodRBBranch x hx L F hL0 hLN hLmaps hLcont hLinj g.1 idx₁ u =
      prodRBBranch x hx L F hL0 hLN hLmaps hLcont hLinj g.1 idx₂ u := by
  obtain ⟨f, hg⟩ := g.2
  ext k
  rw [hg, prodRBBranch_apply_prodCMap, prodRBBranch_apply_prodCMap]
  exact univariateRBBranch_overlap (x k) (y k) (hx k) (L k) (hL0 k) (hLN k)
    (hLmaps k) (hLcont k) (hLinj k) (F k) (hF0 k) (hFN k) (f k) (hu₁ k) (hu₂ k)

/-- Explicit four-case boundary consistency for adjacent sub-boxes differing in two coordinates
$p, q$ at shared interior hyperplane coordinates. -/
theorem prodRBOp_adjacent_four_cases {m : ℕ} {N : Fin m → ℕ}
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (g : mathscrT x y hx) (p q : Fin m)
    (idx₀ : ∀ k : Fin m, Fin (N k)) (ip₁ ip₂ : Fin (N p)) (iq₁ iq₂ : Fin (N q))
    {u : prodDom N x}
    (h11 : u ∈ prodBox x (Function.update (Function.update idx₀ p ip₁) q iq₁))
    (h12 : u ∈ prodBox x (Function.update (Function.update idx₀ p ip₁) q iq₂))
    (h21 : u ∈ prodBox x (Function.update (Function.update idx₀ p ip₂) q iq₁))
    (h22 : u ∈ prodBox x (Function.update (Function.update idx₀ p ip₂) q iq₂)) :
    let b := prodRBBranch x hx L F hL0 hLN hLmaps hLcont hLinj g.1
    let idx11 := Function.update (Function.update idx₀ p ip₁) q iq₁
    let idx12 := Function.update (Function.update idx₀ p ip₁) q iq₂
    let idx21 := Function.update (Function.update idx₀ p ip₂) q iq₁
    let idx22 := Function.update (Function.update idx₀ p ip₂) q iq₂
    b idx11 u = b idx12 u ∧ b idx11 u = b idx21 u ∧ b idx11 u = b idx22 u :=
  ⟨prodRBBranch_overlap x y hx L F hL0 hLN hLmaps hLcont hLinj hF0 hFN g h11 h12,
   prodRBBranch_overlap x y hx L F hL0 hLN hLmaps hLcont hLinj hF0 hFN g h11 h21,
   prodRBBranch_overlap x y hx L F hL0 hLN hLmaps hLcont hLinj hF0 hFN g h11 h22⟩

/-- Pointwise piecewise-glued product Read–Bajraktarević operator on `prodDom N x` before
bundling continuity. -/
noncomputable def prodRBRaw {m : ℕ} {N : Fin m → ℕ} (x : ∀ k : Fin m, Fin (N k + 1) → ℝ)
    (hx : ∀ k, StrictMono (x k)) (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ)
    (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (g : C(prodDom N x, EuclideanSpace ℝ (Fin m))) (u : prodDom N x) :
    EuclideanSpace ℝ (Fin m) :=
  piecewiseCover (prodBox x) (prodRBBranch x hx L F hL0 hLN hLmaps hLcont hLinj g)
    (fun _ ↦ 0) u

lemma prodRBRaw_of_mem {m : ℕ} {N : Fin m → ℕ}
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (g : mathscrT x y hx) {idx : ∀ k : Fin m, Fin (N k)} {u : prodDom N x}
    (hu : u ∈ prodBox x idx) :
    prodRBRaw x hx L F hL0 hLN hLmaps hLcont hLinj g.1 u =
      prodRBBranch x hx L F hL0 hLN hLmaps hLcont hLinj g.1 idx u :=
  piecewiseCover_of_mem (fun _ _ _ h1 h2 ↦
    prodRBBranch_overlap x y hx L F hL0 hLN hLmaps hLcont hLinj hF0 hFN g h1 h2) hu

/-- Cartesian factorization identity $T(f_1 \times \dots \times f_m) =
(T_1 f_1) \times \dots \times (T_m f_m)$ on raw functions. -/
lemma prodRBRaw_prodCMap {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (f : ∀ k : Fin m, univariateInterpSpace (x k) (y k) (hx k)) (u : prodDom N x) :
    prodRBRaw x hx L F hL0 hLN hLmaps hLcont hLinj (prodCMap x (fun k ↦ (f k).1)) u =
      prodCMap x (fun k ↦
        let _ : NeZero (N k) := ⟨(hN k).ne'⟩
        (univariateRBOp (x k) (y k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k) (hLinj k)
          (F k) (hFcont k) (hF0 k) (hFN k) (f k)).1) u := by
  let g : mathscrT x y hx := ⟨prodCMap x (fun k ↦ (f k).1), ⟨f, rfl⟩⟩
  have hu_cov : u ∈ ⋃ idx : ∀ k : Fin m, Fin (N k), prodBox x idx :=
    (iUnion_prodBox_eq_univ hN x).symm ▸ mem_univ u
  obtain ⟨idx, hu⟩ := mem_iUnion.mp hu_cov
  rw [prodRBRaw_of_mem x y hx L F hL0 hLN hLmaps hLcont hLinj hF0 hFN g hu]
  ext k
  let _ : NeZero (N k) := ⟨(hN k).ne'⟩
  rw [prodRBBranch_apply_prodCMap, prodCMap_apply, univariateRBOp_apply,
    univariateRBRaw_of_mem (x k) (y k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k)
      (hLinj k) (F k) (hF0 k) (hFN k) (f k) (hu k)]

lemma continuous_prodRBRaw {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (g : mathscrT x y hx) :
    Continuous (prodRBRaw x hx L F hL0 hLN hLmaps hLcont hLinj g.1) := by
  obtain ⟨f, hf⟩ := g.2
  have heq : prodRBRaw x hx L F hL0 hLN hLmaps hLcont hLinj g.1 =
      prodCMap x (fun k ↦
        let _ : NeZero (N k) := ⟨(hN k).ne'⟩
        (univariateRBOp (x k) (y k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k) (hLinj k)
          (F k) (hFcont k) (hF0 k) (hFN k) (f k)).1) := by
    ext u k
    rw [hf, prodRBRaw_prodCMap hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN f u]
  rw [heq]
  exact ContinuousMap.continuous _

lemma prodRBRaw_mem_mathscrT {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (g : mathscrT x y hx) :
    (⟨prodRBRaw x hx L F hL0 hLN hLmaps hLcont hLinj g.1,
      continuous_prodRBRaw hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN g⟩ :
      C(prodDom N x, EuclideanSpace ℝ (Fin m))) ∈ mathscrT x y hx := by
  obtain ⟨f, hf⟩ := g.2
  refine ⟨fun k ↦
    let _ : NeZero (N k) := ⟨(hN k).ne'⟩
    univariateRBOp (x k) (y k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k) (hLinj k)
      (F k) (hFcont k) (hF0 k) (hFN k) (f k), ?_⟩
  ext u k
  change prodRBRaw x hx L F hL0 hLN hLmaps hLcont hLinj g.1 u k = _
  rw [hf, prodRBRaw_prodCMap hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN f u]

/-- Product Read–Bajraktarević operator $T : \mathscr{T} \to \mathscr{T}$. -/
noncomputable def prodRBOp {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (g : mathscrT x y hx) : mathscrT x y hx :=
  ⟨⟨prodRBRaw x hx L F hL0 hLN hLmaps hLcont hLinj g.1,
    continuous_prodRBRaw hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN g⟩,
   prodRBRaw_mem_mathscrT hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN g⟩

@[simp, grind =]
lemma prodRBOp_apply {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (g : mathscrT x y hx) (u : prodDom N x) :
    (prodRBOp hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN g).1 u =
      prodRBRaw x hx L F hL0 hLN hLmaps hLcont hLinj g.1 u :=
  rfl

/-- Cartesian factorization of `prodRBOp`:
$T(f_1 \times \dots \times f_m) = (T_1 f_1) \times \dots \times (T_m f_m)$. -/
theorem prodRBOp_prodCMap {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (f : ∀ k : Fin m, univariateInterpSpace (x k) (y k) (hx k)) :
    (prodRBOp hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
      ⟨prodCMap x (fun k ↦ (f k).1), ⟨f, rfl⟩⟩).1 =
      prodCMap x (fun k ↦
        let _ : NeZero (N k) := ⟨(hN k).ne'⟩
        (univariateRBOp (x k) (y k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k) (hLinj k)
          (F k) (hFcont k) (hF0 k) (hFN k) (f k)).1) := by
  ext u k
  exact congrArg (fun v ↦ v k)
    (prodRBRaw_prodCMap hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN f u)

/-- Grid-vertex interpolation of `prodRBOp` at all $(x_{1, i_1}, \dots, x_{m, i_m})$. -/
theorem prodRBOp_gridVertex {m : ℕ} {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (g : mathscrT x y hx) (i : ∀ k : Fin m, Fin (N k + 1)) :
    (prodRBOp hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN g).1
      (prodGridX x hx i) = prodGridY y i := by
  obtain ⟨f, hf⟩ := g.2
  have hg : g = ⟨prodCMap x (fun k ↦ (f k).1), ⟨f, rfl⟩⟩ := Subtype.ext hf
  rw [hg, prodRBOp_prodCMap]
  ext k
  let _ : NeZero (N k) := ⟨(hN k).ne'⟩
  exact univariateRBOp_node (x k) (y k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k)
    (hLinj k) (F k) (hFcont k) (hF0 k) (hFN k) (f k) (i k)

/-- Strict contractivity of `prodRBOp` on $\mathscr{T}$ with Lipschitz constant
$|b|_\infty < 1$. -/
theorem contractingWith_prodRBOp {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) :
    ContractingWith ⟨prodBInf hN b, prodBInf_nonneg hN b⟩
      (prodRBOp hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN) := by
  refine ⟨Subtype.mk_lt_mk.mpr (prodBInf_lt_one hN hb1),
    LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq]
  refine (ContinuousMap.dist_le (mul_nonneg (prodBInf_nonneg hN b) dist_nonneg)).mpr fun u ↦ ?_
  have hu_cov : u ∈ ⋃ idx : ∀ k : Fin m, Fin (N k), prodBox x idx :=
    (iUnion_prodBox_eq_univ hN x).symm ▸ mem_univ u
  obtain ⟨idx, hu⟩ := mem_iUnion.mp hu_cov
  rw [prodRBOp_apply, prodRBOp_apply,
    prodRBRaw_of_mem x y hx L F hL0 hLN hLmaps hLcont hLinj hF0 hFN g₁ hu,
    prodRBRaw_of_mem x y hx L F hL0 hLN hLmaps hLcont hLinj hF0 hFN g₂ hu]
  dsimp only [prodRBBranch]
  set v := prodLinv x hx L hL0 hLN hLmaps hLcont hLinj idx u
  exact (dist_prodF_right_le_inf hN x F b hFlip2 idx v (g₁.1 v) (g₂.1 v)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist v) (prodBInf_nonneg hN b))

/-- Unique fixed point of `prodRBOp` in $\mathscr{T}$. -/
noncomputable def pfifSub {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) :
    mathscrT x y hx :=
  let _ : Nonempty (mathscrT x y hx) := nonempty_mathscrT hN x y hx
  ContractingWith.fixedPoint
    (prodRBOp hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN)
    (contractingWith_prodRBOp hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
      hFlip2 hb1)

/-- The Product Fractal Interpolation Function (PFIF) $f \in C(I, \mathbb{R}^m)$ as the unique
fixed point of `prodRBOp` in $\mathscr{T}$. -/
noncomputable def pfif {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) :
    C(prodDom N x, EuclideanSpace ℝ (Fin m)) :=
  (pfifSub hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1).1

lemma pfifSub_fixedPt {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) :
    prodRBOp hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
      (pfifSub hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1) =
      pfifSub hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1 := by
  let _ : Nonempty (mathscrT x y hx) := nonempty_mathscrT hN x y hx
  exact ContractingWith.fixedPoint_isFixedPt
    (contractingWith_prodRBOp hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
      hFlip2 hb1)

/-- Grid-vertex interpolation of the PFIF: $f(x_{1, i_1}, \dots, x_{m, i_m}) =
(y_{1, i_1}, \dots, y_{m, i_m})$ for all $i_k$. -/
@[simp]
theorem pfif_gridVertex {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) (i : ∀ k : Fin m, Fin (N k + 1)) :
    pfif hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1
      (prodGridX x hx i) = prodGridY y i := by
  have hfix := congrArg (fun g : mathscrT x y hx ↦ g.1 (prodGridX x hx i))
    (pfifSub_fixedPt hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1)
  rw [prodRBOp_gridVertex] at hfix
  exact hfix.symm

/-- Self-referential functional equation $f(L_{i_1 \dots i_m}(u)) = F_{i_1 \dots i_m}(u, f(u))$
for the PFIF. -/
theorem pfif_prodL_eq {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) (idx : ∀ k : Fin m, Fin (N k)) (u : prodDom N x) :
    pfif hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1
      (prodL x hx L hLmaps idx u) =
      prodF x F idx u
        (pfif hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1 u) := by
  have huL : prodL x hx L hLmaps idx u ∈ prodBox x idx :=
    fun k ↦ hLmaps k (idx k) (u k).2
  have hfix := congrArg (fun g : mathscrT x y hx ↦ g.1 (prodL x hx L hLmaps idx u))
    (pfifSub_fixedPt hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1)
  rw [prodRBOp_apply, prodRBRaw_of_mem x y hx L F hL0 hLN hLmaps hLcont hLinj hF0 hFN _ huL]
    at hfix
  dsimp only [prodRBBranch] at hfix
  rw [prodLinv_prodL] at hfix
  exact hfix.symm

/-- Graph $G(f) = \{(u, f(u)) \mid u \in I\} \subseteq I \times \mathbb{R}^m$ of the PFIF. -/
noncomputable def pfifGraph {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) :
    Set (prodDom N x × EuclideanSpace ℝ (Fin m)) :=
  range fun u ↦
    (u, pfif hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1 u)

/-- Compact graph of the PFIF in `NonemptyCompacts (I × ℝ^m)`. -/
noncomputable def pfifGraphCompacts {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) :
    NonemptyCompacts (prodDom N x × EuclideanSpace ℝ (Fin m)) :=
  let : Nonempty (prodDom N x) := ⟨prodGridX x hx (fun _ ↦ 0)⟩
  ⟨⟨pfifGraph hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1,
    isCompact_range (continuous_id.prodMk
      (pfif hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
        hFlip2 hb1).continuous)⟩,
   range_nonempty _⟩

lemma iUnion_prodW_pfifGraph_eq {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) :
    (⋃ idx : ∀ k : Fin m, Fin (N k), prodW x hx L F hLmaps idx ''
      pfifGraph hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1) =
      pfifGraph hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1 := by
  ext ⟨z, w⟩
  simp only [pfifGraph, mem_iUnion, mem_image, mem_range, Prod.exists, prodW_apply,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨idx, _, _, ⟨u, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨prodL x hx L hLmaps idx u, rfl,
      pfif_prodL_eq hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
        hFlip2 hb1 idx u⟩
  · rintro ⟨z, rfl, rfl⟩
    have hz_cov : z ∈ ⋃ idx : ∀ k : Fin m, Fin (N k), prodBox x idx :=
      (iUnion_prodBox_eq_univ hN x).symm ▸ mem_univ z
    obtain ⟨idx, hz⟩ := mem_iUnion.mp hz_cov
    set u := prodLinv x hx L hL0 hLN hLmaps hLcont hLinj idx z
    have huL : prodL x hx L hLmaps idx u = z :=
      prodL_prodLinv x hx L hL0 hLN hLmaps hLcont hLinj idx hz
    refine ⟨idx, u, _, ⟨u, rfl, rfl⟩, huL, ?_⟩
    have heq := pfif_prodL_eq hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
      hFlip2 hb1 idx u
    rw [huL] at heq
    exact heq.symm

/-- Existence and uniqueness of the graph attractor $G \in \mathcal{K}(I \times \mathbb{R}^m)$ of
`prodW`, coinciding with `{(u, pfif u) | u ∈ I}`. -/
theorem existsUnique_attractor_prodW {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (c : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLlip : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))),
      ∀ v ∈ Icc (x k 0) (x k (Fin.last (N k))), |L k i u - L k i v| ≤ c k i * |u - v|)
    (hc0 : ∀ k i, 0 ≤ c k i) (hc1 : ∀ k i, c k i < 1)
    (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ) (a b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip1 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))),
      ∀ u' ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z : ℝ,
      |F k i u z - F k i u' z| ≤ |a k i| * |u - u'|)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) :
    ∃! G : NonemptyCompacts (prodDom N x × EuclideanSpace ℝ (Fin m)),
      (⋃ idx : ∀ k : Fin m, Fin (N k), prodW x hx L F hLmaps idx '' (G : Set _)) =
        (G : Set _) ∧
      (G : Set _) =
        pfifGraph hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1 := by
  obtain ⟨θ, hθ_pos, hθ_bound⟩ := exists_prod_skew_weight hN hc1
  let : Fact (0 < θ) := ⟨hθ_pos⟩
  let : Nonempty (prodDom N x) := ⟨prodGridX x hx (fun _ ↦ 0)⟩
  let : Nonempty (∀ k : Fin m, Fin (N k)) := ⟨fun k ↦ ⟨0, hN k⟩⟩
  have hw := (isHyperbolicIFSWith_prodWeightedW_inf hN hx hLmaps hLlip hc0 hFlip1 hFlip2 hb1
    hθ_bound).isHyperbolicIFS
  set G₀ := pfifGraphCompacts hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
    hFlip2 hb1
  have hG₀_fix :
      (⋃ idx : ∀ k : Fin m, Fin (N k), prodW x hx L F hLmaps idx '' (G₀ : Set _)) =
        (G₀ : Set _) :=
    iUnion_prodW_pfifGraph_eq hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
      hFlip2 hb1
  refine ⟨G₀, ⟨hG₀_fix, rfl⟩, fun B ⟨hB_fix, _⟩ ↦ ?_⟩
  let e := Dynamics.WeightedSkewProd.homeomorphProd (prodDom N x) (EuclideanSpace ℝ (Fin m)) θ
  have hconj : ∀ idx p, e (prodWeightedW x hx L F hLmaps θ idx p) =
      prodW x hx L F hLmaps idx (e p) := fun _ _ ↦ rfl
  have hG₀_eq : G₀.map e.symm e.symm.continuous = hw.attractor :=
    Dynamics.map_homeomorph_attractor_eq e.symm hG₀_fix
      (fun idx p ↦ e.injective ((e.apply_symm_apply _).symm ▸ hconj idx p)) hw
  have hB_eq : B.map e.symm e.symm.continuous = hw.attractor :=
    Dynamics.map_homeomorph_attractor_eq e.symm hB_fix
      (fun idx p ↦ e.injective ((e.apply_symm_apply _).symm ▸ hconj idx p)) hw
  ext p
  have hp : e.symm p ∈ (B.map e.symm e.symm.continuous : Set _) ↔
      e.symm p ∈ (G₀.map e.symm e.symm.continuous : Set _) := by
    rw [hB_eq, hG₀_eq]
  simpa only [NonemptyCompacts.coe_map, e.symm.injective.mem_set_image] using hp

/-- Weighted skew-product attractor identification for `prodWeightedW`. -/
theorem pfifGraphCompacts_eq_attractor {m : ℕ} [NeZero m] {N : Fin m → ℕ} (hN : ∀ k, 0 < N k)
    (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) {θ : ℝ} [Fact (0 < θ)]
    (hw : Dynamics.IsHyperbolicIFS (prodWeightedW x hx L F hLmaps θ)) :
    let _ : Nonempty (prodDom N x) := ⟨prodGridX x hx (fun _ ↦ 0)⟩
    let _ : Nonempty (∀ k : Fin m, Fin (N k)) := ⟨fun k ↦ ⟨0, hN k⟩⟩
    let e := Dynamics.WeightedSkewProd.homeomorphProd (prodDom N x) (EuclideanSpace ℝ (Fin m)) θ
    (pfifGraphCompacts hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
      hFlip2 hb1).map e.symm e.symm.continuous = hw.attractor := by
  let _ : Nonempty (prodDom N x) := ⟨prodGridX x hx (fun _ ↦ 0)⟩
  let _ : Nonempty (∀ k : Fin m, Fin (N k)) := ⟨fun k ↦ ⟨0, hN k⟩⟩
  let e := Dynamics.WeightedSkewProd.homeomorphProd (prodDom N x) (EuclideanSpace ℝ (Fin m)) θ
  exact Dynamics.map_homeomorph_attractor_eq e.symm
    (iUnion_prodW_pfifGraph_eq hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
      hFlip2 hb1)
    (fun _ _ ↦ rfl) hw

/-- Corollary (Product Factorization of the PFIF): the unique PFIF $f \in \mathscr{T}$ equals
the Cartesian product $f_1 \times \dots \times f_m$ of the coordinate univariate nonlinear
FIFs. -/
theorem pfif_eq_prodCMap_univariateNonlinearFIF {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (hN : ∀ k, 0 < N k) (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) :
    pfif hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1 =
      prodCMap x (fun k ↦
        let _ : NeZero (N k) := ⟨(hN k).ne'⟩
        univariateNonlinearFIF (x k) (y k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k)
          (hLinj k) (F k) (b k) (hFcont k) (hF0 k) (hFN k) (hFlip2 k) (hb1 k)) := by
  let _ : Nonempty (mathscrT x y hx) := nonempty_mathscrT hN x y hx
  let fStar : ∀ k : Fin m, univariateInterpSpace (x k) (y k) (hx k) := fun k ↦
    let _ : NeZero (N k) := ⟨(hN k).ne'⟩
    univariateNonlinearFIFSub (x k) (y k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k)
      (hLinj k) (F k) (b k) (hFcont k) (hF0 k) (hFN k) (hFlip2 k) (hb1 k)
  let gStar : mathscrT x y hx := ⟨prodCMap x (fun k ↦ (fStar k).1), ⟨fStar, rfl⟩⟩
  have hgStar_fix :
      prodRBOp hN x y hx L F hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN gStar = gStar := by
    apply Subtype.ext
    rw [prodRBOp_prodCMap]
    congr 1
    funext k
    let _ : NeZero (N k) := ⟨(hN k).ne'⟩
    exact congrArg Subtype.val
      (univariateNonlinearFIFSub_fixedPt (x k) (y k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k)
        (hLcont k) (hLinj k) (F k) (b k) (hFcont k) (hF0 k) (hFN k) (hFlip2 k) (hb1 k))
  exact (congrArg Subtype.val
    ((contractingWith_prodRBOp hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN
      hFlip2 hb1).fixedPoint_unique hgStar_fix)).symm

/-- Coordinate evaluation of the PFIF: $f(u_1, \dots, u_m)_k = f_k(u_k)$ for all $u \in I$ and
$k \in \mathrm{Fin}\,m$. -/
theorem pfif_apply_eq_univariateNonlinearFIF {m : ℕ} [NeZero m] {N : Fin m → ℕ}
    (hN : ∀ k, 0 < N k) (x y : ∀ k : Fin m, Fin (N k + 1) → ℝ) (hx : ∀ k, StrictMono (x k))
    (L : ∀ k : Fin m, Fin (N k) → ℝ → ℝ) (F : ∀ k : Fin m, Fin (N k) → ℝ → ℝ → ℝ)
    (b : ∀ k : Fin m, Fin (N k) → ℝ)
    (hL0 : ∀ k i, L k i (x k 0) = x k i.castSucc)
    (hLN : ∀ k i, L k i (x k (Fin.last (N k))) = x k i.succ)
    (hLmaps : ∀ k i, MapsTo (L k i) (Icc (x k 0) (x k (Fin.last (N k))))
      (Icc (x k i.castSucc) (x k i.succ)))
    (hLcont : ∀ k i, ContinuousOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hLinj : ∀ k i, InjOn (L k i) (Icc (x k 0) (x k (Fin.last (N k)))))
    (hFcont : ∀ k i, ContinuousOn (fun p : ℝ × ℝ ↦ F k i p.1 p.2)
      (Icc (x k 0) (x k (Fin.last (N k))) ×ˢ univ))
    (hF0 : ∀ k i, F k i (x k 0) (y k 0) = y k i.castSucc)
    (hFN : ∀ k i, F k i (x k (Fin.last (N k))) (y k (Fin.last (N k))) = y k i.succ)
    (hFlip2 : ∀ k i, ∀ u ∈ Icc (x k 0) (x k (Fin.last (N k))), ∀ z w : ℝ,
      |F k i u z - F k i u w| ≤ |b k i| * |z - w|)
    (hb1 : ∀ k i, |b k i| < 1) (u : prodDom N x) (k : Fin m) :
    pfif hN x y hx L F b hL0 hLN hLmaps hLcont hLinj hFcont hF0 hFN hFlip2 hb1 u k =
      let _ : NeZero (N k) := ⟨(hN k).ne'⟩
      univariateNonlinearFIF (x k) (y k) (hx k) (L k) (hL0 k) (hLN k) (hLmaps k) (hLcont k)
        (hLinj k) (F k) (b k) (hFcont k) (hF0 k) (hFN k) (hFlip2 k) (hb1 k) (u k) := by
  rw [pfif_eq_prodCMap_univariateNonlinearFIF]
  rfl

end ProductFIFMain

end Papers.arxiv_2603_12890
