module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "Theoretical
   Challenges in Learning for Branch-and-Cut", arXiv:2601.23249 (v1),
   https://arxiv.org/abs/2601.23249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_23249.BranchAndBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sensitivity to Cut Perturbations and Product-Gadget Tree Lower Bounds

This module formalizes the product-gadget variable-disjunction branch-and-bound lower bound, the
exponential tree-size sensitivity to arbitrarily small root-cut right-hand-side perturbations, and
the root proxy-score proximity analysis from Section 3.2 and Section 5.1.3 of Hongyu Cheng and
Amitabh Basu, *Theoretical Challenges in Learning for Branch-and-Cut* (`arXiv:2601.23249v1`), in
standard Lean axioms:

- Product-gadget $0$--$1$ relaxations `productBlockSet B m` ($B^m \subseteq \mathbb{R}^{m d}$) and
  block-repeated objectives `productObjVec w m`, proving that when $\max_{\mathbf{x} \in B}
  \langle \mathbf{w}, \mathbf{x} \rangle > \beta$ and each coordinate admits $\beta$-optimal binary
  solutions taking distinct values, the mixed-integer optimum equals $m \beta$ and every
  variable-disjunction B&B tree solving the product problem has at least $2^{m + 1} - 1$ nodes
  (`product_gadget`).
- Disjoint-triangle stability MILPs `triangleStabilityMILP n` with exact clique cuts
  `exactTriangleCuts n` ($x_{t,0} + x_{t,1} + x_{t,2} \le 1$) and perturbed clique cuts
  `perturbedTriangleCuts n ε'` ($x_{t,0} + x_{t,1} + x_{t,2} \le 1 + \varepsilon'$), proving the
  exponential minimum B&B tree-size separation $1$ vs. $2^{\lfloor n / 3 \rfloor + 1} - 1$ alongside
  root LP proximity $|z_{\mathrm{LP}}(I; \mathcal{C}) - z_{\mathrm{LP}}(I; \widetilde{\mathcal{C}})|
  \le m \varepsilon' \le \varepsilon$ and $(1 - 2\varepsilon')$ integrality-gap closure
  (`cut_stability_gap`).
- Proxy-score proximity across paired root cuts (`cut_proxy_proximity_gap`), proving identical
  objective parallelism, efficacy gap $\varepsilon' / \|\boldsymbol{\alpha}\|_2 =
  \varepsilon' / \sqrt{3}$, and convex-combination proxy score gap $\lambda \varepsilon' /
  \|\boldsymbol{\alpha}\|_2$ for $\lambda \in [0, 1]$.

## Main declarations

- `Papers.arxiv_2601_23249.productBlockSet`, `productObjVec`, `product_gadget`: product-gadget
  relaxation, objective, and $2^{m + 1} - 1$ variable-disjunction B&B tree lower bound.
- `Papers.arxiv_2601_23249.triangleStabilityMILP`, `triangleRootLPOpt`, `exactBlockCut`,
  `perturbedBlockCut`, `exactTriangleCuts`, `perturbedTriangleCuts`, `cut_stability_gap`:
  disjoint-triangle construction and exponential tree-size gap from tiny cut perturbations.
- `Papers.arxiv_2601_23249.cut_proxy_proximity_gap`: root parallelism, efficacy, and convex proxy
  score proximity for paired cuts.

## Source correspondence

- : `productBlockSet`, `productObjVec`, `product_gadget`.
- , : `triangleStabilityMILP`,
  `triangleRootLPOpt`, `exactBlockCut`, `perturbedBlockCut`, `exactTriangleCuts`,
  `perturbedTriangleCuts`, `cut_stability_gap`.
- : `cut_proxy_proximity_gap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_23249

/-! ### 1. Product-Gadget Variable-Disjunction Tree Lower Bound -/

lemma blockCoord_lt {m d : ℕ} (t : Fin m) (i : Fin d) : t.val * d + i.val < m * d := by
  calc t.val * d + i.val < t.val * d + d := Nat.add_lt_add_left i.isLt _
    _ = (t.val + 1) * d := by ring
    _ ≤ m * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt t.isLt)

lemma pos_right_of_fin_mul {m d : ℕ} (idx : Fin (m * d)) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact False.elim (Nat.not_lt_zero idx.val (by simpa using idx.isLt))
  · exact hd

private lemma div_lt_left_of_fin_mul {m d : ℕ} (idx : Fin (m * d)) : idx.val / d < m :=
  (Nat.div_lt_iff_lt_mul (pos_right_of_fin_mul idx)).mpr idx.isLt

/-- Flat coordinate index `t * d + i` in `Fin (m * d)` for block `t : Fin m` and local coordinate
`i : Fin d`. -/
def blockCoordIdx {m d : ℕ} (t : Fin m) (i : Fin d) : Fin (m * d) :=
  ⟨t.val * d + i.val, blockCoord_lt t i⟩

private def blockEquiv (m d : ℕ) : Fin m × Fin d ≃ Fin (m * d) where
  toFun p := blockCoordIdx p.1 p.2
  invFun idx := (⟨idx.val / d, div_lt_left_of_fin_mul idx⟩,
    ⟨idx.val % d, Nat.mod_lt idx.val (pos_right_of_fin_mul idx)⟩)
  left_inv := by
    rintro ⟨t, i⟩
    have hd : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    ext <;> dsimp [blockCoordIdx]
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt i.isLt, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  right_inv idx := by
    ext; dsimp [blockCoordIdx]; linarith [Nat.div_add_mod idx.val d, Nat.mul_comm d (idx.val / d)]

/-- Product-gadget feasible set $B^m \subseteq \mathbb{R}^{m d}$ consisting of vectors whose $m$
contiguous blocks of length $d$ each belong to $B$. -/
def productBlockSet {d : ℕ} (B : Set (Fin d → ℝ)) (m : ℕ) : Set (Fin (m * d) → ℝ) :=
  {x | ∀ t : Fin m, (fun i : Fin d ↦ x ⟨t.val * d + i.val, blockCoord_lt t i⟩) ∈ B}

lemma productBlockSet_def {d : ℕ} (B : Set (Fin d → ℝ)) (m : ℕ) :
    productBlockSet B m =
      {x | ∀ t : Fin m, (fun i : Fin d ↦ x ⟨t.val * d + i.val, blockCoord_lt t i⟩) ∈ B} := rfl

@[simp, grind =]
lemma mem_productBlockSet_iff {d : ℕ} {B : Set (Fin d → ℝ)} {m : ℕ} {x : Fin (m * d) → ℝ} :
    x ∈ productBlockSet B m ↔
      ∀ t : Fin m, (fun i : Fin d ↦ x ⟨t.val * d + i.val, blockCoord_lt t i⟩) ∈ B := Iff.rfl

/-- Product-gadget objective vector $(\mathbf{w}, \dots, \mathbf{w}) \in \mathbb{R}^{m d}$
assigning $w_i$ to coordinate $t \cdot d + i$. -/
def productObjVec {d : ℕ} (w : Fin d → ℝ) (m : ℕ) : Fin (m * d) → ℝ :=
  fun idx ↦ w ⟨idx.val % d, Nat.mod_lt idx.val (pos_right_of_fin_mul idx)⟩

lemma productObjVec_def {d : ℕ} (w : Fin d → ℝ) (m : ℕ) :
    productObjVec w m =
      fun idx ↦ w ⟨idx.val % d, Nat.mod_lt idx.val (pos_right_of_fin_mul idx)⟩ := rfl

@[simp, grind =]
lemma productObjVec_blockCoordIdx {d : ℕ} (w : Fin d → ℝ) {m : ℕ} (t : Fin m) (i : Fin d) :
    productObjVec w m (blockCoordIdx t i) = w i := by
  dsimp [productObjVec, blockCoordIdx]; congr 1; ext; dsimp
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- Blockwise decomposition $\langle \mathrm{productObjVec}(\mathbf{w}, m), \mathbf{x} \rangle =
\sum_{t = 0}^{m - 1} \langle \mathbf{w}, \mathbf{x}_t \rangle$. -/
theorem productObjVec_dotProduct {d m : ℕ} (w : Fin d → ℝ) (x : Fin (m * d) → ℝ) :
    productObjVec w m ⬝ᵥ x = ∑ t : Fin m, w ⬝ᵥ (fun i : Fin d ↦ x (blockCoordIdx t i)) := by
  change ∑ idx : Fin (m * d), productObjVec w m idx * x idx = _
  rw [← (blockEquiv m d).sum_comp]; dsimp [blockEquiv]; rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun t _ ↦ by simp only [productObjVec_blockCoordIdx, dotProduct]

private def repeatBlockVec {d : ℕ} (x₀ : Fin d → ℝ) (m : ℕ) : Fin (m * d) → ℝ :=
  productObjVec x₀ m

private lemma repeatBlockVec_mem_productBlockSet {d : ℕ} {B : Set (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (hx₀ : x₀ ∈ B) (m : ℕ) : repeatBlockVec x₀ m ∈ productBlockSet B m := fun t ↦ by
  have hEq : (fun i : Fin d ↦ repeatBlockVec x₀ m (blockCoordIdx t i)) = x₀ :=
    funext (productObjVec_blockCoordIdx x₀ t)
  change (fun i : Fin d ↦ repeatBlockVec x₀ m (blockCoordIdx t i)) ∈ B; rwa [hEq]

private lemma isBinaryVec_repeatBlockVec {d : ℕ} {x₀ : Fin d → ℝ}
    (hx₀ : Optimization.IsBinaryVec x₀) (m : ℕ) :
    Optimization.IsBinaryVec (repeatBlockVec x₀ m) :=
  fun idx ↦ hx₀ ⟨idx.val % d, Nat.mod_lt idx.val (pos_right_of_fin_mul idx)⟩

private lemma productObjVec_dotProduct_repeatBlockVec {d : ℕ} (w x₀ : Fin d → ℝ) (m : ℕ) :
    productObjVec w m ⬝ᵥ repeatBlockVec x₀ m = (m : ℝ) * (w ⬝ᵥ x₀) := by
  rw [productObjVec_dotProduct]
  have hblk (t : Fin m) : (fun i : Fin d ↦ repeatBlockVec x₀ m (blockCoordIdx t i)) = x₀ :=
    funext (productObjVec_blockCoordIdx x₀ t)
  simp [hblk]

/-- `productBlockSet B m` is nonempty whenever `B` is nonempty. -/
theorem nonempty_productBlockSet {d : ℕ} {B : Set (Fin d → ℝ)} (hBne : B.Nonempty) (m : ℕ) :
    (productBlockSet B m).Nonempty :=
  let ⟨x₀, hx₀⟩ := hBne; ⟨repeatBlockVec x₀ m, repeatBlockVec_mem_productBlockSet hx₀ m⟩

/-- `productBlockSet B m` is convex whenever `B` is convex. -/
theorem convex_productBlockSet {d : ℕ} {B : Set (Fin d → ℝ)} (hBconv : Convex ℝ B) (m : ℕ) :
    Convex ℝ (productBlockSet B m) :=
  fun _ hx _ hy _ _ ha hb hab t ↦ hBconv (hx t) (hy t) ha hb hab

/-- `productBlockSet B m` lies in `[0, 1]^{m d}` whenever `B ⊆ [0, 1]^d`. -/
theorem productBlockSet_subset_Icc {d : ℕ} {B : Set (Fin d → ℝ)} (hBsub : B ⊆ Set.Icc 0 1)
    (m : ℕ) : productBlockSet B m ⊆ Set.Icc 0 1 := by
  intro x hx; refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;>
    obtain ⟨⟨t, i⟩, rfl⟩ := (blockEquiv m d).surjective idx
  · exact (hBsub (hx t)).1 i
  · exact (hBsub (hx t)).2 i

/-- `productBlockSet B m` is compact whenever `B` is compact. -/
theorem isCompact_productBlockSet {d : ℕ} {B : Set (Fin d → ℝ)} (hBcomp : IsCompact B) (m : ℕ) :
    IsCompact (productBlockSet B m) := by
  let proj : (Fin (m * d) → ℝ) → (Fin m → Fin d → ℝ) := fun x t i ↦ x (blockCoordIdx t i)
  have hClosed : IsClosed (productBlockSet B m) := by
    have hEq : productBlockSet B m = proj ⁻¹' (Set.pi Set.univ fun _ : Fin m ↦ B) := by
      ext x; simp [proj, productBlockSet, blockCoordIdx]
    rw [hEq]; exact (isClosed_set_pi fun _ _ ↦ hBcomp.isClosed).preimage
      (continuous_pi fun t ↦ continuous_pi fun i ↦ continuous_apply (blockCoordIdx t i))
  obtain ⟨ℓ, u, _, hBox⟩ := exists_int_box_of_isBounded hBcomp.isBounded
  let L : Fin (m * d) → ℝ := productObjVec (fun i ↦ (ℓ i : ℝ)) m
  let U : Fin (m * d) → ℝ := productObjVec (fun i ↦ (u i : ℝ)) m
  refine isCompact_of_isClosed_of_isBounded_pi hClosed
    ((isCompact_Icc (a := L) (b := U)).isBounded.subset fun x hx ↦ ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩)
  · obtain ⟨⟨t, i⟩, rfl⟩ := (blockEquiv m d).surjective idx
    have hlo : (ℓ i : ℝ) ≤ x (blockCoordIdx t i) := (hBox (hx t)).1 i
    simpa [L, blockEquiv] using hlo
  · obtain ⟨⟨t, i⟩, rfl⟩ := (blockEquiv m d).surjective idx
    have hhi : x (blockCoordIdx t i) ≤ (u i : ℝ) := (hBox (hx t)).2 i
    simpa [U, blockEquiv] using hhi

/-! #### Block contraction helpers for `product_gadget` -/

private def predAboveNe {k : ℕ} (t₀ s : Fin (k + 1)) (h : s ≠ t₀) : Fin k :=
  if hlt : s.val < t₀.val then ⟨s.val, by omega⟩
  else ⟨s.val - 1, by have : s.val ≠ t₀.val := fun heq ↦ h (Fin.ext heq); omega⟩

private lemma succAbove_predAboveNe {k : ℕ} (t₀ s : Fin (k + 1)) (h : s ≠ t₀) :
    t₀.succAbove (predAboveNe t₀ s h) = s := by
  ext; have hne : s.val ≠ t₀.val := fun heq ↦ h (Fin.ext heq)
  by_cases hlt : s.val < t₀.val
  · simp [predAboveNe, hlt, Fin.succAbove, Fin.lt_def]
  · have hnot : ¬ s.val - 1 < t₀.val := by omega
    simp only [predAboveNe, dite_eq_right hlt, Fin.succAbove, Fin.castSucc_mk, Fin.lt_def,
      ite_eq_right hnot, Fin.val_succ]; omega

private lemma predAboveNe_succAbove {k : ℕ} (t₀ : Fin (k + 1)) (r : Fin k) :
    predAboveNe t₀ (t₀.succAbove r) (Fin.succAbove_ne t₀ r) = r :=
  Fin.succAbove_right_injective (succAbove_predAboveNe t₀ (t₀.succAbove r) (Fin.succAbove_ne t₀ r))

private def insertBlockVec {k d : ℕ} (t₀ : Fin (k + 1)) (u : Fin d → ℝ)
    (y : Fin (k * d) → ℝ) : Fin ((k + 1) * d) → ℝ := fun idx ↦
  let s : Fin (k + 1) := ⟨idx.val / d, div_lt_left_of_fin_mul idx⟩
  let i : Fin d := ⟨idx.val % d, Nat.mod_lt idx.val (pos_right_of_fin_mul idx)⟩
  if hs : s = t₀ then u i else y (blockCoordIdx (predAboveNe t₀ s hs) i)

private lemma insertBlockVec_self {k d : ℕ} (t₀ : Fin (k + 1)) (u : Fin d → ℝ)
    (y : Fin (k * d) → ℝ) (i : Fin d) : insertBlockVec t₀ u y (blockCoordIdx t₀ i) = u i := by
  have hinv := Prod.ext_iff.mp ((blockEquiv (k + 1) d).left_inv (t₀, i))
  dsimp [blockEquiv] at hinv; dsimp [insertBlockVec]; rw [dite_eq_left hinv.1, hinv.2]

private lemma insertBlockVec_ne {k d : ℕ} (t₀ s : Fin (k + 1)) (hs : s ≠ t₀) (u : Fin d → ℝ)
    (y : Fin (k * d) → ℝ) (i : Fin d) :
    insertBlockVec t₀ u y (blockCoordIdx s i) = y (blockCoordIdx (predAboveNe t₀ s hs) i) := by
  have hinv := Prod.ext_iff.mp ((blockEquiv (k + 1) d).left_inv (s, i))
  dsimp [blockEquiv] at hinv
  set s' : Fin (k + 1) := ⟨(blockCoordIdx s i).val / d, div_lt_left_of_fin_mul (blockCoordIdx s i)⟩
  set i' : Fin d :=
    ⟨(blockCoordIdx s i).val % d, Nat.mod_lt _ (pos_right_of_fin_mul (blockCoordIdx s i))⟩
  have hsNe : s' ≠ t₀ := hinv.1 ▸ hs
  change (if h : s' = t₀ then u i' else y (blockCoordIdx (predAboveNe t₀ s' h) i')) = _
  rw [dite_eq_right hsNe, hinv.2]
  have hpred : predAboveNe t₀ s' hsNe = predAboveNe t₀ s hs := by ext; simp [predAboveNe, hinv.1]
  rw [hpred]

private lemma insertBlockVec_succAbove {k d : ℕ} (t₀ : Fin (k + 1)) (r : Fin k) (u : Fin d → ℝ)
    (y : Fin (k * d) → ℝ) (i : Fin d) :
    insertBlockVec t₀ u y (blockCoordIdx (t₀.succAbove r) i) = y (blockCoordIdx r i) := by
  rw [insertBlockVec_ne t₀ (t₀.succAbove r) (Fin.succAbove_ne t₀ r) u y i,
    predAboveNe_succAbove t₀ r]

private lemma insertBlockVec_mem_productBlockSet {k d : ℕ} {B : Set (Fin d → ℝ)}
    (t₀ : Fin (k + 1)) {u : Fin d → ℝ} (hu : u ∈ B) {y : Fin (k * d) → ℝ}
    (hy : y ∈ productBlockSet B k) : insertBlockVec t₀ u y ∈ productBlockSet B (k + 1) := by
  intro t; by_cases ht : t = t₀
  · cases ht
    have hEq : (fun i : Fin d ↦ insertBlockVec t₀ u y (blockCoordIdx t₀ i)) = u :=
      funext (insertBlockVec_self t₀ u y)
    change (fun i : Fin d ↦ insertBlockVec t₀ u y (blockCoordIdx t₀ i)) ∈ B; rwa [hEq]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq ht
    have hEq : (fun i : Fin d ↦ insertBlockVec t₀ u y (blockCoordIdx (t₀.succAbove r) i)) =
        fun i : Fin d ↦ y (blockCoordIdx r i) := funext (insertBlockVec_succAbove t₀ r u y)
    change (fun i : Fin d ↦ insertBlockVec t₀ u y (blockCoordIdx (t₀.succAbove r) i)) ∈ B
    rw [hEq]; exact hy r

private lemma productObjVec_dotProduct_insertBlockVec {k d : ℕ} (w : Fin d → ℝ)
    (t₀ : Fin (k + 1)) (u : Fin d → ℝ) (y : Fin (k * d) → ℝ) :
    productObjVec w (k + 1) ⬝ᵥ insertBlockVec t₀ u y = w ⬝ᵥ u + productObjVec w k ⬝ᵥ y := by
  rw [productObjVec_dotProduct, Fin.sum_univ_succAbove _ t₀, productObjVec_dotProduct]
  have h0 : (fun i : Fin d ↦ insertBlockVec t₀ u y (blockCoordIdx t₀ i)) = u :=
    funext (insertBlockVec_self t₀ u y)
  have hr (r : Fin k) : (fun i : Fin d ↦ insertBlockVec t₀ u y (blockCoordIdx (t₀.succAbove r) i)) =
      fun i : Fin d ↦ y (blockCoordIdx r i) := funext (insertBlockVec_succAbove t₀ r u y)
  simp [h0, hr]

private noncomputable def contractBlock {k d : ℕ} (t₀ : Fin (k + 1)) (u : Fin d → ℝ) :
    BBSearchTree ((k + 1) * d) → BBSearchTree (k * d)
  | .leaf => .leaf
  | .branch idx sp left right =>
      let s : Fin (k + 1) := ⟨idx.val / d, div_lt_left_of_fin_mul idx⟩
      let i : Fin d := ⟨idx.val % d, Nat.mod_lt idx.val (pos_right_of_fin_mul idx)⟩
      if hs : s = t₀ then
        @ite _ (u i ≤ (sp : ℝ)) (Classical.propDecidable _)
          (contractBlock t₀ u left) (contractBlock t₀ u right)
      else .branch (blockCoordIdx (predAboveNe t₀ s hs) i) sp
        (contractBlock t₀ u left) (contractBlock t₀ u right)

private lemma contractBlock_nodeCount_le {k d : ℕ} (t₀ : Fin (k + 1)) (u : Fin d → ℝ)
    (T : BBSearchTree ((k + 1) * d)) : (contractBlock t₀ u T).nodeCount ≤ T.nodeCount := by
  induction T with
  | leaf => exact le_rfl
  | branch idx sp left right ihL ihR =>
    rw [BBSearchTree.nodeCount_branch]; dsimp [contractBlock]
    split_ifs <;> [omega; omega; (rw [BBSearchTree.nodeCount_branch]; omega)]

private lemma contractBlock_allSplitZero {k d : ℕ} (t₀ : Fin (k + 1)) (u : Fin d → ℝ)
    {T : BBSearchTree ((k + 1) * d)} (hZero : T.AllSplitZero) :
    (contractBlock t₀ u T).AllSplitZero := by
  induction T with
  | leaf => trivial
  | branch idx sp left right ihL ihR =>
    obtain ⟨hsp, hZL, hZR⟩ := hZero; dsimp [contractBlock]
    split_ifs <;> [exact ihL hZL; exact ihR hZR; exact ⟨hsp, ihL hZL, ihR hZR⟩]

private lemma contractBlock_isValidDisjunctionTree {k d : ℕ} {B : Set (Fin d → ℝ)}
    {w : Fin d → ℝ} {β : ℝ} (t₀ : Fin (k + 1)) {u : Fin d → ℝ}
    (huBin : Optimization.IsBinaryVec u) (huVal : w ⬝ᵥ u = β)
    {T : BBSearchTree ((k + 1) * d)} (hZero : T.AllSplitZero)
    {M : BBNode ((k + 1) * d)} {M' : BBNode (k * d)}
    (hReg : ∀ y ∈ BBNode.rawRegion (productBlockSet B k) M',
      insertBlockVec t₀ u y ∈ BBNode.rawRegion (productBlockSet B (k + 1)) M)
    (hValid : IsValidDisjunctionTree (productBlockSet B (k + 1)) Set.univ
      (productObjVec w (k + 1)) (((k + 1 : ℕ) : ℝ) * β) M T) :
    IsValidDisjunctionTree (productBlockSet B k) Set.univ
      (productObjVec w k) ((k : ℝ) * β) M' (contractBlock t₀ u T) := by
  induction T generalizing M M' with
  | leaf =>
    rcases hValid with hEmpty | hBound
    · left; rw [Set.eq_empty_iff_forall_notMem] at hEmpty ⊢
      exact fun y hy ↦ hEmpty (insertBlockVec t₀ u y) (hReg y hy)
    · right; intro y hy
      have hle := hBound (insertBlockVec t₀ u y) (hReg y hy)
      rw [productObjVec_dotProduct_insertBlockVec, huVal] at hle; push_cast at hle; linarith
  | branch idx sp left right ihL ihR =>
    obtain ⟨rfl, hZL, hZR⟩ := hZero
    obtain ⟨_, hValL, hValR⟩ := hValid
    set s : Fin (k + 1) := ⟨idx.val / d, div_lt_left_of_fin_mul idx⟩
    set i : Fin d := ⟨idx.val % d, Nat.mod_lt idx.val (pos_right_of_fin_mul idx)⟩
    have hidx : blockCoordIdx s i = idx := (blockEquiv (k + 1) d).right_inv idx
    dsimp [contractBlock]
    by_cases hs : s = t₀
    · rw [dite_eq_left hs]
      by_cases hui : u i ≤ ((0 : ℤ) : ℝ)
      · rw [ite_eq_left hui]; refine ihL hZL (fun y hy ↦ ?_) hValL
        rw [BBNode.rawRegion_child0]; refine ⟨hReg y hy, ?_⟩
        rw [← hidx, hs, insertBlockVec_self]; exact hui
      · rw [ite_eq_right hui]
        have hui1 : u i = 1 := (huBin i).resolve_left fun h0 ↦ hui (by simp [h0])
        refine ihR hZR (fun y hy ↦ ?_) hValR
        rw [BBNode.rawRegion_child1]; refine ⟨hReg y hy, ?_⟩
        rw [← hidx, hs, insertBlockVec_self, hui1]; norm_num
    · rw [dite_eq_right hs]
      refine ⟨Set.mem_univ _, ihL hZL (fun y hy ↦ ?_) hValL, ihR hZR (fun y hy ↦ ?_) hValR⟩
      · rw [BBNode.rawRegion_child0] at hy ⊢
        exact ⟨hReg y hy.1, by rw [← hidx, insertBlockVec_ne t₀ s hs u y i]; exact hy.2⟩
      · rw [BBNode.rawRegion_child1] at hy ⊢
        exact ⟨hReg y hy.1, by rw [← hidx, insertBlockVec_ne t₀ s hs u y i]; exact hy.2⟩

/-- Variable-disjunction tree lower bound for `productBlockSet B m`: under an LP integrality gap
and coordinatewise $\beta$-optimal binary diversity, every `0`-split disjunction tree solving the
$m$-block product problem has at least $2^{m + 1} - 1$ nodes. -/
theorem two_pow_succ_sub_one_le_nodeCount_of_productBlockSet {d : ℕ} {B : Set (Fin d → ℝ)}
    (hBne : B.Nonempty) (hBcomp : IsCompact B) (w : Fin d → ℝ)
    (hGap : sSup ((fun x ↦ w ⬝ᵥ x) '' (B ∩ {x | Optimization.IsBinaryVec x})) <
      sSup ((fun x ↦ w ⬝ᵥ x) '' B))
    (hDiv : ∀ i : Fin d, ∃ u ∈ B ∩ {x | Optimization.IsBinaryVec x},
      ∃ v ∈ B ∩ {x | Optimization.IsBinaryVec x},
        w ⬝ᵥ u = sSup ((fun x ↦ w ⬝ᵥ x) '' (B ∩ {x | Optimization.IsBinaryVec x})) ∧
        w ⬝ᵥ v = sSup ((fun x ↦ w ⬝ᵥ x) '' (B ∩ {x | Optimization.IsBinaryVec x})) ∧
        u i ≠ v i)
    (m : ℕ) (T : BBSearchTree (m * d)) (hZero : T.AllSplitZero)
    (hValid : IsValidDisjunctionTree (productBlockSet B m) Set.univ (productObjVec w m)
      ((m : ℝ) * sSup ((fun x ↦ w ⬝ᵥ x) '' (B ∩ {x | Optimization.IsBinaryVec x})))
      BBNode.root T) : 2 ^ (m + 1) - 1 ≤ T.nodeCount := by
  set BInt := B ∩ {x : Fin d → ℝ | Optimization.IsBinaryVec x}
  set β := sSup ((fun x ↦ w ⬝ᵥ x) '' BInt)
  obtain ⟨xLP, hxLPB, hxLPMax⟩ :=
    hBcomp.exists_isMaxOn hBne (continuous_dotProduct_const w).continuousOn
  have hsSupB : sSup ((fun x ↦ w ⬝ᵥ x) '' B) = w ⬝ᵥ xLP := le_antisymm
    (csSup_le (hBne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact isMaxOn_iff.mp hxLPMax y hy))
    (le_csSup (bddAbove_dotProduct_image_of_isBounded w hBcomp.isBounded) ⟨xLP, hxLPB, rfl⟩)
  have hβlt : β < w ⬝ᵥ xLP := hsSupB ▸ hGap
  induction m with
  | zero => simpa using T.one_le_nodeCount
  | succ k ih =>
    cases T with
    | leaf =>
      exfalso
      have hxFullMem : repeatBlockVec xLP (k + 1) ∈
          BBNode.rawRegion (productBlockSet B (k + 1)) BBNode.root :=
        by simpa using repeatBlockVec_mem_productBlockSet hxLPB (k + 1)
      rcases hValid with hEmpty | hBound
      · exact Set.eq_empty_iff_forall_notMem.mp hEmpty _ hxFullMem
      · have hle := hBound _ hxFullMem
        rw [productObjVec_dotProduct_repeatBlockVec] at hle
        exact lt_irrefl _ ((mul_lt_mul_of_pos_left hβlt (by positivity)).trans_le hle)
    | branch idx sp left right =>
      obtain ⟨rfl, hZL, hZR⟩ := hZero; obtain ⟨_, hValL, hValR⟩ := hValid
      let t₀ : Fin (k + 1) := ⟨idx.val / d, div_lt_left_of_fin_mul idx⟩
      let i₀ : Fin d := ⟨idx.val % d, Nat.mod_lt idx.val (pos_right_of_fin_mul idx)⟩
      have hidx : blockCoordIdx t₀ i₀ = idx := (blockEquiv (k + 1) d).right_inv idx
      obtain ⟨u, huBInt, v, hvBInt, huVal, hvVal, huvNe⟩ := hDiv i₀
      have hPair : ∃ u₀ ∈ BInt, ∃ v₁ ∈ BInt,
          w ⬝ᵥ u₀ = β ∧ w ⬝ᵥ v₁ = β ∧ u₀ i₀ = 0 ∧ v₁ i₀ = 1 := by
        rcases huBInt.2 i₀ with hu0 | hu1 <;> rcases hvBInt.2 i₀ with hv0 | hv1
        · exact False.elim (huvNe (hu0.trans hv0.symm))
        · exact ⟨u, huBInt, v, hvBInt, huVal, hvVal, hu0, hv1⟩
        · exact ⟨v, hvBInt, u, huBInt, hvVal, huVal, hv0, hu1⟩
        · exact False.elim (huvNe (hu1.trans hv1.symm))
      obtain ⟨u₀, hu₀Mem, v₁, hv₁Mem, hu₀Val, hv₁Val, hu₀Zero, hv₁One⟩ := hPair
      have hLValid : IsValidDisjunctionTree (productBlockSet B k) Set.univ (productObjVec w k)
          ((k : ℝ) * β) BBNode.root (contractBlock t₀ u₀ left) :=
        contractBlock_isValidDisjunctionTree t₀ hu₀Mem.2 hu₀Val hZL (fun y hy ↦ by
          rw [BBNode.rawRegion_root] at hy; rw [BBNode.rawRegion_child0, BBNode.rawRegion_root]
          exact ⟨insertBlockVec_mem_productBlockSet t₀ hu₀Mem.1 hy,
            by rw [← hidx, insertBlockVec_self, hu₀Zero]; norm_num⟩) hValL
      have hRValid : IsValidDisjunctionTree (productBlockSet B k) Set.univ (productObjVec w k)
          ((k : ℝ) * β) BBNode.root (contractBlock t₀ v₁ right) :=
        contractBlock_isValidDisjunctionTree t₀ hv₁Mem.2 hv₁Val hZR (fun y hy ↦ by
          rw [BBNode.rawRegion_root] at hy; rw [BBNode.rawRegion_child1, BBNode.rawRegion_root]
          exact ⟨insertBlockVec_mem_productBlockSet t₀ hv₁Mem.1 hy,
            by rw [← hidx, insertBlockVec_self, hv₁One]; norm_num⟩) hValR
      have hCntL := (ih _ (contractBlock_allSplitZero t₀ u₀ hZL) hLValid).trans
        (contractBlock_nodeCount_le t₀ u₀ left)
      have hCntR := (ih _ (contractBlock_allSplitZero t₀ v₁ hZR) hRValid).trans
        (contractBlock_nodeCount_le t₀ v₁ right)
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      simp only [BBSearchTree.nodeCount_branch]; omega

/-- **Product-Gadget Mixed-Integer Optimum and Variable-Disjunction Tree Lower Bound.**
Let $B \subseteq [0, 1]^d$ be a nonempty compact convex set, let $\mathbf{w} \in \mathbb{R}^d$,
and let $\beta = \sup \{\langle \mathbf{w}, \mathbf{x} \rangle : \mathbf{x} \in B \cap
\{0, 1\}^d\}$. If $\sup_{\mathbf{x} \in B} \langle \mathbf{w}, \mathbf{x} \rangle > \beta$ and
for every coordinate $i \in \{0, \dots, d - 1\}$ there exist binary vectors $\mathbf{u}, \mathbf{v}
\in B \cap \{0, 1\}^d$ with $\langle \mathbf{w}, \mathbf{u} \rangle = \langle \mathbf{w},
\mathbf{v} \rangle = \beta$ and $u_i \ne v_i$, then for every $m \in \mathbb{N}$:
1. $B^m$ is a nonempty compact convex subset of $[0, 1]^{m d}$, $B \cap \{0, 1\}^d$ and
   $B^m \cap \{0, 1\}^{m d}$ are nonempty, and the mixed-integer optimal value over
   $B^m \cap \{0, 1\}^{m d}$ equals $m \beta$;
2. Every variable-disjunction B&B tree (`T.AllSplitZero`) certifying upper bound $m \beta$ over
   $B^m$ has at least $2^{m + 1} - 1$ nodes. -/
theorem product_gadget {d : ℕ} {B : Set (Fin d → ℝ)} (hBne : B.Nonempty) (hBcomp : IsCompact B)
    (hBconv : Convex ℝ B) (hBsub : B ⊆ Set.Icc 0 1) (w : Fin d → ℝ)
    (hGap : sSup ((fun x ↦ w ⬝ᵥ x) '' (B ∩ {x | Optimization.IsBinaryVec x})) <
      sSup ((fun x ↦ w ⬝ᵥ x) '' B))
    (hDiv : ∀ i : Fin d, ∃ u ∈ B ∩ {x | Optimization.IsBinaryVec x},
      ∃ v ∈ B ∩ {x | Optimization.IsBinaryVec x},
        w ⬝ᵥ u = sSup ((fun x ↦ w ⬝ᵥ x) '' (B ∩ {x | Optimization.IsBinaryVec x})) ∧
        w ⬝ᵥ v = sSup ((fun x ↦ w ⬝ᵥ x) '' (B ∩ {x | Optimization.IsBinaryVec x})) ∧
        u i ≠ v i)
    (m : ℕ) :
    let BInt := B ∩ {x : Fin d → ℝ | Optimization.IsBinaryVec x}
    let β := sSup ((fun x ↦ w ⬝ᵥ x) '' BInt)
    Convex ℝ (productBlockSet B m) ∧ productBlockSet B m ⊆ Set.Icc 0 1 ∧
      BInt.Nonempty ∧ (productBlockSet B m ∩ {x | Optimization.IsBinaryVec x}).Nonempty ∧
      sSup ((fun x ↦ productObjVec w m ⬝ᵥ x) ''
        (productBlockSet B m ∩ {x | Optimization.IsBinaryVec x})) = (m : ℝ) * β ∧
      ∀ T : BBSearchTree (m * d), T.AllSplitZero →
        IsValidDisjunctionTree (productBlockSet B m) Set.univ (productObjVec w m) ((m : ℝ) * β)
          BBNode.root T → 2 ^ (m + 1) - 1 ≤ T.nodeCount := by
  intro BInt β
  have hdPos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exfalso
      have hEq : B ∩ {x : Fin 0 → ℝ | Optimization.IsBinaryVec x} = B :=
        Set.ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, fun i ↦ Fin.elim0 i⟩⟩
      have hGap' := hGap; rw [hEq] at hGap'; exact lt_irrefl _ hGap'
    · exact hd
  obtain ⟨uStar, huStarMem, _, _, huStarVal, _, _⟩ := hDiv ⟨0, hdPos⟩
  have hProdIntMem :
      repeatBlockVec uStar m ∈ productBlockSet B m ∩ {x | Optimization.IsBinaryVec x} :=
    ⟨repeatBlockVec_mem_productBlockSet huStarMem.1 m, isBinaryVec_repeatBlockVec huStarMem.2 m⟩
  have hBddBInt : BddAbove ((fun x ↦ w ⬝ᵥ x) '' BInt) :=
    bddAbove_dotProduct_image_of_isBounded w
      (isCompact_Icc.isBounded.subset (Set.inter_subset_left.trans hBsub))
  have hUpper : ∀ x ∈ productBlockSet B m ∩ {x | Optimization.IsBinaryVec x},
      productObjVec w m ⬝ᵥ x ≤ (m : ℝ) * β := fun x ⟨hxB, hxBin⟩ ↦ by
    rw [productObjVec_dotProduct]
    calc ∑ t : Fin m, w ⬝ᵥ (fun i : Fin d ↦ x (blockCoordIdx t i))
        ≤ ∑ _t : Fin m, β := Finset.sum_le_sum fun t _ ↦
          le_csSup hBddBInt ⟨_, ⟨hxB t, fun i ↦ hxBin (blockCoordIdx t i)⟩, rfl⟩
      _ = (m : ℝ) * β := by simp
  have hAttain : productObjVec w m ⬝ᵥ repeatBlockVec uStar m = (m : ℝ) * β := by
    rw [productObjVec_dotProduct_repeatBlockVec]; exact congrArg ((m : ℝ) * ·) huStarVal
  have hsSupEq : sSup ((fun x ↦ productObjVec w m ⬝ᵥ x) ''
      (productBlockSet B m ∩ {x | Optimization.IsBinaryVec x})) = (m : ℝ) * β :=
    le_antisymm (csSup_le ⟨_, _, hProdIntMem, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hUpper x hx))
      (hAttain ▸ le_csSup ⟨(m : ℝ) * β, by rintro _ ⟨x, hx, rfl⟩; exact hUpper x hx⟩
        ⟨_, hProdIntMem, rfl⟩)
  exact ⟨convex_productBlockSet hBconv m, productBlockSet_subset_Icc hBsub m, ⟨uStar, huStarMem⟩,
    ⟨_, hProdIntMem⟩, hsSupEq, fun T hZ hV ↦
      two_pow_succ_sub_one_le_nodeCount_of_productBlockSet hBne hBcomp w hGap hDiv m T hZ hV⟩

/-! ### 2. Disjoint-Triangle Stability MILP and Cut Perturbation Separation -/

lemma triVar_lt {n : ℕ} (t : Fin (n / 3)) (i : Fin 3) :
    t.val * 3 + i.val < n := by
  have h1 : t.val * 3 + i.val < (n / 3) * 3 := blockCoord_lt t i
  have h2 : (n / 3) * 3 ≤ n := by have := Nat.mul_div_le n 3; omega
  omega

/-- Variable index `t * 3 + i` in `Fin n` for triangle block `t : Fin (n / 3)` and vertex
`i : Fin 3`. -/
def triVarIdx {n : ℕ} (t : Fin (n / 3)) (i : Fin 3) : Fin n :=
  ⟨t.val * 3 + i.val, triVar_lt t i⟩

private lemma triVarIdx_inj {n : ℕ} {t₁ t₂ : Fin (n / 3)} {i₁ i₂ : Fin 3}
    (h : triVarIdx t₁ i₁ = triVarIdx t₂ i₂) : t₁ = t₂ ∧ i₁ = i₂ := by
  have hval : t₁.val * 3 + i₁.val = t₂.val * 3 + i₂.val := congr_arg Fin.val h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Row inequalities for block `t` of `triangleStabilityMILP n`. -/
def triangleBlockRowCut (n : ℕ) (t : Fin (n / 3)) (q : ℕ) : LinearCut n :=
  match q with
  | 0 => ⟨Pi.single (triVarIdx t 0) 1 + Pi.single (triVarIdx t 1) 1, 1⟩
  | 1 => ⟨Pi.single (triVarIdx t 0) 1 + Pi.single (triVarIdx t 2) 1, 1⟩
  | 2 => ⟨Pi.single (triVarIdx t 1) 1 + Pi.single (triVarIdx t 2) 1, 1⟩
  | 3 => ⟨Pi.single (triVarIdx t 0) 1, 1⟩
  | 4 => ⟨Pi.single (triVarIdx t 1) 1, 1⟩
  | 5 => ⟨Pi.single (triVarIdx t 2) 1, 1⟩
  | 6 => ⟨Pi.single (triVarIdx t 0) (-1), 0⟩
  | 7 => ⟨Pi.single (triVarIdx t 1) (-1), 0⟩
  | _ => ⟨Pi.single (triVarIdx t 2) (-1), 0⟩

/-- Indexed row inequality of `triangleStabilityMILP n`. -/
def triangleRowCut (n : ℕ) (row : Fin (9 * (n / 3) + 2 * (n - 3 * (n / 3)))) : LinearCut n :=
  if h : row.val < 9 * (n / 3) then
    triangleBlockRowCut n ⟨row.val / 9, by omega⟩ (row.val % 9)
  else
    let rem := row.val - 9 * (n / 3)
    let pIdx : Fin n := ⟨3 * (n / 3) + rem / 2, by omega⟩
    if rem % 2 = 0 then ⟨Pi.single pIdx 1, 0⟩ else ⟨Pi.single pIdx (-1), 0⟩

/-- Disjoint-triangle stability MILP on `n` variables with `m = n / 3` triangle blocks and
`r = n - 3 m` zero-padded coordinates: maximizes $\sum_{t=0}^{m-1} (x_{t,0} + x_{t,1} + x_{t,2})$
subject to pairwise edge constraints $x_{t,i} + x_{t,j} \le 1$, box bounds $0 \le x_{t,i} \le 1$,
zero padding $x_k = 0$ for $k \ge 3 m$, and integrality on the first $3 m$ variables. -/
def triangleStabilityMILP (n : ℕ) :
    MILPInstance (9 * (n / 3) + 2 * (n - 3 * (n / 3))) n where
  A row j := (triangleRowCut n row).α j
  b row := (triangleRowCut n row).β
  c j := if j.val < 3 * (n / 3) then 1 else 0
  n₁ := 3 * (n / 3)

/-- Single-block fractional stable-set polytope
$P_{\triangle} = \{\mathbf{z} \in [0, 1]^3 : z_0 + z_1 \le 1,\, z_0 + z_2 \le 1,\,
z_1 + z_2 \le 1\}$. -/
def IsTriangleBlockLP (z : Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 3, 0 ≤ z i ∧ z i ≤ 1) ∧
    z 0 + z 1 ≤ 1 ∧ z 0 + z 2 ≤ 1 ∧ z 1 + z 2 ≤ 1

private lemma pi_single_dotProduct {n : ℕ} (j : Fin n) (a : ℝ) (x : Fin n → ℝ) :
    Pi.single j a ⬝ᵥ x = a * x j := by simp

private lemma exists_triVarIdx_of_lt {n : ℕ} {j : Fin n} (hj : j.val < 3 * (n / 3)) :
    ∃ (t : Fin (n / 3)) (i : Fin 3), triVarIdx t i = j :=
  ⟨⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩, by ext; dsimp [triVarIdx]; omega⟩

lemma mem_triangleStabilityMILP_lpRegion_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ (triangleStabilityMILP n).lpRegion ↔
      (∀ t : Fin (n / 3), IsTriangleBlockLP (fun i : Fin 3 ↦ x (triVarIdx t i))) ∧
        ∀ j : Fin n, 3 * (n / 3) ≤ j.val → x j = 0 := by
  rw [MILPInstance.mem_lpRegion_iff, Pi.le_def]
  change (∀ row : Fin (9 * (n / 3) + 2 * (n - 3 * (n / 3))),
      (triangleRowCut n row).α ⬝ᵥ x ≤ (triangleRowCut n row).β) ↔ _
  constructor
  · intro hRows; refine ⟨fun t ↦ ?_, fun j hj ↦ ?_⟩
    · have hrow (q : ℕ) (hq : q < 9) :
          (triangleBlockRowCut n t q).α ⬝ᵥ x ≤ (triangleBlockRowCut n t q).β := by
        let r : Fin (9 * (n / 3) + 2 * (n - 3 * (n / 3))) := ⟨9 * t.val + q, by omega⟩
        have hrlt : r.val < 9 * (n / 3) := by dsimp [r]; omega
        have htEq : (⟨r.val / 9, by omega⟩ : Fin (n / 3)) = t := by ext; dsimp [r]; omega
        have hqEq : r.val % 9 = q := by dsimp [r]; omega
        have h := hRows r; dsimp [triangleRowCut] at h; rwa [dite_eq_left hrlt, htEq, hqEq] at h
      have h0 := hrow 0 (by omega); have h1 := hrow 1 (by omega); have h2 := hrow 2 (by omega)
      have h3 := hrow 3 (by omega); have h4 := hrow 4 (by omega); have h5 := hrow 5 (by omega)
      have h6 := hrow 6 (by omega); have h7 := hrow 7 (by omega); have h8 := hrow 8 (by omega)
      simp only [triangleBlockRowCut, add_dotProduct, pi_single_dotProduct, one_mul, neg_one_mul]
        at h0 h1 h2 h3 h4 h5 h6 h7 h8
      refine ⟨fun i ↦ ?_, h0, h1, h2⟩
      match i with
      | ⟨0, _⟩ => exact ⟨by dsimp; linarith, h3⟩
      | ⟨1, _⟩ => exact ⟨by dsimp; linarith, h4⟩
      | ⟨2, _⟩ => exact ⟨by dsimp; linarith, h5⟩
    · let rem := 2 * (j.val - 3 * (n / 3))
      let r0 : Fin (9 * (n / 3) + 2 * (n - 3 * (n / 3))) := ⟨9 * (n / 3) + rem, by omega⟩
      let r1 : Fin (9 * (n / 3) + 2 * (n - 3 * (n / 3))) := ⟨9 * (n / 3) + rem + 1, by omega⟩
      have hn0 : ¬ r0.val < 9 * (n / 3) := by dsimp [r0]; omega
      have hn1 : ¬ r1.val < 9 * (n / 3) := by dsimp [r1]; omega
      have hp0 := hRows r0; have hp1 := hRows r1
      dsimp [triangleRowCut] at hp0 hp1
      rw [dite_eq_right hn0] at hp0; rw [dite_eq_right hn1] at hp1
      have hmod0 : (r0.val - 9 * (n / 3)) % 2 = 0 := by dsimp [r0, rem]; omega
      have hmod1 : (r1.val - 9 * (n / 3)) % 2 ≠ 0 := by dsimp [r1, rem]; omega
      have hj0 : (⟨3 * (n / 3) + (r0.val - 9 * (n / 3)) / 2, by omega⟩ : Fin n) = j := by
        ext; dsimp [r0, rem]; omega
      have hj1 : (⟨3 * (n / 3) + (r1.val - 9 * (n / 3)) / 2, by omega⟩ : Fin n) = j := by
        ext; dsimp [r1, rem]; omega
      rw [ite_eq_left hmod0, hj0] at hp0; rw [ite_eq_right hmod1, hj1] at hp1
      simp only [pi_single_dotProduct, one_mul, neg_one_mul] at hp0 hp1; linarith
  · rintro ⟨hBlk, hPad⟩ row; dsimp [triangleRowCut]
    by_cases hlt : row.val < 9 * (n / 3)
    · rw [dite_eq_left hlt]
      obtain ⟨hBox, h01, h02, h12⟩ := hBlk ⟨row.val / 9, by omega⟩
      have hb0 := hBox 0; have hb1 := hBox 1; have hb2 := hBox 2
      dsimp at h01 h02 h12 hb0 hb1 hb2
      set q := row.val % 9; have hq : q < 9 := Nat.mod_lt _ (by omega)
      interval_cases q <;>
        simp only [triangleBlockRowCut, add_dotProduct, pi_single_dotProduct, one_mul,
          neg_one_mul] <;> linarith
    · rw [dite_eq_right hlt]
      have hpZero := hPad ⟨3 * (n / 3) + (row.val - 9 * (n / 3)) / 2, by omega⟩ (by dsimp; omega)
      split_ifs <;> simp [hpZero]

/-- `triangleStabilityMILP n` is a $0$--$1$ MILP. -/
theorem isZeroOneMILP_triangleStabilityMILP (n : ℕ) :
    (triangleStabilityMILP n).IsZeroOneMILP := by
  rw [MILPInstance.isZeroOneMILP_iff]; intro x hx j hj
  rw [MILPInstance.mem_intVarSet_iff] at hj
  obtain ⟨t, i, rfl⟩ := exists_triVarIdx_of_lt hj
  exact ((mem_triangleStabilityMILP_lpRegion_iff.mp hx).1 t).1 i

/-- The LP relaxation of `triangleStabilityMILP n` lies in `[0, 1]^n` and is bounded. -/
theorem isBounded_triangleStabilityMILP_lpRegion (n : ℕ) :
    Bornology.IsBounded (triangleStabilityMILP n).lpRegion := by
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).isBounded.subset fun x hx ↦ ?_
  obtain ⟨hBlk, hPad⟩ := mem_triangleStabilityMILP_lpRegion_iff.mp hx
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> by_cases hj : j.val < 3 * (n / 3)
  · obtain ⟨t, i, rfl⟩ := exists_triVarIdx_of_lt hj; exact ((hBlk t).1 i).1
  · simp [hPad j (by omega)]
  · obtain ⟨t, i, rfl⟩ := exists_triVarIdx_of_lt hj; exact ((hBlk t).1 i).2
  · rw [hPad j (by omega)]; exact zero_le_one

/-- Objective decomposition on `triangleStabilityMILP n` into a sum over the `n / 3` triangle
blocks. -/
theorem triangleStabilityMILP_c_dotProduct (n : ℕ) (x : Fin n → ℝ) :
    (triangleStabilityMILP n).c ⬝ᵥ x =
      ∑ t : Fin (n / 3), (x (triVarIdx t 0) + x (triVarIdx t 1) + x (triVarIdx t 2)) := by
  let xProj : Fin ((n / 3) * 3) → ℝ := fun idx ↦
    x ⟨idx.val, lt_of_lt_of_le idx.isLt (by have := Nat.mul_div_le n 3; omega)⟩
  have hL : (triangleStabilityMILP n).c ⬝ᵥ x =
      productObjVec (fun _ : Fin 3 ↦ (1 : ℝ)) (n / 3) ⬝ᵥ xProj := by
    change (∑ j : Fin n, (if j.val < 3 * (n / 3) then (1 : ℝ) else 0) * x j) =
      ∑ idx : Fin ((n / 3) * 3), 1 * xProj idx
    rw [show (∑ j : Fin n, (if j.val < 3 * (n / 3) then (1 : ℝ) else 0) * x j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < 3 * (n / 3)), x j by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring]
    symm; refine Finset.sum_nbij
      (fun idx : Fin ((n / 3) * 3) ↦
        (⟨idx.val, lt_of_lt_of_le idx.isLt (by have := Nat.mul_div_le n 3; omega)⟩ : Fin n))
      (fun idx _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change idx.val < 3 * (n / 3); have := idx.isLt; omega⟩)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
      (fun j hj ↦ ⟨⟨j.val, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun idx _ ↦ by simp [xProj])
  rw [hL, productObjVec_dotProduct]
  exact Finset.sum_congr rfl fun t _ ↦ by
    simp [Fin.sum_univ_three, dotProduct, xProj, blockCoordIdx, triVarIdx, add_assoc]

/-- Uncut root LP optimum of `triangleStabilityMILP n`: sets $1 / 2$ on all $3 \lfloor n / 3
\rfloor$ triangle coordinates and $0$ on the remaining padding coordinates. -/
noncomputable def triangleRootLPOpt (n : ℕ) : Fin n → ℝ :=
  fun j ↦ if j.val < 3 * (n / 3) then (1 / 2 : ℝ) else 0

lemma triangleRootLPOpt_triVarIdx {n : ℕ} (t : Fin (n / 3)) (i : Fin 3) :
    triangleRootLPOpt n (triVarIdx t i) = 1 / 2 := by
  have hlt : (triVarIdx t i).val < 3 * (n / 3) := by
    dsimp [triVarIdx]; have := blockCoord_lt t i; omega
  simp [triangleRootLPOpt, hlt]

theorem mem_lpRegion_triangleRootLPOpt (n : ℕ) :
    triangleRootLPOpt n ∈ (triangleStabilityMILP n).lpRegion := by
  rw [mem_triangleStabilityMILP_lpRegion_iff]
  refine ⟨fun t ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [IsTriangleBlockLP, triangleRootLPOpt_triVarIdx]
    exact ⟨fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num⟩
  · simp [triangleRootLPOpt, show ¬ j.val < 3 * (n / 3) by omega]

/-- `triangleRootLPOpt n` is the unique optimal LP solution of `triangleStabilityMILP n` at the
root before adding any cuts, with objective value $3 \lfloor n / 3 \rfloor / 2$. -/
theorem lpOptSet_root_triangleStabilityMILP (n : ℕ) :
    (BBNode.root : BBNode n).lpOptSet (triangleStabilityMILP n) ∅ = {triangleRootLPOpt n} ∧
      (triangleStabilityMILP n).rootLPVal = 3 * ((n / 3 : ℕ) : ℝ) / 2 := by
  have hxMem : triangleRootLPOpt n ∈ (BBNode.root : BBNode n).region (triangleStabilityMILP n) ∅ :=
    by simpa using mem_lpRegion_triangleRootLPOpt n
  have hxVal : (triangleStabilityMILP n).c ⬝ᵥ triangleRootLPOpt n =
      3 * ((n / 3 : ℕ) : ℝ) / 2 := by
    rw [triangleStabilityMILP_c_dotProduct]; simp only [triangleRootLPOpt_triVarIdx]
    have hsum : (∑ _t : Fin (n / 3), ((1 / 2 : ℝ) + 1 / 2 + 1 / 2)) =
        ((n / 3 : ℕ) : ℝ) * (3 / 2) := by norm_num
    linarith
  have hBlockLe (y : Fin n → ℝ) (hy : y ∈ (triangleStabilityMILP n).lpRegion) (t : Fin (n / 3)) :
      y (triVarIdx t 0) + y (triVarIdx t 1) + y (triVarIdx t 2) ≤ 3 / 2 := by
    obtain ⟨_, h01, h02, h12⟩ := (mem_triangleStabilityMILP_lpRegion_iff.mp hy).1 t; linarith
  have hStrict : ∀ y ∈ (BBNode.root : BBNode n).region (triangleStabilityMILP n) ∅,
      y ≠ triangleRootLPOpt n →
      (triangleStabilityMILP n).c ⬝ᵥ y < 3 * ((n / 3 : ℕ) : ℝ) / 2 := by
    intro y hy hne
    have hyLP : y ∈ (triangleStabilityMILP n).lpRegion := by simpa using hy
    obtain ⟨hBlk, hPad⟩ := mem_triangleStabilityMILP_lpRegion_iff.mp hyLP
    have hexBlock : ∃ t₀ : Fin (n / 3),
        y (triVarIdx t₀ 0) + y (triVarIdx t₀ 1) + y (triVarIdx t₀ 2) < 3 / 2 := by
      by_contra hAllGe; push Not at hAllGe; apply hne; ext j
      by_cases hj : j.val < 3 * (n / 3)
      · obtain ⟨t, i, rfl⟩ := exists_triVarIdx_of_lt hj
        obtain ⟨_, h01, h02, h12⟩ := hBlk t; dsimp at h01 h02 h12
        have hge := hAllGe t
        have hHalf : y (triVarIdx t i) = 1 / 2 := by
          fin_cases i
          · change y (triVarIdx t 0) = 1 / 2; linarith
          · change y (triVarIdx t 1) = 1 / 2; linarith
          · change y (triVarIdx t 2) = 1 / 2; linarith
        rw [hHalf, triangleRootLPOpt_triVarIdx]
      · simp [triangleRootLPOpt, hj, hPad j (by omega)]
    obtain ⟨t₀, ht₀⟩ := hexBlock; rw [triangleStabilityMILP_c_dotProduct]
    exact (Finset.sum_lt_sum (fun t _ ↦ hBlockLe y hyLP t)
      ⟨t₀, Finset.mem_univ t₀, ht₀⟩).trans_eq (by simp; ring)
  refine ⟨BBNode.lpOptSet_eq_singleton_of_strict_max hxMem hxVal hStrict, ?_⟩
  refine (triangleStabilityMILP n).rootLPVal_eq_of_mem_of_forall_le
    (mem_lpRegion_triangleRootLPOpt n) (fun y hy ↦ ?_) hxVal
  rw [triangleStabilityMILP_c_dotProduct]
  exact (Finset.sum_le_sum fun t _ ↦ hBlockLe y hy t).trans_eq (by simp; ring)

/-- Canonical integral optimum of `triangleStabilityMILP n`: sets $(1, 0, 0)$ on each block. -/
def triangleIntegralOpt (n : ℕ) : Fin n → ℝ :=
  fun j ↦ if j.val < 3 * (n / 3) ∧ j.val % 3 = 0 then 1 else 0

private lemma triangleIntegralOpt_triVarIdx {n : ℕ} (t : Fin (n / 3)) (i : Fin 3) :
    triangleIntegralOpt n (triVarIdx t i) = if i.val = 0 then 1 else 0 := by
  have hlt : (triVarIdx t i).val < 3 * (n / 3) := by
    dsimp [triVarIdx]; have := blockCoord_lt t i; omega
  have hmod : (triVarIdx t i).val % 3 = i.val := by dsimp [triVarIdx]; omega
  simp [triangleIntegralOpt, hlt, hmod]

theorem mem_mipRegion_triangleIntegralOpt (n : ℕ) :
    triangleIntegralOpt n ∈ (triangleStabilityMILP n).mipRegion := by
  rw [MILPInstance.mem_mipRegion_iff, mem_triangleStabilityMILP_lpRegion_iff]
  refine ⟨⟨fun t ↦ ?_, fun j hj ↦ ?_⟩, fun j _ ↦ ?_⟩
  · simp only [IsTriangleBlockLP, triangleIntegralOpt_triVarIdx]
    refine ⟨fun i ↦ ?_, by norm_num, by norm_num, by norm_num⟩; fin_cases i <;> norm_num
  · simp [triangleIntegralOpt, show ¬ j.val < 3 * (n / 3) by omega]
  · dsimp [triangleIntegralOpt]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]

private lemma triangle_binary_sum_le_one {z : Fin 3 → ℝ} (hLP : IsTriangleBlockLP z)
    (hBin : ∀ i : Fin 3, Optimization.IsBinary (z i)) : z 0 + z 1 + z 2 ≤ 1 := by
  obtain ⟨_, h01, h02, h12⟩ := hLP
  rcases hBin 0 with hz0 | hz0 <;> rcases hBin 1 with hz1 | hz1 <;>
    rcases hBin 2 with hz2 | hz2 <;> linarith

/-- The mixed-integer optimal value of `triangleStabilityMILP n` equals $\lfloor n / 3 \rfloor$. -/
theorem mipOptVal_triangleStabilityMILP (n : ℕ) :
    (triangleStabilityMILP n).mipOptVal = ((n / 3 : ℕ) : ℝ) := by
  refine (triangleStabilityMILP n).mipOptVal_eq_of_mem_of_forall_le
    (mem_mipRegion_triangleIntegralOpt n) (fun x hx ↦ ?_) ?_
  · obtain ⟨hBlk, _⟩ := mem_triangleStabilityMILP_lpRegion_iff.mp hx.1
    rw [triangleStabilityMILP_c_dotProduct]
    refine (Finset.sum_le_sum fun t _ ↦ triangle_binary_sum_le_one (hBlk t) fun i ↦ ?_).trans_eq
      (by simp)
    refine (isZeroOneMILP_triangleStabilityMILP n).isBinary_of_mem_mipRegion hx ?_
    rw [MILPInstance.mem_intVarSet_iff]; dsimp [triangleStabilityMILP, triVarIdx]
    have := blockCoord_lt t i; omega
  · rw [triangleStabilityMILP_c_dotProduct]; simp [triangleIntegralOpt_triVarIdx]

/-- Normal vector $\mathbf{e}_{t,0} + \mathbf{e}_{t,1} + \mathbf{e}_{t,2}$ on block `t`. -/
def blockIndicatorVec (n : ℕ) (t : Fin (n / 3)) : Fin n → ℝ :=
  Pi.single (triVarIdx t 0) 1 + Pi.single (triVarIdx t 1) 1 + Pi.single (triVarIdx t 2) 1

lemma blockIndicatorVec_dotProduct {n : ℕ} (t : Fin (n / 3)) (x : Fin n → ℝ) :
    blockIndicatorVec n t ⬝ᵥ x = x (triVarIdx t 0) + x (triVarIdx t 1) + x (triVarIdx t 2) := by
  simp [blockIndicatorVec, add_dotProduct]

private lemma triVarIdx_ne {n : ℕ} (t : Fin (n / 3)) {i j : Fin 3} (hij : i ≠ j) :
    triVarIdx t i ≠ triVarIdx t j := fun h ↦ hij (triVarIdx_inj h).2

private lemma blockIndicatorVec_apply_triVarIdx {n : ℕ} (t s : Fin (n / 3)) (i : Fin 3) :
    blockIndicatorVec n t (triVarIdx s i) = if s = t then 1 else 0 := by
  dsimp [blockIndicatorVec]; by_cases hst : s = t
  · subst hst
    have h01 := triVarIdx_ne s (by decide : (0 : Fin 3) ≠ 1)
    have h02 := triVarIdx_ne s (by decide : (0 : Fin 3) ≠ 2)
    have h12 := triVarIdx_ne s (by decide : (1 : Fin 3) ≠ 2)
    fin_cases i <;> simp [h01, h01.symm, h02, h02.symm, h12, h12.symm]
  · have hne (k : Fin 3) : triVarIdx s i ≠ triVarIdx t k := fun h ↦ hst (triVarIdx_inj h).1
    simp [hst, hne 0, hne 1, hne 2]

theorem eucNorm_blockIndicatorVec {n : ℕ} (t : Fin (n / 3)) :
    eucNorm (blockIndicatorVec n t) = Real.sqrt 3 := by
  rw [eucNorm_eq_sqrt_sum]; congr 1
  have h01 := triVarIdx_ne t (by decide : (0 : Fin 3) ≠ 1)
  have h02 := triVarIdx_ne t (by decide : (0 : Fin 3) ≠ 2)
  have h12 := triVarIdx_ne t (by decide : (1 : Fin 3) ≠ 2)
  let S : Finset (Fin n) := {triVarIdx t 0, triVarIdx t 1, triVarIdx t 2}
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [blockIndicatorVec, hj.1, hj.2.1, hj.2.2]]
  dsimp [S]; rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  have hv0 := blockIndicatorVec_apply_triVarIdx t t 0
  have hv1 := blockIndicatorVec_apply_triVarIdx t t 1
  have hv2 := blockIndicatorVec_apply_triVarIdx t t 2
  simp only [↓reduceIte] at hv0 hv1 hv2; rw [hv0, hv1, hv2]; norm_num

/-- Exact triangle clique cut $x_{t,0} + x_{t,1} + x_{t,2} \le 1$ on block `t`. -/
def exactBlockCut (n : ℕ) (t : Fin (n / 3)) : LinearCut n := ⟨blockIndicatorVec n t, 1⟩

/-- Perturbed triangle clique cut $x_{t,0} + x_{t,1} + x_{t,2} \le 1 + \varepsilon'$ on block
`t`. -/
def perturbedBlockCut (n : ℕ) (ε' : ℝ) (t : Fin (n / 3)) : LinearCut n :=
  ⟨blockIndicatorVec n t, 1 + ε'⟩

private lemma exactBlockCut_injective (n : ℕ) :
    Function.Injective (exactBlockCut n) := fun t₁ t₂ h ↦ by
  simpa [exactBlockCut, blockIndicatorVec_apply_triVarIdx] using
    congr_fun (congr_arg LinearCut.α h) (triVarIdx t₁ 0)

private lemma perturbedBlockCut_injective (n : ℕ) (ε' : ℝ) :
    Function.Injective (perturbedBlockCut n ε') := fun t₁ t₂ h ↦ by
  simpa [perturbedBlockCut, blockIndicatorVec_apply_triVarIdx] using
    congr_fun (congr_arg LinearCut.α h) (triVarIdx t₁ 0)

/-- Exact root cut set $\mathcal{C} = \{x_{t,0} + x_{t,1} + x_{t,2} \le 1 : t \in [m]\}$. -/
noncomputable def exactTriangleCuts (n : ℕ) : Finset (LinearCut n) :=
  @Finset.image _ _ (Classical.decEq _) (exactBlockCut n) Finset.univ

/-- Perturbed root cut set $\widetilde{\mathcal{C}} = \{x_{t,0} + x_{t,1} + x_{t,2} \le
1 + \varepsilon' : t \in [m]\}$. -/
noncomputable def perturbedTriangleCuts (n : ℕ) (ε' : ℝ) : Finset (LinearCut n) :=
  @Finset.image _ _ (Classical.decEq _) (perturbedBlockCut n ε') Finset.univ

@[simp] lemma mem_exactTriangleCuts_iff {n : ℕ} {cut : LinearCut n} :
    cut ∈ exactTriangleCuts n ↔ ∃ t : Fin (n / 3), exactBlockCut n t = cut := by
  simp [exactTriangleCuts]

@[simp] lemma mem_perturbedTriangleCuts_iff {n : ℕ} {ε' : ℝ} {cut : LinearCut n} :
    cut ∈ perturbedTriangleCuts n ε' ↔ ∃ t : Fin (n / 3), perturbedBlockCut n ε' t = cut := by
  simp [perturbedTriangleCuts]

/-- Every cut in `exactTriangleCuts n` is a valid cutting plane violated at
`triangleRootLPOpt n`. -/
theorem isCuttingPlaneAt_exactBlockCut {n : ℕ} (t : Fin (n / 3)) :
    (exactBlockCut n t).IsCuttingPlaneAt (triangleStabilityMILP n) (triangleRootLPOpt n) := by
  rw [LinearCut.isCuttingPlaneAt_iff, LinearCut.isValidFor_iff]; refine ⟨fun x hx ↦ ?_, ?_⟩
  · obtain ⟨hBlk, _⟩ := mem_triangleStabilityMILP_lpRegion_iff.mp hx.1
    dsimp [exactBlockCut]; rw [blockIndicatorVec_dotProduct]
    refine triangle_binary_sum_le_one (hBlk t) fun i ↦
      (isZeroOneMILP_triangleStabilityMILP n).isBinary_of_mem_mipRegion hx ?_
    rw [MILPInstance.mem_intVarSet_iff]; dsimp [triangleStabilityMILP, triVarIdx]
    have := blockCoord_lt t i; omega
  · dsimp [exactBlockCut]; rw [blockIndicatorVec_dotProduct]
    simp only [triangleRootLPOpt_triVarIdx]; norm_num

/-- Every cut in `perturbedTriangleCuts n ε'` (for $0 \le \varepsilon' < 1 / 2$) is a valid cutting
plane violated at `triangleRootLPOpt n`. -/
theorem isCuttingPlaneAt_perturbedBlockCut {n : ℕ} {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε'lt : ε' < 1 / 2)
    (t : Fin (n / 3)) : (perturbedBlockCut n ε' t).IsCuttingPlaneAt (triangleStabilityMILP n)
      (triangleRootLPOpt n) := by
  rw [LinearCut.isCuttingPlaneAt_iff, LinearCut.isValidFor_iff]; refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hle1 := LinearCut.isValidFor_iff.mp
      (LinearCut.isCuttingPlaneAt_iff.mp (isCuttingPlaneAt_exactBlockCut t)).1 x hx
    dsimp [exactBlockCut, perturbedBlockCut] at hle1 ⊢; linarith
  · dsimp [perturbedBlockCut]; rw [blockIndicatorVec_dotProduct]
    simp only [triangleRootLPOpt_triVarIdx]; linarith

/-- Root LP value under `exactTriangleCuts n` equals $\lfloor n / 3 \rfloor$. -/
theorem lpOptVal_exactTriangleCuts (n : ℕ) :
    (triangleStabilityMILP n).lpOptVal (exactTriangleCuts n) = ((n / 3 : ℕ) : ℝ) := by
  have hValid : ∀ cut ∈ exactTriangleCuts n, cut.IsValidFor (triangleStabilityMILP n) := by
    intro cut hcut; obtain ⟨t, rfl⟩ := mem_exactTriangleCuts_iff.mp hcut
    exact (LinearCut.isCuttingPlaneAt_iff.mp (isCuttingPlaneAt_exactBlockCut t)).1
  refine (triangleStabilityMILP n).lpOptVal_eq_of_mem_of_forall_le
    ((triangleStabilityMILP n).mipRegion_subset_cutRegion hValid
      (mem_mipRegion_triangleIntegralOpt n)) (fun x hx ↦ ?_) ?_
  · rw [MILPInstance.mem_cutRegion_iff] at hx; rw [triangleStabilityMILP_c_dotProduct]
    calc ∑ t : Fin (n / 3), (x (triVarIdx t 0) + x (triVarIdx t 1) + x (triVarIdx t 2))
        ≤ ∑ _t : Fin (n / 3), (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
          simpa [exactBlockCut, blockIndicatorVec_dotProduct] using
            hx.2 (exactBlockCut n t) (mem_exactTriangleCuts_iff.mpr ⟨t, rfl⟩)
      _ = ((n / 3 : ℕ) : ℝ) := by simp
  · rw [triangleStabilityMILP_c_dotProduct]; simp [triangleIntegralOpt_triVarIdx]

/-- Perturbed root LP optimizer setting $(1 - \varepsilon', \varepsilon', \varepsilon')$ per
block. -/
def trianglePerturbedLPOpt (n : ℕ) (ε' : ℝ) : Fin n → ℝ :=
  fun j ↦ if j.val < 3 * (n / 3) then (if j.val % 3 = 0 then 1 - ε' else ε') else 0

private lemma trianglePerturbedLPOpt_triVarIdx {n : ℕ} (ε' : ℝ) (t : Fin (n / 3)) (i : Fin 3) :
    trianglePerturbedLPOpt n ε' (triVarIdx t i) = if i.val = 0 then 1 - ε' else ε' := by
  have hlt : (triVarIdx t i).val < 3 * (n / 3) := by
    dsimp [triVarIdx]; have := blockCoord_lt t i; omega
  have hmod : (triVarIdx t i).val % 3 = i.val := by dsimp [triVarIdx]; omega
  simp [trianglePerturbedLPOpt, hlt, hmod]

theorem mem_cutRegion_trianglePerturbedLPOpt {n : ℕ} {ε' : ℝ} (hε'0 : 0 ≤ ε')
    (hε'le : ε' ≤ 1 / 2) : trianglePerturbedLPOpt n ε' ∈
      (triangleStabilityMILP n).cutRegion (perturbedTriangleCuts n ε') := by
  rw [MILPInstance.mem_cutRegion_iff, mem_triangleStabilityMILP_lpRegion_iff]
  refine ⟨⟨fun t ↦ ?_, fun j hj ↦ ?_⟩, fun cut hcut ↦ ?_⟩
  · simp only [IsTriangleBlockLP, trianglePerturbedLPOpt_triVarIdx]
    refine ⟨fun i ↦ ?_, by norm_num, by norm_num, by norm_num; linarith⟩
    fin_cases i <;> norm_num <;> constructor <;> linarith
  · simp [trianglePerturbedLPOpt, show ¬ j.val < 3 * (n / 3) by omega]
  · obtain ⟨t, rfl⟩ := mem_perturbedTriangleCuts_iff.mp hcut
    dsimp [perturbedBlockCut]; rw [blockIndicatorVec_dotProduct]
    simp [trianglePerturbedLPOpt_triVarIdx]

/-- Root LP value under `perturbedTriangleCuts n ε'` (for $0 \le \varepsilon' \le 1 / 2$) equals
$\lfloor n / 3 \rfloor (1 + \varepsilon')$. -/
theorem lpOptVal_perturbedTriangleCuts {n : ℕ} {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε'le : ε' ≤ 1 / 2) :
    (triangleStabilityMILP n).lpOptVal (perturbedTriangleCuts n ε') =
      ((n / 3 : ℕ) : ℝ) * (1 + ε') := by
  refine (triangleStabilityMILP n).lpOptVal_eq_of_mem_of_forall_le
    (mem_cutRegion_trianglePerturbedLPOpt hε'0 hε'le) (fun x hx ↦ ?_) ?_
  · rw [MILPInstance.mem_cutRegion_iff] at hx; rw [triangleStabilityMILP_c_dotProduct]
    calc ∑ t : Fin (n / 3), (x (triVarIdx t 0) + x (triVarIdx t 1) + x (triVarIdx t 2))
        ≤ ∑ _t : Fin (n / 3), (1 + ε') := Finset.sum_le_sum fun t _ ↦ by
          simpa [perturbedBlockCut, blockIndicatorVec_dotProduct] using
            hx.2 (perturbedBlockCut n ε' t) (mem_perturbedTriangleCuts_iff.mpr ⟨t, rfl⟩)
      _ = ((n / 3 : ℕ) : ℝ) * (1 + ε') := by simp; ring
  · rw [triangleStabilityMILP_c_dotProduct]
    have hblk (t : Fin (n / 3)) : trianglePerturbedLPOpt n ε' (triVarIdx t 0) +
        trianglePerturbedLPOpt n ε' (triVarIdx t 1) +
        trianglePerturbedLPOpt n ε' (triVarIdx t 2) = 1 + ε' := by
      simp [trianglePerturbedLPOpt_triVarIdx]
    simp [hblk]; ring

/-- Exact integrality-gap closure fractions: `exactTriangleCuts n` closes $1$ of the root LP gap
and `perturbedTriangleCuts n ε'` closes $1 - 2\varepsilon'$ whenever $n \ge 4$. -/
theorem gapClosedFraction_triangleCuts {n : ℕ} (hn : 4 ≤ n) {ε' : ℝ} (hε'0 : 0 ≤ ε')
    (hε'le : ε' ≤ 1 / 2) :
    (triangleStabilityMILP n).gapClosedFraction (exactTriangleCuts n) = 1 ∧
      (triangleStabilityMILP n).gapClosedFraction (perturbedTriangleCuts n ε') = 1 - 2 * ε' := by
  have hmNe : ((n / 3 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [MILPInstance.gapClosedFraction_def, MILPInstance.gapClosedFraction_def,
    (lpOptSet_root_triangleStabilityMILP n).2, mipOptVal_triangleStabilityMILP,
    lpOptVal_exactTriangleCuts, lpOptVal_perturbedTriangleCuts hε'0 hε'le]
  exact ⟨by field_simp [hmNe], by field_simp [hmNe]; ring⟩

/-- Under `exactTriangleCuts n`, the minimum B&B tree size of `triangleStabilityMILP n` is `1`. -/
theorem minBBTreeSize_exactTriangleCuts (n : ℕ) :
    minBBTreeSize (triangleStabilityMILP n) (exactTriangleCuts n) = 1 := by
  apply minBBTreeSize_eq_one_of_root_hasIntegralLPOpt
  have hValid : ∀ cut ∈ exactTriangleCuts n, cut.IsValidFor (triangleStabilityMILP n) := by
    intro cut hcut; obtain ⟨t, rfl⟩ := mem_exactTriangleCuts_iff.mp hcut
    exact (LinearCut.isCuttingPlaneAt_iff.mp (isCuttingPlaneAt_exactBlockCut t)).1
  have hMIP := mem_mipRegion_triangleIntegralOpt n
  have hxCut : triangleIntegralOpt n ∈
      (BBNode.root : BBNode n).region (triangleStabilityMILP n) (exactTriangleCuts n) :=
    by simpa using (triangleStabilityMILP n).mipRegion_subset_cutRegion hValid hMIP
  refine ⟨triangleIntegralOpt n,
    (BBNode.lpVal_eq_coe_of_mem_of_forall_le (v := ((n / 3 : ℕ) : ℝ)) hxCut (fun y hy ↦ ?_)
      (by rw [triangleStabilityMILP_c_dotProduct]; simp [triangleIntegralOpt_triVarIdx])).2,
    hMIP.2⟩
  have hyCut : y ∈ (triangleStabilityMILP n).cutRegion (exactTriangleCuts n) := by simpa using hy
  have hle := le_csSup (bddAbove_dotProduct_image_of_isBounded (triangleStabilityMILP n).c
    ((triangleStabilityMILP n).isBounded_cutRegion_of_isBounded_lpRegion
      (isBounded_triangleStabilityMILP_lpRegion n) (exactTriangleCuts n))) ⟨y, hyCut, rfl⟩
  rwa [← MILPInstance.lpOptVal_def, lpOptVal_exactTriangleCuts] at hle

/-! #### Perturbed minimum tree size `2 ^ (n / 3 + 1) - 1` -/

private def perturbedBlockSet (ε' : ℝ) : Set (Fin 3 → ℝ) :=
  {z | IsTriangleBlockLP z ∧ z 0 + z 1 + z 2 ≤ 1 + ε'}

private def zeroExtendTri (n : ℕ) (y : Fin ((n / 3) * 3) → ℝ) : Fin n → ℝ :=
  fun j ↦ if hj : j.val < (n / 3) * 3 then y ⟨j.val, hj⟩ else 0

private lemma zeroExtendTri_triVarIdx {n : ℕ} (y : Fin ((n / 3) * 3) → ℝ) (t : Fin (n / 3))
    (i : Fin 3) : zeroExtendTri n y (triVarIdx t i) = y (blockCoordIdx t i) := by
  have hlt : (triVarIdx t i).val < (n / 3) * 3 := blockCoord_lt t i
  dsimp [zeroExtendTri]; rw [dite_eq_left hlt]; rfl

private def projTriTree (n : ℕ) : BBSearchTree n → BBSearchTree ((n / 3) * 3)
  | .leaf => .leaf
  | .branch j sp L R =>
      if hj : j.val < (n / 3) * 3 then
        .branch ⟨j.val, hj⟩ sp (projTriTree n L) (projTriTree n R)
      else .leaf

private lemma projTriTree_spec {n : ℕ} {ε' : ℝ} {T : BBSearchTree n} (hZero : T.AllSplitZero)
    {M : BBNode n} {M' : BBNode ((n / 3) * 3)}
    (hReg : ∀ y ∈ BBNode.rawRegion (productBlockSet (perturbedBlockSet ε') (n / 3)) M',
      zeroExtendTri n y ∈
        BBNode.rawRegion ((triangleStabilityMILP n).cutRegion (perturbedTriangleCuts n ε')) M)
    (hValid : IsValidDisjunctionTree
      ((triangleStabilityMILP n).cutRegion (perturbedTriangleCuts n ε'))
      (triangleStabilityMILP n).intVarSet (triangleStabilityMILP n).c
      (((n / 3 : ℕ) : ℝ) * 1) M T) :
    (projTriTree n T).nodeCount = T.nodeCount ∧ (projTriTree n T).AllSplitZero ∧
      IsValidDisjunctionTree (productBlockSet (perturbedBlockSet ε') (n / 3)) Set.univ
        (productObjVec (fun _ : Fin 3 ↦ (1 : ℝ)) (n / 3)) (((n / 3 : ℕ) : ℝ) * 1) M'
        (projTriTree n T) := by
  induction T generalizing M M' with
  | leaf =>
    refine ⟨rfl, trivial, ?_⟩
    rcases hValid with hEmpty | hBound
    · left; rw [Set.eq_empty_iff_forall_notMem] at hEmpty ⊢
      exact fun y hy ↦ hEmpty (zeroExtendTri n y) (hReg y hy)
    · right; intro y hy
      have hle := hBound (zeroExtendTri n y) (hReg y hy)
      have hObj : (triangleStabilityMILP n).c ⬝ᵥ zeroExtendTri n y =
          productObjVec (fun _ : Fin 3 ↦ (1 : ℝ)) (n / 3) ⬝ᵥ y := by
        rw [triangleStabilityMILP_c_dotProduct, productObjVec_dotProduct]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [zeroExtendTri_triVarIdx, Fin.sum_univ_three, dotProduct, add_assoc]
      rwa [hObj] at hle
  | branch j sp L R ihL ihR =>
    obtain ⟨hsp, hZL, hZR⟩ := hZero
    obtain ⟨hjInt, hVL, hVR⟩ := hValid
    have hj : j.val < (n / 3) * 3 := by
      rw [MILPInstance.mem_intVarSet_iff] at hjInt; dsimp [triangleStabilityMILP] at hjInt; omega
    have hRegL : ∀ y ∈ BBNode.rawRegion (productBlockSet (perturbedBlockSet ε') (n / 3))
        (M'.child0 ⟨j.val, hj⟩ sp), zeroExtendTri n y ∈ BBNode.rawRegion
          ((triangleStabilityMILP n).cutRegion (perturbedTriangleCuts n ε')) (M.child0 j sp) := by
      intro y hy; rw [BBNode.rawRegion_child0] at hy ⊢
      exact ⟨hReg y hy.1, by simpa [zeroExtendTri, hj] using hy.2⟩
    have hRegR : ∀ y ∈ BBNode.rawRegion (productBlockSet (perturbedBlockSet ε') (n / 3))
        (M'.child1 ⟨j.val, hj⟩ sp), zeroExtendTri n y ∈ BBNode.rawRegion
          ((triangleStabilityMILP n).cutRegion (perturbedTriangleCuts n ε')) (M.child1 j sp) := by
      intro y hy; rw [BBNode.rawRegion_child1] at hy ⊢
      exact ⟨hReg y hy.1, by simpa [zeroExtendTri, hj] using hy.2⟩
    obtain ⟨hcL, hzL, hvL⟩ := ihL hZL hRegL hVL
    obtain ⟨hcR, hzR, hvR⟩ := ihR hZR hRegR hVR
    dsimp [projTriTree]; rw [dite_eq_left hj]
    exact ⟨by simp [hcL, hcR], ⟨hsp, hzL, hzR⟩, ⟨Set.mem_univ _, hvL, hvR⟩⟩

private def completeFirstVarTree (n : ℕ) :
    (start rem : ℕ) → start + rem ≤ n / 3 → BBSearchTree n
  | _, 0, _ => .leaf
  | start, k + 1, h =>
      .branch (triVarIdx ⟨start, by omega⟩ 0) 0
        (completeFirstVarTree n (start + 1) k (by omega))
        (completeFirstVarTree n (start + 1) k (by omega))

private lemma nodeCount_completeFirstVarTree (n start rem : ℕ) (h : start + rem ≤ n / 3) :
    (completeFirstVarTree n start rem h).nodeCount = 2 ^ (rem + 1) - 1 := by
  induction rem generalizing start with
  | zero => rfl
  | succ k ih =>
    dsimp [completeFirstVarTree]; rw [ih (start + 1)]
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega

private def nodeFixedOptVec (n : ℕ) (ε' : ℝ) (start : ℕ) (dirs : ℕ → Bool) : Fin n → ℝ :=
  fun j ↦
    if j.val < 3 * (n / 3) then
      if j.val / 3 < start then
        if dirs (j.val / 3) then (if j.val % 3 = 0 then 1 else 0)
        else (if j.val % 3 = 1 then 1 else 0)
      else (if j.val % 3 = 0 then 1 - ε' else ε')
    else 0

private lemma nodeFixedOptVec_triVarIdx {n : ℕ} (ε' : ℝ) (start : ℕ) (dirs : ℕ → Bool)
    (t : Fin (n / 3)) (i : Fin 3) :
    nodeFixedOptVec n ε' start dirs (triVarIdx t i) =
      if t.val < start then
        if dirs t.val then (if i.val = 0 then 1 else 0) else (if i.val = 1 then 1 else 0)
      else (if i.val = 0 then 1 - ε' else ε') := by
  have hlt : (triVarIdx t i).val < 3 * (n / 3) := by
    dsimp [triVarIdx]; have := blockCoord_lt t i; omega
  have hdiv : (triVarIdx t i).val / 3 = t.val := by dsimp [triVarIdx]; omega
  have hmod : (triVarIdx t i).val % 3 = i.val := by dsimp [triVarIdx]; omega
  simp [nodeFixedOptVec, hlt, hdiv, hmod]

private lemma mem_lpOptSet_nodeFixedOptVec {n : ℕ} {ε' : ℝ} (hε'Pos : 0 < ε')
    (hε'Le : ε' ≤ 1 / 4) (start : ℕ) (hLe : start ≤ n / 3) (dirs : ℕ → Bool) (N : BBNode n)
    (hReg : N.region (triangleStabilityMILP n) (perturbedTriangleCuts n ε') =
      {x ∈ (triangleStabilityMILP n).cutRegion (perturbedTriangleCuts n ε') |
        ∀ s : ℕ, (hs : s < start) →
          (dirs s = false → x (triVarIdx ⟨s, by omega⟩ 0) ≤ 0) ∧
          (dirs s = true → 1 ≤ x (triVarIdx ⟨s, by omega⟩ 0))}) :
    nodeFixedOptVec n ε' start dirs ∈
      N.lpOptSet (triangleStabilityMILP n) (perturbedTriangleCuts n ε') := by
  let xOpt := nodeFixedOptVec n ε' start dirs
  let vOpt : ℝ := ∑ t : Fin (n / 3), if t.val < start then (1 : ℝ) else 1 + ε'
  have hxCut : xOpt ∈ (triangleStabilityMILP n).cutRegion (perturbedTriangleCuts n ε') := by
    rw [MILPInstance.mem_cutRegion_iff, mem_triangleStabilityMILP_lpRegion_iff]
    refine ⟨⟨fun t ↦ ?_, fun j hj ↦ ?_⟩, fun cut hcut ↦ ?_⟩
    · simp only [IsTriangleBlockLP, xOpt, nodeFixedOptVec_triVarIdx]
      by_cases ht : t.val < start <;> [cases dirs t.val; skip]
      · simp only [ht, ↓reduceIte, Bool.false_eq_true]
        refine ⟨fun i ↦ ?_, by norm_num, by norm_num, by norm_num⟩; fin_cases i <;> norm_num
      · simp only [ht, ↓reduceIte]
        refine ⟨fun i ↦ ?_, by norm_num, by norm_num, by norm_num⟩; fin_cases i <;> norm_num
      · simp only [ht, ↓reduceIte]
        refine ⟨fun i ↦ ?_, by norm_num, by norm_num, by norm_num; linarith⟩
        fin_cases i <;> norm_num <;> constructor <;> linarith
    · have hnot : ¬ j.val < 3 * (n / 3) := by omega
      simp [xOpt, nodeFixedOptVec, hnot]
    · obtain ⟨t, rfl⟩ := mem_perturbedTriangleCuts_iff.mp hcut
      dsimp [perturbedBlockCut]; rw [blockIndicatorVec_dotProduct]
      simp only [xOpt, nodeFixedOptVec_triVarIdx]
      by_cases ht : t.val < start <;> [cases dirs t.val; skip] <;>
        [simp [ht, hε'Pos.le]; simp [ht, hε'Pos.le]; simp [ht]]
  have hxReg : xOpt ∈ N.region (triangleStabilityMILP n) (perturbedTriangleCuts n ε') := by
    rw [hReg]; refine ⟨hxCut, fun s hs ↦ ?_⟩
    have hv := nodeFixedOptVec_triVarIdx (n := n) ε' start dirs ⟨s, by omega⟩ 0
    cases hds : dirs s <;> simp [xOpt, hv, hs, hds]
  have hxObj : (triangleStabilityMILP n).c ⬝ᵥ xOpt = vOpt := by
    rw [triangleStabilityMILP_c_dotProduct]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [xOpt, nodeFixedOptVec_triVarIdx]
    by_cases ht : t.val < start <;> [cases dirs t.val; skip] <;> simp [ht]
  have hyLe : ∀ y ∈ N.region (triangleStabilityMILP n) (perturbedTriangleCuts n ε'),
      (triangleStabilityMILP n).c ⬝ᵥ y ≤ vOpt := by
    intro y hy; rw [hReg] at hy; obtain ⟨hyCut, hyFix⟩ := hy
    rw [MILPInstance.mem_cutRegion_iff] at hyCut
    obtain ⟨hBlk, _⟩ := mem_triangleStabilityMILP_lpRegion_iff.mp hyCut.1
    rw [triangleStabilityMILP_c_dotProduct]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases ht : t.val < start
    · simp only [ht, ↓reduceIte]
      obtain ⟨_, h01, h02, h12⟩ := hBlk t; dsimp at h01 h02 h12
      obtain ⟨hf0, hf1⟩ := hyFix t.val ht
      cases hdt : dirs t.val <;> [have := hf0 hdt; have := hf1 hdt] <;> linarith
    · simp only [ht, ↓reduceIte]
      have hcut := hyCut.2 (perturbedBlockCut n ε' t) (mem_perturbedTriangleCuts_iff.mpr ⟨t, rfl⟩)
      simpa [perturbedBlockCut, blockIndicatorVec_dotProduct] using hcut
  exact (BBNode.lpVal_eq_coe_of_mem_of_forall_le hxReg hyLe hxObj).2

private lemma isValidFractionalBBTreeAt_completeFirstVarTree {n : ℕ} {ε' : ℝ}
    (hε'Pos : 0 < ε') (hε'Le : ε' ≤ 1 / 4) (start rem : ℕ) (hEq : start + rem = n / 3)
    (dirs : ℕ → Bool) (N : BBNode n)
    (hReg : N.region (triangleStabilityMILP n) (perturbedTriangleCuts n ε') =
      {x ∈ (triangleStabilityMILP n).cutRegion (perturbedTriangleCuts n ε') |
        ∀ s : ℕ, (hs : s < start) →
          (dirs s = false → x (triVarIdx ⟨s, by omega⟩ 0) ≤ 0) ∧
          (dirs s = true → 1 ≤ x (triVarIdx ⟨s, by omega⟩ 0))}) :
    IsValidFractionalBBTreeAt (triangleStabilityMILP n) (perturbedTriangleCuts n ε') N
      (completeFirstVarTree n start rem hEq.le) := by
  induction rem generalizing start dirs N with
  | zero =>
    have hxOpt := mem_lpOptSet_nodeFixedOptVec hε'Pos hε'Le start hEq.le dirs N hReg
    refine Or.inr (Or.inl ⟨nodeFixedOptVec n ε' start dirs, hxOpt, fun j _ ↦ ?_⟩)
    dsimp [nodeFixedOptVec]
    by_cases hj : j.val < 3 * (n / 3)
    · have hdiv : j.val / 3 < start := by omega
      simp only [hj, hdiv, ↓reduceIte]
      split_ifs <;> [exact isIntVal_one; exact isIntVal_zero; exact isIntVal_one;
        exact isIntVal_zero]
    · simp [hj]
  | succ k ih =>
    have hxOpt := mem_lpOptSet_nodeFixedOptVec hε'Pos hε'Le start (by omega) dirs N hReg
    let xOpt := nodeFixedOptVec n ε' start dirs
    set j₀ : Fin n := triVarIdx ⟨start, by omega⟩ 0
    have hj₀Int : j₀ ∈ (triangleStabilityMILP n).intVarSet := by
      rw [MILPInstance.mem_intVarSet_iff]; dsimp [triangleStabilityMILP, j₀, triVarIdx]; omega
    have hxOptJ₀ : xOpt j₀ = 1 - ε' := by
      simpa [xOpt, j₀] using nodeFixedOptVec_triVarIdx (n := n) ε' start dirs ⟨start, by omega⟩ 0
    have hniJ₀ : ¬ IsIntVal (xOpt j₀) := by
      rw [hxOptJ₀]; exact not_isIntVal_of_mem_Ioo_zero_one ⟨by linarith, by linarith⟩
    have hflJ₀ : (0 : ℤ) = ⌊xOpt j₀⌋ :=
      (floor_eq_zero_of_mem_Icc_of_not_isIntVal (by rw [hxOptJ₀]; constructor <;> linarith)
        hniJ₀).symm
    refine ⟨BBNode.mem_candidateVars_iff.mpr ⟨hj₀Int, xOpt, hxOpt, hniJ₀⟩,
      ⟨xOpt, hxOpt, hniJ₀, hflJ₀⟩, ?_, ?_⟩
    · refine ih (start + 1) (by omega) (Function.update dirs start false) (N.child0 j₀ 0) ?_
      ext y; rw [BBNode.region_child0, hReg]; simp only [Set.mem_sep_iff, Int.cast_zero]
      refine ⟨fun ⟨⟨hyC, hyF⟩, hy0⟩ ↦ ⟨hyC, fun s hs ↦ ?_⟩,
        fun ⟨hyC, hyF⟩ ↦ ⟨⟨hyC, fun s hs ↦ ?_⟩, ?_⟩⟩
      · by_cases hss : s = start
        · subst hss; simp [j₀, hy0]
        · simpa [Function.update_of_ne hss] using hyF s (by omega)
      · simpa [Function.update_of_ne (by omega : s ≠ start)] using hyF s (by omega)
      · simpa [j₀] using (hyF start (Nat.lt_succ_self start)).1 (by simp)
    · refine ih (start + 1) (by omega) (Function.update dirs start true) (N.child1 j₀ 0) ?_
      ext y; rw [BBNode.region_child1, hReg]; simp only [Set.mem_sep_iff, Int.cast_zero, zero_add]
      refine ⟨fun ⟨⟨hyC, hyF⟩, hy1⟩ ↦ ⟨hyC, fun s hs ↦ ?_⟩,
        fun ⟨hyC, hyF⟩ ↦ ⟨⟨hyC, fun s hs ↦ ?_⟩, ?_⟩⟩
      · by_cases hss : s = start
        · subst hss; simp [j₀, hy1]
        · simpa [Function.update_of_ne hss] using hyF s (by omega)
      · simpa [Function.update_of_ne (by omega : s ≠ start)] using hyF s (by omega)
      · simpa [j₀] using (hyF start (Nat.lt_succ_self start)).2 (by simp)

/-- Under `perturbedTriangleCuts n ε'` (for $0 < \varepsilon' \le 1 / 4$), the minimum B&B tree
size of `triangleStabilityMILP n` equals $2^{\lfloor n / 3 \rfloor + 1} - 1$. -/
theorem minBBTreeSize_perturbedTriangleCuts (n : ℕ) {ε' : ℝ} (hε'Pos : 0 < ε')
    (hε'Le : ε' ≤ 1 / 4) :
    minBBTreeSize (triangleStabilityMILP n) (perturbedTriangleCuts n ε') =
      2 ^ (n / 3 + 1) - 1 := by
  apply le_antisymm
  · have hTree := isValidFractionalBBTreeAt_completeFirstVarTree (n := n) hε'Pos hε'Le 0 (n / 3)
      (zero_add _) (fun _ ↦ false) BBNode.root (by ext x; simp)
    exact (minBBTreeSize_le_of_isValidFractionalBBTree hTree).trans_eq
      (nodeCount_completeFirstVarTree n 0 (n / 3) (by omega))
  · have hBdd := (triangleStabilityMILP n).isBounded_cutRegion_of_isBounded_lpRegion
      (isBounded_triangleStabilityMILP_lpRegion n) (perturbedTriangleCuts n ε')
    have hValid : ∀ cut ∈ perturbedTriangleCuts n ε', cut.IsValidFor (triangleStabilityMILP n) := by
      intro cut hcut; obtain ⟨t, rfl⟩ := mem_perturbedTriangleCuts_iff.mp hcut
      exact (LinearCut.isCuttingPlaneAt_iff.mp
        (isCuttingPlaneAt_perturbedBlockCut hε'Pos.le (by linarith) t)).1
    refine le_minBBTreeSize_of_forall hBdd hValid fun T hT ↦ ?_
    have hZero := hT.allSplitZero_of_isZeroOneMILP (isZeroOneMILP_triangleStabilityMILP n)
    have hDisj := hT.isValidDisjunctionTree hBdd hValid
    rw [mipOptVal_triangleStabilityMILP, ← mul_one ((n / 3 : ℕ) : ℝ)] at hDisj
    set B := perturbedBlockSet ε'
    let w : Fin 3 → ℝ := fun _ ↦ 1
    have hRegRoot : ∀ y ∈ BBNode.rawRegion (productBlockSet B (n / 3)) BBNode.root,
        zeroExtendTri n y ∈ BBNode.rawRegion
          ((triangleStabilityMILP n).cutRegion (perturbedTriangleCuts n ε')) BBNode.root := by
      intro y hy; rw [BBNode.rawRegion_root] at hy ⊢
      rw [MILPInstance.mem_cutRegion_iff, mem_triangleStabilityMILP_lpRegion_iff]
      have htri (t : Fin (n / 3)) : (fun i : Fin 3 ↦ zeroExtendTri n y (triVarIdx t i)) =
          fun i : Fin 3 ↦ y (blockCoordIdx t i) := funext (zeroExtendTri_triVarIdx y t)
      refine ⟨⟨fun t ↦ htri t ▸ (hy t).1, fun j hj ↦ ?_⟩, fun cut hcut ↦ ?_⟩
      · have hnot : ¬ j.val < (n / 3) * 3 := by omega
        simp [zeroExtendTri, hnot]
      · obtain ⟨t, rfl⟩ := mem_perturbedTriangleCuts_iff.mp hcut
        dsimp [perturbedBlockCut]; rw [blockIndicatorVec_dotProduct]
        rw [zeroExtendTri_triVarIdx, zeroExtendTri_triVarIdx, zeroExtendTri_triVarIdx]
        exact (hy t).2
    obtain ⟨hCntEq, hProjZero, hProjDisj⟩ := projTriTree_spec hZero hRegRoot hDisj
    have hBsub : B ⊆ Set.Icc 0 1 := fun z hz ↦ ⟨fun i ↦ (hz.1.1 i).1, fun i ↦ (hz.1.1 i).2⟩
    have hBclosed : IsClosed B := by
      have hEq : B = (⋂ i : Fin 3, {z : Fin 3 → ℝ | 0 ≤ z i} ∩ {z | z i ≤ 1}) ∩
          {z | z 0 + z 1 ≤ 1} ∩ {z | z 0 + z 2 ≤ 1} ∩ {z | z 1 + z 2 ≤ 1} ∩
          {z | z 0 + z 1 + z 2 ≤ 1 + ε'} := by
        ext z; simp [B, perturbedBlockSet, IsTriangleBlockLP, and_assoc]
      rw [hEq]
      exact (((((isClosed_iInter fun i ↦
        (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const)).inter
        (isClosed_le ((continuous_apply 0).add (continuous_apply 2)) continuous_const)).inter
        (isClosed_le ((continuous_apply 1).add (continuous_apply 2)) continuous_const)).inter
        (isClosed_le (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
          continuous_const))
    have hBcomp : IsCompact B := IsCompact.of_isClosed_subset isCompact_Icc hBclosed hBsub
    have hBne : B.Nonempty := ⟨0, ⟨⟨fun _ ↦ by norm_num, by norm_num, by norm_num, by norm_num⟩,
      by norm_num; linarith⟩⟩
    let e (i : Fin 3) : Fin 3 → ℝ := fun k ↦ if k = i then 1 else 0
    have hBasisMem (i : Fin 3) :
        e i ∈ B ∩ {z | Optimization.IsBinaryVec z} ∧ w ⬝ᵥ e i = 1 := by
      refine ⟨⟨⟨⟨fun k ↦ ?_, ?_, ?_, ?_⟩, ?_⟩, fun k ↦ ?_⟩,
        by fin_cases i <;> simp [w, e, dotProduct]⟩
      · dsimp [e]; split_ifs <;> norm_num
      · fin_cases i <;> simp [e]
      · fin_cases i <;> simp [e]
      · fin_cases i <;> simp [e]
      · fin_cases i <;> (simp [e]; linarith)
      · dsimp [e]; split_ifs <;> simp
    have hsSupBInt : sSup ((fun z ↦ w ⬝ᵥ z) '' (B ∩ {z | Optimization.IsBinaryVec z})) = 1 := by
      apply le_antisymm
      · refine csSup_le ⟨1, e 0, (hBasisMem 0).1, (hBasisMem 0).2⟩ ?_
        rintro _ ⟨z, ⟨hzB, hzBin⟩, rfl⟩
        have hwz : w ⬝ᵥ z = z 0 + z 1 + z 2 := by
          simp [w, Fin.sum_univ_three, dotProduct, add_assoc]
        dsimp; rw [hwz]; exact triangle_binary_sum_le_one hzB.1 hzBin
      · rw [← (hBasisMem 0).2]
        exact le_csSup (bddAbove_dotProduct_image_of_isBounded w
          (hBcomp.isBounded.subset Set.inter_subset_left)) ⟨e 0, (hBasisMem 0).1, rfl⟩
    have hGap : sSup ((fun z ↦ w ⬝ᵥ z) '' (B ∩ {z | Optimization.IsBinaryVec z})) <
        sSup ((fun z ↦ w ⬝ᵥ z) '' B) := by
      rw [hsSupBInt]
      let zLP : Fin 3 → ℝ := fun i ↦ if i.val = 0 then 1 - ε' else ε'
      have hzLP : zLP ∈ B := by
        refine ⟨⟨fun i ↦ ?_, by dsimp [zLP]; linarith, by dsimp [zLP]; linarith,
          by dsimp [zLP]; linarith⟩, by dsimp [zLP]; linarith⟩
        fin_cases i <;> dsimp [zLP] <;> constructor <;> linarith
      have hwLP : w ⬝ᵥ zLP = 1 + ε' := by simp [w, zLP, Fin.sum_univ_three, dotProduct]
      have hle := le_csSup (bddAbove_dotProduct_image_of_isBounded w hBcomp.isBounded)
        ⟨zLP, hzLP, rfl⟩
      linarith
    have hDiv : ∀ i : Fin 3, ∃ u ∈ B ∩ {z | Optimization.IsBinaryVec z},
        ∃ v ∈ B ∩ {z | Optimization.IsBinaryVec z},
          w ⬝ᵥ u = sSup ((fun z ↦ w ⬝ᵥ z) '' (B ∩ {z | Optimization.IsBinaryVec z})) ∧
          w ⬝ᵥ v = sSup ((fun z ↦ w ⬝ᵥ z) '' (B ∩ {z | Optimization.IsBinaryVec z})) ∧
          u i ≠ v i := fun i ↦
      ⟨e i, (hBasisMem i).1, e (i + 1), (hBasisMem (i + 1)).1,
        (hBasisMem i).2.trans hsSupBInt.symm, (hBasisMem (i + 1)).2.trans hsSupBInt.symm,
        by fin_cases i <;> simp [e]⟩
    have hProjDisj' : IsValidDisjunctionTree (productBlockSet B (n / 3)) Set.univ
        (productObjVec w (n / 3))
        (((n / 3 : ℕ) : ℝ) * sSup ((fun z ↦ w ⬝ᵥ z) '' (B ∩ {z | Optimization.IsBinaryVec z})))
        BBNode.root (projTriTree n T) := by rw [hsSupBInt]; exact hProjDisj
    rw [← hCntEq]
    exact two_pow_succ_sub_one_le_nodeCount_of_productBlockSet hBne hBcomp w hGap hDiv (n / 3)
      (projTriTree n T) hProjZero hProjDisj'

/-! ### 3. Exponential Tree-Size Gap and Proxy Score Proximity -/

private noncomputable def exactCutEquiv (n : ℕ) : Fin (n / 3) ≃ exactTriangleCuts n :=
  Equiv.ofBijective
    (fun t : Fin (n / 3) ↦ ⟨exactBlockCut n t, mem_exactTriangleCuts_iff.mpr ⟨t, rfl⟩⟩)
    ⟨fun _ _ h ↦ exactBlockCut_injective n (Subtype.ext_iff.mp h),
      fun ⟨_, hc⟩ ↦ let ⟨t, ht⟩ := mem_exactTriangleCuts_iff.mp hc; ⟨t, Subtype.ext ht⟩⟩

private noncomputable def perturbedCutEquiv (n : ℕ) (ε' : ℝ) :
    Fin (n / 3) ≃ perturbedTriangleCuts n ε' :=
  Equiv.ofBijective
    (fun t : Fin (n / 3) ↦ ⟨perturbedBlockCut n ε' t, mem_perturbedTriangleCuts_iff.mpr ⟨t, rfl⟩⟩)
    ⟨fun _ _ h ↦ perturbedBlockCut_injective n ε' (Subtype.ext_iff.mp h),
      fun ⟨_, hc⟩ ↦ let ⟨t, ht⟩ := mem_perturbedTriangleCuts_iff.mp hc; ⟨t, Subtype.ext ht⟩⟩

/-- **Exponential Gap from Tiny Cut Perturbations.**
For any $\varepsilon > 0$ and any integer $n \ge 4$, let $m = \lfloor n / 3 \rfloor$ and
$\varepsilon' = \min\{1 / 4, \varepsilon / m\}$. There exists a MILP instance $I$ on $n$ variables
with a unique uncut root LP optimum $\mathbf{x}_{\mathrm{LP}}$ and two root cut sets $\mathcal{C}$
and $\widetilde{\mathcal{C}}$ of valid cutting planes violated at $\mathbf{x}_{\mathrm{LP}}$ such
that:
1. $\mathcal{C}$ and $\widetilde{\mathcal{C}}$ admit a bijection pairing cuts with identical
   coefficients and right-hand sides differing by $\varepsilon'$;
2. $|z_{\mathrm{LP}}(I; \mathcal{C}) - z_{\mathrm{LP}}(I; \widetilde{\mathcal{C}})| \le
   m \varepsilon' \le \varepsilon$;
3. Both $\mathcal{C}$ and $\widetilde{\mathcal{C}}$ close at least a $(1 - 2\varepsilon')$ fraction
   of the root LP integrality gap;
4. $|\mathcal{T}(I; \mathcal{C})| = 1$ whereas $|\mathcal{T}(I; \widetilde{\mathcal{C}})| =
   2^{m + 1} - 1$. -/
theorem cut_stability_gap {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 4 ≤ n) :
    let m := n / 3
    let ε' := min (1 / 4 : ℝ) (ε / (m : ℝ))
    ∃ (numRows : ℕ) (I : MILPInstance numRows n) (xLP : Fin n → ℝ)
      (𝒞 𝒞Tilde : Finset (LinearCut n)) (e : 𝒞 ≃ 𝒞Tilde),
      I.IsZeroOneMILP ∧
      (BBNode.root : BBNode n).lpOptSet I ∅ = {xLP} ∧
      (∀ cut ∈ 𝒞, cut.IsCuttingPlaneAt I xLP) ∧
      (∀ cut ∈ 𝒞Tilde, cut.IsCuttingPlaneAt I xLP) ∧
      (∀ c : 𝒞, (e c).val.α = c.val.α ∧ (e c).val.β - c.val.β = ε') ∧
      |I.lpOptVal 𝒞 - I.lpOptVal 𝒞Tilde| ≤ (m : ℝ) * ε' ∧
      (m : ℝ) * ε' ≤ ε ∧
      1 - 2 * ε' ≤ I.gapClosedFraction 𝒞 ∧
      1 - 2 * ε' ≤ I.gapClosedFraction 𝒞Tilde ∧
      minBBTreeSize I 𝒞 = 1 ∧
      minBBTreeSize I 𝒞Tilde = 2 ^ (m + 1) - 1 := by
  intro m ε'
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by dsimp [m]; omega)
  have hε'Pos : 0 < ε' := lt_min (by norm_num) (div_pos hε hmPos)
  have hε'Le4 : ε' ≤ 1 / 4 := min_le_left _ _
  have hmε' : (m : ℝ) * ε' ≤ ε :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hmPos.le).trans_eq (mul_div_cancel₀ ε hmPos.ne')
  refine ⟨9 * m + 2 * (n - 3 * m), triangleStabilityMILP n, triangleRootLPOpt n,
    exactTriangleCuts n, perturbedTriangleCuts n ε',
    (exactCutEquiv n).symm.trans (perturbedCutEquiv n ε'),
    isZeroOneMILP_triangleStabilityMILP n, (lpOptSet_root_triangleStabilityMILP n).1, ?_, ?_, ?_,
    ?_, hmε', ?_, ?_, minBBTreeSize_exactTriangleCuts n,
    minBBTreeSize_perturbedTriangleCuts n hε'Pos hε'Le4⟩
  · intro cut hcut; obtain ⟨t, rfl⟩ := mem_exactTriangleCuts_iff.mp hcut
    exact isCuttingPlaneAt_exactBlockCut t
  · intro cut hcut; obtain ⟨t, rfl⟩ := mem_perturbedTriangleCuts_iff.mp hcut
    exact isCuttingPlaneAt_perturbedBlockCut hε'Pos.le (by linarith) t
  · rintro ⟨cut, hcut⟩
    obtain ⟨t, rfl⟩ := mem_exactTriangleCuts_iff.mp hcut
    have hsymm : (exactCutEquiv n).symm ⟨exactBlockCut n t, hcut⟩ = t :=
      (exactCutEquiv n).injective (by rw [Equiv.apply_symm_apply]; rfl)
    have heval : (((exactCutEquiv n).symm.trans (perturbedCutEquiv n ε'))
        ⟨exactBlockCut n t, hcut⟩).val = perturbedBlockCut n ε' t := by
      dsimp; rw [hsymm]; rfl
    rw [heval]; exact ⟨rfl, by dsimp [exactBlockCut, perturbedBlockCut]; ring⟩
  · rw [lpOptVal_exactTriangleCuts, lpOptVal_perturbedTriangleCuts hε'Pos.le (by linarith)]
    have hsub : (m : ℝ) - (m : ℝ) * (1 + ε') = -((m : ℝ) * ε') := by ring
    dsimp [m] at hsub ⊢
    rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hmPos.le hε'Pos.le)]
  · rw [(gapClosedFraction_triangleCuts hn hε'Pos.le (by linarith)).1]; linarith
  · rw [(gapClosedFraction_triangleCuts hn hε'Pos.le (by linarith)).2]

/-- **Root Proxy Score Proximity Across Paired Perturbed Cuts.**
In the disjoint-triangle construction `triangleStabilityMILP n` ($n \ge 4$, $\varepsilon > 0$,
$m = \lfloor n / 3 \rfloor$, $\varepsilon' = \min\{1 / 4, \varepsilon / m\}$) evaluated at the
unique uncut root LP optimum $\mathbf{x}_{\mathrm{LP}} = \mathrm{triangleRootLPOpt}(n)$, each paired
cut $c = \mathrm{exactBlockCut}(n, t) \in \mathcal{C}$ and
$\tilde{c} = \mathrm{perturbedBlockCut}(n, \varepsilon', t) \in \widetilde{\mathcal{C}}$ satisfies:
1. Identical objective parallelism $\phi_{\mathrm{par}}(c) = \phi_{\mathrm{par}}(\tilde{c})$;
2. Efficacy difference $|\phi_{\mathrm{eff}}(c) - \phi_{\mathrm{eff}}(\tilde{c})| =
   \varepsilon' / \|\boldsymbol{\alpha}\|_2 = \varepsilon' / \sqrt{3}$;
3. Convex proxy score difference $|\phi_\lambda(c) - \phi_\lambda(\tilde{c})| =
   \lambda \varepsilon' / \|\boldsymbol{\alpha}\|_2 \le \varepsilon' / \sqrt{3}$ for all
   $\lambda \in [0, 1]$. -/
theorem cut_proxy_proximity_gap {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 4 ≤ n) (t : Fin (n / 3))
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    let m := n / 3
    let ε' := min (1 / 4 : ℝ) (ε / (m : ℝ))
    let I := triangleStabilityMILP n
    let xLP := triangleRootLPOpt n
    let c := exactBlockCut n t
    let cTilde := perturbedBlockCut n ε' t
    c ∈ exactTriangleCuts n ∧
      cTilde ∈ perturbedTriangleCuts n ε' ∧
      (BBNode.root : BBNode n).lpOptSet I ∅ = {xLP} ∧
      eucNorm c.α = Real.sqrt 3 ∧
      c.parallelism I.c = cTilde.parallelism I.c ∧
      |c.efficacy xLP - cTilde.efficacy xLP| = ε' / eucNorm c.α ∧
      ε' / eucNorm c.α = ε' / Real.sqrt 3 ∧
      |c.proxyScore lam xLP I.c - cTilde.proxyScore lam xLP I.c| =
        lam * ε' / eucNorm c.α ∧
      lam * ε' / eucNorm c.α ≤ ε' / Real.sqrt 3 := by
  intro m ε' I xLP c cTilde
  have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by dsimp [m]; omega)
  have hε'Pos : 0 < ε' := lt_min (by norm_num) (div_pos hε hmPos)
  have hnorm : eucNorm c.α = Real.sqrt 3 := eucNorm_blockIndicatorVec t
  have heff : |c.efficacy xLP - cTilde.efficacy xLP| = ε' / eucNorm c.α := by
    simpa [c, cTilde, exactBlockCut, perturbedBlockCut, abs_of_pos hε'Pos] using
      LinearCut.abs_efficacy_sub_shift_rhs (blockIndicatorVec n t) 1 ε' xLP
  have hprox : |c.proxyScore lam xLP I.c - cTilde.proxyScore lam xLP I.c| =
      lam * ε' / eucNorm c.α := by
    simpa [c, cTilde, exactBlockCut, perturbedBlockCut, abs_of_nonneg hlam.1,
      abs_of_pos hε'Pos] using
      LinearCut.abs_proxyScore_sub_shift_rhs lam (blockIndicatorVec n t) 1 ε' xLP I.c
  have hproxLe : lam * ε' / eucNorm c.α ≤ ε' / Real.sqrt 3 := by
    rw [hnorm]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hε'Pos.le hlam.2) (Real.sqrt_nonneg 3)
  exact ⟨mem_exactTriangleCuts_iff.mpr ⟨t, rfl⟩, mem_perturbedTriangleCuts_iff.mpr ⟨t, rfl⟩,
    (lpOptSet_root_triangleStabilityMILP n).1, hnorm,
    LinearCut.parallelism_shift_rhs (blockIndicatorVec n t) 1 ε' I.c, heff,
    by rw [hnorm], hprox, hproxLe⟩

end Papers.arxiv_2601_23249
