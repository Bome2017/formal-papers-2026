module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Taranchuk, "$K_{2, t+1}$-free
   graphs containing an optimal number of $K_{t, t}$'s", arXiv:2606.02855,
   https://arxiv.org/abs/2606.02855v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Explicit Linearized-Polynomial Graph Construction and $K_{2, t+1}$-Freeness

This module formalizes the linearized-polynomial graph construction $\Gamma_{t, e}$ and its
structural and $K_{2, t+1}$-freeness properties from Vladislav Taranchuk,
*"$K_{2, t+1}$-free graphs containing an optimal number of $K_{t, t}$'s"* (`arXiv:2606.02855v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_02855.imageSpace`: the $F$-linear image subspace $R_L = L(K) \le K$ of an
  $|F|$-linearized polynomial $L \in K[X]$, together with rank-nullity, cardinality, and
  multiplicative-shift fiber counts (`card_eval_mul_eq_of_mem_imageSpace`).
* `Papers.arxiv_2606_02855.Vertex`, `Papers.arxiv_2606_02855.AlgAdj`,
  `Papers.arxiv_2606_02855.gammaGraph`: vertex space $V = K \times R_L$, symmetric algebraic
  adjacency $v_2 + w_2 = L(v_1 w_1)$, and the loopless simple graph $\Gamma_{t, e}$.
* `Papers.arxiv_2606_02855.neighborAtFst`, `Papers.arxiv_2606_02855.degree_gammaGraph_le`,
  `Papers.arxiv_2606_02855.card_fst_ne_and_not_gammaGraph_adj`,
  `Papers.arxiv_2606_02855.card_self_algAdj`: unique neighbor with prescribed distinct first
  coordinate, maximum degree bound $|K|$, exact count of non-neighbors with distinct first
  coordinate, and exact count $|K|$ of self-algebraically-adjacent vertices across all
  characteristics.
* `Papers.arxiv_2606_02855.gammaGraph_free_completeBipartiteGraph`: $K_{2, |F|+1}$-freeness of
  `gammaGraph hL` whenever $\dim_F(\ker L) = 1$.
* `Papers.arxiv_2606_02855.canonicalGammaGraph`,
  `Papers.arxiv_2606_02855.card_canonicalVertex`,
  `Papers.arxiv_2606_02855.canonicalGammaGraph_free`: canonical instantiation over finite fields
  for any prime power $t$ and integer $e \ge 1$ via $L(X) = X^t - X$.

## Source correspondence

* Section 2, "The graph", equation `\label{adjeq}`, and Remark on loop removal and algebraic
  adjacency (`Turan__1_.tex`, lines 131–140): `imageSpace`, `Vertex`, `AlgAdj`, `gammaGraph`,
  `card_imageSpace`, `card_mul_card_vertex`, `card_vertex`.
* Section 2, Lemma 2.2 and equation `\label{eq2}` (`Turan__1_.tex`, lines 141–164):
  `neighborAtFst`, `gammaGraph_adj_and_fst_eq_iff`, `algAdj_sub_eq_eval_mul_sub`,
  `card_common_algAdj_eq`, `card_common_neighbors_le`, `gammaGraph_free_completeBipartiteGraph`.
* Section 2, Proof of Theorem 1.1 (`Turan__1_.tex`, lines 203 and 215):
  `degree_gammaGraph_le`, `card_fst_ne_and_not_gammaGraph_adj`, `card_self_algAdj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02855

open Polynomial SimpleGraph

/-! ### 1. Image Subspace $R_L$ and Linearized Fiber Cardinalities -/

section ImageSpaceDefs

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
variable {L : K[X]}

/-- The $F$-linear image subspace $R_L = \{L(x) : x \in K\} \le K$ of an $|F|$-linearized
polynomial $L \in K[X]$. -/
noncomputable def imageSpace (hL : L.IsQLinearized (Nat.card F)) : Submodule F K :=
  LinearMap.range hL.evalLinearMap

/-- Explicit unfolding of `imageSpace` as the range of `hL.evalLinearMap`. -/
theorem imageSpace_def (hL : L.IsQLinearized (Nat.card F)) :
    imageSpace hL = LinearMap.range hL.evalLinearMap := by
  rfl

/-- An element $y \in K$ belongs to `imageSpace hL` if and only if $y = L(x)$ for some $x \in K$. -/
@[simp]
theorem mem_imageSpace_iff (hL : L.IsQLinearized (Nat.card F)) {y : K} :
    y ∈ imageSpace hL ↔ ∃ x : K, L.eval x = y := by
  simp [imageSpace_def, LinearMap.mem_range]

/-- Every value $L(x)$ lies in `imageSpace hL`. -/
theorem eval_mem_imageSpace (hL : L.IsQLinearized (Nat.card F)) (x : K) :
    L.eval x ∈ imageSpace hL :=
  (mem_imageSpace_iff hL).mpr ⟨x, rfl⟩

/-- `imageSpace hL` is closed under addition. -/
theorem add_mem_imageSpace (hL : L.IsQLinearized (Nat.card F)) {y₁ y₂ : K}
    (hy₁ : y₁ ∈ imageSpace hL) (hy₂ : y₂ ∈ imageSpace hL) :
    y₁ + y₂ ∈ imageSpace hL :=
  (imageSpace hL).add_mem hy₁ hy₂

/-- `imageSpace hL` is closed under subtraction. -/
theorem sub_mem_imageSpace (hL : L.IsQLinearized (Nat.card F)) {y₁ y₂ : K}
    (hy₁ : y₁ ∈ imageSpace hL) (hy₂ : y₂ ∈ imageSpace hL) :
    y₁ - y₂ ∈ imageSpace hL :=
  (imageSpace hL).sub_mem hy₁ hy₂

private noncomputable def equivEvalMulFiber (hL : L.IsQLinearized (Nat.card F)) {a b : K}
    (ha : a ≠ 0) (hb : b ∈ imageSpace hL) :
    hL.rootSubmodule ≃ {x : K // L.eval (a * x) = b} :=
  let x₀ : K := ((mem_imageSpace_iff hL).mp hb).choose
  let hx₀ : L.eval x₀ = b := ((mem_imageSpace_iff hL).mp hb).choose_spec
  let z₀ : K := a⁻¹ * x₀
  { toFun := fun u ↦ ⟨z₀ + a⁻¹ * (u : K), by
      have hmul : a * (z₀ + a⁻¹ * (u : K)) = x₀ + (u : K) := by
        dsimp [z₀]
        rw [mul_add, mul_inv_cancel_left₀ ha, mul_inv_cancel_left₀ ha]
      rw [hmul, hL.eval_add, hx₀, hL.mem_rootSubmodule.mp u.2, add_zero]⟩
    invFun := fun x ↦ ⟨a * (x.1 - z₀), by
      rw [hL.mem_rootSubmodule, mul_sub, hL.eval_sub, x.2]
      have hz₀ : a * z₀ = x₀ := mul_inv_cancel_left₀ ha x₀
      rw [hz₀, hx₀, sub_self]⟩
    left_inv := fun u ↦ by
      ext
      simp [add_sub_cancel_left, mul_inv_cancel_left₀ ha]
    right_inv := fun x ↦ by
      ext
      simp [inv_mul_cancel_left₀ ha] }

/-- For $a \neq 0$ and $b \in R_L$, the solution fiber $\{x \in K : L(ax) = b\}$ has `Nat.card`
equal to `Nat.card hL.rootSubmodule`. -/
theorem natCard_eval_mul_eq_rootSubmodule (hL : L.IsQLinearized (Nat.card F)) {a b : K}
    (ha : a ≠ 0) (hb : b ∈ imageSpace hL) :
    Nat.card {x : K // L.eval (a * x) = b} = Nat.card hL.rootSubmodule :=
  (Nat.card_congr (equivEvalMulFiber hL ha hb)).symm

end ImageSpaceDefs

section ImageSpaceCard

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {L : K[X]}

/-- `Fintype` structure on `imageSpace hL` when $F$ and $K$ are finite. -/
noncomputable instance instFintypeImageSpace [Finite F] [Fintype K]
    (hL : L.IsQLinearized (Nat.card F)) :
    Fintype (imageSpace hL) :=
  Fintype.ofFinite (imageSpace hL)

/-- Rank-nullity decomposition $\dim_F(\ker L) + \dim_F(R_L) = [K : F]$. -/
theorem finrank_rootSubmodule_add_finrank_imageSpace [Finite F] [Finite K]
    (hL : L.IsQLinearized (Nat.card F)) :
    Module.finrank F hL.rootSubmodule + Module.finrank F (imageSpace hL) =
      Module.finrank F K := by
  have := Module.finite_of_finite F (M := K)
  rw [hL.rootSubmodule_def, imageSpace_def, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker hL.evalLinearMap

/-- Multiplicative rank-nullity $|\ker L| \cdot |R_L| = |K|$ using `Nat.card` on $\ker L$. -/
theorem natCard_rootSubmodule_mul_card_imageSpace [Finite F] [Fintype K]
    (hL : L.IsQLinearized (Nat.card F)) :
    Nat.card hL.rootSubmodule * Fintype.card (imageSpace hL) = Fintype.card K := by
  classical
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := hL.rootSubmodule),
    Module.card_eq_pow_finrank (K := F) (V := imageSpace hL),
    Module.card_eq_pow_finrank (K := F) (V := K), ← pow_add,
    finrank_rootSubmodule_add_finrank_imageSpace hL]

/-- Multiplicative rank-nullity $|\ker L| \cdot |R_L| = |K|$ for any $|F|$-linearized $L$. -/
theorem card_rootSubmodule_mul_card_imageSpace [Finite F] [Fintype K]
    (hL : L.IsQLinearized (Nat.card F)) [Fintype hL.rootSubmodule] :
    Fintype.card hL.rootSubmodule * Fintype.card (imageSpace hL) = Fintype.card K := by
  rw [← Nat.card_eq_fintype_card (α := hL.rootSubmodule)]
  exact natCard_rootSubmodule_mul_card_imageSpace hL

/-- When $\dim_F(\ker L) = 1$, the root subspace has `Nat.card` equal to $|F|$. -/
theorem natCard_rootSubmodule [Fintype F] [Finite K] (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    Nat.card hL.rootSubmodule = Fintype.card F := by
  classical
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := hL.rootSubmodule),
    hker, pow_one]

/-- When $\dim_F(\ker L) = 1$, the root subspace has cardinality $|F|$. -/
theorem card_rootSubmodule [Fintype F] [Finite K] (hL : L.IsQLinearized (Nat.card F))
    [Fintype hL.rootSubmodule] (hker : Module.finrank F hL.rootSubmodule = 1) :
    Fintype.card hL.rootSubmodule = Fintype.card F := by
  rw [← Nat.card_eq_fintype_card, natCard_rootSubmodule hL hker]

/-- When $\dim_F(\ker L) = 1$, the image subspace $R_L$ has $F$-dimension $[K : F] - 1$. -/
theorem finrank_imageSpace [Finite F] [Finite K] (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    Module.finrank F (imageSpace hL) = Module.finrank F K - 1 := by
  have h := finrank_rootSubmodule_add_finrank_imageSpace hL
  omega

/-- When $\dim_F(\ker L) = 1$, the image subspace $R_L$ has cardinality $|F|^{[K : F] - 1}$. -/
theorem card_imageSpace [Fintype F] [Fintype K] (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    Fintype.card (imageSpace hL) = Fintype.card F ^ (Module.finrank F K - 1) := by
  rw [Module.card_eq_pow_finrank (K := F) (V := imageSpace hL), finrank_imageSpace hL hker]

/-- When $\dim_F(\ker L) = 1$, for every $a \neq 0$ and $b \in R_L$ there are exactly $|F|$
solutions $x \in K$ to $L(ax) = b$. -/
theorem card_eval_mul_eq_of_mem_imageSpace [Fintype F] [Finite K]
    (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {a b : K}
    (ha : a ≠ 0) (hb : b ∈ imageSpace hL) :
    Nat.card {x : K // L.eval (a * x) = b} = Fintype.card F := by
  rw [natCard_eval_mul_eq_rootSubmodule hL ha hb, natCard_rootSubmodule hL hker]

/-- `Finset` filter form of `card_eval_mul_eq_of_mem_imageSpace`: for $a \neq 0$ and $b \in R_L$,
the set of $x \in K$ satisfying $L(ax) = b$ has cardinality $|F|$. -/
theorem card_filter_eval_mul_eq_of_mem_imageSpace [Fintype F] [Fintype K] [DecidableEq K]
    (hL : L.IsQLinearized (Nat.card F)) (hker : Module.finrank F hL.rootSubmodule = 1)
    {a b : K} (ha : a ≠ 0) (hb : b ∈ imageSpace hL) :
    (Finset.univ.filter fun x : K ↦ L.eval (a * x) = b).card = Fintype.card F := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact card_eval_mul_eq_of_mem_imageSpace hL hker ha hb

end ImageSpaceCard

/-! ### 2. Vertex Space $V = K \times R_L$, Algebraic Adjacency, and $\Gamma_{t, e}$ -/

section GraphDefs

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
variable {L : K[X]}

/-- Vertex type $V = K \times R_L$ of the linearized-polynomial graph associated to $L$. -/
abbrev Vertex (hL : L.IsQLinearized (Nat.card F)) : Type _ :=
  K × imageSpace hL

/-- Algebraic adjacency relation $v_2 + w_2 = L(v_1 w_1)$ on $K \times R_L$ (allowing $v = w$). -/
def AlgAdj (hL : L.IsQLinearized (Nat.card F)) (v w : Vertex hL) : Prop :=
  (v.2 : K) + (w.2 : K) = L.eval (v.1 * w.1)

/-- Explicit unfolding of `AlgAdj`. -/
theorem algAdj_def (hL : L.IsQLinearized (Nat.card F)) (v w : Vertex hL) :
    AlgAdj hL v w = ((v.2 : K) + (w.2 : K) = L.eval (v.1 * w.1)) := by
  rfl

/-- Characterization of algebraic adjacency $v_2 + w_2 = L(v_1 w_1)$. -/
@[simp]
theorem algAdj_iff (hL : L.IsQLinearized (Nat.card F)) {v w : Vertex hL} :
    AlgAdj hL v w ↔ (v.2 : K) + (w.2 : K) = L.eval (v.1 * w.1) := by
  rw [algAdj_def]

/-- Algebraic adjacency is symmetric. -/
theorem AlgAdj.symm {hL : L.IsQLinearized (Nat.card F)} {v w : Vertex hL}
    (h : AlgAdj hL v w) : AlgAdj hL w v := by
  rw [algAdj_iff] at h ⊢
  rw [add_comm, mul_comm, h]

/-- Symmetry equivalence for algebraic adjacency. -/
theorem algAdj_comm (hL : L.IsQLinearized (Nat.card F)) {v w : Vertex hL} :
    AlgAdj hL v w ↔ AlgAdj hL w v :=
  ⟨AlgAdj.symm, AlgAdj.symm⟩

/-- A vertex $v = (v_1, v_2)$ is algebraically adjacent to itself iff $2 v_2 = L(v_1^2)$. -/
theorem algAdj_self_iff (hL : L.IsQLinearized (Nat.card F)) {v : Vertex hL} :
    AlgAdj hL v v ↔ (2 : K) * (v.2 : K) = L.eval (v.1 ^ 2) := by
  rw [algAdj_iff, two_mul, sq]

/-- The simple graph $\Gamma_{t, e}$ on $K \times R_L$ obtained by removing loops from `AlgAdj`. -/
def gammaGraph (hL : L.IsQLinearized (Nat.card F)) : SimpleGraph (Vertex hL) where
  Adj v w := v ≠ w ∧ AlgAdj hL v w
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit unfolding of `gammaGraph`. -/
theorem gammaGraph_def (hL : L.IsQLinearized (Nat.card F)) :
    gammaGraph hL =
      { Adj := fun v w ↦ v ≠ w ∧ AlgAdj hL v w
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Two vertices are adjacent in `gammaGraph hL` iff they are distinct and algebraically
adjacent. -/
@[simp]
theorem gammaGraph_adj (hL : L.IsQLinearized (Nat.card F)) {v w : Vertex hL} :
    (gammaGraph hL).Adj v w ↔ v ≠ w ∧ AlgAdj hL v w := by
  rfl

/-- For distinct vertices $v \neq w$, non-adjacency in `gammaGraph hL` is equivalent to failing
algebraic adjacency. -/
theorem not_gammaGraph_adj_of_ne (hL : L.IsQLinearized (Nat.card F)) {v w : Vertex hL}
    (hvw : v ≠ w) :
    ¬ (gammaGraph hL).Adj v w ↔ ¬ AlgAdj hL v w := by
  simp [hvw]

/-! ### 3. Neighborhood Structure, Degree Bound, and Self-Algebraic-Adjacency Count -/

/-- The unique vertex $(\alpha, L(\alpha v_1) - v_2) \in K \times R_L$ with first coordinate
$\alpha$ that is algebraically adjacent to $v$. -/
noncomputable def neighborAtFst (hL : L.IsQLinearized (Nat.card F))
    (v : Vertex hL) (α : K) : Vertex hL :=
  (α, ⟨L.eval (α * v.1) - (v.2 : K),
    sub_mem_imageSpace hL (eval_mem_imageSpace hL (α * v.1)) v.2.2⟩)

/-- Explicit unfolding of `neighborAtFst`. -/
theorem neighborAtFst_def (hL : L.IsQLinearized (Nat.card F)) (v : Vertex hL) (α : K) :
    neighborAtFst hL v α =
      (α, ⟨L.eval (α * v.1) - (v.2 : K),
        sub_mem_imageSpace hL (eval_mem_imageSpace hL (α * v.1)) v.2.2⟩) := by
  rfl

/-- First coordinate of `neighborAtFst hL v α`. -/
@[simp]
theorem neighborAtFst_fst (hL : L.IsQLinearized (Nat.card F)) (v : Vertex hL) (α : K) :
    (neighborAtFst hL v α).1 = α := by
  rfl

/-- Underlying field value of the second coordinate of `neighborAtFst hL v α`. -/
@[simp]
theorem coe_neighborAtFst_snd (hL : L.IsQLinearized (Nat.card F)) (v : Vertex hL) (α : K) :
    ((neighborAtFst hL v α).2 : K) = L.eval (α * v.1) - (v.2 : K) := by
  rfl

/-- For fixed $v$, `neighborAtFst hL v` is injective in the first coordinate $\alpha$. -/
theorem neighborAtFst_injective (hL : L.IsQLinearized (Nat.card F)) (v : Vertex hL) :
    Function.Injective (neighborAtFst hL v) := by
  intro α₁ α₂ h
  simpa using congrArg Prod.fst h

/-- Every vertex $v$ is algebraically adjacent to `neighborAtFst hL v α`. -/
theorem algAdj_neighborAtFst (hL : L.IsQLinearized (Nat.card F)) (v : Vertex hL) (α : K) :
    AlgAdj hL v (neighborAtFst hL v α) := by
  rw [algAdj_iff, neighborAtFst_fst, coe_neighborAtFst_snd, mul_comm]
  ring

/-- Vertex $w$ is algebraically adjacent to $v$ iff $w$ equals `neighborAtFst hL v w.1`. -/
theorem algAdj_iff_eq_neighborAtFst (hL : L.IsQLinearized (Nat.card F)) {v w : Vertex hL} :
    AlgAdj hL v w ↔ w = neighborAtFst hL v w.1 := by
  constructor
  · intro h
    rw [algAdj_iff] at h
    ext
    · rfl
    · simp only [coe_neighborAtFst_snd, mul_comm w.1 v.1]
      linear_combination h
  · intro hw
    rw [hw]
    exact algAdj_neighborAtFst hL v w.1

/-- Whenever $\alpha \neq v_1$, `neighborAtFst hL v α` is adjacent to $v$ in `gammaGraph hL`. -/
theorem gammaGraph_adj_neighborAtFst (hL : L.IsQLinearized (Nat.card F)) {v : Vertex hL}
    {α : K} (hα : α ≠ v.1) :
    (gammaGraph hL).Adj v (neighborAtFst hL v α) := by
  refine ⟨fun h ↦ hα ?_, algAdj_neighborAtFst hL v α⟩
  simpa using (congrArg Prod.fst h).symm

/-- For $\alpha \neq v_1$, `neighborAtFst hL v α` is the unique neighbor of $v$ in `gammaGraph hL`
having first coordinate $\alpha$. -/
theorem gammaGraph_adj_and_fst_eq_iff (hL : L.IsQLinearized (Nat.card F)) {v w : Vertex hL}
    {α : K} (hα : α ≠ v.1) :
    (gammaGraph hL).Adj v w ∧ w.1 = α ↔ w = neighborAtFst hL v α := by
  constructor
  · rintro ⟨⟨_, hadj⟩, rfl⟩
    exact (algAdj_iff_eq_neighborAtFst hL).mp hadj
  · rintro rfl
    exact ⟨gammaGraph_adj_neighborAtFst hL hα, rfl⟩

/-- Subtracting the algebraic-adjacency equations for a common algebraic neighbor $x$ of $v$ and
$w$ yields $v_2 - w_2 = L(x_1 (v_1 - w_1))$. -/
theorem algAdj_sub_eq_eval_mul_sub (hL : L.IsQLinearized (Nat.card F)) {v w x : Vertex hL}
    (hv : AlgAdj hL x v) (hw : AlgAdj hL x w) :
    (v.2 : K) - (w.2 : K) = L.eval (x.1 * (v.1 - w.1)) := by
  rw [algAdj_iff] at hv hw
  have hsub : (v.2 : K) - (w.2 : K) = L.eval (x.1 * v.1) - L.eval (x.1 * w.1) := by
    linear_combination hv - hw
  rw [hsub, ← hL.eval_sub, ← mul_sub]

/-- Characterization of common algebraic neighbors of $v$ and $w$: $x$ is algebraically adjacent
to both $v$ and $w$ iff $x = \mathrm{neighborAtFst}(w, x_1)$ and
$L((v_1 - w_1) x_1) = v_2 - w_2$. -/
theorem algAdj_and_algAdj_iff (hL : L.IsQLinearized (Nat.card F)) {v w x : Vertex hL} :
    AlgAdj hL v x ∧ AlgAdj hL w x ↔
      x = neighborAtFst hL w x.1 ∧ L.eval ((v.1 - w.1) * x.1) = (v.2 : K) - (w.2 : K) := by
  constructor
  · rintro ⟨hv, hw⟩
    refine ⟨(algAdj_iff_eq_neighborAtFst hL).mp hw, ?_⟩
    rw [mul_comm, ← algAdj_sub_eq_eval_mul_sub hL hv.symm hw.symm]
  · rintro ⟨hx, heval⟩
    have hw : AlgAdj hL w x := by
      rw [hx]
      exact algAdj_neighborAtFst hL w x.1
    refine ⟨?_, hw⟩
    rw [algAdj_iff]
    have hx2 : (x.2 : K) = L.eval (x.1 * w.1) - (w.2 : K) := by
      conv_lhs => rw [hx]
      exact coe_neighborAtFst_snd hL w x.1
    have hsum : (v.2 : K) + (x.2 : K) =
        ((v.2 : K) - (w.2 : K)) + L.eval (w.1 * x.1) := by
      rw [hx2, mul_comm]
      ring
    rw [hsum, ← heval, ← hL.eval_add]
    congr 1
    ring

/-- Distinct vertices $v \neq w$ with $v_1 = w_1$ share no common neighbors (not even common
algebraic neighbors). -/
theorem not_common_algAdj_of_fst_eq (hL : L.IsQLinearized (Nat.card F)) {v w x : Vertex hL}
    (hvw : v ≠ w) (hfst : v.1 = w.1) :
    ¬ (AlgAdj hL v x ∧ AlgAdj hL w x) := by
  rintro ⟨hv, hw⟩
  apply hvw
  have hv' : v = neighborAtFst hL x v.1 := (algAdj_iff_eq_neighborAtFst hL).mp hv.symm
  have hw' : w = neighborAtFst hL x w.1 := (algAdj_iff_eq_neighborAtFst hL).mp hw.symm
  rw [hv', hw', hfst]

end GraphDefs

section GraphCard

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable {L : K[X]}

/-- Product cardinality $|V| = |K| \cdot |R_L|$. -/
theorem card_vertex_eq [Finite F] [Fintype K] (hL : L.IsQLinearized (Nat.card F)) :
    Fintype.card (Vertex hL) = Fintype.card K * Fintype.card (imageSpace hL) :=
  Fintype.card_prod K (imageSpace hL)

/-- Multiplicative identity $|F| \cdot |V| = |K|^2$ when $\dim_F(\ker L) = 1$. -/
theorem card_mul_card_vertex [Fintype F] [Fintype K] (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    Fintype.card F * Fintype.card (Vertex hL) = Fintype.card K ^ 2 := by
  rw [card_vertex_eq, ← natCard_rootSubmodule hL hker, mul_left_comm,
    natCard_rootSubmodule_mul_card_imageSpace hL, sq]

/-- Exact vertex count $|V| = |F|^{2 [K : F] - 1}$ when $\dim_F(\ker L) = 1$. -/
theorem card_vertex [Fintype F] [Fintype K] (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    Fintype.card (Vertex hL) = Fintype.card F ^ (2 * Module.finrank F K - 1) := by
  have := Module.finite_of_finite F (M := K)
  have hpos : 0 < Module.finrank F K := Module.finrank_pos
  rw [card_vertex_eq, Module.card_eq_pow_finrank (K := F) (V := K),
    card_imageSpace hL hker, ← pow_add]
  congr 1
  omega

/-- Every vertex in `gammaGraph hL` has at most $|K|$ neighbors. -/
theorem card_neighborSet_gammaGraph_le [Finite F] [Fintype K]
    (hL : L.IsQLinearized (Nat.card F)) (v : Vertex hL) :
    Nat.card ((gammaGraph hL).neighborSet v) ≤ Fintype.card K := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun w : (gammaGraph hL).neighborSet v ↦ w.1.1) ?_
  intro w₁ w₂ h
  dsimp only at h
  ext1
  have hw₁ : w₁.1 = neighborAtFst hL v w₁.1.1 :=
    (algAdj_iff_eq_neighborAtFst hL).mp w₁.2.2
  have hw₂ : w₂.1 = neighborAtFst hL v w₂.1.1 :=
    (algAdj_iff_eq_neighborAtFst hL).mp w₂.2.2
  rw [hw₁, hw₂, h]

/-- Degree bound $\deg(v) \le |K|$ in `gammaGraph hL`. -/
theorem degree_gammaGraph_le [Finite F] [Fintype K] (hL : L.IsQLinearized (Nat.card F))
    (v : Vertex hL) [DecidableRel (gammaGraph hL).Adj] :
    (gammaGraph hL).degree v ≤ Fintype.card K := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact card_neighborSet_gammaGraph_le hL v

/-- Additive partition of $V$ with respect to a fixed vertex $v$: vertices sharing $v$'s first
coordinate ($|R_L|$), neighbors of $v$ with distinct first coordinate ($|K| - 1$), and
non-neighbors of $v$ with distinct first coordinate. -/
theorem card_fst_ne_and_not_gammaGraph_adj_add [Finite F] [Fintype K]
    (hL : L.IsQLinearized (Nat.card F)) (v : Vertex hL) :
    Nat.card {w : Vertex hL // w.1 ≠ v.1 ∧ ¬ (gammaGraph hL).Adj v w} +
      Fintype.card (imageSpace hL) + (Fintype.card K - 1) = Fintype.card (Vertex hL) := by
  classical
  have hS₁ : Nat.card {w : Vertex hL // w.1 = v.1} = Fintype.card (imageSpace hL) := by
    rw [← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun w ↦ w.1.2
        invFun := fun y ↦ ⟨(v.1, y), rfl⟩
        left_inv := fun ⟨⟨w₁, w₂⟩, hw⟩ ↦ by
          ext
          · exact hw.symm
          · rfl
        right_inv := fun _ ↦ rfl }
  have hS₂ : Nat.card {w : Vertex hL // w.1 ≠ v.1 ∧ (gammaGraph hL).Adj v w} =
      Fintype.card K - 1 := by
    have hK : Nat.card {α : K // α ≠ v.1} = Fintype.card K - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [← hK]
    refine Nat.card_congr
      { toFun := fun w ↦ ⟨w.1.1, w.2.1⟩
        invFun := fun α ↦ ⟨neighborAtFst hL v α.1, α.2, gammaGraph_adj_neighborAtFst hL α.2⟩
        left_inv := fun w ↦ by
          ext1
          exact ((algAdj_iff_eq_neighborAtFst hL).mp w.2.2.2).symm
        right_inv := fun α ↦ by ext1; rfl }
  have hpart : Fintype.card (Vertex hL) =
      Nat.card {w : Vertex hL // w.1 ≠ v.1 ∧ ¬ (gammaGraph hL).Adj v w} +
      Nat.card {w : Vertex hL // w.1 = v.1} +
      Nat.card {w : Vertex hL // w.1 ≠ v.1 ∧ (gammaGraph hL).Adj v w} := by
    rw [← Nat.card_eq_fintype_card]
    let e1 : Vertex hL ≃ {w : Vertex hL // w.1 = v.1} ⊕ {w : Vertex hL // w.1 ≠ v.1} :=
      (Equiv.sumCompl (fun w : Vertex hL ↦ w.1 = v.1)).symm
    let e2 : {w : Vertex hL // w.1 ≠ v.1} ≃
        {w : Vertex hL // w.1 ≠ v.1 ∧ (gammaGraph hL).Adj v w} ⊕
        {w : Vertex hL // w.1 ≠ v.1 ∧ ¬ (gammaGraph hL).Adj v w} :=
      { toFun := fun w ↦ if h : (gammaGraph hL).Adj v w.1
          then Sum.inl ⟨w.1, w.2, h⟩
          else Sum.inr ⟨w.1, w.2, h⟩
        invFun := Sum.elim (fun w ↦ ⟨w.1, w.2.1⟩) (fun w ↦ ⟨w.1, w.2.1⟩)
        left_inv := fun w ↦ by
          dsimp only
          split_ifs with h <;> rfl
        right_inv := by
          rintro (w | w)
          · dsimp only
            split_ifs with h
            · rfl
            · exact False.elim (h w.2.2)
          · dsimp only
            split_ifs with h
            · exact False.elim (w.2.2 h)
            · rfl }
    rw [Nat.card_congr (e1.trans (Equiv.sumCongr (Equiv.refl _) e2)),
      Nat.card_sum, Nat.card_sum]
    omega
  omega

/-- Exact count of vertices $w \in V$ with $w_1 \neq v_1$ that are non-adjacent to $v$. -/
theorem card_fst_ne_and_not_gammaGraph_adj [Finite F] [Fintype K]
    (hL : L.IsQLinearized (Nat.card F)) (v : Vertex hL) :
    Nat.card {w : Vertex hL // w.1 ≠ v.1 ∧ ¬ (gammaGraph hL).Adj v w} =
      Fintype.card (Vertex hL) - Fintype.card (imageSpace hL) - (Fintype.card K - 1) := by
  have h := card_fst_ne_and_not_gammaGraph_adj_add hL v
  omega

/-- Exact count $|\{v \in V : \mathrm{AlgAdj}(v, v)\}| = |K|$ of vertices satisfying
$2 v_2 = L(v_1^2)$, valid in all characteristics. -/
theorem card_self_algAdj [Finite F] [Fintype K] (hL : L.IsQLinearized (Nat.card F)) :
    Nat.card {v : Vertex hL // AlgAdj hL v v} = Fintype.card K := by
  by_cases h2 : (2 : K) = 0
  · have hsq_inj : Function.Injective (fun x : K ↦ x ^ 2) := by
      intro x y hxy
      have hsub : (x - y) ^ 2 = 0 := by
        linear_combination hxy - (x * y - y ^ 2) * h2
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    let sqEquiv : K ≃ K := Equiv.ofBijective (fun x : K ↦ x ^ 2)
      (Finite.injective_iff_bijective.mp hsq_inj)
    have hself : ∀ v : Vertex hL, AlgAdj hL v v ↔ sqEquiv v.1 ∈ hL.rootSubmodule := by
      intro v
      rw [algAdj_self_iff, h2, zero_mul, eq_comm, ← hL.mem_rootSubmodule]
      rfl
    have e : {v : Vertex hL // AlgAdj hL v v} ≃ hL.rootSubmodule × imageSpace hL :=
      { toFun := fun v ↦ (⟨sqEquiv v.1.1, (hself v.1).mp v.2⟩, v.1.2)
        invFun := fun p ↦ ⟨(sqEquiv.symm p.1.1, p.2), by
          rw [hself]
          simp⟩
        left_inv := fun v ↦ by
          ext1
          ext1
          · exact sqEquiv.symm_apply_apply v.1.1
          · rfl
        right_inv := fun p ↦ by
          ext1
          · ext1
            exact sqEquiv.apply_symm_apply p.1.1
          · rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := imageSpace hL),
      natCard_rootSubmodule_mul_card_imageSpace hL]
  · have h2F : (2 : F) ≠ 0 := by
      intro h0
      have hmap : algebraMap F K (2 : F) = 0 := by rw [h0, map_zero]
      rw [map_ofNat] at hmap
      exact h2 hmap
    have halg2 : algebraMap F K ((2 : F)⁻¹) = (2 : K)⁻¹ := by
      rw [map_inv₀, map_ofNat]
    let halfEval : K → imageSpace hL := fun x₁ ↦
      (2 : F)⁻¹ • ⟨L.eval (x₁ ^ 2), eval_mem_imageSpace hL (x₁ ^ 2)⟩
    have hcoe : ∀ x₁ : K, (halfEval x₁ : K) = (2 : K)⁻¹ * L.eval (x₁ ^ 2) := by
      intro x₁
      simp [halfEval, Algebra.smul_def, halg2]
    have e : {v : Vertex hL // AlgAdj hL v v} ≃ K :=
      { toFun := fun v ↦ v.1.1
        invFun := fun x₁ ↦ ⟨(x₁, halfEval x₁), by
          rw [algAdj_self_iff, hcoe, mul_inv_cancel_left₀ h2]⟩
        left_inv := fun v ↦ by
          have hv : (2 : K) * (v.1.2 : K) = L.eval (v.1.1 ^ 2) :=
            (algAdj_self_iff hL).mp v.2
          ext
          · rfl
          · rw [hcoe, ← hv, inv_mul_cancel_left₀ h2]
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]

/-! ### 4. Common Neighbors and $K_{2, |F|+1}$-Freeness -/

/-- When $\dim_F(\ker L) = 1$, any two vertices $v, w$ with $v_1 \neq w_1$ have exactly $|F|$
common algebraic neighbors. -/
theorem card_common_algAdj_eq [Fintype F] [Finite K] (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w : Vertex hL} (hvw : v.1 ≠ w.1) :
    Nat.card {x : Vertex hL // AlgAdj hL v x ∧ AlgAdj hL w x} = Fintype.card F := by
  have e : {x : Vertex hL // AlgAdj hL v x ∧ AlgAdj hL w x} ≃
      {x₁ : K // L.eval ((v.1 - w.1) * x₁) = (v.2 : K) - (w.2 : K)} :=
    { toFun := fun x ↦ ⟨x.1.1, ((algAdj_and_algAdj_iff hL).mp x.2).2⟩
      invFun := fun x₁ ↦ ⟨neighborAtFst hL w x₁.1,
        (algAdj_and_algAdj_iff hL).mpr ⟨rfl, x₁.2⟩⟩
      left_inv := fun x ↦ by
        ext1
        exact (((algAdj_and_algAdj_iff hL).mp x.2).1).symm
      right_inv := fun _ ↦ by ext1; rfl }
  rw [Nat.card_congr e]
  exact card_eval_mul_eq_of_mem_imageSpace hL hker (sub_ne_zero.mpr hvw)
    (sub_mem_imageSpace hL v.2.2 w.2.2)

/-- When $\dim_F(\ker L) = 1$, any two distinct vertices in `gammaGraph hL` have at most $|F|$
common neighbors. -/
theorem card_common_neighbors_le [Fintype F] [Finite K] (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {v w : Vertex hL} (hvw : v ≠ w) :
    Nat.card {x : Vertex hL // (gammaGraph hL).Adj v x ∧ (gammaGraph hL).Adj w x} ≤
      Fintype.card F := by
  by_cases hfst : v.1 = w.1
  · have : IsEmpty {x : Vertex hL // (gammaGraph hL).Adj v x ∧ (gammaGraph hL).Adj w x} :=
      ⟨fun x ↦ not_common_algAdj_of_fst_eq hL hvw hfst ⟨x.2.1.2, x.2.2.2⟩⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  · rw [← card_common_algAdj_eq hL hker hfst]
    let ι : {x : Vertex hL // (gammaGraph hL).Adj v x ∧ (gammaGraph hL).Adj w x} →
        {x : Vertex hL // AlgAdj hL v x ∧ AlgAdj hL w x} :=
      fun x ↦ ⟨x.1, x.2.1.2, x.2.2.2⟩
    refine Nat.card_le_card_of_injective ι ?_
    intro x₁ x₂ h
    have hval : (ι x₁).1 = (ι x₂).1 := congrArg Subtype.val h
    exact Subtype.ext hval

/-- Whenever $\dim_F(\ker L) = 1$, the graph `gammaGraph hL` is $K_{2, |F|+1}$-free. -/
theorem gammaGraph_free_completeBipartiteGraph [Fintype F] [Finite K]
    (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    (completeBipartiteGraph (Fin 2) (Fin (Fintype.card F + 1))).Free (gammaGraph hL) := by
  rintro ⟨f⟩
  let v : Vertex hL := f (Sum.inl 0)
  let w : Vertex hL := f (Sum.inl 1)
  have hvw : v ≠ w := by
    intro h
    have hinj := f.injective h
    simp at hinj
  have hadj0 : ∀ j : Fin (Fintype.card F + 1), (gammaGraph hL).Adj v (f (Sum.inr j)) := by
    intro j
    exact f.toHom.map_adj (by simp)
  have hadj1 : ∀ j : Fin (Fintype.card F + 1), (gammaGraph hL).Adj w (f (Sum.inr j)) := by
    intro j
    exact f.toHom.map_adj (by simp)
  let ι : Fin (Fintype.card F + 1) →
      {x : Vertex hL // (gammaGraph hL).Adj v x ∧ (gammaGraph hL).Adj w x} :=
    fun j ↦ ⟨f (Sum.inr j), hadj0 j, hadj1 j⟩
  have hle : Nat.card (Fin (Fintype.card F + 1)) ≤
      Nat.card {x : Vertex hL // (gammaGraph hL).Adj v x ∧ (gammaGraph hL).Adj w x} := by
    refine Nat.card_le_card_of_injective ι ?_
    intro j₁ j₂ hj
    have hval : (ι j₁).1 = (ι j₂).1 := congrArg Subtype.val hj
    exact Sum.inr.inj (f.injective hval)
  have hbound := card_common_neighbors_le hL hker hvw
  rw [Nat.card_fin] at hle
  omega

end GraphCard

/-! ### 5. Canonical Prime-Power Instantiation via $L(X) = X^{|F|} - X$ -/

section Canonical

/-- The canonical $|F|$-linearized polynomial $X^{|F|} - X \in K[X]$. -/
noncomputable def canonicalPoly (F K : Type*) [Fintype F] [Field K] : K[X] :=
  X ^ Fintype.card F - X

/-- Explicit unfolding of `canonicalPoly`. -/
theorem canonicalPoly_def (F K : Type*) [Fintype F] [Field K] :
    canonicalPoly F K = X ^ Fintype.card F - X := by
  rfl

/-- Evaluating `canonicalPoly F K` at $x \in K$ yields $x^{|F|} - x$. -/
@[simp]
theorem eval_canonicalPoly (F : Type*) {K : Type*} [Fintype F] [Field K] (x : K) :
    (canonicalPoly F K).eval x = x ^ Fintype.card F - x := by
  simp [canonicalPoly_def]

/-- `canonicalPoly F K` is an $|F|$-linearized polynomial. -/
theorem isQLinearized_canonicalPoly (F K : Type*) [Fintype F] [Field K] :
    (canonicalPoly F K).IsQLinearized (Nat.card F) := by
  rw [canonicalPoly_def, ← Nat.card_eq_fintype_card]
  simpa [pow_one] using (IsQLinearized.X_pow (R := K) (Nat.card F) 1).sub
    (IsQLinearized.X (R := K) (Nat.card F))

/-- Over any field extension $K / F$ with $F$ finite, the root subspace of
`canonicalPoly F K` is $F \cdot 1_K$ and therefore has $F$-dimension $1$. -/
theorem finrank_rootSubmodule_canonicalPoly (F K : Type*) [Field F] [Fintype F] [Field K]
    [Algebra F K] :
    Module.finrank F (isQLinearized_canonicalPoly F K).rootSubmodule = 1 := by
  have hmem : ∀ x : K, x ∈ (isQLinearized_canonicalPoly F K).rootSubmodule ↔
      ∃ c : F, algebraMap F K c = x := by
    intro x
    rw [IsQLinearized.mem_rootSubmodule, eval_canonicalPoly, sub_eq_zero,
      ← Nat.card_eq_fintype_card, ← pow_one (Nat.card F),
      ← IntermediateField.mem_frobeniusPow (K := F) (L := K) (d := 1),
      IntermediateField.frobeniusPow_one, IntermediateField.mem_bot]
    rfl
  let e : F ≃ₗ[F] (isQLinearized_canonicalPoly F K).rootSubmodule :=
    LinearEquiv.ofBijective
      { toFun := fun c ↦ ⟨algebraMap F K c, (hmem _).mpr ⟨c, rfl⟩⟩
        map_add' := fun a b ↦ by ext; exact map_add (algebraMap F K) a b
        map_smul' := fun a b ↦ by ext; simp [Algebra.smul_def] }
      ⟨fun a b hab ↦ (algebraMap F K).injective (congrArg Subtype.val hab),
        fun y ↦ by
          obtain ⟨c, hc⟩ := (hmem y.1).mp y.2
          exact ⟨c, Subtype.ext hc⟩⟩
  rw [← e.finrank_eq, Module.finrank_self]

/-- Underlying prime $p$ chosen for a prime power $t = p^k$. -/
noncomputable def primePowPrime {t : ℕ} (ht : IsPrimePow t) : ℕ :=
  ((isPrimePow_nat_iff t).mp ht).choose

/-- Exponent $k \ge 1$ chosen for a prime power $t = p^k$. -/
noncomputable def primePowExp {t : ℕ} (ht : IsPrimePow t) : ℕ :=
  ((isPrimePow_nat_iff t).mp ht).choose_spec.choose

/-- Primality of `primePowPrime ht`. -/
theorem primePowPrime_prime {t : ℕ} (ht : IsPrimePow t) :
    (primePowPrime ht).Prime :=
  ((isPrimePow_nat_iff t).mp ht).choose_spec.choose_spec.1

/-- Positivity $0 < k$ of `primePowExp ht`. -/
theorem primePowExp_pos {t : ℕ} (ht : IsPrimePow t) :
    0 < primePowExp ht :=
  ((isPrimePow_nat_iff t).mp ht).choose_spec.choose_spec.2.1

/-- Prime-power decomposition `primePowPrime ht ^ primePowExp ht = t`. -/
theorem primePowPrime_pow_exp {t : ℕ} (ht : IsPrimePow t) :
    primePowPrime ht ^ primePowExp ht = t :=
  ((isPrimePow_nat_iff t).mp ht).choose_spec.choose_spec.2.2

/-- `Fact` instance witnessing that `primePowPrime ht` is prime. -/
instance instFactPrimePowPrime {t : ℕ} (ht : IsPrimePow t) :
    Fact (primePowPrime ht).Prime :=
  ⟨primePowPrime_prime ht⟩

/-- Canonical extension field $\mathbb{F}_{t^e} = \mathrm{GF}(p^{k e})$ for $t = p^k$. -/
def ExtField {t : ℕ} (ht : IsPrimePow t) (e : ℕ) : Type :=
  GaloisField (primePowPrime ht) (primePowExp ht * e)

/-- Explicit unfolding of `ExtField`. -/
theorem extField_def {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    ExtField ht e = GaloisField (primePowPrime ht) (primePowExp ht * e) := by
  rfl

/-- Field structure on `ExtField ht e`. -/
noncomputable instance instFieldExtField {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    Field (ExtField ht e) :=
  inferInstanceAs (Field (GaloisField (primePowPrime ht) (primePowExp ht * e)))

/-- `ZMod p`-algebra structure on `ExtField ht e`. -/
noncomputable instance instAlgebraZModExtField {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    Algebra (ZMod (primePowPrime ht)) (ExtField ht e) :=
  inferInstanceAs
    (Algebra (ZMod (primePowPrime ht)) (GaloisField (primePowPrime ht) (primePowExp ht * e)))

/-- Finiteness of `ExtField ht e`. -/
instance instFiniteExtField {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    Finite (ExtField ht e) := by
  rw [extField_def]
  infer_instance

/-- `Fintype` structure on `ExtField ht e`. -/
noncomputable instance instFintypeExtField {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    Fintype (ExtField ht e) :=
  Fintype.ofFinite (ExtField ht e)

/-- Canonical intermediate subfield $\mathbb{F}_t \le \mathbb{F}_{t^e}$ fixed by $x \mapsto x^t$. -/
noncomputable def baseFieldSubfield {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    IntermediateField (ZMod (primePowPrime ht)) (ExtField ht e) :=
  IntermediateField.frobeniusPow (ZMod (primePowPrime ht)) (ExtField ht e) (primePowExp ht)

/-- Explicit unfolding of `baseFieldSubfield`. -/
theorem baseFieldSubfield_def {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    baseFieldSubfield ht e =
      IntermediateField.frobeniusPow (ZMod (primePowPrime ht)) (ExtField ht e)
        (primePowExp ht) := by
  rfl

/-- Canonical base field carrier $\mathbb{F}_t$ inside `ExtField ht e`. -/
abbrev BaseField {t : ℕ} (ht : IsPrimePow t) (e : ℕ) : Type :=
  baseFieldSubfield ht e

/-- `Fintype` structure on `BaseField ht e`. -/
noncomputable instance instFintypeBaseField {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    Fintype (BaseField ht e) :=
  Fintype.ofFinite (BaseField ht e)

private theorem finrank_zmod_extField {t e : ℕ} (ht : IsPrimePow t) (he : 1 ≤ e) :
    Module.finrank (ZMod (primePowPrime ht)) (ExtField ht e) = primePowExp ht * e := by
  have hk : 0 < primePowExp ht := primePowExp_pos ht
  have hke : primePowExp ht * e ≠ 0 := Nat.mul_ne_zero hk.ne' (by omega)
  exact GaloisField.finrank (primePowPrime ht) hke

/-- For $e \ge 1$, the base field `BaseField ht e` has cardinality $t$. -/
theorem card_baseField {t e : ℕ} (ht : IsPrimePow t) (he : 1 ≤ e) :
    Fintype.card (BaseField ht e) = t := by
  have hdvd : primePowExp ht ∣ Module.finrank (ZMod (primePowPrime ht)) (ExtField ht e) := by
    rw [finrank_zmod_extField ht he]
    exact dvd_mul_right (primePowExp ht) e
  have hcard : Nat.card (BaseField ht e) = t := by
    change Nat.card (IntermediateField.frobeniusPow (ZMod (primePowPrime ht))
      (ExtField ht e) (primePowExp ht)) = t
    rw [IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod,
      primePowPrime_pow_exp ht]
  rwa [Nat.card_eq_fintype_card] at hcard

/-- For $e \ge 1$, the field extension `ExtField ht e / BaseField ht e` has degree $e$. -/
theorem finrank_extField {t e : ℕ} (ht : IsPrimePow t) (he : 1 ≤ e) :
    Module.finrank (BaseField ht e) (ExtField ht e) = e := by
  have hk : 0 < primePowExp ht := primePowExp_pos ht
  have hdvd : primePowExp ht ∣ Module.finrank (ZMod (primePowPrime ht)) (ExtField ht e) := by
    rw [finrank_zmod_extField ht he]
    exact dvd_mul_right (primePowExp ht) e
  have hfinF : Module.finrank (ZMod (primePowPrime ht)) (BaseField ht e) = primePowExp ht :=
    IntermediateField.finrank_frobeniusPow_of_dvd hdvd
  have hmul := Module.finrank_mul_finrank (ZMod (primePowPrime ht))
    (BaseField ht e) (ExtField ht e)
  rw [hfinF, finrank_zmod_extField ht he] at hmul
  exact Nat.eq_of_mul_eq_mul_left hk hmul

/-- For $e \ge 1$, the extension field `ExtField ht e` has cardinality $t^e$. -/
theorem card_extField {t e : ℕ} (ht : IsPrimePow t) (he : 1 ≤ e) :
    Fintype.card (ExtField ht e) = t ^ e := by
  rw [Module.card_eq_pow_finrank (K := BaseField ht e) (V := ExtField ht e),
    card_baseField ht he, finrank_extField ht he]

/-- Canonical $|F|$-linearized polynomial witness for $X^{|F|} - X$ over
`ExtField ht e / BaseField ht e`. -/
theorem canonicalIsQLinearized {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    (canonicalPoly (BaseField ht e) (ExtField ht e)).IsQLinearized
      (Nat.card (BaseField ht e)) :=
  isQLinearized_canonicalPoly (BaseField ht e) (ExtField ht e)

/-- One-dimensionality of the kernel of `canonicalPoly` over `ExtField ht e / BaseField ht e`. -/
theorem canonicalFinrankKer {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    Module.finrank (BaseField ht e) (canonicalIsQLinearized ht e).rootSubmodule = 1 :=
  finrank_rootSubmodule_canonicalPoly (BaseField ht e) (ExtField ht e)

/-- Vertex type of the canonical prime-power graph $\Gamma_{t, e}$. -/
abbrev CanonicalVertex {t : ℕ} (ht : IsPrimePow t) (e : ℕ) : Type :=
  Vertex (canonicalIsQLinearized ht e)

/-- Canonical prime-power linearized-polynomial graph $\Gamma_{t, e}$ on $t^{2e - 1}$ vertices. -/
noncomputable def canonicalGammaGraph {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    SimpleGraph (CanonicalVertex ht e) :=
  gammaGraph (canonicalIsQLinearized ht e)

/-- Explicit unfolding of `canonicalGammaGraph`. -/
theorem canonicalGammaGraph_def {t : ℕ} (ht : IsPrimePow t) (e : ℕ) :
    canonicalGammaGraph ht e = gammaGraph (canonicalIsQLinearized ht e) := by rfl

/-- Adjacency characterization in `canonicalGammaGraph ht e`. -/
@[simp]
theorem canonicalGammaGraph_adj {t : ℕ} (ht : IsPrimePow t) (e : ℕ)
    {v w : CanonicalVertex ht e} :
    (canonicalGammaGraph ht e).Adj v w ↔
      v ≠ w ∧ AlgAdj (canonicalIsQLinearized ht e) v w := by rfl

/-- For any prime power $t$ and integer $e \ge 1$, the canonical image subspace $R_L$ has
cardinality $t^{e - 1}$. -/
theorem card_canonicalImageSpace {t e : ℕ} (ht : IsPrimePow t) (he : 1 ≤ e) :
    Fintype.card (imageSpace (canonicalIsQLinearized ht e)) = t ^ (e - 1) := by
  rw [card_imageSpace (canonicalIsQLinearized ht e) (canonicalFinrankKer ht e),
    card_baseField ht he, finrank_extField ht he]

/-- For any prime power $t$ and integer $e \ge 1$, `CanonicalVertex ht e` has cardinality
$t^{2e - 1}$. -/
theorem card_canonicalVertex {t e : ℕ} (ht : IsPrimePow t) (he : 1 ≤ e) :
    Fintype.card (CanonicalVertex ht e) = t ^ (2 * e - 1) := by
  rw [card_vertex (canonicalIsQLinearized ht e) (canonicalFinrankKer ht e),
    card_baseField ht he, finrank_extField ht he]

/-- For any prime power $t$ and integer $e \ge 1$, `canonicalGammaGraph ht e` is
$K_{2, t+1}$-free. -/
theorem canonicalGammaGraph_free {t e : ℕ} (ht : IsPrimePow t) (he : 1 ≤ e) :
    (completeBipartiteGraph (Fin 2) (Fin (t + 1))).Free (canonicalGammaGraph ht e) := by
  have hfree := gammaGraph_free_completeBipartiteGraph
    (canonicalIsQLinearized ht e) (canonicalFinrankKer ht e)
  rwa [card_baseField ht he, ← canonicalGammaGraph_def] at hfree

end Canonical

end Papers.arxiv_2606_02855
