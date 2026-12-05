module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 5-torus for odd modulus", arXiv:2604.27140, https://arxiv.org/abs/2604.27140v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.CycleFactor
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
# Core Definitions for the Directed 5-Torus, the Root Flat, and the Zero-Set Latin Table

This module formalizes the foundational objects from Sections 1--3 and Appendix A (Table 2) of
SangHyun Park, *Hamilton decompositions of the directed 5-torus for odd modulus*
(`arXiv:2604.27140v1`):

1. **The directed 5-torus and root flat** (Sections 1--2):
   - Vertex group `Vertex m := ZMod 5 → ZMod m` and standard generators `stdBasis m i` ($e_i$).
   - The directed 5-torus `directedTorus5 m : Digraph (Vertex m)` ($D_5(m)$) and its isomorphism
     `directedTorus5CayleyIso` with `Digraph.cayley (Multiplicative (Vertex m))`.
   - Layer sum `sigmaSum` ($\sigma(x) = \sum_{i=0}^4 x_i$, via `univ_zmod5` and `sum_zmod5`),
     layers $X_t$, the root flat `RootFlat m` ($A_m = \{w \in (\mathbb{Z}_m)^5 : \sum_i w_i = 0\}$),
     basis vectors `qVec m i` ($q_i = e_i - e_4$ for $i \in \{0,1,2,3\}$, $q_4 = 0$), and layer
     projections `iotaLayer` / `iotaRootFlat` ($\iota_t(x) = x - t e_4$).
2. **The zero-set Latin table** (Section 3, Table 1 & Table 2):
   - Root-flat zero-set `zeroSet w` ($Z(w)$), cyclic subset shift `shiftFinset S k` ($S + k$),
     shifted zero-set `shiftedZeroSet w` ($S(w) = Z(w) - 1$), and cyclic shift
     `tauShift` ($\tau_s$).
   - The layer-1 zero-set Latin table `lambda1Fun` / `lambda1Table` ($\Lambda_1(S) \in S_5$), its
     cyclic equivariance law `lambda1Table_shift`, and the color-0 selector `selectorP`
     ($p(Z) = \Lambda_1(Z - 1)(0)$) together with Table 2 and selector classification rules.
-/

public section

namespace Papers.arxiv_2604_27140

open Finset Function

/-! ### Section 1 & 2: The Directed 5-Torus, Layers, and the Root Flat -/

/-- The vertex group $(\mathbb{Z}_m)^5$ of the directed 5-torus $D_5(m)$, with coordinates indexed
by $\mathbb{Z}_5 = \{0,1,2,3,4\}$. -/
abbrev Vertex (m : ℕ) : Type := ZMod 5 → ZMod m

/-- The $i$-th standard basis generator $e_i \in (\mathbb{Z}_m)^5$ for $i \in \mathbb{Z}_5$. -/
def stdBasis (m : ℕ) (i : ZMod 5) : Vertex m :=
  Pi.single i 1

@[simp]
theorem stdBasis_apply (m : ℕ) (i j : ZMod 5) :
    stdBasis m i j = if j = i then (1 : ZMod m) else 0 := by
  simp [stdBasis, Pi.single_apply]

theorem stdBasis_apply_self (m : ℕ) (i : ZMod 5) :
    stdBasis m i i = (1 : ZMod m) := by
  simp [stdBasis]

theorem stdBasis_apply_of_ne (m : ℕ) {i j : ZMod 5} (h : j ≠ i) :
    stdBasis m i j = 0 := by
  simp [stdBasis, h]

/-- The connection set $\{e_0, e_1, e_2, e_3, e_4\} \subseteq (\mathbb{Z}_m)^5$. -/
def torusGenerators (m : ℕ) : Set (Vertex m) :=
  Set.range (stdBasis m)

@[simp]
theorem mem_torusGenerators_iff {m : ℕ} {v : Vertex m} :
    v ∈ torusGenerators m ↔ ∃ i : ZMod 5, stdBasis m i = v := by rfl

/-- The directed 5-dimensional torus $D_5(m) = \mathrm{Cay}((\mathbb{Z}_m)^5,
\{e_0, e_1, e_2, e_3, e_4\})$, with directed arcs $x \to x + e_i$ (`d5_odd.tex:44-46, 62`). -/
def directedTorus5 (m : ℕ) : Digraph (Vertex m) where
  Adj x y := ∃ i : ZMod 5, y = x + stdBasis m i

@[simp]
theorem directedTorus5_adj {m : ℕ} (x y : Vertex m) :
    (directedTorus5 m).Adj x y ↔ ∃ i : ZMod 5, y = x + stdBasis m i := by rfl

/-- The multiplicative connection set corresponding to `{e_0, e_1, e_2, e_3, e_4}` in
`Multiplicative (Vertex m)`. -/
def multiplicativeTorusGenerators (m : ℕ) : Set (Multiplicative (Vertex m)) :=
  Multiplicative.ofAdd '' torusGenerators m

/-- Digraph isomorphism identifying `directedTorus5 m` with the canonical group Cayley digraph
`Digraph.cayley (Multiplicative (Vertex m)) (multiplicativeTorusGenerators m)`. -/
def directedTorus5CayleyIso (m : ℕ) :
    (directedTorus5 m).Iso
      (Digraph.cayley (Multiplicative (Vertex m)) (multiplicativeTorusGenerators m)) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := by
    intro x y
    change (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y ∈
      Multiplicative.ofAdd '' torusGenerators m ↔ (directedTorus5 m).Adj x y
    rw [← ofAdd_neg, ← ofAdd_add, Multiplicative.ofAdd.injective.mem_set_image,
      mem_torusGenerators_iff, directedTorus5_adj]
    exact exists_congr fun i ↦
      ⟨fun h ↦ by rw [h, add_neg_cancel_left],
        fun h ↦ by rw [h, neg_add_cancel_left]⟩

/-- Constructive coordinate vector `(w₀, w₁, w₂, w₃, w₄) : Vertex m`. -/
@[expose]
def mkVertex {m : ℕ} (w₀ w₁ w₂ w₃ w₄ : ZMod m) : Vertex m :=
  ![w₀, w₁, w₂, w₃, w₄]

@[simp] theorem mkVertex_zero {m : ℕ} (w₀ w₁ w₂ w₃ w₄ : ZMod m) :
    mkVertex w₀ w₁ w₂ w₃ w₄ 0 = w₀ := by rfl
@[simp] theorem mkVertex_one {m : ℕ} (w₀ w₁ w₂ w₃ w₄ : ZMod m) :
    mkVertex w₀ w₁ w₂ w₃ w₄ 1 = w₁ := by rfl
@[simp] theorem mkVertex_two {m : ℕ} (w₀ w₁ w₂ w₃ w₄ : ZMod m) :
    mkVertex w₀ w₁ w₂ w₃ w₄ 2 = w₂ := by rfl
@[simp] theorem mkVertex_three {m : ℕ} (w₀ w₁ w₂ w₃ w₄ : ZMod m) :
    mkVertex w₀ w₁ w₂ w₃ w₄ 3 = w₃ := by rfl
@[simp] theorem mkVertex_four {m : ℕ} (w₀ w₁ w₂ w₃ w₄ : ZMod m) :
    mkVertex w₀ w₁ w₂ w₃ w₄ 4 = w₄ := by rfl

theorem vertex_ext {m : ℕ} {x y : Vertex m}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) :
    x = y := by
  ext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem stdBasis_zero (m : ℕ) : stdBasis m 0 = mkVertex 1 0 0 0 0 := by
  ext j; fin_cases j <;> rfl
theorem stdBasis_one (m : ℕ) : stdBasis m 1 = mkVertex 0 1 0 0 0 := by
  ext j; fin_cases j <;> rfl
theorem stdBasis_two (m : ℕ) : stdBasis m 2 = mkVertex 0 0 1 0 0 := by
  ext j; fin_cases j <;> rfl
theorem stdBasis_three (m : ℕ) : stdBasis m 3 = mkVertex 0 0 0 1 0 := by
  ext j; fin_cases j <;> rfl
theorem stdBasis_four (m : ℕ) : stdBasis m 4 = mkVertex 0 0 0 0 1 := by
  ext j; fin_cases j <;> rfl

theorem mkVertex_eq_iff {m : ℕ} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ZMod m} :
    mkVertex a₀ a₁ a₂ a₃ a₄ = mkVertex b₀ b₁ b₂ b₃ b₄ ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3, congrFun h 4⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

theorem univ_zmod5 : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide

theorem sum_zmod5 {M : Type*} [AddCommMonoid M] (f : ZMod 5 → M) :
    ∑ i : ZMod 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 :=
  Fin.sum_univ_five f

/-- The coordinate-sum homomorphism $\sigma(x) = x_0 + x_1 + x_2 + x_3 + x_4 \pmod m$
(`d5_odd.tex:117`). -/
def sigmaSum (m : ℕ) (x : Vertex m) : ZMod m :=
  ∑ i : ZMod 5, x i

theorem sigmaSum_def (m : ℕ) (x : Vertex m) :
    sigmaSum m x = ∑ i : ZMod 5, x i := by rfl

theorem sigmaSum_eq (m : ℕ) (x : Vertex m) :
    sigmaSum m x = x 0 + x 1 + x 2 + x 3 + x 4 :=
  sum_zmod5 x

@[simp]
theorem sigmaSum_zero (m : ℕ) : sigmaSum m 0 = 0 := by
  simp [sigmaSum]

@[simp]
theorem sigmaSum_add (m : ℕ) (x y : Vertex m) :
    sigmaSum m (x + y) = sigmaSum m x + sigmaSum m y := by
  simp [sigmaSum, Finset.sum_add_distrib]

@[simp]
theorem sigmaSum_neg (m : ℕ) (x : Vertex m) :
    sigmaSum m (-x) = -sigmaSum m x := by
  simp [sigmaSum, Finset.sum_neg_distrib]

@[simp]
theorem sigmaSum_sub (m : ℕ) (x y : Vertex m) :
    sigmaSum m (x - y) = sigmaSum m x - sigmaSum m y := by
  simp [sigmaSum, Finset.sum_sub_distrib]

@[simp]
theorem sigmaSum_smul (m : ℕ) (c : ZMod m) (x : Vertex m) :
    sigmaSum m (c • x) = c * sigmaSum m x := by
  simp [sigmaSum, Finset.mul_sum]

@[simp]
theorem sigmaSum_stdBasis (m : ℕ) (i : ZMod 5) :
    sigmaSum m (stdBasis m i) = 1 := by
  simp [sigmaSum, stdBasis]

@[simp]
theorem sigmaSum_mkVertex {m : ℕ} (w₀ w₁ w₂ w₃ w₄ : ZMod m) :
    sigmaSum m (mkVertex w₀ w₁ w₂ w₃ w₄) = w₀ + w₁ + w₂ + w₃ + w₄ := by
  simp [sigmaSum_eq]

/-- The layer $X_t = \{x \in (\mathbb{Z}_m)^5 : \sigma(x) = t\}$ (`d5_odd.tex:118`). -/
def Layer (m : ℕ) (t : ZMod m) : Set (Vertex m) :=
  {x : Vertex m | sigmaSum m x = t}

@[simp]
theorem mem_layer_iff {m : ℕ} {t : ZMod m} {x : Vertex m} :
    x ∈ Layer m t ↔ sigmaSum m x = t := by rfl

/-- Every directed arc $x \to x + e_i$ in $D_5(m)$ goes from $X_t$ to $X_{t+1}$
(`d5_odd.tex:120`). -/
theorem sigmaSum_add_stdBasis (m : ℕ) (x : Vertex m) (i : ZMod 5) :
    sigmaSum m (x + stdBasis m i) = sigmaSum m x + 1 := by
  rw [sigmaSum_add, sigmaSum_stdBasis]

/-- The root flat $A_m = \{w \in (\mathbb{Z}_m)^5 : \sum_{i=0}^4 w_i = 0\}$ as an additive
subgroup of $(\mathbb{Z}_m)^5$ (`d5_odd.tex:109`). -/
def rootFlatSubgroup (m : ℕ) : AddSubgroup (Vertex m) where
  carrier := {w : Vertex m | sigmaSum m w = 0}
  zero_mem' := sigmaSum_zero m
  add_mem' {a b} ha hb := by
    change sigmaSum m (a + b) = 0
    rw [sigmaSum_add, ha, hb, add_zero]
  neg_mem' {a} ha := by
    change sigmaSum m (-a) = 0
    rw [sigmaSum_neg, ha, neg_zero]

@[simp]
theorem mem_rootFlatSubgroup_iff {m : ℕ} {w : Vertex m} :
    w ∈ rootFlatSubgroup m ↔ sigmaSum m w = 0 := by rfl

/-- The root flat type $A_m$ (`d5_odd.tex:109`). -/
abbrev RootFlat (m : ℕ) : Type := rootFlatSubgroup m

instance instDecidablePredMemRootFlatSubgroup (m : ℕ) :
    DecidablePred (· ∈ rootFlatSubgroup m) :=
  fun w ↦ decidable_of_iff (sigmaSum m w = 0) mem_rootFlatSubgroup_iff.symm

@[ext]
theorem RootFlat.ext {m : ℕ} {w₁ w₂ : RootFlat m} (h : ∀ i : ZMod 5, w₁.1 i = w₂.1 i) :
    w₁ = w₂ :=
  Subtype.ext (funext h)

@[simp]
theorem RootFlat.sigmaSum_coe {m : ℕ} (w : RootFlat m) :
    sigmaSum m (w : Vertex m) = 0 := w.2

theorem RootFlat.sum_coords {m : ℕ} (w : RootFlat m) :
    w.1 0 + w.1 1 + w.1 2 + w.1 3 + w.1 4 = 0 := by
  rw [← sigmaSum_eq]
  exact w.2

theorem RootFlat.coord_four_eq {m : ℕ} (w : RootFlat m) :
    w.1 4 = -(w.1 0 + w.1 1 + w.1 2 + w.1 3) := by
  exact eq_neg_of_add_eq_zero_right w.sum_coords

/-- Construct an element of the root flat $A_m$ from its five coordinates and proof that their
sum is zero. -/
@[expose]
def mkRootFlat {m : ℕ} (w₀ w₁ w₂ w₃ w₄ : ZMod m)
    (h : w₀ + w₁ + w₂ + w₃ + w₄ = 0) : RootFlat m :=
  ⟨mkVertex w₀ w₁ w₂ w₃ w₄, by
    rw [mem_rootFlatSubgroup_iff, sigmaSum_mkVertex]
    exact h⟩

@[simp]
theorem mkRootFlat_coe {m : ℕ} (w₀ w₁ w₂ w₃ w₄ : ZMod m) (h) :
    (mkRootFlat w₀ w₁ w₂ w₃ w₄ h : Vertex m) = mkVertex w₀ w₁ w₂ w₃ w₄ := by rfl

theorem mkRootFlat_eq_iff {m : ℕ} {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ZMod m}
    {ha : a₀ + a₁ + a₂ + a₃ + a₄ = 0} {hb : b₀ + b₁ + b₂ + b₃ + b₄ = 0} :
    mkRootFlat a₀ a₁ a₂ a₃ a₄ ha = mkRootFlat b₀ b₁ b₂ b₃ b₄ hb ↔
      a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ := by
  rw [Subtype.ext_iff, mkRootFlat_coe, mkRootFlat_coe, mkVertex_eq_iff]

theorem eq_mkRootFlat_iff {m : ℕ} {w : RootFlat m} {b₀ b₁ b₂ b₃ b₄ : ZMod m}
    {hb : b₀ + b₁ + b₂ + b₃ + b₄ = 0} :
    w = mkRootFlat b₀ b₁ b₂ b₃ b₄ hb ↔
      w.1 0 = b₀ ∧ w.1 1 = b₁ ∧ w.1 2 = b₂ ∧ w.1 3 = b₃ ∧ w.1 4 = b₄ := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    ext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

/-- Construct a root-flat point in $A_m$ from its first four coordinates $(w_0, w_1, w_2, w_3)$,
recovering $w_4 = -(w_0 + w_1 + w_2 + w_3)$ (`d5_odd.tex:1113-1116`). -/
def rootFlatOfFour {m : ℕ} (w₀ w₁ w₂ w₃ : ZMod m) : RootFlat m :=
  mkRootFlat w₀ w₁ w₂ w₃ (-(w₀ + w₁ + w₂ + w₃)) (add_neg_cancel _)

@[simp]
theorem rootFlatOfFour_coe {m : ℕ} (w₀ w₁ w₂ w₃ : ZMod m) :
    (rootFlatOfFour w₀ w₁ w₂ w₃ : Vertex m) =
      mkVertex w₀ w₁ w₂ w₃ (-(w₀ + w₁ + w₂ + w₃)) := by rfl

/-- Equivalence between `Fin 4 → ZMod m` and the root flat $A_m$ by recovering the fifth
coordinate $w_4 = -w_0 - w_1 - w_2 - w_3$. -/
def rootFlatEquivFour (m : ℕ) : (Fin 4 → ZMod m) ≃ RootFlat m where
  toFun u := rootFlatOfFour (u 0) (u 1) (u 2) (u 3)
  invFun w i := w.1 (i.val : ZMod 5)
  left_inv u := by
    ext i
    fin_cases i <;> rfl
  right_inv w := by
    symm
    unfold rootFlatOfFour
    rw [eq_mkRootFlat_iff]
    exact ⟨rfl, rfl, rfl, rfl, w.coord_four_eq⟩

/-- The root flat $A_m$ has cardinality $|A_m| = m^4$ (`d5_odd.tex:115`). -/
theorem card_rootFlat (m : ℕ) [NeZero m] : Fintype.card (RootFlat m) = m ^ 4 := by
  rw [← Fintype.card_congr (rootFlatEquivFour m)]
  simp [ZMod.card]

/-- The root-flat vectors $q_i = e_i - e_4$ for $i \in \{0,1,2,3\}$ and $q_4 = 0$
(note that $e_4 - e_4 = 0$, so $q_i = e_i - e_4$ for all $i \in \mathbb{Z}_5$;
`d5_odd.tex:112-113`). -/
def qVec (m : ℕ) (i : ZMod 5) : RootFlat m :=
  ⟨stdBasis m i - stdBasis m 4, by
    rw [mem_rootFlatSubgroup_iff, sigmaSum_sub, sigmaSum_stdBasis, sigmaSum_stdBasis, sub_self]⟩

@[simp]
theorem qVec_coe (m : ℕ) (i : ZMod 5) :
    (qVec m i : Vertex m) = stdBasis m i - stdBasis m 4 := by rfl

@[simp]
theorem qVec_four (m : ℕ) : qVec m 4 = 0 := by
  ext j
  simp [qVec_coe]

@[simp]
theorem qVec_apply (m : ℕ) (i j : ZMod 5) :
    (qVec m i : Vertex m) j = (if j = i then (1 : ZMod m) else 0) - (if j = 4 then 1 else 0) := by
  simp [qVec_coe]

/-- The layer identification map $\iota_t(x) = x - t e_4$ (`d5_odd.tex:122`). -/
def iotaLayer (m : ℕ) (t : ZMod m) (x : Vertex m) : Vertex m :=
  x - t • stdBasis m 4

@[simp]
theorem iotaLayer_apply (m : ℕ) (t : ZMod m) (x : Vertex m) (j : ZMod 5) :
    iotaLayer m t x j = x j - t * stdBasis m 4 j := by rfl

theorem sigmaSum_iotaLayer (m : ℕ) (t : ZMod m) (x : Vertex m) :
    sigmaSum m (iotaLayer m t x) = sigmaSum m x - t := by
  simp [iotaLayer]

/-- Projection $\iota_{\sigma(x)}(x) \in A_m$ of any torus vertex $x \in (\mathbb{Z}_m)^5$ onto
the root flat $A_m$ (`d5_odd.tex:122-124`). -/
def iotaRootFlat (m : ℕ) (x : Vertex m) : RootFlat m :=
  ⟨iotaLayer m (sigmaSum m x) x, by
    rw [mem_rootFlatSubgroup_iff, sigmaSum_iotaLayer, sub_self]⟩

@[simp]
theorem iotaRootFlat_coe (m : ℕ) (x : Vertex m) :
    (iotaRootFlat m x : Vertex m) = iotaLayer m (sigmaSum m x) x := by rfl

/-- Inverse layer embedding $\iota_t^{-1}(w) = w + t e_4 \in X_t$ (`d5_odd.tex:122`). -/
def unIotaLayer (m : ℕ) (t : ZMod m) (w : RootFlat m) : Vertex m :=
  w.1 + t • stdBasis m 4

@[simp]
theorem sigmaSum_unIotaLayer (m : ℕ) (t : ZMod m) (w : RootFlat m) :
    sigmaSum m (unIotaLayer m t w) = t := by
  simp [unIotaLayer]

@[simp]
theorem iotaRootFlat_unIotaLayer (m : ℕ) (t : ZMod m) (w : RootFlat m) :
    iotaRootFlat m (unIotaLayer m t w) = w := by
  apply Subtype.ext
  simp [iotaRootFlat_coe, iotaLayer, unIotaLayer]

@[simp]
theorem unIotaLayer_sigmaSum_iotaRootFlat (m : ℕ) (x : Vertex m) :
    unIotaLayer m (sigmaSum m x) (iotaRootFlat m x) = x := by
  simp [unIotaLayer, iotaRootFlat_coe, iotaLayer]

/-- Canonical decomposition $(\mathbb{Z}_m)^5 \simeq \mathbb{Z}_m \times A_m$ sending
$x \mapsto (\sigma(x), \iota_{\sigma(x)}(x))$ (`d5_odd.tex:120-124`). -/
def vertexEquivLayerRootFlat (m : ℕ) : Vertex m ≃ ZMod m × RootFlat m where
  toFun x := (sigmaSum m x, iotaRootFlat m x)
  invFun p := unIotaLayer m p.1 p.2
  left_inv x := unIotaLayer_sigmaSum_iotaRootFlat m x
  right_inv p := Prod.ext (sigmaSum_unIotaLayer m p.1 p.2) (iotaRootFlat_unIotaLayer m p.1 p.2)

/-- Using direction $e_i$ in the torus adds $\iota_{t+1}(x + e_i) - \iota_t(x) = e_i - e_4 = q_i$
in $A_m$ (`d5_odd.tex:124-128`). -/
theorem iotaRootFlat_add_stdBasis (m : ℕ) (x : Vertex m) (i : ZMod 5) :
    iotaRootFlat m (x + stdBasis m i) = iotaRootFlat m x + qVec m i := by
  apply Subtype.ext
  simp only [iotaRootFlat_coe, sigmaSum_add_stdBasis, iotaLayer, AddSubgroup.coe_add, qVec_coe,
    add_smul, one_smul]
  abel

/-! ### Section 3: The Zero-Set Latin Table -/

/-- The zero-set $Z(w) = \{i \in \mathbb{Z}_5 : w_i = 0\}$ of a root-flat point $w \in A_m$
(`d5_odd.tex:157`). -/
def zeroSet {m : ℕ} (w : RootFlat m) : Finset (ZMod 5) :=
  Finset.univ.filter fun i : ZMod 5 ↦ w.1 i = 0

@[simp]
theorem mem_zeroSet_iff {m : ℕ} {w : RootFlat m} {i : ZMod 5} :
    i ∈ zeroSet w ↔ w.1 i = 0 := by
  simp [zeroSet]

/-- For every root-flat point $w \in A_m$, its zero-set $Z(w)$ never has cardinality $4$: if four
coordinates vanish, the root-flat relation $\sum_{i=0}^4 w_i = 0$ forces the fifth to vanish
as well (`d5_odd.tex:188-189, 1084`). -/
theorem card_zeroSet_ne_four {m : ℕ} (w : RootFlat m) :
    (zeroSet w).card ≠ 4 := by
  intro hcard
  have hcompl : (Finset.univ \ zeroSet w).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hcard]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl
  have hj_not : j ∉ zeroSet w := by
    have : j ∈ Finset.univ \ zeroSet w := by rw [hj]; exact Finset.mem_singleton_self j
    exact (Finset.mem_sdiff.mp this).2
  have hsum_split := Finset.sum_sdiff (s₁ := zeroSet w) (s₂ := Finset.univ)
    (f := fun i : ZMod 5 ↦ w.1 i) (Finset.subset_univ _)
  have hsum_zero : ∑ i ∈ zeroSet w, w.1 i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ mem_zeroSet_iff.mp hi
  have hj_zero : w.1 j = 0 := by
    have htotal : sigmaSum m (w : Vertex m) = 0 := w.2
    rw [sigmaSum] at htotal
    rw [hj, Finset.sum_singleton, hsum_zero, add_zero, htotal] at hsum_split
    exact hsum_split
  exact hj_not (mem_zeroSet_iff.mpr hj_zero)

/-- Cyclic translation $S + k = \{i + k : i \in S\}$ of a subset $S \subseteq \mathbb{Z}_5$
(`d5_odd.tex:161, 166`). -/
def shiftFinset (S : Finset (ZMod 5)) (k : ZMod 5) : Finset (ZMod 5) :=
  S.map ⟨fun i ↦ i + k, add_left_injective k⟩

@[simp]
theorem mem_shiftFinset_iff {S : Finset (ZMod 5)} {k j : ZMod 5} :
    j ∈ shiftFinset S k ↔ j - k ∈ S := by
  simp only [shiftFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨i, hi, hij⟩ ↦ by subst hij; simpa using hi,
    fun h ↦ ⟨j - k, h, sub_add_cancel j k⟩⟩

@[simp]
theorem shiftFinset_zero (S : Finset (ZMod 5)) :
    shiftFinset S 0 = S := by
  ext j; simp

theorem shiftFinset_add (S : Finset (ZMod 5)) (k₁ k₂ : ZMod 5) :
    shiftFinset (shiftFinset S k₁) k₂ = shiftFinset S (k₁ + k₂) := by
  ext j; simp [sub_sub, add_comm]

/-- The shifted zero-set $S(w) = Z(w) - 1 = \{i - 1 : i \in Z(w)\} \subseteq \mathbb{Z}_5$
(`d5_odd.tex:161`). -/
def shiftedZeroSet {m : ℕ} (w : RootFlat m) : Finset (ZMod 5) :=
  shiftFinset (zeroSet w) (-1)

theorem shiftedZeroSet_def {m : ℕ} (w : RootFlat m) :
    shiftedZeroSet w = shiftFinset (zeroSet w) (-1) := by rfl

/-- Cyclic shift $\tau_s(c) = c + s \pmod 5$ (`d5_odd.tex:163`). -/
def tauShift (s c : ZMod 5) : ZMod 5 :=
  c + s

/-- Representative rows of the layer-1 zero-set Latin table $\Lambda_1$ from Table 1
(`\label{tab:lambda}`, `d5_odd.tex:170-186`). -/
def lambda1RepRow : Fin 7 → ZMod 5 → ZMod 5
  | 0 => ![0, 1, 2, 3, 4] -- ∅
  | 1 => ![0, 1, 3, 2, 4] -- {0}
  | 2 => ![4, 1, 3, 2, 0] -- {0, 1}
  | 3 => ![4, 1, 3, 0, 2] -- {0, 2}
  | 4 => ![1, 0, 3, 4, 2] -- {0, 1, 2}
  | 5 => ![4, 3, 0, 2, 1] -- {0, 1, 3}
  | 6 => ![0, 1, 2, 3, 4] -- {0, 1, 2, 3, 4} (and size-4 fallback)

/-- The seven representative subsets $S \subseteq \mathbb{Z}_5$ in Table 1
(`d5_odd.tex:170-186`). -/
def lambda1RepSet : Fin 7 → Finset (ZMod 5)
  | 0 => ∅
  | 1 => {0}
  | 2 => {0, 1}
  | 3 => {0, 2}
  | 4 => {0, 1, 2}
  | 5 => {0, 1, 3}
  | 6 => {0, 1, 2, 3, 4}

/-- Computably find the unique cyclic shift $k \in \mathbb{Z}_5$ such that $S = R + k$, if one
exists. -/
def findShift (R S : Finset (ZMod 5)) : Option (ZMod 5) :=
  if S = shiftFinset R 0 then some 0
  else if S = shiftFinset R 1 then some 1
  else if S = shiftFinset R 2 then some 2
  else if S = shiftFinset R 3 then some 3
  else if S = shiftFinset R 4 then some 4
  else none

/-- The layer-1 zero-set Latin table $\Lambda_1(S)(c) \in \mathbb{Z}_5$, defined by cyclic
equivariance $\Lambda_1(S_0 + k)(a + k) = \Lambda_1(S_0)(a) + k \pmod 5$ from the representative
rows in Table 1 (`\label{tab:lambda}`, `d5_odd.tex:163-186`). -/
def lambda1Fun (S : Finset (ZMod 5)) (c : ZMod 5) : ZMod 5 :=
  if S = ∅ then c
  else match findShift {0} S with
  | some k => lambda1RepRow 1 (c - k) + k
  | none =>
    match findShift {0, 1} S with
    | some k => lambda1RepRow 2 (c - k) + k
    | none =>
      match findShift {0, 2} S with
      | some k => lambda1RepRow 3 (c - k) + k
      | none =>
        match findShift {0, 1, 2} S with
        | some k => lambda1RepRow 4 (c - k) + k
        | none =>
          match findShift {0, 1, 3} S with
          | some k => lambda1RepRow 5 (c - k) + k
          | none => c

/-- Every row $c \mapsto \Lambda_1(S)(c)$ of the zero-set Latin table is a permutation of
$\mathbb{Z}_5$ (`d5_odd.tex:163, 224`). -/
theorem bijective_lambda1Fun (S : Finset (ZMod 5)) :
    Function.Bijective (lambda1Fun S) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, rfl⟩
  revert S
  decide

/-- The layer-1 zero-set Latin table $\Lambda_1(S) \in S_5$ packaged as a permutation
`Equiv.Perm (ZMod 5)` (`d5_odd.tex:163`). -/
noncomputable def lambda1Table (S : Finset (ZMod 5)) : Equiv.Perm (ZMod 5) :=
  Equiv.ofBijective (lambda1Fun S) (bijective_lambda1Fun S)

@[simp]
theorem lambda1Table_apply (S : Finset (ZMod 5)) (c : ZMod 5) :
    lambda1Table S c = lambda1Fun S c := by rfl

/-- Verification that $\Lambda_1$ matches all seven representative rows in Table 1
(`\label{tab:lambda}`, `d5_odd.tex:170-186`). -/
theorem lambda1Table_rep (r : Fin 7) (c : ZMod 5) :
    lambda1Fun (lambda1RepSet r) c = lambda1RepRow r c := by
  revert r c
  decide

/-- Cyclic equivariance of the zero-set Latin table $\Lambda_1$:
$\Lambda_1(S + k)(a + k) = \Lambda_1(S)(a) + k \pmod 5$ (`d5_odd.tex:166`). -/
theorem lambda1Table_shift (S : Finset (ZMod 5)) (k a : ZMod 5) :
    lambda1Fun (shiftFinset S k) (a + k) = lambda1Fun S a + k := by
  revert S k a
  decide

/-- The color-0 selector $p(Z) = \Lambda_1(Z - 1)(0)$ (`d5_odd.tex:192`). -/
def selectorP (Z : Finset (ZMod 5)) : ZMod 5 :=
  lambda1Fun (shiftFinset Z (-1)) 0

theorem selectorP_def (Z : Finset (ZMod 5)) :
    selectorP Z = lambda1Fun (shiftFinset Z (-1)) 0 := by rfl

/-- For any color $c \in \mathbb{Z}_5$ and subset $Z \subseteq \mathbb{Z}_5$,
$\Lambda_1((Z + c) - 1)(c) = p(Z) + c$ (`d5_odd.tex:261-264`). -/
theorem lambda1Table_shift_sub_one (Z : Finset (ZMod 5)) (c : ZMod 5) :
    lambda1Fun (shiftFinset (shiftFinset Z c) (-1)) c = selectorP Z + c := by
  revert Z c
  decide

/-! ### Table 2 and Selector Classification Rules (`d5_odd.tex:376-384, 451-550, 684-750, 960`) -/

/-- Explicit Table 2 values (`\label{tab:selector}`, `d5_odd.tex:960-977`) of the color-0
selector $p(Z) = \Lambda_1(Z - 1)(0)$ on all 27 feasible root-flat zero-sets. -/
theorem selectorP_table_values :
    selectorP ∅ = 0 ∧
    selectorP {0} = 0 ∧
    selectorP {1} = 0 ∧
    selectorP {2} = 0 ∧
    selectorP {3} = 4 ∧
    selectorP {4} = 1 ∧
    selectorP {0, 1} = 0 ∧
    selectorP {0, 2} = 0 ∧
    selectorP {0, 3} = 2 ∧
    selectorP {0, 4} = 1 ∧
    selectorP {1, 2} = 4 ∧
    selectorP {1, 3} = 4 ∧
    selectorP {1, 4} = 1 ∧
    selectorP {2, 3} = 1 ∧
    selectorP {2, 4} = 3 ∧
    selectorP {3, 4} = 4 ∧
    selectorP {0, 1, 2} = 4 ∧
    selectorP {0, 1, 3} = 2 ∧
    selectorP {0, 1, 4} = 1 ∧
    selectorP {0, 2, 3} = 2 ∧
    selectorP {0, 2, 4} = 3 ∧
    selectorP {0, 3, 4} = 1 ∧
    selectorP {1, 2, 3} = 1 ∧
    selectorP {1, 2, 4} = 4 ∧
    selectorP {1, 3, 4} = 4 ∧
    selectorP {2, 3, 4} = 3 ∧
    selectorP {0, 1, 2, 3, 4} = 0 := by
  decide

/-- On feasible zero-sets ($\#Z \ne 4$), $p(Z) = 2$ if and only if $0 \in Z$, $3 \in Z$, and
$4 \notin Z$, i.e. $Z \in \{\{0,3\}, \{0,1,3\}, \{0,2,3\}\}$ (`d5_odd.tex:376-384`). -/
theorem selectorP_eq_two_iff_of_card_ne_four {Z : Finset (ZMod 5)} (hcard : Z.card ≠ 4) :
    selectorP Z = 2 ↔ (0 : ZMod 5) ∈ Z ∧ (3 : ZMod 5) ∈ Z ∧ (4 : ZMod 5) ∉ Z := by
  revert Z
  decide

/-- For any root-flat point $w \in A_m$, $p(Z(w)) = 2 \iff w_0 = 0 \wedge w_3 = 0 \wedge w_4 \ne 0$
(`d5_odd.tex:382`). -/
theorem selectorP_zeroSet_eq_two_iff {m : ℕ} (w : RootFlat m) :
    selectorP (zeroSet w) = 2 ↔ w.1 0 = 0 ∧ w.1 3 = 0 ∧ w.1 4 ≠ 0 := by
  rw [selectorP_eq_two_iff_of_card_ne_four (card_zeroSet_ne_four w)]
  simp [mem_zeroSet_iff]

/-- Rule 1 (`d5_odd.tex:454-460`): if $w_2 \ne 0$, $w_3 \ne 0$, and $w_4 \ne 0$, then
$p(Z(w)) = 0$. -/
theorem selectorP_zeroSet_eq_zero_of_w2_w3_w4_ne_zero {m : ℕ} {w : RootFlat m}
    (hw2 : w.1 2 ≠ 0) (hw3 : w.1 3 ≠ 0) (hw4 : w.1 4 ≠ 0) :
    selectorP (zeroSet w) = 0 := by
  have h : ∀ Z : Finset (ZMod 5), (2 : ZMod 5) ∉ Z → (3 : ZMod 5) ∉ Z → (4 : ZMod 5) ∉ Z →
      selectorP Z = 0 := by decide
  exact h (zeroSet w) (by simpa using hw2) (by simpa using hw3) (by simpa using hw4)

/-- Rule 2 (`d5_odd.tex:460-464`): if $w_2 \ne 0$, $w_3 \ne 0$, and $w_4 = 0$, then
$p(Z(w)) = 1$. -/
theorem selectorP_zeroSet_eq_one_of_w2_w3_ne_zero_w4_eq_zero {m : ℕ} {w : RootFlat m}
    (hw2 : w.1 2 ≠ 0) (hw3 : w.1 3 ≠ 0) (hw4 : w.1 4 = 0) :
    selectorP (zeroSet w) = 1 := by
  have h : ∀ Z : Finset (ZMod 5), (2 : ZMod 5) ∉ Z → (3 : ZMod 5) ∉ Z → (4 : ZMod 5) ∈ Z →
      selectorP Z = 1 := by decide
  exact h (zeroSet w) (by simpa using hw2) (by simpa using hw3) (by simpa using hw4)

/-- Rule 3 (`d5_odd.tex:713-716`): if $w_1 \ne 0$, $w_2 = 0$, $w_3 \ne 0$, and $w_4 \ne 0$, then
$p(Z(w)) = 0$. -/
theorem selectorP_zeroSet_eq_zero_of_w1_w3_w4_ne_zero_w2_eq_zero {m : ℕ} {w : RootFlat m}
    (hw1 : w.1 1 ≠ 0) (hw2 : w.1 2 = 0) (hw3 : w.1 3 ≠ 0) (hw4 : w.1 4 ≠ 0) :
    selectorP (zeroSet w) = 0 := by
  have h : ∀ Z : Finset (ZMod 5), (1 : ZMod 5) ∉ Z → (2 : ZMod 5) ∈ Z → (3 : ZMod 5) ∉ Z →
      (4 : ZMod 5) ∉ Z → selectorP Z = 0 := by decide
  exact h (zeroSet w) (by simpa using hw1) (by simpa using hw2) (by simpa using hw3)
    (by simpa using hw4)

/-- Rule 4 (`d5_odd.tex:713-716`): if $w_1 \ne 0$, $w_2 = 0$, $w_3 \ne 0$, and $w_4 = 0$, then
$p(Z(w)) = 3$. -/
theorem selectorP_zeroSet_eq_three_of_w1_w3_ne_zero_w2_w4_eq_zero {m : ℕ} {w : RootFlat m}
    (hw1 : w.1 1 ≠ 0) (hw2 : w.1 2 = 0) (hw3 : w.1 3 ≠ 0) (hw4 : w.1 4 = 0) :
    selectorP (zeroSet w) = 3 := by
  have h : ∀ Z : Finset (ZMod 5), (1 : ZMod 5) ∉ Z → (2 : ZMod 5) ∈ Z → (3 : ZMod 5) ∉ Z →
      (4 : ZMod 5) ∈ Z → selectorP Z = 3 := by decide
  exact h (zeroSet w) (by simpa using hw1) (by simpa using hw2) (by simpa using hw3)
    (by simpa using hw4)

/-- Rule 5 (`d5_odd.tex:693-695, 707`): if $w_1 = 0$, $w_2 = 0$, and $w_3 \ne 0$, then
$p(Z(w)) = 4$. -/
theorem selectorP_zeroSet_eq_four_of_w1_w2_eq_zero_w3_ne_zero {m : ℕ} {w : RootFlat m}
    (hw1 : w.1 1 = 0) (hw2 : w.1 2 = 0) (hw3 : w.1 3 ≠ 0) :
    selectorP (zeroSet w) = 4 := by
  have h : ∀ Z : Finset (ZMod 5), Z.card ≠ 4 → (1 : ZMod 5) ∈ Z → (2 : ZMod 5) ∈ Z →
      (3 : ZMod 5) ∉ Z → selectorP Z = 4 := by decide
  exact h (zeroSet w) (card_zeroSet_ne_four w) (by simpa using hw1) (by simpa using hw2)
    (by simpa using hw3)

/-- Rule 7 (`d5_odd.tex:535-536`): if $w_0 = 0$, $w_2 \ne 0$, $w_3 = 0$, and $w_4 = 0$, then
$p(Z(w)) = 1$. -/
theorem selectorP_zeroSet_eq_one_of_w0_w3_w4_eq_zero_w2_ne_zero {m : ℕ} {w : RootFlat m}
    (hw0 : w.1 0 = 0) (hw2 : w.1 2 ≠ 0) (hw3 : w.1 3 = 0) (hw4 : w.1 4 = 0) :
    selectorP (zeroSet w) = 1 := by
  have h : ∀ Z : Finset (ZMod 5), Z.card ≠ 4 → (0 : ZMod 5) ∈ Z → (2 : ZMod 5) ∉ Z →
      (3 : ZMod 5) ∈ Z → (4 : ZMod 5) ∈ Z → selectorP Z = 1 := by decide
  exact h (zeroSet w) (card_zeroSet_ne_four w) (by simpa using hw0) (by simpa using hw2)
    (by simpa using hw3) (by simpa using hw4)

/-- Rule 8 (`d5_odd.tex:523-526, 543`): if $w_0 \ne 0$, $w_2 \ne 0$, and $w_3 = 0$, then
$p(Z(w)) = 4$. -/
theorem selectorP_zeroSet_eq_four_of_w0_w2_ne_zero_w3_eq_zero {m : ℕ} {w : RootFlat m}
    (hw0 : w.1 0 ≠ 0) (hw2 : w.1 2 ≠ 0) (hw3 : w.1 3 = 0) :
    selectorP (zeroSet w) = 4 := by
  have h : ∀ Z : Finset (ZMod 5), (0 : ZMod 5) ∉ Z → (2 : ZMod 5) ∉ Z → (3 : ZMod 5) ∈ Z →
      selectorP Z = 4 := by decide
  exact h (zeroSet w) (by simpa using hw0) (by simpa using hw2) (by simpa using hw3)

/-- Rule 9 (`d5_odd.tex:684-685`): if $w_0 \ne 0$, $w_2 = 0$, $w_3 = 0$, and $w_4 \ne 0$, then
$p(Z(w)) = 1$. -/
theorem selectorP_zeroSet_eq_one_of_w0_w4_ne_zero_w2_w3_eq_zero {m : ℕ} {w : RootFlat m}
    (hw0 : w.1 0 ≠ 0) (hw2 : w.1 2 = 0) (hw3 : w.1 3 = 0) (hw4 : w.1 4 ≠ 0) :
    selectorP (zeroSet w) = 1 := by
  have h : ∀ Z : Finset (ZMod 5), (0 : ZMod 5) ∉ Z → (2 : ZMod 5) ∈ Z → (3 : ZMod 5) ∈ Z →
      (4 : ZMod 5) ∉ Z → selectorP Z = 1 := by decide
  exact h (zeroSet w) (by simpa using hw0) (by simpa using hw2) (by simpa using hw3)
    (by simpa using hw4)

/-- Rule 10 (`d5_odd.tex:743-745`): if $w_0 \ne 0$, $w_1 \ne 0$, $w_2 = 0$, $w_3 = 0$, and
$w_4 = 0$, then $p(Z(w)) = 3$. -/
theorem selectorP_zeroSet_eq_three_of_w0_w1_ne_zero_w2_w3_w4_eq_zero {m : ℕ} {w : RootFlat m}
    (hw0 : w.1 0 ≠ 0) (hw1 : w.1 1 ≠ 0) (hw2 : w.1 2 = 0) (hw3 : w.1 3 = 0) (hw4 : w.1 4 = 0) :
    selectorP (zeroSet w) = 3 := by
  have h : ∀ Z : Finset (ZMod 5), (0 : ZMod 5) ∉ Z → (1 : ZMod 5) ∉ Z → (2 : ZMod 5) ∈ Z →
      (3 : ZMod 5) ∈ Z → (4 : ZMod 5) ∈ Z → selectorP Z = 3 := by decide
  exact h (zeroSet w) (by simpa using hw0) (by simpa using hw1) (by simpa using hw2)
    (by simpa using hw3) (by simpa using hw4)

/-- Rule 11 (`d5_odd.tex:694-695`): at the all-zero state $w = 0 \in A_m$, $p(Z(0)) = 0$. -/
@[simp]
theorem selectorP_zeroSet_zero (m : ℕ) :
    selectorP (zeroSet (0 : RootFlat m)) = 0 := by
  have hZ : zeroSet (0 : RootFlat m) = Finset.univ := by
    ext i
    simp
  rw [hZ]
  decide

end Papers.arxiv_2604_27140
