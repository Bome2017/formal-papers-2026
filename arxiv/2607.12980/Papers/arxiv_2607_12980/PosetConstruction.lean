module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: József Balogh, Ramon I. Garcia, Marcelo
   Sales, "Even smaller universal posets", arXiv:2607.12980, https://arxiv.org/abs/2607.12980v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.RelClasses

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compressed Boolean-Lattice Universal Poset Construction

This module formalizes the foundational definitions of Section 1 and the transitivity-preserving
compressed Boolean-lattice labeling scheme of Section 2 of *Even smaller universal posets*
(`arXiv:2607.12980` by József Balogh, Ramon I. Garcia, and Marcelo Sales).

## Main declarations

* `Papers.arxiv_2607_12980.IsUniversalForFamily`,
  `Papers.arxiv_2607_12980.IsUniversalForCard`,
  `Papers.arxiv_2607_12980.minUniversalPosetCard`: universality of a poset `Q`, universality
  for all `n`-element posets (`Nonempty (P ↪o Q)`), and minimum universal poset size $f(n)$.
* `Papers.arxiv_2607_12980.comparabilityGraph`,
  `Papers.arxiv_2607_12980.IsLayeredPoset`: comparability graph $G_P$ and $k$-layered poset
  predicate from Section 1.
* `Papers.arxiv_2607_12980.exists_universal_card_le_two_pow`,
  `Papers.arxiv_2607_12980.minUniversalPosetCard_le_two_pow`: elementary $2^n$ upper bound on
  $f(n)$ via closed downsets in the Boolean lattice `(Finset (Fin n), ⊆)`.
* `Papers.arxiv_2607_12980.closedUpset`, `Papers.arxiv_2607_12980.closedDownset`,
  `Papers.arxiv_2607_12980.compressedUpset`, `Papers.arxiv_2607_12980.compressedDownset`:
  closed and compressed upsets/downsets relative to an auxiliary set `S ⊆ Fin n`.
* `Papers.arxiv_2607_12980.PosetLabel`, `Papers.arxiv_2607_12980.posetLabelOf`,
  `Papers.arxiv_2607_12980.labelLe`, `Papers.arxiv_2607_12980.UniversalGroundSet`:
  compressed labels $L_P(x) = (x, \varphi(P), U_x^P, D_x^P)$, ground set $Q(\mathcal{P}, \varphi)$,
  and relation $\le_Q$.
* `Papers.arxiv_2607_12980.instPartialOrderUniversalGroundSet`: proof that $\le_Q$ is a partial
  order on $Q(\mathcal{P}, \varphi)$.
* `Papers.arxiv_2607_12980.posetToUniversalEmb`,
  `Papers.arxiv_2607_12980.posetToUniversalEmb_of_equiv`: order embedding $P \hookrightarrow_o Q$
  for every $P \in \mathcal{P}$.
* `Papers.arxiv_2607_12980.card_universalGroundSet_eq_sum`,
  `Papers.arxiv_2607_12980.card_universalGroundSet_le`: exact decomposition and upper bound on
  $|Q(\mathcal{P}, \varphi)|$ in terms of auxiliary sets $\mathcal{S}$ and local profiles
  $\mathcal{T}_{S,x}$.

## Source correspondence

Labels refer to `EvenSmallerUniversalPosets.tex`
(`arXiv:2607.12980`):
* Section 1 (lines 109–148): `IsUniversalForFamily`, `IsUniversalForCard`, `minUniversalPosetCard`,
  `comparabilityGraph`, `IsLayeredPoset`, `exists_universal_card_le_two_pow`,
  `minUniversalPosetCard_le_two_pow`.
* `\label{defi: UxDx}`, `\label{eq:unique_intersection}`:
  `closedUpset`, `closedDownset`, `compressedUpset`, `compressedDownset`, `PosetLabel`,
  `posetLabelOf`, `labelLe`.
* `\label{prop: Universal Q}`: `instPartialOrderUniversalGroundSet`.
* `\label{prop:Embedding}`: `posetToUniversalEmb`, `posetToUniversalEmb_of_equiv`.
* `\label{prop:construction_size}`: `auxiliarySetFinset`, `localProfileFinset`,
  `card_universalGroundSet_eq_sum`, `card_universalGroundSet_le` (Proposition 2.3).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2607_12980

/-! ### Section 1: Universality, Comparability Graphs, and Layered Posets -/

section Universality

/-- A poset `Q` is **universal** for a family `P : ι → Type*` of posets if every `P i` admits an
order embedding `P i ↪o Q` into `Q`. -/
def IsUniversalForFamily {ι : Type*} (P : ι → Type*) [∀ i, PartialOrder (P i)]
    (Q : Type*) [PartialOrder Q] : Prop :=
  ∀ i : ι, Nonempty (P i ↪o Q)

@[simp, grind =]
lemma isUniversalForFamily_iff {ι : Type*} (P : ι → Type*) [∀ i, PartialOrder (P i)]
    (Q : Type*) [PartialOrder Q] :
    IsUniversalForFamily P Q ↔ ∀ i : ι, Nonempty (P i ↪o Q) :=
  Iff.rfl

/-- Construct an `OrderEmbedding` from an injective map preserving and reflecting `≤`. -/
def orderEmbeddingOfInjective {P Q : Type*} [Preorder P] [Preorder Q]
    (f : P → Q) (hf : Function.Injective f) (hrel : ∀ x y : P, x ≤ y ↔ f x ≤ f y) :
    P ↪o Q where
  toEmbedding := ⟨f, hf⟩
  map_rel_iff' {a b} := (hrel a b).symm

/-- A poset `Q` is **universal** for all `n`-element posets (in universe `u`) if every finite
poset `(P : Type u)` with `Fintype.card P = n` admits an order embedding `P ↪o Q`. -/
def IsUniversalForCard.{u} (n : ℕ) (Q : Type*) [PartialOrder Q] : Prop :=
  ∀ (P : Type u) [PartialOrder P] [Fintype P], Fintype.card P = n → Nonempty (P ↪o Q)

lemma isUniversalForCard_iff.{u} (n : ℕ) (Q : Type*) [PartialOrder Q] :
    IsUniversalForCard.{u} n Q ↔
      ∀ (P : Type u) [PartialOrder P] [Fintype P], Fintype.card P = n → Nonempty (P ↪o Q) :=
  Iff.rfl

/-- Transfer universality across an order embedding `Q ↪o Q'`. -/
theorem IsUniversalForCard.trans_emb.{u} {n : ℕ} {Q Q' : Type*} [PartialOrder Q] [PartialOrder Q']
    (hQ : IsUniversalForCard.{u} n Q) (e : Q ↪o Q') :
    IsUniversalForCard.{u} n Q' := by
  intro P _ _ hcard
  obtain ⟨f⟩ := hQ P hcard
  exact ⟨f.trans e⟩

/-- Lower universality from universe `u` down to `Type 0` via `ULift.{u} P ≃o P`. -/
theorem IsUniversalForCard.to_zero.{u} {n : ℕ} {Q : Type*} [PartialOrder Q]
    (hQ : IsUniversalForCard.{u} n Q) : IsUniversalForCard.{0} n Q := by
  intro P _ _ hcard
  obtain ⟨f⟩ := hQ (ULift.{u} P) (by rw [Fintype.card_ulift, hcard])
  exact ⟨(ULift.orderIso : ULift.{u} P ≃o P).symm.toOrderEmbedding.trans f⟩

/-- If `Q` embeds every partial order structure on `Fin n`, then `Q` is universal for all
`n`-element posets in any universe `u`. -/
theorem isUniversalForCard_of_forall_fin.{u} {n : ℕ} {Q : Type*} [PartialOrder Q]
    (h : ∀ inst : PartialOrder (Fin n),
      Nonempty (@OrderEmbedding (Fin n) Q inst.toLE _)) :
    IsUniversalForCard.{u} n Q := by
  intro P instP instFin hcard
  let e : P ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let instFinOrd : PartialOrder (Fin n) := PartialOrder.lift e.symm e.symm.injective
  obtain ⟨f⟩ := h instFinOrd
  refine ⟨⟨⟨fun p ↦ f (e p), fun p q hpq ↦ e.injective (f.injective hpq)⟩, ?_⟩⟩
  intro p q
  refine (f.map_rel_iff' (a := e p) (b := e q)).trans ?_
  change instP.le (e.symm (e p)) (e.symm (e q)) ↔ instP.le p q
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-- Elementary Boolean-lattice upper bound: the power set lattice `(Finset (Fin n), ⊆)` has
cardinality `2 ^ n` and is universal for all `n`-element posets. -/
theorem exists_universal_card_le_two_pow.{u} (n : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      IsUniversalForCard.{u} n Q ∧ Fintype.card Q = 2 ^ n := by
  classical
  refine ⟨Finset (Fin n), inferInstance, inferInstance, ?_, ?_⟩
  · refine isUniversalForCard_of_forall_fin fun inst ↦ ?_
    let down : Fin n → Finset (Fin n) := fun x ↦ Finset.univ.filter fun y ↦ inst.le y x
    refine ⟨⟨⟨down, ?_⟩, ?_⟩⟩
    · intro x y hxy
      have hx : x ∈ down y := by
        rw [← hxy]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ x, inst.le_refl x⟩
      have hy : y ∈ down x := by
        rw [hxy]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ y, inst.le_refl y⟩
      exact inst.le_antisymm x y (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
    · intro x y
      change down x ⊆ down y ↔ inst.le x y
      refine ⟨fun hsub ↦ ?_, fun hxy z hz ↦ ?_⟩
      · have hx : x ∈ down x := Finset.mem_filter.2 ⟨Finset.mem_univ x, inst.le_refl x⟩
        exact (Finset.mem_filter.1 (hsub hx)).2
      · exact Finset.mem_filter.2
          ⟨Finset.mem_univ z, inst.le_trans z x y (Finset.mem_filter.1 hz).2 hxy⟩
  · simp

/-- Minimum cardinality $f(n) = \min \{|Q| : Q \text{ is universal for } \mathcal{P}_n\}$ of a
universal poset for all `n`-element posets (Section 1). -/
noncomputable def minUniversalPosetCard (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
    IsUniversalForCard.{0} n Q ∧ Fintype.card Q = k}

lemma minUniversalPosetCard_def (n : ℕ) : minUniversalPosetCard n =
    sInf {k : ℕ | ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      IsUniversalForCard.{0} n Q ∧ Fintype.card Q = k} := rfl

/-- Every finite universal poset for `n`-element posets bounds `minUniversalPosetCard n` above. -/
theorem minUniversalPosetCard_le_of_universal.{u, v} {n : ℕ} {Q : Type v} [PartialOrder Q]
    [Fintype Q] (hQ : IsUniversalForCard.{u} n Q) : minUniversalPosetCard n ≤ Fintype.card Q := by
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let instFin : PartialOrder (Fin (Fintype.card Q)) := PartialOrder.lift e.symm e.symm.injective
  have hEmb : @OrderEmbedding Q (Fin (Fintype.card Q)) _ instFin.toLE :=
    { toEmbedding := e.toEmbedding
      map_rel_iff' := fun {a b} ↦ by
        change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b
        simp }
  exact Nat.sInf_le ⟨Fin (Fintype.card Q), instFin, inferInstance,
    (@IsUniversalForCard.trans_emb.{u} n Q (Fin (Fintype.card Q)) _ instFin hQ hEmb).to_zero,
    Fintype.card_fin _⟩

/-- Existence of a finite universal poset attaining `minUniversalPosetCard n`. -/
theorem exists_minUniversalPosetCard (n : ℕ) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      IsUniversalForCard.{0} n Q ∧ Fintype.card Q = minUniversalPosetCard n := by
  obtain ⟨Q, hPO, hFin, hQ, hcard⟩ := exists_universal_card_le_two_pow.{0} n
  exact Nat.sInf_mem (s := {k : ℕ | ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
    IsUniversalForCard.{0} n Q ∧ Fintype.card Q = k}) ⟨2 ^ n, Q, hPO, hFin, hQ, hcard⟩

/-- Elementary Boolean-lattice upper bound: $f(n) \le 2^n$. -/
theorem minUniversalPosetCard_le_two_pow (n : ℕ) : minUniversalPosetCard n ≤ 2 ^ n := by
  obtain ⟨Q, _, _, hQ, hcard⟩ := exists_universal_card_le_two_pow.{0} n
  exact hcard ▸ minUniversalPosetCard_le_of_universal hQ

/-- The **comparability graph** $G_P$ of a poset `P`: two distinct elements are adjacent if and
only if they are comparable in `P`. -/
def comparabilityGraph (P : Type*) [PartialOrder P] : SimpleGraph P where
  Adj x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma comparabilityGraph_adj {P : Type*} [PartialOrder P] (x y : P) :
    (comparabilityGraph P).Adj x y ↔ x ≠ y ∧ (x ≤ y ∨ y ≤ x) :=
  Iff.rfl

/-- A poset `Q` is **$k$-layered** if its ground set admits a layer map `layer : Q → Fin k` such
that whenever `layer u < layer v`, we do not have `v ≤ u`. -/
def IsLayeredPoset (k : ℕ) (Q : Type*) [PartialOrder Q] : Prop :=
  ∃ layer : Q → Fin k, ∀ u v : Q, layer u < layer v → ¬ (v ≤ u)

@[simp, grind =]
lemma isLayeredPoset_iff (k : ℕ) (Q : Type*) [PartialOrder Q] :
    IsLayeredPoset k Q ↔ ∃ layer : Q → Fin k, ∀ u v : Q, layer u < layer v → ¬ (v ≤ u) :=
  Iff.rfl

end Universality

/-! ### Section 2: Compressed Upset/Downset Labeling Scheme -/

section CompressedConstruction

/-- The closed upset $\overline{U}_x^P = \{y \in \mathrm{Fin}\,n \mid x \le_P y\}$ of `x` in
`(Fin n, inst)`. -/
noncomputable def closedUpset {n : ℕ} (inst : PartialOrder (Fin n)) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun y ↦ inst.le x y

/-- The closed downset $\overline{D}_x^P = \{y \in \mathrm{Fin}\,n \mid y \le_P x\}$ of `x` in
`(Fin n, inst)`. -/
noncomputable def closedDownset {n : ℕ} (inst : PartialOrder (Fin n)) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun y ↦ inst.le y x

@[simp, grind =]
lemma mem_closedUpset {n : ℕ} (inst : PartialOrder (Fin n)) (x y : Fin n) :
    y ∈ closedUpset inst x ↔ inst.le x y := by
  classical
  simp [closedUpset]

@[simp, grind =]
lemma mem_closedDownset {n : ℕ} (inst : PartialOrder (Fin n)) (x y : Fin n) :
    y ∈ closedDownset inst x ↔ inst.le y x := by
  classical
  simp [closedDownset]

lemma self_mem_closedUpset {n : ℕ} (inst : PartialOrder (Fin n)) (x : Fin n) :
    x ∈ closedUpset inst x :=
  (mem_closedUpset inst x x).2 (inst.le_refl x)

lemma self_mem_closedDownset {n : ℕ} (inst : PartialOrder (Fin n)) (x : Fin n) :
    x ∈ closedDownset inst x :=
  (mem_closedDownset inst x x).2 (inst.le_refl x)

/-- The **compressed upset** $U_x^P$ relative to $S = \varphi(P)$: equals $\overline{U}_x^P$ if
$x \notin S$, and $\overline{U}_x^P \cap S$ if $x \in S$. -/
noncomputable def compressedUpset {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : Finset (Fin n) :=
  if x ∈ S then closedUpset inst x ∩ S else closedUpset inst x

/-- The **compressed downset** $D_x^P$ relative to $S = \varphi(P)$: equals $\overline{D}_x^P$ if
$x \notin S$, and $\overline{D}_x^P \cap S$ if $x \in S$. -/
noncomputable def compressedDownset {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : Finset (Fin n) :=
  if x ∈ S then closedDownset inst x ∩ S else closedDownset inst x

lemma compressedUpset_of_mem {n : ℕ} (inst : PartialOrder (Fin n)) {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ S) :
    compressedUpset inst S x = closedUpset inst x ∩ S :=
  ite_eq_left hx

lemma compressedUpset_of_notMem {n : ℕ} (inst : PartialOrder (Fin n)) {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∉ S) :
    compressedUpset inst S x = closedUpset inst x :=
  ite_eq_right hx

lemma compressedDownset_of_mem {n : ℕ} (inst : PartialOrder (Fin n)) {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∈ S) :
    compressedDownset inst S x = closedDownset inst x ∩ S :=
  ite_eq_left hx

lemma compressedDownset_of_notMem {n : ℕ} (inst : PartialOrder (Fin n)) {S : Finset (Fin n)}
    {x : Fin n} (hx : x ∉ S) :
    compressedDownset inst S x = closedDownset inst x :=
  ite_eq_right hx

lemma self_mem_compressedUpset {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) :
    x ∈ compressedUpset inst S x := by
  unfold compressedUpset
  split_ifs with hx
  · exact Finset.mem_inter.2 ⟨self_mem_closedUpset inst x, hx⟩
  · exact self_mem_closedUpset inst x

lemma self_mem_compressedDownset {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) :
    x ∈ compressedDownset inst S x := by
  unfold compressedDownset
  split_ifs with hx
  · exact Finset.mem_inter.2 ⟨self_mem_closedDownset inst x, hx⟩
  · exact self_mem_closedDownset inst x

lemma compressedUpset_subset_closedUpset {n : ℕ} (inst : PartialOrder (Fin n))
    (S : Finset (Fin n)) (x : Fin n) :
    compressedUpset inst S x ⊆ closedUpset inst x := by
  unfold compressedUpset
  split_ifs
  · exact Finset.inter_subset_left
  · exact Finset.Subset.rfl

lemma compressedDownset_subset_closedDownset {n : ℕ} (inst : PartialOrder (Fin n))
    (S : Finset (Fin n)) (x : Fin n) :
    compressedDownset inst S x ⊆ closedDownset inst x := by
  unfold compressedDownset
  split_ifs
  · exact Finset.inter_subset_left
  · exact Finset.Subset.rfl

@[simp]
lemma compressedUpset_inter_self {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) :
    compressedUpset inst S x ∩ S = closedUpset inst x ∩ S := by
  unfold compressedUpset
  split_ifs
  · rw [Finset.inter_assoc, Finset.inter_self]
  · rfl

@[simp]
lemma compressedDownset_inter_self {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) :
    compressedDownset inst S x ∩ S = closedDownset inst x ∩ S := by
  unfold compressedDownset
  split_ifs
  · rw [Finset.inter_assoc, Finset.inter_self]
  · rfl

/-- Unique intersection property: $U_x^P \cap D_x^P = \{x\}$. -/
theorem compressedUpset_inter_compressedDownset {n : ℕ} (inst : PartialOrder (Fin n))
    (S : Finset (Fin n)) (x : Fin n) :
    compressedUpset inst S x ∩ compressedDownset inst S x = {x} := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_singleton]
  refine ⟨fun ⟨hyU, hyD⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hxy : inst.le x y :=
      (mem_closedUpset inst x y).1 (compressedUpset_subset_closedUpset inst S x hyU)
    have hyx : inst.le y x :=
      (mem_closedDownset inst x y).1 (compressedDownset_subset_closedDownset inst S x hyD)
    exact inst.le_antisymm y x hyx hxy
  · rw [h]
    exact ⟨self_mem_compressedUpset inst S x, self_mem_compressedDownset inst S x⟩

/-- A label tuple $\ell = (i, S, U, D)$ in the compressed Boolean-lattice construction. -/
@[ext]
structure PosetLabel (n : ℕ) where
  /-- Vertex index $i \in \mathrm{Fin}\,n$. -/
  i : Fin n
  /-- Auxiliary subset $S = \varphi(P) \subseteq \mathrm{Fin}\,n$. -/
  S : Finset (Fin n)
  /-- Compressed upset $U_i^P \subseteq \mathrm{Fin}\,n$. -/
  U : Finset (Fin n)
  /-- Compressed downset $D_i^P \subseteq \mathrm{Fin}\,n$. -/
  D : Finset (Fin n)
  deriving DecidableEq

/-- Finiteness of `PosetLabel n` via equivalence with a nested product. -/
instance instFintypePosetLabel (n : ℕ) : Fintype (PosetLabel n) :=
  Fintype.ofEquiv (Fin n × Finset (Fin n) × Finset (Fin n) × Finset (Fin n))
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun ℓ ↦ ⟨ℓ.i, ℓ.S, ℓ.U, ℓ.D⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

/-- The label $L_P(x) = (x, \varphi(P), U_x^P, D_x^P)$ of element `x` in poset `(Fin n, inst)`
with auxiliary set `S = φ(P)`. -/
noncomputable def posetLabelOf {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : PosetLabel n where
  i := x
  S := S
  U := compressedUpset inst S x
  D := compressedDownset inst S x

@[simp] lemma posetLabelOf_i {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : (posetLabelOf inst S x).i = x := rfl

@[simp] lemma posetLabelOf_S {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : (posetLabelOf inst S x).S = S := rfl

@[simp] lemma posetLabelOf_U {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : (posetLabelOf inst S x).U = compressedUpset inst S x := rfl

@[simp] lemma posetLabelOf_D {n : ℕ} (inst : PartialOrder (Fin n)) (S : Finset (Fin n))
    (x : Fin n) : (posetLabelOf inst S x).D = compressedDownset inst S x := rfl

/-- Validity invariant satisfied by every label $L_P(x)$: $U \cap D = \{i\}$, and when $i \in S$
both $U \subseteq S$ and $D \subseteq S$. -/
def IsValidPosetLabel {n : ℕ} (ℓ : PosetLabel n) : Prop :=
  ℓ.U ∩ ℓ.D = {ℓ.i} ∧ (ℓ.i ∈ ℓ.S → ℓ.U ⊆ ℓ.S ∧ ℓ.D ⊆ ℓ.S)

lemma isValidPosetLabel_posetLabelOf {n : ℕ} (inst : PartialOrder (Fin n))
    (S : Finset (Fin n)) (x : Fin n) :
    IsValidPosetLabel (posetLabelOf inst S x) := by
  refine ⟨compressedUpset_inter_compressedDownset inst S x, fun hx ↦ ?_⟩
  dsimp only [posetLabelOf] at hx ⊢
  rw [compressedUpset_of_mem inst hx, compressedDownset_of_mem inst hx]
  exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩

/-- The order relation $\ell \le_Q \ell'$ defined by conditions `(Q1)`, `(Q2)`, and `(Q3)`
in Section 2. -/
def labelLe {n : ℕ} (ℓ ℓ' : PosetLabel n) : Prop :=
  ℓ = ℓ' ∨
    (ℓ.S = ℓ'.S ∧
      ℓ'.U ∩ ℓ'.S ⊆ ℓ.U ∩ ℓ.S ∧
      ℓ.D ∩ ℓ.S ⊆ ℓ'.D ∩ ℓ'.S ∧
      (ℓ.i ∉ ℓ.S → ℓ'.i ∉ ℓ'.S →
        (ℓ'.U ⊆ ℓ.U ∧ ℓ.D ⊆ ℓ'.D) ∨ (ℓ.U ∩ ℓ.S ∩ (ℓ'.D ∩ ℓ'.S)).Nonempty))

lemma labelLe_refl {n : ℕ} (ℓ : PosetLabel n) : labelLe ℓ ℓ :=
  Or.inl rfl

/-- Antisymmetry of `labelLe` on valid labels (Proposition 2.1). -/
theorem labelLe_antisymm {n : ℕ} {ℓ ℓ' : PosetLabel n}
    (hℓ : IsValidPosetLabel ℓ) (hℓ' : IsValidPosetLabel ℓ')
    (h12 : labelLe ℓ ℓ') (h21 : labelLe ℓ' ℓ) :
    ℓ = ℓ' := by
  rcases h12 with rfl | ⟨hS, hU12, hD12, hspec12⟩
  · rfl
  rcases h21 with rfl | ⟨_, hU21, hD21, hspec21⟩
  · rfl
  rw [← hS] at hU12 hD12 hU21 hD21
  have hUtrace : ℓ.U ∩ ℓ.S = ℓ'.U ∩ ℓ.S := Finset.Subset.antisymm hU21 hU12
  have hDtrace : ℓ.D ∩ ℓ.S = ℓ'.D ∩ ℓ.S := Finset.Subset.antisymm hD12 hD21
  have hUDtrace : ℓ.U ∩ ℓ.D ∩ ℓ.S = ℓ'.U ∩ ℓ'.D ∩ ℓ.S := by
    calc ℓ.U ∩ ℓ.D ∩ ℓ.S
        = (ℓ.U ∩ ℓ.S) ∩ (ℓ.D ∩ ℓ.S) := by ext z; simp
      _ = (ℓ'.U ∩ ℓ.S) ∩ (ℓ'.D ∩ ℓ.S) := by rw [hUtrace, hDtrace]
      _ = ℓ'.U ∩ ℓ'.D ∩ ℓ.S := by ext z; simp
  by_cases hi : ℓ.i ∈ ℓ.S
  · have hi_mem : ℓ.i ∈ ℓ.U ∩ ℓ.D ∩ ℓ.S := by
      rw [hℓ.1]
      exact Finset.mem_inter.2 ⟨Finset.mem_singleton_self ℓ.i, hi⟩
    rw [hUDtrace, hℓ'.1] at hi_mem
    have hij : ℓ.i = ℓ'.i := Finset.mem_singleton.1 (Finset.mem_inter.1 hi_mem).1
    have hi' : ℓ'.i ∈ ℓ'.S := by rw [← hij, ← hS]; exact hi
    obtain ⟨hUsub, hDsub⟩ := hℓ.2 hi
    obtain ⟨hU'sub, hD'sub⟩ := hℓ'.2 hi'
    rw [← hS] at hU'sub hD'sub
    have hUeq : ℓ.U = ℓ'.U := by
      rw [← Finset.inter_eq_left.2 hUsub, hUtrace, Finset.inter_eq_left.2 hU'sub]
    have hDeq : ℓ.D = ℓ'.D := by
      rw [← Finset.inter_eq_left.2 hDsub, hDtrace, Finset.inter_eq_left.2 hD'sub]
    exact PosetLabel.ext hij hS hUeq hDeq
  · by_cases hj : ℓ'.i ∈ ℓ'.S
    · have hj_S : ℓ'.i ∈ ℓ.S := hS ▸ hj
      have hj_mem : ℓ'.i ∈ ℓ'.U ∩ ℓ'.D ∩ ℓ.S := by
        rw [hℓ'.1]
        exact Finset.mem_inter.2 ⟨Finset.mem_singleton_self ℓ'.i, hj_S⟩
      rw [← hUDtrace, hℓ.1] at hj_mem
      have hij : ℓ'.i = ℓ.i := Finset.mem_singleton.1 (Finset.mem_inter.1 hj_mem).1
      exact absurd (hij ▸ hj_S) hi
    · have hnotmed12 : ¬ (ℓ.U ∩ ℓ.S ∩ (ℓ'.D ∩ ℓ'.S)).Nonempty := by
        rintro ⟨s, hs⟩
        rw [← hS, ← hDtrace] at hs
        have hsUD : s ∈ ℓ.U ∩ ℓ.D := by
          simp only [Finset.mem_inter] at hs ⊢
          exact ⟨hs.1.1, hs.2.1⟩
        rw [hℓ.1, Finset.mem_singleton] at hsUD
        subst hsUD
        simp only [Finset.mem_inter] at hs
        exact hi hs.1.2
      have hnotmed21 : ¬ (ℓ'.U ∩ ℓ'.S ∩ (ℓ.D ∩ ℓ.S)).Nonempty := by
        rintro ⟨s, hs⟩
        rw [← hS, ← hUtrace] at hs
        have hsUD : s ∈ ℓ.U ∩ ℓ.D := by
          simp only [Finset.mem_inter] at hs ⊢
          exact ⟨hs.1.1, hs.2.1⟩
        rw [hℓ.1, Finset.mem_singleton] at hsUD
        subst hsUD
        simp only [Finset.mem_inter] at hs
        exact hi hs.2.2
      obtain ⟨hU'U, hDD'⟩ := (hspec12 hi hj).resolve_right hnotmed12
      obtain ⟨hUU', hD'D⟩ := (hspec21 hj hi).resolve_right hnotmed21
      have hUeq : ℓ.U = ℓ'.U := Finset.Subset.antisymm hUU' hU'U
      have hDeq : ℓ.D = ℓ'.D := Finset.Subset.antisymm hDD' hD'D
      have hsing : ({ℓ.i} : Finset (Fin n)) = {ℓ'.i} := by
        rw [← hℓ.1, ← hℓ'.1, hUeq, hDeq]
      exact PosetLabel.ext (Finset.singleton_injective hsing) hS hUeq hDeq

/-- Transitivity of `labelLe` when the middle label satisfies `IsValidPosetLabel`
(Proposition 2.1). -/
theorem labelLe_trans {n : ℕ} {ℓ₁ ℓ₂ ℓ₃ : PosetLabel n} (hℓ₂ : IsValidPosetLabel ℓ₂)
    (h12 : labelLe ℓ₁ ℓ₂) (h23 : labelLe ℓ₂ ℓ₃) :
    labelLe ℓ₁ ℓ₃ := by
  rcases h12 with rfl | ⟨hS12, hU12, hD12, hspec12⟩
  · exact h23
  rcases h23 with rfl | ⟨hS23, hU23, hD23, hspec23⟩
  · exact Or.inr ⟨hS12, hU12, hD12, hspec12⟩
  have hS13 : ℓ₁.S = ℓ₃.S := hS12.trans hS23
  have hU13 : ℓ₃.U ∩ ℓ₃.S ⊆ ℓ₁.U ∩ ℓ₁.S := hU23.trans hU12
  have hD13 : ℓ₁.D ∩ ℓ₁.S ⊆ ℓ₃.D ∩ ℓ₃.S := hD12.trans hD23
  refine Or.inr ⟨hS13, hU13, hD13, fun hi1 hi3 ↦ ?_⟩
  by_cases hi2 : ℓ₂.i ∈ ℓ₂.S
  · right
    have hi2_UD : ℓ₂.i ∈ ℓ₂.U ∩ ℓ₂.D := by
      rw [hℓ₂.1]
      exact Finset.mem_singleton_self ℓ₂.i
    have hU2 : ℓ₂.i ∈ ℓ₁.U ∩ ℓ₁.S :=
      hU12 (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hi2_UD).1, hi2⟩)
    have hD2 : ℓ₂.i ∈ ℓ₃.D ∩ ℓ₃.S :=
      hD23 (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hi2_UD).2, hi2⟩)
    exact ⟨ℓ₂.i, Finset.mem_inter.2 ⟨hU2, hD2⟩⟩
  · have hi2_1 : ℓ₂.i ∉ ℓ₂.S := hi2
    rcases hspec12 hi1 hi2_1 with ⟨hU12', hD12'⟩ | ⟨s, hs⟩
    · rcases hspec23 hi2_1 hi3 with ⟨hU23', hD23'⟩ | ⟨s, hs⟩
      · exact Or.inl ⟨hU23'.trans hU12', hD12'.trans hD23'⟩
      · right
        have hs' := Finset.mem_inter.1 hs
        exact ⟨s, Finset.mem_inter.2 ⟨hU12 hs'.1, hs'.2⟩⟩
    · right
      have hs' := Finset.mem_inter.1 hs
      exact ⟨s, Finset.mem_inter.2 ⟨hs'.1, hD23 hs'.2⟩⟩

/-- Ground set $Q(\mathcal{F}, \varphi) = \{L_P(x) \mid P \in \mathcal{F},\ x \in \mathrm{Fin}\,n\}$
of the compressed Boolean-lattice universal poset construction. -/
def UniversalGroundSet {n : ℕ} (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n)) : Type :=
  {ℓ : PosetLabel n // ∃ inst ∈ ℱ, ∃ x : Fin n, posetLabelOf inst (φ inst) x = ℓ}

noncomputable instance instFintypeUniversalGroundSet {n : ℕ} (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n)) :
    Fintype (UniversalGroundSet ℱ φ) := by
  classical
  exact Subtype.fintype _

lemma universalGroundSet_isValid {n : ℕ} {ℱ : Set (PartialOrder (Fin n))}
    {φ : PartialOrder (Fin n) → Finset (Fin n)} (q : UniversalGroundSet ℱ φ) :
    IsValidPosetLabel q.1 := by
  rcases q.2 with ⟨inst, _, x, hx⟩
  rw [← hx]
  exact isValidPosetLabel_posetLabelOf inst (φ inst) x

/-- **Proposition 2.1**: The relation $\le_Q$ defines a partial
order on $Q(\mathcal{F}, \varphi)$. -/
instance instPartialOrderUniversalGroundSet {n : ℕ} (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n)) :
    PartialOrder (UniversalGroundSet ℱ φ) where
  le q q' := labelLe q.1 q'.1
  le_refl q := labelLe_refl q.1
  le_trans q₁ q₂ q₃ h12 h23 := labelLe_trans (universalGroundSet_isValid q₂) h12 h23
  le_antisymm q₁ q₂ h12 h21 :=
    Subtype.ext (labelLe_antisymm (universalGroundSet_isValid q₁)
      (universalGroundSet_isValid q₂) h12 h21)

@[simp] lemma mem_universalGroundSet {n : ℕ} {ℱ : Set (PartialOrder (Fin n))}
    {φ : PartialOrder (Fin n) → Finset (Fin n)} {ℓ : PosetLabel n} :
    (∃ q : UniversalGroundSet ℱ φ, q.1 = ℓ) ↔
      ∃ inst ∈ ℱ, ∃ x : Fin n, posetLabelOf inst (φ inst) x = ℓ :=
  ⟨fun ⟨q, hq⟩ ↦ hq ▸ q.2, fun h ↦ ⟨⟨ℓ, h⟩, rfl⟩⟩

@[simp] lemma universalGroundSet_le_iff {n : ℕ} {ℱ : Set (PartialOrder (Fin n))}
    {φ : PartialOrder (Fin n) → Finset (Fin n)} (q₁ q₂ : UniversalGroundSet ℱ φ) :
    q₁ ≤ q₂ ↔ labelLe q₁.1 q₂.1 := Iff.rfl

/-- **Proposition 2.2**: For every $P \in \mathcal{F}$, the map
$x \mapsto L_P(x)$ is an order embedding of $P$ into $Q(\mathcal{F}, \varphi)$. -/
noncomputable def posetToUniversalEmb {n : ℕ} (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n))
    {inst : PartialOrder (Fin n)} (hinst : inst ∈ ℱ) :
    @OrderEmbedding (Fin n) (UniversalGroundSet ℱ φ) inst.toLE _ where
  toFun x := ⟨posetLabelOf inst (φ inst) x, inst, hinst, x, rfl⟩
  inj' x y hxy := by
    have hi : (posetLabelOf inst (φ inst) x).i = (posetLabelOf inst (φ inst) y).i :=
      congrArg PosetLabel.i (congrArg Subtype.val hxy)
    exact hi
  map_rel_iff' {x y} := by
    change labelLe (posetLabelOf inst (φ inst) x) (posetLabelOf inst (φ inst) y) ↔ inst.le x y
    set S := φ inst
    refine ⟨fun hle ↦ ?_, fun hxy ↦ ?_⟩
    · rcases hle with heq | ⟨_, hUtrace, hDtrace, hspec⟩
      · have hxy : x = y := congrArg PosetLabel.i heq
        rw [hxy]
      · by_cases hx : x ∈ S
        · have hxmem : x ∈ compressedDownset inst S x ∩ S :=
            Finset.mem_inter.2 ⟨self_mem_compressedDownset inst S x, hx⟩
          have hxD : x ∈ compressedDownset inst S y ∩ S := hDtrace hxmem
          have hxD' : x ∈ closedDownset inst y :=
            compressedDownset_subset_closedDownset inst S y (Finset.mem_inter.1 hxD).1
          exact (mem_closedDownset inst y x).1 hxD'
        · by_cases hy : y ∈ S
          · have hymem : y ∈ compressedUpset inst S y ∩ S :=
              Finset.mem_inter.2 ⟨self_mem_compressedUpset inst S y, hy⟩
            have hyU : y ∈ compressedUpset inst S x ∩ S := hUtrace hymem
            have hyU' : y ∈ closedUpset inst x :=
              compressedUpset_subset_closedUpset inst S x (Finset.mem_inter.1 hyU).1
            exact (mem_closedUpset inst x y).1 hyU'
          · rcases hspec hx hy with ⟨hUsub, _⟩ | ⟨s, hs⟩
            · have hyU : y ∈ closedUpset inst x := by
                have hy' : y ∈ compressedUpset inst S y := self_mem_compressedUpset inst S y
                rw [← compressedUpset_of_notMem inst hx]
                exact hUsub hy'
              exact (mem_closedUpset inst x y).1 hyU
            · simp only [posetLabelOf, Finset.mem_inter] at hs
              have hxs : inst.le x s := (mem_closedUpset inst x s).1
                (compressedUpset_subset_closedUpset inst S x hs.1.1)
              have hsy : inst.le s y := (mem_closedDownset inst y s).1
                (compressedDownset_subset_closedDownset inst S y hs.2.1)
              exact inst.le_trans x s y hxs hsy
    · have hUsub : closedUpset inst y ⊆ closedUpset inst x := fun z hz ↦
        (mem_closedUpset inst x z).2 (inst.le_trans x y z hxy ((mem_closedUpset inst y z).1 hz))
      have hDsub : closedDownset inst x ⊆ closedDownset inst y := fun z hz ↦
        (mem_closedDownset inst y z).2
          (inst.le_trans z x y ((mem_closedDownset inst x z).1 hz) hxy)
      refine Or.inr ⟨rfl, ?_, ?_, fun hx hy ↦ Or.inl ⟨?_, ?_⟩⟩
      · simp only [posetLabelOf, compressedUpset_inter_self]
        exact Finset.inter_subset_inter_right hUsub
      · simp only [posetLabelOf, compressedDownset_inter_self]
        exact Finset.inter_subset_inter_right hDsub
      · dsimp only [posetLabelOf] at hx hy ⊢
        rw [compressedUpset_of_notMem inst hy, compressedUpset_of_notMem inst hx]
        exact hUsub
      · dsimp only [posetLabelOf] at hx hy ⊢
        rw [compressedDownset_of_notMem inst hx, compressedDownset_of_notMem inst hy]
        exact hDsub

@[simp] lemma posetToUniversalEmb_val {n : ℕ} (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n))
    {inst : PartialOrder (Fin n)} (hinst : inst ∈ ℱ) (x : Fin n) :
    (posetToUniversalEmb ℱ φ hinst x).1 = posetLabelOf inst (φ inst) x := rfl

/-- **Proposition 2.2, general poset form**: For any poset `P` with
`ψ : P ≃ Fin n` inducing an order in `ℱ`, `ψ⁻¹ x ↦ L_P(x)` embeds `P` into `UniversalGroundSet`. -/
noncomputable def posetToUniversalEmb_of_equiv {n : ℕ} {P : Type*} [PartialOrder P]
    (ψ : P ≃ Fin n) (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n))
    (hinst : PartialOrder.lift ψ.symm ψ.symm.injective ∈ ℱ) :
    P ↪o UniversalGroundSet ℱ φ where
  toFun p := posetToUniversalEmb ℱ φ hinst (ψ p)
  inj' p q hpq := ψ.injective ((posetToUniversalEmb ℱ φ hinst).injective hpq)
  map_rel_iff' {p q} := by
    refine ((posetToUniversalEmb ℱ φ hinst).map_rel_iff' (a := ψ p) (b := ψ q)).trans ?_
    change ψ.symm (ψ p) ≤ ψ.symm (ψ q) ↔ p ≤ q
    rw [ψ.symm_apply_apply, ψ.symm_apply_apply]

@[simp] lemma posetToUniversalEmb_of_equiv_apply {n : ℕ} {P : Type*} [PartialOrder P]
    (ψ : P ≃ Fin n) (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n))
    (hinst : PartialOrder.lift ψ.symm ψ.symm.injective ∈ ℱ) (p : P) :
    posetToUniversalEmb_of_equiv ψ ℱ φ hinst p = posetToUniversalEmb ℱ φ hinst (ψ p) := rfl

/-- The finite collection $\mathcal{S} = \{\varphi(P) \mid P \in \mathcal{F}\}$ of auxiliary
sets arising from $\mathcal{F}$. -/
noncomputable def auxiliarySetFinset {n : ℕ} (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun S ↦ ∃ inst ∈ ℱ, φ inst = S

@[simp] lemma mem_auxiliarySetFinset {n : ℕ} {ℱ : Set (PartialOrder (Fin n))}
    {φ : PartialOrder (Fin n) → Finset (Fin n)} {S : Finset (Fin n)} :
    S ∈ auxiliarySetFinset ℱ φ ↔ ∃ inst ∈ ℱ, φ inst = S := by simp [auxiliarySetFinset]

/-- The finite set $\mathcal{T}_{S,x} = \{(U_x^P, D_x^P) \mid P \in \mathcal{F},\ \varphi(P) = S\}$
of local compressed profiles at `S` and `x`. -/
noncomputable def localProfileFinset {n : ℕ} (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    Finset (Finset (Fin n) × Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun p ↦
    ∃ inst ∈ ℱ, φ inst = S ∧ compressedUpset inst S x = p.1 ∧ compressedDownset inst S x = p.2

@[simp] lemma mem_localProfileFinset {n : ℕ} {ℱ : Set (PartialOrder (Fin n))}
    {φ : PartialOrder (Fin n) → Finset (Fin n)} {S : Finset (Fin n)} {x : Fin n}
    {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ localProfileFinset ℱ φ S x ↔ ∃ inst ∈ ℱ,
      φ inst = S ∧ compressedUpset inst S x = p.1 ∧ compressedDownset inst S x = p.2 := by
  simp [localProfileFinset]

/-- **Proposition 2.3, Part 1**: Exact cardinality decomposition
of $|Q(\mathcal{F}, \varphi)|$ as $\sum_{S \in \mathcal{S}} \sum_{x} |\mathcal{T}_{S,x}|$. -/
theorem card_universalGroundSet_eq_sum {n : ℕ} (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n)) :
    Fintype.card (UniversalGroundSet ℱ φ) =
      ∑ S ∈ auxiliarySetFinset ℱ φ, ∑ x : Fin n, #(localProfileFinset ℱ φ S x) := by
  classical
  let groundFinset : Finset (PosetLabel n) :=
    Finset.univ.filter fun ℓ ↦ ∃ inst ∈ ℱ, ∃ x : Fin n, posetLabelOf inst (φ inst) x = ℓ
  have hcard : Fintype.card (UniversalGroundSet ℱ φ) = #groundFinset :=
    Fintype.card_subtype _
  rw [hcard]
  have hdecomp : groundFinset =
      (auxiliarySetFinset ℱ φ).biUnion fun S ↦
        Finset.univ.biUnion fun x : Fin n ↦
          (localProfileFinset ℱ φ S x).image fun p ↦ (⟨x, S, p.1, p.2⟩ : PosetLabel n) := by
    ext ℓ
    simp only [groundFinset, auxiliarySetFinset, localProfileFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨inst, hinst, x, rfl⟩
      refine ⟨φ inst, ⟨inst, hinst, rfl⟩, x,
        ⟨compressedUpset inst (φ inst) x, compressedDownset inst (φ inst) x⟩,
        ⟨inst, hinst, rfl, rfl, rfl⟩, rfl⟩
    · rintro ⟨S, _, x, ⟨U, D⟩, ⟨inst, hinst, rfl, rfl, rfl⟩, rfl⟩
      exact ⟨inst, hinst, x, rfl⟩
  rw [hdecomp, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun x _ ↦ Finset.card_image_of_injective _ ?_
      intro p q hpq
      injection hpq with _ _ hU hD
      exact Prod.ext hU hD
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      rintro _ hx hy
      rcases Finset.mem_image.1 hx with ⟨p, _, rfl⟩
      rcases Finset.mem_image.1 hy with ⟨q, _, hEq⟩
      injection hEq with hxi
      exact hxy hxi.symm
  · intro S₁ _ S₂ _ hS
    rw [Function.onFun, Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_biUnion.1 h1 with ⟨x₁, _, hx₁⟩
    rcases Finset.mem_biUnion.1 h2 with ⟨x₂, _, hx₂⟩
    rcases Finset.mem_image.1 hx₁ with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.1 hx₂ with ⟨p₂, _, hEq⟩
    injection hEq with _ hS12
    exact hS hS12.symm

/-- **Proposition 2.3, Part 2**: Upper bound
$|Q(\mathcal{F}, \varphi)| \le n \cdot |\mathcal{S}| \cdot M$ whenever
$|\mathcal{T}_{S,x}| \le M$ for all $S \in \mathcal{S}$ and $x \in \mathrm{Fin}\,n$. -/
theorem card_universalGroundSet_le {n : ℕ} (ℱ : Set (PartialOrder (Fin n)))
    (φ : PartialOrder (Fin n) → Finset (Fin n)) (M : ℕ)
    (hM : ∀ S ∈ auxiliarySetFinset ℱ φ, ∀ x : Fin n, #(localProfileFinset ℱ φ S x) ≤ M) :
    Fintype.card (UniversalGroundSet ℱ φ) ≤ n * #(auxiliarySetFinset ℱ φ) * M := by
  rw [card_universalGroundSet_eq_sum]
  calc ∑ S ∈ auxiliarySetFinset ℱ φ, ∑ x : Fin n, #(localProfileFinset ℱ φ S x)
      ≤ ∑ S ∈ auxiliarySetFinset ℱ φ, ∑ _x : Fin n, M :=
        Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun x _ ↦ hM S hS x
    _ = ∑ _S ∈ auxiliarySetFinset ℱ φ, n * M := by simp
    _ = #(auxiliarySetFinset ℱ φ) * (n * M) := by simp
    _ = n * #(auxiliarySetFinset ℱ φ) * M := by ring

end CompressedConstruction

/-! ### Non-Vacuity Witness on `Fin 3` -/

section NonVacuity

/-- Concrete non-vacuity check on `Fin 3`: for the linear order `Fin 3` with `φ = {1}`,
`UniversalGroundSet` has `3` elements and embeds `Fin 3` order-preservingly. -/
theorem nonvacuity_universalGroundSet_fin3 :
    ∃ (φ : PartialOrder (Fin 3) → Finset (Fin 3)),
      Fintype.card
        (UniversalGroundSet ({(inferInstance : PartialOrder (Fin 3))} :
          Set (PartialOrder (Fin 3))) φ) = 3 ∧
      Nonempty ((Fin 3) ↪o
        UniversalGroundSet ({(inferInstance : PartialOrder (Fin 3))} :
          Set (PartialOrder (Fin 3))) φ) := by
  let fam : Set (PartialOrder (Fin 3)) := {(inferInstance : PartialOrder (Fin 3))}
  refine ⟨fun _ ↦ ({1} : Finset (Fin 3)), ?_, ⟨posetToUniversalEmb fam _ (Set.mem_singleton _)⟩⟩
  rw [card_universalGroundSet_eq_sum]
  have hS : auxiliarySetFinset fam (fun _ ↦ ({1} : Finset (Fin 3))) = {{1}} := by
    ext S
    simp [fam, auxiliarySetFinset, eq_comm]
  rw [hS, Finset.sum_singleton, Fin.sum_univ_three]
  have hprof : ∀ x : Fin 3,
      #(localProfileFinset fam (fun _ ↦ ({1} : Finset (Fin 3))) {1} x) = 1 := by
    intro x
    have heq : localProfileFinset fam (fun _ ↦ ({1} : Finset (Fin 3))) {1} x =
        {(compressedUpset inferInstance {1} x, compressedDownset inferInstance {1} x)} := by
      ext ⟨U, D⟩
      simp only [fam, localProfileFinset, Set.mem_singleton_iff, exists_eq_left, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq, eq_comm]
    rw [heq, Finset.card_singleton]
  rw [hprof 0, hprof 1, hprof 2]

end NonVacuity

end Papers.arxiv_2607_12980
