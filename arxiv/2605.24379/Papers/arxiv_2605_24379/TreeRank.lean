module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyun Ding, Xu Wang, "On the complexity
   of extensions of non-archimedean Polish groups admitting a compatible complete left-invariant
   metric", arXiv:2605.24379, https://arxiv.org/abs/2605.24379. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24379.RankPrelims

/-!
# Upward-Growing Trees, Node/Tree Ranks, and Level-Subsequence Invariance

This module formalizes upward-growing trees with finite linearly ordered predecessor sets, node
lengths and levels, well-foundedness, ordinal node and tree ranks, immediate-successor rank
recursion, finite-level rank bounds, downward-closed decomposition bounds, tree morphisms
(order-preserving maps, embeddings, isomorphisms, Lipschitz maps), countable rank bounds below
$\omega_1$, and invariance of $\omega(\rho(T))$ under restriction to strictly increasing level
subsequences (`treeSubseq`) in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2605_24379.IsTree`, `Papers.arxiv_2605_24379.treeLength`,
  `Papers.arxiv_2605_24379.treeLevel`, `Papers.arxiv_2605_24379.IsWellFoundedTree`,
  `Papers.arxiv_2605_24379.treeNodeRank`, `Papers.arxiv_2605_24379.treeRank`.
- `Papers.arxiv_2605_24379.treeSubtree`, `Papers.arxiv_2605_24379.treeSubtreeRel`: upper
  cones $T_s$ with $\rho(T_s) = \mathrm{succ}(\rho_T(s))$.
- `Papers.arxiv_2605_24379.treeRank_le_add_of_downwardClosed`: rank bound for arbitrary
  subsets of well-founded trees (generalizing the downward-closed Lemma 4.2).
- `Papers.arxiv_2605_24379.IsTreeOrderPreserving`, `Papers.arxiv_2605_24379.IsTreeEmbedding`,
  `Papers.arxiv_2605_24379.IsTreeIso`, `Papers.arxiv_2605_24379.IsTreeLipschitz`: tree
  morphisms and rank monotonicity/invariance.
- `Papers.arxiv_2605_24379.treeSubseq`, `Papers.arxiv_2605_24379.treeSubseqRel`,
  `Papers.arxiv_2605_24379.omegaPart_treeRank_treeSubseq_eq`,
  `Papers.arxiv_2605_24379.isSuccLimit_treeRank_treeSubseq_iff`: rank invariance along strictly
  increasing level subsequences with $m(0) = 0$.
- `Papers.arxiv_2605_24379.treeRank_lt_omega_one`: countable well-founded trees have ordinal rank
  strictly below $\omega_1$.

## Source correspondence

- `manuV1.tex`, Section 2 (lines 274–327): upward-growing trees,
  node/tree ranks, and Propositions 2.1 and 2.2.
- `manuV1.tex`, Section 4, Lemma 4.2 (lines 703–722): rank bound
  for downward-closed subsets of well-founded trees.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_24379

open Cardinal Function Order Ordinal Set

section Trees

universe u v

/-- A binary relation $r$ on $T$ is an upward-growing tree if it is irreflexive, transitive, and
for every node $s \in T$ the set $\{t \in T \mid r(t, s)\}$ of strict predecessors is finite and
linearly ordered by $r$. -/
structure IsTree {T : Type u} (r : T → T → Prop) : Prop where
  /-- Irreflexivity of the tree order. -/
  irrefl : ∀ s : T, ¬ r s s
  /-- Transitivity of the tree order. -/
  trans : ∀ ⦃s t u : T⦄, r s t → r t u → r s u
  /-- Every node has only finitely many strict predecessors. -/
  pred_finite : ∀ s : T, {t : T | r t s}.Finite
  /-- Any two strict predecessors of a common node are comparable. -/
  pred_total : ∀ ⦃s t u : T⦄, r t s → r u s → t = u ∨ r t u ∨ r u t

/-- The length $\mathrm{lh}(s) = |\{t \in T \mid r(t, s)\}|$ of a node $s$ in $(T, r)$. -/
noncomputable def treeLength {T : Type u} (r : T → T → Prop) (s : T) : ℕ :=
  {t : T | r t s}.ncard

/-- The $n$-th level $L_n(T) = \{s \in T \mid \mathrm{lh}(s) = n\}$ of a tree $(T, r)$. -/
def treeLevel {T : Type u} (r : T → T → Prop) (n : ℕ) : Set T :=
  {s : T | treeLength r s = n}

/-- Definitional unfolding of `treeLength`. -/
theorem treeLength_def {T : Type u} (r : T → T → Prop) (s : T) :
    treeLength r s = {t : T | r t s}.ncard :=
  rfl

/-- Definitional unfolding of `treeLevel`. -/
theorem treeLevel_def {T : Type u} (r : T → T → Prop) (n : ℕ) :
    treeLevel r n = {s : T | treeLength r s = n} :=
  rfl

/-- Membership characterization for `treeLevel`. -/
@[simp, grind =]
theorem mem_treeLevel_iff {T : Type u} {r : T → T → Prop} {n : ℕ} {s : T} :
    s ∈ treeLevel r n ↔ treeLength r s = n :=
  Iff.rfl

/-- Asymmetry of a tree relation: $r(s, t) \implies \neg r(t, s)$. -/
theorem IsTree.asymm {T : Type u} {r : T → T → Prop} (hr : IsTree r) {s t : T} (h : r s t) :
    ¬ r t s :=
  fun h' ↦ hr.irrefl s (hr.trans h h')

/-- In a tree, $r(s, t)$ implies $s \ne t$. -/
theorem IsTree.ne_of_rel {T : Type u} {r : T → T → Prop} (hr : IsTree r) {s t : T} (h : r s t) :
    s ≠ t :=
  fun h' ↦ hr.irrefl s (h' ▸ h)

/-- Strict monotonicity of `treeLength` along a tree relation: $r(s, t) \implies \mathrm{lh}(s) <
\mathrm{lh}(t)$. -/
theorem IsTree.treeLength_lt_of_rel {T : Type u} {r : T → T → Prop} (hr : IsTree r) {s t : T}
    (hst : r s t) : treeLength r s < treeLength r t := by
  refine Set.ncard_lt_ncard ⟨fun u hu ↦ hr.trans hu hst, ?_⟩ (hr.pred_finite t)
  intro hsub
  exact hr.irrefl s (hsub hst)

/-- Nodes on the same level of a tree are incomparable. -/
theorem IsTree.not_rel_of_treeLength_eq {T : Type u} {r : T → T → Prop} (hr : IsTree r) {s t : T}
    (hlen : treeLength r s = treeLength r t) : ¬ r s t :=
  fun hst ↦ (hr.treeLength_lt_of_rel hst).ne hlen

/-- Comparable nodes ($s = t$ or $r(s, t)$ or $r(t, s)$) with equal `treeLength` are equal. -/
theorem IsTree.eq_of_rel_of_treeLength_eq {T : Type u} {r : T → T → Prop} (hr : IsTree r) {s t : T}
    (h : s = t ∨ r s t ∨ r t s) (hlen : treeLength r s = treeLength r t) : s = t := by
  rcases h with rfl | hst | hts
  · rfl
  · exact ((hr.treeLength_lt_of_rel hst).ne hlen).elim
  · exact ((hr.treeLength_lt_of_rel hts).ne hlen.symm).elim

/-- Level-zero nodes are precisely those with no strict predecessors. -/
@[simp, grind =]
theorem IsTree.treeLength_eq_zero_iff {T : Type u} {r : T → T → Prop} (hr : IsTree r) {s : T} :
    treeLength r s = 0 ↔ ∀ t : T, ¬ r t s := by
  rw [treeLength_def, Set.ncard_eq_zero (hr.pred_finite s), Set.eq_empty_iff_forall_notMem]
  rfl

/-- For every node $s \in T$ and every $k < \mathrm{lh}(s)$, there exists a unique predecessor
$t$ of $s$ of length $k$. -/
theorem IsTree.existsUnique_rel_of_lt_treeLength {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    (s : T) {k : ℕ} (hk : k < treeLength r s) :
    ∃! t : T, r t s ∧ treeLength r t = k := by
  have huniq : ∀ t₁ t₂ : T, (r t₁ s ∧ treeLength r t₁ = k) →
      (r t₂ s ∧ treeLength r t₂ = k) → t₁ = t₂ := by
    rintro t₁ t₂ ⟨h₁, hl₁⟩ ⟨h₂, hl₂⟩
    exact hr.eq_of_rel_of_treeLength_eq (hr.pred_total h₁ h₂) (hl₁.trans hl₂.symm)
  suffices hex : ∃ t : T, r t s ∧ treeLength r t = k by
    obtain ⟨t, ht⟩ := hex
    exact ⟨t, ht, fun t' ht' ↦ huniq t' t ht' ht⟩
  classical
  let P : Finset T := (hr.pred_finite s).toFinset
  have hcardP : P.card = treeLength r s := by
    rw [treeLength_def, Set.ncard_eq_toFinset_card _ (hr.pred_finite s)]
  have hinj : Set.InjOn (treeLength r) (P : Set T) := by
    intro t₁ ht₁ t₂ ht₂ hlen
    have ht₁' : r t₁ s := (Set.Finite.mem_toFinset (hr.pred_finite s)).mp ht₁
    have ht₂' : r t₂ s := (Set.Finite.mem_toFinset (hr.pred_finite s)).mp ht₂
    have hlt₁ := hr.treeLength_lt_of_rel ht₁'
    exact hr.eq_of_rel_of_treeLength_eq (hr.pred_total ht₁' ht₂') hlen
  have hsub : P.image (treeLength r) ⊆ Finset.range (treeLength r s) := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    have hts : r t s := (Set.Finite.mem_toFinset (hr.pred_finite s)).mp ht
    exact Finset.mem_range.mpr (hr.treeLength_lt_of_rel hts)
  have heq : P.image (treeLength r) = Finset.range (treeLength r s) := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_range, Finset.card_image_of_injOn hinj, hcardP]
  have hk_mem : k ∈ P.image (treeLength r) := by
    rw [heq]
    exact Finset.mem_range.mpr hk
  obtain ⟨t, ht, hlen⟩ := Finset.mem_image.mp hk_mem
  exact ⟨t, (Set.Finite.mem_toFinset (hr.pred_finite s)).mp ht, hlen⟩

/-- Every node $s \in T$ either lies in $L_0(T)$ or lies strictly above a root in $L_0(T)$. -/
theorem IsTree.eq_or_exists_level_zero_rel {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    (s : T) : treeLength r s = 0 ∨ ∃ s₀ : T, treeLength r s₀ = 0 ∧ r s₀ s := by
  rcases Nat.eq_zero_or_pos (treeLength r s) with h0 | hpos
  · exact Or.inl h0
  · obtain ⟨s₀, ⟨hs₀s, hs₀0⟩, -⟩ := hr.existsUnique_rel_of_lt_treeLength s hpos
    exact Or.inr ⟨s₀, hs₀0, hs₀s⟩

/-- If $r(s, u)$ in a tree, then there is an immediate successor $t$ of $s$ with
$\mathrm{lh}(t) = \mathrm{lh}(s) + 1$ and $t = u$ or $r(t, u)$. -/
theorem IsTree.exists_succ_length_le_of_rel {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    {s u : T} (hsu : r s u) :
    ∃ t : T, r s t ∧ treeLength r t = treeLength r s + 1 ∧ (t = u ∨ r t u) := by
  have hlt : treeLength r s < treeLength r u := hr.treeLength_lt_of_rel hsu
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
  · exact ⟨u, hsu, heq.symm, Or.inl rfl⟩
  · obtain ⟨t, ⟨htu, htl⟩, -⟩ := hr.existsUnique_rel_of_lt_treeLength u hlt'
    rcases hr.pred_total hsu htu with rfl | hst | hts
    · omega
    · exact ⟨t, hst, htl, Or.inr htu⟩
    · have := hr.treeLength_lt_of_rel hts
      omega

/-- A tree $(T, r)$ is well-founded if the reverse relation $(a, b) \mapsto r(b, a)$ is
well-founded (no infinite upward-growing branches). -/
def IsWellFoundedTree {T : Type u} (r : T → T → Prop) : Prop :=
  WellFounded (fun a b : T ↦ r b a)

/-- Unfolding characterization for `IsWellFoundedTree`. -/
@[grind =]
theorem isWellFoundedTree_iff {T : Type u} {r : T → T → Prop} :
    IsWellFoundedTree r ↔ WellFounded (fun a b : T ↦ r b a) :=
  Iff.rfl

/-- Equivalence between `IsWellFoundedTree` and the existence of an $r$-maximal element in every
nonempty subset of $T$. -/
theorem isWellFoundedTree_iff_forall_nonempty_exists_maximal {T : Type u} {r : T → T → Prop} :
    IsWellFoundedTree r ↔ ∀ S : Set T, S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, ¬ r m x :=
  WellFounded.wellFounded_iff_has_min

/-- Equivalence between `IsWellFoundedTree` and the nonexistence of an infinite strictly increasing
sequence $f : \mathbb{N} \to T$ with $\forall n,\, r(f(n), f(n + 1))$. -/
theorem isWellFoundedTree_iff_no_strictMono_chain {T : Type u} {r : T → T → Prop} :
    IsWellFoundedTree r ↔ ¬ ∃ f : ℕ → T, ∀ n : ℕ, r (f n) (f (n + 1)) := by
  rw [IsWellFoundedTree, wellFounded_iff_isEmpty_descending_chain]
  simp only [isEmpty_iff, not_exists]
  exact ⟨fun h f hf ↦ h ⟨f, hf⟩, fun h ⟨f, hf⟩ ↦ h f hf⟩

/-- The ordinal node rank $\rho_T(s)$ of $s \in T$ in an upward-growing tree $(T, r)$. -/
noncomputable def treeNodeRank {T : Type u} (r : T → T → Prop) (s : T) : Ordinal.{u} :=
  relNodeRank (fun a b : T ↦ r b a) s

/-- The ordinal rank $\rho(T) = \sup\{\rho_T(s) + 1 \mid s \in T\}$ of an upward-growing tree
$(T, r)$ when well-founded, and $0$ otherwise. -/
noncomputable def treeRank {T : Type u} (r : T → T → Prop) : Ordinal.{u} :=
  relRank (fun a b : T ↦ r b a)

/-- Definitional unfolding of `treeNodeRank`. -/
theorem treeNodeRank_def {T : Type u} (r : T → T → Prop) (s : T) :
    treeNodeRank r s = relNodeRank (fun a b : T ↦ r b a) s :=
  rfl

/-- Definitional unfolding of `treeRank`. -/
theorem treeRank_def {T : Type u} (r : T → T → Prop) :
    treeRank r = relRank (fun a b : T ↦ r b a) :=
  rfl

/-- Recursive supremum equation $\rho_T(s) = \bigsqcup_{r(s, t)} \mathrm{succ}(\rho_T(t))$ on a
well-founded tree. -/
theorem treeNodeRank_eq {T : Type u} {r : T → T → Prop} (hwf : IsWellFoundedTree r) (s : T) :
    treeNodeRank r s = ⨆ t : {t : T // r s t}, Order.succ (treeNodeRank r t.1) :=
  relNodeRank_eq hwf s

/-- Strict anti-monotonicity of `treeNodeRank` along $r$: $r(s, t) \implies \rho_T(t) < \rho_T(s)$.
-/
theorem treeNodeRank_lt_of_rel {T : Type u} {r : T → T → Prop} (hwf : IsWellFoundedTree r)
    {s t : T} (hst : r s t) : treeNodeRank r t < treeNodeRank r s :=
  relNodeRank_lt_of_rel hwf hst

/-- Characterization of terminal nodes ($\rho_T(s) = 0$) in a well-founded tree. -/
@[simp, grind =]
theorem treeNodeRank_eq_zero_iff {T : Type u} {r : T → T → Prop} (hwf : IsWellFoundedTree r)
    {s : T} : treeNodeRank r s = 0 ↔ ∀ t : T, ¬ r s t :=
  relNodeRank_eq_zero_iff_minimal hwf

/-- Supremum equation $\rho(T) = \bigsqcup_{s \in T} \mathrm{succ}(\rho_T(s))$ on a well-founded
tree. -/
theorem treeRank_eq {T : Type u} {r : T → T → Prop} (hwf : IsWellFoundedTree r) :
    treeRank r = ⨆ s : T, Order.succ (treeNodeRank r s) :=
  relRank_eq hwf

/-- Every node rank is strictly below the tree rank on a well-founded tree:
$\rho_T(s) < \rho(T)$. -/
theorem treeNodeRank_lt_treeRank {T : Type u} {r : T → T → Prop} (hwf : IsWellFoundedTree r)
    (s : T) : treeNodeRank r s < treeRank r :=
  relNodeRank_lt_relRank hwf s

/-- On a well-founded tree, $\rho(T) = 0$ if and only if $T$ is empty. -/
@[simp, grind =]
theorem treeRank_eq_zero_iff {T : Type u} {r : T → T → Prop} (hwf : IsWellFoundedTree r) :
    treeRank r = 0 ↔ IsEmpty T :=
  relRank_eq_zero_iff hwf

/-- On a well-founded tree, the tree rank is determined by its roots in $L_0(T)$:
$\rho(T) = \bigsqcup_{s \in L_0(T)} \mathrm{succ}(\rho_T(s))$. -/
theorem IsTree.treeRank_eq_iSup_level_zero {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    (hwf : IsWellFoundedTree r) :
    treeRank r = ⨆ s : treeLevel r 0, Order.succ (treeNodeRank r s.1) := by
  rw [treeRank_eq hwf]
  refine le_antisymm (Ordinal.iSup_le fun s ↦ ?_) (Ordinal.iSup_le fun s ↦ ?_)
  · rcases hr.eq_or_exists_level_zero_rel s with h0 | ⟨s₀, hs₀0, hs₀s⟩
    · exact Ordinal.le_iSup (fun x : treeLevel r 0 ↦ Order.succ (treeNodeRank r x.1)) ⟨s, h0⟩
    · have hle : Order.succ (treeNodeRank r s) ≤ Order.succ (treeNodeRank r s₀) :=
        Order.succ_le_succ (treeNodeRank_lt_of_rel hwf hs₀s).le
      exact hle.trans
        (Ordinal.le_iSup (fun x : treeLevel r 0 ↦ Order.succ (treeNodeRank r x.1)) ⟨s₀, hs₀0⟩)
  · exact Ordinal.le_iSup (fun x : T ↦ Order.succ (treeNodeRank r x)) s.1

/-- If a well-founded tree has a unique root $L_0(T) = \{s_0\}$, then
$\rho(T) = \mathrm{succ}(\rho_T(s_0))$. -/
theorem IsTree.treeRank_eq_succ_of_level_zero_singleton {T : Type u} {r : T → T → Prop}
    (hr : IsTree r) (hwf : IsWellFoundedTree r) {s₀ : T} (hs₀ : treeLevel r 0 = {s₀}) :
    treeRank r = Order.succ (treeNodeRank r s₀) := by
  rw [hr.treeRank_eq_iSup_level_zero hwf]
  have hmem : s₀ ∈ treeLevel r 0 := hs₀ ▸ Set.mem_singleton s₀
  refine le_antisymm (Ordinal.iSup_le fun s ↦ ?_)
    (Ordinal.le_iSup (fun x : treeLevel r 0 ↦ Order.succ (treeNodeRank r x.1)) ⟨s₀, hmem⟩)
  have heq : s.1 = s₀ := Set.mem_singleton_iff.mp (hs₀ ▸ s.2)
  rw [heq]

/-- The upper cone (residual subtree) $T_s = \{t \in T \mid s = t \lor r(s, t)\}$ rooted at $s$. -/
def treeSubtree {T : Type u} (r : T → T → Prop) (s : T) : Type u :=
  {t : T // s = t ∨ r s t}

/-- The induced tree relation on the upper cone `treeSubtree r s`. -/
def treeSubtreeRel {T : Type u} (r : T → T → Prop) (s : T) (a b : treeSubtree r s) : Prop :=
  r a.1 b.1

/-- Unfolding characterization for `treeSubtreeRel`. -/
@[simp, grind =]
theorem treeSubtreeRel_iff {T : Type u} {r : T → T → Prop} {s : T} {a b : treeSubtree r s} :
    treeSubtreeRel r s a b ↔ r a.1 b.1 :=
  Iff.rfl

/-- The upper cone `treeSubtree r s` of a tree $(T, r)$ is itself a tree. -/
theorem IsTree.treeSubtree {T : Type u} {r : T → T → Prop} (hr : IsTree r) (s : T) :
    IsTree (treeSubtreeRel r s) where
  irrefl a := hr.irrefl a.1
  trans _ _ _ h₁ h₂ := hr.trans h₁ h₂
  pred_finite a := by
    refine ((hr.pred_finite a.1).preimage Subtype.val_injective.injOn).subset ?_
    intro x hx
    exact hx
  pred_total _ _ _ h₁ h₂ := by
    rcases hr.pred_total h₁ h₂ with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Well-foundedness transfers to every upper cone `treeSubtree r s`. -/
theorem IsWellFoundedTree.treeSubtree {T : Type u} {r : T → T → Prop} (hwf : IsWellFoundedTree r)
    (s : T) : IsWellFoundedTree (treeSubtreeRel r s) :=
  IsRelHom.wellFounded (f := Subtype.val) (fun _ _ h ↦ h) hwf

/-- Node rank in the upper cone `treeSubtree r s` agrees with node rank in $(T, r)$ when $r$ is
transitive. -/
theorem treeNodeRank_treeSubtree_eq {T : Type u} {r : T → T → Prop}
    (htrans : ∀ ⦃x y z : T⦄, r x y → r y z → r x z) (hwf : IsWellFoundedTree r) (s : T)
    (a : treeSubtree r s) :
    treeNodeRank (treeSubtreeRel r s) a = treeNodeRank r a.1 := by
  have hwf_sub : IsWellFoundedTree (treeSubtreeRel r s) := hwf.treeSubtree s
  induction a using hwf_sub.induction with
  | h a ih =>
    rw [treeNodeRank_eq hwf_sub a, treeNodeRank_eq hwf a.1]
    refine le_antisymm (Ordinal.iSup_le fun b ↦ ?_) (Ordinal.iSup_le fun c ↦ ?_)
    · rw [ih b.1 b.2]
      exact Ordinal.le_iSup (fun c : {c : T // r a.1 c} ↦ Order.succ (treeNodeRank r c.1))
        ⟨b.1.1, b.2⟩
    · have hc_mem : s = c.1 ∨ r s c.1 := by
        have hc : r a.1 c.1 := c.2
        rcases a.2 with hse | hsa
        · exact Or.inr (Eq.mp (congrArg (fun z : T ↦ r z c.1) hse.symm) hc)
        · exact Or.inr (htrans hsa hc)
      let b : treeSubtree r s := ⟨c.1, hc_mem⟩
      rw [← ih b c.2]
      exact Ordinal.le_iSup
        (fun b' : {b' : treeSubtree r s // treeSubtreeRel r s a b'} ↦
          Order.succ (treeNodeRank (treeSubtreeRel r s) b'.1))
        ⟨b, c.2⟩

/-- The rank of the upper cone $T_s$ at $s$ equals $\mathrm{succ}(\rho_T(s))$:
$\rho(T_s) = \rho_T(s) + 1$. -/
theorem treeRank_treeSubtree_eq_succ {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    (hwf : IsWellFoundedTree r) (s : T) :
    treeRank (treeSubtreeRel r s) = Order.succ (treeNodeRank r s) := by
  have hwf_sub : IsWellFoundedTree (treeSubtreeRel r s) := hwf.treeSubtree s
  let root : treeSubtree r s := ⟨s, Or.inl rfl⟩
  have hroot : treeLevel (treeSubtreeRel r s) 0 = {root} := by
    ext a
    simp only [mem_treeLevel_iff, (hr.treeSubtree s).treeLength_eq_zero_iff, mem_singleton_iff]
    refine ⟨fun ha ↦ ?_, fun h ↦ ?_⟩
    · rcases a.2 with hse | hsa
      · exact Subtype.ext hse.symm
      · exact (ha root hsa).elim
    · subst h
      intro b hb
      have hrb : r b.1 s := hb
      rcases b.2 with hsb | hsb
      · exact hr.irrefl s (by rw [← hsb] at hrb; exact hrb)
      · exact hr.irrefl s (hr.trans hsb hrb)
  rw [(hr.treeSubtree s).treeRank_eq_succ_of_level_zero_singleton hwf_sub hroot,
    treeNodeRank_treeSubtree_eq hr.trans hwf s root]

/-- Immediate-successor rank recursion on a well-founded tree: for every node $s \in T$,
$\rho_T(s) = \sup\{\rho_T(t) + 1 \mid r(s, t) \land \mathrm{lh}(t) = \mathrm{lh}(s) + 1\}$. -/
theorem IsTree.treeNodeRank_eq_iSup_succ_length {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    (hwf : IsWellFoundedTree r) (s : T) :
    treeNodeRank r s =
      ⨆ t : {t : T // r s t ∧ treeLength r t = treeLength r s + 1},
        Order.succ (treeNodeRank r t.1) := by
  rw [treeNodeRank_eq hwf s]
  refine le_antisymm (Ordinal.iSup_le fun u ↦ ?_) (Ordinal.iSup_le fun t ↦ ?_)
  · obtain ⟨t, hst, htl, htu⟩ := hr.exists_succ_length_le_of_rel u.2
    have hle : Order.succ (treeNodeRank r u.1) ≤ Order.succ (treeNodeRank r t) := by
      rcases htu with rfl | htu'
      · exact le_rfl
      · exact Order.succ_le_succ (treeNodeRank_lt_of_rel hwf htu').le
    exact hle.trans
      (Ordinal.le_iSup
        (fun x : {x : T // r s x ∧ treeLength r x = treeLength r s + 1} ↦
          Order.succ (treeNodeRank r x.1))
        ⟨t, hst, htl⟩)
  · exact Ordinal.le_iSup (fun u : {u : T // r s u} ↦ Order.succ (treeNodeRank r u.1)) ⟨t.1, t.2.1⟩

/-- Finite-level rank comparison on a well-founded tree: for $s \in L_k(T)$ and $k < m$,
$\rho_T(s) \le \sup\{\rho_T(t) + 1 \mid t \in L_m(T)\} + (m - k - 1)$. -/
theorem IsTree.treeNodeRank_le_iSup_level_add {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    (hwf : IsWellFoundedTree r) {k m : ℕ} {s : T} (hs : s ∈ treeLevel r k) (hkm : k < m) :
    treeNodeRank r s ≤
      (⨆ t : treeLevel r m, Order.succ (treeNodeRank r t.1)) + ((m - k - 1 : ℕ) : Ordinal.{u}) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = k + 1 + d := ⟨m - k - 1, by omega⟩
  have hsub : k + 1 + d - k - 1 = d := by omega
  rw [hsub]
  induction d generalizing k s with
  | zero =>
    rw [Nat.add_zero, Nat.cast_zero, add_zero, hr.treeNodeRank_eq_iSup_succ_length hwf s]
    refine Ordinal.iSup_le fun t ↦ ?_
    have ht_lvl : t.1 ∈ treeLevel r (k + 1) := by
      rw [mem_treeLevel_iff, t.2.2, mem_treeLevel_iff.mp hs]
    exact Ordinal.le_iSup (fun x : treeLevel r (k + 1) ↦ Order.succ (treeNodeRank r x.1))
      ⟨t.1, ht_lvl⟩
  | succ d ih =>
    rw [hr.treeNodeRank_eq_iSup_succ_length hwf s]
    refine Ordinal.iSup_le fun t ↦ ?_
    have ht_lvl : t.1 ∈ treeLevel r (k + 1) := by
      rw [mem_treeLevel_iff, t.2.2, mem_treeLevel_iff.mp hs]
    have h_ih := ih (k := k + 1) ht_lvl (by omega) (by omega)
    have harith : k + 1 + 1 + d = k + 1 + (d + 1) := by omega
    rw [harith] at h_ih
    calc Order.succ (treeNodeRank r t.1)
        ≤ Order.succ ((⨆ u : treeLevel r (k + 1 + (d + 1)), Order.succ (treeNodeRank r u.1)) +
            (d : Ordinal.{u})) := Order.succ_le_succ h_ih
      _ = (⨆ u : treeLevel r (k + 1 + (d + 1)), Order.succ (treeNodeRank r u.1)) +
            ((d + 1 : ℕ) : Ordinal.{u}) := by
          rw [Order.succ_eq_add_one, add_assoc, Nat.cast_add, Nat.cast_one]

/-- Node-rank decomposition for an arbitrary subset $T_1 \subseteq T$ of a well-founded relation:
if $\rho_T(y) < \alpha$ for all $y \notin T_1$, then $\rho_T(x) \le \alpha + \rho_{T_1}(x)$ for
all $x \in T_1$. -/
theorem treeNodeRank_le_add_of_downwardClosed {T : Type u} {r : T → T → Prop}
    (hwf : IsWellFoundedTree r) {T₁ : Set T}
    {α : Ordinal.{u}} (hcompl : ∀ y : T, y ∉ T₁ → treeNodeRank r y < α)
    {x : T} (hx : x ∈ T₁) :
    treeNodeRank r x ≤ α + treeNodeRank (fun a b : T₁ ↦ r a.1 b.1) ⟨x, hx⟩ := by
  have hwf₁ : IsWellFoundedTree (fun a b : T₁ ↦ r a.1 b.1) :=
    IsRelHom.wellFounded (f := Subtype.val) (fun _ _ h ↦ h) hwf
  set u : T₁ := ⟨x, hx⟩
  change treeNodeRank r u.1 ≤ α + treeNodeRank (fun a b : T₁ ↦ r a.1 b.1) u
  induction u using hwf₁.induction with
  | h u ih =>
    rw [treeNodeRank_eq hwf u.1]
    refine Ordinal.iSup_le fun y ↦ ?_
    by_cases hy : y.1 ∈ T₁
    · have hlt₁ : treeNodeRank (fun a b : T₁ ↦ r a.1 b.1) ⟨y.1, hy⟩ <
          treeNodeRank (fun a b : T₁ ↦ r a.1 b.1) u :=
        treeNodeRank_lt_of_rel hwf₁ y.2
      have hlt_add : α + treeNodeRank (fun a b : T₁ ↦ r a.1 b.1) ⟨y.1, hy⟩ <
          α + treeNodeRank (fun a b : T₁ ↦ r a.1 b.1) u :=
        (isNormal_add_right α).strictMono hlt₁
      exact Order.succ_le_of_lt ((ih ⟨y.1, hy⟩ y.2).trans_lt hlt_add)
    · exact (Order.succ_le_of_lt (hcompl y.1 hy)).trans le_self_add

/-- Tree-rank decomposition for an arbitrary subset $T_1 \subseteq T$ of a well-founded relation:
if $\rho_T(y) < \alpha$ for all $y \notin T_1$, then $\rho(T) \le \alpha + \rho(T_1)$. -/
theorem treeRank_le_add_of_downwardClosed {T : Type u} {r : T → T → Prop}
    (hwf : IsWellFoundedTree r) {T₁ : Set T}
    {α : Ordinal.{u}} (hcompl : ∀ y : T, y ∉ T₁ → treeNodeRank r y < α) :
    treeRank r ≤ α + treeRank (fun a b : T₁ ↦ r a.1 b.1) := by
  have hwf₁ : IsWellFoundedTree (fun a b : T₁ ↦ r a.1 b.1) :=
    IsRelHom.wellFounded (f := Subtype.val) (fun _ _ h ↦ h) hwf
  rw [treeRank_eq hwf]
  refine Ordinal.iSup_le fun x ↦ ?_
  by_cases hx : x ∈ T₁
  · have hle := treeNodeRank_le_add_of_downwardClosed hwf hcompl hx
    have hlt₁ : treeNodeRank (fun a b : T₁ ↦ r a.1 b.1) ⟨x, hx⟩ <
        treeRank (fun a b : T₁ ↦ r a.1 b.1) :=
      treeNodeRank_lt_treeRank hwf₁ ⟨x, hx⟩
    exact Order.succ_le_of_lt (hle.trans_lt ((isNormal_add_right α).strictMono hlt₁))
  · exact (Order.succ_le_of_lt (hcompl x hx)).trans le_self_add

/-- A map $\phi : S \to T$ is order-preserving between tree relations $r_S$ and $r_T$ if
$r_S(s, t) \implies r_T(\phi(s), \phi(t))$ for all $s, t \in S$. -/
def IsTreeOrderPreserving {S : Type u} {T : Type v} (rS : S → S → Prop) (rT : T → T → Prop)
    (φ : S → T) : Prop :=
  ∀ ⦃s t : S⦄, rS s t → rT (φ s) (φ t)

/-- A map $\phi : S \to T$ is an order-preserving tree embedding if it is injective and satisfies
$r_S(s, t) \iff r_T(\phi(s), \phi(t))$ for all $s, t \in S$. -/
def IsTreeEmbedding {S : Type u} {T : Type v} (rS : S → S → Prop) (rT : T → T → Prop)
    (φ : S → T) : Prop :=
  Function.Injective φ ∧ ∀ ⦃s t : S⦄, rS s t ↔ rT (φ s) (φ t)

/-- Two trees $(S, r_S)$ and $(T, r_T)$ are isomorphic if there exists a bijective map
$\phi : S \to T$ with $r_S(s, t) \iff r_T(\phi(s), \phi(t))$ for all $s, t \in S$. -/
def IsTreeIso {S : Type u} {T : Type v} (rS : S → S → Prop) (rT : T → T → Prop) : Prop :=
  ∃ φ : S → T, Function.Bijective φ ∧ ∀ ⦃s t : S⦄, rS s t ↔ rT (φ s) (φ t)

/-- A map $\phi : S \to T$ is Lipschitz between $(S, r_S)$ and $(T, r_T)$ if it is
order-preserving and preserves node length: $\mathrm{lh}(\phi(s)) = \mathrm{lh}(s)$ for all
$s \in S$. -/
def IsTreeLipschitz {S : Type u} {T : Type v} (rS : S → S → Prop) (rT : T → T → Prop)
    (φ : S → T) : Prop :=
  IsTreeOrderPreserving rS rT φ ∧ ∀ s : S, treeLength rT (φ s) = treeLength rS s

/-- Unfolding characterization for `IsTreeOrderPreserving`. -/
@[simp, grind =]
theorem isTreeOrderPreserving_iff {S : Type u} {T : Type v} {rS : S → S → Prop}
    {rT : T → T → Prop} {φ : S → T} :
    IsTreeOrderPreserving rS rT φ ↔ ∀ ⦃s t : S⦄, rS s t → rT (φ s) (φ t) :=
  Iff.rfl

/-- Unfolding characterization for `IsTreeEmbedding`. -/
@[simp, grind =]
theorem isTreeEmbedding_iff {S : Type u} {T : Type v} {rS : S → S → Prop}
    {rT : T → T → Prop} {φ : S → T} :
    IsTreeEmbedding rS rT φ ↔ Function.Injective φ ∧ ∀ ⦃s t : S⦄, rS s t ↔ rT (φ s) (φ t) :=
  Iff.rfl

/-- Unfolding characterization for `IsTreeIso`. -/
theorem isTreeIso_iff {S : Type u} {T : Type v} {rS : S → S → Prop} {rT : T → T → Prop} :
    IsTreeIso rS rT ↔ ∃ φ : S → T, Function.Bijective φ ∧ ∀ ⦃s t : S⦄, rS s t ↔ rT (φ s) (φ t) :=
  Iff.rfl

/-- Unfolding characterization for `IsTreeLipschitz`. -/
@[simp, grind =]
theorem isTreeLipschitz_iff {S : Type u} {T : Type v} {rS : S → S → Prop}
    {rT : T → T → Prop} {φ : S → T} :
    IsTreeLipschitz rS rT φ ↔
      IsTreeOrderPreserving rS rT φ ∧ ∀ s : S, treeLength rT (φ s) = treeLength rS s :=
  Iff.rfl

/-- Every tree embedding is order-preserving. -/
theorem IsTreeEmbedding.isTreeOrderPreserving {S : Type u} {T : Type v} {rS : S → S → Prop}
    {rT : T → T → Prop} {φ : S → T} (hφ : IsTreeEmbedding rS rT φ) :
    IsTreeOrderPreserving rS rT φ :=
  fun _ _ h ↦ hφ.2.mp h

/-- Any order-preserving map acts as a relation homomorphism on the reversed branch relations. -/
theorem IsTreeOrderPreserving.isRelHom_rev {S : Type u} {T : Type v} {rS : S → S → Prop}
    {rT : T → T → Prop} {φ : S → T} (hφ : IsTreeOrderPreserving rS rT φ) :
    IsRelHom (fun a b : S ↦ rS b a) (fun a b : T ↦ rT b a) φ :=
  fun _ _ h ↦ hφ h

/-- Well-foundedness pulls back along any order-preserving tree map. -/
theorem IsTreeOrderPreserving.isWellFoundedTree {S : Type u} {T : Type v} {rS : S → S → Prop}
    {rT : T → T → Prop} {φ : S → T} (hφ : IsTreeOrderPreserving rS rT φ)
    (hwf : IsWellFoundedTree rT) : IsWellFoundedTree rS :=
  hφ.isRelHom_rev.wellFounded hwf

/-- Universe-polymorphic node-rank bound along an order-preserving tree map into a well-founded
tree. -/
theorem lift_treeNodeRank_le_of_orderPreserving {S : Type u} {T : Type v} {rS : S → S → Prop}
    {rT : T → T → Prop} {φ : S → T} (hφ : IsTreeOrderPreserving rS rT φ)
    (hwf : IsWellFoundedTree rT) (s : S) :
    Ordinal.lift.{v} (treeNodeRank rS s) ≤ Ordinal.lift.{u} (treeNodeRank rT (φ s)) :=
  hφ.isRelHom_rev.lift_relNodeRank_le hwf s

/-- Universe-polymorphic tree-rank bound along an order-preserving map into a well-founded tree:
$\mathrm{lift}(\rho(S)) \le \mathrm{lift}(\rho(T))$. -/
theorem lift_treeRank_le_of_orderPreserving {S : Type u} {T : Type v} {rS : S → S → Prop}
    {rT : T → T → Prop} {φ : S → T} (hφ : IsTreeOrderPreserving rS rT φ)
    (hwf : IsWellFoundedTree rT) :
    Ordinal.lift.{v} (treeRank rS) ≤ Ordinal.lift.{u} (treeRank rT) :=
  hφ.isRelHom_rev.lift_relRank_le hwf

/-- Same-universe node-rank bound along an order-preserving map into a well-founded tree:
$\rho_S(s) \le \rho_T(\phi(s))$. -/
theorem treeNodeRank_le_of_orderPreserving {S T : Type u} {rS : S → S → Prop} {rT : T → T → Prop}
    {φ : S → T} (hφ : IsTreeOrderPreserving rS rT φ) (hwf : IsWellFoundedTree rT) (s : S) :
    treeNodeRank rS s ≤ treeNodeRank rT (φ s) :=
  hφ.isRelHom_rev.relNodeRank_le hwf s

/-- Same-universe tree-rank bound along an order-preserving map into a well-founded tree:
$\rho(S) \le \rho(T)$. -/
theorem treeRank_le_of_orderPreserving {S T : Type u} {rS : S → S → Prop} {rT : T → T → Prop}
    {φ : S → T} (hφ : IsTreeOrderPreserving rS rT φ) (hwf : IsWellFoundedTree rT) :
    treeRank rS ≤ treeRank rT :=
  hφ.isRelHom_rev.relRank_le hwf

/-- Isomorphic trees are simultaneously well-founded. -/
theorem IsTreeIso.isWellFoundedTree_iff {S : Type u} {T : Type v} {rS : S → S → Prop}
    {rT : T → T → Prop} (hiso : IsTreeIso rS rT) :
    IsWellFoundedTree rS ↔ IsWellFoundedTree rT := by
  obtain ⟨φ, hbij, hrel⟩ := hiso
  let e := Equiv.ofBijective φ hbij
  have he_eq : ∀ s : S, e s = φ s := fun _ ↦ rfl
  have hfwd : IsTreeOrderPreserving rS rT e := fun _ _ h ↦ hrel.mp h
  have hbwd : IsTreeOrderPreserving rT rS e.symm := fun a b h ↦ by
    rw [hrel, ← he_eq, ← he_eq, e.apply_symm_apply, e.apply_symm_apply]
    exact h
  exact ⟨hbwd.isWellFoundedTree, hfwd.isWellFoundedTree⟩

/-- Universe-polymorphic tree-rank invariance under tree isomorphism:
$\mathrm{lift}(\rho(S)) = \mathrm{lift}(\rho(T))$. -/
theorem lift_treeRank_eq_of_treeIso {S : Type u} {T : Type v} {rS : S → S → Prop}
    {rT : T → T → Prop} (hiso : IsTreeIso rS rT) :
    Ordinal.lift.{v} (treeRank rS) = Ordinal.lift.{u} (treeRank rT) := by
  by_cases hwfT : IsWellFoundedTree rT
  · have hwfS : IsWellFoundedTree rS := hiso.isWellFoundedTree_iff.mpr hwfT
    obtain ⟨φ, hbij, hrel⟩ := hiso
    let e := Equiv.ofBijective φ hbij
    have he_eq : ∀ s : S, e s = φ s := fun _ ↦ rfl
    have hfwd : IsTreeOrderPreserving rS rT e := fun _ _ h ↦ hrel.mp h
    have hbwd : IsTreeOrderPreserving rT rS e.symm := fun a b h ↦ by
      rw [hrel, ← he_eq, ← he_eq, e.apply_symm_apply, e.apply_symm_apply]
      exact h
    exact le_antisymm
      (lift_treeRank_le_of_orderPreserving hfwd hwfT)
      (lift_treeRank_le_of_orderPreserving hbwd hwfS)
  · have hwfS : ¬ IsWellFoundedTree rS := fun h ↦ hwfT (hiso.isWellFoundedTree_iff.mp h)
    rw [treeRank_def, treeRank_def, relRank_of_not_wellFounded hwfS,
      relRank_of_not_wellFounded hwfT, Ordinal.lift_zero, Ordinal.lift_zero]

/-- Same-universe tree-rank invariance under tree isomorphism: $\rho(S) = \rho(T)$. -/
theorem treeRank_eq_of_treeIso {S T : Type u} {rS : S → S → Prop} {rT : T → T → Prop}
    (hiso : IsTreeIso rS rT) : treeRank rS = treeRank rT := by
  simpa only [Ordinal.lift_id] using lift_treeRank_eq_of_treeIso hiso

/-- The restriction $T \upharpoonright m = \bigcup_{i \in \mathbb{N}} L_{m(i)}(T)$ of a tree
$(T, r)$ to a sequence of levels $m : \mathbb{N} \to \mathbb{N}$. -/
def treeSubseq {T : Type u} (r : T → T → Prop) (m : ℕ → ℕ) : Type u :=
  {s : T // ∃ i : ℕ, treeLength r s = m i}

/-- The induced tree relation on `treeSubseq r m`. -/
def treeSubseqRel {T : Type u} (r : T → T → Prop) (m : ℕ → ℕ) (a b : treeSubseq r m) : Prop :=
  r a.1 b.1

/-- Unfolding characterization for `treeSubseqRel`. -/
@[simp, grind =]
theorem treeSubseqRel_iff {T : Type u} {r : T → T → Prop} {m : ℕ → ℕ} {a b : treeSubseq r m} :
    treeSubseqRel r m a b ↔ r a.1 b.1 :=
  Iff.rfl

/-- Restricting a tree $(T, r)$ to any level sequence $m$ yields a tree. -/
theorem IsTree.treeSubseq {T : Type u} {r : T → T → Prop} (hr : IsTree r) (m : ℕ → ℕ) :
    IsTree (treeSubseqRel r m) where
  irrefl a := hr.irrefl a.1
  trans _ _ _ h₁ h₂ := hr.trans h₁ h₂
  pred_finite a := by
    refine ((hr.pred_finite a.1).preimage Subtype.val_injective.injOn).subset ?_
    intro x hx
    exact hx
  pred_total _ _ _ h₁ h₂ := by
    rcases hr.pred_total h₁ h₂ with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- For a strictly increasing level sequence $m$, a node $a \in T \upharpoonright m$ with
$\mathrm{lh}_T(a) = m(i)$ has length $i$ in `treeSubseqRel r m`. -/
theorem treeLength_treeSubseqRel {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    {m : ℕ → ℕ} (hm : StrictMono m) {a : treeSubseq r m} {i : ℕ}
    (hi : treeLength r a.1 = m i) :
    treeLength (treeSubseqRel r m) a = i := by
  classical
  have hfin := (hr.treeSubseq m).pred_finite a
  let P : Finset (treeSubseq r m) := hfin.toFinset
  have hcardP : treeLength (treeSubseqRel r m) a = P.card :=
    Set.ncard_eq_toFinset_card _ hfin
  let idx : treeSubseq r m → ℕ := fun b ↦ b.2.choose
  have hidx_spec : ∀ b : treeSubseq r m, treeLength r b.1 = m (idx b) :=
    fun b ↦ b.2.choose_spec
  have hinj : Set.InjOn idx (P : Set (treeSubseq r m)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have hr₁ : r b₁.1 a.1 := (Set.Finite.mem_toFinset hfin).mp hb₁
    have hr₂ : r b₂.1 a.1 := (Set.Finite.mem_toFinset hfin).mp hb₂
    have hlen : treeLength r b₁.1 = treeLength r b₂.1 := by
      rw [hidx_spec b₁, hidx_spec b₂, heq]
    exact Subtype.ext (hr.eq_of_rel_of_treeLength_eq (hr.pred_total hr₁ hr₂) hlen)
  have himg : P.image idx = Finset.range i := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨?_, fun hj ↦ ?_⟩
    · rintro ⟨b, hb, rfl⟩
      have hrb : r b.1 a.1 := (Set.Finite.mem_toFinset hfin).mp hb
      have hlt : m (idx b) < m i := by
        rw [← hidx_spec b, ← hi]
        exact hr.treeLength_lt_of_rel hrb
      exact hm.lt_iff_lt.mp hlt
    · have hmj : m j < treeLength r a.1 := hi ▸ hm hj
      obtain ⟨t, ⟨hta, htl⟩, -⟩ := hr.existsUnique_rel_of_lt_treeLength a.1 hmj
      let b : treeSubseq r m := ⟨t, ⟨j, htl⟩⟩
      refine ⟨b, (Set.Finite.mem_toFinset hfin).mpr hta, ?_⟩
      exact hm.injective ((hidx_spec b).symm.trans htl)
  rw [hcardP, ← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

/-- Well-foundedness of `treeSubseqRel r m` for a strictly increasing level sequence $m$ is
equivalent to well-foundedness of $r$. -/
theorem isWellFoundedTree_treeSubseqRel_iff {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    {m : ℕ → ℕ} (hm : StrictMono m) :
    IsWellFoundedTree (treeSubseqRel r m) ↔ IsWellFoundedTree r := by
  refine ⟨fun hwf_sub ↦ ?_, fun hwf ↦
    IsTreeOrderPreserving.isWellFoundedTree (φ := Subtype.val) (fun _ _ h ↦ h) hwf⟩
  rw [isWellFoundedTree_iff_no_strictMono_chain] at hwf_sub ⊢
  rintro ⟨f, hf⟩
  have hlen_mono : StrictMono (fun n : ℕ ↦ treeLength r (f n)) :=
    strictMono_nat_of_lt_succ fun n ↦ hr.treeLength_lt_of_rel (hf n)
  have hreach : ∀ i : ℕ, ∃ N : ℕ, m i < treeLength r (f N) := by
    intro i
    refine ⟨m i + 1, ?_⟩
    have hle_id : ∀ n : ℕ, n ≤ treeLength r (f n) := by
      intro n
      induction n with
      | zero => omega
      | succ k ih =>
        have hlt_step : treeLength r (f k) < treeLength r (f (k + 1)) :=
          hlen_mono (Nat.lt_succ_self k)
        omega
    exact lt_of_lt_of_le (Nat.lt_succ_self (m i)) (hle_id (m i + 1))
  choose N hN using hreach
  let g : ℕ → treeSubseq r m := fun i ↦
    ⟨(hr.existsUnique_rel_of_lt_treeLength (f (N i)) (hN i)).choose,
      ⟨i, (hr.existsUnique_rel_of_lt_treeLength (f (N i)) (hN i)).choose_spec.1.2⟩⟩
  refine hwf_sub ⟨g, fun i ↦ ?_⟩
  have hg_rel : ∀ j : ℕ, r (g j).1 (f (N j)) ∧ treeLength r (g j).1 = m j := fun j ↦
    (hr.existsUnique_rel_of_lt_treeLength (f (N j)) (hN j)).choose_spec.1
  have hchain : ∀ a b : ℕ, a ≤ b → f a = f b ∨ r (f a) (f b) := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rcases ih (Nat.le_add_right a k) with heq | hrel
      · exact Or.inr (heq ▸ hf (a + k))
      · exact Or.inr (hr.trans hrel (hf (a + k)))
  let M : ℕ := max (N i) (N (i + 1))
  have h₁ : r (g i).1 (f M) := by
    rcases hchain (N i) M (Nat.le_max_left _ _) with heq | hrel
    · exact heq ▸ (hg_rel i).1
    · exact hr.trans (hg_rel i).1 hrel
  have h₂ : r (g (i + 1)).1 (f M) := by
    rcases hchain (N (i + 1)) M (Nat.le_max_right _ _) with heq | hrel
    · exact heq ▸ (hg_rel (i + 1)).1
    · exact hr.trans (hg_rel (i + 1)).1 hrel
  have hlt_m : m i < m (i + 1) := hm (Nat.lt_succ_self i)
  rcases hr.pred_total h₁ h₂ with heq | hlt_rel | hgt_rel
  · have : m i = m (i + 1) := by rw [← (hg_rel i).2, ← (hg_rel (i + 1)).2, heq]
    omega
  · exact hlt_rel
  · have := hr.treeLength_lt_of_rel hgt_rel
    rw [(hg_rel i).2, (hg_rel (i + 1)).2] at this
    omega

/-- One-step finite-gap bound comparing `treeNodeRank r a.1` at level $m(i)$ against its immediate
successors in `treeSubseq r m` at level $m(i + 1)$. -/
private theorem treeNodeRank_le_subseq_next_level_add {T : Type u} {r : T → T → Prop}
    (hr : IsTree r) (hwf : IsWellFoundedTree r) {m : ℕ → ℕ} (hm : StrictMono m)
    (a : treeSubseq r m) {i : ℕ} (hi : treeLength r a.1 = m i) :
    treeNodeRank r a.1 ≤
      (⨆ b : {b : treeSubseq r m // treeSubseqRel r m a b ∧ treeLength r b.1 = m (i + 1)},
        Order.succ (treeNodeRank r b.1.1)) + ((m (i + 1) - m i - 1 : ℕ) : Ordinal.{u}) := by
  let S : Ordinal.{u} :=
    ⨆ b : {b : treeSubseq r m // treeSubseqRel r m a b ∧ treeLength r b.1 = m (i + 1)},
      Order.succ (treeNodeRank r b.1.1)
  have hstep : ∀ (d : ℕ) (u : T), (a.1 = u ∨ r a.1 u) →
      treeLength r u + (d + 1) = m (i + 1) →
      treeNodeRank r u ≤ S + (d : Ordinal.{u}) := by
    intro d
    induction d with
    | zero =>
      intro u hau hlen
      rw [Nat.cast_zero, add_zero, hr.treeNodeRank_eq_iSup_succ_length hwf u]
      refine Ordinal.iSup_le fun v ↦ ?_
      have hv_len : treeLength r v.1 = m (i + 1) := by omega
      have hav : r a.1 v.1 := by
        rcases hau with rfl | hau'
        · exact v.2.1
        · exact hr.trans hau' v.2.1
      let b : treeSubseq r m := ⟨v.1, ⟨i + 1, hv_len⟩⟩
      exact Ordinal.le_iSup
        (fun x : {x : treeSubseq r m // treeSubseqRel r m a x ∧ treeLength r x.1 = m (i + 1)} ↦
          Order.succ (treeNodeRank r x.1.1))
        ⟨b, hav, hv_len⟩
    | succ d ih =>
      intro u hau hlen
      rw [hr.treeNodeRank_eq_iSup_succ_length hwf u]
      refine Ordinal.iSup_le fun v ↦ ?_
      have hav : a.1 = v.1 ∨ r a.1 v.1 := by
        rcases hau with rfl | hau'
        · exact Or.inr v.2.1
        · exact Or.inr (hr.trans hau' v.2.1)
      have hv_len : treeLength r v.1 + (d + 1) = m (i + 1) := by
        have := v.2.2
        omega
      calc Order.succ (treeNodeRank r v.1)
          ≤ Order.succ (S + (d : Ordinal.{u})) := Order.succ_le_succ (ih v.1 hav hv_len)
        _ = S + ((d + 1 : ℕ) : Ordinal.{u}) := by
            rw [Order.succ_eq_add_one, add_assoc, Nat.cast_add, Nat.cast_one]
  have hlt : m i < m (i + 1) := hm (Nat.lt_succ_self i)
  exact hstep (m (i + 1) - m i - 1) a.1 (Or.inl rfl) (by omega)

/-- Adding an ordinal strictly below $\omega$ to an ordinal $\alpha$ stays strictly below
$\alpha + \omega$. -/
private theorem add_nat_lt_add_omega {α : Ordinal.{u}} (n : ℕ) :
    α + (n : Ordinal.{u}) < α + Ordinal.omega0 :=
  (isNormal_add_right α).strictMono (Ordinal.natCast_lt_omega0 n)

/-- Adding $\mathrm{succ}$ of a finite-offset bound $\alpha + d$ stays below $\alpha + \omega$. -/
private theorem succ_add_nat_lt_add_omega {α : Ordinal.{u}} (d : ℕ) :
    Order.succ (α + (d : Ordinal.{u})) < α + Ordinal.omega0 := by
  rw [Order.succ_eq_add_one, add_assoc, ← Nat.cast_one, ← Nat.cast_add]
  exact (isNormal_add_right α).strictMono (Ordinal.natCast_lt_omega0 (d + 1))

/-- Adding $1$ to $\alpha + a$ equals $\alpha + (a + 1 : \mathbb{N})$. -/
private theorem succ_add_nat_eq {α : Ordinal.{u}} {a b : ℕ} (h : a + 1 = b) :
    Order.succ (α + (a : Ordinal.{u})) = α + (b : Ordinal.{u}) := by
  rw [Order.succ_eq_add_one, add_assoc, ← Nat.cast_one, ← Nat.cast_add, h]

/-- Sharp node-rank comparison between $T$ and $T \upharpoonright m$: for $a \in T \upharpoonright
m$ at level $m(i)$ with $\rho_{T \upharpoonright m}(a) = \omega(\gamma) + n$ ($n \in \mathbb{N}$),
$\rho_T(a) \le \omega(\gamma) + (m(i + n + 1) - m(i) - 1)$. -/
private theorem treeNodeRank_le_omegaPart_subseq_add {T : Type u} {r : T → T → Prop}
    (hr : IsTree r) (hwf : IsWellFoundedTree r) {m : ℕ → ℕ} (hm : StrictMono m)
    (a : treeSubseq r m) :
    ∀ {i n : ℕ}, treeLength r a.1 = m i →
      treeNodeRank (treeSubseqRel r m) a =
        omegaPart (treeNodeRank (treeSubseqRel r m) a) + (n : Ordinal.{u}) →
      treeNodeRank r a.1 ≤
        omegaPart (treeNodeRank (treeSubseqRel r m) a) +
          ((m (i + n + 1) - m i - 1 : ℕ) : Ordinal.{u}) := by
  have hwf_sub : IsWellFoundedTree (treeSubseqRel r m) :=
    (isWellFoundedTree_treeSubseqRel_iff hr hm).mpr hwf
  induction a using hwf_sub.induction with
  | h a ih =>
    intro i n hi hdecomp
    set γ : Ordinal.{u} := treeNodeRank (treeSubseqRel r m) a
    have hstep := treeNodeRank_le_subseq_next_level_add hr hwf hm a hi
    rcases n with _ | k
    · have hS : (⨆ b : {b : treeSubseq r m // treeSubseqRel r m a b ∧
            treeLength r b.1 = m (i + 1)},
          Order.succ (treeNodeRank r b.1.1)) ≤ omegaPart γ := by
        refine Ordinal.iSup_le fun b ↦ ?_
        obtain ⟨nb, hnb⟩ := exists_nat_add_omegaPart (treeNodeRank (treeSubseqRel r m) b.1)
        have hb_bound := ih b.1 b.2.1 b.2.2 hnb
        have hlt_γ : treeNodeRank (treeSubseqRel r m) b.1 < omegaPart γ := by
          have hlt : treeNodeRank (treeSubseqRel r m) b.1 < γ :=
            treeNodeRank_lt_of_rel hwf_sub b.2.1
          simpa [Nat.cast_zero, add_zero] using hlt.trans_eq hdecomp
        have hdiv_lt : treeNodeRank (treeSubseqRel r m) b.1 / Ordinal.omega0 <
            γ / Ordinal.omega0 := by
          rw [omegaPart_def] at hlt_γ
          exact (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hlt_γ
        have hadd_ω : omegaPart (treeNodeRank (treeSubseqRel r m) b.1) + Ordinal.omega0 ≤
            omegaPart γ := by
          rw [omegaPart_def, omegaPart_def, ← Ordinal.mul_succ]
          exact mul_le_mul_right (Order.succ_le_of_lt hdiv_lt) Ordinal.omega0
        have hsucc_lt : Order.succ (treeNodeRank r b.1.1) <
            omegaPart (treeNodeRank (treeSubseqRel r m) b.1) + Ordinal.omega0 :=
          (Order.succ_le_succ hb_bound).trans_lt (succ_add_nat_lt_add_omega _)
        exact hsucc_lt.le.trans hadd_ω
      have hle := (Ordinal.add_le_add_iff_right (m (i + 1) - m i - 1)).mpr hS
      simpa [Nat.add_zero] using hstep.trans hle
    · have hS : (⨆ b : {b : treeSubseq r m // treeSubseqRel r m a b ∧
            treeLength r b.1 = m (i + 1)},
          Order.succ (treeNodeRank r b.1.1)) ≤
            omegaPart γ + ((m (i + 1 + k + 1) - m (i + 1) : ℕ) : Ordinal.{u}) := by
        refine Ordinal.iSup_le fun b ↦ ?_
        obtain ⟨nb, hnb⟩ := exists_nat_add_omegaPart (treeNodeRank (treeSubseqRel r m) b.1)
        have hb_bound := ih b.1 b.2.1 b.2.2 hnb
        have hlt_b : m (i + 1) < m (i + 1 + nb + 1) := hm (by omega)
        have hsub_b : m (i + 1 + nb + 1) - m (i + 1) - 1 + 1 =
            m (i + 1 + nb + 1) - m (i + 1) := by omega
        have hsucc_le : Order.succ (treeNodeRank r b.1.1) ≤
            omegaPart (treeNodeRank (treeSubseqRel r m) b.1) +
              ((m (i + 1 + nb + 1) - m (i + 1) : ℕ) : Ordinal.{u}) :=
          (Order.succ_le_succ hb_bound).trans_eq (succ_add_nat_eq hsub_b)
        have hle_γ : treeNodeRank (treeSubseqRel r m) b.1 ≤ omegaPart γ + (k : Ordinal.{u}) := by
          have hlt0 : treeNodeRank (treeSubseqRel r m) b.1 < γ :=
            treeNodeRank_lt_of_rel hwf_sub b.2.1
          have hlt1 : treeNodeRank (treeSubseqRel r m) b.1 <
              Order.succ (omegaPart γ + (k : Ordinal.{u})) := by
            refine hlt0.trans_eq ?_
            exact hdecomp.trans (succ_add_nat_eq rfl).symm
          exact Order.lt_succ_iff.mp hlt1
        have hω_le : omegaPart (treeNodeRank (treeSubseqRel r m) b.1) ≤ omegaPart γ := by
          have hmono := omegaPart_mono hle_γ
          rwa [omegaPart_add_natCast, omegaPart_omegaPart] at hmono
        rcases hω_le.lt_or_eq with hω_lt | hω_eq
        · have hdiv_lt : treeNodeRank (treeSubseqRel r m) b.1 / Ordinal.omega0 <
              γ / Ordinal.omega0 := by
            rw [omegaPart_def, omegaPart_def] at hω_lt
            exact (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mp hω_lt
          have hadd_ω : omegaPart (treeNodeRank (treeSubseqRel r m) b.1) + Ordinal.omega0 ≤
              omegaPart γ := by
            rw [omegaPart_def, omegaPart_def, ← Ordinal.mul_succ]
            exact mul_le_mul_right (Order.succ_le_of_lt hdiv_lt) Ordinal.omega0
          have hlt_ω : omegaPart (treeNodeRank (treeSubseqRel r m) b.1) +
              ((m (i + 1 + nb + 1) - m (i + 1) : ℕ) : Ordinal.{u}) <
              omegaPart (treeNodeRank (treeSubseqRel r m) b.1) + Ordinal.omega0 :=
            add_nat_lt_add_omega _
          exact ((hsucc_le.trans hlt_ω.le).trans hadd_ω).trans le_self_add
        · have hnb_le : nb ≤ k := by
            rw [hnb, hω_eq, add_le_add_iff_left, Nat.cast_le] at hle_γ
            exact hle_γ
          have hm_le : m (i + 1 + nb + 1) - m (i + 1) ≤ m (i + 1 + k + 1) - m (i + 1) :=
            Nat.sub_le_sub_right (hm.monotone (by omega)) _
          rw [hω_eq] at hsucc_le
          exact hsucc_le.trans ((add_le_add_iff_left _).mpr (Nat.cast_le.mpr hm_le))
      have hle := (Ordinal.add_le_add_iff_right (m (i + 1) - m i - 1)).mpr hS
      have hmi1 : m i < m (i + 1) := hm (Nat.lt_succ_self i)
      have hmik : m (i + 1) ≤ m (i + 1 + k + 1) := hm.monotone (by omega)
      have harith : (m (i + 1 + k + 1) - m (i + 1)) + (m (i + 1) - m i - 1) =
          m (i + (k + 1) + 1) - m i - 1 := by
        have h1 : i + 1 + k + 1 = i + (k + 1) + 1 := by omega
        rw [h1] at hmik ⊢
        omega
      calc treeNodeRank r a.1
          ≤ (omegaPart γ + ((m (i + 1 + k + 1) - m (i + 1) : ℕ) : Ordinal.{u})) +
              ((m (i + 1) - m i - 1 : ℕ) : Ordinal.{u}) := hstep.trans hle
        _ = omegaPart γ + ((m (i + (k + 1) + 1) - m i - 1 : ℕ) : Ordinal.{u}) := by
            rw [add_assoc, ← Nat.cast_add, harith]

/-- Restricting a well-founded tree $(T, r)$ to a strictly increasing level sequence $m$ with
$m(0) = 0$ preserves upper bounds of the form $\omega \cdot \beta$:
$\rho(T \upharpoonright m) \le \omega \cdot \beta \iff \rho(T) \le \omega \cdot \beta$. -/
theorem treeRank_treeSubseq_le_omega_mul_iff {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    (hwf : IsWellFoundedTree r) {m : ℕ → ℕ} (hm0 : m 0 = 0) (hm : StrictMono m)
    {β : Ordinal.{u}} :
    treeRank (treeSubseqRel r m) ≤ Ordinal.omega0 * β ↔
      treeRank r ≤ Ordinal.omega0 * β := by
  have hwf_sub : IsWellFoundedTree (treeSubseqRel r m) :=
    (isWellFoundedTree_treeSubseqRel_iff hr hm).mpr hwf
  refine ⟨fun hsub ↦ ?_, fun hfull ↦
    (treeRank_le_of_orderPreserving (φ := Subtype.val) (fun _ _ h ↦ h) hwf).trans hfull⟩
  rcases eq_or_ne β 0 with rfl | hβ0
  · rw [mul_zero] at hsub ⊢
    have hemp_sub : IsEmpty (treeSubseq r m) :=
      (treeRank_eq_zero_iff hwf_sub).mp (le_bot_iff.mp hsub)
    have hemp_T : IsEmpty T := by
      refine ⟨fun s ↦ ?_⟩
      rcases hr.eq_or_exists_level_zero_rel s with h0 | ⟨s₀, hs₀0, -⟩
      · exact hemp_sub.false ⟨s, ⟨0, h0.trans hm0.symm⟩⟩
      · exact hemp_sub.false ⟨s₀, ⟨0, hs₀0.trans hm0.symm⟩⟩
    exact ((treeRank_eq_zero_iff hwf).mpr hemp_T).le
  · rw [hr.treeRank_eq_iSup_level_zero hwf]
    refine Ordinal.iSup_le fun s ↦ ?_
    let a : treeSubseq r m := ⟨s.1, ⟨0, s.2.trans hm0.symm⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_add_omegaPart (treeNodeRank (treeSubseqRel r m) a)
    have ha_bound := treeNodeRank_le_omegaPart_subseq_add hr hwf hm a (s.2.trans hm0.symm) hn
    have hγ_lt : treeNodeRank (treeSubseqRel r m) a < Ordinal.omega0 * β :=
      (treeNodeRank_lt_treeRank hwf_sub a).trans_le hsub
    have hdiv_lt : treeNodeRank (treeSubseqRel r m) a / Ordinal.omega0 < β :=
      (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hγ_lt
    have hadd_ω : omegaPart (treeNodeRank (treeSubseqRel r m) a) + Ordinal.omega0 ≤
        Ordinal.omega0 * β := by
      rw [omegaPart_def, ← Ordinal.mul_succ]
      exact mul_le_mul_right (Order.succ_le_of_lt hdiv_lt) Ordinal.omega0
    have hsucc_lt : Order.succ (treeNodeRank r s.1) <
        omegaPart (treeNodeRank (treeSubseqRel r m) a) + Ordinal.omega0 :=
      (Order.succ_le_succ ha_bound).trans_lt (succ_add_nat_lt_add_omega _)
    exact hsucc_lt.le.trans hadd_ω

/-- Restricting a well-founded tree $(T, r)$ to a strictly increasing level sequence $m$ with
$m(0) = 0$ preserves strict upper bounds of the form $\omega \cdot \mathrm{succ}(\alpha)$:
$\rho(T \upharpoonright m) < \omega \cdot \mathrm{succ}(\alpha) \iff
\rho(T) < \omega \cdot \mathrm{succ}(\alpha)$. -/
theorem treeRank_treeSubseq_lt_omega_mul_succ_iff {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    (hwf : IsWellFoundedTree r) {m : ℕ → ℕ} (hm0 : m 0 = 0) (hm : StrictMono m)
    {α : Ordinal.{u}} :
    treeRank (treeSubseqRel r m) < Ordinal.omega0 * Order.succ α ↔
      treeRank r < Ordinal.omega0 * Order.succ α := by
  have hwf_sub : IsWellFoundedTree (treeSubseqRel r m) :=
    (isWellFoundedTree_treeSubseqRel_iff hr hm).mpr hwf
  refine ⟨fun hlt ↦ ?_, fun hlt ↦
    (treeRank_le_of_orderPreserving (φ := Subtype.val) (fun _ _ h ↦ h) hwf).trans_lt hlt⟩
  rw [Ordinal.mul_succ] at hlt ⊢
  obtain ⟨d, hd_lt, hd_le⟩ := (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).mp hlt
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hd_lt
  have hbound : treeRank r ≤ Ordinal.omega0 * α + (m k : Ordinal.{u}) := by
    rw [hr.treeRank_eq_iSup_level_zero hwf]
    refine Ordinal.iSup_le fun s ↦ ?_
    let a : treeSubseq r m := ⟨s.1, ⟨0, s.2.trans hm0.symm⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_add_omegaPart (treeNodeRank (treeSubseqRel r m) a)
    have ha_bound := treeNodeRank_le_omegaPart_subseq_add hr hwf hm a (s.2.trans hm0.symm) hn
    have hγ_lt : treeNodeRank (treeSubseqRel r m) a < Ordinal.omega0 * α + (k : Ordinal.{u}) :=
      (treeNodeRank_lt_treeRank hwf_sub a).trans_le hd_le
    have hω_le : omegaPart (treeNodeRank (treeSubseqRel r m) a) ≤ Ordinal.omega0 * α := by
      have hmono := omegaPart_mono hγ_lt.le
      rw [omegaPart_add_natCast, omegaPart_def (Ordinal.omega0 * α),
        Ordinal.mul_div_cancel α Ordinal.omega0_ne_zero] at hmono
      exact hmono
    have hm_pos : 0 < m (0 + n + 1) := by
      rw [← hm0]
      exact hm (by omega)
    have hsub_n : m (0 + n + 1) - m 0 - 1 + 1 = m (0 + n + 1) := by omega
    have hsucc_le : Order.succ (treeNodeRank r s.1) ≤
        omegaPart (treeNodeRank (treeSubseqRel r m) a) + (m (0 + n + 1) : Ordinal.{u}) :=
      (Order.succ_le_succ ha_bound).trans_eq (succ_add_nat_eq hsub_n)
    rcases hω_le.lt_or_eq with hω_lt | hω_eq
    · have hdiv_lt : treeNodeRank (treeSubseqRel r m) a / Ordinal.omega0 < α := by
        rw [omegaPart_def] at hω_lt
        exact (mul_lt_mul_iff_right₀ Ordinal.omega0_pos).mp hω_lt
      have hadd_ω : omegaPart (treeNodeRank (treeSubseqRel r m) a) + Ordinal.omega0 ≤
          Ordinal.omega0 * α := by
        rw [omegaPart_def, ← Ordinal.mul_succ]
        exact mul_le_mul_right (Order.succ_le_of_lt hdiv_lt) Ordinal.omega0
      have hlt_ω : omegaPart (treeNodeRank (treeSubseqRel r m) a) +
          (m (0 + n + 1) : Ordinal.{u}) <
          omegaPart (treeNodeRank (treeSubseqRel r m) a) + Ordinal.omega0 :=
        add_nat_lt_add_omega _
      exact ((hsucc_le.trans hlt_ω.le).trans hadd_ω).trans le_self_add
    · have hn_lt : n < k := by
        rw [hn, hω_eq, add_lt_add_iff_left, Nat.cast_lt] at hγ_lt
        exact hγ_lt
      have hmn_le : m (0 + n + 1) ≤ m k := hm.monotone (by omega)
      rw [hω_eq] at hsucc_le
      exact hsucc_le.trans ((add_le_add_iff_left _).mpr (Nat.cast_le.mpr hmn_le))
  exact hbound.trans_lt (add_nat_lt_add_omega (m k))

/-- Restricting a well-founded tree $(T, r)$ to a strictly increasing level sequence $m$ with
$m(0) = 0$ preserves the limit part $\omega(\rho(T))$ of the tree rank. -/
theorem omegaPart_treeRank_treeSubseq_eq {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    (hwf : IsWellFoundedTree r) {m : ℕ → ℕ} (hm0 : m 0 = 0) (hm : StrictMono m) :
    omegaPart (treeRank (treeSubseqRel r m)) = omegaPart (treeRank r) := by
  apply le_antisymm
  · exact omegaPart_mono (treeRank_le_of_orderPreserving (φ := Subtype.val) (fun _ _ h ↦ h) hwf)
  · rw [omegaPart_def (treeRank (treeSubseqRel r m)), omegaPart_le_omega_mul_iff,
      ← treeRank_treeSubseq_lt_omega_mul_succ_iff hr hwf hm0 hm]
    exact Ordinal.lt_mul_succ_div _ Ordinal.omega0_ne_zero

/-- Restricting a well-founded tree $(T, r)$ to a strictly increasing level sequence $m$ with
$m(0) = 0$ preserves whether the tree rank is a limit ordinal. -/
theorem isSuccLimit_treeRank_treeSubseq_iff {T : Type u} {r : T → T → Prop} (hr : IsTree r)
    (hwf : IsWellFoundedTree r) {m : ℕ → ℕ} (hm0 : m 0 = 0) (hm : StrictMono m) :
    Order.IsSuccLimit (treeRank (treeSubseqRel r m)) ↔ Order.IsSuccLimit (treeRank r) := by
  have hle_rank : treeRank (treeSubseqRel r m) ≤ treeRank r :=
    treeRank_le_of_orderPreserving (φ := Subtype.val) (fun _ _ h ↦ h) hwf
  have hω_eq := omegaPart_treeRank_treeSubseq_eq hr hwf hm0 hm
  rw [isSuccLimit_iff_pos_and_eq_omegaPart, isSuccLimit_iff_pos_and_eq_omegaPart]
  refine ⟨fun ⟨hpos, heq⟩ ↦ ?_, fun ⟨hpos, heq⟩ ↦ ?_⟩
  · refine ⟨hpos.trans_le hle_rank, le_antisymm ?_ (omegaPart_le _)⟩
    rw [← hω_eq, omegaPart_def, ← treeRank_treeSubseq_le_omega_mul_iff hr hwf hm0 hm,
      ← omegaPart_def, ← heq]
  · have h_eq_full : treeRank (treeSubseqRel r m) = treeRank r := by
      refine le_antisymm hle_rank ?_
      calc treeRank r = omegaPart (treeRank r) := heq
        _ = omegaPart (treeRank (treeSubseqRel r m)) := hω_eq.symm
        _ ≤ treeRank (treeSubseqRel r m) := omegaPart_le _
    rw [h_eq_full]
    exact ⟨hpos, heq⟩

/-- Every countable well-founded tree has ordinal rank strictly below $\omega_1$. -/
theorem treeRank_lt_omega_one {T : Type u} [Countable T] {r : T → T → Prop}
    (hwf : IsWellFoundedTree r) :
    treeRank r < Cardinal.ord (Cardinal.aleph 1) := by
  rw [Cardinal.ord_aleph]
  have hnode : ∀ s : T, treeNodeRank r s < Ordinal.omega 1 := by
    intro s
    induction s using hwf.induction with
    | h s ih =>
      rw [treeNodeRank_eq hwf s]
      exact Ordinal.iSup_lt_omega_one fun t ↦
        (Cardinal.isSuccLimit_omega 1).succ_lt (ih t.1 t.2)
  rw [treeRank_eq hwf]
  exact Ordinal.iSup_lt_omega_one fun s ↦
    (Cardinal.isSuccLimit_omega 1).succ_lt (hnode s)

end Trees

end Papers.arxiv_2605_24379
