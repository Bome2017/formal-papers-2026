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

public import Papers.arxiv_2605_24379.TreeRank

/-!
# Orbit Trees of Decreasing Equivalence Relation Sequences

This module formalizes the orbit tree $T_{\mathcal{E}}^X$ of nonsingleton equivalence classes of
a decreasing sequence $\mathcal{E} = (E_n)_{n \in \mathbb{N}}$ of equivalence relations, the
augmented orbit tree $(T_{\mathcal{E}}^X)^+$ with singleton $E_0$-classes adjoined at level $0$,
countability over countable spaces, tree structure and level characterization, and induced Lipschitz
order-preserving maps, embeddings, and isomorphisms from injective uniform homomorphisms and
reductions in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2605_24379.IsNonsingletonEquivClass`, `Papers.arxiv_2605_24379.OrbitTree`,
  `Papers.arxiv_2605_24379.OrbitTreeRel`, `Papers.arxiv_2605_24379.orbitTreeNodeRankOrZero`,
  `Papers.arxiv_2605_24379.isTree_orbitTreeRel`,
  `Papers.arxiv_2605_24379.treeLength_orbitTreeRel`.
- `Papers.arxiv_2605_24379.OrbitTreePlus`, `Papers.arxiv_2605_24379.OrbitTreePlusRel`,
  `Papers.arxiv_2605_24379.orbitTreeToPlus`,
  `Papers.arxiv_2605_24379.isWellFoundedTree_orbitTreePlusRel_iff`,
  `Papers.arxiv_2605_24379.treeRank_orbitTreePlusRel_eq_of_nonempty`,
  `Papers.arxiv_2605_24379.treeRank_orbitTreePlusRel_le_one_of_isEmpty`.
- `Papers.arxiv_2605_24379.orbitTreeMap`,
  `Papers.arxiv_2605_24379.isTreeLipschitz_orbitTreeMap`,
  `Papers.arxiv_2605_24379.isTreeEmbedding_orbitTreeMap_of_uniform_reduction`,
  `Papers.arxiv_2605_24379.exists_treeIso_orbitTree_of_bijective_uniform_reduction`.

## Source correspondence

- `manuV1.tex`, Section 2 (lines 328–353): orbit trees
  $T_{\mathcal{E}}^X$ and Proposition 2.3 (induced Lipschitz maps, embeddings, and isomorphisms).
- `manuV1.tex`, Section 6 (lines 1310–1316): augmented orbit trees
  $(T_{\mathcal{E}}^X)^+$ with singleton $E_0$-orbits adjoined at level $0$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_24379

open Cardinal Function Order Ordinal Set

section OrbitTrees

universe u v

/-- A subset $C \subseteq X$ is a nonsingleton $S$-equivalence class if $C = [x]_S$ for some
$x \in X$ and $C$ contains at least two distinct elements (`C.Nontrivial`). -/
def IsNonsingletonEquivClass {X : Type u} (S : Setoid X) (C : Set X) : Prop :=
  (∃ x : X, C = equivClass S x) ∧ C.Nontrivial

/-- Unfolding characterization for `IsNonsingletonEquivClass`. -/
@[grind =]
theorem isNonsingletonEquivClass_iff {X : Type u} {S : Setoid X} {C : Set X} :
    IsNonsingletonEquivClass S C ↔ (∃ x : X, C = equivClass S x) ∧ C.Nontrivial :=
  Iff.rfl

/-- An equivalence class $[x]_S$ is nonsingleton if and only if there exists $y \ne x$ with
$S(x, y)$. -/
theorem isNonsingletonEquivClass_equivClass_iff {X : Type u} {S : Setoid X} {x : X} :
    IsNonsingletonEquivClass S (equivClass S x) ↔ ∃ y : X, y ≠ x ∧ S x y := by
  refine ⟨fun ⟨_, hnt⟩ ↦ ?_, fun ⟨y, hyx, hxy⟩ ↦ ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
    exact ⟨y, hyx, hy⟩
  · exact ⟨⟨x, rfl⟩, ⟨x, self_mem_equivClass S x, y, hxy, hyx.symm⟩⟩

/-- Any member of an equivalence class generates the same class. -/
theorem eq_equivClass_of_mem {X : Type u} {S : Setoid X} {C : Set X}
    (hC : ∃ x : X, C = equivClass S x) {z : X} (hz : z ∈ C) :
    C = equivClass S z := by
  obtain ⟨x, rfl⟩ := hC
  exact equivClass_eq_iff.mpr hz

/-- The orbit tree $T_{\mathcal{E}}^X = \{(n, C) \mid n \in \mathbb{N} \land C \text{ is a
nonsingleton } E_n\text{-class}\}$ of a sequence $E : \mathbb{N} \to \mathrm{Setoid}\;X$. -/
def OrbitTree {X : Type u} (E : ℕ → Setoid X) : Type u :=
  { p : ℕ × Set X // IsNonsingletonEquivClass (E p.1) p.2 }

/-- The tree order $(n, C) < (m, D) \iff n < m \land D \subseteq C$ on `OrbitTree E`. -/
def OrbitTreeRel {X : Type u} {E : ℕ → Setoid X} (a b : OrbitTree E) : Prop :=
  a.val.1 < b.val.1 ∧ b.val.2 ⊆ a.val.2

/-- Unfolding characterization for `OrbitTreeRel`. -/
@[simp, grind =]
theorem orbitTreeRel_iff {X : Type u} {E : ℕ → Setoid X} {a b : OrbitTree E} :
    OrbitTreeRel a b ↔ a.val.1 < b.val.1 ∧ b.val.2 ⊆ a.val.2 :=
  Iff.rfl

/-- Totalized node rank on $(n, C)$ in `OrbitTree E`: equals `treeNodeRank OrbitTreeRel` when $C$
is a nonsingleton $E_n$-class, and $0$ otherwise. -/
noncomputable def orbitTreeNodeRankOrZero {X : Type u} (E : ℕ → Setoid X) (n : ℕ) (C : Set X) :
    Ordinal.{u} := by
  classical exact
    if h : IsNonsingletonEquivClass (E n) C then treeNodeRank OrbitTreeRel ⟨(n, C), h⟩ else 0

/-- When $C$ is a nonsingleton $E_n$-class, `orbitTreeNodeRankOrZero` equals its `OrbitTree` node
rank. -/
@[simp, grind =]
theorem orbitTreeNodeRankOrZero_of_isNonsingleton {X : Type u} {E : ℕ → Setoid X} {n : ℕ}
    {C : Set X} (h : IsNonsingletonEquivClass (E n) C) :
    orbitTreeNodeRankOrZero E n C = treeNodeRank OrbitTreeRel ⟨(n, C), h⟩ := by
  classical
  change (if hc : IsNonsingletonEquivClass (E n) C then
    treeNodeRank OrbitTreeRel ⟨(n, C), hc⟩ else 0) = _
  rw [dite_eq_left]

/-- When $C$ is not a nonsingleton $E_n$-class, `orbitTreeNodeRankOrZero` vanishes. -/
@[simp, grind =]
theorem orbitTreeNodeRankOrZero_of_not_isNonsingleton {X : Type u} {E : ℕ → Setoid X} {n : ℕ}
    {C : Set X} (h : ¬ IsNonsingletonEquivClass (E n) C) :
    orbitTreeNodeRankOrZero E n C = 0 := by
  classical
  change (if hc : IsNonsingletonEquivClass (E n) C then
    treeNodeRank OrbitTreeRel ⟨(n, C), hc⟩ else 0) = 0
  rw [dite_eq_right]
  intro hc
  exact False.elim (h hc)

/-- Over a countable space $X$, `OrbitTree E` is countable. -/
instance countable_orbitTree {X : Type u} [Countable X] (E : ℕ → Setoid X) :
    Countable (OrbitTree E) := by
  classical
  let rep : OrbitTree E → ℕ × X := fun a ↦ (a.val.1, a.2.2.nonempty.some)
  refine Function.Injective.countable (f := rep) fun a b heq ↦ ?_
  have hn : a.val.1 = b.val.1 := (Prod.ext_iff.mp heq).1
  have hx : a.2.2.nonempty.some = b.2.2.nonempty.some := (Prod.ext_iff.mp heq).2
  have ha_eq : a.val.2 = equivClass (E a.val.1) a.2.2.nonempty.some :=
    eq_equivClass_of_mem a.2.1 a.2.2.nonempty.some_mem
  have hb_eq : b.val.2 = equivClass (E b.val.1) b.2.2.nonempty.some :=
    eq_equivClass_of_mem b.2.1 b.2.2.nonempty.some_mem
  have hval : a.val.2 = b.val.2 := by
    rw [ha_eq, hb_eq]
    exact congrArg₂ (fun n x ↦ equivClass (E n) x) hn hx
  exact Subtype.ext (Prod.ext hn hval)

/-- For an antitone sequence $E$ of equivalence relations, `OrbitTreeRel` makes `OrbitTree E` an
upward-growing tree. -/
theorem isTree_orbitTreeRel {X : Type u} {E : ℕ → Setoid X} (hE : Antitone E) :
    IsTree (OrbitTreeRel (E := E)) where
  irrefl a h := Nat.lt_irrefl a.val.1 h.1
  trans _ _ _ h₁ h₂ := ⟨Nat.lt_trans h₁.1 h₂.1, Subset.trans h₂.2 h₁.2⟩
  pred_finite a := by
    classical
    obtain ⟨z, hz⟩ := a.2.2.nonempty
    let f : Fin a.val.1 → Set X := fun k ↦ equivClass (E k.1) z
    have hsub : {b : OrbitTree E | OrbitTreeRel b a} ⊆
        Subtype.val ⁻¹' ((fun k : Fin a.val.1 ↦ (k.1, f k)) '' Set.univ) := by
      intro b hb
      refine ⟨⟨b.val.1, hb.1⟩, Set.mem_univ _, Prod.ext rfl ?_⟩
      exact (eq_equivClass_of_mem b.2.1 (hb.2 hz)).symm
    exact ((Set.finite_univ.image _).preimage Subtype.val_injective.injOn).subset hsub
  pred_total a b c hba hca := by
    obtain ⟨z, hz⟩ := a.2.2.nonempty
    have hb_eq : b.val.2 = equivClass (E b.val.1) z := eq_equivClass_of_mem b.2.1 (hba.2 hz)
    have hc_eq : c.val.2 = equivClass (E c.val.1) z := eq_equivClass_of_mem c.2.1 (hca.2 hz)
    rcases lt_trichotomy b.val.1 c.val.1 with hlt | heq | hgt
    · refine Or.inr (Or.inl ⟨hlt, ?_⟩)
      rw [hb_eq, hc_eq]
      exact equivClass_mono (hE hlt.le) z
    · refine Or.inl (Subtype.ext (Prod.ext heq ?_))
      rw [hb_eq, hc_eq, heq]
    · refine Or.inr (Or.inr ⟨hgt, ?_⟩)
      rw [hb_eq, hc_eq]
      exact equivClass_mono (hE hgt.le) z

/-- In `OrbitTree E` for an antitone sequence $E$, the tree length of a node $(n, C)$ is $n$. -/
@[simp, grind =]
theorem treeLength_orbitTreeRel {X : Type u} {E : ℕ → Setoid X} (hE : Antitone E)
    (a : OrbitTree E) :
    treeLength OrbitTreeRel a = a.val.1 := by
  classical
  have hr := isTree_orbitTreeRel hE
  have hfin := hr.pred_finite a
  let P : Finset (OrbitTree E) := hfin.toFinset
  have hcard : treeLength OrbitTreeRel a = P.card := Set.ncard_eq_toFinset_card _ hfin
  obtain ⟨z, hz⟩ := a.2.2.nonempty
  have hinj : Set.InjOn (fun b : OrbitTree E ↦ b.val.1) (P : Set (OrbitTree E)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h₁ : OrbitTreeRel b₁ a := (Set.Finite.mem_toFinset hfin).mp hb₁
    have h₂ : OrbitTreeRel b₂ a := (Set.Finite.mem_toFinset hfin).mp hb₂
    refine Subtype.ext (Prod.ext heq ?_)
    dsimp only at heq
    rw [eq_equivClass_of_mem b₁.2.1 (h₁.2 hz), eq_equivClass_of_mem b₂.2.1 (h₂.2 hz), heq]
  have himg : P.image (fun b : OrbitTree E ↦ b.val.1) = Finset.range a.val.1 := by
    ext k
    simp only [Finset.mem_image, Finset.mem_range]
    refine ⟨?_, fun hk ↦ ?_⟩
    · rintro ⟨b, hb, rfl⟩
      exact ((Set.Finite.mem_toFinset hfin).mp hb).1
    · have hsub : a.val.2 ⊆ equivClass (E k) z := by
        rw [eq_equivClass_of_mem a.2.1 hz]
        exact equivClass_mono (hE hk.le) z
      have hnt : (equivClass (E k) z).Nontrivial := a.2.2.mono hsub
      let b : OrbitTree E := ⟨(k, equivClass (E k) z), ⟨⟨z, rfl⟩, hnt⟩⟩
      exact ⟨b, (Set.Finite.mem_toFinset hfin).mpr ⟨hk, hsub⟩, rfl⟩
  rw [hcard, ← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

/-- The augmented orbit tree $(T_{\mathcal{E}}^X)^+ = T_{\mathcal{E}}^X \cup \{(0, [x]_{E_0}) \mid
x \in X\}$ obtained by adjoining all singleton $E_0$-classes at level $0$. -/
def OrbitTreePlus {X : Type u} (E : ℕ → Setoid X) : Type u :=
  { p : ℕ × Set X //
      IsNonsingletonEquivClass (E p.1) p.2 ∨ (p.1 = 0 ∧ ∃ x : X, p.2 = equivClass (E 0) x) }

/-- The tree order $(n, C) < (m, D) \iff n < m \land D \subseteq C$ on `OrbitTreePlus E`. -/
def OrbitTreePlusRel {X : Type u} {E : ℕ → Setoid X} (a b : OrbitTreePlus E) : Prop :=
  a.val.1 < b.val.1 ∧ b.val.2 ⊆ a.val.2

/-- Unfolding characterization for `OrbitTreePlusRel`. -/
@[simp, grind =]
theorem orbitTreePlusRel_iff {X : Type u} {E : ℕ → Setoid X} {a b : OrbitTreePlus E} :
    OrbitTreePlusRel a b ↔ a.val.1 < b.val.1 ∧ b.val.2 ⊆ a.val.2 :=
  Iff.rfl

/-- Every node $(n, C)$ in `OrbitTreePlus E` is a nonempty $E_n$-equivalence class. -/
private theorem orbitTreePlus_isEquivClass_and_nonempty {X : Type u} {E : ℕ → Setoid X}
    (a : OrbitTreePlus E) :
    (∃ x : X, a.val.2 = equivClass (E a.val.1) x) ∧ a.val.2.Nonempty := by
  rcases a.2 with ⟨hC, hnt⟩ | ⟨hn0, x, hx⟩
  · exact ⟨hC, hnt.nonempty⟩
  · refine ⟨⟨x, ?_⟩, ?_⟩
    · rw [hn0]
      exact hx
    · rw [hx]
      exact equivClass_nonempty (E 0) x

/-- Any node of `OrbitTreePlus E` that has a strict successor in `OrbitTreePlus E` is a
nonsingleton class and therefore comes from `OrbitTree E`. -/
private theorem orbitTreePlus_isNonsingleton_of_rel {X : Type u} {E : ℕ → Setoid X}
    {a b : OrbitTreePlus E} (hab : OrbitTreePlusRel a b) :
    IsNonsingletonEquivClass (E a.val.1) a.val.2 := by
  have hb : IsNonsingletonEquivClass (E b.val.1) b.val.2 := by
    rcases b.2 with hb' | ⟨hb0, -⟩
    · exact hb'
    · have hlt : a.val.1 < b.val.1 := hab.1
      omega
  exact ⟨(orbitTreePlus_isEquivClass_and_nonempty a).1, hb.2.mono hab.2⟩

/-- Canonical inclusion of `OrbitTree E` into `OrbitTreePlus E`. -/
def orbitTreeToPlus {X : Type u} (E : ℕ → Setoid X) (a : OrbitTree E) : OrbitTreePlus E :=
  ⟨a.val, Or.inl a.2⟩

/-- `orbitTreeToPlus E` is a tree embedding from `OrbitTree E` into `OrbitTreePlus E`. -/
theorem isTreeEmbedding_orbitTreeToPlus {X : Type u} (E : ℕ → Setoid X) :
    IsTreeEmbedding (OrbitTreeRel (E := E)) (OrbitTreePlusRel (E := E)) (orbitTreeToPlus E) :=
  ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun u : OrbitTreePlus E ↦ u.val) h), fun _ _ ↦ Iff.rfl⟩

/-- For an antitone sequence $E$, `OrbitTreePlusRel` makes `OrbitTreePlus E` an upward-growing
tree. -/
theorem isTree_orbitTreePlusRel {X : Type u} {E : ℕ → Setoid X} (hE : Antitone E) :
    IsTree (OrbitTreePlusRel (E := E)) where
  irrefl a h := Nat.lt_irrefl a.val.1 h.1
  trans _ _ _ h₁ h₂ := ⟨Nat.lt_trans h₁.1 h₂.1, Subset.trans h₂.2 h₁.2⟩
  pred_finite a := by
    classical
    obtain ⟨_, z, hz⟩ := orbitTreePlus_isEquivClass_and_nonempty a
    let f : Fin a.val.1 → Set X := fun k ↦ equivClass (E k.1) z
    have hsub : {b : OrbitTreePlus E | OrbitTreePlusRel b a} ⊆
        Subtype.val ⁻¹' ((fun k : Fin a.val.1 ↦ (k.1, f k)) '' Set.univ) := by
      intro b hb
      have hbC := (orbitTreePlus_isEquivClass_and_nonempty b).1
      refine ⟨⟨b.val.1, hb.1⟩, Set.mem_univ _, Prod.ext rfl ?_⟩
      exact (eq_equivClass_of_mem hbC (hb.2 hz)).symm
    exact ((Set.finite_univ.image _).preimage Subtype.val_injective.injOn).subset hsub
  pred_total a b c hba hca := by
    obtain ⟨_, z, hz⟩ := orbitTreePlus_isEquivClass_and_nonempty a
    have hb_eq : b.val.2 = equivClass (E b.val.1) z :=
      eq_equivClass_of_mem (orbitTreePlus_isEquivClass_and_nonempty b).1 (hba.2 hz)
    have hc_eq : c.val.2 = equivClass (E c.val.1) z :=
      eq_equivClass_of_mem (orbitTreePlus_isEquivClass_and_nonempty c).1 (hca.2 hz)
    rcases lt_trichotomy b.val.1 c.val.1 with hlt | heq | hgt
    · refine Or.inr (Or.inl ⟨hlt, ?_⟩)
      rw [hb_eq, hc_eq]
      exact equivClass_mono (hE hlt.le) z
    · refine Or.inl (Subtype.ext (Prod.ext heq ?_))
      rw [hb_eq, hc_eq, heq]
    · refine Or.inr (Or.inr ⟨hgt, ?_⟩)
      rw [hb_eq, hc_eq]
      exact equivClass_mono (hE hgt.le) z

/-- `OrbitTreePlus E` is well-founded if and only if `OrbitTree E` is well-founded. -/
@[simp, grind =]
theorem isWellFoundedTree_orbitTreePlusRel_iff {X : Type u} {E : ℕ → Setoid X} :
    IsWellFoundedTree (OrbitTreePlusRel (E := E)) ↔ IsWellFoundedTree (OrbitTreeRel (E := E)) := by
  refine ⟨fun hwf ↦ (isTreeEmbedding_orbitTreeToPlus E).isTreeOrderPreserving.isWellFoundedTree hwf,
    fun hwf ↦ ?_⟩
  rw [isWellFoundedTree_iff_no_strictMono_chain] at hwf ⊢
  rintro ⟨f, hf⟩
  have hns : ∀ n : ℕ, IsNonsingletonEquivClass (E (f n).val.1) (f n).val.2 :=
    fun n ↦ orbitTreePlus_isNonsingleton_of_rel (hf n)
  exact hwf ⟨fun n ↦ ⟨(f n).val, hns n⟩, fun n ↦ hf n⟩

/-- Node rank of `orbitTreeToPlus E a` in `OrbitTreePlus E` agrees with `treeNodeRank` in
`OrbitTree E`. -/
theorem treeNodeRank_orbitTreeToPlus {X : Type u} {E : ℕ → Setoid X}
    (hwf : IsWellFoundedTree (OrbitTreeRel (E := E))) (a : OrbitTree E) :
    treeNodeRank OrbitTreePlusRel (orbitTreeToPlus E a) = treeNodeRank OrbitTreeRel a := by
  have hwf_plus : IsWellFoundedTree (OrbitTreePlusRel (E := E)) :=
    isWellFoundedTree_orbitTreePlusRel_iff.mpr hwf
  induction a using hwf.induction with
  | h a ih =>
    rw [treeNodeRank_eq hwf_plus (orbitTreeToPlus E a), treeNodeRank_eq hwf a]
    refine le_antisymm (Ordinal.iSup_le fun b ↦ ?_) (Ordinal.iSup_le fun c ↦ ?_)
    · have hb_ns : IsNonsingletonEquivClass (E b.1.val.1) b.1.val.2 := by
        rcases b.1.2 with hns | ⟨hb0, -⟩
        · exact hns
        · have : a.val.1 < b.1.val.1 := b.2.1
          omega
      let b₀ : OrbitTree E := ⟨b.1.val, hb_ns⟩
      have hbeq : b.1 = orbitTreeToPlus E b₀ := rfl
      have hrel : OrbitTreeRel a b₀ := b.2
      rw [hbeq, ih b₀ hrel]
      exact Ordinal.le_iSup
        (fun c : {c : OrbitTree E // OrbitTreeRel a c} ↦ Order.succ (treeNodeRank OrbitTreeRel c.1))
        ⟨b₀, hrel⟩
    · rw [← ih c.1 c.2]
      exact Ordinal.le_iSup
        (fun b : {b : OrbitTreePlus E // OrbitTreePlusRel (orbitTreeToPlus E a) b} ↦
          Order.succ (treeNodeRank OrbitTreePlusRel b.1))
        ⟨orbitTreeToPlus E c.1, c.2⟩

/-- When `OrbitTree E` is nonempty, adjoining singleton $E_0$-orbits does not change `treeRank`:
$\rho((T_{\mathcal{E}}^X)^+) = \rho(T_{\mathcal{E}}^X)$. -/
theorem treeRank_orbitTreePlusRel_eq_of_nonempty {X : Type u} {E : ℕ → Setoid X}
    (h : Nonempty (OrbitTree E)) :
    treeRank (OrbitTreePlusRel (E := E)) = treeRank (OrbitTreeRel (E := E)) := by
  by_cases hwf : IsWellFoundedTree (OrbitTreeRel (E := E))
  · have hwf_plus : IsWellFoundedTree (OrbitTreePlusRel (E := E)) :=
      isWellFoundedTree_orbitTreePlusRel_iff.mpr hwf
    apply le_antisymm
    · rw [treeRank_eq hwf_plus]
      refine Ordinal.iSup_le fun a ↦ ?_
      by_cases ha_ns : IsNonsingletonEquivClass (E a.val.1) a.val.2
      · let a₀ : OrbitTree E := ⟨a.val, ha_ns⟩
        have ha_eq : a = orbitTreeToPlus E a₀ := rfl
        rw [ha_eq, treeNodeRank_orbitTreeToPlus hwf a₀, treeRank_eq hwf]
        exact Ordinal.le_iSup (fun x : OrbitTree E ↦ Order.succ (treeNodeRank OrbitTreeRel x)) a₀
      · have ha0 : treeNodeRank OrbitTreePlusRel a = 0 :=
          (treeNodeRank_eq_zero_iff hwf_plus).mpr fun b hab ↦
            ha_ns (orbitTreePlus_isNonsingleton_of_rel hab)
        obtain ⟨a₀⟩ := h
        rw [ha0, treeRank_eq hwf]
        exact (Order.succ_le_succ bot_le).trans
          (Ordinal.le_iSup (fun x : OrbitTree E ↦ Order.succ (treeNodeRank OrbitTreeRel x)) a₀)
    · exact treeRank_le_of_orderPreserving
        (isTreeEmbedding_orbitTreeToPlus E).isTreeOrderPreserving hwf_plus
  · have hwf_plus : ¬ IsWellFoundedTree (OrbitTreePlusRel (E := E)) :=
      fun hp ↦ hwf (isWellFoundedTree_orbitTreePlusRel_iff.mp hp)
    rw [treeRank_def, treeRank_def, relRank_of_not_wellFounded hwf_plus,
      relRank_of_not_wellFounded hwf]

/-- When `OrbitTree E` is empty, every node of `OrbitTreePlus E` is terminal, so
$\rho((T_{\mathcal{E}}^X)^+) \le 1$. -/
theorem treeRank_orbitTreePlusRel_le_one_of_isEmpty {X : Type u} {E : ℕ → Setoid X}
    (h : IsEmpty (OrbitTree E)) :
    treeRank (OrbitTreePlusRel (E := E)) ≤ 1 := by
  have hwf : IsWellFoundedTree (OrbitTreeRel (E := E)) := ⟨fun a ↦ h.elim a⟩
  have hwf_plus : IsWellFoundedTree (OrbitTreePlusRel (E := E)) :=
    isWellFoundedTree_orbitTreePlusRel_iff.mpr hwf
  rw [treeRank_eq hwf_plus]
  refine Ordinal.iSup_le fun a ↦ ?_
  have ha0 : treeNodeRank OrbitTreePlusRel a = 0 :=
    (treeNodeRank_eq_zero_iff hwf_plus).mpr fun b hab ↦
      h.false ⟨a.val, orbitTreePlus_isNonsingleton_of_rel hab⟩
  rw [ha0, Order.succ_eq_add_one, zero_add]

/-- Sends a nonsingleton $S$-equivalence class $C$ to the $T$-equivalence class $[\theta(x_0)]_T$
for a chosen representative $x_0 \in C$. -/
noncomputable def mapNonsingletonClass {X : Type u} {Y : Type v} {S : Setoid X}
    (T : Setoid Y) (θ : X → Y) (C : Set X) (hC : IsNonsingletonEquivClass S C) : Set Y :=
  equivClass T (θ hC.2.nonempty.some)

/-- For any $z \in C$, `mapNonsingletonClass` equals $[\theta(z)]_T$ whenever $\theta$ is a
homomorphism from $S$ to $T$. -/
theorem mapNonsingletonClass_eq {X : Type u} {Y : Type v} {S : Setoid X} {T : Setoid Y}
    {θ : X → Y} (hST : IsEquivHom S T θ)
    {C : Set X} (hC : IsNonsingletonEquivClass S C) {z : X} (hz : z ∈ C) :
    mapNonsingletonClass T θ C hC = equivClass T (θ z) := by
  change equivClass T (θ hC.2.nonempty.some) = equivClass T (θ z)
  rw [equivClass_eq_iff]
  have hC_eq : C = equivClass S z := eq_equivClass_of_mem hC.1 hz
  have hmem : hC.2.nonempty.some ∈ equivClass S z := hC_eq ▸ hC.2.nonempty.some_mem
  exact T.symm (hST hmem)

/-- `mapNonsingletonClass` produces a nonsingleton $T$-equivalence class whenever $\theta$ is an
injective homomorphism from $S$ to $T$. -/
theorem isNonsingletonEquivClass_mapNonsingletonClass {X : Type u} {Y : Type v}
    {S : Setoid X} {T : Setoid Y} {θ : X → Y} (hθ : Function.Injective θ)
    (hST : IsEquivHom S T θ) {C : Set X} (hC : IsNonsingletonEquivClass S C) :
    IsNonsingletonEquivClass T (mapNonsingletonClass T θ C hC) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hC.2
  rw [mapNonsingletonClass_eq hST hC hx]
  refine ⟨⟨θ x, rfl⟩, ⟨θ x, self_mem_equivClass T (θ x), θ y, ?_, fun heq ↦ hxy (hθ heq)⟩⟩
  have hC_eq : C = equivClass S x := eq_equivClass_of_mem hC.1 hx
  rw [hC_eq] at hy
  exact hST hy

/-- The canonical level-preserving map $T_{\mathcal{E}}^X \to T_{\mathcal{F}}^Y$ induced by an
injective uniform homomorphism $\theta : X \to Y$. -/
noncomputable def orbitTreeMap {X : Type u} {Y : Type v} {E : ℕ → Setoid X} {F : ℕ → Setoid Y}
    {θ : X → Y} (hθ : Function.Injective θ) (hθ_hom : ∀ n : ℕ, IsEquivHom (E n) (F n) θ)
    (a : OrbitTree E) : OrbitTree F :=
  ⟨(a.val.1, mapNonsingletonClass (F a.val.1) θ a.val.2 a.2),
    isNonsingletonEquivClass_mapNonsingletonClass hθ (hθ_hom a.val.1) a.2⟩

/-- `orbitTreeMap` preserves the level coordinate $(n, C) \mapsto (n, \dots)$. -/
@[simp, grind =]
theorem orbitTreeMap_fst {X : Type u} {Y : Type v} {E : ℕ → Setoid X} {F : ℕ → Setoid Y}
    {θ : X → Y} (hθ : Function.Injective θ) (hθ_hom : ∀ n : ℕ, IsEquivHom (E n) (F n) θ)
    (a : OrbitTree E) :
    (orbitTreeMap hθ hθ_hom a).val.1 = a.val.1 :=
  rfl

/-- For any representative $z \in a.val.2$, the class component of `orbitTreeMap` is
$[\theta(z)]_{F_n}$. -/
theorem orbitTreeMap_snd_eq {X : Type u} {Y : Type v} {E : ℕ → Setoid X} {F : ℕ → Setoid Y}
    {θ : X → Y} (hθ : Function.Injective θ) (hθ_hom : ∀ n : ℕ, IsEquivHom (E n) (F n) θ)
    (a : OrbitTree E) {z : X} (hz : z ∈ a.val.2) :
    (orbitTreeMap hθ hθ_hom a).val.2 = equivClass (F a.val.1) (θ z) :=
  mapNonsingletonClass_eq (hθ_hom a.val.1) a.2 hz

/-- For antitone sequences $E$ and $F$ and an injective uniform homomorphism $\theta$,
`orbitTreeMap` is Lipschitz (and in particular order-preserving). -/
theorem isTreeLipschitz_orbitTreeMap {X : Type u} {Y : Type v} {E : ℕ → Setoid X}
    {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) {θ : X → Y}
    (hθ : Function.Injective θ) (hθ_hom : ∀ n : ℕ, IsEquivHom (E n) (F n) θ) :
    IsTreeLipschitz (OrbitTreeRel (E := E)) (OrbitTreeRel (E := F))
      (orbitTreeMap hθ hθ_hom) := by
  refine ⟨fun a b hab ↦ ⟨hab.1, ?_⟩, fun a ↦ ?_⟩
  · obtain ⟨z, hz⟩ := b.2.2.nonempty
    rw [orbitTreeMap_snd_eq hθ hθ_hom b hz, orbitTreeMap_snd_eq hθ hθ_hom a (hab.2 hz)]
    exact equivClass_mono (hF hab.1.le) (θ z)
  · rw [treeLength_orbitTreeRel hF, treeLength_orbitTreeRel hE, orbitTreeMap_fst]

/-- An injective uniform homomorphism $\theta$ between antitone sequences of equivalence relations
induces a Lipschitz order-preserving map from `OrbitTree E` to `OrbitTree F`. -/
theorem exists_orderPreserving_orbitTree_of_uniform_hom {X : Type u} {Y : Type v}
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) {θ : X → Y}
    (hθ : Function.Injective θ) (hθ_hom : ∀ n : ℕ, IsEquivHom (E n) (F n) θ) :
    ∃ φ : OrbitTree E → OrbitTree F,
      IsTreeLipschitz (OrbitTreeRel (E := E)) (OrbitTreeRel (E := F)) φ :=
  ⟨orbitTreeMap hθ hθ_hom, isTreeLipschitz_orbitTreeMap hE hF hθ hθ_hom⟩

/-- Well-foundedness of `OrbitTree` pulls back along an injective uniform homomorphism. -/
theorem isWellFoundedTree_orbitTree_of_uniform_hom {X : Type u} {Y : Type v}
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) {θ : X → Y}
    (hθ : Function.Injective θ) (hθ_hom : ∀ n : ℕ, IsEquivHom (E n) (F n) θ)
    (hwfF : IsWellFoundedTree (OrbitTreeRel (E := F))) :
    IsWellFoundedTree (OrbitTreeRel (E := E)) :=
  (isTreeLipschitz_orbitTreeMap hE hF hθ hθ_hom).1.isWellFoundedTree hwfF

/-- Universe-polymorphic `OrbitTree` rank inequality along an injective uniform homomorphism into a
well-founded orbit tree. -/
theorem lift_treeRank_orbitTree_le_of_uniform_hom {X : Type u} {Y : Type v}
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) {θ : X → Y}
    (hθ : Function.Injective θ) (hθ_hom : ∀ n : ℕ, IsEquivHom (E n) (F n) θ)
    (hwfF : IsWellFoundedTree (OrbitTreeRel (E := F))) :
    Ordinal.lift.{v} (treeRank (OrbitTreeRel (E := E))) ≤
      Ordinal.lift.{u} (treeRank (OrbitTreeRel (E := F))) :=
  lift_treeRank_le_of_orderPreserving (isTreeLipschitz_orbitTreeMap hE hF hθ hθ_hom).1 hwfF

/-- Same-universe `OrbitTree` rank inequality along an injective uniform homomorphism into a
well-founded orbit tree: $\rho(T_{\mathcal{E}}^X) \le \rho(T_{\mathcal{F}}^Y)$. -/
theorem treeRank_orbitTree_le_of_uniform_hom {X Y : Type u}
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) {θ : X → Y}
    (hθ : Function.Injective θ) (hθ_hom : ∀ n : ℕ, IsEquivHom (E n) (F n) θ)
    (hwfF : IsWellFoundedTree (OrbitTreeRel (E := F))) :
    treeRank (OrbitTreeRel (E := E)) ≤ treeRank (OrbitTreeRel (E := F)) :=
  treeRank_le_of_orderPreserving (isTreeLipschitz_orbitTreeMap hE hF hθ hθ_hom).1 hwfF

/-- When $\theta$ is an injective uniform reduction between antitone sequences $E$ and $F$,
`orbitTreeMap` is a Lipschitz tree embedding. -/
theorem isTreeEmbedding_orbitTreeMap_of_uniform_reduction {X : Type u} {Y : Type v}
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) {θ : X → Y}
    (hθ : Function.Injective θ) (hθ_red : ∀ n : ℕ, IsEquivReduction (E n) (F n) θ) :
    IsTreeEmbedding (OrbitTreeRel (E := E)) (OrbitTreeRel (E := F))
      (orbitTreeMap hθ (fun n ↦ (hθ_red n).isEquivHom)) := by
  have hlip := isTreeLipschitz_orbitTreeMap hE hF hθ (fun n ↦ (hθ_red n).isEquivHom)
  refine ⟨fun a b heq ↦ ?_, fun a b ↦ ⟨fun hab ↦ hlip.1 hab, fun hab ↦ ?_⟩⟩
  · have hn : a.val.1 = b.val.1 := congrArg (fun u : OrbitTree F ↦ u.val.1) heq
    have hset : (orbitTreeMap hθ (fun n ↦ (hθ_red n).isEquivHom) a).val.2 =
        (orbitTreeMap hθ (fun n ↦ (hθ_red n).isEquivHom) b).val.2 :=
      congrArg (fun u : OrbitTree F ↦ u.val.2) heq
    obtain ⟨x, hx⟩ := a.2.2.nonempty
    obtain ⟨y, hy⟩ := b.2.2.nonempty
    rw [orbitTreeMap_snd_eq _ _ a hx, orbitTreeMap_snd_eq _ _ b hy, ← hn,
      equivClass_eq_iff] at hset
    have hxy : E a.val.1 x y := (hθ_red a.val.1).mpr hset
    refine Subtype.ext (Prod.ext hn ?_)
    rw [eq_equivClass_of_mem a.2.1 hx, eq_equivClass_of_mem b.2.1 hy, ← hn, equivClass_eq_iff]
    exact hxy
  · refine ⟨hab.1, ?_⟩
    obtain ⟨x, hx⟩ := a.2.2.nonempty
    obtain ⟨y, hy⟩ := b.2.2.nonempty
    rw [eq_equivClass_of_mem b.2.1 hy, eq_equivClass_of_mem a.2.1 hx]
    have hsubF : equivClass (F b.val.1) (θ y) ⊆ equivClass (F a.val.1) (θ x) := by
      have := hab.2
      rwa [orbitTreeMap_snd_eq _ _ b hy, orbitTreeMap_snd_eq _ _ a hx] at this
    have hθxy : F a.val.1 (θ x) (θ y) := hsubF (self_mem_equivClass (F b.val.1) (θ y))
    have hxy : E a.val.1 x y := (hθ_red a.val.1).mpr hθxy
    intro z hz
    exact (E a.val.1).trans hxy (hE hab.1.le hz)

/-- An injective uniform reduction $\theta$ between antitone sequences of equivalence relations
induces a Lipschitz tree embedding from `OrbitTree E` into `OrbitTree F`. -/
theorem exists_lipschitz_embedding_orbitTree_of_uniform_reduction {X : Type u} {Y : Type v}
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) {θ : X → Y}
    (hθ : Function.Injective θ) (hθ_red : ∀ n : ℕ, IsEquivReduction (E n) (F n) θ) :
    ∃ φ : OrbitTree E → OrbitTree F,
      IsTreeEmbedding (OrbitTreeRel (E := E)) (OrbitTreeRel (E := F)) φ ∧
        IsTreeLipschitz (OrbitTreeRel (E := E)) (OrbitTreeRel (E := F)) φ :=
  ⟨orbitTreeMap hθ (fun n ↦ (hθ_red n).isEquivHom),
    isTreeEmbedding_orbitTreeMap_of_uniform_reduction hE hF hθ hθ_red,
    isTreeLipschitz_orbitTreeMap hE hF hθ (fun n ↦ (hθ_red n).isEquivHom)⟩

/-- A bijective uniform reduction $\theta$ between antitone sequences of equivalence relations
induces a tree isomorphism between `OrbitTree E` and `OrbitTree F`. -/
theorem exists_treeIso_orbitTree_of_bijective_uniform_reduction {X : Type u} {Y : Type v}
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) {θ : X → Y}
    (hθ : Function.Bijective θ) (hθ_red : ∀ n : ℕ, IsEquivReduction (E n) (F n) θ) :
    IsTreeIso (OrbitTreeRel (E := E)) (OrbitTreeRel (E := F)) := by
  have hemb := isTreeEmbedding_orbitTreeMap_of_uniform_reduction hE hF hθ.1 hθ_red
  refine ⟨orbitTreeMap hθ.1 (fun n ↦ (hθ_red n).isEquivHom), ⟨hemb.1, fun b ↦ ?_⟩, hemb.2⟩
  obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := b.2.2
  obtain ⟨x₁, rfl⟩ := hθ.2 w₁
  obtain ⟨x₂, rfl⟩ := hθ.2 w₂
  have hb_eq : b.val.2 = equivClass (F b.val.1) (θ x₁) := eq_equivClass_of_mem b.2.1 hw₁
  have hmem2 : θ x₂ ∈ equivClass (F b.val.1) (θ x₁) := hb_eq ▸ hw₂
  have hx₁₂ : E b.val.1 x₁ x₂ := (hθ_red b.val.1).mpr hmem2
  have hxne : x₁ ≠ x₂ := fun h ↦ hwne (congrArg θ h)
  have hns : IsNonsingletonEquivClass (E b.val.1) (equivClass (E b.val.1) x₁) :=
    ⟨⟨x₁, rfl⟩, ⟨x₁, self_mem_equivClass (E b.val.1) x₁, x₂, hx₁₂, hxne⟩⟩
  let a : OrbitTree E := ⟨(b.val.1, equivClass (E b.val.1) x₁), hns⟩
  refine ⟨a, Subtype.ext (Prod.ext rfl ?_)⟩
  exact (orbitTreeMap_snd_eq _ _ a (self_mem_equivClass (E b.val.1) x₁)).trans hb_eq.symm

/-- Universe-polymorphic `OrbitTree` rank equality under a bijective uniform reduction. -/
theorem lift_treeRank_orbitTree_eq_of_bijective_uniform_reduction {X : Type u} {Y : Type v}
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) {θ : X → Y}
    (hθ : Function.Bijective θ) (hθ_red : ∀ n : ℕ, IsEquivReduction (E n) (F n) θ) :
    Ordinal.lift.{v} (treeRank (OrbitTreeRel (E := E))) =
      Ordinal.lift.{u} (treeRank (OrbitTreeRel (E := F))) :=
  lift_treeRank_eq_of_treeIso
    (exists_treeIso_orbitTree_of_bijective_uniform_reduction hE hF hθ hθ_red)

/-- Same-universe `OrbitTree` rank equality under a bijective uniform reduction. -/
theorem treeRank_orbitTree_eq_of_bijective_uniform_reduction {X Y : Type u}
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) {θ : X → Y}
    (hθ : Function.Bijective θ) (hθ_red : ∀ n : ℕ, IsEquivReduction (E n) (F n) θ) :
    treeRank (OrbitTreeRel (E := E)) = treeRank (OrbitTreeRel (E := F)) :=
  treeRank_eq_of_treeIso
    (exists_treeIso_orbitTree_of_bijective_uniform_reduction hE hF hθ hθ_red)

end OrbitTrees

end Papers.arxiv_2605_24379
