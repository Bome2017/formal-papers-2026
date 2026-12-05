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

public import Papers.arxiv_2605_24379.OrbitTree
public import Papers.arxiv_2605_24379.PolishGroupFoundations

import TauCeti.SetTheory.Ordinal.Family

/-!
# Product Orbit Trees, Group Orbit Trees, and Canonical Coset Rank

This module develops in Lean with standard axioms the orbit-tree theory for binary and finite
products of equivalence relation sequences, group actions of decreasing open-subgroup bases,
disjoint indexed unions of $G$-spaces, the canonical coset space $X(\mathcal{G}) = \bigsqcup_n
G / G_n$, the canonical basis rank $\rho(\mathcal{G})$, the characterization of non-archimedean
CLI Polish groups via well-foundedness of group orbit trees, rank domination of discrete continuous
$G$-spaces by $X(\mathcal{G})$, and invariance of $\omega(\rho(\mathcal{G}))$ and limit-ordinal
status across choices of $\mathcal{G} \in \mathrm{dgnb}(G)$.

## Main declarations

- `Papers.arxiv_2605_24379.prodSetoidSeq`, `Papers.arxiv_2605_24379.dfinPiSetoidSeq`,
  `Papers.arxiv_2605_24379.piFinSetoidSeq`,
  `Papers.arxiv_2605_24379.isWellFoundedTree_orbitTreeRel_prod_iff`,
  `Papers.arxiv_2605_24379.treeRank_orbitTreeRel_prod_eq_max`,
  `Papers.arxiv_2605_24379.treeRank_orbitTreeRel_pi_fin_eq`.
- `Papers.arxiv_2605_24379.groupOrbitSeq`, `Papers.arxiv_2605_24379.GroupOrbitTree`,
  `Papers.arxiv_2605_24379.GroupOrbitTreeRel`, `Papers.arxiv_2605_24379.GroupOrbitTreePlus`,
  `Papers.arxiv_2605_24379.GroupOrbitTreePlusRel`,
  `Papers.arxiv_2605_24379.isWellFoundedTree_groupOrbitTreeRel_sigma_iff`,
  `Papers.arxiv_2605_24379.treeRank_groupOrbitTreeRel_sigma_eq_iSup`.
- `Papers.arxiv_2605_24379.discreteTopology_quotient_openSubgroup`,
  `Papers.arxiv_2605_24379.CanonCosetSpace`, `Papers.arxiv_2605_24379.dgnbRank`,
  `Papers.arxiv_2605_24379.dgnbRank_lt_omega_one`,
  `Papers.arxiv_2605_24379.lift_dgnbRank_eq_of_continuousMulEquiv`.
- `Papers.arxiv_2605_24379.isCLIGroup_iff_forall_countable_discrete_isWellFoundedTree`,
  `Papers.arxiv_2605_24379.isCLIGroup_iff_isWellFoundedTree_canonCosetSpace`,
  `Papers.arxiv_2605_24379.lift_treeRank_groupOrbitTreeRel_le_dgnbRank`,
  `Papers.arxiv_2605_24379.treeRank_groupOrbitTreeRel_le_dgnbRank`.
- `Papers.arxiv_2605_24379.omegaPart_dgnbRank_eq`,
  `Papers.arxiv_2605_24379.isSuccLimit_dgnbRank_iff`,
  `Papers.arxiv_2605_24379.dgnbRank_le_omega_mul_iff`.

## Source correspondence

- `manuV1.tex`, Section 2 (lines 354–386): group orbit trees
  $T_{\mathcal{G}}^X$, canonical coset space $X(\mathcal{G})$, Theorem 2.4, and Theorem 2.5.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_24379

open Cardinal Filter Function Order Ordinal Set Topology
open scoped Uniformity

/-! ### 1. Product and Finite-Tuple Orbit Trees -/

section ProductOrbitTrees

universe u v

/-- Componentwise product sequence $(E_n \times F_n)_{n \in \mathbb{N}}$ of equivalence relations
on $X \times Y$. -/
def prodSetoidSeq {X : Type u} {Y : Type v} (E : ℕ → Setoid X) (F : ℕ → Setoid Y) :
    ℕ → Setoid (X × Y) :=
  fun n ↦
    { r p q := E n p.1 q.1 ∧ F n p.2 q.2
      iseqv :=
        ⟨fun p ↦ ⟨(E n).refl p.1, (F n).refl p.2⟩,
         fun h ↦ ⟨(E n).symm h.1, (F n).symm h.2⟩,
         fun h₁ h₂ ↦ ⟨(E n).trans h₁.1 h₂.1, (F n).trans h₁.2 h₂.2⟩⟩ }

/-- Relation characterization for `prodSetoidSeq`. -/
@[simp]
theorem prodSetoidSeq_rel {X : Type u} {Y : Type v} {E : ℕ → Setoid X} {F : ℕ → Setoid Y}
    {n : ℕ} {p q : X × Y} :
    prodSetoidSeq E F n p q ↔ E n p.1 q.1 ∧ F n p.2 q.2 :=
  Iff.rfl

/-- Componentwise product of antitone equivalence relation sequences is antitone. -/
theorem antitone_prodSetoidSeq {X : Type u} {Y : Type v} {E : ℕ → Setoid X} {F : ℕ → Setoid Y}
    (hE : Antitone E) (hF : Antitone F) : Antitone (prodSetoidSeq E F) :=
  fun _ _ hmn _ _ hpq ↦ ⟨hE hmn hpq.1, hF hmn hpq.2⟩

/-- Equivalence classes of `prodSetoidSeq E F n` are Cartesian products of coordinate classes. -/
@[simp]
theorem equivClass_prodSetoidSeq {X : Type u} {Y : Type v} (E : ℕ → Setoid X) (F : ℕ → Setoid Y)
    (n : ℕ) (p : X × Y) :
    equivClass (prodSetoidSeq E F n) p = equivClass (E n) p.1 ×ˢ equivClass (F n) p.2 := by
  ext ⟨x, y⟩; rfl

private theorem prod_nontrivial_iff_of_nonempty {X : Type u} {Y : Type v} {A : Set X} {B : Set Y}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (A ×ˢ B).Nontrivial ↔ A.Nontrivial ∨ B.Nontrivial := by
  refine ⟨fun ⟨⟨x₁, y₁⟩, ⟨hx₁, hy₁⟩, ⟨x₂, y₂⟩, ⟨hx₂, hy₂⟩, hne⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx : x₁ = x₂
    · exact Or.inr ⟨y₁, hy₁, y₂, hy₂, fun hy ↦ hne (Prod.ext hx hy)⟩
    · exact Or.inl ⟨x₁, hx₁, x₂, hx₂, hx⟩
  · rcases h with ⟨x₁, hx₁, x₂, hx₂, hx⟩ | ⟨y₁, hy₁, y₂, hy₂, hy⟩
    · obtain ⟨y, hy⟩ := hB
      exact ⟨(x₁, y), ⟨hx₁, hy⟩, (x₂, y), ⟨hx₂, hy⟩, fun heq ↦ hx (Prod.ext_iff.mp heq).1⟩
    · obtain ⟨x, hx⟩ := hA
      exact ⟨(x, y₁), ⟨hx, hy₁⟩, (x, y₂), ⟨hx, hy₂⟩, fun heq ↦ hy (Prod.ext_iff.mp heq).2⟩

private theorem subset_of_prod_subset_prod {X : Type u} {Y : Type v} {A₁ A₂ : Set X}
    {B₁ B₂ : Set Y} (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty) (hsub : A₁ ×ˢ B₁ ⊆ A₂ ×ˢ B₂) :
    A₁ ⊆ A₂ ∧ B₁ ⊆ B₂ := by
  obtain ⟨a₀, ha₀⟩ := hA₁; obtain ⟨b₀, hb₀⟩ := hB₁
  exact ⟨fun a ha ↦ (hsub (Set.mk_mem_prod ha hb₀)).1,
    fun b hb ↦ (hsub (Set.mk_mem_prod ha₀ hb)).2⟩

/-- Over nonempty spaces $X$ and $Y$ with antitone equivalence relation sequences $E$ and $F$, the
product orbit tree is well-founded if and only if both factor orbit trees are well-founded. -/
theorem isWellFoundedTree_orbitTreeRel_prod_iff {X : Type u} {Y : Type v} [Nonempty X] [Nonempty Y]
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F) :
    IsWellFoundedTree (OrbitTreeRel (E := prodSetoidSeq E F)) ↔
      IsWellFoundedTree (OrbitTreeRel (E := E)) ∧ IsWellFoundedTree (OrbitTreeRel (E := F)) := by
  have hEF : Antitone (prodSetoidSeq E F) := antitone_prodSetoidSeq hE hF
  refine ⟨fun hwf ↦ ?_, fun ⟨hwfE, hwfF⟩ ↦ ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact ⟨isWellFoundedTree_orbitTree_of_uniform_hom hE hEF (θ := fun x ↦ (x, y₀))
        (fun _ _ h ↦ (Prod.ext_iff.mp h).1) (fun n _ _ h ↦ ⟨h, (F n).refl y₀⟩) hwf,
      isWellFoundedTree_orbitTree_of_uniform_hom hF hEF (θ := fun y ↦ (x₀, y))
        (fun _ _ h ↦ (Prod.ext_iff.mp h).2) (fun n _ _ h ↦ ⟨(E n).refl x₀, h⟩) hwf⟩
  · rw [isWellFoundedTree_iff_no_strictMono_chain] at hwfE hwfF ⊢
    rintro ⟨f, hf⟩
    choose p hp using fun r : ℕ ↦ (f r).2.1
    let n : ℕ → ℕ := fun r ↦ (f r).val.1
    let A : ℕ → Set X := fun r ↦ equivClass (E (n r)) (p r).1
    let B : ℕ → Set Y := fun r ↦ equivClass (F (n r)) (p r).2
    have hAB_eq : ∀ r : ℕ, (f r).val.2 = A r ×ˢ B r := fun r ↦
      (hp r).trans (equivClass_prodSetoidSeq E F (n r) (p r))
    have hstep : ∀ r : ℕ, n r < n (r + 1) ∧ A (r + 1) ⊆ A r ∧ B (r + 1) ⊆ B r := fun r ↦ by
      have hrel := hf r
      have hsub : A (r + 1) ×ˢ B (r + 1) ⊆ A r ×ˢ B r := by
        rw [← hAB_eq (r + 1), ← hAB_eq r]; exact hrel.2
      have hAB := subset_of_prod_subset_prod
        (equivClass_nonempty (E (n (r + 1))) (p (r + 1)).1)
        (equivClass_nonempty (F (n (r + 1))) (p (r + 1)).2) hsub
      exact ⟨hrel.1, hAB.1, hAB.2⟩
    have hmono : ∀ ⦃r s : ℕ⦄, r ≤ s → A s ⊆ A r ∧ B s ⊆ B r := fun r s hrs ↦ by
      induction s, hrs using Nat.le_induction with
      | base => exact ⟨Subset.rfl, Subset.rfl⟩
      | succ k _ ih => exact ⟨(hstep k).2.1.trans ih.1, (hstep k).2.2.trans ih.2⟩
    by_cases hA_all : ∀ r : ℕ, (A r).Nontrivial
    · exact hwfE ⟨fun r ↦ ⟨(n r, A r), ⟨⟨(p r).1, rfl⟩, hA_all r⟩⟩,
        fun r ↦ ⟨(hstep r).1, (hstep r).2.1⟩⟩
    · obtain ⟨r₀, hr₀⟩ := not_forall.mp hA_all
      have hB_all : ∀ s : ℕ, (B s).Nontrivial := fun s ↦ by
        let M : ℕ := max r₀ s
        have hnotA : ¬ (A M).Nontrivial := fun hnt ↦ hr₀ (hnt.mono (hmono (le_max_left r₀ s)).1)
        have hor := (prod_nontrivial_iff_of_nonempty (equivClass_nonempty _ _)
          (equivClass_nonempty _ _)).mp (hAB_eq M ▸ (f M).2.2)
        exact (hor.resolve_left hnotA).mono (hmono (le_max_right r₀ s)).2
      exact hwfF ⟨fun s ↦ ⟨(n s, B s), ⟨⟨(p s).2, rfl⟩, hB_all s⟩⟩,
        fun s ↦ ⟨(hstep s).1, (hstep s).2.2⟩⟩

private theorem treeNodeRank_orbitTreeRel_prod_le_max {X Y : Type u} {E : ℕ → Setoid X}
    {F : ℕ → Setoid Y} (hwfE : IsWellFoundedTree (OrbitTreeRel (E := E)))
    (hwfF : IsWellFoundedTree (OrbitTreeRel (E := F)))
    (hwfEF : IsWellFoundedTree (OrbitTreeRel (E := prodSetoidSeq E F)))
    (s : OrbitTree (prodSetoidSeq E F)) :
    ∀ {x : X} {y : Y}, (x, y) ∈ s.val.2 →
      treeNodeRank OrbitTreeRel s ≤
        max (orbitTreeNodeRankOrZero E s.val.1 (equivClass (E s.val.1) x))
          (orbitTreeNodeRankOrZero F s.val.1 (equivClass (F s.val.1) y)) := by
  induction s using hwfEF.induction with
  | h s ih =>
    intro x y hxy
    let n := s.val.1; let A := equivClass (E n) x; let B := equivClass (F n) y
    have hs_eq : s.val.2 = A ×ˢ B :=
      (eq_equivClass_of_mem s.2.1 hxy).trans (equivClass_prodSetoidSeq E F n (x, y))
    rw [treeNodeRank_eq hwfEF s]
    refine Ordinal.iSup_le fun t ↦ ?_
    obtain ⟨⟨x', y'⟩, hx'y'⟩ := t.1.2.2.nonempty
    let m := t.1.val.1; let A' := equivClass (E m) x'; let B' := equivClass (F m) y'
    have ht_eq : t.1.val.2 = A' ×ˢ B' :=
      (eq_equivClass_of_mem t.1.2.1 hx'y').trans (equivClass_prodSetoidSeq E F m (x', y'))
    have hsub : A' ×ˢ B' ⊆ A ×ˢ B := by rw [← ht_eq, ← hs_eq]; exact t.2.2
    obtain ⟨hA'A, hB'B⟩ := subset_of_prod_subset_prod
      (equivClass_nonempty (E m) x') (equivClass_nonempty (F m) y') hsub
    have hnt' : A'.Nontrivial ∨ B'.Nontrivial :=
      (prod_nontrivial_iff_of_nonempty (equivClass_nonempty (E m) x')
        (equivClass_nonempty (F m) y')).mp (ht_eq ▸ t.1.2.2)
    have hlt_A' : A'.Nontrivial →
        orbitTreeNodeRankOrZero E m A' < orbitTreeNodeRankOrZero E n A := fun hA' ↦ by
      rw [orbitTreeNodeRankOrZero_of_isNonsingleton ⟨⟨x', rfl⟩, hA'⟩,
        orbitTreeNodeRankOrZero_of_isNonsingleton ⟨⟨x, rfl⟩, hA'.mono hA'A⟩]
      exact treeNodeRank_lt_of_rel hwfE ⟨t.2.1, hA'A⟩
    have hlt_B' : B'.Nontrivial →
        orbitTreeNodeRankOrZero F m B' < orbitTreeNodeRankOrZero F n B := fun hB' ↦ by
      rw [orbitTreeNodeRankOrZero_of_isNonsingleton ⟨⟨y', rfl⟩, hB'⟩,
        orbitTreeNodeRankOrZero_of_isNonsingleton ⟨⟨y, rfl⟩, hB'.mono hB'B⟩]
      exact treeNodeRank_lt_of_rel hwfF ⟨t.2.1, hB'B⟩
    refine Order.succ_le_of_lt ((ih t.1 t.2 hx'y').trans_lt (max_lt ?_ ?_))
    · by_cases hA' : A'.Nontrivial
      · exact (hlt_A' hA').trans_le (le_max_left _ _)
      · rw [orbitTreeNodeRankOrZero_of_not_isNonsingleton (fun h ↦ hA' h.2)]
        exact zero_le.trans_lt
          ((hlt_B' (hnt'.resolve_left hA')).trans_le (le_max_right _ _))
    · by_cases hB' : B'.Nontrivial
      · exact (hlt_B' hB').trans_le (le_max_right _ _)
      · rw [orbitTreeNodeRankOrZero_of_not_isNonsingleton (fun h ↦ hB' h.2)]
        exact zero_le.trans_lt
          ((hlt_A' (hnt'.resolve_right hB')).trans_le (le_max_left _ _))

/-- Exact rank formula for the product orbit tree over nonempty spaces $X$ and $Y$ in the same
universe: $\rho(T_{\mathcal{E} \times \mathcal{F}}^{X \times Y}) =
\max(\rho(T_{\mathcal{E}}^X), \rho(T_{\mathcal{F}}^Y))$. -/
theorem treeRank_orbitTreeRel_prod_eq_max {X Y : Type u} [Nonempty X] [Nonempty Y]
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (hE : Antitone E) (hF : Antitone F)
    (hwfE : IsWellFoundedTree (OrbitTreeRel (E := E)))
    (hwfF : IsWellFoundedTree (OrbitTreeRel (E := F))) :
    treeRank (OrbitTreeRel (E := prodSetoidSeq E F)) =
      max (treeRank (OrbitTreeRel (E := E))) (treeRank (OrbitTreeRel (E := F))) := by
  have hEF : Antitone (prodSetoidSeq E F) := antitone_prodSetoidSeq hE hF
  have hwfEF : IsWellFoundedTree (OrbitTreeRel (E := prodSetoidSeq E F)) :=
    (isWellFoundedTree_orbitTreeRel_prod_iff hE hF).mpr ⟨hwfE, hwfF⟩
  apply le_antisymm
  · rw [treeRank_eq hwfEF]
    refine Ordinal.iSup_le fun s ↦ ?_
    obtain ⟨⟨x, y⟩, hxy⟩ := s.2.2.nonempty
    let n := s.val.1; let A := equivClass (E n) x; let B := equivClass (F n) y
    have hs_eq : s.val.2 = A ×ˢ B :=
      (eq_equivClass_of_mem s.2.1 hxy).trans (equivClass_prodSetoidSeq E F n (x, y))
    have hnt : A.Nontrivial ∨ B.Nontrivial :=
      (prod_nontrivial_iff_of_nonempty (equivClass_nonempty (E n) x)
        (equivClass_nonempty (F n) y)).mp (hs_eq ▸ s.2.2)
    refine Order.succ_le_of_lt
      ((treeNodeRank_orbitTreeRel_prod_le_max hwfE hwfF hwfEF s hxy).trans_lt (max_lt ?_ ?_))
    · by_cases hA : A.Nontrivial
      · rw [orbitTreeNodeRankOrZero_of_isNonsingleton ⟨⟨x, rfl⟩, hA⟩]
        exact (treeNodeRank_lt_treeRank hwfE ⟨(n, A), ⟨⟨x, rfl⟩, hA⟩⟩).trans_le (le_max_left _ _)
      · rw [orbitTreeNodeRankOrZero_of_not_isNonsingleton (fun h ↦ hA h.2)]
        have hnsB : IsNonsingletonEquivClass (F n) B := ⟨⟨y, rfl⟩, hnt.resolve_left hA⟩
        exact zero_le.trans_lt
          ((treeNodeRank_lt_treeRank hwfF ⟨(n, B), hnsB⟩).trans_le (le_max_right _ _))
    · by_cases hB : B.Nontrivial
      · rw [orbitTreeNodeRankOrZero_of_isNonsingleton ⟨⟨y, rfl⟩, hB⟩]
        exact (treeNodeRank_lt_treeRank hwfF ⟨(n, B), ⟨⟨y, rfl⟩, hB⟩⟩).trans_le (le_max_right _ _)
      · rw [orbitTreeNodeRankOrZero_of_not_isNonsingleton (fun h ↦ hB h.2)]
        have hnsA : IsNonsingletonEquivClass (E n) A := ⟨⟨x, rfl⟩, hnt.resolve_right hB⟩
        exact zero_le.trans_lt
          ((treeNodeRank_lt_treeRank hwfE ⟨(n, A), hnsA⟩).trans_le (le_max_left _ _))
  · obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact max_le
      (treeRank_orbitTree_le_of_uniform_hom hE hEF (θ := fun x ↦ (x, y₀))
        (fun _ _ h ↦ (Prod.ext_iff.mp h).1) (fun n _ _ h ↦ ⟨h, (F n).refl y₀⟩) hwfEF)
      (treeRank_orbitTree_le_of_uniform_hom hF hEF (θ := fun y ↦ (x₀, y))
        (fun _ _ h ↦ (Prod.ext_iff.mp h).2) (fun n _ _ h ↦ ⟨(E n).refl x₀, h⟩) hwfEF)

/-- Dependent finite-tuple product sequence of equivalence relations on $\prod_{i : \mathrm{Fin}\,k}
Y_i$. -/
def dfinPiSetoidSeq {k : ℕ} {Y : Fin k → Type u} (E : ∀ i : Fin k, ℕ → Setoid (Y i)) :
    ℕ → Setoid (∀ i : Fin k, Y i) :=
  fun n ↦
    { r f g := ∀ i : Fin k, E i n (f i) (g i)
      iseqv :=
        ⟨fun f i ↦ (E i n).refl (f i),
         fun h i ↦ (E i n).symm (h i),
         fun h₁ h₂ i ↦ (E i n).trans (h₁ i) (h₂ i)⟩ }

/-- Relation characterization for `dfinPiSetoidSeq`. -/
@[simp]
theorem dfinPiSetoidSeq_rel {k : ℕ} {Y : Fin k → Type u} {E : ∀ i : Fin k, ℕ → Setoid (Y i)}
    {n : ℕ} {f g : ∀ i : Fin k, Y i} :
    dfinPiSetoidSeq E n f g ↔ ∀ i : Fin k, E i n (f i) (g i) :=
  Iff.rfl

/-- `dfinPiSetoidSeq` preserves `Antitone` coordinatewise. -/
theorem antitone_dfinPiSetoidSeq {k : ℕ} {Y : Fin k → Type u} {E : ∀ i : Fin k, ℕ → Setoid (Y i)}
    (hE : ∀ i : Fin k, Antitone (E i)) : Antitone (dfinPiSetoidSeq E) :=
  fun _ _ hmn _ _ hfg i ↦ hE i hmn (hfg i)

/-- Well-foundedness and exact supremum rank formula for dependent `Fin k`-products of orbit trees
over nonempty coordinate spaces. -/
theorem isWellFoundedTree_and_treeRank_dfinPiSetoidSeq {k : ℕ} {Y : Fin k → Type u}
    [hY : ∀ i : Fin k, Nonempty (Y i)] {E : ∀ i : Fin k, ℕ → Setoid (Y i)}
    (hE : ∀ i : Fin k, Antitone (E i))
    (hwf : ∀ i : Fin k, IsWellFoundedTree (OrbitTreeRel (E := E i))) :
    IsWellFoundedTree (OrbitTreeRel (E := dfinPiSetoidSeq E)) ∧
      treeRank (OrbitTreeRel (E := dfinPiSetoidSeq E)) =
        Finset.univ.sup (fun i : Fin k ↦ treeRank (OrbitTreeRel (E := E i))) := by
  induction k with
  | zero =>
    have hemp : IsEmpty (OrbitTree (dfinPiSetoidSeq E)) :=
      ⟨fun a ↦ let ⟨f₁, _, f₂, _, hne⟩ := a.2.2; hne (Subsingleton.elim f₁ f₂)⟩
    have hwf0 : IsWellFoundedTree (OrbitTreeRel (E := dfinPiSetoidSeq E)) :=
      ⟨fun a ↦ hemp.elim a⟩
    exact ⟨hwf0, by rw [(treeRank_eq_zero_iff hwf0).mpr hemp]; simp⟩
  | succ k ih =>
    let E' : ∀ i : Fin k, ℕ → Setoid (Y i.succ) := fun i ↦ E i.succ
    have _ : ∀ i : Fin k, Nonempty (Y i.succ) := fun i ↦ hY i.succ
    obtain ⟨hwf_tail, hrank_tail⟩ :=
      ih (Y := fun i ↦ Y i.succ) (E := E') (fun i ↦ hE i.succ) (fun i ↦ hwf i.succ)
    have htail_anti : Antitone (dfinPiSetoidSeq E') :=
      antitone_dfinPiSetoidSeq (fun i ↦ hE i.succ)
    let e : (∀ i : Fin (k + 1), Y i) ≃ Y 0 × (∀ i : Fin k, Y i.succ) :=
      { toFun f := (f 0, fun i ↦ f i.succ)
        invFun p := Fin.cons p.1 p.2
        left_inv f := Fin.cons_self_tail f
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hred : ∀ n : ℕ, IsEquivReduction (dfinPiSetoidSeq E n)
        (prodSetoidSeq (E 0) (dfinPiSetoidSeq E') n) e := fun n f g ↦ by
      change (∀ i : Fin (k + 1), E i n (f i) (g i)) ↔
        E 0 n (f 0) (g 0) ∧ ∀ i : Fin k, E i.succ n (f i.succ) (g i.succ)
      exact Fin.forall_fin_succ
    have hiso := exists_treeIso_orbitTree_of_bijective_uniform_reduction
      (antitone_dfinPiSetoidSeq hE) (antitone_prodSetoidSeq (hE 0) htail_anti) e.bijective hred
    have hwf_prod : IsWellFoundedTree
        (OrbitTreeRel (E := prodSetoidSeq (E 0) (dfinPiSetoidSeq E'))) :=
      (isWellFoundedTree_orbitTreeRel_prod_iff (hE 0) htail_anti).mpr ⟨hwf 0, hwf_tail⟩
    refine ⟨hiso.isWellFoundedTree_iff.mpr hwf_prod, ?_⟩
    rw [treeRank_eq_of_treeIso hiso,
      treeRank_orbitTreeRel_prod_eq_max (hE 0) htail_anti (hwf 0) hwf_tail, hrank_tail]
    refine le_antisymm ?_ (Finset.sup_le fun i _ ↦ ?_)
    · exact max_le
        (Finset.le_sup (f := fun j : Fin (k + 1) ↦ treeRank (OrbitTreeRel (E := E j)))
          (Finset.mem_univ 0))
        (Finset.sup_le fun j _ ↦
          Finset.le_sup (f := fun l : Fin (k + 1) ↦ treeRank (OrbitTreeRel (E := E l)))
            (Finset.mem_univ j.succ))
    · refine Fin.cases (le_max_left _ _) (fun j ↦ ?_) i
      exact (Finset.le_sup (f := fun l : Fin k ↦ treeRank (OrbitTreeRel (E := E l.succ)))
        (Finset.mem_univ j)).trans (le_max_right _ _)

/-- Homogeneous finite-tuple product sequence $E_n^k$ of equivalence relations on
$\mathrm{Fin}\,k \to X$. -/
def piFinSetoidSeq {X : Type u} (k : ℕ) (E : ℕ → Setoid X) : ℕ → Setoid (Fin k → X) :=
  dfinPiSetoidSeq (fun _ : Fin k ↦ E)

/-- Relation characterization for `piFinSetoidSeq`. -/
@[simp]
theorem piFinSetoidSeq_rel {X : Type u} {k : ℕ} {E : ℕ → Setoid X} {n : ℕ}
    {f g : Fin k → X} :
    piFinSetoidSeq k E n f g ↔ ∀ i : Fin k, E n (f i) (g i) :=
  Iff.rfl

/-- For $k \ge 1$, a nonempty space $X$, and a well-founded antitone sequence $E$, the $k$-fold
tuple orbit tree is well-founded and has the same rank as `OrbitTree E`. -/
theorem treeRank_orbitTreeRel_pi_fin_eq {X : Type u} [Nonempty X] {k : ℕ} (hk : 1 ≤ k)
    {E : ℕ → Setoid X} (hE : Antitone E) (hwf : IsWellFoundedTree (OrbitTreeRel (E := E))) :
    IsWellFoundedTree (OrbitTreeRel (E := piFinSetoidSeq k E)) ∧
      treeRank (OrbitTreeRel (E := piFinSetoidSeq k E)) =
        treeRank (OrbitTreeRel (E := E)) := by
  obtain ⟨hwf_pi, hrank_pi⟩ :=
    isWellFoundedTree_and_treeRank_dfinPiSetoidSeq (Y := fun _ : Fin k ↦ X)
      (E := fun _ : Fin k ↦ E) (fun _ ↦ hE) (fun _ ↦ hwf)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  exact ⟨hwf_pi, hrank_pi.trans (Finset.sup_const hne _)⟩

end ProductOrbitTrees

/-! ### 2. Group Orbit Trees and Disjoint Sigma Decomposition -/

section GroupOrbitTrees

universe u v w

/-- The sequence $(E_{G_n}^X)_{n \in \mathbb{N}}$ of orbit equivalence relations on a $G$-space $X$
induced by a sequence $G_{\mathrm{seq}} : \mathbb{N} \to \mathrm{OpenSubgroup}\;G$. -/
def groupOrbitSeq {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G)
    (X : Type v) [MulAction G X] : ℕ → Setoid X :=
  fun n ↦ MulAction.orbitRel (G_seq n).toSubgroup X

/-- Two points $x, y \in X$ are related by `groupOrbitSeq G_seq X n` if and only if $g \cdot x = y$
for some $g \in G_{\mathrm{seq}}(n)$. -/
@[simp]
theorem groupOrbitSeq_rel {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} {X : Type v} [MulAction G X] {n : ℕ} {x y : X} :
    groupOrbitSeq G_seq X n x y ↔ ∃ g ∈ G_seq n, g • x = y := by
  constructor
  · intro h
    obtain ⟨⟨g, hg⟩, hgy⟩ := (MulAction.orbitRel (G_seq n).toSubgroup X).symm h
    exact ⟨g, hg, hgy⟩
  · rintro ⟨g, hg, rfl⟩
    exact (MulAction.orbitRel (G_seq n).toSubgroup X).symm ⟨⟨g, hg⟩, rfl⟩

/-- The equivalence class of $x \in X$ under `groupOrbitSeq G_seq X n` is its $G_n$-orbit. -/
theorem equivClass_groupOrbitSeq {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (X : Type v) [MulAction G X] (n : ℕ) (x : X) :
    equivClass (groupOrbitSeq G_seq X n) x = MulAction.orbit (G_seq n).toSubgroup x := by
  ext y
  simp [mem_equivClass_iff, groupOrbitSeq_rel, MulAction.mem_orbit_iff]

/-- An antitone sequence of open subgroups induces an antitone sequence of orbit equivalence
relations. -/
theorem antitone_groupOrbitSeq {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (hG : Antitone G_seq) (X : Type v) [MulAction G X] :
    Antitone (groupOrbitSeq G_seq X) := fun _ _ hmn _ _ hxy ↦ by
  obtain ⟨g, hg, rfl⟩ := groupOrbitSeq_rel.mp hxy
  exact groupOrbitSeq_rel.mpr ⟨g, hG hmn hg, rfl⟩

/-- The group orbit tree $T_{\mathcal{G}}^X = T_{(E_{G_n}^X)}^X$ of nonsingleton $G_n$-orbits on a
$G$-space $X$. -/
abbrev GroupOrbitTree {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (X : Type v) [MulAction G X] : Type v :=
  OrbitTree (groupOrbitSeq G_seq X)

/-- The upward-growing tree relation on `GroupOrbitTree G_seq X`. -/
abbrev GroupOrbitTreeRel {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (X : Type v) [MulAction G X]
    (a b : GroupOrbitTree G_seq X) : Prop :=
  OrbitTreeRel (E := groupOrbitSeq G_seq X) a b

/-- The augmented group orbit tree $(T_{\mathcal{G}}^X)^+$ with singleton $G_0$-orbits adjoined at
level $0$. -/
abbrev GroupOrbitTreePlus {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (X : Type v) [MulAction G X] : Type v :=
  OrbitTreePlus (groupOrbitSeq G_seq X)

/-- The upward-growing tree relation on `GroupOrbitTreePlus G_seq X`. -/
abbrev GroupOrbitTreePlusRel {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (X : Type v) [MulAction G X]
    (a b : GroupOrbitTreePlus G_seq X) : Prop :=
  OrbitTreePlusRel (E := groupOrbitSeq G_seq X) a b

/-- For an antitone sequence $G_{\mathrm{seq}}$, `GroupOrbitTreeRel` is an upward-growing tree. -/
theorem isTree_groupOrbitTreeRel {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (hG : Antitone G_seq) (X : Type v) [MulAction G X] :
    IsTree (GroupOrbitTreeRel G_seq X) :=
  isTree_orbitTreeRel (antitone_groupOrbitSeq hG X)

/-- For an antitone sequence $G_{\mathrm{seq}}$, `GroupOrbitTreePlusRel` is an upward-growing tree.
-/
theorem isTree_groupOrbitTreePlusRel {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (hG : Antitone G_seq) (X : Type v) [MulAction G X] :
    IsTree (GroupOrbitTreePlusRel G_seq X) :=
  isTree_orbitTreePlusRel (antitone_groupOrbitSeq hG X)

/-- Fiberwise scalar multiplication of $G$ on a dependent sum $\sum_{i : \iota} Y_i$. -/
scoped instance instSMulSigma {G : Type u} {ι : Type v} {Y : ι → Type w}
    [∀ i, SMul G (Y i)] : SMul G (Σ i : ι, Y i) where
  smul g p := ⟨p.1, g • p.2⟩

/-- Scoped simp lemma for fiberwise scalar multiplication on `Sigma`. -/
@[scoped simp, scoped grind =]
theorem sigma_smul_mk {G : Type u} {ι : Type v} {Y : ι → Type w} [∀ i, SMul G (Y i)]
    (g : G) (i : ι) (y : Y i) :
    g • (⟨i, y⟩ : Σ j : ι, Y j) = ⟨i, g • y⟩ :=
  rfl

/-- Fiberwise multiplicative group action of $G$ on a dependent sum $\sum_{i : \iota} Y_i$. -/
scoped instance instMulActionSigma {G : Type u} {ι : Type v} {Y : ι → Type w} [Monoid G]
    [∀ i, MulAction G (Y i)] : MulAction G (Σ i : ι, Y i) where
  one_smul := fun ⟨_, y⟩ ↦ Sigma.ext rfl (heq_of_eq (one_smul G y))
  mul_smul g₁ g₂ := fun ⟨_, y⟩ ↦ Sigma.ext rfl (heq_of_eq (mul_smul g₁ g₂ y))

private def sigmaFiberToGroupOrbitTree {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) {ι : Type v} (Y : ι → Type w) [∀ i, MulAction G (Y i)]
    (i : ι) (a : GroupOrbitTree G_seq (Y i)) : GroupOrbitTree G_seq (Σ j : ι, Y j) := by
  refine ⟨(a.val.1, Sigma.mk i '' a.val.2), ?_⟩
  obtain ⟨⟨y₀, hy₀⟩, hnt⟩ := a.2
  have himg_eq : Sigma.mk i '' equivClass (groupOrbitSeq G_seq (Y i) a.val.1) y₀ =
      equivClass (groupOrbitSeq G_seq (Σ j : ι, Y j) a.val.1) ⟨i, y₀⟩ := by
    ext ⟨j, z⟩
    simp only [Set.mem_image, mem_equivClass_iff, groupOrbitSeq_rel, sigma_smul_mk,
      Sigma.mk.inj_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨g, hg, rfl⟩, rfl, hzw⟩
      cases eq_of_heq hzw; exact ⟨g, hg, rfl, HEq.rfl⟩
    · rintro ⟨g, hg, rfl, hgz⟩
      cases eq_of_heq hgz; exact ⟨g • y₀, ⟨g, hg, rfl⟩, rfl, HEq.rfl⟩
  refine ⟨⟨⟨i, y₀⟩, by rw [hy₀, himg_eq]⟩,
    hnt.image (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩

private theorem exists_sigmaFiberToGroupOrbitTree {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) {ι : Type v} (Y : ι → Type w) [∀ i, MulAction G (Y i)]
    (s : GroupOrbitTree G_seq (Σ j : ι, Y j)) :
    ∃ (i : ι) (a : GroupOrbitTree G_seq (Y i)),
      s = sigmaFiberToGroupOrbitTree G_seq Y i a := by
  obtain ⟨⟨⟨i, y₀⟩, hs_eq⟩, hnt⟩ := s.2
  let C : Set (Y i) := equivClass (groupOrbitSeq G_seq (Y i) s.val.1) y₀
  have hs_img : s.val.2 = Sigma.mk i '' C := by
    rw [hs_eq]; ext ⟨j, z⟩
    simp only [mem_equivClass_iff, groupOrbitSeq_rel, sigma_smul_mk, Sigma.mk.inj_iff,
      Set.mem_image, C]
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, rfl, hgz⟩
      cases eq_of_heq hgz; exact ⟨g • y₀, ⟨g, hg, rfl⟩, rfl, HEq.rfl⟩
    · rintro ⟨w, ⟨g, hg, rfl⟩, rfl, hzw⟩
      cases eq_of_heq hzw; exact ⟨g, hg, rfl, HEq.rfl⟩
  have hC_nt : C.Nontrivial := by
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := hnt
    rw [hs_img] at hp₁ hp₂
    obtain ⟨y₁, hy₁, rfl⟩ := hp₁; obtain ⟨y₂, hy₂, rfl⟩ := hp₂
    exact ⟨y₁, hy₁, y₂, hy₂, fun h ↦ hpne (congrArg (Sigma.mk i) h)⟩
  exact ⟨i, ⟨(s.val.1, C), ⟨⟨y₀, rfl⟩, hC_nt⟩⟩, Subtype.ext (Prod.ext rfl hs_img)⟩

private theorem groupOrbitTreeRel_sigmaFiber_iff {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) {ι : Type v} (Y : ι → Type w) [∀ i, MulAction G (Y i)]
    {i j : ι} {a : GroupOrbitTree G_seq (Y i)} {b : GroupOrbitTree G_seq (Y j)} :
    GroupOrbitTreeRel G_seq (Σ k : ι, Y k)
      (sigmaFiberToGroupOrbitTree G_seq Y i a)
      (sigmaFiberToGroupOrbitTree G_seq Y j b) ↔
      ∃ h : i = j, GroupOrbitTreeRel G_seq (Y j) (h ▸ a) b := by
  constructor
  · rintro ⟨hlt, hsub⟩
    obtain ⟨z, hz⟩ := b.2.2.nonempty
    obtain ⟨_, -, heq⟩ := hsub ⟨z, hz, rfl⟩
    have hij : i = j := (Sigma.mk.inj_iff.mp heq).1
    subst hij
    refine ⟨rfl, hlt, fun w hw ↦ ?_⟩
    obtain ⟨w', hw', hw_eq⟩ := hsub ⟨w, hw, rfl⟩
    exact eq_of_heq (Sigma.mk.inj_iff.mp hw_eq).2 ▸ hw'
  · rintro ⟨rfl, hlt, hsub⟩
    exact ⟨hlt, Set.image_mono hsub⟩

/-- Well-foundedness of the group orbit tree on a disjoint union $\sum_{i : \iota} Y_i$ is
equivalent to well-foundedness on every fiber $Y_i$. -/
theorem isWellFoundedTree_groupOrbitTreeRel_sigma_iff {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) {ι : Type v} (Y : ι → Type w) [∀ i, MulAction G (Y i)] :
    IsWellFoundedTree (GroupOrbitTreeRel G_seq (Σ i : ι, Y i)) ↔
      ∀ i : ι, IsWellFoundedTree (GroupOrbitTreeRel G_seq (Y i)) := by
  refine ⟨fun hwf i ↦ IsTreeOrderPreserving.isWellFoundedTree
    (φ := sigmaFiberToGroupOrbitTree G_seq Y i)
    (fun _ _ hab ↦ (groupOrbitTreeRel_sigmaFiber_iff G_seq Y).mpr ⟨rfl, hab⟩) hwf, fun hwf ↦ ?_⟩
  rw [isWellFoundedTree_iff_no_strictMono_chain]
  rintro ⟨f, hf⟩
  choose idx node hnode using fun r : ℕ ↦ exists_sigmaFiberToGroupOrbitTree G_seq Y (f r)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, idx 0 = i₀ := ⟨idx 0, rfl⟩
  have hidx_eq : ∀ r : ℕ, idx r = i₀ := fun r ↦ by
    induction r with
    | zero => exact hi₀
    | succ r ih =>
      have hrel := hf r
      rw [hnode r, hnode (r + 1), groupOrbitTreeRel_sigmaFiber_iff] at hrel
      exact hrel.1.symm.trans ih
  have hcast : ∀ {j : ι} (hj : j = i₀) (a : GroupOrbitTree G_seq (Y j)),
      sigmaFiberToGroupOrbitTree G_seq Y j a =
        sigmaFiberToGroupOrbitTree G_seq Y i₀ (hj ▸ a) := by
    rintro _ rfl _; rfl
  let g : ℕ → GroupOrbitTree G_seq (Y i₀) := fun r ↦ (hidx_eq r) ▸ node r
  have hg_eq : ∀ r : ℕ, f r = sigmaFiberToGroupOrbitTree G_seq Y i₀ (g r) :=
    fun r ↦ (hnode r).trans (hcast (hidx_eq r) (node r))
  refine (isWellFoundedTree_iff_no_strictMono_chain.mp (hwf i₀)) ⟨g, fun r ↦ ?_⟩
  have hrel := hf r
  rw [hg_eq r, hg_eq (r + 1), groupOrbitTreeRel_sigmaFiber_iff] at hrel
  obtain ⟨h, hr⟩ := hrel; cases h; exact hr

private theorem lift_treeNodeRank_sigmaFiberToGroupOrbitTree {G : Type u} [Group G]
    [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G) {ι : Type v} (Y : ι → Type w)
    [∀ i, MulAction G (Y i)]
    (hwf : ∀ i : ι, IsWellFoundedTree (GroupOrbitTreeRel G_seq (Y i)))
    (i : ι) (a : GroupOrbitTree G_seq (Y i)) :
    treeNodeRank (GroupOrbitTreeRel G_seq (Σ j : ι, Y j))
        (sigmaFiberToGroupOrbitTree G_seq Y i a) =
      Ordinal.lift.{v} (treeNodeRank (GroupOrbitTreeRel G_seq (Y i)) a) := by
  have hwf_sig : IsWellFoundedTree (GroupOrbitTreeRel G_seq (Σ j : ι, Y j)) :=
    (isWellFoundedTree_groupOrbitTreeRel_sigma_iff G_seq Y).mpr hwf
  have hsucc_lift : ∀ x : Ordinal.{w},
      Ordinal.lift.{v} (Order.succ x) = Order.succ (Ordinal.lift.{v} x) := fun x ↦ by
    rw [Order.succ_eq_add_one, Ordinal.lift_add, Ordinal.lift_one, ← Order.succ_eq_add_one]
  induction a using (hwf i).induction with
  | h a ih =>
    rw [treeNodeRank_eq hwf_sig, treeNodeRank_eq (hwf i) a,
      TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
    refine le_antisymm (Ordinal.iSup_le fun s ↦ ?_) (Ordinal.iSup_le fun b ↦ ?_)
    · obtain ⟨j, b, hs_eq⟩ := exists_sigmaFiberToGroupOrbitTree G_seq Y s.1
      obtain ⟨hij, hab⟩ := (groupOrbitTreeRel_sigmaFiber_iff G_seq Y).mp (hs_eq ▸ s.2)
      subst hij
      rw [hs_eq, ih b hab, ← hsucc_lift]
      exact Ordinal.le_iSup
        (fun c : {c : GroupOrbitTree G_seq (Y i) // GroupOrbitTreeRel G_seq (Y i) a c} ↦
          Ordinal.lift.{v} (Order.succ (treeNodeRank (GroupOrbitTreeRel G_seq (Y i)) c.1)))
        ⟨b, hab⟩
    · have hab_sig : GroupOrbitTreeRel G_seq (Σ k, Y k)
          (sigmaFiberToGroupOrbitTree G_seq Y i a)
          (sigmaFiberToGroupOrbitTree G_seq Y i b.1) :=
        (groupOrbitTreeRel_sigmaFiber_iff G_seq Y).mpr ⟨rfl, b.2⟩
      rw [hsucc_lift, ← ih b.1 b.2]
      exact Ordinal.le_iSup
        (fun s : {s : GroupOrbitTree G_seq (Σ k, Y k) //
            GroupOrbitTreeRel G_seq (Σ k, Y k) (sigmaFiberToGroupOrbitTree G_seq Y i a) s} ↦
          Order.succ (treeNodeRank (GroupOrbitTreeRel G_seq (Σ k, Y k)) s.1))
        ⟨sigmaFiberToGroupOrbitTree G_seq Y i b.1, hab_sig⟩

/-- Universe-polymorphic supremum rank formula for a well-founded disjoint union of group orbit
trees. -/
theorem lift_treeRank_groupOrbitTreeRel_sigma_eq_iSup {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) {ι : Type v} (Y : ι → Type w) [∀ i, MulAction G (Y i)]
    (hwf : ∀ i : ι, IsWellFoundedTree (GroupOrbitTreeRel G_seq (Y i))) :
    treeRank (GroupOrbitTreeRel G_seq (Σ i : ι, Y i)) =
      ⨆ i : ι, Ordinal.lift.{v} (treeRank (GroupOrbitTreeRel G_seq (Y i))) := by
  have hwf_sig : IsWellFoundedTree (GroupOrbitTreeRel G_seq (Σ i : ι, Y i)) :=
    (isWellFoundedTree_groupOrbitTreeRel_sigma_iff G_seq Y).mpr hwf
  have _ : Small.{max v w} ι := ⟨ULift.{w} ι, ⟨Equiv.ulift.symm⟩⟩
  apply le_antisymm
  · rw [treeRank_eq hwf_sig]
    refine Ordinal.iSup_le fun s ↦ ?_
    obtain ⟨i, a, rfl⟩ := exists_sigmaFiberToGroupOrbitTree G_seq Y s
    rw [lift_treeNodeRank_sigmaFiberToGroupOrbitTree G_seq Y hwf i a]
    have hlt : Ordinal.lift.{v} (treeNodeRank (GroupOrbitTreeRel G_seq (Y i)) a) <
        Ordinal.lift.{v} (treeRank (GroupOrbitTreeRel G_seq (Y i))) :=
      Ordinal.lift_lt.mpr (treeNodeRank_lt_treeRank (hwf i) a)
    exact (Order.succ_le_of_lt hlt).trans
      (Ordinal.le_iSup (fun j : ι ↦ Ordinal.lift.{v} (treeRank (GroupOrbitTreeRel G_seq (Y j)))) i)
  · refine Ordinal.iSup_le fun i ↦ ?_
    rw [treeRank_eq (hwf i), TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun a ↦ ?_
    rw [Order.succ_eq_add_one, Ordinal.lift_add, Ordinal.lift_one, ← Order.succ_eq_add_one,
      ← lift_treeNodeRank_sigmaFiberToGroupOrbitTree G_seq Y hwf i a]
    exact Order.succ_le_of_lt (treeNodeRank_lt_treeRank hwf_sig _)

/-- Same-universe supremum rank formula for a well-founded disjoint union $\sum_{i : \iota} Y_i$ of
$G$-spaces. -/
theorem treeRank_groupOrbitTreeRel_sigma_eq_iSup {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) {ι : Type v} (Y : ι → Type v) [∀ i, MulAction G (Y i)]
    (hwf : ∀ i : ι, IsWellFoundedTree (GroupOrbitTreeRel G_seq (Y i))) :
    treeRank (GroupOrbitTreeRel G_seq (Σ i : ι, Y i)) =
      ⨆ i : ι, treeRank (GroupOrbitTreeRel G_seq (Y i)) := by
  simpa only [Ordinal.lift_id] using lift_treeRank_groupOrbitTreeRel_sigma_eq_iSup G_seq Y hwf

/-- Countably indexed supremum rank formula for $\sum_{n : \mathbb{N}} Y_n$. -/
theorem treeRank_groupOrbitTreeRel_sigma_nat_eq_iSup {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (Y : ℕ → Type v) [∀ n, MulAction G (Y n)]
    (hwf : ∀ n : ℕ, IsWellFoundedTree (GroupOrbitTreeRel G_seq (Y n))) :
    treeRank (GroupOrbitTreeRel G_seq (Σ n : ℕ, Y n)) =
      ⨆ n : ℕ, treeRank (GroupOrbitTreeRel G_seq (Y n)) := by
  simpa only [Ordinal.lift_uzero] using lift_treeRank_groupOrbitTreeRel_sigma_eq_iSup G_seq Y hwf

end GroupOrbitTrees

/-! ### 3. Canonical Coset Space `CanonCosetSpace` and `dgnbRank` -/

section CanonCosetSpace

universe u v

/-- For any open subgroup $U$ of a topological group $G$, the coset space $G / U$ carries the
discrete topology. -/
theorem discreteTopology_quotient_openSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (U : OpenSubgroup G) : DiscreteTopology (G ⧸ U.toSubgroup) :=
  QuotientGroup.discreteTopology U.isOpen

/-- For any open subgroup $U$ of a topological group $G$, the left-coset action of $G$ on $G / U$ is
jointly continuous. -/
theorem continuousSMul_quotient_openSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (U : OpenSubgroup G) : ContinuousSMul G (G ⧸ U.toSubgroup) := by
  have _ : DiscreteTopology (G ⧸ U.toSubgroup) := discreteTopology_quotient_openSubgroup U
  exact ⟨continuous_prod_of_discrete_right.mpr fun q ↦
    Subgroup.continuous_smul_const U.toSubgroup q⟩

/-- Over a separable topological group $G$, the coset space $G / U$ of any open subgroup $U$ is
countable. -/
theorem countable_quotient_openSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [TopologicalSpace.SeparableSpace G] (U : OpenSubgroup G) :
    Countable (G ⧸ U.toSubgroup) := by
  have _ : DiscreteTopology (G ⧸ U.toSubgroup) := discreteTopology_quotient_openSubgroup U
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense G
  refine Set.countable_univ_iff.mp ((hD_cnt.image (QuotientGroup.mk : G → G ⧸ U.toSubgroup)).mono
    fun q _ ↦ ?_)
  have hopen : IsOpen ((QuotientGroup.mk : G → G ⧸ U.toSubgroup) ⁻¹' {q}) :=
    (isOpen_discrete ({q} : Set (G ⧸ U.toSubgroup))).preimage QuotientGroup.continuous_mk
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨d, hd_pre, hdD⟩ := hD_dense.inter_open_nonempty _ hopen ⟨g, rfl⟩
  exact ⟨d, hdD, hd_pre.symm ▸ rfl⟩

/-- The canonical coset space $X(\mathcal{G}) = \bigsqcup_{n \in \mathbb{N}} G / G_n$ of a sequence
of open subgroups $G_{\mathrm{seq}} : \mathbb{N} \to \mathrm{OpenSubgroup}\;G$. -/
def CanonCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) : Type u :=
  Σ n : ℕ, G ⧸ (G_seq n).toSubgroup

/-- Constructor for `CanonCosetSpace G_seq` injecting fiber $n$. -/
def CanonCosetSpace.mk {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (n : ℕ) (q : G ⧸ (G_seq n).toSubgroup) :
    CanonCosetSpace G_seq :=
  ⟨n, q⟩

/-- Disjoint-union topology on `CanonCosetSpace G_seq`. -/
instance instTopologicalSpaceCanonCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) : TopologicalSpace (CanonCosetSpace G_seq) :=
  inferInstanceAs (TopologicalSpace (Σ n : ℕ, G ⧸ (G_seq n).toSubgroup))

/-- Discrete topology on `CanonCosetSpace G_seq`. -/
instance instDiscreteTopologyCanonCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (G_seq : ℕ → OpenSubgroup G) :
    DiscreteTopology (CanonCosetSpace G_seq) := by
  have _ : ∀ n : ℕ, DiscreteTopology (G ⧸ (G_seq n).toSubgroup) :=
    fun n ↦ discreteTopology_quotient_openSubgroup (G_seq n)
  exact inferInstanceAs (DiscreteTopology (Σ n : ℕ, G ⧸ (G_seq n).toSubgroup))

/-- Fiberwise left-coset action of $G$ on `CanonCosetSpace G_seq`. -/
instance instMulActionCanonCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) : MulAction G (CanonCosetSpace G_seq) :=
  inferInstanceAs (MulAction G (Σ n : ℕ, G ⧸ (G_seq n).toSubgroup))

/-- Simp lemma for the $G$-action on `CanonCosetSpace.mk`. -/
@[simp, grind =]
theorem CanonCosetSpace.smul_mk {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (g : G) (n : ℕ) (q : G ⧸ (G_seq n).toSubgroup) :
    g • CanonCosetSpace.mk n q = CanonCosetSpace.mk n (g • q) :=
  rfl

/-- Joint continuity of the $G$-action on `CanonCosetSpace G_seq`. -/
instance instContinuousSMulCanonCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (G_seq : ℕ → OpenSubgroup G) :
    ContinuousSMul G (CanonCosetSpace G_seq) where
  continuous_smul :=
    continuous_prod_of_discrete_right.mpr fun ⟨n, q⟩ ↦
      continuous_sigmaMk.comp (Subgroup.continuous_smul_const (G_seq n).toSubgroup q)

/-- `CanonCosetSpace G_seq` is inhabited at fiber $0$. -/
instance instNonemptyCanonCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) : Nonempty (CanonCosetSpace G_seq) :=
  ⟨CanonCosetSpace.mk 0 (QuotientGroup.mk 1)⟩

/-- Over a separable topological group $G$, `CanonCosetSpace G_seq` is countable. -/
instance instCountableCanonCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [TopologicalSpace.SeparableSpace G] (G_seq : ℕ → OpenSubgroup G) :
    Countable (CanonCosetSpace G_seq) := by
  have _ : ∀ n : ℕ, Countable (G ⧸ (G_seq n).toSubgroup) :=
    fun n ↦ countable_quotient_openSubgroup (G_seq n)
  exact inferInstanceAs (Countable (Σ n : ℕ, G ⧸ (G_seq n).toSubgroup))

/-- Over a separable topological group $G$, `CanonCosetSpace G_seq` is a countable discrete Polish
space. -/
instance instPolishSpaceCanonCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [TopologicalSpace.SeparableSpace G] (G_seq : ℕ → OpenSubgroup G) :
    PolishSpace (CanonCosetSpace G_seq) :=
  inferInstance

/-- The canonical basis rank $\rho(\mathcal{G}) = \rho(T_{\mathcal{G}}^{X(\mathcal{G})})$ of a
sequence $G_{\mathrm{seq}} : \mathbb{N} \to \mathrm{OpenSubgroup}\;G$. -/
noncomputable def dgnbRank {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) : Ordinal.{u} :=
  treeRank (GroupOrbitTreeRel (G_seq := G_seq) (X := CanonCosetSpace G_seq))

/-- Definitional unfolding of `dgnbRank`. -/
theorem dgnbRank_def {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G) :
    dgnbRank G_seq =
      treeRank (GroupOrbitTreeRel (G_seq := G_seq) (X := CanonCosetSpace G_seq)) :=
  rfl

/-- Well-foundedness of `CanonCosetSpace G_seq` decomposes fiberwise across $G / G_n$. -/
theorem isWellFoundedTree_canonCosetSpace_iff {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) :
    IsWellFoundedTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) ↔
      ∀ n : ℕ, IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ (G_seq n).toSubgroup)) :=
  isWellFoundedTree_groupOrbitTreeRel_sigma_iff G_seq (fun n : ℕ ↦ G ⧸ (G_seq n).toSubgroup)

/-- When `CanonCosetSpace G_seq` has a well-founded orbit tree, `dgnbRank G_seq` equals the supremum
of the fiber orbit-tree ranks $\rho(T_{\mathcal{G}}^{G / G_n})$. -/
theorem dgnbRank_eq_iSup {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G}
    (hwf : IsWellFoundedTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq))) :
    dgnbRank G_seq =
      ⨆ n : ℕ, treeRank (GroupOrbitTreeRel G_seq (G ⧸ (G_seq n).toSubgroup)) :=
  treeRank_groupOrbitTreeRel_sigma_nat_eq_iSup G_seq (fun n : ℕ ↦ G ⧸ (G_seq n).toSubgroup)
    ((isWellFoundedTree_canonCosetSpace_iff G_seq).mp hwf)

/-- Over a separable topological group $G$, `dgnbRank G_seq` is strictly bounded by $\omega_1$. -/
theorem dgnbRank_lt_omega_one {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [TopologicalSpace.SeparableSpace G] (G_seq : ℕ → OpenSubgroup G) :
    dgnbRank G_seq < Ordinal.omega 1 := by
  by_cases hwf : IsWellFoundedTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq))
  · have hlt := treeRank_lt_omega_one hwf
    rwa [Cardinal.ord_aleph] at hlt
  · rw [dgnbRank_def, treeRank_def, relRank_of_not_wellFounded hwf]
    exact (Cardinal.isSuccLimit_omega 1).bot_lt

private theorem isTreeIso_orbitTree_of_equiv_reduction {X : Type u} {Y : Type v}
    {E : ℕ → Setoid X} {F : ℕ → Setoid Y} (e : X ≃ Y)
    (hred : ∀ n : ℕ, IsEquivReduction (E n) (F n) e) :
    IsTreeIso (OrbitTreeRel (E := E)) (OrbitTreeRel (E := F)) := by
  have himg : ∀ (n : ℕ) (x : X), e '' equivClass (E n) x = equivClass (F n) (e x) := fun n x ↦ by
    ext y; refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨z, hz, rfl⟩; exact (hred n).mp hz
    · exact (hred n).mpr (by rwa [e.apply_symm_apply])
  let φ : OrbitTree E → OrbitTree F := fun a ↦
    ⟨(a.val.1, e '' a.val.2), by
      obtain ⟨⟨x, hx⟩, hnt⟩ := a.2
      exact ⟨⟨e x, by rw [hx, himg]⟩, hnt.image e.injective⟩⟩
  refine ⟨φ, ⟨fun a b heq ↦ ?_, fun b ↦ ?_⟩, fun a b ↦ ?_⟩
  · exact Subtype.ext (Prod.ext (congrArg (fun u : OrbitTree F ↦ u.val.1) heq)
      ((e.image_eq_iff_eq _ _).mp (congrArg (fun u : OrbitTree F ↦ u.val.2) heq)))
  · obtain ⟨⟨y, hy⟩, hnt⟩ := b.2
    have himg' : e '' equivClass (E b.val.1) (e.symm y) = b.val.2 := by
      rw [himg, e.apply_symm_apply, hy]
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hnt
    rw [← himg'] at hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := hy₁; obtain ⟨x₂, hx₂, rfl⟩ := hy₂
    have hns : IsNonsingletonEquivClass (E b.val.1) (equivClass (E b.val.1) (e.symm y)) :=
      ⟨⟨e.symm y, rfl⟩, ⟨x₁, hx₁, x₂, hx₂, fun h ↦ hne (congrArg e h)⟩⟩
    exact ⟨⟨(b.val.1, equivClass (E b.val.1) (e.symm y)), hns⟩, Subtype.ext (Prod.ext rfl himg')⟩
  · rw [orbitTreeRel_iff, orbitTreeRel_iff]
    exact and_congr_right fun _ ↦ (Set.image_subset_image_iff e.injective).symm

/-- Cross-universe invariance of `dgnbRank` along a topological group isomorphism
$e : G \simeq_{\mathrm{t}}^* H$. -/
theorem lift_dgnbRank_eq_of_continuousMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) (G_seq : ℕ → OpenSubgroup G) :
    Ordinal.lift.{v} (dgnbRank G_seq) =
      Ordinal.lift.{u}
        (dgnbRank (fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous)) := by
  let H_seq : ℕ → OpenSubgroup H :=
    fun n ↦ (G_seq n).comap e.symm.toMonoidHom e.symm.continuous
  let eqvFiber : ∀ n : ℕ, G ⧸ (G_seq n).toSubgroup ≃ H ⧸ (H_seq n).toSubgroup := fun n ↦
    { toFun := Quotient.map' e fun g₁ g₂ h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        change e.symm ((e g₁)⁻¹ * e g₂) ∈ G_seq n
        simpa [map_mul, map_inv] using h
      invFun := Quotient.map' e.symm fun h₁ h₂ h ↦ by
        rw [QuotientGroup.leftRel_apply] at h ⊢
        change (e.symm h₁)⁻¹ * e.symm h₂ ∈ G_seq n
        have h' : e.symm (h₁⁻¹ * h₂) ∈ G_seq n := h
        simpa [map_mul, map_inv] using h'
      left_inv q := by obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; simp
      right_inv q := by obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q; simp }
  let eqv : CanonCosetSpace G_seq ≃ CanonCosetSpace H_seq := Equiv.sigmaCongrRight eqvFiber
  have hred : ∀ n : ℕ, IsEquivReduction (groupOrbitSeq G_seq (CanonCosetSpace G_seq) n)
      (groupOrbitSeq H_seq (CanonCosetSpace H_seq) n) eqv := by
    intro n ⟨k₁, q₁⟩ ⟨k₂, q₂⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    constructor
    · intro hxy
      obtain ⟨g, hg, heq⟩ := groupOrbitSeq_rel.mp hxy
      have hk : k₁ = k₂ := (Sigma.mk.inj_iff.mp heq).1
      subst hk
      have hq : g • (QuotientGroup.mk g₁ : G ⧸ (G_seq k₁).toSubgroup) = QuotientGroup.mk g₂ :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hrel : (g * g₁)⁻¹ * g₂ ∈ G_seq k₁ := QuotientGroup.eq.mp hq
      have hmem : e g ∈ H_seq n := by change e.symm (e g) ∈ G_seq n; simpa using hg
      refine groupOrbitSeq_rel.mpr ⟨e g, hmem, Sigma.ext rfl (heq_of_eq ?_)⟩
      change QuotientGroup.mk (e g * e g₁) = (QuotientGroup.mk (e g₂) : H ⧸ (H_seq k₁).toSubgroup)
      rw [QuotientGroup.eq]
      change e.symm ((e g * e g₁)⁻¹ * e g₂) ∈ G_seq k₁
      simpa [map_mul, map_inv, mul_assoc] using hrel
    · intro hxy
      obtain ⟨h, hh, heq⟩ := groupOrbitSeq_rel.mp hxy
      have hk : k₁ = k₂ := (Sigma.mk.inj_iff.mp heq).1
      subst hk
      have hq : h • (QuotientGroup.mk (e g₁) : H ⧸ (H_seq k₁).toSubgroup) =
          QuotientGroup.mk (e g₂) :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hrelH : e.symm ((h * e g₁)⁻¹ * e g₂) ∈ G_seq k₁ := QuotientGroup.eq.mp hq
      refine groupOrbitSeq_rel.mpr ⟨e.symm h, hh, Sigma.ext rfl (heq_of_eq ?_)⟩
      change QuotientGroup.mk (e.symm h * g₁) = (QuotientGroup.mk g₂ : G ⧸ (G_seq k₁).toSubgroup)
      rw [QuotientGroup.eq]
      simpa [map_mul, map_inv, mul_assoc] using hrelH
  exact lift_treeRank_eq_of_treeIso (isTreeIso_orbitTree_of_equiv_reduction eqv hred)

/-- For any subgroup $H$ of $G$, if $G_{\mathrm{seq}}(0) = \top$ and the orbit tree on $G / H$ is
well-founded, then its rank is either $0$ or a successor ordinal. -/
theorem treeRank_groupOrbitTreeRel_quotient_eq_zero_or_succ {G : Type u} [Group G]
    [TopologicalSpace G] {G_seq : ℕ → OpenSubgroup G} (h0 : G_seq 0 = ⊤) (H : Subgroup G)
    (hwf : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ H))) :
    treeRank (GroupOrbitTreeRel G_seq (G ⧸ H)) = 0 ∨
      ∃ γ : Ordinal.{u}, treeRank (GroupOrbitTreeRel G_seq (G ⧸ H)) = Order.succ γ := by
  rcases subsingleton_or_nontrivial (G ⧸ H) with hsub | hnt
  · exact Or.inl ((treeRank_eq_zero_iff hwf).mpr
      ⟨fun a ↦ let ⟨q₁, _, q₂, _, hne⟩ := a.2.2; hne (Subsingleton.elim q₁ q₂)⟩)
  · have huniv : equivClass (groupOrbitSeq G_seq (G ⧸ H) 0) (QuotientGroup.mk 1) = Set.univ := by
      ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [mem_equivClass_iff, groupOrbitSeq_rel, Set.mem_univ, iff_true]
      exact ⟨g, h0 ▸ trivial, by simp⟩
    let r₀ : GroupOrbitTree G_seq (G ⧸ H) :=
      ⟨(0, Set.univ), ⟨⟨QuotientGroup.mk 1, huniv.symm⟩, Set.nontrivial_univ⟩⟩
    refine Or.inr ⟨treeNodeRank (GroupOrbitTreeRel G_seq (G ⧸ H)) r₀, ?_⟩
    rw [treeRank_eq hwf]
    refine le_antisymm (Ordinal.iSup_le fun a ↦ ?_)
      (Ordinal.le_iSup
        (fun x : GroupOrbitTree G_seq (G ⧸ H) ↦
          Order.succ (treeNodeRank (GroupOrbitTreeRel G_seq (G ⧸ H)) x)) r₀)
    rcases Nat.eq_zero_or_pos a.val.1 with ha0 | hapos
    · have ha_eq : a = r₀ := by
        refine Subtype.ext (Prod.ext ha0 ?_)
        obtain ⟨x, hx⟩ := a.2.1
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        rw [ha0] at hx
        change a.val.2 = Set.univ
        rw [hx, ← huniv, equivClass_eq_iff, groupOrbitSeq_rel]
        exact ⟨g⁻¹, h0 ▸ trivial, by simp⟩
      rw [ha_eq]
    · exact Order.succ_le_succ
        (treeNodeRank_lt_of_rel hwf (s := r₀) (t := a) ⟨hapos, Set.subset_univ _⟩).le

/-- For any subgroup $H \le G$ and limit ordinal $l$, if $G_{\mathrm{seq}}(0) = \top$ and
$\rho(T_{\mathcal{G}}^{G / H}) \le l$ on a well-founded orbit tree, then the strict inequality
$\rho(T_{\mathcal{G}}^{G / H}) < l$ holds. -/
theorem treeRank_groupOrbitTreeRel_quotient_lt_of_isSuccLimit {G : Type u} [Group G]
    [TopologicalSpace G] {G_seq : ℕ → OpenSubgroup G} (h0 : G_seq 0 = ⊤) (H : Subgroup G)
    (hwf : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ H))) {l : Ordinal.{u}}
    (hl : Order.IsSuccLimit l)
    (hle : treeRank (GroupOrbitTreeRel G_seq (G ⧸ H)) ≤ l) :
    treeRank (GroupOrbitTreeRel G_seq (G ⧸ H)) < l := by
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rcases treeRank_groupOrbitTreeRel_quotient_eq_zero_or_succ h0 H hwf with hzero | ⟨γ, hsucc⟩
  · exact hl.bot_lt.ne' (heq.symm.trans hzero)
  · have hl_eq : l = Order.succ γ := heq.symm.trans hsucc
    have hlt : γ < l := by rw [hl_eq]; exact Order.lt_succ γ
    exact (hl.succ_lt hlt).ne hl_eq.symm

end CanonCosetSpace

/-! ### 4. Discrete $G$-Space Domination and CLI Well-Foundedness Characterization -/

section DominationAndCLI

universe u v

/-- Point stabilizers in a discrete continuous $G$-space are open subgroups of $G$. -/
theorem isOpen_stabilizer_of_discrete {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] (x : X) :
    IsOpen (MulAction.stabilizer G x : Set G) := by
  have heq : (MulAction.stabilizer G x : Set G) = (fun g : G ↦ g • x) ⁻¹' {x} := rfl
  rw [heq]
  exact (isOpen_discrete ({x} : Set X)).preimage (continuous_id.smul continuous_const)

/-- For any `IsDGNB` sequence $G_{\mathrm{seq}}$ and any point $x$ of a discrete continuous
$G$-space $X$, some $G_{\mathrm{seq}}(k)$ stabilizes $x$. -/
theorem IsDGNB.exists_le_stabilizer {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) [TopologicalSpace X] [DiscreteTopology X]
    [MulAction G X] [ContinuousSMul G X] (x : X) :
    ∃ k : ℕ, (G_seq k).toSubgroup ≤ MulAction.stabilizer G x :=
  hG.exists_le_openSubgroup ⟨MulAction.stabilizer G x, isOpen_stabilizer_of_discrete x⟩

private def orbitQuotientMap {G : Type u} {X : Type v} [Group G] [MulAction G X]
    {H : Subgroup G} {x₀ : X} (hH : H ≤ MulAction.stabilizer G x₀) (q : G ⧸ H) : X :=
  Quotient.liftOn' q (fun g : G ↦ g • x₀) fun g₁ g₂ hrel ↦ by
    have hfix : (g₁⁻¹ * g₂) • x₀ = x₀ := hH (QuotientGroup.leftRel_apply.mp hrel)
    calc g₁ • x₀ = g₁ • ((g₁⁻¹ * g₂) • x₀) := by rw [hfix]
      _ = g₂ • x₀ := by simp [mul_smul]

private theorem orbitQuotientMap_mk {G : Type u} {X : Type v} [Group G] [MulAction G X]
    {H : Subgroup G} {x₀ : X} (hH : H ≤ MulAction.stabilizer G x₀) (g : G) :
    orbitQuotientMap hH (QuotientGroup.mk g) = g • x₀ :=
  rfl

private theorem orbitQuotientMap_smul {G : Type u} {X : Type v} [Group G] [MulAction G X]
    {H : Subgroup G} {x₀ : X} (hH : H ≤ MulAction.stabilizer G x₀) (g : G) (q : G ⧸ H) :
    orbitQuotientMap hH (g • q) = g • orbitQuotientMap hH q := by
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q
  exact mul_smul g g' x₀

private theorem isNonsingleton_quotient_of_mem_orbit {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace G] {G_seq : ℕ → OpenSubgroup G} [MulAction G X] {H : Subgroup G} {x₀ : X}
    (hH : H ≤ MulAction.stabilizer G x₀) (s : GroupOrbitTree G_seq X) {y : G ⧸ H}
    (hy : orbitQuotientMap hH y ∈ s.val.2) :
    IsNonsingletonEquivClass (groupOrbitSeq G_seq (G ⧸ H) s.val.1)
      (equivClass (groupOrbitSeq G_seq (G ⧸ H) s.val.1) y) := by
  have hs_eq : s.val.2 = equivClass (groupOrbitSeq G_seq X s.val.1) (orbitQuotientMap hH y) :=
    eq_equivClass_of_mem s.2.1 hy
  obtain ⟨z, hz, hzne⟩ := s.2.2.exists_ne (orbitQuotientMap hH y)
  rw [hs_eq, mem_equivClass_iff, groupOrbitSeq_rel] at hz
  obtain ⟨u, hu, rfl⟩ := hz
  refine isNonsingletonEquivClass_equivClass_iff.mpr ⟨u • y, fun heq ↦ hzne ?_, ?_⟩
  · rw [← orbitQuotientMap_smul hH u y, heq]
  · exact groupOrbitSeq_rel.mpr ⟨u, hu, rfl⟩

private theorem lift_step_orbitQuotientMap {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace G] {G_seq : ℕ → OpenSubgroup G} (hG : Antitone G_seq) [MulAction G X]
    {H : Subgroup G} {x₀ : X} (hH : H ≤ MulAction.stabilizer G x₀)
    {s s' : GroupOrbitTree G_seq X} (hss' : GroupOrbitTreeRel G_seq X s s') {y : G ⧸ H}
    (hy : orbitQuotientMap hH y ∈ s.val.2) :
    ∃ (y' : G ⧸ H) (hy' : orbitQuotientMap hH y' ∈ s'.val.2),
      GroupOrbitTreeRel G_seq (G ⧸ H)
        ⟨(s.val.1, equivClass (groupOrbitSeq G_seq (G ⧸ H) s.val.1) y),
          isNonsingleton_quotient_of_mem_orbit hH s hy⟩
        ⟨(s'.val.1, equivClass (groupOrbitSeq G_seq (G ⧸ H) s'.val.1) y'),
          isNonsingleton_quotient_of_mem_orbit hH s' hy'⟩ := by
  obtain ⟨z', hz'⟩ := s'.2.2.nonempty
  have hs_eq : s.val.2 = equivClass (groupOrbitSeq G_seq X s.val.1) (orbitQuotientMap hH y) :=
    eq_equivClass_of_mem s.2.1 hy
  obtain ⟨u, hu, rfl⟩ := groupOrbitSeq_rel.mp (hs_eq ▸ hss'.2 hz')
  have hy' : orbitQuotientMap hH (u • y) ∈ s'.val.2 := by rwa [orbitQuotientMap_smul]
  refine ⟨u • y, hy', hss'.1, fun q hq ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := groupOrbitSeq_rel.mp hq
  exact groupOrbitSeq_rel.mpr ⟨w * u, (G_seq s.val.1).toSubgroup.mul_mem
    (hG hss'.1.le hw) hu, mul_smul w u y⟩

/-- If `CanonCosetSpace G_seq` has a well-founded group orbit tree for an `IsDGNB` sequence
$G_{\mathrm{seq}}$, then every discrete continuous $G$-space $X$ has a well-founded group orbit
tree. -/
theorem isWellFoundedTree_of_canonCosetSpace {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    (hwf : IsWellFoundedTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)))
    [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] :
    IsWellFoundedTree (GroupOrbitTreeRel G_seq X) := by
  rw [isWellFoundedTree_iff_no_strictMono_chain]
  rintro ⟨f, hf⟩
  obtain ⟨x₀, hx₀⟩ := (f 0).2.2.nonempty
  obtain ⟨k, hk⟩ := hG.exists_le_stabilizer x₀
  have hwf_k : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup)) :=
    (isWellFoundedTree_canonCosetSpace_iff G_seq).mp hwf k
  let step : ∀ r : ℕ, { y : G ⧸ (G_seq k).toSubgroup // orbitQuotientMap hk y ∈ (f r).val.2 } →
      { y' : G ⧸ (G_seq k).toSubgroup // orbitQuotientMap hk y' ∈ (f (r + 1)).val.2 } :=
    fun r ⟨y, hy⟩ ↦
      ⟨(lift_step_orbitQuotientMap hG.antitone hk (hf r) hy).choose,
       (lift_step_orbitQuotientMap hG.antitone hk (hf r) hy).choose_spec.1⟩
  let yseq : ∀ r : ℕ, { y : G ⧸ (G_seq k).toSubgroup // orbitQuotientMap hk y ∈ (f r).val.2 } :=
    Nat.rec ⟨QuotientGroup.mk 1, by simpa [orbitQuotientMap_mk] using hx₀⟩ step
  refine (isWellFoundedTree_iff_no_strictMono_chain.mp hwf_k)
    ⟨fun r ↦ ⟨((f r).val.1, equivClass (groupOrbitSeq G_seq _ (f r).val.1) (yseq r).1),
      isNonsingleton_quotient_of_mem_orbit hk (f r) (yseq r).2⟩, fun r ↦ ?_⟩
  exact (lift_step_orbitQuotientMap hG.antitone hk (hf r) (yseq r).2).choose_spec.2

private theorem lift_treeNodeRank_le_quotient {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace G] {G_seq : ℕ → OpenSubgroup G} (hG : Antitone G_seq) [MulAction G X]
    {H : Subgroup G} {x₀ : X} (hH : H ≤ MulAction.stabilizer G x₀)
    (hwfX : IsWellFoundedTree (GroupOrbitTreeRel G_seq X))
    (hwfQ : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ H)))
    (s : GroupOrbitTree G_seq X) :
    ∀ {y : G ⧸ H} (hy : orbitQuotientMap hH y ∈ s.val.2),
      Ordinal.lift.{u} (treeNodeRank (GroupOrbitTreeRel G_seq X) s) ≤
        Ordinal.lift.{v} (treeNodeRank (GroupOrbitTreeRel G_seq (G ⧸ H))
          ⟨(s.val.1, equivClass (groupOrbitSeq G_seq (G ⧸ H) s.val.1) y),
            isNonsingleton_quotient_of_mem_orbit hH s hy⟩) := by
  induction s using hwfX.induction with
  | h s ih =>
    intro y hy
    rw [treeNodeRank_eq hwfX s, TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun s' ↦ ?_
    obtain ⟨y', hy', hrel⟩ := lift_step_orbitQuotientMap hG hH s'.2 hy
    have hlt : Ordinal.lift.{v} (treeNodeRank (GroupOrbitTreeRel G_seq (G ⧸ H))
          ⟨(s'.1.val.1, equivClass (groupOrbitSeq G_seq (G ⧸ H) s'.1.val.1) y'),
            isNonsingleton_quotient_of_mem_orbit hH s'.1 hy'⟩) <
        Ordinal.lift.{v} (treeNodeRank (GroupOrbitTreeRel G_seq (G ⧸ H))
          ⟨(s.val.1, equivClass (groupOrbitSeq G_seq (G ⧸ H) s.val.1) y),
            isNonsingleton_quotient_of_mem_orbit hH s hy⟩) :=
      Ordinal.lift_lt.mpr (treeNodeRank_lt_of_rel hwfQ hrel)
    rw [Order.succ_eq_add_one, Ordinal.lift_add, Ordinal.lift_one, ← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt ((ih s'.1 s'.2 hy').trans_lt hlt)

/-- Universe-polymorphic transitive-orbit rank bound: if $G$ acts pretransitively on $X$ and
$H \le \mathrm{Stab}_G(x_0)$ has a well-founded group orbit tree on $G / H$, then
$\mathrm{lift}(\rho(T_{\mathcal{G}}^X)) \le \mathrm{lift}(\rho(T_{\mathcal{G}}^{G / H}))$. -/
theorem lift_treeRank_groupOrbitTreeRel_le_quotient_of_pretransitive {G : Type u} {X : Type v}
    [Group G] [TopologicalSpace G] {G_seq : ℕ → OpenSubgroup G} (hG : Antitone G_seq)
    [MulAction G X] [MulAction.IsPretransitive G X] {H : Subgroup G} {x₀ : X}
    (hH : H ≤ MulAction.stabilizer G x₀)
    (hwfQ : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ H))) :
    IsWellFoundedTree (GroupOrbitTreeRel G_seq X) ∧
      Ordinal.lift.{u} (treeRank (GroupOrbitTreeRel G_seq X)) ≤
        Ordinal.lift.{v} (treeRank (GroupOrbitTreeRel G_seq (G ⧸ H))) := by
  have hwfX : IsWellFoundedTree (GroupOrbitTreeRel G_seq X) := by
    rw [isWellFoundedTree_iff_no_strictMono_chain]
    rintro ⟨f, hf⟩
    obtain ⟨z₀, hz₀⟩ := (f 0).2.2.nonempty
    obtain ⟨g₀, rfl⟩ := MulAction.exists_smul_eq G x₀ z₀
    let step : ∀ r : ℕ, { y : G ⧸ H // orbitQuotientMap hH y ∈ (f r).val.2 } →
        { y' : G ⧸ H // orbitQuotientMap hH y' ∈ (f (r + 1)).val.2 } :=
      fun r ⟨y, hy⟩ ↦
        ⟨(lift_step_orbitQuotientMap hG hH (hf r) hy).choose,
         (lift_step_orbitQuotientMap hG hH (hf r) hy).choose_spec.1⟩
    let yseq : ∀ r : ℕ, { y : G ⧸ H // orbitQuotientMap hH y ∈ (f r).val.2 } :=
      Nat.rec ⟨QuotientGroup.mk g₀, hz₀⟩ step
    refine (isWellFoundedTree_iff_no_strictMono_chain.mp hwfQ)
      ⟨fun r ↦ ⟨((f r).val.1, equivClass (groupOrbitSeq G_seq _ (f r).val.1) (yseq r).1),
        isNonsingleton_quotient_of_mem_orbit hH (f r) (yseq r).2⟩, fun r ↦ ?_⟩
    exact (lift_step_orbitQuotientMap hG hH (hf r) (yseq r).2).choose_spec.2
  refine ⟨hwfX, ?_⟩
  rw [treeRank_eq hwfX, TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun s ↦ ?_
  obtain ⟨z, hz⟩ := s.2.2.nonempty
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ z
  have hy : orbitQuotientMap hH (QuotientGroup.mk g) ∈ s.val.2 := hz
  have hle := lift_treeNodeRank_le_quotient hG hH hwfX hwfQ s hy
  have hlt : Ordinal.lift.{v} (treeNodeRank (GroupOrbitTreeRel G_seq (G ⧸ H))
        ⟨(s.val.1, equivClass (groupOrbitSeq G_seq (G ⧸ H) s.val.1) (QuotientGroup.mk g)),
          isNonsingleton_quotient_of_mem_orbit hH s hy⟩) <
      Ordinal.lift.{v} (treeRank (GroupOrbitTreeRel G_seq (G ⧸ H))) :=
    Ordinal.lift_lt.mpr (treeNodeRank_lt_treeRank hwfQ _)
  rw [Order.succ_eq_add_one, Ordinal.lift_add, Ordinal.lift_one, ← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt (hle.trans_lt hlt)

/-- Same-universe transitive-orbit rank bound $\rho(T_{\mathcal{G}}^X) \le
\rho(T_{\mathcal{G}}^{G / H})$. -/
theorem treeRank_groupOrbitTreeRel_le_quotient_of_pretransitive {G X : Type u} [Group G]
    [TopologicalSpace G] {G_seq : ℕ → OpenSubgroup G} (hG : Antitone G_seq) [MulAction G X]
    [MulAction.IsPretransitive G X] {H : Subgroup G} {x₀ : X}
    (hH : H ≤ MulAction.stabilizer G x₀)
    (hwfQ : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ H))) :
    IsWellFoundedTree (GroupOrbitTreeRel G_seq X) ∧
      treeRank (GroupOrbitTreeRel G_seq X) ≤
        treeRank (GroupOrbitTreeRel G_seq (G ⧸ H)) := by
  simpa only [Ordinal.lift_id] using
    lift_treeRank_groupOrbitTreeRel_le_quotient_of_pretransitive hG hH hwfQ

/-- Every discrete continuous action of a first-countable Hausdorff CLI group with `IsDGNB G_seq`
has a well-founded group orbit tree. -/
theorem IsCLIGroup.isWellFoundedTree_groupOrbitTreeRel {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G] [T0Space G]
    (hCLI : IsCLIGroup G) {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X] :
    IsWellFoundedTree (GroupOrbitTreeRel G_seq X) := by
  rw [isWellFoundedTree_iff_no_strictMono_chain]
  rintro ⟨f, hf⟩
  let n : ℕ → ℕ := fun r ↦ (f r).val.1
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun r ↦ (hf r).1
  obtain ⟨x₀, hx₀⟩ := (f 0).2.2.nonempty
  have hstep_ex : ∀ (r : ℕ) (gr : { g : G // g⁻¹ • x₀ ∈ (f r).val.2 }),
      ∃ gnext : { g : G // g⁻¹ • x₀ ∈ (f (r + 1)).val.2 },
        gr.1⁻¹ * gnext.1 ∈ G_seq (n r) := by
    rintro r ⟨gr, hgr⟩
    obtain ⟨z, hz⟩ := (f (r + 1)).2.2.nonempty
    have hCr : (f r).val.2 = equivClass (groupOrbitSeq G_seq X (n r)) (gr⁻¹ • x₀) :=
      eq_equivClass_of_mem (f r).2.1 hgr
    have hz_in : z ∈ equivClass (groupOrbitSeq G_seq X (n r)) (gr⁻¹ • x₀) := by
      rw [← hCr]; exact (hf r).2 hz
    obtain ⟨u, hu, rfl⟩ := groupOrbitSeq_rel.mp hz_in
    refine ⟨⟨gr * u⁻¹, ?_⟩, ?_⟩
    · have hinv : (gr * u⁻¹)⁻¹ = u * gr⁻¹ := by group
      rw [hinv, mul_smul]; exact hz
    · simpa [mul_assoc] using (G_seq (n r)).toSubgroup.inv_mem hu
  let gseq : ∀ r : ℕ, { g : G // g⁻¹ • x₀ ∈ (f r).val.2 } :=
    Nat.rec ⟨1, by simpa using hx₀⟩ fun r gr ↦ (hstep_ex r gr).choose
  have hg_step : ∀ r : ℕ, (gseq r).1⁻¹ * (gseq (r + 1)).1 ∈ G_seq (n r) :=
    fun r ↦ (hstep_ex r (gseq r)).choose_spec
  have hg_le : ∀ ⦃r s : ℕ⦄, r ≤ s → (gseq r).1⁻¹ * (gseq s).1 ∈ G_seq (n r) := fun r s hrs ↦ by
    induction s, hrs using Nat.le_induction with
    | base => simp
    | succ k hrk ih =>
      have hprod : ((gseq r).1⁻¹ * (gseq k).1) * ((gseq k).1⁻¹ * (gseq (k + 1)).1) =
          (gseq r).1⁻¹ * (gseq (k + 1)).1 := by group
      rw [← hprod]
      exact (G_seq (n r)).toSubgroup.mul_mem ih
        (hG.antitone (hn_mono.monotone hrk) (hg_step k))
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have _ : CompleteSpace G := isCLIGroup_iff_completeSpace_leftUniformSpace.mp hCLI
  have hcauchy : CauchySeq (fun r ↦ (gseq r).1) := by
    refine cauchy_map_iff.mpr ⟨inferInstance, ?_⟩
    change Tendsto (Prod.map (fun r ↦ (gseq r).1) (fun r ↦ (gseq r).1)) (atTop ×ˢ atTop)
      (Filter.comap (fun p : G × G ↦ p.1⁻¹ * p.2) (𝓝 (1 : G)))
    rw [tendsto_comap_iff]
    exact hG.hasBasis.tendsto_right_iff.mpr fun K _ ↦
      Filter.mem_prod_iff.mpr ⟨{r | K ≤ r}, eventually_ge_atTop K,
        {s | K ≤ s}, eventually_ge_atTop K, fun ⟨r, s⟩ ⟨hrK, hsK⟩ ↦ by
          change (gseq r).1⁻¹ * (gseq s).1 ∈ G_seq K
          rcases le_total r s with hrs | hsr
          · exact hG.antitone (hrK.trans (hn_mono.id_le r)) (hg_le hrs)
          · have hmem := hG.antitone (hsK.trans (hn_mono.id_le s)) (hg_le hsr)
            simpa using (G_seq K).toSubgroup.inv_mem hmem⟩
  obtain ⟨glim, hglim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hglim_top : Tendsto (fun r ↦ (gseq r).1) atTop (𝓝 glim) := hglim
  have hx_lim : Tendsto (fun r ↦ (gseq r).1⁻¹ • x₀) atTop (𝓝 (glim⁻¹ • x₀)) :=
    ((continuous_inv.tendsto glim).smul tendsto_const_nhds).comp hglim_top
  let z₀ : X := glim⁻¹ • x₀
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (hx_lim.eventually ((isOpen_discrete ({z₀} : Set X)).mem_nhds rfl))
  obtain ⟨k, hk⟩ := hG.exists_le_stabilizer z₀
  let R : ℕ := max R₁ k
  have hz_mem : z₀ ∈ (f R).val.2 := hR₁ R (le_max_left R₁ k) ▸ (gseq R).2
  have hCR_eq : (f R).val.2 = equivClass (groupOrbitSeq G_seq X (n R)) z₀ :=
    eq_equivClass_of_mem (f R).2.1 hz_mem
  obtain ⟨w, hw, hwne⟩ := (f R).2.2.exists_ne z₀
  have hw_eq : w ∈ equivClass (groupOrbitSeq G_seq X (n R)) z₀ := hCR_eq ▸ hw
  obtain ⟨u, hu, rfl⟩ := groupOrbitSeq_rel.mp hw_eq
  exact hwne (hk (hG.antitone ((le_max_right R₁ k).trans (hn_mono.id_le R)) hu))

/-- For a non-archimedean Polish group $G$ and `IsDGNB G_seq`, $G$ is CLI if and only if
`CanonCosetSpace G_seq` has a well-founded group orbit tree. -/
theorem isCLIGroup_iff_isWellFoundedTree_canonCosetSpace {G : Type u} [Group G]
    [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G}
    (hG : IsDGNB G_seq) :
    IsCLIGroup G ↔
      IsWellFoundedTree (GroupOrbitTreeRel (G_seq := G_seq) (X := CanonCosetSpace G_seq)) := by
  refine ⟨fun hCLI ↦ hCLI.isWellFoundedTree_groupOrbitTreeRel hG, fun hwf ↦ ?_⟩
  rw [isCLIGroup_iff_completeSpace_leftUniformSpace]
  obtain ⟨mL, hmL_unif, -⟩ := TopologicalGroup.exists_leftInvariant_metricSpace (G := G)
  rw [← hmL_unif]
  refine @Metric.complete_of_cauchySeq_tendsto G mL.toPseudoMetricSpace fun g hg_L ↦ ?_
  have htend_L : Tendsto (Prod.map g g) (atTop ×ˢ atTop)
      (Filter.comap (fun p : G × G ↦ p.1⁻¹ * p.2) (𝓝 (1 : G))) := by
    let _ : UniformSpace G := mL.toUniformSpace
    have h1 := (cauchy_map_iff.mp hg_L).2
    rwa [hmL_unif] at h1
  have hg_left : ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, (g i)⁻¹ * g j ∈ G_seq m := fun m ↦ by
    obtain ⟨A, hA, B, hB, hAB⟩ :=
      Filter.mem_prod_iff.mp ((tendsto_comap_iff.mp htend_L) (G_seq m).mem_nhds_one)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hA
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hB
    refine ⟨max N₁ N₂, fun i hi j hj ↦ ?_⟩
    exact hAB (Set.mk_mem_prod (hN₁ i ((le_max_left N₁ N₂).trans hi))
      (hN₂ j ((le_max_right N₁ N₂).trans hj)))
  have hg_right : ∀ k : ℕ, ∃ M : ℕ, ∀ i ≥ M, ∀ j ≥ M, g j * (g i)⁻¹ ∈ G_seq k := fun k ↦ by
    let q : ℕ → G ⧸ (G_seq k).toSubgroup := fun i ↦ QuotientGroup.mk ((g i)⁻¹)
    have hq_iff : ∀ i j : ℕ, q i = q j ↔ g j * (g i)⁻¹ ∈ G_seq k := fun i j ↦ by
      change QuotientGroup.mk ((g i)⁻¹) = (QuotientGroup.mk ((g j)⁻¹) : G ⧸ (G_seq k).toSubgroup) ↔
        _
      rw [QuotientGroup.eq]
      rw [← (G_seq k).toSubgroup.inv_mem_iff]
      have hinv : (((g i)⁻¹)⁻¹ * (g j)⁻¹)⁻¹ = g j * (g i)⁻¹ := by group
      rw [hinv]; rfl
    by_contra hnot
    push Not at hnot
    choose L hL using hg_left
    let N : ℕ → ℕ := Nat.rec (L 0) fun m prev ↦ max (prev + 1) (L (m + 1))
    have hN_mono : StrictMono N :=
      strictMono_nat_of_lt_succ fun m ↦ Nat.lt_of_succ_le (le_max_left _ _)
    have hN_L : ∀ m : ℕ, L m ≤ N m := fun m ↦ by
      cases m with | zero => exact le_rfl | succ m => exact le_max_right _ _
    have hN_left : ∀ (m i j : ℕ), N m ≤ i → N m ≤ j → (g i)⁻¹ * g j ∈ G_seq m :=
      fun m i j hi hj ↦ hL m i ((hN_L m).trans hi) j ((hN_L m).trans hj)
    let C : ℕ → Set (G ⧸ (G_seq k).toSubgroup) :=
      fun m ↦ equivClass (groupOrbitSeq G_seq (G ⧸ (G_seq k).toSubgroup) m) (q (N m))
    have hq_mem : ∀ (m j : ℕ), N m ≤ j → q j ∈ C m := fun m j hj ↦ by
      let u : G := (g (N m))⁻¹ * g j
      have hu : u ∈ G_seq m := hN_left m (N m) j le_rfl hj
      refine groupOrbitSeq_rel.mpr ⟨u⁻¹, (G_seq m).toSubgroup.inv_mem hu, ?_⟩
      have heq : u⁻¹ * (g (N m))⁻¹ = (g j)⁻¹ := by simp [u]
      change QuotientGroup.mk (u⁻¹ * (g (N m))⁻¹) = q j
      rw [heq]
    have hC_nt : ∀ m : ℕ, IsNonsingletonEquivClass
        (groupOrbitSeq G_seq (G ⧸ (G_seq k).toSubgroup) m) (C m) := fun m ↦ by
      obtain ⟨i, hi, j, hj, hne⟩ := hnot (N m)
      exact ⟨⟨q (N m), rfl⟩,
        ⟨q i, hq_mem m i hi, q j, hq_mem m j hj, fun heq ↦ hne ((hq_iff i j).mp heq)⟩⟩
    have hwf_k : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup)) :=
      (isWellFoundedTree_canonCosetSpace_iff G_seq).mp hwf k
    refine (isWellFoundedTree_iff_no_strictMono_chain.mp hwf_k)
      ⟨fun m ↦ ⟨(m, C m), hC_nt m⟩, fun m ↦ ⟨Nat.lt_succ_self m, ?_⟩⟩
    have hmem_next : q (N (m + 1)) ∈ C m :=
      hq_mem m (N (m + 1)) (hN_mono (Nat.lt_succ_self m)).le
    have hCm_eq : C m = equivClass (groupOrbitSeq G_seq _ m) (q (N (m + 1))) :=
      eq_equivClass_of_mem ⟨q (N m), rfl⟩ hmem_next
    change C (m + 1) ⊆ C m
    rw [hCm_eq]
    exact equivClass_mono
      (antitone_groupOrbitSeq hG.antitone _ (Nat.le_succ m)) (q (N (m + 1)))
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  have _ : CompleteSpace G := completeSpace_twoSidedUniformSpace_of_isCompletelyMetrizableSpace G
  have hcauchy_two : CauchySeq g := by
    refine cauchy_map_iff.mpr ⟨inferInstance, tendsto_inf.mpr ⟨htend_L, ?_⟩⟩
    rw [tendsto_comap_iff]
    exact hG.hasBasis.tendsto_right_iff.mpr fun k _ ↦ by
      obtain ⟨M, hM⟩ := hg_right k
      exact Filter.mem_prod_iff.mpr ⟨{i | M ≤ i}, eventually_ge_atTop M,
        {j | M ≤ j}, eventually_ge_atTop M, fun ⟨i, j⟩ ⟨hi, hj⟩ ↦ hM i hi j hj⟩
  obtain ⟨glim, hglim⟩ := cauchySeq_tendsto_of_complete hcauchy_two
  have htop_eq : mL.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace G› := by
    rw [hmL_unif]; rfl
  exact ⟨glim, by rw [htop_eq]; exact hglim⟩

/-- For a non-archimedean Polish group $G$ and `IsDGNB G_seq`, $G$ is CLI if and only if every
countable discrete continuous $G$-space has a well-founded group orbit tree. -/
theorem isCLIGroup_iff_forall_countable_discrete_isWellFoundedTree {G : Type u} [Group G]
    [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G}
    (hG : IsDGNB G_seq) :
    IsCLIGroup G ↔
      ∀ (X : Type u) [TopologicalSpace X] [DiscreteTopology X] [Countable X]
        [MulAction G X] [ContinuousSMul G X],
        IsWellFoundedTree (GroupOrbitTreeRel (G_seq := G_seq) (X := X)) :=
  ⟨fun hCLI _ _ _ _ _ _ ↦ hCLI.isWellFoundedTree_groupOrbitTreeRel hG,
   fun hall ↦ (isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hG).mpr
     (hall (CanonCosetSpace G_seq))⟩

/-- Countable discrete Polish $G$-space variant of
`isCLIGroup_iff_forall_countable_discrete_isWellFoundedTree`. -/
theorem isCLIGroup_iff_forall_countable_discrete_polish_isWellFoundedTree {G : Type u} [Group G]
    [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G}
    (hG : IsDGNB G_seq) :
    IsCLIGroup G ↔
      ∀ (X : Type u) [TopologicalSpace X] [DiscreteTopology X] [Countable X] [PolishSpace X]
        [MulAction G X] [ContinuousSMul G X],
        IsWellFoundedTree (GroupOrbitTreeRel (G_seq := G_seq) (X := X)) :=
  ⟨fun hCLI _ _ _ _ _ _ _ ↦ hCLI.isWellFoundedTree_groupOrbitTreeRel hG,
   fun hall ↦ (isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hG).mpr
     (hall (CanonCosetSpace G_seq))⟩

/-- Universe-polymorphic rank domination: for a non-archimedean CLI Polish group $G$,
`IsDGNB G_seq`, and any discrete continuous $G$-space $X$,
$\mathrm{lift}(\rho(T_{\mathcal{G}}^X)) \le \mathrm{lift}(\rho(\mathcal{G}))$. -/
theorem lift_treeRank_groupOrbitTreeRel_le_dgnbRank {G : Type u} {X : Type v} [Group G]
    [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G] (hCLI : IsCLIGroup G)
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) [TopologicalSpace X] [DiscreteTopology X]
    [MulAction G X] [ContinuousSMul G X] :
    Ordinal.lift.{u} (treeRank (GroupOrbitTreeRel (G_seq := G_seq) (X := X))) ≤
      Ordinal.lift.{v} (dgnbRank G_seq) := by
  have hwfX : IsWellFoundedTree (GroupOrbitTreeRel G_seq X) :=
    hCLI.isWellFoundedTree_groupOrbitTreeRel hG
  have hwfC : IsWellFoundedTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) :=
    hCLI.isWellFoundedTree_groupOrbitTreeRel hG
  rw [treeRank_eq hwfX, TauCeti.Ordinal.lift_iSup Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun s ↦ ?_
  obtain ⟨x₀, hx₀⟩ := s.2.2.nonempty
  obtain ⟨k, hk⟩ := hG.exists_le_stabilizer x₀
  have hwfQ : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup)) :=
    (isWellFoundedTree_canonCosetSpace_iff G_seq).mp hwfC k
  have hy : orbitQuotientMap hk (QuotientGroup.mk 1) ∈ s.val.2 := by
    simpa [orbitQuotientMap_mk] using hx₀
  have hnode := lift_treeNodeRank_le_quotient hG.antitone hk hwfX hwfQ s hy
  have hltQ : Ordinal.lift.{v} (treeNodeRank (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup))
        ⟨(s.val.1, equivClass (groupOrbitSeq G_seq _ s.val.1) (QuotientGroup.mk 1)),
          isNonsingleton_quotient_of_mem_orbit hk s hy⟩) <
      Ordinal.lift.{v} (treeRank (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup))) :=
    Ordinal.lift_lt.mpr (treeNodeRank_lt_treeRank hwfQ _)
  have hle_dgnb : Ordinal.lift.{v} (treeRank (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup))) ≤
      Ordinal.lift.{v} (dgnbRank G_seq) := by
    refine Ordinal.lift_le.mpr ?_
    rw [dgnbRank_eq_iSup hwfC]
    exact Ordinal.le_iSup
      (fun n : ℕ ↦ treeRank (GroupOrbitTreeRel G_seq (G ⧸ (G_seq n).toSubgroup))) k
  rw [Order.succ_eq_add_one, Ordinal.lift_add, Ordinal.lift_one, ← Order.succ_eq_add_one]
  exact (Order.succ_le_of_lt (hnode.trans_lt hltQ)).trans hle_dgnb

/-- Same-universe rank domination $\rho(T_{\mathcal{G}}^X) \le \rho(\mathcal{G})$ for any discrete
continuous $G$-space $X$. -/
theorem treeRank_groupOrbitTreeRel_le_dgnbRank {G X : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] (hCLI : IsCLIGroup G) {G_seq : ℕ → OpenSubgroup G}
    (hG : IsDGNB G_seq) [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] :
    treeRank (GroupOrbitTreeRel (G_seq := G_seq) (X := X)) ≤ dgnbRank G_seq := by
  simpa only [Ordinal.lift_id] using lift_treeRank_groupOrbitTreeRel_le_dgnbRank (X := X) hCLI hG

end DominationAndCLI

/-! ### 5. Basis Independence of `omegaPart (dgnbRank G_seq)` and Limit-Ordinal Status -/

section BasisIndependence

universe u

private theorem exists_strictMono_refinement_isDGNB {G : Type u} [Group G] [TopologicalSpace G]
    {G₁ G₂ : ℕ → OpenSubgroup G} (h₁ : IsDGNB G₁) (h₂ : IsDGNB G₂) :
    ∃ m : ℕ → ℕ, m 0 = 0 ∧ StrictMono m ∧ ∀ i : ℕ, G₁ (m i) ≤ G₂ i := by
  choose k hk using fun i : ℕ ↦ h₁.exists_le_openSubgroup (G₂ (i + 1))
  let m : ℕ → ℕ := Nat.rec 0 fun i prev ↦ max (prev + 1) (k i)
  have hm_mono : StrictMono m :=
    strictMono_nat_of_lt_succ fun i ↦ Nat.lt_of_succ_le (le_max_left _ _)
  refine ⟨m, rfl, hm_mono, fun i ↦ ?_⟩
  cases i with
  | zero => change G₁ 0 ≤ G₂ 0; rw [h₁.zero_eq_top, h₂.zero_eq_top]
  | succ i => exact (h₁.antitone (le_max_right (m i + 1) (k i))).trans (hk i)

private theorem isDGNB_comp_strictMono_and_treeIso {G : Type u} [Group G] [TopologicalSpace G]
    {G₁ : ℕ → OpenSubgroup G} (h₁ : IsDGNB G₁) {m : ℕ → ℕ} (hm0 : m 0 = 0) (hm : StrictMono m) :
    IsDGNB (fun i ↦ G₁ (m i)) ∧
      IsTreeIso (GroupOrbitTreeRel (fun i ↦ G₁ (m i)) (CanonCosetSpace G₁))
        (treeSubseqRel (GroupOrbitTreeRel G₁ (CanonCosetSpace G₁)) m) := by
  have hH : IsDGNB (fun i ↦ G₁ (m i)) :=
    ⟨by rw [hm0, h₁.zero_eq_top],
     h₁.antitone.comp_monotone hm.monotone,
     Filter.hasBasis_iff.mpr fun S ↦
       ⟨fun hS ↦ by
         obtain ⟨k, hk⟩ := h₁.exists_subset hS
         exact ⟨k, trivial, (SetLike.coe_subset_coe.mpr (h₁.antitone (hm.id_le k))).trans hk⟩,
        fun ⟨i, _, hi⟩ ↦ mem_of_superset (G₁ (m i)).mem_nhds_one hi⟩⟩
  have hanti₁ := antitone_groupOrbitSeq h₁.antitone (CanonCosetSpace G₁)
  let φ : GroupOrbitTree (fun i ↦ G₁ (m i)) (CanonCosetSpace G₁) →
      treeSubseq (GroupOrbitTreeRel G₁ (CanonCosetSpace G₁)) m :=
    fun a ↦ ⟨⟨(m a.val.1, a.val.2), a.2⟩, ⟨a.val.1, treeLength_orbitTreeRel hanti₁ _⟩⟩
  refine ⟨hH, φ, ⟨fun a b heq ↦ ?_, fun b ↦ ?_⟩, fun a b ↦ ?_⟩
  · exact Subtype.ext (Prod.ext
      (hm.injective (congrArg (fun u : treeSubseq _ m ↦ u.1.val.1) heq))
      (congrArg (fun u : treeSubseq _ m ↦ u.1.val.2) heq))
  · obtain ⟨i, hi⟩ := b.2
    have hbi : b.1.val.1 = m i := (treeLength_orbitTreeRel hanti₁ b.1).symm.trans hi
    have hns : IsNonsingletonEquivClass
        (groupOrbitSeq (fun j ↦ G₁ (m j)) (CanonCosetSpace G₁) i) b.1.val.2 := by
      change IsNonsingletonEquivClass (groupOrbitSeq G₁ (CanonCosetSpace G₁) (m i)) b.1.val.2
      rw [← hbi]; exact b.1.2
    exact ⟨⟨(i, b.1.val.2), hns⟩, Subtype.ext (Subtype.ext (Prod.ext hbi.symm rfl))⟩
  · change a.val.1 < b.val.1 ∧ b.val.2 ⊆ a.val.2 ↔ m a.val.1 < m b.val.1 ∧ b.val.2 ⊆ a.val.2
    rw [hm.lt_iff_lt]

private theorem exists_subseq_isDGNB_comparison {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] (hCLI : IsCLIGroup G)
    {G₁ G₂ : ℕ → OpenSubgroup G} (h₁ : IsDGNB G₁) (h₂ : IsDGNB G₂) :
    ∃ (m : ℕ → ℕ), m 0 = 0 ∧ StrictMono m ∧
      treeRank (treeSubseqRel (GroupOrbitTreeRel G₁ (CanonCosetSpace G₁)) m) ≤ dgnbRank G₂ := by
  obtain ⟨m, hm0, hm, hle⟩ := exists_strictMono_refinement_isDGNB h₁ h₂
  obtain ⟨hH, hiso⟩ := isDGNB_comp_strictMono_and_treeIso h₁ hm0 hm
  let H_seq : ℕ → OpenSubgroup G := fun i ↦ G₁ (m i)
  have hrank_H_eq : dgnbRank H_seq =
      treeRank (GroupOrbitTreeRel H_seq (CanonCosetSpace G₁)) := by
    apply le_antisymm
    · let θ : CanonCosetSpace H_seq → CanonCosetSpace G₁ := fun ⟨i, q⟩ ↦ ⟨m i, q⟩
      have hθ_inj : Injective θ := fun ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ heq ↦ by
        have hi : i₁ = i₂ := hm.injective (Sigma.mk.inj_iff.mp heq).1
        subst hi; exact Sigma.ext rfl (Sigma.mk.inj_iff.mp heq).2
      have hθ_hom : ∀ n : ℕ, IsEquivHom (groupOrbitSeq H_seq (CanonCosetSpace H_seq) n)
          (groupOrbitSeq H_seq (CanonCosetSpace G₁) n) θ := fun n _ _ hxy ↦ by
        obtain ⟨g, hg, rfl⟩ := groupOrbitSeq_rel.mp hxy
        exact groupOrbitSeq_rel.mpr ⟨g, hg, rfl⟩
      exact treeRank_orbitTree_le_of_uniform_hom
        (antitone_groupOrbitSeq hH.antitone _) (antitone_groupOrbitSeq hH.antitone _)
        hθ_inj hθ_hom (hCLI.isWellFoundedTree_groupOrbitTreeRel hH)
    · exact treeRank_groupOrbitTreeRel_le_dgnbRank hCLI hH
  have hrank_H_le_G₂ : dgnbRank H_seq ≤ dgnbRank G₂ := by
    refine (treeRank_orbitTree_le_of_uniform_hom
      (antitone_groupOrbitSeq hH.antitone _) (antitone_groupOrbitSeq h₂.antitone _)
      Function.injective_id (fun i _ _ hxy ↦ ?_)
      (hCLI.isWellFoundedTree_groupOrbitTreeRel h₂)).trans
      (treeRank_groupOrbitTreeRel_le_dgnbRank hCLI h₂)
    obtain ⟨g, hg, rfl⟩ := groupOrbitSeq_rel.mp hxy
    exact groupOrbitSeq_rel.mpr ⟨g, hle i hg, rfl⟩
  exact ⟨m, hm0, hm, (treeRank_eq_of_treeIso hiso).symm.trans_le (hrank_H_eq ▸ hrank_H_le_G₂)⟩

/-- For a non-archimedean Polish group $G$ and any two `IsDGNB` sequences $G_{\mathrm{seq}}$ and
$G_{\mathrm{seq}}'$, upper bounds of the form $\omega \cdot \alpha$ on `dgnbRank` are independent of
the basis choice. -/
theorem dgnbRank_le_omega_mul_iff {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {G_seq G_seq' : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    (hG' : IsDGNB G_seq') (α : Ordinal.{u}) :
    dgnbRank G_seq ≤ Ordinal.omega0 * α ↔ dgnbRank G_seq' ≤ Ordinal.omega0 * α := by
  by_cases hCLI : IsCLIGroup G
  · refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · obtain ⟨m, hm0, hm, hsub⟩ := exists_subseq_isDGNB_comparison hCLI hG' hG
      exact (treeRank_treeSubseq_le_omega_mul_iff
        (isTree_groupOrbitTreeRel hG'.antitone _)
        (hCLI.isWellFoundedTree_groupOrbitTreeRel hG') hm0 hm).mp (hsub.trans hle)
    · obtain ⟨m, hm0, hm, hsub⟩ := exists_subseq_isDGNB_comparison hCLI hG hG'
      exact (treeRank_treeSubseq_le_omega_mul_iff
        (isTree_groupOrbitTreeRel hG.antitone _)
        (hCLI.isWellFoundedTree_groupOrbitTreeRel hG) hm0 hm).mp (hsub.trans hle)
  · have hwf : ¬ IsWellFoundedTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) :=
      fun h ↦ hCLI ((isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hG).mpr h)
    have hwf' : ¬ IsWellFoundedTree (GroupOrbitTreeRel G_seq' (CanonCosetSpace G_seq')) :=
      fun h ↦ hCLI ((isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hG').mpr h)
    rw [dgnbRank_def, dgnbRank_def, treeRank_def, treeRank_def,
      relRank_of_not_wellFounded hwf, relRank_of_not_wellFounded hwf']

/-- For a non-archimedean Polish group $G$, the limit part $\omega(\rho(\mathcal{G}))$ is
independent of the choice of $\mathcal{G} \in \mathrm{dgnb}(G)$. -/
theorem omegaPart_dgnbRank_eq {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {G_seq G_seq' : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    (hG' : IsDGNB G_seq') :
    omegaPart (dgnbRank G_seq) = omegaPart (dgnbRank G_seq') := by
  by_cases hCLI : IsCLIGroup G
  · apply le_antisymm
    · obtain ⟨m, hm0, hm, hsub⟩ := exists_subseq_isDGNB_comparison hCLI hG hG'
      rw [dgnbRank_def G_seq, ← omegaPart_treeRank_treeSubseq_eq
        (isTree_groupOrbitTreeRel hG.antitone _)
        (hCLI.isWellFoundedTree_groupOrbitTreeRel hG) hm0 hm]
      exact omegaPart_mono hsub
    · obtain ⟨m, hm0, hm, hsub⟩ := exists_subseq_isDGNB_comparison hCLI hG' hG
      rw [dgnbRank_def G_seq', ← omegaPart_treeRank_treeSubseq_eq
        (isTree_groupOrbitTreeRel hG'.antitone _)
        (hCLI.isWellFoundedTree_groupOrbitTreeRel hG') hm0 hm]
      exact omegaPart_mono hsub
  · have hwf : ¬ IsWellFoundedTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) :=
      fun h ↦ hCLI ((isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hG).mpr h)
    have hwf' : ¬ IsWellFoundedTree (GroupOrbitTreeRel G_seq' (CanonCosetSpace G_seq')) :=
      fun h ↦ hCLI ((isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hG').mpr h)
    rw [dgnbRank_def, dgnbRank_def, treeRank_def, treeRank_def,
      relRank_of_not_wellFounded hwf, relRank_of_not_wellFounded hwf']

/-- For a non-archimedean Polish group $G$, whether $\rho(\mathcal{G})$ is a limit ordinal is
independent of the choice of $\mathcal{G} \in \mathrm{dgnb}(G)$. -/
theorem isSuccLimit_dgnbRank_iff {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {G_seq G_seq' : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    (hG' : IsDGNB G_seq') :
    Order.IsSuccLimit (dgnbRank G_seq) ↔ Order.IsSuccLimit (dgnbRank G_seq') := by
  have haux : ∀ {A B : ℕ → OpenSubgroup G}, IsDGNB A → IsDGNB B →
      Order.IsSuccLimit (dgnbRank A) → Order.IsSuccLimit (dgnbRank B) := by
    intro A B hA hB hlim
    obtain ⟨_, heqA⟩ := isSuccLimit_iff_pos_and_eq_omegaPart.mp hlim
    have hBA : dgnbRank B = dgnbRank A := by
      apply le_antisymm
      · have hleA : dgnbRank A ≤ Ordinal.omega0 * (dgnbRank A / Ordinal.omega0) := by
          rw [← omegaPart_def, ← heqA]
        have hleB := (dgnbRank_le_omega_mul_iff hA hB _).mp hleA
        rwa [← omegaPart_def, ← heqA] at hleB
      · calc dgnbRank A = omegaPart (dgnbRank A) := heqA
          _ = omegaPart (dgnbRank B) := omegaPart_dgnbRank_eq hA hB
          _ ≤ dgnbRank B := omegaPart_le _
    rwa [hBA]
  exact ⟨haux hG hG', haux hG' hG⟩

end BasisIndependence

end Papers.arxiv_2605_24379
