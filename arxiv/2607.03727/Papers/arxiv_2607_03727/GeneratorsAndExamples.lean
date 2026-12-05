module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Arcis, "A note on the submonoids of
   the tied-symmetric monoid containing the symmetric group", arXiv:2607.03727,
   https://arxiv.org/abs/2607.03727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03727.StructureAndUnion

/-!
# Down-Set Isomorphism, Minimal Generating Sets, and Concrete Examples on $T\mathfrak{S}_3$

Formalization of Corollary 2.7, Theorem 1.2, Corollary 2.8, and the explicit $n = 3, 4$
examples and figures of `arXiv:2607.03727`:
1. Order isomorphism `downsetOrderIsoSymContainingSubmonoid` between down-sets of
   $(\mathrm{Par}_n^*, \preceq)$ and submonoids of $T\mathfrak{S}_n$ containing $\mathfrak{S}_n$
   via $I \mapsto \mathfrak{S}_n \sqcup \bigsqcup_{\lambda \in I} J_\lambda$, and induced
   antichain bijection `antichainOrderIsoSymContainingSubmonoid`.
2. Minimal generating set $\{s_1, \dots, s_{n-1}\} \cup \{h_1, \dots, h_k\}$ for the submonoid
   corresponding to a down-set $I$ with $\max(I) = \{\lambda_1, \dots, \lambda_k\}$ and
   $\|h_i\| = \lambda_i$ (Theorem 1.2, ).
3. Generation of $\mathcal{P}_n^M$ by all $\mathfrak{S}_n$-conjugates $\{s \cdot h_i\}$
   (Corollary 2.8, ).
4. Concrete verified computations on $T\mathfrak{S}_3$ and $T\mathfrak{S}_4$ from Figures 0–3.

## Main declarations

- `downsetOfSymContainingSubmonoid`, `symContainingSubmonoidOfDownset`,
  `downsetOrderIsoSymContainingSubmonoid`, `antichainOrderIsoSymContainingSubmonoid`
  (Corollary 2.7, ).
- `submonoid_eq_closure_simpleTranspositions_union_antichain`,
  `submonoid_eq_closure_simpleTranspositions_union_fin_antichain` (Theorem 1.2, ).
- `partitionSubmonoidOf_eq_closure_perm_orbit`,
  `map_partitionSubmonoidOf_eq_closure_conj` (Corollary 2.8, ).
- `figureZero_commutation_finFour`, `card_tiedSymmetricMonoid_three`,
  `properPartitionFour_poset_relations`, `indiscretePartitionFour_central_and_card`.

## Source correspondence

- `main.tex`:
  - Theorem  (lines 103–105, proof lines 198–200).
  - Corollary  (lines 176–188): bijection between down-sets of
    $(\mathrm{Par}_n^*, \preceq)$ and submonoids of $T\mathfrak{S}_n$ containing $\mathfrak{S}_n$.
  - Subsection  (line 194): antichain characterization of submonoids.
  - Corollary  (lines 202–207): conjugate generation of $\mathcal{P}_n^M$.
  - Examples and Figures – (lines 94, 111, 134–135, 163, 190, 196,
    209–211) and `pics.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_03727

open scoped Setoid

/-! ### 1. Down-Set and Antichain Order Isomorphisms (Corollary 2.7) -/

/-- Pairwise disjointness of distinct $\mathcal{J}$-classes $J_\lambda$
($\lambda \in \mathrm{Par}_n$). -/
theorem pairwiseDisjoint_jClass (n : ℕ) :
    (Set.univ : Set n.Partition).PairwiseDisjoint (jClass n) := by
  intro μ₁ _ μ₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- Every $\mathcal{J}$-class indexed by $\lambda \in \mathrm{Par}_n^*$ is disjoint from
$\mathfrak{S}_n$. -/
theorem disjoint_symSubmonoid_jClass {n : ℕ} (μ : ProperPartition n) :
    Disjoint (symSubmonoid n : Set (TiedSymmetricMonoid n)) (jClass n μ.1) := by
  rw [← jClass_ones_eq_symSubmonoid]
  exact pairwiseDisjoint_jClass n (Set.mem_univ _) (Set.mem_univ _) μ.2.symm

/-- Corollary 2.7(1): the down-set $I(M) = \{\|e\| \in \mathrm{Par}_n^* \mid
e \in \mathcal{P}_n^M\}$ of $(\mathrm{Par}_n^*, \preceq)$ associated to a submonoid
$M \le T\mathfrak{S}_n$ containing $\mathfrak{S}_n$. -/
noncomputable def downsetOfSymContainingSubmonoid {n : ℕ} (M : SymContainingSubmonoid n) :
    LowerSet (ProperPartition n) where
  carrier := {μ : ProperPartition n | ∃ e ∈ partitionSubmonoidOf M.1, partitionType e = μ.1}
  lower' := by
    rintro μ μ' hle ⟨e, heM, he_type⟩
    let e' := canonicalPartition μ'.1
    have he'_type : partitionType e' = μ'.1 := partitionType_canonicalPartition μ'.1
    have he'_mem : partitionEmbedding n e' ∈ symGenByPartition e := by
      rw [mem_symGenByPartition_iff_partitionProdLE (he'_type ▸ μ'.2), he'_type, he_type]
      exact hle
    exact ⟨e', symGenByPartition_le M.2 heM he'_mem, he'_type⟩

/-- Membership characterization for `downsetOfSymContainingSubmonoid M`. -/
@[simp, grind =]
theorem mem_downsetOfSymContainingSubmonoid_iff {n : ℕ} {M : SymContainingSubmonoid n}
    {μ : ProperPartition n} :
    μ ∈ downsetOfSymContainingSubmonoid M ↔
      ∃ e ∈ partitionSubmonoidOf M.1, partitionType e = μ.1 :=
  Iff.rfl

/-- Corollary 2.7(1): every submonoid $M \le T\mathfrak{S}_n$ containing
$\mathfrak{S}_n$ decomposes as $M = \mathfrak{S}_n \cup \bigcup_{\lambda \in I(M)} J_\lambda$. -/
theorem coe_symContainingSubmonoid_eq_union_downset {n : ℕ} (M : SymContainingSubmonoid n) :
    (M.1 : Set (TiedSymmetricMonoid n)) =
      (symSubmonoid n : Set (TiedSymmetricMonoid n)) ∪
        ⋃ μ ∈ downsetOfSymContainingSubmonoid M, jClass n μ.1 := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_union, Set.mem_iUnion, exists_prop,
    mem_downsetOfSymContainingSubmonoid_iff, mem_jClass_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hxS : x ∈ symSubmonoid n
    · exact Or.inl hxS
    · right
      have hx_left_ne_one : x.left ≠ 1 := fun h1 ↦ hxS (mem_symSubmonoid_iff_left_eq_one.mpr h1)
      have htype_ne : partitionType x.left ≠ TauCeti.Nat.Partition.ones n :=
        fun hones ↦ hx_left_ne_one (partitionType_eq_ones_iff.mp hones)
      have hx_left_mem : x.left ∈ partitionSubmonoidOf M.1 :=
        (Monoid.SemidirectProduct.mem_iff_left_mem M.2).mp hx
      exact ⟨⟨partitionType x.left, htype_ne⟩, ⟨x.left, hx_left_mem, rfl⟩, rfl⟩
  · rintro (hxS | ⟨μ, ⟨e, heM, he_type⟩, hx_type⟩)
    · exact M.2 hxS
    · have hne : (jClass n μ.1 ∩ (M.1 : Set (TiedSymmetricMonoid n))).Nonempty :=
        ⟨partitionEmbedding n e,
          by rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl,
            he_type],
          heM⟩
      exact jClass_subset_of_not_disjoint M.2 hne hx_type

/-- Corollary 2.7(2): for any down-set $I$ of $(\mathrm{Par}_n^*, \preceq)$,
$\mathfrak{S}_n \cup \bigcup_{\lambda \in I} J_\lambda$ is a submonoid of $T\mathfrak{S}_n$
containing $\mathfrak{S}_n$. -/
def symContainingSubmonoidOfDownset {n : ℕ} (I : LowerSet (ProperPartition n)) :
    SymContainingSubmonoid n :=
  ⟨{ carrier :=
       (symSubmonoid n : Set (TiedSymmetricMonoid n)) ∪
         ⋃ μ ∈ I, jClass n μ.1
     one_mem' := Or.inl (symSubmonoid n).one_mem
     mul_mem' := by
       intro x y hx hy
       have hsub_gen : ∀ μ ∈ I,
           (symGenByPartition (canonicalPartition μ.1) : Set (TiedSymmetricMonoid n)) ⊆
             (symSubmonoid n : Set (TiedSymmetricMonoid n)) ∪ ⋃ ν ∈ I, jClass n ν.1 := by
         intro μ hμI z hz
         rw [symGenByPartition_eq_symSubmonoid_union_biUnion_jClass,
           partitionType_canonicalPartition] at hz
         simp only [Set.mem_union, Set.mem_iUnion, exists_prop] at hz
         rcases hz with hzS | ⟨ν, hle, hzJ⟩
         · exact Or.inl hzS
         · by_cases hν1 : ν = TauCeti.Nat.Partition.ones n
           · subst hν1
             rw [jClass_ones_eq_symSubmonoid] at hzJ
             exact Or.inl hzJ
           · right
             have hνI : (⟨ν, hν1⟩ : ProperPartition n) ∈ I := I.lower hle hμI
             exact Set.mem_iUnion.mpr ⟨⟨ν, hν1⟩, Set.mem_iUnion.mpr ⟨hνI, hzJ⟩⟩
       have hx_in_some : ∃ e : PartitionMonoid n,
           (symGenByPartition e : Set (TiedSymmetricMonoid n)) ⊆
             (symSubmonoid n : Set (TiedSymmetricMonoid n)) ∪ ⋃ ν ∈ I, jClass n ν.1 ∧
           x ∈ symGenByPartition e := by
         rcases hx with hxS | hxI
         · exact ⟨1, fun _ hz ↦ hsub_gen_one hz, symSubmonoid_le_symGenByPartition 1 hxS⟩
         · obtain ⟨μ, hμI, hxJ⟩ := Set.mem_iUnion₂.mp hxI
           have he_mem : partitionEmbedding n (canonicalPartition μ.1) ∈
               jClass n μ.1 ∩
                 (symGenByPartition (canonicalPartition μ.1) : Set (TiedSymmetricMonoid n)) :=
             ⟨by rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl,
               partitionType_canonicalPartition],
               partitionEmbedding_mem_symGenByPartition _⟩
           exact ⟨canonicalPartition μ.1, hsub_gen μ hμI,
             jClass_subset_of_not_disjoint (symSubmonoid_le_symGenByPartition _) ⟨_, he_mem⟩ hxJ⟩
       have hy_in_some : ∃ d : PartitionMonoid n,
           (symGenByPartition d : Set (TiedSymmetricMonoid n)) ⊆
             (symSubmonoid n : Set (TiedSymmetricMonoid n)) ∪ ⋃ ν ∈ I, jClass n ν.1 ∧
           y ∈ symGenByPartition d := by
         rcases hy with hyS | hyI
         · exact ⟨1, fun _ hz ↦ hsub_gen_one hz, symSubmonoid_le_symGenByPartition 1 hyS⟩
         · obtain ⟨μ, hμI, hyJ⟩ := Set.mem_iUnion₂.mp hyI
           have hd_mem : partitionEmbedding n (canonicalPartition μ.1) ∈
               jClass n μ.1 ∩
                 (symGenByPartition (canonicalPartition μ.1) : Set (TiedSymmetricMonoid n)) :=
             ⟨by rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl,
               partitionType_canonicalPartition],
               partitionEmbedding_mem_symGenByPartition _⟩
           exact ⟨canonicalPartition μ.1, hsub_gen μ hμI,
             jClass_subset_of_not_disjoint (symSubmonoid_le_symGenByPartition _) ⟨_, hd_mem⟩ hyJ⟩
       obtain ⟨e₁, hsub₁, hx₁⟩ := hx_in_some
       obtain ⟨e₂, hsub₂, hy₂⟩ := hy_in_some
       let M₁ : SymContainingSubmonoid n :=
         ⟨symGenByPartition e₁, symSubmonoid_le_symGenByPartition e₁⟩
       let M₂ : SymContainingSubmonoid n :=
         ⟨symGenByPartition e₂, symSubmonoid_le_symGenByPartition e₂⟩
       have hxy_union : x * y ∈ (unionSymContainingSubmonoid M₁ M₂).1 :=
         (unionSymContainingSubmonoid M₁ M₂).1.mul_mem (Or.inl hx₁) (Or.inr hy₂)
       rcases hxy_union with h₁ | h₂
       · exact hsub₁ h₁
       · exact hsub₂ h₂ },
   fun _ hx ↦ Or.inl hx⟩
where
  hsub_gen_one {z : TiedSymmetricMonoid n}
      (hz : z ∈ (symGenByPartition (1 : PartitionMonoid n) : Set (TiedSymmetricMonoid n))) :
      z ∈ (symSubmonoid n : Set (TiedSymmetricMonoid n)) ∪ ⋃ ν ∈ I, jClass n ν.1 := by
    rw [symGenByPartition_eq_symSubmonoid_union_biUnion_jClass, partitionType_one] at hz
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop] at hz
    rcases hz with hzS | ⟨ν, ⟨l, _, hl_type, hl_prod⟩, hzJ⟩
    · exact Or.inl hzS
    · have hl_one : l.prod = 1 :=
        List.prod_eq_one (fun d hd ↦ partitionType_eq_ones_iff.mp (hl_type d hd))
      have hν1 : ν = TauCeti.Nat.Partition.ones n := by
        rw [← hl_prod, hl_one, partitionType_one]
      subst hν1
      rw [jClass_ones_eq_symSubmonoid] at hzJ
      exact Or.inl hzJ

/-- Underlying carrier formula for `symContainingSubmonoidOfDownset I`. -/
@[simp, grind =]
theorem coe_symContainingSubmonoidOfDownset {n : ℕ} (I : LowerSet (ProperPartition n)) :
    ((symContainingSubmonoidOfDownset I).1 : Set (TiedSymmetricMonoid n)) =
      (symSubmonoid n : Set (TiedSymmetricMonoid n)) ∪ ⋃ μ ∈ I, jClass n μ.1 :=
  rfl

/-- Corollary 2.7: canonical order isomorphism between down-sets of
$(\mathrm{Par}_n^*, \preceq)$ and submonoids of $T\mathfrak{S}_n$ containing $\mathfrak{S}_n$. -/
noncomputable def downsetOrderIsoSymContainingSubmonoid (n : ℕ) :
    LowerSet (ProperPartition n) ≃o SymContainingSubmonoid n where
  toFun := symContainingSubmonoidOfDownset
  invFun := downsetOfSymContainingSubmonoid
  left_inv I := by
    ext μ
    change μ ∈ downsetOfSymContainingSubmonoid (symContainingSubmonoidOfDownset I) ↔ μ ∈ I
    rw [mem_downsetOfSymContainingSubmonoid_iff]
    refine ⟨?_, fun hμI ↦ ⟨canonicalPartition μ.1, ?_, partitionType_canonicalPartition μ.1⟩⟩
    · rintro ⟨e, heM, he_μ⟩
      rw [mem_partitionSubmonoidOf_iff, ← SetLike.mem_coe,
        coe_symContainingSubmonoidOfDownset] at heM
      rcases heM with he1 | heI
      · rw [SetLike.mem_coe, mem_symSubmonoid_iff_left_eq_one, partitionEmbedding_apply,
          Monoid.SemidirectProduct.left_inl] at he1
        exact absurd (he_μ.symm.trans (he1 ▸ partitionType_one n)) μ.2
      · obtain ⟨ν, hνI, he_ν⟩ := Set.mem_iUnion₂.mp heI
        rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl] at he_ν
        have hEq : ν = μ := Subtype.ext (he_ν.symm.trans he_μ)
        exact hEq ▸ hνI
    · rw [mem_partitionSubmonoidOf_iff, ← SetLike.mem_coe, coe_symContainingSubmonoidOfDownset]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨μ, hμI,
        by rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl,
          partitionType_canonicalPartition]⟩)
  right_inv M := by
    ext x
    rw [← SetLike.mem_coe, coe_symContainingSubmonoidOfDownset,
      ← coe_symContainingSubmonoid_eq_union_downset M, SetLike.mem_coe]
  map_rel_iff' {I₁ I₂} := by
    change symContainingSubmonoidOfDownset I₁ ≤ symContainingSubmonoidOfDownset I₂ ↔ I₁ ≤ I₂
    refine ⟨fun hle μ hμI₁ ↦ ?_, fun hsub x hx ↦ ?_⟩
    · have he_mem : partitionEmbedding n (canonicalPartition μ.1) ∈
          (symContainingSubmonoidOfDownset I₁).1 := by
        rw [← SetLike.mem_coe, coe_symContainingSubmonoidOfDownset]
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨μ, hμI₁,
          by rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl,
            partitionType_canonicalPartition]⟩)
      have he_mem₂ := hle he_mem
      rw [← SetLike.mem_coe, coe_symContainingSubmonoidOfDownset] at he_mem₂
      rcases he_mem₂ with heS | heI₂
      · rw [SetLike.mem_coe, mem_symSubmonoid_iff_left_eq_one, partitionEmbedding_apply,
          Monoid.SemidirectProduct.left_inl] at heS
        have hμ1 : μ.1 = TauCeti.Nat.Partition.ones n :=
          (partitionType_canonicalPartition μ.1).symm.trans (heS ▸ partitionType_one n)
        exact absurd hμ1 μ.2
      · obtain ⟨ν, hνI₂, hJ⟩ := Set.mem_iUnion₂.mp heI₂
        rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl,
          partitionType_canonicalPartition] at hJ
        have hEq : ν = μ := Subtype.ext hJ.symm
        exact hEq ▸ hνI₂
    · rw [← SetLike.mem_coe, coe_symContainingSubmonoidOfDownset] at hx ⊢
      rcases hx with hxS | hxI₁
      · exact Or.inl hxS
      · obtain ⟨μ, hμI₁, hxJ⟩ := Set.mem_iUnion₂.mp hxI₁
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨μ, hsub hμI₁, hxJ⟩)

/-- Subsection 2.2 (`main.tex:194`): order isomorphism between antichains of
$(\mathrm{Par}_n^*, \preceq)$ and submonoids of $T\mathfrak{S}_n$ containing $\mathfrak{S}_n$. -/
noncomputable def antichainOrderIsoSymContainingSubmonoid (n : ℕ) :
    Order.Antichain (ProperPartition n) ≃o SymContainingSubmonoid n :=
  Order.Antichain.lowerClosureOrderIso.trans (downsetOrderIsoSymContainingSubmonoid n)

/-! ### 2. Minimal Generating Sets from Maximal Antichains (Theorem 1.2 and Corollary 2.8) -/

/-- Theorem 1.2: if $I$ is a down-set of $(\mathrm{Par}_n^*, \preceq)$ with
maximal antichain $\max(I)$ and $M = \mathfrak{S}_n \sqcup \bigsqcup_{\lambda \in I} J_\lambda$,
then for any choice of representatives $h_\lambda \in \mathcal{P}_n$ with $\|h_\lambda\| = \lambda$,
$M$ is generated as a submonoid of $T\mathfrak{S}_n$ by the simple transpositions
$s_1, \dots, s_{n-1}$ together with $\{h_\lambda \mid \lambda \in \max(I)\}$. -/
theorem submonoid_eq_closure_simpleTranspositions_union_antichain {n : ℕ}
    (I : LowerSet (ProperPartition n))
    (h : I.maximalAntichain → PartitionMonoid n)
    (hh : ∀ a : I.maximalAntichain, partitionType (h a) = a.1.1) :
    (symContainingSubmonoidOfDownset I).1 =
      Submonoid.closure
        (Set.range (simpleTranspositionInTSym (n := n)) ∪
          Set.range (fun a : I.maximalAntichain ↦ partitionEmbedding n (h a))) := by
  let N := Submonoid.closure
    (Set.range (simpleTranspositionInTSym (n := n)) ∪
      Set.range (fun a : I.maximalAntichain ↦ partitionEmbedding n (h a)))
  have hS_le_N : symSubmonoid n ≤ N := by
    rw [← submonoidClosure_range_simpleTranspositionInTSym n]
    exact Submonoid.closure_mono Set.subset_union_left
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [Monoid.SemidirectProduct.eq_inl_mul_inr x]
    refine N.mul_mem ?_ (hS_le_N ⟨x.right, rfl⟩)
    by_cases hx1 : x.left = 1
    · rw [hx1, map_one]
      exact N.one_mem
    · have hx_type_ne : partitionType x.left ≠ TauCeti.Nat.Partition.ones n :=
        fun hones ↦ hx1 (partitionType_eq_ones_iff.mp hones)
      let μ : ProperPartition n := ⟨partitionType x.left, hx_type_ne⟩
      have hμI : μ ∈ I := by
        rw [← SetLike.mem_coe, coe_symContainingSubmonoidOfDownset] at hx
        rcases hx with hxS | hxI
        · exact absurd (mem_symSubmonoid_iff_left_eq_one.mp hxS) hx1
        · obtain ⟨ν, hνI, hxJ⟩ := Set.mem_iUnion₂.mp hxI
          rw [mem_jClass_iff] at hxJ
          have hEq : ν = μ := Subtype.ext hxJ.symm
          exact hEq ▸ hνI
      have hμ_closure : μ ∈ lowerClosure (I.maximalAntichain : Set (ProperPartition n)) := by
        rw [LowerSet.lowerClosure_maximalAntichain]
        exact hμI
      obtain ⟨μᵢ, hμᵢ_max, hle_i⟩ := hμ_closure
      let aᵢ : I.maximalAntichain := ⟨μᵢ, hμᵢ_max⟩
      have haᵢ_mem : partitionEmbedding n (h aᵢ) ∈ N :=
        Submonoid.subset_closure (Or.inr ⟨aᵢ, rfl⟩)
      have hgen_le : symGenByPartition (h aᵢ) ≤ N :=
        symGenByPartition_le hS_le_N haᵢ_mem
      have hx_left_gen : partitionEmbedding n x.left ∈ symGenByPartition (h aᵢ) := by
        rw [mem_symGenByPartition_iff_partitionProdLE hx_type_ne, hh aᵢ]
        exact hle_i
      exact hgen_le hx_left_gen
  · refine Submonoid.closure_le.mpr ?_
    rintro x (hxS | ⟨a, rfl⟩)
    · have hx_sym : x ∈ symSubmonoid n := by
        rw [← submonoidClosure_range_simpleTranspositionInTSym n]
        exact Submonoid.subset_closure hxS
      exact (symContainingSubmonoidOfDownset I).2 hx_sym
    · have haI : a.1 ∈ I := by
        have ha_cl : a.1 ∈ lowerClosure (I.maximalAntichain : Set (ProperPartition n)) :=
          ⟨a.1, a.2, le_rfl⟩
        rwa [LowerSet.lowerClosure_maximalAntichain I] at ha_cl
      change partitionEmbedding n (h a) ∈
        ((symContainingSubmonoidOfDownset I).1 : Set (TiedSymmetricMonoid n))
      rw [coe_symContainingSubmonoidOfDownset]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨a.1, haI,
        by rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl, hh a]⟩)

/-- Theorem 1.2 (, finite-indexed form): when
$\max(I) = \{\lambda_1, \dots, \lambda_k\}$ with representatives $h_1, \dots, h_k \in \mathcal{P}_n$
($\|h_i\| = \lambda_i$), the submonoid $M$ is generated by $s_1, \dots, s_{n-1}$ and
$h_1, \dots, h_k$. -/
theorem submonoid_eq_closure_simpleTranspositions_union_fin_antichain {n k : ℕ}
    (I : LowerSet (ProperPartition n))
    (lam : Fin k → ProperPartition n)
    (hlam : Set.range lam = (I.maximalAntichain : Set (ProperPartition n)))
    (h : Fin k → PartitionMonoid n)
    (hh : ∀ i : Fin k, partitionType (h i) = (lam i).1) :
    (symContainingSubmonoidOfDownset I).1 =
      Submonoid.closure
        (Set.range (simpleTranspositionInTSym (n := n)) ∪
          Set.range (fun i : Fin k ↦ partitionEmbedding n (h i))) := by
  classical
  have hex : ∀ a : I.maximalAntichain, ∃ i : Fin k, lam i = a.1 := by
    intro a
    have ha : a.1 ∈ Set.range lam := hlam.symm ▸ a.2
    exact ha
  choose idx hidx using hex
  refine le_antisymm ?_ ?_
  · rw [submonoid_eq_closure_simpleTranspositions_union_antichain I (fun a ↦ h (idx a))
      (fun a ↦ (hh (idx a)).trans (congrArg Subtype.val (hidx a)))]
    refine Submonoid.closure_mono ?_
    rintro x (hxS | ⟨a, rfl⟩)
    · exact Or.inl hxS
    · exact Or.inr ⟨idx a, rfl⟩
  · refine Submonoid.closure_le.mpr ?_
    rintro x (hxS | ⟨i, rfl⟩)
    · have hx_sym : x ∈ symSubmonoid n := by
        rw [← submonoidClosure_range_simpleTranspositionInTSym n]
        exact Submonoid.subset_closure hxS
      exact (symContainingSubmonoidOfDownset I).2 hx_sym
    · have hi_max : lam i ∈ (I.maximalAntichain : Set (ProperPartition n)) := hlam ▸ ⟨i, rfl⟩
      have hiI : lam i ∈ I := by
        have hi_cl : lam i ∈ lowerClosure (I.maximalAntichain : Set (ProperPartition n)) :=
          ⟨lam i, hi_max, le_rfl⟩
        rwa [LowerSet.lowerClosure_maximalAntichain I] at hi_cl
      change partitionEmbedding n (h i) ∈
        ((symContainingSubmonoidOfDownset I).1 : Set (TiedSymmetricMonoid n))
      rw [coe_symContainingSubmonoidOfDownset]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨lam i, hiI,
        by rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl,
          hh i]⟩)

/-- Corollary 2.8 (, inside $\mathcal{P}_n$): $\mathcal{P}_n^M$ is generated as a
submonoid of $\mathcal{P}_n$ by the set of all $\mathfrak{S}_n$-conjugates
$\{s \cdot h_\lambda \mid \lambda \in \max(I),\; s \in \mathfrak{S}_n\}$. -/
theorem partitionSubmonoidOf_eq_closure_perm_orbit {n : ℕ}
    (I : LowerSet (ProperPartition n))
    (h : I.maximalAntichain → PartitionMonoid n)
    (hh : ∀ a : I.maximalAntichain, partitionType (h a) = a.1.1) :
    partitionSubmonoidOf (symContainingSubmonoidOfDownset I).1 =
      Submonoid.closure
        {e : PartitionMonoid n |
          ∃ (a : I.maximalAntichain) (s : Equiv.Perm (Fin n)), setoidPermAction n s (h a) = e} := by
  let M := (symContainingSubmonoidOfDownset I).1
  have hM_sym : symSubmonoid n ≤ M := (symContainingSubmonoidOfDownset I).2
  let T := Submonoid.closure
    {e : PartitionMonoid n |
      ∃ (a : I.maximalAntichain) (s : Equiv.Perm (Fin n)), setoidPermAction n s (h a) = e}
  refine le_antisymm ?_ ?_
  · intro e heM
    by_cases he1 : e = 1
    · subst he1; exact T.one_mem
    · have he_type_ne : partitionType e ≠ TauCeti.Nat.Partition.ones n :=
        fun hones ↦ he1 (partitionType_eq_ones_iff.mp hones)
      have he_in_M : partitionEmbedding n e ∈ (symContainingSubmonoidOfDownset I).1 := heM
      rw [submonoid_eq_closure_simpleTranspositions_union_antichain I h hh] at he_in_M
      rcases exists_list_prod_of_mem_symGenByPartition_family I h he_in_M with
        hS | ⟨l, _, hl_mem, hl_prod⟩
      · rw [mem_symSubmonoid_iff_left_eq_one, partitionEmbedding_apply,
          Monoid.SemidirectProduct.left_inl] at hS
        exact absurd hS he1
      · rw [partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl] at hl_prod
        rw [hl_prod]
        exact T.list_prod_mem fun d hd ↦ Submonoid.subset_closure (hl_mem d hd)
  · refine Submonoid.closure_le.mpr ?_
    rintro e ⟨a, s, rfl⟩
    have haI : a.1 ∈ I := by
      have ha_cl : a.1 ∈ lowerClosure (I.maximalAntichain : Set (ProperPartition n)) :=
        ⟨a.1, a.2, le_rfl⟩
      rwa [LowerSet.lowerClosure_maximalAntichain I] at ha_cl
    have hha_mem : h a ∈ partitionSubmonoidOf M := by
      rw [mem_partitionSubmonoidOf_iff, ← SetLike.mem_coe]
      change partitionEmbedding n (h a) ∈
        ((symContainingSubmonoidOfDownset I).1 : Set (TiedSymmetricMonoid n))
      rw [coe_symContainingSubmonoidOfDownset]
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨a.1, haI,
        by rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl, hh a]⟩)
    exact partitionSubmonoidOf_smul_mem hM_sym s hha_mem
where
  exists_list_prod_of_mem_symGenByPartition_family (I : LowerSet (ProperPartition n))
      (h : I.maximalAntichain → PartitionMonoid n)
      {x : TiedSymmetricMonoid n}
      (hx : x ∈ Submonoid.closure
        (Set.range (simpleTranspositionInTSym (n := n)) ∪
          Set.range (fun a : I.maximalAntichain ↦ partitionEmbedding n (h a)))) :
      x ∈ symSubmonoid n ∨
        ∃ l : List (PartitionMonoid n), l ≠ [] ∧
          (∀ d ∈ l, ∃ (a : I.maximalAntichain) (s : Equiv.Perm (Fin n)),
            setoidPermAction n s (h a) = d) ∧
          x.left = l.prod := by
    induction hx using Submonoid.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨simpleTransposition i, rfl⟩
      · right
        refine ⟨[h a], List.cons_ne_nil _ _, ?_, ?_⟩
        · intro d hd
          rcases List.mem_singleton.mp hd with rfl
          exact ⟨a, 1, by simp⟩
        · dsimp only
          rw [List.prod_singleton, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl]
    | one => exact Or.inl (Submonoid.one_mem _)
    | mul a b _ _ iha ihb =>
      rcases iha with haS | ⟨la, hla_ne, hla_mem, hla_prod⟩
      · rcases ihb with hbS | ⟨lb, hlb_ne, hlb_mem, hlb_prod⟩
        · exact Or.inl ((symSubmonoid n).mul_mem haS hbS)
        · right
          obtain ⟨s, rfl⟩ := mem_symSubmonoid_iff.mp haS
          refine ⟨lb.map (setoidPermAction n s), by simp [hlb_ne], ?_, ?_⟩
          · intro d hd
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
            obtain ⟨a₀, t, rfl⟩ := hlb_mem c hc
            refine ⟨a₀, s * t, ?_⟩
            rw [map_mul]
            rfl
          · rw [← map_list_prod (setoidPermAction n s) lb, ← hlb_prod]
            simp [symEmbedding_apply]
      · rcases ihb with hbS | ⟨lb, _, hlb_mem, hlb_prod⟩
        · right
          obtain ⟨s, rfl⟩ := mem_symSubmonoid_iff.mp hbS
          refine ⟨la, hla_ne, hla_mem, ?_⟩
          simp [symEmbedding_apply, hla_prod]
        · right
          refine ⟨la ++ lb.map (setoidPermAction n a.right),
            List.append_ne_nil_of_left_ne_nil hla_ne _, ?_, ?_⟩
          · intro d hd
            rcases List.mem_append.mp hd with hda | hdb
            · exact hla_mem d hda
            · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hdb
              obtain ⟨a₀, t, rfl⟩ := hlb_mem c hc
              refine ⟨a₀, a.right * t, ?_⟩
              rw [map_mul]
              rfl
          · rw [List.prod_append, ← map_list_prod (setoidPermAction n a.right) lb,
              ← hla_prod, ← hlb_prod, Monoid.SemidirectProduct.mul_left]

/-- Corollary 2.8 (, inside $T\mathfrak{S}_n$): the embedded submonoid
$\iota_1(\mathcal{P}_n^M) \le T\mathfrak{S}_n$ is generated by all conjugates
$s h_\lambda s^{-1}$ with $\lambda \in \max(I)$ and $s \in \mathfrak{S}_n$. -/
theorem map_partitionSubmonoidOf_eq_closure_conj {n : ℕ}
    (I : LowerSet (ProperPartition n))
    (h : I.maximalAntichain → PartitionMonoid n)
    (hh : ∀ a : I.maximalAntichain, partitionType (h a) = a.1.1) :
    (partitionSubmonoidOf (symContainingSubmonoidOfDownset I).1).map (partitionEmbedding n) =
      Submonoid.closure
        {x : TiedSymmetricMonoid n |
          ∃ (a : I.maximalAntichain) (s : Equiv.Perm (Fin n)),
            symEmbedding n s * partitionEmbedding n (h a) * symEmbedding n s⁻¹ = x} := by
  rw [partitionSubmonoidOf_eq_closure_perm_orbit I h hh, MonoidHom.map_mclosure]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, s, rfl⟩, rfl⟩
    refine ⟨a, s, ?_⟩
    simp only [symEmbedding_apply, partitionEmbedding_apply,
      Monoid.SemidirectProduct.inr_conj_inl]
  · rintro ⟨a, s, rfl⟩
    refine ⟨setoidPermAction n s (h a), ⟨a, s, rfl⟩, ?_⟩
    simp only [symEmbedding_apply, partitionEmbedding_apply,
      Monoid.SemidirectProduct.inr_conj_inl]

/-! ### 3. Concrete Examples and Non-Vacuity Witnesses (Figures 0–3) -/

/-- Figure 0 (, `main.tex:94` & `111`): in $T\mathfrak{S}_4$, for
$s = s_0 s_2 s_1$, $e = (\{0, 2\}, \{1, 3\})$, and $e' = (\{0, 1\}, \{2, 3\})$, we have
$e' = s^{-1} \cdot e$ and $\iota_1(e)\,\iota_2(s) = \iota_2(s)\,\iota_1(e')$. -/
theorem figureZero_commutation_finFour :
    let s : Equiv.Perm (Fin 4) :=
      simpleTransposition ⟨0, by omega⟩ *
        simpleTransposition ⟨2, by omega⟩ *
        simpleTransposition ⟨1, by omega⟩
    let e : PartitionMonoid 4 :=
      Semigroup.SupMonoid.ofSup (Setoid.ker fun i : Fin 4 ↦ i.val % 2)
    let e' : PartitionMonoid 4 :=
      Semigroup.SupMonoid.ofSup (Setoid.ker fun i : Fin 4 ↦ i.val / 2)
    setoidPermAction 4 s⁻¹ e = e' ∧
      partitionEmbedding 4 e * symEmbedding 4 s =
        symEmbedding 4 s * partitionEmbedding 4 e' := by
  intro s e e'
  have hact : setoidPermAction 4 s⁻¹ e = e' := by
    apply Semigroup.SupMonoid.ext
    ext x y
    change ((s x).val % 2 = (s y).val % 2) ↔ (x.val / 2 = y.val / 2)
    simp only [s, Equiv.Perm.mul_apply, simpleTransposition_def,
      TauCeti.BraidGroup.val_transposition_apply]
    fin_cases x <;> fin_cases y <;> decide
  refine ⟨hact, ?_⟩
  rw [← hact]
  simp only [partitionEmbedding_apply, symEmbedding_apply,
    Monoid.SemidirectProduct.inl_mul_inr_eq_inr_mul_inl]

/-- Figure 1 (, `main.tex:134–135`): the tied-symmetric monoid $T\mathfrak{S}_3$
has cardinality $30$, with $\mathfrak{S}_3 = J_{(1,1,1)}$ of cardinality $6$ and
$J_{(2,1)}, J_{(3)}$ both nonempty. -/
theorem card_tiedSymmetricMonoid_three :
    let : Fintype (Setoid (Fin 3)) :=
      Fintype.ofEquiv _ (Setoid.finpartitionOrderIso (α := Fin 3)).symm.toEquiv
    Fintype.card (TiedSymmetricMonoid 3) = 30 ∧
      (jClass 3 (⟨{2, 1}, by decide, rfl⟩ : (3 : ℕ).Partition)).Nonempty ∧
      (jClass 3 (⟨{3}, by decide, rfl⟩ : (3 : ℕ).Partition)).Nonempty := by
  let : Fintype (Setoid (Fin 3)) :=
    Fintype.ofEquiv _ (Setoid.finpartitionOrderIso (α := Fin 3)).symm.toEquiv
  refine ⟨?_, ?_, ?_⟩
  · rw [Monoid.SemidirectProduct.card, Semigroup.SupMonoid.card,
      Fintype.card_perm, Fintype.card_fin]
    have hsetoid3 : Fintype.card (Setoid (Fin 3)) = 5 := by
      classical
      let S3 := {t : Bool × Bool × Bool //
        (t.1 = true ∧ t.2.1 = true → t.2.2 = true) ∧
        (t.1 = true ∧ t.2.2 = true → t.2.1 = true) ∧
        (t.2.1 = true ∧ t.2.2 = true → t.1 = true)}
      have heq3 : Setoid (Fin 3) ≃ S3 :=
        { toFun := fun r ↦
            ⟨(decide (r 0 1), decide (r 0 2), decide (r 1 2)), by
              simp only [decide_eq_true_eq]
              exact ⟨fun ⟨h01, h02⟩ ↦ r.trans (r.symm h01) h02,
                fun ⟨h01, h12⟩ ↦ r.trans h01 h12,
                fun ⟨h02, h12⟩ ↦ r.trans h02 (r.symm h12)⟩⟩
          invFun := fun t ↦
            { r := fun i j ↦
                if i.val = j.val then True
                else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then t.1.1 = true
                else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then t.1.2.1 = true
                else t.1.2.2 = true
              iseqv :=
                { refl := fun i ↦ by simp
                  symm := @fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
                  trans := @fun i j k hij hjk ↦ by
                    rcases t with ⟨⟨b01, b02, b12⟩, h0, h1, h2⟩
                    dsimp only at h0 h1 h2
                    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all } }
          left_inv := fun r ↦ by
            ext i j
            change (if i.val = j.val then True
              else if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then decide (r 0 1) = true
              else if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then decide (r 0 2) = true
              else decide (r 1 2) = true) ↔ r i j
            fin_cases i <;> fin_cases j <;>
              simp only [one_ne_zero, zero_ne_one, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
                OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, ↓reduceIte, and_self, and_true,
                and_false, or_self, or_true, true_or, Fin.isValue, decide_eq_true_eq,
                Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;>
              first
              | exact iff_of_true trivial (r.refl _)
              | exact ⟨fun h ↦ r.symm h, fun h ↦ r.symm h⟩
          right_inv := fun ⟨⟨b01, b02, b12⟩, hprop⟩ ↦ by
            ext <;> cases b01 <;> cases b02 <;> cases b12 <;> dsimp only <;> simp }
      rw [Fintype.card_congr heq3]
      decide
    rw [hsetoid3]
    decide
  · let μ₂₁ : (3 : ℕ).Partition := ⟨{2, 1}, by decide, rfl⟩
    refine ⟨partitionEmbedding 3 (canonicalPartition μ₂₁), ?_⟩
    rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl,
      partitionType_canonicalPartition]
  · let μ₃ : (3 : ℕ).Partition := ⟨{3}, by decide, rfl⟩
    refine ⟨partitionEmbedding 3 (canonicalPartition μ₃), ?_⟩
    rw [mem_jClass_iff, partitionEmbedding_apply, Monoid.SemidirectProduct.left_inl,
      partitionType_canonicalPartition]

/-- Figure 2 (, `main.tex:163` & `190`): in $(\mathrm{Par}_4^*, \preceq)$,
$(4) \prec (3,1) \prec (2,1,1)$ and $(4) \prec (2,2) \prec (2,1,1)$, while $(3,1)$ and $(2,2)$
are incomparable. -/
theorem properPartitionFour_poset_relations :
    let p4 : ProperPartition 4 :=
      ⟨⟨{4}, by decide, rfl⟩, fun h ↦ by
        have hp := congrArg Nat.Partition.parts h
        rw [TauCeti.Nat.Partition.ones_parts] at hp
        exact absurd hp (by decide)⟩
    let p31 : ProperPartition 4 :=
      ⟨⟨{3, 1}, by decide, rfl⟩, fun h ↦ by
        have hp := congrArg Nat.Partition.parts h
        rw [TauCeti.Nat.Partition.ones_parts] at hp
        exact absurd hp (by decide)⟩
    let p22 : ProperPartition 4 :=
      ⟨⟨{2, 2}, by decide, rfl⟩, fun h ↦ by
        have hp := congrArg Nat.Partition.parts h
        rw [TauCeti.Nat.Partition.ones_parts] at hp
        exact absurd hp (by decide)⟩
    let p211 : ProperPartition 4 :=
      ⟨⟨{2, 1, 1}, by decide, rfl⟩, fun h ↦ by
        have hp := congrArg Nat.Partition.parts h
        rw [TauCeti.Nat.Partition.ones_parts] at hp
        exact absurd hp (by decide)⟩
    PartitionProdLE p4.1 p31.1 ∧ PartitionProdLE p4.1 p22.1 ∧
      PartitionProdLE p31.1 p211.1 ∧ PartitionProdLE p22.1 p211.1 ∧
      ¬ PartitionProdLE p31.1 p22.1 ∧ ¬ PartitionProdLE p22.1 p31.1 := by
  intro p4 p31 p22 p211
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [partitionProdLE_iff_isCoarser_and_minNonOnePart]
    refine ⟨⟨({{3, 1}} : Multiset (Multiset ℕ)), by decide, by decide, by decide⟩, ?_⟩
    decide
  · rw [partitionProdLE_iff_isCoarser_and_minNonOnePart]
    refine ⟨⟨({{2, 2}} : Multiset (Multiset ℕ)), by decide, by decide, by decide⟩, ?_⟩
    decide
  · rw [partitionProdLE_iff_isCoarser_and_minNonOnePart]
    refine ⟨⟨({{2, 1}, {1}} : Multiset (Multiset ℕ)), by decide, by decide, by decide⟩, ?_⟩
    decide
  · rw [partitionProdLE_iff_isCoarser_and_minNonOnePart]
    refine ⟨⟨({{2}, {1, 1}} : Multiset (Multiset ℕ)), by decide, by decide, by decide⟩, ?_⟩
    decide
  · intro h
    have hc := partitionProdLE_isCoarser h
    have h1 : p31.1.parts.card = 2 := rfl
    have h2 : p22.1.parts.card = 2 := rfl
    have heq := (Nat.Partition.isCoarser_iff_eq_of_card_parts_eq (h1.trans h2.symm)).mp hc
    have h3 : (3 : ℕ) ∈ p31.1.parts := by decide
    have h22_parts : p22.1.parts = {2, 2} := rfl
    rw [heq, h22_parts] at h3
    have h3_false : ¬ ((3 : ℕ) ∈ ({2, 2} : Multiset ℕ)) := by decide
    exact h3_false h3
  · intro h
    have hc := partitionProdLE_isCoarser h
    have h1 : p22.1.parts.card = 2 := rfl
    have h2 : p31.1.parts.card = 2 := rfl
    have heq := (Nat.Partition.isCoarser_iff_eq_of_card_parts_eq (h1.trans h2.symm)).mp hc
    have h3 : (3 : ℕ) ∈ p31.1.parts := by decide
    have h22_parts : p22.1.parts = {2, 2} := rfl
    rw [← heq, h22_parts] at h3
    have h3_false : ¬ ((3 : ℕ) ∈ ({2, 2} : Multiset ℕ)) := by decide
    exact h3_false h3

/-- Figure 3 (, `main.tex:209–211`): in $T\mathfrak{S}_4$, the indiscrete
idempotent $h = (\{0, 1, 2, 3\}) = \top \in \mathcal{P}_4$ is central in $T\mathfrak{S}_4$, and
the submonoid $M$ generated by $\{s_1, s_2, s_3, h\}$ has $\mathcal{P}_4^M = \{1, h\}$ of
cardinality $2$ and $|M| = 48$. -/
theorem indiscretePartitionFour_central_and_card :
    let _instFin4 : Fintype (Setoid (Fin 4)) :=
      Fintype.ofEquiv _ (Setoid.finpartitionOrderIso (α := Fin 4)).symm.toEquiv
    let h : PartitionMonoid 4 := Semigroup.SupMonoid.ofSup (⊤ : Setoid (Fin 4))
    let M := Submonoid.closure
      (Set.range (simpleTranspositionInTSym (n := 4)) ∪ {partitionEmbedding 4 h})
    let _instDecM : DecidablePred (· ∈ M) := Classical.decPred _
    (∀ x : TiedSymmetricMonoid 4, partitionEmbedding 4 h * x = x * partitionEmbedding 4 h) ∧
      (partitionSubmonoidOf M : Set (PartitionMonoid 4)) = {1, h} ∧
      Fintype.card M = 48 := by
  intro _ h M _
  have hfix : ∀ s : Equiv.Perm (Fin 4), setoidPermAction 4 s h = h := fun s ↦
    Semigroup.SupMonoid.ext (Setoid.smul_top s)
  have hcentral : ∀ x : TiedSymmetricMonoid 4,
      partitionEmbedding 4 h * x = x * partitionEmbedding 4 h := by
    intro x
    refine Monoid.SemidirectProduct.ext ?_ ?_
    · simp only [partitionEmbedding_apply, Monoid.SemidirectProduct.mul_left,
        Monoid.SemidirectProduct.left_inl, Monoid.SemidirectProduct.right_inl,
        map_one, hfix x.right]
      exact mul_comm _ _
    · simp
  have hM_eq : M = symGenByPartition (n := 4) h := by
    refine le_antisymm ?_ ?_
    · refine Submonoid.closure_le.mpr ?_
      rintro x (hxS | rfl)
      · have hx_sym : x ∈ symSubmonoid 4 := by
          rw [← submonoidClosure_range_simpleTranspositionInTSym 4]
          exact Submonoid.subset_closure hxS
        exact symSubmonoid_le_symGenByPartition (n := 4) h hx_sym
      · exact partitionEmbedding_mem_symGenByPartition (n := 4) h
    · refine Submonoid.closure_le.mpr ?_
      rintro x (hxS | rfl)
      · rw [← submonoidClosure_range_simpleTranspositionInTSym 4] at hxS
        exact Submonoid.closure_mono Set.subset_union_left hxS
      · exact Submonoid.subset_closure (Or.inr rfl)
  have hM_carrier : (M : Set (TiedSymmetricMonoid 4)) =
      {x : TiedSymmetricMonoid 4 | x.left = 1 ∨ x.left = h} := by
    rw [hM_eq]
    ext x
    rw [symGenByPartition_eq_symSubmonoid_union_biUnion_jClass]
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, SetLike.mem_coe,
      mem_symSubmonoid_iff_left_eq_one, mem_jClass_iff, Set.mem_ofPred_eq]
    have htype_h : partitionType h = Nat.Partition.indiscrete 4 :=
      Setoid.finBlockPartition_top
    refine ⟨?_, ?_⟩
    · rintro (hx1 | ⟨μ, hle, hx_type⟩)
      · exact Or.inl hx1
      · have hc : μ.IsCoarser (Nat.Partition.indiscrete 4) :=
          htype_h ▸ partitionProdLE_isCoarser hle
        have hμ_ind : μ = Nat.Partition.indiscrete 4 :=
          Nat.Partition.isCoarser_indiscrete_iff.mp hc
        right
        have hleft_top : x.left.toSup = ⊤ :=
          Setoid.finBlockPartition_eq_indiscrete_iff.mp (hx_type.trans hμ_ind)
        exact Semigroup.SupMonoid.ext hleft_top
    · rintro (hx1 | hxh)
      · exact Or.inl hx1
      · right
        refine ⟨Nat.Partition.indiscrete 4, htype_h ▸ PartitionProdLE.refl _, ?_⟩
        rw [hxh, htype_h]
  have hPM : (partitionSubmonoidOf M : Set (PartitionMonoid 4)) = {1, h} := by
    ext e
    rw [SetLike.mem_coe, mem_partitionSubmonoidOf_iff, ← SetLike.mem_coe, hM_carrier]
    simp
  have hcard : Fintype.card M = 48 := by
    classical
    have hsym_le : symSubmonoid 4 ≤ M := by
      rw [hM_eq]
      exact symSubmonoid_le_symGenByPartition (n := 4) h
    have heq := Fintype.card_congr (submonoidSemidirectEquiv hsym_le).toEquiv
    rw [Monoid.SemidirectProduct.card] at heq
    have hcard_PM : Fintype.card (Monoid.SemidirectProduct.leftSubmonoid M) = 2 := by
      have hset : (Monoid.SemidirectProduct.leftSubmonoid M : Set (PartitionMonoid 4)) = {1, h} :=
        hPM
      have hne : (1 : PartitionMonoid 4) ≠ h := by
        intro heq1
        have htop : (⊥ : Setoid (Fin 4)) = ⊤ := congrArg Semigroup.SupMonoid.toSup heq1
        have hrel : (⊥ : Setoid (Fin 4)) 0 1 := htop.symm ▸ trivial
        simp at hrel
      have h1_mem : (1 : PartitionMonoid 4) ∈ Monoid.SemidirectProduct.leftSubmonoid M :=
        (Monoid.SemidirectProduct.leftSubmonoid M).one_mem
      have hh_mem : h ∈ Monoid.SemidirectProduct.leftSubmonoid M := by
        rw [← SetLike.mem_coe, hset]
        exact Or.inr rfl
      have heq_bool : Monoid.SemidirectProduct.leftSubmonoid M ≃ Bool :=
        { toFun := fun x ↦ decide (x.1 = 1)
          invFun := fun b ↦ if b then ⟨1, h1_mem⟩ else ⟨h, hh_mem⟩
          left_inv := fun ⟨e, he⟩ ↦ by
            have he' : e = 1 ∨ e = h := by
              rw [← SetLike.mem_coe, hset] at he
              exact he
            rcases he' with rfl | rfl
            · simp
            · simp [hne.symm]
          right_inv := fun b ↦ by
            cases b <;> simp [hne.symm] }
      rw [Fintype.card_congr heq_bool, Fintype.card_bool]
    rw [hcard_PM, Fintype.card_perm, Fintype.card_fin] at heq
    have hfact4 : Nat.factorial 4 = 24 := rfl
    rw [hfact4] at heq
    omega
  exact ⟨hcentral, hPM, hcard⟩

end Papers.arxiv_2607_03727
