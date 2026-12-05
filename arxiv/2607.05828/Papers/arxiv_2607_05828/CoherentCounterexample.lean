module

public import Papers.arxiv_2607_05828.SmythCoherence
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Compact

/-!
# Coherent $T_1$ Space Whose Smyth Powerspace Fails Coherence

Formalization of Section 4 (`prop:X-coherent` through `thm:counterexample`) of Rongqi Xiao and
Xiaodong Jia, "Coherence of Smyth powerspaces" (`arXiv:2607.05828`, 2026-07-07).

## Main declarations

- `Papers.arxiv_2607_05828.CoherentCounterexample`: the countable space
  $X = X^+ \sqcup X^-$ equipped with the topology $\tau$ whose open sets are $\emptyset$,
  cofinite subsets of $X$, and subsets of $X^+$ cofinite in $X^+$.
- `Papers.arxiv_2607_05828.coherentCounterexample_t1`,
  `Papers.arxiv_2607_05828.coherentCounterexample_secondCountable`,
  `Papers.arxiv_2607_05828.coherentCounterexample_isCompact_subset`,
  `Papers.arxiv_2607_05828.coherentCounterexample_compactSpace`,
  `Papers.arxiv_2607_05828.coherentCounterexample_locallyCompactSpace`,
  `Papers.arxiv_2607_05828.coherentCounterexample_isCoherentSpace`: Proposition 4.2
  (`prop:X-coherent`).
- `Papers.arxiv_2607_05828.coherentCounterexample_not_weaklyHausdorff`: Proposition 4.3
  (`prop:not-weh`).
- `Papers.arxiv_2607_05828.subbasis_smythSpace_coherentCounterexample`: Lemma 4.4
  (`lem:subbasis`).
- `Papers.arxiv_2607_05828.alexander_criterion_smythSpace_coherentCounterexample`: Lemma 4.5
  (`lem:alexander`).
- `Papers.arxiv_2607_05828.familyA_isCompactSaturated`,
  `Papers.arxiv_2607_05828.familyB_isCompactSaturated`,
  `Papers.arxiv_2607_05828.familyC_isSaturated`: Proposition 4.6
  (`prop:A-B-compactsaturated-C-saturated`).
- `Papers.arxiv_2607_05828.familyA_inter_familyB`,
  `Papers.arxiv_2607_05828.familyC_not_isCompact`: Proposition 4.7 (`prop:C-not-compact`).
- `Papers.arxiv_2607_05828.not_isCoherentSpace_smythSpace_coherentCounterexample`,
  `Papers.arxiv_2607_05828.exists_coherent_not_coherent_smythSpace`: Theorem 4.8
  (`thm:counterexample`).

## Source correspondence

- `main.tex` (`arXiv:2607.05828`, Section 4, lines 341–571).

## Formalization Notes

None.
-/

public section

open Set Filter Topology TopologicalSpace

namespace Papers.arxiv_2607_05828

/-! ### The space $X = X^+ \sqcup X^-$ and its topology $\tau$ -/

/-- Underlying set $X = X^+ \sqcup X^-$ of the Section 4 counterexample, consisting of positive
points $n^+$ (`pos n`) and negative points $n^-$ (`neg n`) for $n \in \mathbb{N}$. -/
inductive CoherentCounterexample : Type
  | pos : ℕ → CoherentCounterexample
  | neg : ℕ → CoherentCounterexample
  deriving DecidableEq

namespace CoherentCounterexample

instance : Countable CoherentCounterexample :=
  Function.Injective.countable
    (f := fun
      | .pos n => (Sum.inl n : ℕ ⊕ ℕ)
      | .neg n => Sum.inr n)
    (fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl)

/-- The positive part $X^+ = \{n^+ : n \in \mathbb{N}\}$. -/
def posSet : Set CoherentCounterexample := Set.range CoherentCounterexample.pos

/-- The negative part $X^- = \{n^- : n \in \mathbb{N}\}$. -/
def negSet : Set CoherentCounterexample := Set.range CoherentCounterexample.neg

@[simp]
theorem pos_mem_posSet (n : ℕ) : pos n ∈ posSet := ⟨n, rfl⟩

@[simp]
theorem neg_mem_negSet (n : ℕ) : neg n ∈ negSet := ⟨n, rfl⟩

@[simp]
theorem pos_notMem_negSet (n : ℕ) : pos n ∉ negSet := by
  rintro ⟨m, h⟩
  cases h

@[simp]
theorem neg_notMem_posSet (n : ℕ) : neg n ∉ posSet := by
  rintro ⟨m, h⟩
  cases h

theorem posSet_union_negSet : posSet ∪ negSet = Set.univ := by
  ext x
  cases x <;> simp

theorem disjoint_posSet_negSet : Disjoint posSet negSet := by
  rw [disjoint_left]
  rintro x ⟨n, rfl⟩ ⟨m, h⟩
  cases h

theorem compl_posSet : posSetᶜ = negSet := by
  ext x
  cases x <;> simp

theorem posSet_infinite : posSet.Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦ CoherentCounterexample.pos.inj h

theorem negSet_infinite : negSet.Infinite :=
  Set.infinite_range_of_injective fun _ _ h ↦ CoherentCounterexample.neg.inj h

/-- The topology $\tau$ on $X = X^+ \sqcup X^-$: open sets are $\emptyset$, cofinite subsets of
$X$, and subsets of $X^+$ that are cofinite in $X^+$. -/
instance : TopologicalSpace CoherentCounterexample where
  IsOpen U := U = ∅ ∨ Uᶜ.Finite ∨ (U ⊆ posSet ∧ (posSet \ U).Finite)
  isOpen_univ := Or.inr (Or.inl (by simp))
  isOpen_inter := by
    rintro U V (rfl | hUc | ⟨hUpos, hUfin⟩) (rfl | hVc | ⟨hVpos, hVfin⟩)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (inter_empty _)
    · exact Or.inr (Or.inl (by rw [compl_inter]; exact hUc.union hVc))
    · refine Or.inr (Or.inr ⟨inter_subset_right.trans hVpos, ?_⟩)
      have hsub : posSet \ (U ∩ V) ⊆ Uᶜ ∪ (posSet \ V) := by
        intro x hx
        by_cases hxU : x ∈ U
        · exact Or.inr ⟨hx.1, fun hxV ↦ hx.2 ⟨hxU, hxV⟩⟩
        · exact Or.inl hxU
      exact (hUc.union hVfin).subset hsub
    · exact Or.inl (inter_empty _)
    · refine Or.inr (Or.inr ⟨inter_subset_left.trans hUpos, ?_⟩)
      have hsub : posSet \ (U ∩ V) ⊆ (posSet \ U) ∪ Vᶜ := by
        intro x hx
        by_cases hxV : x ∈ V
        · exact Or.inl ⟨hx.1, fun hxU ↦ hx.2 ⟨hxU, hxV⟩⟩
        · exact Or.inr hxV
      exact (hUfin.union hVc).subset hsub
    · refine Or.inr (Or.inr ⟨inter_subset_left.trans hUpos, ?_⟩)
      rw [sdiff_inter]
      exact hUfin.union hVfin
  isOpen_sUnion := by
    intro 𝒮 h𝒮
    by_cases hall : ∀ S ∈ 𝒮, S = ∅
    · exact Or.inl (sUnion_eq_empty.mpr hall)
    · by_cases hcof : ∃ S ∈ 𝒮, Sᶜ.Finite
      · obtain ⟨S₀, hS₀𝒮, hS₀fin⟩ := hcof
        exact Or.inr (Or.inl (hS₀fin.subset (compl_subset_compl.mpr (subset_sUnion_of_mem hS₀𝒮))))
      · push Not at hall hcof
        obtain ⟨S₀, hS₀𝒮, hS₀ne⟩ := hall
        have hS₀ : S₀ ⊆ posSet ∧ (posSet \ S₀).Finite := by
          rcases h𝒮 S₀ hS₀𝒮 with h0 | hfin | hpos
          · exact (hS₀ne.ne_empty h0).elim
          · exact (hcof S₀ hS₀𝒮 hfin).elim
          · exact hpos
        refine Or.inr (Or.inr ⟨sUnion_subset fun S hS ↦ ?_,
          hS₀.2.subset (sdiff_subset_sdiff_right (subset_sUnion_of_mem hS₀𝒮))⟩)
        rcases h𝒮 S hS with rfl | hfin | ⟨hsub, _⟩
        · exact empty_subset _
        · exact (hcof S hS hfin).elim
        · exact hsub

theorem isOpen_iff {U : Set CoherentCounterexample} :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Finite ∨ (U ⊆ posSet ∧ (posSet \ U).Finite) :=
  Iff.rfl

end CoherentCounterexample

open CoherentCounterexample

/-! ### Basic topological properties of $X$ (Propositions 4.2 and 4.3) -/

/-- Proposition 4.2 (part 1): $X$ is a $T_1$ space. -/
instance coherentCounterexample_t1 : T1Space CoherentCounterexample :=
  ⟨fun x ↦ isOpen_compl_iff.mp (Or.inr (Or.inl (by simp)))⟩

/-- Proposition 4.2 (part 2): $X$ is second-countable. -/
theorem coherentCounterexample_secondCountable :
    SecondCountableTopology CoherentCounterexample := by
  let ℬ : Set (Set CoherentCounterexample) :=
    Set.range (fun F : Finset CoherentCounterexample ↦ (F : Set CoherentCounterexample)ᶜ) ∪
      Set.range (fun F : Finset CoherentCounterexample ↦ posSet \ (F : Set CoherentCounterexample))
  have hℬ_cnt : ℬ.Countable := (Set.countable_range _).union (Set.countable_range _)
  have hℬ_basis : TopologicalSpace.IsTopologicalBasis ℬ := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ (⟨F, rfl⟩ | ⟨F, rfl⟩)
      · exact Or.inr (Or.inl (by simp))
      · refine Or.inr (Or.inr ⟨sdiff_subset, ?_⟩)
        exact F.finite_toSet.subset fun x hx ↦ by
          by_contra hxF
          exact hx.2 ⟨hx.1, hxF⟩
    · intro x U hxU hUo
      rcases hUo with rfl | hUc | ⟨hUpos, hUfin⟩
      · exact hxU.elim
      · refine ⟨((hUc.toFinset : Finset CoherentCounterexample) : Set CoherentCounterexample)ᶜ,
          Or.inl ⟨hUc.toFinset, rfl⟩, ?_, ?_⟩
        · simpa using hxU
        · intro y hy
          simpa using hy
      · refine ⟨posSet \ ((hUfin.toFinset : Finset CoherentCounterexample) :
            Set CoherentCounterexample),
          Or.inr ⟨hUfin.toFinset, rfl⟩, ?_, ?_⟩
        · simp only [Set.mem_sdiff, Finset.mem_coe, Finite.mem_toFinset]
          exact ⟨hUpos hxU, fun h ↦ h.2 hxU⟩
        · intro y hy
          simp only [Set.mem_sdiff, Finset.mem_coe, Finite.mem_toFinset] at hy
          by_contra hyU
          exact hy.2 ⟨hy.1, hyU⟩
  exact ⟨⟨ℬ, hℬ_cnt, hℬ_basis.eq_generateFrom⟩⟩

/-- Proposition 4.2 (part 3): every subset of $X$ is compact. -/
theorem coherentCounterexample_isCompact_subset (A : Set CoherentCounterexample) :
    IsCompact A := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
  classical
  by_cases hemp : A = ∅
  · subst hemp
    exact ⟨∅, by simp⟩
  · have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr hemp
    have hfin_diff : ∃ i₀ : ι, (A \ U i₀).Finite := by
      by_cases hneg : (A ∩ negSet).Nonempty
      · obtain ⟨a, haA, ha_neg⟩ := hneg
        obtain ⟨i₀, haU⟩ := mem_iUnion.mp (hcov haA)
        have hUi₀_cof : (U i₀)ᶜ.Finite := by
          rcases hUo i₀ with h0 | hfin | ⟨hsub, _⟩
          · rw [h0] at haU
            exact haU.elim
          · exact hfin
          · obtain ⟨n, rfl⟩ := ha_neg
            exact (neg_notMem_posSet n (hsub haU)).elim
        exact ⟨i₀, hUi₀_cof.subset fun x hx ↦ hx.2⟩
      · obtain ⟨a, haA⟩ := hAne
        obtain ⟨i₀, haU⟩ := mem_iUnion.mp (hcov haA)
        have hApos : A ⊆ posSet := by
          intro x hxA
          cases x with
          | pos n => exact pos_mem_posSet n
          | neg n => exact (hneg ⟨.neg n, hxA, neg_mem_negSet n⟩).elim
        rcases hUo i₀ with h0 | hfin | ⟨_, hfin⟩
        · rw [h0] at haU
          exact haU.elim
        · exact ⟨i₀, hfin.subset fun x hx ↦ hx.2⟩
        · exact ⟨i₀, hfin.subset fun x hx ↦ ⟨hApos hx.1, hx.2⟩⟩
    obtain ⟨i₀, hfin⟩ := hfin_diff
    let F : Finset CoherentCounterexample := hfin.toFinset
    have hidx : ∀ x : CoherentCounterexample, x ∈ F → ∃ i : ι, x ∈ U i := by
      intro x hx
      rw [Finite.mem_toFinset] at hx
      exact mem_iUnion.mp (hcov hx.1)
    choose idx hidx_mem using hidx
    refine ⟨insert i₀ (F.attach.image fun x ↦ idx x.1 x.2), fun x hxA ↦ ?_⟩
    by_cases hxU : x ∈ U i₀
    · exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ _, hxU⟩
    · have hxF : x ∈ F := hfin.mem_toFinset.mpr ⟨hxA, hxU⟩
      refine mem_iUnion₂.mpr ⟨idx x hxF, Finset.mem_insert_of_mem ?_, hidx_mem x hxF⟩
      exact Finset.mem_image.mpr ⟨⟨x, hxF⟩, Finset.mem_attach _ _, rfl⟩

/-- Proposition 4.2 (part 4): $X$ is compact. -/
theorem coherentCounterexample_compactSpace : CompactSpace CoherentCounterexample :=
  ⟨coherentCounterexample_isCompact_subset Set.univ⟩

/-- Proposition 4.2 (part 5): $X$ is locally compact. -/
theorem coherentCounterexample_locallyCompactSpace :
    LocallyCompactSpace CoherentCounterexample := by
  refine ⟨fun x N hN ↦ ?_⟩
  obtain ⟨U, hUN, hUo, hxU⟩ := mem_nhds_iff.mp hN
  exact ⟨U, hUo.mem_nhds hxU, hUN, coherentCounterexample_isCompact_subset U⟩

/-- Proposition 4.2 (part 6): $X$ is coherent. -/
theorem coherentCounterexample_isCoherentSpace : IsCoherentSpace CoherentCounterexample :=
  ⟨fun Q₁ Q₂ hQ₁ hQ₂ ↦ ⟨coherentCounterexample_isCompact_subset (Q₁ ∩ Q₂),
    fun _ _ hsp hx ↦
      ⟨hQ₁.stableUnderGeneralization hsp hx.1, hQ₂.stableUnderGeneralization hsp hx.2⟩⟩⟩

/-- Proposition 4.3 (`prop:not-weh`): $X$ is not weakly Hausdorff. -/
theorem coherentCounterexample_not_weaklyHausdorff :
    ¬ WeaklyHausdorffSpace CoherentCounterexample := by
  intro hWH
  let Q₁ : Set CoherentCounterexample := posSet ∪ {x | ∃ n : ℕ, x = .neg (2 * n + 1)}
  let Q₂ : Set CoherentCounterexample := posSet ∪ {x | ∃ n : ℕ, x = .neg (2 * n)}
  have hQ₁_cs : IsCompactSaturated Q₁ :=
    isCompactSaturated_iff_isCompact.mpr (coherentCounterexample_isCompact_subset Q₁)
  have hQ₂_cs : IsCompactSaturated Q₂ :=
    isCompactSaturated_iff_isCompact.mpr (coherentCounterexample_isCompact_subset Q₂)
  have hinter : Q₁ ∩ Q₂ = posSet := by
    ext x
    cases x with
    | pos n => simp [Q₁, Q₂]
    | neg m =>
      simp only [Q₁, Q₂, mem_inter_iff, mem_union, neg_notMem_posSet, mem_ofPred_eq,
        CoherentCounterexample.neg.injEq, false_or]
      constructor
      · rintro ⟨⟨n, rfl⟩, ⟨k, hk⟩⟩
        omega
      · intro h
        exact h.elim
  have hpos_open : IsOpen posSet := Or.inr (Or.inr ⟨Subset.rfl, by simp⟩)
  obtain ⟨U, V, hUo, hVo, hQ₁U, hQ₂V, hUVW⟩ :=
    hWH.exists_open_superset_inter_subset hQ₁_cs hQ₂_cs hpos_open (hinter ▸ Subset.rfl)
  have hUc : Uᶜ.Finite := by
    have h1 : CoherentCounterexample.neg 1 ∈ U := hQ₁U (Or.inr ⟨0, rfl⟩)
    rcases hUo with rfl | hfin | ⟨hsub, _⟩
    · exact h1.elim
    · exact hfin
    · exact (neg_notMem_posSet 1 (hsub h1)).elim
  have hVc : Vᶜ.Finite := by
    have h0 : CoherentCounterexample.neg 0 ∈ V := hQ₂V (Or.inr ⟨0, rfl⟩)
    rcases hVo with rfl | hfin | ⟨hsub, _⟩
    · exact h0.elim
    · exact hfin
    · exact (neg_notMem_posSet 0 (hsub h0)).elim
  have hUVc : (U ∩ V)ᶜ.Finite := by
    rw [compl_inter]
    exact hUc.union hVc
  have hneg_sub : negSet ⊆ (U ∩ V)ᶜ :=
    compl_posSet ▸ compl_subset_compl.mpr hUVW
  exact negSet_infinite (hUVc.subset hneg_sub)

/-! ### Subbasis and specialized Alexander criterion on $\mathcal{Q}^*_v(X)$ (Lemmas 4.4 and 4.5) -/

/-- The subbasic open set $\mathcal{U}_x = \{K \in \mathcal{Q}^*(X) : x \notin K\}$ of
$\mathcal{Q}^*_v(X)$. -/
def upperOpenComplement (x : CoherentCounterexample) : Set (SmythSpace CoherentCounterexample) :=
  {K | x ∉ K.carrier}

/-- Lemma 4.4 (`lem:subbasis`): the family $\{\mathcal{U}_x : x \in X\} \cup \{\Box X^+\}$ is a
subbase for the upper Vietoris topology on $\mathcal{Q}^*_v(X)$. -/
theorem subbasis_smythSpace_coherentCounterexample :
    (UpperVietorisSpace.instTopologicalSpace
      (𝒢 := nonemptyCompactSaturateds CoherentCounterexample)) =
      TopologicalSpace.generateFrom
        (Set.range upperOpenComplement ∪ {UpperVietorisSpace.upperBox posSet}) := by
  refine le_antisymm ?_ ?_
  · rw [le_generateFrom_iff_subset_isOpen]
    rintro _ (⟨x, rfl⟩ | rfl)
    · have hxo : IsOpen ({x}ᶜ : Set CoherentCounterexample) := Or.inr (Or.inl (by simp))
      have heq : upperOpenComplement x = UpperVietorisSpace.upperBox ({x}ᶜ) := by
        ext K
        simp [upperOpenComplement, UpperVietorisSpace.mem_upperBox_iff, subset_compl_singleton_iff]
      rw [heq]
      exact UpperVietorisSpace.isOpen_upperBox hxo
    · exact UpperVietorisSpace.isOpen_upperBox (Or.inr (Or.inr ⟨Subset.rfl, by simp⟩))
  · change TopologicalSpace.generateFrom _ ≤ TopologicalSpace.generateFrom _
    rw [le_generateFrom_iff_subset_isOpen]
    rintro _ ⟨U, hUo, rfl⟩
    rcases hUo with rfl | hUc | ⟨hUpos, hUfin⟩
    · have heq : (UpperVietorisSpace.upperBox (∅ : Set CoherentCounterexample) :
          Set (SmythSpace CoherentCounterexample)) = ∅ := by
        ext K
        simp only [UpperVietorisSpace.mem_upperBox_iff, subset_empty_iff, mem_empty_iff_false,
          iff_false]
        exact (mem_nonemptyCompactSaturateds_iff.mp K.mem_family).1.ne_empty
      rw [heq]
      exact @isOpen_empty _ (TopologicalSpace.generateFrom _)
    · let F : Finset CoherentCounterexample := hUc.toFinset
      have heq : (UpperVietorisSpace.upperBox U : Set (SmythSpace CoherentCounterexample)) =
          ⋂ x ∈ F, upperOpenComplement x := by
        ext K
        simp only [UpperVietorisSpace.mem_upperBox_iff, mem_iInter, upperOpenComplement,
          mem_ofPred_eq, F, Finite.mem_toFinset, mem_compl_iff]
        constructor
        · intro hKU x hxU hxK
          exact hxU (hKU hxK)
        · intro h x hxK
          by_contra hxU
          exact h x hxU hxK
      rw [heq]
      exact @isOpen_biInter_finset _ _ (TopologicalSpace.generateFrom _) F _ fun x _ ↦
        TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨x, rfl⟩)
    · let F : Finset CoherentCounterexample := hUfin.toFinset
      have heq : (UpperVietorisSpace.upperBox U : Set (SmythSpace CoherentCounterexample)) =
          UpperVietorisSpace.upperBox posSet ∩ ⋂ x ∈ F, upperOpenComplement x := by
        ext K
        simp only [UpperVietorisSpace.mem_upperBox_iff, mem_inter_iff, mem_iInter,
          upperOpenComplement, mem_ofPred_eq, F, Finite.mem_toFinset, Set.mem_sdiff]
        constructor
        · intro hKU
          exact ⟨hKU.trans hUpos, fun x ⟨_, hxU⟩ hxK ↦ hxU (hKU hxK)⟩
        · rintro ⟨hKpos, h⟩ x hxK
          by_contra hxU
          exact h x ⟨hKpos hxK, hxU⟩ hxK
      rw [heq]
      refine @IsOpen.inter _ (TopologicalSpace.generateFrom _) _ _
        (TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr rfl)) ?_
      exact @isOpen_biInter_finset _ _ (TopologicalSpace.generateFrom _) F _ fun x _ ↦
        TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨x, rfl⟩)

/-- Lemma 4.5 (`lem:alexander`): specialized Alexander compactness criterion on
$\mathcal{Q}^*_v(X)$ in terms of conditions `(K0)` and `(K1)`. -/
theorem alexander_criterion_smythSpace_coherentCounterexample
    (𝒦 : Set (SmythSpace CoherentCounterexample)) :
    IsCompact 𝒦 ↔
      (∀ S : Set CoherentCounterexample,
        (∀ F : Finset CoherentCounterexample, (F : Set CoherentCounterexample) ⊆ S →
          ∃ K ∈ 𝒦, (F : Set CoherentCounterexample) ⊆ K.carrier) →
        ∃ K ∈ 𝒦, S ⊆ K.carrier) ∧
      (∀ S : Set CoherentCounterexample,
        (∀ F : Finset CoherentCounterexample, (F : Set CoherentCounterexample) ⊆ S →
          ∃ K ∈ 𝒦, (F : Set CoherentCounterexample) ⊆ K.carrier ∧
            (K.carrier ∩ negSet).Nonempty) →
        ∃ K ∈ 𝒦, S ⊆ K.carrier ∧ (K.carrier ∩ negSet).Nonempty) := by
  constructor
  · intro hcomp
    refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩
    · by_contra hno
      push Not at hno
      have hcov : 𝒦 ⊆ ⋃ x ∈ S, upperOpenComplement x := by
        intro K hK
        obtain ⟨x, hxS, hxK⟩ := not_subset.mp (hno K hK)
        exact mem_iUnion₂.mpr ⟨x, hxS, hxK⟩
      have hUo : ∀ x : CoherentCounterexample, IsOpen (upperOpenComplement x) := by
        intro x
        rw [subbasis_smythSpace_coherentCounterexample]
        exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨x, rfl⟩)
      obtain ⟨F, hFS, hFfin, hFcov⟩ := hcomp.elim_finite_subcover_image (fun x _ ↦ hUo x) hcov
      classical
      have hFS' : (hFfin.toFinset : Set CoherentCounterexample) ⊆ S := by
        simpa using hFS
      obtain ⟨K, hK𝒦, hFK⟩ := hS hFfin.toFinset hFS'
      obtain ⟨x, hxF, hxK⟩ := mem_iUnion₂.mp (hFcov hK𝒦)
      exact hxK (hFK (Finset.mem_coe.mpr (hFfin.mem_toFinset.mpr hxF)))
    · by_contra hno
      push Not at hno
      let U : Option S → Set (SmythSpace CoherentCounterexample)
        | none => UpperVietorisSpace.upperBox posSet
        | some x => upperOpenComplement x.1
      have hUo : ∀ i : Option S, IsOpen (U i) := by
        rintro (_ | ⟨x, _⟩)
        · rw [subbasis_smythSpace_coherentCounterexample]
          exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr rfl)
        · rw [subbasis_smythSpace_coherentCounterexample]
          exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨x, rfl⟩)
      have hcov : 𝒦 ⊆ ⋃ i : Option S, U i := by
        intro K hK
        by_cases hneg : (K.carrier ∩ negSet).Nonempty
        · have hnot_sub : ¬ S ⊆ K.carrier :=
            fun hSK ↦ Set.not_nonempty_iff_eq_empty.mpr (hno K hK hSK) hneg
          obtain ⟨x, hxS, hxK⟩ := not_subset.mp hnot_sub
          exact mem_iUnion.mpr ⟨some ⟨x, hxS⟩, hxK⟩
        · refine mem_iUnion.mpr ⟨none, fun y hyK ↦ ?_⟩
          cases y with
          | pos n => exact pos_mem_posSet n
          | neg n => exact (hneg ⟨.neg n, hyK, neg_mem_negSet n⟩).elim
      obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hUo hcov
      classical
      let F : Finset CoherentCounterexample :=
        t.biUnion fun
          | none => ∅
          | some x => {x.1}
      have hFS : (F : Set CoherentCounterexample) ⊆ S := by
        intro x hx
        simp only [F, Finset.coe_biUnion, mem_iUnion] at hx
        obtain ⟨_ | ⟨y, hyS⟩, _, hy⟩ := hx
        · simp at hy
        · simp only [Finset.coe_singleton, mem_singleton_iff] at hy
          rwa [hy]
      obtain ⟨K, hK𝒦, hFK, hKneg⟩ := hS F hFS
      obtain ⟨i, hit, hKi⟩ := mem_iUnion₂.mp (ht hK𝒦)
      cases i with
      | none =>
        obtain ⟨_, hyK, n, rfl⟩ := hKneg
        exact neg_notMem_posSet n (hKi hyK)
      | some x =>
        have hxF : x.1 ∈ F := by
          simp only [F, Finset.mem_biUnion]
          exact ⟨some x, hit, Finset.mem_singleton_self _⟩
        exact hKi (hFK (Finset.mem_coe.mpr hxF))
  · rintro ⟨hK0, hK1⟩
    refine isCompact_generateFrom subbasis_smythSpace_coherentCounterexample fun ℱ hℱ_sub hcov ↦ ?_
    classical
    let S : Set CoherentCounterexample := {x | upperOpenComplement x ∈ ℱ}
    by_cases hbox : UpperVietorisSpace.upperBox posSet ∈ ℱ
    · by_contra hno
      have hF_prop : ∀ F : Finset CoherentCounterexample,
          (F : Set CoherentCounterexample) ⊆ S →
          ∃ K ∈ 𝒦, (F : Set CoherentCounterexample) ⊆ K.carrier ∧
            (K.carrier ∩ negSet).Nonempty := by
        intro F hFS
        let ℱ' : Set (Set (SmythSpace CoherentCounterexample)) :=
          insert (UpperVietorisSpace.upperBox posSet) (upperOpenComplement '' (F : Set _))
        have hℱ'_sub : ℱ' ⊆ ℱ := by
          rintro _ (rfl | ⟨x, hxF, rfl⟩)
          · exact hbox
          · exact hFS hxF
        have hℱ'_fin : ℱ'.Finite := (F.finite_toSet.image _).insert _
        have hnot_cov : ¬ 𝒦 ⊆ ⋃₀ ℱ' := fun hc ↦ hno ⟨ℱ', hℱ'_sub, hℱ'_fin, hc⟩
        obtain ⟨K, hK𝒦, hK_not⟩ := not_subset.mp hnot_cov
        refine ⟨K, hK𝒦, fun x hxF ↦ ?_, ?_⟩
        · by_contra hxK
          exact hK_not ⟨upperOpenComplement x, Or.inr ⟨x, hxF, rfl⟩, hxK⟩
        · by_contra hneg
          apply hK_not
          refine ⟨UpperVietorisSpace.upperBox posSet, Or.inl rfl, fun y hyK ↦ ?_⟩
          cases y with
          | pos n => exact pos_mem_posSet n
          | neg n => exact (hneg ⟨.neg n, hyK, neg_mem_negSet n⟩).elim
      obtain ⟨K, hK𝒦, hSK, hKneg⟩ := hK1 S hF_prop
      obtain ⟨U, hUℱ, hKU⟩ := hcov hK𝒦
      rcases hℱ_sub hUℱ with ⟨x, rfl⟩ | rfl
      · exact hKU (hSK (show x ∈ S from hUℱ))
      · obtain ⟨_, hyK, n, rfl⟩ := hKneg
        exact neg_notMem_posSet n (hKU hyK)
    · by_contra hno
      have hF_prop : ∀ F : Finset CoherentCounterexample,
          (F : Set CoherentCounterexample) ⊆ S →
          ∃ K ∈ 𝒦, (F : Set CoherentCounterexample) ⊆ K.carrier := by
        intro F hFS
        let ℱ' : Set (Set (SmythSpace CoherentCounterexample)) :=
          upperOpenComplement '' (F : Set _)
        have hℱ'_sub : ℱ' ⊆ ℱ := by
          rintro _ ⟨x, hxF, rfl⟩
          exact hFS hxF
        have hℱ'_fin : ℱ'.Finite := F.finite_toSet.image _
        have hnot_cov : ¬ 𝒦 ⊆ ⋃₀ ℱ' := fun hc ↦ hno ⟨ℱ', hℱ'_sub, hℱ'_fin, hc⟩
        obtain ⟨K, hK𝒦, hK_not⟩ := not_subset.mp hnot_cov
        refine ⟨K, hK𝒦, fun x hxF ↦ ?_⟩
        by_contra hxK
        exact hK_not ⟨upperOpenComplement x, ⟨x, hxF, rfl⟩, hxK⟩
      obtain ⟨K, hK𝒦, hSK⟩ := hK0 S hF_prop
      obtain ⟨U, hUℱ, hKU⟩ := hcov hK𝒦
      rcases hℱ_sub hUℱ with ⟨x, rfl⟩ | rfl
      · exact hKU (hSK (show x ∈ S from hUℱ))
      · exact hbox hUℱ

/-! ### The families $\mathcal{A}, \mathcal{B}, \mathcal{C}$ and failure of coherence
(Propositions 4.6–4.8) -/

/-- The odd negative points $O^- = \{(2n + 1)^- : n \in \mathbb{N}\}$. -/
def oddNegSet : Set CoherentCounterexample :=
  {x | ∃ n : ℕ, x = .neg (2 * n + 1)}

/-- The even negative points $E^- = \{(2n)^- : n \in \mathbb{N}\}$. -/
def evenNegSet : Set CoherentCounterexample :=
  {x | ∃ n : ℕ, x = .neg (2 * n)}

/-- The family $\mathcal{C} \subseteq \mathcal{Q}^*(X)$ of nonempty subsets whose positive indices
are all strictly smaller than all their negative indices. -/
def familyC : Set (SmythSpace CoherentCounterexample) :=
  {K | Disjoint K.carrier posSet ∨ Disjoint K.carrier negSet ∨
    ∀ i j : ℕ, .pos i ∈ K.carrier → .neg j ∈ K.carrier → i < j}

/-- The family $\mathcal{A} = \mathcal{C} \cup \{K \in \mathcal{Q}^*(X) : K \cap O^- = \emptyset\}$.
-/
def familyA : Set (SmythSpace CoherentCounterexample) :=
  familyC ∪ {K | Disjoint K.carrier oddNegSet}

/-- The family $\mathcal{B} = \mathcal{C} \cup \{K \in \mathcal{Q}^*(X) : K \cap E^- = \emptyset\}$.
-/
def familyB : Set (SmythSpace CoherentCounterexample) :=
  familyC ∪ {K | Disjoint K.carrier evenNegSet}

private def mkSmythElem {S : Set CoherentCounterexample} (hne : S.Nonempty) :
    SmythSpace CoherentCounterexample :=
  ⟨S, mem_nonemptyCompactSaturateds_iff.mpr
    ⟨hne, isCompactSaturated_iff_isCompact (X := CoherentCounterexample)
      |>.mpr (coherentCounterexample_isCompact_subset S)⟩⟩

private theorem mkSmythElem_carrier {S : Set CoherentCounterexample} (hne : S.Nonempty) :
    (mkSmythElem hne).carrier = S :=
  rfl

/-- Proposition 4.6 (saturation of $\mathcal{C}$): $\mathcal{C}$ is saturated in
$\mathcal{Q}^*_v(X)$. -/
theorem familyC_isSaturated : StableUnderGeneralization familyC := by
  intro K₁ K₂ hsp hK₂
  have hsub : K₂.carrier ⊆ K₁.carrier :=
    (UpperVietorisSpace.specializes_iff_subset
      (fun _ h ↦ (mem_nonemptyCompactSaturateds_iff.mp h).2.stableUnderGeneralization)).mp hsp
  rcases hK₂ with hpos | hneg | hord
  · exact Or.inl (hpos.mono_left hsub)
  · exact Or.inr (Or.inl (hneg.mono_left hsub))
  · exact Or.inr (Or.inr fun i j hi hj ↦ hord i j (hsub hi) (hsub hj))

/-- Proposition 4.6 (part 1): $\mathcal{A}$ is compact saturated in $\mathcal{Q}^*_v(X)$. -/
theorem familyA_isCompactSaturated : IsCompactSaturated familyA := by
  refine ⟨(alexander_criterion_smythSpace_coherentCounterexample familyA).mpr ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    by_cases hodd : Disjoint S oddNegSet
    · by_cases hemp : S = ∅
      · subst hemp
        refine ⟨mkSmythElem ⟨.pos 0, mem_singleton _⟩, Or.inl ?_, empty_subset _⟩
        exact Or.inr (Or.inl (disjoint_singleton_left.mpr (pos_notMem_negSet 0)))
      · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hemp
        exact ⟨mkSmythElem hne, Or.inr hodd, Subset.rfl⟩
    · rw [not_disjoint_iff] at hodd
      obtain ⟨o, hoS, n₀, rfl⟩ := hodd
      have hSC : ∀ i j : ℕ, .pos i ∈ S → .neg j ∈ S → i < j := by
        intro p e hpS heS
        by_contra hle
        push Not at hle
        classical
        let F : Finset CoherentCounterexample := {.neg (2 * n₀ + 1), .neg e, .pos p}
        have hFS : (F : Set CoherentCounterexample) ⊆ S := by
          intro x hx
          simp only [F, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        obtain ⟨K, hKA, hFK⟩ := hS F hFS
        have hoK : .neg (2 * n₀ + 1) ∈ K.carrier := hFK (by simp [F])
        have heK : .neg e ∈ K.carrier := hFK (by simp [F])
        have hpK : .pos p ∈ K.carrier := hFK (by simp [F])
        rcases hKA with (hpos | hneg | hord) | hodd'
        · exact disjoint_left.mp hpos hpK (pos_mem_posSet p)
        · exact disjoint_left.mp hneg hoK (neg_mem_negSet _)
        · exact Nat.not_lt.mpr hle (hord p e hpK heK)
        · exact disjoint_left.mp hodd' hoK ⟨n₀, rfl⟩
      have hne : S.Nonempty := ⟨.neg (2 * n₀ + 1), hoS⟩
      exact ⟨mkSmythElem hne, Or.inl (Or.inr (Or.inr hSC)), Subset.rfl⟩
  · intro S hS
    by_cases hodd : Disjoint S oddNegSet
    · by_cases hneg : (S ∩ negSet).Nonempty
      · have hne : S.Nonempty := ⟨hneg.choose, hneg.choose_spec.1⟩
        exact ⟨mkSmythElem hne, Or.inr hodd, Subset.rfl, hneg⟩
      · let S' : Set CoherentCounterexample := insert (.neg 0) S
        have hne' : S'.Nonempty := insert_nonempty _ _
        have hodd' : Disjoint S' oddNegSet := by
          rw [disjoint_insert_left]
          refine ⟨?_, hodd⟩
          rintro ⟨n, h⟩
          cases h
        refine ⟨mkSmythElem hne', Or.inr hodd', subset_insert _ _,
          ⟨.neg 0, mem_insert _ _, neg_mem_negSet 0⟩⟩
    · rw [not_disjoint_iff] at hodd
      obtain ⟨o, hoS, n₀, rfl⟩ := hodd
      have hSC : ∀ i j : ℕ, .pos i ∈ S → .neg j ∈ S → i < j := by
        intro p e hpS heS
        by_contra hle
        push Not at hle
        classical
        let F : Finset CoherentCounterexample := {.neg (2 * n₀ + 1), .neg e, .pos p}
        have hFS : (F : Set CoherentCounterexample) ⊆ S := by
          intro x hx
          simp only [F, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        obtain ⟨K, hKA, hFK, _⟩ := hS F hFS
        have hoK : .neg (2 * n₀ + 1) ∈ K.carrier := hFK (by simp [F])
        have heK : .neg e ∈ K.carrier := hFK (by simp [F])
        have hpK : .pos p ∈ K.carrier := hFK (by simp [F])
        rcases hKA with (hpos | hneg | hord) | hodd'
        · exact disjoint_left.mp hpos hpK (pos_mem_posSet p)
        · exact disjoint_left.mp hneg hoK (neg_mem_negSet _)
        · exact Nat.not_lt.mpr hle (hord p e hpK heK)
        · exact disjoint_left.mp hodd' hoK ⟨n₀, rfl⟩
      have hne : S.Nonempty := ⟨.neg (2 * n₀ + 1), hoS⟩
      exact ⟨mkSmythElem hne, Or.inl (Or.inr (Or.inr hSC)), Subset.rfl,
        ⟨.neg (2 * n₀ + 1), hoS, neg_mem_negSet _⟩⟩
  · intro K₁ K₂ hsp hK₂
    have hsub : K₂.carrier ⊆ K₁.carrier :=
      (UpperVietorisSpace.specializes_iff_subset
        (fun _ h ↦ (mem_nonemptyCompactSaturateds_iff.mp h).2.stableUnderGeneralization)).mp hsp
    rcases hK₂ with hC | hodd
    · exact Or.inl (familyC_isSaturated hsp hC)
    · exact Or.inr (hodd.mono_left hsub)

/-- Proposition 4.6 (part 2): $\mathcal{B}$ is compact saturated in $\mathcal{Q}^*_v(X)$. -/
theorem familyB_isCompactSaturated : IsCompactSaturated familyB := by
  refine ⟨(alexander_criterion_smythSpace_coherentCounterexample familyB).mpr ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    by_cases heven : Disjoint S evenNegSet
    · by_cases hemp : S = ∅
      · subst hemp
        refine ⟨mkSmythElem ⟨.pos 0, mem_singleton _⟩, Or.inl ?_, empty_subset _⟩
        exact Or.inr (Or.inl (disjoint_singleton_left.mpr (pos_notMem_negSet 0)))
      · have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hemp
        exact ⟨mkSmythElem hne, Or.inr heven, Subset.rfl⟩
    · rw [not_disjoint_iff] at heven
      obtain ⟨e₀, he₀S, n₀, rfl⟩ := heven
      have hSC : ∀ i j : ℕ, .pos i ∈ S → .neg j ∈ S → i < j := by
        intro p e hpS heS
        by_contra hle
        push Not at hle
        classical
        let F : Finset CoherentCounterexample := {.neg (2 * n₀), .neg e, .pos p}
        have hFS : (F : Set CoherentCounterexample) ⊆ S := by
          intro x hx
          simp only [F, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        obtain ⟨K, hKB, hFK⟩ := hS F hFS
        have he₀K : .neg (2 * n₀) ∈ K.carrier := hFK (by simp [F])
        have heK : .neg e ∈ K.carrier := hFK (by simp [F])
        have hpK : .pos p ∈ K.carrier := hFK (by simp [F])
        rcases hKB with (hpos | hneg | hord) | heven'
        · exact disjoint_left.mp hpos hpK (pos_mem_posSet p)
        · exact disjoint_left.mp hneg he₀K (neg_mem_negSet _)
        · exact Nat.not_lt.mpr hle (hord p e hpK heK)
        · exact disjoint_left.mp heven' he₀K ⟨n₀, rfl⟩
      have hne : S.Nonempty := ⟨.neg (2 * n₀), he₀S⟩
      exact ⟨mkSmythElem hne, Or.inl (Or.inr (Or.inr hSC)), Subset.rfl⟩
  · intro S hS
    by_cases heven : Disjoint S evenNegSet
    · by_cases hneg : (S ∩ negSet).Nonempty
      · have hne : S.Nonempty := ⟨hneg.choose, hneg.choose_spec.1⟩
        exact ⟨mkSmythElem hne, Or.inr heven, Subset.rfl, hneg⟩
      · let S' : Set CoherentCounterexample := insert (.neg 1) S
        have hne' : S'.Nonempty := insert_nonempty _ _
        have heven' : Disjoint S' evenNegSet := by
          rw [disjoint_insert_left]
          refine ⟨?_, heven⟩
          rintro ⟨n, h⟩
          injection h with h'
          omega
        refine ⟨mkSmythElem hne', Or.inr heven', subset_insert _ _,
          ⟨.neg 1, mem_insert _ _, neg_mem_negSet 1⟩⟩
    · rw [not_disjoint_iff] at heven
      obtain ⟨e₀, he₀S, n₀, rfl⟩ := heven
      have hSC : ∀ i j : ℕ, .pos i ∈ S → .neg j ∈ S → i < j := by
        intro p e hpS heS
        by_contra hle
        push Not at hle
        classical
        let F : Finset CoherentCounterexample := {.neg (2 * n₀), .neg e, .pos p}
        have hFS : (F : Set CoherentCounterexample) ⊆ S := by
          intro x hx
          simp only [F, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        obtain ⟨K, hKB, hFK, _⟩ := hS F hFS
        have he₀K : .neg (2 * n₀) ∈ K.carrier := hFK (by simp [F])
        have heK : .neg e ∈ K.carrier := hFK (by simp [F])
        have hpK : .pos p ∈ K.carrier := hFK (by simp [F])
        rcases hKB with (hpos | hneg | hord) | heven'
        · exact disjoint_left.mp hpos hpK (pos_mem_posSet p)
        · exact disjoint_left.mp hneg he₀K (neg_mem_negSet _)
        · exact Nat.not_lt.mpr hle (hord p e hpK heK)
        · exact disjoint_left.mp heven' he₀K ⟨n₀, rfl⟩
      have hne : S.Nonempty := ⟨.neg (2 * n₀), he₀S⟩
      exact ⟨mkSmythElem hne, Or.inl (Or.inr (Or.inr hSC)), Subset.rfl,
        ⟨.neg (2 * n₀), he₀S, neg_mem_negSet _⟩⟩
  · intro K₁ K₂ hsp hK₂
    have hsub : K₂.carrier ⊆ K₁.carrier :=
      (UpperVietorisSpace.specializes_iff_subset
        (fun _ h ↦ (mem_nonemptyCompactSaturateds_iff.mp h).2.stableUnderGeneralization)).mp hsp
    rcases hK₂ with hC | heven
    · exact Or.inl (familyC_isSaturated hsp hC)
    · exact Or.inr (heven.mono_left hsub)

/-- Proposition 4.7 (part 1): $\mathcal{A} \cap \mathcal{B} = \mathcal{C}$. -/
theorem familyA_inter_familyB : familyA ∩ familyB = familyC := by
  ext K
  simp only [familyA, familyB, mem_inter_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hC | hodd, hC' | heven⟩
    · exact hC
    · exact hC
    · exact hC'
    · refine Or.inr (Or.inl ?_)
      rw [disjoint_left]
      rintro x hxK ⟨m, rfl⟩
      rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
      · exact disjoint_left.mp heven hxK ⟨n, rfl⟩
      · exact disjoint_left.mp hodd hxK ⟨n, rfl⟩
  · intro hC
    exact ⟨Or.inl hC, Or.inl hC⟩

/-- Proposition 4.7 (part 2): $\mathcal{C}$ is not compact in $\mathcal{Q}^*_v(X)$. -/
theorem familyC_not_isCompact : ¬ IsCompact familyC := by
  intro hcomp
  let U : Option ℕ → Set (SmythSpace CoherentCounterexample)
    | none => UpperVietorisSpace.upperBox posSet
    | some n => upperOpenComplement (.pos n)
  have hUo : ∀ i : Option ℕ, IsOpen (U i) := by
    rintro (_ | n)
    · exact UpperVietorisSpace.isOpen_upperBox (Or.inr (Or.inr ⟨Subset.rfl, by simp⟩))
    · have hxo : IsOpen ({CoherentCounterexample.pos n}ᶜ : Set CoherentCounterexample) :=
        Or.inr (Or.inl (by simp))
      have heq : upperOpenComplement (.pos n) =
          UpperVietorisSpace.upperBox ({CoherentCounterexample.pos n}ᶜ) := by
        ext K
        simp [upperOpenComplement, UpperVietorisSpace.mem_upperBox_iff, subset_compl_singleton_iff]
      dsimp only [U]
      rw [heq]
      exact UpperVietorisSpace.isOpen_upperBox hxo
  have hcov : familyC ⊆ ⋃ i : Option ℕ, U i := by
    intro K hKC
    by_cases hneg : Disjoint K.carrier negSet
    · refine mem_iUnion.mpr ⟨none, fun y hyK ↦ ?_⟩
      cases y with
      | pos n => exact pos_mem_posSet n
      | neg n => exact (disjoint_left.mp hneg hyK (neg_mem_negSet n)).elim
    · rw [not_disjoint_iff] at hneg
      obtain ⟨_, hyK, m₀, rfl⟩ := hneg
      let P : ℕ → Prop := fun m ↦ .neg m ∈ K.carrier
      have hex : ∃ m : ℕ, P m := ⟨m₀, hyK⟩
      classical
      let m : ℕ := Nat.find hex
      have hm_mem : .neg m ∈ K.carrier := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨some m, fun hm_pos ↦ ?_⟩
      rcases hKC with hpos | hneg' | hord
      · exact disjoint_left.mp hpos hm_pos (pos_mem_posSet m)
      · exact disjoint_left.mp hneg' hm_mem (neg_mem_negSet m)
      · exact Nat.lt_irrefl m (hord m m hm_pos hm_mem)
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover U hUo hcov
  let N : ℕ := t.biUnion (fun
    | none => ∅
    | some n => {n}) |>.sup id
  let KN_set : Set CoherentCounterexample :=
    insert (.neg (N + 1)) (Set.image CoherentCounterexample.pos (Set.Iic N))
  let KN : SmythSpace CoherentCounterexample :=
    mkSmythElem (S := KN_set) (insert_nonempty _ _)
  have hKN_C : KN ∈ familyC := by
    refine Or.inr (Or.inr fun i j hi hj ↦ ?_)
    simp only [KN, mkSmythElem_carrier, KN_set, mem_insert_iff, mem_image, mem_Iic,
      reduceCtorEq, false_or, CoherentCounterexample.pos.injEq, exists_eq_right,
      CoherentCounterexample.neg.injEq, and_false, exists_false, or_false] at hi hj
    omega
  obtain ⟨i, hit, hKUi⟩ := mem_iUnion₂.mp (ht hKN_C)
  cases i with
  | none =>
    have hmem : .neg (N + 1) ∈ KN.carrier := mem_insert _ _
    exact neg_notMem_posSet (N + 1) (hKUi hmem)
  | some n =>
    have hn_le : n ≤ N := by
      apply Finset.le_sup (f := id)
      simp only [Finset.mem_biUnion]
      exact ⟨some n, hit, Finset.mem_singleton_self n⟩
    apply hKUi
    exact Or.inr ⟨n, hn_le, rfl⟩

/-- Theorem 4.8 (concrete statement): $\mathcal{Q}^*_v(X)$ is not coherent. -/
theorem not_isCoherentSpace_smythSpace_coherentCounterexample :
    ¬ IsCoherentSpace (SmythSpace CoherentCounterexample) := by
  intro hCoh
  have hC_cs : IsCompactSaturated familyC := by
    rw [← familyA_inter_familyB]
    exact familyA_isCompactSaturated.inter familyB_isCompactSaturated
  exact familyC_not_isCompact hC_cs.isCompact

/-- Theorem 4.8 (full Smyth powerspace variant): $\mathcal{Q}_v(X)$ is not coherent. -/
theorem not_isCoherentSpace_smythFull_coherentCounterexample :
    ¬ IsCoherentSpace (SmythFull CoherentCounterexample) := by
  rw [← smythSpace_coherent_iff_smythFull]
  exact not_isCoherentSpace_smythSpace_coherentCounterexample

/-- Theorem 4.8 (`thm:counterexample`): there exists a coherent topological space $X$ such that
$\mathcal{Q}^*_v(X)$ is not coherent. -/
theorem exists_coherent_not_coherent_smythSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      IsCoherentSpace X ∧ ¬ IsCoherentSpace (SmythSpace X) :=
  ⟨CoherentCounterexample, inferInstance,
    coherentCounterexample_isCoherentSpace,
    not_isCoherentSpace_smythSpace_coherentCounterexample⟩

end Papers.arxiv_2607_05828
