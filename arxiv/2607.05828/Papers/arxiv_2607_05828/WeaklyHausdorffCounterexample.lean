module

public import Papers.arxiv_2607_05828.SmythCoherence

/-!
# Weakly Hausdorff Space Whose Smyth Powerspace Fails Weak Hausdorffness

Formalization of Example 3.8 of Rongqi Xiao and
Xiaodong Jia, "Coherence of Smyth powerspaces" (`arXiv:2607.05828`, 2026-07-07).

## Main declarations

- `Papers.arxiv_2607_05828.PosetE`: the countable poset
  $E = \{a, b\} \cup \{c_n : n \in \mathbb{N}\}$ with $a < c_n$ and $b < c_n$.
- `Papers.arxiv_2607_05828.CounterexampleWH`: the disjoint topological sum $X = E \sqcup [0, 2]$
  where $E$ carries the Alexandroff topology of upper sets.
- `Papers.arxiv_2607_05828.counterexampleWH_weaklyHausdorff`: $X = E \sqcup [0, 2]$ is weakly
  Hausdorff.
- `Papers.arxiv_2607_05828.not_smythFull_counterexampleWH_weaklyHausdorff`: $\mathcal{Q}_v(X)$ is
  not weakly Hausdorff.
- `Papers.arxiv_2607_05828.not_smythSpace_counterexampleWH_weaklyHausdorff`: $\mathcal{Q}^*_v(X)$
  is not weakly Hausdorff.

## Source correspondence

- `main.tex` (`arXiv:2607.05828`, Section 3, lines 269–338):
  Example 3.8.

## Formalization Notes

None.
-/

public section

open Set Filter Topology TopologicalSpace

namespace Papers.arxiv_2607_05828

/-! ### Weakly Hausdorff counterexample whose Smyth powerspace is not weakly Hausdorff -/

section CounterexampleWH

/-- The countable poset $E = \{a, b\} \cup \{c_n : n \in \mathbb{N}\}$ with $a < c_n$ and
$b < c_n$ for all $n \in \mathbb{N}$. -/
inductive PosetE : Type
  | a : PosetE
  | b : PosetE
  | c : ℕ → PosetE
  deriving DecidableEq

/-- The partial order on `PosetE`. -/
def posetELe : PosetE → PosetE → Prop
  | .a, .a => True
  | .a, .c _ => True
  | .b, .b => True
  | .b, .c _ => True
  | .c m, .c n => m = n
  | _, _ => False

instance : PartialOrder PosetE where
  le := posetELe
  le_refl x := by cases x <;> simp [posetELe]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [posetELe]
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all [posetELe]

/-- The disjoint topological sum $X = E \sqcup [0, 2]$ where $E$ carries the Alexandroff
topology of upper sets. -/
abbrev CounterexampleWH : Type :=
  WithUpperSet PosetE ⊕ Set.Icc (0 : ℝ) 2

/-- The space $X = E \sqcup [0, 2]$ is weakly Hausdorff. -/
theorem counterexampleWH_weaklyHausdorff : WeaklyHausdorffSpace CounterexampleWH := by
  have hE : WeaklyHausdorffSpace (WithUpperSet PosetE) := WeaklyHausdorffSpace.of_alexandrovDiscrete
  have hI : WeaklyHausdorffSpace (Set.Icc (0 : ℝ) 2) := WeaklyHausdorffSpace.of_t2Space
  exact @WeaklyHausdorffSpace.sum (WithUpperSet PosetE) (Set.Icc (0 : ℝ) 2) _ _ hE hI

/-- The full Smyth powerspace $\mathcal{Q}_v(X)$ of $X = E \sqcup [0, 2]$ is not weakly
Hausdorff. -/
theorem not_smythFull_counterexampleWH_weaklyHausdorff :
    ¬ WeaklyHausdorffSpace (SmythFull CounterexampleWH) := by
  intro hWH
  let A : Set (WithUpperSet PosetE) := Ici (WithUpperSet.toUpperSet PosetE.a)
  let B : Set (WithUpperSet PosetE) := Ici (WithUpperSet.toUpperSet PosetE.b)
  let K : Set (Set.Icc (0 : ℝ) 2) := {t | (t : ℝ) ≤ 1}
  let L : Set (Set.Icc (0 : ℝ) 2) := {t | 1 ≤ (t : ℝ)}
  have hA_cs : IsCompactSaturated A := by
    have hA_eq : nhdsKer ({WithUpperSet.toUpperSet PosetE.a} : Set (WithUpperSet PosetE)) = A :=
      Topology.IsUpperSet.nhdsKer_singleton _
    rw [← hA_eq]
    exact isCompactSaturated_nhdsKer_singleton _
  have hB_cs : IsCompactSaturated B := by
    have hB_eq : nhdsKer ({WithUpperSet.toUpperSet PosetE.b} : Set (WithUpperSet PosetE)) = B :=
      Topology.IsUpperSet.nhdsKer_singleton _
    rw [← hB_eq]
    exact isCompactSaturated_nhdsKer_singleton _
  have hK_cs : IsCompactSaturated K := by
    rw [isCompactSaturated_iff_isCompact]
    have hKc : IsClosed K := isClosed_le continuous_subtype_val continuous_const
    exact hKc.isCompact
  have hL_cs : IsCompactSaturated L := by
    rw [isCompactSaturated_iff_isCompact]
    have hLc : IsClosed L := isClosed_le continuous_const continuous_subtype_val
    exact hLc.isCompact
  have sum_cs : ∀ {S₁ : Set (WithUpperSet PosetE)} {S₂ : Set (Set.Icc (0 : ℝ) 2)},
      IsCompactSaturated S₁ → IsCompactSaturated S₂ →
      IsCompactSaturated (Sum.inl '' S₁ ∪ Sum.inr '' S₂) := by
    intro S₁ S₂ h₁ h₂
    refine ⟨(h₁.isCompact.image continuous_inl).union (h₂.isCompact.image continuous_inr), ?_⟩
    rintro (x₁ | y₁) (x₂ | y₂) hsp hy₂
    · have hy₂' : x₁ ∈ S₁ := by simpa using hy₂
      have hsp' : x₂ ⤳ x₁ :=
        IsClosedEmbedding.inl.isInducing.specializes_iff.mp hsp
      exact Or.inl ⟨x₂, h₁.stableUnderGeneralization hsp' hy₂', rfl⟩
    · have hU : IsOpen (Sum.inl '' (Set.univ : Set (WithUpperSet PosetE)) :
          Set CounterexampleWH) := by
        rw [isOpen_sum_iff]
        refine ⟨?_, ?_⟩
        · have : Sum.inl ⁻¹' (Sum.inl '' (Set.univ : Set (WithUpperSet PosetE)) :
              Set CounterexampleWH) = Set.univ := by ext; simp
          rw [this]; exact isOpen_univ
        · have : Sum.inr ⁻¹' (Sum.inl '' (Set.univ : Set (WithUpperSet PosetE)) :
              Set CounterexampleWH) = ∅ := by ext; simp
          rw [this]; exact isOpen_empty
      have hmem := hsp.mem_open hU ⟨x₁, mem_univ _, rfl⟩
      simp at hmem
    · have hU : IsOpen (Sum.inr '' (Set.univ : Set (Set.Icc (0 : ℝ) 2)) :
          Set CounterexampleWH) := by
        rw [isOpen_sum_iff]
        refine ⟨?_, ?_⟩
        · have : Sum.inl ⁻¹' (Sum.inr '' (Set.univ : Set (Set.Icc (0 : ℝ) 2)) :
              Set CounterexampleWH) = ∅ := by ext; simp
          rw [this]; exact isOpen_empty
        · have : Sum.inr ⁻¹' (Sum.inr '' (Set.univ : Set (Set.Icc (0 : ℝ) 2)) :
              Set CounterexampleWH) = Set.univ := by ext; simp
          rw [this]; exact isOpen_univ
      have hmem := hsp.mem_open hU ⟨y₁, mem_univ _, rfl⟩
      simp at hmem
    · have hy₂' : y₁ ∈ S₂ := by simpa using hy₂
      have hsp' : y₂ ⤳ y₁ :=
        IsClosedEmbedding.inr.isInducing.specializes_iff.mp hsp
      exact Or.inr ⟨y₂, h₂.stableUnderGeneralization hsp' hy₂', rfl⟩
  let P : SmythFull CounterexampleWH := ⟨Sum.inl '' A ∪ Sum.inr '' K, sum_cs hA_cs hK_cs⟩
  let Q : SmythFull CounterexampleWH := ⟨Sum.inl '' B ∪ Sum.inr '' L, sum_cs hB_cs hL_cs⟩
  let Fm : ℕ → Set (WithUpperSet PosetE) :=
    fun m ↦ {e | ∃ n ≤ m, e = WithUpperSet.toUpperSet (PosetE.c n)}
  let Jm : ℕ → Set (Set.Icc (0 : ℝ) 2) :=
    fun m ↦ {t | 1 - 1 / ((m : ℝ) + 1) < (t : ℝ) ∧ (t : ℝ) < 1 + 1 / ((m : ℝ) + 1)}
  let Wm : ℕ → Set CounterexampleWH := fun m ↦ Sum.inl '' Fm m ∪ Sum.inr '' Jm m
  have hWm_open : ∀ m, IsOpen (Wm m) := by
    intro m
    rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · have heq : Sum.inl ⁻¹' Wm m = Fm m := by ext e; simp [Wm]
      rw [heq, Topology.IsUpperSet.isOpen_iff_isUpperSet]
      rintro e₁ e₂ hle ⟨n, hnm, rfl⟩
      cases e₂ using WithUpperSet.rec with
      | toUpperSet x =>
        rw [WithUpperSet.toUpperSet_le_iff] at hle
        cases x <;> cases hle
        exact ⟨n, hnm, rfl⟩
    · have heq : Sum.inr ⁻¹' Wm m = Jm m := by ext t; simp [Wm]
      rw [heq]
      exact (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
  let 𝒲 : Set (SmythFull CounterexampleWH) := ⋃ m : ℕ, UpperVietorisSpace.upperBox (Wm m)
  have h𝒲o : IsOpen 𝒲 := isOpen_iUnion fun m ↦ UpperVietorisSpace.isOpen_upperBox (hWm_open m)
  have hPQ_sub : nhdsKer ({P} : Set (SmythFull CounterexampleWH)) ∩ nhdsKer {Q} ⊆ 𝒲 := by
    intro M ⟨hMP, hMQ⟩
    have hMP' : M.carrier ⊆ P.carrier := by
      obtain ⟨z, hz, hsp⟩ := mem_nhdsKer_iff_specializes.mp hMP
      rw [mem_singleton_iff] at hz
      subst hz
      exact (UpperVietorisSpace.specializes_iff_subset
        (fun _ h ↦ (Set.mem_ofPred_eq.mp h).stableUnderGeneralization)).mp hsp
    have hMQ' : M.carrier ⊆ Q.carrier := by
      obtain ⟨z, hz, hsp⟩ := mem_nhdsKer_iff_specializes.mp hMQ
      rw [mem_singleton_iff] at hz
      subst hz
      exact (UpperVietorisSpace.specializes_iff_subset
        (fun _ h ↦ (Set.mem_ofPred_eq.mp h).stableUnderGeneralization)).mp hsp
    have hM_sub : M.carrier ⊆ Sum.inl '' {e : WithUpperSet PosetE | ∃ n : ℕ,
        e = WithUpperSet.toUpperSet (PosetE.c n)} ∪
        Sum.inr '' {t : Set.Icc (0 : ℝ) 2 | (t : ℝ) = 1} := by
      rintro (e | t) hxM
      · have heA := hMP' hxM
        have heB := hMQ' hxM
        simp only [P, Q, mem_union, mem_image, reduceCtorEq, and_false, exists_false, or_false,
          Sum.inl.injEq, exists_eq_right] at heA heB ⊢
        cases e using WithUpperSet.rec with
        | toUpperSet x =>
          change WithUpperSet.toUpperSet PosetE.a ≤ WithUpperSet.toUpperSet x at heA
          change WithUpperSet.toUpperSet PosetE.b ≤ WithUpperSet.toUpperSet x at heB
          rw [WithUpperSet.toUpperSet_le_iff] at heA heB
          cases x with
          | a => cases heB
          | b => cases heA
          | c n => exact ⟨n, rfl⟩
      · have htK := hMP' hxM
        have htL := hMQ' hxM
        simp only [P, Q, mem_union, mem_image, reduceCtorEq, and_false, exists_false, false_or,
          Sum.inr.injEq, exists_eq_right] at htK htL ⊢
        exact le_antisymm htK htL
    let ME : Set (WithUpperSet PosetE) := Sum.inl ⁻¹' M.carrier
    have hME_comp : IsCompact ME :=
      Topology.IsClosedEmbedding.inl.isCompact_preimage
        (Set.mem_ofPred_eq.mp M.mem_family).isCompact
    have hME_cov : ME ⊆ ⋃ n : ℕ, {WithUpperSet.toUpperSet (PosetE.c n)} := by
      intro e he
      rcases hM_sub he with ⟨e', ⟨n, rfl⟩, heq⟩ | ⟨t, _, heq⟩
      · cases Sum.inl.inj heq
        exact mem_iUnion.mpr ⟨n, mem_singleton _⟩
      · cases heq
    have hME_open : ∀ n : ℕ, IsOpen ({WithUpperSet.toUpperSet (PosetE.c n)} :
        Set (WithUpperSet PosetE)) := by
      intro n
      rw [Topology.IsUpperSet.isOpen_iff_isUpperSet]
      rintro _ e₂ hle rfl
      cases e₂ using WithUpperSet.rec with
      | toUpperSet x =>
        rw [WithUpperSet.toUpperSet_le_iff] at hle
        cases x <;> cases hle
        rfl
    obtain ⟨s, hs⟩ := hME_comp.elim_finite_subcover _ hME_open hME_cov
    let m : ℕ := s.sup id
    refine mem_iUnion.mpr ⟨m, ?_⟩
    rintro (e | t) hxM
    · obtain ⟨n, hns, hne⟩ := mem_iUnion₂.mp (hs hxM)
      rw [mem_singleton_iff] at hne
      exact Or.inl ⟨e, ⟨n, Finset.le_sup (f := id) hns, hne⟩, rfl⟩
    · rcases hM_sub hxM with ⟨_, _, heq⟩ | ⟨t', ht1, heq⟩
      · cases heq
      · cases Sum.inr.inj heq
        have ht1' : (t : ℝ) = 1 := ht1
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        refine Or.inr ⟨t, ⟨?_, ?_⟩, rfl⟩ <;> linarith
  obtain ⟨𝒰, 𝒱, h𝒰o, h𝒱o, hP𝒰, hQ𝒱, h𝒰𝒱⟩ :=
    hWH.exists_open_superset_inter_subset
      (isCompactSaturated_nhdsKer_singleton P) (isCompactSaturated_nhdsKer_singleton Q) h𝒲o hPQ_sub
  obtain ⟨O₁, hO₁o, hPO₁, hO₁𝒰⟩ :=
    UpperVietorisSpace.mem_nhds_iff_exists_upperBox.mp (h𝒰o.mem_nhds (hP𝒰 (subset_nhdsKer rfl)))
  obtain ⟨O₂, hO₂o, hQO₂, hO₂𝒱⟩ :=
    UpperVietorisSpace.mem_nhds_iff_exists_upperBox.mp (h𝒱o.mem_nhds (hQ𝒱 (subset_nhdsKer rfl)))
  let t₁ : Set.Icc (0 : ℝ) 2 := ⟨1, by norm_num⟩
  have ht₁_mem : Sum.inr t₁ ∈ O₁ ∩ O₂ :=
    ⟨hPO₁ (Or.inr ⟨t₁, show (1 : ℝ) ≤ 1 by norm_num, rfl⟩),
     hQO₂ (Or.inr ⟨t₁, show (1 : ℝ) ≤ 1 by norm_num, rfl⟩)⟩
  have h_nhds : (Sum.inr ⁻¹' (O₁ ∩ O₂) : Set (Set.Icc (0 : ℝ) 2)) ∈ 𝓝 t₁ :=
    ((hO₁o.inter hO₂o).preimage continuous_inr).mem_nhds ht₁_mem
  rw [Metric.mem_nhds_iff] at h_nhds
  obtain ⟨δ, hδpos, hball⟩ := h_nhds
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hεpos : 0 < ε := lt_min (half_pos hδpos) (by norm_num)
  let t : Set.Icc (0 : ℝ) 2 :=
    ⟨1 + ε, ⟨by linarith, by have : ε ≤ 1 / 2 := min_le_right _ _; linarith⟩⟩
  have ht_dist : dist t t₁ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [t, t₁, add_sub_cancel_left, abs_of_pos hεpos]
    have : ε ≤ δ / 2 := min_le_left _ _
    linarith
  have ht_O : Sum.inr t ∈ O₁ ∩ O₂ := hball ht_dist
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hε_ge : 1 / ((m : ℝ) + 1) ≤ ε := by
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hmpos]
    have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hεpos).mp hm
    linarith
  have ht_not_Jm : t ∉ Jm m := by
    intro ⟨_, hlt⟩
    simp only [t] at hlt
    linarith
  have hFm_cs : IsCompactSaturated (Fm m) := by
    refine ⟨?_, ?_⟩
    · have hfin : (Fm m).Finite :=
        ((Set.finite_Iic m).image (fun n ↦ WithUpperSet.toUpperSet (PosetE.c n))).subset
          (by rintro _ ⟨n, hnm, rfl⟩; exact ⟨n, hnm, rfl⟩)
      exact hfin.isCompact
    · rintro e₁ e₂ hsp ⟨n, hnm, rfl⟩
      rw [Topology.IsUpperSet.specializes_iff_le] at hsp
      cases e₂ using WithUpperSet.rec with
      | toUpperSet x =>
        rw [WithUpperSet.toUpperSet_le_iff] at hsp
        cases x <;> cases hsp
        exact ⟨n, hnm, rfl⟩
  have hpair_cs : IsCompactSaturated ({t₁, t} : Set (Set.Icc (0 : ℝ) 2)) :=
    isCompactSaturated_iff_isCompact.mpr (isCompact_singleton.union isCompact_singleton)
  let M : SmythFull CounterexampleWH :=
    ⟨Sum.inl '' Fm m ∪ Sum.inr '' {t₁, t}, sum_cs hFm_cs hpair_cs⟩
  have hM_O₁ : M ∈ UpperVietorisSpace.upperBox O₁ := by
    rintro (e | s) hxM
    · rcases hxM with ⟨_, ⟨n, _, rfl⟩, heq⟩ | ⟨_, _, heq⟩
      · cases Sum.inl.inj heq
        apply hPO₁
        refine Or.inl ⟨WithUpperSet.toUpperSet (PosetE.c n), ?_, rfl⟩
        change WithUpperSet.toUpperSet PosetE.a ≤ WithUpperSet.toUpperSet (PosetE.c n)
        rw [WithUpperSet.toUpperSet_le_iff]
        trivial
      · cases heq
    · rcases hxM with ⟨_, _, heq⟩ | ⟨s', hs', heq⟩
      · cases heq
      · cases Sum.inr.inj heq
        rcases hs' with rfl | rfl
        · exact ht₁_mem.1
        · exact ht_O.1
  have hM_O₂ : M ∈ UpperVietorisSpace.upperBox O₂ := by
    rintro (e | s) hxM
    · rcases hxM with ⟨_, ⟨n, _, rfl⟩, heq⟩ | ⟨_, _, heq⟩
      · cases Sum.inl.inj heq
        apply hQO₂
        refine Or.inl ⟨WithUpperSet.toUpperSet (PosetE.c n), ?_, rfl⟩
        change WithUpperSet.toUpperSet PosetE.b ≤ WithUpperSet.toUpperSet (PosetE.c n)
        rw [WithUpperSet.toUpperSet_le_iff]
        trivial
      · cases heq
    · rcases hxM with ⟨_, _, heq⟩ | ⟨s', hs', heq⟩
      · cases heq
      · cases Sum.inr.inj heq
        rcases hs' with rfl | rfl
        · exact ht₁_mem.2
        · exact ht_O.2
  have hM_𝒲 : M ∈ 𝒲 := h𝒰𝒱 ⟨hO₁𝒰 hM_O₁, hO₂𝒱 hM_O₂⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp hM_𝒲
  have hcm_mem : Sum.inl (WithUpperSet.toUpperSet (PosetE.c m)) ∈ Wm k :=
    hk (Or.inl ⟨_, ⟨m, le_rfl, rfl⟩, rfl⟩)
  simp only [Wm, Fm, mem_union, mem_image, reduceCtorEq, and_false, exists_false, or_false,
    Sum.inl.injEq, exists_eq_right, Set.mem_ofPred_eq, WithUpperSet.toUpperSet_inj,
    PosetE.c.injEq, exists_eq_right'] at hcm_mem
  have ht_mem : Sum.inr t ∈ Wm k :=
    hk (Or.inr ⟨t, Or.inr rfl, rfl⟩)
  simp only [Wm, mem_union, mem_image, reduceCtorEq, and_false, exists_false, false_or,
    Sum.inr.injEq, exists_eq_right] at ht_mem
  apply ht_not_Jm
  have hk_le : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
    gcongr
  exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩

/-- The nonempty Smyth powerspace $\mathcal{Q}^*_v(X)$ of $X = E \sqcup [0, 2]$ is not weakly
Hausdorff. -/
theorem not_smythSpace_counterexampleWH_weaklyHausdorff :
    ¬ WeaklyHausdorffSpace (SmythSpace CounterexampleWH) := by
  rw [smythSpace_weaklyHausdorff_iff_smythFull]
  exact not_smythFull_counterexampleWH_weaklyHausdorff

end CounterexampleWH

end Papers.arxiv_2607_05828
