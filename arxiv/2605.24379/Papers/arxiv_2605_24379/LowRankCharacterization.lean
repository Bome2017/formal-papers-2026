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

public import Papers.arxiv_2605_24379.CLIHierarchy

import PaperLib.Topology.Algebra.Group.OpenMapping

/-!
# Low-Rank Characterizations of the $\alpha$-CLI Hierarchy ($0$, $\mathrm{L}$-$0$, and $1$)

This module proves in Lean with standard axioms the structural characterizations at levels $0$,
$\mathrm{L}$-$0$, and $1$ of the Ding–Wang hierarchy on non-archimedean Polish groups:
- $G$ is $0$-CLI if and only if $G$ is trivial (`Subsingleton G`);
- $G$ is $\mathrm{L}$-$0$-CLI if and only if $G$ is countable discrete;
- $G$ is $1$-CLI if and only if $G$ is TSI (`IsTSIGroup G`), and in particular every abelian
  non-archimedean Polish group is $1$-CLI.

## Main declarations

- `Papers.arxiv_2605_24379.isTSIGroup_of_discreteTopology`: every discrete topological group is
  TSI.
- `Papers.arxiv_2605_24379.isAlphaCLI_zero_iff_subsingleton`: $0$-CLI $\iff$ trivial group.
- `Papers.arxiv_2605_24379.isLAlphaCLI_zero_iff_discreteTopology`,
  `Papers.arxiv_2605_24379.isLAlphaCLI_zero_iff_countable_and_discreteTopology`:
  $\mathrm{L}$-$0$-CLI $\iff$ countable discrete group.
- `Papers.arxiv_2605_24379.isAlphaCLI_one_iff_isTSIGroup`: $1$-CLI $\iff$ TSI.
- `Papers.arxiv_2605_24379.isAlphaCLI_one_of_commGroup`: every abelian non-archimedean Polish
  group is $1$-CLI.

## Source correspondence

- `manuV1.tex`, Section 2 (lines 403–409): Theorem 2.6 (1)–(3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_24379

open Cardinal Filter Function Order Ordinal Set Topology

section LowRankCharacterizations

universe u

/-- Every discrete topological group admits a compatible complete two-sided invariant metric. -/
theorem isTSIGroup_of_discreteTopology (D : Type u) [Group D] [TopologicalSpace D]
    [DiscreteTopology D] : IsTSIGroup D := by
  let d : D → D → ℝ := fun x y ↦ by classical exact if x = y then 0 else 1
  have hd_self : ∀ x : D, d x x = 0 := fun x ↦ by simp [d]
  have hd_comm : ∀ x y : D, d x y = d y x := fun x y ↦ by
    classical by_cases h : x = y <;> simp [d, h, eq_comm]
  have hd_nonneg : ∀ x y : D, 0 ≤ d x y := fun x y ↦ by
    classical by_cases h : x = y <;> simp [d, h]
  have hd_tri : ∀ x y z : D, d x z ≤ d x y + d y z := fun x y z ↦ by
    classical
    by_cases hxz : x = z
    · subst hxz; simpa only [hd_self] using add_nonneg (hd_nonneg x y) (hd_nonneg y x)
    · by_cases hxy : x = y
      · subst hxy; simp [d, hxz]
      · simp [d, hxz, hxy]; linarith [hd_nonneg y z]
  let pm : PseudoMetricSpace D :=
    PseudoMetricSpace.ofDistTopology d hd_self hd_comm hd_tri fun U ↦
      ⟨fun _ x hx ↦ ⟨1 / 2, by positivity, fun y hy ↦ by
        change d x y < 1 / 2 at hy
        have hxy : x = y := by
          classical
          by_contra hne
          simp [d, hne] at hy
          linarith
        exact hxy ▸ hx⟩,
       fun _ ↦ isOpen_discrete U⟩
  let m : MetricSpace D :=
    { pm with
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        change d x y = 0 at h
        classical
        by_contra hne
        simp [d, hne] at h }
  refine ⟨m, rfl, fun x y g ↦ ?_, fun x y g ↦ ?_, ?_⟩
  · change d (g * x) (g * y) = d x y; classical simp [d]
  · change d (x * g) (y * g) = d x y; classical simp [d]
  · refine @Metric.complete_of_cauchySeq_tendsto D m.toPseudoMetricSpace fun u hu ↦ ?_
    let _ : MetricSpace D := m
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (1 / 2) (by positivity)
    have hconst : ∀ k ≥ N, u k = u N := fun k hk ↦ by
      have hlt : d (u k) (u N) < 1 / 2 := hN k hk N le_rfl
      classical
      by_contra hne
      simp [d, hne] at hlt
      linarith
    refine ⟨u N, tendsto_nhds.mpr fun U _ hU ↦
      eventually_atTop.mpr ⟨N, fun k hk ↦ (hconst k hk).symm ▸ hU⟩⟩

/-- A non-archimedean Polish group $G$ is $0$-CLI if and only if $G$ is trivial (`Subsingleton G`).
-/
theorem isAlphaCLI_zero_iff_subsingleton {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] :
    IsAlphaCLI G 0 ↔ Subsingleton G := by
  refine ⟨fun ⟨hCLI, G_seq, hG, hrank⟩ ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mul_zero, nonpos_iff_eq_zero] at hrank
    have hwf := hCLI.isWellFoundedTree_groupOrbitTreeRel hG (X := CanonCosetSpace G_seq)
    have hemp : IsEmpty (GroupOrbitTree G_seq (CanonCosetSpace G_seq)) :=
      (treeRank_eq_zero_iff hwf).mp hrank
    refine (subsingleton_iff_forall_eq 1).mpr fun g ↦ ?_
    by_contra hg1
    have hnot_mem : ¬ g ∈ ⋂ k : ℕ, (G_seq k : Set G) := by
      rw [hG.iInter_eq_singleton_one]; exact hg1
    rw [Set.mem_iInter] at hnot_mem
    obtain ⟨k, hgk⟩ := not_forall.mp hnot_mem
    let x₁ : CanonCosetSpace G_seq := CanonCosetSpace.mk k (QuotientGroup.mk 1)
    let xg : CanonCosetSpace G_seq := CanonCosetSpace.mk k (QuotientGroup.mk g)
    have hne : xg ≠ x₁ := fun heq ↦ by
      have hq : (QuotientGroup.mk g : G ⧸ (G_seq k).toSubgroup) = QuotientGroup.mk 1 :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      exact hgk (by simpa using QuotientGroup.eq.mp hq.symm)
    have hns : IsNonsingletonEquivClass (groupOrbitSeq G_seq (CanonCosetSpace G_seq) 0)
        (equivClass (groupOrbitSeq G_seq (CanonCosetSpace G_seq) 0) x₁) := by
      refine isNonsingletonEquivClass_equivClass_iff.mpr ⟨xg, hne, ?_⟩
      refine groupOrbitSeq_rel.mpr ⟨g, hG.zero_eq_top ▸ trivial, ?_⟩
      change CanonCosetSpace.mk k (QuotientGroup.mk (g * 1)) = xg
      simp [xg]
    exact hemp.false ⟨(0, equivClass (groupOrbitSeq G_seq _ 0) x₁), hns⟩
  · have _ : DiscreteTopology G := Subsingleton.discreteTopology
    have hCLI : IsCLIGroup G := (isTSIGroup_of_discreteTopology G).isCLIGroup
    let G_seq : ℕ → OpenSubgroup G := fun _ ↦ ⊤
    have hG : IsDGNB G_seq :=
      ⟨rfl, fun _ _ _ ↦ le_rfl,
       Filter.hasBasis_iff.mpr fun S ↦
         ⟨fun hS ↦ ⟨0, trivial, fun g _ ↦ Subsingleton.elim g 1 ▸ mem_of_mem_nhds hS⟩,
          fun ⟨_, _, h⟩ ↦ mem_of_superset (⊤ : OpenSubgroup G).mem_nhds_one h⟩⟩
    have hwf := hCLI.isWellFoundedTree_groupOrbitTreeRel hG (X := CanonCosetSpace G_seq)
    have hemp : IsEmpty (GroupOrbitTree G_seq (CanonCosetSpace G_seq)) := by
      refine ⟨fun s ↦ ?_⟩
      obtain ⟨⟨k₁, q₁⟩, h₁, ⟨k₂, q₂⟩, h₂, hne⟩ := s.2.2
      obtain ⟨y₀, hy₀⟩ := s.2.1
      rw [hy₀] at h₁ h₂
      obtain ⟨_, -, heq₁⟩ := groupOrbitSeq_rel.mp h₁
      obtain ⟨_, -, heq₂⟩ := groupOrbitSeq_rel.mp h₂
      have hk : k₁ = k₂ := ((Sigma.mk.inj_iff.mp heq₁).1).symm.trans (Sigma.mk.inj_iff.mp heq₂).1
      subst hk
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      exact hne (Sigma.ext rfl (heq_of_eq (congrArg QuotientGroup.mk (Subsingleton.elim g₁ g₂))))
    refine ⟨hCLI, G_seq, hG, ?_⟩
    rw [dgnbRank_def, (treeRank_eq_zero_iff hwf).mpr hemp, mul_zero]

/-- A non-archimedean Polish group $G$ is $\mathrm{L}$-$0$-CLI if and only if $G$ is discrete. -/
theorem isLAlphaCLI_zero_iff_discreteTopology {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] :
    IsLAlphaCLI G 0 ↔ DiscreteTopology G := by
  refine ⟨fun ⟨hCLI, G_seq, hG, hω⟩ ↦ ?_, fun hdisc ↦ ?_⟩
  · rw [mul_zero, nonpos_iff_eq_zero, omegaPart_eq_zero_iff] at hω
    obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hω
    have hwf := hCLI.isWellFoundedTree_groupOrbitTreeRel hG (X := CanonCosetSpace G_seq)
    have hbot : (G_seq m : Set G) = {1} := by
      ext g
      refine ⟨fun hgm ↦ ?_, fun hg1 ↦ hg1 ▸ (G_seq m).one_mem⟩
      by_contra hg1
      have hnot_mem : ¬ g ∈ ⋂ k : ℕ, (G_seq k : Set G) := by
        rw [hG.iInter_eq_singleton_one]; exact hg1
      rw [Set.mem_iInter] at hnot_mem
      obtain ⟨k, hgk⟩ := not_forall.mp hnot_mem
      let x₁ : CanonCosetSpace G_seq := CanonCosetSpace.mk k (QuotientGroup.mk 1)
      let xg : CanonCosetSpace G_seq := CanonCosetSpace.mk k (QuotientGroup.mk g)
      have hne : xg ≠ x₁ := fun heq ↦ by
        have hq : (QuotientGroup.mk g : G ⧸ (G_seq k).toSubgroup) = QuotientGroup.mk 1 :=
          eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        exact hgk (by simpa using QuotientGroup.eq.mp hq.symm)
      have hns : ∀ i : ℕ, IsNonsingletonEquivClass
          (groupOrbitSeq G_seq (CanonCosetSpace G_seq) (min i m))
          (equivClass (groupOrbitSeq G_seq (CanonCosetSpace G_seq) (min i m)) x₁) := fun i ↦ by
        refine isNonsingletonEquivClass_equivClass_iff.mpr ⟨xg, hne, ?_⟩
        refine groupOrbitSeq_rel.mpr ⟨g, hG.antitone (min_le_right i m) hgm, ?_⟩
        change CanonCosetSpace.mk k (QuotientGroup.mk (g * 1)) = xg
        simp [xg]
      let a : ℕ → GroupOrbitTree G_seq (CanonCosetSpace G_seq) := fun i ↦
        ⟨(min i m, equivClass (groupOrbitSeq G_seq _ (min i m)) x₁), hns i⟩
      have hchain : ∀ i < m, GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq) (a i) (a (i + 1)) :=
        fun i hi ↦ by
          have hmin₁ : min i m = i := min_eq_left hi.le
          have hmin₂ : min (i + 1) m = i + 1 := min_eq_left (Nat.succ_le_of_lt hi)
          refine ⟨by change min i m < min (i + 1) m; omega, ?_⟩
          change equivClass (groupOrbitSeq G_seq _ (min (i + 1) m)) x₁ ⊆
            equivClass (groupOrbitSeq G_seq _ (min i m)) x₁
          rw [hmin₁, hmin₂]
          exact equivClass_mono (antitone_groupOrbitSeq hG.antitone _ (Nat.le_succ i)) x₁
      have hle_m := natCast_le_treeNodeRank_of_chain hwf a hchain
      have hlt_m : treeNodeRank (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) (a 0) <
          (m : Ordinal.{u}) :=
        hm ▸ treeNodeRank_lt_treeRank hwf (a 0)
      exact (hle_m.trans_lt hlt_m).false
    exact discreteTopology_iff_isOpen_singleton_one.mpr (hbot ▸ (G_seq m).isOpen)
  · have hCLI : IsCLIGroup G := (isTSIGroup_of_discreteTopology G).isCLIGroup
    let botOpen : OpenSubgroup G := ⟨⊥, isOpen_discrete _⟩
    let G_seq : ℕ → OpenSubgroup G := fun n ↦ if n = 0 then ⊤ else botOpen
    have hG : IsDGNB G_seq :=
      ⟨rfl,
       fun i j hij ↦ by
         by_cases hi : i = 0
         · simp [G_seq, hi]
         · have hj : j ≠ 0 := by omega
           simp [G_seq, hi, hj],
       Filter.hasBasis_iff.mpr fun S ↦
         ⟨fun hS ↦ ⟨1, trivial, fun g hg ↦ by
           have hg1 : g = 1 := hg
           exact hg1 ▸ mem_of_mem_nhds hS⟩,
          fun ⟨i, _, hi⟩ ↦ mem_of_superset (G_seq i).mem_nhds_one hi⟩⟩
    have hwf := hCLI.isWellFoundedTree_groupOrbitTreeRel hG (X := CanonCosetSpace G_seq)
    have hle1 : dgnbRank G_seq ≤ 1 := by
      rw [dgnbRank_def, treeRank_eq hwf]
      refine Ordinal.iSup_le fun s ↦ ?_
      have hnode0 : treeNodeRank (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) s = 0 := by
        rw [treeNodeRank_eq hwf s]
        refine le_bot_iff.mp (Ordinal.iSup_le fun t ↦ ?_)
        have ht_pos : t.1.val.1 ≠ 0 := Nat.ne_of_gt ((Nat.zero_le s.val.1).trans_lt t.2.1)
        obtain ⟨x₀, hx₀⟩ := t.1.2.1
        obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := t.1.2.2
        rw [hx₀] at hy₁ hy₂
        obtain ⟨g₁, hg₁, rfl⟩ := groupOrbitSeq_rel.mp hy₁
        obtain ⟨g₂, hg₂, rfl⟩ := groupOrbitSeq_rel.mp hy₂
        have hg₁_bot : g₁ ∈ (⊥ : Subgroup G) := by
          change g₁ ∈ botOpen; simpa only [G_seq, ht_pos, ↓reduceIte] using hg₁
        have hg₂_bot : g₂ ∈ (⊥ : Subgroup G) := by
          change g₂ ∈ botOpen; simpa only [G_seq, ht_pos, ↓reduceIte] using hg₂
        have hg₁_eq : g₁ = 1 := Subgroup.mem_bot.mp hg₁_bot
        have hg₂_eq : g₂ = 1 := Subgroup.mem_bot.mp hg₂_bot
        exact (hne (by rw [hg₁_eq, hg₂_eq])).elim
      rw [hnode0, Order.succ_eq_add_one, zero_add]
    refine ⟨hCLI, G_seq, hG, ?_⟩
    rw [mul_zero, nonpos_iff_eq_zero, omegaPart_eq_zero_iff]
    exact hle1.trans_lt (by simpa only [Nat.cast_one] using Ordinal.natCast_lt_omega0 1)

/-- A non-archimedean Polish group $G$ is $\mathrm{L}$-$0$-CLI if and only if $G$ is countable and
discrete. -/
theorem isLAlphaCLI_zero_iff_countable_and_discreteTopology {G : Type u} [Group G]
    [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G] :
    IsLAlphaCLI G 0 ↔ Countable G ∧ DiscreteTopology G := by
  rw [isLAlphaCLI_zero_iff_discreteTopology]
  exact ⟨fun h ↦ ⟨(TopologicalSpace.separableSpace_iff_countable (α := G)).mp inferInstance, h⟩,
    fun h ↦ h.2⟩

private def normalCoreSubgroup {G : Type u} [Group G] (U : Subgroup G) : Subgroup G where
  carrier := { x : G | ∀ g : G, g⁻¹ * x * g ∈ U }
  one_mem' _ := by simp [U.one_mem]
  mul_mem' {a b} ha hb g := by
    have h : (g⁻¹ * a * g) * (g⁻¹ * b * g) = g⁻¹ * (a * b) * g := by group
    exact h ▸ U.mul_mem (ha g) (hb g)
  inv_mem' {a} ha g := by
    have h : (g⁻¹ * a * g)⁻¹ = g⁻¹ * a⁻¹ * g := by group
    exact h ▸ U.inv_mem (ha g)

private instance instNormalNormalCoreSubgroup {G : Type u} [Group G] (U : Subgroup G) :
    (normalCoreSubgroup U).Normal where
  conj_mem n hn g h := by
    have heq : h⁻¹ * (g * n * g⁻¹) * h = (g⁻¹ * h)⁻¹ * n * (g⁻¹ * h) := by group
    rw [heq]; exact hn (g⁻¹ * h)

private theorem normalCoreSubgroup_le {G : Type u} [Group G] (U : Subgroup G) :
    normalCoreSubgroup U ≤ U := fun _ hx ↦ by
  simpa using hx 1

private theorem isOpen_subgroup_of_openSubgroup_le {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} {V : OpenSubgroup G} (hVH : V.toSubgroup ≤ H) :
    IsOpen (H : Set G) := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx ↦
    ⟨(fun y : G ↦ x * y) '' (V : Set G), ?_, isOpenMap_mul_left x _ V.isOpen,
     ⟨1, V.one_mem, mul_one x⟩⟩
  rintro _ ⟨v, hv, rfl⟩
  exact H.mul_mem hx (hVH hv)

private theorem exists_openNormal_le_of_isTSIGroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] (hTSI : IsTSIGroup G) (U : OpenSubgroup G) :
    ∃ N : OpenSubgroup G, N.toSubgroup.Normal ∧ N ≤ U := by
  obtain ⟨m, htop, hleft, hright⟩ :=
    isTSIGroup_iff_exists_twoSidedInvariant_metricSpace.mp hTSI
  have hU_open : @IsOpen G m.toUniformSpace.toTopologicalSpace (U : Set G) := htop ▸ U.isOpen
  obtain ⟨δ, hδ, hball⟩ := (@Metric.isOpen_iff G m.toPseudoMetricSpace).mp hU_open 1 U.one_mem
  have hball_core : @Metric.ball G m.toPseudoMetricSpace 1 δ ⊆
      (normalCoreSubgroup U.toSubgroup : Set G) := by
    intro x hx g
    refine hball ?_
    change @dist G m.toDist (g⁻¹ * x * g) 1 < δ
    have heq : @dist G m.toDist (g⁻¹ * x * g) 1 = @dist G m.toDist x 1 := by
      calc @dist G m.toDist (g⁻¹ * x * g) 1
          = @dist G m.toDist ((g⁻¹ * x) * g) ((g⁻¹ * 1) * g) := by simp
        _ = @dist G m.toDist (g⁻¹ * x) (g⁻¹ * 1) := hright (g⁻¹ * x) (g⁻¹ * 1) g
        _ = @dist G m.toDist x 1 := hleft x 1 g⁻¹
    rw [heq]; exact hx
  have hb_open : IsOpen (@Metric.ball G m.toPseudoMetricSpace 1 δ) := by
    rw [← htop]; exact @Metric.isOpen_ball G m.toPseudoMetricSpace 1 δ
  have hcore_open : IsOpen (normalCoreSubgroup U.toSubgroup : Set G) := by
    refine isOpen_iff_forall_mem_open.mpr fun x hx ↦
      ⟨(fun y : G ↦ x * y) '' @Metric.ball G m.toPseudoMetricSpace 1 δ, ?_,
       isOpenMap_mul_left x _ hb_open,
       ⟨1, by change @dist G m.toDist 1 1 < δ; simpa using hδ, mul_one x⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (normalCoreSubgroup U.toSubgroup).mul_mem hx (hball_core hv)
  exact ⟨⟨normalCoreSubgroup U.toSubgroup, hcore_open⟩, inferInstance,
    normalCoreSubgroup_le U.toSubgroup⟩

/-- A non-archimedean Polish group $G$ is $1$-CLI if and only if $G$ is TSI (`IsTSIGroup G`). -/
theorem isAlphaCLI_one_iff_isTSIGroup {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] :
    IsAlphaCLI G 1 ↔ IsTSIGroup G := by
  refine ⟨fun h1 ↦ ?_, fun hTSI ↦ ?_⟩
  · obtain ⟨G_seq, hG⟩ := exists_isDGNB G
    obtain ⟨hCLI, hrank⟩ := (isAlphaCLI_iff_of_isDGNB hG 1).mp h1
    rw [mul_one] at hrank
    have hwfC := hCLI.isWellFoundedTree_groupOrbitTreeRel hG (X := CanonCosetSpace G_seq)
    have hcore : ∀ k : ℕ, ∃ m : ℕ,
        (G_seq m).toSubgroup ≤ normalCoreSubgroup (G_seq k).toSubgroup := fun k ↦ by
      by_contra hnot
      push Not at hnot
      have hstep : ∀ m : ℕ, ∃ (g u : G), u ∈ G_seq m ∧ g⁻¹ * u * g ∉ G_seq k := fun m ↦ by
        obtain ⟨u, hu, hnu⟩ := Set.not_subset.mp (fun h ↦ hnot m h)
        change ¬ ∀ g : G, g⁻¹ * u * g ∈ G_seq k at hnu
        obtain ⟨g, hg⟩ := not_forall.mp hnu
        exact ⟨g, u, hu, hg⟩
      choose g_m u_m hu_m hnot_k using hstep
      have hwf_k : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup)) :=
        (isWellFoundedTree_canonCosetSpace_iff G_seq).mp hwfC k
      have huniv : ∀ q : G ⧸ (G_seq k).toSubgroup,
          equivClass (groupOrbitSeq G_seq (G ⧸ (G_seq k).toSubgroup) 0) q = Set.univ := fun q ↦ by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        ext y; obtain ⟨y', rfl⟩ := QuotientGroup.mk_surjective y
        simp only [mem_equivClass_iff, groupOrbitSeq_rel, Set.mem_univ, iff_true]
        exact ⟨y' * x⁻¹, hG.zero_eq_top ▸ trivial, by
          change QuotientGroup.mk (y' * x⁻¹ * x) = QuotientGroup.mk y'; simp⟩
      have hnt_univ : (Set.univ : Set (G ⧸ (G_seq k).toSubgroup)).Nontrivial := by
        let z : G := (g_m 0)⁻¹ * u_m 0 * g_m 0
        refine ⟨QuotientGroup.mk 1, trivial, QuotientGroup.mk z, trivial, fun heq ↦ ?_⟩
        exact hnot_k 0 (by simpa [z] using QuotientGroup.eq.mp heq)
      let r₀ : GroupOrbitTree G_seq (G ⧸ (G_seq k).toSubgroup) :=
        ⟨(0, Set.univ), ⟨⟨QuotientGroup.mk 1, (huniv _).symm⟩, hnt_univ⟩⟩
      have hlt_ω : treeNodeRank (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup)) r₀ <
          Ordinal.omega0 := by
        have hle_dgnb : treeRank (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup)) ≤
            dgnbRank G_seq := by
          rw [dgnbRank_eq_iSup hwfC]
          exact Ordinal.le_iSup
            (fun n : ℕ ↦ treeRank (GroupOrbitTreeRel G_seq (G ⧸ (G_seq n).toSubgroup))) k
        exact (treeNodeRank_lt_treeRank hwf_k r₀).trans_le (hle_dgnb.trans hrank)
      obtain ⟨M, hM⟩ := Ordinal.lt_omega0.mp hlt_ω
      let m : ℕ := M + 1
      let qm : G ⧸ (G_seq k).toSubgroup := QuotientGroup.mk (g_m m)
      have hns : ∀ i : ℕ, IsNonsingletonEquivClass
          (groupOrbitSeq G_seq (G ⧸ (G_seq k).toSubgroup) (min i m))
          (equivClass (groupOrbitSeq G_seq (G ⧸ (G_seq k).toSubgroup) (min i m)) qm) := fun i ↦ by
        refine isNonsingletonEquivClass_equivClass_iff.mpr ⟨(u_m m) • qm, fun heq ↦ ?_, ?_⟩
        · have hmem : (g_m m)⁻¹ * (u_m m * g_m m) ∈ G_seq k :=
            QuotientGroup.eq.mp heq.symm
          exact hnot_k m (by simpa [mul_assoc] using hmem)
        · exact groupOrbitSeq_rel.mpr ⟨u_m m, hG.antitone (min_le_right i m) (hu_m m), rfl⟩
      let a : ℕ → GroupOrbitTree G_seq (G ⧸ (G_seq k).toSubgroup) := fun i ↦
        ⟨(min i m, equivClass (groupOrbitSeq G_seq _ (min i m)) qm), hns i⟩
      have ha0 : a 0 = r₀ := Subtype.ext (Prod.ext (Nat.zero_min m) (huniv qm))
      have hchain : ∀ i < m, GroupOrbitTreeRel G_seq _ (a i) (a (i + 1)) := fun i hi ↦ by
        have hmin₁ : min i m = i := min_eq_left hi.le
        have hmin₂ : min (i + 1) m = i + 1 := min_eq_left (Nat.succ_le_of_lt hi)
        refine ⟨by change min i m < min (i + 1) m; omega, ?_⟩
        change equivClass (groupOrbitSeq G_seq _ (min (i + 1) m)) qm ⊆
          equivClass (groupOrbitSeq G_seq _ (min i m)) qm
        rw [hmin₁, hmin₂]
        exact equivClass_mono (antitone_groupOrbitSeq hG.antitone _ (Nat.le_succ i)) qm
      have hle_m := natCast_le_treeNodeRank_of_chain hwf_k a hchain
      rw [ha0, hM, Nat.cast_le] at hle_m
      omega
    choose m_idx hm_core using hcore
    let M : ℕ → Subgroup G := fun k ↦ normalCoreSubgroup (G_seq k).toSubgroup
    have hM_open : ∀ k : ℕ, IsOpen (M k : Set G) :=
      fun k ↦ isOpen_subgroup_of_openSubgroup_le (hm_core k)
    have _ : ∀ k : ℕ, DiscreteTopology (G ⧸ M k) :=
      fun k ↦ QuotientGroup.discreteTopology (hM_open k)
    have _ : ∀ k : ℕ, Countable (G ⧸ M k) :=
      fun k ↦ countable_quotient_openSubgroup ⟨M k, hM_open k⟩
    have _ : ∀ k : ℕ, PolishSpace (G ⧸ M k) := fun _ ↦ inferInstance
    let P := ∀ k : ℕ, G ⧸ M k
    have hP_TSI : IsTSIGroup P :=
      IsTSIGroup.pi_nat fun k ↦ isTSIGroup_of_discreteTopology (G ⧸ M k)
    let Φ : G →* P := MonoidHom.pi fun k ↦ QuotientGroup.mk' (M k)
    have hΦ_cont : Continuous Φ := continuous_pi fun k ↦ QuotientGroup.continuous_mk
    have hΦ_inj : Injective Φ := fun g₁ g₂ heq ↦ by
      have hmem : ∀ k : ℕ, g₁⁻¹ * g₂ ∈ (G_seq k : Set G) := fun k ↦ by
        have hk : QuotientGroup.mk g₁ = (QuotientGroup.mk g₂ : G ⧸ M k) := congrFun heq k
        exact normalCoreSubgroup_le (G_seq k).toSubgroup (QuotientGroup.eq.mp hk)
      have h1_mem : g₁⁻¹ * g₂ ∈ ({1} : Set G) :=
        hG.iInter_eq_singleton_one ▸ Set.mem_iInter.mpr hmem
      exact inv_mul_eq_one.mp h1_mem
    have hΦ_ind : IsInducing Φ := by
      refine isInducing_iff_nhds.mpr fun g₀ ↦ le_antisymm (hΦ_cont.tendsto g₀).le_comap ?_
      intro U hU
      have hU1 : (fun x : G ↦ g₀ * x) ⁻¹' U ∈ 𝓝 (1 : G) := by
        have hcont : Continuous (fun x : G ↦ g₀ * x) := continuous_const.mul continuous_id
        exact hcont.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (g₀ * 1) by rwa [mul_one])
      obtain ⟨k, hk⟩ := hG.exists_subset hU1
      let W : Set P := Set.pi {k} fun i ↦ ({Φ g₀ i} : Set (G ⧸ M i))
      have hW_open : IsOpen W :=
        isOpen_set_pi (Set.finite_singleton k) fun _ _ ↦ isOpen_discrete _
      refine Filter.mem_comap.mpr ⟨W, hW_open.mem_nhds (by simp [W]), fun g hg ↦ ?_⟩
      have hgk : QuotientGroup.mk g = (QuotientGroup.mk g₀ : G ⧸ M k) := by
        have hg' : Φ g k = Φ g₀ k := by simpa [W] using hg
        exact hg'
      have hmem : g₀⁻¹ * g ∈ G_seq k :=
        normalCoreSubgroup_le (G_seq k).toSubgroup (QuotientGroup.eq.mp hgk.symm)
      have hmul : g₀ * (g₀⁻¹ * g) ∈ U := hk hmem
      rwa [mul_inv_cancel_left] at hmul
    have hΦ_emb : Topology.IsEmbedding Φ := ⟨hΦ_ind, hΦ_inj⟩
    let H : Subgroup P := Φ.range
    let hHomeo : G ≃ₜ H := hΦ_emb.toHomeomorph.trans (Homeomorph.setCongr Φ.coe_range.symm)
    let eGH : G ≃ₜ* H :=
      { hHomeo.toEquiv with
        map_mul' x y := Subtype.ext (map_mul Φ x y)
        continuous_toFun := hHomeo.continuous
        continuous_invFun := hHomeo.symm.continuous }
    have _ : TopologicalSpace.IsCompletelyMetrizableSpace H :=
      hHomeo.symm.isClosedEmbedding.IsCompletelyMetrizableSpace
    exact (hP_TSI.closedSubgroup H
      Subgroup.isClosed_of_isCompletelyMetrizableSpace).of_continuousMulEquiv eGH
  · have hCLI : IsCLIGroup G := hTSI.isCLIGroup
    obtain ⟨G₀, hG₀⟩ := exists_isDGNB G
    have hex_norm : ∀ U : OpenSubgroup G,
        ∃ N : { V : OpenSubgroup G // V.toSubgroup.Normal }, N.1 ≤ U := fun U ↦ by
      obtain ⟨N, hN_norm, hNU⟩ := exists_openNormal_le_of_isTSIGroup hTSI U
      exact ⟨⟨N, hN_norm⟩, hNU⟩
    let N_rec : ℕ → { V : OpenSubgroup G // V.toSubgroup.Normal } :=
      Nat.rec ⟨⊤, Subgroup.normal_top⟩ fun k prev ↦ (hex_norm (prev.1 ⊓ G₀ (k + 1))).choose
    let N_seq : ℕ → OpenSubgroup G := fun k ↦ (N_rec k).1
    have hN_norm : ∀ k : ℕ, (N_seq k).toSubgroup.Normal := fun k ↦ (N_rec k).2
    have hN_step : ∀ k : ℕ, N_seq (k + 1) ≤ N_seq k ∧ N_seq (k + 1) ≤ G₀ (k + 1) := fun k ↦
      le_inf_iff.mp (hex_norm ((N_rec k).1 ⊓ G₀ (k + 1))).choose_spec
    have hN_le_G₀ : ∀ k : ℕ, N_seq k ≤ G₀ k := fun k ↦ by
      cases k with
      | zero => change (⊤ : OpenSubgroup G) ≤ G₀ 0; rw [hG₀.zero_eq_top]
      | succ k => exact (hN_step k).2
    have hN_anti : Antitone N_seq := antitone_nat_of_succ_le fun k ↦ (hN_step k).1
    have hN_dgnb : IsDGNB N_seq :=
      ⟨rfl, hN_anti,
       Filter.hasBasis_iff.mpr fun S ↦
         ⟨fun hS ↦ by
           obtain ⟨k, hk⟩ := hG₀.exists_subset hS
           exact ⟨k, trivial, (SetLike.coe_subset_coe.mpr (hN_le_G₀ k)).trans hk⟩,
          fun ⟨k, _, hk⟩ ↦ mem_of_superset (N_seq k).mem_nhds_one hk⟩⟩
    have hwfC := hCLI.isWellFoundedTree_groupOrbitTreeRel hN_dgnb (X := CanonCosetSpace N_seq)
    refine ⟨hCLI, N_seq, hN_dgnb, ?_⟩
    rw [mul_one, dgnbRank_eq_iSup hwfC]
    refine Ordinal.iSup_le fun k ↦ ?_
    have hwf_k : IsWellFoundedTree (GroupOrbitTreeRel N_seq (G ⧸ (N_seq k).toSubgroup)) :=
      (isWellFoundedTree_canonCosetSpace_iff N_seq).mp hwfC k
    have hr_k : IsTree (GroupOrbitTreeRel N_seq (G ⧸ (N_seq k).toSubgroup)) :=
      isTree_groupOrbitTreeRel hN_anti _
    have hlt_k : ∀ a : GroupOrbitTree N_seq (G ⧸ (N_seq k).toSubgroup), a.val.1 < k := fun a ↦ by
      by_contra hge
      have hkn : k ≤ a.val.1 := le_of_not_gt hge
      obtain ⟨q₀, hq₀⟩ := a.2.1
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q₀
      obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := a.2.2
      rw [hq₀] at hq₁ hq₂
      obtain ⟨u₁, hu₁, rfl⟩ := groupOrbitSeq_rel.mp hq₁
      obtain ⟨u₂, hu₂, rfl⟩ := groupOrbitSeq_rel.mp hq₂
      have hfix : ∀ u ∈ N_seq a.val.1,
          u • (QuotientGroup.mk g₀ : G ⧸ (N_seq k).toSubgroup) = QuotientGroup.mk g₀ := by
        intro u hu
        change QuotientGroup.mk (u * g₀) = QuotientGroup.mk g₀
        rw [QuotientGroup.eq]
        have hconj := (hN_norm k).conj_mem u⁻¹ ((N_seq k).toSubgroup.inv_mem (hN_anti hkn hu)) g₀⁻¹
        simpa [mul_assoc] using hconj
      exact hne ((hfix u₁ hu₁).trans (hfix u₂ hu₂).symm)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hemp : IsEmpty (GroupOrbitTree N_seq (G ⧸ (N_seq 0).toSubgroup)) :=
        ⟨fun a ↦ (Nat.not_lt_zero _ (hlt_k a)).elim⟩
      rw [(treeRank_eq_zero_iff hwf_k).mpr hemp]
      exact zero_le
    · rw [hr_k.treeRank_eq_iSup_level_zero hwf_k]
      refine Ordinal.iSup_le fun s ↦ ?_
      have hstep := hr_k.treeNodeRank_le_iSup_level_add hwf_k s.2 hk_pos
      have _ : IsEmpty (treeLevel (GroupOrbitTreeRel N_seq (G ⧸ (N_seq k).toSubgroup)) k) := by
        refine ⟨fun t ↦ ?_⟩
        have hlen : t.1.val.1 = k :=
          (treeLength_orbitTreeRel (antitone_groupOrbitSeq hN_anti _) t.1).symm.trans t.2
        exact (hlt_k t.1).ne hlen
      have hsup0 : (⨆ t : treeLevel (GroupOrbitTreeRel N_seq (G ⧸ (N_seq k).toSubgroup)) k,
          Order.succ (treeNodeRank (GroupOrbitTreeRel N_seq (G ⧸ (N_seq k).toSubgroup)) t.1)) =
          0 := by
        simp
      rw [hsup0, zero_add] at hstep
      have hsucc : Order.succ (treeNodeRank (GroupOrbitTreeRel N_seq (G ⧸ (N_seq k).toSubgroup))
          s.1) ≤ (k : Ordinal.{u}) := by
        rw [Order.succ_eq_add_one]
        have h1 : treeNodeRank (GroupOrbitTreeRel N_seq (G ⧸ (N_seq k).toSubgroup)) s.1 + 1 ≤
            (k : Ordinal.{u}) := by
          calc treeNodeRank (GroupOrbitTreeRel N_seq (G ⧸ (N_seq k).toSubgroup)) s.1 + 1
              ≤ ((k - 0 - 1 : ℕ) : Ordinal.{u}) + ((1 : ℕ) : Ordinal.{u}) := by
                simpa only [Nat.cast_one] using add_le_add_left hstep 1
            _ = ((k - 0 - 1 + 1 : ℕ) : Ordinal.{u}) := (Nat.cast_add _ _).symm
            _ = (k : Ordinal.{u}) := by congr 1; omega
        exact h1
      exact hsucc.trans (Ordinal.natCast_lt_omega0 k).le

/-- Every abelian non-archimedean Polish group is $1$-CLI. -/
theorem isAlphaCLI_one_of_commGroup (G : Type u) [CommGroup G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] :
    IsAlphaCLI G 1 :=
  isAlphaCLI_one_iff_isTSIGroup.mpr (isTSIGroup_of_commGroup_polishSpace G)

end LowRankCharacterizations

end Papers.arxiv_2605_24379
