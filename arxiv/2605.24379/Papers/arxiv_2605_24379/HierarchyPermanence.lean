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

import Papers.arxiv_2605_24379.LowRankCharacterization

/-!
# Open-Subgroup, Subgroup, Quotient, and Product Permanence of $\alpha$-CLI

This module proves under standard Lean axioms the remaining structural properties of the
Ding–Wang $\alpha$-CLI and $\mathrm{L}$-$\alpha$-CLI hierarchies on non-archimedean Polish
groups:
- characterization of $\mathrm{L}$-$\alpha$-CLI as having an open $\alpha$-CLI subgroup;
- closure of $\alpha$-CLI and $\mathrm{L}$-$\alpha$-CLI under closed subgroups and quotients by
  closed normal subgroups;
- closure of CLI, $\alpha$-CLI, and $\mathrm{L}$-$\alpha$-CLI under binary products, and closure
  of $\alpha$-CLI under countable products.

## Main declarations

- `Papers.arxiv_2605_24379.isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI`: $G$ is
  $\mathrm{L}$-$\alpha$-CLI if and only if $G$ admits an open $\alpha$-CLI subgroup.
- `Papers.arxiv_2605_24379.IsAlphaCLI.closedSubgroup`,
  `Papers.arxiv_2605_24379.IsLAlphaCLI.closedSubgroup`: closed subgroups of $\alpha$-CLI
  (resp. $\mathrm{L}$-$\alpha$-CLI) groups are $\alpha$-CLI (resp. $\mathrm{L}$-$\alpha$-CLI).
- `Papers.arxiv_2605_24379.IsAlphaCLI.quotientGroup`,
  `Papers.arxiv_2605_24379.IsLAlphaCLI.quotientGroup`: quotients of $\alpha$-CLI
  (resp. $\mathrm{L}$-$\alpha$-CLI) groups by closed normal subgroups are $\alpha$-CLI
  (resp. $\mathrm{L}$-$\alpha$-CLI).
- `Papers.arxiv_2605_24379.IsCLIGroup.prod`, `Papers.arxiv_2605_24379.IsAlphaCLI.prod`,
  `Papers.arxiv_2605_24379.IsLAlphaCLI.prod`, `Papers.arxiv_2605_24379.IsAlphaCLI.pi_nat`:
  binary and countable product closure.

## Source correspondence

- `manuV1.tex`, Section 2 (lines 409–412): Theorem 2.6 (4)–(5),
  and product closure from Ding–Wang.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24379

open Cardinal Filter Function Order Ordinal Set Topology

section Permanence

universe u v

/-- Wrapper equipping `CanonCosetSpace G_seq` with the restricted action of an open subgroup
$U \le G$. -/
private structure OpenSubgroupCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (G_seq : ℕ → OpenSubgroup G) : Type u where
  val : CanonCosetSpace G_seq

private instance instTopOpenSubgroupCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (G_seq : ℕ → OpenSubgroup G) :
    TopologicalSpace (OpenSubgroupCosetSpace U G_seq) :=
  TopologicalSpace.induced OpenSubgroupCosetSpace.val
    (instTopologicalSpaceCanonCosetSpace G_seq)

private instance instDiscreteOpenSubgroupCosetSpace {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (U : OpenSubgroup G) (G_seq : ℕ → OpenSubgroup G) :
    DiscreteTopology (OpenSubgroupCosetSpace U G_seq) :=
  DiscreteTopology.of_continuous_injective
    (f := OpenSubgroupCosetSpace.val) continuous_induced_dom fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h

private instance instMulActionOpenSubgroupCosetSpace {G : Type u} [Group G]
    [TopologicalSpace G] (U : OpenSubgroup G) (G_seq : ℕ → OpenSubgroup G) :
    MulAction U (OpenSubgroupCosetSpace U G_seq) where
  smul u z := ⟨(u : G) • z.val⟩
  one_smul z := by
    cases z
    change OpenSubgroupCosetSpace.mk (((1 : U) : G) • _) = _
    rw [OneMemClass.coe_one, one_smul]
  mul_smul u₁ u₂ z := by
    cases z
    exact congrArg OpenSubgroupCosetSpace.mk (by rw [MulMemClass.coe_mul, mul_smul]; rfl)

private instance instContinuousSMulOpenSubgroupCosetSpace {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (U : OpenSubgroup G)
    (G_seq : ℕ → OpenSubgroup G) :
    ContinuousSMul U (OpenSubgroupCosetSpace U G_seq) where
  continuous_smul :=
    continuous_prod_of_discrete_right.mpr fun z ↦
      continuous_induced_rng.mpr
        (show Continuous (fun u : U ↦ (u : G) • z.val) from
          continuous_subtype_val.smul continuous_const)

private def consTopOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (U : OpenSubgroup G) (U_seq : ℕ → OpenSubgroup U) : ℕ → OpenSubgroup G
  | 0 => ⊤
  | n + 1 =>
    ⟨(U_seq n).toSubgroup.map U.toSubgroup.subtype,
      U.isOpen.isOpenMap_subtype_val (U_seq n : Set U) (U_seq n).isOpen⟩

/-- A non-archimedean Polish group $G$ is $\mathrm{L}$-$\alpha$-CLI if and only if $G$ admits an
open subgroup $U$ that is $\alpha$-CLI. -/
theorem isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI {G : Type u} [Group G]
    [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G] (α : Ordinal.{u}) :
    IsLAlphaCLI G α ↔ ∃ U : OpenSubgroup G, IsAlphaCLI U α := by
  refine ⟨fun ⟨hCLI, G_seq, hG, hω⟩ ↦ ?_, fun ⟨U, hU_CLI, U_seq, hU_dgnb, hU_rank⟩ ↦ ?_⟩
  · obtain ⟨k, hdecomp⟩ := exists_nat_add_omegaPart (dgnbRank G_seq)
    have hbound : dgnbRank G_seq ≤ Ordinal.omega0 * α + (k : Ordinal.{u}) :=
      hdecomp.trans_le ((add_natCast_le_add_natCast_iff k).mpr hω)
    let U : OpenSubgroup G := G_seq k
    have _ : PolishSpace U := U.isClosed.polishSpace
    have _ : NonarchimedeanGroup U := inferInstanceAs (NonarchimedeanGroup U.toSubgroup)
    have hCLI_U : IsCLIGroup U := hCLI.closedSubgroup U.toSubgroup U.isClosed
    let U_seq : ℕ → OpenSubgroup U :=
      fun n ↦ (G_seq (k + n)).comap U.toSubgroup.subtype continuous_subtype_val
    have hU_dgnb : IsDGNB U_seq := hG.shift k
    have hwfG := hCLI.isWellFoundedTree_groupOrbitTreeRel hG (X := CanonCosetSpace G_seq)
    have hwfU := hCLI_U.isWellFoundedTree_groupOrbitTreeRel hU_dgnb (X := CanonCosetSpace U_seq)
    have hrG : IsTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) :=
      isTree_groupOrbitTreeRel hG.antitone _
    have hrU : IsTree (GroupOrbitTreeRel U_seq (CanonCosetSpace U_seq)) :=
      isTree_groupOrbitTreeRel hU_dgnb.antitone _
    let fiberMap : ∀ m : ℕ, U ⧸ (U_seq m).toSubgroup → G ⧸ (G_seq (k + m)).toSubgroup :=
      fun m ↦ Quotient.map' Subtype.val fun u₁ u₂ hrel ↦
        let hmem := QuotientGroup.leftRel_apply.mp hrel
        QuotientGroup.leftRel_apply.mpr hmem
    have hfiber_inj : ∀ m : ℕ, Injective (fiberMap m) := fun m q₁ q₂ heq ↦ by
      obtain ⟨u₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨u₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have heq' : (QuotientGroup.mk (u₁ : G) : G ⧸ (G_seq (k + m)).toSubgroup) =
          QuotientGroup.mk (u₂ : G) := heq
      have hmem := QuotientGroup.eq.mp heq'
      exact QuotientGroup.eq.mpr hmem
    let θ : CanonCosetSpace U_seq → CanonCosetSpace G_seq :=
      fun ⟨m, q⟩ ↦ ⟨k + m, fiberMap m q⟩
    have hθ_inj : Injective θ := fun ⟨m₁, q₁⟩ ⟨m₂, q₂⟩ heq ↦ by
      have hm : m₁ = m₂ := Nat.add_left_cancel (Sigma.mk.inj_iff.mp heq).1
      subst hm
      exact Sigma.ext rfl (heq_of_eq (hfiber_inj m₁ (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)))
    have hθ_rel : ∀ (n : ℕ) (x y : CanonCosetSpace U_seq),
        groupOrbitSeq U_seq (CanonCosetSpace U_seq) n x y →
          groupOrbitSeq G_seq (CanonCosetSpace G_seq) (k + n) (θ x) (θ y) := by
      rintro n ⟨m₁, q₁⟩ ⟨m₂, q₂⟩ hxy
      obtain ⟨u, hu, heq⟩ := groupOrbitSeq_rel.mp hxy
      have hm : m₁ = m₂ := (Sigma.mk.inj_iff.mp heq).1
      subst hm
      obtain ⟨v₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨v₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have hq : u • (QuotientGroup.mk v₁ : U ⧸ (U_seq m₁).toSubgroup) = QuotientGroup.mk v₂ :=
        eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have hmem : ((u * v₁)⁻¹ * v₂ : U) ∈ U_seq m₁ := QuotientGroup.eq.mp hq
      refine groupOrbitSeq_rel.mpr ⟨(u : G), hu, Sigma.ext rfl (heq_of_eq ?_)⟩
      change QuotientGroup.mk ((u : G) * (v₁ : G)) =
        (QuotientGroup.mk (v₂ : G) : G ⧸ (G_seq (k + m₁)).toSubgroup)
      exact QuotientGroup.eq.mpr hmem
    let φ : GroupOrbitTree U_seq (CanonCosetSpace U_seq) →
        GroupOrbitTree G_seq (CanonCosetSpace G_seq) := fun a ↦ by
      let x₀ := a.2.2.nonempty.some
      have hx₀ : x₀ ∈ a.val.2 := a.2.2.nonempty.some_mem
      have ha_eq : a.val.2 = equivClass (groupOrbitSeq U_seq _ a.val.1) x₀ :=
        eq_equivClass_of_mem a.2.1 hx₀
      refine ⟨(k + a.val.1, equivClass (groupOrbitSeq G_seq _ (k + a.val.1)) (θ x₀)), ?_⟩
      obtain ⟨y, hy, hyne⟩ := a.2.2.exists_ne x₀
      have hxy : groupOrbitSeq U_seq (CanonCosetSpace U_seq) a.val.1 x₀ y := by
        rw [← mem_equivClass_iff, ← ha_eq]; exact hy
      exact isNonsingletonEquivClass_equivClass_iff.mpr
        ⟨θ y, fun h ↦ hyne (hθ_inj h), hθ_rel a.val.1 x₀ y hxy⟩
    have hφ_ord : IsTreeOrderPreserving (GroupOrbitTreeRel U_seq (CanonCosetSpace U_seq))
        (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) φ := by
      intro a b hab
      let x₀ := a.2.2.nonempty.some
      have hx₀ : x₀ ∈ a.val.2 := a.2.2.nonempty.some_mem
      have ha_eq : a.val.2 = equivClass (groupOrbitSeq U_seq _ a.val.1) x₀ :=
        eq_equivClass_of_mem a.2.1 hx₀
      let y₀ := b.2.2.nonempty.some
      have hy₀ : y₀ ∈ b.val.2 := b.2.2.nonempty.some_mem
      have hxy_rel : groupOrbitSeq U_seq (CanonCosetSpace U_seq) a.val.1 x₀ y₀ := by
        rw [← mem_equivClass_iff, ← ha_eq]; exact hab.2 hy₀
      have hxy₀ : groupOrbitSeq G_seq _ (k + a.val.1) (θ x₀) (θ y₀) :=
        hθ_rel a.val.1 x₀ y₀ hxy_rel
      refine ⟨Nat.add_lt_add_left hab.1 k, ?_⟩
      change equivClass (groupOrbitSeq G_seq _ (k + b.val.1)) (θ y₀) ⊆
        equivClass (groupOrbitSeq G_seq _ (k + a.val.1)) (θ x₀)
      rw [equivClass_eq_iff.mpr hxy₀]
      exact equivClass_mono
        (antitone_groupOrbitSeq hG.antitone _ (Nat.add_le_add_left hab.1.le k)) (θ y₀)
    refine ⟨U, hCLI_U, U_seq, hU_dgnb, ?_⟩
    rw [dgnbRank_def, hrU.treeRank_eq_iSup_level_zero hwfU]
    refine Ordinal.iSup_le fun s ↦ ?_
    have hs0 : s.1.val.1 = 0 :=
      (treeLength_orbitTreeRel (antitone_groupOrbitSeq hU_dgnb.antitone _) s.1).symm.trans s.2
    have hφ_len : treeLength (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) (φ s.1) = k := by
      rw [treeLength_orbitTreeRel (antitone_groupOrbitSeq hG.antitone _) (φ s.1)]
      change k + s.1.val.1 = k
      rw [hs0, Nat.add_zero]
    have hnode_le : treeNodeRank (GroupOrbitTreeRel U_seq _) s.1 ≤
        treeNodeRank (GroupOrbitTreeRel G_seq _) (φ s.1) :=
      treeNodeRank_le_of_orderPreserving hφ_ord hwfG s.1
    have hlt_k : treeNodeRank (GroupOrbitTreeRel U_seq _) s.1 + (k : Ordinal.{u}) <
        Ordinal.omega0 * α + (k : Ordinal.{u}) := by
      have h1 := (add_natCast_le_add_natCast_iff k).mpr hnode_le
      have h2 := treeNodeRank_add_treeLength_lt_treeRank hrG hwfG (φ s.1)
      rw [hφ_len] at h2
      exact (h1.trans_lt h2).trans_le hbound
    exact Order.succ_le_of_lt ((add_natCast_lt_add_natCast_iff k).mp hlt_k)
  · have _ : PolishSpace U := U.isClosed.polishSpace
    have _ : NonarchimedeanGroup U := inferInstanceAs (NonarchimedeanGroup U.toSubgroup)
    let G_seq : ℕ → OpenSubgroup G := consTopOpenSubgroup U U_seq
    have hG : IsDGNB G_seq :=
      ⟨rfl,
       antitone_nat_of_succ_le fun n ↦ by
         cases n with
         | zero => exact le_top
         | succ n => exact Subgroup.map_mono (hU_dgnb.antitone (Nat.le_succ n)),
       Filter.hasBasis_iff.mpr fun S ↦
         ⟨fun hS ↦ by
           have hpre : (Subtype.val : U → G) ⁻¹' S ∈ 𝓝 (1 : U) :=
             continuous_subtype_val.continuousAt.preimage_mem_nhds hS
           obtain ⟨n, hn⟩ := hU_dgnb.exists_subset hpre
           refine ⟨n + 1, trivial, ?_⟩
           rintro _ ⟨u, hu, rfl⟩
           exact hn hu,
          fun ⟨n, _, hn⟩ ↦ mem_of_superset (G_seq n).mem_nhds_one hn⟩⟩
    let eqv : CanonCosetSpace G_seq ≃ OpenSubgroupCosetSpace U G_seq :=
      { toFun x := ⟨x⟩, invFun z := z.val, left_inv _ := rfl, right_inv := fun ⟨_⟩ ↦ rfl }
    have hrel_eq : ∀ (n : ℕ) (x y : CanonCosetSpace G_seq),
        groupOrbitSeq G_seq (CanonCosetSpace G_seq) (n + 1) x y ↔
          groupOrbitSeq U_seq (OpenSubgroupCosetSpace U G_seq) n (eqv x) (eqv y) := by
      intro n x y
      simp only [groupOrbitSeq_rel, eqv, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, heq⟩
        exact ⟨(u : G), ⟨u, hu, rfl⟩, congrArg OpenSubgroupCosetSpace.val heq⟩
    have hwfU_Z :
        IsWellFoundedTree (GroupOrbitTreeRel U_seq (OpenSubgroupCosetSpace U G_seq)) :=
      hU_CLI.isWellFoundedTree_groupOrbitTreeRel hU_dgnb
        (X := OpenSubgroupCosetSpace U G_seq)
    let ψ : { b : GroupOrbitTree G_seq (CanonCosetSpace G_seq) // 1 ≤ b.val.1 } →
        GroupOrbitTree U_seq (OpenSubgroupCosetSpace U G_seq) :=
      fun ⟨b, hb⟩ ↦
        ⟨(b.val.1 - 1, eqv '' b.val.2), by
          have hm : b.val.1 - 1 + 1 = b.val.1 := Nat.sub_add_cancel hb
          obtain ⟨⟨x₀, hx₀⟩, hnt⟩ := b.2
          refine ⟨⟨eqv x₀, ?_⟩, hnt.image eqv.injective⟩
          ext z
          refine ⟨?_, fun hz ↦ ⟨eqv.symm z, ?_, eqv.apply_symm_apply z⟩⟩
          · rintro ⟨y, hy, rfl⟩
            rw [hx₀, mem_equivClass_iff, ← hm, hrel_eq] at hy
            exact hy
          · rw [hx₀, mem_equivClass_iff, ← hm, hrel_eq]
            rw [mem_equivClass_iff] at hz
            rwa [eqv.apply_symm_apply]⟩
    have hwfG_X : IsWellFoundedTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) := by
      rw [isWellFoundedTree_iff_no_strictMono_chain]
      rintro ⟨f, hf⟩
      have hpos : ∀ r : ℕ, 1 ≤ (f (r + 1)).val.1 := fun r ↦
        Nat.succ_le_of_lt ((Nat.zero_le (f r).val.1).trans_lt (hf r).1)
      refine (isWellFoundedTree_iff_no_strictMono_chain.mp hwfU_Z)
        ⟨fun r ↦ ψ ⟨f (r + 1), hpos r⟩, fun r ↦ ?_⟩
      exact ⟨Nat.sub_lt_sub_right (hpos r) (hf (r + 1)).1, Set.image_mono (hf (r + 1)).2⟩
    have hCLI_G : IsCLIGroup G :=
      (isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hG).mpr hwfG_X
    have hrG : IsTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) :=
      isTree_groupOrbitTreeRel hG.antitone (CanonCosetSpace G_seq)
    have hnode_shift : ∀ (b : GroupOrbitTree G_seq (CanonCosetSpace G_seq)) (hb : 1 ≤ b.val.1),
        treeNodeRank (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) b ≤
          treeNodeRank (GroupOrbitTreeRel U_seq (OpenSubgroupCosetSpace U G_seq))
            (ψ ⟨b, hb⟩) := by
      intro b
      induction b using hwfG_X.induction with
      | h b ih =>
        intro hb
        rw [treeNodeRank_eq hwfG_X b]
        refine Ordinal.iSup_le fun c ↦ ?_
        have hc_ge : 1 ≤ c.1.val.1 := hb.trans c.2.1.le
        have hrelU : GroupOrbitTreeRel U_seq (OpenSubgroupCosetSpace U G_seq)
            (ψ ⟨b, hb⟩) (ψ ⟨c.1, hc_ge⟩) :=
          ⟨Nat.sub_lt_sub_right hb c.2.1, Set.image_mono c.2.2⟩
        exact Order.succ_le_of_lt
          ((ih c.1 c.2 hc_ge).trans_lt (treeNodeRank_lt_of_rel hwfU_Z hrelU))
    have hlev1 : (⨆ t : treeLevel (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) 1,
        Order.succ (treeNodeRank (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq)) t.1)) ≤
        Ordinal.omega0 * α := by
      refine Ordinal.iSup_le fun t ↦ ?_
      have ht1 : t.1.val.1 = 1 :=
        (treeLength_orbitTreeRel (antitone_groupOrbitSeq hG.antitone (CanonCosetSpace G_seq))
          t.1).symm.trans t.2
      have hb : 1 ≤ t.1.val.1 := ht1.symm.le
      have hleU : Order.succ (treeNodeRank
          (GroupOrbitTreeRel U_seq (OpenSubgroupCosetSpace U G_seq)) (ψ ⟨t.1, hb⟩)) ≤
          treeRank (GroupOrbitTreeRel U_seq (OpenSubgroupCosetSpace U G_seq)) :=
        Order.succ_le_of_lt (treeNodeRank_lt_treeRank hwfU_Z _)
      exact ((Order.succ_le_succ (hnode_shift t.1 hb)).trans hleU).trans
        ((treeRank_groupOrbitTreeRel_le_dgnbRank hU_CLI hU_dgnb
          (X := OpenSubgroupCosetSpace U G_seq)).trans hU_rank)
    have hrank_le : dgnbRank G_seq ≤ Ordinal.omega0 * α + 1 := by
      rw [dgnbRank_def, hrG.treeRank_eq_iSup_level_zero hwfG_X]
      refine Ordinal.iSup_le fun s ↦ ?_
      have hs := hrG.treeNodeRank_le_iSup_level_add hwfG_X s.2 Nat.zero_lt_one
      have h0 : ((1 - 0 - 1 : ℕ) : Ordinal.{u}) = 0 := by simp
      rw [h0, add_zero] at hs
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_succ (hs.trans hlev1)
    refine ⟨hCLI_G, G_seq, hG, ?_⟩
    calc omegaPart (dgnbRank G_seq)
        ≤ omegaPart (Ordinal.omega0 * α + 1) := omegaPart_mono hrank_le
      _ = Ordinal.omega0 * α := by
          rw [omegaPart_add_one, omegaPart_def,
            Ordinal.mul_div_cancel α Ordinal.omega0_ne_zero]

/-- Closed subgroups of non-archimedean $\alpha$-CLI Polish groups are $\alpha$-CLI. -/
theorem IsAlphaCLI.closedSubgroup {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {α : Ordinal.{u}} (h : IsAlphaCLI G α) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    IsAlphaCLI H α := by
  obtain ⟨hCLI, G_seq, hG, hrank⟩ := h
  have hCLI_H : IsCLIGroup H := hCLI.closedSubgroup H hH
  let H_seq : ℕ → OpenSubgroup H :=
    fun n ↦ (G_seq n).comap H.subtype continuous_subtype_val
  have hH_seq : IsDGNB H_seq := hG.comap_subgroup H
  let fiberMap : ∀ m : ℕ, H ⧸ (H_seq m).toSubgroup → G ⧸ (G_seq m).toSubgroup :=
    fun m ↦ Quotient.map' Subtype.val fun x y hrel ↦
      let hmem := QuotientGroup.leftRel_apply.mp hrel
      QuotientGroup.leftRel_apply.mpr hmem
  have hfiber_inj : ∀ m : ℕ, Injective (fiberMap m) := fun m q₁ q₂ heq ↦ by
    obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have heq' : (QuotientGroup.mk (x₁ : G) : G ⧸ (G_seq m).toSubgroup) =
        QuotientGroup.mk (x₂ : G) := heq
    have hmem := QuotientGroup.eq.mp heq'
    exact QuotientGroup.eq.mpr hmem
  let θ : CanonCosetSpace H_seq → CanonCosetSpace G_seq := fun ⟨m, q⟩ ↦ ⟨m, fiberMap m q⟩
  have hθ_inj : Injective θ := fun ⟨m₁, q₁⟩ ⟨m₂, q₂⟩ heq ↦ by
    have hm : m₁ = m₂ := (Sigma.mk.inj_iff.mp heq).1
    subst hm
    exact Sigma.ext rfl (heq_of_eq (hfiber_inj m₁ (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)))
  have hθ_hom : ∀ n : ℕ, IsEquivHom (groupOrbitSeq H_seq (CanonCosetSpace H_seq) n)
      (groupOrbitSeq G_seq (CanonCosetSpace G_seq) n) θ := by
    rintro n ⟨m₁, q₁⟩ ⟨m₂, q₂⟩ hxy
    obtain ⟨u, hu, heq⟩ := groupOrbitSeq_rel.mp hxy
    have hm : m₁ = m₂ := (Sigma.mk.inj_iff.mp heq).1
    subst hm
    obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hq : u • (QuotientGroup.mk x₁ : H ⧸ (H_seq m₁).toSubgroup) = QuotientGroup.mk x₂ :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hmem : ((u * x₁)⁻¹ * x₂ : H) ∈ H_seq m₁ := QuotientGroup.eq.mp hq
    refine groupOrbitSeq_rel.mpr ⟨(u : G), hu, Sigma.ext rfl (heq_of_eq ?_)⟩
    change QuotientGroup.mk ((u : G) * (x₁ : G)) =
      (QuotientGroup.mk (x₂ : G) : G ⧸ (G_seq m₁).toSubgroup)
    exact QuotientGroup.eq.mpr hmem
  refine ⟨hCLI_H, H_seq, hH_seq, ?_⟩
  exact (treeRank_orbitTree_le_of_uniform_hom
    (antitone_groupOrbitSeq hH_seq.antitone _)
    (antitone_groupOrbitSeq hG.antitone _) hθ_inj hθ_hom
    (hCLI.isWellFoundedTree_groupOrbitTreeRel hG)).trans hrank

/-- Closed subgroups of non-archimedean $\mathrm{L}$-$\alpha$-CLI Polish groups are
$\mathrm{L}$-$\alpha$-CLI. -/
theorem IsLAlphaCLI.closedSubgroup {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {α : Ordinal.{u}} (h : IsLAlphaCLI G α) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    IsLAlphaCLI H α := by
  have _ : PolishSpace H := hH.polishSpace
  obtain ⟨U, hU⟩ := (isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI α).mp h
  have _ : PolishSpace U := U.isClosed.polishSpace
  have _ : NonarchimedeanGroup U := inferInstanceAs (NonarchimedeanGroup U.toSubgroup)
  let V : OpenSubgroup H := U.comap H.subtype continuous_subtype_val
  let uHom : U →* G := ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩
  let K : Subgroup U := H.comap uHom
  have hK_CLI : IsAlphaCLI K α := hU.closedSubgroup K (hH.preimage continuous_subtype_val)
  have hvG : Continuous (fun v : V ↦ v.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hkG : Continuous (fun k : K ↦ k.1.1) :=
    continuous_subtype_val.comp continuous_subtype_val
  let e : V ≃ₜ* K :=
    { toFun v := ⟨⟨v.1.1, v.2⟩, v.1.2⟩
      invFun k := ⟨⟨k.1.1, k.2⟩, k.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_mul' _ _ := rfl
      continuous_toFun := (hvG.subtype_mk fun v ↦ v.2).subtype_mk fun v ↦ v.1.2
      continuous_invFun := (hkG.subtype_mk fun k ↦ k.2).subtype_mk fun k ↦ k.1.2 }
  exact (isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI α).mpr
    ⟨V, (isAlphaCLI_iff_of_continuousMulEquiv e α).mpr hK_CLI⟩

/-- Wrapper equipping a $(G / N)$-space $Y$ with the pullback $G$-action along $G \to G / N$. -/
private structure QuotientPullbackSpace (G : Type u) [Group G] (N : Subgroup G) (Y : Type u) :
    Type u where
  val : Y

private instance instTopQuotientPullbackSpace (G : Type u) [Group G] (N : Subgroup G) (Y : Type u)
    [TopologicalSpace Y] : TopologicalSpace (QuotientPullbackSpace G N Y) :=
  TopologicalSpace.induced QuotientPullbackSpace.val ‹TopologicalSpace Y›

private instance instDiscreteQuotientPullbackSpace (G : Type u) [Group G] (N : Subgroup G)
    (Y : Type u) [TopologicalSpace Y] [DiscreteTopology Y] :
    DiscreteTopology (QuotientPullbackSpace G N Y) :=
  DiscreteTopology.of_continuous_injective
    (f := QuotientPullbackSpace.val) continuous_induced_dom fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h

private instance instMulActionQuotientPullbackSpace (G : Type u) [Group G] (N : Subgroup G)
    [N.Normal] (Y : Type u) [MulAction (G ⧸ N) Y] :
    MulAction G (QuotientPullbackSpace G N Y) where
  smul g z := ⟨(QuotientGroup.mk g : G ⧸ N) • z.val⟩
  one_smul z := by
    cases z
    exact congrArg QuotientPullbackSpace.mk (one_smul (G ⧸ N) _)
  mul_smul g₁ g₂ z := by
    cases z
    exact congrArg QuotientPullbackSpace.mk
      (mul_smul (QuotientGroup.mk g₁ : G ⧸ N) (QuotientGroup.mk g₂) _)

private instance instContinuousSMulQuotientPullbackSpace (G : Type u) [Group G]
    [TopologicalSpace G] (N : Subgroup G) [N.Normal] (Y : Type u) [TopologicalSpace Y]
    [DiscreteTopology Y] [MulAction (G ⧸ N) Y] [ContinuousSMul (G ⧸ N) Y] :
    ContinuousSMul G (QuotientPullbackSpace G N Y) where
  continuous_smul :=
    continuous_prod_of_discrete_right.mpr fun z ↦
      continuous_induced_rng.mpr
        (show Continuous (fun g : G ↦ (QuotientGroup.mk g : G ⧸ N) • z.val) from
          QuotientGroup.continuous_mk.smul continuous_const)

/-- Quotients of non-archimedean $\alpha$-CLI Polish groups by closed normal subgroups are
$\alpha$-CLI. -/
theorem IsAlphaCLI.quotientGroup {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {α : Ordinal.{u}} (h : IsAlphaCLI G α) (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) :
    IsAlphaCLI (G ⧸ N) α := by
  obtain ⟨hCLI, G_seq, hG, hrank⟩ := h
  have hCLI_Q : IsCLIGroup (G ⧸ N) := hCLI.quotientGroup N hN
  let Q_seq : ℕ → OpenSubgroup (G ⧸ N) := fun n ↦ N.quotientOpenSubgroup (G_seq n)
  have hQ_seq : IsDGNB Q_seq := hG.map_quotient N
  let Z := QuotientPullbackSpace G N (CanonCosetSpace Q_seq)
  let eqv : CanonCosetSpace Q_seq ≃ Z :=
    { toFun y := ⟨y⟩, invFun z := z.val, left_inv _ := rfl, right_inv := fun ⟨_⟩ ↦ rfl }
  have hred : ∀ n : ℕ, IsEquivReduction (groupOrbitSeq Q_seq (CanonCosetSpace Q_seq) n)
      (groupOrbitSeq G_seq Z n) eqv := by
    intro n x y
    simp only [groupOrbitSeq_rel, eqv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [← OpenSubgroup.mem_toSubgroup, N.toSubgroup_quotientOpenSubgroup] at hq
      obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hq
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, heq⟩
      have hgy : (QuotientGroup.mk g : G ⧸ N) • x = y := congrArg QuotientPullbackSpace.val heq
      refine ⟨QuotientGroup.mk g, ?_, hgy⟩
      rw [← OpenSubgroup.mem_toSubgroup, N.toSubgroup_quotientOpenSubgroup]
      exact Subgroup.mem_map.mpr ⟨g, hg, rfl⟩
  have hwfZ : IsWellFoundedTree (GroupOrbitTreeRel G_seq Z) :=
    hCLI.isWellFoundedTree_groupOrbitTreeRel hG (X := Z)
  have heq_rank : dgnbRank Q_seq = treeRank (GroupOrbitTreeRel G_seq Z) :=
    treeRank_orbitTree_eq_of_bijective_uniform_reduction
      (antitone_groupOrbitSeq hQ_seq.antitone _) (antitone_groupOrbitSeq hG.antitone Z)
      eqv.bijective hred
  refine ⟨hCLI_Q, Q_seq, hQ_seq, ?_⟩
  rw [heq_rank]
  exact (treeRank_groupOrbitTreeRel_le_dgnbRank hCLI hG (X := Z)).trans hrank

/-- Quotients of non-archimedean $\mathrm{L}$-$\alpha$-CLI Polish groups by closed normal subgroups
are $\mathrm{L}$-$\alpha$-CLI. -/
theorem IsLAlphaCLI.quotientGroup {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {α : Ordinal.{u}} (h : IsLAlphaCLI G α) (N : Subgroup G) [N.Normal]
    (hN : IsClosed (N : Set G)) :
    IsLAlphaCLI (G ⧸ N) α := by
  have _ : PolishSpace (G ⧸ N) := polishSpace_quotientGroup_of_isClosed N hN
  obtain ⟨U, hU⟩ := (isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI α).mp h
  have _ : PolishSpace U := U.isClosed.polishSpace
  have _ : NonarchimedeanGroup U := inferInstanceAs (NonarchimedeanGroup U.toSubgroup)
  let Q_U : OpenSubgroup (G ⧸ N) := N.quotientOpenSubgroup U
  let uHom : U →* G := ⟨⟨Subtype.val, rfl⟩, fun _ _ ↦ rfl⟩
  let N_U : Subgroup U := N.comap uHom
  have _ : N_U.Normal :=
    ⟨fun u hu v ↦ by
      change ((v : G) * (u : G) * (v : G)⁻¹) ∈ N
      exact Subgroup.Normal.conj_mem _ hu _⟩
  have hQU_quot : IsAlphaCLI (U ⧸ N_U) α :=
    hU.quotientGroup N_U (hN.preimage continuous_subtype_val)
  let φ : U →* Q_U :=
    { toFun u := ⟨QuotientGroup.mk (u : G), by
        rw [← OpenSubgroup.mem_toSubgroup, N.toSubgroup_quotientOpenSubgroup]
        exact Subgroup.mem_map.mpr ⟨(u : G), u.2, rfl⟩⟩
      map_one' := rfl
      map_mul' _ _ := rfl }
  have hφ_surj : Surjective φ := fun q ↦ by
    have hq : (q : G ⧸ N) ∈ Q_U.toSubgroup := q.2
    rw [N.toSubgroup_quotientOpenSubgroup] at hq
    obtain ⟨g, hg, hgq⟩ := Subgroup.mem_map.mp hq
    exact ⟨⟨g, hg⟩, Subtype.ext hgq⟩
  have hker : N_U = φ.ker := by
    ext u
    change (u : G) ∈ N ↔ φ u = 1
    rw [Subtype.ext_iff]
    change (u : G) ∈ N ↔ (QuotientGroup.mk (u : G) : G ⧸ N) = 1
    rw [QuotientGroup.eq_one_iff]
  let eqv : U ⧸ N_U ≃* Q_U := QuotientGroup.liftEquiv N_U hφ_surj hker
  have hφ_cont : Continuous φ :=
    continuous_induced_rng.mpr (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have heqv_cont : Continuous eqv := by
    rw [(QuotientGroup.isQuotientMap_mk N_U).continuous_iff]
    exact hφ_cont.congr fun u ↦ (QuotientGroup.liftEquiv_mk N_U hφ_surj hker u).symm
  have heqv_open : IsOpenMap eqv := fun O hO ↦ by
    let W : Set U := (QuotientGroup.mk : U → U ⧸ N_U) ⁻¹' O
    have hW_open : IsOpen W := hO.preimage QuotientGroup.continuous_mk
    have himg_G : IsOpen ((QuotientGroup.mk : G → G ⧸ N) '' ((Subtype.val : U → G) '' W)) :=
      QuotientGroup.isOpenMap_coe _ (U.isOpen.isOpenMap_subtype_val W hW_open)
    have hpre_eq : eqv '' O =
        (Subtype.val : Q_U → G ⧸ N) ⁻¹'
          ((QuotientGroup.mk : G → G ⧸ N) '' ((Subtype.val : U → G) '' W)) := by
      ext q
      constructor
      · rintro ⟨x, hxO, rfl⟩
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
        rw [QuotientGroup.liftEquiv_mk]
        exact ⟨(u : G), ⟨u, hxO, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨u, huW, rfl⟩, hq_eq⟩
        refine ⟨QuotientGroup.mk u, huW, ?_⟩
        rw [QuotientGroup.liftEquiv_mk]
        exact Subtype.ext hq_eq
    rw [hpre_eq]
    exact himg_G.preimage continuous_subtype_val
  let eHomeo : U ⧸ N_U ≃ₜ Q_U := eqv.toEquiv.toHomeomorphOfContinuousOpen heqv_cont heqv_open
  let e : U ⧸ N_U ≃ₜ* Q_U :=
    { eHomeo.toEquiv with
      map_mul' := map_mul eqv
      continuous_toFun := eHomeo.continuous
      continuous_invFun := eHomeo.symm.continuous }
  exact (isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI α).mpr
    ⟨Q_U, (isAlphaCLI_iff_of_continuousMulEquiv e α).mp hQU_quot⟩

end Permanence

/-! ### Binary and Countable Product Closure -/

section ProductClosure

universe u v

/-- Binary products of CLI topological groups are CLI. -/
theorem IsCLIGroup.prod {G : Type u} {H : Type v} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsCLIGroup G) (hH : IsCLIGroup H) :
    IsCLIGroup (G × H) := by
  let tG := ‹TopologicalSpace G›
  let tH := ‹TopologicalSpace H›
  obtain ⟨mG, htopG, hleftG, hcompG⟩ := hG
  obtain ⟨mH, htopH, hleftH, hcompH⟩ := hH
  let _ : MetricSpace G := mG
  let _ : MetricSpace H := mH
  have _ : CompleteSpace G := hcompG
  have _ : CompleteSpace H := hcompH
  let mGH : MetricSpace (G × H) := inferInstance
  refine ⟨mGH, ?_, fun x y c ↦ ?_, CompleteSpace.prod⟩
  · change @instTopologicalSpaceProd G H mG.toUniformSpace.toTopologicalSpace
        mH.toUniformSpace.toTopologicalSpace = @instTopologicalSpaceProd G H tG tH
    rw [htopG, htopH]
  · change dist (c * x) (c * y) = dist x y
    simp only [Prod.dist_eq, Prod.fst_mul, Prod.snd_mul]
    rw [hleftG x.1 y.1 c.1, hleftH x.2 y.2 c.2]

/-- Binary products of non-archimedean $\alpha$-CLI Polish groups in the same universe are
$\alpha$-CLI. -/
theorem IsAlphaCLI.prod {G H : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [PolishSpace H] [NonarchimedeanGroup H]
    {α : Ordinal.{u}} (hG_CLI : IsAlphaCLI G α) (hH_CLI : IsAlphaCLI H α) :
    IsAlphaCLI (G × H) α := by
  obtain ⟨hCLI_G, G_seq, hG, hrankG⟩ := hG_CLI
  obtain ⟨hCLI_H, H_seq, hH, hrankH⟩ := hH_CLI
  have hCLI_P : IsCLIGroup (G × H) := hCLI_G.prod hCLI_H
  let P_seq : ℕ → OpenSubgroup (G × H) := fun n ↦ (G_seq n).prod (H_seq n)
  have hP : IsDGNB P_seq := hG.prod hH
  have hwfP := hCLI_P.isWellFoundedTree_groupOrbitTreeRel hP (X := CanonCosetSpace P_seq)
  have hwfG := hCLI_G.isWellFoundedTree_groupOrbitTreeRel hG (X := CanonCosetSpace G_seq)
  have hwfH := hCLI_H.isWellFoundedTree_groupOrbitTreeRel hH (X := CanonCosetSpace H_seq)
  refine ⟨hCLI_P, P_seq, hP, ?_⟩
  rw [dgnbRank_eq_iSup hwfP]
  refine Ordinal.iSup_le fun k ↦ ?_
  let eqv : (G × H) ⧸ (P_seq k).toSubgroup ≃
      (G ⧸ (G_seq k).toSubgroup) × (H ⧸ (H_seq k).toSubgroup) :=
    { toFun q := Quotient.liftOn' q (fun p ↦ (QuotientGroup.mk p.1, QuotientGroup.mk p.2))
        fun p₁ p₂ hrel ↦ by
          obtain ⟨h₁, h₂⟩ := QuotientGroup.leftRel_apply.mp hrel
          exact Prod.ext (QuotientGroup.eq.mpr h₁) (QuotientGroup.eq.mpr h₂)
      invFun q := Quotient.liftOn₂' q.1 q.2 (fun g h ↦ QuotientGroup.mk (g, h))
        fun g₁ h₁ g₂ h₂ hg hh ↦ QuotientGroup.eq.mpr
          ⟨QuotientGroup.leftRel_apply.mp hg, QuotientGroup.leftRel_apply.mp hh⟩
      left_inv q := by obtain ⟨⟨g, h⟩, rfl⟩ := QuotientGroup.mk_surjective q; rfl
      right_inv := fun ⟨q₁, q₂⟩ ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q₂
        rfl }
  have hred : ∀ n : ℕ, IsEquivReduction
      (groupOrbitSeq P_seq ((G × H) ⧸ (P_seq k).toSubgroup) n)
      (prodSetoidSeq (groupOrbitSeq G_seq (G ⧸ (G_seq k).toSubgroup))
        (groupOrbitSeq H_seq (H ⧸ (H_seq k).toSubgroup)) n) eqv := by
    intro n q₁ q₂
    obtain ⟨⟨g₁, h₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨⟨g₂, h₂⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
    simp only [prodSetoidSeq_rel, groupOrbitSeq_rel]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, heq⟩
      obtain ⟨hrelG, hrelH⟩ := QuotientGroup.eq.mp heq
      exact ⟨⟨u, hu, QuotientGroup.eq.mpr hrelG⟩, ⟨v, hv, QuotientGroup.eq.mpr hrelH⟩⟩
    · rintro ⟨⟨u, hu, heqG⟩, ⟨v, hv, heqH⟩⟩
      exact ⟨(u, v), ⟨hu, hv⟩,
        QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp heqG, QuotientGroup.eq.mp heqH⟩⟩
  have hwfGk : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup)) :=
    (isWellFoundedTree_canonCosetSpace_iff G_seq).mp hwfG k
  have hwfHk : IsWellFoundedTree (GroupOrbitTreeRel H_seq (H ⧸ (H_seq k).toSubgroup)) :=
    (isWellFoundedTree_canonCosetSpace_iff H_seq).mp hwfH k
  rw [treeRank_orbitTree_eq_of_bijective_uniform_reduction
      (antitone_groupOrbitSeq hP.antitone _)
      (antitone_prodSetoidSeq (antitone_groupOrbitSeq hG.antitone _)
        (antitone_groupOrbitSeq hH.antitone _))
      eqv.bijective hred,
    treeRank_orbitTreeRel_prod_eq_max
      (antitone_groupOrbitSeq hG.antitone _)
      (antitone_groupOrbitSeq hH.antitone _) hwfGk hwfHk]
  exact max_le
    ((treeRank_groupOrbitTreeRel_le_dgnbRank hCLI_G hG).trans hrankG)
    ((treeRank_groupOrbitTreeRel_le_dgnbRank hCLI_H hH).trans hrankH)

/-- Binary products of non-archimedean $\mathrm{L}$-$\alpha$-CLI Polish groups in the same
universe are $\mathrm{L}$-$\alpha$-CLI. -/
theorem IsLAlphaCLI.prod {G H : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] [Group H] [TopologicalSpace H] [PolishSpace H] [NonarchimedeanGroup H]
    {α : Ordinal.{u}} (hG : IsLAlphaCLI G α) (hH : IsLAlphaCLI H α) :
    IsLAlphaCLI (G × H) α := by
  obtain ⟨U, hU⟩ := (isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI α).mp hG
  obtain ⟨V, hV⟩ := (isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI α).mp hH
  have _ : PolishSpace U := U.isClosed.polishSpace
  have _ : PolishSpace V := V.isClosed.polishSpace
  have _ : NonarchimedeanGroup U := inferInstanceAs (NonarchimedeanGroup U.toSubgroup)
  have _ : NonarchimedeanGroup V := inferInstanceAs (NonarchimedeanGroup V.toSubgroup)
  let e : U × V ≃ₜ* U.prod V :=
    { toFun p := ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
      invFun q := (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_mul' _ _ := rfl
      continuous_toFun := (continuous_subtype_val.prodMap continuous_subtype_val).subtype_mk
        fun p ↦ ⟨p.1.2, p.2.2⟩
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.1).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q ↦ q.2.2) }
  exact (isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI α).mpr
    ⟨U.prod V, (isAlphaCLI_iff_of_continuousMulEquiv e α).mp (hU.prod hV)⟩

/-- Countable products $\prod_{i : \mathbb{N}} G_i$ of non-archimedean $\alpha$-CLI Polish groups
in the same universe are $\alpha$-CLI. -/
theorem IsAlphaCLI.pi_nat {G : ℕ → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, PolishSpace (G i)] [∀ i, NonarchimedeanGroup (G i)] {α : Ordinal.{u}}
    (hG_CLI : ∀ i : ℕ, IsAlphaCLI (G i) α) :
    IsAlphaCLI (∀ i : ℕ, G i) α := by
  by_cases hα0 : α = 0
  · subst hα0
    have _ : ∀ i : ℕ, Subsingleton (G i) :=
      fun i ↦ isAlphaCLI_zero_iff_subsingleton.mp (hG_CLI i)
    exact isAlphaCLI_zero_iff_subsingleton.mpr inferInstance
  · have hα_pos : 0 < α := pos_iff_ne_zero.mpr hα0
    have hlim : Order.IsSuccLimit (Ordinal.omega0 * α) :=
      Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hα_pos
    have hCLI_i : ∀ i : ℕ, IsCLIGroup (G i) := fun i ↦ (hG_CLI i).isCLIGroup
    choose G_seq hG hrank using fun i : ℕ ↦ (hG_CLI i).2
    let P := ∀ i : ℕ, G i
    have hCLI_P : IsCLIGroup P := IsCLIGroup.pi_nat hCLI_i
    let P_seq : ℕ → OpenSubgroup P := piNatOpenSubgroup G_seq
    have hP : IsDGNB P_seq := IsDGNB.pi_nat hG
    have hwfP := hCLI_P.isWellFoundedTree_groupOrbitTreeRel hP (X := CanonCosetSpace P_seq)
    refine ⟨hCLI_P, P_seq, hP, ?_⟩
    rw [dgnbRank_eq_iSup hwfP]
    refine Ordinal.iSup_le fun k ↦ ?_
    let Y : Fin k → Type u := fun j ↦ G j.1 ⧸ (G_seq j.1 k).toSubgroup
    have _ : ∀ j : Fin k, Nonempty (Y j) := fun j ↦ ⟨QuotientGroup.mk 1⟩
    let eqv : P ⧸ (P_seq k).toSubgroup ≃ ∀ j : Fin k, Y j :=
      { toFun q := Quotient.liftOn' q (fun f j ↦ QuotientGroup.mk (f j.1))
          fun f₁ f₂ hrel ↦ funext fun j ↦ QuotientGroup.eq.mpr
            ((mem_piNatOpenSubgroup_iff.mp (QuotientGroup.leftRel_apply.mp hrel)) j.1 j.2)
        invFun y := QuotientGroup.mk (fun i ↦ if hi : i < k then Quotient.out (y ⟨i, hi⟩) else 1)
        left_inv q := by
          obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
          change QuotientGroup.mk (fun i ↦
            if hi : i < k then Quotient.out (QuotientGroup.mk (f i) : Y ⟨i, hi⟩) else 1) =
            QuotientGroup.mk f
          rw [QuotientGroup.eq]
          refine mem_piNatOpenSubgroup_iff.mpr fun i hi ↦ ?_
          change ((if hi' : i < k then Quotient.out (QuotientGroup.mk (f i) : Y ⟨i, hi'⟩) else 1)⁻¹
            * f i) ∈ G_seq i k
          simp only [hi, ↓reduceDIte]
          exact QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk (f i) : Y ⟨i, hi⟩))
        right_inv y := funext fun ⟨i, hi⟩ ↦ by
          change QuotientGroup.mk
            (if h : i < k then Quotient.out (y ⟨i, h⟩) else 1) = y ⟨i, hi⟩
          simp only [hi, ↓reduceDIte]; exact Quotient.out_eq (y ⟨i, hi⟩) }
    let E_kj : ∀ j : Fin k, ℕ → Setoid (Y j) :=
      fun j n ↦ if j.1 < n then groupOrbitSeq (G_seq j.1) (Y j) n else ⊤
    have hE_iff : ∀ (j : Fin k) (n : ℕ) (x y : Y j),
        E_kj j n x y ↔ (j.1 < n → groupOrbitSeq (G_seq j.1) (Y j) n x y) := fun j n x y ↦ by
      by_cases hjn : j.1 < n
      · have heq : E_kj j n = groupOrbitSeq (G_seq j.1) (Y j) n :=
          ite_eq_left_iff.mpr fun h ↦ (h hjn).elim
        rw [heq]
        exact ⟨fun h _ ↦ h, fun h ↦ h hjn⟩
      · have heq : E_kj j n = ⊤ := ite_eq_right_iff.mpr fun h ↦ (hjn h).elim
        rw [heq]
        exact ⟨fun _ hlt ↦ (hjn hlt).elim, fun _ ↦ trivial⟩
    have hE_anti : ∀ j : Fin k, Antitone (E_kj j) := fun j m n hmn x y hxy ↦
      (hE_iff j m x y).mpr fun hjm ↦
        antitone_groupOrbitSeq (hG j.1).antitone (Y j) hmn
          ((hE_iff j n x y).mp hxy (hjm.trans_le hmn))
    have hred : ∀ n : ℕ, IsEquivReduction (groupOrbitSeq P_seq (P ⧸ (P_seq k).toSubgroup) n)
        (dfinPiSetoidSeq E_kj n) eqv := by
      intro n q₁ q₂
      obtain ⟨f₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨f₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      simp only [dfinPiSetoidSeq_rel, groupOrbitSeq_rel]
      constructor
      · rintro ⟨u, hu, heq⟩ j
        refine (hE_iff j n (QuotientGroup.mk (f₁ j.1))
          (QuotientGroup.mk (f₂ j.1))).mpr fun hjn ↦ ?_
        have hrelP : (u j.1 * f₁ j.1)⁻¹ * f₂ j.1 ∈ (G_seq j.1 k).toSubgroup :=
          mem_piNatOpenSubgroup_iff.mp (QuotientGroup.eq.mp heq) j.1 j.2
        have hsmul_j : u j.1 • (QuotientGroup.mk (f₁ j.1) : Y j) = QuotientGroup.mk (f₂ j.1) :=
          QuotientGroup.eq.mpr hrelP
        exact groupOrbitSeq_rel.mpr ⟨u j.1, mem_piNatOpenSubgroup_iff.mp hu j.1 hjn, hsmul_j⟩
      · intro hall
        have hex_coord : ∀ j : Fin k,
            ∃ u : G j.1, (j.1 < n → u ∈ G_seq j.1 n) ∧
              u • (QuotientGroup.mk (f₁ j.1) : Y j) = QuotientGroup.mk (f₂ j.1) := fun j ↦ by
          by_cases hjn : j.1 < n
          · obtain ⟨u, hu, heq⟩ :=
              groupOrbitSeq_rel.mp ((hE_iff j n _ _).mp (hall j) hjn)
            exact ⟨u, fun _ ↦ hu, heq⟩
          · refine ⟨f₂ j.1 * (f₁ j.1)⁻¹, fun hlt ↦ (hjn hlt).elim, ?_⟩
            change QuotientGroup.mk (f₂ j.1 * (f₁ j.1)⁻¹ * f₁ j.1) = QuotientGroup.mk (f₂ j.1)
            simp
        choose u_j hu_mem hu_act using hex_coord
        let u : P := fun i ↦ if hi : i < k then u_j ⟨i, hi⟩ else 1
        have huP : u ∈ P_seq n := mem_piNatOpenSubgroup_iff.mpr fun i hin ↦ by
          change (if hi : i < k then u_j ⟨i, hi⟩ else 1) ∈ G_seq i n
          split_ifs with hik
          · exact hu_mem ⟨i, hik⟩ hin
          · exact (G_seq i n).one_mem
        refine ⟨u, huP, QuotientGroup.eq.mpr (mem_piNatOpenSubgroup_iff.mpr fun i hik ↦ ?_)⟩
        have hact : ((u_j ⟨i, hik⟩ * f₁ i)⁻¹ * f₂ i) ∈ G_seq i k :=
          QuotientGroup.eq.mp (hu_act ⟨i, hik⟩)
        change ((if hi : i < k then u_j ⟨i, hi⟩ else 1) * f₁ i)⁻¹ * f₂ i ∈ G_seq i k
        simp only [hik, ↓reduceDIte]
        exact hact
    have hE_wf_rank : ∀ j : Fin k, IsWellFoundedTree (OrbitTreeRel (E := E_kj j)) ∧
        treeRank (OrbitTreeRel (E := E_kj j)) ≤ Ordinal.omega0 * α := fun j ↦ by
      let Fj := groupOrbitSeq (G_seq j.1) (Y j)
      have hwfF : IsWellFoundedTree (GroupOrbitTreeRel (G_seq j.1) (Y j)) :=
        (hCLI_i j.1).isWellFoundedTree_groupOrbitTreeRel (hG j.1) (X := Y j)
      have hrankF_le : treeRank (GroupOrbitTreeRel (G_seq j.1) (Y j)) ≤ Ordinal.omega0 * α :=
        (treeRank_groupOrbitTreeRel_le_dgnbRank (hCLI_i j.1) (hG j.1)).trans (hrank j.1)
      have hrankF_lt : treeRank (GroupOrbitTreeRel (G_seq j.1) (Y j)) < Ordinal.omega0 * α :=
        treeRank_groupOrbitTreeRel_quotient_lt_of_isSuccLimit (hG j.1).zero_eq_top
          (G_seq j.1 k).toSubgroup hwfF hlim hrankF_le
      let ψ : { b : OrbitTree (E_kj j) // j.1 + 1 ≤ b.val.1 } → OrbitTree Fj :=
        fun ⟨b, hb⟩ ↦
          ⟨b.val, by
            have hlt_b : j.1 < b.val.1 := hb
            have heq_setoid : E_kj j b.val.1 = Fj b.val.1 := by
              change (if j.1 < b.val.1 then Fj b.val.1 else ⊤) = Fj b.val.1
              simp [hlt_b]
            exact heq_setoid ▸ b.2⟩
      have hwfE : IsWellFoundedTree (OrbitTreeRel (E := E_kj j)) := by
        rw [isWellFoundedTree_iff_no_strictMono_chain]
        rintro ⟨f, hf⟩
        have hf_mono : StrictMono (fun r ↦ (f r).val.1) :=
          strictMono_nat_of_lt_succ fun r ↦ (hf r).1
        have hge : ∀ r : ℕ, j.1 + 1 ≤ (f ((j.1 + 1) + r)).val.1 := fun r ↦
          (Nat.le_add_right (j.1 + 1) r).trans (hf_mono.id_le ((j.1 + 1) + r))
        exact (isWellFoundedTree_iff_no_strictMono_chain.mp hwfF)
          ⟨fun r ↦ ψ ⟨f ((j.1 + 1) + r), hge r⟩, fun r ↦ hf ((j.1 + 1) + r)⟩
      refine ⟨hwfE, ?_⟩
      have hrE : IsTree (OrbitTreeRel (E := E_kj j)) := isTree_orbitTreeRel (hE_anti j)
      have hnode_tail : ∀ (b : OrbitTree (E_kj j)) (hb : j.1 + 1 ≤ b.val.1),
          treeNodeRank OrbitTreeRel b ≤ treeNodeRank OrbitTreeRel (ψ ⟨b, hb⟩) := by
        intro b
        induction b using hwfE.induction with
        | h b ih =>
          intro hb
          rw [treeNodeRank_eq hwfE b]
          refine Ordinal.iSup_le fun c ↦ ?_
          have hc_ge : j.1 + 1 ≤ c.1.val.1 := hb.trans c.2.1.le
          have hrelF : OrbitTreeRel (ψ ⟨b, hb⟩) (ψ ⟨c.1, hc_ge⟩) := c.2
          exact Order.succ_le_of_lt
            ((ih c.1 c.2 hc_ge).trans_lt (treeNodeRank_lt_of_rel hwfF hrelF))
      let S : Ordinal.{u} := ⨆ t : treeLevel (OrbitTreeRel (E := E_kj j)) (j.1 + 1),
        Order.succ (treeNodeRank OrbitTreeRel t.1)
      have hS_le : S ≤ treeRank (GroupOrbitTreeRel (G_seq j.1) (Y j)) := by
        refine Ordinal.iSup_le fun t ↦ ?_
        have hlen : t.1.val.1 = j.1 + 1 :=
          (treeLength_orbitTreeRel (hE_anti j) t.1).symm.trans t.2
        have hb : j.1 + 1 ≤ t.1.val.1 := hlen.symm.le
        exact (Order.succ_le_succ (hnode_tail t.1 hb)).trans
          (Order.succ_le_of_lt (treeNodeRank_lt_treeRank hwfF _))
      have hS_add_lt : S + ((j.1 + 1 : ℕ) : Ordinal.{u}) < Ordinal.omega0 * α :=
        add_natCast_lt_of_isSuccLimit hlim (hS_le.trans_lt hrankF_lt) (j.1 + 1)
      rw [hrE.treeRank_eq_iSup_level_zero hwfE]
      refine Ordinal.iSup_le fun s ↦ ?_
      have hs_le := hrE.treeNodeRank_le_iSup_level_add hwfE s.2 (Nat.succ_pos j.1)
      have hsub_eq : j.1 + 1 - 0 - 1 = j.1 := by omega
      rw [hsub_eq] at hs_le
      have hsucc_le : Order.succ (treeNodeRank OrbitTreeRel s.1) ≤
          S + ((j.1 + 1 : ℕ) : Ordinal.{u}) := by
        calc Order.succ (treeNodeRank OrbitTreeRel s.1)
            ≤ Order.succ (S + (j.1 : Ordinal.{u})) := Order.succ_le_succ hs_le
          _ = S + (j.1 : Ordinal.{u}) + 1 := Order.succ_eq_add_one _
          _ = S + ((j.1 + 1 : ℕ) : Ordinal.{u}) := by
              rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add]
      exact hsucc_le.trans hS_add_lt.le
    obtain ⟨_, hrank_dfin⟩ :=
      isWellFoundedTree_and_treeRank_dfinPiSetoidSeq hE_anti fun j ↦ (hE_wf_rank j).1
    rw [treeRank_orbitTree_eq_of_bijective_uniform_reduction
        (antitone_groupOrbitSeq hP.antitone _) (antitone_dfinPiSetoidSeq hE_anti)
        eqv.bijective hred,
      hrank_dfin]
    exact Finset.sup_le fun j _ ↦ (hE_wf_rank j).2

end ProductClosure

end Papers.arxiv_2605_24379
