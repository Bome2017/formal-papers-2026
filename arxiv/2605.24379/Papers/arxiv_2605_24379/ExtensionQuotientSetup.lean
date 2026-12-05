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

public import Papers.arxiv_2605_24379.HierarchyPermanence

/-!
# Quotient Basis Setup, Orbit Quotients, and Stabilization Jump Sequences

This module formalizes the quotient-basis, orbit-quotient, and stabilization-index preliminaries
for Section 6 of Ding–Wang in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2605_24379.quotientComapContinuousMulEquiv`,
  `Papers.arxiv_2605_24379.dgnbRank_shift_le`,
  `Papers.arxiv_2605_24379.dgnbRank_quotientOpenSubgroup_shift_le`: open-subgroup isomorphism
  $H / (H \cap N) \simeq_{\mathrm{t}}^* HN / N$ and shifted quotient rank bound.
- `Papers.arxiv_2605_24379.OrbitQuotient`,
  `Papers.arxiv_2605_24379.biUnion_orbit_quotientMap`,
  `Papers.arxiv_2605_24379.image_orbitQuotient_mk_orbit`: discrete Polish quotient
  $(H / K)$-space $Y / K$ with continuous action and orbit saturation formulas.
- `Papers.arxiv_2605_24379.stabilizerQuotientIndex`,
  `Papers.arxiv_2605_24379.qSeq`: stabilization index $s(x, \mathcal{G}, N)$ and strictly
  increasing jump sequence $(q_{x, n})_{n \in \mathbb{N}}$.

## Source correspondence

- `manuV1.tex`, Section 6 (lines 1145–1307): Proposition 6.1,
  Proposition 6.2, Definition 6.3, Lemma 6.4, and Lemma 6.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_24379

open Cardinal Filter Function Order Ordinal Set Topology
open scoped Pointwise

/-! ### 1. Open-Subgroup Quotient Isomorphism and Shifted Quotient Rank (Proposition 6.1) -/

section QuotientOpenSubgroup

universe u

/-- Shifted decreasing open-subgroup sequence $(G_{k + m} \cap G_k)_{m \in \mathbb{N}}$ on the
open subgroup $G_k$. -/
def shiftOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G)
    (k : ℕ) : ℕ → OpenSubgroup (G_seq k) :=
  fun m ↦ (G_seq (k + m)).comap (G_seq k).toSubgroup.subtype continuous_subtype_val

/-- Definitional unfolding of `shiftOpenSubgroup`. -/
theorem shiftOpenSubgroup_def {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (k m : ℕ) :
    shiftOpenSubgroup G_seq k m =
      (G_seq (k + m)).comap (G_seq k).toSubgroup.subtype continuous_subtype_val := by
  rfl

/-- Membership characterization for `shiftOpenSubgroup`. -/
@[simp, grind =]
theorem mem_shiftOpenSubgroup_iff {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} {k m : ℕ} {u : G_seq k} :
    u ∈ shiftOpenSubgroup G_seq k m ↔ (u : G) ∈ G_seq (k + m) := by
  rfl

/-- Underlying subgroup of `shiftOpenSubgroup G_seq k m`. -/
theorem toSubgroup_shiftOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (k m : ℕ) :
    (shiftOpenSubgroup G_seq k m).toSubgroup =
      (G_seq (k + m)).toSubgroup.comap (G_seq k).toSubgroup.subtype := by
  rfl

/-- Shifting an `IsDGNB` sequence yields an `IsDGNB` on the open subgroup `G_seq k`. -/
theorem isDGNB_shiftOpenSubgroup {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (k : ℕ) :
    IsDGNB (shiftOpenSubgroup G_seq k) := by
  rw [show shiftOpenSubgroup G_seq k = fun m ↦ (G_seq (k + m)).comap
      (G_seq k).toSubgroup.subtype continuous_subtype_val from
    funext (shiftOpenSubgroup_def G_seq k)]
  exact hG.shift k

/-- Induced `IsDGNB` sequence $(G_n \cap N)_{n \in \mathbb{N}}$ on a subgroup $N \le G$. -/
def subgroupDGNB {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G)
    (N : Subgroup G) : ℕ → OpenSubgroup N :=
  fun n ↦ (G_seq n).comap N.subtype continuous_subtype_val

/-- Definitional unfolding of `subgroupDGNB`. -/
theorem subgroupDGNB_def {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G)
    (N : Subgroup G) (n : ℕ) :
    subgroupDGNB G_seq N n = (G_seq n).comap N.subtype continuous_subtype_val := by
  rfl

/-- Membership characterization for `subgroupDGNB`. -/
@[simp, grind =]
theorem mem_subgroupDGNB_iff {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} {N : Subgroup G} {n : ℕ} {u : N} :
    u ∈ subgroupDGNB G_seq N n ↔ (u : G) ∈ G_seq n := by
  rfl

/-- `subgroupDGNB G_seq N` is an `IsDGNB` on `N`. -/
theorem isDGNB_subgroupDGNB {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) :
    IsDGNB (subgroupDGNB G_seq N) := by
  rw [show subgroupDGNB G_seq N = fun n ↦ (G_seq n).comap N.subtype continuous_subtype_val from
      funext (subgroupDGNB_def G_seq N)]
  exact hG.comap_subgroup N

/-- Projected `IsDGNB` sequence $(\pi_0(G_n))_{n \in \mathbb{N}}$ on $G / N$. -/
def quotientDGNB {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) [N.Normal] : ℕ → OpenSubgroup (G ⧸ N) :=
  fun n ↦ N.quotientOpenSubgroup (G_seq n)

/-- Definitional unfolding of `quotientDGNB`. -/
theorem quotientDGNB_def {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    quotientDGNB G_seq N n = N.quotientOpenSubgroup (G_seq n) := by
  rfl

/-- `quotientDGNB G_seq N` is an `IsDGNB` on `G ⧸ N`. -/
theorem isDGNB_quotientDGNB {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal] :
    IsDGNB (quotientDGNB G_seq N) := by
  rw [show quotientDGNB G_seq N = fun n ↦ N.quotientOpenSubgroup (G_seq n) from
      funext (quotientDGNB_def G_seq N)]
  exact hG.map_quotient N

/-- Projected `IsDGNB` sequence $(\pi_k(G_{k + m}))_{m \in \mathbb{N}}$ on $G_k / N_k$. -/
def shiftedQuotientDGNB {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) [N.Normal] (k : ℕ) :
    ℕ → OpenSubgroup ((G_seq k) ⧸ (N.comap (G_seq k).toSubgroup.subtype)) :=
  fun m ↦ (N.comap (G_seq k).toSubgroup.subtype).quotientOpenSubgroup
    (shiftOpenSubgroup G_seq k m)

/-- Definitional unfolding of `shiftedQuotientDGNB`. -/
theorem shiftedQuotientDGNB_def {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) [N.Normal] (k m : ℕ) :
    shiftedQuotientDGNB G_seq N k m =
      (N.comap (G_seq k).toSubgroup.subtype).quotientOpenSubgroup
        (shiftOpenSubgroup G_seq k m) := by
  rfl

/-- `shiftedQuotientDGNB G_seq N k` is an `IsDGNB` on `G_seq k ⧸ (N.comap (G_seq k).subtype)`. -/
theorem isDGNB_shiftedQuotientDGNB {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] (k : ℕ) :
    IsDGNB (shiftedQuotientDGNB G_seq N k) := by
  have _ : IsTopologicalGroup (G_seq k) :=
    inferInstanceAs (IsTopologicalGroup (G_seq k).toSubgroup)
  rw [show shiftedQuotientDGNB G_seq N k = fun m ↦
      (N.comap (G_seq k).toSubgroup.subtype).quotientOpenSubgroup (shiftOpenSubgroup G_seq k m)
      from funext (shiftedQuotientDGNB_def G_seq N k)]
  exact (isDGNB_shiftOpenSubgroup hG k).map_quotient (N.comap (G_seq k).toSubgroup.subtype)

private def quotientComapHom {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (H : OpenSubgroup G) :
    H →* N.quotientOpenSubgroup H where
  toFun u := ⟨QuotientGroup.mk (u : G), by
    rw [← OpenSubgroup.mem_toSubgroup, N.toSubgroup_quotientOpenSubgroup]
    exact Subgroup.mem_map.mpr ⟨(u : G), u.2, rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem quotientComapHom_surjective {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (H : OpenSubgroup G) :
    Surjective (quotientComapHom N H) := fun q ↦ by
  have hq : (q : G ⧸ N) ∈ (N.quotientOpenSubgroup H).toSubgroup := q.2
  rw [N.toSubgroup_quotientOpenSubgroup] at hq
  obtain ⟨g, hg, hgq⟩ := Subgroup.mem_map.mp hq
  exact ⟨⟨g, hg⟩, Subtype.ext hgq⟩

private theorem quotientComapHom_ker {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (H : OpenSubgroup G) :
    N.comap H.toSubgroup.subtype = (quotientComapHom N H).ker := by
  ext u
  change (u : G) ∈ N ↔ quotientComapHom N H u = 1
  rw [Subtype.ext_iff]
  change (u : G) ∈ N ↔ (QuotientGroup.mk (u : G) : G ⧸ N) = 1
  rw [QuotientGroup.eq_one_iff]

private noncomputable def quotientComapMulEquiv {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (H : OpenSubgroup G) :
    H ⧸ (N.comap H.toSubgroup.subtype) ≃* N.quotientOpenSubgroup H :=
  QuotientGroup.liftEquiv (N.comap H.toSubgroup.subtype)
    (quotientComapHom_surjective N H) (quotientComapHom_ker N H)

/-- For a normal subgroup $N \triangleleft G$ and an open subgroup $H \le G$, the canonical
map $H / (H \cap N) \to HN / N$ is a topological group isomorphism. -/
noncomputable def quotientComapContinuousMulEquiv {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (H : OpenSubgroup G) :
    H ⧸ (N.comap H.toSubgroup.subtype) ≃ₜ* N.quotientOpenSubgroup H := by
  let Q_H := N.quotientOpenSubgroup H
  let N_H := N.comap H.toSubgroup.subtype
  let eqv := quotientComapMulEquiv N H
  have hφ_cont : Continuous (quotientComapHom N H) :=
    continuous_induced_rng.mpr (QuotientGroup.continuous_mk.comp continuous_subtype_val)
  have heqv_cont : Continuous eqv := by
    rw [(QuotientGroup.isQuotientMap_mk N_H).continuous_iff]
    exact hφ_cont.congr fun u ↦ (QuotientGroup.liftEquiv_mk N_H
      (quotientComapHom_surjective N H) (quotientComapHom_ker N H) u).symm
  have heqv_open : IsOpenMap eqv := fun O hO ↦ by
    let W : Set H := (QuotientGroup.mk : H → H ⧸ N_H) ⁻¹' O
    have hW_open : IsOpen W := hO.preimage QuotientGroup.continuous_mk
    have himg_G : IsOpen ((QuotientGroup.mk : G → G ⧸ N) '' ((Subtype.val : H → G) '' W)) :=
      QuotientGroup.isOpenMap_coe _ (H.isOpen.isOpenMap_subtype_val W hW_open)
    have hpre_eq : eqv '' O =
        (Subtype.val : Q_H → G ⧸ N) ⁻¹'
          ((QuotientGroup.mk : G → G ⧸ N) '' ((Subtype.val : H → G) '' W)) := by
      ext q
      constructor
      · rintro ⟨x, hxO, rfl⟩
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
        change ((eqv (QuotientGroup.mk u) : Q_H) : G ⧸ N) ∈
          (QuotientGroup.mk : G → G ⧸ N) '' ((Subtype.val : H → G) '' W)
        rw [show eqv (QuotientGroup.mk u) = quotientComapHom N H u from
          QuotientGroup.liftEquiv_mk N_H (quotientComapHom_surjective N H)
            (quotientComapHom_ker N H) u]
        exact ⟨(u : G), ⟨u, hxO, rfl⟩, rfl⟩
      · rintro ⟨g, ⟨u, huW, rfl⟩, hq_eq⟩
        refine ⟨QuotientGroup.mk u, huW, ?_⟩
        rw [show eqv (QuotientGroup.mk u) = quotientComapHom N H u from
          QuotientGroup.liftEquiv_mk N_H (quotientComapHom_surjective N H)
            (quotientComapHom_ker N H) u]
        exact Subtype.ext hq_eq
    rw [hpre_eq]
    exact himg_G.preimage continuous_subtype_val
  let eHomeo : H ⧸ N_H ≃ₜ Q_H := eqv.toEquiv.toHomeomorphOfContinuousOpen heqv_cont heqv_open
  exact
    { eHomeo.toEquiv with
      map_mul' := map_mul eqv
      continuous_toFun := eHomeo.continuous
      continuous_invFun := eHomeo.symm.continuous }

/-- Action of `quotientComapContinuousMulEquiv` on coset representatives. -/
@[grind =]
theorem coe_quotientComapContinuousMulEquiv_mk {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (H : OpenSubgroup G) (h : H) :
    ((quotientComapContinuousMulEquiv N H (QuotientGroup.mk h) :
      N.quotientOpenSubgroup H) : G ⧸ N) = QuotientGroup.mk (h : G) := by
  change ((quotientComapMulEquiv N H (QuotientGroup.mk h) : N.quotientOpenSubgroup H) : G ⧸ N) = _
  rw [quotientComapMulEquiv, QuotientGroup.liftEquiv_mk]
  rfl

/-- Inverse of `quotientComapContinuousMulEquiv` on a coset representative in `H`. -/
@[grind =]
theorem quotientComapContinuousMulEquiv_symm_mk {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (H : OpenSubgroup G) (h : H)
    (hh : (QuotientGroup.mk (h : G) : G ⧸ N) ∈ N.quotientOpenSubgroup H) :
    (quotientComapContinuousMulEquiv N H).symm ⟨QuotientGroup.mk (h : G), hh⟩ =
      QuotientGroup.mk h := by
  refine (quotientComapContinuousMulEquiv N H).injective ?_
  rw [(quotientComapContinuousMulEquiv N H).apply_symm_apply]
  exact Subtype.ext (coe_quotientComapContinuousMulEquiv_mk N H h).symm

/-- Shifting an `IsDGNB` sequence to an open subgroup $G_k$ does not increase `dgnbRank`. -/
theorem dgnbRank_shift_le {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (k : ℕ) :
    dgnbRank (shiftOpenSubgroup G_seq k) ≤ dgnbRank G_seq := by
  let U : OpenSubgroup G := G_seq k
  have _ : PolishSpace U := U.isClosed.polishSpace
  have _ : NonarchimedeanGroup U := inferInstanceAs (NonarchimedeanGroup U.toSubgroup)
  let U_seq : ℕ → OpenSubgroup U := shiftOpenSubgroup G_seq k
  have hU_dgnb : IsDGNB U_seq := isDGNB_shiftOpenSubgroup hG k
  by_cases hwfG : IsWellFoundedTree (GroupOrbitTreeRel G_seq (CanonCosetSpace G_seq))
  · have hrU : IsTree (GroupOrbitTreeRel U_seq (CanonCosetSpace U_seq)) :=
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
    have hwfU : IsWellFoundedTree (GroupOrbitTreeRel U_seq (CanonCosetSpace U_seq)) :=
      hφ_ord.isWellFoundedTree hwfG
    rw [dgnbRank_def, hrU.treeRank_eq_iSup_level_zero hwfU]
    refine Ordinal.iSup_le fun s ↦ ?_
    have hnode_le : treeNodeRank (GroupOrbitTreeRel U_seq _) s.1 ≤
        treeNodeRank (GroupOrbitTreeRel G_seq _) (φ s.1) :=
      treeNodeRank_le_of_orderPreserving hφ_ord hwfG s.1
    exact Order.succ_le_of_lt (hnode_le.trans_lt (treeNodeRank_lt_treeRank hwfG (φ s.1)))
  · have hnot_wfU : ¬ IsWellFoundedTree (GroupOrbitTreeRel U_seq (CanonCosetSpace U_seq)) := by
      intro hwfU
      have hCLI_U : IsCLIGroup U :=
        (isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hU_dgnb).mpr hwfU
      have hα_U : IsAlphaCLI U (Order.succ (dgnbRank U_seq / Ordinal.omega0)) :=
        ⟨hCLI_U, U_seq, hU_dgnb, (Ordinal.lt_mul_succ_div _ Ordinal.omega0_ne_zero).le⟩
      have hL : IsLAlphaCLI G (Order.succ (dgnbRank U_seq / Ordinal.omega0)) :=
        (isLAlphaCLI_iff_exists_openSubgroup_isAlphaCLI _).mpr ⟨U, hα_U⟩
      exact hwfG ((isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hG).mp hL.isCLIGroup)
    rw [dgnbRank_def, treeRank_def, relRank_of_not_wellFounded hnot_wfU]
    exact bot_le

/-- For any `IsDGNB` sequence $G_{\mathrm{seq}}$ and closed normal subgroup
$N \triangleleft G$, the projected shifted quotient sequence $\pi_k(\mathcal{G}_k)$ on
$G_k / N_k$ satisfies $\rho(\pi_k(\mathcal{G}_k)) \le \rho(\pi(\mathcal{G}))$. -/
theorem dgnbRank_quotientOpenSubgroup_shift_le {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) (k : ℕ) :
    dgnbRank (shiftedQuotientDGNB G_seq N k) ≤ dgnbRank (quotientDGNB G_seq N) := by
  let Q_seq := quotientDGNB G_seq N
  have hQ_dgnb : IsDGNB Q_seq := isDGNB_quotientDGNB hG N
  have _ : PolishSpace (G ⧸ N) := polishSpace_quotientGroup_of_isClosed N hN
  let e : (G_seq k) ⧸ (N.comap (G_seq k).toSubgroup.subtype) ≃ₜ* Q_seq k :=
    quotientComapContinuousMulEquiv N (G_seq k)
  let S_seq := shiftOpenSubgroup Q_seq k
  have h_comap : (fun m ↦ (S_seq m).comap e.toMonoidHom e.continuous) =
      shiftedQuotientDGNB G_seq N k := by
    funext m
    ext q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    change ((quotientComapContinuousMulEquiv N (G_seq k) (QuotientGroup.mk u) :
        Q_seq k) : G ⧸ N) ∈ quotientDGNB G_seq N (k + m) ↔
      QuotientGroup.mk u ∈ shiftedQuotientDGNB G_seq N k m
    rw [coe_quotientComapContinuousMulEquiv_mk N (G_seq k) u, shiftedQuotientDGNB_def,
      quotientDGNB_def, ← OpenSubgroup.mem_toSubgroup, ← OpenSubgroup.mem_toSubgroup,
      N.toSubgroup_quotientOpenSubgroup,
      (N.comap (G_seq k).toSubgroup.subtype).toSubgroup_quotientOpenSubgroup,
      Subgroup.mem_map, Subgroup.mem_map]
    constructor
    · rintro ⟨g, hg, hgq⟩
      have hgk : g ∈ G_seq k := hG.antitone (Nat.le_add_right k m) hg
      refine ⟨⟨g, hgk⟩, hg, QuotientGroup.eq.mpr ?_⟩
      change ((⟨g, hgk⟩⁻¹ * u : G_seq k) : G) ∈ N
      exact QuotientGroup.eq.mp hgq
    · rintro ⟨⟨g, _⟩, hg, hgu⟩
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq] at hgu
      exact ⟨g, hg, QuotientGroup.eq.mpr hgu⟩
  have h_eq : dgnbRank (shiftedQuotientDGNB G_seq N k) = dgnbRank S_seq := by
    have hlift := lift_dgnbRank_eq_of_continuousMulEquiv e.symm S_seq
    have he_eq : (fun m ↦ (S_seq m).comap e.symm.symm.toMonoidHom e.symm.symm.continuous) =
        shiftedQuotientDGNB G_seq N k := by
      simpa only [ContinuousMulEquiv.symm_symm] using h_comap
    rw [he_eq] at hlift
    simpa only [Ordinal.lift_id] using hlift.symm
  rw [h_eq]
  exact dgnbRank_shift_le hQ_dgnb k

end QuotientOpenSubgroup

/-! ### 2. Quotient Action on Orbit Space `OrbitQuotient` (Proposition 6.2) -/

section OrbitQuotient

universe u v

/-- Diamond-free wrapper for the $K$-orbit quotient $Y / K$ of a $H$-space $Y$ by a subgroup
$K \le H$, carrying the discrete topology and the induced quotient action of $H / K$. -/
@[ext]
structure OrbitQuotient {H : Type u} [Group H] (K : Subgroup H) (Y : Type v)
    [MulAction H Y] : Type v where
  mk' ::
  /-- Underlying equivalence class in `Quotient (MulAction.orbitRel K Y)`. -/
  val : Quotient (MulAction.orbitRel K Y)

/-- Canonical quotient projection $y \mapsto [y]_K$ into `OrbitQuotient K Y`. -/
def OrbitQuotient.mk {H : Type u} [Group H] (K : Subgroup H) {Y : Type v} [MulAction H Y]
    (y : Y) : OrbitQuotient K Y :=
  ⟨Quotient.mk (MulAction.orbitRel K Y) y⟩

/-- Definitional unfolding of `OrbitQuotient.mk`. -/
theorem OrbitQuotient.mk_def {H : Type u} [Group H] (K : Subgroup H) {Y : Type v} [MulAction H Y]
    (y : Y) : OrbitQuotient.mk K y = ⟨Quotient.mk (MulAction.orbitRel K Y) y⟩ := by
  rfl

/-- Surjectivity of `OrbitQuotient.mk`. -/
theorem OrbitQuotient.mk_surjective {H : Type u} [Group H] (K : Subgroup H) {Y : Type v}
    [MulAction H Y] : Function.Surjective (OrbitQuotient.mk K (Y := Y)) := fun q ↦ by
  obtain ⟨y, hy⟩ := Quotient.exists_rep q.val
  exact ⟨y, OrbitQuotient.ext hy⟩

/-- Equality characterization for `OrbitQuotient.mk` in terms of `MulAction.orbit`. -/
theorem OrbitQuotient.mk_eq_iff_mem_orbit {H : Type u} [Group H] {K : Subgroup H} {Y : Type v}
    [MulAction H Y] {y₁ y₂ : Y} :
    OrbitQuotient.mk K y₁ = OrbitQuotient.mk K y₂ ↔ y₁ ∈ MulAction.orbit (K : Type u) y₂ := by
  rw [OrbitQuotient.mk_def, OrbitQuotient.mk_def, OrbitQuotient.mk'.injEq, Quotient.eq]
  exact Iff.rfl

/-- Equality characterization for `OrbitQuotient.mk` via subgroup elements. -/
@[simp, grind =]
theorem OrbitQuotient.mk_eq_iff {H : Type u} [Group H] {K : Subgroup H} {Y : Type v}
    [MulAction H Y] {y₁ y₂ : Y} :
    OrbitQuotient.mk K y₁ = OrbitQuotient.mk K y₂ ↔ ∃ k ∈ K, k • y₁ = y₂ := by
  rw [OrbitQuotient.mk_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(k⁻¹ : K), K.inv_mem k.2, ?_⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨⟨k⁻¹, K.inv_mem hk⟩, ?_⟩⟩
  · change ((k : K)⁻¹ : K) • y₁ = y₂
    rw [← hk]
    exact inv_smul_smul k y₂
  · change (k⁻¹ : H) • y₂ = y₁
    rw [← h, inv_smul_smul]

/-- Underlying $K$-orbit subset in $Y$ represented by an element of `OrbitQuotient K Y`. -/
def OrbitQuotient.carrier {H : Type u} [Group H] {K : Subgroup H} {Y : Type v} [MulAction H Y]
    (q : OrbitQuotient K Y) : Set Y :=
  { y : Y | OrbitQuotient.mk K y = q }

/-- Membership characterization for `OrbitQuotient.carrier`. -/
@[simp, grind =]
theorem OrbitQuotient.mem_carrier_iff {H : Type u} [Group H] {K : Subgroup H} {Y : Type v}
    [MulAction H Y] {q : OrbitQuotient K Y} {y : Y} :
    y ∈ q.carrier ↔ OrbitQuotient.mk K y = q := by
  rfl

/-- The carrier of `[y]_K` is `MulAction.orbit K y`. -/
@[simp, grind =]
theorem OrbitQuotient.carrier_mk {H : Type u} [Group H] (K : Subgroup H) {Y : Type v}
    [MulAction H Y] (y : Y) :
    (OrbitQuotient.mk K y).carrier = MulAction.orbit (K : Type u) y := by
  ext z
  exact OrbitQuotient.mk_eq_iff_mem_orbit

/-- Discrete topology on `OrbitQuotient K Y`. -/
instance instTopologicalSpaceOrbitQuotient {H : Type u} [Group H] (K : Subgroup H)
    (Y : Type v) [MulAction H Y] : TopologicalSpace (OrbitQuotient K Y) :=
  ⊥

/-- Discreteness witness for `OrbitQuotient K Y`. -/
instance instDiscreteTopologyOrbitQuotient {H : Type u} [Group H] (K : Subgroup H)
    (Y : Type v) [MulAction H Y] : DiscreteTopology (OrbitQuotient K Y) :=
  ⟨rfl⟩

/-- Countability of `OrbitQuotient K Y` inherited from `Y`. -/
instance instCountableOrbitQuotient {H : Type u} [Group H] (K : Subgroup H) (Y : Type v)
    [MulAction H Y] [Countable Y] : Countable (OrbitQuotient K Y) :=
  (OrbitQuotient.mk_surjective K).countable

/-- Polish space structure on countable discrete `OrbitQuotient K Y`. -/
instance instPolishSpaceOrbitQuotient {H : Type u} [Group H] (K : Subgroup H) (Y : Type v)
    [MulAction H Y] [Countable Y] : PolishSpace (OrbitQuotient K Y) :=
  inferInstance

/-- Quotient scalar action $[h]_K \cdot [y]_K = [h \cdot y]_K$ of $H / K$ on
`OrbitQuotient K Y`. -/
instance instSMulOrbitQuotient {H : Type u} [Group H] (K : Subgroup H) [K.Normal]
    (Y : Type v) [MulAction H Y] : SMul (H ⧸ K) (OrbitQuotient K Y) where
  smul q x :=
    ⟨Quotient.liftOn₂ q x.val (fun h y ↦ Quotient.mk (MulAction.orbitRel K Y) (h • y))
      fun h₁ y₁ h₂ y₂ hh hy ↦ by
        change (QuotientGroup.leftRel K) h₁ h₂ at hh
        change (MulAction.orbitRel K Y) y₁ y₂ at hy
        rw [QuotientGroup.leftRel_apply] at hh
        rw [MulAction.orbitRel_apply] at hy
        obtain ⟨k, hk⟩ := hy
        apply Quotient.sound
        change h₁ • y₁ ∈ MulAction.orbit (K : Type u) (h₂ • y₂)
        rw [← hk, MulAction.mem_orbit_iff]
        refine ⟨⟨h₁ * ((k : H) * (h₁⁻¹ * h₂)⁻¹) * h₁⁻¹,
          ‹K.Normal›.conj_mem _ (K.mul_mem k.2 (K.inv_mem hh)) h₁⟩, ?_⟩
        dsimp only
        rw [Subgroup.smul_def, Subgroup.smul_def, Subtype.coe_mk]
        have hact : (h₁ * ((k : H) * (h₁⁻¹ * h₂)⁻¹) * h₁⁻¹) * h₂ = h₁ * (k : H) := by group
        rw [← mul_smul, hact, mul_smul]⟩

/-- Simp lemma for the quotient action of `H ⧸ K` on `OrbitQuotient.mk K y`. -/
@[simp, grind =]
theorem OrbitQuotient.smul_mk {H : Type u} [Group H] (K : Subgroup H) [K.Normal] {Y : Type v}
    [MulAction H Y] (h : H) (y : Y) :
    (QuotientGroup.mk h : H ⧸ K) • OrbitQuotient.mk K y = OrbitQuotient.mk K (h • y) := by
  rfl

/-- Multiplicative group action of $H / K$ on `OrbitQuotient K Y`. -/
instance instMulActionOrbitQuotient {H : Type u} [Group H] (K : Subgroup H) [K.Normal]
    (Y : Type v) [MulAction H Y] : MulAction (H ⧸ K) (OrbitQuotient K Y) where
  one_smul x := by
    obtain ⟨y, rfl⟩ := OrbitQuotient.mk_surjective K x
    have h1 : (1 : H ⧸ K) = QuotientGroup.mk 1 := rfl
    rw [h1, OrbitQuotient.smul_mk, one_smul]
  mul_smul q₁ q₂ x := by
    obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    obtain ⟨y, rfl⟩ := OrbitQuotient.mk_surjective K x
    rw [← QuotientGroup.mk_mul, OrbitQuotient.smul_mk, OrbitQuotient.smul_mk,
      OrbitQuotient.smul_mk, mul_smul]

/-- The action of $H / K$ on `OrbitQuotient K Y` is jointly continuous whenever $H$ acts
continuously on the discrete space $Y$. -/
instance instContinuousSMulOrbitQuotient {H : Type u} [Group H] [TopologicalSpace H]
    (K : Subgroup H) [K.Normal] (Y : Type v) [TopologicalSpace Y] [DiscreteTopology Y]
    [MulAction H Y] [ContinuousSMul H Y] : ContinuousSMul (H ⧸ K) (OrbitQuotient K Y) where
  continuous_smul := by
    refine continuous_prod_of_discrete_right.mpr fun q ↦ ?_
    obtain ⟨y, rfl⟩ := OrbitQuotient.mk_surjective K q
    rw [(QuotientGroup.isQuotientMap_mk K).continuous_iff, continuous_discrete_rng]
    intro z
    obtain ⟨w, rfl⟩ := OrbitQuotient.mk_surjective K z
    have hpre : ((fun x : H ⧸ K ↦ x • OrbitQuotient.mk K y) ∘ QuotientGroup.mk) ⁻¹'
          {OrbitQuotient.mk K w} =
        ⋃ k : K, (fun h : H ↦ h • y) ⁻¹' {(k : H)⁻¹ • w} := by
      ext h
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, OrbitQuotient.smul_mk,
        OrbitQuotient.mk_eq_iff, mem_iUnion]
      refine ⟨fun ⟨k, hk, hkw⟩ ↦ ⟨⟨k, hk⟩, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, ?_⟩⟩
      · rw [← hkw, inv_smul_smul]
      · have hact : h • y = (k : H)⁻¹ • w := hk
        rw [hact, smul_inv_smul]
    rw [hpre]
    exact isOpen_iUnion fun k ↦
      (isOpen_discrete _).preimage (continuous_id.smul continuous_const)

/-- Orbit preimage identity $\bigcup (\pi(H^*) \cdot [y]_K) = H^* K \cdot y$. -/
theorem biUnion_orbit_quotientMap {H : Type u} [Group H] (K : Subgroup H) [K.Normal]
    {Y : Type v} [MulAction H Y] (Hstar : Subgroup H) (y : Y) :
    (⋃ q ∈ MulAction.orbit ↥(Hstar.map (QuotientGroup.mk' K)) (OrbitQuotient.mk K y),
      q.carrier) = MulAction.orbit ↥(Hstar ⊔ K) y := by
  ext z
  simp only [mem_iUnion, OrbitQuotient.mem_carrier_iff, MulAction.mem_orbit_iff, exists_prop]
  constructor
  · rintro ⟨q, ⟨⟨_, h, hh, rfl⟩, rfl⟩, hzq⟩
    have hzq' : OrbitQuotient.mk K z = OrbitQuotient.mk K (h • y) := by
      simpa only [Subgroup.smul_def, QuotientGroup.mk'_apply, OrbitQuotient.smul_mk] using hzq
    obtain ⟨k, hk, hkz⟩ := OrbitQuotient.mk_eq_iff.mp hzq'
    refine ⟨⟨k⁻¹ * h, ?_⟩, ?_⟩
    · exact (Hstar ⊔ K).mul_mem (Subgroup.mem_sup_right (K.inv_mem hk))
        (Subgroup.mem_sup_left hh)
    · change (k⁻¹ * h) • y = z
      rw [mul_smul, ← hkz, inv_smul_smul]
  · rintro ⟨⟨g, hg⟩, rfl⟩
    have hmul : g ∈ (Hstar : Set H) * (K : Set H) := by
      rwa [← SetLike.mem_coe, Subgroup.mul_normal Hstar K] at hg
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hmul
    refine ⟨OrbitQuotient.mk K (h • y),
      ⟨⟨QuotientGroup.mk' K h, Subgroup.mem_map_of_mem _ hh⟩, ?_⟩, ?_⟩
    · change (QuotientGroup.mk h : H ⧸ K) • OrbitQuotient.mk K y = OrbitQuotient.mk K (h • y)
      exact OrbitQuotient.smul_mk K h y
    · rw [OrbitQuotient.mk_eq_iff]
      refine ⟨h * k⁻¹ * h⁻¹, ‹K.Normal›.conj_mem _ (K.inv_mem hk) h, ?_⟩
      rw [Subgroup.smul_def, Subgroup.coe_mk, ← mul_smul]
      have hconj : (h * k⁻¹ * h⁻¹) * (h * k) = h := by group
      rw [hconj]

/-- Orbit projection identity $(H^* K \cdot y) / K = \pi(H^*) \cdot [y]_K$. -/
theorem image_orbitQuotient_mk_orbit {H : Type u} [Group H] (K : Subgroup H) [K.Normal]
    {Y : Type v} [MulAction H Y] (Hstar : Subgroup H) (y : Y) :
    OrbitQuotient.mk K '' MulAction.orbit ↥(Hstar ⊔ K) y =
      MulAction.orbit ↥(Hstar.map (QuotientGroup.mk' K)) (OrbitQuotient.mk K y) := by
  ext q
  simp only [mem_image, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨z, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
    have hmul : g ∈ (Hstar : Set H) * (K : Set H) := by
      rwa [← SetLike.mem_coe, Subgroup.mul_normal Hstar K] at hg
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hmul
    refine ⟨⟨QuotientGroup.mk' K h, Subgroup.mem_map_of_mem _ hh⟩, ?_⟩
    change (QuotientGroup.mk' K h) • OrbitQuotient.mk K y = OrbitQuotient.mk K ((h * k) • y)
    rw [QuotientGroup.mk'_apply, OrbitQuotient.smul_mk, OrbitQuotient.mk_eq_iff]
    refine ⟨h * k * h⁻¹, ‹K.Normal›.conj_mem _ hk h, ?_⟩
    rw [← mul_smul]
    have hconj : h * k * h⁻¹ * h = h * k := by group
    rw [hconj]
  · rintro ⟨⟨_, h, hh, rfl⟩, rfl⟩
    refine ⟨h • y, ⟨⟨h, Subgroup.mem_sup_left hh⟩, rfl⟩, ?_⟩
    change OrbitQuotient.mk K (h • y) = (QuotientGroup.mk' K h) • OrbitQuotient.mk K y
    rw [QuotientGroup.mk'_apply, OrbitQuotient.smul_mk]

/-- Orbit stabilization equivalence: $H^* K \cdot y = K \cdot y \iff \pi(H^*) \cdot [y]_K =
\{[y]_K\}$. -/
theorem orbit_sup_eq_orbit_iff_orbit_map_eq_singleton {H : Type u} [Group H] (K : Subgroup H)
    [K.Normal] {Y : Type v} [MulAction H Y] (Hstar : Subgroup H) (y : Y) :
    MulAction.orbit ↥(Hstar ⊔ K) y = MulAction.orbit (K : Type u) y ↔
      MulAction.orbit ↥(Hstar.map (QuotientGroup.mk' K)) (OrbitQuotient.mk K y) =
        {OrbitQuotient.mk K y} := by
  constructor
  · intro h
    rw [← image_orbitQuotient_mk_orbit K Hstar y, h]
    ext q
    simp only [mem_image, MulAction.mem_orbit_iff, mem_singleton_iff]
    constructor
    · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
      exact (OrbitQuotient.mk_eq_iff.mpr ⟨(k : H), k.2, by rw [Subgroup.smul_def]⟩).symm
    · rintro rfl
      exact ⟨y, ⟨1, one_smul (K : Type u) y⟩, rfl⟩
  · intro h
    rw [← biUnion_orbit_quotientMap K Hstar y, h]
    simp

end OrbitQuotient

/-! ### 3. Stabilization Index `stabilizerQuotientIndex` and Jump Sequence `qSeq` -/

section StabilizationAndJumpSequence

universe u v

/-- An orbit under a smaller subgroup is contained in the orbit under a larger subgroup. -/
theorem orbit_subset_of_le {G : Type u} {X : Type v} [Group G] [MulAction G X]
    {H K : Subgroup G} (hHK : H ≤ K) (x : X) :
    MulAction.orbit (H : Type u) x ⊆ MulAction.orbit (K : Type u) x := by
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  exact ⟨⟨g, hHK hg⟩, rfl⟩

/-- Quotient stabilization index $s(x, \mathcal{G}, N) = \min\{p \in \mathbb{N} :
G_p N \cdot x = N \cdot x\}$. -/
noncomputable def stabilizerQuotientIndex {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X] (x : X) : ℕ :=
  sInf { p : ℕ | MulAction.orbit ↥((G_seq p).toSubgroup ⊔ N) x = MulAction.orbit (N : Type u) x }

/-- Definitional unfolding of `stabilizerQuotientIndex`. -/
theorem stabilizerQuotientIndex_def {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X] (x : X) :
    stabilizerQuotientIndex G_seq N x =
      sInf { p : ℕ | MulAction.orbit ↥((G_seq p).toSubgroup ⊔ N) x =
        MulAction.orbit (N : Type u) x } := by
  rfl

/-- The defining set of `stabilizerQuotientIndex G_seq N x` is nonempty whenever
$G_{\mathrm{seq}} \in \mathrm{dgnb}(G)$ and $G$ acts continuously on a discrete space $X$. -/
theorem stabilizerQuotientIndex_nonempty {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] (x : X) :
    { p : ℕ | MulAction.orbit ↥((G_seq p).toSubgroup ⊔ N) x =
      MulAction.orbit (N : Type u) x }.Nonempty := by
  let Q_seq := quotientDGNB G_seq N
  have hQ : IsDGNB Q_seq := isDGNB_quotientDGNB hG N
  have hopen : IsOpen (MulAction.stabilizer (G ⧸ N) (OrbitQuotient.mk N x) : Set (G ⧸ N)) :=
    isOpen_stabilizer_of_discrete (OrbitQuotient.mk N x)
  obtain ⟨p, hp⟩ := hQ.exists_subset (hopen.mem_nhds (Subgroup.one_mem _))
  refine ⟨p, ?_⟩
  change MulAction.orbit ↥((G_seq p).toSubgroup ⊔ N) x = MulAction.orbit (N : Type u) x
  rw [orbit_sup_eq_orbit_iff_orbit_map_eq_singleton,
    ← N.toSubgroup_quotientOpenSubgroup (G_seq p)]
  ext q
  simp only [MulAction.mem_orbit_iff, mem_singleton_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hq ↦ ⟨1, hq ▸ one_smul _ _⟩⟩
  rw [← hu]
  exact hp u.2

/-- Attained stabilization at `stabilizerQuotientIndex G_seq N x`. -/
theorem orbit_sup_stabilizerQuotientIndex {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] (x : X) :
    MulAction.orbit ↥((G_seq (stabilizerQuotientIndex G_seq N x)).toSubgroup ⊔ N) x =
      MulAction.orbit (N : Type u) x :=
  Nat.sInf_mem (stabilizerQuotientIndex_nonempty hG N x)

/-- Minimality of `stabilizerQuotientIndex` with respect to $G_p N \cdot x = N \cdot x$. -/
theorem stabilizerQuotientIndex_le_of_orbit_eq {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X] {x : X}
    {p : ℕ}
    (hp : MulAction.orbit ↥((G_seq p).toSubgroup ⊔ N) x = MulAction.orbit (N : Type u) x) :
    stabilizerQuotientIndex G_seq N x ≤ p :=
  Nat.sInf_le hp

/-- The projected subgroup $\pi(G_{s(x, \mathcal{G}, N)})$ fixes $[x]_N$. -/
theorem orbit_quotientOpenSubgroup_stabilizerQuotientIndex {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    (N : Subgroup G) [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X]
    [MulAction G X] [ContinuousSMul G X] (x : X) :
    MulAction.orbit
        (N.quotientOpenSubgroup (G_seq (stabilizerQuotientIndex G_seq N x))).toSubgroup
        (OrbitQuotient.mk N x) =
      {OrbitQuotient.mk N x} := by
  rw [N.toSubgroup_quotientOpenSubgroup, ← orbit_sup_eq_orbit_iff_orbit_map_eq_singleton]
  exact orbit_sup_stabilizerQuotientIndex hG N x

/-- `stabilizerQuotientIndex G_seq N x` is the least $p$ satisfying
$\pi(G_p) \cdot [x]_N = \{[x]_N\}$. -/
theorem stabilizerQuotientIndex_le_of_orbit_quotientOpenSubgroup_eq {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G)
    [N.Normal] {X : Type v} [MulAction G X] {x : X} {p : ℕ}
    (hp : MulAction.orbit (N.quotientOpenSubgroup (G_seq p)).toSubgroup
      (OrbitQuotient.mk N x) = {OrbitQuotient.mk N x}) :
    stabilizerQuotientIndex G_seq N x ≤ p := by
  rw [N.toSubgroup_quotientOpenSubgroup, ← orbit_sup_eq_orbit_iff_orbit_map_eq_singleton] at hp
  exact stabilizerQuotientIndex_le_of_orbit_eq G_seq N hp

/-- $N$-orbit invariance: $s(y, \mathcal{G}, N) = s(x, \mathcal{G}, N)$ for all
$y \in N \cdot x$. -/
theorem stabilizerQuotientIndex_eq_of_mem_orbit {G : Type u} [Group G] [TopologicalSpace G]
    (G_seq : ℕ → OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X] {x y : X}
    (hy : y ∈ MulAction.orbit (N : Type u) x) :
    stabilizerQuotientIndex G_seq N y = stabilizerQuotientIndex G_seq N x := by
  have horbN : MulAction.orbit (N : Type u) y = MulAction.orbit (N : Type u) x :=
    MulAction.orbit_eq_iff.mpr hy
  have horb_sup : ∀ p : ℕ,
      MulAction.orbit ↥((G_seq p).toSubgroup ⊔ N) y =
        MulAction.orbit ↥((G_seq p).toSubgroup ⊔ N) x := fun p ↦
    MulAction.orbit_eq_iff.mpr (orbit_subset_of_le le_sup_right x hy)
  simp only [stabilizerQuotientIndex_def, horbN, horb_sup]

/-- For an open subgroup $H \le G$ and $K \le H$, `MulAction.orbit (K.comap H.subtype ⊔
N.comap H.subtype) x` in $H$ coincides with `MulAction.orbit (K ⊔ (N ⊓ H)) x` in $G$. -/
theorem orbit_sup_comap_eq_orbit_sup_inf {G : Type u} [Group G] [TopologicalSpace G]
    (H : OpenSubgroup G) {K : OpenSubgroup G} (hKH : K ≤ H) (N : Subgroup G) {X : Type v}
    [MulAction G X] (x : X) :
    MulAction.orbit ↥((K.toSubgroup.comap H.toSubgroup.subtype) ⊔
      (N.comap H.toSubgroup.subtype)) x =
      MulAction.orbit ↥(K.toSubgroup ⊔ (N ⊓ H.toSubgroup)) x := by
  have hmap_eq : ((K.toSubgroup.comap H.toSubgroup.subtype) ⊔
        (N.comap H.toSubgroup.subtype)).map H.toSubgroup.subtype =
      K.toSubgroup ⊔ (N ⊓ H.toSubgroup) := by
    rw [Subgroup.map_sup, Subgroup.map_comap_eq, Subgroup.map_comap_eq, Subgroup.range_subtype,
      inf_of_le_right (OpenSubgroup.toSubgroup_le.mpr hKH),
      inf_comm (a := H.toSubgroup) (b := N)]
  ext z
  simp only [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩
    have hu_map : (u : G) ∈ K.toSubgroup ⊔ (N ⊓ H.toSubgroup) := by
      rw [← hmap_eq]
      exact Subgroup.mem_map_of_mem _ hu
    exact ⟨⟨(u : G), hu_map⟩, rfl⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    rw [← hmap_eq, Subgroup.mem_map] at hg
    obtain ⟨u, hu, rfl⟩ := hg
    exact ⟨⟨u, hu⟩, rfl⟩

/-- Orbit under `N.comap H.toSubgroup.subtype` equals orbit under `N ⊓ H.toSubgroup`. -/
theorem orbit_comap_eq_orbit_inf {G : Type u} [Group G] [TopologicalSpace G]
    (H : OpenSubgroup G) (N : Subgroup G) {X : Type v} [MulAction G X] (x : X) :
    MulAction.orbit (N.comap H.toSubgroup.subtype : Type u) x =
      MulAction.orbit ↥(N ⊓ H.toSubgroup) x := by
  ext z
  simp only [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩; exact ⟨⟨(u : G), hu, u.2⟩, rfl⟩
  · rintro ⟨⟨g, hgN, hgH⟩, rfl⟩; exact ⟨⟨⟨g, hgH⟩, hgN⟩, rfl⟩

/-- Strictly increasing jump sequence $(q_{x, n})_{n \in \mathbb{N}}$ defined recursively by
$q_{x, 0} = 0$ and $q_{x, n+1} = q_{x, n} + \max\{s(x, \mathcal{G}_{q_{x,n}}, N_{q_{x,n}}),
1\}$. -/
noncomputable def qSeq {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G)
    (N : Subgroup G) {X : Type v} [MulAction G X] (x : X) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := qSeq G_seq N x n
    k + max (stabilizerQuotientIndex (shiftOpenSubgroup G_seq k)
      (N.comap (G_seq k).toSubgroup.subtype) x) 1

/-- Base case `qSeq G_seq N x 0 = 0`. -/
@[simp, grind =]
theorem qSeq_zero {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G)
    (N : Subgroup G) {X : Type v} [MulAction G X] (x : X) :
    qSeq G_seq N x 0 = 0 := by
  rfl

/-- Recursive step for `qSeq`. -/
theorem qSeq_succ {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G)
    (N : Subgroup G) {X : Type v} [MulAction G X] (x : X) (n : ℕ) :
    qSeq G_seq N x (n + 1) =
      qSeq G_seq N x n + max (stabilizerQuotientIndex (shiftOpenSubgroup G_seq (qSeq G_seq N x n))
        (N.comap (G_seq (qSeq G_seq N x n)).toSubgroup.subtype) x) 1 := by
  rfl

/-- The jump sequence $n \mapsto q_{x, n}$ is strictly increasing. -/
theorem strictMono_qSeq {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G)
    (N : Subgroup G) {X : Type v} [MulAction G X] (x : X) :
    StrictMono (qSeq G_seq N x) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [qSeq_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (le_max_right _ 1) _)

/-- Linear growth bound `n ≤ qSeq G_seq N x n`. -/
theorem id_le_qSeq {G : Type u} [Group G] [TopologicalSpace G] (G_seq : ℕ → OpenSubgroup G)
    (N : Subgroup G) {X : Type v} [MulAction G X] (x : X) (n : ℕ) :
    n ≤ qSeq G_seq N x n :=
  (strictMono_qSeq G_seq N x).id_le n

/-- Orbit stabilization $(G_{k + p} N_k) \cdot x = N_k \cdot x$ whenever
$p \ge s(x, \mathcal{G}_k, N_k)$. -/
theorem orbit_sup_inf_of_stabilizerQuotientIndex_le {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    (N : Subgroup G) [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X]
    [MulAction G X] [ContinuousSMul G X] (x : X) (k p : ℕ)
    (hp : stabilizerQuotientIndex (shiftOpenSubgroup G_seq k)
      (N.comap (G_seq k).toSubgroup.subtype) x ≤ p) :
    MulAction.orbit ↥((G_seq (k + p)).toSubgroup ⊔ (N ⊓ (G_seq k).toSubgroup)) x =
      MulAction.orbit ↥(N ⊓ (G_seq k).toSubgroup) x := by
  have _ : IsTopologicalGroup (G_seq k) :=
    inferInstanceAs (IsTopologicalGroup (G_seq k).toSubgroup)
  have _ : ContinuousSMul (G_seq k) X :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  have hsub_orbit := orbit_sup_stabilizerQuotientIndex (isDGNB_shiftOpenSubgroup hG k)
    (N.comap (G_seq k).toSubgroup.subtype) x
  set s₀ := stabilizerQuotientIndex (shiftOpenSubgroup G_seq k)
    (N.comap (G_seq k).toSubgroup.subtype) x
  have hle : (G_seq (k + p)).toSubgroup ≤ (G_seq (k + s₀)).toSubgroup :=
    OpenSubgroup.toSubgroup_le.mpr (hG.antitone (Nat.add_le_add_left hp k))
  have hsub1 :
      MulAction.orbit ↥((G_seq (k + p)).toSubgroup ⊔ (N ⊓ (G_seq k).toSubgroup)) x ⊆
        MulAction.orbit ↥((G_seq (k + s₀)).toSubgroup ⊔ (N ⊓ (G_seq k).toSubgroup)) x :=
    orbit_subset_of_le (sup_le_sup_right hle (N ⊓ (G_seq k).toSubgroup)) x
  have hsub2 : MulAction.orbit ↥(N ⊓ (G_seq k).toSubgroup) x ⊆
      MulAction.orbit ↥((G_seq (k + p)).toSubgroup ⊔ (N ⊓ (G_seq k).toSubgroup)) x :=
    orbit_subset_of_le le_sup_right x
  have heq_s₀ :
      MulAction.orbit ↥((G_seq (k + s₀)).toSubgroup ⊔ (N ⊓ (G_seq k).toSubgroup)) x =
        MulAction.orbit ↥(N ⊓ (G_seq k).toSubgroup) x := by
    rw [← orbit_sup_comap_eq_orbit_sup_inf (G_seq k) (hG.antitone (Nat.le_add_right k s₀)) N x,
      ← toSubgroup_shiftOpenSubgroup G_seq k s₀, ← orbit_comap_eq_orbit_inf (G_seq k) N x]
    exact hsub_orbit
  exact Subset.antisymm (hsub1.trans heq_s₀.le) hsub2

/-- At each jump index, $G_{q_{x, n+1}} N_{q_{x, n}} \cdot x = N_{q_{x, n}} \cdot x$. -/
theorem orbit_qSeq_succ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) [N.Normal]
    {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    (x : X) (n : ℕ) :
    MulAction.orbit ↥((G_seq (qSeq G_seq N x (n + 1))).toSubgroup ⊔
        (N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup)) x =
      MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup) x := by
  rw [qSeq_succ]
  exact orbit_sup_inf_of_stabilizerQuotientIndex_le hG N x (qSeq G_seq N x n) _ (le_max_left _ 1)

private theorem qSeq_succ_eq_add_stabilizerQuotientIndex_aux {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq)
    (N : Subgroup G) [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X]
    [MulAction G X] [ContinuousSMul G X] (x : X) (k : ℕ)
    (hne : MulAction.orbit ↥((G_seq k).toSubgroup ⊔ (N ⊓ (G_seq k).toSubgroup)) x ≠
      MulAction.orbit ↥(N ⊓ (G_seq k).toSubgroup) x) :
    0 < stabilizerQuotientIndex (shiftOpenSubgroup G_seq k)
      (N.comap (G_seq k).toSubgroup.subtype) x := by
  by_contra hs0
  have hs_eq0 : stabilizerQuotientIndex (shiftOpenSubgroup G_seq k)
      (N.comap (G_seq k).toSubgroup.subtype) x = 0 :=
    Nat.eq_zero_of_not_pos hs0
  have horb0 := orbit_sup_inf_of_stabilizerQuotientIndex_le hG N x k 0 hs_eq0.le
  exact hne (by simpa only [Nat.add_zero] using horb0)

/-- If $G_{q_{x,n}} N_{q_{x,n}} \cdot x \neq N_{q_{x,n}} \cdot x$, then
$q_{x, n+1} = q_{x, n} + s(x, \mathcal{G}_{q_{x, n}}, N_{q_{x, n}})$, so $q_{x, n+1} - q_{x, n}$
is the least $p$ with $\pi_{q_{x, n}}(G_{q_{x, n} + p}) \cdot [x]_{N_{q_{x, n}}} =
\{[x]_{N_{q_{x, n}}}\}$. -/
theorem qSeq_succ_eq_add_stabilizerQuotientIndex {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G)
    [N.Normal] {X : Type v} [TopologicalSpace X] [DiscreteTopology X] [MulAction G X]
    [ContinuousSMul G X] (x : X) (n : ℕ)
    (hne : MulAction.orbit ↥((G_seq (qSeq G_seq N x n)).toSubgroup ⊔
      (N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup)) x ≠
      MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup) x) :
    qSeq G_seq N x (n + 1) =
      qSeq G_seq N x n + stabilizerQuotientIndex (shiftOpenSubgroup G_seq (qSeq G_seq N x n))
        (N.comap (G_seq (qSeq G_seq N x n)).toSubgroup.subtype) x := by
  have hs_pos := qSeq_succ_eq_add_stabilizerQuotientIndex_aux hG N x (qSeq G_seq N x n) hne
  rw [qSeq_succ, max_eq_left hs_pos]

/-- Orbit invariance of jump indices: if $y \in N_{q_{x, n}} \cdot x$ and $i \le n + 1$, then
$q_{y, i} = q_{x, i}$. -/
theorem qSeq_eq_of_mem_orbit {G : Type u} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) (N : Subgroup G) {X : Type v}
    [MulAction G X] {x y : X} {n : ℕ}
    (hy : y ∈ MulAction.orbit ↥(N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup) x)
    {i : ℕ} (hi : i ≤ n + 1) :
    qSeq G_seq N y i = qSeq G_seq N x i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hin : i ≤ n := Nat.le_of_succ_le_succ hi
    have hqi : qSeq G_seq N y i = qSeq G_seq N x i := ih (hin.trans (Nat.le_succ n))
    have hle_q : qSeq G_seq N x i ≤ qSeq G_seq N x n := (strictMono_qSeq G_seq N x).monotone hin
    have hsub_N : N ⊓ (G_seq (qSeq G_seq N x n)).toSubgroup ≤
        N ⊓ (G_seq (qSeq G_seq N x i)).toSubgroup :=
      inf_le_inf_left N (OpenSubgroup.toSubgroup_le.mpr (hG.antitone hle_q))
    have hy_i : y ∈ MulAction.orbit
        (N.comap (G_seq (qSeq G_seq N x i)).toSubgroup.subtype : Type u) x := by
      rw [orbit_comap_eq_orbit_inf]
      exact orbit_subset_of_le hsub_N x hy
    have hs_eq := stabilizerQuotientIndex_eq_of_mem_orbit
      (shiftOpenSubgroup G_seq (qSeq G_seq N x i))
      (N.comap (G_seq (qSeq G_seq N x i)).toSubgroup.subtype) hy_i
    rw [qSeq_succ, qSeq_succ, hqi, hs_eq]

end StabilizationAndJumpSequence

end Papers.arxiv_2605_24379
