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
# Equivalence of $\alpha$-CLI and $(1 + \alpha)$-Balanced Non-Archimedean Polish Groups

This module formalizes under standard Lean axioms Section 3 and Theorem 1.1 of
`arXiv:2605.24379v1`, proving the equivalence between the Ding–Wang $\alpha$-CLI hierarchy and
Allison–Panagiotopoulos $(1 + \alpha)$-balancedness for all non-archimedean Polish groups and
countable ordinals $\alpha < \omega_1$, the implication from the Allison–Panagiotopoulos
extension problem to the Ding–Wang $\alpha$-CLI extension problem, and a closed-subgroup
counterexample in $\mathrm{Sym}(\mathbb{N})$ refuting the literal unrestricted rank formula.

## Main declarations

- `Papers.arxiv_2605_24379.permSubgroupOpenSubgroup`,
  `Papers.arxiv_2605_24379.permPointStabilizer`,
  `Papers.arxiv_2605_24379.treeRank_groupOrbitTreeRel_comap_subgroup_le`,
  `Papers.arxiv_2605_24379.isCLIGroup_permSubgroup_iff_isWellFoundedTree_nat`,
  `Papers.arxiv_2605_24379.dgnbRank_permSubgroupOpenSubgroup_eq_treeRank_nat`.
- `Papers.arxiv_2605_24379.nhdsRank_permPointStabilizer_le_coe_iff`,
  `Papers.arxiv_2605_24379.groupRk_permSubgroup_eq_iSup`.
- `Papers.arxiv_2605_24379.acc_and_treeNodeRank_lt_omega_mul_nat_iff`,
  `Papers.arxiv_2605_24379.treeNodeRank_lt_omega_mul_nat_iff`,
  `Papers.arxiv_2605_24379.acc_and_treeNodeRank_lt_omega_mul_succ_iff`,
  `Papers.arxiv_2605_24379.treeNodeRank_lt_omega_mul_succ_iff`.
- `Papers.arxiv_2605_24379.isAlphaCLI_permSubgroup_nat_iff_isBalancedGroup`,
  `Papers.arxiv_2605_24379.isAlphaCLI_permSubgroup_of_omega0_le_iff_isBalancedGroup`,
  `Papers.arxiv_2605_24379.isAlphaCLI_permSubgroup_iff_isBalancedGroup_one_add`,
  `Papers.arxiv_2605_24379.isAlphaCLI_iff_isBalancedGroup_one_add`.
- `Papers.arxiv_2605_24379.AllisonPanagiotopoulosProblem`,
  `Papers.arxiv_2605_24379.DingWangProblem`,
  `Papers.arxiv_2605_24379.allisonPanagiotopoulosProblem_imp_dingWangProblem`.
- `Papers.arxiv_2605_24379.literalNhdsRank`, `Papers.arxiv_2605_24379.literalGroupRk`,
  `Papers.arxiv_2605_24379.errata1Subgroup`,
  `Papers.arxiv_2605_24379.exists_closedSubgroup_permNat_refuting_literalNhdsRank`.

## Source correspondence

- `manuV1.tex`, Section 1 (lines 176–196) and Section 3
  (lines 443–659): Problems 1–2, Theorem 1.1 / 3.9, Lemmas 3.1–3.4, Theorems 3.5–3.6, and
  Corollaries 3.7–3.8.

## Formalization Notes

Section 2 (line 417 of `manuV1.tex`) prints $\forall g \in G\; (\mathrm{rk}(V, gWg^{-1}) < \beta)$
without restricting $g \in U$ and intersecting $gWg^{-1}$ with $U$. Subsection 5 constructs a
closed $2$-CLI subgroup `errata1Subgroup` of $\mathrm{Sym}(\mathbb{N})$ on which that literal
formula gives $\mathrm{rk}(G_a, G_{\langle 1 \rangle}) = \infty$ and $\mathrm{rk}(G) = \infty$,
refuting Lemma 3.3 and Corollary 3.7(1) unless `nhdsRank` is used.
-/

public section

namespace Papers.arxiv_2605_24379

open Cardinal Filter Function Order Ordinal Set Topology

section OrdinalHelper
universe u
private theorem one_add_natCast_eq_add_one (n : ℕ) :
    (1 : Ordinal.{u}) + (n : Ordinal.{u}) = (n : Ordinal.{u}) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ih]
end OrdinalHelper

/-! ### 1. Stabilizers in $\mathrm{Sym}(\mathbb{N})$, Subaction Rank, and Highest Orbit Tree -/

section SubactionAndHighestTree

universe u v

/-- For a subgroup $G \le \mathrm{Sym}(\mathbb{N})$, `permSubgroupOpenSubgroup G n` is the open
subgroup $G_{\langle n \rangle} = \{g \in G \mid \forall i < n,\, g(i) = i\}$. -/
def permSubgroupOpenSubgroup (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) : OpenSubgroup G :=
  (permNatOpenSubgroup n).comap G.subtype continuous_subtype_val

/-- Definitional unfolding of `permSubgroupOpenSubgroup`. -/
theorem permSubgroupOpenSubgroup_def (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) :
    permSubgroupOpenSubgroup G n =
      (permNatOpenSubgroup n).comap G.subtype continuous_subtype_val :=
  OpenSubgroup.ext fun _ ↦ Iff.rfl

/-- Membership in `permSubgroupOpenSubgroup G n` means fixing all $i < n$. -/
@[simp, grind =]
theorem mem_permSubgroupOpenSubgroup_iff {G : Subgroup (Equiv.Perm ℕ)} {n : ℕ} {g : G} :
    g ∈ permSubgroupOpenSubgroup G n ↔ ∀ i < n, (g : Equiv.Perm ℕ) i = i := by
  change (g : Equiv.Perm ℕ) ∈ permNatOpenSubgroup n ↔ _; exact mem_permNatOpenSubgroup_iff

/-- At level $0$, $G_{\langle 0 \rangle} = \top$. -/
@[simp, grind =]
theorem permSubgroupOpenSubgroup_zero (G : Subgroup (Equiv.Perm ℕ)) :
    permSubgroupOpenSubgroup G 0 = ⊤ := by ext g; simp

/-- At level $0$, the carrier of $G_{\langle 0 \rangle}$ is `Set.univ`. -/
theorem coe_permSubgroupOpenSubgroup_zero (G : Subgroup (Equiv.Perm ℕ)) :
    (permSubgroupOpenSubgroup G 0 : Set G) = Set.univ := by ext g; simp

/-- The initial-segment stabilizers $(G_{\langle n \rangle})_{n \in \mathbb{N}}$ form a decreasing
group neighborhood basis (`IsDGNB`) on any subgroup $G \le \mathrm{Sym}(\mathbb{N})$. -/
theorem isDGNB_permSubgroupOpenSubgroup (G : Subgroup (Equiv.Perm ℕ)) :
    IsDGNB (permSubgroupOpenSubgroup G) :=
  isDGNB_permNatOpenSubgroup.comap_subgroup G

/-- For a subgroup $G \le \mathrm{Sym}(\mathbb{N})$ and $a \in \mathbb{N}$,
`permPointStabilizer G a` is the open point-stabilizer subgroup $G_a = \{g \in G \mid g(a) = a\}$.
-/
def permPointStabilizer (G : Subgroup (Equiv.Perm ℕ)) (a : ℕ) : OpenSubgroup G where
  toSubgroup := MulAction.stabilizer G a
  isOpen' := (isOpen_discrete ({a} : Set ℕ)).preimage
    ((Equiv.Perm.continuous_apply a).comp continuous_subtype_val)

/-- Underlying subgroup of `permPointStabilizer G a`. -/
@[simp, grind =]
theorem permPointStabilizer_toSubgroup (G : Subgroup (Equiv.Perm ℕ)) (a : ℕ) :
    (permPointStabilizer G a).toSubgroup = MulAction.stabilizer G a :=
  Subgroup.ext fun _ ↦ Iff.rfl

/-- Underlying carrier set of `permPointStabilizer G a`. -/
theorem coe_permPointStabilizer (G : Subgroup (Equiv.Perm ℕ)) (a : ℕ) :
    (permPointStabilizer G a : Set G) = (MulAction.stabilizer G a : Set G) :=
  Set.ext fun _ ↦ Iff.rfl

/-- Membership characterization for `permPointStabilizer G a`. -/
@[simp, grind =]
theorem mem_permPointStabilizer_iff {G : Subgroup (Equiv.Perm ℕ)} {a : ℕ} {g : G} :
    g ∈ permPointStabilizer G a ↔ (g : Equiv.Perm ℕ) a = a :=
  Iff.rfl

/-- Finite intersection decomposition $G_{\langle n \rangle} = \bigcap_{i < n} G_i$. -/
theorem coe_permSubgroupOpenSubgroup_eq_biInter (G : Subgroup (Equiv.Perm ℕ)) (n : ℕ) :
    (permSubgroupOpenSubgroup G n : Set G) =
      ⋂ i ∈ Finset.range n, (permPointStabilizer G i : Set G) := by
  ext g; simp [mem_permSubgroupOpenSubgroup_iff, mem_permPointStabilizer_iff]

/-- General well-foundedness and rank monotonicity for the restricted group orbit tree of any
subgroup $H \le G$ when $T_{\mathcal{G}}^X$ is well-founded. -/
theorem isWellFoundedTree_and_treeRank_groupOrbitTreeRel_comap_subgroup_le
    {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]
    {G_seq : ℕ → OpenSubgroup G} (hG : Antitone G_seq) (H : Subgroup G) [MulAction G X]
    (hwfG : IsWellFoundedTree (GroupOrbitTreeRel G_seq X)) :
    IsWellFoundedTree
        (GroupOrbitTreeRel (fun n ↦ (G_seq n).comap H.subtype continuous_subtype_val) X) ∧
      treeRank (GroupOrbitTreeRel (fun n ↦ (G_seq n).comap H.subtype continuous_subtype_val) X) ≤
        treeRank (GroupOrbitTreeRel G_seq X) := by
  let H_seq : ℕ → OpenSubgroup H := fun n ↦ (G_seq n).comap H.subtype continuous_subtype_val
  have hH : Antitone H_seq := fun _ _ hmn _ hx ↦ hG hmn hx
  have hhom : ∀ n : ℕ,
      IsEquivHom (groupOrbitSeq H_seq X n) (groupOrbitSeq G_seq X n) id := fun n _ _ hxy ↦ by
    obtain ⟨h, hh, rfl⟩ := groupOrbitSeq_rel.mp hxy
    exact groupOrbitSeq_rel.mpr ⟨(h : G), hh, rfl⟩
  exact ⟨isWellFoundedTree_orbitTree_of_uniform_hom
      (antitone_groupOrbitSeq hH X) (antitone_groupOrbitSeq hG X) Function.injective_id hhom hwfG,
    treeRank_orbitTree_le_of_uniform_hom
      (antitone_groupOrbitSeq hH X) (antitone_groupOrbitSeq hG X) Function.injective_id hhom hwfG⟩

/-- For a non-archimedean CLI Polish group $G$, subgroup $H \le G$, discrete continuous $G$-space
$X$, and decreasing group neighborhood basis $\mathcal{G} = (G_n) \in \mathrm{dgnb}(G)$ with
$\mathcal{H} = (G_n \cap H)$, we have $\rho(T_{\mathcal{H}}^X) \le \rho(T_{\mathcal{G}}^X)$. -/
theorem treeRank_groupOrbitTreeRel_comap_subgroup_le
    {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [PolishSpace G]
    [NonarchimedeanGroup G] (hCLI : IsCLIGroup G) (H : Subgroup G)
    [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
    {G_seq : ℕ → OpenSubgroup G} (hG : IsDGNB G_seq) :
    treeRank (GroupOrbitTreeRel (fun n ↦ (G_seq n).comap H.subtype continuous_subtype_val) X) ≤
      treeRank (GroupOrbitTreeRel G_seq X) :=
  (isWellFoundedTree_and_treeRank_groupOrbitTreeRel_comap_subgroup_le hG.antitone H
    (hCLI.isWellFoundedTree_groupOrbitTreeRel hG)).2

private theorem continuousSMul_permSubgroup_nat (G : Subgroup (Equiv.Perm ℕ)) :
    ContinuousSMul G ℕ :=
  ⟨continuous_prod_of_discrete_right.mpr fun a ↦
    (Equiv.Perm.continuous_apply a).comp continuous_subtype_val⟩

private theorem firstCountableTopology_permSubgroup (G : Subgroup (Equiv.Perm ℕ)) :
    FirstCountableTopology G :=
  Topology.IsInducing.firstCountableTopology (f := ((↑) : G → Equiv.Perm ℕ)) ⟨rfl⟩

private theorem isWellFoundedTree_and_treeRank_quotient_le_nat
    (G : Subgroup (Equiv.Perm ℕ))
    (hwf : IsWellFoundedTree (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ)) (k : ℕ) :
    IsWellFoundedTree
        (GroupOrbitTreeRel (permSubgroupOpenSubgroup G)
          (G ⧸ (permSubgroupOpenSubgroup G k).toSubgroup)) ∧
      treeRank
          (GroupOrbitTreeRel (permSubgroupOpenSubgroup G)
            (G ⧸ (permSubgroupOpenSubgroup G k).toSubgroup)) ≤
        treeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) := by
  let G_seq := permSubgroupOpenSubgroup G
  have hanti : Antitone G_seq := (isDGNB_permSubgroupOpenSubgroup G).antitone
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsub : Subsingleton (G ⧸ (G_seq 0).toSubgroup) := ⟨fun q₁ q₂ ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      exact QuotientGroup.eq.mpr (by simp [G_seq])⟩
    have hemp : IsEmpty (GroupOrbitTree G_seq (G ⧸ (G_seq 0).toSubgroup)) :=
      ⟨fun s ↦ let ⟨x, _, y, _, hne⟩ := s.2.2; hne (Subsingleton.elim x y)⟩
    have hwf0 : IsWellFoundedTree (GroupOrbitTreeRel G_seq (G ⧸ (G_seq 0).toSubgroup)) :=
      ⟨fun s ↦ hemp.elim s⟩
    exact ⟨hwf0, by rw [(treeRank_eq_zero_iff hwf0).mpr hemp]; exact zero_le⟩
  · obtain ⟨hwf_pi, hrank_pi⟩ :=
      treeRank_orbitTreeRel_pi_fin_eq (X := ℕ) hk (antitone_groupOrbitSeq hanti ℕ) hwf
    let Gk_seq : ℕ → OpenSubgroup (Fin k → G) := fun n ↦
      { toSubgroup := Subgroup.pi Set.univ fun _ : Fin k ↦ (G_seq n).toSubgroup
        isOpen' := isOpen_set_pi Set.finite_univ fun _ _ ↦ (G_seq n).isOpen }
    have hGk_anti : Antitone Gk_seq := fun _ _ hmn f hf i hi ↦ hanti hmn (hf i hi)
    have hred_Gk : ∀ n : ℕ,
        IsEquivReduction (groupOrbitSeq Gk_seq (Fin k → ℕ) n)
          (piFinSetoidSeq k (groupOrbitSeq G_seq ℕ) n) id := fun n x y ↦ by
      simp only [id_eq, groupOrbitSeq_rel, piFinSetoidSeq_rel]
      refine ⟨fun ⟨f, hf, hfy⟩ i ↦ ⟨f i, hf i (Set.mem_univ i), congrFun hfy i⟩, fun hall ↦ ?_⟩
      choose f hf hfy using hall
      exact ⟨f, fun i _ ↦ hf i, funext hfy⟩
    have hiso_Gk := exists_treeIso_orbitTree_of_bijective_uniform_reduction
      (antitone_groupOrbitSeq hGk_anti (Fin k → ℕ))
      (antitone_dfinPiSetoidSeq fun _ : Fin k ↦ antitone_groupOrbitSeq hanti ℕ)
      Function.bijective_id hred_Gk
    have hwf_Gk : IsWellFoundedTree (GroupOrbitTreeRel Gk_seq (Fin k → ℕ)) :=
      hiso_Gk.isWellFoundedTree_iff.mpr hwf_pi
    let δ : G →* (Fin k → G) := MonoidHom.pi fun _ : Fin k ↦ MonoidHom.id G
    let Hk : Subgroup (Fin k → G) := δ.range
    let Hk_seq : ℕ → OpenSubgroup Hk :=
      fun n ↦ (Gk_seq n).comap Hk.subtype continuous_subtype_val
    obtain ⟨hwf_Hk, hrank_Hk⟩ :=
      isWellFoundedTree_and_treeRank_groupOrbitTreeRel_comap_subgroup_le hGk_anti Hk hwf_Gk
    have hHk_anti : Antitone Hk_seq := fun _ _ hmn _ hx ↦ hGk_anti hmn hx
    have hred_diag : ∀ n : ℕ,
        IsEquivReduction (groupOrbitSeq G_seq (Fin k → ℕ) n)
          (groupOrbitSeq Hk_seq (Fin k → ℕ) n) id := fun n x y ↦ by
      simp only [id_eq, groupOrbitSeq_rel]
      refine ⟨fun ⟨g, hg, hgy⟩ ↦ ⟨⟨δ g, ⟨g, rfl⟩⟩, fun _ _ ↦ hg, hgy⟩, ?_⟩
      rintro ⟨⟨_, ⟨g, rfl⟩⟩, hg, hgy⟩
      exact ⟨g, hg ⟨0, hk⟩ (Set.mem_univ _), hgy⟩
    have hiso_diag := exists_treeIso_orbitTree_of_bijective_uniform_reduction
      (antitone_groupOrbitSeq hanti (Fin k → ℕ))
      (antitone_groupOrbitSeq hHk_anti (Fin k → ℕ)) Function.bijective_id hred_diag
    have hwf_diag : IsWellFoundedTree (GroupOrbitTreeRel G_seq (Fin k → ℕ)) :=
      hiso_diag.isWellFoundedTree_iff.mpr hwf_Hk
    let θ : G ⧸ (G_seq k).toSubgroup → (Fin k → ℕ) := fun q ↦
      Quotient.liftOn' q (fun g : G ↦ fun i : Fin k ↦ (g : Equiv.Perm ℕ) i.1) fun g₁ g₂ hrel ↦ by
        funext i
        have hfix : ((g₁⁻¹ * g₂ : G) : Equiv.Perm ℕ) i.1 = i.1 :=
          (mem_permSubgroupOpenSubgroup_iff.mp (QuotientGroup.leftRel_apply.mp hrel)) i.1 i.2
        simpa [Equiv.Perm.mul_def] using (congrArg ((g₁ : Equiv.Perm ℕ) ·) hfix).symm
    have hθ_inj : Function.Injective θ := fun q₁ q₂ heq ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      refine QuotientGroup.eq.mpr (mem_permSubgroupOpenSubgroup_iff.mpr fun i hi ↦ ?_)
      have hi_eq : (g₁ : Equiv.Perm ℕ) i = (g₂ : Equiv.Perm ℕ) i := congrFun heq ⟨i, hi⟩
      change (g₁ : Equiv.Perm ℕ).symm ((g₂ : Equiv.Perm ℕ) i) = i
      rw [← hi_eq, Equiv.symm_apply_apply]
    have hθ_red : ∀ n : ℕ,
        IsEquivReduction (groupOrbitSeq G_seq (G ⧸ (G_seq k).toSubgroup) n)
          (groupOrbitSeq G_seq (Fin k → ℕ) n) θ := fun n q₁ q₂ ↦ by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      simp only [groupOrbitSeq_rel]
      refine ⟨fun ⟨u, hu, huq⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, huf⟩ ↦ ⟨u, hu, ?_⟩⟩
      · funext i
        have hfix := (mem_permSubgroupOpenSubgroup_iff.mp (QuotientGroup.eq.mp huq)) i.1 i.2
        change (u : Equiv.Perm ℕ) ((g₁ : Equiv.Perm ℕ) i.1) = (g₂ : Equiv.Perm ℕ) i.1
        simpa [Equiv.Perm.mul_def] using (congrArg (((u * g₁ : G) : Equiv.Perm ℕ) ·) hfix).symm
      · refine QuotientGroup.eq.mpr (mem_permSubgroupOpenSubgroup_iff.mpr fun i hi ↦ ?_)
        have hi_eq : ((u * g₁ : G) : Equiv.Perm ℕ) i = (g₂ : Equiv.Perm ℕ) i :=
          congrFun huf ⟨i, hi⟩
        change ((u * g₁ : G) : Equiv.Perm ℕ).symm ((g₂ : Equiv.Perm ℕ) i) = i
        rw [← hi_eq, Equiv.symm_apply_apply]
    refine ⟨isWellFoundedTree_orbitTree_of_uniform_hom
        (antitone_groupOrbitSeq hanti _) (antitone_groupOrbitSeq hanti _)
        hθ_inj (fun n ↦ (hθ_red n).isEquivHom) hwf_diag, ?_⟩
    calc treeRank (GroupOrbitTreeRel G_seq (G ⧸ (G_seq k).toSubgroup))
        ≤ treeRank (GroupOrbitTreeRel G_seq (Fin k → ℕ)) :=
          treeRank_orbitTree_le_of_uniform_hom
            (antitone_groupOrbitSeq hanti _) (antitone_groupOrbitSeq hanti _)
            hθ_inj (fun n ↦ (hθ_red n).isEquivHom) hwf_diag
      _ = treeRank (GroupOrbitTreeRel Hk_seq (Fin k → ℕ)) := treeRank_eq_of_treeIso hiso_diag
      _ ≤ treeRank (GroupOrbitTreeRel Gk_seq (Fin k → ℕ)) := hrank_Hk
      _ = treeRank (OrbitTreeRel (E := piFinSetoidSeq k (groupOrbitSeq G_seq ℕ))) :=
          treeRank_eq_of_treeIso hiso_Gk
      _ = treeRank (GroupOrbitTreeRel G_seq ℕ) := hrank_pi

/-- A closed subgroup $G \le \mathrm{Sym}(\mathbb{N})$ is CLI if and only if its natural-action
orbit tree $T_{\mathcal{G}}^{\mathbb{N}}$ is well-founded. -/
theorem isCLIGroup_permSubgroup_iff_isWellFoundedTree_nat {G : Subgroup (Equiv.Perm ℕ)}
    (hG : IsClosed (G : Set (Equiv.Perm ℕ))) :
    IsCLIGroup G ↔
      IsWellFoundedTree (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) := by
  have _ : PolishSpace G := hG.polishSpace
  have _ : ContinuousSMul G ℕ := continuousSMul_permSubgroup_nat G
  have hdgnb := isDGNB_permSubgroupOpenSubgroup G
  refine ⟨fun hCLI ↦ hCLI.isWellFoundedTree_groupOrbitTreeRel hdgnb, fun hwf ↦ ?_⟩
  rw [isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hdgnb, isWellFoundedTree_canonCosetSpace_iff]
  exact fun k ↦ (isWellFoundedTree_and_treeRank_quotient_le_nat G hwf k).1

/-- For any closed subgroup $G \le \mathrm{Sym}(\mathbb{N})$, the canonical basis rank
$\rho(\mathcal{G})$ of $\mathcal{G} = (G_{\langle n \rangle})$ equals the natural-action orbit-tree
rank $\rho(T_{\mathcal{G}}^{\mathbb{N}})$. -/
theorem dgnbRank_permSubgroupOpenSubgroup_eq_treeRank_nat {G : Subgroup (Equiv.Perm ℕ)}
    (hG : IsClosed (G : Set (Equiv.Perm ℕ))) :
    dgnbRank (permSubgroupOpenSubgroup G) =
      treeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) := by
  have _ : PolishSpace G := hG.polishSpace
  have _ : ContinuousSMul G ℕ := continuousSMul_permSubgroup_nat G
  have hdgnb := isDGNB_permSubgroupOpenSubgroup G
  by_cases hwf : IsWellFoundedTree (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ)
  · have hCLI : IsCLIGroup G := (isCLIGroup_permSubgroup_iff_isWellFoundedTree_nat hG).mpr hwf
    have hwfC := hCLI.isWellFoundedTree_groupOrbitTreeRel hdgnb
      (X := CanonCosetSpace (permSubgroupOpenSubgroup G))
    refine le_antisymm ?_ (treeRank_groupOrbitTreeRel_le_dgnbRank hCLI hdgnb)
    rw [dgnbRank_eq_iSup hwfC]
    exact Ordinal.iSup_le fun k ↦ (isWellFoundedTree_and_treeRank_quotient_le_nat G hwf k).2
  · have hnotC : ¬ IsWellFoundedTree
        (GroupOrbitTreeRel (permSubgroupOpenSubgroup G)
          (CanonCosetSpace (permSubgroupOpenSubgroup G))) :=
      fun hwfC ↦ hwf ((isCLIGroup_permSubgroup_iff_isWellFoundedTree_nat hG).mp
        ((isCLIGroup_iff_isWellFoundedTree_canonCosetSpace hdgnb).mpr hwfC))
    rw [dgnbRank_def, treeRank_def, treeRank_def,
      relRank_of_not_wellFounded hnotC, relRank_of_not_wellFounded hwf]

end SubactionAndHighestTree

/-! ### 2. Stabilizer Neighborhood Rank and Group Rank Formulas -/

section StabilizerRankFormulas

private theorem inter_conj_permSubgroupOpenSubgroup_eq {G : Subgroup (Equiv.Perm ℕ)}
    {n m : ℕ} (hnm : n ≤ m) {g : G} (hg : g ∈ permSubgroupOpenSubgroup G n) :
    (permSubgroupOpenSubgroup G n : Set G) ∩
        ((fun x : G ↦ g * x * g⁻¹) '' (permSubgroupOpenSubgroup G m : Set G)) =
      (fun x : G ↦ g * x * g⁻¹) '' (permSubgroupOpenSubgroup G m : Set G) := by
  refine Set.inter_eq_right.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (permSubgroupOpenSubgroup G n).toSubgroup.mul_mem
    ((permSubgroupOpenSubgroup G n).toSubgroup.mul_mem hg
      ((isDGNB_permSubgroupOpenSubgroup G).antitone hnm hx))
    ((permSubgroupOpenSubgroup G n).toSubgroup.inv_mem hg)

private theorem nhdsRank_permPointStabilizer_conj_eq (G : Subgroup (Equiv.Perm ℕ))
    (g : G) (a m : ℕ) :
    nhdsRank G (permPointStabilizer G a : Set G)
        ((fun x : G ↦ g * x * g⁻¹) '' (permSubgroupOpenSubgroup G m : Set G)) =
      nhdsRank G (permPointStabilizer G (g⁻¹ • a) : Set G)
        (permSubgroupOpenSubgroup G m : Set G) := by
  rw [← nhdsRank_conj_inv_left g (permPointStabilizer G a : Set G),
    coe_permPointStabilizer, inv_conj_stabilizer_eq, ← coe_permPointStabilizer]

/-- For any subgroup $G \le \mathrm{Sym}(\mathbb{N})$, ordinal $\alpha > 0$, and $a, n \in
\mathbb{N}$, $\mathrm{rk}(G_a, G_{\langle n \rangle}) \le \alpha$ holds if and only if there exists
$m \ge n$ such that $\mathrm{rk}(G_b, G_{\langle m \rangle}) < \alpha$ for every $b$ in the
$G_{\langle n \rangle}$-orbit of $a$. -/
theorem nhdsRank_permPointStabilizer_le_coe_iff (G : Subgroup (Equiv.Perm ℕ))
    {α : Ordinal.{0}} (hα : 0 < α) (a n : ℕ) :
    nhdsRank G (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) ≤
        (α : WithTop Ordinal.{0}) ↔
      ∃ m ≥ n, ∀ b ∈ equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a,
        nhdsRank G (permPointStabilizer G b : Set G) (permSubgroupOpenSubgroup G m : Set G) <
          (α : WithTop Ordinal.{0}) := by
  rw [nhdsRank_le_coe_pos_iff hα]
  constructor
  · rintro ⟨W, hW, hall⟩
    obtain ⟨m₀, hm₀⟩ := (isDGNB_permSubgroupOpenSubgroup G).exists_subset hW.mem_nhds_one
    let m : ℕ := max n m₀
    have hnm : n ≤ m := le_max_left n m₀
    have hmW : (permSubgroupOpenSubgroup G m : Set G) ⊆ W :=
      (SetLike.coe_subset_coe.mpr
        ((isDGNB_permSubgroupOpenSubgroup G).antitone (le_max_right n m₀))).trans hm₀
    refine ⟨m, hnm, fun b hb ↦ ?_⟩
    obtain ⟨h, hh, rfl⟩ := groupOrbitSeq_rel.mp hb
    let g : G := h⁻¹
    have hg : g ∈ permSubgroupOpenSubgroup G n :=
      (permSubgroupOpenSubgroup G n).toSubgroup.inv_mem hh
    have hgb : g⁻¹ • a = h • a := by simp [g]
    rw [← hgb, ← nhdsRank_permPointStabilizer_conj_eq G g a m,
      ← inter_conj_permSubgroupOpenSubgroup_eq hnm hg]
    exact (nhdsRank_anti_mono Subset.rfl
      (Set.inter_subset_inter_right _ (Set.image_mono hmW))).trans_lt (hall g hg)
  · rintro ⟨m, hnm, hall⟩
    refine ⟨(permSubgroupOpenSubgroup G m : Set G),
      isOpenNhdsOne_coe_openSubgroup _, fun g hg ↦ ?_⟩
    rw [inter_conj_permSubgroupOpenSubgroup_eq hnm hg,
      nhdsRank_permPointStabilizer_conj_eq G g a m]
    exact hall (g⁻¹ • a) (groupOrbitSeq_rel.mpr
      ⟨g⁻¹, (permSubgroupOpenSubgroup G n).toSubgroup.inv_mem hg, rfl⟩)

/-- Strict-level variant of `nhdsRank_permPointStabilizer_le_coe_iff` producing $m > n$. -/
theorem nhdsRank_permPointStabilizer_le_coe_iff_exists_gt (G : Subgroup (Equiv.Perm ℕ))
    {α : Ordinal.{0}} (hα : 0 < α) (a n : ℕ) :
    nhdsRank G (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) ≤
        (α : WithTop Ordinal.{0}) ↔
      ∃ m > n, ∀ b ∈ equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a,
        nhdsRank G (permPointStabilizer G b : Set G) (permSubgroupOpenSubgroup G m : Set G) <
          (α : WithTop Ordinal.{0}) := by
  rw [nhdsRank_permPointStabilizer_le_coe_iff G hα a n]
  refine ⟨fun ⟨m, hnm, hall⟩ ↦ ⟨m + 1, by omega, fun b hb ↦ ?_⟩,
    fun ⟨m, hnm, hall⟩ ↦ ⟨m, hnm.le, hall⟩⟩
  exact (nhdsRank_anti_mono Subset.rfl
    ((isDGNB_permSubgroupOpenSubgroup G).antitone (Nat.le_succ m))).trans_lt (hall b hb)

/-- Orbit-notation variant of `nhdsRank_permPointStabilizer_le_coe_iff` using `MulAction.orbit`. -/
theorem nhdsRank_permPointStabilizer_le_coe_iff_orbit (G : Subgroup (Equiv.Perm ℕ))
    {α : Ordinal.{0}} (hα : 0 < α) (a n : ℕ) :
    nhdsRank G (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) ≤
        (α : WithTop Ordinal.{0}) ↔
      ∃ m ≥ n, ∀ b ∈ MulAction.orbit (permSubgroupOpenSubgroup G n).toSubgroup a,
        nhdsRank G (permPointStabilizer G b : Set G) (permSubgroupOpenSubgroup G m : Set G) <
          (α : WithTop Ordinal.{0}) := by
  rw [← equivClass_groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n a]
  exact nhdsRank_permPointStabilizer_le_coe_iff G hα a n

/-- For any subgroup $G \le \mathrm{Sym}(\mathbb{N})$,
$\mathrm{rk}(G) = \bigsqcup_{a \in \mathbb{N}} (\mathrm{rk}(G_a, G) + 1)$. -/
theorem groupRk_permSubgroup_eq_iSup (G : Subgroup (Equiv.Perm ℕ)) :
    groupRk G = ⨆ a : ℕ, (nhdsRank G (permPointStabilizer G a : Set G) Set.univ + 1) := by
  rw [groupRk_def]
  refine le_antisymm (iSup_le fun ⟨V, hV⟩ ↦ ?_) (iSup_le fun a ↦ ?_)
  · obtain ⟨m₀, hm₀⟩ := (isDGNB_permSubgroupOpenSubgroup G).exists_subset hV.mem_nhds_one
    let m : ℕ := m₀ + 1
    have hm_pos : 0 < m := Nat.succ_pos m₀
    have hmV : (permSubgroupOpenSubgroup G m : Set G) ⊆ V :=
      (SetLike.coe_subset_coe.mpr
        ((isDGNB_permSubgroupOpenSubgroup G).antitone (Nat.le_succ m₀))).trans hm₀
    have hle₁ := nhdsRank_anti_mono hmV (Subset.rfl : (Set.univ : Set G) ⊆ Set.univ)
    have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm_pos.ne'
    have hle₂ : nhdsRank G (permSubgroupOpenSubgroup G m : Set G) Set.univ ≤
        (Finset.range m).sup' hne
          (fun i ↦ nhdsRank G (permPointStabilizer G i : Set G) Set.univ) := by
      rw [coe_permSubgroupOpenSubgroup_eq_biInter G m]
      exact nhdsRank_biInter_range_le hm_pos (fun i ↦ (permPointStabilizer G i : Set G)) Set.univ
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne
      (fun i ↦ nhdsRank G (permPointStabilizer G i : Set G) Set.univ)
    exact (add_le_add_left ((hle₁.trans hle₂).trans_eq hi₀) 1).trans
      (le_iSup (fun a : ℕ ↦ nhdsRank G (permPointStabilizer G a : Set G) Set.univ + 1) i₀)
  · exact le_iSup (fun V : { V : Set G // IsOpenNhdsOne V } ↦ nhdsRank G V.1 Set.univ + 1)
      ⟨(permPointStabilizer G a : Set G), isOpenNhdsOne_coe_openSubgroup _⟩

end StabilizerRankFormulas

/-! ### 3. Orbit-Tree Node Rank vs. Stabilizer Neighborhood Rank -/

section NodeRankAndStabilizerRank

private theorem acc_of_acc_rel_level_gt {T : Type*} {r : T → T → Prop} (hr : IsTree r)
    {s : T} {m : ℕ} (hsm : treeLength r s < m)
    (hall : ∀ u : T, r s u → treeLength r u = m → Acc (fun x y : T ↦ r y x) u) :
    Acc (fun x y : T ↦ r y x) s := by
  suffices ∀ (d : ℕ) (v : T), (s = v ∨ r s v) → m - treeLength r v = d →
      treeLength r v ≤ m → Acc (fun x y : T ↦ r y x) v from
    this (m - treeLength r s) s (Or.inl rfl) rfl hsm.le
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro v hsv hd hvm
    rcases eq_or_lt_of_le hvm with heq | hlt
    · rcases hsv with rfl | hrsv
      · omega
      · exact hall v hrsv heq
    · refine Acc.intro v fun w hvw ↦ ?_
      have hv_lt_w := hr.treeLength_lt_of_rel hvw
      have hrsw : r s w := hsv.elim (fun h ↦ h ▸ hvw) (fun hrsv ↦ hr.trans hrsv hvw)
      rcases le_or_gt (treeLength r w) m with hwm | hmw
      · exact ih (m - treeLength r w) (by omega) w (Or.inr hrsw) rfl hwm
      · obtain ⟨u, ⟨hruw, hu_len⟩, -⟩ := hr.existsUnique_rel_of_lt_treeLength w hmw
        have hrsu : r s u := by
          rcases hr.pred_total hrsw hruw with rfl | hrsu | hrus
          · omega
          · exact hrsu
          · have := hr.treeLength_lt_of_rel hrus; omega
        exact (hall u hrsu hu_len).inv hruw

private theorem treeNodeRank_eq_of_acc {T : Type*} {r : T → T → Prop} {s : T}
    (hs : Acc (fun x y : T ↦ r y x) s) :
    treeNodeRank r s = ⨆ t : {t : T // r s t}, Order.succ (treeNodeRank r t.1) := by
  rw [treeNodeRank_def, relNodeRank_of_acc hs, hs.rank_eq]
  exact iSup_congr fun t ↦ by rw [treeNodeRank_def, relNodeRank_of_acc (hs.inv t.2)]

private theorem treeNodeRank_lt_of_rel_of_acc {T : Type*} {r : T → T → Prop} {s t : T}
    (hs : Acc (fun x y : T ↦ r y x) s) (hst : r s t) :
    treeNodeRank r t < treeNodeRank r s := by
  rw [treeNodeRank_def, treeNodeRank_def, relNodeRank_of_acc (hs.inv hst), relNodeRank_of_acc hs]
  exact hs.rank_lt_of_rel hst

private theorem treeNodeRank_eq_iSup_succ_length_of_acc {T : Type*} {r : T → T → Prop}
    (hr : IsTree r) {s : T} (hs : Acc (fun x y : T ↦ r y x) s) :
    treeNodeRank r s =
      ⨆ t : {t : T // r s t ∧ treeLength r t = treeLength r s + 1},
        Order.succ (treeNodeRank r t.1) := by
  rw [treeNodeRank_eq_of_acc hs]
  refine le_antisymm (Ordinal.iSup_le fun u ↦ ?_) (Ordinal.iSup_le fun t ↦ ?_)
  · obtain ⟨t, hst, htl, htu⟩ := hr.exists_succ_length_le_of_rel u.2
    have hle : Order.succ (treeNodeRank r u.1) ≤ Order.succ (treeNodeRank r t) :=
      htu.elim (fun h ↦ h ▸ le_rfl) fun htu' ↦
        Order.succ_le_succ (treeNodeRank_lt_of_rel_of_acc (hs.inv hst) htu').le
    exact hle.trans (Ordinal.le_iSup
      (fun x : {x : T // r s x ∧ treeLength r x = treeLength r s + 1} ↦
        Order.succ (treeNodeRank r x.1)) ⟨t, hst, htl⟩)
  · exact Ordinal.le_iSup (fun u : {u : T // r s u} ↦ Order.succ (treeNodeRank r u.1)) ⟨t.1, t.2.1⟩

private theorem treeNodeRank_le_iSup_rel_level_add_of_acc {T : Type*} {r : T → T → Prop}
    (hr : IsTree r) {s : T} (hs : Acc (fun x y : T ↦ r y x) s) {n m : ℕ}
    (hn : treeLength r s = n) (hnm : n < m) :
    treeNodeRank r s ≤
      (⨆ t : {t : T // r s t ∧ treeLength r t = m}, Order.succ (treeNodeRank r t.1)) +
        ((m - n - 1 : ℕ) : Ordinal) := by
  let S : Ordinal :=
    ⨆ t : {t : T // r s t ∧ treeLength r t = m}, Order.succ (treeNodeRank r t.1)
  have hstep : ∀ (d : ℕ) (u : T), (s = u ∨ r s u) →
      treeLength r u + (d + 1) = m → treeNodeRank r u ≤ S + (d : Ordinal) := by
    intro d
    induction d with
    | zero =>
      intro u hsu hlen
      have hu_acc : Acc (fun x y : T ↦ r y x) u := hsu.elim (fun h ↦ h ▸ hs) hs.inv
      rw [Nat.cast_zero, add_zero, treeNodeRank_eq_iSup_succ_length_of_acc hr hu_acc]
      refine Ordinal.iSup_le fun v ↦ ?_
      have hsv : r s v.1 := hsu.elim (fun h ↦ h ▸ v.2.1) fun hrsu ↦ hr.trans hrsu v.2.1
      exact Ordinal.le_iSup
        (fun x : {x : T // r s x ∧ treeLength r x = m} ↦ Order.succ (treeNodeRank r x.1))
        ⟨v.1, hsv, by have := v.2.2; omega⟩
    | succ d ih =>
      intro u hsu hlen
      have hu_acc : Acc (fun x y : T ↦ r y x) u := hsu.elim (fun h ↦ h ▸ hs) hs.inv
      rw [treeNodeRank_eq_iSup_succ_length_of_acc hr hu_acc]
      refine Ordinal.iSup_le fun v ↦ ?_
      have hsv : s = v.1 ∨ r s v.1 :=
        Or.inr (hsu.elim (fun h ↦ h ▸ v.2.1) fun hrsu ↦ hr.trans hrsu v.2.1)
      calc Order.succ (treeNodeRank r v.1)
          ≤ Order.succ (S + (d : Ordinal)) :=
            Order.succ_le_succ (ih v.1 hsv (by have := v.2.2; omega))
        _ = S + ((d + 1 : ℕ) : Ordinal) := by
            rw [Order.succ_eq_add_one, add_assoc, Nat.cast_add, Nat.cast_one]
  exact hstep (m - n - 1) s (Or.inl rfl) (by omega)

private theorem treeNodeRank_add_nat_le_of_rel_level_of_acc {T : Type*} {r : T → T → Prop}
    (hr : IsTree r) {s : T} (hs : Acc (fun x y : T ↦ r y x) s) {n : ℕ}
    (hn : treeLength r s = n) :
    ∀ {d : ℕ} {t : T}, r s t → treeLength r t = n + d →
      treeNodeRank r t + (d : Ordinal) ≤ treeNodeRank r s := by
  intro d
  induction d with
  | zero => intro t hst hlen; have := hr.treeLength_lt_of_rel hst; omega
  | succ d ih =>
    intro t hst hlen
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simpa using Order.add_one_le_of_lt (treeNodeRank_lt_of_rel_of_acc hs hst)
    · obtain ⟨u, ⟨hrut, hu_len⟩, -⟩ :=
        hr.existsUnique_rel_of_lt_treeLength t (show n + d < treeLength r t by omega)
      have hrsu : r s u := by
        rcases hr.pred_total hst hrut with rfl | hrsu | hrus
        · omega
        · exact hrsu
        · have := hr.treeLength_lt_of_rel hrus; omega
      have ht_le_u := Order.add_one_le_of_lt (treeNodeRank_lt_of_rel_of_acc (hs.inv hrsu) hrut)
      have hcast : ((d + 1 : ℕ) : Ordinal) = 1 + (d : Ordinal) := by
        rw [Nat.add_comm d 1, Nat.cast_add, Nat.cast_one]
      rw [hcast, ← add_assoc]
      exact ((add_natCast_le_add_natCast_iff d).mpr ht_le_u).trans (ih hrsu hu_len)

private theorem not_isNonsingleton_of_permSubgroupOpenSubgroup_subset
    {G : Subgroup (Equiv.Perm ℕ)} {n a : ℕ}
    (hsub : (permSubgroupOpenSubgroup G n : Set G) ⊆ (permPointStabilizer G a : Set G)) :
    ¬ IsNonsingletonEquivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n)
        (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a) := by
  rw [isNonsingletonEquivClass_equivClass_iff]
  rintro ⟨y, hy_ne, hy_rel⟩
  obtain ⟨g, hg, rfl⟩ := groupOrbitSeq_rel.mp hy_rel
  exact hy_ne (hsub hg)

private theorem permSubgroupOpenSubgroup_subset_of_not_isNonsingleton
    {G : Subgroup (Equiv.Perm ℕ)} {n a : ℕ}
    (hnot : ¬ IsNonsingletonEquivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n)
        (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a)) :
    (permSubgroupOpenSubgroup G n : Set G) ⊆ (permPointStabilizer G a : Set G) := by
  intro g hg
  rw [SetLike.mem_coe, mem_permPointStabilizer_iff]
  by_contra hne
  exact hnot (isNonsingletonEquivClass_equivClass_iff.mpr
    ⟨g • a, hne, groupOrbitSeq_rel.mpr ⟨g, hg, rfl⟩⟩)

/-- Every node $(n, G_{\langle n \rangle} \cdot a) \in T_{\mathcal{G}}^{\mathbb{N}}$ whose
stabilizer neighborhood rank $\mathrm{rk}(G_a, G_{\langle n \rangle})$ is bounded by an ordinal
$\beta$ is accessible in $T_{\mathcal{G}}^{\mathbb{N}}$. -/
theorem acc_of_nhdsRankLE_permPointStabilizer {G : Subgroup (Equiv.Perm ℕ)} {β : Ordinal.{0}} :
    ∀ {n a : ℕ} (s : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ),
      s.val = (n, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a) →
      nhdsRankLE (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) β →
      Acc (fun x y ↦ GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ y x) s := by
  have hanti := antitone_groupOrbitSeq (isDGNB_permSubgroupOpenSubgroup G).antitone ℕ
  have hr := isTree_groupOrbitTreeRel (isDGNB_permSubgroupOpenSubgroup G).antitone ℕ
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro n a s hs hrk
    have hs1 : s.val.1 = n := congrArg Prod.fst hs
    have hs2 : s.val.2 = equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a :=
      congrArg Prod.snd hs
    rcases eq_or_ne β 0 with rfl | hβ0
    · rw [nhdsRankLE_zero_iff] at hrk
      have hns : IsNonsingletonEquivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n)
          (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a) := by
        simpa [hs1, hs2] using s.2
      exact (not_isNonsingleton_of_permSubgroupOpenSubgroup_subset hrk hns).elim
    · have hβ_pos : 0 < β := lt_of_le_of_ne zero_le hβ0.symm
      obtain ⟨m, hnm, hall⟩ := (nhdsRank_permPointStabilizer_le_coe_iff_exists_gt G hβ_pos a n).mp
        (nhdsRank_le_coe_iff.mpr hrk)
      have hs_len : treeLength (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s = n :=
        (treeLength_orbitTreeRel hanti s).trans hs1
      refine acc_of_acc_rel_level_gt hr (hs_len ▸ hnm) fun u hsu hu_len ↦ ?_
      have hu1 : u.val.1 = m := (treeLength_orbitTreeRel hanti u).symm.trans hu_len
      obtain ⟨b, hb⟩ := u.2.2.nonempty
      have hb_orbit : b ∈ equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a := by
        rw [← hs2]; exact hsu.2 hb
      have hu_val : u.val = (m, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ m) b) :=
        Prod.ext hu1 (hu1 ▸ eq_equivClass_of_mem u.2.1 hb)
      obtain ⟨γ, hγ, hγrk⟩ := nhdsRank_lt_coe_iff.mp (hall b hb_orbit)
      exact ih γ hγ u hu_val hγrk

/-- If every point stabilizer $G_a$ has $\mathrm{rk}(G_a, G) < \infty$, then the natural-action
orbit tree $T_{\mathcal{G}}^{\mathbb{N}}$ is well-founded. -/
theorem isWellFoundedTree_of_forall_nhdsRank_permPointStabilizer_lt_top
    {G : Subgroup (Equiv.Perm ℕ)}
    (hall : ∀ a : ℕ, nhdsRank G (permPointStabilizer G a : Set G) Set.univ < ⊤) :
    IsWellFoundedTree (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) := by
  refine ⟨fun s ↦ ?_⟩
  obtain ⟨a, ha⟩ := s.2.1
  have hrk_lt : nhdsRank G (permPointStabilizer G a : Set G)
      (permSubgroupOpenSubgroup G s.val.1 : Set G) < ⊤ :=
    (nhdsRank_anti_mono Subset.rfl (Set.subset_univ _)).trans_lt (hall a)
  cases h : nhdsRank G (permPointStabilizer G a : Set G)
      (permSubgroupOpenSubgroup G s.val.1 : Set G) with
  | top => rw [h] at hrk_lt; exact (lt_irrefl ⊤ hrk_lt).elim
  | coe β =>
    exact acc_of_nhdsRankLE_permPointStabilizer s (Prod.ext rfl ha) (nhdsRank_le_coe_iff.mp h.le)

/-- Every $\beta$-balanced closed subgroup $G \le \mathrm{Sym}(\mathbb{N})$ is a CLI group. -/
theorem isCLIGroup_of_isBalancedGroup_permSubgroup {G : Subgroup (Equiv.Perm ℕ)}
    (hG : IsClosed (G : Set (Equiv.Perm ℕ))) {β : Ordinal.{0}} (hbal : IsBalancedGroup G β) :
    IsCLIGroup G := by
  refine (isCLIGroup_permSubgroup_iff_isWellFoundedTree_nat hG).mpr
    (isWellFoundedTree_of_forall_nhdsRank_permPointStabilizer_lt_top fun a ↦ ?_)
  obtain ⟨γ, _, hγ⟩ := isBalancedGroup_iff_forall_isOpenNhdsOne.mp hbal
    (permPointStabilizer G a : Set G) (isOpenNhdsOne_coe_openSubgroup _)
  exact (nhdsRank_le_coe_iff.mpr hγ).trans_lt (WithTop.coe_lt_top γ)

/-- Unified transfinite correspondence for all ordinals $\delta$: a node
$s = (n, G_{\langle n \rangle} \cdot a) \in T_{\mathcal{G}}^{\mathbb{N}}$ is accessible with
$\rho_T(s) < \omega \cdot (\delta + 1)$ if and only if
$\mathrm{rk}(G_a, G_{\langle n \rangle}) \le 1 + \delta$. -/
theorem acc_and_treeNodeRank_lt_omega_mul_add_one_iff (G : Subgroup (Equiv.Perm ℕ))
    (δ : Ordinal.{0}) :
    ∀ {n a : ℕ} (s : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ),
      s.val = (n, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a) →
      ((Acc (fun x y ↦ GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ y x) s ∧
          treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s <
            Ordinal.omega0 * (δ + 1)) ↔
        nhdsRank G (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) ≤
          ((1 + δ : Ordinal.{0}) : WithTop Ordinal.{0})) := by
  have hanti := antitone_groupOrbitSeq (isDGNB_permSubgroupOpenSubgroup G).antitone ℕ
  have hr := isTree_groupOrbitTreeRel (isDGNB_permSubgroupOpenSubgroup G).antitone ℕ
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro n a s hs
    have hs1 : s.val.1 = n := congrArg Prod.fst hs
    have hs2 : s.val.2 = equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a :=
      congrArg Prod.snd hs
    have hs_len : treeLength (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s = n :=
      (treeLength_orbitTreeRel hanti s).trans hs1
    have h1δ_pos : (0 : Ordinal.{0}) < 1 + δ := lt_of_lt_of_le zero_lt_one le_self_add
    have hmul_eq : Ordinal.omega0 * (δ + 1) = Ordinal.omega0 * δ + Ordinal.omega0 := by
      rw [← Order.succ_eq_add_one, Ordinal.mul_succ]
    constructor
    · rintro ⟨hacc, hlt⟩
      rw [hmul_eq] at hlt
      obtain ⟨r, hr_lt, hr_le⟩ := (Ordinal.lt_add_iff Ordinal.omega0_ne_zero).mp hlt
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hr_lt
      have hlt_k1 : treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s <
          Ordinal.omega0 * δ + ((k + 1 : ℕ) : Ordinal.{0}) :=
        hr_le.trans_lt ((add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k)))
      refine (nhdsRank_permPointStabilizer_le_coe_iff G h1δ_pos a n).mpr
        ⟨n + (k + 1), Nat.le_add_right n (k + 1), fun b hb ↦ ?_⟩
      by_cases hns : IsNonsingletonEquivClass
          (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ (n + (k + 1)))
          (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ (n + (k + 1))) b)
      · let t : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ :=
          ⟨(n + (k + 1),
            equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ (n + (k + 1))) b), hns⟩
        have hst : GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ s t := by
          refine ⟨by change s.val.1 < n + (k + 1); rw [hs1]; omega, ?_⟩
          change equivClass _ b ⊆ s.val.2
          rw [hs2, eq_equivClass_of_mem ⟨a, rfl⟩ hb]
          exact equivClass_mono (hanti (Nat.le_add_right n (k + 1))) b
        have ht_len :
            treeLength (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) t = n + (k + 1) :=
          treeLength_orbitTreeRel hanti t
        have hle_t := treeNodeRank_add_nat_le_of_rel_level_of_acc hr hacc hs_len hst ht_len
        have ht_lt : treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) t <
            Ordinal.omega0 * δ :=
          (add_natCast_lt_add_natCast_iff (k + 1)).mp (hle_t.trans_lt hlt_k1)
        let β : Ordinal.{0} :=
          treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) t / Ordinal.omega0
        have hβδ : β < δ := (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp ht_lt
        have ht_succ : treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) t <
            Ordinal.omega0 * (β + 1) := by
          rw [← Order.succ_eq_add_one]
          exact Ordinal.lt_mul_succ_div _ Ordinal.omega0_ne_zero
        exact ((ih β hβδ t rfl).mp ⟨hacc.inv hst, ht_succ⟩).trans_lt
          (WithTop.coe_lt_coe.mpr ((add_lt_add_iff_left 1).mpr hβδ))
      · rw [nhdsRank_eq_zero_iff.mpr (permSubgroupOpenSubgroup_subset_of_not_isNonsingleton hns)]
        exact WithTop.coe_lt_coe.mpr h1δ_pos
    · intro hrk
      have hacc := acc_of_nhdsRankLE_permPointStabilizer s hs (nhdsRank_le_coe_iff.mp hrk)
      refine ⟨hacc, ?_⟩
      obtain ⟨m, hnm, hall⟩ :=
        (nhdsRank_permPointStabilizer_le_coe_iff_exists_gt G h1δ_pos a n).mp hrk
      have hsup_le : (⨆ t : {t : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ //
            GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ s t ∧
              treeLength (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) t = m},
          Order.succ (treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) t.1)) ≤
            Ordinal.omega0 * δ := by
        refine Ordinal.iSup_le fun ⟨t, hst, ht_len⟩ ↦ ?_
        have ht1 : t.val.1 = m := (treeLength_orbitTreeRel hanti t).symm.trans ht_len
        obtain ⟨b, hb⟩ := t.2.2.nonempty
        have hb_orb : b ∈ equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a := by
          rw [← hs2]; exact hst.2 hb
        obtain ⟨γ, hγ, hγrk⟩ := nhdsRank_lt_coe_iff.mp (hall b hb_orb)
        rcases eq_or_ne γ 0 with rfl | hγ0
        · have hsub := (nhdsRankLE_zero_iff _ _).mp hγrk
          have ht2 : t.val.2 = equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ m) b :=
            ht1 ▸ eq_equivClass_of_mem t.2.1 hb
          have ht_ns : IsNonsingletonEquivClass
              (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ m)
              (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ m) b) := by
            simpa [ht1, ht2] using t.2
          exact (not_isNonsingleton_of_permSubgroupOpenSubgroup_subset hsub ht_ns).elim
        · have h1γ : (1 : Ordinal.{0}) ≤ γ := by
            simpa [Order.succ_eq_add_one] using
              Order.succ_le_of_lt (lt_of_le_of_ne zero_le hγ0.symm)
          let β : Ordinal.{0} := γ - 1
          have hγ_eq : 1 + β = γ := Ordinal.add_sub_cancel_of_le h1γ
          have hβδ : β < δ := (add_lt_add_iff_left 1).mp (hγ_eq.symm ▸ hγ)
          have ht_val : t.val =
              (m, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ m) b) :=
            Prod.ext ht1 (ht1 ▸ eq_equivClass_of_mem t.2.1 hb)
          have ht_lt :=
            ((ih β hβδ t ht_val).mpr (nhdsRank_le_coe_iff.mpr (hγ_eq.symm ▸ hγrk))).2
          exact Order.succ_le_of_lt
            (ht_lt.trans_le (mul_le_mul_right (Order.add_one_le_of_lt hβδ) Ordinal.omega0))
      have hle := treeNodeRank_le_iSup_rel_level_add_of_acc hr hacc hs_len hnm
      rw [hmul_eq]
      exact (hle.trans (add_le_add_left hsup_le _)).trans_lt
        ((isNormal_add_right _).strictMono (Ordinal.natCast_lt_omega0 _))

/-- For any subgroup $G \le \mathrm{Sym}(\mathbb{N})$, $l \ge 1$, and node
$s = (n, G_{\langle n \rangle} \cdot a) \in T_{\mathcal{G}}^{\mathbb{N}}$, $s$ is
accessible with $\rho_T(s) < \omega \cdot l$ iff
$\mathrm{rk}(G_a, G_{\langle n \rangle}) \le l$. -/
theorem acc_and_treeNodeRank_lt_omega_mul_nat_iff (G : Subgroup (Equiv.Perm ℕ))
    {l : ℕ} (hl : 1 ≤ l) {n a : ℕ} (s : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ)
    (hs : s.val = (n, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a)) :
    (Acc (fun x y ↦ GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ y x) s ∧
        treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s <
          Ordinal.omega0 * (l : Ordinal.{0})) ↔
      nhdsRank G (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) ≤
        ((l : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  have hl_eq : ((l - 1 : ℕ) : Ordinal.{0}) + 1 = (l : Ordinal.{0}) := by
    rw [← Nat.cast_one (R := Ordinal.{0}), ← Nat.cast_add, Nat.sub_add_cancel hl]
  have h1l_eq : (1 : Ordinal.{0}) + ((l - 1 : ℕ) : Ordinal.{0}) = (l : Ordinal.{0}) :=
    (one_add_natCast_eq_add_one (l - 1)).trans hl_eq
  simpa only [hl_eq, h1l_eq] using
    acc_and_treeNodeRank_lt_omega_mul_add_one_iff G ((l - 1 : ℕ) : Ordinal.{0}) s hs

/-- For a CLI subgroup $G \le \mathrm{Sym}(\mathbb{N})$, $l \ge 1$, and node
$s = (n, G_{\langle n \rangle} \cdot a) \in T_{\mathcal{G}}^{\mathbb{N}}$,
$\rho_T(s) < \omega \cdot l \iff \mathrm{rk}(G_a, G_{\langle n \rangle}) \le l$. -/
theorem treeNodeRank_lt_omega_mul_nat_iff {G : Subgroup (Equiv.Perm ℕ)} (hCLI : IsCLIGroup G)
    {l : ℕ} (hl : 1 ≤ l) {n a : ℕ} (s : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ)
    (hs : s.val = (n, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a)) :
    treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s <
        Ordinal.omega0 * (l : Ordinal.{0}) ↔
      nhdsRank G (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) ≤
        ((l : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  have _ : FirstCountableTopology G := firstCountableTopology_permSubgroup G
  have _ : ContinuousSMul G ℕ := continuousSMul_permSubgroup_nat G
  have hwf := hCLI.isWellFoundedTree_groupOrbitTreeRel (isDGNB_permSubgroupOpenSubgroup G) (X := ℕ)
  rw [← acc_and_treeNodeRank_lt_omega_mul_nat_iff G hl s hs]
  exact ⟨fun h ↦ ⟨hwf.apply s, h⟩, fun h ↦ h.2⟩

/-- Totalized-node rank equivalence on a CLI subgroup $G \le \mathrm{Sym}(\mathbb{N})$
for $l \ge 1$ and $n, a \in \mathbb{N}$. -/
theorem orbitTreeNodeRankOrZero_lt_omega_mul_nat_iff {G : Subgroup (Equiv.Perm ℕ)}
    (hCLI : IsCLIGroup G) {l : ℕ} (hl : 1 ≤ l) (n a : ℕ) :
    orbitTreeNodeRankOrZero (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ) n
        (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a) <
        Ordinal.omega0 * (l : Ordinal.{0}) ↔
      nhdsRank G (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) ≤
        ((l : Ordinal.{0}) : WithTop Ordinal.{0}) := by
  by_cases hns : IsNonsingletonEquivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n)
      (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a)
  · let s : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ :=
      ⟨(n, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a), hns⟩
    rw [orbitTreeNodeRankOrZero_of_isNonsingleton hns]
    change treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s < _ ↔ _
    exact treeNodeRank_lt_omega_mul_nat_iff hCLI hl s rfl
  · rw [orbitTreeNodeRankOrZero_of_not_isNonsingleton hns,
      nhdsRank_eq_zero_iff.mpr (permSubgroupOpenSubgroup_subset_of_not_isNonsingleton hns)]
    have hl_pos : (0 : Ordinal.{0}) < (l : Ordinal.{0}) := by
      simpa using (Nat.cast_lt (α := Ordinal.{0})).mpr (Nat.pos_of_ne_zero (by omega))
    exact ⟨fun _ ↦ bot_le, fun _ ↦ mul_pos Ordinal.omega0_pos hl_pos⟩

/-- For any subgroup $G \le \mathrm{Sym}(\mathbb{N})$, ordinal $\alpha \ge \omega$, and node
$s = (n, G_{\langle n \rangle} \cdot a) \in T_{\mathcal{G}}^{\mathbb{N}}$, $s$ is
accessible with $\rho_T(s) < \omega \cdot (\alpha + 1)$ iff
$\mathrm{rk}(G_a, G_{\langle n \rangle}) \le \alpha$. -/
theorem acc_and_treeNodeRank_lt_omega_mul_succ_iff (G : Subgroup (Equiv.Perm ℕ))
    {α : Ordinal.{0}} (hωα : Ordinal.omega0 ≤ α) {n a : ℕ}
    (s : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ)
    (hs : s.val = (n, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a)) :
    (Acc (fun x y ↦ GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ y x) s ∧
        treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s <
          Ordinal.omega0 * (α + 1)) ↔
      nhdsRank G (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) ≤
        (α : WithTop Ordinal.{0}) := by
  simpa only [Ordinal.one_add_of_omega0_le hωα] using
    acc_and_treeNodeRank_lt_omega_mul_add_one_iff G α s hs

/-- For a CLI subgroup $G \le \mathrm{Sym}(\mathbb{N})$, ordinal $\alpha \ge \omega$, and
node $s = (n, G_{\langle n \rangle} \cdot a) \in T_{\mathcal{G}}^{\mathbb{N}}$,
$\rho_T(s) < \omega \cdot (\alpha + 1)$ iff
$\mathrm{rk}(G_a, G_{\langle n \rangle}) \le \alpha$. -/
theorem treeNodeRank_lt_omega_mul_succ_iff {G : Subgroup (Equiv.Perm ℕ)} (hCLI : IsCLIGroup G)
    {α : Ordinal.{0}} (hωα : Ordinal.omega0 ≤ α) {n a : ℕ}
    (s : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ)
    (hs : s.val = (n, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a)) :
    treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s <
        Ordinal.omega0 * (α + 1) ↔
      nhdsRank G (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) ≤
        (α : WithTop Ordinal.{0}) := by
  have _ : FirstCountableTopology G := firstCountableTopology_permSubgroup G
  have _ : ContinuousSMul G ℕ := continuousSMul_permSubgroup_nat G
  have hwf := hCLI.isWellFoundedTree_groupOrbitTreeRel (isDGNB_permSubgroupOpenSubgroup G) (X := ℕ)
  rw [← acc_and_treeNodeRank_lt_omega_mul_succ_iff G hωα s hs]
  exact ⟨fun h ↦ ⟨hwf.apply s, h⟩, fun h ↦ h.2⟩

/-- Totalized-node rank equivalence on a CLI subgroup $G \le \mathrm{Sym}(\mathbb{N})$
for $\alpha \ge \omega$ and $n, a \in \mathbb{N}$. -/
theorem orbitTreeNodeRankOrZero_lt_omega_mul_succ_iff {G : Subgroup (Equiv.Perm ℕ)}
    (hCLI : IsCLIGroup G) {α : Ordinal.{0}} (hωα : Ordinal.omega0 ≤ α) (n a : ℕ) :
    orbitTreeNodeRankOrZero (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ) n
        (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a) <
        Ordinal.omega0 * (α + 1) ↔
      nhdsRank G (permPointStabilizer G a : Set G) (permSubgroupOpenSubgroup G n : Set G) ≤
        (α : WithTop Ordinal.{0}) := by
  by_cases hns : IsNonsingletonEquivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n)
      (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a)
  · let s : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ :=
      ⟨(n, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ n) a), hns⟩
    rw [orbitTreeNodeRankOrZero_of_isNonsingleton hns]
    change treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s < _ ↔ _
    exact treeNodeRank_lt_omega_mul_succ_iff hCLI hωα s rfl
  · rw [orbitTreeNodeRankOrZero_of_not_isNonsingleton hns,
      nhdsRank_eq_zero_iff.mpr (permSubgroupOpenSubgroup_subset_of_not_isNonsingleton hns)]
    exact ⟨fun _ ↦ bot_le,
      fun _ ↦ mul_pos Ordinal.omega0_pos (Order.succ_eq_add_one α ▸ Order.bot_lt_succ α)⟩

end NodeRankAndStabilizerRank

/-! ### 4. Equivalence of $\alpha$-CLI and $(1 + \alpha)$-Balanced Groups and Problems 1–2 -/

section EquivalenceAndProblems

universe u

/-- For any closed subgroup $G \le \mathrm{Sym}(\mathbb{N})$ and ordinal $\alpha$, $G$ is
$\alpha$-CLI if and only if $G$ is $(1 + \alpha)$-balanced. -/
theorem isAlphaCLI_permSubgroup_iff_isBalancedGroup_one_add {G : Subgroup (Equiv.Perm ℕ)}
    (hG : IsClosed (G : Set (Equiv.Perm ℕ))) (α : Ordinal.{0}) :
    IsAlphaCLI G α ↔ IsBalancedGroup G (1 + α) := by
  have _ : PolishSpace G := hG.polishSpace
  have hdgnb := isDGNB_permSubgroupOpenSubgroup G
  have hanti := antitone_groupOrbitSeq hdgnb.antitone ℕ
  have hr := isTree_groupOrbitTreeRel hdgnb.antitone ℕ
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [add_zero, isAlphaCLI_zero_iff_subsingleton, isBalancedGroup_def,
      groupRk_permSubgroup_eq_iSup, iSup_le_iff]
    refine ⟨fun hsub a ↦ ?_, fun hall ↦ (subsingleton_iff_forall_eq 1).mpr fun g ↦ ?_⟩
    · have hsub_set : (Set.univ : Set G) ⊆ (permPointStabilizer G a : Set G) :=
        fun g _ ↦ Subsingleton.elim g 1 ▸ (permPointStabilizer G a).one_mem
      rw [nhdsRank_eq_zero_iff.mpr hsub_set, zero_add, WithTop.coe_one]
    · ext a; have hle := hall a
      cases hrk : nhdsRank G (permPointStabilizer G a : Set G) Set.univ with
      | top => rw [hrk, WithTop.top_add, top_le_iff] at hle; exact absurd hle WithTop.coe_ne_top
      | coe γ =>
        have hle' : γ + ((1 : ℕ) : Ordinal.{0}) ≤ 0 + ((1 : ℕ) : Ordinal.{0}) := by
          rw [hrk, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe] at hle; simpa using hle
        have hγ0 : γ = 0 := le_bot_iff.mp ((add_natCast_le_add_natCast_iff 1).mp hle')
        have hrk0 : nhdsRank G (permPointStabilizer G a : Set G) Set.univ = 0 := by
          rw [hrk, hγ0, WithTop.coe_zero]
        exact (nhdsRank_eq_zero_iff.mp hrk0) (Set.mem_univ g)
  · rw [isAlphaCLI_iff_of_isDGNB hdgnb, dgnbRank_permSubgroupOpenSubgroup_eq_treeRank_nat hG,
      isBalancedGroup_def, groupRk_permSubgroup_eq_iSup, iSup_le_iff]
    constructor
    · rintro ⟨hCLI, hrank⟩ a
      have hwf := (isCLIGroup_permSubgroup_iff_isWellFoundedTree_nat hG).mp hCLI
      by_cases hns : IsNonsingletonEquivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ 0)
          (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ 0) a)
      · let s : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ :=
          ⟨(0, equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ 0) a), hns⟩
        have hs_lt := (treeNodeRank_lt_treeRank hwf s).trans_le hrank
        let δ : Ordinal.{0} :=
          treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s / Ordinal.omega0
        have hδα : δ < α := (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hs_lt
        have hs_succ : treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s <
            Ordinal.omega0 * (δ + 1) := by
          rw [← Order.succ_eq_add_one]; exact Ordinal.lt_mul_succ_div _ Ordinal.omega0_ne_zero
        have hrk_a := (acc_and_treeNodeRank_lt_omega_mul_add_one_iff G δ s rfl).mp
          ⟨hwf.apply s, hs_succ⟩
        rw [coe_permSubgroupOpenSubgroup_zero] at hrk_a
        have hle_α : ((1 + δ : Ordinal.{0}) : WithTop Ordinal.{0}) + 1 ≤
            ((1 + α : Ordinal.{0}) : WithTop Ordinal.{0}) := by
          rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
          exact Order.add_one_le_of_lt ((add_lt_add_iff_left 1).mpr hδα)
        exact (add_le_add_left hrk_a 1).trans hle_α
      · have hsub := permSubgroupOpenSubgroup_subset_of_not_isNonsingleton hns
        rw [coe_permSubgroupOpenSubgroup_zero] at hsub
        rw [nhdsRank_eq_zero_iff.mpr hsub, zero_add, ← WithTop.coe_one, WithTop.coe_le_coe]
        exact le_self_add
    · intro hall
      have hbal : IsBalancedGroup G (1 + α) := by
        rw [isBalancedGroup_def, groupRk_permSubgroup_eq_iSup, iSup_le_iff]; exact hall
      have hCLI := isCLIGroup_of_isBalancedGroup_permSubgroup hG hbal
      have hwf := (isCLIGroup_permSubgroup_iff_isWellFoundedTree_nat hG).mp hCLI
      refine ⟨hCLI, ?_⟩
      rw [hr.treeRank_eq_iSup_level_zero hwf]
      refine Ordinal.iSup_le fun ⟨s, hs0⟩ ↦ ?_
      have hs1 : s.val.1 = 0 := (treeLength_orbitTreeRel hanti s).symm.trans hs0
      obtain ⟨a, ha⟩ := s.2.1
      have hs2 : s.val.2 = equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ 0) a := hs1 ▸ ha
      have hle_a := hall a
      cases hrk : nhdsRank G (permPointStabilizer G a : Set G) Set.univ with
      | top =>
        rw [hrk, WithTop.top_add, top_le_iff] at hle_a; exact absurd hle_a WithTop.coe_ne_top
      | coe γ =>
        rw [hrk, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe] at hle_a
        have hγ_lt : γ < 1 + α := by rwa [← Order.succ_eq_add_one, Order.succ_le_iff] at hle_a
        rcases eq_or_ne γ 0 with rfl | hγ0
        · have hsub : (permSubgroupOpenSubgroup G 0 : Set G) ⊆ (permPointStabilizer G a : Set G) :=
            by rw [coe_permSubgroupOpenSubgroup_zero]
               exact nhdsRank_eq_zero_iff.mp (by rw [hrk, WithTop.coe_zero])
          have hns : IsNonsingletonEquivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ 0)
              (equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ 0) a) := by
            simpa [hs1, hs2] using s.2
          exact (not_isNonsingleton_of_permSubgroupOpenSubgroup_subset hsub hns).elim
        · have h1γ : (1 : Ordinal.{0}) ≤ γ := by
            simpa [Order.succ_eq_add_one] using
              Order.succ_le_of_lt (lt_of_le_of_ne zero_le hγ0.symm)
          let δ : Ordinal.{0} := γ - 1
          have hγ_eq : 1 + δ = γ := Ordinal.add_sub_cancel_of_le h1γ
          have hδα : δ < α := (add_lt_add_iff_left 1).mp (hγ_eq.symm ▸ hγ_lt)
          have hrk0 : nhdsRank G (permPointStabilizer G a : Set G)
              (permSubgroupOpenSubgroup G 0 : Set G) ≤
              ((1 + δ : Ordinal.{0}) : WithTop Ordinal.{0}) := by
            rw [coe_permSubgroupOpenSubgroup_zero, hrk, hγ_eq]
          have hs_lt := ((acc_and_treeNodeRank_lt_omega_mul_add_one_iff G δ s
            (Prod.ext hs1 hs2)).mpr hrk0).2
          exact Order.succ_le_of_lt
            (hs_lt.trans_le (mul_le_mul_right (Order.add_one_le_of_lt hδα) Ordinal.omega0))

/-- For any closed subgroup $G \le \mathrm{Sym}(\mathbb{N})$ and $n \in \mathbb{N}$, $G$ is
$n$-CLI if and only if $G$ is $(n + 1)$-balanced. -/
theorem isAlphaCLI_permSubgroup_nat_iff_isBalancedGroup {G : Subgroup (Equiv.Perm ℕ)}
    (hG : IsClosed (G : Set (Equiv.Perm ℕ))) (n : ℕ) :
    IsAlphaCLI G (n : Ordinal.{0}) ↔ IsBalancedGroup G ((n : Ordinal.{0}) + 1) := by
  rw [← one_add_natCast_eq_add_one n]
  exact isAlphaCLI_permSubgroup_iff_isBalancedGroup_one_add hG n

/-- For any closed subgroup $G \le \mathrm{Sym}(\mathbb{N})$ and ordinal $\alpha \ge \omega$,
$G$ is $\alpha$-CLI if and only if $G$ is $\alpha$-balanced. -/
theorem isAlphaCLI_permSubgroup_of_omega0_le_iff_isBalancedGroup {G : Subgroup (Equiv.Perm ℕ)}
    (hG : IsClosed (G : Set (Equiv.Perm ℕ))) {α : Ordinal.{0}} (hωα : Ordinal.omega0 ≤ α) :
    IsAlphaCLI G α ↔ IsBalancedGroup G α := by
  conv_rhs => rw [← Ordinal.one_add_of_omega0_le hωα]
  exact isAlphaCLI_permSubgroup_iff_isBalancedGroup_one_add hG α

/-- A non-archimedean Polish group $G$ and countable ordinal $\alpha < \omega_1$ satisfy
`IsAlphaCLI G α` if and only if `IsBalancedGroup G (1 + α)`. -/
theorem isAlphaCLI_iff_isBalancedGroup_one_add {G : Type u} [Group G] [TopologicalSpace G]
    [PolishSpace G] [NonarchimedeanGroup G] {α : Ordinal.{u}} (hα : α < Ordinal.omega 1) :
    IsAlphaCLI G α ↔ IsBalancedGroup G (1 + α) := by
  obtain ⟨H, hH_closed, ⟨e⟩⟩ := exists_closedSubgroup_permNat_continuousMulEquiv G
  have hlift_ω1 : Ordinal.lift.{u} (Ordinal.omega 1 : Ordinal.{0}) = Ordinal.omega 1 := by
    simp [Ordinal.lift_omega]
  obtain ⟨α₀, _, hα₀_eq⟩ := Ordinal.lt_lift_iff.mp (hlift_ω1.symm ▸ hα)
  have hα_lift : Ordinal.lift.{0} α = Ordinal.lift.{u} α₀ := by
    simpa only [Ordinal.lift_uzero] using hα₀_eq.symm
  have h1α_lift : Ordinal.lift.{0} (1 + α) = Ordinal.lift.{u} (1 + α₀) := by
    rw [Ordinal.lift_uzero, Ordinal.lift_add, Ordinal.lift_one, hα₀_eq]
  exact (isAlphaCLI_iff_of_lift_eq e hα_lift).trans
    ((isAlphaCLI_permSubgroup_iff_isBalancedGroup_one_add hH_closed α₀).trans
      (isBalancedGroup_iff_of_lift_eq e h1α_lift).symm)

/-- The Allison–Panagiotopoulos balanced-rank extension question: whether every closed normal
subgroup $H$ of a topological group $G$ satisfies
$\mathrm{rk}(G) \le \sup\{\mathrm{rk}(V, H; H) + \mathrm{rk}(G / H) \mid V \subseteq_1 H\}$. -/
def AllisonPanagiotopoulosProblem : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [H.Normal], IsClosed (H : Set G) →
    groupRk G ≤
      ⨆ V : { V : Set H // IsOpenNhdsOne V }, (nhdsRank H V.1 Set.univ + groupRk (G ⧸ H))

/-- Definitional unfolding of `AllisonPanagiotopoulosProblem`. -/
theorem allisonPanagiotopoulosProblem_def :
    AllisonPanagiotopoulosProblem.{u} ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        (H : Subgroup G) [H.Normal], IsClosed (H : Set G) →
        groupRk G ≤
          ⨆ V : { V : Set H // IsOpenNhdsOne V },
            (nhdsRank H V.1 Set.univ + groupRk (G ⧸ H)) :=
  Iff.rfl

/-- Characterization of `AllisonPanagiotopoulosProblem` (`@[grind =]`). -/
@[grind =]
theorem allisonPanagiotopoulosProblem_iff :
    AllisonPanagiotopoulosProblem.{u} ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        (H : Subgroup G) [H.Normal], IsClosed (H : Set G) →
        groupRk G ≤
          ⨆ V : { V : Set H // IsOpenNhdsOne V },
            (nhdsRank H V.1 Set.univ + groupRk (G ⧸ H)) :=
  Iff.rfl

/-- The Ding–Wang $\alpha$-CLI extension question: whether for every closed normal subgroup
$N$ of a non-archimedean Polish group $G$ and countable ordinals $\alpha, \beta < \omega_1$,
$N$ being $\alpha$-CLI and $G / N$ being $\beta$-CLI implies $(\alpha + \beta)$-CLI. -/
def DingWangProblem : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G]
    (N : Subgroup G) [N.Normal], IsClosed (N : Set G) →
    ∀ α β : Ordinal.{u}, α < Ordinal.omega 1 → β < Ordinal.omega 1 →
      IsAlphaCLI N α → IsAlphaCLI (G ⧸ N) β → IsAlphaCLI G (α + β)

/-- Definitional unfolding of `DingWangProblem`. -/
theorem dingWangProblem_def :
    DingWangProblem.{u} ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G]
        (N : Subgroup G) [N.Normal], IsClosed (N : Set G) →
        ∀ α β : Ordinal.{u}, α < Ordinal.omega 1 → β < Ordinal.omega 1 →
          IsAlphaCLI N α → IsAlphaCLI (G ⧸ N) β → IsAlphaCLI G (α + β) :=
  Iff.rfl

/-- Characterization of `DingWangProblem` (`@[grind =]`). -/
@[grind =]
theorem dingWangProblem_iff :
    DingWangProblem.{u} ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [PolishSpace G] [NonarchimedeanGroup G]
        (N : Subgroup G) [N.Normal], IsClosed (N : Set G) →
        ∀ α β : Ordinal.{u}, α < Ordinal.omega 1 → β < Ordinal.omega 1 →
          IsAlphaCLI N α → IsAlphaCLI (G ⧸ N) β → IsAlphaCLI G (α + β) :=
  Iff.rfl

/-- A positive answer to `AllisonPanagiotopoulosProblem` implies a positive answer to
`DingWangProblem`. -/
theorem allisonPanagiotopoulosProblem_imp_dingWangProblem :
    AllisonPanagiotopoulosProblem.{u} → DingWangProblem.{u} := by
  intro hAP G _ _ _ _ N _ hN α β hα hβ hN_CLI hQ_CLI
  have _ : PolishSpace N := hN.polishSpace
  have _ : PolishSpace (G ⧸ N) := polishSpace_quotientGroup_of_isClosed N hN
  have hαβ : α + β < Ordinal.omega 1 := by
    rw [Cardinal.lt_omega_iff_card_lt] at hα hβ ⊢
    rw [Ordinal.card_add]; exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) hα hβ
  have hN_bal := (isAlphaCLI_iff_isBalancedGroup_one_add hα).mp hN_CLI
  have hQ_bal := (isAlphaCLI_iff_isBalancedGroup_one_add hβ).mp hQ_CLI
  rw [isBalancedGroup_def] at hN_bal hQ_bal
  refine (isAlphaCLI_iff_isBalancedGroup_one_add hαβ).mpr ?_
  rw [isBalancedGroup_def]
  refine (hAP G N hN).trans (iSup_le fun V ↦ ?_)
  have hV_le : nhdsRank N V.1 Set.univ + 1 ≤ ((1 + α : Ordinal.{u}) : WithTop Ordinal.{u}) :=
    (le_iSup (fun W : { W : Set N // IsOpenNhdsOne W } ↦ nhdsRank N W.1 Set.univ + 1) V).trans
      hN_bal
  cases hx : nhdsRank N V.1 Set.univ with
  | top => rw [hx, WithTop.top_add, top_le_iff] at hV_le; exact absurd hV_le WithTop.coe_ne_top
  | coe x =>
    rw [hx, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe] at hV_le
    cases hy : groupRk (G ⧸ N) with
    | top => rw [hy, top_le_iff] at hQ_bal; exact absurd hQ_bal WithTop.coe_ne_top
    | coe y =>
      rw [hy, WithTop.coe_le_coe] at hQ_bal; rw [← WithTop.coe_add, WithTop.coe_le_coe]
      calc x + y
          ≤ x + (1 + β) := (add_le_add_iff_left x).mpr hQ_bal
        _ = (x + 1) + β := (add_assoc x 1 β).symm
        _ ≤ (1 + α) + β := add_le_add_left hV_le β
        _ = 1 + (α + β) := add_assoc 1 α β

end EquivalenceAndProblems

/-! ### 5. Errata #1 Counterexample to the Literal Unrestricted Rank Formula -/

section Errata1Counterexample

universe u v

/-- Unrestricted transfinite neighborhood-rank relation in which $\beta > 0$ quantifies $g$
over all of $G$ and omits intersecting $gWg^{-1}$ with $U$. -/
def literalNhdsRankLE {G : Type u} [Group G] [TopologicalSpace G] (V U : Set G)
    (β : Ordinal.{v}) : Prop :=
  @WellFounded.fix Ordinal.{v} (fun _ ↦ Set G → Prop) (· < ·) wellFounded_lt
    (fun β ih U' ↦
      if β = 0 then U' ⊆ V
      else U' ⊆ V ∨ ∃ W : Set G, IsOpenNhdsOne W ∧
        ∀ g : G, ∃ (γ : Ordinal.{v}) (hγ : γ < β),
          ih γ hγ ((fun x ↦ g * x * g⁻¹) '' W))
    β U

/-- Base clause of `literalNhdsRankLE` at $\beta = 0$. -/
@[simp, grind =]
theorem literalNhdsRankLE_zero_iff {G : Type u} [Group G] [TopologicalSpace G] (V U : Set G) :
    literalNhdsRankLE V U (0 : Ordinal.{v}) ↔ U ⊆ V := by
  rw [literalNhdsRankLE, WellFounded.fix_eq]; simp

/-- Positive-ordinal clause of `literalNhdsRankLE` at $\beta > 0$. -/
theorem literalNhdsRankLE_pos_iff {G : Type u} [Group G] [TopologicalSpace G] (V U : Set G)
    {β : Ordinal.{v}} (hβ : 0 < β) :
    literalNhdsRankLE V U β ↔
      U ⊆ V ∨ ∃ W : Set G, IsOpenNhdsOne W ∧
        ∀ g : G, ∃ γ < β, literalNhdsRankLE V ((fun x ↦ g * x * g⁻¹) '' W) γ := by
  rw [literalNhdsRankLE, WellFounded.fix_eq]; simp only [hβ.ne', ↓reduceIte, exists_prop]; rfl

/-- The neighborhood rank valued in `WithTop Ordinal.{u}` induced by `literalNhdsRankLE`. -/
noncomputable def literalNhdsRank (G : Type u) [Group G] [TopologicalSpace G]
    (V U : Set G) : WithTop Ordinal.{u} := by
  classical
  exact if _ : ∃ β : Ordinal.{u}, literalNhdsRankLE V U β then
    ↑(sInf { β : Ordinal.{u} | literalNhdsRankLE V U β })
  else ⊤

/-- Definitional unfolding of `literalNhdsRank`. -/
theorem literalNhdsRank_def (G : Type u) [Group G] [TopologicalSpace G] (V U : Set G) :
    literalNhdsRank G V U = by
      classical
      exact if _ : ∃ β : Ordinal.{u}, literalNhdsRankLE V U β then
        ↑(sInf { β : Ordinal.{u} | literalNhdsRankLE V U β })
      else ⊤ :=
  Eq.symm rfl

/-- Group rank induced by `literalNhdsRank`. -/
noncomputable def literalGroupRk (G : Type u) [Group G] [TopologicalSpace G] :
    WithTop Ordinal.{u} :=
  ⨆ V : { V : Set G // IsOpenNhdsOne V }, (literalNhdsRank G V.1 Set.univ + 1)

/-- Definitional unfolding of `literalGroupRk`. -/
theorem literalGroupRk_def (G : Type u) [Group G] [TopologicalSpace G] :
    literalGroupRk G =
      ⨆ V : { V : Set G // IsOpenNhdsOne V }, (literalNhdsRank G V.1 Set.univ + 1) :=
  Eq.symm rfl

private theorem literalNhdsRankLE_iff_subset_of_normalCore_trivial {G : Type u} [Group G]
    [TopologicalSpace G] (hnot_open : ¬ IsOpen ({1} : Set G)) {V : Set G}
    (hcore : ∀ x : G, (∀ g : G, g * x * g⁻¹ ∈ V) → x = 1) (β : Ordinal.{v}) :
    ∀ U : Set G, literalNhdsRankLE V U β ↔ U ⊆ V := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro U
    rcases eq_or_ne β 0 with rfl | hβ0
    · exact literalNhdsRankLE_zero_iff V U
    · rw [literalNhdsRankLE_pos_iff V U (lt_of_le_of_ne zero_le hβ0.symm)]
      refine ⟨?_, Or.inl⟩
      rintro (hsub | ⟨W, hW, hall⟩)
      · exact hsub
      · have hW_one : W = {1} := Set.ext fun x ↦
          ⟨fun hx ↦ hcore x fun g ↦ let ⟨γ, hγ, hγrk⟩ := hall g; ((ih γ hγ _).mp hγrk) ⟨x, hx, rfl⟩,
           fun hx1 ↦ hx1.symm ▸ hW.2⟩
        exact (hnot_open (hW_one ▸ hW.1)).elim

/-- Coordinate bijection $\mathbb{Z} \times \mathrm{Bool} \simeq \mathbb{N}$ sending
$(0, \mathrm{false})$ to $0$, used to realize `errata1Subgroup` inside $\mathrm{Sym}(\mathbb{N})$.
-/
noncomputable def errata1CoordEquiv : ℤ × Bool ≃ ℕ := by
  classical
  have hcnt := Countable.exists_injective_nat (ℤ × Bool)
  have hbij := Function.Embedding.schroeder_bernstein hcnt.choose_spec
    (Infinite.natEmbedding (ℤ × Bool)).injective
  let e₀ : ℤ × Bool ≃ ℕ := Equiv.ofBijective hbij.choose hbij.choose_spec
  exact e₀.trans (Equiv.swap (e₀ (0, false)) 0)

/-- `errata1CoordEquiv` maps $(0, \mathrm{false})$ to $0$. -/
@[simp]
theorem errata1CoordEquiv_zero_false : errata1CoordEquiv (0, false) = 0 := by
  classical dsimp [errata1CoordEquiv]; exact Equiv.swap_apply_left _ 0

@[simp]
private theorem errata1CoordEquiv_symm_zero : errata1CoordEquiv.symm 0 = (0, false) :=
  (Equiv.symm_apply_eq errata1CoordEquiv).mpr errata1CoordEquiv_zero_false.symm

/-- Closed subgroup $G \le \mathrm{Sym}(\mathbb{N})$ isomorphic to the unrestricted wreath product
$\mathbb{Z}_2^{\mathbb{Z}} \rtimes \mathbb{Z}$ acting on $\mathbb{Z} \times \mathrm{Bool} \simeq
\mathbb{N}$, shifting the $\mathbb{Z}$-coordinate uniformly and permuting each $\{z\} \times
\mathrm{Bool}$ fiber. -/
noncomputable def errata1Subgroup : Subgroup (Equiv.Perm ℕ) where
  carrier := { τ : Equiv.Perm ℕ |
    ∀ (z : ℤ) (b : Bool),
      (errata1CoordEquiv.symm (τ (errata1CoordEquiv (z, b)))).1 =
        z + (errata1CoordEquiv.symm (τ 0)).1 }
  one_mem' _ _ := by simp
  mul_mem' {σ τ} hσ hτ z b := by
    set p := errata1CoordEquiv.symm (τ (errata1CoordEquiv (z, b)))
    set q := errata1CoordEquiv.symm (τ 0)
    have hσ₁ := hσ p.1 p.2; have hσ₂ := hσ q.1 q.2
    have happ₁ : errata1CoordEquiv (p.1, p.2) = τ (errata1CoordEquiv (z, b)) := by simp [p]
    have happ₂ : errata1CoordEquiv (q.1, q.2) = τ 0 := by simp [q]
    rw [happ₁] at hσ₁; rw [happ₂] at hσ₂
    change (errata1CoordEquiv.symm (σ (τ (errata1CoordEquiv (z, b))))).1 =
      z + (errata1CoordEquiv.symm (σ (τ 0))).1
    have hp_fst : p.1 = z + q.1 := hτ z b
    rw [hσ₁, hσ₂, hp_fst]; omega
  inv_mem' {τ} hτ z b := by
    set p := errata1CoordEquiv.symm (τ⁻¹ (errata1CoordEquiv (z, b)))
    set q := errata1CoordEquiv.symm (τ⁻¹ 0)
    have hτ₁ := hτ p.1 p.2; have hτ₂ := hτ q.1 q.2
    have happ₁ : τ (errata1CoordEquiv (p.1, p.2)) = errata1CoordEquiv (z, b) := by simp [p]
    have happ₂ : τ (errata1CoordEquiv (q.1, q.2)) = 0 := by simp [q]
    rw [happ₁, Equiv.symm_apply_apply] at hτ₁
    rw [happ₂, errata1CoordEquiv_symm_zero] at hτ₂
    dsimp only at hτ₁ hτ₂; change p.1 = z + q.1; omega

/-- Membership characterization for `errata1Subgroup`. -/
@[simp, grind =]
theorem mem_errata1Subgroup_iff {τ : Equiv.Perm ℕ} :
    τ ∈ errata1Subgroup ↔
      ∀ (z : ℤ) (b : Bool),
        (errata1CoordEquiv.symm (τ (errata1CoordEquiv (z, b)))).1 =
          z + (errata1CoordEquiv.symm (τ 0)).1 :=
  Iff.rfl

/-- `errata1Subgroup` is a closed subgroup of $\mathrm{Sym}(\mathbb{N})$. -/
theorem isClosed_errata1Subgroup : IsClosed (errata1Subgroup : Set (Equiv.Perm ℕ)) := by
  have heq : (errata1Subgroup : Set (Equiv.Perm ℕ)) =
      ⋂ p : ℤ × Bool,
        { τ : Equiv.Perm ℕ |
          (errata1CoordEquiv.symm (τ (errata1CoordEquiv (p.1, p.2)))).1 =
            p.1 + (errata1CoordEquiv.symm (τ 0)).1 } := by ext τ; simp [Prod.forall]
  rw [heq]
  have hproj : Continuous (fun m : ℕ ↦ (errata1CoordEquiv.symm m).1) :=
    continuous_of_discreteTopology
  exact isClosed_iInter fun p ↦ isClosed_eq
    (hproj.comp (Equiv.Perm.continuous_apply (errata1CoordEquiv (p.1, p.2))))
    (continuous_const.add (hproj.comp (Equiv.Perm.continuous_apply 0)))

private noncomputable def errata1Shift (k : ℤ) : errata1Subgroup :=
  ⟨Equiv.permCongr errata1CoordEquiv
      { toFun := fun p ↦ (p.1 + k, p.2), invFun := fun p ↦ (p.1 - k, p.2)
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp },
    fun _ _ ↦ by simp [Equiv.permCongr_apply]⟩

private noncomputable def errata1Flip (m : ℤ) : errata1Subgroup :=
  ⟨Equiv.permCongr errata1CoordEquiv
      { toFun := fun p ↦ if p.1 = m then (p.1, !p.2) else p
        invFun := fun p ↦ if p.1 = m then (p.1, !p.2) else p
        left_inv := fun ⟨z, _⟩ ↦ by by_cases h : z = m <;> simp [h]
        right_inv := fun ⟨z, _⟩ ↦ by by_cases h : z = m <;> simp [h] },
    fun z _ ↦ by
      by_cases hz : z = m <;> by_cases h0 : (0 : ℤ) = m <;> simp [Equiv.permCongr_apply, hz, h0]⟩

private theorem errata1Subgroup_transitive (x y : ℕ) :
    ∃ g : errata1Subgroup, (g : Equiv.Perm ℕ) x = y := by
  rcases hx : errata1CoordEquiv.symm x with ⟨z₁, b₁⟩
  rcases hy : errata1CoordEquiv.symm y with ⟨z₂, b₂⟩
  have hx' : x = errata1CoordEquiv (z₁, b₁) := by rw [← hx, Equiv.apply_symm_apply]
  have hy' : y = errata1CoordEquiv (z₂, b₂) := by rw [← hy, Equiv.apply_symm_apply]
  subst hx' hy'
  by_cases hb : b₁ = b₂
  · subst hb; refine ⟨errata1Shift (z₂ - z₁), ?_⟩
    change (Equiv.permCongr errata1CoordEquiv _) _ = _; simp [Equiv.permCongr_apply]
  · have hb_not : (!b₁) = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
    refine ⟨errata1Flip z₂ * errata1Shift (z₂ - z₁), ?_⟩
    change (errata1Flip z₂ : Equiv.Perm ℕ)
      ((errata1Shift (z₂ - z₁) : Equiv.Perm ℕ) (errata1CoordEquiv (z₁, b₁))) =
      errata1CoordEquiv (z₂, b₂)
    have h1 : (errata1Shift (z₂ - z₁) : Equiv.Perm ℕ) (errata1CoordEquiv (z₁, b₁)) =
        errata1CoordEquiv (z₂, b₁) := by
      change (Equiv.permCongr errata1CoordEquiv _) _ = _; simp [Equiv.permCongr_apply]
    rw [h1]; change (Equiv.permCongr errata1CoordEquiv _) _ = _
    simp [Equiv.permCongr_apply, hb_not]

private theorem not_isOpen_singleton_one_errata1Subgroup :
    ¬ IsOpen ({1} : Set errata1Subgroup) := by
  intro hopen
  obtain ⟨n, hn⟩ := (isDGNB_permSubgroupOpenSubgroup errata1Subgroup).exists_subset
    (hopen.mem_nhds rfl)
  let M : ℤ := ↑((Finset.range n).sup fun i ↦ (errata1CoordEquiv.symm i).1.natAbs) + 1
  have hM_ne : ∀ i < n, (errata1CoordEquiv.symm i).1 ≠ M := fun i hi heq ↦ by
    have := Finset.le_sup (f := fun j ↦ (errata1CoordEquiv.symm j).1.natAbs)
      (Finset.mem_range.mpr hi)
    omega
  have hmem : errata1Flip M ∈ permSubgroupOpenSubgroup errata1Subgroup n := by
    rw [mem_permSubgroupOpenSubgroup_iff]; intro i hi
    have hne := hM_ne i hi
    change (Equiv.permCongr errata1CoordEquiv _) i = i
    rcases hp : errata1CoordEquiv.symm i with ⟨z, b⟩
    have hi_eq : i = errata1CoordEquiv (z, b) := by rw [← hp, Equiv.apply_symm_apply]
    have hzne : z ≠ M := by simpa [hp] using hne
    rw [hi_eq]; simp [Equiv.permCongr_apply, hzne]
  have h1 : errata1Flip M = 1 := hn hmem
  have happ : (errata1Flip M : Equiv.Perm ℕ) (errata1CoordEquiv (M, false)) =
      errata1CoordEquiv (M, false) := by rw [h1]; rfl
  have happ' : (errata1Flip M : Equiv.Perm ℕ) (errata1CoordEquiv (M, false)) =
      errata1CoordEquiv (M, true) := by
    change (Equiv.permCongr errata1CoordEquiv _) _ = _; simp [Equiv.permCongr_apply]
  exact Bool.false_ne_true
    (Prod.ext_iff.mp (errata1CoordEquiv.injective (happ.symm.trans happ'))).2

private theorem errata1_orbit_subset_fiber {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    equivClass (groupOrbitSeq (permSubgroupOpenSubgroup errata1Subgroup) ℕ n) x ⊆
      ({errata1CoordEquiv ((errata1CoordEquiv.symm x).1, false),
        errata1CoordEquiv ((errata1CoordEquiv.symm x).1, true)} : Set ℕ) := by
  intro y hy
  obtain ⟨g, hg, rfl⟩ := groupOrbitSeq_rel.mp hy
  have hg0 : (g : Equiv.Perm ℕ) 0 = 0 := (mem_permSubgroupOpenSubgroup_iff.mp hg) 0 (by omega)
  rcases hx : errata1CoordEquiv.symm x with ⟨z, b⟩
  have hx_eq : x = errata1CoordEquiv (z, b) := by rw [← hx, Equiv.apply_symm_apply]
  have hfst : (errata1CoordEquiv.symm ((g : Equiv.Perm ℕ) x)).1 = z := by
    have hmem := g.2 z b; rw [← hx_eq, hg0] at hmem; simpa using hmem
  rcases hy_pair : errata1CoordEquiv.symm ((g : Equiv.Perm ℕ) x) with ⟨z', b'⟩
  have hz' : z' = z := by simpa [hy_pair] using hfst
  have hy_eq : (g : Equiv.Perm ℕ) x = errata1CoordEquiv (z, b') := by
    rw [← hz', ← hy_pair, Equiv.apply_symm_apply]
  change (g : Equiv.Perm ℕ) x ∈ _; rw [hy_eq]; cases b' <;> simp

/-- `errata1Subgroup` is $2$-CLI (and hence $3$-balanced under `IsBalancedGroup`). -/
theorem isAlphaCLI_errata1Subgroup_two : IsAlphaCLI errata1Subgroup 2 := by
  let G := errata1Subgroup
  have _ : PolishSpace G := isClosed_errata1Subgroup.polishSpace
  have hdgnb := isDGNB_permSubgroupOpenSubgroup G
  have hanti := antitone_groupOrbitSeq hdgnb.antitone ℕ
  have hr := isTree_groupOrbitTreeRel hdgnb.antitone ℕ
  have hbound_pos : ∀ s : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ, 1 ≤ s.val.1 →
      ∃ M : ℕ, ∀ t : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ,
        GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ s t → t.val.1 < M := fun s hs1 ↦ by
    obtain ⟨x, hx⟩ := s.2.1
    let a₀ := errata1CoordEquiv ((errata1CoordEquiv.symm x).1, false)
    let a₁ := errata1CoordEquiv ((errata1CoordEquiv.symm x).1, true)
    refine ⟨max a₀ a₁ + 1, fun t hst ↦ ?_⟩
    by_contra hge
    have hM_le : max a₀ a₁ + 1 ≤ t.val.1 := le_of_not_gt hge
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := t.2.2
    have hy₁_s : y₁ ∈ ({a₀, a₁} : Set ℕ) := (hx ▸ errata1_orbit_subset_fiber hs1 x) (hst.2 hy₁)
    have hy₁_lt : y₁ < t.val.1 := by rcases hy₁_s with rfl | rfl <;> omega
    obtain ⟨g, hg, rfl⟩ := groupOrbitSeq_rel.mp ((eq_equivClass_of_mem t.2.1 hy₁) ▸ hy₂)
    exact hne ((mem_permSubgroupOpenSubgroup_iff.mp hg) y₁ hy₁_lt).symm
  have hwf : IsWellFoundedTree (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) := by
    rw [isWellFoundedTree_iff_no_strictMono_chain]; rintro ⟨f, hf⟩
    obtain ⟨M, hM⟩ := hbound_pos (f 1) (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hf 0).1))
    have hmono : StrictMono (fun r ↦ (f r).val.1) := strictMono_nat_of_lt_succ fun r ↦ (hf r).1
    have hchain : ∀ k : ℕ, GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ
        (f 1) (f (1 + (k + 1))) := fun k ↦ by
      induction k with
      | zero => exact hf 1
      | succ k ih => exact hr.trans ih (hf (1 + (k + 1)))
    have hlt : (f (1 + (M + 1))).val.1 < M := hM (f (1 + (M + 1))) (hchain M)
    have hge : 1 + (M + 1) ≤ (f (1 + (M + 1))).val.1 := hmono.id_le (1 + (M + 1))
    omega
  have hCLI := (isCLIGroup_permSubgroup_iff_isWellFoundedTree_nat isClosed_errata1Subgroup).mpr hwf
  refine (isAlphaCLI_iff_of_isDGNB hdgnb 2).mpr ⟨hCLI, ?_⟩
  rw [dgnbRank_permSubgroupOpenSubgroup_eq_treeRank_nat isClosed_errata1Subgroup,
    hr.treeRank_eq_iSup_level_zero hwf]
  refine Ordinal.iSup_le fun ⟨s₀, _⟩ ↦ ?_
  have hs₀_le : treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s₀ ≤
      Ordinal.omega0 := by
    rw [treeNodeRank_eq hwf s₀]
    refine Ordinal.iSup_le fun ⟨s, hs_rel⟩ ↦ ?_
    obtain ⟨M, hM⟩ := hbound_pos s (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hs_rel.1))
    let m : ℕ := max M (s.val.1 + 1)
    have hle_m := treeNodeRank_le_iSup_rel_level_add_of_acc hr (hwf.apply s)
      (treeLength_orbitTreeRel hanti s) (show s.val.1 < m by omega)
    have hemp : IsEmpty {t : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ //
        GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ s t ∧
          treeLength (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) t = m} :=
      ⟨fun ⟨t, hst, ht_len⟩ ↦ by
        have := (treeLength_orbitTreeRel hanti t).symm.trans ht_len; have := hM t hst; omega⟩
    have hsup0 : (⨆ t : {t : GroupOrbitTree (permSubgroupOpenSubgroup G) ℕ //
          GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ s t ∧
            treeLength (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) t = m},
        Order.succ (treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) t.1)) = 0 := by
      simp
    rw [hsup0, zero_add] at hle_m
    exact Order.succ_le_of_lt (hle_m.trans_lt (Ordinal.natCast_lt_omega0 _))
  calc Order.succ (treeNodeRank (GroupOrbitTreeRel (permSubgroupOpenSubgroup G) ℕ) s₀)
      ≤ Order.succ Ordinal.omega0 := Order.succ_le_succ hs₀_le
    _ ≤ Ordinal.omega0 * 2 := by
        have h2 : (2 : Ordinal.{0}) = Order.succ 1 := by rw [Order.succ_eq_add_one]; norm_num
        rw [h2, Ordinal.mul_succ, mul_one, Order.succ_eq_add_one]
        exact (add_le_add_iff_left Ordinal.omega0).mpr
          (by simpa using (Ordinal.natCast_lt_omega0 1).le)

/-- `errata1Subgroup` is a closed $2$-CLI and $3$-balanced subgroup of
$\mathrm{Sym}(\mathbb{N})$ on which `literalNhdsRank` and `literalGroupRk` equal $\top$
at $a$ and $U = G_{\langle 1 \rangle}$ despite vanishing on $G_{\langle m \rangle}$ for
sufficiently large $m$. -/
theorem exists_closedSubgroup_permNat_refuting_literalNhdsRank :
    ∃ (G : Subgroup (Equiv.Perm ℕ)) (_ : IsClosed (G : Set (Equiv.Perm ℕ))) (a : ℕ),
      IsAlphaCLI G 2 ∧ IsBalancedGroup G 3 ∧
      (∃ m ≥ 1, ∀ b ∈ equivClass (groupOrbitSeq (permSubgroupOpenSubgroup G) ℕ 1) a,
        literalNhdsRank G (permPointStabilizer G b : Set G)
          (permSubgroupOpenSubgroup G m : Set G) < 1) ∧
      literalNhdsRank G (permPointStabilizer G a : Set G)
        (permSubgroupOpenSubgroup G 1 : Set G) = ⊤ ∧
      literalGroupRk G = ⊤ := by
  let G := errata1Subgroup; let a : ℕ := errata1CoordEquiv (1, false)
  have hCLI2 : IsAlphaCLI G 2 := isAlphaCLI_errata1Subgroup_two
  have hBal3 : IsBalancedGroup G 3 := by
    have h23 : ((2 : ℕ) : Ordinal.{0}) + 1 = 3 := by norm_num
    exact h23 ▸ (isAlphaCLI_permSubgroup_nat_iff_isBalancedGroup isClosed_errata1Subgroup 2).mp
      hCLI2
  have hcore : ∀ x : G, (∀ g : G, g * x * g⁻¹ ∈ (permPointStabilizer G a : Set G)) → x = 1 := by
    intro x hx; ext y; obtain ⟨g, hg⟩ := errata1Subgroup_transitive y a
    have hconj : ((g * x * g⁻¹ : G) : Equiv.Perm ℕ) a = a := hx g
    have hginv : (g⁻¹ : Equiv.Perm ℕ) a = y := by
      simpa using congrArg ((g⁻¹ : Equiv.Perm ℕ) ·) hg.symm
    refine (g : Equiv.Perm ℕ).injective ?_
    calc (g : Equiv.Perm ℕ) ((x : Equiv.Perm ℕ) y)
        = (g : Equiv.Perm ℕ) ((x : Equiv.Perm ℕ) ((g⁻¹ : Equiv.Perm ℕ) a)) := by rw [hginv]
      _ = ((g * x * g⁻¹ : G) : Equiv.Perm ℕ) a := rfl
      _ = (g : Equiv.Perm ℕ) y := hconj.trans hg.symm
  have hnot_sub : ¬ ((permSubgroupOpenSubgroup G 1 : Set G) ⊆
      (permPointStabilizer G a : Set G)) := by
    intro hsub
    have hflip_mem : errata1Flip 1 ∈ permSubgroupOpenSubgroup G 1 := by
      rw [mem_permSubgroupOpenSubgroup_iff]; intro i hi
      have hi0 : i = 0 := by omega
      subst hi0; change (Equiv.permCongr errata1CoordEquiv _) 0 = 0; simp [Equiv.permCongr_apply]
    have hfix : (errata1Flip 1 : Equiv.Perm ℕ) a = a := hsub hflip_mem
    have hmove : (errata1Flip 1 : Equiv.Perm ℕ) a = errata1CoordEquiv (1, true) := by
      change (Equiv.permCongr errata1CoordEquiv _) (errata1CoordEquiv (1, false)) = _
      simp [Equiv.permCongr_apply]
    exact Bool.false_ne_true
      (Prod.ext_iff.mp (errata1CoordEquiv.injective (hfix.symm.trans hmove))).2
  have hlit_top : ∀ {U : Set G}, ¬ (U ⊆ (permPointStabilizer G a : Set G)) →
      literalNhdsRank G (permPointStabilizer G a : Set G) U = ⊤ := fun {U} hnotU ↦ by
    classical rw [literalNhdsRank_def]; split_ifs with hex
    · obtain ⟨β, hβ⟩ := hex
      exact (hnotU ((literalNhdsRankLE_iff_subset_of_normalCore_trivial
        not_isOpen_singleton_one_errata1Subgroup hcore β U).mp hβ)).elim
    · rfl
  refine ⟨G, isClosed_errata1Subgroup, a, hCLI2, hBal3, ?_, hlit_top hnot_sub, ?_⟩
  · let a₀ := errata1CoordEquiv (1, false); let a₁ := errata1CoordEquiv (1, true)
    let m : ℕ := max a₀ a₁ + 1
    refine ⟨m, by omega, fun b hb ↦ ?_⟩
    have hb_mem : b ∈ ({a₀, a₁} : Set ℕ) := by
      simpa [a, a₀, a₁] using errata1_orbit_subset_fiber (le_rfl : 1 ≤ 1) a hb
    have hb_lt : b < m := by rcases hb_mem with rfl | rfl <;> omega
    have hsub_m : (permSubgroupOpenSubgroup G m : Set G) ⊆ (permPointStabilizer G b : Set G) :=
      fun g hg ↦ (mem_permSubgroupOpenSubgroup_iff.mp hg) b hb_lt
    have h0 : literalNhdsRank G (permPointStabilizer G b : Set G)
        (permSubgroupOpenSubgroup G m : Set G) = 0 := by
      classical rw [literalNhdsRank_def]; split_ifs with hex
      · rw [WithTop.coe_eq_zero]
        exact le_bot_iff.mp (csInf_le (OrderBot.bddBelow _)
          ((literalNhdsRankLE_zero_iff _ _).mpr hsub_m))
      · exact (hex ⟨0, (literalNhdsRankLE_zero_iff _ _).mpr hsub_m⟩).elim
    rw [h0]; exact zero_lt_one
  · rw [literalGroupRk_def]; refine top_unique ?_
    have htop_a := hlit_top (U := Set.univ) fun h ↦ hnot_sub ((Set.subset_univ _).trans h)
    calc (⊤ : WithTop Ordinal.{0})
        = literalNhdsRank G (permPointStabilizer G a : Set G) Set.univ + 1 := by
          rw [htop_a, WithTop.top_add]
      _ ≤ ⨆ V : { V : Set G // IsOpenNhdsOne V }, (literalNhdsRank G V.1 Set.univ + 1) :=
          le_iSup (fun V : { V : Set G // IsOpenNhdsOne V } ↦
            literalNhdsRank G V.1 Set.univ + 1)
            ⟨(permPointStabilizer G a : Set G), isOpenNhdsOne_coe_openSubgroup _⟩

end Errata1Counterexample

end Papers.arxiv_2605_24379
