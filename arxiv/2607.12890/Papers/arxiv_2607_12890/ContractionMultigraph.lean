module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Lozano, Shahla Nasserasr, Thomas
   Wall, "Claw-free cubic graphs and zero forcing", arXiv:2607.12890v1,
   https://arxiv.org/abs/2607.12890v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12890.UnitPartition
public import Papers.arxiv_2607_12890.DiamondNecklace
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.Graph.Basic
public import TauCeti.Combinatorics.Graph.Regular
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic

/-!
# Contraction Multigraphs and Zero Forcing Upper Bound (`arXiv:2607.12890v1`)

Formalization of Section 2.3 (lines 1131–1157) of Jorge Lozano, Shahla Nasserasr, and Thomas Wall,
*"Claw-free cubic graphs and zero forcing"* (`arXiv:2607.12890v1`):
- Structure of diamond units (degree-2 tips with unique external neighbors and degree-3 hubs),
  maximal diamond chains, and diamond bracelets in connected claw-free cubic graphs
  $G \not\cong K_4$.
- The reduced diamond-free cubic simple graph $G'$ and the 3-regular contraction multigraph
  $M_{G'}$ on `triangleUnits G` with edges `Sym2 (TriangleVert G)`.
- Hamiltonian contraction multigraphs (`IsHamiltonianMultigraph`) and preservation under
  Hamiltonicity of $G$.
- Lemma `\label{no_cut_edge}` (`zeroForcingNumber_le_of_hamiltonian_contraction`): if $M_{G'}$ is
  Hamiltonian (or $T = 0$), then $2 Z(G) \le T + 2D + 4$ (i.e., $Z(G) \le T/2 + D + 2$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_12890

open SimpleGraph

/-! ### 1. Diamond Unit Tips, Hubs, and External Neighbors -/

section UnitIncidence

variable {V : Type*}

/-- The **tip vertices** of a subset `d : Finset V` in `G`: those vertices of `d` that have at
least one neighbor outside `d`. For a diamond unit `d` in a cubic graph, `diamondTips G d` is
canonically the pair `{a, b}` of degree-2 vertices of `G[d]`. -/
noncomputable def diamondTips (G : SimpleGraph V) (d : Finset V) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ w ∉ d, G.Adj v w) (Classical.decPred _) d

/-- Definitional expansion of `diamondTips`. -/
lemma diamondTips_def (G : SimpleGraph V) (d : Finset V) :
    diamondTips G d = @Finset.filter V (fun v ↦ ∃ w ∉ d, G.Adj v w) (Classical.decPred _) d :=
  rfl

/-- Membership characterization for `diamondTips`. -/
@[simp, grind =]
lemma mem_diamondTips_iff (G : SimpleGraph V) (d : Finset V) (v : V) :
    v ∈ diamondTips G d ↔ v ∈ d ∧ ∃ w ∉ d, G.Adj v w := by
  classical
  simp [diamondTips]

/-- The **hub vertices** `d \ diamondTips G d` of a diamond unit `d`. -/
noncomputable def diamondHubs (G : SimpleGraph V) (d : Finset V) : Finset V :=
  @SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) d (diamondTips G d)

/-- Definitional expansion of `diamondHubs`. -/
lemma diamondHubs_def (G : SimpleGraph V) (d : Finset V) :
    diamondHubs G d =
      @SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) d (diamondTips G d) :=
  rfl

/-- Membership characterization for `diamondHubs`. -/
@[simp, grind =]
lemma mem_diamondHubs_iff (G : SimpleGraph V) (d : Finset V) (v : V) :
    v ∈ diamondHubs G d ↔ v ∈ d ∧ v ∉ diamondTips G d := by
  classical
  simp [diamondHubs]

private lemma exists_unique_ext_of_two_internal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {S : Finset V} {x y z : V}
    (hyS : y ∈ S) (hzS : z ∈ S) (hyz : y ≠ z) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hS_sub : S ⊆ {x, y, z}) :
    ∃! w : V, w ∉ S ∧ G.Adj x w := by
  have hsub : ({y, z} : Finset V) ⊆ G.neighborFinset x := by
    intro q hq; rw [mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hcubic x,
      Finset.card_pair hyz])
  have hw_mem : w ∈ G.neighborFinset x \ {y, z} := by rw [hw]; simp
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
    at hw_mem
  have hw_not_S : w ∉ S := fun hwS ↦ by
    have := hS_sub hwS; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact G.loopless.irrefl _ hw_mem.1
    · exact hw_mem.2.1 rfl
    · exact hw_mem.2.2 rfl
  refine ⟨w, ⟨hw_not_S, hw_mem.1⟩, fun w' ⟨hw'_not_S, hw'_adj⟩ ↦ ?_⟩
  have hw'_mem : w' ∈ G.neighborFinset x \ {y, z} := by
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨hw'_adj, ?_, ?_⟩ <;> rintro rfl <;> exact hw'_not_S (by assumption)
  rw [hw, Finset.mem_singleton] at hw'_mem; exact hw'_mem

/-- In a cubic graph, every diamond unit `d` splits into two non-adjacent tip vertices (each having
a unique external neighbor outside `d`) and two adjacent hub vertices (whose neighbors all lie in
`d`). -/
lemma diamondUnit_tips_and_hubs [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d) :
    ∃ a b c h : V,
      a ≠ b ∧ a ≠ c ∧ a ≠ h ∧ b ≠ c ∧ b ≠ h ∧ c ≠ h ∧
      d = {a, b, c, h} ∧
      diamondTips G d = {a, b} ∧
      diamondHubs G d = {c, h} ∧
      ¬ G.Adj a b ∧ G.Adj c h ∧
      G.Adj c a ∧ G.Adj c b ∧ G.Adj h a ∧ G.Adj h b ∧
      (∃! wa : V, wa ∉ d ∧ G.Adj a wa) ∧
      (∃! wb : V, wb ∉ d ∧ G.Adj b wb) := by
  obtain ⟨e⟩ := hd
  let a := (e 0).1; let c := (e 1).1; let h := (e 2).1; let b := (e 3).1
  have hne : ∀ p q : Fin 4, p ≠ q → (e p).1 ≠ (e q).1 :=
    fun p q hpq heq ↦ hpq (e.injective (Subtype.ext heq))
  have hadj : ∀ p q : Fin 4, SimpleGraph.diamondGraph.Adj p q ↔ G.Adj (e p).1 (e q).1 :=
    fun p q ↦ e.map_adj_iff.symm
  have hab := hne 0 3 (by decide); have hac := hne 0 1 (by decide); have hah := hne 0 2 (by decide)
  have hbc := hne 3 1 (by decide); have hbh := hne 3 2 (by decide); have hch := hne 1 2 (by decide)
  have hd_eq : d = {a, b, c, h} := by
    ext w; simp only [a, b, c, h, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · have hjv := congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)
      generalize e.symm ⟨w, hw⟩ = j at hjv; fin_cases j <;> simp_all
    · rcases hw with rfl | rfl | rfl | rfl <;> exact (e _).2
  have hnab : ¬ G.Adj a b := (hadj 0 3).not.mp (by decide)
  have hadj_ch : G.Adj c h := (hadj 1 2).mp (by decide)
  have hadj_ca : G.Adj c a := (hadj 1 0).mp (by decide)
  have hadj_cb : G.Adj c b := (hadj 1 3).mp (by decide)
  have hadj_ha : G.Adj h a := (hadj 2 0).mp (by decide)
  have hadj_hb : G.Adj h b := (hadj 2 3).mp (by decide)
  have hN_triple : ∀ u x y z : V, x ≠ y → x ≠ z → y ≠ z →
      G.Adj u x → G.Adj u y → G.Adj u z → G.neighborFinset u = {x, y, z} := by
    intro u x y z hxy hxz hyz hux huy huz
    refine (Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]; rcases hw with rfl | rfl | rfl <;> assumption
    · rw [card_neighborFinset_eq_degree, hcubic u,
        Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  have hNc := hN_triple c a b h hab hah hbh hadj_ca hadj_cb hadj_ch
  have hNh := hN_triple h a b c hab hac hbc hadj_ha hadj_hb hadj_ch.symm
  have hex_tip : ∀ u v : V, ¬ G.Adj u v → G.Adj u c → G.Adj u h → d = {u, v, c, h} →
      ∃! w : V, w ∉ d ∧ G.Adj u w := by
    intro u v hnuv hadj_uc hadj_uh hd_uv
    obtain ⟨w, ⟨hw_not, hw_adj⟩, hw_uniq⟩ := exists_unique_ext_of_two_internal (S := {u, c, h})
      (x := u) hcubic (by simp [c]) (by simp [h]) hch hadj_uc hadj_uh Finset.Subset.rfl
    have hw_d : w ∉ d := fun hwd ↦ by
      rw [hd_uv] at hwd; simp only [Finset.mem_insert, Finset.mem_singleton] at hwd hw_not
      rcases hwd with rfl | rfl | rfl | rfl
      · exact hw_not (Or.inl rfl)
      · exact hnuv hw_adj
      · exact hw_not (Or.inr (Or.inl rfl))
      · exact hw_not (Or.inr (Or.inr rfl))
    refine ⟨w, ⟨hw_d, hw_adj⟩, fun w' ⟨hw'd, hw'adj⟩ ↦ hw_uniq w' ⟨fun hw' ↦ hw'd ?_, hw'adj⟩⟩
    rw [hd_uv]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw' ⊢; tauto
  have hex_a := hex_tip a b hnab hadj_ca.symm hadj_ha.symm hd_eq
  have hex_b := hex_tip b a (fun hba ↦ hnab hba.symm) hadj_cb.symm hadj_hb.symm
    (by rw [hd_eq]; ext; simp; tauto)
  have htips : diamondTips G d = {a, b} := by
    ext x; simp only [mem_diamondTips_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hxd, w, hwd, hxw⟩ ↦ ?_, ?_⟩
    · rw [hd_eq] at hxd; simp only [Finset.mem_insert, Finset.mem_singleton] at hxd
      rcases hxd with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hw_in : w ∈ ({a, b, h} : Finset V) := hNc ▸ (mem_neighborFinset G c w).mpr hxw
        exfalso; apply hwd; rw [hd_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in ⊢; tauto
      · have hw_in : w ∈ ({a, b, c} : Finset V) := hNh ▸ (mem_neighborFinset G h w).mpr hxw
        exfalso; apply hwd; rw [hd_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in ⊢; tauto
    · rintro (rfl | rfl)
      · obtain ⟨wa, hwa, _⟩ := hex_a; exact ⟨by rw [hd_eq]; simp, wa, hwa.1, hwa.2⟩
      · obtain ⟨wb, hwb, _⟩ := hex_b; exact ⟨by rw [hd_eq]; simp, wb, hwb.1, hwb.2⟩
  have hhubs : diamondHubs G d = {c, h} := by
    rw [diamondHubs_def, htips, hd_eq]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind
  exact ⟨a, b, c, h, hab, hac, hah, hbc, hbh, hch, hd_eq, htips, hhubs,
    hnab, hadj_ch, hadj_ca, hadj_cb, hadj_ha, hadj_hb, hex_a, hex_b⟩

/-- Every diamond unit in a cubic graph has cardinality `2` for its tip set. -/
lemma card_diamondTips_eq_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d) :
    (diamondTips G d).card = 2 := by
  classical
  obtain ⟨a, b, _, _, hab, _, _, _, _, _, _, htips, _⟩ := diamondUnit_tips_and_hubs hcubic hd
  rw [htips, Finset.card_pair hab]

/-- Each tip vertex `x ∈ diamondTips G d` of a diamond unit `d` in a cubic graph has a unique
external neighbor outside `d`. -/
lemma exists_unique_ext_of_mem_diamondTips [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) :
    ∃! w : V, w ∉ d ∧ G.Adj x w := by
  classical
  obtain ⟨a, b, _, _, _, _, _, _, _, _, _, htips, _, _, _, _, _, _, _, hexa, hexb⟩ :=
    diamondUnit_tips_and_hubs hcubic hd
  rw [htips, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hexa
  · exact hexb

/-- The unique external neighbor outside `d` of a tip vertex `x ∈ diamondTips G d`. -/
noncomputable def diamondTipExt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) : V :=
  Classical.choose (exists_unique_ext_of_mem_diamondTips hcubic hd hx)

lemma diamondTipExt_notMem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) : diamondTipExt G hcubic hd hx ∉ d :=
  (Classical.choose_spec (exists_unique_ext_of_mem_diamondTips hcubic hd hx)).1.1

lemma diamondTipExt_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) : G.Adj x (diamondTipExt G hcubic hd hx) :=
  (Classical.choose_spec (exists_unique_ext_of_mem_diamondTips hcubic hd hx)).1.2

lemma diamondTipExt_unique [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x w : V} (hx : x ∈ diamondTips G d) (hwd : w ∉ d) (hxw : G.Adj x w) :
    w = diamondTipExt G hcubic hd hx :=
  (Classical.choose_spec (exists_unique_ext_of_mem_diamondTips hcubic hd hx)).2 w ⟨hwd, hxw⟩

/-- For a diamond unit `d` in a cubic graph, any edge `{u, w}` with `u ∈ d` and `w ∉ d` has
`u ∈ diamondTips G d` and `w = diamondTipExt G hcubic hd hu`. -/
lemma adj_diamondUnit_boundary_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {u w : V} (hud : u ∈ d) (hwd : w ∉ d) :
    G.Adj u w ↔ ∃ hu : u ∈ diamondTips G d, w = diamondTipExt G hcubic hd hu := by
  refine ⟨fun huw ↦ ?_, fun ⟨hu, hw⟩ ↦ hw ▸ diamondTipExt_adj hcubic hd hu⟩
  have hu : u ∈ diamondTips G d := (mem_diamondTips_iff G d u).mpr ⟨hud, w, hwd, huw⟩
  exact ⟨hu, diamondTipExt_unique hcubic hd hu hwd huw⟩

lemma exists_otherDiamondTip [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) : ∃ y : V, y ∈ diamondTips G d ∧ y ≠ x := by
  classical
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
    (by rw [Finset.card_erase_of_mem hx, card_diamondTips_eq_two hcubic hd])
  have hm : y ∈ (diamondTips G d).erase x := by rw [hy]; simp
  exact ⟨y, Finset.mem_of_mem_erase hm, Finset.ne_of_mem_erase hm⟩

/-- The opposite tip vertex in `diamondTips G d` of a tip `x ∈ diamondTips G d`. -/
noncomputable def otherDiamondTip [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) : V :=
  Classical.choose (exists_otherDiamondTip hcubic hd hx)

lemma otherDiamondTip_mem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) : otherDiamondTip G hcubic hd hx ∈ diamondTips G d :=
  (Classical.choose_spec (exists_otherDiamondTip hcubic hd hx)).1

lemma otherDiamondTip_ne [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) : otherDiamondTip G hcubic hd hx ≠ x :=
  (Classical.choose_spec (exists_otherDiamondTip hcubic hd hx)).2

lemma diamondTips_eq_pair_of_mem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) :
    diamondTips G d = {x, otherDiamondTip G hcubic hd hx} := by
  refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact otherDiamondTip_mem hcubic hd hx
  · rw [card_diamondTips_eq_two hcubic hd, Finset.card_pair (otherDiamondTip_ne hcubic hd hx).symm]

lemma otherDiamondTip_involutive [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) :
    otherDiamondTip G hcubic hd (otherDiamondTip_mem hcubic hd hx) = x := by
  classical
  let hy := otherDiamondTip_mem hcubic hd hx
  have hz_mem : otherDiamondTip G hcubic hd hy ∈ ({x, otherDiamondTip G hcubic hd hx} : Finset V) :=
    diamondTips_eq_pair_of_mem hcubic hd hx ▸ otherDiamondTip_mem hcubic hd hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
  exact hz_mem.resolve_right (otherDiamondTip_ne hcubic hd hy)

/-- Each vertex `v` of a triangle unit `t` in a cubic graph has a unique external neighbor
outside `t`. -/
lemma exists_unique_ext_of_mem_triangleUnit [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {t : Finset V} (ht : IsTriangleUnit G t)
    {v : V} (hv : v ∈ t) : ∃! w : V, w ∉ t ∧ G.Adj v w := by
  classical
  obtain ⟨y, z, hyz, ht_erase⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hv, ht.card_eq])
  have hteq : t = {v, y, z} := by
    rw [← Finset.insert_erase hv, ht_erase, Finset.insert_eq, Finset.insert_eq]
  have hcl := ht.1.isClique
  exact exists_unique_ext_of_two_internal hcubic (by rw [hteq]; simp) (by rw [hteq]; simp) hyz
    (hcl hv (by rw [hteq]; simp) (Finset.ne_of_mem_erase (by rw [ht_erase]; simp)).symm)
    (hcl hv (by rw [hteq]; simp) (Finset.ne_of_mem_erase (by rw [ht_erase]; simp)).symm)
    (by rw [hteq])

/-- The unique external neighbor outside `t` of a vertex `v ∈ t` in a triangle unit `t`. -/
noncomputable def triVertExt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {t : Finset V} (ht : IsTriangleUnit G t)
    {v : V} (hv : v ∈ t) : V :=
  Classical.choose (exists_unique_ext_of_mem_triangleUnit hcubic ht hv)

lemma triVertExt_notMem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {t : Finset V} (ht : IsTriangleUnit G t)
    {v : V} (hv : v ∈ t) : triVertExt G hcubic ht hv ∉ t :=
  (Classical.choose_spec (exists_unique_ext_of_mem_triangleUnit hcubic ht hv)).1.1

lemma triVertExt_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {t : Finset V} (ht : IsTriangleUnit G t)
    {v : V} (hv : v ∈ t) : G.Adj v (triVertExt G hcubic ht hv) :=
  (Classical.choose_spec (exists_unique_ext_of_mem_triangleUnit hcubic ht hv)).1.2

lemma triVertExt_unique [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {t : Finset V} (ht : IsTriangleUnit G t)
    {v w : V} (hv : v ∈ t) (hwt : w ∉ t) (hvw : G.Adj v w) : w = triVertExt G hcubic ht hv :=
  (Classical.choose_spec (exists_unique_ext_of_mem_triangleUnit hcubic ht hv)).2 w ⟨hwt, hvw⟩

/-- The unique triangle or diamond unit containing vertex `v` in a finite connected claw-free
cubic graph `G ≇ K₄`. -/
noncomputable def unitOf [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (v : V) : Finset V :=
  Classical.choose (exists_unique_unit_mem hconn hclaw hcubic hnk4 v)

lemma mem_unitOf [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (v : V) :
    v ∈ unitOf G hconn hclaw hcubic hnk4 v :=
  (Classical.choose_spec (exists_unique_unit_mem hconn hclaw hcubic hnk4 v)).1.1

lemma unitOf_isUnit [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (v : V) :
    IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 v) ∨
      IsDiamondUnit G (unitOf G hconn hclaw hcubic hnk4 v) :=
  (Classical.choose_spec (exists_unique_unit_mem hconn hclaw hcubic hnk4 v)).1.2

lemma unitOf_eq_of_mem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {u : Finset V} {v : V}
    (hv : v ∈ u) (hu : IsTriangleUnit G u ∨ IsDiamondUnit G u) :
    unitOf G hconn hclaw hcubic hnk4 v = u :=
  ((Classical.choose_spec (exists_unique_unit_mem hconn hclaw hcubic hnk4 v)).2 u ⟨hv, hu⟩).symm

lemma unitOf_eq_of_mem_of_mem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {u w : V}
    (hw : w ∈ unitOf G hconn hclaw hcubic hnk4 u) :
    unitOf G hconn hclaw hcubic hnk4 w = unitOf G hconn hclaw hcubic hnk4 u :=
  unitOf_eq_of_mem hconn hclaw hcubic hnk4 hw (unitOf_isUnit hconn hclaw hcubic hnk4 u)

end UnitIncidence

/-! ### 2. Diamond Chains, Bracelets, Reduced Graph $G'$, and Contraction Multigraph $M_{G'}$ -/

section ContractionMultigraphConstruction

variable {V : Type*}

/-- Vertices of `G` belonging to triangle units (the vertex set of the reduced graph $G'$). -/
def TriangleVert [Fintype V] (G : SimpleGraph V) : Type _ :=
  {v : V // ∃ t ∈ triangleUnits G, v ∈ t}

noncomputable instance [Fintype V] (G : SimpleGraph V) : Fintype (TriangleVert G) := by
  classical
  exact Subtype.fintype _

instance [Fintype V] [DecidableEq V] (G : SimpleGraph V) : DecidableEq (TriangleVert G) :=
  Subtype.instDecidableEq

/-- The unique triangle unit containing a triangle vertex `u : TriangleVert G`. -/
noncomputable def triOf [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) :
    triangleUnits G :=
  ⟨unitOf G hconn hclaw hcubic hnk4 u.1, by
    obtain ⟨t, ht, hut⟩ := u.2
    have htu : IsTriangleUnit G t := (mem_triangleUnits_iff G t).mp ht
    rw [unitOf_eq_of_mem hconn hclaw hcubic hnk4 hut (Or.inl htu)]
    exact ht⟩

lemma mem_triOf [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) :
    u.1 ∈ (triOf hconn hclaw hcubic hnk4 u).1 :=
  mem_unitOf hconn hclaw hcubic hnk4 u.1

lemma triOf_eq_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (u : TriangleVert G) (t : triangleUnits G) :
    triOf hconn hclaw hcubic hnk4 u = t ↔ u.1 ∈ t.1 := by
  refine ⟨fun h ↦ h ▸ mem_triOf hconn hclaw hcubic hnk4 u, fun hut ↦ Subtype.ext ?_⟩
  exact unitOf_eq_of_mem hconn hclaw hcubic hnk4 hut
    (Or.inl ((mem_triangleUnits_iff G t.1).mp t.2))

/-- One-step transition along a diamond chain on external stubs `(prev, cur)`: if `cur` lies in
a diamond unit `d` with `prev ∉ d`, advances from the entry tip `cur` to the exit tip `tipOut`
and its unique external neighbor `next`. -/
noncomputable def diamondStubStep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (p : V × V) : V × V :=
  let U := unitOf G hconn hclaw hcubic hnk4 p.2
  @dite (V × V) (IsTriangleUnit G U) (Classical.propDecidable _) (fun _ ↦ p) fun hU ↦
    have hd : IsDiamondUnit G U := (unitOf_isUnit hconn hclaw hcubic hnk4 p.2).resolve_left hU
    @dite (V × V) (p.2 ∈ diamondTips G U) (Classical.propDecidable _)
      (fun hcur ↦
        (otherDiamondTip G hcubic hd hcur,
          diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd hcur)))
      (fun _ ↦ p)

private lemma diamondStubStep_invariant [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p : V × V}
    (hadj : G.Adj p.1 p.2) (hnot : p.1 ∉ unitOf G hconn hclaw hcubic hnk4 p.2) :
    let q := diamondStubStep hconn hclaw hcubic hnk4 p
    G.Adj q.1 q.2 ∧ q.1 ∉ unitOf G hconn hclaw hcubic hnk4 q.2 ∧
      (IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 p.2) → q = p) ∧
      (¬ IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 p.2) →
        ∃ (hd : IsDiamondUnit G (unitOf G hconn hclaw hcubic hnk4 p.2))
          (hcur : p.2 ∈ diamondTips G (unitOf G hconn hclaw hcubic hnk4 p.2)),
          p.1 = diamondTipExt G hcubic hd hcur ∧
          q = (otherDiamondTip G hcubic hd hcur,
            diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd hcur))) := by
  dsimp only [diamondStubStep]; set U := unitOf G hconn hclaw hcubic hnk4 p.2
  split_ifs with hU hcur
  · exact ⟨hadj, hnot, fun _ ↦ rfl, fun hn ↦ absurd hU hn⟩
  · have hd : IsDiamondUnit G U := (unitOf_isUnit hconn hclaw hcubic hnk4 p.2).resolve_left hU
    set tipOut := otherDiamondTip G hcubic hd hcur
    set htipOut := otherDiamondTip_mem hcubic hd hcur
    set next := diamondTipExt G hcubic hd htipOut
    have htipOut_not : tipOut ∉ unitOf G hconn hclaw hcubic hnk4 next := by
      intro hm
      have heq := unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm
      have htip_unit : unitOf G hconn hclaw hcubic hnk4 tipOut = U :=
        unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 ((mem_diamondTips_iff G _ _).mp htipOut).1
      rw [htip_unit] at heq; apply diamondTipExt_notMem hcubic hd htipOut
      rw (occs := [1]) [heq]; exact mem_unitOf hconn hclaw hcubic hnk4 next
    have hp1 := ((adj_diamondUnit_boundary_iff hcubic hd
      (mem_unitOf hconn hclaw hcubic hnk4 p.2) hnot).mp hadj.symm).2
    exact ⟨diamondTipExt_adj hcubic hd htipOut, htipOut_not,
      fun htri ↦ absurd htri hU, fun _ ↦ ⟨hd, hcur, hp1, rfl⟩⟩
  · have hd : IsDiamondUnit G U := (unitOf_isUnit hconn hclaw hcubic hnk4 p.2).resolve_left hU
    exact absurd ((adj_diamondUnit_boundary_iff hcubic hd
      (mem_unitOf hconn hclaw hcubic hnk4 p.2) hnot).mp hadj.symm).1 hcur

private lemma diamondStubStep_fst_unit_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p : V × V}
    (hadj : G.Adj p.1 p.2) (hnot : p.1 ∉ unitOf G hconn hclaw hcubic hnk4 p.2)
    (hdiam : ¬ IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 p.2)) :
    unitOf G hconn hclaw hcubic hnk4 (diamondStubStep hconn hclaw hcubic hnk4 p).1 =
      unitOf G hconn hclaw hcubic hnk4 p.2 := by
  obtain ⟨hd, hcur, _, hq⟩ :=
    (diamondStubStep_invariant hconn hclaw hcubic hnk4 hadj hnot).2.2.2 hdiam
  rw [congrArg Prod.fst hq]
  exact unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4
    ((mem_diamondTips_iff G _ _).mp (otherDiamondTip_mem hcubic hd hcur)).1

private lemma diamondStubStep_iterate_invariant [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p₀ : V × V}
    (hadj₀ : G.Adj p₀.1 p₀.2) (hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2) :
    ∀ k : ℕ, G.Adj ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).1
        ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2 ∧
      ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).1 ∉
        unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2 := by
  intro k; induction k with
  | zero => exact ⟨hadj₀, hnot₀⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := diamondStubStep_invariant hconn hclaw hcubic hnk4 ih.1 ih.2
    exact ⟨hstep.1, hstep.2.1⟩

private lemma otherDiamondTip_congr [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {U₁ U₂ : Finset V} (hU : U₁ = U₂)
    (hd₁ : IsDiamondUnit G U₁) (hd₂ : IsDiamondUnit G U₂)
    {x₁ x₂ : V} (hx₁ : x₁ ∈ diamondTips G U₁) (hx₂ : x₂ ∈ diamondTips G U₂) (hx : x₁ = x₂) :
    otherDiamondTip G hcubic hd₁ hx₁ = otherDiamondTip G hcubic hd₂ hx₂ := by subst hU hx; rfl

private lemma diamondTipExt_congr [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) {U₁ U₂ : Finset V} (hU : U₁ = U₂)
    (hd₁ : IsDiamondUnit G U₁) (hd₂ : IsDiamondUnit G U₂)
    {x₁ x₂ : V} (hx₁ : x₁ ∈ diamondTips G U₁) (hx₂ : x₂ ∈ diamondTips G U₂) (hx : x₁ = x₂) :
    diamondTipExt G hcubic hd₁ hx₁ = diamondTipExt G hcubic hd₂ hx₂ := by subst hU hx; rfl

private lemma diamondStubStep_inj_on_diamond [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p q : V × V}
    (hadjp : G.Adj p.1 p.2) (hnotp : p.1 ∉ unitOf G hconn hclaw hcubic hnk4 p.2)
    (hadjq : G.Adj q.1 q.2) (hnotq : q.1 ∉ unitOf G hconn hclaw hcubic hnk4 q.2)
    (hdp : ¬ IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 p.2))
    (hdq : ¬ IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 q.2))
    (heq : diamondStubStep hconn hclaw hcubic hnk4 p = diamondStubStep hconn hclaw hcubic hnk4 q) :
    p = q := by
  obtain ⟨hdp', hcurp, hp1, hqp⟩ :=
    (diamondStubStep_invariant hconn hclaw hcubic hnk4 hadjp hnotp).2.2.2 hdp
  obtain ⟨hdq', hcurq, hq1, hqq⟩ :=
    (diamondStubStep_invariant hconn hclaw hcubic hnk4 hadjq hnotq).2.2.2 hdq
  rw [hqp, hqq] at heq
  have htip_eq : otherDiamondTip G hcubic hdp' hcurp = otherDiamondTip G hcubic hdq' hcurq :=
    congrArg Prod.fst heq
  have hU_eq : unitOf G hconn hclaw hcubic hnk4 p.2 = unitOf G hconn hclaw hcubic hnk4 q.2 := by
    have hm1 := ((mem_diamondTips_iff G _ _).mp (otherDiamondTip_mem hcubic hdp' hcurp)).1
    have hm2 := ((mem_diamondTips_iff G _ _).mp (otherDiamondTip_mem hcubic hdq' hcurq)).1
    rw [← unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm1,
      ← unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm2, htip_eq]
  have hp2_eq : p.2 = q.2 := by
    rw [← otherDiamondTip_involutive hcubic hdp' hcurp,
      ← otherDiamondTip_involutive hcubic hdq' hcurq]
    exact otherDiamondTip_congr hcubic hU_eq hdp' hdq'
      (otherDiamondTip_mem hcubic hdp' hcurp) (otherDiamondTip_mem hcubic hdq' hcurq) htip_eq
  exact Prod.ext
    (by rw [hp1, hq1]; exact diamondTipExt_congr hcubic hU_eq hdp' hdq' hcurp hcurq hp2_eq) hp2_eq

private lemma diamondStubStep_no_reversal [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p₀ : V × V}
    (hadj₀ : G.Adj p₀.1 p₀.2) (hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2)
    {M : ℕ} (hno : ∀ j < M, ¬ IsTriangleUnit G
      (unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2)) :
    ∀ d a b : ℕ, b - a ≤ d → a ≤ b → b ≤ M →
      (diamondStubStep hconn hclaw hcubic hnk4)^[a] p₀ =
        (((diamondStubStep hconn hclaw hcubic hnk4)^[b] p₀).2,
          ((diamondStubStep hconn hclaw hcubic hnk4)^[b] p₀).1) → False := by
  let seq : ℕ → V × V := fun k ↦ (diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀
  have hinv := diamondStubStep_iterate_invariant hconn hclaw hcubic hnk4 hadj₀ hnot₀
  have hstep_at : ∀ r, seq (r + 1) = diamondStubStep hconn hclaw hcubic hnk4 (seq r) :=
    fun r ↦ Function.iterate_succ_apply' _ _ _
  intro d; induction d with
  | zero =>
    intro a b hle hab _ hrev; have heq : a = b := by omega
    subst heq; have h1 := (hinv a).1; rw [congrArg Prod.fst hrev] at h1
    exact G.loopless.irrefl _ h1
  | succ d ih =>
    intro a b hle hab hb hrev
    by_cases hab_eq : a = b
    · subst hab_eq; have h1 := (hinv a).1; rw [congrArg Prod.fst hrev] at h1
      exact G.loopless.irrefl _ h1
    · obtain ⟨hda, hcura, _, hqa⟩ :=
        (diamondStubStep_invariant hconn hclaw hcubic hnk4 (hinv a).1 (hinv a).2).2.2.2
          (hno a (by omega))
      by_cases hab1 : a + 1 = b
      · subst hab1; have hsnd : (seq a).2 = (seq (a + 1)).1 := congrArg Prod.snd hrev
        rw [hstep_at a, hqa] at hsnd; exact otherDiamondTip_ne hcubic hda hcura hsnd.symm
      · obtain ⟨hdb, hcurb, hpb1, hqb⟩ :=
          (diamondStubStep_invariant hconn hclaw hcubic hnk4
            (hinv (b - 1)).1 (hinv (b - 1)).2).2.2.2 (hno (b - 1) (by omega))
        have hsb : seq b = diamondStubStep hconn hclaw hcubic hnk4 (seq (b - 1)) := by
          rw [← show b - 1 + 1 = b by omega]; exact hstep_at (b - 1)
        have hsnd_eq : (seq a).2 = (seq b).1 := congrArg Prod.snd hrev
        rw [hsb, hqb] at hsnd_eq
        have hU_ab : unitOf G hconn hclaw hcubic hnk4 (seq a).2 =
            unitOf G hconn hclaw hcubic hnk4 (seq (b - 1)).2 := by
          rw [hsnd_eq, ← congrArg Prod.fst hqb, ← hsb]
          exact hsb ▸ diamondStubStep_fst_unit_eq hconn hclaw hcubic hnk4
            (hinv (b - 1)).1 (hinv (b - 1)).2 (hno (b - 1) (by omega))
        have htip_back : otherDiamondTip G hcubic hda hcura = (seq (b - 1)).2 :=
          (otherDiamondTip_congr hcubic hU_ab hda hdb hcura
            (otherDiamondTip_mem hcubic hdb hcurb) hsnd_eq).trans
            (otherDiamondTip_involutive hcubic hdb hcurb)
        refine ih (a + 1) (b - 1) (by omega) (by omega) (by omega) ?_
        change seq (a + 1) = ((seq (b - 1)).2, (seq (b - 1)).1)
        rw [hstep_at a, hqa]; refine Prod.ext htip_back ?_; rw [hpb1]
        exact diamondTipExt_congr hcubic hU_ab hda hdb
          (otherDiamondTip_mem hcubic hda hcura) hcurb htip_back

private lemma diamondStubStep_unit_inj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p₀ : V × V}
    (hadj₀ : G.Adj p₀.1 p₀.2) (hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2)
    {M : ℕ} (hno : ∀ j < M, ¬ IsTriangleUnit G
      (unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2))
    (hinj_seq : ∀ i < M, ∀ j < M,
      (diamondStubStep hconn hclaw hcubic hnk4)^[i] p₀ =
        (diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀ → i = j) :
    ∀ i < M, ∀ j < M,
      unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[i] p₀).2 =
        unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2 →
        i = j := by
  classical
  let seq : ℕ → V × V := fun k ↦ (diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀
  have hinv := diamondStubStep_iterate_invariant hconn hclaw hcubic hnk4 hadj₀ hnot₀
  have hrev := diamondStubStep_no_reversal hconn hclaw hcubic hnk4 hadj₀ hnot₀ hno
  intro i hi j hj hu_eq
  wlog hij : i ≤ j generalizing i j
  · exact (this j hj i hi hu_eq.symm (by omega)).symm
  have hdi : IsDiamondUnit G (unitOf G hconn hclaw hcubic hnk4 (seq i).2) :=
    (unitOf_isUnit hconn hclaw hcubic hnk4 (seq i).2).resolve_left (hno i hi)
  have hdj : IsDiamondUnit G (unitOf G hconn hclaw hcubic hnk4 (seq j).2) :=
    (unitOf_isUnit hconn hclaw hcubic hnk4 (seq j).2).resolve_left (hno j hj)
  obtain ⟨hcuri, hpi1⟩ := (adj_diamondUnit_boundary_iff hcubic hdi
    (mem_unitOf hconn hclaw hcubic hnk4 (seq i).2) (hinv i).2).mp (hinv i).1.symm
  obtain ⟨hcurj, hpj1⟩ := (adj_diamondUnit_boundary_iff hcubic hdj
    (mem_unitOf hconn hclaw hcubic hnk4 (seq j).2) (hinv j).2).mp (hinv j).1.symm
  by_cases hp2_eq : (seq i).2 = (seq j).2
  · exact hinj_seq i hi j hj (Prod.ext (by
      rw [hpi1, hpj1]; exact diamondTipExt_congr hcubic hu_eq hdi hdj hcuri hcurj hp2_eq) hp2_eq)
  · exfalso
    have hm : (seq j).2 ∈ ({(seq i).2, otherDiamondTip G hcubic hdi hcuri} : Finset V) :=
      diamondTips_eq_pair_of_mem hcubic hdi hcuri ▸ (hu_eq ▸ hcurj)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have htip_eq_j : otherDiamondTip G hcubic hdi hcuri = (seq j).2 :=
      (hm.resolve_left (Ne.symm hp2_eq)).symm
    obtain ⟨_, _, _, hqi⟩ :=
      (diamondStubStep_invariant hconn hclaw hcubic hnk4 (hinv i).1 (hinv i).2).2.2.2 (hno i hi)
    have hrev_i1 : seq (i + 1) = ((seq j).2, (seq j).1) := by
      dsimp only [seq]; rw [Function.iterate_succ_apply', hqi]; refine Prod.ext htip_eq_j ?_
      rw [hpj1]; exact diamondTipExt_congr hcubic hu_eq hdi hdj
        (otherDiamondTip_mem hcubic hdi hcuri) hcurj htip_eq_j
    by_cases hij1 : i + 1 ≤ j
    · exact hrev (j - (i + 1)) (i + 1) j le_rfl hij1 (by omega) hrev_i1
    · exact hp2_eq (congrArg (fun k ↦ (seq k).2) (by omega : i = j))

private lemma exists_triangle_step_of_stub [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (htri_pos : 0 < triangleUnitCount G) {p₀ : V × V}
    (hadj₀ : G.Adj p₀.1 p₀.2) (hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2) :
    ∃ k ≤ diamondUnitCount G,
      IsTriangleUnit G
        (unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2) ∧
      ∀ j < k, ¬ IsTriangleUnit G
        (unitOf G hconn hclaw hcubic hnk4
          ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2) := by
  classical
  let seq : ℕ → V × V := fun k ↦ (diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀
  have hinv := diamondStubStep_iterate_invariant hconn hclaw hcubic hnk4 hadj₀ hnot₀
  have hstep_at : ∀ r, seq (r + 1) = diamondStubStep hconn hclaw hcubic hnk4 (seq r) :=
    fun r ↦ Function.iterate_succ_apply' _ _ _
  have hex : ∃ k ≤ diamondUnitCount G,
      IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 (seq k).2) := by
    by_contra hno; push Not at hno
    have hinj_seq : ∀ i < diamondUnitCount G + 1, ∀ j < diamondUnitCount G + 1,
        seq i = seq j → i = j := by
      suffices haux : ∀ i j : ℕ, i ≤ j → j ≤ diamondUnitCount G → seq i = seq j → i = j by
        intro i hi j hj heq; by_cases hij : i ≤ j
        · exact haux i j hij (by omega) heq
        · exact (haux j i (by omega) (by omega) heq.symm).symm
      intro i; induction i with
      | zero =>
        intro j hij hj heq; by_cases hj0 : 0 = j; · exact hj0
        exfalso
        let C : Finset V :=
          (Finset.range j).biUnion (fun m ↦ unitOf G hconn hclaw hcubic hnk4 (seq m).2)
        have hmemC : ∀ r < j, (seq r).2 ∈ C := fun r hr ↦
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr, mem_unitOf hconn hclaw hcubic hnk4 _⟩
        have hprev : ∀ r : ℕ, 0 < r → r ≤ j → (seq r).1 ∈ C := by
          intro r hr0 hrj
          obtain ⟨hd_p, hcur_p, _, hq_p⟩ :=
            (diamondStubStep_invariant hconn hclaw hcubic hnk4
              (hinv (r - 1)).1 (hinv (r - 1)).2).2.2.2 (hno (r - 1) (by omega))
          refine Finset.mem_biUnion.mpr ⟨r - 1, Finset.mem_range.mpr (by omega), ?_⟩
          have hr1 : seq r = diamondStubStep hconn hclaw hcubic hnk4 (seq (r - 1)) := by
            rw [← show r - 1 + 1 = r by omega]; exact hstep_at (r - 1)
          rw [congrArg Prod.fst (hr1.trans hq_p)]
          exact ((mem_diamondTips_iff G _ _).mp (otherDiamondTip_mem hcubic hd_p hcur_p)).1
        have hC_closed : ∀ x ∈ C, ∀ y : V, G.Adj x y → y ∈ C := by
          intro x hx y hadj_xy
          obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hx
          have hm_lt : m < j := Finset.mem_range.mp hm
          have hdm : IsDiamondUnit G (unitOf G hconn hclaw hcubic hnk4 (seq m).2) :=
            (unitOf_isUnit hconn hclaw hcubic hnk4 (seq m).2).resolve_left (hno m (by omega))
          by_cases hyU : y ∈ unitOf G hconn hclaw hcubic hnk4 (seq m).2
          · exact Finset.mem_biUnion.mpr ⟨m, hm, hyU⟩
          · obtain ⟨hx_tip, hy_ext⟩ := (adj_diamondUnit_boundary_iff hcubic hdm hxm hyU).mp hadj_xy
            obtain ⟨_, hcur_m, hp1_m, hq_m⟩ :=
              (diamondStubStep_invariant hconn hclaw hcubic hnk4
                (hinv m).1 (hinv m).2).2.2.2 (hno m (by omega))
            have hx_pair : x ∈ ({(seq m).2, otherDiamondTip G hcubic hdm hcur_m} : Finset V) :=
              diamondTips_eq_pair_of_mem hcubic hdm hcur_m ▸ hx_tip
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pair
            rcases hx_pair with rfl | hother
            · rw [hy_ext.trans hp1_m.symm]
              by_cases hm0 : m = 0
              · subst hm0; change (seq 0).1 ∈ C; rw [heq]; exact hprev j (by omega) le_rfl
              · exact hprev m (by omega) (by omega)
            · have hy_next : y = (seq (m + 1)).2 := by
                rw [hy_ext, congrArg Prod.snd ((hstep_at m).trans hq_m)]
                exact diamondTipExt_congr hcubic rfl hdm hdm hx_tip
                  (otherDiamondTip_mem hcubic hdm hcur_m) hother
              rw [hy_next]; by_cases hm1 : m + 1 < j
              · exact hmemC (m + 1) hm1
              · rw [show m + 1 = j by omega, ← heq]; exact hmemC 0 (by omega)
        have hall_C : ∀ w : V, w ∈ C := by
          intro w; obtain ⟨walk⟩ := hconn p₀.2 w
          exact walk.recOn (motive := fun x y _ ↦ x ∈ C → y ∈ C)
            (fun h ↦ h) (fun hadj _ ih h ↦ ih (hC_closed _ h _ hadj)) (hmemC 0 (by omega))
        obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp htri_pos
        have ht_unit : IsTriangleUnit G t := (mem_triangleUnits_iff G t).mp ht_mem
        obtain ⟨w, hw_t⟩ := Finset.card_pos.mp (by rw [ht_unit.card_eq]; omega)
        obtain ⟨m, hm, hw_dm⟩ := Finset.mem_biUnion.mp (hall_C w)
        have hdm : IsDiamondUnit G (unitOf G hconn hclaw hcubic hnk4 (seq m).2) :=
          (unitOf_isUnit hconn hclaw hcubic hnk4 (seq m).2).resolve_left
            (hno m (by have := Finset.mem_range.mp hm; omega))
        have hcard_eq := congrArg Finset.card
          ((unitOf_eq_of_mem hconn hclaw hcubic hnk4 hw_t (Or.inl ht_unit)).symm.trans
            (unitOf_eq_of_mem hconn hclaw hcubic hnk4 hw_dm (Or.inr hdm)))
        rw [ht_unit.card_eq, hdm.card_eq] at hcard_eq; omega
      | succ i' ih =>
        intro j hij hj heq
        have h2 : seq j = diamondStubStep hconn hclaw hcubic hnk4 (seq (j - 1)) := by
          rw [← show j - 1 + 1 = j by omega]; exact hstep_at (j - 1)
        have hip := diamondStubStep_inj_on_diamond hconn hclaw hcubic hnk4
          (hinv i').1 (hinv i').2 (hinv (j - 1)).1 (hinv (j - 1)).2
          (hno i' (by omega)) (hno (j - 1) (by omega)) (by rw [← hstep_at i', ← h2, heq])
        have := ih (j - 1) (by omega) (by omega) hip; omega
    have hunit_inj := diamondStubStep_unit_inj hconn hclaw hcubic hnk4 hadj₀ hnot₀
      (fun j hj ↦ hno j (by omega)) hinj_seq
    have hcard_le : diamondUnitCount G + 1 ≤ diamondUnitCount G := by
      rw [← Finset.card_range (diamondUnitCount G + 1), diamondUnitCount_def]
      refine Finset.card_le_card_of_injOn (fun i ↦ unitOf G hconn hclaw hcubic hnk4 (seq i).2)
        (fun i hi ↦ (mem_diamondUnits_iff G _).mpr
          ((unitOf_isUnit hconn hclaw hcubic hnk4 (seq i).2).resolve_left
            (hno i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))))
        (fun i hi j hj heq ↦ hunit_inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq)
    omega
  let k := Nat.find hex
  refine ⟨k, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj ↦ ?_⟩
  exact by_contra fun htri_j ↦
    Nat.find_min hex hj ⟨by have := (Nat.find_spec hex).1; omega, not_not.mp htri_j⟩

private lemma triVertExt_notMem_unitOf [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) :
    u.1 ∉ unitOf G hconn hclaw hcubic hnk4
      (triVertExt G hcubic ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2)
        (mem_triOf hconn hclaw hcubic hnk4 u)) := by
  let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
  let hu := mem_triOf hconn hclaw hcubic hnk4 u
  intro hm
  have heq := unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm
  have hu_unit : unitOf G hconn hclaw hcubic hnk4 u.1 = (triOf hconn hclaw hcubic hnk4 u).1 := rfl
  rw [hu_unit] at heq
  exact triVertExt_notMem hcubic ht hu
    ((Finset.ext_iff.mp heq _).mpr (mem_unitOf hconn hclaw hcubic hnk4 _))

lemma exists_triangle_step_from_triangle [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) :
    ∃ k ≤ diamondUnitCount G,
      let p₀ := (u.1, triVertExt G hcubic
        ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2)
        (mem_triOf hconn hclaw hcubic hnk4 u))
      IsTriangleUnit G
        (unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2) ∧
      ∀ j < k, ¬ IsTriangleUnit G
        (unitOf G hconn hclaw hcubic hnk4
          ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2) := by
  let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
  let hu := mem_triOf hconn hclaw hcubic hnk4 u
  exact exists_triangle_step_of_stub hconn hclaw hcubic hnk4
    (Finset.card_pos.mpr ⟨_, (triOf hconn hclaw hcubic hnk4 u).2⟩)
    (triVertExt_adj hcubic ht hu) (triVertExt_notMem_unitOf hconn hclaw hcubic hnk4 u)

/-- Number of diamond units along the maximal diamond chain starting from `u`. -/
noncomputable def chainSteps [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) : ℕ :=
  @Nat.find _ (Classical.decPred _)
    (exists_triangle_step_from_triangle hconn hclaw hcubic hnk4 u)

/-- The partner triangle vertex at the opposite end of the maximal diamond chain (or direct
edge / diamond bracelet) starting from `u : TriangleVert G`. -/
noncomputable def chainPartner [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) :
    TriangleVert G :=
  let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
  let hu := mem_triOf hconn hclaw hcubic hnk4 u
  let k := chainSteps hconn hclaw hcubic hnk4 u
  let res := ((diamondStubStep hconn hclaw hcubic hnk4)^[k] (u.1, triVertExt G hcubic ht hu)).2
  ⟨res, ⟨unitOf G hconn hclaw hcubic hnk4 res,
    (mem_triangleUnits_iff G _).mpr
      (@Nat.find_spec _ (Classical.decPred _)
        (exists_triangle_step_from_triangle hconn hclaw hcubic hnk4 u)).2.1,
    mem_unitOf hconn hclaw hcubic hnk4 res⟩⟩

/-- The ordered list of diamond units along the maximal diamond chain (or bracelet) starting
from `u : TriangleVert G`. -/
noncomputable def chainDiamonds [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) :
    List (Finset V) :=
  let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
  let hu := mem_triOf hconn hclaw hcubic hnk4 u
  let p₀ := (u.1, triVertExt G hcubic ht hu)
  List.ofFn fun j : Fin (chainSteps hconn hclaw hcubic hnk4 u) ↦
    unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[j.val] p₀).2

/-- Specification of `chainPartner` and `chainDiamonds` in terms of iterates of
`diamondStubStep`. -/
lemma chainPartner_spec [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) :
    ∃ k ≤ diamondUnitCount G,
      let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
      let hu := mem_triOf hconn hclaw hcubic hnk4 u
      let p₀ := (u.1, triVertExt G hcubic ht hu)
      IsTriangleUnit G
        (unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2) ∧
      (∀ j < k, ¬ IsTriangleUnit G
        (unitOf G hconn hclaw hcubic hnk4
          ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2)) ∧
      (chainPartner hconn hclaw hcubic hnk4 u).1 =
        ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2 ∧
      chainDiamonds hconn hclaw hcubic hnk4 u =
        List.ofFn fun j : Fin k ↦
          unitOf G hconn hclaw hcubic hnk4
            ((diamondStubStep hconn hclaw hcubic hnk4)^[j.val] p₀).2 := by
  have hspec := @Nat.find_spec _ (Classical.decPred _)
    (exists_triangle_step_from_triangle hconn hclaw hcubic hnk4 u)
  dsimp only [chainSteps]
  exact ⟨_, hspec.1, hspec.2.1, hspec.2.2, rfl, rfl⟩

private lemma diamondStubStep_reverse [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p : V × V}
    (hadj : G.Adj p.1 p.2) (hnot : p.1 ∉ unitOf G hconn hclaw hcubic hnk4 p.2)
    (hdiam : ¬ IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 p.2)) :
    let q := diamondStubStep hconn hclaw hcubic hnk4 p
    diamondStubStep hconn hclaw hcubic hnk4 (q.2, q.1) = (p.2, p.1) := by
  obtain ⟨hd, hcur, hp1, hq⟩ :=
    (diamondStubStep_invariant hconn hclaw hcubic hnk4 hadj hnot).2.2.2 hdiam
  set U := unitOf G hconn hclaw hcubic hnk4 p.2
  set tipOut := otherDiamondTip G hcubic hd hcur
  set htipOut := otherDiamondTip_mem hcubic hd hcur
  have hU_tip : unitOf G hconn hclaw hcubic hnk4 tipOut = U :=
    unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 ((mem_diamondTips_iff G _ _).mp htipOut).1
  have htipOut' : tipOut ∈ diamondTips G (unitOf G hconn hclaw hcubic hnk4 tipOut) := by
    rw [hU_tip]; exact htipOut
  rw [hq]; dsimp only [diamondStubStep]; split_ifs with htri_tip
  · exact absurd (hU_tip ▸ htri_tip) hdiam
  · have hb1 : otherDiamondTip G hcubic
        ((unitOf_isUnit hconn hclaw hcubic hnk4 tipOut).resolve_left htri_tip) htipOut' = p.2 :=
      (otherDiamondTip_congr hcubic hU_tip _ hd htipOut' htipOut rfl).trans
        (otherDiamondTip_involutive hcubic hd hcur)
    refine Prod.ext hb1 ?_; rw [hp1]
    exact diamondTipExt_congr hcubic hU_tip
      ((unitOf_isUnit hconn hclaw hcubic hnk4 tipOut).resolve_left htri_tip) hd
      (otherDiamondTip_mem hcubic _ htipOut') hcur hb1

private lemma diamondStubStep_iterate_reverse [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p₀ : V × V}
    (hadj₀ : G.Adj p₀.1 p₀.2) (hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2)
    {k : ℕ} (hno : ∀ j < k, ¬ IsTriangleUnit G
      (unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2)) :
    ∀ m ≤ k,
      let seq := fun j ↦ (diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀
      (diamondStubStep hconn hclaw hcubic hnk4)^[m] ((seq k).2, (seq k).1) =
        ((seq (k - m)).2, (seq (k - m)).1) := by
  have hinv := diamondStubStep_iterate_invariant hconn hclaw hcubic hnk4 hadj₀ hnot₀
  intro m; induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm; dsimp only; rw [Function.iterate_succ_apply', ih (by omega)]
    have hseq_km : (diamondStubStep hconn hclaw hcubic hnk4)^[k - m] p₀ =
        diamondStubStep hconn hclaw hcubic hnk4
          ((diamondStubStep hconn hclaw hcubic hnk4)^[k - (m + 1)] p₀) := by
      rw [← show k - (m + 1) + 1 = k - m by omega]; exact Function.iterate_succ_apply' _ _ _
    change diamondStubStep hconn hclaw hcubic hnk4
      (((diamondStubStep hconn hclaw hcubic hnk4)^[k - m] p₀).2,
        ((diamondStubStep hconn hclaw hcubic hnk4)^[k - m] p₀).1) = _
    rw [hseq_km]
    exact diamondStubStep_reverse hconn hclaw hcubic hnk4
      (hinv (k - (m + 1))).1 (hinv (k - (m + 1))).2 (hno (k - (m + 1)) (by omega))

private lemma triVertExt_pair_of_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p₀ : V × V}
    (hadj₀ : G.Adj p₀.1 p₀.2) (hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2)
    (k : ℕ) (v : TriangleVert G)
    (hv_eq : ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2 = v.1) :
    (v.1, triVertExt G hcubic ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 v).2)
      (mem_triOf hconn hclaw hcubic hnk4 v)) =
      (((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2,
        ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).1) := by
  have hinv := diamondStubStep_iterate_invariant hconn hclaw hcubic hnk4 hadj₀ hnot₀ k
  have htv := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 v).2
  have hv_mem := mem_triOf hconn hclaw hcubic hnk4 v
  refine Prod.ext hv_eq.symm (triVertExt_unique hcubic htv hv_mem ?_ ?_).symm
  · have hv_unit : (triOf hconn hclaw hcubic hnk4 v).1 =
        unitOf G hconn hclaw hcubic hnk4
          ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2 := by rw [hv_eq]; rfl
    rw [hv_unit]; exact hinv.2
  · rw [← hv_eq]; exact hinv.1.symm

private lemma seq_back_unit_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) {p₀ : V × V}
    (hadj₀ : G.Adj p₀.1 p₀.2) (hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2)
    {k r : ℕ} (hno : ∀ j < k, ¬ IsTriangleUnit G
      (unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀).2))
    (hr : r < k) :
    unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[k - r] p₀).1 =
      unitOf G hconn hclaw hcubic hnk4
        ((diamondStubStep hconn hclaw hcubic hnk4)^[k - r - 1] p₀).2 := by
  have hinv := diamondStubStep_iterate_invariant hconn hclaw hcubic hnk4 hadj₀ hnot₀
  have hseq : (diamondStubStep hconn hclaw hcubic hnk4)^[k - r] p₀ =
      diamondStubStep hconn hclaw hcubic hnk4
        ((diamondStubStep hconn hclaw hcubic hnk4)^[k - r - 1] p₀) := by
    rw [← show k - r - 1 + 1 = k - r by omega]; exact Function.iterate_succ_apply' _ _ _
  rw [hseq]; exact diamondStubStep_fst_unit_eq hconn hclaw hcubic hnk4
    (hinv (k - r - 1)).1 (hinv (k - r - 1)).2 (hno (k - r - 1) (by omega))

private lemma triVertExtPair_spec [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) :
    let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
    let hu := mem_triOf hconn hclaw hcubic hnk4 u
    let p₀ := (u.1, triVertExt G hcubic ht hu)
    G.Adj p₀.1 p₀.2 ∧ p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2 :=
  ⟨triVertExt_adj hcubic ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2)
      (mem_triOf hconn hclaw hcubic hnk4 u),
    triVertExt_notMem_unitOf hconn hclaw hcubic hnk4 u⟩

/-- `chainPartner` is an involution on triangle vertices. -/
theorem chainPartner_involutive [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) :
    chainPartner hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u) = u := by
  classical
  let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
  let p₀ := (u.1, triVertExt G hcubic ht (mem_triOf hconn hclaw hcubic hnk4 u))
  obtain ⟨hadj₀, hnot₀⟩ := triVertExtPair_spec hconn hclaw hcubic hnk4 u
  obtain ⟨k, _, _, hno_k, hv_eq, _⟩ := chainPartner_spec hconn hclaw hcubic hnk4 u
  set v := chainPartner hconn hclaw hcubic hnk4 u
  have hback := diamondStubStep_iterate_reverse hconn hclaw hcubic hnk4 hadj₀ hnot₀ hno_k
  have hpv := triVertExt_pair_of_step hconn hclaw hcubic hnk4 hadj₀ hnot₀ k v hv_eq.symm
  obtain ⟨m, _, htri_m, hno_m, hu'_eq, _⟩ := chainPartner_spec hconn hclaw hcubic hnk4 v
  have hkm : m = k := by
    refine le_antisymm ?_ ?_
    · by_contra hgt; exact hno_m k (Nat.not_le.mp hgt)
        (by rw [hpv, hback k le_rfl, Nat.sub_self]; exact ht)
    · by_contra hgt; have hlt : m < k := Nat.not_le.mp hgt
      rw [hpv, hback m hlt.le] at htri_m
      change IsTriangleUnit G
        (unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[k - m] p₀).1)
        at htri_m
      rw [seq_back_unit_eq hconn hclaw hcubic hnk4 hadj₀ hnot₀ hno_k hlt] at htri_m
      exact hno_k (k - m - 1) (by omega) htri_m
  refine Subtype.ext ?_; rw [hu'_eq, hkm, hpv, hback k le_rfl, Nat.sub_self]; rfl

/-- Every triangle vertex has a distinct `chainPartner`. -/
theorem chainPartner_ne [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G) :
    chainPartner hconn hclaw hcubic hnk4 u ≠ u := by
  intro heq
  obtain ⟨hadj₀, hnot₀⟩ := triVertExtPair_spec hconn hclaw hcubic hnk4 u
  obtain ⟨k, _, _, hno_k, hv_eq, _⟩ := chainPartner_spec hconn hclaw hcubic hnk4 u
  have hpv := triVertExt_pair_of_step hconn hclaw hcubic hnk4 hadj₀ hnot₀ k u
    (hv_eq.symm.trans (congrArg Subtype.val heq))
  exact diamondStubStep_no_reversal hconn hclaw hcubic hnk4 hadj₀ hnot₀ hno_k
    k 0 k le_rfl (Nat.zero_le k) le_rfl hpv

/-- Every element in `chainDiamonds` is a diamond unit. -/
lemma mem_chainDiamonds_isDiamondUnit [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G)
    {d : Finset V} (hd : d ∈ chainDiamonds hconn hclaw hcubic hnk4 u) :
    IsDiamondUnit G d := by
  obtain ⟨k, _, _, hno_k, _, hlist⟩ := chainPartner_spec hconn hclaw hcubic hnk4 u
  rw [hlist, List.mem_ofFn] at hd
  obtain ⟨j, rfl⟩ := hd
  exact (unitOf_isUnit hconn hclaw hcubic hnk4 _).resolve_left (hno_k j.val j.isLt)

/-- `L` is a maximal diamond chain in `G` with triangle endpoints `t₁` and `t₂`. -/
def IsMaximalDiamondChain [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t₁ t₂ : Finset V) (L : List (Finset V)) : Prop :=
  ∃ (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) (u : TriangleVert G),
    (triOf hconn hclaw hcubic hnk4 u).1 = t₁ ∧
    (triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u)).1 = t₂ ∧
    chainDiamonds hconn hclaw hcubic hnk4 u = L

/-- `L` is a diamond bracelet attached to triangle unit `t` in `G`. -/
def IsDiamondBraceletChain [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : Finset V) (L : List (Finset V)) : Prop :=
  L ≠ [] ∧ IsMaximalDiamondChain G t t L

/-- Every diamond unit in a connected claw-free cubic graph (`G ≇ K₄`) with at least one triangle
unit lies on a maximal diamond chain (or diamond bracelet) between triangle units. -/
theorem exists_bracelet_or_maximalChain_of_mem_diamondUnits [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (htri_pos : 0 < triangleUnitCount G)
    {d : Finset V} (hd : d ∈ diamondUnits G) :
    ∃ t₁ t₂ : Finset V, ∃ L : List (Finset V),
      IsMaximalDiamondChain G t₁ t₂ L ∧ d ∈ L := by
  classical
  have hdu : IsDiamondUnit G d := (mem_diamondUnits_iff G d).mp hd
  obtain ⟨a, _, _, _, _, _, _, _, _, _, _, htips, _⟩ := diamondUnit_tips_and_hubs hcubic hdu
  have ha_tip : a ∈ diamondTips G d := by rw [htips]; simp
  let p₀ := (a, diamondTipExt G hcubic hdu ha_tip)
  have ha_unit : unitOf G hconn hclaw hcubic hnk4 a = d :=
    unitOf_eq_of_mem hconn hclaw hcubic hnk4 ((mem_diamondTips_iff G d a).mp ha_tip).1 (Or.inr hdu)
  have hadj₀ : G.Adj p₀.1 p₀.2 := diamondTipExt_adj hcubic hdu ha_tip
  have hnot₀ : p₀.1 ∉ unitOf G hconn hclaw hcubic hnk4 p₀.2 := by
    intro hm
    have heq := unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hm
    rw [ha_unit] at heq
    exact diamondTipExt_notMem hcubic hdu ha_tip
      ((Finset.ext_iff.mp heq _).mpr (mem_unitOf hconn hclaw hcubic hnk4 _))
  obtain ⟨k, _, htri_k, hno_k⟩ :=
    exists_triangle_step_of_stub hconn hclaw hcubic hnk4 htri_pos hadj₀ hnot₀
  have hback := diamondStubStep_iterate_reverse hconn hclaw hcubic hnk4 hadj₀ hnot₀ hno_k
  let v : TriangleVert G := ⟨((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2,
    ⟨unitOf G hconn hclaw hcubic hnk4 ((diamondStubStep hconn hclaw hcubic hnk4)^[k] p₀).2,
      (mem_triangleUnits_iff G _).mpr htri_k, mem_unitOf hconn hclaw hcubic hnk4 _⟩⟩
  have hpv := triVertExt_pair_of_step hconn hclaw hcubic hnk4 hadj₀ hnot₀ k v rfl
  obtain ⟨m, _, htri_m, _, _, hlist_v⟩ := chainPartner_spec hconn hclaw hcubic hnk4 v
  have hk_lt_m : k < m := by
    by_contra hle; have hmk : m ≤ k := Nat.not_lt.mp hle
    rw [hpv, hback m hmk] at htri_m
    by_cases hmk_eq : m = k
    · subst hmk_eq; simp only [Nat.sub_self, p₀, Function.iterate_zero, id_eq] at htri_m
      have h3 := htri_m.card_eq; have h4 := hdu.card_eq; rw [ha_unit] at h3; omega
    · change IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4
        ((diamondStubStep hconn hclaw hcubic hnk4)^[k - m] p₀).1) at htri_m
      rw [seq_back_unit_eq hconn hclaw hcubic hnk4 hadj₀ hnot₀ hno_k (by omega)] at htri_m
      exact hno_k (k - m - 1) (by omega) htri_m
  refine ⟨(triOf hconn hclaw hcubic hnk4 v).1,
    (triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 v)).1,
    chainDiamonds hconn hclaw hcubic hnk4 v, ⟨hconn, hclaw, hcubic, hnk4, v, rfl, rfl, rfl⟩, ?_⟩
  rw [hlist_v, List.mem_ofFn]
  refine ⟨⟨k, hk_lt_m⟩, ?_⟩
  simp only [hpv, hback k le_rfl, Nat.sub_self, p₀, Function.iterate_zero, id_eq, ha_unit]

/-- The reduced diamond-free cubic simple graph $G'$ on triangle vertices `TriangleVert G`,
obtained by keeping every triangle unit and replacing each maximal diamond chain (or bracelet)
with an edge between its two triangle endpoint vertices. -/
noncomputable def reducedGraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    SimpleGraph (TriangleVert G) where
  Adj u v :=
    u ≠ v ∧ (triOf hconn hclaw hcubic hnk4 u = triOf hconn hclaw hcubic hnk4 v ∨
      chainPartner hconn hclaw hcubic hnk4 u = v)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm fun hp ↦ by rw [← hp, chainPartner_involutive]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The contraction multigraph $M_{G'}$ obtained from $G'$ by contracting each triangle unit
`t ∈ triangleUnits G` into a single vertex, with one edge
`s(u, chainPartner u) : Sym2 (TriangleVert G)` per maximal diamond chain or cross-edge. -/
noncomputable def contractionMultigraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    Graph (triangleUnits G) (Sym2 (TriangleVert G)) where
  vertexSet := Set.univ
  IsLink e t₁ t₂ :=
    ∃ u : TriangleVert G, e = s(u, chainPartner hconn hclaw hcubic hnk4 u) ∧
      ((triOf hconn hclaw hcubic hnk4 u = t₁ ∧
          triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u) = t₂) ∨
       (triOf hconn hclaw hcubic hnk4 u = t₂ ∧
          triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u) = t₁))
  isLink_symm _ _ := ⟨fun _ _ h ↦ by obtain ⟨u, he, hlr⟩ := h; exact ⟨u, he, hlr.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    obtain ⟨u₁, rfl, h1⟩ := h₁; obtain ⟨u₂, heq, h2⟩ := h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> rcases h2 with ⟨h2a, _⟩ | ⟨_, h2b⟩ <;> simp_all
    · rw [chainPartner_involutive] at h1
      rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> rcases h2 with ⟨h2a, _⟩ | ⟨_, h2b⟩ <;> simp_all

/-- `contractionMultigraph` has `triangleUnitCount G` vertices. -/
lemma card_vertexSet_contractionMultigraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G)) :
    (contractionMultigraph hconn hclaw hcubic hnk4).vertexSet.ncard = triangleUnitCount G := by
  rw [contractionMultigraph, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe,
    triangleUnitCount_def]

private lemma diamondBracelet_degree_eq_three {m : ℕ} (hm : 1 ≤ m)
    {x : Fin 3 ⊕ (Fin m × Fin 4)} (hx : x ≠ .inl 2) :
    (diamondBracelet m).degree x = 3 := by
  suffices ∃ a b c : Fin 3 ⊕ (Fin m × Fin 4), a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ y, (diamondBracelet m).Adj x y ↔ y = a ∨ y = b ∨ y = c by
    obtain ⟨a, b, c, hab, hac, hbc, hadj⟩ := this
    have hnb : (diamondBracelet m).neighborFinset x = {a, b, c} := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact hadj y
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb,
      Finset.card_insert_of_notMem (by simp [hab, hac]),
      Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
  have hcheck : ∀ a b c : Fin 3 ⊕ (Fin m × Fin 4), a ≠ b → a ≠ c → b ≠ c →
      (∀ y, (diamondBracelet m).Adj x y ↔ y = a ∨ y = b ∨ y = c) →
      ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        ∀ y, (diamondBracelet m).Adj x y ↔ y = a ∨ y = b ∨ y = c :=
    fun a b c hab hac hbc h ↦ ⟨a, b, c, hab, hac, hbc, h⟩
  rcases x with i | ⟨j, r⟩
  · fin_cases i
    · refine hcheck (.inl 1) (.inl 2) (.inr (⟨m - 1, by omega⟩, 0))
        (by simp) (by simp) (by simp) ?_
      rintro (y | ⟨jy, ry⟩) <;> [fin_cases y; fin_cases ry] <;> simp [Fin.ext_iff]; omega
    · refine hcheck (.inl 0) (.inl 2) (.inr (⟨0, by omega⟩, 1))
        (by simp) (by simp) (by simp) ?_
      rintro (y | ⟨jy, ry⟩) <;> [fin_cases y; fin_cases ry] <;> simp [Fin.ext_iff]
    · exact absurd rfl hx
  · fin_cases r
    · by_cases hj : j.val + 1 = m
      · refine hcheck (.inr (j, 2)) (.inr (j, 3)) (.inl 0) (by simp) (by simp) (by simp) ?_
        rintro (y | ⟨jy, ry⟩) <;> [fin_cases y; fin_cases ry] <;> simp [Fin.ext_iff] <;> omega
      · refine hcheck (.inr (j, 2)) (.inr (j, 3)) (.inr (⟨j.val + 1, by omega⟩, 1))
          (by simp) (by simp) (by simp) ?_
        rintro (y | ⟨jy, ry⟩) <;> [fin_cases y; fin_cases ry] <;> simp [Fin.ext_iff] <;> omega
    · by_cases hj : j.val = 0
      · refine hcheck (.inr (j, 2)) (.inr (j, 3)) (.inl 1) (by simp) (by simp) (by simp) ?_
        rintro (y | ⟨jy, ry⟩) <;> [fin_cases y; fin_cases ry] <;> simp [Fin.ext_iff] <;> omega
      · refine hcheck (.inr (j, 2)) (.inr (j, 3)) (.inr (⟨j.val - 1, by omega⟩, 0))
          (by simp) (by simp) (by simp) ?_
        rintro (y | ⟨jy, ry⟩) <;> [fin_cases y; fin_cases ry] <;> simp [Fin.ext_iff] <;> omega
    · refine hcheck (.inr (j, 0)) (.inr (j, 1)) (.inr (j, 3)) (by simp) (by simp) (by simp) ?_
      rintro (y | ⟨jy, ry⟩) <;> [fin_cases y; fin_cases ry] <;> simp [Fin.ext_iff] <;> omega
    · refine hcheck (.inr (j, 0)) (.inr (j, 1)) (.inr (j, 2)) (by simp) (by simp) (by simp) ?_
      rintro (y | ⟨jy, ry⟩) <;> [fin_cases y; fin_cases ry] <;> simp [Fin.ext_iff] <;> omega

private lemma diamondUnit_ordered_hubs [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcubic : G.IsRegularOfDegree 3) {d : Finset V} (hd : IsDiamondUnit G d)
    {x : V} (hx : x ∈ diamondTips G d) :
    ∃ c h : V,
      let y := otherDiamondTip G hcubic hd hx
      x ≠ y ∧ x ≠ c ∧ x ≠ h ∧ y ≠ c ∧ y ≠ h ∧ c ≠ h ∧
      d = {x, y, c, h} ∧
      G.Adj c h ∧ G.Adj c x ∧ G.Adj c y ∧ G.Adj h x ∧ G.Adj h y := by
  classical
  obtain ⟨a, b, c, h, hab, hac, hah, hbc, hbh, hch, hdeq, htips, _, _, hadj_ch,
    hadj_ca, hadj_cb, hadj_ha, hadj_hb, _, _⟩ := diamondUnit_tips_and_hubs hcubic hd
  have hx_mem : x ∈ ({a, b} : Finset V) := htips ▸ hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
  rcases hx_mem with rfl | rfl
  · have hm : otherDiamondTip G hcubic hd hx ∈ ({x, b} : Finset V) :=
      htips ▸ otherDiamondTip_mem hcubic hd hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [hm.resolve_left (otherDiamondTip_ne hcubic hd hx)]
    exact ⟨c, h, hab, hac, hah, hbc, hbh, hch, hdeq, hadj_ch, hadj_ca, hadj_cb, hadj_ha, hadj_hb⟩
  · have hm : otherDiamondTip G hcubic hd hx ∈ ({a, x} : Finset V) :=
      htips ▸ otherDiamondTip_mem hcubic hd hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rw [hm.resolve_right (otherDiamondTip_ne hcubic hd hx)]
    refine ⟨c, h, hab.symm, hbc, hbh, hac, hah, hch, ?_,
      hadj_ch, hadj_cb, hadj_ca, hadj_hb, hadj_ha⟩
    rw [hdeq]; ext; simp; tauto

/-- Any diamond bracelet chain in a connected claw-free cubic graph `G ≇ K₄` yields an induced
embedding `diamondBracelet m ↪g G` (`HasDiamondBracelet G`). -/
lemma IsDiamondBraceletChain.hasDiamondBracelet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t : Finset V} {L : List (Finset V)}
    (hbr : IsDiamondBraceletChain G t L) :
    HasDiamondBracelet G := by
  classical
  obtain ⟨hL_ne, hconn, hclaw, hcubic, hnk4, u, htu, htv, hlist⟩ := hbr
  set v := chainPartner hconn hclaw hcubic hnk4 u
  have huv_ne : v ≠ u := chainPartner_ne hconn hclaw hcubic hnk4 u
  obtain ⟨k, _, htri_k, hno_k, hv_eq, hlist_k⟩ := chainPartner_spec hconn hclaw hcubic hnk4 u
  have hk_pos : 1 ≤ k := by
    cases k with
    | zero => rw [← hlist, hlist_k, List.ofFn_zero] at hL_ne; exact absurd rfl hL_ne
    | succ _ => omega
  let ht := (mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 u).2
  let hu := mem_triOf hconn hclaw hcubic hnk4 u
  let p₀ := (u.1, triVertExt G hcubic ht hu)
  obtain ⟨hadj₀, hnot₀⟩ := triVertExtPair_spec hconn hclaw hcubic hnk4 u
  set seq := fun j ↦ (diamondStubStep hconn hclaw hcubic hnk4)^[j] p₀
  have hinv := diamondStubStep_iterate_invariant hconn hclaw hcubic hnk4 hadj₀ hnot₀
  have hd_step : ∀ j < k, ∃ (hd : IsDiamondUnit G (unitOf G hconn hclaw hcubic hnk4 (seq j).2))
      (hcur : (seq j).2 ∈ diamondTips G (unitOf G hconn hclaw hcubic hnk4 (seq j).2)),
      seq (j + 1) = (otherDiamondTip G hcubic hd hcur,
        diamondTipExt G hcubic hd (otherDiamondTip_mem hcubic hd hcur)) := by
    intro j hj
    obtain ⟨hd, hcur, _, hq⟩ :=
      (diamondStubStep_invariant hconn hclaw hcubic hnk4 (hinv j).1 (hinv j).2).2.2.2
        (hno_k j hj)
    exact ⟨hd, hcur, (Function.iterate_succ_apply' _ _ _).trans hq⟩
  have hinj_seq : ∀ i < k, ∀ j < k, seq i = seq j → i = j := by
    suffices haux : ∀ i j, i ≤ j → j < k → seq i = seq j → i = j by
      intro i hi j hj heq; by_cases hij : i ≤ j
      · exact haux i j hij hj heq
      · exact (haux j i (by omega) hi heq.symm).symm
    intro i j hij hj heq; by_contra hne
    have hshift : seq (i + (k - j)) = seq k := by
      dsimp only [seq]
      rw [Nat.add_comm i (k - j), Function.iterate_add_apply,
        show (diamondStubStep hconn hclaw hcubic hnk4)^[i] p₀ = seq i from rfl, heq]
      dsimp only [seq]; rw [← Function.iterate_add_apply]; congr 1; omega
    exact hno_k (i + (k - j)) (by omega)
      (by change IsTriangleUnit G (unitOf G hconn hclaw hcubic hnk4 (seq _).2)
          rw [hshift]; exact htri_k)
  have hunit_inj := diamondStubStep_unit_inj hconn hclaw hcubic hnk4 hadj₀ hnot₀ hno_k hinj_seq
  have hv_mem_t : v.1 ∈ (triOf hconn hclaw hcubic hnk4 u).1 := by
    have : triOf hconn hclaw hcubic hnk4 v = triOf hconn hclaw hcubic hnk4 u :=
      Subtype.ext (htv.trans htu.symm)
    rw [← this]; exact mem_triOf hconn hclaw hcubic hnk4 v
  have hpair_sub : ({v.1, u.1} : Finset V) ⊆ (triOf hconn hclaw hcubic hnk4 u).1 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv_mem_t
    · exact hu
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hpair_sub, ht.card_eq,
      Finset.card_pair (Subtype.coe_ne_coe.mpr huv_ne)])
  have hc₀_mem : c₀ ∈ (triOf hconn hclaw hcubic hnk4 u).1 \ {v.1, u.1} := by rw [hc₀]; simp
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc₀_mem
  let hubs : Fin k → V × V := fun j ↦
    let h := diamondUnit_ordered_hubs hcubic (hd_step j.1 j.2).choose
      (hd_step j.1 j.2).choose_spec.choose
    (h.choose, h.choose_spec.choose)
  have hhubs : ∀ j : Fin k,
      let y := otherDiamondTip G hcubic (hd_step j.1 j.2).choose
        (hd_step j.1 j.2).choose_spec.choose
      (seq j.1).2 ≠ y ∧ (seq j.1).2 ≠ (hubs j).1 ∧ (seq j.1).2 ≠ (hubs j).2 ∧
      y ≠ (hubs j).1 ∧ y ≠ (hubs j).2 ∧ (hubs j).1 ≠ (hubs j).2 ∧
      unitOf G hconn hclaw hcubic hnk4 (seq j.1).2 = {(seq j.1).2, y, (hubs j).1, (hubs j).2} ∧
      G.Adj (hubs j).1 (hubs j).2 ∧ G.Adj (hubs j).1 (seq j.1).2 ∧ G.Adj (hubs j).1 y ∧
      G.Adj (hubs j).2 (seq j.1).2 ∧ G.Adj (hubs j).2 y := fun j ↦
    (diamondUnit_ordered_hubs hcubic (hd_step j.1 j.2).choose
      (hd_step j.1 j.2).choose_spec.choose).choose_spec.choose_spec
  let f : Fin 3 ⊕ (Fin k × Fin 4) → V
    | .inl 0 => v.1 | .inl 1 => u.1 | .inl 2 => c₀
    | .inr (j, 0) => otherDiamondTip G hcubic (hd_step j.1 j.2).choose
        (hd_step j.1 j.2).choose_spec.choose
    | .inr (j, 1) => (seq j.1).2 | .inr (j, 2) => (hubs j).1 | .inr (j, 3) => (hubs j).2
  have hf_unit : ∀ x : Fin 3 ⊕ (Fin k × Fin 4), unitOf G hconn hclaw hcubic hnk4 (f x) =
      match x with
      | .inl _ => (triOf hconn hclaw hcubic hnk4 u).1
      | .inr (j, _) => unitOf G hconn hclaw hcubic hnk4 (seq j.1).2 := by
    rintro (i | ⟨j, r⟩)
    · fin_cases i
      · exact unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hv_mem_t
      · rfl
      · exact unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 hc₀_mem.1
    · obtain ⟨_, _, _, _, _, _, hdeq, _⟩ := hhubs j
      fin_cases r <;>
        exact unitOf_eq_of_mem_of_mem hconn hclaw hcubic hnk4 (by rw [hdeq]; simp [f])
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hu_eq := congrArg (unitOf G hconn hclaw hcubic hnk4) hxy
    rw [hf_unit x, hf_unit y] at hu_eq
    rcases x with i | ⟨jx, rx⟩ <;> rcases y with j | ⟨jy, ry⟩
    · fin_cases i <;> fin_cases j <;> simp only [f] at hxy ⊢ <;>
        first | exact absurd hxy (Subtype.coe_ne_coe.mpr huv_ne) |
          exact absurd hxy (Subtype.coe_ne_coe.mpr huv_ne).symm |
          exact absurd hxy hc₀_mem.2.1 | exact absurd hxy (Ne.symm hc₀_mem.2.1) |
          exact absurd hxy hc₀_mem.2.2 | exact absurd hxy (Ne.symm hc₀_mem.2.2)
    · exfalso; dsimp only at hu_eq; have h3 := ht.card_eq
      have h4 := (hd_step jy.1 jy.2).choose.card_eq; rw [← hu_eq] at h4; omega
    · exfalso; dsimp only at hu_eq; have h3 := ht.card_eq
      have h4 := (hd_step jx.1 jx.2).choose.card_eq; rw [hu_eq] at h4; omega
    · have hj_eq : jx = jy := Fin.ext (hunit_inj jx.1 jx.2 jy.1 jy.2 hu_eq)
      subst hj_eq; obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hhubs jx
      fin_cases rx <;> fin_cases ry <;> simp only [f] at hxy ⊢ <;>
        first | exact absurd hxy h1 | exact absurd hxy h1.symm | exact absurd hxy h2 |
          exact absurd hxy h2.symm | exact absurd hxy h3 | exact absurd hxy h3.symm |
          exact absurd hxy h4 | exact absurd hxy h4.symm | exact absurd hxy h5 |
          exact absurd hxy h5.symm | exact absurd hxy h6 | exact absurd hxy h6.symm
  have hcl_t := ht.1.isClique
  have hlast_adj : G.Adj (otherDiamondTip G hcubic (hd_step (k - 1) (by omega)).choose
      (hd_step (k - 1) (by omega)).choose_spec.choose) v.1 := by
    have hq := (hd_step (k - 1) (by omega)).choose_spec.choose_spec
    have hseqk : (seq (k - 1 + 1)).2 = v.1 := by
      rw [show k - 1 + 1 = k by omega]; exact hv_eq.symm
    rw [hq] at hseqk
    exact hseqk ▸ diamondTipExt_adj hcubic (hd_step (k - 1) (by omega)).choose
      (otherDiamondTip_mem hcubic _ _)
  have hf_inl_inr : ∀ (i : Fin 3) (jb : Fin k) (rb : Fin 4),
      (diamondBracelet k).Adj (.inl i) (.inr (jb, rb)) →
        G.Adj (f (.inl i)) (f (.inr (jb, rb))) := by
    intro i jb rb hab; simp only [diamondBracelet_adj_inl_inr] at hab
    rcases hab with ⟨rfl, hjb, hrb⟩ | ⟨rfl, hjb, hrb⟩
    · have hjb0 : jb = ⟨0, hk_pos⟩ := Fin.ext hjb
      subst hjb0; fin_cases rb <;> simp at hrb; exact hadj₀
    · have hjb0 : jb = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := jb.2; omega)
      rw [hjb0]; fin_cases rb <;> simp at hrb; exact hlast_adj.symm
  have hf_step_inr : ∀ (ja jb : Fin k) (ra rb : Fin 4),
      jb.val = ja.val + 1 → ra = 0 → rb = 1 →
        G.Adj (f (.inr (ja, ra))) (f (.inr (jb, rb))) := by
    intro ja jb ra rb hjb hra hrb; subst hra hrb
    rw [← (Fin.ext hjb.symm : (⟨ja.1 + 1, by omega⟩ : Fin k) = jb)]; dsimp only [f]
    have hsnd : (seq (ja.1 + 1)).2 = diamondTipExt G hcubic (hd_step ja.1 ja.2).choose
        (otherDiamondTip_mem hcubic _ (hd_step ja.1 ja.2).choose_spec.choose) :=
      congrArg Prod.snd (hd_step ja.1 ja.2).choose_spec.choose_spec
    rw [hsnd]; exact diamondTipExt_adj hcubic _ _
  have hf_adj : ∀ a b, (diamondBracelet k).Adj a b → G.Adj (f a) (f b) := by
    rintro (i | ⟨ja, ra⟩) (j | ⟨jb, rb⟩) hab
    · fin_cases i <;> fin_cases j <;> simp only [f] at hab ⊢ <;>
        first | exact absurd rfl hab |
          exact hcl_t hv_mem_t hu (Subtype.coe_ne_coe.mpr huv_ne) |
          exact hcl_t hv_mem_t hc₀_mem.1 (Ne.symm hc₀_mem.2.1) |
          exact hcl_t hu hv_mem_t (Subtype.coe_ne_coe.mpr huv_ne).symm |
          exact hcl_t hu hc₀_mem.1 (Ne.symm hc₀_mem.2.2) |
          exact hcl_t hc₀_mem.1 hv_mem_t hc₀_mem.2.1 |
          exact hcl_t hc₀_mem.1 hu hc₀_mem.2.2
    · exact hf_inl_inr i jb rb hab
    · exact (hf_inl_inr j ja ra hab.symm).symm
    · simp only [diamondBracelet_adj_inr_inr] at hab
      rcases hab with ⟨rfl, _, hnot_tips⟩ | ⟨hjb, hra, hrb⟩ | ⟨hja, hrb, hra⟩
      · obtain ⟨_, _, _, _, _, _, _, hch, hca, hct, hha, hht⟩ := hhubs ja
        fin_cases ra <;> fin_cases rb <;> simp only [f] at hnot_tips ⊢ <;>
          first | contradiction | exact hch | exact hch.symm | exact hca | exact hca.symm |
            exact hct | exact hct.symm | exact hha | exact hha.symm | exact hht | exact hht.symm
      · exact hf_step_inr ja jb ra rb hjb hra hrb
      · exact (hf_step_inr jb ja rb ra hja hrb hra).symm
  refine ⟨k, hk_pos, ⟨⟨⟨f, hf_inj⟩, fun {a b} ↦ ⟨fun hab ↦ ?_, hf_adj a b⟩⟩⟩⟩
  have hnbr_imp : ∀ x y, x ≠ .inl 2 → G.Adj (f x) (f y) → (diamondBracelet k).Adj x y := by
    intro x y hx2 hxy
    have hsub : ((diamondBracelet k).neighborFinset x).image f ⊆ G.neighborFinset (f x) := by
      intro w hw; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact (G.mem_neighborFinset _ _).mpr
        (hf_adj x z (((diamondBracelet k).mem_neighborFinset x z).mp hz))
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hf_inj,
        (diamondBracelet k).card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,
        diamondBracelet_degree_eq_three hk_pos hx2, hcubic (f x)])
    obtain ⟨z, hz, hzb⟩ := Finset.mem_image.mp (heq ▸ (G.mem_neighborFinset _ _).mpr hxy)
    exact hf_inj hzb ▸ ((diamondBracelet k).mem_neighborFinset x z).mp hz
  by_cases ha2 : a = .inl 2
  · by_cases hb2 : b = .inl 2
    · subst ha2 hb2; exact absurd hab (G.loopless.irrefl _)
    · exact (hnbr_imp b a hb2 hab.symm).symm
  · exact hnbr_imp a b ha2 hab

/-- If `G` contains no diamond bracelet, the contraction multigraph $M_{G'}$ is `3`-regular. -/
theorem contractionMultigraph_isRegularOfDegree_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hconn : G.Connected) (hclaw : G.IsClawFree) (hcubic : G.IsRegularOfDegree 3)
    (hnk4 : IsEmpty ((⊤ : SimpleGraph (Fin 4)) ≃g G))
    (hno_br : ¬ HasDiamondBracelet G) :
    (contractionMultigraph hconn hclaw hcubic hnk4).IsRegularOfDegree 3 := by
  classical
  rw [Graph.isRegularOfDegree_def]; intro t _
  let M := contractionMultigraph hconn hclaw hcubic hnk4
  let g : t.1 → Sym2 (TriangleVert G) := fun x ↦
    let u : TriangleVert G := ⟨x.1, t.1, t.2, x.2⟩
    s(u, chainPartner hconn hclaw hcubic hnk4 u)
  have hinc_eq : M.incidenceSet t = Set.range g := by
    ext e
    dsimp only [Graph.mem_incidenceSet, Graph.Inc, M, contractionMultigraph, Set.mem_range, g]
    constructor
    · rintro ⟨s, u, rfl, ⟨hu, _⟩ | ⟨_, hp⟩⟩
      · exact ⟨⟨u.1, hu ▸ mem_triOf hconn hclaw hcubic hnk4 u⟩, rfl⟩
      · let w := chainPartner hconn hclaw hcubic hnk4 u
        refine ⟨⟨w.1, (triOf_eq_iff hconn hclaw hcubic hnk4 w t).mp hp⟩, ?_⟩
        have hcp : (⟨w.1, t.1, t.2, (triOf_eq_iff hconn hclaw hcubic hnk4 w t).mp hp⟩ :
            TriangleVert G) = w := Subtype.ext rfl
        dsimp only; rw [hcp, chainPartner_involutive, Sym2.eq_swap]
    · rintro ⟨x, rfl⟩
      let u : TriangleVert G := ⟨x.1, t.1, t.2, x.2⟩
      exact ⟨triOf hconn hclaw hcubic hnk4 (chainPartner hconn hclaw hcubic hnk4 u),
        u, rfl, Or.inl ⟨(triOf_eq_iff hconn hclaw hcubic hnk4 u t).mpr x.2, rfl⟩⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    let u : TriangleVert G := ⟨x.1, t.1, t.2, x.2⟩
    let w : TriangleVert G := ⟨y.1, t.1, t.2, y.2⟩
    rcases Sym2.eq_iff.mp hxy with ⟨huw, _⟩ | ⟨huw, _⟩
    · exact Subtype.ext (congrArg (Subtype.val : TriangleVert G → V) huw)
    · exfalso
      have htu : triOf hconn hclaw hcubic hnk4 u = t :=
        (triOf_eq_iff hconn hclaw hcubic hnk4 u t).mpr x.2
      have htw : triOf hconn hclaw hcubic hnk4 w = t :=
        (triOf_eq_iff hconn hclaw hcubic hnk4 w t).mpr y.2
      have hbr : IsDiamondBraceletChain G t.1 (chainDiamonds hconn hclaw hcubic hnk4 w) := by
        refine ⟨fun hnil ↦ ?_, hconn, hclaw, hcubic, hnk4, w, congrArg Subtype.val htw,
          congrArg Subtype.val (huw ▸ htu), rfl⟩
        obtain ⟨k, _, _, _, hv_eq, hlist⟩ := chainPartner_spec hconn hclaw hcubic hnk4 w
        rw [hnil] at hlist
        have hk0 : 0 = k := by simpa using congrArg List.length hlist
        subst hk0; simp only [Function.iterate_zero, id_eq] at hv_eq
        have hnot_t := triVertExt_notMem hcubic
          ((mem_triangleUnits_iff G _).mp (triOf hconn hclaw hcubic hnk4 w).2)
          (mem_triOf hconn hclaw hcubic hnk4 w)
        have hw_eq_u : (chainPartner hconn hclaw hcubic hnk4 w).1 = u.1 :=
          congrArg (Subtype.val : TriangleVert G → V) huw.symm
        rw [hv_eq] at hw_eq_u
        exact hnot_t (hw_eq_u ▸ (by rw [htw, ← htu]; exact mem_triOf hconn hclaw hcubic hnk4 u))
      exact hno_br hbr.hasDiamondBracelet
  rw [hinc_eq, ← Set.image_univ, hinj.encard_image, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_coe,
    ((mem_triangleUnits_iff G t.1).mp t.2).card_eq]

end ContractionMultigraphConstruction

end Papers.arxiv_2607_12890
