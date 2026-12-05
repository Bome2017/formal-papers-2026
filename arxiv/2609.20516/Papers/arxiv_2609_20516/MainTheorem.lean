module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Fernandes, Claudio Qureshi, Lucas
   Reis, Sávio Ribas, "On a class of combinatorial group invariants", arXiv:2609.20516,
   https://arxiv.org/abs/2609.20516v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PowerGraph.Directed
public import Papers.arxiv_2609_20516.AlphaSets
public import Papers.arxiv_2609_20516.CompatibleGenerators
public import Papers.arxiv_2609_20516.DirectProducts
public import Papers.arxiv_2609_20516.Examples
public import Papers.arxiv_2609_20516.NilpotentTheorem
public import Papers.arxiv_2609_20516.PrimeComponents

/-!
# Main Theorems and Direct-Product Wrappers

Formalizes Lemma `lem:lat`, Lemma `lem:examp`, Theorem `thm:main`, Corollary `cor:main`,
Theorem `thm:newmain`, Theorem `thm:main-alpha`, and the indexed direct-product results
Theorem `thm:direct`, Corollary (line 361), and Theorem `thm:direct2` of Fernandes, Qureshi,
Reis, and Ribas, *On a class of combinatorial group invariants* (`arXiv:2609.20516v1`).

## Main declarations

- `Papers.arxiv_2609_20516.rel₃_imp_rel₂`, `Papers.arxiv_2609_20516.rel₂_imp_rel₄`,
  `Papers.arxiv_2609_20516.rel₄_imp_rel₃`, `Papers.arxiv_2609_20516.rel₂_imp_rel₅`,
  `Papers.arxiv_2609_20516.lemma_lat`: Lemma `lem:lat` ($P_2 = P_3 = P_4 \le P_5$).
- `Papers.arxiv_2609_20516.lemma_examp`: Lemma `lem:examp` ($P_1 < P_3$ and $P_5 < P_6$).
- `Papers.arxiv_2609_20516.theorem_main`: Theorem `thm:main`
  ($P_1 < P_2 = P_3 = P_4 \le P_5 < P_6$ for all finite groups).
- `Papers.arxiv_2609_20516.card_eq_of_relByIdx`: Corollary `cor:main`
  ($G \sim_j H \implies |G| = |H|$ for $1 \le j \le 6$).
- `Papers.arxiv_2609_20516.theorem_newmain`: Theorem `thm:newmain`
  ($P_1 < P_2 = P_3 = P_4 = P_5 < P_6$ for finite nilpotent groups).
- `Papers.arxiv_2609_20516.rel₆_imp_rel₃_of_isNilpotent_isAlphaGroup`,
  `Papers.arxiv_2609_20516.theorem_main_alpha`: Theorem `thm:main-alpha`
  ($P_1 < P_2 = P_6$ for finite nilpotent $\alpha$-groups).
- `Papers.arxiv_2609_20516.relByIdx_prod`, `Papers.arxiv_2609_20516.relByIdx_prod_right`,
  `Papers.arxiv_2609_20516.relByIdx_of_prod_coprime`: Theorem `thm:direct`, Corollary (L361),
  and Theorem `thm:direct2`.
-/

public section

namespace Papers.arxiv_2609_20516

/-! ### 1. Lemma `lem:lat`: $P_2 = P_3 = P_4 \le P_5$ -/

private lemma cyclicSubgroupDigraph_iso_le_iff {G H : Type*} [Group G] [Group H]
    (ψ : (cyclicSubgroupDigraph G).Iso (cyclicSubgroupDigraph H))
    {C₁ C₂ : Group.cyclicSubgroups G} :
    (ψ C₂).1 ≤ (ψ C₁).1 ↔ C₂.1 ≤ C₁.1 := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  refine or_congr ?_ ?_
  · simpa only [cyclicSubgroupDigraph_adj] using ψ.map_rel_iff (u := C₁) (v := C₂)
  · exact ⟨fun h ↦ congrArg Subtype.val (ψ.injective (Subtype.ext h)),
      fun h ↦ congrArg Subtype.val (congrArg ψ (Subtype.ext h))⟩

private lemma exists_zpow_eq_of_zpowers_eq {G : Type*} [Group G] {g x : G}
    (hx : x ∈ Subgroup.zpowers g) : ∃ t : ℤ, g ^ t = x :=
  Subgroup.mem_zpowers_iff.mp hx

/-- Given an isomorphism `ψ : Λ(G) ≃ Λ(H)` and compatible systems `S_G`, `S_H`, build the
power-preserving map `G → H` sending `g_C ^ t` to `h_C ^ t` (`paper-FQRR-final.tex:495-505`). -/
private noncomputable def mapOfCyclicDigraphIso {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] (ψ : (cyclicSubgroupDigraph G).Iso (cyclicSubgroupDigraph H))
    {SG : Set G} (hSG : IsCompatibleSystemForGroup G SG)
    {SH : Set H} (hSH : IsCompatibleSystemForGroup H SH) :
    { f : G → H //
      ∀ (C : Group.cyclicSubgroups G) (g : G) (h : H) (t : ℤ),
        g ∈ SG → Subgroup.zpowers g = C.1 →
        h ∈ SH → Subgroup.zpowers h = (ψ C).1 →
        f (g ^ t) = h ^ t } := by
  classical
  have hSG' : IsCompatibleSystem (Group.cyclicSubgroups G) SG :=
    isCompatibleSystemForGroup_iff.mp hSG
  have hSH' : IsCompatibleSystem (Group.cyclicSubgroups H) SH :=
    isCompatibleSystemForGroup_iff.mp hSH
  let genG : Group.cyclicSubgroups G → G :=
    fun C ↦ Classical.choose ((isCompatibleSystem_iff.mp hSG').2.2.1 C.1 C.2)
  have hgenG_mem : ∀ C : Group.cyclicSubgroups G, genG C ∈ SG :=
    fun C ↦ (Classical.choose_spec ((isCompatibleSystem_iff.mp hSG').2.2.1 C.1 C.2)).1.1
  have hgenG_zp : ∀ C : Group.cyclicSubgroups G, Subgroup.zpowers (genG C) = C.1 :=
    fun C ↦ (Classical.choose_spec ((isCompatibleSystem_iff.mp hSG').2.2.1 C.1 C.2)).1.2
  have hgenG_uniq : ∀ (C : Group.cyclicSubgroups G) {g : G},
      g ∈ SG → Subgroup.zpowers g = C.1 → g = genG C :=
    fun C g hg hzp ↦
      (Classical.choose_spec ((isCompatibleSystem_iff.mp hSG').2.2.1 C.1 C.2)).2 g ⟨hg, hzp⟩
  let genH : Group.cyclicSubgroups H → H :=
    fun D ↦ Classical.choose ((isCompatibleSystem_iff.mp hSH').2.2.1 D.1 D.2)
  have hgenH_mem : ∀ D : Group.cyclicSubgroups H, genH D ∈ SH :=
    fun D ↦ (Classical.choose_spec ((isCompatibleSystem_iff.mp hSH').2.2.1 D.1 D.2)).1.1
  have hgenH_zp : ∀ D : Group.cyclicSubgroups H, Subgroup.zpowers (genH D) = D.1 :=
    fun D ↦ (Classical.choose_spec ((isCompatibleSystem_iff.mp hSH').2.2.1 D.1 D.2)).1.2
  have hgenH_uniq : ∀ (D : Group.cyclicSubgroups H) {h : H},
      h ∈ SH → Subgroup.zpowers h = D.1 → h = genH D :=
    fun D h hh hzp ↦
      (Classical.choose_spec ((isCompatibleSystem_iff.mp hSH').2.2.1 D.1 D.2)).2 h ⟨hh, hzp⟩
  have hord_eq : ∀ C : Group.cyclicSubgroups G, orderOf (genG C) = orderOf (genH (ψ C)) := by
    intro C
    have hw : Nat.card (ψ C).1 = Nat.card C.1 := by
      simpa only [cyclicSubgroupDigraph_weight] using ψ.map_weight C
    rw [← Nat.card_zpowers, hgenG_zp C, ← Nat.card_zpowers, hgenH_zp (ψ C), hw]
  have hcompat : ∀ (C₁ C₂ : Group.cyclicSubgroups G) (a b : ℤ),
      genG C₁ ^ a = genG C₂ ^ b → genH (ψ C₁) ^ a = genH (ψ C₂) ^ b := by
    intro C₁ C₂ a b hab
    let C₃ : Group.cyclicSubgroups G := ⟨C₁.1 ⊓ C₂.1, by
      have : IsCyclic C₁.1 := C₁.2
      exact isCyclic_of_injective (Subgroup.inclusion inf_le_left)
        (Subgroup.inclusion_injective _)⟩
    have hle1 : C₃.1 ≤ C₁.1 := inf_le_left
    have hle2 : C₃.1 ≤ C₂.1 := inf_le_right
    have hmem3 : genG C₁ ^ a ∈ C₃.1 := by
      refine ⟨?_, ?_⟩
      · rw [← hgenG_zp C₁]; exact Subgroup.zpow_mem_zpowers _ a
      · rw [hab, ← hgenG_zp C₂]; exact Subgroup.zpow_mem_zpowers _ b
    have hpowG1 : genG C₁ ^ (Nat.card C₁.1 / Nat.card C₃.1) = genG C₃ := by
      have h := hSG'.pow_index_eq (hgenG_mem C₁) (hgenG_mem C₃)
        (by rw [hgenG_zp C₃, hgenG_zp C₁]; exact hle1)
      simpa only [hgenG_zp C₁, hgenG_zp C₃] using h
    have hpowG2 : genG C₂ ^ (Nat.card C₂.1 / Nat.card C₃.1) = genG C₃ := by
      have h := hSG'.pow_index_eq (hgenG_mem C₂) (hgenG_mem C₃)
        (by rw [hgenG_zp C₃, hgenG_zp C₂]; exact hle2)
      simpa only [hgenG_zp C₂, hgenG_zp C₃] using h
    obtain ⟨l, hl⟩ := exists_zpow_eq_of_zpowers_eq (hgenG_zp C₃ ▸ hmem3)
    have ha_G : genG C₁ ^ a = genG C₁ ^ (((Nat.card C₁.1 / Nat.card C₃.1 : ℕ) : ℤ) * l) := by
      rw [zpow_mul, zpow_natCast, hpowG1, hl]
    have hb_G : genG C₂ ^ b = genG C₂ ^ (((Nat.card C₂.1 / Nat.card C₃.1 : ℕ) : ℤ) * l) := by
      rw [zpow_mul, zpow_natCast, hpowG2, hl, hab]
    have ha_H : genH (ψ C₁) ^ a =
        genH (ψ C₁) ^ (((Nat.card C₁.1 / Nat.card C₃.1 : ℕ) : ℤ) * l) := by
      rw [zpow_eq_zpow_iff_modEq] at ha_G ⊢
      rwa [← hord_eq C₁]
    have hb_H : genH (ψ C₂) ^ b =
        genH (ψ C₂) ^ (((Nat.card C₂.1 / Nat.card C₃.1 : ℕ) : ℤ) * l) := by
      rw [zpow_eq_zpow_iff_modEq] at hb_G ⊢
      rwa [← hord_eq C₂]
    have hleH1 : (ψ C₃).1 ≤ (ψ C₁).1 := (cyclicSubgroupDigraph_iso_le_iff ψ).mpr hle1
    have hleH2 : (ψ C₃).1 ≤ (ψ C₂).1 := (cyclicSubgroupDigraph_iso_le_iff ψ).mpr hle2
    have hcard1 : Nat.card (ψ C₁).1 = Nat.card C₁.1 := by
      simpa only [cyclicSubgroupDigraph_weight] using ψ.map_weight C₁
    have hcard2 : Nat.card (ψ C₂).1 = Nat.card C₂.1 := by
      simpa only [cyclicSubgroupDigraph_weight] using ψ.map_weight C₂
    have hcard3 : Nat.card (ψ C₃).1 = Nat.card C₃.1 := by
      simpa only [cyclicSubgroupDigraph_weight] using ψ.map_weight C₃
    have hpowH1 : genH (ψ C₁) ^ (Nat.card C₁.1 / Nat.card C₃.1) = genH (ψ C₃) := by
      have h := hSH'.pow_index_eq (hgenH_mem (ψ C₁)) (hgenH_mem (ψ C₃))
        (by rw [hgenH_zp (ψ C₃), hgenH_zp (ψ C₁)]; exact hleH1)
      simpa only [hgenH_zp (ψ C₁), hgenH_zp (ψ C₃), hcard1, hcard3] using h
    have hpowH2 : genH (ψ C₂) ^ (Nat.card C₂.1 / Nat.card C₃.1) = genH (ψ C₃) := by
      have h := hSH'.pow_index_eq (hgenH_mem (ψ C₂)) (hgenH_mem (ψ C₃))
        (by rw [hgenH_zp (ψ C₃), hgenH_zp (ψ C₂)]; exact hleH2)
      simpa only [hgenH_zp (ψ C₂), hgenH_zp (ψ C₃), hcard2, hcard3] using h
    rw [ha_H, hb_H, zpow_mul, zpow_natCast, hpowH1, zpow_mul, zpow_natCast, hpowH2]
  have hmem_genG : ∀ x : G,
      x ∈ Subgroup.zpowers (genG ⟨Subgroup.zpowers x, Group.zpowers_mem_cyclicSubgroups x⟩) :=
    fun x ↦ by
      rw [hgenG_zp ⟨Subgroup.zpowers x, Group.zpowers_mem_cyclicSubgroups x⟩]
      exact Subgroup.mem_zpowers x
  let f : G → H := fun x ↦
    let Cx : Group.cyclicSubgroups G := ⟨Subgroup.zpowers x, Group.zpowers_mem_cyclicSubgroups x⟩
    let t : ℤ := Classical.choose (exists_zpow_eq_of_zpowers_eq (hmem_genG x))
    genH (ψ Cx) ^ t
  refine ⟨f, fun C g h t hg hzpG hh hzpH ↦ ?_⟩
  have hg_eq : g = genG C := hgenG_uniq C hg hzpG
  have hh_eq : h = genH (ψ C) := hgenH_uniq (ψ C) hh hzpH
  subst hg_eq; subst hh_eq
  let Cx : Group.cyclicSubgroups G :=
    ⟨Subgroup.zpowers (genG C ^ t), Group.zpowers_mem_cyclicSubgroups _⟩
  let tx : ℤ := Classical.choose (exists_zpow_eq_of_zpowers_eq (hmem_genG (genG C ^ t)))
  have htx : genG Cx ^ tx = genG C ^ t :=
    Classical.choose_spec (exists_zpow_eq_of_zpowers_eq (hmem_genG (genG C ^ t)))
  exact hcompat Cx C tx t htx

/-- Part (i) of Lemma `lem:lat` (`paper-FQRR-final.tex:493-505`): $G \sim_3 H \implies G \sim_2 H$.
Uses compatible systems of generators (Theorem `lem:comp`) to construct a power-preserving
bijection directly from a weighted digraph isomorphism $\Lambda(G) \cong \Lambda(H)$. -/
theorem rel₃_imp_rel₂ {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (h : Rel₃ G H) : Rel₂ G H := by
  rw [rel₃_iff] at h
  rcases h with ⟨ψ⟩
  obtain ⟨SG, hSG⟩ := exists_compatibleSystem_full G
  obtain ⟨SH, hSH⟩ := exists_compatibleSystem_full H
  obtain ⟨f, hf⟩ := mapOfCyclicDigraphIso ψ hSG hSH
  obtain ⟨g, hg⟩ := mapOfCyclicDigraphIso ψ.symm hSH hSG
  have hSG' : IsCompatibleSystem (Group.cyclicSubgroups G) SG :=
    isCompatibleSystemForGroup_iff.mp hSG
  have hSH' : IsCompatibleSystem (Group.cyclicSubgroups H) SH :=
    isCompatibleSystemForGroup_iff.mp hSH
  have hleft : Function.LeftInverse g f := by
    intro x
    let C : Group.cyclicSubgroups G := ⟨Subgroup.zpowers x, Group.zpowers_mem_cyclicSubgroups x⟩
    obtain ⟨gC, ⟨hgC_mem, hgC_zp⟩, _⟩ := (isCompatibleSystem_iff.mp hSG').2.2.1 C.1 C.2
    obtain ⟨hC, ⟨hhC_mem, hhC_zp⟩, _⟩ := (isCompatibleSystem_iff.mp hSH').2.2.1 (ψ C).1 (ψ C).2
    have hxC : x ∈ Subgroup.zpowers gC := by rw [hgC_zp]; exact Subgroup.mem_zpowers x
    obtain ⟨t, ht⟩ := exists_zpow_eq_of_zpowers_eq hxC
    rw [← ht, hf C gC hC t hgC_mem hgC_zp hhC_mem hhC_zp]
    have hψs : ψ.symm (ψ C) = C := ψ.symm_apply_apply C
    exact hg (ψ C) hC gC t hhC_mem hhC_zp hgC_mem (by rw [hψs]; exact hgC_zp)
  have hright : Function.RightInverse g f := by
    intro y
    let D : Group.cyclicSubgroups H := ⟨Subgroup.zpowers y, Group.zpowers_mem_cyclicSubgroups y⟩
    obtain ⟨hD, ⟨hhD_mem, hhD_zp⟩, _⟩ := (isCompatibleSystem_iff.mp hSH').2.2.1 D.1 D.2
    obtain ⟨gD, ⟨hgD_mem, hgD_zp⟩, _⟩ :=
      (isCompatibleSystem_iff.mp hSG').2.2.1 (ψ.symm D).1 (ψ.symm D).2
    have hyD : y ∈ Subgroup.zpowers hD := by rw [hhD_zp]; exact Subgroup.mem_zpowers y
    obtain ⟨t, ht⟩ := exists_zpow_eq_of_zpowers_eq hyD
    rw [← ht, hg D hD gD t hhD_mem hhD_zp hgD_mem hgD_zp]
    have hψa : ψ (ψ.symm D) = D := ψ.apply_symm_apply D
    exact hf (ψ.symm D) gD hD t hgD_mem hgD_zp hhD_mem (by rw [hψa]; exact hhD_zp)
  rw [rel₂_iff]
  refine ⟨⟨f, g, hleft, hright⟩, fun x k ↦ ?_⟩
  change f (x ^ k) = (f x) ^ k
  let C : Group.cyclicSubgroups G := ⟨Subgroup.zpowers x, Group.zpowers_mem_cyclicSubgroups x⟩
  obtain ⟨gC, ⟨hgC_mem, hgC_zp⟩, _⟩ := (isCompatibleSystem_iff.mp hSG').2.2.1 C.1 C.2
  obtain ⟨hC, ⟨hhC_mem, hhC_zp⟩, _⟩ := (isCompatibleSystem_iff.mp hSH').2.2.1 (ψ C).1 (ψ C).2
  have hxC : x ∈ Subgroup.zpowers gC := by rw [hgC_zp]; exact Subgroup.mem_zpowers x
  obtain ⟨t, ht⟩ := exists_zpow_eq_of_zpowers_eq hxC
  rw [← ht, ← zpow_mul, hf C gC hC (t * k) hgC_mem hgC_zp hhC_mem hhC_zp,
    hf C gC hC t hgC_mem hgC_zp hhC_mem hhC_zp, zpow_mul]

/-- Part (ii) of Lemma `lem:lat` (`paper-FQRR-final.tex:507-516`): $G \sim_2 H \implies G \sim_4 H$.
-/
theorem rel₂_imp_rel₄ {G H : Type*} [Group G] [Group H] (h : Rel₂ G H) : Rel₄ G H := by
  rw [rel₂_iff] at h
  rw [rel₄_iff]
  rcases h with ⟨φ, hφ⟩
  refine ⟨⟨φ, ?_⟩⟩
  intro u v
  simp only [Group.powerGraph_adj, ne_eq, φ.injective.eq_iff, Subgroup.mem_zpowers_iff]
  refine and_congr_right fun _ ↦ or_congr ?_ ?_
  · constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, φ.injective (by rw [hφ, hk])⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← hk, hφ]⟩
  · constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, φ.injective (by rw [hφ, hk])⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [← hk, hφ]⟩

private lemma mem_zpowers_iff_eq_or_directedPowerGraph_adj {G : Type*} [Group G] {u v : G} :
    v ∈ Subgroup.zpowers u ↔ u = v ∨ (Group.directedPowerGraph G).Adj u v := by
  rw [Group.directedPowerGraph_adj]
  by_cases huv : u = v
  · subst huv; simp [Subgroup.mem_zpowers]
  · simp [huv]

/-- Part (iii) of Lemma `lem:lat` (`paper-FQRR-final.tex:536-552`):
$G \sim_4 H \implies G \sim_3 H$. Uses Cameron (2010, Theorem 1)
(`Group.nonempty_directedPowerGraphIso_of_powerGraphIso`) to upgrade an undirected power-graph
isomorphism into a directed power-graph isomorphism, and passes to cyclic subgroups. -/
theorem rel₄_imp_rel₃ {G H : Type*} [Group G] [Finite G] [Group H] [Finite H]
    (h : Rel₄ G H) : Rel₃ G H := by
  rw [rel₄_iff] at h
  rcases h with ⟨φ⟩
  obtain ⟨f⟩ := Group.nonempty_directedPowerGraphIso_of_powerGraphIso φ
  have hf_mem : ∀ u v : G, f v ∈ Subgroup.zpowers (f u) ↔ v ∈ Subgroup.zpowers u := by
    intro u v
    rw [mem_zpowers_iff_eq_or_directedPowerGraph_adj, mem_zpowers_iff_eq_or_directedPowerGraph_adj,
      f.injective.eq_iff, f.map_rel_iff]
  have hf_le : ∀ u v : G,
      Subgroup.zpowers (f v) ≤ Subgroup.zpowers (f u) ↔
        Subgroup.zpowers v ≤ Subgroup.zpowers u := by
    intro u v
    rw [Subgroup.zpowers_le, Subgroup.zpowers_le, hf_mem]
  have hf_eq : ∀ u v : G,
      Subgroup.zpowers (f v) = Subgroup.zpowers (f u) ↔
        Subgroup.zpowers v = Subgroup.zpowers u := by
    intro u v
    rw [le_antisymm_iff, le_antisymm_iff, hf_le, hf_le]
  have hfs_mem : ∀ u v : H, f.symm v ∈ Subgroup.zpowers (f.symm u) ↔ v ∈ Subgroup.zpowers u := by
    intro u v
    rw [mem_zpowers_iff_eq_or_directedPowerGraph_adj, mem_zpowers_iff_eq_or_directedPowerGraph_adj,
      f.symm.injective.eq_iff, f.symm.map_rel_iff]
  have hfs_le : ∀ u v : H,
      Subgroup.zpowers (f.symm v) ≤ Subgroup.zpowers (f.symm u) ↔
        Subgroup.zpowers v ≤ Subgroup.zpowers u := by
    intro u v
    rw [Subgroup.zpowers_le, Subgroup.zpowers_le, hfs_mem]
  have hfs_eq : ∀ u v : H,
      Subgroup.zpowers (f.symm v) = Subgroup.zpowers (f.symm u) ↔
        Subgroup.zpowers v = Subgroup.zpowers u := by
    intro u v
    rw [le_antisymm_iff, le_antisymm_iff, hfs_le, hfs_le]
  have hgenG : ∀ C : Group.cyclicSubgroups G, ∃ g : G, Subgroup.zpowers g = C.1 := fun C ↦ by
    have hC : IsCyclic C.1 := C.2
    obtain ⟨⟨g, hg⟩, hgen⟩ := hC.exists_generator
    refine ⟨g, le_antisymm (Subgroup.zpowers_le.mpr hg) fun x hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have hgenH : ∀ D : Group.cyclicSubgroups H, ∃ y : H, Subgroup.zpowers y = D.1 := fun D ↦ by
    have hD : IsCyclic D.1 := D.2
    obtain ⟨⟨y, hy⟩, hgen⟩ := hD.exists_generator
    refine ⟨y, le_antisymm (Subgroup.zpowers_le.mpr hy) fun x hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := hgen ⟨x, hx⟩
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  let genG : Group.cyclicSubgroups G → G := fun C ↦ Classical.choose (hgenG C)
  have hgenG_spec : ∀ C : Group.cyclicSubgroups G, Subgroup.zpowers (genG C) = C.1 :=
    fun C ↦ Classical.choose_spec (hgenG C)
  let genH : Group.cyclicSubgroups H → H := fun D ↦ Classical.choose (hgenH D)
  have hgenH_spec : ∀ D : Group.cyclicSubgroups H, Subgroup.zpowers (genH D) = D.1 :=
    fun D ↦ Classical.choose_spec (hgenH D)
  let toF : Group.cyclicSubgroups G → Group.cyclicSubgroups H :=
    fun C ↦ ⟨Subgroup.zpowers (f (genG C)), Group.zpowers_mem_cyclicSubgroups _⟩
  let invF : Group.cyclicSubgroups H → Group.cyclicSubgroups G :=
    fun D ↦ ⟨Subgroup.zpowers (f.symm (genH D)), Group.zpowers_mem_cyclicSubgroups _⟩
  let e : Group.cyclicSubgroups G ≃ Group.cyclicSubgroups H :=
    { toFun := toF
      invFun := invF
      left_inv := fun C ↦ Subtype.ext <| by
        change Subgroup.zpowers (f.symm (genH (toF C))) = C.1
        have h1 : Subgroup.zpowers (genH (toF C)) = Subgroup.zpowers (f (genG C)) :=
          hgenH_spec (toF C)
        have h2 := (hfs_eq (f (genG C)) (genH (toF C))).mpr h1
        rw [f.symm_apply_apply, hgenG_spec C] at h2
        exact h2
      right_inv := fun D ↦ Subtype.ext <| by
        change Subgroup.zpowers (f (genG (invF D))) = D.1
        have h1 : Subgroup.zpowers (genG (invF D)) = Subgroup.zpowers (f.symm (genH D)) :=
          hgenG_spec (invF D)
        have h2 := (hf_eq (f.symm (genH D)) (genG (invF D))).mpr h1
        rw [f.apply_symm_apply, hgenH_spec D] at h2
        exact h2 }
  rw [rel₃_iff]
  refine ⟨⟨⟨e, ?_⟩, fun C ↦ ?_⟩⟩
  · intro C₁ C₂
    simp only [cyclicSubgroupDigraph_adj, e, toF, Equiv.coe_fn_mk]
    rw [lt_iff_le_and_ne, lt_iff_le_and_ne, ← hgenG_spec C₁, ← hgenG_spec C₂, hf_le,
      ne_eq, ne_eq, hf_eq]
  · simp only [cyclicSubgroupDigraph_weight, e, toF, Equiv.coe_fn_mk]
    rw [← hgenG_spec C]
    refine Nat.card_congr
      { toFun := fun y ↦ ⟨f.symm y.1, by
          have hy := (hfs_mem (f (genG C)) y.1).mpr y.2
          rwa [f.symm_apply_apply] at hy⟩
        invFun := fun x ↦ ⟨f x.1, (hf_mem (genG C) x.1).mpr x.2⟩
        left_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1)
        right_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1) }

/-- Part (iv) of Lemma `lem:lat` (`paper-FQRR-final.tex:580-582`):
$G \sim_2 H \implies G \sim_5 H$. -/
theorem rel₂_imp_rel₅ {G H : Type*} [Group G] [Group H] (h : Rel₂ G H) : Rel₅ G H := by
  rw [rel₂_iff] at h
  rw [rel₅_iff_forall_equiv_zpow]
  rcases h with ⟨φ, hφ⟩
  exact fun t ↦ ⟨φ, fun g ↦ hφ g t⟩

/-- Equivalence $G \sim_2 H \iff G \sim_3 H$ for finite groups. -/
theorem rel₂_iff_rel₃ {G H : Type*} [Group G] [Finite G] [Group H] [Finite H] :
    Rel₂ G H ↔ Rel₃ G H :=
  ⟨fun h ↦ rel₄_imp_rel₃ (rel₂_imp_rel₄ h), rel₃_imp_rel₂⟩

/-- Equivalence $G \sim_3 H \iff G \sim_4 H$ for finite groups. -/
theorem rel₃_iff_rel₄ {G H : Type*} [Group G] [Finite G] [Group H] [Finite H] :
    Rel₃ G H ↔ Rel₄ G H :=
  ⟨fun h ↦ rel₂_imp_rel₄ (rel₃_imp_rel₂ h), rel₄_imp_rel₃⟩

/-- Equivalence $G \sim_2 H \iff G \sim_4 H$ for finite groups. -/
theorem rel₂_iff_rel₄ {G H : Type*} [Group G] [Finite G] [Group H] [Finite H] :
    Rel₂ G H ↔ Rel₄ G H :=
  ⟨rel₂_imp_rel₄, fun h ↦ rel₃_imp_rel₂ (rel₄_imp_rel₃ h)⟩

/-- Lemma `lem:lat` (`paper-FQRR-final.tex:484-486`): on the class of all finite groups,
$P_2 = P_3 = P_4 \le P_5$. -/
theorem lemma_lat.{u} :
    PartitionEq.{u} AllFiniteGroups.{u} 2 3 ∧
      PartitionEq.{u} AllFiniteGroups.{u} 3 4 ∧
      PartitionLe.{u} AllFiniteGroups.{u} 4 5 := by
  simp only [partitionEq_iff, partitionLe_iff, relByIdx_two, relByIdx_three, relByIdx_four,
    relByIdx_five]
  refine ⟨⟨fun _ _ _ _ _ _ _ _ h ↦ rel₂_iff_rel₃.mp h,
      fun _ _ _ _ _ _ _ _ h ↦ rel₃_imp_rel₂ h⟩,
    ⟨fun _ _ _ _ _ _ _ _ h ↦ rel₃_iff_rel₄.mp h,
      fun _ _ _ _ _ _ _ _ h ↦ rel₄_imp_rel₃ h⟩,
    fun _ _ _ _ _ _ _ _ h ↦ rel₂_imp_rel₅ (rel₂_iff_rel₄.mpr h)⟩

/-! ### 2. Lemma `lem:examp`, Theorem `thm:main`, Corollary `cor:main`, and Theorem `thm:newmain` -/

private lemma isNilpotent_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : Group.IsNilpotent G) : Group.IsNilpotent H := by
  have : Group.IsNilpotent G := hG
  refine Subgroup.isNilpotent_of_ker_le_center e.symm.toMonoidHom fun x hx ↦ ?_
  rw [MonoidHom.mem_ker] at hx
  have hx1 : x = 1 := e.symm.injective (hx.trans (map_one e.symm).symm)
  rw [hx1]
  exact Subgroup.one_mem _

private lemma not_partitionLe_three_one_of_class.{u}
    {K : ∀ (G : Type u) [Group G] [Fintype G], Prop}
    (hK₁ : K (ULift.{u} (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3))))
    (hK₂ : K (ULift.{u} (TauCeti.HeisenbergGroup (ZMod 3)))) :
    ¬ PartitionLe.{u} K 3 1 := by
  rw [partitionLe_iff]
  intro hle
  let eA : ULift.{u} (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) ≃*
      Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) := MulEquiv.ulift
  let eH : ULift.{u} (TauCeti.HeisenbergGroup (ZMod 3)) ≃*
      TauCeti.HeisenbergGroup (ZMod 3) := MulEquiv.ulift
  have h3 : RelByIdx 3 (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3))
      (TauCeti.HeisenbergGroup (ZMod 3)) := by
    rw [relByIdx_three]
    exact rel₃_zmodCube_heisenberg (by decide) ⟨1, by decide⟩
  have h3u : RelByIdx 3
      (ULift.{u} (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)))
      (ULift.{u} (TauCeti.HeisenbergGroup (ZMod 3))) :=
    (relByIdx_congr eA.symm eH.symm).mp h3
  have h1u : RelByIdx 1
      (ULift.{u} (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)))
      (ULift.{u} (TauCeti.HeisenbergGroup (ZMod 3))) :=
    hle _ _ hK₁ hK₂ h3u
  have h1 : Rel₁ (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3))
      (TauCeti.HeisenbergGroup (ZMod 3)) := by
    rw [← relByIdx_one]
    exact (relByIdx_congr eA eH).mp h1u
  exact not_rel₁_zmodCube_heisenberg (by decide) h1

private lemma not_partitionLe_two_one_of_class.{u}
    {K : ∀ (G : Type u) [Group G] [Fintype G], Prop}
    (hK₁ : K (ULift.{u} (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3))))
    (hK₂ : K (ULift.{u} (TauCeti.HeisenbergGroup (ZMod 3)))) :
    ¬ PartitionLe.{u} K 2 1 := by
  rw [partitionLe_iff]
  intro hle
  refine not_partitionLe_three_one_of_class hK₁ hK₂ (partitionLe_iff.mpr ?_)
  intro G H _ _ _ _ hG hH h3
  rw [relByIdx_three] at h3
  exact hle G H hG hH (relByIdx_two.mpr (rel₃_imp_rel₂ h3))

private lemma not_partitionLe_six_five_of_class.{u}
    {K : ∀ (G : Type u) [Group G] [Fintype G], Prop}
    (hK₁ : K (ULift.{u} GroupA16))
    (hK₂ : K (ULift.{u} GroupB16)) :
    ¬ PartitionLe.{u} K 6 5 := by
  rw [partitionLe_iff]
  intro hle
  let eA : ULift.{u} GroupA16 ≃* GroupA16 := MulEquiv.ulift
  let eB : ULift.{u} GroupB16 ≃* GroupB16 := MulEquiv.ulift
  have h6 : RelByIdx 6 GroupA16 GroupB16 := relByIdx_six.mpr rel₆_groupA16_groupB16
  have h6u : RelByIdx 6 (ULift.{u} GroupA16) (ULift.{u} GroupB16) :=
    (relByIdx_congr eA.symm eB.symm).mp h6
  have h5u : RelByIdx 5 (ULift.{u} GroupA16) (ULift.{u} GroupB16) :=
    hle _ _ hK₁ hK₂ h6u
  have h5 : Rel₅ GroupA16 GroupB16 := by
    rw [← relByIdx_five]
    exact (relByIdx_congr eA eB).mp h5u
  exact not_rel₅_groupA16_groupB16 h5

/-- Lemma `lem:examp` (`paper-FQRR-final.tex:461-472`): on the class of all finite groups,
$P_1 < P_3$ and $P_5 < P_6$. -/
theorem lemma_examp.{u} :
    PartitionLt.{u} AllFiniteGroups.{u} 1 3 ∧
      PartitionLt.{u} AllFiniteGroups.{u} 5 6 := by
  rw [partitionLt_iff, partitionLt_iff]
  refine ⟨⟨partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
      relByIdx_three.mpr (rel₁_imp_rel₃ (relByIdx_one.mp h)),
      not_partitionLe_three_one_of_class
        ((allFiniteGroups_iff _).mpr trivial) ((allFiniteGroups_iff _).mpr trivial)⟩,
    ⟨partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
      relByIdx_six.mpr (rel₅_imp_rel₆ (relByIdx_five.mp h)),
      not_partitionLe_six_five_of_class
        ((allFiniteGroups_iff _).mpr trivial) ((allFiniteGroups_iff _).mpr trivial)⟩⟩

/-- Theorem `thm:main` (`paper-FQRR-final.tex:191-194`): for the class of all finite groups,
$P_1 < P_2 = P_3 = P_4 \le P_5 < P_6$. -/
theorem theorem_main.{u} :
    PartitionLt.{u} AllFiniteGroups.{u} 1 2 ∧
      PartitionEq.{u} AllFiniteGroups.{u} 2 3 ∧
      PartitionEq.{u} AllFiniteGroups.{u} 3 4 ∧
      PartitionLe.{u} AllFiniteGroups.{u} 4 5 ∧
      PartitionLt.{u} AllFiniteGroups.{u} 5 6 :=
  ⟨partitionLt_iff.mpr
      ⟨partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
          relByIdx_two.mpr (rel₁_imp_rel₂ (relByIdx_one.mp h)),
        not_partitionLe_two_one_of_class
          ((allFiniteGroups_iff _).mpr trivial) ((allFiniteGroups_iff _).mpr trivial)⟩,
    lemma_lat.{u}.1,
    lemma_lat.{u}.2.1,
    lemma_lat.{u}.2.2,
    lemma_examp.{u}.2⟩

/-- Every relation $\sim_j$ for $1 \le j \le 6$ implies $\sim_6$ (`paper-FQRR-final.tex:208`). -/
theorem relByIdx_imp_rel₆ {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) (h : RelByIdx j G H) : Rel₆ G H := by
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rel₁_imp_rel₆ (relByIdx_one.mp h)
  · exact rel₅_imp_rel₆ (rel₂_imp_rel₅ (relByIdx_two.mp h))
  · exact rel₅_imp_rel₆ (rel₂_imp_rel₅ (rel₃_imp_rel₂ (relByIdx_three.mp h)))
  · exact rel₅_imp_rel₆ (rel₂_imp_rel₅ (rel₃_imp_rel₂ (rel₄_imp_rel₃ (relByIdx_four.mp h))))
  · exact rel₅_imp_rel₆ (relByIdx_five.mp h)
  · exact relByIdx_six.mp h

/-- Corollary `cor:main` (`paper-FQRR-final.tex:204-209`):
if $1 \le j \le 6$ and $G \sim_j H$, then $|G| = |H|$. -/
theorem card_eq_of_relByIdx {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) (h : RelByIdx j G H) :
    Fintype.card G = Fintype.card H := by
  have h6 : orderMultiset G = orderMultiset H := rel₆_iff.mp (relByIdx_imp_rel₆ hj1 hj6 h)
  have hcard := congrArg Multiset.card h6
  simpa only [card_orderMultiset] using hcard

/-- Theorem `thm:newmain` (`paper-FQRR-final.tex:197-200`): for the class of finite nilpotent
groups, $P_1 < P_2 = P_3 = P_4 = P_5 < P_6$. -/
theorem theorem_newmain.{u} :
    PartitionLt.{u} FiniteNilpotentGroups.{u} 1 2 ∧
      PartitionEq.{u} FiniteNilpotentGroups.{u} 2 3 ∧
      PartitionEq.{u} FiniteNilpotentGroups.{u} 3 4 ∧
      PartitionEq.{u} FiniteNilpotentGroups.{u} 4 5 ∧
      PartitionLt.{u} FiniteNilpotentGroups.{u} 5 6 := by
  let eA3 : ULift.{u} (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) ≃*
      Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) := MulEquiv.ulift
  let eH3 : ULift.{u} (TauCeti.HeisenbergGroup (ZMod 3)) ≃*
      TauCeti.HeisenbergGroup (ZMod 3) := MulEquiv.ulift
  let eA16 : ULift.{u} GroupA16 ≃* GroupA16 := MulEquiv.ulift
  let eB16 : ULift.{u} GroupB16 ≃* GroupB16 := MulEquiv.ulift
  have hnilA3 : FiniteNilpotentGroups.{u}
      (ULift.{u} (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3))) :=
    (finiteNilpotentGroups_iff _).mpr (isNilpotent_of_mulEquiv eA3.symm inferInstance)
  have hnilH3 : FiniteNilpotentGroups.{u} (ULift.{u} (TauCeti.HeisenbergGroup (ZMod 3))) :=
    (finiteNilpotentGroups_iff _).mpr
      (isNilpotent_of_mulEquiv eH3.symm (isNilpotent_heisenberg_zmod (by decide)))
  have hnilA16 : FiniteNilpotentGroups.{u} (ULift.{u} GroupA16) :=
    (finiteNilpotentGroups_iff _).mpr (isNilpotent_of_mulEquiv eA16.symm isNilpotent_groupA16)
  have hnilB16 : FiniteNilpotentGroups.{u} (ULift.{u} GroupB16) :=
    (finiteNilpotentGroups_iff _).mpr (isNilpotent_of_mulEquiv eB16.symm isNilpotent_groupB16)
  refine ⟨partitionLt_iff.mpr
      ⟨partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
          relByIdx_two.mpr (rel₁_imp_rel₂ (relByIdx_one.mp h)),
        not_partitionLe_two_one_of_class hnilA3 hnilH3⟩,
    partitionEq_iff.mpr
      ⟨partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
          relByIdx_three.mpr (rel₂_iff_rel₃.mp (relByIdx_two.mp h)),
        partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
          relByIdx_two.mpr (rel₃_imp_rel₂ (relByIdx_three.mp h))⟩,
    partitionEq_iff.mpr
      ⟨partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
          relByIdx_four.mpr (rel₃_iff_rel₄.mp (relByIdx_three.mp h)),
        partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
          relByIdx_three.mpr (rel₄_imp_rel₃ (relByIdx_four.mp h))⟩,
    partitionEq_iff.mpr
      ⟨partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
          relByIdx_five.mpr (rel₂_imp_rel₅ (rel₂_iff_rel₄.mpr (relByIdx_four.mp h))),
        partitionLe_iff.mpr fun G H _ _ _ _ hG hH h5 ↦ by
          have : Group.IsNilpotent G := (finiteNilpotentGroups_iff G).mp hG
          have : Group.IsNilpotent H := (finiteNilpotentGroups_iff H).mp hH
          exact relByIdx_four.mpr
            (rel₃_iff_rel₄.mp (rel₅_imp_rel₃_of_isNilpotent (relByIdx_five.mp h5)))⟩,
    partitionLt_iff.mpr
      ⟨partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
          relByIdx_six.mpr (rel₅_imp_rel₆ (relByIdx_five.mp h)),
        not_partitionLe_six_five_of_class hnilA16 hnilB16⟩⟩

/-! ### 3. Theorem `thm:main-alpha`: $P_1 < P_2 = P_6$ for Nilpotent $\alpha$-Groups -/

private lemma count_inducedOrderMultiset_pCyclicSubgroups {K : Type*} [Group K] [Fintype K]
    {p : ℕ} (hp : p.Prime) (d : ℕ) [Decidable (∃ k : ℕ, d = p ^ k)] :
    (inducedOrderMultiset (pCyclicSubgroups K p)).count d =
      if ∃ k : ℕ, d = p ^ k then (orderMultiset K).count d else 0 := by
  classical
  rw [inducedOrderMultiset_eq_map, orderMultiset_def, Multiset.count_map, Multiset.count_map]
  have hfilt : ∀ (s : Finset K), (s.val.filter (fun x : K ↦ d = orderOf x)).card =
      (s.filter (fun x : K ↦ d = orderOf x)).card := fun _ ↦ rfl
  rw [hfilt, hfilt]
  by_cases hd : ∃ k : ℕ, d = p ^ k
  · simp only [hd, ↓reduceIte]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro hxd
      refine ⟨?_, hxd⟩
      rw [mem_sUnion_pCyclicSubgroups_iff hp]
      rcases hd with ⟨k, rfl⟩
      exact ⟨k, by rw [hxd, pow_orderOf_eq_one]⟩
  · simp only [hd, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x hx rfl
    have hx' : x ∈ sUnionSubgroups (pCyclicSubgroups K p) := (Finset.mem_filter.mp hx).2
    rw [mem_sUnion_pCyclicSubgroups_iff hp] at hx'
    rcases hx' with ⟨k, hk⟩
    rcases (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk) with ⟨m, _, hm⟩
    exact hd ⟨m, hm⟩

private lemma inducedOrderMultiset_pCyclicSubgroups_eq_of_rel₆ {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] (h : Rel₆ G H) {p : ℕ} (hp : p.Prime) :
    inducedOrderMultiset (pCyclicSubgroups G p) =
      inducedOrderMultiset (pCyclicSubgroups H p) := by
  classical
  have hord : orderMultiset G = orderMultiset H := rel₆_iff.mp h
  ext d
  rw [count_inducedOrderMultiset_pCyclicSubgroups hp d,
    count_inducedOrderMultiset_pCyclicSubgroups hp d, hord]

/-- For finite nilpotent $\alpha$-groups, $G \sim_6 H \implies G \sim_3 H$
(`paper-FQRR-final.tex:822`). -/
theorem rel₆_imp_rel₃_of_isNilpotent_isAlphaGroup {G H : Type*} [Group G] [Fintype G]
    [Group.IsNilpotent G] [Group H] [Fintype H] [Group.IsNilpotent H]
    (hαG : IsAlphaGroup G) (hαH : IsAlphaGroup H) (h : Rel₆ G H) :
    Rel₃ G H := by
  have hcard : Fintype.card G = Fintype.card H :=
    card_eq_of_relByIdx (j := 6) (by decide) (by decide) (relByIdx_six.mpr h)
  have hpf : (Fintype.card G).primeFactors = (Fintype.card H).primeFactors := by rw [hcard]
  refine rel₃_of_nilpotent_pCyclicSubgroups_iso hpf fun p hp hpG ↦ ?_
  have hpH : p ∣ Fintype.card H := hcard ▸ hpG
  have hSG : IsAlphaSetFor p (pCyclicSubgroups G p) := (isAlphaGroup_iff.mp hαG) p hp hpG
  have hSH : IsAlphaSetFor p (pCyclicSubgroups H p) := (isAlphaGroup_iff.mp hαH) p hp hpH
  have hord := inducedOrderMultiset_pCyclicSubgroups_eq_of_rel₆ h hp
  exact alphaSet_orderMultiset_eq_imp_cyclicDigraph_iso hSG hSH hord

/-- Theorem `thm:main-alpha` (`paper-FQRR-final.tex:217-220, 822`): for the class of finite
nilpotent $\alpha$-groups, $P_1 < P_2 = P_6$. -/
theorem theorem_main_alpha.{u} :
    PartitionLt.{u} FiniteNilpotentAlphaGroups.{u} 1 2 ∧
      PartitionEq.{u} FiniteNilpotentAlphaGroups.{u} 2 6 := by
  let eA3 : ULift.{u} (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) ≃*
      Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) := MulEquiv.ulift
  let eH3 : ULift.{u} (TauCeti.HeisenbergGroup (ZMod 3)) ≃*
      TauCeti.HeisenbergGroup (ZMod 3) := MulEquiv.ulift
  have hA3 : FiniteNilpotentAlphaGroups.{u}
      (ULift.{u} (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3))) := by
    rw [finiteNilpotentAlphaGroups_iff]
    refine ⟨isNilpotent_of_mulEquiv eA3.symm inferInstance, ?_⟩
    exact (isAlphaGroup_congr eA3.symm).mp
      (isAlphaGroup_of_pow_prime_eq_one (by decide) pow_prime_eq_one_zmodCube)
  have hH3 : FiniteNilpotentAlphaGroups.{u} (ULift.{u} (TauCeti.HeisenbergGroup (ZMod 3))) := by
    rw [finiteNilpotentAlphaGroups_iff]
    refine ⟨isNilpotent_of_mulEquiv eH3.symm (isNilpotent_heisenberg_zmod (by decide)), ?_⟩
    exact (isAlphaGroup_congr eH3.symm).mp
      (isAlphaGroup_of_pow_prime_eq_one (by decide)
        (pow_prime_eq_one_heisenberg (by decide) ⟨1, by decide⟩))
  refine ⟨partitionLt_iff.mpr
      ⟨partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
          relByIdx_two.mpr (rel₁_imp_rel₂ (relByIdx_one.mp h)),
        not_partitionLe_two_one_of_class hA3 hH3⟩,
    partitionEq_iff.mpr
      ⟨partitionLe_iff.mpr fun _ _ _ _ _ _ _ _ h ↦
          relByIdx_six.mpr (rel₅_imp_rel₆ (rel₂_imp_rel₅ (relByIdx_two.mp h))),
        partitionLe_iff.mpr fun G H _ _ _ _ hG hH h6 ↦ by
          rw [finiteNilpotentAlphaGroups_iff] at hG hH
          have : Group.IsNilpotent G := hG.1
          have : Group.IsNilpotent H := hH.1
          exact relByIdx_two.mpr (rel₃_imp_rel₂
            (rel₆_imp_rel₃_of_isNilpotent_isAlphaGroup hG.2 hH.2 (relByIdx_six.mp h6)))⟩⟩

/-! ### 4. Direct-Product Theorems (`thm:direct`, Corollary L361, `thm:direct2`) -/

/-- Theorem `thm:direct` (`paper-FQRR-final.tex:341-359`): for every $1 \le j \le 6$, if
$G_i \sim_j H_i$ for $i = 1, 2$, then $G_1 \times G_2 \sim_j H_1 \times H_2$. -/
theorem relByIdx_prod {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6)
    (h₁ : RelByIdx j G₁ H₁) (h₂ : RelByIdx j G₂ H₂) :
    RelByIdx j (G₁ × G₂) (H₁ × H₂) := by
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact relByIdx_one.mpr (rel₁_prod (relByIdx_one.mp h₁) (relByIdx_one.mp h₂))
  · exact relByIdx_two.mpr (rel₂_prod (relByIdx_two.mp h₁) (relByIdx_two.mp h₂))
  · exact relByIdx_three.mpr (rel₂_iff_rel₃.mp
      (rel₂_prod (rel₃_imp_rel₂ (relByIdx_three.mp h₁))
        (rel₃_imp_rel₂ (relByIdx_three.mp h₂))))
  · exact relByIdx_four.mpr (rel₂_imp_rel₄
      (rel₂_prod (rel₂_iff_rel₄.mpr (relByIdx_four.mp h₁))
        (rel₂_iff_rel₄.mpr (relByIdx_four.mp h₂))))
  · exact relByIdx_five.mpr (rel₅_prod (relByIdx_five.mp h₁) (relByIdx_five.mp h₂))
  · exact relByIdx_six.mpr (rel₆_prod (relByIdx_six.mp h₁) (relByIdx_six.mp h₂))

/-- Corollary (`paper-FQRR-final.tex:361-363`): if $1 \le j \le 6$ and $G \sim_j H$, then
$G \times K \sim_j H \times K$ for every finite group $K$. -/
theorem relByIdx_prod_right {G H K : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    [Group K] [Fintype K] {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6) (h : RelByIdx j G H) :
    RelByIdx j (G × K) (H × K) :=
  relByIdx_prod hj1 hj6 h (relByIdx_refl hj1 hj6 K)

/-- Theorem `thm:direct2` (`paper-FQRR-final.tex:367-411`): for every $1 \le j \le 6$, if
$G_1 \times G_2 \sim_j H_1 \times H_2$ with $|G_i| = |H_i|$ ($i = 1, 2$) and
$\gcd(|G_1|, |G_2|) = 1$, then $G_1 \sim_j H_1$ and $G_2 \sim_j H_2$. -/
theorem relByIdx_of_prod_coprime {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Fintype G₁]
    [Group G₂] [Fintype G₂] [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂]
    {j : ℕ} (hj1 : 1 ≤ j) (hj6 : j ≤ 6)
    (h : RelByIdx j (G₁ × G₂) (H₁ × H₂))
    (hc₁ : Fintype.card G₁ = Fintype.card H₁) (hc₂ : Fintype.card G₂ = Fintype.card H₂)
    (hcop : Nat.Coprime (Fintype.card G₁) (Fintype.card G₂)) :
    RelByIdx j G₁ H₁ ∧ RelByIdx j G₂ H₂ := by
  have hj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2⟩ := rel₁_of_prod_coprime (relByIdx_one.mp h) hc₁ hc₂ hcop
    exact ⟨relByIdx_one.mpr h1, relByIdx_one.mpr h2⟩
  · obtain ⟨h1, h2⟩ := rel₃_of_prod_coprime (rel₂_iff_rel₃.mp (relByIdx_two.mp h)) hc₁ hc₂ hcop
    exact ⟨relByIdx_two.mpr (rel₃_imp_rel₂ h1), relByIdx_two.mpr (rel₃_imp_rel₂ h2)⟩
  · obtain ⟨h1, h2⟩ := rel₃_of_prod_coprime (relByIdx_three.mp h) hc₁ hc₂ hcop
    exact ⟨relByIdx_three.mpr h1, relByIdx_three.mpr h2⟩
  · obtain ⟨h1, h2⟩ := rel₃_of_prod_coprime (rel₄_imp_rel₃ (relByIdx_four.mp h)) hc₁ hc₂ hcop
    exact ⟨relByIdx_four.mpr (rel₃_iff_rel₄.mp h1), relByIdx_four.mpr (rel₃_iff_rel₄.mp h2)⟩
  · obtain ⟨h1, h2⟩ := rel₅_of_prod_coprime (relByIdx_five.mp h) hc₁ hc₂ hcop
    exact ⟨relByIdx_five.mpr h1, relByIdx_five.mpr h2⟩
  · obtain ⟨h1, h2⟩ := rel₆_of_prod_coprime (relByIdx_six.mp h) hc₁ hc₂ hcop
    exact ⟨relByIdx_six.mpr h1, relByIdx_six.mpr h2⟩

end Papers.arxiv_2609_20516
