module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "On a function
   related to the Chermak-Delgado measure of a finite group", arXiv:2607.19588,
   https://arxiv.org/abs/2607.19588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
public import PaperLib.GroupTheory.Finite.ChermakDelgado.MeasureImage
public import PaperLib.GroupTheory.Finite.ChermakDelgado.ProductHeight

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Chermak–Delgado Ratio Function and Basic Estimates

Formalizes the ratio function $f(G) = m(G) / \lvert G \rvert^2$ introduced in Section 1 of
Marius Tărnăuceanu, *On a function related to the Chermak-Delgado measure of a finite group*
(`arXiv:2607.19588`), together with its basic identities and Lemma 2.2.

## Main declarations

- `Papers.arxiv_2607_19588.chermakDelgadoRatio`: the rational invariant
  $f(G) = m(G) / \lvert G \rvert^2$ for a finite group $G$.
- `Papers.arxiv_2607_19588.chermakDelgadoRatio_pos`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_le_one`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_eq_one_iff`: range $(0, 1]$ and
  abelian characterization $f(G) = 1 \iff G$ is abelian.
- `Papers.arxiv_2607_19588.chermakDelgadoRatio_prod`: multiplicativity on direct products,
  generalizing Equation `(1)` (`paper.tex:76`) beyond coprime orders.
- `Papers.arxiv_2607_19588.chermakDelgadoRatio_eq_inv_index_min_mul_index_max`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_eq_chermakDelgadoMax_div_index_sq`,
  `Papers.arxiv_2607_19588.inv_index_center_le_chermakDelgadoRatio`: identities `(2)` a), b), c).
- `Papers.arxiv_2607_19588.chermakDelgadoRatio_le_inv_minFac_sq`,
  `Papers.arxiv_2607_19588.chermakDelgadoRatio_eq_inv_minFac_sq_iff`: Lemma 2.2.

## Source correspondence

- Section 1, unnumbered equations (`paper.tex:57,60,63,66,69-72,74`):
  `chermakDelgadoRatio`, `chermakDelgadoRatio_pos`, `chermakDelgadoRatio_le_one`,
  `chermakDelgadoRatio_eq_one_iff`, `cd_centralizer_mem`, `cd_centralizer_centralizer`,
  `cd_min_properties`, `cd_max_properties`, `cd_max_set_eq`.
- Equation `(1)` (`paper.tex:76`): `chermakDelgadoRatio_prod` (generalizes to arbitrary finite
  groups without requiring coprime orders).
- Equation `(2)` a), b), c) (`paper.tex:79-81`):
  `chermakDelgadoRatio_eq_inv_index_min_mul_index_max`,
  `chermakDelgadoRatio_eq_chermakDelgadoMax_div_index_sq`,
  `inv_index_center_le_chermakDelgadoRatio`.
- Lemma 2.2 (`paper.tex:131-142`): `chermakDelgadoRatio_le_inv_minFac_sq`,
  `chermakDelgadoRatio_eq_inv_minFac_sq_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19588

section DefinitionAndBasic

/-- The Chermak–Delgado ratio $f(G) = m(G) / \lvert G \rvert^2$ of a finite group $G$. -/
@[expose] noncomputable def chermakDelgadoRatio (G : Type*) [Group G] [Finite G] : ℚ :=
  (Group.maxChermakDelgadoMeasure G : ℚ) / (Nat.card G : ℚ) ^ 2

/-- Definitional expansion of `chermakDelgadoRatio`. -/
theorem chermakDelgadoRatio_def (G : Type*) [Group G] [Finite G] :
    chermakDelgadoRatio G = (Group.maxChermakDelgadoMeasure G : ℚ) / (Nat.card G : ℚ) ^ 2 :=
  rfl

private lemma natCard_pos (G : Type*) [Group G] [Finite G] : 0 < Nat.card G :=
  Nat.card_pos

private lemma natCard_cast_pos (G : Type*) [Group G] [Finite G] : (0 : ℚ) < (Nat.card G : ℚ) := by
  exact_mod_cast Nat.card_pos (α := G)

/-- For every finite group $G$, $0 < f(G)$. -/
theorem chermakDelgadoRatio_pos (G : Type*) [Group G] [Finite G] :
    0 < chermakDelgadoRatio G := by
  rw [chermakDelgadoRatio_def]
  have hm : (0 : ℚ) < (Group.maxChermakDelgadoMeasure G : ℚ) := by
    exact_mod_cast Group.maxChermakDelgadoMeasure_pos G
  have hG : (0 : ℚ) < (Nat.card G : ℚ) ^ 2 := sq_pos_of_pos (natCard_cast_pos G)
  exact div_pos hm hG

/-- For every finite group $G$, $f(G) \le 1$. -/
theorem chermakDelgadoRatio_le_one (G : Type*) [Group G] [Finite G] :
    chermakDelgadoRatio G ≤ 1 := by
  rw [chermakDelgadoRatio_def]
  have hG : (0 : ℚ) < (Nat.card G : ℚ) ^ 2 := sq_pos_of_pos (natCard_cast_pos G)
  rw [div_le_one hG]
  exact_mod_cast Group.maxChermakDelgadoMeasure_le_sq G

/-- For every finite group $G$, $f(G) \in (0, 1]$. -/
theorem chermakDelgadoRatio_mem_Ioc (G : Type*) [Group G] [Finite G] :
    chermakDelgadoRatio G ∈ Set.Ioc (0 : ℚ) 1 :=
  ⟨chermakDelgadoRatio_pos G, chermakDelgadoRatio_le_one G⟩

/-- For a finite group $G$, $f(G) = 1$ if and only if $G$ is abelian. -/
@[simp]
theorem chermakDelgadoRatio_eq_one_iff (G : Type*) [Group G] [Finite G] :
    chermakDelgadoRatio G = 1 ↔ IsMulCommutative G := by
  rw [chermakDelgadoRatio_def]
  have hG : (0 : ℚ) < (Nat.card G : ℚ) ^ 2 := sq_pos_of_pos (natCard_cast_pos G)
  rw [div_eq_one_iff_eq hG.ne']
  norm_cast
  exact Group.maxChermakDelgadoMeasure_eq_sq_iff G

/-- Group isomorphisms preserve `chermakDelgadoRatio`. -/
theorem chermakDelgadoRatio_congr {G G' : Type*} [Group G] [Finite G]
    [Group G'] [Finite G'] (e : G ≃* G') :
    chermakDelgadoRatio G = chermakDelgadoRatio G' := by
  rw [chermakDelgadoRatio_def, chermakDelgadoRatio_def,
    MulEquiv.maxChermakDelgadoMeasure_congr e, Nat.card_congr e.toEquiv]

/-- Equation `(1)` (generalized beyond coprime orders): multiplicativity of $f$ on direct products
of arbitrary finite groups, $f(G_1 \times G_2) = f(G_1) f(G_2)$. -/
@[simp]
theorem chermakDelgadoRatio_prod (G₁ G₂ : Type*) [Group G₁] [Finite G₁]
    [Group G₂] [Finite G₂] :
    chermakDelgadoRatio (G₁ × G₂) = chermakDelgadoRatio G₁ * chermakDelgadoRatio G₂ := by
  rw [chermakDelgadoRatio_def, chermakDelgadoRatio_def, chermakDelgadoRatio_def,
    Group.maxChermakDelgadoMeasure_prod, Nat.card_prod]
  push_cast
  ring

end DefinitionAndBasic

section LatticePropertiesAndIdentities

/-- First Chermak–Delgado bullet (`paper.tex:69`): if $H \in \mathcal{CD}(G)$ then
$C_G(H) \in \mathcal{CD}(G)$. -/
theorem cd_centralizer_mem {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H.IsChermakDelgado) : (Subgroup.centralizer (H : Set G)).IsChermakDelgado :=
  hH.centralizer

/-- First Chermak–Delgado bullet (`paper.tex:69`): if $H \in \mathcal{CD}(G)$ then
$C_G(C_G(H)) = H$. -/
theorem cd_centralizer_centralizer {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H.IsChermakDelgado) :
    Subgroup.centralizer (Subgroup.centralizer (H : Set G) : Set G) = H :=
  hH.centralizer_centralizer

/-- Second Chermak–Delgado bullet (`paper.tex:70`): the Chermak–Delgado subgroup $M(G)$ is
characteristic, abelian, and contains $Z(G)$. -/
theorem cd_min_properties (G : Type*) [Group G] [Finite G] :
    (Group.chermakDelgadoMin G).Characteristic ∧
      IsMulCommutative (Group.chermakDelgadoMin G) ∧
      Subgroup.center G ≤ Group.chermakDelgadoMin G :=
  ⟨Group.instCharacteristicChermakDelgadoMin G,
    Group.instIsMulCommutativeChermakDelgadoMin G,
    Group.center_le_chermakDelgadoMin G⟩

/-- Third Chermak–Delgado bullet (`paper.tex:71`): the maximum subgroup $M$ of
$\mathcal{CD}(G)$ is characteristic and $\mathcal{CD}(M) \cong \mathcal{CD}(G)$ via subgroup
inclusion. -/
theorem cd_max_properties (G : Type*) [Group G] [Finite G] :
    (Group.chermakDelgadoMax G).Characteristic ∧
      Nonempty (ChermakDelgado (Group.chermakDelgadoMax G) ≃o ChermakDelgado G) :=
  ⟨Group.instCharacteristicChermakDelgadoMax G, ⟨ChermakDelgado.chermakDelgadoMaxOrderIso G⟩⟩

/-- Third Chermak–Delgado bullet (`paper.tex:71`), subgroup-set equality: pushing forward
$\mathcal{CD}(M)$ along the subgroup inclusion $M \hookrightarrow G$ yields $\mathcal{CD}(G)$
exactly. -/
theorem cd_max_set_eq (G : Type*) [Group G] [Finite G] :
    Subgroup.map (Group.chermakDelgadoMax G).subtype ''
      {K : Subgroup (Group.chermakDelgadoMax G) | K.IsChermakDelgado} =
      {H : Subgroup G | H.IsChermakDelgado} := by
  ext H
  refine ⟨?_, fun hH ↦ ?_⟩
  · rintro ⟨K, hK, rfl⟩
    exact (Subgroup.isChermakDelgado_map_subtype_chermakDelgadoMax_iff K).mpr hK
  · have hle := Group.le_chermakDelgadoMax hH
    exact ⟨H.subgroupOf (Group.chermakDelgadoMax G),
      (Subgroup.isChermakDelgado_subgroupOf_chermakDelgadoMax_iff hle).mpr hH,
      Subgroup.map_subgroupOf_eq_of_le hle⟩

/-- The index $[G : M]$ divides $[G : M(G)]$, where $M(G)$ and $M$ are the minimum and maximum
subgroups of $\mathcal{CD}(G)$. -/
theorem chermakDelgadoMax_index_dvd_chermakDelgadoMin_index (G : Type*) [Group G] [Finite G] :
    (Group.chermakDelgadoMax G).index ∣ (Group.chermakDelgadoMin G).index :=
  Subgroup.index_dvd_of_le (Group.chermakDelgadoMin_le_chermakDelgadoMax G)

/-- Equation `(2)` a): $f(G) = \frac{1}{[G : M(G)] [G : M]}$. -/
theorem chermakDelgadoRatio_eq_inv_index_min_mul_index_max (G : Type*) [Group G] [Finite G] :
    chermakDelgadoRatio G =
      1 / (((Group.chermakDelgadoMin G).index : ℚ) *
        ((Group.chermakDelgadoMax G).index : ℚ)) := by
  rw [chermakDelgadoRatio_def]
  have hm_eq : Group.maxChermakDelgadoMeasure G =
      Nat.card (Group.chermakDelgadoMin G) * Nat.card (Group.chermakDelgadoMax G) := by
    have hmin := Subgroup.isChermakDelgado_iff.mp (Group.isChermakDelgado_chermakDelgadoMin G)
    rw [← hmin, Subgroup.chermakDelgadoMeasure_def, ← Group.chermakDelgadoMax_eq_centralizer_min]
  have h1 : Nat.card (Group.chermakDelgadoMin G) * (Group.chermakDelgadoMin G).index =
      Nat.card G := Subgroup.card_mul_index (Group.chermakDelgadoMin G)
  have h2 : Nat.card (Group.chermakDelgadoMax G) * (Group.chermakDelgadoMax G).index =
      Nat.card G := Subgroup.card_mul_index (Group.chermakDelgadoMax G)
  have hG_pos : (Nat.card G : ℚ) ≠ 0 := (natCard_cast_pos G).ne'
  have hidx1_pos : ((Group.chermakDelgadoMin G).index : ℚ) ≠ 0 := by
    have : 0 < (Group.chermakDelgadoMin G).index := Subgroup.index_pos
    exact_mod_cast this.ne'
  have hidx2_pos : ((Group.chermakDelgadoMax G).index : ℚ) ≠ 0 := by
    have : 0 < (Group.chermakDelgadoMax G).index := Subgroup.index_pos
    exact_mod_cast this.ne'
  rw [div_eq_div_iff (pow_ne_zero 2 hG_pos) (mul_ne_zero hidx1_pos hidx2_pos)]
  have hnat : Group.maxChermakDelgadoMeasure G *
      ((Group.chermakDelgadoMin G).index * (Group.chermakDelgadoMax G).index) =
      Nat.card G ^ 2 := by
    rw [hm_eq]
    calc Nat.card (Group.chermakDelgadoMin G) * Nat.card (Group.chermakDelgadoMax G) *
          ((Group.chermakDelgadoMin G).index * (Group.chermakDelgadoMax G).index)
        = (Nat.card (Group.chermakDelgadoMin G) * (Group.chermakDelgadoMin G).index) *
          (Nat.card (Group.chermakDelgadoMax G) * (Group.chermakDelgadoMax G).index) := by ring
      _ = Nat.card G * Nat.card G := by rw [h1, h2]
      _ = Nat.card G ^ 2 := (sq _).symm
  have hq : (Group.maxChermakDelgadoMeasure G : ℚ) *
      (((Group.chermakDelgadoMin G).index : ℚ) *
        ((Group.chermakDelgadoMax G).index : ℚ)) = (Nat.card G : ℚ) ^ 2 := by
    exact_mod_cast hnat
  linarith

/-- Equation `(2)` b): $f(G) = \frac{f(M)}{[G : M]^2}$. -/
theorem chermakDelgadoRatio_eq_chermakDelgadoMax_div_index_sq (G : Type*) [Group G] [Finite G] :
    chermakDelgadoRatio G =
      chermakDelgadoRatio (Group.chermakDelgadoMax G) /
        ((Group.chermakDelgadoMax G).index : ℚ) ^ 2 := by
  rw [chermakDelgadoRatio_def, chermakDelgadoRatio_def,
    Group.maxChermakDelgadoMeasure_chermakDelgadoMax]
  have hcard : Nat.card (Group.chermakDelgadoMax G) * (Group.chermakDelgadoMax G).index =
      Nat.card G := Subgroup.card_mul_index (Group.chermakDelgadoMax G)
  have hcard_q : (Nat.card (Group.chermakDelgadoMax G) : ℚ) *
      ((Group.chermakDelgadoMax G).index : ℚ) = (Nat.card G : ℚ) := by
    exact_mod_cast hcard
  rw [div_div, ← mul_pow, hcard_q]

/-- Equation `(2)` c): $f(G) \ge \frac{1}{[G : Z(G)]}$. -/
theorem inv_index_center_le_chermakDelgadoRatio (G : Type*) [Group G] [Finite G] :
    1 / ((Subgroup.center G).index : ℚ) ≤ chermakDelgadoRatio G := by
  rw [chermakDelgadoRatio_def]
  have hcard : Nat.card (Subgroup.center G) * (Subgroup.center G).index = Nat.card G :=
    Subgroup.card_mul_index (Subgroup.center G)
  have hle : Nat.card G * Nat.card (Subgroup.center G) ≤ Group.maxChermakDelgadoMeasure G :=
    Group.natCard_mul_center_le_maxChermakDelgadoMeasure G
  have hidx_pos : (0 : ℚ) < ((Subgroup.center G).index : ℚ) := by
    exact_mod_cast (Subgroup.index_pos (H := Subgroup.center G))
  have hG_pos : (0 : ℚ) < (Nat.card G : ℚ) ^ 2 := sq_pos_of_pos (natCard_cast_pos G)
  rw [div_le_div_iff₀ hidx_pos hG_pos, one_mul]
  have hnat : Nat.card G ^ 2 ≤
      Group.maxChermakDelgadoMeasure G * (Subgroup.center G).index := by
    calc Nat.card G ^ 2
        = Nat.card G * (Nat.card (Subgroup.center G) * (Subgroup.center G).index) := by
          rw [hcard, sq]
      _ = (Nat.card G * Nat.card (Subgroup.center G)) * (Subgroup.center G).index := by ring
      _ ≤ Group.maxChermakDelgadoMeasure G * (Subgroup.center G).index :=
          Nat.mul_le_mul_right _ hle
  exact_mod_cast hnat

/-- For any subgroup $H \le G$, $m_G(H) / \lvert G \rvert^2 \le f(G)$. -/
theorem chermakDelgadoMeasure_div_sq_le_chermakDelgadoRatio {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    (H.chermakDelgadoMeasure : ℚ) / (Nat.card G : ℚ) ^ 2 ≤ chermakDelgadoRatio G := by
  rw [chermakDelgadoRatio_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Group.chermakDelgadoMeasure_le_max H)
    (sq_nonneg _)

/-- For any abelian subgroup $H \le G$, $\frac{1}{[G : H]^2} \le f(G)$. -/
theorem inv_index_sq_le_chermakDelgadoRatio_of_isMulCommutative {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [hH : IsMulCommutative H] :
    1 / (H.index : ℚ) ^ 2 ≤ chermakDelgadoRatio G := by
  have hle_cent : H ≤ Subgroup.centralizer (H : Set G) := fun x hx y hy ↦ by
    have hc := hH.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩
    exact congrArg Subtype.val hc
  have hcard_le : Nat.card H ≤ Nat.card (Subgroup.centralizer (H : Set G)) :=
    Subgroup.card_le_of_le hle_cent
  have hm : Nat.card H ^ 2 ≤ H.chermakDelgadoMeasure := by
    rw [sq, Subgroup.chermakDelgadoMeasure_def]
    exact Nat.mul_le_mul_left _ hcard_le
  have hratio : (Nat.card H : ℚ) ^ 2 / (Nat.card G : ℚ) ^ 2 ≤ chermakDelgadoRatio G :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hm) (sq_nonneg _))
      (chermakDelgadoMeasure_div_sq_le_chermakDelgadoRatio H)
  have hmul : (Nat.card H : ℚ) * (H.index : ℚ) = (Nat.card G : ℚ) := by
    exact_mod_cast Subgroup.card_mul_index H
  have hH_pos : (Nat.card H : ℚ) ≠ 0 := (natCard_cast_pos H).ne'
  have hidx_pos : (H.index : ℚ) ≠ 0 := by
    have : 0 < H.index := Subgroup.index_pos
    exact_mod_cast this.ne'
  have heq : 1 / (H.index : ℚ) ^ 2 = (Nat.card H : ℚ) ^ 2 / (Nat.card G : ℚ) ^ 2 := by
    rw [← hmul, mul_pow, div_mul_eq_div_div]
    field_simp
  rwa [heq]

end LatticePropertiesAndIdentities

section Lemma22

/-- If $G / Z$ is cyclic for a central subgroup $Z \le Z(G)$, then $G$ is abelian. -/
theorem isMulCommutative_of_isCyclic_quotient_le_center {G : Type*} [Group G]
    {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) [Z.Normal] [hcyc : IsCyclic (G ⧸ Z)] :
    IsMulCommutative G := by
  exact ⟨⟨fun a b ↦ by
    obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := G ⧸ Z)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g0
    obtain ⟨m, hm⟩ := hg0 (a : G ⧸ Z)
    obtain ⟨n, hn⟩ := hg0 (b : G ⧸ Z)
    have ha : (g ^ m)⁻¹ * a ∈ Z := QuotientGroup.eq.mp (by
      change (QuotientGroup.mk' Z (g ^ m)) = (a : G ⧸ Z)
      rw [map_zpow]; exact hm)
    have hb : (g ^ n)⁻¹ * b ∈ Z := QuotientGroup.eq.mp (by
      change (QuotientGroup.mk' Z (g ^ n)) = (b : G ⧸ Z)
      rw [map_zpow]; exact hn)
    have ha_eq : a = g ^ m * ((g ^ m)⁻¹ * a) := (mul_inv_cancel_left (g ^ m) a).symm
    have hb_eq : b = g ^ n * ((g ^ n)⁻¹ * b) := (mul_inv_cancel_left (g ^ n) b).symm
    have hza := Subgroup.mem_center_iff.mp (hZ ha)
    have hzb := Subgroup.mem_center_iff.mp (hZ hb)
    calc a * b = (g ^ m * ((g ^ m)⁻¹ * a)) * (g ^ n * ((g ^ n)⁻¹ * b)) := by
            conv_lhs => rw [ha_eq, hb_eq]
      _ = g ^ m * (((g ^ m)⁻¹ * a) * g ^ n) * ((g ^ n)⁻¹ * b) := by group
      _ = g ^ m * (g ^ n * ((g ^ m)⁻¹ * a)) * ((g ^ n)⁻¹ * b) := by rw [hza (g ^ n)]
      _ = (g ^ m * g ^ n) * (((g ^ m)⁻¹ * a) * ((g ^ n)⁻¹ * b)) := by group
      _ = (g ^ n * g ^ m) * (((g ^ n)⁻¹ * b) * ((g ^ m)⁻¹ * a)) := by
          rw [← zpow_add, ← zpow_add, add_comm m n, hza ((g ^ n)⁻¹ * b)]
      _ = g ^ n * (g ^ m * ((g ^ n)⁻¹ * b)) * ((g ^ m)⁻¹ * a) := by group
      _ = g ^ n * (((g ^ n)⁻¹ * b) * g ^ m) * ((g ^ m)⁻¹ * a) := by rw [← hzb (g ^ m)]
      _ = (g ^ n * ((g ^ n)⁻¹ * b)) * (g ^ m * ((g ^ m)⁻¹ * a)) := by group
      _ = b * a := by conv_rhs => rw [ha_eq, hb_eq]⟩⟩

/-- If $H / Z$ is cyclic for subgroups $Z \le H \le G$ with $Z \le Z(G)$, then $H$ is abelian. -/
theorem isMulCommutative_of_center_le_of_isCyclic_quotient {G : Type*} [Group G]
    {H Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) [(Z.subgroupOf H).Normal]
    [IsCyclic (H ⧸ Z.subgroupOf H)] : IsMulCommutative H := by
  have hZ' : Z.subgroupOf H ≤ Subgroup.center H := fun _ hx ↦
    Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ hx) y)
  exact isMulCommutative_of_isCyclic_quotient_le_center hZ'

/-- Any subgroup $H$ of $G$ whose image in $G / Z$ is cyclic (for $Z \le Z(G)$) is abelian. -/
theorem isMulCommutative_comap_of_isCyclic {G : Type*} [Group G]
    {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) [Z.Normal]
    (C : Subgroup (G ⧸ Z)) [hC : IsCyclic C] :
    IsMulCommutative (C.comap (QuotientGroup.mk' Z)) := by
  let H := C.comap (QuotientGroup.mk' Z)
  let φ : H →* C := ((QuotientGroup.mk' Z).comp H.subtype).codRestrict C fun x ↦ x.2
  have hker : φ.ker = Z.subgroupOf H := by
    ext ⟨x, hx⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff x
  have hsurj : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hZ' : Z.subgroupOf H ≤ Subgroup.center H := fun _ hx ↦
    Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ hx) y)
  have : (Z.subgroupOf H).Normal := Subgroup.normal_of_le_center hZ'
  have hiso : (H ⧸ Z.subgroupOf H) ≃* C :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  have : IsCyclic (H ⧸ Z.subgroupOf H) := isCyclic_of_surjective hiso.symm hiso.symm.surjective
  exact isMulCommutative_of_center_le_of_isCyclic_quotient hZ

/-- A subgroup $H$ with prime index $[G : H] = p$ where $G$ is non-abelian and $H$ is abelian
satisfies $C_G(H) = H$. -/
theorem centralizer_eq_self_of_isMulCommutative_of_prime_index {G : Type*} [Group G]
    {H : Subgroup G} [hH : IsMulCommutative H] (hidx : H.index.Prime)
    (hnc : ¬ IsMulCommutative G) : Subgroup.centralizer (H : Set G) = H := by
  have hle : H ≤ Subgroup.centralizer (H : Set G) := fun x hx y hy ↦
    congrArg Subtype.val (hH.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
  have hne : Subgroup.centralizer (H : Set G) ≠ ⊤ := by
    intro htop
    have hHZ : H ≤ Subgroup.center G := fun x hx ↦
      Subgroup.mem_center_iff.mpr fun g ↦ (htop.ge (Subgroup.mem_top g) x hx).symm
    have hq_card_dvd : Nat.card (G ⧸ Subgroup.center G) ∣ H.index := by
      rw [Subgroup.index_eq_card]
      exact Subgroup.index_dvd_of_le hHZ
    have hq_ne : Nat.card (G ⧸ Subgroup.center G) ≠ 1 := by
      intro h1
      have : Subsingleton (G ⧸ Subgroup.center G) := (Nat.card_eq_one_iff_unique.mp h1).1
      exact hnc (isMulCommutative_of_isCyclic_quotient_le_center (le_refl _))
    have hq_eq : Nat.card (G ⧸ Subgroup.center G) = H.index :=
      (Nat.dvd_prime hidx).mp hq_card_dvd |>.resolve_left hq_ne
    have : Fact (Nat.card (G ⧸ Subgroup.center G)).Prime := ⟨hq_eq ▸ hidx⟩
    have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card rfl
    exact hnc (isMulCommutative_of_isCyclic_quotient_le_center (le_refl _))
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq.symm
  · exact absurd ((Subgroup.isCoatom_of_index_prime hidx).2 _ hlt) hne

private lemma exists_self_centralizing_of_quotient_center_card_prime_sq {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) (hnc : ¬ IsMulCommutative G)
    (hQ_card : Nat.card (G ⧸ Subgroup.center G) = p ^ 2) :
    ∃ H : Subgroup G, H.index = p ∧ Subgroup.centralizer (H : Set G) = H := by
  have : Fintype (G ⧸ Subgroup.center G) := Fintype.ofFinite _
  have hp_dvd_Q : p ∣ Fintype.card (G ⧸ Subgroup.center G) := by
    rw [← Nat.card_eq_fintype_card, hQ_card, sq]
    exact dvd_mul_right p p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨xbar, hxbar_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_Q
  let C : Subgroup (G ⧸ Subgroup.center G) := Subgroup.zpowers xbar
  have hC_card : Nat.card C = p := by rw [Nat.card_zpowers, hxbar_ord]
  have hC_idx : C.index = p := by
    have hmul := Subgroup.card_mul_index C
    rw [hC_card, hQ_card, sq] at hmul
    exact Nat.mul_left_cancel hp.pos hmul
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hH_idx : (C.comap π).index = p := by
    rw [Subgroup.index_comap_of_surjective C (QuotientGroup.mk'_surjective _), hC_idx]
  have : IsMulCommutative (C.comap π) := isMulCommutative_comap_of_isCyclic (le_refl _) C
  exact ⟨C.comap π, hH_idx,
    centralizer_eq_self_of_isMulCommutative_of_prime_index (hH_idx ▸ hp) hnc⟩

/-- **Lemma 2.2** (`paper.tex:131-136`, inequality): for any finite non-abelian group $G$,
$f(G) \le \frac{1}{p^2}$, where $p = \mathrm{minFac}(\lvert G \rvert)$ is the smallest prime
divisor of $\lvert G \rvert$. -/
theorem chermakDelgadoRatio_le_inv_minFac_sq {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) :
    chermakDelgadoRatio G ≤ 1 / ((Nat.card G).minFac : ℚ) ^ 2 := by
  have hnt : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hnc inferInstance
  have h1 : 1 < Nat.card G := Finite.one_lt_card
  have hp : (Nat.card G).minFac.Prime := Nat.minFac_prime h1.ne'
  set p := (Nat.card G).minFac
  set L := Group.chermakDelgadoMin G
  set M := Group.chermakDelgadoMax G
  have hLM_dvd : M.index ∣ L.index := chermakDelgadoMax_index_dvd_chermakDelgadoMin_index G
  have hM_dvd : M.index ∣ Nat.card G := M.index_dvd_card
  have hL_dvd : L.index ∣ Nat.card G := L.index_dvd_card
  have hprod_ge : p ^ 2 ≤ L.index * M.index := by
    by_cases hM : M = ⊤
    · have hL_eq : L = Subgroup.center G := by
        rw [show L = Group.chermakDelgadoMin G from rfl,
          Group.chermakDelgadoMin_eq_centralizer_max,
          show Group.chermakDelgadoMax G = M from rfl, hM, Subgroup.coe_top,
          Subgroup.centralizer_univ]
      have hidx_M : M.index = 1 := by rw [hM, Subgroup.index_top]
      have hL_ne : L.index ≠ 1 := by
        intro h1'
        have htop := Subgroup.index_eq_one.mp h1'
        have hcomm : IsMulCommutative L := Group.instIsMulCommutativeChermakDelgadoMin G
        rw [htop] at hcomm
        exact hnc ⟨⟨fun a b ↦
          congrArg Subtype.val (hcomm.is_comm.comm ⟨a, trivial⟩ ⟨b, trivial⟩)⟩⟩
      have hL_not_prime : ¬ L.index.Prime := by
        intro hpr
        have hcard : Nat.card (G ⧸ Subgroup.center G) = L.index := by
          rw [← hL_eq, Subgroup.index_eq_card]
        have : Fact (Nat.card (G ⧸ Subgroup.center G)).Prime := ⟨hcard ▸ hpr⟩
        have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card rfl
        exact hnc (isMulCommutative_of_isCyclic_quotient_le_center (le_refl _))
      have hq1_lt : 1 < L.index :=
        Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Subgroup.index_pos.ne', hL_ne⟩
      set q := L.index.minFac
      have hq_prime : q.Prime := Nat.minFac_prime hL_ne
      have hq_dvd_L : q ∣ L.index := Nat.minFac_dvd L.index
      have hq_ge : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le (hq_dvd_L.trans hL_dvd)
      obtain ⟨k, hk⟩ := hq_dvd_L
      have hk_gt : 1 < k := by
        by_contra hk1
        have hk0 : k ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hk; exact Subgroup.index_pos.ne' hk
        have hk_eq : k = 1 := by omega
        rw [hk_eq, mul_one] at hk
        exact hL_not_prime (hk ▸ hq_prime)
      set r := k.minFac
      have hr_prime : r.Prime := Nat.minFac_prime hk_gt.ne'
      have hr_dvd_L : r ∣ L.index := (Nat.minFac_dvd k).trans ⟨q, by rw [hk, mul_comm]⟩
      have hr_ge : p ≤ r := Nat.minFac_le_of_dvd hr_prime.two_le (hr_dvd_L.trans hL_dvd)
      have hqr_le : q * r ≤ L.index := by
        rw [hk]
        exact Nat.mul_le_mul_left q (Nat.le_of_dvd (by omega) (Nat.minFac_dvd k))
      rw [hidx_M, mul_one, sq]
      exact le_trans (Nat.mul_le_mul hq_ge hr_ge) hqr_le
    · have hM_ne : M.index ≠ 1 := fun h1' ↦ hM (Subgroup.index_eq_one.mp h1')
      have hM_gt : 1 < M.index :=
        Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Subgroup.index_pos.ne', hM_ne⟩
      have hM_ge : p ≤ M.index :=
        Nat.minFac_le_of_dvd hM_gt M.index_dvd_card
      have hL_ge : p ≤ L.index := le_trans hM_ge (Nat.le_of_dvd Subgroup.index_pos hLM_dvd)
      rw [sq]
      exact Nat.mul_le_mul hL_ge hM_ge
  rw [chermakDelgadoRatio_eq_inv_index_min_mul_index_max]
  have hp2_pos : (0 : ℚ) < (p : ℚ) ^ 2 := sq_pos_of_pos (by exact_mod_cast hp.pos)
  exact one_div_le_one_div_of_le hp2_pos (by exact_mod_cast hprod_ge)

/-- **Lemma 2.2** (`paper.tex:131-136`, equality characterization): for a finite non-abelian
group $G$ with smallest prime divisor $p = \mathrm{minFac}(\lvert G \rvert)$,
$f(G) = \frac{1}{p^2}$ if and only if $G$ has a self-centralizing subgroup of index $p$. -/
theorem chermakDelgadoRatio_eq_inv_minFac_sq_iff {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) :
    chermakDelgadoRatio G = 1 / ((Nat.card G).minFac : ℚ) ^ 2 ↔
      ∃ H : Subgroup G, H.index = (Nat.card G).minFac ∧
        Subgroup.centralizer (H : Set G) = H := by
  have hnt : Nontrivial G := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hnc inferInstance
  have h1 : 1 < Nat.card G := Finite.one_lt_card
  have hp : (Nat.card G).minFac.Prime := Nat.minFac_prime h1.ne'
  set p := (Nat.card G).minFac
  constructor
  · intro heq
    rw [chermakDelgadoRatio_eq_inv_index_min_mul_index_max] at heq
    set L := Group.chermakDelgadoMin G
    set M := Group.chermakDelgadoMax G
    have hprod_eq : L.index * M.index = p ^ 2 := by
      rw [one_div, one_div, inv_inj] at heq
      exact_mod_cast heq
    by_cases hM : M = ⊤
    · have hL_eq : L = Subgroup.center G := by
        rw [show L = Group.chermakDelgadoMin G from rfl,
          Group.chermakDelgadoMin_eq_centralizer_max,
          show Group.chermakDelgadoMax G = M from rfl, hM, Subgroup.coe_top,
          Subgroup.centralizer_univ]
      have hidx_M : M.index = 1 := by rw [hM, Subgroup.index_top]
      rw [hidx_M, mul_one] at hprod_eq
      have hQ_card : Nat.card (G ⧸ Subgroup.center G) = p ^ 2 := by
        rw [← Subgroup.index_eq_card, ← hL_eq, hprod_eq]
      exact exists_self_centralizing_of_quotient_center_card_prime_sq hp hnc hQ_card
    · have hM_ne : M.index ≠ 1 := fun h1' ↦ hM (Subgroup.index_eq_one.mp h1')
      have hM_gt : 1 < M.index :=
        Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Subgroup.index_pos.ne', hM_ne⟩
      have hM_ge : p ≤ M.index := Nat.minFac_le_of_dvd hM_gt M.index_dvd_card
      have hLM_dvd : M.index ∣ L.index := chermakDelgadoMax_index_dvd_chermakDelgadoMin_index G
      have hML_le : M.index ≤ L.index := Nat.le_of_dvd Subgroup.index_pos hLM_dvd
      have hM_eq : M.index = p := by nlinarith
      have hL_eq : L.index = p := by nlinarith
      have hLM_eq : L = M := Subgroup.eq_of_le_of_card_ge
        (Group.chermakDelgadoMin_le_chermakDelgadoMax G) (by
          have h1' := Subgroup.card_mul_index L
          have h2' := Subgroup.card_mul_index M
          rw [hL_eq] at h1'
          rw [hM_eq] at h2'
          have hcard_eq : Nat.card L = Nat.card M :=
            Nat.mul_right_cancel hp.pos (h1'.trans h2'.symm)
          exact hcard_eq.ge)
      refine ⟨M, hM_eq, ?_⟩
      conv_rhs => rw [← hLM_eq]
      exact (Group.chermakDelgadoMin_eq_centralizer_max G).symm
  · rintro ⟨H, hH_idx, hH_cent⟩
    refine le_antisymm (chermakDelgadoRatio_le_inv_minFac_sq hnc) ?_
    have hm_eq : H.chermakDelgadoMeasure = Nat.card H ^ 2 := by
      rw [Subgroup.chermakDelgadoMeasure_def, hH_cent, sq]
    have hmul : (Nat.card H : ℚ) * (p : ℚ) = (Nat.card G : ℚ) := by
      have := Subgroup.card_mul_index H
      rw [hH_idx] at this
      exact_mod_cast this
    have hratio : 1 / (p : ℚ) ^ 2 = (H.chermakDelgadoMeasure : ℚ) / (Nat.card G : ℚ) ^ 2 := by
      rw [hm_eq, ← hmul]
      have hH_pos : (Nat.card H : ℚ) ≠ 0 := (natCard_cast_pos H).ne'
      have hp_pos : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
      push_cast
      field_simp
    rw [hratio]
    exact chermakDelgadoMeasure_div_sq_le_chermakDelgadoRatio H

end Lemma22

end Papers.arxiv_2607_19588
