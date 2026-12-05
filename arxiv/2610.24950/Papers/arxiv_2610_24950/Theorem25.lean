module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "On the strong
   domination relation of order sequences for some group extensions", arXiv:2610.24950v1,
   https://arxiv.org/abs/2610.24950v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderType
public import PaperLib.GroupTheory.Order.OrderSequence
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Papers.arxiv_2610_24950.ExtraspecialTwo

/-!
# Theorem 2.5: Non-Domination of Order Sequences for
$Q_8 \circ (Q_8 \circ D_8^{\circ (n-2)}) \rtimes C_3$

This module formalizes Theorem 2.5(i)–(iii) and the small-group table ($n = 2, 3, 4$) from
Section 2 of Mihai-Silviu Lazorec, *On the strong domination relation of order sequences for some
group extensions* (`arXiv:2610.24950`), all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_24950.Theorem25G`,
  `Papers.arxiv_2610_24950.isExtraspecialPGroup_theorem25G`,
  `Papers.arxiv_2610_24950.natCard_theorem25G`,
  `Papers.arxiv_2610_24950.nonempty_mulEquiv_theorem25G_d8CentralPow`.
* `Papers.arxiv_2610_24950.q8RotAut`: the order-$3$ automorphism of $Q_8$ cycling
  $i \mapsto j \mapsto k \mapsto i$.
* `Papers.arxiv_2610_24950.theorem25Aut`, `Papers.arxiv_2610_24950.theorem25_i`,
  `Papers.arxiv_2610_24950.theorem25Action`, `Papers.arxiv_2610_24950.theorem25_ii`,
  `Papers.arxiv_2610_24950.Theorem25K`.
* `Papers.arxiv_2610_24950.theorem25_iii`: exact order types and order sequences of
  $G \times C_3$ and $K = G \rtimes_\varphi C_3$, together with failure of domination and strong
  domination in both directions.
* `Papers.arxiv_2610_24950.theorem25_table_n2`, `Papers.arxiv_2610_24950.theorem25_table_n3`,
  `Papers.arxiv_2610_24950.theorem25_table_n4`: concrete evaluations for $n = 2, 3, 4$.

## Source correspondence

* `arXiv:2610.24950`
  `On_the_strong_domination_relation_of_order_sequences_for_some_group_extensions.tex`:
  * Section 2, Theorem 2.5(i)–(iii) (lines 101–142): `Theorem25G`, `q8RotAut`, `theorem25Aut`,
    `theorem25_i`, `theorem25Action`, `theorem25_ii`, `Theorem25K`, `theorem25_iii`.
  * Section 2, numerical table for $n = 2, 3, 4$ (lines 143–156): `theorem25_table_n2`,
    `theorem25_table_n3`, `theorem25_table_n4`.
-/

@[expose] public section
namespace Papers.arxiv_2610_24950
section CentralProductStructure

private noncomputable def cpIso {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG₁ : IsExtraspecialPGroup 2 G₁) (hG₂ : IsExtraspecialPGroup 2 G₂) :
    ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂) :=
  centerIsoTwo hG₁ hG₂

private abbrev CP2 {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG₁ : IsExtraspecialPGroup 2 G₁) (hG₂ : IsExtraspecialPGroup 2 G₂) : Type _ :=
  Group.CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂))
    (cpIso hG₁ hG₂)

private noncomputable abbrev cpMk {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG₁ : IsExtraspecialPGroup 2 G₁) (hG₂ : IsExtraspecialPGroup 2 G₂) :
    G₁ × G₂ →* CP2 hG₁ hG₂ :=
  Group.CentralProduct.mkHom (le_refl _) (le_refl _) (cpIso hG₁ hG₂)

private noncomputable abbrev cpInl {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG₁ : IsExtraspecialPGroup 2 G₁) (hG₂ : IsExtraspecialPGroup 2 G₂) :
    G₁ →* CP2 hG₁ hG₂ :=
  Group.CentralProduct.inl (le_refl _) (le_refl _) (cpIso hG₁ hG₂)

private noncomputable abbrev cpInr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG₁ : IsExtraspecialPGroup 2 G₁) (hG₂ : IsExtraspecialPGroup 2 G₂) :
    G₂ →* CP2 hG₁ hG₂ :=
  Group.CentralProduct.inr (le_refl _) (le_refl _) (cpIso hG₁ hG₂)

private lemma cpInl_centerInvolution {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂]
    (hG₁ : IsExtraspecialPGroup 2 G₁) (hG₂ : IsExtraspecialPGroup 2 G₂) :
    cpInl hG₁ hG₂ (centerInvolution hG₁ : G₁) =
      (centerInvolution (Group.CentralProduct.isExtraspecialPGroup hG₁ hG₂ (cpIso hG₁ hG₂)) :
        CP2 hG₁ hG₂) := by
  have := two_prime
  let hP := Group.CentralProduct.isExtraspecialPGroup hG₁ hG₂ (cpIso hG₁ hG₂)
  have hmem : cpInl hG₁ hG₂ (centerInvolution hG₁ : G₁) ∈ Subgroup.center (CP2 hG₁ hG₂) := by
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨⟨x, y⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective _ _ (cpIso hG₁ hG₂) q
    rw [show cpMk hG₁ hG₂ (x, y) = cpInl hG₁ hG₂ x * cpInr hG₁ hG₂ y by
      rw [Group.CentralProduct.inl_apply, Group.CentralProduct.inr_apply, ← map_mul,
        Prod.mk_mul_mk, mul_one, one_mul]]
    exact ((Commute.map (Subgroup.mem_center_iff.mp (centerInvolution hG₁).2 x)
      (cpInl hG₁ hG₂)).mul_left
      (Group.CentralProduct.commute_inl_inr _ _ (cpIso hG₁ hG₂) _ y).symm).eq
  have hne : cpInl hG₁ hG₂ (centerInvolution hG₁ : G₁) ≠ 1 := fun h ↦
    centerInvolution_ne_one hG₁ (Subtype.ext
      ((injective_iff_map_eq_one (cpInl hG₁ hG₂)).mp
        (Group.CentralProduct.inl_injective _ _ (cpIso hG₁ hG₂)) _ h))
  exact congrArg Subtype.val
    ((center_eq_one_or_involution hP ⟨_, hmem⟩).resolve_left fun h ↦
      hne (congrArg Subtype.val h))

private lemma cpInr_centerInvolution {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂]
    (hG₁ : IsExtraspecialPGroup 2 G₁) (hG₂ : IsExtraspecialPGroup 2 G₂) :
    cpInr hG₁ hG₂ (centerInvolution hG₂ : G₂) =
      (centerInvolution (Group.CentralProduct.isExtraspecialPGroup hG₁ hG₂ (cpIso hG₁ hG₂)) :
        CP2 hG₁ hG₂) := by
  have hθ : cpIso hG₁ hG₂ (centerInvolution hG₁) = centerInvolution hG₂ :=
    centerIsoTwo_apply_of_ne_one hG₁ hG₂
      (centerInvolution_ne_one hG₁) (centerInvolution_ne_one hG₂)
  have h := Group.CentralProduct.inl_coe_eq_inr_theta (le_refl _) (le_refl _)
    (cpIso hG₁ hG₂) (centerInvolution hG₁)
  rw [hθ] at h
  exact h.symm.trans (cpInl_centerInvolution hG₁ hG₂)

private lemma cpPairLift_exists {A B H : Type*} [Group A] [Group B] [Group H]
    (hA : IsExtraspecialPGroup 2 A) (hB : IsExtraspecialPGroup 2 B)
    (α : A →* H) (β : B →* H) (hcomm : ∀ a b, Commute (α a) (β b))
    (hcenter : α (centerInvolution hA : A) = β (centerInvolution hB : B)) :
    ∃ Φ : CP2 hA hB →* H, ∀ a b, Φ (cpMk hA hB (a, b)) = α a * β b := by
  let ψ : A × B →* H :=
    { toFun := fun p ↦ α p.1 * β p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        calc (α p.1 * α q.1) * (β p.2 * β q.2)
            = α p.1 * ((α q.1 * β p.2) * β q.2) := by simp only [mul_assoc]
          _ = α p.1 * ((β p.2 * α q.1) * β q.2) := by rw [(hcomm q.1 p.2).eq]
          _ = (α p.1 * β p.2) * (α q.1 * β q.2) := by simp only [mul_assoc] }
  have hker : Subgroup.centralProductDiag (le_refl (Subgroup.center A))
      (le_refl (Subgroup.center B)) (cpIso hA hB) ≤ ψ.ker := by
    intro x hx
    rw [Subgroup.mem_centralProductDiag_iff] at hx
    obtain ⟨z, rfl⟩ := hx
    rw [MonoidHom.mem_ker]
    rcases center_eq_one_or_involution hA z with rfl | rfl
    · simp [ψ]
    · have hθ : cpIso hA hB (centerInvolution hA) = centerInvolution hB :=
        centerIsoTwo_apply_of_ne_one hA hB
          (centerInvolution_ne_one hA) (centerInvolution_ne_one hB)
      have hsq : (centerInvolution hB : B) * (centerInvolution hB : B) = 1 := by
        rw [← sq]; exact congrArg Subtype.val (centerInvolution_sq hB)
      change α (centerInvolution hA : A) * β ((cpIso hA hB (centerInvolution hA) : B))⁻¹ = 1
      rw [hθ, map_inv, ← hcenter, mul_inv_cancel]
  refine ⟨QuotientGroup.lift _ ψ hker, fun a b ↦ ?_⟩
  have hmk : cpMk hA hB (a, b) = ((a, b) : (A × B) ⧸ _) :=
    DFunLike.congr_fun (Group.CentralProduct.mkHom_def _ _ (cpIso hA hB)) (a, b)
  rw [hmk]
  exact QuotientGroup.lift_mk' (HN := hker) (g := (a, b))

private theorem nonempty_mulEquiv_cp2_congr {A₁ A₂ B₁ B₂ : Type*}
    [Group A₁] [Group A₂] [Group B₁] [Group B₂] [Finite A₁] [Finite A₂] [Finite B₁] [Finite B₂]
    (hA₁ : IsExtraspecialPGroup 2 A₁) (hA₂ : IsExtraspecialPGroup 2 A₂)
    (hB₁ : IsExtraspecialPGroup 2 B₁) (hB₂ : IsExtraspecialPGroup 2 B₂)
    (eA : A₁ ≃* A₂) (eB : B₁ ≃* B₂) :
    Nonempty (CP2 hA₁ hB₁ ≃* CP2 hA₂ hB₂) := by
  classical
  have := two_prime
  let hP₂ := Group.CentralProduct.isExtraspecialPGroup hA₂ hB₂ (cpIso hA₂ hB₂)
  let α : A₁ →* CP2 hA₂ hB₂ := (cpInl hA₂ hB₂).comp eA.toMonoidHom
  let β : B₁ →* CP2 hA₂ hB₂ := (cpInr hA₂ hB₂).comp eB.toMonoidHom
  have hcenter : α (centerInvolution hA₁ : A₁) = β (centerInvolution hB₁ : B₁) := by
    have hA_map : eA (centerInvolution hA₁ : A₁) = (centerInvolution hA₂ : A₂) := by
      have hmem : eA (centerInvolution hA₁ : A₁) ∈ Subgroup.center A₂ := by
        rw [Subgroup.mem_center_iff]; intro y
        calc y * eA (centerInvolution hA₁ : A₁)
            = eA (eA.symm y * (centerInvolution hA₁ : A₁)) := by simp
          _ = eA ((centerInvolution hA₁ : A₁) * eA.symm y) := by
                rw [Subgroup.mem_center_iff.mp (centerInvolution hA₁).2]
          _ = eA (centerInvolution hA₁ : A₁) * y := by simp
      have hne : eA (centerInvolution hA₁ : A₁) ≠ 1 := fun h ↦
        centerInvolution_ne_one hA₁ (Subtype.ext (eA.injective (h.trans (map_one eA).symm)))
      exact congrArg Subtype.val
        ((center_eq_one_or_involution hA₂ ⟨_, hmem⟩).resolve_left fun h ↦
          hne (congrArg Subtype.val h))
    have hB_map : eB (centerInvolution hB₁ : B₁) = (centerInvolution hB₂ : B₂) := by
      have hmem : eB (centerInvolution hB₁ : B₁) ∈ Subgroup.center B₂ := by
        rw [Subgroup.mem_center_iff]; intro y
        calc y * eB (centerInvolution hB₁ : B₁)
            = eB (eB.symm y * (centerInvolution hB₁ : B₁)) := by simp
          _ = eB ((centerInvolution hB₁ : B₁) * eB.symm y) := by
                rw [Subgroup.mem_center_iff.mp (centerInvolution hB₁).2]
          _ = eB (centerInvolution hB₁ : B₁) * y := by simp
      have hne : eB (centerInvolution hB₁ : B₁) ≠ 1 := fun h ↦
        centerInvolution_ne_one hB₁ (Subtype.ext (eB.injective (h.trans (map_one eB).symm)))
      exact congrArg Subtype.val
        ((center_eq_one_or_involution hB₂ ⟨_, hmem⟩).resolve_left fun h ↦
          hne (congrArg Subtype.val h))
    dsimp [α, β]
    rw [hA_map, hB_map, cpInl_centerInvolution, cpInr_centerInvolution]
  obtain ⟨Φ, hΦ⟩ := cpPairLift_exists hA₁ hB₁ α β
    (fun a b ↦ Group.CentralProduct.commute_inl_inr _ _ (cpIso hA₂ hB₂) (eA a) (eB b)) hcenter
  have hsurj : Function.Surjective Φ := by
    intro q
    obtain ⟨⟨x, y⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective _ _ (cpIso hA₂ hB₂) q
    refine ⟨cpMk hA₁ hB₁ (eA.symm x, eB.symm y), ?_⟩
    rw [hΦ]
    dsimp [α, β]
    simp only [eA.apply_symm_apply, eB.apply_symm_apply]
    rw [Group.CentralProduct.inl_apply, Group.CentralProduct.inr_apply, ← map_mul,
      Prod.mk_mul_mk, mul_one, one_mul]
  have hcard : Nat.card (CP2 hA₁ hB₁) = Nat.card (CP2 hA₂ hB₂) := by
    rw [Group.CentralProduct.natCard_of_isExtraspecialPGroup hA₁ _,
      Group.CentralProduct.natCard_of_isExtraspecialPGroup hA₂ _,
      Nat.card_congr eA.toEquiv, Nat.card_congr eB.toEquiv]
  let _ := Fintype.ofFinite (CP2 hA₁ hB₁)
  let _ := Fintype.ofFinite (CP2 hA₂ hB₂)
  exact ⟨MulEquiv.ofBijective Φ ((Fintype.bijective_iff_surjective_and_card Φ).mpr
    ⟨hsurj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩)⟩

private theorem nonempty_mulEquiv_cp2_assoc {X Y Z : Type*} [Group X] [Group Y] [Group Z]
    [Finite X] [Finite Y] [Finite Z]
    (hX : IsExtraspecialPGroup 2 X) (hY : IsExtraspecialPGroup 2 Y)
    (hZ : IsExtraspecialPGroup 2 Z) :
    Nonempty (CP2 (Group.CentralProduct.isExtraspecialPGroup hX hY (cpIso hX hY)) hZ ≃*
      CP2 hX (Group.CentralProduct.isExtraspecialPGroup hY hZ (cpIso hY hZ))) := by
  classical
  have := two_prime
  let hXY := Group.CentralProduct.isExtraspecialPGroup hX hY (cpIso hX hY)
  let hYZ := Group.CentralProduct.isExtraspecialPGroup hY hZ (cpIso hY hZ)
  let PR := CP2 hX hYZ
  let α : X →* PR := cpInl hX hYZ
  let β : Y →* PR := (cpInr hX hYZ).comp (cpInl hY hZ)
  let γ : Z →* PR := (cpInr hX hYZ).comp (cpInr hY hZ)
  have hcenterXY : α (centerInvolution hX : X) = β (centerInvolution hY : Y) := by
    dsimp [α, β]
    rw [cpInl_centerInvolution hX hYZ, ← cpInr_centerInvolution hX hYZ,
      cpInl_centerInvolution hY hZ]
  obtain ⟨ψXY, hψXY⟩ := cpPairLift_exists hX hY α β
    (fun x y ↦ Group.CentralProduct.commute_inl_inr _ _ (cpIso hX hYZ) x (cpInl hY hZ y)) hcenterXY
  have hcomm_ψγ : ∀ (w : CP2 hX hY) (z : Z), Commute (ψXY w) (γ z) := by
    intro w z
    obtain ⟨⟨x, y⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective _ _ (cpIso hX hY) w
    rw [hψXY]
    exact (Group.CentralProduct.commute_inl_inr _ _ (cpIso hX hYZ) x (cpInr hY hZ z)).mul_left
      ((Group.CentralProduct.commute_inl_inr _ _ (cpIso hY hZ) y z).map (cpInr hX hYZ))
  have hcenter_ψγ : ψXY (centerInvolution hXY : CP2 hX hY) = γ (centerInvolution hZ : Z) := by
    have hcXY : (centerInvolution hXY : CP2 hX hY) = cpMk hX hY (centerInvolution hX, 1) := by
      rw [← cpInl_centerInvolution hX hY, Group.CentralProduct.inl_apply]
    rw [hcXY, hψXY, map_one, mul_one, hcenterXY]
    dsimp [β, γ]
    rw [cpInl_centerInvolution hY hZ, cpInr_centerInvolution hY hZ]
  obtain ⟨Φ, hΦ⟩ := cpPairLift_exists hXY hZ ψXY γ hcomm_ψγ hcenter_ψγ
  have hsurj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top]
    have hinlX : (cpInl hX hYZ).range ≤ Φ.range := by
      rintro _ ⟨x, rfl⟩
      refine ⟨cpMk hXY hZ (cpMk hX hY (x, 1), 1), ?_⟩
      rw [hΦ, hψXY, map_one, map_one, mul_one, mul_one]
    have hinrYZ : (cpInr hX hYZ).range ≤ Φ.range := by
      rintro _ ⟨u, rfl⟩
      obtain ⟨⟨y, z⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective _ _ (cpIso hY hZ) u
      refine ⟨cpMk hXY hZ (cpMk hX hY (1, y), z), ?_⟩
      rw [hΦ, hψXY, map_one, one_mul]
      dsimp [β, γ]
      rw [← map_mul]
      congr 1
      rw [Group.CentralProduct.inl_apply, Group.CentralProduct.inr_apply, ← map_mul,
        Prod.mk_mul_mk, mul_one, one_mul]
    rw [eq_top_iff, ← Group.CentralProduct.inl_range_sup_inr_range_eq_top (le_refl _) (le_refl _) _]
    exact sup_le hinlX hinrYZ
  have hcard : Nat.card (CP2 hXY hZ) = Nat.card PR := by
    have h2Y : 2 ∣ Nat.card Y := by
      rw [← center_natCard_eq_two hY]
      exact Subgroup.card_subgroup_dvd_card (Subgroup.center Y)
    obtain ⟨k, hk⟩ := h2Y
    rw [Group.CentralProduct.natCard_of_isExtraspecialPGroup hXY _,
      Group.CentralProduct.natCard_of_isExtraspecialPGroup hX _,
      Group.CentralProduct.natCard_of_isExtraspecialPGroup hX _,
      Group.CentralProduct.natCard_of_isExtraspecialPGroup hY _, hk,
      show Nat.card X * (2 * k) = 2 * (Nat.card X * k) by ring,
      show (2 * k) * Nat.card Z = 2 * (k * Nat.card Z) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), mul_assoc]
  let _ := Fintype.ofFinite (CP2 hXY hZ)
  let _ := Fintype.ofFinite PR
  exact ⟨MulEquiv.ofBijective Φ ((Fintype.bijective_iff_surjective_and_card Φ).mpr
    ⟨hsurj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩)⟩

/-- Canonical isomorphism identifying the order-$2$ centers of $A = Q_8$ and
$B = Q_8 \circ D_8^{\circ (n-2)}$ for $n \ge 2$. -/
noncomputable def theorem25CenterIso (n : ℕ) (hn : 2 ≤ n) :
    ↥(Subgroup.center (QuaternionGroup 2)) ≃* ↥(Subgroup.center (Q8D8CentralPow (n - 1))) :=
  centerIsoTwo isExtraspecialPGroup_two_quaternionGroup_two
    (isExtraspecialPGroup_q8D8CentralPow (by omega))

/-- The extraspecial $2$-group $G = A \circ B \cong Q_8 \circ (Q_8 \circ D_8^{\circ (n-2)})$
of order $2^{2n+1}$ ($n \ge 2$) in Theorem 2.5. -/
noncomputable def Theorem25G (n : ℕ) (hn : 2 ≤ n) : Type :=
  Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (Q8D8CentralPow (n - 1)))) (theorem25CenterIso n hn)

/-- Canonical group instance on `Theorem25G n hn`. -/
noncomputable instance instGroupTheorem25G (n : ℕ) (hn : 2 ≤ n) : Group (Theorem25G n hn) :=
  Group.CentralProduct.instGroup _ _ _

/-- Canonical finiteness instance on `Theorem25G n hn`. -/
instance instFiniteTheorem25G (n : ℕ) (hn : 2 ≤ n) : Finite (Theorem25G n hn) :=
  Group.CentralProduct.instFinite _ _ _

/-- Quotient homomorphism $Q_8 \times (Q_8 \circ D_8^{\circ (n-2)}) \to^* \mathrm{Theorem25G}$. -/
noncomputable def theorem25MkHom (n : ℕ) (hn : 2 ≤ n) :
    QuaternionGroup 2 × Q8D8CentralPow (n - 1) →* Theorem25G n hn :=
  Group.CentralProduct.mkHom (le_refl _) (le_refl _) (theorem25CenterIso n hn)

/-- Left factor embedding $Q_8 \to^* \mathrm{Theorem25G}$. -/
noncomputable def theorem25Inl (n : ℕ) (hn : 2 ≤ n) :
    QuaternionGroup 2 →* Theorem25G n hn :=
  Group.CentralProduct.inl (le_refl _) (le_refl _) (theorem25CenterIso n hn)

/-- Right factor embedding $Q_8 \circ D_8^{\circ (n-2)} \to^* \mathrm{Theorem25G}$. -/
noncomputable def theorem25Inr (n : ℕ) (hn : 2 ≤ n) :
    Q8D8CentralPow (n - 1) →* Theorem25G n hn :=
  Group.CentralProduct.inr (le_refl _) (le_refl _) (theorem25CenterIso n hn)

/-- For every $n \ge 2$, `Theorem25G n hn` is an extraspecial $2$-group. -/
theorem isExtraspecialPGroup_theorem25G (n : ℕ) (hn : 2 ≤ n) :
    IsExtraspecialPGroup 2 (Theorem25G n hn) :=
  have := two_prime
  Group.CentralProduct.isExtraspecialPGroup isExtraspecialPGroup_two_quaternionGroup_two
    (isExtraspecialPGroup_q8D8CentralPow (by omega)) (theorem25CenterIso n hn)

/-- For every $n \ge 2$, $|\mathrm{Theorem25G}\ n\ hn| = 2^{2n+1}$. -/
theorem natCard_theorem25G (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Theorem25G n hn) = 2 ^ (2 * n + 1) := by
  have := two_prime
  dsimp only [Theorem25G]
  rw [Group.CentralProduct.natCard_of_isExtraspecialPGroup
    isExtraspecialPGroup_two_quaternionGroup_two (theorem25CenterIso n hn),
    Nat.card_eq_fintype_card, QuaternionGroup.card, natCard_q8D8CentralPow (by omega)]
  have hpow : 2 ^ (2 * n + 1) = 4 * 2 ^ (2 * (n - 1) + 1) := by
    rw [show 2 * n + 1 = 2 + (2 * (n - 1) + 1) by omega, pow_add]
    norm_num
  omega

/-- For every $n \ge 2$, $Q_8 \circ (Q_8 \circ D_8^{\circ (n-2)}) \simeq_* D_8^{\circ n}$. -/
theorem nonempty_mulEquiv_theorem25G_d8CentralPow (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (Theorem25G n hn ≃* D8CentralPow n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨e⟩ := nonempty_mulEquiv_d8_central_d8_q8_central_q8
    exact ⟨e.symm⟩
  | succ k hk ih =>
    obtain ⟨e_ih⟩ := ih
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
    have hassoc : Nonempty (Theorem25G (m + 3) (by omega) ≃*
        CP2 (isExtraspecialPGroup_theorem25G (m + 2) (by omega))
          isExtraspecialPGroup_two_dihedralGroup_four) := by
      obtain ⟨e_a⟩ := nonempty_mulEquiv_cp2_assoc
        isExtraspecialPGroup_two_quaternionGroup_two
        (isExtraspecialPGroup_q8D8CentralPow (by omega : 1 ≤ m + 1))
        isExtraspecialPGroup_two_dihedralGroup_four
      exact ⟨e_a.symm⟩
    obtain ⟨e₁⟩ := hassoc
    obtain ⟨e₂⟩ := nonempty_mulEquiv_cp2_congr
      (isExtraspecialPGroup_theorem25G (m + 2) (by omega))
      (isExtraspecialPGroup_d8CentralPow (by omega : 1 ≤ m + 2))
      isExtraspecialPGroup_two_dihedralGroup_four
      isExtraspecialPGroup_two_dihedralGroup_four
      e_ih (MulEquiv.refl _)
    exact ⟨e₁.trans e₂⟩

end CentralProductStructure

section OrderThreeAutomorphism

/-- Underlying permutation on $Q_8 = \mathrm{QuaternionGroup } 2$ cycling
$i \mapsto j \mapsto k \mapsto i$. -/
def q8RotFun : QuaternionGroup 2 → QuaternionGroup 2
  | .a 0 => .a 0
  | .a 1 => .xa 0
  | .a 2 => .a 2
  | .a 3 => .xa 2
  | .xa 0 => .xa 1
  | .xa 1 => .a 1
  | .xa 2 => .xa 3
  | .xa 3 => .a 3

/-- `q8RotFun` preserves multiplication on $Q_8$. -/
lemma q8RotFun_mul (x y : QuaternionGroup 2) :
    q8RotFun (x * y) = q8RotFun x * q8RotFun y := by
  cases x with
  | a i =>
      fin_cases i <;> cases y with
      | a j => fin_cases j <;> decide
      | xa j => fin_cases j <;> decide
  | xa i =>
      fin_cases i <;> cases y with
      | a j => fin_cases j <;> decide
      | xa j => fin_cases j <;> decide

/-- `q8RotFun` has order dividing $3$: $f^3 = \mathrm{id}$. -/
lemma q8RotFun_cube (x : QuaternionGroup 2) :
    q8RotFun (q8RotFun (q8RotFun x)) = x := by
  cases x with
  | a i => fin_cases i <;> decide
  | xa i => fin_cases i <;> decide

/-- The order-$3$ automorphism $f \in \mathrm{Aut}(Q_8)$ mapping $i \mapsto j \mapsto k \mapsto i$
and fixing $-1$. -/
def q8RotAut : MulAut (QuaternionGroup 2) where
  toFun := q8RotFun
  invFun x := q8RotFun (q8RotFun x)
  left_inv := q8RotFun_cube
  right_inv x := by simp only [q8RotFun_cube]
  map_mul' := q8RotFun_mul

/-- Action of `q8RotAut` on $i = \mathrm{a } 1$: $f(i) = j$. -/
theorem q8RotAut_a_one : q8RotAut (.a 1) = .xa 0 := rfl

/-- Action of `q8RotAut` on $j = \mathrm{xa } 0$: $f(j) = k$. -/
theorem q8RotAut_xa_zero : q8RotAut (.xa 0) = .xa 1 := rfl

/-- Action of `q8RotAut` on $k = \mathrm{xa } 1$: $f(k) = i$. -/
theorem q8RotAut_xa_one : q8RotAut (.xa 1) = .a 1 := rfl

/-- `q8RotAut` fixes the central involution $-1 = \mathrm{a } 2$. -/
theorem q8RotAut_a_two : q8RotAut (.a 2) = .a 2 := rfl

/-- `q8RotAut` has order dividing $3$: $f^3 = 1$. -/
theorem q8RotAut_pow_three : q8RotAut ^ 3 = 1 := by
  ext x
  exact q8RotFun_cube x

private lemma q8RotAut_pow_a_two (t : ℕ) : (q8RotAut ^ t) (.a 2) = .a 2 := by
  induction t with
  | zero => rfl
  | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, q8RotAut_a_two]

/-- Endomorphism of `Theorem25G n hn` induced by $f^t \times \mathrm{id}_B$. -/
noncomputable def theorem25End (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    Theorem25G n hn →* Theorem25G n hn :=
  let ψ : QuaternionGroup 2 × Q8D8CentralPow (n - 1) →* Theorem25G n hn :=
    (theorem25MkHom n hn).comp ((q8RotAut ^ t).toMonoidHom.prodMap (MonoidHom.id _))
  have hker : Subgroup.centralProductDiag (le_refl (Subgroup.center (QuaternionGroup 2)))
      (le_refl (Subgroup.center (Q8D8CentralPow (n - 1)))) (theorem25CenterIso n hn) ≤ ψ.ker := by
    intro x hx
    rw [Subgroup.mem_centralProductDiag_iff] at hx
    obtain ⟨z, rfl⟩ := hx
    rw [MonoidHom.mem_ker]
    rcases center_eq_one_or_involution isExtraspecialPGroup_two_quaternionGroup_two z with
      rfl | hz
    · simp only [OneMemClass.coe_one, map_one, inv_one, Prod.mk_one_one]
    · have hmem2 : QuaternionGroup.a (2 : ZMod 4) ∈ Subgroup.center (QuaternionGroup 2) := by
        rw [Subgroup.mem_center_iff]; intro y; fin_cases y <;> decide
      have ha2_ne : (⟨.a 2, hmem2⟩ : ↥(Subgroup.center (QuaternionGroup 2))) ≠ 1 := by
        intro h
        have hv : (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2) = 1 := congrArg Subtype.val h
        revert hv; decide
      have hza2 : z = ⟨.a 2, hmem2⟩ :=
        hz.trans ((center_eq_one_or_involution isExtraspecialPGroup_two_quaternionGroup_two
          ⟨.a 2, hmem2⟩).resolve_left ha2_ne).symm
      rw [hza2]
      change theorem25MkHom n hn ((q8RotAut ^ t) (.a 2),
        ((theorem25CenterIso n hn ⟨.a 2, hmem2⟩ : Q8D8CentralPow (n - 1)))⁻¹) = 1
      rw [q8RotAut_pow_a_two t]
      have hmem_ker : (QuaternionGroup.a (2 : ZMod 4),
          ((theorem25CenterIso n hn ⟨.a 2, hmem2⟩ : Q8D8CentralPow (n - 1)))⁻¹) ∈
          (Group.CentralProduct.mkHom (le_refl (Subgroup.center (QuaternionGroup 2)))
            (le_refl (Subgroup.center (Q8D8CentralPow (n - 1))))
            (theorem25CenterIso n hn)).ker := by
        rw [Group.CentralProduct.ker_mkHom, Subgroup.mem_centralProductDiag_iff]
        exact ⟨⟨.a 2, hmem2⟩, rfl⟩
      exact MonoidHom.mem_ker.mp hmem_ker
  QuotientGroup.lift _ ψ hker

private lemma theorem25End_mkHom (n : ℕ) (hn : 2 ≤ n) (t : ℕ)
    (a : QuaternionGroup 2) (b : Q8D8CentralPow (n - 1)) :
    theorem25End n hn t (theorem25MkHom n hn (a, b)) =
      theorem25MkHom n hn ((q8RotAut ^ t) a, b) := by
  have hmk : theorem25MkHom n hn (a, b) = ((a, b) :
      (QuaternionGroup 2 × Q8D8CentralPow (n - 1)) ⧸ _) :=
    DFunLike.congr_fun (Group.CentralProduct.mkHom_def _ _ (theorem25CenterIso n hn)) (a, b)
  dsimp only [theorem25End]
  rw [hmk]
  exact QuotientGroup.lift_mk' (HN := _) (g := (a, b))

private lemma theorem25End_zero (n : ℕ) (hn : 2 ≤ n) :
    theorem25End n hn 0 = MonoidHom.id (Theorem25G n hn) := by
  ext g
  obtain ⟨⟨a, b⟩, hab⟩ :=
    Group.CentralProduct.mkHom_surjective _ _ (theorem25CenterIso n hn) g
  have hab' : theorem25MkHom n hn (a, b) = g := hab
  subst hab'
  rw [theorem25End_mkHom, pow_zero, MulAut.one_apply, MonoidHom.id_apply]

private lemma theorem25End_three (n : ℕ) (hn : 2 ≤ n) :
    theorem25End n hn 3 = MonoidHom.id (Theorem25G n hn) := by
  ext g
  obtain ⟨⟨a, b⟩, hab⟩ :=
    Group.CentralProduct.mkHom_surjective _ _ (theorem25CenterIso n hn) g
  have hab' : theorem25MkHom n hn (a, b) = g := hab
  subst hab'
  rw [theorem25End_mkHom, q8RotAut_pow_three, MulAut.one_apply, MonoidHom.id_apply]

private lemma theorem25End_add (n : ℕ) (hn : 2 ≤ n) (s t : ℕ) :
    (theorem25End n hn s).comp (theorem25End n hn t) = theorem25End n hn (s + t) := by
  ext g
  obtain ⟨⟨a, b⟩, hab⟩ :=
    Group.CentralProduct.mkHom_surjective _ _ (theorem25CenterIso n hn) g
  have hab' : theorem25MkHom n hn (a, b) = g := hab
  subst hab'
  simp only [MonoidHom.comp_apply, theorem25End_mkHom, pow_add, MulAut.mul_apply]

private lemma theorem25End_mod_three (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    theorem25End n hn (t % 3) = theorem25End n hn t := by
  conv_rhs => rw [← Nat.div_add_mod t 3]
  rw [← theorem25End_add]
  have h3k : theorem25End n hn (3 * (t / 3)) = MonoidHom.id (Theorem25G n hn) := by
    induction t / 3 with
    | zero => exact theorem25End_zero n hn
    | succ k ih => rw [Nat.mul_succ, add_comm, ← theorem25End_add, theorem25End_three, ih,
        MonoidHom.id_comp]
  rw [h3k, MonoidHom.id_comp]

/-- The automorphism $\varphi_{h^t} \in \mathrm{Aut}(G)$ sending $ab \mapsto f^t(a)b$. -/
noncomputable def theorem25Aut (n : ℕ) (hn : 2 ≤ n) (t : ℕ) : MulAut (Theorem25G n hn) where
  toFun := theorem25End n hn t
  invFun := theorem25End n hn (3 - t % 3)
  left_inv g := by
    change ((theorem25End n hn (3 - t % 3)).comp (theorem25End n hn t)) g = g
    rw [MonoidHom.comp_apply, ← theorem25End_mod_three n hn t, ← MonoidHom.comp_apply,
      theorem25End_add, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt t (by decide))),
      theorem25End_three, MonoidHom.id_apply]
  right_inv g := by
    change ((theorem25End n hn t).comp (theorem25End n hn (3 - t % 3))) g = g
    rw [MonoidHom.comp_apply, ← theorem25End_mod_three n hn t, ← MonoidHom.comp_apply,
      theorem25End_add, add_comm, Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt t (by decide))),
      theorem25End_three, MonoidHom.id_apply]
  map_mul' := (theorem25End n hn t).map_mul'

/-- Evaluation of `theorem25Aut` on $\mathrm{mkHom}(a, b)$: $\varphi_{h^t}(ab) = f^t(a)b$. -/
@[simp]
theorem theorem25Aut_mkHom (n : ℕ) (hn : 2 ≤ n) (t : ℕ)
    (a : QuaternionGroup 2) (b : Q8D8CentralPow (n - 1)) :
    theorem25Aut n hn t (theorem25MkHom n hn (a, b)) =
      theorem25MkHom n hn ((q8RotAut ^ t) a, b) :=
  theorem25End_mkHom n hn t a b

/-- **Theorem 2.5(i)**: For each $t \in \{0, 1, 2\}$, $\varphi_{h^t} \in \mathrm{Aut}(G)$ satisfies
$\varphi_{h^t}(ab) = f^t(a)b$ and $\varphi_{h^t} \circ \varphi_{h^{3-t}} = \mathrm{id}_G$. -/
theorem theorem25_i (n : ℕ) (hn : 2 ≤ n) :
    ∀ t ∈ ({0, 1, 2} : Finset ℕ),
      (∀ (a : QuaternionGroup 2) (b : Q8D8CentralPow (n - 1)),
        theorem25Aut n hn t (theorem25MkHom n hn (a, b)) =
          theorem25MkHom n hn ((q8RotAut ^ t) a, b)) ∧
      theorem25Aut n hn t * theorem25Aut n hn (3 - t) = 1 ∧
      theorem25Aut n hn (3 - t) * theorem25Aut n hn t = 1 := by
  intro t ht
  have ht3 : t ≤ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    omega
  refine ⟨theorem25Aut_mkHom n hn t, ?_, ?_⟩
  · ext g
    change ((theorem25End n hn t).comp (theorem25End n hn (3 - t))) g = g
    rw [theorem25End_add, Nat.add_sub_of_le ht3, theorem25End_three, MonoidHom.id_apply]
  · ext g
    change ((theorem25End n hn (3 - t)).comp (theorem25End n hn t)) g = g
    rw [theorem25End_add, Nat.sub_add_cancel ht3, theorem25End_three, MonoidHom.id_apply]

/-- The group homomorphism $\varphi : H \to^* \mathrm{Aut}(G)$ ($H \cong C_3$) sending
$h^t \mapsto \varphi_{h^t}$. -/
noncomputable def theorem25Action (n : ℕ) (hn : 2 ≤ n) :
    Multiplicative (ZMod 3) →* MulAut (Theorem25G n hn) where
  toFun u := theorem25Aut n hn (Multiplicative.toAdd u).val
  map_one' := by
    ext g
    change theorem25End n hn 0 g = g
    rw [theorem25End_zero, MonoidHom.id_apply]
  map_mul' u₁ u₂ := by
    ext g
    have hval : (Multiplicative.toAdd (u₁ * u₂)).val =
        ((Multiplicative.toAdd u₁).val + (Multiplicative.toAdd u₂).val) % 3 := by
      rw [toAdd_mul, ZMod.val_add]
    change theorem25End n hn (Multiplicative.toAdd (u₁ * u₂)).val g =
      ((theorem25End n hn (Multiplicative.toAdd u₁).val).comp
        (theorem25End n hn (Multiplicative.toAdd u₂).val)) g
    rw [hval, theorem25End_mod_three, theorem25End_add]

private lemma theorem25Action_apply (n : ℕ) (hn : 2 ≤ n) (t : ZMod 3) :
    theorem25Action n hn (Multiplicative.ofAdd t) = theorem25Aut n hn t.val := rfl

/-- **Theorem 2.5(ii)**: $\varphi : H \to^* \mathrm{Aut}(G)$ is a group homomorphism satisfying
$\varphi(h^t) = \varphi_{h^t}$ for every $t \in \mathbb{Z}/3\mathbb{Z}$. -/
theorem theorem25_ii (n : ℕ) (hn : 2 ≤ n) :
    (∀ t : ZMod 3, theorem25Action n hn (Multiplicative.ofAdd t) = theorem25Aut n hn t.val) ∧
    theorem25Action n hn 1 = 1 ∧
    ∀ u₁ u₂ : Multiplicative (ZMod 3),
      theorem25Action n hn (u₁ * u₂) = theorem25Action n hn u₁ * theorem25Action n hn u₂ :=
  ⟨theorem25Action_apply n hn, map_one (theorem25Action n hn),
    fun u₁ u₂ ↦ map_mul (theorem25Action n hn) u₁ u₂⟩

/-- The semidirect product $K = G \rtimes_\varphi H$ ($H \cong C_3$) in Theorem 2.5. -/
noncomputable abbrev Theorem25K (n : ℕ) (hn : 2 ≤ n) : Type :=
  Theorem25G n hn ⋊[theorem25Action n hn] Multiplicative (ZMod 3)

/-- Canonical finiteness instance on `Theorem25K n hn`. -/
instance instFiniteTheorem25K (n : ℕ) (hn : 2 ≤ n) : Finite (Theorem25K n hn) :=
  Finite.of_equiv _ (SemidirectProduct.equivProd :
    Theorem25K n hn ≃ Theorem25G n hn × Multiplicative (ZMod 3)).symm

end OrderThreeAutomorphism

section OrderCountsAndDomination

private lemma zmod_three_cases (u : Multiplicative (ZMod 3)) :
    u = 1 ∨ u = Multiplicative.ofAdd 1 ∨ u = Multiplicative.ofAdd 2 := by
  have h : Multiplicative.toAdd u = 0 ∨ Multiplicative.toAdd u = 1 ∨
      Multiplicative.toAdd u = 2 := by
    generalize Multiplicative.toAdd u = a
    fin_cases a <;> first | left; rfl | right; left; rfl | right; right; rfl
  rcases h with h | h | h
  · left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; left; exact Multiplicative.toAdd.injective (by simpa using h)
  · right; right; exact Multiplicative.toAdd.injective (by simpa using h)

private lemma natCard_multiplicative_zmod_three :
    Nat.card (Multiplicative (ZMod 3)) = 3 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma cube_eq_one_zmod_three (u : Multiplicative (ZMod 3)) : u ^ 3 = 1 := by
  rcases zmod_three_cases u with rfl | rfl | rfl <;> decide

private lemma q8RotAut_apply (a : QuaternionGroup 2) : q8RotAut a = q8RotFun a := rfl

private lemma q8RotAut_sq_apply (a : QuaternionGroup 2) :
    (q8RotAut ^ 2) a = q8RotFun (q8RotFun a) := by
  rw [sq, MulAut.mul_apply, q8RotAut_apply, q8RotAut_apply]

private lemma q8RotAut_fix_cases :
    ∀ a : QuaternionGroup 2, q8RotAut a = a → a = .a 0 ∨ a = .a 2 := by
  intro a
  simp only [q8RotAut_apply]
  cases a with
  | a i => fin_cases i <;> decide
  | xa i => fin_cases i <;> decide

private lemma theorem25Inr_apply (n : ℕ) (hn : 2 ≤ n) (b : Q8D8CentralPow (n - 1)) :
    theorem25Inr n hn b = theorem25MkHom n hn (1, b) := by
  have h := Group.CentralProduct.inr_apply (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (Q8D8CentralPow (n - 1)))) (theorem25CenterIso n hn) b
  exact h

private lemma theorem25Inl_apply (n : ℕ) (hn : 2 ≤ n) (a : QuaternionGroup 2) :
    theorem25Inl n hn a = theorem25MkHom n hn (a, 1) := by
  have h := Group.CentralProduct.inl_apply (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (Q8D8CentralPow (n - 1)))) (theorem25CenterIso n hn) a
  exact h

private lemma centralizer_generator_eq_inr_range (n : ℕ) (hn : 2 ≤ n) :
    {g : Theorem25G n hn | theorem25Action n hn (Multiplicative.ofAdd 1) g = g} =
      (theorem25Inr n hn).range := by
  ext g
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · obtain ⟨⟨a, b⟩, hab⟩ :=
      Group.CentralProduct.mkHom_surjective _ _ (theorem25CenterIso n hn) g
    have hab' : theorem25MkHom n hn (a, b) = g := hab
    subst hab'
    have hact : theorem25MkHom n hn (q8RotAut a, b) = theorem25MkHom n hn (a, b) := by
      rw [theorem25Action_apply, show (1 : ZMod 3).val = 1 from rfl, theorem25Aut_mkHom,
        pow_one] at hfix
      exact hfix
    have hker : (a⁻¹ * q8RotAut a, (1 : Q8D8CentralPow (n - 1))) ∈
        Subgroup.centralProductDiag (le_refl _) (le_refl _) (theorem25CenterIso n hn) := by
      rw [← Group.CentralProduct.ker_mkHom, MonoidHom.mem_ker]
      change theorem25MkHom n hn (a⁻¹ * q8RotAut a, 1) = 1
      have hprod : (a⁻¹ * q8RotAut a, (1 : Q8D8CentralPow (n - 1))) =
          (a, b)⁻¹ * (q8RotAut a, b) := by
        rw [Prod.inv_mk, Prod.mk_mul_mk, inv_mul_cancel]
      rw [hprod, map_mul, map_inv, hact, inv_mul_cancel]
    obtain ⟨z, hz⟩ := Subgroup.mem_centralProductDiag_iff.mp hker
    have hinv_z : (theorem25CenterIso n hn z : Q8D8CentralPow (n - 1)) = 1 :=
      inv_eq_one.mp (congrArg Prod.snd hz)
    have hz1 : z = 1 := (theorem25CenterIso n hn).injective
      (Subtype.ext hinv_z |>.trans (map_one _).symm)
    have ha_fix : q8RotAut a = a := by
      have h1 : a⁻¹ * q8RotAut a = 1 := (congrArg Prod.fst hz).symm.trans (by rw [hz1]; rfl)
      exact (inv_mul_eq_one.mp h1).symm
    rcases q8RotAut_fix_cases a ha_fix with rfl | rfl
    · exact ⟨b, theorem25Inr_apply n hn b⟩
    · have hmem2 : QuaternionGroup.a (2 : ZMod 4) ∈ Subgroup.center (QuaternionGroup 2) := by
        rw [Subgroup.mem_center_iff]; intro y; fin_cases y <;> decide
      refine ⟨(theorem25CenterIso n hn ⟨.a 2, hmem2⟩ : Q8D8CentralPow (n - 1)) * b, ?_⟩
      rw [map_mul]
      have hcoe := Group.CentralProduct.inl_coe_eq_inr_theta (le_refl _) (le_refl _)
        (theorem25CenterIso n hn) ⟨.a 2, hmem2⟩
      change theorem25Inl n hn (.a 2) =
        theorem25Inr n hn (theorem25CenterIso n hn ⟨.a 2, hmem2⟩) at hcoe
      rw [← hcoe, theorem25Inl_apply, theorem25Inr_apply, ← map_mul, Prod.mk_mul_mk,
        mul_one, one_mul]
  · rintro ⟨b, rfl⟩
    rw [theorem25Action_apply, show (1 : ZMod 3).val = 1 from rfl, theorem25Inr_apply,
      theorem25Aut_mkHom, map_one]

private lemma semidirect_cube_ofAdd_one (n : ℕ) (hn : 2 ≤ n)
    (a : QuaternionGroup 2) (b : Q8D8CentralPow (n - 1)) :
    ((⟨theorem25MkHom n hn (a, b), Multiplicative.ofAdd (1 : ZMod 3)⟩ :
      Theorem25K n hn) ^ 3) =
      ⟨theorem25MkHom n hn (a * q8RotAut a * (q8RotAut ^ 2) a, b ^ 3), 1⟩ := by
  ext
  · rw [pow_succ, pow_succ, pow_one, SemidirectProduct.mul_left, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, theorem25Action_apply,
      show (Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3)) =
        Multiplicative.ofAdd (2 : ZMod 3) by decide,
      theorem25Action_apply, show (1 : ZMod 3).val = 1 from rfl,
      show (2 : ZMod 3).val = 2 from rfl,
      theorem25Aut_mkHom, theorem25Aut_mkHom, pow_one, ← map_mul, ← map_mul,
      Prod.mk_mul_mk, Prod.mk_mul_mk, pow_three, ← mul_assoc]
  · rw [SemidirectProduct.pow_right]
    exact cube_eq_one_zmod_three _

private lemma semidirect_cube_ofAdd_two (n : ℕ) (hn : 2 ≤ n)
    (a : QuaternionGroup 2) (b : Q8D8CentralPow (n - 1)) :
    ((⟨theorem25MkHom n hn (a, b), Multiplicative.ofAdd (2 : ZMod 3)⟩ :
      Theorem25K n hn) ^ 3) =
      ⟨theorem25MkHom n hn (a * (q8RotAut ^ 2) a * q8RotAut a, b ^ 3), 1⟩ := by
  ext
  · rw [pow_succ, pow_succ, pow_one, SemidirectProduct.mul_left, SemidirectProduct.mul_left,
      SemidirectProduct.mul_right, theorem25Action_apply,
      show (Multiplicative.ofAdd (2 : ZMod 3) * Multiplicative.ofAdd (2 : ZMod 3)) =
        Multiplicative.ofAdd (1 : ZMod 3) by decide,
      theorem25Action_apply, show (1 : ZMod 3).val = 1 from rfl,
      show (2 : ZMod 3).val = 2 from rfl,
      theorem25Aut_mkHom, theorem25Aut_mkHom, pow_one, ← map_mul, ← map_mul,
      Prod.mk_mul_mk, Prod.mk_mul_mk, pow_three, ← mul_assoc]
  · rw [SemidirectProduct.pow_right]
    exact cube_eq_one_zmod_three _

private lemma univ_quaternionGroup_two :
    (Finset.univ : Finset (QuaternionGroup 2)) =
      {.a 0, .a 1, .a 2, .a 3, .xa 0, .xa 1, .xa 2, .xa 3} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases x with
  | a i => fin_cases i <;> decide
  | xa i => fin_cases i <;> decide

private lemma q8_norm_one_cases (a : QuaternionGroup 2) :
    a * q8RotAut a * (q8RotAut ^ 2) a = .a 0 ∨
      a * q8RotAut a * (q8RotAut ^ 2) a = .a 2 := by
  simp only [q8RotAut_apply, q8RotAut_sq_apply]
  cases a with
  | a i => fin_cases i <;> decide
  | xa i => fin_cases i <;> decide

private lemma q8_norm_two_cases (a : QuaternionGroup 2) :
    a * (q8RotAut ^ 2) a * q8RotAut a = .a 0 ∨
      a * (q8RotAut ^ 2) a * q8RotAut a = .a 2 := by
  simp only [q8RotAut_apply, q8RotAut_sq_apply]
  cases a with
  | a i => fin_cases i <;> decide
  | xa i => fin_cases i <;> decide

private lemma q8_norm_one_counts :
    (Finset.univ.filter fun a : QuaternionGroup 2 ↦
      a * q8RotAut a * (q8RotAut ^ 2) a = .a 0).card = 4 ∧
    (Finset.univ.filter fun a : QuaternionGroup 2 ↦
      a * q8RotAut a * (q8RotAut ^ 2) a = .a 2).card = 4 := by
  simp only [univ_quaternionGroup_two, q8RotAut_apply, q8RotAut_sq_apply]
  constructor <;> decide

private lemma q8_norm_two_counts :
    (Finset.univ.filter fun a : QuaternionGroup 2 ↦
      a * (q8RotAut ^ 2) a * q8RotAut a = .a 0).card = 4 ∧
    (Finset.univ.filter fun a : QuaternionGroup 2 ↦
      a * (q8RotAut ^ 2) a * q8RotAut a = .a 2).card = 4 := by
  simp only [univ_quaternionGroup_two, q8RotAut_apply, q8RotAut_sq_apply]
  constructor <;> decide

private lemma mkHom_a_two_eq_inr_centerInvolution (n : ℕ) (hn : 2 ≤ n)
    (b : Q8D8CentralPow (n - 1)) :
    theorem25MkHom n hn (.a 2, b) =
      theorem25Inr n hn
        ((centerInvolution (isExtraspecialPGroup_q8D8CentralPow (by omega : 1 ≤ n - 1)) :
          Q8D8CentralPow (n - 1)) * b) := by
  have hmem2 : QuaternionGroup.a (2 : ZMod 4) ∈ Subgroup.center (QuaternionGroup 2) := by
    rw [Subgroup.mem_center_iff]; intro y; fin_cases y <;> decide
  have ha2_ne : (⟨.a 2, hmem2⟩ : ↥(Subgroup.center (QuaternionGroup 2))) ≠ 1 := by
    intro h
    have hv : (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2) = 1 := congrArg Subtype.val h
    revert hv; decide
  have hθ := centerIsoTwo_apply_of_ne_one isExtraspecialPGroup_two_quaternionGroup_two
    (isExtraspecialPGroup_q8D8CentralPow (by omega : 1 ≤ n - 1)) ha2_ne
    (centerInvolution_ne_one (isExtraspecialPGroup_q8D8CentralPow (by omega : 1 ≤ n - 1)))
  change (theorem25CenterIso n hn) ⟨.a 2, hmem2⟩ =
    centerInvolution (isExtraspecialPGroup_q8D8CentralPow (by omega : 1 ≤ n - 1)) at hθ
  have hcoe := Group.CentralProduct.inl_coe_eq_inr_theta (le_refl _) (le_refl _)
    (theorem25CenterIso n hn) ⟨.a 2, hmem2⟩
  change theorem25Inl n hn (.a 2) =
    theorem25Inr n hn (theorem25CenterIso n hn ⟨.a 2, hmem2⟩) at hcoe
  rw [hθ] at hcoe
  have hmk : theorem25MkHom n hn (.a 2, b) =
      theorem25Inl n hn (.a 2) * theorem25Inr n hn b := by
    rw [theorem25Inl_apply, theorem25Inr_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  rw [hmk, hcoe, map_mul]

private lemma pow_four_eq_one_of_esp {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup 2 G) (g : G) : g ^ 4 = 1 := by
  have hc_sq : (centerInvolution hG : G) ^ 2 = 1 :=
    congrArg Subtype.val (centerInvolution_sq hG)
  have := two_prime
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  rcases center_eq_one_or_involution hG ⟨g ^ 2, hP.pow_prime_mem_center hΦ hZ g⟩ with h1 | hc
  · have hg2 : g ^ 2 = 1 := congrArg Subtype.val h1
    calc g ^ 4 = (g ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      _ = 1 := by rw [hg2, one_pow]
  · have hg2 : g ^ 2 = (centerInvolution hG : G) := congrArg Subtype.val hc
    calc g ^ 4 = (g ^ 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
      _ = 1 := by rw [hg2, hc_sq]

private lemma b_pow_four_eq_one (n : ℕ) (hn : 2 ≤ n) (b : Q8D8CentralPow (n - 1)) :
    b ^ 4 = 1 :=
  pow_four_eq_one_of_esp (isExtraspecialPGroup_q8D8CentralPow (by omega : 1 ≤ n - 1)) b

private lemma b_cube_eq_inv (n : ℕ) (hn : 2 ≤ n) (b : Q8D8CentralPow (n - 1)) :
    b ^ 3 = b⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, b_pow_four_eq_one n hn b]

private lemma fiber_card_from_norm (n : ℕ) (hn : 2 ≤ n)
    (u : Multiplicative (ZMod 3)) (w : QuaternionGroup 2 → QuaternionGroup 2)
    (hw_cases : ∀ a, w a = .a 0 ∨ w a = .a 2)
    (hw0 : (Finset.univ.filter fun a : QuaternionGroup 2 ↦ w a = .a 0).card = 4)
    (hw2 : (Finset.univ.filter fun a : QuaternionGroup 2 ↦ w a = .a 2).card = 4)
    (hcube : ∀ a b, ((⟨theorem25MkHom n hn (a, b), u⟩ : Theorem25K n hn) ^ 3) =
      ⟨theorem25MkHom n hn (w a, b ^ 3), 1⟩)
    (k : ℕ) :
    Nat.card {g : Theorem25G n hn // (⟨g, u⟩ : Theorem25K n hn) ^ (3 * k) = 1} =
      4 * Monoid.exponentType (Q8D8CentralPow (n - 1)) k := by
  classical
  let _ := Fintype.ofFinite (Theorem25G n hn)
  let _ := Fintype.ofFinite (Q8D8CentralPow (n - 1))
  let hB := isExtraspecialPGroup_q8D8CentralPow (by omega : 1 ≤ n - 1)
  let cB : Q8D8CentralPow (n - 1) := (centerInvolution hB : Q8D8CentralPow (n - 1))
  have hcB_sq : cB ^ 2 = 1 := congrArg Subtype.val (centerInvolution_sq hB)
  have hfib_mk : ∀ g : Theorem25G n hn,
      (Finset.univ.filter (fun p : QuaternionGroup 2 × Q8D8CentralPow (n - 1) ↦
        theorem25MkHom n hn p = g)).card = 2 := by
    intro g
    obtain ⟨p₀, hp₀⟩ :=
      Group.CentralProduct.mkHom_surjective _ _ (theorem25CenterIso n hn) g
    have hp₀' : theorem25MkHom n hn p₀ = g := hp₀
    let e : {p : QuaternionGroup 2 × Q8D8CentralPow (n - 1) // theorem25MkHom n hn p = g} ≃
        (theorem25MkHom n hn).ker :=
      { toFun := fun p ↦ ⟨p₀⁻¹ * p.1, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, p.2, hp₀', inv_mul_cancel]⟩
        invFun := fun k ↦ ⟨p₀ * k.1, by
          rw [map_mul, MonoidHom.mem_ker.mp k.2, hp₀', mul_one]⟩
        left_inv := fun p ↦ Subtype.ext (mul_inv_cancel_left p₀ p.1)
        right_inv := fun k ↦ Subtype.ext (inv_mul_cancel_left p₀ k.1) }
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    have hcard_sub :
        Nat.card {p : QuaternionGroup 2 × Q8D8CentralPow (n - 1) //
          p ∈ Finset.univ ∧ theorem25MkHom n hn p = g} =
        Nat.card {p : QuaternionGroup 2 × Q8D8CentralPow (n - 1) //
          theorem25MkHom n hn p = g} :=
      Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2.2⟩,
        fun x ↦ ⟨x.1, ⟨Finset.mem_univ _, x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcoe_eq :
        Nat.card ↥(Finset.univ.filter (fun p : QuaternionGroup 2 × Q8D8CentralPow (n - 1) ↦
          theorem25MkHom n hn p = g)) =
        Nat.card {p : QuaternionGroup 2 × Q8D8CentralPow (n - 1) //
          p ∈ Finset.univ ∧ theorem25MkHom n hn p = g} :=
      Nat.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mp x.2⟩,
        fun x ↦ ⟨x.1, Finset.mem_filter.mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcoe_eq, hcard_sub, Nat.card_congr e]
    change Nat.card ↥(Group.CentralProduct.mkHom (le_refl _) (le_refl _)
      (theorem25CenterIso n hn)).ker = 2
    rw [Group.CentralProduct.ker_mkHom, Subgroup.natCard_centralProductDiag,
      center_natCard_eq_two isExtraspecialPGroup_two_quaternionGroup_two]
  have hiff : ∀ a b,
      ((⟨theorem25MkHom n hn (a, b), u⟩ : Theorem25K n hn) ^ (3 * k) = 1) ↔
        (w a = .a 0 ∧ b ^ k = 1) ∨ (w a = .a 2 ∧ (cB * b⁻¹) ^ k = 1) := by
    intro a b
    rw [pow_mul, hcube a b]
    have hpow : (⟨theorem25MkHom n hn (w a, b ^ 3), (1 : Multiplicative (ZMod 3))⟩ :
        Theorem25K n hn) ^ k = ⟨(theorem25MkHom n hn (w a, b ^ 3)) ^ k, 1⟩ := by
      rw [SemidirectProduct.pow_of_mem_ker (MonoidHom.mem_ker.mpr (map_one _)), one_pow]
    rw [hpow, SemidirectProduct.ext_iff, SemidirectProduct.one_left, SemidirectProduct.one_right]
    simp only [and_true]
    have hinr_inj : Function.Injective (theorem25Inr n hn) :=
      Group.CentralProduct.inr_injective _ _ (theorem25CenterIso n hn)
    rcases hw_cases a with h0 | h2
    · rw [h0]
      have hmk0 : theorem25MkHom n hn (.a 0, b ^ 3) = theorem25Inr n hn (b ^ 3) :=
        (Group.CentralProduct.inr_apply _ _ (theorem25CenterIso n hn) (b ^ 3)).symm
      rw [hmk0, ← map_pow, map_eq_one_iff (theorem25Inr n hn) hinr_inj,
        b_cube_eq_inv n hn b, inv_pow, inv_eq_one]
      have hne : (QuaternionGroup.a (0 : ZMod 4) : QuaternionGroup 2) ≠ .a 2 := by decide
      exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩, fun h ↦ h.elim And.right (fun h2 ↦ absurd h2.1 hne)⟩
    · rw [h2, mkHom_a_two_eq_inr_centerInvolution n hn (b ^ 3), ← map_pow,
        map_eq_one_iff (theorem25Inr n hn) hinr_inj, b_cube_eq_inv n hn b]
      have hne : (QuaternionGroup.a (2 : ZMod 4) : QuaternionGroup 2) ≠ .a 0 := by decide
      exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩, fun h ↦ h.elim (fun h0 ↦ absurd h0.1 hne) And.right⟩
  have hb_inv_card : (Finset.univ.filter fun b : Q8D8CentralPow (n - 1) ↦ b ^ k = 1).card =
      Monoid.exponentType (Q8D8CentralPow (n - 1)) k := by
    rw [Monoid.exponentType_def, Monoid.powSolSet_def, ← Fintype.card_coe,
      Nat.card_eq_fintype_card]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  have hb_cb_card :
      (Finset.univ.filter fun b : Q8D8CentralPow (n - 1) ↦ (cB * b⁻¹) ^ k = 1).card =
      Monoid.exponentType (Q8D8CentralPow (n - 1)) k := by
    rw [← hb_inv_card]
    refine Finset.card_bij (fun b _ ↦ cB * b⁻¹) (fun b hb ↦ ?_) (fun b₁ _ b₂ _ h ↦ ?_)
      (fun y hy ↦ ⟨y⁻¹ * cB, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb
    · exact inv_injective (mul_left_cancel h)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, hy]
    · rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  have hprod_card :
      (Finset.univ.filter fun p : QuaternionGroup 2 × Q8D8CentralPow (n - 1) ↦
        (⟨theorem25MkHom n hn p, u⟩ : Theorem25K n hn) ^ (3 * k) = 1).card =
      8 * Monoid.exponentType (Q8D8CentralPow (n - 1)) k := by
    have hunion :
        (Finset.univ.filter fun p : QuaternionGroup 2 × Q8D8CentralPow (n - 1) ↦
          (⟨theorem25MkHom n hn p, u⟩ : Theorem25K n hn) ^ (3 * k) = 1) =
        (Finset.univ.filter fun a : QuaternionGroup 2 ↦ w a = .a 0) ×ˢ
          (Finset.univ.filter fun b : Q8D8CentralPow (n - 1) ↦ b ^ k = 1) ∪
        (Finset.univ.filter fun a : QuaternionGroup 2 ↦ w a = .a 2) ×ˢ
          (Finset.univ.filter fun b : Q8D8CentralPow (n - 1) ↦ (cB * b⁻¹) ^ k = 1) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff a b, Finset.mem_union,
        Finset.mem_product]
    have hdisj : Disjoint
        ((Finset.univ.filter fun a : QuaternionGroup 2 ↦ w a = .a 0) ×ˢ
          (Finset.univ.filter fun b : Q8D8CentralPow (n - 1) ↦ b ^ k = 1))
        ((Finset.univ.filter fun a : QuaternionGroup 2 ↦ w a = .a 2) ×ˢ
          (Finset.univ.filter fun b : Q8D8CentralPow (n - 1) ↦ (cB * b⁻¹) ^ k = 1)) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
      have h02 := h1.1.2.symm.trans h2.1.2
      revert h02; decide
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      hw0, hw2, hb_inv_card, hb_cb_card]
    omega
  have hbi :
      (Finset.univ.filter fun p : QuaternionGroup 2 × Q8D8CentralPow (n - 1) ↦
        (⟨theorem25MkHom n hn p, u⟩ : Theorem25K n hn) ^ (3 * k) = 1) =
      (Finset.univ.filter fun g : Theorem25G n hn ↦
        (⟨g, u⟩ : Theorem25K n hn) ^ (3 * k) = 1).biUnion
          (fun g ↦ Finset.univ.filter fun p ↦ theorem25MkHom n hn p = g) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun h ↦ ⟨theorem25MkHom n hn p, h, rfl⟩, fun ⟨g, hg, hpg⟩ ↦ hpg ▸ hg⟩
  rw [hbi, Finset.card_biUnion] at hprod_card
  · simp only [hfib_mk, Finset.sum_const, smul_eq_mul, mul_comm _ 2] at hprod_card
    have hcard_g :
        (Finset.univ.filter fun g : Theorem25G n hn ↦
          (⟨g, u⟩ : Theorem25K n hn) ^ (3 * k) = 1).card =
        Nat.card {g : Theorem25G n hn // (⟨g, u⟩ : Theorem25K n hn) ^ (3 * k) = 1} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
        fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    omega
  · intro g₁ _ g₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

private lemma exponentType_theorem25G_values (n : ℕ) (hn : 2 ≤ n) :
    Monoid.exponentType (Theorem25G n hn) 1 = 1 ∧
      Monoid.exponentType (Theorem25G n hn) 2 = 2 ^ (2 * n) + 2 ^ n ∧
      Monoid.exponentType (Theorem25G n hn) 3 = 1 ∧
      Monoid.exponentType (Theorem25G n hn) 4 = 2 ^ (2 * n + 1) ∧
      Monoid.exponentType (Theorem25G n hn) 6 = 2 ^ (2 * n) + 2 ^ n ∧
      Monoid.exponentType (Theorem25G n hn) 12 = 2 ^ (2 * n + 1) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_theorem25G_d8CentralPow n hn
  have heq : ∀ m, Monoid.exponentType (Theorem25G n hn) m =
      Monoid.exponentType (D8CentralPow n) m := e.exponentType_eq
  obtain ⟨ho1, ho2, ho4, ho_other⟩ := lemma_2_1_i (by omega : 1 ≤ n)
  have hpos : 1 ≤ 2 ^ (2 * n) + 2 ^ n :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : Monoid.exponentType (D8CentralPow n) 2 = 2 ^ (2 * n) + 2 ^ n := by
    rw [Monoid.exponentType_eq_sum_divisors (by decide : 2 ≠ 0),
      show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide), ho1, ho2,
      Nat.add_sub_of_le hpos]
  have h3 : Monoid.exponentType (D8CentralPow n) 3 = 1 := by
    rw [Monoid.exponentType_eq_sum_divisors (by decide : 3 ≠ 0),
      show (3 : ℕ).divisors = {1, 3} by decide, Finset.sum_pair (by decide), ho1,
      ho_other 3 (by decide)]
  have h4 : Monoid.exponentType (D8CentralPow n) 4 = 2 ^ (2 * n + 1) := by
    rw [Monoid.exponentType_eq_sum_divisors (by decide : 4 ≠ 0),
      show (4 : ℕ).divisors = {1, 2, 4} by decide]
    simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Nat.reduceEqDiff, Finset.sum_singleton, ho1, ho2, ho4]
    have hp1 : 2 ^ n ≤ 2 ^ (2 * n) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : n ≤ 2 * n)
    have h4_eq : 1 + (2 ^ (2 * n) + 2 ^ n - 1 + (2 ^ (2 * n) - 2 ^ n)) =
        (1 + (2 ^ (2 * n) + 2 ^ n - 1)) + (2 ^ (2 * n) - 2 ^ n) := by ring
    rw [h4_eq, Nat.add_sub_of_le hpos, add_assoc, Nat.add_sub_of_le hp1]
    ring
  have h6 : Monoid.exponentType (D8CentralPow n) 6 = 2 ^ (2 * n) + 2 ^ n := by
    rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one
      (pow_four_eq_one_of_esp (isExtraspecialPGroup_d8CentralPow (by omega))) 6,
      show Nat.gcd 6 4 = 2 by decide, h2]
  have h12 : Monoid.exponentType (D8CentralPow n) 12 = 2 ^ (2 * n + 1) := by
    rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one
      (pow_four_eq_one_of_esp (isExtraspecialPGroup_d8CentralPow (by omega))) 12,
      show Nat.gcd 12 4 = 4 by decide, h4]
  exact ⟨by rw [heq, Monoid.exponentType_one], by rw [heq, h2], by rw [heq, h3],
    by rw [heq, h4], by rw [heq, h6], by rw [heq, h12]⟩

private lemma exponentType_q8D8_pred_values (n : ℕ) (hn : 2 ≤ n) :
    Monoid.exponentType (Q8D8CentralPow (n - 1)) 1 = 1 ∧
      Monoid.exponentType (Q8D8CentralPow (n - 1)) 2 = 2 ^ (2 * (n - 1)) - 2 ^ (n - 1) ∧
      Monoid.exponentType (Q8D8CentralPow (n - 1)) 4 = 2 ^ (2 * (n - 1) + 1) := by
  obtain ⟨ho1, ho2, ho4, _⟩ := lemma_2_1_ii (by omega : 1 ≤ n - 1)
  have hle : 2 ^ ((n - 1) + 1) ≤ 2 ^ (2 * (n - 1)) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : (n - 1) + 1 ≤ 2 * (n - 1))
  have h2_eq : 2 ^ ((n - 1) + 1) = 2 * 2 ^ (n - 1) := by ring
  have hpos : 1 ≤ 2 ^ (2 * (n - 1)) - 2 ^ (n - 1) := by
    have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
    omega
  have hcb : 2 ^ (n - 1) ≤ 2 ^ (2 * (n - 1)) := by omega
  have h2 : Monoid.exponentType (Q8D8CentralPow (n - 1)) 2 =
      2 ^ (2 * (n - 1)) - 2 ^ (n - 1) := by
    rw [Monoid.exponentType_eq_sum_divisors (by decide : 2 ≠ 0),
      show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide), ho1, ho2,
      Nat.add_sub_of_le hpos]
  have h4 : Monoid.exponentType (Q8D8CentralPow (n - 1)) 4 = 2 ^ (2 * (n - 1) + 1) := by
    rw [Monoid.exponentType_eq_sum_divisors (by decide : 4 ≠ 0),
      show (4 : ℕ).divisors = {1, 2, 4} by decide]
    simp only [Finset.mem_insert, OfNat.one_ne_ofNat, Finset.mem_singleton, or_self,
      not_false_eq_true, Finset.sum_insert, Nat.reduceEqDiff, Finset.sum_singleton, ho1, ho2, ho4]
    have h4_eq : 1 + (2 ^ (2 * (n - 1)) - 2 ^ (n - 1) - 1 + (2 ^ (2 * (n - 1)) + 2 ^ (n - 1))) =
        (1 + (2 ^ (2 * (n - 1)) - 2 ^ (n - 1) - 1)) +
          (2 ^ (2 * (n - 1)) + 2 ^ (n - 1)) := by ring
    have h4_eq₂ : (2 ^ (2 * (n - 1)) - 2 ^ (n - 1)) + (2 ^ (2 * (n - 1)) + 2 ^ (n - 1)) =
        ((2 ^ (2 * (n - 1)) - 2 ^ (n - 1)) + 2 ^ (n - 1)) + 2 ^ (2 * (n - 1)) := by ring
    rw [h4_eq, Nat.add_sub_of_le hpos, h4_eq₂, Nat.sub_add_cancel hcb]
    ring
  exact ⟨Monoid.exponentType_one _, h2, h4⟩

private lemma orderType_eq_of_exponentType_divisors_twelve {M : Type*} [Group M] [Finite M]
    (h12 : ∀ x : M, x ^ 12 = 1)
    {c₁ c₂ c₃ c₄ c₆ c₁₂ : ℕ}
    (he1 : Monoid.exponentType M 1 = c₁)
    (he2 : Monoid.exponentType M 2 = c₁ + c₂)
    (he3 : Monoid.exponentType M 3 = c₁ + c₃)
    (he4 : Monoid.exponentType M 4 = c₁ + c₂ + c₄)
    (he6 : Monoid.exponentType M 6 = c₁ + c₂ + c₃ + c₆)
    (he12 : Monoid.exponentType M 12 = c₁ + c₂ + c₃ + c₄ + c₆ + c₁₂) :
    Monoid.orderType M 1 = c₁ ∧ Monoid.orderType M 2 = c₂ ∧ Monoid.orderType M 3 = c₃ ∧
      Monoid.orderType M 4 = c₄ ∧ Monoid.orderType M 6 = c₆ ∧ Monoid.orderType M 12 = c₁₂ ∧
      ∀ d, d ∉ ({1, 2, 3, 4, 6, 12} : Finset ℕ) → Monoid.orderType M d = 0 := by
  have hs1 : Monoid.orderType M 1 = c₁ :=
    (Monoid.orderType_one M).trans ((Monoid.exponentType_one M).symm.trans he1)
  have hsum : ∀ {m : ℕ} (hm : m ≠ 0) (ds : Finset ℕ),
      m.divisors = ds → Monoid.exponentType M m = ∑ d ∈ ds, Monoid.orderType M d := by
    intro m hm ds hds; rw [Monoid.exponentType_eq_sum_divisors hm, hds]
  have hs2 := hsum (by decide : 2 ≠ 0) {1, 2} (by decide)
  have hs3 := hsum (by decide : 3 ≠ 0) {1, 3} (by decide)
  have hs4 := hsum (by decide : 4 ≠ 0) {1, 2, 4} (by decide)
  have hs6 := hsum (by decide : 6 ≠ 0) {1, 2, 3, 6} (by decide)
  have hs12 := hsum (by decide : 12 ≠ 0) {1, 2, 3, 4, 6, 12} (by decide)
  simp only [he2, he3, he4, he6, he12, Finset.mem_insert, OfNat.one_ne_ofNat,
    Finset.mem_singleton, or_self, not_false_eq_true, Finset.sum_insert, Nat.reduceEqDiff,
    Finset.sum_singleton, hs1] at hs2 hs3 hs4 hs6 hs12
  refine ⟨hs1, by omega, by omega, by omega, by omega, by omega, fun d hd ↦ ?_⟩
  rw [Monoid.orderType_def]
  have hemp : Monoid.orderSlice d M = ∅ := by
    ext x
    simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
    intro hord
    have hmem : orderOf x ∈ (12 : ℕ).divisors :=
      Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one (h12 x), by decide⟩
    rw [show (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} by decide] at hmem
    exact hd (hord ▸ hmem)
  rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

private lemma orderType_directProd_theorem25 (n : ℕ) (hn : 2 ≤ n) :
    Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 1 = 1 ∧
      Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 2 = 2 ^ (2 * n) + 2 ^ n - 1 ∧
      Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 3 = 2 ∧
      Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 4 = 2 ^ (2 * n) - 2 ^ n ∧
      Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 6 =
        2 ^ (2 * n + 1) + 2 ^ (n + 1) - 2 ∧
      Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 12 =
        2 ^ (2 * n + 1) - 2 ^ (n + 1) ∧
      ∀ d, d ∉ ({1, 2, 3, 4, 6, 12} : Finset ℕ) →
        Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) d = 0 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg6, hg12⟩ := exponentType_theorem25G_values n hn
  have h12 : ∀ x : Theorem25G n hn × Multiplicative (ZMod 3), x ^ 12 = 1 := by
    rintro ⟨g, u⟩
    ext
    · change g ^ 12 = 1
      rw [show (12 : ℕ) = 4 * 3 by decide, pow_mul,
        pow_four_eq_one_of_esp (isExtraspecialPGroup_theorem25G n hn) g, one_pow]
    · change u ^ 12 = 1
      rw [show (12 : ℕ) = 3 * 4 by decide, pow_mul, cube_eq_one_zmod_three u, one_pow]
  have hp1 : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : n ≤ 2 * n)
  have hp2 : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by ring
  have hp3 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have h1n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  apply orderType_eq_of_exponentType_divisors_twelve h12
  · rw [Monoid.exponentType_prod, hg1, Monoid.exponentType_multiplicative_zmod]; decide
  · rw [Monoid.exponentType_prod, hg2, Monoid.exponentType_multiplicative_zmod,
      show Nat.gcd 2 3 = 1 by decide, mul_one]; omega
  · rw [Monoid.exponentType_prod, hg3, Monoid.exponentType_multiplicative_zmod]; decide
  · rw [Monoid.exponentType_prod, hg4, Monoid.exponentType_multiplicative_zmod,
      show Nat.gcd 4 3 = 1 by decide, mul_one]; omega
  · rw [Monoid.exponentType_prod, hg6, Monoid.exponentType_multiplicative_zmod,
      show Nat.gcd 6 3 = 3 by decide]; omega
  · rw [Monoid.exponentType_prod, hg12, Monoid.exponentType_multiplicative_zmod,
      show Nat.gcd 12 3 = 3 by decide]; omega

private lemma orderType_semidirect_theorem25 (n : ℕ) (hn : 2 ≤ n) :
    Monoid.orderType (Theorem25K n hn) 1 = 1 ∧
      Monoid.orderType (Theorem25K n hn) 2 = 2 ^ (2 * n) + 2 ^ n - 1 ∧
      Monoid.orderType (Theorem25K n hn) 3 = 8 ∧
      Monoid.orderType (Theorem25K n hn) 4 = 2 ^ (2 * n) - 2 ^ n ∧
      Monoid.orderType (Theorem25K n hn) 6 = 2 ^ (2 * n + 1) - 2 ^ (n + 2) - 8 ∧
      Monoid.orderType (Theorem25K n hn) 12 = 2 ^ (2 * n + 1) + 2 ^ (n + 2) ∧
      ∀ d, d ∉ ({1, 2, 3, 4, 6, 12} : Finset ℕ) →
        Monoid.orderType (Theorem25K n hn) d = 0 := by
  obtain ⟨hg1, hg2, hg3, hg4, hg6, hg12⟩ := exponentType_theorem25G_values n hn
  obtain ⟨hb1, hb2, hb4⟩ := exponentType_q8D8_pred_values n hn
  have hfib_one : ∀ m,
      Nat.card {g : Theorem25G n hn //
        (⟨g, (1 : Multiplicative (ZMod 3))⟩ : Theorem25K n hn) ^ m = 1} =
      Monoid.exponentType (Theorem25G n hn) m := fun m ↦ by
    rw [Monoid.exponentType_def]
    refine Nat.card_congr ⟨fun x ↦ ⟨x.1, ?_⟩, fun x ↦ ⟨x.1, ?_⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    · have h := ((SemidirectProduct.pow_eq_one_iff _ m).mp x.2).1
      rwa [SemidirectProduct.pow_of_mem_ker (MonoidHom.mem_ker.mpr (map_one _))] at h
    · rw [SemidirectProduct.pow_of_mem_ker (MonoidHom.mem_ker.mpr (map_one _))]
      exact SemidirectProduct.ext x.2 (one_pow m)
  have hfib_empty : ∀ {u : Multiplicative (ZMod 3)} {m : ℕ}, u ≠ 1 → ¬ 3 ∣ m →
      Nat.card {g : Theorem25G n hn // (⟨g, u⟩ : Theorem25K n hn) ^ m = 1} = 0 := by
    intro u m hu hm
    have : IsEmpty {g : Theorem25G n hn // (⟨g, u⟩ : Theorem25K n hn) ^ m = 1} := by
      refine ⟨fun x ↦ hm ?_⟩
      have hu_m : u ^ m = 1 := ((SemidirectProduct.pow_eq_one_iff _ m).mp x.2).2
      rcases (zmod_three_cases u).resolve_left hu with rfl | rfl
      · rw [← ofAdd_nsmul, ← ofAdd_zero, Equiv.apply_eq_iff_eq, nsmul_eq_mul, mul_one,
          ZMod.natCast_eq_zero_iff] at hu_m
        exact hu_m
      · have h2u : IsUnit (2 : ZMod 3) := by decide
        rw [← ofAdd_nsmul, ← ofAdd_zero, Equiv.apply_eq_iff_eq, nsmul_eq_mul,
          h2u.mul_left_eq_zero, ZMod.natCast_eq_zero_iff] at hu_m
        exact hu_m
    exact Nat.card_of_isEmpty
  have hfib_u1 : ∀ k : ℕ,
      Nat.card {g : Theorem25G n hn //
        (⟨g, Multiplicative.ofAdd (1 : ZMod 3)⟩ : Theorem25K n hn) ^ (3 * k) = 1} =
      4 * Monoid.exponentType (Q8D8CentralPow (n - 1)) k :=
    fiber_card_from_norm n hn (Multiplicative.ofAdd 1)
      (fun a ↦ a * q8RotAut a * (q8RotAut ^ 2) a)
      q8_norm_one_cases q8_norm_one_counts.1 q8_norm_one_counts.2 (semidirect_cube_ofAdd_one n hn)
  have hfib_u2 : ∀ k : ℕ,
      Nat.card {g : Theorem25G n hn //
        (⟨g, Multiplicative.ofAdd (2 : ZMod 3)⟩ : Theorem25K n hn) ^ (3 * k) = 1} =
      4 * Monoid.exponentType (Q8D8CentralPow (n - 1)) k :=
    fiber_card_from_norm n hn (Multiplicative.ofAdd 2)
      (fun a ↦ a * (q8RotAut ^ 2) a * q8RotAut a)
      q8_norm_two_cases q8_norm_two_counts.1 q8_norm_two_counts.2 (semidirect_cube_ofAdd_two n hn)
  have hsum_fib : ∀ m, Monoid.exponentType (Theorem25K n hn) m =
      Monoid.exponentType (Theorem25G n hn) m +
        Nat.card {g : Theorem25G n hn //
          (⟨g, Multiplicative.ofAdd (1 : ZMod 3)⟩ : Theorem25K n hn) ^ m = 1} +
        Nat.card {g : Theorem25G n hn //
          (⟨g, Multiplicative.ofAdd (2 : ZMod 3)⟩ : Theorem25K n hn) ^ m = 1} := by
    intro m
    rw [SemidirectProduct.exponentType_eq_sum_fibers,
      show (Finset.univ : Finset (Multiplicative (ZMod 3))) =
        {1, Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (2 : ZMod 3)} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hfib_one, add_assoc]
  have hp_pred1 : 2 ^ (2 * n) = 4 * 2 ^ (2 * (n - 1)) := by
    rw [show 2 * n = 2 + 2 * (n - 1) by omega, pow_add]; norm_num
  have hp_pred2 : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
    rw [show n + 1 = 2 + (n - 1) by omega, pow_add]; norm_num
  have hp_pred3 : 2 ^ (2 * n + 1) = 4 * 2 ^ (2 * (n - 1) + 1) := by
    rw [show 2 * n + 1 = 2 + (2 * (n - 1) + 1) by omega, pow_add]; norm_num
  have hp1 : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : n ≤ 2 * n)
  have hp2 : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by ring
  have hp3 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hp4 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have h1n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hp6_pos : 2 ^ (n + 2) + 8 ≤ 2 ^ (2 * n + 1) := by
    have hle1 : 2 ^ (n + 3) ≤ 2 ^ (2 * n + 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : n + 3 ≤ 2 * n + 1)
    have hle1' : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by ring
    have hle2 : 8 ≤ 2 ^ (n + 2) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ n + 2)
    omega
  have he12_val : Monoid.exponentType (Theorem25K n hn) 12 = 3 * 2 ^ (2 * n + 1) := by
    rw [hsum_fib 12, hg12, show (12 : ℕ) = 3 * 4 by decide,
      hfib_u1 4, hfib_u2 4, hb4]
    omega
  have h12 : ∀ x : Theorem25K n hn, x ^ 12 = 1 := by
    classical
    let _ := Fintype.ofFinite (Theorem25K n hn)
    have hcardK : Fintype.card (Theorem25K n hn) = 3 * 2 ^ (2 * n + 1) := by
      rw [← Nat.card_eq_fintype_card,
        Nat.card_congr (SemidirectProduct.equivProd :
          Theorem25K n hn ≃ Theorem25G n hn × Multiplicative (ZMod 3)),
        Nat.card_prod, natCard_theorem25G n hn, natCard_multiplicative_zmod_three, mul_comm]
    let s : Finset (Theorem25K n hn) := Finset.univ.filter fun x ↦ x ^ 12 = 1
    have hs_card : s.card = Fintype.card (Theorem25K n hn) := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      have hcongr : Nat.card s = Monoid.exponentType (Theorem25K n hn) 12 := by
        rw [Monoid.exponentType_def, Monoid.powSolSet_def]
        exact Nat.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
          fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hcongr, he12_val, hcardK]
    have huniv : s = Finset.univ := Finset.eq_univ_of_card s hs_card
    intro x
    have hx : x ∈ s := huniv ▸ Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  apply orderType_eq_of_exponentType_divisors_twelve h12
  · rw [hsum_fib 1, hg1, hfib_empty (by decide) (by decide), hfib_empty (by decide) (by decide)]
  · rw [hsum_fib 2, hg2, hfib_empty (by decide) (by decide), hfib_empty (by decide) (by decide)]
    omega
  · have h31 : ∀ (u : Multiplicative (ZMod 3)) (g : Theorem25G n hn),
        (⟨g, u⟩ : Theorem25K n hn) ^ 3 = (⟨g, u⟩ : Theorem25K n hn) ^ (3 * 1) :=
      fun _ _ ↦ by rw [Nat.mul_one]
    rw [hsum_fib 3, hg3]
    simp_rw [h31]
    rw [hfib_u1 1, hfib_u2 1, hb1]
  · rw [hsum_fib 4, hg4, hfib_empty (by decide) (by decide), hfib_empty (by decide) (by decide)]
    omega
  · rw [hsum_fib 6, hg6, show (6 : ℕ) = 3 * 2 by decide,
      hfib_u1 2, hfib_u2 2, hb2]
    omega
  · rw [he12_val]
    omega

private lemma orderSequence_eq_replicate_six {M : Type*} [Group M] [Finite M]
    {c₁ c₂ c₃ c₄ c₆ c₁₂ : ℕ}
    (ho1 : Monoid.orderType M 1 = c₁) (ho2 : Monoid.orderType M 2 = c₂)
    (ho3 : Monoid.orderType M 3 = c₃) (ho4 : Monoid.orderType M 4 = c₄)
    (ho6 : Monoid.orderType M 6 = c₆) (ho12 : Monoid.orderType M 12 = c₁₂)
    (hother : ∀ d, d ∉ ({1, 2, 3, 4, 6, 12} : Finset ℕ) → Monoid.orderType M d = 0) :
    Group.orderSequence M =
      List.replicate c₁ 1 ++ List.replicate c₂ 2 ++ List.replicate c₃ 3 ++
        List.replicate c₄ 4 ++ List.replicate c₆ 6 ++ List.replicate c₁₂ 12 := by
  let L : List ℕ := List.replicate c₁ 1 ++ List.replicate c₂ 2 ++ List.replicate c₃ 3 ++
    List.replicate c₄ 4 ++ List.replicate c₆ 6 ++ List.replicate c₁₂ 12
  have hpair : L.Pairwise (· ≤ ·) := by
    dsimp [L]
    simp only [List.pairwise_append, List.pairwise_replicate, List.mem_append]
    refine ⟨⟨⟨⟨⟨Or.inr le_rfl, Or.inr le_rfl, ?_⟩, Or.inr le_rfl, ?_⟩, Or.inr le_rfl, ?_⟩,
      Or.inr le_rfl, ?_⟩, Or.inr le_rfl, ?_⟩
    · intro a ha b hb; rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]; decide
    · intro a ha b hb; rw [List.eq_of_mem_replicate hb]
      rcases ha with h | h <;> rw [List.eq_of_mem_replicate h] <;> decide
    · intro a ha b hb; rw [List.eq_of_mem_replicate hb]
      rcases ha with (h | h) | h <;> rw [List.eq_of_mem_replicate h] <;> decide
    · intro a ha b hb; rw [List.eq_of_mem_replicate hb]
      rcases ha with ((h | h) | h) | h <;> rw [List.eq_of_mem_replicate h] <;> decide
    · intro a ha b hb; rw [List.eq_of_mem_replicate hb]
      rcases ha with (((h | h) | h) | h) | h <;> rw [List.eq_of_mem_replicate h] <;> decide
  have hperm : List.Perm (Group.orderSequence M) L := by
    rw [List.perm_iff_count]
    intro d
    rw [Group.count_orderSequence]
    dsimp [L]
    simp only [List.count_append, List.count_replicate]
    rcases eq_or_ne d 1 with rfl | h1; · simp [ho1]
    rcases eq_or_ne d 2 with rfl | h2; · simp [ho2]
    rcases eq_or_ne d 3 with rfl | h3; · simp [ho3]
    rcases eq_or_ne d 4 with rfl | h4; · simp [ho4]
    rcases eq_or_ne d 6 with rfl | h6; · simp [ho6]
    rcases eq_or_ne d 12 with rfl | h12; · simp [ho12]
    have hnot : d ∉ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by simp [h1, h2, h3, h4, h6, h12]
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h6, Ne.symm h12, hother d hnot]
  exact hperm.eq_of_pairwise' (Group.pairwise_orderSequence M) hpair

private lemma getElem_replicate_six_three {c₁ c₂ c₃ c₄ c₆ c₁₂ i : ℕ}
    (hlo : c₁ + c₂ ≤ i) (hhi : i < c₁ + c₂ + c₃) :
    (List.replicate c₁ 1 ++ List.replicate c₂ 2 ++ List.replicate c₃ 3 ++
      List.replicate c₄ 4 ++ List.replicate c₆ 6 ++ List.replicate c₁₂ 12)[i]'(by
      simp only [List.length_append, List.length_replicate]; omega) = 3 := by
  simp only [List.append_assoc]
  iterate 2 rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]

private lemma getElem_replicate_six_four {c₁ c₂ c₃ c₄ c₆ c₁₂ i : ℕ}
    (hlo : c₁ + c₂ + c₃ ≤ i) (hhi : i < c₁ + c₂ + c₃ + c₄) :
    (List.replicate c₁ 1 ++ List.replicate c₂ 2 ++ List.replicate c₃ 3 ++
      List.replicate c₄ 4 ++ List.replicate c₆ 6 ++ List.replicate c₁₂ 12)[i]'(by
      simp only [List.length_append, List.length_replicate]; omega) = 4 := by
  simp only [List.append_assoc]
  iterate 3 rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]

private lemma getElem_replicate_six_six {c₁ c₂ c₃ c₄ c₆ c₁₂ i : ℕ}
    (hlo : c₁ + c₂ + c₃ + c₄ ≤ i) (hhi : i < c₁ + c₂ + c₃ + c₄ + c₆) :
    (List.replicate c₁ 1 ++ List.replicate c₂ 2 ++ List.replicate c₃ 3 ++
      List.replicate c₄ 4 ++ List.replicate c₆ 6 ++ List.replicate c₁₂ 12)[i]'(by
      simp only [List.length_append, List.length_replicate]; omega) = 6 := by
  simp only [List.append_assoc]
  iterate 4 rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]

private lemma getElem_replicate_six_twelve {c₁ c₂ c₃ c₄ c₆ c₁₂ i : ℕ}
    (hlo : c₁ + c₂ + c₃ + c₄ + c₆ ≤ i) (hhi : i < c₁ + c₂ + c₃ + c₄ + c₆ + c₁₂) :
    (List.replicate c₁ 1 ++ List.replicate c₂ 2 ++ List.replicate c₃ 3 ++
      List.replicate c₄ 4 ++ List.replicate c₆ 6 ++ List.replicate c₁₂ 12)[i]'(by
      simp only [List.length_append, List.length_replicate]; omega) = 12 := by
  simp only [List.append_assoc]
  iterate 5 rw [List.getElem_append_right (by simp; omega)]
  rw [List.getElem_replicate]

/-- **Theorem 2.5(iii)**: Exact order types and order sequences of $G \times H$ and
$K = G \rtimes_\varphi H$ ($n \ge 2$), showing that neither order sequence dominates the other
and $\mathrm{os}(G \times H)$ does not strongly dominate $\mathrm{os}(K)$. -/
theorem theorem25_iii (n : ℕ) (hn : 2 ≤ n) :
    (Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 1 = 1 ∧
      Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 2 = 2 ^ (2 * n) + 2 ^ n - 1 ∧
      Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 3 = 2 ∧
      Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 4 = 2 ^ (2 * n) - 2 ^ n ∧
      Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 6 =
        2 ^ (2 * n + 1) + 2 ^ (n + 1) - 2 ∧
      Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) 12 =
        2 ^ (2 * n + 1) - 2 ^ (n + 1) ∧
      ∀ d, d ∉ ({1, 2, 3, 4, 6, 12} : Finset ℕ) →
        Monoid.orderType (Theorem25G n hn × Multiplicative (ZMod 3)) d = 0) ∧
    (Monoid.orderType (Theorem25K n hn) 1 = 1 ∧
      Monoid.orderType (Theorem25K n hn) 2 = 2 ^ (2 * n) + 2 ^ n - 1 ∧
      Monoid.orderType (Theorem25K n hn) 3 = 8 ∧
      Monoid.orderType (Theorem25K n hn) 4 = 2 ^ (2 * n) - 2 ^ n ∧
      Monoid.orderType (Theorem25K n hn) 6 = 2 ^ (2 * n + 1) - 2 ^ (n + 2) - 8 ∧
      Monoid.orderType (Theorem25K n hn) 12 = 2 ^ (2 * n + 1) + 2 ^ (n + 2) ∧
      ∀ d, d ∉ ({1, 2, 3, 4, 6, 12} : Finset ℕ) →
        Monoid.orderType (Theorem25K n hn) d = 0) ∧
    Group.orderSequence (Theorem25G n hn × Multiplicative (ZMod 3)) =
      List.replicate 1 1 ++
        List.replicate (2 ^ (2 * n) + 2 ^ n - 1) 2 ++
        List.replicate 2 3 ++
        List.replicate (2 ^ (2 * n) - 2 ^ n) 4 ++
        List.replicate (2 ^ (2 * n + 1) + 2 ^ (n + 1) - 2) 6 ++
        List.replicate (2 ^ (2 * n + 1) - 2 ^ (n + 1)) 12 ∧
    Group.orderSequence (Theorem25K n hn) =
      List.replicate 1 1 ++
        List.replicate (2 ^ (2 * n) + 2 ^ n - 1) 2 ++
        List.replicate 8 3 ++
        List.replicate (2 ^ (2 * n) - 2 ^ n) 4 ++
        List.replicate (2 ^ (2 * n + 1) - 2 ^ (n + 2) - 8) 6 ++
        List.replicate (2 ^ (2 * n + 1) + 2 ^ (n + 2)) 12 ∧
    ¬ Group.osDominates (Theorem25G n hn × Multiplicative (ZMod 3)) (Theorem25K n hn) ∧
    ¬ Group.osDominates (Theorem25K n hn) (Theorem25G n hn × Multiplicative (ZMod 3)) ∧
    ¬ Group.osStronglyDominates (Theorem25G n hn × Multiplicative (ZMod 3)) (Theorem25K n hn) := by
  have hGH := orderType_directProd_theorem25 n hn
  have hK := orderType_semidirect_theorem25 n hn
  have hosGH := orderSequence_eq_replicate_six hGH.1 hGH.2.1 hGH.2.2.1 hGH.2.2.2.1 hGH.2.2.2.2.1
    hGH.2.2.2.2.2.1 hGH.2.2.2.2.2.2
  have hosK := orderSequence_eq_replicate_six hK.1 hK.2.1 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2.1
    hK.2.2.2.2.2.1 hK.2.2.2.2.2.2
  have hp1 : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : n ≤ 2 * n)
  have hp2 : 2 ^ (2 * n + 1) = 2 * 2 ^ (2 * n) := by ring
  have hp3 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hp4 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have h1n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hp4_pos : 1 ≤ 2 ^ (2 * n) - 2 ^ n := by
    have : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ n)
    have : 2 ^ (n + 1) ≤ 2 ^ (2 * n) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : n + 1 ≤ 2 * n)
    omega
  have hp6_pos : 2 ^ (n + 2) + 8 ≤ 2 ^ (2 * n + 1) := by
    have : 8 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ n + 2)
    have : 2 ^ (n + 3) ≤ 2 ^ (2 * n + 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : n + 3 ≤ 2 * n + 1)
    have : 2 ^ (n + 3) = 2 * 2 ^ (n + 2) := by ring
    omega
  have hlenGH : (Group.orderSequence (Theorem25G n hn × Multiplicative (ZMod 3))).length =
      3 * 2 ^ (2 * n + 1) := by
    rw [hosGH]; simp only [List.length_append, List.length_replicate]; omega
  have hlenK : (Group.orderSequence (Theorem25K n hn)).length = 3 * 2 ^ (2 * n + 1) := by
    rw [hosK]; simp only [List.length_append, List.length_replicate]; omega
  have hnotDom1 :
      ¬ Group.osDominates (Theorem25G n hn × Multiplicative (ZMod 3)) (Theorem25K n hn) := by
    intro hdom
    rw [Group.osDominates_iff_getElem] at hdom
    let j : ℕ := 2 ^ (2 * n + 2) - 2 ^ (n + 2)
    have hp2n2 : 2 ^ (2 * n + 2) = 2 * 2 ^ (2 * n + 1) := by ring
    have h16 : 16 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ n + 2)
    have hgetGH : (Group.orderSequence (Theorem25G n hn × Multiplicative (ZMod 3)))[j]'(by
        rw [hlenGH]; omega) = 6 := by
      simp only [hosGH]; exact getElem_replicate_six_six (by omega) (by omega)
    have hgetK : (Group.orderSequence (Theorem25K n hn))[j]'(by rw [hlenK]; omega) = 12 := by
      simp only [hosK]; exact getElem_replicate_six_twelve (by omega) (by omega)
    have hle := hdom.2 j (by rw [hlenGH]; omega) (by rw [hlenK]; omega)
    omega
  have hnotDom2 :
      ¬ Group.osDominates (Theorem25K n hn) (Theorem25G n hn × Multiplicative (ZMod 3)) := by
    intro hdom
    rw [Group.osDominates_iff_getElem] at hdom
    let i : ℕ := 2 ^ (2 * n) + 2 ^ n + 2
    have hgetGH : (Group.orderSequence (Theorem25G n hn × Multiplicative (ZMod 3)))[i]'(by
        rw [hlenGH]; omega) = 4 := by
      simp only [hosGH]; exact getElem_replicate_six_four (by omega) (by omega)
    have hgetK : (Group.orderSequence (Theorem25K n hn))[i]'(by rw [hlenK]; omega) = 3 := by
      simp only [hosK]; exact getElem_replicate_six_three (by omega) (by omega)
    have hle := hdom.2 i (by rw [hlenK]; omega) (by rw [hlenGH]; omega)
    omega
  exact ⟨hGH, hK, hosGH, hosK, hnotDom1, hnotDom2,
    Group.not_osStronglyDominates_of_not_osDominates hnotDom1⟩
private lemma card_theorem25_groups (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (Theorem25G n hn × Multiplicative (ZMod 3)) = 3 * 2 ^ (2 * n + 1) ∧
      Nat.card (Theorem25K n hn) = 3 * 2 ^ (2 * n + 1) := by
  have h1 : Nat.card (Theorem25G n hn × Multiplicative (ZMod 3)) = 3 * 2 ^ (2 * n + 1) := by
    rw [Nat.card_prod, natCard_theorem25G, natCard_multiplicative_zmod_three, mul_comm]
  exact ⟨h1, by rw [Nat.card_congr (SemidirectProduct.equivProd :
    Theorem25K n hn ≃ Theorem25G n hn × Multiplicative (ZMod 3)), h1]⟩
/-- Section 2 table specialization for $n = 2$ ($|G \times H| = |K| = 96$):
$\mathrm{os}(G \times H) = ((1, 1), (2, 19), (3, 2), (4, 12), (6, 38), (12, 24))$ and
$\mathrm{os}(K) = ((1, 1), (2, 19), (3, 8), (4, 12), (6, 8), (12, 48))$. -/
theorem theorem25_table_n2 :
    Nat.card (Theorem25G 2 (by decide) × Multiplicative (ZMod 3)) = 96 ∧
      Nat.card (Theorem25K 2 (by decide)) = 96 ∧
      Group.orderSequence (Theorem25G 2 (by decide) × Multiplicative (ZMod 3)) =
        List.replicate 1 1 ++ List.replicate 19 2 ++ List.replicate 2 3 ++
          List.replicate 12 4 ++ List.replicate 38 6 ++ List.replicate 24 12 ∧
      Group.orderSequence (Theorem25K 2 (by decide)) =
        List.replicate 1 1 ++ List.replicate 19 2 ++ List.replicate 8 3 ++
          List.replicate 12 4 ++ List.replicate 8 6 ++ List.replicate 48 12 ∧
      ¬ Group.osDominates (Theorem25G 2 (by decide) × Multiplicative (ZMod 3))
        (Theorem25K 2 (by decide)) ∧
      ¬ Group.osDominates (Theorem25K 2 (by decide))
        (Theorem25G 2 (by decide) × Multiplicative (ZMod 3)) ∧
      ¬ Group.osStronglyDominates (Theorem25G 2 (by decide) × Multiplicative (ZMod 3))
        (Theorem25K 2 (by decide)) := by
  obtain ⟨_, _, hosGH, hosK, h1, h2, h3⟩ := theorem25_iii 2 (by decide)
  obtain ⟨hc1, hc2⟩ := card_theorem25_groups 2 (by decide)
  norm_num at hosGH hosK
  exact ⟨by omega, by omega, hosGH, hosK, h1, h2, h3⟩
/-- Section 2 table specialization for $n = 3$ ($|G \times H| = |K| = 384$):
$\mathrm{os}(G \times H) = ((1, 1), (2, 71), (3, 2), (4, 56), (6, 142), (12, 112))$ and
$\mathrm{os}(K) = ((1, 1), (2, 71), (3, 8), (4, 56), (6, 88), (12, 160))$. -/
theorem theorem25_table_n3 :
    Nat.card (Theorem25G 3 (by decide) × Multiplicative (ZMod 3)) = 384 ∧
      Nat.card (Theorem25K 3 (by decide)) = 384 ∧
      Group.orderSequence (Theorem25G 3 (by decide) × Multiplicative (ZMod 3)) =
        List.replicate 1 1 ++ List.replicate 71 2 ++ List.replicate 2 3 ++
          List.replicate 56 4 ++ List.replicate 142 6 ++ List.replicate 112 12 ∧
      Group.orderSequence (Theorem25K 3 (by decide)) =
        List.replicate 1 1 ++ List.replicate 71 2 ++ List.replicate 8 3 ++
          List.replicate 56 4 ++ List.replicate 88 6 ++ List.replicate 160 12 ∧
      ¬ Group.osDominates (Theorem25G 3 (by decide) × Multiplicative (ZMod 3))
        (Theorem25K 3 (by decide)) ∧
      ¬ Group.osDominates (Theorem25K 3 (by decide))
        (Theorem25G 3 (by decide) × Multiplicative (ZMod 3)) ∧
      ¬ Group.osStronglyDominates (Theorem25G 3 (by decide) × Multiplicative (ZMod 3))
        (Theorem25K 3 (by decide)) := by
  obtain ⟨_, _, hosGH, hosK, h1, h2, h3⟩ := theorem25_iii 3 (by decide)
  obtain ⟨hc1, hc2⟩ := card_theorem25_groups 3 (by decide)
  simp only [show 2 ^ (2 * 3) + 2 ^ 3 - 1 = 71 by decide, show 2 ^ (2 * 3) - 2 ^ 3 = 56 by decide,
    show 2 ^ (2 * 3 + 1) + 2 ^ (3 + 1) - 2 = 142 by decide,
    show 2 ^ (2 * 3 + 1) - 2 ^ (3 + 1) = 112 by decide,
    show 2 ^ (2 * 3 + 1) - 2 ^ (3 + 2) - 8 = 88 by decide,
    show 2 ^ (2 * 3 + 1) + 2 ^ (3 + 2) = 160 by decide] at hosGH hosK
  exact ⟨by omega, by omega, hosGH, hosK, h1, h2, h3⟩
/-- Section 2 table specialization for $n = 4$ ($|G \times H| = |K| = 1536$):
$\mathrm{os}(G \times H) = ((1, 1), (2, 271), (3, 2), (4, 240), (6, 542), (12, 480))$ and
$\mathrm{os}(K) = ((1, 1), (2, 271), (3, 8), (4, 240), (6, 440), (12, 576))$. -/
theorem theorem25_table_n4 :
    Nat.card (Theorem25G 4 (by decide) × Multiplicative (ZMod 3)) = 1536 ∧
      Nat.card (Theorem25K 4 (by decide)) = 1536 ∧
      Group.orderSequence (Theorem25G 4 (by decide) × Multiplicative (ZMod 3)) =
        List.replicate 1 1 ++ List.replicate 271 2 ++ List.replicate 2 3 ++
          List.replicate 240 4 ++ List.replicate 542 6 ++ List.replicate 480 12 ∧
      Group.orderSequence (Theorem25K 4 (by decide)) =
        List.replicate 1 1 ++ List.replicate 271 2 ++ List.replicate 8 3 ++
          List.replicate 240 4 ++ List.replicate 440 6 ++ List.replicate 576 12 ∧
      ¬ Group.osDominates (Theorem25G 4 (by decide) × Multiplicative (ZMod 3))
        (Theorem25K 4 (by decide)) ∧
      ¬ Group.osDominates (Theorem25K 4 (by decide))
        (Theorem25G 4 (by decide) × Multiplicative (ZMod 3)) ∧
      ¬ Group.osStronglyDominates (Theorem25G 4 (by decide) × Multiplicative (ZMod 3))
        (Theorem25K 4 (by decide)) := by
  obtain ⟨_, _, hosGH, hosK, h1, h2, h3⟩ := theorem25_iii 4 (by decide)
  obtain ⟨hc1, hc2⟩ := card_theorem25_groups 4 (by decide)
  simp only [show 2 ^ (2 * 4) + 2 ^ 4 - 1 = 271 by decide, show 2 ^ (2 * 4) - 2 ^ 4 = 240 by decide,
    show 2 ^ (2 * 4 + 1) + 2 ^ (4 + 1) - 2 = 542 by decide,
    show 2 ^ (2 * 4 + 1) - 2 ^ (4 + 1) = 480 by decide,
    show 2 ^ (2 * 4 + 1) - 2 ^ (4 + 2) - 8 = 440 by decide,
    show 2 ^ (2 * 4 + 1) + 2 ^ (4 + 2) = 576 by decide] at hosGH hosK
  exact ⟨by omega, by omega, hosGH, hosK, h1, h2, h3⟩
end OrderCountsAndDomination
end Papers.arxiv_2610_24950
end
