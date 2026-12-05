module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Alonso, Cristóbal Rivas, "Free product
   of bi-orderable group is bi-orderable: A simple dynamical proof", arXiv:2606.13838,
   https://arxiv.org/abs/2606.13838. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13838.Preliminaries

/-!
# Section 4: An Invariant Burns–Hale Theorem and Reduction to Countable Subgroups

This file formalizes Section 4 of Alonso–Rivas (`arXiv:2606.13838`) under standard Lean axioms:

1. **Automorphism-orbit subgroups**: for a group automorphism `φ : G ≃* G` and subgroup `H ≤ G`,
   the $\varphi$-invariant subgroup $H^\varphi = \langle \varphi^n(H) \mid n \in \mathbb{Z} \rangle$
   (`autOrbitSubgroup`), countability when `H` is countable, the restricted automorphism
   `autOrbitRestrict`, and forward restriction of $\varphi$-invariant bi-positive cones.
2. **Invariant Burns–Hale compactness theorem**: `G` admits a $\varphi$-invariant bi-order
   (equivalently, $\varphi$-invariant bi-positive cone) if and only if for every countable subgroup
   `H ≤ G`, `autOrbitSubgroup φ H` admits an `autOrbitRestrict φ H`-invariant bi-order, proved via
   compactness of the Cantor cube `G → Bool` and connection to `boIndicatorSet G`.
3. **Countable factor-subgroup reduction for free products**: every countable subgroup
   `H ≤ A ∗ B` is contained in `(Monoid.Coprod.map H_A.subtype H_B.subtype).range` for countable
   subgroups `H_A ≤ A` and `H_B ≤ B`, and the `(f ∗ g)`-orbit closure satisfies
   `autOrbitSubgroup (MulEquiv.coprodCongr f g) H ≤ ...`.
4. **Simultaneous extension and invariance transfer for `A ∗ B`**: compactness transfer lifting
   extending and automorphism-invariant bi-positive cones from countable subgroups `H_A ≤ A` and
   `H_B ≤ B` to all of `A ∗ B`.

## Main declarations

- `autOrbitSubgroup`, `autOrbitSubgroup_def`, `le_autOrbitSubgroup`, `autOrbitSubgroup_mono`,
  `map_autOrbitSubgroup`, `map_symm_autOrbitSubgroup`, `countable_autOrbitSubgroup`,
  `autOrbitRestrict`, `coe_autOrbitRestrict_apply`, `coe_autOrbitRestrict_symm_apply`,
  `isBiPositiveCone_invariant_preimage_autOrbitSubgroup`.
- `exists_biPositiveCone_invariant_of_countable_subgroups`,
  `exists_biPositiveCone_invariant_iff_countable_subgroups`,
  `exists_biOrder_invariant_of_countable_subgroups`,
  `exists_biOrder_invariant_iff_countable_subgroups`.
- `exists_countable_factor_subgroups_of_countable_coprod`,
  `autOrbitSubgroup_coprod_range`, `autOrbitSubgroup_coprod_le`.
- `subgroup_mulLeftStrictMono`, `subgroup_mulRightStrictMono`,
  `exists_biPositiveCone_coprod_extending_invariant_of_countable`.

## Source correspondence

Corresponds to `Biorders_V6.tex` (`\label{sec uncountable}`,
lines 790–821):
- Lines 800–801: `autOrbitSubgroup`, `countable_autOrbitSubgroup`, `autOrbitRestrict`,
  `isBiPositiveCone_invariant_preimage_autOrbitSubgroup`.
- Theorem 4.1 (`\label{teo invariant Burns Hale}`, lines 802–808):
  `exists_biPositiveCone_invariant_of_countable_subgroups`,
  `exists_biOrder_invariant_of_countable_subgroups`,
  `exists_biOrder_invariant_iff_countable_subgroups`.
- Lines 817–819: `exists_countable_factor_subgroups_of_countable_coprod`,
  `autOrbitSubgroup_coprod_range`, `autOrbitSubgroup_coprod_le`.
- Lines 817–821 (compactness transfer for simultaneous extension and automorphism invariance on
  `A ∗ B`): `exists_biPositiveCone_coprod_extending_invariant_of_countable`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Monoid.Coprod Topology

namespace Papers.arxiv_2606_13838

/-! ### Countability and compactness helper lemmas -/

section Helpers

private lemma countable_subgroup_closure {G : Type*} [Group G] {S : Set G} (hS : S.Countable) :
    Countable (Subgroup.closure S) := by
  have _ : Countable ↥S := hS.to_subtype
  let eval : List (↥S × Bool) → G := fun l ↦
    List.prod (l.map fun p ↦ if p.2 then p.1.1 else p.1.1⁻¹)
  let K : Subgroup G :=
    { carrier := Set.range eval
      mul_mem' := by
        rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩
        exact ⟨l₁ ++ l₂, by simp [eval, List.map_append, List.prod_append]⟩
      one_mem' := ⟨[], by simp [eval]⟩
      inv_mem' := by
        rintro _ ⟨l, rfl⟩
        refine ⟨(l.map fun p ↦ (p.1, !p.2)).reverse, ?_⟩
        induction l with
        | nil => simp [eval]
        | cons hd tl ih =>
          simp only [eval, List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
            List.map_append, List.prod_append] at ih ⊢
          rw [ih]
          cases hd.2 <;> simp }
  have hle : Subgroup.closure S ≤ K := Subgroup.closure_le K |>.mpr fun s hs ↦
    ⟨[(⟨s, hs⟩, true)], by simp [eval]⟩
  have hsurj : Function.Surjective
      (fun l : List (↥S × Bool) ↦
        let _ := Classical.propDecidable
        if h : eval l ∈ Subgroup.closure S then (⟨eval l, h⟩ : Subgroup.closure S) else 1) := by
    rintro ⟨x, hx⟩
    obtain ⟨l, hl⟩ := hle hx
    refine ⟨l, ?_⟩
    dsimp only
    split_ifs with hmem
    · exact Subtype.ext hl
    · exact absurd (hl ▸ hx) hmem
  exact hsurj.countable

private lemma countable_finset_sup_subgroup {G ι : Type*} [Group G] (s : Finset ι)
    (f : ι → Subgroup G) (hf : ∀ i ∈ s, Countable (f i)) :
    Countable ↥(s.sup f) := by
  have hsup : s.sup f = Subgroup.closure (⋃ i : s, (f i.1 : Set G)) := by
    refine le_antisymm ?_ (Subgroup.closure_le _ |>.mpr (Set.iUnion_subset fun i x hx ↦ ?_))
    · exact Finset.sup_le fun i hi x hx ↦
        Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)
    · exact Finset.le_sup (f := f) i.2 hx
  rw [hsup]
  refine countable_subgroup_closure (Set.countable_iUnion fun i ↦ ?_)
  exact (Set.countable_coe_iff.mp (hf i.1 i.2))

private lemma isClosed_isBiPositiveCone_preimage {K G : Type*} [Group K] (ι : K → G) :
    IsClosed {χ : G → Bool | Group.IsBiPositiveCone {x : K | χ (ι x) = true}} := by
  have heq : {χ : G → Bool | Group.IsBiPositiveCone {x : K | χ (ι x) = true}} =
      (⋂ (a : K) (b : K),
        {χ : G → Bool | χ (ι a) = false} ∪
          ({χ | χ (ι b) = false} ∪ {χ | χ (ι (a * b)) = true})) ∩
      {χ : G → Bool | χ (ι 1) = false} ∩
      (⋂ x : K,
        {χ : G → Bool | x = 1} ∪ {χ | χ (ι x) = true} ∪ {χ | χ (ι x⁻¹) = true}) ∩
      (⋂ (g : K) (a : K),
        {χ : G → Bool | χ (ι a) = false} ∪ {χ | χ (ι (g * a * g⁻¹)) = true}) := by
    ext χ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq,
      Group.isBiPositiveCone_iff, Group.isLeftPositiveCone_iff]
    constructor
    · rintro ⟨⟨hmul, h1, htri⟩, hconj⟩
      refine ⟨⟨⟨fun a b ↦ ?_, by simpa using h1⟩, fun x ↦ ?_⟩, fun g a ↦ ?_⟩
      · by_cases ha : χ (ι a) = true
        · by_cases hb : χ (ι b) = true
          · exact Or.inr (Or.inr (hmul ha hb))
          · exact Or.inr (Or.inl (Bool.eq_false_iff.mpr hb))
        · exact Or.inl (Bool.eq_false_iff.mpr ha)
      · rcases htri x with rfl | hx | hxinv
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hxinv
      · by_cases ha : χ (ι a) = true
        · exact Or.inr (hconj g ha)
        · exact Or.inl (Bool.eq_false_iff.mpr ha)
    · rintro ⟨⟨⟨hmul, h1⟩, htri⟩, hconj⟩
      refine ⟨⟨fun {a b} ha hb ↦ ?_, by simpa using h1, fun x ↦ ?_⟩, fun g {a} ha ↦ ?_⟩
      · rcases hmul a b with ha' | hb' | hab
        · exact False.elim (by rw [ha] at ha'; cases ha')
        · exact False.elim (by rw [hb] at hb'; cases hb')
        · exact hab
      · rcases htri x with (hx1 | hx) | hxinv
        · exact Or.inl hx1
        · exact Or.inr (Or.inl hx)
        · exact Or.inr (Or.inr hxinv)
      · rcases hconj g a with ha' | hga
        · exact False.elim (by rw [ha] at ha'; cases ha')
        · exact hga
  have hcl_eq : ∀ (x : G) (b : Bool), IsClosed {χ : G → Bool | χ x = b} := fun x b ↦
    isClosed_eq (continuous_apply x) continuous_const
  rw [heq]
  refine (((isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      (hcl_eq (ι a) false).union ((hcl_eq (ι b) false).union (hcl_eq (ι (a * b)) true))).inter
    (hcl_eq (ι 1) false)).inter
    (isClosed_iInter fun x ↦
      ((isClosed_const.union (hcl_eq (ι x) true)).union (hcl_eq (ι x⁻¹) true)))).inter
    (isClosed_iInter fun g ↦ isClosed_iInter fun a ↦
      (hcl_eq (ι a) false).union (hcl_eq (ι (g * a * g⁻¹)) true))

private lemma bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

end Helpers

/-! ### Automorphism-orbit subgroups -/

section AutOrbitSubgroup

/-- The $\varphi$-orbit subgroup $\langle \varphi^n(H) \mid n \in \mathbb{Z} \rangle$ generated
by a subgroup `H ≤ G` and all of its iterates under a group automorphism `φ : G ≃* G`. -/
def autOrbitSubgroup {G : Type*} [Group G] (φ : G ≃* G) (H : Subgroup G) : Subgroup G :=
  Subgroup.closure (⋃ n : ℤ, ((φ ^ n : G ≃* G) : G → G) '' (H : Set G))

/-- Definitional unfolding of `autOrbitSubgroup`. -/
theorem autOrbitSubgroup_def {G : Type*} [Group G] (φ : G ≃* G) (H : Subgroup G) :
    autOrbitSubgroup φ H =
      Subgroup.closure (⋃ n : ℤ, ((φ ^ n : G ≃* G) : G → G) '' (H : Set G)) := rfl

/-- Every iterate `(φ ^ n) x` of an element `x ∈ H` belongs to `autOrbitSubgroup φ H`. -/
theorem mem_autOrbitSubgroup_of_zpow {G : Type*} [Group G] (φ : G ≃* G) {H : Subgroup G}
    (n : ℤ) {x : G} (hx : x ∈ H) : (φ ^ n : G ≃* G) x ∈ autOrbitSubgroup φ H :=
  Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨n, x, hx, rfl⟩)

/-- Every subgroup `H ≤ G` is contained in its orbit subgroup `autOrbitSubgroup φ H`. -/
theorem le_autOrbitSubgroup {G : Type*} [Group G] (φ : G ≃* G) (H : Subgroup G) :
    H ≤ autOrbitSubgroup φ H := fun x hx ↦ by
  have h0 : ((φ ^ (0 : ℤ) : G ≃* G) x) = x := by simp
  exact h0 ▸ mem_autOrbitSubgroup_of_zpow φ 0 hx

/-- Monotonicity of `autOrbitSubgroup φ` in the subgroup argument. -/
theorem autOrbitSubgroup_mono {G : Type*} [Group G] (φ : G ≃* G) {H₁ H₂ : Subgroup G}
    (h : H₁ ≤ H₂) : autOrbitSubgroup φ H₁ ≤ autOrbitSubgroup φ H₂ :=
  Subgroup.closure_mono (Set.iUnion_mono fun _ ↦ Set.image_mono h)

/-- `autOrbitSubgroup φ H` is invariant under the forward automorphism `φ`. -/
theorem map_autOrbitSubgroup {G : Type*} [Group G] (φ : G ≃* G) (H : Subgroup G) :
    (autOrbitSubgroup φ H).map φ.toMonoidHom = autOrbitSubgroup φ H := by
  rw [autOrbitSubgroup_def, MonoidHom.map_closure]
  refine congrArg Subgroup.closure (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨1 + n, x, hx, ?_⟩
    change (φ ^ (1 + n) : G ≃* G) x = (φ * (φ ^ n : G ≃* G)) x
    rw [zpow_add, zpow_one]
  · intro y hy
    obtain ⟨n, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
    refine ⟨(φ ^ (n - 1) : G ≃* G) x, Set.mem_iUnion.mpr ⟨n - 1, x, hx, rfl⟩, ?_⟩
    change (φ * (φ ^ (n - 1) : G ≃* G)) x = (φ ^ n : G ≃* G) x
    have hpow : (φ : G ≃* G) * (φ ^ (n - 1) : G ≃* G) = φ ^ n := by
      calc (φ : G ≃* G) * (φ ^ (n - 1) : G ≃* G)
          = (φ : G ≃* G) ^ (1 : ℤ) * (φ ^ (n - 1) : G ≃* G) := by rw [zpow_one]
        _ = (φ : G ≃* G) ^ (1 + (n - 1)) := by rw [← zpow_add]
        _ = φ ^ n := by congr 1; omega
    rw [hpow]

/-- `autOrbitSubgroup φ H` is invariant under the inverse automorphism `φ.symm`. -/
theorem map_symm_autOrbitSubgroup {G : Type*} [Group G] (φ : G ≃* G) (H : Subgroup G) :
    (autOrbitSubgroup φ H).map φ.symm.toMonoidHom = autOrbitSubgroup φ H := by
  have h := congrArg (Subgroup.map φ.symm.toMonoidHom) (map_autOrbitSubgroup φ H)
  rw [Subgroup.map_map,
    show φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id G by ext; simp,
    Subgroup.map_id] at h
  exact h.symm

/-- If `H ≤ G` is countable, then `autOrbitSubgroup φ H` is countable. -/
instance countable_autOrbitSubgroup {G : Type*} [Group G] (φ : G ≃* G) (H : Subgroup G)
    [Countable H] : Countable (autOrbitSubgroup φ H) := by
  refine countable_subgroup_closure (Set.countable_iUnion fun n : ℤ ↦ ?_)
  exact (Set.countable_coe_iff.mp inferInstance).image _

/-- Restriction of `φ : G ≃* G` to a group automorphism of `autOrbitSubgroup φ H`. -/
def autOrbitRestrict {G : Type*} [Group G] (φ : G ≃* G) (H : Subgroup G) :
    autOrbitSubgroup φ H ≃* autOrbitSubgroup φ H where
  toFun x := ⟨φ x, by
    have h := Subgroup.mem_map_of_mem φ.toMonoidHom x.2
    rwa [map_autOrbitSubgroup] at h⟩
  invFun x := ⟨φ.symm x, by
    have h := Subgroup.mem_map_of_mem φ.symm.toMonoidHom x.2
    rwa [map_symm_autOrbitSubgroup] at h⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (φ.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul φ x.1 y.1)

/-- Coercion evaluation of `autOrbitRestrict φ H`. -/
@[simp, grind =]
theorem coe_autOrbitRestrict_apply {G : Type*} [Group G] (φ : G ≃* G) (H : Subgroup G)
    (x : autOrbitSubgroup φ H) :
    ((autOrbitRestrict φ H x : autOrbitSubgroup φ H) : G) = φ x := rfl

/-- Coercion evaluation of `(autOrbitRestrict φ H).symm`. -/
@[simp, grind =]
theorem coe_autOrbitRestrict_symm_apply {G : Type*} [Group G] (φ : G ≃* G) (H : Subgroup G)
    (x : autOrbitSubgroup φ H) :
    (((autOrbitRestrict φ H).symm x : autOrbitSubgroup φ H) : G) = φ.symm x := rfl

/-- Forward restriction: any `φ`-invariant bi-positive cone `P` on `G` pulls back to an
`autOrbitRestrict φ H`-invariant bi-positive cone on `autOrbitSubgroup φ H`. -/
theorem isBiPositiveCone_invariant_preimage_autOrbitSubgroup {G : Type*} [Group G] (φ : G ≃* G)
    (H : Subgroup G) {P : Set G} (hP : Group.IsBiPositiveCone P)
    (hφ : ∀ g : G, φ g ∈ P ↔ g ∈ P) :
    Group.IsBiPositiveCone ((Subtype.val : autOrbitSubgroup φ H → G) ⁻¹' P) ∧
      ∀ x : autOrbitSubgroup φ H,
        autOrbitRestrict φ H x ∈ (Subtype.val : autOrbitSubgroup φ H → G) ⁻¹' P ↔
          x ∈ (Subtype.val : autOrbitSubgroup φ H → G) ⁻¹' P :=
  ⟨hP.comap (autOrbitSubgroup φ H).subtype (autOrbitSubgroup φ H).subtype_injective,
    fun x ↦ by simpa only [Set.mem_preimage, coe_autOrbitRestrict_apply] using hφ x.1⟩

end AutOrbitSubgroup

/-! ### Invariant Burns–Hale theorem -/

section InvariantBurnsHale

private lemma autOrbit_invariant_biPositiveCone_comap {G : Type*} [Group G] (φ : G ≃* G)
    {H K : Subgroup G} (hHK : H ≤ K) {P : Set (autOrbitSubgroup φ K)}
    (hP : Group.IsBiPositiveCone P)
    (hφ : ∀ y : autOrbitSubgroup φ K, autOrbitRestrict φ K y ∈ P ↔ y ∈ P) :
    let ι : autOrbitSubgroup φ H →* autOrbitSubgroup φ K :=
      Subgroup.inclusion (autOrbitSubgroup_mono φ hHK)
    Group.IsBiPositiveCone (ι ⁻¹' P) ∧
      ∀ x : autOrbitSubgroup φ H, autOrbitRestrict φ H x ∈ ι ⁻¹' P ↔ x ∈ ι ⁻¹' P := by
  intro ι
  refine ⟨hP.comap ι (Subgroup.inclusion_injective _), fun x ↦ ?_⟩
  change ι (autOrbitRestrict φ H x) ∈ P ↔ ι x ∈ P
  have heq : ι (autOrbitRestrict φ H x) = autOrbitRestrict φ K (ι x) :=
    Subtype.ext (coe_autOrbitRestrict_apply φ H x)
  rw [heq, hφ (ι x)]

/-- **Invariant Burns–Hale Theorem (positive-cone form)**: a group `G` admits a `φ`-invariant
bi-positive cone whenever for every countable subgroup `H ≤ G`, `autOrbitSubgroup φ H` admits an
`autOrbitRestrict φ H`-invariant bi-positive cone. -/
theorem exists_biPositiveCone_invariant_of_countable_subgroups {G : Type*} [Group G] (φ : G ≃* G)
    (hCount : ∀ (H : Subgroup G) [Countable H],
      ∃ P_H : Set (autOrbitSubgroup φ H), Group.IsBiPositiveCone P_H ∧
        ∀ x : autOrbitSubgroup φ H, autOrbitRestrict φ H x ∈ P_H ↔ x ∈ P_H) :
    ∃ P : Set G, Group.IsBiPositiveCone P ∧ ∀ g : G, φ g ∈ P ↔ g ∈ P := by
  let C (H : {H : Subgroup G // Countable H}) : Set (G → Bool) :=
    {χ : G → Bool |
      Group.IsBiPositiveCone {x : autOrbitSubgroup φ H.1 | χ x.1 = true} ∧
        ∀ x : autOrbitSubgroup φ H.1,
          χ (autOrbitRestrict φ H.1 x).1 = true ↔ χ x.1 = true}
  have hC_closed : ∀ H : {H : Subgroup G // Countable H}, IsClosed (C H) := fun H ↦ by
    have heq : C H =
        {χ : G → Bool |
          Group.IsBiPositiveCone {x : autOrbitSubgroup φ H.1 | χ x.1 = true}} ∩
        ⋂ x : autOrbitSubgroup φ H.1,
          {χ : G → Bool | χ (autOrbitRestrict φ H.1 x).1 = χ x.1} := by
      ext χ
      simp only [C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact and_congr_right fun _ ↦ forall_congr' fun x ↦ by
        cases χ (autOrbitRestrict φ H.1 x).1 <;> cases χ x.1 <;> simp
    rw [heq]
    exact (isClosed_isBiPositiveCone_preimage (fun x : autOrbitSubgroup φ H.1 ↦ x.1)).inter
      (isClosed_iInter fun x ↦ isClosed_eq (continuous_apply _) (continuous_apply _))
  have hC_nonempty : ∀ H : {H : Subgroup G // Countable H}, (C H).Nonempty := fun H ↦ by
    have _ : Countable H.1 := H.2
    obtain ⟨P_H, hP_H, hφ_H⟩ := hCount H.1
    let χ : G → Bool := coneToIndicator ((Subtype.val : autOrbitSubgroup φ H.1 → G) '' P_H)
    refine ⟨χ, ?_⟩
    have hset : {x : autOrbitSubgroup φ H.1 | χ x.1 = true} = P_H := by
      ext x
      simp [χ, coneToIndicator_apply_eq_true_iff, Subtype.val_injective.mem_set_image]
    refine ⟨hset ▸ hP_H, fun x ↦ ?_⟩
    simp only [χ, coneToIndicator_apply_eq_true_iff, Subtype.val_injective.mem_set_image]
    exact hφ_H x
  have hFIP : ∀ s : Finset {H : Subgroup G // Countable H}, (⋂ H ∈ s, C H).Nonempty := fun s ↦ by
    let K : Subgroup G := s.sup Subtype.val
    have hK_cnt : Countable K := countable_finset_sup_subgroup s Subtype.val fun H _ ↦ H.2
    obtain ⟨χ, hχ⟩ := hC_nonempty ⟨K, hK_cnt⟩
    refine ⟨χ, Set.mem_iInter₂.mpr fun H hHs ↦ ?_⟩
    have hHK : H.1 ≤ K := Finset.le_sup (f := Subtype.val) hHs
    obtain ⟨hK_cone, hK_inv⟩ :=
      autOrbit_invariant_biPositiveCone_comap φ hHK hχ.1 hχ.2
    exact ⟨hK_cone, hK_inv⟩
  obtain ⟨χ, hχ⟩ := CompactSpace.iInter_nonempty hC_closed hFIP
  let P : Set G := {g : G | χ g = true}
  have hχ_of : ∀ {S : Set G} (hS : S.Countable), χ ∈ C ⟨Subgroup.closure S,
      countable_subgroup_closure hS⟩ :=
    fun {S} hS ↦ Set.mem_iInter.mp hχ ⟨Subgroup.closure S, countable_subgroup_closure hS⟩
  have hP_cone : Group.IsBiPositiveCone P := by
    rw [Group.isBiPositiveCone_iff, Group.isLeftPositiveCone_iff]
    refine ⟨⟨fun {a b} ha hb ↦ ?_, ?_, fun g ↦ ?_⟩, fun g {a} ha ↦ ?_⟩
    · have hS := hχ_of ((Set.countable_singleton b).insert a)
      let H := Subgroup.closure ({a, b} : Set G)
      have haH : a ∈ autOrbitSubgroup φ H :=
        le_autOrbitSubgroup φ H (Subgroup.subset_closure (by simp))
      have hbH : b ∈ autOrbitSubgroup φ H :=
        le_autOrbitSubgroup φ H (Subgroup.subset_closure (by simp))
      exact hS.1.isLeftPositiveCone.mul_mem (a := ⟨a, haH⟩) (b := ⟨b, hbH⟩) ha hb
    · have hbot := Set.mem_iInter.mp hχ ⟨⊥, inferInstance⟩
      exact hbot.1.isLeftPositiveCone.one_notMem
    · have hS := hχ_of (Set.countable_singleton g)
      let H := Subgroup.closure ({g} : Set G)
      have hgH : g ∈ autOrbitSubgroup φ H :=
        le_autOrbitSubgroup φ H (Subgroup.subset_closure (by simp))
      rcases hS.1.isLeftPositiveCone.trichotomy ⟨g, hgH⟩ with h1 | hgP | hginvP
      · exact Or.inl (congrArg Subtype.val h1)
      · exact Or.inr (Or.inl hgP)
      · exact Or.inr (Or.inr hginvP)
    · have hS := hχ_of ((Set.countable_singleton a).insert g)
      let H := Subgroup.closure ({g, a} : Set G)
      have hgH : g ∈ autOrbitSubgroup φ H :=
        le_autOrbitSubgroup φ H (Subgroup.subset_closure (by simp))
      have haH : a ∈ autOrbitSubgroup φ H :=
        le_autOrbitSubgroup φ H (Subgroup.subset_closure (by simp))
      exact hS.1.conj_mem ⟨g, hgH⟩ (a := ⟨a, haH⟩) ha
  refine ⟨P, hP_cone, fun g ↦ ?_⟩
  have hS := hχ_of (Set.countable_singleton g)
  let H := Subgroup.closure ({g} : Set G)
  have hgH : g ∈ autOrbitSubgroup φ H :=
    le_autOrbitSubgroup φ H (Subgroup.subset_closure (by simp))
  exact hS.2 ⟨g, hgH⟩

/-- Characterization of `φ`-invariant bi-positive cones on `G` via countable orbit subgroups. -/
theorem exists_biPositiveCone_invariant_iff_countable_subgroups {G : Type*} [Group G] (φ : G ≃* G) :
    (∃ P : Set G, Group.IsBiPositiveCone P ∧ ∀ g : G, φ g ∈ P ↔ g ∈ P) ↔
      ∀ (H : Subgroup G) [Countable H],
        ∃ P_H : Set (autOrbitSubgroup φ H), Group.IsBiPositiveCone P_H ∧
          ∀ x : autOrbitSubgroup φ H, autOrbitRestrict φ H x ∈ P_H ↔ x ∈ P_H :=
  ⟨fun ⟨_, hP, hφ⟩ H _ ↦ ⟨_, isBiPositiveCone_invariant_preimage_autOrbitSubgroup φ H hP hφ⟩,
    exists_biPositiveCone_invariant_of_countable_subgroups φ⟩

/-- Connection to the Sikora spaces: any bi-positive cone indicator lies in
`boIndicatorSet G ⊆ pboIndicatorSet G`. -/
theorem coneToIndicator_mem_boIndicatorSet_of_isBiPositiveCone {G : Type*} [Group G] {P : Set G}
    (hP : Group.IsBiPositiveCone P) :
    coneToIndicator P ∈ boIndicatorSet G ∧ coneToIndicator P ∈ pboIndicatorSet G := by
  have hbo : coneToIndicator P ∈ boIndicatorSet G := by
    rwa [mem_boIndicatorSet_iff, setOf_coneToIndicator_eq_true]
  exact ⟨hbo, boIndicatorSet_subset_pboIndicatorSet G hbo⟩

private lemma biOrder_to_invariant_cone {G : Type*} [Group G] (φ : G ≃* G)
    (l : LinearOrder G) (hL : @MulLeftStrictMono G _ l.toLT) (hR : @MulRightStrictMono G _ l.toLT)
    (hφ : @StrictMono G G l.toPreorder l.toPreorder φ) :
    let P : Set G := {g : G | l.lt 1 g}
    Group.IsBiPositiveCone P ∧ ∀ g : G, φ g ∈ P ↔ g ∈ P := by
  let _ := l
  have _ := mulLeftMono_of_mulLeftStrictMono G
  have _ := mulRightMono_of_mulRightStrictMono G
  refine ⟨Group.isBiPositiveCone_Ioi_one, fun g ↦ ?_⟩
  change (1 : G) < φ g ↔ (1 : G) < g
  conv_lhs => rw [← map_one φ]
  exact hφ.lt_iff_lt

private lemma invariant_cone_to_biOrder {G : Type*} [Group G] (φ : G ≃* G)
    {P : Set G} (hP : Group.IsBiPositiveCone P) (hφ : ∀ g : G, φ g ∈ P ↔ g ∈ P) :
    let l : LinearOrder G := hP.isLeftPositiveCone.linearOrder
    @MulLeftStrictMono G _ l.toLT ∧ @MulRightStrictMono G _ l.toLT ∧
      @StrictMono G G l.toPreorder l.toPreorder φ := by
  refine ⟨hP.isLeftPositiveCone.mulLeftStrictMono, hP.mulRightStrictMono, fun a b hab ↦ ?_⟩
  rw [Group.IsLeftPositiveCone.linearOrder_lt_iff] at hab ⊢
  rw [← map_inv, ← map_mul, hφ]
  exact hab

/-- **Invariant Burns–Hale Theorem (linear-order form)**: a group `G` admits a `φ`-invariant
bi-order whenever for every countable subgroup `H ≤ G`, `autOrbitSubgroup φ H` admits an
`autOrbitRestrict φ H`-invariant bi-order. -/
theorem exists_biOrder_invariant_of_countable_subgroups {G : Type*} [Group G] (φ : G ≃* G)
    (hCount : ∀ (H : Subgroup G) [Countable H],
      ∃ l : LinearOrder (autOrbitSubgroup φ H),
        @MulLeftStrictMono _ _ l.toLT ∧ @MulRightStrictMono _ _ l.toLT ∧
        @StrictMono _ _ l.toPreorder l.toPreorder (autOrbitRestrict φ H)) :
    ∃ l : LinearOrder G,
      @MulLeftStrictMono G _ l.toLT ∧ @MulRightStrictMono G _ l.toLT ∧
      @StrictMono G G l.toPreorder l.toPreorder φ := by
  have hCone : ∀ (H : Subgroup G) [Countable H],
      ∃ P_H : Set (autOrbitSubgroup φ H), Group.IsBiPositiveCone P_H ∧
        ∀ x : autOrbitSubgroup φ H, autOrbitRestrict φ H x ∈ P_H ↔ x ∈ P_H := fun H _ ↦ by
    obtain ⟨l_H, hLH, hRH, hφH⟩ := hCount H
    exact ⟨_, biOrder_to_invariant_cone (autOrbitRestrict φ H) l_H hLH hRH hφH⟩
  obtain ⟨P, hP, hφ⟩ := exists_biPositiveCone_invariant_of_countable_subgroups φ hCone
  exact ⟨hP.isLeftPositiveCone.linearOrder, invariant_cone_to_biOrder φ hP hφ⟩

/-- Characterization of `φ`-invariant bi-orders on `G` via countable orbit subgroups. -/
theorem exists_biOrder_invariant_iff_countable_subgroups {G : Type*} [Group G] (φ : G ≃* G) :
    (∃ l : LinearOrder G, @MulLeftStrictMono G _ l.toLT ∧ @MulRightStrictMono G _ l.toLT ∧
      @StrictMono G G l.toPreorder l.toPreorder φ) ↔
      ∀ (H : Subgroup G) [Countable H],
        ∃ l : LinearOrder (autOrbitSubgroup φ H),
          @MulLeftStrictMono _ _ l.toLT ∧ @MulRightStrictMono _ _ l.toLT ∧
          @StrictMono _ _ l.toPreorder l.toPreorder (autOrbitRestrict φ H) := by
  refine ⟨fun ⟨l, hL, hR, hφ⟩ H _ ↦ ?_, exists_biOrder_invariant_of_countable_subgroups φ⟩
  obtain ⟨hP, hφP⟩ := biOrder_to_invariant_cone φ l hL hR hφ
  obtain ⟨hP_H, hφ_H⟩ := isBiPositiveCone_invariant_preimage_autOrbitSubgroup φ H hP hφP
  exact ⟨hP_H.isLeftPositiveCone.linearOrder,
    invariant_cone_to_biOrder (autOrbitRestrict φ H) hP_H hφ_H⟩

end InvariantBurnsHale

/-! ### Countable factor-subgroup reduction for free products -/

section CoprodCountableReduction

private lemma range_coprodMap_subtype {A : Type*} {B : Type*} [Group A] [Group B]
    (K_A : Subgroup A) (K_B : Subgroup B) :
    (Monoid.Coprod.map K_A.subtype K_B.subtype).range =
      K_A.map Monoid.Coprod.inl ⊔ K_B.map Monoid.Coprod.inr := by
  rw [Monoid.Coprod.range_eq, Monoid.Coprod.map_comp_inl, Monoid.Coprod.map_comp_inr,
    MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.range_subtype]

/-- Every countable subgroup `H ≤ A ∗ B` is contained in the subgroup generated by two countable
factor subgroups `H_A ≤ A` and `H_B ≤ B`. -/
theorem exists_countable_factor_subgroups_of_countable_coprod {A : Type*} {B : Type*}
    [Group A] [Group B] (H : Subgroup (A ∗ B)) [Countable H] :
    ∃ (H_A : Subgroup A) (H_B : Subgroup B), Countable H_A ∧ Countable H_B ∧
      H ≤ (Monoid.Coprod.map H_A.subtype H_B.subtype).range := by
  classical
  let rep : H → FreeMonoid (A ⊕ B) := fun w ↦
    Classical.choose (Monoid.Coprod.mk_surjective (M := A) (N := B) w.1)
  have hrep : ∀ w : H, Monoid.Coprod.mk (rep w) = w.1 := fun w ↦
    Classical.choose_spec (Monoid.Coprod.mk_surjective (M := A) (N := B) w.1)
  let S_A : Set A := ⋃ w : H, Sum.inl ⁻¹' ((rep w).toList.toFinset : Set (A ⊕ B))
  let S_B : Set B := ⋃ w : H, Sum.inr ⁻¹' ((rep w).toList.toFinset : Set (A ⊕ B))
  have hS_A : S_A.Countable := Set.countable_iUnion fun w ↦
    ((rep w).toList.toFinset.finite_toSet.preimage Sum.inl_injective.injOn).countable
  have hS_B : S_B.Countable := Set.countable_iUnion fun w ↦
    ((rep w).toList.toFinset.finite_toSet.preimage Sum.inr_injective.injOn).countable
  let H_A : Subgroup A := Subgroup.closure S_A
  let H_B : Subgroup B := Subgroup.closure S_B
  have hH_A : Countable H_A := countable_subgroup_closure hS_A
  have hH_B : Countable H_B := countable_subgroup_closure hS_B
  refine ⟨H_A, H_B, hH_A, hH_B, fun w hw ↦ ?_⟩
  let R := (Monoid.Coprod.map H_A.subtype H_B.subtype).range
  have hword : ∀ x : FreeMonoid (A ⊕ B),
      (∀ a : A, Sum.inl a ∈ x.toList → a ∈ H_A) →
      (∀ b : B, Sum.inr b ∈ x.toList → b ∈ H_B) →
      Monoid.Coprod.mk x ∈ R := by
    intro x ha_mem hb_mem
    induction x using FreeMonoid.inductionOn' with
    | one => exact R.one_mem
    | of_mul c xs ih =>
      rw [map_mul]
      refine R.mul_mem ?_ (ih (fun a ha ↦ ha_mem a ?_) (fun b hb ↦ hb_mem b ?_))
      · cases c with
        | inl a =>
          have haH : a ∈ H_A := ha_mem a (by simp)
          exact ⟨Monoid.Coprod.inl ⟨a, haH⟩, by simp⟩
        | inr b =>
          have hbH : b ∈ H_B := hb_mem b (by simp)
          exact ⟨Monoid.Coprod.inr ⟨b, hbH⟩, by simp⟩
      · simp [ha]
      · simp [hb]
  have hw_eq : Monoid.Coprod.mk (rep ⟨w, hw⟩) = w := hrep ⟨w, hw⟩
  rw [← hw_eq]
  refine hword (rep ⟨w, hw⟩) ?_ ?_
  · intro a ha
    exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨⟨w, hw⟩, by simpa using ha⟩)
  · intro b hb
    exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨⟨w, hw⟩, by simpa using hb⟩)

private def coprodCongrHom (A B : Type*) [Group A] [Group B] :
    MulAut A × MulAut B →* MulAut (A ∗ B) where
  toFun p := MulEquiv.coprodCongr p.1 p.2
  map_one' := MulEquiv.toMonoidHom_injective <| Monoid.Coprod.hom_ext (by ext; rfl) (by ext; rfl)
  map_mul' _ _ :=
    MulEquiv.toMonoidHom_injective <| Monoid.Coprod.hom_ext (by ext; rfl) (by ext; rfl)

private lemma coprodCongr_zpow {A B : Type*} [Group A] [Group B] (f : A ≃* A) (g : B ≃* B)
    (n : ℤ) :
    ((MulEquiv.coprodCongr f g : MulAut (A ∗ B)) ^ n) =
      MulEquiv.coprodCongr ((f : MulAut A) ^ n) ((g : MulAut B) ^ n) := by
  change coprodCongrHom A B (f, g) ^ n = coprodCongrHom A B ((f, g) ^ n)
  exact (map_zpow (coprodCongrHom A B) (f, g) n).symm

/-- Orbit-subgroup identity for product automorphisms `f ∗ g` on `H_A ∗ H_B`. -/
theorem autOrbitSubgroup_coprod_range {A : Type*} {B : Type*} [Group A] [Group B]
    (f : A ≃* A) (g : B ≃* B) (H_A : Subgroup A) (H_B : Subgroup B) :
    autOrbitSubgroup (MulEquiv.coprodCongr f g)
      (Monoid.Coprod.map H_A.subtype H_B.subtype).range =
      (Monoid.Coprod.map (autOrbitSubgroup f H_A).subtype
        (autOrbitSubgroup g H_B).subtype).range := by
  refine le_antisymm ?_ ?_
  · rw [autOrbitSubgroup_def, Subgroup.closure_le]
    intro z hz
    obtain ⟨n, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    rw [coprodCongr_zpow]
    let φn : MulAut (A ∗ B) := MulEquiv.coprodCongr ((f : MulAut A) ^ n) ((g : MulAut B) ^ n)
    change φn.toMonoidHom w ∈
      (Monoid.Coprod.map (autOrbitSubgroup f H_A).subtype (autOrbitSubgroup g H_B).subtype).range
    have hmap : w ∈ (Monoid.Coprod.map H_A.subtype H_B.subtype).range := hw
    rw [range_coprodMap_subtype] at hmap ⊢
    have hmem : φn.toMonoidHom w ∈
        (H_A.map Monoid.Coprod.inl ⊔ H_B.map Monoid.Coprod.inr).map φn.toMonoidHom :=
      Subgroup.mem_map_of_mem _ hmap
    rw [Subgroup.map_sup] at hmem
    have hleA : (H_A.map Monoid.Coprod.inl).map φn.toMonoidHom ≤
        (autOrbitSubgroup f H_A).map Monoid.Coprod.inl := by
      rw [Subgroup.map_map, Subgroup.map_le_iff_le_comap]
      intro a ha
      refine ⟨((f : MulAut A) ^ n) a, mem_autOrbitSubgroup_of_zpow f n ha, ?_⟩
      simp [φn, MulEquiv.coprodCongr]
    have hleB : (H_B.map Monoid.Coprod.inr).map φn.toMonoidHom ≤
        (autOrbitSubgroup g H_B).map Monoid.Coprod.inr := by
      rw [Subgroup.map_map, Subgroup.map_le_iff_le_comap]
      intro b hb
      refine ⟨((g : MulAut B) ^ n) b, mem_autOrbitSubgroup_of_zpow g n hb, ?_⟩
      simp [φn, MulEquiv.coprodCongr]
    exact sup_le (hleA.trans le_sup_left) (hleB.trans le_sup_right) hmem
  · rw [range_coprodMap_subtype]
    refine sup_le ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap, autOrbitSubgroup_def, Subgroup.closure_le]
      intro z hz
      obtain ⟨n, a, ha, rfl⟩ := Set.mem_iUnion.mp hz
      have hinl : Monoid.Coprod.inl (N := B) a ∈
          (Monoid.Coprod.map H_A.subtype H_B.subtype).range := ⟨Monoid.Coprod.inl ⟨a, ha⟩, rfl⟩
      have hmem := mem_autOrbitSubgroup_of_zpow (MulEquiv.coprodCongr f g) n hinl
      rw [coprodCongr_zpow] at hmem
      simpa [MulEquiv.coprodCongr] using hmem
    · rw [Subgroup.map_le_iff_le_comap, autOrbitSubgroup_def, Subgroup.closure_le]
      intro z hz
      obtain ⟨n, b, hb, rfl⟩ := Set.mem_iUnion.mp hz
      have hinr : Monoid.Coprod.inr (M := A) b ∈
          (Monoid.Coprod.map H_A.subtype H_B.subtype).range := ⟨Monoid.Coprod.inr ⟨b, hb⟩, rfl⟩
      have hmem := mem_autOrbitSubgroup_of_zpow (MulEquiv.coprodCongr f g) n hinr
      rw [coprodCongr_zpow] at hmem
      simpa [MulEquiv.coprodCongr] using hmem

/-- Orbit inclusion for any subgroup `H ≤ H_A ∗ H_B` under a product automorphism `f ∗ g`. -/
theorem autOrbitSubgroup_coprod_le {A : Type*} {B : Type*} [Group A] [Group B]
    (f : A ≃* A) (g : B ≃* B) {H : Subgroup (A ∗ B)} {H_A : Subgroup A} {H_B : Subgroup B}
    (hH : H ≤ (Monoid.Coprod.map H_A.subtype H_B.subtype).range) :
    autOrbitSubgroup (MulEquiv.coprodCongr f g) H ≤
      (Monoid.Coprod.map (autOrbitSubgroup f H_A).subtype
        (autOrbitSubgroup g H_B).subtype).range :=
  (autOrbitSubgroup_mono (MulEquiv.coprodCongr f g) hH).trans_eq
    (autOrbitSubgroup_coprod_range f g H_A H_B)

end CoprodCountableReduction

/-! ### Simultaneous extension and invariance compactness transfer for `A ∗ B` -/

section CoprodCompactnessTransfer

/-- Left multiplication in a subgroup of a left-strictly-monotone ordered group is strictly
monotone. -/
theorem subgroup_mulLeftStrictMono {G : Type*} [Group G] [LinearOrder G] [MulLeftStrictMono G]
    (H : Subgroup G) : MulLeftStrictMono H where
  elim c _ _ hab := mul_lt_mul_right (α := G) hab c.1

/-- Right multiplication in a subgroup of a right-strictly-monotone ordered group is strictly
monotone. -/
theorem subgroup_mulRightStrictMono {G : Type*} [Group G] [LinearOrder G] [MulRightStrictMono G]
    (H : Subgroup G) : MulRightStrictMono H where
  elim c _ _ hab := mul_lt_mul_left (α := G) hab c.1

/-- Subgroup inheritance of `MulLeftStrictMono`. -/
scoped instance instMulLeftStrictMonoSubgroup {G : Type*} [Group G] [LinearOrder G]
    [MulLeftStrictMono G] (H : Subgroup G) : MulLeftStrictMono H :=
  subgroup_mulLeftStrictMono H

/-- Subgroup inheritance of `MulRightStrictMono`. -/
scoped instance instMulRightStrictMonoSubgroup {G : Type*} [Group G] [LinearOrder G]
    [MulRightStrictMono G] (H : Subgroup G) : MulRightStrictMono H :=
  subgroup_mulRightStrictMono H

private def mulAutOrbitSubgroup {A : Type*} [Group A] (Γ : Subgroup (MulAut A))
    (H : Subgroup A) : Subgroup A :=
  Subgroup.closure (⋃ γ : Γ, ((γ.1 : MulAut A) : A → A) '' (H : Set A))

private lemma le_mulAutOrbitSubgroup {A : Type*} [Group A] (Γ : Subgroup (MulAut A))
    (H : Subgroup A) : H ≤ mulAutOrbitSubgroup Γ H := fun a ha ↦
  Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨1, a, ha, rfl⟩)

private lemma countable_mulAutOrbitSubgroup {A : Type*} [Group A] (Γ : Subgroup (MulAut A))
    (H : Subgroup A) [Countable Γ] [Countable H] : Countable (mulAutOrbitSubgroup Γ H) :=
  countable_subgroup_closure (Set.countable_iUnion fun γ : Γ ↦
    (Set.countable_coe_iff.mp inferInstance).image (γ.1 : A → A))

private lemma map_mulAutOrbitSubgroup {A : Type*} [Group A] (Γ : Subgroup (MulAut A))
    (H : Subgroup A) {δ : MulAut A} (hδ : δ ∈ Γ) :
    (mulAutOrbitSubgroup Γ H).map δ.toMonoidHom = mulAutOrbitSubgroup Γ H := by
  rw [mulAutOrbitSubgroup, MonoidHom.map_closure]
  refine congrArg Subgroup.closure (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨γ, a, ha, rfl⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨⟨δ, hδ⟩ * γ, a, ha, rfl⟩
  · intro y hy
    obtain ⟨γ, a, ha, rfl⟩ := Set.mem_iUnion.mp hy
    refine ⟨((⟨δ, hδ⟩⁻¹ * γ : Γ).1 : A → A) a,
      Set.mem_iUnion.mpr ⟨⟨δ, hδ⟩⁻¹ * γ, a, ha, rfl⟩, ?_⟩
    change δ (δ.symm (γ.1 a)) = γ.1 a
    exact δ.apply_symm_apply (γ.1 a)

private def restrictOrderMonoidIso {A : Type*} [Group A] [LinearOrder A]
    (K : Subgroup A) (f : A ≃*o A)
    (hf : K.map f.toMonoidHom = K) (hf_symm : K.map f.symm.toMonoidHom = K) :
    ↥K ≃*o ↥K where
  toFun x := ⟨f x.1, by
    have h := Subgroup.mem_map_of_mem f.toMonoidHom x.2
    rwa [hf] at h⟩
  invFun x := ⟨f.symm x.1, by
    have h := Subgroup.mem_map_of_mem f.symm.toMonoidHom x.2
    rwa [hf_symm] at h⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv x := Subtype.ext (f.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul f x.1 y.1)
  map_le_map_iff' {x y} := by
    change f x.1 ≤ f y.1 ↔ x.1 ≤ y.1
    exact map_le_map_iff f

private lemma exists_countable_factor_of_countable_set {A B : Type*} [Group A] [Group B]
    {S : Set (A ∗ B)} (hS : S.Countable) :
    ∃ (H_A : Subgroup A) (H_B : Subgroup B), Countable H_A ∧ Countable H_B ∧
      ∀ w ∈ S, w ∈ (Monoid.Coprod.map H_A.subtype H_B.subtype).range := by
  let H : Subgroup (A ∗ B) := Subgroup.closure S
  have _ : Countable H := countable_subgroup_closure hS
  obtain ⟨H_A, H_B, hA, hB, hH⟩ := exists_countable_factor_subgroups_of_countable_coprod H
  exact ⟨H_A, H_B, hA, hB, fun w hw ↦ hH (Subgroup.subset_closure hw)⟩

/-- **Simultaneous Extension and Automorphism-Invariance Transfer for Free Products**:
for groups `A` and `B` equipped with linear orders, if for every pair of countable subgroups
`H_A ≤ A` and `H_B ≤ B`, `↥H_A ∗ ↥H_B` admits a bi-positive cone extending the factor orders and
invariant under all product order-automorphisms `↥H_A ≃*o ↥H_A` and `↥H_B ≃*o ↥H_B`, then `A ∗ B`
admits a bi-positive cone extending the orders on `A` and `B` and invariant under all product
order-automorphisms `f ∗ g` (`f : A ≃*o A`, `g : B ≃*o B`). -/
theorem exists_biPositiveCone_coprod_extending_invariant_of_countable
    {A B : Type*} [Group A] [LinearOrder A] [Group B] [LinearOrder B]
    (hCount : ∀ (H_A : Subgroup A) [Countable H_A] (H_B : Subgroup B) [Countable H_B],
      ∃ P₀ : Set (↥H_A ∗ ↥H_B),
        Group.IsBiPositiveCone P₀ ∧
        (∀ a : ↥H_A, Monoid.Coprod.inl a ∈ P₀ ↔ (1 : ↥H_A) < a) ∧
        (∀ b : ↥H_B, Monoid.Coprod.inr b ∈ P₀ ↔ (1 : ↥H_B) < b) ∧
        (∀ (f' : ↥H_A ≃*o ↥H_A) (g' : ↥H_B ≃*o ↥H_B) (w : ↥H_A ∗ ↥H_B),
          Monoid.Coprod.map f'.toMonoidHom g'.toMonoidHom w ∈ P₀ ↔ w ∈ P₀)) :
    ∃ P : Set (A ∗ B),
      Group.IsBiPositiveCone P ∧
      (∀ a : A, Monoid.Coprod.inl a ∈ P ↔ (1 : A) < a) ∧
      (∀ b : B, Monoid.Coprod.inr b ∈ P ↔ (1 : B) < b) ∧
      (∀ (f : A ≃*o A) (g : B ≃*o B) (w : A ∗ B),
        Monoid.Coprod.map f.toMonoidHom g.toMonoidHom w ∈ P ↔ w ∈ P) := by
  classical
  let Idx :=
    {K : Subgroup A // Countable K} ×
    {K : Subgroup B // Countable K} ×
    Finset ((A ≃*o A) × (B ≃*o B))
  let ι (H_A : Subgroup A) (H_B : Subgroup B) : ↥H_A ∗ ↥H_B →* A ∗ B :=
    Monoid.Coprod.map H_A.subtype H_B.subtype
  let D (t : Idx) : Set ((A ∗ B) → Bool) :=
    {χ : (A ∗ B) → Bool |
      Group.IsBiPositiveCone {w : ↥t.1.1 ∗ ↥t.2.1.1 | χ (ι t.1.1 t.2.1.1 w) = true} ∧
      (∀ a : ↥t.1.1, χ (Monoid.Coprod.inl a.1) = true ↔ (1 : ↥t.1.1) < a) ∧
      (∀ b : ↥t.2.1.1, χ (Monoid.Coprod.inr b.1) = true ↔ (1 : ↥t.2.1.1) < b) ∧
      (∀ p ∈ t.2.2, ∀ w : ↥t.1.1 ∗ ↥t.2.1.1,
        χ (Monoid.Coprod.map p.1.toMonoidHom p.2.toMonoidHom (ι t.1.1 t.2.1.1 w)) = true ↔
          χ (ι t.1.1 t.2.1.1 w) = true)}
  have hD_closed : ∀ t : Idx, IsClosed (D t) := fun t ↦ by
    have heq : D t =
        {χ : (A ∗ B) → Bool |
          Group.IsBiPositiveCone {w : ↥t.1.1 ∗ ↥t.2.1.1 | χ (ι t.1.1 t.2.1.1 w) = true}} ∩
        (⋂ a : ↥t.1.1,
          ({χ | ¬ (1 : ↥t.1.1) < a} ∪ {χ | χ (Monoid.Coprod.inl a.1) = true}) ∩
          ({χ | (1 : ↥t.1.1) < a} ∪ {χ | χ (Monoid.Coprod.inl a.1) = false})) ∩
        (⋂ b : ↥t.2.1.1,
          ({χ | ¬ (1 : ↥t.2.1.1) < b} ∪ {χ | χ (Monoid.Coprod.inr b.1) = true}) ∩
          ({χ | (1 : ↥t.2.1.1) < b} ∪ {χ | χ (Monoid.Coprod.inr b.1) = false})) ∩
        (⋂ p ∈ t.2.2, ⋂ w : ↥t.1.1 ∗ ↥t.2.1.1,
          {χ | χ (Monoid.Coprod.map p.1.toMonoidHom p.2.toMonoidHom (ι t.1.1 t.2.1.1 w)) =
            χ (ι t.1.1 t.2.1.1 w)}) := by
      ext χ
      simp only [D, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, fun a ↦ ?_⟩, fun b ↦ ?_⟩, fun p hp w ↦ ?_⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, fun a ↦ ?_, fun b ↦ ?_, fun p hp w ↦ ?_⟩⟩
      · constructor
        · by_cases ha : (1 : ↥t.1.1) < a
          · exact Or.inr ((h2 a).mpr ha)
          · exact Or.inl ha
        · by_cases ha : (1 : ↥t.1.1) < a
          · exact Or.inl ha
          · exact Or.inr (Bool.eq_false_iff.mpr fun h ↦ ha ((h2 a).mp h))
      · constructor
        · by_cases hb : (1 : ↥t.2.1.1) < b
          · exact Or.inr ((h3 b).mpr hb)
          · exact Or.inl hb
        · by_cases hb : (1 : ↥t.2.1.1) < b
          · exact Or.inl hb
          · exact Or.inr (Bool.eq_false_iff.mpr fun h ↦ hb ((h3 b).mp h))
      · exact bool_eq_of_iff (h4 p hp w)
      · rcases h2 a with ⟨h2a, h2b⟩
        refine ⟨fun h ↦ h2b.resolve_right (by simp [h]), fun h ↦ h2a.resolve_left (not_not.mpr h)⟩
      · rcases h3 b with ⟨h3a, h3b⟩
        refine ⟨fun h ↦ h3b.resolve_right (by simp [h]), fun h ↦ h3a.resolve_left (not_not.mpr h)⟩
      · rw [h4 p hp w]
    have hcl_eq : ∀ (x : A ∗ B) (b : Bool), IsClosed {χ : (A ∗ B) → Bool | χ x = b} :=
      fun x b ↦ isClosed_eq (continuous_apply x) continuous_const
    rw [heq]
    refine (((isClosed_isBiPositiveCone_preimage (ι t.1.1 t.2.1.1)).inter
      (isClosed_iInter fun a ↦ (isClosed_const.union (hcl_eq _ true)).inter
        (isClosed_const.union (hcl_eq _ false)))).inter
      (isClosed_iInter fun b ↦ (isClosed_const.union (hcl_eq _ true)).inter
        (isClosed_const.union (hcl_eq _ false)))).inter
      (isClosed_biInter fun p _ ↦ isClosed_iInter fun w ↦
        isClosed_eq (continuous_apply _) (continuous_apply _))
  have hD_nonempty : ∀ t : Idx, (D t).Nonempty := fun ⟨H_A, H_B, F⟩ ↦ by
    let Γ_A : Subgroup (MulAut A) :=
      Subgroup.closure ((fun p : (A ≃*o A) × (B ≃*o B) ↦ (p.1.toMulEquiv : MulAut A)) '' F)
    let Γ_B : Subgroup (MulAut B) :=
      Subgroup.closure ((fun p : (A ≃*o A) × (B ≃*o B) ↦ (p.2.toMulEquiv : MulAut B)) '' F)
    have _ : Countable Γ_A := countable_subgroup_closure (F.finite_toSet.image _).countable
    have _ : Countable Γ_B := countable_subgroup_closure (F.finite_toSet.image _).countable
    have _ : Countable H_A.1 := H_A.2
    have _ : Countable H_B.1 := H_B.2
    let K_A : Subgroup A := mulAutOrbitSubgroup Γ_A H_A.1
    let K_B : Subgroup B := mulAutOrbitSubgroup Γ_B H_B.1
    have hK_A_cnt : Countable K_A := countable_mulAutOrbitSubgroup Γ_A H_A.1
    have hK_B_cnt : Countable K_B := countable_mulAutOrbitSubgroup Γ_B H_B.1
    obtain ⟨P₀, hP₀_cone, hP₀_inl, hP₀_inr, hP₀_inv⟩ := hCount K_A K_B
    have hιK_inj : Function.Injective (ι K_A K_B) :=
      coprodMap_injective K_A.subtype_injective K_B.subtype_injective
    let χ : (A ∗ B) → Bool := coneToIndicator (ι K_A K_B '' P₀)
    let j : ↥H_A.1 ∗ ↥H_B.1 →* ↥K_A ∗ ↥K_B :=
      Monoid.Coprod.map (Subgroup.inclusion (le_mulAutOrbitSubgroup Γ_A H_A.1))
        (Subgroup.inclusion (le_mulAutOrbitSubgroup Γ_B H_B.1))
    have hj_inj : Function.Injective j :=
      coprodMap_injective (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)
    have hj_comp : (ι K_A K_B).comp j = ι H_A.1 H_B.1 := by ext <;> rfl
    refine ⟨χ, ?_, fun a ↦ ?_, fun b ↦ ?_, fun p hp w ↦ ?_⟩
    · have hpre : {w : ↥H_A.1 ∗ ↥H_B.1 | χ (ι H_A.1 H_B.1 w) = true} = j ⁻¹' P₀ := by
        ext w
        have hcomp : ι H_A.1 H_B.1 w = ι K_A K_B (j w) := (DFunLike.congr_fun hj_comp w).symm
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, χ, coneToIndicator_apply_eq_true_iff,
          hcomp, hιK_inj.mem_set_image]
      rw [hpre]
      exact hP₀_cone.comap j hj_inj
    · have ha_eq : (Monoid.Coprod.inl (N := B) a.1) =
          ι K_A K_B (Monoid.Coprod.inl ⟨a.1, le_mulAutOrbitSubgroup Γ_A H_A.1 a.2⟩) := rfl
      simp only [χ, ha_eq, coneToIndicator_apply_eq_true_iff, hιK_inj.mem_set_image]
      exact (hP₀_inl ⟨a.1, le_mulAutOrbitSubgroup Γ_A H_A.1 a.2⟩).trans Iff.rfl
    · have hb_eq : (Monoid.Coprod.inr (M := A) b.1) =
          ι K_A K_B (Monoid.Coprod.inr ⟨b.1, le_mulAutOrbitSubgroup Γ_B H_B.1 b.2⟩) := rfl
      simp only [χ, hb_eq, coneToIndicator_apply_eq_true_iff, hιK_inj.mem_set_image]
      exact (hP₀_inr ⟨b.1, le_mulAutOrbitSubgroup Γ_B H_B.1 b.2⟩).trans Iff.rfl
    · have hp1 : (p.1.toMulEquiv : MulAut A) ∈ Γ_A := Subgroup.subset_closure ⟨p, hp, rfl⟩
      have hp2 : (p.2.toMulEquiv : MulAut B) ∈ Γ_B := Subgroup.subset_closure ⟨p, hp, rfl⟩
      let f' := restrictOrderMonoidIso K_A p.1
        (map_mulAutOrbitSubgroup Γ_A H_A.1 hp1)
        (map_mulAutOrbitSubgroup Γ_A H_A.1 (Γ_A.inv_mem hp1))
      let g' := restrictOrderMonoidIso K_B p.2
        (map_mulAutOrbitSubgroup Γ_B H_B.1 hp2)
        (map_mulAutOrbitSubgroup Γ_B H_B.1 (Γ_B.inv_mem hp2))
      have hcomm : (Monoid.Coprod.map p.1.toMonoidHom p.2.toMonoidHom).comp (ι K_A K_B) =
          (ι K_A K_B).comp (Monoid.Coprod.map f'.toMonoidHom g'.toMonoidHom) := by
        ext <;> rfl
      have hcomp : ι H_A.1 H_B.1 w = ι K_A K_B (j w) := (DFunLike.congr_fun hj_comp w).symm
      have hmap : Monoid.Coprod.map p.1.toMonoidHom p.2.toMonoidHom (ι K_A K_B (j w)) =
          ι K_A K_B (Monoid.Coprod.map f'.toMonoidHom g'.toMonoidHom (j w)) :=
        DFunLike.congr_fun hcomm (j w)
      simp only [χ, hcomp, hmap, coneToIndicator_apply_eq_true_iff, hιK_inj.mem_set_image]
      exact hP₀_inv f' g' (j w)
  have hFIP : ∀ s : Finset Idx, (⋂ t ∈ s, D t).Nonempty := fun s ↦ by
    let U_A : Subgroup A := s.sup fun t ↦ t.1.1
    let U_B : Subgroup B := s.sup fun t ↦ t.2.1.1
    let U_F : Finset ((A ≃*o A) × (B ≃*o B)) := s.biUnion fun t ↦ t.2.2
    have hU_A : Countable U_A := countable_finset_sup_subgroup s (fun t ↦ t.1.1) fun t _ ↦ t.1.2
    have hU_B : Countable U_B :=
      countable_finset_sup_subgroup s (fun t ↦ t.2.1.1) fun t _ ↦ t.2.1.2
    obtain ⟨χ, hχ_cone, hχ_inl, hχ_inr, hχ_inv⟩ := hD_nonempty (⟨U_A, hU_A⟩, ⟨U_B, hU_B⟩, U_F)
    refine ⟨χ, Set.mem_iInter₂.mpr fun t hts ↦ ?_⟩
    have htA : t.1.1 ≤ U_A := Finset.le_sup (f := fun t : Idx ↦ t.1.1) hts
    have htB : t.2.1.1 ≤ U_B := Finset.le_sup (f := fun t : Idx ↦ t.2.1.1) hts
    let k : ↥t.1.1 ∗ ↥t.2.1.1 →* ↥U_A ∗ ↥U_B :=
      Monoid.Coprod.map (Subgroup.inclusion htA) (Subgroup.inclusion htB)
    have hk_inj : Function.Injective k :=
      coprodMap_injective (Subgroup.inclusion_injective _) (Subgroup.inclusion_injective _)
    have hk_comp : (ι U_A U_B).comp k = ι t.1.1 t.2.1.1 := by ext <;> rfl
    refine ⟨?_, fun a ↦ hχ_inl ⟨a.1, htA a.2⟩, fun b ↦ hχ_inr ⟨b.1, htB b.2⟩, fun p hp w ↦ ?_⟩
    · have hpre : {w : ↥t.1.1 ∗ ↥t.2.1.1 | χ (ι t.1.1 t.2.1.1 w) = true} =
          k ⁻¹' {u : ↥U_A ∗ ↥U_B | χ (ι U_A U_B u) = true} := by
        ext w
        have hcomp : ι t.1.1 t.2.1.1 w = ι U_A U_B (k w) := (DFunLike.congr_fun hk_comp w).symm
        simp [hcomp]
      rw [hpre]
      exact hχ_cone.comap k hk_inj
    · have hcomp : ι t.1.1 t.2.1.1 w = ι U_A U_B (k w) := (DFunLike.congr_fun hk_comp w).symm
      have hpU : p ∈ U_F := Finset.mem_biUnion.mpr ⟨t, hts, hp⟩
      rw [hcomp]
      exact hχ_inv p hpU (k w)
  obtain ⟨χ, hχ⟩ := CompactSpace.iInter_nonempty hD_closed hFIP
  let P : Set (A ∗ B) := {w : A ∗ B | χ w = true}
  have hχ_of : ∀ (H_A : Subgroup A) [Countable H_A] (H_B : Subgroup B) [Countable H_B]
      (F : Finset ((A ≃*o A) × (B ≃*o B))),
      χ ∈ D (⟨H_A, inferInstance⟩, ⟨H_B, inferInstance⟩, F) := fun H_A _ H_B _ F ↦
    Set.mem_iInter.mp hχ (⟨H_A, inferInstance⟩, ⟨H_B, inferInstance⟩, F)
  have hP_cone : Group.IsBiPositiveCone P := by
    rw [Group.isBiPositiveCone_iff, Group.isLeftPositiveCone_iff]
    refine ⟨⟨fun {w₁ w₂} hw₁ hw₂ ↦ ?_, ?_, fun w ↦ ?_⟩, fun g {w} hw ↦ ?_⟩
    · obtain ⟨H_A, H_B, hA, hB, hmem⟩ :=
        exists_countable_factor_of_countable_set ((Set.countable_singleton w₂).insert w₁)
      obtain ⟨u₁, hu₁⟩ := hmem w₁ (by simp)
      obtain ⟨u₂, hu₂⟩ := hmem w₂ (by simp)
      have hD := hχ_of H_A H_B ∅
      have hu₁' : ι H_A H_B u₁ = w₁ := hu₁
      have hu₂' : ι H_A H_B u₂ = w₂ := hu₂
      have hu₁_mem : χ (ι H_A H_B u₁) = true := by rw [hu₁']; exact hw₁
      have hu₂_mem : χ (ι H_A H_B u₂) = true := by rw [hu₂']; exact hw₂
      have hmul := hD.1.isLeftPositiveCone.mul_mem (a := u₁) (b := u₂) hu₁_mem hu₂_mem
      simpa [P, map_mul, hu₁', hu₂'] using hmul
    · have hD := hχ_of (⊥ : Subgroup A) (⊥ : Subgroup B) ∅
      have h1 := hD.1.isLeftPositiveCone.one_notMem
      simpa [P, map_one] using h1
    · obtain ⟨H_A, H_B, hA, hB, hmem⟩ :=
        exists_countable_factor_of_countable_set (Set.countable_singleton w)
      obtain ⟨u, hu⟩ := hmem w (by simp)
      have hD := hχ_of H_A H_B ∅
      have hu' : ι H_A H_B u = w := hu
      rcases hD.1.isLeftPositiveCone.trichotomy u with rfl | huP | huinvP
      · exact Or.inl (by simpa [map_one] using hu'.symm)
      · exact Or.inr (Or.inl (by simpa [P, hu'] using huP))
      · exact Or.inr (Or.inr (by simpa [P, map_inv, hu'] using huinvP))
    · obtain ⟨H_A, H_B, hA, hB, hmem⟩ :=
        exists_countable_factor_of_countable_set ((Set.countable_singleton w).insert g)
      obtain ⟨ug, hug⟩ := hmem g (by simp)
      obtain ⟨uw, huw⟩ := hmem w (by simp)
      have hD := hχ_of H_A H_B ∅
      have hug' : ι H_A H_B ug = g := hug
      have huw' : ι H_A H_B uw = w := huw
      have huw_mem : χ (ι H_A H_B uw) = true := by rw [huw']; exact hw
      have hconj := hD.1.conj_mem ug huw_mem
      simpa [P, map_mul, map_inv, hug', huw'] using hconj
  refine ⟨P, hP_cone, fun a ↦ ?_, fun b ↦ ?_, fun f g w ↦ ?_⟩
  · have _ : Countable (Subgroup.closure ({a} : Set A)) :=
      countable_subgroup_closure (Set.countable_singleton a)
    exact (hχ_of (Subgroup.closure {a}) ⊥ ∅).2.1 ⟨a, Subgroup.subset_closure rfl⟩
  · have _ : Countable (Subgroup.closure ({b} : Set B)) :=
      countable_subgroup_closure (Set.countable_singleton b)
    exact (hχ_of ⊥ (Subgroup.closure {b}) ∅).2.2.1 ⟨b, Subgroup.subset_closure rfl⟩
  · obtain ⟨H_A, H_B, hA, hB, hmem⟩ :=
      exists_countable_factor_of_countable_set (Set.countable_singleton w)
    obtain ⟨u, hu⟩ := hmem w (by simp)
    have hD := hχ_of H_A H_B {(f, g)}
    have hu' : ι H_A H_B u = w := hu
    simpa [P, hu'] using hD.2.2.2 (f, g) (Finset.mem_singleton_self _) u

end CoprodCompactnessTransfer

end Papers.arxiv_2606_13838
