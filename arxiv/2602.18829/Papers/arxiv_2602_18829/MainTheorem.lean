/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathasivam Kalithasan, Viji Z. Thomas, "On
   the decidability of the integrability of finite groups", arXiv:2602.18829 (v1),
   https://arxiv.org/abs/2602.18829v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18829.ACC2024

import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.GroupTheory.GroupExtension.Of.Surjective

/-!
# Main Cardinality Bound for Integrals of Finite Groups (`arXiv:2602.18829`)

Formalization (under standard Lean axioms) of the Main Theorem from Sathasivam Kalithasan and Viji
Z. Thomas,
*On the decidability of the integrability of finite groups*
(`02.tex`, `arXiv:2602.18829`), bounding the cardinality of an
integral of an integrable finite group $G$ by
$(|\mathrm{Aut}(G)|\,|Z(G)|^{2\mu(G)})^{d(Z(G)) + 1}$, together with non-vacuity witnesses on
centerless and nontrivial-center non-abelian finite integrable groups.

## Main declarations

- `Papers.arxiv_2602_18829.IsIntegrable.exists_integral_card_le`: every integrable finite group
  $G$ admits a finite integral $Q$ in the same universe with
  $|Q| \le (|\mathrm{Aut}(G)|\,|Z(G)|^{2\mu(G)})^{d(Z(G)) + 1}$.
- `Papers.arxiv_2602_18829.IsIntegralOf.exists_integral_card_le`: universe-polymorphic companion
  theorem starting from any integral $H_0$ of a finite group $G$.
- `Papers.arxiv_2602_18829.alternatingGroup_fin_five_main_bound`: non-vacuity witness on the
  centerless finite simple group `alternatingGroup (Fin 5)`.
- `Papers.arxiv_2602_18829.prod_zmod_two_alternatingGroup_fin_five_main_bound`: non-vacuity
  witness on the nontrivial-center non-abelian finite integrable group
  `Multiplicative (ZMod 2) × alternatingGroup (Fin 5)`.

## Source correspondence

- `02.tex`:
  - Introduction unnumbered theorem (`02.tex:104–106`) and Section 3 Main Theorem
    (`02.tex:197–280`): `Papers.arxiv_2602_18829.IsIntegrable.exists_integral_card_le`,
    `Papers.arxiv_2602_18829.IsIntegralOf.exists_integral_card_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped commutatorElement IsMulCommutative

namespace Papers.arxiv_2602_18829

universe u v

/-! ### 1. Commutator and Rank Helpers for Central Extensions -/

private def commutatorMulEquiv {H₁ : Type*} {H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) : commutator H₁ ≃* commutator H₂ :=
  (e.subgroupMap (commutator H₁)).trans
    (MulEquiv.subgroupCongr (map_commutator_of_surjective e.surjective))

private theorem commutatorElement_mul_left_of_mem_center {E : Type*} [Group E] {z a b : E}
    (hz : z ∈ Subgroup.center E) :
    ⁅z * a, b⁆ = ⁅a, b⁆ := by
  have hzinv_b : z⁻¹ * b⁻¹ = b⁻¹ * z⁻¹ :=
    (Subgroup.mem_center_iff.mp ((Subgroup.center E).inv_mem hz) b⁻¹).symm
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  calc
    z * a * b * (a⁻¹ * z⁻¹) * b⁻¹
        = z * (a * b * a⁻¹) * (z⁻¹ * b⁻¹) := by simp only [mul_assoc]
    _ = z * (a * b * a⁻¹) * (b⁻¹ * z⁻¹) := by rw [hzinv_b]
    _ = z * (a * b * a⁻¹ * b⁻¹) * z⁻¹ := by simp only [mul_assoc]
    _ = (a * b * a⁻¹ * b⁻¹) * z * z⁻¹ := by
      rw [(Subgroup.mem_center_iff.mp hz (a * b * a⁻¹ * b⁻¹)).symm]
    _ = a * b * a⁻¹ * b⁻¹ := mul_inv_cancel_right _ _

private theorem commutatorElement_mul_right_of_mem_center {E : Type*} [Group E] {z a b : E}
    (hz : z ∈ Subgroup.center E) :
    ⁅a, z * b⁆ = ⁅a, b⁆ := by
  apply inv_injective
  rw [commutatorElement_inv, commutatorElement_mul_left_of_mem_center hz, commutatorElement_inv]

private theorem commutatorElement_center_mul {E : Type*} [Group E] {z₁ z₂ a₁ a₂ : E}
    (hz₁ : z₁ ∈ Subgroup.center E) (hz₂ : z₂ ∈ Subgroup.center E) :
    ⁅z₁ * a₁, z₂ * a₂⁆ = ⁅a₁, a₂⁆ := by
  rw [commutatorElement_mul_left_of_mem_center hz₁,
    commutatorElement_mul_right_of_mem_center hz₂]

private theorem factorSet_extension_commutatorElement {Qbar M : Type*} [Group Qbar] [CommGroup M]
    [MulDistribMulAction Qbar M] (htriv : ∀ (q : Qbar) (m : M), q • m = m)
    (η : TauCeti.FactorSet Qbar M) (x₁ x₂ : η.Extension) :
    ⁅x₁, x₂⁆ = ⁅(⟨1, x₁.right⟩ : η.Extension), ⟨1, x₂.right⟩⁆ := by
  have hx₁ : η.inl x₁.left * η.canonicalSection x₁.right = x₁ :=
    η.inl_mul_canonicalSection x₁
  have hx₂ : η.inl x₂.left * η.canonicalSection x₂.right = x₂ :=
    η.inl_mul_canonicalSection x₂
  have hcent := η.inl_range_le_center htriv
  have hz₁ : η.inl x₁.left ∈ Subgroup.center η.Extension := hcent ⟨x₁.left, rfl⟩
  have hz₂ : η.inl x₂.left ∈ Subgroup.center η.Extension := hcent ⟨x₂.left, rfl⟩
  calc
    ⁅x₁, x₂⁆ = ⁅η.inl x₁.left * η.canonicalSection x₁.right,
        η.inl x₂.left * η.canonicalSection x₂.right⁆ := by rw [hx₁, hx₂]
    _ = ⁅η.canonicalSection x₁.right, η.canonicalSection x₂.right⁆ :=
      commutatorElement_center_mul hz₁ hz₂
    _ = ⁅(⟨1, x₁.right⟩ : η.Extension), ⟨1, x₂.right⟩⁆ := by
      simp only [TauCeti.FactorSet.canonicalSection_apply]

private theorem nonempty_commutator_mulEquiv_of_extension {E₁ Qbar M : Type*} [Group E₁]
    [Group Qbar] [CommGroup M] [MulDistribMulAction Qbar M]
    (htriv : ∀ (q : Qbar) (m : M), q • m = m) (η : TauCeti.FactorSet Qbar M)
    (φ : E₁ →* η.Extension) (hφ : Function.Injective φ)
    (hsec : ∀ q : Qbar, (⟨1, q⟩ : η.Extension) ∈ φ.range) :
    Nonempty (commutator E₁ ≃* commutator η.Extension) := by
  have hmap : (commutator E₁).map φ = commutator η.Extension := by
    refine le_antisymm ?_ ?_
    · rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    · rw [_root_.commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [factorSet_extension_commutatorElement htriv η a b]
      obtain ⟨u, hu⟩ := hsec a.right
      obtain ⟨v, hv⟩ := hsec b.right
      rw [← hu, ← hv, ← map_commutatorElement]
      exact Subgroup.mem_map_of_mem φ (Subgroup.commutator_mem_commutator trivial trivial)
  exact ⟨((commutator E₁).equivMapOfInjective φ hφ).trans (MulEquiv.subgroupCongr hmap)⟩

private theorem rank_pi_multiplicative_zmod_le {r : ℕ} (n : Fin r → ℕ) (hn : ∀ i, 0 < n i)
    [Group.FG (∀ i : Fin r, Multiplicative (ZMod (n i)))] :
    Group.rank (∀ i : Fin r, Multiplicative (ZMod (n i))) ≤ r := by
  classical
  let X := ∀ i : Fin r, Multiplicative (ZMod (n i))
  let S : Finset X := Finset.univ.image fun i : Fin r ↦
    Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i)))
  have hcl : Subgroup.closure (S : Set X) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∏ i : Fin r,
        (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))) : X) ^
          (Multiplicative.toAdd (x i)).val := by
      ext j
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · have : NeZero (n j) := ⟨(hn j).ne'⟩
        rw [Pi.pow_apply, Pi.mulSingle_eq_same, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
          ZMod.natCast_zmod_val, ofAdd_toAdd]
      · intro i _ hij
        rw [Pi.pow_apply, Pi.mulSingle_eq_of_ne hij.symm, one_pow]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hx]
    refine Subgroup.prod_mem _ fun i _ ↦ Subgroup.pow_mem _ ?_ _
    exact Subgroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact (Group.rank_le hcl).trans (Finset.card_image_le.trans (by simp))

/-! ### 2. Main Construction via Averaging Coboundary and Omega Subgroup -/

section CentralExtension

attribute [local instance] TauCeti.trivialMulDistribMulAction

private theorem factorSet_finset_prod_pow {Qbar Z : Type u} [Group Qbar] [Fintype Qbar]
    [CommGroup Z] (δ : TauCeti.FactorSet Qbar Z) (q r : Qbar) :
    δ (q, r) ^ Nat.card Qbar =
      (∏ x : Qbar, δ (q, x)) * (∏ x : Qbar, δ (r, x)) / (∏ x : Qbar, δ (q * r, x)) := by
  have hmul : ∏ x : Qbar, (δ (q * r, x) * δ (q, r)) =
      ∏ x : Qbar, (δ (r, x) * δ (q, r * x)) := by
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    simpa only [TauCeti.trivialMulDistribMulAction_smul] using δ.isMulCocycle₂ q r x
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at hmul
  have hshift : ∏ x : Qbar, δ (q, r * x) = ∏ y : Qbar, δ (q, y) :=
    Fintype.prod_equiv (Equiv.mulLeft r) _ (fun y ↦ δ (q, y)) fun _ ↦ rfl
  rw [hshift, mul_comm (∏ x : Qbar, δ (r, x)) (∏ x : Qbar, δ (q, x))] at hmul
  exact eq_div_iff_mul_eq'.mpr ((mul_comm _ _).trans hmul)

private theorem nonempty_commutator_mapExtension_of_inj {Qbar A : Type u} {B : Type*}
    [Group Qbar] [CommGroup A] [CommGroup B] (δ : TauCeti.FactorSet Qbar A) (ι : A →*[Qbar] B)
    (hι_inj : Function.Injective ι) :
    Nonempty (commutator δ.Extension ≃* commutator (δ.map ι).Extension) := by
  let i₁ : δ.Extension →* (δ.map ι).Extension := δ.mapExtension ι
  have hi₁_inj : Function.Injective i₁ := by
    intro x y hxy
    have hl := congrArg (fun z : (δ.map ι).Extension ↦ z.left) hxy
    have hr := congrArg (fun z : (δ.map ι).Extension ↦ z.right) hxy
    dsimp only [i₁] at hl hr
    rw [TauCeti.FactorSet.mapExtension_left, TauCeti.FactorSet.mapExtension_left] at hl
    rw [TauCeti.FactorSet.mapExtension_right, TauCeti.FactorSet.mapExtension_right] at hr
    exact TauCeti.FactorSet.Extension.ext (hι_inj hl) hr
  have hi₁_sec : ∀ q : Qbar, (⟨1, q⟩ : (δ.map ι).Extension) ∈ i₁.range := fun q ↦ by
    refine ⟨⟨1, q⟩, TauCeti.FactorSet.Extension.ext ?_ ?_⟩
    · change (δ.mapExtension ι ⟨1, q⟩).left = 1
      rw [TauCeti.FactorSet.mapExtension_left, map_one]
    · change (δ.mapExtension ι ⟨1, q⟩).right = q
      rw [TauCeti.FactorSet.mapExtension_right]
  exact nonempty_commutator_mulEquiv_of_extension (fun _ _ ↦ rfl) (δ.map ι) i₁ hi₁_inj hi₁_sec

private theorem exists_factorSet_pow_card_le {Qbar Z : Type u} [Group Qbar] [Finite Qbar]
    [CommGroup Z] [Finite Z] (δ : TauCeti.FactorSet Qbar Z) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q),
      Nonempty (commutator Q ≃* commutator δ.Extension) ∧
      Nat.card Q ≤ Nat.card Qbar ^ (Group.rank Z + 1) := by
  classical
  let α := Nat.card Qbar
  have hα_pos : 0 < α := Nat.card_pos
  let _instFintypeQbar : Fintype Qbar := Fintype.ofFinite Qbar
  let Φ : Qbar → Z := fun q ↦ ∏ x : Qbar, δ (q, x)
  have hΦ_one : Φ 1 = 1 := Finset.prod_eq_one fun x _ ↦ δ.map_one_fst x
  have hΦ_pow : ∀ q r : Qbar, δ (q, r) ^ α = Φ q * Φ r / Φ (q * r) :=
    factorSet_finset_prod_pow δ
  let d := CommGroup.invariantFactors Z
  have hd := CommGroup.isInvariantFactorChain_invariantFactors Z
  let eZ : Z ≃* ∀ i : Fin d.length, Multiplicative (ZMod d[i]) :=
    (CommGroup.nonempty_mulEquiv_invariantFactors Z).some
  let X := ∀ i : Fin d.length, Multiplicative (ZMod (α * d[i]))
  have hX_pos : ∀ i : Fin d.length, 0 < α * d[i] := fun i ↦
    Nat.mul_pos hα_pos (hd.pos (List.getElem_mem i.2))
  have : ∀ i : Fin d.length, NeZero (α * d[i]) := fun i ↦ ⟨(hX_pos i).ne'⟩
  have : ∀ i : Fin d.length, NeZero d[i] := fun i ↦ ⟨(hd.pos (List.getElem_mem i.2)).ne'⟩
  have : Finite X := Finite.of_equiv (∀ i : Fin d.length, ZMod (α * d[i]))
    (Equiv.piCongrRight fun _ ↦ Multiplicative.toAdd).symm
  have hfgX : Group.FG X := Monoid.fg_of_finite
  let ι : Z →*[Qbar] X :=
    { toFun := fun z i ↦ Multiplicative.ofAdd
        (ZMod.mulCastHom α (mul_comm α d[i]).symm (Multiplicative.toAdd (eZ z i)))
      map_one' := by ext i; simp [X]
      map_mul' := fun z₁ z₂ ↦ by ext i; simp [X, map_mul]
      map_smul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := by
    intro z₁ z₂ h
    apply eZ.injective
    ext i
    have hi := Multiplicative.ofAdd.injective (congrFun h i)
    exact Multiplicative.toAdd.injective
      (ZMod.mulCastHom_injective α (mul_comm α d[i]).symm hα_pos.ne' hi)
  let β : Qbar → X := fun q i ↦
    Multiplicative.ofAdd (ZMod.cast (Multiplicative.toAdd (eZ (Φ q) i)))
  have hβ_one : β 1 = 1 := by
    ext i
    simp [X, β, hΦ_one]
  have hβ_pow : ∀ q : Qbar, β q ^ α = ι (Φ q) := by
    intro q
    ext i
    rw [Pi.pow_apply]
    change Multiplicative.ofAdd (α • ZMod.cast (Multiplicative.toAdd (eZ (Φ q) i))) =
      Multiplicative.ofAdd
        (ZMod.mulCastHom α (mul_comm α d[i]).symm (Multiplicative.toAdd (eZ (Φ q) i)))
    congr 1
    rw [nsmul_eq_mul, ZMod.mulCastHom_apply]
    exact mul_comm _ _
  let Ψ : Qbar → X := fun q ↦ (β q)⁻¹
  have hΨ_one : Ψ 1 = 1 := by simp [Ψ, hβ_one]
  let b : TauCeti.FactorSet Qbar X :=
    { toFun := fun p ↦ Ψ p.1 * Ψ p.2 / Ψ (p.1 * p.2)
      isMulCocycle₂' := fun g h j ↦ by
        change (Ψ (g * h) * Ψ j / Ψ (g * h * j)) * (Ψ g * Ψ h / Ψ (g * h)) =
          (Ψ h * Ψ j / Ψ (h * j)) * (Ψ g * Ψ (h * j) / Ψ (g * (h * j)))
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_div, mul_assoc]
        abel
      map_one_one' := by simp [hΨ_one] }
  let δ' : TauCeti.FactorSet Qbar X := δ.map ι
  let δProd : TauCeti.FactorSet Qbar X :=
    { toFun := fun p ↦ δ' p * b p
      isMulCocycle₂' := fun g h j ↦ by
        have h1 := δ'.isMulCocycle₂ g h j
        have h2 := b.isMulCocycle₂ g h j
        change (δ' (g * h, j) * b (g * h, j)) * (δ' (g, h) * b (g, h)) =
          δ' (h, j) * b (h, j) * (δ' (g, h * j) * b (g, h * j))
        change δ' (g * h, j) * δ' (g, h) = δ' (h, j) * δ' (g, h * j) at h1
        change b (g * h, j) * b (g, h) = b (h, j) * b (g, h * j) at h2
        rw [mul_mul_mul_comm (δ' (g * h, j)), h1, h2, mul_mul_mul_comm (δ' (h, j))]
      map_one_one' := by simp [δ'.map_one_one, b.map_one_one] }
  have hδProd_pow : ∀ p : Qbar × Qbar, δProd p ^ α = 1 := by
    rintro ⟨q, r⟩
    change (δ' (q, r) * (Ψ q * Ψ r / Ψ (q * r))) ^ α = 1
    rw [TauCeti.FactorSet.map_apply, mul_pow, ← map_pow ι, hΦ_pow q r, map_div, map_mul,
      div_pow, mul_pow]
    simp only [Ψ, inv_pow, hβ_pow]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_one]
    abel
  let W := omegaSubgroup X α
  let δ'' : TauCeti.FactorSet Qbar W :=
    { toFun := fun p ↦ ⟨δProd p, mem_omegaSubgroup_iff.mpr (hδProd_pow p)⟩
      isMulCocycle₂' := fun g h j ↦ Subtype.ext (δProd.isMulCocycle₂ g h j)
      map_one_one' := Subtype.ext δProd.map_one_one }
  let Q : Type u := δ''.Extension
  let e₁₂ : δ'.Extension ≃* δProd.Extension :=
    (TauCeti.FactorSet.rescaleEquiv δ' δProd β fun g h ↦ by
      change δ' (g, h) * β (g * h) =
        (δ' (g, h) * ((β g)⁻¹ * (β h)⁻¹ / (β (g * h))⁻¹)) * (β h * β g)
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div, ofMul_inv]
      abel).toMulEquiv
  obtain ⟨e_δ_δ'⟩ := nonempty_commutator_mapExtension_of_inj δ ι hι_inj
  let j₂ : Q →* δProd.Extension :=
    { toFun := fun x ↦ ⟨x.left.1, x.right⟩
      map_one' := rfl
      map_mul' := fun x y ↦ by ext <;> rfl }
  have hj₂_inj : Function.Injective j₂ := by
    intro x y hxy
    have hl : x.left = y.left :=
      Subtype.ext (congrArg (fun z : δProd.Extension ↦ z.left) hxy)
    have hr : x.right = y.right := congrArg (fun z : δProd.Extension ↦ z.right) hxy
    exact TauCeti.FactorSet.Extension.ext hl hr
  have hj₂_sec : ∀ q : Qbar, (⟨1, q⟩ : δProd.Extension) ∈ j₂.range := fun q ↦ ⟨⟨1, q⟩, rfl⟩
  obtain ⟨e_Q_δProd⟩ := nonempty_commutator_mulEquiv_of_extension
    (fun _ _ ↦ rfl) δProd j₂ hj₂_inj hj₂_sec
  have hcomm : Nonempty (commutator Q ≃* commutator δ.Extension) :=
    ⟨e_Q_δProd.trans ((commutatorMulEquiv e₁₂.symm).trans e_δ_δ'.symm)⟩
  have hrankX : Group.rank X ≤ Group.rank Z := by
    have h1 : Group.rank X ≤ d.length :=
      @rank_pi_multiplicative_zmod_le d.length (fun i ↦ α * d[i]) hX_pos hfgX
    exact h1.trans (CommGroup.rank_eq_length_invariantFactors Z).symm.le
  have hcardW : Nat.card W ≤ α ^ Group.rank Z :=
    (natCard_omegaSubgroup_le hα_pos).trans (Nat.pow_le_pow_right hα_pos hrankX)
  have hcardQ : Nat.card Q ≤ α ^ (Group.rank Z + 1) := by
    calc
      Nat.card Q = Nat.card (W × Qbar) :=
        Nat.card_congr (TauCeti.FactorSet.Extension.equivProd δ'')
      _ = Nat.card W * α := Nat.card_prod _ _
      _ ≤ α ^ Group.rank Z * α := Nat.mul_le_mul_right α hcardW
      _ = α ^ (Group.rank Z + 1) := (pow_succ α _).symm
  exact ⟨Q, inferInstance, inferInstance, hcomm, hcardQ⟩

private theorem exists_integral_card_le_of_finite_integral {G H : Type u} [Group G] [Finite G]
    [Group H] [Finite H] (hH_int : IsIntegralOf H G)
    (hcardQbar : Nat.card (H ⧸ Subgroup.center H) ≤
      Nat.card (MulAut G) * Nat.card (Subgroup.center G) ^ (2 * maxIrredGenCard G))
    (hrankZ : Group.rank (Subgroup.center H) ≤ Group.rank (Subgroup.center G)) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q), IsIntegralOf Q G ∧
      Nat.card Q ≤
        (Nat.card (MulAut G) * Nat.card (Subgroup.center G) ^ (2 * maxIrredGenCard G)) ^
          (Group.rank (Subgroup.center G) + 1) := by
  let Qbar := H ⧸ Subgroup.center H
  let S : GroupExtension (Subgroup.center H) H Qbar :=
    GroupExtension.ofMulEquivKer (QuotientGroup.mk'_surjective (Subgroup.center H))
      (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' (Subgroup.center H))).symm
  have hS_central : S.inl.range ≤ Subgroup.center H := by
    rw [S.range_inl_eq_ker_rightHom]
    change (GroupExtension.ofMulEquivKer (QuotientGroup.mk'_surjective (Subgroup.center H))
      (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' (Subgroup.center H))).symm).rightHom.ker ≤
      Subgroup.center H
    rw [GroupExtension.ofMulEquivKer_rightHom, QuotientGroup.ker_mk']
  have hact : TauCeti.GroupExtension.InducesAction S :=
    (TauCeti.GroupExtension.inducesAction_iff_smul_eq_self hS_central).mpr fun _ _ ↦ rfl
  let σ := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  let δ : TauCeti.FactorSet Qbar (Subgroup.center H) :=
    TauCeti.GroupExtension.factorSet σ (TauCeti.GroupExtension.normalizeSection_one _) hact
  let equiv_δ : δ.Extension ≃* H :=
    (TauCeti.GroupExtension.factorSetToGroupExtensionEquiv σ _ hact).toMulEquiv
  obtain ⟨Q, _, _, ⟨eQ⟩, hcardQ⟩ := exists_factorSet_pow_card_le δ
  obtain ⟨eH⟩ := hH_int
  have hQ_int : IsIntegralOf Q G :=
    ⟨eQ.trans ((commutatorMulEquiv equiv_δ).trans eH)⟩
  have hcardQ' : Nat.card Q ≤
      (Nat.card (MulAut G) * Nat.card (Subgroup.center G) ^ (2 * maxIrredGenCard G)) ^
        (Group.rank (Subgroup.center G) + 1) := by
    have hpowZ : Nat.card Qbar ^ (Group.rank (Subgroup.center H) + 1) ≤
        Nat.card Qbar ^ (Group.rank (Subgroup.center G) + 1) :=
      Nat.pow_le_pow_right Nat.card_pos (Nat.add_le_add_right hrankZ 1)
    exact (hcardQ.trans hpowZ).trans (Nat.pow_le_pow_left hcardQbar _)
  exact ⟨Q, inferInstance, inferInstance, hQ_int, hcardQ'⟩

end CentralExtension

/-! ### 3. Main Theorem (`02.tex:104–106, 197–280`) -/

/-- **Main Theorem (`02.tex:104–106, 197–280`)**: every integrable finite group $G$ admits a
finite integral $Q$ (in the same universe as $G$) satisfying
$|Q| \le (|\mathrm{Aut}(G)|\,|Z(G)|^{2\mu(G)})^{d(Z(G)) + 1}$. -/
theorem IsIntegrable.exists_integral_card_le {G : Type u} [Group G] [Finite G]
    (hG : IsIntegrable G) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q), IsIntegralOf Q G ∧
      Nat.card Q ≤
        (Nat.card (MulAut G) * Nat.card (Subgroup.center G) ^ (2 * maxIrredGenCard G)) ^
          (Group.rank (Subgroup.center G) + 1) := by
  obtain ⟨H, _, _, hH_int, -, -, hcardQbar, hrankZ⟩ := hG.exists_finite_integral_properties
  exact exists_integral_card_le_of_finite_integral hH_int hcardQbar hrankZ

/-- Given any integral $H_0$ (in an arbitrary universe) of a finite group $G$, there exists a
finite integral $Q$ of $G$ (in the same universe as $G$) satisfying
$|Q| \le (|\mathrm{Aut}(G)|\,|Z(G)|^{2\mu(G)})^{d(Z(G)) + 1}$. -/
theorem IsIntegralOf.exists_integral_card_le {H₀ : Type v} {G : Type u} [Group H₀] [Group G]
    [Finite G] (hH₀ : IsIntegralOf H₀ G) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q), IsIntegralOf Q G ∧
      Nat.card Q ≤
        (Nat.card (MulAut G) * Nat.card (Subgroup.center G) ^ (2 * maxIrredGenCard G)) ^
          (Group.rank (Subgroup.center G) + 1) :=
  hH₀.isIntegrable.exists_integral_card_le

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

private theorem not_isMulCommutative_of_isIntegralOf {Q G : Type*} [Group Q] [Group G]
    (hQ : IsIntegralOf Q G) (hG : ¬ IsMulCommutative G) : ¬ IsMulCommutative Q := by
  intro _
  obtain ⟨e⟩ := hQ
  have : IsMulCommutative (commutator Q) := ⟨⟨fun a b ↦ Subtype.ext (mul_comm' a.1 b.1)⟩⟩
  exact hG (Function.Surjective.isMulCommutative (f := (e : commutator Q →* G)) e.surjective)

/-- Intended-domain non-vacuity witness on a centerless non-abelian finite simple group:
`alternatingGroup (Fin 5)` is non-abelian, finite, centerless, and integrable, and
`Papers.arxiv_2602_18829.IsIntegrable.exists_integral_card_le` produces a non-abelian finite
integral $Q$ satisfying the main cardinality bound. -/
theorem alternatingGroup_fin_five_main_bound :
    let G : Type := alternatingGroup (Fin 5)
    ¬ IsMulCommutative G ∧
    Finite G ∧
    Subgroup.center G = ⊥ ∧
    IsIntegrable G ∧
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q),
      ¬ IsMulCommutative Q ∧
      IsIntegralOf Q G ∧
      Nat.card Q ≤
        (Nat.card (MulAut G) * Nat.card (Subgroup.center G) ^ (2 * maxIrredGenCard G)) ^
          (Group.rank (Subgroup.center G) + 1) ∧
      Nat.card Q ≤ Nat.card (MulAut G) := by
  intro G
  obtain ⟨hnoncomm, hcenter, -, -⟩ := alternatingGroup_fin_five_integral_properties
  have hG_int : IsIntegrable G := isIntegrable_alternatingGroup_fin_five
  obtain ⟨Q, _, _, hQ_int, hQ_bound⟩ := hG_int.exists_integral_card_le
  have hQ_noncomm : ¬ IsMulCommutative Q := not_isMulCommutative_of_isIntegralOf hQ_int hnoncomm
  have hZ_card : Nat.card (Subgroup.center G) = 1 := by
    rw [hcenter, Subgroup.card_bot]
  have hZ_sub : Subsingleton (Subgroup.center G) :=
    (Nat.card_eq_one_iff_unique.mp hZ_card).1
  have hZ_rank : Group.rank (Subgroup.center G) = 0 := Group.rank_eq_zero _
  have hQ_simp : Nat.card Q ≤ Nat.card (MulAut G) := by
    simpa only [hZ_card, one_pow, mul_one, hZ_rank, zero_add, pow_one] using hQ_bound
  exact ⟨hnoncomm, inferInstance, hcenter, hG_int, Q, inferInstance, inferInstance,
    hQ_noncomm, hQ_int, hQ_bound, hQ_simp⟩

/-- Intended-domain non-vacuity witness on a nontrivial-center non-abelian finite integrable group:
`Multiplicative (ZMod 2) × alternatingGroup (Fin 5)` is non-abelian, finite, integrable, has
nontrivial center of order $2$ and rank $1$, and
`Papers.arxiv_2602_18829.IsIntegrable.exists_integral_card_le` yields a finite non-abelian
integral $Q$ with $|Q| \le (|\mathrm{Aut}(G)| \cdot 2^{2\mu(G)})^2$. -/
theorem prod_zmod_two_alternatingGroup_fin_five_main_bound :
    let G := Multiplicative (ZMod 2) × alternatingGroup (Fin 5)
    ¬ IsMulCommutative G ∧
    Finite G ∧
    IsIntegrable G ∧
    Nontrivial (Subgroup.center G) ∧
    Nat.card (Subgroup.center G) = 2 ∧
    Group.rank (Subgroup.center G) = 1 ∧
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q),
      ¬ IsMulCommutative Q ∧
      IsIntegralOf Q G ∧
      Nat.card Q ≤ (Nat.card (MulAut G) * 2 ^ (2 * maxIrredGenCard G)) ^ 2 := by
  intro G
  obtain ⟨hnoncomm, hZ_nontriv, hZ_card, hG_int, -⟩ :=
    prod_zmod_two_alternatingGroup_fin_five_integral_properties
  have : IsCyclic (Subgroup.center G) := isCyclic_of_prime_card hZ_card
  have hZ_rank : Group.rank (Subgroup.center G) = 1 := by
    rw [CommGroup.rank_eq_length_invariantFactors (Subgroup.center G),
      CommGroup.invariantFactors_eq_singleton_card_of_isCyclic]
    simp
  obtain ⟨Q, _, _, hQ_int, hQ_bound⟩ := hG_int.exists_integral_card_le
  have hQ_noncomm : ¬ IsMulCommutative Q := not_isMulCommutative_of_isIntegralOf hQ_int hnoncomm
  rw [hZ_card, hZ_rank] at hQ_bound
  exact ⟨hnoncomm, inferInstance, hG_int, hZ_nontriv, hZ_card, hZ_rank,
    Q, inferInstance, inferInstance, hQ_noncomm, hQ_int, hQ_bound⟩

end Papers.arxiv_2602_18829
