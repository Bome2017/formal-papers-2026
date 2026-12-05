module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Transfer kernels and
   the Schur multiplier", arXiv:2610.38640v1, https://arxiv.org/abs/2610.38640. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ExteriorPower.AbelianSchurMultiplier
public import PaperLib.GroupTheory.GroupExtension.GaneaSequence
public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.GroupTheory.SpecificGroups.KleinFour

import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Section 2: Schur Multipliers, Stem Extensions, Schur Covers, and Lemma 1

Formalization of Section 2 ("The Schur multiplier") of Franz Lemmermeyer's
*"Transfer kernels and the Schur multiplier"* (`arXiv:2610.38640v1`):

* Standard facts `(F0)` (`schurMultiplier_addEquiv_H2`,
  `schurMultiplier_finite_and_annihilated`), `(F1)` Hopf's formula
  (`schurMultiplier_hopf_formula`), `(F2)` abelian product and cyclic vanishing formulas
  (`schurMultiplier_pi_multiplicative_zmod`, `schurMultiplier_subsingleton_of_isCyclic`), and
  `(F3)` lifting generating sets across stem central extensions
  (`closure_lifts_eq_top_of_isStemExtension`, `closure_range_lift_eq_top_of_isStemExtension`).
* Schur covers (`IsSchurCover`), kernel divisibility/maximality and uniqueness up to isomorphism
  (`schurCover_ker_mulEquiv`), and existence of a Schur cover for any group (`exists_schurCover`).
* The Klein four-group witness $M(C_2 \times C_2) \simeq+ \mathbb{Z}/2\mathbb{Z}$
  (`schurMultiplier_kleinFour_addEquiv`) together with its two Schur covers
  $D_8 = \mathrm{DihedralGroup}\, 4$ and $Q_8 = \mathrm{QuaternionGroup}\, 2$.
* **Lemma 1**: $\mathrm{coker}(M(G) \to M(G / Z)) \simeq+ Z \cap G'$ for any central subgroup
  $Z \le Z(G)$ (`cokerSchurMultiplierQuotientAddEquiv`, `lemma_key`).
-/

public section

namespace Papers.arxiv_2610_38640

open Subgroup
open scoped commutatorElement TensorProduct

universe u

/-! ## 1. Standard Facts `(F0)`–`(F3)` -/

section StandardFacts

/-- **(F0), part 1**: $M(G) \simeq+ H_2(G, \mathbb{Z})$ for any group $G : \mathrm{Type}$. -/
noncomputable def schurMultiplier_addEquiv_H2 (G : Type) [Group G] :
    Group.SchurMultiplier G ≃+ groupHomology.H2 (Rep.trivial ℤ G ℤ) :=
  Group.schurMultiplierAddEquivH2 G

/-- **(F0), part 2**: For a finite group $G$, $M(G)$ is finite and annihilated by $|G|$. -/
theorem schurMultiplier_finite_and_annihilated (G : Type u) [Group G] [Finite G] :
    Finite (Group.SchurMultiplier G) ∧
      ∀ x : Group.SchurMultiplier G, Nat.card G • x = 0 :=
  ⟨inferInstance, Group.SchurMultiplier.nsmul_card_eq_zero⟩

/-- **(F1) Hopf's formula**: for any presentation $G \cong F / R$ with $F$ free,
$M(G) \simeq+ (R \cap [F, F]) / [F, R]$. -/
noncomputable def schurMultiplier_hopf_formula {α : Type*} {G : Type u} [Group G]
    (π : FreeGroup α →* G) (hp : Function.Surjective π) :
    Group.SchurMultiplier G ≃+
      Additive (↥(π.ker ⊓ commutator (FreeGroup α)) ⧸
        ⁅(⊤ : Subgroup (FreeGroup α)), π.ker⁆.subgroupOf (π.ker ⊓ commutator (FreeGroup α))) :=
  Group.SchurMultiplier.hopfFreeAddEquiv π hp

/-- **(F2), cyclic case**: the Schur multiplier of any cyclic group is trivial. -/
theorem schurMultiplier_subsingleton_of_isCyclic (G : Type u) [Group G] [IsCyclic G] :
    Subsingleton (Group.SchurMultiplier G) :=
  Group.SchurMultiplier.subsingleton_of_isCyclic G

private def piSnocMulEquiv {r : ℕ} (m : Fin (r + 1) → ℕ) :
    (∀ i : Fin (r + 1), Multiplicative (ZMod (m i))) ≃*
      (∀ i : Fin r, Multiplicative (ZMod (m i.castSucc))) ×
        Multiplicative (ZMod (m (Fin.last r))) where
  toFun f := (Fin.init f, f (Fin.last r))
  invFun p := Fin.snoc p.1 p.2
  left_inv := Fin.snoc_init_self
  right_inv _ := Prod.ext (by simp) (by simp)
  map_mul' _ _ := rfl

private def ltPairSnocEquiv (r : ℕ) :
    {p : Fin r × Fin r // p.1 < p.2} ⊕ Fin r ≃
      {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} where
  toFun
    | .inl ⟨⟨i, j⟩, hij⟩ => ⟨(i.castSucc, j.castSucc), Fin.castSucc_lt_castSucc_iff.mpr hij⟩
    | .inr i => ⟨(i.castSucc, Fin.last r), Fin.castSucc_lt_last i⟩
  invFun
    | ⟨⟨i, j⟩, hij⟩ =>
      if hj : j = Fin.last r then
        .inr ⟨i.1, by have h : i.1 < j.1 := hij; rw [hj, Fin.val_last] at h; exact h⟩
      else
        have hjlt : j.1 < r := Fin.lt_last_iff_ne_last.mpr hj
        have hilt : i.1 < r := Nat.lt_trans hij hjlt
        .inl ⟨(⟨i.1, hilt⟩, ⟨j.1, hjlt⟩), hij⟩
  left_inv := by
    rintro (⟨⟨i, j⟩, hij⟩ | i)
    · have hj : j.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last j).ne
      simp [hj]
    · simp
  right_inv := by
    rintro ⟨⟨i, j⟩, hij⟩
    by_cases hj : j = Fin.last r
    · subst hj; simp
    · simp [hj]

private def piSumAddEquiv {α β : Type*} (P : α ⊕ β → Type*)
    [∀ s, AddCommGroup (P s)] :
    ((∀ a, P (.inl a)) × (∀ b, P (.inr b))) ≃+ (∀ s : α ⊕ β, P s) where
  toFun p := Sum.rec p.1 p.2
  invFun h := (fun a ↦ h (.inl a), fun b ↦ h (.inr b))
  left_inv _ := rfl
  right_inv _ := funext fun s ↦ by cases s <;> rfl
  map_add' _ _ := funext fun s ↦ by cases s <;> rfl

/-- **(F2), general finite abelian product formula**: for any tuple $m : \mathrm{Fin}\, r \to
\mathbb{N}$,
$M\bigl(\prod_{i : \mathrm{Fin}\, r} C_{m_i}\bigr) \simeq+
\prod_{i < j} C_{\gcd(m_i, m_j)}$. -/
noncomputable def schurMultiplier_pi_multiplicative_zmod :
    ∀ {r : ℕ} (m : Fin r → ℕ),
      Group.SchurMultiplier (∀ i : Fin r, Multiplicative (ZMod (m i))) ≃+
        (∀ p : {p : Fin r × Fin r // p.1 < p.2}, ZMod (Nat.gcd (m p.1.1) (m p.1.2)))
  | 0, m =>
      have : Subsingleton (Group.SchurMultiplier (∀ i : Fin 0, Multiplicative (ZMod (m i)))) :=
        Group.SchurMultiplier.subsingleton_of_isCyclic _
      have : IsEmpty {p : Fin 0 × Fin 0 // p.1 < p.2} := ⟨fun p ↦ Fin.elim0 p.1.1⟩
      { toFun := fun _ ↦ isEmptyElim
        invFun := fun _ ↦ 0
        left_inv := fun _ ↦ Subsingleton.elim _ _
        right_inv := fun _ ↦ funext isEmptyElim
        map_add' := fun _ _ ↦ funext isEmptyElim }
  | r + 1, m =>
      let mInit : Fin r → ℕ := fun i ↦ m i.castSucc
      let ih := schurMultiplier_pi_multiplicative_zmod mInit
      have : Subsingleton (Group.SchurMultiplier (Multiplicative (ZMod (m (Fin.last r))))) :=
        Group.SchurMultiplier.subsingleton_of_isCyclic _
      let dropRight :
          (Group.SchurMultiplier (∀ i : Fin r, Multiplicative (ZMod (mInit i))) ×
            Group.SchurMultiplier (Multiplicative (ZMod (m (Fin.last r))))) ≃+
            Group.SchurMultiplier (∀ i : Fin r, Multiplicative (ZMod (mInit i))) :=
        { toFun := Prod.fst
          invFun := fun x ↦ (x, 0)
          left_inv := fun ⟨_, y⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 y)
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      let addL :
          Additive (∀ i : Fin r, Multiplicative (ZMod (mInit i))) ≃ₗ[ℤ]
            (∀ i : Fin r, ZMod (mInit i)) :=
        ((AddEquiv.piAdditive _).trans
          (AddEquiv.piCongrRight fun i ↦ AddEquiv.additiveMultiplicative (ZMod (mInit i)))
        ).toIntLinearEquiv
      let addR :
          Additive (Multiplicative (ZMod (m (Fin.last r)))) ≃ₗ[ℤ] ZMod (m (Fin.last r)) :=
        (AddEquiv.additiveMultiplicative (ZMod (m (Fin.last r)))).toIntLinearEquiv
      let tensorEquiv :
          TensorProduct ℤ
              (Additive (∀ i : Fin r, Multiplicative (ZMod (mInit i))))
              (Additive (Multiplicative (ZMod (m (Fin.last r))))) ≃+
            (∀ i : Fin r, ZMod (Nat.gcd (mInit i) (m (Fin.last r)))) :=
        (TensorProduct.congr addL addR).toAddEquiv.trans <|
          (TensorProduct.piLeft ℤ (ZMod (m (Fin.last r)))
              (fun i : Fin r ↦ ZMod (mInit i))).toAddEquiv.trans <|
            AddEquiv.piCongrRight fun i ↦
              ZMod.tensorProductAddEquivGcd (mInit i) (m (Fin.last r))
      let Q := fun q : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} ↦
        ZMod (Nat.gcd (m q.1.1) (m q.1.2))
      let sumTarget :
          ((∀ p : {p : Fin r × Fin r // p.1 < p.2}, ZMod (Nat.gcd (mInit p.1.1) (mInit p.1.2))) ×
            (∀ i : Fin r, ZMod (Nat.gcd (mInit i) (m (Fin.last r))))) ≃+
            (∀ q, Q q) :=
        (piSumAddEquiv (fun s ↦ Q (ltPairSnocEquiv r s))).trans
          (LinearEquiv.piCongrLeft' ℤ Q (ltPairSnocEquiv r).symm).symm.toAddEquiv
      (Group.SchurMultiplier.congr (piSnocMulEquiv m)).toAddEquiv.trans <|
        (Group.SchurMultiplier.prodAddEquiv _ _).trans <|
          ((dropRight.trans ih).prodCongr tensorEquiv).trans sumTarget

/-- **(F3) Lifting generating sets across a stem central extension**: if
$1 \to A \to \Gamma \xrightarrow{p} G \to 1$ is a stem central extension and $p(S)$ generates $G$,
then $S$ generates $\Gamma$. -/
theorem closure_lifts_eq_top_of_isStemExtension {Γ G : Type*} [Group Γ] [Group G]
    {p : Γ →* G} (hp : p.IsStemExtension) {S : Set Γ}
    (hgen : Subgroup.closure (p '' S) = ⊤) : Subgroup.closure S = ⊤ := by
  let Y : Subgroup Γ := Subgroup.closure S
  have hYp : Y.map p = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, Subgroup.subset_closure hs, rfl⟩
  have hdecomp (x : Γ) : ∃ y ∈ Y, ∃ a ∈ p.ker, x = y * a := by
    obtain ⟨y, hyY, hyx⟩ : p x ∈ Y.map p := hYp ▸ Subgroup.mem_top (p x)
    refine ⟨y, hyY, y⁻¹ * x, ?_, by simp⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
  have hcomm_le : commutator Γ ≤ Y := by
    rw [_root_.commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x₁, x₂, rfl⟩
    obtain ⟨y₁, hy₁, a₁, ha₁, rfl⟩ := hdecomp x₁
    obtain ⟨y₂, hy₂, a₂, ha₂, rfl⟩ := hdecomp x₂
    have hp₁ : p (y₁ * a₁) = p y₁ := by rw [map_mul, MonoidHom.mem_ker.mp ha₁, mul_one]
    have hp₂ : p (y₂ * a₂) = p y₂ := by rw [map_mul, MonoidHom.mem_ker.mp ha₂, mul_one]
    rw [MonoidHom.commutatorElement_eq_of_ker_le_center hp.ker_le_center hp₁ hp₂]
    exact Y.mul_mem (Y.mul_mem (Y.mul_mem hy₁ hy₂) (Y.inv_mem hy₁)) (Y.inv_mem hy₂)
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hyY, a, ha_ker, rfl⟩ := hdecomp x
  exact Y.mul_mem hyY (hcomm_le (hp.ker_le_commutator ha_ker))

/-- Variant of `(F3)` for an explicit lift $s : T \to \Gamma$ of a generating set
$T \subseteq G$. -/
theorem closure_range_lift_eq_top_of_isStemExtension {Γ G : Type*} [Group Γ] [Group G]
    {p : Γ →* G} (hp : p.IsStemExtension) {T : Set G} (hT : Subgroup.closure T = ⊤)
    (s : T → Γ) (hs : ∀ t : T, p (s t) = t.1) : Subgroup.closure (Set.range s) = ⊤ := by
  refine closure_lifts_eq_top_of_isStemExtension hp ?_
  rw [show p '' Set.range s = T from ?_, hT]
  ext g
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (hs t).symm ▸ t.2, fun hg ↦ ⟨⟨g, hg⟩, hs ⟨g, hg⟩⟩⟩

end StandardFacts

/-! ## 2. Schur Covers: Bounds, Maximal-Order Isomorphism, and Existence -/

section SchurCover

/-- A surjective homomorphism $p \colon D \to^* G$ is a **Schur cover** of $G$ if it is a stem
central extension with $|\ker(p)| = |M(G)|$. -/
def IsSchurCover {D G : Type*} [Group D] [Group G] (p : D →* G) : Prop :=
  p.IsStemExtension ∧ Nat.card ↥p.ker = Nat.card (Group.SchurMultiplier G)

/-- A stem central extension $p \colon D \to^* G$ of a finite group $G$ has maximal kernel order
among all stem central extensions of $G$ in universe $u$. -/
def IsMaximalStemExtension {D G : Type u} [Group D] [Group G] (p : D →* G) : Prop :=
  p.IsStemExtension ∧
    ∀ (E : Type u) [Group E] (q : E →* G), q.IsStemExtension → Nat.card ↥q.ker ≤ Nat.card ↥p.ker

/-- For any stem central extension $p \colon E \to^* G$, $|\ker(p)| \mid |M(G)|$. -/
theorem card_ker_dvd_card_schurMultiplier {E : Type*} {G : Type u} [Group E] [Group G]
    {p : E →* G} (hp : p.IsStemExtension) :
    Nat.card ↥p.ker ∣ Nat.card (Group.SchurMultiplier G) :=
  hp.card_ker_dvd_card_schurMultiplier'

/-- For any stem central extension $p \colon E \to^* G$ of a finite group $G$,
$|\ker(p)| \le |M(G)|$. -/
theorem card_ker_le_card_schurMultiplier {E : Type*} {G : Type u} [Group E] [Group G] [Finite G]
    {p : E →* G} (hp : p.IsStemExtension) :
    Nat.card ↥p.ker ≤ Nat.card (Group.SchurMultiplier G) :=
  Nat.le_of_dvd Nat.card_pos (card_ker_dvd_card_schurMultiplier hp)

/-- For a finite group $G$, any stem central extension $p \colon E \to^* G$ satisfying
$|M(G)| \le |\ker(p)|$ has kernel canonically isomorphic to $\mathrm{Multiplicative}(M(G))$ via the
Schur transgression, and in particular satisfies `IsSchurCover p`. -/
noncomputable def schurCover_ker_mulEquiv {E : Type*} {G : Type u} [Group E] [Group G] [Finite G]
    {p : E →* G} (hp : p.IsStemExtension)
    (hle : Nat.card (Group.SchurMultiplier G) ≤ Nat.card ↥p.ker) :
    Multiplicative (Group.SchurMultiplier G) ≃* ↥p.ker :=
  let _ : Finite ↥p.ker := hp.finite_ker'
  let _ : Fintype (Multiplicative (Group.SchurMultiplier G)) := Fintype.ofFinite _
  let _ : Fintype ↥p.ker := Fintype.ofFinite _
  have hcard_eq : Nat.card (Multiplicative (Group.SchurMultiplier G)) = Nat.card ↥p.ker := by
    rw [Nat.card_congr Multiplicative.toAdd]
    exact le_antisymm hle (card_ker_le_card_schurMultiplier hp)
  have hbij : Function.Bijective hp.toIsCentralExtension.schurTransgression :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨hp.surjective_schurTransgression', by simpa only [Nat.card_eq_fintype_card] using hcard_eq⟩
  MulEquiv.ofBijective hp.toIsCentralExtension.schurTransgression hbij

/-- **Existence of Schur covers** for arbitrary (and in particular finite) groups $G$: there exists
a stem central extension $q \colon D \to^* G$ with
$\mathrm{Multiplicative}(M(G)) \simeq^* \ker(q)$. -/
theorem exists_schurCover_mulEquiv (G : Type u) [Group G] :
    ∃ (D : Type u) (_ : Group D) (q : D →* G),
      q.IsStemExtension ∧ Nonempty (Multiplicative (Group.SchurMultiplier G) ≃* ↥q.ker) := by
  let F := FreeGroup G
  let π : F →* G := FreeGroup.prod
  let R : Subgroup F := π.ker
  let N : Subgroup F := ⁅(⊤ : Subgroup F), R⁆
  let _ : R.Normal := π.normal_ker
  let _ : N.Normal := Subgroup.commutator_normal ⊤ R
  let E₀ := F ⧸ N
  let qN : F →* E₀ := QuotientGroup.mk' N
  let p₀ : E₀ →* G := QuotientGroup.lift N π (Subgroup.commutator_le_right ⊤ R)
  have hp₀_surj : Function.Surjective p₀ := fun g ↦ ⟨qN (FreeGroup.of g), FreeGroup.prod.of⟩
  have hp₀_cen : p₀.ker ≤ Subgroup.center E₀ := fun x hx ↦ by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N x
    refine Subgroup.mem_center_iff.mpr fun y ↦ ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact QuotientGroup.commute_mk_iff.mpr
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) hx)
  let _ : (N.subgroupOf R).Normal := groupHomology.instNormalMutualCommutatorSubgroupOf F R
  let _ : CommGroup (R ⧸ N.subgroupOf R) := groupHomology.instCommGroupRelatorQuotient F R
  let _ : CommGroup ↥p₀.ker :=
    MonoidHom.IsCentralExtension.kerCommGroup ⟨hp₀_surj, hp₀_cen⟩
  let eRelToKer : (R ⧸ N.subgroupOf R) ≃* ↥p₀.ker := by
    let φ : R →* ↥p₀.ker :=
      ((QuotientGroup.mk' N).comp R.subtype).codRestrict p₀.ker fun r ↦ r.2
    have hker : φ.ker = N.subgroupOf R := by
      ext r
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff r.1
    have hsurj : Function.Surjective φ := fun ⟨x, hx⟩ ↦ by
      obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N x
      exact ⟨⟨f, hx⟩, rfl⟩
    exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  let ψ : Additive (R ⧸ N.subgroupOf R) →ₗ[ℤ] FreeAbelianGroup G :=
    (groupHomology.relatorQuotToAbelianization F R).toIntLinearMap
  have _ : Module.Free ℤ (LinearMap.range ψ) := Submodule.free_of_isPrincipalIdealRing _
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property ψ.rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict ψ)
  let KSub : Subgroup ↥p₀.ker := (LinearMap.range σ).toAddSubgroup.toSubgroup.map
    eRelToKer.toMonoidHom
  let K : Subgroup E₀ := KSub.map p₀.ker.subtype
  have hK_ker : K ≤ p₀.ker := by rintro _ ⟨k, -, rfl⟩; exact k.2
  have hK_cen : K ≤ Subgroup.center E₀ := hK_ker.trans hp₀_cen
  let _ : K.Normal := Subgroup.normal_of_le_center hK_cen
  let D := E₀ ⧸ K
  let qK : E₀ →* D := QuotientGroup.mk' K
  let q : D →* G := QuotientGroup.lift K p₀ hK_ker
  have hsplit (a : Additive (R ⧸ N.subgroupOf R)) :
      a - σ (ψ.rangeRestrict a) ∈ LinearMap.ker ψ := by
    rw [LinearMap.mem_ker, map_sub]
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hσ (ψ.rangeRestrict a))
    exact sub_eq_zero.mpr h1.symm
  have hdecomp (x : ↥p₀.ker) :
      ∃ m ∈ p₀.ker ⊓ commutator E₀, ∃ k ∈ K, (x : E₀) = m * k := by
    let a : Additive (R ⧸ N.subgroupOf R) := Additive.ofMul (eRelToKer.symm x)
    let m0 := a - σ (ψ.rangeRestrict a)
    let k0 := σ (ψ.rangeRestrict a)
    have hm_ker : m0 ∈ (groupHomology.relatorQuotToAbelianization F R).ker := hsplit a
    let hhopf := groupHomology.hopfSubgroupAddEquivKer F R
    obtain ⟨c, hc⟩ : ∃ c : ↥(R ⊓ commutator F) ⧸ N.subgroupOf (R ⊓ commutator F),
        hhopf (Additive.ofMul c) = ⟨m0, hm_ker⟩ :=
      ⟨(hhopf.symm ⟨m0, hm_ker⟩).toMul, by simp⟩
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective c
    have hcm0 : Additive.ofMul (QuotientGroup.mk (⟨r.1, r.2.1⟩ : R)) = m0 :=
      (groupHomology.coe_hopfSubgroupAddEquivKer_mk F R r).symm.trans (congrArg Subtype.val hc)
    have hmq : (eRelToKer (QuotientGroup.mk ⟨r.1, r.2.1⟩) : E₀) = qN r.1 := rfl
    have hmq_mem : qN r.1 ∈ p₀.ker ⊓ commutator E₀ := by
      refine ⟨r.2.1, ?_⟩
      rw [← _root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
      exact ⟨r.1, r.2.2, rfl⟩
    let k_elem : ↥p₀.ker := eRelToKer (Additive.toMul k0)
    have hk_mem : (k_elem : E₀) ∈ K :=
      ⟨k_elem, ⟨Additive.toMul k0, ⟨ψ.rangeRestrict a, rfl⟩, rfl⟩, rfl⟩
    refine ⟨qN r.1, hmq_mem, (k_elem : E₀), hk_mem, ?_⟩
    rw [← hmq, ← Subgroup.coe_mul, ← map_mul]
    have hadd : Additive.ofMul (QuotientGroup.mk ⟨r.1, r.2.1⟩) + k0 = a := by
      rw [hcm0]; exact sub_add_cancel a k0
    have hmul : QuotientGroup.mk (⟨r.1, r.2.1⟩ : R) * Additive.toMul k0 = eRelToKer.symm x :=
      Additive.ofMul.injective (by simpa [a, ofMul_mul] using hadd)
    rw [hmul, eRelToKer.apply_symm_apply]
  have hq_surj : Function.Surjective q := fun g ↦ by
    obtain ⟨x, rfl⟩ := hp₀_surj g; exact ⟨qK x, rfl⟩
  have hq_cen : q.ker ≤ Subgroup.center D := fun d hd ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K d
    refine Subgroup.mem_center_iff.mpr fun y ↦ ?_
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective K y
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hp₀_cen hd) z]
  have hq_stem : q.IsStemExtension := by
    refine ⟨⟨hq_surj, hq_cen⟩, fun d hd ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K d
    obtain ⟨m, hm, k, hk, hxk⟩ := hdecomp ⟨x, hd⟩
    change x = m * k at hxk
    have hk1 : qK k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
    have hd_eq : qK x = qK m := by rw [hxk, map_mul, hk1, mul_one]
    rw [hd_eq, ← _root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective K)]
    exact ⟨m, hm.2, rfl⟩
  let τ : ↥(p₀.ker ⊓ commutator E₀) →* ↥q.ker :=
    (qK.comp (p₀.ker ⊓ commutator E₀).subtype).codRestrict q.ker fun m ↦ m.2.1
  have hτ_inj : Function.Injective τ :=
    (injective_iff_map_eq_one τ).mpr fun ⟨m, hm_ker, hm_comm⟩ hm1 ↦ by
      have hqm : qK m = 1 := Subtype.ext_iff.mp hm1
      have hmK : m ∈ K := (QuotientGroup.eq_one_iff m).mp hqm
      obtain ⟨kSub, ⟨u, ⟨z, hz⟩, hu_eq⟩, hk_eq⟩ := hmK
      have hm_eq : (⟨m, hm_ker⟩ : ↥p₀.ker) = eRelToKer u :=
        Subtype.ext (hk_eq.symm.trans (congrArg Subtype.val hu_eq.symm))
      rw [← _root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective N)] at hm_comm
      obtain ⟨c, hc_comm, hcm⟩ := hm_comm
      have hcR : c ∈ R := by
        change π c = 1
        have hpc : π c = p₀ (qN c) := rfl
        rw [hpc, hcm]; exact hm_ker
      have hm_c : (⟨m, hm_ker⟩ : ↥p₀.ker) = eRelToKer (QuotientGroup.mk ⟨c, hcR⟩) :=
        Subtype.ext hcm.symm
      have hu_c : u = QuotientGroup.mk ⟨c, hcR⟩ := eRelToKer.injective (hm_eq.symm.trans hm_c)
      have hz_c : σ z = Additive.ofMul (QuotientGroup.mk ⟨c, hcR⟩) := hz.trans (congrArg _ hu_c)
      have hψc : ψ (Additive.ofMul (QuotientGroup.mk ⟨c, hcR⟩)) = 0 := by
        change groupHomology.relatorQuotToAbelianization F R
          (Additive.ofMul (QuotientGroup.mk ⟨c, hcR⟩)) = 0
        rw [groupHomology.relatorQuotToAbelianization_mk]
        exact congrArg Additive.ofMul
          (MonoidHom.mem_ker.mp ((Group.Abelianization.ker_of F).symm ▸ hc_comm))
      have hz0 : z = 0 := by
        have h1 := congrArg ψ.rangeRestrict hz_c
        rw [← LinearMap.comp_apply, hσ, LinearMap.id_apply] at h1
        apply Subtype.ext
        simpa [h1] using hψc
      have hu1 : u = 1 := by
        apply Additive.ofMul.injective
        have hz' : Additive.ofMul u = σ z := hz.symm
        rw [hz', hz0, map_zero, ofMul_one]
      have hm1_val : m = 1 := by
        have hm1_ker : (⟨m, hm_ker⟩ : ↥p₀.ker) = 1 := by rw [hm_eq, hu1, map_one]
        exact congrArg (fun p : ↥p₀.ker ↦ (p : E₀)) hm1_ker
      exact Subtype.ext hm1_val
  let eHopf : Multiplicative (Group.SchurMultiplier G) ≃*
      ↥(R ⊓ commutator F) ⧸ N.subgroupOf (R ⊓ commutator F) :=
    (Group.SchurMultiplier.hopfFreeAddEquiv π FreeGroup.prod_surjective).toMultiplicative.trans
      (MulEquiv.refl _)
  let eKerInf : (↥(R ⊓ commutator F) ⧸ N.subgroupOf (R ⊓ commutator F)) ≃*
      ↥(p₀.ker ⊓ commutator E₀) := by
    let φ : ↥(R ⊓ commutator F) →* ↥(p₀.ker ⊓ commutator E₀) :=
      (qN.comp (R ⊓ commutator F).subtype).codRestrict _ fun x ↦
        ⟨x.2.1, (_root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective N)) ▸
          ⟨x.1, x.2.2, rfl⟩⟩
    have hker : φ.ker = N.subgroupOf (R ⊓ commutator F) := by
      ext x; rw [MonoidHom.mem_ker, Subtype.ext_iff]; exact QuotientGroup.eq_one_iff x.1
    have hsurj : Function.Surjective φ := fun ⟨y, hy_ker, hy_comm⟩ ↦ by
      rw [← _root_.map_commutator_of_surjective (QuotientGroup.mk'_surjective N)] at hy_comm
      obtain ⟨c, hc_comm, rfl⟩ := hy_comm
      exact ⟨⟨c, hy_ker, hc_comm⟩, rfl⟩
    exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  have hτ_surj : Function.Surjective τ := fun ⟨d, hd⟩ ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K d
    obtain ⟨m, hm, k, hk, hxk⟩ := hdecomp ⟨x, hd⟩
    change x = m * k at hxk
    have hk1 : qK k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
    refine ⟨⟨m, hm⟩, Subtype.ext ?_⟩
    change qK m = qK x
    rw [hxk, map_mul, hk1, mul_one]
  exact ⟨D, inferInstance, q, hq_stem,
    ⟨eHopf.trans (eKerInf.trans (MulEquiv.ofBijective τ ⟨hτ_inj, hτ_surj⟩))⟩⟩

/-- Every group $G : \mathrm{Type}\ u$ admits a Schur cover $q \colon D \to^* G$ in universe $u$. -/
theorem exists_schurCover (G : Type u) [Group G] :
    ∃ (D : Type u) (_ : Group D) (q : D →* G),
      IsSchurCover q ∧ Nonempty (Multiplicative (Group.SchurMultiplier G) ≃* ↥q.ker) := by
  obtain ⟨D, _, q, hq, ⟨e⟩⟩ := exists_schurCover_mulEquiv G
  have hcard : Nat.card ↥q.ker = Nat.card (Group.SchurMultiplier G) := by
    rw [← Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd]
  exact ⟨D, inferInstance, q, ⟨hq, hcard⟩, ⟨e⟩⟩

/-- Every finite group $G$ admits a finite Schur cover $q \colon D \to^* G$. -/
theorem exists_finite_schurCover (G : Type u) [Group G] [Finite G] :
    ∃ (D : Type u) (_ : Group D) (_ : Finite D) (q : D →* G),
      IsSchurCover q ∧ Nonempty (Multiplicative (Group.SchurMultiplier G) ≃* ↥q.ker) := by
  obtain ⟨D, _, q, hq, ⟨e⟩⟩ := exists_schurCover G
  exact ⟨D, inferInstance, hq.1.finite', q, hq, ⟨e⟩⟩

/-- For a finite group $G$, a stem central extension $p \colon D \to^* G$ in universe $u$ has
maximal kernel order among stem central extensions iff it is a Schur cover. -/
theorem isMaximalStemExtension_iff_isSchurCover {D G : Type u} [Group D] [Group G] [Finite G]
    {p : D →* G} : IsMaximalStemExtension p ↔ IsSchurCover p := by
  refine ⟨fun ⟨hp, hmax⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hcard⟩ ↦ ⟨hp, fun E _ q hq ↦ ?_⟩⟩
  · obtain ⟨E, _, q, hq_stem, ⟨e⟩⟩ := exists_schurCover_mulEquiv G
    have hq_le := hmax E q hq_stem
    rw [← Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd] at hq_le
    exact le_antisymm (card_ker_le_card_schurMultiplier hp) hq_le
  · rw [hcard]
    exact card_ker_le_card_schurMultiplier hq

/-- Any two maximal stem extensions (or Schur covers) of a finite group $G$ have isomorphic kernels,
both isomorphic to $\mathrm{Multiplicative}(M(G))$. -/
noncomputable def ker_mulEquiv_of_isMaximalStemExtension {D₁ D₂ G : Type u}
    [Group D₁] [Group D₂] [Group G] [Finite G] {p₁ : D₁ →* G} {p₂ : D₂ →* G}
    (hp₁ : IsMaximalStemExtension p₁) (hp₂ : IsMaximalStemExtension p₂) :
    ↥p₁.ker ≃* ↥p₂.ker :=
  have h₁ := isMaximalStemExtension_iff_isSchurCover.mp hp₁
  have h₂ := isMaximalStemExtension_iff_isSchurCover.mp hp₂
  (schurCover_ker_mulEquiv h₁.1 h₁.2.symm.le).symm.trans
    (schurCover_ker_mulEquiv h₂.1 h₂.2.symm.le)

end SchurCover

/-! ## 3. The Klein Four-Group and Its Schur Covers $D_8$ and $Q_8$ -/

section KleinFourCovers

/-- The Schur multiplier of $C_2 \times C_2$ is isomorphic to $\mathbb{Z}/2\mathbb{Z}$. -/
noncomputable def schurMultiplier_kleinFour_addEquiv :
    Group.SchurMultiplier (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ≃+ ZMod 2 :=
  let dropFst :
      (Group.SchurMultiplier (Multiplicative (ZMod 2)) ×
        Group.SchurMultiplier (Multiplicative (ZMod 2))) ≃+ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ rfl }
  let dropUnit :
      (Unit × TensorProduct ℤ (Additive (Multiplicative (ZMod 2)))
        (Additive (Multiplicative (ZMod 2)))) ≃+
        TensorProduct ℤ (ZMod 2) (ZMod 2) :=
    { toFun := fun p ↦ (TensorProduct.congr
        (AddEquiv.additiveMultiplicative (ZMod 2)).toIntLinearEquiv
        (AddEquiv.additiveMultiplicative (ZMod 2)).toIntLinearEquiv) p.2
      invFun := fun t ↦ ((), (TensorProduct.congr
        (AddEquiv.additiveMultiplicative (ZMod 2)).toIntLinearEquiv.symm
        (AddEquiv.additiveMultiplicative (ZMod 2)).toIntLinearEquiv.symm) t)
      left_inv := fun ⟨(), t⟩ ↦ Prod.ext rfl (by
        change TensorProduct.congr _ _ (TensorProduct.congr _ _ t) = t
        rw [← LinearEquiv.trans_apply, ← TensorProduct.congr_trans]
        simp)
      right_inv := fun t ↦ by
        change TensorProduct.congr _ _ (TensorProduct.congr _ _ t) = t
        rw [← LinearEquiv.trans_apply, ← TensorProduct.congr_trans]
        simp
      map_add' := fun _ _ ↦ map_add _ _ _ }
  (Group.SchurMultiplier.prodAddEquiv _ _).trans <|
    ((dropFst.prodCongr (AddEquiv.refl _)).trans dropUnit).trans
      (ZMod.tensorProductAddEquivGcd 2 2)

/-- The Schur multiplier of $C_2 \times C_2$ has cardinality $2$. -/
theorem natCard_schurMultiplier_kleinFour :
    Nat.card (Group.SchurMultiplier (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) = 2 := by
  rw [Nat.card_congr schurMultiplier_kleinFour_addEquiv.toEquiv, Nat.card_zmod]

private lemma r_two_mem_center_dihedralFour :
    (DihedralGroup.r 2 : DihedralGroup 4) ∈ Subgroup.center (DihedralGroup 4) := by
  refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
  rcases g with i | i
  · rw [DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
  · rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq]
    have h2 : (-2 : ZMod 4) = 2 := by decide
    rw [sub_eq_add_neg, h2, add_comm]

/-- $D_8$ (`DihedralGroup 4`) is a Schur cover of the Klein four-group $C_2 \times C_2$. -/
theorem isSchurCover_dihedralFour :
    IsSchurCover (DihedralGroup.evenParityHom (n := 4) (by decide)) := by
  have heven : Even (4 : ℕ) := by decide
  refine ⟨⟨⟨DihedralGroup.evenParityHom_surjective heven, ?_⟩, ?_⟩, ?_⟩
  · rw [DihedralGroup.ker_evenParityHom heven, DihedralGroup.commutator_eq_zpowers_r_two,
      Subgroup.zpowers_le]
    exact r_two_mem_center_dihedralFour
  · rw [DihedralGroup.ker_evenParityHom heven]
  · rw [DihedralGroup.ker_evenParityHom heven, show (4 : ℕ) = 2 * 2 from rfl,
      DihedralGroup.natCard_commutator_mul_two 2, natCard_schurMultiplier_kleinFour]

/-- $Q_8$ (`QuaternionGroup 2`) is a Schur cover of the Klein four-group $C_2 \times C_2$. -/
theorem isSchurCover_quaternionTwo :
    IsSchurCover (QuaternionGroup.evenAbelianizationHom (n := 2) (by decide)) := by
  have heven : Even (2 : ℕ) := by decide
  have hcen : Subgroup.center (QuaternionGroup 2) = Subgroup.zpowers (QuaternionGroup.a 2) := by
    have h := QuaternionGroup.center_eq_zpowers_a (n := 2) le_rfl
    rwa [Nat.cast_ofNat] at h
  refine ⟨⟨⟨QuaternionGroup.evenAbelianizationHom_surjective heven, ?_⟩, ?_⟩, ?_⟩
  · rw [QuaternionGroup.ker_evenAbelianizationHom heven,
      QuaternionGroup.commutator_eq_zpowers_a_two 2, ← hcen]
  · rw [QuaternionGroup.ker_evenAbelianizationHom heven]
  · rw [QuaternionGroup.ker_evenAbelianizationHom heven,
      QuaternionGroup.commutator_eq_zpowers_a_two 2, ← hcen,
      QuaternionGroup.natCard_center le_rfl, natCard_schurMultiplier_kleinFour]

/-- The two Schur covers $D_8$ and $Q_8$ of $C_2 \times C_2$ are non-isomorphic. -/
theorem not_nonempty_mulEquiv_dihedralFour_quaternionTwo :
    ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) := fun ⟨e⟩ ↦
  QuaternionGroup.not_nonempty_mulEquiv_dihedralGroup (n := 2) (by decide) ⟨e.symm⟩

end KleinFourCovers

/-! ## 4. Lemma 1: Cokernel of $M(G) \to M(G / Z)$ -/

section LemmaKey

/-- **Lemma 1 (additive isomorphism form)**: for any central subgroup $Z \le Z(G)$,
$$\mathrm{coker}\bigl(M(G) \to M(G / Z)\bigr) \simeq+ \mathrm{Additive}\,(Z \cap [G, G]).$$ -/
noncomputable def cokerSchurMultiplierQuotientAddEquiv {G : Type u} [Group G]
    (Z : Subgroup G) [Z.Normal] (hZ : Z ≤ Subgroup.center G) :
    (Group.SchurMultiplier (G ⧸ Z) ⧸
      LinearMap.range (Group.SchurMultiplier.map (QuotientGroup.mk' Z))) ≃+
      Additive ↥(Z ⊓ commutator G) :=
  let _ : CommGroup ↥(Z ⊓ commutator G) :=
    Subgroup.commGroupOfLeCenter (inf_le_left.trans hZ)
  ((Submodule.quotEquivOfEq _ _ (Group.range_map_mk_eq_ker_ganeaTransgression hZ)).trans
    (LinearMap.quotKerEquivOfSurjective (Group.ganeaTransgression hZ)
      (Group.ganeaTransgression_surjective hZ))).toAddEquiv

/-- **Lemma 1 (exact cardinality identity)**: for any central subgroup $Z \le Z(G)$,
$|M(G/Z)| = |Z \cap [G, G]| \cdot |\mathrm{im}(M(G) \to M(G/Z))|$ and
$|\mathrm{coker}(M(G) \to M(G/Z))| = |Z \cap [G, G]|$. -/
theorem lemma_key {G : Type u} [Group G] (Z : Subgroup G) [Z.Normal]
    (hZ : Z ≤ Subgroup.center G) :
    Nat.card (Group.SchurMultiplier (G ⧸ Z) ⧸
        LinearMap.range (Group.SchurMultiplier.map (QuotientGroup.mk' Z))) =
        Nat.card ↥(Z ⊓ commutator G) ∧
      Nat.card (Group.SchurMultiplier (G ⧸ Z)) =
        Nat.card ↥(Z ⊓ commutator G) *
          Nat.card ↥(LinearMap.range (Group.SchurMultiplier.map (QuotientGroup.mk' Z))) := by
  let _ : CommGroup ↥(Z ⊓ commutator G) :=
    Subgroup.commGroupOfLeCenter (inf_le_left.trans hZ)
  let R : Submodule ℤ (Group.SchurMultiplier (G ⧸ Z)) :=
    LinearMap.range (Group.SchurMultiplier.map (QuotientGroup.mk' Z))
  have h1 : Nat.card (Group.SchurMultiplier (G ⧸ Z) ⧸ R) = Nat.card ↥(Z ⊓ commutator G) := by
    rw [Nat.card_congr (cokerSchurMultiplierQuotientAddEquiv Z hZ).toEquiv,
      Nat.card_congr Additive.toMul]
  have h2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup R.toAddSubgroup
  rw [show (R.toAddSubgroup : AddSubgroup (Group.SchurMultiplier (G ⧸ Z))) = R.toAddSubgroup from
    rfl] at h2
  have hq : Nat.card (Group.SchurMultiplier (G ⧸ Z) ⧸ R.toAddSubgroup) =
      Nat.card (Group.SchurMultiplier (G ⧸ Z) ⧸ R) := rfl
  have hr : Nat.card ↥R.toAddSubgroup = Nat.card ↥R := rfl
  rw [hq, hr, h1] at h2
  exact ⟨h1, h2⟩

end LemmaKey

end Papers.arxiv_2610_38640

