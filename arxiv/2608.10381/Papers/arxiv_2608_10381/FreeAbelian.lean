module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Lin, Xiaodong Wang, "Reconstruction
   of Torsion-Free Abelian Groups from Rational Group Fields", arXiv:2608.10381v1,
   https://arxiv.org/abs/2608.10381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Abel

/-!
# Transfinite Continuous-Chain Freeness and Subgroups of Free Abelian Groups

This module formalizes the transfinite continuous-chain freeness principle and Lemma 4.2
(`lem:subgroup-free`) of Jinyu Lin and Xiaodong Wang, *Reconstruction of Torsion-Free Abelian
Groups from Rational Group Fields* (`arXiv:2608.10381`), using only standard Lean axioms:

* `moduleFree_of_continuous_chain`, `moduleFree_additive_of_continuous_chain`, and
  `moduleFree_additive_of_nat_chain`: transfinite and `ℕ`-indexed continuous-chain freeness.
* `moduleFree_of_addSubgroup`, `moduleFree_additive_of_subgroup`, and
  `moduleFree_additive_of_injective`: Lemma 4.2 (every subgroup of a free abelian group is free
  abelian).
-/

public section

namespace Papers.arxiv_2608_10381

universe u v

open Function

/-! ### Part 1: Transfinite Continuous-Chain Freeness -/

section ContinuousChain

/-- **Transfinite continuous-chain freeness principle**: if an additive abelian group `A` admits
an increasing continuous filtration `(D α)_{α ≤ κ}` with `D 0 = ⊥`, `D κ = ⊤`, and every
successor quotient `D (succ α) ⧸ D α` free over `ℤ`, then `A` is free over `ℤ`. -/
theorem moduleFree_of_continuous_chain {A : Type u} [AddCommGroup A]
    (κ : Ordinal.{v}) (D : Ordinal.{v} → AddSubgroup A)
    (h0 : D 0 = ⊥) (hκ : D κ = ⊤) (hmono : Monotone D)
    (hlim : ∀ o, Order.IsSuccLimit o → o ≤ κ → D o = ⨆ α < o, D α)
    (hfree : ∀ α < κ,
      Module.Free ℤ (D (Order.succ α) ⧸ (D α).addSubgroupOf (D (Order.succ α)))) :
    Module.Free ℤ A := by
  classical
  let Q (α : Set.Iio κ) := D (Order.succ α.1) ⧸ (D α.1).addSubgroupOf (D (Order.succ α.1))
  have hQfree : ∀ α : Set.Iio κ, Module.Free ℤ (Q α) := fun α ↦ hfree α.1 α.2
  let I (α : Set.Iio κ) := @Module.Free.ChooseBasisIndex ℤ (Q α) _ _ _ (hQfree α)
  let b (α : Set.Iio κ) : Module.Basis (I α) ℤ (Q α) :=
    @Module.Free.chooseBasis ℤ (Q α) _ _ _ (hQfree α)
  let y (α : Set.Iio κ) (i : I α) : D (Order.succ α.1) :=
    Classical.choose (QuotientAddGroup.mk'_surjective _ (b α i))
  have hy : ∀ (α : Set.Iio κ) (i : I α),
      QuotientAddGroup.mk' ((D α.1).addSubgroupOf (D (Order.succ α.1))) (y α i) = b α i :=
    fun α i ↦ Classical.choose_spec (QuotientAddGroup.mk'_surjective _ (b α i))
  let x : (Σ α : Set.Iio κ, I α) → A := fun j ↦ (y j.1 j.2 : A)
  have hli : LinearIndependent ℤ x := by
    rw [linearIndependent_iff']; intro s g hsum; by_contra hne; push Not at hne
    let t := s.filter (fun j ↦ g j ≠ 0)
    have ht_ne : t.Nonempty := by
      rcases hne with ⟨j, hjs, hgj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨hjs, hgj⟩⟩
    have hsum_t : ∑ j ∈ t, g j • x j = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hjs hjt ↦ ?_
      have hgj : g j = 0 := by by_contra h; exact hjt (Finset.mem_filter.mpr ⟨hjs, h⟩)
      simp [hgj]
    let α₀ : Set.Iio κ := (t.image Sigma.fst).max' (ht_ne.image Sigma.fst)
    have hle : ∀ j ∈ t, j.1 ≤ α₀ := fun j hj ↦
      Finset.le_max' (t.image Sigma.fst) j.1 (Finset.mem_image_of_mem _ hj)
    let lift : ∀ j ∈ t, D (Order.succ α₀.1) := fun j hj ↦
      ⟨x j, hmono (Order.succ_le_succ (hle j hj)) (y j.1 j.2).2⟩
    let u : D (Order.succ α₀.1) := ∑ j ∈ t.attach, g j.1 • lift j.1 j.2
    have hu_zero : u = 0 := Subtype.ext <| by
      change (D (Order.succ α₀.1)).subtype (∑ j ∈ t.attach, g j.1 • lift j.1 j.2) = 0
      rw [map_sum]
      have hsub : ∑ j ∈ t.attach, (D (Order.succ α₀.1)).subtype (g j.1 • lift j.1 j.2) =
          ∑ j ∈ t.attach, g j.1 • x j.1 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [lift]
      rw [hsub, Finset.sum_attach t (fun j ↦ g j • x j)]
      exact hsum_t
    let q : D (Order.succ α₀.1) →+ Q α₀ :=
      QuotientAddGroup.mk' ((D α₀.1).addSubgroupOf (D (Order.succ α₀.1)))
    have hqu : ∑ j ∈ t.attach, q (g j.1 • lift j.1 j.2) = 0 := by
      rw [← map_sum]; exact (congrArg q hu_zero).trans (map_zero q)
    let t_eq := t.attach.filter (fun j ↦ j.1.1 = α₀)
    have hqu_eq : ∑ j ∈ t_eq, q (g j.1 • lift j.1 j.2) = 0 := by
      rw [← hqu]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
      have hjne : j.1.1 ≠ α₀ := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)
      have hjlt : j.1.1.1 < α₀.1 := lt_of_le_of_ne (hle j.1 j.2) (fun h ↦ hjne (Subtype.ext h))
      have hsub : lift j.1 j.2 ∈ (D α₀.1).addSubgroupOf (D (Order.succ α₀.1)) :=
        hmono (Order.succ_le_of_lt hjlt) (y j.1.1 j.1.2).2
      have hq0 : q (lift j.1 j.2) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hsub
      rw [map_zsmul, hq0, smul_zero]
    let sI : Finset (I α₀) := t_eq.attach.image
      (fun j ↦ Eq.mp (congrArg I (Finset.mem_filter.mp
        (show j.1 ∈ t.attach.filter _ from j.2)).2) j.1.1.2)
    have hsI_sum : ∑ i ∈ sI, g ⟨α₀, i⟩ • b α₀ i = 0 := by
      rw [← hqu_eq]; symm
      refine Finset.sum_bij
        (fun j hj ↦ Eq.mp (congrArg I (Finset.mem_filter.mp hj).2) j.1.2) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, rfl⟩
      · rintro ⟨⟨a₁, i₁⟩, _⟩ hj₁ ⟨⟨a₂, i₂⟩, _⟩ hj₂ hEq
        have h1 : a₁ = α₀ := (Finset.mem_filter.mp hj₁).2
        have h2 : a₂ = α₀ := (Finset.mem_filter.mp hj₂).2
        subst h1; subst h2; apply Subtype.ext; simpa using hEq
      · intro i hi; obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨j, hj, rfl⟩
      · rintro ⟨⟨a, i⟩, h'⟩ hj
        have ha : a = α₀ := (Finset.mem_filter.mp hj).2; subst ha
        change q (g ⟨α₀, i⟩ • lift ⟨α₀, i⟩ h') = g ⟨α₀, i⟩ • b α₀ i
        rw [map_zsmul, hy α₀ i]
    obtain ⟨⟨a₀, i₀⟩, hj₀t, hj₀α⟩ := Finset.mem_image.mp (Finset.max'_mem _ (ht_ne.image Sigma.fst))
    dsimp only at hj₀α; subst hj₀α
    have hj₀eq : (⟨⟨α₀, i₀⟩, hj₀t⟩ : {j // j ∈ t}) ∈ t_eq :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩
    have hi₀ : i₀ ∈ sI := Finset.mem_image.mpr ⟨⟨_, hj₀eq⟩, Finset.mem_attach _ _, rfl⟩
    exact (Finset.mem_filter.mp hj₀t).2
      ((linearIndependent_iff'.mp (b α₀).linearIndependent) sI (fun i ↦ g ⟨α₀, i⟩) hsI_sum i₀ hi₀)
  have hspan : Submodule.span ℤ (Set.range x) = ⊤ := by
    let S : AddSubgroup A := (Submodule.span ℤ (Set.range x)).toAddSubgroup
    have hD_le : ∀ α : Ordinal.{v}, α ≤ κ → D α ≤ S := by
      intro α
      induction α using Ordinal.limitRecOn with
      | zero => intro _; rw [h0]; exact bot_le
      | add_one α ih =>
        rw [← Order.succ_eq_add_one]
        intro hsucc a ha
        have hαlt : α < κ := lt_of_lt_of_le (Order.lt_succ α) hsucc
        let α' : Set.Iio κ := ⟨α, hαlt⟩
        let q : D (Order.succ α) →+ Q α' :=
          QuotientAddGroup.mk' ((D α).addSubgroupOf (D (Order.succ α)))
        let c := (b α').repr (q ⟨a, ha⟩)
        let w : D (Order.succ α) := ∑ i ∈ c.support, c i • y α' i
        have hqw : q w = q ⟨a, ha⟩ := by
          rw [map_sum, Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, hy α' i]]
          have h2 := (b α').linearCombination_repr (q ⟨a, ha⟩)
          rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h2
        have hsub : (⟨a, ha⟩ : D (Order.succ α)) - w ∈ (D α).addSubgroupOf (D (Order.succ α)) :=
          (QuotientAddGroup.eq_zero_iff _).mp (by change q _ = 0; rw [map_sub, hqw, sub_self])
        have hw_S : (w : A) ∈ S := by
          change (D (Order.succ α)).subtype (∑ i ∈ c.support, c i • y α' i) ∈ S
          rw [map_sum]
          exact AddSubgroup.sum_mem S fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α', i⟩, rfl⟩)
        have haeq : a = (a - (w : A)) + (w : A) := by abel
        rw [haeq]
        exact S.add_mem (ih (le_of_lt hαlt) hsub) hw_S
      | limit o ho ih =>
        intro hoκ
        rw [hlim o ho hoκ]
        exact iSup₂_le fun α hαo ↦ ih α hαo (le_trans (le_of_lt hαo) hoκ)
    rw [eq_top_iff]; intro a _; exact hD_le κ le_rfl (by rw [hκ]; trivial)
  exact Module.Free.of_basis (Module.Basis.mk hli (le_of_eq hspan.symm))

/-- Canonical additive equivalence `(Additive G ⧸ N.toAddSubgroup) ≃+ Additive (G ⧸ N)` for a
subgroup `N` of a commutative group `G`. -/
def additiveQuotientEquiv {G : Type u} [CommGroup G] (N : Subgroup G) :
    (Additive G ⧸ N.toAddSubgroup) ≃+ Additive (G ⧸ N) :=
  let g1 : Additive G ⧸ N.toAddSubgroup →+ Additive (G ⧸ N) :=
    QuotientAddGroup.lift N.toAddSubgroup (MonoidHom.toAdditive (QuotientGroup.mk' N)) fun x hx ↦ by
      change Additive.ofMul (QuotientGroup.mk' N (Additive.toMul x)) = 0
      have h1 : QuotientGroup.mk' N (Additive.toMul x) = 1 := (QuotientGroup.eq_one_iff _).mpr hx
      rw [h1]; rfl
  let g2 : Additive (G ⧸ N) →+ Additive G ⧸ N.toAddSubgroup :=
    MonoidHom.toAdditive (QuotientGroup.lift N
      { toFun := fun x ↦
          Multiplicative.ofAdd (QuotientAddGroup.mk' N.toAddSubgroup (Additive.ofMul x))
        map_one' := by
          change Multiplicative.ofAdd (QuotientAddGroup.mk' _ 0) = 1; rw [map_zero]; rfl
        map_mul' := fun a b ↦ by
          change Multiplicative.ofAdd
            (QuotientAddGroup.mk' _ (Additive.ofMul a + Additive.ofMul b)) = _
          rw [map_add]; rfl }
      fun x hx ↦ by
        change Multiplicative.ofAdd (QuotientAddGroup.mk' N.toAddSubgroup (Additive.ofMul x)) = 1
        have h0 : QuotientAddGroup.mk' N.toAddSubgroup (Additive.ofMul x) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hx
        rw [h0]; rfl)
  { toFun := g1, invFun := g2, map_add' := g1.map_add
    left_inv := fun x ↦ by induction x using QuotientAddGroup.induction_on with | H _ => rfl
    right_inv := fun x ↦ by
      induction x using Additive.rec with | ofMul q =>
      induction q using QuotientGroup.induction_on with | H _ => rfl }

/-- Multiplicative version of `moduleFree_of_continuous_chain` for a commutative group `M`. -/
theorem moduleFree_additive_of_continuous_chain {M : Type u} [CommGroup M]
    (κ : Ordinal.{v}) (D : Ordinal.{v} → Subgroup M)
    (h0 : D 0 = ⊥) (hκ : D κ = ⊤) (hmono : Monotone D)
    (hlim : ∀ o, Order.IsSuccLimit o → o ≤ κ → D o = ⨆ α < o, D α)
    (hfree : ∀ α < κ,
      Module.Free ℤ (Additive (D (Order.succ α) ⧸ (D α).subgroupOf (D (Order.succ α))))) :
    Module.Free ℤ (Additive M) := by
  let D' : Ordinal.{v} → AddSubgroup (Additive M) := fun α ↦ (D α).toAddSubgroup
  have h0' : D' 0 = ⊥ := by ext x; change Additive.toMul x ∈ D 0 ↔ x = 0; rw [h0]; rfl
  have hκ' : D' κ = ⊤ := by ext x; change Additive.toMul x ∈ D κ ↔ True; rw [hκ]; simp
  have hlim' : ∀ o, Order.IsSuccLimit o → o ≤ κ → D' o = ⨆ α < o, D' α := by
    intro o ho hoκ
    refine le_antisymm ?_ (iSup₂_le fun α hα _ hx ↦ hmono (le_of_lt hα) hx)
    intro x hx
    have hx' : Additive.toMul x ∈ ⨆ α < o, D α := by rw [← hlim o ho hoκ]; exact hx
    have hle : (⨆ α < o, D α) ≤ (⨆ α < o, D' α).toSubgroup :=
      iSup₂_le fun α hα ↦ (show D' α ≤ ⨆ β < o, D' β from le_iSup₂_of_le α hα le_rfl)
    exact hle hx'
  refine moduleFree_of_continuous_chain κ D' h0' hκ' (fun _ _ h _ hx ↦ hmono h hx) hlim'
    fun α hα ↦ ?_
  let K := D (Order.succ α); let H := D α
  let eK : Additive K ≃+ K.toAddSubgroup :=
    { toFun := fun x ↦ ⟨Additive.ofMul (Additive.toMul x).1, (Additive.toMul x).2⟩
      invFun := fun y ↦ Additive.ofMul ⟨Additive.toMul y.1, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hmap : (H.subgroupOf K).toAddSubgroup.map eK.toAddMonoidHom =
      H.toAddSubgroup.addSubgroupOf K.toAddSubgroup := by
    ext x; exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨eK.symm x, hx, rfl⟩⟩
  let e := (additiveQuotientEquiv (H.subgroupOf K)).symm.trans (QuotientAddGroup.congr _ _ eK hmap)
  exact Module.Free.of_equiv' (hfree α hα) e.toIntLinearEquiv

/-- `ℕ`-chain specialization of `moduleFree_additive_of_continuous_chain`: if `(D n)_{n : ℕ}` is
an increasing chain of subgroups of a commutative group `M` with `⨆ n, D n = ⊤`, `D 0` free, and
every step quotient `D (n + 1) ⧸ D n` free, then `Additive M` is free over `ℤ`. -/
theorem moduleFree_additive_of_nat_chain {M : Type u} [CommGroup M]
    (D : ℕ → Subgroup M) (hmono : Monotone D) (hsup : ⨆ n, D n = ⊤)
    (h0 : Module.Free ℤ (Additive (D 0)))
    (hstep : ∀ n, Module.Free ℤ (Additive (D (n + 1) ⧸ (D n).subgroupOf (D (n + 1))))) :
    Module.Free ℤ (Additive M) := by
  let E : Ordinal.{0} → Subgroup M := fun o ↦ ⨆ (n : ℕ) (_ : (n : Ordinal.{0}) < o), D n
  have hE0 : E 0 = ⊥ :=
    le_antisymm (iSup₂_le fun _ hn ↦ absurd hn (not_lt.mpr bot_le)) bot_le
  have hEnat : ∀ n : ℕ, E ((n + 1 : ℕ) : Ordinal.{0}) = D n := fun n ↦
    le_antisymm (iSup₂_le fun _ hm ↦ hmono (Nat.lt_succ_iff.mp (by exact_mod_cast hm)))
      (le_iSup₂_of_le n (by exact_mod_cast Nat.lt_succ_self n) le_rfl)
  have hEω : E Ordinal.omega0 = ⊤ := by
    rw [← hsup]
    exact le_antisymm (iSup₂_le fun n _ ↦ le_iSup D n)
      (iSup_le fun n ↦ le_iSup₂_of_le n (Ordinal.natCast_lt_omega0 n) le_rfl)
  have hEmono : Monotone E := fun _ _ hαβ ↦
    iSup₂_le fun n hn ↦ le_iSup₂_of_le n (lt_of_lt_of_le hn hαβ) le_rfl
  have hElim : ∀ o, Order.IsSuccLimit o → o ≤ Ordinal.omega0 → E o = ⨆ α < o, E α := by
    intro o ho hoω
    have ho_eq : o = Ordinal.omega0 := by
      rcases lt_or_eq_of_le hoω with hlt | heq
      · exfalso; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
        cases n with
        | zero => exact ho.ne_bot rfl
        | succ n =>
          have hpre := ho.isSuccPrelimit
          rw [Nat.cast_succ, ← Order.succ_eq_add_one] at hpre
          exact Order.not_isSuccPrelimit_succ (n : Ordinal.{0}) hpre
      · exact heq
    subst ho_eq
    refine le_antisymm ?_ (iSup₂_le fun α hα ↦ hEmono (le_of_lt hα))
    rw [hEω, ← hsup]; refine iSup_le fun n ↦ ?_; rw [← hEnat n]
    exact le_iSup₂_of_le ((n + 1 : ℕ) : Ordinal.{0}) (Ordinal.natCast_lt_omega0 (n + 1)) le_rfl
  have hEfree : ∀ α < Ordinal.omega0,
      Module.Free ℤ (Additive (E (Order.succ α) ⧸ (E α).subgroupOf (E (Order.succ α)))) := by
    intro α hα; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    have hsucc : Order.succ (n : Ordinal.{0}) = ((n + 1 : ℕ) : Ordinal.{0}) := by
      rw [Order.succ_eq_add_one, Nat.cast_succ]
    cases n with
    | zero =>
      have hsucc0 : Order.succ (0 : Ordinal.{0}) = ((1 : ℕ) : Ordinal.{0}) := by
        simp [Order.succ_eq_add_one]
      have hE1 : E (Order.succ (0 : Ordinal.{0})) = D 0 := by rw [hsucc0]; exact hEnat 0
      have hsub : (E 0).subgroupOf (E (Order.succ 0)) = ⊥ := by rw [hE0]; ext x; simp
      let e := (MulEquiv.subgroupCongr hE1.symm).trans
        (QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hsub.symm))
      exact Module.Free.of_equiv' h0 (MulEquiv.toAdditive e).toIntLinearEquiv
    | succ m =>
      have hE1 : E ((m + 1 : ℕ) : Ordinal.{0}) = D m := hEnat m
      have hE2 : E (Order.succ ((m + 1 : ℕ) : Ordinal.{0})) = D (m + 1) := by
        rw [hsucc]; exact hEnat (m + 1)
      let eK := MulEquiv.subgroupCongr hE2.symm
      have hmap : ((D m).subgroupOf (D (m + 1))).map eK.toMonoidHom =
          (E ((m + 1 : ℕ) : Ordinal.{0})).subgroupOf
            (E (Order.succ ((m + 1 : ℕ) : Ordinal.{0}))) := by
        ext x; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, hE1]
        exact ⟨fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy, fun hx ↦ ⟨⟨x.1, hE2 ▸ x.2⟩, hx, rfl⟩⟩
      exact Module.Free.of_equiv' (hstep m)
        (MulEquiv.toAdditive (QuotientGroup.congr _ _ eK hmap)).toIntLinearEquiv
  exact moduleFree_additive_of_continuous_chain Ordinal.omega0 E hE0 hEω hEmono hElim hEfree

end ContinuousChain

/-! ### Part 2: Lemma 4.2 (Subgroups of Free Abelian Groups) -/

section SubgroupFree

private theorem moduleFree_addSubgroup_int (H : AddSubgroup ℤ) : Module.Free ℤ H := by
  obtain ⟨⟨g, hg⟩, hgen⟩ := (AddSubgroup.isAddCyclic H).exists_generator
  by_cases hg0 : g = 0
  · have : Subsingleton H := ⟨fun x y ↦ by
      obtain ⟨kx, hkx⟩ := hgen x; obtain ⟨ky, hky⟩ := hgen y
      rw [← hkx, ← hky]; apply Subtype.ext; simp [hg0]⟩
    exact Module.Free.of_basis (Module.Basis.empty (ι := PEmpty.{1}) H)
  · let e : ℤ ≃ₗ[ℤ] H :=
      { toFun := fun k ↦ k • (⟨g, hg⟩ : H)
        map_add' := fun a b ↦ add_zsmul (⟨g, hg⟩ : H) a b
        map_smul' := fun r a ↦ by simp [mul_zsmul]
        invFun := fun x ↦ Classical.choose (hgen x)
        left_inv := fun k ↦ mul_right_cancel₀ hg0 (by
          simpa [zsmul_eq_mul] using
            congrArg Subtype.val (Classical.choose_spec (hgen (k • (⟨g, hg⟩ : H)))))
        right_inv := fun x ↦ Classical.choose_spec (hgen x) }
    exact Module.Free.of_equiv' inferInstance e

/-- **Lemma 4.2 (`lem:subgroup-free`, Subgroups of free abelian groups)**:
Every additive subgroup of a free `ℤ`-module is free over `ℤ`. -/
theorem moduleFree_of_addSubgroup {A : Type u} [AddCommGroup A] [Module.Free ℤ A]
    (B : AddSubgroup A) : Module.Free ℤ B := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ A
  let b : Module.Basis ι ℤ A := Module.Free.chooseBasis ℤ A
  let r : ι → ι → Prop := @WellOrderingRel ι
  let κ : Ordinal.{u} := Ordinal.type r
  let A_sub : Ordinal.{u} → AddSubgroup A := fun α ↦
    { carrier := {a : A | ∀ i : ι, α ≤ Ordinal.typein r i → b.repr a i = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      neg_mem' := fun hx i hi ↦ by simp [hx i hi] }
  let B_sub : Ordinal.{u} → AddSubgroup B := fun α ↦ (A_sub α).addSubgroupOf B
  have h0 : B_sub 0 = ⊥ := by
    ext ⟨x, hx⟩
    simp only [B_sub, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_bot, Subtype.ext_iff,
      ZeroMemClass.coe_zero]
    exact ⟨fun h ↦ b.repr.injective ((Finsupp.ext fun i ↦ h i bot_le).trans (map_zero _).symm),
      fun h i _ ↦ by simp [h]⟩
  have hκ : B_sub κ = ⊤ := by
    ext ⟨x, hx⟩
    simp only [B_sub, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_top, iff_true]
    exact fun i hi ↦ absurd (Ordinal.typein_lt_type r i) (not_lt.mpr hi)
  have hmono : Monotone B_sub := fun _ _ hαβ _ hx i hi ↦ hx i (le_trans hαβ hi)
  have hlim : ∀ o, Order.IsSuccLimit o → o ≤ κ → B_sub o = ⨆ α < o, B_sub α := by
    intro o ho _
    refine le_antisymm ?_ (iSup₂_le fun α hα ↦ hmono (le_of_lt hα))
    intro x hx
    let S : Finset Ordinal.{u} := (b.repr x.1).support.image (Ordinal.typein r)
    by_cases hS : S.Nonempty
    · let m := S.max' hS
      have hm_lt : m < o := by
        obtain ⟨i, hi, hmi⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
        dsimp only [m]; rw [← hmi]; by_contra hnot
        exact (Finsupp.mem_support_iff.mp hi) (hx i (not_lt.mp hnot))
      have hx_mem : x ∈ B_sub (Order.succ m) := fun i hi ↦ by
        by_contra hne
        exact not_lt.mpr (Finset.le_max' S _ (Finset.mem_image_of_mem _
          (Finsupp.mem_support_iff.mpr hne))) (lt_of_lt_of_le (Order.lt_succ m) hi)
      exact (show B_sub (Order.succ m) ≤ ⨆ α < o, B_sub α from
        le_iSup₂_of_le (Order.succ m) (ho.succ_lt hm_lt) le_rfl) hx_mem
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hS
      have hx0 : x = 0 := Subtype.ext (b.repr.injective (by
        rw [ZeroMemClass.coe_zero, map_zero]; exact Finsupp.support_eq_empty.mp hS))
      subst hx0; exact zero_mem _
  have hfree : ∀ α < κ,
      Module.Free ℤ (B_sub (Order.succ α) ⧸ (B_sub α).addSubgroupOf (B_sub (Order.succ α))) := by
    intro α hα
    let i₀ : ι := Ordinal.enum r ⟨α, hα⟩
    have hi₀ : Ordinal.typein r i₀ = α := Ordinal.typein_enum r hα
    let φ : B_sub (Order.succ α) →+ ℤ :=
      { toFun := fun x ↦ b.repr x.1.1 i₀, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
    have hker : φ.ker = (B_sub α).addSubgroupOf (B_sub (Order.succ α)) := by
      ext x; simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, φ]
      refine ⟨fun h0x i hi ↦ ?_, fun hx ↦ hx i₀ (le_of_eq hi₀.symm)⟩
      rcases eq_or_lt_of_le hi with heq | hlt
      · rw [Ordinal.typein_injective r (heq.symm.trans hi₀.symm)]; exact h0x
      · exact x.2 i (Order.succ_le_of_lt hlt)
    let e := (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivRange φ)
    exact Module.Free.of_equiv' (moduleFree_addSubgroup_int φ.range) e.symm.toIntLinearEquiv
  exact moduleFree_of_continuous_chain κ B_sub h0 hκ hmono hlim hfree

/-- Multiplicative subgroup version of Lemma 4.2: every subgroup of a free commutative group is
free. -/
theorem moduleFree_additive_of_subgroup {M : Type u} [CommGroup M]
    [Module.Free ℤ (Additive M)] (H : Subgroup M) :
    Module.Free ℤ (Additive H) := by
  let e : H.toAddSubgroup ≃+ Additive H :=
    { toFun := fun x ↦ Additive.ofMul ⟨Additive.toMul x.1, x.2⟩
      invFun := fun y ↦ ⟨Additive.ofMul (Additive.toMul y).1, (Additive.toMul y).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  exact Module.Free.of_equiv' (moduleFree_of_addSubgroup H.toAddSubgroup) e.toIntLinearEquiv

/-- Injective-homomorphism version of Lemma 4.2: if `f : M →* N` is an injective homomorphism of
commutative groups and `Additive N` is free over `ℤ`, then `Additive M` is free over `ℤ`. -/
theorem moduleFree_additive_of_injective {M N : Type u} [CommGroup M] [CommGroup N]
    [Module.Free ℤ (Additive N)] {f : M →* N} (hf : Injective f) :
    Module.Free ℤ (Additive M) := by
  let e : f.range ≃* M := (MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).symm
  exact Module.Free.of_equiv' (moduleFree_additive_of_subgroup f.range)
    (MulEquiv.toAdditive e).toIntLinearEquiv

end SubgroupFree

end Papers.arxiv_2608_10381
