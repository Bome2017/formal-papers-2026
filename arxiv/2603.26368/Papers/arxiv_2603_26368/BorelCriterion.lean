module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2603_26368.BorelLeftInjective
import PaperLib.RepresentationTheory.FDRep.Semisimple
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.Induction.LinearCharacter
import TauCeti.RepresentationTheory.Irreducible

/-!
# Borel Subgroup Functor Morphing Criterion (Proposition 5.5)

Complete formalization of Proposition 5.5 (lines 765–771) of Ehud Meir,
*The Image of Functor Morphing* (`arXiv:2603.26368v1`) under standard Lean axioms, together with
the exact `q = 2` singleton caveat and sharp all-`q` repair:
1. `proposition_5_5_rep_criterion`: invariant-vanishing criterion on parabolic subgroups `P_{G_i}`.
2. `proposition_5_5_rep_criterion_nontrivial`: nontrivial-action criterion on normal `P_{G_i}`.
3. `proposition_5_5_functor_exists_sharp`: sharp all-`q` existence criterion
   (`Injective a ∧ Injective b ∧ (Nat.card Fq = 2 → ∀ i, a i ≠ b i)`).
4. `proposition_5_5_functor_exists_of_two_lt_card`: large-`q` specialization (`2 < Nat.card Fq`).
5. `q2_singleton_counterexample`: explicit `Fq = ZMod 2`, `n = 2`, `F_{0,0}` counterexample.

## Source correspondence
* `arXiv:2603.26368v1`, Section 5.2 (`The groups B_n(𝔽_q)`, lines 765–771).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe u v

private lemma addSubfunctor_eq_iSup_borelIntervalSocle_of_isSemisimple
    {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ} {a b : Fin l → Fin n}
    (hab : ∀ t : Fin l, a t ≤ b t) (ha : Function.Injective a)
    {G : AddSubfunctor (intervalBiprod Fq n a b hab)} (hSS : IsSemisimpleFunctor G.toFunctor) :
    G = ⨆ t ∈ by
          classical
          exact Finset.univ.filter (fun t : Fin l ↦ borelIntervalSocle Fq n a b hab t ≤ G),
      borelIntervalSocle Fq n a b hab t := by
  classical
  let T := Finset.univ.filter (fun t : Fin l ↦ borelIntervalSocle Fq n a b hab t ≤ G)
  let S : AddSubfunctor (intervalBiprod Fq n a b hab) :=
    ⨆ t ∈ T, borelIntervalSocle Fq n a b hab t
  have hSG : S ≤ G := iSup₂_le fun t ht ↦ (Finset.mem_filter.mp ht).2
  have : ComplementedLattice (AddSubfunctor G.toFunctor) :=
    (isSemisimpleFunctor_iff_complementedLattice G.toFunctor).mp hSS
  let K : AddSubfunctor G.toFunctor := AddSubfunctor.comap G.ι S
  obtain ⟨C, hC⟩ := exists_isCompl K
  by_cases hCbot : C = ⊥
  · have hKtop : K = ⊤ := by rw [← hC.codisjoint.eq_top, hCbot, sup_bot_eq]
    refine le_antisymm (fun N x hx ↦ ?_) hSG
    have hxK : (⟨x, hx⟩ : G.obj N) ∈ K.obj N := by rw [hKtop]; trivial
    exact AddSubfunctor.mem_comap.mp hxK
  · exfalso
    let C' : AddSubfunctor (intervalBiprod Fq n a b hab) := AddSubfunctor.map G.ι C
    have hC'_ne : C' ≠ ⊥ := fun hbot ↦ hCbot <| by
      ext N x
      simp only [AddSubfunctor.bot_obj, AddSubgroup.mem_bot]
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (C.obj N).zero_mem⟩
      have hx' : G.ι.hom.app N x ∈ C'.obj N := AddSubfunctor.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hbot, AddSubfunctor.bot_obj, AddSubgroup.mem_bot] at hx'
      exact ((AddFunctorCat.mono_iff_injective_app G.ι).mp inferInstance N)
        (hx'.trans (map_zero _).symm)
    have : WellFoundedLT (AddSubfunctor (intervalBiprod Fq n a b hab)) := Finite.to_wellFoundedLT
    obtain ⟨A, ⟨hAne, hAC'⟩, hAmin⟩ :=
      wellFounded_lt.has_min
        { A : AddSubfunctor (intervalBiprod Fq n a b hab) | A ≠ ⊥ ∧ A ≤ C' } ⟨C', hC'_ne, le_rfl⟩
    have hAtom : IsAtom A :=
      ⟨hAne, fun B hBA ↦ by_contra fun hBne ↦ hAmin B ⟨hBne, hBA.le.trans hAC'⟩ hBA⟩
    obtain ⟨t, rfl⟩ := eq_borelIntervalSocle_of_isAtom hab ha hAtom
    have hC'G : C' ≤ G := ((AddSubfunctor.gc_map_comap G.ι).monotone_l le_top).trans G.range_ι.le
    have htT : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hAC'.trans hC'G⟩
    have hAS : borelIntervalSocle Fq n a b hab t ≤ S := le_biSup _ htT
    have hKA : AddSubfunctor.comap G.ι (borelIntervalSocle Fq n a b hab t) ≤ K :=
      fun N x hx ↦ AddSubfunctor.mem_comap.mpr (hAS N (AddSubfunctor.mem_comap.mp hx))
    have hCA : AddSubfunctor.comap G.ι (borelIntervalSocle Fq n a b hab t) ≤ C := fun N x hx ↦ by
      obtain ⟨y, hyC, hyx⟩ := AddSubfunctor.mem_map.mp (hAC' N (AddSubfunctor.mem_comap.mp hx))
      have hinj := ((AddFunctorCat.mono_iff_injective_app G.ι).mp inferInstance N) hyx
      exact hinj ▸ hyC
    have hbot' : AddSubfunctor.comap G.ι (borelIntervalSocle Fq n a b hab t) ≤ ⊥ :=
      hC.disjoint.le_bot.trans' (le_inf hKA hCA)
    apply hAne
    rw [eq_bot_iff]
    intro N x hx
    have hxG : x ∈ G.obj N := (hAC'.trans hC'G) N hx
    have hcom : (⟨x, hxG⟩ : G.obj N) ∈
        (AddSubfunctor.comap G.ι (borelIntervalSocle Fq n a b hab t)).obj N :=
      AddSubfunctor.mem_comap.mpr hx
    have h0 := AddSubgroup.mem_bot.mp (hbot' N hcom)
    exact AddSubgroup.mem_bot.mpr (congrArg Subtype.val h0)

/-- **Proposition 5.5 (representation invariants criterion)**: when `a` and `b` are injective,
`U` functor-morphs from `borelMod Fq n` iff `Hom_{P_{G_i}}(𝟙, U|P_{G_i}) = 0` for all `i, j`
with `b j = a i`. -/
theorem proposition_5_5_rep_criterion {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t)
    (ha : Function.Injective a) (hb : Function.Injective b)
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (U : FDRep K (Aut (intervalBiprod Fq n a b hab))) [Simple U] :
    IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U ↔
      ∀ (i j : Fin l), b j = a i →
        Subsingleton (𝟙_ (FDRep K (parabolicSubgroup (borelIntervalSocle Fq n a b hab i))) ⟶
          Subgroup.resFDRep (parabolicSubgroup (borelIntervalSocle Fq n a b hab i)) U) := by
  classical
  obtain ⟨Z, ⟨eM⟩, hZ⟩ := borel_decomposition_of_injective_right (Fq := Fq) (n := n) hb
  have hMain := theorem_4_9_main (borelColMod_indecomposable Fq n) K eM
    (isMinimalPresentation_intervalBiprod Fq n a b hab) U
  rw [hMain]
  refine ⟨fun h i j hbj ↦ ?_, fun h G hSS Z_G q hq hNotDS ↦ ?_⟩
  · have hSS : IsSemisimpleFunctor (borelIntervalSocle Fq n a b hab i).toFunctor :=
      isSemisimpleFunctor_of_le_socle (by rw [socle_intervalBiprod_eq_iSup]; exact le_iSup _ i)
    have hq : IsProjectiveCover (intervalProj Fq n (a i) (a i) le_rfl ≫
        (borelIntervalSocleIso Fq n a b hab i).symm.hom) :=
      isProjectiveCover_comp_iso ((isMinimalPresentation_def _ _).mp
        (isMinimalPresentation_intervalFunctor Fq n (a i) (a i) le_rfl)).2.1
        (borelIntervalSocleIso Fq n a b hab i).symm
    exact h (borelIntervalSocle Fq n a b hab i) hSS hq
      (not_isDirectSummand_borelSingle_of_zero
        (by rw [hZ (a i), ite_eq_left_iff.mpr fun hm ↦ absurd ⟨j, hbj⟩ hm]))
  · let T := Finset.univ.filter (fun t : Fin l ↦ borelIntervalSocle Fq n a b hab t ≤ G)
    have hG : G = ⨆ t ∈ T, borelIntervalSocle Fq n a b hab t :=
      addSubfunctor_eq_iSup_borelIntervalSocle_of_isSemisimple hab ha hSS
    let eG := borelIntervalSocleSubIso Fq n a b hab T hG
    let Z_T := ⨁ fun t : T ↦ borelSingle Fq n (a t.1)
    let p_T : homFunctor (borelColMod Fq n) Z_T ⟶ G.toFunctor :=
      (homFunctorBiproductIso (borelColMod Fq n) fun t : T ↦ borelSingle Fq n (a t.1)).hom ≫
        biproduct.map (fun t : T ↦ intervalProj Fq n (a t.1) (a t.1) le_rfl) ≫
        eG.symm.hom
    have hp_T : IsProjectiveCover p_T := isProjectiveCover_comp_iso
      (IsProjectiveCover.biproduct fun t : T ↦ ((isMinimalPresentation_def _ _).mp
        (isMinimalPresentation_intervalFunctor Fq n (a t.1) (a t.1) le_rfl)).2.1) eG.symm
    obtain ⟨eCov⟩ := hq.exists_iso hp_T
    have hNotT : ¬ IsDirectSummand Z_T Z := fun hDS ↦ hNotDS <| by
      rw [isDirectSummand_def] at hDS ⊢
      obtain ⟨s, _⟩ := hDS
      exact ⟨eCov.hom ≫ s, IsSplitMono.mk' ⟨retraction s ≫ eCov.inv, by simp⟩⟩
    rw [isDirectSummand_iff_mult_le (borelColMod Fq n) (borelColMod_indecomposable Fq n)
      (borelColMod_nonIso Fq n)] at hNotT
    rw [Pi.le_def, not_forall] at hNotT
    obtain ⟨k, hk⟩ := hNotT
    rw [not_le] at hk
    have hmult : Z_T.mult k = ∑ t : T, (borelSingle Fq n (a t.1)).mult k := by
      dsimp only [Z_T]
      exact addSpan_biproduct_mult (α := T) _ (borelColMod_indecomposable Fq n)
        (borelColMod_nonIso Fq n) _ _
    change Z.mult k < Z_T.mult k at hk
    have hEx : ∃ t : T, (borelSingle Fq n (a t.1)).mult k ≠ 0 := by
      by_contra h0; push Not at h0
      rw [hmult, Finset.sum_eq_zero fun t _ ↦ h0 t] at hk
      omega
    obtain ⟨t, ht0⟩ := hEx
    have hakt : a t.1 = k := by
      by_contra hne
      exact ht0 (mult_singleObj_of_ne (borelColMod Fq n) (Ne.symm hne))
    have hZ0 : Z.mult k = 0 := by
      have hTle : Z_T.mult k ≤ 1 := by
        rw [hmult]
        have h1 : ∀ s : T, (borelSingle Fq n (a s.1)).mult k =
            if s = t then 1 else 0 := fun s ↦ by
          by_cases hst : s = t
          · subst hst; simp [hakt]
          · simp only [hst, ↓reduceIte]
            exact mult_singleObj_of_ne _ fun h ↦ hst (Subtype.ext (ha (by rw [← h, hakt])))
        simp_rw [h1]
        simp
      omega
    have hk_mem : k ∈ Set.range b := by
      by_contra hnot
      rw [hZ k, ite_eq_right_iff.mpr fun hr ↦ absurd hr hnot] at hZ0
      omega
    obtain ⟨j, hbj⟩ := hk_mem
    have ht_le : borelIntervalSocle Fq n a b hab t.1 ≤ G :=
      (Finset.mem_filter.mp t.2).2
    exact subsingleton_hom_parabolic_of_le K ht_le U (h t.1 j (hbj.trans hakt.symm))

private lemma subsingleton_hom_res_iff_not_trivial_action
    {K : Type v} [Field K] {G : Type*} [Group G]
    (H : Subgroup G) [H.Normal] (U : FDRep K G) [Simple U] :
    Subsingleton (𝟙_ (FDRep K H) ⟶ Subgroup.resFDRep H U) ↔
      ¬ (∀ γ ∈ H, ∀ v : U, U.ρ γ v = v) := by
  constructor
  · intro hSub htriv
    have : Nontrivial U := (FDRep.isIrreducible_of_simple U).nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : U)
    exact not_subsingleton_invariants_eq_bot H U v hv (fun γ hγ ↦ htriv γ hγ v) hSub
  · intro hntriv
    by_contra hnot
    let W : Subrepresentation U.ρ :=
      { toSubmodule := Representation.invariants (U.ρ.comp H.subtype)
        apply_mem_toSubmodule := fun g v hv ⟨γ, hγ⟩ ↦ by
          have hconj : g⁻¹ * γ * g ∈ H := ‹H.Normal›.conj_mem' γ hγ g
          have heq : γ * g = g * (g⁻¹ * γ * g) := by group
          have hinv := hv ⟨g⁻¹ * γ * g, hconj⟩
          change U.ρ (g⁻¹ * γ * g) v = v at hinv
          change U.ρ γ (U.ρ g v) = U.ρ g v
          rw [← mul_apply_eq_comp, ← map_mul, heq, map_mul, mul_apply_eq_comp, hinv] }
    have hWbot : W ≠ ⊥ := fun hbot ↦ hnot <| by
      have heq_bot : Representation.invariants (Subgroup.resFDRep H U).ρ = ⊥ :=
        congrArg Subrepresentation.toSubmodule hbot
      have hsub : Subsingleton (Representation.invariants (Subgroup.resFDRep H U).ρ) :=
        Submodule.subsingleton_iff_eq_bot.mpr heq_bot
      exact (fdRepHomOneEquivInvariants (Subgroup.resFDRep H U)).toEquiv.subsingleton_congr.mpr hsub
    have hWtop : W = ⊤ :=
      ((FDRep.isIrreducible_of_simple U).eq_bot_or_eq_top W).resolve_left hWbot
    apply hntriv
    intro γ hγ v
    have hvW : v ∈ W.toSubmodule := by rw [hWtop]; trivial
    exact hvW ⟨γ, hγ⟩

/-- **Proposition 5.5 (nontrivial-action criterion, lines 767–768)**: under `Injective a` and
`Injective b`, `U` functor-morphs iff every `P_{G_i}` (`b j = a i`) acts nontrivially on `U`. -/
theorem proposition_5_5_rep_criterion_nontrivial {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t)
    (ha : Function.Injective a) (hb : Function.Injective b)
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    (U : FDRep K (Aut (intervalBiprod Fq n a b hab))) [Simple U] :
    IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U ↔
      ∀ (i j : Fin l), b j = a i →
        ¬ (∀ γ ∈ parabolicSubgroup (borelIntervalSocle Fq n a b hab i), ∀ v : U, U.ρ γ v = v) := by
  rw [proposition_5_5_rep_criterion hab ha hb U]
  refine forall₃_congr fun i j _ ↦ ?_
  have := normal_parabolicSubgroup_borelIntervalSocle (Fq := Fq) hab ha i
  exact subsingleton_hom_res_iff_not_trivial_action _ U

private lemma borelElemEnd_comp_zero_of_ne_left {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t)
    (ha : Function.Injective a) {j₁ i₁ j₂ i₂ : Fin l}
    (hj₁ : b j₁ = a i₁) (hj₂ : b j₂ = a i₂) (hne : i₁ ≠ i₂) (c₁ c₂ : Fq) :
    borelElemEnd Fq a b hab hj₁ c₁ ≫ borelElemEnd Fq a b hab hj₂ c₂ = 0 := by
  by_cases hik : i₁ = j₂
  · subst hik
    rw [borelElemEnd_def, borelElemEnd_def]
    simp only [Category.assoc]
    rw [← Category.assoc (intervalBiprodι Fq a b hab i₁), intervalBiprodι_π_self, Category.id_comp]
    have hai : a i₁ < a i₂ := lt_of_le_of_ne (hj₂ ▸ hab i₁) (fun h ↦ hne (ha h))
    have hnot : ¬ (a j₁ ≤ a i₂ ∧ a i₂ ≤ b j₁ ∧ b j₁ ≤ b i₂) := fun ⟨_, hle, _⟩ ↦
      not_le_of_gt (hj₁ ▸ hai) hle
    have h0 : intervalHom Fq n (hab j₁) (hab i₁) ⟨hj₁ ▸ hab j₁, hj₁.ge, hj₁ ▸ hab i₁⟩ c₁ ≫
        intervalHom Fq n (hab i₁) (hab i₂) ⟨hj₂ ▸ hab i₁, hj₂.ge, hj₂ ▸ hab i₂⟩ c₂ = 0 :=
      intervalHom_comp_eq_zero_of_not (hab j₁) (hab i₁) (hab i₂) _ _ hnot c₁ c₂
    rw [← Category.assoc (intervalHom _ _ _ _ _ c₁), h0, zero_comp, comp_zero]
  · exact borelElemEnd_comp_of_ne Fq a b hab hj₁ hj₂ hik c₁ c₂

private lemma nontrivial_char_of_borel_parabolic {Fq : Type u} [Field Fq] [Finite Fq]
    {n l : ℕ} {a b : Fin l → Fin n} (hab : ∀ t : Fin l, a t ≤ b t) (hb : Function.Injective b)
    (hq2 : Nat.card Fq = 2 → ∀ i : Fin l, a i ≠ b i)
    {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
    {i j : Fin l} (hji : b j = a i) :
    ∃ χ : parabolicSubgroup (borelIntervalSocle Fq n a b hab i) →* Kˣ, χ ≠ 1 := by
  let _ := Fintype.ofFinite Fq
  by_cases hij : i = j
  · subst hij
    have hq_ne2 : Nat.card Fq ≠ 2 := fun h2 ↦ hq2 h2 i hji.symm
    have h1lt : 1 < Nat.card Fq := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have h1ltU : 1 < Nat.card Fqˣ := by rw [Nat.card_units]; omega
    obtain ⟨ζ, hζ⟩ := exists_nontrivial_char_of_nontrivial K Fqˣ h1ltU
    let e := borelDiagParabolicEquiv (Fq := Fq) a b hab hb hji
    refine ⟨ζ.comp e.toMonoidHom, fun h1 ↦ hζ (MonoidHom.ext fun u ↦ ?_)⟩
    have := congrArg (fun f : parabolicSubgroup (borelIntervalSocle Fq n a b hab i) →* Kˣ ↦
      f (e.symm u)) h1
    simpa using this
  · have h1lt : 1 < Nat.card (Multiplicative Fq) := by
      rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative Fq ≃ Fq),
        Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    obtain ⟨ζ, hζ⟩ := exists_nontrivial_char_of_nontrivial K (Multiplicative Fq) h1lt
    let e := borelOffDiagParabolicEquiv (Fq := Fq) a b hab hb hij hji
    refine ⟨ζ.comp e.toMonoidHom, fun h1 ↦ hζ (MonoidHom.ext fun y ↦ ?_)⟩
    have := congrArg (fun f : parabolicSubgroup (borelIntervalSocle Fq n a b hab i) →* Kˣ ↦
      f (e.symm y)) h1
    simpa using this

private lemma sum_linearChar_eq_zero_of_ne_one {K : Type v} [Field K] {H : Type*} [Group H]
    [Fintype H] {χ : H →* Kˣ} (hχ : χ ≠ 1) : ∑ h : H, (χ h : K) = 0 := by
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : H, χ h₀ ≠ 1 := by
    by_contra h; push Not at h; exact hχ (MonoidHom.ext h)
  have hmul : (χ h₀ : K) * ∑ h : H, (χ h : K) = ∑ h : H, (χ h : K) := by
    rw [Finset.mul_sum]
    have h1 : ∑ h : H, (χ h₀ : K) * (χ h : K) = ∑ h : H, (χ (h₀ * h) : K) :=
      Finset.sum_congr rfl fun h _ ↦ by rw [map_mul, Units.val_mul]
    rw [h1]
    exact Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ (fun _ ↦ rfl)
  have hne : (χ h₀ : K) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hh₀ (Units.ext h))
  exact (mul_eq_zero.mp (by linear_combination hmul)).resolve_left hne

/-- **Proposition 5.5 (sharp existence of functor-morphing simple representation, all `q`)**:
there exists a simple `U : FDRep K (Aut F)` arising by functor morphing from `borelMod Fq n` iff
`a` is injective, `b` is injective, and (when `|Fq| = 2`) `a i ≠ b i` for all `i`. -/
theorem proposition_5_5_functor_exists_sharp {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t)
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (∃ U : FDRep K (Aut (intervalBiprod Fq n a b hab)),
      Simple U ∧ IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U) ↔
      Function.Injective a ∧ Function.Injective b ∧
        (Nat.card Fq = 2 → ∀ i : Fin l, a i ≠ b i) := by
  classical
  refine ⟨fun ⟨U, hU, hFM⟩ ↦ ?_, fun ⟨ha, hb, hq2⟩ ↦ ?_⟩
  · obtain ⟨ha, hb⟩ := injective_left_of_isFunctorMorphing hFM
    refine ⟨ha, hb, fun hq2 i hai ↦ ?_⟩
    have hres := (proposition_5_5_rep_criterion_nontrivial hab ha hb U).mp hFM i i hai.symm
    let e := borelDiagParabolicEquiv (Fq := Fq) a b hab hb hai.symm
    let _ := Fintype.ofFinite (parabolicSubgroup (borelIntervalSocle Fq n a b hab i))
    have hcard : Nat.card (parabolicSubgroup (borelIntervalSocle Fq n a b hab i)) = 1 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_units, hq2]
    have : Subsingleton (parabolicSubgroup (borelIntervalSocle Fq n a b hab i)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [← Nat.card_eq_fintype_card]; exact hcard.le)
    apply hres
    intro γ hγ v
    have h1 : (⟨γ, hγ⟩ : parabolicSubgroup (borelIntervalSocle Fq n a b hab i)) = 1 :=
      Subsingleton.elim _ 1
    have h1' : γ = 1 := congrArg Subtype.val h1
    rw [h1', map_one, Module.End.one_eq_id, LinearMap.id_apply]
  · let F := intervalBiprod Fq n a b hab
    let I := { i : Fin l // ∃ j : Fin l, b j = a i }
    let H : I → Subgroup (Aut F) := fun i ↦ parabolicSubgroup (borelIntervalSocle Fq n a b hab i.1)
    let jOf (i : I) : Fin l := i.2.choose
    have hjOf (i : I) : b (jOf i) = a i.1 := i.2.choose_spec
    have hdelta_zero : ∀ {i₁ i₂ : I} (hne : i₁ ≠ i₂) {x y : Aut F}
        (hx : x ∈ H i₁) (hy : y ∈ H i₂),
        (x.asIso.hom - 𝟙 F) ≫ (y.asIso.hom - 𝟙 F) = 0 := by
      intro i₁ i₂ hne x y hx hy
      obtain ⟨c₁, hc₁⟩ := exists_borelElemEnd_of_mem_parabolic Fq a b hab hb (hjOf i₁) hx
      obtain ⟨c₂, hc₂⟩ := exists_borelElemEnd_of_mem_parabolic Fq a b hab hb (hjOf i₂) hy
      rw [hc₁, hc₂]
      exact borelElemEnd_comp_zero_of_ne_left a b hab ha (hjOf i₁) (hjOf i₂)
        (fun h ↦ hne (Subtype.ext h)) c₁ c₂
    have hcomm : Pairwise fun i₁ i₂ : I ↦ ∀ x y : Aut F, x ∈ H i₁ → y ∈ H i₂ → Commute x y := by
      intro i₁ i₂ hne x y hx hy
      apply Aut.ext; apply Iso.ext
      rw [aut_mul_asIso_hom, aut_mul_asIso_hom]
      have h12 : (x.asIso.hom - 𝟙 F) ≫ (y.asIso.hom - 𝟙 F) = 0 := hdelta_zero hne hx hy
      have h21 : (y.asIso.hom - 𝟙 F) ≫ (x.asIso.hom - 𝟙 F) = 0 := hdelta_zero hne.symm hy hx
      have heq : y.asIso.hom ≫ x.asIso.hom - x.asIso.hom ≫ y.asIso.hom =
          (y.asIso.hom - 𝟙 F) ≫ (x.asIso.hom - 𝟙 F) -
          (x.asIso.hom - 𝟙 F) ≫ (y.asIso.hom - 𝟙 F) := by
        simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.id_comp, Category.comp_id]
        abel
      rw [← sub_eq_zero, heq, h21, h12, sub_self]
    let φ : (∀ i : I, H i) →* Aut F := Subgroup.noncommPiCoprod hcomm
    have hφ_inj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      intro u hu
      have hsum : (φ u).asIso.hom - 𝟙 F = ∑ i : I, ((u i : Aut F).asIso.hom - 𝟙 F) := by
        dsimp only [φ]; rw [Subgroup.noncommPiCoprod_apply]
        have hs : ∀ (s : Finset I) (hs : (s : Set I).Pairwise fun i j ↦
            Commute (u i : Aut F) (u j : Aut F)),
            (s.noncommProd (fun i ↦ (u i : Aut F)) hs).asIso.hom - 𝟙 F =
              ∑ i ∈ s, ((u i : Aut F).asIso.hom - 𝟙 F) := fun s hs ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert k s hks ih =>
            have hs' : (s : Set I).Pairwise fun i j ↦ Commute (u i : Aut F) (u j : Aut F) :=
              hs.mono (Finset.coe_subset.mpr (Finset.subset_insert k s))
            rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hks, aut_mul_asIso_hom,
              Finset.sum_insert hks]
            let ak := (u k : Aut F).asIso.hom
            let ps := (s.noncommProd (fun i ↦ (u i : Aut F)) hs').asIso.hom
            have hpk : (ps - 𝟙 F) ≫ (ak - 𝟙 F) = 0 := by
              rw [ih hs', Preadditive.sum_comp]
              exact Finset.sum_eq_zero fun i hi ↦
                hdelta_zero (fun h ↦ hks (by rw [← h]; exact hi)) (u i).2 (u k).2
            have heq : ps ≫ ak - 𝟙 F = (ak - 𝟙 F) + (ps - 𝟙 F) + (ps - 𝟙 F) ≫ (ak - 𝟙 F) := by
              simp [Preadditive.comp_sub, Preadditive.sub_comp]
            change ps ≫ ak - 𝟙 F = (ak - 𝟙 F) + ∑ i ∈ s, ((u i : Aut F).asIso.hom - 𝟙 F)
            rw [heq, hpk, add_zero, ih hs']
        exact hs Finset.univ _
      rw [hu, aut_one_asIso_hom, sub_self] at hsum
      funext t
      have h0 := congrArg (· ≫ intervalBiprodπ Fq a b hab t.1) hsum.symm
      rw [zero_comp, Preadditive.sum_comp, Finset.sum_eq_single t] at h0
      · obtain ⟨c, hc⟩ := exists_borelElemEnd_of_mem_parabolic Fq a b hab hb (hjOf t) (u t).2
        have hc0 : (intervalHom Fq n (hab (jOf t)) (hab t.1)
            ⟨hjOf t ▸ hab (jOf t), (hjOf t).ge, hjOf t ▸ hab t.1⟩ c : _ ⟶ _) = 0 := by
          have h1 := congrArg (intervalBiprodι Fq a b hab (jOf t) ≫ ·) h0
          rw [comp_zero, hc, borelElemEnd_def] at h1
          simp only [Category.assoc, intervalBiprodι_π_self, Category.comp_id] at h1
          rwa [← Category.assoc, intervalBiprodι_π_self, Category.id_comp] at h1
        have hce : c = 0 := by
          have h1 := congrArg (intervalHomEquiv Fq n (hab (jOf t)) (hab t.1)
            ⟨hjOf t ▸ hab (jOf t), (hjOf t).ge, hjOf t ▸ hab t.1⟩).symm hc0
          simpa [← intervalHomEquiv_apply] using h1
        rw [hce, borelElemEnd_zero] at hc
        exact Subtype.ext (Aut.ext (Iso.ext (by simpa [sub_eq_zero] using hc)))
      · intro i _ hit
        have hle' : AddSubfunctor.range ((u i : Aut F).asIso.hom - 𝟙 F) ≤
            borelIntervalSocle Fq n a b hab i.1 := (u i).2
        let m := intervalSocleHom Fq n (hab i.1) ≫ intervalBiprodι Fq a b hab i.1
        have : Mono m := mono_comp _ _
        let G := AddSubfunctor.range m
        have hle : AddSubfunctor.range ((u i : Aut F).asIso.hom - 𝟙 F) ≤ G := by
          simpa only [borelIntervalSocle_def] using hle'
        let θ := G.lift ((u i : Aut F).asIso.hom - 𝟙 F) hle ≫ (AddSubfunctor.rangeIsoOfMono m).inv
        have hm : (AddSubfunctor.rangeIsoOfMono m).inv ≫ m = G.ι := by
          rw [Iso.inv_comp_eq]; exact (AddSubfunctor.rangeIsoOfMono_hom_ι m).symm
        have hfact : (u i : Aut F).asIso.hom - 𝟙 F = θ ≫ m := by
          dsimp only [θ]; rw [Category.assoc, hm, G.lift_ι]
        have hne' : i.1 ≠ t.1 := fun h ↦ hit (Subtype.ext h)
        rw [hfact, Category.assoc, show m ≫ intervalBiprodπ Fq a b hab t.1 = 0 by
          dsimp only [m]
          rw [Category.assoc, intervalBiprodι_π_ne Fq a b hab hne', comp_zero], comp_zero]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    choose χ_i hχ_i using fun i : I ↦
      nontrivial_char_of_borel_parabolic hab hb hq2 (K := K) (hjOf i)
    let χProd : (∀ i : I, H i) →* Kˣ :=
      { toFun := fun u ↦ ∏ i : I, χ_i i (u i)
        map_one' := by simp
        map_mul' := fun u₁ u₂ ↦ by simp [Finset.prod_mul_distrib] }
    let eP : (∀ i : I, H i) ≃* φ.range :=
      MulEquiv.ofBijective φ.rangeRestrict ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h),
        φ.rangeRestrict_surjective⟩
    let P : Subgroup (Aut F) := φ.range
    let χ : P →* Kˣ := χProd.comp eP.symm.toMonoidHom
    let W : FDRep K (Aut F) := TauCeti.indFDRep (FDRep.ofLinearCharacter χ)
    have hFinP : P.FiniteIndex := inferInstance
    obtain ⟨ι, hι, f, hf, _, ⟨eW⟩⟩ := FDRep.exists_biproduct_simples W
    let _ := hι
    have hcardW : 0 < Module.finrank K W := by
      rw [TauCeti.finrank_indFDRep_ofLinearCharacter]
      exact Subgroup.index_pos
    have hNonempty : Nonempty ι := by
      by_contra hEmp
      rw [not_nonempty_iff] at hEmp
      have hZ : IsZero W := IsZero.of_iso (TauCeti.isZero_biproduct_of_isEmpty f) eW
      have hSubW0 : Subsingleton W := ⟨fun x y ↦ by
        have h0 : ∀ z : W, z = 0 := fun z ↦ by
          have hz := congrArg (fun f : W ⟶ W ↦ fdRepHomLinearMap f z) (hZ.eq_of_tgt (𝟙 W) 0)
          simpa using hz
        exact (h0 x).trans (h0 y).symm⟩
      have hfin0 : Module.finrank K W = 0 := Module.finrank_zero_of_subsingleton
      omega
    obtain ⟨i₀⟩ := hNonempty
    let U := f i₀
    have hU : Simple U := hf i₀
    refine ⟨U, hU, (proposition_5_5_rep_criterion hab ha hb U).mpr fun i j hji ↦ ?_⟩
    let iI : I := ⟨i, j, hji⟩
    let _ := Fintype.ofFinite (H iI)
    let _ := Fintype.ofFinite (Aut F)
    let _ : Invertible (Nat.card (H iI) : K) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr (ne_of_gt Nat.card_pos))
    have hHleP : H iI ≤ P := by
      rw [show P = ⨆ t : I, H t from Subgroup.noncommPiCoprod_range]
      exact le_iSup H iI
    have hχ_res : ∀ h : H iI, χ ⟨h.1, hHleP h.2⟩ = χ_i iI h := fun h ↦ by
      have he : eP (Pi.mulSingle iI h) = ⟨h.1, hHleP h.2⟩ := Subtype.ext (by
        change φ (Pi.mulSingle iI h) = h.1
        exact Subgroup.noncommPiCoprod_mulSingle iI h)
      have hes : eP.symm ⟨h.1, hHleP h.2⟩ = Pi.mulSingle iI h :=
        (eP.symm_apply_eq).mpr he.symm
      change χProd (eP.symm ⟨h.1, hHleP h.2⟩) = χ_i iI h
      rw [hes, MonoidHom.coe_mk, OneHom.coe_mk, Finset.prod_eq_single iI]
      · simp
      · intro k _ hki; simp [Pi.mulSingle_eq_of_ne hki]
      · intro hk; exact absurd (Finset.mem_univ iI) hk
    have hSumW_cast :
        (Module.finrank K (𝟙_ (FDRep K (H iI)) ⟶ Subgroup.resFDRep (H iI) W) : K) = 0 := by
      rw [← TauCeti.ClassFunction.characterPairing_ofFDRep_eq_finrank (k := K) (G := H iI)
          (Subgroup.resFDRep (H iI) W) (𝟙_ (FDRep K (H iI))),
        TauCeti.ClassFunction.characterPairing_ofFDRep]
      have hzero : ∑ h : H iI, (Subgroup.resFDRep (H iI) W).character h *
          (𝟙_ (FDRep K (H iI))).character h⁻¹ = 0 := by
        have hnorm : (H iI).Normal := normal_parabolicSubgroup_borelIntervalSocle hab ha i
        have hind (h : H iI) : (Subgroup.resFDRep (H iI) W).character h =
            (Nat.card P : K)⁻¹ * ∑ x : Aut F,
              if hx : x⁻¹ * (h : Aut F) * x ∈ P then
                (χ ⟨x⁻¹ * (h : Aut F) * x, hx⟩ : K)
              else 0 := by
          change W.character (h : Aut F) = _
          rw [TauCeti.character_ind (isUnit_of_invertible _) (FDRep.ofLinearCharacter χ)]
          refine congrArg ((Nat.card P : K)⁻¹ * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
          split_ifs with hx
          · rw [FDRep.char_ofLinearCharacter]
          · rfl
        simp_rw [hind]
        have h1 (h : H iI) : (𝟙_ (FDRep K (H iI))).character h⁻¹ = 1 := by
          change LinearMap.trace K K LinearMap.id = 1
          rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
        simp_rw [h1, mul_one, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner (x : Aut F) : ∑ h : H iI,
            (if hx : x⁻¹ * (h : Aut F) * x ∈ P then
              (χ ⟨x⁻¹ * (h : Aut F) * x, hx⟩ : K)
            else 0) = 0 := by
          have hmem (h : H iI) : x⁻¹ * (h : Aut F) * x ∈ P := hHleP (hnorm.conj_mem' h.1 h.2 x)
          have heq : ∑ h : H iI, (if hx : x⁻¹ * (h : Aut F) * x ∈ P then
              (χ ⟨x⁻¹ * (h : Aut F) * x, hx⟩ : K) else 0) =
              ∑ h : H iI, (χ_i iI ⟨x⁻¹ * (h : Aut F) * x, hnorm.conj_mem' h.1 h.2 x⟩ : K) :=
            Finset.sum_congr rfl fun h _ ↦ by
              split_ifs with hx
              · exact congrArg Units.val (hχ_res ⟨x⁻¹ * (h : Aut F) * x, hnorm.conj_mem' h.1 h.2 x⟩)
              · exact absurd (hmem h) hx
          rw [heq]
          let cx : H iI ≃ H iI :=
            { toFun := fun h ↦ ⟨x⁻¹ * h.1 * x, hnorm.conj_mem' h.1 h.2 x⟩
              invFun := fun h ↦ ⟨x * h.1 * x⁻¹, by simpa [mul_assoc] using hnorm.conj_mem h.1 h.2 x⟩
              left_inv := fun h ↦ Subtype.ext (by group)
              right_inv := fun h ↦ Subtype.ext (by group) }
          rw [Fintype.sum_equiv cx
            (fun h ↦ (χ_i iI ⟨x⁻¹ * h.1 * x, hnorm.conj_mem' h.1 h.2 x⟩ : K))
            (fun h ↦ (χ_i iI h : K)) (fun _ ↦ rfl)]
          exact sum_linearChar_eq_zero_of_ne_one (hχ_i iI)
        simp only [hinner, Finset.sum_const_zero, mul_zero]
      rw [hzero, mul_zero]
    have hSumW : Module.finrank K (𝟙_ (FDRep K (H iI)) ⟶ Subgroup.resFDRep (H iI) W) = 0 :=
      Nat.cast_eq_zero.mp hSumW_cast
    have hSubW : Subsingleton (𝟙_ (FDRep K (H iI)) ⟶ Subgroup.resFDRep (H iI) W) :=
      Module.finrank_zero_iff.mp hSumW
    let ι₀ : U ⟶ W := biproduct.ι f i₀ ≫ eW.inv
    let ρ₀ : W ⟶ U := eW.hom ≫ biproduct.π f i₀
    have hsec : ι₀ ≫ ρ₀ = 𝟙 U := by
      dsimp only [ι₀, ρ₀]
      rw [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self]
    let rι₀ : Subgroup.resFDRep (H iI) U ⟶ Subgroup.resFDRep (H iI) W :=
      (Action.res (FGModuleCat K) (H iI).subtype).map ι₀
    let rρ₀ : Subgroup.resFDRep (H iI) W ⟶ Subgroup.resFDRep (H iI) U :=
      (Action.res (FGModuleCat K) (H iI).subtype).map ρ₀
    have hrsec : rι₀ ≫ rρ₀ =
        𝟙 (Subgroup.resFDRep (parabolicSubgroup (borelIntervalSocle Fq n a b hab i)) U) := by
      dsimp only [rι₀, rρ₀]
      rw [← CategoryTheory.Functor.map_comp, hsec, CategoryTheory.Functor.map_id]
    refine ⟨fun f₁ f₂ ↦ ?_⟩
    have h1 : f₁ ≫ rι₀ = f₂ ≫ rι₀ := @Subsingleton.elim _ hSubW _ _
    have h2 : (f₁ ≫ rι₀) ≫ rρ₀ = (f₂ ≫ rι₀) ≫ rρ₀ := congrArg (· ≫ rρ₀) h1
    simpa only [Category.assoc, hrsec, Category.comp_id] using h2

/-- **Proposition 5.5 (large-`q` corollary, `2 < Nat.card Fq`)**: when `2 < Nat.card Fq`,
`intervalBiprod Fq n a b hab` admits a functor-morphing simple representation iff `a` and `b`
are both injective. -/
theorem proposition_5_5_functor_exists_of_two_lt_card {Fq : Type u} [Field Fq] [Finite Fq] {n l : ℕ}
    (hq : 2 < Nat.card Fq) (a b : Fin l → Fin n) (hab : ∀ t : Fin l, a t ≤ b t)
    (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    (∃ U : FDRep K (Aut (intervalBiprod Fq n a b hab)),
      Simple U ∧ IsFunctorMorphing K (borelMod Fq n) (intervalBiprod Fq n a b hab) U) ↔
      Function.Injective a ∧ Function.Injective b := by
  rw [proposition_5_5_functor_exists_sharp]
  exact ⟨fun ⟨ha, hb, _⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb, fun h2 ↦ absurd h2 (by omega)⟩⟩

/-- **Counterexample to Meir Proposition 5.5 when `q = 2`**: for `Fq = ZMod 2`, `n = 2`,
and the singleton functor `F_{0,0}` (`a = ![0], b = ![0]`), both `a` and `b` are injective, yet
every simple `Aut(F_{0,0})`-representation fails to functor-morph from `borelMod (ZMod 2) 2`. -/
theorem q2_singleton_counterexample (K : Type v) [Field K] [CharZero K] [IsAlgClosed K] :
    let a : Fin 1 → Fin 2 := ![0]
    let b : Fin 1 → Fin 2 := ![0]
    let hab : ∀ t : Fin 1, a t ≤ b t := fun _ ↦ le_rfl
    Function.Injective a ∧ Function.Injective b ∧
      ∀ U : FDRep K (Aut (intervalBiprod (ZMod 2) 2 a b hab)), Simple U →
        ¬ IsFunctorMorphing K (borelMod (ZMod 2) 2) (intervalBiprod (ZMod 2) 2 a b hab) U := by
  intro a b hab
  refine ⟨Function.injective_of_subsingleton a, Function.injective_of_subsingleton b, ?_⟩
  intro U hU hFM
  have hEx : ∃ V : FDRep K (Aut (intervalBiprod (ZMod 2) 2 a b hab)),
      Simple V ∧ IsFunctorMorphing K (borelMod (ZMod 2) 2) (intervalBiprod (ZMod 2) 2 a b hab) V :=
    ⟨U, hU, hFM⟩
  obtain ⟨_, _, hq⟩ := (proposition_5_5_functor_exists_sharp a b hab K).mp hEx
  exact hq (by rw [Nat.card_eq_fintype_card, ZMod.card]) 0 rfl

end Papers.arxiv_2603_26368
