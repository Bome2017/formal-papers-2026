module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuolin Liu, Salvatore Tringali,
   "Kobayashi's problem for power semigroups of inverse semigroups", arXiv:2610.29525,
   https://arxiv.org/abs/2610.29525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Localizer.Basic
public import PaperLib.GroupTheory.Semigroup.Localizer.PowerStructure
public import PaperLib.GroupTheory.Semigroup.Localizer.Witnesses
public import Papers.arxiv_2610_29525.Localizers

import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Basic

/-!
# Finitary Kobayashi Rigidity for Inverse Semigroups

This module formalizes Section 5 of Shuolin Liu and Salvatore Tringali,
*Kobayashi's problem for power semigroups of inverse semigroups* (`arXiv:2610.29525`),
resolving the finitary Kobayashi problem and the finitary Tamura--Shafer isomorphism problem for
inverse semigroups, together with intended-domain witnesses on the infinite non-Clifford Brandt
semigroup `Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)`.

## Main declarations

- `Papers.arxiv_2610_29525.lem_finite_separation` and
  `Papers.arxiv_2610_29525.lem_finite_separation_finset`: finite localizer separation at an
  idempotent $e \in E(S)$ relative to a finite family
  $\Gamma \subseteq \mathcal{P}_{\mathrm{fin}}(S)$ containing $\{e\}$.
- `Papers.arxiv_2610_29525.thm_finitary_kobayashi_theorem`: every multiplicative isomorphism
  $\Phi : \mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$ from an inverse
  semigroup $H$ onto an arbitrary semigroup $K$ maps singletons to singletons via an injective
  homomorphism $f : H \to_{\mathrm{n}*} K$.
- `Papers.arxiv_2610_29525.cor_finitary_kobayashi_for_inverse_semigroups` and
  `Papers.arxiv_2610_29525.cor_finitary_kobayashi_mulEquiv`: every isomorphism
  $\mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$ between inverse semigroups
  bijects singletons onto singletons and is induced by a multiplicative isomorphism $H \simeq^* K$.
- `Papers.arxiv_2610_29525.cor_finitary_tamura_shafer_for_inverse_semigroups`: two inverse
  semigroups have isomorphic finitary power semigroups if and only if they are isomorphic.
- `Papers.arxiv_2610_29525.brandtFlip`, `Papers.arxiv_2610_29525.brandtIntFin2_non_clifford`,
  `Papers.arxiv_2610_29525.brandtIntFin2_kobayashi_witness`, and
  `Papers.arxiv_2610_29525.brandtIntFin2_finitary_kobayashi_witness`: explicit non-trivial
  automorphism and large/finitary Kobayashi witnesses on
  `Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)`.

## Source correspondence

- `sec_05.tex`:
  - : `lem_finite_separation`, `lem_finite_separation_finset`
  - : `thm_finitary_kobayashi_theorem`
  - :
    `cor_finitary_kobayashi_for_inverse_semigroups`, `cor_finitary_kobayashi_mulEquiv`
  - :
    `cor_finitary_tamura_shafer_for_inverse_semigroups`
- Intended-domain non-vacuity and non-Clifford witnesses (`Semigroup.BrandtSemigroup
  (Multiplicative ℤ) (Fin 2)`): `brandtFlip`, `brandtFlip_ne_refl`,
  `brandtIntFin2_non_clifford`, `brandtIntFin2_kobayashi_witness`,
  `brandtIntFin2_finitary_kobayashi_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2610_29525

section FiniteSeparation

private abbrev IdemSub (S : Type*) [InverseSemigroup S] : Type _ :=
  {x : S // x ∈ InverseSemigroup.idempotents S}

private instance {S : Type*} [InverseSemigroup S] : CommSemigroup (IdemSub S) where
  mul x y := ⟨x.1 * y.1, InverseSemigroup.mul_mem_idempotents x.2 y.2⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  mul_comm x y := Subtype.ext (InverseSemigroup.comm_of_idempotent x.2 y.2)

private def prodIdem {S : Type*} [InverseSemigroup S] (T : Finset (IdemSub S)) :
    WithOne (IdemSub S) :=
  T.prod fun x ↦ (x : WithOne (IdemSub S))

private lemma prodIdem_union {S : Type*} [InverseSemigroup S] [DecidableEq (IdemSub S)]
    (T₁ T₂ : Finset (IdemSub S)) :
    prodIdem T₁ * prodIdem T₂ = prodIdem (T₁ ∪ T₂) := by
  induction T₁ using Finset.induction_on with
  | empty => simp [prodIdem]
  | insert a T₁ ha ih =>
    dsimp only [prodIdem] at ih ⊢
    rw [Finset.prod_insert ha, mul_assoc, ih, Finset.insert_union]
    by_cases ha' : a ∈ T₁ ∪ T₂
    · have h_ins : insert a (T₁ ∪ T₂) = T₁ ∪ T₂ := Finset.insert_eq_of_mem ha'
      rw [h_ins, ← Finset.insert_erase ha',
        Finset.prod_insert (Finset.notMem_erase a _), ← mul_assoc]
      have haa : (a : WithOne (IdemSub S)) * a = a := by
        rw [← WithOne.coe_mul]
        exact congrArg WithOne.coe (Subtype.ext (InverseSemigroup.mem_idempotents_iff.mp a.2))
      rw [haa]
    · rw [Finset.prod_insert ha']

private lemma prodIdem_mul_right_eq {S : Type*} [InverseSemigroup S]
    (e₀ : IdemSub S) (T : Finset (IdemSub S)) (hT : ∀ x ∈ T, x * e₀ = e₀) :
    prodIdem T * (e₀ : WithOne (IdemSub S)) = e₀ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [prodIdem]
  | insert a T ha ih =>
    rw [prodIdem, Finset.prod_insert ha, mul_assoc, ← prodIdem,
      ih (fun x hx ↦ hT x (Finset.mem_insert_of_mem hx)), ← WithOne.coe_mul,
      hT a (Finset.mem_insert_self a T)]

private lemma coe_unoneD_prodIdem {S : Type*} [InverseSemigroup S]
    (e₀ : IdemSub S) {T : Finset (IdemSub S)} (hT : T.Nonempty) :
    ((WithOne.unoneD e₀ (prodIdem T) : IdemSub S) : WithOne (IdemSub S)) = prodIdem T := by
  classical
  obtain ⟨a, ha⟩ := hT
  rw [← Finset.insert_erase ha, prodIdem, Finset.prod_insert (Finset.notMem_erase a T)]
  cases h : (T.erase a).prod (fun x ↦ (x : WithOne (IdemSub S))) using WithOne.cases_on with
  | one => simp
  | coe y => simp [← WithOne.coe_mul]

/-- **Finite localizer separation in inverse semigroups**: for every idempotent $e \in E(S)$ of an
inverse semigroup $S$ and every finite subfamily $\Gamma \subseteq \mathcal{P}_{\mathrm{fin}}(S)$
containing $\{e\}$, there exists an idempotent finite subset $A \in \mathcal{P}_{\mathrm{fin}}(S)$
with $e \in A \subseteq E(S)$ such that $\{e\} \in \mathrm{l\text{-}Loc}(A, \Gamma)$. -/
theorem lem_finite_separation {S : Type*} [InverseSemigroup S]
    {e : S} (he : e ∈ InverseSemigroup.idempotents S)
    {Γ : Set (FinPowerSemigroup S)} (hΓ_fin : Γ.Finite)
    (heΓ : FinPowerSemigroup.singleton e ∈ Γ) :
    ∃ A : FinPowerSemigroup S,
      (A : Set S) ⊆ InverseSemigroup.idempotents S ∧ e ∈ A ∧ A * A = A ∧
        FinPowerSemigroup.singleton e ∈ Semigroup.lLoc A (fun _ ↦ Γ) := by
  classical
  have hee : e * e = e := InverseSemigroup.mem_idempotents_iff.mp he
  let e₀ : IdemSub S := ⟨e, he⟩
  have hex_ne : ∀ X : FinPowerSemigroup S, X ≠ FinPowerSemigroup.singleton e →
      ∃ a ∈ X, a ≠ e := by
    intro X hX; by_contra hnot; push Not at hnot
    obtain ⟨z, hz⟩ := X.coe_nonempty
    exact hX (FinPowerSemigroup.ext fun x ↦ ⟨fun hx ↦ FinPowerSemigroup.mem_singleton_iff.mpr
      (hnot x hx), fun hx ↦ (FinPowerSemigroup.mem_singleton_iff.mp hx) ▸ (hnot z hz) ▸ hz⟩)
  let p : FinPowerSemigroup S → IdemSub S := fun X ↦
    if hX : X = FinPowerSemigroup.singleton e then e₀
    else
      let a := Classical.choose (hex_ne X hX)
      if e * a = e then ⟨a * star a, InverseSemigroup.mul_star_self_mem_idempotents a⟩ else e₀
  have hp_mul : ∀ X : FinPowerSemigroup S, p X * e₀ = e₀ := by
    intro X; dsimp only [p]; split_ifs with hX hea
    · exact Subtype.ext hee
    · refine Subtype.ext ?_
      set a := Classical.choose (hex_ne X hX)
      calc (a * star a) * e
          = (a * star a) * (e * e) := by rw [hee]
        _ = ((a * star a) * e) * e := (mul_assoc _ _ _).symm
        _ = (e * (a * star a)) * e := by
            rw [InverseSemigroup.comm_of_idempotent
              (InverseSemigroup.mul_star_self_mem_idempotents a) he]
        _ = (e * a) * (star a * star e) := by
            rw [InverseSemigroup.star_eq_self_of_mem_idempotents he]; simp only [mul_assoc]
        _ = (e * a) * star (e * a) := by rw [star_mul]
        _ = e * star e := by rw [hea]
        _ = e := by rw [InverseSemigroup.star_eq_self_of_mem_idempotents he, hee]
    · exact Subtype.ext hee
  have hp_ne : ∀ X : FinPowerSemigroup S, X ≠ FinPowerSemigroup.singleton e →
      ∃ a ∈ X, (p X).1 * a ≠ e := by
    intro X hX
    obtain ⟨ha_mem, ha_ne⟩ := Classical.choose_spec (hex_ne X hX)
    refine ⟨_, ha_mem, ?_⟩
    dsimp only [p]; split_ifs with hX' hea
    · exact absurd hX' hX
    · rw [InverseSemigroup.mul_star_mul_self]; exact ha_ne
    · exact hea
  let Γ_fin : Finset (FinPowerSemigroup S) := hΓ_fin.toFinset
  let F : Finset (IdemSub S) := Γ_fin.image p
  have heF : e₀ ∈ F := Finset.mem_image.mpr
    ⟨FinPowerSemigroup.singleton e, hΓ_fin.mem_toFinset.mpr heΓ, by simp [p]⟩
  let eval : Finset (IdemSub S) → IdemSub S := fun T ↦ WithOne.unoneD e₀ (prodIdem T)
  let A_fin : Finset S := (F.powerset.image eval).image Subtype.val
  have heA_fin : e ∈ A_fin := Finset.mem_image.mpr
    ⟨e₀, Finset.mem_image.mpr ⟨∅, Finset.empty_mem_powerset F, by simp [eval, prodIdem]⟩, rfl⟩
  let A : FinPowerSemigroup S := ⟨(A_fin : Set S), A_fin.finite_toSet, ⟨e, heA_fin⟩⟩
  have hA_idem : (A : Set S) ⊆ InverseSemigroup.idempotents S := by
    rintro a ha; obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha); exact x.2
  have h_nonempty_rep : ∀ T ∈ F.powerset, ∃ T' ∈ F.powerset, T'.Nonempty ∧ eval T = eval T' := by
    intro T hT
    by_cases hne : T.Nonempty
    · exact ⟨T, hT, hne, rfl⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨{e₀}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr heF),
        Finset.singleton_nonempty e₀, by simp [eval, prodIdem]⟩
  have hAA : A * A = A := by
    refine le_antisymm ?_ fun a ha ↦ FinPowerSemigroup.mem_mul.mpr
      ⟨a, ha, a, ha, InverseSemigroup.mem_idempotents_iff.mp (hA_idem ha)⟩
    intro z hz
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := FinPowerSemigroup.mem_mul.mp hz
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha₂)
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hx₂
    obtain ⟨T₁', hT₁', hT₁'_ne, h1⟩ := h_nonempty_rep T₁ hT₁
    obtain ⟨T₂', hT₂', hT₂'_ne, h2⟩ := h_nonempty_rep T₂ hT₂
    have hprod_eq : eval T₁' * eval T₂' = eval (T₁' ∪ T₂') := by
      apply WithOne.coe_injective
      rw [WithOne.coe_mul, coe_unoneD_prodIdem e₀ hT₁'_ne, coe_unoneD_prodIdem e₀ hT₂'_ne,
        prodIdem_union, coe_unoneD_prodIdem e₀ (hT₁'_ne.inl)]
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨eval (T₁' ∪ T₂'), Finset.mem_image.mpr ⟨T₁' ∪ T₂', Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.mem_powerset.mp hT₁')
          (Finset.mem_powerset.mp hT₂')), rfl⟩, ?_⟩)
    rw [← hprod_eq, ← h1, ← h2]
    rfl
  have hAe_elem : ∀ a ∈ A, a * e = e := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx
    by_cases hne : T.Nonempty
    · have hmul : (eval T * e₀ : IdemSub S) = e₀ := by
        apply WithOne.coe_injective
        rw [WithOne.coe_mul, coe_unoneD_prodIdem e₀ hne]
        refine prodIdem_mul_right_eq e₀ T fun y hy ↦ ?_
        obtain ⟨X, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hT hy)
        exact hp_mul X
      exact congrArg Subtype.val hmul
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simpa [eval, prodIdem] using hee
  have hAe : A * FinPowerSemigroup.singleton e = FinPowerSemigroup.singleton e := by
    refine FinPowerSemigroup.ext fun z ↦ ?_
    rw [FinPowerSemigroup.mem_mul, FinPowerSemigroup.mem_singleton_iff]
    exact ⟨fun ⟨a, ha, u, hu, hau⟩ ↦
        hau ▸ (FinPowerSemigroup.mem_singleton_iff.mp hu) ▸ hAe_elem a ha,
      fun hz ↦ ⟨e, heA_fin, e, FinPowerSemigroup.mem_singleton_iff.mpr rfl, hee.trans hz.symm⟩⟩
  refine ⟨A, hA_idem, heA_fin, hAA, Semigroup.mem_lLoc_const_iff.mpr ⟨heΓ, hAe, fun X hX hAX ↦ ?_⟩⟩
  by_contra hne
  obtain ⟨a_X, ha_X, hpa⟩ := hp_ne X hne
  have hpX_mem : (p X).1 ∈ A := by
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p X, Finset.mem_image.mpr
      ⟨{p X}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
        (Finset.mem_image.mpr ⟨X, hΓ_fin.mem_toFinset.mpr hX, rfl⟩)),
        by simp [eval, prodIdem]⟩, rfl⟩)
  have hprod_mem : (p X).1 * a_X ∈ FinPowerSemigroup.singleton e :=
    hAX ▸ FinPowerSemigroup.mem_mul.mpr ⟨(p X).1, hpX_mem, a_X, ha_X, rfl⟩
  exact hpa (FinPowerSemigroup.mem_singleton_iff.mp hprod_mem)

/-- `Finset` variant of `lem_finite_separation`: for every idempotent $e \in E(S)$ of an inverse
semigroup $S$ and every finite subfamily $\Gamma : \mathrm{Finset}\ (\mathcal{P}_{\mathrm{fin}}(S))$
containing $\{e\}$, there exists an idempotent finite subset $A \in \mathcal{P}_{\mathrm{fin}}(S)$
with $e \in A \subseteq E(S)$ such that $\{e\} \in \mathrm{l\text{-}Loc}(A, \Gamma)$. -/
theorem lem_finite_separation_finset {S : Type*} [InverseSemigroup S]
    {e : S} (he : e ∈ InverseSemigroup.idempotents S)
    {Γ : Finset (FinPowerSemigroup S)} (heΓ : FinPowerSemigroup.singleton e ∈ Γ) :
    ∃ A : FinPowerSemigroup S,
      (A : Set S) ⊆ InverseSemigroup.idempotents S ∧ e ∈ A ∧ A * A = A ∧
        FinPowerSemigroup.singleton e ∈
          Semigroup.lLoc A (fun _ ↦ (Γ : Set (FinPowerSemigroup S))) :=
  lem_finite_separation he Γ.finite_toSet heΓ

end FiniteSeparation

section FinitaryKobayashi

private lemma left_mul_singleton_eq_of_mem_image_singleton_idem
    {H K : Type*} [InverseSemigroup H] [Semigroup K]
    (Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K)
    {e : H} (he : e ∈ InverseSemigroup.idempotents H)
    {a : K} (ha : a ∈ Φ (FinPowerSemigroup.singleton e)) :
    Φ (FinPowerSemigroup.singleton e) * FinPowerSemigroup.singleton a =
      FinPowerSemigroup.singleton a := by
  classical
  set E : FinPowerSemigroup K := Φ (FinPowerSemigroup.singleton e)
  let X : K → FinPowerSemigroup H := fun x ↦ Φ.symm (FinPowerSemigroup.singleton x)
  have hΦX : ∀ x : K, Φ (X x) = FinPowerSemigroup.singleton x := fun x ↦ Φ.apply_symm_apply _
  let Fx : K → Finset (FinPowerSemigroup K) := fun x ↦
    ((X x).coe_finite.toFinset.powerset.filter Finset.Nonempty).image
      (fun U ↦ if hU : U.Nonempty then Φ ⟨(U : Set H), U.finite_toSet, hU⟩ else E)
  have hFx_iff : ∀ (x : K) (Z : FinPowerSemigroup K),
      Z ∈ Fx x ↔ ∃ Y : FinPowerSemigroup H, Y ≤ X x ∧ Φ Y = Z := by
    intro x Z; constructor
    · intro hZ
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hZ
      obtain ⟨hU_sub, hU_ne⟩ := Finset.mem_filter.mp hU
      split_ifs
      exact ⟨⟨(U : Set H), U.finite_toSet, hU_ne⟩,
        fun u hu ↦ (X x).coe_finite.mem_toFinset.mp (Finset.mem_powerset.mp hU_sub hu), rfl⟩
    · rintro ⟨Y, hYX, rfl⟩
      let U : Finset H := Y.coe_finite.toFinset
      have hU_ne : U.Nonempty := by
        obtain ⟨u, hu⟩ := Y.coe_nonempty
        exact ⟨u, Y.coe_finite.mem_toFinset.mpr hu⟩
      have hU_mem : U ∈ (X x).coe_finite.toFinset.powerset.filter Finset.Nonempty :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun u hu ↦
          (X x).coe_finite.mem_toFinset.mpr (hYX (Y.coe_finite.mem_toFinset.mp hu)), hU_ne⟩
      refine Finset.mem_image.mpr ⟨U, hU_mem, ?_⟩
      split_ifs
      congr 1
      exact FinPowerSemigroup.ext fun u ↦ Y.coe_finite.mem_toFinset
  let W_fin : Finset K :=
    E.coe_finite.toFinset.biUnion fun x ↦ (Fx x).biUnion fun Z ↦ Z.coe_finite.toFinset
  have hmemW_fin : ∀ x ∈ E, ∀ Y : FinPowerSemigroup H, Y ≤ X x → ∀ y ∈ Φ Y, y ∈ W_fin :=
    fun x hx Y hYX y hy ↦ Finset.mem_biUnion.mpr ⟨x, E.coe_finite.mem_toFinset.mpr hx,
      Finset.mem_biUnion.mpr ⟨Φ Y, (hFx_iff x _).mpr ⟨Y, hYX, rfl⟩,
        (Φ Y).coe_finite.mem_toFinset.mpr hy⟩⟩
  have haW : a ∈ W_fin := hmemW_fin a ha (X a) le_rfl a
    (by rw [hΦX a]; exact FinPowerSemigroup.mem_singleton_iff.mpr rfl)
  let W : FinPowerSemigroup K := ⟨(W_fin : Set K), W_fin.finite_toSet, ⟨a, haW⟩⟩
  have hsubW : ∀ x ∈ E, ∀ Y : FinPowerSemigroup H, Y ≤ X x → Φ Y ≤ W :=
    fun x hx Y hYX _ hy ↦ Finset.mem_coe.mpr (hmemW_fin x hx Y hYX _ hy)
  have hEW : E ≤ W := fun x hx ↦
    hsubW x hx (X x) le_rfl (by rw [hΦX x]; exact FinPowerSemigroup.mem_singleton_iff.mpr rfl)
  let Γ : Set (FinPowerSemigroup H) := {Y : FinPowerSemigroup H | Φ Y ≤ W}
  have hΓ_eq : Γ = Φ ⁻¹' (Subtype.val ⁻¹' (W : Set K).powerset) := by
    ext Y; simp only [Γ, Set.mem_ofPred_eq, Set.mem_preimage]; rfl
  have hΓ_fin : Γ.Finite := hΓ_eq ▸
    (W.coe_finite.powerset.preimage Subtype.coe_injective.injOn).preimage Φ.injective.injOn
  obtain ⟨A, -, heA, hAA, he_lLoc⟩ := lem_finite_separation he hΓ_fin hEW
  let D : Subsemigroup (PowerSemigroup K) := FinPowerSemigroup.subsemigroup K
  let ψ : FinPowerSemigroup K ≃* D := FinPowerSemigroup.mulEquivSubsemigroup
  let Θ : FinPowerSemigroup H ≃* D := Φ.trans ψ
  let B : D := Θ A
  let E_D : D := Θ (FinPowerSemigroup.singleton e)
  let W_P : PowerSemigroup K := FinPowerSemigroup.toPowerSemigroup W
  have hBB : B * B = B := by rw [← map_mul, hAA]
  let ω : D → Set D := fun Y ↦
    {Z : D | (Z : PowerSemigroup K) ≤ PowerSemigroup.union W_P (Y : PowerSemigroup K)}
  have hher : ∀ Y : D, PowerSemigroup.IsHereditary (Subtype.val '' ω Y) := by
    rintro Y _ U₂ ⟨Z₁, hZ₁, rfl⟩ hU₂
    exact ⟨⟨U₂, FinPowerSemigroup.isHereditary_subsemigroup K Z₁.2 hU₂⟩, hU₂.trans hZ₁, rfl⟩
  have hunion : ∀ Y : D, PowerSemigroup.IsUnionClosed (Subtype.val '' ω Y) := by
    rintro Y _ _ ⟨Z₁, hZ₁, rfl⟩ ⟨Z₂, hZ₂, rfl⟩
    exact ⟨⟨PowerSemigroup.union Z₁ Z₂,
      FinPowerSemigroup.isUnionClosed_subsemigroup K Z₁.2 Z₂.2⟩,
      PowerSemigroup.union_le hZ₁ hZ₂, rfl⟩
  have hrefl : ∀ Y : D, Y ∈ ω Y := fun Y ↦ PowerSemigroup.le_union_right W_P (Y : PowerSemigroup K)
  have hmono : ∀ ⦃Y₁ Y₂ : D⦄, (Y₁ : PowerSemigroup K) ≤ Y₂ → ω Y₁ ⊆ ω Y₂ := fun Y₁ Y₂ hY Z hZ ↦
    hZ.trans (PowerSemigroup.union_le (PowerSemigroup.le_union_left W_P _)
      (hY.trans (PowerSemigroup.le_union_right W_P _)))
  have hED_lLoc : E_D ∈ Semigroup.lLoc B ω := by
    have h1 := (MulEquiv.mem_lLoc_iff Θ).mpr he_lLoc
    refine Semigroup.mem_lLoc_of_subset ?_ (hrefl E_D) h1
    intro Z hZ
    have hunion_eq : PowerSemigroup.union W_P (E_D : PowerSemigroup K) = W_P :=
      le_antisymm (PowerSemigroup.union_le le_rfl hEW) (PowerSemigroup.le_union_left _ _)
    have hZW : (Z : PowerSemigroup K) ≤ W_P := hunion_eq ▸ hZ
    have hmemΓ : Θ.symm Z ∈ Γ := by
      change Φ (Φ.symm (ψ.symm Z)) ≤ W
      rw [Φ.apply_symm_apply]
      exact hZW
    exact ⟨Θ.symm Z, hmemΓ, Θ.apply_symm_apply Z⟩
  let sa : FinPowerSemigroup K := FinPowerSemigroup.singleton a
  let sa_D : D := ψ sa
  have hsa_le : (sa_D : PowerSemigroup K) ≤ (E_D : PowerSemigroup K) :=
    PowerSemigroup.singleton_le_of_mem ha
  have hsa_lLoc : sa_D ∈ Semigroup.lLoc B ω := by
    obtain ⟨Y, hY, hY_eq⟩ := PowerSemigroup.isHereditary_lLoc hher hunion hrefl hmono hBB
      ⟨E_D, hED_lLoc, rfl⟩ hsa_le
    exact Subtype.ext hY_eq ▸ hY
  let Δ_a : Set D := Θ '' {Y : FinPowerSemigroup H | Y ≤ X a}
  have hsa_Δ : sa_D ∈ Δ_a := ⟨X a, (le_rfl : X a ≤ X a), by simp [Θ, sa_D, sa, hΦX a]⟩
  have hΔ_sub : Δ_a ⊆ ω sa_D := by
    rintro _ ⟨Y, hYX, rfl⟩
    have hle : (Θ Y : PowerSemigroup K) ≤ W_P := hsubW a ha Y hYX
    exact hle.trans (PowerSemigroup.le_union_left W_P _)
  have hsa_lLoc_Δ : sa_D ∈ Semigroup.lLoc B (fun _ : D ↦ Δ_a) :=
    Semigroup.mem_lLoc_of_subset hΔ_sub hsa_Δ hsa_lLoc
  have hXa_lLoc : X a ∈ Semigroup.lLoc A (fun _ : FinPowerSemigroup H ↦
      {Y : FinPowerSemigroup H | Y ≤ X a}) := by
    have hsa_eq : Θ (X a) = sa_D := by simp [Θ, sa_D, sa, hΦX a]
    exact (MulEquiv.mem_lLoc_iff Θ).mp (hsa_eq ▸ hsa_lLoc_Δ)
  let D_H : Subsemigroup (PowerSemigroup H) := FinPowerSemigroup.subsemigroup H
  let ψ_H : FinPowerSemigroup H ≃* D_H := FinPowerSemigroup.mulEquivSubsemigroup
  let A_H : D_H := ψ_H A
  let Xa_H : D_H := ψ_H (X a)
  let θ_H : D_H → Set D_H := fun W' ↦
    {Z : D_H | (Z : PowerSemigroup H) ≤ (W' : PowerSemigroup H)}
  have hXa_H_lLoc : Xa_H ∈ Semigroup.lLoc A_H θ_H := by
    have h1 := (MulEquiv.mem_lLoc_iff ψ_H).mpr hXa_lLoc
    refine Semigroup.mem_lLoc_of_subset ?_ (le_rfl : (Xa_H : PowerSemigroup H) ≤ Xa_H) h1
    intro Z hZ
    have hmem : ψ_H.symm Z ≤ X a := hZ
    exact ⟨ψ_H.symm Z, hmem, ψ_H.apply_symm_apply Z⟩
  have hθ_H_her : ∀ W' : D_H, PowerSemigroup.IsHereditary (Subtype.val '' θ_H W') := by
    rintro W' _ U₂ ⟨Z₁, hZ₁, rfl⟩ hU₂
    exact ⟨⟨U₂, FinPowerSemigroup.isHereditary_subsemigroup H Z₁.2 hU₂⟩, hU₂.trans hZ₁, rfl⟩
  have hAA_H : A_H * A_H = A_H := by rw [← map_mul, hAA]
  have he_le_AH : PowerSemigroup.singleton e ≤ (A_H : PowerSemigroup H) :=
    PowerSemigroup.singleton_le_of_mem heA
  have hmul_P : PowerSemigroup.singleton e * (Xa_H : PowerSemigroup H) =
      (Xa_H : PowerSemigroup H) :=
    PowerSemigroup.mul_eq_self_of_mem_lLoc hθ_H_her hAA_H hXa_H_lLoc he_le_AH le_rfl
  have hmul_H : FinPowerSemigroup.singleton e * X a = X a := by
    apply FinPowerSemigroup.toPowerSemigroup_injective
    rw [map_mul]
    exact hmul_P
  calc E * FinPowerSemigroup.singleton a
      = Φ (FinPowerSemigroup.singleton e) * Φ (X a) := by rw [hΦX a]
    _ = Φ (FinPowerSemigroup.singleton e * X a) := (map_mul Φ _ _).symm
    _ = Φ (X a) := by rw [hmul_H]
    _ = FinPowerSemigroup.singleton a := hΦX a

private def opFinCongr {H K : Type*} [Semigroup H] [Semigroup K]
    (Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K) :
    FinPowerSemigroup Hᵐᵒᵖ ≃* FinPowerSemigroup Kᵐᵒᵖ where
  toFun X := FinPowerSemigroup.opMulEquiv.symm
    (MulOpposite.op (Φ (FinPowerSemigroup.opMulEquiv X).unop))
  invFun Y := FinPowerSemigroup.opMulEquiv.symm
    (MulOpposite.op (Φ.symm (FinPowerSemigroup.opMulEquiv Y).unop))
  left_inv X := by simp
  right_inv Y := by simp
  map_mul' X Y := by simp only [map_mul, MulOpposite.unop_mul, MulOpposite.op_mul]

private lemma right_mul_singleton_eq_of_mem_image_singleton_idem
    {H K : Type*} [InverseSemigroup H] [Semigroup K]
    (Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K)
    {e : H} (he : e ∈ InverseSemigroup.idempotents H)
    {a : K} (ha : a ∈ Φ (FinPowerSemigroup.singleton e)) :
    FinPowerSemigroup.singleton a * Φ (FinPowerSemigroup.singleton e) =
      FinPowerSemigroup.singleton a := by
  have ha_op :
      MulOpposite.op a ∈ opFinCongr Φ (FinPowerSemigroup.singleton (MulOpposite.op e)) := by
    rw [← FinPowerSemigroup.mem_unop_opMulEquiv]
    simpa [opFinCongr] using ha
  have h_op := left_mul_singleton_eq_of_mem_image_singleton_idem (opFinCongr Φ)
    (InverseSemigroup.mem_idempotents_op_iff.mpr he) ha_op
  have h_unop := congrArg (fun Z ↦ (FinPowerSemigroup.opMulEquiv Z).unop) h_op
  simpa [opFinCongr, map_mul, MulOpposite.unop_mul] using h_unop

private lemma exists_singleton_image_of_mem_idempotents
    {H K : Type*} [InverseSemigroup H] [Semigroup K]
    (Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K)
    {e : H} (he : e ∈ InverseSemigroup.idempotents H) :
    ∃ k : K, Φ (FinPowerSemigroup.singleton e) = FinPowerSemigroup.singleton k := by
  set E : FinPowerSemigroup K := Φ (FinPowerSemigroup.singleton e)
  obtain ⟨k, hk⟩ := E.coe_nonempty
  refine ⟨k, FinPowerSemigroup.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hEk : E * FinPowerSemigroup.singleton k = FinPowerSemigroup.singleton k :=
      left_mul_singleton_eq_of_mem_image_singleton_idem Φ he hk
    have hxE : FinPowerSemigroup.singleton x * E = FinPowerSemigroup.singleton x :=
      right_mul_singleton_eq_of_mem_image_singleton_idem Φ he hx
    have h1 : x * k = k := FinPowerSemigroup.mem_singleton_iff.mp
      (hEk ▸ FinPowerSemigroup.mem_mul.mpr ⟨x, hx, k, rfl, rfl⟩)
    have h2 : x * k = x := FinPowerSemigroup.mem_singleton_iff.mp
      (hxE ▸ FinPowerSemigroup.mem_mul.mpr ⟨x, rfl, k, hk, rfl⟩)
    exact FinPowerSemigroup.mem_singleton_iff.mpr (h2.symm.trans h1)
  · exact (FinPowerSemigroup.mem_singleton_iff.mp hx) ▸ hk

/-- **Finitary Kobayashi theorem for inverse semigroups**: every multiplicative isomorphism
$\Phi : \mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$ from an inverse
semigroup $H$ onto an arbitrary semigroup $K$ maps singletons to singletons via an injective
homomorphism $f : H \to_{\mathrm{n}*} K$. -/
theorem thm_finitary_kobayashi_theorem {H K : Type*} [InverseSemigroup H] [Semigroup K]
    (Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K) :
    ∃ f : H →ₙ* K, Function.Injective f ∧
      ∀ x : H, Φ (FinPowerSemigroup.singleton x) = FinPowerSemigroup.singleton (f x) := by
  have hsingle : ∀ x : H, PowerSemigroup.singleton x ∈ FinPowerSemigroup.subsemigroup H :=
    fun x ↦ Set.finite_singleton x
  let Ψ : FinPowerSemigroup.subsemigroup H →ₙ* PowerSemigroup K :=
    FinPowerSemigroup.toPowerSemigroup.comp
      (Φ.toMulHom.comp FinPowerSemigroup.mulEquivSubsemigroup.symm.toMulHom)
  have hΨ_singleton : ∀ x : H, Ψ ⟨PowerSemigroup.singleton x, hsingle x⟩ =
      FinPowerSemigroup.toPowerSemigroup (Φ (FinPowerSemigroup.singleton x)) := by
    intro x
    have hsub : FinPowerSemigroup.mulEquivSubsemigroup.symm
        ⟨PowerSemigroup.singleton x, hsingle x⟩ = FinPowerSemigroup.singleton x :=
      FinPowerSemigroup.ext fun _ ↦ Iff.rfl
    change FinPowerSemigroup.toPowerSemigroup (Φ (FinPowerSemigroup.mulEquivSubsemigroup.symm
      ⟨PowerSemigroup.singleton x, hsingle x⟩)) = _
    rw [hsub]
  have hidem : ∀ e ∈ InverseSemigroup.idempotents H,
      ∃ k : K, Ψ ⟨PowerSemigroup.singleton e, hsingle e⟩ = PowerSemigroup.singleton k := by
    intro e he
    obtain ⟨k, hk⟩ := exists_singleton_image_of_mem_idempotents Φ he
    refine ⟨k, ?_⟩
    rw [hΨ_singleton e, hk]
    rfl
  obtain ⟨f, hf_eq, hf_inj⟩ := Semigroup.exists_hom_singleton_of_isRegular
    (InverseSemigroup.isRegular H) hsingle Ψ hidem
  have hΨ_inj : Function.Injective Ψ :=
    FinPowerSemigroup.toPowerSemigroup_injective.comp
      (Φ.injective.comp FinPowerSemigroup.mulEquivSubsemigroup.symm.injective)
  refine ⟨f, hf_inj hΨ_inj, fun x ↦ FinPowerSemigroup.toPowerSemigroup_injective ?_⟩
  rw [← hΨ_singleton x, hf_eq x]
  rfl

/-- **Finitary Kobayashi rigidity for inverse semigroups**: every multiplicative isomorphism
$\Phi : \mathcal{P}_{\mathrm{fin}}(H) \simeq^* \mathcal{P}_{\mathrm{fin}}(K)$ between inverse
semigroups is induced by a multiplicative isomorphism $f : H \simeq^* K$ via
$\Phi(\{x\}) = \{f(x)\}$. -/
theorem cor_finitary_kobayashi_mulEquiv {H K : Type*} [InverseSemigroup H] [InverseSemigroup K]
    (Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K) :
    ∃ f : H ≃* K,
      ∀ x : H, Φ (FinPowerSemigroup.singleton x) = FinPowerSemigroup.singleton (f x) := by
  obtain ⟨f, hf_inj, hf_eq⟩ := thm_finitary_kobayashi_theorem Φ
  obtain ⟨g, _, hg_eq⟩ := thm_finitary_kobayashi_theorem Φ.symm
  have hf_bij : Function.Bijective f := ⟨hf_inj, fun y ↦ ⟨g y, by
    apply FinPowerSemigroup.singleton_inj.mp
    rw [← hf_eq (g y), ← hg_eq y, Φ.apply_symm_apply]⟩⟩
  exact ⟨{ toEquiv := Equiv.ofBijective f hf_bij, map_mul' := f.map_mul }, hf_eq⟩

/-- **Finitary Kobayashi singleton-bijection theorem for inverse semigroups**: if $H$ and $K$ are
inverse semigroups, then every isomorphism $\mathcal{P}_{\mathrm{fin}}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}}(K)$ maps the one-element subsets of $H$ bijectively onto the
one-element subsets of $K$. -/
theorem cor_finitary_kobayashi_for_inverse_semigroups
    {H K : Type*} [InverseSemigroup H] [InverseSemigroup K]
    (Φ : FinPowerSemigroup H ≃* FinPowerSemigroup K) :
    Set.BijOn Φ (Set.range FinPowerSemigroup.singleton)
      (Set.range FinPowerSemigroup.singleton) := by
  obtain ⟨f, hf⟩ := cor_finitary_kobayashi_mulEquiv Φ
  refine ⟨?_, fun _ _ _ _ h ↦ Φ.injective h, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨f x, (hf x).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨FinPowerSemigroup.singleton (f.symm y), ⟨f.symm y, rfl⟩,
      by rw [hf, f.apply_symm_apply]⟩

/-- **Finitary Tamura--Shafer theorem for inverse semigroups**: two inverse semigroups have
isomorphic finitary power semigroups if and only if they are isomorphic. -/
theorem cor_finitary_tamura_shafer_for_inverse_semigroups
    {H K : Type*} [InverseSemigroup H] [InverseSemigroup K] :
    Nonempty (FinPowerSemigroup H ≃* FinPowerSemigroup K) ↔ Nonempty (H ≃* K) :=
  ⟨fun ⟨Φ⟩ ↦ let ⟨f, _⟩ := cor_finitary_kobayashi_mulEquiv Φ; ⟨f⟩,
    fun ⟨f⟩ ↦ ⟨finAugmentation f⟩⟩

end FinitaryKobayashi

section BrandtNonVacuityWitness

/-- Explicit non-trivial automorphism of `Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)`
swapping indices `0, 1 : Fin 2` via `Equiv.swap (0 : Fin 2) 1` and inverting the group label. -/
def brandtFlip :
    Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2) ≃*
      Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2) where
  toFun
    | .zero => .zero
    | .mk i g j => .mk (Equiv.swap (0 : Fin 2) 1 i) g⁻¹ (Equiv.swap (0 : Fin 2) 1 j)
  invFun
    | .zero => .zero
    | .mk i g j => .mk (Equiv.swap (0 : Fin 2) 1 i) g⁻¹ (Equiv.swap (0 : Fin 2) 1 j)
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_mul' x y := by
    cases x with
    | zero =>
      simp only [← Semigroup.BrandtSemigroup.zero_def, Semigroup.BrandtSemigroup.zero_mul]
    | mk i g j =>
      cases y with
      | zero =>
        simp only [← Semigroup.BrandtSemigroup.zero_def, Semigroup.BrandtSemigroup.mul_zero]
      | mk k h l =>
        by_cases hjk : j = k
        · subst hjk
          rw [Semigroup.BrandtSemigroup.mk_mul_mk_same]
          change Semigroup.BrandtSemigroup.mk (Equiv.swap (0 : Fin 2) 1 i) (g * h)⁻¹
              (Equiv.swap (0 : Fin 2) 1 l) =
            Semigroup.BrandtSemigroup.mk (Equiv.swap (0 : Fin 2) 1 i) g⁻¹
              (Equiv.swap (0 : Fin 2) 1 j) *
            Semigroup.BrandtSemigroup.mk (Equiv.swap (0 : Fin 2) 1 j) h⁻¹
              (Equiv.swap (0 : Fin 2) 1 l)
          rw [Semigroup.BrandtSemigroup.mk_mul_mk_same, mul_inv]
        · have hswap : Equiv.swap (0 : Fin 2) 1 j ≠ Equiv.swap (0 : Fin 2) 1 k :=
            fun heq ↦ hjk ((Equiv.swap (0 : Fin 2) 1).injective heq)
          rw [Semigroup.BrandtSemigroup.mk_mul_mk_of_ne hjk]
          change Semigroup.BrandtSemigroup.zero =
            Semigroup.BrandtSemigroup.mk (Equiv.swap (0 : Fin 2) 1 i) g⁻¹
              (Equiv.swap (0 : Fin 2) 1 j) *
            Semigroup.BrandtSemigroup.mk (Equiv.swap (0 : Fin 2) 1 k) h⁻¹
              (Equiv.swap (0 : Fin 2) 1 l)
          rw [Semigroup.BrandtSemigroup.mk_mul_mk_of_ne hswap, Semigroup.BrandtSemigroup.zero_def]

@[simp, grind =] lemma brandtFlip_symm : brandtFlip.symm = brandtFlip := rfl

@[simp, grind =] lemma brandtFlip_zero : brandtFlip 0 = 0 := rfl

@[simp, grind =] lemma brandtFlip_mk (i : Fin 2) (g : Multiplicative ℤ) (j : Fin 2) :
    brandtFlip (Semigroup.BrandtSemigroup.mk i g j) =
      Semigroup.BrandtSemigroup.mk (Equiv.swap (0 : Fin 2) 1 i) g⁻¹
        (Equiv.swap (0 : Fin 2) 1 j) :=
  rfl

@[simp, grind =] lemma brandtFlip_idem_zero :
    brandtFlip (Semigroup.BrandtSemigroup.idem 0) =
      (Semigroup.BrandtSemigroup.idem 1 :
        Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)) := by
  simp [Semigroup.BrandtSemigroup.idem_def]

/-- `brandtFlip` is a non-trivial automorphism of
`Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)`. -/
theorem brandtFlip_ne_refl :
    brandtFlip ≠ MulEquiv.refl (Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)) := by
  intro h
  have h01 : (Semigroup.BrandtSemigroup.idem 0 :
      Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)) =
      Semigroup.BrandtSemigroup.idem 1 := by
    simpa [brandtFlip_idem_zero] using
      (DFunLike.congr_fun h (Semigroup.BrandtSemigroup.idem 0)).symm
  rw [Semigroup.BrandtSemigroup.idem_inj] at h01
  exact absurd h01 (by decide)

/-- Intended-domain witness confirming that `Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)`
is not a Clifford inverse semigroup. -/
theorem brandtIntFin2_non_clifford :
    ∃ x : Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2), x * star x ≠ star x * x :=
  Semigroup.BrandtSemigroup.exists_mul_star_ne_star_mul

/-- Intended-domain witness on `Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)` for the
large power semigroup automorphism `augmentation brandtFlip`. -/
theorem brandtIntFin2_kobayashi_witness :
    let S := Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)
    let Φ : PowerSemigroup S ≃* PowerSemigroup S := augmentation brandtFlip
    Set.BijOn Φ (Set.range PowerSemigroup.singleton) (Set.range PowerSemigroup.singleton) ∧
      ∃ g : S ≃* S,
        (∀ x : S, Φ (PowerSemigroup.singleton x) = PowerSemigroup.singleton (g x)) ∧
        g (Semigroup.BrandtSemigroup.idem 0) = Semigroup.BrandtSemigroup.idem 1 ∧
        Semigroup.BrandtSemigroup.idem (G := Multiplicative ℤ) (0 : Fin 2) ≠
          Semigroup.BrandtSemigroup.idem 1 := by
  dsimp only
  refine ⟨⟨?_, fun _ _ _ _ h ↦ (augmentation brandtFlip).injective h, ?_⟩,
    brandtFlip, fun x ↦ augmentation_singleton brandtFlip x, brandtFlip_idem_zero, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨brandtFlip x, (augmentation_singleton brandtFlip x).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨PowerSemigroup.singleton (brandtFlip.symm y), ⟨brandtFlip.symm y, rfl⟩,
      by rw [augmentation_singleton, brandtFlip.apply_symm_apply]⟩
  · rw [ne_eq, Semigroup.BrandtSemigroup.idem_inj]
    decide

/-- Intended-domain witness on `Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)` exercising
finitary Kobayashi rigidity on `finAugmentation brandtFlip`. -/
theorem brandtIntFin2_finitary_kobayashi_witness :
    let S := Semigroup.BrandtSemigroup (Multiplicative ℤ) (Fin 2)
    let Φ_fin : FinPowerSemigroup S ≃* FinPowerSemigroup S := finAugmentation brandtFlip
    Set.BijOn Φ_fin (Set.range FinPowerSemigroup.singleton)
        (Set.range FinPowerSemigroup.singleton) ∧
      ∃ f : S ≃* S,
        (∀ x : S, Φ_fin (FinPowerSemigroup.singleton x) = FinPowerSemigroup.singleton (f x)) ∧
        f (Semigroup.BrandtSemigroup.idem 0) = Semigroup.BrandtSemigroup.idem 1 := by
  dsimp only
  exact ⟨cor_finitary_kobayashi_for_inverse_semigroups (finAugmentation brandtFlip),
    brandtFlip, fun x ↦ finAugmentation_singleton brandtFlip x, brandtFlip_idem_zero⟩

end BrandtNonVacuityWitness

end Papers.arxiv_2610_29525
