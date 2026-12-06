module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Wenhua Zhao, "An affirmative
   answer to a question on connectivity of p-subgroup posets with irreducible characters",
   arXiv:2602.13354v1, https://arxiv.org/abs/2602.13354. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.CharacterTable.Center
public import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
public import Papers.arxiv_2602_13354.CharacterBridge
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Induction.Mackey.Intertwining
import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Frobenius Reciprocity, Mackey Lower Bound, and Central Restriction

This module develops the Mackey double-coset lower bound and central restriction properties
used in `arXiv:2602.13354v1`:

* `charInner_indFDRep_eq_res`: Frobenius reciprocity `[Ind_S^G A, B]_G = [A, Res_S^G B]_S` for
  `charInner`.
* `charInner_res_ind_ne_zero_of_charInner_inf_ne_zero`: unified Mackey lower-bound bridge showing
  that if $[\alpha_{H \cap K}, \beta_{H \cap K}] \ne 0$, then $[(\alpha^G)_K, \beta] \ne 0$.
* `existsUnique_constituent_of_le_center`: Schur's lemma restriction of an irreducible character
  to a subgroup contained in $Z(G)$ has a unique irreducible constituent.
* `card_irreducibleCharacters_eq_card_of_isMulCommutative`: for any finite commutative group $A$,
  $|\mathrm{Irr}(A)| = |A|$.

## Source correspondence

* Frobenius reciprocity (Isaacs, Lemma 5.2), Mackey formula (Isaacs, Problem 5.6), and central
  restriction in `An_affirmative_answer.tex`
  (Section 2, Theorems 2.1 at lines 272–289, 2.2 at lines 297–341, and 2.3 at lines 349–407).
-/

public section

namespace Papers.arxiv_2602_13354

open CategoryTheory TauCeti

universe u

section MackeyBridge

variable {G : Type u} [Group G]

/-- Character class-function equality for restricting a representation along `mackeyToH`. -/
private theorem ofFDRep_res_mackeyToH_poly (s : G) (H K : Subgroup G) (B : FDRep ℂ K) :
    ClassFunction.ofFDRep (resFDRepHom (TauCeti.mackeyToH s K H) B) =
      TauCeti.mackeyClassFunction s K H (ClassFunction.ofFDRep B) := by
  refine Subtype.ext (funext fun y ↦ ?_)
  rw [ClassFunction.ofFDRep_apply, TauCeti.mackeyClassFunction_coe,
    TauCeti.mackeyClassFun_apply, ClassFunction.ofFDRep_apply,
    character_resFDRepHom, Function.comp_apply]

/-- The identity double-coset term in Mackey's formula for class functions equals the pairing over
`H ⊓ K` of the restrictions. Generalized over an arbitrary representative `s` of `H * 1 * K` so
that `DoubleCoset.out` is never unfolded during elaboration. -/
private theorem mackey_identity_term_eq {H K : Subgroup G} {s : G}
    (hs : DoubleCoset.mk H K s = DoubleCoset.mk H K (1 : G))
    [Fintype ↥((TauCeti.mackeySubgroup s K H).subgroupOf H)]
    [Fintype ↥(H ⊓ K)]
    (f : ClassFunction ℂ H) (h : ClassFunction ℂ K) :
    ClassFunction.characterPairing
        (TauCeti.mackeyClassFunction s K H h)
        (ClassFunction.comap ((TauCeti.mackeySubgroup s K H).subgroupOf H).subtype f) =
      ClassFunction.characterPairing
        (ClassFunction.comap (Subgroup.inclusion inf_le_right) h)
        (ClassFunction.comap (Subgroup.inclusion inf_le_left) f) := by
  obtain ⟨h₀, hh₀, k₀, hk₀, hmul⟩ :=
    (TauCeti.doubleCosetMk_eq_mk_one_iff H K s).mp hs
  let φ : ↥(H ⊓ K) ≃* ↥((TauCeti.mackeySubgroup s K H).subgroupOf H) :=
    { toFun := fun y ↦
        ⟨⟨h₀ * (y : G) * h₀⁻¹, H.mul_mem (H.mul_mem hh₀ y.2.1) (H.inv_mem hh₀)⟩, by
          rw [Subgroup.mem_subgroupOf, TauCeti.mem_mackeySubgroup_iff]
          refine ⟨H.mul_mem (H.mul_mem hh₀ y.2.1) (H.inv_mem hh₀), ?_⟩
          have hconj : s⁻¹ * (h₀ * (y : G) * h₀⁻¹) * s = k₀⁻¹ * (y : G) * k₀ := by
            rw [← hmul]
            group
          rw [hconj]
          exact K.mul_mem (K.mul_mem (K.inv_mem hk₀) y.2.2) hk₀⟩
      invFun := fun z ↦
        ⟨h₀⁻¹ * ((z : H) : G) * h₀,
          H.mul_mem (H.mul_mem (H.inv_mem hh₀) z.1.2) hh₀, by
          have hz := (TauCeti.mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp z.2)).2
          set x : G := ((z : H) : G)
          have hconj : k₀ * (s⁻¹ * x * s) * k₀⁻¹ = h₀⁻¹ * x * h₀ := by
            rw [← hmul]
            group
          rw [← hconj]
          exact K.mul_mem (K.mul_mem hk₀ hz) (K.inv_mem hk₀)⟩
      left_inv := fun y ↦ by ext; simp [mul_assoc]
      right_inv := fun z ↦ by ext; simp [mul_assoc]
      map_mul' := fun y₁ y₂ ↦ by ext; simp [mul_assoc] }
  have hcard : Nat.card ↥((TauCeti.mackeySubgroup s K H).subgroupOf H) =
      Nat.card ↥(H ⊓ K) := (Nat.card_congr φ.toEquiv).symm
  rw [ClassFunction.characterPairing_apply, ClassFunction.characterPairing_apply]
  change (Nat.card ↥((TauCeti.mackeySubgroup s K H).subgroupOf H) : ℂ)⁻¹ * _ = _
  rw [hcard]
  congr 1
  refine (Fintype.sum_equiv φ.toEquiv _ _ fun y ↦ ?_).symm
  have h1 : (TauCeti.mackeyClassFunction s K H h).1 (φ y) =
      (ClassFunction.comap (Subgroup.inclusion inf_le_right) h).1 y := by
    rw [TauCeti.mackeyClassFunction_coe, TauCeti.mackeyClassFun_apply, ClassFunction.comap_apply]
    have hm : TauCeti.mackeyToH s K H (φ y) =
        ⟨k₀, hk₀⟩⁻¹ * Subgroup.inclusion inf_le_right y * (⟨k₀, hk₀⟩⁻¹)⁻¹ := by
      ext
      simp only [TauCeti.coe_mackeyToH_apply, Subgroup.coe_mul, InvMemClass.coe_inv, inv_inv,
        Subgroup.coe_inclusion, φ, MulEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [← hmul]
      group
    rw [hm]
    exact ClassFunction.mem_iff.mp h.2 _ _
  have h2 : (ClassFunction.comap ((TauCeti.mackeySubgroup s K H).subgroupOf H).subtype f).1
        (φ y)⁻¹ =
      (ClassFunction.comap (Subgroup.inclusion inf_le_left) f).1 y⁻¹ := by
    rw [ClassFunction.comap_apply, ClassFunction.comap_apply, ← map_inv φ]
    have hm : ((TauCeti.mackeySubgroup s K H).subgroupOf H).subtype (φ y⁻¹) =
        ⟨h₀, hh₀⟩ * Subgroup.inclusion inf_le_left y⁻¹ * ⟨h₀, hh₀⟩⁻¹ := by
      ext
      simp [φ]
    rw [hm]
    exact ClassFunction.mem_iff.mp f.2 _ _
  exact congrArg₂ (· * ·) h1.symm h2.symm

variable [Finite G]

/-- Frobenius reciprocity for `charInner`: `[Ind_S^G A, B]_G = [A, Res_S^G B]_S`. -/
theorem charInner_indFDRep_eq_res (S : Subgroup G) (A : FDRep ℂ S) (B : FDRep ℂ G) :
    charInner (TauCeti.indFDRep A).character B.character =
      charInner A.character (B.character ∘ S.subtype) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hG : IsUnit (Nat.card G : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hindA : (ClassFunction.ofFDRep (TauCeti.indFDRep A)).1 = (TauCeti.indFDRep A).character :=
    funext (ClassFunction.ofFDRep_apply _)
  have hB : (ClassFunction.ofFDRep B).1 = B.character := funext (ClassFunction.ofFDRep_apply _)
  have hA : (ClassFunction.ofFDRep A).1 = A.character := funext (ClassFunction.ofFDRep_apply _)
  have hresB : (ClassFunction.ofFDRep (Subgroup.resFDRep S B)).1 = B.character ∘ S.subtype := by
    ext s
    rw [ClassFunction.ofFDRep_apply]
    rfl
  have hconjB : ∀ g : G, starRingEnd ℂ ((ClassFunction.ofFDRep B).1 g) =
      (ClassFunction.ofFDRep B).1 g⁻¹ := fun g ↦ by
    rw [hB]
    exact TauCeti.conj_apply_of_mem_virtualCharacters (TauCeti.character_mem_virtualCharacters B) g
  have hconjRes : ∀ s : S, starRingEnd ℂ ((ClassFunction.ofFDRep (Subgroup.resFDRep S B)).1 s) =
      (ClassFunction.ofFDRep (Subgroup.resFDRep S B)).1 s⁻¹ := fun s ↦ by
    rw [hresB]
    exact TauCeti.conj_apply_of_mem_virtualCharacters
      (TauCeti.character_mem_virtualCharacters (Subgroup.resFDRep S B)) s
  have hfrob := TauCeti.characterPairing_indFDRep hG A B
  conv_lhs => rw [← hindA, ← hB]
  rw [charInner_eq_characterPairing _ _ hconjB, hfrob,
    ← charInner_eq_characterPairing _ _ hconjRes, hA, hresB]

/-- **Unified Mackey lower-bound bridge**: if `[\alpha_{H \cap K}, \beta_{H \cap K}] \ne 0` for
characters `α = A.character` of `H` and `β = B.character` of `K`, then
`[(Ind_H^G A)_K, B]_K \ne 0`. -/
theorem charInner_res_ind_ne_zero_of_charInner_inf_ne_zero {H K : Subgroup G}
    (A : FDRep ℂ H) (B : FDRep ℂ K)
    (hinf : charInner (A.character ∘ Subgroup.inclusion inf_le_left)
      (B.character ∘ Subgroup.inclusion inf_le_right) ≠ 0) :
    charInner ((TauCeti.indFDRep A).character ∘ K.subtype) B.character ≠ 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (DoubleCoset.Quotient (H : Set G) (K : Set G)) := Fintype.ofFinite _
  have hG : IsUnit (Nat.card G : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let f : ClassFunction ℂ H := ClassFunction.ofFDRep A
  let h : ClassFunction ℂ K := ClassFunction.ofFDRep B
  have hf : f.1 = A.character := funext (ClassFunction.ofFDRep_apply A)
  have hh : h.1 = B.character := funext (ClassFunction.ofFDRep_apply B)
  have hres_ind :
      charInner ((TauCeti.indFDRep A).character ∘ K.subtype) B.character =
        ClassFunction.characterPairing (Subgroup.indClassFunction H f)
          (Subgroup.indClassFunction K h) := by
    have hconjB : ∀ k : K, starRingEnd ℂ (h.1 k) = h.1 k⁻¹ := fun k ↦ by
      rw [hh]
      exact TauCeti.conj_apply_of_mem_virtualCharacters
        (TauCeti.character_mem_virtualCharacters B) k
    have hlhs : (TauCeti.indFDRep A).character ∘ K.subtype =
        (ClassFunction.comap K.subtype (ClassFunction.ofFDRep (TauCeti.indFDRep A))).1 := by
      ext k
      rw [ClassFunction.comap_apply, Function.comp_apply, ClassFunction.ofFDRep_apply]
    rw [hlhs, ← hh, charInner_eq_characterPairing _ _ hconjB, Subgroup.indClassFunction_ofFDRep,
      ClassFunction.characterPairing_symm, ← TauCeti.characterPairing_ind hG h,
      ClassFunction.characterPairing_symm]
  rw [hres_ind, TauCeti.characterPairing_ind_ind_mackey hG f h]
  let A_D (D : DoubleCoset.Quotient (H : Set G) (K : Set G)) :=
    resFDRepHom ((TauCeti.mackeySubgroup D.out K H).subgroupOf H).subtype A
  let B_D (D : DoubleCoset.Quotient (H : Set G) (K : Set G)) :=
    resFDRepHom (TauCeti.mackeyToH D.out K H) B
  let n : DoubleCoset.Quotient (H : Set G) (K : Set G) → ℕ :=
    fun D ↦ Module.finrank ℂ (A_D D ⟶ B_D D)
  have hterm (D : DoubleCoset.Quotient (H : Set G) (K : Set G)) :
      ClassFunction.characterPairing (TauCeti.mackeyClassFunction D.out K H h)
        (ClassFunction.comap ((TauCeti.mackeySubgroup D.out K H).subgroupOf H).subtype f) =
        (n D : ℂ) := by
    let _ : Invertible (Nat.card ↥((TauCeti.mackeySubgroup D.out K H).subgroupOf H) : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have h1 : TauCeti.mackeyClassFunction D.out K H h = ClassFunction.ofFDRep (B_D D) :=
      (ofFDRep_res_mackeyToH_poly D.out H K B).symm
    have h2 : ClassFunction.comap ((TauCeti.mackeySubgroup D.out K H).subgroupOf H).subtype f =
        ClassFunction.ofFDRep (A_D D) := by
      refine Subtype.ext (funext fun y ↦ ?_)
      rw [ClassFunction.comap_apply, hf, ClassFunction.ofFDRep_apply,
        character_resFDRepHom, Function.comp_apply]
    rw [h1, h2, ClassFunction.characterPairing_ofFDRep_eq_finrank]
  let D₀ : DoubleCoset.Quotient (H : Set G) (K : Set G) := DoubleCoset.mk H K 1
  have hD₀_ne : (n D₀ : ℂ) ≠ 0 := by
    rw [← hterm D₀, mackey_identity_term_eq (DoubleCoset.out_eq' D₀) f h]
    have hconjA : ∀ y : ↥(H ⊓ K),
        starRingEnd ℂ ((ClassFunction.comap (Subgroup.inclusion inf_le_left) f).1 y) =
          (ClassFunction.comap (Subgroup.inclusion inf_le_left) f).1 y⁻¹ := fun y ↦ by
      rw [ClassFunction.comap_apply, ClassFunction.comap_apply, hf]
      have hres : A.character ∘ Subgroup.inclusion (inf_le_left : H ⊓ K ≤ H) =
          (resFDRepHom (Subgroup.inclusion (inf_le_left : H ⊓ K ≤ H)) A).character :=
        (character_resFDRepHom _ _).symm
      rw [← Function.comp_apply (f := A.character) (g := Subgroup.inclusion _),
        ← Function.comp_apply (f := A.character) (g := Subgroup.inclusion _), hres]
      exact TauCeti.conj_apply_of_mem_virtualCharacters
        (TauCeti.character_mem_virtualCharacters
          (resFDRepHom (Subgroup.inclusion (inf_le_left : H ⊓ K ≤ H)) A)) y
    rw [← charInner_eq_characterPairing _ _ hconjA]
    have hA_coe : (ClassFunction.comap (Subgroup.inclusion (inf_le_left : H ⊓ K ≤ H)) f).1 =
        A.character ∘ Subgroup.inclusion (inf_le_left : H ⊓ K ≤ H) := by
      ext y; simp [ClassFunction.comap_apply, hf]
    have hB_coe : (ClassFunction.comap (Subgroup.inclusion (inf_le_right : H ⊓ K ≤ K)) h).1 =
        B.character ∘ Subgroup.inclusion (inf_le_right : H ⊓ K ≤ K) := by
      ext y; simp [ClassFunction.comap_apply, hh]
    rw [hA_coe, hB_coe]
    exact charInner_ne_zero_symm.mp hinf
  have hn₀_pos : 0 < n D₀ := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hD₀_ne)
  have hsum_eq :
      (∑ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
        ClassFunction.characterPairing (TauCeti.mackeyClassFunction D.out K H h)
          (ClassFunction.comap ((TauCeti.mackeySubgroup D.out K H).subgroupOf H).subtype f)) =
        ((∑ D : DoubleCoset.Quotient (H : Set G) (K : Set G), n D : ℕ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun D _ ↦ hterm D
  rw [hsum_eq, ne_eq, Nat.cast_eq_zero]
  have hsum_pos : 0 < ∑ D : DoubleCoset.Quotient (H : Set G) (K : Set G), n D :=
    lt_of_lt_of_le hn₀_pos
      (Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ D₀))
  exact hsum_pos.ne'

end MackeyBridge

section CentralRestrictionAndAbelian

variable {G : Type u} [Group G] [Finite G]

/-- Schur's lemma restriction property: if `K ≤ H ≤ G` and `K ≤ Z(G)`, then the restriction of any
irreducible character `α ∈ Irr(H)` to `K` has a unique irreducible constituent `β ∈ Irr(K)`. -/
theorem existsUnique_constituent_of_le_center {K H : Subgroup G} (hKH : K ≤ H)
    (hKZ : K ≤ Subgroup.center G) {α : ↥H → ℂ}
    (hα : α ∈ TauCeti.irreducibleCharacters ℂ ↥H) :
    ∃! β : ↥K → ℂ, β ∈ TauCeti.irreducibleCharacters ℂ ↥K ∧
      charInner (α ∘ Subgroup.inclusion hKH) β ≠ 0 := by
  obtain ⟨V, hV, rfl⟩ := exists_simple_fdRep_of_mem_irr hα
  let ρ : Representation ℂ ↥H V.V := V.ρ
  have hV_irr : ρ.IsIrreducible := (FDRep.simple_iff_isIrreducible V).mp hV
  let _ := hV_irr
  let _ : Nontrivial V.V := hV_irr.nontrivial
  have hcenter : Subgroup.center ↥H ≤ ρ.scalarCenter :=
    Representation.center_le_scalarCenter ρ
  have hK_center : ∀ k : ↥K, Subgroup.inclusion hKH k ∈ Subgroup.center ↥H := by
    intro k
    rw [Subgroup.mem_center_iff]
    intro h
    ext
    exact Subgroup.mem_center_iff.mp (hKZ k.2) (h : G)
  let lam : ↥K →* ℂˣ :=
    { toFun := fun k ↦
        ρ.scalarCenterHom ⟨Subgroup.inclusion hKH k, hcenter (hK_center k)⟩
      map_one' := by
        have h1 : (⟨Subgroup.inclusion hKH 1, hcenter (hK_center 1)⟩ : ρ.scalarCenter) = 1 := by
          ext; simp
        change ρ.scalarCenterHom ⟨Subgroup.inclusion hKH 1, hcenter (hK_center 1)⟩ = 1
        rw [h1, map_one]
      map_mul' := fun k₁ k₂ ↦ by
        have hm : (⟨Subgroup.inclusion hKH (k₁ * k₂), hcenter (hK_center (k₁ * k₂))⟩ :
            ρ.scalarCenter) =
            ⟨Subgroup.inclusion hKH k₁, hcenter (hK_center k₁)⟩ *
            ⟨Subgroup.inclusion hKH k₂, hcenter (hK_center k₂)⟩ := by
          ext; simp
        change ρ.scalarCenterHom ⟨Subgroup.inclusion hKH (k₁ * k₂), hcenter (hK_center _)⟩ =
          ρ.scalarCenterHom ⟨Subgroup.inclusion hKH k₁, hcenter (hK_center k₁)⟩ *
          ρ.scalarCenterHom ⟨Subgroup.inclusion hKH k₂, hcenter (hK_center k₂)⟩
        rw [hm, map_mul] }
  let d : ℕ := Module.finrank ℂ V
  have hd_pos : 0 < d := finrank_pos_of_simple V
  let β : ↥K → ℂ := fun k ↦ (lam k : ℂ)
  have hβ_char : (FDRep.ofLinearCharacter lam).character = β := by
    ext k
    exact FDRep.char_ofLinearCharacter lam k
  have hβ_irr : β ∈ TauCeti.irreducibleCharacters ℂ ↥K := by
    rw [← hβ_char]
    exact FDRep.character_mem_irreducibleCharacters (FDRep.ofLinearCharacter lam)
  have hres_eq : V.character ∘ Subgroup.inclusion hKH = d • β := by
    ext k
    have hact := Representation.char_apply_of_mem_scalarCenter ρ
      ⟨Subgroup.inclusion hKH k, hcenter (hK_center k)⟩
    have hl : (lam k : ℂ) =
        (ρ.scalarCenterHom ⟨Subgroup.inclusion hKH k, hcenter (hK_center k)⟩ : ℂ) := rfl
    change V.character (Subgroup.inclusion hKH k) = (d • β) k
    rw [← FDRep.character_ρ V, Pi.smul_apply, nsmul_eq_mul, show β k = (lam k : ℂ) from rfl, hl]
    exact hact
  refine ⟨β, ⟨hβ_irr, ?_⟩, fun γ ⟨hγ_irr, hγ_ne⟩ ↦ ?_⟩
  · rw [hres_eq, charInner_nsmul_left, charInner_irr_self hβ_irr, mul_one, ne_eq,
      Nat.cast_eq_zero]
    exact hd_pos.ne'
  · rw [hres_eq, charInner_nsmul_left] at hγ_ne
    by_contra hne
    rw [charInner_irr_eq_zero hβ_irr hγ_irr (Ne.symm hne), mul_zero] at hγ_ne
    exact hγ_ne rfl

/-- For any finite commutative group `A`, $|\mathrm{Irr}(A)| = |A|$. -/
theorem card_irreducibleCharacters_eq_card_of_isMulCommutative
    {A : Type*} [Group A] [Finite A] [IsMulCommutative A] :
    Nat.card (TauCeti.irreducibleCharacters ℂ A) = Nat.card A := by
  let _ : Invertible (Nat.card A : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [TauCeti.card_irreducibleCharacters ℂ A,
    ← (TauCeti.isMulCommutative_iff_card_conjClasses_eq_card (k := ℂ) (G := A)).mp ‹_›]

end CentralRestrictionAndAbelian

end Papers.arxiv_2602_13354
