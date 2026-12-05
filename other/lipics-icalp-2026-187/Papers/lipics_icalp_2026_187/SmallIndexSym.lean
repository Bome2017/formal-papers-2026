module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago ${ }^{\text {® }}$, "Optimal
   Lower Bounds for Symmetric Modular Circuits", lipics-icalp-2026-187, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.187. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.lipics_icalp_2026_187.GroupSupports
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.NormNum
import Papers.lipics_icalp_2026_187.SmallIndexArith
import Papers.lipics_icalp_2026_187.SmallIndexCycles
import Papers.lipics_icalp_2026_187.SmallIndexPrimitive
import TauCeti.GroupTheory.Perm.Recognition

/-!
# Dixon–Mortimer Theorem 5.2B for Symmetric Groups

Proves that any subgroup `H ≤ Equiv.Perm α` (`|α| > 8`) of index `< |α|.choose k` (`1 ≤ k`,
`4 * k ≤ |α|`) stabilizes some subset `S` of size `< k` setwise and contains the alternating group
on `α \ S` (i.e., `pointwiseStab S ⊓ alternatingGroup α ≤ H ≤ setwiseStab S`).
-/

namespace Papers.lipics_icalp_2026_187

open scoped Pointwise

public section

section SetwiseIndex

private lemma index_setwiseStab {α : Type*} [Fintype α] (S : Finset α) :
    (setwiseStab S).index = (Fintype.card α).choose S.card := by
  classical
  let T := { A : Finset α // A.card = S.card }
  let instMA : MulAction (Equiv.Perm α) T :=
    { smul := fun π A => ⟨A.1.image π, by rw [Finset.card_image_of_injective _ π.injective, A.2]⟩
      one_smul := fun A => Subtype.ext (by
        change A.1.image (1 : Equiv.Perm α) = A.1
        ext x; simp)
      mul_smul := fun π₁ π₂ A => Subtype.ext (by
        change A.1.image (π₁ * π₂) = (A.1.image π₂).image π₁
        ext x; simp [Finset.mem_image]) }
  have htrans : MulAction.IsPretransitive (Equiv.Perm α) T := by
    refine ⟨fun A B => ?_⟩
    have hcomp : A.1ᶜ.card = B.1ᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, A.2, B.2]
    let e₁ : ↥A.1 ≃ ↥B.1 := Fintype.equivOfCardEq (by simp [A.2, B.2])
    let e₂ : { x : α // x ∈ A.1ᶜ } ≃ { x : α // x ∈ B.1ᶜ } :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcomp)
    let f : α → α := fun x =>
      if h : x ∈ A.1 then (e₁ ⟨x, h⟩).1 else (e₂ ⟨x, Finset.mem_compl.2 h⟩).1
    let g : α → α := fun y =>
      if h : y ∈ B.1 then (e₁.symm ⟨y, h⟩).1 else (e₂.symm ⟨y, Finset.mem_compl.2 h⟩).1
    have hfg : Function.LeftInverse g f := by
      intro x
      dsimp only [f, g]
      by_cases hx : x ∈ A.1
      · have hy : (e₁ ⟨x, hx⟩).1 ∈ B.1 := (e₁ ⟨x, hx⟩).2
        simp only [hx, hy, ↓reduceDIte]
        exact congrArg Subtype.val (e₁.symm_apply_apply ⟨x, hx⟩)
      · have hy : (e₂ ⟨x, Finset.mem_compl.2 hx⟩).1 ∉ B.1 :=
          Finset.mem_compl.1 (e₂ ⟨x, Finset.mem_compl.2 hx⟩).2
        simp only [hx, hy, ↓reduceDIte]
        have hmem : (e₂ ⟨x, Finset.mem_compl.2 hx⟩).1 ∈ B.1ᶜ :=
          Finset.mem_compl.2 hy
        have h1 : (⟨(e₂ ⟨x, Finset.mem_compl.2 hx⟩).1, hmem⟩ : { y // y ∈ B.1ᶜ }) =
            e₂ ⟨x, Finset.mem_compl.2 hx⟩ := rfl
        rw [h1, e₂.symm_apply_apply]
    have hgf : Function.RightInverse g f := by
      intro y
      dsimp only [f, g]
      by_cases hy : y ∈ B.1
      · have hx : (e₁.symm ⟨y, hy⟩).1 ∈ A.1 := (e₁.symm ⟨y, hy⟩).2
        simp only [hy, hx, ↓reduceDIte]
        exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
      · have hx : (e₂.symm ⟨y, Finset.mem_compl.2 hy⟩).1 ∉ A.1 :=
          Finset.mem_compl.1 (e₂.symm ⟨y, Finset.mem_compl.2 hy⟩).2
        simp only [hy, hx, ↓reduceDIte]
        have hmem : (e₂.symm ⟨y, Finset.mem_compl.2 hy⟩).1 ∈ A.1ᶜ :=
          Finset.mem_compl.2 hx
        have h1 : (⟨(e₂.symm ⟨y, Finset.mem_compl.2 hy⟩).1, hmem⟩ : { x // x ∈ A.1ᶜ }) =
            e₂.symm ⟨y, Finset.mem_compl.2 hy⟩ := rfl
        rw [h1, e₂.apply_symm_apply]
    refine ⟨⟨f, g, hfg, hgf⟩, Subtype.ext ?_⟩
    change A.1.image (⟨f, g, hfg, hgf⟩ : Equiv.Perm α) = B.1
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change f x ∈ B.1
      dsimp only [f]
      simp only [hx, ↓reduceDIte]
      exact (e₁ ⟨x, hx⟩).2
    · intro hy
      refine ⟨(e₁.symm ⟨y, hy⟩).1, (e₁.symm ⟨y, hy⟩).2, ?_⟩
      change f (e₁.symm ⟨y, hy⟩).1 = y
      dsimp only [f]
      have hx := (e₁.symm ⟨y, hy⟩).2
      simp only [hx, ↓reduceDIte]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hy⟩)
  let s₀ : T := ⟨S, rfl⟩
  have hstab : MulAction.stabilizer (Equiv.Perm α) s₀ = setwiseStab S := by
    ext π
    simp only [MulAction.mem_stabilizer_iff, mem_setwiseStab]
    constructor
    · intro h x
      have himg : S.image π = S := congrArg Subtype.val h
      constructor
      · intro hπx
        rw [← himg, Finset.mem_image] at hπx
        rcases hπx with ⟨y, hy, hyx⟩
        exact (π.injective hyx) ▸ hy
      · intro hx
        rw [← himg]
        exact Finset.mem_image_of_mem π hx
    · intro h
      apply Subtype.ext
      change S.image π = S
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (h y).2 hy
      · intro hx
        refine ⟨π⁻¹ x, (h (π⁻¹ x)).1 ?_, by simp⟩
        have heq : π (π⁻¹ x) = x := π.apply_symm_apply x
        rwa [heq]
  have hT_card : Fintype.card T = (Fintype.card α).choose S.card := by
    have heq : T ≃ ↥((Finset.univ : Finset α).powersetCard S.card) :=
      { toFun := fun A => ⟨A.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, A.2⟩⟩
        invFun := fun A => ⟨A.1, (Finset.mem_powersetCard.1 A.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  have hid := MulAction.index_stabilizer_of_transitive (G := Equiv.Perm α) s₀
  rw [hstab, Nat.card_eq_fintype_card, hT_card] at hid
  exact hid

end SetwiseIndex

section ImprimitiveCase

private lemma not_imprimitive_of_index_lt {α : Type*} [Fintype α] {k : ℕ}
    (hn : 8 < Fintype.card α) (hk4 : 4 * k ≤ Fintype.card α)
    {H : Subgroup (Equiv.Perm α)} (htrans : MulAction.IsPretransitive H α)
    (hidx : H.index < (Fintype.card α).choose k) :
    MulAction.IsPreprimitive H α := by
  classical
  by_contra hnot
  have hblock : ∃ B : Set α, MulAction.IsBlock H B ∧ B.Nontrivial ∧ B ≠ Set.univ := by
    by_contra hall
    apply hnot
    refine ⟨fun {B} hB => ?_⟩
    by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    · right
      by_contra hne
      exact hall ⟨B, hB, Set.not_subsingleton_iff.1 hsub, hne⟩
  obtain ⟨B, hB, hB_nontriv, hB_ne_univ⟩ := hblock
  have hB_ne : B.Nonempty := hB_nontriv.nonempty
  let ℬ := MulAction.orbit H B
  set a := B.ncard
  set b := ℬ.ncard
  have hab_prod : a * b = Fintype.card α := by
    rw [← Nat.card_eq_fintype_card (α := α)]
    exact hB.ncard_block_mul_ncard_orbit_eq hB_ne
  have ha2 : 2 ≤ a := (Set.one_lt_ncard (Set.toFinite B)).2 hB_nontriv
  have hb2 : 2 ≤ b := by
    by_contra hb_lt
    have hb_pos : 0 < b :=
      (Set.ncard_pos (Set.toFinite ℬ)).2 ⟨B, MulAction.mem_orbit_self B⟩
    have hb1 : b = 1 := by omega
    have hB_univ : B = Set.univ := by
      apply hB.eq_univ_of_card_lt
      rw [Nat.card_eq_fintype_card, ← hab_prod, hb1, mul_one]
      omega
    exact hB_ne_univ hB_univ
  let φ : H →* Equiv.Perm ℬ := MulAction.toPermHom H ℬ
  have hrange_dvd : Nat.card φ.range ∣ Nat.factorial b := by
    have hdvd := Subgroup.card_subgroup_dvd_card φ.range
    have hcard_perm : Nat.card (Equiv.Perm ℬ) = Nat.factorial b := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    rwa [hcard_perm] at hdvd
  have hker_dvd : Nat.card φ.ker ∣ (Nat.factorial a) ^ b := by
    have hmem_ker : ∀ (σ : φ.ker) (C : ℬ) (x : C.1), σ.1.1 x.1 ∈ C.1 := by
      intro σ C x
      have hfix : σ.1 • C = C := Equiv.Perm.ext_iff.1 (MonoidHom.mem_ker.1 σ.2) C
      have hfix' : σ.1 • C.1 = C.1 := congrArg Subtype.val hfix
      have hmem : σ.1 • x.1 ∈ σ.1 • C.1 := Set.smul_mem_smul_set x.2
      rwa [hfix'] at hmem
    let ψ : φ.ker →* (∀ C : ℬ, Equiv.Perm C.1) :=
      { toFun := fun σ C =>
          { toFun := fun x => ⟨σ.1.1 x.1, hmem_ker σ C x⟩
            invFun := fun x => ⟨σ.1.1⁻¹ x.1, hmem_ker σ⁻¹ C x⟩
            left_inv := fun _ => Subtype.ext (by simp)
            right_inv := fun _ => Subtype.ext (by simp) }
        map_one' := by ext C x; rfl
        map_mul' := fun _ _ => by ext C x; rfl }
    have hψ_inj : Function.Injective ψ := by
      intro σ τ hst
      apply Subtype.ext; apply Subtype.ext; ext x
      obtain ⟨b₀, hb₀⟩ := hB_ne
      obtain ⟨g, hg⟩ := htrans.exists_smul_eq b₀ x
      let C : ℬ := ⟨g • B, ⟨g, rfl⟩⟩
      have hxC : x ∈ C.1 := by
        rw [← hg]
        exact Set.smul_mem_smul_set hb₀
      exact congrArg Subtype.val (Equiv.Perm.ext_iff.1 (congrFun hst C) ⟨x, hxC⟩)
    have hdvd := card_dvd_of_injective_hom ψ hψ_inj
    have hpi_card : Nat.card (∀ C : ℬ, Equiv.Perm C.1) = (Nat.factorial a) ^ b := by
      have : Fintype ℬ := Fintype.ofFinite _
      have : ∀ C : ℬ, Fintype C.1 := fun C => Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_pi]
      have hconst : ∀ C : ℬ, Fintype.card (Equiv.Perm C.1) = Nat.factorial a := by
        intro C
        rcases C.2 with ⟨g, hg⟩
        rw [Fintype.card_perm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← hg]
        congr 1
        exact Set.ncard_image_of_injective B (MulAction.injective g)
      simp only [hconst, Finset.prod_const, Finset.card_univ]
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rwa [hpi_card] at hdvd
  have hcard_H : Nat.card H ≤ (Nat.factorial a) ^ b * Nat.factorial b := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have h2 := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [h2, mul_comm] at h1
    have hle1 : Nat.card φ.ker ≤ (Nat.factorial a) ^ b :=
      Nat.le_of_dvd (pow_pos (Nat.factorial_pos a) b) hker_dvd
    have hle2 : Nat.card φ.range ≤ Nat.factorial b :=
      Nat.le_of_dvd (Nat.factorial_pos b) hrange_dvd
    rw [h1]
    exact Nat.mul_le_mul hle1 hle2
  have hfact := imprimitive_factorial_le ha2 hb2 (by omega) (by rw [hab_prod]; exact hk4)
  have hlag := H.index_mul_card
  rw [Nat.card_eq_fintype_card (α := Equiv.Perm α), Fintype.card_perm, ← hab_prod] at hlag
  have hle_prod : (a * b).choose k * Nat.card H ≤ H.index * Nat.card H := by
    calc (a * b).choose k * Nat.card H
        ≤ (a * b).choose k * ((Nat.factorial a) ^ b * Nat.factorial b) :=
          Nat.mul_le_mul_left _ hcard_H
    _ = (Nat.factorial a) ^ b * Nat.factorial b * (a * b).choose k := by ring
    _ ≤ Nat.factorial (a * b) := hfact
    _ = H.index * Nat.card H := hlag.symm
  have hposH : 0 < Nat.card H := Nat.card_pos
  have hle_idx : (a * b).choose k ≤ H.index := Nat.le_of_mul_le_mul_right hle_prod hposH
  rw [hab_prod] at hle_idx
  omega

end ImprimitiveCase

section IntransitiveAndMain

private lemma factorial_lt_half_factorial_add_six (s d : ℕ) (hsd : s + 6 ≤ d) :
    Nat.factorial s < Nat.factorial d / 2 := by
  have hle1 : Nat.factorial (s + 6) ≤ Nat.factorial d := Nat.factorial_le hsd
  have h6 : Nat.factorial (s + 6) =
      (s + 6) * (s + 5) * (s + 4) * (s + 3) * (s + 2) * (s + 1) * Nat.factorial s := by
    simp only [Nat.factorial_succ]; ring
  have hmul : 720 * Nat.factorial s ≤ Nat.factorial (s + 6) := by
    rw [h6]
    have h1 : 720 ≤ (s + 6) * (s + 5) * (s + 4) * (s + 3) * (s + 2) * (s + 1) := by
      calc 720 = 6 * 5 * 4 * 3 * 2 * 1 := by norm_num
      _ ≤ (s + 6) * (s + 5) * (s + 4) * (s + 3) * (s + 2) * (s + 1) := by
        gcongr <;> omega
    exact Nat.mul_le_mul_right _ h1
  have hpos : 0 < Nat.factorial s := Nat.factorial_pos s
  omega

/-- **Dixon–Mortimer Theorem 5.2B**: Any subgroup `H ≤ Equiv.Perm α` (`|α| > 8`) of index
`< |α|.choose k` (where `1 ≤ k`, `4 * k ≤ |α|`) stabilizes some subset `S : Finset α` of
cardinality `< k` setwise and contains the alternating group on `α \ S`:
`pointwiseStab S ⊓ alternatingGroup α ≤ H ∧ H ≤ setwiseStab S`. -/
theorem small_index_subgroup_sym {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hn : 8 < Fintype.card α) (hk1 : 1 ≤ k) (hk4 : 4 * k ≤ Fintype.card α)
    {H : Subgroup (Equiv.Perm α)} (hidx : H.index < (Fintype.card α).choose k) :
    ∃ S : Finset α, S.card < k ∧ pointwiseStab S ⊓ alternatingGroup α ≤ H ∧ H ≤ setwiseStab S := by
  classical
  set n := Fintype.card α
  let orbOf : α → Finset α := fun x => Finset.univ.filter (fun y => y ∈ MulAction.orbit H x)
  let 𝒪 : Finset (Finset α) := Finset.univ.image orbOf
  have hdisj_𝒪 : (𝒪 : Set (Finset α)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.1 hO₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.1 hO₂ with ⟨x₂, _, rfl⟩
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    apply hne
    have heq : MulAction.orbit H x₁ = MulAction.orbit H x₂ :=
      (MulAction.orbit_eq_iff.2 (Finset.mem_filter.1 hz1).2).symm.trans
        (MulAction.orbit_eq_iff.2 (Finset.mem_filter.1 hz2).2)
    ext w; simp [orbOf, heq]
  have hunion_univ : 𝒪.biUnion id = Finset.univ := by
    ext y
    dsimp only [𝒪]
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
    exact ⟨orbOf y, ⟨y, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, MulAction.mem_orbit_self y⟩⟩
  have hsum_𝒪 : ∑ O ∈ 𝒪, O.card = n := by
    have hcard_u : (𝒪.biUnion id).card = ∑ O ∈ 𝒪, O.card :=
      Finset.card_biUnion (fun O₁ hO₁ O₂ hO₂ hne => hdisj_𝒪 hO₁ hO₂ hne)
    rw [← hcard_u, hunion_univ, Finset.card_univ]
  by_cases hex_large : ∃ Δ ∈ 𝒪, n - k < Δ.card
  · obtain ⟨Δ, hΔ_mem, hΔ_large⟩ := hex_large
    rcases Finset.mem_image.1 hΔ_mem with ⟨x₀, _, rfl⟩
    set Δ := orbOf x₀
    let S : Finset α := Δᶜ
    have hS_lt : S.card < k := by rw [Finset.card_compl]; omega
    have hΔ_stab : ∀ (σ : H) (x : α), σ.1 x ∈ Δ ↔ x ∈ Δ := by
      intro σ x
      simp only [Δ, orbOf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨τ, hτ⟩
        have hτ' : τ.1 x₀ = σ.1 x := hτ
        exact ⟨σ⁻¹ * τ, by change σ.1⁻¹ (τ.1 x₀) = x; rw [hτ']; simp⟩
      · rintro ⟨τ, hτ⟩
        have hτ' : τ.1 x₀ = x := hτ
        exact ⟨σ * τ, by change σ.1 (τ.1 x₀) = σ.1 x; rw [hτ']⟩
    have hH_le_S : H ≤ setwiseStab S := by
      intro σ hσ x
      simp only [S, Finset.mem_compl]
      exact not_congr (hΔ_stab ⟨σ, hσ⟩ x)
    let δ := { x : α // x ∈ Δ }
    have hδ_card : Fintype.card δ = Δ.card := Fintype.card_coe Δ
    have hδ_ge8 : 8 ≤ Fintype.card δ := by
      have hk4' : 4 * k ≤ n := hk4
      have hn8 : 8 < n := hn
      omega
    let resG : setwiseStab S →* Equiv.Perm δ :=
      { toFun := fun σ =>
          { toFun := fun x => ⟨σ.1 x.1, by
              have h0 : x.1 ∉ S := fun hx => (Finset.mem_compl.1 hx) x.2
              have h1 : σ.1 x.1 ∉ S := (mem_setwiseStab.1 σ.2 x.1).not.2 h0
              exact by_contra fun h => h1 (Finset.mem_compl.2 h)⟩
            invFun := fun x => ⟨σ.1⁻¹ x.1, by
              have h0 : x.1 ∉ S := fun hx => (Finset.mem_compl.1 hx) x.2
              have h1 : σ.1⁻¹ x.1 ∉ S :=
                (mem_setwiseStab.1 ((setwiseStab S).inv_mem σ.2) x.1).not.2 h0
              exact by_contra fun h => h1 (Finset.mem_compl.2 h)⟩
            left_inv := fun _ => Subtype.ext (by simp)
            right_inv := fun _ => Subtype.ext (by simp) }
        map_one' := by ext x; rfl
        map_mul' := fun _ _ => by ext x; rfl }
    let H_G : Subgroup (setwiseStab S) := H.subgroupOf (setwiseStab S)
    let resH : Subgroup (Equiv.Perm δ) := H_G.map resG
    have hresH_trans : MulAction.IsPretransitive resH δ := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨τ₁, hτ₁⟩ := (Finset.mem_filter.1 x.2).2
      obtain ⟨τ₂, hτ₂⟩ := (Finset.mem_filter.1 y.2).2
      let σ := τ₂ * τ₁⁻¹
      have hσ_mem : σ.1 ∈ setwiseStab S := hH_le_S σ.2
      refine ⟨⟨resG ⟨σ.1, hσ_mem⟩, ⟨⟨σ.1, hσ_mem⟩, σ.2, rfl⟩⟩, Subtype.ext ?_⟩
      change σ.1 x.1 = y.1
      rw [← hτ₁, ← hτ₂]
      change (τ₂.1 * τ₁.1⁻¹) (τ₁.1 x₀) = τ₂.1 x₀
      simp
    have hindex_H_G : H_G.index * n.choose S.card = H.index := by
      have hrel := Subgroup.relIndex_mul_index hH_le_S
      rw [index_setwiseStab S] at hrel
      exact hrel
    have hresH_idx_le : resH.index ≤ H_G.index := by
      have hle : H_G ≤ Subgroup.comap resG resH := fun σ hσ => ⟨σ, hσ, rfl⟩
      have hdvd := Subgroup.index_dvd_of_le hle
      have hcomap : (Subgroup.comap resG resH).index = resH.index := by
        apply Subgroup.index_comap_of_surjective
        intro p
        let σ : Equiv.Perm α := Equiv.Perm.ofSubtype p
        have hσ_mem : σ ∈ setwiseStab S := by
          intro x
          by_cases hx : x ∈ Δ
          · have hσx : σ x = (p ⟨x, hx⟩).1 := Equiv.Perm.ofSubtype_apply_of_mem p hx
            have hx' : x ∉ S := by simpa [S, Finset.mem_compl] using hx
            have hσx' : σ x ∉ S := by
              rw [hσx]; simp [S, Finset.mem_compl]
            simp [hx', hσx']
          · have hσx : σ x = x := Equiv.Perm.ofSubtype_apply_of_not_mem p hx
            rw [hσx]
        refine ⟨⟨σ, hσ_mem⟩, ?_⟩
        ext x
        change σ x.1 = (p x).1
        exact Equiv.Perm.ofSubtype_apply_of_mem p x.2
      rw [hcomap] at hdvd
      have hpos : 0 < H_G.index := Subgroup.index_ne_zero_of_finite.bot_lt
      exact Nat.le_of_dvd hpos hdvd
    have hδ_eq : Fintype.card δ = n - S.card := by
      rw [hδ_card]
      have hcompl : S.card = n - Δ.card := by simp [S, n, Finset.card_compl]
      have hle : Δ.card ≤ n := Finset.card_le_univ _
      omega
    have hchoose_le : n.choose k ≤ n.choose S.card * (Fintype.card δ).choose (k - S.card) := by
      have hcm := Nat.choose_mul (n := n) (k := k) (s := S.card) (by omega)
      have hpos_cs : 0 < k.choose S.card := Nat.choose_pos (by omega)
      rw [hδ_eq, ← hcm]
      exact Nat.le_mul_of_pos_right _ hpos_cs
    have hresH_idx_lt : resH.index < (Fintype.card δ).choose (k - S.card) := by
      have h1 : resH.index * n.choose S.card ≤ H.index := by
        calc resH.index * n.choose S.card
            ≤ H_G.index * n.choose S.card := Nat.mul_le_mul_right _ hresH_idx_le
        _ = H.index := hindex_H_G
      have hpos_cs : 0 < n.choose S.card := Nat.choose_pos (by omega)
      nlinarith
    have hk4' : 4 * k ≤ n := hk4
    have halt_δ : alternatingGroup δ ≤ resH := by
      by_cases h8 : 8 < Fintype.card δ
      · have hprim := not_imprimitive_of_index_lt h8 (by omega) hresH_trans hresH_idx_lt
        exact alternatingGroup_le_of_isPreprimitive_of_index_lt h8 (by omega) hprim hresH_idx_lt
      · have hδ8 : Fintype.card δ = 8 := by omega
        have hk_sub : k - S.card = 1 := by omega
        rw [hk_sub, Nat.choose_one_right] at hresH_idx_lt
        exact TauCeti.alternatingGroup_le_of_index_lt (by rw [Nat.card_eq_fintype_card]; omega)
          (by rw [Nat.card_eq_fintype_card]; exact hresH_idx_lt)
    let K_G : Subgroup (setwiseStab S) := (H ⊓ pointwiseStab S).subgroupOf (setwiseStab S)
    let R₀ : Subgroup (Equiv.Perm δ) := K_G.map resG
    have hR₀_norm : (R₀.subgroupOf resH).Normal := by
      constructor
      intro n hn g
      rcases hn with ⟨σ, hσ, hσeq⟩
      rcases g.2 with ⟨τ, hτ, hτeq⟩
      have hconj_K : τ * σ * τ⁻¹ ∈ K_G := by
        refine ⟨H.mul_mem (H.mul_mem hτ hσ.1) (H.inv_mem hτ), fun x hx => ?_⟩
        have hτ_S : τ.1⁻¹ x ∈ S := (mem_setwiseStab.1 ((setwiseStab S).inv_mem τ.2) x).2 hx
        have hfix : σ.1 (τ.1⁻¹ x) = τ.1⁻¹ x := hσ.2 (τ.1⁻¹ x) hτ_S
        change (τ.1 * σ.1 * τ.1⁻¹) x = x
        simp only [Equiv.Perm.mul_apply]
        rw [hfix]
        change (τ.1 * τ.1⁻¹) x = x
        rw [mul_inv_cancel, Equiv.Perm.one_apply]
      refine ⟨τ * σ * τ⁻¹, hconj_K, ?_⟩
      change resG (τ * σ * τ⁻¹) = (g.1 * n.1 * g.1⁻¹)
      rw [map_mul, map_mul, map_inv, hτeq, hσeq]
      rfl
    let N_A : Subgroup (alternatingGroup δ) :=
      (R₀ ⊓ alternatingGroup δ).subgroupOf (alternatingGroup δ)
    have hNA_norm : N_A.Normal := by
      constructor
      intro p hp q
      have hq_resH : q.1 ∈ resH := halt_δ q.2
      have hp_R₀ : (⟨p.1, halt_δ p.2⟩ : resH) ∈ R₀.subgroupOf resH := hp.1
      have hconj := hR₀_norm.conj_mem _ hp_R₀ ⟨q.1, hq_resH⟩
      refine ⟨hconj, ?_⟩
      change (q.1 * p.1 * q.1⁻¹) ∈ alternatingGroup δ
      rw [Equiv.Perm.mem_alternatingGroup]
      have hsq : Equiv.Perm.sign q.1 = 1 := Equiv.Perm.mem_alternatingGroup.1 q.2
      have hsp : Equiv.Perm.sign p.1 = 1 := Equiv.Perm.mem_alternatingGroup.1 p.2
      simp [map_mul, map_inv, hsq, hsp]
    let resS : H_G →* Equiv.Perm S :=
      { toFun := fun σ =>
          { toFun := fun x => ⟨σ.1.1 x.1, (mem_setwiseStab.1 σ.1.2 x.1).2 x.2⟩
            invFun := fun x => ⟨σ.1.1⁻¹ x.1, (mem_setwiseStab.1
              ((setwiseStab S).inv_mem σ.1.2) x.1).2 x.2⟩
            left_inv := fun _ => Subtype.ext (by simp)
            right_inv := fun _ => Subtype.ext (by simp) }
        map_one' := by ext x; rfl
        map_mul' := fun _ _ => by ext x; rfl }
    have hker_resS : K_G.subgroupOf H_G = resS.ker := by
      ext σ
      simp only [Subgroup.mem_subgroupOf, K_G, Subgroup.mem_inf, MonoidHom.mem_ker,
        Equiv.Perm.ext_iff]
      constructor
      · intro h x
        exact Subtype.ext (h.2 x.1 x.2)
      · intro h
        refine ⟨σ.2, fun x hx => ?_⟩
        exact congrArg Subtype.val (h ⟨x, hx⟩)
    have hresH_idx_dvd : (R₀.subgroupOf resH).index ≤ Nat.factorial S.card := by
      let f : H_G →* resH ⧸ (R₀.subgroupOf resH) :=
        (QuotientGroup.mk' (R₀.subgroupOf resH)).comp
          { toFun := fun σ => ⟨resG σ.1, ⟨σ.1, σ.2, rfl⟩⟩
            map_one' := Subtype.ext (map_one resG)
            map_mul' := fun _ _ => Subtype.ext (map_mul resG _ _) }
      have hf_surj : Function.Surjective f := by
        intro q
        obtain ⟨⟨p, ⟨σ, hσ, rfl⟩⟩, rfl⟩ := QuotientGroup.mk'_surjective _ q
        exact ⟨⟨σ, hσ⟩, rfl⟩
      have hle_ker : K_G.subgroupOf H_G ≤ f.ker := by
        intro σ hσ
        change (QuotientGroup.mk' (R₀.subgroupOf resH)) ⟨resG σ.1, ⟨σ.1, σ.2, rfl⟩⟩ = 1
        exact (QuotientGroup.eq_one_iff _).2 ⟨σ.1, hσ, rfl⟩
      have hcard_quot_le : Nat.card (resH ⧸ (R₀.subgroupOf resH)) ≤
          Nat.card (H_G ⧸ K_G.subgroupOf H_G) := by
        have h1 : Nat.card (resH ⧸ (R₀.subgroupOf resH)) = Nat.card (H_G ⧸ f.ker) :=
          (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv).symm
        have h2 := Subgroup.index_dvd_of_le hle_ker
        have hpos : 0 < (K_G.subgroupOf H_G).index := Subgroup.index_ne_zero_of_finite.bot_lt
        rw [Subgroup.index_eq_card, Subgroup.index_eq_card] at h2
        rw [h1]
        exact Nat.le_of_dvd hpos h2
      have hcard_H_le : Nat.card (H_G ⧸ K_G.subgroupOf H_G) ≤ Nat.factorial S.card := by
        rw [hker_resS]
        have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivRange resS).toEquiv
        rw [h1]
        have hdvd := Subgroup.card_subgroup_dvd_card resS.range
        rw [Nat.card_eq_fintype_card (α := Equiv.Perm S), Fintype.card_perm, Fintype.card_coe]
          at hdvd
        exact Nat.le_of_dvd (Nat.factorial_pos _) hdvd
      rw [Subgroup.index_eq_card]
      exact hcard_quot_le.trans hcard_H_le
    have hNA_idx_le : N_A.index ≤ Nat.factorial S.card := by
      let incl : (alternatingGroup δ ⧸ N_A) → (resH ⧸ (R₀.subgroupOf resH)) :=
        Quotient.map' (fun q => ⟨q.1, halt_δ q.2⟩) fun a b hab => by
          rw [QuotientGroup.leftRel_apply] at hab ⊢
          exact hab.1
      have hincl_inj : Function.Injective incl := by
        intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn' with | h a =>
        induction q₂ using Quotient.inductionOn' with | h b =>
        apply Quotient.sound'
        have hab := Quotient.exact' hq
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        exact ⟨hab, (alternatingGroup δ).mul_mem ((alternatingGroup δ).inv_mem a.2) b.2⟩
      have : Fintype (alternatingGroup δ ⧸ N_A) := Fintype.ofFinite _
      have : Fintype (resH ⧸ (R₀.subgroupOf resH)) := Fintype.ofFinite _
      have hle := Fintype.card_le_of_injective incl hincl_inj
      simp only [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at hle
      exact hle.trans hresH_idx_dvd
    have hS_add6 : S.card + 6 ≤ Fintype.card δ := by
      have hδ_eq : Fintype.card δ = n - S.card := by
        rw [hδ_card]
        have hcompl : S.card = n - Δ.card := by simp [S, n, Finset.card_compl]
        have hle : Δ.card ≤ n := Finset.card_le_univ _
        omega
      omega
    have hS_lt_half : Nat.factorial S.card < Nat.factorial (Fintype.card δ) / 2 :=
      factorial_lt_half_factorial_add_six S.card (Fintype.card δ) hS_add6
    have halt_card : Nat.card (alternatingGroup δ) = Nat.factorial (Fintype.card δ) / 2 := by
      have : Nontrivial δ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      have h2 := (alternatingGroup δ).index_mul_card
      rw [alternatingGroup.index_eq_two, Nat.card_eq_fintype_card (α := Equiv.Perm δ),
        Fintype.card_perm] at h2
      exact Nat.eq_div_of_mul_eq_right two_ne_zero h2
    have hNA_ne_bot : N_A ≠ ⊥ := by
      intro hbot
      have hidx_bot : N_A.index = Nat.card (alternatingGroup δ) := by rw [hbot, Subgroup.index_bot]
      rw [hidx_bot, halt_card] at hNA_idx_le
      omega
    have hNA_top : N_A = ⊤ :=
      (alternatingGroup.normal_subgroup_eq_bot_or_eq_top (by rw [Nat.card_eq_fintype_card]; omega)
        (N := N_A)).resolve_left hNA_ne_bot
    have halt_le_R₀ : alternatingGroup δ ≤ R₀ := by
      intro p hp
      have hmem : (⟨p, hp⟩ : alternatingGroup δ) ∈ N_A := by rw [hNA_top]; trivial
      exact hmem.1
    refine ⟨S, hS_lt, ?_, hH_le_S⟩
    intro σ ⟨hσ_fix, hσ_alt⟩
    have hσ_set : σ ∈ setwiseStab S := pointwiseStab_le_setwiseStab S hσ_fix
    let p : Equiv.Perm δ := resG ⟨σ, hσ_set⟩
    have hof : Equiv.Perm.ofSubtype p = σ := by
      ext x
      by_cases hx : x ∈ Δ
      · exact Equiv.Perm.ofSubtype_apply_of_mem p hx
      · have hxS : x ∈ S := by simpa [S, Finset.mem_compl] using hx
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem p hx, hσ_fix x hxS]
    have hp_alt : p ∈ alternatingGroup δ := by
      rw [Equiv.Perm.mem_alternatingGroup, ← Equiv.Perm.sign_ofSubtype p, hof]
      exact Equiv.Perm.mem_alternatingGroup.1 hσ_alt
    obtain ⟨τ, hτ, hτeq⟩ := halt_le_R₀ hp_alt
    have hτ_eq_σ : τ.1 = σ := by
      ext x
      by_cases hx : x ∈ Δ
      · exact congrArg Subtype.val (Equiv.Perm.ext_iff.1 hτeq ⟨x, hx⟩)
      · have hxS : x ∈ S := by simpa [S, Finset.mem_compl] using hx
        exact (hτ.2 x hxS).trans (hσ_fix x hxS).symm
    rw [← hτ_eq_σ]
    exact hτ.1
  · exfalso
    push Not at hex_large
    have hex_A : ∃ A : Finset α, k ≤ A.card ∧ A.card ≤ n - k ∧ H ≤ setwiseStab A := by
      by_cases hex_ge : ∃ O ∈ 𝒪, k ≤ O.card
      · obtain ⟨O, hO_mem, hO_ge⟩ := hex_ge
        rcases Finset.mem_image.1 hO_mem with ⟨x₀, _, rfl⟩
        refine ⟨orbOf x₀, hO_ge, hex_large _ hO_mem, fun σ hσ x => ?_⟩
        simp only [orbOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨τ, hτ⟩ => ⟨⟨σ, hσ⟩⁻¹ * τ, by
          have hτ' : τ.1 x₀ = σ x := hτ; change σ⁻¹ (τ.1 x₀) = x; rw [hτ']; simp⟩,
          fun ⟨τ, hτ⟩ => ⟨⟨σ, hσ⟩ * τ, by
          have hτ' : τ.1 x₀ = x := hτ; change σ (τ.1 x₀) = σ x; rw [hτ']⟩⟩
      · push Not at hex_ge
        let ℱ : Finset (Finset (Finset α)) := 𝒪.powerset.filter (fun 𝒞 => k ≤ (𝒞.biUnion id).card)
        have h𝒪_in : 𝒪 ∈ ℱ := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, by
          rw [hunion_univ, Finset.card_univ]; omega⟩
        obtain ⟨𝒞₀, h𝒞₀_mem, h𝒞₀_min⟩ := Finset.exists_min_image ℱ Finset.card ⟨𝒪, h𝒪_in⟩
        have h𝒞₀_filt := Finset.mem_filter.1 h𝒞₀_mem
        have h𝒞₀_sub : 𝒞₀ ⊆ 𝒪 := Finset.mem_powerset.1 h𝒞₀_filt.1
        have h𝒞₀_ge : k ≤ (𝒞₀.biUnion id).card := h𝒞₀_filt.2
        have h𝒞₀_ne : 𝒞₀.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Finset.biUnion_empty, Finset.card_empty] at h𝒞₀_ge
          omega
        obtain ⟨O₀, hO₀⟩ := h𝒞₀_ne
        let 𝒞₁ := 𝒞₀.erase O₀
        have h𝒞₁_not : 𝒞₁ ∉ ℱ := by
          intro hm
          have hle : 𝒞₀.card ≤ (𝒞₀.erase O₀).card := h𝒞₀_min 𝒞₁ hm
          have hlt := Finset.card_erase_lt_of_mem hO₀
          omega
        have h𝒞₁_lt : (𝒞₁.biUnion id).card < k := by
          by_contra hge
          apply h𝒞₁_not
          exact Finset.mem_filter.2
            ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans h𝒞₀_sub), by omega⟩
        have hA_eq : 𝒞₀.biUnion id = O₀ ∪ 𝒞₁.biUnion id := by
          ext y
          simp only [Finset.mem_biUnion, Finset.mem_union, 𝒞₁, Finset.mem_erase, id_eq]
          constructor
          · rintro ⟨O, hO, hyO⟩
            by_cases hOO : O = O₀
            · exact Or.inl (hOO ▸ hyO)
            · exact Or.inr ⟨O, ⟨hOO, hO⟩, hyO⟩
          · rintro (hyO | ⟨O, ⟨_, hO⟩, hyO⟩)
            · exact ⟨O₀, hO₀, hyO⟩
            · exact ⟨O, hO, hyO⟩
        have hO₀_lt : O₀.card < k := hex_ge O₀ (h𝒞₀_sub hO₀)
        have hA_le : (𝒞₀.biUnion id).card ≤ n - k := by
          rw [hA_eq]
          have hle := Finset.card_union_le O₀ (𝒞₁.biUnion id)
          omega
        refine ⟨𝒞₀.biUnion id, h𝒞₀_ge, hA_le, fun σ hσ x => ?_⟩
        simp only [Finset.mem_biUnion, id_eq]
        constructor
        · rintro ⟨O, hO, hxO⟩
          refine ⟨O, hO, ?_⟩
          rcases Finset.mem_image.1 (h𝒞₀_sub hO) with ⟨x₀, _, rfl⟩
          simp only [orbOf, Finset.mem_filter, Finset.mem_univ, true_and] at hxO ⊢
          rcases hxO with ⟨τ, hτ⟩
          have hτ' : τ.1 x₀ = σ x := hτ
          exact ⟨⟨σ, hσ⟩⁻¹ * τ, by change σ⁻¹ (τ.1 x₀) = x; rw [hτ']; simp⟩
        · rintro ⟨O, hO, hxO⟩
          refine ⟨O, hO, ?_⟩
          rcases Finset.mem_image.1 (h𝒞₀_sub hO) with ⟨x₀, _, rfl⟩
          simp only [orbOf, Finset.mem_filter, Finset.mem_univ, true_and] at hxO ⊢
          rcases hxO with ⟨τ, hτ⟩
          have hτ' : τ.1 x₀ = x := hτ
          exact ⟨⟨σ, hσ⟩ * τ, by change σ (τ.1 x₀) = σ x; rw [hτ']⟩
    obtain ⟨A, hkA, hAnk, hH_le_A⟩ := hex_A
    have hidx_dvd : (setwiseStab A).index ∣ H.index := Subgroup.index_dvd_of_le hH_le_A
    have hpos_idx : 0 < H.index := Subgroup.index_ne_zero_of_finite.bot_lt
    have hidx_ge : n.choose A.card ≤ H.index := by
      rw [← index_setwiseStab A]
      exact Nat.le_of_dvd hpos_idx hidx_dvd
    have hchoose_ge : n.choose k ≤ n.choose A.card := by
      by_cases hhalf : 2 * A.card ≤ n
      · exact choose_le_choose_of_le_half hkA hhalf
      · rw [← Nat.choose_symm (by omega : A.card ≤ n)]
        exact choose_le_choose_of_le_half (by omega) (by omega)
    omega

end IntransitiveAndMain

end

end Papers.lipics_icalp_2026_187
