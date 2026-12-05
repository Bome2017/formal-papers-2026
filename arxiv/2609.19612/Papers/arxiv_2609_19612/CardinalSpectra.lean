module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, Wei Ji, "Every countable
   meet-continuous lattice is Scott sober", arXiv:2609.19612, https://arxiv.org/abs/2609.19612v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.MeetContinuous
public import PaperLib.Topology.Order.LowerScottSpectrum
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Non-Sobriety Cardinal Spectra and Upward Propagation

This module formalizes the first part of Section 7.1 of Xiaoquan Xu and Wei Ji,
*"Every countable meet-continuous lattice is Scott sober"* (`arXiv:2609.19612v1`), defining
universe-polymorphically the non-sobriety cardinal spectra $\mathrm{NSpec}_{\mathrm{mc}}$,
$\mathrm{NSpec}_{\mathrm{fr}}$, and $\mathrm{NSpec}_{\mathrm{sp}}$ together with their least
thresholds $\mathfrak{s}_{\mathrm{mc}}$, $\mathfrak{s}_{\mathrm{fr}}$, and
$\mathfrak{s}_{\mathrm{sp}}$ (`def:mc-spectrum`), and proving upward propagation via ordinal
chains $C_\kappa = \kappa + 1$ (`prop:mc-upward`), the open-set coproduct isomorphism
$\mathcal{O}(X) \times \mathcal{O}(Y) \cong \mathcal{O}(X \amalg Y)$, and the interval tail
characterizations (`eq:mc-spectrum-tail`).

## Main declarations

- `Papers.arxiv_2609_19612.NSpec_mc`, `Papers.arxiv_2609_19612.NSpec_fr`,
  `Papers.arxiv_2609_19612.NSpec_sp`, `Papers.arxiv_2609_19612.s_mc`,
  `Papers.arxiv_2609_19612.s_fr`, `Papers.arxiv_2609_19612.s_sp`,
  `Papers.arxiv_2609_19612.nSpec_sp_subset_nSpec_fr`,
  `Papers.arxiv_2609_19612.nSpec_fr_subset_nSpec_mc`: the non-sobriety cardinal spectra and
  least thresholds (`def:mc-spectrum`, `eq:mc-spectrum-inclusions`).
- `Papers.arxiv_2609_19612.not_quasiSober_withScott_prod_of_left`,
  `Papers.arxiv_2609_19612.opensProdOrderIsoSum`,
  `Papers.arxiv_2609_19612.mk_ordinal_Iic_card`,
  `Papers.arxiv_2609_19612.nSpec_mc_upward`, `Papers.arxiv_2609_19612.nSpec_fr_upward`,
  `Papers.arxiv_2609_19612.nSpec_sp_upward`,
  `Papers.arxiv_2609_19612.nSpec_mc_eq_Ici_s_mc`,
  `Papers.arxiv_2609_19612.nSpec_fr_eq_Ici_s_fr`,
  `Papers.arxiv_2609_19612.nSpec_sp_eq_Ici_s_sp`: upward propagation, coproduct open-set
  isomorphism, and tail characterizations (`prop:mc-upward`, `eq:mc-spectrum-tail`).

## Source correspondence

- `Every_countable_meet_continuous_lattice_is_Scott_sober.tex`:
  - `\label{def:mc-spectrum}`, `\label{eq:mc-spectrum-inclusions}` (lines 408--420):
    `NSpec_mc`, `NSpec_fr`, `NSpec_sp`, `s_mc`, `s_fr`, `s_sp`, `nSpec_sp_subset_nSpec_fr`,
    `nSpec_fr_subset_nSpec_mc`
  - `\label{prop:mc-upward}`, `\label{eq:mc-spectrum-tail}` (lines 423--446):
    `not_quasiSober_withScott_prod_of_left`, `opensProdOrderIsoSum`, `mk_ordinal_Iic_card`,
    `nSpec_mc_upward`, `nSpec_fr_upward`, `nSpec_sp_upward`, `nSpec_mc_eq_Ici_s_mc`,
    `nSpec_fr_eq_Ici_s_fr`, `nSpec_sp_eq_Ici_s_sp`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19612

open Set Order TopologicalSpace Topology
open CompleteLattice (IsMeetContinuous)

universe u

/-! ### Non-Sobriety Cardinal Spectra (`def:mc-spectrum`) -/

/-- $\mathrm{NSpec}_{\mathrm{mc}}$: the set of infinite cardinals $\kappa$ realized in universe `u`
as the cardinality of a meet-continuous complete lattice $K$ whose Scott space $\Sigma K$ is
non-sober (`def:mc-spectrum`). -/
def NSpec_mc : Set Cardinal.{u} :=
  {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧
    ∃ (K : Type u) (_ : CompleteLattice K),
      IsMeetContinuous K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K)}

/-- Characterization of membership in `NSpec_mc`. -/
@[simp, grind =]
theorem mem_nSpec_mc_iff {κ : Cardinal.{u}} :
    κ ∈ NSpec_mc.{u} ↔
      Cardinal.aleph0 ≤ κ ∧
        ∃ (K : Type u) (_ : CompleteLattice K),
          IsMeetContinuous K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K) :=
  Iff.rfl

/-- Unfolding equation for `NSpec_mc`. -/
theorem nSpec_mc_def :
    NSpec_mc.{u} =
      {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧
        ∃ (K : Type u) (_ : CompleteLattice K),
          IsMeetContinuous K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K)} :=
  Set.ext fun _ ↦ mem_nSpec_mc_iff

/-- $\mathrm{NSpec}_{\mathrm{fr}}$: the set of infinite cardinals $\kappa$ realized in universe `u`
as the cardinality of a frame $K$ whose Scott space $\Sigma K$ is non-sober (`def:mc-spectrum`). -/
def NSpec_fr : Set Cardinal.{u} :=
  {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧
    ∃ (K : Type u) (_ : Order.Frame K),
      Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K)}

/-- Characterization of membership in `NSpec_fr`. -/
@[simp, grind =]
theorem mem_nSpec_fr_iff {κ : Cardinal.{u}} :
    κ ∈ NSpec_fr.{u} ↔
      Cardinal.aleph0 ≤ κ ∧
        ∃ (K : Type u) (_ : Order.Frame K),
          Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K) :=
  Iff.rfl

/-- Unfolding equation for `NSpec_fr`. -/
theorem nSpec_fr_def :
    NSpec_fr.{u} =
      {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧
        ∃ (K : Type u) (_ : Order.Frame K),
          Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K)} :=
  Set.ext fun _ ↦ mem_nSpec_fr_iff

/-- $\mathrm{NSpec}_{\mathrm{sp}}$: the set of infinite cardinals $\kappa$ realized in universe `u`
as the cardinality of a spatial frame $K$ (`Order.IsSpatial K`) whose Scott space $\Sigma K$ is
non-sober (`def:mc-spectrum`). -/
def NSpec_sp : Set Cardinal.{u} :=
  {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧
    ∃ (K : Type u) (_ : Order.Frame K),
      IsSpatial K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K)}

/-- Characterization of membership in `NSpec_sp`. -/
@[simp, grind =]
theorem mem_nSpec_sp_iff {κ : Cardinal.{u}} :
    κ ∈ NSpec_sp.{u} ↔
      Cardinal.aleph0 ≤ κ ∧
        ∃ (K : Type u) (_ : Order.Frame K),
          IsSpatial K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K) :=
  Iff.rfl

/-- Unfolding equation for `NSpec_sp`. -/
theorem nSpec_sp_def :
    NSpec_sp.{u} =
      {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧
        ∃ (K : Type u) (_ : Order.Frame K),
          IsSpatial K ∧ Cardinal.mk K = κ ∧ ¬ QuasiSober (WithScott K)} :=
  Set.ext fun _ ↦ mem_nSpec_sp_iff

/-- $\mathfrak{s}_{\mathrm{mc}} = \min \mathrm{NSpec}_{\mathrm{mc}}$ (`def:mc-spectrum`). -/
@[expose]
noncomputable def s_mc : Cardinal.{u} := sInf NSpec_mc.{u}

/-- Unfolding equation for `s_mc`. -/
theorem s_mc_def : s_mc.{u} = sInf NSpec_mc.{u} := rfl

/-- $\mathfrak{s}_{\mathrm{fr}} = \min \mathrm{NSpec}_{\mathrm{fr}}$ (`def:mc-spectrum`). -/
@[expose]
noncomputable def s_fr : Cardinal.{u} := sInf NSpec_fr.{u}

/-- Unfolding equation for `s_fr`. -/
theorem s_fr_def : s_fr.{u} = sInf NSpec_fr.{u} := rfl

/-- $\mathfrak{s}_{\mathrm{sp}} = \min \mathrm{NSpec}_{\mathrm{sp}}$ (`def:mc-spectrum`). -/
@[expose]
noncomputable def s_sp : Cardinal.{u} := sInf NSpec_sp.{u}

/-- Unfolding equation for `s_sp`. -/
theorem s_sp_def : s_sp.{u} = sInf NSpec_sp.{u} := rfl

/-- Every spatial frame is a frame: $\mathrm{NSpec}_{\mathrm{sp}} \subseteq
\mathrm{NSpec}_{\mathrm{fr}}$ (`eq:mc-spectrum-inclusions`). -/
theorem nSpec_sp_subset_nSpec_fr : NSpec_sp.{u} ⊆ NSpec_fr.{u} := by
  rintro κ ⟨hinf, K, instFr, _, hcard, hns⟩
  exact ⟨hinf, K, instFr, hcard, hns⟩

/-- Every frame is a meet-continuous complete lattice: $\mathrm{NSpec}_{\mathrm{fr}} \subseteq
\mathrm{NSpec}_{\mathrm{mc}}$ (`eq:mc-spectrum-inclusions`). -/
theorem nSpec_fr_subset_nSpec_mc : NSpec_fr.{u} ⊆ NSpec_mc.{u} := by
  rintro κ ⟨hinf, K, instFr, hcard, hns⟩
  exact ⟨hinf, K, inferInstance, inferInstance, hcard, hns⟩

/-! ### Upward Propagation (`prop:mc-upward`) -/

/-- If $K$ and $M$ are complete lattices and $\Sigma K$ is non-sober, then $\Sigma(K \times M)$ is
non-sober because $K$ is a Scott-continuous retract of $K \times M$ via $i(x) = (x, \bot_M)$ and
$p(x, y) = x$. -/
theorem not_quasiSober_withScott_prod_of_left {K M : Type*} [CompleteLattice K] [CompleteLattice M]
    (hK : ¬ QuasiSober (WithScott K)) :
    ¬ QuasiSober (WithScott (K × M)) := by
  intro hKM
  apply hK
  refine PaperLib.Topology.WithScott.quasiSober_of_isScottRetract ?_ hKM
  refine ⟨Prod.fst, fun x ↦ (x, ⊥), ?_, ?_, rfl⟩
  · intro D _ _ p hp
    have hub : ∀ b, b ∈ upperBounds (Prod.fst '' D) → (b, p.2) ∈ upperBounds D :=
      fun b hb d hdD ↦ ⟨hb ⟨d, hdD, rfl⟩, (hp.1 hdD).2⟩
    refine ⟨?_, fun b hb ↦ (hp.2 (hub b hb)).1⟩
    rintro _ ⟨d, hdD, rfl⟩
    exact (hp.1 hdD).1
  · intro D _ _ u hu
    refine ⟨?_, fun b hb ↦ ⟨hu.2 fun d hdD ↦ (hb ⟨d, hdD, rfl⟩).1, bot_le⟩⟩
    rintro _ ⟨d, hdD, rfl⟩
    exact ⟨hu.1 hdD, le_rfl⟩

/-- The product of the open-set frames of two spaces `X` and `Y` is order-isomorphic to the
open-set frame of their topological coproduct `X ⊕ Y` ($\mathcal{O}(X) \times \mathcal{O}(Y) \cong
\mathcal{O}(X \amalg Y)$, Section 7.1). -/
def opensProdOrderIsoSum (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Opens X × Opens Y ≃o Opens (X ⊕ Y) where
  toFun p := ⟨{z | Sum.elim (· ∈ p.1) (· ∈ p.2) z}, isOpen_sum_iff.mpr ⟨p.1.2, p.2.2⟩⟩
  invFun W :=
    (⟨Sum.inl ⁻¹' W.1, W.2.preimage continuous_inl⟩,
     ⟨Sum.inr ⁻¹' W.1, W.2.preimage continuous_inr⟩)
  left_inv p := by
    ext x <;> rfl
  right_inv W := by
    ext z
    cases z <;> rfl
  map_rel_iff' {p q} := by
    constructor
    · intro h
      exact ⟨fun x hx ↦ @h (Sum.inl x) hx, fun y hy ↦ @h (Sum.inr y) hy⟩
    · rintro ⟨h1, h2⟩ z hz
      cases z with
      | inl x => exact h1 hz
      | inr y => exact h2 hz

@[instance_reducible]
private noncomputable def infSetOfWellFoundedLT (α : Type*) [LinearOrder α] [WellFoundedLT α]
    [OrderTop α] : InfSet α where
  sInf S := by
    classical
    exact if h : S.Nonempty then wellFounded_lt.min S h else ⊤

@[instance_reducible]
private noncomputable def completeLatticeOfWellFoundedLT (α : Type*) [LinearOrder α]
    [WellFoundedLT α] [BoundedOrder α] : CompleteLattice α :=
  let _ : InfSet α := infSetOfWellFoundedLT α
  completeLatticeOfInf α fun S ↦ by
    classical
    refine ⟨fun a haS ↦ ?_, fun b hb ↦ ?_⟩
    · change (if h : S.Nonempty then wellFounded_lt.min S h else ⊤) ≤ a
      have hne : S.Nonempty := ⟨a, haS⟩
      split_ifs
      exact le_of_not_gt fun hlt ↦ wellFounded_lt.not_lt_min S haS hlt
    · change b ≤ (if h : S.Nonempty then wellFounded_lt.min S h else ⊤)
      split_ifs with hne
      · exact hb (wellFounded_lt.min_mem S hne)
      · exact le_top

@[instance_reducible]
private def initialSegTopSpace (X : Type*) [LinearOrder X] [WellFoundedLT X] :
    TopologicalSpace X where
  IsOpen U := (∃ a : X, U = Set.Iio a) ∨ U = Set.univ
  isOpen_univ := Or.inr rfl
  isOpen_inter := by
    rintro U V (⟨a, rfl⟩ | rfl) (⟨b, rfl⟩ | rfl)
    · exact Or.inl ⟨min a b, by ext x; simp⟩
    · exact Or.inl ⟨a, Set.inter_univ _⟩
    · exact Or.inl ⟨b, Set.univ_inter _⟩
    · exact Or.inr (Set.univ_inter _)
  isOpen_sUnion := by
    intro S hS
    by_cases huniv : Set.univ ∈ S
    · exact Or.inr (Set.sUnion_eq_univ_iff.mpr fun x ↦ ⟨Set.univ, huniv, trivial⟩)
    · by_cases hfull : ∀ x : X, ∃ U ∈ S, x ∈ U
      · exact Or.inr (Set.eq_univ_of_forall fun x ↦
          let ⟨U, hUS, hxU⟩ := hfull x; Set.mem_sUnion.mpr ⟨U, hUS, hxU⟩)
      · push Not at hfull
        let B : Set X := {y : X | ∀ U ∈ S, y ∉ U}
        have hBne : B.Nonempty := hfull
        let a : X := wellFounded_lt.min B hBne
        have haB : a ∈ B := wellFounded_lt.min_mem B hBne
        refine Or.inl ⟨a, Set.ext fun y ↦ ⟨?_, ?_⟩⟩
        · rintro ⟨U, hUS, hyU⟩
          rcases hS U hUS with ⟨c, hUc⟩ | hU_univ
          · have hyc : y < c := by rw [hUc] at hyU; exact hyU
            refine lt_of_le_of_ne
              (le_of_not_gt fun hca ↦ haB U hUS (by rw [hUc]; exact lt_trans hca hyc)) ?_
            rintro rfl
            exact haB U hUS (by rw [hUc]; exact hyc)
          · exact absurd (hU_univ ▸ hUS) huniv
        · intro hya
          by_contra hy_not
          have hyB : y ∈ B := fun U hUS hyU ↦ hy_not (Set.mem_sUnion.mpr ⟨U, hUS, hyU⟩)
          exact wellFounded_lt.not_lt_min B hyB hya

private theorem set_Iio_injective {X : Type*} [LinearOrder X] :
    Function.Injective (fun a : X ↦ Set.Iio a) := by
  intro a b hab
  dsimp only at hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have ha : a ∈ Set.Iio b := hlt
    rw [← hab] at ha
    exact absurd ha (lt_irrefl a)
  · rfl
  · have hb : b ∈ Set.Iio a := hgt
    rw [hab] at hb
    exact absurd hb (lt_irrefl b)

private noncomputable def orderIsoOpensInitialSeg (X : Type*) [LinearOrder X] [WellFoundedLT X] :
    @OrderIso (WithTop X) (@Opens X (initialSegTopSpace X)) _ _ := by
  classical
  let _ : TopologicalSpace X := initialSegTopSpace X
  exact
    { toFun := fun x ↦ match x with
        | some a => ⟨Set.Iio a, Or.inl ⟨a, rfl⟩⟩
        | ⊤ => ⊤
      invFun := fun U ↦
        if h : ∃ a : X, (U : Set X) = Set.Iio a then WithTop.some (Classical.choose h) else ⊤
      left_inv := fun x ↦ by
        cases x with
        | top =>
          have hnot : ¬ ∃ a : X, (Set.univ : Set X) = Set.Iio a := by
            rintro ⟨a, ha⟩
            have ha_mem : a ∈ Set.Iio a := ha ▸ Set.mem_univ a
            exact lt_irrefl a ha_mem
          simp only [Opens.coe_top, hnot, ↓reduceDIte]
        | coe a =>
          have hex : ∃ b : X, ((⟨Set.Iio a, Or.inl ⟨a, rfl⟩⟩ : Opens X) : Set X) = Set.Iio b :=
            ⟨a, rfl⟩
          simp only [hex, ↓reduceDIte]
          exact congrArg WithTop.some (set_Iio_injective (Classical.choose_spec hex).symm)
      right_inv := fun U ↦ by
        rcases U.isOpen with ⟨a, ha⟩ | huniv
        · have hex : ∃ b : X, (U : Set X) = Set.Iio b := ⟨a, ha⟩
          ext x
          simp only [hex, ↓reduceDIte]
          exact Set.ext_iff.mp (Classical.choose_spec hex).symm x
        · have hnot : ¬ ∃ b : X, (Set.univ : Set X) = Set.Iio b := by
            rintro ⟨b, hb⟩
            have hb_mem : b ∈ Set.Iio b := hb ▸ Set.mem_univ b
            exact lt_irrefl b hb_mem
          ext x
          simp only [huniv, hnot, ↓reduceDIte, Opens.coe_top]
      map_rel_iff' := fun {x y} ↦ by
        cases x with
        | top =>
          cases y with
          | top =>
            change (⊤ : Opens X) ≤ ⊤ ↔ (⊤ : WithTop X) ≤ ⊤
            simp only [le_refl]
          | coe b =>
            change (⊤ : Opens X) ≤ ⟨Set.Iio b, Or.inl ⟨b, rfl⟩⟩ ↔ (⊤ : WithTop X) ≤ WithTop.some b
            simp only [top_le_iff, WithTop.coe_ne_top, iff_false]
            intro htop
            have hb_mem : b ∈ (⊤ : Opens X) := trivial
            rw [← htop] at hb_mem
            exact lt_irrefl b hb_mem
        | coe a =>
          cases y with
          | top =>
            change (⟨Set.Iio a, Or.inl ⟨a, rfl⟩⟩ : Opens X) ≤ ⊤ ↔ WithTop.some a ≤ (⊤ : WithTop X)
            simp only [le_top]
          | coe b =>
            change (⟨Set.Iio a, Or.inl ⟨a, rfl⟩⟩ : Opens X) ≤ ⟨Set.Iio b, Or.inl ⟨b, rfl⟩⟩ ↔
              WithTop.some a ≤ WithTop.some b
            simp only [WithTop.coe_le_coe]
            constructor
            · intro hsub
              change Set.Iio a ⊆ Set.Iio b at hsub
              refine le_of_not_gt fun hba ↦ ?_
              have hb_mem : b ∈ Set.Iio b := hsub hba
              exact lt_irrefl b hb_mem
            · intro hab z hz
              exact lt_of_lt_of_le hz hab }

@[instance_reducible]
private noncomputable def frameOfOrderIsoOpens {α X : Type*} [CompleteLattice α]
    [TopologicalSpace X] (eX : α ≃o Opens X) : Order.Frame α where
  himp a b := eX.symm (eX a ⇨ eX b)
  le_himp_iff a b c := by
    rw [← eX.map_rel_iff, eX.apply_symm_apply, le_himp_iff, ← map_inf, eX.map_rel_iff]
  compl a := eX.symm (eX a)ᶜ
  himp_bot a := by
    apply eX.injective
    simp [map_bot, himp_bot]

@[instance_reducible]
private noncomputable def orderBotOfWellFoundedLT (X : Type*) [LinearOrder X] [WellFoundedLT X]
    [Nonempty X] : OrderBot X where
  bot := wellFounded_lt.min Set.univ Set.univ_nonempty
  bot_le _ := le_of_not_gt fun hlt ↦
    wellFounded_lt.not_lt_min Set.univ trivial hlt

private theorem mk_withTop_ord_toType {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) :
    Cardinal.mk (WithTop κ.ord.ToType) = κ := by
  change Cardinal.mk (Option κ.ord.ToType) = κ
  rw [Cardinal.mk_option, Cardinal.mk_ord_toType κ, Cardinal.add_one_eq hκ]

private theorem exists_isSpatial_of_aleph0_le {kap : Cardinal.{u}}
    (hinf_kap : Cardinal.aleph0 ≤ kap) :
    ∃ (C : Type u) (_ : Order.Frame C), IsSpatial C ∧ Cardinal.mk C = kap := by
  have hne_X : Nonempty kap.ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp (by
      rw [Cardinal.mk_ord_toType]
      exact ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hinf_kap))
  let _ : OrderBot kap.ord.ToType := orderBotOfWellFoundedLT kap.ord.ToType
  let C : Type u := WithTop kap.ord.ToType
  let _ : CompleteLattice C := completeLatticeOfWellFoundedLT C
  let _ : TopologicalSpace kap.ord.ToType := initialSegTopSpace kap.ord.ToType
  let _ : Order.Frame C := frameOfOrderIsoOpens (orderIsoOpensInitialSeg kap.ord.ToType)
  have hsp_C : IsSpatial C :=
    (PaperLib.Order.isSpatial_iff_exists_orderIso_opens C).mpr
      ⟨kap.ord.ToType, initialSegTopSpace kap.ord.ToType,
       ⟨orderIsoOpensInitialSeg kap.ord.ToType⟩⟩
  exact ⟨C, inferInstance, hsp_C, mk_withTop_ord_toType hinf_kap⟩

private theorem mk_prod_eq_right_of_aleph0_le {K C : Type u} {lam kap : Cardinal.{u}}
    (hinf_lam : Cardinal.aleph0 ≤ lam) (hle : lam ≤ kap)
    (hcardK : Cardinal.mk K = lam) (hcardC : Cardinal.mk C = kap) :
    Cardinal.mk (K × C) = kap := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hcardK, hcardC,
    Cardinal.mul_eq_right (le_trans hinf_lam hle) hle
      (ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hinf_lam))]

/-- For every infinite cardinal $\kappa$, the closed ordinal segment $C_\kappa = [0, \kappa]$
(`Set.Iic κ.ord`) has cardinality $\kappa$. -/
theorem mk_ordinal_Iic_card {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ) :
    Cardinal.mk (Set.Iic κ.ord) = Cardinal.lift.{u + 1} κ := by
  have hequiv : Set.Iic κ.ord ≃ Set.Iio κ.ord ⊕ PUnit.{u + 1} :=
    { toFun := fun x ↦ by
        classical
        exact if h : x.1 < κ.ord then Sum.inl ⟨x.1, h⟩ else Sum.inr PUnit.unit
      invFun := fun z ↦ match z with
        | Sum.inl y => ⟨y.1, Set.mem_Iic.mpr y.2.le⟩
        | Sum.inr _ => ⟨κ.ord, Set.mem_Iic.mpr le_rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        classical
        by_cases h : x < κ.ord
        · simp [h]
        · have heq : x = κ.ord := le_antisymm hx (not_lt.mp h)
          subst heq
          simp
      right_inv := fun z ↦ by
        classical
        cases z with
        | inl y =>
          dsimp
          by_cases h : (y : Ordinal.{u}) < κ.ord
          · simp [h]
          · exact absurd (Set.mem_Iio.mp y.2) h
        | inr _ =>
          simp }
  rw [Cardinal.mk_congr hequiv, Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_one,
    Ordinal.cardinalMk_Iio κ.ord, Cardinal.card_ord κ]
  simp only [Cardinal.lift_lift]
  rw [← Cardinal.lift_one.{u, u + 1}, ← Cardinal.lift_add, Cardinal.add_one_eq hκ]

/-- **Upward Propagation for $\mathrm{NSpec}_{\mathrm{mc}}$ (`prop:mc-upward`)**: if
$\lambda \in \mathrm{NSpec}_{\mathrm{mc}}$ and $\lambda \le \kappa$, then
$\kappa \in \mathrm{NSpec}_{\mathrm{mc}}$. -/
theorem nSpec_mc_upward {lam kap : Cardinal.{u}} (hlam : lam ∈ NSpec_mc.{u}) (hle : lam ≤ kap) :
    kap ∈ NSpec_mc.{u} := by
  obtain ⟨hinf_lam, K, instCL, instMC, hcardK, hnsK⟩ := hlam
  obtain ⟨C, instFrC, _, hcardC⟩ := exists_isSpatial_of_aleph0_le (le_trans hinf_lam hle)
  exact ⟨le_trans hinf_lam hle, K × C, inferInstance, inferInstance,
    mk_prod_eq_right_of_aleph0_le hinf_lam hle hcardK hcardC,
    not_quasiSober_withScott_prod_of_left hnsK⟩

/-- **Upward Propagation for $\mathrm{NSpec}_{\mathrm{fr}}$ (`prop:mc-upward`)**: if
$\lambda \in \mathrm{NSpec}_{\mathrm{fr}}$ and $\lambda \le \kappa$, then
$\kappa \in \mathrm{NSpec}_{\mathrm{fr}}$. -/
theorem nSpec_fr_upward {lam kap : Cardinal.{u}} (hlam : lam ∈ NSpec_fr.{u}) (hle : lam ≤ kap) :
    kap ∈ NSpec_fr.{u} := by
  obtain ⟨hinf_lam, K, instFr, hcardK, hnsK⟩ := hlam
  obtain ⟨C, instFrC, _, hcardC⟩ := exists_isSpatial_of_aleph0_le (le_trans hinf_lam hle)
  exact ⟨le_trans hinf_lam hle, K × C, inferInstance,
    mk_prod_eq_right_of_aleph0_le hinf_lam hle hcardK hcardC,
    not_quasiSober_withScott_prod_of_left hnsK⟩

/-- **Upward Propagation for $\mathrm{NSpec}_{\mathrm{sp}}$ (`prop:mc-upward`)**: if
$\lambda \in \mathrm{NSpec}_{\mathrm{sp}}$ and $\lambda \le \kappa$, then
$\kappa \in \mathrm{NSpec}_{\mathrm{sp}}$. -/
theorem nSpec_sp_upward {lam kap : Cardinal.{u}} (hlam : lam ∈ NSpec_sp.{u}) (hle : lam ≤ kap) :
    kap ∈ NSpec_sp.{u} := by
  obtain ⟨hinf_lam, K, instFr, hspK, hcardK, hnsK⟩ := hlam
  obtain ⟨C, instFrC, hspC, hcardC⟩ := exists_isSpatial_of_aleph0_le (le_trans hinf_lam hle)
  exact ⟨le_trans hinf_lam hle, K × C, inferInstance, inferInstance,
    mk_prod_eq_right_of_aleph0_le hinf_lam hle hcardK hcardC,
    not_quasiSober_withScott_prod_of_left hnsK⟩

/-- Tail characterization for $\mathrm{NSpec}_{\mathrm{mc}}$ (`eq:mc-spectrum-tail`): whenever
$\mathrm{NSpec}_{\mathrm{mc}}$ is nonempty,
$\mathrm{NSpec}_{\mathrm{mc}} = [\mathfrak{s}_{\mathrm{mc}}, \infty)$. -/
theorem nSpec_mc_eq_Ici_s_mc (hne : NSpec_mc.{u}.Nonempty) :
    NSpec_mc.{u} = Set.Ici s_mc.{u} := by
  ext κ
  simp only [mem_Ici]
  exact ⟨fun hκ ↦ csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hκ,
    fun hle ↦ nSpec_mc_upward (csInf_mem hne) hle⟩

/-- Tail characterization for $\mathrm{NSpec}_{\mathrm{fr}}$ (Section 7.1): whenever
$\mathrm{NSpec}_{\mathrm{fr}}$ is nonempty,
$\mathrm{NSpec}_{\mathrm{fr}} = [\mathfrak{s}_{\mathrm{fr}}, \infty)$. -/
theorem nSpec_fr_eq_Ici_s_fr (hne : NSpec_fr.{u}.Nonempty) :
    NSpec_fr.{u} = Set.Ici s_fr.{u} := by
  ext κ
  simp only [mem_Ici]
  exact ⟨fun hκ ↦ csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hκ,
    fun hle ↦ nSpec_fr_upward (csInf_mem hne) hle⟩

/-- Tail characterization for $\mathrm{NSpec}_{\mathrm{sp}}$ (Section 7.1): whenever
$\mathrm{NSpec}_{\mathrm{sp}}$ is nonempty,
$\mathrm{NSpec}_{\mathrm{sp}} = [\mathfrak{s}_{\mathrm{sp}}, \infty)$. -/
theorem nSpec_sp_eq_Ici_s_sp (hne : NSpec_sp.{u}.Nonempty) :
    NSpec_sp.{u} = Set.Ici s_sp.{u} := by
  ext κ
  simp only [mem_Ici]
  exact ⟨fun hκ ↦ csInf_le ⟨0, fun _ _ ↦ zero_le⟩ hκ,
    fun hle ↦ nSpec_sp_upward (csInf_mem hne) hle⟩

end Papers.arxiv_2609_19612
