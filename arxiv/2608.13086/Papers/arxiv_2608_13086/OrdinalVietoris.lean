module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqiang Yang, Nada Wu, "Axioms of
   Continuous Separation", arXiv:2608.13086, https://arxiv.org/abs/2608.13086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13086.Defs
public import Papers.arxiv_2608_13086.OptVietoris
public import Papers.arxiv_2608_13086.Basic
public import Mathlib.SetTheory.Ordinal.Topology
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Ordinal

import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Vietoris Hyperspaces of Ordinal Spaces

Formalizes §7a of Yang & Wu ("Axioms of Continuous Separation"): `max-continuous`, `continuity-2`,
`ordinal-T_2`, `partition`, `continuity-1`, and the non-extension remark for $l_2$.
- `max-continuous` (L1204–1229): `ordSup`, `ordMin`, `continuous_ordSup`, `continuous_ordMin`.
- `continuity-2` (L1232–1285): `OrdUpperDom`, `ordIcc`, `closedIic/Ici`, `continuous_ord*`.
- `ordinal-T_2` (L1288–1352): `OrdT2d`, `exists_continuous_ordT2_split/ct2Map`.
- `partition` (L1356–1377): `ordLeft`, `ordRight`, `ordMid`, `isOpen_ord*`, `isClopen_ord*`.
- `continuity-1` (L1379–1415): `ordCutLeft/Right`, `continuous_ordCutLeft/Right`,
  `ordCutLeftNonemptyDom`, `ordCutLeftExt`, `not_continuous_ordCutLeftExt`.
-/

public section

namespace Papers.arxiv_2608_13086

open Cardinal Filter Function Ordinal Set TopologicalSpace Topology
open TopologicalSpace.NonemptyCloseds
open TopologicalSpace.NonemptyCloseds.VietorisSubspace
  (upperOpen lowerOpen isOpen_upperOpen isOpen_lowerOpen mem_upperOpen_iff mem_lowerOpen_iff
    isTopologicalBasis_splitOpen splitOpen_def)

/-! ### Order-Topology Helpers on Ordinal Initial Segments -/
section OrdinalIntervals

/-- Every initial closed interval `Set.Iic x` in `Set.Iio α` is open. -/
theorem isOpen_Iic_ord {α : Ordinal} (x : Set.Iio α) : IsOpen (Set.Iic x) :=
  (show Set.Iic x = Subtype.val ⁻¹' Iio (x.1 + 1) by ext y; exact show y.1 ≤ x.1 ↔ y.1 < x.1 + 1
    from Order.lt_add_one_iff.symm).symm ▸ isOpen_Iio.preimage continuous_subtype_val

/-- Every initial closed interval `Set.Iic x` in `Set.Iio α` is clopen. -/
theorem isClopen_Iic_ord {α : Ordinal} (x : Set.Iio α) : IsClopen (Set.Iic x) :=
  ⟨isClosed_Iic, isOpen_Iic_ord x⟩

/-- In `Set.Iio α`, `Set.Ici c` is open whenever `c.1` is not a limit ordinal. -/
theorem isOpen_Ici_of_not_isSuccLimit {α : Ordinal} (c : Set.Iio α)
    (hc : ¬ Order.IsSuccLimit c.1) : IsOpen (Set.Ici c) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit c.1 with h0 | ⟨γ, hγ⟩ | hlim
  · exact (Set.eq_univ_of_forall (s := Set.Ici c) fun y ↦
      show c.1 ≤ y.1 from h0 ▸ zero_le).symm ▸ isOpen_univ
  · exact (show Set.Ici c = Subtype.val ⁻¹' Ioi γ by ext y; exact show c.1 ≤ y.1 ↔ γ < y.1
      from hγ ▸ Order.succ_le_iff).symm ▸ isOpen_Ioi.preimage continuous_subtype_val
  · exact absurd hlim hc

private lemma exists_Ioc_subset_of_isOpen {α : Ordinal} {U : Set (Set.Iio α)} (hU : IsOpen U)
    {x : Set.Iio α} (hxU : x ∈ U) (hx0 : 0 < x.1) : ∃ z < x, Set.Ioc z x ⊆ U :=
  (nhdsLE_basis_of_exists_lt ⟨⟨0, hx0.trans x.2⟩, hx0⟩).mem_iff.mp
    (nhdsWithin_le_nhds (hU.mem_nhds hxU))

private lemma continuous_of_upper_lower {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    {g : Z → VietorisCloseds X} (hu : ∀ U, IsOpen U → ∀ z₀, (g z₀ : Set X) ⊆ U →
      ∃ W, W ⊆ {z | (g z : Set X) ⊆ U} ∧ IsOpen W ∧ z₀ ∈ W)
    (hl : ∀ V, IsOpen V → ∀ z₀, ((g z₀ : Set X) ∩ V).Nonempty →
      ∃ W, W ⊆ {z | ((g z : Set X) ∩ V).Nonempty} ∧ IsOpen W ∧ z₀ ∈ W) : Continuous g := by
  rw [isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩; rw [splitOpen_def, preimage_inter, preimage_iInter]
  refine (isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_).inter
    (isOpen_iInter_of_finite fun i ↦ isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_)
  · simpa only [subset_def, mem_preimage, mem_upperOpen_iff, mem_ofPred_eq] using
      hu U₀ hU₀ z (mem_upperOpen_iff.mp hz)
  · simpa only [subset_def, mem_preimage, mem_lowerOpen_iff, mem_ofPred_eq] using
      hl (U i) (hU i) z (mem_lowerOpen_iff.mp hz)

private lemma continuousAt_of_open_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U)
    (g : U → Y) (hg : Continuous g) (hfg : ∀ p : U, f p.1 = g p) : ContinuousAt f x₀ :=
  (continuousOn_iff_continuous_domRestrict.mpr <|
    (show U.domRestrict f = g from funext hfg) ▸ hg).continuousAt (hU.mem_nhds hx₀)

private lemma contFst {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {S : Set (A × B)} :
    Continuous fun p : S ↦ p.1.1 := continuous_fst.comp continuous_subtype_val
private lemma contSnd {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {S : Set (A × B)} :
    Continuous fun p : S ↦ p.1.2 := continuous_snd.comp continuous_subtype_val

end OrdinalIntervals

/-! ### Continuity of $\sup$ and $\min$ (`max-continuous`) -/
section MaxContinuous

private lemma bddAbove_val_image (α : Ordinal) (A : VietorisCloseds (Set.Iio α)) :
    BddAbove (Subtype.val '' (A : Set (Set.Iio α))) := ⟨α, fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2.le⟩

/-- Supremum of a nonempty closed subset $A \in \mathrm{Cld}(\alpha)$, valued in $\alpha + 1$. -/
noncomputable def ordSup (α : Ordinal) (A : VietorisCloseds (Set.Iio α)) : Set.Iio (α + 1) :=
  ⟨sSup (Subtype.val '' (A : Set (Set.Iio α))), Order.lt_add_one_iff.mpr
    (csSup_le (A.nonempty.image Subtype.val) fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2.le)⟩
theorem ordSup_def (α : Ordinal) (A : VietorisCloseds (Set.Iio α)) :
    (ordSup α A).1 = sSup (Subtype.val '' (A : Set (Set.Iio α))) := by rfl
theorem le_ordSup {α : Ordinal} (A : VietorisCloseds (Set.Iio α)) {x : Set.Iio α} (hx : x ∈ A) :
    x.1 ≤ (ordSup α A).1 := le_csSup (bddAbove_val_image α A) ⟨x, hx, rfl⟩
theorem ordSup_le_iff {α : Ordinal} (A : VietorisCloseds (Set.Iio α)) (γ : Ordinal) :
    (ordSup α A).1 ≤ γ ↔ ∀ x ∈ A, x.1 ≤ γ := by
  simp [ordSup_def, csSup_le_iff (bddAbove_val_image α A) (A.nonempty.image Subtype.val)]
theorem lt_ordSup_iff {α : Ordinal} (A : VietorisCloseds (Set.Iio α)) (γ : Ordinal) :
    γ < (ordSup α A).1 ↔ ∃ x ∈ A, γ < x.1 := by rw [← not_le, ordSup_le_iff]; push Not; rfl

/-- If `ordSup α A < α`, then `ordSup α A` belongs to $A$ (hence is $\max A$). -/
theorem ordSup_mem_of_lt {α : Ordinal} (A : VietorisCloseds (Set.Iio α))
    (hlt : (ordSup α A).1 < α) :
    (⟨(ordSup α A).1, hlt⟩ : Set.Iio α) ∈ (A : Set (Set.Iio α)) := by
  by_contra hm
  obtain ⟨z, hzm, hzsub⟩ := exists_Ioc_subset_of_isOpen A.isClosed.isOpen_compl hm <|
    pos_iff_ne_zero.mpr fun h0 ↦ let ⟨y, hy⟩ := A.nonempty
      hm ((Subtype.ext ((le_ordSup A hy).trans h0.le |>.antisymm zero_le |>.trans h0.symm) :
        y = ⟨(ordSup α A).1, hlt⟩) ▸ hy)
  exact hzm.not_ge ((ordSup_le_iff A z.1).mpr fun y hy ↦
    le_of_not_gt fun h' ↦ hzsub ⟨h', le_ordSup A hy⟩ hy)

/-- Lemma `max-continuous` (first part): `ordSup α : Cld(α) → α + 1` is continuous. -/
theorem continuous_ordSup (α : Ordinal) : Continuous (ordSup α) :=
  OrderTopology.continuous_iff.mpr fun b ↦ ⟨(show ordSup α ⁻¹' Ioi b =
      lowerOpen (Subtype.val ⁻¹' Ioi b.1) by
        ext A; simp [lt_ordSup_iff, ← Subtype.coe_lt_coe, Set.Nonempty]).symm ▸
      isOpen_lowerOpen (isOpen_Ioi.preimage continuous_subtype_val), by
    rcases Ordinal.zero_or_succ_or_isSuccLimit b.1 with hb0 | ⟨γ, hγ⟩ | _
    · exact (eq_empty_of_forall_notMem (s := ordSup α ⁻¹' Iio b) fun _ h ↦
        not_lt.mpr (Subtype.coe_le_coe.mp (hb0 ▸ zero_le)) h).symm ▸ isOpen_empty
    · exact (show ordSup α ⁻¹' Iio b = upperOpen (Subtype.val ⁻¹' Iio (γ + 1)) by
        ext A; simp [← Subtype.coe_lt_coe, ← hγ, Order.lt_add_one_iff, ordSup_le_iff,
          subset_def]).symm ▸ isOpen_upperOpen (isOpen_Iio.preimage continuous_subtype_val)
    · exact isOpen_iff_forall_mem_open.mpr fun A (hA : (ordSup α A).1 < b.1) ↦
        ⟨upperOpen (Subtype.val ⁻¹' Iio ((ordSup α A).1 + 1)), fun _ hB ↦
          ((ordSup_le_iff _ _).mpr fun _ hx ↦ Order.lt_add_one_iff.mp (hB hx)).trans_lt hA,
          isOpen_upperOpen (isOpen_Iio.preimage continuous_subtype_val),
          fun _ hx ↦ Order.lt_add_one_iff.mpr (le_ordSup A hx)⟩⟩

/-- Minimum of a nonempty closed subset $A \in \mathrm{Cld}(\alpha)$, valued in $\alpha$. -/
noncomputable def ordMin (α : Ordinal) (A : VietorisCloseds (Set.Iio α)) : Set.Iio α :=
  ⟨sInf (Subtype.val '' (A : Set (Set.Iio α))),
    let ⟨y, _, hy_eq⟩ := csInf_mem (A.nonempty.image Subtype.val); hy_eq ▸ y.2⟩
theorem ordMin_def (α : Ordinal) (A : VietorisCloseds (Set.Iio α)) :
    (ordMin α A).1 = sInf (Subtype.val '' (A : Set (Set.Iio α))) := by rfl
theorem ordMin_mem {α : Ordinal} (A : VietorisCloseds (Set.Iio α)) :
    ordMin α A ∈ (A : Set (Set.Iio α)) :=
  let ⟨y, hy, e⟩ := csInf_mem (A.nonempty.image Subtype.val)
  (Subtype.ext e : y = ordMin α A) ▸ hy
theorem ordMin_le {α : Ordinal} (A : VietorisCloseds (Set.Iio α)) {x : Set.Iio α} (hx : x ∈ A) :
    ordMin α A ≤ x :=
  Subtype.coe_le_coe.mp (ordMin_def α A ▸ csInf_le (OrderBot.bddBelow _) ⟨x, hx, rfl⟩)
theorem le_ordMin_iff {α : Ordinal} (A : VietorisCloseds (Set.Iio α)) (x : Set.Iio α) :
    x ≤ ordMin α A ↔ ∀ y ∈ A, x ≤ y :=
  ⟨fun h _ hy ↦ h.trans (ordMin_le A hy), fun h ↦ h _ (ordMin_mem A)⟩
theorem ordMin_lt_iff {α : Ordinal} (A : VietorisCloseds (Set.Iio α)) (x : Set.Iio α) :
    ordMin α A < x ↔ ∃ y ∈ A, y < x := by rw [← not_le, le_ordMin_iff]; push Not; rfl

/-- Lemma `max-continuous` (second part): `ordMin α : Cld(α) → α` is continuous. -/
theorem continuous_ordMin (α : Ordinal) : Continuous (ordMin α) :=
  OrderTopology.continuous_iff.mpr fun b ↦ ⟨(show ordMin α ⁻¹' Ioi b = upperOpen (Ioi b) by
      ext A; simp only [mem_preimage, mem_Ioi, mem_upperOpen_iff, subset_def]
      exact ⟨fun h _ hy ↦ h.trans_le (ordMin_le A hy), fun h ↦ h _ (ordMin_mem A)⟩).symm ▸
    isOpen_upperOpen isOpen_Ioi, (show ordMin α ⁻¹' Iio b = lowerOpen (Iio b) by
      ext A; simp [ordMin_lt_iff, Set.Nonempty]).symm ▸ isOpen_lowerOpen isOpen_Iio⟩

end MaxContinuous

/-! ### Continuity of Closed Interval Maps (`continuity-2`) -/
section ContinuityTwo

/-- Domain $\{(x, y) \in \alpha^2 \mid x \le y\}$ ($\mathcal{T}_2^d(\alpha) \cup \Delta$). -/
def OrdUpperDom (α : Ordinal) : Set (Set.Iio α × Set.Iio α) := {p | p.1 ≤ p.2}
theorem ordUpperDom_def (α : Ordinal) :
    OrdUpperDom α = {p : Set.Iio α × Set.Iio α | p.1 ≤ p.2} := by rfl
@[simp] theorem mem_ordUpperDom_iff {α : Ordinal} {p : Set.Iio α × Set.Iio α} :
    p ∈ OrdUpperDom α ↔ p.1 ≤ p.2 := by rfl

/-- Closed interval $[x, y]$ in $\mathrm{Cld}(\alpha)$ for $(x, y) \in \mathrm{OrdUpperDom}$. -/
def ordIcc (α : Ordinal) (p : OrdUpperDom α) : VietorisCloseds (Set.Iio α) :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨Icc p.1.1 p.1.2, isClosed_Icc⟩, nonempty_Icc.mpr (mem_ordUpperDom_iff.mp p.2)⟩
theorem ordIcc_def (α : Ordinal) (p : OrdUpperDom α) : ordIcc α p =
    VietorisCloseds.ofNonemptyCloseds
      ⟨⟨Icc p.1.1 p.1.2, isClosed_Icc⟩, nonempty_Icc.mpr (mem_ordUpperDom_iff.mp p.2)⟩ := by rfl
@[simp] theorem coe_ordIcc (α : Ordinal) (p : OrdUpperDom α) :
    (ordIcc α p : Set (Set.Iio α)) = Set.Icc p.1.1 p.1.2 := by rfl
@[simp] theorem mem_ordIcc_iff {α : Ordinal} {p : OrdUpperDom α} {z : Set.Iio α} :
    z ∈ ordIcc α p ↔ p.1.1 ≤ z ∧ z ≤ p.1.2 := by rfl

/-- Closed initial interval $[0, x]$ in $\mathrm{Cld}(\alpha)$. -/
def closedIic {α : Ordinal} (x : Set.Iio α) : VietorisCloseds (Set.Iio α) :=
  VietorisCloseds.ofNonemptyCloseds ⟨⟨Iic x, isClosed_Iic⟩, nonempty_Iic⟩
theorem closedIic_def {α : Ordinal} (x : Set.Iio α) : closedIic x =
    VietorisCloseds.ofNonemptyCloseds ⟨⟨Iic x, isClosed_Iic⟩, nonempty_Iic⟩ := by rfl
@[simp] theorem coe_closedIic {α : Ordinal} (x : Set.Iio α) :
    (closedIic x : Set (Set.Iio α)) = Set.Iic x := by rfl
@[simp] theorem mem_closedIic_iff {α : Ordinal} {x z : Set.Iio α} :
    z ∈ closedIic x ↔ z ≤ x := by rfl

/-- Closed terminal interval $[x, \alpha)$ in $\mathrm{Cld}(\alpha)$. -/
def closedIci {α : Ordinal} (x : Set.Iio α) : VietorisCloseds (Set.Iio α) :=
  VietorisCloseds.ofNonemptyCloseds ⟨⟨Ici x, isClosed_Ici⟩, nonempty_Ici⟩
theorem closedIci_def {α : Ordinal} (x : Set.Iio α) : closedIci x =
    VietorisCloseds.ofNonemptyCloseds ⟨⟨Ici x, isClosed_Ici⟩, nonempty_Ici⟩ := by rfl
@[simp] theorem coe_closedIci {α : Ordinal} (x : Set.Iio α) :
    (closedIci x : Set (Set.Iio α)) = Set.Ici x := by rfl
@[simp] theorem mem_closedIci_iff {α : Ordinal} {x z : Set.Iio α} :
    z ∈ closedIci x ↔ x ≤ z := by rfl

theorem isUpperSet_closedIci {α : Ordinal} (x : Set.Iio α) :
    IsUpperSet (closedIci x : Set (Set.Iio α)) := fun _ _ hxy hx ↦ hx.trans hxy
theorem isLowerSet_closedIic {α : Ordinal} (x : Set.Iio α) :
    IsLowerSet (closedIic x : Set (Set.Iio α)) := fun _ _ hxy hx ↦ hxy.trans hx

/-- Every closed upper set $A \in \mathrm{Cld}(\alpha)$ equals `closedIci (ordMin α A)`. -/
theorem eq_closedIci_of_isUpperSet {α : Ordinal} {A : VietorisCloseds (Set.Iio α)}
    (hA : IsUpperSet (A : Set (Set.Iio α))) : A = closedIci (ordMin α A) :=
  SetLike.coe_injective <| Set.ext fun _ ↦ ⟨(ordMin_le A ·), (hA · (ordMin_mem A))⟩

/-- For a proper closed lower set $A$ with $z \notin A$, `ordSup α A < z < α`. -/
theorem ordSup_lt_of_isLowerSet {α : Ordinal} {A : VietorisCloseds (Set.Iio α)}
    (hA : IsLowerSet (A : Set (Set.Iio α))) {z : Set.Iio α} (hz : z ∉ (A : Set (Set.Iio α))) :
    (ordSup α A).1 < z.1 :=
  lt_of_le_of_ne ((ordSup_le_iff A z.1).mpr fun _ ha ↦ le_of_not_gt fun h ↦ hz (hA h.le ha))
    fun e ↦ hz ((Subtype.ext e : (⟨(ordSup α A).1, e ▸ z.2⟩ : Set.Iio α) = z) ▸
      ordSup_mem_of_lt A (e ▸ z.2))

/-- Every proper closed lower set $A \in \mathrm{Cld}(\alpha)$ equals `[0, ordSup α A]`. -/
theorem eq_closedIic_of_isLowerSet {α : Ordinal} {A : VietorisCloseds (Set.Iio α)}
    (hA : IsLowerSet (A : Set (Set.Iio α))) (hlt : (ordSup α A).1 < α) :
    A = closedIic ⟨(ordSup α A).1, hlt⟩ := SetLike.coe_injective <| Set.ext fun _ ↦
  ⟨fun hx ↦ le_ordSup A hx, fun hx ↦ hA hx (ordSup_mem_of_lt A hlt)⟩

/-- Lemma `continuity-2` (main): $I(x, y) = [x, y]$ is continuous on `OrdUpperDom α`. -/
theorem continuous_ordIcc (α : Ordinal) : Continuous (ordIcc α) := by
  refine continuous_of_upper_lower (fun U hU ⟨⟨x₀, y₀⟩, hxy₀⟩ hmem ↦ ?_)
    fun V hV ⟨_, _⟩ hmem ↦ ?_
  · by_cases hx0 : x₀.1 = 0
    · exact ⟨{p | p.1.2 ≤ y₀}, fun _ hy _ ⟨hxt, hty⟩ ↦ hmem ⟨(Subtype.coe_le_coe.mpr
          (hx0 ▸ zero_le)).trans hxt, hty.trans hy⟩,
        (isOpen_Iic_ord y₀).preimage contSnd, le_refl y₀⟩
    · obtain ⟨z₀, hz₀, hzsub⟩ := exists_Ioc_subset_of_isOpen hU
        (hmem ⟨le_rfl, mem_ordUpperDom_iff.mp hxy₀⟩) (pos_iff_ne_zero.mpr hx0)
      exact ⟨{p | z₀ < p.1.1 ∧ p.1.2 ≤ y₀}, fun _ ⟨hxz, hyy⟩ t ⟨hxt, hty⟩ ↦ (lt_or_ge t x₀).elim
        (fun h ↦ hzsub ⟨hxz.trans_le hxt, h.le⟩) fun h ↦ hmem ⟨h, hty.trans hyy⟩,
        (isOpen_Ioi.preimage contFst).inter ((isOpen_Iic_ord y₀).preimage contSnd),
        hz₀, le_refl y₀⟩
  · obtain ⟨z, ⟨hxz, hzy⟩, hzV⟩ := hmem
    rcases eq_or_lt_of_le hxz with rfl | hxz_lt
    · exact ⟨{p | p.1.1 ∈ V}, fun p h ↦ ⟨p.1.1, ⟨le_rfl, p.2⟩, h⟩, hV.preimage contFst, hzV⟩
    rcases eq_or_lt_of_le hzy with rfl | hzy_lt
    · exact ⟨{p | p.1.2 ∈ V}, fun p h ↦ ⟨p.1.2, ⟨p.2, le_rfl⟩, h⟩, hV.preimage contSnd, hzV⟩
    exact ⟨{p | p.1.1 < z ∧ z < p.1.2}, fun _ ⟨h₁, h₂⟩ ↦ ⟨z, ⟨h₁.le, h₂.le⟩, hzV⟩,
      (isOpen_Iio.preimage contFst).inter (isOpen_Ioi.preimage contSnd), hxz_lt, hzy_lt⟩

/-- Lemma `continuity-2` (initial intervals): $x \mapsto [0, x]$ is continuous. -/
theorem continuous_ordIic (α : Ordinal) : Continuous (fun x : Set.Iio α ↦ closedIic x) :=
  continuous_of_upper_lower (fun _ _ x₀ hmem ↦ ⟨Iic x₀, fun _ hxx₀ _ hzx ↦
      hmem (mem_closedIic_iff.mpr ((mem_closedIic_iff.mp hzx).trans (mem_Iic.mp hxx₀))),
    isOpen_Iic_ord x₀, mem_Iic.mpr le_rfl⟩)
    fun V hV _ ⟨y, hyx, hyV⟩ ↦ by
      rcases eq_or_lt_of_le (mem_closedIic_iff.mp hyx) with rfl | hyx_lt
      · exact ⟨V, fun z hzV ↦ ⟨z, mem_closedIic_iff.mpr le_rfl, hzV⟩, hV, hyV⟩
      · exact ⟨Ioi y, fun _ hxz ↦ ⟨y, mem_closedIic_iff.mpr (mem_Ioi.mp hxz).le, hyV⟩,
          isOpen_Ioi, mem_Ioi.mpr hyx_lt⟩

/-- Lemma `continuity-2` (terminal intervals): $x \mapsto [x, \alpha)$ is continuous. -/
theorem continuous_ordIci (α : Ordinal) : Continuous (fun x : Set.Iio α ↦ closedIci x) := by
  refine continuous_of_upper_lower (fun U hU x₀ hx₀ ↦ ?_)
    fun _ _ _ ⟨y, hxy, hyV⟩ ↦ ⟨Iic y, fun _ hzx ↦ ⟨y, hzx, hyV⟩, isOpen_Iic_ord y, hxy⟩
  by_cases hx0 : x₀.1 = 0
  · exact ⟨Iic x₀, fun _ hx _ hy ↦ hx₀ (Subtype.ext ((le_antisymm ((Subtype.coe_le_coe.mp
      hx).trans hx0.le) zero_le).trans hx0.symm) ▸ hy), isOpen_Iic_ord x₀, mem_Iic.mpr le_rfl⟩
  · obtain ⟨z, hzx, hzsub⟩ := exists_Ioc_subset_of_isOpen hU
      (hx₀ (mem_Ici.mpr le_rfl)) (pos_iff_ne_zero.mpr hx0)
    exact ⟨Ioc z x₀, fun _ ⟨hzx', _⟩ _ hxy ↦ (le_or_gt _ x₀).elim
      (fun h ↦ hzsub ⟨hzx'.trans_le hxy, h⟩) (fun h ↦ hx₀ h.le),
      isOpen_Ioi.inter (isOpen_Iic_ord x₀), hzx, le_rfl⟩

end ContinuityTwo

/-! ### Continuous Separation on Countable Ordinals (`ordinal-T_2`) -/
section OrdinalT2

/-- Strict upper-triangular domain $\{(x, y) \in \alpha^2 \mid x < y\}$. -/
def OrdT2d (α : Ordinal) : Set (Set.Iio α × Set.Iio α) := {p | p.1 < p.2}
theorem ordT2d_def (α : Ordinal) :
    OrdT2d α = {p : Set.Iio α × Set.Iio α | p.1 < p.2} := by rfl
@[simp] theorem mem_ordT2d_iff {α : Ordinal} {p : Set.Iio α × Set.Iio α} :
    p ∈ OrdT2d α ↔ p.1 < p.2 := by rfl

private lemma ici_union_iic_of_le_add_one {α : Ordinal} {a b : Set.Iio α} (h : a.1 ≤ b.1 + 1) :
    (Ici a : Set (Set.Iio α)) ∪ Iic b = Set.univ :=
  eq_univ_iff_forall.mpr fun z ↦ (le_or_gt z b).elim Or.inr fun hbz ↦
    Or.inl (Subtype.coe_le_coe.mp (h.trans (Order.add_one_le_of_lt hbz)))

private def OrdT2SplitProp (α : Ordinal) : Prop :=
  ∃ f : OrdT2d α → Set.Iio α × Set.Iio α, Continuous f ∧ ∀ p : OrdT2d α,
    p.1.1 < (f p).1 ∧ (f p).2 < p.1.2 ∧ ((Ici (f p).1 : Set (Set.Iio α)) ∪ Iic (f p).2 = Set.univ)

private def ordT2Restrict {α δ : Ordinal} (p : OrdT2d α) (h2 : p.1.2.1 < δ) : OrdT2d δ :=
  ⟨(⟨p.1.1.1, (Subtype.coe_lt_coe.mpr p.2).trans h2⟩, ⟨p.1.2.1, h2⟩), p.2⟩
private def ordLiftPair {δ α : Ordinal} (h : δ ≤ α) (q : Set.Iio δ × Set.Iio δ) :
    Set.Iio α × Set.Iio α := (⟨q.1.1, q.1.2.trans_le h⟩, ⟨q.2.1, q.2.2.trans_le h⟩)
private lemma ordLiftPair_spec {δ α : Ordinal} (h : δ ≤ α) {p : OrdT2d α} {h2 : p.1.2.1 < δ}
    {q : Set.Iio δ × Set.Iio δ} (hq : (ordT2Restrict p h2).1.1 < q.1 ∧
      q.2 < (ordT2Restrict p h2).1.2 ∧ ((Ici q.1 : Set (Set.Iio δ)) ∪ Iic q.2 = Set.univ)) :
    p.1.1 < (ordLiftPair h q).1 ∧ (ordLiftPair h q).2 < p.1.2 ∧
      ((Ici (ordLiftPair h q).1 : Set (Set.Iio α)) ∪ Iic (ordLiftPair h q).2 = Set.univ) :=
  ⟨hq.1, hq.2.1, eq_univ_iff_forall.mpr fun z ↦ if hz : z.1 < δ then
    (hq.2.2 ▸ mem_univ _ : (⟨z.1, hz⟩ : Set.Iio δ) ∈ (Ici q.1 : Set (Set.Iio δ)) ∪ Iic q.2)
    else Or.inl (Subtype.coe_le_coe.mp (q.1.2.le.trans (not_lt.mp hz)))⟩
private lemma continuous_ordLift {α δ : Ordinal} (h : δ ≤ α) {U : Set (OrdT2d α)}
    (hU : ∀ p : U, p.1.1.2.1 < δ) {g : OrdT2d δ → Set.Iio δ × Set.Iio δ} (hg : Continuous g) :
    Continuous fun p : U ↦ ordLiftPair h (g (ordT2Restrict p.1 (hU p))) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).comp <| hg.comp <|
      ((continuous_subtype_val.comp (contFst.comp continuous_subtype_val)).subtype_mk _
        |>.prodMk (continuous_subtype_val.comp (contSnd.comp continuous_subtype_val)
          |>.subtype_mk _)).subtype_mk _

private lemma ord_add_two (β : Ordinal) : β + 1 + 1 = β + 2 :=
  (add_assoc β 1 1).trans (by rw [one_add_one_eq_two])

private lemma ordT2SplitProp_succ_succ (β : Ordinal) (ih : OrdT2SplitProp (β + 1)) :
    OrdT2SplitProp (β + 2) := by
  classical
  obtain ⟨g, hg_cont, hg_spec⟩ := ih
  have hlt1 : β + 1 < β + 2 := ord_add_two β ▸ lt_add_one (β + 1)
  let top : Set.Iio (β + 2) × Set.Iio (β + 2) := (⟨β + 1, hlt1⟩, ⟨β, (lt_add_one β).trans hlt1⟩)
  refine ⟨fun p ↦ if hy : p.1.2.1 < β + 1 then ordLiftPair hlt1.le (g (ordT2Restrict p hy))
      else top, continuous_iff_continuousAt.mpr fun p₀ ↦ if hy₀ : p₀.1.2.1 < β + 1 then
        continuousAt_of_open_eq ((isOpen_Iio (a := top.1)).preimage contSnd) hy₀ _
          (continuous_ordLift hlt1.le (fun p ↦ p.2) hg_cont) fun p ↦ dite_eq_left p.2
      else continuousAt_of_open_eq ((isOpen_Ioi (a := top.2)).preimage contSnd)
        ((lt_add_one β).trans_le (not_lt.mp hy₀)) (fun _ ↦ top) continuous_const
        fun p ↦ dite_eq_right (not_lt.mpr (Order.add_one_le_of_lt p.2)), fun p ↦ ?_⟩
  dsimp only; split_ifs with hy
  · exact ordLiftPair_spec hlt1.le (hg_spec (ordT2Restrict p hy))
  · have hy_eq : p.1.2.1 = β + 1 := le_antisymm (Order.lt_add_one_iff.mp
      ((mem_Iio.mp p.1.2.2).trans_eq (ord_add_two β).symm)) (not_lt.mp hy)
    exact ⟨Subtype.coe_lt_coe.mp (show p.1.1.1 < β + 1 from hy_eq ▸ p.2),
      Subtype.coe_lt_coe.mp (show β < p.1.2.1 from hy_eq ▸ lt_add_one β),
      ici_union_iic_of_le_add_one le_rfl⟩

private lemma exists_seq_succ_cofinal {L : Ordinal} (hL : Order.IsSuccLimit L)
    (hcard : Ordinal.card L ≤ ℵ₀) : ∃ s : ℕ → Ordinal, s 0 = 0 ∧ StrictMono s ∧
      (∀ n, s n < L) ∧ (∀ n, ¬ Order.IsSuccLimit (s n)) ∧ ⨆ n, s n = L := by
  obtain ⟨g, hg⟩ := Ordinal.exists_isFundamentalSeq (by
    rw [Ordinal.cof_eq_aleph0_of_isSuccLimit hL
      (Cardinal.ord_aleph 1 ▸ Cardinal.lt_ord.mpr (Cardinal.lt_aleph_one_iff.mpr hcard)),
      Cardinal.ord_aleph0])
  let s : ℕ → Ordinal | 0 => 0 | k + 1 => (g ⟨k, natCast_lt_omega0 k⟩).1 + 1
  refine ⟨s, rfl, strictMono_nat_of_lt_succ (Nat.casesOn · (Order.lt_add_one_iff.mpr zero_le)
      fun k ↦ (Order.add_one_le_of_lt (Subtype.coe_lt_coe.mpr (hg.strictMono
        (Subtype.mk_lt_mk.mpr (Nat.cast_lt.mpr k.lt_succ_self))))).trans_lt (lt_add_one _)),
    (Nat.casesOn · hL.bot_lt fun _ ↦ hL.succ_lt (g _).2),
    (Nat.casesOn · Ordinal.not_isSuccLimit_zero fun k ↦
      show ¬ Order.IsSuccLimit ((g ⟨k, natCast_lt_omega0 k⟩).1 + 1) from
        Order.succ_eq_add_one (g ⟨k, natCast_lt_omega0 k⟩).1 ▸ Order.not_isSuccLimit_succ _),
    le_antisymm (Ordinal.iSup_le (Nat.casesOn · zero_le fun _ ↦ (hL.succ_lt (g _).2).le))
      ((hg.iSup_eq Ordinal.one_lt_omega0).symm.trans_le <| Ordinal.iSup_le fun ⟨x, hx⟩ ↦
        let ⟨n, hn⟩ := lt_omega0.mp hx
        (lt_add_one _).le.trans (hn ▸ Ordinal.le_iSup s (n + 1)))⟩

private lemma ordT2SplitProp_of_cofinal_interval {L α : Ordinal} (hL : Order.IsSuccLimit L)
    (hLα : L ≤ α) (hαL : α ≤ L + 1) (hLcard : Ordinal.card L ≤ ℵ₀)
    (ih : ∀ γ < α, OrdT2SplitProp γ) : OrdT2SplitProp α := by
  classical
  obtain ⟨s, hs0, hs_strict, hs_lt, hs_notsl, hs_sup⟩ := exists_seq_succ_cofinal hL hLcard
  choose g hg_cont hg_spec using fun n : ℕ ↦ ih (s (n + 2)) ((hs_lt (n + 2)).trans_le hLα)
  have hex_k (p : OrdT2d α) : ∃ k : ℕ, p.1.1.1 < s (k + 1) :=
    let ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (hs_sup.symm ▸ (Subtype.coe_lt_coe.mpr p.2).trans_le
      (Order.lt_add_one_iff.mp (p.1.2.2.trans_le hαL)))
    ⟨n, hn.trans (hs_strict (Nat.lt_succ_self n))⟩
  let idx (p : OrdT2d α) := Nat.find (hex_k p)
  have hidx_lt (p) : p.1.1.1 < s (idx p + 1) := Nat.find_spec (hex_k p)
  have hidx_le (p) : s (idx p) ≤ p.1.1.1 := match h : idx p with
    | 0 => hs0 ▸ zero_le
    | k + 1 => not_lt.mp <|
      Nat.find_min (hex_k p) (by change k < idx p; rw [h]; exact k.lt_succ_self)
  have hidx_eq {p : OrdT2d α} {n} (h1 : s n ≤ p.1.1.1) (h2 : p.1.1.1 < s (n + 1)) :
      idx p = n := le_antisymm (Nat.find_min' _ h2) (not_lt.mp fun h ↦
    (h1.trans_lt (hidx_lt p)).not_ge (hs_strict.monotone (Nat.succ_le_of_lt h)))
  let sn (k : ℕ) : Set.Iio α := ⟨s k, (hs_lt k).trans_le hLα⟩
  let f (p : OrdT2d α) := if hy : p.1.2.1 ≤ s (idx p + 1) then
    ordLiftPair ((hs_lt (idx p + 2)).trans_le hLα).le
      (g (idx p) (ordT2Restrict p (hy.trans_lt (hs_strict (Nat.lt_succ_self _)))))
    else (sn (idx p + 1), sn (idx p + 1))
  have hf_U {n : ℕ} {p : OrdT2d α} (hp1 : idx p = n) (hp2 : p.1.2.1 ≤ s (n + 1)) : f p =
      ordLiftPair ((hs_lt (n + 2)).trans_le hLα).le (g n (ordT2Restrict p
        (hp2.trans_lt (hs_strict (Nat.lt_succ_self _))))) := by subst hp1; exact dite_eq_left hp2
  refine ⟨f, continuous_iff_continuousAt.mpr fun p₀ ↦ ?_, fun p ↦ ?_⟩
  · let n := idx p₀
    have hOsn : IsOpen {p : OrdT2d α | sn n ≤ p.1.1} :=
      (isOpen_Ici_of_not_isSuccLimit (sn n) (hs_notsl n)).preimage contFst
    by_cases hy₀ : p₀.1.2.1 ≤ s (n + 1)
    · let U : Set (OrdT2d α) := {p | sn n ≤ p.1.1 ∧ p.1.2 ≤ sn (n + 1)}
      exact continuousAt_of_open_eq (U := U)
        (hOsn.inter ((isOpen_Iic_ord (sn (n + 1))).preimage contSnd)) ⟨hidx_le p₀, hy₀⟩ _
        (continuous_ordLift _ (U := U) (fun p ↦ (Subtype.coe_le_coe.mpr p.2.2).trans_lt
          (hs_strict (Nat.lt_succ_self _))) (hg_cont n))
        fun p ↦ hf_U (hidx_eq p.2.1 ((Subtype.coe_lt_coe.mpr p.1.2).trans_le p.2.2)) p.2.2
    · refine continuousAt_of_open_eq (hOsn.inter (((isOpen_Iio (a := sn (n + 1))).preimage
          contFst).inter ((isOpen_Ioi (a := sn (n + 1))).preimage contSnd)))
        ⟨hidx_le p₀, hidx_lt p₀, not_le.mp hy₀⟩ (fun _ ↦ (sn (n + 1), sn (n + 1)))
        continuous_const fun p ↦ ?_
      have hpn := hidx_eq p.2.1 p.2.2.1
      dsimp only [f]; rw [dite_eq_right (by rw [hpn]; exact not_le.mpr p.2.2.2)]; simp [hpn]
  · dsimp only [f]; split_ifs with hy
    · exact ordLiftPair_spec _ (hg_spec (idx p) _)
    · exact ⟨Subtype.coe_lt_coe.mp (hidx_lt p), Subtype.coe_lt_coe.mp (not_le.mp hy),
        ici_union_iic_of_le_add_one (lt_add_one _).le⟩

/-- Lemma `ordinal-T_2` (first part): for every countable ordinal $\alpha$, there is a continuous
splitting map $f^\alpha : \mathcal{T}_2^d(\alpha) \to \alpha^2$ separating $(x, y)$ by
$[f_1(x, y), \alpha) \cup [0, f_2(x, y)] = \alpha$. -/
theorem exists_continuous_ordT2_split (α : Ordinal) (hα : Ordinal.card α ≤ ℵ₀) :
    ∃ f : OrdT2d α → Set.Iio α × Set.Iio α, Continuous f ∧ ∀ p : OrdT2d α,
      p.1.1 < (f p).1 ∧ (f p).2 < p.1.2 ∧
        ((Set.Ici (f p).1 : Set (Set.Iio α)) ∪ Set.Iic (f p).2 = Set.univ) := by
  refine WellFoundedLT.induction (motive := fun α ↦ Ordinal.card α ≤ ℵ₀ → OrdT2SplitProp α)
    α (fun α ih hc ↦ ?_) hα
  have empty {β : Ordinal} (h : IsEmpty (OrdT2d β)) : OrdT2SplitProp β :=
    ⟨h.elim, continuous_iff_continuousAt.mpr fun p ↦ h.elim p, h.elim⟩
  have ih' : ∀ γ < α, OrdT2SplitProp γ :=
    fun γ hγ ↦ ih γ hγ ((Ordinal.card_le_card hγ.le).trans hc)
  rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨γ, hγ⟩ | hlim
  · exact empty ⟨fun p ↦ not_lt_zero (mem_Iio.mp p.1.1.2)⟩
  · rw [Order.succ_eq_add_one] at hγ; subst hγ
    rcases Ordinal.zero_or_succ_or_isSuccLimit γ with rfl | ⟨β, hβ⟩ | hγlim
    · exact empty ⟨fun p ↦ not_lt_zero
        ((Subtype.coe_lt_coe.mpr p.2).trans_le (Order.lt_add_one_iff.mp (mem_Iio.mp p.1.2.2)))⟩
    · rw [Order.succ_eq_add_one] at hβ; subst hβ; rw [ord_add_two] at ih' ⊢
      exact ordT2SplitProp_succ_succ β (ih' (β + 1) (ord_add_two β ▸ lt_add_one _))
    · exact ordT2SplitProp_of_cofinal_interval hγlim (lt_add_one γ).le le_rfl
        ((Ordinal.card_le_card (lt_add_one γ).le).trans hc) ih'
  · exact ordT2SplitProp_of_cofinal_interval hlim le_rfl (lt_add_one α).le hc ih'

/-- Lemma `ordinal-T_2` (second part): for every countable ordinal $\alpha$, there exists a
continuous $CT_2$-map $\phi^\alpha : \mathcal{T}_2^d(\alpha) \to \mathrm{Cld}(\alpha)^2$. -/
theorem exists_continuous_ordT2_ct2Map (α : Ordinal) (hα : Ordinal.card α ≤ ℵ₀) :
    ∃ φ : OrdT2d α → VietorisCloseds (Set.Iio α) × VietorisCloseds (Set.Iio α),
      Continuous φ ∧ ∀ p : OrdT2d α,
        ((φ p).1 : Set (Set.Iio α)) ∪ (φ p).2 = Set.univ ∧ p.1.1 ∉ (φ p).1 ∧
          p.1.2 ∉ (φ p).2 ∧ IsUpperSet ((φ p).1 : Set (Set.Iio α)) ∧
          IsLowerSet ((φ p).2 : Set (Set.Iio α)) := by
  obtain ⟨f, hfc, hfs⟩ := exists_continuous_ordT2_split α hα
  exact ⟨fun p ↦ (closedIci (f p).1, closedIic (f p).2),
    ((continuous_ordIci α).comp (continuous_fst.comp hfc)).prodMk
      ((continuous_ordIic α).comp (continuous_snd.comp hfc)), fun p ↦
    let ⟨h1, h2, hcov⟩ := hfs p
    ⟨by simpa using hcov, by simpa using not_le_of_gt h1, by simpa using not_le_of_gt h2,
      isUpperSet_closedIci _, isLowerSet_closedIic _⟩⟩

end OrdinalT2

/-! ### Clopen Partition of $\mathcal{T}_3(\alpha)$ (`partition`) -/
section Partition

/-- Left part $\{(x, B) \in \mathcal{T}_3(\alpha) \mid \forall b \in B,\, x < b\}$. -/
def ordLeft (α : Ordinal) : Set (pointClosed (Set.Iio α)) :=
  {p | ∀ b ∈ (p.1.2 : Set (Set.Iio α)), p.1.1 < b}
theorem ordLeft_def (α : Ordinal) : ordLeft α =
    {p : pointClosed (Set.Iio α) | ∀ b ∈ (p.1.2 : Set (Set.Iio α)), p.1.1 < b} := by rfl
@[simp] theorem mem_ordLeft_iff {α : Ordinal} {p : pointClosed (Set.Iio α)} :
    p ∈ ordLeft α ↔ ∀ b ∈ (p.1.2 : Set (Set.Iio α)), p.1.1 < b := by rfl

/-- Right part $\{(x, B) \in \mathcal{T}_3(\alpha) \mid \forall b \in B,\, b < x\}$. -/
def ordRight (α : Ordinal) : Set (pointClosed (Set.Iio α)) :=
  {p | ∀ b ∈ (p.1.2 : Set (Set.Iio α)), b < p.1.1}
theorem ordRight_def (α : Ordinal) : ordRight α =
    {p : pointClosed (Set.Iio α) | ∀ b ∈ (p.1.2 : Set (Set.Iio α)), b < p.1.1} := by rfl
@[simp] theorem mem_ordRight_iff {α : Ordinal} {p : pointClosed (Set.Iio α)} :
    p ∈ ordRight α ↔ ∀ b ∈ (p.1.2 : Set (Set.Iio α)), b < p.1.1 := by rfl

/-- Middle part $\mathcal{M} = \mathcal{T}_3(\alpha) \setminus (\mathcal{L} \cup \mathcal{R})$. -/
def ordMid (α : Ordinal) : Set (pointClosed (Set.Iio α)) := (ordLeft α ∪ ordRight α)ᶜ
theorem ordMid_def (α : Ordinal) : ordMid α = (ordLeft α ∪ ordRight α)ᶜ := by rfl
@[simp] theorem mem_ordMid_iff {α : Ordinal} {p : pointClosed (Set.Iio α)} :
    p ∈ ordMid α ↔ (∃ b ∈ (p.1.2 : Set (Set.Iio α)), b < p.1.1) ∧
      (∃ b ∈ (p.1.2 : Set (Set.Iio α)), p.1.1 < b) := by
  have hp := mem_pointClosed_iff.mp p.2
  simp only [ordMid_def, mem_compl_iff, mem_union, mem_ordLeft_iff, mem_ordRight_iff,
    not_or, not_forall, not_lt, exists_prop]
  refine and_congr ?_ ?_ <;> refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
  · exact ⟨fun h ↦ h.lt_of_ne' fun e ↦ hp (e ▸ hb), le_of_lt⟩
  · exact ⟨fun h ↦ h.lt_of_ne fun e ↦ hp (e.symm ▸ hb), le_of_lt⟩

theorem disjoint_ordLeft_ordRight (α : Ordinal) : Disjoint (ordLeft α) (ordRight α) :=
  disjoint_left.mpr fun p hL hR ↦ let ⟨b, hb⟩ := p.1.2.nonempty; (hL b hb).asymm (hR b hb)
theorem disjoint_ordLeft_ordMid (α : Ordinal) : Disjoint (ordLeft α) (ordMid α) :=
  disjoint_left.mpr fun _ hL hM ↦ hM (Or.inl hL)
theorem disjoint_ordRight_ordMid (α : Ordinal) : Disjoint (ordRight α) (ordMid α) :=
  disjoint_left.mpr fun _ hR hM ↦ hM (Or.inr hR)
theorem ordLeft_union_ordRight_union_ordMid (α : Ordinal) :
    ordLeft α ∪ ordRight α ∪ ordMid α = Set.univ := union_compl_self _

/-- For `(x, B) ∈ ordRight α`, `ordSup α B < x < α` and `ordSup α B ∈ B`. -/
theorem ordSup_lt_of_mem_ordRight {α : Ordinal} {p : pointClosed (Set.Iio α)}
    (hp : p ∈ ordRight α) : (ordSup α p.1.2).1 < p.1.1.1 :=
  have hle := (ordSup_le_iff p.1.2 p.1.1.1).mpr fun b hb ↦ (hp b hb).le
  hp _ (ordSup_mem_of_lt p.1.2 (hle.trans_lt p.1.1.2))

private lemma exists_ordLeftPrefixMax {α : Ordinal} {x : Set.Iio α}
    {B : VietorisCloseds (Set.Iio α)} (hxB : x ∉ (B : Set (Set.Iio α)))
    (hne : ∃ b ∈ (B : Set (Set.Iio α)), b < x) :
    ∃ m ∈ (B : Set (Set.Iio α)), m < x ∧ ∀ b ∈ (B : Set (Set.Iio α)), b < x → b ≤ m := by
  let S : VietorisCloseds (Set.Iio α) := VietorisCloseds.ofNonemptyCloseds
    ⟨⟨B ∩ Iic x, B.isClosed.inter isClosed_Iic⟩, let ⟨b, hb, hbx⟩ := hne; ⟨b, hb, hbx.le⟩⟩
  have hle : (ordSup α S).1 ≤ x.1 := (ordSup_le_iff S x.1).mpr fun _ h ↦ h.2
  have hm := ordSup_mem_of_lt S (hle.trans_lt x.2)
  exact ⟨⟨(ordSup α S).1, hle.trans_lt x.2⟩, hm.1,
    lt_of_le_of_ne hle fun heq ↦ hxB (heq ▸ hm.1), fun b hb hbx ↦ le_ordSup S ⟨hb, hbx.le⟩⟩

/-- Lemma `partition`: `ordLeft α` is open in `pointClosed (Set.Iio α)`. -/
theorem isOpen_ordLeft (α : Ordinal) : IsOpen (ordLeft α) :=
  isOpen_iff_forall_mem_open.mpr fun ⟨⟨x₀, _⟩, _⟩ hL ↦
    ⟨{p | p.1.1 ≤ x₀ ∧ (p.1.2 : Set (Set.Iio α)) ⊆ Ioi x₀}, fun _ ⟨h, s⟩ _ b ↦ h.trans_lt (s b),
      ((isOpen_Iic_ord x₀).preimage contFst).inter
        ((isOpen_upperOpen isOpen_Ioi).preimage contSnd), le_rfl, fun _ hb ↦ hL _ hb⟩

/-- Lemma `partition`: `ordRight α` is open in `pointClosed (Set.Iio α)`. -/
theorem isOpen_ordRight (α : Ordinal) : IsOpen (ordRight α) :=
  isOpen_iff_forall_mem_open.mpr fun p₀ hR ↦
    let hm_lt := ordSup_lt_of_mem_ordRight hR
    let m : Set.Iio α := ⟨(ordSup α p₀.1.2).1, hm_lt.trans p₀.1.1.2⟩
    ⟨{p | m < p.1.1 ∧ (p.1.2 : Set (Set.Iio α)) ⊆ Iic m}, fun _ ⟨h, s⟩ _ b ↦ (s b).trans_lt h,
      (isOpen_Ioi.preimage contFst).inter
        ((isOpen_upperOpen (isOpen_Iic_ord m)).preimage contSnd),
      hm_lt, fun _ hb ↦ le_ordSup p₀.1.2 hb⟩

/-- Lemma `partition`: `ordMid α` is open in `pointClosed (Set.Iio α)`. -/
theorem isOpen_ordMid (α : Ordinal) : IsOpen (ordMid α) :=
  isOpen_iff_forall_mem_open.mpr fun p₀ hM ↦
    let ⟨hl, b₁, hb₁, hxb₁⟩ := mem_ordMid_iff.mp hM
    let ⟨m, hm_mem, hm_lt, _⟩ := exists_ordLeftPrefixMax (mem_pointClosed_iff.mp p₀.2) hl
    ⟨{p | p.1.1 ∈ Ioc m p₀.1.1 ∧ ((p.1.2 : Set (Set.Iio α)) ∩ Iic m).Nonempty ∧
        ((p.1.2 : Set (Set.Iio α)) ∩ Ioi p₀.1.1).Nonempty},
      fun _ ⟨⟨hmx, hxx₀⟩, ⟨bl, hbl, hblm⟩, ⟨br, hbr, hx₀br⟩⟩ ↦
        mem_ordMid_iff.mpr ⟨⟨bl, hbl, hblm.trans_lt hmx⟩, ⟨br, hbr, hxx₀.trans_lt hx₀br⟩⟩,
      ((isOpen_Ioi.inter (isOpen_Iic_ord p₀.1.1)).preimage contFst).inter
        (((isOpen_lowerOpen (isOpen_Iic_ord m)).preimage contSnd).inter
          ((isOpen_lowerOpen isOpen_Ioi).preimage contSnd)),
      ⟨hm_lt, le_rfl⟩, ⟨m, hm_mem, mem_Iic.mpr le_rfl⟩, ⟨b₁, hb₁, hxb₁⟩⟩

private lemma isClopen_of_tripartition {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAB : Disjoint A B) (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen (A ∪ B)ᶜ) : IsClopen A :=
  ⟨isOpen_compl_iff.mp ((show Aᶜ = B ∪ (A ∪ B)ᶜ by
    ext x; exact ⟨fun hx ↦ by_cases Or.inl fun h ↦ Or.inr fun u ↦ u.elim hx h,
      fun h hx ↦ h.elim (hAB.notMem_of_mem_left hx) (· (Or.inl hx))⟩).symm ▸ hB.union hC), hA⟩

/-- Lemma `partition`: `ordLeft α` is clopen in `pointClosed (Set.Iio α)`. -/
theorem isClopen_ordLeft (α : Ordinal) : IsClopen (ordLeft α) :=
  isClopen_of_tripartition (disjoint_ordLeft_ordRight α) (isOpen_ordLeft α) (isOpen_ordRight α)
    (isOpen_ordMid α)
/-- Lemma `partition`: `ordRight α` is clopen in `pointClosed (Set.Iio α)`. -/
theorem isClopen_ordRight (α : Ordinal) : IsClopen (ordRight α) :=
  isClopen_of_tripartition (disjoint_ordLeft_ordRight α).symm (isOpen_ordRight α)
    (isOpen_ordLeft α) (union_comm (ordLeft α) _ ▸ isOpen_ordMid α)
/-- Lemma `partition`: `ordMid α` is clopen in `pointClosed (Set.Iio α)`. -/
theorem isClopen_ordMid (α : Ordinal) : IsClopen (ordMid α) :=
  ⟨(isOpen_ordLeft α |>.union (isOpen_ordRight α)).isClosed_compl, isOpen_ordMid α⟩

end Partition

/-! ### Continuous Cutting Maps (`continuity-1`) and Non-Extension Remark -/
section ContinuityOne

private lemma contCutX {α : Ordinal} {S : Set (pointClosed (Set.Iio α))} :
    Continuous fun p : S ↦ p.1.1.1 := contFst.comp continuous_subtype_val
private lemma contCutB {α : Ordinal} {S : Set (pointClosed (Set.Iio α))} :
    Continuous fun p : S ↦ p.1.1.2 := contSnd.comp continuous_subtype_val

/-- Left cutting map $l(x, B) = (x, [x, \alpha) \cap B)$ on $\mathcal{M} \cup \mathcal{L}$. -/
noncomputable def ordCutLeft (α : Ordinal) (p : ↥(ordMid α ∪ ordLeft α)) : ↥(ordLeft α) :=
  ⟨⟨(p.1.1.1, VietorisCloseds.ofNonemptyCloseds
      ⟨⟨(p.1.1.2 : Set (Set.Iio α)) ∩ Ici p.1.1.1, p.1.1.2.isClosed.inter isClosed_Ici⟩, p.2.elim
        (fun hM ↦ let ⟨_, b, hb, hxb⟩ := mem_ordMid_iff.mp hM; ⟨b, hb, hxb.le⟩)
        fun hL ↦ let ⟨b, hb⟩ := p.1.1.2.nonempty; ⟨b, hb, (hL b hb).le⟩⟩),
    mem_pointClosed_iff.mpr fun hx ↦ (mem_pointClosed_iff.mp p.1.2) hx.1⟩,
    fun _ hb ↦ lt_of_le_of_ne hb.2 fun h ↦ (mem_pointClosed_iff.mp p.1.2) (h.symm ▸ hb.1)⟩
@[simp] theorem ordCutLeft_fst {α : Ordinal} (p : ↥(ordMid α ∪ ordLeft α)) :
    (ordCutLeft α p).1.1.1 = p.1.1.1 := by rfl
@[simp] theorem coe_ordCutLeft_snd {α : Ordinal} (p : ↥(ordMid α ∪ ordLeft α)) :
    ((ordCutLeft α p).1.1.2 : Set (Set.Iio α)) =
      (p.1.1.2 : Set (Set.Iio α)) ∩ Set.Ici p.1.1.1 := by rfl

/-- Right cutting map $r(x, B) = (x, [0, x] \cap B)$ on $\mathcal{M} \cup \mathcal{R}$. -/
noncomputable def ordCutRight (α : Ordinal) (p : ↥(ordMid α ∪ ordRight α)) : ↥(ordRight α) :=
  ⟨⟨(p.1.1.1, VietorisCloseds.ofNonemptyCloseds
      ⟨⟨(p.1.1.2 : Set (Set.Iio α)) ∩ Iic p.1.1.1, p.1.1.2.isClosed.inter isClosed_Iic⟩, p.2.elim
        (fun hM ↦ let ⟨⟨b, hb, hbx⟩, _⟩ := mem_ordMid_iff.mp hM; ⟨b, hb, hbx.le⟩)
        fun hR ↦ let ⟨b, hb⟩ := p.1.1.2.nonempty; ⟨b, hb, (hR b hb).le⟩⟩),
    mem_pointClosed_iff.mpr fun hx ↦ (mem_pointClosed_iff.mp p.1.2) hx.1⟩,
    fun _ hb ↦ lt_of_le_of_ne hb.2 fun h ↦ (mem_pointClosed_iff.mp p.1.2) (h ▸ hb.1)⟩
@[simp] theorem ordCutRight_fst {α : Ordinal} (p : ↥(ordMid α ∪ ordRight α)) :
    (ordCutRight α p).1.1.1 = p.1.1.1 := by rfl
@[simp] theorem coe_ordCutRight_snd {α : Ordinal} (p : ↥(ordMid α ∪ ordRight α)) :
    ((ordCutRight α p).1.1.2 : Set (Set.Iio α)) =
      (p.1.1.2 : Set (Set.Iio α)) ∩ Set.Iic p.1.1.1 := by rfl

/-- Lemma `continuity-1` (first part): `ordCutLeft α` is continuous. -/
theorem continuous_ordCutLeft (α : Ordinal) : Continuous (ordCutLeft α) := by
  refine (contCutX.prodMk (continuous_of_upper_lower (fun U hU q₀ hmem ↦ ?_)
    fun V hV q₀ hmem ↦ ?_)).subtype_mk _ |>.subtype_mk _
  · have hp₀ := mem_pointClosed_iff.mp q₀.1.2
    rcases q₀.2 with hq₀M | hq₀L
    · obtain ⟨m, _, hm_lt, hm_max⟩ := exists_ordLeftPrefixMax hp₀ (mem_ordMid_iff.mp hq₀M).1
      exact ⟨{p | m < p.1.1.1 ∧ (p.1.1.2 : Set (Set.Iio α)) ⊆ U ∪ Iic m},
        fun _ ⟨hmx, hBs⟩ _ ⟨hb, hxb⟩ ↦
          (hBs hb).resolve_right fun hm ↦ (hmx.trans_le (hxb.trans hm)).false,
        (isOpen_Ioi.preimage contCutX).inter
          ((isOpen_upperOpen (hU.union (isOpen_Iic_ord m))).preimage contCutB),
        hm_lt, fun b hb ↦ (lt_trichotomy b q₀.1.1.1).elim (fun h ↦ Or.inr (hm_max b hb h))
          fun h ↦ h.elim (fun e ↦ absurd (e ▸ hb) hp₀) fun h ↦ Or.inl (hmem ⟨hb, h.le⟩)⟩
    · exact ⟨{p | (p.1.1.2 : Set (Set.Iio α)) ⊆ U}, fun _ hBs _ hb ↦ hBs hb.1,
        (isOpen_upperOpen hU).preimage contCutB,
        fun b hb ↦ hmem ⟨hb, (mem_ordLeft_iff.mp hq₀L b hb).le⟩⟩
  · obtain ⟨b₀, ⟨hb₀B, hxb₀⟩, hb₀V⟩ := hmem
    exact ⟨{p | p.1.1.1 ≤ q₀.1.1.1 ∧ ((p.1.1.2 : Set (Set.Iio α)) ∩ (Ioi q₀.1.1.1 ∩ V)).Nonempty},
      fun _ ⟨hxx₀, b, hbB, hxb, hbV⟩ ↦ ⟨b, ⟨hbB, hxx₀.trans hxb.le⟩, hbV⟩,
      ((isOpen_Iic_ord q₀.1.1.1).preimage contCutX).inter
        ((isOpen_lowerOpen (isOpen_Ioi.inter hV)).preimage contCutB), le_rfl,
      ⟨b₀, hb₀B, lt_of_le_of_ne (mem_Ici.mp hxb₀) fun h ↦
        mem_pointClosed_iff.mp q₀.1.2 (h ▸ hb₀B), hb₀V⟩⟩

/-- Lemma `continuity-1` (second part): `ordCutRight α` is continuous. -/
theorem continuous_ordCutRight (α : Ordinal) : Continuous (ordCutRight α) := by
  refine (contCutX.prodMk (continuous_of_upper_lower (fun U hU q₀ hmem ↦ ?_)
    fun V hV q₀ hmem ↦ ?_)).subtype_mk _ |>.subtype_mk _
  · exact ⟨{p | p.1.1.1 ≤ q₀.1.1.1 ∧ (p.1.1.2 : Set (Set.Iio α)) ⊆ U ∪ Ioi q₀.1.1.1},
      fun _ ⟨hxx₀, hBs⟩ _ ⟨hb, hbx⟩ ↦
        (hBs hb).resolve_right fun hbq ↦ (hbq.trans_le (hbx.trans hxx₀)).false,
      ((isOpen_Iic_ord q₀.1.1.1).preimage contCutX).inter
        ((isOpen_upperOpen (hU.union isOpen_Ioi)).preimage contCutB),
      le_rfl, fun b hb ↦ (le_or_gt b q₀.1.1.1).elim (fun hbx ↦ Or.inl (hmem ⟨hb, hbx⟩)) Or.inr⟩
  · obtain ⟨b₀, ⟨hb₀B, hb₀x⟩, hb₀V⟩ := hmem
    exact ⟨{p | b₀ < p.1.1.1 ∧ ((p.1.1.2 : Set (Set.Iio α)) ∩ (Iic b₀ ∩ V)).Nonempty},
      fun _ ⟨hbx, b, hbB, hbb₀, hbV⟩ ↦ ⟨b, ⟨hbB, hbb₀.trans hbx.le⟩, hbV⟩,
      (isOpen_Ioi.preimage contCutX).inter
        ((isOpen_lowerOpen ((isOpen_Iic_ord b₀).inter hV)).preimage contCutB),
      lt_of_le_of_ne (mem_Iic.mp hb₀x) fun h ↦ mem_pointClosed_iff.mp q₀.1.2 (h.symm ▸ hb₀B),
      ⟨b₀, hb₀B, mem_Iic.mpr le_rfl, hb₀V⟩⟩

/-- Domain $\{(x, B) \mid [x, \alpha) \cap B \neq \emptyset\}$ for `ordCutLeftExt`. -/
def ordCutLeftNonemptyDom (α : Ordinal) : Set (Set.Iio α × VietorisCloseds (Set.Iio α)) :=
  {p | ((p.2 : Set (Set.Iio α)) ∩ Ici p.1).Nonempty}
theorem ordCutLeftNonemptyDom_def (α : Ordinal) : ordCutLeftNonemptyDom α =
    {p : Set.Iio α × VietorisCloseds (Set.Iio α) |
      ((p.2 : Set (Set.Iio α)) ∩ Set.Ici p.1).Nonempty} := by rfl
@[simp] theorem mem_ordCutLeftNonemptyDom_iff {α : Ordinal}
    {p : Set.Iio α × VietorisCloseds (Set.Iio α)} :
    p ∈ ordCutLeftNonemptyDom α ↔ ((p.2 : Set (Set.Iio α)) ∩ Set.Ici p.1).Nonempty := by rfl

/-- Extension of $l_2(x, B) = [x, \alpha) \cap B$ to `ordCutLeftNonemptyDom α`. -/
def ordCutLeftExt (α : Ordinal) (p : ordCutLeftNonemptyDom α) : VietorisCloseds (Set.Iio α) :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨(p.1.2 : Set (Set.Iio α)) ∩ Ici p.1.1, p.1.2.isClosed.inter isClosed_Ici⟩, p.2⟩
@[simp] theorem coe_ordCutLeftExt {α : Ordinal} (p : ordCutLeftNonemptyDom α) :
    (ordCutLeftExt α p : Set (Set.Iio α)) = (p.1.2 : Set (Set.Iio α)) ∩ Set.Ici p.1.1 := by rfl

/-- Remark after Lemma `continuity-1`: `ordCutLeftExt` is discontinuous on $\omega_0 + 2$,
witnessed by $x = \omega_0$ and $B_n = \{n, \omega_0 + 1\} \to \{\omega_0, \omega_0 + 1\}$. -/
theorem not_continuous_ordCutLeftExt : ¬ Continuous (ordCutLeftExt (Ordinal.omega0 + 2)) := by
  intro hcont
  let α := Ordinal.omega0 + 2
  let x₀ : Set.Iio α := ⟨Ordinal.omega0, by simp [α]⟩
  let p₀ : Set.Iio α := ⟨Ordinal.omega0 + 1, by simp [α]⟩
  let b (n : ℕ) : Set.Iio α := ⟨n, (natCast_lt_omega0 n).trans x₀.2⟩
  let q (x : Set.Iio α) : ordCutLeftNonemptyDom α := ⟨(x₀,
    VietorisCloseds.singleton x ⊔ VietorisCloseds.singleton p₀),
    ⟨p₀, by simp [VietorisCloseds.coe_sup], (lt_add_one Ordinal.omega0).le⟩⟩
  have hb : Tendsto b atTop (𝓝 x₀) := tendsto_nhds.mpr fun U hU hxU ↦
    let ⟨z, hzx, hzsub⟩ := exists_Ioc_subset_of_isOpen hU hxU Ordinal.omega0_pos
    let ⟨N, hN⟩ := lt_omega0.mp hzx; eventually_atTop.mpr ⟨N + 1, fun n hn ↦
      hzsub ⟨show z.1 < (n : Ordinal) from hN ▸ Nat.cast_lt.mpr hn, (natCast_lt_omega0 n).le⟩⟩
  have hev : ∀ᶠ n in atTop, ordCutLeftExt α (q (b n)) ∈ lowerOpen (Iic x₀) :=
    ((hcont.continuousAt (x := q x₀)).tendsto.comp <| tendsto_subtype_rng.mpr
      (tendsto_const_nhds.prodMk_nhds ((continuous_sup.tendsto _).comp
        (((VietorisCloseds.continuous_singleton.tendsto x₀).comp hb).prodMk_nhds
          tendsto_const_nhds)))).eventually ((isOpen_lowerOpen (isOpen_Iic_ord x₀)).mem_nhds
      (mem_lowerOpen_iff.mpr ⟨x₀, ⟨by simp [q, VietorisCloseds.coe_sup], mem_Ici.mpr le_rfl⟩,
        mem_Iic.mpr le_rfl⟩))
  obtain ⟨n, y, ⟨hyB, hyx₀⟩, hyIic⟩ := by simpa [mem_lowerOpen_iff] using hev.exists
  rcases (by simpa [q, VietorisCloseds.coe_sup, VietorisCloseds.coe_singleton] using hyB :
      y = p₀ ∨ y = b n) with rfl | rfl
  · exact (lt_add_one Ordinal.omega0).not_ge (mem_Iic.mp hyIic)
  · exact not_le_of_gt (natCast_lt_omega0 n) (show x₀.1 ≤ (b n).1 from hyx₀)

end ContinuityOne

end Papers.arxiv_2608_13086
