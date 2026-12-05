module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoquan Xu, "Scott topologies on
   meet-continuous domains", arXiv:2609.21274v1, https://arxiv.org/abs/2609.21274v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Domain.MeetContinuous
public import Mathlib.Order.Ideal
public import Mathlib.Topology.Sober

/-!
# Preliminaries, Open Questions, and Scott Subspace Bridges

This module sets up the open questions and foundational lemmas for `arXiv:2609.21274` ("Scott
topologies on meet-continuous domains" by Xiaoquan Xu), together with reusable sub-dcpo and Scott
subspace topology bridges used throughout the formalization.

## Main declarations

- `Papers.arxiv_2609_21274.ScottProductQuestion`: the open finite-product question for
  countable meet-continuous directed-complete partial orders (`Question 1.1`).
- `Papers.arxiv_2609_21274.ScottSobrietyQuestion`: the open sobriety question for Scott spaces
  of countable meet-continuous directed-complete partial orders (`Question 1.2`).
- `Papers.arxiv_2609_21274.cofinal_chain_of_countable_directed`,
  `Papers.arxiv_2609_21274.strictly_ascending_cofinal_seq_of_no_top`,
  `Papers.arxiv_2609_21274.upperBounds_eq_of_cofinal`,
  `Papers.arxiv_2609_21274.isLUB_iff_of_cofinal`: cofinal chain extraction in countable
  directed sets, strictly ascending cofinal sequences when no greatest element exists, and
  preservation of upper bounds and suprema.
- `Papers.arxiv_2609_21274.isMeetContinuous_iff_isLUB_inf_image`,
  `Papers.arxiv_2609_21274.isMeetContinuous_iff_inf_directedSup`: equivalence between the
  topological Scott-closure definition of meet-continuity and the directed-distributive law when
  binary meets exist.
- `Papers.arxiv_2609_21274.isDirectedComplete_of_isClosed_scott`,
  `Papers.arxiv_2609_21274.scott_eq_induced_of_isClosed`,
  `Papers.arxiv_2609_21274.isDirectedComplete_of_isOpen_scott`,
  `Papers.arxiv_2609_21274.scott_eq_induced_of_isOpen`,
  `Papers.arxiv_2609_21274.quasiSober_of_scott_isClosed`: sub-dcpo directed completeness,
  Scott-subspace coincidences for Scott-closed and Scott-open subsets, and sobriety inheritance for
  Scott-closed subsets.

## Source correspondence

- `Scott_topologies_on_meet_continuous_domains.tex`
  (`arXiv:2609.21274`):
  - `\label{quest:mc-dcpo-product}`: `Papers.arxiv_2609_21274.ScottProductQuestion`,
    `Papers.arxiv_2609_21274.scottProductQuestion_def`,
    `Papers.arxiv_2609_21274.scottProductQuestion_iff`
  - `\label{quest:mc-dcpo-sober}`: `Papers.arxiv_2609_21274.ScottSobrietyQuestion`,
    `Papers.arxiv_2609_21274.scottSobrietyQuestion_def`,
    `Papers.arxiv_2609_21274.scottSobrietyQuestion_iff`
  - `\label{lem:cofinal-chain}`: `Papers.arxiv_2609_21274.cofinal_chain_of_countable_directed`,
    `Papers.arxiv_2609_21274.strictly_ascending_cofinal_seq_of_no_top`,
    `Papers.arxiv_2609_21274.upperBounds_eq_of_cofinal`,
    `Papers.arxiv_2609_21274.isLUB_iff_of_cofinal`
  - `\label{eq:general-mc}`, `\label{eq:meet-mc}`:
    `Papers.arxiv_2609_21274.isMeetContinuous_iff_isLUB_inf_image`,
    `Papers.arxiv_2609_21274.isMeetContinuous_iff_inf_directedSup`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21274

open Set Topology

/-! ### Section 1: Two Open Questions -/

universe u v

/-- Open finite-product question: does the Scott topology on the order product `P × Q` equal
the product of the factor Scott topologies for all countable meet-continuous dcpos `P` and `Q`? -/
@[expose]
def ScottProductQuestion : Prop :=
  ∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q]
    [Order.IsDirectedComplete P] [Order.IsDirectedComplete Q]
    [Order.IsMeetContinuousDcpo P] [Order.IsMeetContinuousDcpo Q]
    [Countable P] [Countable Q],
    scott (P × Q) univ = @instTopologicalSpaceProd P Q (scott P univ) (scott Q univ)

/-- Unfolding equation for `ScottProductQuestion`. -/
theorem scottProductQuestion_def :
    ScottProductQuestion.{u, v} =
      (∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q]
        [Order.IsDirectedComplete P] [Order.IsDirectedComplete Q]
        [Order.IsMeetContinuousDcpo P] [Order.IsMeetContinuousDcpo Q]
        [Countable P] [Countable Q],
        scott (P × Q) univ = @instTopologicalSpaceProd P Q (scott P univ) (scott Q univ)) :=
  rfl

/-- Logical characterization of `ScottProductQuestion`. -/
@[simp, grind =]
theorem scottProductQuestion_iff :
    ScottProductQuestion.{u, v} ↔
      (∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q]
        [Order.IsDirectedComplete P] [Order.IsDirectedComplete Q]
        [Order.IsMeetContinuousDcpo P] [Order.IsMeetContinuousDcpo Q]
        [Countable P] [Countable Q],
        scott (P × Q) univ = @instTopologicalSpaceProd P Q (scott P univ) (scott Q univ)) :=
  Iff.rfl

/-- Open sobriety question: is the Scott space `WithScott P` sober for every countable
meet-continuous dcpo `P`? -/
@[expose]
def ScottSobrietyQuestion : Prop :=
  ∀ (P : Type u) [PartialOrder P] [Order.IsDirectedComplete P]
    [Order.IsMeetContinuousDcpo P] [Countable P], QuasiSober (WithScott P)

/-- Unfolding equation for `ScottSobrietyQuestion`. -/
theorem scottSobrietyQuestion_def :
    ScottSobrietyQuestion.{u} =
      (∀ (P : Type u) [PartialOrder P] [Order.IsDirectedComplete P]
        [Order.IsMeetContinuousDcpo P] [Countable P], QuasiSober (WithScott P)) :=
  rfl

/-- Logical characterization of `ScottSobrietyQuestion`. -/
@[simp, grind =]
theorem scottSobrietyQuestion_iff :
    ScottSobrietyQuestion.{u} ↔
      (∀ (P : Type u) [PartialOrder P] [Order.IsDirectedComplete P]
        [Order.IsMeetContinuousDcpo P] [Countable P], QuasiSober (WithScott P)) :=
  Iff.rfl

/-! ### Section 2: Cofinal Chains and Meet-Continuity with Binary Meets -/

/-- Any subset `C ⊆ D` that is cofinal in `D` has the same set of upper bounds as `D`. -/
theorem upperBounds_eq_of_cofinal {P : Type*} [Preorder P] {C D : Set P} (hCD : C ⊆ D)
    (hcof : ∀ d ∈ D, ∃ c ∈ C, d ≤ c) :
    upperBounds C = upperBounds D := by
  ext u
  refine ⟨fun hu d hd ↦ ?_, fun hu c hc ↦ hu (hCD hc)⟩
  obtain ⟨c, hcC, hdc⟩ := hcof d hd
  exact hdc.trans (hu hcC)

/-- A subset `C ⊆ D` that is cofinal in `D` admits the exact same least upper bounds as `D`. -/
theorem isLUB_iff_of_cofinal {P : Type*} [Preorder P] {C D : Set P} (hCD : C ⊆ D)
    (hcof : ∀ d ∈ D, ∃ c ∈ C, d ≤ c) (u : P) :
    IsLUB C u ↔ IsLUB D u := by
  simp only [IsLUB, IsLeast, upperBounds_eq_of_cofinal hCD hcof]

/-- Every nonempty countable directed subset `D` of a preorder contains a countable cofinal chain
`C ⊆ D`, so `lowerClosure C = lowerClosure D`. -/
theorem cofinal_chain_of_countable_directed {P : Type*} [Preorder P] {D : Set P}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hcnt : D.Countable) :
    ∃ C : Set P, C ⊆ D ∧ C.Nonempty ∧ C.Countable ∧ IsChain (· ≤ ·) C ∧
      (∀ d ∈ D, ∃ c ∈ C, d ≤ c) ∧ (lowerClosure C : Set P) = (lowerClosure D : Set P) := by
  obtain ⟨c, hc_mono, hc_mem, hc_cof⟩ :=
    Order.exists_monotone_cofinal_of_countable_directedOn hne hdir hcnt
  refine ⟨range c, range_subset_iff.mpr hc_mem, range_nonempty c, countable_range c,
    ?_, fun d hd ↦ ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _
    rcases le_total m n with hmn | hnm
    · exact Or.inl (hc_mono hmn)
    · exact Or.inr (hc_mono hnm)
  · obtain ⟨n, hdn⟩ := hc_cof d hd
    exact ⟨c n, mem_range_self n, hdn⟩
  · apply le_antisymm
    · exact lowerClosure_mono (range_subset_iff.mpr hc_mem)
    · rintro x ⟨d, hd, hxd⟩
      obtain ⟨n, hdn⟩ := hc_cof d hd
      exact ⟨c n, mem_range_self n, hxd.trans hdn⟩

/-- If a countable nonempty directed subset `D` has no largest element, then it contains a
strictly ascending cofinal sequence `c : ℕ → P`. -/
theorem strictly_ascending_cofinal_seq_of_no_top {P : Type*} [Preorder P] {D : Set P}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hcnt : D.Countable)
    (hno : ∀ d ∈ D, ∃ e ∈ D, ¬ e ≤ d) :
    ∃ c : ℕ → P, (∀ n, c n < c (n + 1)) ∧ (∀ n, c n ∈ D) ∧ (∀ d ∈ D, ∃ n, d ≤ c n) := by
  classical
  have : Nonempty D := hne.to_subtype
  have : Countable D := hcnt.to_subtype
  obtain ⟨enum, henum⟩ := exists_surjective_nat D
  have hstep : ∀ (x y : D), ∃ z : D, x.1 < z.1 ∧ y.1 ≤ z.1 := fun x y ↦ by
    obtain ⟨e, heD, he_nle⟩ := hno x.1 x.2
    obtain ⟨w, hwD, hxw, hew⟩ := hdir x.1 x.2 e heD
    obtain ⟨z, hzD, hwz, hyz⟩ := hdir w hwD y.1 y.2
    have hxz : x.1 < z := lt_of_le_not_ge (hxw.trans hwz) fun hzx ↦
      he_nle ((hew.trans hwz).trans hzx)
    exact ⟨⟨z, hzD⟩, hxz, hyz⟩
  choose nxt hnxt_lt hnxt_ge using hstep
  let seq : ℕ → D := fun n ↦ Nat.rec (enum 0) (fun k prev ↦ nxt prev (enum (k + 1))) n
  refine ⟨fun n ↦ (seq n).1, fun n ↦ hnxt_lt (seq n) (enum (n + 1)), fun n ↦ (seq n).2,
    fun d hd ↦ ?_⟩
  obtain ⟨n, hn⟩ := henum ⟨d, hd⟩
  cases n with
  | zero =>
    exact ⟨0, by simpa [seq] using (congrArg Subtype.val hn).ge⟩
  | succ k =>
    exact ⟨k + 1, by simpa [seq, hn] using hnxt_ge (seq k) (enum (k + 1))⟩

/-- Equivalence between meet-continuity and preservation of directed suprema by binary meets
(`IsLUB` formulation). -/
theorem isMeetContinuous_iff_isLUB_inf_image {P : Type*} [SemilatticeInf P]
    [Order.IsDirectedComplete P] :
    Order.IsMeetContinuousDcpo P ↔
      ∀ (x : P) ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D → ∀ ⦃u : P⦄, IsLUB D u →
        IsLUB ((fun d ↦ x ⊓ d) '' D) (x ⊓ u) := by
  constructor
  · intro hMC x D hDne hDdir u hDlub
    let z : P := x ⊓ u
    have hzu : z ≤ u := inf_le_right
    have hmem := hMC.mem_closure_scott hDne hDdir hDlub hzu
    let S : Set P := (fun d ↦ z ⊓ d) '' D
    have hSne : S.Nonempty := hDne.image _
    have hSdir : DirectedOn (· ≤ ·) S :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ inf_le_inf_left z h)
    let w : P := Order.directedSup S hSne hSdir
    have hw : IsLUB S w := Order.isLUB_directedSup hSne hSdir
    have hsub : Iic z ∩ (lowerClosure D : Set P) ⊆ Iic w := by
      rintro y ⟨hyz, d, hdD, hyd⟩
      have hyd_inf : y ≤ z ⊓ d := le_inf hyz hyd
      exact hyd_inf.trans (hw.1 ⟨d, hdD, rfl⟩)
    have hcl : WithScott.toScott z ∈ closure (WithScott.ofScott ⁻¹' Iic w) :=
      closure_mono (preimage_mono hsub) hmem
    have hIic_closed : IsClosed (WithScott.ofScott ⁻¹' Iic w) :=
      @isClosed_Iic (WithScott P) _ _ _ _
    rw [hIic_closed.closure_eq] at hcl
    have hzw : z ≤ w := hcl
    have hwz : w ≤ z := hw.2 <| by rintro _ ⟨d, _, rfl⟩; exact inf_le_left
    have heq : (fun d ↦ x ⊓ d) '' D = S := by
      ext y
      constructor
      · rintro ⟨d, hdD, rfl⟩
        refine ⟨d, hdD, ?_⟩
        have hdu : d ≤ u := hDlub.1 hdD
        calc z ⊓ d = (x ⊓ u) ⊓ d := rfl
          _ = x ⊓ (u ⊓ d) := inf_assoc x u d
          _ = x ⊓ d := by rw [inf_eq_right.mpr hdu]
      · rintro ⟨d, hdD, rfl⟩
        refine ⟨d, hdD, ?_⟩
        have hdu : d ≤ u := hDlub.1 hdD
        calc x ⊓ d = x ⊓ (u ⊓ d) := by rw [inf_eq_right.mpr hdu]
          _ = (x ⊓ u) ⊓ d := (inf_assoc x u d).symm
          _ = z ⊓ d := rfl
    have hw_eq : w = x ⊓ u := le_antisymm hwz hzw
    rwa [← heq, hw_eq] at hw
  · intro hinf
    refine ⟨fun x D u hDne hDdir hDlub hxu ↦ ?_⟩
    refine Order.IsMeetContinuousDcpo.mem_closure_withScott_iff.mpr fun U hU hxU ↦ ?_
    have hlub : IsLUB ((fun d ↦ x ⊓ d) '' D) x := by
      simpa [inf_eq_left.mpr hxu] using hinf x hDne hDdir hDlub
    let _ : TopologicalSpace P := scott P univ
    have _ : IsScott P univ := ⟨rfl⟩
    have hUinacc : DirSupInacc U :=
      dirSupInaccOn_univ.mp ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp
        hU).2
    have hSdir : DirectedOn (· ≤ ·) ((fun d ↦ x ⊓ d) '' D) :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ inf_le_inf_left x h)
    obtain ⟨_, ⟨d, hdD, rfl⟩, hdU⟩ := hUinacc (hDne.image _) hSdir hlub hxU
    exact ⟨x ⊓ d, hdU, inf_le_left, d, hdD, inf_le_right⟩

/-- Equivalence between meet-continuity and the `directedSup` distributive identity
`x ⊓ ⋁ D = ⋁_{d ∈ D} (x ⊓ d)`. -/
theorem isMeetContinuous_iff_inf_directedSup {P : Type*} [SemilatticeInf P]
    [Order.IsDirectedComplete P] :
    Order.IsMeetContinuousDcpo P ↔
      ∀ (x : P) ⦃D : Set P⦄ (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D),
        x ⊓ Order.directedSup D hne hdir =
          Order.directedSup ((fun d ↦ x ⊓ d) '' D) (hne.image _)
            (directedOn_image.mpr (hdir.mono fun _ _ h ↦ inf_le_inf_left x h)) := by
  rw [isMeetContinuous_iff_isLUB_inf_image]
  constructor
  · intro h x D hne hdir
    have hlub := h x hne hdir (Order.isLUB_directedSup hne hdir)
    exact hlub.unique
      (Order.isLUB_directedSup (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦
        inf_le_inf_left x h)))
  · intro h x D hne hdir u hDlub
    have hdu : u = Order.directedSup D hne hdir :=
      hDlub.unique (Order.isLUB_directedSup hne hdir)
    rw [hdu, h x hne hdir]
    exact Order.isLUB_directedSup _ _

/-! ### Reusable Sub-DCPO and Scott Subspace Bridges -/

private lemma continuous_scott_of_scottContinuous {α β : Type*} [Preorder α] [Preorder β]
    {f : α → β} (hf : ScottContinuous f) :
    @Continuous α β (scott α univ) (scott β univ) f := by
  let _ : TopologicalSpace α := scott α univ
  let _ : TopologicalSpace β := scott β univ
  have _ : IsScott α univ := ⟨rfl⟩
  have _ : IsScott β univ := ⟨rfl⟩
  exact (IsScott.scottContinuousOn_iff_continuous (D := univ)
    (fun _ _ _ ↦ trivial)).mp (scottContinuousOn_univ.mpr hf)

/-- A subset `D` of a subtype `S` is nonempty and directed if and only if its image under
`Subtype.val` is nonempty and directed. -/
theorem subtype_directedOn_iff {P : Type*} [Preorder P] {S : Set P} {D : Set S} :
    (D.Nonempty ∧ DirectedOn (· ≤ ·) D) ↔
      ((Subtype.val '' D).Nonempty ∧ DirectedOn (· ≤ ·) (Subtype.val '' D)) := by
  constructor
  · rintro ⟨hne, hdir⟩
    refine ⟨hne.image _, directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)⟩
  · rintro ⟨hne, hdir⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hne
      exact ⟨x, hx⟩
    · intro x hx y hy
      obtain ⟨_, ⟨z, hz, rfl⟩, hxz, hyz⟩ := hdir x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩
      exact ⟨z, hz, hxz, hyz⟩

/-- On an upper subset `O`, a nonempty subset `D` of `O` has least upper bound `u : O` if and
only if its image has least upper bound `u.1` in `P`. -/
theorem isLUB_subtype_iff_of_isUpperSet {P : Type*} [Preorder P] {O : Set P} (hO : IsUpperSet O)
    {D : Set O} (hDne : D.Nonempty) (u : O) :
    IsLUB D u ↔ IsLUB (Subtype.val '' D) u.1 := by
  constructor
  · intro ⟨hu_ub, hu_least⟩
    refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact hu_ub hx, fun b hb ↦ ?_⟩
    obtain ⟨d, hd⟩ := hDne
    have hbO : b ∈ O := hO (hb (mem_image_of_mem Subtype.val hd)) d.2
    exact hu_least (fun x hx ↦ hb (mem_image_of_mem Subtype.val hx)) (a := ⟨b, hbO⟩)
  · intro ⟨hu_ub, hu_least⟩
    exact ⟨fun x hx ↦ hu_ub (mem_image_of_mem Subtype.val hx),
      fun b hb ↦ hu_least fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hb hx⟩

/-- Every Scott-open subset `O` of a directed-complete preorder is directed-complete. -/
theorem isDirectedComplete_of_isOpen_scott {P : Type*} [Preorder P] [Order.IsDirectedComplete P]
    {O : Set P} (hO : IsOpen[scott P univ] O) :
    Order.IsDirectedComplete O where
  exists_isLUB {D} hDne hDdir := by
    let _ := scott P univ
    have _ : IsScott P univ := ⟨rfl⟩
    have hOup : IsUpperSet O := IsScott.isUpperSet_of_isOpen (D := univ) hO
    have hDne' : (Subtype.val '' D).Nonempty := hDne.image Subtype.val
    have hDdir' : DirectedOn (· ≤ ·) (Subtype.val '' D) :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)
    obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB hDne' hDdir'
    obtain ⟨d, hd⟩ := hDne
    have huO : u ∈ O := hOup (hu.1 (mem_image_of_mem Subtype.val hd)) d.2
    exact ⟨⟨u, huO⟩, (isLUB_subtype_iff_of_isUpperSet hOup ⟨d, hd⟩ ⟨u, huO⟩).mpr hu⟩

/-- On any Scott-open subset `O` of a preorder `P`, the intrinsic Scott topology on `O` equals the
subspace topology induced by `scott P univ`. -/
theorem scott_eq_induced_of_isOpen {P : Type*} [Preorder P] {O : Set P}
    (hO : IsOpen[scott P univ] O) :
    scott O univ = TopologicalSpace.induced (Subtype.val : O → P) (scott P univ) := by
  let _ : TopologicalSpace P := scott P univ
  have _ : IsScott P univ := ⟨rfl⟩
  let _ : TopologicalSpace O := scott O univ
  have _ : IsScott O univ := ⟨rfl⟩
  have hOup : IsUpperSet O := IsScott.isUpperSet_of_isOpen (D := univ) hO
  have hOinacc : DirSupInacc O :=
    dirSupInaccOn_univ.mp ((IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hO).2
  apply le_antisymm
  · refine continuous_iff_le_induced.mp ?_
    refine continuous_scott_of_scottContinuous fun D hDne _ u hu ↦ ?_
    exact (isLUB_subtype_iff_of_isUpperSet hOup hDne u).mp hu
  · intro W hW
    rw [isOpen_induced_iff]
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ] at hW
    let U : Set P := Subtype.val '' W
    have hUup : IsUpperSet U := by
      rintro _ q hxq ⟨x, hxW, rfl⟩
      have hqO : q ∈ O := hOup hxq x.2
      exact ⟨⟨q, hqO⟩, hW.1 hxq hxW, rfl⟩
    have hUopen : IsOpen[scott P univ] U := by
      rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
      refine ⟨hUup, fun D hDne hDdir u hu ⟨w, hwW, hwu⟩ ↦ ?_⟩
      have huO : u ∈ O := hwu ▸ w.2
      obtain ⟨b, hbD, hbO⟩ := hOinacc hDne hDdir hu huO
      let D' : Set O := Subtype.val ⁻¹' (D ∩ Ici b)
      have hD'ne : D'.Nonempty := ⟨⟨b, hbO⟩, hbD, le_rfl⟩
      have hD'dir : DirectedOn (· ≤ ·) D' := fun x hx y hy ↦ by
        obtain ⟨z, hzD, hxz, hyz⟩ := hDdir x.1 hx.1 y.1 hy.1
        have hbz : b ≤ z := hx.2.trans hxz
        have hzO : z ∈ O := hOup hbz hbO
        exact ⟨⟨z, hzO⟩, ⟨hzD, hbz⟩, hxz, hyz⟩
      have hD'lub : IsLUB D' ⟨u, huO⟩ := by
        refine ⟨fun x hx ↦ hu.1 hx.1, fun v hv ↦ ?_⟩
        refine hu.2 fun d hdD ↦ ?_
        obtain ⟨z, hzD, hdz, hbz⟩ := hDdir d hdD b hbD
        have hzO : z ∈ O := hOup hbz hbO
        exact le_trans hdz (hv (a := ⟨z, hzO⟩) ⟨hzD, hbz⟩)
      have huW : ⟨u, huO⟩ ∈ W := by
        have hw_eq : w = ⟨u, huO⟩ := Subtype.ext hwu
        rwa [← hw_eq]
      obtain ⟨d, hdD', hdW⟩ := hW.2 hD'ne hD'dir hD'lub huW
      exact ⟨d.1, hdD'.1, d, hdW, rfl⟩
    exact ⟨U, hUopen, Subtype.val_injective.preimage_image W⟩

/-- Every Scott-closed subset `S` of a directed-complete preorder is directed-complete. -/
theorem isDirectedComplete_of_isClosed_scott {P : Type*} [Preorder P] [Order.IsDirectedComplete P]
    {S : Set P} (hS : IsClosed[scott P univ] S) :
    Order.IsDirectedComplete S where
  exists_isLUB {D} hDne hDdir := by
    let _ := scott P univ
    have _ : IsScott P univ := ⟨rfl⟩
    have hSdir : DirSupClosed S := IsScott.dirSupClosed_of_isClosed hS
    have hDne' : (Subtype.val '' D).Nonempty := hDne.image Subtype.val
    have hDdir' : DirectedOn (· ≤ ·) (Subtype.val '' D) :=
      directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)
    obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB hDne' hDdir'
    have huS : u ∈ S :=
      hSdir (by rintro _ ⟨x, _, rfl⟩; exact x.2) hDne' hDdir' hu
    refine ⟨⟨u, huS⟩, fun x hx ↦ hu.1 (mem_image_of_mem Subtype.val hx), fun b hb ↦ hu.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hb hx

/-- On a Scott-closed subset `S` of a directed-complete partial order `P`, a nonempty directed
subset `D` of `S` has least upper bound `u : S` if and only if its image has least upper bound
`u.1` in `P`. -/
theorem isLUB_subtype_iff_of_isClosed_scott {P : Type*} [PartialOrder P]
    [Order.IsDirectedComplete P] {S : Set P} (hS : IsClosed[scott P univ] S) {D : Set S}
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) (u : S) :
    IsLUB D u ↔ IsLUB (Subtype.val '' D) u.1 := by
  let _ := isDirectedComplete_of_isClosed_scott hS
  let _ := scott P univ
  have _ : IsScott P univ := ⟨rfl⟩
  have hSdir : DirSupClosed S := IsScott.dirSupClosed_of_isClosed hS
  have hDne' : (Subtype.val '' D).Nonempty := hDne.image Subtype.val
  have hDdir' : DirectedOn (· ≤ ·) (Subtype.val '' D) :=
    directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)
  obtain ⟨w, hw⟩ := Order.IsDirectedComplete.exists_isLUB hDne' hDdir'
  have hwS : w ∈ S := hSdir (by rintro _ ⟨x, _, rfl⟩; exact x.2) hDne' hDdir' hw
  have hw_sub : IsLUB D ⟨w, hwS⟩ :=
    ⟨fun x hx ↦ hw.1 (mem_image_of_mem Subtype.val hx),
      fun b hb ↦ hw.2 fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hb hx⟩
  constructor
  · intro hu
    have huw : u = ⟨w, hwS⟩ := hu.unique hw_sub
    simpa [huw] using hw
  · intro hu
    have huw : u.1 = w := hu.unique hw
    have hu_eq : u = ⟨w, hwS⟩ := Subtype.ext huw
    simpa [hu_eq] using hw_sub

/-- On any Scott-closed subset `S` of a directed-complete preorder `P`, the intrinsic Scott
topology on `S` equals the subspace topology induced by `scott P univ`. -/
theorem scott_eq_induced_of_isClosed {P : Type*} [Preorder P] [Order.IsDirectedComplete P]
    {S : Set P} (hS : IsClosed[scott P univ] S) :
    scott S univ = TopologicalSpace.induced (Subtype.val : S → P) (scott P univ) := by
  let _ : TopologicalSpace P := scott P univ
  have _ : IsScott P univ := ⟨rfl⟩
  let _ : TopologicalSpace S := scott S univ
  have _ : IsScott S univ := ⟨rfl⟩
  have hSlow : IsLowerSet S := IsScott.isLowerSet_of_isClosed hS
  have hSdir : DirSupClosed S := IsScott.dirSupClosed_of_isClosed hS
  apply le_antisymm
  · refine continuous_iff_le_induced.mp ?_
    refine continuous_scott_of_scottContinuous fun D hDne hDdir u hu ↦ ?_
    refine ⟨fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hu.1 hx, fun b hb ↦ ?_⟩
    obtain ⟨w, hw⟩ := Order.IsDirectedComplete.exists_isLUB
      (hDne.image Subtype.val) (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h))
    have hwS : w ∈ S := hSdir (by rintro _ ⟨x, _, rfl⟩; exact x.2)
      (hDne.image Subtype.val) (directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)) hw
    have hw_sub : IsLUB D ⟨w, hwS⟩ :=
      ⟨fun x hx ↦ hw.1 (mem_image_of_mem Subtype.val hx),
        fun c hc ↦ hw.2 fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hc hx⟩
    have huw : u.1 ≤ w := hu.2 hw_sub.1
    exact huw.trans (hw.2 hb)
  · intro W hW
    rw [isOpen_induced_iff]
    rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ] at hW
    let U : Set P := Sᶜ ∪ Subtype.val '' W
    have hUup : IsUpperSet U := by
      intro p q hpq hpU
      rcases hpU with hpS | ⟨x, hxW, rfl⟩
      · exact Or.inl fun hqS ↦ hpS (hSlow hpq hqS)
      · by_cases hqS : q ∈ S
        · exact Or.inr ⟨⟨q, hqS⟩, hW.1 hpq hxW, rfl⟩
        · exact Or.inl hqS
    have hUopen : IsOpen[scott P univ] U := by
      rw [IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
      refine ⟨hUup, fun D hDne hDdir u hu huU ↦ ?_⟩
      by_cases huS : u ∈ S
      · have hDS : D ⊆ S := fun d hdD ↦ hSlow (hu.1 hdD) huS
        let D' : Set S := Subtype.val ⁻¹' D
        have hD'ne : D'.Nonempty := by
          obtain ⟨d, hdD⟩ := hDne
          exact ⟨⟨d, hDS hdD⟩, hdD⟩
        have hD'dir : DirectedOn (· ≤ ·) D' := fun x hx y hy ↦ by
          obtain ⟨z, hzD, hxz, hyz⟩ := hDdir x.1 hx y.1 hy
          exact ⟨⟨z, hDS hzD⟩, hzD, hxz, hyz⟩
        have hD'lub : IsLUB D' ⟨u, huS⟩ :=
          ⟨fun x hx ↦ hu.1 hx, fun v hv ↦ hu.2 fun d hdD ↦ hv (a := ⟨d, hDS hdD⟩) hdD⟩
        have huW : ⟨u, huS⟩ ∈ W := by
          rcases huU with huNS | ⟨x, hxW, hxu⟩
          · exact absurd huS huNS
          · have : x = ⟨u, huS⟩ := Subtype.ext hxu
            rwa [← this]
        obtain ⟨d, hdD', hdW⟩ := hW.2 hD'ne hD'dir hD'lub huW
        exact ⟨d.1, hdD', Or.inr ⟨d, hdW, rfl⟩⟩
      · by_cases hDS : D ⊆ S
        · exact absurd (hSdir hDS hDne hDdir hu) huS
        · obtain ⟨d, hdD, hdNS⟩ := not_subset.mp hDS
          exact ⟨d, hdD, Or.inl hdNS⟩
    refine ⟨U, hUopen, ?_⟩
    ext x
    simp [U]

/-- A Scott-closed subset of a directed-complete preorder with sober Scott space has a sober
intrinsic Scott space. -/
theorem quasiSober_of_scott_isClosed {P : Type*} [Preorder P] [Order.IsDirectedComplete P]
    {S : Set P} (hS : IsClosed[scott P univ] S) (hK : QuasiSober (WithScott P)) :
    QuasiSober (WithScott S) := by
  let _ : QuasiSober (WithScott P) := hK
  let emb : Topology.WithScott S → Topology.WithScott P :=
    fun x ↦ WithScott.toScott x.1
  have hcl_emb : Topology.IsClosedEmbedding emb := by
    refine ⟨⟨?_, Subtype.val_injective⟩, ?_⟩
    · refine Topology.IsInducing.mk ?_
      change scott S univ =
        TopologicalSpace.induced emb (inferInstance : TopologicalSpace (WithScott P))
      exact scott_eq_induced_of_isClosed hS
    · have himg : range emb = WithScott.ofScott ⁻¹' S := by
        ext x
        exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨WithScott.ofScott x, hx⟩, rfl⟩⟩
      change IsClosed (range emb)
      rw [himg]
      exact hS
  exact hcl_emb.quasiSober

end Papers.arxiv_2609_21274
