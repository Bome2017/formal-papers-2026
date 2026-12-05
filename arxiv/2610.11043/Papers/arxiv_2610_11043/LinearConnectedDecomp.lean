module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deguang Han, Shankhadeep Mondal, Kai Liu,
   Omar Nour, "Vanishing Moment Dilations and Applications to Balanced and Graph Frames",
   arXiv:2610.11043, https://arxiv.org/abs/2610.11043. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11043.LinearConnectedness

/-!
# Linearly Connected Decomposition of Finite Families and Frames

Construction and uniqueness of the canonical linearly connected `Finpartition` decomposition
(`cor3point7`) of arbitrary finite families and finite frames, together with concrete non-vacuity
and sharpness examples (`twoCompBalancedFrame` and `zeroVecSeqFinThree`).

## Main declarations

* `FiniteFrame.linearlyConnectedSetoid`, `FiniteFrame.linearlyConnectedSetoid_def`,
  `FiniteFrame.linearlyConnectedSetoid_iff`, `FiniteFrame.IsLinearlyConnectedDecomp`,
  `FiniteFrame.isLinearlyConnectedDecomp_def`, `FiniteFrame.isLinearlyConnectedDecomp_iff`,
  `FiniteFrame.iSup_span_finpartition_parts`,
  `FiniteFrame.isLinearlyConnectedDecomp_iff_isInternal`,
  `FiniteFrame.linearlyConnectedDecomp`, `FiniteFrame.linearlyConnectedDecomp_def`,
  `FiniteFrame.mem_part_linearlyConnectedDecomp_iff`,
  `FiniteFrame.mem_parts_linearlyConnectedDecomp_iff`,
  `FiniteFrame.part_linearlyConnectedDecomp_eq_singleton_of_eq_zero`,
  `FiniteFrame.isLinearlyConnectedDecomp_linearlyConnectedDecomp`,
  `FiniteFrame.IsLinearlyConnectedDecomp.eq_linearlyConnectedDecomp`,
  `FiniteFrame.existsUnique_linearlyConnectedDecomp`,
  `FiniteFrame.existsUnique_linearlyConnectedDecomp_of_span_eq_top`,
  `FiniteFrame.IsFrame.span_range_eq_top`,
  `FiniteFrame.IsFrame.existsUnique_linearlyConnectedDecomp`,
  `FiniteFrame.sum_finrank_linearlyConnectedDecomp_of_span_eq_top`,
  `FiniteFrame.IsFrame.sum_finrank_linearlyConnectedDecomp`: canonical linearly connected
  `Finpartition` decomposition (with zero vectors as singleton parts) and frame specialization.
* `FiniteFrame.twoCompBalancedFrame`, `FiniteFrame.twoCompBalancedFrame_def`,
  `FiniteFrame.sum_twoCompBalancedFrame`, `FiniteFrame.isFrame_twoCompBalancedFrame`,
  `FiniteFrame.not_isLinearlyConnected_twoCompBalancedFrame`,
  `FiniteFrame.parts_linearlyConnectedDecomp_twoCompBalancedFrame`,
  `FiniteFrame.finrank_span_twoCompBalancedFrame_parts`, `FiniteFrame.zeroVecSeqFinThree`,
  `FiniteFrame.zeroVecSeqFinThree_def`,
  `FiniteFrame.parts_linearlyConnectedDecomp_zeroVecSeqFinThree`,
  `FiniteFrame.not_linearlyConnectedRel_zero_singleton`: non-vacuity and sharpness witnesses.

## Source correspondence

Corresponds to `main.tex`:
* Lines 1754--1770: `FiniteFrame.linearlyConnectedDecomp`,
  `FiniteFrame.existsUnique_linearlyConnectedDecomp`,
  `FiniteFrame.existsUnique_linearlyConnectedDecomp_of_span_eq_top`,
  `FiniteFrame.IsFrame.existsUnique_linearlyConnectedDecomp`.
* Lines 1864--1914: `FiniteFrame.twoCompBalancedFrame` and its decomposition theorems.

## Formalization Notes

* In `main.tex` line 1760, the statement reads "Let $F=\{f_i\}_{i=1}^N$ be
  a sequence in a Hilbert space $\mathcal H_n$" without repeating the standing hypothesis from
  line 1754 that $F$ spans $\mathcal H_n$, while concluding $\mathcal H_n = \bigoplus_j H_j$.
  We state `existsUnique_linearlyConnectedDecomp` for arbitrary finite families in any module
  (decomposing `Submodule.span 𝕜 (Set.range F)` and treating zero vectors as singleton parts),
  and deduce `existsUnique_linearlyConnectedDecomp_of_span_eq_top` and
  `IsFrame.existsUnique_linearlyConnectedDecomp` under the spanning / frame assumption.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2610_11043

open FiniteFrame
open scoped InnerProductSpace DirectSum

/-! ### Linearly Connected Decomposition -/

section LinearlyConnectedDecomp

variable {𝕜 E ι : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

variable (𝕜) in
/-- Equivalence relation on indices `ι`: two indices are equivalent iff they are equal or their
vectors are linearly `F`-connected (so zero vectors form isolated singleton classes). -/
def linearlyConnectedSetoid (F : ι → E) : Setoid ι where
  r i j := i = j ∨ LinearlyConnectedRel 𝕜 F i j
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun heq ↦ Or.inl heq.symm)
    (fun hr ↦ Or.inr (linearlyConnectedRel_symm hr)), fun h₁ h₂ ↦ h₁.elim (fun heq ↦ heq ▸ h₂)
      fun hr₁ ↦ h₂.elim (fun heq ↦ heq ▸ Or.inr hr₁) fun hr₂ ↦
        Or.inr (linearlyConnectedRel_trans hr₁ hr₂)⟩

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.linearlyConnectedSetoid`. -/
theorem linearlyConnectedSetoid_def (F : ι → E) :
    (linearlyConnectedSetoid 𝕜 F).r = fun i j ↦ i = j ∨ LinearlyConnectedRel 𝕜 F i j := rfl

/-- Characterization of `FiniteFrame.linearlyConnectedSetoid`. -/
@[simp]
theorem linearlyConnectedSetoid_iff {F : ι → E} {i j : ι} :
    (linearlyConnectedSetoid 𝕜 F).r i j ↔ i = j ∨ LinearlyConnectedRel 𝕜 F i j := Iff.rfl

variable (𝕜) in
/-- A `Finpartition` of `Finset.univ` is a linearly connected decomposition of `F` if every part
induces a linearly connected subfamily and the spans of the parts are independent (`iSupIndep`).
-/
def IsLinearlyConnectedDecomp [Fintype ι] [DecidableEq ι] (F : ι → E)
    (P : Finpartition (Finset.univ : Finset ι)) : Prop :=
  (∀ p ∈ P.parts, IsLinearlyConnected 𝕜 (fun k : p ↦ F k.1)) ∧
    iSupIndep (fun p : P.parts ↦ Submodule.span 𝕜 (F '' (p : Set ι)))

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsLinearlyConnectedDecomp`. -/
theorem isLinearlyConnectedDecomp_def [Fintype ι] [DecidableEq ι] (F : ι → E)
    (P : Finpartition (Finset.univ : Finset ι)) :
    IsLinearlyConnectedDecomp 𝕜 F P =
      ((∀ p ∈ P.parts, IsLinearlyConnected 𝕜 (fun k : p ↦ F k.1)) ∧
        iSupIndep (fun p : P.parts ↦ Submodule.span 𝕜 (F '' (p : Set ι)))) := rfl

/-- Characterization of `FiniteFrame.IsLinearlyConnectedDecomp`. -/
@[simp, grind =]
theorem isLinearlyConnectedDecomp_iff [Fintype ι] [DecidableEq ι] {F : ι → E}
    {P : Finpartition (Finset.univ : Finset ι)} :
    IsLinearlyConnectedDecomp 𝕜 F P ↔
      (∀ p ∈ P.parts, IsLinearlyConnected 𝕜 (fun k : p ↦ F k.1)) ∧
        iSupIndep (fun p : P.parts ↦ Submodule.span 𝕜 (F '' (p : Set ι))) := Iff.rfl

/-- For any finite partition `P` of `Finset.univ`, the supremum of the spans of its parts equals
the span of `Set.range F`. -/
theorem iSup_span_finpartition_parts [Fintype ι] [DecidableEq ι] (F : ι → E)
    (P : Finpartition (Finset.univ : Finset ι)) :
    (⨆ p : P.parts, Submodule.span 𝕜 (F '' (p.1 : Set ι))) = Submodule.span 𝕜 (Set.range F) := by
  refine le_antisymm (iSup_le fun p ↦ Submodule.span_mono (Set.image_subset_range F p.1)) ?_
  rw [Submodule.span_le]; rintro x ⟨i, rfl⟩
  obtain ⟨p, hp, hip⟩ := P.exists_mem (Finset.mem_univ i)
  exact le_iSup (fun q : P.parts ↦ Submodule.span 𝕜 (F '' (q.1 : Set ι))) ⟨p, hp⟩
    (Submodule.subset_span ⟨i, hip, rfl⟩)

/-- When `F` spans `E`, `IsLinearlyConnectedDecomp 𝕜 F P` is equivalent to every part being
linearly connected together with an internal direct sum decomposition of `E`. -/
theorem isLinearlyConnectedDecomp_iff_isInternal [Fintype ι] [DecidableEq ι] {F : ι → E}
    (hspan : Submodule.span 𝕜 (Set.range F) = ⊤)
    {P : Finpartition (Finset.univ : Finset ι)} :
    IsLinearlyConnectedDecomp 𝕜 F P ↔
      (∀ p ∈ P.parts, IsLinearlyConnected 𝕜 (fun k : p ↦ F k.1)) ∧
        DirectSum.IsInternal (fun p : P.parts ↦ Submodule.span 𝕜 (F '' (p.1 : Set ι))) := by
  rw [isLinearlyConnectedDecomp_iff, DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top,
    iSup_span_finpartition_parts, hspan, eq_self_iff_true, and_true]

variable (𝕜) in
/-- The canonical linearly connected decomposition of a finite family `F : ι → E`, whose parts
are the equivalence classes of `linearlyConnectedSetoid 𝕜 F`. -/
def linearlyConnectedDecomp [Fintype ι] [DecidableEq ι] (F : ι → E) :
    Finpartition (Finset.univ : Finset ι) :=
  @Finpartition.ofSetoid ι _ _ (linearlyConnectedSetoid 𝕜 F) (Classical.decRel _)

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.linearlyConnectedDecomp`. -/
theorem linearlyConnectedDecomp_def [Fintype ι] [DecidableEq ι] (F : ι → E) :
    linearlyConnectedDecomp 𝕜 F =
      @Finpartition.ofSetoid ι _ _ (linearlyConnectedSetoid 𝕜 F) (Classical.decRel _) := rfl

/-- Membership in the part of `i` in `linearlyConnectedDecomp 𝕜 F`. -/
@[simp, grind =]
theorem mem_part_linearlyConnectedDecomp_iff [Fintype ι] [DecidableEq ι] {F : ι → E} {i j : ι} :
    j ∈ (linearlyConnectedDecomp 𝕜 F).part i ↔ i = j ∨ LinearlyConnectedRel 𝕜 F i j := by
  rw [linearlyConnectedDecomp_def]
  exact @Finpartition.mem_part_ofSetoid_iff_rel ι _ i _ (linearlyConnectedSetoid 𝕜 F)
    (Classical.decRel _) j

/-- A subset `p` is a part of `linearlyConnectedDecomp 𝕜 F` iff it is `part i` for some `i`. -/
theorem mem_parts_linearlyConnectedDecomp_iff [Fintype ι] [DecidableEq ι] {F : ι → E}
    {p : Finset ι} :
    p ∈ (linearlyConnectedDecomp 𝕜 F).parts ↔
      ∃ i : ι, p = (linearlyConnectedDecomp 𝕜 F).part i := by
  refine ⟨fun hp ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ (linearlyConnectedDecomp 𝕜 F).part_mem.mpr
    (Finset.mem_univ i)⟩
  obtain ⟨i, hi⟩ := (linearlyConnectedDecomp 𝕜 F).nonempty_of_mem_parts hp
  exact ⟨i, ((linearlyConnectedDecomp 𝕜 F).part_eq_of_mem hp hi).symm⟩

/-- Every index `i` with `F i = 0` forms a singleton part `{i}` in `linearlyConnectedDecomp`. -/
theorem part_linearlyConnectedDecomp_eq_singleton_of_eq_zero [Fintype ι] [DecidableEq ι]
    {F : ι → E} {i : ι} (hzero : F i = 0) :
    (linearlyConnectedDecomp 𝕜 F).part i = {i} := by
  ext j; simp only [mem_part_linearlyConnectedDecomp_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ h.elim Eq.symm (fun hr ↦ absurd hzero hr.ne_zero_left), fun h ↦ Or.inl h.symm⟩

private lemma linearlyConnectedRel_mem_of_witness [DecidableEq ι] {F : ι → E} {i j : ι}
    {S : Finset ι} (hjS : j ∉ S)
    (hli : LinearIndependent 𝕜 (fun k : ((insert j S : Finset ι) : Set ι) ↦ F k.1))
    {c : ι → 𝕜} (hi : F i ≠ 0) (hcj : c j ≠ 0) (hcS : ∀ k ∈ S, c k ≠ 0)
    (hsum : F i = c j • F j + ∑ k ∈ S, c k • F k) {m : ι} (hm : m ∈ S) :
    LinearlyConnectedRel 𝕜 F i m := by
  have hm_ne_j : m ≠ j := fun h ↦ hjS (h ▸ hm)
  have hFm : F m ≠ 0 := hli.ne_zero ⟨m, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm)⟩
  let S' := insert j (S.erase m)
  have hmS' : m ∉ S' := by
    simp only [S', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
    exact ⟨hm_ne_j, fun h _ ↦ h rfl⟩
  have hins : insert m S' = insert j S := by
    ext x; by_cases hxm : x = m <;> simp [S', hxm, hm]
  refine ⟨hi, hFm, S', hmS', ?_, c, hcS m hm, fun k hk ↦ ?_, ?_⟩
  · rw [← Finset.coe_insert, hins]; exact hli
  · rcases Finset.mem_insert.mp hk with rfl | hk_er
    · exact hcj
    · exact hcS k (Finset.erase_subset m S hk_er)
  · rw [Finset.sum_insert (fun h ↦ hjS (Finset.erase_subset m S h))]
    have hS_er := Finset.add_sum_erase S (fun k ↦ c k • F k) hm
    rw [hsum, ← hS_er]; abel

private lemma linearIndependent_subtype_of_finset [DecidableEq ι] {F : ι → E} {q : Finset ι}
    {T : Finset q} (hT : LinearIndependent 𝕜 (fun k : ((T.image Subtype.val : Finset ι) : Set ι) ↦
      F k.1)) :
    LinearIndependent 𝕜 (fun k : (T : Set q) ↦ F k.1.1) := by
  rw [linearIndependent_coe_finset_iff (fun x : q ↦ F x.1) T]
  rw [linearIndependent_coe_finset_iff] at hT
  intro g hg k hk
  let g' : ι → 𝕜 := fun x ↦ if hx : x ∈ q then g ⟨x, hx⟩ else 0
  have hsum' : ∑ x ∈ T.image Subtype.val, g' x • F x = 0 := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext hxy), ← hg]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [g', x.2]
  simpa [g', k.2] using hT g' hsum' k.1 (Finset.mem_image_of_mem Subtype.val hk)

/-- The canonical partition `linearlyConnectedDecomp 𝕜 F` is a linearly connected
decomposition of `F`. -/
theorem isLinearlyConnectedDecomp_linearlyConnectedDecomp [Fintype ι] [DecidableEq ι]
    (F : ι → E) :
    IsLinearlyConnectedDecomp 𝕜 F (linearlyConnectedDecomp 𝕜 F) := by
  let P := linearlyConnectedDecomp 𝕜 F
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · obtain ⟨i, hi_eq⟩ := mem_parts_linearlyConnectedDecomp_iff.mp hp
    subst hi_eq
    by_cases hFi : F i = 0
    · have : Subsingleton (P.part i) := ⟨fun a b ↦ Subtype.ext (by
        have ha : a.1 ∈ ({i} : Finset ι) :=
          part_linearlyConnectedDecomp_eq_singleton_of_eq_zero (𝕜 := 𝕜) hFi ▸ a.2
        have hb : b.1 ∈ ({i} : Finset ι) :=
          part_linearlyConnectedDecomp_eq_singleton_of_eq_zero (𝕜 := 𝕜) hFi ▸ b.2
        exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)⟩
      exact isLinearlyConnected_subsingleton (𝕜 := 𝕜) (fun k : P.part i ↦ F k.1)
    · have hnonzero : ∀ a : P.part i, F a.1 ≠ 0 := fun a ↦
        (mem_part_linearlyConnectedDecomp_iff.mp a.2).elim (fun h ↦ h ▸ hFi)
          LinearlyConnectedRel.ne_zero_right
      rw [isLinearlyConnected_iff_forall_linearlyConnectedRel hnonzero]
      intro a b
      have hrel_ia : LinearlyConnectedRel 𝕜 F i a.1 :=
        (mem_part_linearlyConnectedDecomp_iff.mp a.2).elim
          (fun h ↦ h ▸ linearlyConnectedRel_refl hFi) id
      have hrel_ib : LinearlyConnectedRel 𝕜 F i b.1 :=
        (mem_part_linearlyConnectedDecomp_iff.mp b.2).elim
          (fun h ↦ h ▸ linearlyConnectedRel_refl hFi) id
      rcases linearlyConnectedRel_trans (linearlyConnectedRel_symm hrel_ia) hrel_ib with
        ⟨ha0, hb0, S, hbS, hli, c, hcb, hcS, hsum⟩
      rw [← Finset.coe_insert] at hli
      have hS_sub : S ⊆ P.part i := fun k hkS ↦ mem_part_linearlyConnectedDecomp_iff.mpr
        (Or.inr (linearlyConnectedRel_trans hrel_ia
          (linearlyConnectedRel_mem_of_witness hbS hli ha0 hcb hcS hsum hkS)))
      let Sp : Finset (P.part i) := S.attach.map
        ⟨fun k : S ↦ (⟨k.1, hS_sub k.2⟩ : P.part i),
          fun _ _ heq ↦ Subtype.ext (congrArg (fun x : P.part i ↦ x.1) heq)⟩
      have hbSp : b ∉ Sp := fun hmem ↦ by
        rcases Finset.mem_map.mp hmem with ⟨k, _, heq⟩
        exact hbS ((congrArg (fun x : P.part i ↦ x.1) heq) ▸ k.2)
      have himg : (insert b Sp).image Subtype.val = insert b.1 S := by
        ext x; simp only [Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨y, rfl | hySp, rfl⟩
          · exact Or.inl rfl
          · rcases Finset.mem_map.mp hySp with ⟨k, _, rfl⟩; exact Or.inr k.2
        · rintro (rfl | hxS)
          · exact ⟨b, Or.inl rfl, rfl⟩
          · exact ⟨⟨x, hS_sub hxS⟩, Or.inr (Finset.mem_map.mpr
              ⟨⟨x, hxS⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩
      refine ⟨ha0, hb0, Sp, hbSp, ?_, fun k ↦ c k.1, hcb, fun k hk ↦ ?_, ?_⟩
      · rw [← Finset.coe_insert]; exact linearIndependent_subtype_of_finset (himg ▸ hli)
      · rcases Finset.mem_map.mp hk with ⟨m, _, rfl⟩; exact hcS m.1 m.2
      · change F a.1 = c b.1 • F b.1 + ∑ k ∈ Sp, c k.1 • F k.1
        rw [hsum, Finset.sum_map]; congr 1; exact (Finset.sum_attach S (fun x ↦ c x • F x)).symm
  · rw [iSupIndep_def]; intro p₀; rw [Submodule.disjoint_def]; intro v hv1 hv2; by_contra hv0
    have hle : (⨆ q ≠ p₀, Submodule.span 𝕜 (F '' (q.1 : Set ι))) ≤
        Submodule.span 𝕜 (F '' ((p₀.1ᶜ : Finset ι) : Set ι)) := iSup₂_le fun q hqp ↦
      Submodule.span_mono fun y ⟨k, hkq, hky⟩ ↦ ⟨k, Finset.mem_coe.mpr (Finset.mem_compl.mpr
        (Finset.disjoint_left.mp (P.disjoint q.2 p₀.2 (fun h ↦ hqp (Subtype.ext h))) hkq)), hky⟩
    obtain ⟨C, hC, ⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      exists_circuit_of_disjoint_span_inter_ne_bot hv0 ⟨hv1, hle hv2⟩
    obtain ⟨haC, ha_p₀⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbC, hb_p₀c⟩ := Finset.mem_inter.mp hb
    have hrel_ab : LinearlyConnectedRel 𝕜 F a b :=
      hC.linearlyConnectedRel haC hbC (fun h ↦ (Finset.mem_compl.mp hb_p₀c) (h ▸ ha_p₀))
    have hp₀_eq : p₀.1 = P.part a := (P.part_eq_of_mem p₀.2 ha_p₀).symm
    obtain ⟨i, hi_eq⟩ := mem_parts_linearlyConnectedDecomp_iff.mp p₀.2
    have hrel_ia : LinearlyConnectedRel 𝕜 F i a :=
      (mem_part_linearlyConnectedDecomp_iff.mp (hi_eq ▸ ha_p₀)).elim
        (fun h ↦ by subst h; exact linearlyConnectedRel_refl hrel_ab.ne_zero_left) id
    exact (Finset.mem_compl.mp hb_p₀c) (hp₀_eq ▸ (by
      rw [← hp₀_eq, hi_eq]
      exact mem_part_linearlyConnectedDecomp_iff.mpr
        (Or.inr (linearlyConnectedRel_trans hrel_ia hrel_ab))))

private lemma linearIndependent_image_subtype [DecidableEq ι] {F : ι → E} {q : Finset ι}
    {T : Finset q} (hT : LinearIndependent 𝕜 (fun k : (T : Set q) ↦ F k.1.1)) :
    LinearIndependent 𝕜 (fun k : ((T.image Subtype.val : Finset ι) : Set ι) ↦ F k.1) := by
  rw [linearIndependent_coe_finset_iff (fun x : q ↦ F x.1) T] at hT
  rw [linearIndependent_coe_finset_iff]
  intro g hg k hk
  rw [Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext hxy)] at hg
  rcases Finset.mem_image.mp hk with ⟨⟨k, hkq⟩, hkT, rfl⟩
  exact hT (g ∘ Subtype.val) hg ⟨k, hkq⟩ hkT

/-- Uniqueness of the linearly connected decomposition: any `Finpartition` satisfying
`IsLinearlyConnectedDecomp 𝕜 F Q` equals `linearlyConnectedDecomp 𝕜 F`. -/
theorem IsLinearlyConnectedDecomp.eq_linearlyConnectedDecomp [Fintype ι] [DecidableEq ι]
    {F : ι → E} {Q : Finpartition (Finset.univ : Finset ι)}
    (hQ : IsLinearlyConnectedDecomp 𝕜 F Q) :
    Q = linearlyConnectedDecomp 𝕜 F := by
  let P := linearlyConnectedDecomp 𝕜 F
  have hpart_iff : ∀ i j : ι, j ∈ Q.part i ↔ j ∈ P.part i := by
    intro i j
    constructor
    · intro hjQ
      by_cases hij : i = j
      · exact mem_part_linearlyConnectedDecomp_iff.mpr (Or.inl hij)
      · let q := Q.part i
        have hiq : i ∈ q := Q.mem_part (Finset.mem_univ i)
        have hnt : Nontrivial q := ⟨⟨⟨i, hiq⟩, ⟨j, hjQ⟩, fun h ↦ hij (congrArg Subtype.val h)⟩⟩
        have hq_lc : IsLinearlyConnected 𝕜 (fun k : q ↦ F k.1) :=
          hQ.1 q (Q.part_mem.mpr (Finset.mem_univ i))
        rcases (isLinearlyConnected_iff_forall_linearlyConnectedRel hq_lc.ne_zero_of_nontrivial).mp
            hq_lc ⟨i, hiq⟩ ⟨j, hjQ⟩ with
          ⟨hi0, hj0, Sq, hjb_not, hli_q, c_q, hcj_q, hcS_q, hsum_q⟩
        rw [← Finset.coe_insert] at hli_q
        let S : Finset ι := Sq.image Subtype.val
        have hjS : j ∉ S := fun hmem ↦ by
          rcases Finset.mem_image.mp hmem with ⟨k, hk, heq⟩
          exact hjb_not ((Subtype.ext heq : k = ⟨j, hjQ⟩) ▸ hk)
        let c : ι → 𝕜 := fun x ↦ if hx : x ∈ q then c_q ⟨x, hx⟩ else 0
        have hc_eq : ∀ {x : ι} (hx : x ∈ q), c x = c_q ⟨x, hx⟩ := fun hx ↦ by
          dsimp [c]; split_ifs; rfl
        have himg : (insert ⟨j, hjQ⟩ Sq).image Subtype.val = insert j S := by
          ext x; simp [S, Finset.mem_image]
        refine mem_part_linearlyConnectedDecomp_iff.mpr (Or.inr ⟨hi0, hj0, S, hjS, ?_, c, ?_,
          fun k hk ↦ ?_, ?_⟩)
        · rw [← Finset.coe_insert, ← himg]; exact linearIndependent_image_subtype hli_q
        · rw [hc_eq hjQ]; exact hcj_q
        · rcases Finset.mem_image.mp hk with ⟨⟨y, hy⟩, hy_mem, rfl⟩
          rw [hc_eq hy]; exact hcS_q ⟨y, hy⟩ hy_mem
        · change (fun k : q ↦ F k.1) ⟨i, hiq⟩ = _
          rw [hsum_q, Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext hxy), hc_eq hjQ]
          congr 1; exact Finset.sum_congr rfl fun x _ ↦ by rw [hc_eq x.2]
    · intro hjP
      rcases mem_part_linearlyConnectedDecomp_iff.mp hjP with rfl | hrel
      · exact Q.mem_part (Finset.mem_univ i)
      · by_contra hjQ
        rcases hrel with ⟨_, _, S, hjS, hli, c, hcj, hcS, hsum⟩
        rw [← Finset.coe_insert] at hli
        have hij : i ≠ j := fun h ↦ hjQ (h ▸ Q.mem_part (Finset.mem_univ i))
        have hiS : i ∉ S := notMem_of_linearlyConnectedRel_witness hij hjS hli hcj hsum
        let d : ι → 𝕜 := fun x ↦ if x = i then -1 else if x ∈ insert j S then c x else 0
        have hd_sum : ∑ x : ι, d x • F x = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ (insert i (insert j S))) fun x _ hx ↦ by
            simp only [Finset.mem_insert, not_or] at hx; simp [d, hx.1, hx.2.1, hx.2.2],
            Finset.sum_insert (fun hm ↦ (Finset.mem_insert.mp hm).elim hij hiS),
            Finset.sum_insert hjS]
          have hS_d : ∑ k ∈ S, d k • F k = ∑ k ∈ S, c k • F k := Finset.sum_congr rfl fun k hk ↦ by
            dsimp [d]; split_ifs with h1 h2
            · exact absurd (h1 ▸ hk) hiS
            · rfl
            · exact absurd (Finset.mem_insert_of_mem hk) h2
          simp only [d, ↓reduceIte, hij.symm, Finset.mem_insert_self, neg_smul, one_smul, hS_d]
          rw [hsum]; abel
        let w : Q.parts → E := fun q ↦ ∑ x ∈ q.1, d x • F x
        have hw_sum : ∑ q : Q.parts, w q = 0 := by
          rw [Finset.sum_coe_sort Q.parts (fun q ↦ ∑ x ∈ q, d x • F x)]
          change ∑ q ∈ Q.parts, ∑ x ∈ id q, d x • F x = 0
          rw [← Finset.sum_biUnion Q.disjoint, Q.biUnion_parts]; exact hd_sum
        let qj : Q.parts := ⟨Q.part j, Q.part_mem.mpr (Finset.mem_univ j)⟩
        have hqj0 : ∑ x ∈ qj.1, d x • F x = 0 := ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
          hQ.2 Finset.univ w (fun q _ ↦ Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _
            (Submodule.subset_span ⟨x, Finset.mem_coe.mpr hx, rfl⟩)) hw_sum) qj (Finset.mem_univ qj)
        have hi_not_qj : i ∉ qj.1 := fun hi_mem ↦
          hjQ ((Q.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).mpr
            (Q.part_eq_of_mem qj.2 hi_mem).symm)
        let g : ι → 𝕜 := fun x ↦ if x ∈ qj.1 ∩ insert j S then c x else 0
        have hqj_eq : ∑ x ∈ qj.1 ∩ insert j S, d x • F x = 0 := by
          rw [Finset.sum_subset Finset.inter_subset_left (fun x hx hx_not ↦ by
            have hxi : x ≠ i := fun h ↦ hi_not_qj (h ▸ hx)
            have hx_ins : x ∉ insert j S := fun hm ↦ hx_not (Finset.mem_inter.mpr ⟨hx, hm⟩)
            dsimp [d]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxi),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hx_ins), zero_smul]), hqj0]
        have hg_sum : ∑ x ∈ insert j S, g x • F x = 0 := by
          rw [← Finset.sum_subset Finset.inter_subset_right (fun x _ hx ↦ by
            dsimp [g]; rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hx, zero_smul]), ← hqj_eq]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxi : x ≠ i := fun h ↦ hi_not_qj (h ▸ (Finset.mem_inter.mp hx).1)
          rw [show g x = c x by dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h],
            show d x = c x by dsimp [d]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxi,
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_inter.mp hx).2 h]]
        have hj_mem : j ∈ qj.1 ∩ insert j S :=
          Finset.mem_inter.mpr ⟨Q.mem_part (Finset.mem_univ j), Finset.mem_insert_self j S⟩
        exact hcj ((show g j = c j by dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj_mem h]) ▸
          (linearIndependent_coe_finset_iff F (insert j S)).mp hli g hg_sum j
            (Finset.mem_insert_self j S))
  ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Q.nonempty_of_mem_parts hp
    exact (show p = P.part i by rw [← Q.part_eq_of_mem hp hi]; ext j; exact hpart_iff i j) ▸
      P.part_mem.mpr (Finset.mem_univ i)
  · obtain ⟨i, hi⟩ := P.nonempty_of_mem_parts hp
    exact (show p = Q.part i by rw [← P.part_eq_of_mem hp hi]; ext j; exact (hpart_iff i j).symm) ▸
      Q.part_mem.mpr (Finset.mem_univ i)

/-- Every finite vector family admits a unique linearly connected `Finpartition` decomposition
(handling arbitrary vectors, including zero vectors as singleton parts). -/
theorem existsUnique_linearlyConnectedDecomp [Fintype ι] [DecidableEq ι] (F : ι → E) :
    ∃! P : Finpartition (Finset.univ : Finset ι), IsLinearlyConnectedDecomp 𝕜 F P :=
  ⟨linearlyConnectedDecomp 𝕜 F, isLinearlyConnectedDecomp_linearlyConnectedDecomp F,
    fun _ hP ↦ hP.eq_linearlyConnectedDecomp⟩

/-- Every finite spanning family admits a unique `Finpartition` into linearly connected
subfamilies whose spans form an internal direct sum of `E`. -/
theorem existsUnique_linearlyConnectedDecomp_of_span_eq_top [Fintype ι] [DecidableEq ι]
    {F : ι → E} (hspan : Submodule.span 𝕜 (Set.range F) = ⊤) :
    ∃! P : Finpartition (Finset.univ : Finset ι),
      (∀ p ∈ P.parts, IsLinearlyConnected 𝕜 (fun k : p ↦ F k.1)) ∧
        DirectSum.IsInternal (fun p : P.parts ↦ Submodule.span 𝕜 (F '' (p.1 : Set ι))) := by
  simpa only [← isLinearlyConnectedDecomp_iff_isInternal hspan] using
    existsUnique_linearlyConnectedDecomp (𝕜 := 𝕜) F

/-- When `F` spans `E`, the finranks of the component spans in `linearlyConnectedDecomp 𝕜 F`
sum to `Module.finrank 𝕜 E`. -/
theorem sum_finrank_linearlyConnectedDecomp_of_span_eq_top [Fintype ι] [DecidableEq ι]
    {F : ι → E} (hspan : Submodule.span 𝕜 (Set.range F) = ⊤) :
    ∑ p ∈ (linearlyConnectedDecomp 𝕜 F).parts,
        Module.finrank 𝕜 (Submodule.span 𝕜 (F '' (p : Set ι))) =
      Module.finrank 𝕜 E := by
  have hdec := (isLinearlyConnectedDecomp_iff_isInternal hspan).mp
    (isLinearlyConnectedDecomp_linearlyConnectedDecomp F)
  have hfin : ∀ p : (linearlyConnectedDecomp 𝕜 F).parts,
      Module.Finite 𝕜 (Submodule.span 𝕜 (F '' (p.1 : Set ι))) := fun p ↦
    Module.Finite.iff_fg.mpr (Submodule.fg_span (p.1.finite_toSet.image F))
  let e : (⨁ p : (linearlyConnectedDecomp 𝕜 F).parts,
      Submodule.span 𝕜 (F '' (p.1 : Set ι))) ≃ₗ[𝕜] E :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hdec.2
  rw [← e.finrank_eq, Module.finrank_directSum,
    Finset.sum_coe_sort (linearlyConnectedDecomp 𝕜 F).parts
      (fun p ↦ Module.finrank 𝕜 (Submodule.span 𝕜 (F '' (p : Set ι))))]

end LinearlyConnectedDecomp

section IsFrameDecomp

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [Fintype ι]

/-- In a finite-dimensional inner product space, every finite frame spans the ambient space. -/
theorem IsFrame.span_range_eq_top {F : ι → E} (hF : IsFrame 𝕜 F) :
    Submodule.span 𝕜 (Set.range F) = ⊤ := by
  obtain ⟨A, B, hAB⟩ := hF; rw [eq_top_iff]; intro x _
  set W : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range F)
  have hsub : x - W.starProjection x = 0 := by
    have horth : ∀ i : ι, ⟪F i, x - W.starProjection x⟫_𝕜 = 0 := fun i ↦
      inner_eq_zero_symm.mp
        (W.starProjection_inner_eq_zero x (F i) (Submodule.subset_span ⟨i, rfl⟩))
    have hlo := hAB.lower_bound (x - W.starProjection x)
    simp only [horth, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hlo
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [hAB.pos_lower, sq_nonneg ‖x - W.starProjection x‖]) (sq_nonneg _)))
  rw [← sub_add_cancel x (W.starProjection x), hsub, zero_add]; exact W.starProjection_apply_mem x

/-- Every finite frame in a finite-dimensional inner product space admits a unique `Finpartition`
into linearly connected subfamilies whose spans form an internal direct sum of `E`. -/
theorem IsFrame.existsUnique_linearlyConnectedDecomp [DecidableEq ι] {F : ι → E}
    (hF : IsFrame 𝕜 F) :
    ∃! P : Finpartition (Finset.univ : Finset ι),
      (∀ p ∈ P.parts, IsLinearlyConnected 𝕜 (fun k : p ↦ F k.1)) ∧
        DirectSum.IsInternal (fun p : P.parts ↦ Submodule.span 𝕜 (F '' (p.1 : Set ι))) :=
  existsUnique_linearlyConnectedDecomp_of_span_eq_top (span_range_eq_top hF)

/-- For any finite frame `F`, the finranks of the component spans in
`linearlyConnectedDecomp 𝕜 F` sum to `Module.finrank 𝕜 E`. -/
theorem IsFrame.sum_finrank_linearlyConnectedDecomp [DecidableEq ι] {F : ι → E}
    (hF : IsFrame 𝕜 F) :
    ∑ p ∈ (linearlyConnectedDecomp 𝕜 F).parts,
        Module.finrank 𝕜 (Submodule.span 𝕜 (F '' (p : Set ι))) = Module.finrank 𝕜 E :=
  sum_finrank_linearlyConnectedDecomp_of_span_eq_top (span_range_eq_top hF)

end IsFrameDecomp

/-! ### Concrete Witnesses and Worked Examples -/

section Witnesses

private def twoPartFinpartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₁ p₂ : Finset ι) (hne1 : p₁.Nonempty) (hne2 : p₂.Nonempty) (hdisj : Disjoint p₁ p₂)
    (huniv : p₁ ∪ p₂ = Finset.univ) : Finpartition (Finset.univ : Finset ι) :=
  Finpartition.ofExistsUnique {p₁, p₂} (fun p _ ↦ Finset.subset_univ p)
    (fun a _ ↦ by
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ a) with ha1 | ha2
      · refine ⟨p₁, ⟨Finset.mem_insert_self _ _, ha1⟩, fun q ⟨hq1, hq2⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hq1 with rfl | hq2'; · rfl
        · exact absurd (Finset.mem_singleton.mp hq2' ▸ hq2) (Finset.disjoint_left.mp hdisj ha1)
      · refine ⟨p₂, ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ha2⟩,
          fun q ⟨hq1, hq2⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hq1 with rfl | hq2'
        · exact absurd hq2 (Finset.disjoint_right.mp hdisj ha2)
        · exact Finset.mem_singleton.mp hq2')
    (fun hmem ↦ (Finset.mem_insert.mp hmem).elim (fun h ↦ hne1.ne_empty h.symm)
      (fun h ↦ hne2.ne_empty (Finset.mem_singleton.mp h).symm))

private lemma iSupIndep_twoPartFinpartition {𝕜 E ι : Type*} [DivisionRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Fintype ι] [DecidableEq ι] (F : ι → E) (p₁ p₂ : Finset ι)
    (hne1 : p₁.Nonempty) (hne2 : p₂.Nonempty) (hdisj : Disjoint p₁ p₂)
    (huniv : p₁ ∪ p₂ = Finset.univ)
    (hspan_disj : Disjoint (Submodule.span 𝕜 (F '' (p₁ : Set ι)))
      (Submodule.span 𝕜 (F '' (p₂ : Set ι)))) :
    iSupIndep (fun p : (twoPartFinpartition p₁ p₂ hne1 hne2 hdisj huniv).parts ↦
      Submodule.span 𝕜 (F '' (p.1 : Set ι))) := by
  rw [iSupIndep_def]; intro q; rw [Submodule.disjoint_def]; intro v hv1 hv2
  have hle : ∀ {A B : Finset ι}, q.1 = A → (∀ r : (twoPartFinpartition p₁ p₂ hne1 hne2 hdisj
      huniv).parts, r.1 = A ∨ r.1 = B) → (⨆ r ≠ q, Submodule.span 𝕜 (F '' (r.1 : Set ι))) ≤
      Submodule.span 𝕜 (F '' (B : Set ι)) := fun hq hr ↦ iSup₂_le fun r hrq ↦
    Submodule.span_mono <| (hr r).elim (fun h ↦ absurd (Subtype.ext (h.trans hq.symm)) hrq)
      (fun h ↦ h ▸ Set.Subset.rfl)
  rcases (by simpa [twoPartFinpartition] using q.2 : q.1 = p₁ ∨ q.1 = p₂) with hq1 | hq2
  · exact (Submodule.disjoint_def.mp hspan_disj) v (hq1 ▸ hv1)
      (hle hq1 (fun r ↦ by simpa [twoPartFinpartition] using r.2) hv2)
  · exact (Submodule.disjoint_def.mp hspan_disj.symm) v (hq2 ▸ hv1)
      (hle hq2 (fun r ↦ (by simpa [twoPartFinpartition] using r.2 : r.1 = p₁ ∨ r.1 = p₂).symm) hv2)

private lemma isLinearlyConnected_three_of_witness {𝕜 E ι : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Fintype ι] {F : ι → E}
    (a b c : ι) (hab : a ≠ b) (huniv : ∀ x : ι, x = a ∨ x = b ∨ x = c)
    (hnz : ∀ x, F x ≠ 0) (hli : LinearIndependent 𝕜 ![F a, F b]) {α β : 𝕜}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hsum : F c = α • F a + β • F b) :
    IsLinearlyConnected 𝕜 F := by
  classical
  have hli_ins : LinearIndependent 𝕜 (fun k : ((insert a ({b} : Finset ι) : Finset ι) :
      Set ι) ↦ F k.1) := by
    rw [linearIndependent_coe_finset_iff]; intro g hg k hk
    rw [Finset.sum_insert (Finset.notMem_singleton.mpr hab), Finset.sum_singleton] at hg
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![g a, g b]
      (by simpa [Fin.sum_univ_two] using hg)
    rcases Finset.mem_insert.mp hk with rfl | hkb
    · exact h0 0
    · exact (Finset.mem_singleton.mp hkb).symm ▸ h0 1
  rw [isLinearlyConnected_iff_forall_linearlyConnectedRel hnz]
  let coeff : ι → 𝕜 := fun k ↦ if k = a then α else β
  have hnot : a ∉ ({b} : Finset ι) := Finset.notMem_singleton.mpr hab
  have hsum' : F c = coeff a • F a + ∑ k ∈ ({b} : Finset ι), coeff k • F k := by
    simpa [coeff, hab.symm] using hsum
  have hc_b : ∀ k ∈ ({b} : Finset ι), coeff k ≠ 0 := fun k hk ↦ by
    rw [Finset.mem_singleton.mp hk]; simp [coeff, hab.symm, hβ]
  have hall : ∀ x : ι, LinearlyConnectedRel 𝕜 F c x := fun x ↦ by
    rcases huniv x with rfl | rfl | rfl
    · exact ⟨hnz c, hnz x, {b}, hnot, by rw [← Finset.coe_insert]; exact hli_ins, coeff,
        by simp [coeff, hα], hc_b, hsum'⟩
    · exact linearlyConnectedRel_mem_of_witness hnot hli_ins (hnz c) (by simp [coeff, hα])
        hc_b hsum' (Finset.mem_singleton_self x)
    · exact linearlyConnectedRel_refl (hnz x)
  intro x y; exact linearlyConnectedRel_trans (linearlyConnectedRel_symm (hall x)) (hall y)

/-- Two-component balanced frame in `EuclideanSpace ℝ (Fin 4)` from the componentwise
graph-frame example: `{(1,0,0,0), (0,1,0,0), (-1,-1,0,0), (0,0,1,0), (0,0,1,1), (0,0,-2,-1)}`.
-/
def twoCompBalancedFrame : Fin 6 → EuclideanSpace ℝ (Fin 4) := fun i ↦ match i with
  | 0 => WithLp.toLp 2 ![1, 0, 0, 0] | 1 => WithLp.toLp 2 ![0, 1, 0, 0]
  | 2 => WithLp.toLp 2 ![-1, -1, 0, 0] | 3 => WithLp.toLp 2 ![0, 0, 1, 0]
  | 4 => WithLp.toLp 2 ![0, 0, 1, 1] | 5 => WithLp.toLp 2 ![0, 0, -2, -1]

/-- Definitional equation for `FiniteFrame.twoCompBalancedFrame`. -/
theorem twoCompBalancedFrame_def : twoCompBalancedFrame = fun i : Fin 6 ↦ match i with
    | 0 => WithLp.toLp 2 ![1, 0, 0, 0] | 1 => WithLp.toLp 2 ![0, 1, 0, 0]
    | 2 => WithLp.toLp 2 ![-1, -1, 0, 0] | 3 => WithLp.toLp 2 ![0, 0, 1, 0]
    | 4 => WithLp.toLp 2 ![0, 0, 1, 1] | 5 => WithLp.toLp 2 ![0, 0, -2, -1] := rfl

/-- `twoCompBalancedFrame` is balanced: the sum of its six vectors is `0`. -/
theorem sum_twoCompBalancedFrame : ∑ i : Fin 6, twoCompBalancedFrame i = 0 := by
  ext j; fin_cases j <;> · simp only [Fin.sum_univ_six, PiLp.add_apply, PiLp.zero_apply,
    twoCompBalancedFrame]; norm_num

/-- `twoCompBalancedFrame` is a finite frame for `EuclideanSpace ℝ (Fin 4)`. -/
theorem isFrame_twoCompBalancedFrame : IsFrame ℝ twoCompBalancedFrame := by
  rw [isFrame_iff_span_range_eq_top, eq_top_iff]; intro x _
  set W := Submodule.span ℝ (Set.range twoCompBalancedFrame)
  have hsingle : ∀ j : Fin 4, EuclideanSpace.single j (1 : ℝ) ∈ W := fun j ↦ by
    fin_cases j
    · exact (by ext k; fin_cases k <;> simp [twoCompBalancedFrame, EuclideanSpace.single] :
        EuclideanSpace.single (0 : Fin 4) (1 : ℝ) = twoCompBalancedFrame 0) ▸
        Submodule.subset_span ⟨0, rfl⟩
    · exact (by ext k; fin_cases k <;> simp [twoCompBalancedFrame, EuclideanSpace.single] :
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ) = twoCompBalancedFrame 1) ▸
        Submodule.subset_span ⟨1, rfl⟩
    · exact (by ext k; fin_cases k <;> simp [twoCompBalancedFrame, EuclideanSpace.single] :
        EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = twoCompBalancedFrame 3) ▸
        Submodule.subset_span ⟨3, rfl⟩
    · exact (by ext k; fin_cases k <;> simp [twoCompBalancedFrame, EuclideanSpace.single] :
        EuclideanSpace.single (3 : Fin 4) (1 : ℝ) = twoCompBalancedFrame 4 -
          twoCompBalancedFrame 3) ▸ W.sub_mem (Submodule.subset_span ⟨4, rfl⟩)
            (Submodule.subset_span ⟨3, rfl⟩)
  rw [show x = ∑ j : Fin 4, x j • EuclideanSpace.single j (1 : ℝ) by
    ext k; simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single]; fin_cases k <;> simp]
  exact W.sum_mem fun j _ ↦ W.smul_mem (x j) (hsingle j)

private lemma span_twoComp_coord_zero {S : Finset (Fin 6)} (j₁ j₂ : Fin 4)
    (hS : ∀ i ∈ S, twoCompBalancedFrame i j₁ = 0 ∧ twoCompBalancedFrame i j₂ = 0)
    {w : EuclideanSpace ℝ (Fin 4)}
    (hw : w ∈ Submodule.span ℝ (twoCompBalancedFrame '' (S : Set (Fin 6)))) :
    w j₁ = 0 ∧ w j₂ = 0 := by
  refine Submodule.span_induction (fun z hz ↦ ?_) ⟨rfl, rfl⟩
    (fun _ _ _ _ hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩)
    (fun _ _ _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩) hw
  rcases hz with ⟨i, hi, rfl⟩; exact hS i hi

private lemma disjoint_span_twoComp :
    Disjoint
      (Submodule.span ℝ (twoCompBalancedFrame '' (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))))
      (Submodule.span ℝ (twoCompBalancedFrame ''
        ((({0, 1, 2} : Finset (Fin 6))ᶜ : Finset (Fin 6)) : Set (Fin 6)))) := by
  rw [Submodule.disjoint_def]; intro v hv1 hv2
  have h23 := span_twoComp_coord_zero 2 3
    (fun i hi ↦ by fin_cases i <;> simp_all [twoCompBalancedFrame]) hv1
  have h01 := span_twoComp_coord_zero 0 1
    (fun i hi ↦ by fin_cases i <;> simp_all [twoCompBalancedFrame]) hv2
  ext j; fin_cases j <;> simp [h01.1, h01.2, h23.1, h23.2]

/-- `twoCompBalancedFrame` is not linearly connected as a single family. -/
theorem not_isLinearlyConnected_twoCompBalancedFrame :
    ¬ IsLinearlyConnected ℝ twoCompBalancedFrame := by
  rw [isLinearlyConnected_iff_compl]; intro h
  exact h ({0, 1, 2} : Finset (Fin 6)) ⟨0, by decide⟩ (by decide) disjoint_span_twoComp.eq_bot

private lemma li_twoComp_01 :
    LinearIndependent ℝ ![twoCompBalancedFrame 0, twoCompBalancedFrame 1] := by
  rw [Fintype.linearIndependent_iff]; intro g hg k; fin_cases k
  · simpa [Fin.sum_univ_two, twoCompBalancedFrame] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) hg
  · simpa [Fin.sum_univ_two, twoCompBalancedFrame] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hg

private lemma li_twoComp_34 :
    LinearIndependent ℝ ![twoCompBalancedFrame 3, twoCompBalancedFrame 4] := by
  rw [Fintype.linearIndependent_iff]; intro g hg k
  have hc3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 3) hg
  have hg1 : g 1 = 0 := by simpa [Fin.sum_univ_two, twoCompBalancedFrame] using hc3
  have hg0 : g 0 = 0 := by
    have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) hg
    have h32 : twoCompBalancedFrame 3 2 = 1 := rfl
    have h42 : twoCompBalancedFrame 4 2 = 1 := rfl
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h32, h42] at hc2
    linarith [hg1]
  fin_cases k
  · exact hg0
  · exact hg1

private lemma twoComp_rel2 :
    twoCompBalancedFrame 2 =
      (-1 : ℝ) • twoCompBalancedFrame 0 + (-1 : ℝ) • twoCompBalancedFrame 1 := by
  ext j; fin_cases j <;> simp [twoCompBalancedFrame]

private lemma twoComp_rel5 :
    twoCompBalancedFrame 5 =
      (-1 : ℝ) • twoCompBalancedFrame 3 + (-1 : ℝ) • twoCompBalancedFrame 4 := by
  ext j; fin_cases j <;> · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    twoCompBalancedFrame]; norm_num

private lemma isLinearlyConnected_twoComp_part1 :
    IsLinearlyConnected ℝ (fun k : ({0, 1, 2} : Finset (Fin 6)) ↦ twoCompBalancedFrame k.1) :=
  isLinearlyConnected_three_of_witness ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
    (fun ⟨i, hi⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp)
    (fun ⟨i, hi⟩ h0 ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0 + v 1) h0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp [twoCompBalancedFrame] at hc)
    li_twoComp_01 (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num : (-1 : ℝ) ≠ 0) twoComp_rel2

private lemma isLinearlyConnected_twoComp_part2 :
    IsLinearlyConnected ℝ (fun k : ({3, 4, 5} : Finset (Fin 6)) ↦ twoCompBalancedFrame k.1) :=
  isLinearlyConnected_three_of_witness ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
    (fun ⟨i, hi⟩ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp)
    (fun ⟨i, hi⟩ h0 ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 2) h0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp [twoCompBalancedFrame] at hc)
    li_twoComp_34 (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num : (-1 : ℝ) ≠ 0) twoComp_rel5

/-- The linearly connected components of `twoCompBalancedFrame` are `{0, 1, 2}` and `{3, 4, 5}`.
-/
theorem parts_linearlyConnectedDecomp_twoCompBalancedFrame :
    (linearlyConnectedDecomp ℝ twoCompBalancedFrame).parts =
      ({{0, 1, 2}, {3, 4, 5}} : Finset (Finset (Fin 6))) := by
  let p₁ : Finset (Fin 6) := {0, 1, 2}; let p₂ : Finset (Fin 6) := {3, 4, 5}
  let Q := twoPartFinpartition p₁ p₂ ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide)
  have hdisj : Disjoint (Submodule.span ℝ (twoCompBalancedFrame '' (p₁ : Set (Fin 6))))
      (Submodule.span ℝ (twoCompBalancedFrame '' (p₂ : Set (Fin 6)))) :=
    (show p₂ = p₁ᶜ by decide) ▸ disjoint_span_twoComp
  have hQ : IsLinearlyConnectedDecomp ℝ twoCompBalancedFrame Q := by
    refine ⟨fun p hp ↦ ?_, iSupIndep_twoPartFinpartition twoCompBalancedFrame p₁ p₂
      ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) (by decide) hdisj⟩
    rcases Finset.mem_insert.mp hp with rfl | hp2
    · exact isLinearlyConnected_twoComp_part1
    · rw [Finset.mem_singleton.mp hp2]; exact isLinearlyConnected_twoComp_part2
  rw [← hQ.eq_linearlyConnectedDecomp]; rfl

private lemma finrank_span_eq_two_of {E ι : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq ι]
    (F : ι → E) (p : Finset ι) {i₀ i₁ i₂ : ι} (hp : p = {i₀, i₁, i₂}) {α β : ℝ}
    (hrel : F i₂ = α • F i₀ + β • F i₁) (hli : LinearIndependent ℝ ![F i₀, F i₁]) :
    Module.finrank ℝ (Submodule.span ℝ (F '' (p : Set ι))) = 2 := by
  have hsp_set : ({F i₀, F i₁} : Set E) = Set.range ![F i₀, F i₁] := by
    ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm),
      fun h ↦ h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ Eq.symm)⟩
  have hsp : Submodule.span ℝ (F '' (p : Set ι)) = Submodule.span ℝ (Set.range ![F i₀, F i₁]) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    · rintro z ⟨i, hi, rfl⟩; rw [← hsp_set]; subst hp
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
        · rw [Finset.mem_singleton.mp hi, hrel]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
            (Set.mem_insert _ _))) (Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ rfl)))
    · rintro z ⟨k, rfl⟩; subst hp; fin_cases k
      · exact ⟨i₀, Finset.mem_insert_self _ _, rfl⟩
      · exact ⟨i₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

/-- Both linearly connected components `{0, 1, 2}` and `{3, 4, 5}` of `twoCompBalancedFrame`
have dimension `2` and cardinality `3` (redundancy `1`). -/
theorem finrank_span_twoCompBalancedFrame_parts :
    Module.finrank ℝ (Submodule.span ℝ
        (twoCompBalancedFrame '' (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)))) = 2 ∧
      Module.finrank ℝ (Submodule.span ℝ
        (twoCompBalancedFrame '' (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)))) = 2 :=
  ⟨finrank_span_eq_two_of twoCompBalancedFrame {0, 1, 2} rfl twoComp_rel2 li_twoComp_01,
   finrank_span_eq_two_of twoCompBalancedFrame {3, 4, 5} rfl twoComp_rel5 li_twoComp_34⟩

/-- Non-spanning sequence with a zero vector in `EuclideanSpace ℝ (Fin 2)`:
`0 ↦ (1, 0)`, `1 ↦ (2, 0)`, `2 ↦ (0, 0)`. -/
def zeroVecSeqFinThree : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ match i with
  | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![2, 0] | 2 => 0

/-- Definitional equation for `FiniteFrame.zeroVecSeqFinThree`. -/
theorem zeroVecSeqFinThree_def : zeroVecSeqFinThree = fun i : Fin 3 ↦ match i with
    | 0 => WithLp.toLp 2 ![1, 0] | 1 => WithLp.toLp 2 ![2, 0] | 2 => 0 := rfl

/-- For `zeroVecSeqFinThree`, the zero vector at index `2` forms its own singleton component
while `{0, 1}` forms the other linearly connected component. -/
theorem parts_linearlyConnectedDecomp_zeroVecSeqFinThree :
    (linearlyConnectedDecomp ℝ zeroVecSeqFinThree).parts =
      ({{0, 1}, {2}} : Finset (Finset (Fin 3))) := by
  let p₁ : Finset (Fin 3) := {0, 1}; let p₂ : Finset (Fin 3) := {2}
  let Q := twoPartFinpartition p₁ p₂ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide)
  have hp1_lc : IsLinearlyConnected ℝ (fun k : p₁ ↦ zeroVecSeqFinThree k.1) := by
    intro Λ hΛ_ne hΛ_univ
    have h0 : zeroVecSeqFinThree 0 ≠ 0 := fun h ↦ by
      simpa [zeroVecSeqFinThree] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h10 : zeroVecSeqFinThree 1 = (2 : ℝ) • zeroVecSeqFinThree 0 := by
      ext j; fin_cases j <;> simp [zeroVecSeqFinThree]
    have hmem : ∀ S : Finset p₁, S.Nonempty → zeroVecSeqFinThree 0 ∈
        Submodule.span ℝ ((fun k : p₁ ↦ zeroVecSeqFinThree k.1) '' (S : Set p₁)) :=
      fun S ⟨⟨i, hi⟩, hiS⟩ ↦ by
        simp only [p₁, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Submodule.subset_span ⟨⟨0, by decide⟩, hiS, rfl⟩
        · exact (show zeroVecSeqFinThree 0 = (2⁻¹ : ℝ) • zeroVecSeqFinThree 1 by
              rw [h10, smul_smul]; norm_num) ▸
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, by decide⟩, hiS, rfl⟩)
    obtain ⟨c, _, hc⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ Λ, hΛ_univ⟩)
    have hcompl : zeroVecSeqFinThree 0 ∈
        Submodule.span ℝ ((fun k : p₁ ↦ zeroVecSeqFinThree k.1) '' (Λ : Set p₁)ᶜ) := by
      rw [← Finset.coe_compl]
      exact hmem (Λᶜ) ⟨c, Finset.mem_compl.mpr hc⟩
    exact (Submodule.ne_bot_iff _).mpr ⟨zeroVecSeqFinThree 0,
      Submodule.mem_inf.mpr ⟨hmem Λ hΛ_ne, hcompl⟩, h0⟩
  have hdisj : Disjoint (Submodule.span ℝ (zeroVecSeqFinThree '' (p₁ : Set (Fin 3))))
      (Submodule.span ℝ (zeroVecSeqFinThree '' (p₂ : Set (Fin 3)))) := by
    rw [show Submodule.span ℝ (zeroVecSeqFinThree '' (p₂ : Set (Fin 3))) = ⊥ by
      simp [p₂, zeroVecSeqFinThree]]
    exact disjoint_bot_right
  have hQ : IsLinearlyConnectedDecomp ℝ zeroVecSeqFinThree Q := by
    refine ⟨fun p hp ↦ ?_, iSupIndep_twoPartFinpartition zeroVecSeqFinThree p₁ p₂
      ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) hdisj⟩
    rcases Finset.mem_insert.mp hp with rfl | hp2; · exact hp1_lc
    · rw [Finset.mem_singleton.mp hp2]
      have : Subsingleton p₂ := ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.mp a.2).trans
        (Finset.mem_singleton.mp b.2).symm)⟩
      exact isLinearlyConnected_subsingleton (𝕜 := ℝ) _
  rw [← hQ.eq_linearlyConnectedDecomp]; rfl

/-- Sharpness witness: the singleton zero family `(fun _ : Fin 1 ↦ (0 : ℝ))` is linearly
connected by `isLinearlyConnected_subsingleton`, yet `LinearlyConnectedRel` fails on it because
its unique vector is zero. -/
theorem not_linearlyConnectedRel_zero_singleton :
    IsLinearlyConnected ℝ (fun _ : Fin 1 ↦ (0 : ℝ)) ∧
      ¬ LinearlyConnectedRel ℝ (fun _ : Fin 1 ↦ (0 : ℝ)) 0 0 :=
  ⟨isLinearlyConnected_subsingleton _, fun h ↦ h.ne_zero_left rfl⟩

end Witnesses

end Papers.arxiv_2610_11043
