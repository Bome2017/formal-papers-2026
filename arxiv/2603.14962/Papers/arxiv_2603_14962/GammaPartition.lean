module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Aditya Purwa
   Santika, "Further Results on the Quadratic Embedding Constants of Corona Graphs",
   arXiv:2603.14962, https://arxiv.org/abs/2603.14962. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2603_14962.CoronaAnalytic
public import Papers.arxiv_2603_14962.CoronaDistance

/-!
# Three-Region Spectral Partition and Zero-Multiplier Characterization

This module defines the three-region spectral partition `Γ₁ ∪ Γ₂ ∪ Γ₃ = ℝ` of the QEC Lagrange
multiplier spectrum `(G.corona H).qecLagrangeSpectrum`, defines the extended-real spectral
contributions `coronaGamma` (`γ`), `coronaGamma2` (`γ₂`), and `coronaGamma3` (`γ₃`), and proves
the sharp `Γ₂` (`λ = 0`) multiplier characterization under standard Lean axioms.

## Main declarations

- **Spectral partition sets & extended-real maxima**:
  `coronaGamma1Set`, `coronaGamma1Set_def`, `mem_coronaGamma1Set_iff`,
  `coronaGamma2Set`, `coronaGamma2Set_def`, `mem_coronaGamma2Set_iff`,
  `mem_coronaGamma2Set_iff_neg_two_sub`,
  `coronaGamma3Set`, `coronaGamma3Set_def`, `mem_coronaGamma3Set_iff`,
  `coronaGamma1Set_union_gamma2_union_gamma3`,
  `disjoint_coronaGamma1Set_coronaGamma2Set`, `disjoint_coronaGamma1Set_coronaGamma3Set`,
  `disjoint_coronaGamma2Set_coronaGamma3Set`, `qecLagrangeSpectrum_corona_eq_union`,
  `coronaGammaDetSet`, `coronaGammaDetSet_def`, `setOf_det_shiftedAdj_eq_zero`,
  `coronaGammaDetSet_eq_inter_adjSpectrum`, `mem_coronaGammaDetSet_iff`,
  `finite_coronaGammaDetSet`,
  `coronaGamma`, `coronaGamma_def`, `coronaGamma_eq_bot_of_empty`, `coronaGamma_eq_bot_iff`,
  `isGreatest_image_coronaGammaDetSet`, `isGreatest_coronaGammaDetSet_toReal`,
  `coronaGamma2`, `coronaGamma2_def`, `coronaGamma2_eq_zero_iff`, `coronaGamma2_eq_bot_iff`,
  `coronaGamma3`, `coronaGamma3_def`, `coronaGamma3_eq_bot_of_empty`,
  `max_coronaGamma2_coronaGamma3_eq_sSup_unrestricted`.
- **Zero-multiplier (`Γ₂`) characterization**:
  `mem_qecLagrangeSpectrum_corona_of_mem_gamma2_iff`,
  `zero_mem_qecLagrangeSpectrum_corona_of_qec_eq_zero_or_neg_two_mem`,
  `mem_qecLagrangeSpectrum_corona_gamma2_iff_of_qec_nonpos`.

## Source correspondence

Corresponds to `FBS-Mathematical_Sciences.tex`:
- Section 2 (`\label{eq:gamma3}`): `coronaGammaDetSet`, `coronaGamma`.
- Section 3 (lines 403--417): `coronaGamma1Set`, `coronaGamma2Set`, `coronaGamma3Set`,
  `coronaGamma1Set_union_gamma2_union_gamma3`, `qecLagrangeSpectrum_corona_eq_union`.
- Section 3 (`\label{lemma 2: Gamma_2}`, lines 440--512): `coronaGamma2`,
  `mem_qecLagrangeSpectrum_corona_of_mem_gamma2_iff`,
  `zero_mem_qecLagrangeSpectrum_corona_of_qec_eq_zero_or_neg_two_mem`,
  `mem_qecLagrangeSpectrum_corona_gamma2_iff_of_qec_nonpos`.
- Section 3 (lines 658--673): `coronaGamma3`, `max_coronaGamma2_coronaGamma3_eq_sSup_unrestricted`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_14962

/-! ### 1. Spectral Partition Sets and Extended-Real Maxima -/

section PartitionSets

/-- First spectral partition region `Γ₁ = {λ ∈ ℝ | λ ≠ 0 ∧ -2 - λ ∉ ev(A_H)}` where `λ ≠ 0` and
`A_H + (2 + λ) I` is nonsingular. -/
def coronaGamma1Set {V₂ : Type*} (H : SimpleGraph V₂) [Fintype V₂] : Set ℝ :=
  {lam : ℝ | lam ≠ 0 ∧ -2 - lam ∉ adjSpectrum H}

/-- Definitional unfolding of `coronaGamma1Set`. -/
theorem coronaGamma1Set_def {V₂ : Type*} (H : SimpleGraph V₂) [Fintype V₂] :
    coronaGamma1Set H = {lam : ℝ | lam ≠ 0 ∧ -2 - lam ∉ adjSpectrum H} :=
  rfl

/-- Membership characterization for `coronaGamma1Set`. -/
@[simp, grind =]
theorem mem_coronaGamma1Set_iff {V₂ : Type*} {H : SimpleGraph V₂} [Fintype V₂] {lam : ℝ} :
    lam ∈ coronaGamma1Set H ↔ lam ≠ 0 ∧ -2 - lam ∉ adjSpectrum H :=
  Iff.rfl

/-- Second spectral partition region `Γ₂ = {0}`, corresponding to `-2 - λ ∈ {-2}`. -/
def coronaGamma2Set : Set ℝ :=
  {0}

/-- Definitional unfolding of `coronaGamma2Set`. -/
theorem coronaGamma2Set_def : coronaGamma2Set = ({0} : Set ℝ) :=
  rfl

/-- Membership characterization for `coronaGamma2Set`. -/
@[simp, grind =]
theorem mem_coronaGamma2Set_iff {lam : ℝ} :
    lam ∈ coronaGamma2Set ↔ lam = 0 :=
  Set.mem_singleton_iff

/-- Shifted-eigenvalue reformulation `-2 - λ ∈ {-2}` of membership in `coronaGamma2Set`. -/
theorem mem_coronaGamma2Set_iff_neg_two_sub {lam : ℝ} :
    lam ∈ coronaGamma2Set ↔ -2 - lam ∈ ({-2} : Set ℝ) := by
  simp only [mem_coronaGamma2Set_iff, Set.mem_singleton_iff]
  constructor <;> intro h <;> linarith

/-- Third spectral partition region `Γ₃ = {λ ∈ ℝ | -2 - λ ∈ ev(A_H) \ {-2}}` consisting of nonzero
shifts of adjacency eigenvalues of `H`. -/
def coronaGamma3Set {V₂ : Type*} (H : SimpleGraph V₂) [Fintype V₂] : Set ℝ :=
  {lam : ℝ | -2 - lam ∈ adjSpectrum H \ {-2}}

/-- Definitional unfolding of `coronaGamma3Set`. -/
theorem coronaGamma3Set_def {V₂ : Type*} (H : SimpleGraph V₂) [Fintype V₂] :
    coronaGamma3Set H = {lam : ℝ | -2 - lam ∈ adjSpectrum H \ {-2}} :=
  rfl

/-- Membership characterization for `coronaGamma3Set`. -/
@[simp, grind =]
theorem mem_coronaGamma3Set_iff {V₂ : Type*} {H : SimpleGraph V₂} [Fintype V₂] {lam : ℝ} :
    lam ∈ coronaGamma3Set H ↔ -2 - lam ∈ adjSpectrum H ∧ lam ≠ 0 := by
  simp only [coronaGamma3Set, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h h' <;> apply h <;> linarith

/-- The sets `coronaGamma1Set H`, `coronaGamma2Set`, and `coronaGamma3Set H` cover `ℝ`. -/
theorem coronaGamma1Set_union_gamma2_union_gamma3 {V₂ : Type*} (H : SimpleGraph V₂) [Fintype V₂] :
    coronaGamma1Set H ∪ coronaGamma2Set ∪ coronaGamma3Set H = Set.univ := by
  ext lam
  simp only [Set.mem_union, mem_coronaGamma1Set_iff, mem_coronaGamma2Set_iff,
    mem_coronaGamma3Set_iff, Set.mem_univ, iff_true]
  by_cases h0 : lam = 0 <;> by_cases hs : -2 - lam ∈ adjSpectrum H <;> tauto

/-- `coronaGamma1Set H` and `coronaGamma2Set` are disjoint. -/
theorem disjoint_coronaGamma1Set_coronaGamma2Set {V₂ : Type*} (H : SimpleGraph V₂) [Fintype V₂] :
    Disjoint (coronaGamma1Set H) coronaGamma2Set :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.1 (mem_coronaGamma2Set_iff.mp h2)

/-- `coronaGamma1Set H` and `coronaGamma3Set H` are disjoint. -/
theorem disjoint_coronaGamma1Set_coronaGamma3Set {V₂ : Type*} (H : SimpleGraph V₂) [Fintype V₂] :
    Disjoint (coronaGamma1Set H) (coronaGamma3Set H) :=
  Set.disjoint_left.mpr fun _ h1 h3 ↦ h1.2 (mem_coronaGamma3Set_iff.mp h3).1

/-- `coronaGamma2Set` and `coronaGamma3Set H` are disjoint. -/
theorem disjoint_coronaGamma2Set_coronaGamma3Set {V₂ : Type*} (H : SimpleGraph V₂) [Fintype V₂] :
    Disjoint coronaGamma2Set (coronaGamma3Set H) :=
  Set.disjoint_left.mpr fun _ h2 h3 ↦
    (mem_coronaGamma3Set_iff.mp h3).2 (mem_coronaGamma2Set_iff.mp h2)

/-- Three-way partition of `(G.corona H).qecLagrangeSpectrum` along `coronaGamma1Set H`,
`coronaGamma2Set`, and `coronaGamma3Set H`. -/
theorem qecLagrangeSpectrum_corona_eq_union {V₁ V₂ : Type*} (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) [Fintype V₁] [Fintype V₂] :
    (G.corona H).qecLagrangeSpectrum =
      ((G.corona H).qecLagrangeSpectrum ∩ coronaGamma1Set H) ∪
        ((G.corona H).qecLagrangeSpectrum ∩ coronaGamma2Set) ∪
        ((G.corona H).qecLagrangeSpectrum ∩ coronaGamma3Set H) := by
  rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
    coronaGamma1Set_union_gamma2_union_gamma3, Set.inter_univ]

/-- Singular-fiber QEC Lagrange subset
`Γ = λ(S) ∩ {λ ∈ ℝ | det(A_H + (λ + 2) I) = 0}` of `G.corona H`. -/
def coronaGammaDetSet {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] : Set ℝ := by
  classical
  exact (G.corona H).qecLagrangeSpectrum ∩ {lam : ℝ | (shiftedAdj H (lam + 2)).det = 0}

/-- Definitional unfolding of `coronaGammaDetSet` when `[DecidableEq V₂]` is in scope. -/
theorem coronaGammaDetSet_def {V₁ V₂ : Type*} [DecidableEq V₂] (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) [Fintype V₁] [Fintype V₂] :
    coronaGammaDetSet G H =
      (G.corona H).qecLagrangeSpectrum ∩ {lam : ℝ | (shiftedAdj H (lam + 2)).det = 0} := by
  unfold coronaGammaDetSet
  have hd : Classical.decEq V₂ = ‹DecidableEq V₂› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  congr!

/-- The zero locus `{λ ∈ ℝ | det(A_H + (λ + 2) I) = 0}` coincides with
`{λ ∈ ℝ | -2 - λ ∈ adjSpectrum H}`. -/
theorem setOf_det_shiftedAdj_eq_zero {V₂ : Type*} [DecidableEq V₂] (H : SimpleGraph V₂)
    [Fintype V₂] :
    {lam : ℝ | (shiftedAdj H (lam + 2)).det = 0} = {lam : ℝ | -2 - lam ∈ adjSpectrum H} := by
  classical
  ext lam
  simp only [Set.mem_ofPred_eq, shiftedAdj_def, mem_adjSpectrum_iff_det_eq_zero]

/-- Spectral description of `coronaGammaDetSet G H` without decidability typeclasses. -/
theorem coronaGammaDetSet_eq_inter_adjSpectrum {V₁ V₂ : Type*} (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) [Fintype V₁] [Fintype V₂] :
    coronaGammaDetSet G H =
      (G.corona H).qecLagrangeSpectrum ∩ {lam : ℝ | -2 - lam ∈ adjSpectrum H} := by
  classical
  rw [coronaGammaDetSet_def, setOf_det_shiftedAdj_eq_zero]

/-- Membership characterization for `coronaGammaDetSet G H`. -/
@[simp, grind =]
theorem mem_coronaGammaDetSet_iff {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] {lam : ℝ} :
    lam ∈ coronaGammaDetSet G H ↔
      lam ∈ (G.corona H).qecLagrangeSpectrum ∧ -2 - lam ∈ adjSpectrum H := by
  rw [coronaGammaDetSet_eq_inter_adjSpectrum]
  rfl

/-- `coronaGammaDetSet G H` is always finite because `adjSpectrum H` is finite. -/
theorem finite_coronaGammaDetSet {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] :
    (coronaGammaDetSet G H).Finite := by
  refine ((finite_adjSpectrum H).image fun θ : ℝ ↦ -2 - θ).subset fun lam hlam ↦ ?_
  exact ⟨-2 - lam, (mem_coronaGammaDetSet_iff.mp hlam).2, by ring⟩

/-- Extended-real maximum `γ = max Γ` of `coronaGammaDetSet G H`, taking the value `⊥` (`-∞`) when
`coronaGammaDetSet G H` is empty. -/
noncomputable def coronaGamma {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) '' coronaGammaDetSet G H)

/-- Definitional unfolding of `coronaGamma`. -/
theorem coronaGamma_def {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] :
    coronaGamma G H = sSup ((fun r : ℝ ↦ (r : EReal)) '' coronaGammaDetSet G H) :=
  rfl

/-- When `coronaGammaDetSet G H` is empty, `coronaGamma G H = ⊥` (`-∞`). -/
theorem coronaGamma_eq_bot_of_empty {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] (h : coronaGammaDetSet G H = ∅) :
    coronaGamma G H = ⊥ := by
  rw [coronaGamma_def, h, Set.image_empty, sSup_empty]

/-- `coronaGamma G H = ⊥` if and only if `coronaGammaDetSet G H = ∅`. -/
theorem coronaGamma_eq_bot_iff {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] :
    coronaGamma G H = ⊥ ↔ coronaGammaDetSet G H = ∅ := by
  refine ⟨fun hbot ↦ Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ ?_, coronaGamma_eq_bot_of_empty⟩
  have hle : (r : EReal) ≤ coronaGamma G H := le_sSup (Set.mem_image_of_mem _ hr)
  rw [hbot] at hle
  exact EReal.coe_ne_bot r (le_bot_iff.mp hle)

/-- When `coronaGammaDetSet G H` is nonempty, `coronaGamma G H` is the greatest element of its
image in `EReal`. -/
theorem isGreatest_image_coronaGammaDetSet {V₁ V₂ : Type*} {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} [Fintype V₁] [Fintype V₂] (hne : (coronaGammaDetSet G H).Nonempty) :
    IsGreatest ((fun r : ℝ ↦ (r : EReal)) '' coronaGammaDetSet G H) (coronaGamma G H) := by
  have hfin := finite_coronaGammaDetSet G H
  have hmem : sSup (coronaGammaDetSet G H) ∈ coronaGammaDetSet G H :=
    hfin.isCompact.sSup_mem hne
  have heq : coronaGamma G H = ((sSup (coronaGammaDetSet G H) : ℝ) : EReal) := by
    refine le_antisymm (sSup_le ?_) (le_sSup (Set.mem_image_of_mem _ hmem))
    rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe (le_csSup hfin.bddAbove hr)
  rw [heq]
  refine ⟨Set.mem_image_of_mem _ hmem, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact EReal.coe_le_coe (le_csSup hfin.bddAbove hr)

/-- When `coronaGammaDetSet G H` is nonempty, `(coronaGamma G H).toReal` is the greatest real
element of `coronaGammaDetSet G H`. -/
theorem isGreatest_coronaGammaDetSet_toReal {V₁ V₂ : Type*} {G : SimpleGraph V₁}
    {H : SimpleGraph V₂} [Fintype V₁] [Fintype V₂] (hne : (coronaGammaDetSet G H).Nonempty) :
    IsGreatest (coronaGammaDetSet G H) (coronaGamma G H).toReal := by
  obtain ⟨⟨m, hm, hm_eq⟩, hmax⟩ := isGreatest_image_coronaGammaDetSet hne
  have hcoe : (m : EReal) = coronaGamma G H := hm_eq
  have htr : (coronaGamma G H).toReal = m := by rw [← hcoe, EReal.toReal_coe]
  rw [htr]
  refine ⟨hm, fun r hr ↦ ?_⟩
  have hle : (r : EReal) ≤ coronaGamma G H := hmax (Set.mem_image_of_mem _ hr)
  rw [← hcoe, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Extended-real contribution `γ₂` equal to `0` if `G.qec = 0` or `-2 ∈ adjSpectrum H`, and `⊥`
(`-∞`) otherwise. -/
noncomputable def coronaGamma2 {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] : EReal := by
  classical
  exact if G.qec = 0 ∨ (-2 : ℝ) ∈ adjSpectrum H then (0 : EReal) else ⊥

/-- Characterization of `coronaGamma2` via `ite` under classical decidability. -/
theorem coronaGamma2_def {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] :
    (coronaGamma2 G H = 0 ∧ (G.qec = 0 ∨ (-2 : ℝ) ∈ adjSpectrum H)) ∨
      (coronaGamma2 G H = ⊥ ∧ ¬ (G.qec = 0 ∨ (-2 : ℝ) ∈ adjSpectrum H)) := by
  unfold coronaGamma2
  split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, h⟩

/-- `coronaGamma2 G H = 0` if and only if `G.qec = 0` or `-2 ∈ adjSpectrum H`. -/
theorem coronaGamma2_eq_zero_iff {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] :
    coronaGamma2 G H = 0 ↔ G.qec = 0 ∨ (-2 : ℝ) ∈ adjSpectrum H := by
  rcases coronaGamma2_def G H with ⟨h0, hp⟩ | ⟨hb, hnp⟩
  · simp [h0, hp]
  · simp [hb, hnp]

/-- `coronaGamma2 G H = ⊥` if and only if `G.qec ≠ 0` and `-2 ∉ adjSpectrum H`. -/
theorem coronaGamma2_eq_bot_iff {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [Fintype V₁] [Fintype V₂] :
    coronaGamma2 G H = ⊥ ↔ G.qec ≠ 0 ∧ (-2 : ℝ) ∉ adjSpectrum H := by
  rcases coronaGamma2_def G H with ⟨h0, hp⟩ | ⟨hb, hnp⟩
  · rw [h0]
    exact ⟨fun h ↦ False.elim (EReal.zero_ne_bot h), fun ⟨h1, h2⟩ ↦ False.elim (hp.elim h1 h2)⟩
  · rw [hb]
    push Not at hnp
    simp [hnp]

/-- Extended-real contribution `γ₃` defined as the supremum in `EReal` of all `λ ∈ coronaGamma3Set
H` admitting a nonzero zero-sum vector in `ker(A_H + (2 + λ) I)` (taking the value `⊥` when no such
`λ` exists). -/
noncomputable def coronaGamma3 {V₂ : Type*} (H : SimpleGraph V₂) [Fintype V₂] : EReal :=
  sSup ((fun r : ℝ ↦ (r : EReal)) ''
    {lam : ℝ | lam ∈ coronaGamma3Set H ∧
      ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0})

/-- Definitional unfolding of `coronaGamma3`. -/
theorem coronaGamma3_def {V₂ : Type*} (H : SimpleGraph V₂) [Fintype V₂] :
    coronaGamma3 H = sSup ((fun r : ℝ ↦ (r : EReal)) ''
      {lam : ℝ | lam ∈ coronaGamma3Set H ∧
        ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0}) :=
  rfl

/-- When no `λ ∈ coronaGamma3Set H` admits a nonzero zero-sum kernel vector,
`coronaGamma3 H = ⊥`. -/
theorem coronaGamma3_eq_bot_of_empty {V₂ : Type*} {H : SimpleGraph V₂} [Fintype V₂]
    (h : {lam : ℝ | lam ∈ coronaGamma3Set H ∧
      ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0} = ∅) :
    coronaGamma3 H = ⊥ := by
  rw [coronaGamma3_def, h, Set.image_empty, sSup_empty]

/-- Dropping the restriction `λ ∈ coronaGamma3Set H` from the zero-sum kernel supremum leaves
`max (coronaGamma2 G H) (coronaGamma3 H)` unchanged because `λ = 0` having a nonzero kernel vector
forces `-2 ∈ adjSpectrum H` and hence `coronaGamma2 G H = 0`. -/
theorem max_coronaGamma2_coronaGamma3_eq_sSup_unrestricted {V₁ V₂ : Type*} (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) [Fintype V₁] [Fintype V₂] :
    max (coronaGamma2 G H) (coronaGamma3 H) =
      max (coronaGamma2 G H)
        (sSup ((fun r : ℝ ↦ (r : EReal)) ''
          {lam : ℝ | ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧
            ∑ i : V₂, x i = 0})) := by
  let S := {lam : ℝ | lam ∈ coronaGamma3Set H ∧
    ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧ ∑ i : V₂, x i = 0}
  let S' := {lam : ℝ | ∃ x : V₂ → ℝ, x ≠ 0 ∧ shiftedAdj H (2 + lam) *ᵥ x = 0 ∧
    ∑ i : V₂, x i = 0}
  have hsub : S ⊆ S' := fun _ h ↦ h.2
  refine le_antisymm (max_le_max_left _ (sSup_le_sSup (Set.image_mono hsub))) ?_
  refine max_le (le_max_left _ _) (sSup_le ?_)
  rintro _ ⟨lam, ⟨x, hx0, hker, hsum⟩, rfl⟩
  have hspec : -2 - lam ∈ adjSpectrum H :=
    ⟨x, hx0, shiftedAdj_mulVec_eq_zero_iff_clAdj.mp hker⟩
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hm2 : (-2 : ℝ) ∈ adjSpectrum H := by simpa using hspec
    have hg2 : coronaGamma2 G H = 0 := coronaGamma2_eq_zero_iff.mpr (Or.inr hm2)
    change ((0 : ℝ) : EReal) ≤ max (coronaGamma2 G H) (coronaGamma3 H)
    rw [EReal.coe_zero, ← hg2]
    exact le_max_left _ _
  · have hmem : lam ∈ S := ⟨mem_coronaGamma3Set_iff.mpr ⟨hspec, hlam0⟩, x, hx0, hker, hsum⟩
    exact (le_sSup (Set.mem_image_of_mem _ hmem)).trans (le_max_right _ _)

end PartitionSets

/-! ### 2. Zero-Multiplier (`Γ₂`) Characterization -/

section Gamma2Characterization

private lemma mulVec_eq_zero_of_not_mem_adjSpectrum {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (H : SimpleGraph V₂) [DecidableRel H.Adj] {lam : ℝ} (h : -2 - lam ∉ adjSpectrum H)
    {v : V₂ → ℝ} (heq : ((H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ v = 0) :
    v = 0 := by
  let M := (H.adjMatrix ℝ) + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
    dsimp [M]; rw [add_comm (2 : ℝ) lam]
    exact mt (mem_adjSpectrum_iff_det_eq_zero H lam).mpr h)
  calc
    v = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
    _ = 0 := by rw [heq, Matrix.mulVec_zero]

/-- **Sharp `Γ₂` QEC Lagrange characterization**: for a nontrivial finite connected graph `G`,
finite graph `H`, and `λ ∈ coronaGamma2Set` (`λ = 0`), `λ` belongs to
`(G.corona H).qecLagrangeSpectrum` if and only if `(0 : ℝ) ∈ G.qecLagrangeSpectrum` or
`(-2 : ℝ) ∈ adjSpectrum H`. -/
theorem mem_qecLagrangeSpectrum_corona_of_mem_gamma2_iff {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) {lam : ℝ} (hlam : lam ∈ coronaGamma2Set) :
    lam ∈ (G.corona H).qecLagrangeSpectrum ↔
      (0 : ℝ) ∈ G.qecLagrangeSpectrum ∨ (-2 : ℝ) ∈ adjSpectrum H := by
  classical
  rw [mem_coronaGamma2Set_iff.mp hlam, mem_qecLagrangeSpectrum_corona_iff H hG]
  constructor
  · rintro ⟨ξ₀, ξ, mu, hred⟩
    by_cases hm2 : (-2 : ℝ) ∈ adjSpectrum H
    · exact Or.inr hm2
    · left
      have hnot : -2 - (0 : ℝ) ∉ adjSpectrum H := by simpa using hm2
      rw [isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix] at hred
      obtain ⟨h11, h12, h13, h14⟩ := hred
      have hξ0 : ξ = 0 := by
        have hv0 : ∀ x : V₁, (fun j ↦ ξ j x) = 0 := fun x ↦
          mulVec_eq_zero_of_not_mem_adjSpectrum H hnot (by simpa using h12 x)
        ext i x
        exact congrFun (hv0 x) i
      subst hξ0
      simp only [Pi.zero_apply, Matrix.mulVec_zero, Finset.sum_const_zero, add_zero, zero_smul,
        sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h11 h13 h14
      rw [h13, zero_smul, sub_zero] at h11
      exact ⟨ξ₀, mu, SimpleGraph.isQECLagrangeSolution_iff_mulVec.mpr
        ⟨by simpa using h11, h13, h14⟩⟩
  · rintro (⟨f, eta, hsol⟩ | hm2)
    · obtain ⟨hf_eq, hf_sum, hf_sq⟩ := SimpleGraph.isQECLagrangeSolution_iff_mulVec.mp hsol
      simp only [zero_smul, sub_zero] at hf_eq
      refine ⟨f, 0, eta, ?_⟩
      rw [isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix]
      refine ⟨?_, fun _ ↦ ?_, by simp [hf_sum], by simp [hf_sq]⟩
      · have hsum_D : ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ ((0 : V₂ → V₁ → ℝ) i) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by
            rw [show (0 : V₂ → V₁ → ℝ) _ = 0 from rfl, Matrix.mulVec_zero]
        rw [hf_sum, zero_smul, sub_zero, zero_smul, sub_zero, hsum_D, add_zero, hf_eq]
      · rw [show (fun j : V₂ ↦ (0 : V₂ → V₁ → ℝ) j _) = 0 from rfl, Matrix.mulVec_zero,
          zero_mul, zero_smul]
    · rw [adjSpectrum_def] at hm2
      obtain ⟨w, hw0, hw⟩ := hm2
      have hw_sq_pos : 0 < ∑ i : V₂, (w i) ^ 2 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
          (Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ i₀))
      let r_w : ℝ := (Real.sqrt (∑ i : V₂, (w i) ^ 2))⁻¹
      let x' : V₂ → ℝ := r_w • w
      have hx'_sq : ∑ i : V₂, (x' i) ^ 2 = 1 := by
        have h1 : ∑ i : V₂, (x' i) ^ 2 = r_w ^ 2 * ∑ i : V₂, (w i) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [x']; ring
        rw [h1, inv_pow, Real.sq_sqrt hw_sq_pos.le, inv_mul_cancel₀ hw_sq_pos.ne']
      have hx'_ker : ((H.adjMatrix ℝ) + (2 + (0 : ℝ)) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ x' = 0 := by
        dsimp [x']
        rw [Matrix.mulVec_smul, Matrix.add_mulVec, hw, Matrix.smul_mulVec, Matrix.one_mulVec]
        ext i; simp
      obtain ⟨u, hu_mem⟩ := SimpleGraph.nonempty_qecSphere (V := V₁)
      obtain ⟨hu_sq, hu_sum⟩ := SimpleGraph.mem_qecSphere_iff.mp hu_mem
      let s : ℝ := ∑ i : V₂, x' i
      have hs1_pos : 0 < s ^ 2 + 1 := by positivity
      let c : ℝ := (Real.sqrt (s ^ 2 + 1))⁻¹
      let ξ₀ : V₁ → ℝ := (-s * c) • u
      let ξ : V₂ → V₁ → ℝ := fun i ↦ (x' i * c) • u
      have hsum_ξ₀ : ∑ x : V₁, ξ₀ x = 0 := by
        simp [ξ₀, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu_sum]
      refine ⟨ξ₀, ξ, 0, ?_⟩
      rw [isCoronaReducedLagrange_iff, isCoronaReducedLagrange_eq12_iff_adjMatrix]
      refine ⟨?_, fun x ↦ ?_, ?_, ?_⟩
      · have hD_ξ₀ : (G.distanceMatrix ℝ) *ᵥ ξ₀ = (-s * c) • ((G.distanceMatrix ℝ) *ᵥ u) :=
          Matrix.mulVec_smul _ _ _
        have hD_ξ : ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
            (s * c) • ((G.distanceMatrix ℝ) *ᵥ u) := by
          have hterm : ∀ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) =
              (x' i * c) • ((G.distanceMatrix ℝ) *ᵥ u) := fun i ↦ Matrix.mulVec_smul _ _ _
          have hs_eq : ∑ i : V₂, x' i = s := rfl
          simp_rw [hterm, ← Finset.sum_smul, ← Finset.sum_mul, hs_eq]
        rw [hD_ξ₀, hsum_ξ₀, zero_smul, sub_zero, zero_smul, sub_zero, hD_ξ]
        ext x; simp
      · have hvec : (fun j : V₂ ↦ ξ j x) = (c * u x) • x' := by
          ext j; simp [ξ]; ring
        rw [hvec, Matrix.mulVec_smul, hx'_ker, smul_zero, zero_mul, zero_smul]
      · rw [hsum_ξ₀, zero_add]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [ξ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu_sum]
      · have hsq0 : ∑ x : V₁, ξ₀ x ^ 2 = s ^ 2 * c ^ 2 := by
          have h1 : ∑ x : V₁, ξ₀ x ^ 2 = (-s * c) ^ 2 * ∑ x : V₁, u x ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by simp [ξ₀]; ring
          rw [h1, hu_sq, mul_one]; ring
        have hsqi : ∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2 = c ^ 2 := by
          have hterm : ∀ i : V₂, ∑ x : V₁, (ξ i x) ^ 2 = (x' i) ^ 2 * c ^ 2 := fun i ↦ by
            have h1 : ∑ x : V₁, (ξ i x) ^ 2 = (x' i * c) ^ 2 * ∑ x : V₁, u x ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ ↦ by simp [ξ]; ring
            rw [h1, hu_sq, mul_one]; ring
          simp_rw [hterm, ← Finset.sum_mul, hx'_sq, one_mul]
        rw [hsq0, hsqi]
        have htot : s ^ 2 * c ^ 2 + c ^ 2 = (s ^ 2 + 1) * c ^ 2 := by ring
        rw [htot]
        dsimp [c]
        rw [inv_pow, Real.sq_sqrt hs1_pos.le, mul_inv_cancel₀ hs1_pos.ne']

/-- Sufficiency of `G.qec = 0 ∨ -2 ∈ adjSpectrum H` for `0 ∈ (G.corona H).qecLagrangeSpectrum`. -/
theorem zero_mem_qecLagrangeSpectrum_corona_of_qec_eq_zero_or_neg_two_mem {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (h : G.qec = 0 ∨ (-2 : ℝ) ∈ adjSpectrum H) :
    (0 : ℝ) ∈ (G.corona H).qecLagrangeSpectrum := by
  rw [mem_qecLagrangeSpectrum_corona_of_mem_gamma2_iff H hG (mem_coronaGamma2Set_iff.mpr rfl)]
  exact h.imp (fun hqec ↦ by rw [← hqec]; exact G.isGreatest_qecLagrangeSpectrum.1) id

/-- When `G` belongs to the QE class (`G.qec ≤ 0`), for `λ ∈ coronaGamma2Set`,
`λ ∈ (G.corona H).qecLagrangeSpectrum ↔ G.qec = 0 ∨ -2 ∈ adjSpectrum H`. -/
theorem mem_qecLagrangeSpectrum_corona_gamma2_iff_of_qec_nonpos {V₁ V₂ : Type*}
    [Fintype V₁] [Nontrivial V₁] [Fintype V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hqec : G.qec ≤ 0) {lam : ℝ} (hlam : lam ∈ coronaGamma2Set) :
    lam ∈ (G.corona H).qecLagrangeSpectrum ↔ G.qec = 0 ∨ (-2 : ℝ) ∈ adjSpectrum H := by
  rw [mem_qecLagrangeSpectrum_corona_of_mem_gamma2_iff H hG hlam]
  refine or_congr_left ⟨fun h0 ↦ le_antisymm hqec (G.isGreatest_qecLagrangeSpectrum.2 h0),
    fun h0 ↦ by rw [← h0]; exact G.isGreatest_qecLagrangeSpectrum.1⟩

end Gamma2Characterization

end Papers.arxiv_2603_14962
