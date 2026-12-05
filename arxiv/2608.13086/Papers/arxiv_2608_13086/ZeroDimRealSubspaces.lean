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
public import Papers.arxiv_2608_13086.RealSubspaces
public import Papers.arxiv_2608_13086.ZeroDimGapMap
public import Mathlib.Topology.InductiveDimension.Classes

import Papers.arxiv_2608_13086.CT3NotCT4
import Papers.arxiv_2608_13086.CT4Spaces
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# $CT_3$ and $CT_4$ Properties of $0$-Dimensional Closed Subspaces of $(-1, 1)$

This module completes the formalization of Section 8 of Yang and Wu ("Axioms of Continuous
Separation", §8, L1547–1576), building on `ZeroDimGapMap.lean` (re-exported via `public import`):

- Order-interval continuity `realIcc` on `RealUpperDom X` (`{(x, y) ∈ X² | x ≤ y}`).
- Continuous minimum/maximum selectors on closed subsets bounded below/above in `X ⊆ (-1, 1)`.
- Clopen-open tripartition `realLeft`, `realRight`, `realMid` of `pointClosed X` and continuous
  midpoint cuts `realMidCutL`, `realMidCutR`.
- Final Example: every $0$-dimensional closed subspace $X$ of $(-1, 1)$ is $CT_3$
  (`ct3Space_of_zeroDim_closed_Ioo`), and is $CT_4$ if and only if it is compact
  (`ct4Space_iff_compactSpace_of_zeroDim_real`,
  `ct3Space_and_ct4Space_iff_of_zeroDim_closed_Ioo`).

## Main declarations

- `Papers.arxiv_2608_13086.RealUpperDom`, `Papers.arxiv_2608_13086.realIcc`:
  upper-triangular order domain and continuous closed-interval map into $\mathrm{Cld}(X)$.
- `Papers.arxiv_2608_13086.realLeft`, `Papers.arxiv_2608_13086.realRight`,
  `Papers.arxiv_2608_13086.realMid`: open tripartition of $\mathcal{T}_3(X)$.
- `Papers.arxiv_2608_13086.ct3Space_of_zeroDim_closed_Ioo`,
  `Papers.arxiv_2608_13086.ct4Space_iff_compactSpace_of_zeroDim_real`,
  `Papers.arxiv_2608_13086.ct3Space_and_ct4Space_iff_of_zeroDim_closed_Ioo`:
  $CT_3$ property and $CT_4 \iff \text{compact}$ characterization.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - §8 (L1547–1569): re-exported from `ZeroDimGapMap.lean`.
  - Example (L1571–1576): `ct3Space_of_zeroDim_closed_Ioo`,
    `ct4Space_iff_compactSpace_of_zeroDim_real`,
    `ct3Space_and_ct4Space_iff_of_zeroDim_closed_Ioo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology
open TopologicalSpace.NonemptyCloseds.VietorisSubspace
  (upperOpen lowerOpen isOpen_upperOpen isOpen_lowerOpen mem_upperOpen_iff mem_lowerOpen_iff
    isTopologicalBasis_splitOpen splitOpen_def)

/-! ### Shared Continuity and Closed-in-$(-1, 1)$ Helpers -/

section Helpers

private lemma continuous_vietoris_of_hit_miss_z {Z X : Type*} [TopologicalSpace Z]
    [TopologicalSpace X] {g : Z → VietorisCloseds X}
    (hu : ∀ U, IsOpen U → ∀ z₀, (g z₀ : Set X) ⊆ U →
      ∃ W, W ⊆ {z | (g z : Set X) ⊆ U} ∧ IsOpen W ∧ z₀ ∈ W)
    (hl : ∀ V, IsOpen V → ∀ z₀, ((g z₀ : Set X) ∩ V).Nonempty →
      ∃ W, W ⊆ {z | ((g z : Set X) ∩ V).Nonempty} ∧ IsOpen W ∧ z₀ ∈ W) :
    Continuous g := by
  rw [isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  rw [splitOpen_def, preimage_inter, preimage_iInter]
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

private lemma mem_of_mem_closure_mem_Ioo {X : Set ℝ}
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X))
    {z : ℝ} (hzcl : z ∈ closure X) (hzIoo : z ∈ Set.Ioo (-1 : ℝ) 1) : z ∈ X := by
  have heq : Subtype.val '' ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X)ᶜ =
      Set.Ioo (-1 : ℝ) 1 \ X := by
    ext t
    exact ⟨by rintro ⟨⟨t, ht⟩, hnt, rfl⟩; exact ⟨ht, hnt⟩,
      by rintro ⟨ht, hnt⟩; exact ⟨⟨t, ht⟩, hnt, rfl⟩⟩
  have hUopen : IsOpen (Set.Ioo (-1 : ℝ) 1 \ X) := by
    rw [← heq]
    exact isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap _ hXclosed.isOpen_compl
  by_contra hzX
  obtain ⟨_, hwU, hwX⟩ := mem_closure_iff.mp hzcl _ hUopen ⟨hzIoo, hzX⟩
  exact hwU.2 hwX

end Helpers

/-! ### Order-Interval Continuity, Tripartition, and $CT_3$ / $CT_4$ Properties -/

section RealCT3AndCT4

/-- Upper-triangular domain $\{(x, y) \in X^2 \mid x \le y\}$ for $X \subseteq \mathbb{R}$. -/
def RealUpperDom (X : Set ℝ) : Set (X × X) := {p | (p.1 : ℝ) ≤ p.2}

/-- Definitional unfolding of `RealUpperDom`. -/
theorem realUpperDom_def (X : Set ℝ) :
    RealUpperDom X = {p : X × X | (p.1 : ℝ) ≤ p.2} := by rfl

@[simp]
theorem mem_realUpperDom_iff {X : Set ℝ} {p : X × X} :
    p ∈ RealUpperDom X ↔ (p.1 : ℝ) ≤ p.2 :=
  Iff.rfl

/-- Closed order interval $[x, y] \cap X$ in $\mathrm{Cld}(X)$ for $(x, y) \in
`RealUpperDom X`. -/
def realIcc (X : Set ℝ) (p : RealUpperDom X) : VietorisCloseds X :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨{z : X | (p.1.1 : ℝ) ≤ z ∧ (z : ℝ) ≤ p.1.2},
      (isClosed_Ici.preimage continuous_subtype_val).inter
        (isClosed_Iic.preimage continuous_subtype_val)⟩,
      ⟨p.1.1, le_rfl, mem_realUpperDom_iff.mp p.2⟩⟩

/-- Definitional unfolding of `realIcc`. -/
theorem realIcc_def (X : Set ℝ) (p : RealUpperDom X) :
    realIcc X p = VietorisCloseds.ofNonemptyCloseds
      ⟨⟨{z : X | (p.1.1 : ℝ) ≤ z ∧ (z : ℝ) ≤ p.1.2},
        (isClosed_Ici.preimage continuous_subtype_val).inter
          (isClosed_Iic.preimage continuous_subtype_val)⟩,
        ⟨p.1.1, le_rfl, mem_realUpperDom_iff.mp p.2⟩⟩ := by rfl

@[simp]
theorem coe_realIcc (X : Set ℝ) (p : RealUpperDom X) :
    (realIcc X p : Set X) = {z : X | (p.1.1 : ℝ) ≤ z ∧ (z : ℝ) ≤ p.1.2} :=
  VietorisCloseds.coe_ofNonemptyCloseds _

@[simp]
theorem mem_realIcc_iff {X : Set ℝ} {p : RealUpperDom X} {z : X} :
    z ∈ realIcc X p ↔ (p.1.1 : ℝ) ≤ z ∧ (z : ℝ) ≤ p.1.2 := by
  rw [← SetLike.mem_coe, coe_realIcc]; rfl

private lemma continuous_realIcc {X : Set ℝ} (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X)) :
    Continuous (realIcc X) := by
  refine continuous_vietoris_of_hit_miss_z (fun U hU ⟨⟨x₀, y₀⟩, hxy₀⟩ hmem ↦ ?_)
    fun V hV ⟨⟨x₀, y₀⟩, hxy₀⟩ hmem ↦ ?_
  · obtain ⟨U₀, hU₀open, hUeq⟩ := isOpen_induced_iff.mp hU
    subst hUeq
    let C : Set ℝ := closure X ∩ U₀ᶜ
    have hCclosed : IsClosed C := isClosed_closure.inter hU₀open.isClosed_compl
    have hsubC : Set.Icc (x₀ : ℝ) y₀ ⊆ Cᶜ := by
      intro t ⟨hxt, hty⟩ htC
      have htIoo : t ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨(hXsub x₀.2).1.trans_le hxt, hty.trans_lt (hXsub y₀.2).2⟩
      exact htC.2 (hmem (mem_realIcc_iff.mpr ⟨hxt, hty⟩) :
        (⟨t, mem_of_mem_closure_mem_Ioo hXclosed htC.1 htIoo⟩ : X) ∈ Subtype.val ⁻¹' U₀)
    obtain ⟨δ, hδ, hthick⟩ :=
      isCompact_Icc.exists_thickening_subset_open hCclosed.isOpen_compl hsubC
    have hf1 : Continuous (fun p : RealUpperDom X ↦ (p.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hf2 : Continuous (fun p : RealUpperDom X ↦ (p.1.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    let W : Set (RealUpperDom X) :=
      {p | (p.1.1 : ℝ) ∈ Set.Ioo ((x₀ : ℝ) - δ) ((x₀ : ℝ) + δ) ∧
        (p.1.2 : ℝ) ∈ Set.Ioo ((y₀ : ℝ) - δ) ((y₀ : ℝ) + δ)}
    refine ⟨W, fun p ⟨⟨hp1_lo, hp1_hi⟩, ⟨hp2_lo, hp2_hi⟩⟩ z hz ↦ ?_,
      (isOpen_Ioo.preimage hf1).inter (isOpen_Ioo.preimage hf2),
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    obtain ⟨hxz, hzy⟩ := mem_realIcc_iff.mp (SetLike.mem_coe.mp hz)
    have hthick_z : (z : ℝ) ∈ Metric.thickening δ (Set.Icc (x₀ : ℝ) y₀) := by
      rcases lt_or_ge (z : ℝ) x₀ with hzx | hxz'
      · refine Metric.ball_subset_thickening (left_mem_Icc.mpr (mem_realUpperDom_iff.mp hxy₀)) δ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hzx), neg_sub]; linarith
      rcases lt_or_ge (y₀ : ℝ) z with hyz | hzy'
      · refine Metric.ball_subset_thickening
          (right_mem_Icc.mpr (mem_realUpperDom_iff.mp hxy₀)) δ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hyz)]; linarith
      · exact Metric.self_subset_thickening hδ _ ⟨hxz', hzy'⟩
    have hz_notC : (z : ℝ) ∉ closure X ∩ U₀ᶜ := hthick hthick_z
    exact not_not.mp fun hzU₀ ↦ hz_notC ⟨subset_closure z.2, hzU₀⟩
  · obtain ⟨z, hz, hzV⟩ := hmem
    obtain ⟨hxz, hzy⟩ := mem_realIcc_iff.mp (SetLike.mem_coe.mp hz)
    rcases eq_or_lt_of_le hxz with hzx_eq | hxz_lt
    · have hzx : z = x₀ := Subtype.ext hzx_eq.symm
      refine ⟨{p | p.1.1 ∈ V}, fun p hp ↦ ⟨p.1.1, mem_realIcc_iff.mpr ⟨le_rfl,
        mem_realUpperDom_iff.mp p.2⟩, hp⟩,
        hV.preimage (continuous_fst.comp continuous_subtype_val), hzx ▸ hzV⟩
    rcases eq_or_lt_of_le hzy with hzy_eq | hzy_lt
    · have hzy' : z = y₀ := Subtype.ext hzy_eq
      refine ⟨{p | p.1.2 ∈ V}, fun p hp ↦ ⟨p.1.2, mem_realIcc_iff.mpr
        ⟨mem_realUpperDom_iff.mp p.2, le_rfl⟩, hp⟩,
        hV.preimage (continuous_snd.comp continuous_subtype_val), hzy' ▸ hzV⟩
    refine ⟨{p | (p.1.1 : ℝ) < z ∧ (z : ℝ) < p.1.2},
      fun p ⟨h1, h2⟩ ↦ ⟨z, mem_realIcc_iff.mpr ⟨h1.le, h2.le⟩, hzV⟩,
      (isOpen_Iio.preimage (continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val))).inter
        (isOpen_Ioi.preimage (continuous_subtype_val.comp (continuous_snd.comp
          continuous_subtype_val))),
      hxz_lt, hzy_lt⟩

private lemma exists_min_of_bddBelow_in_X {X : Set ℝ} (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X))
    (S : VietorisCloseds X) (a : ℝ) (ha : -1 < a) (hle : ∀ b ∈ (S : Set X), a ≤ b) :
    ∃ m : X, m ∈ (S : Set X) ∧ a ≤ (m : ℝ) ∧ ∀ b ∈ (S : Set X), (m : ℝ) ≤ b := by
  let T : Set ℝ := Subtype.val '' (S : Set X)
  have hTne : T.Nonempty := S.nonempty.image Subtype.val
  have hTbdd : BddBelow T := ⟨a, by rintro _ ⟨b, hb, rfl⟩; exact hle b hb⟩
  let m : ℝ := sInf T
  obtain ⟨b₀, hb₀⟩ := S.nonempty
  have hm_ge : a ≤ m := le_csInf hTne (by rintro _ ⟨b, hb, rfl⟩; exact hle b hb)
  have hm_le : ∀ b ∈ (S : Set X), m ≤ b := fun b hb ↦ csInf_le hTbdd ⟨b, hb, rfl⟩
  have hm_Ioo : m ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨ha.trans_le hm_ge, lt_of_le_of_lt (hm_le b₀ hb₀) (hXsub b₀.2).2⟩
  have hm_clT : m ∈ closure T := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, htT, htm⟩ := (csInf_lt_iff hTbdd hTne).mp (lt_add_of_pos_right m hε)
    have hmt : m ≤ t := csInf_le hTbdd htT
    exact ⟨t, htT, by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmt), sub_lt_iff_lt_add']
      exact htm⟩
  have hmX : m ∈ X := mem_of_mem_closure_mem_Ioo hXclosed
    (closure_mono (by rintro _ ⟨b, _, rfl⟩; exact b.2) hm_clT) hm_Ioo
  refine ⟨⟨m, hmX⟩, ?_, hm_ge, hm_le⟩
  rw [← S.isClosed.closure_eq, mem_closure_iff]
  intro U hU hmU
  obtain ⟨U₀, hU₀open, hUeq⟩ := isOpen_induced_iff.mp hU
  subst hUeq
  obtain ⟨_, htU₀, b, hbS, rfl⟩ := mem_closure_iff.mp hm_clT U₀ hU₀open hmU
  exact ⟨b, htU₀, hbS⟩

private lemma exists_max_of_bddAbove_in_X {X : Set ℝ} (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X))
    (S : VietorisCloseds X) (b : ℝ) (hb : b < 1) (hge : ∀ a ∈ (S : Set X), (a : ℝ) ≤ b) :
    ∃ m : X, m ∈ (S : Set X) ∧ (m : ℝ) ≤ b ∧ ∀ a ∈ (S : Set X), (a : ℝ) ≤ m := by
  let T : Set ℝ := Subtype.val '' (S : Set X)
  have hTne : T.Nonempty := S.nonempty.image Subtype.val
  have hTbdd : BddAbove T := ⟨b, by rintro _ ⟨a, ha, rfl⟩; exact hge a ha⟩
  let m : ℝ := sSup T
  obtain ⟨a₀, ha₀⟩ := S.nonempty
  have hm_le : m ≤ b := csSup_le hTne (by rintro _ ⟨a, ha, rfl⟩; exact hge a ha)
  have hm_ge : ∀ a ∈ (S : Set X), (a : ℝ) ≤ m := fun a ha ↦ le_csSup hTbdd ⟨a, ha, rfl⟩
  have hm_Ioo : m ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨(hXsub a₀.2).1.trans_le (hm_ge a₀ ha₀), hm_le.trans_lt hb⟩
  have hm_clT : m ∈ closure T := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, htT, hmt⟩ := (lt_csSup_iff hTbdd hTne).mp (sub_lt_self m hε)
    have htm : t ≤ m := le_csSup hTbdd htT
    exact ⟨t, htT, by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htm)]; linarith⟩
  have hmX : m ∈ X := mem_of_mem_closure_mem_Ioo hXclosed
    (closure_mono (by rintro _ ⟨a, _, rfl⟩; exact a.2) hm_clT) hm_Ioo
  refine ⟨⟨m, hmX⟩, ?_, hm_le, hm_ge⟩
  rw [← S.isClosed.closure_eq, mem_closure_iff]
  intro U hU hmU
  obtain ⟨U₀, hU₀open, hUeq⟩ := isOpen_induced_iff.mp hU
  subst hUeq
  obtain ⟨_, htU₀, a, haS, rfl⟩ := mem_closure_iff.mp hm_clT U₀ hU₀open hmU
  exact ⟨a, htU₀, haS⟩

private lemma continuous_of_isMin {Z : Type*} [TopologicalSpace Z] {X : Set ℝ}
    {g : Z → VietorisCloseds X} (hg : Continuous g) {m : Z → X}
    (hm : ∀ z, m z ∈ (g z : Set X) ∧ ∀ b ∈ (g z : Set X), (m z : ℝ) ≤ b) :
    Continuous m := by
  refine Continuous.subtype_mk (OrderTopology.continuous_iff.mpr fun c ↦ ⟨?_, ?_⟩) _
  · rw [show (fun z ↦ (m z : ℝ)) ⁻¹' Set.Ioi c = g ⁻¹' upperOpen {b : X | c < (b : ℝ)} by
      ext z; simp only [mem_preimage, mem_Ioi, mem_upperOpen_iff, subset_def, mem_ofPred_eq]
      exact ⟨fun h b hb ↦ h.trans_le ((hm z).2 b hb), fun h ↦ h (m z) (hm z).1⟩]
    exact (isOpen_upperOpen (isOpen_Ioi.preimage continuous_subtype_val)).preimage hg
  · rw [show (fun z ↦ (m z : ℝ)) ⁻¹' Set.Iio c = g ⁻¹' lowerOpen {b : X | (b : ℝ) < c} by
      ext z; simp only [mem_preimage, mem_Iio, mem_lowerOpen_iff, Set.Nonempty, mem_inter_iff,
        SetLike.mem_coe, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨m z, (hm z).1, h⟩, fun ⟨b, hb, hbc⟩ ↦ ((hm z).2 b hb).trans_lt hbc⟩]
    exact (isOpen_lowerOpen (isOpen_Iio.preimage continuous_subtype_val)).preimage hg

private lemma continuous_of_isMax {Z : Type*} [TopologicalSpace Z] {X : Set ℝ}
    {g : Z → VietorisCloseds X} (hg : Continuous g) {m : Z → X}
    (hm : ∀ z, m z ∈ (g z : Set X) ∧ ∀ a ∈ (g z : Set X), (a : ℝ) ≤ m z) :
    Continuous m := by
  refine Continuous.subtype_mk (OrderTopology.continuous_iff.mpr fun c ↦ ⟨?_, ?_⟩) _
  · rw [show (fun z ↦ (m z : ℝ)) ⁻¹' Set.Ioi c = g ⁻¹' lowerOpen {a : X | c < (a : ℝ)} by
      ext z; simp only [mem_preimage, mem_Ioi, mem_lowerOpen_iff, Set.Nonempty, mem_inter_iff,
        SetLike.mem_coe, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨m z, (hm z).1, h⟩, fun ⟨a, ha, hca⟩ ↦ hca.trans_le ((hm z).2 a ha)⟩]
    exact (isOpen_lowerOpen (isOpen_Ioi.preimage continuous_subtype_val)).preimage hg
  · rw [show (fun z ↦ (m z : ℝ)) ⁻¹' Set.Iio c = g ⁻¹' upperOpen {a : X | (a : ℝ) < c} by
      ext z; simp only [mem_preimage, mem_Iio, mem_upperOpen_iff, subset_def, mem_ofPred_eq]
      exact ⟨fun h a ha ↦ ((hm z).2 a ha).trans_lt h, fun h ↦ h (m z) (hm z).1⟩]
    exact (isOpen_upperOpen (isOpen_Iio.preimage continuous_subtype_val)).preimage hg

/-- Left part $\{(x, B) \in \mathcal{T}_3(X) \mid \forall b \in B,\, x < b\}$. -/
def realLeft (X : Set ℝ) : Set (pointClosed X) :=
  {p | ∀ b ∈ (p.1.2 : Set X), (p.1.1 : ℝ) < b}

/-- Definitional unfolding of `realLeft`. -/
theorem realLeft_def (X : Set ℝ) :
    realLeft X = {p : pointClosed X | ∀ b ∈ (p.1.2 : Set X), (p.1.1 : ℝ) < b} := by rfl

@[simp]
theorem mem_realLeft_iff {X : Set ℝ} {p : pointClosed X} :
    p ∈ realLeft X ↔ ∀ b ∈ (p.1.2 : Set X), (p.1.1 : ℝ) < b :=
  Iff.rfl

/-- Right part $\{(x, B) \in \mathcal{T}_3(X) \mid \forall b \in B,\, b < x\}$. -/
def realRight (X : Set ℝ) : Set (pointClosed X) :=
  {p | ∀ b ∈ (p.1.2 : Set X), (b : ℝ) < p.1.1}

/-- Definitional unfolding of `realRight`. -/
theorem realRight_def (X : Set ℝ) :
    realRight X = {p : pointClosed X | ∀ b ∈ (p.1.2 : Set X), (b : ℝ) < p.1.1} := by rfl

@[simp]
theorem mem_realRight_iff {X : Set ℝ} {p : pointClosed X} :
    p ∈ realRight X ↔ ∀ b ∈ (p.1.2 : Set X), (b : ℝ) < p.1.1 :=
  Iff.rfl

/-- Middle part $\mathcal{M} = \mathcal{T}_3(X) \setminus (\mathcal{L} \cup \mathcal{R})$. -/
def realMid (X : Set ℝ) : Set (pointClosed X) :=
  (realLeft X ∪ realRight X)ᶜ

/-- Definitional unfolding of `realMid`. -/
theorem realMid_def (X : Set ℝ) :
    realMid X = (realLeft X ∪ realRight X)ᶜ := by rfl

@[simp]
theorem mem_realMid_iff {X : Set ℝ} {p : pointClosed X} :
    p ∈ realMid X ↔ (∃ b ∈ (p.1.2 : Set X), (b : ℝ) < p.1.1) ∧
      (∃ b ∈ (p.1.2 : Set X), (p.1.1 : ℝ) < b) := by
  have hp := mem_pointClosed_iff.mp p.2
  simp only [realMid_def, mem_compl_iff, mem_union, mem_realLeft_iff, mem_realRight_iff,
    not_or, not_forall, not_lt, exists_prop]
  refine and_congr ?_ ?_ <;> refine exists_congr fun b ↦ and_congr_right fun hb ↦ ?_
  · exact ⟨fun h ↦ lt_of_le_of_ne h fun e ↦ hp (Subtype.ext e ▸ hb), le_of_lt⟩
  · exact ⟨fun h ↦ lt_of_le_of_ne h fun e ↦ hp (Subtype.ext e.symm ▸ hb), le_of_lt⟩

private lemma disjoint_realLeft_realRight (X : Set ℝ) : Disjoint (realLeft X) (realRight X) :=
  disjoint_left.mpr fun p hL hR ↦ let ⟨b, hb⟩ := p.1.2.nonempty; (hL b hb).asymm (hR b hb)

private lemma realLeftMin_spec {X : Set ℝ} (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X))
    (p : ↥(realLeft X)) :
    ∃ m : X, m ∈ (p.1.1.2 : Set X) ∧ (p.1.1.1 : ℝ) < m ∧
      ∀ b ∈ (p.1.1.2 : Set X), (m : ℝ) ≤ b := by
  obtain ⟨m, hmS, _, hm_le⟩ := exists_min_of_bddBelow_in_X hXsub hXclosed p.1.1.2
    (p.1.1.1 : ℝ) (hXsub p.1.1.1.2).1 fun b hb ↦ (mem_realLeft_iff.mp p.2 b hb).le
  exact ⟨m, hmS, mem_realLeft_iff.mp p.2 m hmS, hm_le⟩

private lemma realRightMax_spec {X : Set ℝ} (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X))
    (p : ↥(realRight X)) :
    ∃ m : X, m ∈ (p.1.1.2 : Set X) ∧ (m : ℝ) < p.1.1.1 ∧
      ∀ a ∈ (p.1.1.2 : Set X), (a : ℝ) ≤ m := by
  obtain ⟨m, hmS, _, hm_ge⟩ := exists_max_of_bddAbove_in_X hXsub hXclosed p.1.1.2
    (p.1.1.1 : ℝ) (hXsub p.1.1.1.2).2 fun a ha ↦ (mem_realRight_iff.mp p.2 a ha).le
  exact ⟨m, hmS, mem_realRight_iff.mp p.2 m hmS, hm_ge⟩

private lemma isOpen_realLeft {X : Set ℝ} (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X)) :
    IsOpen (realLeft X) := by
  refine isOpen_iff_forall_mem_open.mpr fun p₀ hp₀ ↦ ?_
  obtain ⟨m, _, hxm, hm_le⟩ := realLeftMin_spec hXsub hXclosed ⟨p₀, hp₀⟩
  let c : ℝ := ((p₀.1.1 : ℝ) + m) / 2
  have hc1 : (p₀.1.1 : ℝ) < c := by dsimp [c]; linarith
  have hc2 : c < m := by dsimp [c]; linarith
  refine ⟨{p | (p.1.1 : ℝ) < c ∧ (p.1.2 : Set X) ⊆ {b : X | c < (b : ℝ)}},
    fun p ⟨hp1, hp2⟩ b hb ↦ hp1.trans (hp2 hb), ?_, hc1, fun b hb ↦ hc2.trans_le (hm_le b hb)⟩
  exact ((isOpen_Iio.preimage (continuous_subtype_val.comp (continuous_fst.comp
    continuous_subtype_val))).inter
    ((isOpen_upperOpen (isOpen_Ioi.preimage continuous_subtype_val)).preimage
      (continuous_snd.comp continuous_subtype_val)))

private lemma isOpen_realRight {X : Set ℝ} (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X)) :
    IsOpen (realRight X) := by
  refine isOpen_iff_forall_mem_open.mpr fun p₀ hp₀ ↦ ?_
  obtain ⟨m, _, hmx, hm_ge⟩ := realRightMax_spec hXsub hXclosed ⟨p₀, hp₀⟩
  let c : ℝ := ((m : ℝ) + p₀.1.1) / 2
  have hc1 : (m : ℝ) < c := by dsimp [c]; linarith
  have hc2 : c < p₀.1.1 := by dsimp [c]; linarith
  refine ⟨{p | c < (p.1.1 : ℝ) ∧ (p.1.2 : Set X) ⊆ {a : X | (a : ℝ) < c}},
    fun p ⟨hp1, hp2⟩ a ha ↦ (hp2 ha).trans hp1, ?_, hc2, fun a ha ↦ (hm_ge a ha).trans_lt hc1⟩
  exact ((isOpen_Ioi.preimage (continuous_subtype_val.comp (continuous_fst.comp
    continuous_subtype_val))).inter
    ((isOpen_upperOpen (isOpen_Iio.preimage continuous_subtype_val)).preimage
      (continuous_snd.comp continuous_subtype_val)))

private lemma isOpen_realMid (X : Set ℝ) : IsOpen (realMid X) := by
  refine isOpen_iff_forall_mem_open.mpr fun p₀ hp₀ ↦ ?_
  obtain ⟨⟨bl, hbl, hblx⟩, ⟨br, hbr, hxbr⟩⟩ := mem_realMid_iff.mp hp₀
  let c₁ : ℝ := ((bl : ℝ) + p₀.1.1) / 2
  let c₂ : ℝ := ((p₀.1.1 : ℝ) + br) / 2
  have hc₁1 : (bl : ℝ) < c₁ := by dsimp [c₁]; linarith
  have hc₁2 : c₁ < p₀.1.1 := by dsimp [c₁]; linarith
  have hc₂1 : (p₀.1.1 : ℝ) < c₂ := by dsimp [c₂]; linarith
  have hc₂2 : c₂ < br := by dsimp [c₂]; linarith
  have hf1 : Continuous (fun p : pointClosed X ↦ (p.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hf2 : Continuous (fun p : pointClosed X ↦ p.1.2) :=
    continuous_snd.comp continuous_subtype_val
  refine ⟨{p | c₁ < (p.1.1 : ℝ) ∧ (p.1.1 : ℝ) < c₂ ∧
      ((p.1.2 : Set X) ∩ {y : X | (y : ℝ) < c₁}).Nonempty ∧
      ((p.1.2 : Set X) ∩ {y : X | c₂ < (y : ℝ)}).Nonempty},
    fun p ⟨h1, h2, ⟨a, ha, hac⟩, ⟨b, hb, hcb⟩⟩ ↦ mem_realMid_iff.mpr
      ⟨⟨a, ha, hac.trans h1⟩, ⟨b, hb, h2.trans hcb⟩⟩, ?_,
    hc₁2, hc₂1, ⟨bl, hbl, hc₁1⟩, ⟨br, hbr, hc₂2⟩⟩
  exact (isOpen_Ioi.preimage hf1).inter ((isOpen_Iio.preimage hf1).inter
    (((isOpen_lowerOpen (isOpen_Iio.preimage continuous_subtype_val)).preimage hf2).inter
      ((isOpen_lowerOpen (isOpen_Ioi.preimage continuous_subtype_val)).preimage hf2)))

private noncomputable def realMidCutL {X : Set ℝ} (p : ↥(realMid X)) : ↥(realLeft X) :=
  ⟨⟨(p.1.1.1, VietorisCloseds.ofNonemptyCloseds
      ⟨⟨(p.1.1.2 : Set X) ∩ Subtype.val ⁻¹' Set.Ici (p.1.1.1 : ℝ),
        p.1.1.2.isClosed.inter (isClosed_Ici.preimage continuous_subtype_val)⟩,
        let ⟨_, b, hb, hxb⟩ := mem_realMid_iff.mp p.2
        ⟨b, hb, hxb.le⟩⟩),
    mem_pointClosed_iff.mpr fun h ↦ by
      dsimp only at h
      rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds] at h
      exact mem_pointClosed_iff.mp p.1.2 h.1⟩,
    fun b hb ↦ by
      rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds] at hb
      exact lt_of_le_of_ne hb.2 fun h ↦
        mem_pointClosed_iff.mp p.1.2 (Subtype.ext h.symm ▸ hb.1)⟩

private lemma mem_realMidCutL_snd_iff {X : Set ℝ} (p : ↥(realMid X)) (b : X) :
    b ∈ ((realMidCutL p).1.1.2 : Set X) ↔ b ∈ (p.1.1.2 : Set X) ∧ (p.1.1.1 : ℝ) ≤ b := by
  dsimp only [realMidCutL]
  rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds]
  rfl

private noncomputable def realMidCutR {X : Set ℝ} (p : ↥(realMid X)) : ↥(realRight X) :=
  ⟨⟨(p.1.1.1, VietorisCloseds.ofNonemptyCloseds
      ⟨⟨(p.1.1.2 : Set X) ∩ Subtype.val ⁻¹' Set.Iic (p.1.1.1 : ℝ),
        p.1.1.2.isClosed.inter (isClosed_Iic.preimage continuous_subtype_val)⟩,
        let ⟨⟨b, hb, hbx⟩, _⟩ := mem_realMid_iff.mp p.2
        ⟨b, hb, hbx.le⟩⟩),
    mem_pointClosed_iff.mpr fun h ↦ by
      dsimp only at h
      rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds] at h
      exact mem_pointClosed_iff.mp p.1.2 h.1⟩,
    fun a ha ↦ by
      rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds] at ha
      exact lt_of_le_of_ne ha.2 fun h ↦
        mem_pointClosed_iff.mp p.1.2 (Subtype.ext h ▸ ha.1)⟩

private lemma mem_realMidCutR_snd_iff {X : Set ℝ} (p : ↥(realMid X)) (a : X) :
    a ∈ ((realMidCutR p).1.1.2 : Set X) ↔ a ∈ (p.1.1.2 : Set X) ∧ (a : ℝ) ≤ p.1.1.1 := by
  dsimp only [realMidCutR]
  rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds]
  rfl

private lemma continuous_realMidCutL {X : Set ℝ} (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X)) :
    Continuous (realMidCutL (X := X)) := by
  have hxcont : Continuous (fun p : ↥(realMid X) ↦ p.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hBcont : Continuous (fun p : ↥(realMid X) ↦ p.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  refine (hxcont.prodMk (continuous_vietoris_of_hit_miss_z (fun U hU q₀ hmem ↦ ?_)
    fun V hV q₀ hmem ↦ ?_)).subtype_mk _ |>.subtype_mk _
  · let S : VietorisCloseds X := VietorisCloseds.ofNonemptyCloseds
      ⟨⟨(q₀.1.1.2 : Set X) ∩ Subtype.val ⁻¹' Set.Iic (q₀.1.1.1 : ℝ),
        q₀.1.1.2.isClosed.inter (isClosed_Iic.preimage continuous_subtype_val)⟩,
        let ⟨⟨bl, hbl, hblx⟩, _⟩ := mem_realMid_iff.mp q₀.2
        ⟨bl, hbl, hblx.le⟩⟩
    obtain ⟨m, hmS, hmx, hm_ge⟩ := exists_max_of_bddAbove_in_X hXsub hXclosed S
      (q₀.1.1.1 : ℝ) (hXsub q₀.1.1.1.2).2 fun a ha ↦ by
        rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds] at ha; exact ha.2
    rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds] at hmS
    have hmx_lt : (m : ℝ) < q₀.1.1.1 := lt_of_le_of_ne hmx fun h ↦
      mem_pointClosed_iff.mp q₀.1.2 (Subtype.ext h ▸ hmS.1)
    let c : ℝ := ((m : ℝ) + q₀.1.1.1) / 2
    have hmc : (m : ℝ) < c := by dsimp [c]; linarith
    have hcx : c < q₀.1.1.1 := by dsimp [c]; linarith
    refine ⟨{p | c < (p.1.1.1 : ℝ) ∧ (p.1.1.2 : Set X) ⊆ U ∪ {y : X | (y : ℝ) < c}},
      fun p ⟨hp1, hp2⟩ b hb ↦ ?_,
      (isOpen_Ioi.preimage (continuous_subtype_val.comp hxcont)).inter
        ((isOpen_upperOpen (hU.union (isOpen_Iio.preimage continuous_subtype_val))).preimage
          hBcont),
      hcx, fun b hb ↦ ?_⟩
    · obtain ⟨hb1, hb2⟩ := (mem_realMidCutL_snd_iff p b).mp hb
      rcases hp2 hb1 with hbU | hbc
      · exact hbU
      · change (b : ℝ) < c at hbc; exfalso; linarith
    · rcases le_or_gt (q₀.1.1.1 : ℝ) b with hxb | hbx
      · exact Or.inl (hmem ((mem_realMidCutL_snd_iff q₀ b).mpr ⟨hb, hxb⟩))
      · refine Or.inr ((hm_ge b ?_).trans_lt hmc)
        rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds]; exact ⟨hb, hbx.le⟩
  · obtain ⟨b₀, hb₀, hb₀V⟩ := hmem
    obtain ⟨hb₀B, hxb₀⟩ := (mem_realMidCutL_snd_iff q₀ b₀).mp hb₀
    have hxb₀_lt : (q₀.1.1.1 : ℝ) < b₀ := lt_of_le_of_ne hxb₀ fun h ↦
      mem_pointClosed_iff.mp q₀.1.2 (Subtype.ext h.symm ▸ hb₀B)
    let c : ℝ := ((q₀.1.1.1 : ℝ) + b₀) / 2
    have hxc : (q₀.1.1.1 : ℝ) < c := by dsimp [c]; linarith
    have hcb : c < b₀ := by dsimp [c]; linarith
    refine ⟨{p | (p.1.1.1 : ℝ) < c ∧
        ((p.1.1.2 : Set X) ∩ ({y : X | c < (y : ℝ)} ∩ V)).Nonempty},
      fun p ⟨hp1, b, hbB, hcb', hbV⟩ ↦
        ⟨b, (mem_realMidCutL_snd_iff p b).mpr ⟨hbB, (hp1.trans hcb').le⟩, hbV⟩,
      (isOpen_Iio.preimage (continuous_subtype_val.comp hxcont)).inter
        ((isOpen_lowerOpen ((isOpen_Ioi.preimage continuous_subtype_val).inter hV)).preimage
          hBcont),
      hxc, ⟨b₀, hb₀B, hcb, hb₀V⟩⟩

private lemma continuous_realMidCutR {X : Set ℝ} (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X)) :
    Continuous (realMidCutR (X := X)) := by
  have hxcont : Continuous (fun p : ↥(realMid X) ↦ p.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hBcont : Continuous (fun p : ↥(realMid X) ↦ p.1.1.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  refine (hxcont.prodMk (continuous_vietoris_of_hit_miss_z (fun U hU q₀ hmem ↦ ?_)
    fun V hV q₀ hmem ↦ ?_)).subtype_mk _ |>.subtype_mk _
  · let S : VietorisCloseds X := VietorisCloseds.ofNonemptyCloseds
      ⟨⟨(q₀.1.1.2 : Set X) ∩ Subtype.val ⁻¹' Set.Ici (q₀.1.1.1 : ℝ),
        q₀.1.1.2.isClosed.inter (isClosed_Ici.preimage continuous_subtype_val)⟩,
        let ⟨_, br, hbr, hxbr⟩ := mem_realMid_iff.mp q₀.2
        ⟨br, hbr, hxbr.le⟩⟩
    obtain ⟨m, hmS, hxm, hm_le⟩ := exists_min_of_bddBelow_in_X hXsub hXclosed S
      (q₀.1.1.1 : ℝ) (hXsub q₀.1.1.1.2).1 fun b hb ↦ by
        rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds] at hb; exact hb.2
    rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds] at hmS
    have hxm_lt : (q₀.1.1.1 : ℝ) < m := lt_of_le_of_ne hxm fun h ↦
      mem_pointClosed_iff.mp q₀.1.2 (Subtype.ext h.symm ▸ hmS.1)
    let c : ℝ := ((q₀.1.1.1 : ℝ) + m) / 2
    have hxc : (q₀.1.1.1 : ℝ) < c := by dsimp [c]; linarith
    have hcm : c < m := by dsimp [c]; linarith
    refine ⟨{p | (p.1.1.1 : ℝ) < c ∧ (p.1.1.2 : Set X) ⊆ U ∪ {y : X | c < (y : ℝ)}},
      fun p ⟨hp1, hp2⟩ a ha ↦ ?_,
      (isOpen_Iio.preimage (continuous_subtype_val.comp hxcont)).inter
        ((isOpen_upperOpen (hU.union (isOpen_Ioi.preimage continuous_subtype_val))).preimage
          hBcont),
      hxc, fun a ha ↦ ?_⟩
    · obtain ⟨ha1, ha2⟩ := (mem_realMidCutR_snd_iff p a).mp ha
      rcases hp2 ha1 with haU | hca
      · exact haU
      · change c < (a : ℝ) at hca; exfalso; linarith
    · rcases le_or_gt (a : ℝ) q₀.1.1.1 with hax | hxa
      · exact Or.inl (hmem ((mem_realMidCutR_snd_iff q₀ a).mpr ⟨ha, hax⟩))
      · refine Or.inr (hcm.trans_le (hm_le a ?_))
        rw [SetLike.mem_coe, VietorisCloseds.mem_ofNonemptyCloseds]; exact ⟨ha, hxa.le⟩
  · obtain ⟨b₀, hb₀, hb₀V⟩ := hmem
    obtain ⟨hb₀B, hb₀x⟩ := (mem_realMidCutR_snd_iff q₀ b₀).mp hb₀
    have hb₀x_lt : (b₀ : ℝ) < q₀.1.1.1 := lt_of_le_of_ne hb₀x fun h ↦
      mem_pointClosed_iff.mp q₀.1.2 (Subtype.ext h ▸ hb₀B)
    let c : ℝ := ((b₀ : ℝ) + q₀.1.1.1) / 2
    have hbc : (b₀ : ℝ) < c := by dsimp [c]; linarith
    have hcx : c < q₀.1.1.1 := by dsimp [c]; linarith
    refine ⟨{p | c < (p.1.1.1 : ℝ) ∧
        ((p.1.1.2 : Set X) ∩ ({y : X | (y : ℝ) < c} ∩ V)).Nonempty},
      fun p ⟨hp1, a, haB, hac, haV⟩ ↦
        ⟨a, (mem_realMidCutR_snd_iff p a).mpr ⟨haB, (hac.trans hp1).le⟩, haV⟩,
      (isOpen_Ioi.preimage (continuous_subtype_val.comp hxcont)).inter
        ((isOpen_lowerOpen ((isOpen_Iio.preimage continuous_subtype_val).inter hV)).preimage
          hBcont),
      hcx, ⟨b₀, hb₀B, hbc, hb₀V⟩⟩

/-- Final Example (first part): every $0$-dimensional closed subspace $X$ of $(-1, 1)$ is
$CT_3$. -/
theorem ct3Space_of_zeroDim_closed_Ioo (X : Set ℝ) (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X))
    [ZeroDimensionalSpace X] : CT3Space X := by
  classical
  obtain ⟨φ, hφ_cont, hφ_spec⟩ := exists_continuous_zeroDimClosedIoo_ct2Map X hXsub hXclosed
  let minL : ↥(realLeft X) → X := fun p ↦ (realLeftMin_spec hXsub hXclosed p).choose
  have hminL : ∀ p : ↥(realLeft X),
      minL p ∈ (p.1.1.2 : Set X) ∧ (p.1.1.1 : ℝ) < minL p ∧
        ∀ b ∈ (p.1.1.2 : Set X), (minL p : ℝ) ≤ b :=
    fun p ↦ (realLeftMin_spec hXsub hXclosed p).choose_spec
  have hminL_cont : Continuous minL := continuous_of_isMin
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
    fun p ↦ ⟨(hminL p).1, (hminL p).2.2⟩
  let maxR : ↥(realRight X) → X := fun p ↦ (realRightMax_spec hXsub hXclosed p).choose
  have hmaxR : ∀ p : ↥(realRight X),
      maxR p ∈ (p.1.1.2 : Set X) ∧ (maxR p : ℝ) < p.1.1.1 ∧
        ∀ a ∈ (p.1.1.2 : Set X), (a : ℝ) ≤ maxR p :=
    fun p ↦ (realRightMax_spec hXsub hXclosed p).choose_spec
  have hmaxR_cont : Continuous maxR := continuous_of_isMax
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
    fun p ↦ ⟨(hmaxR p).1, (hmaxR p).2.2⟩
  let phiL : ↥(realLeft X) → VietorisCloseds X × VietorisCloseds X := fun p ↦
    φ ⟨(p.1.1.1, minL p), mem_ordT2dReal_iff.mpr (hminL p).2.1⟩
  have hphiL_cont : Continuous phiL :=
    hφ_cont.comp (Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp
      continuous_subtype_val)).prodMk hminL_cont) _)
  have hphiL_spec : ∀ p : ↥(realLeft X),
      ((phiL p).1 : Set X) ∪ (phiL p).2 = Set.univ ∧ p.1.1.1 ∉ (phiL p).1 ∧
        Disjoint (p.1.1.2 : Set X) (phiL p).2 ∧ IsLowerSet ((phiL p).2 : Set X) ∧
        minL p ∉ ((phiL p).2 : Set X) := fun p ↦ by
    obtain ⟨hcov, hx1, hm2, -, hlow⟩ := hφ_spec ⟨(p.1.1.1, minL p), _⟩
    exact ⟨hcov, hx1, Set.disjoint_left.mpr fun b hbB hb2 ↦
      hm2 (hlow ((hminL p).2.2 b hbB) hb2), hlow, hm2⟩
  let phiR : ↥(realRight X) → VietorisCloseds X × VietorisCloseds X := fun p ↦
    let res := φ ⟨(maxR p, p.1.1.1), mem_ordT2dReal_iff.mpr (hmaxR p).2.1⟩
    (res.2, res.1)
  have hphiR_cont : Continuous phiR :=
    (continuous_snd.prodMk continuous_fst).comp (hφ_cont.comp (Continuous.subtype_mk
      (hmaxR_cont.prodMk (continuous_fst.comp (continuous_subtype_val.comp
        continuous_subtype_val))) _))
  have hphiR_spec : ∀ p : ↥(realRight X),
      ((phiR p).1 : Set X) ∪ (phiR p).2 = Set.univ ∧ p.1.1.1 ∉ (phiR p).1 ∧
        Disjoint (p.1.1.2 : Set X) (phiR p).2 ∧ IsUpperSet ((phiR p).2 : Set X) ∧
        maxR p ∉ ((phiR p).2 : Set X) := fun p ↦ by
    obtain ⟨hcov, hm1, hx2, hupp, -⟩ := hφ_spec ⟨(maxR p, p.1.1.1), _⟩
    exact ⟨(Set.union_comm _ _).trans hcov, hx2, Set.disjoint_left.mpr fun a haB ha2 ↦
      hm1 (hupp ((hmaxR p).2.2 a haB) ha2), hupp, hm1⟩
  let hmaxL_ex : ∀ p : ↥(realMid X), ∃ m : X, m ∈ ((phiL (realMidCutL p)).2 : Set X) ∧
      (m : ℝ) ≤ minL (realMidCutL p) ∧
      ∀ a ∈ ((phiL (realMidCutL p)).2 : Set X), (a : ℝ) ≤ m := fun p ↦ by
    have hL := hphiL_spec (realMidCutL p)
    exact exists_max_of_bddAbove_in_X hXsub hXclosed (phiL (realMidCutL p)).2
      (minL (realMidCutL p) : ℝ) (hXsub (minL (realMidCutL p)).2).2 fun a ha ↦
      le_of_not_gt fun hgt ↦ hL.2.2.2.2 (hL.2.2.2.1 hgt.le ha)
  let hminR_ex : ∀ p : ↥(realMid X), ∃ m : X, m ∈ ((phiR (realMidCutR p)).2 : Set X) ∧
      (maxR (realMidCutR p) : ℝ) ≤ m ∧
      ∀ b ∈ ((phiR (realMidCutR p)).2 : Set X), (m : ℝ) ≤ b := fun p ↦ by
    have hR := hphiR_spec (realMidCutR p)
    exact exists_min_of_bddBelow_in_X hXsub hXclosed (phiR (realMidCutR p)).2
      (maxR (realMidCutR p) : ℝ) (hXsub (maxR (realMidCutR p)).2).1 fun b hb ↦
      le_of_not_gt fun hlt ↦ hR.2.2.2.2 (hR.2.2.2.1 hlt.le hb)
  let maxL : ↥(realMid X) → X := fun p ↦ (hmaxL_ex p).choose
  let minR : ↥(realMid X) → X := fun p ↦ (hminR_ex p).choose
  have hmaxL_spec : ∀ p, maxL p ∈ ((phiL (realMidCutL p)).2 : Set X) ∧
      ∀ a ∈ ((phiL (realMidCutL p)).2 : Set X), (a : ℝ) ≤ maxL p :=
    fun p ↦ ⟨(hmaxL_ex p).choose_spec.1, (hmaxL_ex p).choose_spec.2.2⟩
  have hminR_spec : ∀ p, minR p ∈ ((phiR (realMidCutR p)).2 : Set X) ∧
      ∀ b ∈ ((phiR (realMidCutR p)).2 : Set X), (minR p : ℝ) ≤ b :=
    fun p ↦ ⟨(hminR_ex p).choose_spec.1, (hminR_ex p).choose_spec.2.2⟩
  have hL_cont : Continuous (fun p : ↥(realMid X) ↦ phiL (realMidCutL p)) :=
    hphiL_cont.comp (continuous_realMidCutL hXsub hXclosed)
  have hR_cont : Continuous (fun p : ↥(realMid X) ↦ phiR (realMidCutR p)) :=
    hphiR_cont.comp (continuous_realMidCutR hXsub hXclosed)
  have hmaxL_cont : Continuous maxL := continuous_of_isMax (continuous_snd.comp hL_cont) hmaxL_spec
  have hminR_cont : Continuous minR := continuous_of_isMin (continuous_snd.comp hR_cont) hminR_spec
  have hmin_le_max : ∀ p : ↥(realMid X), (minR p : ℝ) ≤ maxL p := fun p ↦ by
    have hL := hphiL_spec (realMidCutL p)
    have hR := hphiR_spec (realMidCutR p)
    have hxL : p.1.1.1 ∈ ((phiL (realMidCutL p)).2 : Set X) :=
      (by rw [← Set.mem_union, hL.1]; exact Set.mem_univ _ :
        p.1.1.1 ∈ ((phiL (realMidCutL p)).1 : Set X) ∨
          p.1.1.1 ∈ ((phiL (realMidCutL p)).2 : Set X)).resolve_left
        fun hx ↦ hL.2.1 (SetLike.mem_coe.mp hx)
    have hxR : p.1.1.1 ∈ ((phiR (realMidCutR p)).2 : Set X) :=
      (by rw [← Set.mem_union, hR.1]; exact Set.mem_univ _ :
        p.1.1.1 ∈ ((phiR (realMidCutR p)).1 : Set X) ∨
          p.1.1.1 ∈ ((phiR (realMidCutR p)).2 : Set X)).resolve_left
        fun hx ↦ hR.2.1 (SetLike.mem_coe.mp hx)
    exact ((hminR_spec p).2 p.1.1.1 hxR).trans ((hmaxL_spec p).2 p.1.1.1 hxL)
  let phiM : ↥(realMid X) → VietorisCloseds X × VietorisCloseds X := fun p ↦
    ((phiL (realMidCutL p)).1 ⊔ (phiR (realMidCutR p)).1,
      realIcc X ⟨(minR p, maxL p), mem_realUpperDom_iff.mpr (hmin_le_max p)⟩)
  have hphiM_cont : Continuous phiM :=
    ((continuous_fst.comp hL_cont).sup (continuous_fst.comp hR_cont)).prodMk
      ((continuous_realIcc hXsub hXclosed).comp
        (Continuous.subtype_mk (hminR_cont.prodMk hmaxL_cont) _))
  have hphiM_snd_eq : ∀ p : ↥(realMid X),
      ((phiM p).2 : Set X) =
        ((phiL (realMidCutL p)).2 : Set X) ∩ ((phiR (realMidCutR p)).2 : Set X) := fun p ↦ by
    have hL := hphiL_spec (realMidCutL p)
    have hR := hphiR_spec (realMidCutR p)
    ext z
    simp only [phiM, coe_realIcc, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨hz1, hz2⟩ ↦ ⟨hL.2.2.2.1 hz2 (hmaxL_spec p).1, hR.2.2.2.1 hz1 (hminR_spec p).1⟩,
      fun ⟨hzL, hzR⟩ ↦ ⟨(hminR_spec p).2 z hzR, (hmaxL_spec p).2 z hzL⟩⟩
  have hphiM_spec : ∀ p : ↥(realMid X),
      ((phiM p).1 : Set X) ∪ (phiM p).2 = Set.univ ∧ p.1.1.1 ∉ (phiM p).1 ∧
        Disjoint (p.1.1.2 : Set X) (phiM p).2 := fun p ↦ by
    have hL := hphiL_spec (realMidCutL p)
    have hR := hphiR_spec (realMidCutR p)
    have h1 : ((phiM p).1 : Set X) =
        ((phiL (realMidCutL p)).1 : Set X) ∪ ((phiR (realMidCutR p)).1 : Set X) :=
      VietorisCloseds.coe_sup _ _
    have h2 := hphiM_snd_eq p
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h2]
      ext z
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true]
      have hzL : z ∈ ((phiL (realMidCutL p)).1 : Set X) ∨
          z ∈ ((phiL (realMidCutL p)).2 : Set X) := by
        rw [← Set.mem_union, hL.1]; exact Set.mem_univ z
      have hzR : z ∈ ((phiR (realMidCutR p)).1 : Set X) ∨
          z ∈ ((phiR (realMidCutR p)).2 : Set X) := by
        rw [← Set.mem_union, hR.1]; exact Set.mem_univ z
      tauto
    · change p.1.1.1 ∉ ((phiM p).1 : Set X)
      rw [h1, Set.mem_union]
      rintro (hxL | hxR)
      · exact hL.2.1 (SetLike.mem_coe.mp hxL)
      · exact hR.2.1 (SetLike.mem_coe.mp hxR)
    · rw [h2, Set.disjoint_left]
      rintro b hbB ⟨hbL, hbR⟩
      have hne : b ≠ p.1.1.1 := fun e ↦
        mem_pointClosed_iff.mp p.1.2 (SetLike.mem_coe.mp (e ▸ hbB))
      rcases lt_or_gt_of_ne hne with hbx | hxb
      · exact Set.disjoint_left.mp hR.2.2.1
          ((mem_realMidCutR_snd_iff p b).mpr ⟨hbB, (Subtype.coe_lt_coe.mpr hbx).le⟩) hbR
      · exact Set.disjoint_left.mp hL.2.2.1
          ((mem_realMidCutL_snd_iff p b).mpr ⟨hbB, (Subtype.coe_lt_coe.mpr hxb).le⟩) hbL
  let ψ : pointClosed X → VietorisCloseds X × VietorisCloseds X := fun p ↦
    if hL : p ∈ realLeft X then phiL ⟨p, hL⟩
    else if hR : p ∈ realRight X then phiR ⟨p, hR⟩
    else phiM ⟨p, fun h ↦ h.elim hL hR⟩
  refine (ct3Space_iff_pointClosed X).mpr ⟨ψ, isCT3MapPoint_iff.mpr
    ⟨continuous_iff_continuousAt.mpr fun p₀ ↦ ?_, fun p ↦ ?_⟩⟩
  · by_cases hL₀ : p₀ ∈ realLeft X
    · refine continuousAt_of_open_eq (isOpen_realLeft hXsub hXclosed) hL₀ phiL hphiL_cont
        fun p ↦ ?_
      dsimp only [ψ]
      split_ifs with hL' hR'
      · rfl
      · exact absurd p.2 hL'
      · exact absurd p.2 hL'
    · by_cases hR₀ : p₀ ∈ realRight X
      · refine continuousAt_of_open_eq (isOpen_realRight hXsub hXclosed) hR₀ phiR hphiR_cont
          fun p ↦ ?_
        dsimp only [ψ]
        split_ifs with hL' hR'
        · exact absurd hL' ((disjoint_realLeft_realRight X).notMem_of_mem_right p.2)
        · rfl
        · exact absurd p.2 hR'
      · have hM₀ : p₀ ∈ realMid X := fun h ↦ h.elim hL₀ hR₀
        refine continuousAt_of_open_eq (isOpen_realMid X) hM₀ phiM hphiM_cont fun p ↦ ?_
        dsimp only [ψ]
        split_ifs with hL' hR'
        · exact absurd (Or.inl hL') p.2
        · exact absurd (Or.inr hR') p.2
        · rfl
  · dsimp only [ψ]
    split_ifs with hL hR
    · have hs := hphiL_spec ⟨p, hL⟩; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    · have hs := hphiR_spec ⟨p, hR⟩; exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
    · exact hphiM_spec ⟨p, fun h ↦ h.elim hL hR⟩

/-- Every $0$-dimensional subspace $X$ of $\mathbb{R}$ is $CT_4$ if and only if it is
compact. -/
theorem ct4Space_iff_compactSpace_of_zeroDim_real (X : Set ℝ) [ZeroDimensionalSpace X] :
    CT4Space X ↔ CompactSpace X :=
  ⟨fun _ ↦ compactSpace_of_metric_ct4Space X,
    fun _ ↦ ct4Space_of_compact_zeroDimensional_metric⟩

/-- Final Example: every $0$-dimensional closed subspace $X$ of $(-1, 1)$ is $CT_3$, and is
$CT_4$ if and only if it is compact. -/
theorem ct3Space_and_ct4Space_iff_of_zeroDim_closed_Ioo (X : Set ℝ)
    (hXsub : X ⊆ Set.Ioo (-1 : ℝ) 1)
    (hXclosed : IsClosed ((Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' X))
    [ZeroDimensionalSpace X] :
    CT3Space X ∧ (CT4Space X ↔ CompactSpace X) :=
  ⟨ct3Space_of_zeroDim_closed_Ioo X hXsub hXclosed,
    ct4Space_iff_compactSpace_of_zeroDim_real X⟩

end RealCT3AndCT4

end Papers.arxiv_2608_13086
