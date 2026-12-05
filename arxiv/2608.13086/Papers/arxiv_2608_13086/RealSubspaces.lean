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
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.Rat

import Papers.arxiv_2608_13086.CT3NotCT4
import Papers.arxiv_2608_13086.SumPermanence
import Mathlib.FieldTheory.PrimeField
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.MetricSpace.Basic

/-!
# Subspaces of Real Numbers ($CT_2$ via the Continuous Interval Property)

This module formalizes the first part of Section 8 of Yang and Wu ("Axioms of Continuous
Separation", §8, L1494–1545), along with the Section 9 non-$CT_4$ summary statements for
$\mathbb{Q}$ and the irrationals $\mathbb{P}$:

- The continuous interval property (`ContinuousIntervalProperty`, CIP) on `OrdT2dReal X` and
  Theorem `rations-general`: every subspace $X \subseteq \mathbb{R}$ with the CIP is $CT_2$
  (`ct2Space_of_continuousIntervalProperty`).
- Every subfield $F \subseteq \mathbb{R}$ is $CT_2$ (`ct2Space_subfield_real`), and in particular
  $\mathbb{Q}$ is $CT_2$ (`ct2Space_rat`) while not $CT_4$ (`not_ct4Space_rat`).
- For every proper subfield $F \subsetneq \mathbb{R}$, its complement $\mathbb{R} \setminus F$
  is $CT_2$ (`ct2Space_compl_subfield_real`), via reduction to $(0, \infty) \setminus F$ and
  dyadic-splitting verification of the CIP; in particular, the irrationals are $CT_2$
  (`ct2Space_irrational`) while not $CT_4$ (`not_ct4Space_irrational`).

The remainder of Section 8 (0-dimensional closed subspaces of $(-1, 1)$, L1547–1576) is formalized
in `ZeroDimGapMap.lean` and `ZeroDimRealSubspaces.lean`.

## Main declarations

- `Papers.arxiv_2608_13086.OrdT2dReal`, `Papers.arxiv_2608_13086.ContinuousIntervalProperty`:
  strict order-pair domain $\mathcal{T}_2^d(X)$ and the continuous interval property.
- `Papers.arxiv_2608_13086.realIic`, `Papers.arxiv_2608_13086.realIci`,
  `continuous_realIic`, `continuous_realIci`: continuous closed-ray maps into $\mathrm{Cld}(X)$.
- `Papers.arxiv_2608_13086.ct2Space_of_continuousIntervalProperty`: Theorem `rations-general`.
- `Papers.arxiv_2608_13086.ct2Space_subfield_real`, `Papers.arxiv_2608_13086.ct2Space_rat`,
  `Papers.arxiv_2608_13086.not_ct4Space_rat`: subfields of $\mathbb{R}$ and $\mathbb{Q}$ are
  $CT_2$, and $\mathbb{Q}$ is not $CT_4$.
- `Papers.arxiv_2608_13086.ct2Space_compl_subfield_real`,
  `Papers.arxiv_2608_13086.ct2Space_irrational`,
  `Papers.arxiv_2608_13086.not_ct4Space_irrational`: complements of proper subfields of
  $\mathbb{R}$ and the irrationals are $CT_2$, and the irrationals are not $CT_4$.

## Source correspondence

- `Axioms-of-contiuous-separation_2.tex` (`arXiv:2608.13086`):
  - §8 (L1498–1501): `OrdT2dReal`, `ContinuousIntervalProperty`.
  - Theorem `rations-general` (L1503–1516): `ct2Space_of_continuousIntervalProperty`.
  - Example (L1520–1521): `ct2Space_subfield_real`, `ct2Space_rat`.
  - Example (L1525–1545): `ct2Space_compl_subfield_real`, `ct2Space_irrational`.
  - §9 Summary (L1593): `not_ct4Space_rat`, `not_ct4Space_irrational`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13086

open Filter Function Set TopologicalSpace Topology
open TopologicalSpace.NonemptyCloseds.VietorisSubspace
  (upperOpen lowerOpen mem_upperOpen_iff mem_lowerOpen_iff isTopologicalBasis_splitOpen
    splitOpen_def)

/-! ### The Continuous Interval Property (`CIP` and `rations-general`) -/

section ContinuousIntervalProp

/-- Strict order-pair domain $\mathcal{T}_2^d(X) = \{(x, y) \in X^2 \mid x < y\}$ for a
subspace $X \subseteq \mathbb{R}$. -/
def OrdT2dReal (X : Set ℝ) : Set (X × X) :=
  {p | (p.1 : ℝ) < p.2}

/-- Definitional unfolding of `OrdT2dReal`. -/
theorem ordT2dReal_def (X : Set ℝ) :
    OrdT2dReal X = {p : X × X | (p.1 : ℝ) < p.2} := by
  rfl

@[simp]
theorem mem_ordT2dReal_iff {X : Set ℝ} {p : X × X} :
    p ∈ OrdT2dReal X ↔ (p.1 : ℝ) < p.2 :=
  Iff.rfl

/-- A subspace $X \subseteq \mathbb{R}$ has the continuous interval property (CIP) if there is a
continuous map $f : \mathcal{T}_2^d(X) \to X$ with $x_1 < f(x_1, x_2) < x_2$ everywhere. -/
def ContinuousIntervalProperty (X : Set ℝ) : Prop :=
  ∃ f : OrdT2dReal X → X,
    Continuous f ∧ ∀ p : OrdT2dReal X, (p.1.1 : ℝ) < f p ∧ (f p : ℝ) < p.1.2

/-- Definitional unfolding of `ContinuousIntervalProperty`. -/
theorem continuousIntervalProperty_def (X : Set ℝ) :
    ContinuousIntervalProperty X =
      (∃ f : OrdT2dReal X → X,
        Continuous f ∧ ∀ p : OrdT2dReal X, (p.1.1 : ℝ) < f p ∧ (f p : ℝ) < p.1.2) := by
  rfl

@[simp]
theorem continuousIntervalProperty_iff {X : Set ℝ} :
    ContinuousIntervalProperty X ↔
      ∃ f : OrdT2dReal X → X,
        Continuous f ∧ ∀ p : OrdT2dReal X, (p.1.1 : ℝ) < f p ∧ (f p : ℝ) < p.1.2 :=
  Iff.rfl

private lemma continuous_vietoris_of_hit_miss {Z X : Type*} [TopologicalSpace Z]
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

/-- The closed downward ray $(-\infty, x] \cap X$ as an element of $\mathrm{Cld}(X)$. -/
def realIic (X : Set ℝ) (x : X) : VietorisCloseds X :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨{y : X | (y : ℝ) ≤ x}, isClosed_Iic.preimage continuous_subtype_val⟩,
      ⟨x, show (x : ℝ) ≤ x from le_rfl⟩⟩

/-- Definitional unfolding of `realIic`. -/
theorem realIic_def (X : Set ℝ) (x : X) :
    realIic X x = VietorisCloseds.ofNonemptyCloseds
      ⟨⟨{y : X | (y : ℝ) ≤ x}, isClosed_Iic.preimage continuous_subtype_val⟩,
        ⟨x, show (x : ℝ) ≤ x from le_rfl⟩⟩ := by
  rfl

@[simp]
theorem coe_realIic (X : Set ℝ) (x : X) :
    (realIic X x : Set X) = {y : X | (y : ℝ) ≤ x} :=
  VietorisCloseds.coe_ofNonemptyCloseds _

@[simp]
theorem mem_realIic_iff {X : Set ℝ} {x y : X} : y ∈ realIic X x ↔ (y : ℝ) ≤ x := by
  rw [← SetLike.mem_coe, coe_realIic]
  rfl

/-- The closed upward ray $[x, +\infty) \cap X$ as an element of $\mathrm{Cld}(X)$. -/
def realIci (X : Set ℝ) (x : X) : VietorisCloseds X :=
  VietorisCloseds.ofNonemptyCloseds
    ⟨⟨{y : X | (x : ℝ) ≤ y}, isClosed_Ici.preimage continuous_subtype_val⟩,
      ⟨x, show (x : ℝ) ≤ x from le_rfl⟩⟩

/-- Definitional unfolding of `realIci`. -/
theorem realIci_def (X : Set ℝ) (x : X) :
    realIci X x = VietorisCloseds.ofNonemptyCloseds
      ⟨⟨{y : X | (x : ℝ) ≤ y}, isClosed_Ici.preimage continuous_subtype_val⟩,
        ⟨x, show (x : ℝ) ≤ x from le_rfl⟩⟩ := by
  rfl

@[simp]
theorem coe_realIci (X : Set ℝ) (x : X) :
    (realIci X x : Set X) = {y : X | (x : ℝ) ≤ y} :=
  VietorisCloseds.coe_ofNonemptyCloseds _

@[simp]
theorem mem_realIci_iff {X : Set ℝ} {x y : X} : y ∈ realIci X x ↔ (x : ℝ) ≤ y := by
  rw [← SetLike.mem_coe, coe_realIci]
  rfl

/-- Continuity of $x \mapsto (-\infty, x] \cap X$ from $X \subseteq \mathbb{R}$ into
$\mathrm{Cld}(X)$. -/
theorem continuous_realIic (X : Set ℝ) : Continuous (realIic X) := by
  refine continuous_vietoris_of_hit_miss (fun U hU x₀ hx₀ ↦ ?_) (fun V hV x₀ hx₀ ↦ ?_)
  · obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp hU x₀ (hx₀ (mem_realIic_iff.mpr (le_refl (x₀ : ℝ))))
    refine ⟨Metric.ball x₀ δ, fun x hx y hy ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
    rcases le_or_gt (y : ℝ) x₀ with hyx₀ | hx₀y
    · exact hx₀ (mem_realIic_iff.mpr hyx₀)
    · refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hx₀y)]
      have hxx₀ : |(x : ℝ) - x₀| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hx
      have hyx : (y : ℝ) ≤ x := mem_realIic_iff.mp (SetLike.mem_coe.mp hy)
      linarith [(abs_lt.mp hxx₀).2]
  · obtain ⟨y, hyx₀, hyV⟩ := hx₀
    rcases eq_or_lt_of_le (mem_realIic_iff.mp (SetLike.mem_coe.mp hyx₀)) with heq | hlt
    · have hx₀V : x₀ ∈ V := (Subtype.ext heq : y = x₀) ▸ hyV
      exact ⟨V, fun x hx ↦ ⟨x, mem_realIic_iff.mpr le_rfl, hx⟩, hV, hx₀V⟩
    · refine ⟨{x : X | (y : ℝ) < x}, fun x hx ↦ ⟨y, mem_realIic_iff.mpr (le_of_lt hx), hyV⟩,
        isOpen_Ioi.preimage continuous_subtype_val, hlt⟩

/-- Continuity of $x \mapsto [x, +\infty) \cap X$ from $X \subseteq \mathbb{R}$ into
$\mathrm{Cld}(X)$. -/
theorem continuous_realIci (X : Set ℝ) : Continuous (realIci X) := by
  refine continuous_vietoris_of_hit_miss (fun U hU x₀ hx₀ ↦ ?_) (fun V hV x₀ hx₀ ↦ ?_)
  · obtain ⟨δ, hδ, hball⟩ :=
      Metric.isOpen_iff.mp hU x₀ (hx₀ (mem_realIci_iff.mpr (le_refl (x₀ : ℝ))))
    refine ⟨Metric.ball x₀ δ, fun x hx y hy ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
    rcases le_or_gt (x₀ : ℝ) y with hx₀y | hyx₀
    · exact hx₀ (mem_realIci_iff.mpr hx₀y)
    · refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hyx₀), neg_sub]
      have hxx₀ : |(x : ℝ) - x₀| < δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hx
      have hxy : (x : ℝ) ≤ y := mem_realIci_iff.mp (SetLike.mem_coe.mp hy)
      linarith [(abs_lt.mp hxx₀).1]
  · obtain ⟨y, hx₀y, hyV⟩ := hx₀
    rcases eq_or_lt_of_le (mem_realIci_iff.mp (SetLike.mem_coe.mp hx₀y)) with heq | hlt
    · have hx₀V : x₀ ∈ V := (Subtype.ext heq.symm : y = x₀) ▸ hyV
      exact ⟨V, fun x hx ↦ ⟨x, mem_realIci_iff.mpr le_rfl, hx⟩, hV, hx₀V⟩
    · refine ⟨{x : X | (x : ℝ) < y}, fun x hx ↦ ⟨y, mem_realIci_iff.mpr (le_of_lt hx), hyV⟩,
        isOpen_Iio.preimage continuous_subtype_val, hlt⟩

/-- Theorem `rations-general`: every subspace $X \subseteq \mathbb{R}$ with the continuous
interval property is $CT_2$. -/
theorem ct2Space_of_continuousIntervalProperty {X : Set ℝ}
    (h : ContinuousIntervalProperty X) : CT2Space X := by
  classical
  obtain ⟨f, hf_cont, hf_btwn⟩ := h
  let φ : offDiag X → VietorisCloseds X × VietorisCloseds X := fun p ↦
    if hlt : (p.1.1 : ℝ) < p.1.2 then
      let m := f ⟨p.1, mem_ordT2dReal_iff.mpr hlt⟩
      (realIci X m, realIic X m)
    else
      let m := f ⟨(p.1.2, p.1.1), mem_ordT2dReal_iff.mpr
        (lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦
          (mem_offDiag_iff.mp p.2) (Subtype.ext heq.symm))⟩
      (realIic X m, realIci X m)
  refine (ct2Space_iff_offDiag ↥X).mpr ⟨φ, isCT2MapOffDiag_iff.mpr ⟨continuous_iff_continuousAt.mpr
    fun p₀ ↦ ?_, fun p ↦ ?_⟩⟩
  · by_cases hlt₀ : (p₀.1.1 : ℝ) < p₀.1.2
    · let U : Set (offDiag X) := {p | (p.1.1 : ℝ) < p.1.2}
      have hUopen : IsOpen U := isOpen_lt (continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)) (continuous_subtype_val.comp (continuous_snd.comp
        continuous_subtype_val))
      let g : U → VietorisCloseds X × VietorisCloseds X := fun p ↦
        let m := f ⟨p.1.1, mem_ordT2dReal_iff.mpr p.2⟩
        (realIci X m, realIic X m)
      have hm_cont : Continuous (fun p : U ↦ f ⟨p.1.1, mem_ordT2dReal_iff.mpr p.2⟩) :=
        hf_cont.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      have hg_cont : Continuous g :=
        ((continuous_realIci X).comp hm_cont).prodMk ((continuous_realIic X).comp hm_cont)
      refine (continuousOn_iff_continuous_domRestrict.mpr <|
        (show U.domRestrict φ = g from funext fun p ↦ dite_eq_left p.2) ▸ hg_cont).continuousAt
        (hUopen.mem_nhds hlt₀)
    · have hgt₀ : (p₀.1.2 : ℝ) < p₀.1.1 :=
        lt_of_le_of_ne (not_lt.mp hlt₀) fun heq ↦
          (mem_offDiag_iff.mp p₀.2) (Subtype.ext heq.symm)
      let U : Set (offDiag X) := {p | (p.1.2 : ℝ) < p.1.1}
      have hUopen : IsOpen U := isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp
        continuous_subtype_val)) (continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val))
      let g : U → VietorisCloseds X × VietorisCloseds X := fun p ↦
        let m := f ⟨(p.1.1.2, p.1.1.1), mem_ordT2dReal_iff.mpr p.2⟩
        (realIic X m, realIci X m)
      have hm_cont : Continuous
          (fun p : U ↦ f ⟨(p.1.1.2, p.1.1.1), mem_ordT2dReal_iff.mpr p.2⟩) :=
        hf_cont.comp (Continuous.subtype_mk ((continuous_snd.comp (continuous_subtype_val.comp
          continuous_subtype_val)).prodMk (continuous_fst.comp (continuous_subtype_val.comp
          continuous_subtype_val))) _)
      have hg_cont : Continuous g :=
        ((continuous_realIic X).comp hm_cont).prodMk ((continuous_realIci X).comp hm_cont)
      refine (continuousOn_iff_continuous_domRestrict.mpr <|
        (show U.domRestrict φ = g from funext fun p ↦
          dite_eq_right (not_lt.mpr (le_of_lt p.2))) ▸ hg_cont).continuousAt
        (hUopen.mem_nhds hgt₀)
  · by_cases hlt : (p.1.1 : ℝ) < p.1.2
    · obtain ⟨h1, h2⟩ := hf_btwn ⟨p.1, mem_ordT2dReal_iff.mpr hlt⟩
      refine ⟨?_, ?_, ?_⟩
      · ext z
        simp only [φ, dite_eq_left hlt, Set.mem_union, SetLike.mem_coe, mem_realIci_iff,
          mem_realIic_iff, Set.mem_univ, iff_true]
        exact (le_total _ _).symm
      · simp only [φ, dite_eq_left hlt, mem_realIci_iff, not_le]
        exact h1
      · simp only [φ, dite_eq_left hlt, mem_realIic_iff, not_le]
        exact h2
    · have hgt : (p.1.2 : ℝ) < p.1.1 :=
        lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ (mem_offDiag_iff.mp p.2) (Subtype.ext heq.symm)
      obtain ⟨h1, h2⟩ := hf_btwn ⟨(p.1.2, p.1.1), mem_ordT2dReal_iff.mpr hgt⟩
      refine ⟨?_, ?_, ?_⟩
      · ext z
        simp only [φ, dite_eq_right hlt, Set.mem_union, SetLike.mem_coe, mem_realIci_iff,
          mem_realIic_iff, Set.mem_univ, iff_true]
        exact le_total _ _
      · simp only [φ, dite_eq_right hlt, mem_realIic_iff, not_le]
        exact h2
      · simp only [φ, dite_eq_right hlt, mem_realIci_iff, not_le]
        exact h1

end ContinuousIntervalProp

/-! ### Subfields of $\mathbb{R}$ and $\mathbb{Q}$ -/

section Subfields

/-- Every subfield $F \subseteq \mathbb{R}$ has the continuous interval property and is therefore
$CT_2$. -/
theorem ct2Space_subfield_real (F : Subfield ℝ) : CT2Space F := by
  have hcip : ContinuousIntervalProperty (F : Set ℝ) := by
    let half : ℝ := ((1 / 2 : ℚ) : ℝ)
    have hhalf_mem : half ∈ F := SubfieldClass.ratCast_mem F (1 / 2)
    have hhalf_eq : half = (1 / 2 : ℝ) := by dsimp [half]; push_cast; rfl
    have hmem : ∀ p : OrdT2dReal (F : Set ℝ), ((p.1.1 : ℝ) + (p.1.2 : ℝ)) / 2 ∈ (F : Set ℝ) := by
      intro p
      have hmul : ((p.1.1 : ℝ) + (p.1.2 : ℝ)) * half ∈ F :=
        F.mul_mem (F.add_mem p.1.1.2 p.1.2.2) hhalf_mem
      simpa only [SetLike.mem_coe, hhalf_eq, mul_one_div] using hmul
    refine ⟨fun p ↦ ⟨((p.1.1 : ℝ) + (p.1.2 : ℝ)) / 2, hmem p⟩, Continuous.subtype_mk ?_ hmem,
      fun p ↦ ?_⟩
    · exact ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).add
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).div_const 2
    · have hlt : (p.1.1 : ℝ) < p.1.2 := mem_ordT2dReal_iff.mp p.2
      constructor <;> linarith
  exact ct2Space_of_continuousIntervalProperty hcip

private lemma coe_botEquivRat_symm (q : ℚ) :
    (((Subfield.botEquivRat ℝ).symm q : (⊥ : Subfield ℝ)) : ℝ) = (q : ℝ) := by
  have h1 : (Subfield.botEquivRat ℝ).symm q = (q : (⊥ : Subfield ℝ)) := by
    simp
  rw [h1]
  push_cast
  rfl

private lemma coe_botEquivRat (x : (⊥ : Subfield ℝ)) :
    (((Subfield.botEquivRat ℝ) x : ℚ) : ℝ) = (x : ℝ) := by
  have h := congrArg (fun y : (⊥ : Subfield ℝ) ↦ (y : ℝ))
    ((Subfield.botEquivRat ℝ).symm_apply_apply x)
  rwa [coe_botEquivRat_symm] at h

/-- The space of rational numbers $\mathbb{Q}$ is $CT_2$. -/
theorem ct2Space_rat : CT2Space ℚ := by
  have _ : CT2Space (⊥ : Subfield ℝ) := ct2Space_subfield_real ⊥
  let equivBot := Subfield.botEquivRat ℝ
  let e : ℚ ≃ₜ (⊥ : Subfield ℝ) :=
    { toFun := equivBot.symm
      invFun := equivBot
      left_inv := equivBot.apply_symm_apply
      right_inv := equivBot.symm_apply_apply
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact Rat.continuous_coe_real.congr fun q ↦ (coe_botEquivRat_symm q).symm
      continuous_invFun := by
        rw [Rat.isEmbedding_coe_real.continuous_iff]
        exact continuous_subtype_val.congr fun x ↦ (coe_botEquivRat x).symm }
  exact ct2Space_of_homeomorph e.symm

end Subfields

/-! ### Complements of Proper Subfields and Irrational Numbers -/

section SubfieldComplements

private lemma two_zpow_pos (m : ℤ) : (0 : ℝ) < (2 : ℝ) ^ m :=
  zpow_pos (by norm_num) m

private def DyadicWitness (x y : ℝ) (m q n : ℤ) : Prop :=
  (2 * q : ℝ) * (2 : ℝ) ^ m < x ∧ x < (2 * q + 1 : ℝ) * (2 : ℝ) ^ m ∧
    (2 * q + 1 : ℝ) * (2 : ℝ) ^ m < y ∧ y < (2 * q + 2 : ℝ) * (2 : ℝ) ^ m ∧
    (2 : ℝ) ^ n < (2 * q + 1 : ℝ) * (2 : ℝ) ^ m - x ∧
    (2 * q + 1 : ℝ) * (2 : ℝ) ^ m - x < (2 : ℝ) ^ (n + 1)

private lemma irrational_ne_int_mul_zpow {x : ℝ} (hx : Irrational x) (a m : ℤ) :
    x ≠ (a : ℝ) * (2 : ℝ) ^ m := by
  have hrat : (a : ℝ) * (2 : ℝ) ^ m = ((a * (2 : ℚ) ^ m : ℚ) : ℝ) := by push_cast; rfl
  rw [hrat]
  exact hx.ne_rat _

private lemma exists_dyadicWitness {x y : ℝ} (hx_pos : 0 < x) (hxy : x < y)
    (hx : Irrational x) (hy : Irrational y) :
    ∃ m q n : ℤ, DyadicWitness x y m q n := by
  let P : ℤ → Prop := fun m ↦ ⌊x * (2 : ℝ) ^ (-m)⌋ < ⌊y * (2 : ℝ) ^ (-m)⌋
  have hPbdd : ∃ b : ℤ, ∀ m : ℤ, P m → m ≤ b := by
    obtain ⟨K, hKy⟩ := exists_nat_gt y
    refine ⟨(K : ℤ), fun m hm ↦ ?_⟩
    by_contra hlt
    have hm_ge : (K : ℤ) ≤ m := le_of_not_ge hlt
    have h2K : y < (2 : ℝ) ^ (K : ℤ) := by
      have hnat : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      exact hKy.trans (by simpa using hnat)
    have h2m : (2 : ℝ) ^ (K : ℤ) ≤ (2 : ℝ) ^ m := by gcongr; norm_num
    have hy_lt : y * (2 : ℝ) ^ (-m) < 1 := by
      rw [zpow_neg, mul_inv_lt_iff₀ (two_zpow_pos m), one_mul]
      exact h2K.trans_le h2m
    have hx_nonneg : 0 ≤ x * (2 : ℝ) ^ (-m) := mul_nonneg hx_pos.le (two_zpow_pos (-m)).le
    have hy_nonneg : 0 ≤ y * (2 : ℝ) ^ (-m) :=
      mul_nonneg (hx_pos.trans hxy).le (two_zpow_pos (-m)).le
    have hfx : ⌊x * (2 : ℝ) ^ (-m)⌋ = 0 := Int.floor_eq_zero_iff.mpr
      ⟨hx_nonneg, (mul_lt_mul_of_pos_right hxy (two_zpow_pos (-m))).trans hy_lt⟩
    have hfy : ⌊y * (2 : ℝ) ^ (-m)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hy_nonneg, hy_lt⟩
    dsimp only [P] at hm
    omega
  have hPinh : ∃ m : ℤ, P m := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (y - x))
    refine ⟨-(K : ℤ), ?_⟩
    have h2K : 1 / (y - x) < (2 : ℝ) ^ (K : ℤ) := by
      have hnat : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      exact hK.trans (by simpa using hnat)
    have hdiff : 1 < y * (2 : ℝ) ^ (-(-(K : ℤ))) - x * (2 : ℝ) ^ (-(-(K : ℤ))) := by
      rw [neg_neg, ← sub_mul]
      exact (div_lt_iff₀' (sub_pos.mpr hxy)).mp h2K
    dsimp only [P]
    by_contra hle
    have hle' : ⌊y * (2 : ℝ) ^ (-(-(K : ℤ)))⌋ ≤ ⌊x * (2 : ℝ) ^ (-(-(K : ℤ)))⌋ := not_lt.mp hle
    have hy_lt := Int.lt_floor_add_one (y * (2 : ℝ) ^ (-(-(K : ℤ))))
    have hx_ge := Int.floor_le (x * (2 : ℝ) ^ (-(-(K : ℤ))))
    have hle_real : (⌊y * (2 : ℝ) ^ (-(-(K : ℤ)))⌋ : ℝ) ≤ ⌊x * (2 : ℝ) ^ (-(-(K : ℤ)))⌋ := by
      exact_mod_cast hle'
    linarith
  obtain ⟨m, hmP, hm_max⟩ := Int.exists_greatest_of_bdd hPbdd hPinh
  have hnot_succ : ¬ P (m + 1) := fun h ↦ absurd (hm_max (m + 1) h) (by omega)
  have heq_succ : ⌊x * (2 : ℝ) ^ (-(m + 1))⌋ = ⌊y * (2 : ℝ) ^ (-(m + 1))⌋ :=
    le_antisymm (Int.floor_mono (mul_le_mul_of_nonneg_right hxy.le (two_zpow_pos _).le))
      (not_lt.mp hnot_succ)
  set q : ℤ := ⌊x * (2 : ℝ) ^ (-(m + 1))⌋
  have hqx_le : (q : ℝ) ≤ x * (2 : ℝ) ^ (-(m + 1)) := Int.floor_le _
  have hqy_lt : y * (2 : ℝ) ^ (-(m + 1)) < (q : ℝ) + 1 := by
    rw [heq_succ]; exact Int.lt_floor_add_one _
  have hx_mul_ge : (2 * q : ℝ) ≤ x * (2 : ℝ) ^ (-m) := by
    have h := mul_le_mul_of_nonneg_right hqx_le (show (0 : ℝ) ≤ 2 by norm_num)
    have hl : x * (2 : ℝ) ^ (-(m + 1)) * 2 = x * (2 : ℝ) ^ (-m) := by
      rw [mul_assoc, show -(m + 1 : ℤ) = -m + (-1) by ring, zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    linarith
  have hy_mul_lt : y * (2 : ℝ) ^ (-m) < (2 * q + 2 : ℝ) := by
    have h := mul_lt_mul_of_pos_right hqy_lt (show (0 : ℝ) < 2 by norm_num)
    have hl : y * (2 : ℝ) ^ (-(m + 1)) * 2 = y * (2 : ℝ) ^ (-m) := by
      rw [mul_assoc, show -(m + 1 : ℤ) = -m + (-1) by ring, zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    linarith
  have hfx_ge : 2 * q ≤ ⌊x * (2 : ℝ) ^ (-m)⌋ := Int.le_floor.mpr (by exact_mod_cast hx_mul_ge)
  have hfy_lt : ⌊y * (2 : ℝ) ^ (-m)⌋ < 2 * q + 2 :=
    Int.floor_lt.mpr (by push_cast; exact hy_mul_lt)
  have hfx_eq : ⌊x * (2 : ℝ) ^ (-m)⌋ = 2 * q := by
    dsimp only [P] at hmP; omega
  have hfy_eq : ⌊y * (2 : ℝ) ^ (-m)⌋ = 2 * q + 1 := by
    dsimp only [P] at hmP; omega
  have hx_mul_lt : x * (2 : ℝ) ^ (-m) < (2 * q + 1 : ℝ) := by
    have h := Int.lt_floor_add_one (x * (2 : ℝ) ^ (-m))
    rw [hfx_eq] at h; exact_mod_cast h
  have hy_mul_ge : (2 * q + 1 : ℝ) ≤ y * (2 : ℝ) ^ (-m) := by
    have h := Int.floor_le (y * (2 : ℝ) ^ (-m))
    rw [hfy_eq] at h; exact_mod_cast h
  have h2m_id : ((2 : ℝ) ^ (-m)) * (2 : ℝ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have hx_ge' : (2 * q : ℝ) * (2 : ℝ) ^ m ≤ x := by
    calc (2 * q : ℝ) * (2 : ℝ) ^ m ≤ (x * (2 : ℝ) ^ (-m)) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hx_mul_ge (two_zpow_pos m).le
      _ = x := by rw [mul_assoc, h2m_id, mul_one]
  have hx_lt' : x ≤ (2 * q + 1 : ℝ) * (2 : ℝ) ^ m := by
    calc x = (x * (2 : ℝ) ^ (-m)) * (2 : ℝ) ^ m := by rw [mul_assoc, h2m_id, mul_one]
      _ ≤ (2 * q + 1 : ℝ) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hx_mul_lt.le (two_zpow_pos m).le
  have hy_ge' : (2 * q + 1 : ℝ) * (2 : ℝ) ^ m ≤ y := by
    calc (2 * q + 1 : ℝ) * (2 : ℝ) ^ m ≤ (y * (2 : ℝ) ^ (-m)) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hy_mul_ge (two_zpow_pos m).le
      _ = y := by rw [mul_assoc, h2m_id, mul_one]
  have hy_lt' : y ≤ (2 * q + 2 : ℝ) * (2 : ℝ) ^ m := by
    calc y = (y * (2 : ℝ) ^ (-m)) * (2 : ℝ) ^ m := by rw [mul_assoc, h2m_id, mul_one]
      _ ≤ (2 * q + 2 : ℝ) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hy_mul_lt.le (two_zpow_pos m).le
  have h1 : (2 * q : ℝ) * (2 : ℝ) ^ m < x :=
    lt_of_le_of_ne hx_ge' (by simpa using (irrational_ne_int_mul_zpow hx (2 * q) m).symm)
  have h2 : x < (2 * q + 1 : ℝ) * (2 : ℝ) ^ m :=
    lt_of_le_of_ne hx_lt' (by simpa using irrational_ne_int_mul_zpow hx (2 * q + 1) m)
  have h3 : (2 * q + 1 : ℝ) * (2 : ℝ) ^ m < y :=
    lt_of_le_of_ne hy_ge' (by simpa using (irrational_ne_int_mul_zpow hy (2 * q + 1) m).symm)
  have h4 : y < (2 * q + 2 : ℝ) * (2 : ℝ) ^ m :=
    lt_of_le_of_ne hy_lt' (by simpa using irrational_ne_int_mul_zpow hy (2 * q + 2) m)
  set c : ℝ := (2 * q + 1 : ℝ) * (2 : ℝ) ^ m
  have hcx_pos : 0 < c - x := sub_pos.mpr h2
  have hcx_lt : c - x < (2 : ℝ) ^ m := by linarith
  let Q : ℤ → Prop := fun n ↦ (2 : ℝ) ^ n < c - x
  have hQbdd : ∃ b : ℤ, ∀ n : ℤ, Q n → n ≤ b :=
    ⟨m, fun n hn ↦ by
      by_contra hgt
      have hle : m ≤ n := le_of_not_ge hgt
      have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by gcongr; norm_num
      exact not_lt.mpr (h2m.trans hn.le) hcx_lt⟩
  have hQinh : ∃ n : ℤ, Q n := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (c - x))
    refine ⟨-(K : ℤ), ?_⟩
    have h2K : 1 / (c - x) < (2 : ℝ) ^ (K : ℤ) := by
      have hnat : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      exact hK.trans (by simpa using hnat)
    dsimp only [Q]
    rw [zpow_neg, inv_lt_comm₀ (two_zpow_pos K) hcx_pos]
    simpa [one_div] using h2K
  obtain ⟨n, hnQ, hn_max⟩ := Int.exists_greatest_of_bdd hQbdd hQinh
  have hn_le : c - x ≤ (2 : ℝ) ^ (n + 1) :=
    not_lt.mp fun h ↦ absurd (hn_max (n + 1) h) (by omega)
  have hn_ne : c - x ≠ (2 : ℝ) ^ (n + 1) := fun heq ↦ by
    have hx_eq : x = ((2 * q + 1 : ℤ) : ℝ) * (2 : ℝ) ^ m - (2 : ℝ) ^ (n + 1) := by
      dsimp only [c] at heq; push_cast at heq ⊢; linarith
    have hrat : x = (((2 * q + 1 : ℚ) * (2 : ℚ) ^ m - (2 : ℚ) ^ (n + 1) : ℚ) : ℝ) := by
      rw [hx_eq]; push_cast; rfl
    exact hx.ne_rat _ hrat
  exact ⟨m, q, n, h1, h2, h3, h4, hnQ, lt_of_le_of_ne hn_le hn_ne⟩

private lemma dyadicWitness_m_le {x y : ℝ} {m₁ q₁ n₁ m₂ q₂ n₂ : ℤ}
    (h1 : DyadicWitness x y m₁ q₁ n₁) (h2 : DyadicWitness x y m₂ q₂ n₂) : m₁ ≤ m₂ := by
  by_contra hlt
  have hle : m₂ + 1 ≤ m₁ := Int.add_one_le_iff.mpr (not_le.mp hlt)
  set d : ℕ := (m₁ - (m₂ + 1)).toNat
  have hd : (m₁ : ℤ) = (m₂ + 1) + d := by omega
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m₂ + 1) := two_zpow_pos (m₂ + 1)
  have hx_gt : (q₂ : ℝ) < x / (2 : ℝ) ^ (m₂ + 1) := by
    rw [lt_div_iff₀ h2pos, zpow_add₀ (by norm_num), zpow_one]
    linarith [h2.1]
  have hy_lt : y / (2 : ℝ) ^ (m₂ + 1) < (q₂ : ℝ) + 1 := by
    rw [div_lt_iff₀ h2pos, zpow_add₀ (by norm_num), zpow_one]
    linarith [h2.2.2.2.1]
  let k : ℤ := (2 * q₁ + 1) * (2 : ℤ) ^ d
  have hk_cast : (k : ℝ) * (2 : ℝ) ^ (m₂ + 1) = (2 * q₁ + 1 : ℝ) * (2 : ℝ) ^ m₁ := by
    dsimp only [k]
    push_cast
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_comm (d : ℤ), ← hd]
  have hxk : x / (2 : ℝ) ^ (m₂ + 1) < (k : ℝ) := by
    rw [div_lt_iff₀ h2pos, hk_cast]; exact h1.2.1
  have hky : (k : ℝ) < y / (2 : ℝ) ^ (m₂ + 1) := by
    rw [lt_div_iff₀ h2pos, hk_cast]; exact h1.2.2.1
  have hq_lt : q₂ < k := by exact_mod_cast hx_gt.trans hxk
  have hkq_lt : k < q₂ + 1 := by exact_mod_cast hky.trans hy_lt
  omega

private lemma dyadicWitness_unique {x y : ℝ} {m₁ q₁ n₁ m₂ q₂ n₂ : ℤ}
    (h1 : DyadicWitness x y m₁ q₁ n₁) (h2 : DyadicWitness x y m₂ q₂ n₂) :
    m₁ = m₂ ∧ q₁ = q₂ ∧ n₁ = n₂ := by
  have hm : m₁ = m₂ := le_antisymm (dyadicWitness_m_le h1 h2) (dyadicWitness_m_le h2 h1)
  subst hm
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m₁ := two_zpow_pos m₁
  have hq12 : (2 * q₁ + 1 : ℝ) < 2 * q₂ + 2 :=
    lt_of_mul_lt_mul_right (h1.2.2.1.trans h2.2.2.2.1) h2m.le
  have hq21 : (2 * q₂ + 1 : ℝ) < 2 * q₁ + 2 :=
    lt_of_mul_lt_mul_right (h2.2.2.1.trans h1.2.2.2.1) h2m.le
  have hq : q₁ = q₂ := by
    have h12 : 2 * q₁ + 1 < 2 * q₂ + 2 := by exact_mod_cast hq12
    have h21 : 2 * q₂ + 1 < 2 * q₁ + 2 := by exact_mod_cast hq21
    omega
  subst hq
  have hn12 : (2 : ℝ) ^ n₁ < (2 : ℝ) ^ (n₂ + 1) := h1.2.2.2.2.1.trans h2.2.2.2.2.2
  have hn21 : (2 : ℝ) ^ n₂ < (2 : ℝ) ^ (n₁ + 1) := h2.2.2.2.2.1.trans h1.2.2.2.2.2
  have hn1 : n₁ < n₂ + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hn12
  have hn2 : n₂ < n₁ + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hn21
  exact ⟨rfl, rfl, by omega⟩

private lemma not_mem_subfield_add_zpow {F : Subfield ℝ} {x : ℝ} (hx : x ∉ F) (n : ℤ) :
    x + (2 : ℝ) ^ n ∉ F := by
  intro hmem
  have hpow : (2 : ℝ) ^ n ∈ F := by
    have hrat : (2 : ℝ) ^ n = (((2 : ℚ) ^ n : ℚ) : ℝ) := by push_cast; rfl
    rw [hrat]
    exact SubfieldClass.ratCast_mem F _
  exact hx (by simpa using F.sub_mem hmem hpow)

private lemma continuousIntervalProperty_compl_subfield_pos (F : Subfield ℝ) :
    ContinuousIntervalProperty ((F : Set ℝ)ᶜ ∩ Set.Ioi 0) := by
  classical
  let X : Set ℝ := (F : Set ℝ)ᶜ ∩ Set.Ioi 0
  have hex : ∀ p : OrdT2dReal X, ∃ m q n : ℤ, DyadicWitness (p.1.1 : ℝ) p.1.2 m q n := fun p ↦ by
    have hirr₁ : Irrational (p.1.1 : ℝ) := fun ⟨r, hr⟩ ↦
      p.1.1.2.1 (hr ▸ SubfieldClass.ratCast_mem F r)
    have hirr₂ : Irrational (p.1.2 : ℝ) := fun ⟨r, hr⟩ ↦
      p.1.2.2.1 (hr ▸ SubfieldClass.ratCast_mem F r)
    exact exists_dyadicWitness p.1.1.2.2 (mem_ordT2dReal_iff.mp p.2) hirr₁ hirr₂
  let mOf (p : OrdT2dReal X) : ℤ := (hex p).choose
  let qOf (p : OrdT2dReal X) : ℤ := (hex p).choose_spec.choose
  let nOf (p : OrdT2dReal X) : ℤ := (hex p).choose_spec.choose_spec.choose
  have hspec (p : OrdT2dReal X) : DyadicWitness (p.1.1 : ℝ) p.1.2 (mOf p) (qOf p) (nOf p) :=
    (hex p).choose_spec.choose_spec.choose_spec
  let f : OrdT2dReal X → X := fun p ↦ ⟨(p.1.1 : ℝ) + (2 : ℝ) ^ (nOf p),
    not_mem_subfield_add_zpow p.1.1.2.1 (nOf p),
    add_pos p.1.1.2.2 (two_zpow_pos (nOf p))⟩
  refine ⟨f, continuous_iff_continuousAt.mpr fun p₀ ↦ ?_, fun p ↦ ?_⟩
  · let m₀ := mOf p₀
    let q₀ := qOf p₀
    let n₀ := nOf p₀
    let U : Set (OrdT2dReal X) := {p | DyadicWitness (p.1.1 : ℝ) p.1.2 m₀ q₀ n₀}
    have hf1 : Continuous (fun p : OrdT2dReal X ↦ (p.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hf2 : Continuous (fun p : OrdT2dReal X ↦ (p.1.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hUopen : IsOpen U := by
      have hu1 : IsOpen {p : OrdT2dReal X | (2 * q₀ : ℝ) * (2 : ℝ) ^ m₀ < (p.1.1 : ℝ)} :=
        isOpen_lt continuous_const hf1
      have hu2 : IsOpen {p : OrdT2dReal X | (p.1.1 : ℝ) < (2 * q₀ + 1 : ℝ) * (2 : ℝ) ^ m₀} :=
        isOpen_lt hf1 continuous_const
      have hu3 : IsOpen {p : OrdT2dReal X | (2 * q₀ + 1 : ℝ) * (2 : ℝ) ^ m₀ < (p.1.2 : ℝ)} :=
        isOpen_lt continuous_const hf2
      have hu4 : IsOpen {p : OrdT2dReal X | (p.1.2 : ℝ) < (2 * q₀ + 2 : ℝ) * (2 : ℝ) ^ m₀} :=
        isOpen_lt hf2 continuous_const
      have hu5 : IsOpen
          {p : OrdT2dReal X | (2 : ℝ) ^ n₀ < (2 * q₀ + 1 : ℝ) * (2 : ℝ) ^ m₀ - (p.1.1 : ℝ)} :=
        isOpen_lt continuous_const (continuous_const.sub hf1)
      have hu6 : IsOpen
          {p : OrdT2dReal X |
            (2 * q₀ + 1 : ℝ) * (2 : ℝ) ^ m₀ - (p.1.1 : ℝ) < (2 : ℝ) ^ (n₀ + 1)} :=
        isOpen_lt (continuous_const.sub hf1) continuous_const
      exact hu1.inter (hu2.inter (hu3.inter (hu4.inter (hu5.inter hu6))))
    let g : OrdT2dReal X → X := fun p ↦ ⟨(p.1.1 : ℝ) + (2 : ℝ) ^ n₀,
      not_mem_subfield_add_zpow p.1.1.2.1 n₀, add_pos p.1.1.2.2 (two_zpow_pos n₀)⟩
    have hg_cont : Continuous g := Continuous.subtype_mk (hf1.add continuous_const) _
    refine hg_cont.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hUopen.mem_nhds (hspec p₀)] with p hp
    have huniq := dyadicWitness_unique (hspec p) hp
    ext
    change (p.1.1 : ℝ) + (2 : ℝ) ^ (nOf p) = (p.1.1 : ℝ) + (2 : ℝ) ^ n₀
    rw [huniq.2.2]
  · have hw := hspec p
    refine ⟨?_, ?_⟩
    · change (p.1.1 : ℝ) < (p.1.1 : ℝ) + (2 : ℝ) ^ (nOf p)
      linarith [two_zpow_pos (nOf p)]
    · change (p.1.1 : ℝ) + (2 : ℝ) ^ (nOf p) < (p.1.2 : ℝ)
      linarith [hw.2.2.1, hw.2.2.2.2.1]

/-- Example (proper subfield complement): for every subfield $F \subseteq \mathbb{R}$ with
$F \neq \mathbb{R}$, the complement $\mathbb{R} \setminus F$ is $CT_2$. -/
theorem ct2Space_compl_subfield_real {F : Subfield ℝ} (_ : (F : Set ℝ) ≠ Set.univ) :
    CT2Space ((F : Set ℝ)ᶜ : Set ℝ) := by
  classical
  let Xpos : Set ℝ := (F : Set ℝ)ᶜ ∩ Set.Ioi 0
  have _ : CT2Space Xpos :=
    ct2Space_of_continuousIntervalProperty (continuousIntervalProperty_compl_subfield_pos F)
  have _ : CT2Space (Σ _ : Bool, Xpos) := ct2Space_sigma_iff.mpr fun _ ↦ inferInstance
  let toBool : ((F : Set ℝ)ᶜ : Set ℝ) → Σ _ : Bool, Xpos := fun x ↦
    if hx : 0 < (x : ℝ) then ⟨true, ⟨x.1, x.2, hx⟩⟩
    else ⟨false, ⟨-x.1, fun hmem ↦ x.2 (by simpa using F.neg_mem hmem),
      neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hx) fun h0 ↦ x.2 (h0 ▸ F.zero_mem))⟩⟩
  let e : ((F : Set ℝ)ᶜ : Set ℝ) ≃ₜ Σ _ : Bool, Xpos :=
    { toFun := toBool
      invFun := fun s ↦ match s with
        | ⟨true, y⟩ => ⟨y.1, y.2.1⟩
        | ⟨false, y⟩ => ⟨-y.1, fun hmem ↦ y.2.1 (by simpa using F.neg_mem hmem)⟩
      left_inv := fun x ↦ by
        by_cases hx : 0 < (x : ℝ)
        · simp [toBool, hx]
        · simp [toBool, hx]
      right_inv := fun s ↦ by
        rcases s with ⟨_ | _, ⟨y, hy1, hy2⟩⟩
        · have hny : ¬ 0 < -y := not_lt.mpr (neg_nonpos.mpr (Set.mem_Ioi.mp hy2).le)
          simp [toBool, hny]
        · have hypos : 0 < y := hy2
          simp [toBool, hypos]
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro x₀
        by_cases hx₀ : 0 < (x₀ : ℝ)
        · let U : Set ((F : Set ℝ)ᶜ : Set ℝ) := {x | 0 < (x : ℝ)}
          have hUopen : IsOpen U := isOpen_Ioi.preimage continuous_subtype_val
          let g : U → Σ _ : Bool, Xpos := fun x ↦ ⟨true, ⟨x.1.1, x.1.2, x.2⟩⟩
          have hg : Continuous g := continuous_sigmaMk.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
          refine (continuousOn_iff_continuous_domRestrict.mpr <|
            (show U.domRestrict toBool = g from funext fun x ↦
              dite_eq_left x.2) ▸ hg).continuousAt (hUopen.mem_nhds hx₀)
        · have hx₀_neg : (x₀ : ℝ) < 0 := lt_of_le_of_ne (not_lt.mp hx₀) fun h0 ↦
            x₀.2 (h0 ▸ F.zero_mem)
          let U : Set ((F : Set ℝ)ᶜ : Set ℝ) := {x | (x : ℝ) < 0}
          have hUopen : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
          let g : U → Σ _ : Bool, Xpos := fun x ↦ ⟨false, ⟨-x.1.1,
            fun hmem ↦ x.1.2 (by simpa using F.neg_mem hmem), neg_pos.mpr x.2⟩⟩
          have hg : Continuous g := continuous_sigmaMk.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val).neg _)
          refine (continuousOn_iff_continuous_domRestrict.mpr <|
            (show U.domRestrict toBool = g from funext fun x ↦
              dite_eq_right (not_lt.mpr (le_of_lt x.2))) ▸ hg).continuousAt
            (hUopen.mem_nhds hx₀_neg)
      continuous_invFun := by
        rw [continuous_sigma_iff]
        rintro (_ | _)
        · exact Continuous.subtype_mk (continuous_subtype_val.neg) _
        · exact Continuous.subtype_mk continuous_subtype_val _ }
  exact @ct2Space_of_homeomorph (Σ _ : Bool, Xpos) ((F : Set ℝ)ᶜ : Set ℝ) inferInstance
    inferInstance e.symm t1Space_sigma inferInstance inferInstance

/-- Example (irrationals): the space of irrational numbers is $CT_2$. -/
theorem ct2Space_irrational : CT2Space {x : ℝ | Irrational x} := by
  let equivBot := Subfield.botEquivRat ℝ
  have hbot : ((⊥ : Subfield ℝ) : Set ℝ) ≠ Set.univ := fun heq ↦ by
    have hmem : Real.sqrt 2 ∈ (⊥ : Subfield ℝ) := by
      rw [← SetLike.mem_coe, heq]; exact trivial
    exact irrational_sqrt_two
      ⟨equivBot ⟨Real.sqrt 2, hmem⟩, coe_botEquivRat ⟨Real.sqrt 2, hmem⟩⟩
  have _ : CT2Space (((⊥ : Subfield ℝ) : Set ℝ)ᶜ : Set ℝ) :=
    ct2Space_compl_subfield_real hbot
  let e : {x : ℝ | Irrational x} ≃ₜ (((⊥ : Subfield ℝ) : Set ℝ)ᶜ : Set ℝ) :=
    { toFun := fun x ↦ ⟨x.1, fun hmem ↦ x.2
        ⟨equivBot ⟨x.1, hmem⟩, coe_botEquivRat ⟨x.1, hmem⟩⟩⟩
      invFun := fun x ↦ ⟨x.1, fun ⟨q, hq⟩ ↦ x.2 (hq ▸ SubfieldClass.ratCast_mem ⊥ q)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }
  exact ct2Space_of_homeomorph e.symm

end SubfieldComplements

section NonCT4RealSubspaces

/-- Summary (§9, L1593): the space of rational numbers $\mathbb{Q}$ is not $CT_4$. -/
theorem not_ct4Space_rat : ¬ CT4Space ℚ := by
  intro _
  have _ : CompactSpace ℚ := compactSpace_of_metric_ct4Space ℚ
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℚ)).mp isCompact_univ.isBounded
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have hmem : dist (k : ℚ) 0 ≤ C := hC (Set.mem_univ _)
  rw [Rat.dist_eq, Rat.cast_zero, sub_zero, Rat.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg k)] at hmem
  linarith

/-- Summary (§9, L1593): the space of irrational numbers is not $CT_4$. -/
theorem not_ct4Space_irrational : ¬ CT4Space {x : ℝ | Irrational x} := by
  intro _
  have _ : CompactSpace {x : ℝ | Irrational x} := compactSpace_of_metric_ct4Space _
  let x₀ : {x : ℝ | Irrational x} := ⟨Real.sqrt 2, irrational_sqrt_two⟩
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp isCompact_univ.isBounded
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let xk : {x : ℝ | Irrational x} := ⟨Real.sqrt 2 + k, irrational_sqrt_two.add_natCast k⟩
  have hmem : dist xk x₀ ≤ C := hC (Set.mem_univ _)
  rw [Subtype.dist_eq, Real.dist_eq] at hmem
  change |(Real.sqrt 2 + (k : ℝ)) - Real.sqrt 2| ≤ C at hmem
  rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg k)] at hmem
  linarith

end NonCT4RealSubspaces

end Papers.arxiv_2608_13086
