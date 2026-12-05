module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi D'Onofrio, "A scalar
   $c_0$-approximation criterion and gap-coordinate preduals for Lipschitz-free spaces",
   arXiv:2606.22577, https://arxiv.org/abs/2606.22577. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import PaperLib.Analysis.LipschitzFree.Duality
public import Papers.arxiv_2606_22577.CoordinateFamilies

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Gap Decomposition of Lipschitz-Free Spaces on Subsets of $[0, \infty)$

This module formalizes the first part of Section 5 of Luigi D'Onofrio's article, developing the
convex-hull interval $I_K$, the gap-component family $\mathcal{G}(K)$, the canonical
$L^1(\mathbb{R})$ isometric embedding of $\mathcal{F}(K)$, and the isometric
$\ell^1(\mathcal{G}(K))$ molecular decomposition of $\mathcal{F}(K)$ together with the resulting
$\ell^\infty(\mathcal{G}(K))$ description of $\mathrm{Lip}_0(K)$:

1. **Hull interval and gap components (`hullInterval`, `gapComponents`, `gapLeft`, `gapRight`,
   `gapLength`, `gapComponent_eq_Ioo`, `hasSum_gapLength_subset_Ioo`,
   `nonempty_equiv_gapComponents`)**: for closed $K \subset [0, \infty)$ containing $0$, each
   bounded connected component $I \in \mathcal{G}(K)$ of $I_K \setminus K$ is an open interval
   $(a_I, b_I)$ with $a_I, b_I \in K$ and $a_I < b_I$; when $K$ is countable, the gap lengths in
   $(x, y)$ sum to $y - x$, and when $K$ is also infinite, $\mathcal{G}(K)$ is countably infinite.
2. **Gap decomposition of $\mathcal{F}(K)$ and $\mathrm{Lip}_0(K)$ (`freeSubsetToL1`,
   `gapMolecule`, `gapSlope`, `gapSynthesisU`, `gapIntervalCoeff`, `gapSynthesisEquiv`,
   `norm_eq_ciSup_abs_gapSlope`, `gapCoordGamma`)**: via the canonical isometric embedding into
   $L^1(\mathbb{R})$, the synthesis operator $U : \ell^1(\mathcal{G}(K)) \to \mathcal{F}(K)$ is a
   surjective linear isometry, $\|f\|_{\mathrm{Lip}} = \sup_{I \in \mathcal{G}(K)} |\Delta_I f|$,
   and $\Gamma : \mathrm{Lip}_0(K) \simeq_{\mathrm{li}} \ell^\infty(\mathcal{G}(K))$.

## Main declarations

- `Papers.arxiv_2606_22577.hullInterval`,
  `Papers.arxiv_2606_22577.gapComponents`,
  `Papers.arxiv_2606_22577.gapLeft`,
  `Papers.arxiv_2606_22577.gapRight`,
  `Papers.arxiv_2606_22577.gapLength`,
  `Papers.arxiv_2606_22577.gapComponent_eq_Ioo`,
  `Papers.arxiv_2606_22577.hasSum_gapLength_subset_Ioo`,
  `Papers.arxiv_2606_22577.nonempty_equiv_gapComponents`.
- `Papers.arxiv_2606_22577.freeSubsetToL1`,
  `Papers.arxiv_2606_22577.gapMolecule`,
  `Papers.arxiv_2606_22577.gapSlope`,
  `Papers.arxiv_2606_22577.gapSynthesisU`,
  `Papers.arxiv_2606_22577.gapIntervalCoeff`,
  `Papers.arxiv_2606_22577.gapSynthesisU_gapIntervalCoeff`,
  `Papers.arxiv_2606_22577.gapSynthesisEquiv`,
  `Papers.arxiv_2606_22577.norm_eq_ciSup_abs_gapSlope`,
  `Papers.arxiv_2606_22577.gapCoordGamma`.

## Source correspondence

- `c0_gap_coordinate_article.tex`:
  - `\label{lem:gap-FK}`: `hullInterval`, `gapComponents`, `gapLeft`, `gapRight`, `gapLength`,
    `gapComponent_eq_Ioo`, `hasSum_gapLength_subset_Ioo`, `nonempty_equiv_gapComponents`,
    `freeSubsetToL1`, `gapMolecule`, `gapSlope`, `gapSynthesisU`, `gapIntervalCoeff`,
    `gapSynthesisU_gapIntervalCoeff`, `gapSynthesisEquiv`, `norm_eq_ciSup_abs_gapSlope`,
    `gapCoordGamma`.
- All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2606_22577

/-! ### 1. Hull interval $I_K$ and gap components $\mathcal{G}(K)$ -/

section GapGeometry

/-- The convex-hull interval $I_K$ of $K \subset [0, \infty)$: $[0, \sup K]$ when $K$ is bounded
above, and $[0, \infty)$ when $K$ is unbounded above. -/
def hullInterval (K : Set ℝ) : Set ℝ :=
  by classical exact if BddAbove K then Set.Icc 0 (sSup K) else Set.Ici 0

/-- Formula for `hullInterval K` when $K$ is bounded above. -/
theorem hullInterval_of_bddAbove {K : Set ℝ} (h : BddAbove K) :
    hullInterval K = Set.Icc 0 (sSup K) := by
  classical
  simp [hullInterval, h]

/-- Formula for `hullInterval K` when $K$ is unbounded above. -/
theorem hullInterval_of_not_bddAbove {K : Set ℝ} (h : ¬ BddAbove K) :
    hullInterval K = Set.Ici 0 := by
  classical
  simp [hullInterval, h]

private theorem subset_hullInterval {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) {x : ℝ} (hx : x ∈ K) :
    x ∈ hullInterval K := by
  by_cases h : BddAbove K
  · rw [hullInterval_of_bddAbove h]
    exact ⟨hK_sub hx, le_csSup h hx⟩
  · rw [hullInterval_of_not_bddAbove h]
    exact hK_sub hx

private theorem hullInterval_subset_Ici {K : Set ℝ} : hullInterval K ⊆ Set.Ici 0 := by
  intro x hx
  by_cases h : BddAbove K
  · rw [hullInterval_of_bddAbove h] at hx
    exact hx.1
  · rw [hullInterval_of_not_bddAbove h] at hx
    exact hx

private theorem ordConnected_hullInterval (K : Set ℝ) : (hullInterval K).OrdConnected := by
  by_cases h : BddAbove K
  · rw [hullInterval_of_bddAbove h]
    exact Set.ordConnected_Icc
  · rw [hullInterval_of_not_bddAbove h]
    exact Set.ordConnected_Ici

/-- The family $\mathcal{G}(K)$ of bounded connected components of $I_K \setminus K$. -/
def gapComponents (K : Set ℝ) : Set (Set ℝ) :=
  {I : Set ℝ | Bornology.IsBounded I ∧
    ∃ x ∈ hullInterval K \ K, I = connectedComponentIn (hullInterval K \ K) x}

/-- Definitional unfolding of `gapComponents K`. -/
theorem gapComponents_def (K : Set ℝ) :
    gapComponents K =
      {I : Set ℝ | Bornology.IsBounded I ∧
        ∃ x ∈ hullInterval K \ K, I = connectedComponentIn (hullInterval K \ K) x} := by
  rfl

/-- Left endpoint $a_I = \inf I$ of a gap $I \in \mathcal{G}(K)$. -/
def gapLeft {K : Set ℝ} (I : gapComponents K) : ℝ := sInf I.1

/-- Right endpoint $b_I = \sup I$ of a gap $I \in \mathcal{G}(K)$. -/
def gapRight {K : Set ℝ} (I : gapComponents K) : ℝ := sSup I.1

/-- Length $|I| = b_I - a_I$ of a gap $I \in \mathcal{G}(K)$. -/
def gapLength {K : Set ℝ} (I : gapComponents K) : ℝ := gapRight I - gapLeft I

/-- Definitional formula for `gapLength`. -/
theorem gapLength_def {K : Set ℝ} (I : gapComponents K) :
    gapLength I = gapRight I - gapLeft I := by
  rfl

private theorem sInf_Ioo_eq {a b : ℝ} (hab : a < b) : sInf (Set.Ioo a b) = a := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · let z : ℝ := min ((a + b) / 2) (a + ε)
    have hz_mem : z ∈ Set.Ioo a b := by
      dsimp only [z]
      exact ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
    exact (csInf_le ⟨a, fun _ (hw : _ ∈ Set.Ioo a b) ↦ hw.1.le⟩ hz_mem).trans (min_le_right _ _)
  · exact le_csInf ⟨(a + b) / 2, by linarith, by linarith⟩
      fun _ (hw : _ ∈ Set.Ioo a b) ↦ hw.1.le

private theorem sSup_Ioo_eq {a b : ℝ} (hab : a < b) : sSup (Set.Ioo a b) = b :=
  csSup_Ioo hab

/-- Every gap $I \in \mathcal{G}(K)$ is an open interval $(a_I, b_I)$ with endpoints
$a_I, b_I \in K$ satisfying $a_I < b_I$. -/
theorem gapComponent_eq_Ioo {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) :
    gapLeft I ∈ K ∧ gapRight I ∈ K ∧ gapLeft I < gapRight I ∧
      I.1 = Set.Ioo (gapLeft I) (gapRight I) := by
  obtain ⟨-, x, hx_mem, hI_eq⟩ := I.2
  have hx_hull : x ∈ hullInterval K := hx_mem.1
  have hx_notK : x ∉ K := hx_mem.2
  have hx_nonneg : 0 ≤ x := hullInterval_subset_Ici hx_hull
  let L : Set ℝ := K ∩ Set.Iic x
  have hL_closed : IsClosed L := hK_closed.inter isClosed_Iic
  have hL_ne : L.Nonempty := ⟨0, hK_zero, hx_nonneg⟩
  have hL_bdd : BddAbove L := ⟨x, fun _ ht ↦ ht.2⟩
  let a : ℝ := sSup L
  have haL : a ∈ L := hL_closed.csSup_mem hL_ne hL_bdd
  have haK : a ∈ K := haL.1
  have hax : a ≤ x := haL.2
  have ha_lt_x : a < x := lt_of_le_of_ne hax fun h ↦ hx_notK (h ▸ haK)
  let U : Set ℝ := K ∩ Set.Ici x
  have hU_closed : IsClosed U := hK_closed.inter isClosed_Ici
  have hU_bdd : BddBelow U := ⟨x, fun _ ht ↦ ht.2⟩
  have hU_ne : U.Nonempty := by
    by_cases hbdd : BddAbove K
    · rw [hullInterval_of_bddAbove hbdd] at hx_hull
      exact ⟨sSup K, hK_closed.csSup_mem ⟨0, hK_zero⟩ hbdd, hx_hull.2⟩
    · obtain ⟨y, hyK, hxy⟩ := not_bddAbove_iff.mp hbdd x
      exact ⟨y, hyK, hxy.le⟩
  let b : ℝ := sInf U
  have hbU : b ∈ U := hU_closed.csInf_mem hU_ne hU_bdd
  have hbK : b ∈ K := hbU.1
  have hxb : x ≤ b := hbU.2
  have hx_lt_b : x < b := lt_of_le_of_ne hxb fun h ↦ hx_notK (h.symm ▸ hbK)
  have hab : a < b := ha_lt_x.trans hx_lt_b
  have hIoo_sub : Set.Ioo a b ⊆ hullInterval K \ K := by
    intro t ht
    refine ⟨(ordConnected_hullInterval K).out (subset_hullInterval hK_sub haK)
      (subset_hullInterval hK_sub hbK) ⟨ht.1.le, ht.2.le⟩, fun htK ↦ ?_⟩
    rcases le_total t x with htx | hxt
    · have hle : t ≤ a := le_csSup hL_bdd ⟨htK, htx⟩
      linarith [ht.1]
    · have hle : b ≤ t := csInf_le hU_bdd ⟨htK, hxt⟩
      linarith [ht.2]
  have hsub1 : Set.Ioo a b ⊆ I.1 := by
    rw [hI_eq]
    exact isPreconnected_Ioo.subset_connectedComponentIn ⟨ha_lt_x, hx_lt_b⟩ hIoo_sub
  have hsub2 : I.1 ⊆ Set.Ioo a b := by
    have hI_sub : I.1 ⊆ hullInterval K \ K := hI_eq ▸ connectedComponentIn_subset _ _
    have hxI : x ∈ I.1 := hI_eq ▸ mem_connectedComponentIn hx_mem
    have hI_ord : I.1.OrdConnected :=
      isPreconnected_iff_ordConnected.mp (hI_eq ▸ isPreconnected_connectedComponentIn)
    intro z hz
    refine ⟨?_, ?_⟩
    · by_contra hza
      have hza_le : z ≤ a := not_lt.mp hza
      have ha_mem : a ∈ I.1 := hI_ord.out hz hxI ⟨hza_le, hax⟩
      exact (hI_sub ha_mem).2 haK
    · by_contra hbz
      have hbz_le : b ≤ z := not_lt.mp hbz
      have hb_mem : b ∈ I.1 := hI_ord.out hxI hz ⟨hxb, hbz_le⟩
      exact (hI_sub hb_mem).2 hbK
  have hI_eq_ab : I.1 = Set.Ioo a b := Set.Subset.antisymm hsub2 hsub1
  have hleft : gapLeft I = a := by dsimp only [gapLeft]; rw [hI_eq_ab, sInf_Ioo_eq hab]
  have hright : gapRight I = b := by dsimp only [gapRight]; rw [hI_eq_ab, sSup_Ioo_eq hab]
  rw [hleft, hright]
  exact ⟨haK, hbK, hab, hI_eq_ab⟩

/-- Endpoint formulas when a gap $I \in \mathcal{G}(K)$ equals $(a, b)$ with $a < b$. -/
theorem gapLeft_and_gapRight_of_eq_Ioo {K : Set ℝ} {I : gapComponents K} {a b : ℝ}
    (hab : a < b) (hI : I.1 = Set.Ioo a b) :
    gapLeft I = a ∧ gapRight I = b := by
  dsimp only [gapLeft, gapRight]
  rw [hI, sInf_Ioo_eq hab, sSup_Ioo_eq hab]
  exact ⟨rfl, rfl⟩

/-- Every gap $I \in \mathcal{G}(K)$ has strictly positive length $b_I - a_I > 0$. -/
theorem gapLength_pos {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) :
    0 < gapLength I :=
  sub_pos.mpr (gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).2.2.1

/-- Conversely, any open interval $(a, b)$ with $a, b \in K$, $a < b$, and $(a, b) \cap K =
\varnothing$ belongs to $\mathcal{G}(K)$. -/
theorem mem_gapComponents_of_Ioo {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) {a b : ℝ}
    (haK : a ∈ K) (hbK : b ∈ K) (hab : a < b) (hdisj : Disjoint (Set.Ioo a b) K) :
    Set.Ioo a b ∈ gapComponents K := by
  refine ⟨Metric.isBounded_Ioo a b, (a + b) / 2, ?_, ?_⟩
  · have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    exact ⟨(ordConnected_hullInterval K).out (subset_hullInterval hK_sub haK)
      (subset_hullInterval hK_sub hbK) ⟨hmid.1.le, hmid.2.le⟩,
      Set.disjoint_left.mp hdisj hmid⟩
  · have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hIoo_sub : Set.Ioo a b ⊆ hullInterval K \ K := fun t ht ↦
      ⟨(ordConnected_hullInterval K).out (subset_hullInterval hK_sub haK)
        (subset_hullInterval hK_sub hbK) ⟨ht.1.le, ht.2.le⟩,
       Set.disjoint_left.mp hdisj ht⟩
    refine Set.Subset.antisymm (isPreconnected_Ioo.subset_connectedComponentIn hmid hIoo_sub) ?_
    intro z hz
    have hsub := connectedComponentIn_subset (hullInterval K \ K) ((a + b) / 2)
    have hmid_mem : (a + b) / 2 ∈ connectedComponentIn (hullInterval K \ K) ((a + b) / 2) :=
      mem_connectedComponentIn (hIoo_sub hmid)
    have hord : (connectedComponentIn (hullInterval K \ K) ((a + b) / 2)).OrdConnected :=
      isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
    refine ⟨?_, ?_⟩
    · by_contra hza
      exact (hsub (hord.out hz hmid_mem ⟨not_lt.mp hza, hmid.1.le⟩)).2 haK
    · by_contra hbz
      exact (hsub (hord.out hmid_mem hz ⟨hmid.2.le, not_lt.mp hbz⟩)).2 hbK

/-- Distinct gaps in $\mathcal{G}(K)$ are pairwise disjoint. -/
theorem pairwise_disjoint_gapComponents {K : Set ℝ} :
    Pairwise (fun I₁ I₂ : gapComponents K ↦ Disjoint I₁.1 I₂.1) := by
  intro I₁ I₂ hne
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨-, x₁, -, h₁⟩ := I₁.2
  obtain ⟨-, x₂, -, h₂⟩ := I₂.2
  rw [h₁] at hz₁
  rw [h₂] at hz₂
  have heq : I₁.1 = I₂.1 := by
    rw [h₁, h₂, connectedComponentIn_eq hz₁, connectedComponentIn_eq hz₂]
  exact hne (Subtype.ext heq)

private theorem gapLeft_injective {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) :
    Function.Injective (gapLeft (K := K)) := by
  intro I₁ I₂ hleft
  by_contra hne
  obtain ⟨-, -, hlt₁, hI₁⟩ := gapComponent_eq_Ioo hK_sub hK_closed hK_zero I₁
  obtain ⟨-, -, hlt₂, hI₂⟩ := gapComponent_eq_Ioo hK_sub hK_closed hK_zero I₂
  let r : ℝ := min (gapRight I₁) (gapRight I₂)
  have hlt_r : gapLeft I₁ < r := lt_min hlt₁ (hleft.symm ▸ hlt₂)
  let m : ℝ := (gapLeft I₁ + r) / 2
  have hm₁ : m ∈ I₁.1 := by
    rw [hI₁]
    exact ⟨by dsimp only [m]; linarith, (by dsimp only [m]; linarith : m < r).trans_le
      (min_le_left _ _)⟩
  have hm₂ : m ∈ I₂.1 := by
    rw [hI₂, ← hleft]
    exact ⟨by dsimp only [m]; linarith, (by dsimp only [m]; linarith : m < r).trans_le
      (min_le_right _ _)⟩
  exact Set.disjoint_left.mp (pairwise_disjoint_gapComponents hne) hm₁ hm₂

/-- When $K \subset [0, \infty)$ is countable, closed, and contains $0$, $\mathcal{G}(K)$ is
countable. -/
theorem countable_gapComponents {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_cnt : K.Countable)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    Countable (gapComponents K) := by
  have : Countable K := hK_cnt.to_subtype
  let toK : gapComponents K → K := fun I ↦
    ⟨gapLeft I, (gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).1⟩
  have hinj : Function.Injective toK := fun I₁ I₂ h ↦
    gapLeft_injective hK_sub hK_closed hK_zero (congrArg Subtype.val h)
  exact hinj.countable

private theorem Ioo_diff_eq_iUnion_gapComponents {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    {x y : ℝ} (hxK : x ∈ K) (hyK : y ∈ K) :
    Set.Ioo x y \ K =
      ⋃ I : gapComponents K,
        (by classical exact if I.1 ⊆ Set.Ioo x y then I.1 else ∅) := by
  classical
  ext z
  simp only [Set.mem_sdiff, Set.mem_iUnion]
  constructor
  · rintro ⟨hz_xy, hz_notK⟩
    have hz_hull : z ∈ hullInterval K \ K :=
      ⟨(ordConnected_hullInterval K).out (subset_hullInterval hK_sub hxK)
        (subset_hullInterval hK_sub hyK) ⟨hz_xy.1.le, hz_xy.2.le⟩, hz_notK⟩
    let C : Set ℝ := connectedComponentIn (hullInterval K \ K) z
    have hC_sub_hull : C ⊆ hullInterval K \ K := connectedComponentIn_subset _ _
    have hzC : z ∈ C := mem_connectedComponentIn hz_hull
    have hC_ord : C.OrdConnected :=
      isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
    have hC_sub_xy : C ⊆ Set.Ioo x y := by
      intro w hw
      refine ⟨?_, ?_⟩
      · by_contra hwx
        exact (hC_sub_hull (hC_ord.out hw hzC ⟨not_lt.mp hwx, hz_xy.1.le⟩)).2 hxK
      · by_contra hyw
        exact (hC_sub_hull (hC_ord.out hzC hw ⟨hz_xy.2.le, not_lt.mp hyw⟩)).2 hyK
    let I : gapComponents K := ⟨C, (Metric.isBounded_Ioo x y).subset hC_sub_xy, z, hz_hull, rfl⟩
    refine ⟨I, ?_⟩
    change z ∈ if C ⊆ Set.Ioo x y then C else ∅
    simp only [hC_sub_xy, ↓reduceIte]
    exact hzC
  · rintro ⟨I, hzI⟩
    by_cases hsub : I.1 ⊆ Set.Ioo x y
    · simp only [hsub, ↓reduceIte] at hzI
      obtain ⟨-, w, -, hI⟩ := I.2
      have hI_diff : I.1 ⊆ hullInterval K \ K := hI ▸ connectedComponentIn_subset _ _
      exact ⟨hsub hzI, (hI_diff hzI).2⟩
    · simp only [hsub, ↓reduceIte, Set.mem_empty_iff_false] at hzI

/-- For any $x \le y$ in $K$, the gap lengths of intervals $I \in \mathcal{G}(K)$ contained in
$(x, y)$ sum to $y - x$. -/
theorem hasSum_gapLength_subset_Ioo {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_cnt : K.Countable)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) {x y : ℝ} (hxK : x ∈ K) (hyK : y ∈ K)
    (hxy : x ≤ y) :
    HasSum (fun I : gapComponents K ↦
      by classical exact if I.1 ⊆ Set.Ioo x y then gapLength I else 0) (y - x) := by
  classical
  have : Countable (gapComponents K) := countable_gapComponents hK_sub hK_cnt hK_closed hK_zero
  let S : gapComponents K → Set ℝ := fun I ↦ if I.1 ⊆ Set.Ioo x y then I.1 else ∅
  let g : gapComponents K → ℝ := fun I ↦ if I.1 ⊆ Set.Ioo x y then gapLength I else 0
  have hg_nonneg : ∀ I : gapComponents K, 0 ≤ g I := fun I ↦ by
    dsimp only [g]
    split_ifs
    · exact (gapLength_pos hK_sub hK_closed hK_zero I).le
    · exact le_rfl
  have hS_meas : ∀ I : gapComponents K, MeasurableSet (S I) := fun I ↦ by
    dsimp only [S]
    split_ifs
    · rw [(gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).2.2.2]
      exact measurableSet_Ioo
    · exact MeasurableSet.empty
  have hS_disj : Pairwise (fun I₁ I₂ ↦ Disjoint (S I₁) (S I₂)) := fun I₁ I₂ hne ↦ by
    dsimp only [S]
    split_ifs
    · exact pairwise_disjoint_gapComponents hne
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  have hvol_S : ∀ I : gapComponents K, volume (S I) = ENNReal.ofReal (g I) := fun I ↦ by
    dsimp only [S, g]
    split_ifs with h
    · rw [(gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).2.2.2, Real.volume_Ioo]
      rfl
    · simp
  have htsum_enn : (∑' I : gapComponents K, ENNReal.ofReal (g I)) = ENNReal.ofReal (y - x) := by
    calc (∑' I : gapComponents K, ENNReal.ofReal (g I))
        = ∑' I : gapComponents K, volume (S I) := tsum_congr fun I ↦ (hvol_S I).symm
      _ = volume (⋃ I : gapComponents K, S I) := (measure_iUnion hS_disj hS_meas).symm
      _ = volume (Set.Ioo x y \ K) := by rw [← Ioo_diff_eq_iUnion_gapComponents hK_sub hxK hyK]
      _ = volume (Set.Ioo x y) := measure_sdiff_null (hK_cnt.measure_zero volume)
      _ = ENNReal.ofReal (y - x) := Real.volume_Ioo
  have hsum_le : ∀ s : Finset (gapComponents K), ∑ I ∈ s, g I ≤ y - x := fun s ↦ by
    have henn : ENNReal.ofReal (∑ I ∈ s, g I) ≤ ENNReal.ofReal (y - x) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun I _ ↦ hg_nonneg I, ← htsum_enn]
      exact sum_le_tsum s
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hxy)).mp henn
  have hsummable : Summable g := summable_of_sum_le hg_nonneg hsum_le
  have htsum_eq : ∑' I : gapComponents K, g I = y - x := by
    have h1 : ENNReal.ofReal (∑' I : gapComponents K, g I) = ENNReal.ofReal (y - x) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hg_nonneg hsummable, htsum_enn]
    simpa only [ENNReal.toReal_ofReal (tsum_nonneg hg_nonneg),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] using congrArg ENNReal.toReal h1
  exact htsum_eq ▸ hsummable.hasSum

private theorem exists_gap_subset_Ioo {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_cnt : K.Countable)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) {x y : ℝ} (hxK : x ∈ K) (hyK : y ∈ K)
    (hxy : x < y) :
    ∃ I : gapComponents K, I.1 ⊆ Set.Ioo x y := by
  classical
  by_contra hnot
  push Not at hnot
  have hsum := hasSum_gapLength_subset_Ioo hK_sub hK_cnt hK_closed hK_zero hxK hyK hxy.le
  have hzero : (fun I : gapComponents K ↦ if I.1 ⊆ Set.Ioo x y then gapLength I else 0) = 0 := by
    ext I
    simp only [hnot I, ↓reduceIte, Pi.zero_apply]
  rw [hzero] at hsum
  have hyx : y - x = 0 := hsum.unique hasSum_zero
  linarith

/-- When $K \subset [0, \infty)$ is infinite, countable, closed, and contains $0$, the gap family
$\mathcal{G}(K)$ is countably infinite and admits an enumeration $\mathbb{N} \simeq \mathcal{G}(K)$.
-/
theorem nonempty_equiv_gapComponents {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    Nonempty (ℕ ≃ gapComponents K) := by
  have : Countable (gapComponents K) := countable_gapComponents hK_sub hK_cnt hK_closed hK_zero
  have hinf_gaps : Infinite (gapComponents K) := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Fintype (gapComponents K) := Fintype.ofFinite (gapComponents K)
    let m : ℕ := Fintype.card (gapComponents K) + 1
    obtain ⟨S, hS_sub, hS_card⟩ := hK_inf.exists_subset_card_eq (m + 1)
    let emb : Fin (m + 1) ↪o ℝ := S.orderEmbOfFin hS_card
    have hemb_K : ∀ k : Fin (m + 1), emb k ∈ K := fun k ↦
      hS_sub (Finset.orderEmbOfFin_mem S hS_card k)
    have hex : ∀ k : Fin m, ∃ I : gapComponents K,
        I.1 ⊆ Set.Ioo (emb ⟨k.1, Nat.lt_succ_of_lt k.2⟩) (emb ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) :=
      fun k ↦ exists_gap_subset_Ioo hK_sub hK_cnt hK_closed hK_zero
        (hemb_K ⟨k.1, Nat.lt_succ_of_lt k.2⟩) (hemb_K ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
        (emb.strictMono (Nat.lt_succ_self k.1))
    choose g hg using hex
    have hginj : Function.Injective g := by
      intro k₁ k₂ hk
      by_contra hne
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact this hk.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      have hk12 : k₁.1 + 1 ≤ k₂.1 := hlt
      have hle_emb : emb ⟨k₁.1 + 1, Nat.succ_lt_succ k₁.2⟩ ≤
          emb ⟨k₂.1, Nat.lt_succ_of_lt k₂.2⟩ := emb.monotone hk12
      obtain ⟨-, -, hgap_lt, hgap_Ioo⟩ := gapComponent_eq_Ioo hK_sub hK_closed hK_zero (g k₁)
      let mid : ℝ := (gapLeft (g k₁) + gapRight (g k₁)) / 2
      have hmid_mem : mid ∈ (g k₁).1 := by
        rw [hgap_Ioo]
        dsimp only [mid]
        exact ⟨by linarith, by linarith⟩
      have hmid₁ : mid < emb ⟨k₁.1 + 1, Nat.succ_lt_succ k₁.2⟩ := (hg k₁ hmid_mem).2
      have hmid₂ : emb ⟨k₂.1, Nat.lt_succ_of_lt k₂.2⟩ < mid := (hg k₂ (hk ▸ hmid_mem)).1
      linarith
    have hcard_le : Fintype.card (Fin m) ≤ Fintype.card (gapComponents K) :=
      Fintype.card_le_of_injective g hginj
    rw [Fintype.card_fin] at hcard_le
    dsimp only [m] at hcard_le
    omega
  obtain ⟨toNat, htoNat⟩ := Countable.exists_injective_nat (gapComponents K)
  exact Function.Embedding.antisymm (Infinite.natEmbedding (gapComponents K)) ⟨toNat, htoNat⟩

end GapGeometry

/-! ### 2. $L^1$ isometric embedding and gap decomposition of $\mathcal{F}(K)$ (`lem:gap-FK`) -/

section GapDecomposition

private theorem indicatorConstLp_congr_set {s t : Set ℝ} (hst : s = t)
    (hs : MeasurableSet s) (hμs : volume s ≠ ∞) (ht : MeasurableSet t) (hμt : volume t ≠ ∞) :
    indicatorConstLp (μ := (volume : Measure ℝ)) 1 hs hμs (1 : ℝ) =
      indicatorConstLp 1 ht hμt (1 : ℝ) := by
  subst hst
  rfl

private def iocOneLp (a b : ℝ) : Lp ℝ 1 (volume : Measure ℝ) :=
  indicatorConstLp 1 (measurableSet_Ioc (a := a) (b := b)) (by simp [Real.volume_Ioc]) (1 : ℝ)

private theorem iocOneLp_self (a : ℝ) : iocOneLp a a = 0 := by
  dsimp only [iocOneLp]
  rw [indicatorConstLp_congr_set (Set.Ioc_self a) (measurableSet_Ioc (a := a) (b := a))
    (by simp) MeasurableSet.empty (by simp), indicatorConstLp_empty]

private theorem iocOneLp_sub_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    iocOneLp 0 b - iocOneLp 0 a = iocOneLp a b := by
  dsimp only [iocOneLp]
  have hunion : Set.Ioc 0 a ∪ Set.Ioc a b = Set.Ioc 0 b := Set.Ioc_union_Ioc_eq_Ioc ha hab
  have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioc a b) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hadd := indicatorConstLp_disjoint_union (μ := (volume : Measure ℝ)) (p := 1)
    (measurableSet_Ioc (a := 0) (b := a)) (measurableSet_Ioc (a := a) (b := b))
    (by simp [Real.volume_Ioc]) (by simp [Real.volume_Ioc]) hdisj (1 : ℝ)
  have hlhs := indicatorConstLp_congr_set hunion
    ((measurableSet_Ioc (a := 0) (b := a)).union (measurableSet_Ioc (a := a) (b := b)))
    (by rw [hunion]; simp [Real.volume_Ioc])
    (measurableSet_Ioc (a := 0) (b := b)) (by simp [Real.volume_Ioc])
  rw [hlhs] at hadd
  exact sub_eq_of_eq_add' hadd

private theorem norm_iocOneLp_of_le {a b : ℝ} (hab : a ≤ b) :
    ‖iocOneLp a b‖ = b - a := by
  dsimp only [iocOneLp]
  rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, norm_one, one_mul,
    ENNReal.toReal_one, div_one, Real.rpow_one, Real.volume_real_Ioc_of_le hab]

private theorem iooOneLp_eq_iocOneLp {a b : ℝ} (hab : a < b) :
    indicatorConstLp (μ := (volume : Measure ℝ)) 1
      (measurableSet_Ioo (a := a) (b := b)) (by simp [Real.volume_Ioo]) (1 : ℝ) =
      iocOneLp a b := by
  dsimp only [iocOneLp]
  have hunion : Set.Ioo a b ∪ {b} = Set.Ioc a b := Set.Ioo_union_right hab
  have hdisj : Disjoint (Set.Ioo a b) ({b} : Set ℝ) :=
    Set.disjoint_singleton_right.mpr fun hb ↦ hb.2.ne rfl
  have hadd := indicatorConstLp_disjoint_union (μ := (volume : Measure ℝ)) (p := 1)
    (measurableSet_Ioo (a := a) (b := b)) (measurableSet_singleton b)
    (by simp [Real.volume_Ioo]) (by simp) hdisj (1 : ℝ)
  have hsing_zero : indicatorConstLp (μ := (volume : Measure ℝ)) 1
      (measurableSet_singleton b) (by simp) (1 : ℝ) = 0 := by
    rw [← norm_eq_zero, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    simp [Measure.real]
  have hlhs := indicatorConstLp_congr_set hunion
    ((measurableSet_Ioo (a := a) (b := b)).union (measurableSet_singleton b))
    (by rw [hunion]; simp [Real.volume_Ioc])
    (measurableSet_Ioc (a := a) (b := b)) (by simp [Real.volume_Ioc])
  rw [hlhs, hsing_zero, add_zero] at hadd
  exact hadd.symm

private def stepLipZeroMap {S : Set ℝ} (hS_sub : S ⊆ Set.Ici 0) (hS_zero : (0 : ℝ) ∈ S) :
    LipZeroMap S ⟨0, hS_zero⟩ (Lp ℝ 1 (volume : Measure ℝ)) :=
  LipZeroMap.mkOfLipschitzWith (fun t : S ↦ iocOneLp 0 t.1) (K := 1)
    (LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
      rcases le_total s.1 t.1 with hst | hts
      · rw [← norm_neg, neg_sub, iocOneLp_sub_of_le (hS_sub s.2) hst, norm_iocOneLp_of_le hst,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      · rw [iocOneLp_sub_of_le (hS_sub t.2) hts, norm_iocOneLp_of_le hts,
          abs_of_nonneg (sub_nonneg.mpr hts)])
    (iocOneLp_self 0)

/-- Canonical linear isometric embedding of $\mathcal{F}(S)$ into $L^1(\mathbb{R})$ for any subset
$S \subset [0, \infty)$ containing $0$, sending $\delta_S(t) \mapsto \mathbf{1}_{(0, t]}$
(`lem:gap-FK`). -/
def freeSubsetToL1 {S : Set ℝ} (hS_sub : S ⊆ Set.Ici 0) (hS_zero : (0 : ℝ) ∈ S) :
    LipschitzFree S ⟨0, hS_zero⟩ →ₗᵢ[ℝ] Lp ℝ 1 (volume : Measure ℝ) where
  toLinearMap := (LipschitzFree.lift (stepLipZeroMap hS_sub hS_zero)).toLinearMap
  norm_map' μ := by
    let Φ := LipschitzFree.lift (stepLipZeroMap hS_sub hS_zero)
    change ‖Φ μ‖ = ‖μ‖
    have hΦ_le : ‖Φ‖ ≤ 1 := by
      rw [LipschitzFree.norm_lift]
      refine (LipZeroMap.norm_le_iff zero_le_one).mpr fun s t ↦ ?_
      rw [one_mul, Subtype.dist_eq, Real.dist_eq]
      change ‖iocOneLp 0 s.1 - iocOneLp 0 t.1‖ ≤ |s.1 - t.1|
      rcases le_total s.1 t.1 with hst | hts
      · rw [← norm_neg, neg_sub, iocOneLp_sub_of_le (hS_sub s.2) hst, norm_iocOneLp_of_le hst,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      · rw [iocOneLp_sub_of_le (hS_sub t.2) hts, norm_iocOneLp_of_le hts,
          abs_of_nonneg (sub_nonneg.mpr hts)]
    refine le_antisymm ?_ ?_
    · calc ‖Φ μ‖ ≤ ‖Φ‖ * ‖μ‖ := Φ.le_opNorm μ
        _ ≤ 1 * ‖μ‖ := mul_le_mul_of_nonneg_right hΦ_le (norm_nonneg μ)
        _ = ‖μ‖ := one_mul _
    · obtain ⟨ψ, hψ_norm, hψ_val⟩ := exists_dual_vector'' ℝ μ
      let g : LipZeroMap S ⟨0, hS_zero⟩ ℝ := LipschitzFree.dualEquiv S ⟨0, hS_zero⟩ ψ
      have hg_norm : ‖g‖ ≤ 1 := by simpa [g] using hψ_norm
      obtain ⟨F, hF_lip, hF_semi, hF_ext⟩ := g.isLipschitz.exists_extension_lipschitzSeminorm_eq
      have hF_semi_le : Metric.lipschitzSeminorm F ≤ 1 := by
        rw [hF_semi, ← LipZeroMap.norm_def]
        exact hg_norm
      have hF_lip1 : LipschitzWith 1 F :=
        LipschitzWith.of_dist_le_mul fun x y ↦ by
          rw [NNReal.coe_one]
          exact (Metric.lipschitzSeminorm_le_iff hF_lip zero_le_one).mp hF_semi_le x y
      have hF0 : F 0 = 0 := by simpa using hF_ext ⟨0, hS_zero⟩
      have hderiv_mem : MemLp (deriv F) ∞ (volume : Measure ℝ) :=
        memLp_top_of_bound (aestronglyMeasurable_deriv F volume) 1
          (Filter.Eventually.of_forall fun x ↦ by
            simpa using norm_deriv_le_of_lipschitz (C := 1) hF_lip1 (x₀ := x))
      let dF : Lp ℝ ∞ (volume : Measure ℝ) := hderiv_mem.toLp (deriv F)
      have hdF_norm : ‖dF‖ ≤ 1 := by
        rw [Lp.norm_toLp]
        have heLp : eLpNorm (deriv F) ∞ (volume : Measure ℝ) ≤ ENNReal.ofReal 1 := by
          rw [eLpNorm_exponent_top]
          · exact eLpNormEssSup_le_of_ae_bound
              (Filter.Eventually.of_forall fun x ↦ by
                simpa using norm_deriv_le_of_lipschitz (C := 1) hF_lip1 (x₀ := x))
          · exact aestronglyMeasurable_deriv F volume
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one heLp
      let Λ : StrongDual ℝ (Lp ℝ 1 (volume : Measure ℝ)) :=
        Lp.toDual ℝ (volume : Measure ℝ) ∞ 1 dF
      have hΛ_norm : ‖Λ‖ ≤ 1 := by
        rw [LinearIsometry.norm_map]
        exact hdF_norm
      have hcomp : Λ.comp Φ = ψ := by
        refine LipschitzFree.ext_dirac fun t ↦ ?_
        rw [ContinuousLinearMap.comp_apply]
        have hΦt : Φ (LipschitzFree.dirac ⟨0, hS_zero⟩ t) = iocOneLp 0 t.1 :=
          LipschitzFree.lift_dirac _ t
        rw [hΦt]
        have hΛ_eval : Λ (iocOneLp 0 t.1) = F t.1 - F 0 := by
          dsimp only [Λ, iocOneLp]
          rw [Lp.toDual_indicatorConstLp, mul_one]
          have hcongr : ∫ x in Set.Ioc 0 t.1, dF x = ∫ x in Set.Ioc 0 t.1, deriv F x :=
            setIntegral_congr_ae measurableSet_Ioc
              (hderiv_mem.coeFn_toLp.mono fun x hx _ ↦ hx)
          rw [hcongr, ← intervalIntegral.integral_of_le (hS_sub t.2)]
          exact (hF_lip1.lipschitzOnWith.absolutelyContinuousOnInterval).integral_deriv_eq_sub
        have hψt : ψ (LipschitzFree.dirac ⟨0, hS_zero⟩ t) = g t := rfl
        rw [hΛ_eval, hF0, sub_zero, hF_ext t, hψt]
      calc ‖μ‖ = ψ μ := hψ_val.symm
        _ = Λ (Φ μ) := by rw [← hcomp]; rfl
        _ ≤ |Λ (Φ μ)| := le_abs_self _
        _ = ‖Λ (Φ μ)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Λ‖ * ‖Φ μ‖ := Λ.le_opNorm (Φ μ)
        _ ≤ 1 * ‖Φ μ‖ := mul_le_mul_of_nonneg_right hΛ_norm (norm_nonneg _)
        _ = ‖Φ μ‖ := one_mul _

/-- Left endpoint of a gap $I \in \mathcal{G}(K)$ viewed as a point in $K$. -/
def gapLeftPt {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) : K :=
  ⟨gapLeft I, (gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).1⟩

@[simp]
theorem coe_gapLeftPt {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) :
    (gapLeftPt hK_sub hK_closed hK_zero I : ℝ) = gapLeft I := by
  rfl

/-- Right endpoint of a gap $I \in \mathcal{G}(K)$ viewed as a point in $K$. -/
def gapRightPt {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) : K :=
  ⟨gapRight I, (gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).2.1⟩

@[simp]
theorem coe_gapRightPt {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) :
    (gapRightPt hK_sub hK_closed hK_zero I : ℝ) = gapRight I := by
  rfl

/-- Normalized gap molecule $\mu_I = m_{b_I, a_I} = (\delta(b_I) - \delta(a_I)) / (b_I - a_I) \in
\mathcal{F}(K)$ (`lem:gap-FK`). -/
def gapMolecule {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) :
    LipschitzFree K ⟨0, hK_zero⟩ :=
  LipschitzFree.molecule ⟨0, hK_zero⟩ (gapRightPt hK_sub hK_closed hK_zero I)
    (gapLeftPt hK_sub hK_closed hK_zero I)

/-- Gap slope $\Delta_I f = (f(b_I) - f(a_I)) / (b_I - a_I)$ of $f \in \mathrm{Lip}_0(K)$
(`lem:gap-FK`). -/
def gapSlope {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K)
    (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) : ℝ :=
  (f (gapRightPt hK_sub hK_closed hK_zero I) - f (gapLeftPt hK_sub hK_closed hK_zero I)) /
    gapLength I

/-- Definitional formula for `gapSlope`. -/
theorem gapSlope_def {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K)
    (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) :
    gapSlope hK_sub hK_closed hK_zero I f =
      (f (gapRightPt hK_sub hK_closed hK_zero I) - f (gapLeftPt hK_sub hK_closed hK_zero I)) /
        gapLength I := by
  rfl

@[simp]
theorem gapSlope_zero {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) :
    gapSlope hK_sub hK_closed hK_zero I 0 = 0 := by
  simp [gapSlope]

@[simp]
theorem gapSlope_add {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K)
    (f g : LipZeroMap K ⟨0, hK_zero⟩ ℝ) :
    gapSlope hK_sub hK_closed hK_zero I (f + g) =
      gapSlope hK_sub hK_closed hK_zero I f + gapSlope hK_sub hK_closed hK_zero I g := by
  dsimp only [gapSlope]
  simp only [LipZeroMap.add_apply]
  ring

@[simp]
theorem gapSlope_smul {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) (c : ℝ)
    (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) :
    gapSlope hK_sub hK_closed hK_zero I (c • f) =
      c * gapSlope hK_sub hK_closed hK_zero I f := by
  dsimp only [gapSlope]
  simp only [LipZeroMap.smul_apply, smul_eq_mul]
  ring

/-- Pairing `gapMolecule` with $f \in \mathrm{Lip}_0(K)$ evaluates to `gapSlope`. -/
@[simp]
theorem coe_gapMolecule_apply {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) :
    ((gapMolecule hK_sub hK_closed hK_zero I : LipschitzFree K ⟨0, hK_zero⟩) :
      StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)) f =
      gapSlope hK_sub hK_closed hK_zero I f := by
  dsimp only [gapMolecule, gapSlope]
  rw [LipschitzFree.coe_molecule_apply, Subtype.dist_eq, coe_gapRightPt, coe_gapLeftPt,
    Real.dist_eq, ← gapLength_def, abs_of_pos (gapLength_pos hK_sub hK_closed hK_zero I),
    inv_mul_eq_div]

/-- Every gap molecule has norm $1$ in $\mathcal{F}(K)$. -/
theorem norm_gapMolecule_eq_one {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) :
    ‖gapMolecule hK_sub hK_closed hK_zero I‖ = 1 := by
  dsimp only [gapMolecule]
  refine LipschitzFree.norm_molecule_eq_one (⟨0, hK_zero⟩ : K) fun h ↦ ?_
  have heq : gapRight I = gapLeft I := congrArg Subtype.val h
  linarith [(gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).2.2.1]

private theorem freeSubsetToL1_gapMolecule {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) (I : gapComponents K) :
    freeSubsetToL1 hK_sub hK_zero (gapMolecule hK_sub hK_closed hK_zero I) =
      (gapLength I)⁻¹ • iocOneLp (gapLeft I) (gapRight I) := by
  obtain ⟨haK, _, hab, _⟩ := gapComponent_eq_Ioo hK_sub hK_closed hK_zero I
  dsimp only [gapMolecule]
  rw [LipschitzFree.molecule_def, map_smul, map_sub]
  have hb_eval : freeSubsetToL1 hK_sub hK_zero
      (LipschitzFree.dirac ⟨0, hK_zero⟩ (gapRightPt hK_sub hK_closed hK_zero I)) =
      iocOneLp 0 (gapRight I) :=
    LipschitzFree.lift_dirac _ _
  have ha_eval : freeSubsetToL1 hK_sub hK_zero
      (LipschitzFree.dirac ⟨0, hK_zero⟩ (gapLeftPt hK_sub hK_closed hK_zero I)) =
      iocOneLp 0 (gapLeft I) :=
    LipschitzFree.lift_dirac _ _
  rw [hb_eval, ha_eval, iocOneLp_sub_of_le (hK_sub haK) hab.le]
  congr 2
  rw [Subtype.dist_eq, coe_gapRightPt, coe_gapLeftPt, Real.dist_eq,
    abs_of_pos (sub_pos.mpr hab), gapLength_def]

private theorem summable_norm_lpOne_gaps {α : Type*} (c : lp (fun _ : α ↦ ℝ) 1) :
    Summable (fun i : α ↦ ‖c i‖) := by
  simpa using (lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) c).summable

private theorem norm_lpOne_gaps_eq_tsum {α : Type*} (c : lp (fun _ : α ↦ ℝ) 1) :
    ‖c‖ = ∑' i : α, ‖c i‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp

private theorem summable_gapMolecule_smul {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (c : lp (fun _ : gapComponents K ↦ ℝ) 1) :
    Summable (fun I : gapComponents K ↦ c I • gapMolecule hK_sub hK_closed hK_zero I) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun I ↦ ?_)
    (summable_norm_lpOne_gaps c))
  rw [norm_smul, norm_gapMolecule_eq_one hK_sub hK_closed hK_zero I, mul_one]

/-- Gap synthesis operator
$U : \ell^1(\mathcal{G}(K)) \to_{\mathrm{L}}[\mathbb{R}] \mathcal{F}(K)$ sending
$(c_I)_{I \in \mathcal{G}(K)} \mapsto \sum_{I \in \mathcal{G}(K)} c_I \mu_I$ (`lem:gap-FK`). -/
def gapSynthesisU {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) :
    lp (fun _ : gapComponents K ↦ ℝ) 1 →L[ℝ] LipschitzFree K ⟨0, hK_zero⟩ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑' I : gapComponents K, c I • gapMolecule hK_sub hK_closed hK_zero I
      map_add' := fun c d ↦ by
        have h : (fun I : gapComponents K ↦ (c + d) I • gapMolecule hK_sub hK_closed hK_zero I) =
            fun I ↦ c I • gapMolecule hK_sub hK_closed hK_zero I +
              d I • gapMolecule hK_sub hK_closed hK_zero I := by
          ext I; rw [lp.coeFn_add, Pi.add_apply, add_smul]
        rw [h, (summable_gapMolecule_smul hK_sub hK_closed hK_zero c).tsum_add
          (summable_gapMolecule_smul hK_sub hK_closed hK_zero d)]
      map_smul' := fun r c ↦ by
        have h : (fun I : gapComponents K ↦ (r • c) I • gapMolecule hK_sub hK_closed hK_zero I) =
            fun I ↦ r • (c I • gapMolecule hK_sub hK_closed hK_zero I) := by
          ext I; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [h, (summable_gapMolecule_smul hK_sub hK_closed hK_zero c).tsum_const_smul r]
        rfl }
    1
    (fun c ↦ by
      rw [one_mul]
      have hc := summable_norm_lpOne_gaps c
      have hnorm : Summable (fun I : gapComponents K ↦
          ‖c I • gapMolecule hK_sub hK_closed hK_zero I‖) := by
        simpa [norm_smul, norm_gapMolecule_eq_one hK_sub hK_closed hK_zero] using hc
      calc ‖∑' I : gapComponents K, c I • gapMolecule hK_sub hK_closed hK_zero I‖
          ≤ ∑' I : gapComponents K, ‖c I • gapMolecule hK_sub hK_closed hK_zero I‖ :=
            norm_tsum_le_tsum_norm hnorm
        _ = ∑' I : gapComponents K, ‖c I‖ := by
            refine tsum_congr fun I ↦ ?_
            rw [norm_smul, norm_gapMolecule_eq_one hK_sub hK_closed hK_zero I, mul_one]
        _ = ‖c‖ := (norm_lpOne_gaps_eq_tsum c).symm)

/-- Definitional evaluation of `gapSynthesisU`. -/
theorem gapSynthesisU_apply {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (c : lp (fun _ : gapComponents K ↦ ℝ) 1) :
    gapSynthesisU hK_sub hK_closed hK_zero c =
      ∑' I : gapComponents K, c I • gapMolecule hK_sub hK_closed hK_zero I := by
  dsimp only [gapSynthesisU]
  rfl

@[simp]
theorem coe_gapSynthesisU_apply {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (c : lp (fun _ : gapComponents K ↦ ℝ) 1)
    (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) :
    ((gapSynthesisU hK_sub hK_closed hK_zero c : LipschitzFree K ⟨0, hK_zero⟩) :
      StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)) f =
      ∑' I : gapComponents K, c I * gapSlope hK_sub hK_closed hK_zero I f := by
  let evalf : LipschitzFree K ⟨0, hK_zero⟩ →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ f).comp
      (LipschitzFree.diracSpan K ⟨0, hK_zero⟩).topologicalClosure.subtypeL
  change evalf (gapSynthesisU hK_sub hK_closed hK_zero c) = _
  rw [gapSynthesisU_apply]
  have h := evalf.map_tsum (summable_gapMolecule_smul hK_sub hK_closed hK_zero c)
  rw [h]
  refine tsum_congr fun I ↦ ?_
  change c I * ((gapMolecule hK_sub hK_closed hK_zero I : LipschitzFree K ⟨0, hK_zero⟩) :
    StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)) f = _
  rw [coe_gapMolecule_apply]

private theorem norm_finset_sum_gapMolecule {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) (s : Finset (gapComponents K))
    (c : gapComponents K → ℝ) :
    ‖∑ I ∈ s, c I • gapMolecule hK_sub hK_closed hK_zero I‖ = ∑ I ∈ s, ‖c I‖ := by
  refine le_antisymm ?_ ?_
  · calc ‖∑ I ∈ s, c I • gapMolecule hK_sub hK_closed hK_zero I‖
        ≤ ∑ I ∈ s, ‖c I • gapMolecule hK_sub hK_closed hK_zero I‖ := norm_sum_le _ _
      _ = ∑ I ∈ s, ‖c I‖ := Finset.sum_congr rfl fun I _ ↦ by
          rw [norm_smul, norm_gapMolecule_eq_one hK_sub hK_closed hK_zero I, mul_one]
  · let Φ := freeSubsetToL1 hK_sub hK_zero
    let v : Lp ℝ 1 (volume : Measure ℝ) :=
      Φ (∑ I ∈ s, c I • gapMolecule hK_sub hK_closed hK_zero I)
    have hv_norm : ‖v‖ = ‖∑ I ∈ s, c I • gapMolecule hK_sub hK_closed hK_zero I‖ :=
      Φ.norm_map _
    rw [← hv_norm, L1.norm_eq_integral_norm]
    have hv_sum : v = ∑ I ∈ s, (c I * (gapLength I)⁻¹) •
        indicatorConstLp (μ := (volume : Measure ℝ)) 1
          (measurableSet_Ioo (a := gapLeft I) (b := gapRight I))
          (by simp [Real.volume_Ioo]) (1 : ℝ) := by
      change Φ.toLinearMap (∑ I ∈ s, c I • gapMolecule hK_sub hK_closed hK_zero I) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [map_smul]
      change c I • Φ (gapMolecule hK_sub hK_closed hK_zero I) = _
      rw [freeSubsetToL1_gapMolecule hK_sub hK_closed hK_zero I, smul_smul,
        iooOneLp_eq_iocOneLp (gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).2.2.1]
    have hset_int : ∀ J ∈ s, ∫ x in J.1, v x = c J := by
      intro J hJ
      have hJ_meas : MeasurableSet J.1 := by
        rw [(gapComponent_eq_Ioo hK_sub hK_closed hK_zero J).2.2.2]
        exact measurableSet_Ioo
      have hmem_ind : MemLp (J.1.indicator fun _ ↦ (1 : ℝ)) ∞ (volume : Measure ℝ) :=
        memLp_top_of_bound (measurable_const.aestronglyMeasurable.indicator hJ_meas) 1
          (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ J.1 <;> simp [hx])
      have hval1 : Lp.toDual ℝ (volume : Measure ℝ) ∞ 1 (hmem_ind.toLp _) v = ∫ x in J.1, v x := by
        rw [Lp.toDual_apply]
        have hae : (fun x ↦ hmem_ind.toLp (J.1.indicator fun _ ↦ (1 : ℝ)) x * v x) =ᵐ[volume]
            J.1.indicator (fun x ↦ v x) := by
          refine hmem_ind.coeFn_toLp.mono fun x hx ↦ ?_
          dsimp only
          rw [hx]
          by_cases hmem : x ∈ J.1 <;> simp [hmem]
        rw [integral_congr_ae hae, integral_indicator hJ_meas]
      rw [← hval1, hv_sum, map_sum]
      have hterm : ∀ I ∈ s, Lp.toDual ℝ (volume : Measure ℝ) ∞ 1 (hmem_ind.toLp _)
          ((c I * (gapLength I)⁻¹) •
            indicatorConstLp 1 (measurableSet_Ioo (a := gapLeft I) (b := gapRight I))
              (by simp [Real.volume_Ioo]) (1 : ℝ)) =
          if I = J then c J else 0 := by
        intro I _
        rw [map_smul, smul_eq_mul, Lp.toDual_indicatorConstLp, mul_one]
        have hI_eq := (gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).2.2.2
        have hint_I : ∫ x in Set.Ioo (gapLeft I) (gapRight I), hmem_ind.toLp _ x =
            volume.real (Set.Ioo (gapLeft I) (gapRight I) ∩ J.1) := by
          have hae : ∀ᵐ x ∂volume, x ∈ Set.Ioo (gapLeft I) (gapRight I) →
              hmem_ind.toLp (J.1.indicator fun _ ↦ (1 : ℝ)) x =
                J.1.indicator (fun _ ↦ (1 : ℝ)) x :=
            hmem_ind.coeFn_toLp.mono fun x hx _ ↦ hx
          rw [setIntegral_congr_ae measurableSet_Ioo hae,
            setIntegral_indicator hJ_meas, setIntegral_one_eq_measureReal, Set.inter_comm]
        rw [hint_I, ← hI_eq]
        by_cases hIJ : I = J
        · subst hIJ
          simp only [↓reduceIte]
          rw [Set.inter_self, hI_eq,
            Real.volume_real_Ioo_of_le
              (gapComponent_eq_Ioo hK_sub hK_closed hK_zero I).2.2.1.le]
          have hpos := gapLength_pos hK_sub hK_closed hK_zero I
          dsimp only [gapLength] at hpos ⊢
          field_simp [hpos.ne']
        · simp only [hIJ, ↓reduceIte]
          rw [(pairwise_disjoint_gapComponents hIJ).inter_eq, measureReal_empty, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s J]
      simp only [hJ, ↓reduceIte]
    have hv_int : Integrable (fun x ↦ ‖v x‖) volume := (L1.integrable_coeFn v).norm
    have hs_meas : ∀ J ∈ s, MeasurableSet J.1 := fun J _ ↦ by
      rw [(gapComponent_eq_Ioo hK_sub hK_closed hK_zero J).2.2.2]
      exact measurableSet_Ioo
    have hs_disj : Set.Pairwise (s : Set (gapComponents K))
        (fun I₁ I₂ ↦ Disjoint I₁.1 I₂.1) :=
      fun _ _ _ _ hne ↦ pairwise_disjoint_gapComponents hne
    calc ∑ J ∈ s, ‖c J‖
        = ∑ J ∈ s, ‖∫ x in J.1, v x‖ :=
          Finset.sum_congr rfl fun J hJ ↦ by rw [hset_int J hJ]
      _ ≤ ∑ J ∈ s, ∫ x in J.1, ‖v x‖ :=
          Finset.sum_le_sum fun J _ ↦ norm_integral_le_integral_norm _
      _ = ∫ x in ⋃ J ∈ s, J.1, ‖v x‖ :=
          (integral_biUnion_finset s hs_meas hs_disj fun J _ ↦ hv_int.integrableOn).symm
      _ ≤ ∫ x, ‖v x‖ :=
          setIntegral_le_integral hv_int (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)

private theorem norm_gapSynthesisU {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (c : lp (fun _ : gapComponents K ↦ ℝ) 1) :
    ‖gapSynthesisU hK_sub hK_closed hK_zero c‖ = ‖c‖ := by
  have hlim1 : Tendsto
      (fun s : Finset (gapComponents K) ↦
        ‖∑ I ∈ s, c I • gapMolecule hK_sub hK_closed hK_zero I‖)
      atTop (𝓝 ‖gapSynthesisU hK_sub hK_closed hK_zero c‖) := by
    rw [gapSynthesisU_apply]
    exact (continuous_norm.tendsto _).comp
      (summable_gapMolecule_smul hK_sub hK_closed hK_zero c).hasSum
  have hhas : HasSum (fun I : gapComponents K ↦ ‖c I‖) ‖c‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      lp.hasSum_norm (by simp : (0 : ℝ) < (1 : ENNReal).toReal) c
  have hlim2 : Tendsto (fun s : Finset (gapComponents K) ↦ ∑ I ∈ s, ‖c I‖)
      atTop (𝓝 ‖c‖) := hhas
  have heq : (fun s : Finset (gapComponents K) ↦
      ‖∑ I ∈ s, c I • gapMolecule hK_sub hK_closed hK_zero I‖) =
      fun s ↦ ∑ I ∈ s, ‖c I‖ :=
    funext fun s ↦ norm_finset_sum_gapMolecule hK_sub hK_closed hK_zero s c
  rw [heq] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- The $\ell^1(\mathcal{G}(K))$ coefficient vector assigning $|I|$ to each gap $I \subset (x, y)$
and $0$ otherwise, for $x \le y$ in $K$. -/
def gapIntervalCoeff {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_cnt : K.Countable)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) {x y : K} (hxy : x.1 ≤ y.1) :
    lp (fun _ : gapComponents K ↦ ℝ) 1 := by
  classical
  refine ⟨fun I ↦ if I.1 ⊆ Set.Ioo x.1 y.1 then gapLength I else 0, memℓp_gen ?_⟩
  have hsum := hasSum_gapLength_subset_Ioo hK_sub hK_cnt hK_closed hK_zero x.2 y.2 hxy
  refine hsum.summable.congr fun I ↦ ?_
  dsimp only
  simp only [ENNReal.toReal_one, Real.rpow_one]
  split_ifs
  · exact (Real.norm_of_nonneg (gapLength_pos hK_sub hK_closed hK_zero I).le).symm
  · simp

@[simp]
theorem gapIntervalCoeff_apply {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_cnt : K.Countable)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) {x y : K} (hxy : x.1 ≤ y.1)
    (I : gapComponents K) :
    gapIntervalCoeff hK_sub hK_cnt hK_closed hK_zero hxy I =
      (by classical exact if I.1 ⊆ Set.Ioo x.1 y.1 then gapLength I else 0) := by
  rfl

private theorem finset_sum_indicatorConstLp_disjoint {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) (s : Finset (gapComponents K))
    {x y : ℝ} (hsub : ∀ I ∈ s, I.1 ⊆ Set.Ioo x y) :
    ∃ (hs_meas : MeasurableSet (⋃ I ∈ s, I.1)) (hs_fin : volume (⋃ I ∈ s, I.1) ≠ ∞),
      (∑ I ∈ s, iocOneLp (gapLeft I) (gapRight I)) =
        indicatorConstLp 1 hs_meas hs_fin (1 : ℝ) ∧
      volume.real (⋃ I ∈ s, I.1) = ∑ I ∈ s, gapLength I := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by simp, by simp, ?_, by simp⟩
    simp only [Finset.sum_empty]
    have hemp : (⋃ I ∈ (∅ : Finset (gapComponents K)), I.1) = ∅ := by simp
    rw [indicatorConstLp_congr_set hemp (by simp) (by simp) MeasurableSet.empty (by simp),
      indicatorConstLp_empty]
  | @insert J t hJt ih =>
    obtain ⟨ht_meas, ht_fin, ht_eq, ht_vol⟩ := ih fun I hI ↦ hsub I (Finset.mem_insert_of_mem hI)
    obtain ⟨-, -, hJ_lt, hJ_eq⟩ := gapComponent_eq_Ioo hK_sub hK_closed hK_zero J
    have hJ_meas : MeasurableSet J.1 := hJ_eq ▸ measurableSet_Ioo
    have hJ_fin : volume J.1 ≠ ∞ := by rw [hJ_eq, Real.volume_Ioo]; simp
    have hdisj : Disjoint J.1 (⋃ I ∈ t, I.1) :=
      Set.disjoint_iUnion₂_right.mpr fun I hI ↦
        pairwise_disjoint_gapComponents fun hJI ↦ hJt (hJI ▸ hI)
    have hunion_eq : (⋃ I ∈ insert J t, I.1) = J.1 ∪ ⋃ I ∈ t, I.1 := by ext z; simp
    have hins_meas : MeasurableSet (⋃ I ∈ insert J t, I.1) :=
      hunion_eq ▸ hJ_meas.union ht_meas
    have hins_fin : volume (⋃ I ∈ insert J t, I.1) ≠ ∞ := by
      refine ne_top_of_le_ne_top (by simp [Real.volume_Ioo] : volume (Set.Ioo x y) ≠ ∞)
        (measure_mono ?_)
      exact Set.iUnion₂_subset hsub
    refine ⟨hins_meas, hins_fin, ?_, ?_⟩
    · rw [Finset.sum_insert hJt, ht_eq, ← iooOneLp_eq_iocOneLp hJ_lt]
      have hJ_ind := indicatorConstLp_congr_set hJ_eq.symm
        (measurableSet_Ioo (a := gapLeft J) (b := gapRight J)) (by simp [Real.volume_Ioo])
        hJ_meas hJ_fin
      rw [hJ_ind, ← indicatorConstLp_disjoint_union hJ_meas ht_meas hJ_fin ht_fin hdisj (1 : ℝ)]
      exact indicatorConstLp_congr_set hunion_eq.symm
        (hJ_meas.union ht_meas) (hunion_eq ▸ hins_fin) hins_meas hins_fin
    · rw [hunion_eq, measureReal_union hdisj ht_meas hJ_fin ht_fin, ht_vol,
        Finset.sum_insert hJt, hJ_eq, Real.volume_real_Ioo_of_le hJ_lt.le]
      rfl

/-- The real Lebesgue measure of any finite union of gaps in $(x, y)$ equals the sum of their
lengths. -/
theorem volume_real_biUnion_gapComponents {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) (s : Finset (gapComponents K))
    {x y : ℝ} (hsub : ∀ I ∈ s, I.1 ⊆ Set.Ioo x y) :
    volume.real (⋃ I ∈ s, I.1) = ∑ I ∈ s, gapLength I := by
  obtain ⟨_, _, _, hvol⟩ := finset_sum_indicatorConstLp_disjoint hK_sub hK_closed hK_zero s hsub
  exact hvol

/-- Exact molecular expansion of Dirac differences along $K$: for $x \le y$ in $K$,
$\delta_K(y) - \delta_K(x) = \sum_{I \subset (x, y)} |I| \mu_I$ (`lem:gap-FK`, `thm:gap-dalet`). -/
theorem gapSynthesisU_gapIntervalCoeff {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_cnt : K.Countable)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) {x y : K} (hxy : x.1 ≤ y.1) :
    gapSynthesisU hK_sub hK_closed hK_zero
      (gapIntervalCoeff hK_sub hK_cnt hK_closed hK_zero hxy) =
      LipschitzFree.dirac ⟨0, hK_zero⟩ y - LipschitzFree.dirac ⟨0, hK_zero⟩ x := by
  classical
  let Φ := freeSubsetToL1 hK_sub hK_zero
  refine Φ.injective ?_
  have hrhs : Φ (LipschitzFree.dirac ⟨0, hK_zero⟩ y - LipschitzFree.dirac ⟨0, hK_zero⟩ x) =
      iocOneLp x.1 y.1 := by
    rw [map_sub]
    have hy : Φ (LipschitzFree.dirac ⟨0, hK_zero⟩ y) = iocOneLp 0 y.1 :=
      LipschitzFree.lift_dirac _ y
    have hx : Φ (LipschitzFree.dirac ⟨0, hK_zero⟩ x) = iocOneLp 0 x.1 :=
      LipschitzFree.lift_dirac _ x
    rw [hy, hx, iocOneLp_sub_of_le (hK_sub x.2) hxy]
  rw [hrhs, gapSynthesisU_apply]
  have hΦ_tsum : Φ (∑' I : gapComponents K,
      gapIntervalCoeff hK_sub hK_cnt hK_closed hK_zero hxy I •
        gapMolecule hK_sub hK_closed hK_zero I) =
      ∑' I : gapComponents K,
        Φ (gapIntervalCoeff hK_sub hK_cnt hK_closed hK_zero hxy I •
          gapMolecule hK_sub hK_closed hK_zero I) := by
    let ΦL : LipschitzFree K ⟨0, hK_zero⟩ →L[ℝ] Lp ℝ 1 (volume : Measure ℝ) :=
      Φ.toContinuousLinearMap
    exact ΦL.map_tsum (summable_gapMolecule_smul hK_sub hK_closed hK_zero _)
  rw [hΦ_tsum]
  refine HasSum.tsum_eq ?_
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hlen_sum := hasSum_gapLength_subset_Ioo hK_sub hK_cnt hK_closed hK_zero x.2 y.2 hxy
  have hlen_tendsto : Tendsto
      (fun s : Finset (gapComponents K) ↦
        (y.1 - x.1) - ∑ I ∈ s, if I.1 ⊆ Set.Ioo x.1 y.1 then gapLength I else 0)
      (SummationFilter.unconditional (gapComponents K)).filter (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := y.1 - x.1)).sub hlen_sum
    rwa [sub_self] at hsub
  refine hlen_tendsto.congr fun s ↦ ?_
  let s' : Finset (gapComponents K) := s.filter fun I ↦ I.1 ⊆ Set.Ioo x.1 y.1
  have hsum_eq : (∑ I ∈ s, Φ (gapIntervalCoeff hK_sub hK_cnt hK_closed hK_zero hxy I •
      gapMolecule hK_sub hK_closed hK_zero I)) =
      ∑ I ∈ s', iocOneLp (gapLeft I) (gapRight I) := by
    have hterm : ∀ I : gapComponents K,
        Φ (gapIntervalCoeff hK_sub hK_cnt hK_closed hK_zero hxy I •
          gapMolecule hK_sub hK_closed hK_zero I) =
        if I.1 ⊆ Set.Ioo x.1 y.1 then iocOneLp (gapLeft I) (gapRight I) else 0 := fun I ↦ by
      rw [map_smul, freeSubsetToL1_gapMolecule hK_sub hK_closed hK_zero I, gapIntervalCoeff_apply]
      split_ifs with hI
      · rw [smul_smul, mul_inv_cancel₀ (gapLength_pos hK_sub hK_closed hK_zero I).ne', one_smul]
      · rw [zero_smul]
    simp only [hterm, s', Finset.sum_filter]
  obtain ⟨hs'_meas, hs'_fin, hs'_ind, hs'_vol⟩ :=
    finset_sum_indicatorConstLp_disjoint hK_sub hK_closed hK_zero s'
      fun I hI ↦ (Finset.mem_filter.mp hI).2
  have hsub_ioc : (⋃ I ∈ s', I.1) ⊆ Set.Ioc x.1 y.1 :=
    Set.iUnion₂_subset fun I hI ↦ ((Finset.mem_filter.mp hI).2).trans Set.Ioo_subset_Ioc_self
  have hdiff_meas : MeasurableSet (Set.Ioc x.1 y.1 \ ⋃ I ∈ s', I.1) :=
    measurableSet_Ioc.diff hs'_meas
  have hdiff_fin : volume (Set.Ioc x.1 y.1 \ ⋃ I ∈ s', I.1) ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono Set.sdiff_subset)
  have hdisj_diff : Disjoint (⋃ I ∈ s', I.1) (Set.Ioc x.1 y.1 \ ⋃ I ∈ s', I.1) :=
    disjoint_sdiff_self_right
  have hunion_diff : (⋃ I ∈ s', I.1) ∪ (Set.Ioc x.1 y.1 \ ⋃ I ∈ s', I.1) = Set.Ioc x.1 y.1 :=
    Set.union_sdiff_cancel hsub_ioc
  have hsplit := indicatorConstLp_disjoint_union (μ := (volume : Measure ℝ)) (p := 1)
    hs'_meas hdiff_meas hs'_fin hdiff_fin hdisj_diff (1 : ℝ)
  have hlhs_ioc := indicatorConstLp_congr_set hunion_diff
    (hs'_meas.union hdiff_meas) (by rw [hunion_diff]; simp [Real.volume_Ioc])
    (measurableSet_Ioc (a := x.1) (b := y.1)) (by simp [Real.volume_Ioc])
  rw [hlhs_ioc] at hsplit
  have hsub_ind : iocOneLp x.1 y.1 - indicatorConstLp 1 hs'_meas hs'_fin (1 : ℝ) =
      indicatorConstLp 1 hdiff_meas hdiff_fin (1 : ℝ) := by
    dsimp only [iocOneLp]
    exact sub_eq_of_eq_add' hsplit
  have hvol_diff : volume.real (Set.Ioc x.1 y.1 \ ⋃ I ∈ s', I.1) =
      (y.1 - x.1) - ∑ I ∈ s', gapLength I := by
    have hvol_add := measureReal_union hdisj_diff hdiff_meas hs'_fin hdiff_fin
    rw [hunion_diff, Real.volume_real_Ioc_of_le hxy, hs'_vol] at hvol_add
    linarith
  rw [hsum_eq, hs'_ind, ← norm_neg, neg_sub, hsub_ind,
    norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, norm_one, one_mul,
    ENNReal.toReal_one, div_one, Real.rpow_one, hvol_diff]
  simp only [s', Finset.sum_filter]

/-- **Gap decomposition of the Lipschitz-free space** (`lem:gap-FK`, part 1): for any countable
closed subset $K \subset [0, \infty)$ containing $0$, the synthesis map $U : \ell^1(\mathcal{G}(K))
\to \mathcal{F}(K)$ is a surjective linear isometry. -/
def gapSynthesisEquiv {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_cnt : K.Countable)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    lp (fun _ : gapComponents K ↦ ℝ) 1 ≃ₗᵢ[ℝ] LipschitzFree K ⟨0, hK_zero⟩ := by
  let Uli : lp (fun _ : gapComponents K ↦ ℝ) 1 →ₗᵢ[ℝ] LipschitzFree K ⟨0, hK_zero⟩ :=
    { toLinearMap := (gapSynthesisU hK_sub hK_closed hK_zero).toLinearMap
      norm_map' := norm_gapSynthesisU hK_sub hK_closed hK_zero }
  refine LinearIsometryEquiv.ofSurjective Uli ?_
  have hclosed : IsClosed (Set.range Uli) :=
    Uli.isometry.isUniformInducing.isComplete_range.isClosed
  have hdirac_sub : Set.range (LipschitzFree.dirac (⟨0, hK_zero⟩ : K)) ⊆ Set.range Uli := by
    rintro _ ⟨y, rfl⟩
    have hy0 : (⟨0, hK_zero⟩ : K).1 ≤ y.1 := hK_sub y.2
    refine ⟨gapIntervalCoeff hK_sub hK_cnt hK_closed hK_zero hy0, ?_⟩
    simpa [Uli] using gapSynthesisU_gapIntervalCoeff hK_sub hK_cnt hK_closed hK_zero hy0
  have hspan_sub : (Submodule.span ℝ (Set.range (LipschitzFree.dirac (⟨0, hK_zero⟩ : K))) :
      Set (LipschitzFree K ⟨0, hK_zero⟩)) ⊆ Set.range Uli :=
    (LinearMap.range Uli.toLinearMap).span_le.mpr hdirac_sub
  intro μ
  have hmem : μ ∈ closure (Set.range Uli) := by
    refine closure_mono hspan_sub ?_
    rw [(LipschitzFree.dense_span_range_dirac (⟨0, hK_zero⟩ : K)).closure_eq]
    trivial
  rwa [hclosed.closure_eq] at hmem

@[simp]
theorem gapSynthesisEquiv_apply {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_cnt : K.Countable)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (c : lp (fun _ : gapComponents K ↦ ℝ) 1) :
    gapSynthesisEquiv hK_sub hK_cnt hK_closed hK_zero c =
      gapSynthesisU hK_sub hK_closed hK_zero c := by
  rfl

/-- **Gap-slope formula for the Lipschitz norm** (`lem:gap-FK`, part 2): for an infinite countable
closed subset $K \subset [0, \infty)$ containing $0$,
$\|f\|_{\mathrm{Lip}} = \sup_{I \in \mathcal{G}(K)} |\Delta_I f|$ for every
$f \in \mathrm{Lip}_0(K)$. -/
theorem norm_eq_ciSup_abs_gapSlope {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) :
    ‖f‖ = ⨆ I : gapComponents K, |gapSlope hK_sub hK_closed hK_zero I f| := by
  obtain ⟨e⟩ := nonempty_equiv_gapComponents hK_sub hK_inf hK_cnt hK_closed hK_zero
  have : Nonempty (gapComponents K) := ⟨e 0⟩
  have hle_each : ∀ I : gapComponents K, |gapSlope hK_sub hK_closed hK_zero I f| ≤ ‖f‖ :=
    fun I ↦ by
      rw [← coe_gapMolecule_apply]
      calc |((gapMolecule hK_sub hK_closed hK_zero I : LipschitzFree K ⟨0, hK_zero⟩) :
              StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)) f|
          ≤ ‖gapMolecule hK_sub hK_closed hK_zero I‖ * ‖f‖ := by
            simpa [Real.norm_eq_abs] using
              ((gapMolecule hK_sub hK_closed hK_zero I : LipschitzFree K ⟨0, hK_zero⟩) :
                StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)).le_opNorm f
        _ = ‖f‖ := by rw [norm_gapMolecule_eq_one hK_sub hK_closed hK_zero I, one_mul]
  have hbdd : BddAbove (Set.range fun I : gapComponents K ↦
      |gapSlope hK_sub hK_closed hK_zero I f|) := by
    refine ⟨‖f‖, ?_⟩
    rintro _ ⟨I, rfl⟩
    exact hle_each I
  refine le_antisymm ?_ (ciSup_le hle_each)
  set C : ℝ := ⨆ I : gapComponents K, |gapSlope hK_sub hK_closed hK_zero I f|
  have hC_nonneg : 0 ≤ C := (abs_nonneg _).trans (le_ciSup hbdd (e 0))
  let ψ : StrongDual ℝ (LipschitzFree K ⟨0, hK_zero⟩) :=
    (LipschitzFree.dualEquiv K ⟨0, hK_zero⟩).symm f
  let U := gapSynthesisEquiv hK_sub hK_cnt hK_closed hK_zero
  have hnorm_eq : ‖f‖ = ‖ψ.comp U.toContinuousLinearEquiv.toContinuousLinearMap‖ := by
    refine le_antisymm ?_ ?_
    · rw [← (LipschitzFree.dualEquiv K ⟨0, hK_zero⟩).symm.norm_map f]
      refine ContinuousLinearMap.opNorm_le_bound ψ (norm_nonneg _) fun μ ↦ ?_
      have hμ : ψ μ = (ψ.comp U.toContinuousLinearEquiv.toContinuousLinearMap) (U.symm μ) := by
        simp
      rw [hμ]
      calc ‖(ψ.comp U.toContinuousLinearEquiv.toContinuousLinearMap) (U.symm μ)‖
          ≤ ‖ψ.comp U.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖U.symm μ‖ :=
            (ψ.comp _).le_opNorm _
        _ = ‖ψ.comp U.toContinuousLinearEquiv.toContinuousLinearMap‖ * ‖μ‖ := by
            rw [U.symm.norm_map]
    · have hU_le : ‖U.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
          rw [one_mul]; exact (U.norm_map c).le
      calc ‖ψ.comp U.toContinuousLinearEquiv.toContinuousLinearMap‖
          ≤ ‖ψ‖ * ‖U.toContinuousLinearEquiv.toContinuousLinearMap‖ := ψ.opNorm_comp_le _
        _ ≤ ‖ψ‖ * 1 := mul_le_mul_of_nonneg_left hU_le (norm_nonneg ψ)
        _ = ‖f‖ := by rw [mul_one]; exact (LipschitzFree.dualEquiv K ⟨0, hK_zero⟩).symm.norm_map f
  rw [hnorm_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nonneg fun c ↦ ?_
  have heval : (ψ.comp U.toContinuousLinearEquiv.toContinuousLinearMap) c =
      ∑' I : gapComponents K, c I * gapSlope hK_sub hK_closed hK_zero I f := by
    change (LipschitzFree.dualEquiv K ⟨0, hK_zero⟩).symm f (U c) = _
    rw [LipschitzFree.dualEquiv_symm_eq_eval, gapSynthesisEquiv_apply, coe_gapSynthesisU_apply]
  rw [heval, Real.norm_eq_abs]
  have hc := summable_norm_lpOne_gaps c
  have hterm : ∀ I : gapComponents K,
      ‖c I * gapSlope hK_sub hK_closed hK_zero I f‖ ≤ ‖c I‖ * C := fun I ↦ by
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (c I)]
    exact mul_le_mul_of_nonneg_left (le_ciSup hbdd I) (norm_nonneg _)
  have hsum_prod : Summable (fun I : gapComponents K ↦
      ‖c I * gapSlope hK_sub hK_closed hK_zero I f‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hc.mul_right C)
  calc |∑' I : gapComponents K, c I * gapSlope hK_sub hK_closed hK_zero I f|
      ≤ ∑' I : gapComponents K, ‖c I * gapSlope hK_sub hK_closed hK_zero I f‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_prod
    _ ≤ ∑' I : gapComponents K, ‖c I‖ * C := hsum_prod.tsum_le_tsum hterm (hc.mul_right C)
    _ = (∑' I : gapComponents K, ‖c I‖) * C := tsum_mul_right
    _ = C * ‖c‖ := by rw [← norm_lpOne_gaps_eq_tsum c, mul_comm]

private def gapCoordGammaFun {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_closed : IsClosed K)
    (hK_zero : (0 : ℝ) ∈ K) (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) :
    lp (fun _ : gapComponents K ↦ ℝ) ⊤ :=
  ⟨fun I ↦ gapSlope hK_sub hK_closed hK_zero I f, memℓp_infty ⟨‖f‖, by
    rintro _ ⟨I, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, ← coe_gapMolecule_apply]
    calc |((gapMolecule hK_sub hK_closed hK_zero I : LipschitzFree K ⟨0, hK_zero⟩) :
            StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)) f|
        ≤ ‖gapMolecule hK_sub hK_closed hK_zero I‖ * ‖f‖ := by
          simpa [Real.norm_eq_abs] using
            ((gapMolecule hK_sub hK_closed hK_zero I : LipschitzFree K ⟨0, hK_zero⟩) :
              StrongDual ℝ (LipZeroMap K ⟨0, hK_zero⟩ ℝ)).le_opNorm f
      _ = ‖f‖ := by rw [norm_gapMolecule_eq_one hK_sub hK_closed hK_zero I, one_mul]⟩⟩

@[simp]
private theorem gapCoordGammaFun_apply {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0)
    (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) (I : gapComponents K) :
    gapCoordGammaFun hK_sub hK_closed hK_zero f I =
      gapSlope hK_sub hK_closed hK_zero I f :=
  rfl

private def gapCoordGammaLI {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    LipZeroMap K ⟨0, hK_zero⟩ ℝ →ₗᵢ[ℝ] lp (fun _ : gapComponents K ↦ ℝ) ⊤ where
  toFun := gapCoordGammaFun hK_sub hK_closed hK_zero
  map_add' f g := by
    ext I
    rw [lp.coeFn_add, Pi.add_apply, gapCoordGammaFun_apply, gapCoordGammaFun_apply,
      gapCoordGammaFun_apply]
    exact gapSlope_add hK_sub hK_closed hK_zero I f g
  map_smul' r f := by
    ext I
    rw [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, gapCoordGammaFun_apply,
      gapCoordGammaFun_apply]
    exact gapSlope_smul hK_sub hK_closed hK_zero I r f
  norm_map' f := by
    obtain ⟨e⟩ := nonempty_equiv_gapComponents hK_sub hK_inf hK_cnt hK_closed hK_zero
    have : Nonempty (gapComponents K) := ⟨e 0⟩
    rw [lp.norm_eq_ciSup, norm_eq_ciSup_abs_gapSlope hK_sub hK_inf hK_cnt hK_closed hK_zero f]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, gapCoordGammaFun_apply, Real.norm_eq_abs]

/-- Canonical linear isometric isomorphism
$\Gamma : \mathrm{Lip}_0(K) \simeq_{\mathrm{li}}[\mathbb{R}] \ell^\infty(\mathcal{G}(K))$ sending
$f \mapsto (\Delta_I f)_{I \in \mathcal{G}(K)}$. -/
def gapCoordGamma {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K) :
    LipZeroMap K ⟨0, hK_zero⟩ ℝ ≃ₗᵢ[ℝ] lp (fun _ : gapComponents K ↦ ℝ) ⊤ := by
  refine LinearIsometryEquiv.ofSurjective
    (gapCoordGammaLI hK_sub hK_inf hK_cnt hK_closed hK_zero) fun α ↦ ?_
  let φ : StrongDual ℝ (lp (fun _ : gapComponents K ↦ ℝ) 1) :=
    LinearMap.mkContinuous
      { toFun := fun c ↦ ∑' I : gapComponents K, c I * α I
        map_add' := fun c d ↦ by
          have hc : Summable (fun I : gapComponents K ↦ c I * α I) :=
            Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun I ↦ by
                rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (c I), ← Real.norm_eq_abs (α I)]
                exact mul_le_mul_of_nonneg_left
                  (lp.norm_apply_le_norm ENNReal.top_ne_zero α I) (norm_nonneg _))
              ((summable_norm_lpOne_gaps c).mul_right ‖α‖))
          have hd : Summable (fun I : gapComponents K ↦ d I * α I) :=
            Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun I ↦ by
                rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (d I), ← Real.norm_eq_abs (α I)]
                exact mul_le_mul_of_nonneg_left
                  (lp.norm_apply_le_norm ENNReal.top_ne_zero α I) (norm_nonneg _))
              ((summable_norm_lpOne_gaps d).mul_right ‖α‖))
          have h : (fun I : gapComponents K ↦ (c + d) I * α I) =
              fun I ↦ c I * α I + d I * α I := by
            ext I; rw [lp.coeFn_add, Pi.add_apply, add_mul]
          rw [h, hc.tsum_add hd]
        map_smul' := fun r c ↦ by
          have hc : Summable (fun I : gapComponents K ↦ c I * α I) :=
            Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun I ↦ by
                rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (c I), ← Real.norm_eq_abs (α I)]
                exact mul_le_mul_of_nonneg_left
                  (lp.norm_apply_le_norm ENNReal.top_ne_zero α I) (norm_nonneg _))
              ((summable_norm_lpOne_gaps c).mul_right ‖α‖))
          have h : (fun I : gapComponents K ↦ (r • c) I * α I) = fun I ↦ r * (c I * α I) := by
            ext I; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [h, hc.tsum_mul_left]; rfl }
      ‖α‖
      (fun c ↦ by
        have hc := summable_norm_lpOne_gaps c
        have hterm : ∀ I : gapComponents K, ‖c I * α I‖ ≤ ‖c I‖ * ‖α‖ := fun I ↦ by
          rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (c I), ← Real.norm_eq_abs (α I)]
          exact mul_le_mul_of_nonneg_left
            (lp.norm_apply_le_norm ENNReal.top_ne_zero α I) (norm_nonneg _)
        have hsum : Summable (fun I : gapComponents K ↦ ‖c I * α I‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hc.mul_right ‖α‖)
        calc ‖∑' I : gapComponents K, c I * α I‖
            ≤ ∑' I : gapComponents K, ‖c I * α I‖ := norm_tsum_le_tsum_norm hsum
          _ ≤ ∑' I : gapComponents K, ‖c I‖ * ‖α‖ := hsum.tsum_le_tsum hterm (hc.mul_right ‖α‖)
          _ = (∑' I : gapComponents K, ‖c I‖) * ‖α‖ := tsum_mul_right
          _ = ‖α‖ * ‖c‖ := by rw [← norm_lpOne_gaps_eq_tsum c, mul_comm])
  let U := gapSynthesisEquiv hK_sub hK_cnt hK_closed hK_zero
  let ψ : StrongDual ℝ (LipschitzFree K ⟨0, hK_zero⟩) :=
    φ.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f : LipZeroMap K ⟨0, hK_zero⟩ ℝ := LipschitzFree.dualEquiv K ⟨0, hK_zero⟩ ψ
  refine ⟨f, ?_⟩
  ext I
  change gapSlope hK_sub hK_closed hK_zero I f = α I
  rw [← coe_gapMolecule_apply, ← LipschitzFree.dualEquiv_symm_eq_eval]
  have hψ : (LipschitzFree.dualEquiv K ⟨0, hK_zero⟩).symm f = ψ :=
    (LipschitzFree.dualEquiv K ⟨0, hK_zero⟩).symm_apply_apply ψ
  rw [hψ]
  have hU_single : U (lp.single 1 I 1) = gapMolecule hK_sub hK_closed hK_zero I := by
    rw [gapSynthesisEquiv_apply, gapSynthesisU_apply, tsum_eq_single I]
    · rw [lp.single_apply_self, one_smul]
    · intro J hJI
      rw [lp.single_apply_ne (E := fun _ : gapComponents K ↦ ℝ) 1 I 1 hJI, zero_smul]
  have hsymm_mol : U.symm (gapMolecule hK_sub hK_closed hK_zero I) = lp.single 1 I 1 :=
    U.symm_apply_eq.mpr hU_single.symm
  change φ (U.symm (gapMolecule hK_sub hK_closed hK_zero I)) = α I
  rw [hsymm_mol]
  change (∑' J : gapComponents K, (lp.single (E := fun _ : gapComponents K ↦ ℝ) 1 I 1) J * α J) =
    α I
  rw [tsum_eq_single I]
  · rw [lp.single_apply_self, one_mul]
  · intro J hJI
    rw [lp.single_apply_ne (E := fun _ : gapComponents K ↦ ℝ) 1 I 1 hJI, zero_mul]

@[simp]
theorem gapCoordGamma_apply {K : Set ℝ} (hK_sub : K ⊆ Set.Ici 0) (hK_inf : K.Infinite)
    (hK_cnt : K.Countable) (hK_closed : IsClosed K) (hK_zero : (0 : ℝ) ∈ K)
    (f : LipZeroMap K ⟨0, hK_zero⟩ ℝ) (I : gapComponents K) :
    gapCoordGamma hK_sub hK_inf hK_cnt hK_closed hK_zero f I =
      gapSlope hK_sub hK_closed hK_zero I f := by
  rfl

end GapDecomposition

end Papers.arxiv_2606_22577
