module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiwo O. Sangodapo, "Convexity of Picture
   Fuzzy Multisets", arXiv:2603.22383 (v1), https://arxiv.org/abs/2603.22383. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ManyValued.FuzzySet
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2603_22383.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators

/-!
# Convexity of Picture Fuzzy Sets

Convexity theory for fuzzy sets and picture fuzzy sets (`PictureFuzzy.PFS`) over real modules:
`IsConvexFuzzyUnit`, `isConvexFuzzyUnit_iff_isConvexFuzzySet`,
`isConvexFuzzyUnit_iff_forall_convex_cut`, `IsConvexPFS`, `pfsDegreeComb`, `IsConvexPFSFin`,
`isConvexPFS_iff_forall_convex_cut`, `IsConvexPFS.inter`, `isConvexPFS_pfsIInf`,
`isConvexPFS_iff_fin`, `IsConvexPFS.fin_indexed`, `isConvexPFS_iff_fin_family`, `pfsCombPos`,
`pfsCombNeutral`, `pfsCombNeg`, `IsPFSEnvelopeAdmissible`, `pfsCombEnvelope`, `pfsConvexHull`,
`isConvexPFS_pfsCombEnvelope`, `pfsConvexHull_eq_combEnvelope_of_admissible`,
`isConvexPFS_combEnvelope_eq_self`, `isConvexPFS_pfsConvexHull_eq_combEnvelope`, and witnesses.
-/

public section

namespace Papers.arxiv_2603_22383

open unitInterval PictureFuzzy

section FuzzyConvexityBridge

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A unit-interval fuzzy set `μ : E → I` is convex iff
`μ (λ • x + (1 - λ) • y) ≥ min (μ x) (μ y)` for all `x, y : E` and `λ : I`. -/
def IsConvexFuzzyUnit (μ : E → I) : Prop :=
  ∀ x y : E, ∀ lam : I, μ x ⊓ μ y ≤ μ ((lam : ℝ) • x + (1 - (lam : ℝ)) • y)

/-- Pointwise characterization of `IsConvexFuzzyUnit`. -/
@[simp, grind =]
lemma isConvexFuzzyUnit_iff {μ : E → I} :
    IsConvexFuzzyUnit μ ↔
      ∀ x y : E, ∀ lam : I, μ x ⊓ μ y ≤ μ ((lam : ℝ) • x + (1 - (lam : ℝ)) • y) := Iff.rfl

/-- Equivalence between `IsConvexFuzzyUnit μ` and `FuzzySet.IsConvexFuzzySet` on `Set.univ`. -/
theorem isConvexFuzzyUnit_iff_isConvexFuzzySet {μ : E → I} :
    IsConvexFuzzyUnit μ ↔ FuzzySet.IsConvexFuzzySet (fun x ↦ (μ x : ℝ)) Set.univ := by
  rw [isConvexFuzzyUnit_iff, FuzzySet.isConvexFuzzySet_iff]
  exact ⟨fun h x _ y _ t ht0 ht1 ↦ h x y ⟨t, ht0, ht1⟩,
    fun h x y lam ↦ h (Set.mem_univ x) (Set.mem_univ y) lam.2.1 lam.2.2⟩

/-- A unit-interval fuzzy set `μ` is convex iff every `a`-cut `{x : E | a ≤ μ x}` is convex. -/
theorem isConvexFuzzyUnit_iff_forall_convex_cut {μ : E → I} :
    IsConvexFuzzyUnit μ ↔ ∀ a : I, Convex ℝ {x : E | a ≤ μ x} := by
  rw [isConvexFuzzyUnit_iff_isConvexFuzzySet,
    FuzzySet.isConvexFuzzySet_iff_forall_convex_superlevel convex_univ]
  refine ⟨fun h a ↦ by simpa [Set.mem_univ, true_and] using h (a : ℝ), fun h a ↦ ?_⟩
  by_cases ha0 : a ≤ 0
  · rw [show {z : E | z ∈ (Set.univ : Set E) ∧ a ≤ (μ z : ℝ)} = Set.univ by
      ext z; simp [ha0.trans (unitInterval.nonneg (μ z))]]; exact convex_univ
  · by_cases ha1 : 1 < a
    · rw [show {z : E | z ∈ (Set.univ : Set E) ∧ a ≤ (μ z : ℝ)} = ∅ by
        ext z; simp [(unitInterval.le_one (μ z)).trans_lt ha1]]; exact convex_empty
    · have ha_mem : a ∈ I := ⟨le_of_not_ge ha0, le_of_not_gt ha1⟩
      rw [show {z : E | z ∈ (Set.univ : Set E) ∧ a ≤ (μ z : ℝ)} =
          {x : E | (⟨a, ha_mem⟩ : I) ≤ μ x} by ext z; exact and_iff_right (Set.mem_univ z)]
      exact h ⟨a, ha_mem⟩

end FuzzyConvexityBridge

section ConvexPFS

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A picture fuzzy set `A` on a real module `E` is convex (PCFS) if for all `x, y : E` and
`λ ∈ [0, 1]`, `A.pos ((1 - λ) • x + λ • y) ≥ A.pos x ⊓ A.pos y`,
`A.neu ((1 - λ) • x + λ • y) ≥ A.neu x ⊓ A.neu y`, and
`A.neg ((1 - λ) • x + λ • y) ≤ A.neg x ⊔ A.neg y`. -/
def IsConvexPFS (A : PFS E) : Prop :=
  ∀ x y : E, ∀ lam : I,
    A.pos x ⊓ A.pos y ≤ A.pos ((1 - (lam : ℝ)) • x + (lam : ℝ) • y) ∧
    A.neu x ⊓ A.neu y ≤ A.neu ((1 - (lam : ℝ)) • x + (lam : ℝ) • y) ∧
    A.neg ((1 - (lam : ℝ)) • x + (lam : ℝ) • y) ≤ A.neg x ⊔ A.neg y

/-- Pointwise characterization of `IsConvexPFS`. -/
@[simp, grind =]
lemma isConvexPFS_iff {A : PFS E} :
    IsConvexPFS A ↔
      ∀ x y : E, ∀ lam : I,
        A.pos x ⊓ A.pos y ≤ A.pos ((1 - (lam : ℝ)) • x + (lam : ℝ) • y) ∧
        A.neu x ⊓ A.neu y ≤ A.neu ((1 - (lam : ℝ)) • x + (lam : ℝ) • y) ∧
        A.neg ((1 - (lam : ℝ)) • x + (lam : ℝ) • y) ≤ A.neg x ⊔ A.neg y := Iff.rfl

private lemma min_one_sub_le_one_sub_iff {a b c : ℝ} :
    min (1 - a) (1 - b) ≤ 1 - c ↔ c ≤ max a b := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, min_eq_right (by linarith)]; constructor <;> intro h <;> linarith
  · rw [max_eq_left hab, min_eq_left (by linarith)]; constructor <;> intro h <;> linarith

/-- Componentwise equivalence between `IsConvexPFS` and `FuzzySet.IsConvexFuzzySet` for
`A.pos`, `A.neu`, and `1 - A.neg`. -/
theorem isConvexPFS_iff_fuzzy {A : PFS E} :
    IsConvexPFS A ↔
      FuzzySet.IsConvexFuzzySet A.pos Set.univ ∧
      FuzzySet.IsConvexFuzzySet A.neu Set.univ ∧
      FuzzySet.IsConvexFuzzySet (fun x ↦ 1 - A.neg x) Set.univ := by
  rw [isConvexPFS_iff, FuzzySet.isConvexFuzzySet_iff, FuzzySet.isConvexFuzzySet_iff,
    FuzzySet.isConvexFuzzySet_iff]
  refine ⟨fun h ↦ ⟨fun x _ y _ t ht0 ht1 ↦ ?_, fun x _ y _ t ht0 ht1 ↦ ?_,
      fun x _ y _ t ht0 ht1 ↦ ?_⟩, fun ⟨hpos, hneu, hneg⟩ x y lam ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa [sub_sub_cancel] using (h x y ⟨1 - t, sub_nonneg.mpr ht1, sub_le_self 1 ht0⟩).1
  · simpa [sub_sub_cancel] using (h x y ⟨1 - t, sub_nonneg.mpr ht1, sub_le_self 1 ht0⟩).2.1
  · exact min_one_sub_le_one_sub_iff.mpr (by
      simpa [sub_sub_cancel] using (h x y ⟨1 - t, sub_nonneg.mpr ht1, sub_le_self 1 ht0⟩).2.2)
  · simpa [sub_sub_cancel] using hpos (Set.mem_univ x) (Set.mem_univ y)
      (unitInterval.one_sub_nonneg lam) (unitInterval.one_sub_le_one lam)
  · simpa [sub_sub_cancel] using hneu (Set.mem_univ x) (Set.mem_univ y)
      (unitInterval.one_sub_nonneg lam) (unitInterval.one_sub_le_one lam)
  · exact min_one_sub_le_one_sub_iff.mp (by
      simpa [sub_sub_cancel] using hneg (Set.mem_univ x) (Set.mem_univ y)
        (unitInterval.one_sub_nonneg lam) (unitInterval.one_sub_le_one lam))

/-- Weighted degree-triple combination for finitely many points `pts i` (`i ∈ t`) in `X` and
triple weights `(wPos i, wNeut i, wNeg i)` whose total sum over `t` is `1`. -/
noncomputable def pfsDegreeComb {X ι : Type*} (A : PFS X) (t : Finset ι)
    (pts : ι → X) (wPos wNeut wNeg : ι → I)
    (hsum : ∑ i ∈ t, ((wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ)) = 1) :
    {p : I × I × I // (p.1 : ℝ) + (p.2.1 : ℝ) + (p.2.2 : ℝ) ≤ 1} :=
  let sPos : ℝ := ∑ i ∈ t, (wPos i : ℝ) * A.pos (pts i)
  let sNeut : ℝ := ∑ i ∈ t, (wNeut i : ℝ) * A.neu (pts i)
  let sNeg : ℝ := ∑ i ∈ t, (wNeg i : ℝ) * A.neg (pts i)
  have hPos_nn : 0 ≤ sPos := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (wPos _).2.1 (A.pos_nonneg _)
  have hNeut_nn : 0 ≤ sNeut := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (wNeut _).2.1 (A.neu_nonneg _)
  have hNeg_nn : 0 ≤ sNeg := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (wNeg _).2.1 (A.neg_nonneg _)
  have hTotal : sPos + sNeut + sNeg ≤ 1 := by
    rw [show sPos + sNeut + sNeg = ∑ i ∈ t, ((wPos i : ℝ) * A.pos (pts i) +
        (wNeut i : ℝ) * A.neu (pts i) + (wNeg i : ℝ) * A.neg (pts i)) by
      simp only [sPos, sNeut, sNeg, Finset.sum_add_distrib], ← hsum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [(wPos i).2.1, (wNeut i).2.1, (wNeg i).2.1,
      A.pos_le_one (pts i), A.neu_le_one (pts i), A.neg_le_one (pts i)]
  ⟨(⟨sPos, hPos_nn, by linarith⟩, ⟨sNeut, hNeut_nn, by linarith⟩, ⟨sNeg, hNeg_nn, by linarith⟩),
    hTotal⟩

/-- Positive membership component of `pfsDegreeComb`. -/
@[simp, grind =]
lemma pfsDegreeComb_pos {X ι : Type*} (A : PFS X) (t : Finset ι) (pts : ι → X)
    (wPos wNeut wNeg : ι → I) (hsum : ∑ i ∈ t, ((wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ)) = 1) :
    ((pfsDegreeComb A t pts wPos wNeut wNeg hsum).1.1 : ℝ) =
      ∑ i ∈ t, (wPos i : ℝ) * A.pos (pts i) := by simp only [pfsDegreeComb]

/-- Neutral membership component of `pfsDegreeComb`. -/
@[simp, grind =]
lemma pfsDegreeComb_neu {X ι : Type*} (A : PFS X) (t : Finset ι) (pts : ι → X)
    (wPos wNeut wNeg : ι → I) (hsum : ∑ i ∈ t, ((wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ)) = 1) :
    ((pfsDegreeComb A t pts wPos wNeut wNeg hsum).1.2.1 : ℝ) =
      ∑ i ∈ t, (wNeut i : ℝ) * A.neu (pts i) := by simp only [pfsDegreeComb]

/-- Negative membership component of `pfsDegreeComb`. -/
@[simp, grind =]
lemma pfsDegreeComb_neg {X ι : Type*} (A : PFS X) (t : Finset ι) (pts : ι → X)
    (wPos wNeut wNeg : ι → I) (hsum : ∑ i ∈ t, ((wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ)) = 1) :
    ((pfsDegreeComb A t pts wPos wNeut wNeg hsum).1.2.2 : ℝ) =
      ∑ i ∈ t, (wNeg i : ℝ) * A.neg (pts i) := by simp only [pfsDegreeComb]

/-- Each triple weight sum `wPos i + wNeut i + wNeg i` (`i ∈ t`) in a normalized triple-weight
family lies in `[0, 1]`. -/
lemma pfsDegreeComb_weight_mem_Icc {ι : Type*} (t : Finset ι) (wPos wNeut wNeg : ι → I)
    (hsum : ∑ i ∈ t, ((wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ)) = 1)
    {i : ι} (hi : i ∈ t) :
    (wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hnn : ∀ j, 0 ≤ (wPos j : ℝ) + (wNeut j : ℝ) + (wNeg j : ℝ) := fun j ↦
    add_nonneg (add_nonneg (unitInterval.nonneg _) (unitInterval.nonneg _)) (unitInterval.nonneg _)
  exact ⟨hnn i, (Finset.single_le_sum (fun j _ ↦ hnn j) hi).trans_eq hsum⟩

/-- Finite convex-combination convexity condition for a picture fuzzy set `A`. -/
def IsConvexPFSFin (A : PFS E) : Prop :=
  ∀ (t : Finset E) (ht : t.Nonempty) (w : E → I), ∑ x ∈ t, (w x : ℝ) = 1 →
    t.inf' ht A.pos ≤ A.pos (∑ x ∈ t, (w x : ℝ) • x) ∧
    t.inf' ht A.neu ≤ A.neu (∑ x ∈ t, (w x : ℝ) • x) ∧
    A.neg (∑ x ∈ t, (w x : ℝ) • x) ≤ t.sup' ht A.neg

/-- Characterization of `IsConvexPFSFin`. -/
@[simp, grind =]
lemma isConvexPFSFin_iff {A : PFS E} :
    IsConvexPFSFin A ↔
      ∀ (t : Finset E) (ht : t.Nonempty) (w : E → I), ∑ x ∈ t, (w x : ℝ) = 1 →
        t.inf' ht A.pos ≤ A.pos (∑ x ∈ t, (w x : ℝ) • x) ∧
        t.inf' ht A.neu ≤ A.neu (∑ x ∈ t, (w x : ℝ) • x) ∧
        A.neg (∑ x ∈ t, (w x : ℝ) • x) ≤ t.sup' ht A.neg := Iff.rfl

/-- A PFS `A` is convex iff all its admissible `(r, s, t)`-cuts `A.cutSet r s t` are convex. -/
theorem isConvexPFS_iff_forall_convex_cut {A : PFS E} :
    IsConvexPFS A ↔
      ∀ r s t : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t → r + s + t ≤ 1 → Convex ℝ (A.cutSet r s t) := by
  constructor
  · intro hA r s t _ _ _ _ x hx y hy a b ha hb hab
    rw [PFS.mem_cutSet] at hx hy ⊢; rw [show b = 1 - a by linarith]
    have hc := hA x y ⟨1 - a, by linarith, by linarith⟩
    rw [show (1 - (1 - a)) • x + (1 - a) • y = a • x + (1 - a) • y by simp] at hc
    exact ⟨(le_inf hx.1 hy.1).trans hc.1, (le_inf hx.2.1 hy.2.1).trans hc.2.1,
      hc.2.2.trans (sup_le hx.2.2 hy.2.2)⟩
  · intro h x y lam
    exact PFS.mem_cutSet.mp (h _ _ _ (le_inf (A.pos_nonneg x) (A.pos_nonneg y))
      (le_inf (A.neu_nonneg x) (A.neu_nonneg y)) (le_sup_of_le_left (A.neg_nonneg x))
      (min_add_min_add_max_le_one (A.pos_add_neu_add_neg_le_one x)
        (A.pos_add_neu_add_neg_le_one y))
      (PFS.mem_cutSet.mpr ⟨inf_le_left, inf_le_left, le_sup_left⟩)
      (PFS.mem_cutSet.mpr ⟨inf_le_right, inf_le_right, le_sup_right⟩)
      (unitInterval.one_sub_nonneg lam) lam.2.1 (by ring))

/-- The binary intersection `A.inter B` of two convex picture fuzzy sets is convex. -/
theorem IsConvexPFS.inter {A B : PFS E} (hA : IsConvexPFS A) (hB : IsConvexPFS B) :
    IsConvexPFS (A.inter B) := by
  intro x y lam
  rcases hA x y lam with ⟨hA1, hA2, hA3⟩; rcases hB x y lam with ⟨hB1, hB2, hB3⟩
  simp only [PFS.pos_inter, PFS.neu_inter, PFS.neg_inter]
  exact ⟨le_inf ((inf_le_inf inf_le_left inf_le_left).trans hA1)
      ((inf_le_inf inf_le_right inf_le_right).trans hB1),
    le_inf ((inf_le_inf inf_le_left inf_le_left).trans hA2)
      ((inf_le_inf inf_le_right inf_le_right).trans hB2),
    sup_le (hA3.trans (sup_le_sup le_sup_left le_sup_left))
      (hB3.trans (sup_le_sup le_sup_right le_sup_right))⟩

/-- The intersection `PFS.iInter A` of any nonempty family of convex PFSs is convex. -/
theorem isConvexPFS_pfsIInf {ι : Type*} [Nonempty ι] {A : ι → PFS E}
    (hA : ∀ i, IsConvexPFS (A i)) : IsConvexPFS (PFS.iInter A) := by
  intro x y lam
  simp only [PFS.pos_iInter, PFS.neu_iInter, PFS.neg_iInter]
  refine ⟨le_ciInf fun i ↦ (inf_le_inf
      (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (A j).pos_nonneg x⟩ i)
      (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (A j).pos_nonneg y⟩ i)).trans (hA i x y lam).1,
    le_ciInf fun i ↦ (inf_le_inf
      (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (A j).neu_nonneg x⟩ i)
      (ciInf_le ⟨0, by rintro _ ⟨j, rfl⟩; exact (A j).neu_nonneg y⟩ i)).trans
      (hA i x y lam).2.1,
    ciSup_le fun i ↦ (hA i x y lam).2.2.trans (sup_le_sup
      (le_ciSup (f := fun j ↦ (A j).neg x)
        ⟨1, by rintro _ ⟨j, rfl⟩; exact (A j).neg_le_one x⟩ i)
      (le_ciSup (f := fun j ↦ (A j).neg y)
        ⟨1, by rintro _ ⟨j, rfl⟩; exact (A j).neg_le_one y⟩ i))⟩

private lemma inf'_le_sum_of_isConvexPFS_aux (A : PFS E) (hA : IsConvexPFS A) :
    ∀ (t : Finset E) (ht : t.Nonempty) (w : E → I), ∑ x ∈ t, (w x : ℝ) = 1 →
      t.inf' ht A.pos ≤ A.pos (∑ x ∈ t, (w x : ℝ) • x) ∧
      t.inf' ht A.neu ≤ A.neu (∑ x ∈ t, (w x : ℝ) • x) ∧
      A.neg (∑ x ∈ t, (w x : ℝ) • x) ≤ t.sup' ht A.neg := by
  classical
  intro t
  induction t using Finset.induction with
  | empty => intro ht; exact (Finset.not_nonempty_empty ht).elim
  | insert a s ha ih =>
    intro _ w hsum
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.sum_insert ha, Finset.sum_empty, add_zero] at hsum ⊢; rw [hsum, one_smul]
      exact ⟨Finset.inf'_le _ (by simp), Finset.inf'_le _ (by simp), Finset.le_sup' _ (by simp)⟩
    · have hsum_s : ∑ x ∈ s, (w x : ℝ) = 1 - (w a : ℝ) := by
        rw [Finset.sum_insert ha] at hsum; linarith
      by_cases hwa : (w a : ℝ) = 1
      · have hw0 : ∀ x ∈ s, (w x : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ (w x).2.1).mp (by linarith)
        rw [show ∑ x ∈ insert a s, (w x : ℝ) • x = a by
          rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun x hx ↦ by simp [hw0 x hx]),
            add_zero, hwa, one_smul]]
        exact ⟨Finset.inf'_le _ (by simp), Finset.inf'_le _ (by simp), Finset.le_sup' _ (by simp)⟩
      · have hpos : 0 < 1 - (w a : ℝ) := sub_pos.mpr (lt_of_le_of_ne (w a).2.2 hwa)
        let v : E → I := fun x ↦ if hx : x ∈ s then
          ⟨(w x : ℝ) / (1 - (w a : ℝ)), div_nonneg (w x).2.1 hpos.le, div_le_one_of_le₀
            ((Finset.single_le_sum (fun y _ ↦ (w y).2.1) hx).trans_eq hsum_s) hpos.le⟩ else 0
        have hcongr : ∑ x ∈ s, (v x : ℝ) = ∑ x ∈ s, (w x : ℝ) / (1 - (w a : ℝ)) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [v, hx]
        have ihs := ih hs v (by rw [hcongr, ← Finset.sum_div, hsum_s, div_self hpos.ne'])
        have hcomb : ∑ x ∈ insert a s, (w x : ℝ) • x =
            (1 - (1 - (w a : ℝ))) • a + (1 - (w a : ℝ)) • ∑ x ∈ s, (v x : ℝ) • x := by
          rw [Finset.sum_insert ha, sub_sub_cancel, Finset.smul_sum]
          congr 1; exact Finset.sum_congr rfl fun x hx ↦ by
            simp only [v, hx, ↓reduceDIte, smul_smul, mul_div_cancel₀ _ hpos.ne']
        have hc := hA a (∑ x ∈ s, (v x : ℝ) • x)
          ⟨1 - (w a : ℝ), hpos.le, sub_le_self 1 (w a).2.1⟩
        rw [← hcomb] at hc
        simp only [Finset.inf'_insert (H := hs), Finset.sup'_insert (H := hs)]
        exact ⟨(inf_le_inf_left _ ihs.1).trans hc.1, (inf_le_inf_left _ ihs.2.1).trans hc.2.1,
          hc.2.2.trans (sup_le_sup_left ihs.2.2 _)⟩

/-- A PFS `A` is convex iff it satisfies the finite convex combination inequalities. -/
theorem isConvexPFS_iff_fin {A : PFS E} :
    IsConvexPFS A ↔ IsConvexPFSFin A := by
  classical
  refine ⟨fun h t ht w hw ↦ inf'_le_sum_of_isConvexPFS_aux A h t ht w hw, fun h x y lam ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; rw [show (1 - (lam : ℝ)) • x + (lam : ℝ) • x = x by
      rw [← add_smul, sub_add_cancel, one_smul]]
    exact ⟨inf_le_left, inf_le_left, le_sup_left⟩
  · let t : Finset E := {x, y}; have ht : t.Nonempty := ⟨x, Finset.mem_insert_self x {y}⟩
    let w : E → I := fun z ↦ if z = x then ⟨1 - (lam : ℝ),
      unitInterval.one_sub_nonneg lam, unitInterval.one_sub_le_one lam⟩ else lam
    have hf := h t ht w (by simp [t, w, Finset.sum_pair hxy, Ne.symm hxy])
    rw [show ∑ z ∈ t, (w z : ℝ) • z = (1 - (lam : ℝ)) • x + (lam : ℝ) • y by
      simp [t, w, Finset.sum_pair hxy, Ne.symm hxy]] at hf
    exact ⟨(by simp [t, Finset.inf'_insert] : A.pos x ⊓ A.pos y = t.inf' ht A.pos) ▸ hf.1,
      (by simp [t, Finset.inf'_insert] : A.neu x ⊓ A.neu y = t.inf' ht A.neu) ▸ hf.2.1,
      (by simp [t, Finset.sup'_insert] : A.neg x ⊔ A.neg y = t.sup' ht A.neg) ▸ hf.2.2⟩

/-- Indexed-family variant of finite convex combinations for `IsConvexPFS`. -/
theorem IsConvexPFS.fin_indexed {A : PFS E} (hA : IsConvexPFS A) {ι : Type*}
    (t : Finset ι) (ht : t.Nonempty) (pts : ι → E) (w : ι → I)
    (hsum : ∑ i ∈ t, (w i : ℝ) = 1) :
    t.inf' ht (fun i ↦ A.pos (pts i)) ≤ A.pos (∑ i ∈ t, (w i : ℝ) • pts i) ∧
    t.inf' ht (fun i ↦ A.neu (pts i)) ≤ A.neu (∑ i ∈ t, (w i : ℝ) • pts i) ∧
    A.neg (∑ i ∈ t, (w i : ℝ) • pts i) ≤ t.sup' ht (fun i ↦ A.neg (pts i)) := by
  classical
  let s : Finset E := t.image pts; have hs : s.Nonempty := ht.image pts
  let w' : E → I := fun y ↦ ⟨∑ i ∈ t with pts i = y, (w i : ℝ),
    Finset.sum_nonneg fun i _ ↦ (w i).2.1,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ t)
      (fun i _ _ ↦ (w i).2.1)).trans hsum.le⟩
  have hsum' : ∑ y ∈ s, (w' y : ℝ) = 1 := by
    change ∑ y ∈ t.image pts, ∑ i ∈ t with pts i = y, (w i : ℝ) = 1
    rw [Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem pts hi), hsum]
  have hpt : ∑ y ∈ s, (w' y : ℝ) • y = ∑ i ∈ t, (w i : ℝ) • pts i := by
    change ∑ y ∈ t.image pts, (∑ i ∈ t with pts i = y, (w i : ℝ)) • y = _
    simp_rw [Finset.sum_smul]
    have hcongr : ∀ y ∈ t.image pts,
        ∑ i ∈ t with pts i = y, (w i : ℝ) • y = ∑ i ∈ t with pts i = y, (w i : ℝ) • pts i :=
      fun y _ ↦ Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hcongr]
    exact Finset.sum_fiberwise_of_maps_to (g := pts) (f := fun i ↦ (w i : ℝ) • pts i)
      (fun i hi ↦ Finset.mem_image_of_mem pts hi)
  have hf := (isConvexPFS_iff_fin.mp hA) s hs w' hsum'; rw [hpt] at hf
  exact ⟨(Finset.le_inf' hs _ fun y hy ↦ let ⟨i, hi, e⟩ := Finset.mem_image.mp hy
      e ▸ Finset.inf'_le (fun j ↦ A.pos (pts j)) hi).trans hf.1,
    (Finset.le_inf' hs _ fun y hy ↦ let ⟨i, hi, e⟩ := Finset.mem_image.mp hy
      e ▸ Finset.inf'_le (fun j ↦ A.neu (pts j)) hi).trans hf.2.1,
    hf.2.2.trans (Finset.sup'_le hs _ fun y hy ↦ let ⟨i, hi, e⟩ := Finset.mem_image.mp hy
      e ▸ Finset.le_sup' (fun j ↦ A.neg (pts j)) hi)⟩

/-- Indexed `Fin n` family equivalence for convexity of a picture fuzzy set `A`. -/
theorem isConvexPFS_iff_fin_family {A : PFS E} :
    IsConvexPFS A ↔
      ∀ (n : ℕ) (hn : 0 < n) (r : Fin n → E) (w : Fin n → I),
        ∑ i, (w i : ℝ) = 1 →
          (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦ A.pos (r i)) ≤
            A.pos (∑ i, (w i : ℝ) • r i) ∧
          (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦ A.neu (r i)) ≤
            A.neu (∑ i, (w i : ℝ) • r i) ∧
          A.neg (∑ i, (w i : ℝ) • r i) ≤
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦ A.neg (r i)) := by
  refine ⟨fun hA n hn r w hsum ↦
      hA.fin_indexed Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) r w hsum,
    fun h x y lam ↦ ?_⟩
  let r : Fin 2 → E := ![x, y]
  let w : Fin 2 → I :=
    ![⟨1 - (lam : ℝ), unitInterval.one_sub_nonneg lam, unitInterval.one_sub_le_one lam⟩, lam]
  have hf := h 2 (by norm_num) r w (by simp [Fin.sum_univ_two, w])
  rw [show ∑ i, (w i : ℝ) • r i = (1 - (lam : ℝ)) • x + (lam : ℝ) • y by
    simp [Fin.sum_univ_two, r, w]] at hf
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by norm_num⟩⟩
  exact ⟨(Finset.le_inf' hne _ fun i _ ↦ by fin_cases i <;> simp [r]).trans hf.1,
    (Finset.le_inf' hne _ fun i _ ↦ by fin_cases i <;> simp [r]).trans hf.2.1,
    hf.2.2.trans (Finset.sup'_le hne _ fun i _ ↦ by fin_cases i <;> simp [r])⟩

private abbrev combInfSet (f : E → ℝ) (x : E) : Set ℝ :=
  {a : ℝ | ∃ (t : Finset E) (ht : t.Nonempty) (w : E → I),
    ∑ y ∈ t, (w y : ℝ) = 1 ∧ ∑ y ∈ t, (w y : ℝ) • y = x ∧ a = t.inf' ht f}

private abbrev combSupSet (g : E → ℝ) (x : E) : Set ℝ :=
  {a : ℝ | ∃ (t : Finset E) (ht : t.Nonempty) (w : E → I),
    ∑ y ∈ t, (w y : ℝ) = 1 ∧ ∑ y ∈ t, (w y : ℝ) • y = x ∧ a = t.sup' ht g}

/-- Convex-combination envelope positive degree at `x : E` for a PFS `A`. -/
noncomputable def pfsCombPos (A : PFS E) (x : E) : ℝ := sSup (combInfSet A.pos x)

/-- Definitional unfolding of `pfsCombPos`. -/
lemma pfsCombPos_def (A : PFS E) (x : E) : pfsCombPos A x =
    sSup {a : ℝ | ∃ (t : Finset E) (ht : t.Nonempty) (w : E → I),
      ∑ y ∈ t, (w y : ℝ) = 1 ∧ ∑ y ∈ t, (w y : ℝ) • y = x ∧ a = t.inf' ht A.pos} := by
  simp only [pfsCombPos]

/-- Convex-combination envelope neutral degree at `x : E` for a PFS `A`. -/
noncomputable def pfsCombNeutral (A : PFS E) (x : E) : ℝ := sSup (combInfSet A.neu x)

/-- Definitional unfolding of `pfsCombNeutral`. -/
lemma pfsCombNeutral_def (A : PFS E) (x : E) : pfsCombNeutral A x =
    sSup {a : ℝ | ∃ (t : Finset E) (ht : t.Nonempty) (w : E → I),
      ∑ y ∈ t, (w y : ℝ) = 1 ∧ ∑ y ∈ t, (w y : ℝ) • y = x ∧ a = t.inf' ht A.neu} := by
  simp only [pfsCombNeutral]

/-- Convex-combination envelope negative degree at `x : E` for a PFS `A`. -/
noncomputable def pfsCombNeg (A : PFS E) (x : E) : ℝ := sInf (combSupSet A.neg x)

/-- Definitional unfolding of `pfsCombNeg`. -/
lemma pfsCombNeg_def (A : PFS E) (x : E) : pfsCombNeg A x =
    sInf {a : ℝ | ∃ (t : Finset E) (ht : t.Nonempty) (w : E → I),
      ∑ y ∈ t, (w y : ℝ) = 1 ∧ ∑ y ∈ t, (w y : ℝ) • y = x ∧ a = t.sup' ht A.neg} := by
  simp only [pfsCombNeg]

private lemma mem_combInfSet_self (f : E → ℝ) (x : E) : f x ∈ combInfSet f x :=
  ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, fun _ ↦ 1, by simp, by simp, by simp⟩

private lemma bddAbove_combInfSet (f : E → ℝ) (hf : ∀ y, f y ≤ 1) (x : E) :
    BddAbove (combInfSet f x) :=
  ⟨1, by rintro a ⟨t, ⟨y₀, hy₀⟩, _, _, _, rfl⟩; exact (Finset.inf'_le f hy₀).trans (hf y₀)⟩

private lemma combInfSet_sSup_nonneg (f : E → ℝ) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, f y ≤ 1)
    (x : E) : 0 ≤ sSup (combInfSet f x) :=
  (hf0 x).trans (le_csSup (bddAbove_combInfSet f hf1 x) (mem_combInfSet_self f x))

private lemma combInfSet_sSup_le_one (f : E → ℝ) (hf1 : ∀ y, f y ≤ 1) (x : E) :
    sSup (combInfSet f x) ≤ 1 := by
  refine csSup_le ⟨f x, mem_combInfSet_self f x⟩ ?_
  rintro a ⟨t, ⟨y₀, hy₀⟩, _, _, _, rfl⟩; exact (Finset.inf'_le f hy₀).trans (hf1 y₀)

private lemma combInfSet_sSup_mono {f g : E → ℝ} (hfg : ∀ y, f y ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (x : E) : sSup (combInfSet f x) ≤ sSup (combInfSet g x) := by
  refine csSup_le ⟨f x, mem_combInfSet_self f x⟩ ?_; rintro a ⟨t, ht, w, hw, hx, rfl⟩
  exact (Finset.le_inf' ht _ fun y hy ↦ (Finset.inf'_le _ hy).trans (hfg y)).trans
    (le_csSup (bddAbove_combInfSet g hg1 x) ⟨t, ht, w, hw, hx, rfl⟩)

private lemma mem_combSupSet_self (g : E → ℝ) (x : E) : g x ∈ combSupSet g x :=
  ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, fun _ ↦ 1, by simp, by simp, by simp⟩

private lemma bddBelow_combSupSet (g : E → ℝ) (hg : ∀ y, 0 ≤ g y) (x : E) :
    BddBelow (combSupSet g x) :=
  ⟨0, by rintro a ⟨t, ⟨y₀, hy₀⟩, _, _, _, rfl⟩; exact (hg y₀).trans (Finset.le_sup' g hy₀)⟩

/-- Nonnegativity of `pfsCombPos A x`. -/
lemma pfsCombPos_nonneg (A : PFS E) (x : E) : 0 ≤ pfsCombPos A x :=
  combInfSet_sSup_nonneg A.pos A.pos_nonneg A.pos_le_one x

/-- Upper bound `pfsCombPos A x ≤ 1`. -/
lemma pfsCombPos_le_one (A : PFS E) (x : E) : pfsCombPos A x ≤ 1 :=
  combInfSet_sSup_le_one A.pos A.pos_le_one x

/-- Nonnegativity of `pfsCombNeutral A x`. -/
lemma pfsCombNeutral_nonneg (A : PFS E) (x : E) : 0 ≤ pfsCombNeutral A x :=
  combInfSet_sSup_nonneg A.neu A.neu_nonneg A.neu_le_one x

/-- Upper bound `pfsCombNeutral A x ≤ 1`. -/
lemma pfsCombNeutral_le_one (A : PFS E) (x : E) : pfsCombNeutral A x ≤ 1 :=
  combInfSet_sSup_le_one A.neu A.neu_le_one x

/-- Nonnegativity of `pfsCombNeg A x`. -/
lemma pfsCombNeg_nonneg (A : PFS E) (x : E) : 0 ≤ pfsCombNeg A x := by
  refine le_csInf ⟨A.neg x, mem_combSupSet_self A.neg x⟩ ?_
  rintro a ⟨t, ⟨y₀, hy₀⟩, _, _, _, rfl⟩; exact (A.neg_nonneg y₀).trans (Finset.le_sup' A.neg hy₀)

/-- Upper bound `pfsCombNeg A x ≤ 1`. -/
lemma pfsCombNeg_le_one (A : PFS E) (x : E) : pfsCombNeg A x ≤ 1 :=
  (csInf_le (bddBelow_combSupSet A.neg A.neg_nonneg x) (mem_combSupSet_self A.neg x)).trans
    (A.neg_le_one x)

/-- Monotonicity of `pfsCombPos` with respect to PFS inclusion. -/
lemma pfsCombPos_mono {A B : PFS E} (hAB : A ≤ B) (x : E) : pfsCombPos A x ≤ pfsCombPos B x :=
  combInfSet_sSup_mono (fun y ↦ (hAB y).1) B.pos_le_one x

/-- Monotonicity of `pfsCombNeutral` with respect to PFS inclusion. -/
lemma pfsCombNeutral_mono {A B : PFS E} (hAB : A ≤ B) (x : E) :
    pfsCombNeutral A x ≤ pfsCombNeutral B x :=
  combInfSet_sSup_mono (fun y ↦ (hAB y).2.1) B.neu_le_one x

/-- Antitonicity of `pfsCombNeg` with respect to PFS inclusion. -/
lemma pfsCombNeg_anti {A B : PFS E} (hAB : A ≤ B) (x : E) :
    pfsCombNeg B x ≤ pfsCombNeg A x := by
  refine le_csInf ⟨A.neg x, mem_combSupSet_self A.neg x⟩ ?_; rintro a ⟨t, ht, w, hw, hx, rfl⟩
  exact (csInf_le (bddBelow_combSupSet B.neg B.neg_nonneg x) ⟨t, ht, w, hw, hx, rfl⟩).trans
    (Finset.sup'_le ht _ fun y hy ↦ (hAB y).2.2.trans (Finset.le_sup' _ hy))

/-- Admissibility condition ensuring `pfsCombPos A x + pfsCombNeutral A x + pfsCombNeg A x ≤ 1`. -/
def IsPFSEnvelopeAdmissible (A : PFS E) : Prop :=
  ∀ x : E, pfsCombPos A x + pfsCombNeutral A x + pfsCombNeg A x ≤ 1

/-- Pointwise characterization of `IsPFSEnvelopeAdmissible`. -/
@[simp, grind =]
lemma isPFSEnvelopeAdmissible_iff {A : PFS E} :
    IsPFSEnvelopeAdmissible A ↔
      ∀ x : E, pfsCombPos A x + pfsCombNeutral A x + pfsCombNeg A x ≤ 1 := Iff.rfl

/-- The convex-combination envelope PFS of an admissible PFS `A`. -/
noncomputable def pfsCombEnvelope (A : PFS E) (h : IsPFSEnvelopeAdmissible A) : PFS E :=
  ⟨pfsCombPos A, pfsCombNeutral A, pfsCombNeg A,
    pfsCombPos_nonneg A, pfsCombNeutral_nonneg A, pfsCombNeg_nonneg A, h⟩

/-- Positive membership grade of `pfsCombEnvelope`. -/
@[simp, grind =]
lemma pfsCombEnvelope_pos (A : PFS E) (h : IsPFSEnvelopeAdmissible A) (x : E) :
    (pfsCombEnvelope A h).pos x = pfsCombPos A x := by simp only [pfsCombEnvelope]

/-- Neutral membership grade of `pfsCombEnvelope`. -/
@[simp, grind =]
lemma pfsCombEnvelope_neu (A : PFS E) (h : IsPFSEnvelopeAdmissible A) (x : E) :
    (pfsCombEnvelope A h).neu x = pfsCombNeutral A x := by simp only [pfsCombEnvelope]

/-- Negative membership grade of `pfsCombEnvelope`. -/
@[simp, grind =]
lemma pfsCombEnvelope_neg (A : PFS E) (h : IsPFSEnvelopeAdmissible A) (x : E) :
    (pfsCombEnvelope A h).neg x = pfsCombNeg A x := by simp only [pfsCombEnvelope]

/-- The picture convex hull `Pch(A)` defined as the infimum of all convex PFSs containing `A`. -/
noncomputable def pfsConvexHull (A : PFS E)
    (hne : {B : PFS E | IsConvexPFS B ∧ A ≤ B}.Nonempty) : PFS E :=
  have : Nonempty {B : PFS E // IsConvexPFS B ∧ A ≤ B} := let ⟨B, hB⟩ := hne; ⟨⟨B, hB⟩⟩
  PFS.iInter (fun B : {B : PFS E // IsConvexPFS B ∧ A ≤ B} ↦ B.1)

/-- The picture convex hull `pfsConvexHull A hne` is convex. -/
theorem isConvexPFS_pfsConvexHull {A : PFS E}
    (hne : {B : PFS E | IsConvexPFS B ∧ A ≤ B}.Nonempty) : IsConvexPFS (pfsConvexHull A hne) :=
  have : Nonempty {B : PFS E // IsConvexPFS B ∧ A ≤ B} := let ⟨B, hB⟩ := hne; ⟨⟨B, hB⟩⟩
  isConvexPFS_pfsIInf fun B ↦ B.2.1

/-- Any convex PFS `B` containing `A` bounds `pfsConvexHull A hne` from above. -/
lemma pfsConvexHull_le_of_convex {A B : PFS E}
    (hne : {C : PFS E | IsConvexPFS C ∧ A ≤ C}.Nonempty)
    (hB : IsConvexPFS B) (hAB : A ≤ B) : pfsConvexHull A hne ≤ B :=
  have : Nonempty {C : PFS E // IsConvexPFS C ∧ A ≤ C} := ⟨⟨B, hB, hAB⟩⟩
  pfsIInf_le (fun C : {C : PFS E // IsConvexPFS C ∧ A ≤ C} ↦ C.1) ⟨B, hB, hAB⟩

/-- Every PFS `A` is contained in its picture convex hull `pfsConvexHull A hne`. -/
lemma le_pfsConvexHull {A : PFS E}
    (hne : {C : PFS E | IsConvexPFS C ∧ A ≤ C}.Nonempty) : A ≤ pfsConvexHull A hne :=
  have : Nonempty {C : PFS E // IsConvexPFS C ∧ A ≤ C} := let ⟨C, hC⟩ := hne; ⟨⟨C, hC⟩⟩
  le_pfsIInf fun C ↦ C.2.2

/-- Every admissible PFS `A` is contained in its convex-combination envelope. -/
lemma le_pfsCombEnvelope (A : PFS E) (h : IsPFSEnvelopeAdmissible A) :
    A ≤ pfsCombEnvelope A h := by
  rw [PFS.le_iff]; intro x
  exact ⟨le_csSup (bddAbove_combInfSet A.pos A.pos_le_one x) (mem_combInfSet_self A.pos x),
    le_csSup (bddAbove_combInfSet A.neu A.neu_le_one x) (mem_combInfSet_self A.neu x),
    csInf_le (bddBelow_combSupSet A.neg A.neg_nonneg x) (mem_combSupSet_self A.neg x)⟩

private lemma combInfSet_sSup_le_of_conv {f g : E → ℝ} (hfg : ∀ y, f y ≤ g y)
    (hg : ∀ (t : Finset E) (ht : t.Nonempty) (w : E → I),
      ∑ y ∈ t, (w y : ℝ) = 1 → t.inf' ht g ≤ g (∑ y ∈ t, (w y : ℝ) • y)) (x : E) :
    sSup (combInfSet f x) ≤ g x := by
  refine csSup_le ⟨f x, mem_combInfSet_self f x⟩ ?_; rintro a ⟨t, ht, w, hw, hx, rfl⟩
  exact (Finset.le_inf' ht _ fun y hy ↦ (Finset.inf'_le _ hy).trans (hfg y)).trans
    (hx ▸ hg t ht w hw)

/-- Any convex PFS `B` containing an admissible PFS `A` bounds `pfsCombEnvelope A h` from above. -/
lemma pfsCombEnvelope_le_of_convex {A B : PFS E} (h : IsPFSEnvelopeAdmissible A)
    (hB : IsConvexPFS B) (hAB : A ≤ B) : pfsCombEnvelope A h ≤ B := by
  rw [PFS.le_iff]; intro x; have hfin := isConvexPFS_iff_fin.mp hB
  refine ⟨combInfSet_sSup_le_of_conv (fun y ↦ (hAB y).1) (fun t ht w hw ↦ (hfin t ht w hw).1) x,
    combInfSet_sSup_le_of_conv (fun y ↦ (hAB y).2.1) (fun t ht w hw ↦ (hfin t ht w hw).2.1) x,
    le_csInf ⟨A.neg x, mem_combSupSet_self A.neg x⟩ ?_⟩; rintro a ⟨t, ht, w, hw, hx, rfl⟩
  exact (hx ▸ (hfin t ht w hw).2.2).trans
    (Finset.sup'_le ht _ fun y hy ↦ (hAB y).2.2.trans (Finset.le_sup' _ hy))

private lemma exists_convexComb_finset {x y : E} [DecidableEq E] (lam : I)
    {t₁ t₂ : Finset E} {w₁ w₂ : E → I}
    (hw₁ : ∑ z ∈ t₁, (w₁ z : ℝ) = 1) (hx₁ : ∑ z ∈ t₁, (w₁ z : ℝ) • z = x)
    (hw₂ : ∑ z ∈ t₂, (w₂ z : ℝ) = 1) (hx₂ : ∑ z ∈ t₂, (w₂ z : ℝ) • z = y) :
    ∃ w : E → I, ∑ z ∈ t₁ ∪ t₂, (w z : ℝ) = 1 ∧
      ∑ z ∈ t₁ ∪ t₂, (w z : ℝ) • z = (1 - (lam : ℝ)) • x + (lam : ℝ) • y := by
  let a₁ : E → ℝ := fun z ↦ if z ∈ t₁ then (w₁ z : ℝ) else 0
  let a₂ : E → ℝ := fun z ↦ if z ∈ t₂ then (w₂ z : ℝ) else 0
  have ha₁ : ∀ z, a₁ z ∈ I := fun z ↦ by by_cases h : z ∈ t₁ <;> simp [a₁, h, (w₁ z).2]
  have ha₂ : ∀ z, a₂ z ∈ I := fun z ↦ by by_cases h : z ∈ t₂ <;> simp [a₂, h, (w₂ z).2]
  let w : E → I := fun z ↦ ⟨(1 - (lam : ℝ)) * a₁ z + (lam : ℝ) * a₂ z,
    add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg lam) (ha₁ z).1)
      (mul_nonneg lam.2.1 (ha₂ z).1),
    by nlinarith [(ha₁ z).2, (ha₂ z).2, unitInterval.one_sub_nonneg lam, lam.2.1]⟩
  have hv1 : ∑ z ∈ t₁ ∪ t₂, a₁ z • z = x := by rw [Finset.sum_congr rfl fun z _ ↦
    show a₁ z • z = if z ∈ t₁ then (w₁ z : ℝ) • z else 0 by dsimp [a₁]; split_ifs <;> simp,
    Finset.sum_ite_mem, Finset.union_inter_cancel_left, hx₁]
  have hv2 : ∑ z ∈ t₁ ∪ t₂, a₂ z • z = y := by rw [Finset.sum_congr rfl fun z _ ↦
    show a₂ z • z = if z ∈ t₂ then (w₂ z : ℝ) • z else 0 by dsimp [a₂]; split_ifs <;> simp,
    Finset.sum_ite_mem, Finset.union_inter_cancel_right, hx₂]
  refine ⟨w, by simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, a₁, a₂,
      Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right,
      hw₁, hw₂]; ring,
    by simp only [w, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hv1, hv2]⟩

private lemma combSup_convex (f : E → ℝ) (hf1 : ∀ z, f z ≤ 1) (x y : E) (lam : I) :
    sSup (combInfSet f x) ⊓ sSup (combInfSet f y) ≤
      sSup (combInfSet f ((1 - (lam : ℝ)) • x + (lam : ℝ) • y)) := by
  classical
  by_contra! hlt
  obtain ⟨a, ⟨t₁, ht₁, w₁, hw₁, hx₁, rfl⟩, ha⟩ :=
    exists_lt_of_lt_csSup ⟨f x, mem_combInfSet_self f x⟩ (lt_of_lt_of_le hlt inf_le_left)
  obtain ⟨b, ⟨t₂, ht₂, w₂, hw₂, hy₂, rfl⟩, hb⟩ :=
    exists_lt_of_lt_csSup ⟨f y, mem_combInfSet_self f y⟩ (lt_of_lt_of_le hlt inf_le_right)
  obtain ⟨w, hw, hz⟩ := exists_convexComb_finset lam hw₁ hx₁ hw₂ hy₂
  have hinf : t₁.inf' ht₁ f ⊓ t₂.inf' ht₂ f ≤
      (t₁ ∪ t₂).inf' (ht₁.mono Finset.subset_union_left) f := Finset.le_inf' _ _ fun z hzu ↦
    (Finset.mem_union.mp hzu).elim (fun h ↦ inf_le_of_left_le (Finset.inf'_le f h))
      (fun h ↦ inf_le_of_right_le (Finset.inf'_le f h))
  exact not_le_of_gt (lt_min ha hb) (hinf.trans (le_csSup
    (bddAbove_combInfSet f hf1 _) ⟨t₁ ∪ t₂, ht₁.mono Finset.subset_union_left, w, hw, hz, rfl⟩))

private lemma combInf_convex (g : E → ℝ) (hg0 : ∀ z, 0 ≤ g z) (x y : E) (lam : I) :
    sInf (combSupSet g ((1 - (lam : ℝ)) • x + (lam : ℝ) • y)) ≤
      sInf (combSupSet g x) ⊔ sInf (combSupSet g y) := by
  classical
  by_contra! hlt
  obtain ⟨a, ⟨t₁, ht₁, w₁, hw₁, hx₁, rfl⟩, ha⟩ :=
    exists_lt_of_csInf_lt ⟨g x, mem_combSupSet_self g x⟩ (lt_of_le_of_lt le_sup_left hlt)
  obtain ⟨b, ⟨t₂, ht₂, w₂, hw₂, hy₂, rfl⟩, hb⟩ :=
    exists_lt_of_csInf_lt ⟨g y, mem_combSupSet_self g y⟩ (lt_of_le_of_lt le_sup_right hlt)
  obtain ⟨w, hw, hz⟩ := exists_convexComb_finset lam hw₁ hx₁ hw₂ hy₂
  have hsup : (t₁ ∪ t₂).sup' (ht₁.mono Finset.subset_union_left) g ≤
      t₁.sup' ht₁ g ⊔ t₂.sup' ht₂ g := Finset.sup'_le _ _ fun z hzu ↦
    (Finset.mem_union.mp hzu).elim (fun h ↦ le_sup_of_le_left (Finset.le_sup' g h))
      (fun h ↦ le_sup_of_le_right (Finset.le_sup' g h))
  exact not_le_of_gt (max_lt ha hb) ((csInf_le (bddBelow_combSupSet g hg0 _)
    ⟨t₁ ∪ t₂, ht₁.mono Finset.subset_union_left, w, hw, hz, rfl⟩).trans hsup)

/-- For any envelope-admissible PFS `A`, `pfsCombEnvelope A h` is convex. -/
theorem isConvexPFS_pfsCombEnvelope {A : PFS E} (h : IsPFSEnvelopeAdmissible A) :
    IsConvexPFS (pfsCombEnvelope A h) := fun x y lam ↦ by
  simp only [pfsCombEnvelope_pos, pfsCombEnvelope_neu, pfsCombEnvelope_neg,
    pfsCombPos, pfsCombNeutral, pfsCombNeg]
  exact ⟨combSup_convex A.pos A.pos_le_one x y lam,
    combSup_convex A.neu A.neu_le_one x y lam, combInf_convex A.neg A.neg_nonneg x y lam⟩

/-- For any envelope-admissible PFS `A`, `pfsConvexHull A hne` exists and equals its envelope. -/
theorem pfsConvexHull_eq_combEnvelope_of_admissible {A : PFS E} (h : IsPFSEnvelopeAdmissible A) :
    ∃ hne : {B : PFS E | IsConvexPFS B ∧ A ≤ B}.Nonempty,
      pfsConvexHull A hne = pfsCombEnvelope A h :=
  let hne : {B : PFS E | IsConvexPFS B ∧ A ≤ B}.Nonempty :=
    ⟨pfsCombEnvelope A h, isConvexPFS_pfsCombEnvelope h, le_pfsCombEnvelope A h⟩
  ⟨hne, le_antisymm
    (pfsConvexHull_le_of_convex hne (isConvexPFS_pfsCombEnvelope h) (le_pfsCombEnvelope A h))
    (pfsCombEnvelope_le_of_convex h (isConvexPFS_pfsConvexHull hne) (le_pfsConvexHull hne))⟩

private lemma combInfSet_sSup_eq_self {f : E → ℝ} (hf1 : ∀ y, f y ≤ 1)
    (hconv : ∀ (t : Finset E) (ht : t.Nonempty) (w : E → I),
      ∑ y ∈ t, (w y : ℝ) = 1 → t.inf' ht f ≤ f (∑ y ∈ t, (w y : ℝ) • y)) (x : E) :
    sSup (combInfSet f x) = f x :=
  le_antisymm (combInfSet_sSup_le_of_conv (fun _ ↦ le_rfl) hconv x)
    (le_csSup (bddAbove_combInfSet f hf1 x) (mem_combInfSet_self f x))

private lemma combSupSet_sInf_eq_self {g : E → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hconv : ∀ (t : Finset E) (ht : t.Nonempty) (w : E → I),
      ∑ y ∈ t, (w y : ℝ) = 1 → g (∑ y ∈ t, (w y : ℝ) • y) ≤ t.sup' ht g) (x : E) :
    sInf (combSupSet g x) = g x := by
  refine le_antisymm (csInf_le (bddBelow_combSupSet g hg0 x) (mem_combSupSet_self g x))
    (le_csInf ⟨g x, mem_combSupSet_self g x⟩ ?_); rintro a ⟨t, ht, w, hw, hx, rfl⟩
  exact hx ▸ hconv t ht w hw

/-- For a convex PFS `A`, its convex-combination envelope equals `A` itself. -/
theorem isConvexPFS_combEnvelope_eq_self {A : PFS E} (hA : IsConvexPFS A) :
    ∃ h : IsPFSEnvelopeAdmissible A, pfsCombEnvelope A h = A := by
  have hfin := isConvexPFS_iff_fin.mp hA
  have hpos : ∀ x, pfsCombPos A x = A.pos x :=
    combInfSet_sSup_eq_self A.pos_le_one fun t ht w hw ↦ (hfin t ht w hw).1
  have hneu : ∀ x, pfsCombNeutral A x = A.neu x :=
    combInfSet_sSup_eq_self A.neu_le_one fun t ht w hw ↦ (hfin t ht w hw).2.1
  have hneg : ∀ x, pfsCombNeg A x = A.neg x :=
    combSupSet_sInf_eq_self A.neg_nonneg fun t ht w hw ↦ (hfin t ht w hw).2.2
  rcases A with ⟨p, u, n, hp, hu, hn, hs⟩
  exact ⟨fun x ↦ by rw [hpos x, hneu x, hneg x]; exact hs x,
    by simp only [pfsCombEnvelope, funext hpos, funext hneu, funext hneg]⟩

/-- For a convex PFS `A`, `pfsConvexHull A hne` exists, equals `A`, and equals its envelope. -/
theorem isConvexPFS_pfsConvexHull_eq_combEnvelope {A : PFS E} (hA : IsConvexPFS A) :
    ∃ (hne : {B : PFS E | IsConvexPFS B ∧ A ≤ B}.Nonempty)
      (hadm : IsPFSEnvelopeAdmissible A),
      pfsConvexHull A hne = pfsCombEnvelope A hadm ∧ pfsConvexHull A hne = A := by
  obtain ⟨hadm, hself⟩ := isConvexPFS_combEnvelope_eq_self hA
  have hhull : pfsConvexHull A ⟨A, hA, le_rfl⟩ = A :=
    le_antisymm (pfsConvexHull_le_of_convex ⟨A, hA, le_rfl⟩ hA le_rfl)
      (le_pfsConvexHull ⟨A, hA, le_rfl⟩)
  exact ⟨⟨A, hA, le_rfl⟩, hadm, hhull.trans hself.symm, hhull⟩

end ConvexPFS

section Witnesses

private noncomputable def mkRealPFS (p u n : ℝ → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hu : ∀ x, 0 ≤ u x) (hn : ∀ x, 0 ≤ n x) (hs : ∀ x, p x + u x + n x ≤ 1) : PFS ℝ :=
  ⟨p, u, n, hp, hu, hn, hs⟩

private noncomputable def bumpHalfPFS : PFS ℝ :=
  mkRealPFS (fun x ↦ if x ∈ Set.Icc (-1 : ℝ) 1 then 1 / 2 else 0) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 4)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun _ ↦ by split_ifs <;> norm_num)

/-- Non-vacuity witness: `bumpHalfPFS` is a non-constant convex picture fuzzy set on `ℝ`. -/
theorem exists_isConvexPFS : ∃ A : PFS ℝ, IsConvexPFS A ∧ A.pos 0 ≠ A.pos 2 := by
  refine ⟨bumpHalfPFS, fun x y lam ↦ ⟨?_, by simp [bumpHalfPFS, mkRealPFS],
    by simp [bumpHalfPFS, mkRealPFS]⟩, by simp [bumpHalfPFS, mkRealPFS]⟩
  simp only [bumpHalfPFS, mkRealPFS]
  by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
  · by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
    · have h := convex_Icc (-1 : ℝ) 1 hx hy (unitInterval.one_sub_nonneg lam) lam.2.1 (by ring)
      simp only [hx, hy, h, ↓reduceIte]; norm_num
    · simp only [hy, ↓reduceIte]; exact min_le_of_right_le (by split_ifs <;> norm_num)
  · simp only [hx, ↓reduceIte]; exact min_le_of_left_le (by split_ifs <;> norm_num)

private lemma disjoint_pm1_pm2 {x : ℝ} (h1 : x = -1 ∨ x = 1) (h2 : x = -2 ∨ x = 2) : False := by
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> norm_num at h

private noncomputable def emptyHullWitnessPFS : PFS ℝ := by
  classical
  exact mkRealPFS (fun x ↦ if x = -1 ∨ x = 1 then 1 else 0)
    (fun x ↦ if x = -2 ∨ x = 2 then 1 else 0) (fun _ ↦ 0)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ le_rfl)
    (fun _ ↦ by split_ifs with h1 h2 <;> first | exact (disjoint_pm1_pm2 h1 h2).elim | norm_num)

private lemma mid_le_of_convex {f : ℝ → ℝ}
    (hf : ∀ x y : ℝ, ∀ lam : I, f x ⊓ f y ≤ f ((1 - (lam : ℝ)) • x + (lam : ℝ) • y))
    (c : ℝ) : f (-c) ⊓ f c ≤ f 0 := by
  have hc := hf (-c) c ⟨1 / 2, by norm_num, by norm_num⟩
  rwa [show (1 - (1 / 2 : ℝ)) • (-c) + (1 / 2 : ℝ) • c = 0 by ring] at hc

/-- Sharpness witness: there exists a PFS `A` on `ℝ` admitting no convex PFS superset `B ≥ A`. -/
theorem exists_not_exists_convex_ge_pfs :
    ∃ A : PFS ℝ, ∀ B : PFS ℝ, IsConvexPFS B → ¬ A ≤ B := by
  refine ⟨emptyHullWitnessPFS, fun B hB hAB ↦ ?_⟩
  rw [PFS.le_iff] at hAB; simp only [emptyHullWitnessPFS, mkRealPFS] at hAB
  have hp0 : 1 ≤ B.pos 0 := (le_inf (by simpa using (hAB (-1)).1)
    (by simpa using (hAB 1).1)).trans (mid_le_of_convex (fun x y lam ↦ (hB x y lam).1) 1)
  have hn0 : 1 ≤ B.neu 0 := (le_inf (by simpa using (hAB (-2)).2.1)
    (by simpa using (hAB 2).2.1)).trans (mid_le_of_convex (fun x y lam ↦ (hB x y lam).2.1) 2)
  linarith [B.neg_nonneg 0, B.pos_add_neu_add_neg_le_one 0]

private noncomputable def nonAdmissiblePFS : PFS ℝ := by
  classical
  exact mkRealPFS (fun x ↦ if x = -1 ∨ x = 1 then 1 / 2 else 0)
    (fun x ↦ if x = -2 ∨ x = 2 then 2 / 5 else 0)
    (fun x ↦ if x = -1 ∨ x = 1 then 1 / 2 else if x = -2 ∨ x = 2 then 3 / 5 else 1)
    (fun _ ↦ by split_ifs <;> norm_num) (fun _ ↦ by split_ifs <;> norm_num)
    (fun _ ↦ by split_ifs <;> norm_num)
    (fun _ ↦ by split_ifs with h1 h2 <;> first | exact (disjoint_pm1_pm2 h1 h2).elim | norm_num)

private noncomputable def constDomPFS : PFS ℝ :=
  mkRealPFS (fun _ ↦ 1 / 2) (fun _ ↦ 2 / 5) (fun _ ↦ 1 / 10)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)

private lemma symm_pair_le_sSup {f : ℝ → ℝ} (hf1 : ∀ y, f y ≤ 1) (c : ℝ) {v : ℝ} (hc : -c ≠ c)
    (h1 : v ≤ f (-c)) (h2 : v ≤ f c) : v ≤ sSup (combInfSet f 0) := by
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩; let t : Finset ℝ := {-c, c}
  refine (Finset.le_inf' ⟨-c, by simp [t]⟩ _ fun y hy ↦ ?_).trans
    (le_csSup (bddAbove_combInfSet f hf1 0) ⟨t, ⟨-c, by simp [t]⟩, fun _ ↦ half,
      by simp [t, Finset.sum_pair hc, half]; norm_num,
      by simp [t, Finset.sum_pair hc, half], rfl⟩)
  simp only [t, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl <;> assumption

/-- Sharpness witness: there exists a PFS `A` on `ℝ` with `{B | IsConvexPFS B ∧ A ≤ B}.Nonempty`
that fails `IsPFSEnvelopeAdmissible A`. -/
theorem exists_convexHull_nonempty_not_admissible :
    ∃ A : PFS ℝ, {B : PFS ℝ | IsConvexPFS B ∧ A ≤ B}.Nonempty ∧ ¬ IsPFSEnvelopeAdmissible A := by
  refine ⟨nonAdmissiblePFS, ⟨constDomPFS, ?_, ?_⟩, fun hadm ↦ ?_⟩
  · intro x y lam; refine ⟨?_, ?_, ?_⟩ <;> simp [constDomPFS, mkRealPFS]
  · rw [PFS.le_iff]; intro x; refine ⟨?_, ?_, ?_⟩ <;>
      simp only [nonAdmissiblePFS, constDomPFS, mkRealPFS] <;> split_ifs <;> norm_num
  · have h0 := hadm 0
    have hpos : 1 / 2 ≤ pfsCombPos nonAdmissiblePFS 0 := symm_pair_le_sSup
      nonAdmissiblePFS.pos_le_one 1 (by norm_num) (by simp [nonAdmissiblePFS, mkRealPFS])
      (by simp [nonAdmissiblePFS, mkRealPFS])
    have hneu : 2 / 5 ≤ pfsCombNeutral nonAdmissiblePFS 0 := symm_pair_le_sSup
      nonAdmissiblePFS.neu_le_one 2 (by norm_num) (by simp [nonAdmissiblePFS, mkRealPFS])
      (by simp [nonAdmissiblePFS, mkRealPFS])
    have hneg : 1 / 2 ≤ pfsCombNeg nonAdmissiblePFS 0 := by
      refine le_csInf ⟨nonAdmissiblePFS.neg 0, mem_combSupSet_self nonAdmissiblePFS.neg 0⟩ ?_
      rintro a ⟨t, ⟨y₀, hy₀⟩, _, _, _, rfl⟩
      exact (show 1 / 2 ≤ nonAdmissiblePFS.neg y₀ by
        simp only [nonAdmissiblePFS, mkRealPFS]; split_ifs <;> norm_num).trans
        (Finset.le_sup' nonAdmissiblePFS.neg hy₀)
    linarith

end Witnesses

end Papers.arxiv_2603_22383
