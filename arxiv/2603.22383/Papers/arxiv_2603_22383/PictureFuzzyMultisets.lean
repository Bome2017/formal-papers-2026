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

public import Papers.arxiv_2603_22383.PictureFuzzySets

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators

/-!
# Convexity of Picture Fuzzy Multisets

Convexity theory for picture fuzzy multisets (`PictureFuzzyMultiset`) over real modules on
canonical `PictureFuzzy.PFS` layers with bottom `(0, 0, 1)` padding: `IsConvexPFMS`,
`isConvexPFMS_iff_seq`, `pfmsDegreeComb`, `IsConvexPFMSFin`, `pfmsCut`,
`isConvexPFMS_iff_forall_convex_cut`, `isConvexPFMS_iff_forall_convex_cut_unit`,
`IsConvexPFMS.inter`, `isConvexPFMS_pfmsIInf`, `isConvexPFMS_iff_fin`,
`IsConvexPFMS.fin_indexed`, `isConvexPFMS_iff_fin_family`, `pfmsCombPos`, `pfmsCombNeutral`,
`pfmsCombNeg`, `IsPFMSEnvelopeAdmissible`, `pfmsCombEnvelope`, `pfmsConvexHull`,
`isConvexPFMS_pfmsCombEnvelope_of_uniformLength`, `isConvexPFMS_combEnvelope_eq_self`,
`isConvexPFMS_pfmsConvexHull_layer_eq_combEnvelope`, `IsTrimPFMS.pfmsConvexHull_eq_combEnvelope`,
and witnesses.
-/

public section

namespace Papers.arxiv_2603_22383

open unitInterval PictureFuzzy

section ConvexPFMSDefs

variable {C E : Type*}

/-- A picture fuzzy multiset `D` on a real module `E` is convex if every multiplicity layer
`D.layer k` is a convex picture fuzzy set. -/
def IsConvexPFMS [AddCommMonoid E] [Module ℝ E] (D : PictureFuzzyMultiset E) : Prop :=
  ∀ k : ℕ, IsConvexPFS (D.layer k)

/-- Layerwise characterization of `IsConvexPFMS`. -/
@[simp, grind =]
lemma isConvexPFMS_iff [AddCommMonoid E] [Module ℝ E] {D : PictureFuzzyMultiset E} :
    IsConvexPFMS D ↔ ∀ k : ℕ, IsConvexPFS (D.layer k) :=
  Iff.rfl

/-- Sequence-level characterization of `IsConvexPFMS` in terms of padded membership sequences. -/
theorem isConvexPFMS_iff_seq [AddCommMonoid E] [Module ℝ E] {D : PictureFuzzyMultiset E} :
    IsConvexPFMS D ↔
      ∀ (k : ℕ) (x y : E) (lam : I),
        (D.posSeq x).getD k 0 ⊓ (D.posSeq y).getD k 0 ≤
          (D.posSeq ((1 - (lam : ℝ)) • x + (lam : ℝ) • y)).getD k 0 ∧
        (D.neutralSeq x).getD k 0 ⊓ (D.neutralSeq y).getD k 0 ≤
          (D.neutralSeq ((1 - (lam : ℝ)) • x + (lam : ℝ) • y)).getD k 0 ∧
        (D.negSeq ((1 - (lam : ℝ)) • x + (lam : ℝ) • y)).getD k 1 ≤
          (D.negSeq x).getD k 1 ⊔ (D.negSeq y).getD k 1 := by
  simp only [isConvexPFMS_iff, isConvexPFS_iff, PictureFuzzyMultiset.layer_pos,
    PictureFuzzyMultiset.layer_neu, PictureFuzzyMultiset.layer_neg]
  rfl

/-- Weighted degree-triple combination at multiplicity layer `k` for finitely many points
`pts i` (`i ∈ t`) in `C` and triple weights `(wPos i, wNeut i, wNeg i)` summing to `1`. -/
noncomputable def pfmsDegreeComb {ι : Type*} (D : PictureFuzzyMultiset C) (k : ℕ)
    (t : Finset ι) (pts : ι → C) (wPos wNeut wNeg : ι → I)
    (hsum : ∑ i ∈ t, ((wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ)) = 1) :
    {p : I × I × I // (p.1 : ℝ) + (p.2.1 : ℝ) + (p.2.2 : ℝ) ≤ 1} :=
  pfsDegreeComb (D.layer k) t pts wPos wNeut wNeg hsum

/-- Positive membership component of `pfmsDegreeComb`. -/
@[simp, grind =]
lemma pfmsDegreeComb_pos {ι : Type*} (D : PictureFuzzyMultiset C) (k : ℕ)
    (t : Finset ι) (pts : ι → C) (wPos wNeut wNeg : ι → I)
    (hsum : ∑ i ∈ t, ((wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ)) = 1) :
    ((pfmsDegreeComb D k t pts wPos wNeut wNeg hsum).1.1 : ℝ) =
      ∑ i ∈ t, (wPos i : ℝ) * (D.layer k).pos (pts i) := by
  exact pfsDegreeComb_pos (D.layer k) t pts wPos wNeut wNeg hsum

/-- Neutral membership component of `pfmsDegreeComb`. -/
@[simp, grind =]
lemma pfmsDegreeComb_neutral {ι : Type*} (D : PictureFuzzyMultiset C) (k : ℕ)
    (t : Finset ι) (pts : ι → C) (wPos wNeut wNeg : ι → I)
    (hsum : ∑ i ∈ t, ((wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ)) = 1) :
    ((pfmsDegreeComb D k t pts wPos wNeut wNeg hsum).1.2.1 : ℝ) =
      ∑ i ∈ t, (wNeut i : ℝ) * (D.layer k).neu (pts i) := by
  exact pfsDegreeComb_neu (D.layer k) t pts wPos wNeut wNeg hsum

/-- Negative membership component of `pfmsDegreeComb`. -/
@[simp, grind =]
lemma pfmsDegreeComb_neg {ι : Type*} (D : PictureFuzzyMultiset C) (k : ℕ)
    (t : Finset ι) (pts : ι → C) (wPos wNeut wNeg : ι → I)
    (hsum : ∑ i ∈ t, ((wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ)) = 1) :
    ((pfmsDegreeComb D k t pts wPos wNeut wNeg hsum).1.2.2 : ℝ) =
      ∑ i ∈ t, (wNeg i : ℝ) * (D.layer k).neg (pts i) := by
  exact pfsDegreeComb_neg (D.layer k) t pts wPos wNeut wNeg hsum

/-- Each triple weight sum `wPos i + wNeut i + wNeg i` (`i ∈ t`) in a normalized triple-weight
family lies in `[0, 1]`. -/
lemma pfmsDegreeComb_weight_mem_Icc {ι : Type*} (t : Finset ι) (wPos wNeut wNeg : ι → I)
    (hsum : ∑ i ∈ t, ((wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ)) = 1)
    {i : ι} (hi : i ∈ t) :
    (wPos i : ℝ) + (wNeut i : ℝ) + (wNeg i : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  pfsDegreeComb_weight_mem_Icc t wPos wNeut wNeg hsum hi

/-- Finite convex-combination convexity condition for a picture fuzzy multiset `D`. -/
def IsConvexPFMSFin [AddCommMonoid E] [Module ℝ E] (D : PictureFuzzyMultiset E) : Prop :=
  ∀ k : ℕ, IsConvexPFSFin (D.layer k)

/-- Layerwise characterization of `IsConvexPFMSFin`. -/
@[simp, grind =]
lemma isConvexPFMSFin_iff [AddCommMonoid E] [Module ℝ E] {D : PictureFuzzyMultiset E} :
    IsConvexPFMSFin D ↔ ∀ k : ℕ, IsConvexPFSFin (D.layer k) :=
  Iff.rfl

/-- The `(r, s, t)`-cut set at multiplicity layer `k` of a picture fuzzy multiset `D`. -/
def pfmsCut (D : PictureFuzzyMultiset C) (k : ℕ) (r s t : ℝ) : Set C :=
  (D.layer k).cutSet r s t

/-- Membership characterization of `pfmsCut`. -/
@[simp, grind =]
lemma mem_pfmsCut_iff {D : PictureFuzzyMultiset C} {k : ℕ} {r s t : ℝ} {x : C} :
    x ∈ pfmsCut D k r s t ↔
      r ≤ (D.layer k).pos x ∧ s ≤ (D.layer k).neu x ∧ (D.layer k).neg x ≤ t := by
  simp only [pfmsCut, PFS.mem_cutSet]

end ConvexPFMSDefs

section ConvexPFMSTheorems

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A picture fuzzy multiset `D` is convex iff for every multiplicity layer `k` and every
admissible triple `(r, s, t)` (`0 ≤ r, s, t`, `r + s + t ≤ 1`), `pfmsCut D k r s t` is convex. -/
theorem isConvexPFMS_iff_forall_convex_cut {D : PictureFuzzyMultiset E} :
    IsConvexPFMS D ↔
      ∀ (k : ℕ) (r s t : ℝ),
        0 ≤ r → 0 ≤ s → 0 ≤ t → r + s + t ≤ 1 → Convex ℝ (pfmsCut D k r s t) := by
  simp only [isConvexPFMS_iff, isConvexPFS_iff_forall_convex_cut, pfmsCut]

/-- Unit-interval variant of the cut-set convexity characterization for `IsConvexPFMS`. -/
theorem isConvexPFMS_iff_forall_convex_cut_unit {D : PictureFuzzyMultiset E} :
    IsConvexPFMS D ↔
      ∀ (k : ℕ) (r s t : I), (r : ℝ) + (s : ℝ) + (t : ℝ) ≤ 1 → Convex ℝ (pfmsCut D k r s t) := by
  rw [isConvexPFMS_iff_forall_convex_cut]
  refine ⟨fun h k r s t hrst ↦ h k r s t r.2.1 s.2.1 t.2.1 hrst, fun h k r s t hr hs ht hrst ↦ ?_⟩
  exact h k ⟨r, hr, by linarith⟩ ⟨s, hs, by linarith⟩ ⟨t, ht, by linarith⟩ hrst

/-- The binary intersection `pfmsInter D E'` of two convex picture fuzzy multisets is convex. -/
theorem IsConvexPFMS.inter {D E' : PictureFuzzyMultiset E}
    (hD : IsConvexPFMS D) (hE : IsConvexPFMS E') :
    IsConvexPFMS (pfmsInter D E') := by
  intro k
  rw [pfmsInter_layer]
  exact (hD k).inter (hE k)

/-- The intersection `pfmsIInf D` of any nonempty family of convex PFMSs is convex. -/
theorem isConvexPFMS_pfmsIInf {ι : Type*} [Nonempty ι] {D : ι → PictureFuzzyMultiset E}
    (hD : ∀ i, IsConvexPFMS (D i)) :
    IsConvexPFMS (pfmsIInf D) := by
  intro k
  rw [pfmsIInf_layer]
  exact isConvexPFS_pfsIInf fun i ↦ hD i k

/-- A picture fuzzy multiset `D` is convex iff it satisfies the finite convex combination
inequalities at every multiplicity layer. -/
theorem isConvexPFMS_iff_fin {D : PictureFuzzyMultiset E} :
    IsConvexPFMS D ↔ IsConvexPFMSFin D := by
  simp only [isConvexPFMS_iff, isConvexPFMSFin_iff, isConvexPFS_iff_fin]

/-- Indexed-family variant of finite convex combinations for `IsConvexPFMS`. -/
theorem IsConvexPFMS.fin_indexed {D : PictureFuzzyMultiset E} (hD : IsConvexPFMS D) (k : ℕ)
    {ι : Type*} (t : Finset ι) (ht : t.Nonempty) (pts : ι → E) (w : ι → I)
    (hsum : ∑ i ∈ t, (w i : ℝ) = 1) :
    t.inf' ht (fun i ↦ (D.layer k).pos (pts i)) ≤
      (D.layer k).pos (∑ i ∈ t, (w i : ℝ) • pts i) ∧
    t.inf' ht (fun i ↦ (D.layer k).neu (pts i)) ≤
      (D.layer k).neu (∑ i ∈ t, (w i : ℝ) • pts i) ∧
    (D.layer k).neg (∑ i ∈ t, (w i : ℝ) • pts i) ≤
      t.sup' ht (fun i ↦ (D.layer k).neg (pts i)) :=
  (hD k).fin_indexed t ht pts w hsum

/-- Indexed `Fin n` family equivalence for convexity of a picture fuzzy multiset `D`. -/
theorem isConvexPFMS_iff_fin_family {D : PictureFuzzyMultiset E} :
    IsConvexPFMS D ↔
      ∀ (k n : ℕ) (hn : 0 < n) (r : Fin n → E) (w : Fin n → I),
        ∑ i, (w i : ℝ) = 1 →
          (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦
            (D.layer k).pos (r i)) ≤ (D.layer k).pos (∑ i, (w i : ℝ) • r i) ∧
          (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦
            (D.layer k).neu (r i)) ≤ (D.layer k).neu (∑ i, (w i : ℝ) • r i) ∧
          (D.layer k).neg (∑ i, (w i : ℝ) • r i) ≤
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦
              (D.layer k).neg (r i)) := by
  simp only [isConvexPFMS_iff, isConvexPFS_iff_fin_family]

/-- Convex-combination envelope positive degree at layer `k` and point `x : E` for a PFMS `D`. -/
noncomputable def pfmsCombPos (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) : ℝ :=
  pfsCombPos (D.layer k) x

/-- Definitional unfolding of `pfmsCombPos`. -/
lemma pfmsCombPos_def (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) :
    pfmsCombPos D k x = pfsCombPos (D.layer k) x := by
  exact Eq.refl (pfsCombPos (D.layer k) x)

/-- Convex-combination envelope neutral degree at layer `k` and point `x : E` for a PFMS `D`. -/
noncomputable def pfmsCombNeutral (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) : ℝ :=
  pfsCombNeutral (D.layer k) x

/-- Definitional unfolding of `pfmsCombNeutral`. -/
lemma pfmsCombNeutral_def (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) :
    pfmsCombNeutral D k x = pfsCombNeutral (D.layer k) x := by
  exact Eq.refl (pfsCombNeutral (D.layer k) x)

/-- Convex-combination envelope negative degree at layer `k` and point `x : E` for a PFMS `D`. -/
noncomputable def pfmsCombNeg (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) : ℝ :=
  pfsCombNeg (D.layer k) x

/-- Definitional unfolding of `pfmsCombNeg`. -/
lemma pfmsCombNeg_def (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) :
    pfmsCombNeg D k x = pfsCombNeg (D.layer k) x := by
  exact Eq.refl (pfsCombNeg (D.layer k) x)

/-- Nonnegativity of `pfmsCombPos D k x`. -/
lemma pfmsCombPos_nonneg (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) :
    0 ≤ pfmsCombPos D k x :=
  pfsCombPos_nonneg (D.layer k) x

/-- Upper bound `pfmsCombPos D k x ≤ 1`. -/
lemma pfmsCombPos_le_one (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) :
    pfmsCombPos D k x ≤ 1 :=
  pfsCombPos_le_one (D.layer k) x

/-- Nonnegativity of `pfmsCombNeutral D k x`. -/
lemma pfmsCombNeutral_nonneg (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) :
    0 ≤ pfmsCombNeutral D k x :=
  pfsCombNeutral_nonneg (D.layer k) x

/-- Upper bound `pfmsCombNeutral D k x ≤ 1`. -/
lemma pfmsCombNeutral_le_one (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) :
    pfmsCombNeutral D k x ≤ 1 :=
  pfsCombNeutral_le_one (D.layer k) x

/-- Nonnegativity of `pfmsCombNeg D k x`. -/
lemma pfmsCombNeg_nonneg (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) :
    0 ≤ pfmsCombNeg D k x :=
  pfsCombNeg_nonneg (D.layer k) x

/-- Upper bound `pfmsCombNeg D k x ≤ 1`. -/
lemma pfmsCombNeg_le_one (D : PictureFuzzyMultiset E) (k : ℕ) (x : E) :
    pfmsCombNeg D k x ≤ 1 :=
  pfsCombNeg_le_one (D.layer k) x

/-- Antitonicity of `pfmsCombPos` in the multiplicity layer index `k`. -/
lemma pfmsCombPos_antitone (D : PictureFuzzyMultiset E) (x : E) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    pfmsCombPos D k₂ x ≤ pfmsCombPos D k₁ x := by
  rw [pfmsCombPos_def, pfmsCombPos_def, pfsCombPos_def, pfsCombPos_def]
  refine csSup_le ⟨(D.layer k₂).pos x, {x}, ⟨x, Finset.mem_singleton_self x⟩, fun _ ↦ 1,
    by simp, by simp, by simp⟩ ?_
  rintro a ⟨t, ht, w, hw, hx, rfl⟩
  refine (Finset.le_inf' ht _ fun y hy ↦
    (Finset.inf'_le _ hy).trans (D.layer_pos_antitone y hk)).trans (le_csSup ?_ ⟨t, ht, w, hw, hx,
      rfl⟩)
  refine ⟨1, ?_⟩
  rintro b ⟨t', ht', _, _, _, rfl⟩
  obtain ⟨y₀, hy₀⟩ := ht'
  exact (Finset.inf'_le _ hy₀).trans ((D.layer k₁).pos_le_one y₀)

/-- Admissibility condition ensuring the convex-combination envelope of a PFMS `D` satisfies the
sum bound at every point `x : E` and index `k < (D.posSeq x).length`. -/
def IsPFMSEnvelopeAdmissible (D : PictureFuzzyMultiset E) : Prop :=
  ∀ (x : E) (k : Fin (D.posSeq x).length),
    pfmsCombPos D k.1 x + pfmsCombNeutral D k.1 x + pfmsCombNeg D k.1 x ≤ 1

/-- Pointwise characterization of `IsPFMSEnvelopeAdmissible`. -/
@[simp, grind =]
lemma isPFMSEnvelopeAdmissible_iff {D : PictureFuzzyMultiset E} :
    IsPFMSEnvelopeAdmissible D ↔
      ∀ (x : E) (k : Fin (D.posSeq x).length),
        pfmsCombPos D k.1 x + pfmsCombNeutral D k.1 x + pfmsCombNeg D k.1 x ≤ 1 :=
  Iff.rfl

/-- The convex-combination envelope PFMS of an admissible PFMS `D`. -/
noncomputable def pfmsCombEnvelope (D : PictureFuzzyMultiset E) (h : IsPFMSEnvelopeAdmissible D) :
    PictureFuzzyMultiset E where
  posSeq x := List.ofFn fun k : Fin (D.posSeq x).length ↦
    ⟨pfmsCombPos D k.1 x, pfmsCombPos_nonneg D k.1 x, pfmsCombPos_le_one D k.1 x⟩
  neutralSeq x := List.ofFn fun k : Fin (D.posSeq x).length ↦
    ⟨pfmsCombNeutral D k.1 x, pfmsCombNeutral_nonneg D k.1 x, pfmsCombNeutral_le_one D k.1 x⟩
  negSeq x := List.ofFn fun k : Fin (D.posSeq x).length ↦
    ⟨pfmsCombNeg D k.1 x, pfmsCombNeg_nonneg D k.1 x, pfmsCombNeg_le_one D k.1 x⟩
  posSeq_sorted x := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact pfmsCombPos_antitone D x hij.le
  length_neutral x := by simp
  length_neg x := by simp
  sum_le_one x k := by
    simp only [Fin.getElem_fin, List.getElem_ofFn]
    exact isPFMSEnvelopeAdmissible_iff.mp h x ⟨k.1, by simpa using k.2⟩

/-- Multiplicity sequence length of `pfmsCombEnvelope D h`. -/
@[simp, grind =]
lemma pfmsCombEnvelope_posSeq_length (D : PictureFuzzyMultiset E) (h : IsPFMSEnvelopeAdmissible D)
    (x : E) :
    ((pfmsCombEnvelope D h).posSeq x).length = (D.posSeq x).length := by
  change (List.ofFn fun k : Fin (D.posSeq x).length ↦
    (⟨pfmsCombPos D k.1 x, pfmsCombPos_nonneg D k.1 x, pfmsCombPos_le_one D k.1 x⟩ : I)).length =
      (D.posSeq x).length
  exact List.length_ofFn

/-- Layer values of `pfmsCombEnvelope D h` at indices `k < (D.posSeq x).length`. -/
lemma pfmsCombEnvelope_layer_of_lt (D : PictureFuzzyMultiset E) (h : IsPFMSEnvelopeAdmissible D)
    {x : E} {k : ℕ} (hk : k < (D.posSeq x).length) :
    ((pfmsCombEnvelope D h).layer k).pos x = pfmsCombPos D k x ∧
    ((pfmsCombEnvelope D h).layer k).neu x = pfmsCombNeutral D k x ∧
    ((pfmsCombEnvelope D h).layer k).neg x = pfmsCombNeg D k x := by
  have hlen : k < (D.posSeq x).length := hk
  simp [pfmsCombEnvelope, List.getD, hlen]

/-- Layer values of `pfmsCombEnvelope D h` at indices `(D.posSeq x).length ≤ k` take the
canonical bottom value `(0, 0, 1)`. -/
lemma pfmsCombEnvelope_layer_of_le (D : PictureFuzzyMultiset E) (h : IsPFMSEnvelopeAdmissible D)
    {x : E} {k : ℕ} (hk : (D.posSeq x).length ≤ k) :
    ((pfmsCombEnvelope D h).layer k).pos x = 0 ∧
    ((pfmsCombEnvelope D h).layer k).neu x = 0 ∧
    ((pfmsCombEnvelope D h).layer k).neg x = 1 :=
  (pfmsCombEnvelope D h).layer_of_ge ((pfmsCombEnvelope_posSeq_length D h x).symm ▸ hk)

/-- The picture convex hull `Pch(D)` of a PFMS `D`, defined as the infimum of all convex
picture fuzzy multisets containing `D`. -/
noncomputable def pfmsConvexHull (D : PictureFuzzyMultiset E)
    (hne : {F : PictureFuzzyMultiset E | IsConvexPFMS F ∧ D ≤ F}.Nonempty) :
    PictureFuzzyMultiset E :=
  have : Nonempty {F : PictureFuzzyMultiset E // IsConvexPFMS F ∧ D ≤ F} :=
    let ⟨F, hF⟩ := hne; ⟨⟨F, hF⟩⟩
  pfmsIInf (fun F : {F : PictureFuzzyMultiset E // IsConvexPFMS F ∧ D ≤ F} ↦ F.1)

/-- The picture convex hull `pfmsConvexHull D hne` is convex. -/
theorem isConvexPFMS_pfmsConvexHull (D : PictureFuzzyMultiset E)
    (hne : {F : PictureFuzzyMultiset E | IsConvexPFMS F ∧ D ≤ F}.Nonempty) :
    IsConvexPFMS (pfmsConvexHull D hne) :=
  have : Nonempty {F : PictureFuzzyMultiset E // IsConvexPFMS F ∧ D ≤ F} :=
    let ⟨F, hF⟩ := hne; ⟨⟨F, hF⟩⟩
  isConvexPFMS_pfmsIInf fun F ↦ F.2.1

/-- Any convex PFMS `F` containing `D` bounds `pfmsConvexHull D hne` from above. -/
lemma pfmsConvexHull_le_of_convex {D F : PictureFuzzyMultiset E}
    (hne : {G : PictureFuzzyMultiset E | IsConvexPFMS G ∧ D ≤ G}.Nonempty)
    (hF : IsConvexPFMS F) (hDF : D ≤ F) : pfmsConvexHull D hne ≤ F :=
  have : Nonempty {G : PictureFuzzyMultiset E // IsConvexPFMS G ∧ D ≤ G} := ⟨⟨F, hF, hDF⟩⟩
  pfmsIInf_le (fun G : {G : PictureFuzzyMultiset E // IsConvexPFMS G ∧ D ≤ G} ↦ G.1) ⟨F, hF, hDF⟩

/-- Every PFMS `D` is contained in its picture convex hull `pfmsConvexHull D hne`. -/
lemma le_pfmsConvexHull {D : PictureFuzzyMultiset E}
    (hne : {G : PictureFuzzyMultiset E | IsConvexPFMS G ∧ D ≤ G}.Nonempty) :
    D ≤ pfmsConvexHull D hne :=
  have : Nonempty {G : PictureFuzzyMultiset E // IsConvexPFMS G ∧ D ≤ G} :=
    let ⟨G, hG⟩ := hne; ⟨⟨G, hG⟩⟩
  le_pfmsIInf fun G ↦ G.2.2

private lemma self_le_pfsComb (A : PFS E) (x : E) :
    A.pos x ≤ pfsCombPos A x ∧ A.neu x ≤ pfsCombNeutral A x ∧ pfsCombNeg A x ≤ A.neg x := by
  rw [pfsCombPos_def, pfsCombNeutral_def, pfsCombNeg_def]
  have hmem : ∀ f : E → ℝ, f x ∈ {a : ℝ | ∃ (t : Finset E) (ht : t.Nonempty) (w : E → I),
      ∑ y ∈ t, (w y : ℝ) = 1 ∧ ∑ y ∈ t, (w y : ℝ) • y = x ∧ a = t.inf' ht f} := fun f ↦
    ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, fun _ ↦ 1, by simp, by simp, by simp⟩
  have hmem' : A.neg x ∈ {a : ℝ | ∃ (t : Finset E) (ht : t.Nonempty) (w : E → I),
      ∑ y ∈ t, (w y : ℝ) = 1 ∧ ∑ y ∈ t, (w y : ℝ) • y = x ∧ a = t.sup' ht A.neg} :=
    ⟨{x}, ⟨x, Finset.mem_singleton_self x⟩, fun _ ↦ 1, by simp, by simp, by simp⟩
  refine ⟨le_csSup ?_ (hmem A.pos), le_csSup ?_ (hmem A.neu), csInf_le ?_ hmem'⟩
  · refine ⟨1, ?_⟩
    rintro a ⟨t, ht, _, _, _, rfl⟩
    obtain ⟨y₀, hy₀⟩ := ht
    exact (Finset.inf'_le _ hy₀).trans (A.pos_le_one y₀)
  · refine ⟨1, ?_⟩
    rintro a ⟨t, ht, _, _, _, rfl⟩
    obtain ⟨y₀, hy₀⟩ := ht
    exact (Finset.inf'_le _ hy₀).trans (A.neu_le_one y₀)
  · refine ⟨0, ?_⟩
    rintro a ⟨t, ht, _, _, _, rfl⟩
    obtain ⟨y₀, hy₀⟩ := ht
    exact (A.neg_nonneg y₀).trans (Finset.le_sup' _ hy₀)

private lemma pfsComb_le_of_convex {A B : PFS E} (hB : IsConvexPFS B) (hAB : A ≤ B) (x : E) :
    pfsCombPos A x ≤ B.pos x ∧ pfsCombNeutral A x ≤ B.neu x ∧ B.neg x ≤ pfsCombNeg A x := by
  rw [pfsCombPos_def, pfsCombNeutral_def, pfsCombNeg_def]
  have hfin := isConvexPFSFin_iff.mp (isConvexPFS_iff_fin.mp hB)
  refine ⟨csSup_le ⟨A.pos x, {x}, ⟨x, Finset.mem_singleton_self x⟩, fun _ ↦ 1,
        by simp, by simp, by simp⟩ ?_,
    csSup_le ⟨A.neu x, {x}, ⟨x, Finset.mem_singleton_self x⟩, fun _ ↦ 1,
        by simp, by simp, by simp⟩ ?_,
    le_csInf ⟨A.neg x, {x}, ⟨x, Finset.mem_singleton_self x⟩, fun _ ↦ 1,
        by simp, by simp, by simp⟩ ?_⟩
  · rintro a ⟨t, ht, w, hw, hx, rfl⟩
    exact (Finset.le_inf' ht _ fun y hy ↦ (Finset.inf'_le _ hy).trans (hAB y).1).trans
      (hx ▸ (hfin t ht w hw).1)
  · rintro a ⟨t, ht, w, hw, hx, rfl⟩
    exact (Finset.le_inf' ht _ fun y hy ↦ (Finset.inf'_le _ hy).trans (hAB y).2.1).trans
      (hx ▸ (hfin t ht w hw).2.1)
  · rintro a ⟨t, ht, w, hw, hx, rfl⟩
    exact (hx ▸ (hfin t ht w hw).2.2).trans
      (Finset.sup'_le ht _ fun y hy ↦ (hAB y).2.2.trans (Finset.le_sup' _ hy))

/-- Every admissible PFMS `D` is contained layerwise in its convex-combination envelope. -/
lemma le_pfmsCombEnvelope (D : PictureFuzzyMultiset E) (h : IsPFMSEnvelopeAdmissible D) :
    D ≤ pfmsCombEnvelope D h := by
  rw [pfms_le_iff]
  intro k
  rw [PFS.le_iff]
  intro x
  by_cases hk : k < (D.posSeq x).length
  · obtain ⟨h1, h2, h3⟩ := pfmsCombEnvelope_layer_of_lt D h hk
    rw [h1, h2, h3, pfmsCombPos_def, pfmsCombNeutral_def, pfmsCombNeg_def]
    exact self_le_pfsComb (D.layer k) x
  · have hle : (D.posSeq x).length ≤ k := not_lt.mp hk
    obtain ⟨h1, h2, h3⟩ := pfmsCombEnvelope_layer_of_le D h hle
    obtain ⟨hD1, hD2, hD3⟩ := D.layer_of_ge hle
    rw [h1, h2, h3, hD1, hD2, hD3]
    exact ⟨le_rfl, le_rfl, le_rfl⟩

/-- Any convex PFMS `F` containing an admissible PFMS `D` bounds `pfmsCombEnvelope D h` from
above. -/
lemma pfmsCombEnvelope_le_of_convex {D F : PictureFuzzyMultiset E}
    (h : IsPFMSEnvelopeAdmissible D) (hF : IsConvexPFMS F) (hDF : D ≤ F) :
    pfmsCombEnvelope D h ≤ F := by
  rw [pfms_le_iff]
  intro k
  rw [PFS.le_iff]
  intro x
  by_cases hk : k < (D.posSeq x).length
  · obtain ⟨h1, h2, h3⟩ := pfmsCombEnvelope_layer_of_lt D h hk
    rw [h1, h2, h3, pfmsCombPos_def, pfmsCombNeutral_def, pfmsCombNeg_def]
    exact pfsComb_le_of_convex (hF k) (hDF k) x
  · obtain ⟨h1, h2, h3⟩ := pfmsCombEnvelope_layer_of_le D h (not_lt.mp hk)
    rw [h1, h2, h3]
    exact ⟨(F.layer k).pos_nonneg x, (F.layer k).neu_nonneg x, (F.layer k).neg_le_one x⟩

/-- For a PFMS `D` of uniform multiplicity length `n`, each layer `k < n` of
`pfmsCombEnvelope D h` agrees with the PFS convex-combination envelope `pfsCombEnvelope`. -/
theorem pfmsCombEnvelope_layer_of_uniformLength {D : PictureFuzzyMultiset E} {n : ℕ}
    (hlen : ∀ x : E, (D.posSeq x).length = n) (h : IsPFMSEnvelopeAdmissible D)
    {k : ℕ} (hk : k < n) :
    (pfmsCombEnvelope D h).layer k =
      pfsCombEnvelope (D.layer k)
        (isPFSEnvelopeAdmissible_iff.mpr fun x ↦ by
          rw [← pfmsCombPos_def, ← pfmsCombNeutral_def, ← pfmsCombNeg_def]
          exact isPFMSEnvelopeAdmissible_iff.mp h x ⟨k, (hlen x).symm ▸ hk⟩) := by
  ext x
  · obtain ⟨h1, _, _⟩ := pfmsCombEnvelope_layer_of_lt D h ((hlen x).symm ▸ hk)
    rw [h1, pfsCombEnvelope_pos, pfmsCombPos_def]
  · obtain ⟨_, h2, _⟩ := pfmsCombEnvelope_layer_of_lt D h ((hlen x).symm ▸ hk)
    rw [h2, pfsCombEnvelope_neu, pfmsCombNeutral_def]
  · obtain ⟨_, _, h3⟩ := pfmsCombEnvelope_layer_of_lt D h ((hlen x).symm ▸ hk)
    rw [h3, pfsCombEnvelope_neg, pfmsCombNeg_def]

private lemma isConvexPFS_layer_of_uniformLength_ge {D : PictureFuzzyMultiset E} {n : ℕ}
    (hlen : ∀ x : E, (D.posSeq x).length = n) (h : IsPFMSEnvelopeAdmissible D)
    {k : ℕ} (hk : n ≤ k) :
    IsConvexPFS ((pfmsCombEnvelope D h).layer k) := by
  rw [isConvexPFS_iff]
  intro x y lam
  obtain ⟨h1x, h2x, h3x⟩ := pfmsCombEnvelope_layer_of_le D h ((hlen x).symm ▸ hk)
  obtain ⟨h1y, h2y, h3y⟩ := pfmsCombEnvelope_layer_of_le D h ((hlen y).symm ▸ hk)
  obtain ⟨h1c, h2c, h3c⟩ :=
    pfmsCombEnvelope_layer_of_le D h ((hlen ((1 - (lam : ℝ)) • x + (lam : ℝ) • y)).symm ▸ hk)
  rw [h1x, h1y, h1c, h2x, h2y, h2c, h3x, h3y, h3c]
  norm_num

/-- For an admissible PFMS `D` of uniform multiplicity length `n`, `pfmsCombEnvelope D h` is
convex. -/
theorem isConvexPFMS_pfmsCombEnvelope_of_uniformLength {D : PictureFuzzyMultiset E} {n : ℕ}
    (hlen : ∀ x : E, (D.posSeq x).length = n) (h : IsPFMSEnvelopeAdmissible D) :
    IsConvexPFMS (pfmsCombEnvelope D h) := by
  intro k
  by_cases hk : k < n
  · rw [pfmsCombEnvelope_layer_of_uniformLength hlen h hk]
    exact isConvexPFS_pfsCombEnvelope _
  · exact isConvexPFS_layer_of_uniformLength_ge hlen h (not_lt.mp hk)

/-- For an admissible PFMS `D` of uniform multiplicity length `n`, `pfmsConvexHull D hne` exists
and agrees layerwise with `pfmsCombEnvelope D h`. -/
theorem pfmsConvexHull_layer_eq_combEnvelope_of_uniformLength {D : PictureFuzzyMultiset E} {n : ℕ}
    (hlen : ∀ x : E, (D.posSeq x).length = n) (h : IsPFMSEnvelopeAdmissible D) :
    ∃ hne : {F : PictureFuzzyMultiset E | IsConvexPFMS F ∧ D ≤ F}.Nonempty,
      ∀ k : ℕ, (pfmsConvexHull D hne).layer k = (pfmsCombEnvelope D h).layer k := by
  have hconv := isConvexPFMS_pfmsCombEnvelope_of_uniformLength hlen h
  have hle := le_pfmsCombEnvelope D h
  let hne : {F : PictureFuzzyMultiset E | IsConvexPFMS F ∧ D ≤ F}.Nonempty :=
    ⟨pfmsCombEnvelope D h, hconv, hle⟩
  refine ⟨hne, ?_⟩
  rw [← pfms_le_and_le_iff]
  exact ⟨pfmsConvexHull_le_of_convex hne hconv hle,
    pfmsCombEnvelope_le_of_convex h (isConvexPFMS_pfmsConvexHull D hne) (le_pfmsConvexHull hne)⟩

/-- For a convex PFMS `D`, its convex-combination envelope equals `D` itself. -/
theorem isConvexPFMS_combEnvelope_eq_self {D : PictureFuzzyMultiset E} (hD : IsConvexPFMS D) :
    ∃ h : IsPFMSEnvelopeAdmissible D, pfmsCombEnvelope D h = D := by
  have hlayer : ∀ k : ℕ, ∃ hk : IsPFSEnvelopeAdmissible (D.layer k),
      pfsCombEnvelope (D.layer k) hk = D.layer k :=
    fun k ↦ isConvexPFS_combEnvelope_eq_self (hD k)
  have hcomb : ∀ (k : ℕ) (x : E),
      pfmsCombPos D k x = (D.layer k).pos x ∧
      pfmsCombNeutral D k x = (D.layer k).neu x ∧
      pfmsCombNeg D k x = (D.layer k).neg x := by
    intro k x
    obtain ⟨hk, heq⟩ := hlayer k
    refine ⟨?_, ?_, ?_⟩
    · rw [pfmsCombPos_def, ← pfsCombEnvelope_pos (D.layer k) hk x, heq]
    · rw [pfmsCombNeutral_def, ← pfsCombEnvelope_neu (D.layer k) hk x, heq]
    · rw [pfmsCombNeg_def, ← pfsCombEnvelope_neg (D.layer k) hk x, heq]
  have hadm : IsPFMSEnvelopeAdmissible D := fun x k ↦ by
    obtain ⟨h1, h2, h3⟩ := hcomb k.1 x
    rw [h1, h2, h3]
    exact (D.layer k.1).pos_add_neu_add_neg_le_one x
  refine ⟨hadm, PictureFuzzyMultiset.ext_layer (pfmsCombEnvelope_posSeq_length D hadm) fun k ↦ ?_⟩
  ext x
  · by_cases hkx : k < (D.posSeq x).length
    · obtain ⟨h1, _, _⟩ := pfmsCombEnvelope_layer_of_lt D hadm hkx
      exact h1.trans (hcomb k x).1
    · obtain ⟨h1, _, _⟩ := pfmsCombEnvelope_layer_of_le D hadm (not_lt.mp hkx)
      exact h1.trans (D.layer_of_ge (not_lt.mp hkx)).1.symm
  · by_cases hkx : k < (D.posSeq x).length
    · obtain ⟨_, h2, _⟩ := pfmsCombEnvelope_layer_of_lt D hadm hkx
      exact h2.trans (hcomb k x).2.1
    · obtain ⟨_, h2, _⟩ := pfmsCombEnvelope_layer_of_le D hadm (not_lt.mp hkx)
      exact h2.trans (D.layer_of_ge (not_lt.mp hkx)).2.1.symm
  · by_cases hkx : k < (D.posSeq x).length
    · obtain ⟨_, _, h3⟩ := pfmsCombEnvelope_layer_of_lt D hadm hkx
      exact h3.trans (hcomb k x).2.2
    · obtain ⟨_, _, h3⟩ := pfmsCombEnvelope_layer_of_le D hadm (not_lt.mp hkx)
      exact h3.trans (D.layer_of_ge (not_lt.mp hkx)).2.2.symm

/-- For a convex PFMS `D`, `pfmsConvexHull D hne` exists and coincides layerwise with both the
convex-combination envelope of `D` and `D` itself. -/
theorem isConvexPFMS_pfmsConvexHull_layer_eq_combEnvelope {D : PictureFuzzyMultiset E}
    (hD : IsConvexPFMS D) :
    ∃ (hne : {F : PictureFuzzyMultiset E | IsConvexPFMS F ∧ D ≤ F}.Nonempty)
      (hadm : IsPFMSEnvelopeAdmissible D),
      (∀ k : ℕ, (pfmsConvexHull D hne).layer k = (pfmsCombEnvelope D hadm).layer k) ∧
      (∀ k : ℕ, (pfmsConvexHull D hne).layer k = D.layer k) := by
  have hne : {F : PictureFuzzyMultiset E | IsConvexPFMS F ∧ D ≤ F}.Nonempty := ⟨D, hD, le_rfl⟩
  obtain ⟨hadm, hself⟩ := isConvexPFMS_combEnvelope_eq_self hD
  have hlayer : ∀ k : ℕ, (pfmsConvexHull D hne).layer k = D.layer k :=
    pfms_le_and_le_iff.mp ⟨pfmsConvexHull_le_of_convex hne hD le_rfl, le_pfmsConvexHull hne⟩
  exact ⟨hne, hadm, fun k ↦ (hlayer k).trans (congrArg (fun M ↦ M.layer k) hself.symm), hlayer⟩

/-- For a trim convex PFMS `D`, `pfmsConvexHull D hne` exists, equals the convex-combination
envelope of `D`, and equals `D` itself. -/
theorem IsTrimPFMS.pfmsConvexHull_eq_combEnvelope {D : PictureFuzzyMultiset E}
    (hTrim : IsTrimPFMS D) (hD : IsConvexPFMS D) :
    ∃ (hne : {F : PictureFuzzyMultiset E | IsConvexPFMS F ∧ D ≤ F}.Nonempty)
      (hadm : IsPFMSEnvelopeAdmissible D),
      pfmsConvexHull D hne = pfmsCombEnvelope D hadm ∧ pfmsConvexHull D hne = D := by
  obtain ⟨hne, hadm, _, hlayer⟩ := isConvexPFMS_pfmsConvexHull_layer_eq_combEnvelope hD
  obtain ⟨_, hself⟩ := isConvexPFMS_combEnvelope_eq_self hD
  have hlen : ∀ r : E, ((pfmsConvexHull D hne).posSeq r).length = (D.posSeq r).length := by
    intro r
    refine le_antisymm ?_ (hTrim.length_le_of_le (le_pfmsConvexHull hne) r)
    have : Nonempty {F : PictureFuzzyMultiset E // IsConvexPFMS F ∧ D ≤ F} :=
      let ⟨F, hF⟩ := hne; ⟨⟨F, hF⟩⟩
    rw [pfmsConvexHull, pfmsIInf_posSeq_length]
    exact Nat.sInf_le ⟨⟨D, hD, le_rfl⟩, rfl⟩
  have hhull : pfmsConvexHull D hne = D := PictureFuzzyMultiset.ext_layer hlen hlayer
  exact ⟨hne, hadm, hhull.trans hself.symm, hhull⟩

end ConvexPFMSTheorems

section Witnesses

private lemma isConvex_interval_step {a b : ℝ} {vIn vOut : I} (hv : vOut ≤ vIn)
    (x y : ℝ) (lam : I) :
    ((if x ∈ Set.Icc a b then vIn else vOut : I) : ℝ) ⊓
        ((if y ∈ Set.Icc a b then vIn else vOut : I) : ℝ) ≤
      ((if (1 - (lam : ℝ)) • x + (lam : ℝ) • y ∈ Set.Icc a b then vIn else vOut : I) : ℝ) := by
  by_cases hx : x ∈ Set.Icc a b <;> by_cases hy : y ∈ Set.Icc a b
  · have hcomb : (1 - (lam : ℝ)) • x + (lam : ℝ) • y ∈ Set.Icc a b :=
      (convex_Icc a b) hx hy (unitInterval.one_sub_nonneg lam) (unitInterval.nonneg lam) (by ring)
    simp only [hx, hy, hcomb, ↓reduceIte, min_self, le_rfl]
  · simp only [hy, ↓reduceIte]; exact min_le_of_right_le (by split_ifs <;> [exact hv; exact le_rfl])
  · simp only [hx, ↓reduceIte]; exact min_le_of_left_le (by split_ifs <;> [exact hv; exact le_rfl])
  · simp only [hx, ↓reduceIte]; exact min_le_of_left_le (by split_ifs <;> [exact hv; exact le_rfl])

private noncomputable def twoLayerBumpPFMS : PictureFuzzyMultiset ℝ where
  posSeq x :=
    [if x ∈ Set.Icc (-1 : ℝ) 1 then ⟨1 / 2, by norm_num, by norm_num⟩
       else ⟨1 / 4, by norm_num, by norm_num⟩,
     if x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) then ⟨1 / 3, by norm_num, by norm_num⟩
       else ⟨1 / 6, by norm_num, by norm_num⟩]
  neutralSeq _ := [⟨1 / 6, by norm_num, by norm_num⟩, ⟨1 / 6, by norm_num, by norm_num⟩]
  negSeq _ := [⟨1 / 6, by norm_num, by norm_num⟩, ⟨1 / 6, by norm_num, by norm_num⟩]
  posSeq_sorted x := by
    rw [List.pairwise_pair]
    by_cases h1 : x ∈ Set.Icc (-1 : ℝ) 1 <;> by_cases h2 : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · simp only [h1, h2, ↓reduceIte]; norm_num [Subtype.mk_le_mk]
    · simp only [h1, h2, ↓reduceIte]; norm_num [Subtype.mk_le_mk]
    · rw [Set.mem_Icc] at h1 h2; exfalso; apply h1; constructor <;> linarith
    · simp only [h1, h2, ↓reduceIte]; norm_num [Subtype.mk_le_mk]
  length_neutral _ := rfl
  length_neg _ := rfl
  sum_le_one x k := by fin_cases k <;> dsimp <;> split_ifs <;> norm_num

/-- Non-vacuity witness: `twoLayerBumpPFMS` is a trim, strictly decreasing, non-constant
two-layer convex picture fuzzy multiset on `ℝ`. -/
theorem exists_isConvexPFMS :
    ∃ D : PictureFuzzyMultiset ℝ,
      IsConvexPFMS D ∧
      IsTrimPFMS D ∧
      (D.posSeq 0).length = 2 ∧
      (D.layer 1).pos 0 < (D.layer 0).pos 0 ∧
      (D.layer 0).pos 0 ≠ (D.layer 0).pos 2 := by
  refine ⟨twoLayerBumpPFMS, ?_, ?_, rfl, ?_, ?_⟩
  · rw [isConvexPFMS_iff]
    intro k
    rw [isConvexPFS_iff]
    intro x y lam
    rcases k with _ | _ | k
    · refine ⟨?_, ?_, ?_⟩
      · simpa [twoLayerBumpPFMS, List.getD] using
          isConvex_interval_step (a := -1) (b := 1)
            (vIn := ⟨1 / 2, by norm_num, by norm_num⟩) (vOut := ⟨1 / 4, by norm_num, by norm_num⟩)
            (by norm_num [Subtype.mk_le_mk]) x y lam
      · simp [twoLayerBumpPFMS, List.getD]
      · simp [twoLayerBumpPFMS, List.getD]
    · refine ⟨?_, ?_, ?_⟩
      · simpa [twoLayerBumpPFMS, List.getD] using
          isConvex_interval_step (a := -1 / 2) (b := 1 / 2)
            (vIn := ⟨1 / 3, by norm_num, by norm_num⟩) (vOut := ⟨1 / 6, by norm_num, by norm_num⟩)
            (by norm_num [Subtype.mk_le_mk]) x y lam
      · simp [twoLayerBumpPFMS, List.getD]
      · simp [twoLayerBumpPFMS, List.getD]
    · refine ⟨?_, ?_, ?_⟩ <;> simp [twoLayerBumpPFMS, List.getD]
  · rw [isTrimPFMS_iff]
    intro r _
    left
    simp only [twoLayerBumpPFMS, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.add_one_sub_one, PictureFuzzyMultiset.layer_pos, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, ne_eq]
    split_ifs <;> norm_num
  · simp only [twoLayerBumpPFMS, PictureFuzzyMultiset.layer_pos, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Set.mem_Icc]
    norm_num
  · simp only [twoLayerBumpPFMS, PictureFuzzyMultiset.layer_pos, List.getD,
      List.getElem?_cons_zero, Option.getD_some, Set.mem_Icc, ne_eq]
    norm_num

private noncomputable def nonTrimConstPFMS : PictureFuzzyMultiset ℝ where
  posSeq _ := [⟨1 / 2, by norm_num, by norm_num⟩, 0]
  neutralSeq _ := [⟨1 / 4, by norm_num, by norm_num⟩, 0]
  negSeq _ := [⟨1 / 4, by norm_num, by norm_num⟩, 1]
  posSeq_sorted _ := by rw [List.pairwise_pair]; norm_num [Subtype.mk_le_mk]
  length_neutral _ := rfl
  length_neg _ := rfl
  sum_le_one _ k := by fin_cases k <;> dsimp <;> norm_num

private noncomputable def trimmedConstPFMS : PictureFuzzyMultiset ℝ where
  posSeq _ := [⟨1 / 2, by norm_num, by norm_num⟩]
  neutralSeq _ := [⟨1 / 4, by norm_num, by norm_num⟩]
  negSeq _ := [⟨1 / 4, by norm_num, by norm_num⟩]
  posSeq_sorted _ := List.pairwise_singleton _ _
  length_neutral _ := rfl
  length_neg _ := rfl
  sum_le_one _ k := by fin_cases k; dsimp; norm_num

/-- Sharpness witness: a non-trim convex PFMS `D` with a trailing canonical bottom `(0, 0, 1)`
entry agrees layerwise with `pfmsConvexHull D hne` while having strictly greater sequence
length at `0`. -/
theorem exists_nonTrim_isConvexPFMS_hull_lt_length :
    ∃ (D : PictureFuzzyMultiset ℝ)
      (hne : {F : PictureFuzzyMultiset ℝ | IsConvexPFMS F ∧ D ≤ F}.Nonempty),
      IsConvexPFMS D ∧
      (∀ k : ℕ, (pfmsConvexHull D hne).layer k = D.layer k) ∧
      ((pfmsConvexHull D hne).posSeq 0).length < (D.posSeq 0).length := by
  have hD : IsConvexPFMS nonTrimConstPFMS := by
    rw [isConvexPFMS_iff]
    intro k
    rw [isConvexPFS_iff]
    intro x y lam
    rcases k with _ | _ | k <;> refine ⟨?_, ?_, ?_⟩ <;> simp [nonTrimConstPFMS, List.getD]
  have hT : IsConvexPFMS trimmedConstPFMS := by
    rw [isConvexPFMS_iff]
    intro k
    rw [isConvexPFS_iff]
    intro x y lam
    rcases k with _ | k <;> refine ⟨?_, ?_, ?_⟩ <;> simp [trimmedConstPFMS, List.getD]
  have hDT : nonTrimConstPFMS ≤ trimmedConstPFMS := by
    intro k x
    rcases k with _ | _ | k <;> refine ⟨?_, ?_, ?_⟩ <;>
      simp [nonTrimConstPFMS, trimmedConstPFMS, List.getD]
  have hne : {F : PictureFuzzyMultiset ℝ | IsConvexPFMS F ∧ nonTrimConstPFMS ≤ F}.Nonempty :=
    ⟨nonTrimConstPFMS, hD, le_rfl⟩
  have hlen_lt : ((pfmsConvexHull nonTrimConstPFMS hne).posSeq 0).length <
      (nonTrimConstPFMS.posSeq 0).length := by
    have : Nonempty {F : PictureFuzzyMultiset ℝ // IsConvexPFMS F ∧ nonTrimConstPFMS ≤ F} :=
      ⟨⟨nonTrimConstPFMS, hD, le_rfl⟩⟩
    rw [pfmsConvexHull, pfmsIInf_posSeq_length]
    exact lt_of_le_of_lt (Nat.sInf_le ⟨⟨trimmedConstPFMS, hT, hDT⟩,
      rfl⟩) (by norm_num [trimmedConstPFMS, nonTrimConstPFMS])
  exact ⟨nonTrimConstPFMS, hne, hD,
    pfms_le_and_le_iff.mp ⟨pfmsConvexHull_le_of_convex hne hD le_rfl, le_pfmsConvexHull hne⟩,
    hlen_lt⟩

end Witnesses

end Papers.arxiv_2603_22383
