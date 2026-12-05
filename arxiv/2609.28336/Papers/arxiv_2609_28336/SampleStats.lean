module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2609_28336.RStar

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sample Statistics and Empirical Quantile Functions on $\mathbb{R}_\star^n$

This module formalizes the observed sample statistics and empirical quantiles for
$Z_1, \dots, Z_n \in \mathbb{R}_\star$ in Section 2.2 and Section 3.1.2 of Ma, Verchand, Gao, and
Samworth (`arXiv:2609.28336v1`):

- `obsSet`: indices of non-missing entries.
- `Zmin`, `Zmax`: minimum and maximum observed real values (totalized to $\bot = -\infty$ and
  $\top = +\infty$ when all entries are $\star$).
- `pHat`, `xBar`, `pHatMinus`: observed fraction $\hat{p}_n$, observed mean $\bar{Z}_n$, and
  empirical Bernstein lower bound $\hat{p}_{n,\alpha}^-$.
- `empCdf`, `empSurv`: empirical sub-CDF and survival proportions.
- `QnMinus`, `QnPlus`: lower and upper empirical quantile functions $Q_n^-$ and $Q_n^+$, together
  with exact threshold equivalences `QnMinus_le_coe_iff` and `coe_lt_QnPlus_iff`, reflection
  symmetries, and measurability of all statistics.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_28336

section Statistics

variable {n : ℕ}

/-- Observed coordinate indices `{i : Fin n | (z i).isReal = true}`. -/
def obsSet (z : Fin n → RStar) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (z i).isReal

/-- Minimum observed entry $Z_{\min}$, equal to `⊥` ($-\infty$) when all entries are `star`. -/
def Zmin (z : Fin n → RStar) : EReal :=
  if h : (obsSet z).Nonempty then (((obsSet z).inf' h (fun i ↦ (z i).toReal) : ℝ) : EReal) else ⊥

/-- Maximum observed entry $Z_{\max}$, equal to `⊤` ($+\infty$) when all entries are `star`. -/
def Zmax (z : Fin n → RStar) : EReal :=
  if h : (obsSet z).Nonempty then (((obsSet z).sup' h (fun i ↦ (z i).toReal) : ℝ) : EReal) else ⊤

/-- Empirical fraction of non-missing observations $\hat{p}_n$. -/
def pHat (z : Fin n → RStar) : ℝ :=
  ((obsSet z).card : ℝ) / n

/-- Observed sample mean $\bar{Z}_n$ over non-missing entries (equal to `0` when all are `star`). -/
def xBar (z : Fin n → RStar) : ℝ :=
  (∑ i ∈ obsSet z, (z i).toReal) / ((obsSet z).card : ℝ)

/-- Empirical Bernstein lower confidence bound $\hat{p}_{n,\alpha}^-$ for `p = P(Z ≠ ★)`. -/
def pHatMinus (n : ℕ) (α : ℝ) (z : Fin n → RStar) : ℝ :=
  max (pHat z - Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) -
    3 * Real.log (6 / α) / n) 0

/-- Missing-data empirical sub-CDF $\hat{M}_n((-\infty, x])$. -/
def empCdf (z : Fin n → RStar) (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ (z i).isReal ∧ (z i).toReal ≤ x).card : ℝ) / n

/-- Missing-data empirical survival proportion $\hat{M}_n((x, \infty))$. -/
def empSurv (z : Fin n → RStar) (x : ℝ) : ℝ :=
  ((Finset.univ.filter fun i ↦ (z i).isReal ∧ x < (z i).toReal).card : ℝ) / n

/-- Lower empirical quantile function $Q_n^-(p)$. -/
def QnMinus (z : Fin n → RStar) (p : ℝ) : EReal :=
  if p ≤ pHat z then ((sInf ({x : ℝ | p ≤ empCdf z x} : Set ℝ) : ℝ) : EReal) else Zmax z

/-- Upper empirical quantile function $Q_n^+(p)$. -/
def QnPlus (z : Fin n → RStar) (p : ℝ) : EReal :=
  if p < pHat z then ((sInf ({x : ℝ | empSurv z x ≤ p} : Set ℝ) : ℝ) : EReal) else Zmin z

lemma obsSet_def (z : Fin n → RStar) :
    obsSet z = Finset.univ.filter fun i ↦ (z i).isReal := rfl

lemma Zmin_def (z : Fin n → RStar) :
    Zmin z = if h : (obsSet z).Nonempty then
      (((obsSet z).inf' h (fun i ↦ (z i).toReal) : ℝ) : EReal) else ⊥ := rfl

lemma Zmax_def (z : Fin n → RStar) :
    Zmax z = if h : (obsSet z).Nonempty then
      (((obsSet z).sup' h (fun i ↦ (z i).toReal) : ℝ) : EReal) else ⊤ := rfl

lemma pHat_def (z : Fin n → RStar) :
    pHat z = ((obsSet z).card : ℝ) / n := rfl

lemma xBar_def (z : Fin n → RStar) :
    xBar z = (∑ i ∈ obsSet z, (z i).toReal) / ((obsSet z).card : ℝ) := rfl

lemma pHatMinus_def (n : ℕ) (α : ℝ) (z : Fin n → RStar) :
    pHatMinus n α z = max (pHat z - Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) -
      3 * Real.log (6 / α) / n) 0 := rfl

lemma empCdf_def (z : Fin n → RStar) (x : ℝ) :
    empCdf z x = ((Finset.univ.filter fun i ↦ (z i).isReal ∧ (z i).toReal ≤ x).card : ℝ) / n := rfl

lemma empSurv_def (z : Fin n → RStar) (x : ℝ) :
    empSurv z x = ((Finset.univ.filter fun i ↦ (z i).isReal ∧ x < (z i).toReal).card : ℝ) / n := rfl

lemma QnMinus_def (z : Fin n → RStar) (p : ℝ) :
    QnMinus z p = if p ≤ pHat z then ((sInf ({x : ℝ | p ≤ empCdf z x} : Set ℝ) : ℝ) : EReal)
      else Zmax z := rfl

lemma QnPlus_def (z : Fin n → RStar) (p : ℝ) :
    QnPlus z p = if p < pHat z then ((sInf ({x : ℝ | empSurv z x ≤ p} : Set ℝ) : ℝ) : EReal)
      else Zmin z := rfl

@[simp]
lemma mem_obsSet {z : Fin n → RStar} {i : Fin n} : i ∈ obsSet z ↔ (z i).isReal = true := by
  simp [obsSet]

lemma pHat_nonneg (z : Fin n → RStar) : 0 ≤ pHat z := by
  unfold pHat; positivity

lemma pHat_le_one (z : Fin n → RStar) : pHat z ≤ 1 := by
  unfold pHat
  by_cases hn : n = 0
  · subst hn; simp
  · have hn0 : (0 : ℝ) < n := by positivity
    rw [div_le_one hn0]
    exact_mod_cast (Finset.card_le_univ (obsSet z)).trans (by simp)

lemma zero_le_pHatMinus (α : ℝ) (z : Fin n → RStar) : 0 ≤ pHatMinus n α z :=
  le_max_right _ _

lemma pHatMinus_le_pHat {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 6) (z : Fin n → RStar) :
    pHatMinus n α z ≤ pHat z := by
  unfold pHatMinus
  refine max_le ?_ (pHat_nonneg z)
  have hlog : 0 ≤ Real.log (6 / α) := Real.log_nonneg (by rw [le_div_iff₀ hα]; linarith)
  have hsqrt : 0 ≤ Real.sqrt (2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n) :=
    Real.sqrt_nonneg _
  have hterm : 0 ≤ 3 * Real.log (6 / α) / n := by positivity
  linarith

lemma pHatMinus_le_one {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 6) (z : Fin n → RStar) :
    pHatMinus n α z ≤ 1 :=
  (pHatMinus_le_pHat hα hα1 z).trans (pHat_le_one z)

lemma empCdf_nonneg (z : Fin n → RStar) (x : ℝ) : 0 ≤ empCdf z x := by
  unfold empCdf; positivity

lemma empSurv_nonneg (z : Fin n → RStar) (x : ℝ) : 0 ≤ empSurv z x := by
  unfold empSurv; positivity

lemma empCdf_add_empSurv (z : Fin n → RStar) (x : ℝ) :
    empCdf z x + empSurv z x = pHat z := by
  unfold empCdf empSurv pHat
  rw [← add_div, ← Nat.cast_add]
  congr 2
  have hdisj : Disjoint
      (Finset.univ.filter fun i ↦ (z i).isReal = true ∧ (z i).toReal ≤ x)
      (Finset.univ.filter fun i ↦ (z i).isReal = true ∧ x < (z i).toReal) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_obsSet]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases le_or_gt ((z i).toReal) x with hle | hlt
    · exact Or.inl ⟨h, hle⟩
    · exact Or.inr ⟨h, hlt⟩

lemma empCdf_le_pHat (z : Fin n → RStar) (x : ℝ) : empCdf z x ≤ pHat z := by
  linarith [empSurv_nonneg z x, empCdf_add_empSurv z x]

lemma empSurv_le_pHat (z : Fin n → RStar) (x : ℝ) : empSurv z x ≤ pHat z := by
  linarith [empCdf_nonneg z x, empCdf_add_empSurv z x]

lemma empCdf_mono (z : Fin n → RStar) : Monotone (empCdf z) := by
  intro a b hab
  unfold empCdf
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hi.2.trans hab⟩

lemma empSurv_anti (z : Fin n → RStar) : Antitone (empSurv z) := by
  intro a b hab
  unfold empSurv
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1, hab.trans_lt hi.2⟩

lemma Zmin_le_Zmax (z : Fin n → RStar) : Zmin z ≤ Zmax z := by
  unfold Zmin Zmax
  split_ifs with h
  · exact EReal.coe_le_coe_iff.mpr
      ((Finset.inf'_le (fun i ↦ (z i).toReal) h.choose_spec).trans
        (Finset.le_sup' (fun i ↦ (z i).toReal) h.choose_spec))
  · exact bot_le

lemma Zmax_le_coe_iff (z : Fin n → RStar) (a : ℝ) :
    Zmax z ≤ (a : EReal) ↔ (obsSet z).Nonempty ∧ ∀ i ∈ obsSet z, (z i).toReal ≤ a := by
  unfold Zmax
  split_ifs with h
  · rw [EReal.coe_le_coe_iff, Finset.sup'_le_iff]
    exact ⟨fun ha ↦ ⟨h, ha⟩, fun ha ↦ ha.2⟩
  · simp [h, not_le.mpr (EReal.coe_lt_top a)]

lemma coe_le_Zmin_iff (z : Fin n → RStar) (a : ℝ) :
    (a : EReal) ≤ Zmin z ↔ (obsSet z).Nonempty ∧ ∀ i ∈ obsSet z, a ≤ (z i).toReal := by
  unfold Zmin
  split_ifs with h
  · rw [EReal.coe_le_coe_iff, Finset.le_inf'_iff]
    exact ⟨fun ha ↦ ⟨h, ha⟩, fun ha ↦ ha.2⟩
  · simp [h]

lemma coe_lt_Zmin_iff (z : Fin n → RStar) (a : ℝ) :
    (a : EReal) < Zmin z ↔ (obsSet z).Nonempty ∧ ∀ i ∈ obsSet z, a < (z i).toReal := by
  unfold Zmin
  split_ifs with h
  · rw [EReal.coe_lt_coe_iff, Finset.lt_inf'_iff]
    exact ⟨fun ha ↦ ⟨h, ha⟩, fun ha ↦ ha.2⟩
  · simp [h]

private lemma empCdf_eventually_eq_right (z : Fin n → RStar) (x : ℝ) :
    ∃ δ > 0, ∀ y ∈ Set.Ico x (x + δ), empCdf z y = empCdf z x := by
  let S_gt := (obsSet z).filter fun i ↦ x < (z i).toReal
  by_cases hgt : S_gt.Nonempty
  · let m := S_gt.inf' hgt fun i ↦ (z i).toReal
    have hm_gt : x < m := (Finset.lt_inf'_iff hgt).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    refine ⟨m - x, sub_pos.mpr hm_gt, fun y hy ↦ ?_⟩
    unfold empCdf
    congr 1
    refine congrArg (fun k : ℕ ↦ (k : ℝ)) (congrArg Finset.card ?_)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hir, hiy⟩
      refine ⟨hir, ?_⟩
      by_contra hlt
      push Not at hlt
      have him : i ∈ S_gt := Finset.mem_filter.mpr ⟨mem_obsSet.mpr hir, hlt⟩
      have hmle : m ≤ (z i).toReal := Finset.inf'_le _ him
      linarith [hy.2]
    · rintro ⟨hir, hix⟩
      exact ⟨hir, hix.trans hy.1⟩
  · refine ⟨1, one_pos, fun y hy ↦ ?_⟩
    unfold empCdf
    congr 1
    refine congrArg (fun k : ℕ ↦ (k : ℝ)) (congrArg Finset.card ?_)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hir, -⟩
      refine ⟨hir, ?_⟩
      by_contra hlt
      push Not at hlt
      exact hgt ⟨i, Finset.mem_filter.mpr ⟨mem_obsSet.mpr hir, hlt⟩⟩
    · rintro ⟨hir, hix⟩
      exact ⟨hir, hix.trans hy.1⟩

private lemma empSurv_eventually_eq_right (z : Fin n → RStar) (x : ℝ) :
    ∃ δ > 0, ∀ y ∈ Set.Ico x (x + δ), empSurv z y = empSurv z x := by
  obtain ⟨δ, hδ, h⟩ := empCdf_eventually_eq_right z x
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  linarith [h y hy, empCdf_add_empSurv z y, empCdf_add_empSurv z x]

private lemma nonempty_and_bddBelow_empCdf_set {z : Fin n → RStar} {p : ℝ}
    (hp : 0 < p) (hle : p ≤ pHat z) :
    let S := {x : ℝ | p ≤ empCdf z x}
    S.Nonempty ∧ BddBelow S := by
  have hobs : (obsSet z).Nonempty := by
    by_contra hne
    have h0 : (obsSet z).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    simp [pHat, h0] at hle
    linarith
  let M := (obsSet z).sup' hobs fun i ↦ (z i).toReal
  let m := (obsSet z).inf' hobs fun i ↦ (z i).toReal
  refine ⟨⟨M, ?_⟩, ⟨m - 1, fun y hy ↦ ?_⟩⟩
  · have hsub : obsSet z = Finset.univ.filter fun i ↦ (z i).isReal = true ∧ (z i).toReal ≤ M := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_obsSet]
      exact ⟨fun hi ↦ ⟨hi, Finset.le_sup' (fun j ↦ (z j).toReal) (mem_obsSet.mpr hi)⟩,
        fun h ↦ h.1⟩
    have hcdf : empCdf z M = pHat z := by
      unfold empCdf pHat
      rw [hsub]
    change p ≤ empCdf z M
    rw [hcdf]
    exact hle
  · by_contra hlt
    push Not at hlt
    have hempty : (Finset.univ.filter fun i ↦ (z i).isReal = true ∧ (z i).toReal ≤ y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro i - ⟨hir, hiy⟩
      have hm : m ≤ (z i).toReal := Finset.inf'_le (fun j ↦ (z j).toReal) (mem_obsSet.mpr hir)
      linarith
    have hcdf0 : empCdf z y = 0 := by unfold empCdf; rw [hempty]; simp
    have hpy : p ≤ empCdf z y := hy
    linarith

private lemma nonempty_and_bddBelow_empSurv_set {z : Fin n → RStar} {p : ℝ}
    (hp0 : 0 ≤ p) (hlt : p < pHat z) :
    let T := {x : ℝ | empSurv z x ≤ p}
    T.Nonempty ∧ BddBelow T := by
  have hobs : (obsSet z).Nonempty := by
    by_contra hne
    have h0 : (obsSet z).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    simp [pHat, h0] at hlt
    linarith
  let M := (obsSet z).sup' hobs fun i ↦ (z i).toReal
  let m := (obsSet z).inf' hobs fun i ↦ (z i).toReal
  refine ⟨⟨M, ?_⟩, ⟨m, fun y hy ↦ ?_⟩⟩
  · have hempty : (Finset.univ.filter fun i ↦ (z i).isReal = true ∧ M < (z i).toReal) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro i - ⟨hir, hiM⟩
      have hi_le : (z i).toReal ≤ M := Finset.le_sup' (fun j ↦ (z j).toReal) (mem_obsSet.mpr hir)
      linarith
    have hsurv0 : empSurv z M = 0 := by unfold empSurv; rw [hempty]; simp
    change empSurv z M ≤ p
    rw [hsurv0]
    exact hp0
  · by_contra hym
    push Not at hym
    have hsub : obsSet z = Finset.univ.filter fun i ↦ (z i).isReal = true ∧ y < (z i).toReal := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_obsSet]
      exact ⟨fun hi ↦ ⟨hi, hym.trans_le (Finset.inf'_le (fun j ↦ (z j).toReal)
        (mem_obsSet.mpr hi))⟩, fun h ↦ h.1⟩
    have hsurv : empSurv z y = pHat z := by unfold empSurv pHat; rw [hsub]
    have hyT : empSurv z y ≤ p := hy
    linarith

/-- Exact lower-tail threshold characterization for `QnMinus`: for `0 < p`,
`Q_n^-(p) ≤ a` iff either `p ≤ pHat ∧ p ≤ empCdf z a` or `pHat < p ∧ Zmax ≤ a`. -/
theorem QnMinus_le_coe_iff {z : Fin n → RStar} {p : ℝ} (hp : 0 < p) (a : ℝ) :
    QnMinus z p ≤ (a : EReal) ↔ (p ≤ pHat z ∧ p ≤ empCdf z a) ∨ (pHat z < p ∧ Zmax z ≤ a) := by
  unfold QnMinus
  split_ifs with hle
  · rw [EReal.coe_le_coe_iff]
    obtain ⟨hne, hbdd⟩ := nonempty_and_bddBelow_empCdf_set hp hle
    have hs_mem : p ≤ empCdf z (sInf {x : ℝ | p ≤ empCdf z x}) := by
      obtain ⟨δ, hδ, hconst⟩ := empCdf_eventually_eq_right z (sInf {x : ℝ | p ≤ empCdf z x})
      obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
      have hy_ge : sInf {x : ℝ | p ≤ empCdf z x} ≤ y := csInf_le hbdd hy_mem
      have hy_eq : empCdf z y = empCdf z (sInf {x : ℝ | p ≤ empCdf z x}) := hconst y ⟨hy_ge, hy_lt⟩
      exact hy_eq ▸ hy_mem
    constructor
    · intro hs
      exact Or.inl ⟨hle, hs_mem.trans (empCdf_mono z hs)⟩
    · rintro (⟨-, ha⟩ | ⟨hlt, -⟩)
      · exact csInf_le hbdd ha
      · exact (lt_irrefl _ (hlt.trans_le hle)).elim
  · push Not at hle
    constructor
    · intro ha; exact Or.inr ⟨hle, ha⟩
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact (lt_irrefl _ (hle.trans_le h1)).elim
      · exact h2

/-- Exact upper-tail threshold characterization for `QnPlus`: for `0 ≤ p`,
`a < Q_n^+(p)` iff either `p < pHat ∧ p < empSurv z a` or `pHat ≤ p ∧ a < Zmin`. -/
theorem coe_lt_QnPlus_iff {z : Fin n → RStar} {p : ℝ} (hp : 0 ≤ p) (a : ℝ) :
    (a : EReal) < QnPlus z p ↔
      (p < pHat z ∧ p < empSurv z a) ∨ (pHat z ≤ p ∧ (a : EReal) < Zmin z) := by
  unfold QnPlus
  split_ifs with hlt
  · rw [EReal.coe_lt_coe_iff]
    obtain ⟨hne, hbdd⟩ := nonempty_and_bddBelow_empSurv_set hp hlt
    have hs_mem : empSurv z (sInf {x : ℝ | empSurv z x ≤ p}) ≤ p := by
      obtain ⟨δ, hδ, hconst⟩ := empSurv_eventually_eq_right z (sInf {x : ℝ | empSurv z x ≤ p})
      obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
      have hy_ge : sInf {x : ℝ | empSurv z x ≤ p} ≤ y := csInf_le hbdd hy_mem
      have hy_eq : empSurv z y = empSurv z (sInf {x : ℝ | empSurv z x ≤ p}) :=
        hconst y ⟨hy_ge, hy_lt⟩
      exact hy_eq ▸ hy_mem
    constructor
    · intro ha
      refine Or.inl ⟨hlt, ?_⟩
      by_contra hle
      push Not at hle
      have hcs : sInf {x : ℝ | empSurv z x ≤ p} ≤ a := csInf_le hbdd hle
      linarith
    · rintro (⟨-, ha⟩ | ⟨hle, -⟩)
      · refine lt_of_not_ge fun hle ↦ ?_
        have hanti : empSurv z a ≤ empSurv z (sInf {x : ℝ | empSurv z x ≤ p}) := empSurv_anti z hle
        linarith
      · exact (lt_irrefl _ (hlt.trans_le hle)).elim
  · push Not at hlt
    constructor
    · intro ha; exact Or.inr ⟨hlt, ha⟩
    · rintro (⟨h1, -⟩ | ⟨-, h2⟩)
      · exact (lt_irrefl _ (h1.trans_le hlt)).elim
      · exact h2

lemma Zmin_le_QnMinus (z : Fin n → RStar) {p : ℝ} (hp : 0 < p) :
    Zmin z ≤ QnMinus z p := by
  unfold QnMinus
  split_ifs with hle
  · obtain ⟨hne, hbdd⟩ := nonempty_and_bddBelow_empCdf_set hp hle
    have hobs : (obsSet z).Nonempty := by
      by_contra hem
      have h0 : (obsSet z).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
      simp [pHat, h0] at hle; linarith
    simp only [Zmin, hobs, ↓reduceDIte, EReal.coe_le_coe_iff]
    refine le_csInf hne fun (y : ℝ) hy ↦ ?_
    by_contra hlt
    push Not at hlt
    have hempty : (Finset.univ.filter fun i ↦ (z i).isReal = true ∧ (z i).toReal ≤ y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro i - ⟨hir, hiy⟩
      have hm : (obsSet z).inf' hobs (fun j ↦ (z j).toReal) ≤ (z i).toReal :=
        Finset.inf'_le _ (mem_obsSet.mpr hir)
      linarith
    have hcdf0 : empCdf z y = 0 := by unfold empCdf; rw [hempty]; simp
    have hpy : p ≤ empCdf z y := hy
    linarith
  · exact Zmin_le_Zmax z

lemma QnPlus_le_Zmax (z : Fin n → RStar) {p : ℝ} (hp : 0 ≤ p) :
    QnPlus z p ≤ Zmax z := by
  unfold QnPlus
  split_ifs with hlt
  · obtain ⟨hne, hbdd⟩ := nonempty_and_bddBelow_empSurv_set hp hlt
    have hobs : (obsSet z).Nonempty := by
      by_contra hem
      have h0 : (obsSet z).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
      simp [pHat, h0] at hlt; linarith
    simp only [Zmax, hobs, ↓reduceDIte, EReal.coe_le_coe_iff]
    refine csInf_le hbdd ?_
    have hempty : (Finset.univ.filter fun i ↦ (z i).isReal = true ∧
        (obsSet z).sup' hobs (fun j ↦ (z j).toReal) < (z i).toReal) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro i - ⟨hir, hiM⟩
      have hle := Finset.le_sup' (fun j ↦ (z j).toReal) (mem_obsSet.mpr hir)
      linarith
    have hsurv0 : empSurv z ((obsSet z).sup' hobs fun j ↦ (z j).toReal) = 0 := by
      unfold empSurv; rw [hempty]; simp
    change empSurv z ((obsSet z).sup' hobs fun j ↦ (z j).toReal) ≤ p
    rw [hsurv0]
    exact hp
  · exact Zmin_le_Zmax z

lemma QnPlus_le_QnMinus {z : Fin n → RStar} {p : ℝ} (hp : 0 < p) (hp1 : 1 / 2 ≤ p) :
    QnPlus z p ≤ QnMinus z p := by
  rcases lt_trichotomy p (pHat z) with hlt | heq | hgt
  · by_contra hq
    push Not at hq
    obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt hq
    rcases (coe_lt_QnPlus_iff hp.le (q : ℝ)).mp h2 with ⟨-, hsurv⟩ | ⟨hp_ge, -⟩
    · have hnot : ¬ (p ≤ empCdf z (q : ℝ)) := by
        linarith [empCdf_add_empSurv z (q : ℝ), pHat_le_one z]
      have hle_neg : ¬ QnMinus z p ≤ ((q : ℝ) : EReal) := by
        rw [QnMinus_le_coe_iff hp (q : ℝ)]
        rintro (⟨-, h2⟩ | ⟨h1', -⟩)
        · exact hnot h2
        · linarith
      exact hle_neg h1.le
    · linarith
  · have hqp : QnPlus z p = Zmin z := by
      unfold QnPlus; split_ifs with h <;> [linarith; rfl]
    rw [hqp]
    exact Zmin_le_QnMinus z hp
  · have hqp : QnPlus z p = Zmin z := by
      unfold QnPlus; split_ifs with h <;> [linarith; rfl]
    have hqm : QnMinus z p = Zmax z := by
      unfold QnMinus; split_ifs with h <;> [linarith; rfl]
    rw [hqp, hqm]
    exact Zmin_le_Zmax z

/-! ### Measurability of Sample Statistics -/

private lemma measurable_ofReal_apply (i : Fin n) :
    Measurable fun z : Fin n → RStar ↦ (z i).toReal :=
  RStar.measurable_toReal.comp (measurable_pi_apply i)

private lemma measurable_isReal_apply (i : Fin n) :
    Measurable fun z : Fin n → RStar ↦ (z i).isReal :=
  RStar.measurable_isReal.comp (measurable_pi_apply i)

private lemma measurableSet_obsSet_eq (S : Finset (Fin n)) :
    MeasurableSet {z : Fin n → RStar | obsSet z = S} := by
  have heq : {z : Fin n → RStar | obsSet z = S} =
      (⋂ i ∈ S, (fun z ↦ (z i).isReal) ⁻¹' {true}) ∩
      (⋂ i ∈ Sᶜ, (fun z ↦ (z i).isReal) ⁻¹' {false}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨fun i hi ↦ (mem_obsSet.mp hi), fun i hi ↦ ?_⟩
      cases h : (z i).isReal
      · rfl
      · exact (hi (mem_obsSet.mpr h)).elim
    · rintro ⟨ht, hf⟩
      ext i
      rw [mem_obsSet]
      by_cases hi : i ∈ S
      · simp [hi, ht i hi]
      · simp [hi, hf i hi]
  rw [heq]
  exact (MeasurableSet.biInter S.countable_toSet fun i _ ↦
      (measurable_isReal_apply i) (MeasurableSet.singleton true)).inter
    (MeasurableSet.biInter Sᶜ.countable_toSet fun i _ ↦
      (measurable_isReal_apply i) (MeasurableSet.singleton false))

lemma measurable_pHat : Measurable (pHat (n := n)) := by
  have heq : (pHat (n := n)) =
      fun z : Fin n → RStar ↦ (∑ i : Fin n, if (z i).isReal then (1 : ℝ) else 0) / n := by
    ext z
    unfold pHat obsSet
    rw [Finset.sum_boole]
  rw [heq]
  refine Measurable.div_const (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
  have hm : MeasurableSet {z : Fin n → RStar | (z i).isReal = true} :=
    (measurable_isReal_apply i) (MeasurableSet.singleton true)
  have hind : (fun z : Fin n → RStar ↦ if (z i).isReal = true then (1 : ℝ) else 0) =
      Set.indicator {z : Fin n → RStar | (z i).isReal = true} (fun _ ↦ (1 : ℝ)) := by
    ext z; simp [Set.indicator_apply]
  simpa [hind] using (measurable_const (a := (1 : ℝ))).indicator hm

lemma measurable_pHatMinus (α : ℝ) : Measurable (pHatMinus n α) := by
  unfold pHatMinus
  have hrad : Measurable fun z : Fin n → RStar ↦
      2 * pHat z * (1 - pHat z) * Real.log (6 / α) / n :=
    (((measurable_const.mul measurable_pHat).mul
      (measurable_const.sub measurable_pHat)).mul measurable_const).div_const _
  exact ((measurable_pHat.sub (Real.continuous_sqrt.measurable.comp hrad)).sub
    measurable_const).max measurable_const

lemma measurable_xBar : Measurable (xBar (n := n)) := by
  have heq : xBar (n := n) = fun z ↦
      (∑ i : Fin n, if (z i).isReal then (z i).toReal else 0) / ((obsSet z).card : ℝ) := by
    ext z
    unfold xBar
    congr 1
    rw [← Finset.sum_filter]
    rfl
  rw [heq]
  refine Measurable.div (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) ?_
  · have hmeas : MeasurableSet {z : Fin n → RStar | (z i).isReal = true} :=
      (measurable_isReal_apply i) (MeasurableSet.singleton true)
    have hind : (fun z : Fin n → RStar ↦ if (z i).isReal = true then (z i).toReal else 0) =
        Set.indicator {z : Fin n → RStar | (z i).isReal = true} (fun z ↦ (z i).toReal) := by
      ext z; simp [Set.indicator_apply]
    simpa [hind] using (measurable_ofReal_apply i).indicator hmeas
  · have hcard : (fun z : Fin n → RStar ↦ ((obsSet z).card : ℝ)) =
        fun z ↦ (n : ℝ) * pHat z := by
      ext z
      by_cases hn : n = 0
      · subst hn; simp [pHat, obsSet]
      · unfold pHat
        field_simp [Nat.cast_ne_zero.mpr hn]
    rw [hcard]
    exact measurable_const.mul measurable_pHat

lemma measurable_empCdf (x : ℝ) : Measurable (fun z : Fin n → RStar ↦ empCdf z x) := by
  have heq : (fun z : Fin n → RStar ↦ empCdf z x) = fun z ↦
      (∑ i : Fin n, if (z i).isReal ∧ (z i).toReal ≤ x then (1 : ℝ) else 0) / n := by
    ext z
    unfold empCdf
    rw [Finset.sum_boole]
  rw [heq]
  refine Measurable.div_const (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
  have hm : MeasurableSet {z : Fin n → RStar | (z i).isReal = true ∧ (z i).toReal ≤ x} :=
    ((measurable_isReal_apply i) (MeasurableSet.singleton true)).inter
      ((measurable_ofReal_apply i) measurableSet_Iic)
  have hind :
      (fun z : Fin n → RStar ↦ if (z i).isReal = true ∧ (z i).toReal ≤ x then (1 : ℝ) else 0) =
        Set.indicator {z | (z i).isReal = true ∧ (z i).toReal ≤ x} (fun _ ↦ (1 : ℝ)) := by
    ext z; simp [Set.indicator_apply]
  simpa [hind] using (measurable_const (a := (1 : ℝ))).indicator hm

lemma measurable_empSurv (x : ℝ) : Measurable (fun z : Fin n → RStar ↦ empSurv z x) := by
  have heq : (fun z : Fin n → RStar ↦ empSurv z x) = fun z ↦ pHat z - empCdf z x := by
    ext z; linarith [empCdf_add_empSurv z x]
  rw [heq]
  exact measurable_pHat.sub (measurable_empCdf x)

private lemma measurable_ereal_of_forall_le {Ω : Type*} [MeasurableSpace Ω] {f : Ω → EReal}
    (h : ∀ r : ℝ, MeasurableSet {ω | f ω ≤ (r : EReal)}) : Measurable f := by
  rw [BorelSpace.measurable_eq (α := EReal), borel_eq_generateFrom_Iic EReal]
  refine measurable_generateFrom ?_
  rintro _ ⟨t, rfl⟩
  change MeasurableSet {ω | f ω ≤ t}
  induction t using EReal.rec with
  | bot =>
    have heq : {ω | f ω ≤ ⊥} = ⋂ q : ℚ, {ω | f ω ≤ ((q : ℝ) : EReal)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, le_bot_iff]
      constructor
      · intro hbot q; rw [hbot]; exact bot_le
      · intro hq
        by_contra hne
        cases hfw : f ω using EReal.rec with
        | bot => exact hne hfw
        | coe r =>
          obtain ⟨q, hql⟩ := exists_rat_lt r
          have hqr := hq q
          rw [hfw, EReal.coe_le_coe_iff] at hqr
          linarith
        | top =>
          have h0 := hq 0
          rw [hfw] at h0
          exact not_le.mpr (EReal.coe_lt_top ((0 : ℚ) : ℝ)) h0
    rw [heq]
    exact MeasurableSet.iInter fun q ↦ h q
  | coe r => exact h r
  | top =>
    have heq : {ω | f ω ≤ ⊤} = Set.univ := by ext ω; simp
    rw [heq]
    exact MeasurableSet.univ

lemma measurable_Zmin : Measurable (Zmin (n := n)) := by
  refine measurable_ereal_of_forall_le fun r ↦ ?_
  have heq : {z : Fin n → RStar | Zmin z ≤ (r : EReal)} =
      ⋃ T : Finset (Fin n), {z | obsSet z = T} ∩
        if h : T.Nonempty then {z | T.inf' h (fun i ↦ (z i).toReal) ≤ r} else Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hz
      refine ⟨obsSet z, rfl, ?_⟩
      split_ifs with h
      · simpa [Zmin, h] using hz
      · exact Set.mem_univ _
    · rintro ⟨T, rfl, hT⟩
      by_cases h : (obsSet z).Nonempty
      · simp only [h, ↓reduceDIte, Set.mem_ofPred_eq] at hT
        simpa [Zmin, h] using hT
      · simp [Zmin, h]
  rw [heq]
  refine MeasurableSet.iUnion fun T ↦ (measurableSet_obsSet_eq T).inter ?_
  split_ifs with h
  · have hset : {z : Fin n → RStar | T.inf' h (fun i ↦ (z i).toReal) ≤ r} =
        ⋃ i ∈ T, {z : Fin n → RStar | (z i).toReal ≤ r} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ← not_lt, Finset.lt_inf'_iff]
      push Not
      simp only [exists_prop]
    rw [hset]
    exact MeasurableSet.biUnion T.countable_toSet fun i _ ↦
      (measurable_ofReal_apply i) measurableSet_Iic
  · exact MeasurableSet.univ

lemma measurable_Zmax : Measurable (Zmax (n := n)) := by
  refine measurable_ereal_of_forall_le fun r ↦ ?_
  have heq : {z : Fin n → RStar | Zmax z ≤ (r : EReal)} =
      ⋃ T : Finset (Fin n), {z | obsSet z = T} ∩
        if T.Nonempty then ⋂ i ∈ T, {z | (z i).toReal ≤ r} else ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    rw [Zmax_le_coe_iff]
    constructor
    · rintro ⟨hobs, hle⟩
      refine ⟨obsSet z, rfl, ?_⟩
      simp only [hobs, ↓reduceIte, Set.mem_iInter, Set.mem_ofPred_eq]
      exact hle
    · rintro ⟨T, rfl, hT⟩
      by_cases h : (obsSet z).Nonempty
      · simp only [h, ↓reduceIte, Set.mem_iInter, Set.mem_ofPred_eq] at hT
        exact ⟨h, hT⟩
      · simp [h] at hT
  rw [heq]
  refine MeasurableSet.iUnion fun T ↦ (measurableSet_obsSet_eq T).inter ?_
  split_ifs
  · exact MeasurableSet.biInter T.countable_toSet fun i _ ↦
      (measurable_ofReal_apply i) measurableSet_Iic
  · exact MeasurableSet.empty

lemma measurable_QnMinus {p : ℝ} (hp : 0 < p) :
    Measurable (fun z : Fin n → RStar ↦ QnMinus z p) := by
  refine measurable_ereal_of_forall_le fun r ↦ ?_
  have heq : {z : Fin n → RStar | QnMinus z p ≤ (r : EReal)} =
      ({z | p ≤ pHat z} ∩ {z | p ≤ empCdf z r}) ∪
      ({z | pHat z < p} ∩ {z | Zmax z ≤ (r : EReal)}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, QnMinus_le_coe_iff hp]
  rw [heq]
  exact ((measurable_pHat measurableSet_Ici).inter ((measurable_empCdf r) measurableSet_Ici)).union
    ((measurable_pHat measurableSet_Iio).inter (measurable_Zmax measurableSet_Iic))

lemma measurable_QnPlus {p : ℝ} (hp : 0 ≤ p) :
    Measurable (fun z : Fin n → RStar ↦ QnPlus z p) := by
  refine measurable_ereal_of_forall_le fun r ↦ ?_
  have heq : {z : Fin n → RStar | QnPlus z p ≤ (r : EReal)} =
      (({z | p < pHat z} ∩ {z | p < empSurv z r}) ∪
       ({z | pHat z ≤ p} ∩ {z | (r : EReal) < Zmin z}))ᶜ := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      ← coe_lt_QnPlus_iff hp r, not_lt]
  rw [heq]
  exact (((measurable_pHat measurableSet_Ioi).inter
      ((measurable_empSurv r) measurableSet_Ioi)).union
    ((measurable_pHat measurableSet_Iic).inter (measurable_Zmin measurableSet_Ioi))).compl

end Statistics

end Papers.arxiv_2609_28336
