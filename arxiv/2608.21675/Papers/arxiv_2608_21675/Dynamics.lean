module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaping Mao, "Dense ascending waves: A
   resolution of the Alon-Spencer conjecture", arXiv:2608.21675,
   https://arxiv.org/abs/2608.21675. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2608_21675.Waves

import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Right Projection and Phase-Space Shadow Dynamics

This module formalizes Section 2 of Yaping Mao's paper *Dense ascending
waves: A resolution of the Alon–Spencer conjecture* (`arXiv:2608.21675`): gaps of a nonempty finite
set $A \subseteq \mathbb{Z}$, right projection $R(z)$ and overshoot $\rho(z)$, the ascending-wave
projection criterion (Lemma 2.1, ), the phase-space shadow map $T$, and its
invertibility, Borel measurability, area preservation, and orbit rollback properties
(Proposition 2.2, ).

## Main declarations

* `Papers.arxiv_2608_21675.gapLefts`, `Papers.arxiv_2608_21675.gapRight`,
  `Papers.arxiv_2608_21675.gapInterval`, `Papers.arxiv_2608_21675.gapLength`: consecutive
  open-interval gaps $(a_r, a_{r+1})$ of a finite set $A \subseteq \mathbb{Z}$.
* `Papers.arxiv_2608_21675.rightProj`, `Papers.arxiv_2608_21675.overshoot`: right projection
  $R(z) = \min\{a \in A : a \ge z\}$ and overshoot $\rho(z) = R(z) - z$.
* `Papers.arxiv_2608_21675.rightProj_isAscendingWave`: Lemma 2.1.
* `Papers.arxiv_2608_21675.shadowDomain`, `Papers.arxiv_2608_21675.shadowCodomain`,
  `Papers.arxiv_2608_21675.shadowMap`, `Papers.arxiv_2608_21675.shadowInv`,
  `Papers.arxiv_2608_21675.shadowIter`, `Papers.arxiv_2608_21675.AdmitsLegalSteps`:
  phase-space shadow dynamics and legal iterates.
* `Papers.arxiv_2608_21675.shadowMap_bijOn`,
  `Papers.arxiv_2608_21675.shadowMap_measurePreserving`,
  `Papers.arxiv_2608_21675.shadowIter_measurePreserving`,
  `Papers.arxiv_2608_21675.shadowIter_rollback`: Proposition 2.2.

## Source correspondence

* Section 2: Lemma 2.1 and Proposition 2.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_21675

open MeasureTheory

/-! ### Gaps of a finite integer set -/

/-- Left endpoints of gaps of $A$: elements $a \in A$ that are not the maximum of $A$. -/
def gapLefts (A : Finset ℤ) : Finset ℤ :=
  A.filter fun a ↦ ∃ b ∈ A, a < b

lemma gapLefts_def (A : Finset ℤ) :
    gapLefts A = A.filter fun a ↦ ∃ b ∈ A, a < b :=
  rfl

@[simp]
lemma mem_gapLefts {A : Finset ℤ} {a : ℤ} :
    a ∈ gapLefts A ↔ a ∈ A ∧ ∃ b ∈ A, a < b := by
  simp [gapLefts]

lemma gapLefts_subset (A : Finset ℤ) : gapLefts A ⊆ A :=
  Finset.filter_subset _ A

/-- The right endpoint $a_{r+1}$ of the gap starting at $a_r \in \text{gapLefts } A$. -/
def gapRight (A : Finset ℤ) (a : ℤ) : ℤ :=
  if h : (A.filter fun b ↦ a < b).Nonempty then (A.filter fun b ↦ a < b).min' h else a

lemma gapRight_mem {A : Finset ℤ} {a : ℤ} (ha : a ∈ gapLefts A) :
    gapRight A a ∈ A := by
  obtain ⟨_, b, hbA, hab⟩ := mem_gapLefts.mp ha
  have hne : (A.filter fun x ↦ a < x).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbA, hab⟩⟩
  simp only [gapRight, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

lemma lt_gapRight {A : Finset ℤ} {a : ℤ} (ha : a ∈ gapLefts A) :
    a < gapRight A a := by
  obtain ⟨_, b, hbA, hab⟩ := mem_gapLefts.mp ha
  have hne : (A.filter fun x ↦ a < x).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbA, hab⟩⟩
  simp only [gapRight, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

lemma gapRight_le_of_lt {A : Finset ℤ} {a b : ℤ} (hbA : b ∈ A) (hab : a < b) :
    gapRight A a ≤ b := by
  have hne : (A.filter fun x ↦ a < x).Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbA, hab⟩⟩
  simp only [gapRight, dite_eq_left hne]
  exact Finset.min'_le _ b (Finset.mem_filter.mpr ⟨hbA, hab⟩)

lemma not_mem_of_lt_gapRight {A : Finset ℤ} {a x : ℤ}
    (hxA : x ∈ A) (hax : a < x) : gapRight A a ≤ x :=
  gapRight_le_of_lt hxA hax

/-- The open interval $(a_r, a_{r+1}) \subseteq \mathbb{R}$ corresponding to a gap left endpoint
$a_r \in \text{gapLefts } A$. -/
def gapInterval (A : Finset ℤ) (a : ℤ) : Set ℝ :=
  Set.Ioo (a : ℝ) (gapRight A a : ℝ)

lemma gapInterval_def (A : Finset ℤ) (a : ℤ) :
    gapInterval A a = Set.Ioo (a : ℝ) (gapRight A a : ℝ) :=
  rfl

/-- The integer length $|G| = a_{r+1} - a_r$ of the gap starting at $a_r$. -/
def gapLength (A : Finset ℤ) (a : ℤ) : ℤ :=
  gapRight A a - a

/-- The real length $|G| = (a_{r+1} : \mathbb{R}) - (a_r : \mathbb{R})$ of the gap starting at
$a_r$. -/
def gapLengthReal (A : Finset ℤ) (a : ℤ) : ℝ :=
  (gapRight A a : ℝ) - (a : ℝ)

lemma gapLengthReal_def (A : Finset ℤ) (a : ℤ) :
    gapLengthReal A a = (gapRight A a : ℝ) - (a : ℝ) :=
  rfl

lemma gapLengthReal_eq_cast (A : Finset ℤ) (a : ℤ) :
    gapLengthReal A a = (gapLength A a : ℝ) := by
  simp [gapLengthReal, gapLength]

lemma one_le_gapLength {A : Finset ℤ} {a : ℤ} (ha : a ∈ gapLefts A) :
    1 ≤ gapLength A a := by
  have hlt := lt_gapRight ha
  simp only [gapLength]
  omega

lemma zero_lt_gapLengthReal {A : Finset ℤ} {a : ℤ} (ha : a ∈ gapLefts A) :
    0 < gapLengthReal A a := by
  rw [gapLengthReal_eq_cast]
  have h1 := one_le_gapLength ha
  exact_mod_cast (show (0 : ℤ) < gapLength A a by omega)

lemma gapInterval_pairwiseDisjoint (A : Finset ℤ) :
    (gapLefts A : Set ℤ).PairwiseDisjoint (gapInterval A) := by
  intro a₁ ha₁ a₂ ha₂ hne
  simp only [Function.onFun, Set.disjoint_left]
  intro z hz₁ hz₂
  simp only [gapInterval, Set.mem_Ioo] at hz₁ hz₂
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · have hle : gapRight A a₁ ≤ a₂ := gapRight_le_of_lt (gapLefts_subset A ha₂) hlt
    have hleR : (gapRight A a₁ : ℝ) ≤ (a₂ : ℝ) := Int.cast_le.mpr hle
    linarith
  · exact hne rfl
  · have hle : gapRight A a₂ ≤ a₁ := gapRight_le_of_lt (gapLefts_subset A ha₁) hgt
    have hleR : (gapRight A a₂ : ℝ) ≤ (a₁ : ℝ) := Int.cast_le.mpr hle
    linarith

lemma gapLefts_eq_empty_of_card_le_one {A : Finset ℤ} (hcard : A.card ≤ 1) :
    gapLefts A = ∅ := by
  ext a
  simp only [mem_gapLefts, Finset.notMem_empty, iff_false, not_and, not_exists]
  intro ha b hb hab
  have h2 : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, ne_of_lt hab⟩
  omega

/-- Equation (`\eqref{eq:total-gap-length}`): the sum of all gap lengths of a nonempty finite set
$A \subseteq \mathbb{Z}$ equals $\max A - \min A$. -/
theorem sum_gapLength_eq {A : Finset ℤ} (hA : A.Nonempty) :
    ∑ a ∈ gapLefts A, gapLength A a = A.max' hA - A.min' hA := by
  induction hcard : A.card using Nat.strong_induction_on generalizing A with
  | ind k ih =>
    by_cases h1 : A.card ≤ 1
    · rw [gapLefts_eq_empty_of_card_le_one h1, Finset.sum_empty]
      have heq : A.max' hA = A.min' hA :=
        (Finset.card_le_one.mp h1) _ (Finset.max'_mem A hA) _ (Finset.min'_mem A hA)
      omega
    · set a₀ := A.min' hA
      have ha₀A : a₀ ∈ A := Finset.min'_mem A hA
      set A' := A.erase a₀
      have hA'_ne : A'.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha₀A]
        omega
      have ha₀_lt : ∀ b ∈ A', a₀ < b := by
        intro b hb
        have hbne : b ≠ a₀ := (Finset.mem_erase.mp hb).1
        have hbA : b ∈ A := (Finset.mem_erase.mp hb).2
        have hle : a₀ ≤ b := Finset.min'_le A b hbA
        exact lt_of_le_of_ne hle (Ne.symm hbne)
      have hgl : gapLefts A = insert a₀ (gapLefts A') := by
        ext x
        simp only [mem_gapLefts, Finset.mem_insert, A', Finset.mem_erase]
        constructor
        · rintro ⟨hxA, b, hbA, hxb⟩
          by_cases hxa : x = a₀
          · exact Or.inl hxa
          · refine Or.inr ⟨⟨hxa, hxA⟩, b, ⟨?_, hbA⟩, hxb⟩
            intro hba
            have hle : a₀ ≤ x := Finset.min'_le A x hxA
            omega
        · rintro (rfl | ⟨⟨_, hxA⟩, b, ⟨_, hbA⟩, hxb⟩)
          · exact ⟨ha₀A, A'.min' hA'_ne, (Finset.mem_erase.mp (Finset.min'_mem A' hA'_ne)).2,
              ha₀_lt _ (Finset.min'_mem A' hA'_ne)⟩
          · exact ⟨hxA, b, hbA, hxb⟩
      have ha₀_not_gl : a₀ ∉ gapLefts A' := by
        intro hmem
        have := (Finset.mem_erase.mp (gapLefts_subset A' hmem)).1
        exact this rfl
      have hgr_a₀ : gapRight A a₀ = A'.min' hA'_ne := by
        apply le_antisymm
        · exact gapRight_le_of_lt (Finset.mem_erase.mp (Finset.min'_mem A' hA'_ne)).2
            (ha₀_lt _ (Finset.min'_mem A' hA'_ne))
        · have ha₀_gl : a₀ ∈ gapLefts A := by
            rw [hgl]; exact Finset.mem_insert_self _ _
          have hmA := gapRight_mem ha₀_gl
          have hmlt := lt_gapRight ha₀_gl
          exact Finset.min'_le A' _ (Finset.mem_erase.mpr ⟨ne_of_gt hmlt, hmA⟩)
      have hgr_rest : ∀ x ∈ gapLefts A', gapRight A x = gapRight A' x := by
        intro x hx
        have hx' := Finset.mem_erase.mp (gapLefts_subset A' hx)
        apply le_antisymm
        · exact gapRight_le_of_lt (Finset.mem_erase.mp (gapRight_mem hx)).2 (lt_gapRight hx)
        · have hxA : x ∈ gapLefts A := by rw [hgl]; exact Finset.mem_insert_of_mem hx
          have hmA := gapRight_mem hxA
          have hmlt := lt_gapRight hxA
          have hmne : gapRight A x ≠ a₀ := by
            have := ha₀_lt x (gapLefts_subset A' hx)
            omega
          exact gapRight_le_of_lt (Finset.mem_erase.mpr ⟨hmne, hmA⟩) hmlt
      have hmax_eq : A.max' hA = A'.max' hA'_ne := by
        apply le_antisymm
        · by_cases hmax_a₀ : A.max' hA = a₀
          · have hb := Finset.min'_mem A' hA'_ne
            have h1 := ha₀_lt _ hb
            have h2 := Finset.le_max' A _ (Finset.mem_erase.mp hb).2
            omega
          · exact Finset.le_max' A' _ (Finset.mem_erase.mpr ⟨hmax_a₀, Finset.max'_mem A hA⟩)
        · exact Finset.le_max' A _ (Finset.mem_erase.mp (Finset.max'_mem A' hA'_ne)).2
      rw [hgl, Finset.sum_insert ha₀_not_gl]
      have hsum_rest : ∑ x ∈ gapLefts A', gapLength A x = ∑ x ∈ gapLefts A', gapLength A' x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        simp only [gapLength, hgr_rest x hx]
      rw [hsum_rest, ih A'.card (by rw [Finset.card_erase_of_mem ha₀A]; omega) hA'_ne rfl]
      simp only [gapLength, hgr_a₀, a₀]
      omega

/-! ### Right projection and overshoot -/

/-- The right projection $R(z) = \min \{a \in A : a \ge z\}$ of a real number $z$ onto $A$
(defined for $z \le \max A$; totalized to $0$ outside). -/
noncomputable def rightProj (A : Finset ℤ) (z : ℝ) : ℤ :=
  if h : (A.filter fun (a : ℤ) ↦ z ≤ (a : ℝ)).Nonempty then
    (A.filter fun (a : ℤ) ↦ z ≤ (a : ℝ)).min' h
  else 0

/-- The overshoot $\rho(z) = R(z) - z \in \mathbb{R}$. -/
noncomputable def overshoot (A : Finset ℤ) (z : ℝ) : ℝ :=
  (rightProj A z : ℝ) - z

lemma overshoot_def (A : Finset ℤ) (z : ℝ) :
    overshoot A z = (rightProj A z : ℝ) - z :=
  rfl

lemma rightProj_mem {A : Finset ℤ} (hA : A.Nonempty) {z : ℝ} (hz : z ≤ (A.max' hA : ℝ)) :
    rightProj A z ∈ A := by
  have hne : (A.filter fun (a : ℤ) ↦ z ≤ (a : ℝ)).Nonempty :=
    ⟨A.max' hA, Finset.mem_filter.mpr ⟨Finset.max'_mem A hA, hz⟩⟩
  simp only [rightProj, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1

lemma le_rightProj {A : Finset ℤ} (hA : A.Nonempty) {z : ℝ} (hz : z ≤ (A.max' hA : ℝ)) :
    z ≤ (rightProj A z : ℝ) := by
  have hne : (A.filter fun (a : ℤ) ↦ z ≤ (a : ℝ)).Nonempty :=
    ⟨A.max' hA, Finset.mem_filter.mpr ⟨Finset.max'_mem A hA, hz⟩⟩
  simp only [rightProj, dite_eq_left hne]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

lemma rightProj_le_of_mem {A : Finset ℤ} {a : ℤ} (ha : a ∈ A) {z : ℝ} (hza : z ≤ (a : ℝ)) :
    rightProj A z ≤ a := by
  have hne : (A.filter fun (x : ℤ) ↦ z ≤ (x : ℝ)).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨ha, hza⟩⟩
  simp only [rightProj, dite_eq_left hne]
  exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨ha, hza⟩)

lemma overshoot_nonneg {A : Finset ℤ} (hA : A.Nonempty) {z : ℝ} (hz : z ≤ (A.max' hA : ℝ)) :
    0 ≤ overshoot A z := by
  simp only [overshoot]
  linarith [le_rightProj hA hz]

lemma rightProj_eq_self {A : Finset ℤ} {a : ℤ} (ha : a ∈ A) :
    rightProj A (a : ℝ) = a := by
  apply le_antisymm
  · exact rightProj_le_of_mem ha le_rfl
  · have hle := le_rightProj ⟨a, ha⟩ (Int.cast_le.mpr (Finset.le_max' A a ha))
    exact Int.cast_le.mp hle

lemma overshoot_eq_zero_of_mem {A : Finset ℤ} {a : ℤ} (ha : a ∈ A) :
    overshoot A (a : ℝ) = 0 := by
  simp [overshoot, rightProj_eq_self ha]

lemma rightProj_eq_of_mem_gapInterval {A : Finset ℤ} {a : ℤ} (ha : a ∈ gapLefts A)
    {z : ℝ} (hz : z ∈ gapInterval A a) :
    rightProj A z = gapRight A a := by
  simp only [gapInterval, Set.mem_Ioo] at hz
  apply le_antisymm
  · exact rightProj_le_of_mem (gapRight_mem ha) (le_of_lt hz.2)
  · have hA : A.Nonempty := ⟨a, gapLefts_subset A ha⟩
    have hzmax : z ≤ (A.max' hA : ℝ) :=
      le_trans (le_of_lt hz.2) (Int.cast_le.mpr (Finset.le_max' A _ (gapRight_mem ha)))
    have hmA := rightProj_mem hA hzmax
    have hzm := le_rightProj hA hzmax
    have ham : a < rightProj A z := by
      have : (a : ℝ) < (rightProj A z : ℝ) := lt_of_lt_of_le hz.1 hzm
      exact Int.cast_lt.mp this
    exact gapRight_le_of_lt hmA ham

lemma overshoot_lt_gapLengthReal_of_mem {A : Finset ℤ} {a : ℤ} (ha : a ∈ gapLefts A)
    {z : ℝ} (hz : z ∈ gapInterval A a) :
    overshoot A z < gapLengthReal A a := by
  simp only [overshoot, rightProj_eq_of_mem_gapInterval ha hz, gapLengthReal]
  simp only [gapInterval, Set.mem_Ioo] at hz
  linarith

/-- Decomposition of a point $z \le \max A$: either $z \in A$, or $z < \min A$, or $z$ lies in a
unique gap interval $(a_r, a_{r+1})$ of $A$. -/
lemma trichotomy_le_max {A : Finset ℤ} (hA : A.Nonempty) {z : ℝ} (hz : z ≤ (A.max' hA : ℝ)) :
    (∃ a ∈ A, z = (a : ℝ)) ∨
    z < (A.min' hA : ℝ) ∨
    ∃ a ∈ gapLefts A, z ∈ gapInterval A a := by
  by_cases hlt_min : z < (A.min' hA : ℝ)
  · exact Or.inr (Or.inl hlt_min)
  · push Not at hlt_min
    set b := rightProj A z
    have hbA : b ∈ A := rightProj_mem hA hz
    have hzb : z ≤ (b : ℝ) := le_rightProj hA hz
    rcases eq_or_lt_of_le hzb with heq_b | hlt_b
    · exact Or.inl ⟨b, hbA, heq_b⟩
    · right; right
      have hbelow : (A.filter fun x ↦ x < b).Nonempty := by
        refine ⟨A.min' hA, Finset.mem_filter.mpr ⟨Finset.min'_mem A hA, ?_⟩⟩
        have : (A.min' hA : ℝ) < (b : ℝ) := lt_of_le_of_lt hlt_min hlt_b
        exact Int.cast_lt.mp this
      set a := (A.filter fun x ↦ x < b).max' hbelow
      have ha_mem := Finset.mem_filter.mp (Finset.max'_mem _ hbelow)
      have ha_gl : a ∈ gapLefts A := mem_gapLefts.mpr ⟨ha_mem.1, b, hbA, ha_mem.2⟩
      have hgr_eq : gapRight A a = b := by
        apply le_antisymm
        · exact gapRight_le_of_lt hbA ha_mem.2
        · by_contra hlt_gr
          push Not at hlt_gr
          have hgr_le_a : gapRight A a ≤ a :=
            Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨gapRight_mem ha_gl, hlt_gr⟩)
          have := lt_gapRight ha_gl
          omega
      have haz : (a : ℝ) < z := by
        by_contra hza
        push Not at hza
        have hb_le_a : b ≤ a := rightProj_le_of_mem ha_mem.1 hza
        omega
      refine ⟨a, ha_gl, ?_⟩
      simp only [gapInterval, hgr_eq, Set.mem_Ioo]
      exact ⟨haz, hlt_b⟩

lemma rightProj_measurable (A : Finset ℤ) : Measurable (rightProj A) := by
  have h_eq : rightProj A = fun z : ℝ ↦
      ∑ a ∈ A, if (z ≤ (a : ℝ) ∧ ∀ b ∈ A, b < a → (b : ℝ) < z) then a else 0 := by
    ext z
    by_cases hne : (A.filter fun (a : ℤ) ↦ z ≤ (a : ℝ)).Nonempty
    · have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      set m := (A.filter fun (a : ℤ) ↦ z ≤ (a : ℝ)).min' hne
      have hrp : rightProj A z = m := by
        simp only [rightProj, dite_eq_left hne, m]
      rw [hrp, Finset.sum_eq_single m]
      · rw [ite_eq_left]
        refine ⟨hmin_mem.2, fun b hb hbm ↦ ?_⟩
        by_contra hle
        push Not at hle
        have hle_m : m ≤ b := Finset.min'_le _ b (Finset.mem_filter.mpr ⟨hb, hle⟩)
        omega
      · intro a ha hne_am
        rw [ite_eq_right]
        rintro ⟨hza, hmin⟩
        have hm_le : m ≤ a := Finset.min'_le _ a (Finset.mem_filter.mpr ⟨ha, hza⟩)
        have hlt : m < a := lt_of_le_of_ne hm_le (Ne.symm hne_am)
        have := hmin m hmin_mem.1 hlt
        linarith [hmin_mem.2]
      · intro hm_not
        exact absurd hmin_mem.1 hm_not
    · have hrp : rightProj A z = 0 := by simp [rightProj, dite_eq_right hne]
      rw [hrp, Finset.sum_eq_zero]
      intro a ha
      rw [ite_eq_right]
      rintro ⟨hza, _⟩
      exact hne ⟨a, Finset.mem_filter.mpr ⟨ha, hza⟩⟩
  rw [h_eq]
  refine Finset.measurable_sum A fun a _ ↦ ?_
  have hs : MeasurableSet {z : ℝ | z ≤ (a : ℝ) ∧ ∀ b ∈ A, b < a → (b : ℝ) < z} := by
    have hset : {z : ℝ | z ≤ (a : ℝ) ∧ ∀ b ∈ A, b < a → (b : ℝ) < z} =
        Set.Iic (a : ℝ) ∩ ⋂ b ∈ A.filter (· < a), Set.Ioi (b : ℝ) := by
      ext z
      simp [Set.mem_Iic, Set.mem_Ioi]
    rw [hset]
    refine MeasurableSet.inter measurableSet_Iic ?_
    exact Finset.measurableSet_biInter _ fun _ _ ↦ measurableSet_Ioi
  exact Measurable.ite hs measurable_const measurable_const

lemma overshoot_measurable (A : Finset ℤ) : Measurable (overshoot A) :=
  (measurable_from_top.comp (rightProj_measurable A)).sub measurable_id

/-! ### Lemma 2.1: Ascending-wave projection criterion -/

/-- **Lemma 2.1**: if $u_0 < u_1 < \cdots < u_L \le \max A$ have
strictly increasing right projections $R(u_t)$ and consecutive differences satisfying
$d_t - d_{t-1} = 2\rho(u_t)$, then $R(u_0), \ldots, R(u_L)$ forms an ascending wave. -/
theorem rightProj_isAscendingWave {A : Finset ℤ} (hA : A.Nonempty) {L : ℕ}
    {u : ℕ → ℝ}
    (hu_dom : ∀ t ≤ L, u t ≤ (A.max' hA : ℝ))
    (hR_mono : ∀ t < L, rightProj A (u t) < rightProj A (u (t + 1)))
    (hdiff : ∀ t : ℕ, 1 ≤ t → t < L →
      (u (t + 1) - u t) - (u t - u (t - 1)) = 2 * overshoot A (u t)) :
    IsAscendingWave (List.ofFn fun t : Fin (L + 1) ↦ rightProj A (u t)) := by
  refine isAscendingWave_ofFn _ (fun i ↦ hR_mono i.1 i.2) (fun i hi ↦ ?_)
  have hi1 : i + 1 ≤ L := by omega
  have hi2 : i + 2 ≤ L := by omega
  have hdiff_i := hdiff (i + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hdiff_i
  have h_rho0 : 0 ≤ overshoot A (u i) := overshoot_nonneg hA (hu_dom i (by omega))
  have h_rho2 : 0 ≤ overshoot A (u (i + 2)) := overshoot_nonneg hA (hu_dom (i + 2) hi2)
  have h_algebra :
      ((rightProj A (u (i + 2)) : ℝ) - (rightProj A (u (i + 1)) : ℝ)) -
        ((rightProj A (u (i + 1)) : ℝ) - (rightProj A (u i) : ℝ)) =
        overshoot A (u (i + 2)) + overshoot A (u i) := by
    simp only [overshoot] at hdiff_i ⊢
    linarith
  have h_real_le :
      (rightProj A (u (i + 1)) : ℝ) - (rightProj A (u i) : ℝ) ≤
        (rightProj A (u (i + 2)) : ℝ) - (rightProj A (u (i + 1)) : ℝ) := by
    linarith
  exact_mod_cast h_real_le

/-! ### Phase-space shadow map and Proposition 2.2 -/

/-- Domain $\mathcal{D} = \{(u, d) \in \mathbb{R}^2 : u + d \le \max A\}$ of the shadow map. -/
def shadowDomain (A : Finset ℤ) (hA : A.Nonempty) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 + p.2 ≤ (A.max' hA : ℝ)}

lemma shadowDomain_def (A : Finset ℤ) (hA : A.Nonempty) :
    shadowDomain A hA = {p : ℝ × ℝ | p.1 + p.2 ≤ (A.max' hA : ℝ)} :=
  rfl

lemma mem_shadowDomain {A : Finset ℤ} {hA : A.Nonempty} {p : ℝ × ℝ} :
    p ∈ shadowDomain A hA ↔ p.1 + p.2 ≤ (A.max' hA : ℝ) :=
  Iff.rfl

/-- Codomain $\mathcal{X} = (-\infty, \max A] \times \mathbb{R}$ of the shadow map. -/
def shadowCodomain (A : Finset ℤ) (hA : A.Nonempty) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ≤ (A.max' hA : ℝ)}

/-- The shadow map $T(u, d) = (u + d,\ d + 2\rho(u + d))$. -/
noncomputable def shadowMap (A : Finset ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, p.2 + 2 * overshoot A (p.1 + p.2))

lemma shadowMap_def (A : Finset ℤ) (p : ℝ × ℝ) :
    shadowMap A p = (p.1 + p.2, p.2 + 2 * overshoot A (p.1 + p.2)) :=
  rfl

/-- The inverse shadow map $T^{-1}(z, e) = (z - e + 2\rho(z),\ e - 2\rho(z))$. -/
noncomputable def shadowInv (A : Finset ℤ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 - q.2 + 2 * overshoot A q.1, q.2 - 2 * overshoot A q.1)

/-- The $r$th iterate $T^r$ of the shadow map. -/
noncomputable def shadowIter (A : Finset ℤ) (r : ℕ) : ℝ × ℝ → ℝ × ℝ :=
  (shadowMap A)^[r]

lemma shadowIter_zero (A : Finset ℤ) (p : ℝ × ℝ) :
    shadowIter A 0 p = p :=
  rfl

lemma shadowIter_succ (A : Finset ℤ) (r : ℕ) (p : ℝ × ℝ) :
    shadowIter A (r + 1) p = shadowMap A (shadowIter A r p) :=
  Function.iterate_succ_apply' (shadowMap A) r p

/-- A phase point $p$ admits $r$ legal applications of $T$ if $T^j p \in \mathcal{D}$ for all
$0 \le j < r$. -/
def AdmitsLegalSteps (A : Finset ℤ) (hA : A.Nonempty) (r : ℕ) (p : ℝ × ℝ) : Prop :=
  ∀ j < r, shadowIter A j p ∈ shadowDomain A hA

lemma admitsLegalSteps_iff (A : Finset ℤ) (hA : A.Nonempty) (r : ℕ) (p : ℝ × ℝ) :
    AdmitsLegalSteps A hA r p ↔ ∀ j < r, shadowIter A j p ∈ shadowDomain A hA :=
  Iff.rfl

lemma admitsLegalSteps_zero (A : Finset ℤ) (hA : A.Nonempty) (p : ℝ × ℝ) :
    AdmitsLegalSteps A hA 0 p :=
  fun _ hj ↦ absurd hj (Nat.not_lt_zero _)

lemma admitsLegalSteps_succ {A : Finset ℤ} {hA : A.Nonempty} {r : ℕ} {p : ℝ × ℝ} :
    AdmitsLegalSteps A hA (r + 1) p ↔
      AdmitsLegalSteps A hA r p ∧ shadowIter A r p ∈ shadowDomain A hA := by
  constructor
  · intro h
    exact ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h r (Nat.lt_succ_self r)⟩
  · rintro ⟨hr, hlast⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact hr j hlt
    · exact hlast

lemma shadowMap_left_inv (A : Finset ℤ) (p : ℝ × ℝ) :
    shadowInv A (shadowMap A p) = p := by
  ext
  · simp [shadowMap, shadowInv]
    ring
  · simp [shadowMap, shadowInv]

lemma shadowMap_right_inv (A : Finset ℤ) (q : ℝ × ℝ) :
    shadowMap A (shadowInv A q) = q := by
  ext
  · simp [shadowMap, shadowInv]
  · have h1 : q.1 - q.2 + 2 * overshoot A q.1 + (q.2 - 2 * overshoot A q.1) = q.1 := by ring
    simp only [shadowMap, shadowInv, h1]
    ring

/-- Global measurable equivalence realizing $T$ and $T^{-1}$ on $\mathbb{R}^2$. -/
noncomputable def shadowMeasurableEquiv (A : Finset ℤ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := shadowMap A
  invFun := shadowInv A
  left_inv := shadowMap_left_inv A
  right_inv := shadowMap_right_inv A
  measurable_toFun := by
    unfold shadowMap
    exact (measurable_fst.add measurable_snd).prodMk
      (measurable_snd.add (measurable_const.mul ((overshoot_measurable A).comp
        (measurable_fst.add measurable_snd))))
  measurable_invFun := by
    unfold shadowInv
    exact ((measurable_fst.sub measurable_snd).add
      (measurable_const.mul ((overshoot_measurable A).comp measurable_fst))).prodMk
      (measurable_snd.sub (measurable_const.mul ((overshoot_measurable A).comp measurable_fst)))

private def verticalShearEquiv (f : ℝ → ℝ) (hf : Measurable f) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1, p.2 + f p.1)
  invFun q := (q.1, q.2 - f q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := measurable_fst.prodMk (measurable_snd.add (hf.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub (hf.comp measurable_fst))

private lemma verticalShearEquiv_measurePreserving (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurePreserving (verticalShearEquiv f hf) volume volume := by
  refine ⟨(verticalShearEquiv f hf).measurable, ?_⟩
  rw [Measure.volume_eq_prod]
  ext E hE
  rw [Measure.map_apply (verticalShearEquiv f hf).measurable hE,
    Measure.prod_apply ((verticalShearEquiv f hf).measurable hE),
    Measure.prod_apply hE]
  refine lintegral_congr fun x ↦ ?_
  have hpre : Prod.mk x ⁻¹' (verticalShearEquiv f hf ⁻¹' E) =
      (fun y : ℝ ↦ y + f x) ⁻¹' (Prod.mk x ⁻¹' E) := by
    ext y
    simp [verticalShearEquiv]
  rw [hpre]
  exact (measurePreserving_add_right volume (f x)).measure_preimage
    ((measurable_prodMk_left hE).nullMeasurableSet)

private lemma horizontalShear_measurePreserving :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2)) volume volume := by
  have hcomp : (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2)) =
      Prod.swap ∘ (verticalShearEquiv id measurable_id) ∘ Prod.swap := by
    ext p <;> simp [verticalShearEquiv]
  rw [hcomp]
  exact Measure.measurePreserving_swap.comp
    ((verticalShearEquiv_measurePreserving id measurable_id).comp Measure.measurePreserving_swap)

/-- **Proposition 2.2 — bijection**: $T$ is a bijection from
$\mathcal{D}$ onto $\mathcal{X}$ with inverse $T^{-1}$. -/
theorem shadowMap_bijOn (A : Finset ℤ) (hA : A.Nonempty) :
    Set.BijOn (shadowMap A) (shadowDomain A hA) (shadowCodomain A hA) := by
  refine ⟨fun p hp ↦ ?_, fun p₁ _ p₂ _ h ↦ ?_, fun q hq ↦ ?_⟩
  · simp only [shadowDomain, Set.mem_ofPred_eq] at hp
    simpa [shadowCodomain, shadowMap] using hp
  · calc
      p₁ = shadowInv A (shadowMap A p₁) := (shadowMap_left_inv A p₁).symm
      _ = shadowInv A (shadowMap A p₂) := by rw [h]
      _ = p₂ := shadowMap_left_inv A p₂
  · simp only [shadowCodomain, Set.mem_ofPred_eq] at hq
    refine ⟨shadowInv A q, ?_, shadowMap_right_inv A q⟩
    have hsum : (shadowInv A q).1 + (shadowInv A q).2 = q.1 := by
      simp [shadowInv]
    simpa [shadowDomain, hsum] using hq

/-- **Proposition 2.2 — Borel measurability**: both $T$ and $T^{-1}$
are Borel measurable. -/
theorem shadowMap_measurable (A : Finset ℤ) : Measurable (shadowMap A) :=
  (shadowMeasurableEquiv A).measurable

theorem shadowInv_measurable (A : Finset ℤ) : Measurable (shadowInv A) :=
  (shadowMeasurableEquiv A).symm.measurable

/-- **Proposition 2.2 — area preservation**: $T$ preserves two-dimensional
Lebesgue measure. -/
theorem shadowMap_measurePreserving (A : Finset ℤ) :
    MeasurePreserving (shadowMap A) volume volume := by
  have hcomp : shadowMap A =
      (verticalShearEquiv (fun z ↦ 2 * overshoot A z)
        (measurable_const.mul (overshoot_measurable A))) ∘
      (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2)) := by
    ext p <;> simp [shadowMap, verticalShearEquiv]
  rw [hcomp]
  exact (verticalShearEquiv_measurePreserving _ _).comp horizontalShear_measurePreserving

/-- **Proposition 2.2 — iterated area preservation**: every iterate $T^r$
preserves two-dimensional Lebesgue measure, Borel measurability, and Lebesgue measurability. -/
theorem shadowIter_measurePreserving (A : Finset ℤ) (r : ℕ) :
    MeasurePreserving (shadowIter A r) volume volume := by
  induction r with
  | zero => exact MeasurePreserving.id volume
  | succ r ih =>
    rw [shadowIter, Function.iterate_succ']
    exact (shadowMap_measurePreserving A).comp ih

theorem shadowMap_image_measurableSet (A : Finset ℤ) {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) : MeasurableSet (shadowMap A '' B) := by
  have himg : shadowMap A '' B = (shadowMeasurableEquiv A).symm ⁻¹' B :=
    (shadowMeasurableEquiv A).image_eq_preimage_symm B
  rw [himg]
  exact (shadowMeasurableEquiv A).symm.measurable hB

theorem shadowIter_image_measurableSet (A : Finset ℤ) (r : ℕ) {B : Set (ℝ × ℝ)}
    (hB : MeasurableSet B) : MeasurableSet (shadowIter A r '' B) := by
  induction r with
  | zero => simpa [shadowIter] using hB
  | succ r ih =>
    have himg : shadowIter A (r + 1) '' B = shadowMap A '' (shadowIter A r '' B) := by
      rw [shadowIter, Function.iterate_succ', Set.image_comp]
      rfl
    rw [himg]
    exact shadowMap_image_measurableSet A ih

theorem shadowMap_image_volume (A : Finset ℤ) (B : Set (ℝ × ℝ)) :
    volume (shadowMap A '' B) = volume B := by
  have hpre : shadowMap A ⁻¹' (shadowMap A '' B) = B :=
    (shadowMeasurableEquiv A).injective.preimage_image B
  calc
    volume (shadowMap A '' B) = volume (shadowMap A ⁻¹' (shadowMap A '' B)) :=
      ((shadowMap_measurePreserving A).measure_preimage_emb
        (shadowMeasurableEquiv A).measurableEmbedding _).symm
    _ = volume B := by rw [hpre]

theorem shadowIter_image_volume (A : Finset ℤ) (r : ℕ) (B : Set (ℝ × ℝ)) :
    volume (shadowIter A r '' B) = volume B := by
  induction r with
  | zero => simp [shadowIter]
  | succ r ih =>
    have himg : shadowIter A (r + 1) '' B = shadowMap A '' (shadowIter A r '' B) := by
      rw [shadowIter, Function.iterate_succ', Set.image_comp]
      rfl
    rw [himg, shadowMap_image_volume, ih]

/-- **Proposition 2.2 — rollback**: if $s \ge t \ge 0$ and
$T^t p = T^s p'$, then $p = T^{s - t} p'$. -/
theorem shadowIter_rollback (A : Finset ℤ) {t s : ℕ} (hts : t ≤ s) {p p' : ℝ × ℝ}
    (heq : shadowIter A t p = shadowIter A s p') :
    p = shadowIter A (s - t) p' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hts
  simp only [Nat.add_sub_cancel_left]
  induction t generalizing p with
  | zero =>
    simpa [shadowIter] using heq
  | succ t ih =>
    have hstep : shadowMap A (shadowIter A t p) = shadowMap A (shadowIter A (t + k) p') := by
      have h1 : shadowIter A (t + 1) p = shadowMap A (shadowIter A t p) := by
        simp [shadowIter, Function.iterate_succ_apply']
      have h2 : shadowIter A (t + 1 + k) p' = shadowMap A (shadowIter A (t + k) p') := by
        have hidx : t + 1 + k = (t + k) + 1 := by omega
        rw [hidx]
        simp [shadowIter, Function.iterate_succ_apply']
      rw [← h1, ← h2]
      exact heq
    have hprev : shadowIter A t p = shadowIter A (t + k) p' := by
      calc
        shadowIter A t p = shadowInv A (shadowMap A (shadowIter A t p)) :=
          (shadowMap_left_inv A _).symm
        _ = shadowInv A (shadowMap A (shadowIter A (t + k) p')) := by rw [hstep]
        _ = shadowIter A (t + k) p' := shadowMap_left_inv A _
    exact ih (by omega) hprev

end Papers.arxiv_2608_21675
