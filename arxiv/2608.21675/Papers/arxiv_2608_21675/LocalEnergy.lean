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

public import Papers.arxiv_2608_21675.Dynamics

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Local Square-Energy Packing and Deterministic Local Waves

This module formalizes Section 3 of Yaping Mao's paper *Dense ascending
waves: A resolution of the Alon–Spencer conjecture* (`arXiv:2608.21675`): short-gap square
energy $\mathcal{E}_D^{<}(I)$, the local window $J = [y, y + 20DL]$, the initial phase box
$\mathcal{R}_0 = [y + D/2, y + D] \times [10D, 11D]$, active hitting sets $H_t(G)$, the
single-gap packing estimate (Lemma 3.1, ), and the local square-energy
wave existence theorem (Theorem 3.2, ).

## Main declarations

* `Papers.arxiv_2608_21675.localWindowConst`, `Papers.arxiv_2608_21675.energyEps`: the local
  constants $C_{\mathrm{loc}} = 20$ and $\varepsilon = 1/40$.
* `Papers.arxiv_2608_21675.shortGapEnergy`: the short-gap square energy
  $\mathcal{E}_D^{<}(I) = \sum_{G \cap I \ne \emptyset,\, |G| < D} |G|^2 / D$.
* `Papers.arxiv_2608_21675.localWindow`, `Papers.arxiv_2608_21675.initialBox`,
  `Papers.arxiv_2608_21675.legalSet`, `Papers.arxiv_2608_21675.accumOvershoot`,
  `Papers.arxiv_2608_21675.activeHitSet`: phase-space objects for the local analysis.
* `Papers.arxiv_2608_21675.single_gap_packing`: Lemma 3.1.
* `Papers.arxiv_2608_21675.exists_local_ascending_wave`: Theorem 3.2.

## Source correspondence

* Section 3: Lemma 3.1 and Theorem 3.2.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_21675

open MeasureTheory

/-! ### Local constants and short-gap square energy -/

/-- Local window constant $C_{\mathrm{loc}} = 20$ (`\eqref{eq:local-constants}`). -/
def localWindowConst : ℝ := 20

lemma localWindowConst_def : localWindowConst = 20 := rfl

/-- Local energy threshold $\varepsilon = 1 / 40$ (`\eqref{eq:local-constants}`). -/
noncomputable def energyEps : ℝ := 1 / 40

lemma energyEps_def : energyEps = 1 / 40 := rfl

/-- Short-gap square energy $\mathcal{E}_D^{<}(I) = \sum_{G \cap I \ne \emptyset,\, |G| < D}
\frac{|G|^2}{D}$ (`\eqref{eq:short-gap-energy}`). -/
noncomputable def shortGapEnergy (A : Finset ℤ) (D : ℝ) (I : Set ℝ) : ℝ :=
  by
    classical
    exact ∑ a ∈ (gapLefts A).filter fun a ↦
      (gapInterval A a ∩ I).Nonempty ∧ gapLengthReal A a < D,
      (gapLengthReal A a) ^ 2 / D

lemma shortGapEnergy_def (A : Finset ℤ) (D : ℝ) (I : Set ℝ) :
    shortGapEnergy A D I =
      by
        classical
        exact ∑ a ∈ (gapLefts A).filter fun a ↦
          (gapInterval A a ∩ I).Nonempty ∧ gapLengthReal A a < D,
          (gapLengthReal A a) ^ 2 / D :=
  rfl

lemma shortGapEnergy_nonneg (A : Finset ℤ) {D : ℝ} (hD : 0 ≤ D) (I : Set ℝ) :
    0 ≤ shortGapEnergy A D I := by
  classical
  unfold shortGapEnergy
  refine Finset.sum_nonneg fun a _ ↦ ?_
  positivity

lemma shortGapEnergy_mono (A : Finset ℤ) {D : ℝ} (hD : 0 ≤ D) {I₁ I₂ : Set ℝ}
    (hsub : I₁ ⊆ I₂) :
    shortGapEnergy A D I₁ ≤ shortGapEnergy A D I₂ := by
  classical
  unfold shortGapEnergy
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ ?_) (fun a _ _ ↦ by positivity)
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, ⟨ha.2.1.mono (Set.inter_subset_inter_right _ hsub), ha.2.2⟩⟩

lemma shortGapEnergy_eq_sum_of_lt (A : Finset ℤ) (D : ℝ) (I : Set ℝ)
    (hlt : ∀ a ∈ gapLefts A, (gapInterval A a ∩ I).Nonempty → gapLengthReal A a < D) :
    shortGapEnergy A D I =
      by
        classical
        exact ∑ a ∈ (gapLefts A).filter fun a ↦ (gapInterval A a ∩ I).Nonempty,
          (gapLengthReal A a) ^ 2 / D := by
  classical
  unfold shortGapEnergy
  congr 1
  ext a
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, hlt a h.1 h.2⟩⟩

/-! ### Local window, initial box, accumulated overshoot, and active hitting sets -/

/-- The local window $J = [y, y + 20 D L]$. -/
def localWindow (y : ℤ) (D : ℝ) (L : ℕ) : Set ℝ :=
  Set.Icc (y : ℝ) ((y : ℝ) + localWindowConst * D * (L : ℝ))

lemma localWindow_def (y : ℤ) (D : ℝ) (L : ℕ) :
    localWindow y D L = Set.Icc (y : ℝ) ((y : ℝ) + localWindowConst * D * (L : ℝ)) :=
  rfl

/-- The initial phase box $\mathcal{R}_0 = [y + D / 2, y + D] \times [10 D, 11 D]$. -/
noncomputable def initialBox (y : ℤ) (D : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc ((y : ℝ) + D / 2) ((y : ℝ) + D) ×ˢ Set.Icc (10 * D) (11 * D)

lemma initialBox_measurableSet (y : ℤ) (D : ℝ) : MeasurableSet (initialBox y D) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Equation (`\eqref{eq:box-area}`): the area of $\mathcal{R}_0$ is $D^2 / 2$. -/
lemma initialBox_volume (y : ℤ) {D : ℝ} (hD : 0 ≤ D) :
    volume (initialBox y D) = ENNReal.ofReal (D ^ 2 / 2) := by
  rw [initialBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- The set $\mathcal{L}_t \subseteq \mathcal{R}_0$ of initial phase points admitting $t$ legal
applications of $T$. -/
noncomputable def legalSet (A : Finset ℤ) (hA : A.Nonempty) (y : ℤ) (D : ℝ) (t : ℕ) :
    Set (ℝ × ℝ) :=
  {p ∈ initialBox y D | AdmitsLegalSteps A hA t p}

lemma legalSet_zero (A : Finset ℤ) (hA : A.Nonempty) (y : ℤ) (D : ℝ) :
    legalSet A hA y D 0 = initialBox y D := by
  ext p
  simp [legalSet, admitsLegalSteps_zero]

lemma legalSet_subset_initialBox (A : Finset ℤ) (hA : A.Nonempty) (y : ℤ) (D : ℝ) (t : ℕ) :
    legalSet A hA y D t ⊆ initialBox y D :=
  fun _ hp ↦ hp.1

lemma legalSet_anti {A : Finset ℤ} {hA : A.Nonempty} {y : ℤ} {D : ℝ} {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) :
    legalSet A hA y D t₂ ⊆ legalSet A hA y D t₁ :=
  fun _ hp ↦ ⟨hp.1, fun j hj ↦ hp.2 j (lt_of_lt_of_le hj hle)⟩

lemma legalSet_measurableSet (A : Finset ℤ) (hA : A.Nonempty) (y : ℤ) (D : ℝ) (t : ℕ) :
    MeasurableSet (legalSet A hA y D t) := by
  have hset : legalSet A hA y D t =
      initialBox y D ∩ ⋂ j ∈ Finset.range t, shadowIter A j ⁻¹' shadowDomain A hA := by
    ext p
    simp [legalSet, admitsLegalSteps_iff]
  rw [hset]
  refine (initialBox_measurableSet y D).inter (Finset.measurableSet_biInter _ fun j _ ↦ ?_)
  have hdom : MeasurableSet (shadowDomain A hA) :=
    measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  exact (shadowIter_measurePreserving A j).measurable hdom

/-- Accumulated overshoot $S_t(p) = \sum_{r=1}^t \rho(u_r(p))$ with $S_0(p) = 0$. -/
noncomputable def accumOvershoot (A : Finset ℤ) (t : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 t, overshoot A (shadowIter A r p).1

lemma accumOvershoot_zero (A : Finset ℤ) (p : ℝ × ℝ) :
    accumOvershoot A 0 p = 0 := by
  simp [accumOvershoot]

lemma accumOvershoot_succ (A : Finset ℤ) (t : ℕ) (p : ℝ × ℝ) :
    accumOvershoot A (t + 1) p = accumOvershoot A t p + overshoot A (shadowIter A (t + 1) p).1 := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : t + 1 ∉ Finset.Icc 1 t := by simp
  simp only [accumOvershoot, hIcc, Finset.sum_insert hnot]
  ring

lemma accumOvershoot_measurable (A : Finset ℤ) (t : ℕ) :
    Measurable (accumOvershoot A t) := by
  unfold accumOvershoot
  refine Finset.measurable_sum _ fun r _ ↦ ?_
  exact (overshoot_measurable A).comp
    (measurable_fst.comp (shadowIter_measurePreserving A r).measurable)

/-- Active hitting set $H_t(G) = \{p \in \mathcal{L}_{t-1} : S_{t-1}(p) < D,\,
u_{t-1}(p) + d_{t-1}(p) \in G\}$ for a gap starting at $a \in \text{gapLefts } A$. -/
noncomputable def activeHitSet (A : Finset ℤ) (hA : A.Nonempty) (y : ℤ) (D : ℝ)
    (t : ℕ) (a : ℤ) : Set (ℝ × ℝ) :=
  {p ∈ legalSet A hA y D (t - 1) |
    accumOvershoot A (t - 1) p < D ∧
    (shadowIter A (t - 1) p).1 + (shadowIter A (t - 1) p).2 ∈ gapInterval A a}

lemma activeHitSet_measurableSet (A : Finset ℤ) (hA : A.Nonempty) (y : ℤ) (D : ℝ)
    (t : ℕ) (a : ℤ) :
    MeasurableSet (activeHitSet A hA y D t a) := by
  have hset : activeHitSet A hA y D t a =
      legalSet A hA y D (t - 1) ∩
      {p | accumOvershoot A (t - 1) p < D} ∩
      ((fun p ↦ (shadowIter A (t - 1) p).1 + (shadowIter A (t - 1) p).2) ⁻¹' gapInterval A a) := by
    ext p
    simp only [activeHitSet, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    tauto
  rw [hset]
  refine ((legalSet_measurableSet A hA y D (t - 1)).inter
    (measurableSet_lt (accumOvershoot_measurable A (t - 1)) measurable_const)).inter ?_
  have hsum_meas : Measurable fun p : ℝ × ℝ ↦
      (shadowIter A (t - 1) p).1 + (shadowIter A (t - 1) p).2 :=
    (measurable_fst.comp (shadowIter_measurePreserving A (t - 1)).measurable).add
      (measurable_snd.comp (shadowIter_measurePreserving A (t - 1)).measurable)
  exact hsum_meas measurableSet_Ioo

/-! ### Orbit algebraic identities and active-window estimate -/

lemma shadowIter_succ_fst (A : Finset ℤ) (r : ℕ) (p : ℝ × ℝ) :
    (shadowIter A (r + 1) p).1 = (shadowIter A r p).1 + (shadowIter A r p).2 := by
  rw [shadowIter_succ, shadowMap_def]

lemma shadowIter_succ_snd (A : Finset ℤ) (r : ℕ) (p : ℝ × ℝ) :
    (shadowIter A (r + 1) p).2 =
      (shadowIter A r p).2 + 2 * overshoot A (shadowIter A (r + 1) p).1 := by
  rw [shadowIter_succ, shadowMap_def]

/-- Equation (`\eqref{eq:d-sum}`): $d_r = d_0 + 2 S_r$. -/
lemma shadowIter_snd_eq (A : Finset ℤ) (r : ℕ) (p : ℝ × ℝ) :
    (shadowIter A r p).2 = p.2 + 2 * accumOvershoot A r p := by
  induction r with
  | zero => simp [shadowIter_zero, accumOvershoot_zero]
  | succ r ih =>
    rw [shadowIter_succ_snd, ih, accumOvershoot_succ]
    ring

lemma shadowIter_fst_eq (A : Finset ℤ) (r : ℕ) (p : ℝ × ℝ) :
    (shadowIter A r p).1 = p.1 + ∑ j ∈ Finset.range r, (shadowIter A j p).2 := by
  induction r with
  | zero => simp [shadowIter_zero]
  | succ r ih =>
    rw [shadowIter_succ_fst, ih, Finset.sum_range_succ]
    ring

lemma shadowIter_fst_ge_of_nonneg (A : Finset ℤ) {r : ℕ} {p : ℝ × ℝ}
    (hd_nonneg : ∀ j < r, 0 ≤ (shadowIter A j p).2) :
    p.1 ≤ (shadowIter A r p).1 := by
  rw [shadowIter_fst_eq]
  have hsum : 0 ≤ ∑ j ∈ Finset.range r, (shadowIter A j p).2 :=
    Finset.sum_nonneg fun j hj ↦ hd_nonneg j (Finset.mem_range.mp hj)
  linarith

/-- Active-window estimate: any active step starting from $\mathcal{R}_0$ lands inside $J$, is
legal, has overshoot $< D$, and keeps $d_t \in [10D, 15D)$. -/
theorem active_window_estimate {A : Finset ℤ} (hA : A.Nonempty) {y : ℤ} (hyA : y ∈ A)
    {D : ℝ} (hD : 2 ≤ D) {L : ℕ} (hL : 1 ≤ L)
    (hJ_dom : localWindow y D L ⊆ Set.Iic (A.max' hA : ℝ))
    (hJ_short : ∀ a ∈ gapLefts A, (gapInterval A a ∩ localWindow y D L).Nonempty →
      gapLengthReal A a < D)
    {t : ℕ} (ht1 : 1 ≤ t) (htL : t ≤ L) {p : ℝ × ℝ}
    (hp_legal : p ∈ legalSet A hA y D (t - 1))
    (hp_act : accumOvershoot A (t - 1) p < D) :
    (shadowIter A t p).1 ∈ Set.Ioo (y : ℝ) ((y : ℝ) + localWindowConst * D * (L : ℝ)) ∧
    p ∈ legalSet A hA y D t ∧
    0 ≤ overshoot A (shadowIter A t p).1 ∧
    overshoot A (shadowIter A t p).1 < D ∧
    10 * D ≤ (shadowIter A t p).2 ∧
    (shadowIter A t p).2 < 15 * D := by
  have hp_box := hp_legal.1
  simp only [initialBox, Set.mem_prod, Set.mem_Icc] at hp_box
  have hD_pos : 0 < D := by linarith
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h_rho_nonneg : ∀ r ≤ t - 1, 0 ≤ overshoot A (shadowIter A r p).1 := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hu0 : (shadowIter A 0 p).1 ∈ localWindow y D L := by
        simp only [shadowIter_zero, localWindow, localWindowConst, Set.mem_Icc]
        constructor <;> nlinarith
      exact overshoot_nonneg hA (hJ_dom hu0)
    · have hdom_prev : shadowIter A (r - 1) p ∈ shadowDomain A hA :=
        hp_legal.2 (r - 1) (by omega)
      have hur_eq : (shadowIter A r p).1 =
          (shadowIter A (r - 1) p).1 + (shadowIter A (r - 1) p).2 := by
        have hr_idx : (r - 1) + 1 = r := by omega
        conv_lhs => rw [← hr_idx, shadowIter_succ_fst]
      rw [hur_eq]
      exact overshoot_nonneg hA hdom_prev
  have hS_mono : ∀ r ≤ t - 1, accumOvershoot A r p ≤ accumOvershoot A (t - 1) p := by
    intro r hr
    unfold accumOvershoot
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hr) ?_
    intro j hj _
    exact h_rho_nonneg j (Finset.mem_Icc.mp hj).2
  have hd_bounds : ∀ r ≤ t - 1, 10 * D ≤ (shadowIter A r p).2 ∧ (shadowIter A r p).2 < 13 * D := by
    intro r hr
    rw [shadowIter_snd_eq]
    have hSr_nonneg : 0 ≤ accumOvershoot A r p := by
      unfold accumOvershoot
      refine Finset.sum_nonneg fun j hj ↦ h_rho_nonneg j (le_trans (Finset.mem_Icc.mp hj).2 hr)
    have hSr_lt : accumOvershoot A r p < D := lt_of_le_of_lt (hS_mono r hr) hp_act
    constructor <;> linarith [hp_box.2.1, hp_box.2.2]
  have hut_eq : (shadowIter A t p).1 = p.1 + ∑ r ∈ Finset.range t, (shadowIter A r p).2 := by
    rw [shadowIter_fst_eq]
  have hut_lo : (y : ℝ) < (shadowIter A t p).1 := by
    rw [hut_eq]
    have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range t, (shadowIter A r p).2 := by
      refine Finset.sum_nonneg fun r hr ↦ ?_
      have hr' := Finset.mem_range.mp hr
      linarith [(hd_bounds r (by omega)).1]
    linarith [hp_box.1.1]
  have hut_hi : (shadowIter A t p).1 < (y : ℝ) + localWindowConst * D * (L : ℝ) := by
    rw [hut_eq]
    have hsum_lt : ∑ r ∈ Finset.range t, (shadowIter A r p).2 ≤ (t : ℝ) * (13 * D) := by
      calc
        ∑ r ∈ Finset.range t, (shadowIter A r p).2 ≤ ∑ _r ∈ Finset.range t, (13 * D) :=
          Finset.sum_le_sum fun r hr ↦ le_of_lt (hd_bounds r (by
            have := Finset.mem_range.mp hr; omega)).2
        _ = (t : ℝ) * (13 * D) := by simp
    have ht_le_L : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast htL
    simp only [localWindowConst]
    nlinarith [hp_box.1.2]
  have hut_in_J : (shadowIter A t p).1 ∈ localWindow y D L :=
    ⟨le_of_lt hut_lo, le_of_lt hut_hi⟩
  have hut_le_max : (shadowIter A t p).1 ≤ (A.max' hA : ℝ) := hJ_dom hut_in_J
  have hp_legal_t : p ∈ legalSet A hA y D t := by
    have ht_idx : (t - 1) + 1 = t := by omega
    rw [← ht_idx]
    refine ⟨hp_box, admitsLegalSteps_succ.mpr ⟨hp_legal.2, ?_⟩⟩
    have hsum_eq : (shadowIter A (t - 1) p).1 + (shadowIter A (t - 1) p).2 =
        (shadowIter A t p).1 := by
      conv_rhs => rw [← ht_idx, shadowIter_succ_fst]
    simpa [mem_shadowDomain, hsum_eq] using hut_le_max
  have h_rho_t_nonneg : 0 ≤ overshoot A (shadowIter A t p).1 := overshoot_nonneg hA hut_le_max
  have h_rho_t_lt : overshoot A (shadowIter A t p).1 < D := by
    rcases trichotomy_le_max hA hut_le_max with ⟨a, haA, ha_eq⟩ | hlt_min | ⟨a, ha_gl, ha_int⟩
    · rw [ha_eq, overshoot_eq_zero_of_mem haA]
      exact hD_pos
    · have hmin_le_y : (A.min' hA : ℝ) ≤ (y : ℝ) := Int.cast_le.mpr (Finset.min'_le A y hyA)
      linarith
    · have hne : (gapInterval A a ∩ localWindow y D L).Nonempty :=
        ⟨(shadowIter A t p).1, ha_int, hut_in_J⟩
      exact lt_trans (overshoot_lt_gapLengthReal_of_mem ha_gl ha_int) (hJ_short a ha_gl hne)
  have hdt_lo : 10 * D ≤ (shadowIter A t p).2 := by
    have ht_idx : (t - 1) + 1 = t := by omega
    conv_rhs => rw [← ht_idx, shadowIter_succ_snd, ht_idx]
    linarith [(hd_bounds (t - 1) le_rfl).1]
  have hdt_hi : (shadowIter A t p).2 < 15 * D := by
    have ht_idx : (t - 1) + 1 = t := by omega
    conv_lhs => rw [← ht_idx, shadowIter_succ_snd, ht_idx]
    linarith [(hd_bounds (t - 1) le_rfl).2]
  exact ⟨⟨hut_lo, hut_hi⟩, hp_legal_t, h_rho_t_nonneg, h_rho_t_lt, hdt_lo, hdt_hi⟩

/-! ### Lemma 3.1: Single-gap packing estimate -/

/-- **Lemma 3.1**: every gap $G$ intersecting $J$ satisfies
$\sum_{t=1}^L \lambda_2(H_t(G)) \le 5 D |G|$. -/
theorem single_gap_packing {A : Finset ℤ} (hA : A.Nonempty) {y : ℤ} (hyA : y ∈ A)
    {D : ℝ} (hD : 2 ≤ D) {L : ℕ} (hL : 1 ≤ L)
    (hJ_dom : localWindow y D L ⊆ Set.Iic (A.max' hA : ℝ))
    (hJ_short : ∀ a ∈ gapLefts A, (gapInterval A a ∩ localWindow y D L).Nonempty →
      gapLengthReal A a < D)
    {a : ℤ} (ha : a ∈ gapLefts A) :
    ∑ t ∈ Finset.Icc 1 L, volume (activeHitSet A hA y D t a) ≤
      ENNReal.ofReal (5 * D * gapLengthReal A a) := by
  have hD_pos : 0 < D := by linarith
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have h_sub_strip : ∀ t ∈ Finset.Icc 1 L,
      shadowIter A t '' activeHitSet A hA y D t a ⊆
        gapInterval A a ×ˢ Set.Ico (10 * D) (15 * D) := by
    intro t ht
    simp only [Finset.mem_Icc] at ht
    rintro q ⟨p, hp, rfl⟩
    have hact := active_window_estimate hA hyA hD hL hJ_dom hJ_short ht.1 ht.2 hp.1 hp.2.1
    have ht_idx : (t - 1) + 1 = t := by omega
    have hu_eq : (shadowIter A t p).1 =
        (shadowIter A (t - 1) p).1 + (shadowIter A (t - 1) p).2 := by
      conv_lhs => rw [← ht_idx, shadowIter_succ_fst]
    refine ⟨?_, ⟨hact.2.2.2.2.1, hact.2.2.2.2.2⟩⟩
    rw [hu_eq]
    exact hp.2.2
  have h_disj : (Finset.Icc 1 L : Set ℕ).PairwiseDisjoint
      fun t ↦ shadowIter A t '' activeHitSet A hA y D t a := by
    suffices h_lt : ∀ t₁ ∈ Finset.Icc 1 L, ∀ t₂ ∈ Finset.Icc 1 L, t₁ < t₂ →
        Disjoint (shadowIter A t₁ '' activeHitSet A hA y D t₁ a)
          (shadowIter A t₂ '' activeHitSet A hA y D t₂ a) by
      intro t₁ ht₁ t₂ ht₂ hne
      rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
      · exact h_lt t₁ ht₁ t₂ ht₂ h12
      · exact absurd rfl hne
      · exact (h_lt t₂ ht₂ t₁ ht₁ h21).symm
    intro t₁ ht₁ t₂ ht₂ h12
    simp only [Finset.mem_Icc] at ht₁ ht₂
    rw [Set.disjoint_left]
    rintro q ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hq_eq⟩
    have hp₁_box := hp₁.1.1
    have hp₂_box := hp₂.1.1
    simp only [initialBox, Set.mem_prod, Set.mem_Icc] at hp₁_box hp₂_box
    have hact₂ := active_window_estimate hA hyA hD hL hJ_dom hJ_short ht₂.1 ht₂.2 hp₂.1 hp₂.2.1
    have hp₁_rb : p₁ = shadowIter A (t₂ - t₁) p₂ :=
      shadowIter_rollback A (le_of_lt h12) hq_eq.symm
    have hd_nonneg : ∀ j < t₂ - t₁, 0 ≤ (shadowIter A j p₂).2 := by
      intro j hj
      have hj_le : j ≤ t₂ - 1 := by omega
      have h_rho_nonneg : ∀ r ≤ j, 0 ≤ overshoot A (shadowIter A r p₂).1 := by
        intro r hr
        have hur_le : (shadowIter A r p₂).1 ≤ (A.max' hA : ℝ) := by
          rcases Nat.eq_zero_or_pos r with rfl | hr_pos
          · have hu0 : (shadowIter A 0 p₂).1 ∈ localWindow y D L := by
              simp only [shadowIter_zero, localWindow, localWindowConst, Set.mem_Icc]
              constructor <;> nlinarith
            exact hJ_dom hu0
          · have hdom_prev := hact₂.2.1.2 (r - 1) (by omega)
            have hur_eq : (shadowIter A r p₂).1 =
                (shadowIter A (r - 1) p₂).1 + (shadowIter A (r - 1) p₂).2 := by
              have hr_idx : (r - 1) + 1 = r := by omega
              conv_lhs => rw [← hr_idx, shadowIter_succ_fst]
            simpa [mem_shadowDomain, hur_eq] using hdom_prev
        exact overshoot_nonneg hA hur_le
      rw [shadowIter_snd_eq]
      have hSj : 0 ≤ accumOvershoot A j p₂ := by
        unfold accumOvershoot
        exact Finset.sum_nonneg fun r hr ↦ h_rho_nonneg r (Finset.mem_Icc.mp hr).2
      linarith [hp₂_box.2.1]
    have h_u1_ge : p₂.1 + (shadowIter A 0 p₂).2 ≤ (shadowIter A (t₂ - t₁) p₂).1 := by
      rw [shadowIter_fst_eq]
      have hdiff_pos : 1 ≤ t₂ - t₁ := by omega
      have hsplit : ∑ j ∈ Finset.range (t₂ - t₁), (shadowIter A j p₂).2 =
          (shadowIter A 0 p₂).2 + ∑ j ∈ Finset.Ico 1 (t₂ - t₁), (shadowIter A j p₂).2 := by
        rw [← Finset.sum_range_add_sum_Ico _ hdiff_pos, Finset.range_one, Finset.sum_singleton]
      have htail : 0 ≤ ∑ j ∈ Finset.Ico 1 (t₂ - t₁), (shadowIter A j p₂).2 :=
        Finset.sum_nonneg fun j hj ↦ hd_nonneg j (Finset.mem_Ico.mp hj).2
      linarith
    have hu0_p2 : (shadowIter A 0 p₂).2 = p₂.2 := by simp [shadowIter_zero]
    have hp1_fst : p₁.1 = (shadowIter A (t₂ - t₁) p₂).1 := congrArg Prod.fst hp₁_rb
    linarith [hp₁_box.1.2, hp₂_box.1.1, hp₂_box.2.1]
  have h_meas : ∀ t ∈ Finset.Icc 1 L,
      MeasurableSet (shadowIter A t '' activeHitSet A hA y D t a) :=
    fun t _ ↦ shadowIter_image_measurableSet A t (activeHitSet_measurableSet A hA y D t a)
  calc
    ∑ t ∈ Finset.Icc 1 L, volume (activeHitSet A hA y D t a) =
        ∑ t ∈ Finset.Icc 1 L, volume (shadowIter A t '' activeHitSet A hA y D t a) := by
      refine Finset.sum_congr rfl fun t _ ↦ (shadowIter_image_volume A t _).symm
    _ = volume (⋃ t ∈ Finset.Icc 1 L, shadowIter A t '' activeHitSet A hA y D t a) :=
      (measure_biUnion_finset h_disj h_meas).symm
    _ ≤ volume (gapInterval A a ×ˢ Set.Ico (10 * D) (15 * D)) :=
      measure_mono (Set.iUnion₂_subset h_sub_strip)
    _ = ENNReal.ofReal (5 * D * gapLengthReal A a) := by
      have hlen_pos := zero_lt_gapLengthReal ha
      simp only [gapLengthReal_def] at hlen_pos ⊢
      rw [gapInterval_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
        Real.volume_Ico, ← ENNReal.ofReal_mul (by linarith)]
      congr 1
      ring

/-! ### Theorem 3.2: Local square-energy wave theorem -/

/-- **Theorem 3.2**: if $D \ge 2$, $L \ge 1$, $y \in A$,
$J = [y, y + 20DL] \subseteq (-\infty, \max A]$, every gap intersecting $J$ has length $< D$,
and $\mathcal{E}_D^{<}(J) \le \varepsilon D = D / 40$, then $A$ contains an ascending wave
$y = x_{-1} < x_0 < x_1 < \cdots < x_L$ of length $L + 2$ satisfying
$D / 2 \le x_0 - y < 2 D$ and $9 D \le x_{t+1} - x_t \le 14 D$ ($0 \le t < L$). -/
theorem exists_local_ascending_wave {A : Finset ℤ} (hA : A.Nonempty) {y : ℤ} (hyA : y ∈ A)
    {D : ℝ} (hD : 2 ≤ D) {L : ℕ} (hL : 1 ≤ L)
    (hJ_dom : localWindow y D L ⊆ Set.Iic (A.max' hA : ℝ))
    (hJ_short : ∀ a ∈ gapLefts A, (gapInterval A a ∩ localWindow y D L).Nonempty →
      gapLengthReal A a < D)
    (h_energy : shortGapEnergy A D (localWindow y D L) ≤ energyEps * D) :
    ∃ x : Fin (L + 2) → ℤ,
      (∀ i : Fin (L + 2), x i ∈ A) ∧
      x 0 = y ∧
      IsAscendingWave (List.ofFn x) ∧
      D / 2 ≤ (x 1 : ℝ) - (y : ℝ) ∧
      (x 1 : ℝ) - (y : ℝ) < 2 * D ∧
      ∀ t : Fin L,
        9 * D ≤ (x t.succ.succ : ℝ) - (x t.succ.castSucc : ℝ) ∧
        (x t.succ.succ : ℝ) - (x t.succ.castSucc : ℝ) ≤ 14 * D := by
  classical
  have hD_pos : 0 < D := by linarith
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  let activeSum : ℝ × ℝ → ℝ := fun p ↦
    ∑ t ∈ Finset.Icc 1 L,
      if (p ∈ legalSet A hA y D (t - 1) ∧ accumOvershoot A (t - 1) p < D) then
        overshoot A (shadowIter A t p).1
      else 0
  let stoppedCost : ℝ × ℝ → ℝ := fun p ↦ min D (activeSum p)
  have h_step_nonneg : ∀ t ∈ Finset.Icc 1 L, ∀ p : ℝ × ℝ,
      0 ≤ if (p ∈ legalSet A hA y D (t - 1) ∧ accumOvershoot A (t - 1) p < D) then
        overshoot A (shadowIter A t p).1
      else 0 := by
    intro t ht p
    simp only [Finset.mem_Icc] at ht
    by_cases hcond : p ∈ legalSet A hA y D (t - 1) ∧ accumOvershoot A (t - 1) p < D
    · rw [ite_eq_left hcond]
      exact (active_window_estimate hA hyA hD hL hJ_dom hJ_short ht.1 ht.2 hcond.1 hcond.2).2.2.1
    · rw [ite_eq_right hcond]
  have h_cost_nonneg : ∀ p : ℝ × ℝ, 0 ≤ stoppedCost p := by
    intro p
    refine le_min (le_of_lt hD_pos) ?_
    exact Finset.sum_nonneg fun t ht ↦ h_step_nonneg t ht p
  have h_cost_le_D : ∀ p : ℝ × ℝ, stoppedCost p ≤ D := fun _ ↦ min_le_left _ _
  have h_activeSum_meas : Measurable activeSum := by
    refine Finset.measurable_sum _ fun t _ ↦ ?_
    have hs : MeasurableSet {p : ℝ × ℝ |
        p ∈ legalSet A hA y D (t - 1) ∧ accumOvershoot A (t - 1) p < D} :=
      (legalSet_measurableSet A hA y D (t - 1)).inter
        (measurableSet_lt (accumOvershoot_measurable A (t - 1)) measurable_const)
    exact Measurable.ite hs
      ((overshoot_measurable A).comp
        (measurable_fst.comp (shadowIter_measurePreserving A t).measurable))
      measurable_const
  have h_cost_meas : Measurable stoppedCost := measurable_const.min h_activeSum_meas
  let shortGaps : Finset ℤ :=
    (gapLefts A).filter fun a ↦ (gapInterval A a ∩ localWindow y D L).Nonempty
  have h_pointwise : ∀ p ∈ initialBox y D,
      stoppedCost p ≤ ∑ t ∈ Finset.Icc 1 L, ∑ a ∈ shortGaps,
        (activeHitSet A hA y D t a).indicator (fun _ ↦ gapLengthReal A a) p := by
    intro p _
    refine le_trans (min_le_right _ _) (Finset.sum_le_sum fun t ht ↦ ?_)
    simp only [Finset.mem_Icc] at ht
    by_cases hcond : p ∈ legalSet A hA y D (t - 1) ∧ accumOvershoot A (t - 1) p < D
    · rw [ite_eq_left hcond]
      have hact := active_window_estimate hA hyA hD hL hJ_dom hJ_short ht.1 ht.2 hcond.1 hcond.2
      have hut_in_J : (shadowIter A t p).1 ∈ localWindow y D L :=
        ⟨le_of_lt hact.1.1, le_of_lt hact.1.2⟩
      rcases trichotomy_le_max hA (hJ_dom hut_in_J) with
          ⟨a, haA, ha_eq⟩ | hlt_min | ⟨a, ha_gl, ha_int⟩
      · rw [ha_eq, overshoot_eq_zero_of_mem haA]
        exact Finset.sum_nonneg fun a ha ↦
          Set.indicator_nonneg (fun _ _ ↦ le_of_lt (zero_lt_gapLengthReal
            (Finset.mem_filter.mp ha).1)) _
      · have hmin_le_y : (A.min' hA : ℝ) ≤ (y : ℝ) := Int.cast_le.mpr (Finset.min'_le A y hyA)
        linarith [hact.1.1]
      · have ha_sg : a ∈ shortGaps :=
          Finset.mem_filter.mpr ⟨ha_gl, ⟨(shadowIter A t p).1, ha_int, hut_in_J⟩⟩
        have hp_hit : p ∈ activeHitSet A hA y D t a := by
          refine ⟨hcond.1, hcond.2, ?_⟩
          have ht_idx : (t - 1) + 1 = t := by omega
          have hu_eq : (shadowIter A t p).1 =
              (shadowIter A (t - 1) p).1 + (shadowIter A (t - 1) p).2 := by
            conv_lhs => rw [← ht_idx, shadowIter_succ_fst]
          rwa [← hu_eq]
        calc
          overshoot A (shadowIter A t p).1 ≤ gapLengthReal A a :=
            le_of_lt (overshoot_lt_gapLengthReal_of_mem ha_gl ha_int)
          _ = (activeHitSet A hA y D t a).indicator (fun _ ↦ gapLengthReal A a) p :=
            (Set.indicator_of_mem hp_hit (fun _ ↦ gapLengthReal A a)).symm
          _ ≤ ∑ b ∈ shortGaps,
                (activeHitSet A hA y D t b).indicator (fun _ ↦ gapLengthReal A b) p :=
            Finset.single_le_sum (fun b hb ↦ Set.indicator_nonneg
              (fun _ _ ↦ le_of_lt (zero_lt_gapLengthReal (Finset.mem_filter.mp hb).1)) _) ha_sg
    · rw [ite_eq_right hcond]
      exact Finset.sum_nonneg fun a ha ↦ Set.indicator_nonneg
        (fun _ _ ↦ le_of_lt (zero_lt_gapLengthReal (Finset.mem_filter.mp ha).1)) _
  have hR0_fin : volume (initialBox y D) < ⊤ := by
    rw [initialBox_volume y (le_of_lt hD_pos)]
    exact ENNReal.ofReal_lt_top
  have h_cost_int : IntegrableOn stoppedCost (initialBox y D) volume := by
    refine Integrable.mono' (integrableOn_const hR0_fin.ne)
      h_cost_meas.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (h_cost_nonneg p)]
    exact h_cost_le_D p
  have h_ind_int : ∀ t ∈ Finset.Icc 1 L, ∀ a ∈ shortGaps,
      IntegrableOn ((activeHitSet A hA y D t a).indicator (fun _ ↦ gapLengthReal A a))
        (initialBox y D) volume := by
    intro t _ a _
    exact (integrableOn_const hR0_fin.ne).indicator (activeHitSet_measurableSet A hA y D t a)
  have h_integrable_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (f : ι → ℝ × ℝ → ℝ), (∀ i ∈ s, IntegrableOn (f i) (initialBox y D) volume) →
      IntegrableOn (fun p ↦ ∑ i ∈ s, f i p) (initialBox y D) volume := by
    intro ι _ s f hf
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact integrableOn_zero
    | insert a s ha ih =>
      have h_eq : (fun p ↦ ∑ i ∈ insert a s, f i p) = fun p ↦ f a p + ∑ i ∈ s, f i p := by
        ext p; exact Finset.sum_insert ha
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have h_integral_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (f : ι → ℝ × ℝ → ℝ), (∀ i ∈ s, IntegrableOn (f i) (initialBox y D) volume) →
      ∫ p in initialBox y D, ∑ i ∈ s, f i p = ∑ i ∈ s, ∫ p in initialBox y D, f i p := by
    intro ι _ s f hf
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, integral_zero]
    | insert a s ha ih =>
      have h_eq : (fun p ↦ ∑ i ∈ insert a s, f i p) = fun p ↦ f a p + ∑ i ∈ s, f i p := by
        ext p; exact Finset.sum_insert ha
      rw [h_eq, Finset.sum_insert ha]
      exact (integral_add (hf a (Finset.mem_insert_self a s))
          (h_integrable_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans
        (congrArg _ (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
  have h_rhs_int : IntegrableOn (fun p ↦ ∑ t ∈ Finset.Icc 1 L, ∑ a ∈ shortGaps,
      (activeHitSet A hA y D t a).indicator (fun _ ↦ gapLengthReal A a) p)
      (initialBox y D) volume :=
    h_integrable_sum _ _ fun t ht ↦ h_integrable_sum _ _ fun a ha ↦ h_ind_int t ht a ha
  have h_int_bound : ∫ p in initialBox y D, stoppedCost p ≤ D ^ 3 / 8 := by
    calc
      ∫ p in initialBox y D, stoppedCost p ≤
          ∫ p in initialBox y D, ∑ t ∈ Finset.Icc 1 L, ∑ a ∈ shortGaps,
            (activeHitSet A hA y D t a).indicator (fun _ ↦ gapLengthReal A a) p :=
        setIntegral_mono_on h_cost_int h_rhs_int (initialBox_measurableSet y D) h_pointwise
      _ = ∑ t ∈ Finset.Icc 1 L, ∑ a ∈ shortGaps,
            ∫ p in initialBox y D,
              (activeHitSet A hA y D t a).indicator (fun _ ↦ gapLengthReal A a) p := by
        rw [h_integral_sum _ _ fun t ht ↦ h_integrable_sum _ _ fun a ha ↦ h_ind_int t ht a ha]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        exact h_integral_sum _ _ fun a ha ↦ h_ind_int t ht a ha
      _ = ∑ a ∈ shortGaps, ∑ t ∈ Finset.Icc 1 L,
            gapLengthReal A a * (volume (activeHitSet A hA y D t a)).toReal := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        rw [integral_indicator (activeHitSet_measurableSet A hA y D t a),
          Measure.restrict_restrict (activeHitSet_measurableSet A hA y D t a)]
        have hsub : activeHitSet A hA y D t a ∩ initialBox y D = activeHitSet A hA y D t a :=
          Set.inter_eq_left.mpr fun _ hp ↦ hp.1.1
        rw [hsub, setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
      _ = ∑ a ∈ shortGaps,
            gapLengthReal A a *
              (∑ t ∈ Finset.Icc 1 L, volume (activeHitSet A hA y D t a)).toReal := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, ENNReal.toReal_sum]
        intro t _
        have hle : volume (activeHitSet A hA y D t a) ≤ volume (initialBox y D) :=
          measure_mono fun _ hp ↦ hp.1.1
        exact ne_of_lt (lt_of_le_of_lt hle hR0_fin)
      _ ≤ ∑ a ∈ shortGaps, gapLengthReal A a * (5 * D * gapLengthReal A a) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have ha_gl := (Finset.mem_filter.mp ha).1
        have hpack := single_gap_packing hA hyA hD hL hJ_dom hJ_short ha_gl
        have htoReal : (∑ t ∈ Finset.Icc 1 L, volume (activeHitSet A hA y D t a)).toReal ≤
            5 * D * gapLengthReal A a := by
          have hfin : ENNReal.ofReal (5 * D * gapLengthReal A a) ≠ ⊤ := ENNReal.ofReal_ne_top
          calc
            (∑ t ∈ Finset.Icc 1 L, volume (activeHitSet A hA y D t a)).toReal ≤
                (ENNReal.ofReal (5 * D * gapLengthReal A a)).toReal :=
              ENNReal.toReal_mono hfin hpack
            _ = 5 * D * gapLengthReal A a :=
              ENNReal.toReal_ofReal (by
                have := zero_lt_gapLengthReal ha_gl
                positivity)
        exact mul_le_mul_of_nonneg_left htoReal (le_of_lt (zero_lt_gapLengthReal ha_gl))
      _ = 5 * D ^ 2 * shortGapEnergy A D (localWindow y D L) := by
        rw [shortGapEnergy_eq_sum_of_lt A D (localWindow y D L) hJ_short]
        dsimp only [shortGaps]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        field_simp
      _ ≤ 5 * D ^ 2 * (energyEps * D) := by
        have hnonneg : 0 ≤ 5 * D ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left h_energy hnonneg
      _ = D ^ 3 / 8 := by
        simp only [energyEps]
        ring
  have h_exists_good : ∃ p ∈ initialBox y D,
      p ∈ legalSet A hA y D L ∧ accumOvershoot A L p < D := by
    by_contra hall
    push Not at hall
    have h_eq_D : ∀ p ∈ initialBox y D, stoppedCost p = D := by
      intro p hp_box
      refine min_eq_left ?_
      have h_cross : ∃ t ∈ Finset.Icc 1 L,
          p ∈ legalSet A hA y D (t - 1) ∧ D ≤ accumOvershoot A t p := by
        by_cases hpL : p ∈ legalSet A hA y D L
        · have hSL : D ≤ accumOvershoot A L p := hall p hp_box hpL
          suffices h_find : ∀ k : ℕ, k ≤ L → D ≤ accumOvershoot A k p →
              ∃ t ∈ Finset.Icc 1 L, p ∈ legalSet A hA y D (t - 1) ∧ D ≤ accumOvershoot A t p from
            h_find L le_rfl hSL
          intro k
          induction k with
          | zero =>
            intro _ h0
            rw [accumOvershoot_zero] at h0
            linarith
          | succ k ih =>
            intro hk hsk
            by_cases hprev : D ≤ accumOvershoot A k p
            · exact ih (by omega) hprev
            · push Not at hprev
              refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, hk⟩,
                legalSet_anti (by omega) hpL, hsk⟩
        · suffices h_find : ∀ k : ℕ, k ≤ L → p ∉ legalSet A hA y D k →
              ∃ t ∈ Finset.Icc 1 L, p ∈ legalSet A hA y D (t - 1) ∧ D ≤ accumOvershoot A t p from
            h_find L le_rfl hpL
          intro k
          induction k with
          | zero =>
            intro _ h0
            rw [legalSet_zero] at h0
            exact absurd hp_box h0
          | succ k ih =>
            intro hk hnot_sk
            by_cases hprev : p ∈ legalSet A hA y D k
            · by_contra h_no_cross
              have hSk_lt : accumOvershoot A k p < D := by
                by_contra hSk_ge
                push Not at hSk_ge
                rcases Nat.eq_zero_or_pos k with rfl | hk_pos
                · rw [accumOvershoot_zero] at hSk_ge; linarith
                · exact h_no_cross ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, by omega⟩,
                    legalSet_anti (by omega) hprev, hSk_ge⟩
              have hact := active_window_estimate hA hyA hD hL hJ_dom hJ_short
                (by omega : 1 ≤ k + 1) hk (by simpa using hprev) (by simpa using hSk_lt)
              exact hnot_sk hact.2.1
            · exact ih (by omega) hprev
      let crossSet := (Finset.Icc 1 L).filter fun t ↦
        p ∈ legalSet A hA y D (t - 1) ∧ D ≤ accumOvershoot A t p
      have h_cross_ne : crossSet.Nonempty := by
        rcases h_cross with ⟨t, ht, hpt_legal, hSt_ge⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨ht, hpt_legal, hSt_ge⟩⟩
      set t := crossSet.min' h_cross_ne
      have ht_mem_filter := Finset.mem_filter.mp (Finset.min'_mem crossSet h_cross_ne)
      have ht_mem := Finset.mem_Icc.mp ht_mem_filter.1
      have hpt_legal : p ∈ legalSet A hA y D (t - 1) := ht_mem_filter.2.1
      have hSt_ge : D ≤ accumOvershoot A t p := ht_mem_filter.2.2
      have h_all_prev : ∀ r ∈ Finset.Icc 1 t,
          (if (p ∈ legalSet A hA y D (r - 1) ∧ accumOvershoot A (r - 1) p < D) then
            overshoot A (shadowIter A r p).1
          else 0) = overshoot A (shadowIter A r p).1 := by
        intro r hr
        have hr_mem := Finset.mem_Icc.mp hr
        have hpr_legal : p ∈ legalSet A hA y D (r - 1) := legalSet_anti (by omega) hpt_legal
        have hSr : accumOvershoot A (r - 1) p < D := by
          rcases Nat.eq_zero_or_pos (r - 1) with hr0 | hr_pos
          · rw [hr0, accumOvershoot_zero]
            exact hD_pos
          · by_contra hge
            push Not at hge
            have hmem_prev : r - 1 ∈ crossSet :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, by omega⟩,
                legalSet_anti (by omega) hpt_legal, hge⟩
            have ht_le := Finset.min'_le crossSet (r - 1) hmem_prev
            omega
        exact ite_eq_left ⟨hpr_legal, hSr⟩
      calc
        D ≤ accumOvershoot A t p := hSt_ge
        _ = ∑ r ∈ Finset.Icc 1 t,
              (if (p ∈ legalSet A hA y D (r - 1) ∧ accumOvershoot A (r - 1) p < D) then
                overshoot A (shadowIter A r p).1
              else 0) := (Finset.sum_congr rfl h_all_prev).symm
        _ ≤ activeSum p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht_mem.2)
            fun r hr _ ↦ h_step_nonneg r hr p
    have h_int_eq : ∫ p in initialBox y D, stoppedCost p = D ^ 3 / 2 := by
      calc
        ∫ p in initialBox y D, stoppedCost p = ∫ _p in initialBox y D, D :=
          setIntegral_congr_fun (initialBox_measurableSet y D) h_eq_D
        _ = (volume (initialBox y D)).toReal * D := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ = (D ^ 2 / 2) * D := by
          rw [initialBox_volume y (le_of_lt hD_pos), ENNReal.toReal_ofReal (by positivity)]
        _ = D ^ 3 / 2 := by ring
    have hD3_pos : 0 < D ^ 3 := by positivity
    linarith
  rcases h_exists_good with ⟨p, hp_box, hp_legalL, hp_SL_lt⟩
  simp only [initialBox, Set.mem_prod, Set.mem_Icc] at hp_box
  let u : ℕ → ℝ := fun t ↦ (shadowIter A t p).1
  let d : ℕ → ℝ := fun t ↦ (shadowIter A t p).2
  have hu_in_J : ∀ t ≤ L, u t ∈ localWindow y D L := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · simp only [u, shadowIter_zero, localWindow_def, localWindowConst_def, Set.mem_Icc]
      constructor <;> nlinarith
    · have hS_prev : accumOvershoot A (t - 1) p < D := by
        have h_rho_nonneg : ∀ j ≤ L, 0 ≤ overshoot A (shadowIter A j p).1 := by
          intro j hj
          rcases Nat.eq_zero_or_pos j with rfl | hj_pos
          · have hu0 : (shadowIter A 0 p).1 ∈ localWindow y D L := by
              simp only [shadowIter_zero, localWindow_def, localWindowConst_def, Set.mem_Icc]
              constructor <;> nlinarith
            exact overshoot_nonneg hA (hJ_dom hu0)
          · have hdom_prev := hp_legalL.2 (j - 1) (by omega)
            have huj_eq : (shadowIter A j p).1 =
                (shadowIter A (j - 1) p).1 + (shadowIter A (j - 1) p).2 := by
              have hj_idx : (j - 1) + 1 = j := by omega
              conv_lhs => rw [← hj_idx, shadowIter_succ_fst]
            rw [huj_eq]
            exact overshoot_nonneg hA hdom_prev
        have hle : accumOvershoot A (t - 1) p ≤ accumOvershoot A L p := by
          unfold accumOvershoot
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
            fun j hj _ ↦ h_rho_nonneg j (Finset.mem_Icc.mp hj).2
        linarith
      have hact := active_window_estimate hA hyA hD hL hJ_dom hJ_short ht_pos ht
        (legalSet_anti (by omega) hp_legalL) hS_prev
      exact ⟨le_of_lt hact.1.1, le_of_lt hact.1.2⟩
  have h_rho_bound : ∀ t ≤ L, 0 ≤ overshoot A (u t) ∧ overshoot A (u t) < D := by
    intro t ht
    refine ⟨overshoot_nonneg hA (hJ_dom (hu_in_J t ht)), ?_⟩
    rcases trichotomy_le_max hA (hJ_dom (hu_in_J t ht)) with
        ⟨a, haA, ha_eq⟩ | hlt_min | ⟨a, ha_gl, ha_int⟩
    · rw [ha_eq, overshoot_eq_zero_of_mem haA]
      exact hD_pos
    · have hmin_le_y : (A.min' hA : ℝ) ≤ (y : ℝ) := Int.cast_le.mpr (Finset.min'_le A y hyA)
      linarith [(hu_in_J t ht).1]
    · exact lt_trans (overshoot_lt_gapLengthReal_of_mem ha_gl ha_int)
        (hJ_short a ha_gl ⟨u t, ha_int, hu_in_J t ht⟩)
  have hd_good : ∀ t ≤ L, 10 * D ≤ d t ∧ d t < 13 * D := by
    intro t ht
    simp only [d, shadowIter_snd_eq]
    have hSt_nonneg : 0 ≤ accumOvershoot A t p := by
      unfold accumOvershoot
      exact Finset.sum_nonneg fun j hj ↦ (h_rho_bound j (by
        have := Finset.mem_Icc.mp hj; omega)).1
    have hSt_lt : accumOvershoot A t p < D := by
      have hle : accumOvershoot A t p ≤ accumOvershoot A L p := by
        unfold accumOvershoot
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht)
          fun j hj _ ↦ (h_rho_bound j (Finset.mem_Icc.mp hj).2).1
      linarith
    constructor <;> linarith [hp_box.2.1, hp_box.2.2]
  let z : ℕ → ℤ := fun t ↦ rightProj A (u t)
  have hz_step : ∀ t < L, 9 * D ≤ (z (t + 1) : ℝ) - (z t : ℝ) ∧
      (z (t + 1) : ℝ) - (z t : ℝ) < 14 * D := by
    intro t ht
    have hu_step : u (t + 1) - u t = d t := by
      simp only [u, d, shadowIter_succ_fst]
      ring
    have hz_eq : (z (t + 1) : ℝ) - (z t : ℝ) =
        d t + overshoot A (u (t + 1)) - overshoot A (u t) := by
      simp only [z, overshoot_def]
      linarith
    rw [hz_eq]
    constructor <;> linarith [(hd_good t (by omega)).1, (hd_good t (by omega)).2,
      (h_rho_bound (t + 1) (by omega)).1, (h_rho_bound (t + 1) (by omega)).2,
      (h_rho_bound t (by omega)).1, (h_rho_bound t (by omega)).2]
  have hz_wave : IsAscendingWave (List.ofFn fun t : Fin (L + 1) ↦ z t.1) := by
    refine rightProj_isAscendingWave hA (fun t ht ↦ hJ_dom (hu_in_J t ht)) (fun t ht ↦ ?_)
      (fun t ht1 htL ↦ ?_)
    · have hpos : (z t : ℝ) < (z (t + 1) : ℝ) := by linarith [(hz_step t ht).1]
      exact Int.cast_lt.mp hpos
    · have hd1 : u (t + 1) - u t = d t := by
        simp only [u, d, shadowIter_succ_fst]
        ring
      have hd0 : u t - u (t - 1) = d (t - 1) := by
        have ht_idx : (t - 1) + 1 = t := by omega
        calc
          u t - u (t - 1) = u ((t - 1) + 1) - u (t - 1) := by rw [ht_idx]
          _ = d (t - 1) := by simp only [u, d, shadowIter_succ_fst]; ring
      have ht_idx : (t - 1) + 1 = t := by omega
      have hrec : d t = d (t - 1) + 2 * overshoot A (u t) := by
        calc
          d t = d ((t - 1) + 1) := by rw [ht_idx]
          _ = d (t - 1) + 2 * overshoot A (u ((t - 1) + 1)) := by
            simp only [d, u, shadowIter_succ_snd]
          _ = d (t - 1) + 2 * overshoot A (u t) := by rw [ht_idx]
      linarith
  have h_bridge_lo : D / 2 ≤ (z 0 : ℝ) - (y : ℝ) := by
    have hu0 : u 0 = p.1 := by simp [u, shadowIter_zero]
    have hdiff : (z 0 : ℝ) - (y : ℝ) = (u 0 - (y : ℝ)) + overshoot A (u 0) := by
      simp [z, overshoot_def]
    linarith [hp_box.1.1, (h_rho_bound 0 (Nat.zero_le L)).1]
  have h_bridge_hi : (z 0 : ℝ) - (y : ℝ) < 2 * D := by
    have hu0 : u 0 = p.1 := by simp [u, shadowIter_zero]
    have hdiff : (z 0 : ℝ) - (y : ℝ) = (u 0 - (y : ℝ)) + overshoot A (u 0) := by
      simp [z, overshoot_def]
    linarith [hp_box.1.2, (h_rho_bound 0 (Nat.zero_le L)).2]
  let x : Fin (L + 2) → ℤ := Fin.cons y fun t : Fin (L + 1) ↦ z t.1
  refine ⟨x, ?_, rfl, ?_, h_bridge_lo, h_bridge_hi, fun t ↦ ?_⟩
  · intro i
    refine Fin.cases hyA (fun t ↦ ?_) i
    exact rightProj_mem hA (hJ_dom (hu_in_J t.1 (Nat.le_of_lt_succ t.2)))
  · have hlist : List.ofFn x = spliceWaves [y, z 0] (List.ofFn fun t : Fin (L + 1) ↦ z t.1) := by
      apply List.ext_getElem
      · simp [x, spliceWaves_def]
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi1
        rcases i with _ | i
        · simp [x, spliceWaves_def]
        · simp [x, spliceWaves_def]
    rw [hlist]
    refine (isAscendingWave_pair ?_).splice hz_wave (by simp) (by simp; omega)
      (by simp) (by
        simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceSubDiff,
          List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_ofFn]
        have hstep0 := hz_step 0 hL
        have hcmp : (z 0 : ℝ) - (y : ℝ) ≤ (z 1 : ℝ) - (z 0 : ℝ) := by linarith
        exact_mod_cast hcmp)
    have hpos : (y : ℝ) < (z 0 : ℝ) := by linarith
    exact Int.cast_lt.mp hpos
  · simp only [x, Fin.cons_succ]
    exact ⟨(hz_step t.1 t.2).1, le_of_lt (hz_step t.1 t.2).2⟩

end Papers.arxiv_2608_21675
