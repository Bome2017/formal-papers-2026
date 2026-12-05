module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiao Liu, Lijian Lu, Mingzheng Wang, "The
   Source of Data Value: Consumer Disclosure, Access Design, and Platform Monetization",
   arXiv:2610.22864 (v1), https://arxiv.org/abs/2610.22864. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22864.HotellingNDC

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mandatory Data Collection Pricing Subgames

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Mandatory Data Collection (MDC) pricing subgame equilibria (`PP`, `PN`, and `NP`) from Hexiao Liu,
Lijian Lu, and Mingzheng Wang, *The Source of Data Value: Consumer Disclosure, Access Design, and
Platform Monetization* (`arXiv:2610.22864v1`).

## Main declarations

- Bilateral `PP`: `mdcPPStage5Rev1`, `mdcPPStage5Rev2`, `IsMDCPPStage5Equilibrium`, `pPPM1`,
  `pPPM2`, `omegaPPM`, `mdcPPEntryUtil`, `rPPM`, `coveragePPM`, `csPPM`, `swPPM`,
  `lemma_mdc_pp_subgame`.
- Unilateral `PN` & `NP`: `mdcPNStage5Rev1`, `pPNMBestResp1`, `xHatPNM`, `pnmBuyerSet2`,
  `pnmDemand2`, `pnmRev2`, `IsMDCPNRationalExpectationsEq`, `omegaPNM`, `pPNM1`, `pPNM2`, `rPNM1`,
  `rPNM2`, `csPNM`, `lemma_mdc_pn_subgame`, `rPNM2Alt`, `rPNM2_lt_rNDC`,
  `remark_mdc_pn_alternative`, `omegaNPM`, `pNPM2`, `pNPM1`, `rNPM2`, `rNPM1`, `csNPM`,
  `lemma_mdc_np_subgame`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Appendix EC.1.1 & Appendix EC.4
  (`main.tex:1883-1885`): `lemma_mdc_pp_subgame`.
- Appendix EC.1.1 & Appendix EC.4
  (`main.tex:1887-1905`): `lemma_mdc_pn_subgame` and `remark_mdc_pn_alternative`.
- Appendix EC.1.1 & Appendix EC.4 (`main.tex:1907-1909`):
  `lemma_mdc_np_subgame`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

open MeasureTheory

private lemma setIntegral_Icc_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Icc a b, f x) = ∫ x in a..b, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

private lemma intervalIntegral_split {f : ℝ → ℝ} (hf : Continuous f) (a b c : ℝ) :
    (∫ x in a..c, f x) = (∫ x in a..b, f x) + ∫ x in b..c, f x :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable a b) (hf.intervalIntegrable b c)).symm

private lemma intervalIntegral_eq_zero_of_eqOn {f : ℝ → ℝ} (a b : ℝ) (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, f x = 0) : (∫ x in a..b, f x) = 0 := by
  rw [intervalIntegral.integral_congr fun x hx ↦ hf x (Set.uIcc_of_le hab ▸ hx)]; simp

private lemma volume_restrict_Icc_of_subset {s t : Set ℝ} {a b : ℝ} (hs1 : s ⊆ Set.Icc 0 1)
    (htvol : volume t = ENNReal.ofReal (b - a)) (hlo : t ⊆ s) (hhi : s ⊆ Set.Icc a b) :
    (volume.restrict (Set.Icc (0 : ℝ) 1) s).toReal = max (b - a) 0 := by
  have hvol : volume.restrict (Set.Icc (0 : ℝ) 1) s = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr hs1]
    exact le_antisymm ((measure_mono hhi).trans Real.volume_Icc.le)
      (htvol.symm.trans_le (measure_mono hlo))
  rw [hvol, ENNReal.toReal_ofReal']

section MDCPPSubgame

/-- Seller 1's Stage-5 personalized revenue at entrant `x` (`x ≤ 1/2` on ties). -/
noncomputable def mdcPPStage5Rev1 (v x q₁ q₂ : ℝ) : ℝ :=
  if 0 ≤ purchaseUtil1 v x q₁ ∧ (purchaseUtil2 v x q₂ < purchaseUtil1 v x q₁ ∨
    (purchaseUtil1 v x q₁ = purchaseUtil2 v x q₂ ∧ x ≤ 1 / 2)) then q₁ else 0
theorem mdcPPStage5Rev1_def (v x q₁ q₂ : ℝ) : mdcPPStage5Rev1 v x q₁ q₂ =
    if 0 ≤ purchaseUtil1 v x q₁ ∧ (purchaseUtil2 v x q₂ < purchaseUtil1 v x q₁ ∨
      (purchaseUtil1 v x q₁ = purchaseUtil2 v x q₂ ∧ x ≤ 1 / 2)) then q₁ else 0 := by rfl
/-- Seller 2's Stage-5 personalized revenue at entrant `x` (`1/2 < x` on ties). -/
noncomputable def mdcPPStage5Rev2 (v x q₁ q₂ : ℝ) : ℝ :=
  if 0 ≤ purchaseUtil2 v x q₂ ∧ (purchaseUtil1 v x q₁ < purchaseUtil2 v x q₂ ∨
    (purchaseUtil1 v x q₁ = purchaseUtil2 v x q₂ ∧ 1 / 2 < x)) then q₂ else 0
theorem mdcPPStage5Rev2_def (v x q₁ q₂ : ℝ) : mdcPPStage5Rev2 v x q₁ q₂ =
    if 0 ≤ purchaseUtil2 v x q₂ ∧ (purchaseUtil1 v x q₁ < purchaseUtil2 v x q₂ ∨
      (purchaseUtil1 v x q₁ = purchaseUtil2 v x q₂ ∧ 1 / 2 < x)) then q₂ else 0 := by rfl
/-- Stage-5 Nash equilibrium at entrant `x` for personalized offers `(q₁, q₂) ∈ [0, ∞)²`. -/
def IsMDCPPStage5Equilibrium (v x q₁ q₂ : ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
    (fun i q ↦ if i = 0 then mdcPPStage5Rev1 v x (q 0) (q 1) else mdcPPStage5Rev2 v x (q 0) (q 1))
    ![q₁, q₂]
theorem isMDCPPStage5Equilibrium_def (v x q₁ q₂ : ℝ) : IsMDCPPStage5Equilibrium v x q₁ q₂ =
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) (fun i q ↦
      if i = 0 then mdcPPStage5Rev1 v x (q 0) (q 1) else mdcPPStage5Rev2 v x (q 0) (q 1))
      ![q₁, q₂] := by rfl
theorem isMDCPPStage5Equilibrium_iff (v x q₁ q₂ : ℝ) :
    IsMDCPPStage5Equilibrium v x q₁ q₂ ↔ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧
      (∀ y : ℝ, 0 ≤ y → mdcPPStage5Rev1 v x y q₂ ≤ mdcPPStage5Rev1 v x q₁ q₂) ∧
      (∀ y : ℝ, 0 ≤ y → mdcPPStage5Rev2 v x q₁ y ≤ mdcPPStage5Rev2 v x q₁ q₂) := by
  rw [isMDCPPStage5Equilibrium_def, GameTheory.isNashEquilibriumOn_iff, Fin.forall_fin_two,
    Fin.forall_fin_two]; simp [Set.mem_Ici, and_assoc]

/-- Equilibrium personalized price `p_1^{PPM}(x) = max(1 - 2x, 0)` of seller 1 on `Ω^{PPM}`. -/
def pPPM1 (x : ℝ) : ℝ := max (1 - 2 * x) 0
theorem pPPM1_def (x : ℝ) : pPPM1 x = max (1 - 2 * x) 0 := by rfl
/-- Seller 1 charges `1 - 2x` for `x ≤ 1/2`. -/
theorem pPPM1_of_le {x : ℝ} (hx : x ≤ 1 / 2) : pPPM1 x = 1 - 2 * x := by
  rw [pPPM1_def]; exact max_eq_left (by linarith)
/-- Seller 1 charges `0` for `1/2 ≤ x`. -/
theorem pPPM1_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : pPPM1 x = 0 := by
  rw [pPPM1_def]; exact max_eq_right (by linarith)
/-- Equilibrium personalized price `p_2^{PPM}(x) = max(2x - 1, 0)` of seller 2 on `Ω^{PPM}`. -/
def pPPM2 (x : ℝ) : ℝ := max (2 * x - 1) 0
theorem pPPM2_def (x : ℝ) : pPPM2 x = max (2 * x - 1) 0 := by rfl
/-- Seller 2 charges `0` for `x ≤ 1/2`. -/
theorem pPPM2_of_le {x : ℝ} (hx : x ≤ 1 / 2) : pPPM2 x = 0 := by
  rw [pPPM2_def]; exact max_eq_right (by linarith)
/-- Seller 2 charges `2x - 1` for `1/2 ≤ x`. -/
theorem pPPM2_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : pPPM2 x = 2 * x - 1 := by
  rw [pPPM2_def]; exact max_eq_left (by linarith)
@[simp] theorem pPPM2_one_sub (x : ℝ) : pPPM2 (1 - x) = pPPM1 x := by
  rw [pPPM2_def, pPPM1_def]; congr 1; ring

/-- Consumer entry set `Ω^{PPM} = [max(0, 1 - (v - c)), min(1, v - c)]` in bilateral MDC. -/
def omegaPPM (v c : ℝ) : Set ℝ := Set.Icc (max 0 (1 - (v - c))) (min 1 (v - c))
theorem omegaPPM_def (v c : ℝ) :
    omegaPPM v c = Set.Icc (max 0 (1 - (v - c))) (min 1 (v - c)) := by rfl
@[simp] theorem mem_omegaPPM_iff (v c x : ℝ) :
    x ∈ omegaPPM v c ↔ max 0 (1 - (v - c)) ≤ x ∧ x ≤ min 1 (v - c) := by rfl
theorem omegaPPM_subset_Icc (v c : ℝ) : omegaPPM v c ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦
  ⟨(le_max_left 0 _).trans ((mem_omegaPPM_iff _ _ _).1 hx).1,
    ((mem_omegaPPM_iff _ _ _).1 hx).2.trans (min_le_left 1 _)⟩
theorem omegaPPM_eq_empty_iff {v c : ℝ} (hc : 0 < c) :
    omegaPPM v c = ∅ ↔ v ≤ 1 / 2 ∨ v - 1 / 2 < c := by
  rw [omegaPPM_def, Set.Icc_eq_empty_iff, not_le]
  simp only [max_def, min_def]; split_ifs <;> constructor <;> intro h
  all_goals first | (rcases h with h | h <;> linarith) | (right; linarith)
theorem omegaPPM_nonempty_iff {v c : ℝ} (hc : 0 < c) :
    (omegaPPM v c).Nonempty ↔ 1 / 2 < v ∧ c ≤ v - 1 / 2 := by
  rw [Set.nonempty_iff_ne_empty, Ne, omegaPPM_eq_empty_iff hc]; push Not; rfl
theorem omegaPPM_self_half (v : ℝ) : omegaPPM v (v - 1 / 2) = {1 / 2} := by
  rw [omegaPPM_def, show v - (v - 1 / 2) = (1 / 2 : ℝ) by ring,
    show 1 - (1 / 2 : ℝ) = 1 / 2 by ring, max_eq_right (by norm_num),
    min_eq_right (by norm_num), Set.Icc_self]

/-- Continuation utility `max(v - max(x, 1 - x), 0) - c` from entering under bilateral MDC. -/
def mdcPPEntryUtil (v c x : ℝ) : ℝ := max (v - max x (1 - x)) 0 - c
theorem mdcPPEntryUtil_def (v c x : ℝ) :
    mdcPPEntryUtil v c x = max (v - max x (1 - x)) 0 - c := by rfl
theorem mdcPPEntryUtil_eq_exAnteUtil_on_omegaPPM {v c x : ℝ} (hc : 0 < c) (hx : x ∈ omegaPPM v c) :
    max (-c) (max (exAnteUtil1 v c x (pPPM1 x) true) (exAnteUtil2 v c x (pPPM2 x) true)) =
      mdcPPEntryUtil v c x := by
  have h1 : 1 - (v - c) ≤ x := (le_max_right 0 _).trans ((mem_omegaPPM_iff v c x).1 hx).1
  have h2 : x ≤ v - c := ((mem_omegaPPM_iff v c x).1 hx).2.trans (min_le_right 1 _)
  simp only [exAnteUtil1_true, exAnteUtil2_true, purchaseUtil1_def, purchaseUtil2_def,
    pPPM1_def, pPPM2_def, mdcPPEntryUtil_def, max_def]; split_ifs <;> linarith
theorem mdcPPEntryUtil_nonneg_iff_mem_omegaPPM {v c x : ℝ} (hc : 0 < c)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ mdcPPEntryUtil v c x ↔ x ∈ omegaPPM v c := by
  rcases hx with ⟨hx0, hx1⟩; rw [mdcPPEntryUtil_def, mem_omegaPPM_iff]
  simp only [max_def, min_def]; split_ifs <;> constructor <;> intro h
  all_goals first | (rcases h with ⟨h1, h2⟩; linarith) | (refine ⟨?_, ?_⟩ <;> linarith)

theorem mdcPPStage5Rev1_eq_pPPM1 {v c x : ℝ} (hc : 0 < c) (hx : x ∈ omegaPPM v c) :
    mdcPPStage5Rev1 v x (pPPM1 x) (pPPM2 x) = pPPM1 x := by
  have h1 : 1 - (v - c) ≤ x := (le_max_right 0 _).trans ((mem_omegaPPM_iff v c x).1 hx).1
  rcases le_or_gt x (1 / 2) with hxh | hxh
  · rw [pPPM1_of_le hxh, pPPM2_of_le hxh, mdcPPStage5Rev1_def, ite_eq_left_iff.mpr]
    intro hnot; exfalso; apply hnot; simp only [purchaseUtil1_def, purchaseUtil2_def]
    exact ⟨by linarith, Or.inr ⟨by ring, hxh⟩⟩
  · rw [pPPM1_of_ge hxh.le, mdcPPStage5Rev1_def]; split_ifs <;> rfl
theorem mdcPPStage5Rev2_eq_pPPM2 {v c x : ℝ} (hc : 0 < c) (hx : x ∈ omegaPPM v c) :
    mdcPPStage5Rev2 v x (pPPM1 x) (pPPM2 x) = pPPM2 x := by
  have h2 : x ≤ v - c := ((mem_omegaPPM_iff v c x).1 hx).2.trans (min_le_right 1 _)
  rcases le_or_gt x (1 / 2) with hxh | hxh
  · rw [pPPM2_of_le hxh, mdcPPStage5Rev2_def]; split_ifs <;> rfl
  · rw [pPPM1_of_ge hxh.le, pPPM2_of_ge hxh.le, mdcPPStage5Rev2_def, ite_eq_left_iff.mpr]
    intro hnot; exfalso; apply hnot; simp only [purchaseUtil1_def, purchaseUtil2_def]
    exact ⟨by linarith, Or.inr ⟨by ring, hxh⟩⟩
theorem isMDCPPStage5Equilibrium_pPPM {v c x : ℝ} (hc : 0 < c) (hx : x ∈ omegaPPM v c) :
    IsMDCPPStage5Equilibrium v x (pPPM1 x) (pPPM2 x) := by
  rw [isMDCPPStage5Equilibrium_iff, mdcPPStage5Rev1_eq_pPPM1 hc hx, mdcPPStage5Rev2_eq_pPPM2 hc hx]
  refine ⟨by rw [pPPM1_def]; exact le_max_right _ _, by rw [pPPM2_def]; exact le_max_right _ _,
    fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases le_or_gt x (1 / 2) with hxh | hxh
    · rw [pPPM2_of_le hxh, pPPM1_of_le hxh, mdcPPStage5Rev1_def, purchaseUtil1_def,
        purchaseUtil2_def]
      split_ifs with h <;> [rcases h.2 with hlt | ⟨heq, _⟩ <;> linarith; linarith]
    · rw [pPPM2_of_ge hxh.le, pPPM1_of_ge hxh.le, mdcPPStage5Rev1_def, purchaseUtil1_def,
        purchaseUtil2_def]
      split_ifs with h <;> [rcases h.2 with hlt | ⟨_, hle⟩ <;> linarith; rfl]
  · rcases le_or_gt x (1 / 2) with hxh | hxh
    · rw [pPPM1_of_le hxh, pPPM2_of_le hxh, mdcPPStage5Rev2_def, purchaseUtil1_def,
        purchaseUtil2_def]
      split_ifs with h <;> [rcases h.2 with hlt | ⟨_, hgt⟩ <;> linarith; rfl]
    · rw [pPPM1_of_ge hxh.le, pPPM2_of_ge hxh.le, mdcPPStage5Rev2_def, purchaseUtil1_def,
        purchaseUtil2_def]
      split_ifs with h <;> [rcases h.2 with hlt | ⟨heq, _⟩ <;> linarith; linarith]

/-- Closed-form per-seller gross revenue `r^{PPM}` in the bilateral `PP` subgame under MDC. -/
noncomputable def rPPM (v c : ℝ) : ℝ :=
  if v - c ≤ 1 / 2 then 0 else if v - c ≤ 1 then (2 * v - 2 * c - 1) ^ 2 / 4 else 1 / 4
theorem rPPM_def (v c : ℝ) : rPPM v c = if v - c ≤ 1 / 2 then 0
    else if v - c ≤ 1 then (2 * v - 2 * c - 1) ^ 2 / 4 else 1 / 4 := by rfl
/-- Zero bilateral MDC revenue when `v - c ≤ 1/2`. -/
theorem rPPM_le_half {v c : ℝ} (h : v - c ≤ 1 / 2) : rPPM v c = 0 := by
  rw [rPPM_def]; split_ifs; rfl
/-- Partial-entry bilateral MDC revenue `(2v - 2c - 1)² / 4` on `1/2 < v - c ≤ 1`. -/
theorem rPPM_Ioc {v c : ℝ} (h1 : 1 / 2 < v - c) (h2 : v - c ≤ 1) :
    rPPM v c = (2 * v - 2 * c - 1) ^ 2 / 4 := by
  rw [rPPM_def]; split_ifs <;> first | rfl | linarith
/-- Full-entry bilateral MDC revenue `1/4` when `1 < v - c`. -/
theorem rPPM_gt_one {v c : ℝ} (h : 1 < v - c) : rPPM v c = 1 / 4 := by
  rw [rPPM_def]; split_ifs <;> first | rfl | linarith
theorem rPPM_nonneg (v c : ℝ) : 0 ≤ rPPM v c := by rw [rPPM_def]; split_ifs <;> positivity

private lemma integral_pPPM1_eq_rPPM (v c : ℝ) : (∫ x in omegaPPM v c, pPPM1 x) = rPPM v c := by
  have hcont : Continuous pPPM1 := by unfold pPPM1; fun_prop
  rw [omegaPPM_def]
  rcases le_or_gt (v - c) (1 / 2) with h1 | h1
  · rw [rPPM_le_half h1]; rcases lt_or_eq_of_le h1 with hlt | heq
    · rw [Set.Icc_eq_empty_iff.mpr ((min_le_right 1 (v - c)).trans_lt
        ((by linarith : v - c < 1 - (v - c)).trans_le (le_max_right 0 _))).not_ge,
        MeasureTheory.setIntegral_empty]
    · rw [show max 0 (1 - (v - c)) = 1 / 2 by rw [heq]; norm_num,
        show min 1 (v - c) = 1 / 2 by rw [heq]; norm_num,
        setIntegral_Icc_eq_intervalIntegral le_rfl, intervalIntegral.integral_same]
  · let a : ℝ := max 0 (1 - (v - c)); let b : ℝ := min 1 (v - c)
    have ha : a ≤ 1 / 2 := max_le (by norm_num) (by linarith)
    have hb : 1 / 2 ≤ b := le_min (by norm_num) h1.le
    rw [setIntegral_Icc_eq_intervalIntegral (ha.trans hb),
      intervalIntegral_split hcont a (1 / 2) b,
      intervalIntegral_eq_affine_of_eqOn a (1 / 2) (-2) 1 ha
        (fun x ⟨_, hxb⟩ ↦ by rw [pPPM1_of_le hxb]; ring),
      intervalIntegral_eq_zero_of_eqOn (1 / 2) b hb (fun x ⟨hax, _⟩ ↦ pPPM1_of_ge hax)]
    rcases le_or_gt (v - c) 1 with h2 | h2
    · rw [rPPM_Ioc h1 h2, show a = 1 - (v - c) from max_eq_right (by linarith)]; ring
    · rw [rPPM_gt_one h2, show a = 0 from max_eq_left (by linarith)]; ring
theorem rPPM_eq_integral_rev1 {v c : ℝ} (hc : 0 < c) :
    (∫ x in omegaPPM v c, mdcPPStage5Rev1 v x (pPPM1 x) (pPPM2 x)) = rPPM v c := by
  rw [MeasureTheory.setIntegral_congr_fun (omegaPPM_def v c ▸ measurableSet_Icc)
    (fun x hx ↦ mdcPPStage5Rev1_eq_pPPM1 hc hx)]; exact integral_pPPM1_eq_rPPM v c
theorem rPPM_eq_integral_rev2 {v c : ℝ} (hc : 0 < c) :
    (∫ x in omegaPPM v c, mdcPPStage5Rev2 v x (pPPM1 x) (pPPM2 x)) = rPPM v c := by
  rw [MeasureTheory.setIntegral_congr_fun (omegaPPM_def v c ▸ measurableSet_Icc)
    (fun x hx ↦ mdcPPStage5Rev2_eq_pPPM2 hc hx), omegaPPM_def]
  rcases lt_or_ge (min 1 (v - c)) (max 0 (1 - (v - c))) with hlt | hle
  · have h1 : v - c ≤ 1 / 2 := by simp only [max_def, min_def] at hlt; split_ifs at hlt <;> linarith
    rw [Set.Icc_eq_empty_iff.mpr hlt.not_ge, MeasureTheory.setIntegral_empty, rPPM_le_half h1]
  · have hp21 : pPPM2 = fun x : ℝ ↦ pPPM1 (1 - x) :=
      funext fun x ↦ by simpa only [sub_sub_cancel] using pPPM2_one_sub (1 - x)
    have h1 : 1 - min 1 (v - c) = max 0 (1 - (v - c)) := by
      simp only [max_def, min_def]; split_ifs <;> linarith
    have h2 : 1 - max 0 (1 - (v - c)) = min 1 (v - c) := by
      simp only [max_def, min_def]; split_ifs <;> linarith
    rw [setIntegral_Icc_eq_intervalIntegral hle, hp21,
      intervalIntegral.integral_comp_sub_left pPPM1 1, h1, h2,
      ← setIntegral_Icc_eq_intervalIntegral hle, ← omegaPPM_def]
    exact integral_pPPM1_eq_rPPM v c

/-- Closed-form market coverage `max(0, min(2v - 2c - 1, 1))` in the bilateral `PP` subgame. -/
noncomputable def coveragePPM (v c : ℝ) : ℝ := max 0 (min (2 * v - 2 * c - 1) 1)
theorem coveragePPM_def (v c : ℝ) : coveragePPM v c = max 0 (min (2 * v - 2 * c - 1) 1) := by rfl
theorem coveragePPM_eq_volume (v c : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1) (omegaPPM v c)).toReal = coveragePPM v c := by
  rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_eq_left.mpr (omegaPPM_subset_Icc v c),
    omegaPPM_def, Real.volume_Icc, ENNReal.toReal_ofReal', coveragePPM_def]
  simp only [max_def, min_def]; split_ifs <;> linarith

/-- Closed-form aggregate consumer surplus `CS^{PPM}` in the bilateral `PP` subgame under MDC. -/
noncomputable def csPPM (v c : ℝ) : ℝ :=
  if v - c ≤ 1 / 2 then 0 else if v - c ≤ 1 then (2 * v - 2 * c - 1) ^ 2 / 4 else v - c - 3 / 4
theorem csPPM_def (v c : ℝ) : csPPM v c = if v - c ≤ 1 / 2 then 0
    else if v - c ≤ 1 then (2 * v - 2 * c - 1) ^ 2 / 4 else v - c - 3 / 4 := by rfl
/-- Zero bilateral MDC consumer surplus when `v - c ≤ 1/2`. -/
theorem csPPM_le_half {v c : ℝ} (h : v - c ≤ 1 / 2) : csPPM v c = 0 := by
  rw [csPPM_def]; split_ifs; rfl
/-- Partial-entry bilateral MDC consumer surplus `(2v - 2c - 1)² / 4` on `1/2 < v - c ≤ 1`. -/
theorem csPPM_Ioc {v c : ℝ} (h1 : 1 / 2 < v - c) (h2 : v - c ≤ 1) :
    csPPM v c = (2 * v - 2 * c - 1) ^ 2 / 4 := by
  rw [csPPM_def]; split_ifs <;> first | rfl | linarith
/-- Full-entry bilateral MDC consumer surplus `v - c - 3/4` when `1 < v - c`. -/
theorem csPPM_gt_one {v c : ℝ} (h : 1 < v - c) : csPPM v c = v - c - 3 / 4 := by
  rw [csPPM_def]; split_ifs <;> first | rfl | linarith
private lemma max_zero_mdcPPEntryUtil_eq {v c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    max 0 (mdcPPEntryUtil v c x) = max 0 (v - c - max x (1 - x)) := by
  rw [mdcPPEntryUtil_def]; simp only [max_def]; split_ifs <;> linarith
theorem csPPM_eq_integral {v c : ℝ} (hc : 0 < c) :
    (∫ x in (0 : ℝ)..1, max 0 (mdcPPEntryUtil v c x)) = csPPM v c := by
  let g : ℝ → ℝ := fun x ↦ max 0 (mdcPPEntryUtil v c x)
  have hcont : Continuous g := by simp only [g, mdcPPEntryUtil_def]; fun_prop
  have hsym : (∫ x in (1 / 2 : ℝ)..1, g x) = ∫ x in (0 : ℝ)..(1 / 2), g x := by
    have hg1 : g = fun x ↦ g (1 - x) := by
      ext x; simp only [g, mdcPPEntryUtil_def, show 1 - (1 - x) = x by ring, max_comm x (1 - x)]
    conv_lhs => rw [hg1]
    rw [intervalIntegral.integral_comp_sub_left g 1]; norm_num
  rw [intervalIntegral_split hcont 0 (1 / 2) 1, hsym]
  rcases le_or_gt (v - c) (1 / 2) with h1 | h1
  · rw [csPPM_le_half h1, intervalIntegral_eq_zero_of_eqOn 0 (1 / 2) (by norm_num) fun x _ ↦ by
      have hmx : 1 / 2 ≤ max x (1 - x) := by simp only [max_def]; split_ifs <;> linarith
      dsimp only [g]; rw [max_zero_mdcPPEntryUtil_eq hc.le, max_eq_left (by linarith)]]; ring
  · let a : ℝ := max 0 (1 - (v - c))
    have ha0 : 0 ≤ a := le_max_left 0 _
    have ha_ge : 1 - (v - c) ≤ a := le_max_right 0 _
    have ha : a ≤ 1 / 2 := max_le (by norm_num) (by linarith)
    have hi0 : (∫ x in (0 : ℝ)..a, g x) = 0 := by
      rcases le_or_gt (v - c) 1 with h2 | h2
      · have ha_eq : a = 1 - (v - c) := max_eq_right (by linarith)
        exact intervalIntegral_eq_zero_of_eqOn 0 a ha0 fun x ⟨_, hxb⟩ ↦ by
          dsimp only [g]; rw [max_zero_mdcPPEntryUtil_eq hc.le,
            max_eq_right (by linarith : x ≤ 1 - x), max_eq_left (by linarith)]
      · rw [show a = 0 from max_eq_left (by linarith), intervalIntegral.integral_same]
    rw [intervalIntegral_split hcont 0 a (1 / 2), hi0, zero_add,
      intervalIntegral_eq_affine_of_eqOn a (1 / 2) 1 (v - c - 1) ha (fun x ⟨hax, hxb⟩ ↦ by
        dsimp only [g]; rw [max_zero_mdcPPEntryUtil_eq hc.le,
          max_eq_right (by linarith : x ≤ 1 - x), max_eq_right (by linarith)]; ring)]
    rcases le_or_gt (v - c) 1 with h2 | h2
    · rw [csPPM_Ioc h1 h2, show a = 1 - (v - c) from max_eq_right (by linarith)]; ring
    · rw [csPPM_gt_one h2, show a = 0 from max_eq_left (by linarith)]; ring

/-- Social welfare `SW^{PPM} = CS^{PPM} + 2 * r^{PPM}` in the bilateral `PP` subgame under MDC. -/
noncomputable def swPPM (v c : ℝ) : ℝ := csPPM v c + 2 * rPPM v c
theorem swPPM_def (v c : ℝ) : swPPM v c = csPPM v c + 2 * rPPM v c := by rfl
/-- Zero bilateral MDC social welfare when `v - c ≤ 1/2`. -/
theorem swPPM_le_half {v c : ℝ} (h : v - c ≤ 1 / 2) : swPPM v c = 0 := by
  rw [swPPM_def, csPPM_le_half h, rPPM_le_half h]; ring
/-- Partial-entry bilateral MDC social welfare `3(2v - 2c - 1)² / 4` on `1/2 < v - c ≤ 1`. -/
theorem swPPM_Ioc {v c : ℝ} (h1 : 1 / 2 < v - c) (h2 : v - c ≤ 1) :
    swPPM v c = 3 * (2 * v - 2 * c - 1) ^ 2 / 4 := by
  rw [swPPM_def, csPPM_Ioc h1 h2, rPPM_Ioc h1 h2]; ring
/-- Full-entry bilateral MDC social welfare `v - c - 1/4` when `1 < v - c`. -/
theorem swPPM_gt_one {v c : ℝ} (h : 1 < v - c) : swPPM v c = v - c - 1 / 4 := by
  rw [swPPM_def, csPPM_gt_one h, rPPM_gt_one h]; ring

/-- Bilateral `PP` pricing subgame characterization under MDC. -/
theorem lemma_mdc_pp_subgame {v c : ℝ} (hc : 0 < c) :
    (omegaPPM v c = ∅ ↔ v ≤ 1 / 2 ∨ v - 1 / 2 < c) ∧
    ((omegaPPM v c).Nonempty ↔ 1 / 2 < v ∧ c ≤ v - 1 / 2) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ mdcPPEntryUtil v c x ↔ x ∈ omegaPPM v c) ∧
    (∀ x ∈ omegaPPM v c, IsMDCPPStage5Equilibrium v x (pPPM1 x) (pPPM2 x)) ∧
    (∫ x in omegaPPM v c, mdcPPStage5Rev1 v x (pPPM1 x) (pPPM2 x)) = rPPM v c ∧
    (∫ x in omegaPPM v c, mdcPPStage5Rev2 v x (pPPM1 x) (pPPM2 x)) = rPPM v c ∧
    (volume.restrict (Set.Icc (0 : ℝ) 1) (omegaPPM v c)).toReal = coveragePPM v c ∧
    (∫ x in (0 : ℝ)..1, max 0 (mdcPPEntryUtil v c x)) = csPPM v c ∧
    (1 / 2 < v - c → v - c ≤ 1 → swPPM v c = 3 * (2 * v - 2 * c - 1) ^ 2 / 4) ∧
    (1 < v - c → swPPM v c = v - c - 1 / 4) :=
  ⟨omegaPPM_eq_empty_iff hc, omegaPPM_nonempty_iff hc,
    fun _ hx ↦ mdcPPEntryUtil_nonneg_iff_mem_omegaPPM hc hx,
    fun _ hx ↦ isMDCPPStage5Equilibrium_pPPM hc hx, rPPM_eq_integral_rev1 hc,
    rPPM_eq_integral_rev2 hc, coveragePPM_eq_volume v c, csPPM_eq_integral hc,
    fun h1 h2 ↦ swPPM_Ioc h1 h2, fun h ↦ swPPM_gt_one h⟩

end MDCPPSubgame

section MDCPNSubgame

/-- Informed seller 1's Stage-5 revenue at entrant `x` in `PN` given uniform price `p₂`. -/
noncomputable def mdcPNStage5Rev1 (v x p₂ q₁ : ℝ) : ℝ :=
  if 0 ≤ purchaseUtil1 v x q₁ ∧ purchaseUtil2 v x p₂ ≤ purchaseUtil1 v x q₁ then q₁ else 0
theorem mdcPNStage5Rev1_def (v x p₂ q₁ : ℝ) : mdcPNStage5Rev1 v x p₂ q₁ =
    if 0 ≤ purchaseUtil1 v x q₁ ∧ purchaseUtil2 v x p₂ ≤ purchaseUtil1 v x q₁ then q₁ else 0 := by
  rfl
/-- Seller 1's optimal Stage-5 personalized price `max(0, min(v - x, 1 + p₂ - 2x))` in `PN`. -/
def pPNMBestResp1 (v p₂ x : ℝ) : ℝ := max 0 (min (v - x) (1 + p₂ - 2 * x))
theorem pPNMBestResp1_def (v p₂ x : ℝ) :
    pPNMBestResp1 v p₂ x = max 0 (min (v - x) (1 + p₂ - 2 * x)) := by rfl
theorem mdcPNStage5Rev1_le_bestResp (v x p₂ : ℝ) {q₁ : ℝ} (hq₁ : 0 ≤ q₁) :
    mdcPNStage5Rev1 v x p₂ q₁ ≤ mdcPNStage5Rev1 v x p₂ (pPNMBestResp1 v p₂ x) := by
  rcases le_or_gt 0 (min (v - x) (1 + p₂ - 2 * x)) with hpos | hneg
  · have hrhs : mdcPNStage5Rev1 v x p₂ (pPNMBestResp1 v p₂ x) = min (v - x) (1 + p₂ - 2 * x) := by
      rw [pPNMBestResp1_def, max_eq_right hpos, mdcPNStage5Rev1_def, ite_eq_left_iff.mpr]
      intro hnot; exfalso; apply hnot; simp only [purchaseUtil1_def, purchaseUtil2_def]
      exact ⟨by linarith [min_le_left (v - x) (1 + p₂ - 2 * x)],
        by linarith [min_le_right (v - x) (1 + p₂ - 2 * x)]⟩
    rw [hrhs, mdcPNStage5Rev1_def]; simp only [purchaseUtil1_def, purchaseUtil2_def]
    split_ifs with h <;> [exact le_min (by linarith [h.1]) (by linarith [h.2]); exact hpos]
  · rw [pPNMBestResp1_def, max_eq_left hneg.le, mdcPNStage5Rev1_def, mdcPNStage5Rev1_def, ite_self]
    simp only [purchaseUtil1_def, purchaseUtil2_def]; split_ifs with h1
    · exfalso; linarith [le_min (by linarith [h1.1] : q₁ ≤ v - x)
        (by linarith [h1.2] : q₁ ≤ 1 + p₂ - 2 * x)]
    · rfl

/-- Entrant `x`'s continuation utility `max(0, purchaseUtil2 v x p₂e) - c` in `PN`. -/
def mdcPNEntryUtil (v c p₂e x : ℝ) : ℝ := max 0 (purchaseUtil2 v x p₂e) - c
theorem mdcPNEntryUtil_def (v c p₂e x : ℝ) :
    mdcPNEntryUtil v c p₂e x = max 0 (purchaseUtil2 v x p₂e) - c := by rfl
theorem mdcPNEntryUtil_eq_realized (v c p₂ x : ℝ) :
    max (-c) (max (exAnteUtil1 v c x (pPNMBestResp1 v p₂ x) true)
      (exAnteUtil2 v c x p₂ true)) = mdcPNEntryUtil v c p₂ x := by
  simp only [exAnteUtil1_true, exAnteUtil2_true, purchaseUtil1_def, purchaseUtil2_def,
    pPNMBestResp1_def, mdcPNEntryUtil_def, max_def, min_def]; split_ifs <;> linarith
/-- Anticipated lower entry threshold `x̂^{PNM}(p₂^e) = min(1, max(0, 1 - (v - c - p₂^e)))`. -/
def xHatPNM (v c p₂e : ℝ) : ℝ := min 1 (max 0 (1 - (v - c - p₂e)))
theorem xHatPNM_def (v c p₂e : ℝ) :
    xHatPNM v c p₂e = min 1 (max 0 (1 - (v - c - p₂e))) := by rfl
theorem xHatPNM_mem_Icc (v c p₂e : ℝ) : xHatPNM v c p₂e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left 0 _), min_le_left 1 _⟩
theorem mdcPNEntryUtil_nonneg_iff {v c p₂e x : ℝ} (hc : 0 < c) :
    0 ≤ mdcPNEntryUtil v c p₂e x ↔ 1 - (v - c - p₂e) ≤ x := by
  rw [mdcPNEntryUtil_def, purchaseUtil2_def]
  simp only [max_def]; split_ifs <;> constructor <;> intro h <;> linarith

/-- Uninformed seller 2's buyer set in `PN` given entry threshold `xHat` and price `p`. -/
def pnmBuyerSet2 (v xHat p : ℝ) : Set ℝ :=
  {x ∈ Set.Icc 0 1 | xHat ≤ x ∧ 0 ≤ purchaseUtil2 v x p ∧
    ¬ (0 ≤ purchaseUtil1 v x (pPNMBestResp1 v p x) ∧
      purchaseUtil2 v x p ≤ purchaseUtil1 v x (pPNMBestResp1 v p x))}
theorem pnmBuyerSet2_def (v xHat p : ℝ) : pnmBuyerSet2 v xHat p =
    {x ∈ Set.Icc 0 1 | xHat ≤ x ∧ 0 ≤ purchaseUtil2 v x p ∧
      ¬ (0 ≤ purchaseUtil1 v x (pPNMBestResp1 v p x) ∧
        purchaseUtil2 v x p ≤ purchaseUtil1 v x (pPNMBestResp1 v p x))} := by rfl
/-- Closed-form demand `D₂(p, x̂)` of uninformed seller 2 in `PN`. -/
noncomputable def pnmDemand2 (v xHat p : ℝ) : ℝ :=
  max 0 (1 - max xHat (max ((1 + p) / 2) (1 - v + p)))
theorem pnmDemand2_def (v xHat p : ℝ) :
    pnmDemand2 v xHat p = max 0 (1 - max xHat (max ((1 + p) / 2) (1 - v + p))) := by rfl
theorem pnmDemand2_eq_volume (v : ℝ) {xHat : ℝ} (hxHat : 0 ≤ xHat) (p : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1) (pnmBuyerSet2 v xHat p)).toReal =
      pnmDemand2 v xHat p := by
  let l : ℝ := max xHat (max ((1 + p) / 2) (1 - v + p))
  have hsub0 : pnmBuyerSet2 v xHat p ⊆ Set.Icc 0 1 := fun x hx ↦ ((pnmBuyerSet2_def _ _ _) ▸ hx).1
  have hsub1 : Set.Ioc l 1 ⊆ pnmBuyerSet2 v xHat p := by
    intro x ⟨hlx, hx1⟩; simp only [l, max_lt_iff] at hlx; rcases hlx with ⟨hxHat_lt, hp1, hp2⟩
    rw [pnmBuyerSet2_def]; simp only [Set.mem_ofPred_eq, purchaseUtil2_def]
    refine ⟨⟨hxHat.trans hxHat_lt.le, hx1⟩, hxHat_lt.le, by linarith, ?_⟩
    rw [pPNMBestResp1_def, max_eq_left (min_le_of_right_le (by linarith)), purchaseUtil1_def]
    rintro ⟨_, hle⟩; linarith
  have hsub2 : pnmBuyerSet2 v xHat p ⊆ Set.Icc l 1 := by
    intro x hx; rw [pnmBuyerSet2_def] at hx
    rcases hx with ⟨⟨_, hx1⟩, hxHat_le, hpu2, hnot1⟩; rw [purchaseUtil2_def] at hpu2
    refine ⟨max_le hxHat_le (max_le ?_ (by linarith)), hx1⟩
    by_contra hlt; apply hnot1
    rw [pPNMBestResp1_def, min_eq_right (by linarith : 1 + p - 2 * x ≤ v - x),
      max_eq_right (by linarith : 0 ≤ 1 + p - 2 * x), purchaseUtil1_def, purchaseUtil2_def]
    exact ⟨by linarith, by linarith⟩
  rw [volume_restrict_Icc_of_subset hsub0 Real.volume_Ioc hsub1 hsub2, max_comm, pnmDemand2_def]

/-- Seller 2's gross revenue `p * D₂(p, x̂)` in the `PN` subgame. -/
noncomputable def pnmRev2 (v xHat p : ℝ) : ℝ := p * pnmDemand2 v xHat p
theorem pnmRev2_def (v xHat p : ℝ) : pnmRev2 v xHat p = p * pnmDemand2 v xHat p := by rfl
theorem pnmRev2_le_one_eighth (v xHat : ℝ) {p : ℝ} (hp : 0 ≤ p) : pnmRev2 v xHat p ≤ 1 / 8 := by
  rw [pnmRev2_def, pnmDemand2_def]
  have hm0 : (1 + p) / 2 ≤ max xHat (max ((1 + p) / 2) (1 - v + p)) :=
    (le_max_left _ _).trans (le_max_right xHat _)
  rcases le_or_gt 1 p with hp1 | hp1
  · rw [max_eq_left (by linarith), mul_zero]; norm_num
  · have hmul := mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith) :
      max 0 (1 - max xHat (max ((1 + p) / 2) (1 - v + p))) ≤ (1 - p) / 2) hp
    have hsq : 0 ≤ (p - 1 / 2) ^ 2 / 2 := by positivity
    linarith [show 1 / 8 - p * ((1 - p) / 2) = (p - 1 / 2) ^ 2 / 2 by ring]

/-- Rational-expectations equilibrium predicate for `(xHat, p₂)` in the `PN` subgame under MDC. -/
def IsMDCPNRationalExpectationsEq (v c xHat p₂ : ℝ) : Prop :=
  xHat = xHatPNM v c p₂ ∧ 0 ≤ p₂ ∧ ∀ p : ℝ, 0 ≤ p → pnmRev2 v xHat p ≤ pnmRev2 v xHat p₂
theorem isMDCPNRationalExpectationsEq_def (v c xHat p₂ : ℝ) :
    IsMDCPNRationalExpectationsEq v c xHat p₂ = (xHat = xHatPNM v c p₂ ∧ 0 ≤ p₂ ∧
      ∀ p : ℝ, 0 ≤ p → pnmRev2 v xHat p ≤ pnmRev2 v xHat p₂) := by rfl

/-- Selected equilibrium entry set `Ω^{PNM}` in the `PN` subgame under MDC. -/
noncomputable def omegaPNM (v c : ℝ) : Set ℝ :=
  if v - c < 3 / 4 then ∅ else Set.Icc (max 0 (3 / 2 - (v - c))) 1
theorem omegaPNM_def (v c : ℝ) :
    omegaPNM v c = if v - c < 3 / 4 then ∅ else Set.Icc (max 0 (3 / 2 - (v - c))) 1 := by rfl
@[simp] theorem omegaPNM_lt {v c : ℝ} (h : v - c < 3 / 4) : omegaPNM v c = ∅ := by
  rw [omegaPNM_def]; split_ifs; rfl
@[simp] theorem omegaPNM_ge {v c : ℝ} (h : 3 / 4 ≤ v - c) :
    omegaPNM v c = Set.Icc (max 0 (3 / 2 - (v - c))) 1 := by
  rw [omegaPNM_def]; split_ifs <;> first | rfl | linarith
/-- Selected equilibrium personalized price `p_1^{PNM}(x) = max(3/2 - 2x, 0)` of seller 1. -/
noncomputable def pPNM1 (x : ℝ) : ℝ := max (3 / 2 - 2 * x) 0
theorem pPNM1_def (x : ℝ) : pPNM1 x = max (3 / 2 - 2 * x) 0 := by rfl
/-- Selected equilibrium uniform price `p_{2,∅}^{PNM} = 1/2` of seller 2 in `PN`. -/
noncomputable def pPNM2 : ℝ := 1 / 2
@[simp] theorem pPNM2_def : pPNM2 = 1 / 2 := by rfl
/-- Selected equilibrium gross revenue `r_1^{PNM}` of the informed seller 1 in `PN`. -/
noncomputable def rPNM1 (v c : ℝ) : ℝ :=
  if v - c < 3 / 4 then 0 else (3 / 4 - max 0 (3 / 2 - (v - c))) ^ 2
theorem rPNM1_def (v c : ℝ) :
    rPNM1 v c = if v - c < 3 / 4 then 0 else (3 / 4 - max 0 (3 / 2 - (v - c))) ^ 2 := by rfl
@[simp] theorem rPNM1_lt {v c : ℝ} (h : v - c < 3 / 4) : rPNM1 v c = 0 := by
  rw [rPNM1_def]; split_ifs; rfl
@[simp] theorem rPNM1_ge {v c : ℝ} (h : 3 / 4 ≤ v - c) :
    rPNM1 v c = (3 / 4 - max 0 (3 / 2 - (v - c))) ^ 2 := by
  rw [rPNM1_def]; split_ifs <;> first | rfl | linarith
/-- Selected equilibrium gross revenue `r_2^{PNM}` of the uninformed seller 2 in `PN`. -/
noncomputable def rPNM2 (v c : ℝ) : ℝ := if v - c < 3 / 4 then 0 else 1 / 8
theorem rPNM2_def (v c : ℝ) : rPNM2 v c = if v - c < 3 / 4 then 0 else 1 / 8 := by rfl
@[simp] theorem rPNM2_lt {v c : ℝ} (h : v - c < 3 / 4) : rPNM2 v c = 0 := by
  rw [rPNM2_def]; split_ifs; rfl
@[simp] theorem rPNM2_ge {v c : ℝ} (h : 3 / 4 ≤ v - c) : rPNM2 v c = 1 / 8 := by
  rw [rPNM2_def]; split_ifs <;> first | rfl | linarith
/-- Aggregate consumer surplus `CS^{PNM}` under the selected `PN` equilibrium. -/
noncomputable def csPNM (v c : ℝ) : ℝ :=
  if v - c < 3 / 4 then 0 else if v - c < 3 / 2 then (v - c - 1 / 2) ^ 2 / 2 else v - c - 1
theorem csPNM_def (v c : ℝ) : csPNM v c = if v - c < 3 / 4 then 0
    else if v - c < 3 / 2 then (v - c - 1 / 2) ^ 2 / 2 else v - c - 1 := by rfl
@[simp] theorem csPNM_lt {v c : ℝ} (h : v - c < 3 / 4) : csPNM v c = 0 := by
  rw [csPNM_def]; split_ifs; rfl
@[simp] theorem csPNM_Ico {v c : ℝ} (h1 : 3 / 4 ≤ v - c) (h2 : v - c < 3 / 2) :
    csPNM v c = (v - c - 1 / 2) ^ 2 / 2 := by
  rw [csPNM_def]; split_ifs <;> first | rfl | linarith
@[simp] theorem csPNM_ge {v c : ℝ} (h : 3 / 2 ≤ v - c) : csPNM v c = v - c - 1 := by
  rw [csPNM_def]; split_ifs <;> first | rfl | linarith

theorem pnmRev2_selected_eq {v c : ℝ} (hc : 0 < c) (hvc : 3 / 4 ≤ v - c) :
    pnmRev2 v (max 0 (3 / 2 - (v - c))) pPNM2 = 1 / 8 := by
  rw [pPNM2_def, pnmRev2_def, pnmDemand2_def, show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num,
    max_eq_left (by linarith : 1 - v + 1 / 2 ≤ 3 / 4),
    max_eq_right (max_le (by norm_num) (by linarith)), max_eq_right (by norm_num)]; norm_num
theorem isMDCPNRationalExpectationsEq_selected {v c : ℝ} (hc : 0 < c) (hvc : 3 / 4 ≤ v - c) :
    IsMDCPNRationalExpectationsEq v c (max 0 (3 / 2 - (v - c))) pPNM2 := by
  rw [isMDCPNRationalExpectationsEq_def]
  refine ⟨?_, by rw [pPNM2_def]; norm_num, fun p hp ↦ ?_⟩
  · rw [xHatPNM_def, pPNM2_def, show 1 - (v - c - (1 / 2 : ℝ)) = 3 / 2 - (v - c) by ring]
    exact (min_eq_right (max_le (by norm_num) (by linarith))).symm
  · rw [pnmRev2_selected_eq hc hvc]; exact pnmRev2_le_one_eighth v _ hp
theorem eq_one_of_isMDCPNRationalExpectationsEq_of_lt {v c xHat p₂ : ℝ} (hc : 0 < c)
    (hvc : v - c < 3 / 4) (heq : IsMDCPNRationalExpectationsEq v c xHat p₂) : xHat = 1 := by
  rcases heq with ⟨hxHat, hp₂, hopt⟩
  rcases lt_or_eq_of_le (hxHat ▸ (xHatPNM_mem_Icc v c p₂).2) with hlt1 | rfl; swap; · rfl
  exfalso
  have hx_eq : xHat = 1 - (v - c - p₂) := by
    rw [xHatPNM_def] at hxHat
    have hlt_max : max 0 (1 - (v - c - p₂)) < 1 := by
      by_contra hge; linarith [show xHat = 1 by rw [hxHat, min_eq_left (le_of_not_gt hge)]]
    rw [hxHat, min_eq_right hlt_max.le, max_eq_right (by linarith)]
  rcases lt_or_ge ((1 + p₂) / 2) xHat with hcase | hcase
  · let ε : ℝ := min (2 * (xHat - (1 + p₂) / 2)) c
    have hε : 0 < ε := lt_min (by linarith) hc
    have hdev := hopt (p₂ + ε) (by linarith)
    rw [pnmRev2_def, pnmRev2_def, pnmDemand2_def, pnmDemand2_def,
      max_eq_left (max_le (by linarith [min_le_left (2 * (xHat - (1 + p₂) / 2)) c])
        (by linarith [min_le_right (2 * (xHat - (1 + p₂) / 2)) c])),
      max_eq_left (max_le hcase.le (by linarith)), max_eq_right (by linarith)] at hdev; nlinarith
  · let ε : ℝ := min (1 / 2 - p₂) (2 * ((1 + p₂) / 2 - (xHat - c)))
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hε1 : p₂ + ε ≤ 1 / 2 :=
      by linarith [min_le_left (1 / 2 - p₂) (2 * ((1 + p₂) / 2 - (xHat - c)))]
    have hε2 : 1 - v + (p₂ + ε) ≤ (1 + (p₂ + ε)) / 2 :=
      by linarith [min_le_right (1 / 2 - p₂) (2 * ((1 + p₂) / 2 - (xHat - c)))]
    have hdev := hopt (p₂ + ε) (by linarith)
    rw [pnmRev2_def, pnmRev2_def, pnmDemand2_def, pnmDemand2_def, max_eq_left hε2,
      max_eq_right (by linarith : xHat ≤ (1 + (p₂ + ε)) / 2),
      max_eq_left (by linarith : 1 - v + p₂ ≤ (1 + p₂) / 2), max_eq_right hcase,
      max_eq_right (by linarith), max_eq_right (by linarith)] at hdev
    nlinarith [show (p₂ + ε) * (1 - (1 + (p₂ + ε)) / 2) - p₂ * (1 - (1 + p₂) / 2) =
      ε * (1 - 2 * p₂ - ε) / 2 by ring]

theorem pPNMBestResp1_eq_pPNM1 {v c x : ℝ} (hc : 0 < c) (hx : x ∈ omegaPNM v c) :
    pPNMBestResp1 v pPNM2 x = pPNM1 x := by
  rcases lt_or_ge (v - c) (3 / 4) with hlt | hge
  · rw [omegaPNM_lt hlt] at hx; exact hx.elim
  · rw [omegaPNM_ge hge] at hx; have hlo : 3 / 2 - (v - c) ≤ x := (le_max_right 0 _).trans hx.1
    rw [pPNMBestResp1_def, pPNM2_def, pPNM1_def,
      show 1 + (1 / 2 : ℝ) - 2 * x = 3 / 2 - 2 * x by ring, min_eq_right (by linarith), max_comm]
theorem mdcPNStage5Rev1_eq_pPNM1 {v c x : ℝ} (hc : 0 < c) (hx : x ∈ omegaPNM v c) :
    mdcPNStage5Rev1 v x pPNM2 (pPNM1 x) = pPNM1 x := by
  rcases lt_or_ge (v - c) (3 / 4) with hlt | hge
  · rw [omegaPNM_lt hlt] at hx; exact hx.elim
  · rw [omegaPNM_ge hge] at hx; have hlo : 3 / 2 - (v - c) ≤ x := (le_max_right 0 _).trans hx.1
    rcases le_or_gt x (3 / 4) with hxh | hxh
    · rw [show pPNM1 x = 3 / 2 - 2 * x by rw [pPNM1_def]; exact max_eq_left (by linarith),
        mdcPNStage5Rev1_def, pPNM2_def, ite_eq_left_iff.mpr]
      intro hnot; exfalso; apply hnot
      simp only [purchaseUtil1_def, purchaseUtil2_def]; exact ⟨by linarith, by linarith⟩
    · rw [show pPNM1 x = 0 by rw [pPNM1_def]; exact max_eq_right (by linarith),
        mdcPNStage5Rev1_def]; split_ifs <;> rfl
theorem rPNM1_eq_integral {v c : ℝ} (hc : 0 < c) :
    (∫ x in omegaPNM v c, mdcPNStage5Rev1 v x pPNM2 (pPNM1 x)) = rPNM1 v c := by
  rcases lt_or_ge (v - c) (3 / 4) with hlt | hge
  · rw [omegaPNM_lt hlt, MeasureTheory.setIntegral_empty, rPNM1_lt hlt]
  · rw [MeasureTheory.setIntegral_congr_fun (omegaPNM_ge hge ▸ measurableSet_Icc)
      (fun x hx ↦ mdcPNStage5Rev1_eq_pPNM1 hc hx), omegaPNM_ge hge, rPNM1_ge hge]
    let a : ℝ := max 0 (3 / 2 - (v - c))
    have ha34 : a ≤ 3 / 4 := max_le (by norm_num) (by linarith)
    have hcont : Continuous pPNM1 := by unfold pPNM1; fun_prop
    rw [setIntegral_Icc_eq_intervalIntegral (ha34.trans (by norm_num)),
      intervalIntegral_split hcont a (3 / 4) 1,
      intervalIntegral_eq_affine_of_eqOn a (3 / 4) (-2) (3 / 2) ha34
        (fun x ⟨_, hxb⟩ ↦ by rw [pPNM1_def, max_eq_left (by linarith)]; ring),
      intervalIntegral_eq_zero_of_eqOn (3 / 4) 1 (by norm_num)
        (fun x ⟨hax, _⟩ ↦ by rw [pPNM1_def, max_eq_right (by linarith)])]; ring
theorem csPNM_eq_setIntegral {v c : ℝ} (hc : 0 < c) :
    (∫ x in omegaPNM v c, mdcPNEntryUtil v c pPNM2 x) = csPNM v c := by
  rcases lt_or_ge (v - c) (3 / 4) with hlt | hge
  · rw [omegaPNM_lt hlt, MeasureTheory.setIntegral_empty, csPNM_lt hlt]
  · let a : ℝ := max 0 (3 / 2 - (v - c))
    have ha1 : a ≤ 1 := max_le (by norm_num) (by linarith)
    rw [omegaPNM_ge hge, setIntegral_Icc_eq_intervalIntegral ha1,
      intervalIntegral_eq_affine_of_eqOn a 1 1 (v - c - 3 / 2) ha1 (fun x ⟨hax, _⟩ ↦ by
        have hlo : 3 / 2 - (v - c) ≤ x := (le_max_right 0 _).trans hax
        rw [mdcPNEntryUtil_def, pPNM2_def, purchaseUtil2_def, max_eq_right (by linarith)]; ring)]
    rcases lt_or_ge (v - c) (3 / 2) with h2 | h2
    · rw [csPNM_Ico hge h2, show a = 3 / 2 - (v - c) from max_eq_right (by linarith)]; ring
    · rw [csPNM_ge h2, show a = 0 from max_eq_left (by linarith)]; ring

/-- Unilateral `PN` pricing subgame characterization under MDC. -/
theorem lemma_mdc_pn_subgame {v c : ℝ} (hc : 0 < c) :
    (3 / 4 ≤ v - c →
      IsMDCPNRationalExpectationsEq v c (max 0 (3 / 2 - (v - c))) pPNM2 ∧
      (∀ x ∈ omegaPNM v c, pPNMBestResp1 v pPNM2 x = pPNM1 x) ∧
      pnmRev2 v (max 0 (3 / 2 - (v - c))) pPNM2 = rPNM2 v c ∧
      (∀ xHat p₂ : ℝ, IsMDCPNRationalExpectationsEq v c xHat p₂ → pnmRev2 v xHat p₂ ≤ rPNM2 v c) ∧
      (∫ x in omegaPNM v c, mdcPNStage5Rev1 v x pPNM2 (pPNM1 x)) = rPNM1 v c ∧
      (∫ x in omegaPNM v c, mdcPNEntryUtil v c pPNM2 x) = csPNM v c) ∧
    (v - c < 3 / 4 → omegaPNM v c = ∅ ∧ rPNM1 v c = 0 ∧ rPNM2 v c = 0 ∧
      ∀ xHat p₂ : ℝ, IsMDCPNRationalExpectationsEq v c xHat p₂ → xHat = 1) :=
  ⟨fun hge ↦ ⟨isMDCPNRationalExpectationsEq_selected hc hge,
      fun _ hx ↦ pPNMBestResp1_eq_pPNM1 hc hx, by rw [pnmRev2_selected_eq hc hge, rPNM2_ge hge],
      fun xHat _ hree ↦ by rw [rPNM2_ge hge]; exact pnmRev2_le_one_eighth v xHat hree.2.1,
      rPNM1_eq_integral hc, csPNM_eq_setIntegral hc⟩,
    fun hlt ↦ ⟨omegaPNM_lt hlt, rPNM1_lt hlt, rPNM2_lt hlt,
      fun _ _ hree ↦ eq_one_of_isMDCPNRationalExpectationsEq_of_lt hc hlt hree⟩⟩

/-- Uninformed seller 2's revenue `(2(v - c) - 1)(1 - (v - c))` in the alternative `PN` REE. -/
def rPNM2Alt (v c : ℝ) : ℝ := (2 * (v - c) - 1) * (1 - (v - c))
theorem rPNM2Alt_def (v c : ℝ) : rPNM2Alt v c = (2 * (v - c) - 1) * (1 - (v - c)) := by rfl
theorem rPNM2_lt_rNDC {v c : ℝ} (hv : 0 < v) (hc : 0 < c) : rPNM2 v c < rNDC v := by
  rcases lt_or_ge (v - c) (3 / 4) with hlt | hge
  · rw [rPNM2_lt hlt]; exact rNDC_pos hv
  · rw [rPNM2_ge hge]; rcases lt_or_ge v 1 with h1 | h1
    · rw [rNDC_lt_one h1]; nlinarith
    · rcases lt_or_ge v (3 / 2) with h2 | h2
      · rw [rNDC_Ico h1 h2]; linarith
      · rw [rNDC_ge h2]; norm_num
/-- Alternative smaller-entry `PN` rational-expectations equilibrium on `3/4 < v - c ≤ 1`. -/
theorem remark_mdc_pn_alternative {v c : ℝ} (hc : 0 < c) (hlo : 3 / 4 < v - c) (hhi : v - c ≤ 1) :
    IsMDCPNRationalExpectationsEq v c (v - c) (2 * (v - c) - 1) ∧
    pnmRev2 v (v - c) (2 * (v - c) - 1) = rPNM2Alt v c ∧
    rPNM2 v c - rPNM2Alt v c = 2 * (v - c - 3 / 4) ^ 2 ∧
    0 < rPNM2 v c - rPNM2Alt v c ∧ 0 < rNDC v - rPNM2 v c ∧
    rNDC v - rPNM2 v c < rNDC v - rPNM2Alt v c := by
  have hrev_eq : pnmRev2 v (v - c) (2 * (v - c) - 1) = rPNM2Alt v c := by
    rw [pnmRev2_def, pnmDemand2_def, rPNM2Alt_def,
      show (1 + (2 * (v - c) - 1)) / 2 = v - c by ring,
      max_eq_left (by linarith : 1 - v + (2 * (v - c) - 1) ≤ v - c), max_self,
      max_eq_right (by linarith)]
  have hree : IsMDCPNRationalExpectationsEq v c (v - c) (2 * (v - c) - 1) := by
    rw [isMDCPNRationalExpectationsEq_def]
    refine ⟨by rw [xHatPNM_def, show 1 - (v - c - (2 * (v - c) - 1)) = v - c by ring,
        max_eq_right (by linarith), min_eq_right hhi], by linarith, fun p hp ↦ ?_⟩
    rw [hrev_eq, rPNM2Alt_def, pnmRev2_def, pnmDemand2_def]
    have hm1 : v - c ≤ max (v - c) (max ((1 + p) / 2) (1 - v + p)) := le_max_left _ _
    have hm2 : (1 + p) / 2 ≤ max (v - c) (max ((1 + p) / 2) (1 - v + p)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    rcases le_or_gt p (2 * (v - c) - 1) with hple | hpgt
    · exact (mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) hp).trans
        (mul_le_mul_of_nonneg_right hple (by linarith))
    · rcases le_or_gt 1 p with hp1 | hp1
      · rw [max_eq_left (by linarith), mul_zero]; exact mul_nonneg (by linarith) (by linarith)
      · have hmul := mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith) :
          max 0 (1 - max (v - c) (max ((1 + p) / 2) (1 - v + p))) ≤ (1 - p) / 2) hp
        have hpos : 0 ≤ (p - (2 * (v - c) - 1)) * (p + 2 * (v - c) - 2) / 2 :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
        linarith [show (2 * (v - c) - 1) * (1 - (v - c)) - p * ((1 - p) / 2) =
          (p - (2 * (v - c) - 1)) * (p + 2 * (v - c) - 2) / 2 by ring]
  have hdiff_eq : rPNM2 v c - rPNM2Alt v c = 2 * (v - c - 3 / 4) ^ 2 := by
    rw [rPNM2_ge hlo.le, rPNM2Alt_def]; ring
  have hdiff_pos : 0 < rPNM2 v c - rPNM2Alt v c :=
    hdiff_eq ▸ mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  have ht_pos : 0 < rNDC v - rPNM2 v c := sub_pos.mpr (rPNM2_lt_rNDC (by linarith) hc)
  exact ⟨hree, hrev_eq, hdiff_eq, hdiff_pos, ht_pos, by linarith⟩

end MDCPNSubgame

section MDCNPSubgame

/-- Informed seller 2's Stage-5 revenue at entrant `x` in `NP` given uniform price `p₁`. -/
noncomputable def mdcNPStage5Rev2 (v x p₁ q₂ : ℝ) : ℝ :=
  if 0 ≤ purchaseUtil2 v x q₂ ∧ purchaseUtil1 v x p₁ ≤ purchaseUtil2 v x q₂ then q₂ else 0
theorem mdcNPStage5Rev2_def (v x p₁ q₂ : ℝ) : mdcNPStage5Rev2 v x p₁ q₂ =
    if 0 ≤ purchaseUtil2 v x q₂ ∧ purchaseUtil1 v x p₁ ≤ purchaseUtil2 v x q₂ then q₂ else 0 := by
  rfl
@[simp] theorem mdcNPStage5Rev2_eq_pn (v x p₁ q₂ : ℝ) :
    mdcNPStage5Rev2 v x p₁ q₂ = mdcPNStage5Rev1 v (1 - x) p₁ q₂ := by
  rw [mdcNPStage5Rev2_def, mdcPNStage5Rev1_def]
  simp only [purchaseUtil1_def, purchaseUtil2_def, show 1 - (1 - x) = x by ring]
/-- Seller 2's optimal Stage-5 personalized price `max(0, min(v - (1 - x), 2x + p₁ - 1))`. -/
def pNPMBestResp2 (v p₁ x : ℝ) : ℝ := max 0 (min (v - (1 - x)) (2 * x + p₁ - 1))
theorem pNPMBestResp2_def (v p₁ x : ℝ) :
    pNPMBestResp2 v p₁ x = max 0 (min (v - (1 - x)) (2 * x + p₁ - 1)) := by rfl
@[simp] theorem pNPMBestResp2_eq_pn (v p₁ x : ℝ) :
    pNPMBestResp2 v p₁ x = pPNMBestResp1 v p₁ (1 - x) := by
  rw [pNPMBestResp2_def, pPNMBestResp1_def]; congr 2; ring
/-- Entrant `x`'s continuation utility `max(0, purchaseUtil1 v x p₁e) - c` in `NP`. -/
def mdcNPEntryUtil (v c p₁e x : ℝ) : ℝ := max 0 (purchaseUtil1 v x p₁e) - c
theorem mdcNPEntryUtil_def (v c p₁e x : ℝ) :
    mdcNPEntryUtil v c p₁e x = max 0 (purchaseUtil1 v x p₁e) - c := by rfl
@[simp] theorem mdcNPEntryUtil_eq_pn (v c p₁e x : ℝ) :
    mdcNPEntryUtil v c p₁e x = mdcPNEntryUtil v c p₁e (1 - x) := by
  rw [mdcNPEntryUtil_def, mdcPNEntryUtil_def, purchaseUtil2_one_sub]
/-- Rational-expectations equilibrium predicate for `(xBar, p₁)` in the `NP` subgame under MDC. -/
def IsMDCNPRationalExpectationsEq (v c xBar p₁ : ℝ) : Prop :=
  xBar = 1 - xHatPNM v c p₁ ∧ 0 ≤ p₁ ∧
    ∀ p : ℝ, 0 ≤ p → pnmRev2 v (1 - xBar) p ≤ pnmRev2 v (1 - xBar) p₁
theorem isMDCNPRationalExpectationsEq_def (v c xBar p₁ : ℝ) :
    IsMDCNPRationalExpectationsEq v c xBar p₁ = (xBar = 1 - xHatPNM v c p₁ ∧ 0 ≤ p₁ ∧
      ∀ p : ℝ, 0 ≤ p → pnmRev2 v (1 - xBar) p ≤ pnmRev2 v (1 - xBar) p₁) := by rfl
theorem isMDCNPRationalExpectationsEq_iff_pn (v c xBar p₁ : ℝ) :
    IsMDCNPRationalExpectationsEq v c xBar p₁ ↔
      IsMDCPNRationalExpectationsEq v c (1 - xBar) p₁ := by
  rw [isMDCNPRationalExpectationsEq_def, isMDCPNRationalExpectationsEq_def]
  exact ⟨fun ⟨hx, hp, ho⟩ ↦ ⟨by linarith, hp, ho⟩, fun ⟨hx, hp, ho⟩ ↦ ⟨by linarith, hp, ho⟩⟩

/-- Selected equilibrium entry set `Ω^{NPM}` in the `NP` subgame under MDC. -/
noncomputable def omegaNPM (v c : ℝ) : Set ℝ :=
  if v - c < 3 / 4 then ∅ else Set.Icc 0 (min (v - c - 1 / 2) 1)
theorem omegaNPM_def (v c : ℝ) :
    omegaNPM v c = if v - c < 3 / 4 then ∅ else Set.Icc 0 (min (v - c - 1 / 2) 1) := by rfl
@[simp] theorem omegaNPM_lt {v c : ℝ} (h : v - c < 3 / 4) : omegaNPM v c = ∅ := by
  rw [omegaNPM_def]; split_ifs; rfl
@[simp] theorem omegaNPM_ge {v c : ℝ} (h : 3 / 4 ≤ v - c) :
    omegaNPM v c = Set.Icc 0 (min (v - c - 1 / 2) 1) := by
  rw [omegaNPM_def]; split_ifs <;> first | rfl | linarith
@[simp] theorem mem_omegaNPM_iff_one_sub_mem_omegaPNM (v c x : ℝ) :
    x ∈ omegaNPM v c ↔ 1 - x ∈ omegaPNM v c := by
  rcases lt_or_ge (v - c) (3 / 4) with hlt | hge
  · rw [omegaNPM_lt hlt, omegaPNM_lt hlt]; simp
  · rw [omegaNPM_ge hge, omegaPNM_ge hge, Set.mem_Icc, Set.mem_Icc]
    simp only [max_def, min_def]
    split_ifs <;> constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
/-- Selected equilibrium personalized price `p_2^{NPM}(x) = max(2x - 1/2, 0)` of seller 2. -/
noncomputable def pNPM2 (x : ℝ) : ℝ := max (2 * x - 1 / 2) 0
theorem pNPM2_def (x : ℝ) : pNPM2 x = max (2 * x - 1 / 2) 0 := by rfl
@[simp] theorem pNPM2_eq_pPNM1_one_sub (x : ℝ) : pNPM2 x = pPNM1 (1 - x) := by
  rw [pNPM2_def, pPNM1_def]; congr 1; ring
/-- Selected equilibrium uniform price `p_{1,∅}^{NPM} = 1/2` of seller 1 in `NP`. -/
noncomputable def pNPM1 : ℝ := 1 / 2
@[simp] theorem pNPM1_def : pNPM1 = 1 / 2 := by rfl
/-- Selected equilibrium gross revenue `r_2^{NPM} = r_1^{PNM}` of the informed seller 2. -/
noncomputable def rNPM2 (v c : ℝ) : ℝ := rPNM1 v c
theorem rNPM2_def (v c : ℝ) : rNPM2 v c = rPNM1 v c := by rfl
/-- Selected equilibrium gross revenue `r_1^{NPM} = r_2^{PNM}` of the uninformed seller 1. -/
noncomputable def rNPM1 (v c : ℝ) : ℝ := rPNM2 v c
theorem rNPM1_def (v c : ℝ) : rNPM1 v c = rPNM2 v c := by rfl
/-- Aggregate consumer surplus `CS^{NPM} = CS^{PNM}` under the selected `NP` equilibrium. -/
noncomputable def csNPM (v c : ℝ) : ℝ := csPNM v c
theorem csNPM_def (v c : ℝ) : csNPM v c = csPNM v c := by rfl

private lemma integral_omegaNPM_comp_one_sub (v c : ℝ) (f : ℝ → ℝ) :
    (∫ x in omegaNPM v c, f (1 - x)) = ∫ x in omegaPNM v c, f x := by
  rcases lt_or_ge (v - c) (3 / 4) with hlt | hge
  · rw [omegaNPM_lt hlt, omegaPNM_lt hlt]; simp
  · have hb : 0 ≤ min (v - c - 1 / 2) 1 := le_min (by linarith) (by norm_num)
    have ha : max 0 (3 / 2 - (v - c)) ≤ 1 := max_le (by norm_num) (by linarith)
    have h1 : 1 - min (v - c - 1 / 2) 1 = max 0 (3 / 2 - (v - c)) := by
      simp only [max_def, min_def]; split_ifs <;> linarith
    rw [omegaNPM_ge hge, omegaPNM_ge hge, setIntegral_Icc_eq_intervalIntegral hb,
      setIntegral_Icc_eq_intervalIntegral ha, intervalIntegral.integral_comp_sub_left f 1, h1,
      sub_zero]

/-- Unilateral `NP` pricing subgame characterization under MDC via reflection symmetry. -/
theorem lemma_mdc_np_subgame {v c : ℝ} (hc : 0 < c) :
    (3 / 4 ≤ v - c →
      IsMDCNPRationalExpectationsEq v c (min (v - c - 1 / 2) 1) pNPM1 ∧
      (∀ x ∈ omegaNPM v c, pNPMBestResp2 v pNPM1 x = pNPM2 x) ∧
      pnmRev2 v (1 - min (v - c - 1 / 2) 1) pNPM1 = rNPM1 v c ∧
      (∀ xBar p₁ : ℝ, IsMDCNPRationalExpectationsEq v c xBar p₁ →
        pnmRev2 v (1 - xBar) p₁ ≤ rNPM1 v c) ∧
      (∫ x in omegaNPM v c, mdcNPStage5Rev2 v x pNPM1 (pNPM2 x)) = rNPM2 v c ∧
      (∫ x in omegaNPM v c, mdcNPEntryUtil v c pNPM1 x) = csNPM v c) ∧
    (v - c < 3 / 4 → omegaNPM v c = ∅ ∧ rNPM2 v c = 0 ∧ rNPM1 v c = 0 ∧
      ∀ xBar p₁ : ℝ, IsMDCNPRationalExpectationsEq v c xBar p₁ → xBar = 0) := by
  have hpn := lemma_mdc_pn_subgame (v := v) hc
  have hp12 : pNPM1 = pPNM2 := by rw [pNPM1_def, pPNM2_def]
  refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
  · rcases hpn.1 hge with ⟨hree, hbr, hrev2, hmax2, hrev1, hcs⟩
    have h1sub : 1 - min (v - c - 1 / 2) 1 = max 0 (3 / 2 - (v - c)) := by
      simp only [max_def, min_def]; split_ifs <;> linarith
    refine ⟨by rw [isMDCNPRationalExpectationsEq_iff_pn, h1sub, hp12]; exact hree,
      fun x hx ↦ by
        rw [pNPMBestResp2_eq_pn, hp12, pNPM2_eq_pPNM1_one_sub]
        exact hbr (1 - x) ((mem_omegaNPM_iff_one_sub_mem_omegaPNM v c x).1 hx),
      by rw [h1sub, hp12, rNPM1_def]; exact hrev2,
      fun xBar p₁ hnp ↦ by
        rw [rNPM1_def]
        exact hmax2 (1 - xBar) p₁ ((isMDCNPRationalExpectationsEq_iff_pn v c xBar p₁).1 hnp),
      by
        simp_rw [mdcNPStage5Rev2_eq_pn, hp12, pNPM2_eq_pPNM1_one_sub]
        rw [integral_omegaNPM_comp_one_sub v c (fun y ↦ mdcPNStage5Rev1 v y pPNM2 (pPNM1 y)),
          rNPM2_def]; exact hrev1,
      by
        simp_rw [mdcNPEntryUtil_eq_pn, hp12]
        rw [integral_omegaNPM_comp_one_sub v c (mdcPNEntryUtil v c pPNM2), csNPM_def]; exact hcs⟩
  · rcases hpn.2 hlt with ⟨_, hr1, hr2, hzero⟩
    refine ⟨omegaNPM_lt hlt, by rw [rNPM2_def, hr1], by rw [rNPM1_def, hr2], fun xBar p₁ hnp ↦ ?_⟩
    linarith [hzero (1 - xBar) p₁ ((isMDCNPRationalExpectationsEq_iff_pn v c xBar p₁).1 hnp)]

end MDCNPSubgame

end Papers.arxiv_2610_22864

end
