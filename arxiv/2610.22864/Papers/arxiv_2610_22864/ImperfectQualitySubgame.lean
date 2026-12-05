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

public import Papers.arxiv_2610_22864.EquilibriumDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilateral `VDD-IQ` Pricing Subgame

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
bilateral symmetric pure-strategy rational-expectations equilibrium (REE) subgame under `VDD-IQ`
(reveal-or-no-signal imperfect identification), including the finite-breakpoint global optimality
criterion and interior uniqueness characterization (`Lemma EC.3.1`), from Hexiao Liu, Lijian Lu,
and Mingzheng Wang, *The Source of Data Value: Consumer Disclosure, Access Design, and Platform
Monetization* (`arXiv:2610.22864v1`).

## Main declarations

- `Papers.arxiv_2610_22864.vddIQOptInExpectedUtil`,
  `Papers.arxiv_2610_22864.vddIQAnonDemand`, `Papers.arxiv_2610_22864.vddIQAnonRev`,
  `Papers.arxiv_2610_22864.IsVDDIQPPSymmetricREE`, `Papers.arxiv_2610_22864.vddIQBreakpoints`,
  `Papers.arxiv_2610_22864.quadratic_le_endpoints_or_vertex`,
  `Papers.arxiv_2610_22864.vddIQ_anonRev_piecewise_quadratic`,
  `Papers.arxiv_2610_22864.vddIQSelectedD`, `Papers.arxiv_2610_22864.vddIQSelectedPrice`,
  `Papers.arxiv_2610_22864.vddIQ_selected_props`,
  `Papers.arxiv_2610_22864.lemma_vdd_iq_pp_equilibrium`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.22864v1`):
- Appendix EC.3 (`\label{app:lem_iq_pp_vdd}`, `main.tex:1866-1875`) and Appendix EC.4
  (`main.tex:2022-2034`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22864

section BilateralVDDIQ

/-- Expected continuation utility of consumer `x` from opting into bilateral `VDD-IQ` with
exact-identification probability `q` under anticipated symmetric uniform price `p`. -/
def vddIQOptInExpectedUtil (v c q p x : ℝ) : ℝ :=
  q * vddOptInUtil v c x + (1 - q) * vddOptOutUtil v p x

/-- Definitional equality for `vddIQOptInExpectedUtil`. -/
theorem vddIQOptInExpectedUtil_def (v c q p x : ℝ) :
    vddIQOptInExpectedUtil v c q p x =
      q * vddOptInUtil v c x + (1 - q) * vddOptOutUtil v p x := by rfl

/-- Seller 1's anonymous demand under bilateral `VDD-IQ` with disclosure boundary `d`,
identification probability `q`, own uniform price `z`, and rival uniform price `p`. -/
noncomputable def vddIQAnonDemand (v d q z p : ℝ) : ℝ :=
  (1 - q) * ndcDemand1 v z p + q * vddAnonDemand v d z p

/-- Definitional equality for `vddIQAnonDemand`. -/
theorem vddIQAnonDemand_def (v d q z p : ℝ) :
    vddIQAnonDemand v d q z p = (1 - q) * ndcDemand1 v z p + q * vddAnonDemand v d z p := by rfl

/-- Seller 1's anonymous sales revenue `z * vddIQAnonDemand v d q z p` under `VDD-IQ`. -/
noncomputable def vddIQAnonRev (v d q z p : ℝ) : ℝ :=
  z * vddIQAnonDemand v d q z p

/-- Definitional equality for `vddIQAnonRev`. -/
theorem vddIQAnonRev_def (v d q z p : ℝ) :
    vddIQAnonRev v d q z p = z * vddIQAnonDemand v d q z p := by rfl

/-- Symmetric pure-strategy rational-expectations equilibrium predicate in the bilateral `VDD-IQ`
pricing subgame. -/
def IsVDDIQPPSymmetricREE (v c q : ℝ) (Ω : Set ℝ) (p : ℝ) : Prop :=
  Ω = vddAnticipatedOptInSet v c p ∧
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
      (fun i P ↦
        if i = 0 then vddIQAnonRev v (min (vddXHat v c p) (1 / 2)) q (P 0) (P 1)
        else vddIQAnonRev v (min (vddXHat v c p) (1 / 2)) q (P 1) (P 0)) ![p, p]

/-- Definitional equality for `IsVDDIQPPSymmetricREE`. -/
theorem isVDDIQPPSymmetricREE_def (v c q : ℝ) (Ω : Set ℝ) (p : ℝ) :
    IsVDDIQPPSymmetricREE v c q Ω p = (Ω = vddAnticipatedOptInSet v c p ∧
      GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
        (fun i P ↦
          if i = 0 then vddIQAnonRev v (min (vddXHat v c p) (1 / 2)) q (P 0) (P 1)
          else vddIQAnonRev v (min (vddXHat v c p) (1 / 2)) q (P 1) (P 0)) ![p, p]) := by rfl

/-- Best-response characterization of `IsVDDIQPPSymmetricREE`. -/
theorem isVDDIQPPSymmetricREE_iff (v c q : ℝ) (Ω : Set ℝ) (p : ℝ) :
    IsVDDIQPPSymmetricREE v c q Ω p ↔ Ω = vddAnticipatedOptInSet v c p ∧ 0 ≤ p ∧
      ∀ z : ℝ, 0 ≤ z → vddIQAnonRev v (min (vddXHat v c p) (1 / 2)) q z p ≤
        vddIQAnonRev v (min (vddXHat v c p) (1 / 2)) q p p := by
  rw [isVDDIQPPSymmetricREE_def, GameTheory.isNashEquilibriumOn_iff, Fin.forall_fin_two,
    Fin.forall_fin_two]
  simp only [Set.mem_Ici, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ↓reduceIte, Fin.one_eq_zero_iff, Function.update_self]
  constructor
  · rintro ⟨hΩ, ⟨hp0, _⟩, h1, _⟩
    exact ⟨hΩ, hp0, fun z hz ↦ by simpa using h1 z hz⟩
  · rintro ⟨hΩ, hp0, hbr⟩
    refine ⟨hΩ, ⟨hp0, hp0⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩ <;> simpa using hbr z hz

/-- Finite breakpoint set `Z₀ = ({0, v, 2v - 1 - p} ∪ {v - t, 1 + p - 2t : t ∈ {0, d, 1 - d, 1}})
∩ [0, v]` governing the piecewise-affine branches of `vddIQAnonDemand v d q · p`. -/
noncomputable def vddIQBreakpoints (v d p : ℝ) : Finset ℝ := by
  classical
  exact ({0, v, 2 * v - 1 - p, v - d, v - (1 - d), v - 1,
      1 + p, 1 + p - 2 * d, 1 + p - 2 * (1 - d), p - 1} : Finset ℝ).filter
    (fun z ↦ 0 ≤ z ∧ z ≤ v)

/-- Concave quadratic bound on any closed interval `[zL, zR]`: for `β ≥ 0`, `z * (α - β * z)` is
bounded by its values at `zL`, `zR`, and (when `β > 0` and `α / (2 * β) ∈ [zL, zR]`) at the
interior stationary point `α / (2 * β)`. -/
theorem quadratic_le_endpoints_or_vertex {α β zL zR z : ℝ} (hβ : 0 ≤ β)
    (hzL : zL ≤ z) (hzR : z ≤ zR) :
    z * (α - β * z) ≤ max (zL * (α - β * zL))
      (max (zR * (α - β * zR))
        (if 0 < β ∧ zL ≤ α / (2 * β) ∧ α / (2 * β) ≤ zR then
          (α / (2 * β)) * (α - β * (α / (2 * β)))
        else zL * (α - β * zL))) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp only [zero_mul, sub_zero, lt_irrefl, false_and, ↓reduceIte]
    rcases le_or_gt 0 α with hα | hα
    · exact le_max_of_le_right (le_max_of_le_left (mul_le_mul_of_nonneg_right hzR hα))
    · exact le_max_of_le_left (by nlinarith)
  · set z0 := α / (2 * β)
    have h2β : 2 * β ≠ 0 := mul_ne_zero (by norm_num) hβ_pos.ne'
    have hα_eq : α = 2 * β * z0 := by dsimp [z0]; field_simp [hβ_pos.ne']
    split_ifs with hcond
    · have hid : z0 * (α - β * z0) - z * (α - β * z) = β * (z - z0) ^ 2 := by
        rw [hα_eq]; ring
      have hge : z * (α - β * z) ≤ z0 * (α - β * z0) := by
        nlinarith [mul_nonneg hβ_pos.le (sq_nonneg (z - z0))]
      exact le_max_of_le_right (le_max_of_le_right hge)
    · rcases lt_or_ge z0 zL with hltL | hgeL
      · have hid : zL * (α - β * zL) - z * (α - β * z) = β * (z - zL) * (z + zL - 2 * z0) := by
          rw [hα_eq]; ring
        have hge : z * (α - β * z) ≤ zL * (α - β * zL) := by
          nlinarith [mul_nonneg (mul_nonneg hβ_pos.le (sub_nonneg.mpr hzL))
            (by linarith : 0 ≤ z + zL - 2 * z0)]
        exact le_max_of_le_left hge
      · have hgtR : zR < z0 := lt_of_not_ge fun hleR ↦ hcond ⟨hβ_pos, hgeL, hleR⟩
        have hid : zR * (α - β * zR) - z * (α - β * z) = β * (zR - z) * (2 * z0 - z - zR) := by
          rw [hα_eq]; ring
        have hge : z * (α - β * z) ≤ zR * (α - β * zR) := by
          nlinarith [mul_nonneg (mul_nonneg hβ_pos.le (sub_nonneg.mpr hzR))
            (by linarith : 0 ≤ 2 * z0 - z - zR)]
        exact le_max_of_le_right (le_max_of_le_left hge)

/-- On any interval `[zL, zR]` where `vddIQAnonDemand v d q · p` is affine `α - β * z` (`β ≥ 0`),
global maximization of `vddIQAnonRev v d q · p` over `[zL, zR]` reduces to evaluating at `zL`,
`zR`, and the interior stationary point `α / (2 * β)` when it lies in `[zL, zR]`. -/
theorem vddIQ_anonRev_piecewise_quadratic {v d q p α β zL zR z : ℝ}
    (hβ : 0 ≤ β) (haff : ∀ w, zL ≤ w → w ≤ zR → vddIQAnonDemand v d q w p = α - β * w)
    (hzL : zL ≤ z) (hzR : z ≤ zR) :
    vddIQAnonRev v d q z p ≤ max (zL * (α - β * zL))
      (max (zR * (α - β * zR))
        (if 0 < β ∧ zL ≤ α / (2 * β) ∧ α / (2 * β) ≤ zR then
          (α / (2 * β)) * (α - β * (α / (2 * β)))
        else zL * (α - β * zL))) := by
  rw [vddIQAnonRev_def, haff z hzL hzR]
  exact quadratic_le_endpoints_or_vertex hβ hzL hzR

/-- For `z ≥ v` and `0 ≤ d ≤ 1`, `vddIQAnonRev v d q z p = 0`. -/
theorem vddIQAnonRev_eq_zero_of_ge {v d q z p : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hvz : v ≤ z) :
    vddIQAnonRev v d q z p = 0 := by
  have hy : ndcDemand1 v z p = 0 := by
    rw [ndcDemand1_def]
    exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  have h0d : (0 : ℝ) - (1 - d) ≤ 0 := by linarith
  have hA : vddAnonDemand v d z p = 0 := by
    rw [vddAnonDemand_def, hy, min_eq_left hd0, max_eq_left h0d, add_zero]
  rw [vddIQAnonRev_def, vddIQAnonDemand_def, hy, hA]; ring

/-- Selected equilibrium disclosure lower boundary `d` in the interior regime `1/2 < v < 1`
and `0 < c < v - 1/2` of bilateral `VDD-IQ`. -/
noncomputable def vddIQSelectedD (v c q : ℝ) : ℝ :=
  if 1 - v + c < v * (1 - q) / (2 - q) then (1 - q) * (2 + 2 * c - v) / (4 - 3 * q)
  else 1 - v + c

/-- Definitional equality for `vddIQSelectedD`. -/
theorem vddIQSelectedD_def (v c q : ℝ) :
    vddIQSelectedD v c q =
      if 1 - v + c < v * (1 - q) / (2 - q) then (1 - q) * (2 + 2 * c - v) / (4 - 3 * q)
      else 1 - v + c := by rfl

theorem vddIQSelectedD_of_lt {v c q : ℝ} (h : 1 - v + c < v * (1 - q) / (2 - q)) :
    vddIQSelectedD v c q = (1 - q) * (2 + 2 * c - v) / (4 - 3 * q) := by
  rw [vddIQSelectedD_def]; split_ifs; rfl

theorem vddIQSelectedD_of_ge {v c q : ℝ} (h : v * (1 - q) / (2 - q) ≤ 1 - v + c) :
    vddIQSelectedD v c q = 1 - v + c := by
  rw [vddIQSelectedD_def]; split_ifs <;> first | rfl | linarith

/-- Selected equilibrium common uniform price `p` in the interior regime `1/2 < v < 1` and
`0 < c < v - 1/2` of bilateral `VDD-IQ`. -/
noncomputable def vddIQSelectedPrice (v c q : ℝ) : ℝ :=
  if 1 - v + c < v * (1 - q) / (2 - q) then v / 2 + q * (2 + 2 * c - v) / (2 * (4 - 3 * q))
  else if 1 - v + c < v / 2 then 2 * v - c - 1 else v / 2

/-- Definitional equality for `vddIQSelectedPrice`. -/
theorem vddIQSelectedPrice_def (v c q : ℝ) :
    vddIQSelectedPrice v c q =
      if 1 - v + c < v * (1 - q) / (2 - q) then v / 2 + q * (2 + 2 * c - v) / (2 * (4 - 3 * q))
      else if 1 - v + c < v / 2 then 2 * v - c - 1 else v / 2 := by rfl

theorem vddIQSelectedPrice_of_lt {v c q : ℝ} (h : 1 - v + c < v * (1 - q) / (2 - q)) :
    vddIQSelectedPrice v c q = v / 2 + q * (2 + 2 * c - v) / (2 * (4 - 3 * q)) := by
  rw [vddIQSelectedPrice_def]; split_ifs; rfl

theorem vddIQSelectedPrice_of_Ico {v c q : ℝ} (h1 : v * (1 - q) / (2 - q) ≤ 1 - v + c)
    (h2 : 1 - v + c < v / 2) :
    vddIQSelectedPrice v c q = 2 * v - c - 1 := by
  rw [vddIQSelectedPrice_def]; split_ifs <;> first | rfl | linarith

theorem vddIQSelectedPrice_of_ge {v c q : ℝ} (h1 : v * (1 - q) / (2 - q) ≤ 1 - v + c)
    (h2 : v / 2 ≤ 1 - v + c) :
    vddIQSelectedPrice v c q = v / 2 := by
  rw [vddIQSelectedPrice_def]; split_ifs <;> first | rfl | linarith

private lemma ndcDemand1_eq_sub {v z p : ℝ} (h0 : 0 ≤ v - z) (hm : v - z ≤ (1 + p - z) / 2)
    (h1 : v - z ≤ 1) : ndcDemand1 v z p = v - z := by
  rw [ndcDemand1_def, min_eq_left hm, min_eq_right h1, max_eq_right h0]

private lemma ndcDemand1_eq_mid {v z p : ℝ} (h0 : 0 ≤ (1 + p - z) / 2)
    (hv : (1 + p - z) / 2 ≤ v - z) (h1 : (1 + p - z) / 2 ≤ 1) :
    ndcDemand1 v z p = (1 + p - z) / 2 := by
  rw [ndcDemand1_def, min_eq_right hv, min_eq_right h1, max_eq_right h0]

private lemma vddIQAnonDemand_of_le {v d q z p : ℝ} (hd : ndcDemand1 v z p ≤ d)
    (hd1 : d ≤ 1 / 2) : vddIQAnonDemand v d q z p = ndcDemand1 v z p := by
  rw [vddIQAnonDemand_def, vddAnonDemand_def, min_eq_left hd,
    max_eq_left (by linarith : ndcDemand1 v z p - (1 - d) ≤ 0), add_zero]
  ring

private lemma vddIQAnonDemand_of_ge_le {v d q z p : ℝ} (hd : d ≤ ndcDemand1 v z p)
    (h1 : ndcDemand1 v z p ≤ 1 - d) :
    vddIQAnonDemand v d q z p = (1 - q) * ndcDemand1 v z p + q * d := by
  rw [vddIQAnonDemand_def, vddAnonDemand_def, min_eq_right hd,
    max_eq_left (by linarith : ndcDemand1 v z p - (1 - d) ≤ 0), add_zero]

private lemma vddIQ_bq_lt_half_v {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    v * (1 - q) / (2 - q) < v / 2 := by
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

/-- Structural bounds and branch properties for the selected interior `VDD-IQ` equilibrium. -/
theorem vddIQ_selected_props {v c q : ℝ} (hv1 : v < 1) (hc0 : 0 < c)
    (hc1 : c < v - 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 < vddIQSelectedD v c q ∧ vddIQSelectedD v c q < 1 / 2 ∧
      v / 2 ≤ vddIQSelectedPrice v c q ∧ vddIQSelectedPrice v c q < v ∧
      vddXHat v c (vddIQSelectedPrice v c q) = vddIQSelectedD v c q ∧
      ((1 - v + c < v * (1 - q) / (2 - q) →
        vddIQSelectedD v c q < v * (1 - q) / (2 - q) ∧
        vddIQSelectedPrice v c q < v - vddIQSelectedD v c q ∧ q < 1 ∧
        (1 - q) * (v - 2 * vddIQSelectedPrice v c q) + q * vddIQSelectedD v c q = 0) ∧
       (v * (1 - q) / (2 - q) ≤ 1 - v + c → 1 - v + c < v / 2 →
        vddIQSelectedPrice v c q = v - vddIQSelectedD v c q ∧
        (1 - q) * v ≤ (2 - q) * vddIQSelectedD v c q ∧ vddIQSelectedD v c q < v / 2) ∧
       (v / 2 ≤ 1 - v + c →
        vddIQSelectedPrice v c q = v / 2 ∧ v / 2 ≤ vddIQSelectedD v c q)) := by
  set a := 1 - v + c
  set b := v * (1 - q) / (2 - q)
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 / 2 := by dsimp [a]; linarith
  have hb_lt : b < v / 2 := vddIQ_bq_lt_half_v (by linarith) hq0 hq1
  have h2q : 0 < 2 - q := by linarith
  have h4q : 0 < 4 - 3 * q := by linarith
  rcases lt_or_ge a b with hab | hab
  · have hq_lt1 : q < 1 := by
      by_contra hqge
      have hqeq : q = 1 := le_antisymm hq1 (not_lt.mp hqge)
      have hb0 : b = 0 := by dsimp [b]; rw [hqeq]; ring
      linarith
    rw [vddIQSelectedD_of_lt hab, vddIQSelectedPrice_of_lt hab]
    set d := (1 - q) * (2 + 2 * c - v) / (4 - 3 * q)
    set p := v / 2 + q * (2 + 2 * c - v) / (2 * (4 - 3 * q))
    have hnum_pos : 0 < v * (1 - q) - (2 - q) * a := by
      have : a * (2 - q) < v * (1 - q) := (lt_div_iff₀ h2q).1 hab
      linarith
    have hd_sub : d - a = (v * (1 - q) - (2 - q) * a) / (4 - 3 * q) := by
      have hid : (4 - 3 * q) * (d - a) = v * (1 - q) - (2 - q) * a := by
        dsimp [d, a]; field_simp [h4q.ne']; ring
      exact eq_div_of_mul_eq h4q.ne' (by linarith)
    have hd_gt_a : a < d := by linarith [div_pos hnum_pos h4q]
    have hd_lt_b : d < b := by
      dsimp [d, b]; rw [div_lt_div_iff₀ h4q h2q]
      have hsub : v * (1 - q) * (4 - 3 * q) - (1 - q) * (2 + 2 * c - v) * (2 - q) =
          2 * (1 - q) * (v * (1 - q) - (2 - q) * a) := by dsimp [a]; ring
      nlinarith [sub_pos.mpr hq_lt1]
    have hd_lt_half : d < 1 / 2 := lt_trans hd_lt_b (lt_trans hb_lt (by linarith))
    have hp_ge : v / 2 ≤ p := by
      have hnum : 0 < 2 + 2 * c - v := by linarith
      dsimp [p]
      have hden : 0 < 2 * (4 - 3 * q) := mul_pos (by norm_num) h4q
      linarith [div_pos (mul_pos hq0 hnum) hden]
    have hbal : (1 - q) * (v - 2 * p) + q * d = 0 := by
      dsimp [p, d]; field_simp [h4q.ne']; ring
    have hvp_sub : v - p - d = (v * (1 - q) - (2 - q) * a) / (4 - 3 * q) := by
      have hid : (4 - 3 * q) * (v - p - d) = v * (1 - q) - (2 - q) * a := by
        dsimp [p, d, a]; field_simp [h4q.ne']; ring
      exact eq_div_of_mul_eq h4q.ne' (by linarith)
    have hp_lt_vd : p < v - d := by linarith [div_pos hnum_pos h4q]
    have hxhat_eq : (1 + c - p) / 2 = d := by
      have h1 : (4 - 3 * q) * ((1 + c - p) / 2) = (1 - q) * (2 + 2 * c - v) := by
        dsimp [p]; field_simp [h4q.ne']; ring
      have h2 : (4 - 3 * q) * d = (1 - q) * (2 + 2 * c - v) := by
        dsimp [d]; field_simp [h4q.ne']
      exact mul_left_cancel₀ h4q.ne' (h1.trans h2.symm)
    have hxhat : vddXHat v c p = d := by
      rw [vddXHat_def, hxhat_eq, max_eq_right hd_gt_a.le, max_eq_right (by linarith)]
    refine ⟨by linarith, hd_lt_half, hp_ge, by linarith, hxhat,
      fun _ ↦ ⟨hd_lt_b, hp_lt_vd, hq_lt1, hbal⟩,
      fun hba _ ↦ absurd hab (not_lt.mpr hba),
      fun hva ↦ absurd (hab.trans hb_lt) (not_lt.mpr hva)⟩
  · rw [vddIQSelectedD_of_ge hab]
    have hle_b : (1 - q) * v ≤ (2 - q) * a := by
      have := (div_le_iff₀ h2q).1 hab; linarith
    rcases lt_or_ge a (v / 2) with hav | hav
    · rw [vddIQSelectedPrice_of_Ico hab hav]
      set p := 2 * v - c - 1
      have hp_eq : p = v - a := by dsimp [p, a]; ring
      have hxhat_eq : (1 + c - p) / 2 = a := by dsimp [p, a]; ring
      have hxhat : vddXHat v c p = a := by
        rw [vddXHat_def, hxhat_eq, max_self, max_eq_right ha0.le]
      refine ⟨ha0, ha1, by linarith, by linarith, hxhat,
        fun h ↦ absurd h (not_lt.mpr hab), fun _ _ ↦ ⟨hp_eq, hle_b, hav⟩,
        fun h ↦ absurd hav (not_lt.mpr h)⟩
    · rw [vddIQSelectedPrice_of_ge hab hav]
      have hxhat_le : (1 + c - v / 2) / 2 ≤ a := by dsimp [a]; linarith
      have hxhat : vddXHat v c (v / 2) = a := by
        rw [vddXHat_def, max_eq_left hxhat_le, max_eq_right ha0.le]
      refine ⟨ha0, ha1, le_rfl, by linarith, hxhat,
        fun h ↦ absurd h (not_lt.mpr hab), fun _ h ↦ absurd h (not_lt.mpr hav),
        fun _ ↦ ⟨rfl, hav⟩⟩

private lemma vddIQ_barH_le {v q d p z : ℝ} (hd0 : 0 ≤ d) (hq1 : q ≤ 1)
    (hdv : d < v / 2) (hp_pos : 0 ≤ p) (hp_lt : p < v) (hp_vd : p ≤ v - d)
    (hbal : (1 - q) * (v - 2 * p) + q * d ≥ 0)
    (hp_eq : p = v - d ∨ (1 - q) * (v - 2 * p) + q * d = 0) :
    z * (max 0 (v - z) - q * max 0 (max 0 (v - z) - d)) ≤
      p * ((v - p) - q * max 0 ((v - p) - d)) := by
  rcases le_or_gt v z with hvz | hvz
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), mul_zero, sub_zero, mul_zero]
    have h1 : 0 ≤ (v - p) - q * max 0 (v - p - d) := by
      rcases le_or_gt (v - p) d with hpd | hpd
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]
        nlinarith [mul_le_mul_of_nonneg_right hq1 (by linarith : 0 ≤ v - p - d)]
    exact mul_nonneg hp_pos h1
  · rw [max_eq_right (by linarith : 0 ≤ v - z)]
    have hbranch_vd : ∀ w : ℝ, v - d ≤ w → w ≤ v →
        w * ((v - w) - q * max 0 (v - w - d)) ≤ (v - d) * d := by
      intro w hw1 hw2
      rw [max_eq_left (by linarith)]
      have hfac : (v - d) * d - w * (v - w) = (v - 2 * d) * (w - (v - d)) + (w - (v - d)) ^ 2 :=
        by ring
      nlinarith [mul_nonneg (by linarith : 0 ≤ v - 2 * d) (by linarith : 0 ≤ w - (v - d)),
        sq_nonneg (w - (v - d))]
    have hbranch_le : ∀ w : ℝ, w ≤ v - d →
        w * ((v - w) - q * max 0 (v - w - d)) ≤ p * ((v - p) - q * max 0 (v - p - d)) := by
      intro w hw
      rw [max_eq_right (by linarith : 0 ≤ v - w - d),
        max_eq_right (by linarith : 0 ≤ v - p - d)]
      rcases hp_eq with rfl | h0
      · have hid : (v - d) * (v - (v - d) - q * (v - (v - d) - d)) -
            w * (v - w - q * (v - w - d)) =
            ((1 - q) * (2 * d - v) + q * d) * (v - d - w) + (1 - q) * (v - d - w) ^ 2 := by ring
        have hlin : 0 ≤ (1 - q) * (2 * d - v) + q * d := by linarith
        nlinarith [mul_nonneg hlin (by linarith : 0 ≤ v - d - w),
          mul_nonneg (by linarith : 0 ≤ 1 - q) (sq_nonneg (v - d - w))]
      · have hid : p * (v - p - q * (v - p - d)) - w * (v - w - q * (v - w - d)) =
            (1 - q) * (p - w) ^ 2 + ((1 - q) * (v - 2 * p) + q * d) * (p - w) := by ring
        rw [h0, zero_mul, add_zero] at hid
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - q) (sq_nonneg (p - w))]
    rcases le_or_gt z (v - d) with hz | hz
    · exact hbranch_le z hz
    · have htr1 := hbranch_vd z hz.le hvz.le
      have htr2 := hbranch_le (v - d) le_rfl
      have hvd0 : (v - d) * (v - (v - d) - q * max 0 (v - (v - d) - d)) = (v - d) * d := by
        rw [show v - (v - d) - d = 0 by ring, max_self, mul_zero, sub_zero]; ring
      linarith

private lemma vddIQ_global_opt {v c q : ℝ} (hv1 : v < 1) (hc0 : 0 < c)
    (hc1 : c < v - 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let d := vddIQSelectedD v c q
    let p := vddIQSelectedPrice v c q
    ∀ z : ℝ, 0 ≤ z → vddIQAnonRev v d q z p ≤ vddIQAnonRev v d q p p := by
  intro d p z hz
  rcases vddIQ_selected_props hv1 hc0 hc1 hq0 hq1 with
    ⟨hd0, hd_half, hp_ge, hp_lt, _, hbr1, hbr2, hbr3⟩
  have hy_p : ndcDemand1 v p p = v - p :=
    ndcDemand1_eq_sub (by linarith) (by linarith) (by linarith)
  rcases le_or_gt (v / 2) (1 - v + c) with h3 | h3
  · rcases hbr3 h3 with ⟨hpv, hvd⟩
    have hdemand_p : vddIQAnonDemand v d q p p = v / 2 := by
      have hle_pd : ndcDemand1 v p p ≤ d := by
        rw [hy_p]; change v - vddIQSelectedPrice v c q ≤ vddIQSelectedD v c q
        rw [hpv]; linarith
      rw [vddIQAnonDemand_of_le hle_pd hd_half.le, hy_p]
      change v - vddIQSelectedPrice v c q = v / 2
      rw [hpv]; ring
    rw [vddIQAnonRev_def, vddIQAnonRev_def, hdemand_p]
    change z * vddIQAnonDemand v d q z (vddIQSelectedPrice v c q) ≤
      vddIQSelectedPrice v c q * (v / 2)
    rw [hpv]
    have hdz : vddIQAnonDemand v d q z (v / 2) ≤ max 0 (v - z) := by
      rw [vddIQAnonDemand_def]
      have h1 : vddAnonDemand v d z (v / 2) ≤ ndcDemand1 v z (v / 2) :=
        vddAnonDemand_le_ndcDemand1 v z (v / 2) hd_half.le
      have h2 : ndcDemand1 v z (v / 2) ≤ max 0 (v - z) := by
        rw [ndcDemand1_def]
        exact max_le (le_max_left 0 _)
          ((min_le_right _ _).trans ((min_le_left _ _).trans (le_max_right 0 _)))
      nlinarith
    rcases le_or_gt (v - z) 0 with hvz | hvz
    · rw [max_eq_left hvz] at hdz
      have hn : 0 ≤ vddIQAnonDemand v d q z (v / 2) := by
        rw [vddIQAnonDemand_def]
        have hA0 : 0 ≤ vddAnonDemand v d z (v / 2) := by
          rw [vddAnonDemand_def]
          exact add_nonneg (le_min (ndcDemand1_nonneg _ _ _) hd0.le) (le_max_left 0 _)
        exact add_nonneg (mul_nonneg (by linarith) (ndcDemand1_nonneg _ _ _))
          (mul_nonneg hq0.le hA0)
      nlinarith [show vddIQAnonDemand v d q z (v / 2) = 0 from le_antisymm hdz hn]
    · rw [max_eq_right hvz.le] at hdz
      nlinarith [mul_le_mul_of_nonneg_left hdz hz, sq_nonneg (z - v / 2)]
  · have h_opt_branch : p * ((v - p) - q * max 0 ((v - p) - d)) = vddIQAnonRev v d q p p ∧
        (p + d < 1 ∧ d < v / 2 ∧ d ≤ v - p ∧
          ∀ w, w * (max 0 (v - w) - q * max 0 (max 0 (v - w) - d)) ≤
            p * ((v - p) - q * max 0 ((v - p) - d))) := by
      rcases lt_or_ge (1 - v + c) (v * (1 - q) / (2 - q)) with hab | hab
      · rcases hbr1 hab with ⟨hd_lt_b, hp_lt_vd, _, hbal⟩
        have hdv : d < v / 2 := lt_trans hd_lt_b (vddIQ_bq_lt_half_v (by linarith) hq0 hq1)
        have hd_le_vp : d ≤ v - p := by
          change vddIQSelectedD v c q ≤ v - vddIQSelectedPrice v c q; linarith
        have hdp_le : d ≤ ndcDemand1 v p p := by rw [hy_p]; exact hd_le_vp
        have hpd1_le : ndcDemand1 v p p ≤ 1 - d := by rw [hy_p]; linarith
        have hrev_p : vddIQAnonRev v d q p p = p * ((v - p) - q * max 0 (v - p - d)) := by
          rw [vddIQAnonRev_def, vddIQAnonDemand_of_ge_le hdp_le hpd1_le, hy_p,
            max_eq_right (by linarith : 0 ≤ v - p - d)]
          ring
        refine ⟨hrev_p.symm, by linarith, hdv, hd_le_vp, fun w ↦
          vddIQ_barH_le hd0.le hq1 hdv (by linarith) hp_lt hp_lt_vd.le (by linarith)
            (Or.inr hbal)⟩
      · rcases hbr2 hab h3 with ⟨hp_eq, hle_b, hdv⟩
        have hle_dp : d ≤ v - p := by
          change vddIQSelectedD v c q ≤ v - vddIQSelectedPrice v c q
          rw [hp_eq]; ring_nf; exact le_rfl
        have hvp_eq_d : v - p = d := by
          change v - vddIQSelectedPrice v c q = vddIQSelectedD v c q
          rw [hp_eq]; ring
        have hrev_p : vddIQAnonRev v d q p p = p * ((v - p) - q * max 0 (v - p - d)) := by
          rw [vddIQAnonRev_def,
            vddIQAnonDemand_of_le (by rw [hy_p, hvp_eq_d]) hd_half.le,
            hy_p, show v - p - d = 0 by linarith, max_self, mul_zero, sub_zero]
        have hbal_ge : (1 - q) * (v - 2 * p) + q * d ≥ 0 := by
          have h1 : 2 * d = v - p + d := by linarith
          change 0 ≤ (1 - q) * (v - 2 * vddIQSelectedPrice v c q) + q * vddIQSelectedD v c q
          rw [hp_eq]
          nlinarith [hle_b]
        refine ⟨hrev_p.symm, by linarith, hdv, hle_dp, fun w ↦
          vddIQ_barH_le hd0.le hq1 hdv (by linarith) hp_lt (by linarith) hbal_ge
            (Or.inl hp_eq)⟩
    rcases h_opt_branch with ⟨hp_rev, hpd1, hdv, hd_le_vp, hbar⟩
    set y := ndcDemand1 v z p
    rcases le_or_gt y (1 - d) with hy1d | hy1d
    · have hA_eq : vddAnonDemand v d z p = min y d := by
        rw [vddAnonDemand_def, max_eq_left (by linarith), add_zero]
      have hy_vz : y ≤ max 0 (v - z) := by
        dsimp [y]; rw [ndcDemand1_def]
        exact max_le (le_max_left 0 _)
          ((min_le_right _ _).trans ((min_le_left _ _).trans (le_max_right 0 _)))
      have hmon : (1 - q) * y + q * min y d ≤
          (1 - q) * max 0 (v - z) + q * min (max 0 (v - z)) d := by
        have hmin : min y d ≤ min (max 0 (v - z)) d := min_le_min_right d hy_vz
        nlinarith
      have hsub_id : (1 - q) * max 0 (v - z) + q * min (max 0 (v - z)) d =
          max 0 (v - z) - q * max 0 (max 0 (v - z) - d) := by
        rcases le_or_gt (max 0 (v - z)) d with hm | hm
        · rw [min_eq_left hm, max_eq_left (by linarith : max 0 (v - z) - d ≤ 0)]
          ring
        · have hvz_pos : 0 < v - z := by
            by_contra hvz_le
            have hle0 : v - z ≤ 0 := not_lt.mp hvz_le
            have hm0 : max 0 (v - z) = 0 := max_eq_left hle0
            linarith [hm, hm0, hd0]
          rw [min_eq_right hm.le, max_eq_right hvz_pos.le]
          rw [max_eq_right hvz_pos.le] at hm
          rw [max_eq_right (by linarith : 0 ≤ v - z - d)]; ring
      rw [vddIQAnonRev_def, vddIQAnonDemand_def, hA_eq, ← hp_rev]
      calc z * ((1 - q) * y + q * min y d)
          ≤ z * (max 0 (v - z) - q * max 0 (max 0 (v - z) - d)) :=
            mul_le_mul_of_nonneg_left (hsub_id ▸ hmon) hz
        _ ≤ p * ((v - p) - q * max 0 (v - p - d)) := hbar z
    · have hy_pos : 0 < y := by linarith
      have hy_mid : y ≤ (1 + p - z) / 2 := by
        dsimp [y] at hy_pos ⊢; rw [ndcDemand1_def] at hy_pos ⊢
        have hm : 0 < min 1 (min (v - z) ((1 + p - z) / 2)) := by
          by_contra hle; rw [max_eq_left (not_lt.mp hle)] at hy_pos; linarith
        rw [max_eq_right hm.le]
        exact (min_le_right _ _).trans (min_le_right _ _)
      set t := p + 2 * d - 1
      have hzt : z < t := by dsimp [t]; linarith
      have hdem_le : vddIQAnonDemand v d q z p ≤ (1 + p - z) / 2 := by
        rw [vddIQAnonDemand_def]
        have h1 : vddAnonDemand v d z p ≤ y := vddAnonDemand_le_ndcDemand1 v z p hd_half.le
        nlinarith
      have h1 : z * vddIQAnonDemand v d q z p ≤ z * ((1 + p - z) / 2) :=
        mul_le_mul_of_nonneg_left hdem_le hz
      have h2 : z * ((1 + p - z) / 2) ≤ t * (1 - d) := by
        have h3d : 0 ≤ 2 - 2 * d - z := by dsimp [t] at hzt; linarith [hpd1, hd_half]
        have hpos : 0 ≤ (t - z) * (2 - 2 * d - z) / 2 :=
          div_nonneg (mul_nonneg (by linarith) h3d) (by norm_num)
        have hsub : t * (1 - d) - z * ((1 + p - z) / 2) =
            (t - z) * (2 - 2 * d - z) / 2 := by
          change (vddIQSelectedPrice v c q + 2 * vddIQSelectedD v c q - 1) *
              (1 - vddIQSelectedD v c q) -
              z * ((1 + vddIQSelectedPrice v c q - z) / 2) =
            (vddIQSelectedPrice v c q + 2 * vddIQSelectedD v c q - 1 - z) *
              (2 - 2 * vddIQSelectedD v c q - z) / 2
          ring
        linarith
      have h3_lt : t * (1 - d) < p * d := by
        have hid : p * d - t * (1 - d) = (1 - 2 * d) * (1 - p - d) := by dsimp [t]; ring
        linarith [mul_pos (by linarith : 0 < 1 - 2 * d) (by linarith : 0 < 1 - p - d)]
      have hpd_le : p * d ≤ vddIQAnonRev v d q p p := by
        rw [← hp_rev, max_eq_right (by linarith : 0 ≤ v - p - d)]
        have : p * (v - p - q * (v - p - d)) = p * d + (1 - q) * p * (v - p - d) := by ring
        nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - q) (by linarith : 0 ≤ p))
          (by linarith : 0 ≤ v - p - d)]
      rw [vddIQAnonRev_def]
      linarith

private lemma vddIQ_ree_bounds {v c q : ℝ} (hv1 : v < 1) (hc0 : 0 < c)
    (hc1 : c < v - 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1) {Ω : Set ℝ} {p : ℝ}
    (h : IsVDDIQPPSymmetricREE v c q Ω p) :
    v / 2 ≤ p ∧ p < v ∧ vddXHat v c p = max (1 - v + c) ((1 + c - p) / 2) ∧
      0 < vddXHat v c p ∧ vddXHat v c p < 1 / 2 := by
  rcases (isVDDIQPPSymmetricREE_iff v c q Ω p).1 h with ⟨_, hp0, hbr⟩
  set d := min (vddXHat v c p) (1 / 2)
  have ha0 : 0 < 1 - v + c := by linarith
  have ha1 : 1 - v + c < 1 / 2 := by linarith
  have hxhat_pos : 0 < vddXHat v c p := by
    rw [vddXHat_def]; exact lt_of_lt_of_le ha0 ((le_max_left _ _).trans (le_max_right _ _))
  have hd_pos : 0 < d := lt_min hxhat_pos (by norm_num)
  have hd_le_half : d ≤ 1 / 2 := min_le_right _ _
  have hp_lt : p < v := by
    by_contra hge
    have hvp : v ≤ p := not_lt.mp hge
    have hy_p : ndcDemand1 v p p = 0 := by
      rw [ndcDemand1_def]
      exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
    have hrev_p : vddIQAnonRev v d q p p = 0 := by
      rw [vddIQAnonRev_def, vddIQAnonDemand_of_le (hy_p ▸ hd_pos.le) hd_le_half, hy_p, mul_zero]
    have hy_half : ndcDemand1 v (v / 2) p = v / 2 := by
      rw [ndcDemand1_eq_sub (by linarith) (by linarith : v - v / 2 ≤ (1 + p - v / 2) / 2)
        (by linarith)]
      ring
    have hA_pos : 0 < vddAnonDemand v d (v / 2) p := by
      rw [vddAnonDemand_def, hy_half]
      exact lt_of_lt_of_le (lt_min (by linarith) hd_pos) (le_add_of_nonneg_right (le_max_left 0 _))
    have hdem_pos : 0 < vddIQAnonDemand v d q (v / 2) p := by
      rw [vddIQAnonDemand_def, hy_half]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (mul_pos hq0 hA_pos)
    have hdev := hbr (v / 2) (by linarith)
    rw [vddIQAnonRev_def] at hdev
    change v / 2 * vddIQAnonDemand v d q (v / 2) p ≤ vddIQAnonRev v d q p p at hdev
    rw [hrev_p] at hdev
    linarith [mul_pos (by linarith : 0 < v / 2) hdem_pos]
  have hp_ge : v / 2 ≤ p := by
    by_contra hlt
    have hplt : p < v / 2 := lt_of_not_ge hlt
    rcases le_or_gt (v - p) (1 / 2) with hvp_half | hvp_half
    · have hy_p : ndcDemand1 v p p = v - p :=
        ndcDemand1_eq_sub (by linarith) (by linarith) (by linarith)
      rcases le_or_gt (v - p) d with hvpd | hvpd
      · let eps := min ((v - 2 * p) / 2) (v - p)
        have heps : 0 < eps := lt_min (by linarith) (by linarith)
        have heps1 : eps ≤ (v - 2 * p) / 2 := min_le_left _ _
        have heps2 : eps ≤ v - p := min_le_right _ _
        have hy_e : ndcDemand1 v (p + eps) p = v - (p + eps) :=
          ndcDemand1_eq_sub (by linarith) (by linarith) (by linarith)
        have hdev := hbr (p + eps) (by linarith)
        rw [vddIQAnonRev_def, vddIQAnonRev_def,
          vddIQAnonDemand_of_le (by rw [hy_e]; linarith) hd_le_half,
          vddIQAnonDemand_of_le (hy_p ▸ hvpd) hd_le_half, hy_e, hy_p] at hdev
        nlinarith
      · let eps := min ((v - p - d) / 2) ((v - 2 * p) / 2)
        have heps : 0 < eps := lt_min (by linarith) (by linarith)
        have heps1 : eps ≤ (v - p - d) / 2 := min_le_left _ _
        have heps2 : eps ≤ (v - 2 * p) / 2 := min_le_right _ _
        have hy_e : ndcDemand1 v (p + eps) p = v - (p + eps) :=
          ndcDemand1_eq_sub (by linarith) (by linarith) (by linarith)
        have hdev := hbr (p + eps) (by linarith)
        rw [vddIQAnonRev_def, vddIQAnonRev_def,
          vddIQAnonDemand_of_ge_le (by rw [hy_e]; linarith) (by rw [hy_e]; linarith),
          vddIQAnonDemand_of_ge_le (hy_p ▸ hvpd.le) (by rw [hy_p]; linarith), hy_e, hy_p] at hdev
        have hdiff : (p + eps) * ((1 - q) * (v - (p + eps)) + q * d) -
            p * ((1 - q) * (v - p) + q * d) =
            eps * ((1 - q) * (v - 2 * p - eps) + q * d) := by ring
        have hpos_d : 0 < eps * ((1 - q) * (v - 2 * p - eps) + q * d) :=
          mul_pos heps (add_pos_of_nonneg_of_pos
            (mul_nonneg (by linarith) (by linarith)) (mul_pos hq0 hd_pos))
        linarith
    · have hp_lt1 : p < 1 / 2 := by linarith
      have hy_p : ndcDemand1 v p p = 1 / 2 :=
        (ndcDemand1_eq_mid (v := v) (z := p) (p := p) (by linarith) (by linarith)
          (by linarith)).trans (by ring)
      rcases lt_or_eq_of_le hd_le_half with hd_lt | hd_eq
      · let eps := min (2 * (v - p - 1 / 2)) (min (1 - 2 * d) ((1 - p) / 2))
        have heps : 0 < eps := lt_min (by linarith) (lt_min (by linarith) (by linarith))
        have heps1 : eps ≤ 2 * (v - p - 1 / 2) := min_le_left _ _
        have heps2 : eps ≤ 1 - 2 * d := (min_le_right _ _).trans (min_le_left _ _)
        have heps3 : eps ≤ (1 - p) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hy_e : ndcDemand1 v (p + eps) p = (1 - eps) / 2 :=
          (ndcDemand1_eq_mid (v := v) (z := p + eps) (p := p)
            (by linarith) (by linarith) (by linarith)).trans (by ring)
        have hdev := hbr (p + eps) (by linarith)
        rw [vddIQAnonRev_def, vddIQAnonRev_def,
          vddIQAnonDemand_of_ge_le (by rw [hy_e]; linarith) (by rw [hy_e]; linarith),
          vddIQAnonDemand_of_ge_le (hy_p ▸ hd_lt.le) (by rw [hy_p]; linarith), hy_e, hy_p] at hdev
        have hdiff : (p + eps) * ((1 - q) * ((1 - eps) / 2) + q * d) -
            p * ((1 - q) * (1 / 2) + q * d) =
            eps * ((1 - q) * ((1 - p - eps) / 2) + q * d) := by ring
        have hpos_d : 0 < eps * ((1 - q) * ((1 - p - eps) / 2) + q * d) :=
          mul_pos heps (add_pos_of_nonneg_of_pos
            (mul_nonneg (by linarith) (by linarith)) (mul_pos hq0 hd_pos))
        linarith
      · let eps := min (2 * (v - p - 1 / 2)) ((1 - p) / 2)
        have heps : 0 < eps := lt_min (by linarith) (by linarith)
        have heps1 : eps ≤ 2 * (v - p - 1 / 2) := min_le_left _ _
        have heps2 : eps ≤ (1 - p) / 2 := min_le_right _ _
        have hy_e : ndcDemand1 v (p + eps) p = (1 - eps) / 2 :=
          (ndcDemand1_eq_mid (v := v) (z := p + eps) (p := p)
            (by linarith) (by linarith) (by linarith)).trans (by ring)
        have hdev := hbr (p + eps) (by linarith)
        rw [vddIQAnonRev_def, vddIQAnonRev_def,
          vddIQAnonDemand_of_le (by rw [hy_e, hd_eq]; linarith) hd_le_half,
          vddIQAnonDemand_of_le (by rw [hy_p, hd_eq]) hd_le_half, hy_e, hy_p] at hdev
        have hdiff : (p + eps) * ((1 - eps) / 2) - p * (1 / 2) = eps * ((1 - p - eps) / 2) := by
          ring
        have hpos_d : 0 < eps * ((1 - p - eps) / 2) := mul_pos heps (by linarith)
        linarith
  have hxhat_eq : vddXHat v c p = max (1 - v + c) ((1 + c - p) / 2) := by
    rw [vddXHat_def]; exact max_eq_right (le_trans ha0.le (le_max_left _ _))
  have hxhat_lt : vddXHat v c p < 1 / 2 := by
    rw [hxhat_eq]; exact max_lt ha1 (by linarith)
  exact ⟨hp_ge, hp_lt, hxhat_eq, hxhat_pos, hxhat_lt⟩

private lemma vddIQ_ree_unique_lt {v c q d p a b : ℝ} (hv1 : v < 1) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hd0 : 0 < d) (hp_ge : v / 2 ≤ p)
    (hbr : ∀ z : ℝ, 0 ≤ z → vddIQAnonRev v d q z p ≤ vddIQAnonRev v d q p p)
    (hy_p : ndcDemand1 v p p = v - p)
    (hy_near : ∀ z : ℝ, 0 ≤ z → z ≤ v → v - z ≤ 1 / 2 → ndcDemand1 v z p = v - z)
    (hd_eq : d = max a ((a + v - p) / 2)) (ha : a = 1 - v + c) (hb : b = v * (1 - q) / (2 - q))
    (hdvp : d < v - p) : d = vddIQSelectedD v c q ∧ p = vddIQSelectedPrice v c q := by
  have h2q : 0 < 2 - q := by linarith
  have h4q : 0 < 4 - 3 * q := by linarith
  have hvp_half : v - p ≤ 1 / 2 := by linarith
  have hq_lt1 : q < 1 := by
    by_contra hqge
    have hqeq : q = 1 := le_antisymm hq1 (not_lt.mp hqge)
    let eps := min (v - p - d) (v - p) / 2
    have heps : 0 < eps := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
    have heps1 : eps ≤ (v - p - d) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have heps2 : eps ≤ (v - p) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hy_e : ndcDemand1 v (p + eps) p = v - (p + eps) :=
      hy_near (p + eps) (by linarith) (by linarith) (by linarith)
    have hdev := hbr (p + eps) (by linarith)
    rw [vddIQAnonRev_def, vddIQAnonRev_def,
      vddIQAnonDemand_of_ge_le (by rw [hy_e]; linarith) (by rw [hy_e]; linarith),
      vddIQAnonDemand_of_ge_le (hy_p ▸ hdvp.le) (by rw [hy_p]; linarith), hqeq] at hdev
    nlinarith [mul_pos heps hd0]
  have hbal : (1 - q) * (v - 2 * p) + q * d = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · let delta := -((1 - q) * (v - 2 * p) + q * d) / (2 * (1 - q))
      let eps := min delta (min (p - v + 1 / 2) (min (v - p - d) (p / 2)))
      have heps : 0 < eps := lt_min (div_pos (by linarith) (by linarith))
        (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
      have heps_d : eps ≤ delta := min_le_left _ _
      have heps1 : eps ≤ p - v + 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have heps2 : eps ≤ v - p - d :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have heps3 : eps ≤ p / 2 :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      have hy_e : ndcDemand1 v (p - eps) p = v - (p - eps) :=
        hy_near (p - eps) (by linarith) (by linarith) (by linarith)
      have hdev := hbr (p - eps) (by linarith)
      rw [vddIQAnonRev_def, vddIQAnonRev_def,
        vddIQAnonDemand_of_ge_le (by rw [hy_e]; linarith) (by rw [hy_e]; linarith),
        vddIQAnonDemand_of_ge_le (hy_p ▸ hdvp.le) (by rw [hy_p]; linarith), hy_e, hy_p] at hdev
      have hdiff : (p - eps) * ((1 - q) * (v - (p - eps)) + q * d) -
          p * ((1 - q) * (v - p) + q * d) =
          eps * (-((1 - q) * (v - 2 * p) + q * d) - (1 - q) * eps) := by ring
      have hpos2 : 0 < -((1 - q) * (v - 2 * p) + q * d) - (1 - q) * eps := by
        dsimp [delta] at heps_d; rw [le_div_iff₀ (by linarith)] at heps_d; nlinarith
      have hpos_p : 0 < eps * (-((1 - q) * (v - 2 * p) + q * d) - (1 - q) * eps) :=
        mul_pos heps hpos2
      linarith
    · let delta := ((1 - q) * (v - 2 * p) + q * d) / (2 * (1 - q))
      let eps := min delta ((v - p - d) / 2)
      have heps : 0 < eps := lt_min (div_pos hpos (by linarith)) (by linarith)
      have heps1 : eps ≤ delta := min_le_left _ _
      have heps2 : eps ≤ (v - p - d) / 2 := min_le_right _ _
      have hy_e : ndcDemand1 v (p + eps) p = v - (p + eps) :=
        hy_near (p + eps) (by linarith) (by linarith) (by linarith)
      have hdev := hbr (p + eps) (by linarith)
      rw [vddIQAnonRev_def, vddIQAnonRev_def,
        vddIQAnonDemand_of_ge_le (by rw [hy_e]; linarith) (by rw [hy_e]; linarith),
        vddIQAnonDemand_of_ge_le (hy_p ▸ hdvp.le) (by rw [hy_p]; linarith), hy_e, hy_p] at hdev
      have hdiff : (p + eps) * ((1 - q) * (v - (p + eps)) + q * d) -
          p * ((1 - q) * (v - p) + q * d) =
          eps * (((1 - q) * (v - 2 * p) + q * d) - (1 - q) * eps) := by ring
      have hpos2 : 0 < ((1 - q) * (v - 2 * p) + q * d) - (1 - q) * eps := by
        dsimp [delta] at heps1; rw [le_div_iff₀ (by linarith)] at heps1; nlinarith
      have hpos_p : 0 < eps * (((1 - q) * (v - 2 * p) + q * d) - (1 - q) * eps) :=
        mul_pos heps hpos2
      linarith
  have ha_lt_d : a < d := by
    by_contra hle
    have hda : d ≤ a := not_lt.mp hle
    have hda_eq : d = a := le_antisymm hda (hd_eq ▸ le_max_left _ _)
    have hmid_le : (a + v - p) / 2 ≤ d := hd_eq ▸ le_max_right _ _
    linarith [show v ≤ 2 * p by linarith, mul_pos hq0 hd0]
  have hd_mid : d = (a + v - p) / 2 := by
    rcases le_or_gt a ((a + v - p) / 2) with hle | hlt
    · rw [hd_eq, max_eq_right hle]
    · have : d = a := by rw [hd_eq, max_eq_left hlt.le]
      linarith
  have hd_val : d = (1 - q) * (2 + 2 * c - v) / (4 - 3 * q) := by
    have hdp : 2 * d = a + v - p := by linarith
    have hp_elim : 2 * (1 - q) * p = (1 - q) * v + q * d := by linarith
    have hid : (4 - 3 * q) * d = (1 - q) * (2 + 2 * c - v) := by
      rw [ha] at hdp; nlinarith
    exact eq_div_of_mul_eq h4q.ne' (by linarith)
  have hp_val : p = v / 2 + q * (2 + 2 * c - v) / (2 * (4 - 3 * q)) := by
    have h24 : 2 * (4 - 3 * q) ≠ 0 := mul_ne_zero (by norm_num) h4q.ne'
    have h1 : (1 - q) * (2 * p - v) = q * d := by linarith
    have h3 : (4 - 3 * q) * d = (1 - q) * (2 + 2 * c - v) := by
      rw [hd_val]; field_simp [h4q.ne']
    have h2 : (1 - q) * ((p - v / 2) * (2 * (4 - 3 * q))) = (1 - q) * (q * (2 + 2 * c - v)) := by
      nlinarith
    have hne1 : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt1.ne'
    have hid : (p - v / 2) * (2 * (4 - 3 * q)) = q * (2 + 2 * c - v) := mul_left_cancel₀ hne1 h2
    linarith [eq_div_of_mul_eq h24 hid]
  have hab : a < b := by
    have hpos_sub : 0 < v - p - d := by linarith
    have hid : (4 - 3 * q) * (v - p - d) = v * (1 - q) - (2 - q) * a := by
      rw [hd_val, hp_val, ha]; field_simp [h4q.ne']; ring
    have hnum : 0 < v * (1 - q) - (2 - q) * a := by nlinarith
    rw [hb, lt_div_iff₀ h2q]; linarith
  rw [ha, hb] at hab
  rw [vddIQSelectedD_of_lt hab, vddIQSelectedPrice_of_lt hab]
  exact ⟨hd_val, hp_val⟩

private lemma vddIQ_ree_unique {v c q : ℝ} (hv1 : v < 1) (hc0 : 0 < c)
    (hc1 : c < v - 1 / 2) (hq0 : 0 < q) (hq1 : q ≤ 1) {Ω : Set ℝ} {p : ℝ}
    (h : IsVDDIQPPSymmetricREE v c q Ω p) :
    p = vddIQSelectedPrice v c q ∧
      Ω = Set.Icc (vddIQSelectedD v c q) (1 - vddIQSelectedD v c q) := by
  rcases vddIQ_ree_bounds hv1 hc0 hc1 hq0 hq1 h with
    ⟨hp_ge, hp_lt, hxhat_eq, hxhat_pos, hxhat_lt⟩
  rcases (isVDDIQPPSymmetricREE_iff v c q Ω p).1 h with ⟨hΩ, _, hbr⟩
  set d := vddXHat v c p
  have hd_min : min (vddXHat v c p) (1 / 2) = d := min_eq_left hxhat_lt.le
  rw [hd_min] at hbr
  have hΩ_eq : Ω = Set.Icc d (1 - d) := by
    rw [hΩ, vddAnticipatedOptInSet_def]; split_ifs with hle
    · rfl
    · exact False.elim (hle hxhat_lt.le)
  have hy_p : ndcDemand1 v p p = v - p :=
    ndcDemand1_eq_sub (by linarith) (by linarith) (by linarith)
  have hy_near : ∀ z : ℝ, 0 ≤ z → z ≤ v → v - z ≤ 1 / 2 → ndcDemand1 v z p = v - z :=
    fun z _ hzv hzh ↦ ndcDemand1_eq_sub (by linarith) (by linarith) (by linarith)
  set a := 1 - v + c
  set b := v * (1 - q) / (2 - q)
  have h2q : 0 < 2 - q := by linarith
  have hd_eq : d = max a ((a + v - p) / 2) := by
    rw [hxhat_eq]; congr 2; dsimp [a]; ring
  have hd_char : d = vddIQSelectedD v c q ∧ p = vddIQSelectedPrice v c q := by
    rcases lt_trichotomy d (v - p) with hdvp | hdvp | hdvp
    · exact vddIQ_ree_unique_lt hv1 hq0 hq1 hxhat_pos hp_ge hbr hy_p
        hy_near hd_eq rfl rfl hdvp
    · have hp_eq : p = v - d := by linarith
      have hd_a : d = a := by
        rcases le_or_gt a ((a + v - p) / 2) with hle | hlt
        · have hdm : d = (a + v - p) / 2 := by rw [hd_eq, max_eq_right hle]
          linarith
        · rw [hd_eq, max_eq_left hlt.le]
      have hp_a : p = 2 * v - c - 1 := by dsimp [a] at hd_a; linarith
      have hab : b ≤ a := by
        by_contra hlt
        have hba : a < b := lt_of_not_ge hlt
        have hnum : 0 < (1 - q) * v - (2 - q) * a := by
          dsimp [b] at hba; rw [lt_div_iff₀ h2q] at hba; linarith
        let delta := ((1 - q) * v - (2 - q) * a) / (2 * (2 - q))
        let eps := min delta (min (1 / 2 - (v - p)) (p / 2))
        have heps : 0 < eps := lt_min (div_pos hnum (by linarith))
          (lt_min (by linarith) (by linarith))
        have heps1 : eps ≤ delta := min_le_left _ _
        have heps2 : eps ≤ 1 / 2 - (v - p) := (min_le_right _ _).trans (min_le_left _ _)
        have heps3 : eps ≤ p / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hy_e : ndcDemand1 v (p - eps) p = d + eps := by
          have := hy_near (p - eps) (by linarith) (by linarith) (by linarith)
          linarith
        have hdev := hbr (p - eps) (by linarith)
        rw [vddIQAnonRev_def, vddIQAnonRev_def,
          vddIQAnonDemand_of_ge_le (by rw [hy_e]; linarith) (by rw [hy_e]; linarith),
          vddIQAnonDemand_of_le (hy_p ▸ hdvp.symm.le) hxhat_lt.le, hy_e, hy_p] at hdev
        have hdiff : (p - eps) * ((1 - q) * (d + eps) + q * d) - p * (v - p) =
            eps * (((1 - q) * v - (2 - q) * a) - (1 - q) * eps) := by
          rw [hp_eq, hd_a]; ring
        have hpos2 : 0 < ((1 - q) * v - (2 - q) * a) - (1 - q) * eps := by
          dsimp [delta] at heps1; rw [le_div_iff₀ (by linarith)] at heps1; nlinarith
        have hpos_d : 0 < eps * (((1 - q) * v - (2 - q) * a) - (1 - q) * eps) :=
          mul_pos heps hpos2
        linarith
      have ha_le : a ≤ v / 2 := by linarith
      rw [vddIQSelectedD_of_ge hab]
      rcases lt_or_eq_of_le ha_le with ha_lt | ha_eq
      · rw [vddIQSelectedPrice_of_Ico hab ha_lt]; exact ⟨hd_a, hp_a⟩
      · rw [vddIQSelectedPrice_of_ge hab ha_eq.ge]
        exact ⟨hd_a, by dsimp [a] at ha_eq; linarith⟩
    · have hp_half : p = v / 2 := by
        by_contra hne
        have hp_gt : v / 2 < p := lt_of_le_of_ne hp_ge (Ne.symm hne)
        let eps := min ((2 * p - v) / 2) ((d - (v - p)) / 2)
        have heps : 0 < eps := lt_min (by linarith) (by linarith)
        have heps1 : eps ≤ (2 * p - v) / 2 := min_le_left _ _
        have heps2 : eps ≤ (d - (v - p)) / 2 := min_le_right _ _
        have hy_e : ndcDemand1 v (p - eps) p = v - (p - eps) :=
          hy_near (p - eps) (by linarith) (by linarith) (by linarith)
        have hdev := hbr (p - eps) (by linarith)
        rw [vddIQAnonRev_def, vddIQAnonRev_def,
          vddIQAnonDemand_of_le (by rw [hy_e]; linarith) hxhat_lt.le,
          vddIQAnonDemand_of_le (hy_p ▸ hdvp.le) hxhat_lt.le, hy_e, hy_p] at hdev
        have hdiff : (p - eps) * (v - (p - eps)) - p * (v - p) = eps * (2 * p - v - eps) := by
          ring
        have hpos_dev : 0 < eps * (2 * p - v - eps) := mul_pos heps (by linarith)
        linarith
      have hd_a : d = a := by
        have hle_a : (a + v - p) / 2 ≤ a := by
          by_contra hgt
          have hlt_m : a < (a + v - p) / 2 := lt_of_not_ge hgt
          have hdm : d = (a + v - p) / 2 := by rw [hd_eq, max_eq_right hlt_m.le]
          linarith [hp_half, hdvp]
        rw [hd_eq, max_eq_left hle_a]
      have ha_gt : v / 2 < a := by linarith
      have hba : b ≤ a := (vddIQ_bq_lt_half_v (by linarith) hq0 hq1).le.trans ha_gt.le
      rw [vddIQSelectedD_of_ge hba, vddIQSelectedPrice_of_ge hba ha_gt.le]
      exact ⟨hd_a, hp_half⟩
  exact ⟨hd_char.2, by rw [hΩ_eq, hd_char.1]⟩

/-- Characterization of the bilateral `VDD-IQ` pricing equilibrium under imperfect identification
with identification probability `q ∈ (0, 1]`. -/
theorem lemma_vdd_iq_pp_equilibrium {v c q : ℝ} (hc : 0 < c) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (∀ p x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      0 ≤ max (vddIQOptInExpectedUtil v c q p x) (vddOptOutUtil v p x) ∧
      (vddOptOutUtil v p x ≤ vddIQOptInExpectedUtil v c q p x ↔
        x ∈ vddAnticipatedOptInSet v c p)) ∧
    (∀ x : ℝ, pPPV1 x = max (1 - 2 * x) 0 ∧ pPPV2 x = max (2 * x - 1) 0) ∧
    (∀ Ω p, IsVDDIQPPSymmetricREE v c q Ω p ↔
      Ω = vddAnticipatedOptInSet v c p ∧ 0 ≤ p ∧
        ∀ z : ℝ, 0 ≤ z → vddIQAnonRev v (min (vddXHat v c p) (1 / 2)) q z p ≤
          vddIQAnonRev v (min (vddXHat v c p) (1 / 2)) q p p) ∧
    (1 / 2 < v → v < 1 → c < v - 1 / 2 →
      IsVDDIQPPSymmetricREE v c q
        (Set.Icc (vddIQSelectedD v c q) (1 - vddIQSelectedD v c q)) (vddIQSelectedPrice v c q) ∧
      (∀ Ω p, IsVDDIQPPSymmetricREE v c q Ω p →
        p = vddIQSelectedPrice v c q ∧
        Ω = Set.Icc (vddIQSelectedD v c q) (1 - vddIQSelectedD v c q)) ∧
      (1 - v + c < v * (1 - q) / (2 - q) →
        vddIQSelectedD v c q = (1 - q) * (2 + 2 * c - v) / (4 - 3 * q) ∧
        vddIQSelectedPrice v c q = v / 2 + q * (2 + 2 * c - v) / (2 * (4 - 3 * q))) ∧
      (v * (1 - q) / (2 - q) ≤ 1 - v + c → 1 - v + c < v / 2 →
        vddIQSelectedD v c q = 1 - v + c ∧ vddIQSelectedPrice v c q = 2 * v - c - 1) ∧
      (v / 2 ≤ 1 - v + c →
        vddIQSelectedD v c q = 1 - v + c ∧ vddIQSelectedPrice v c q = v / 2)) := by
  refine ⟨fun p x hx ↦ ⟨(vddOptOutUtil_nonneg v p x).trans (le_max_right _ _), ?_⟩,
    fun x ↦ ⟨pPPV1_def x, pPPV2_def x⟩, fun Ω p ↦ isVDDIQPPSymmetricREE_iff v c q Ω p,
    fun hv0 hv1 hc1 ↦ ?_⟩
  · rw [vddIQOptInExpectedUtil_def, ← vddOptOutUtil_le_vddOptInUtil_iff v p hc hx]
    constructor
    · intro h
      have hq_le : q * vddOptOutUtil v p x ≤ q * vddOptInUtil v c x := by linarith
      exact le_of_mul_le_mul_left hq_le hq0
    · intro h
      nlinarith [mul_le_mul_of_nonneg_left h hq0.le]
  · rcases vddIQ_selected_props hv1 hc hc1 hq0 hq1 with
      ⟨_, hd_half, hp_ge, _, hxhat, _⟩
    have hree : IsVDDIQPPSymmetricREE v c q
        (Set.Icc (vddIQSelectedD v c q) (1 - vddIQSelectedD v c q)) (vddIQSelectedPrice v c q) := by
      rw [isVDDIQPPSymmetricREE_iff, vddAnticipatedOptInSet_def, hxhat, min_eq_left hd_half.le]
      refine ⟨?_, le_trans (by linarith : 0 ≤ v / 2) hp_ge,
        vddIQ_global_opt hv1 hc hc1 hq0 hq1⟩
      split_ifs with hle
      · rfl
      · exact False.elim (hle hd_half.le)
    refine ⟨hree, fun Ω p h ↦ vddIQ_ree_unique hv1 hc hc1 hq0 hq1 h,
      fun hab ↦ ⟨vddIQSelectedD_of_lt hab, vddIQSelectedPrice_of_lt hab⟩,
      fun hba hav ↦ ⟨vddIQSelectedD_of_ge hba, vddIQSelectedPrice_of_Ico hba hav⟩,
      fun hva ↦ ?_⟩
    have hba : v * (1 - q) / (2 - q) ≤ 1 - v + c :=
      (vddIQ_bq_lt_half_v (by linarith) hq0 hq1).le.trans hva
    exact ⟨vddIQSelectedD_of_ge hba, vddIQSelectedPrice_of_ge hba hva⟩

end BilateralVDDIQ

end Papers.arxiv_2610_22864

end
