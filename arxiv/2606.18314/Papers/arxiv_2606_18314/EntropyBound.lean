module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Bugra Kilictas, "Repair
   Entropy in Dynamic Geometric Nearest-Neighbour Structures", arXiv:2606.18314,
   https://arxiv.org/abs/2606.18314. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2606_18314.Defs

import CslibFrontier.Probability.Divergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Repair-Frontier Entropy and Touched-Cells Lower Bound (`thm:entropy`)

Formalizes the entropy properties in Definition 2 (`main.tex:160-170`) and Theorem 3
(`\label{thm:entropy}`, `main.tex:498-510`) for `arXiv:2606.18314`, reusing
`Cslib.Probability.PMF.entropy` and `Cslib.Probability.PMF.entropy_le_logb_card_of_support_subset`
from `CslibFrontier.Probability.Divergence`:

* **Natural-log formula and `[0, 1]` bounds**: `repairFrontierEntropy_eq_sum_negMulLog_div`,
  `repairFrontierEntropy_nonneg`, `repairFrontierEntropy_le_one`, plus localized (`H = 0`) and
  uniform diffuse (`H = 1`) extremes.
* **Theorem 3 (`theorem_entropy`, `theorem_entropy_event_driven_asymptotic`)**: for any nonempty
  frontier `F` meeting `m` cells among `C` occupied cells, $m \ge C^{H(F)}$, and any event-driven
  repair performing $\Theta(m)$ cell visits performs $\Omega(C^{H(F)})$ cell visits.
-/

public section

namespace Papers.arxiv_2606_18314

open Filter Asymptotics

private theorem log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

/-- Natural-logarithm formula matching `main.tex:166`:
$H(F) = (-\sum_{\kappa \in \text{occ}} q_\kappa \log q_\kappa) / \log C$. -/
theorem repairFrontierEntropy_eq_sum_negMulLog_div {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) {F : Finset (Fin N)} (hF : F.Nonempty) :
    repairFrontierEntropy cell F =
      (∑ κ ∈ occupiedCells cell, Real.negMulLog (cellFraction cell F κ)) /
        Real.log (occupiedCells cell).card := by
  rw [repairFrontierEntropy_of_nonempty cell hF, Cslib.Probability.PMF.entropy_eq_sum, Real.logb]
  rw [div_div_div_cancel_right₀ log_two_pos.ne']
  congr 1
  rw [Finset.univ_eq_attach]
  have hsum :
      (∑ κ ∈ (occupiedCells cell).attach,
          Real.negMulLog (frontierCellPMF cell F hF κ).toReal) =
        ∑ κ ∈ (occupiedCells cell).attach, Real.negMulLog (cellFraction cell F κ.1) := by
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [frontierCellPMF_toReal_eq_cellFraction]
  rw [hsum]
  exact Finset.sum_attach (occupiedCells cell) (fun κ ↦ Real.negMulLog (cellFraction cell F κ))

/-- Normalized repair-frontier entropy is nonnegative (`main.tex:166`). -/
theorem repairFrontierEntropy_nonneg {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) :
    0 ≤ repairFrontierEntropy cell F := by
  by_cases hF : F.Nonempty
  · rw [repairFrontierEntropy_of_nonempty cell hF]
    have hC1 : 1 ≤ (occupiedCells cell).card := by
      obtain ⟨i, _⟩ := hF
      exact Finset.one_le_card.mpr ⟨cell i, Finset.mem_image_of_mem cell (Finset.mem_univ i)⟩
    have hlog : 0 ≤ Real.logb 2 (occupiedCells cell).card :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hC1)
    exact div_nonneg (Cslib.Probability.PMF.entropy_nonneg _) hlog
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, repairFrontierEntropy_empty]

/-- Entropy of `frontierCellPMF` is bounded above by `log₂ m` via
`Cslib.Probability.PMF.entropy_le_logb_card_of_support_subset` (`main.tex:507-508`). -/
theorem entropy_frontierCellPMF_le_logb_card {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) {F : Finset (Fin N)} (hF : F.Nonempty) :
    Cslib.Probability.PMF.entropy (frontierCellPMF cell F hF) ≤
      Real.logb 2 (frontierCells cell F).card := by
  let s : Finset {κ : Cell // κ ∈ occupiedCells cell} :=
    (frontierCells cell F).attach.map
      ⟨fun κ ↦ ⟨κ.1, frontierCells_subset_occupiedCells cell F κ.2⟩,
        fun a b hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
  have hcard : s.card = (frontierCells cell F).card := by
    simp [s]
  have hbound := Cslib.Probability.PMF.entropy_le_logb_card_of_support_subset
    (frontierCellPMF cell F hF) (support_frontierCellPMF_subset cell F hF)
  simpa [s, hcard] using hbound

/-- Normalized repair-frontier entropy lies in `[0, 1]` (`main.tex:166`). -/
theorem repairFrontierEntropy_le_one {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) (F : Finset (Fin N)) :
    repairFrontierEntropy cell F ≤ 1 := by
  by_cases hF : F.Nonempty
  · rw [repairFrontierEntropy_of_nonempty cell hF]
    by_cases hC : (occupiedCells cell).card ≤ 1
    · have hC1 : (occupiedCells cell).card = 1 := by
        obtain ⟨i, _⟩ := hF
        have hpos : 1 ≤ (occupiedCells cell).card :=
          Finset.one_le_card.mpr ⟨cell i, Finset.mem_image_of_mem cell (Finset.mem_univ i)⟩
        omega
      simp [hC1]
    · have hCgt1 : 1 < (occupiedCells cell).card := by omega
      have hlogpos : 0 < Real.logb 2 (occupiedCells cell).card :=
        Real.logb_pos (by norm_num) (by exact_mod_cast hCgt1)
      rw [div_le_one hlogpos]
      have hmpos : 0 < (frontierCells cell F).card :=
        Finset.card_pos.mpr (hF.image cell)
      have hmleC : (frontierCells cell F).card ≤ (occupiedCells cell).card :=
        card_frontierCells_le_card_occupiedCells cell F
      exact (entropy_frontierCellPMF_le_logb_card cell hF).trans
        (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hmpos)
          (by exact_mod_cast hmleC))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, repairFrontierEntropy_empty]
    norm_num

/-- Localized frontier extreme (`main.tex:168`): when `F` collapses into at most one cell
(`m ≤ 1`), `H(F) = 0`. -/
theorem repairFrontierEntropy_eq_zero_of_card_frontierCells_le_one {N : ℕ} {Cell : Type*}
    [DecidableEq Cell] (cell : Fin N → Cell) {F : Finset (Fin N)}
    (hm : (frontierCells cell F).card ≤ 1) :
    repairFrontierEntropy cell F = 0 := by
  by_cases hF : F.Nonempty
  · rw [repairFrontierEntropy_of_nonempty cell hF]
    have hsub : (frontierCellPMF cell F hF).support.Subsingleton := by
      intro x hx y hy
      have hx' := support_frontierCellPMF_subset cell F hF hx
      have hy' := support_frontierCellPMF_subset cell F hF hy
      rw [Finset.mem_coe, Finset.mem_map] at hx' hy'
      obtain ⟨⟨a, ha⟩, _, hax⟩ := hx'
      obtain ⟨⟨b, hb⟩, _, hby⟩ := hy'
      have hab : a = b := Finset.card_le_one.mp hm a ha b hb
      apply Subtype.ext
      have h1 : x.1 = a := (congrArg Subtype.val hax).symm
      have h2 : y.1 = b := (congrArg Subtype.val hby).symm
      rw [h1, h2, hab]
    rw [Cslib.Probability.PMF.entropy_eq_zero_of_subsingleton_support _ hsub, zero_div]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, repairFrontierEntropy_empty]

/-- Diffuse uniform extreme (`main.tex:168-169`): when `C ≥ 2` and the frontier is distributed
uniformly across all `C` occupied cells, `H(F) = 1`. -/
theorem repairFrontierEntropy_eq_one_of_uniform {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) {F : Finset (Fin N)} (hF : F.Nonempty)
    (hC : 1 < (occupiedCells cell).card)
    (hunif : ∀ κ ∈ occupiedCells cell,
      cellFraction cell F κ = ((occupiedCells cell).card : ℝ)⁻¹) :
    repairFrontierEntropy cell F = 1 := by
  rw [repairFrontierEntropy_eq_sum_negMulLog_div cell hF]
  have hCpos : (0 : ℝ) < (occupiedCells cell).card := by exact_mod_cast (by omega : 0 < _)
  have hlog_ne : Real.log (occupiedCells cell).card ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hC)).ne'
  have hsum :
      (∑ κ ∈ occupiedCells cell, Real.negMulLog (cellFraction cell F κ)) =
        Real.log (occupiedCells cell).card := by
    have hcongr :
        (∑ κ ∈ occupiedCells cell, Real.negMulLog (cellFraction cell F κ)) =
          ∑ κ ∈ occupiedCells cell, Real.negMulLog (((occupiedCells cell).card : ℝ)⁻¹) :=
      Finset.sum_congr rfl fun κ hκ ↦ by rw [hunif κ hκ]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
    field_simp [hCpos.ne']
  rw [hsum, div_self hlog_ne]

/-- **Theorem 3 (`thm:entropy`, `main.tex:498-510`)**: for any nonempty frontier `F` meeting
`m = (frontierCells cell F).card` occupied index cells out of `C = (occupiedCells cell).card`
occupied cells, the normalized entropy satisfies `H(F) ∈ [0, 1]` and `C ^ H(F) ≤ m`. -/
theorem theorem_entropy {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) {F : Finset (Fin N)} (hF : F.Nonempty) :
    let m := (frontierCells cell F).card
    let C := (occupiedCells cell).card
    let H := repairFrontierEntropy cell F
    0 ≤ H ∧ H ≤ 1 ∧ (C : ℝ) ^ H ≤ (m : ℝ) := by
  refine ⟨repairFrontierEntropy_nonneg cell F, repairFrontierEntropy_le_one cell F, ?_⟩
  have hmpos : 1 ≤ (frontierCells cell F).card :=
    Finset.one_le_card.mpr (hF.image cell)
  have hCge : (frontierCells cell F).card ≤ (occupiedCells cell).card :=
    card_frontierCells_le_card_occupiedCells cell F
  by_cases hC1 : (occupiedCells cell).card = 1
  · have hm1 : (frontierCells cell F).card = 1 := by omega
    rw [hC1, hm1]
    simp
  · have hCgt1 : 1 < (occupiedCells cell).card := by omega
    have hCpos : (0 : ℝ) < (occupiedCells cell).card := by exact_mod_cast (by omega : 0 < _)
    have hmposR : (0 : ℝ) < (frontierCells cell F).card := by exact_mod_cast (by omega : 0 < _)
    have hlogCpos : 0 < Real.log (occupiedCells cell).card :=
      Real.log_pos (by exact_mod_cast hCgt1)
    have hent := entropy_frontierCellPMF_le_logb_card cell hF
    have hlog_bound :
        Real.log (occupiedCells cell).card * repairFrontierEntropy cell F ≤
          Real.log (frontierCells cell F).card := by
      rw [Real.logb] at hent
      rw [repairFrontierEntropy_of_nonempty cell hF, Real.logb]
      have hmul :
          Real.log (occupiedCells cell).card *
            (Cslib.Probability.PMF.entropy (frontierCellPMF cell F hF) /
              (Real.log (occupiedCells cell).card / Real.log 2)) =
            Cslib.Probability.PMF.entropy (frontierCellPMF cell F hF) * Real.log 2 := by
        field_simp [hlogCpos.ne', log_two_pos.ne']
      rw [hmul]
      exact (le_div_iff₀ log_two_pos).mp hent
    rw [Real.rpow_def_of_pos hCpos]
    calc Real.exp (Real.log (occupiedCells cell).card * repairFrontierEntropy cell F)
        ≤ Real.exp (Real.log (frontierCells cell F).card) := Real.exp_le_exp.mpr hlog_bound
      _ = (frontierCells cell F).card := Real.exp_log hmposR

/-- Finite event-driven cell-visit lower bound (`thm:entropy`, `main.tex:502-503`): any repair
visiting at least `c * m` cells (for `0 ≤ c`) performs at least `c * C ^ H(F)` cell visits. -/
theorem theorem_entropy_event_driven_visits {N : ℕ} {Cell : Type*} [DecidableEq Cell]
    (cell : Fin N → Cell) {F : Finset (Fin N)} (hF : F.Nonempty)
    {c visits : ℝ} (hc : 0 ≤ c) (hvisits : c * ((frontierCells cell F).card : ℝ) ≤ visits) :
    c * ((occupiedCells cell).card : ℝ) ^ repairFrontierEntropy cell F ≤ visits :=
  (mul_le_mul_of_nonneg_left (theorem_entropy cell hF).2.2 hc).trans hvisits

/-- Asymptotic $\Omega(C^{H(F_t)})$ lower bound (`thm:entropy`, `main.tex:502-503`): if an
event-driven repair visits $\Theta(m)$ cells (or even `m =O[atTop] visits`), then
`C ^ H =O[atTop] visits` (equivalently `visits = Ω(C ^ H)`). -/
theorem theorem_entropy_event_driven_asymptotic {Cell : ℕ → Type*}
    [∀ n, DecidableEq (Cell n)] {N : ℕ → ℕ}
    (cell : ∀ n, Fin (N n) → Cell n) (F : ∀ n, Finset (Fin (N n)))
    (hF : ∀ n, (F n).Nonempty) {visits : ℕ → ℝ}
    (hTheta : visits =Θ[atTop] fun n ↦ ((frontierCells (cell n) (F n)).card : ℝ)) :
    (fun n ↦ ((occupiedCells (cell n)).card : ℝ) ^ repairFrontierEntropy (cell n) (F n))
      =O[atTop] visits := by
  have hle :
      (fun n ↦ ((occupiedCells (cell n)).card : ℝ) ^ repairFrontierEntropy (cell n) (F n))
        =O[atTop] (fun n ↦ ((frontierCells (cell n) (F n)).card : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    have hnonneg :
        0 ≤ ((occupiedCells (cell n)).card : ℝ) ^ repairFrontierEntropy (cell n) (F n) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hm_nonneg : (0 : ℝ) ≤ (frontierCells (cell n) (F n)).card := Nat.cast_nonneg _
    rw [one_mul, Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg hm_nonneg]
    exact (theorem_entropy (cell n) (hF n)).2.2
  exact hle.trans hTheta.2

end Papers.arxiv_2606_18314
