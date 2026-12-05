module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Zamolodtchikov, "A Minimax Theory of
   Nonparametric Regression Under Covariate Shift", arXiv:2603.05897v1,
   https://arxiv.org/abs/2603.05897. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2603_05897.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis of Covariate-Shift Minimax Convergence Rates

Formalization of the rate analysis, phase-transition geometry, sample-size paths, pointwise
interpolation heuristic (`min_eq_iInf_rpow_interp`), and polynomial-pole tuning calculation from
Sections 3.2, 3.3, and 4.1 of Petr Zamolodtchikov, *A Minimax Theory of Nonparametric Regression
Under Covariate Shift* (`arXiv:2603.05897v1`).

## Main declarations

* `Papers.«arxiv-2603.05897».IsSupercritical`, `Papers.«arxiv-2603.05897».IsCritical`,
  `Papers.«arxiv-2603.05897».IsSubcritical`
* `Papers.«arxiv-2603.05897».regionApp`, `Papers.«arxiv-2603.05897».regionApm`,
  `Papers.«arxiv-2603.05897».regionAmp`, `Papers.«arxiv-2603.05897».regionAmm`
* `Papers.«arxiv-2603.05897».isAccelRegimeReal`, `Papers.«arxiv-2603.05897».wedgeRate`,
  `Papers.«arxiv-2603.05897».accelRate`, `Papers.«arxiv-2603.05897».asymptoticRate`
* `Papers.«arxiv-2603.05897».wedgeBoundaryLine`, `Papers.«arxiv-2603.05897».accelUpperLine`,
  `Papers.«arxiv-2603.05897».identityLine`, `Papers.«arxiv-2603.05897».referenceLineM`
* `Papers.«arxiv-2603.05897».linearPath`, `Papers.«arxiv-2603.05897».fixedBudgetPath`
* `Papers.«arxiv-2603.05897».min_eq_sInf_rpow_interp`,
  `Papers.«arxiv-2603.05897».polyPole_bound`, `Papers.«arxiv-2603.05897».polyPole_optimality`

## Source correspondence

From `main.tex`: Sections 3.2 (`\label{sec.3.2}`), 3.3
(`\label{sec.3.3}`), and 4.1 (`\label{sec.4.1}`).

## Source notes

None in the rate analysis, boundary geometry, path analysis, and polynomial-pole calculation of
Sections 3.2, 3.3, and 4.1 formalized here.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_05897

/-! ### 1. Configuration and regime taxonomy -/

section ConfigurationsAndRegimes

/-- Configuration `(rBeta, γ, s)` is supercritical when `(γ - rBeta) * (s - rBeta) < 0`. -/
def IsSupercritical (rBeta γ s : ℝ) : Prop := (γ - rBeta) * (s - rBeta) < 0
/-- Definitional unfolding of `IsSupercritical`. -/
lemma isSupercritical_def (rBeta γ s : ℝ) :
    IsSupercritical rBeta γ s ↔ (γ - rBeta) * (s - rBeta) < 0 := Iff.rfl
/-- Characterization of `IsSupercritical`. -/
@[simp, grind =] lemma isSupercritical_iff {rBeta γ s : ℝ} :
    IsSupercritical rBeta γ s ↔ (γ - rBeta) * (s - rBeta) < 0 := Iff.rfl

/-- Configuration `(rBeta, γ, s)` is critical when `(γ - rBeta) * (s - rBeta) = 0`. -/
def IsCritical (rBeta γ s : ℝ) : Prop := (γ - rBeta) * (s - rBeta) = 0
/-- Definitional unfolding of `IsCritical`. -/
lemma isCritical_def (rBeta γ s : ℝ) :
    IsCritical rBeta γ s ↔ (γ - rBeta) * (s - rBeta) = 0 := Iff.rfl
/-- Characterization of `IsCritical`. -/
@[simp, grind =] lemma isCritical_iff {rBeta γ s : ℝ} :
    IsCritical rBeta γ s ↔ (γ - rBeta) * (s - rBeta) = 0 := Iff.rfl

/-- Configuration `(rBeta, γ, s)` is subcritical when `0 < (γ - rBeta) * (s - rBeta)`. -/
def IsSubcritical (rBeta γ s : ℝ) : Prop := 0 < (γ - rBeta) * (s - rBeta)
/-- Definitional unfolding of `IsSubcritical`. -/
lemma isSubcritical_def (rBeta γ s : ℝ) :
    IsSubcritical rBeta γ s ↔ 0 < (γ - rBeta) * (s - rBeta) := Iff.rfl
/-- Characterization of `IsSubcritical`. -/
@[simp, grind =] lemma isSubcritical_iff {rBeta γ s : ℝ} :
    IsSubcritical rBeta γ s ↔ 0 < (γ - rBeta) * (s - rBeta) := Iff.rfl

/-- Quadrant $A(+, +)$: `rBeta < γ ∧ rBeta < s`. -/
def regionApp (rBeta γ s : ℝ) : Prop := rBeta < γ ∧ rBeta < s
/-- Definitional unfolding of `regionApp`. -/
lemma regionApp_def (rBeta γ s : ℝ) : regionApp rBeta γ s ↔ rBeta < γ ∧ rBeta < s := Iff.rfl
/-- Characterization of `regionApp`. -/
@[simp, grind =] lemma regionApp_iff {rBeta γ s : ℝ} :
    regionApp rBeta γ s ↔ rBeta < γ ∧ rBeta < s := Iff.rfl

/-- Quadrant $A(+, -)$: $s < r_\beta < \gamma$. -/
def regionApm (rBeta γ s : ℝ) : Prop := s < rBeta ∧ rBeta < γ
/-- Definitional unfolding of `regionApm`. -/
lemma regionApm_def (rBeta γ s : ℝ) : regionApm rBeta γ s ↔ s < rBeta ∧ rBeta < γ := Iff.rfl
/-- Characterization of `regionApm`. -/
@[simp, grind =] lemma regionApm_iff {rBeta γ s : ℝ} :
    regionApm rBeta γ s ↔ s < rBeta ∧ rBeta < γ := Iff.rfl

/-- Quadrant $A(-, +)$: $\gamma < r_\beta < s$. -/
def regionAmp (rBeta γ s : ℝ) : Prop := γ < rBeta ∧ rBeta < s
/-- Definitional unfolding of `regionAmp`. -/
lemma regionAmp_def (rBeta γ s : ℝ) : regionAmp rBeta γ s ↔ γ < rBeta ∧ rBeta < s := Iff.rfl
/-- Characterization of `regionAmp`. -/
@[simp, grind =] lemma regionAmp_iff {rBeta γ s : ℝ} :
    regionAmp rBeta γ s ↔ γ < rBeta ∧ rBeta < s := Iff.rfl

/-- Quadrant $A(-, -)$: `γ < rBeta ∧ s < rBeta`. -/
def regionAmm (rBeta γ s : ℝ) : Prop := γ < rBeta ∧ s < rBeta
/-- Definitional unfolding of `regionAmm`. -/
lemma regionAmm_def (rBeta γ s : ℝ) : regionAmm rBeta γ s ↔ γ < rBeta ∧ s < rBeta := Iff.rfl
/-- Characterization of `regionAmm`. -/
@[simp, grind =] lemma regionAmm_iff {rBeta γ s : ℝ} :
    regionAmm rBeta γ s ↔ γ < rBeta ∧ s < rBeta := Iff.rfl

/-- The critical boundary lines separating the four quadrants (`γ = rBeta ∨ s = rBeta`). -/
def criticalBoundary (rBeta γ s : ℝ) : Prop := γ = rBeta ∨ s = rBeta
/-- Definitional unfolding of `criticalBoundary`. -/
lemma criticalBoundary_def (rBeta γ s : ℝ) :
    criticalBoundary rBeta γ s ↔ γ = rBeta ∨ s = rBeta := Iff.rfl
/-- Characterization of `criticalBoundary`. -/
@[simp, grind =] lemma criticalBoundary_iff {rBeta γ s : ℝ} :
    criticalBoundary rBeta γ s ↔ γ = rBeta ∨ s = rBeta := Iff.rfl

/-- `IsSupercritical` holds iff `(γ, s)` lies in `regionApm` or `regionAmp`. -/
theorem isSupercritical_iff_regionApm_or_regionAmp (rBeta γ s : ℝ) :
    IsSupercritical rBeta γ s ↔ regionApm rBeta γ s ∨ regionAmp rBeta γ s := by
  simp only [isSupercritical_iff, regionApm_iff, regionAmp_iff, mul_neg_iff]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩

/-- `IsSubcritical` holds iff `(γ, s)` lies in `regionApp` or `regionAmm`. -/
theorem isSubcritical_iff_regionApp_or_regionAmm (rBeta γ s : ℝ) :
    IsSubcritical rBeta γ s ↔ regionApp rBeta γ s ∨ regionAmm rBeta γ s := by
  simp only [isSubcritical_iff, regionApp_iff, regionAmm_iff, mul_pos_iff]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩

/-- `IsCritical` holds iff `(γ, s)` lies on `criticalBoundary`. -/
theorem isCritical_iff_criticalBoundary (rBeta γ s : ℝ) :
    IsCritical rBeta γ s ↔ criticalBoundary rBeta γ s := by
  simp [isCritical_iff, criticalBoundary_iff, mul_eq_zero, sub_eq_zero]

/-- Trichotomy of `(rBeta, γ, s)` into supercritical, critical, and subcritical regimes. -/
theorem rateConfiguration_trichotomy (rBeta γ s : ℝ) :
    (IsSupercritical rBeta γ s ∧ ¬ IsCritical rBeta γ s ∧ ¬ IsSubcritical rBeta γ s) ∨
      (IsCritical rBeta γ s ∧ ¬ IsSupercritical rBeta γ s ∧ ¬ IsSubcritical rBeta γ s) ∨
      (IsSubcritical rBeta γ s ∧ ¬ IsSupercritical rBeta γ s ∧ ¬ IsCritical rBeta γ s) := by
  simp only [isSupercritical_iff, isCritical_iff, isSubcritical_iff]
  rcases lt_trichotomy ((γ - rBeta) * (s - rBeta)) 0 with h | h | h <;>
    [exact Or.inl ⟨h, ne_of_lt h, not_lt_of_gt h⟩;
     exact Or.inr (Or.inl ⟨h, h.not_lt, h.symm.not_lt⟩);
     exact Or.inr (Or.inr ⟨h, not_lt_of_gt h, ne_of_gt h⟩)]

/-- Sharp partition of `ℝ × ℝ` into the four open quadrants and `criticalBoundary`. -/
theorem rateQuadrant_partition (rBeta γ s : ℝ) :
    (regionApp rBeta γ s ∧ ¬ regionApm rBeta γ s ∧ ¬ regionAmp rBeta γ s ∧
        ¬ regionAmm rBeta γ s ∧ ¬ criticalBoundary rBeta γ s) ∨
      (regionApm rBeta γ s ∧ ¬ regionApp rBeta γ s ∧ ¬ regionAmp rBeta γ s ∧
        ¬ regionAmm rBeta γ s ∧ ¬ criticalBoundary rBeta γ s) ∨
      (regionAmp rBeta γ s ∧ ¬ regionApp rBeta γ s ∧ ¬ regionApm rBeta γ s ∧
        ¬ regionAmm rBeta γ s ∧ ¬ criticalBoundary rBeta γ s) ∨
      (regionAmm rBeta γ s ∧ ¬ regionApp rBeta γ s ∧ ¬ regionApm rBeta γ s ∧
        ¬ regionAmp rBeta γ s ∧ ¬ criticalBoundary rBeta γ s) ∨
      (criticalBoundary rBeta γ s ∧ ¬ regionApp rBeta γ s ∧ ¬ regionApm rBeta γ s ∧
        ¬ regionAmp rBeta γ s ∧ ¬ regionAmm rBeta γ s) := by
  simp only [regionApp_iff, regionApm_iff, regionAmp_iff, regionAmm_iff, criticalBoundary_iff]
  rcases lt_trichotomy γ rBeta with hγ | hγ | hγ <;>
    rcases lt_trichotomy s rBeta with hs | hs | hs <;> aesop (add safe (by linarith))

/-- Every point of `(0, ∞) × (0, ∞)` lies in one of the four quadrants or `criticalBoundary`. -/
theorem rateQuadrant_partition_Ioi (rBeta : ℝ) :
    Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ⊆
      {p : ℝ × ℝ | regionApp rBeta p.1 p.2} ∪ {p : ℝ × ℝ | regionApm rBeta p.1 p.2} ∪
        {p : ℝ × ℝ | regionAmp rBeta p.1 p.2} ∪ {p : ℝ × ℝ | regionAmm rBeta p.1 p.2} ∪
        {p : ℝ × ℝ | criticalBoundary rBeta p.1 p.2} := by
  rintro ⟨γ, s⟩ _
  rcases rateQuadrant_partition rBeta γ s with h | h | h | h | h <;>
    simp only [Set.mem_union, Set.mem_ofPred_eq] <;> tauto

/-- In `regionApm` with `0 < s`, `1 < γ / s`. -/
lemma regionApm_div_gt_one {rBeta γ s : ℝ} (hs : 0 < s) (h : regionApm rBeta γ s) : 1 < γ / s :=
  (one_lt_div hs).mpr (h.1.trans h.2)

/-- In `regionAmp` with `0 < s`, `γ / s < 1`. -/
lemma regionAmp_div_lt_one {rBeta γ s : ℝ} (hs : 0 < s) (h : regionAmp rBeta γ s) : γ / s < 1 :=
  (div_lt_one hs).mpr (h.1.trans h.2)

/-- Real-valued acceleration regime: `0 < γ, 0 < s`, supercriticality, and `m` between `n` and
`n ^ (γ / s)`. -/
def isAccelRegimeReal (rBeta γ s n m : ℝ) : Prop :=
  0 < γ ∧ 0 < s ∧ IsSupercritical rBeta γ s ∧
    ((n ≤ m ∧ m ≤ n ^ (γ / s)) ∨ (n ^ (γ / s) ≤ m ∧ m ≤ n))
/-- Definitional unfolding of `isAccelRegimeReal`. -/
lemma isAccelRegimeReal_def (rBeta γ s n m : ℝ) :
    isAccelRegimeReal rBeta γ s n m ↔ 0 < γ ∧ 0 < s ∧ IsSupercritical rBeta γ s ∧
      ((n ≤ m ∧ m ≤ n ^ (γ / s)) ∨ (n ^ (γ / s) ≤ m ∧ m ≤ n)) := Iff.rfl
/-- Characterization of `isAccelRegimeReal`. -/
@[simp, grind =] lemma isAccelRegimeReal_iff {rBeta γ s n m : ℝ} :
    isAccelRegimeReal rBeta γ s n m ↔ 0 < γ ∧ 0 < s ∧ IsSupercritical rBeta γ s ∧
      ((n ≤ m ∧ m ≤ n ^ (γ / s)) ∨ (n ^ (γ / s) ≤ m ∧ m ≤ n)) := Iff.rfl

/-- Classical decidability instance for `isAccelRegimeReal`. -/
noncomputable instance instDecidableIsAccelRegimeReal (rBeta γ s n m : ℝ) :
    Decidable (isAccelRegimeReal rBeta γ s n m) :=
  let _ := Classical.propDecidable
  inferInstanceAs (Decidable (isAccelRegimeReal rBeta γ s n m))

/-- Compatibility of `Defs.isAccelRegime` with `isAccelRegimeReal`. -/
theorem isAccelRegime_iff_isAccelRegimeReal (rBeta γ s : ℝ) (n m : ℕ) :
    isAccelRegime rBeta γ s n m ↔ isAccelRegimeReal rBeta γ s (n : ℝ) (m : ℝ) := by
  simp [isAccelRegime_iff, isAccelRegimeReal_iff, isSupercritical_iff]

/-- Under `isAccelRegimeReal`, `γ ≠ s`. -/
lemma isAccelRegimeReal.ne {rBeta γ s n m : ℝ} (h : isAccelRegimeReal rBeta γ s n m) : γ ≠ s :=
  ne_of_supercritical h.2.2.1

/-- In `regionApm` (`0 < s, 1 ≤ n`), `isAccelRegimeReal` reduces to `n ≤ m ∧ m ≤ n ^ (γ / s)`. -/
theorem isAccelRegimeReal_iff_regionApm_of_one_le {rBeta γ s n m : ℝ}
    (hs : 0 < s) (hreg : regionApm rBeta γ s) (hn : 1 ≤ n) :
    isAccelRegimeReal rBeta γ s n m ↔ n ≤ m ∧ m ≤ n ^ (γ / s) := by
  have hγ : 0 < γ := hs.trans (hreg.1.trans hreg.2)
  have hsup := (isSupercritical_iff_regionApm_or_regionAmp rBeta γ s).mpr (Or.inl hreg)
  have hpow : n ≤ n ^ (γ / s) := (Real.rpow_one n).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hn (regionApm_div_gt_one hs hreg).le)
  refine ⟨fun h ↦ h.2.2.2.elim id fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ⟨hγ, hs, hsup, Or.inl h⟩⟩
  have hmn : m = n := le_antisymm h2 (hpow.trans h1); subst hmn; exact ⟨le_rfl, hpow⟩

/-- In `regionAmp` (`0 < γ, 1 ≤ n`), `isAccelRegimeReal` reduces to `n ^ (γ / s) ≤ m ∧ m ≤ n`. -/
theorem isAccelRegimeReal_iff_regionAmp_of_one_le {rBeta γ s n m : ℝ}
    (hγ : 0 < γ) (hreg : regionAmp rBeta γ s) (hn : 1 ≤ n) :
    isAccelRegimeReal rBeta γ s n m ↔ n ^ (γ / s) ≤ m ∧ m ≤ n := by
  have hs : 0 < s := hγ.trans (hreg.1.trans hreg.2)
  have hsup := (isSupercritical_iff_regionApm_or_regionAmp rBeta γ s).mpr (Or.inr hreg)
  have hpow : n ^ (γ / s) ≤ n := (Real.rpow_le_rpow_of_exponent_le hn
    (regionAmp_div_lt_one hs hreg).le).trans_eq (Real.rpow_one n)
  refine ⟨fun h ↦ h.2.2.2.elim (fun ⟨h1, h2⟩ ↦ ?_) id, fun h ↦ ⟨hγ, hs, hsup, Or.inr h⟩⟩
  have hmn : m = n := le_antisymm (h2.trans hpow) h1; subst hmn; exact ⟨hpow, le_rfl⟩

/-- Mutual exclusivity of the two acceleration branches for `1 < n` and `n ≠ m`. -/
theorem isAccelRegimeReal_branch_exclusive {rBeta γ s n m : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hn : 1 < n) (hnm : n ≠ m)
    (h : isAccelRegimeReal rBeta γ s n m) :
    (regionApm rBeta γ s ∧ n < m ∧ m ≤ n ^ (γ / s) ∧ ¬ regionAmp rBeta γ s) ∨
      (regionAmp rBeta γ s ∧ n ^ (γ / s) ≤ m ∧ m < n ∧ ¬ regionApm rBeta γ s) := by
  rcases (isSupercritical_iff_regionApm_or_regionAmp rBeta γ s).mp h.2.2.1 with hpm | hmp
  · have hm := (isAccelRegimeReal_iff_regionApm_of_one_le hs hpm hn.le).mp h
    rw [regionApm_iff] at hpm
    exact Or.inl ⟨hpm, lt_of_le_of_ne hm.1 hnm, hm.2,
      fun h' ↦ by rw [regionAmp_iff] at h'; linarith⟩
  · have hm := (isAccelRegimeReal_iff_regionAmp_of_one_le hγ hmp hn.le).mp h
    rw [regionAmp_iff] at hmp
    exact Or.inr ⟨hmp, hm.1, lt_of_le_of_ne hm.2 hnm.symm,
      fun h' ↦ by rw [regionApm_iff] at h'; linarith⟩

/-- Log-free wedge rate $\min(n^{-(\gamma \wedge r_\beta)}, m^{-(s \wedge r_\beta)})$. -/
noncomputable def wedgeRate (rBeta γ s n m : ℝ) : ℝ :=
  min (n ^ (-min γ rBeta)) (m ^ (-min s rBeta))
/-- Definitional unfolding of `wedgeRate`. -/
lemma wedgeRate_def (rBeta γ s n m : ℝ) :
    wedgeRate rBeta γ s n m = min (n ^ (-min γ rBeta)) (m ^ (-min s rBeta)) := rfl

/-- Log-free accelerated rate $n^{-\gamma(r_\beta - s)/(\gamma - s)} m^{-s(\gamma -
r_\beta)/(\gamma - s)}$. -/
noncomputable def accelRate (rBeta γ s n m : ℝ) : ℝ :=
  n ^ (-γ * (rBeta - s) / (γ - s)) * m ^ (-s * (γ - rBeta) / (γ - s))
/-- Definitional unfolding of `accelRate`. -/
lemma accelRate_def (rBeta γ s n m : ℝ) :
    accelRate rBeta γ s n m =
      n ^ (-γ * (rBeta - s) / (γ - s)) * m ^ (-s * (γ - rBeta) / (γ - s)) := rfl

/-- Combined asymptotic rate (omitting logarithmic factors and transfer-function constants). -/
noncomputable def asymptoticRate (rBeta γ s n m : ℝ) : ℝ :=
  if isAccelRegimeReal rBeta γ s n m then accelRate rBeta γ s n m else wedgeRate rBeta γ s n m
/-- Definitional unfolding of `asymptoticRate`. -/
lemma asymptoticRate_def (rBeta γ s n m : ℝ) :
    asymptoticRate rBeta γ s n m =
      if isAccelRegimeReal rBeta γ s n m then accelRate rBeta γ s n m
      else wedgeRate rBeta γ s n m := rfl

/-- In the acceleration regime, `asymptoticRate = accelRate`. -/
lemma asymptoticRate_of_isAccelRegimeReal {rBeta γ s n m : ℝ}
    (h : isAccelRegimeReal rBeta γ s n m) :
    asymptoticRate rBeta γ s n m = accelRate rBeta γ s n m :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Outside the acceleration regime, `asymptoticRate = wedgeRate`. -/
lemma asymptoticRate_of_not_isAccelRegimeReal {rBeta γ s n m : ℝ}
    (h : ¬ isAccelRegimeReal rBeta γ s n m) :
    asymptoticRate rBeta γ s n m = wedgeRate rBeta γ s n m :=
  ite_eq_right_iff.mpr fun ha ↦ absurd ha h

/-- Positivity of `wedgeRate` for positive `n, m`. -/
lemma wedgeRate_pos {rBeta γ s n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    0 < wedgeRate rBeta γ s n m :=
  lt_min (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hm _)

/-- Positivity of `accelRate` for positive `n, m`. -/
lemma accelRate_pos {rBeta γ s n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    0 < accelRate rBeta γ s n m :=
  mul_pos (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hm _)

/-- Positivity of `asymptoticRate` for positive `n, m`. -/
lemma asymptoticRate_pos {rBeta γ s n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    0 < asymptoticRate rBeta γ s n m := by
  rw [asymptoticRate_def]; split_ifs <;> [exact accelRate_pos hn hm; exact wedgeRate_pos hn hm]

/-- In `regionAmm`, `wedgeRate = min (n ^ (-γ)) (m ^ (-s))`. -/
lemma wedgeRate_of_regionAmm {rBeta γ s n m : ℝ} (h : regionAmm rBeta γ s) :
    wedgeRate rBeta γ s n m = min (n ^ (-γ)) (m ^ (-s)) := by
  rw [wedgeRate_def, min_eq_left h.1.le, min_eq_left h.2.le]

/-- In `regionApp`, `wedgeRate = min (n ^ (-rBeta)) (m ^ (-rBeta))`. -/
lemma wedgeRate_of_regionApp {rBeta γ s n m : ℝ} (h : regionApp rBeta γ s) :
    wedgeRate rBeta γ s n m = min (n ^ (-rBeta)) (m ^ (-rBeta)) := by
  rw [wedgeRate_def, min_eq_right h.1.le, min_eq_right h.2.le]

/-- In `regionApm`, `wedgeRate = min (n ^ (-rBeta)) (m ^ (-s))`. -/
lemma wedgeRate_of_regionApm {rBeta γ s n m : ℝ} (h : regionApm rBeta γ s) :
    wedgeRate rBeta γ s n m = min (n ^ (-rBeta)) (m ^ (-s)) := by
  rw [wedgeRate_def, min_eq_right h.2.le, min_eq_left h.1.le]

/-- In `regionAmp`, `wedgeRate = min (n ^ (-γ)) (m ^ (-rBeta))`. -/
lemma wedgeRate_of_regionAmp {rBeta γ s n m : ℝ} (h : regionAmp rBeta γ s) :
    wedgeRate rBeta γ s n m = min (n ^ (-γ)) (m ^ (-rBeta)) := by
  rw [wedgeRate_def, min_eq_left h.1.le, min_eq_right h.2.le]

/-- In `regionAmm`, `asymptoticRate = min (n ^ (-γ)) (m ^ (-s))`. -/
theorem asymptoticRate_of_regionAmm {rBeta γ s n m : ℝ} (h : regionAmm rBeta γ s) :
    asymptoticRate rBeta γ s n m = min (n ^ (-γ)) (m ^ (-s)) :=
  (asymptoticRate_of_not_isAccelRegimeReal fun ha ↦ by
    have := (isSubcritical_iff_regionApp_or_regionAmm rBeta γ s).mpr (Or.inr h)
    linarith [isSupercritical_iff.mp ha.2.2.1, isSubcritical_iff.mp this]).trans
    (wedgeRate_of_regionAmm h)

/-- In `regionApp`, `asymptoticRate = min (n ^ (-rBeta)) (m ^ (-rBeta))`. -/
theorem asymptoticRate_of_regionApp {rBeta γ s n m : ℝ} (h : regionApp rBeta γ s) :
    asymptoticRate rBeta γ s n m = min (n ^ (-rBeta)) (m ^ (-rBeta)) :=
  (asymptoticRate_of_not_isAccelRegimeReal fun ha ↦ by
    have := (isSubcritical_iff_regionApp_or_regionAmm rBeta γ s).mpr (Or.inl h)
    linarith [isSupercritical_iff.mp ha.2.2.1, isSubcritical_iff.mp this]).trans
    (wedgeRate_of_regionApp h)

/-- On `IsCritical`, `asymptoticRate = wedgeRate`. -/
theorem asymptoticRate_of_isCritical {rBeta γ s n m : ℝ} (h : IsCritical rBeta γ s) :
    asymptoticRate rBeta γ s n m = wedgeRate rBeta γ s n m :=
  asymptoticRate_of_not_isAccelRegimeReal fun ha ↦ by
    linarith [isSupercritical_iff.mp ha.2.2.1, isCritical_iff.mp h]

/-- In `regionApm` outside acceleration, `asymptoticRate = min (n ^ (-rBeta)) (m ^ (-s))`. -/
lemma asymptoticRate_of_not_isAccelRegimeReal_of_regionApm {rBeta γ s n m : ℝ}
    (hreg : regionApm rBeta γ s) (hnot : ¬ isAccelRegimeReal rBeta γ s n m) :
    asymptoticRate rBeta γ s n m = min (n ^ (-rBeta)) (m ^ (-s)) :=
  (asymptoticRate_of_not_isAccelRegimeReal hnot).trans (wedgeRate_of_regionApm hreg)

/-- In `regionAmp` outside acceleration, `asymptoticRate = min (n ^ (-γ)) (m ^ (-rBeta))`. -/
lemma asymptoticRate_of_not_isAccelRegimeReal_of_regionAmp {rBeta γ s n m : ℝ}
    (hreg : regionAmp rBeta γ s) (hnot : ¬ isAccelRegimeReal rBeta γ s n m) :
    asymptoticRate rBeta γ s n m = min (n ^ (-γ)) (m ^ (-rBeta)) :=
  (asymptoticRate_of_not_isAccelRegimeReal hnot).trans (wedgeRate_of_regionAmp hreg)

/-- In `regionApm` (`0 < s, 1 ≤ m ≤ n`), the wedge rate is source-driven (`n ^ (-rBeta)`). -/
theorem wedgeRate_of_regionApm_le {rBeta γ s n m : ℝ}
    (hs : 0 < s) (hreg : regionApm rBeta γ s) (hm : 1 ≤ m) (hmn : m ≤ n) :
    wedgeRate rBeta γ s n m = n ^ (-rBeta) := by
  rw [wedgeRate_of_regionApm hreg, min_eq_left]
  exact (Real.rpow_le_rpow_of_nonpos (by linarith) hmn (by linarith [hs, hreg.1])).trans
    (Real.rpow_le_rpow_of_exponent_le hm (by linarith [hreg.1]))

/-- In `regionApm` (`0 < s, 1 ≤ n, n ^ (γ / s) ≤ m`), the wedge rate is target-driven (`m ^
(-s)`). -/
theorem wedgeRate_of_regionApm_ge {rBeta γ s n m : ℝ}
    (hs : 0 < s) (hreg : regionApm rBeta γ s) (hn : 1 ≤ n) (hm : n ^ (γ / s) ≤ m) :
    wedgeRate rBeta γ s n m = m ^ (-s) := by
  rw [wedgeRate_of_regionApm hreg, min_eq_right]
  have h1 : m ^ (-s) ≤ (n ^ (γ / s)) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by linarith) _) hm (by linarith)
  rw [← Real.rpow_mul (by linarith), show (γ / s) * (-s) = -γ by field_simp [hs.ne']] at h1
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith [hreg.2]))

/-- Sum of the logarithmic exponents in the acceleration regime equals `rBeta`. -/
lemma accel_log_exponents_add {rBeta γ s : ℝ} (h : γ ≠ s) :
    γ * ((rBeta - s) / (γ - s)) + s * ((γ - rBeta) / (γ - s)) = rBeta := by
  have hne : γ - s ≠ 0 := sub_ne_zero.mpr h; field_simp; ring

/-- Bridge connecting `Defs.minimaxRate` in the acceleration regime to `accelRate`. -/
theorem minimaxRate_of_isAccelRegime_eq_mul_accelRate {d : ℕ}
    {P Q : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))} {β γ s : ℝ} {n m : ℕ}
    (hnm : 2 ≤ n * m) (hacc : isAccelRegime (smoothnessRate d β) γ s n m) :
    let rBeta := smoothnessRate d β
    let logTerm := Real.log ((n : ℝ) * m)
    let a := (rBeta - s) / (γ - s)
    let b := (γ - rBeta) / (γ - s)
    minimaxRate P Q β γ s n m =
      (transferFn P Q γ).toReal ^ a * (transferFn Q Q s).toReal ^ b *
        logTerm ^ rBeta * accelRate rBeta γ s (n : ℝ) (m : ℝ) := by
  dsimp only
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero fun hn ↦ by simp [hn] at hnm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero fun hm ↦ by simp [hm] at hnm
  have hlog_pos : 0 < Real.log ((n : ℝ) * m) :=
    Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 2) hnm)
  rw [minimaxRate_of_isAccelRegime hnm hacc, accelRate_def]
  set rBeta := smoothnessRate d β; set logTerm := Real.log ((n : ℝ) * m)
  set a := (rBeta - s) / (γ - s); set b := (γ - rBeta) / (γ - s)
  rw [show (logTerm / n) ^ (γ * a) = logTerm ^ (γ * a) * (n : ℝ) ^ (-γ * (rBeta - s) / (γ - s)) by
      rw [Real.div_rpow hlog_pos.le hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      congr 2; dsimp [a]; ring,
    show (logTerm / m) ^ (s * b) = logTerm ^ (s * b) * (m : ℝ) ^ (-s * (γ - rBeta) / (γ - s)) by
      rw [Real.div_rpow hlog_pos.le hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
      congr 2; dsimp [b]; ring]
  exact (show _ = (transferFn P Q γ).toReal ^ a * (transferFn Q Q s).toReal ^ b *
      (logTerm ^ (γ * a) * logTerm ^ (s * b)) *
      ((n : ℝ) ^ (-γ * (rBeta - s) / (γ - s)) * (m : ℝ) ^ (-s * (γ - rBeta) / (γ - s))) by ring
    ).trans (by rw [← Real.rpow_add hlog_pos, accel_log_exponents_add hacc.ne])

/-! #### Fixed-$(n, m)$ cross-section -/

private lemma rpow_div_le_iff {γ s n m : ℝ} (hs : 0 < s) (hn : 0 < n) (hm : 1 < m) :
    m ≤ n ^ (γ / s) ↔ s ≤ γ * (Real.log n / Real.log m) := by
  rw [← Real.log_le_log_iff (by linarith) (Real.rpow_pos_of_pos hn _), Real.log_rpow hn,
    mul_div_assoc', le_div_iff₀ (Real.log_pos hm)]
  exact ⟨fun h ↦ (mul_le_mul_of_nonneg_left h hs.le).trans_eq (by field_simp [hs.ne']),
    fun h ↦ by rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith⟩

private lemma le_rpow_div_iff {γ s n m : ℝ} (hs : 0 < s) (hn : 0 < n) (hm : 1 < m) :
    n ^ (γ / s) ≤ m ↔ γ * (Real.log n / Real.log m) ≤ s := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hn _) (by linarith), Real.log_rpow hn,
    mul_div_assoc', div_le_iff₀ (Real.log_pos hm)]
  exact ⟨fun h ↦ le_of_eq (by field_simp [hs.ne']) |>.trans (mul_le_mul_of_nonneg_left h hs.le),
    fun h ↦ by rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith⟩

/-- Fixed-$(n, m)$ cross-section for `1 < n < m` (`0 < γ, s`). -/
theorem isAccelRegimeReal_iff_of_lt_of_one_lt {rBeta γ s n m : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hn : 1 < n) (hnm : n < m) :
    isAccelRegimeReal rBeta γ s n m ↔
      regionApm rBeta γ s ∧ s ≤ γ * (Real.log n / Real.log m) := by
  refine ⟨fun ha ↦ ?_, fun ⟨hpm, hb⟩ ↦ (isAccelRegimeReal_iff_regionApm_of_one_le hs hpm hn.le).mpr
    ⟨hnm.le, (rpow_div_le_iff hs (by linarith) (hn.trans hnm)).mpr hb⟩⟩
  rcases (isSupercritical_iff_regionApm_or_regionAmp rBeta γ s).mp ha.2.2.1 with hpm | hmp
  · exact ⟨hpm, (rpow_div_le_iff hs (by linarith) (hn.trans hnm)).mp
      ((isAccelRegimeReal_iff_regionApm_of_one_le hs hpm hn.le).mp ha).2⟩
  · linarith [((isAccelRegimeReal_iff_regionAmp_of_one_le hγ hmp hn.le).mp ha).2]

/-- Strict interior version for `1 < n < m`: `regionApm` and `s < γ * (Real.log n / Real.log m)`.
-/
theorem isAccelRegimeReal_strict_of_lt_of_one_lt {rBeta γ s n m : ℝ}
    (hs : 0 < s) (hn : 1 < n) (hnm : n < m)
    (hpm : regionApm rBeta γ s) (hstrict : s < γ * (Real.log n / Real.log m)) :
    isAccelRegimeReal rBeta γ s n m ∧ m < n ^ (γ / s) :=
  ⟨(isAccelRegimeReal_iff_of_lt_of_one_lt (hs.trans (hpm.1.trans hpm.2)) hs hn hnm).mpr
      ⟨hpm, hstrict.le⟩,
    not_le.mp fun hle ↦ hstrict.not_ge ((le_rpow_div_iff hs (by linarith) (hn.trans hnm)).mp hle)⟩

/-- For `1 < n < m` and `0 < γ, s`, `regionAmp` never produces acceleration. -/
lemma not_isAccelRegimeReal_of_regionAmp_of_lt {rBeta γ s n m : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hn : 1 < n) (hnm : n < m) (hmp : regionAmp rBeta γ s) :
    ¬ isAccelRegimeReal rBeta γ s n m := fun ha ↦ by
  have hm := ((isAccelRegimeReal_iff_of_lt_of_one_lt hγ hs hn hnm).mp ha).1
  rw [regionApm_iff] at hm; rw [regionAmp_iff] at hmp; linarith

/-- Fixed-$(n, m)$ cross-section for `1 < m < n` (`0 < γ, s`). -/
theorem isAccelRegimeReal_iff_of_gt_of_one_lt {rBeta γ s n m : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hm : 1 < m) (hmn : m < n) :
    isAccelRegimeReal rBeta γ s n m ↔
      regionAmp rBeta γ s ∧ γ * (Real.log n / Real.log m) ≤ s := by
  have hn : 1 < n := hm.trans hmn
  refine ⟨fun ha ↦ ?_, fun ⟨hmp, hb⟩ ↦ (isAccelRegimeReal_iff_regionAmp_of_one_le hγ hmp hn.le).mpr
    ⟨(le_rpow_div_iff hs (by linarith) hm).mpr hb, hmn.le⟩⟩
  rcases (isSupercritical_iff_regionApm_or_regionAmp rBeta γ s).mp ha.2.2.1 with hpm | hmp
  · linarith [((isAccelRegimeReal_iff_regionApm_of_one_le hs hpm hn.le).mp ha).1]
  · exact ⟨hmp, (le_rpow_div_iff hs (by linarith) hm).mp
      ((isAccelRegimeReal_iff_regionAmp_of_one_le hγ hmp hn.le).mp ha).1⟩

/-- Strict interior version for `1 < m < n`: `regionAmp` and `γ * (Real.log n / Real.log m) < s`.
-/
theorem isAccelRegimeReal_strict_of_gt_of_one_lt {rBeta γ s n m : ℝ}
    (hγ : 0 < γ) (hm : 1 < m) (hmn : m < n)
    (hmp : regionAmp rBeta γ s) (hstrict : γ * (Real.log n / Real.log m) < s) :
    isAccelRegimeReal rBeta γ s n m ∧ n ^ (γ / s) < m :=
  ⟨(isAccelRegimeReal_iff_of_gt_of_one_lt hγ (hγ.trans (hmp.1.trans hmp.2)) hm hmn).mpr
      ⟨hmp, hstrict.le⟩,
    not_le.mp fun hle ↦ hstrict.not_ge
      ((rpow_div_le_iff (hγ.trans (hmp.1.trans hmp.2)) (by linarith [hm, hmn]) hm).mp hle)⟩

/-- For `1 < m < n` and `0 < γ, s`, `regionApm` never produces acceleration. -/
lemma not_isAccelRegimeReal_of_regionApm_of_gt {rBeta γ s n m : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hm : 1 < m) (hmn : m < n) (hpm : regionApm rBeta γ s) :
    ¬ isAccelRegimeReal rBeta γ s n m := fun ha ↦ by
  have hmp := ((isAccelRegimeReal_iff_of_gt_of_one_lt hγ hs hm hmn).mp ha).1
  rw [regionAmp_iff] at hmp; rw [regionApm_iff] at hpm; linarith

end ConfigurationsAndRegimes

/-! ### 2. Phase transition and boundary lines -/

section PhaseTransitionLines

/-- Wedge source-vs-target boundary line $a(s)$: $s \log m = r_\beta \log n$. -/
def wedgeBoundaryLine (rBeta s n m : ℝ) : Prop := s * Real.log m = rBeta * Real.log n
/-- Definitional unfolding of `wedgeBoundaryLine`. -/
lemma wedgeBoundaryLine_def (rBeta s n m : ℝ) :
    wedgeBoundaryLine rBeta s n m ↔ s * Real.log m = rBeta * Real.log n := Iff.rfl
/-- Characterization of `wedgeBoundaryLine`. -/
@[simp, grind =] lemma wedgeBoundaryLine_iff {rBeta s n m : ℝ} :
    wedgeBoundaryLine rBeta s n m ↔ s * Real.log m = rBeta * Real.log n := Iff.rfl

/-- Acceleration upper threshold $b(s)$: $s \log m = \gamma \log n$. -/
def accelUpperLine (γ s n m : ℝ) : Prop := s * Real.log m = γ * Real.log n
/-- Definitional unfolding of `accelUpperLine`. -/
lemma accelUpperLine_def (γ s n m : ℝ) :
    accelUpperLine γ s n m ↔ s * Real.log m = γ * Real.log n := Iff.rfl
/-- Characterization of `accelUpperLine`. -/
@[simp, grind =] lemma accelUpperLine_iff {γ s n m : ℝ} :
    accelUpperLine γ s n m ↔ s * Real.log m = γ * Real.log n := Iff.rfl

/-- Identity diagonal $(I)$: $\log m = \log n$. -/
def identityLine (n m : ℝ) : Prop := Real.log m = Real.log n
/-- Definitional unfolding of `identityLine`. -/
lemma identityLine_def (n m : ℝ) : identityLine n m ↔ Real.log m = Real.log n := Iff.rfl
/-- Characterization of `identityLine`. -/
@[simp, grind =] lemma identityLine_iff {n m : ℝ} :
    identityLine n m ↔ Real.log m = Real.log n := Iff.rfl

/-- Reference line $(M)$: $r_\beta \log m = \gamma \log n$. -/
def referenceLineM (rBeta γ n m : ℝ) : Prop := rBeta * Real.log m = γ * Real.log n
/-- Definitional unfolding of `referenceLineM`. -/
lemma referenceLineM_def (rBeta γ n m : ℝ) :
    referenceLineM rBeta γ n m ↔ rBeta * Real.log m = γ * Real.log n := Iff.rfl
/-- Characterization of `referenceLineM`. -/
@[simp, grind =] lemma referenceLineM_iff {rBeta γ n m : ℝ} :
    referenceLineM rBeta γ n m ↔ rBeta * Real.log m = γ * Real.log n := Iff.rfl

/-- Slope parametrization of $a(s)$ in $(\log n, \log m)$ coordinates. -/
noncomputable def lineA (rBeta s x : ℝ) : ℝ := (rBeta / s) * x
/-- Slope parametrization of $b(s)$ in $(\log n, \log m)$ coordinates. -/
noncomputable def lineB (γ s x : ℝ) : ℝ := (γ / s) * x
/-- Slope parametrization of $(I)$ in $(\log n, \log m)$ coordinates. -/
def lineI (x : ℝ) : ℝ := x
/-- Slope parametrization of $(M)$ in $(\log n, \log m)$ coordinates. -/
noncomputable def lineM (rBeta γ x : ℝ) : ℝ := (γ / rBeta) * x

private lemma mul_log_eq_iff_eq_rpow {a b n m : ℝ} (ha : a ≠ 0) (hn : 0 < n) (hm : 0 < m) :
    a * Real.log m = b * Real.log n ↔ m = n ^ (b / a) := by
  rw [← Real.log_injOn_pos.eq_iff hm (Real.rpow_pos_of_pos hn _), Real.log_rpow hn]
  exact ⟨fun h ↦ by rw [show Real.log m = (a * Real.log m) / a by field_simp, h]; ring,
    fun h ↦ by rw [h]; field_simp⟩

/-- Explicit power-law form of `wedgeBoundaryLine` (`0 < n, m, s ≠ 0`). -/
theorem wedgeBoundaryLine_iff_eq_rpow {rBeta s n m : ℝ} (hs : s ≠ 0) (hn : 0 < n) (hm : 0 < m) :
    wedgeBoundaryLine rBeta s n m ↔ m = n ^ (rBeta / s) := mul_log_eq_iff_eq_rpow hs hn hm

/-- Explicit power-law form of `accelUpperLine` (`0 < n, m, s ≠ 0`). -/
theorem accelUpperLine_iff_eq_rpow {γ s n m : ℝ} (hs : s ≠ 0) (hn : 0 < n) (hm : 0 < m) :
    accelUpperLine γ s n m ↔ m = n ^ (γ / s) := mul_log_eq_iff_eq_rpow hs hn hm

/-- For `0 < n, m`, `identityLine n m ↔ m = n`. -/
lemma identityLine_iff_eq {n m : ℝ} (hn : 0 < n) (hm : 0 < m) : identityLine n m ↔ m = n :=
  Real.log_injOn_pos.eq_iff hm hn

/-- `wedgeBoundaryLine` is the exact source-vs-target wedge boundary `n ^ (-rBeta) = m ^ (-s)`. -/
theorem wedgeBoundaryLine_iff_source_eq_target {rBeta s n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    n ^ (-rBeta) = m ^ (-s) ↔ wedgeBoundaryLine rBeta s n m := by
  rw [← Real.log_injOn_pos.eq_iff (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hm _),
    Real.log_rpow hn, Real.log_rpow hm, wedgeBoundaryLine_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The source rate is strictly smaller than the target rate iff `s * log m < rBeta * log n`. -/
theorem source_lt_target_iff_of_pos {rBeta s n m : ℝ} (hn : 0 < n) (hm : 0 < m) :
    n ^ (-rBeta) < m ^ (-s) ↔ s * Real.log m < rBeta * Real.log n := by
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hn _) (Real.rpow_pos_of_pos hm _),
    Real.log_rpow hn, Real.log_rpow hm]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At $s = r_\beta$ (`rBeta ≠ 0`), `lineA` equals `lineI`. -/
lemma lineA_self {rBeta : ℝ} (hr : rBeta ≠ 0) (x : ℝ) : lineA rBeta rBeta x = lineI x := by
  simp [lineA, lineI, div_self hr]

/-- At $s = r_\beta$, `lineB` equals `lineM`. -/
lemma lineB_self (rBeta γ x : ℝ) : lineB γ rBeta x = lineM rBeta γ x := rfl

/-- Collapse of $a(s)$ towards $(I)$ as $s \to r_\beta$ (`rBeta ≠ 0`). -/
theorem tendsto_lineA_nhds {rBeta : ℝ} (hr : rBeta ≠ 0) (x : ℝ) :
    Filter.Tendsto (fun s ↦ lineA rBeta s x) (𝓝 rBeta) (𝓝 (lineI x)) := by
  have h : ContinuousAt (fun s ↦ (rBeta / s) * x) rBeta :=
    (continuousAt_const.div continuousAt_id hr).mul continuousAt_const
  simpa [lineA, lineI, div_self hr] using h.tendsto

/-- Collapse of $b(s)$ towards $(M)$ as $s \to r_\beta$ (`rBeta ≠ 0`). -/
theorem tendsto_lineB_nhds {rBeta : ℝ} (hr : rBeta ≠ 0) (γ x : ℝ) :
    Filter.Tendsto (fun s ↦ lineB γ s x) (𝓝 rBeta) (𝓝 (lineM rBeta γ x)) := by
  have h : ContinuousAt (fun s ↦ (γ / s) * x) rBeta :=
    (continuousAt_const.div continuousAt_id hr).mul continuousAt_const
  simpa [lineB, lineM] using h.tendsto

/-- When `0 < s < rBeta < γ` and `0 < x`, `lineI x < lineA rBeta s x < lineB γ s x`. -/
theorem lineI_lt_lineA_lt_lineB {rBeta γ s x : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hx : 0 < x) :
    lineI x < lineA rBeta s x ∧ lineA rBeta s x < lineB γ s x :=
  ⟨by simpa [lineI, lineA] using mul_lt_mul_of_pos_right ((one_lt_div hs).mpr hpm.1) hx,
   by simpa [lineA, lineB] using mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hpm.2 hs) hx⟩

/-- When `0 < s < rBeta < γ` and `0 < x`, `lineI x < lineM rBeta γ x < lineB γ s x`. -/
theorem lineI_lt_lineM_lt_lineB {rBeta γ s x : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hx : 0 < x) :
    lineI x < lineM rBeta γ x ∧ lineM rBeta γ x < lineB γ s x := by
  have hr : 0 < rBeta := hs.trans hpm.1
  exact ⟨by simpa [lineI, lineM] using mul_lt_mul_of_pos_right ((one_lt_div hr).mpr hpm.2) hx,
    by simpa [lineM, lineB] using
      mul_lt_mul_of_pos_right (div_lt_div_of_pos_left (hr.trans hpm.2) hs hpm.1) hx⟩

/-- Before the phase transition (`0 < rBeta < s < γ`), $a(s)$ lies below $(I)$ for `0 < x`. -/
lemma lineA_lt_lineI_of_regionApp {rBeta γ s x : ℝ}
    (hr : 0 < rBeta) (happ : regionApp rBeta γ s) (hx : 0 < x) : lineA rBeta s x < lineI x := by
  simpa [lineA, lineI] using
    mul_lt_mul_of_pos_right ((div_lt_one (hr.trans happ.2)).mpr happ.2) hx

private lemma in_supercritical_cone_of_log_eq {rBeta γ s n m : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hn : 1 < n) (hm : 0 < m)
    (heq : lineI (Real.log n) < Real.log m ∧ Real.log m < lineB γ s (Real.log n)) :
    n < m ∧ m < n ^ (γ / s) ∧ isAccelRegimeReal rBeta γ s n m :=
  have h1 : n < m := (Real.log_lt_log_iff (by linarith) hm).mp heq.1
  have h2 : m < n ^ (γ / s) := (Real.log_lt_log_iff hm (Real.rpow_pos_of_pos (by linarith) _)).mp
    ((Real.log_rpow (x := n) (by linarith) (γ / s)).symm ▸ heq.2)
  ⟨h1, h2, (isAccelRegimeReal_iff_regionApm_of_one_le hs hpm hn.le).mpr ⟨h1.le, h2.le⟩⟩

/-- In `0 < s < rBeta < γ` (`1 < n, 0 < m`), `wedgeBoundaryLine` lies strictly inside the
acceleration cone `(n, n ^ (γ / s))`. -/
theorem wedgeBoundaryLine_in_supercritical_cone {rBeta γ s n m : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hn : 1 < n) (hm : 0 < m)
    (ha : wedgeBoundaryLine rBeta s n m) :
    n < m ∧ m < n ^ (γ / s) ∧ isAccelRegimeReal rBeta γ s n m :=
  in_supercritical_cone_of_log_eq hs hpm hn hm
    ((by rw [lineA]; field_simp [hs.ne']; linarith [wedgeBoundaryLine_iff.mp ha] :
      Real.log m = lineA rBeta s (Real.log n)) ▸ lineI_lt_lineA_lt_lineB hs hpm (Real.log_pos hn))

/-- In `0 < s < rBeta < γ` (`1 < n, 0 < m`), `referenceLineM` lies strictly inside the
acceleration cone `(n, n ^ (γ / s))`. -/
theorem referenceLineM_in_supercritical_cone {rBeta γ s n m : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hn : 1 < n) (hm : 0 < m)
    (hmLine : referenceLineM rBeta γ n m) :
    n < m ∧ m < n ^ (γ / s) ∧ isAccelRegimeReal rBeta γ s n m :=
  in_supercritical_cone_of_log_eq hs hpm hn hm
    ((by rw [lineM]; field_simp [(hs.trans hpm.1).ne']; linarith [referenceLineM_iff.mp hmLine] :
      Real.log m = lineM rBeta γ (Real.log n)) ▸ lineI_lt_lineM_lt_lineB hs hpm (Real.log_pos hn))

end PhaseTransitionLines

/-! ### 3. Smooth boundary matching, reparametrization, and sample-size paths -/

section BoundaryAndPaths

private lemma wedgeRate_swap (rBeta γ s n m : ℝ) :
    wedgeRate rBeta s γ m n = wedgeRate rBeta γ s n m := min_comm _ _

private lemma accelRate_swap (rBeta γ s n m : ℝ) :
    accelRate rBeta s γ m n = accelRate rBeta γ s n m := by
  rw [accelRate_def, accelRate_def, mul_comm]
  rcases eq_or_ne γ s with rfl | hne
  · simp
  · have := sub_ne_zero.mpr hne.symm; have := sub_ne_zero.mpr hne
    congr 1 <;> [congr 1; congr 1] <;> field_simp <;> ring

/-- Along $m = n$, `accelRate rBeta γ s n n = n ^ (-rBeta)` (`γ ≠ s, 0 < n`). -/
theorem accelRate_self {rBeta γ s n : ℝ} (hγs : γ ≠ s) (hn : 0 < n) :
    accelRate rBeta γ s n n = n ^ (-rBeta) := by
  have hne : γ - s ≠ 0 := sub_ne_zero.mpr hγs
  rw [accelRate_def, ← Real.rpow_add hn]; congr 1; field_simp; ring

/-- Along $m = n$ (`1 ≤ n`) when supercritical, `wedgeRate rBeta γ s n n = n ^ (-rBeta)`. -/
theorem wedgeRate_self_of_isSupercritical {rBeta γ s n : ℝ}
    (hsup : IsSupercritical rBeta γ s) (hn : 1 ≤ n) :
    wedgeRate rBeta γ s n n = n ^ (-rBeta) :=
  ((isSupercritical_iff_regionApm_or_regionAmp rBeta γ s).mp hsup).elim
    (fun h ↦ (wedgeRate_of_regionApm h).trans
      (min_eq_left (Real.rpow_le_rpow_of_exponent_le hn (by linarith [h.1]))))
    (fun h ↦ (wedgeRate_of_regionAmp h).trans
      (min_eq_right (Real.rpow_le_rpow_of_exponent_le hn (by linarith [h.1]))))

/-- Exact boundary matching at $m = n$ (`1 ≤ n`) in a supercritical configuration. -/
theorem boundary_match_diag {rBeta γ s n : ℝ}
    (hsup : IsSupercritical rBeta γ s) (hn : 1 ≤ n) :
    accelRate rBeta γ s n n = n ^ (-rBeta) ∧ n ^ (-rBeta) = wedgeRate rBeta γ s n n ∧
      asymptoticRate rBeta γ s n n = n ^ (-rBeta) := by
  have ha := accelRate_self (rBeta := rBeta) (ne_of_supercritical hsup) (by linarith)
  have hw := wedgeRate_self_of_isSupercritical hsup hn
  exact ⟨ha, hw.symm, by simp [asymptoticRate_def, ha, hw]⟩

/-- Along $m = n^{\gamma / s}$, `accelRate` equals `n ^ (-γ)` (`γ ≠ s, s ≠ 0, 0 < n`). -/
theorem accelRate_upper_boundary {rBeta γ s n : ℝ} (hγs : γ ≠ s) (hs : s ≠ 0) (hn : 0 < n) :
    accelRate rBeta γ s n (n ^ (γ / s)) = n ^ (-γ) := by
  have hne : γ - s ≠ 0 := sub_ne_zero.mpr hγs
  rw [accelRate_def, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]; congr 1; field_simp; ring

/-- Along $m = n^{\gamma / s}$ (`1 ≤ n`) in `regionApm` (`s ≠ 0`), `wedgeRate = n ^ (-γ)`. -/
theorem wedgeRate_upper_boundary_of_regionApm {rBeta γ s n : ℝ}
    (hs : s ≠ 0) (hpm : regionApm rBeta γ s) (hn : 1 ≤ n) :
    wedgeRate rBeta γ s n (n ^ (γ / s)) = n ^ (-γ) := by
  rw [wedgeRate_of_regionApm hpm, ← Real.rpow_mul (by linarith),
    show (γ / s) * (-s) = -γ by field_simp, min_eq_right]
  exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hpm.2])

/-- Along $m = n^{\gamma / s}$ (`1 ≤ n`) in `regionAmp` (`0 < γ`), `wedgeRate = n ^ (-γ)`. -/
theorem wedgeRate_upper_boundary_of_regionAmp {rBeta γ s n : ℝ}
    (hγ : 0 < γ) (hmp : regionAmp rBeta γ s) (hn : 1 ≤ n) :
    wedgeRate rBeta γ s n (n ^ (γ / s)) = n ^ (-γ) := by
  have hs : 0 < s := hγ.trans (hmp.1.trans hmp.2)
  rw [wedgeRate_of_regionAmp hmp, ← Real.rpow_mul (by linarith), min_eq_left]
  exact Real.rpow_le_rpow_of_exponent_le hn (by
    have : γ / s * rBeta < γ := by rw [div_mul_eq_mul_div, div_lt_iff₀ hs]; nlinarith [hmp.2]
    linarith)

/-- Exact boundary matching at $m = n^{\gamma / s}$ (`1 ≤ n`, `0 < γ, s`). -/
theorem boundary_match_upper {rBeta γ s n : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hsup : IsSupercritical rBeta γ s) (hn : 1 ≤ n) :
    accelRate rBeta γ s n (n ^ (γ / s)) = n ^ (-γ) ∧
      n ^ (-γ) = wedgeRate rBeta γ s n (n ^ (γ / s)) ∧
      asymptoticRate rBeta γ s n (n ^ (γ / s)) = n ^ (-γ) := by
  have ha := accelRate_upper_boundary (rBeta := rBeta) (ne_of_supercritical hsup) hs.ne'
    (by linarith)
  have hw : wedgeRate rBeta γ s n (n ^ (γ / s)) = n ^ (-γ) :=
    ((isSupercritical_iff_regionApm_or_regionAmp rBeta γ s).mp hsup).elim
      (fun hpm ↦ wedgeRate_upper_boundary_of_regionApm hs.ne' hpm hn)
      (fun hmp ↦ wedgeRate_upper_boundary_of_regionAmp hγ hmp hn)
  exact ⟨ha, hw.symm, by simp [asymptoticRate_def, ha, hw]⟩

/-- Reparametrization identity in `regionApm` (`s ≠ 0, 0 < n, m`). -/
theorem accelRate_reparam_Apm {rBeta γ s n m u : ℝ}
    (hs : s ≠ 0) (hpm : regionApm rBeta γ s) (hn : 0 < n) (hm : 0 < m)
    (hrep : m ^ s = n ^ (u * γ + (1 - u) * s)) :
    accelRate rBeta γ s n m = n ^ (-(rBeta + u * (γ - rBeta))) := by
  have hγs : γ - s ≠ 0 := sub_ne_zero.mpr (by linarith [hpm.1, hpm.2])
  have hm_eq : m = n ^ ((u * γ + (1 - u) * s) / s) := by
    calc m = (m ^ s) ^ s⁻¹ := by rw [← Real.rpow_mul hm.le, mul_inv_cancel₀ hs, Real.rpow_one]
      _ = n ^ ((u * γ + (1 - u) * s) / s) := by rw [hrep, ← Real.rpow_mul hn.le, div_eq_mul_inv]
  rw [accelRate_def, hm_eq, ← Real.rpow_mul hn.le, ← Real.rpow_add hn]; congr 1; field_simp; ring

/-- Strict interior acceleration dominance in `regionApm` via `u ∈ (0, 1)`. -/
theorem accelRate_lt_wedgeRate_reparam_Apm {rBeta γ s n m u : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hn : 1 < n) (hm : 0 < m)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hrep : m ^ s = n ^ (u * γ + (1 - u) * s)) :
    accelRate rBeta γ s n m < wedgeRate rBeta γ s n m := by
  have hn_pos : 0 < n := by linarith
  rw [accelRate_reparam_Apm hs.ne' hpm hn_pos hm hrep, wedgeRate_of_regionApm hpm,
    show m ^ (-s) = n ^ (-(u * γ + (1 - u) * s)) by
      rw [Real.rpow_neg hm.le, hrep, ← Real.rpow_neg hn_pos.le], lt_min_iff]
  have := mul_pos hu.1 (by linarith [hpm.2] : 0 < γ - rBeta)
  have := mul_pos (by linarith [hu.2] : 0 < 1 - u) (by linarith [hpm.1] : 0 < rBeta - s)
  exact ⟨Real.rpow_lt_rpow_of_exponent_lt hn (by linarith),
    Real.rpow_lt_rpow_of_exponent_lt hn (by linarith)⟩

/-- Reparametrization identity in `regionAmp` (`γ ≠ 0, 0 < n, m`). -/
theorem accelRate_reparam_Amp {rBeta γ s n m u : ℝ}
    (hγ : γ ≠ 0) (hmp : regionAmp rBeta γ s) (hn : 0 < n) (hm : 0 < m)
    (hrep : n ^ γ = m ^ (u * s + (1 - u) * γ)) :
    accelRate rBeta γ s n m = m ^ (-(rBeta + u * (s - rBeta))) :=
  (accelRate_swap rBeta γ s n m).symm.trans
    (accelRate_reparam_Apm hγ (regionApm_iff.mpr hmp) hm hn hrep)

/-- Strict interior acceleration dominance in `regionAmp` via `u ∈ (0, 1)`. -/
theorem accelRate_lt_wedgeRate_reparam_Amp {rBeta γ s n m u : ℝ}
    (hγ : 0 < γ) (hmp : regionAmp rBeta γ s) (hm : 1 < m) (hn : 0 < n)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hrep : n ^ γ = m ^ (u * s + (1 - u) * γ)) :
    accelRate rBeta γ s n m < wedgeRate rBeta γ s n m := by
  rw [← accelRate_swap rBeta γ s n m, ← wedgeRate_swap rBeta γ s n m]
  exact accelRate_lt_wedgeRate_reparam_Apm hγ (regionApm_iff.mpr hmp) hm hn hu hrep

private lemma accelRate_lt_wedgeRate_strict_Apm {rBeta γ s n m : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hn : 1 < n) (hm : 0 < m)
    (hnm : n < m) (hmup : m < n ^ (γ / s)) :
    accelRate rBeta γ s n m < wedgeRate rBeta γ s n m := by
  have hn_pos : 0 < n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos hn
  have hgs : 0 < γ - s := by linarith [hpm.1, hpm.2]
  let u := (s * Real.log m - s * Real.log n) / ((γ - s) * Real.log n)
  have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos (by nlinarith [Real.log_lt_log hn_pos hnm])
    (mul_pos hgs hlogn), (div_lt_one (mul_pos hgs hlogn)).mpr (by
      have h1 : Real.log m < (γ / s) * Real.log n := by
        rw [← Real.log_rpow hn_pos]; exact Real.log_lt_log hm hmup
      have hlm : s * Real.log m < γ * Real.log n :=
        (mul_lt_mul_of_pos_left h1 hs).trans_eq (by field_simp [hs.ne'])
      linarith)⟩
  have hrep : m ^ s = n ^ (u * γ + (1 - u) * s) := by
    rw [← Real.log_injOn_pos.eq_iff (Real.rpow_pos_of_pos hm _) (Real.rpow_pos_of_pos hn_pos _),
      Real.log_rpow hm, Real.log_rpow hn_pos]; dsimp [u]; field_simp [hgs.ne', hlogn.ne']; ring
  exact accelRate_lt_wedgeRate_reparam_Apm hs hpm hn hm hu hrep

/-- Strict interior dominance without an explicit parameter `u` (`1 < n, m`). -/
theorem accelRate_lt_wedgeRate_of_strict_interior {rBeta γ s n m : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hn : 1 < n) (hm : 1 < m)
    (h : (regionApm rBeta γ s ∧ n < m ∧ m < n ^ (γ / s)) ∨
      (regionAmp rBeta γ s ∧ n ^ (γ / s) < m ∧ m < n)) :
    accelRate rBeta γ s n m < wedgeRate rBeta γ s n m := by
  rcases h with ⟨hpm, hnm, hmup⟩ | ⟨hmp, hmdn, hmn⟩
  · exact accelRate_lt_wedgeRate_strict_Apm hs hpm hn (by linarith) hnm hmup
  · have hm_lt : n < m ^ (s / γ) :=
      (by rw [← Real.rpow_mul (by linarith), show (γ / s) * (s / γ) = 1 by
          field_simp [hγ.ne', hs.ne'], Real.rpow_one] : n = (n ^ (γ / s)) ^ (s / γ)) ▸
        Real.rpow_lt_rpow (Real.rpow_pos_of_pos (by linarith) _).le hmdn (div_pos hs hγ)
    rw [← accelRate_swap rBeta γ s n m, ← wedgeRate_swap rBeta γ s n m]
    exact accelRate_lt_wedgeRate_strict_Apm hγ (regionApm_iff.mpr hmp) hm (by linarith) hmn hm_lt

/-- Globally on `1 ≤ n, 1 ≤ m` (`0 < γ, s`), `asymptoticRate ≤ wedgeRate`. -/
theorem asymptoticRate_le_wedgeRate {rBeta γ s n m : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    asymptoticRate rBeta γ s n m ≤ wedgeRate rBeta γ s n m := by
  by_cases hacc : isAccelRegimeReal rBeta γ s n m
  · rw [asymptoticRate_of_isAccelRegimeReal hacc]
    rcases eq_or_lt_of_le hn with rfl | hn1
    · have hm1 : m = 1 := by
        rcases hacc.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp only [Real.one_rpow] at h1 h2 <;> linarith
      subst hm1; simp [accelRate_def, wedgeRate_def]
    · rcases (isSupercritical_iff_regionApm_or_regionAmp rBeta γ s).mp hacc.2.2.1 with hpm | hmp
      · obtain ⟨h1, h2⟩ := (isAccelRegimeReal_iff_regionApm_of_one_le hs hpm hn).mp hacc
        rcases eq_or_lt_of_le h1 with rfl | hlt1
        · rw [(boundary_match_diag hacc.2.2.1 hn).1, (boundary_match_diag hacc.2.2.1 hn).2.1]
        · rcases eq_or_lt_of_le h2 with rfl | hlt2
          · rw [(boundary_match_upper hγ hs hacc.2.2.1 hn).1,
              (boundary_match_upper hγ hs hacc.2.2.1 hn).2.1]
          · exact (accelRate_lt_wedgeRate_of_strict_interior hγ hs hn1 (hn1.trans_le h1)
              (Or.inl ⟨hpm, hlt1, hlt2⟩)).le
      · obtain ⟨h1, h2⟩ := (isAccelRegimeReal_iff_regionAmp_of_one_le hγ hmp hn).mp hacc
        rcases eq_or_lt_of_le h2 with heq | hlt2
        · subst heq; rw [(boundary_match_diag hacc.2.2.1 hn).1,
            (boundary_match_diag hacc.2.2.1 hn).2.1]
        · rcases eq_or_lt_of_le h1 with heq | hlt1
          · rw [← heq, (boundary_match_upper hγ hs hacc.2.2.1 hn).1,
              (boundary_match_upper hγ hs hacc.2.2.1 hn).2.1]
          · exact (accelRate_lt_wedgeRate_of_strict_interior hγ hs hn1
              ((Real.one_lt_rpow hn1 (div_pos hγ hs)).trans_le h1) (Or.inr ⟨hmp, hlt1, hlt2⟩)).le
  · rw [asymptoticRate_of_not_isAccelRegimeReal hacc]

/-! #### Sample-size paths -/

/-- Linear path in $(\log n, \log m)$ coordinates: $\lambda \mapsto (B^{1-\lambda}, B^\lambda)$. -/
noncomputable def linearPath (B lam : ℝ) : ℝ × ℝ := (B ^ (1 - lam), B ^ lam)
/-- Definitional unfolding of `linearPath`. -/
lemma linearPath_def (B lam : ℝ) : linearPath B lam = (B ^ (1 - lam), B ^ lam) := rfl

/-- Fixed-budget path ($n + m = B$): $\lambda \mapsto ((1 - \lambda)B, \lambda B)$. -/
def fixedBudgetPath (B lam : ℝ) : ℝ × ℝ := ((1 - lam) * B, lam * B)
/-- Definitional unfolding of `fixedBudgetPath`. -/
lemma fixedBudgetPath_def (B lam : ℝ) :
    fixedBudgetPath B lam = ((1 - lam) * B, lam * B) := rfl

/-- Along `linearPath B lam` (`0 < B`), $\log n + \log m = \log B$. -/
lemma linearPath_log_sum {B : ℝ} (hB : 0 < B) (lam : ℝ) :
    Real.log (linearPath B lam).1 + Real.log (linearPath B lam).2 = Real.log B := by
  simp only [linearPath_def, Real.log_rpow hB]; ring

/-- Along `fixedBudgetPath B lam`, $n + m = B$. -/
lemma fixedBudgetPath_add (B lam : ℝ) :
    (fixedBudgetPath B lam).1 + (fixedBudgetPath B lam).2 = B := by
  simp only [fixedBudgetPath_def]; ring

private lemma rpow_le_rpow_linear_iff {γ s B lam : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hB : 1 < B) :
    (B ^ lam ≤ (B ^ (1 - lam)) ^ (γ / s) ↔ lam ≤ γ / (γ + s)) ∧
      ((B ^ (1 - lam)) ^ (γ / s) ≤ B ^ lam ↔ γ / (γ + s) ≤ lam) := by
  rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ B), Real.rpow_le_rpow_left_iff hB,
    Real.rpow_le_rpow_left_iff hB, le_div_iff₀ (by linarith : 0 < γ + s),
    div_le_iff₀ (by linarith : 0 < γ + s)]
  refine ⟨⟨fun h ↦ by
      have := mul_le_mul_of_nonneg_right h hs.le
      rw [mul_assoc, div_mul_cancel₀ _ hs.ne'] at this; linarith,
    fun h ↦ by rw [mul_div_assoc', le_div_iff₀ hs]; linarith⟩,
   ⟨fun h ↦ by
      have := mul_le_mul_of_nonneg_right h hs.le
      rw [mul_assoc, div_mul_cancel₀ _ hs.ne'] at this; linarith,
    fun h ↦ by rw [mul_div_assoc', div_le_iff₀ hs]; linarith⟩⟩

/-- Acceleration regime along `linearPath B lam` in `regionApm` (`1 < B, 0 < s`). -/
theorem isAccelRegimeReal_linearPath_iff_Apm {rBeta γ s B lam : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hB : 1 < B) :
    isAccelRegimeReal rBeta γ s (linearPath B lam).1 (linearPath B lam).2 ↔
      lam ∈ Set.Icc (1 / 2 : ℝ) (γ / (γ + s)) := by
  have hγ : 0 < γ := hs.trans (hpm.1.trans hpm.2)
  have h1 : B ^ (1 - lam) ≤ B ^ lam ↔ 1 / 2 ≤ lam := by
    rw [Real.rpow_le_rpow_left_iff hB]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 := rpow_le_rpow_linear_iff (B := B) (lam := lam) hs hγ hB
  simp only [linearPath_def, isAccelRegimeReal_iff, hγ, hs,
    (isSupercritical_iff_regionApm_or_regionAmp rBeta γ s).mpr (Or.inl hpm), true_and, Set.mem_Icc]
  refine ⟨fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ ⟨h1.mp ha, h2.1.mp hb⟩) fun ⟨ha, hb⟩ ↦ ?_,
    fun ⟨ha, hb⟩ ↦ Or.inl ⟨h1.mpr ha, h2.1.mpr hb⟩⟩
  have : 1 / 2 < γ / (γ + s) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith [hpm.1, hpm.2]
  linarith [(Real.rpow_le_rpow_left_iff hB).mp hb, h2.2.mp ha]

/-- Acceleration regime along `linearPath B lam` in `regionAmp` (`1 < B, 0 < γ`). -/
theorem isAccelRegimeReal_linearPath_iff_Amp {rBeta γ s B lam : ℝ}
    (hγ : 0 < γ) (hmp : regionAmp rBeta γ s) (hB : 1 < B) :
    isAccelRegimeReal rBeta γ s (linearPath B lam).1 (linearPath B lam).2 ↔
      lam ∈ Set.Icc (γ / (γ + s)) (1 / 2 : ℝ) := by
  have hs : 0 < s := hγ.trans (hmp.1.trans hmp.2)
  have h1 : B ^ lam ≤ B ^ (1 - lam) ↔ lam ≤ 1 / 2 := by
    rw [Real.rpow_le_rpow_left_iff hB]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 := rpow_le_rpow_linear_iff (B := B) (lam := lam) hs hγ hB
  simp only [linearPath_def, isAccelRegimeReal_iff, hγ, hs,
    (isSupercritical_iff_regionApm_or_regionAmp rBeta γ s).mpr (Or.inr hmp), true_and, Set.mem_Icc]
  refine ⟨fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ ?_) (fun ⟨ha, hb⟩ ↦ ⟨h2.2.mp ha, h1.mp hb⟩),
    fun ⟨ha, hb⟩ ↦ Or.inr ⟨h2.2.mpr ha, h1.mpr hb⟩⟩
  have : γ / (γ + s) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith [hmp.1, hmp.2]
  linarith [(Real.rpow_le_rpow_left_iff hB).mp ha, h2.1.mp hb]

private lemma log_min_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h <;> [rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)];
    rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]]

/-- Log-rate formula for `wedgeRate` along `linearPath B lam` (`1 ≤ B`). -/
theorem log_wedgeRate_linearPath {rBeta γ s B : ℝ} (hB : 1 ≤ B) (lam : ℝ) :
    Real.log (wedgeRate rBeta γ s (linearPath B lam).1 (linearPath B lam).2) =
      Real.log B * min (-min γ rBeta * (1 - lam)) (-min s rBeta * lam) := by
  have hB_pos : 0 < B := by linarith
  rw [linearPath_def, wedgeRate_def, log_min_eq
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hB_pos _) _)
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hB_pos _) _),
    ← Real.rpow_mul hB_pos.le, ← Real.rpow_mul hB_pos.le, Real.log_rpow hB_pos,
    Real.log_rpow hB_pos, mul_min_of_nonneg _ _ (Real.log_nonneg hB)]
  ring_nf

/-- Log-rate formula for `accelRate` along `linearPath B lam` (`0 < B`). -/
theorem log_accelRate_linearPath {rBeta γ s B : ℝ} (hB : 0 < B) (lam : ℝ) :
    Real.log (accelRate rBeta γ s (linearPath B lam).1 (linearPath B lam).2) =
      Real.log B * (-(γ * (rBeta - s) / (γ - s)) * (1 - lam) -
        (s * (γ - rBeta) / (γ - s)) * lam) := by
  rw [linearPath_def, accelRate_def, Real.log_mul
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hB _) _).ne'
      (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hB _) _).ne',
    ← Real.rpow_mul hB.le, ← Real.rpow_mul hB.le, Real.log_rpow hB, Real.log_rpow hB]; ring

private lemma linearPath_Apm_diffs {rBeta γ s B : ℝ} (hs : 0 < s) (hpm : regionApm rBeta γ s)
    (hB : 1 < B) (lam : ℝ) :
    0 < Real.log B * (s * (γ - rBeta) / (γ - s)) ∧ 0 < Real.log B * ((rBeta - s) / (γ - s)) ∧
      Real.log B * (-rBeta * (1 - lam)) - Real.log B * (-(γ * (rBeta - s) / (γ - s)) *
        (1 - lam) - (s * (γ - rBeta) / (γ - s)) * lam) =
        Real.log B * (s * (γ - rBeta) / (γ - s)) * (2 * lam - 1) ∧
      Real.log B * (-(γ * (rBeta - s) / (γ - s)) * (1 - lam) -
        (s * (γ - rBeta) / (γ - s)) * lam) - Real.log B * (-s * lam) =
        Real.log B * ((rBeta - s) / (γ - s)) * ((γ + s) * lam - γ) ∧
      Real.log B * (-rBeta * (1 - lam)) - Real.log B * (-s * lam) =
        Real.log B * ((rBeta + s) * lam - rBeta) := by
  have hlog_pos : 0 < Real.log B := Real.log_pos hB
  have hgs_pos : 0 < γ - s := by linarith [hpm.1, hpm.2]
  refine ⟨mul_pos hlog_pos (div_pos (mul_pos hs (by linarith [hpm.2])) hgs_pos),
    mul_pos hlog_pos (div_pos (by linarith [hpm.1]) hgs_pos),
    by field_simp [hgs_pos.ne']; ring, by field_simp [hgs_pos.ne']; ring, by ring⟩

/-- In `regionApm` (`0 < s, 1 < B`), `log (asymptoticRate ... (linearPath B lam))` is the
pointwise minimum of the three affine log-rate branches. -/
theorem log_asymptoticRate_linearPath_eq_min_Apm {rBeta γ s B : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hB : 1 < B) (lam : ℝ) :
    Real.log (asymptoticRate rBeta γ s (linearPath B lam).1 (linearPath B lam).2) =
      min (Real.log B * (-rBeta * (1 - lam)))
        (min (Real.log B * (-(γ * (rBeta - s) / (γ - s)) * (1 - lam) -
            (s * (γ - rBeta) / (γ - s)) * lam))
          (Real.log B * (-s * lam))) := by
  have hB_pos : 0 < B := by linarith
  have hlog_pos : 0 < Real.log B := Real.log_pos hB
  have hgam_s_pos : 0 < γ + s := by linarith [hs, hpm.1, hpm.2]
  obtain ⟨hc1, hc2, h12, h23, h13⟩ := linearPath_Apm_diffs hs hpm hB lam
  by_cases hacc : isAccelRegimeReal rBeta γ s (linearPath B lam).1 (linearPath B lam).2
  · rw [asymptoticRate_of_isAccelRegimeReal hacc, log_accelRate_linearPath hB_pos]
    have hmem := (isAccelRegimeReal_linearPath_iff_Apm hs hpm hB).mp hacc
    exact le_antisymm (le_min (sub_nonneg.mp (h12 ▸ mul_nonneg hc1.le (by linarith [hmem.1])))
      (le_min le_rfl (sub_nonpos.mp (h23 ▸ mul_nonpos_of_nonneg_of_nonpos hc2.le
        (by have := (le_div_iff₀ hgam_s_pos).mp hmem.2; linarith)))))
      (min_le_of_right_le (min_le_left _ _))
  · rw [asymptoticRate_of_not_isAccelRegimeReal hacc, log_wedgeRate_linearPath hB.le,
      min_eq_right hpm.2.le, min_eq_left hpm.1.le,
      mul_min_of_nonneg (-rBeta * (1 - lam)) (-s * lam) hlog_pos.le]
    rcases lt_or_ge lam (1 / 2 : ℝ) with hlam | hlam
    · have hf13 := sub_neg.mp (h13 ▸ mul_neg_of_pos_of_neg hlog_pos
        (by nlinarith [hs, hpm.1] : (rBeta + s) * lam - rBeta < 0))
      rw [min_eq_left hf13.le]
      exact le_antisymm (le_min le_rfl (le_min (sub_neg.mp (h12 ▸ mul_neg_of_pos_of_neg hc1
        (by linarith : 2 * lam - 1 < 0))).le hf13.le)) (min_le_left _ _)
    · have hgt : γ / (γ + s) < lam := by
        by_contra! hle
        exact ((isAccelRegimeReal_linearPath_iff_Apm hs hpm hB).not.mp hacc) ⟨hlam, hle⟩
      have hf32 := sub_pos.mp (h23 ▸ mul_pos hc2
        (by have := (div_lt_iff₀ hgam_s_pos).mp hgt; linarith : 0 < (γ + s) * lam - γ))
      have hsum_pos : 0 < rBeta + s := by linarith [hs, hpm.1]
      have hstep : rBeta / (rBeta + s) < γ / (γ + s) := by
        rw [div_lt_div_iff₀ hsum_pos hgam_s_pos]; nlinarith [hpm.2, hs]
      have hf31 := sub_pos.mp (h13 ▸ mul_pos hlog_pos (by
        have := (div_lt_iff₀ hsum_pos).mp (hstep.trans hgt)
        linarith : (rBeta + s) * lam - rBeta > 0))
      rw [min_eq_right hf31.le]
      exact le_antisymm (le_min hf31.le (le_min hf32.le le_rfl))
        (min_le_of_right_le (min_le_right _ _))

private lemma concaveOn_affine (c d : ℝ) : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ c * x + d) :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ (by
    simp only [smul_eq_mul]
    have h1 : a * (c * x + d) + b * (c * y + d) = c * (a * x + b * y) + d * (a + b) := by ring
    rw [hab, mul_one] at h1; exact h1.le)⟩

/-- Along `linearPath B lam` (`1 ≤ B`), `lam ↦ Real.log (wedgeRate ...)` is concave on `[0, 1]`. -/
theorem concaveOn_log_wedgeRate_linearPath {rBeta γ s B : ℝ} (hB : 1 ≤ B) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun lam ↦ Real.log (wedgeRate rBeta γ s (linearPath B lam).1 (linearPath B lam).2)) := by
  refine (((concaveOn_affine (Real.log B * min γ rBeta) (-(Real.log B * min γ rBeta))).inf
    (concaveOn_affine (-(Real.log B * min s rBeta)) 0)).subset
    (Set.subset_univ _) (convex_Icc 0 1)).congr fun lam _ ↦ ?_
  rw [log_wedgeRate_linearPath hB, mul_min_of_nonneg (-min γ rBeta * (1 - lam))
    (-min s rBeta * lam) (Real.log_nonneg hB)]
  change min _ _ = _; congr 1 <;> ring

/-- Along `linearPath B lam` in `regionApm` (`0 < s, 1 < B`),
`lam ↦ Real.log (asymptoticRate ...)` is concave and continuous on `[0, 1]`. -/
theorem concaveOn_and_continuousOn_log_asymptoticRate_linearPath_Apm {rBeta γ s B : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hB : 1 < B) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1)
        (fun lam ↦ Real.log (asymptoticRate rBeta γ s (linearPath B lam).1 (linearPath B lam).2)) ∧
      ContinuousOn
        (fun lam ↦ Real.log (asymptoticRate rBeta γ s (linearPath B lam).1 (linearPath B lam).2))
        (Set.Icc (0 : ℝ) 1) := by
  let f1 : ℝ → ℝ := fun lam ↦ Real.log B * (-rBeta * (1 - lam))
  let f2 : ℝ → ℝ := fun lam ↦
    Real.log B * (-(γ * (rBeta - s) / (γ - s)) * (1 - lam) - (s * (γ - rBeta) / (γ - s)) * lam)
  let f3 : ℝ → ℝ := fun lam ↦ Real.log B * (-s * lam)
  have heq : Set.EqOn
      (fun lam ↦ Real.log (asymptoticRate rBeta γ s (linearPath B lam).1 (linearPath B lam).2))
      (fun lam ↦ min (f1 lam) (min (f2 lam) (f3 lam))) (Set.Icc 0 1) := fun lam _ ↦
    log_asymptoticRate_linearPath_eq_min_Apm hs hpm hB lam
  exact ⟨((((concaveOn_affine (Real.log B * rBeta) (-(Real.log B * rBeta))).congr
      fun lam _ ↦ by dsimp [f1]; ring).inf
    (((concaveOn_affine (Real.log B * (γ * (rBeta - s) / (γ - s) - s * (γ - rBeta) / (γ - s)))
        (-(Real.log B * (γ * (rBeta - s) / (γ - s))))).congr fun lam _ ↦ by dsimp [f2]; ring).inf
      ((concaveOn_affine (-(Real.log B * s)) 0).congr fun lam _ ↦ by dsimp [f3]; ring))).subset
      (Set.subset_univ _) (convex_Icc 0 1)).congr heq.symm,
    (((by fun_prop : Continuous f1).min
      ((by fun_prop : Continuous f2).min (by fun_prop : Continuous f3))).continuousOn).congr heq⟩

/-- Strict interior dominance along `linearPath` in `regionApm` (`lam ∈ (1/2, γ/(γ+s))`). -/
theorem accelRate_lt_wedgeRate_linearPath_Apm {rBeta γ s B lam : ℝ}
    (hs : 0 < s) (hpm : regionApm rBeta γ s) (hB : 1 < B)
    (hlam : lam ∈ Set.Ioo (1 / 2 : ℝ) (γ / (γ + s))) :
    accelRate rBeta γ s (linearPath B lam).1 (linearPath B lam).2 <
      wedgeRate rBeta γ s (linearPath B lam).1 (linearPath B lam).2 := by
  have hB_pos : 0 < B := by linarith
  have hgam_s_pos : 0 < γ + s := by linarith [hs, hpm.1, hpm.2]
  have ha1 : 0 < (linearPath B lam).1 := Real.rpow_pos_of_pos hB_pos _
  have ha2 : 0 < (linearPath B lam).2 := Real.rpow_pos_of_pos hB_pos _
  rw [← Real.log_lt_log_iff (accelRate_pos ha1 ha2) (wedgeRate_pos ha1 ha2),
    log_accelRate_linearPath hB_pos, log_wedgeRate_linearPath hB.le, min_eq_right hpm.2.le,
    min_eq_left hpm.1.le, mul_min_of_nonneg (-rBeta * (1 - lam)) (-s * lam)
      (Real.log_nonneg hB.le), lt_min_iff]
  obtain ⟨hc1, hc2, h12, h23, _⟩ := linearPath_Apm_diffs hs hpm hB lam
  exact ⟨sub_pos.mp (h12 ▸ mul_pos hc1 (by linarith [hlam.1] : 0 < 2 * lam - 1)),
    sub_neg.mp (h23 ▸ mul_neg_of_pos_of_neg hc2
      (by have := (lt_div_iff₀ hgam_s_pos).mp hlam.2; linarith : (γ + s) * lam - γ < 0))⟩

/-- In $(\log n, \log m)$ coordinates, $x \mapsto \log(B - e^x)$ is strictly concave on
`{x | Real.exp x < B}`. -/
theorem strictConcaveOn_fixedBudget_logCurve (B : ℝ) :
    StrictConcaveOn ℝ {x : ℝ | Real.exp x < B} (fun x ↦ Real.log (B - Real.exp x)) := by
  have hconv : Convex ℝ {x : ℝ | Real.exp x < B} := by
    by_cases hB : 0 < B
    · exact (show {x : ℝ | Real.exp x < B} = Set.Iio (Real.log B) by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
        rw [← Real.exp_log hB, Real.exp_lt_exp, Real.exp_log hB]).symm ▸ convex_Iio _
    · exact (show {x : ℝ | Real.exp x < B} = ∅ by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (le_of_not_gt hB).trans (Real.exp_pos x).le).symm ▸ convex_empty
  refine ⟨hconv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hexp := strictConvexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) hxy ha hb hab
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.mpr hx) (sub_pos.mpr hy)
    ha.le hb.le hab
  simp only [smul_eq_mul] at hexp hconc
  exact hconc.trans_lt (Real.log_lt_log (add_pos (mul_pos ha (sub_pos.mpr hx))
    (mul_pos hb (sub_pos.mpr hy))) (by
      rw [show a * (B - Real.exp x) + b * (B - Real.exp y) =
        (a + b) * B - (a * Real.exp x + b * Real.exp y) by ring, hab, one_mul]; linarith))

/-- Log-rate formula for `wedgeRate` along `fixedBudgetPath B lam` (`0 < B, lam ∈ (0, 1)`). -/
theorem log_wedgeRate_fixedBudgetPath {rBeta γ s B lam : ℝ}
    (hB : 0 < B) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (wedgeRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2) =
      min (-min γ rBeta * Real.log ((1 - lam) * B)) (-min s rBeta * Real.log (lam * B)) := by
  have hn_pos : 0 < (1 - lam) * B := mul_pos (by linarith [hlam.2]) hB
  rw [fixedBudgetPath_def, wedgeRate_def,
    log_min_eq (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos (mul_pos hlam.1 hB) _),
    Real.log_rpow hn_pos, Real.log_rpow (mul_pos hlam.1 hB)]

/-- Log-rate formula for `accelRate` along `fixedBudgetPath B lam` (`0 < B, lam ∈ (0, 1)`). -/
theorem log_accelRate_fixedBudgetPath {rBeta γ s B lam : ℝ}
    (hB : 0 < B) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (accelRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2) =
      -(γ * (rBeta - s) / (γ - s)) * Real.log ((1 - lam) * B) -
        (s * (γ - rBeta) / (γ - s)) * Real.log (lam * B) := by
  have hn_pos : 0 < (1 - lam) * B := mul_pos (by linarith [hlam.2]) hB
  have hm_pos : 0 < lam * B := mul_pos hlam.1 hB
  rw [fixedBudgetPath_def, accelRate_def,
    Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne' (Real.rpow_pos_of_pos hm_pos _).ne',
    Real.log_rpow hn_pos, Real.log_rpow hm_pos]; ring

private lemma strictConcaveOn_log_one_sub_Ioo :
    StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (fun lam ↦ Real.log (1 - lam)) := by
  refine ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  dsimp only
  rw [show 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) by simp only [smul_eq_mul]; linarith]
  exact strictConcaveOn_log_Ioi.2 (show (0 : ℝ) < 1 - x by linarith [hx.2])
    (show (0 : ℝ) < 1 - y by linarith [hy.2]) (fun h ↦ hxy (by linarith)) ha hb hab

/-- Strict convexity of `lam ↦ Real.log (accelRate ... (fixedBudgetPath B lam))` on `(0, 1)`. -/
theorem strictConvexOn_log_accelRate_fixedBudgetPath {rBeta γ s B : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hsup : IsSupercritical rBeta γ s) (hB : 0 < B) :
    StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1)
      (fun lam ↦ Real.log (accelRate rBeta γ s (fixedBudgetPath B lam).1
        (fixedBudgetPath B lam).2)) := by
  have hw := accelWeight_mem_Ioo hsup
  set A := γ * ((rBeta - s) / (γ - s))
  set C := s * ((γ - rBeta) / (γ - s))
  have h1 : StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun lam ↦ -A * Real.log (1 - lam)) :=
    ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ (by
      have hlt := strictConcaveOn_log_one_sub_Ioo.2 hx hy hxy ha hb hab
      simp only [smul_eq_mul] at hlt ⊢; nlinarith [mul_pos hγ hw.1])⟩
  have h2 : StrictConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun lam ↦ -C * Real.log lam) :=
    ⟨convex_Ioo 0 1, fun x hx y hy hxy a b ha hb hab ↦ (by
      have hlt := (strictConcaveOn_log_Ioi.subset Set.Ioo_subset_Ioi_self
        (convex_Ioo 0 1)).2 hx hy hxy ha hb hab
      simp only [smul_eq_mul] at hlt ⊢; nlinarith [mul_pos hs hw.2.2.1])⟩
  refine ((h1.add h2).add_const (-(A + C) * Real.log B)).congr fun lam hlam ↦ ?_
  rw [log_accelRate_fixedBudgetPath hB hlam, Real.log_mul (by linarith [hlam.2] : 1 - lam ≠ 0)
    hB.ne', Real.log_mul hlam.1.ne' hB.ne']; dsimp [A, C]; ring

private lemma neg_log_combo_strictMonoOn {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    StrictMonoOn (fun l ↦ -A * Real.log (1 - l) - C * Real.log l)
      (Set.Ico (C / (A + C)) 1) := by
  intro l1 hl1 l2 hl2 hlt; dsimp only
  have hl1_0 : 0 < l1 := (div_pos hC (by linarith)).trans_le hl1.1
  have hl2_0 : 0 < l2 := hl1_0.trans hlt
  have h1l1 : 0 < 1 - l1 := by linarith [hl1.2]
  have h1l2 : 0 < 1 - l2 := by linarith [hl2.2]
  have hlog1 : (l2 - l1) / (1 - l1) < Real.log ((1 - l1) / (1 - l2)) := by
    have h1 := Real.log_lt_sub_one_of_pos (div_pos h1l2 h1l1)
      ((div_lt_one h1l1).mpr (by linarith)).ne
    rw [Real.log_div h1l2.ne' h1l1.ne'] at h1; rw [Real.log_div h1l1.ne' h1l2.ne']
    rw [show (l2 - l1) / (1 - l1) = -((1 - l2) / (1 - l1) - 1) by field_simp [h1l1.ne']; ring]
    linarith
  have hlog2 : Real.log (l2 / l1) < (l2 - l1) / l1 := by
    simpa [show l2 / l1 - 1 = (l2 - l1) / l1 by field_simp [hl1_0.ne']] using
      Real.log_lt_sub_one_of_pos (div_pos hl2_0 hl1_0) (one_lt_div hl1_0 |>.mpr hlt).ne'
  have hsc : C / l1 ≤ A / (1 - l1) := by
    rw [div_le_div_iff₀ hl1_0 h1l1]
    have := (div_le_iff₀ (by linarith : 0 < A + C)).mp hl1.1; linarith
  have h3 : C * ((l2 - l1) / l1) ≤ A * ((l2 - l1) / (1 - l1)) :=
    (by ring : C * ((l2 - l1) / l1) = (l2 - l1) * (C / l1)) ▸
      (mul_le_mul_of_nonneg_left hsc (by linarith)).trans_eq (by ring)
  have hA1 := mul_lt_mul_of_pos_left hlog1 hA; have hC2 := mul_lt_mul_of_pos_left hlog2 hC
  rw [Real.log_div h1l1.ne' h1l2.ne'] at hA1; rw [Real.log_div hl2_0.ne' hl1_0.ne'] at hC2
  linarith [hA1, hC2, h3]

private lemma neg_log_combo_strictAntiOn {A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    StrictAntiOn (fun l ↦ -A * Real.log (1 - l) - C * Real.log l)
      (Set.Ioc 0 (C / (A + C))) := fun l1 hl1 l2 hl2 hlt ↦ by
  have h1 := neg_log_combo_strictMonoOn hC hA
    ⟨by rw [div_le_iff₀ (by linarith : 0 < C + A)]
        have := (le_div_iff₀ (by linarith : 0 < A + C)).mp hl2.2; linarith, by linarith [hl2.1]⟩
    ⟨by rw [div_le_iff₀ (by linarith : 0 < C + A)]
        have := (le_div_iff₀ (by linarith : 0 < A + C)).mp hl1.2; linarith, by linarith [hl1.1]⟩
    (by linarith : 1 - l2 < 1 - l1)
  dsimp only at h1 ⊢; simp only [sub_sub_cancel] at h1; linarith

/-- Strict monotonicity and unique global minimizer of `log (accelRate ... (fixedBudgetPath B lam))`
on `(0, 1)` at $\lambda_{\mathrm{opt}} = s(\gamma - r_\beta) / (r_\beta (\gamma - s))$. -/
theorem log_accelRate_fixedBudgetPath_mono_and_min {rBeta γ s B : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hsup : IsSupercritical rBeta γ s) (hB : 0 < B) :
    let lamOpt := s * (γ - rBeta) / (rBeta * (γ - s))
    lamOpt ∈ Set.Ioo (0 : ℝ) 1 ∧
      StrictAntiOn (fun lam ↦ Real.log (accelRate rBeta γ s (fixedBudgetPath B lam).1
        (fixedBudgetPath B lam).2)) (Set.Ioc 0 lamOpt) ∧
      StrictMonoOn (fun lam ↦ Real.log (accelRate rBeta γ s (fixedBudgetPath B lam).1
        (fixedBudgetPath B lam).2)) (Set.Ico lamOpt 1) ∧
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, lam ≠ lamOpt →
        Real.log (accelRate rBeta γ s (fixedBudgetPath B lamOpt).1
          (fixedBudgetPath B lamOpt).2) <
        Real.log (accelRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2) := by
  dsimp only
  have hw := accelWeight_mem_Ioo hsup
  set A := γ * ((rBeta - s) / (γ - s))
  set C := s * ((γ - rBeta) / (γ - s))
  have hA : 0 < A := mul_pos hγ hw.1
  have hC : 0 < C := mul_pos hs hw.2.2.1
  have hAC : A + C = rBeta := accel_log_exponents_add (ne_of_supercritical hsup)
  set lamOpt := s * (γ - rBeta) / (rBeta * (γ - s))
  have hopt_eq : lamOpt = C / (A + C) := by
    rw [hAC]; dsimp [lamOpt, C]; field_simp [(by linarith : 0 < rBeta).ne',
      sub_ne_zero.mpr (ne_of_supercritical hsup)]
  have hopt_mem : lamOpt ∈ Set.Ioo (0 : ℝ) 1 :=
    hopt_eq ▸ ⟨div_pos hC (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hrewrite : ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
      Real.log (accelRate rBeta γ s (fixedBudgetPath B lam).1 (fixedBudgetPath B lam).2) =
        (-A * Real.log (1 - lam) - C * Real.log lam) - rBeta * Real.log B := fun lam hl ↦ by
    rw [log_accelRate_fixedBudgetPath hB hl, Real.log_mul (by linarith [hl.2] : 1 - lam ≠ 0)
      hB.ne', Real.log_mul hl.1.ne' hB.ne', show γ * (rBeta - s) / (γ - s) = A by dsimp [A]; ring,
      show s * (γ - rBeta) / (γ - s) = C by dsimp [C]; ring, ← hAC]; ring
  have hanti : StrictAntiOn (fun lam ↦ Real.log (accelRate rBeta γ s (fixedBudgetPath B lam).1
      (fixedBudgetPath B lam).2)) (Set.Ioc 0 lamOpt) := fun l1 hl1 l2 hl2 hlt ↦ by
    dsimp only; rw [hrewrite l1 ⟨hl1.1, hl1.2.trans_lt hopt_mem.2⟩,
      hrewrite l2 ⟨hl1.1.trans hlt, hl2.2.trans_lt hopt_mem.2⟩]
    linarith [neg_log_combo_strictAntiOn hA hC (hopt_eq ▸ hl1) (hopt_eq ▸ hl2) hlt]
  have hmono : StrictMonoOn (fun lam ↦ Real.log (accelRate rBeta γ s (fixedBudgetPath B lam).1
      (fixedBudgetPath B lam).2)) (Set.Ico lamOpt 1) := fun l1 hl1 l2 hl2 hlt ↦ by
    dsimp only; rw [hrewrite l1 ⟨hopt_mem.1.trans_le hl1.1, hl1.2⟩,
      hrewrite l2 ⟨hopt_mem.1.trans_le (hl1.1.trans hlt.le), hl2.2⟩]
    linarith [neg_log_combo_strictMonoOn hA hC (hopt_eq ▸ hl1) (hopt_eq ▸ hl2) hlt]
  refine ⟨hopt_mem, hanti, hmono, fun lam hlam hne ↦ (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ hanti ⟨hlam.1, hlt.le⟩ ⟨hopt_mem.1, le_rfl⟩ hlt)
    (fun hgt ↦ hmono ⟨le_rfl, hopt_mem.2⟩ ⟨hgt.le, hlam.2⟩ hgt)⟩

/-- Along `fixedBudgetPath B lam` (`0 < B`), the source wedge log-rate is strictly increasing
(`0 < min γ rBeta`) and the target wedge log-rate is strictly decreasing (`0 < min s rBeta`). -/
theorem wedge_factors_monotone_fixedBudgetPath {rBeta γ s B : ℝ} (hB : 0 < B) :
    (0 < min γ rBeta →
      StrictMonoOn (fun lam ↦ -min γ rBeta * Real.log ((1 - lam) * B)) (Set.Ioo 0 1)) ∧
    (0 < min s rBeta →
      StrictAntiOn (fun lam ↦ -min s rBeta * Real.log (lam * B)) (Set.Ioo 0 1)) :=
  ⟨fun hpos l1 hl1 l2 hl2 hlt ↦ by
      have := Real.log_lt_log (mul_pos (by linarith [hl2.2]) hB)
        (by nlinarith : (1 - l2) * B < (1 - l1) * B)
      nlinarith,
   fun hpos l1 hl1 l2 hl2 hlt ↦ by
      have := Real.log_lt_log (mul_pos hl1.1 hB) (by nlinarith : l1 * B < l2 * B); nlinarith⟩

end BoundaryAndPaths

/-! ### 4. Pointwise interpolation heuristic and polynomial-pole tuning -/

section HeuristicAndPolynomialPole

/-- Pointwise lower bound: for `0 < a, b` and `t ∈ [0, 1]`, `min a b ≤ a ^ t * b ^ (1 - t)`. -/
theorem min_le_rpow_interp {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    min a b ≤ a ^ t * b ^ (1 - t) :=
  (by rw [← Real.rpow_add (lt_min ha hb), add_sub_cancel, Real.rpow_one] :
    min a b = (min a b) ^ t * (min a b) ^ (1 - t)).trans_le (mul_le_mul
    (Real.rpow_le_rpow (lt_min ha hb).le (min_le_left _ _) ht.1)
    (Real.rpow_le_rpow (lt_min ha hb).le (min_le_right _ _) (by linarith [ht.2]))
    (Real.rpow_nonneg (lt_min ha hb).le _) (Real.rpow_nonneg ha.le _))

/-- Greatest lower bound characterization of the pointwise interpolation identity (`0 < a, b`). -/
theorem isGLB_rpow_interp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsGLB ((fun t : ℝ ↦ a ^ t * b ^ (1 - t)) '' Set.Icc 0 1) (min a b) := by
  refine ⟨fun y ⟨t, ht, h⟩ ↦ h ▸ min_le_rpow_interp ha hb ht, fun z hz ↦ ?_⟩
  rcases le_total a b with h | h <;>
    [rw [min_eq_left h]; rw [min_eq_right h]] <;>
    [exact hz ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩; exact hz ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩]

/-- `sInf` form of $\min(a, b) = \inf_{\lambda \in [0, 1]} a^\lambda b^{1-\lambda}$ (`0 < a,
b`). -/
theorem min_eq_sInf_rpow_interp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b = sInf ((fun t : ℝ ↦ a ^ t * b ^ (1 - t)) '' Set.Icc 0 1) :=
  (isGLB_rpow_interp ha hb).csInf_eq (Set.Nonempty.image _ ⟨0, ⟨le_rfl, zero_le_one⟩⟩) |>.symm

/-- Subtype `iInf` form of the pointwise interpolation identity on `Set.Icc (0 : ℝ) 1`. -/
theorem min_eq_iInf_rpow_interp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min a b = ⨅ t : Set.Icc (0 : ℝ) 1, a ^ (t : ℝ) * b ^ (1 - (t : ℝ)) := by
  rw [min_eq_sInf_rpow_interp ha hb]; congr 1; ext y; simp [Set.mem_image, Set.mem_range]

/-- Extended-real `iInf` form of the pointwise interpolation identity on `Set.Icc (0 : ℝ) 1`. -/
theorem ennreal_min_eq_iInf_rpow_interp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ENNReal.ofReal (min a b) =
      ⨅ t ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal (a ^ t * b ^ (1 - t)) := by
  refine le_antisymm (le_iInf₂ fun t ht ↦ ENNReal.ofReal_le_ofReal (min_le_rpow_interp ha hb ht))
    ?_
  rcases le_total a b with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;>
    [exact (iInf₂_le (1 : ℝ) ⟨zero_le_one, le_rfl⟩).trans_eq (by simp);
      exact (iInf₂_le (0 : ℝ) ⟨le_rfl, zero_le_one⟩).trans_eq (by simp)]

/-- Pointwise heuristic interpolation bound for any real exponent `rBeta`. -/
theorem pointwise_rpow_interp_bound {np mq rBeta t : ℝ}
    (hnp : 0 < np) (hmq : 0 < mq) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    min (np ^ (-rBeta)) (mq ^ (-rBeta)) ≤ np ^ (-t * rBeta) * mq ^ (-(1 - t) * rBeta) := by
  have h := min_le_rpow_interp (Real.rpow_pos_of_pos hnp (-rBeta))
    (Real.rpow_pos_of_pos hmq (-rBeta)) ht
  rw [← Real.rpow_mul hnp.le, ← Real.rpow_mul hmq.le] at h
  simpa [show -rBeta * t = -t * rBeta by ring,
    show -rBeta * (1 - t) = -(1 - t) * rBeta by ring] using h

/-- Target-dominated set $E_- = \{x \mid n p(x) < \tau^{-1} m q(x)\}$. -/
def heuristicRegionMinus {X : Type*} (n m : ℝ) (p q : X → ℝ) (τ : ℝ) : Set X :=
  {x | n * p x < τ⁻¹ * (m * q x)}

/-- Balanced comparability set $E_\tau = \{x \mid \tau^{-1} m q(x) \le n p(x) \le \tau m q(x)\}$.
-/
def heuristicRegionTau {X : Type*} (n m : ℝ) (p q : X → ℝ) (τ : ℝ) : Set X :=
  {x | τ⁻¹ * (m * q x) ≤ n * p x ∧ n * p x ≤ τ * (m * q x)}

/-- Source-dominated set $E_+ = \{x \mid \tau m q(x) < n p(x)\}$. -/
def heuristicRegionPlus {X : Type*} (n m : ℝ) (p q : X → ℝ) (τ : ℝ) : Set X :=
  {x | τ * (m * q x) < n * p x}

private lemma rpow_neg_interp_le_of_div_le {a b rBeta w τ : ℝ}
    (ha : 0 < a) (hr : 0 ≤ rBeta) (hτ : 1 ≤ τ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (hdiv : a / τ ≤ b) :
    a ^ (-(1 - w) * rBeta) * b ^ (-w * rBeta) ≤ τ ^ rBeta * a ^ (-rBeta) := by
  have hτ_pos : 0 < τ := by linarith
  calc a ^ (-(1 - w) * rBeta) * b ^ (-w * rBeta)
      ≤ a ^ (-(1 - w) * rBeta) * (a / τ) ^ (-w * rBeta) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (div_pos ha hτ_pos) hdiv (by nlinarith [hw.1]))
          (Real.rpow_nonneg ha.le _)
    _ = τ ^ (w * rBeta) * a ^ (-rBeta) := by
        rw [Real.div_rpow ha.le hτ_pos.le, mul_div_assoc', ← Real.rpow_add ha,
          div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le]; ring_nf
    _ ≤ τ ^ rBeta * a ^ (-rBeta) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hτ (by nlinarith [hw.2])) (Real.rpow_nonneg ha.le _)

/-- On `heuristicRegionTau`, the interpolated rate and minimum are comparable within `τ ^ rBeta`.
-/
theorem heuristicRegionTau_comparable {X : Type*} {n m rBeta t τ : ℝ} {p q : X → ℝ} {x : X}
    (hnp : 0 < n * p x) (hmq : 0 < m * q x) (hr : 0 ≤ rBeta) (hτ : 1 ≤ τ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ heuristicRegionTau n m p q τ) :
    (n * p x) ^ (-t * rBeta) * (m * q x) ^ (-(1 - t) * rBeta) ≤
      τ ^ rBeta * min ((n * p x) ^ (-rBeta)) ((m * q x) ^ (-rBeta)) := by
  have hτ_pos : 0 < τ := by linarith
  have h1 := rpow_neg_interp_le_of_div_le (w := 1 - t) hnp hr hτ
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
    ((div_le_iff₀ hτ_pos).mpr (hx.2.trans_eq (mul_comm _ _)))
  rw [show 1 - (1 - t) = t by ring] at h1
  have h2 := rpow_neg_interp_le_of_div_le (b := n * p x) (w := t) hmq hr hτ ht
    (by rw [div_eq_mul_inv, mul_comm]; exact hx.1)
  rw [mul_comm ((m * q x) ^ (-(1 - t) * rBeta))] at h2
  rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hτ_pos.le rBeta)]; exact le_min h1 h2

private lemma exp_div_rpow_self {a : ℝ} (ha : 0 < a) :
    Real.exp a / a ^ a = Real.exp (a * (1 - Real.log a)) := by
  rw [Real.rpow_def_of_pos ha, ← Real.exp_sub]; congr 1; ring

/-- Optimal polynomial-pole tuning parameter $\gamma_n := \gamma^* - a / \log n$. -/
noncomputable def polyPoleOptParam (γStar a n : ℝ) : ℝ := γStar - a / Real.log n
/-- Definitional unfolding of `polyPoleOptParam`. -/
lemma polyPoleOptParam_def (γStar a n : ℝ) :
    polyPoleOptParam γStar a n = γStar - a / Real.log n := rfl

/-- When `0 < γStar, a` and `Real.exp (a / γStar) ≤ n`, `1 < n`, `0 < log n`, and `γ_n ∈ [0, γ*)`.
-/
theorem polyPoleOptParam_mem_Ico {γStar a n : ℝ}
    (hγ : 0 < γStar) (ha : 0 < a) (hn : Real.exp (a / γStar) ≤ n) :
    1 < n ∧ 0 < Real.log n ∧ polyPoleOptParam γStar a n ∈ Set.Ico 0 γStar := by
  have hn1 : 1 < n := (Real.one_lt_exp_iff.mpr (div_pos ha hγ)).trans_le hn
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hdiv_le : a / Real.log n ≤ γStar := (div_le_iff₀ hlog_pos).mpr
    ((by field_simp [hγ.ne'] : a = γStar * (a / γStar)).trans_le
      (mul_le_mul_of_nonneg_left ((Real.le_log_iff_exp_le (by linarith)).mpr hn) hγ.le))
  exact ⟨hn1, hlog_pos, ⟨by linarith [polyPoleOptParam_def γStar a n],
    by linarith [polyPoleOptParam_def γStar a n, div_pos ha hlog_pos]⟩⟩

/-- Polynomial-pole optimization bound: at $\gamma_n = \gamma^* - a / \log n$,
`T γ_n * n ^ (-γ_n) ≤ C * exp (a * (1 - log a)) * (log n) ^ a * n ^ (-γ*)`. -/
theorem polyPole_bound {T : ℝ → ℝ} {γStar a C n : ℝ}
    (hγ : 0 < γStar) (ha : 0 < a) (hn : Real.exp (a / γStar) ≤ n)
    (hT : ∀ γ ∈ Set.Ico (0 : ℝ) γStar, T γ ≤ C / (γStar - γ) ^ a) :
    let γn := polyPoleOptParam γStar a n
    T γn * n ^ (γStar - γn) * n ^ (-γStar) = T γn * n ^ (-γn) ∧
      T γn * n ^ (-γn) ≤
        C * Real.exp (a * (1 - Real.log a)) * Real.log n ^ a * n ^ (-γStar) := by
  dsimp only; obtain ⟨hn1, hlog_pos, hmem⟩ := polyPoleOptParam_mem_Ico hγ ha hn
  have hn_pos : 0 < n := by linarith
  set γn := polyPoleOptParam γStar a n
  have hT_bound : T γn ≤ C * (Real.log n ^ a / a ^ a) := (hT γn hmem).trans_eq (by
    rw [show γStar - γn = a / Real.log n by dsimp [γn, polyPoleOptParam]; ring,
      Real.div_rpow ha.le hlog_pos.le, div_div_eq_mul_div]; ring)
  refine ⟨by rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring, ?_⟩
  rw [show n ^ (-γn) = Real.exp a * n ^ (-γStar) by
    rw [show -γn = a / Real.log n + (-γStar) by dsimp [γn, polyPoleOptParam]; ring,
      Real.rpow_add hn_pos, Real.rpow_def_of_pos hn_pos, mul_div_cancel₀ _ hlog_pos.ne']]
  exact (mul_le_mul_of_nonneg_right hT_bound (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg hn_pos.le _))).trans_eq (by rw [← exp_div_rpow_self ha]; ring)

/-- Variant of `polyPole_bound` retaining the `(Real.log n / n) ^ γ_n` factor. -/
theorem polyPole_cor_bound {T : ℝ → ℝ} {γStar a C n : ℝ}
    (hγ : 0 < γStar) (ha : 0 < a) (hC : 0 < C) (hn : Real.exp (a / γStar) ≤ n)
    (hT : ∀ γ ∈ Set.Ico (0 : ℝ) γStar, T γ ≤ C / (γStar - γ) ^ a) :
    let γn := polyPoleOptParam γStar a n
    (Real.log n / n) ^ γn * T γn ≤
      C * Real.exp (a * (1 - Real.log a)) * Real.log n ^ (a + γn) * n ^ (-γStar) ∧
      (Real.exp 1 ≤ n →
        (Real.log n / n) ^ γn * T γn ≤
          C * Real.exp (a * (1 - Real.log a)) * Real.log n ^ (a + γStar) * n ^ (-γStar)) := by
  dsimp only; obtain ⟨hn1, hlog_pos, hmem⟩ := polyPoleOptParam_mem_Ico hγ ha hn
  have hn_pos : 0 < n := by linarith
  set γn := polyPoleOptParam γStar a n
  have h1 : (Real.log n / n) ^ γn * T γn ≤
      C * Real.exp (a * (1 - Real.log a)) * Real.log n ^ (a + γn) * n ^ (-γStar) :=
    (by rw [Real.div_rpow hlog_pos.le hn_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]; ring :
      (Real.log n / n) ^ γn * T γn = Real.log n ^ γn * (T γn * n ^ (-γn))) ▸
      (mul_le_mul_of_nonneg_left (polyPole_bound hγ ha hn hT).2
        (Real.rpow_nonneg hlog_pos.le _)).trans_eq (by rw [Real.rpow_add hlog_pos]; ring)
  refine ⟨h1, fun hexp1 ↦ h1.trans ?_⟩
  have := Real.rpow_le_rpow_of_exponent_le
    ((Real.le_log_iff_exp_le hn_pos).mpr hexp1) (by linarith [hmem.2] : a + γn ≤ a + γStar)
  have := mul_nonneg hC.le (Real.exp_pos (a * (1 - Real.log a))).le
  have := Real.rpow_nonneg hn_pos.le (-γStar); gcongr

/-- Optimality of $\delta_n = a / \log n$: $\exp(a(1 - \log a)) (\log n)^a \le \delta^{-a}
n^\delta$ for $a > 0, n > 1, \delta > 0$. -/
theorem polyPole_optimality {a n δ : ℝ} (ha : 0 < a) (hn : 1 < n) (hδ : 0 < δ) :
    Real.exp (a * (1 - Real.log a)) * Real.log n ^ a ≤ δ ^ (-a) * n ^ δ := by
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos hn
  let x := δ * Real.log n / a
  have hlog_x : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hδ hlog_pos) ha)
  rw [show δ ^ (-a) * n ^ δ = Real.exp (a * (1 - Real.log a)) * Real.log n ^ a *
      Real.exp (a * (x - 1 - Real.log x)) by
    rw [Real.rpow_def_of_pos hδ, Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hlog_pos,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have hx : Real.log x = Real.log δ + Real.log (Real.log n) - Real.log a := by
      dsimp [x]
      rw [Real.log_div (mul_pos hδ hlog_pos).ne' ha.ne', Real.log_mul hδ.ne' hlog_pos.ne']
    have hax : Real.log n * δ = a * x := by dsimp [x]; field_simp [ha.ne']
    congr 1; rw [hx, hax]; ring]
  exact le_mul_of_one_le_right
    (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hlog_pos.le _))
    (Real.one_le_exp (mul_nonneg ha.le (by linarith)))

end HeuristicAndPolynomialPole

/-! ### 5. Non-vacuity concrete benchmarks -/

section ConcreteBenchmarks

/-- Benchmark smoothness exponent for `d = 1, β = 1`: `smoothnessRate 1 1 = 2 / 3`. -/
lemma benchmark_smoothnessRate_one_one : smoothnessRate 1 1 = 2 / 3 := by
  norm_num [smoothnessRate_def]

/-- Concrete witnesses in all four open quadrants and on `criticalBoundary` at `rBeta = 2 / 3`. -/
theorem benchmark_quadrants :
    regionApm (smoothnessRate 1 1) 1 (1 / 3) ∧ regionAmp (smoothnessRate 1 1) (1 / 3) 1 ∧
      regionApp (smoothnessRate 1 1) 1 1 ∧ regionAmm (smoothnessRate 1 1) (1 / 2) (1 / 3) ∧
      criticalBoundary (smoothnessRate 1 1) (2 / 3) (1 / 2) := by
  rw [benchmark_smoothnessRate_one_one]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Concrete benchmark of reparametrization and strict dominance at `d = 1, β = 1, γ = 1,
s = 1 / 3, n = 8, m = 64, u = 1 / 2`. -/
theorem benchmark_accel_reparam_dom :
    isAccelRegimeReal (smoothnessRate 1 1) 1 (1 / 3) 8 64 ∧
      accelRate (smoothnessRate 1 1) 1 (1 / 3) 8 64 = (8 : ℝ) ^ (-5 / 6 : ℝ) ∧
      wedgeRate (smoothnessRate 1 1) 1 (1 / 3) 8 64 = (8 : ℝ) ^ (-2 / 3 : ℝ) ∧
      accelRate (smoothnessRate 1 1) 1 (1 / 3) 8 64 <
        wedgeRate (smoothnessRate 1 1) 1 (1 / 3) 8 64 := by
  rw [benchmark_smoothnessRate_one_one]
  have hpm : regionApm (2 / 3 : ℝ) 1 (1 / 3) := by norm_num
  have hrep : (64 : ℝ) ^ (1 / 3 : ℝ) =
      (8 : ℝ) ^ ((1 / 2 : ℝ) * 1 + (1 - (1 / 2 : ℝ)) * (1 / 3)) := by
    rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  refine ⟨(isAccelRegimeReal_iff_regionApm_of_one_le (by norm_num) hpm (by norm_num)).mpr
      ⟨by norm_num, by rw [show (1 / (1 / 3 : ℝ) : ℝ) = 3 by norm_num]; norm_num⟩,
    (by rw [accelRate_reparam_Apm (by norm_num) hpm (by norm_num) (by norm_num) hrep]; congr 1
        norm_num),
    (by rw [wedgeRate_of_regionApm hpm, show (64 : ℝ) = (8 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), show (2 : ℝ) * -(1 / 3 : ℝ) = -2 / 3 by norm_num,
        show -(2 / 3 : ℝ) = -2 / 3 by norm_num, min_self]),
    accelRate_lt_wedgeRate_reparam_Apm (by norm_num) hpm
      (by norm_num : (1 : ℝ) < 8) (by norm_num : (0 : ℝ) < 64) (by norm_num) hrep⟩

/-- Concrete non-vacuity benchmark for the polynomial-pole bound at
`γ* = 1/2, a = 1, β = 1, d = 1, C = 1, n = 8`. -/
theorem benchmark_polyPole :
    (1 / 2 : ℝ) < smoothnessRate 1 1 ∧ Real.exp ((1 : ℝ) / (1 / 2)) < 8 ∧
      polyPoleOptParam (1 / 2) 1 8 ∈ Set.Ico 0 (1 / 2 : ℝ) ∧
      (fun γ ↦ 1 / (1 / 2 - γ)) (polyPoleOptParam (1 / 2) 1 8) *
          (8 : ℝ) ^ (-(polyPoleOptParam (1 / 2) 1 8)) ≤
        1 * Real.exp (1 * (1 - Real.log 1)) * Real.log 8 ^ (1 : ℝ) * (8 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp2 : Real.exp ((1 : ℝ) / (1 / 2)) < 8 := by
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  exact ⟨by rw [benchmark_smoothnessRate_one_one]; norm_num, hexp2,
    (polyPoleOptParam_mem_Ico (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hexp2.le).2.2,
    (polyPole_bound (T := fun γ ↦ 1 / (1 / 2 - γ)) (C := 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hexp2.le fun γ _ ↦ by simp).2⟩

end ConcreteBenchmarks

end Papers.arxiv_2603_05897
