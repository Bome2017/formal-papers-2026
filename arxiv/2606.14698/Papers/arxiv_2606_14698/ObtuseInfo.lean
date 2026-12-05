module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14698.ObtuseMain
public import Papers.arxiv_2606_14698.PyramidDuality

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Accessible Information of Obtuse Quantum Pyramids (Corollary 4)

Formalizes the obtuse quantum pyramid accessible-information results of `arXiv:2606.14698v1`
(*Resolving the Edge of a Quantum Pyramid* by Alvan Arulandu) under standard Lean axioms:

1. Equivalence between the `IsObtusePyramid m a b` predicate and the single parameter
   $p \in ((m - 1)/m, 1)$ via $a = \sqrt{p}$ and $b = -\sqrt{q}$, as well as the $(r_0, p)$
   reparameterization `obtusePFromR0` (`main.tex:100-104, 208`).
2. **Corollary 4** (`\label{corr:obtuse-info}`, `main.tex:188-208`): optimal POVM
   `obtusePOVM m (obtuseOptParam m p)` and exact accessible information `obtuseAccessibleInfo m p`
   for all obtuse pyramids ($m \ge 3$), strict suboptimality of the square-root measurement (SRM)
   for $3 \le m \le 6$ below the threshold $p(m)$, threshold localization
   $p(3) \in (49/57, 361/411)$, and an explicit lifted trine witness (`shor2002number`).

## Source correspondence

- `main.tex`: `(r_0, r_1)`/`(a, b)`/`p` parameterizations
  (`lines 49-57, 100-104`) and Corollary 4 (`lines 188-208`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Matrix Real Set
open scoped ComplexOrder InnerProductSpace Topology

/-! ### Obtuse Parameterization, `obtuseOptParam`, and Corollary 4 -/

private lemma obtuse_sqrt_sub_pos {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    0 < Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hp0 : 0 < p := (div_pos hm1 hm0).trans hpm
  have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp1) hm1
  have hmp : (m : ℝ) - 1 < (m : ℝ) * p := by
    have := mul_lt_mul_of_pos_left hpm hm0; rwa [mul_div_cancel₀ _ hm0.ne'] at this
  have hsq : (((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 < (Real.sqrt p) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hq0.le, Real.sq_sqrt hp0.le, qParam_eq,
      show ((m : ℝ) - 1) ^ 2 * ((1 - p) / ((m : ℝ) - 1)) = ((m : ℝ) - 1) * (1 - p) by
        field_simp [hm1.ne']]
    linarith
  nlinarith [mul_nonneg hm1.le (Real.sqrt_nonneg (qParam m p)), Real.sqrt_nonneg p]

/-- Equivalence between `IsObtusePyramid m a b` and the single parameter `p ∈ ((m - 1)/m, 1)`
with `a = √p` and `b = -√q` (`main.tex:100-104`). -/
theorem isObtusePyramid_param {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    IsObtusePyramid m (Real.sqrt p) (-Real.sqrt (qParam m p)) := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hp0 : 0 < p := (div_pos hm1 hm0).trans hpm
  have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp1) hm1
  have hq_lt : qParam m p < ((m : ℝ) * ((m : ℝ) - 1))⁻¹ := by
    rw [qParam_eq, div_lt_iff₀ hm1]
    have hmp : (m : ℝ) - 1 < (m : ℝ) * p := by
      have := mul_lt_mul_of_pos_left hpm hm0; rwa [mul_div_cancel₀ _ hm0.ne'] at this
    nlinarith [mul_inv_cancel₀ hm0.ne',
      show ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * ((m : ℝ) - 1) = (m : ℝ)⁻¹ by field_simp [hm0.ne', hm1.ne']]
  rw [isObtusePyramid_iff]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt hp0.le, neg_sq, Real.sq_sqrt hq0.le, qParam_eq, mul_div_cancel₀ _ hm1.ne',
      add_sub_cancel]
  · exact Real.sqrt_lt_sqrt (div_nonneg hm1.le hm0.le) hpm
  · simpa using Real.sqrt_lt_sqrt hp0.le hp1
  · rw [neg_lt_neg_iff, ← Real.sqrt_inv]
    exact Real.sqrt_lt_sqrt hq0.le hq_lt
  · exact neg_neg_of_pos (Real.sqrt_pos.2 hq0)

/-- Any obtuse quantum pyramid (`IsObtusePyramid m a b`) has parameters `(a, b) = (√p, -√q)` for a
unique `p ∈ ((m - 1)/m, 1)` (`main.tex:100-104`). -/
theorem isObtusePyramid_exists_param {m : ℕ} {a b : ℝ} (hobt : IsObtusePyramid m a b) :
    ∃ p ∈ Ioo (((m : ℝ) - 1) / m) 1, a = Real.sqrt p ∧ b = -Real.sqrt (qParam m p) := by
  rw [isObtusePyramid_iff] at hobt
  obtain ⟨hm2, hab, ha_gt, ha_lt, _, hb0⟩ := hobt
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have ha0 : 0 < a := (Real.sqrt_nonneg _).trans_lt ha_gt
  refine ⟨a ^ 2, ⟨?_, ?_⟩, (Real.sqrt_sq ha0.le).symm, ?_⟩
  · have hsq : (Real.sqrt (((m : ℝ) - 1) / m)) ^ 2 < a ^ 2 := by
      nlinarith [Real.sqrt_nonneg (((m : ℝ) - 1) / m)]
    rwa [Real.sq_sqrt (div_nonneg hm1.le hm0.le)] at hsq
  · nlinarith
  · have hq : qParam m (a ^ 2) = b ^ 2 := by
      rw [qParam_eq]; exact (eq_div_of_mul_eq hm1.ne' (by linarith)).symm
    rw [hq, Real.sqrt_sq_eq_abs, abs_of_neg hb0, neg_neg]

/-- Optimal measurement parameter $t^*_O(m, p)$ for Corollary 4 (`main.tex:195-199`). -/
def obtuseOptParam (m : ℕ) (p : ℝ) : ℝ :=
  if 3 ≤ m ∧ m ≤ 6 ∧ ((m : ℝ) - 1) / m < p ∧ p ≤ obtuseThresholdP m then
    obtuseTau m * ((Real.sqrt p + Real.sqrt (qParam m p)) /
      (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)))
  else 1

/-- Unapplied definitional expansion of `obtuseOptParam`. -/
theorem obtuseOptParam_def : obtuseOptParam = fun (m : ℕ) (p : ℝ) ↦
    if 3 ≤ m ∧ m ≤ 6 ∧ ((m : ℝ) - 1) / m < p ∧ p ≤ obtuseThresholdP m then
      obtuseTau m * ((Real.sqrt p + Real.sqrt (qParam m p)) /
        (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)))
    else 1 := by rfl

/-- Pointwise definitional expansion of `obtuseOptParam`. -/
theorem obtuseOptParam_eq (m : ℕ) (p : ℝ) : obtuseOptParam m p =
    if 3 ≤ m ∧ m ≤ 6 ∧ ((m : ℝ) - 1) / m < p ∧ p ≤ obtuseThresholdP m then
      obtuseTau m * ((Real.sqrt p + Real.sqrt (qParam m p)) /
        (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)))
    else 1 := by rfl

/-- Exact accessible information (in bits) of an obtuse quantum pyramid in Corollary 4
(`main.tex:202-205`). -/
def obtuseAccessibleInfo (m : ℕ) (p : ℝ) : ℝ :=
  if 3 ≤ m ∧ m ≤ 6 ∧ ((m : ℝ) - 1) / m < p ∧ p ≤ obtuseThresholdP m then
    Real.logb 2 ((m : ℝ) / 2) -
      (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 *
        obtuseMu0 m (obtuseThresholdP m)
  else srmInfo m p

/-- Unapplied definitional expansion of `obtuseAccessibleInfo`. -/
theorem obtuseAccessibleInfo_def : obtuseAccessibleInfo = fun (m : ℕ) (p : ℝ) ↦
    if 3 ≤ m ∧ m ≤ 6 ∧ ((m : ℝ) - 1) / m < p ∧ p ≤ obtuseThresholdP m then
      Real.logb 2 ((m : ℝ) / 2) -
        (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 *
          obtuseMu0 m (obtuseThresholdP m)
    else srmInfo m p := by rfl

/-- Pointwise definitional expansion of `obtuseAccessibleInfo`. -/
theorem obtuseAccessibleInfo_eq (m : ℕ) (p : ℝ) : obtuseAccessibleInfo m p =
    if 3 ≤ m ∧ m ≤ 6 ∧ ((m : ℝ) - 1) / m < p ∧ p ≤ obtuseThresholdP m then
      Real.logb 2 ((m : ℝ) / 2) -
        (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 *
          obtuseMu0 m (obtuseThresholdP m)
    else srmInfo m p := by rfl

private lemma rParam_le_rParam_iff {m : ℕ} (hm : 3 ≤ m) {p₁ p₂ : ℝ}
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    Real.sqrt p₁ / Real.sqrt (qParam m p₁) ≤ Real.sqrt p₂ / Real.sqrt (qParam m p₂) ↔
      p₁ ≤ p₂ := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hq₁ : 0 < qParam m p₁ := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp₁1) hm1
  have hq₂ : 0 < qParam m p₂ := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp₂1) hm1
  have hr₁ : 0 < Real.sqrt p₁ / Real.sqrt (qParam m p₁) :=
    div_pos (Real.sqrt_pos.2 hp₁0) (Real.sqrt_pos.2 hq₁)
  have hr₂ : 0 < Real.sqrt p₂ / Real.sqrt (qParam m p₂) :=
    div_pos (Real.sqrt_pos.2 hp₂0) (Real.sqrt_pos.2 hq₂)
  rw [← sq_le_sq₀ hr₁.le hr₂.le, div_pow, div_pow, Real.sq_sqrt hp₁0.le, Real.sq_sqrt hq₁.le,
    Real.sq_sqrt hp₂0.le, Real.sq_sqrt hq₂.le, qParam_eq, qParam_eq, div_div_eq_mul_div,
    div_div_eq_mul_div, div_le_div_iff₀ (sub_pos.2 hp₁1) (sub_pos.2 hp₂1)]
  constructor
  · intro h; nlinarith [hm1]
  · intro h; nlinarith [hm1]

private lemma obtuseThresholdP_sqrt_formulas {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    let τ := obtuseTau m;
    let D := Real.sqrt ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2));
    Real.sqrt (obtuseThresholdP m) = ((m : ℝ) - 1 + τ) / D ∧
      Real.sqrt (qParam m (obtuseThresholdP m)) = (1 - τ) / D ∧
      Real.sqrt (obtuseThresholdP m) / Real.sqrt (qParam m (obtuseThresholdP m)) =
        ((m : ℝ) - 1 + τ) / (1 - τ) ∧
      Real.sqrt (obtuseThresholdP m) - ((m : ℝ) - 1) * Real.sqrt (qParam m (obtuseThresholdP m)) =
        (m : ℝ) * τ / D := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hτ := obtuseTau_mem_Ioo hm3 hm6
  set τ := obtuseTau m
  have hA : 0 < (m : ℝ) - 1 + τ := by linarith [hτ.1]
  have hB : 0 < 1 - τ := sub_pos.2 hτ.2
  have hC : 0 < (m : ℝ) - 1 + τ ^ 2 := by nlinarith [sq_nonneg τ]
  set D := Real.sqrt ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2))
  have hD : 0 < D := Real.sqrt_pos.2 (mul_pos hm0 hC)
  have hsp : Real.sqrt (obtuseThresholdP m) = ((m : ℝ) - 1 + τ) / D := by
    rw [obtuseThresholdP_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hA.le]
  have hq_val :
      qParam m (obtuseThresholdP m) = (1 - τ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2)) := by
    rw [qParam_eq, obtuseThresholdP_eq]; field_simp [hm0.ne', hm1.ne', hC.ne']; ring
  have hsq : Real.sqrt (qParam m (obtuseThresholdP m)) = (1 - τ) / D := by
    rw [hq_val, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hB.le]
  refine ⟨hsp, hsq, ?_, ?_⟩
  · rw [hsp, hsq]; field_simp [hB.ne', hD.ne']
  · rw [hsp, hsq]; field_simp [hD.ne']; ring

/-- At the threshold $p = p(m)$, `obtuseOptParam m (obtuseThresholdP m) = 1` (SRM). -/
theorem obtuseOptParam_thresholdP {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    obtuseOptParam m (obtuseThresholdP m) = 1 := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hτ := obtuseTau_mem_Ioo hm3 hm6
  have hp_mem := obtuseThresholdP_mem_Ioo hm3 hm6
  obtain ⟨hsp, hsq, _, hdiff⟩ := obtuseThresholdP_sqrt_formulas hm3 hm6
  set τ := obtuseTau m
  set D := Real.sqrt ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2))
  have hD : 0 < D := Real.sqrt_pos.2 (mul_pos (by linarith) (by nlinarith [sq_nonneg τ]))
  rw [obtuseOptParam_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm3, hm6, hp_mem.1, le_rfl⟩ h,
    hdiff, hsp, hsq]
  field_simp [hD.ne', hτ.1.ne']
  ring

/-- For every $m \ge 3$ and $p \in ((m - 1)/m, 1)$, $1 \le t^*_O(m, p)$, with strict inequality
when $3 \le m \le 6$ and $p < p(m)$ (`main.tex:189, 195-199`). -/
theorem one_le_obtuseOptParam {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    1 ≤ obtuseOptParam m p ∧
      (m ≤ 6 → p < obtuseThresholdP m → 1 < obtuseOptParam m p) := by
  rw [obtuseOptParam_eq]
  split_ifs with hcond
  · rcases hcond with ⟨_, hm6, _, hp_le⟩
    have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0 : ℝ) < m := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hp0 : 0 < p := (div_pos hm1 hm0).trans hpm
    have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp1) hm1
    have hτ := obtuseTau_mem_Ioo hm hm6
    have hp_mem := obtuseThresholdP_mem_Ioo hm hm6
    have hp_star0 : 0 < obtuseThresholdP m := (div_pos hm1 hm0).trans hp_mem.1
    obtain ⟨_, _, hr0_eq, _⟩ := obtuseThresholdP_sqrt_formulas hm hm6
    set r : ℝ := Real.sqrt p / Real.sqrt (qParam m p)
    set r₀ : ℝ := ((m : ℝ) - 1 + obtuseTau m) / (1 - obtuseTau m)
    have hr_le : r ≤ r₀ := by
      rw [← hr0_eq]
      exact (rParam_le_rParam_iff hm hp0 hp1 hp_star0 hp_mem.2).2 hp_le
    have hsq_pos : 0 < Real.sqrt (qParam m p) := Real.sqrt_pos.2 hq0
    have hsub_pos : 0 < Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p) :=
      obtuse_sqrt_sub_pos hm hpm hp1
    have hr_sub_pos : 0 < r - ((m : ℝ) - 1) := by
      dsimp [r]; rw [sub_pos, lt_div_iff₀ hsq_pos]; linarith
    have hid : obtuseTau m * ((Real.sqrt p + Real.sqrt (qParam m p)) /
          (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p))) - 1 =
        (1 - obtuseTau m) * (r₀ - r) / (r - ((m : ℝ) - 1)) := by
      have hsp : Real.sqrt p = r * Real.sqrt (qParam m p) := by
        dsimp [r]; rw [div_mul_cancel₀ _ hsq_pos.ne']
      have h1τ : 1 - obtuseTau m ≠ 0 := (sub_pos.2 hτ.2).ne'
      dsimp [r₀]; rw [hsp]; field_simp [hsq_pos.ne', hsub_pos.ne', hr_sub_pos.ne', h1τ]; ring
    refine ⟨?_, fun _ hlt ↦ ?_⟩
    · rw [← sub_nonneg, hid]
      exact div_nonneg (mul_nonneg (sub_pos.2 hτ.2).le (sub_nonneg.2 hr_le)) hr_sub_pos.le
    · have hr_lt : r < r₀ := by
        by_contra hge
        have heq := le_antisymm hr_le (le_of_not_gt hge)
        rw [← hr0_eq] at heq
        have hle := (rParam_le_rParam_iff hm hp_star0 hp_mem.2 hp0 hp1).1 heq.ge
        linarith
      rw [← sub_pos, hid]
      exact div_pos (mul_pos (sub_pos.2 hτ.2) (sub_pos.2 hr_lt)) hr_sub_pos
  · refine ⟨le_rfl, fun hm6 hlt ↦ False.elim (hcond ⟨hm, hm6, hpm, hlt.le⟩)⟩

/-- Exact mutual information evaluation of `obtusePOVM m (obtuseOptParam m p)` for $3 \le m \le 6$
and $p \in ((m - 1)/m, p(m)]$ (`main.tex:203`). -/
theorem ensembleMutualInfoLog2_obtusePOVM_opt_of_le {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp_le : p ≤ obtuseThresholdP m) :
    Matrix.ensembleMutualInfoLog2 (pyramidPrior m)
      (pyramidEnsemble m (Real.sqrt p) (-Real.sqrt (qParam m p)))
      (obtusePOVM m (obtuseOptParam m p)) =
      Real.logb 2 ((m : ℝ) / 2) -
        (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 *
          obtuseMu0 m (obtuseThresholdP m) := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm2 : 2 ≤ m := by omega
  have hm1_nat : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hτ := obtuseTau_mem_Ioo hm3 hm6
  have hp_mem := obtuseThresholdP_mem_Ioo hm3 hm6
  have hp1 : p < 1 := hp_le.trans_lt hp_mem.2
  have hp0 : 0 < p := (div_pos hm1 hm0).trans hpm
  have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp1) hm1
  set a := Real.sqrt p
  set b := -Real.sqrt (qParam m p)
  set s := a + ((m : ℝ) - 1) * b
  set d := a - b
  set τ := obtuseTau m
  set t := obtuseOptParam m p
  have hs_pos : 0 < s := by
    dsimp [s, a, b]; rw [mul_neg, ← sub_eq_add_neg]; exact obtuse_sqrt_sub_pos hm3 hpm hp1
  have hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 := by
    dsimp [a, b]; rw [Real.sq_sqrt hp0.le, neg_sq, Real.sq_sqrt hq0.le, qParam_eq,
      mul_div_cancel₀ _ hm1.ne', add_sub_cancel]
  have hts : t * s = τ * d := by
    have ht_eq : t = τ * (d / s) := by
      dsimp [t, s, d, a, b]
      rw [obtuseOptParam_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm3, hm6, hpm, hp_le⟩ h]
      ring
    rw [ht_eq]; field_simp [hs_pos.ne']
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (one_le_obtuseOptParam hm3 hpm hp1).1
  have hdt : d / t = s / τ := (div_eq_div_iff ht_pos.ne' hτ.1.ne').2 (by linarith [hts])
  set p' := obtuseThresholdP m
  set q' := qParam m p'
  have hp'0 : 0 < p' := (div_pos hm1 hm0).trans hp_mem.1
  have hq'0 : 0 < q' := by dsimp [q']; rw [qParam_eq]; exact div_pos (sub_pos.2 hp_mem.2) hm1
  have hK_pos : 0 < (m : ℝ) - 1 + τ ^ 2 := by nlinarith [sq_nonneg τ]
  set C : ℝ := s ^ 2 * ((m : ℝ) - 1 + τ ^ 2) / ((m : ℝ) * τ ^ 2)
  have hC_pos : 0 < C := div_pos (mul_pos (sq_pos_of_pos hs_pos) hK_pos)
    (mul_pos hm0 (sq_pos_of_pos hτ.1))
  have hp'_form : p' = ((m : ℝ) - 1 + τ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2)) :=
    obtuseThresholdP_eq m
  have hq'_form : q' = (1 - τ) ^ 2 / ((m : ℝ) * ((m : ℝ) - 1 + τ ^ 2)) := by
    dsimp [q']; rw [qParam_eq, hp'_form]; field_simp [hm0.ne', hm1.ne', hK_pos.ne']; ring
  have hsum_pq' : p' + ((m : ℝ) - 1) * q' = 1 := by
    dsimp [q']; rw [qParam_eq, mul_div_cancel₀ _ hm1.ne', add_sub_cancel]
  have hpDiag_eq : (t ^ 2)⁻¹ * ((((m : ℝ) - 1) * (a - b) +
      t * (a + ((m : ℝ) - 1) * b)) / m) ^ 2 = C * p' := by
    change (t ^ 2)⁻¹ * ((((m : ℝ) - 1) * d + t * s) / m) ^ 2 = C * p'
    rw [hts, hp'_form]
    have hsplit : (t ^ 2)⁻¹ * ((((m : ℝ) - 1) * d + τ * d) / m) ^ 2 =
        (((m : ℝ) - 1 + τ) / m) ^ 2 * (d / t) ^ 2 := by ring
    rw [hsplit, hdt]; dsimp [C]; field_simp [hm0.ne', hτ.1.ne', hK_pos.ne']
  have hpOff_eq : (t ^ 2)⁻¹ * ((-(a - b) + t * (a + ((m : ℝ) - 1) * b)) / m) ^ 2 = C * q' := by
    change (t ^ 2)⁻¹ * ((-d + t * s) / m) ^ 2 = C * q'
    rw [hts, hq'_form]
    have hsplit : (t ^ 2)⁻¹ * ((-d + τ * d) / m) ^ 2 = ((1 - τ) / m) ^ 2 * (d / t) ^ 2 := by
      ring
    rw [hsplit, hdt]; dsimp [C]; field_simp [hm0.ne', hτ.1.ne', hK_pos.ne']
  have htot_eq : C * p' + ((m : ℝ) - 1) * (C * q') = C := by
    calc C * p' + ((m : ℝ) - 1) * (C * q') = C * (p' + ((m : ℝ) - 1) * q') := by ring
      _ = C := by rw [hsum_pq', mul_one]
  have hlog_block : (Real.negMulLog C - Real.negMulLog (C * p') -
      ((m : ℝ) - 1) * Real.negMulLog (C * q')) / Real.log 2 =
      -C * (Real.negMulLog p' + ((m : ℝ) - 1) * Real.negMulLog q') / Real.log 2 := by
    rw [Real.negMulLog_mul C p', Real.negMulLog_mul C q']
    have hcomb : Real.negMulLog C - (p' * Real.negMulLog C + C * Real.negMulLog p') -
        ((m : ℝ) - 1) * (q' * Real.negMulLog C + C * Real.negMulLog q') =
        Real.negMulLog C * (1 - (p' + ((m : ℝ) - 1) * q')) -
          C * (Real.negMulLog p' + ((m : ℝ) - 1) * Real.negMulLog q') := by ring
    rw [hcomb, hsum_pq', sub_self, mul_zero, zero_sub]
    ring
  have hobj_p' := obtuseObj_obtuseModelVec hm3 hp_mem.1 hp_mem.2
  change obtuseObj (obtuseNu0 m p') (obtuseModelVec m (by omega) p') = obtuseNu1 m p' at hobj_p'
  have hent_model : realCoordEntropy (obtuseModelVec m (by omega) p') =
      Real.negMulLog p' + ((m : ℝ) - 1) * Real.negMulLog q' := by
    rw [realCoordEntropy_eq_probEntropy, probEntropy_eq]
    let i0 : Fin m := ⟨m - 1, by omega⟩
    have hi0 : Real.negMulLog ((obtuseModelVec m (by omega) p').ofLp i0 ^ 2) =
        Real.negMulLog p' := by
      simp [i0, obtuseModelVec_apply, Real.sq_sqrt hp'0.le]
    have hrest : ∀ j ∈ Finset.univ.erase i0,
        Real.negMulLog ((obtuseModelVec m (by omega) p').ofLp j ^ 2) = Real.negMulLog q' :=
      fun j hj ↦ by
        have hjne : j.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
        rw [obtuseModelVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hjne), neg_sq,
          Real.sq_sqrt hq'0.le]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hi0,
      Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hm1_nat, Nat.cast_one]
  obtain ⟨_, _, _, hdiff_p'⟩ := obtuseThresholdP_sqrt_formulas hm3 hm6
  have hsum_model : (realCoordSum (obtuseModelVec m (by omega) p')) ^ 2 = s ^ 2 / C := by
    rw [realCoordSum_obtuseModelVec]
    change (Real.sqrt p' - ((m : ℝ) - 1) * Real.sqrt q') ^ 2 = _
    rw [hdiff_p', div_pow, Real.sq_sqrt (mul_pos hm0 hK_pos).le]
    dsimp [C]; field_simp [hm0.ne', hK_pos.ne', hτ.1.ne', hs_pos.ne']; ring
  have hnu1_p' : obtuseNu1 m p' = Real.log 2 := obtuseNu1_obtuseThresholdP hm3 hm6
  have hC_ent : -C * (Real.negMulLog p' + ((m : ℝ) - 1) * Real.negMulLog q') / Real.log 2 =
      -C - s ^ 2 * obtuseMu0 m p' := by
    rw [obtuseObj_eq, hent_model, hsum_model, obtuseNu0_eq, hnu1_p'] at hobj_p'
    have hmul : -(Real.negMulLog p' + ((m : ℝ) - 1) * Real.negMulLog q') =
        -Real.log 2 + -obtuseMu0 m p' * Real.log 2 * (s ^ 2 / C) := by linarith
    have hc : -C * (Real.negMulLog p' + ((m : ℝ) - 1) * Real.negMulLog q') =
        (-C - s ^ 2 * obtuseMu0 m p') * Real.log 2 := by
      calc -C * (Real.negMulLog p' + ((m : ℝ) - 1) * Real.negMulLog q')
          = C * (-(Real.negMulLog p' + ((m : ℝ) - 1) * Real.negMulLog q')) := by ring
        _ = C * (-Real.log 2 + -obtuseMu0 m p' * Real.log 2 * (s ^ 2 / C)) := by rw [hmul]
        _ = (-C - s ^ 2 * obtuseMu0 m p') * Real.log 2 := by
          field_simp [hC_pos.ne']; ring
    rw [hc, mul_div_cancel_right₀ _ hlog2.ne']
  have hr01 := pyramid_r01_sum_eq hm1_nat a b
  rw [hab] at hr01
  change s ^ 2 / m + ((m : ℝ) - 1) * (d ^ 2 / m) = 1 at hr01
  have hmd : ((m : ℝ) - 1) * (d ^ 2 / m) = 1 - s ^ 2 / m := by linarith
  have hdt2 : (t ^ 2)⁻¹ * d ^ 2 = s ^ 2 / τ ^ 2 := by
    rw [show (t ^ 2)⁻¹ * d ^ 2 = (d / t) ^ 2 by ring, hdt, div_pow]
  have hlast : -(((m : ℝ) - 1) * (1 - (t ^ 2)⁻¹) * (d ^ 2 / m)) = -1 + C := by
    calc -(((m : ℝ) - 1) * (1 - (t ^ 2)⁻¹) * (d ^ 2 / m))
        = -(((m : ℝ) - 1) * (d ^ 2 / m)) + ((m : ℝ) - 1) / m * ((t ^ 2)⁻¹ * d ^ 2) := by ring
      _ = -(1 - s ^ 2 / m) + ((m : ℝ) - 1) / m * (s ^ 2 / τ ^ 2) := by rw [hmd, hdt2]
      _ = -1 + C := by dsimp [C]; field_simp [hm0.ne', hτ.1.ne']; ring
  rw [ensembleMutualInfoLog2_obtusePOVM hm2 a b t, hpDiag_eq, hpOff_eq, htot_eq, hlog_block,
    hC_ent]
  change Real.logb 2 m + (-C - s ^ 2 * obtuseMu0 m p') -
      ((m : ℝ) - 1) * (1 - (t ^ 2)⁻¹) * (d ^ 2 / m) = _
  rw [sub_eq_add_neg, hlast, Real.logb, Real.logb, Real.log_div hm0.ne' two_ne_zero]
  have hs_abs : (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 = s ^ 2 := by
    dsimp [s, a, b]; ring_nf
  rw [hs_abs]
  field_simp [hlog2.ne']; ring

/-- Boundary continuity of `obtuseAccessibleInfo` at $p = p(m)$ (`main.tex:203-204`). -/
theorem obtuseAccessibleInfo_thresholdP {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) :
    obtuseAccessibleInfo m (obtuseThresholdP m) = srmInfo m (obtuseThresholdP m) := by
  have hp_mem := obtuseThresholdP_mem_Ioo hm3 hm6
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hp0 : 0 < obtuseThresholdP m := (div_pos hm1 hm0).trans hp_mem.1
  have hq0 : 0 < qParam m (obtuseThresholdP m) := by
    rw [qParam_eq]; exact div_pos (sub_pos.2 hp_mem.2) hm1
  have hab : (Real.sqrt (obtuseThresholdP m)) ^ 2 +
      ((m : ℝ) - 1) * (-Real.sqrt (qParam m (obtuseThresholdP m))) ^ 2 = 1 := by
    rw [Real.sq_sqrt hp0.le, neg_sq, Real.sq_sqrt hq0.le, qParam_eq,
      mul_div_cancel₀ _ hm1.ne', add_sub_cancel]
  have h1 := ensembleMutualInfoLog2_obtusePOVM_opt_of_le hm3 hm6 hp_mem.1 le_rfl
  rw [obtuseOptParam_thresholdP hm3 hm6,
    ensembleMutualInfoLog2_obtusePOVM_one (by omega) hab (Real.sq_sqrt hp0.le)] at h1
  rw [obtuseAccessibleInfo_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm3, hm6, hp_mem.1, le_rfl⟩ h,
    ← h1]

private lemma duality_obtuse_srm_simplify {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    Real.logb 2 m -
      obtuseMu0 m p * (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 +
      obtuseMu1 m p = srmInfo m p := by
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_nat : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp0 : 0 < p := (div_pos hm1 hm0).trans hpm
  have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp1) hm1
  have hobj := obtuseObj_obtuseModelVec hm hpm hp1
  change obtuseObj (obtuseNu0 m p) (obtuseModelVec m (by omega) p) = obtuseNu1 m p at hobj
  have hent_model : realCoordEntropy (obtuseModelVec m (by omega) p) =
      -(p * Real.log p + ((m : ℝ) - 1) * qParam m p * Real.log (qParam m p)) := by
    rw [realCoordEntropy_eq]
    let i0 : Fin m := ⟨m - 1, by omega⟩
    have hi0 : (obtuseModelVec m (by omega) p).ofLp i0 ^ 2 *
        Real.log ((obtuseModelVec m (by omega) p).ofLp i0 ^ 2) = p * Real.log p := by
      simp [i0, obtuseModelVec_apply, Real.sq_sqrt hp0.le]
    have hrest : ∀ j ∈ Finset.univ.erase i0,
        (obtuseModelVec m (by omega) p).ofLp j ^ 2 *
          Real.log ((obtuseModelVec m (by omega) p).ofLp j ^ 2) =
        qParam m p * Real.log (qParam m p) := fun j hj ↦ by
      have hjne : j.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
      rw [obtuseModelVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hjne), neg_sq,
        Real.sq_sqrt hq0.le]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hi0,
      Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin, nsmul_eq_mul, Nat.cast_sub hm1_nat, Nat.cast_one]
    ring
  rw [obtuseObj_eq, hent_model, realCoordSum_obtuseModelVec, obtuseNu0_eq, obtuseNu1_eq] at hobj
  have hmul : Real.logb 2 m -
      obtuseMu0 m p * (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 +
      obtuseMu1 m p - srmInfo m p =
      (-(p * Real.log p + ((m : ℝ) - 1) * qParam m p * Real.log (qParam m p)) +
        (-obtuseMu0 m p * Real.log 2) *
          (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 -
        (-obtuseMu1 m p * Real.log 2)) / Real.log 2 := by
    rw [srmInfo_eq, Real.logb, Real.logb, Real.logb]
    field_simp [hlog2.ne']; ring
  rw [← sub_eq_zero, hmul, sub_eq_zero.2 hobj, zero_div]

/-- **Corollary 4** (`\label{corr:obtuse-info}`, `main.tex:188-207`): for every $m \ge 3$ and
$p \in ((m - 1)/m, 1)$, `obtusePOVM m (obtuseOptParam m p)` is a valid finite POVM attaining the
accessible information `obtuseAccessibleInfo m p` of the obtuse quantum pyramid. -/
theorem obtuse_pyramid_accessibleInfoLog2 {m : ℕ} (hm : 3 ≤ m) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp1 : p < 1) :
    let a := Real.sqrt p;
    let b := -Real.sqrt (qParam m p);
    IsObtusePyramid m a b ∧
      Matrix.IsFinitePOVM (obtusePOVM m (obtuseOptParam m p)) ∧
      Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
        (obtusePOVM m (obtuseOptParam m p)) = obtuseAccessibleInfo m p ∧
      Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) =
        obtuseAccessibleInfo m p := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : 2 ≤ m := by omega
  have hm1_nat : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hp0 : 0 < p := (div_pos hm1 hm0).trans hpm
  have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp1) hm1
  set a := Real.sqrt p
  set b := -Real.sqrt (qParam m p)
  have hobt : IsObtusePyramid m a b := isObtusePyramid_param hm hpm hp1
  have hab : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 := (isObtusePyramid_iff.1 hobt).2.1
  have hpovm : Matrix.IsFinitePOVM (obtusePOVM m (obtuseOptParam m p)) :=
    isPOVM_obtusePOVM hm2 (one_le_obtuseOptParam hm hpm hp1).1
  have hne : a ≠ b := by
    have ha_pos : 0 < a := Real.sqrt_pos.2 hp0
    have hb_neg : b < 0 := neg_neg_of_pos (Real.sqrt_pos.2 hq0)
    linarith
  have hsum_ne : a + ((m : ℝ) - 1) * b ≠ 0 := by
    have hs : 0 < a + ((m : ℝ) - 1) * b := by
      dsimp [a, b]; rw [mul_neg, ← sub_eq_add_neg]; exact obtuse_sqrt_sub_pos hm hpm hp1
    exact hs.ne'
  have hatt : Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
      (obtusePOVM m (obtuseOptParam m p)) = obtuseAccessibleInfo m p := by
    rw [obtuseAccessibleInfo_eq]
    split_ifs with hcond
    · exact ensembleMutualInfoLog2_obtusePOVM_opt_of_le hm hcond.2.1 hpm hcond.2.2.2
    · rw [obtuseOptParam_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      exact ensembleMutualInfoLog2_obtusePOVM_one hm2 hab (Real.sq_sqrt hp0.le)
  have hupper : Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) ≤
      obtuseAccessibleInfo m p := by
    rw [obtuseAccessibleInfo_eq]
    split_ifs with hcond
    · rcases hcond with ⟨_, hm6, _, _⟩
      have hp_mem := obtuseThresholdP_mem_Ioo hm hm6
      have hbd := pyramid_accessibleInfoLog2_le_of_entropy_ineq hm1_nat hab hne hsum_ne
        (obtuseMu0 m (obtuseThresholdP m)) (obtuseMu1 m (obtuseThresholdP m))
        fun z hz ↦ (obtuse_entropy_ineq_le_six hm hm6 le_rfl hp_mem.2 z hz).1
      rw [obtuseMu1_obtuseThresholdP hm hm6] at hbd
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [Real.logb] at hbd
      rw [Real.logb, Real.log_div hm0.ne' two_ne_zero,
        show (Real.log m - Real.log 2) / Real.log 2 = Real.log m / Real.log 2 - 1 by
          field_simp [hlog2.ne']]
      have hsq_eq : (a + ((m : ℝ) - 1) * b) ^ 2 =
          (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 := by
        dsimp [a, b]; ring
      rw [hsq_eq] at hbd
      linarith
    · by_cases hm7 : 7 ≤ m
      · have hbd := pyramid_accessibleInfoLog2_le_of_entropy_ineq hm1_nat hab hne hsum_ne
          (obtuseMu0 m p) (obtuseMu1 m p)
          fun z hz ↦ (obtuse_entropy_ineq_ge_seven hm7 hpm hp1 z hz).1
        rw [show a + ((m : ℝ) - 1) * b = Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p) by
            dsimp [a, b]; ring, duality_obtuse_srm_simplify hm hpm hp1] at hbd
        exact hbd
      · have hm6 : m ≤ 6 := by omega
        have hp_gt : obtuseThresholdP m < p := by
          by_contra hle
          exact hcond ⟨hm, hm6, hpm, le_of_not_gt hle⟩
        have hbd := pyramid_accessibleInfoLog2_le_of_entropy_ineq hm1_nat hab hne hsum_ne
          (obtuseMu0 m p) (obtuseMu1 m p)
          fun z hz ↦ (obtuse_entropy_ineq_le_six hm hm6 hp_gt.le hp1 z hz).1
        rw [show a + ((m : ℝ) - 1) * b = Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p) by
            dsimp [a, b]; ring, duality_obtuse_srm_simplify hm hpm hp1] at hbd
        exact hbd
  have hacc := le_antisymm hupper
    (hatt ▸ Matrix.ensembleMutualInfoLog2_le_accessibleInfoLog2
      (isQuantumEnsemble_pyramidEnsemble hm1_nat hab) hpovm)
  exact ⟨hobt, hpovm, hatt, hacc⟩

/-- Coordinate-free form of Corollary 4 for any `IsObtusePyramid m a b` with $m \ge 3$
(`main.tex:188-207`). -/
theorem obtuse_pyramid_accessibleInfoLog2_of_isObtusePyramid {m : ℕ} (hm : 3 ≤ m) {a b : ℝ}
    (hobt : IsObtusePyramid m a b) :
    Matrix.IsFinitePOVM (obtusePOVM m (obtuseOptParam m (a ^ 2))) ∧
      Matrix.ensembleMutualInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b)
        (obtusePOVM m (obtuseOptParam m (a ^ 2))) = obtuseAccessibleInfo m (a ^ 2) ∧
      Matrix.accessibleInfoLog2 (pyramidPrior m) (pyramidEnsemble m a b) =
        obtuseAccessibleInfo m (a ^ 2) := by
  obtain ⟨p, ⟨hpm, hp1⟩, ha_eq, hb_eq⟩ := isObtusePyramid_exists_param hobt
  have hp_sq : a ^ 2 = p := by
    have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hp0 : 0 < p := (div_pos (by linarith) (by linarith)).trans hpm
    rw [ha_eq, Real.sq_sqrt hp0.le]
  rw [hp_sq, ha_eq, hb_eq]
  exact (obtuse_pyramid_accessibleInfoLog2 hm hpm hp1).2

/-- Strict suboptimality of the square-root measurement (SRM) for obtuse pyramids with
$3 \le m \le 6$ and $(m - 1)/m < p < p(m)$ (`main.tex:203, 208`). -/
theorem srmInfo_lt_obtuseAccessibleInfo {m : ℕ} (hm3 : 3 ≤ m) (hm6 : m ≤ 6) {p : ℝ}
    (hpm : ((m : ℝ) - 1) / m < p) (hp_lt : p < obtuseThresholdP m) :
    srmInfo m p < obtuseAccessibleInfo m p := by
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm1_nat : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp_mem := obtuseThresholdP_mem_Ioo hm3 hm6
  have hp1 : p < 1 := hp_lt.trans hp_mem.2
  have hp0 : 0 < p := (div_pos hm1 hm0).trans hpm
  have hq0 : 0 < qParam m p := by rw [qParam_eq]; exact div_pos (sub_pos.2 hp1) hm1
  let v := obtuseModelVec m (by omega) p
  let z : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 fun j : Fin m ↦ (v.ofLp j : ℂ)
  have hperm : IsUpToPermPhase z v :=
    isUpToPermPhase_iff.2 ⟨Equiv.refl _, 1, norm_one, fun _ ↦ (one_mul _).symm⟩
  have hz_norm : ‖z‖ = 1 := hperm.norm_eq.trans (norm_obtuseModelVec m (by omega) hp0.le hp1.le)
  obtain ⟨hineq, _, heq_iff⟩ :=
    obtuse_entropy_ineq_le_six hm3 hm6 le_rfl hp_mem.2 z hz_norm
  have hiff := heq_iff rfl
  have hsum_z : ‖complexCoordSum z‖ ^ 2 =
      (Real.sqrt p - ((m : ℝ) - 1) * Real.sqrt (qParam m p)) ^ 2 := by
    rw [hperm.norm_complexCoordSum_sq_eq, realCoordSum_obtuseModelVec]
  have hent_z : complexCoordEntropyLog2 z = Real.logb 2 m - srmInfo m p := by
    have hent_real : realCoordEntropy v =
        -(p * Real.log p + ((m : ℝ) - 1) * qParam m p * Real.log (qParam m p)) := by
      rw [realCoordEntropy_eq]
      let i0 : Fin m := ⟨m - 1, by omega⟩
      have hi0 : v.ofLp i0 ^ 2 * Real.log (v.ofLp i0 ^ 2) = p * Real.log p := by
        simp [v, i0, obtuseModelVec_apply, Real.sq_sqrt hp0.le]
      have hrest : ∀ j ∈ Finset.univ.erase i0,
          v.ofLp j ^ 2 * Real.log (v.ofLp j ^ 2) = qParam m p * Real.log (qParam m p) :=
        fun j hj ↦ by
          have hjne : j.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
          dsimp [v]
          rw [obtuseModelVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hjne), neg_sq,
            Real.sq_sqrt hq0.le]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hi0,
        Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin, nsmul_eq_mul,
        Nat.cast_sub hm1_nat, Nat.cast_one]
      ring
    rw [hperm.complexCoordEntropyLog2_eq, hent_real, srmInfo_eq, Real.logb, Real.logb, Real.logb]
    field_simp [hlog2.ne']; ring
  have hne : ¬(complexCoordEntropyLog2 z =
      obtuseMu0 m (obtuseThresholdP m) * ‖complexCoordSum z‖ ^ 2 -
        obtuseMu1 m (obtuseThresholdP m)) := by
    intro h
    rcases hiff.1 h with hmod | hpair
    · obtain ⟨σ, ω, hω, hzσ⟩ := isUpToPermPhase_iff.1 hmod
      let i_z : Fin m := ⟨m - 1, by omega⟩
      let i_v : Fin m := σ.symm ⟨m - 1, by omega⟩
      have hcard : 1 ≤ ((Finset.univ.erase i_z).erase i_v).card := by
        have h1 : Finset.univ.card - 1 ≤ (Finset.univ.erase i_z).card :=
          Finset.pred_card_le_card_erase
        have h2 : (Finset.univ.erase i_z).card - 1 ≤ ((Finset.univ.erase i_z).erase i_v).card :=
          Finset.pred_card_le_card_erase
        rw [Finset.card_fin] at h1; omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 hcard
      have hjv : j₀ ≠ i_v := (Finset.mem_erase.1 hj₀).1
      have hjz : j₀ ≠ i_z := (Finset.mem_erase.1 (Finset.mem_erase.1 hj₀).2).1
      have hjz_val : j₀.1 ≠ m - 1 := fun he ↦ hjz (Fin.ext he)
      have hjv_val : (σ j₀).1 ≠ m - 1 := fun he ↦
        hjv ((Equiv.symm_apply_eq σ).2 (Fin.ext he).symm).symm
      have hq'0 : 0 < qParam m (obtuseThresholdP m) := by
        rw [qParam_eq]; exact div_pos (sub_pos.2 hp_mem.2) hm1
      have hsq_j0 : ‖z.ofLp j₀‖ ^ 2 =
          ((obtuseModelVec m (by omega) (obtuseThresholdP m)).ofLp (σ j₀)) ^ 2 := by
        rw [hzσ j₀, norm_mul, hω, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hlhs : ‖z.ofLp j₀‖ ^ 2 = qParam m p := by
        change ‖(v.ofLp j₀ : ℂ)‖ ^ 2 = _
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        dsimp [v]
        rw [obtuseModelVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hjz_val), neg_sq,
          Real.sq_sqrt hq0.le]
      have hrhs : ((obtuseModelVec m (by omega) (obtuseThresholdP m)).ofLp (σ j₀)) ^ 2 =
          qParam m (obtuseThresholdP m) := by
        rw [obtuseModelVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hjv_val), neg_sq,
          Real.sq_sqrt hq'0.le]
      rw [hlhs, hrhs, qParam_eq, qParam_eq] at hsq_j0
      have hpeq : p = obtuseThresholdP m := by
        have := congr_arg (· * ((m : ℝ) - 1)) hsq_j0
        rw [div_mul_cancel₀ _ hm1.ne', div_mul_cancel₀ _ hm1.ne'] at this
        linarith
      exact hp_lt.ne hpeq
    · obtain ⟨σ, _, _, hzσ⟩ := isUpToPermPhase_iff.1 hpair
      let k₀ : Fin m := σ.symm ⟨2, by omega⟩
      have h0 : z.ofLp k₀ = 0 := by
        rw [hzσ k₀, Equiv.apply_symm_apply, pairDiffVec_apply]; simp
      change (v.ofLp k₀ : ℂ) = 0 at h0
      have hv0 : v.ofLp k₀ = 0 := Complex.ofReal_eq_zero.1 h0
      dsimp [v] at hv0; rw [obtuseModelVec_apply] at hv0
      split_ifs at hv0
      · exact (Real.sqrt_pos.2 hp0).ne' hv0
      · exact (neg_ne_zero.2 (Real.sqrt_pos.2 hq0).ne') hv0
  have hlt := lt_of_le_of_ne hineq (Ne.symm hne)
  rw [hent_z, hsum_z, obtuseMu1_obtuseThresholdP hm3 hm6] at hlt
  rw [obtuseAccessibleInfo_eq, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hm3, hm6, hpm, hp_lt.le⟩ h]
  rw [Real.logb] at hlt
  rw [Real.logb, Real.log_div hm0.ne' two_ne_zero,
    show (Real.log m - Real.log 2) / Real.log 2 = Real.log m / Real.log 2 - 1 by
      field_simp [hlog2.ne']]
  linarith

/-- $(r_0, p)$ parameterization formula from `main.tex:208`:
$p = \frac{1}{m}(\sqrt{r_0} + (m - 1)\sqrt{\frac{1 - r_0}{m - 1}})^2$. -/
def obtusePFromR0 (m : ℕ) (r₀ : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * (Real.sqrt r₀ + ((m : ℝ) - 1) * Real.sqrt ((1 - r₀) / ((m : ℝ) - 1))) ^ 2

/-- Unapplied definitional expansion of `obtusePFromR0`. -/
theorem obtusePFromR0_def : obtusePFromR0 = fun (m : ℕ) (r₀ : ℝ) ↦
    (m : ℝ)⁻¹ * (Real.sqrt r₀ + ((m : ℝ) - 1) * Real.sqrt ((1 - r₀) / ((m : ℝ) - 1))) ^ 2 := by
  rfl

/-- Pointwise definitional expansion of `obtusePFromR0`. -/
theorem obtusePFromR0_eq (m : ℕ) (r₀ : ℝ) : obtusePFromR0 m r₀ =
    (m : ℝ)⁻¹ * (Real.sqrt r₀ + ((m : ℝ) - 1) * Real.sqrt ((1 - r₀) / ((m : ℝ) - 1))) ^ 2 := by
  rfl

/-- Connection between `pyramidStateR m r₀ r₁` (`main.tex:50`) and the obtuse $(p, q)$
parameterization (`main.tex:56, 208`) for $0 \le r_0 < 1/m$ and $r_1 = (1 - r_0)/(m - 1)$. -/
theorem pyramidStateR_eq_obtuse_of_r0 {m : ℕ} (hm : 3 ≤ m) {r₀ : ℝ}
    (hr0_lo : 0 ≤ r₀) (hr0_hi : r₀ < (m : ℝ)⁻¹) :
    let r₁ := (1 - r₀) / ((m : ℝ) - 1);
    let p := obtusePFromR0 m r₀;
    p ∈ Ico (((m : ℝ) - 1) / m) 1 ∧ (r₀ = 0 ↔ p = ((m : ℝ) - 1) / m) ∧
      ∀ j : Fin m, pyramidStateR m r₀ r₁ j =
        pyramidStateAB m (Real.sqrt p) (-Real.sqrt (qParam m p)) j := by
  intro r₁ p
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1_nat : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hr1_gt : (m : ℝ)⁻¹ < r₁ := by
    dsimp [r₁]; rw [lt_div_iff₀ hm1]
    have hmr : (m : ℝ) * r₀ < 1 := by
      have := mul_lt_mul_of_pos_left hr0_hi hm0; rwa [mul_inv_cancel₀ hm0.ne'] at this
    linarith [mul_inv_cancel₀ hm0.ne']
  have hr1_pos : 0 < r₁ := (inv_pos.2 hm0).trans hr1_gt
  have hr0_lt_r1 : r₀ < r₁ := hr0_hi.trans hr1_gt
  let a := (Real.sqrt r₀ + ((m : ℝ) - 1) * Real.sqrt r₁) / Real.sqrt m
  let b := (Real.sqrt r₀ - Real.sqrt r₁) / Real.sqrt m
  have hsqrt_m : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have ha_pos : 0 < a :=
    div_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mul_pos hm1 (Real.sqrt_pos.2 hr1_pos)))
      hsqrt_m
  have hb_neg : b < 0 := div_neg_of_neg_of_pos (sub_neg.2 (Real.sqrt_lt_sqrt hr0_lo hr0_lt_r1))
    hsqrt_m
  have hr_sum : r₀ + ((m : ℝ) - 1) * r₁ = 1 := by
    dsimp [r₁]; rw [mul_div_cancel₀ _ hm1.ne']; ring
  have hab_sq : a ^ 2 + ((m : ℝ) - 1) * b ^ 2 = 1 := by
    dsimp [a, b]
    rw [div_pow, div_pow, Real.sq_sqrt hm0.le]
    have hid : (Real.sqrt r₀ + ((m : ℝ) - 1) * Real.sqrt r₁) ^ 2 +
        ((m : ℝ) - 1) * (Real.sqrt r₀ - Real.sqrt r₁) ^ 2 =
        (m : ℝ) * (Real.sqrt r₀ ^ 2 + ((m : ℝ) - 1) * Real.sqrt r₁ ^ 2) := by ring
    rw [← mul_div_assoc, ← add_div, hid, Real.sq_sqrt hr0_lo, Real.sq_sqrt hr1_pos.le, hr_sum,
      mul_one, div_self hm0.ne']
  have hp_eq : p = a ^ 2 := by
    dsimp [p, a, obtusePFromR0, r₁]
    rw [div_pow, Real.sq_sqrt hm0.le]; ring
  have hq_eq : qParam m p = b ^ 2 := by
    rw [hp_eq, qParam_eq]; exact (eq_div_of_mul_eq hm1.ne' (by linarith)).symm
  have hsp_eq : Real.sqrt p = a := by rw [hp_eq, Real.sqrt_sq ha_pos.le]
  have hsq_eq : -Real.sqrt (qParam m p) = b := by
    rw [hq_eq, Real.sqrt_sq_eq_abs, abs_of_neg hb_neg, neg_neg]
  have ha_sum : a + ((m : ℝ) - 1) * b = Real.sqrt ((m : ℝ) * r₀) := by
    dsimp [a, b]
    rw [← mul_div_assoc, ← add_div,
      show Real.sqrt r₀ + ((m : ℝ) - 1) * Real.sqrt r₁ +
        ((m : ℝ) - 1) * (Real.sqrt r₀ - Real.sqrt r₁) = (m : ℝ) * Real.sqrt r₀ by ring,
      Real.sqrt_mul hm0.le]
    field_simp [hsqrt_m.ne']; rw [Real.sq_sqrt hm0.le]; ring
  let s₀ : ℝ := Real.sqrt ((m : ℝ) * r₀)
  have hs0_nonneg : 0 ≤ s₀ := Real.sqrt_nonneg _
  have hs0_id : s₀ ^ 2 - 2 * ((m : ℝ) - 1) * b * s₀ + (m : ℝ) * ((m : ℝ) - 1) * b ^ 2 = 1 := by
    have ha_sub : a = s₀ - ((m : ℝ) - 1) * b := by dsimp [s₀]; linarith
    rw [ha_sub] at hab_sq
    linarith
  have hmp_sub : (m : ℝ) * p - ((m : ℝ) - 1) = s₀ ^ 2 - 2 * ((m : ℝ) - 1) * b * s₀ := by
    have ha2 : a ^ 2 = 1 - ((m : ℝ) - 1) * b ^ 2 := by linarith
    rw [hp_eq, ha2]
    linarith
  have hmb : 0 ≤ -2 * ((m : ℝ) - 1) * b := by nlinarith [hm1, hb_neg]
  have hm_sub_le : ((m : ℝ) - 1) / m ≤ p := by
    have hnonneg : 0 ≤ s₀ ^ 2 - 2 * ((m : ℝ) - 1) * b * s₀ := by
      have h2 : 0 ≤ -2 * ((m : ℝ) - 1) * b * s₀ := mul_nonneg hmb hs0_nonneg
      linarith [sq_nonneg s₀]
    rw [div_le_iff₀ hm0]
    linarith [hmp_sub]
  have hp_lt_one : p < 1 := by
    rw [hp_eq]
    have hpos : 0 < ((m : ℝ) - 1) * b ^ 2 := mul_pos hm1 (sq_pos_of_neg hb_neg)
    linarith
  have hr0_iff : r₀ = 0 ↔ p = ((m : ℝ) - 1) / m := by
    constructor
    · intro hr0
      have hs0_zero : s₀ = 0 := by simp [s₀, hr0]
      rw [hs0_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hmp_sub
      exact eq_div_of_mul_eq hm0.ne' (by linarith)
    · intro hpeq
      have hmul0 : s₀ ^ 2 - 2 * ((m : ℝ) - 1) * b * s₀ = 0 := by
        rw [← hmp_sub, hpeq, mul_div_cancel₀ _ hm0.ne', sub_self]
      have h2 : 0 ≤ -2 * ((m : ℝ) - 1) * b * s₀ := mul_nonneg hmb hs0_nonneg
      have hs0_sq : s₀ ^ 2 = 0 := by linarith [sq_nonneg s₀]
      have hmr0 : (m : ℝ) * r₀ = 0 := by
        rw [← Real.sq_sqrt (mul_nonneg hm0.le hr0_lo)]; exact hs0_sq
      exact (mul_eq_zero.1 hmr0).resolve_left hm0.ne'
  have hstates : ∀ j : Fin m, pyramidStateR m r₀ r₁ j =
      pyramidStateAB m (Real.sqrt p) (-Real.sqrt (qParam m p)) j := fun j ↦ by
    rw [hsp_eq, hsq_eq]
    have hba : b ≤ a := hb_neg.le.trans ha_pos.le
    have hab0 : 0 ≤ a + ((m : ℝ) - 1) * b := ha_sum ▸ hs0_nonneg
    have hr0_eq : (a + ((m : ℝ) - 1) * b) ^ 2 / m = r₀ := by
      rw [ha_sum, Real.sq_sqrt (mul_nonneg hm0.le hr0_lo), mul_div_cancel_left₀ _ hm0.ne']
    have hr1_eq : (a - b) ^ 2 / m = r₁ := by
      have hid := pyramid_r01_sum_eq hm1_nat a b
      rw [hab_sq, hr0_eq] at hid
      have h1 : ((m : ℝ) - 1) * ((a - b) ^ 2 / m) = ((m : ℝ) - 1) * r₁ := by linarith
      exact mul_left_cancel₀ hm1.ne' h1
    rw [← hr0_eq, ← hr1_eq]
    exact pyramidStateR_eq_pyramidStateAB hm1_nat hba hab0 j
  exact ⟨⟨hm_sub_le, hp_lt_one⟩, hr0_iff, hstates⟩

/-- Quantitative localization of the $m = 3$ obtuse threshold `obtuseTau 3`, `obtuseThresholdP 3`,
and critical $r_0$-threshold (`main.tex:208`: $p(3) \approx 0.8725$, $\bar r_0 \approx 0.0614$). -/
theorem obtuseThresholdP_three_bounds :
    (1 / 3 : ℝ) < obtuseTau 3 ∧ obtuseTau 3 < 3 / 8 ∧
      (49 / 57 : ℝ) < obtuseThresholdP 3 ∧ obtuseThresholdP 3 < 361 / 411 ∧
      let r0bar := (obtuseTau 3) ^ 2 / (2 + (obtuseTau 3) ^ 2);
      (1 / 19 : ℝ) < r0bar ∧ r0bar < 9 / 137 ∧ obtusePFromR0 3 r0bar = obtuseThresholdP 3 := by
  have hm3 : (3 : ℕ) ≤ 3 := le_rfl
  have hm6 : (3 : ℕ) ≤ 6 := by omega
  have hτ := obtuseTau_mem_Ioo hm3 hm6
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg_lo : 0 < obtuseThresholdFn 3 (1 / 3) := by
    have hl1 : Real.log ((19 : ℝ) / 6) = Real.log 19 - Real.log 2 - Real.log 3 := by
      rw [show (19 : ℝ) / 6 = 19 / (2 * 3) by norm_num,
        Real.log_div (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hl2 : Real.log ((49 : ℝ) / 9) = 2 * Real.log 7 - 2 * Real.log 3 := by
      rw [show (49 : ℝ) / 9 = 7 ^ 2 / 3 ^ 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hl3 : Real.log ((4 : ℝ) / 9) = 2 * Real.log 2 - 2 * Real.log 3 := by
      rw [show (4 : ℝ) / 9 = 2 ^ 2 / 3 ^ 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hl4 : Real.log ((19 : ℝ) ^ 9 * 3 ^ 9 / (2 ^ 13 * 7 ^ 14)) =
        9 * Real.log 19 + 9 * Real.log 3 - 13 * Real.log 2 - 14 * Real.log 7 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
        Real.log_pow, Real.log_pow]
      push_cast; ring
    have hmul : 9 * obtuseThresholdFn 3 (1 / 3) * Real.log 2 =
        Real.log (19 ^ 9 * 3 ^ 9 / (2 ^ 13 * 7 ^ 14)) := by
      rw [obtuseThresholdFn_eq, hl4]
      norm_num
      rw [Real.logb, Real.logb, Real.logb, hl1, hl2, hl3]
      field_simp [hlog2.ne']; ring
    have hpos : 0 < Real.log (19 ^ 9 * 3 ^ 9 / (2 ^ 13 * 7 ^ 14)) :=
      Real.log_pos (by norm_num)
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 9) hlog2]
  have hg_hi : obtuseThresholdFn 3 (3 / 8) < 0 := by
    have hl1 : Real.log ((411 : ℝ) / 128) = Real.log 411 - 7 * Real.log 2 := by
      rw [show (411 : ℝ) / 128 = 411 / 2 ^ 7 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      push_cast; rfl
    have hl2 : Real.log ((361 : ℝ) / 64) = 2 * Real.log 19 - 6 * Real.log 2 := by
      rw [show (361 : ℝ) / 64 = 19 ^ 2 / 2 ^ 6 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hl3 : Real.log ((25 : ℝ) / 64) = 2 * Real.log 5 - 6 * Real.log 2 := by
      rw [show (25 : ℝ) / 64 = 5 ^ 2 / 2 ^ 6 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hl4 : Real.log ((411 : ℝ) ^ 12 / (2 ^ 12 * 19 ^ 19 * 5 ^ 5)) =
        12 * Real.log 411 - 12 * Real.log 2 - 19 * Real.log 19 - 5 * Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow,
        Real.log_pow, Real.log_pow]
      push_cast; ring
    have hmul : 12 * obtuseThresholdFn 3 (3 / 8) * Real.log 2 =
        Real.log (411 ^ 12 / (2 ^ 12 * 19 ^ 19 * 5 ^ 5)) := by
      rw [obtuseThresholdFn_eq, hl4]
      norm_num
      rw [Real.logb, Real.logb, Real.logb, hl1, hl2, hl3]
      field_simp [hlog2.ne']; ring
    have hneg : Real.log (411 ^ 12 / (2 ^ 12 * 19 ^ 19 * 5 ^ 5)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 12) hlog2]
  have hanti := strictAntiOn_obtuseThresholdFn hm3
  have h0 := obtuseThresholdFn_obtuseTau hm3 hm6
  have hτ_lo : (1 / 3 : ℝ) < obtuseTau 3 := by
    by_contra hle
    rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hlt
    · rw [heq] at h0; linarith
    · linarith [hanti ⟨hτ.1.le, hτ.2.le⟩ ⟨by norm_num, by norm_num⟩ hlt]
  have hτ_hi : obtuseTau 3 < 3 / 8 := by
    by_contra hle
    rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hlt
    · rw [← heq] at h0; linarith
    · linarith [hanti ⟨by norm_num, by norm_num⟩ ⟨hτ.1.le, hτ.2.le⟩ hlt]
  have hp_lo : (49 / 57 : ℝ) < obtuseThresholdP 3 := by
    rw [obtuseThresholdP_eq, show ((3 : ℕ) : ℝ) = 3 by norm_num]
    have hden : 0 < (3 : ℝ) * ((3 : ℝ) - 1 + (obtuseTau 3) ^ 2) := by nlinarith
    rw [lt_div_iff₀ hden]
    nlinarith [hτ_lo, hτ_hi]
  have hp_hi : obtuseThresholdP 3 < 361 / 411 := by
    rw [obtuseThresholdP_eq, show ((3 : ℕ) : ℝ) = 3 by norm_num]
    have hden : 0 < (3 : ℝ) * ((3 : ℝ) - 1 + (obtuseTau 3) ^ 2) := by nlinarith
    rw [div_lt_iff₀ hden]
    nlinarith [hτ_lo, hτ_hi]
  set r0bar := (obtuseTau 3) ^ 2 / (2 + (obtuseTau 3) ^ 2)
  have hr_den : 0 < 2 + (obtuseTau 3) ^ 2 := by nlinarith
  have hr_lo : (1 / 19 : ℝ) < r0bar := by
    dsimp [r0bar]; rw [lt_div_iff₀ hr_den]; nlinarith [hτ_lo]
  have hr_hi : r0bar < 9 / 137 := by
    dsimp [r0bar]; rw [div_lt_iff₀ hr_den]; nlinarith [hτ_hi]
  have hp_r0 : obtusePFromR0 3 r0bar = obtuseThresholdP 3 := by
    rw [obtusePFromR0_eq, obtuseThresholdP_eq, show ((3 : ℕ) : ℝ) = 3 by norm_num]
    have hr1 : (1 - r0bar) / ((3 : ℝ) - 1) = 1 / (2 + (obtuseTau 3) ^ 2) := by
      dsimp [r0bar]; field_simp [hr_den.ne']; ring
    have hsq1 : Real.sqrt r0bar = obtuseTau 3 / Real.sqrt (2 + (obtuseTau 3) ^ 2) := by
      dsimp [r0bar]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hτ.1.le]
    have hsq2 : Real.sqrt ((1 - r0bar) / ((3 : ℝ) - 1)) =
        1 / Real.sqrt (2 + (obtuseTau 3) ^ 2) := by
      rw [hr1, Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [hsq1, hsq2,
      show obtuseTau 3 / Real.sqrt (2 + obtuseTau 3 ^ 2) +
        (3 - 1) * (1 / Real.sqrt (2 + obtuseTau 3 ^ 2)) =
        (2 + obtuseTau 3) / Real.sqrt (2 + obtuseTau 3 ^ 2) by ring,
      div_pow, Real.sq_sqrt hr_den.le]
    field_simp [hr_den.ne']; ring
  exact ⟨hτ_lo, hτ_hi, hp_lo, hp_hi, hr_lo, hr_hi, hp_r0⟩

/-- Explicit lifted-trine witness (`main.tex:208`, Shor 2002): at $m = 3$ and $r_0 = 1/33$
($p = 9/11 \in (2/3, p(3))$), `obtuseOptParam 3 (9/11) > 1` and the square-root measurement is
strictly suboptimal (`srmInfo < obtuseAccessibleInfo = accessibleInfoLog2`). -/
theorem lifted_trine_witness :
    let r₀ : ℝ := 1 / 33;
    let r₁ : ℝ := 16 / 33;
    let p : ℝ := 9 / 11;
    let a := Real.sqrt p;
    let b := -Real.sqrt (qParam 3 p);
    p = obtusePFromR0 3 r₀ ∧
      (∀ j : Fin 3, pyramidStateR 3 r₀ r₁ j = pyramidStateAB 3 a b j) ∧
      IsObtusePyramid 3 a b ∧
      p < obtuseThresholdP 3 ∧
      1 < obtuseOptParam 3 p ∧
      Matrix.IsFinitePOVM (obtusePOVM 3 (obtuseOptParam 3 p)) ∧
      srmInfo 3 p < obtuseAccessibleInfo 3 p ∧
      Matrix.accessibleInfoLog2 (pyramidPrior 3) (pyramidEnsemble 3 a b) =
        obtuseAccessibleInfo 3 p := by
  intro r₀ r₁ p a b
  obtain ⟨_, _, hp_lo_49, _, _, _, _⟩ := obtuseThresholdP_three_bounds
  have hp_lt : p < obtuseThresholdP 3 := lt_trans (by dsimp [p]; norm_num) hp_lo_49
  have hpm : ((3 : ℝ) - 1) / 3 < p := by dsimp [p]; norm_num
  have hp1 : p < 1 := by dsimp [p]; norm_num
  have hconn := pyramidStateR_eq_obtuse_of_r0 (m := 3) le_rfl (r₀ := r₀)
    (by dsimp [r₀]; norm_num) (by dsimp [r₀]; norm_num)
  have hp_from : p = obtusePFromR0 3 r₀ := by
    rw [obtusePFromR0_eq, show ((3 : ℕ) : ℝ) = 3 by norm_num]
    have hs1 : Real.sqrt (1 / 33 : ℝ) = 1 / Real.sqrt 33 := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hs2 : Real.sqrt ((1 - (1 / 33 : ℝ)) / ((3 : ℝ) - 1)) = 4 / Real.sqrt 33 := by
      rw [show (1 - (1 / 33 : ℝ)) / ((3 : ℝ) - 1) = 16 / 33 by norm_num,
        Real.sqrt_div (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    dsimp [r₀, p]
    rw [hs1, hs2,
      show 1 / Real.sqrt 33 + (3 - 1) * (4 / Real.sqrt 33) = 9 / Real.sqrt 33 by ring,
      div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hstates : ∀ j : Fin 3, pyramidStateR 3 r₀ r₁ j = pyramidStateAB 3 a b j := fun j ↦ by
    have hr1_eq : r₁ = (1 - r₀) / ((3 : ℝ) - 1) := by dsimp [r₀, r₁]; norm_num
    rw [hr1_eq]
    dsimp [a, b]
    rw [hp_from]
    exact hconn.2.2 j
  obtain ⟨hobt, hpovm, _, hacc⟩ := obtuse_pyramid_accessibleInfoLog2 (m := 3) le_rfl hpm hp1
  exact ⟨hp_from, hstates, hobt, hp_lt,
    (one_le_obtuseOptParam (m := 3) le_rfl hpm hp1).2 (by omega) hp_lt, hpovm,
    srmInfo_lt_obtuseAccessibleInfo (m := 3) le_rfl (by omega) hpm hp_lt, hacc⟩

end Papers.arxiv_2606_14698

end

end
