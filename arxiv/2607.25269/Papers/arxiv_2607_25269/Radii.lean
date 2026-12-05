module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nabadwip Sarkar and Pradip Das, "Improved Bohr inequalities involving Fréchet derivatives
associated with Holomorphic mappings in Banach spaces", arXiv:2607.25269,
https://arxiv.org/abs/2607.25269. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Topology.Algebra.Ring.Real

/-!
# Bohr Radii for Improved Banach-Space Bohr Inequalities

Defining polynomials, positive-root characterizations via `sInf`, strict comparison laws, and
explicit rational bounds for the auxiliary and primary Bohr radii appearing in the improved
Fréchet-derivative Bohr inequalities on complex Banach spaces (`arXiv:2607.25269`).

## Main declarations

* **Defining polynomials**:
  - `bohrAuxPolyOne`, `bohrAuxPolyOne_def`, `bohrAuxPolyOne_apply`
  - `bohrPolyOne`, `bohrPolyOne_def`, `bohrPolyOne_apply`
  - `bohrAuxPolyTwo`, `bohrAuxPolyTwo_def`, `bohrAuxPolyTwo_apply`
  - `bohrPolyTwo`, `bohrPolyTwo_def`, `bohrPolyTwo_apply`
  - `bohrPolyThree`, `bohrPolyThree_def`, `bohrPolyThree_apply`
  - `bohrPolyFour`, `bohrPolyFour_def`, `bohrPolyFour_apply`
* **First auxiliary and primary Bohr radii ($R_{1,m}$ and $R_{1,m,k}$)**:
  - `Papers.arxiv_2607_25269.bohrRadiusOneAux`, `Papers.arxiv_2607_25269.bohrRadiusOneAux_def`,
    `bohrRadiusOneAux_pos`, `bohrRadiusOneAux_lt_one`,
    `bohrAuxPolyOne_bohrRadiusOneAux`, `bohrRadiusOneAux_unique`,
    `bohrAuxPolyOne_nonneg_of_le`, `bohrAuxPolyOne_nonpos_of_le`
  - `Papers.arxiv_2607_25269.bohrRadiusOne`, `Papers.arxiv_2607_25269.bohrRadiusOne_def`,
    `bohrRadiusOne_pos`, `bohrRadiusOne_lt_bohrRadiusOneAux`,
    `bohrRadiusOne_lt_one`, `bohrPolyOne_bohrRadiusOne`,
    `bohrRadiusOne_le_of_root`, `bohrPolyOne_nonpos_of_le`
* **Second auxiliary and primary Bohr radii ($R_{2,m}$ and $R_{2,m,k}$)**:
  - `Papers.arxiv_2607_25269.bohrRadiusTwoAux`, `Papers.arxiv_2607_25269.bohrRadiusTwoAux_def`,
    `bohrRadiusTwoAux_pos`, `bohrRadiusTwoAux_lt_one`,
    `bohrAuxPolyTwo_bohrRadiusTwoAux`, `bohrRadiusTwoAux_unique`,
    `bohrAuxPolyTwo_nonneg_of_le`, `bohrAuxPolyTwo_nonpos_of_le`
  - `Papers.arxiv_2607_25269.bohrRadiusTwo`, `Papers.arxiv_2607_25269.bohrRadiusTwo_def`,
    `bohrRadiusTwo_pos`, `bohrRadiusTwo_lt_bohrRadiusTwoAux`,
    `bohrRadiusTwo_lt_one`, `bohrPolyTwo_bohrRadiusTwo`,
    `bohrRadiusTwo_le_of_root`, `bohrPolyTwo_nonpos_of_le`,
    `Papers.arxiv_2607_25269.bohrRadiusOne_lt_bohrRadiusTwo`
* **Higher-order derivative Bohr radii ($R_{3,m,N}$ and $R_{4,m,N}$)**:
  - `Papers.arxiv_2607_25269.bohrRadiusThree`, `Papers.arxiv_2607_25269.bohrRadiusThree_def`,
    `bohrRadiusThree_pos`, `bohrRadiusThree_pow_lt_half`,
    `bohrRadiusThree_lt_one`, `bohrPolyThree_bohrRadiusThree`,
    `bohrRadiusThree_unique_of_pow_lt_half`, `bohrRadiusThree_le_of_root`,
    `bohrPolyThree_nonpos_of_le`, `bohrPolyThree_pos_of_lt`
  - `Papers.arxiv_2607_25269.bohrRadiusFour`, `Papers.arxiv_2607_25269.bohrRadiusFour_def`,
    `bohrRadiusFour_pos`, `bohrRadiusFour_pow_lt_half`,
    `bohrRadiusFour_lt_one`, `bohrPolyFour_bohrRadiusFour`,
    `bohrRadiusFour_unique_of_pow_lt_half`, `bohrRadiusFour_le_of_root`,
    `bohrPolyFour_nonpos_of_le`, `bohrPolyFour_pos_of_lt`,
    `Papers.arxiv_2607_25269.bohrRadiusThree_lt_bohrRadiusFour`
* **Explicit rational witnesses**:
  - `bohrRadiusOne_one_one_lt`, `bohrRadiusTwo_one_one_lt`,
    `bohrRadiusThree_one_two_lt`, `lt_bohrRadiusFour_one_two`

## Source correspondence

* `Banach_4_S_file_.tex` (v2):
  - Theorem 3.1 (`bohrAuxPolyOne`, `bohrRadiusOneAux`, `bohrPolyOne`, `bohrRadiusOne`).
  - Theorem 3.2 (`bohrAuxPolyTwo`, `bohrRadiusTwoAux`, `bohrPolyTwo`, `bohrRadiusTwo`).
  - Theorem 3.3 (`bohrPolyThree`, `bohrRadiusThree`).
  - Theorem 3.4 (`bohrPolyFour`, `bohrRadiusFour`).
-/

@[expose] public section

namespace Papers.arxiv_2607_25269

/-! ### 1. Defining polynomials -/

/-- Auxiliary polynomial `r ^ (3 * m) - r ^ (2 * m) - 3 * r ^ m + 1` determining
`bohrRadiusOneAux`. -/
noncomputable def bohrAuxPolyOne (m : ℕ) (r : ℝ) : ℝ :=
  r ^ (3 * m) - r ^ (2 * m) - 3 * r ^ m + 1

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrAuxPolyOne`. -/
lemma bohrAuxPolyOne_def (m : ℕ) :
    bohrAuxPolyOne m = fun r : ℝ ↦ r ^ (3 * m) - r ^ (2 * m) - 3 * r ^ m + 1 := rfl

/-- Evaluation formula for `Papers.arxiv_2607_25269.bohrAuxPolyOne`. -/
@[simp, grind =]
lemma bohrAuxPolyOne_apply (m : ℕ) (r : ℝ) :
    bohrAuxPolyOne m r = r ^ (3 * m) - r ^ (2 * m) - 3 * r ^ m + 1 := rfl

/-- Primary polynomial defining `bohrRadiusOne m k` as its smallest root in `(0, 1)`. -/
noncomputable def bohrPolyOne (m k : ℕ) (r : ℝ) : ℝ :=
  (1 - r ^ k) * (-1 + 3 * r ^ m + r ^ (2 * m) - r ^ (3 * m)) +
    2 * r ^ (3 * k) * (1 - r ^ m) * (1 + r ^ m) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrPolyOne`. -/
lemma bohrPolyOne_def (m k : ℕ) :
    bohrPolyOne m k = fun r : ℝ ↦
      (1 - r ^ k) * (-1 + 3 * r ^ m + r ^ (2 * m) - r ^ (3 * m)) +
        2 * r ^ (3 * k) * (1 - r ^ m) * (1 + r ^ m) ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_2607_25269.bohrPolyOne`. -/
@[simp, grind =]
lemma bohrPolyOne_apply (m k : ℕ) (r : ℝ) :
    bohrPolyOne m k r =
      (1 - r ^ k) * (-1 + 3 * r ^ m + r ^ (2 * m) - r ^ (3 * m)) +
        2 * r ^ (3 * k) * (1 - r ^ m) * (1 + r ^ m) ^ 2 := rfl

/-- Auxiliary polynomial `r ^ (3 * m) - r ^ (2 * m) - 2 * r ^ m + 1` determining
`bohrRadiusTwoAux`. -/
noncomputable def bohrAuxPolyTwo (m : ℕ) (r : ℝ) : ℝ :=
  r ^ (3 * m) - r ^ (2 * m) - 2 * r ^ m + 1

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrAuxPolyTwo`. -/
lemma bohrAuxPolyTwo_def (m : ℕ) :
    bohrAuxPolyTwo m = fun r : ℝ ↦ r ^ (3 * m) - r ^ (2 * m) - 2 * r ^ m + 1 := rfl

/-- Evaluation formula for `Papers.arxiv_2607_25269.bohrAuxPolyTwo`. -/
@[simp, grind =]
lemma bohrAuxPolyTwo_apply (m : ℕ) (r : ℝ) :
    bohrAuxPolyTwo m r = r ^ (3 * m) - r ^ (2 * m) - 2 * r ^ m + 1 := rfl

/-- Primary polynomial defining `bohrRadiusTwo m k` as its smallest root in `(0, 1)`. -/
noncomputable def bohrPolyTwo (m k : ℕ) (r : ℝ) : ℝ :=
  -(1 - r ^ (2 * m)) * (1 - r ^ m) * (1 - r ^ k) + r ^ m * (1 - r ^ k) +
    r ^ (3 * k) * (1 + r ^ m) ^ 2 * (1 - r ^ m)

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrPolyTwo`. -/
lemma bohrPolyTwo_def (m k : ℕ) :
    bohrPolyTwo m k = fun r : ℝ ↦
      -(1 - r ^ (2 * m)) * (1 - r ^ m) * (1 - r ^ k) + r ^ m * (1 - r ^ k) +
        r ^ (3 * k) * (1 + r ^ m) ^ 2 * (1 - r ^ m) := rfl

/-- Evaluation formula for `Papers.arxiv_2607_25269.bohrPolyTwo`. -/
@[simp, grind =]
lemma bohrPolyTwo_apply (m k : ℕ) (r : ℝ) :
    bohrPolyTwo m k r =
      -(1 - r ^ (2 * m)) * (1 - r ^ m) * (1 - r ^ k) + r ^ m * (1 - r ^ k) +
        r ^ (3 * k) * (1 + r ^ m) ^ 2 * (1 - r ^ m) := rfl

/-- Polynomial defining `bohrRadiusThree m N` as its unique root in `(0, 1)`. -/
noncomputable def bohrPolyThree (m N : ℕ) (r : ℝ) : ℝ :=
  2 * r ^ (m * N) - (1 - r ^ m) ^ (N - 1) * (1 + r ^ m) * (1 - 2 * r ^ m)

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrPolyThree`. -/
lemma bohrPolyThree_def (m N : ℕ) :
    bohrPolyThree m N = fun r : ℝ ↦
      2 * r ^ (m * N) - (1 - r ^ m) ^ (N - 1) * (1 + r ^ m) * (1 - 2 * r ^ m) := rfl

/-- Evaluation formula for `Papers.arxiv_2607_25269.bohrPolyThree`. -/
@[simp, grind =]
lemma bohrPolyThree_apply (m N : ℕ) (r : ℝ) :
    bohrPolyThree m N r =
      2 * r ^ (m * N) - (1 - r ^ m) ^ (N - 1) * (1 + r ^ m) * (1 - 2 * r ^ m) := rfl

/-- Polynomial defining `bohrRadiusFour m N` as its unique root in `(0, 1)`. -/
noncomputable def bohrPolyFour (m N : ℕ) (r : ℝ) : ℝ :=
  r ^ (m * N) - (1 - r ^ m) ^ (N - 1) * (1 + r ^ m) * (1 - 2 * r ^ m)

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrPolyFour`. -/
lemma bohrPolyFour_def (m N : ℕ) :
    bohrPolyFour m N = fun r : ℝ ↦
      r ^ (m * N) - (1 - r ^ m) ^ (N - 1) * (1 + r ^ m) * (1 - 2 * r ^ m) := rfl

/-- Evaluation formula for `Papers.arxiv_2607_25269.bohrPolyFour`. -/
@[simp, grind =]
lemma bohrPolyFour_apply (m N : ℕ) (r : ℝ) :
    bohrPolyFour m N r =
      r ^ (m * N) - (1 - r ^ m) ^ (N - 1) * (1 + r ^ m) * (1 - 2 * r ^ m) := rfl

/-! ### 2. Radii definitions via `sInf` -/

/-- First auxiliary Bohr radius $R_{1,m}$, defined as the infimum of roots of
`bohrAuxPolyOne m` in `(0, 1)`. -/
noncomputable def bohrRadiusOneAux (m : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrAuxPolyOne m r = 0}

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrRadiusOneAux`. -/
lemma bohrRadiusOneAux_def (m : ℕ) :
    bohrRadiusOneAux m = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrAuxPolyOne m r = 0} := rfl

/-- First primary Bohr radius $R_{1,m,k}$, defined as the infimum of roots of
`bohrPolyOne m k` in `(0, 1)`. -/
noncomputable def bohrRadiusOne (m k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrPolyOne m k r = 0}

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrRadiusOne`. -/
lemma bohrRadiusOne_def (m k : ℕ) :
    bohrRadiusOne m k = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrPolyOne m k r = 0} := rfl

/-- Second auxiliary Bohr radius $R_{2,m}$, defined as the infimum of roots of
`bohrAuxPolyTwo m` in `(0, 1)`. -/
noncomputable def bohrRadiusTwoAux (m : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrAuxPolyTwo m r = 0}

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrRadiusTwoAux`. -/
lemma bohrRadiusTwoAux_def (m : ℕ) :
    bohrRadiusTwoAux m = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrAuxPolyTwo m r = 0} := rfl

/-- Second primary Bohr radius $R_{2,m,k}$, defined as the infimum of roots of
`bohrPolyTwo m k` in `(0, 1)`. -/
noncomputable def bohrRadiusTwo (m k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrPolyTwo m k r = 0}

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrRadiusTwo`. -/
lemma bohrRadiusTwo_def (m k : ℕ) :
    bohrRadiusTwo m k = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrPolyTwo m k r = 0} := rfl

/-- Third Bohr radius $R_{3,m,N}$, defined as the infimum of roots of
`bohrPolyThree m N` in `(0, 1)`. -/
noncomputable def bohrRadiusThree (m N : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrPolyThree m N r = 0}

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrRadiusThree`. -/
lemma bohrRadiusThree_def (m N : ℕ) :
    bohrRadiusThree m N = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrPolyThree m N r = 0} := rfl

/-- Fourth Bohr radius $R_{4,m,N}$, defined as the infimum of roots of
`bohrPolyFour m N` in `(0, 1)`. -/
noncomputable def bohrRadiusFour (m N : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrPolyFour m N r = 0}

/-- Definitional unfolding of `Papers.arxiv_2607_25269.bohrRadiusFour`. -/
lemma bohrRadiusFour_def (m N : ℕ) :
    bohrRadiusFour m N = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrPolyFour m N r = 0} := rfl

/-! ### 3. Shared real-root and monotonicity infrastructure -/

private lemma rootInf_spec {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hf0 : f 0 < 0) (hfb : 0 < f b) (hf_pos : ∀ r, b ≤ r → r < 1 → 0 < f r) :
    let s : Set ℝ := {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0}
    0 < sInf s ∧ sInf s < b ∧ sInf s < 1 ∧ f (sInf s) = 0 ∧
      (∀ r, 0 < r → r < 1 → f r = 0 → sInf s ≤ r) ∧
      (∀ r, 0 ≤ r → r ≤ sInf s → f r ≤ 0) := by
  intro s
  obtain ⟨r₀, ⟨hr₀_pos, hr₀_lt⟩, hr₀_eq⟩ :=
    intermediate_value_Ioo hb0.le hf.continuousOn ⟨hf0, hfb⟩
  have hs_ne : s.Nonempty := ⟨r₀, hr₀_pos, hr₀_lt.trans_le hb1, hr₀_eq⟩
  have hs_bdd : BddBelow s := ⟨0, fun _ hr ↦ hr.1.le⟩
  have hs_sub : s ⊆ Set.Icc 0 b ∩ f ⁻¹' {0} := by
    intro r hr
    refine ⟨⟨hr.1.le, ?_⟩, hr.2.2⟩
    by_contra! hbr
    exact (hf_pos r hbr.le hr.2.1).ne' hr.2.2
  have hclos : IsClosed (Set.Icc 0 b ∩ f ⁻¹' {0}) :=
    isClosed_Icc.inter (isClosed_singleton.preimage hf)
  have hmem : sInf s ∈ Set.Icc 0 b ∩ f ⁻¹' {0} :=
    closure_minimal hs_sub hclos (csInf_mem_closure hs_ne hs_bdd)
  have hroot : f (sInf s) = 0 := hmem.2
  have hpos : 0 < sInf s := lt_of_le_of_ne hmem.1.1 (fun h ↦ hf0.ne (h ▸ hroot))
  have hltb : sInf s < b := lt_of_le_of_ne hmem.1.2 (fun h ↦ hfb.ne' (h ▸ hroot))
  refine ⟨hpos, hltb, hltb.trans_le hb1, hroot, ?_, ?_⟩
  · exact fun r hr0 hr1 hfr ↦ csInf_le hs_bdd ⟨hr0, hr1, hfr⟩
  · intro r hr0 hr_le
    by_contra! hfr
    obtain ⟨r', ⟨hr'0, hr'r⟩, hfr'⟩ :=
      intermediate_value_Ioo hr0 hf.continuousOn ⟨hf0, hfr⟩
    have hr'_mem : r' ∈ s := ⟨hr'0, hr'r.trans_le (hr_le.trans (hltb.trans_le hb1).le), hfr'⟩
    exact (csInf_le hs_bdd hr'_mem).not_gt (hr'r.trans_le hr_le)

private noncomputable def bohrAuxPoly (c : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  r ^ (3 * m) - r ^ (2 * m) - c * r ^ m + 1

private lemma bohrAuxPoly_continuous (c : ℝ) (m : ℕ) : Continuous (bohrAuxPoly c m) := by
  unfold bohrAuxPoly
  fun_prop

private lemma bohrAuxPoly_strictAnti {c : ℝ} {m : ℕ} {r₁ r₂ : ℝ} (hc : 2 ≤ c) (hm : 1 ≤ m)
    (hr₁ : 0 ≤ r₁) (h₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ 1) :
    bohrAuxPoly c m r₂ < bohrAuxPoly c m r₁ := by
  have hm0 : m ≠ 0 := by omega
  have hu0 : 0 ≤ r₁ ^ m := pow_nonneg hr₁ m
  have huv : r₁ ^ m < r₂ ^ m := pow_lt_pow_left₀ h₁₂ hr₁ hm0
  have hv1 : r₂ ^ m ≤ 1 := pow_le_one₀ (hr₁.trans h₁₂.le) hr₂
  have hu1 : r₁ ^ m < 1 := huv.trans_le hv1
  have hu_sq : (r₁ ^ m) ^ 2 < 1 := by nlinarith
  have hv_sq : (r₂ ^ m) ^ 2 ≤ 1 := by nlinarith
  have huv_prod : 0 ≤ r₁ ^ m * (1 - r₂ ^ m) := mul_nonneg hu0 (sub_nonneg.mpr hv1)
  have hfactor : 0 < (c - 2) + (1 - (r₁ ^ m) ^ 2) + (1 - (r₂ ^ m) ^ 2) +
      r₁ ^ m * (1 - r₂ ^ m) + r₂ ^ m := by
    have hv_pos : 0 < r₂ ^ m := hu0.trans_lt huv
    linarith
  have hdiff : bohrAuxPoly c m r₁ - bohrAuxPoly c m r₂ =
      (r₂ ^ m - r₁ ^ m) * ((c - 2) + (1 - (r₁ ^ m) ^ 2) + (1 - (r₂ ^ m) ^ 2) +
        r₁ ^ m * (1 - r₂ ^ m) + r₂ ^ m) := by
    have h2₁ : r₁ ^ (2 * m) = (r₁ ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have h3₁ : r₁ ^ (3 * m) = (r₁ ^ m) ^ 3 := by rw [mul_comm, pow_mul]
    have h2₂ : r₂ ^ (2 * m) = (r₂ ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have h3₂ : r₂ ^ (3 * m) = (r₂ ^ m) ^ 3 := by rw [mul_comm, pow_mul]
    simp only [bohrAuxPoly, h2₁, h3₁, h2₂, h3₂]
    ring
  linarith [mul_pos (sub_pos.mpr huv) hfactor]

private lemma bohrAuxRadius_spec {c : ℝ} {m : ℕ} (hc : 2 ≤ c) (hm : 1 ≤ m) :
    let R : ℝ := sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrAuxPoly c m r = 0}
    0 < R ∧ R < 1 ∧ bohrAuxPoly c m R = 0 ∧
      (∀ r, 0 ≤ r → r ≤ 1 → bohrAuxPoly c m r = 0 → r = R) ∧
      (∀ r, 0 ≤ r → r ≤ R → 0 ≤ bohrAuxPoly c m r) ∧
      (∀ r, R ≤ r → r ≤ 1 → bohrAuxPoly c m r ≤ 0) := by
  intro R
  have hset : {r : ℝ | 0 < r ∧ r < 1 ∧ (-bohrAuxPoly c m r) = 0} =
      {r : ℝ | 0 < r ∧ r < 1 ∧ bohrAuxPoly c m r = 0} := by
    ext r
    simp [neg_eq_zero]
  have hf : Continuous (fun r ↦ -bohrAuxPoly c m r) := (bohrAuxPoly_continuous c m).neg
  have hf0 : -bohrAuxPoly c m 0 < 0 := by
    have hm0 : m ≠ 0 := by omega
    have h2m0 : 2 * m ≠ 0 := by omega
    have h3m0 : 3 * m ≠ 0 := by omega
    simp [bohrAuxPoly, zero_pow hm0, zero_pow h2m0, zero_pow h3m0]
  have hf1 : 0 < -bohrAuxPoly c m 1 := by
    simp only [bohrAuxPoly, one_pow]
    linarith
  obtain ⟨hpos, _, hlt1, hneg_root, _, hnonpos⟩ :=
    rootInf_spec hf one_pos le_rfl hf0 hf1 (fun _ hr1 hr1' ↦ (hr1.not_gt hr1').elim)
  rw [hset] at hpos hlt1 hneg_root hnonpos
  have hroot : bohrAuxPoly c m R = 0 := neg_eq_zero.mp hneg_root
  have hnonneg : ∀ r, 0 ≤ r → r ≤ R → 0 ≤ bohrAuxPoly c m r := fun r hr0 hrR ↦
    neg_nonpos.mp (hnonpos r hr0 hrR)
  have hnonpos' : ∀ r, R ≤ r → r ≤ 1 → bohrAuxPoly c m r ≤ 0 := by
    intro r hRr hr1
    rcases eq_or_lt_of_le hRr with rfl | hlt
    · exact hroot.le
    · exact ((bohrAuxPoly_strictAnti hc hm hpos.le hlt hr1).trans_eq hroot).le
  have huniq : ∀ r, 0 ≤ r → r ≤ 1 → bohrAuxPoly c m r = 0 → r = R := by
    intro r hr0 hr1 hfr
    rcases lt_trichotomy r R with hlt | rfl | hgt
    · have hlt' := bohrAuxPoly_strictAnti hc hm hr0 hlt hlt1.le
      linarith
    · rfl
    · have hgt' := bohrAuxPoly_strictAnti hc hm hpos.le hgt hr1
      linarith
  exact ⟨hpos, hlt1, hroot, huniq, hnonneg, hnonpos'⟩

private noncomputable def bohrPolyTail (c : ℝ) (m N : ℕ) (r : ℝ) : ℝ :=
  c * r ^ (m * N) - (1 - r ^ m) ^ (N - 1) * (1 + r ^ m) * (1 - 2 * r ^ m)

private lemma bohrPolyTail_continuous (c : ℝ) (m N : ℕ) : Continuous (bohrPolyTail c m N) := by
  unfold bohrPolyTail
  fun_prop

private lemma bohrPolyTail_pos_of_half_le {c : ℝ} {m N : ℕ} {r : ℝ} (hc : 0 < c) (hm : 1 ≤ m)
    (hr0 : 0 < r) (hr1 : r < 1) (hr_half : 1 ≤ 2 * r ^ m) :
    0 < bohrPolyTail c m N r := by
  have hm0 : m ≠ 0 := by omega
  have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0.le hr1 hm0
  have htail_nonpos : (1 - r ^ m) ^ (N - 1) * (1 + r ^ m) * (1 - 2 * r ^ m) ≤ 0 := by
    have h1 : 0 ≤ (1 - r ^ m) ^ (N - 1) := pow_nonneg (sub_nonneg.mpr hrm1.le) _
    have h2 : 0 ≤ 1 + r ^ m := by linarith [pow_nonneg hr0.le m]
    have h3 : 1 - 2 * r ^ m ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) h3
  have hlead_pos : 0 < c * r ^ (m * N) := mul_pos hc (pow_pos hr0 (m * N))
  unfold bohrPolyTail
  linarith

private lemma bohrPolyTail_lt_of_lt {c : ℝ} {m N : ℕ} {r₁ r₂ : ℝ} (hc : 0 < c) (hm : 1 ≤ m)
    (hN : 1 ≤ N) (hr₁ : 0 ≤ r₁) (h₁₂ : r₁ < r₂) (hr₂_half : 2 * r₂ ^ m ≤ 1) :
    bohrPolyTail c m N r₁ < bohrPolyTail c m N r₂ := by
  have hm0 : m ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  have hu0 : 0 ≤ r₁ ^ m := pow_nonneg hr₁ m
  have huv : r₁ ^ m < r₂ ^ m := pow_lt_pow_left₀ h₁₂ hr₁ hm0
  have hv0 : 0 < r₂ ^ m := hu0.trans_lt huv
  have hu_half : 2 * r₁ ^ m < 1 := by linarith
  have hlead : c * r₁ ^ (m * N) < c * r₂ ^ (m * N) := by
    have hpow : (r₁ ^ m) ^ N < (r₂ ^ m) ^ N := pow_lt_pow_left₀ huv hu0 hN0
    rw [← pow_mul, ← pow_mul] at hpow
    exact mul_lt_mul_of_pos_left hpow hc
  have hpow1_le : (1 - r₂ ^ m) ^ (N - 1) ≤ (1 - r₁ ^ m) ^ (N - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (N - 1)
  have hpow1_pos : 0 < (1 - r₁ ^ m) ^ (N - 1) := pow_pos (by linarith) (N - 1)
  have hquad_nonneg : 0 ≤ (1 + r₂ ^ m) * (1 - 2 * r₂ ^ m) :=
    mul_nonneg (by linarith) (by linarith)
  have hquad_lt : (1 + r₂ ^ m) * (1 - 2 * r₂ ^ m) < (1 + r₁ ^ m) * (1 - 2 * r₁ ^ m) := by
    have hdiff : (1 + r₁ ^ m) * (1 - 2 * r₁ ^ m) - (1 + r₂ ^ m) * (1 - 2 * r₂ ^ m) =
        (r₂ ^ m - r₁ ^ m) * (1 + 2 * r₁ ^ m + 2 * r₂ ^ m) := by ring
    have hpos : 0 < (r₂ ^ m - r₁ ^ m) * (1 + 2 * r₁ ^ m + 2 * r₂ ^ m) :=
      mul_pos (sub_pos.mpr huv) (by linarith)
    linarith
  have hg_lt : (1 - r₂ ^ m) ^ (N - 1) * ((1 + r₂ ^ m) * (1 - 2 * r₂ ^ m)) <
      (1 - r₁ ^ m) ^ (N - 1) * ((1 + r₁ ^ m) * (1 - 2 * r₁ ^ m)) :=
    (mul_le_mul_of_nonneg_right hpow1_le hquad_nonneg).trans_lt
      (mul_lt_mul_of_pos_left hquad_lt hpow1_pos)
  unfold bohrPolyTail
  linarith

private lemma bohrPolyTail_spec {c : ℝ} {m N : ℕ} (hc : 0 < c) (hm : 1 ≤ m) (hN : 1 ≤ N) :
    let R : ℝ := sInf {r : ℝ | 0 < r ∧ r < 1 ∧ bohrPolyTail c m N r = 0}
    0 < R ∧ 2 * R ^ m < 1 ∧ R < 1 ∧ bohrPolyTail c m N R = 0 ∧
      (∀ r, 0 ≤ r → 2 * r ^ m < 1 → bohrPolyTail c m N r = 0 → r = R) ∧
      (∀ r, 0 < r → r < 1 → bohrPolyTail c m N r = 0 → R ≤ r) ∧
      (∀ r, 0 ≤ r → r ≤ R → bohrPolyTail c m N r ≤ 0) ∧
      (∀ r, R < r → 2 * r ^ m < 1 → 0 < bohrPolyTail c m N r) := by
  intro R
  have hm0 : m ≠ 0 := by omega
  have hmN0 : m * N ≠ 0 := Nat.mul_ne_zero hm0 (by omega)
  have hf0 : bohrPolyTail c m N 0 < 0 := by
    simp [bohrPolyTail, zero_pow hm0, zero_pow hmN0]
  have hf1 : 0 < bohrPolyTail c m N 1 := by
    have hnonneg : (0 : ℝ) ≤ (0 : ℝ) ^ (N - 1) := pow_nonneg le_rfl _
    simp only [bohrPolyTail, one_pow, sub_self]
    linarith
  obtain ⟨hpos, _, hlt1, hroot, hle_of_root, hnonpos⟩ :=
    rootInf_spec (bohrPolyTail_continuous c m N) one_pos le_rfl hf0 hf1
      (fun _ hr1 hr1' ↦ (hr1.not_gt hr1').elim)
  have hpow_half : 2 * R ^ m < 1 := by
    by_contra! hge
    exact (bohrPolyTail_pos_of_half_le hc hm hpos hlt1 hge).ne' hroot
  have huniq : ∀ r, 0 ≤ r → 2 * r ^ m < 1 → bohrPolyTail c m N r = 0 → r = R := by
    intro r hr0 hr_half hfr
    rcases lt_trichotomy r R with hlt | rfl | hgt
    · have hlt' := bohrPolyTail_lt_of_lt hc hm hN hr0 hlt hpow_half.le
      linarith
    · rfl
    · have hgt' := bohrPolyTail_lt_of_lt hc hm hN hpos.le hgt hr_half.le
      linarith
  have hpos_of_lt : ∀ r, R < r → 2 * r ^ m < 1 → 0 < bohrPolyTail c m N r := by
    intro r hRr hr_half
    simpa only [hroot] using bohrPolyTail_lt_of_lt hc hm hN hpos.le hRr hr_half.le
  exact ⟨hpos, hpow_half, hlt1, hroot, huniq, hle_of_root, hnonpos, hpos_of_lt⟩

/-! ### 4. API for `bohrRadiusOneAux` and `bohrRadiusOne` -/

private lemma bohrAuxPolyOne_eq (m : ℕ) : bohrAuxPolyOne m = bohrAuxPoly 3 m := by
  funext r
  simp [bohrAuxPolyOne_apply, bohrAuxPoly]

private lemma bohrAuxPolyTwo_eq (m : ℕ) : bohrAuxPolyTwo m = bohrAuxPoly 2 m := by
  funext r
  simp [bohrAuxPolyTwo_apply, bohrAuxPoly]

private lemma bohrPolyThree_eq (m N : ℕ) : bohrPolyThree m N = bohrPolyTail 2 m N := by
  funext r
  simp [bohrPolyThree_apply, bohrPolyTail]

private lemma bohrPolyFour_eq (m N : ℕ) : bohrPolyFour m N = bohrPolyTail 1 m N := by
  funext r
  simp [bohrPolyFour_apply, bohrPolyTail]

/-- For `1 ≤ m`, `bohrRadiusOneAux m` is strictly positive. -/
theorem bohrRadiusOneAux_pos {m : ℕ} (hm : 1 ≤ m) : 0 < bohrRadiusOneAux m := by
  simpa only [bohrRadiusOneAux_def, bohrAuxPolyOne_eq] using
    (bohrAuxRadius_spec (c := 3) (by norm_num) hm).1

/-- For `1 ≤ m`, `bohrRadiusOneAux m` is strictly less than `1`. -/
theorem bohrRadiusOneAux_lt_one {m : ℕ} (hm : 1 ≤ m) : bohrRadiusOneAux m < 1 := by
  simpa only [bohrRadiusOneAux_def, bohrAuxPolyOne_eq] using
    (bohrAuxRadius_spec (c := 3) (by norm_num) hm).2.1

/-- For `1 ≤ m`, `bohrRadiusOneAux m` is a root of `bohrAuxPolyOne m`. -/
theorem bohrAuxPolyOne_bohrRadiusOneAux {m : ℕ} (hm : 1 ≤ m) :
    bohrAuxPolyOne m (bohrRadiusOneAux m) = 0 := by
  simpa only [bohrRadiusOneAux_def, bohrAuxPolyOne_eq] using
    (bohrAuxRadius_spec (c := 3) (by norm_num) hm).2.2.1

/-- For `1 ≤ m`, `bohrRadiusOneAux m` is the unique root of `bohrAuxPolyOne m` in `[0, 1]`. -/
theorem bohrRadiusOneAux_unique {m : ℕ} {r : ℝ} (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hroot : bohrAuxPolyOne m r = 0) : r = bohrRadiusOneAux m := by
  simpa only [bohrRadiusOneAux_def, bohrAuxPolyOne_eq] using
    (bohrAuxRadius_spec (c := 3) (by norm_num) hm).2.2.2.1 r hr0 hr1 (by
      simpa only [bohrAuxPolyOne_eq] using hroot)

/-- For `1 ≤ m`, `bohrAuxPolyOne m` is nonnegative on `[0, bohrRadiusOneAux m]`. -/
theorem bohrAuxPolyOne_nonneg_of_le {m : ℕ} {r : ℝ} (hm : 1 ≤ m) (hr0 : 0 ≤ r)
    (hr : r ≤ bohrRadiusOneAux m) : 0 ≤ bohrAuxPolyOne m r := by
  simpa only [bohrAuxPolyOne_eq] using
    (bohrAuxRadius_spec (c := 3) (by norm_num) hm).2.2.2.2.1 r hr0 (by
      simpa only [bohrRadiusOneAux_def, bohrAuxPolyOne_eq] using hr)

/-- For `1 ≤ m`, `bohrAuxPolyOne m` is nonpositive on `[bohrRadiusOneAux m, 1]`. -/
theorem bohrAuxPolyOne_nonpos_of_le {m : ℕ} {r : ℝ} (hm : 1 ≤ m)
    (hr : bohrRadiusOneAux m ≤ r) (hr1 : r ≤ 1) : bohrAuxPolyOne m r ≤ 0 := by
  simpa only [bohrAuxPolyOne_eq] using
    (bohrAuxRadius_spec (c := 3) (by norm_num) hm).2.2.2.2.2 r (by
      simpa only [bohrRadiusOneAux_def, bohrAuxPolyOne_eq] using hr) hr1

private lemma bohrPolyOne_continuous (m k : ℕ) : Continuous (bohrPolyOne m k) := by
  unfold bohrPolyOne
  fun_prop

private lemma bohrPolyOne_pos_of_ge {m k : ℕ} {r : ℝ} (hm : 1 ≤ m)
    (hr : bohrRadiusOneAux m ≤ r) (hr1 : r < 1) : 0 < bohrPolyOne m k r := by
  have hr0 : 0 < r := (bohrRadiusOneAux_pos hm).trans_le hr
  have hm0 : m ≠ 0 := by omega
  have haux : bohrAuxPolyOne m r ≤ 0 := bohrAuxPolyOne_nonpos_of_le hm hr hr1.le
  have h1 : 0 ≤ (1 - r ^ k) * (-1 + 3 * r ^ m + r ^ (2 * m) - r ^ (3 * m)) := by
    have h1a : 0 ≤ 1 - r ^ k := sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)
    have h1b : 0 ≤ -1 + 3 * r ^ m + r ^ (2 * m) - r ^ (3 * m) := by
      rw [bohrAuxPolyOne_apply] at haux
      linarith
    exact mul_nonneg h1a h1b
  have h2 : 0 < 2 * r ^ (3 * k) * (1 - r ^ m) * (1 + r ^ m) ^ 2 := by
    have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0.le hr1 hm0
    positivity
  rw [bohrPolyOne_apply]
  linarith

private lemma bohrRadiusOne_spec {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    0 < bohrRadiusOne m k ∧ bohrRadiusOne m k < bohrRadiusOneAux m ∧
      bohrRadiusOne m k < 1 ∧ bohrPolyOne m k (bohrRadiusOne m k) = 0 ∧
      (∀ r, 0 < r → r < 1 → bohrPolyOne m k r = 0 → bohrRadiusOne m k ≤ r) ∧
      (∀ r, 0 ≤ r → r ≤ bohrRadiusOne m k → bohrPolyOne m k r ≤ 0) := by
  have hm0 : m ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have h2m0 : 2 * m ≠ 0 := by omega
  have h3m0 : 3 * m ≠ 0 := by omega
  have h3k0 : 3 * k ≠ 0 := by omega
  have hf0 : bohrPolyOne m k 0 < 0 := by
    simp [bohrPolyOne_apply, zero_pow hm0, zero_pow hk0, zero_pow h2m0, zero_pow h3m0,
      zero_pow h3k0]
  have hb0 : 0 < bohrRadiusOneAux m := bohrRadiusOneAux_pos hm
  have hb1 : bohrRadiusOneAux m < 1 := bohrRadiusOneAux_lt_one hm
  have hfb : 0 < bohrPolyOne m k (bohrRadiusOneAux m) :=
    bohrPolyOne_pos_of_ge hm le_rfl hb1
  simpa only [bohrRadiusOne_def] using
    rootInf_spec (bohrPolyOne_continuous m k) hb0 hb1.le hf0 hfb
      (fun _ hr ↦ bohrPolyOne_pos_of_ge hm hr)

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusOne m k` is strictly positive. -/
theorem bohrRadiusOne_pos {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : 0 < bohrRadiusOne m k :=
  (bohrRadiusOne_spec hm hk).1

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusOne m k < bohrRadiusOneAux m`. -/
theorem bohrRadiusOne_lt_bohrRadiusOneAux {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    bohrRadiusOne m k < bohrRadiusOneAux m :=
  (bohrRadiusOne_spec hm hk).2.1

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusOne m k` is strictly less than `1`. -/
theorem bohrRadiusOne_lt_one {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : bohrRadiusOne m k < 1 :=
  (bohrRadiusOne_spec hm hk).2.2.1

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusOne m k` is a root of `bohrPolyOne m k`. -/
theorem bohrPolyOne_bohrRadiusOne {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    bohrPolyOne m k (bohrRadiusOne m k) = 0 :=
  (bohrRadiusOne_spec hm hk).2.2.2.1

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusOne m k` is at most any root of `bohrPolyOne m k` in
`(0, 1)`. -/
theorem bohrRadiusOne_le_of_root {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hr0 : 0 < r)
    (hr1 : r < 1) (hroot : bohrPolyOne m k r = 0) : bohrRadiusOne m k ≤ r :=
  (bohrRadiusOne_spec hm hk).2.2.2.2.1 r hr0 hr1 hroot

/-- For `1 ≤ m` and `1 ≤ k`, `bohrPolyOne m k` is nonpositive on `[0, bohrRadiusOne m k]`. -/
theorem bohrPolyOne_nonpos_of_le {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hr0 : 0 ≤ r)
    (hr : r ≤ bohrRadiusOne m k) : bohrPolyOne m k r ≤ 0 :=
  (bohrRadiusOne_spec hm hk).2.2.2.2.2 r hr0 hr

/-! ### 5. API for `bohrRadiusTwoAux`, `bohrRadiusTwo`, and comparison with `bohrRadiusOne` -/

/-- For `1 ≤ m`, `bohrRadiusTwoAux m` is strictly positive. -/
theorem bohrRadiusTwoAux_pos {m : ℕ} (hm : 1 ≤ m) : 0 < bohrRadiusTwoAux m := by
  simpa only [bohrRadiusTwoAux_def, bohrAuxPolyTwo_eq] using
    (bohrAuxRadius_spec (c := 2) (by norm_num) hm).1

/-- For `1 ≤ m`, `bohrRadiusTwoAux m` is strictly less than `1`. -/
theorem bohrRadiusTwoAux_lt_one {m : ℕ} (hm : 1 ≤ m) : bohrRadiusTwoAux m < 1 := by
  simpa only [bohrRadiusTwoAux_def, bohrAuxPolyTwo_eq] using
    (bohrAuxRadius_spec (c := 2) (by norm_num) hm).2.1

/-- For `1 ≤ m`, `bohrRadiusTwoAux m` is a root of `bohrAuxPolyTwo m`. -/
theorem bohrAuxPolyTwo_bohrRadiusTwoAux {m : ℕ} (hm : 1 ≤ m) :
    bohrAuxPolyTwo m (bohrRadiusTwoAux m) = 0 := by
  simpa only [bohrRadiusTwoAux_def, bohrAuxPolyTwo_eq] using
    (bohrAuxRadius_spec (c := 2) (by norm_num) hm).2.2.1

/-- For `1 ≤ m`, `bohrRadiusTwoAux m` is the unique root of `bohrAuxPolyTwo m` in `[0, 1]`. -/
theorem bohrRadiusTwoAux_unique {m : ℕ} {r : ℝ} (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hroot : bohrAuxPolyTwo m r = 0) : r = bohrRadiusTwoAux m := by
  simpa only [bohrRadiusTwoAux_def, bohrAuxPolyTwo_eq] using
    (bohrAuxRadius_spec (c := 2) (by norm_num) hm).2.2.2.1 r hr0 hr1 (by
      simpa only [bohrAuxPolyTwo_eq] using hroot)

/-- For `1 ≤ m`, `bohrAuxPolyTwo m` is nonnegative on `[0, bohrRadiusTwoAux m]`. -/
theorem bohrAuxPolyTwo_nonneg_of_le {m : ℕ} {r : ℝ} (hm : 1 ≤ m) (hr0 : 0 ≤ r)
    (hr : r ≤ bohrRadiusTwoAux m) : 0 ≤ bohrAuxPolyTwo m r := by
  simpa only [bohrAuxPolyTwo_eq] using
    (bohrAuxRadius_spec (c := 2) (by norm_num) hm).2.2.2.2.1 r hr0 (by
      simpa only [bohrRadiusTwoAux_def, bohrAuxPolyTwo_eq] using hr)

/-- For `1 ≤ m`, `bohrAuxPolyTwo m` is nonpositive on `[bohrRadiusTwoAux m, 1]`. -/
theorem bohrAuxPolyTwo_nonpos_of_le {m : ℕ} {r : ℝ} (hm : 1 ≤ m)
    (hr : bohrRadiusTwoAux m ≤ r) (hr1 : r ≤ 1) : bohrAuxPolyTwo m r ≤ 0 := by
  simpa only [bohrAuxPolyTwo_eq] using
    (bohrAuxRadius_spec (c := 2) (by norm_num) hm).2.2.2.2.2 r (by
      simpa only [bohrRadiusTwoAux_def, bohrAuxPolyTwo_eq] using hr) hr1

private lemma bohrPolyTwo_continuous (m k : ℕ) : Continuous (bohrPolyTwo m k) := by
  unfold bohrPolyTwo
  fun_prop

private lemma bohrPolyTwo_eq_aux (m k : ℕ) (r : ℝ) :
    bohrPolyTwo m k r =
      (1 - r ^ k) * (-bohrAuxPolyTwo m r) + r ^ (3 * k) * (1 + r ^ m) ^ 2 * (1 - r ^ m) := by
  have h2m : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
  have h3m : r ^ (3 * m) = (r ^ m) ^ 3 := by rw [mul_comm, pow_mul]
  simp only [bohrPolyTwo_apply, bohrAuxPolyTwo_apply, h2m, h3m]
  ring

private lemma bohrPolyTwo_pos_of_ge {m k : ℕ} {r : ℝ} (hm : 1 ≤ m)
    (hr : bohrRadiusTwoAux m ≤ r) (hr1 : r < 1) : 0 < bohrPolyTwo m k r := by
  have hr0 : 0 < r := (bohrRadiusTwoAux_pos hm).trans_le hr
  have hm0 : m ≠ 0 := by omega
  have haux : bohrAuxPolyTwo m r ≤ 0 := bohrAuxPolyTwo_nonpos_of_le hm hr hr1.le
  have h1 : 0 ≤ (1 - r ^ k) * (-bohrAuxPolyTwo m r) :=
    mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)) (neg_nonneg.mpr haux)
  have h2 : 0 < r ^ (3 * k) * (1 + r ^ m) ^ 2 * (1 - r ^ m) := by
    have hrm1 : r ^ m < 1 := pow_lt_one₀ hr0.le hr1 hm0
    positivity
  rw [bohrPolyTwo_eq_aux]
  linarith

private lemma bohrRadiusTwo_spec {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    0 < bohrRadiusTwo m k ∧ bohrRadiusTwo m k < bohrRadiusTwoAux m ∧
      bohrRadiusTwo m k < 1 ∧ bohrPolyTwo m k (bohrRadiusTwo m k) = 0 ∧
      (∀ r, 0 < r → r < 1 → bohrPolyTwo m k r = 0 → bohrRadiusTwo m k ≤ r) ∧
      (∀ r, 0 ≤ r → r ≤ bohrRadiusTwo m k → bohrPolyTwo m k r ≤ 0) := by
  have hm0 : m ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have h2m0 : 2 * m ≠ 0 := by omega
  have h3k0 : 3 * k ≠ 0 := by omega
  have hf0 : bohrPolyTwo m k 0 < 0 := by
    simp [bohrPolyTwo_apply, zero_pow hm0, zero_pow hk0, zero_pow h2m0, zero_pow h3k0]
  have hb0 : 0 < bohrRadiusTwoAux m := bohrRadiusTwoAux_pos hm
  have hb1 : bohrRadiusTwoAux m < 1 := bohrRadiusTwoAux_lt_one hm
  have hfb : 0 < bohrPolyTwo m k (bohrRadiusTwoAux m) :=
    bohrPolyTwo_pos_of_ge hm le_rfl hb1
  simpa only [bohrRadiusTwo_def] using
    rootInf_spec (bohrPolyTwo_continuous m k) hb0 hb1.le hf0 hfb
      (fun _ hr ↦ bohrPolyTwo_pos_of_ge hm hr)

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusTwo m k` is strictly positive. -/
theorem bohrRadiusTwo_pos {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : 0 < bohrRadiusTwo m k :=
  (bohrRadiusTwo_spec hm hk).1

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusTwo m k < bohrRadiusTwoAux m`. -/
theorem bohrRadiusTwo_lt_bohrRadiusTwoAux {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    bohrRadiusTwo m k < bohrRadiusTwoAux m :=
  (bohrRadiusTwo_spec hm hk).2.1

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusTwo m k` is strictly less than `1`. -/
theorem bohrRadiusTwo_lt_one {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : bohrRadiusTwo m k < 1 :=
  (bohrRadiusTwo_spec hm hk).2.2.1

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusTwo m k` is a root of `bohrPolyTwo m k`. -/
theorem bohrPolyTwo_bohrRadiusTwo {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    bohrPolyTwo m k (bohrRadiusTwo m k) = 0 :=
  (bohrRadiusTwo_spec hm hk).2.2.2.1

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusTwo m k` is at most any root of `bohrPolyTwo m k` in
`(0, 1)`. -/
theorem bohrRadiusTwo_le_of_root {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hr0 : 0 < r)
    (hr1 : r < 1) (hroot : bohrPolyTwo m k r = 0) : bohrRadiusTwo m k ≤ r :=
  (bohrRadiusTwo_spec hm hk).2.2.2.2.1 r hr0 hr1 hroot

/-- For `1 ≤ m` and `1 ≤ k`, `bohrPolyTwo m k` is nonpositive on `[0, bohrRadiusTwo m k]`. -/
theorem bohrPolyTwo_nonpos_of_le {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hr0 : 0 ≤ r)
    (hr : r ≤ bohrRadiusTwo m k) : bohrPolyTwo m k r ≤ 0 :=
  (bohrRadiusTwo_spec hm hk).2.2.2.2.2 r hr0 hr

/-- For `1 ≤ m` and `1 ≤ k`, `bohrRadiusOne m k < bohrRadiusTwo m k`. -/
theorem bohrRadiusOne_lt_bohrRadiusTwo {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    bohrRadiusOne m k < bohrRadiusTwo m k := by
  set r₂ := bohrRadiusTwo m k
  have hr₂_pos : 0 < r₂ := bohrRadiusTwo_pos hm hk
  have hr₂_lt1 : r₂ < 1 := bohrRadiusTwo_lt_one hm hk
  have hroot₂ : bohrPolyTwo m k r₂ = 0 := bohrPolyTwo_bohrRadiusTwo hm hk
  have hm0 : m ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hdiff : bohrPolyOne m k r₂ - bohrPolyTwo m k r₂ =
      (1 - r₂ ^ k) * r₂ ^ m + r₂ ^ (3 * k) * (1 - r₂ ^ m) * (1 + r₂ ^ m) ^ 2 := by
    have h2m : r₂ ^ (2 * m) = (r₂ ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have h3m : r₂ ^ (3 * m) = (r₂ ^ m) ^ 3 := by rw [mul_comm, pow_mul]
    simp only [bohrPolyOne_apply, bohrPolyTwo_apply, h2m, h3m]
    ring
  have hr₂k1 : r₂ ^ k < 1 := pow_lt_one₀ hr₂_pos.le hr₂_lt1 hk0
  have hr₂m1 : r₂ ^ m < 1 := pow_lt_one₀ hr₂_pos.le hr₂_lt1 hm0
  have hpos_diff : 0 < bohrPolyOne m k r₂ - bohrPolyTwo m k r₂ := by
    rw [hdiff]
    positivity
  have hpos_one : 0 < bohrPolyOne m k r₂ := by linarith
  by_contra! hle
  exact hpos_one.not_ge (bohrPolyOne_nonpos_of_le hm hk hr₂_pos.le hle)

/-! ### 6. API for `bohrRadiusThree` and `bohrRadiusFour` -/

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusThree m N` is strictly positive. -/
theorem bohrRadiusThree_pos {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) : 0 < bohrRadiusThree m N := by
  simpa only [bohrRadiusThree_def, bohrPolyThree_eq] using
    (bohrPolyTail_spec (c := 2) two_pos hm hN).1

/-- For `1 ≤ m` and `1 ≤ N`, `2 * (bohrRadiusThree m N) ^ m < 1`. -/
theorem bohrRadiusThree_pow_lt_half {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    2 * (bohrRadiusThree m N) ^ m < 1 := by
  simpa only [bohrRadiusThree_def, bohrPolyThree_eq] using
    (bohrPolyTail_spec (c := 2) two_pos hm hN).2.1

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusThree m N` is strictly less than `1`. -/
theorem bohrRadiusThree_lt_one {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) : bohrRadiusThree m N < 1 := by
  simpa only [bohrRadiusThree_def, bohrPolyThree_eq] using
    (bohrPolyTail_spec (c := 2) two_pos hm hN).2.2.1

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusThree m N` is a root of `bohrPolyThree m N`. -/
theorem bohrPolyThree_bohrRadiusThree {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    bohrPolyThree m N (bohrRadiusThree m N) = 0 := by
  simpa only [bohrRadiusThree_def, bohrPolyThree_eq] using
    (bohrPolyTail_spec (c := 2) two_pos hm hN).2.2.2.1

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusThree m N` is the unique nonnegative root `r` of
`bohrPolyThree m N` satisfying `2 * r ^ m < 1`. -/
theorem bohrRadiusThree_unique_of_pow_lt_half {m N : ℕ} {r : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hr0 : 0 ≤ r) (hr : 2 * r ^ m < 1) (hroot : bohrPolyThree m N r = 0) :
    r = bohrRadiusThree m N := by
  simpa only [bohrRadiusThree_def, bohrPolyThree_eq] using
    (bohrPolyTail_spec (c := 2) two_pos hm hN).2.2.2.2.1 r hr0 hr (by
      simpa only [bohrPolyThree_eq] using hroot)

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusThree m N` is at most any root of `bohrPolyThree m N` in
`(0, 1)`. -/
theorem bohrRadiusThree_le_of_root {m N : ℕ} {r : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hr0 : 0 < r)
    (hr1 : r < 1) (hroot : bohrPolyThree m N r = 0) : bohrRadiusThree m N ≤ r := by
  simpa only [bohrRadiusThree_def, bohrPolyThree_eq] using
    (bohrPolyTail_spec (c := 2) two_pos hm hN).2.2.2.2.2.1 r hr0 hr1 (by
      simpa only [bohrPolyThree_eq] using hroot)

/-- For `1 ≤ m` and `1 ≤ N`, `bohrPolyThree m N` is nonpositive on `[0, bohrRadiusThree m N]`. -/
theorem bohrPolyThree_nonpos_of_le {m N : ℕ} {r : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hr0 : 0 ≤ r)
    (hr : r ≤ bohrRadiusThree m N) : bohrPolyThree m N r ≤ 0 := by
  simpa only [bohrPolyThree_eq] using
    (bohrPolyTail_spec (c := 2) two_pos hm hN).2.2.2.2.2.2.1 r hr0 (by
      simpa only [bohrRadiusThree_def, bohrPolyThree_eq] using hr)

/-- For `1 ≤ m` and `1 ≤ N`, `bohrPolyThree m N` is strictly positive whenever
`bohrRadiusThree m N < r` and `2 * r ^ m < 1`. -/
theorem bohrPolyThree_pos_of_lt {m N : ℕ} {r : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hr : bohrRadiusThree m N < r) (hr_half : 2 * r ^ m < 1) : 0 < bohrPolyThree m N r := by
  simpa only [bohrPolyThree_eq] using
    (bohrPolyTail_spec (c := 2) two_pos hm hN).2.2.2.2.2.2.2 r (by
      simpa only [bohrRadiusThree_def, bohrPolyThree_eq] using hr) hr_half

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusFour m N` is strictly positive. -/
theorem bohrRadiusFour_pos {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) : 0 < bohrRadiusFour m N := by
  simpa only [bohrRadiusFour_def, bohrPolyFour_eq] using
    (bohrPolyTail_spec (c := 1) one_pos hm hN).1

/-- For `1 ≤ m` and `1 ≤ N`, `2 * (bohrRadiusFour m N) ^ m < 1`. -/
theorem bohrRadiusFour_pow_lt_half {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    2 * (bohrRadiusFour m N) ^ m < 1 := by
  simpa only [bohrRadiusFour_def, bohrPolyFour_eq] using
    (bohrPolyTail_spec (c := 1) one_pos hm hN).2.1

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusFour m N` is strictly less than `1`. -/
theorem bohrRadiusFour_lt_one {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) : bohrRadiusFour m N < 1 := by
  simpa only [bohrRadiusFour_def, bohrPolyFour_eq] using
    (bohrPolyTail_spec (c := 1) one_pos hm hN).2.2.1

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusFour m N` is a root of `bohrPolyFour m N`. -/
theorem bohrPolyFour_bohrRadiusFour {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    bohrPolyFour m N (bohrRadiusFour m N) = 0 := by
  simpa only [bohrRadiusFour_def, bohrPolyFour_eq] using
    (bohrPolyTail_spec (c := 1) one_pos hm hN).2.2.2.1

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusFour m N` is the unique nonnegative root `r` of
`bohrPolyFour m N` satisfying `2 * r ^ m < 1`. -/
theorem bohrRadiusFour_unique_of_pow_lt_half {m N : ℕ} {r : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hr0 : 0 ≤ r) (hr : 2 * r ^ m < 1) (hroot : bohrPolyFour m N r = 0) :
    r = bohrRadiusFour m N := by
  simpa only [bohrRadiusFour_def, bohrPolyFour_eq] using
    (bohrPolyTail_spec (c := 1) one_pos hm hN).2.2.2.2.1 r hr0 hr (by
      simpa only [bohrPolyFour_eq] using hroot)

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusFour m N` is at most any root of `bohrPolyFour m N` in
`(0, 1)`. -/
theorem bohrRadiusFour_le_of_root {m N : ℕ} {r : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hr0 : 0 < r)
    (hr1 : r < 1) (hroot : bohrPolyFour m N r = 0) : bohrRadiusFour m N ≤ r := by
  simpa only [bohrRadiusFour_def, bohrPolyFour_eq] using
    (bohrPolyTail_spec (c := 1) one_pos hm hN).2.2.2.2.2.1 r hr0 hr1 (by
      simpa only [bohrPolyFour_eq] using hroot)

/-- For `1 ≤ m` and `1 ≤ N`, `bohrPolyFour m N` is nonpositive on `[0, bohrRadiusFour m N]`. -/
theorem bohrPolyFour_nonpos_of_le {m N : ℕ} {r : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hr0 : 0 ≤ r)
    (hr : r ≤ bohrRadiusFour m N) : bohrPolyFour m N r ≤ 0 := by
  simpa only [bohrPolyFour_eq] using
    (bohrPolyTail_spec (c := 1) one_pos hm hN).2.2.2.2.2.2.1 r hr0 (by
      simpa only [bohrRadiusFour_def, bohrPolyFour_eq] using hr)

/-- For `1 ≤ m` and `1 ≤ N`, `bohrPolyFour m N` is strictly positive whenever
`bohrRadiusFour m N < r` and `2 * r ^ m < 1`. -/
theorem bohrPolyFour_pos_of_lt {m N : ℕ} {r : ℝ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hr : bohrRadiusFour m N < r) (hr_half : 2 * r ^ m < 1) : 0 < bohrPolyFour m N r := by
  simpa only [bohrPolyFour_eq] using
    (bohrPolyTail_spec (c := 1) one_pos hm hN).2.2.2.2.2.2.2 r (by
      simpa only [bohrRadiusFour_def, bohrPolyFour_eq] using hr) hr_half

/-- For `1 ≤ m` and `1 ≤ N`, `bohrRadiusThree m N < bohrRadiusFour m N`. -/
theorem bohrRadiusThree_lt_bohrRadiusFour {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    bohrRadiusThree m N < bohrRadiusFour m N := by
  set r₄ := bohrRadiusFour m N
  have hr₄_pos : 0 < r₄ := bohrRadiusFour_pos hm hN
  have hroot₄ : bohrPolyFour m N r₄ = 0 := bohrPolyFour_bohrRadiusFour hm hN
  have hdiff : bohrPolyThree m N r₄ - bohrPolyFour m N r₄ = r₄ ^ (m * N) := by
    simp only [bohrPolyThree_apply, bohrPolyFour_apply]
    ring
  have hpos : 0 < bohrPolyThree m N r₄ := by
    have hpow : 0 < r₄ ^ (m * N) := pow_pos hr₄_pos (m * N)
    linarith
  by_contra! hle
  exact hpos.not_ge (bohrPolyThree_nonpos_of_le hm hN hr₄_pos.le hle)

/-! ### 7. Explicit rational bounds -/

/-- Upper rational bound `bohrRadiusOne 1 1 < 289 / 1000`. -/
theorem bohrRadiusOne_one_one_lt : bohrRadiusOne 1 1 < 289 / 1000 := by
  by_contra! hle
  have hnonpos : bohrPolyOne 1 1 (289 / 1000) ≤ 0 :=
    bohrPolyOne_nonpos_of_le le_rfl le_rfl (by norm_num) hle
  have hpos : (0 : ℝ) < bohrPolyOne 1 1 (289 / 1000) := by
    simp only [bohrPolyOne_apply]
    norm_num
  exact hpos.not_ge hnonpos

/-- Upper rational bound `bohrRadiusTwo 1 1 < 398 / 1000`. -/
theorem bohrRadiusTwo_one_one_lt : bohrRadiusTwo 1 1 < 398 / 1000 := by
  by_contra! hle
  have hnonpos : bohrPolyTwo 1 1 (398 / 1000) ≤ 0 :=
    bohrPolyTwo_nonpos_of_le le_rfl le_rfl (by norm_num) hle
  have hpos : (0 : ℝ) < bohrPolyTwo 1 1 (398 / 1000) := by
    simp only [bohrPolyTwo_apply]
    norm_num
  exact hpos.not_ge hnonpos

/-- Upper rational bound `bohrRadiusThree 1 2 < 38 / 100`. -/
theorem bohrRadiusThree_one_two_lt : bohrRadiusThree 1 2 < 38 / 100 := by
  by_contra! hle
  have hnonpos : bohrPolyThree 1 2 (38 / 100) ≤ 0 :=
    bohrPolyThree_nonpos_of_le le_rfl (by omega) (by norm_num) hle
  have hpos : (0 : ℝ) < bohrPolyThree 1 2 (38 / 100) := by
    simp only [bohrPolyThree_apply]
    norm_num
  exact hpos.not_ge hnonpos

/-- Lower rational bound `38 / 100 < bohrRadiusFour 1 2`. -/
theorem lt_bohrRadiusFour_one_two : 38 / 100 < bohrRadiusFour 1 2 := by
  by_contra! hle
  have hneg : bohrPolyFour 1 2 (38 / 100) < 0 := by
    simp only [bohrPolyFour_apply]
    norm_num
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hzero : bohrPolyFour 1 2 (38 / 100) = 0 := by
      rw [← heq]
      exact bohrPolyFour_bohrRadiusFour le_rfl (by omega)
    linarith
  · have hpos : 0 < bohrPolyFour 1 2 (38 / 100) :=
      bohrPolyFour_pos_of_lt le_rfl (by omega) hlt (by norm_num)
    linarith

end Papers.arxiv_2607_25269
