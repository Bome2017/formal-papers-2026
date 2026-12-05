module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, "Optimal Online Discrepancy
   Minimization in Linear Time", arXiv:2607.04388, https://arxiv.org/abs/2607.04388. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2607_04388.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Three-Way Coupling (Section 2, Algorithm 1 and Lemma 6)

Formalization of `Three-Way-Coupling` (`alg:three-way-coupling`) and Lemma 6
(`lem:three-way-coupling`) from Ishaq Aden-Ali, *Optimal Online Discrepancy Minimization in
Linear Time* (`arXiv:2607.04388`):

- Explicit greedy feasible point `couplingX` in the box
  `∏_j [max(τ - b_j, 0), min(τ, a_j)]` satisfying `τ ≤ ∑_j x_j ≤ 2 τ`.
- Deterministic measurable coupling map `threeWayCouplingStep a b u : Fin 3 → ℤ` driven by a
  single uniform draw `u ~ Uniform(0, 1)`.
- `three_way_coupling`: Lemma 6, establishing `δ_j ∈ {-1, 0, 1}`, deterministic sum
  `δ_0 + δ_1 + δ_2 ∈ {-1, 1}`, and exact marginals `Pr(δ_j = 1) = a_j`, `Pr(δ_j = -1) = b_j`.
- `threeWayCouplingProg`: unit-cost real-RAM implementation over `Cslib.FreeM RealRAMOp` whose
  honest evaluation equals `threeWayCouplingStep` and whose query complexity is `O(1)` (at most
  `65` primitive operations for every input and every oracle).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace Papers.arxiv_2607_04388

/-! ## Greedy feasible point in the coupling box -/

/-- Threshold parameter `τ = (∑_{j=1}^3 (a_j + b_j) - 1) / 2` from Algorithm 1. -/
noncomputable def couplingTau (a b : Fin 3 → ℝ) : ℝ :=
  ((a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2) - 1) / 2

/-- Lower box bound `l_j = max(τ - b_j, 0)` from the proof of Lemma 6. -/
noncomputable def couplingLower (a b : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  max (couplingTau a b - b j) 0

/-- Upper box bound `u_j = min(τ, a_j)` from the proof of Lemma 6. -/
noncomputable def couplingUpper (a b : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  min (couplingTau a b) (a j)

/-- Explicit greedy feasible point `x ∈ ℝ^3` from Algorithm 1 (line 2) and the proof of Lemma 6:
start at `(l_0, l_1, l_2)` and increase coordinates greedily up to `u_j` until the sum reaches
at least `τ`. -/
noncomputable def couplingX (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let τ := couplingTau a b
  let l0 := couplingLower a b 0
  let l1 := couplingLower a b 1
  let l2 := couplingLower a b 2
  let u0 := couplingUpper a b 0
  let u1 := couplingUpper a b 1
  let u2 := couplingUpper a b 2
  let x0 := min u0 (l0 + max 0 (τ - (l0 + l1 + l2)))
  let x1 := min u1 (l1 + max 0 (τ - (x0 + l1 + l2)))
  let x2 := min u2 (l2 + max 0 (τ - (x0 + x1 + l2)))
  fun j ↦ if j = 0 then x0 else if j = 1 then x1 else x2

private lemma couplingX_zero (a b : Fin 3 → ℝ) :
    couplingX a b 0 =
      min (couplingUpper a b 0)
        (couplingLower a b 0 + max 0 (couplingTau a b -
          (couplingLower a b 0 + couplingLower a b 1 + couplingLower a b 2))) := by
  simp [couplingX]

private lemma couplingX_one (a b : Fin 3 → ℝ) :
    couplingX a b 1 =
      min (couplingUpper a b 1)
        (couplingLower a b 1 + max 0 (couplingTau a b -
          (couplingX a b 0 + couplingLower a b 1 + couplingLower a b 2))) := by
  simp [couplingX]

private lemma couplingX_two (a b : Fin 3 → ℝ) :
    couplingX a b 2 =
      min (couplingUpper a b 2)
        (couplingLower a b 2 + max 0 (couplingTau a b -
          (couplingX a b 0 + couplingX a b 1 + couplingLower a b 2))) := by
  simp [couplingX]

/-- Under the balance conditions of Lemma 6, `0 ≤ τ ≤ 1/2`. -/
theorem couplingTau_bounds {a b : Fin 3 → ℝ}
    (ha1 : ∀ j, a j ≤ 1 / 3) (hb1 : ∀ j, b j ≤ 1 / 3) (hsum : ∀ j, 1 / 3 ≤ a j + b j) :
    0 ≤ couplingTau a b ∧ couplingTau a b ≤ 1 / 2 := by
  unfold couplingTau
  constructor <;> linarith [ha1 0, ha1 1, ha1 2, hb1 0, hb1 1, hb1 2, hsum 0, hsum 1, hsum 2]

/-- Under the balance conditions of Lemma 6, `τ ≤ a_j + b_j` for every `j`. -/
theorem couplingTau_le_add {a b : Fin 3 → ℝ}
    (ha1 : ∀ j, a j ≤ 1 / 3) (hb1 : ∀ j, b j ≤ 1 / 3) (hsum : ∀ j, 1 / 3 ≤ a j + b j)
    (j : Fin 3) : couplingTau a b ≤ a j + b j := by
  unfold couplingTau
  fin_cases j <;> dsimp <;>
    linarith [ha1 0, ha1 1, ha1 2, hb1 0, hb1 1, hb1 2, hsum 0, hsum 1, hsum 2]

/-- Under the balance conditions of Lemma 6, the box `[l_j, u_j]` is nonempty for every `j`. -/
theorem couplingLower_le_couplingUpper {a b : Fin 3 → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1 / 3)
    (hsum : ∀ j, 1 / 3 ≤ a j + b j) (j : Fin 3) :
    couplingLower a b j ≤ couplingUpper a b j := by
  unfold couplingLower couplingUpper
  have hτ := couplingTau_bounds ha1 hb1 hsum
  have hle := couplingTau_le_add ha1 hb1 hsum j
  exact max_le (le_min (by linarith [hb0 j]) (by linarith)) (le_min hτ.1 (ha0 j))

/-- The sum of upper box bounds is at least `τ`. -/
theorem couplingTau_le_sum_couplingUpper {a b : Fin 3 → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb1 : ∀ j, b j ≤ 1 / 3) (hsum : ∀ j, 1 / 3 ≤ a j + b j) :
    couplingTau a b ≤ couplingUpper a b 0 + couplingUpper a b 1 + couplingUpper a b 2 := by
  unfold couplingUpper
  have hτ := couplingTau_bounds ha1 hb1 hsum
  have h0 : 0 ≤ min (couplingTau a b) (a 0) := le_min hτ.1 (ha0 0)
  have h1 : 0 ≤ min (couplingTau a b) (a 1) := le_min hτ.1 (ha0 1)
  have h2 : 0 ≤ min (couplingTau a b) (a 2) := le_min hτ.1 (ha0 2)
  rcases min_cases (couplingTau a b) (a 0) with ⟨he0, _⟩ | ⟨he0, _⟩
  · linarith
  · rcases min_cases (couplingTau a b) (a 1) with ⟨he1, _⟩ | ⟨he1, _⟩
    · linarith
    · rcases min_cases (couplingTau a b) (a 2) with ⟨he2, _⟩ | ⟨he2, _⟩
      · linarith
      · rw [he0, he1, he2]
        unfold couplingTau at *
        linarith [hb1 0, hb1 1, hb1 2]

/-- The sum of lower box bounds is at most `2 * τ`. -/
theorem sum_couplingLower_le_two_mul_tau {a b : Fin 3 → ℝ}
    (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1 / 3) (hsum : ∀ j, 1 / 3 ≤ a j + b j) :
    couplingLower a b 0 + couplingLower a b 1 + couplingLower a b 2 ≤ 2 * couplingTau a b := by
  have hτ := couplingTau_bounds ha1 hb1 hsum
  have hrewrite : ∀ j, couplingLower a b j = couplingTau a b - min (couplingTau a b) (b j) :=
    fun j ↦ by
      unfold couplingLower
      rcases le_total (couplingTau a b) (b j) with h | h
      · rw [max_eq_right (by linarith), min_eq_left h, sub_self]
      · rw [max_eq_left (by linarith), min_eq_right h]
  rw [hrewrite 0, hrewrite 1, hrewrite 2]
  have hm0 : 0 ≤ min (couplingTau a b) (b 0) := le_min hτ.1 (hb0 0)
  have hm1 : 0 ≤ min (couplingTau a b) (b 1) := le_min hτ.1 (hb0 1)
  have hm2 : 0 ≤ min (couplingTau a b) (b 2) := le_min hτ.1 (hb0 2)
  have hmin_ge : couplingTau a b ≤
      min (couplingTau a b) (b 0) + min (couplingTau a b) (b 1) + min (couplingTau a b) (b 2) := by
    rcases min_cases (couplingTau a b) (b 0) with ⟨he0, _⟩ | ⟨he0, _⟩
    · linarith
    · rcases min_cases (couplingTau a b) (b 1) with ⟨he1, _⟩ | ⟨he1, _⟩
      · linarith
      · rcases min_cases (couplingTau a b) (b 2) with ⟨he2, _⟩ | ⟨he2, _⟩
        · linarith
        · rw [he0, he1, he2]
          unfold couplingTau at *
          linarith [ha1 0, ha1 1, ha1 2]
  linarith

/-- The greedy point `couplingX a b` lies in the box `∏_j [l_j, u_j]`. -/
theorem couplingX_mem_box {a b : Fin 3 → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1 / 3)
    (hsum : ∀ j, 1 / 3 ≤ a j + b j) (j : Fin 3) :
    couplingLower a b j ≤ couplingX a b j ∧ couplingX a b j ≤ couplingUpper a b j := by
  have hlu := couplingLower_le_couplingUpper ha0 ha1 hb0 hb1 hsum
  fin_cases j
  · change couplingLower a b 0 ≤ couplingX a b 0 ∧ couplingX a b 0 ≤ couplingUpper a b 0
    rw [couplingX_zero]
    exact ⟨le_min (hlu 0) (by linarith [le_max_left (0 : ℝ) (couplingTau a b -
      (couplingLower a b 0 + couplingLower a b 1 + couplingLower a b 2))]), min_le_left _ _⟩
  · change couplingLower a b 1 ≤ couplingX a b 1 ∧ couplingX a b 1 ≤ couplingUpper a b 1
    rw [couplingX_one]
    exact ⟨le_min (hlu 1) (by linarith [le_max_left (0 : ℝ) (couplingTau a b -
      (couplingX a b 0 + couplingLower a b 1 + couplingLower a b 2))]), min_le_left _ _⟩
  · change couplingLower a b 2 ≤ couplingX a b 2 ∧ couplingX a b 2 ≤ couplingUpper a b 2
    rw [couplingX_two]
    exact ⟨le_min (hlu 2) (by linarith [le_max_left (0 : ℝ) (couplingTau a b -
      (couplingX a b 0 + couplingX a b 1 + couplingLower a b 2))]), min_le_left _ _⟩

/-- The greedy point `couplingX a b` satisfies the sum constraint `τ ≤ x_0 + x_1 + x_2 ≤ 2 τ`
(`eq:x-constraints`). -/
theorem couplingX_sum_bounds {a b : Fin 3 → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1 / 3)
    (hsum : ∀ j, 1 / 3 ≤ a j + b j) :
    couplingTau a b ≤ couplingX a b 0 + couplingX a b 1 + couplingX a b 2 ∧
      couplingX a b 0 + couplingX a b 1 + couplingX a b 2 ≤ 2 * couplingTau a b := by
  have hτ := couplingTau_bounds ha1 hb1 hsum
  have hbox := couplingX_mem_box ha0 ha1 hb0 hb1 hsum
  have hU := couplingTau_le_sum_couplingUpper ha0 ha1 hb1 hsum
  have hL := sum_couplingLower_le_two_mul_tau ha1 hb0 hb1 hsum
  set τ := couplingTau a b
  set l0 := couplingLower a b 0
  set l1 := couplingLower a b 1
  set l2 := couplingLower a b 2
  set u0 := couplingUpper a b 0
  set u1 := couplingUpper a b 1
  set u2 := couplingUpper a b 2
  set x0 := couplingX a b 0
  set x1 := couplingX a b 1
  set x2 := couplingX a b 2
  have hx0_def : x0 = min u0 (l0 + max 0 (τ - (l0 + l1 + l2))) := couplingX_zero a b
  have hx1_def : x1 = min u1 (l1 + max 0 (τ - (x0 + l1 + l2))) := couplingX_one a b
  have hx2_def : x2 = min u2 (l2 + max 0 (τ - (x0 + x1 + l2))) := couplingX_two a b
  constructor
  · by_contra hlt
    push Not at hlt
    have hx2_lt : x2 < l2 + max 0 (τ - (x0 + x1 + l2)) := by
      linarith [le_max_right (0 : ℝ) (τ - (x0 + x1 + l2))]
    have hx2_eq : x2 = u2 := by
      rcases min_cases u2 (l2 + max 0 (τ - (x0 + x1 + l2))) with ⟨he, _⟩ | ⟨he, _⟩
      · exact hx2_def.trans he
      · linarith [hx2_def.trans he]
    have hx1_lt : x1 < l1 + max 0 (τ - (x0 + l1 + l2)) := by
      linarith [le_max_right (0 : ℝ) (τ - (x0 + l1 + l2)), (hbox 2).1]
    have hx1_eq : x1 = u1 := by
      rcases min_cases u1 (l1 + max 0 (τ - (x0 + l1 + l2))) with ⟨he, _⟩ | ⟨he, _⟩
      · exact hx1_def.trans he
      · linarith [hx1_def.trans he]
    have hx0_lt : x0 < l0 + max 0 (τ - (l0 + l1 + l2)) := by
      linarith [le_max_right (0 : ℝ) (τ - (l0 + l1 + l2)), (hbox 1).1, (hbox 2).1]
    have hx0_eq : x0 = u0 := by
      rcases min_cases u0 (l0 + max 0 (τ - (l0 + l1 + l2))) with ⟨he, _⟩ | ⟨he, _⟩
      · exact hx0_def.trans he
      · linarith [hx0_def.trans he]
    linarith
  · have hstep0 : x0 + l1 + l2 ≤ 2 * τ := by
      have hle : x0 ≤ l0 + max 0 (τ - (l0 + l1 + l2)) := hx0_def ▸ min_le_right _ _
      rcases max_cases (0 : ℝ) (τ - (l0 + l1 + l2)) with ⟨he, _⟩ | ⟨he, _⟩ <;> linarith
    have hstep1 : x0 + x1 + l2 ≤ 2 * τ := by
      have hle : x1 ≤ l1 + max 0 (τ - (x0 + l1 + l2)) := hx1_def ▸ min_le_right _ _
      rcases max_cases (0 : ℝ) (τ - (x0 + l1 + l2)) with ⟨he, _⟩ | ⟨he, _⟩ <;> linarith
    have hle2 : x2 ≤ l2 + max 0 (τ - (x0 + x1 + l2)) := hx2_def ▸ min_le_right _ _
    rcases max_cases (0 : ℝ) (τ - (x0 + x1 + l2)) with ⟨he, _⟩ | ⟨he, _⟩ <;> linarith

/-! ## Algorithm 1 (`Three-Way-Coupling`) and Lemma 6 -/

/-- Indicator of a half-open interval `[lo, hi)` returning `1` or `0` in `ℤ`. -/
noncomputable def intervalInd (lo hi y : ℝ) : ℤ := by
  classical
  exact if lo ≤ y ∧ y < hi then 1 else 0

/-- Signed standard basis vector `s • e_j` in `Fin 3 → ℤ`. -/
def signedBasis (j : Fin 3) (s : ℤ) : Fin 3 → ℤ :=
  fun k ↦ if k = j then s else 0

/-- Branch 1 of Algorithm 1 (`0 ≤ u < τ`): wrap-around interval coupling producing
`δ ∈ {-1, 1}^3` with `δ_0 + δ_1 + δ_2 ∈ {-1, 1}`. -/
noncomputable def threeWayBranch1 (x : Fin 3 → ℝ) (τ u : ℝ) : Fin 3 → ℤ :=
  let q0 := x 0 / τ
  let q1 := x 1 / τ
  let q2 := x 2 / τ
  let c1 := q0
  let c2 := q0 + q1
  let c3 := q0 + q1 + q2
  let u' := u / τ
  let z0 := intervalInd 0 c1 u' + intervalInd 0 c1 (u' + 1)
  let z1 := intervalInd c1 c2 u' + intervalInd c1 c2 (u' + 1)
  let z2 := intervalInd c2 c3 u' + intervalInd c2 c3 (u' + 1)
  fun j ↦ if j = 0 then 2 * z0 - 1 else if j = 1 then 2 * z1 - 1 else 2 * z2 - 1

private lemma threeWayBranch1_zero (x : Fin 3 → ℝ) (τ u : ℝ) :
    threeWayBranch1 x τ u 0 =
      2 * (intervalInd 0 (x 0 / τ) (u / τ) + intervalInd 0 (x 0 / τ) (u / τ + 1)) - 1 := by
  simp [threeWayBranch1]

private lemma threeWayBranch1_one (x : Fin 3 → ℝ) (τ u : ℝ) :
    threeWayBranch1 x τ u 1 =
      2 * (intervalInd (x 0 / τ) (x 0 / τ + x 1 / τ) (u / τ) +
        intervalInd (x 0 / τ) (x 0 / τ + x 1 / τ) (u / τ + 1)) - 1 := by
  simp [threeWayBranch1]

private lemma threeWayBranch1_two (x : Fin 3 → ℝ) (τ u : ℝ) :
    threeWayBranch1 x τ u 2 =
      2 * (intervalInd (x 0 / τ + x 1 / τ) (x 0 / τ + x 1 / τ + x 2 / τ) (u / τ) +
        intervalInd (x 0 / τ + x 1 / τ) (x 0 / τ + x 1 / τ + x 2 / τ) (u / τ + 1)) - 1 := by
  simp [threeWayBranch1]

/-- Branch 2 of Algorithm 1 (`u ≥ τ`): sample `δ ∈ {± e_0, ± e_1, ± e_2}` by partitioning
`[τ, 1)` into six intervals of lengths `a_j - x_j` and `b_j - τ + x_j`. -/
noncomputable def threeWayBranch2 (a b x : Fin 3 → ℝ) (τ u : ℝ) : Fin 3 → ℤ := by
  classical
  let t1 := τ + (a 0 - x 0)
  let t2 := t1 + (b 0 - τ + x 0)
  let t3 := t2 + (a 1 - x 1)
  let t4 := t3 + (b 1 - τ + x 1)
  let t5 := t4 + (a 2 - x 2)
  exact
    if u < t1 then signedBasis 0 1
    else if u < t2 then signedBasis 0 (-1)
    else if u < t3 then signedBasis 1 1
    else if u < t4 then signedBasis 1 (-1)
    else if u < t5 then signedBasis 2 1
    else signedBasis 2 (-1)

/-- **Algorithm 1 (`alg:three-way-coupling`)**: deterministic measurable realization of
`Three-Way-Coupling` driven by a uniform sample `u ~ Uniform(0, 1)`. -/
noncomputable def threeWayCouplingStep (a b : Fin 3 → ℝ) (u : ℝ) : Fin 3 → ℤ := by
  classical
  exact
    if 0 ≤ u ∧ u < couplingTau a b then
      threeWayBranch1 (couplingX a b) (couplingTau a b) u
    else
      threeWayBranch2 a b (couplingX a b) (couplingTau a b) u

private lemma threeWayCouplingStep_of_mem {a b : Fin 3 → ℝ} {u : ℝ}
    (hu : 0 ≤ u ∧ u < couplingTau a b) :
    threeWayCouplingStep a b u = threeWayBranch1 (couplingX a b) (couplingTau a b) u := by
  classical
  unfold threeWayCouplingStep
  simp [hu]

private lemma threeWayCouplingStep_of_not_mem {a b : Fin 3 → ℝ} {u : ℝ}
    (hu : ¬(0 ≤ u ∧ u < couplingTau a b)) :
    threeWayCouplingStep a b u = threeWayBranch2 a b (couplingX a b) (couplingTau a b) u := by
  classical
  unfold threeWayCouplingStep
  simp [hu]

private lemma sum_intervalInd_partition {c1 c2 c3 y : ℝ}
    (hc01 : 0 ≤ c1) (hc12 : c1 ≤ c2) (hc23 : c2 ≤ c3) :
    intervalInd 0 c1 y + intervalInd c1 c2 y + intervalInd c2 c3 y = intervalInd 0 c3 y := by
  classical
  unfold intervalInd
  by_cases h0 : 0 ≤ y <;> by_cases h1 : y < c1 <;> by_cases h2 : y < c2 <;> by_cases h3 : y < c3
  all_goals
    simp only [h0, h1, h2, h3, and_true, and_false, ↓reduceIte]
    try split_ifs
    all_goals first | rfl | omega | linarith

private lemma intervalInd_add_shift_le_one {lo hi y : ℝ} (hlen : hi - lo ≤ 1) :
    intervalInd lo hi y + intervalInd lo hi (y + 1) ≤ 1 := by
  classical
  unfold intervalInd
  split_ifs <;> first | omega | linarith

private lemma intervalInd_nonneg (lo hi y : ℝ) : 0 ≤ intervalInd lo hi y := by
  classical
  unfold intervalInd
  split_ifs <;> omega

/-- Deterministic guarantees of Algorithm 1: for every `u ∈ ℝ`, every coordinate of
`threeWayCouplingStep a b u` lies in `{-1, 0, 1}` and their sum lies in `{-1, 1}`. -/
theorem threeWayCouplingStep_deterministic {a b : Fin 3 → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1 / 3)
    (hsum : ∀ j, 1 / 3 ≤ a j + b j) (u : ℝ) :
    (∀ j : Fin 3, threeWayCouplingStep a b u j ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∑ j : Fin 3, threeWayCouplingStep a b u j) ∈ ({-1, 1} : Set ℤ) := by
  classical
  by_cases hu : 0 ≤ u ∧ u < couplingTau a b
  · rw [threeWayCouplingStep_of_mem hu]
    have hτpos : 0 < couplingTau a b := lt_of_le_of_lt hu.1 hu.2
    have hbox := couplingX_mem_box ha0 ha1 hb0 hb1 hsum
    have hxsum := couplingX_sum_bounds ha0 ha1 hb0 hb1 hsum
    have hx_nonneg : ∀ j, 0 ≤ couplingX a b j := fun j ↦
      le_trans (le_max_right _ _) (hbox j).1
    have hx_le_tau : ∀ j, couplingX a b j ≤ couplingTau a b := fun j ↦
      le_trans (hbox j).2 (min_le_left _ _)
    set τ := couplingTau a b
    set q0 := couplingX a b 0 / τ
    set q1 := couplingX a b 1 / τ
    set q2 := couplingX a b 2 / τ
    have hq0 : 0 ≤ q0 ∧ q0 ≤ 1 :=
      ⟨div_nonneg (hx_nonneg 0) hτpos.le, (div_le_one hτpos).mpr (hx_le_tau 0)⟩
    have hq1 : 0 ≤ q1 ∧ q1 ≤ 1 :=
      ⟨div_nonneg (hx_nonneg 1) hτpos.le, (div_le_one hτpos).mpr (hx_le_tau 1)⟩
    have hq2 : 0 ≤ q2 ∧ q2 ≤ 1 :=
      ⟨div_nonneg (hx_nonneg 2) hτpos.le, (div_le_one hτpos).mpr (hx_le_tau 2)⟩
    have hQ1 : 1 ≤ q0 + q1 + q2 := by
      have : (couplingX a b 0 + couplingX a b 1 + couplingX a b 2) / τ = q0 + q1 + q2 := by ring
      rw [← this, one_le_div hτpos]
      exact hxsum.1
    set u' := u / τ
    have hu'0 : 0 ≤ u' := div_nonneg hu.1 hτpos.le
    have hu'1 : u' < 1 := (div_lt_one hτpos).mpr hu.2
    have hz0 : 0 ≤ intervalInd 0 q0 u' + intervalInd 0 q0 (u' + 1) ∧
        intervalInd 0 q0 u' + intervalInd 0 q0 (u' + 1) ≤ 1 :=
      ⟨add_nonneg (intervalInd_nonneg _ _ _) (intervalInd_nonneg _ _ _),
        intervalInd_add_shift_le_one (by linarith [hq0.2])⟩
    have hz1 : 0 ≤ intervalInd q0 (q0 + q1) u' + intervalInd q0 (q0 + q1) (u' + 1) ∧
        intervalInd q0 (q0 + q1) u' + intervalInd q0 (q0 + q1) (u' + 1) ≤ 1 :=
      ⟨add_nonneg (intervalInd_nonneg _ _ _) (intervalInd_nonneg _ _ _),
        intervalInd_add_shift_le_one (by linarith [hq1.2])⟩
    have hz2 : 0 ≤ intervalInd (q0 + q1) (q0 + q1 + q2) u' +
          intervalInd (q0 + q1) (q0 + q1 + q2) (u' + 1) ∧
        intervalInd (q0 + q1) (q0 + q1 + q2) u' +
          intervalInd (q0 + q1) (q0 + q1 + q2) (u' + 1) ≤ 1 :=
      ⟨add_nonneg (intervalInd_nonneg _ _ _) (intervalInd_nonneg _ _ _),
        intervalInd_add_shift_le_one (by linarith [hq2.2])⟩
    have hb1_0 : threeWayBranch1 (couplingX a b) τ u 0 =
        2 * (intervalInd 0 q0 u' + intervalInd 0 q0 (u' + 1)) - 1 :=
      threeWayBranch1_zero (couplingX a b) τ u
    have hb1_1 : threeWayBranch1 (couplingX a b) τ u 1 =
        2 * (intervalInd q0 (q0 + q1) u' + intervalInd q0 (q0 + q1) (u' + 1)) - 1 :=
      threeWayBranch1_one (couplingX a b) τ u
    have hb1_2 : threeWayBranch1 (couplingX a b) τ u 2 =
        2 * (intervalInd (q0 + q1) (q0 + q1 + q2) u' +
          intervalInd (q0 + q1) (q0 + q1 + q2) (u' + 1)) - 1 :=
      threeWayBranch1_two (couplingX a b) τ u
    constructor
    · intro j
      fin_cases j
      · change threeWayBranch1 (couplingX a b) τ u 0 ∈ ({-1, 0, 1} : Set ℤ)
        rw [hb1_0]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      · change threeWayBranch1 (couplingX a b) τ u 1 ∈ ({-1, 0, 1} : Set ℤ)
        rw [hb1_1]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      · change threeWayBranch1 (couplingX a b) τ u 2 ∈ ({-1, 0, 1} : Set ℤ)
        rw [hb1_2]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    · have hpart1 := sum_intervalInd_partition (c1 := q0) (c2 := q0 + q1)
        (c3 := q0 + q1 + q2) (y := u') hq0.1 (by linarith [hq1.1]) (by linarith [hq2.1])
      have hpart2 := sum_intervalInd_partition (c1 := q0) (c2 := q0 + q1)
        (c3 := q0 + q1 + q2) (y := u' + 1) hq0.1 (by linarith [hq1.1]) (by linarith [hq2.1])
      have hind1 : intervalInd 0 (q0 + q1 + q2) u' = 1 := by
        unfold intervalInd
        have hcond : 0 ≤ u' ∧ u' < q0 + q1 + q2 := ⟨hu'0, lt_of_lt_of_le hu'1 hQ1⟩
        simp [hcond]
      have hind2_0 : 0 ≤ intervalInd 0 (q0 + q1 + q2) (u' + 1) := intervalInd_nonneg _ _ _
      have hind2_1 : intervalInd 0 (q0 + q1 + q2) (u' + 1) ≤ 1 := by
        unfold intervalInd; split_ifs <;> omega
      rw [Fin.sum_univ_three, hb1_0, hb1_1, hb1_2]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
  · rw [threeWayCouplingStep_of_not_mem hu]
    unfold threeWayBranch2
    split_ifs <;>
      · refine ⟨fun j ↦ ?_, ?_⟩
        · fin_cases j <;> simp [signedBasis]
        · rw [Fin.sum_univ_three]; simp [signedBasis]

/-! ## Measurability of `threeWayCouplingStep` -/

private lemma measurable_couplingTau :
    Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ couplingTau p.1 p.2) := by
  unfold couplingTau
  fun_prop

private lemma measurable_couplingLower (j : Fin 3) :
    Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ couplingLower p.1 p.2 j) := by
  unfold couplingLower
  exact (measurable_couplingTau.sub
    ((measurable_pi_apply j).comp measurable_snd)).max measurable_const

private lemma measurable_couplingUpper (j : Fin 3) :
    Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ couplingUpper p.1 p.2 j) := by
  unfold couplingUpper
  exact measurable_couplingTau.min ((measurable_pi_apply j).comp measurable_fst)

private lemma measurable_couplingX_coord (j : Fin 3) :
    Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ couplingX p.1 p.2 j) := by
  have hl0 := measurable_couplingLower 0
  have hl1 := measurable_couplingLower 1
  have hl2 := measurable_couplingLower 2
  have hu0 := measurable_couplingUpper 0
  have hu1 := measurable_couplingUpper 1
  have hu2 := measurable_couplingUpper 2
  have hτ := measurable_couplingTau
  have hx0 : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ couplingX p.1 p.2 0) := by
    simp_rw [couplingX_zero]
    exact hu0.min (hl0.add (measurable_const.max (hτ.sub ((hl0.add hl1).add hl2))))
  have hx1 : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ couplingX p.1 p.2 1) := by
    simp_rw [couplingX_one]
    exact hu1.min (hl1.add (measurable_const.max (hτ.sub ((hx0.add hl1).add hl2))))
  have hx2 : Measurable (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ couplingX p.1 p.2 2) := by
    simp_rw [couplingX_two]
    exact hu2.min (hl2.add (measurable_const.max (hτ.sub ((hx0.add hx1).add hl2))))
  fin_cases j
  · exact hx0
  · exact hx1
  · exact hx2

private lemma measurable_intervalInd {α : Type*} [MeasurableSpace α]
    {lo hi y : α → ℝ} (hlo : Measurable lo) (hhi : Measurable hi) (hy : Measurable y) :
    Measurable (fun a ↦ intervalInd (lo a) (hi a) (y a)) := by
  classical
  unfold intervalInd
  exact Measurable.ite ((measurableSet_le hlo hy).inter (measurableSet_lt hy hhi))
    measurable_const measurable_const

/-- Joint measurability of `threeWayCouplingStep` in `((a, b), u)`. -/
@[fun_prop]
theorem measurable_threeWayCouplingStep :
    Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
      threeWayCouplingStep q.1.1 q.1.2 q.2) := by
  classical
  rw [measurable_pi_iff]
  intro j
  have hτ : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦ couplingTau q.1.1 q.1.2) :=
    measurable_couplingTau.comp measurable_fst
  have hu : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦ q.2) := measurable_snd
  have hx : ∀ i, Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
      couplingX q.1.1 q.1.2 i) :=
    fun i ↦ (measurable_couplingX_coord i).comp measurable_fst
  have ha : ∀ i, Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦ q.1.1 i) :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hb : ∀ i, Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦ q.1.2 i) :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have hcond : MeasurableSet {q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ |
      0 ≤ q.2 ∧ q.2 < couplingTau q.1.1 q.1.2} :=
    (measurableSet_le measurable_const hu).inter (measurableSet_lt hu hτ)
  have hb1 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
      threeWayBranch1 (couplingX q.1.1 q.1.2) (couplingTau q.1.1 q.1.2) q.2 j) := by
    have hq0 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        couplingX q.1.1 q.1.2 0 / couplingTau q.1.1 q.1.2) := (hx 0).div hτ
    have hq1 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        couplingX q.1.1 q.1.2 1 / couplingTau q.1.1 q.1.2) := (hx 1).div hτ
    have hq2 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        couplingX q.1.1 q.1.2 2 / couplingTau q.1.1 q.1.2) := (hx 2).div hτ
    have hu' : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        q.2 / couplingTau q.1.1 q.1.2) := hu.div hτ
    fin_cases j
    · change Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        threeWayBranch1 (couplingX q.1.1 q.1.2) (couplingTau q.1.1 q.1.2) q.2 0)
      simp_rw [threeWayBranch1_zero]
      exact (measurable_const.mul ((measurable_intervalInd measurable_const hq0 hu').add
        (measurable_intervalInd measurable_const hq0 (hu'.add measurable_const)))).sub
        measurable_const
    · change Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        threeWayBranch1 (couplingX q.1.1 q.1.2) (couplingTau q.1.1 q.1.2) q.2 1)
      simp_rw [threeWayBranch1_one]
      exact (measurable_const.mul ((measurable_intervalInd hq0 (hq0.add hq1) hu').add
        (measurable_intervalInd hq0 (hq0.add hq1) (hu'.add measurable_const)))).sub
        measurable_const
    · change Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        threeWayBranch1 (couplingX q.1.1 q.1.2) (couplingTau q.1.1 q.1.2) q.2 2)
      simp_rw [threeWayBranch1_two]
      exact (measurable_const.mul
        ((measurable_intervalInd (hq0.add hq1) ((hq0.add hq1).add hq2) hu').add
          (measurable_intervalInd (hq0.add hq1) ((hq0.add hq1).add hq2)
            (hu'.add measurable_const)))).sub measurable_const
  have hb2 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
      threeWayBranch2 q.1.1 q.1.2 (couplingX q.1.1 q.1.2) (couplingTau q.1.1 q.1.2) q.2 j) := by
    have ht1 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        couplingTau q.1.1 q.1.2 + (q.1.1 0 - couplingX q.1.1 q.1.2 0)) :=
      hτ.add ((ha 0).sub (hx 0))
    have ht2 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        couplingTau q.1.1 q.1.2 + (q.1.1 0 - couplingX q.1.1 q.1.2 0) +
          (q.1.2 0 - couplingTau q.1.1 q.1.2 + couplingX q.1.1 q.1.2 0)) :=
      ht1.add (((hb 0).sub hτ).add (hx 0))
    have ht3 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        couplingTau q.1.1 q.1.2 + (q.1.1 0 - couplingX q.1.1 q.1.2 0) +
          (q.1.2 0 - couplingTau q.1.1 q.1.2 + couplingX q.1.1 q.1.2 0) +
          (q.1.1 1 - couplingX q.1.1 q.1.2 1)) :=
      ht2.add ((ha 1).sub (hx 1))
    have ht4 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        couplingTau q.1.1 q.1.2 + (q.1.1 0 - couplingX q.1.1 q.1.2 0) +
          (q.1.2 0 - couplingTau q.1.1 q.1.2 + couplingX q.1.1 q.1.2 0) +
          (q.1.1 1 - couplingX q.1.1 q.1.2 1) +
          (q.1.2 1 - couplingTau q.1.1 q.1.2 + couplingX q.1.1 q.1.2 1)) :=
      ht3.add (((hb 1).sub hτ).add (hx 1))
    have ht5 : Measurable (fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ ↦
        couplingTau q.1.1 q.1.2 + (q.1.1 0 - couplingX q.1.1 q.1.2 0) +
          (q.1.2 0 - couplingTau q.1.1 q.1.2 + couplingX q.1.1 q.1.2 0) +
          (q.1.1 1 - couplingX q.1.1 q.1.2 1) +
          (q.1.2 1 - couplingTau q.1.1 q.1.2 + couplingX q.1.1 q.1.2 1) +
          (q.1.1 2 - couplingX q.1.1 q.1.2 2)) :=
      ht4.add ((ha 2).sub (hx 2))
    simp only [threeWayBranch2, apply_ite (fun f : Fin 3 → ℤ ↦ f j)]
    refine Measurable.ite (measurableSet_lt hu ht1) measurable_const ?_
    refine Measurable.ite (measurableSet_lt hu ht2) measurable_const ?_
    refine Measurable.ite (measurableSet_lt hu ht3) measurable_const ?_
    refine Measurable.ite (measurableSet_lt hu ht4) measurable_const ?_
    exact Measurable.ite (measurableSet_lt hu ht5) measurable_const measurable_const
  simp only [threeWayCouplingStep, apply_ite (fun f : Fin 3 → ℤ ↦ f j)]
  exact Measurable.ite hcond hb1 hb2

/-! ## Exact marginals under `Uniform(0, 1)` (Lemma 6) -/

private lemma uniformMeasure_Ico {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 (Set.Ico p q) = ENNReal.ofReal (q - p) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hnorm : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by simp
  rw [hnorm, one_mul]
  by_cases hp : p = 0
  · subst hp
    have hinter : Set.Ico (0 : ℝ) q ∩ Set.Ioc 0 1 = Set.Ioo 0 q := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨_, huq⟩, hu0, _⟩; exact ⟨hu0, huq⟩
      · rintro ⟨hu0, huq⟩; exact ⟨⟨hu0.le, huq⟩, hu0, huq.le.trans hq1⟩
    rw [hinter, Real.volume_Ioo]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    have hinter : Set.Ico p q ∩ Set.Ioc 0 1 = Set.Ico p q := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc, and_iff_left_iff_imp]
      rintro ⟨hpu, huq⟩
      exact ⟨lt_of_lt_of_le hp_pos hpu, huq.le.trans hq1⟩
    rw [hinter, Real.volume_Ico]

private lemma ae_mem_Ico_uniformMeasure :
    ∀ᵐ u ∂TauCeti.Probability.uniformMeasure (0 : ℝ) 1, u ∈ Set.Ico (0 : ℝ) 1 := by
  have h1 : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 (Set.Ico 0 1) = 1 := by
    rw [uniformMeasure_Ico le_rfl zero_le_one le_rfl]
    simp
  have hcompl : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff measurableSet_Ico]
    exact h1
  exact (ae_iff.mpr hcompl)

private lemma min_add_max_sub (τ y : ℝ) : min τ y + max 0 (y - τ) = y := by
  rcases le_total y τ with h | h
  · rw [min_eq_right h, max_eq_left (by linarith), add_zero]
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring

private lemma branch1_interval_measure {τ lo hi : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hlo0 : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi2 : hi ≤ 2) (hlen : hi - lo ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1
      {u | 0 ≤ u ∧ u < τ ∧
        (intervalInd lo hi (u / τ) + intervalInd lo hi (u / τ + 1) = 1)} =
      ENNReal.ofReal (τ * (hi - lo)) := by
  classical
  set A : Set ℝ := Set.Ico (min τ (τ * lo)) (min τ (τ * hi))
  set B : Set ℝ := Set.Ico (max 0 (τ * lo - τ)) (max 0 (τ * hi - τ))
  have hset : {u | 0 ≤ u ∧ u < τ ∧
      (intervalInd lo hi (u / τ) + intervalInd lo hi (u / τ + 1) = 1)} = A ∪ B := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, A, B]
    have hdisj_u : ¬((lo ≤ u / τ ∧ u / τ < hi) ∧ (lo ≤ u / τ + 1 ∧ u / τ + 1 < hi)) := by
      rintro ⟨⟨h1, _⟩, ⟨_, h4⟩⟩; linarith
    have hind_iff : intervalInd lo hi (u / τ) + intervalInd lo hi (u / τ + 1) = 1 ↔
        (lo ≤ u / τ ∧ u / τ < hi) ∨ (lo ≤ u / τ + 1 ∧ u / τ + 1 < hi) := by
      unfold intervalInd
      split_ifs with h1 h2 h3
      · exfalso; exact hdisj_u ⟨h1, h2⟩
      · simp [h1]
      · simp [h3]
      · simp [h1, h3]
    rw [hind_iff]
    constructor
    · rintro ⟨hu0, huτ, h1 | h2⟩
      · left
        have hlo_u : τ * lo ≤ u := (le_div_iff₀' hτ).mp h1.1
        have hu_hi : u < τ * hi := (div_lt_iff₀' hτ).mp h1.2
        exact ⟨le_trans (min_le_right _ _) hlo_u, lt_min huτ hu_hi⟩
      · right
        have hlo_u : τ * lo - τ ≤ u := by
          have : lo - 1 ≤ u / τ := by linarith [h2.1]
          have := (le_div_iff₀' hτ).mp this
          linarith
        have hu_hi : u < τ * hi - τ := by
          have : u / τ < hi - 1 := by linarith [h2.2]
          have := (div_lt_iff₀' hτ).mp this
          linarith
        exact ⟨max_le hu0 hlo_u, lt_of_lt_of_le hu_hi (le_max_right _ _)⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have huτ : u < τ := lt_of_lt_of_le h2 (min_le_left _ _)
        have hu_hi : u < τ * hi := lt_of_lt_of_le h2 (min_le_right _ _)
        have hlo_lt_τ : τ * lo < τ := by
          rcases min_cases τ (τ * lo) with ⟨he, _⟩ | ⟨he, _⟩ <;> linarith
        have hlo_u : τ * lo ≤ u := by
          rwa [min_eq_right hlo_lt_τ.le] at h1
        have hu0 : 0 ≤ u := le_trans (mul_nonneg hτ.le hlo0) hlo_u
        refine ⟨hu0, huτ, Or.inl ⟨(le_div_iff₀' hτ).mpr hlo_u, (div_lt_iff₀' hτ).mpr hu_hi⟩⟩
      · have hu0 : 0 ≤ u := le_trans (le_max_left _ _) h1
        have hlo_u : τ * lo - τ ≤ u := le_trans (le_max_right _ _) h1
        have hu_hi : u < τ * hi - τ := by
          rcases max_cases (0 : ℝ) (τ * hi - τ) with ⟨he, _⟩ | ⟨he, _⟩ <;> linarith
        have huτ : u < τ := by nlinarith
        refine ⟨hu0, huτ, Or.inr ⟨?_, ?_⟩⟩
        · have : lo - 1 ≤ u / τ := (le_div_iff₀' hτ).mpr (by linarith)
          linarith
        · have : u / τ < hi - 1 := (div_lt_iff₀' hτ).mpr (by linarith)
          linarith
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.mpr fun u huA huB ↦ ?_
    have h1 : min τ (τ * lo) ≤ u := huA.1
    have h2 : u < max 0 (τ * hi - τ) := huB.2
    have hbound : max 0 (τ * hi - τ) ≤ min τ (τ * lo) :=
      max_le (le_min hτ.le (mul_nonneg hτ.le hlo0)) (le_min (by nlinarith) (by nlinarith))
    linarith
  rw [hset, measure_union hdisj measurableSet_Ico]
  have hA : TauCeti.Probability.uniformMeasure 0 1 A =
      ENNReal.ofReal (min τ (τ * hi) - min τ (τ * lo)) :=
    uniformMeasure_Ico (le_min hτ.le (mul_nonneg hτ.le hlo0))
      (min_le_min_left τ (mul_le_mul_of_nonneg_left hlohi hτ.le))
      (le_trans (min_le_left _ _) hτ1)
  have hB : TauCeti.Probability.uniformMeasure 0 1 B =
      ENNReal.ofReal (max 0 (τ * hi - τ) - max 0 (τ * lo - τ)) :=
    uniformMeasure_Ico (le_max_left _ _)
      (max_le_max_left 0 (by nlinarith))
      (max_le zero_le_one (by nlinarith))
  rw [hA, hB, ← ENNReal.ofReal_add
    (sub_nonneg.mpr (min_le_min_left τ (mul_le_mul_of_nonneg_left hlohi hτ.le)))
    (sub_nonneg.mpr (max_le_max_left 0 (by nlinarith)))]
  congr 1
  have hsum_eq : (min τ (τ * hi) - min τ (τ * lo)) +
      (max 0 (τ * hi - τ) - max 0 (τ * lo - τ)) =
      (min τ (τ * hi) + max 0 (τ * hi - τ)) - (min τ (τ * lo) + max 0 (τ * lo - τ)) := by ring
  rw [hsum_eq, min_add_max_sub, min_add_max_sub]
  ring

private lemma branch1_marginal_pos {a b : Fin 3 → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1 / 3)
    (hsum : ∀ j, 1 / 3 ≤ a j + b j) (j : Fin 3) :
    TauCeti.Probability.uniformMeasure 0 1
      {u | (0 ≤ u ∧ u < couplingTau a b) ∧ threeWayCouplingStep a b u j = 1} =
      ENNReal.ofReal (couplingX a b j) := by
  classical
  have hτ := couplingTau_bounds ha1 hb1 hsum
  have hbox := couplingX_mem_box ha0 ha1 hb0 hb1 hsum
  have hxsum := couplingX_sum_bounds ha0 ha1 hb0 hb1 hsum
  by_cases hτ0 : couplingTau a b = 0
  · have hxj : couplingX a b j = 0 :=
      le_antisymm (le_trans (hbox j).2 (by rw [couplingUpper, hτ0]; exact min_le_left _ _))
        (le_trans (le_max_right _ _) (hbox j).1)
    have hempty : {u | (0 ≤ u ∧ u < couplingTau a b) ∧ threeWayCouplingStep a b u j = 1} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hτ0]
      rintro ⟨⟨h1, h2⟩, _⟩; linarith
    rw [hempty, measure_empty, hxj, ENNReal.ofReal_zero]
  · have hτpos : 0 < couplingTau a b := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
    have hx_nn : ∀ i, 0 ≤ couplingX a b i := fun i ↦ le_trans (le_max_right _ _) (hbox i).1
    have hx_le : ∀ i, couplingX a b i ≤ couplingTau a b :=
      fun i ↦ le_trans (hbox i).2 (min_le_left _ _)
    set τ := couplingTau a b
    set q0 := couplingX a b 0 / τ
    set q1 := couplingX a b 1 / τ
    set q2 := couplingX a b 2 / τ
    have hq0 : 0 ≤ q0 ∧ q0 ≤ 1 :=
      ⟨div_nonneg (hx_nn 0) hτpos.le, (div_le_one hτpos).mpr (hx_le 0)⟩
    have hq1 : 0 ≤ q1 ∧ q1 ≤ 1 :=
      ⟨div_nonneg (hx_nn 1) hτpos.le, (div_le_one hτpos).mpr (hx_le 1)⟩
    have hq2 : 0 ≤ q2 ∧ q2 ≤ 1 :=
      ⟨div_nonneg (hx_nn 2) hτpos.le, (div_le_one hτpos).mpr (hx_le 2)⟩
    have hQ2 : q0 + q1 + q2 ≤ 2 := by
      have : (couplingX a b 0 + couplingX a b 1 + couplingX a b 2) / τ = q0 + q1 + q2 := by ring
      rw [← this, div_le_iff₀ hτpos]; linarith [hxsum.2]
    have hτ1 : τ ≤ 1 := by linarith [hτ.2]
    fin_cases j
    · change TauCeti.Probability.uniformMeasure 0 1
          {u | (0 ≤ u ∧ u < τ) ∧ threeWayCouplingStep a b u 0 = 1} =
        ENNReal.ofReal (couplingX a b 0)
      have hset : {u | (0 ≤ u ∧ u < τ) ∧ threeWayCouplingStep a b u 0 = 1} =
          {u | 0 ≤ u ∧ u < τ ∧
            (intervalInd 0 q0 (u / τ) + intervalInd 0 q0 (u / τ + 1) = 1)} := by
        ext u
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hu, hval⟩
          rw [threeWayCouplingStep_of_mem hu, threeWayBranch1_zero] at hval
          have hval' : 2 * (intervalInd 0 q0 (u / τ) + intervalInd 0 q0 (u / τ + 1)) - 1 = 1 :=
            hval
          exact ⟨hu.1, hu.2, by omega⟩
        · rintro ⟨hu0, huτ, hval⟩
          refine ⟨⟨hu0, huτ⟩, ?_⟩
          rw [threeWayCouplingStep_of_mem ⟨hu0, huτ⟩, threeWayBranch1_zero]
          change 2 * (intervalInd 0 q0 (u / τ) + intervalInd 0 q0 (u / τ + 1)) - 1 = 1
          omega
      rw [hset, branch1_interval_measure hτpos hτ1 le_rfl hq0.1 (by linarith) (by linarith)]
      congr 1; simp only [q0]; field_simp; ring
    · change TauCeti.Probability.uniformMeasure 0 1
          {u | (0 ≤ u ∧ u < τ) ∧ threeWayCouplingStep a b u 1 = 1} =
        ENNReal.ofReal (couplingX a b 1)
      have hset : {u | (0 ≤ u ∧ u < τ) ∧ threeWayCouplingStep a b u 1 = 1} =
          {u | 0 ≤ u ∧ u < τ ∧
            (intervalInd q0 (q0 + q1) (u / τ) + intervalInd q0 (q0 + q1) (u / τ + 1) = 1)} := by
        ext u
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hu, hval⟩
          rw [threeWayCouplingStep_of_mem hu, threeWayBranch1_one] at hval
          have hval' : 2 * (intervalInd q0 (q0 + q1) (u / τ) +
              intervalInd q0 (q0 + q1) (u / τ + 1)) - 1 = 1 := hval
          exact ⟨hu.1, hu.2, by omega⟩
        · rintro ⟨hu0, huτ, hval⟩
          refine ⟨⟨hu0, huτ⟩, ?_⟩
          rw [threeWayCouplingStep_of_mem ⟨hu0, huτ⟩, threeWayBranch1_one]
          change 2 * (intervalInd q0 (q0 + q1) (u / τ) +
              intervalInd q0 (q0 + q1) (u / τ + 1)) - 1 = 1
          omega
      rw [hset, branch1_interval_measure hτpos hτ1 hq0.1 (by linarith) (by linarith) (by linarith)]
      congr 1; simp only [q0, q1]; field_simp; ring
    · change TauCeti.Probability.uniformMeasure 0 1
          {u | (0 ≤ u ∧ u < τ) ∧ threeWayCouplingStep a b u 2 = 1} =
        ENNReal.ofReal (couplingX a b 2)
      have hset : {u | (0 ≤ u ∧ u < τ) ∧ threeWayCouplingStep a b u 2 = 1} =
          {u | 0 ≤ u ∧ u < τ ∧
            (intervalInd (q0 + q1) (q0 + q1 + q2) (u / τ) +
              intervalInd (q0 + q1) (q0 + q1 + q2) (u / τ + 1) = 1)} := by
        ext u
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hu, hval⟩
          rw [threeWayCouplingStep_of_mem hu, threeWayBranch1_two] at hval
          have hval' : 2 * (intervalInd (q0 + q1) (q0 + q1 + q2) (u / τ) +
              intervalInd (q0 + q1) (q0 + q1 + q2) (u / τ + 1)) - 1 = 1 := hval
          exact ⟨hu.1, hu.2, by omega⟩
        · rintro ⟨hu0, huτ, hval⟩
          refine ⟨⟨hu0, huτ⟩, ?_⟩
          rw [threeWayCouplingStep_of_mem ⟨hu0, huτ⟩, threeWayBranch1_two]
          change 2 * (intervalInd (q0 + q1) (q0 + q1 + q2) (u / τ) +
              intervalInd (q0 + q1) (q0 + q1 + q2) (u / τ + 1)) - 1 = 1
          omega
      rw [hset, branch1_interval_measure hτpos hτ1 (by linarith) (by linarith) hQ2 (by linarith)]
      congr 1; simp only [q0, q1, q2]; field_simp; ring

private lemma branch1_marginal_neg {a b : Fin 3 → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1 / 3)
    (hsum : ∀ j, 1 / 3 ≤ a j + b j) (j : Fin 3) :
    TauCeti.Probability.uniformMeasure 0 1
      {u | (0 ≤ u ∧ u < couplingTau a b) ∧ threeWayCouplingStep a b u j = -1} =
      ENNReal.ofReal (couplingTau a b - couplingX a b j) := by
  classical
  have hτ := couplingTau_bounds ha1 hb1 hsum
  have hbox := couplingX_mem_box ha0 ha1 hb0 hb1 hsum
  have hpos := branch1_marginal_pos ha0 ha1 hb0 hb1 hsum j
  have hmeas_step : Measurable (fun u ↦ threeWayCouplingStep a b u j) :=
    (measurable_pi_apply j).comp
      (measurable_threeWayCouplingStep.comp
        ((measurable_const (a := (a, b))).prodMk measurable_id))
  set Epos : Set ℝ := {u | (0 ≤ u ∧ u < couplingTau a b) ∧ threeWayCouplingStep a b u j = 1}
  set Eneg : Set ℝ := {u | (0 ≤ u ∧ u < couplingTau a b) ∧ threeWayCouplingStep a b u j = -1}
  have hunion : Epos ∪ Eneg = Set.Ico 0 (couplingTau a b) := by
    ext u
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ico, Epos, Eneg]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      have hdet := (threeWayCouplingStep_deterministic ha0 ha1 hb0 hb1 hsum u).1 j
      have hne0 : threeWayCouplingStep a b u j ≠ 0 := by
        rw [threeWayCouplingStep_of_mem hu]
        fin_cases j
        · change threeWayBranch1 (couplingX a b) (couplingTau a b) u 0 ≠ 0
          rw [threeWayBranch1_zero]; omega
        · change threeWayBranch1 (couplingX a b) (couplingTau a b) u 1 ≠ 0
          rw [threeWayBranch1_one]; omega
        · change threeWayBranch1 (couplingX a b) (couplingTau a b) u 2 ≠ 0
          rw [threeWayBranch1_two]; omega
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdet
      rcases hdet with h | h | h
      · exact Or.inr ⟨hu, h⟩
      · exact absurd h hne0
      · exact Or.inl ⟨hu, h⟩
  have hdisj : Disjoint Epos Eneg :=
    Set.disjoint_left.mpr fun u h1 h2 ↦ by
      have : (1 : ℤ) = -1 := h1.2.symm.trans h2.2
      omega
  have hmeas_neg : MeasurableSet Eneg :=
    measurableSet_Ico.inter (hmeas_step (measurableSet_singleton (-1)))
  have htotal : TauCeti.Probability.uniformMeasure 0 1 (Set.Ico 0 (couplingTau a b)) =
      ENNReal.ofReal (couplingTau a b) := by
    simpa using uniformMeasure_Ico le_rfl hτ.1 (by linarith [hτ.2])
  have hadd : TauCeti.Probability.uniformMeasure 0 1 Epos +
      TauCeti.Probability.uniformMeasure 0 1 Eneg = ENNReal.ofReal (couplingTau a b) := by
    rw [← measure_union hdisj hmeas_neg, hunion, htotal]
  rw [hpos] at hadd
  have hx_le : couplingX a b j ≤ couplingTau a b := le_trans (hbox j).2 (min_le_left _ _)
  have hx_nn : 0 ≤ couplingX a b j := le_trans (le_max_right _ _) (hbox j).1
  have hsplit : ENNReal.ofReal (couplingX a b j) +
      ENNReal.ofReal (couplingTau a b - couplingX a b j) =
      ENNReal.ofReal (couplingTau a b) := by
    rw [← ENNReal.ofReal_add hx_nn (sub_nonneg.mpr hx_le), add_sub_cancel]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hadd.trans hsplit.symm)

private lemma branch2_marginals {a b : Fin 3 → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1 / 3)
    (hsum : ∀ j, 1 / 3 ≤ a j + b j) (j : Fin 3) :
    TauCeti.Probability.uniformMeasure 0 1
      {u | (couplingTau a b ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u j = 1} =
      ENNReal.ofReal (a j - couplingX a b j) ∧
    TauCeti.Probability.uniformMeasure 0 1
      {u | (couplingTau a b ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u j = -1} =
      ENNReal.ofReal (b j - couplingTau a b + couplingX a b j) := by
  classical
  have hτ := couplingTau_bounds ha1 hb1 hsum
  have hbox := couplingX_mem_box ha0 ha1 hb0 hb1 hsum
  set τ := couplingTau a b
  set x := couplingX a b
  have hw_pos : ∀ i, 0 ≤ a i - x i := fun i ↦
    sub_nonneg.mpr (le_trans (hbox i).2 (min_le_right _ _))
  have hw_neg : ∀ i, 0 ≤ b i - τ + x i := fun i ↦ by
    have : τ - b i ≤ x i := le_trans (le_max_left _ _) (hbox i).1
    linarith
  set t1 := τ + (a 0 - x 0) with ht1_def
  set t2 := t1 + (b 0 - τ + x 0) with ht2_def
  set t3 := t2 + (a 1 - x 1) with ht3_def
  set t4 := t3 + (b 1 - τ + x 1) with ht4_def
  set t5 := t4 + (a 2 - x 2) with ht5_def
  have ht01 : τ ≤ t1 := by linarith [hw_pos 0]
  have ht12 : t1 ≤ t2 := by linarith [hw_neg 0]
  have ht23 : t2 ≤ t3 := by linarith [hw_pos 1]
  have ht34 : t3 ≤ t4 := by linarith [hw_neg 1]
  have ht45 : t4 ≤ t5 := by linarith [hw_pos 2]
  have ht56 : t5 + (b 2 - τ + x 2) = 1 := by
    dsimp only [t5, t4, t3, t2, t1, τ, couplingTau]; ring
  have ht5_le1 : t5 ≤ 1 := by linarith [hw_neg 2]
  have hstep_b2 : ∀ u, τ ≤ u → threeWayCouplingStep a b u = threeWayBranch2 a b x τ u :=
    fun u hu ↦ threeWayCouplingStep_of_not_mem (by rintro ⟨_, hlt⟩; linarith)
  have hb2_eq : ∀ u, threeWayBranch2 a b x τ u =
      if u < t1 then signedBasis 0 1
      else if u < t2 then signedBasis 0 (-1)
      else if u < t3 then signedBasis 1 1
      else if u < t4 then signedBasis 1 (-1)
      else if u < t5 then signedBasis 2 1
      else signedBasis 2 (-1) := fun _ ↦ rfl
  fin_cases j
  · constructor
    · change TauCeti.Probability.uniformMeasure 0 1
          {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 0 = 1} = ENNReal.ofReal (a 0 - x 0)
      have hset : {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 0 = 1} = Set.Ico τ t1 := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨⟨hτu, _⟩, hval⟩
          rw [hstep_b2 u hτu, hb2_eq] at hval
          split_ifs at hval with h1 h2 h3 h4 h5 <;> simp [signedBasis] at hval
          exact ⟨hτu, h1⟩
        · rintro ⟨hτu, hut1⟩
          refine ⟨⟨hτu, lt_of_lt_of_le hut1 (by linarith)⟩, ?_⟩
          rw [hstep_b2 u hτu, hb2_eq]
          simp [hut1, signedBasis]
      rw [hset, uniformMeasure_Ico hτ.1 ht01 (by linarith)]
      congr 1; linarith [ht1_def]
    · change TauCeti.Probability.uniformMeasure 0 1
          {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 0 = -1} =
        ENNReal.ofReal (b 0 - τ + x 0)
      have hset : {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 0 = -1} = Set.Ico t1 t2 := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨⟨hτu, _⟩, hval⟩
          rw [hstep_b2 u hτu, hb2_eq] at hval
          split_ifs at hval with h1 h2 h3 h4 h5 <;> simp [signedBasis] at hval
          exact ⟨le_of_not_gt h1, h2⟩
        · rintro ⟨ht1u, hut2⟩
          refine ⟨⟨le_trans ht01 ht1u, lt_of_lt_of_le hut2 (by linarith)⟩, ?_⟩
          rw [hstep_b2 u (le_trans ht01 ht1u), hb2_eq]
          split_ifs <;> first | (simp [signedBasis]; done) | linarith
      rw [hset, uniformMeasure_Ico (le_trans hτ.1 ht01) ht12 (by linarith)]
      congr 1; linarith [ht2_def]
  · constructor
    · change TauCeti.Probability.uniformMeasure 0 1
          {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 1 = 1} = ENNReal.ofReal (a 1 - x 1)
      have hset : {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 1 = 1} = Set.Ico t2 t3 := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨⟨hτu, _⟩, hval⟩
          rw [hstep_b2 u hτu, hb2_eq] at hval
          split_ifs at hval with h1 h2 h3 h4 h5 <;> simp [signedBasis] at hval
          exact ⟨le_of_not_gt h2, h3⟩
        · rintro ⟨ht2u, hut3⟩
          refine ⟨⟨by linarith, lt_of_lt_of_le hut3 (by linarith)⟩, ?_⟩
          rw [hstep_b2 u (by linarith), hb2_eq]
          split_ifs <;> first | (simp [signedBasis]; done) | linarith
      rw [hset, uniformMeasure_Ico (by linarith) ht23 (by linarith)]
      congr 1; linarith [ht3_def]
    · change TauCeti.Probability.uniformMeasure 0 1
          {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 1 = -1} =
        ENNReal.ofReal (b 1 - τ + x 1)
      have hset : {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 1 = -1} = Set.Ico t3 t4 := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨⟨hτu, _⟩, hval⟩
          rw [hstep_b2 u hτu, hb2_eq] at hval
          split_ifs at hval with h1 h2 h3 h4 h5 <;> simp [signedBasis] at hval
          exact ⟨le_of_not_gt h3, h4⟩
        · rintro ⟨ht3u, hut4⟩
          refine ⟨⟨by linarith, lt_of_lt_of_le hut4 (by linarith)⟩, ?_⟩
          rw [hstep_b2 u (by linarith), hb2_eq]
          split_ifs <;> first | (simp [signedBasis]; done) | linarith
      rw [hset, uniformMeasure_Ico (by linarith) ht34 (by linarith)]
      congr 1; linarith [ht4_def]
  · constructor
    · change TauCeti.Probability.uniformMeasure 0 1
          {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 2 = 1} = ENNReal.ofReal (a 2 - x 2)
      have hset : {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 2 = 1} = Set.Ico t4 t5 := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨⟨hτu, _⟩, hval⟩
          rw [hstep_b2 u hτu, hb2_eq] at hval
          split_ifs at hval with h1 h2 h3 h4 h5 <;> simp [signedBasis] at hval
          exact ⟨le_of_not_gt h4, h5⟩
        · rintro ⟨ht4u, hut5⟩
          refine ⟨⟨by linarith, lt_of_lt_of_le hut5 ht5_le1⟩, ?_⟩
          rw [hstep_b2 u (by linarith), hb2_eq]
          split_ifs <;> first | (simp [signedBasis]; done) | linarith
      rw [hset, uniformMeasure_Ico (by linarith) ht45 ht5_le1]
      congr 1; linarith [ht5_def]
    · change TauCeti.Probability.uniformMeasure 0 1
          {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 2 = -1} =
        ENNReal.ofReal (b 2 - τ + x 2)
      have hset : {u | (τ ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u 2 = -1} = Set.Ico t5 1 := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨⟨hτu, hu1⟩, hval⟩
          rw [hstep_b2 u hτu, hb2_eq] at hval
          split_ifs at hval with h1 h2 h3 h4 h5 <;> simp [signedBasis] at hval
          exact ⟨le_of_not_gt h5, hu1⟩
        · rintro ⟨ht5u, hu1⟩
          refine ⟨⟨by linarith, hu1⟩, ?_⟩
          rw [hstep_b2 u (by linarith), hb2_eq]
          split_ifs <;> first | (simp [signedBasis]; done) | linarith
      rw [hset, uniformMeasure_Ico (by linarith) ht5_le1 le_rfl]
      congr 1; linarith

/-- **Lemma 6 (`lem:three-way-coupling`)**: Given `(a_j, b_j)_{j=1}^3` satisfying
`0 ≤ a_j, b_j ≤ 1/3` and `a_j + b_j ≥ 1/3`, `Three-Way-Coupling` (`threeWayCouplingStep`) outputs
`δ ∈ {-1, 0, 1}^3` with `δ_0 + δ_1 + δ_2 ∈ {-1, 1}` deterministically and exact marginals
`Pr(δ_j = 1) = a_j`, `Pr(δ_j = -1) = b_j` (and consequently `Pr(δ_j = 0) = 1 - a_j - b_j`)
under `U ~ Uniform(0, 1)`. -/
theorem three_way_coupling {a b : Fin 3 → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1 / 3)
    (hsum : ∀ j, 1 / 3 ≤ a j + b j) :
    (∀ u : ℝ, (∀ j : Fin 3, threeWayCouplingStep a b u j ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∑ j : Fin 3, threeWayCouplingStep a b u j) ∈ ({-1, 1} : Set ℤ)) ∧
    ∀ j : Fin 3,
      TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = 1} =
        ENNReal.ofReal (a j) ∧
      TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = -1} =
        ENNReal.ofReal (b j) ∧
      TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = 0} =
        ENNReal.ofReal (1 - a j - b j) := by
  refine ⟨fun u ↦ threeWayCouplingStep_deterministic ha0 ha1 hb0 hb1 hsum u, fun j ↦ ?_⟩
  have hbox := couplingX_mem_box ha0 ha1 hb0 hb1 hsum j
  have hmeas_step : Measurable (fun u ↦ threeWayCouplingStep a b u j) :=
    (measurable_pi_apply j).comp
      (measurable_threeWayCouplingStep.comp
        ((measurable_const (a := (a, b))).prodMk measurable_id))
  have hsplit : ∀ s : ℤ,
      TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = s} =
        TauCeti.Probability.uniformMeasure 0 1
          {u | (0 ≤ u ∧ u < couplingTau a b) ∧ threeWayCouplingStep a b u j = s} +
        TauCeti.Probability.uniformMeasure 0 1
          {u | (couplingTau a b ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u j = s} := by
    intro s
    have hae : {u | threeWayCouplingStep a b u j = s} =ᵐ[TauCeti.Probability.uniformMeasure 0 1]
        ({u | (0 ≤ u ∧ u < couplingTau a b) ∧ threeWayCouplingStep a b u j = s} ∪
         {u | (couplingTau a b ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u j = s}) := by
      filter_upwards [ae_mem_Ico_uniformMeasure] with u hu
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hs
        rcases lt_or_ge u (couplingTau a b) with hlt | hge
        · exact Or.inl ⟨⟨hu.1, hlt⟩, hs⟩
        · exact Or.inr ⟨⟨hge, hu.2⟩, hs⟩
      · rintro (⟨_, hs⟩ | ⟨_, hs⟩) <;> exact hs
    have hdisj : Disjoint
        {u | (0 ≤ u ∧ u < couplingTau a b) ∧ threeWayCouplingStep a b u j = s}
        {u | (couplingTau a b ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u j = s} :=
      Set.disjoint_left.mpr fun u h1 h2 ↦ by linarith [h1.1.2, h2.1.1]
    have hm2 : MeasurableSet
        {u | (couplingTau a b ≤ u ∧ u < 1) ∧ threeWayCouplingStep a b u j = s} :=
      measurableSet_Ico.inter (hmeas_step (measurableSet_singleton s))
    rw [measure_congr hae, measure_union hdisj hm2]
  have hpos : TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = 1} =
      ENNReal.ofReal (a j) := by
    rw [hsplit 1, branch1_marginal_pos ha0 ha1 hb0 hb1 hsum j,
      (branch2_marginals ha0 ha1 hb0 hb1 hsum j).1,
      ← ENNReal.ofReal_add (le_trans (le_max_right _ _) hbox.1)
        (sub_nonneg.mpr (le_trans hbox.2 (min_le_right _ _)))]
    congr 1; ring
  have hneg : TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = -1} =
      ENNReal.ofReal (b j) := by
    rw [hsplit (-1), branch1_marginal_neg ha0 ha1 hb0 hb1 hsum j,
      (branch2_marginals ha0 ha1 hb0 hb1 hsum j).2,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (le_trans hbox.2 (min_le_left _ _)))
        (by linarith [le_trans (le_max_left _ _) hbox.1])]
    congr 1; ring
  have hzero : TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = 0} =
      ENNReal.ofReal (1 - a j - b j) := by
    have huniv : ({u | threeWayCouplingStep a b u j = 1} ∪
        {u | threeWayCouplingStep a b u j = -1}) ∪
        {u | threeWayCouplingStep a b u j = 0} = Set.univ := by
      ext u
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hdet := (threeWayCouplingStep_deterministic ha0 ha1 hb0 hb1 hsum u).1 j
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdet
      tauto
    have hd1 : Disjoint {u | threeWayCouplingStep a b u j = 1}
        {u | threeWayCouplingStep a b u j = -1} :=
      Set.disjoint_left.mpr fun u h1 h2 ↦ by
        have : (1 : ℤ) = -1 := h1.symm.trans h2; omega
    have hd2 : Disjoint ({u | threeWayCouplingStep a b u j = 1} ∪
        {u | threeWayCouplingStep a b u j = -1}) {u | threeWayCouplingStep a b u j = 0} :=
      Set.disjoint_left.mpr fun u h1 h2 ↦ by
        rcases h1 with h1 | h1
        · have : (1 : ℤ) = 0 := h1.symm.trans h2; omega
        · have : (-1 : ℤ) = 0 := h1.symm.trans h2; omega
    have hsum1 : TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = 1} +
        TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = -1} +
        TauCeti.Probability.uniformMeasure 0 1 {u | threeWayCouplingStep a b u j = 0} = 1 := by
      rw [← measure_union hd1 (hmeas_step (measurableSet_singleton (-1))),
        ← measure_union hd2 (hmeas_step (measurableSet_singleton 0)), huniv, measure_univ]
    rw [hpos, hneg, ← ENNReal.ofReal_add (ha0 j) (hb0 j)] at hsum1
    have hsplit1 : ENNReal.ofReal (a j + b j) + ENNReal.ofReal (1 - a j - b j) = 1 := by
      rw [← ENNReal.ofReal_add (add_nonneg (ha0 j) (hb0 j)) (by linarith [ha1 j, hb1 j])]
      have : a j + b j + (1 - a j - b j) = 1 := by ring
      rw [this, ENNReal.ofReal_one]
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hsum1.trans hsplit1.symm)
  exact ⟨hpos, hneg, hzero⟩

/-- Transfer Lemma 6 to any random variable `U ~ Uniform(0, 1)` on any probability space
`(Ω, P)`. -/
theorem three_way_coupling_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    {a b : Fin 3 → ℝ}
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1 / 3)
    (hb0 : ∀ j, 0 ≤ b j) (hb1 : ∀ j, b j ≤ 1 / 3)
    (hsum : ∀ j, 1 / 3 ≤ a j + b j) :
    (∀ ω : Ω, (∀ j : Fin 3, threeWayCouplingStep a b (U ω) j ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∑ j : Fin 3, threeWayCouplingStep a b (U ω) j) ∈ ({-1, 1} : Set ℤ)) ∧
    ∀ j : Fin 3,
      P {ω | threeWayCouplingStep a b (U ω) j = 1} = ENNReal.ofReal (a j) ∧
      P {ω | threeWayCouplingStep a b (U ω) j = -1} = ENNReal.ofReal (b j) := by
  have hbase := three_way_coupling ha0 ha1 hb0 hb1 hsum
  refine ⟨fun ω ↦ hbase.1 (U ω), fun j ↦ ?_⟩
  have hmeas_step : Measurable (fun u ↦ threeWayCouplingStep a b u j) :=
    (measurable_pi_apply j).comp
      (measurable_threeWayCouplingStep.comp
        ((measurable_const (a := (a, b))).prodMk measurable_id))
  constructor
  · have h1 := (hbase.2 j).1
    rw [← hU.map_eq] at h1
    change (P.map U) ((fun u ↦ threeWayCouplingStep a b u j) ⁻¹' {1}) = _ at h1
    rw [Measure.map_apply_of_aemeasurable hU.aemeasurable
      (hmeas_step (measurableSet_singleton 1))] at h1
    exact h1
  · have h2 := (hbase.2 j).2.1
    rw [← hU.map_eq] at h2
    change (P.map U) ((fun u ↦ threeWayCouplingStep a b u j) ⁻¹' {-1}) = _ at h2
    rw [Measure.map_apply_of_aemeasurable hU.aemeasurable
      (hmeas_step (measurableSet_singleton (-1)))] at h2
    exact h2

/-! ## Unit-cost real-RAM implementation of Algorithm 1 over `Cslib.FreeM` -/

/-- Helper real-RAM program evaluating `intervalInd lo hi y` using 2 comparisons. -/
def intervalIndProg (lo hi y : ℝ) : Cslib.FreeM RealRAMOp ℤ := do
  let h1 ← RealRAMOp.doLt y lo
  let h2 ← RealRAMOp.doLt y hi
  return if !h1 && h2 then 1 else 0

private theorem eval_honest_intervalIndProg {d T : ℕ} (ω : GaussianTripletSpace d T)
    (lo hi y : ℝ) :
    (intervalIndProg lo hi y).eval (RealRAMOp.honest ω) = intervalInd lo hi y := by
  classical
  simp only [intervalIndProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift,
    Cslib.FreeM.eval_pure, intervalInd]
  by_cases h1 : y < lo <;> by_cases h2 : y < hi
  · have hb1 : RealRAMOp.honest ω (.lt y lo) = true :=
      (RealRAMOp.honest_lt_eq_true ω y lo).mpr h1
    have hb2 : RealRAMOp.honest ω (.lt y hi) = true :=
      (RealRAMOp.honest_lt_eq_true ω y hi).mpr h2
    simp [hb1, hb2, not_le.mpr h1]
  · have hb1 : RealRAMOp.honest ω (.lt y lo) = true :=
      (RealRAMOp.honest_lt_eq_true ω y lo).mpr h1
    have hb2 : RealRAMOp.honest ω (.lt y hi) = false :=
      (RealRAMOp.honest_lt_eq_false ω y hi).mpr h2
    simp [hb1, hb2, not_le.mpr h1]
  · have hb1 : RealRAMOp.honest ω (.lt y lo) = false :=
      (RealRAMOp.honest_lt_eq_false ω y lo).mpr h1
    have hb2 : RealRAMOp.honest ω (.lt y hi) = true :=
      (RealRAMOp.honest_lt_eq_true ω y hi).mpr h2
    simp [hb1, hb2, le_of_not_gt h1, h2]
  · have hb1 : RealRAMOp.honest ω (.lt y lo) = false :=
      (RealRAMOp.honest_lt_eq_false ω y lo).mpr h1
    have hb2 : RealRAMOp.honest ω (.lt y hi) = false :=
      (RealRAMOp.honest_lt_eq_false ω y hi).mpr h2
    simp [hb1, hb2, h2]

private theorem countQueries_intervalIndProg (oracle : {ι : Type} → RealRAMOp ι → ι)
    (lo hi y : ℝ) : (intervalIndProg lo hi y).countQueries oracle = 2 := by
  simp [intervalIndProg]

private def couplingTauProg (a b : Fin 3 → ℝ) : Cslib.FreeM RealRAMOp ℝ := do
  let s0 ← RealRAMOp.doAdd (a 0) (b 0)
  let s1 ← RealRAMOp.doAdd (a 1) (b 1)
  let s2 ← RealRAMOp.doAdd (a 2) (b 2)
  let s01 ← RealRAMOp.doAdd s0 s1
  let s012 ← RealRAMOp.doAdd s01 s2
  let num ← RealRAMOp.doSub s012 1
  RealRAMOp.doDiv num 2

private theorem eval_honest_couplingTauProg {d T : ℕ} (ω : GaussianTripletSpace d T)
    (a b : Fin 3 → ℝ) :
    (couplingTauProg a b).eval (RealRAMOp.honest ω) = couplingTau a b := by
  simp [couplingTauProg, couplingTau]

private theorem countQueries_couplingTauProg (oracle : {ι : Type} → RealRAMOp ι → ι)
    (a b : Fin 3 → ℝ) : (couplingTauProg a b).countQueries oracle = 7 := by
  simp [couplingTauProg]

private def couplingXProg (a b : Fin 3 → ℝ) (τ : ℝ) : Cslib.FreeM RealRAMOp (Fin 3 → ℝ) := do
  let l0 ← RealRAMOp.doMax (← RealRAMOp.doSub τ (b 0)) 0
  let l1 ← RealRAMOp.doMax (← RealRAMOp.doSub τ (b 1)) 0
  let l2 ← RealRAMOp.doMax (← RealRAMOp.doSub τ (b 2)) 0
  let u0 ← RealRAMOp.doMin τ (a 0)
  let u1 ← RealRAMOp.doMin τ (a 1)
  let u2 ← RealRAMOp.doMin τ (a 2)
  let sumL0 ← RealRAMOp.doAdd (← RealRAMOp.doAdd l0 l1) l2
  let d0 ← RealRAMOp.doMax 0 (← RealRAMOp.doSub τ sumL0)
  let x0 ← RealRAMOp.doMin u0 (← RealRAMOp.doAdd l0 d0)
  let sumL1 ← RealRAMOp.doAdd (← RealRAMOp.doAdd x0 l1) l2
  let d1 ← RealRAMOp.doMax 0 (← RealRAMOp.doSub τ sumL1)
  let x1 ← RealRAMOp.doMin u1 (← RealRAMOp.doAdd l1 d1)
  let sumL2 ← RealRAMOp.doAdd (← RealRAMOp.doAdd x0 x1) l2
  let d2 ← RealRAMOp.doMax 0 (← RealRAMOp.doSub τ sumL2)
  let x2 ← RealRAMOp.doMin u2 (← RealRAMOp.doAdd l2 d2)
  return fun j ↦ if j = 0 then x0 else if j = 1 then x1 else x2

private theorem eval_honest_couplingXProg {d T : ℕ} (ω : GaussianTripletSpace d T)
    (a b : Fin 3 → ℝ) :
    (couplingXProg a b (couplingTau a b)).eval (RealRAMOp.honest ω) = couplingX a b := by
  simp only [couplingXProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift, Cslib.FreeM.eval_pure,
    RealRAMOp.honest_add, RealRAMOp.honest_sub, RealRAMOp.eval_honest_doMin,
    RealRAMOp.eval_honest_doMax]
  rfl

private theorem countQueries_couplingXProg (oracle : {ι : Type} → RealRAMOp ι → ι)
    (a b : Fin 3 → ℝ) (τ : ℝ) : (couplingXProg a b τ).countQueries oracle = 27 := by
  simp [couplingXProg]

private def threeWayBranch1Prog (x : Fin 3 → ℝ) (τ u : ℝ) : Cslib.FreeM RealRAMOp (Fin 3 → ℤ) := do
  let q0 ← RealRAMOp.doDiv (x 0) τ
  let q1 ← RealRAMOp.doDiv (x 1) τ
  let q2 ← RealRAMOp.doDiv (x 2) τ
  let c2 ← RealRAMOp.doAdd q0 q1
  let c3 ← RealRAMOp.doAdd c2 q2
  let u' ← RealRAMOp.doDiv u τ
  let u'1 ← RealRAMOp.doAdd u' 1
  let z0a ← intervalIndProg 0 q0 u'
  let z0b ← intervalIndProg 0 q0 u'1
  let z1a ← intervalIndProg q0 c2 u'
  let z1b ← intervalIndProg q0 c2 u'1
  let z2a ← intervalIndProg c2 c3 u'
  let z2b ← intervalIndProg c2 c3 u'1
  return fun j ↦
    if j = 0 then 2 * (z0a + z0b) - 1
    else if j = 1 then 2 * (z1a + z1b) - 1
    else 2 * (z2a + z2b) - 1

private theorem eval_honest_threeWayBranch1Prog {d T : ℕ} (ω : GaussianTripletSpace d T)
    (x : Fin 3 → ℝ) (τ u : ℝ) :
    (threeWayBranch1Prog x τ u).eval (RealRAMOp.honest ω) = threeWayBranch1 x τ u := by
  simp only [threeWayBranch1Prog, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift,
    Cslib.FreeM.eval_pure, RealRAMOp.honest_add, RealRAMOp.honest_div, eval_honest_intervalIndProg]
  rfl

private theorem countQueries_threeWayBranch1Prog (oracle : {ι : Type} → RealRAMOp ι → ι)
    (x : Fin 3 → ℝ) (τ u : ℝ) : (threeWayBranch1Prog x τ u).countQueries oracle = 19 := by
  simp [threeWayBranch1Prog, countQueries_intervalIndProg]

private def threeWayBranch2Prog (a b x : Fin 3 → ℝ) (τ u : ℝ) :
    Cslib.FreeM RealRAMOp (Fin 3 → ℤ) := do
  let t1 ← RealRAMOp.doAdd τ (← RealRAMOp.doSub (a 0) (x 0))
  let t2 ← RealRAMOp.doAdd t1 (← RealRAMOp.doAdd (← RealRAMOp.doSub (b 0) τ) (x 0))
  let t3 ← RealRAMOp.doAdd t2 (← RealRAMOp.doSub (a 1) (x 1))
  let t4 ← RealRAMOp.doAdd t3 (← RealRAMOp.doAdd (← RealRAMOp.doSub (b 1) τ) (x 1))
  let t5 ← RealRAMOp.doAdd t4 (← RealRAMOp.doSub (a 2) (x 2))
  let h1 ← RealRAMOp.doLt u t1
  if h1 then return signedBasis 0 1
  else
    let h2 ← RealRAMOp.doLt u t2
    if h2 then return signedBasis 0 (-1)
    else
      let h3 ← RealRAMOp.doLt u t3
      if h3 then return signedBasis 1 1
      else
        let h4 ← RealRAMOp.doLt u t4
        if h4 then return signedBasis 1 (-1)
        else
          let h5 ← RealRAMOp.doLt u t5
          if h5 then return signedBasis 2 1
          else return signedBasis 2 (-1)

private theorem eval_honest_threeWayBranch2Prog {d T : ℕ} (ω : GaussianTripletSpace d T)
    (a b x : Fin 3 → ℝ) (τ u : ℝ) :
    (threeWayBranch2Prog a b x τ u).eval (RealRAMOp.honest ω) = threeWayBranch2 a b x τ u := by
  classical
  set t1 := τ + (a 0 - x 0)
  set t2 := t1 + (b 0 - τ + x 0)
  set t3 := t2 + (a 1 - x 1)
  set t4 := t3 + (b 1 - τ + x 1)
  set t5 := t4 + (a 2 - x 2)
  have hb2 : threeWayBranch2 a b x τ u =
      if u < t1 then signedBasis 0 1
      else if u < t2 then signedBasis 0 (-1)
      else if u < t3 then signedBasis 1 1
      else if u < t4 then signedBasis 1 (-1)
      else if u < t5 then signedBasis 2 1
      else signedBasis 2 (-1) := rfl
  rw [hb2]
  simp only [threeWayBranch2Prog, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift,
    RealRAMOp.honest_add, RealRAMOp.honest_sub]
  change (Cslib.FreeM.eval (RealRAMOp.honest ω)
    (if RealRAMOp.honest ω (.lt u t1) = true then pure (signedBasis 0 1)
     else do
       let h2 ← RealRAMOp.doLt u t2
       if h2 = true then pure (signedBasis 0 (-1))
       else do
         let h3 ← RealRAMOp.doLt u t3
         if h3 = true then pure (signedBasis 1 1)
         else do
           let h4 ← RealRAMOp.doLt u t4
           if h4 = true then pure (signedBasis 1 (-1))
           else do
             let h5 ← RealRAMOp.doLt u t5
             if h5 = true then pure (signedBasis 2 1)
             else pure (signedBasis 2 (-1)))) = _
  by_cases h1 : u < t1
  · simp [(RealRAMOp.honest_lt_eq_true ω u t1).mpr h1, h1]
  · simp only [(RealRAMOp.honest_lt_eq_false ω u t1).mpr h1, Bool.false_eq_true, ↓reduceIte, h1,
      Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift]
    by_cases h2 : u < t2
    · simp [(RealRAMOp.honest_lt_eq_true ω u t2).mpr h2, h2]
    · simp only [(RealRAMOp.honest_lt_eq_false ω u t2).mpr h2, Bool.false_eq_true, ↓reduceIte, h2,
        Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift]
      by_cases h3 : u < t3
      · simp [(RealRAMOp.honest_lt_eq_true ω u t3).mpr h3, h3]
      · simp only [(RealRAMOp.honest_lt_eq_false ω u t3).mpr h3, Bool.false_eq_true, ↓reduceIte,
          h3, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift]
        by_cases h4 : u < t4
        · simp [(RealRAMOp.honest_lt_eq_true ω u t4).mpr h4, h4]
        · simp only [(RealRAMOp.honest_lt_eq_false ω u t4).mpr h4, Bool.false_eq_true, ↓reduceIte,
            h4, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift]
          by_cases h5 : u < t5
          · simp [(RealRAMOp.honest_lt_eq_true ω u t5).mpr h5, h5]
          · simp [(RealRAMOp.honest_lt_eq_false ω u t5).mpr h5, h5]

private theorem countQueries_threeWayBranch2Prog (oracle : {ι : Type} → RealRAMOp ι → ι)
    (a b x : Fin 3 → ℝ) (τ u : ℝ) : (threeWayBranch2Prog a b x τ u).countQueries oracle ≤ 17 := by
  simp only [threeWayBranch2Prog, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
    Cslib.FreeM.countQueries_pure, Cslib.FreeM.countQueries_ite]
  split_ifs <;> omega

/-- Unit-cost real-RAM implementation of Algorithm 1 (`Three-Way-Coupling`) over `Cslib.FreeM`. -/
def threeWayCouplingProg (step : ℕ) (a b : Fin 3 → ℝ) : Cslib.FreeM RealRAMOp (Fin 3 → ℤ) := do
  let τ ← couplingTauProg a b
  let x ← couplingXProg a b τ
  let u ← RealRAMOp.doSampleUniform step
  let hu_neg ← RealRAMOp.doLt u 0
  let hu_lt ← RealRAMOp.doLt u τ
  if !hu_neg && hu_lt then
    threeWayBranch1Prog x τ u
  else
    threeWayBranch2Prog a b x τ u

/-- Under the honest real-RAM oracle, `threeWayCouplingProg` evaluates to the exact mathematical
output `threeWayCouplingStep a b (ω.2.2 t)`. -/
theorem threeWayCouplingProg_eval_honest {d T : ℕ} (ω : GaussianTripletSpace d T)
    (t : Fin T) (a b : Fin 3 → ℝ) :
    (threeWayCouplingProg t.1 a b).eval (RealRAMOp.honest ω) =
      threeWayCouplingStep a b (ω.2.2 t) := by
  simp only [threeWayCouplingProg, Cslib.FreeM.eval_bind, Cslib.FreeM.eval_lift,
    eval_honest_couplingTauProg, eval_honest_couplingXProg, RealRAMOp.honest_sampleUniform]
  by_cases hu : 0 ≤ ω.2.2 t ∧ ω.2.2 t < couplingTau a b
  · have hneg : RealRAMOp.honest ω (.lt (ω.2.2 t) 0) = false :=
      (RealRAMOp.honest_lt_eq_false ω (ω.2.2 t) 0).mpr (not_lt.mpr hu.1)
    have hlt : RealRAMOp.honest ω (.lt (ω.2.2 t) (couplingTau a b)) = true :=
      (RealRAMOp.honest_lt_eq_true ω (ω.2.2 t) (couplingTau a b)).mpr hu.2
    rw [threeWayCouplingStep_of_mem hu]
    simp only [hneg, hlt, Bool.not_false, Bool.and_self, ↓reduceIte,
      eval_honest_threeWayBranch1Prog]
  · have hcond : (!(RealRAMOp.honest ω (.lt (ω.2.2 t) 0)) &&
        RealRAMOp.honest ω (.lt (ω.2.2 t) (couplingTau a b))) = false := by
      by_cases h1 : ω.2.2 t < 0
      · simp [(RealRAMOp.honest_lt_eq_true ω (ω.2.2 t) 0).mpr h1]
      · have h2 : ¬(ω.2.2 t < couplingTau a b) := fun hlt ↦ hu ⟨le_of_not_gt h1, hlt⟩
        simp [(RealRAMOp.honest_lt_eq_false ω (ω.2.2 t) 0).mpr h1,
          (RealRAMOp.honest_lt_eq_false ω (ω.2.2 t) (couplingTau a b)).mpr h2]
    rw [threeWayCouplingStep_of_not_mem hu]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, eval_honest_threeWayBranch2Prog]

/-- `threeWayCouplingProg` runs in `O(1)` time: at most `60` primitive real-RAM operations under
every oracle and every input. -/
theorem threeWayCouplingProg_countQueries_le
    (oracle : {ι : Type} → RealRAMOp ι → ι) (step : ℕ) (a b : Fin 3 → ℝ) :
    (threeWayCouplingProg step a b).countQueries oracle ≤ 60 := by
  simp only [threeWayCouplingProg, Cslib.FreeM.countQueries_bind, Cslib.FreeM.countQueries_lift,
    countQueries_couplingTauProg, countQueries_couplingXProg, Cslib.FreeM.countQueries_ite]
  split_ifs
  · rw [countQueries_threeWayBranch1Prog]; omega
  · have h := countQueries_threeWayBranch2Prog oracle a b
      ((couplingXProg a b ((couplingTauProg a b).eval oracle)).eval oracle)
      ((couplingTauProg a b).eval oracle) ((RealRAMOp.doSampleUniform step).eval oracle)
    omega

end Papers.arxiv_2607_04388
