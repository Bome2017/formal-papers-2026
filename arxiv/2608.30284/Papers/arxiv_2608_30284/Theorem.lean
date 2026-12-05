module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dragomir Grozev, Nikolai Nikolov, "A Note on the Converse Sendov Problem", arXiv:2608.30284
(2026-08-31), https://arxiv.org/abs/2608.30284. Original paper copyright (c) 2026 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2608_30284.GeometricMedian
public import Papers.arxiv_2608_30284.OddDegree

/-!
# Converse Sendov Problem: Main Theorems and Concrete Witnesses

Unified assembly of the sharp converse Sendov bounds, equality characterizations, radius
formula, geometric-median proposition, and concrete intended-domain non-vacuity witnesses for
Dragomir Grozev and Nikolai Nikolov, *A Note on the Converse Sendov Problem* (`arXiv:2608.30284`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2608_30284`:

- `converseSendovRadius_eq`, `converseSendov_bounds_properties`
- `converseSendov_inequality`, `converseSendov_even_equality_Ioo`,
  `converseSendov_odd_equality_Ioo`, `converseSendov_equality_Ioo`,
  `converseSendov_theorem1`
- `converseSendov_proposition2`
- `witness_even_deg2_half`, `witness_odd_deg3_two_thirds`,
  `witness_r_zero_cube_roots`, `witness_r_one_double_root`

## Source correspondence

All references are to `Sendov_converse_problem.tex` (`arXiv:2608.30284`):
- Theorem 1, equations (1)–(2):
  `converseSendovRadius_eq`, `converseSendov_inequality`,
  `converseSendov_even_equality_Ioo`, `converseSendov_odd_equality_Ioo`,
  `converseSendov_equality_Ioo`, `converseSendov_theorem1`.
- Section 1 (monotonicity and boundary values of $E$ and $O_n$):
  `converseSendov_bounds_properties`.
- Proposition 2, equation (3):
  `converseSendov_proposition2`.
-/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2608_30284

/-! ### Converse Sendov Radius and Bound Properties -/

/-- For `n ≥ 2` and `r ∈ [0, 1]`, `converseSendovRadius n r` equals `converseSendovEvenBound r`
when `n` is even and `converseSendovOddBound n r` when `n` is odd. -/
theorem converseSendovRadius_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    converseSendovRadius n r =
      if Even n then converseSendovEvenBound r else converseSendovOddBound n r := by
  split_ifs with heven
  · exact converseSendovRadius_even hn heven hr0 hr1
  · exact converseSendovRadius_odd hn (Nat.not_even_iff_odd.mp heven) hr0 hr1

/-- For `n ≥ 2`, `converseSendovEvenBound` and `converseSendovOddBound n` are strictly decreasing
on `[0, 1]`, equal `1` at `0` and `0` at `1`, and satisfy
`converseSendovOddBound n r < converseSendovEvenBound r` for all `r ∈ (0, 1)`. -/
theorem converseSendov_bounds_properties {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn converseSendovEvenBound (Set.Icc 0 1) ∧
      StrictAntiOn (converseSendovOddBound n) (Set.Icc 0 1) ∧
      converseSendovEvenBound 0 = 1 ∧ converseSendovOddBound n 0 = 1 ∧
      converseSendovEvenBound 1 = 0 ∧ converseSendovOddBound n 1 = 0 ∧
      ∀ r ∈ Set.Ioo 0 1, converseSendovOddBound n r < converseSendovEvenBound r :=
  ⟨strictAntiOn_converseSendovEvenBound, strictAntiOn_converseSendovOddBound hn,
    converseSendovEvenBound_zero, converseSendovOddBound_zero hn,
    converseSendovEvenBound_one, converseSendovOddBound_one n,
    fun _ hr ↦ converseSendovOddBound_lt_converseSendovEvenBound hn hr.1 hr.2⟩

/-! ### Sharp Converse Sendov Inequalities and Equality Characterizations -/

/-- If `p` is a monic complex polynomial of degree `n ≥ 2` whose zeros lie in the closed unit
disk and `w` is a critical point of `p`, then `Metric.infDist w (p.rootSet ℂ)` is bounded above
by `converseSendovEvenBound ‖w‖` for even `n` and by `converseSendovOddBound n ‖w‖` for odd
`n`. -/
theorem converseSendov_inequality {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) {w : ℂ}
    (hw : p.derivative.IsRoot w) :
    (Even n → Metric.infDist w (p.rootSet ℂ) ≤ converseSendovEvenBound ‖w‖) ∧
      (Odd n → Metric.infDist w (p.rootSet ℂ) ≤ converseSendovOddBound n ‖w‖) :=
  ⟨fun _ ↦ infDist_rootSet_le_converseSendovEvenBound hp (by omega) hroots hw,
    fun hodd ↦ infDist_rootSet_le_converseSendovOddBound hn hodd hp hdeg hroots hw⟩

/-- For even `n ≥ 2` and `0 < r < 1`, a monic degree-`n` complex polynomial `p` with all zeros
in the closed unit disk and critical point `(r : ℂ)` attains `converseSendovEvenBound r` if and
only if `p = converseSendovEvenExtremal (n / 2) r`. -/
theorem converseSendov_even_equality_Ioo {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {p : ℂ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (hw : p.derivative.IsRoot (r : ℂ)) :
    Metric.infDist (r : ℂ) (p.rootSet ℂ) = converseSendovEvenBound r ↔
      p = converseSendovEvenExtremal (n / 2) r := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf]
  exact infDist_rootSet_eq_converseSendovEvenBound_iff hm hr0 hr1 hp (by omega) hroots hw

/-- For odd `n ≥ 2`, `0 < r < 1`, and `Real.cos θ = converseSendovOddCos (n / 2) r`, a monic
degree-`n` complex polynomial `p` with all zeros in the closed unit disk and critical point
`(r : ℂ)` attains `converseSendovOddBound n r` if and only if
`p = converseSendovOddExtremal (n / 2) θ`. -/
theorem converseSendov_odd_equality_Ioo {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {r θ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hcos : Real.cos θ = converseSendovOddCos (n / 2) r)
    {p : ℂ[X]} (hp : p.Monic) (hdeg : p.natDegree = n)
    (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) (hw : p.derivative.IsRoot (r : ℂ)) :
    Metric.infDist (r : ℂ) (p.rootSet ℂ) = converseSendovOddBound n r ↔
      p = converseSendovOddExtremal (n / 2) θ := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  have hhalf : (2 * m + 1) / 2 = m := by omega
  rw [hhalf] at hcos ⊢
  exact infDist_rootSet_eq_converseSendovOddBound_iff hm hr0 hr1 hcos hp hdeg hroots hw

/-- Sharpness and equality characterization for `n ≥ 2` and `0 < r < 1` at `w = (r : ℂ)` in both
even and odd degrees, including existence and admissibility of the extremal configurations. -/
theorem converseSendov_equality_Ioo {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (Even n →
      (converseSendovEvenExtremal (n / 2) r).Monic ∧
      (converseSendovEvenExtremal (n / 2) r).natDegree = n ∧
      (converseSendovEvenExtremal (n / 2) r).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      (converseSendovEvenExtremal (n / 2) r).derivative.IsRoot (r : ℂ) ∧
      Metric.infDist (r : ℂ) ((converseSendovEvenExtremal (n / 2) r).rootSet ℂ) =
        converseSendovEvenBound r ∧
      ∀ {p : ℂ[X]}, p.Monic → p.natDegree = n →
        p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 → p.derivative.IsRoot (r : ℂ) →
        (Metric.infDist (r : ℂ) (p.rootSet ℂ) = converseSendovEvenBound r ↔
          p = converseSendovEvenExtremal (n / 2) r)) ∧
    (Odd n →
      ∃ θ ∈ Set.Ioo 0 (Real.pi / 2),
        Real.cos θ = converseSendovOddCos (n / 2) r ∧
        (converseSendovOddExtremal (n / 2) θ).Monic ∧
        (converseSendovOddExtremal (n / 2) θ).natDegree = n ∧
        (converseSendovOddExtremal (n / 2) θ).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧
        (converseSendovOddExtremal (n / 2) θ).derivative.IsRoot (r : ℂ) ∧
        Metric.infDist (r : ℂ) ((converseSendovOddExtremal (n / 2) θ).rootSet ℂ) =
          converseSendovOddBound n r ∧
        ∀ θ' : ℝ, Real.cos θ' = converseSendovOddCos (n / 2) r →
          ∀ {p : ℂ[X]}, p.Monic → p.natDegree = n →
            p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 → p.derivative.IsRoot (r : ℂ) →
            (Metric.infDist (r : ℂ) (p.rootSet ℂ) = converseSendovOddBound n r ↔
              p = converseSendovOddExtremal (n / 2) θ')) := by
  constructor
  · intro heven
    obtain ⟨m, rfl⟩ := heven
    have hm : 1 ≤ m := by omega
    rw [show (m + m) / 2 = m by omega]
    refine ⟨monic_converseSendovEvenExtremal m r,
      by rw [natDegree_converseSendovEvenExtremal]; omega,
      converseSendovEvenExtremal_rootSet_subset hm hr0.le hr1.le,
      isRoot_derivative_converseSendovEvenExtremal hm hr0.le hr1.le,
      infDist_converseSendovEvenExtremal hm hr0.le hr1.le,
      fun hp hdeg hroots hw ↦
        infDist_rootSet_eq_converseSendovEvenBound_iff hm hr0 hr1 hp (by omega) hroots hw⟩
  · intro hodd
    obtain ⟨m, rfl⟩ := hodd
    have hm : 1 ≤ m := by omega
    rw [show (2 * m + 1) / 2 = m by omega]
    obtain ⟨θ, hθ_mem, hcos⟩ := exists_cos_eq_converseSendovOddCos hm hr0 hr1
    refine ⟨θ, hθ_mem, hcos, monic_converseSendovOddExtremal m θ,
      natDegree_converseSendovOddExtremal m θ, converseSendovOddExtremal_rootSet_subset m θ,
      isRoot_derivative_converseSendovOddExtremal hm hr0 hr1 hcos,
      infDist_converseSendovOddExtremal hm hr0 hr1 hcos,
      fun θ' hcos' _ hp hdeg hroots hw ↦
        infDist_rootSet_eq_converseSendovOddBound_iff hm hr0 hr1 hcos' hp hdeg hroots hw⟩

/-- Unified statement of the sharp converse Sendov bounds for monic degree-`n` complex
polynomials (`n ≥ 2`) with zeros in the closed unit disk and critical point `w`, together with
sharpness existence on `(0, 1)` and complete equality characterizations for `w = (r : ℂ)` with
`r ∈ (0, 1)`, for `‖w‖ = 0`, and for `‖w‖ = 1`. -/
theorem converseSendov_theorem1 {n : ℕ} (hn : 2 ≤ n) {p : ℂ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) (hroots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1) {w : ℂ}
    (hw : p.derivative.IsRoot w) :
    ((Even n → Metric.infDist w (p.rootSet ℂ) ≤ converseSendovEvenBound ‖w‖) ∧
      (Odd n → Metric.infDist w (p.rootSet ℂ) ≤ converseSendovOddBound n ‖w‖)) ∧
    (∀ {r : ℝ}, 0 < r → r < 1 →
      (Even n →
        (converseSendovEvenExtremal (n / 2) r).Monic ∧
        (converseSendovEvenExtremal (n / 2) r).natDegree = n ∧
        (converseSendovEvenExtremal (n / 2) r).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧
        (converseSendovEvenExtremal (n / 2) r).derivative.IsRoot (r : ℂ) ∧
        Metric.infDist (r : ℂ) ((converseSendovEvenExtremal (n / 2) r).rootSet ℂ) =
          converseSendovEvenBound r ∧
        (w = (r : ℂ) →
          (Metric.infDist w (p.rootSet ℂ) = converseSendovEvenBound r ↔
            p = converseSendovEvenExtremal (n / 2) r))) ∧
      (Odd n →
        (∃ θ ∈ Set.Ioo 0 (Real.pi / 2),
          Real.cos θ = converseSendovOddCos (n / 2) r ∧
          (converseSendovOddExtremal (n / 2) θ).Monic ∧
          (converseSendovOddExtremal (n / 2) θ).natDegree = n ∧
          (converseSendovOddExtremal (n / 2) θ).rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧
          (converseSendovOddExtremal (n / 2) θ).derivative.IsRoot (r : ℂ) ∧
          Metric.infDist (r : ℂ) ((converseSendovOddExtremal (n / 2) θ).rootSet ℂ) =
            converseSendovOddBound n r) ∧
        (w = (r : ℂ) → ∀ θ : ℝ, Real.cos θ = converseSendovOddCos (n / 2) r →
          (Metric.infDist w (p.rootSet ℂ) = converseSendovOddBound n r ↔
            p = converseSendovOddExtremal (n / 2) θ)))) ∧
    (‖w‖ = 0 →
      (Metric.infDist w (p.rootSet ℂ) = 1 ↔ (∀ z ∈ p.roots, ‖z‖ = 1) ∧ p.roots.sum = 0)) ∧
    (‖w‖ = 1 →
      (Metric.infDist w (p.rootSet ℂ) = 0 ↔ 2 ≤ p.rootMultiplicity w)) := by
  refine ⟨converseSendov_inequality hn hp hdeg hroots hw, ?_, ?_, ?_⟩
  · intro r hr0 hr1
    obtain ⟨heven_eq, hodd_eq⟩ := converseSendov_equality_Ioo hn hr0 hr1
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, heq⟩ := heven_eq heven
      exact ⟨h1, h2, h3, h4, h5, fun hwr ↦ hwr ▸ heq hp hdeg hroots (hwr ▸ hw)⟩
    · obtain ⟨θ, hθ, hcos, h1, h2, h3, h4, h5, heq⟩ := hodd_eq hodd
      exact ⟨⟨θ, hθ, hcos, h1, h2, h3, h4, h5⟩,
        fun hwr θ' hcos' ↦ hwr ▸ heq θ' hcos' hp hdeg hroots (hwr ▸ hw)⟩
  · intro hw0
    obtain rfl : w = 0 := norm_eq_zero.mp hw0
    exact infDist_zero_eq_one_iff hp (by omega) hroots hw
  · intro hw1
    exact infDist_eq_zero_iff_two_le_rootMultiplicity_of_norm_eq_one hp (by omega) hroots hw1 hw

/-! ### Geometric-Median Bound and Equality Cases -/

/-- Unified statement of the geometric-median upper bound on `Metric.infDist w (p.rootSet ℂ)`
for `p = ∏ j : Fin n, (X - C (z j))` (`n ≥ 2`) with critical point `w`, the full equality
characterization (equidistant centered roots or a two-cluster configuration), and the containment
of the `α = β` and `2 * k = n` two-cluster subcases in the equidistant centered case. -/
theorem converseSendov_proposition2 {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) {w : ℂ}
    (hw : (∏ j : Fin n, (X - C (z j))).derivative.IsRoot w) :
    Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ) ≤ minSumDist z / n ∧
      (Metric.infDist w ((∏ j : Fin n, (X - C (z j))).rootSet ℂ) = minSumDist z / n ↔
        ((∀ i j : Fin n, ‖z i - w‖ = ‖z j - w‖) ∧ ∑ j : Fin n, (z j - w) = 0) ∨
        (∃ (k : ℕ) (α β : ℂ), 1 ≤ k ∧ k ≤ n - 1 ∧
          ∏ j : Fin n, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (n - k) ∧
          w = (((n - k : ℕ) : ℂ) * α + (k : ℂ) * β) / n)) ∧
      (∀ (k : ℕ) (α β : ℂ), 1 ≤ k → k ≤ n - 1 →
        ∏ j : Fin n, (X - C (z j)) = (X - C α) ^ k * (X - C β) ^ (n - k) →
        w = (((n - k : ℕ) : ℂ) * α + (k : ℂ) * β) / n →
        (α = β ∨ 2 * k = n) →
        (∀ i j : Fin n, ‖z i - w‖ = ‖z j - w‖) ∧ ∑ j : Fin n, (z j - w) = 0) :=
  ⟨infDist_rootSet_le_minSumDist_div hn z hw, infDist_rootSet_eq_minSumDist_div_iff hn z hw,
    fun _ _ _ hk1 hk2 hp hw_eq hcase ↦
      two_cluster_subset_equidistant_centered hn hk1 hk2 z hp hw_eq hcase⟩

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness for degree `n = 2` at `r = 1 / 2`: `converseSendovEvenExtremal 1 (1 / 2)`
equals `X ^ 2 - X + 1`, satisfies all hypotheses at `w = (1 / 2 : ℂ)`, and attains distance
`Real.sqrt 3 / 2 = converseSendovEvenBound (1 / 2)`. -/
theorem witness_even_deg2_half :
    let p := converseSendovEvenExtremal 1 (1 / 2)
    p = X ^ 2 - X + 1 ∧ p.Monic ∧ p.natDegree = 2 ∧
      p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧ p.derivative.IsRoot (1 / 2 : ℂ) ∧
      ‖(1 / 2 : ℂ)‖ = 1 / 2 ∧ converseSendovEvenBound (1 / 2) = Real.sqrt 3 / 2 ∧
      Metric.infDist (1 / 2 : ℂ) (p.rootSet ℂ) = Real.sqrt 3 / 2 := by
  intro p
  have hbound : converseSendovEvenBound (1 / 2) = Real.sqrt 3 / 2 := by
    rw [converseSendovEvenBound_def, show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hpoly : p = X ^ 2 - X + 1 := by
    dsimp [p]
    rw [converseSendovEvenExtremal_def, pow_one, pow_one,
      show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl]
    have hs : (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℂ) ^ 2 = ((3 / 4 : ℝ) : ℂ) := by
      exact_mod_cast (by rw [Real.sq_sqrt (by norm_num)]; norm_num :
        Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) ^ 2 = 3 / 4)
    calc (X - C ((1 / 2 : ℂ) + Complex.I * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2))) *
          (X - C ((1 / 2 : ℂ) - Complex.I * Real.sqrt (1 - (1 / 2 : ℝ) ^ 2)))
        = (X - C (1 / 2 : ℂ)) ^ 2 -
            C (Complex.I ^ 2 * (Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) : ℂ) ^ 2) := by
          simp only [map_add, map_sub, map_mul, map_pow]; ring
      _ = (X - C (1 / 2 : ℂ)) ^ 2 + C (3 / 4 : ℂ) := by
          rw [Complex.I_sq, hs, show ((3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) by push_cast; rfl,
            neg_one_mul, map_neg]; ring
      _ = X ^ 2 - C ((2 : ℂ) * (1 / 2)) * X + C ((1 / 2 : ℂ) ^ 2 + 3 / 4) := by
          simp only [map_add, map_mul, map_pow, map_ofNat]; ring
      _ = X ^ 2 - X + 1 := by
          rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num,
            show (1 / 2 : ℂ) ^ 2 + 3 / 4 = 1 by norm_num]; simp
  have hder : p.derivative.IsRoot (1 / 2 : ℂ) := by
    simpa [p] using isRoot_derivative_converseSendovEvenExtremal (m := 1) (r := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hinf : Metric.infDist (1 / 2 : ℂ) (p.rootSet ℂ) = Real.sqrt 3 / 2 := by
    have h := infDist_converseSendovEvenExtremal (m := 1) (r := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    push_cast at h; exact h.trans hbound
  refine ⟨hpoly, monic_converseSendovEvenExtremal 1 (1 / 2), by simp [p],
    converseSendovEvenExtremal_rootSet_subset (m := 1) (r := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num),
    hder, by norm_num, hbound, hinf⟩

/-- Non-vacuity witness for the odd-degree configuration `n = 3, r = 2 / 3`: verifies
`converseSendovOddCos 1 (2 / 3) = 11 / 14`,
`converseSendovOddBound 3 (2 / 3) = 5 / (3 * Real.sqrt 7)`,
`5 / (3 * Real.sqrt 7) < Real.sqrt 5 / 3 = converseSendovEvenBound (2 / 3)`,
and sharpness at `θ = Real.arccos (11 / 14)` and `w = (2 / 3 : ℂ)`. -/
theorem witness_odd_deg3_two_thirds :
    let θ := Real.arccos (11 / 14)
    let p := converseSendovOddExtremal 1 θ
    converseSendovOddCos 1 (2 / 3) = 11 / 14 ∧
      converseSendovOddBound 3 (2 / 3) = 5 / (3 * Real.sqrt 7) ∧
      converseSendovEvenBound (2 / 3) = Real.sqrt 5 / 3 ∧
      5 / (3 * Real.sqrt 7) < Real.sqrt 5 / 3 ∧
      θ ∈ Set.Ioo 0 (Real.pi / 2) ∧ Real.cos θ = 11 / 14 ∧
      p.Monic ∧ p.natDegree = 3 ∧ p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      p.derivative.IsRoot (2 / 3 : ℂ) ∧ ‖(2 / 3 : ℂ)‖ = 2 / 3 ∧
      Metric.infDist (2 / 3 : ℂ) (p.rootSet ℂ) = 5 / (3 * Real.sqrt 7) := by
  intro θ p
  have hcos_val : converseSendovOddCos 1 (2 / 3) = 11 / 14 := by
    rw [converseSendovOddCos_def]; norm_num
  have hodd_val : converseSendovOddBound 3 (2 / 3) = 5 / (3 * Real.sqrt 7) := by
    rw [converseSendovOddBound_def,
      show (((3 : ℕ) : ℝ) - 1) * (1 - 2 / 3 : ℝ) /
        ((((3 : ℕ) : ℝ) - 1) + (((3 : ℕ) : ℝ) + 1) * (2 / 3 : ℝ)) = 1 / 7 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_one]
    ring
  have heven_val : converseSendovEvenBound (2 / 3) = Real.sqrt 5 / 3 := by
    rw [converseSendovEvenBound_def, show (1 : ℝ) - (2 / 3 : ℝ) ^ 2 = 5 / 3 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlt : 5 / (3 * Real.sqrt 7) < Real.sqrt 5 / 3 := by
    rw [← hodd_val, ← heven_val]
    exact converseSendovOddBound_lt_converseSendovEvenBound
      (by norm_num) (by norm_num) (by norm_num)
  have hcos_θ : Real.cos θ = 11 / 14 := Real.cos_arccos (by norm_num) (by norm_num)
  have hcos_eq : Real.cos θ = converseSendovOddCos 1 (2 / 3) := hcos_θ.trans hcos_val.symm
  have hder : p.derivative.IsRoot (2 / 3 : ℂ) := by
    simpa [p] using isRoot_derivative_converseSendovOddExtremal (m := 1) (r := 2 / 3)
      (by norm_num) (by norm_num) (by norm_num) hcos_eq
  have hinf : Metric.infDist (2 / 3 : ℂ) (p.rootSet ℂ) = 5 / (3 * Real.sqrt 7) := by
    have h := infDist_converseSendovOddExtremal (m := 1) (r := 2 / 3)
      (by norm_num) (by norm_num) (by norm_num) hcos_eq
    push_cast at h; exact h.trans hodd_val
  exact ⟨hcos_val, hodd_val, heven_val, hlt,
    ⟨Real.arccos_pos.mpr (by norm_num), Real.arccos_lt_pi_div_two.mpr (by norm_num)⟩, hcos_θ,
    monic_converseSendovOddExtremal 1 θ, natDegree_converseSendovOddExtremal 1 θ,
    converseSendovOddExtremal_rootSet_subset 1 θ, hder, by norm_num, hinf⟩

/-- Non-vacuity witness for the boundary case `r = 0`: `X ^ 3 - 1` has critical point `w = 0`,
all roots on the unit circle summing to `0`, and `Metric.infDist 0 (p.rootSet ℂ) = 1`. -/
theorem witness_r_zero_cube_roots :
    let p : ℂ[X] := X ^ 3 - 1
    p.Monic ∧ p.natDegree = 3 ∧ p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      p.derivative.IsRoot 0 ∧ ‖(0 : ℂ)‖ = 0 ∧ Metric.infDist (0 : ℂ) (p.rootSet ℂ) = 1 ∧
      (∀ z ∈ p.roots, ‖z‖ = 1) ∧ p.roots.sum = 0 := by
  intro p
  have hp_monic : p.Monic := by simpa [p] using monic_X_pow_sub_C (1 : ℂ) (by norm_num)
  have hp_deg : p.natDegree = 3 := by simpa [p] using natDegree_X_pow_sub_C (n := 3) (1 : ℂ)
  have hp_norm_eq : ∀ z ∈ p.rootSet ℂ, ‖z‖ = 1 := fun z hz ↦ by
    rw [mem_rootSet_of_ne hp_monic.ne_zero, coe_aeval_eq_eval] at hz
    have hz_pow : ‖z‖ ^ 3 = 1 := by
      rw [← norm_pow, show z ^ 3 = 1 by simpa [p, sub_eq_zero] using hz, norm_one]
    have hfac : (‖z‖ - 1) * (‖z‖ ^ 2 + ‖z‖ + 1) = 0 := by linarith
    have hpos : 0 < ‖z‖ ^ 2 + ‖z‖ + 1 := by positivity
    linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
  have hp_roots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz ↦ by
    simpa [Metric.mem_closedBall] using (hp_norm_eq z hz).le
  have hp_deriv : p.derivative.IsRoot (0 : ℂ) := by
    rw [IsRoot, show p = X ^ 3 - 1 from rfl, derivative_sub, derivative_X_pow, derivative_one]
    simp
  have hp_dist : Metric.infDist (0 : ℂ) (p.rootSet ℂ) = 1 := by
    refine le_antisymm (infDist_zero_le_one hp_monic (by rw [hp_deg]; norm_num) hp_roots) ?_
    rw [Metric.le_infDist (rootSet_nonempty_of_natDegree_pos (by rw [hp_deg]; norm_num))]
    exact fun z hz ↦ by simpa [dist_eq_norm] using (hp_norm_eq z hz).ge
  have hchar := (infDist_zero_eq_one_iff hp_monic (by rw [hp_deg]; norm_num) hp_roots
    hp_deriv).mp hp_dist
  exact ⟨hp_monic, hp_deg, hp_roots, hp_deriv, norm_zero, hp_dist, hchar.1, hchar.2⟩

/-- Non-vacuity witness for the boundary case `r = 1`: `(X - 1) ^ 2` has critical point `w = 1`
of multiplicity `2`, with `Metric.infDist 1 (p.rootSet ℂ) = 0`. -/
theorem witness_r_one_double_root :
    let p : ℂ[X] := (X - 1) ^ 2
    p.Monic ∧ p.natDegree = 2 ∧ p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      p.derivative.IsRoot 1 ∧ ‖(1 : ℂ)‖ = 1 ∧ Metric.infDist (1 : ℂ) (p.rootSet ℂ) = 0 ∧
      p.rootMultiplicity 1 = 2 := by
  intro p
  have hp_monic : p.Monic := (monic_X_sub_C (1 : ℂ)).pow 2
  have hp_deg : p.natDegree = 2 := by
    rw [show p = (X - C (1 : ℂ)) ^ 2 by simp [p], natDegree_pow, natDegree_X_sub_C, mul_one]
  have hp_roots : p.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_rootSet_of_ne hp_monic.ne_zero, coe_aeval_eq_eval] at hz
    simp only [p, eval_pow, eval_sub, eval_X, eval_one, pow_eq_zero_iff (by norm_num : 2 ≠ 0),
      sub_eq_zero] at hz
    subst hz; simp
  have hp_deriv : p.derivative.IsRoot (1 : ℂ) := by
    rw [IsRoot, show p = (X - C (1 : ℂ)) ^ 2 by simp [p], derivative_pow, derivative_X_sub_C]
    simp
  have hp_dist : Metric.infDist (1 : ℂ) (p.rootSet ℂ) = 0 :=
    (infDist_eq_zero_and_two_le_rootMultiplicity_of_norm_eq_one hp_monic
      (by rw [hp_deg]) hp_roots norm_one hp_deriv).1
  have hp_mult : p.rootMultiplicity 1 = 2 := by
    rw [show p = (X - C (1 : ℂ)) ^ 2 by simp [p], ← count_roots,
      roots_pow, roots_X_sub_C, Multiset.count_nsmul, Multiset.count_singleton]; simp
  exact ⟨hp_monic, hp_deg, hp_roots, hp_deriv, norm_one, hp_dist, hp_mult⟩

end Papers.arxiv_2608_30284
