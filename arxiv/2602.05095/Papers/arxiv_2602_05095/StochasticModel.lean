module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Chen, Chris Cummins, Ben Eltschig,
   Dejan Grubisic, Leopold Haller, Letong Hong, Andranik Kurghinyan, Kenny Lau, Hugh Leather,
   Seewoo Lee, Aram Markosyan, Ken Ono, Manooshree Patel, Gaurang Pendharkar, Vedant Rathi, Alex
   Schneidman, Volker Seeker, Shubho Sengupta, Ishan Sinha, Jimmy Xin, Jujian Zhang, "Dead ends
   in square-free digit walks", arXiv:2602.05095 (v2), https://arxiv.org/abs/2602.05095. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Blind Unlimited Stochastic Model for Square-Free Digit Walks

Formalizes the "Blind Unlimited Model" stochastic heuristic of Miller et al. as presented in
Evan Chen et al., *Dead ends in square-free digit walks* (`arXiv:2602.05095v2`,
`main.tex`, Section 1): the square-free density $\rho = 6 / \pi^2$,
the height-bounded extinction recursion $P_{k+1} = ((1 - \rho) + \rho P_k)^b$, convergence to the
extinction probability $\ell = \lim_{k \to \infty} P_k$, its fixed-point equation, and certified
rational enclosures for $\rho P_1 \approx 5.21818 \times 10^{-5}$ and
$\ell \approx 8.59502 \times 10^{-5}$.

Every declaration in this module is proved under standard Lean axioms.

## Main declarations

- `squarefreeAsymptoticDensity`, `squarefreeAsymptoticDensity_def`,
  `squarefreeAsymptoticDensity_pos`, `squarefreeAsymptoticDensity_lt_one`:
  the asymptotic density $\rho = 6 / \pi^2$ of square-free positive integers.
- `blindBaseExtinctionProb`, `blindExtinctionProb`, `monotone_blindBaseExtinctionProb`,
  `monotone_blindExtinctionProb`, `blindExtinctionLimit`, `tendsto_blindExtinctionProb`,
  `blindExtinctionLimit_eq`: height-bounded extinction recursion and limit fixed point.
- `blindDeadEndPrediction_bounds`, `blindExtinctionLimit_bounds`: certified rational enclosures
  for the stochastic dead-end density prediction $\rho P_1 \approx 5.21818 \times 10^{-5}$ and
  extinction probability $\ell \approx 8.59502 \times 10^{-5}$.

## Source correspondence

- `main.tex` (`arXiv:2602.05095v2`), Section 1 (lines 249–304):
  stochastic "Blind Unlimited Model", height-$k$ extinction recursion
  $P_{k+1} = ((1 - \rho) + \rho P_k)^{10}$, limit $\ell \approx 8.59502 \times 10^{-5}$, and
  stochastic dead-end density prediction $\frac{6}{\pi^2} P_1 \approx 5.21818 \times 10^{-5}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_05095

open Filter
open scoped Topology

/-! ### Section 1: The Blind Unlimited Stochastic Model -/

/-- The asymptotic density $\rho = 6 / \pi^2$ of square-free positive integers. -/
noncomputable def squarefreeAsymptoticDensity : ℝ :=
  6 / Real.pi ^ 2

/-- Definitional unfolding for `squarefreeAsymptoticDensity`. -/
theorem squarefreeAsymptoticDensity_def :
    squarefreeAsymptoticDensity = 6 / Real.pi ^ 2 :=
  rfl

/-- The asymptotic density $6 / \pi^2$ of square-free positive integers is strictly positive. -/
theorem squarefreeAsymptoticDensity_pos : 0 < squarefreeAsymptoticDensity := by
  rw [squarefreeAsymptoticDensity_def]
  positivity

/-- The asymptotic density $6 / \pi^2$ of square-free positive integers is strictly less than $1$.
-/
theorem squarefreeAsymptoticDensity_lt_one : squarefreeAsymptoticDensity < 1 := by
  rw [squarefreeAsymptoticDensity_def, div_lt_one (by positivity)]
  have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

/-- In the base-$b$ independent branching model, `blindBaseExtinctionProb b k` is the probability
that the rooted digit-walk tree generated from a square-free root has finite height at most $k$. -/
noncomputable def blindBaseExtinctionProb (b : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    ((1 - squarefreeAsymptoticDensity) +
      squarefreeAsymptoticDensity * blindBaseExtinctionProb b k) ^ b

/-- Definitional unfolding of `blindBaseExtinctionProb` at height $0$. -/
@[simp, grind =]
theorem blindBaseExtinctionProb_zero (b : ℕ) : blindBaseExtinctionProb b 0 = 0 :=
  rfl

/-- Recursion step for `blindBaseExtinctionProb` at height $k + 1$. -/
@[simp, grind =]
theorem blindBaseExtinctionProb_succ (b k : ℕ) :
    blindBaseExtinctionProb b (k + 1) =
      ((1 - squarefreeAsymptoticDensity) +
        squarefreeAsymptoticDensity * blindBaseExtinctionProb b k) ^ b :=
  rfl

/-- Evaluation of `blindBaseExtinctionProb` at height $1$. -/
@[grind =]
theorem blindBaseExtinctionProb_one (b : ℕ) :
    blindBaseExtinctionProb b 1 = (1 - squarefreeAsymptoticDensity) ^ b := by
  simp [blindBaseExtinctionProb_succ]

/-- In the base-$10$ Blind Unlimited Model, `blindExtinctionProb k` is the probability $P_k$ that
the rooted digit-walk tree from a square-free root has finite height at most $k$. -/
noncomputable def blindExtinctionProb : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    ((1 - squarefreeAsymptoticDensity) + squarefreeAsymptoticDensity * blindExtinctionProb k) ^ 10

/-- At height $0$, the extinction probability $P_0$ is $0$. -/
@[simp, grind =]
theorem blindExtinctionProb_zero : blindExtinctionProb 0 = 0 :=
  rfl

/-- Branching recursion $P_{k+1} = ((1 - \rho) + \rho P_k)^{10}$ for the Blind Unlimited Model. -/
theorem blindExtinctionProb_succ (k : ℕ) :
    blindExtinctionProb (k + 1) =
      ((1 - squarefreeAsymptoticDensity) +
        squarefreeAsymptoticDensity * blindExtinctionProb k) ^ 10 :=
  rfl

/-- At height $1$, the probability that a square-free root has no square-free base-$10$ children is
$P_1 = (1 - \rho)^{10}$. -/
@[simp, grind =]
theorem blindExtinctionProb_one :
    blindExtinctionProb 1 = (1 - squarefreeAsymptoticDensity) ^ 10 := by
  rw [blindExtinctionProb_succ, blindExtinctionProb_zero, mul_zero, add_zero]

/-- Agreement between `blindExtinctionProb` and `blindBaseExtinctionProb 10`. -/
theorem blindExtinctionProb_eq_blindBaseExtinctionProb_ten (k : ℕ) :
    blindExtinctionProb k = blindBaseExtinctionProb 10 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [blindExtinctionProb_succ, ih]

/-- For every base $b$ and height $k$, `blindBaseExtinctionProb b k` is nonnegative. -/
theorem blindBaseExtinctionProb_nonneg (b k : ℕ) : 0 ≤ blindBaseExtinctionProb b k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [blindBaseExtinctionProb_succ]
    have hρ0 : 0 ≤ squarefreeAsymptoticDensity := squarefreeAsymptoticDensity_pos.le
    have hρ1 : 0 ≤ 1 - squarefreeAsymptoticDensity :=
      sub_nonneg.mpr squarefreeAsymptoticDensity_lt_one.le
    positivity

/-- For every base $b \ge 1$ and height $k$, `blindBaseExtinctionProb b k < 1`. -/
theorem blindBaseExtinctionProb_lt_one {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    blindBaseExtinctionProb b k < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [blindBaseExtinctionProb_succ]
    have hρ0 : 0 < squarefreeAsymptoticDensity := squarefreeAsymptoticDensity_pos
    have hρ1 : 0 < 1 - squarefreeAsymptoticDensity := sub_pos.mpr squarefreeAsymptoticDensity_lt_one
    have hk0 : 0 ≤ blindBaseExtinctionProb b k := blindBaseExtinctionProb_nonneg b k
    have hbase_pos :
        0 ≤ (1 - squarefreeAsymptoticDensity) +
          squarefreeAsymptoticDensity * blindBaseExtinctionProb b k := by
      positivity
    have hbase_lt :
        (1 - squarefreeAsymptoticDensity) +
          squarefreeAsymptoticDensity * blindBaseExtinctionProb b k < 1 := by
      nlinarith
    exact pow_lt_one₀ hbase_pos hbase_lt (by omega)

/-- For every base $b$, the sequence `blindBaseExtinctionProb b` is monotone. -/
theorem monotone_blindBaseExtinctionProb (b : ℕ) : Monotone (blindBaseExtinctionProb b) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  induction k with
  | zero => exact blindBaseExtinctionProb_nonneg b 1
  | succ k ih =>
    rw [blindBaseExtinctionProb_succ, blindBaseExtinctionProb_succ]
    have hρ0 : 0 ≤ squarefreeAsymptoticDensity := squarefreeAsymptoticDensity_pos.le
    have hρ1 : 0 ≤ 1 - squarefreeAsymptoticDensity :=
      sub_nonneg.mpr squarefreeAsymptoticDensity_lt_one.le
    have hk0 : 0 ≤ blindBaseExtinctionProb b k := blindBaseExtinctionProb_nonneg b k
    gcongr

/-- For every height $k$, the base-$10$ extinction probability $P_k$ is nonnegative. -/
theorem blindExtinctionProb_nonneg (k : ℕ) : 0 ≤ blindExtinctionProb k := by
  rw [blindExtinctionProb_eq_blindBaseExtinctionProb_ten]
  exact blindBaseExtinctionProb_nonneg 10 k

/-- For every height $k$, the base-$10$ extinction probability $P_k$ is strictly less than $1$. -/
theorem blindExtinctionProb_lt_one (k : ℕ) : blindExtinctionProb k < 1 := by
  rw [blindExtinctionProb_eq_blindBaseExtinctionProb_ten]
  exact blindBaseExtinctionProb_lt_one (by decide) k

/-- The sequence $k \mapsto P_k$ of height-bounded extinction probabilities is monotone. -/
theorem monotone_blindExtinctionProb : Monotone blindExtinctionProb := by
  intro m n hmn
  rw [blindExtinctionProb_eq_blindBaseExtinctionProb_ten,
    blindExtinctionProb_eq_blindBaseExtinctionProb_ten]
  exact monotone_blindBaseExtinctionProb 10 hmn

/-- For every height $k \ge 1$, the base-$10$ extinction probability $P_k$ is strictly positive. -/
theorem blindExtinctionProb_pos {k : ℕ} (hk : 1 ≤ k) : 0 < blindExtinctionProb k := by
  have h1 : 0 < blindExtinctionProb 1 := by
    rw [blindExtinctionProb_one]
    have hρ1 : 0 < 1 - squarefreeAsymptoticDensity := sub_pos.mpr squarefreeAsymptoticDensity_lt_one
    positivity
  exact h1.trans_le (monotone_blindExtinctionProb hk)

/-- The predicted extinction probability $\ell = \sup_{k \in \mathbb{N}} P_k = \lim_{k \to \infty}
P_k$ of the rooted square-free digit-walk tree in the Blind Unlimited Model. -/
noncomputable def blindExtinctionLimit : ℝ :=
  ⨆ k : ℕ, blindExtinctionProb k

/-- Definitional unfolding for `blindExtinctionLimit`. -/
theorem blindExtinctionLimit_def :
    blindExtinctionLimit = ⨆ k : ℕ, blindExtinctionProb k :=
  rfl

private lemma bddAbove_range_blindExtinctionProb :
    BddAbove (Set.range blindExtinctionProb) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact (blindExtinctionProb_lt_one k).le⟩

/-- For every height $k$, `blindExtinctionProb k ≤ blindExtinctionLimit`. -/
theorem blindExtinctionProb_le_blindExtinctionLimit (k : ℕ) :
    blindExtinctionProb k ≤ blindExtinctionLimit := by
  rw [blindExtinctionLimit_def]
  exact le_ciSup bddAbove_range_blindExtinctionProb k

/-- The height-$k$ extinction probabilities $P_k$ converge to `blindExtinctionLimit` as
$k \to \infty$. -/
theorem tendsto_blindExtinctionProb :
    Tendsto blindExtinctionProb atTop (𝓝 blindExtinctionLimit) := by
  rw [blindExtinctionLimit_def]
  exact tendsto_atTop_ciSup monotone_blindExtinctionProb bddAbove_range_blindExtinctionProb

/-- The extinction probability $\ell$ satisfies the fixed-point equation
$\ell = ((1 - \rho) + \rho \ell)^{10}$. -/
theorem blindExtinctionLimit_eq :
    blindExtinctionLimit =
      ((1 - squarefreeAsymptoticDensity) +
        squarefreeAsymptoticDensity * blindExtinctionLimit) ^ 10 := by
  have hcont :
      Continuous (fun x : ℝ ↦
        ((1 - squarefreeAsymptoticDensity) + squarefreeAsymptoticDensity * x) ^ 10) := by
    fun_prop
  have h1 : Tendsto (fun k ↦ blindExtinctionProb (k + 1)) atTop (𝓝 blindExtinctionLimit) :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_blindExtinctionProb
  have h2 :
      Tendsto (fun k ↦ blindExtinctionProb (k + 1)) atTop
        (𝓝 (((1 - squarefreeAsymptoticDensity) +
          squarefreeAsymptoticDensity * blindExtinctionLimit) ^ 10)) := by
    simpa only [Function.comp_def, blindExtinctionProb_succ] using
      (hcont.tendsto blindExtinctionLimit).comp tendsto_blindExtinctionProb
  exact tendsto_nhds_unique h1 h2

private lemma squarefreeAsymptoticDensity_bounds :
    (6079271018 : ℝ) / 10 ^ 10 < squarefreeAsymptoticDensity ∧
      squarefreeAsymptoticDensity < (6079271019 : ℝ) / 10 ^ 10 := by
  have hpi_lo : (31415926535 : ℝ) / 10 ^ 10 < Real.pi := by
    have h := Real.pi_gt_d20
    linarith
  have hpi_hi : Real.pi < (31415926536 : ℝ) / 10 ^ 10 := by
    have h := Real.pi_lt_d20
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [squarefreeAsymptoticDensity_def]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    have hsq : Real.pi ^ 2 < ((31415926536 : ℝ) / 10 ^ 10) ^ 2 := by gcongr
    linarith [show (6079271018 : ℝ) / 10 ^ 10 * ((31415926536 : ℝ) / 10 ^ 10) ^ 2 < 6 by norm_num]
  · rw [div_lt_iff₀' (by positivity)]
    have hsq : ((31415926535 : ℝ) / 10 ^ 10) ^ 2 < Real.pi ^ 2 := by gcongr
    linarith [show (6 : ℝ) < (6079271019 : ℝ) / 10 ^ 10 * ((31415926535 : ℝ) / 10 ^ 10) ^ 2 by
      norm_num]

/-- Certified rational enclosure for the Blind Unlimited Model prediction
$\rho P_1 = \frac{6}{\pi^2}(1 - \frac{6}{\pi^2})^{10} \approx 5.21818 \times 10^{-5}$ of the
asymptotic density of base-$10$ dead ends. -/
theorem blindDeadEndPrediction_bounds :
    (521818 : ℝ) / 10 ^ 10 < squarefreeAsymptoticDensity * blindExtinctionProb 1 ∧
      squarefreeAsymptoticDensity * blindExtinctionProb 1 < (521819 : ℝ) / 10 ^ 10 := by
  obtain ⟨hρ_lo, hρ_hi⟩ := squarefreeAsymptoticDensity_bounds
  rw [blindExtinctionProb_one]
  have hp1_lo : (85835754 : ℝ) / 10 ^ 12 < (1 - squarefreeAsymptoticDensity) ^ 10 := by
    calc (85835754 : ℝ) / 10 ^ 12
      _ < (1 - (6079271019 : ℝ) / 10 ^ 10) ^ 10 := by norm_num
      _ < (1 - squarefreeAsymptoticDensity) ^ 10 := by gcongr
  have hp1_hi : (1 - squarefreeAsymptoticDensity) ^ 10 < (85835755 : ℝ) / 10 ^ 12 := by
    calc (1 - squarefreeAsymptoticDensity) ^ 10
      _ < (1 - (6079271018 : ℝ) / 10 ^ 10) ^ 10 := by
        gcongr
        exact sub_nonneg.mpr squarefreeAsymptoticDensity_lt_one.le
      _ < (85835755 : ℝ) / 10 ^ 12 := by norm_num
  constructor
  · calc (521818 : ℝ) / 10 ^ 10
      _ < ((6079271018 : ℝ) / 10 ^ 10) * ((85835754 : ℝ) / 10 ^ 12) := by norm_num
      _ < squarefreeAsymptoticDensity * (1 - squarefreeAsymptoticDensity) ^ 10 :=
        mul_lt_mul'' hρ_lo hp1_lo (by positivity) (by positivity)
  · have hρ0 : 0 ≤ squarefreeAsymptoticDensity := squarefreeAsymptoticDensity_pos.le
    have hp0 : 0 ≤ (1 - squarefreeAsymptoticDensity) ^ 10 :=
      pow_nonneg (sub_nonneg.mpr squarefreeAsymptoticDensity_lt_one.le) 10
    calc squarefreeAsymptoticDensity * (1 - squarefreeAsymptoticDensity) ^ 10
      _ < ((6079271019 : ℝ) / 10 ^ 10) * ((85835755 : ℝ) / 10 ^ 12) :=
        mul_lt_mul'' hρ_hi hp1_hi hρ0 hp0
      _ < (521819 : ℝ) / 10 ^ 10 := by norm_num

/-- Certified rational enclosure for the Blind Unlimited Model extinction probability
$\ell = \lim_{k \to \infty} P_k \approx 8.59502 \times 10^{-5}$. -/
theorem blindExtinctionLimit_bounds :
    (859502 : ℝ) / 10 ^ 10 < blindExtinctionLimit ∧
      blindExtinctionLimit < (859503 : ℝ) / 10 ^ 10 := by
  obtain ⟨hρ_lo, hρ_hi⟩ := squarefreeAsymptoticDensity_bounds
  have step_eq : ∀ x : ℝ,
      (1 - squarefreeAsymptoticDensity) + squarefreeAsymptoticDensity * x =
        1 - squarefreeAsymptoticDensity * (1 - x) := fun x ↦ by ring
  constructor
  · have hp1 : (85835754 : ℝ) / 10 ^ 12 < blindExtinctionProb 1 := by
      rw [blindExtinctionProb_one]
      calc (85835754 : ℝ) / 10 ^ 12
        _ < (1 - (6079271019 : ℝ) / 10 ^ 10) ^ 10 := by norm_num
        _ < (1 - squarefreeAsymptoticDensity) ^ 10 := by gcongr
    have hp2 : (85950063 : ℝ) / 10 ^ 12 < blindExtinctionProb 2 := by
      rw [blindExtinctionProb_succ 1, step_eq]
      have h1_lt : blindExtinctionProb 1 < 1 := blindExtinctionProb_lt_one 1
      have hsub :
          squarefreeAsymptoticDensity * (1 - blindExtinctionProb 1) <
            ((6079271019 : ℝ) / 10 ^ 10) * (1 - (85835754 : ℝ) / 10 ^ 12) := by
        refine mul_lt_mul'' hρ_hi (by linarith) squarefreeAsymptoticDensity_pos.le (by linarith)
      calc (85950063 : ℝ) / 10 ^ 12
        _ < (1 - ((6079271019 : ℝ) / 10 ^ 10) * (1 - (85835754 : ℝ) / 10 ^ 12)) ^ 10 := by norm_num
        _ < (1 - squarefreeAsymptoticDensity * (1 - blindExtinctionProb 1)) ^ 10 := by gcongr
    have hp3 : (859502 : ℝ) / 10 ^ 10 < blindExtinctionProb 3 := by
      rw [blindExtinctionProb_succ 2, step_eq]
      have h2_lt : blindExtinctionProb 2 < 1 := blindExtinctionProb_lt_one 2
      have hsub :
          squarefreeAsymptoticDensity * (1 - blindExtinctionProb 2) <
            ((6079271019 : ℝ) / 10 ^ 10) * (1 - (85950063 : ℝ) / 10 ^ 12) := by
        refine mul_lt_mul'' hρ_hi (by linarith) squarefreeAsymptoticDensity_pos.le (by linarith)
      calc (859502 : ℝ) / 10 ^ 10
        _ < (1 - ((6079271019 : ℝ) / 10 ^ 10) * (1 - (85950063 : ℝ) / 10 ^ 12)) ^ 10 := by norm_num
        _ < (1 - squarefreeAsymptoticDensity * (1 - blindExtinctionProb 2)) ^ 10 := by gcongr
    exact hp3.trans_le (blindExtinctionProb_le_blindExtinctionLimit 3)
  · have hall : ∀ k : ℕ, blindExtinctionProb k ≤ (8595025 : ℝ) / 10 ^ 11 := by
      intro k
      induction k with
      | zero =>
        rw [blindExtinctionProb_zero]
        norm_num
      | succ k ih =>
        rw [blindExtinctionProb_succ, step_eq]
        have hsub :
            ((6079271018 : ℝ) / 10 ^ 10) * (1 - (8595025 : ℝ) / 10 ^ 11) ≤
              squarefreeAsymptoticDensity * (1 - blindExtinctionProb k) := by
          exact mul_le_mul hρ_lo.le (by linarith) (by norm_num) squarefreeAsymptoticDensity_pos.le
        have hbase0 : 0 ≤ 1 - squarefreeAsymptoticDensity * (1 - blindExtinctionProb k) := by
          have hk0 : 0 ≤ blindExtinctionProb k := blindExtinctionProb_nonneg k
          have hρ0 : 0 ≤ squarefreeAsymptoticDensity := squarefreeAsymptoticDensity_pos.le
          have hρ1 : squarefreeAsymptoticDensity ≤ 1 := squarefreeAsymptoticDensity_lt_one.le
          nlinarith
        calc (1 - squarefreeAsymptoticDensity * (1 - blindExtinctionProb k)) ^ 10
          _ ≤ (1 - ((6079271018 : ℝ) / 10 ^ 10) * (1 - (8595025 : ℝ) / 10 ^ 11)) ^ 10 :=
            pow_le_pow_left₀ hbase0 (by linarith) 10
          _ ≤ (8595025 : ℝ) / 10 ^ 11 := by norm_num
    have hsup : blindExtinctionLimit ≤ (8595025 : ℝ) / 10 ^ 11 := by
      rw [blindExtinctionLimit_def]
      exact ciSup_le hall
    exact hsup.trans_lt (by norm_num)


end Papers.arxiv_2602_05095
