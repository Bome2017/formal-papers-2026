module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanjian Zhou, Taiji Suzuki, "On the
   Complexity of Finding Stationary Points of p-th Order Hölder Smooth Functions in One
   Dimension", arXiv:2610.16295 (v1), https://arxiv.org/abs/2610.16295. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16295.Defs
public import Papers.arxiv_2610_16295.Mollifier
public import Papers.arxiv_2610_16295.Normalization
public import Papers.arxiv_2610_16295.QueryProg

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.ContDiff.GlueHalfLine

/-!
# Randomized Derivative-Only Query Lower Bound

This module formalizes the randomized derivative-only query complexity lower bound under standard
Lean axioms from Section 3 and Appendix B (`lem:hard-family-properties` and
`thm:randomized-derivative-lower-bound`) of Huanjian Zhou and Taiji Suzuki, *On the Complexity of
Finding Stationary Points of $p$-th Order Hölder Smooth Functions in One Dimension*
(`arXiv:2610.16295v1`, `arxiv.tex`).

## Main declarations

- `randHardK`: Lipschitz/oscillation scaling constant `K ≥ 2` from `etaP`.
- `randHardM`: number of hidden intervals `m = ⌊(2 * K * ε)⁻¹⌋`.
- `randHardFun`: hard instance `f_j` built from `etaP`.
- `randHardHidden`: hidden stationary region `H_j = ⋃ k, (k * m + j - 1, k * m + j)`.
- `randHardFamily_properties`: regularity, initial gap `≤ 1`, Hölder bounds `≤ 1`,
  indistinguishability outside `H_j`, disjointness, and stationary-point localization and
  existence inside every component of `H_j`.
- `randomized_derivative_lower_bound_ofReal` and `randomized_derivative_lower_bound`: randomized
  query complexity lower bounds for `oracle1ToP p` and `oracle1`.

## Source correspondence

- `arxiv.tex`:
  - Section 3.1 Hard Family (lines 725–792).
  - Lemma `lem:hard-family-properties` (lines 800–820) and Appendix B.1 (lines 1897–1976).
  - Theorem `thm:randomized-derivative-lower-bound` (lines 696–714) and Appendix B.2
    (lines 1978–2068).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2610_16295

/-! ### Part 1: Periodic Polynomial Hard Family (`etaP`) -/

section HardFamily

/-- Chosen constant `K ≥ 2` bounding all derivatives `1 ≤ r ≤ p` of `etaP p` by `K / 2` and making
each derivative `(K / 2)`-Lipschitz (`exists_etaP_deriv_bound p`). -/
def randHardK (p : ℕ) : ℝ :=
  (exists_etaP_deriv_bound p).choose

/-- Definitional unfolding of `randHardK`. -/
theorem randHardK_def (p : ℕ) : randHardK p = (exists_etaP_deriv_bound p).choose := by
  unfold randHardK; rfl

/-- The constant `randHardK p` is at least `2`. -/
theorem two_le_randHardK (p : ℕ) : 2 ≤ randHardK p := by
  rw [randHardK_def]
  exact (exists_etaP_deriv_bound p).choose_spec.1

/-- Positivity of `randHardK p`. -/
theorem randHardK_pos (p : ℕ) : 0 < randHardK p :=
  lt_of_lt_of_le (by norm_num) (two_le_randHardK p)

/-- Uniform bound on `|iteratedDeriv r (etaP p) t|` for `1 ≤ r ≤ p`. -/
theorem abs_iteratedDeriv_etaP_le (p r : ℕ) (hr1 : 1 ≤ r) (hrp : r ≤ p) (t : ℝ) :
    |iteratedDeriv r (etaP p) t| ≤ randHardK p / 2 := by
  rw [randHardK_def]
  exact (exists_etaP_deriv_bound p).choose_spec.2.1 r hr1 hrp t

/-- Lipschitz bound on `iteratedDeriv r (etaP p)` for `1 ≤ r ≤ p`. -/
theorem abs_iteratedDeriv_etaP_sub_le (p r : ℕ) (hr1 : 1 ≤ r) (hrp : r ≤ p) (x y : ℝ) :
    |iteratedDeriv r (etaP p) x - iteratedDeriv r (etaP p) y| ≤ (randHardK p / 2) * |x - y| := by
  rw [randHardK_def]
  exact (exists_etaP_deriv_bound p).choose_spec.2.2 r hr1 hrp x y

/-- Number of hidden candidate intervals `m = ⌊(2 * randHardK p * ε)⁻¹⌋`. -/
def randHardM (p : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor ((2 * randHardK p * ε)⁻¹)

/-- Definitional unfolding of `randHardM`. -/
theorem randHardM_def (p : ℕ) (ε : ℝ) :
    randHardM p ε = Nat.floor ((2 * randHardK p * ε)⁻¹) := by
  unfold randHardM; rfl

/-- When `0 < ε ≤ (8 * randHardK p)⁻¹`, `m = randHardM p ε` satisfies `m ≥ 4`,
`1 / (4 * randHardK p * ε) ≤ m`, and `2 * randHardK p * ε ≤ 1 / m ≤ 1 / 4`. -/
theorem randHardM_bounds {p : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ (8 * randHardK p)⁻¹) :
    4 ≤ randHardM p ε ∧
      (4 * randHardK p * ε)⁻¹ ≤ (randHardM p ε : ℝ) ∧
      2 * randHardK p * ε ≤ (randHardM p ε : ℝ)⁻¹ ∧
      ((randHardM p ε : ℝ)⁻¹ ≤ 1 / 4) := by
  rw [randHardM_def]
  have hK : 0 < randHardK p := randHardK_pos p
  have hpos : 0 < 2 * randHardK p * ε := by positivity
  have h8 : 4 ≤ (2 * randHardK p * ε)⁻¹ := by
    have h1 : 2 * randHardK p * ε ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 2 * randHardK p)
      rwa [mul_inv_rev, ← mul_assoc,
        show (2 * randHardK p) * (randHardK p)⁻¹ = 2 by field_simp [hK.ne'],
        show (2 : ℝ) * 8⁻¹ = 1 / 4 by norm_num] at this
    rw [le_inv_comm₀ (by norm_num) hpos]
    linarith
  have hm4 : 4 ≤ Nat.floor ((2 * randHardK p * ε)⁻¹) := Nat.le_floor (by exact_mod_cast h8)
  have hm4_real : (4 : ℝ) ≤ (Nat.floor ((2 * randHardK p * ε)⁻¹) : ℝ) := by exact_mod_cast hm4
  have hfl : (2 * randHardK p * ε)⁻¹ - 1 < (Nat.floor ((2 * randHardK p * ε)⁻¹) : ℝ) :=
    Nat.sub_one_lt_floor _
  have hm_ge_half : (2 * randHardK p * ε)⁻¹ / 2 ≤ (Nat.floor ((2 * randHardK p * ε)⁻¹) : ℝ) := by
    linarith
  have h4K : (4 * randHardK p * ε)⁻¹ = (2 * randHardK p * ε)⁻¹ / 2 := by
    field_simp [hK.ne', hε0.ne']
    ring
  have hm_le : (Nat.floor ((2 * randHardK p * ε)⁻¹) : ℝ) ≤ (2 * randHardK p * ε)⁻¹ :=
    Nat.floor_le (inv_nonneg.mpr hpos.le)
  have hm_pos : (0 : ℝ) < (Nat.floor ((2 * randHardK p * ε)⁻¹) : ℝ) := by linarith
  have hdelta_lo : 2 * randHardK p * ε ≤ (Nat.floor ((2 * randHardK p * ε)⁻¹) : ℝ)⁻¹ :=
    (le_inv_comm₀ hpos hm_pos).mpr hm_le
  have hdelta_hi : (Nat.floor ((2 * randHardK p * ε)⁻¹) : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ hm_pos (by norm_num)]
    linarith
  exact ⟨hm4, h4K ▸ hm_ge_half, hdelta_lo, hdelta_hi⟩

/-- Smooth periodic sawtooth bump function: `(1 - x / m) / K` on `(-∞, 0)` and
`(1 - (x - ⌊x / m⌋ * m) / m + etaP p (x - ⌊x / m⌋ * m - (j - 1))) / K` on `[0, ∞)`. -/
def randHardFun (p m j : ℕ) (x : ℝ) : ℝ :=
  if x < 0 then
    (1 - x / (m : ℝ)) / randHardK p
  else
    let k : ℤ := Int.floor (x / (m : ℝ))
    let t : ℝ := x - (k : ℝ) * (m : ℝ)
    (1 - t / (m : ℝ) + etaP p (t - ((j : ℝ) - 1))) / randHardK p

/-- Definitional unfolding of `randHardFun`. -/
theorem randHardFun_def (p m j : ℕ) (x : ℝ) :
    randHardFun p m j x =
      if x < 0 then
        (1 - x / (m : ℝ)) / randHardK p
      else
        let k : ℤ := Int.floor (x / (m : ℝ))
        let t : ℝ := x - (k : ℝ) * (m : ℝ)
        (1 - t / (m : ℝ) + etaP p (t - ((j : ℝ) - 1))) / randHardK p := by
  unfold randHardFun; rfl

/-- Hidden stationary region `H_j = ⋃ k : ℕ, Ioo (k * m + j - 1) (k * m + j)`. -/
def randHardHidden (m j : ℕ) : Set ℝ :=
  ⋃ k : ℕ, Ioo ((k : ℝ) * (m : ℝ) + ((j : ℝ) - 1)) ((k : ℝ) * (m : ℝ) + (j : ℝ))

/-- Definitional unfolding of `randHardHidden`. -/
theorem randHardHidden_def (m j : ℕ) :
    randHardHidden m j =
      ⋃ k : ℕ, Ioo ((k : ℝ) * (m : ℝ) + ((j : ℝ) - 1)) ((k : ℝ) * (m : ℝ) + (j : ℝ)) := by
  unfold randHardHidden; rfl

@[simp, grind =]
theorem mem_randHardHidden_iff {m j : ℕ} {x : ℝ} :
    x ∈ randHardHidden m j ↔
      ∃ k : ℕ, (k : ℝ) * (m : ℝ) + ((j : ℝ) - 1) < x ∧ x < (k : ℝ) * (m : ℝ) + (j : ℝ) := by
  simp [randHardHidden_def]

/-- Formula for `randHardFun p m j` on `(-∞, 0)`. -/
theorem randHardFun_of_neg {p m j : ℕ} {x : ℝ} (hx : x < 0) :
    randHardFun p m j x = (1 - x / (m : ℝ)) / randHardK p := by
  simp [randHardFun_def, hx]

/-- On `[k * m, (k + 1) * m)` with `k : ℕ`, `randHardFun p m j` agrees with
`(1 - (x - k * m) / m + etaP p (x - k * m - (j - 1))) / randHardK p`. -/
theorem randHardFun_of_mem_Ico {p m j : ℕ} (hm : 0 < m) (k : ℕ) {x : ℝ}
    (hx1 : (k : ℝ) * m ≤ x) (hx2 : x < ((k + 1 : ℕ) : ℝ) * m) :
    randHardFun p m j x =
      (1 - (x - (k : ℝ) * m) / m + etaP p (x - (k : ℝ) * m - ((j : ℝ) - 1))) / randHardK p := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx0 : ¬ x < 0 := not_lt.mpr (le_trans (by positivity) hx1)
  have hfloor : Int.floor (x / (m : ℝ)) = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hm']
      exact_mod_cast hx1
    · rw [div_lt_iff₀ hm']
      push_cast at hx2 ⊢
      linarith
  simp only [randHardFun_def, hx0, ↓reduceIte, hfloor, Int.cast_natCast]

/-- Periodicity on `[0, ∞)`: `randHardFun p m j (x + m) = randHardFun p m j x` for `0 ≤ x` and
`0 < m`. -/
theorem randHardFun_add_period {p m j : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    randHardFun p m j (x + m) = randHardFun p m j x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hxm : ¬ x + m < 0 := by linarith
  have hx0 : ¬ x < 0 := hx.not_gt
  have hdiv : (x + m) / m = x / m + 1 := by field_simp [hm'.ne']
  have hfl : Int.floor ((x + m) / (m : ℝ)) = Int.floor (x / (m : ℝ)) + 1 := by
    rw [hdiv, Int.floor_add_one]
  simp only [randHardFun_def, hxm, hx0, ↓reduceIte, hfl, Int.cast_add, Int.cast_one]
  have hsub : x + (m : ℝ) - (↑⌊x / (m : ℝ)⌋ + 1) * (m : ℝ) = x - ↑⌊x / (m : ℝ)⌋ * (m : ℝ) := by
    ring
  rw [hsub]

/-- Base formula on `[0, m]`: for `1 ≤ j ≤ m` and `x ∈ [0, m]`,
`randHardFun p m j x = (1 - x / m + etaP p (x - (j - 1))) / randHardK p`. -/
theorem randHardFun_of_mem_Icc {p m j : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {x : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ m) :
    randHardFun p m j x = (1 - x / m + etaP p (x - ((j : ℝ) - 1))) / randHardK p := by
  rcases eq_or_lt_of_le hxm with rfl | hxlt
  · have hzero := randHardFun_add_period hm (p := p) (j := j) (x := 0) le_rfl
    rw [zero_add] at hzero
    rw [hzero]
    have h0 := randHardFun_of_mem_Ico hm 0 (p := p) (j := j) (x := 0) (by norm_num) (by simpa)
    rw [h0]
    have hjm' : (m : ℝ) - ((j : ℝ) - 1) ≥ 1 := by
      have : (j : ℝ) ≤ m := by exact_mod_cast hjm
      linarith
    have hj0' : 0 - ((j : ℝ) - 1) ≤ 0 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      linarith
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_div, div_self hm_ne,
      etaP_of_nonpos hj0', etaP_of_one_le hjm']
    ring
  · simpa using randHardFun_of_mem_Ico hm 0 (p := p) (j := j) (x := x) (by simpa using hx0)
      (by simpa using hxlt)

/-- Shifted smooth piece at offset `c`: `(1 - (x - c) / m + etaP p (x - c - (j - 1))) / K`. -/
private def randShiftPiece (p m j : ℕ) (c x : ℝ) : ℝ :=
  (1 - (x - c) / (m : ℝ) + etaP p (x - c - ((j : ℝ) - 1))) / randHardK p

private lemma contDiff_randShiftPiece (p m j : ℕ) (c : ℝ) :
    ContDiff ℝ p (randShiftPiece p m j c) := by
  have hlin : ContDiff ℝ p (fun u : ℝ ↦ 1 - (u - c) / (m : ℝ)) :=
    contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const _)
  have heta : ContDiff ℝ p (fun u : ℝ ↦ etaP p (u - c - ((j : ℝ) - 1))) :=
    (contDiff_etaP p).comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
  exact (hlin.add heta).div_const _

private lemma iteratedDeriv_randShiftPiece {p m j r : ℕ} (hr1 : 1 ≤ r)
    (hrp : r ≤ p) (c x : ℝ) :
    iteratedDeriv r (randShiftPiece p m j c) x =
      (if r = 1 then -((m : ℝ)⁻¹ / randHardK p) else 0) +
        iteratedDeriv r (etaP p) (x - c - ((j : ℝ) - 1)) / randHardK p := by
  have hlin : ContDiff ℝ r (fun u : ℝ ↦ 1 - (u - c) / (m : ℝ)) :=
    contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const _)
  have heta : ContDiff ℝ r (fun u : ℝ ↦ etaP p (u - c - ((j : ℝ) - 1))) :=
    ((contDiff_etaP p).of_le (Nat.cast_le.mpr hrp)).comp
      ((contDiff_id.sub contDiff_const).sub contDiff_const)
  have hfun : randShiftPiece p m j c =
      fun u ↦ (randHardK p)⁻¹ * ((1 - (u - c) / (m : ℝ)) + etaP p (u - c - ((j : ℝ) - 1))) := by
    ext u
    simp only [randShiftPiece]
    ring
  rw [hfun, iteratedDeriv_const_mul_field]
  change (randHardK p)⁻¹ *
      iteratedDeriv r ((fun u ↦ 1 - (u - c) / (m : ℝ)) +
        (fun u ↦ etaP p (u - c - ((j : ℝ) - 1)))) x = _
  rw [iteratedDeriv_add (hlin.contDiffAt) (heta.contDiffAt)]
  have heta_id : iteratedDeriv r (fun u : ℝ ↦ etaP p (u - c - ((j : ℝ) - 1))) x =
      iteratedDeriv r (etaP p) (x - c - ((j : ℝ) - 1)) := by
    have heq : (fun u : ℝ ↦ etaP p (u - c - ((j : ℝ) - 1))) =
        fun u ↦ etaP p (u - (c + ((j : ℝ) - 1))) := by
      ext u; ring_nf
    rw [heq, congrFun (iteratedDeriv_comp_sub_const r (etaP p) (c + ((j : ℝ) - 1))) x]
    ring_nf
  have hlin_id : iteratedDeriv r (fun u : ℝ ↦ 1 - (u - c) / (m : ℝ)) x =
      if r = 1 then -(m : ℝ)⁻¹ else 0 := by
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · simp only [iteratedDeriv_one, ↓reduceIte]
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - (u - c) / (m : ℝ)) (-(m : ℝ)⁻¹) x := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (u - c) / (m : ℝ)) (1 / (m : ℝ)) x :=
          ((hasDerivAt_id x).sub_const c).div_const (m : ℝ)
        simpa [one_div] using h1.const_sub 1
      exact hd.deriv
    · have hrne : r ≠ 1 := hr2.ne'
      simp only [hrne, ↓reduceIte]
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      rw [iteratedDeriv_succ']
      have hderiv1 : deriv (fun u : ℝ ↦ 1 - (u - c) / (m : ℝ)) = fun _ ↦ -(m : ℝ)⁻¹ := by
        ext u
        simp [one_div]
      rw [hderiv1, iteratedDeriv_const]
      simp
  rw [heta_id, hlin_id]
  split_ifs <;> ring

private lemma randShiftPiece_junction_eq {p m j : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (c : ℝ) :
    ∀ i ≤ p, iteratedDeriv i (fun v ↦ randShiftPiece p m j c (v + c)) 0 =
      iteratedDeriv i (fun v ↦ randShiftPiece p m j (c - m) (v + c)) 0 := by
  intro i hip
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [congrFun (iteratedDeriv_comp_add_const i (randShiftPiece p m j c) c) 0, zero_add]
  rw [congrFun (iteratedDeriv_comp_add_const i (randShiftPiece p m j (c - m)) c) 0, zero_add]
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · simp only [iteratedDeriv_zero, randShiftPiece]
    have h0 : c - c - ((j : ℝ) - 1) ≤ 0 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      linarith
    have h1 : 1 ≤ c - (c - (m : ℝ)) - ((j : ℝ) - 1) := by
      have : (j : ℝ) ≤ m := by exact_mod_cast hjm
      linarith
    have harg0 : c - c - ((j : ℝ) - 1) = 0 - ((j : ℝ) - 1) := by ring
    have h0' : 0 - ((j : ℝ) - 1) ≤ 0 := by linarith
    rw [sub_self, zero_div, sub_zero, etaP_of_nonpos h0', add_zero,
      show c - (c - (m : ℝ)) = (m : ℝ) by ring, div_self hm', sub_self,
      etaP_of_one_le (by linarith : 1 ≤ (m : ℝ) - ((j : ℝ) - 1)), zero_add]
  · rw [iteratedDeriv_randShiftPiece hi1 hip c c,
      iteratedDeriv_randShiftPiece hi1 hip (c - m) c]
    have hleft : iteratedDeriv i (etaP p) (c - c - ((j : ℝ) - 1)) = 0 := by
      have harg : c - c - ((j : ℝ) - 1) = -((j : ℝ) - 1) := by ring
      rw [harg]
      rcases eq_or_lt_of_le hj1 with rfl | hjlt
      · norm_num
        exact iteratedDeriv_etaP_zero hi1 hip
      · have hneg : -((j : ℝ) - 1) < 0 := by
          have : (1 : ℝ) < j := by exact_mod_cast hjlt
          linarith
        exact iteratedDeriv_etaP_of_neg hneg
    have hright : iteratedDeriv i (etaP p) (c - (c - m) - ((j : ℝ) - 1)) = 0 := by
      have harg : c - (c - (m : ℝ)) - ((j : ℝ) - 1) = (m : ℝ) - (j : ℝ) + 1 := by ring
      rw [harg]
      rcases eq_or_lt_of_le hjm with rfl | hjmlt
      · norm_num
        exact iteratedDeriv_etaP_one hi1 hip
      · have hgt : 1 < (m : ℝ) - (j : ℝ) + 1 := by
          have : (j : ℝ) < m := by exact_mod_cast hjmlt
          linarith
        exact iteratedDeriv_etaP_of_gt_one hi1 hgt
    rw [hleft, hright]

private lemma contDiffAt_randHardFun {p m j : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (x : ℝ) : ContDiffAt ℝ p (randHardFun p m j) x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hev : randHardFun p m j =ᶠ[𝓝 x] fun u ↦ (1 - u / (m : ℝ)) / randHardK p := by
      filter_upwards [Iio_mem_nhds hx0] with u hu
      exact randHardFun_of_neg hu
    have hlin : ContDiffAt ℝ p (fun u : ℝ ↦ (1 - u / (m : ℝ)) / randHardK p) x :=
      ((contDiff_const.sub (contDiff_id.div_const _)).div_const _).contDiffAt
    exact hlin.congr_of_eventuallyEq hev
  · let k : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
    have hk_nonneg : 0 ≤ Int.floor (x / (m : ℝ)) :=
      Int.floor_nonneg.mpr (div_nonneg hx0 hm'.le)
    have hk_eq : (k : ℤ) = Int.floor (x / (m : ℝ)) := Int.toNat_of_nonneg hk_nonneg
    have hkx1 : (k : ℝ) * m ≤ x := by
      have h1 : (k : ℝ) ≤ x / (m : ℝ) := by
        rw [← Int.cast_natCast, hk_eq]
        exact Int.floor_le (x / (m : ℝ))
      exact (le_div_iff₀ hm').mp h1
    have hkx2 : x < ((k + 1 : ℕ) : ℝ) * m := by
      have h1 : x / (m : ℝ) < ((k : ℝ) + 1) := by
        have hk_cast : ((k : ℝ) + 1) = ((⌊x / (m : ℝ)⌋ : ℤ) : ℝ) + 1 := by
          rw [← hk_eq]; simp
        rw [hk_cast]
        exact Int.lt_floor_add_one (x / (m : ℝ))
      push_cast
      exact (div_lt_iff₀ hm').mp h1
    rcases eq_or_lt_of_le hkx1 with hxeq | hxk_lt
    · rw [← hxeq]
      rcases k with _ | k'
      · have hev : randHardFun p m j =ᶠ[𝓝 0] randShiftPiece p m j 0 := by
          filter_upwards [Iio_mem_nhds hm'] with u hu
          rcases lt_or_ge u 0 with hu0 | hu0
          · rw [randHardFun_of_neg hu0, randShiftPiece, sub_zero]
            have harg : u - ((j : ℝ) - 1) ≤ 0 := by
              have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
              linarith
            rw [etaP_of_nonpos harg, add_zero]
          · simpa [randShiftPiece] using randHardFun_of_mem_Ico hm 0 (p := p) (j := j)
              (by simpa using hu0) (by simpa using hu)
        rw [Nat.cast_zero, zero_mul]
        exact ((contDiff_randShiftPiece p m j 0).contDiffAt).congr_of_eventuallyEq hev
      · let c : ℝ := ((k' + 1 : ℕ) : ℝ) * m
        have hlo : (k' : ℝ) * m < c := by dsimp [c]; push_cast; linarith
        have hhi : c < ((k' + 2 : ℕ) : ℝ) * m := by dsimp [c]; push_cast; linarith
        have hev : randHardFun p m j =ᶠ[𝓝 c]
            fun u ↦ if 0 ≤ u - c then randShiftPiece p m j c u
              else randShiftPiece p m j (c - m) u := by
          filter_upwards [Ioo_mem_nhds hlo hhi] with u hu
          by_cases huc : 0 ≤ u - c
          · have hcu : c ≤ u := sub_nonneg.mp huc
            simp only [huc, ↓reduceIte, randShiftPiece]
            exact randHardFun_of_mem_Ico hm (k' + 1) hcu (by exact_mod_cast hu.2)
          · have huc' : u < c := by linarith
            simp only [huc, ↓reduceIte]
            rw [randHardFun_of_mem_Ico hm k' hu.1.le (by simpa [c] using huc')]
            have hcm : c - (m : ℝ) = (k' : ℝ) * m := by dsimp [c]; push_cast; ring
            rw [hcm, randShiftPiece]
        have hglue_v : ContDiff ℝ p (fun v ↦ if 0 ≤ v then randShiftPiece p m j c (v + c)
            else randShiftPiece p m j (c - m) (v + c)) := by
          refine ContDiff.if_nonneg
            ((contDiff_randShiftPiece p m j c).comp (contDiff_id.add contDiff_const))
            ((contDiff_randShiftPiece p m j (c - m)).comp (contDiff_id.add contDiff_const)) ?_
          exact randShiftPiece_junction_eq hm hj1 hjm c
        have hglue_u : ContDiff ℝ p (fun u ↦ if 0 ≤ u - c then randShiftPiece p m j c u
            else randShiftPiece p m j (c - m) u) := by
          have heq_u : (fun u ↦ if 0 ≤ u - c then randShiftPiece p m j c u
              else randShiftPiece p m j (c - m) u) =
              (fun v ↦ if 0 ≤ v then randShiftPiece p m j c (v + c)
                else randShiftPiece p m j (c - m) (v + c)) ∘ (fun u ↦ u - c) := by
            ext u
            simp only [Function.comp_apply, sub_add_cancel]
          rw [heq_u]
          exact hglue_v.comp (contDiff_id.sub contDiff_const)
        exact (hglue_u.contDiffAt).congr_of_eventuallyEq hev
    · have hev : randHardFun p m j =ᶠ[𝓝 x] randShiftPiece p m j ((k : ℝ) * m) := by
        filter_upwards [Ioo_mem_nhds hxk_lt hkx2] with u hu
        simpa [randShiftPiece] using randHardFun_of_mem_Ico hm k hu.1.le hu.2
      exact ((contDiff_randShiftPiece p m j ((k : ℝ) * m)).contDiffAt).congr_of_eventuallyEq hev

/-- Property (1) regularity: for `0 < m` and `1 ≤ j ≤ m`, `randHardFun p m j` is `C^p` on `ℝ`. -/
theorem contDiff_randHardFun {p m j : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ContDiff ℝ p (randHardFun p m j) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_randHardFun hm hj1 hjm x

/-- Exact formula for `iteratedDeriv r (randHardFun p m j) x` for `1 ≤ r ≤ p`. -/
theorem iteratedDeriv_randHardFun {p m j r : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (hr1 : 1 ≤ r) (hrp : r ≤ p) (x : ℝ) :
    iteratedDeriv r (randHardFun p m j) x =
      (if r = 1 then -((m : ℝ)⁻¹ / randHardK p) else 0) +
        if 0 ≤ x then
          let k : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
          iteratedDeriv r (etaP p) (x - (k : ℝ) * m - ((j : ℝ) - 1)) / randHardK p
        else 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hcont : Continuous (iteratedDeriv r (randHardFun p m j)) :=
    (contDiff_randHardFun hm hj1 hjm).continuous_iteratedDeriv r (Nat.cast_le.mpr hrp)
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hxnon : ¬ 0 ≤ x := hx0.not_ge
    simp only [hxnon, ↓reduceIte, add_zero]
    have hev : randHardFun p m j =ᶠ[𝓝 x] fun u ↦ (1 - u / (m : ℝ)) / randHardK p := by
      filter_upwards [Iio_mem_nhds hx0] with u hu
      exact randHardFun_of_neg hu
    rw [hev.iteratedDeriv_eq r]
    have hfun : (fun u : ℝ ↦ (1 - u / (m : ℝ)) / randHardK p) =
        fun u ↦ (randHardK p)⁻¹ * (1 - u / (m : ℝ)) := by
      ext u; ring
    rw [hfun, iteratedDeriv_const_mul_field]
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · simp only [iteratedDeriv_one, ↓reduceIte]
      have hd : HasDerivAt (fun u : ℝ ↦ 1 - u / (m : ℝ)) (-(m : ℝ)⁻¹) x := by
        simpa [one_div] using ((hasDerivAt_id x).div_const (m : ℝ)).const_sub 1
      rw [hd.deriv]
      ring
    · have hrne : r ≠ 1 := hr2.ne'
      simp only [hrne, ↓reduceIte]
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      rw [iteratedDeriv_succ']
      have hderiv1 : deriv (fun u : ℝ ↦ 1 - u / (m : ℝ)) = fun _ ↦ -(m : ℝ)⁻¹ := by
        ext u
        simp [one_div]
      rw [hderiv1, iteratedDeriv_const]
      simp
  · simp only [hx0, ↓reduceIte]
    let k : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
    have hk_nonneg : 0 ≤ Int.floor (x / (m : ℝ)) :=
      Int.floor_nonneg.mpr (div_nonneg hx0 hm'.le)
    have hk_eq : (k : ℤ) = Int.floor (x / (m : ℝ)) := Int.toNat_of_nonneg hk_nonneg
    have hkx1 : (k : ℝ) * m ≤ x := by
      have h1 : (k : ℝ) ≤ x / (m : ℝ) := by
        rw [← Int.cast_natCast, hk_eq]
        exact Int.floor_le (x / (m : ℝ))
      exact (le_div_iff₀ hm').mp h1
    have hkx2 : x < ((k + 1 : ℕ) : ℝ) * m := by
      have h1 : x / (m : ℝ) < ((k : ℝ) + 1) := by
        have hk_cast : ((k : ℝ) + 1) = ((⌊x / (m : ℝ)⌋ : ℤ) : ℝ) + 1 := by
          rw [← hk_eq]; simp
        rw [hk_cast]
        exact Int.lt_floor_add_one (x / (m : ℝ))
      push_cast
      exact (div_lt_iff₀ hm').mp h1
    have hright :
        ∀ u ∈ Ioo ((k : ℝ) * m) (((k + 1 : ℕ) : ℝ) * m),
          iteratedDeriv r (randHardFun p m j) u =
            (if r = 1 then -((m : ℝ)⁻¹ / randHardK p) else 0) +
              iteratedDeriv r (etaP p) (u - (k : ℝ) * m - ((j : ℝ) - 1)) / randHardK p := by
      intro u hu
      have hev : randHardFun p m j =ᶠ[𝓝 u] randShiftPiece p m j ((k : ℝ) * m) := by
        filter_upwards [Ioo_mem_nhds hu.1 hu.2] with w hw
        simpa [randShiftPiece] using randHardFun_of_mem_Ico hm k hw.1.le hw.2
      rw [hev.iteratedDeriv_eq r]
      exact iteratedDeriv_randShiftPiece hr1 hrp ((k : ℝ) * m) u
    have hcontR : Continuous (fun u : ℝ ↦
        (if r = 1 then -((m : ℝ)⁻¹ / randHardK p) else 0) +
          iteratedDeriv r (etaP p) (u - (k : ℝ) * m - ((j : ℝ) - 1)) / randHardK p) := by
      refine continuous_const.add (Continuous.div_const ?_ _)
      exact ((contDiff_etaP p).continuous_iteratedDeriv r (Nat.cast_le.mpr hrp)).comp
        (continuous_id.sub continuous_const |>.sub continuous_const)
    rcases eq_or_lt_of_le hkx1 with hxeq | hxk_lt
    · have hlt : (k : ℝ) * m < ((k + 1 : ℕ) : ℝ) * m := by push_cast; linarith
      have hmem_cl : x ∈ closure (Ioo ((k : ℝ) * m) (((k + 1 : ℕ) : ℝ) * m)) := by
        rw [← hxeq, closure_Ioo hlt.ne]
        exact left_mem_Icc.mpr hlt.le
      have : (𝓝[Ioo ((k : ℝ) * m) (((k + 1 : ℕ) : ℝ) * m)] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
      refine tendsto_nhds_unique (l := 𝓝[Ioo ((k : ℝ) * m) (((k + 1 : ℕ) : ℝ) * m)] x)
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      exact (hcontR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_mem_nhdsWithin.mono fun u hu ↦ (hright u hu).symm)
    · exact hright x ⟨hxk_lt, hkx2⟩

/-- Pointwise evaluation outside `randHardHidden m j`: for `1 ≤ r ≤ p` and
`x ∉ randHardHidden m j`,
`iteratedDeriv r (randHardFun p m j) x = if r = 1 then -((m : ℝ)⁻¹ / randHardK p) else 0`. -/
theorem iteratedDeriv_randHardFun_of_not_mem_hidden {p m j r : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (hr1 : 1 ≤ r) (hrp : r ≤ p) {x : ℝ} (hx : x ∉ randHardHidden m j) :
    iteratedDeriv r (randHardFun p m j) x =
      if r = 1 then -((m : ℝ)⁻¹ / randHardK p) else 0 := by
  rw [iteratedDeriv_randHardFun hm hj1 hjm hr1 hrp x]
  have hzero : (if 0 ≤ x then
      let k : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
      iteratedDeriv r (etaP p) (x - (k : ℝ) * m - ((j : ℝ) - 1)) / randHardK p
    else 0) = 0 := by
    split_ifs
    · set k : ℕ := Int.toNat (Int.floor (x / (m : ℝ)))
      have hnot : x - (k : ℝ) * m - ((j : ℝ) - 1) ∉ Ioo (0 : ℝ) 1 := by
        intro hmem
        apply hx
        rw [mem_randHardHidden_iff]
        refine ⟨k, by linarith [hmem.1], by linarith [hmem.2]⟩
      have heta0 : iteratedDeriv r (etaP p) (x - (k : ℝ) * m - ((j : ℝ) - 1)) = 0 := by
        simp only [mem_Ioo, not_and_or, not_lt] at hnot
        rcases hnot with hle | hge
        · rcases lt_or_eq_of_le hle with hlt | heq
          · exact iteratedDeriv_etaP_of_neg hlt
          · rw [heq]; exact iteratedDeriv_etaP_zero hr1 hrp
        · rcases lt_or_eq_of_le hge with hlt | heq
          · exact iteratedDeriv_etaP_of_gt_one hr1 hlt
          · rw [← heq]; exact iteratedDeriv_etaP_one hr1 hrp
      change iteratedDeriv r (etaP p) (x - (k : ℝ) * m - ((j : ℝ) - 1)) / randHardK p = 0
      rw [heta0, zero_div]
    · rfl
  rw [hzero, add_zero]

/-- On all of `ℝ`, `iteratedDeriv r (randHardFun p m j) x - (if r = 1 then -(m⁻¹ / K) else 0)` has
absolute value at most `1 / 2` for `1 ≤ r ≤ p`. -/
theorem abs_iteratedDeriv_randHardFun_sub_shift_le {p m j r : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (hr1 : 1 ≤ r) (hrp : r ≤ p) (x : ℝ) :
    |iteratedDeriv r (randHardFun p m j) x -
        (if r = 1 then -((m : ℝ)⁻¹ / randHardK p) else 0)| ≤ 1 / 2 := by
  rw [iteratedDeriv_randHardFun hm hj1 hjm hr1 hrp x, add_sub_cancel_left]
  split_ifs with hx0
  · rw [abs_div, abs_of_pos (randHardK_pos p)]
    exact (div_le_div_of_nonneg_right (abs_iteratedDeriv_etaP_le p r hr1 hrp _)
      (randHardK_pos p).le).trans (le_of_eq (by
      have hK : randHardK p ≠ 0 := (randHardK_pos p).ne'
      field_simp [hK]))
  · simp

private lemma piecewise_lipschitz_periods {m : ℕ} (hm : 0 < m) {g : ℝ → ℝ} {L : ℝ}
    (hneg : ∀ x y : ℝ, x ≤ 0 → y ≤ 0 → |g x - g y| ≤ L * |x - y|)
    (hper : ∀ k : ℕ, ∀ x y : ℝ, (k : ℝ) * m ≤ x → x ≤ ((k + 1 : ℕ) : ℝ) * m →
      (k : ℝ) * m ≤ y → y ≤ ((k + 1 : ℕ) : ℝ) * m → |g x - g y| ≤ L * |x - y|) :
    ∀ x y : ℝ, |g x - g y| ≤ L * |x - y| := by
  have hle : ∀ x y : ℝ, x ≤ y → |g x - g y| ≤ L * (y - x) := by
    suffices hnonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |g a - g b| ≤ L * (b - a) by
      intro x y hxy
      rcases le_or_gt x 0 with hx0 | hx0
      · rcases le_or_gt y 0 with hy0 | hy0
        · simpa [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] using hneg x y hx0 hy0
        · have h1 := hneg x 0 hx0 le_rfl
          have h2 := hnonneg 0 y le_rfl hy0.le
          rw [sub_zero, abs_of_nonpos hx0] at h1
          have htri : |g x - g y| ≤ |g x - g 0| + |g 0 - g y| := abs_sub_le _ _ _
          linarith
      · exact hnonneg x y hx0.le hxy
    intro a b ha hab
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hnat : ∀ N : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ (N : ℝ) * m →
        |g a - g b| ≤ L * (b - a) := by
      intro N
      induction N with
      | zero =>
        intro a b ha hab hb0
        simp only [Nat.cast_zero, zero_mul] at hb0
        have ha0 : a = 0 := le_antisymm (hab.trans hb0) ha
        have hb0' : b = 0 := le_antisymm hb0 (ha.trans hab)
        subst ha0; subst hb0'
        simp
      | succ N ih =>
        intro a b ha hab hbN
        by_cases haN : (N : ℝ) * m ≤ a
        · have hbd := hper N a b haN (hab.trans hbN) (haN.trans hab) hbN
          rwa [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] at hbd
        · push Not at haN
          rcases le_or_gt b ((N : ℝ) * m) with hbN' | hbN'
          · exact ih a b ha hab hbN'
          · have h1 := ih a ((N : ℝ) * m) ha haN.le le_rfl
            have h2 := hper N ((N : ℝ) * m) b le_rfl (by push_cast; linarith) hbN'.le hbN
            have h2' : |g ((N : ℝ) * m) - g b| ≤ L * (b - (N : ℝ) * m) := by
              rwa [abs_of_nonpos (sub_nonpos.mpr hbN'.le), neg_sub] at h2
            have htri : |g a - g b| ≤ |g a - g ((N : ℝ) * m)| + |g ((N : ℝ) * m) - g b| :=
              abs_sub_le _ _ _
            linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (b / (m : ℝ))
    have hbN : b ≤ (N : ℝ) * m := ((div_lt_iff₀ hm').mp hN).le
    exact hnat N a b ha hab hbN
  intro x y
  rcases le_total x y with hxy | hyx
  · simpa [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] using hle x y hxy
  · rw [abs_sub_comm (g x) (g y), abs_sub_comm x y]
    simpa [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub] using hle y x hyx

private lemma abs_iteratedDeriv_randHardFun_sub_le {p m j r : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (hr1 : 1 ≤ r) (hrp : r ≤ p) (x y : ℝ) :
    |iteratedDeriv r (randHardFun p m j) x - iteratedDeriv r (randHardFun p m j) y| ≤
      (1 / 2 : ℝ) * |x - y| := by
  let g : ℝ → ℝ := fun t ↦
    iteratedDeriv r (randHardFun p m j) t - (if r = 1 then -((m : ℝ)⁻¹ / randHardK p) else 0)
  have hdiff : |g x - g y| = |iteratedDeriv r (randHardFun p m j) x -
      iteratedDeriv r (randHardFun p m j) y| := by
    simp only [g, sub_sub_sub_cancel_right]
  rw [← hdiff]
  refine piecewise_lipschitz_periods hm ?_ ?_ x y
  · intro u v hu hv
    have hnonneg_endpoint : ∀ z : ℝ, z ≤ 0 → g z = 0 := fun z hz ↦ by
      have hnot : z ∉ randHardHidden m j := by
        simp only [mem_randHardHidden_iff, not_exists, not_and]
        intro k hk
        have : (0 : ℝ) ≤ (k : ℝ) * m + ((j : ℝ) - 1) := by
          have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
          positivity
        linarith
      dsimp [g]
      rw [iteratedDeriv_randHardFun_of_not_mem_hidden hm hj1 hjm hr1 hrp hnot, sub_self]
    rw [hnonneg_endpoint u hu, hnonneg_endpoint v hv, sub_self, abs_zero]
    positivity
  · intro k u v hu1 hu2 hv1 hv2
    have hK : 0 < randHardK p := randHardK_pos p
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hg_Icc : ∀ z : ℝ, (k : ℝ) * m ≤ z → z ≤ ((k + 1 : ℕ) : ℝ) * m →
        g z = iteratedDeriv r (etaP p) (z - (k : ℝ) * m - ((j : ℝ) - 1)) / randHardK p := by
      intro z hz1 hz2
      rcases eq_or_lt_of_le hz2 with rfl | hzlt
      · have hnot : (((k + 1 : ℕ) : ℝ) * m) ∉ randHardHidden m j := by
          simp only [mem_randHardHidden_iff, not_exists, not_and]
          intro k' hk1 hk2
          by_cases hklt : k' ≤ k
          · have h1 : (k' : ℝ) * m + j ≤ (k : ℝ) * m + m := by
              have : (k' : ℝ) * m ≤ (k : ℝ) * m :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hklt) hm'.le
              have : (j : ℝ) ≤ m := by exact_mod_cast hjm
              linarith
            push_cast at hk2
            linarith
          · have hkge : k + 1 ≤ k' := by omega
            have h1 : ((k + 1 : ℕ) : ℝ) * m ≤ (k' : ℝ) * m :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hkge) hm'.le
            have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
            linarith
        dsimp [g]
        rw [iteratedDeriv_randHardFun_of_not_mem_hidden hm hj1 hjm hr1 hrp hnot, sub_self]
        have harg : (((k + 1 : ℕ) : ℝ) * m - (k : ℝ) * m - ((j : ℝ) - 1)) =
            (m : ℝ) - (j : ℝ) + 1 := by
          push_cast; ring
        rw [harg]
        rcases eq_or_lt_of_le hjm with rfl | hjmlt
        · norm_num
          rw [iteratedDeriv_etaP_one hr1 hrp, zero_div]
        · have hgt : 1 < (m : ℝ) - (j : ℝ) + 1 := by
            have : (j : ℝ) < m := by exact_mod_cast hjmlt
            linarith
          rw [iteratedDeriv_etaP_of_gt_one hr1 hgt, zero_div]
      · have hz0 : 0 ≤ z := le_trans (by positivity) hz1
        have hkfl : Int.toNat (Int.floor (z / (m : ℝ))) = k := by
          have hfl : Int.floor (z / (m : ℝ)) = (k : ℤ) := by
            rw [Int.floor_eq_iff]
            refine ⟨(le_div_iff₀ hm').mpr (by exact_mod_cast hz1), ?_⟩
            rw [div_lt_iff₀ hm']
            push_cast at hzlt ⊢
            linarith
          rw [hfl]
          rfl
        dsimp [g]
        rw [iteratedDeriv_randHardFun hm hj1 hjm hr1 hrp z, add_sub_cancel_left]
        simp only [hz0, ↓reduceIte, hkfl]
    rw [hg_Icc u hu1 hu2, hg_Icc v hv1 hv2, ← sub_div, abs_div, abs_of_pos hK]
    have heta := abs_iteratedDeriv_etaP_sub_le p r hr1 hrp
      (u - (k : ℝ) * m - ((j : ℝ) - 1)) (v - (k : ℝ) * m - ((j : ℝ) - 1))
    have hdiff_eq :
        |(u - (k : ℝ) * m - ((j : ℝ) - 1)) - (v - (k : ℝ) * m - ((j : ℝ) - 1))| = |u - v| := by
      congr 1; ring
    rw [hdiff_eq] at heta
    calc |iteratedDeriv r (etaP p) (u - (k : ℝ) * m - ((j : ℝ) - 1)) -
            iteratedDeriv r (etaP p) (v - (k : ℝ) * m - ((j : ℝ) - 1))| / randHardK p
        ≤ ((randHardK p / 2) * |u - v|) / randHardK p :=
          div_le_div_of_nonneg_right heta hK.le
      _ = (1 / 2 : ℝ) * |u - v| := by
          field_simp [hK.ne']

/-- Nonnegativity of `randHardFun p m j` on all of `ℝ` when `0 < m` and `1 ≤ j ≤ m`. -/
theorem randHardFun_nonneg {p m j : ℕ} (hm : 0 < m) (x : ℝ) :
    0 ≤ randHardFun p m j x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hK : 0 < randHardK p := randHardK_pos p
  rcases lt_or_ge x 0 with hx0 | hx0
  · rw [randHardFun_of_neg hx0]
    refine div_nonneg ?_ hK.le
    have : x / (m : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0.le hm'.le
    linarith
  · simp only [randHardFun_def, hx0.not_gt, ↓reduceIte]
    set k : ℤ := Int.floor (x / (m : ℝ))
    set t : ℝ := x - (k : ℝ) * (m : ℝ)
    have ht_lt : t < (m : ℝ) := by
      have h1 : x / (m : ℝ) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 : x < ((k : ℝ) + 1) * m := (div_lt_iff₀ hm').mp h1
      dsimp only [t]
      linarith
    have h1tm : 0 ≤ 1 - t / (m : ℝ) := by
      have : t / (m : ℝ) ≤ 1 := (div_le_one hm').mpr ht_lt.le
      linarith
    exact div_nonneg (add_nonneg h1tm (etaP_nonneg p _)) hK.le

/-- Value of `randHardFun p m j 0`: equals `1 / randHardK p` when `0 < m` and `1 ≤ j ≤ m`. -/
@[simp]
theorem randHardFun_zero {p m j : ℕ} (hm : 0 < m) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    randHardFun p m j 0 = 1 / randHardK p := by
  rw [randHardFun_of_mem_Icc hm hj1 hjm le_rfl (by positivity), zero_div, sub_zero, zero_sub]
  have hneg : -((j : ℝ) - 1) ≤ 0 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    linarith
  rw [etaP_of_nonpos hneg, add_zero]

/-- Disjointness of hidden regions `randHardHidden m i` and `randHardHidden m j` for
`1 ≤ i ≠ j ≤ m`. -/
theorem randHardHidden_disjoint {m i j : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) (hij : i ≠ j) :
    Disjoint (randHardHidden m i) (randHardHidden m j) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [mem_randHardHidden_iff] at hxi hxj
  obtain ⟨ki, hki1, hki2⟩ := hxi
  obtain ⟨kj, hkj1, hkj2⟩ := hxj
  have hlt1 : ((ki * m + i - 1 : ℕ) : ℝ) < ((kj * m + j : ℕ) : ℝ) := by
    push_cast [show 1 ≤ ki * m + i by omega]
    linarith
  have hlt2 : ((kj * m + j - 1 : ℕ) : ℝ) < ((ki * m + i : ℕ) : ℝ) := by
    push_cast [show 1 ≤ kj * m + j by omega]
    linarith
  have hnat1 : ki * m + i - 1 < kj * m + j := by exact_mod_cast hlt1
  have hnat2 : kj * m + j - 1 < ki * m + i := by exact_mod_cast hlt2
  have heq : ki * m + i = kj * m + j := by omega
  have hmod : (ki * m + i) % m = (kj * m + j) % m := congrArg (· % m) heq
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right] at hmod
  by_cases him_eq : i = m
  · have hj_lt : j < m := lt_of_le_of_ne hjm (him_eq ▸ hij.symm)
    rw [him_eq, Nat.mod_self, Nat.mod_eq_of_lt hj_lt] at hmod
    omega
  · have hi_lt : i < m := lt_of_le_of_ne him him_eq
    by_cases hjm_eq : j = m
    · rw [hjm_eq, Nat.mod_eq_of_lt hi_lt, Nat.mod_self] at hmod
      omega
    · have hj_lt : j < m := lt_of_le_of_ne hjm hjm_eq
      rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod
      exact hij hmod

private lemma exists_deriv_randHardFun_eq_zero_in_component {p m j : ℕ} (hp : 1 ≤ p)
    (hm0 : 0 < m) (hdelta_hi : (m : ℝ)⁻¹ ≤ 1 / 4) (hj1 : 1 ≤ j) (hjm : j ≤ m) (k : ℕ) :
    ∃ x ∈ Ioo ((k : ℝ) * m + ((j : ℝ) - 1)) ((k : ℝ) * m + j),
      deriv (randHardFun p m j) x = 0 := by
  let K : ℝ := randHardK p
  have hK : 0 < K := randHardK_pos p
  let a : ℝ := (k : ℝ) * m + ((j : ℝ) - 1)
  let b : ℝ := (k : ℝ) * m + (j : ℝ)
  have hab : a < b := by dsimp [a, b]; linarith
  have ha_not : a ∉ randHardHidden m j := by
    simp only [mem_randHardHidden_iff, not_exists, not_and]
    intro k' hk1 hk2
    have hk_ne : k ≠ k' := by
      rintro rfl
      dsimp [a] at hk1
      linarith
    by_cases hlt : k < k'
    · have hle : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hlt
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
      have : b ≤ (k' : ℝ) * m := by
        dsimp [b]
        have : (j : ℝ) ≤ m := by exact_mod_cast hjm
        nlinarith
      have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      dsimp [a] at hk1
      linarith
    · have hgt : k' < k := lt_of_le_of_ne (not_lt.mp hlt) hk_ne.symm
      have hle : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hgt
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
      have : (k' : ℝ) * m + j ≤ (k : ℝ) * m := by
        have : (j : ℝ) ≤ m := by exact_mod_cast hjm
        nlinarith
      have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      dsimp [a] at hk2
      linarith
  have hda : deriv (randHardFun p m j) a = -((m : ℝ)⁻¹ / K) := by
    have := iteratedDeriv_randHardFun_of_not_mem_hidden (p := p) hm0 hj1 hjm le_rfl hp ha_not
    simpa only [iteratedDeriv_one, ↓reduceIte] using this
  have hcd1 : ContDiff ℝ 1 (randHardFun p m j) :=
    (contDiff_randHardFun hm0 hj1 hjm).of_le (by exact_mod_cast hp)
  have hcont_deriv : Continuous (deriv (randHardFun p m j)) :=
    hcd1.continuous_deriv le_rfl
  have hdiff_on : ∀ t ∈ Icc a b, DifferentiableAt ℝ (randHardFun p m j) t := fun t _ ↦
    hcd1.differentiable one_ne_zero t
  have hfa : randHardFun p m j a = (1 - ((j : ℝ) - 1) / m) / K := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    have ha1 : (k : ℝ) * m ≤ a := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      dsimp [a]; linarith
    have ha2 : a < ((k + 1 : ℕ) : ℝ) * m := by
      have : (j : ℝ) ≤ m := by exact_mod_cast hjm
      dsimp [a]; push_cast; linarith
    rw [randHardFun_of_mem_Ico hm0 k ha1 ha2]
    have harith : a - (k : ℝ) * m = (j : ℝ) - 1 := by dsimp [a]; ring
    rw [harith, sub_self, etaP_zero, add_zero]
  have hfb : randHardFun p m j b = (1 - (j : ℝ) / m + 1) / K := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    have hb1 : (k : ℝ) * m ≤ b := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      dsimp [b]; linarith
    by_cases hjm_eq : j = m
    · rw [hjm_eq]
      have hkm : b = ((k : ℝ) * m) + m := by dsimp [b]; rw [hjm_eq]
      have h0 := randHardFun_add_period hm0 (p := p) (j := m) (x := (k : ℝ) * m) (by positivity)
      rw [← hkm] at h0
      rw [h0]
      have hstart := randHardFun_of_mem_Ico hm0 k (p := p) (j := m) (x := (k : ℝ) * m) le_rfl
        (by push_cast; linarith)
      rw [hstart]
      have hneg : (k : ℝ) * m - (k : ℝ) * m - ((m : ℝ) - 1) ≤ 0 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        linarith
      rw [etaP_of_nonpos hneg, sub_self, zero_div, sub_zero, add_zero, div_self hm'.ne']
      ring
    · have hj_lt : j < m := lt_of_le_of_ne hjm hjm_eq
      have hb2 : b < ((k + 1 : ℕ) : ℝ) * m := by
        have : (j : ℝ) < m := by exact_mod_cast hj_lt
        dsimp [b]; push_cast; linarith
      rw [randHardFun_of_mem_Ico hm0 k hb1 hb2]
      have harith : b - (k : ℝ) * m = (j : ℝ) := by dsimp [b]; ring
      rw [harith, sub_sub_self, etaP_one]
  have hdiff_val : 0 < randHardFun p m j b - randHardFun p m j a := by
    rw [hfb, hfa]
    have hpos : 0 < (1 - (m : ℝ)⁻¹) / K := by
      refine div_pos ?_ hK
      linarith
    calc 0 < (1 - (m : ℝ)⁻¹) / K := hpos
      _ = (1 - (j : ℝ) / m + 1) / K - (1 - ((j : ℝ) - 1) / m) / K := by
          ring
  obtain ⟨c, hca, hcb⟩ :=
    exists_hasDerivAt_eq_slope (randHardFun p m j) (deriv (randHardFun p m j))
      hab hcd1.continuous.continuousOn
      (fun t ht ↦ (hdiff_on t ⟨ht.1.le, ht.2.le⟩).hasDerivAt)
  have hdc_pos : 0 < deriv (randHardFun p m j) c := by
    rw [hcb]
    exact div_pos hdiff_val (sub_pos.mpr hab)
  have hda_neg : deriv (randHardFun p m j) a < 0 := by
    rw [hda]
    have : 0 < (m : ℝ)⁻¹ / K := div_pos (inv_pos.mpr (Nat.cast_pos.mpr hm0)) hK
    linarith
  have hmem0 : (0 : ℝ) ∈ Icc (deriv (randHardFun p m j) a) (deriv (randHardFun p m j) c) :=
    ⟨hda_neg.le, hdc_pos.le⟩
  obtain ⟨x, hxIcc, hdx⟩ := intermediate_value_Icc hca.1.le hcont_deriv.continuousOn hmem0
  refine ⟨x, ⟨?_, ?_⟩, hdx⟩
  · rcases eq_or_lt_of_le hxIcc.1 with rfl | hlt
    · linarith
    · exact hlt
  · exact hxIcc.2.trans_lt hca.2

/-- Structural properties of the polynomial-step hard family `{randHardFun p m j}_{1 ≤ j ≤ m}`
for `1 ≤ p`, `ℐ ⊆ {1, ..., p}`, `β r ∈ (0, 1]` on `ℐ`, `0 < ε ≤ (8 * randHardK p)⁻¹`, and
`m = randHardM p ε`:
1. `4 ≤ m`, `(4 * randHardK p * ε)⁻¹ ≤ m`, and `2 * randHardK p * ε ≤ 1 / m ≤ 1 / 4`.
2. Regularity and initial gap: `randHardFun p m j ∈ MemHolderSmoothClass p ℐ β (fun _ ↦ 1) 1`.
3. Indistinguishability: outside `randHardHidden m j`, `oracle1ToP p` returns the constant vector
   `-(m * K)⁻¹` at coordinate `0` (`r = 1`) and `0` at coordinates `≥ 1` (`2 ≤ r ≤ p`), with
   `2 * ε ≤ (m * K)⁻¹`.
4. Localization and existence of stationary points: `randHardHidden m i` are pairwise disjoint,
   every `ε`-stationary point of `randHardFun p m j` lies in `randHardHidden m j`, and every
   connected component `(k * m + j - 1, k * m + j)` (`k : ℕ`) contains a point with zero
   derivative. -/
theorem randHardFamily_properties {p : ℕ} (hp : 1 ≤ p) {ℐ : Finset ℕ}
    (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ (8 * randHardK p)⁻¹) :
    let m := randHardM p ε
    let K := randHardK p
    4 ≤ m ∧ (4 * K * ε)⁻¹ ≤ (m : ℝ) ∧ 2 * K * ε ≤ (m : ℝ)⁻¹ ∧ (m : ℝ)⁻¹ ≤ 1 / 4 ∧
      (∀ j, 1 ≤ j → j ≤ m →
        MemHolderSmoothClass p ℐ β (fun _ ↦ 1) 1 (randHardFun p m j)) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ x, x ∉ randHardHidden m j →
        oracle1ToP p (randHardFun p m j) x =
          (fun i : Fin p ↦ if i.1 = 0 then -((m : ℝ)⁻¹ / K) else 0) ∧
        2 * ε ≤ (m : ℝ)⁻¹ / K) ∧
      (∀ i j, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → i ≠ j →
        Disjoint (randHardHidden m i) (randHardHidden m j)) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ x, IsEpsStationary ε (randHardFun p m j) x →
        x ∈ randHardHidden m j) ∧
      (∀ j, 1 ≤ j → j ≤ m → ∀ k : ℕ,
        ∃ x ∈ Ioo ((k : ℝ) * m + ((j : ℝ) - 1)) ((k : ℝ) * m + j),
          deriv (randHardFun p m j) x = 0) := by
  intro m K
  obtain ⟨hm4, hm_low, hdelta_lo, hdelta_hi⟩ := randHardM_bounds hε0 hε
  have hm0 : 0 < m := lt_of_lt_of_le (by omega) hm4
  have hK : 0 < K := randHardK_pos p
  have hK2 : 2 ≤ K := two_le_randHardK p
  have hderiv_lb : 2 * ε ≤ (m : ℝ)⁻¹ / K := by
    calc 2 * ε = (2 * K * ε) / K := by field_simp [hK.ne']
      _ ≤ (m : ℝ)⁻¹ / K := div_le_div_of_nonneg_right hdelta_lo hK.le
  refine ⟨hm4, hm_low, hdelta_lo, hdelta_hi, ?_, ?_, ?_, ?_,
    fun j hj1 hjm k ↦ exists_deriv_randHardFun_eq_zero_in_component hp hm0 hdelta_hi hj1 hjm k⟩
  · intro j hj1 hjm
    refine memHolderSmoothClass_of_forall_sub_le (contDiff_randHardFun hm0 hj1 hjm) ?_ ?_
    · intro r hr x y
      obtain ⟨hr1, hrp⟩ := hℐ r hr
      obtain ⟨hβ0, hβ1⟩ := hβ r hr
      have hosc : |iteratedDeriv r (randHardFun p m j) x -
          iteratedDeriv r (randHardFun p m j) y| ≤ 1 := by
        let s : ℝ := if r = 1 then -((m : ℝ)⁻¹ / K) else 0
        have hx := abs_iteratedDeriv_randHardFun_sub_shift_le hm0 hj1 hjm hr1 hrp x
        have hy := abs_iteratedDeriv_randHardFun_sub_shift_le hm0 hj1 hjm hr1 hrp y
        have htri : |iteratedDeriv r (randHardFun p m j) x -
            iteratedDeriv r (randHardFun p m j) y| ≤
            |iteratedDeriv r (randHardFun p m j) x - s| +
              |iteratedDeriv r (randHardFun p m j) y - s| := by
          calc |iteratedDeriv r (randHardFun p m j) x - iteratedDeriv r (randHardFun p m j) y|
              ≤ |iteratedDeriv r (randHardFun p m j) x - s| +
                  |s - iteratedDeriv r (randHardFun p m j) y| := abs_sub_le _ _ _
            _ = |iteratedDeriv r (randHardFun p m j) x - s| +
                  |iteratedDeriv r (randHardFun p m j) y - s| := by rw [abs_sub_comm s]
        dsimp only [s] at htri
        linarith
      have hlip : |iteratedDeriv r (randHardFun p m j) x -
          iteratedDeriv r (randHardFun p m j) y| ≤ (1 / 2 : ℝ) * |x - y| :=
        abs_iteratedDeriv_randHardFun_sub_le hm0 hj1 hjm hr1 hrp x y
      rw [one_mul]
      by_cases hxy : |x - y| ≤ 1
      · have hrpow : |x - y| ≤ |x - y| ^ β r := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) hxy hβ0.le hβ1
        have hhalf : (1 / 2 : ℝ) * |x - y| ≤ |x - y| := by
          linarith [abs_nonneg (x - y)]
        exact hlip.trans (hhalf.trans hrpow)
      · have hge : 1 ≤ |x - y| := le_of_not_ge hxy
        have hrpow : 1 ≤ |x - y| ^ β r := Real.one_le_rpow hge hβ0.le
        exact hosc.trans hrpow
    · intro x
      have hx_nonneg : 0 ≤ randHardFun p m j x := randHardFun_nonneg hm0 x
      rw [randHardFun_zero hm0 hj1 hjm]
      have h1K : 1 / K ≤ 1 := by
        rw [div_le_one hK]
        linarith
      linarith
  · intro j hj1 hjm x hx
    refine ⟨?_, hderiv_lb⟩
    ext i
    simp only [oracle1ToP_apply]
    have hi1 : 1 ≤ i.1 + 1 := by omega
    have hip : i.1 + 1 ≤ p := Nat.succ_le_of_lt i.isLt
    rw [iteratedDeriv_randHardFun_of_not_mem_hidden hm0 hj1 hjm hi1 hip hx]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte]; rfl
    · simp [hi0]
  · intro i j hi1 him hj1 hjm hij
    exact randHardHidden_disjoint hi1 him hj1 hjm hij
  · intro j hj1 hjm x hstat
    by_contra hnot
    have hval := iteratedDeriv_randHardFun_of_not_mem_hidden (p := p) hm0 hj1 hjm
      (r := 1) le_rfl hp hnot
    simp only [iteratedDeriv_one, ↓reduceIte] at hval
    rw [isEpsStationary_iff, hval, abs_neg, abs_of_pos (div_pos (inv_pos.mpr
      (Nat.cast_pos.mpr hm0)) hK)] at hstat
    linarith

end HardFamily

/-! ### Part 2: Randomized Derivative-Only Lower Bound -/

section LowerBound

/-- Rescaled hard instance `F_j(x) := Δ * f_j(x / b)`. -/
private def randScaledFun (p m j : ℕ) (Δ b x : ℝ) : ℝ :=
  Δ * randHardFun p m j (x / b)

private lemma randScaledFun_eq_rescaleFun (p m j : ℕ) (Δ b : ℝ) :
    randScaledFun p m j Δ b = rescaleFun b⁻¹ Δ⁻¹ (randHardFun p m j) := by
  ext x
  simp [randScaledFun, rescaleFun_apply, div_eq_inv_mul, mul_comm b⁻¹ x]

/-- Rescaled hidden region `b • H_j = {x | x / b ∈ H_j}`. -/
private def randScaledHidden (m j : ℕ) (b : ℝ) : Set ℝ :=
  {x : ℝ | x / b ∈ randHardHidden m j}

private lemma randScaledHidden_disjoint {m i j : ℕ} (b : ℝ)
    (hi1 : 1 ≤ i) (him : i ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m) (hij : i ≠ j) :
    Disjoint (randScaledHidden m i b) (randScaledHidden m j b) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact (Set.disjoint_left.mp (randHardHidden_disjoint hi1 him hj1 hjm hij)) hxi hxj

private lemma randScaledFun_properties {p m : ℕ} (hp : 1 ≤ p) {ℐ : Finset ℕ}
    (hℐ : ∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) {β L : ℕ → ℝ} (hβ : ∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1)
    (hL : ∀ r ∈ ℐ, 0 < L r) {Δ S ε : ℝ} (hΔ : 0 < Δ) (hSpos : 0 < S)
    (hSle : ∀ r ∈ ℐ, S ≤ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r))
    (hmem : ∀ j, 1 ≤ j → j ≤ m → MemHolderSmoothClass p ℐ β (fun _ ↦ 1) 1 (randHardFun p m j))
    (hindist : ∀ j, 1 ≤ j → j ≤ m → ∀ x, x ∉ randHardHidden m j →
      oracle1ToP p (randHardFun p m j) x =
        (fun i : Fin p ↦ if i.1 = 0 then -((m : ℝ)⁻¹ / randHardK p) else 0) ∧
      2 * (ε / S) ≤ (m : ℝ)⁻¹ / randHardK p)
    (hloc : ∀ j, 1 ≤ j → j ≤ m → ∀ x, IsEpsStationary (ε / S) (randHardFun p m j) x →
      x ∈ randHardHidden m j) :
    let b := Δ / S
    let v : Fin p → ℝ := fun i ↦ if i.1 = 0 then -((m : ℝ)⁻¹ * S / randHardK p) else 0
    (∀ j, 1 ≤ j → j ≤ m → MemHolderSmoothClass p ℐ β L Δ (randScaledFun p m j Δ b)) ∧
    (∀ j, 1 ≤ j → j ≤ m → ∀ x, x ∉ randScaledHidden m j b →
      oracle1ToP p (randScaledFun p m j Δ b) x = v) ∧
    (∀ j, 1 ≤ j → j ≤ m → ∀ x,
      IsEpsStationary ε (randScaledFun p m j Δ b) x → x ∈ randScaledHidden m j b) := by
  intro b v
  have hbpos : 0 < b := div_pos hΔ hSpos
  refine ⟨?_, ?_, ?_⟩
  · intro j hj1 hjm
    rw [randScaledFun_eq_rescaleFun]
    rw [← memHolderSmoothClass_rescaleFun_iff (fun r hr ↦ (hℐ r hr).2) hbpos hΔ]
    rw [rescaleFun_inv' hbpos.ne' hΔ.ne']
    refine (hmem j hj1 hjm).mono_L fun r hr ↦ ?_
    have hνpos : 0 < nu β r := by
      have h1 := (hℐ r hr).1
      have h2 := (hβ r hr).1
      have : (1 : ℝ) ≤ r := by exact_mod_cast h1
      rw [nu_def]; linarith
    have hratio_ge : 1 ≤ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r) / S :=
      (one_le_div hSpos).mpr (hSle r hr)
    have hpow_ge : 1 ≤ (L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r) / S) ^ nu β r :=
      Real.one_le_rpow hratio_ge hνpos.le
    have hid : rescaleLipschitz b Δ β L r =
        (L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r) / S) ^ nu β r := by
      have hnum_nn : 0 ≤ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r) :=
        mul_nonneg (Real.rpow_nonneg (hL r hr).le _) (Real.rpow_nonneg hΔ.le _)
      rw [Real.div_rpow hnum_nn hSpos.le,
        Real.mul_rpow (Real.rpow_nonneg (hL r hr).le _) (Real.rpow_nonneg hΔ.le _),
        ← Real.rpow_mul (hL r hr).le, ← Real.rpow_mul hΔ.le,
        one_div_mul_cancel hνpos.ne', div_mul_cancel₀ _ hνpos.ne', Real.rpow_one]
      rw [rescaleLipschitz_apply, ← nu_def, Real.div_rpow hΔ.le hSpos.le,
        Real.rpow_sub hΔ, Real.rpow_one]
      have hΔν : Δ ^ nu β r ≠ 0 := (Real.rpow_pos_of_pos hΔ _).ne'
      have hSν : S ^ nu β r ≠ 0 := (Real.rpow_pos_of_pos hSpos _).ne'
      field_simp [hΔ.ne', hΔν, hSν]
    rwa [hid]
  · intro j hj1 hjm x hx
    have hnot : x / b ∉ randHardHidden m j := hx
    have hcd : ContDiff ℝ p (randHardFun p m j) := (hmem j hj1 hjm).contDiff
    have hid : oracle1ToP p (randScaledFun p m j Δ b) x =
        fun i ↦ (Δ / b ^ (i.1 + 1)) * oracle1ToP p (randHardFun p m j) (x / b) i := by
      ext i
      rw [randScaledFun_eq_rescaleFun]
      have hiter := iteratedDeriv_rescaleFun_of_contDiff (Nat.succ_le_of_lt i.isLt) b⁻¹ Δ⁻¹ hcd x
      simp only [oracle1ToP_apply] at hiter ⊢
      rw [hiter, inv_pow, div_eq_inv_mul, div_eq_inv_mul, mul_comm b⁻¹ x]
      field_simp [hbpos.ne', hΔ.ne']
    rw [hid, (hindist j hj1 hjm (x / b) hnot).1]
    ext i
    dsimp only [v]
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, zero_add, pow_one]
      have hSb : Δ / b = S := by dsimp [b]; field_simp [hSpos.ne', hΔ.ne']
      change (Δ / b) * (-((m : ℝ)⁻¹ / randHardK p)) = -((m : ℝ)⁻¹ * S / randHardK p)
      rw [hSb]
      ring
    · simp [hi0]
  · intro j hj1 hjm x hstat
    have hcd1 : ContDiff ℝ 1 (randHardFun p m j) :=
      (hmem j hj1 hjm).contDiff.of_le (Nat.cast_le.mpr hp)
    rw [randScaledFun_eq_rescaleFun] at hstat
    have hderiv_eq : deriv (rescaleFun b⁻¹ Δ⁻¹ (randHardFun p m j)) x =
        S * deriv (randHardFun p m j) (x / b) := by
      have hid := iteratedDeriv_rescaleFun_of_contDiff (p := 1) le_rfl b⁻¹ Δ⁻¹ hcd1 x
      simp only [iteratedDeriv_one, pow_one] at hid
      rw [hid, show b⁻¹ / Δ⁻¹ = S by dsimp [b]; field_simp [hSpos.ne', hΔ.ne'],
        div_eq_inv_mul, mul_comm b⁻¹ x]
    rw [isEpsStationary_iff, hderiv_eq, abs_mul, abs_of_pos hSpos] at hstat
    have hstat' : IsEpsStationary (ε / S) (randHardFun p m j) (x / b) := by
      rw [isEpsStationary_iff]
      exact (lt_div_iff₀ hSpos).mpr (by rwa [mul_comm])
    exact hloc j hj1 hjm (x / b) hstat'

private lemma card_randScaled_success_le_succ {p m N : ℕ} (hNm : N < m)
    {Δ b ε : ℝ} {v : Fin p → ℝ} (B : QueryAlgorithm (Fin p → ℝ))
    (hF_indist : ∀ j, 1 ≤ j → j ≤ m → ∀ x, x ∉ randScaledHidden m j b →
      oracle1ToP p (randScaledFun p m j Δ b) x = v)
    (hF_loc : ∀ j, 1 ≤ j → j ≤ m → ∀ x,
      IsEpsStationary ε (randScaledFun p m j Δ b) x → x ∈ randScaledHidden m j b)
    (hhalt : ∀ j, 1 ≤ j → j ≤ m →
      (execAux B (oracle1ToP p (randScaledFun p m j Δ b)) N []).isSome)
    (S_hit : Finset ℕ) (hS_sub : S_hit ⊆ Finset.Icc 1 m)
    (hS_ok : ∀ j ∈ S_hit, ∃ x,
      execAux B (oracle1ToP p (randScaledFun p m j Δ b)) N [] = some x ∧
        IsEpsStationary ε (randScaledFun p m j Δ b) x) :
    (S_hit.card : ℝ) ≤ (N : ℝ) + 1 := by
  classical
  let oConst : ℝ → (Fin p → ℝ) := fun _ ↦ v
  let qs : List ℝ := queriesAux B oConst N []
  have hqs_len : qs.length ≤ N := queriesAux_length_le B oConst N []
  let Q : Finset ℕ := (Finset.Icc 1 m).filter
    fun j ↦ ∃ q ∈ qs, q ∈ randScaledHidden m j b
  have hQ_card : Q.card ≤ N := by
    have hQ_sub : ∀ j ∈ Q, ∃ q ∈ qs.toFinset, q ∈ randScaledHidden m j b := by
      intro j hj
      obtain ⟨q, hqm, hqh⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨q, List.mem_toFinset.mpr hqm, hqh⟩
    choose qf hqf_mem hqf_hid using fun j (hj : j ∈ Q) ↦ hQ_sub j hj
    have hinj : ∀ j₁ (hj₁ : j₁ ∈ Q) j₂ (hj₂ : j₂ ∈ Q),
        qf j₁ hj₁ = qf j₂ hj₂ → j₁ = j₂ := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have hj₁' := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₁).1
      have hj₂' := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₂).1
      have hdisj' := randScaledHidden_disjoint b hj₁'.1 hj₁'.2 hj₂'.1 hj₂'.2 hne
      exact (Set.disjoint_left.mp hdisj') (hqf_hid j₁ hj₁) (heq ▸ hqf_hid j₂ hj₂)
    have hle_toFinset : Q.card ≤ qs.toFinset.card := by
      refine Finset.card_le_card_of_injOn
        (fun j ↦ if hj : j ∈ Q then qf j hj else 0) ?_ ?_
      · intro j hj
        have hjQ : j ∈ Q := Finset.mem_coe.mp hj
        dsimp only
        split_ifs
        exact Finset.mem_coe.mpr (hqf_mem j hjQ)
      · intro j₁ hj₁ j₂ hj₂ heq
        have hj₁Q : j₁ ∈ Q := Finset.mem_coe.mp hj₁
        have hj₂Q : j₂ ∈ Q := Finset.mem_coe.mp hj₂
        dsimp only at heq
        split_ifs at heq
        exact hinj j₁ hj₁Q j₂ hj₂Q heq
    exact hle_toFinset.trans ((List.toFinset_card_le qs).trans hqs_len)
  have hdiff_ne : (Finset.Icc 1 m \ Q).Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hEmp
    have hcard := (Finset.card_le_card hEmp).trans hQ_card
    rw [Nat.card_Icc] at hcard
    omega
  obtain ⟨j₀, hj₀⟩ := hdiff_ne
  have hj₀Icc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj₀).1
  have hj₀nQ := (Finset.mem_sdiff.mp hj₀).2
  have hagree₀ : Set.EqOn oConst (oracle1ToP p (randScaledFun p m j₀ Δ b)) {q | q ∈ qs} := by
    intro q hq
    have hqnot : q ∉ randScaledHidden m j₀ b := by
      intro hqmem
      apply hj₀nQ
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hj₀Icc, q, hq, hqmem⟩
    exact (hF_indist j₀ hj₀Icc.1 hj₀Icc.2 q hqnot).symm
  have hexec₀ : execAux B oConst N [] =
      execAux B (oracle1ToP p (randScaledFun p m j₀ Δ b)) N [] :=
    execAux_eq_of_eqOn B hagree₀
  obtain ⟨xBar, hxBar⟩ := Option.isSome_iff_exists.mp (hhalt j₀ hj₀Icc.1 hj₀Icc.2)
  rw [← hexec₀] at hxBar
  have hexec_eq : ∀ j ∈ Finset.Icc 1 m \ Q,
      execAux B (oracle1ToP p (randScaledFun p m j Δ b)) N [] = some xBar := by
    intro j hj
    have hjIcc := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1
    have hjnQ := (Finset.mem_sdiff.mp hj).2
    have hagree : Set.EqOn oConst (oracle1ToP p (randScaledFun p m j Δ b)) {q | q ∈ qs} := by
      intro q hq
      have hqnot : q ∉ randScaledHidden m j b := by
        intro hqmem
        apply hjnQ
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hjIcc, q, hq, hqmem⟩
      exact (hF_indist j hjIcc.1 hjIcc.2 q hqnot).symm
    rw [← execAux_eq_of_eqOn B hagree, hxBar]
  let R : Finset ℕ := (Finset.Icc 1 m \ Q).filter fun j ↦ xBar ∈ randScaledHidden m j b
  have hR_card : R.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    by_contra hne
    have hj₁' := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj₁).1).1
    have hj₂' := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj₂).1).1
    have hdisj' := randScaledHidden_disjoint b hj₁'.1 hj₁'.2 hj₂'.1 hj₂'.2 hne
    exact (Set.disjoint_left.mp hdisj') (Finset.mem_filter.mp hj₁).2
      (Finset.mem_filter.mp hj₂).2
  have hsub : S_hit ⊆ Q ∪ R := by
    intro j hj
    have hjIcc := hS_sub hj
    obtain ⟨x, hx, hstat⟩ := hS_ok j hj
    by_cases hjQ : j ∈ Q
    · exact Finset.mem_union_left R hjQ
    · refine Finset.mem_union_right Q
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hjIcc, hjQ⟩, ?_⟩)
      have heq := hexec_eq j (Finset.mem_sdiff.mpr ⟨hjIcc, hjQ⟩)
      rw [heq, Option.some.injEq] at hx
      subst hx
      have hj' := Finset.mem_Icc.mp hjIcc
      exact hF_loc j hj'.1 hj'.2 xBar hstat
  have hcard_le : S_hit.card ≤ N + 1 := by
    calc S_hit.card ≤ (Q ∪ R).card := Finset.card_le_card hsub
      _ ≤ Q.card + R.card := Finset.card_union_le Q R
      _ ≤ N + 1 := Nat.add_le_add hQ_card hR_card
  exact_mod_cast hcard_le

private lemma toReal_or_eq_top_of_ofReal_le {b : ℝ} {k : ℕ∞}
    (h : ENNReal.ofReal b ≤ (k : ENNReal)) :
    b ≤ (k : ENNReal).toReal ∨ k = ⊤ := by
  cases k with
  | top => exact Or.inr rfl
  | coe n =>
    left
    rw [ofReal_le_coe_enat_iff] at h
    have hn : b ≤ (n : ℝ) := h n rfl
    have hcast : (((n : ℕ∞) : ENNReal)).toReal = (n : ℝ) := by simp
    rwa [hcast]

/-- Extended-real (`ℝ≥0∞`) randomized derivative-only query complexity lower bound: for `1 ≤ p`,
there exists a constant `c > 0` depending only on `p` such that for every nonempty
`ℐ ⊆ {1, ..., p}`, exponents `β r ∈ (0, 1]` and positive constants `L r > 0` on `ℐ`, `Δ > 0`,
and `0 < ε ≤ c * min_{r ∈ ℐ} L_r^{1/ν_r} Δ^{(ν_r-1)/ν_r}`, both
`randQueryComplexity p ℐ β L Δ ε (oracle1ToP p)` and `randQueryComplexity p ℐ β L Δ ε oracle1`
are at least `ENNReal.ofReal (c * (min_{r ∈ ℐ} L_r^{1/ν_r} Δ^{(ν_r-1)/ν_r}) * ε⁻¹)`. -/
theorem randomized_derivative_lower_bound_ofReal (p : ℕ) (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty), (∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) →
      ∀ {β L : ℕ → ℝ}, (∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) → (∀ r ∈ ℐ, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ →
      0 < ε →
      ε ≤ c * ℐ.inf' hℐne
        (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      ENNReal.ofReal (c * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹) ≤
        (randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal) ∧
      ENNReal.ofReal (c * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹) ≤
        (randQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal) := by
  let K : ℝ := randHardK p
  have hK : 0 < K := randHardK_pos p
  refine ⟨(16 * K)⁻¹, by positivity, ?_⟩
  intro ℐ hℐne hℐ β L hβ hL Δ ε hΔ hε0 hε_ub
  let S : ℝ := ℐ.inf' hℐne (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r))
  have hSpos : 0 < S := by
    refine (Finset.lt_inf'_iff hℐne).mpr fun r hr ↦ ?_
    exact mul_pos (Real.rpow_pos_of_pos (hL r hr) _) (Real.rpow_pos_of_pos hΔ _)
  have hSle : ∀ r ∈ ℐ, S ≤ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r) := fun r hr ↦
    Finset.inf'_le (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) hr
  let b : ℝ := Δ / S
  let epsHat : ℝ := ε / S
  have hepsHat0 : 0 < epsHat := div_pos hε0 hSpos
  have hepsHat_ub : epsHat ≤ (8 * K)⁻¹ := by
    have h1 : epsHat ≤ (16 * K)⁻¹ := (div_le_iff₀ hSpos).mpr hε_ub
    have h2 : (16 * K)⁻¹ ≤ (8 * K)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
    exact h1.trans h2
  let m : ℕ := randHardM p epsHat
  obtain ⟨hm4, hm_low, _, _, hmem, hindist, _, hloc, _⟩ :=
    randHardFamily_properties hp hℐ hβ hepsHat0 hepsHat_ub
  obtain ⟨hF_mem, hF_indist, hF_loc⟩ :=
    randScaledFun_properties hp hℐ hβ hL hΔ hSpos hSle hmem hindist hloc
  have hmain : ENNReal.ofReal ((16 * K)⁻¹ * S * ε⁻¹) ≤
      (randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal) := by
    refine ofReal_le_randQueryComplexity_of_forall fun N A hA ↦ ?_
    have hN_ge : (m : ℝ) / 2 - 1 ≤ (N : ℝ) := by
      by_cases hNm : m ≤ N
      · have hm' : (m : ℝ) ≤ N := by exact_mod_cast hNm
        linarith
      · push Not at hNm
        classical
        have hseed : ∀ ω : A.Seed,
            ({j ∈ Finset.Icc 1 m | ∃ x,
              execAux (A.run ω) (oracle1ToP p (randScaledFun p m j Δ b)) N [] = some x ∧
                IsEpsStationary ε (randScaledFun p m j Δ b) x}.card : ℝ) ≤
              (N : ℝ) + 1 := fun ω ↦
          card_randScaled_success_le_succ hNm (A.run ω) hF_indist hF_loc
            (fun j hj1 hjm ↦ hA.1 (randScaledFun p m j Δ b) (hF_mem j hj1 hjm) ω)
            _ (Finset.filter_subset _ _) (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
        have hprob_j : ∀ j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ≤
            A.prob.real {ω : A.Seed | ∃ x, execAux (A.run ω)
              (oracle1ToP p (randScaledFun p m j Δ b)) N [] = some x ∧
              IsEpsStationary ε (randScaledFun p m j Δ b) x} := fun j hj ↦ by
          have hj' := Finset.mem_Icc.mp hj
          exact (hA.2 (randScaledFun p m j Δ b) (hF_mem j hj'.1 hj'.2)).2
        have hmeas_j : ∀ j ∈ Finset.Icc 1 m, MeasurableSet
            {ω : A.Seed | ∃ x, execAux (A.run ω)
              (oracle1ToP p (randScaledFun p m j Δ b)) N [] = some x ∧
              IsEpsStationary ε (randScaledFun p m j Δ b) x} := fun j hj ↦ by
          have hj' := Finset.mem_Icc.mp hj
          exact (hA.2 (randScaledFun p m j Δ b) (hF_mem j hj'.1 hj'.2)).1
        let ind : ℕ → A.Seed → ℝ := fun j ω ↦
          ({ω : A.Seed | ∃ x, execAux (A.run ω)
            (oracle1ToP p (randScaledFun p m j Δ b)) N [] = some x ∧
            IsEpsStationary ε (randScaledFun p m j Δ b) x}).indicator (fun _ ↦ (1 : ℝ)) ω
        have hind_int : ∀ j ∈ Finset.Icc 1 m, Integrable (ind j) A.prob := fun j hj ↦
          (integrable_const (1 : ℝ)).indicator (hmeas_j j hj)
        have hsum_int_eq :
            ∑ j ∈ Finset.Icc 1 m, A.prob.real {ω : A.Seed | ∃ x, execAux (A.run ω)
              (oracle1ToP p (randScaledFun p m j Δ b)) N [] = some x ∧
              IsEpsStationary ε (randScaledFun p m j Δ b) x} =
            ∫ ω, (∑ j ∈ Finset.Icc 1 m, ind j ω) ∂A.prob := by
          rw [integral_finsetSum _ hind_int]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [integral_indicator (hmeas_j j hj), setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def]
        have hpt_le : ∀ ω, (∑ j ∈ Finset.Icc 1 m, ind j ω) ≤ (N : ℝ) + 1 := fun ω ↦ by
          have heq_sum : ∑ j ∈ Finset.Icc 1 m, ind j ω =
              ({j ∈ Finset.Icc 1 m | ∃ x, execAux (A.run ω)
                (oracle1ToP p (randScaledFun p m j Δ b)) N [] = some x ∧
                IsEpsStationary ε (randScaledFun p m j Δ b) x}.card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp only [ind]
            rw [Set.indicator_apply]
            by_cases h1 : ∃ x, execAux (A.run ω)
                (oracle1ToP p (randScaledFun p m j Δ b)) N [] = some x ∧
                IsEpsStationary ε (randScaledFun p m j Δ b) x
            · simp only [Set.mem_ofPred_eq, h1, ↓reduceIte, Nat.cast_one]
            · simp only [Set.mem_ofPred_eq, h1, ↓reduceIte, Nat.cast_zero]
          rw [heq_sum]
          exact hseed ω
        have hint_sum_le :
            ∫ ω, (∑ j ∈ Finset.Icc 1 m, ind j ω) ∂A.prob ≤ (N : ℝ) + 1 := by
          calc ∫ ω, (∑ j ∈ Finset.Icc 1 m, ind j ω) ∂A.prob
              ≤ ∫ _ : A.Seed, ((N : ℝ) + 1) ∂A.prob :=
                integral_mono (integrable_finsetSum _ hind_int) (integrable_const _) hpt_le
            _ = (N : ℝ) + 1 := by simp
        have hsum_lo : (m : ℝ) / 2 ≤
            ∑ j ∈ Finset.Icc 1 m, A.prob.real {ω : A.Seed | ∃ x, execAux (A.run ω)
              (oracle1ToP p (randScaledFun p m j Δ b)) N [] = some x ∧
              IsEpsStationary ε (randScaledFun p m j Δ b) x} := by
          calc (m : ℝ) / 2 = ∑ _j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) := by
                simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
                ring
            _ ≤ _ := Finset.sum_le_sum hprob_j
        linarith
    have hm_real : (4 : ℝ) ≤ m := by exact_mod_cast hm4
    have hm_div : (m : ℝ) / 4 ≤ (m : ℝ) / 2 - 1 := by linarith
    have hstep1 : (16 * K * epsHat)⁻¹ ≤ (m : ℝ) / 4 := by
      rw [show (16 * K * epsHat)⁻¹ = (4 * K * epsHat)⁻¹ / 4 by
        field_simp [hK.ne', hepsHat0.ne']; ring]
      exact div_le_div_of_nonneg_right hm_low (by norm_num)
    have hstep2 : (16 * K)⁻¹ * S * ε⁻¹ = (16 * K * epsHat)⁻¹ := by
      dsimp [epsHat]
      field_simp [hK.ne', hSpos.ne', hε0.ne']
    linarith
  refine ⟨hmain, hmain.trans ?_⟩
  have hle_orac : randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) ≤
      randQueryComplexity p ℐ β L Δ ε oracle1 := by
    refine randQueryComplexity_le_of_factor (fun v : Fin p → ℝ ↦ v ⟨0, hp⟩) fun f _ ↦ ?_
    ext x
    simp [oracle1_apply, oracle1ToP_apply]
  exact_mod_cast hle_orac

/-- Randomized derivative-only query complexity lower bound: for `1 ≤ p`, there exists a constant
`c > 0` depending only on `p` such that for every nonempty `ℐ ⊆ {1, ..., p}`, exponents
`β r ∈ (0, 1]` and positive constants `L r > 0` on `ℐ`, `Δ > 0`, and
`0 < ε ≤ c * min_{r ∈ ℐ} L_r^{1/ν_r} Δ^{(ν_r-1)/ν_r}`, both
`randQueryComplexity p ℐ β L Δ ε (oracle1ToP p)` and `randQueryComplexity p ℐ β L Δ ε oracle1`
are either infinite or have real value at least `c * (min_{r ∈ ℐ} ...) * ε⁻¹`. -/
theorem randomized_derivative_lower_bound (p : ℕ) (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ℐ : Finset ℕ} (hℐne : ℐ.Nonempty), (∀ r ∈ ℐ, 1 ≤ r ∧ r ≤ p) →
      ∀ {β L : ℕ → ℝ}, (∀ r ∈ ℐ, 0 < β r ∧ β r ≤ 1) → (∀ r ∈ ℐ, 0 < L r) →
      ∀ {Δ ε : ℝ}, 0 < Δ →
      0 < ε →
      ε ≤ c * ℐ.inf' hℐne
        (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) →
      (c * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹ ≤
          (randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) : ENNReal).toReal ∨
        randQueryComplexity p ℐ β L Δ ε (oracle1ToP p) = ⊤) ∧
      (c * ℐ.inf' hℐne
          (fun r ↦ L r ^ (1 / nu β r) * Δ ^ ((nu β r - 1) / nu β r)) * ε⁻¹ ≤
          (randQueryComplexity p ℐ β L Δ ε oracle1 : ENNReal).toReal ∨
        randQueryComplexity p ℐ β L Δ ε oracle1 = ⊤) := by
  obtain ⟨c, hc, hbound⟩ := randomized_derivative_lower_bound_ofReal p hp
  refine ⟨c, hc, ?_⟩
  intro ℐ hℐne hℐ β L hβ hL Δ ε hΔ hε0 hε_ub
  obtain ⟨h1p, h1⟩ := hbound hℐne hℐ hβ hL hΔ hε0 hε_ub
  exact ⟨toReal_or_eq_top_of_ofReal_le h1p, toReal_or_eq_top_of_ofReal_le h1⟩

end LowerBound

end Papers.arxiv_2610_16295
