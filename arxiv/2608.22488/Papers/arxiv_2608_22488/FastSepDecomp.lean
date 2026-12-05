module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Probability.JohnsonLindenstrauss
public import Papers.arxiv_2608_22488.ChanClosePairs
public import Papers.arxiv_2608_22488.ExpSepDecomp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Density
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Separating Decomposition in $\ell_2^d$ (Sections 1 & 3, Theorem 1.4)

Unconditional formalization of Theorem 1.4 (`thm:fast-sep-decom`, `main.tex:511-516`, `1070-1222`)
under standard Lean axioms, combining Gram–Schmidt reduction, Johnson–Lindenstrauss sign
projections (`CslibFrontier.Probability.JohnsonLindenstrauss`), coordinate-block decomposition via
Theorem 3.1 (`ExpSepDecomp`), diameter verification, and Chan (1998) close-pairs verification.

## Main definitions

- `fastSepJLDim`, `fastSepBlockSize`, `fastSepNumBlocks`, `fastSepMaxBalls`: explicit parameters
  for JL projection, coordinate blocking, and periodic ball carving.
- `fastSepMeasure`, `blockPartition`, `fastSepDecomAlg`: product probability space and Las Vegas
  separating-decomposition algorithm.

## Main results

- `thm_fast_sep_decom`: Theorem 1.4 (`thm:fast-sep-decom`, `main.tex:511-516`), proving that
  `fastSepDecomAlg` is a Las Vegas $(O(\sqrt{\rho^{-1} \log n \log\log n}), \Delta)$-separating
  decomposition succeeding with probability $\ge 1 - 1/n$ in deterministic real-RAM time
  $\tilde{O}(n^{1+\rho} + d^2 n)$.
-/

public section

namespace Papers.arxiv_2608_22488

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Parameters and Las Vegas algorithm for Theorem 1.4 -/

/-- JL target dimension $k = \max(1, \lceil 171 \ln n \rceil) = O(\log n)$ achieving factor-2
distance preservation with probability $\ge 1 - n^{-10}$. -/
noncomputable def fastSepJLDim (n : ℕ) : ℕ :=
  max 1 (Nat.ceil (171 * Real.log n))

/-- Coordinate block size $b = \max(1, \lfloor \rho \ln n / \ln(2 + 172 \ln n) \rfloor)$. -/
noncomputable def fastSepBlockSize (n : ℕ) (ρ : ℝ) : ℕ :=
  max 1 (Nat.floor (ρ * Real.log n / Real.log (2 + 172 * Real.log n)))

/-- Number of coordinate blocks $t = \lceil k / b \rceil$. -/
noncomputable def fastSepNumBlocks (n : ℕ) (ρ : ℝ) : ℕ :=
  (fastSepJLDim n + fastSepBlockSize n ρ - 1) / fastSepBlockSize n ρ

/-- Uniform upper bound $U_{\max} = \lceil (2\sqrt{b})^b \cdot (6 \ln n) \rceil$ on the number of
periodic balls required per coordinate block. -/
noncomputable def fastSepMaxBalls (n : ℕ) (ρ : ℝ) : ℕ :=
  let b := fastSepBlockSize n ρ
  Nat.ceil ((2 * Real.sqrt b) ^ b * (6 * Real.log n))

theorem fastSepJLDim_pos (n : ℕ) : 0 < fastSepJLDim n := by
  unfold fastSepJLDim; omega

theorem fastSepBlockSize_pos (n : ℕ) (ρ : ℝ) : 0 < fastSepBlockSize n ρ := by
  unfold fastSepBlockSize; omega

theorem fastSepNumBlocks_pos (n : ℕ) (ρ : ℝ) : 0 < fastSepNumBlocks n ρ := by
  unfold fastSepNumBlocks
  have hk := fastSepJLDim_pos n
  have hb := fastSepBlockSize_pos n ρ
  exact Nat.div_pos (by omega) hb

theorem fastSepJLDim_le_mul (n : ℕ) (ρ : ℝ) :
    fastSepJLDim n ≤ fastSepNumBlocks n ρ * fastSepBlockSize n ρ := by
  unfold fastSepNumBlocks
  have hb := fastSepBlockSize_pos n ρ
  have h := Nat.div_add_mod (fastSepJLDim n + fastSepBlockSize n ρ - 1) (fastSepBlockSize n ρ)
  have hmod : (fastSepJLDim n + fastSepBlockSize n ρ - 1) % fastSepBlockSize n ρ <
      fastSepBlockSize n ρ := Nat.mod_lt _ hb
  rw [mul_comm] at h
  omega

/-- Product probability space for `fastSepDecomAlg`: independent JL sign matrix in
$\{0,1\}^{k \times d'}$ and $t$ independent blocks of $U_{\max}$ periodic Euclidean ball centers. -/
noncomputable def fastSepMeasure (d n : ℕ) (Δ ρ : ℝ) :
    Measure ((Fin (fastSepJLDim n) → Fin (min d n) → Bool) ×
      (Fin (fastSepNumBlocks n ρ) → Fin (fastSepMaxBalls n ρ) →
        Fin (fastSepBlockSize n ρ) → ℝ)) :=
  let d' := min d n
  let k := fastSepJLDim n
  let b := fastSepBlockSize n ρ
  let t := fastSepNumBlocks n ρ
  let Umax := fastSepMaxBalls n ρ
  let Δblock := Δ / (4 * Real.sqrt t)
  (uniformFinMeasure (Fin k → Fin d' → Bool)).prod
    (Measure.pi (fun _ : Fin t => torusPiMeasure b Umax (2 * Δblock)))

/-- Single coordinate-block Las Vegas partition induced on $X$ by a JL matrix `M` and torus sample
`ω_j`. -/
noncomputable def blockPartition {d : ℕ} (X : Finset (L2 d)) (Δ ρ : ℝ)
    (M : Fin (fastSepJLDim X.card) → Fin (min d X.card) → Bool)
    (j : Fin (fastSepNumBlocks X.card ρ))
    (ωj : Fin (fastSepMaxBalls X.card ρ) → Fin (fastSepBlockSize X.card ρ) → ℝ) :
    Option (MetricPartition ↥(X : Set (L2 d))) := by
  classical
  let k := fastSepJLDim X.card
  let b := fastSepBlockSize X.card ρ
  let t := fastSepNumBlocks X.card ρ
  let Umax := fastSepMaxBalls X.card ρ
  let Δblock := Δ / (4 * Real.sqrt t)
  let proj : ↥(X : Set (L2 d)) → L2 b := fun x =>
    extractBlock k b t j (Cslib.Probability.signProjection M (gramSchmidtReduce X x))
  let Yj : Finset (L2 b) := Finset.univ.image proj
  exact
    if _hYj : 2 ≤ Yj.card then
      let cj : ℝ := 5 * (Real.log X.card / Real.log Yj.card)
      let Uj := expSepNumBalls b Yj.card cj
      if hle : Uj ≤ Umax then
        let ω_pref : Fin Uj → Fin b → ℝ := fun l => ωj (Fin.castLE hle l)
        ((expSepDecomAlg Yj Δblock cj ω_pref).val).map (fun P =>
          P.comap (fun x : ↥(X : Set (L2 d)) =>
            ⟨proj x, Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩⟩))
      else none
    else
      some (MetricPartition.ofFun (fun _ : ↥(X : Set (L2 d)) => ()))

/-- Las Vegas fast separating-decomposition algorithm for Theorem 1.4 (`thm:fast-sep-decom`,
`main.tex:511-516`, `1070-1222`), pairing the `Option (MetricPartition)` output with its worst-case
real-RAM operation count. -/
noncomputable def fastSepDecomAlg {d : ℕ} (X : Finset (L2 d)) (Δ ρ : ℝ)
    (sample : (Fin (fastSepJLDim X.card) → Fin (min d X.card) → Bool) ×
      (Fin (fastSepNumBlocks X.card ρ) → Fin (fastSepMaxBalls X.card ρ) →
        Fin (fastSepBlockSize X.card ρ) → ℝ)) :
    Timed (Option (MetricPartition ↥(X : Set (L2 d)))) := by
  classical
  let d' := min d X.card
  let k := fastSepJLDim X.card
  let b := fastSepBlockSize X.card ρ
  let t := fastSepNumBlocks X.card ρ
  let Umax := fastSepMaxBalls X.card ρ
  let M := sample.1
  let ω := sample.2
  let τ : ℝ := Δ / (X.card : ℝ) ^ (10 : ℕ)
  -- Real-RAM step budget: Gram-Schmidt + JL + t blocks of ExpSepDecomp + diameter + Chan verify.
  let gsSteps := if d ≤ X.card then 0 else X.card * X.card * d
  let jlSteps := d' * k * X.card
  let blockSteps := t * ((2 * b + 2) * X.card * Umax + 1)
  let diamSteps := 2 * d * X.card
  let chanSteps := (d' + 1) * d' * X.card * (Nat.log 2 X.card + 2)
  let totalSteps := gsSteps + jlSteps + blockSteps + diamSteps + chanSteps + 1
  exact if hblocks : ∀ j : Fin t, (blockPartition X Δ ρ M j (ω j)).isSome then
    let P : MetricPartition ↥(X : Set (L2 d)) :=
      MetricPartition.iInf (fun j : Fin t =>
        (blockPartition X Δ ρ M j (ω j)).get (hblocks j))
    if diameterVerifyOk Δ P ∧ closePairsVerifyOk X τ P then
      ⟨some P, totalSteps⟩
    else
      ⟨none, totalSteps⟩
  else
    ⟨none, totalSteps⟩

/-- Helper quantitative bounds on `fastSepJLDim`, `fastSepBlockSize`, `fastSepNumBlocks`, and
`fastSepMaxBalls` for $n \ge 16$ and $0 < \rho < 1$. -/
private theorem fastSep_param_bounds {n : ℕ} (hn : 16 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let k := fastSepJLDim n
    let b := fastSepBlockSize n ρ
    let t := fastSepNumBlocks n ρ
    let Umax := fastSepMaxBalls n ρ
    (2.76 : ℝ) ≤ Real.log n ∧
    (1 : ℝ) ≤ Real.log (Real.log n) ∧
    (171 * Real.log n ≤ (k : ℝ) ∧ (k : ℝ) ≤ 172 * Real.log n) ∧
    (b : ℝ) ≤ (k : ℝ) ∧
    (t : ℝ) * Real.sqrt b ≤ 344 * Real.log n ∧
    (t : ℝ) * Real.sqrt b ≤ 1300 * Real.sqrt (ρ⁻¹ * Real.log n * Real.log (Real.log n)) ∧
    (2 * Real.sqrt b) ^ b ≤ 2 * (n : ℝ) ^ ρ ∧
    (Umax : ℝ) ≤ 12 * (n : ℝ) ^ ρ * Real.log n + 1 := by
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn_ge : (2.76 : ℝ) ≤ Real.log n := by
    have h16 : (2 : ℝ) ^ (4 : ℕ) = 16 := by norm_num
    calc (2.76 : ℝ) = 4 * 0.69 := by norm_num
      _ ≤ 4 * Real.log 2 := by linarith
      _ = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]; ring
      _ = Real.log 16 := by rw [h16]
      _ ≤ Real.log n := Real.log_le_log (by norm_num) hn16
  have hlogn_pos : 0 < Real.log n := by linarith
  have hlln_ge : (1 : ℝ) ≤ Real.log (Real.log n) := by
    have he : Real.exp 1 ≤ Real.log n := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.log n) := Real.log_le_log (Real.exp_pos 1) he
  set k := fastSepJLDim n
  set b := fastSepBlockSize n ρ
  set t := fastSepNumBlocks n ρ
  set Umax := fastSepMaxBalls n ρ
  have hk_lo : 171 * Real.log n ≤ (k : ℝ) := by
    have h1 : 171 * Real.log n ≤ (Nat.ceil (171 * Real.log n) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (171 * Real.log n) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (171 * Real.log n))
    linarith
  have hk_hi : (k : ℝ) ≤ 172 * Real.log n := by
    have h1 : (Nat.ceil (171 * Real.log n) : ℝ) < 171 * Real.log n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hge1 : 1 ≤ Nat.ceil (171 * Real.log n) := by
      rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero]
      push Not; linarith
    have hk_eq : k = Nat.ceil (171 * Real.log n) := max_eq_right hge1
    rw [hk_eq]
    linarith
  -- Upper and lower bounds on `L := log (2 + 172 * log n)`: `1 ≤ L ≤ 7 * log (log n)`.
  set L : ℝ := Real.log (2 + 172 * Real.log n)
  have hL_ge1 : (1 : ℝ) ≤ L := by
    have he : Real.exp 1 ≤ 2 + 172 * Real.log n := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos 1) he
  have hL_le : L ≤ 7 * Real.log (Real.log n) := by
    have h174 : 2 + 172 * Real.log n ≤ 174 * Real.log n := by linarith
    have hlog174 : Real.log 174 ≤ 6 := by
      have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he6 : (174 : ℝ) ≤ Real.exp 6 := by
        have hpow : Real.exp 6 = (Real.exp 1) ^ (6 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        have h271 : (174 : ℝ) ≤ (2.71 : ℝ) ^ (6 : ℕ) := by norm_num
        exact h271.trans (pow_le_pow_left₀ (by norm_num) he1.le 6)
      calc Real.log 174 ≤ Real.log (Real.exp 6) := Real.log_le_log (by norm_num) he6
        _ = 6 := Real.log_exp 6
    calc L ≤ Real.log (174 * Real.log n) := Real.log_le_log (by positivity) h174
      _ = Real.log 174 + Real.log (Real.log n) := Real.log_mul (by norm_num) hlogn_pos.ne'
      _ ≤ 7 * Real.log (Real.log n) := by linarith
  set q : ℝ := ρ * Real.log n / L
  have hq_nn : 0 ≤ q := by positivity
  have hb_le_k : (b : ℝ) ≤ (k : ℝ) := by
    have hq_le : q ≤ Real.log n := by
      calc q = ρ * (Real.log n / L) := by ring
        _ ≤ 1 * (Real.log n / 1) :=
            mul_le_mul hρ1.le (div_le_div_of_nonneg_left hlogn_pos.le (by norm_num) hL_ge1)
              (by positivity) zero_le_one
        _ = Real.log n := by ring
    have hfl : (Nat.floor q : ℝ) ≤ Real.log n := (Nat.floor_le hq_nn).trans hq_le
    have hb_max : (b : ℝ) = max 1 (Nat.floor q : ℝ) := by
      simp only [b, fastSepBlockSize, Nat.cast_max, Nat.cast_one]; rfl
    rw [hb_max]
    exact max_le (by linarith) (by linarith)
  have hb_pos : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast fastSepBlockSize_pos n ρ
  have ht_le_div : (t : ℝ) ≤ (k : ℝ) / (b : ℝ) + 1 := by
    have hdiv : (t : ℝ) ≤ ((k + b - 1 : ℕ) : ℝ) / (b : ℝ) := by
      exact Nat.cast_div_le
    have hcast : ((k + b - 1 : ℕ) : ℝ) ≤ (k : ℝ) + (b : ℝ) := by
      have : k + b - 1 ≤ k + b := Nat.sub_le _ _
      exact_mod_cast this
    calc (t : ℝ) ≤ ((k + b - 1 : ℕ) : ℝ) / (b : ℝ) := hdiv
      _ ≤ ((k : ℝ) + (b : ℝ)) / (b : ℝ) := div_le_div_of_nonneg_right hcast (by linarith)
      _ = (k : ℝ) / (b : ℝ) + 1 := by rw [add_div, div_self (by linarith)]
  have ht_le_two : (t : ℝ) ≤ 2 * ((k : ℝ) / (b : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) / (b : ℝ) := (one_le_div (by linarith)).2 hb_le_k
    linarith
  have htsb_le_log : (t : ℝ) * Real.sqrt b ≤ 344 * Real.log n := by
    have hsb_ge1 : (1 : ℝ) ≤ Real.sqrt b := Real.one_le_sqrt.2 hb_pos
    calc (t : ℝ) * Real.sqrt b
        ≤ (2 * ((k : ℝ) / (b : ℝ))) * Real.sqrt b :=
          mul_le_mul_of_nonneg_right ht_le_two (Real.sqrt_nonneg b)
      _ = 2 * (k : ℝ) / Real.sqrt b := by
          have hsb_pos : 0 < Real.sqrt b := by linarith
          have hsq : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt (by linarith)
          field_simp [hsb_pos.ne']
          rw [hsq]
      _ ≤ 2 * (k : ℝ) := div_le_self (by positivity) hsb_ge1
      _ ≤ 344 * Real.log n := by linarith
  have htsb_qual : (t : ℝ) * Real.sqrt b ≤
      1300 * Real.sqrt (ρ⁻¹ * Real.log n * Real.log (Real.log n)) := by
    by_cases hq1 : 1 ≤ q
    · have hb_ge_half : q / 2 ≤ (b : ℝ) := by
        have hfl_ge : q - 1 < (Nat.floor q : ℝ) := Nat.sub_one_lt_floor q
        have hfl_le_b : (Nat.floor q : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast le_max_right 1 (Nat.floor q)
        by_cases hq2 : 2 ≤ q
        · linarith
        · linarith
      have hb_ge_ll : ρ * Real.log n / (14 * Real.log (Real.log n)) ≤ (b : ℝ) := by
        calc ρ * Real.log n / (14 * Real.log (Real.log n))
            = (ρ * Real.log n / (7 * Real.log (Real.log n))) / 2 := by ring
          _ ≤ (ρ * Real.log n / L) / 2 :=
              div_le_div_of_nonneg_right
                (div_le_div_of_nonneg_left (by positivity) (by linarith) hL_le) (by norm_num)
          _ = q / 2 := rfl
          _ ≤ (b : ℝ) := hb_ge_half
      have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.2 (by linarith)
      have hstep : (t : ℝ) * Real.sqrt b ≤ 2 * (k : ℝ) / Real.sqrt b := by
        calc (t : ℝ) * Real.sqrt b
            ≤ (2 * ((k : ℝ) / (b : ℝ))) * Real.sqrt b :=
              mul_le_mul_of_nonneg_right ht_le_two hsb_pos.le
          _ = 2 * (k : ℝ) / Real.sqrt b := by
              have hsq : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt (by linarith)
              field_simp [hsb_pos.ne']
              rw [hsq]
      have hsq_bound : (2 * (k : ℝ) / Real.sqrt b) ^ 2 ≤
          (1300 * Real.sqrt (ρ⁻¹ * Real.log n * Real.log (Real.log n))) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by linarith), mul_pow (1300 : ℝ),
          Real.sq_sqrt (by positivity)]
        have hk2 : (2 * (k : ℝ)) ^ 2 ≤ (344 * Real.log n) ^ 2 := by nlinarith
        have hden_pos : 0 < ρ * Real.log n / (14 * Real.log (Real.log n)) := by positivity
        calc (2 * (k : ℝ)) ^ 2 / (b : ℝ)
            ≤ (344 * Real.log n) ^ 2 / (ρ * Real.log n / (14 * Real.log (Real.log n))) :=
              div_le_div₀ (by positivity) hk2 hden_pos hb_ge_ll
          _ = (344 ^ 2 * 14) * (ρ⁻¹ * Real.log n * Real.log (Real.log n)) := by
              field_simp [hρ0.ne', hlogn_pos.ne', (by linarith : Real.log (Real.log n) ≠ 0)]
          _ ≤ 1300 ^ 2 * (ρ⁻¹ * Real.log n * Real.log (Real.log n)) := by
              have hnn : 0 ≤ ρ⁻¹ * Real.log n * Real.log (Real.log n) := by positivity
              nlinarith
      nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ 2 * k) hsb_pos.le,
        Real.sqrt_nonneg (ρ⁻¹ * Real.log n * Real.log (Real.log n))]
    · push Not at hq1
      have hlogn_lt : Real.log n < 7 * ρ⁻¹ * Real.log (Real.log n) := by
        have h1 : ρ * Real.log n < L := (div_lt_one (by linarith)).1 hq1
        have h2 : ρ * Real.log n < 7 * Real.log (Real.log n) := lt_of_lt_of_le h1 hL_le
        have h3 := mul_lt_mul_of_pos_left h2 (inv_pos.2 hρ0)
        rw [← mul_assoc, inv_mul_cancel₀ hρ0.ne', one_mul] at h3
        linarith
      have hsq : (344 * Real.log n) ^ 2 ≤
          (1300 * Real.sqrt (ρ⁻¹ * Real.log n * Real.log (Real.log n))) ^ 2 := by
        rw [mul_pow (344 : ℝ), mul_pow (1300 : ℝ), Real.sq_sqrt (by positivity)]
        have hln2 : (Real.log n) ^ 2 ≤ 7 * (ρ⁻¹ * Real.log n * Real.log (Real.log n)) := by
          nlinarith
        nlinarith [mul_nonneg (by positivity : 0 ≤ ρ⁻¹ * Real.log n)
          (by linarith : 0 ≤ Real.log (Real.log n))]
      have h344 : 344 * Real.log n ≤
          1300 * Real.sqrt (ρ⁻¹ * Real.log n * Real.log (Real.log n)) := by
        nlinarith [Real.sqrt_nonneg (ρ⁻¹ * Real.log n * Real.log (Real.log n))]
      exact htsb_le_log.trans h344
  have hpow_le : (2 * Real.sqrt b) ^ b ≤ 2 * (n : ℝ) ^ ρ := by
    by_cases hb1 : b = 1
    · rw [hb1]
      simp only [Nat.cast_one, Real.sqrt_one, mul_one, pow_one]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ ρ := Real.one_le_rpow (by linarith) hρ0.le
      linarith
    · have hb_ge2 : 2 ≤ b := by have := fastSepBlockSize_pos n ρ; omega
      have hb_eq_fl : b = Nat.floor q := by
        have hfl_ge1 : 1 ≤ Nat.floor q := by
          by_contra h0
          have hfl0 : Nat.floor q = 0 := by omega
          have hq_def : ρ * Real.log n / Real.log (2 + 172 * Real.log n) = q := rfl
          have : b = 1 := by unfold b fastSepBlockSize; rw [hq_def, hfl0]; rfl
          exact hb1 this
        exact max_eq_right hfl_ge1
      have hb_le_q : (b : ℝ) ≤ q := by rw [hb_eq_fl]; exact Nat.floor_le hq_nn
      have hb_le_logn : (b : ℝ) ≤ Real.log n := by
        have hq_le : q ≤ Real.log n := by
          calc q = ρ * (Real.log n / L) := by ring
            _ ≤ 1 * (Real.log n / 1) :=
                mul_le_mul hρ1.le (div_le_div_of_nonneg_left hlogn_pos.le (by norm_num) hL_ge1)
                  (by positivity) zero_le_one
            _ = Real.log n := by ring
        exact hb_le_q.trans hq_le
      have h2sb_le : 2 * Real.sqrt b ≤ 2 + 172 * Real.log n := by
        have hsb_le : Real.sqrt b ≤ (b : ℝ) := by
          rw [Real.sqrt_le_left (by linarith)]; nlinarith
        linarith
      have hlog_2sb : Real.log (2 * Real.sqrt b) ≤ L :=
        Real.log_le_log (by positivity) h2sb_le
      have hexp_le : (b : ℝ) * Real.log (2 * Real.sqrt b) ≤ ρ * Real.log n := by
        calc (b : ℝ) * Real.log (2 * Real.sqrt b)
            ≤ q * L := mul_le_mul hb_le_q hlog_2sb (Real.log_nonneg (by
                have : (1 : ℝ) ≤ Real.sqrt b := Real.one_le_sqrt.2 hb_pos
                linarith)) hq_nn
          _ = ρ * Real.log n := by simp only [q]; field_simp [(by linarith : L ≠ 0)]
      have h1 : (2 * Real.sqrt b) ^ b ≤ (n : ℝ) ^ ρ := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
          Real.rpow_def_of_pos (by linarith : (0 : ℝ) < n), mul_comm (Real.log (2 * Real.sqrt b)),
          mul_comm (Real.log n)]
        exact Real.exp_le_exp.2 hexp_le
      linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ n) ρ]
  have hU_le : (Umax : ℝ) ≤ 12 * (n : ℝ) ^ ρ * Real.log n + 1 := by
    have h1 : (Umax : ℝ) ≤ (2 * Real.sqrt b) ^ b * (6 * Real.log n) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (2 * Real.sqrt b) ^ b * (6 * Real.log n) ≤
        (2 * (n : ℝ) ^ ρ) * (6 * Real.log n) :=
      mul_le_mul_of_nonneg_right hpow_le (by positivity)
    linarith
  exact ⟨hlogn_ge, hlln_ge, ⟨hk_lo, hk_hi⟩, hb_le_k, htsb_le_log, htsb_qual, hpow_le, hU_le⟩

/-- Per-block Las Vegas properties of `blockPartition` for every fixed JL sign matrix `M` and block
index `j`. Factored out of `thm_fast_sep_decom` to keep elaboration fast. -/
private theorem fastSep_block_spec {d : ℕ} (X : Finset (L2 d)) (hn : 16 ≤ X.card)
    {Δ ρ : ℝ} (hΔ : 0 < Δ)
    (M : Fin (fastSepJLDim X.card) → Fin (min d X.card) → Bool)
    (j : Fin (fastSepNumBlocks X.card ρ)) :
    let n := X.card
    let k := fastSepJLDim n
    let b := fastSepBlockSize n ρ
    let t := fastSepNumBlocks n ρ
    let Umax := fastSepMaxBalls n ρ
    let Δblock := Δ / (4 * Real.sqrt t)
    let μB1 := torusPiMeasure b Umax (2 * Δblock)
    MeasurableSet {ωj | (blockPartition X Δ ρ M j ωj).isSome} ∧
    1 - (n : ℝ) ^ (-5 : ℝ) ≤ μB1.real {ωj | (blockPartition X Δ ρ M j ωj).isSome} ∧
    (∀ x y : ↥(X : Set (L2 d)),
      MeasurableSet {ωj | ∃ P, blockPartition X Δ ρ M j ωj = some P ∧
        P.cluster x ≠ P.cluster y}) ∧
    (∀ ωj P, blockPartition X Δ ρ M j ωj = some P →
      ∀ x y : ↥(X : Set (L2 d)), P.sameCluster x y →
        dist (extractBlock k b t j (Cslib.Probability.signProjection M (gramSchmidtReduce X x)))
          (extractBlock k b t j (Cslib.Probability.signProjection M (gramSchmidtReduce X y))) ≤
          Δblock) ∧
    (∀ x y : ↥(X : Set (L2 d)),
      μB1.real {ωj | ∃ P, blockPartition X Δ ρ M j ωj = some P ∧
        P.cluster x ≠ P.cluster y} ≤
        11 * Real.sqrt b *
          (dist (extractBlock k b t j
              (Cslib.Probability.signProjection M (gramSchmidtReduce X x)))
            (extractBlock k b t j
              (Cslib.Probability.signProjection M (gramSchmidtReduce X y))) /
            Δblock)) := by
  classical
  let n := X.card
  let k := fastSepJLDim n
  let b := fastSepBlockSize n ρ
  let t := fastSepNumBlocks n ρ
  let Umax := fastSepMaxBalls n ρ
  let Δblock := Δ / (4 * Real.sqrt t)
  let μB1 : Measure (Fin Umax → Fin b → ℝ) := torusPiMeasure b Umax (2 * Δblock)
  have hb_pos : 0 < b := fastSepBlockSize_pos n ρ
  have ht_pos : 0 < t := fastSepNumBlocks_pos n ρ
  have hΔblock : 0 < Δblock := div_pos hΔ (by positivity)
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have : IsProbabilityMeasure μB1 := isProbabilityMeasure_torusPiMeasure b Umax (by positivity)
  let proj : ↥(X : Set (L2 d)) → L2 b := fun x =>
    extractBlock k b t j (Cslib.Probability.signProjection M (gramSchmidtReduce X x))
  let Yj : Finset (L2 b) := Finset.univ.image proj
  by_cases hYj : 2 ≤ Yj.card
  · let cj : ℝ := 5 * (Real.log n / Real.log Yj.card)
    have hYj_le_n : Yj.card ≤ n := by
      calc Yj.card ≤ (Finset.univ : Finset ↥(X : Set (L2 d))).card := Finset.card_image_le
        _ = n := by simp [n]
    have hlogYj_pos : 0 < Real.log Yj.card :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Yj.card))
    have hlogYj_le : Real.log Yj.card ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Yj.card)) (by exact_mod_cast hYj_le_n)
    have hcj_ge1 : 1 ≤ cj := by
      have h1 : 1 ≤ Real.log n / Real.log Yj.card := (one_le_div hlogYj_pos).2 hlogYj_le
      dsimp only [cj]; linarith
    let Uj := expSepNumBalls b Yj.card cj
    have hle : Uj ≤ Umax := by
      unfold Umax fastSepMaxBalls
      refine expSepNumBalls_le_ceil ?_
      have hmul_le : (cj + 1) * Real.log Yj.card ≤ 6 * Real.log n := by
        have heq : cj * Real.log Yj.card = 5 * Real.log n := by
          simp only [cj]; field_simp [hlogYj_pos.ne']
        linarith
      exact mul_le_mul_of_nonneg_left hmul_le (by positivity)
    have hYj_pow : (Yj.card : ℝ) ^ (-cj) = (n : ℝ) ^ (-5 : ℝ) := by
      rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < Yj.card)),
        Real.rpow_def_of_pos hn_pos]
      congr 1
      simp only [cj]
      field_simp [hlogYj_pos.ne']
    have hexp := (thm_exp_sep_decom hb_pos Yj hYj hΔblock hcj_ge1).1
    rw [hYj_pow] at hexp
    let pref : (Fin Umax → Fin b → ℝ) → (Fin Uj → Fin b → ℝ) :=
      fun ωj l => ωj (Fin.castLE hle l)
    have hmp : MeasurePreserving pref μB1 (torusPiMeasure b Uj (2 * Δblock)) := by
      have := isProbabilityMeasure_torusUniform b (by positivity : 0 < 2 * Δblock)
      change MeasurePreserving pref (torusPiMeasure b Umax (2 * Δblock))
        (torusPiMeasure b Uj (2 * Δblock))
      rw [torusPiMeasure_eq_pi, torusPiMeasure_eq_pi]
      exact measurePreserving_prefix_pi (torusUniform b (2 * Δblock)) hle
    have hbp_eq : ∀ ωj, blockPartition X Δ ρ M j ωj =
        ((expSepDecomAlg Yj Δblock cj (pref ωj)).val).map (fun P =>
          P.comap (fun x : ↥(X : Set (L2 d)) =>
            ⟨proj x, Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩⟩)) := by
      intro ωj
      unfold blockPartition
      change (if _hYj : 2 ≤ Yj.card then
          if hle' : Uj ≤ Umax then
            ((expSepDecomAlg Yj Δblock cj (fun l => ωj (Fin.castLE hle' l))).val).map
              (fun P => P.comap (fun x : ↥(X : Set (L2 d)) =>
                ⟨proj x, Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩⟩))
          else none
        else some (MetricPartition.ofFun (fun _ : ↥(X : Set (L2 d)) => ()))) = _
      rw [dite_eq_left_of_eq_true (eq_true hYj), dite_eq_left_of_eq_true (eq_true hle)]
    have hbdd_proj : ∀ ωj P, blockPartition X Δ ρ M j ωj = some P →
        ∀ x y : ↥(X : Set (L2 d)), P.sameCluster x y → dist (proj x) (proj y) ≤ Δblock := by
      intro ωj P hP x y hsame
      rw [hbp_eq ωj] at hP
      cases hval : (expSepDecomAlg Yj Δblock cj (pref ωj)).val with
      | none => simp [hval] at hP
      | some Q =>
        simp only [hval, Option.map_some, Option.some.injEq] at hP
        subst hP
        rw [MetricPartition.sameCluster_comap] at hsame
        have h := (MetricPartition.isBounded_iff.1 (hexp.bounded (pref ωj) Q hval))
          ⟨proj x, Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩⟩
          ⟨proj y, Finset.mem_image.2 ⟨y, Finset.mem_univ y, rfl⟩⟩ hsame
        exact h
    have hV_pre : {ωj | (blockPartition X Δ ρ M j ωj).isSome} =
        pref ⁻¹' {ω' | (expSepDecomAlg Yj Δblock cj ω').val.isSome} := by
      ext ωj
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hbp_eq ωj, Option.isSome_map]
    have hV_m : MeasurableSet {ωj | (blockPartition X Δ ρ M j ωj).isSome} := by
      rw [hV_pre]; exact hexp.measurable_success.preimage hmp.measurable
    have hV_prob : 1 - (n : ℝ) ^ (-5 : ℝ) ≤
        μB1.real {ωj | (blockPartition X Δ ρ M j ωj).isSome} := by
      rw [hV_pre, Measure.real, hmp.measure_preimage hexp.measurable_success.nullMeasurableSet,
        ← Measure.real]
      exact hexp.success_prob
    have hsep_pre : ∀ x y : ↥(X : Set (L2 d)),
        {ωj | ∃ P, blockPartition X Δ ρ M j ωj = some P ∧ P.cluster x ≠ P.cluster y} =
        pref ⁻¹' {ω' | ∃ Q, (expSepDecomAlg Yj Δblock cj ω').val = some Q ∧
          Q.cluster ⟨proj x, Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩⟩ ≠
          Q.cluster ⟨proj y, Finset.mem_image.2 ⟨y, Finset.mem_univ y, rfl⟩⟩} := by
      intro x y
      ext ωj
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hbp_eq ωj]
      cases hval : (expSepDecomAlg Yj Δblock cj (pref ωj)).val with
      | none => simp
      | some Q =>
        simp only [Option.map_some, Option.some.injEq, exists_eq_left',
          MetricPartition.cluster_ne_iff, MetricPartition.sameCluster_comap]
    have hsep_m : ∀ x y : ↥(X : Set (L2 d)),
        MeasurableSet {ωj | ∃ P, blockPartition X Δ ρ M j ωj = some P ∧
          P.cluster x ≠ P.cluster y} := by
      intro x y
      rw [hsep_pre x y]
      exact (hexp.measurable_sep _ _).preimage hmp.measurable
    have hsep_uncond : ∀ x y : ↥(X : Set (L2 d)),
        μB1.real {ωj | ∃ P, blockPartition X Δ ρ M j ωj = some P ∧
          P.cluster x ≠ P.cluster y} ≤
        11 * Real.sqrt b * (dist (proj x) (proj y) / Δblock) := by
      intro x y
      set E := {ω' | ∃ Q, (expSepDecomAlg Yj Δblock cj ω').val = some Q ∧
        Q.cluster ⟨proj x, Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩⟩ ≠
        Q.cluster ⟨proj y, Finset.mem_image.2 ⟨y, Finset.mem_univ y, rfl⟩⟩}
      set V' := {ω' | (expSepDecomAlg Yj Δblock cj ω').val.isSome}
      have hE_sub : E ⊆ V' := by intro ω' ⟨Q, hQ, _⟩; simp [V', hQ]
      have h1 : μB1.real {ωj | ∃ P, blockPartition X Δ ρ M j ωj = some P ∧
            P.cluster x ≠ P.cluster y} = (torusPiMeasure b Uj (2 * Δblock)).real E := by
        rw [hsep_pre x y, Measure.real,
          hmp.measure_preimage (hexp.measurable_sep _ _).nullMeasurableSet, ← Measure.real]
      rw [h1]
      have hV'_le1 : (torusPiMeasure b Uj (2 * Δblock)).real V' ≤ 1 := by
        have := isProbabilityMeasure_torusPiMeasure b Uj (by positivity : 0 < 2 * Δblock)
        simp
      have hV'_pos : 0 < (torusPiMeasure b Uj (2 * Δblock)).real V' := by
        have hpow5 : (n : ℝ) ^ (-5 : ℝ) ≤ 1 / 2 := by
          rw [Real.rpow_neg hn_pos.le, one_div]
          apply inv_anti₀ (by norm_num)
          have h5 : (16 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ) ^ (5 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hn16 5
          have : (2 : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) := by linarith
          simpa [Real.rpow_natCast] using this
        linarith [hexp.success_prob]
      have hcond := hexp.cond_sep_prob
        ⟨proj x, Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩⟩
        ⟨proj y, Finset.mem_image.2 ⟨y, Finset.mem_univ y, rfl⟩⟩
      rw [Measure.real, cond_apply hexp.measurable_success, Set.inter_eq_right.2 hE_sub,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real,
        inv_mul_eq_div] at hcond
      have hmul : (torusPiMeasure b Uj (2 * Δblock)).real E ≤
          (torusPiMeasure b Uj (2 * Δblock)).real E /
            (torusPiMeasure b Uj (2 * Δblock)).real V' := by
        rw [le_div_iff₀ hV'_pos]
        nlinarith [measureReal_nonneg (μ := torusPiMeasure b Uj (2 * Δblock)) (s := E)]
      exact hmul.trans hcond
    exact ⟨hV_m, hV_prob, hsep_m, hbdd_proj, hsep_uncond⟩
  · -- Degenerate block `|Yj| ≤ 1`: all projected points coincide, trivial 1-cluster partition.
    have hbp_eq : ∀ ωj, blockPartition X Δ ρ M j ωj =
        some (MetricPartition.ofFun (fun _ : ↥(X : Set (L2 d)) => ())) := by
      intro ωj
      unfold blockPartition
      change (if _hYj : 2 ≤ Yj.card then _ else
          some (MetricPartition.ofFun (fun _ : ↥(X : Set (L2 d)) => ()))) = _
      rw [dite_eq_right_of_eq_false (eq_false hYj)]
    have hproj_eq : ∀ x y : ↥(X : Set (L2 d)), proj x = proj y := by
      intro x y
      have hcard1 : Yj.card ≤ 1 := by omega
      have hx : proj x ∈ Yj := Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩
      have hy : proj y ∈ Yj := Finset.mem_image.2 ⟨y, Finset.mem_univ y, rfl⟩
      exact Finset.card_le_one.1 hcard1 (proj x) hx (proj y) hy
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have : {ωj | (blockPartition X Δ ρ M j ωj).isSome} = Set.univ := by
        ext ωj; simp [hbp_eq ωj]
      rw [this]; exact MeasurableSet.univ
    · have : {ωj | (blockPartition X Δ ρ M j ωj).isSome} = Set.univ := by
        ext ωj; simp [hbp_eq ωj]
      rw [this, probReal_univ]
      linarith [Real.rpow_nonneg hn_pos.le (-5 : ℝ)]
    · intro x y
      have : {ωj | ∃ P, blockPartition X Δ ρ M j ωj = some P ∧
        P.cluster x ≠ P.cluster y} = ∅ := by
        ext ωj; simp [hbp_eq ωj, MetricPartition.cluster_ne_iff]
      rw [this]; exact MeasurableSet.empty
    · intro ωj P _ x y _
      change dist (proj x) (proj y) ≤ Δblock
      rw [hproj_eq x y, dist_self]; exact hΔblock.le
    · intro x y
      have : {ωj | ∃ P, blockPartition X Δ ρ M j ωj = some P ∧
        P.cluster x ≠ P.cluster y} = ∅ := by
        ext ωj; simp [hbp_eq ωj, MetricPartition.cluster_ne_iff]
      rw [this, measureReal_empty]
      positivity

/-- Worst-case real-RAM step count bound for `fastSepDecomAlg`, factored out of `thm_fast_sep_decom`
to keep heartbeats low. -/
private theorem fastSepDecomAlg_steps_le {d : ℕ} (hd : 1 ≤ d) (X : Finset (L2 d))
    (hn : 16 ≤ X.card) {Δ ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (s : (Fin (fastSepJLDim X.card) → Fin (min d X.card) → Bool) ×
      (Fin (fastSepNumBlocks X.card ρ) → Fin (fastSepMaxBalls X.card ρ) →
        Fin (fastSepBlockSize X.card ρ) → ℝ)) :
    ((fastSepDecomAlg X Δ ρ s).steps : ℝ) ≤
      60000 * ((X.card : ℝ) ^ (1 + ρ) * (Real.log X.card) ^ 2 +
        (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log X.card) := by
  let n := X.card
  let d' := min d n
  let k := fastSepJLDim n
  let b := fastSepBlockSize n ρ
  let t := fastSepNumBlocks n ρ
  let Umax := fastSepMaxBalls n ρ
  have hb_pos : 0 < b := fastSepBlockSize_pos n ρ
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hlogn_ge, _, ⟨_, hk_hi⟩, hb_le_k, _, _, _, hU_le⟩ := fastSep_param_bounds hn hρ0 hρ1
  have hlogn_pos : 0 < Real.log n := by linarith
  have hsteps_eq : (fastSepDecomAlg X Δ ρ s).steps =
      (if d ≤ n then 0 else n * n * d) + d' * k * n +
        t * ((2 * b + 2) * n * Umax + 1) + 2 * d * n +
        (d' + 1) * d' * n * (Nat.log 2 n + 2) + 1 := by
    unfold fastSepDecomAlg
    dsimp only
    split_ifs <;> rfl
  rw [hsteps_eq]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd'_le_d : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast min_le_left d n
  have hgs : ((if d ≤ n then 0 else n * n * d : ℕ) : ℝ) ≤
      (d : ℝ) ^ 2 * (n : ℝ) * Real.log n := by
    split_ifs with hdn
    · simp only [Nat.cast_zero]; positivity
    · have hnd : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : n ≤ d)
      push_cast
      have h1 : (n : ℝ) * (n : ℝ) * (d : ℝ) ≤ (d : ℝ) ^ 2 * (n : ℝ) := by
        rw [sq, show (d : ℝ) * (d : ℝ) * (n : ℝ) = (d : ℝ) * (n : ℝ) * (d : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnd hn_pos.le)
          (by linarith only [hd1])
      exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith only [hlogn_ge]))
  have hjl_s : ((d' * k * n : ℕ) : ℝ) ≤ 172 * (d : ℝ) ^ 2 * (n : ℝ) * Real.log n := by
    push_cast
    have h1 : (d' : ℝ) * (k : ℝ) ≤ (d : ℝ) ^ 2 * (172 * Real.log n) := by
      have hdd : (d' : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; nlinarith only [hd1, hd'_le_d]
      exact mul_le_mul hdd hk_hi (Nat.cast_nonneg k) (by positivity)
    nlinarith only [h1, hn_pos]
  have htb_le : (t : ℝ) * (b : ℝ) ≤ 344 * Real.log n := by
    have ht_le_two : (t : ℝ) ≤ 2 * ((k : ℝ) / (b : ℝ)) := by
      have hdiv : (t : ℝ) ≤ ((k + b - 1 : ℕ) : ℝ) / (b : ℝ) := Nat.cast_div_le
      have hcast : ((k + b - 1 : ℕ) : ℝ) ≤ (k : ℝ) + (b : ℝ) := by
        exact_mod_cast Nat.sub_le (k + b) 1
      have h1 : (t : ℝ) ≤ (k : ℝ) / (b : ℝ) + 1 := by
        calc (t : ℝ) ≤ ((k : ℝ) + (b : ℝ)) / (b : ℝ) :=
              hdiv.trans (div_le_div_of_nonneg_right hcast (by positivity))
          _ = (k : ℝ) / (b : ℝ) + 1 := by rw [add_div, div_self (by positivity)]
      have h2 : (1 : ℝ) ≤ (k : ℝ) / (b : ℝ) := (one_le_div (by positivity)).2 hb_le_k
      linarith only [h1, h2]
    have hb_ne : (b : ℝ) ≠ 0 := by positivity
    calc (t : ℝ) * (b : ℝ) ≤ (2 * ((k : ℝ) / (b : ℝ))) * (b : ℝ) :=
          mul_le_mul_of_nonneg_right ht_le_two (Nat.cast_nonneg b)
      _ = 2 * (k : ℝ) := by field_simp [hb_ne]
      _ ≤ 344 * Real.log n := by linarith only [hk_hi]
  have hn_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ρ :=
    Real.one_le_rpow (by linarith only [hn16]) hρ0.le
  have hU_le2 : (Umax : ℝ) ≤ 13 * (n : ℝ) ^ ρ * Real.log n := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ ρ * Real.log n := by nlinarith only [hn_rpow_ge1, hlogn_ge]
    linarith only [hU_le, this]
  have hnrpow_1ρ : (n : ℝ) ^ (1 + ρ) = (n : ℝ) * (n : ℝ) ^ ρ := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  have hblock_s : ((t * ((2 * b + 2) * n * Umax + 1) : ℕ) : ℝ) ≤
      20000 * ((n : ℝ) ^ (1 + ρ) * (Real.log n) ^ 2) := by
    have ht_le_tb : (t : ℝ) ≤ (t : ℝ) * (b : ℝ) := by
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
      nlinarith only [hb1, Nat.cast_nonneg (α := ℝ) t]
    have h2b2 : (t : ℝ) * (2 * (b : ℝ) + 2) ≤ 4 * (344 * Real.log n) := by
      nlinarith only [ht_le_tb, htb_le]
    push_cast
    have hmain : (t : ℝ) * ((2 * (b : ℝ) + 2) * (n : ℝ) * (Umax : ℝ)) ≤
        (4 * (344 * Real.log n)) * ((n : ℝ) * (13 * (n : ℝ) ^ ρ * Real.log n)) := by
      rw [show (t : ℝ) * ((2 * (b : ℝ) + 2) * (n : ℝ) * (Umax : ℝ)) =
          ((t : ℝ) * (2 * (b : ℝ) + 2)) * ((n : ℝ) * (Umax : ℝ)) by ring]
      exact mul_le_mul h2b2 (mul_le_mul_of_nonneg_left hU_le2 hn_pos.le)
        (by positivity) (by positivity)
    have hmain2 : (4 * (344 * Real.log n)) * ((n : ℝ) * (13 * (n : ℝ) ^ ρ * Real.log n)) =
        17888 * ((n : ℝ) ^ (1 + ρ) * (Real.log n) ^ 2) := by rw [hnrpow_1ρ]; ring
    have ht_small : (t : ℝ) ≤ 344 * ((n : ℝ) ^ (1 + ρ) * (Real.log n) ^ 2) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ρ) * Real.log n := by
        rw [hnrpow_1ρ]
        exact one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith only [hn16]) hn_rpow_ge1)
          (by linarith only [hlogn_ge])
      nlinarith only [ht_le_tb, htb_le, h1, hlogn_ge]
    linarith only [hmain, hmain2, ht_small]
  have hdiam_s : ((2 * d * n : ℕ) : ℝ) ≤ 2 * (d : ℝ) ^ 2 * (n : ℝ) * Real.log n := by
    push_cast
    have h1 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by rw [sq]; nlinarith only [hd1]
    have h2 : (d : ℝ) * (n : ℝ) ≤ (d : ℝ) ^ 2 * (n : ℝ) * Real.log n :=
      (mul_le_mul_of_nonneg_right h1 hn_pos.le).trans
        (le_mul_of_one_le_right (by positivity) (by linarith only [hlogn_ge]))
    linarith only [h2]
  have hchan_s : (((d' + 1) * d' * n * (Nat.log 2 n + 2) : ℕ) : ℝ) ≤
      6 * (d : ℝ) ^ 2 * (n : ℝ) * Real.log n := by
    have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hnatlog : (Nat.log 2 n : ℝ) + 2 ≤ 3 * Real.log n := by
      have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hlg : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
      nlinarith only [hlog2, hlg, hlogn_ge]
    have hdp : ((d' : ℝ) + 1) * (d' : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
      rw [sq]; nlinarith only [hd1, hd'_le_d, Nat.cast_nonneg (α := ℝ) d']
    push_cast
    calc ((d' : ℝ) + 1) * (d' : ℝ) * (n : ℝ) * ((Nat.log 2 n : ℝ) + 2)
        ≤ (2 * (d : ℝ) ^ 2) * (n : ℝ) * (3 * Real.log n) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hdp hn_pos.le) hnatlog
            (by positivity) (by positivity)
      _ = 6 * (d : ℝ) ^ 2 * (n : ℝ) * Real.log n := by ring
  have h1_le : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (n : ℝ) * Real.log n :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (by linarith only [hn16]))
      (by linarith only [hlogn_ge])
  simp only [Nat.cast_add, Nat.cast_one]
  change ((if d ≤ n then 0 else n * n * d : ℕ) : ℝ) + ((d' * k * n : ℕ) : ℝ) +
      ((t * ((2 * b + 2) * n * Umax + 1) : ℕ) : ℝ) + ((2 * d * n : ℕ) : ℝ) +
      (((d' + 1) * d' * n * (Nat.log 2 n + 2) : ℕ) : ℝ) + 1 ≤
    60000 * ((n : ℝ) ^ (1 + ρ) * (Real.log n) ^ 2 + (d : ℝ) ^ 2 * (n : ℝ) * Real.log n)
  linarith only [hgs, hjl_s, hblock_s, hdiam_s, hchan_s, h1_le]

/-- Per-fiber failure bound on good JL matrices `M ∈ Jset`, factored out of `thm_fast_sep_decom`
to keep elaboration fast. -/
private theorem fastSep_fiber_fail {d : ℕ} (X : Finset (L2 d)) (hn : 16 ≤ X.card)
    {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (M : Fin (fastSepJLDim X.card) → Fin (min d X.card) → Bool) :
    let n := X.card
    let b := fastSepBlockSize n ρ
    let t := fastSepNumBlocks n ρ
    let Umax := fastSepMaxBalls n ρ
    let Δblock := Δ / (4 * Real.sqrt t)
    let μB := Measure.pi (fun _ : Fin t => torusPiMeasure b Umax (2 * Δblock))
    let Sblocks : Set (Fin t → Fin Umax → Fin b → ℝ) :=
      {ω | ∀ j : Fin t, (blockPartition X Δ ρ M j (ω j)).isSome = true}
    let BlockSep : ↥(X : Set (L2 d)) → ↥(X : Set (L2 d)) →
        Set (Fin t → Fin Umax → Fin b → ℝ) := fun x y =>
      Sblocks ∩ ⋃ j : Fin t,
        {ω | ∃ Pj, blockPartition X Δ ρ M j (ω j) = some Pj ∧ Pj.cluster x ≠ Pj.cluster y}
    (∀ x y : ↥(X : Set (L2 d)),
      (1 / 2 : ℝ) * dist x y ≤
        dist (Cslib.Probability.signProjection M (gramSchmidtReduce X x))
          (Cslib.Probability.signProjection M (gramSchmidtReduce X y))) →
    (∀ ω (hS : ω ∈ Sblocks) (x y : ↥(X : Set (L2 d))),
      (MetricPartition.iInf (fun j : Fin t =>
        (blockPartition X Δ ρ M j (ω j)).get (hS j))).cluster x ≠
      (MetricPartition.iInf (fun j : Fin t =>
        (blockPartition X Δ ρ M j (ω j)).get (hS j))).cluster y ↔ ω ∈ BlockSep x y) →
    μB.real Sblocksᶜ ≤ (t : ℝ) * (n : ℝ) ^ (-5 : ℝ) →
    (∀ x y : ↥(X : Set (L2 d)),
      μB.real (BlockSep x y) ≤ 88 * ((t : ℝ) * Real.sqrt b) * (dist x y / Δ)) →
    μB.real {ω | (fastSepDecomAlg X Δ ρ (M, ω)).val.isSome}ᶜ ≤ 3 / (4 * (n : ℝ)) := by
  classical
  dsimp only
  intro hJ_lb hBlockSep_iff hSblocks_fail hBlockSep_prob
  let n := X.card
  let d' := min d n
  let k := fastSepJLDim n
  let b := fastSepBlockSize n ρ
  let t := fastSepNumBlocks n ρ
  let Umax := fastSepMaxBalls n ρ
  let Δblock := Δ / (4 * Real.sqrt t)
  let τ : ℝ := Δ / (n : ℝ) ^ (10 : ℕ)
  let μB1 := torusPiMeasure b Umax (2 * Δblock)
  let μB := Measure.pi (fun _ : Fin t => μB1)
  have hb_pos : 0 < b := fastSepBlockSize_pos n ρ
  have ht_pos : 0 < t := fastSepNumBlocks_pos n ρ
  have hkb : k ≤ t * b := fastSepJLDim_le_mul n ρ
  have hΔblock : 0 < Δblock := div_pos hΔ (by positivity)
  have hτ_pos : 0 < τ := div_pos hΔ (by positivity)
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have : IsProbabilityMeasure μB1 := isProbabilityMeasure_torusPiMeasure b Umax (by positivity)
  have : IsProbabilityMeasure μB := inferInstance
  obtain ⟨_, _, _, _, htsb_log, _, _, _⟩ := fastSep_param_bounds hn hρ0 hρ1
  let Sblocks : Set (Fin t → Fin Umax → Fin b → ℝ) :=
    {ω | ∀ j : Fin t, (blockPartition X Δ ρ M j (ω j)).isSome = true}
  let BlockSep : ↥(X : Set (L2 d)) → ↥(X : Set (L2 d)) →
      Set (Fin t → Fin Umax → Fin b → ℝ) := fun x y =>
    Sblocks ∩ ⋃ j : Fin t,
      {ω | ∃ Pj, blockPartition X Δ ρ M j (ω j) = some Pj ∧ Pj.cluster x ≠ Pj.cluster y}
  have hdiam_ok : ∀ ω (hS : ω ∈ Sblocks),
      diameterVerifyOk Δ (MetricPartition.iInf (fun j : Fin t =>
        (blockPartition X Δ ρ M j (ω j)).get (hS j))) := by
    intro ω hS
    apply diameterVerifyOk_of_isBounded_half
    rw [MetricPartition.isBounded_iff]
    intro x y hsame
    rw [MetricPartition.sameCluster_iInf] at hsame
    let fx := Cslib.Probability.signProjection M (gramSchmidtReduce X x)
    let fy := Cslib.Probability.signProjection M (gramSchmidtReduce X y)
    have hsq : dist fx fy ^ 2 ≤ (Δ / 4) ^ 2 := by
      rw [← sum_dist_extractBlock_sq hb_pos hkb]
      calc ∑ j : Fin t, dist (extractBlock k b t j fx) (extractBlock k b t j fy) ^ 2
          ≤ ∑ _j : Fin t, Δblock ^ 2 := Finset.sum_le_sum (fun j _ => by
              have hbd := (fastSep_block_spec (ρ := ρ) X hn hΔ M j).2.2.2.1 (ω j)
                ((blockPartition X Δ ρ M j (ω j)).get (hS j)) (Option.some_get (hS j)).symm
                x y (hsame j)
              nlinarith [dist_nonneg (x := extractBlock k b t j fx) (y :=
                extractBlock k b t j fy)])
        _ = (t : ℝ) * Δblock ^ 2 := by simp
        _ = (Δ / 4) ^ 2 := by
            have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast ht_pos.ne'
            simp only [Δblock, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]
            field_simp [ht_ne]
    have hdist_f : dist fx fy ≤ Δ / 4 := by nlinarith [dist_nonneg (x := fx) (y := fy)]
    have hjl_lb := hJ_lb x y
    linarith
  let Cclose : Finset (↥(X : Set (L2 d)) × ↥(X : Set (L2 d))) :=
    Finset.univ.filter (fun p =>
      dist p.1 p.2 ≤ 2 * Real.sqrt d' * ((d' : ℝ) + 1) * τ)
  have hV_compl_sub : {ω | (fastSepDecomAlg X Δ ρ (M, ω)).val.isSome}ᶜ ⊆ Sblocksᶜ ∪
      ⋃ p ∈ (Cclose : Set (↥(X : Set (L2 d)) × ↥(X : Set (L2 d)))), BlockSep p.1 p.2 := by
    intro ω hω
    by_cases hS : ω ∈ Sblocks
    · right
      have hnot_cp : ¬ closePairsVerifyOk X τ
          (MetricPartition.iInf (fun j : Fin t =>
            (blockPartition X Δ ρ M j (ω j)).get (hS j))) := by
        intro hcp
        apply hω
        simp only [Set.mem_ofPred_eq, fastSepDecomAlg]
        have hS' : ∀ j : Fin (fastSepNumBlocks X.card ρ),
            (blockPartition X Δ ρ M j (ω j)).isSome = true := hS
        rw [dite_eq_left_of_eq_true (eq_true hS')]
        have hok : diameterVerifyOk Δ (MetricPartition.iInf (fun j : Fin t =>
            (blockPartition X Δ ρ M j (ω j)).get (hS j))) ∧
          closePairsVerifyOk X (Δ / (X.card : ℝ) ^ (10 : ℕ))
            (MetricPartition.iInf (fun j : Fin t =>
              (blockPartition X Δ ρ M j (ω j)).get (hS j))) := ⟨hdiam_ok ω hS, hcp⟩
        rw [ite_eq_left_iff.2 (fun h => absurd hok h)]
        rfl
      obtain ⟨x, y, hdist, hne⟩ := exists_close_separated_of_not_closePairsVerifyOk hτ_pos hnot_cp
      have hdist' : dist (x, y).1 (x, y).2 ≤ 2 * Real.sqrt d' * ((d' : ℝ) + 1) * τ := by
        simpa [d', n, Nat.cast_min] using hdist
      refine Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ (x, y), hdist'⟩) ?_
      exact (hBlockSep_iff ω hS x y).1 hne
    · exact Or.inl hS
  have hcp_prob : μB.real
      (⋃ p ∈ (Cclose : Set (↥(X : Set (L2 d)) × ↥(X : Set (L2 d)))), BlockSep p.1 p.2) ≤
      1 / (2 * (n : ℝ)) := by
    have hcard_C : (Cclose.card : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
      have h1 : Cclose.card ≤
        (Finset.univ : Finset (↥(X : Set (L2 d)) × ↥(X : Set (L2 d)))).card :=
        Finset.card_filter_le _ _
      have h2 : (Finset.univ : Finset (↥(X : Set (L2 d)) × ↥(X : Set (L2 d)))).card = n * n := by
        simp [n]
      have h3 : Cclose.card ≤ n ^ 2 := by rw [sq]; omega
      exact_mod_cast h3
    have hpair_ub : ∀ p ∈ Cclose,
        μB.real (BlockSep p.1 p.2) ≤ 121088 * Real.log n / (n : ℝ) ^ (17 / 2 : ℝ) := by
      intro p hp
      have hdist : dist p.1 p.2 ≤ 2 * Real.sqrt d' * ((d' : ℝ) + 1) * τ :=
        (Finset.mem_filter.1 hp).2
      have hd'_le : (d' : ℝ) ≤ (n : ℝ) := by exact_mod_cast min_le_right d n
      have hsd'_le : Real.sqrt d' ≤ Real.sqrt n := Real.sqrt_le_sqrt hd'_le
      have hdp1_le : (d' : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have h24 : 2 * Real.sqrt d' * ((d' : ℝ) + 1) ≤ 4 * Real.sqrt n * (n : ℝ) := by
        have : 0 ≤ Real.sqrt d' := Real.sqrt_nonneg d'
        nlinarith
      have hdist_div : dist p.1 p.2 / Δ ≤ 4 * Real.sqrt n * (n : ℝ) / (n : ℝ) ^ (10 : ℕ) := by
        have h1 : dist p.1 p.2 / Δ ≤ 2 * Real.sqrt d' * ((d' : ℝ) + 1) * (τ / Δ) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hdist hΔ.le
        have hτΔ : τ / Δ = 1 / (n : ℝ) ^ (10 : ℕ) := by
          simp only [τ]; field_simp [hΔ.ne']
        rw [hτΔ] at h1
        calc dist p.1 p.2 / Δ
            ≤ 2 * Real.sqrt d' * ((d' : ℝ) + 1) * (1 / (n : ℝ) ^ (10 : ℕ)) := h1
          _ ≤ (4 * Real.sqrt n * (n : ℝ)) * (1 / (n : ℝ) ^ (10 : ℕ)) :=
              mul_le_mul_of_nonneg_right h24 (by positivity)
          _ = 4 * Real.sqrt n * (n : ℝ) / (n : ℝ) ^ (10 : ℕ) := by ring
      have hpow_eq : Real.sqrt n * (n : ℝ) / (n : ℝ) ^ (10 : ℕ) = 1 / (n : ℝ) ^ (17 / 2 : ℝ) := by
        rw [div_eq_div_iff (by positivity) (by positivity), one_mul, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_add_one hn_pos.ne', ← Real.rpow_add hn_pos]
        congr 1; norm_num
      calc μB.real (BlockSep p.1 p.2)
          ≤ 88 * ((t : ℝ) * Real.sqrt b) * (dist p.1 p.2 / Δ) := hBlockSep_prob p.1 p.2
        _ ≤ 88 * (344 * Real.log n) * (4 * Real.sqrt n * (n : ℝ) / (n : ℝ) ^ (10 : ℕ)) :=
            mul_le_mul (by linarith) hdist_div (div_nonneg dist_nonneg hΔ.le) (by positivity)
        _ = 121088 * Real.log n * (Real.sqrt n * (n : ℝ) / (n : ℝ) ^ (10 : ℕ)) := by ring
        _ = 121088 * Real.log n / (n : ℝ) ^ (17 / 2 : ℝ) := by rw [hpow_eq]; ring
    have hlog_le_n : Real.log n ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    have h16_pow : (242176 : ℝ) ≤ (n : ℝ) ^ (9 / 2 : ℝ) := by
      have h1 : (242176 : ℝ) ≤ (16 : ℝ) ^ (9 / 2 : ℝ) := by
        have h16_4 : (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) := by norm_num
        have h49 : (16 : ℝ) ^ (9 / 2 : ℝ) = (4 : ℝ) ^ (9 : ℕ) := by
          rw [h16_4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h49]; norm_num
      exact h1.trans (Real.rpow_le_rpow (by norm_num) hn16 (by norm_num))
    calc μB.real (⋃ p ∈ (Cclose : Set (↥(X : Set (L2 d)) × ↥(X : Set (L2 d)))), BlockSep p.1 p.2)
        ≤ ∑ p ∈ Cclose, μB.real (BlockSep p.1 p.2) := measureReal_biUnion_finset_le Cclose _
      _ ≤ ∑ _p ∈ Cclose, (121088 * Real.log n / (n : ℝ) ^ (17 / 2 : ℝ)) :=
          Finset.sum_le_sum hpair_ub
      _ = (Cclose.card : ℝ) * (121088 * Real.log n / (n : ℝ) ^ (17 / 2 : ℝ)) := by simp
      _ ≤ (n : ℝ) ^ (2 : ℕ) * (121088 * (n : ℝ) / (n : ℝ) ^ (17 / 2 : ℝ)) :=
          mul_le_mul hcard_C (div_le_div_of_nonneg_right (by linarith) (by positivity))
            (by positivity) (by positivity)
      _ = 121088 / (n : ℝ) ^ (11 / 2 : ℝ) := by
          have hpow : (n : ℝ) ^ (17 / 2 : ℝ) =
              (n : ℝ) ^ (2 : ℕ) * (n : ℝ) * (n : ℝ) ^ (11 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add_one hn_pos.ne', ← Real.rpow_add hn_pos]
            congr 1; norm_num
          rw [hpow]
          field_simp [hn_pos.ne', (by positivity : (n : ℝ) ^ (11 / 2 : ℝ) ≠ 0)]
      _ ≤ 1 / (2 * (n : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hpow : (n : ℝ) ^ (11 / 2 : ℝ) = (n : ℝ) ^ (9 / 2 : ℝ) * (n : ℝ) := by
            rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
          rw [hpow]; nlinarith
  have hS_bound : (t : ℝ) * (n : ℝ) ^ (-5 : ℝ) ≤ 1 / (4 * (n : ℝ)) := by
    have ht_le_tsb : (t : ℝ) ≤ (t : ℝ) * Real.sqrt b := by
      have hsb1 : (1 : ℝ) ≤ Real.sqrt b := Real.one_le_sqrt.2 (by exact_mod_cast hb_pos)
      nlinarith [Nat.cast_nonneg (α := ℝ) t]
    have hlog_le_n : Real.log n ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    have ht_le : (t : ℝ) ≤ 344 * (n : ℝ) := by linarith
    have h688 : 4 * (344 * (n : ℝ)) * (n : ℝ) ≤ (n : ℝ) ^ (5 : ℕ) := by
      have h3 : (4096 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := by
        have h16_3 : (4096 : ℝ) = (16 : ℝ) ^ (3 : ℕ) := by norm_num
        rw [h16_3]; exact pow_le_pow_left₀ (by norm_num) hn16 3
      have h5 : (n : ℝ) ^ (5 : ℕ) = (n : ℝ) ^ (3 : ℕ) * ((n : ℝ) * (n : ℝ)) := by ring
      nlinarith only [h3, h5, hn_pos]
    have hpow5 : (n : ℝ) ^ (-5 : ℝ) = 1 / (n : ℝ) ^ (5 : ℕ) := by
      rw [Real.rpow_neg hn_pos.le, one_div, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hpow5]
    calc (t : ℝ) * (1 / (n : ℝ) ^ (5 : ℕ))
        ≤ (344 * (n : ℝ)) * (1 / (n : ℝ) ^ (5 : ℕ)) :=
          mul_le_mul_of_nonneg_right ht_le (by positivity)
      _ ≤ 1 / (4 * (n : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [h688]
  calc μB.real {ω | (fastSepDecomAlg X Δ ρ (M, ω)).val.isSome}ᶜ
      ≤ μB.real (Sblocksᶜ ∪
          ⋃ p ∈ (Cclose : Set (↥(X : Set (L2 d)) × ↥(X : Set (L2 d)))), BlockSep p.1 p.2) :=
        measureReal_mono hV_compl_sub
    _ ≤ μB.real Sblocksᶜ +
        μB.real (⋃ p ∈ (Cclose : Set (↥(X : Set (L2 d)) × ↥(X : Set (L2 d)))), BlockSep p.1 p.2) :=
        measureReal_union_le _ _
    _ ≤ 1 / (4 * (n : ℝ)) + 1 / (2 * (n : ℝ)) := by
        linarith only [hSblocks_fail, hS_bound, hcp_prob]
    _ = 3 / (4 * (n : ℝ)) := by ring

/-- Theorem 1.4 (`thm:fast-sep-decom`, `main.tex:511-516`, `1070-1222`):
for any $n$-point dataset $X \subseteq \ell_2^d$ ($d \ge 1$, $n \ge 16$), diameter bound
$\Delta > 0$, and $0 < \rho < 1$, `fastSepDecomAlg` is a Las Vegas separating-decomposition
algorithm succeeding with probability at least $1 - 1/n$, with conditioned separation quality
$O(\sqrt{\rho^{-1} \log n \log\log n})$ and deterministic worst-case real-RAM running time
$\tilde{O}(n^{1+\rho} + d^2 n)$. -/
theorem thm_fast_sep_decom {d : ℕ} (hd : 1 ≤ d) (X : Finset (L2 d)) (hn : 16 ≤ X.card)
    {Δ ρ : ℝ} (hΔ : 0 < Δ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let μ := fastSepMeasure d X.card Δ ρ
    IsLasVegasSepDecomp μ (fun s => (fastSepDecomAlg X Δ ρ s).val)
      (1 / (X.card : ℝ))
      (260000 * Real.sqrt (ρ⁻¹ * Real.log X.card * Real.log (Real.log X.card))) Δ ∧
    (∀ s, ((fastSepDecomAlg X Δ ρ s).steps : ℝ) ≤
      60000 * ((X.card : ℝ) ^ (1 + ρ) * (Real.log X.card) ^ 2 +
        (d : ℝ) ^ 2 * (X.card : ℝ) * Real.log X.card)) := by
  classical
  set n := X.card
  set d' := min d n
  set k := fastSepJLDim n
  set b := fastSepBlockSize n ρ
  set t := fastSepNumBlocks n ρ
  set Umax := fastSepMaxBalls n ρ
  set Δblock := Δ / (4 * Real.sqrt t)
  set τ : ℝ := Δ / (n : ℝ) ^ (10 : ℕ)
  have hd'_pos : 1 ≤ d' := le_min hd (by omega)
  have hk_pos : 0 < k := fastSepJLDim_pos n
  have hb_pos : 0 < b := fastSepBlockSize_pos n ρ
  have ht_pos : 0 < t := fastSepNumBlocks_pos n ρ
  have hkb : k ≤ t * b := fastSepJLDim_le_mul n ρ
  have hΔblock : 0 < Δblock := div_pos hΔ (by positivity)
  have hτ_pos : 0 < τ := div_pos hΔ (by positivity)
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hlogn_ge, hlln_ge, ⟨hk_lo, hk_hi⟩, hb_le_k, htsb_log, htsb_qual, hpow_le, hU_le⟩ :=
    fastSep_param_bounds hn hρ0 hρ1
  have hlogn_pos : 0 < Real.log n := by linarith
  -- Probability measures on the JL and block-carving factors.
  set μJL : Measure (Fin k → Fin d' → Bool) := uniformFinMeasure (Fin k → Fin d' → Bool)
  set μB1 : Measure (Fin Umax → Fin b → ℝ) := torusPiMeasure b Umax (2 * Δblock)
  set μB : Measure (Fin t → Fin Umax → Fin b → ℝ) := Measure.pi (fun _ : Fin t => μB1)
  set μ := fastSepMeasure d n Δ ρ
  have : Nonempty (Fin k → Fin d' → Bool) := inferInstance
  have : IsProbabilityMeasure μJL := isProbabilityMeasure_uniformFinMeasure _
  have : IsProbabilityMeasure μB1 := isProbabilityMeasure_torusPiMeasure b Umax (by positivity)
  have : IsProbabilityMeasure μB := inferInstance
  have hμ_eq : μ = μJL.prod μB := rfl
  have : IsProbabilityMeasure μ := by rw [hμ_eq]; infer_instance
  -- Step 1: JL good event `J` (`1/2 * dist x y ≤ dist (JL x) (JL y) ≤ 2 * dist x y`).
  let Jset : Finset (Fin k → Fin d' → Bool) :=
    Finset.univ.filter (fun M => ∀ x y : ↥(X : Set (L2 d)),
      ‖Cslib.Probability.signProjection M (gramSchmidtReduce X x - gramSchmidtReduce X y)‖ ^ 2 ∈
        Set.Icc ((1 / 4 : ℝ) * ‖gramSchmidtReduce X x - gramSchmidtReduce X y‖ ^ 2)
          ((7 / 4 : ℝ) * ‖gramSchmidtReduce X x - gramSchmidtReduce X y‖ ^ 2))
  have hJ_prob : 1 - (n : ℝ) ^ (-10 : ℝ) ≤ μJL.real (Jset : Set _) := by
    let e : Fin n ≃ ↥(X : Set (L2 d)) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
    let pts : Fin n → L2 d' := fun i => gramSchmidtReduce X (e i)
    have hk_jl : (4 + 2 * (10 : ℝ)) / ((3 / 4 : ℝ) ^ 2 / 2 - (3 / 4 : ℝ) ^ 3 / 3) * Real.log n ≤
        (k : ℝ) := by
      have hconst : (4 + 2 * (10 : ℝ)) / ((3 / 4 : ℝ) ^ 2 / 2 - (3 / 4 : ℝ) ^ 3 / 3) ≤ 171 := by
        norm_num
      nlinarith
    have hjl := Cslib.Probability.one_sub_rpow_le_dens_forall_norm_signProjection_sq_mem_Icc
      pts (ε := 3 / 4) (β := 10) (by norm_num) (by norm_num) hk_jl
    let J0 : Finset (Fin k → Fin d' → Bool) :=
      Finset.univ.filter (fun M => ∀ i j : Fin n,
        ‖Cslib.Probability.signProjection M (pts i - pts j)‖ ^ 2 ∈
          Set.Icc ((1 - 3 / 4 : ℝ) * ‖pts i - pts j‖ ^ 2)
            ((1 + 3 / 4 : ℝ) * ‖pts i - pts j‖ ^ 2))
    have hsub_fin : J0 ⊆ Jset := by
      intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, J0, Jset] at hM ⊢
      intro x y
      have hxy := hM (e.symm x) (e.symm y)
      simp only [pts, Equiv.apply_symm_apply] at hxy
      rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num,
        show (1 + 3 / 4 : ℝ) = 7 / 4 by norm_num] at hxy
      exact hxy
    rw [uniformFinMeasure_real_finset]
    have hmono : (Finset.dens J0 : ℝ) ≤ (Finset.dens Jset : ℝ) := by
      exact_mod_cast Finset.dens_mono hsub_fin
    exact hjl.trans hmono
  have hJ_dist : ∀ M ∈ Jset, ∀ x y : ↥(X : Set (L2 d)),
      (1 / 2 : ℝ) * dist x y ≤
        dist (Cslib.Probability.signProjection M (gramSchmidtReduce X x))
          (Cslib.Probability.signProjection M (gramSchmidtReduce X y)) ∧
      dist (Cslib.Probability.signProjection M (gramSchmidtReduce X x))
        (Cslib.Probability.signProjection M (gramSchmidtReduce X y)) ≤
        2 * dist x y := by
    intro M hM x y
    have hmem := (Finset.mem_filter.1 hM).2 x y
    rw [map_sub, ← dist_eq_norm, ← dist_eq_norm, dist_gramSchmidtReduce] at hmem
    have h1 : (1 / 4 : ℝ) * dist x y ^ 2 ≤
        dist (Cslib.Probability.signProjection M (gramSchmidtReduce X x))
          (Cslib.Probability.signProjection M (gramSchmidtReduce X y)) ^ 2 := hmem.1
    have h2 : dist (Cslib.Probability.signProjection M (gramSchmidtReduce X x))
        (Cslib.Probability.signProjection M (gramSchmidtReduce X y)) ^ 2 ≤
        (7 / 4 : ℝ) * dist x y ^ 2 := hmem.2
    have hd1 : 0 ≤ dist (Cslib.Probability.signProjection M (gramSchmidtReduce X x))
        (Cslib.Probability.signProjection M (gramSchmidtReduce X y)) := dist_nonneg
    have hd2 : 0 ≤ dist x y := dist_nonneg
    constructor <;> nlinarith
  -- Step 2: Per-block Las Vegas properties for every fixed `M` and `j : Fin t`.
  have hblock_spec := fun (M : Fin k → Fin d' → Bool) (j : Fin t) =>
    fastSep_block_spec (ρ := ρ) X hn hΔ M j
  -- Step 3: Fiberwise analysis of `fastSepDecomAlg` for fixed JL matrix `M`.
  let Sblocks : (Fin k → Fin d' → Bool) → Set (Fin t → Fin Umax → Fin b → ℝ) := fun M =>
    {ω | ∀ j : Fin t, (blockPartition X Δ ρ M j (ω j)).isSome}
  let Vfiber : (Fin k → Fin d' → Bool) → Set (Fin t → Fin Umax → Fin b → ℝ) := fun M =>
    {ω | (fastSepDecomAlg X Δ ρ (M, ω)).val.isSome}
  let SepFiber : (Fin k → Fin d' → Bool) → ↥(X : Set (L2 d)) → ↥(X : Set (L2 d)) →
      Set (Fin t → Fin Umax → Fin b → ℝ) := fun M x y =>
    {ω | ∃ P, (fastSepDecomAlg X Δ ρ (M, ω)).val = some P ∧ P.cluster x ≠ P.cluster y}
  let BlockSep : (Fin k → Fin d' → Bool) → ↥(X : Set (L2 d)) → ↥(X : Set (L2 d)) →
      Set (Fin t → Fin Umax → Fin b → ℝ) := fun M x y =>
    Sblocks M ∩ ⋃ j : Fin t,
      {ω | ∃ Pj, blockPartition X Δ ρ M j (ω j) = some Pj ∧ Pj.cluster x ≠ Pj.cluster y}
  have hSblocks_m : ∀ M, MeasurableSet (Sblocks M) := fun M => by
    have : Sblocks M = ⋂ j : Fin t,
        (fun ω : Fin t → Fin Umax → Fin b → ℝ => ω j) ⁻¹'
          {ωj | (blockPartition X Δ ρ M j ωj).isSome} := by
      ext ω; simp [Sblocks]
    rw [this]
    exact MeasurableSet.iInter (fun j => (hblock_spec M j).1.preimage (measurable_pi_apply j))
  have hBlockSep_m : ∀ M x y, MeasurableSet (BlockSep M x y) := fun M x y => by
    refine (hSblocks_m M).inter (MeasurableSet.iUnion (fun j => ?_))
    exact ((hblock_spec M j).2.2.1 x y).preimage (measurable_pi_apply j)
  have hBlockSep_iff : ∀ M ω (hS : ω ∈ Sblocks M) (x y : ↥(X : Set (L2 d))),
      (MetricPartition.iInf (fun j : Fin t =>
        (blockPartition X Δ ρ M j (ω j)).get (hS j))).cluster x ≠
      (MetricPartition.iInf (fun j : Fin t =>
        (blockPartition X Δ ρ M j (ω j)).get (hS j))).cluster y ↔ ω ∈ BlockSep M x y := by
    intro M ω hS x y
    dsimp only [BlockSep]
    rw [MetricPartition.cluster_ne_iff, MetricPartition.sameCluster_iInf]
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, hS, true_and]
    constructor
    · intro hnot
      push Not at hnot
      obtain ⟨j, hj⟩ := hnot
      refine ⟨j, (blockPartition X Δ ρ M j (ω j)).get (hS j), Option.some_get (hS j) |>.symm, ?_⟩
      exact (MetricPartition.cluster_ne_iff _).2 hj
    · rintro ⟨j, Pj, hPj, hne⟩ hall
      have hget : (blockPartition X Δ ρ M j (ω j)).get (hS j) = Pj := by
        rw [← Option.some_inj, Option.some_get, hPj]
      exact (MetricPartition.cluster_ne_iff _).1 hne (hget ▸ hall j)
  have hVfiber_m : ∀ M, MeasurableSet (Vfiber M) := fun M => by
    -- Express `Vfiber M` inside `Sblocks M` as a finite boolean combination of `BlockSep M x y`.
    let Dset : Set (Fin t → Fin Umax → Fin b → ℝ) :=
      ⋂ x : ↥(X : Set (L2 d)), ⋃ r : ↥(X : Set (L2 d)),
        (BlockSep M r x)ᶜ ∩
        ⋂ y : ↥(X : Set (L2 d)),
          if dist r y ≤ Δ / 2 then Set.univ else BlockSep M r y
    let CPset : Set (Fin t → Fin Umax → Fin b → ℝ) :=
      ⋂ j : Fin (d' + 1), ⋂ x : ↥(X : Set (L2 d)), ⋂ y : ↥(X : Set (L2 d)),
        if chanCell (2 * ((d' : ℝ) + 1) * τ) d' j (gramSchmidtReduce X x) =
            chanCell (2 * ((d' : ℝ) + 1) * τ) d' j (gramSchmidtReduce X y)
        then (BlockSep M x y)ᶜ else Set.univ
    have hV_eq : Vfiber M = Sblocks M ∩ (Dset ∩ CPset) := by
      ext ω
      simp only [Vfiber, Set.mem_ofPred_eq, Set.mem_inter_iff]
      unfold fastSepDecomAlg
      dsimp only
      by_cases hS : ω ∈ Sblocks M
      · have hS' : ∀ j : Fin (fastSepNumBlocks X.card ρ),
            (blockPartition X Δ ρ M j (ω j)).isSome = true := hS
        rw [dite_eq_left_of_eq_true (eq_true hS')]
        set P := MetricPartition.iInf (fun j : Fin t =>
          (blockPartition X Δ ρ M j (ω j)).get (hS j))
        have hD_iff : diameterVerifyOk Δ P ↔ ω ∈ Dset := by
          rw [diameterVerifyOk_iff]
          simp only [Dset, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_compl_iff]
          refine forall_congr' (fun x => exists_congr (fun r => ?_))
          have h1 : P.sameCluster r x ↔ ω ∉ BlockSep M r x := by
            rw [← not_iff_not, not_not, ← MetricPartition.cluster_ne_iff, hBlockSep_iff M ω hS r x]
          refine and_congr h1 (forall_congr' (fun y => ?_))
          by_cases hdist : dist r y ≤ Δ / 2
          · simp [hdist]
          · simp only [hdist, ↓reduceIte, imp_false]
            rw [← MetricPartition.cluster_ne_iff, hBlockSep_iff M ω hS r y]
        have hCP_iff : closePairsVerifyOk X (Δ / (X.card : ℝ) ^ (10 : ℕ)) P ↔ ω ∈ CPset := by
          rw [closePairsVerifyOk_iff]
          simp only [CPset, Set.mem_iInter]
          refine forall_congr' (fun j => forall_congr' (fun x => forall_congr' (fun y => ?_)))
          by_cases hcell : chanCell (2 * ((d' : ℝ) + 1) * τ) d' j (gramSchmidtReduce X x) =
              chanCell (2 * ((d' : ℝ) + 1) * τ) d' j (gramSchmidtReduce X y)
          · have hcell' :
                chanCell (2 * (((min d X.card : ℕ) : ℝ) + 1) * (Δ / (X.card : ℝ) ^ (10 : ℕ)))
                  (min d X.card) j (gramSchmidtReduce X x) =
                chanCell (2 * (((min d X.card : ℕ) : ℝ) + 1) * (Δ / (X.card : ℝ) ^ (10 : ℕ)))
                  (min d X.card) j (gramSchmidtReduce X y) := by
              simpa [d', τ, n] using hcell
            simp only [hcell, hcell', ↓reduceIte, true_imp_iff, Set.mem_compl_iff]
            rw [← not_iff_not, not_not, ← MetricPartition.cluster_ne_iff, hBlockSep_iff M ω hS x y]
          · have hcell' :
                chanCell (2 * (((min d X.card : ℕ) : ℝ) + 1) * (Δ / (X.card : ℝ) ^ (10 : ℕ)))
                  (min d X.card) j (gramSchmidtReduce X x) ≠
                chanCell (2 * (((min d X.card : ℕ) : ℝ) + 1) * (Δ / (X.card : ℝ) ^ (10 : ℕ)))
                  (min d X.card) j (gramSchmidtReduce X y) := by
              simpa [d', τ, n] using hcell
            simp only [hcell, hcell', ↓reduceIte, false_imp_iff, Set.mem_univ]
        by_cases hok : diameterVerifyOk Δ P ∧ closePairsVerifyOk X (Δ / (X.card : ℝ) ^ (10 : ℕ)) P
        · rw [ite_eq_left_iff.2 (fun h => absurd hok h)]
          simp only [Option.isSome_some, true_iff]
          exact ⟨hS, hD_iff.1 hok.1, hCP_iff.1 hok.2⟩
        · rw [ite_eq_right_iff.2 (fun h => absurd h hok)]
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
          rintro ⟨_, hD, hCP⟩
          exact hok ⟨hD_iff.2 hD, hCP_iff.2 hCP⟩
      · have hS' : ¬ ∀ j : Fin (fastSepNumBlocks X.card ρ),
            (blockPartition X Δ ρ M j (ω j)).isSome = true := hS
        rw [dite_eq_right_of_eq_false (eq_false hS')]
        simp [hS]
    rw [hV_eq]
    have hD_m : MeasurableSet Dset :=
      MeasurableSet.iInter (fun x => MeasurableSet.iUnion (fun r =>
        (hBlockSep_m M r x).compl.inter (MeasurableSet.iInter (fun y =>
          by split_ifs <;> first | exact MeasurableSet.univ | exact hBlockSep_m M r y))))
    have hCP_m : MeasurableSet CPset :=
      MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun x =>
        MeasurableSet.iInter (fun y =>
          by split_ifs <;> first | exact (hBlockSep_m M x y).compl | exact MeasurableSet.univ)))
    exact (hSblocks_m M).inter (hD_m.inter hCP_m)
  have hSepFiber_eq : ∀ M x y, SepFiber M x y = Vfiber M ∩ BlockSep M x y := by
    intro M x y
    ext ω
    simp only [SepFiber, Vfiber, Set.mem_ofPred_eq, Set.mem_inter_iff]
    unfold fastSepDecomAlg
    dsimp only
    by_cases hS : ω ∈ Sblocks M
    · have hS' : ∀ j : Fin (fastSepNumBlocks X.card ρ),
          (blockPartition X Δ ρ M j (ω j)).isSome = true := hS
      rw [dite_eq_left_of_eq_true (eq_true hS')]
      set P := MetricPartition.iInf (fun j : Fin t =>
        (blockPartition X Δ ρ M j (ω j)).get (hS j))
      by_cases hok : diameterVerifyOk Δ P ∧ closePairsVerifyOk X (Δ / (X.card : ℝ) ^ (10 : ℕ)) P
      · rw [ite_eq_left_iff.2 (fun h => absurd hok h)]
        simp only [Option.some.injEq, exists_eq_left', Option.isSome_some, true_and]
        exact hBlockSep_iff M ω hS x y
      · rw [ite_eq_right_iff.2 (fun h => absurd h hok)]
        simp
    · have hS' : ¬ ∀ j : Fin (fastSepNumBlocks X.card ρ),
          (blockPartition X Δ ρ M j (ω j)).isSome = true := hS
      rw [dite_eq_right_of_eq_false (eq_false hS')]
      simp
  have hSepFiber_m : ∀ M x y, MeasurableSet (SepFiber M x y) := fun M x y => by
    rw [hSepFiber_eq M x y]; exact (hVfiber_m M).inter (hBlockSep_m M x y)
  -- Fiberwise probability bounds on `Sblocks M`, `BlockSep M x y`, and `Vfiber M`.
  have hSblocks_fail : ∀ M, μB.real (Sblocks M)ᶜ ≤ (t : ℝ) * (n : ℝ) ^ (-5 : ℝ) := by
    intro M
    have hsub : (Sblocks M)ᶜ ⊆ ⋃ j : Fin t,
        (fun ω : Fin t → Fin Umax → Fin b → ℝ => ω j) ⁻¹'
          {ωj | (blockPartition X Δ ρ M j ωj).isSome}ᶜ := by
      intro ω hω
      simp only [Sblocks, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨j, hj⟩ := hω
      exact Set.mem_iUnion.2 ⟨j, hj⟩
    calc μB.real (Sblocks M)ᶜ
        ≤ μB.real (⋃ j : Fin t, (fun ω : Fin t → Fin Umax → Fin b → ℝ => ω j) ⁻¹'
            {ωj | (blockPartition X Δ ρ M j ωj).isSome}ᶜ) := measureReal_mono hsub
      _ ≤ ∑ j : Fin t, μB.real ((fun ω : Fin t → Fin Umax → Fin b → ℝ => ω j) ⁻¹'
            {ωj | (blockPartition X Δ ρ M j ωj).isSome}ᶜ) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : Fin t, (n : ℝ) ^ (-5 : ℝ) := Finset.sum_le_sum (fun j _ => by
            have hmp := measurePreserving_eval (fun _ : Fin t => μB1) j
            have hcomp_m := (hblock_spec M j).1.compl
            rw [Measure.real, hmp.measure_preimage hcomp_m.nullMeasurableSet, ← Measure.real,
              probReal_compl_eq_one_sub (hblock_spec M j).1]
            linarith [(hblock_spec M j).2.1])
      _ = (t : ℝ) * (n : ℝ) ^ (-5 : ℝ) := by simp
  have hBlockSep_prob : ∀ M ∈ Jset, ∀ x y : ↥(X : Set (L2 d)),
      μB.real (BlockSep M x y) ≤ 88 * ((t : ℝ) * Real.sqrt b) * (dist x y / Δ) := by
    intro M hM x y
    let fx := Cslib.Probability.signProjection M (gramSchmidtReduce X x)
    let fy := Cslib.Probability.signProjection M (gramSchmidtReduce X y)
    have hsub : BlockSep M x y ⊆ ⋃ j : Fin t,
        (fun ω : Fin t → Fin Umax → Fin b → ℝ => ω j) ⁻¹'
          {ωj | ∃ Pj, blockPartition X Δ ρ M j ωj = some Pj ∧ Pj.cluster x ≠ Pj.cluster y} :=
      Set.inter_subset_right
    have hsum_j : μB.real (BlockSep M x y) ≤
        ∑ j : Fin t, 11 * Real.sqrt b *
          (dist (extractBlock k b t j fx) (extractBlock k b t j fy) / Δblock) := by
      calc μB.real (BlockSep M x y)
          ≤ μB.real (⋃ j : Fin t, (fun ω : Fin t → Fin Umax → Fin b → ℝ => ω j) ⁻¹'
              {ωj | ∃ Pj, blockPartition X Δ ρ M j ωj = some Pj ∧
                Pj.cluster x ≠ Pj.cluster y}) := measureReal_mono hsub
        _ ≤ ∑ j : Fin t, μB.real ((fun ω : Fin t → Fin Umax → Fin b → ℝ => ω j) ⁻¹'
              {ωj | ∃ Pj, blockPartition X Δ ρ M j ωj = some Pj ∧
                Pj.cluster x ≠ Pj.cluster y}) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ j : Fin t, 11 * Real.sqrt b *
              (dist (extractBlock k b t j fx) (extractBlock k b t j fy) / Δblock) :=
            Finset.sum_le_sum (fun j _ => by
              have hmp := measurePreserving_eval (fun _ : Fin t => μB1) j
              rw [Measure.real,
                hmp.measure_preimage ((hblock_spec M j).2.2.1 x y).nullMeasurableSet,
                ← Measure.real]
              exact (hblock_spec M j).2.2.2.2 x y)
    have hcs := sum_dist_extractBlock_le hb_pos hkb fx fy
    have hjl_ub : dist fx fy ≤ 2 * dist x y := (hJ_dist M hM x y).2
    have hfactor : ∑ j : Fin t, 11 * Real.sqrt b *
          (dist (extractBlock k b t j fx) (extractBlock k b t j fy) / Δblock) =
        (11 * Real.sqrt b / Δblock) *
          ∑ j : Fin t, dist (extractBlock k b t j fx) (extractBlock k b t j fy) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hfactor] at hsum_j
    have hcoeff : 11 * Real.sqrt b / Δblock * (Real.sqrt t * (2 * dist x y)) =
        88 * ((t : ℝ) * Real.sqrt b) * (dist x y / Δ) := by
      have hst_sq : (Real.sqrt t) ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
      have hst_ne : Real.sqrt t ≠ 0 := by positivity
      simp only [Δblock]
      field_simp [hΔ.ne', hst_ne]
      rw [hst_sq]
      ring
    have hprod_le : (11 * Real.sqrt b / Δblock) *
          (∑ j : Fin t, dist (extractBlock k b t j fx) (extractBlock k b t j fy)) ≤
        (11 * Real.sqrt b / Δblock) * (Real.sqrt t * (2 * dist x y)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hcs.trans (mul_le_mul_of_nonneg_left hjl_ub (Real.sqrt_nonneg t))
    linarith
  have hVfiber_fail_J : ∀ M ∈ Jset, μB.real (Vfiber M)ᶜ ≤ 3 / (4 * (n : ℝ)) := fun M hM =>
    fastSep_fiber_fail X hn hΔ hρ0 hρ1 M (fun x y => (hJ_dist M hM x y).1)
      (hBlockSep_iff M) (hSblocks_fail M) (hBlockSep_prob M hM)
  -- Step 4: Discrete-product measurability and finite-sum evaluation on `μ = μJL.prod μB`.
  have hprod_meas : ∀ (E : Set ((Fin k → Fin d' → Bool) × (Fin t → Fin Umax → Fin b → ℝ))),
      (∀ M, MeasurableSet {ω | (M, ω) ∈ E}) → MeasurableSet E := by
    intro E hE
    have heq : E = ⋃ M : Fin k → Fin d' → Bool, ({M} : Set _) ×ˢ {ω | (M, ω) ∈ E} := by
      ext ⟨M, ω⟩; simp
    rw [heq]
    exact MeasurableSet.iUnion (fun M => (measurableSet_singleton M).prod (hE M))
  have hprod_real : ∀ (E : Set ((Fin k → Fin d' → Bool) × (Fin t → Fin Umax → Fin b → ℝ))),
      (∀ M, MeasurableSet {ω | (M, ω) ∈ E}) →
      μ.real E = (Fintype.card (Fin k → Fin d' → Bool) : ℝ)⁻¹ *
        ∑ M : Fin k → Fin d' → Bool, μB.real {ω | (M, ω) ∈ E} := by
    intro E hE
    have hEm := hprod_meas E hE
    rw [Measure.real, hμ_eq, Measure.prod_apply hEm]
    have hlint : ∫⁻ M, μB (Prod.mk M ⁻¹' E) ∂μJL =
        (Fintype.card (Fin k → Fin d' → Bool) : ℝ≥0∞)⁻¹ *
          ∑ M : Fin k → Fin d' → Bool, μB {ω | (M, ω) ∈ E} :=
      lintegral_uniformFinMeasure _
    rw [hlint, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
    rfl
  -- Step 5: Assemble `IsLasVegasSepDecomp` and the worst-case real-RAM step bound!
  set V := {s | (fastSepDecomAlg X Δ ρ s).val.isSome}
  have hV_meas : MeasurableSet V := hprod_meas V hVfiber_m
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin k → Fin d' → Bool) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hJ_le1 : (Jset.card : ℝ) / (Fintype.card (Fin k → Fin d' → Bool) : ℝ) ≤ 1 := by
    rw [div_le_one hcard_pos]; exact_mod_cast Finset.card_le_univ Jset
  have hJc_le : (Jsetᶜ.card : ℝ) / (Fintype.card (Fin k → Fin d' → Bool) : ℝ) ≤
      (n : ℝ) ^ (-10 : ℝ) := by
    have hcompl_card : (Jsetᶜ.card : ℝ) =
        (Fintype.card (Fin k → Fin d' → Bool) : ℝ) - (Jset.card : ℝ) := by
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ Jset)]
    have hJ_dens : (Jset.card : ℝ) / (Fintype.card (Fin k → Fin d' → Bool) : ℝ) =
        μJL.real (Jset : Set _) := by
      rw [uniformFinMeasure_real_finset, Finset.dens_eq_card_div_card]; push_cast; rfl
    rw [hcompl_card, sub_div, div_self hcard_pos.ne', hJ_dens]
    linarith only [hJ_prob]
  have hV_fail : μ.real Vᶜ ≤ 1 / (n : ℝ) := by
    have hVc_f : ∀ M, MeasurableSet {ω | (M, ω) ∈ Vᶜ} := fun M => (hVfiber_m M).compl
    rw [hprod_real Vᶜ hVc_f]
    have hsplit : ∑ M : Fin k → Fin d' → Bool, μB.real {ω | (M, ω) ∈ Vᶜ} =
        ∑ M ∈ Jset, μB.real (Vfiber M)ᶜ + ∑ M ∈ Jsetᶜ, μB.real (Vfiber M)ᶜ := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
      rfl
    rw [hsplit]
    have hsum1 : ∑ M ∈ Jset, μB.real (Vfiber M)ᶜ ≤
        (Jset.card : ℝ) * (3 / (4 * (n : ℝ))) := by
      calc ∑ M ∈ Jset, μB.real (Vfiber M)ᶜ
          ≤ ∑ _M ∈ Jset, (3 / (4 * (n : ℝ))) := Finset.sum_le_sum hVfiber_fail_J
        _ = (Jset.card : ℝ) * (3 / (4 * (n : ℝ))) := by simp
    have hsum2 : ∑ M ∈ Jsetᶜ, μB.real (Vfiber M)ᶜ ≤ (Jsetᶜ.card : ℝ) := by
      calc ∑ M ∈ Jsetᶜ, μB.real (Vfiber M)ᶜ
          ≤ ∑ _M ∈ Jsetᶜ, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by simp)
        _ = (Jsetᶜ.card : ℝ) := by simp
    have hn10_le : (n : ℝ) ^ (-10 : ℝ) ≤ 1 / (4 * (n : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
      refine inv_anti₀ (by positivity) ?_
      have h1 : (4 : ℝ) * (n : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
        rw [sq]; nlinarith only [hn16]
      have h2 : (n : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (10 : ℕ) :=
        pow_le_pow_right₀ (by linarith only [hn16]) (by omega)
      exact h1.trans h2
    calc (Fintype.card (Fin k → Fin d' → Bool) : ℝ)⁻¹ *
          (∑ M ∈ Jset, μB.real (Vfiber M)ᶜ + ∑ M ∈ Jsetᶜ, μB.real (Vfiber M)ᶜ)
        ≤ (Fintype.card (Fin k → Fin d' → Bool) : ℝ)⁻¹ *
          ((Jset.card : ℝ) * (3 / (4 * (n : ℝ))) + (Jsetᶜ.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (inv_nonneg.2 hcard_pos.le)
      _ = ((Jset.card : ℝ) / (Fintype.card (Fin k → Fin d' → Bool) : ℝ)) * (3 / (4 * (n : ℝ))) +
          (Jsetᶜ.card : ℝ) / (Fintype.card (Fin k → Fin d' → Bool) : ℝ) := by
          field_simp [hcard_pos.ne']
      _ ≤ 1 * (3 / (4 * (n : ℝ))) + 1 / (4 * (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_right hJ_le1
            (by positivity : (0 : ℝ) ≤ 3 / (4 * (n : ℝ)))
          linarith only [h1, hJc_le, hn10_le]
      _ = 1 / (n : ℝ) := by ring
  have hV_prob : 1 - 1 / (n : ℝ) ≤ μ.real V := by
    have hcomp := probReal_compl_eq_one_sub (μ := μ) hV_meas
    linarith only [hcomp, hV_fail]
  have hV_half : (1 / 2 : ℝ) ≤ μ.real V := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith only [hn16]
    linarith only [hV_prob, this]
  have hsep_meas : ∀ x y : ↥(X : Set (L2 d)),
      MeasurableSet {s | ∃ P, (fastSepDecomAlg X Δ ρ s).val = some P ∧
        P.cluster x ≠ P.cluster y} :=
    fun x y => hprod_meas _ (fun M => hSepFiber_m M x y)
  have hsome : ∀ s P, (fastSepDecomAlg X Δ ρ s).val = some P →
      diameterVerifyOk Δ P ∧ closePairsVerifyOk X τ P := by
    intro s P hP
    unfold fastSepDecomAlg at hP
    dsimp only at hP
    by_cases hblocks : ∀ j : Fin (fastSepNumBlocks X.card ρ),
        (blockPartition X Δ ρ s.1 j (s.2 j)).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hblocks)] at hP
      set Q := MetricPartition.iInf (fun j : Fin (fastSepNumBlocks X.card ρ) =>
        (blockPartition X Δ ρ s.1 j (s.2 j)).get (hblocks j))
      by_cases hok : diameterVerifyOk Δ Q ∧ closePairsVerifyOk X (Δ / (X.card : ℝ) ^ (10 : ℕ)) Q
      · rw [ite_eq_left_iff.2 (fun h => absurd hok h)] at hP
        simp only [Option.some.injEq] at hP
        subst hP
        exact hok
      · rw [ite_eq_right_iff.2 (fun h => absurd h hok)] at hP
        simp at hP
    · rw [dite_eq_right_of_eq_false (eq_false hblocks)] at hP
      simp at hP
  refine ⟨⟨hΔ, hV_meas, hV_prob, fun s P hP => isBounded_of_diameterVerifyOk (hsome s P hP).1,
    hsep_meas, ?_⟩, ?_⟩
  · -- Conditioned separation probability.
    intro x y
    set Esep := {s | ∃ P, (fastSepDecomAlg X Δ ρ s).val = some P ∧ P.cluster x ≠ P.cluster y}
    have hEsep_sub : Esep ⊆ V := by intro s ⟨P, hP, _⟩; simp [V, hP]
    have hcond_eq : (μ[|V]).real Esep = μ.real Esep / μ.real V := by
      rw [Measure.real, cond_apply hV_meas, Set.inter_eq_right.2 hEsep_sub,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← Measure.real, ← Measure.real, inv_mul_eq_div]
    by_cases hclose : dist x y ≤ τ
    · -- Close pairs are NEVER separated on `V` due to Chan's close-pairs verification.
      have hempty : Esep = ∅ := by
        ext s
        simp only [Esep, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro P hP hne
        exact ((MetricPartition.cluster_ne_iff P).1 hne)
          (sameCluster_of_closePairsVerifyOk_of_dist_le hτ_pos (hsome s P hP).2 hclose)
      rw [hcond_eq, hempty, measureReal_empty, zero_div]
      positivity
    · push Not at hclose
      have hEsep_le : μ.real Esep ≤ (88 * ((t : ℝ) * Real.sqrt b) + 1) * (dist x y / Δ) := by
        rw [hprod_real Esep (fun M => hSepFiber_m M x y)]
        change (Fintype.card (Fin k → Fin d' → Bool) : ℝ)⁻¹ *
            ∑ M : Fin k → Fin d' → Bool, μB.real (SepFiber M x y) ≤ _
        have hsplit : ∑ M : Fin k → Fin d' → Bool, μB.real (SepFiber M x y) =
            ∑ M ∈ Jset, μB.real (SepFiber M x y) + ∑ M ∈ Jsetᶜ, μB.real (SepFiber M x y) := by
          rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        rw [hsplit]
        have hsum1 : ∑ M ∈ Jset, μB.real (SepFiber M x y) ≤
            (Jset.card : ℝ) * (88 * ((t : ℝ) * Real.sqrt b) * (dist x y / Δ)) := by
          calc ∑ M ∈ Jset, μB.real (SepFiber M x y)
              ≤ ∑ _M ∈ Jset, (88 * ((t : ℝ) * Real.sqrt b) * (dist x y / Δ)) :=
                Finset.sum_le_sum (fun M hM => by
                  have hsub : SepFiber M x y ⊆ BlockSep M x y := by
                    rw [hSepFiber_eq]; exact Set.inter_subset_right
                  exact (measureReal_mono hsub).trans (hBlockSep_prob M hM x y))
            _ = (Jset.card : ℝ) * (88 * ((t : ℝ) * Real.sqrt b) * (dist x y / Δ)) := by simp
        have hsum2 : ∑ M ∈ Jsetᶜ, μB.real (SepFiber M x y) ≤ (Jsetᶜ.card : ℝ) := by
          calc ∑ M ∈ Jsetᶜ, μB.real (SepFiber M x y)
              ≤ ∑ _M ∈ Jsetᶜ, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by simp)
            _ = (Jsetᶜ.card : ℝ) := by simp
        have hn10_lt : (n : ℝ) ^ (-10 : ℝ) ≤ dist x y / Δ := by
          have h1 : τ / Δ = (n : ℝ) ^ (-10 : ℝ) := by
            simp only [τ]
            rw [div_div, mul_comm, ← div_div, div_self hΔ.ne', one_div,
              Real.rpow_neg hn_pos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]
          rw [← h1]
          exact div_le_div_of_nonneg_right hclose.le hΔ.le
        calc (Fintype.card (Fin k → Fin d' → Bool) : ℝ)⁻¹ *
              (∑ M ∈ Jset, μB.real (SepFiber M x y) + ∑ M ∈ Jsetᶜ, μB.real (SepFiber M x y))
            ≤ (Fintype.card (Fin k → Fin d' → Bool) : ℝ)⁻¹ *
              ((Jset.card : ℝ) * (88 * ((t : ℝ) * Real.sqrt b) * (dist x y / Δ)) +
                (Jsetᶜ.card : ℝ)) :=
              mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (inv_nonneg.2 hcard_pos.le)
          _ = ((Jset.card : ℝ) / (Fintype.card (Fin k → Fin d' → Bool) : ℝ)) *
                (88 * ((t : ℝ) * Real.sqrt b) * (dist x y / Δ)) +
              (Jsetᶜ.card : ℝ) / (Fintype.card (Fin k → Fin d' → Bool) : ℝ) := by
              field_simp [hcard_pos.ne']
          _ ≤ 1 * (88 * ((t : ℝ) * Real.sqrt b) * (dist x y / Δ)) + dist x y / Δ := by
              have h1 := mul_le_mul_of_nonneg_right hJ_le1
                (by positivity : 0 ≤ 88 * ((t : ℝ) * Real.sqrt b) * (dist x y / Δ))
              linarith only [h1, hJc_le, hn10_lt]
          _ = (88 * ((t : ℝ) * Real.sqrt b) + 1) * (dist x y / Δ) := by ring
      rw [hcond_eq]
      have hdiv_le : μ.real Esep / μ.real V ≤ 2 * μ.real Esep := by
        have hV_pos : 0 < μ.real V := by linarith only [hV_half]
        have hnn : 0 ≤ μ.real Esep := measureReal_nonneg
        rw [div_le_iff₀ hV_pos]
        nlinarith only [hV_half, hnn]
      have htsb_ge1 : (1 : ℝ) ≤ (t : ℝ) * Real.sqrt b := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
        have hsb1 : (1 : ℝ) ≤ Real.sqrt b :=
          Real.one_le_sqrt.2 (by exact_mod_cast hb_pos)
        nlinarith only [ht1, hsb1]
      have hcoeff : 2 * (88 * ((t : ℝ) * Real.sqrt b) + 1) ≤
          260000 * Real.sqrt (ρ⁻¹ * Real.log n * Real.log (Real.log n)) := by
        linarith only [htsb_qual, htsb_ge1]
      calc μ.real Esep / μ.real V
          ≤ 2 * ((88 * ((t : ℝ) * Real.sqrt b) + 1) * (dist x y / Δ)) := by
            linarith only [hdiv_le, hEsep_le]
        _ = (2 * (88 * ((t : ℝ) * Real.sqrt b) + 1)) * (dist x y / Δ) := by ring
        _ ≤ (260000 * Real.sqrt (ρ⁻¹ * Real.log n * Real.log (Real.log n))) * (dist x y / Δ) :=
            mul_le_mul_of_nonneg_right hcoeff (div_nonneg dist_nonneg hΔ.le)
  · -- Deterministic worst-case real-RAM step count `≤ 60000 * (n^{1+ρ} (log n)^2 + d^2 n log n)`.
    exact fastSepDecomAlg_steps_le hd X hn hρ0 hρ1

end Papers.arxiv_2608_22488
