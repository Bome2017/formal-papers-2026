module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Cristi, Matteo Russo, Jiechen Zhang,
   "Moment Ambiguity and the Limits of Robust Stochastic Optimization", arXiv:2609.31090 (v3),
   https://arxiv.org/abs/2609.31090v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31090.ProphetOrderStat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Prophet Hard Instances: Doubling Block Partition and Order-Statistic Benchmarks

This module constructs the doubling block partition and switching binary-separator product
instances `\mathcal{I}_t` for `\label{thm:prophet}` (`sections/prophet.tex` and
`figures/prophet_hard_instances.tex`) of `arXiv:2609.31090v3` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_31090.prophetBlockBase`,
  `Papers.arxiv_2609_31090.prophetUpperConst`,
  `Papers.arxiv_2609_31090.prophetMinHorizon`: explicit block base `N_r`, upper-bound constant
  `b_r`, and minimum horizon `m_0(r)` from `\label{thm:prophet}`.
* `Papers.arxiv_2609_31090.prophetBlockSize`, `Papers.arxiv_2609_31090.prophetBlockStart`,
  `Papers.arxiv_2609_31090.prophetBlockIdx`, `Papers.arxiv_2609_31090.prophetNumBlocks`:
  doubling block sizes `n_j = N_r * 2^j`, start offsets, coordinate-to-block indexing, and
  block count `L`.
* `Papers.arxiv_2609_31090.prophetInst`: block-switching product instance `\mathcal{I}_t`
  using `binaryNu` on blocks `0..t`, `binaryMu` on blocks `(t+1)..(L-1)`, and `Measure.dirac 0`
  on padding coordinates.
* `Papers.arxiv_2609_31090.prophet_block_tail_integral`,
  `Papers.arxiv_2609_31090.prophetInst_block_benchmark_ge`: blockwise tail expectation upper
  bound and order-statistic benchmark lower bound.

## Source correspondence

* `sections/prophet.tex` and `figures/prophet_hard_instances.tex` in `arXiv:2609.31090v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_31090

open MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Explicit Constants for the Prophet Impossibility Construction -/

/-- Base block size `N_r := ⌈max {6, 2r, 1 / κ_r}⌉` from the proof of `\label{thm:prophet}`. -/
noncomputable def prophetBlockBase (r : ℕ) : ℕ :=
  Nat.ceil (max (6 : ℝ) (max (2 * (r : ℝ)) (1 / kappaOrderStat r)))

/-- Definitional unfolding of `prophetBlockBase`. -/
theorem prophetBlockBase_def (r : ℕ) :
    prophetBlockBase r =
      Nat.ceil (max (6 : ℝ) (max (2 * (r : ℝ)) (1 / kappaOrderStat r))) := by rfl

/-- `6 ≤ prophetBlockBase r`. -/
theorem six_le_prophetBlockBase (r : ℕ) : 6 ≤ prophetBlockBase r := by
  rw [prophetBlockBase_def]
  have hle : (6 : ℝ) ≤ max (6 : ℝ) (max (2 * (r : ℝ)) (1 / kappaOrderStat r)) := le_max_left _ _
  exact_mod_cast hle.trans (Nat.le_ceil _)

/-- `2 * r ≤ prophetBlockBase r`. -/
theorem two_mul_le_prophetBlockBase (r : ℕ) : 2 * r ≤ prophetBlockBase r := by
  rw [prophetBlockBase_def]
  have hle : (2 * (r : ℝ)) ≤ max (6 : ℝ) (max (2 * (r : ℝ)) (1 / kappaOrderStat r)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact_mod_cast hle.trans (Nat.le_ceil _)

/-- Strict positivity `0 < prophetBlockBase r`. -/
theorem prophetBlockBase_pos (r : ℕ) : 0 < prophetBlockBase r := by
  have := six_le_prophetBlockBase r; omega

/-- Explicit upper-bound constant `b_r` in `\label{thm:prophet}`. -/
noncomputable def prophetUpperConst (r : ℕ) : ℝ :=
  let N : ℝ := prophetBlockBase r
  let A : ℝ := 6 * N + 3 + 12 / N
  4 * A * Real.log 2 / (3 * kappaOrderStat r * N)

/-- Definitional unfolding of `prophetUpperConst`. -/
theorem prophetUpperConst_def (r : ℕ) :
    prophetUpperConst r =
      let N : ℝ := prophetBlockBase r
      let A : ℝ := 6 * N + 3 + 12 / N
      4 * A * Real.log 2 / (3 * kappaOrderStat r * N) := by rfl

/-- Strict positivity `0 < prophetUpperConst r`. -/
@[simp]
theorem prophetUpperConst_pos (r : ℕ) : 0 < prophetUpperConst r := by
  rw [prophetUpperConst_def]
  have hN : (0 : ℝ) < prophetBlockBase r := Nat.cast_pos.mpr (prophetBlockBase_pos r)
  have hA : 0 < 6 * (prophetBlockBase r : ℝ) + 3 + 12 / (prophetBlockBase r : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0 < kappaOrderStat r := kappaOrderStat_pos r
  positivity

/-- Explicit minimum horizon `m_0(r) := max {r, 2, 4 N_r^2}` in `\label{thm:prophet}`. -/
noncomputable def prophetMinHorizon (r : ℕ) : ℕ :=
  max r (max 2 (4 * (prophetBlockBase r) ^ 2))

/-- Definitional unfolding of `prophetMinHorizon`. -/
theorem prophetMinHorizon_def (r : ℕ) :
    prophetMinHorizon r = max r (max 2 (4 * (prophetBlockBase r) ^ 2)) := by rfl

/-- `max r 2 ≤ prophetMinHorizon r`. -/
theorem max_le_prophetMinHorizon (r : ℕ) : max r 2 ≤ prophetMinHorizon r := by
  rw [prophetMinHorizon_def]
  exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))

/-- `4 * (prophetBlockBase r)^2 ≤ prophetMinHorizon r`. -/
theorem four_mul_sq_le_prophetMinHorizon (r : ℕ) :
    4 * (prophetBlockBase r) ^ 2 ≤ prophetMinHorizon r := by
  rw [prophetMinHorizon_def]
  exact (le_max_right _ _).trans (le_max_right _ _)

/-! ### Shared Prefix-Invariance Helper -/

/-- Prefix marginal invariance: functions depending only on coordinates satisfying `p` have equal
expectations under product measures agreeing on `p`. -/
theorem integral_eq_of_eq_on_prefix {m : ℕ} (p : Fin m → Prop)
    {ψ₁ ψ₂ : Fin m → Measure ℝ}
    (hprob₁ : ∀ i : Fin m, IsProbabilityMeasure (ψ₁ i))
    (hprob₂ : ∀ i : Fin m, IsProbabilityMeasure (ψ₂ i))
    (heq_m : ∀ s : Fin m, p s → ψ₁ s = ψ₂ s)
    {g : (Fin m → ℝ) → ℝ} (hg_dep : ∀ z₁ z₂ : Fin m → ℝ, (∀ s, p s → z₁ s = z₂ s) → g z₁ = g z₂) :
    ∫ z : Fin m → ℝ, g z ∂Measure.pi ψ₁ = ∫ z : Fin m → ℝ, g z ∂Measure.pi ψ₂ := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) p
  let g₀ : ({s : Fin m // p s} → ℝ) → ℝ := fun u ↦ g (fun s ↦ if h : p s then u ⟨s, h⟩ else 0)
  have hg_eq : ∀ z : Fin m → ℝ, g z = g₀ (e z).1 * (fun _ : {s : Fin m // ¬ p s} → ℝ ↦ (1 : ℝ))
      (e z).2 := fun z ↦ by
    rw [mul_one]; refine hg_dep z _ fun s hs ↦ ?_
    rw [MeasurableEquiv.piEquivPiSubtypeProd_apply]; simp [hs]
  have hpi_eval : ∀ (ψ : Fin m → Measure ℝ), (∀ i : Fin m, IsProbabilityMeasure (ψ i)) →
      ∫ z : Fin m → ℝ, g z ∂Measure.pi ψ =
        ∫ u : {s : Fin m // p s} → ℝ, g₀ u ∂Measure.pi fun s : {s : Fin m // p s} ↦ ψ s.1 := by
    intro ψ _
    have _ : IsProbabilityMeasure (Measure.pi fun s : {s : Fin m // ¬ p s} ↦ ψ s.1) :=
      inferInstance
    have hmp := measurePreserving_piEquivPiSubtypeProd ψ p
    calc ∫ z : Fin m → ℝ, g z ∂Measure.pi ψ
        = ∫ z : Fin m → ℝ, g₀ (e z).1 * (1 : ℝ) ∂Measure.pi ψ := by simp_rw [hg_eq]
      _ = ∫ w : ({s : Fin m // p s} → ℝ) × ({s : Fin m // ¬ p s} → ℝ),
            g₀ w.1 * (fun _ : {s : Fin m // ¬ p s} → ℝ ↦ (1 : ℝ)) w.2
            ∂((Measure.pi fun s : {s : Fin m // p s} ↦ ψ s.1).prod
              (Measure.pi fun s : {s : Fin m // ¬ p s} ↦ ψ s.1)) :=
          hmp.integral_comp' (fun w ↦ g₀ w.1 * (1 : ℝ))
      _ = (∫ u : {s : Fin m // p s} → ℝ, g₀ u ∂Measure.pi fun s : {s : Fin m // p s} ↦ ψ s.1) *
            ∫ _ : {s : Fin m // ¬ p s} → ℝ, (1 : ℝ)
              ∂Measure.pi fun s : {s : Fin m // ¬ p s} ↦ ψ s.1 :=
          integral_prod_mul g₀ (fun _ ↦ (1 : ℝ))
      _ = ∫ u : {s : Fin m // p s} → ℝ, g₀ u ∂Measure.pi fun s : {s : Fin m // p s} ↦ ψ s.1 := by
          simp
  rw [hpi_eval ψ₁ hprob₁, hpi_eval ψ₂ hprob₂]
  have hmeas_sub : (fun s : {s : Fin m // p s} ↦ ψ₁ s.1) = fun s ↦ ψ₂ s.1 :=
    funext fun s ↦ heq_m s.1 s.2
  rw [hmeas_sub]

/-! ### Doubling Block Partition and Switching Hard Instances -/

/-- Size `n_j = N_r * 2^j` of the `j`-th doubling block (`0`-based). -/
noncomputable def prophetBlockSize (r j : ℕ) : ℕ :=
  prophetBlockBase r * 2 ^ j

/-- Definitional unfolding of `prophetBlockSize`. -/
theorem prophetBlockSize_def (r : ℕ) :
    prophetBlockSize r = fun j ↦ prophetBlockBase r * 2 ^ j := by rfl

/-- Pointwise evaluation of `prophetBlockSize`. -/
theorem prophetBlockSize_apply (r j : ℕ) :
    prophetBlockSize r j = prophetBlockBase r * 2 ^ j := by rfl

/-- Cumulative starting coordinate `N_r * (2^k - 1)` of block `k`. -/
noncomputable def prophetBlockStart (r k : ℕ) : ℕ :=
  prophetBlockBase r * (2 ^ k - 1)

/-- Definitional unfolding of `prophetBlockStart`. -/
theorem prophetBlockStart_def (r : ℕ) :
    prophetBlockStart r = fun k ↦ prophetBlockBase r * (2 ^ k - 1) := by rfl

/-- Pointwise evaluation of `prophetBlockStart`. -/
theorem prophetBlockStart_apply (r k : ℕ) :
    prophetBlockStart r k = prophetBlockBase r * (2 ^ k - 1) := by rfl

/-- Block index `Nat.log 2 (i / N_r + 1)` containing coordinate `i`. -/
noncomputable def prophetBlockIdx (r i : ℕ) : ℕ :=
  Nat.log 2 (i / prophetBlockBase r + 1)

/-- Definitional unfolding of `prophetBlockIdx`. -/
theorem prophetBlockIdx_def (r : ℕ) :
    prophetBlockIdx r = fun i ↦ Nat.log 2 (i / prophetBlockBase r + 1) := by rfl

/-- Pointwise evaluation of `prophetBlockIdx`. -/
theorem prophetBlockIdx_apply (r i : ℕ) :
    prophetBlockIdx r i = Nat.log 2 (i / prophetBlockBase r + 1) := by rfl

/-- `prophetBlockStart r 0 = 0`. -/
theorem prophetBlockStart_zero (r : ℕ) : prophetBlockStart r 0 = 0 := by
  simp [prophetBlockStart]

/-- `prophetBlockStart r (k + 1) = prophetBlockStart r k + prophetBlockSize r k`. -/
theorem prophetBlockStart_succ (r k : ℕ) :
    prophetBlockStart r (k + 1) = prophetBlockStart r k + prophetBlockSize r k := by
  simp only [prophetBlockStart, prophetBlockSize]
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [pow_succ', two_mul, show 2 ^ k + 2 ^ k - 1 = (2 ^ k - 1) + 2 ^ k by omega, Nat.mul_add]

/-- Monotonicity of `prophetBlockStart r`. -/
theorem prophetBlockStart_mono (r : ℕ) : Monotone (prophetBlockStart r) := by
  intro _ _ hab
  dsimp only [prophetBlockStart]
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hab) 1)

/-- Monotonicity of `prophetBlockIdx r`. -/
theorem prophetBlockIdx_mono (r : ℕ) : Monotone (prophetBlockIdx r) := by
  intro _ _ hab
  dsimp only [prophetBlockIdx]
  exact Nat.log_mono_right (Nat.add_le_add_right (Nat.div_le_div_right hab) 1)

/-- Interval characterization
`prophetBlockIdx r i = k ↔ prophetBlockStart r k ≤ i < prophetBlockStart r (k + 1)`. -/
theorem prophetBlockIdx_eq_iff (r i k : ℕ) :
    prophetBlockIdx r i = k ↔ prophetBlockStart r k ≤ i ∧ i < prophetBlockStart r (k + 1) := by
  set N := prophetBlockBase r
  have hN_pos : 0 < N := prophetBlockBase_pos r
  have hdiv_mod : N * (i / N) + i % N = i := Nat.div_add_mod i N
  have hmod_lt : i % N < N := Nat.mod_lt i hN_pos
  have h2k1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  have hlog_iff : Nat.log 2 (i / N + 1) = k ↔ 2 ^ k ≤ i / N + 1 ∧ i / N + 1 < 2 ^ (k + 1) := by
    constructor
    · rintro rfl
      exact ⟨Nat.pow_log_le_self 2 (Nat.succ_ne_zero (i / N)),
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (i / N + 1)⟩
    · rintro ⟨h1, h2⟩
      refine le_antisymm ?_ (Nat.le_log_of_pow_le (by decide : 1 < 2) h1)
      by_contra hgt
      have hpow : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 (i / N + 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hle : 2 ^ Nat.log 2 (i / N + 1) ≤ i / N + 1 := Nat.pow_log_le_self 2 (by omega)
      omega
  rw [prophetBlockIdx, hlog_iff, prophetBlockStart, prophetBlockStart]
  constructor
  · rintro ⟨h1, h2⟩
    have hq1 : 2 ^ k - 1 ≤ i / N := by omega
    have hq2 : i / N + 1 ≤ 2 ^ (k + 1) - 1 := by omega
    constructor
    · exact (Nat.mul_le_mul_left N hq1).trans (by omega)
    · calc i < N * (i / N + 1) := by nlinarith
        _ ≤ N * (2 ^ (k + 1) - 1) := Nat.mul_le_mul_left N hq2
  · rintro ⟨h1, h2⟩
    have hq1 : 2 ^ k - 1 ≤ i / N :=
      (Nat.le_div_iff_mul_le hN_pos).mpr (by simpa [mul_comm] using h1)
    have hq2 : i / N < 2 ^ (k + 1) - 1 :=
      (Nat.div_lt_iff_lt_mul hN_pos).mpr (by simpa [mul_comm] using h2)
    omega

/-- Prefix cutoff `prophetBlockIdx r i < L ↔ i < prophetBlockStart r L`. -/
theorem prophetBlockIdx_lt_iff (r i L : ℕ) :
    prophetBlockIdx r i < L ↔ i < prophetBlockStart r L := by
  constructor
  · intro hlt
    have h2 := (prophetBlockIdx_eq_iff r i (prophetBlockIdx r i)).mp rfl
    exact h2.2.trans_le (prophetBlockStart_mono r hlt)
  · intro hlt
    by_contra hge; push Not at hge
    have h1 := (prophetBlockIdx_eq_iff r i (prophetBlockIdx r i)).mp rfl
    have hle := (prophetBlockStart_mono r hge).trans h1.1
    omega

/-- Maximum number of doubling blocks `L` fitting into horizon `m`. -/
noncomputable def prophetNumBlocks (r m : ℕ) : ℕ :=
  let S := (Finset.range (m + 1)).filter (fun L ↦ prophetBlockStart r L ≤ m)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m),
    by simp [prophetBlockStart_zero]⟩⟩
  S.max' hS

/-- Structural bounds and logarithmic growth `Real.log m / (2 * Real.log 2) < L` for
`prophetNumBlocks r m` whenever `4 * (prophetBlockBase r)^2 ≤ m`. -/
theorem prophetNumBlocks_spec {r m : ℕ} (hm : 4 * (prophetBlockBase r) ^ 2 ≤ m) :
    let L := prophetNumBlocks r m
    1 ≤ L ∧ prophetBlockStart r L ≤ m ∧ m < prophetBlockStart r (L + 1) ∧
      Real.log (m : ℝ) / (2 * Real.log 2) < (L : ℝ) := by
  set N := prophetBlockBase r
  have hN6 : 6 ≤ N := six_le_prophetBlockBase r
  have hm1 : 1 ≤ m := by nlinarith
  set S := (Finset.range (m + 1)).filter (fun L ↦ prophetBlockStart r L ≤ m)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ m),
    by simp [prophetBlockStart_zero]⟩⟩
  let L := prophetNumBlocks r m
  have hL_mem : L ∈ S := Finset.max'_mem S hS
  have hL_le : prophetBlockStart r L ≤ m := (Finset.mem_filter.mp hL_mem).2
  have h1_mem : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [prophetBlockStart, pow_one, show 2 - 1 = 1 by decide, mul_one]
    nlinarith
  have h1_le_L : 1 ≤ L := Finset.le_max' S 1 h1_mem
  have hm_not_mem : m ∉ S := by
    intro hmem
    have hle := (Finset.mem_filter.mp hmem).2
    rw [prophetBlockStart] at hle
    have hpow : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h6m : 6 * m ≤ prophetBlockBase r * (2 ^ m - 1) := Nat.mul_le_mul hN6 (by omega)
    omega
  have hL_lt_m : L < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp hL_mem).1)) (fun heq ↦ hm_not_mem (heq ▸ hL_mem))
  have hm_lt_succ : m < prophetBlockStart r (L + 1) := by
    by_contra hle; push Not at hle
    have hsucc_mem : L + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    have hle_L := Finset.le_max' S (L + 1) hsucc_mem
    change L + 1 ≤ L at hle_L
    omega
  have hm_lt_pow : (m : ℝ) < (2 : ℝ) ^ (2 * L) := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (prophetBlockBase_pos r)
    have hlt_real : (m : ℝ) < (N : ℝ) * (2 : ℝ) ^ (L + 1) := by
      have h1 : (m : ℝ) < (prophetBlockStart r (L + 1) : ℝ) := mod_cast hm_lt_succ
      have h2 : (prophetBlockStart r (L + 1) : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (L + 1) := by
        rw [prophetBlockStart]
        have hsub : 2 ^ (L + 1) - 1 ≤ 2 ^ (L + 1) := Nat.sub_le _ _
        exact_mod_cast Nat.mul_le_mul_left N hsub
      exact h1.trans_le h2
    have hdiv_lt : (m : ℝ) / (2 * (N : ℝ)) < (2 : ℝ) ^ L := by
      rw [div_lt_iff₀ (by positivity)]
      calc (m : ℝ) < (N : ℝ) * (2 : ℝ) ^ (L + 1) := hlt_real
        _ = (2 : ℝ) ^ L * (2 * (N : ℝ)) := by rw [pow_succ']; ring
    have hm_sq : (m : ℝ) ≤ ((m : ℝ) / (2 * (N : ℝ))) ^ 2 := by
      have hm4N : 4 * (N : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
      have hdiv_ge : 1 ≤ (m : ℝ) / (4 * (N : ℝ) ^ 2) := (one_le_div (by positivity)).mpr hm4N
      calc (m : ℝ) ≤ (m : ℝ) * ((m : ℝ) / (4 * (N : ℝ) ^ 2)) :=
            le_mul_of_one_le_right hm_pos.le hdiv_ge
        _ = ((m : ℝ) / (2 * (N : ℝ))) ^ 2 := by ring
    have hpow_lt : ((m : ℝ) / (2 * (N : ℝ))) ^ 2 < ((2 : ℝ) ^ L) ^ 2 :=
      pow_lt_pow_left₀ hdiv_lt (by positivity) (by decide)
    exact hm_sq.trans_lt (hpow_lt.trans_eq (by rw [← pow_mul, mul_comm L 2]))
  have hlog_lt : Real.log (m : ℝ) / (2 * Real.log 2) < (L : ℝ) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ (by positivity)]
    have hlog := Real.log_lt_log (Nat.cast_pos.mpr hm1) hm_lt_pow
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
    linarith
  exact ⟨h1_le_L, hL_le, hm_lt_succ, hlog_lt⟩

/-- Block-switching product instance `\mathcal{I}_t` for `t : Fin L`: blocks `0..t` draw from
`binaryNu n_j 3`, blocks `(t+1)..(L-1)` draw from `binaryMu n_j 3`, and padding coordinates are
deterministic `0`. -/
noncomputable def prophetInst (r m L : ℕ) (t : Fin L) (i : Fin m) : Measure ℝ :=
  let j := prophetBlockIdx r i.1
  if j < L then
    if j ≤ t.1 then binaryNu (prophetBlockSize r j) 3
    else binaryMu (prophetBlockSize r j) 3
  else Measure.dirac 0

/-- Admissibility bounds `3 ≤ prophetBlockSize r j` and `max 6 (2r) ≤ prophetBlockSize r j`. -/
theorem prophetBlockSize_ge (r j : ℕ) :
    3 ≤ prophetBlockSize r j ∧ max (2 * 3) (2 * r) ≤ prophetBlockSize r j := by
  have h6 := six_le_prophetBlockBase r
  have h2r := two_mul_le_prophetBlockBase r
  have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hN_le : prophetBlockBase r ≤ prophetBlockSize r j := by
    rw [prophetBlockSize]; exact Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- Every block-switching instance `prophetInst r m L t` is an admissible product instance. -/
theorem isAdmissibleProductInstance_prophetInst (r m : ℕ) {L : ℕ} (t : Fin L) :
    IsAdmissibleProductInstance m (prophetInst r m L t) := by
  rw [isAdmissibleProductInstance_iff]
  intro i
  dsimp only [prophetInst]
  split_ifs with hL hjt
  · obtain ⟨hn3, _⟩ := prophetBlockSize_ge r (prophetBlockIdx r i.1)
    exact ⟨isNonnegDist_binaryNu hn3 le_rfl, hasAllMoments_binaryNu hn3 le_rfl⟩
  · obtain ⟨hn3, _⟩ := prophetBlockSize_ge r (prophetBlockIdx r i.1)
    exact ⟨isNonnegDist_binaryMu hn3 le_rfl, hasAllMoments_binaryMu hn3 le_rfl⟩
  · rw [isNonnegDist_iff]
    refine ⟨⟨inferInstance, ?_⟩, hasAllMoments_iff.mpr fun _ ↦ integrable_dirac (by simp)⟩
    rw [Measure.dirac_apply' _ measurableSet_Iio]; simp

/-- All switching instances `prophetInst r m L t` disclose the exact same per-coordinate moment
sequence profile. -/
theorem momentSeq_prophetInst_eq (r m : ℕ) {L : ℕ} (t s : Fin L) :
    (fun i : Fin m ↦ momentSeq (prophetInst r m L t i)) =
      fun i : Fin m ↦ momentSeq (prophetInst r m L s i) := by
  funext i
  dsimp only [prophetInst]
  split_ifs with hL hjt hjs
  · rfl
  · obtain ⟨hn3, _⟩ := prophetBlockSize_ge r (prophetBlockIdx r i.1)
    exact (momentEquivalent_binaryMu_binaryNu hn3 le_rfl).momentSeq_eq.symm
  · obtain ⟨hn3, _⟩ := prophetBlockSize_ge r (prophetBlockIdx r i.1)
    exact (momentEquivalent_binaryMu_binaryNu hn3 le_rfl).momentSeq_eq
  · rfl
  · rfl

/-- Prefix coordinate equality for two switching instances up to their earlier switch point. -/
theorem prophetInst_eq_of_le {r m L : ℕ} {t₁ t₂ : Fin L} {i : Fin m}
    (h1 : prophetBlockIdx r i.1 ≤ t₁.1) (h2 : prophetBlockIdx r i.1 ≤ t₂.1) :
    prophetInst r m L t₁ i = prophetInst r m L t₂ i := by
  have hjL : prophetBlockIdx r i.1 < L := h1.trans_lt t₁.2
  simp only [prophetInst, hjL, ↓reduceIte, h1, h2]

private lemma discreteMeasure_eq_zero_of_forall {x p : ℕ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ j : ℕ, x j ∈ s → p j = 0) : discreteMeasure x p s = 0 := by
  rw [discreteMeasure_apply_set x p hs, tsum_eq_zero_iff]
  intro j
  by_cases hmem : x j ∈ s
  · simp [hmem, h j hmem]
  · simp [hmem]

private lemma ae_binaryNu_le_add_tail {n : ℕ} (hn : 3 ≤ n) :
    ∀ᵐ y ∂binaryNu n 3,
      y ≤ 3 * (n : ℝ) + (if binaryNode n 3 3 ≤ y then y else 0) := by
  let S : Set ℝ := {y : ℝ | ¬ y ≤ 3 * (n : ℝ) + (if binaryNode n 3 3 ≤ y then y else 0)}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_id (measurable_const.add
      (Measurable.ite measurableSet_Ici measurable_id measurable_const))).compl
  refine ae_iff.mpr ?_
  rw [binaryNu_def]
  refine discreteMeasure_eq_zero_of_forall hS_meas fun k hk ↦ ?_
  exfalso; apply hk
  match k with
  | 0 =>
      rw [binaryNode_zero]
      have htail : 0 ≤ if binaryNode n 3 3 ≤ 1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have hn3 : (3 : ℝ) ≤ n := mod_cast hn; linarith
  | 1 =>
      rw [binaryNode_one, Nat.cast_ofNat]
      have htail : 0 ≤ if binaryNode n 3 3 ≤ (3 : ℝ) then (3 : ℝ) else 0 := by
        split_ifs <;> positivity
      have hn3 : (3 : ℝ) ≤ n := mod_cast hn
      linarith
  | 2 =>
      rw [binaryNode_two, Nat.cast_mul, Nat.cast_ofNat]
      have htail : 0 ≤ if binaryNode n 3 3 ≤ (n : ℝ) * 3 then (n : ℝ) * 3 else 0 := by
        split_ifs <;> positivity
      linarith
  | k + 3 =>
      have hge : binaryNode n 3 3 ≤ binaryNode n 3 (k + 3) :=
        (strictMono_binaryNode hn le_rfl).monotone (by omega)
      simp only [hge, ↓reduceIte]
      linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ae_binaryMu_le_add_tail {n : ℕ} (hn : 3 ≤ n) :
    ∀ᵐ y ∂binaryMu n 3,
      y ≤ 3 + (if binaryNode n 3 3 ≤ y then y else 0) := by
  have hnull := measure_union_null (binaryMu_Iio_B hn (B := 3) le_rfl)
    (binaryMu_Ioo_B_x3 hn (B := 3) le_rfl)
  rw [← compl_compl (Iio ((3 : ℕ) : ℝ) ∪ Ioo ((3 : ℕ) : ℝ) (binaryNode n 3 3))] at hnull
  filter_upwards [ae_iff.mpr hnull] with y hy
  simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioo, not_or, not_lt, not_and,
    Nat.cast_ofNat] at hy
  rcases eq_or_lt_of_le hy.1 with rfl | h3y
  · have htail : 0 ≤ if binaryNode n 3 3 ≤ (3 : ℝ) then (3 : ℝ) else 0 := by
      split_ifs <;> norm_num
    linarith
  · have hx3 : binaryNode n 3 3 ≤ y := hy.2 h3y
    simp only [hx3, ↓reduceIte]; linarith

/-- Almost-everywhere coordinate upper bounds across active `ν`-blocks, active `μ`-blocks, and
zero-padding coordinates of `prophetInst r m L t`. -/
theorem ae_prophetInst_coord_bounds (r m : ℕ) {L : ℕ} (t : Fin L) :
    ∀ᵐ z ∂Measure.pi (prophetInst r m L t),
      (∀ i : Fin m, 0 ≤ z i) ∧
      (∀ i : Fin m, prophetBlockIdx r i.1 ≤ t.1 →
        z i ≤ 3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) +
          (if binaryNode (prophetBlockSize r (prophetBlockIdx r i.1)) 3 3 ≤ z i
            then z i else 0)) ∧
      (∀ i : Fin m, t.1 < prophetBlockIdx r i.1 → prophetBlockIdx r i.1 < L →
        z i ≤ 3 + (if binaryNode (prophetBlockSize r (prophetBlockIdx r i.1)) 3 3 ≤ z i
          then z i else 0)) ∧
      (∀ i : Fin m, L ≤ prophetBlockIdx r i.1 → z i = 0) := by
  have hadm := isAdmissibleProductInstance_iff.mp
    (isAdmissibleProductInstance_prophetInst r m t)
  have _ : ∀ i : Fin m, IsProbabilityMeasure (prophetInst r m L t i) :=
    fun i ↦ (hadm i).1.isProbabilityMeasure
  have hnn := ae_nonneg_pi (fun i ↦ (hadm i).1)
  have h_le_t : ∀ i : Fin m, prophetBlockIdx r i.1 ≤ t.1 →
      ∀ᵐ z ∂Measure.pi (prophetInst r m L t),
        z i ≤ 3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) +
          (if binaryNode (prophetBlockSize r (prophetBlockIdx r i.1)) 3 3 ≤ z i
            then z i else 0) := by
    intro i hi
    have hjL : prophetBlockIdx r i.1 < L := hi.trans_lt t.2
    have hpi : prophetInst r m L t i = binaryNu (prophetBlockSize r (prophetBlockIdx r i.1)) 3 := by
      simp [prophetInst, hjL, hi]
    let tailFn := fun y : ℝ ↦ if binaryNode (prophetBlockSize r (prophetBlockIdx r i.1)) 3 3 ≤ y
      then y else 0
    have hmeas : MeasurableSet
        {y : ℝ | ¬ y ≤ 3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) + tailFn y} :=
      (measurableSet_le measurable_id (measurable_const.add
        (Measurable.ite measurableSet_Ici measurable_id measurable_const))).compl
    refine ae_iff.mpr ?_
    change (Measure.pi (prophetInst r m L t))
      ((Function.eval i) ⁻¹'
        {y : ℝ | ¬ y ≤ 3 * (prophetBlockSize r (prophetBlockIdx r i.1) : ℝ) + tailFn y}) = 0
    rw [(measurePreserving_eval (prophetInst r m L t) i).measure_preimage hmeas.nullMeasurableSet,
      hpi]
    exact ae_iff.mp (ae_binaryNu_le_add_tail (prophetBlockSize_ge r _).1)
  have h_gt_t : ∀ i : Fin m, t.1 < prophetBlockIdx r i.1 → prophetBlockIdx r i.1 < L →
      ∀ᵐ z ∂Measure.pi (prophetInst r m L t),
        z i ≤ 3 + (if binaryNode (prophetBlockSize r (prophetBlockIdx r i.1)) 3 3 ≤ z i
          then z i else 0) := by
    intro i hit hjL
    have hnot : ¬ prophetBlockIdx r i.1 ≤ t.1 := by omega
    have hpi : prophetInst r m L t i = binaryMu (prophetBlockSize r (prophetBlockIdx r i.1)) 3 := by
      simp [prophetInst, hjL, hnot]
    let tailFn := fun y : ℝ ↦ if binaryNode (prophetBlockSize r (prophetBlockIdx r i.1)) 3 3 ≤ y
      then y else 0
    have hmeas : MeasurableSet {y : ℝ | ¬ y ≤ 3 + tailFn y} :=
      (measurableSet_le measurable_id (measurable_const.add
        (Measurable.ite measurableSet_Ici measurable_id measurable_const))).compl
    refine ae_iff.mpr ?_
    change (Measure.pi (prophetInst r m L t))
      ((Function.eval i) ⁻¹' {y : ℝ | ¬ y ≤ 3 + tailFn y}) = 0
    rw [(measurePreserving_eval (prophetInst r m L t) i).measure_preimage hmeas.nullMeasurableSet,
      hpi]
    exact ae_iff.mp (ae_binaryMu_le_add_tail (prophetBlockSize_ge r _).1)
  have h_zero : ∀ i : Fin m, L ≤ prophetBlockIdx r i.1 →
      ∀ᵐ z ∂Measure.pi (prophetInst r m L t), z i = 0 := by
    intro i hiL
    have hnot : ¬ prophetBlockIdx r i.1 < L := by omega
    have hpi : prophetInst r m L t i = Measure.dirac 0 := by simp [prophetInst, hnot]
    refine ae_iff.mpr ?_
    change (Measure.pi (prophetInst r m L t)) ((Function.eval i) ⁻¹' {(0 : ℝ)}ᶜ) = 0
    rw [(measurePreserving_eval (prophetInst r m L t) i).measure_preimage
      (measurableSet_singleton (0 : ℝ)).compl.nullMeasurableSet, hpi,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
    simp
  have hae1 : ∀ᵐ z ∂Measure.pi (prophetInst r m L t), ∀ i : Fin m,
      prophetBlockIdx r i.1 ≤ t.1 → _ :=
    ae_all_iff.mpr fun i ↦ if h : prophetBlockIdx r i.1 ≤ t.1
      then (h_le_t i h).mono fun _ hz _ ↦ hz else ae_of_all _ fun _ h' ↦ absurd h' h
  have hae2 : ∀ᵐ z ∂Measure.pi (prophetInst r m L t), ∀ i : Fin m,
      t.1 < prophetBlockIdx r i.1 → prophetBlockIdx r i.1 < L → _ :=
    ae_all_iff.mpr fun i ↦ if h1 : t.1 < prophetBlockIdx r i.1 then
      if h2 : prophetBlockIdx r i.1 < L then (h_gt_t i h1 h2).mono fun _ hz _ _ ↦ hz
      else ae_of_all _ fun _ _ h' ↦ absurd h' h2
      else ae_of_all _ fun _ h' _ ↦ absurd h' h1
  have hae3 : ∀ᵐ z ∂Measure.pi (prophetInst r m L t), ∀ i : Fin m,
      L ≤ prophetBlockIdx r i.1 → z i = 0 :=
    ae_all_iff.mpr fun i ↦ if h : L ≤ prophetBlockIdx r i.1
      then (h_zero i h).mono fun _ hz _ ↦ hz else ae_of_all _ fun _ h' ↦ absurd h' h
  filter_upwards [hnn, hae1, hae2, hae3] with z h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

/-- Blockwise high-tail expectation bound `≤ 6 / n_j` on each block `j` of `prophetInst`. -/
theorem prophet_block_tail_integral {r m L : ℕ} (hr : 1 ≤ r)
    (hL_bound : prophetBlockStart r L ≤ m) (t j : Fin L) :
    let n_j := prophetBlockSize r j.1
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1),
        ∫ z : Fin m → ℝ, (if binaryNode n_j 3 3 ≤ z i then z i else 0)
          ∂Measure.pi (prophetInst r m L t) ≤ 6 / (n_j : ℝ) := by
  intro n_j
  obtain ⟨hn3, hnge⟩ := prophetBlockSize_ge r j.1
  have hadm := isAdmissibleProductInstance_iff.mp
    (isAdmissibleProductInstance_prophetInst r m t)
  have hprob : ∀ i : Fin m, IsProbabilityMeasure (prophetInst r m L t i) :=
    fun i ↦ (hadm i).1.isProbabilityMeasure
  let tailFn : ℝ → ℝ := fun y ↦ if binaryNode n_j 3 3 ≤ y then y else 0
  have htail_meas : Measurable tailFn :=
    Measurable.ite measurableSet_Ici measurable_id measurable_const
  let ψ_j : Measure ℝ := if j.1 ≤ t.1 then binaryNu n_j 3 else binaryMu n_j 3
  have hψj_prob : IsProbabilityMeasure ψ_j := by
    dsimp only [ψ_j]; split_ifs
    · exact (isNonnegDist_binaryNu hn3 le_rfl).isProbabilityMeasure
    · exact (isNonnegDist_binaryMu hn3 le_rfl).isProbabilityMeasure
  have hcoord : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1),
      ∫ z : Fin m → ℝ, tailFn (z i) ∂Measure.pi (prophetInst r m L t) = ∫ y : ℝ, tailFn y ∂ψ_j := by
    intro i hi
    have hidx : prophetBlockIdx r i.1 = j.1 := (Finset.mem_filter.mp hi).2
    rw [integral_eval_pi hprob htail_meas i]
    have hpi : prophetInst r m L t i = ψ_j := by
      dsimp only [prophetInst, ψ_j]; simp only [hidx, j.2, ↓reduceIte]; rfl
    rw [hpi]
  have hcard : (Finset.univ.filter (fun i : Fin m ↦ prophetBlockIdx r i.1 = j.1)).card = n_j := by
    symm
    rw [← Fintype.card_fin n_j, ← Finset.card_univ]
    have hlt_bound : ∀ u : Fin n_j, prophetBlockStart r j.1 + u.1 < m := fun u ↦ by
      have h1 : prophetBlockStart r j.1 + u.1 < prophetBlockStart r (j.1 + 1) := by
        rw [prophetBlockStart_succ]; exact Nat.add_lt_add_left u.2 _
      exact h1.trans_le ((prophetBlockStart_mono r j.2).trans hL_bound)
    refine Finset.card_bij (fun (u : Fin n_j) _ ↦
        (⟨prophetBlockStart r j.1 + u.1, hlt_bound u⟩ : Fin m))
      (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (prophetBlockIdx_eq_iff r _ j.1).mpr ⟨Nat.le_add_right _ _, by
          rw [prophetBlockStart_succ]; exact Nat.add_lt_add_left u.2 _⟩⟩)
      (fun u₁ _ u₂ _ h ↦ Fin.ext (by simp only [Fin.ext_iff] at h; omega))
      (fun i hi ↦ by
        have hidx := (prophetBlockIdx_eq_iff r i.1 j.1).mp (Finset.mem_filter.mp hi).2
        have hlt : i.1 - prophetBlockStart r j.1 < n_j := by
          have := hidx.2; rw [prophetBlockStart_succ] at this; omega
        refine ⟨⟨i.1 - prophetBlockStart r j.1, hlt⟩, Finset.mem_univ _,
          Fin.ext (by dsimp only; omega)⟩)
  rw [Finset.sum_congr rfl hcoord, Finset.sum_const, hcard, nsmul_eq_mul]
  have hsep := order_stat_separator hr le_rfl hn3 hnge
  have hsep_tail :
      ∫ x : Fin n_j → ℝ, (∑ u : Fin n_j, tailFn (x u)) ∂Measure.pi (fun _ : Fin n_j ↦ ψ_j) ≤
        6 / (n_j : ℝ) := by
    dsimp only [ψ_j]; split_ifs
    · exact hsep.2.2.1
    · exact hsep.2.2.2
  have hint_u : ∀ u : Fin n_j, Integrable (fun x : Fin n_j → ℝ ↦ tailFn (x u))
      (Measure.pi fun _ : Fin n_j ↦ ψ_j) := fun u ↦ by
    have hadm_j : IsAdmissibleProductInstance n_j (fun _ : Fin n_j ↦ ψ_j) := by
      rw [isAdmissibleProductInstance_iff]; intro _
      dsimp only [ψ_j]; split_ifs
      · exact ⟨isNonnegDist_binaryNu hn3 le_rfl, hasAllMoments_binaryNu hn3 le_rfl⟩
      · exact ⟨isNonnegDist_binaryMu hn3 le_rfl, hasAllMoments_binaryMu hn3 le_rfl⟩
    have hadm_j' := isAdmissibleProductInstance_iff.mp hadm_j
    refine (integrable_eval_pi (fun _ ↦ hψj_prob) (fun _ ↦ (hadm_j' u).2.integrable_id) u).mono'
      (htail_meas.comp (measurable_pi_apply u)).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_pi (fun _ ↦ (hadm_j' u).1)] with x hx
    rw [Real.norm_eq_abs]; dsimp only [tailFn]
    split_ifs <;> [rw [abs_of_nonneg (hx u)]; simpa using hx u]
  rw [integral_finsetSum Finset.univ fun u _ ↦ hint_u u] at hsep_tail
  have hsum_u : ∑ u : Fin n_j, ∫ x : Fin n_j → ℝ, tailFn (x u)
        ∂Measure.pi (fun _ : Fin n_j ↦ ψ_j) = (n_j : ℝ) * ∫ y : ℝ, tailFn y ∂ψ_j := by
    have hu : ∀ u : Fin n_j, ∫ x : Fin n_j → ℝ, tailFn (x u) ∂Measure.pi (fun _ : Fin n_j ↦ ψ_j) =
        ∫ y : ℝ, tailFn y ∂ψ_j := fun u ↦ integral_eval_pi (fun _ ↦ hψj_prob) htail_meas u
    rw [Finset.sum_congr rfl fun u _ ↦ hu u, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  linarith

/-- Order-statistic benchmark lower bound
`3 * κ_r * n_t ≤ orderStatBenchmark r (prophetInst r m L t)` coming from the `ν`-block at index
`t`. -/
theorem prophetInst_block_benchmark_ge {r m L : ℕ} (hr : 1 ≤ r)
    (hL_bound : prophetBlockStart r L ≤ m) (t : Fin L) :
    3 * kappaOrderStat r * (prophetBlockSize r t.1 : ℝ) ≤
      orderStatBenchmark r (prophetInst r m L t) := by
  let n_t := prophetBlockSize r t.1
  obtain ⟨hn3, hnge⟩ := prophetBlockSize_ge r t.1
  have hrn_t : r ≤ n_t := by have := le_max_right (2 * 3) (2 * r); omega
  have hrm : r ≤ m := hrn_t.trans (by
    calc n_t ≤ prophetBlockStart r (t.1 + 1) := by rw [prophetBlockStart_succ]; omega
      _ ≤ prophetBlockStart r L := prophetBlockStart_mono r t.2
      _ ≤ m := hL_bound)
  let p : Fin m → Prop := fun i ↦ prophetBlockIdx r i.1 = t.1
  have hlt_bound : ∀ u : Fin n_t, prophetBlockStart r t.1 + u.1 < m := fun u ↦ by
    have h1 : prophetBlockStart r t.1 + u.1 < prophetBlockStart r (t.1 + 1) := by
      rw [prophetBlockStart_succ]; exact Nat.add_lt_add_left u.2 _
    exact h1.trans_le ((prophetBlockStart_mono r t.2).trans hL_bound)
  let blockEmbed : Fin n_t → {i : Fin m // p i} := fun u ↦
    ⟨⟨prophetBlockStart r t.1 + u.1, hlt_bound u⟩,
      (prophetBlockIdx_eq_iff r _ t.1).mpr ⟨Nat.le_add_right _ _, by
        rw [prophetBlockStart_succ]; exact Nat.add_lt_add_left u.2 _⟩⟩
  have hEmbed_inj : Function.Injective blockEmbed := fun u₁ u₂ h ↦ by
    have hval := congrArg (fun x : {i : Fin m // p i} ↦ x.1.1) h
    dsimp only [blockEmbed] at hval; exact Fin.ext (by omega)
  have hEmbed_surj : Function.Surjective blockEmbed := fun s ↦ by
    have hidx := (prophetBlockIdx_eq_iff r s.1.1 t.1).mp s.2
    have hlt : s.1.1 - prophetBlockStart r t.1 < n_t := by
      have := hidx.2; rw [prophetBlockStart_succ] at this; omega
    refine ⟨⟨s.1.1 - prophetBlockStart r t.1, hlt⟩, Subtype.ext (Fin.ext (by
      dsimp only [blockEmbed]; omega))⟩
  let e_idx : Fin n_t ≃ {i : Fin m // p i} := Equiv.ofBijective blockEmbed ⟨hEmbed_inj, hEmbed_surj⟩
  have hpt : ∀ z : Fin m → ℝ,
      decreasingOrderStat r (fun u : Fin n_t ↦ z (e_idx u).1) ≤ decreasingOrderStat r z := by
    intro z
    rw [le_decreasingOrderStat_iff hr hrm]
    have hself : decreasingOrderStat r (fun u : Fin n_t ↦ z (e_idx u).1) ≤
        decreasingOrderStat r (fun u : Fin n_t ↦ z (e_idx u).1) := le_rfl
    rw [le_decreasingOrderStat_iff hr hrn_t] at hself
    refine hself.trans ?_
    refine Finset.card_le_card_of_injOn (fun u ↦ (e_idx u).1)
      (fun u hu ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢; exact ⟨Finset.mem_univ _, hu.2⟩)
      (fun u₁ _ u₂ _ h ↦ e_idx.injective (Subtype.ext h))
  have hadm := isAdmissibleProductInstance_iff.mp
    (isAdmissibleProductInstance_prophetInst r m t)
  have hprob : ∀ i : Fin m, IsProbabilityMeasure (prophetInst r m L t i) :=
    fun i ↦ (hadm i).1.isProbabilityMeasure
  have hint_bm : Integrable (decreasingOrderStat r) (Measure.pi (prophetInst r m L t)) :=
    integrable_decreasingOrderStat_pi hr hrm (isAdmissibleProductInstance_prophetInst r m t)
  have hint_sub :
      Integrable (fun z : Fin m → ℝ ↦ decreasingOrderStat r (fun u : Fin n_t ↦ z (e_idx u).1))
        (Measure.pi (prophetInst r m L t)) := by
    refine hint_bm.mono' ((measurable_decreasingOrderStat r).comp
      (Measurable.of_eval fun u ↦ measurable_pi_apply (e_idx u).1)).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_pi (fun i ↦ (hadm i).1)] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (decreasingOrderStat_nonneg_of_forall hr hrn_t
      fun u ↦ hz (e_idx u).1)]
    exact hpt z
  have hle_bm :
      ∫ z : Fin m → ℝ, decreasingOrderStat r (fun u : Fin n_t ↦ z (e_idx u).1)
          ∂Measure.pi (prophetInst r m L t) ≤
        orderStatBenchmark r (prophetInst r m L t) := by
    rw [orderStatBenchmark_apply]
    exact integral_mono hint_sub hint_bm hpt
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ) p
  let e_perm := MeasurableEquiv.piCongrLeft (fun _ : {i : Fin m // p i} ↦ ℝ) e_idx
  have hmp_split := measurePreserving_piEquivPiSubtypeProd (prophetInst r m L t) p
  have hmp_perm := (measurePreserving_piCongrLeft
    (fun s : {i : Fin m // p i} ↦ prophetInst r m L t s.1) e_idx).symm
  have hpi_eq : (fun u : Fin n_t ↦ prophetInst r m L t (e_idx u).1) =
      fun _ : Fin n_t ↦ binaryNu n_t 3 := by
    funext u
    have hp_u : prophetBlockIdx r (e_idx u).1.1 = t.1 := (e_idx u).2
    simp only [prophetInst, hp_u, t.2, ↓reduceIte, le_rfl]; rfl
  have hbm_sub :
      ∫ z : Fin m → ℝ, decreasingOrderStat r (fun u : Fin n_t ↦ z (e_idx u).1)
          ∂Measure.pi (prophetInst r m L t) =
        orderStatBenchmark r (fun _ : Fin n_t ↦ binaryNu n_t 3) := by
    have _ : IsProbabilityMeasure
        (Measure.pi fun s : {i : Fin m // ¬ p i} ↦ prophetInst r m L t s.1) :=
      inferInstance
    let g_sub : ({i : Fin m // p i} → ℝ) → ℝ := fun w ↦ decreasingOrderStat r (e_perm.symm w)
    have hfun : (fun z : Fin m → ℝ ↦ decreasingOrderStat r (fun u : Fin n_t ↦ z (e_idx u).1)) =
        fun z ↦ g_sub (e_split z).1 * (fun _ : {i : Fin m // ¬ p i} → ℝ ↦ (1 : ℝ))
          (e_split z).2 := by
      ext z; rw [mul_one]; rfl
    calc ∫ z : Fin m → ℝ, decreasingOrderStat r (fun u : Fin n_t ↦ z (e_idx u).1)
            ∂Measure.pi (prophetInst r m L t)
        = ∫ z : Fin m → ℝ, g_sub (e_split z).1 *
            (fun _ : {i : Fin m // ¬ p i} → ℝ ↦ (1 : ℝ)) (e_split z).2
            ∂Measure.pi (prophetInst r m L t) := by simp_rw [hfun]
      _ = ∫ w : ({i : Fin m // p i} → ℝ) × ({i : Fin m // ¬ p i} → ℝ),
            g_sub w.1 * (fun _ : {i : Fin m // ¬ p i} → ℝ ↦ (1 : ℝ)) w.2
            ∂((Measure.pi fun s : {i : Fin m // p i} ↦ prophetInst r m L t s.1).prod
              (Measure.pi fun s : {i : Fin m // ¬ p i} ↦ prophetInst r m L t s.1)) :=
          hmp_split.integral_comp' (fun w ↦ g_sub w.1 * (1 : ℝ))
      _ = (∫ w : {i : Fin m // p i} → ℝ, g_sub w
              ∂Measure.pi fun s : {i : Fin m // p i} ↦ prophetInst r m L t s.1) *
            ∫ _ : {i : Fin m // ¬ p i} → ℝ, (1 : ℝ)
              ∂Measure.pi fun s : {i : Fin m // ¬ p i} ↦ prophetInst r m L t s.1 :=
          integral_prod_mul g_sub (fun _ ↦ (1 : ℝ))
      _ = ∫ w : {i : Fin m // p i} → ℝ, decreasingOrderStat r (e_perm.symm w)
            ∂Measure.pi fun s : {i : Fin m // p i} ↦ prophetInst r m L t s.1 := by
          simp [g_sub]
      _ = ∫ x : Fin n_t → ℝ, decreasingOrderStat r x
            ∂Measure.pi (fun u : Fin n_t ↦ prophetInst r m L t (e_idx u).1) :=
          hmp_perm.integral_comp' (decreasingOrderStat r)
      _ = orderStatBenchmark r (fun _ : Fin n_t ↦ binaryNu n_t 3) := by
          rw [orderStatBenchmark_apply, hpi_eq]
  have hsep := (order_stat_separator hr le_rfl hn3 hnge).1
  have hsep' : 3 * kappaOrderStat r * (n_t : ℝ) ≤
      orderStatBenchmark r (fun _ : Fin n_t ↦ binaryNu n_t 3) := by
    simpa only [Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using hsep
  linarith

end Papers.arxiv_2609_31090
