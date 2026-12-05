module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sing-Yun Wu, Sheng Yun Wu, I-Min Chiang,
   Tai-Yue Li, "Rank-Refined Quantum-Behaved Particle Swarm Optimization for Quantum Molecular
   Generation", arXiv:2607.10284, https://arxiv.org/abs/2607.10284. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10284.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QMG Parameter Dimension, Validity–Uniqueness Fitness, and Multi-Objective Scalarization

This module proves the mathematical properties of the Quantum Molecular Generation (QMG)
parameter-dimension formula (Eq. (1)), validity and uniqueness metrics (Eqs. (2)–(3)),
failure-mode non-identifiability of the product objective (Section 3.4), and the Gaussian
property-guided multi-objective scalarization (Eqs. (12)–(13), Section 4.3) from
`arXiv:2607.10284` (`main.tex`). All results are proved
unconditionally under standard Lean axioms.

## Main results

* `qmgParamDim_even_dvd`, `qmgParamDim_real_eq`, `qmgParamDim_nine`, `qmgParamDim_strictMonoOn`:
  exact integrality, real-valued agreement, 9-heavy-atom benchmark value `D = 134`, and strict
  growth of `D(N) = 8 + 3(N - 2)(N + 3) / 2`.
* `validity_mem_Icc`, `uniqueness_mem_Icc`, `vuFitness_counts_eq_unique_ratio`,
  `vuFitness_failure_mode_nonidentifiability`: bounds, telescoping identity
  `V * U = N_unique / N_sample`, and failure-mode non-identifiability of `V * U`.
* `propertyCloseness_eq_one_iff`, `propertyCloseness_lt_of_dist_lt`,
  `multiObjectiveFitness_eq_vuFitness_iff`, `multiObjectiveFitness_paper_bounds`,
  `multiObjectiveFitness_strict_pareto_mono`, `isGlobalMaximizer_multiObjective_pareto_optimal`:
  exact global maximum at `(HBA, HBD) = (4, 3)`, radial monotonicity, paper-parameter bounds,
  and Pareto optimality of scalarized maximizers.
-/

public section

namespace Papers.arxiv_2607_10284

/-! ### Parameter Dimension Formula (Section 2, Eq. 1) -/

/-- The numerator `3 * (N - 2) * (N + 3)` of Eq. (1) is always even, so integer division by `2`
is exact for every `N : ℕ`. -/
theorem qmgParamDim_even_dvd (N : ℕ) : 2 ∣ 3 * (N - 2) * (N + 3) := by
  by_cases hN : N < 2
  · have h0 : N - 2 = 0 := by omega
    rw [h0]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
    have hsub : m + 2 - 2 = m := by omega
    rw [hsub]
    rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨3 * r * (r + r + 5), by ring⟩
    · exact ⟨3 * (2 * r + 1) * (r + 3), by ring⟩

/-- Real-valued agreement `(qmgParamDim N : ℝ) = 8 + 3(N - 2)(N + 3) / 2` for `N ≥ 2`
(`main.tex`, Section 2, Eq. (1), lines 58–60). -/
theorem qmgParamDim_real_eq {N : ℕ} (hN : 2 ≤ N) :
    (qmgParamDim N : ℝ) = 8 + 3 * ((N : ℝ) - 2) * ((N : ℝ) + 3) / 2 := by
  rw [qmgParamDim_eq]
  have hdvd : 2 ∣ 3 * (N - 2) * (N + 3) := qmgParamDim_even_dvd N
  have hcast : ((3 * (N - 2) * (N + 3) / 2 : ℕ) : ℝ) =
      ((3 * (N - 2) * (N + 3) : ℕ) : ℝ) / 2 := by
    exact_mod_cast Nat.cast_div hdvd (by norm_num : (2 : ℝ) ≠ 0)
  push_cast
  rw [hcast]
  have hsub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub hN
  push_cast [hsub]
  ring

/-- The 9-heavy-atom QMG benchmark yields `D = 134` trainable parameters (`main.tex`, Section 2,
line 61). -/
theorem qmgParamDim_nine : qmgParamDim 9 = 134 := by
  rw [qmgParamDim_eq]

/-- Exact one-step increment `D(N + 1) = D(N) + 3(N + 1)` for `N ≥ 2`. -/
theorem qmgParamDim_succ {N : ℕ} (hN : 2 ≤ N) :
    qmgParamDim (N + 1) = qmgParamDim N + 3 * (N + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  rw [qmgParamDim_eq, qmgParamDim_eq]
  have h1 : 2 ∣ 3 * (m + 2 + 1 - 2) * (m + 2 + 1 + 3) := qmgParamDim_even_dvd (m + 2 + 1)
  have h2 : 2 ∣ 3 * (m + 2 - 2) * (m + 2 + 3) := qmgParamDim_even_dvd (m + 2)
  rcases h1 with ⟨a, ha⟩
  rcases h2 with ⟨b, hb⟩
  have hdiff : 3 * (m + 2 + 1 - 2) * (m + 2 + 1 + 3) =
      3 * (m + 2 - 2) * (m + 2 + 3) + 2 * (3 * (m + 2 + 1)) := by
    have hs1 : m + 2 + 1 - 2 = m + 1 := by omega
    have hs2 : m + 2 - 2 = m := by omega
    rw [hs1, hs2]
    ring
  have hab : a = b + 3 * (m + 2 + 1) := by omega
  omega

/-- Parameter dimension `qmgParamDim` is strictly increasing for heavy-atom counts `N ≥ 2`
(`main.tex`, Section 1, line 51). -/
theorem qmgParamDim_strictMonoOn : StrictMonoOn qmgParamDim {N : ℕ | 2 ≤ N} := by
  intro a ha b hb hab
  change 2 ≤ a at ha
  change 2 ≤ b at hb
  have hstep : ∀ k : ℕ, qmgParamDim a < qmgParamDim (a + (k + 1)) := by
    intro k
    induction k with
    | zero =>
      rw [qmgParamDim_succ ha]
      omega
    | succ k ih =>
      have hk : 2 ≤ a + (k + 1) := by omega
      have hsucc := qmgParamDim_succ hk
      have heq : a + (k + 1 + 1) = a + (k + 1) + 1 := by omega
      rw [heq, hsucc]
      omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
  exact hstep k

/-! ### Validity, Uniqueness, and Product Fitness (Section 2, Eqs. 2–3; Section 3.4) -/

/-- Validity ratio `V = N_valid / N_sample` lies in `[0, 1]` whenever `0 < N_sample` and
`N_valid ≤ N_sample` (`main.tex`, Section 2, Eq. (2)). -/
theorem validity_mem_Icc {nSample nValid : ℕ} (hs : 0 < nSample) (hv : nValid ≤ nSample) :
    validity nSample nValid ∈ Set.Icc (0 : ℝ) 1 := by
  rw [validity_eq]
  have hs' : (0 : ℝ) < (nSample : ℝ) := Nat.cast_pos.mpr hs
  constructor
  · positivity
  · exact (div_le_one hs').mpr (Nat.cast_le.mpr hv)

/-- Uniqueness ratio `U = N_unique / N_valid` lies in `[0, 1]` whenever `0 < N_valid` and
`N_unique ≤ N_valid` (`main.tex`, Section 2, Eq. (2)). -/
theorem uniqueness_mem_Icc {nValid nUnique : ℕ} (hv : 0 < nValid) (hu : nUnique ≤ nValid) :
    uniqueness nValid nUnique ∈ Set.Icc (0 : ℝ) 1 := by
  rw [uniqueness_eq]
  have hv' : (0 : ℝ) < (nValid : ℝ) := Nat.cast_pos.mpr hv
  constructor
  · positivity
  · exact (div_le_one hv').mpr (Nat.cast_le.mpr hu)

/-- When at least one generated molecule is valid (`0 < N_valid`), the validity–uniqueness product
simplifies to the overall unique-valid yield `N_unique / N_sample` (`main.tex`, Eqs. (2)–(3)). -/
theorem vuFitness_counts_eq_unique_ratio {nSample nValid nUnique : ℕ} (hv : 0 < nValid) :
    vuFitness (validity nSample nValid) (uniqueness nValid nUnique) =
      (nUnique : ℝ) / (nSample : ℝ) := by
  rw [vuFitness_eq, validity_eq, uniqueness_eq]
  have hv' : (nValid : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hv)
  field_simp [hv']

/-- The product fitness `V * U` lies in `[0, 1]` whenever `V, U ∈ [0, 1]` (`main.tex`, Eq. (3)). -/
theorem vuFitness_mem_Icc {V U : ℝ} (hV : V ∈ Set.Icc (0 : ℝ) 1) (hU : U ∈ Set.Icc (0 : ℝ) 1) :
    vuFitness V U ∈ Set.Icc (0 : ℝ) 1 := by
  rw [vuFitness_eq]
  refine ⟨mul_nonneg hV.1 hU.1, ?_⟩
  nlinarith [hV.1, hV.2, hU.1, hU.2]

/-- Failure-mode non-identifiability of `V * U` (`main.tex`, Section 3.4, line 166):
for any target product score `c ∈ (0, 1)`, two distinct `(V, U)` profiles in `(0, 1]²` achieve
the exact same product `c` — one maximally valid with low uniqueness `(1, c)` and one maximally
unique with low validity `(c, 1)`. -/
theorem vuFitness_failure_mode_nonidentifiability {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ V₁ U₁ V₂ U₂ : ℝ,
      V₁ ∈ Set.Ioc (0 : ℝ) 1 ∧ U₁ ∈ Set.Ioc (0 : ℝ) 1 ∧
      V₂ ∈ Set.Ioc (0 : ℝ) 1 ∧ U₂ ∈ Set.Ioc (0 : ℝ) 1 ∧
      vuFitness V₁ U₁ = c ∧ vuFitness V₂ U₂ = c ∧
      U₁ < V₁ ∧ V₂ < U₂ := by
  refine ⟨1, c, c, 1, ⟨by norm_num, le_rfl⟩, ⟨hc0, hc1.le⟩, ⟨hc0, hc1.le⟩,
    ⟨by norm_num, le_rfl⟩, ?_, ?_, hc1, hc1⟩
  · rw [vuFitness_eq, one_mul]
  · rw [vuFitness_eq, mul_one]

/-! ### Multi-Objective Property Closeness & Scalarized Fitness (Section 4.3, Eqs. 12–13) -/

/-- The Gaussian property-closeness factor `C_prop` is strictly positive (`main.tex`, Eq. (13)). -/
theorem propertyCloseness_pos (hHBA hHBD σHBA σHBD : ℝ) :
    0 < propertyCloseness hHBA hHBD σHBA σHBD := by
  rw [propertyCloseness_eq]
  exact Real.exp_pos _

/-- The Gaussian property-closeness factor `C_prop` is bounded above by `1`
(`main.tex`, Eq. (13)). -/
theorem propertyCloseness_le_one (hHBA hHBD σHBA σHBD : ℝ) :
    propertyCloseness hHBA hHBD σHBA σHBD ≤ 1 := by
  rw [propertyCloseness_eq]
  have hsq : 0 ≤ ((hHBA - 4) / σHBA) ^ 2 + ((hHBD - 3) / σHBD) ^ 2 := by positivity
  have harg : -(1 / 2 : ℝ) * (((hHBA - 4) / σHBA) ^ 2 + ((hHBD - 3) / σHBD) ^ 2) ≤ 0 := by
    nlinarith
  exact Real.exp_le_one_iff.mpr harg

/-- Unique global maximum characterization: for nonzero scales `σ_HBA, σ_HBD ≠ 0`,
`C_prop = 1` if and only if the mean properties hit the exact targets `(HBA, HBD) = (4, 3)`
(`main.tex`, Section 4.3, Eq. (13), lines 270 and 285–295). -/
theorem propertyCloseness_eq_one_iff {hHBA hHBD σHBA σHBD : ℝ}
    (hσA : σHBA ≠ 0) (hσD : σHBD ≠ 0) :
    propertyCloseness hHBA hHBD σHBA σHBD = 1 ↔ hHBA = 4 ∧ hHBD = 3 := by
  rw [propertyCloseness_eq, Real.exp_eq_one_iff]
  constructor
  · intro h
    have hsum : ((hHBA - 4) / σHBA) ^ 2 + ((hHBD - 3) / σHBD) ^ 2 = 0 := by linarith
    have hA0 : ((hHBA - 4) / σHBA) ^ 2 = 0 := by nlinarith [sq_nonneg ((hHBD - 3) / σHBD)]
    have hD0 : ((hHBD - 3) / σHBD) ^ 2 = 0 := by linarith
    have hA : (hHBA - 4) / σHBA = 0 := sq_eq_zero_iff.mp hA0
    have hD : (hHBD - 3) / σHBD = 0 := sq_eq_zero_iff.mp hD0
    exact ⟨sub_eq_zero.mp ((div_eq_zero_iff.mp hA).resolve_right hσA),
      sub_eq_zero.mp ((div_eq_zero_iff.mp hD).resolve_right hσD)⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Strict radial monotonicity of `C_prop` with respect to standardized squared distance from
`(4, 3)` (`main.tex`, Eq. (13)). -/
theorem propertyCloseness_lt_of_dist_lt {hA₁ hD₁ hA₂ hD₂ σA σD : ℝ}
    (hdist : ((hA₁ - 4) / σA) ^ 2 + ((hD₁ - 3) / σD) ^ 2 <
      ((hA₂ - 4) / σA) ^ 2 + ((hD₂ - 3) / σD) ^ 2) :
    propertyCloseness hA₂ hD₂ σA σD < propertyCloseness hA₁ hD₁ σA σD := by
  rw [propertyCloseness_eq, propertyCloseness_eq]
  apply Real.exp_lt_exp.mpr
  linarith

/-- Setting `λ = 0` reduces `F_MO` identically to the unconditional validity–uniqueness product
`V * U` (`main.tex`, Eq. (12)). -/
theorem multiObjectiveFitness_zero_lam (V U cProp : ℝ) :
    multiObjectiveFitness V U 0 cProp = vuFitness V U := by
  rw [multiObjectiveFitness_eq]
  ring

/-- Upper bound `F_MO ≤ V * U` whenever `0 ≤ V * U`, `0 ≤ λ`, and `C_prop ≤ 1`
(`main.tex`, Eq. (12)). -/
theorem multiObjectiveFitness_le_vuFitness {V U lam cProp : ℝ}
    (hVU : 0 ≤ V * U) (hlam : 0 ≤ lam) (hc : cProp ≤ 1) :
    multiObjectiveFitness V U lam cProp ≤ vuFitness V U := by
  rw [multiObjectiveFitness_eq, vuFitness_eq]
  have hfac : (1 - lam) + lam * cProp ≤ 1 := by nlinarith
  exact mul_le_of_le_one_right hVU hfac

/-- Lower bound `(1 - λ) * (V * U) ≤ F_MO` whenever `0 ≤ V * U`, `0 ≤ λ`, and `0 ≤ C_prop`
(`main.tex`, Eq. (12)). -/
theorem multiObjectiveFitness_ge_scaled {V U lam cProp : ℝ}
    (hVU : 0 ≤ V * U) (hlam : 0 ≤ lam) (hc : 0 ≤ cProp) :
    (1 - lam) * vuFitness V U ≤ multiObjectiveFitness V U lam cProp := by
  rw [multiObjectiveFitness_eq, vuFitness_eq, mul_comm (1 - lam)]
  have hfac : 1 - lam ≤ (1 - lam) + lam * cProp := by nlinarith
  exact mul_le_mul_of_nonneg_left hfac hVU

/-- Strict lower bound `(1 - λ) * (V * U) < F_MO` for the Gaussian kernel `C_prop > 0` whenever
`0 < V * U` and `0 < λ` (`main.tex`, Eqs. (12)–(13)). -/
theorem multiObjectiveFitness_gt_scaled_of_pos {V U lam hHBA hHBD σHBA σHBD : ℝ}
    (hVU : 0 < V * U) (hlam : 0 < lam) :
    (1 - lam) * vuFitness V U <
      multiObjectiveFitness V U lam (propertyCloseness hHBA hHBD σHBA σHBD) := by
  rw [multiObjectiveFitness_eq, vuFitness_eq, mul_comm (1 - lam)]
  have hc : 0 < propertyCloseness hHBA hHBD σHBA σHBD :=
    propertyCloseness_pos hHBA hHBD σHBA σHBD
  have hfac : 1 - lam < (1 - lam) + lam * propertyCloseness hHBA hHBD σHBA σHBD := by nlinarith
  exact mul_lt_mul_of_pos_left hfac hVU

/-- Attainment of the unconditional ceiling `F_MO = V * U` occurs if and only if the mean
properties match `(HBA, HBD) = (4, 3)` (`main.tex`, Eqs. (12)–(13)). -/
theorem multiObjectiveFitness_eq_vuFitness_iff {V U lam hHBA hHBD σHBA σHBD : ℝ}
    (hVU : 0 < V * U) (hlam : 0 < lam) (hσA : σHBA ≠ 0) (hσD : σHBD ≠ 0) :
    multiObjectiveFitness V U lam (propertyCloseness hHBA hHBD σHBA σHBD) = vuFitness V U ↔
      hHBA = 4 ∧ hHBD = 3 := by
  rw [multiObjectiveFitness_eq, vuFitness_eq, ← propertyCloseness_eq_one_iff hσA hσD]
  constructor
  · intro h
    have hfactor : (1 - lam) + lam * propertyCloseness hHBA hHBD σHBA σHBD = 1 := by
      nlinarith
    have hdiff : lam * (propertyCloseness hHBA hHBD σHBA σHBD - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hlam0 | hsub0
    · linarith
    · linarith
  · intro hc
    rw [hc]
    ring

/-- Two-sided envelope at the experimental multi-objective hyperparameters `λ = 0.40` and
`σ_HBA = σ_HBD = 1` (`main.tex`, Section 4.3, line 296):
`(3 / 5) * (V * U) < F_MO ≤ V * U`. -/
theorem multiObjectiveFitness_paper_bounds {V U hHBA hHBD : ℝ} (hVU : 0 < V * U) :
    (3 / 5 : ℝ) * vuFitness V U <
        multiObjectiveFitness V U (2 / 5) (propertyCloseness hHBA hHBD 1 1) ∧
      multiObjectiveFitness V U (2 / 5) (propertyCloseness hHBA hHBD 1 1) ≤ vuFitness V U := by
  constructor
  · have h := multiObjectiveFitness_gt_scaled_of_pos (hHBA := hHBA) (hHBD := hHBD)
      (σHBA := 1) (σHBD := 1) hVU (by norm_num : (0 : ℝ) < 2 / 5)
    norm_num at h ⊢
    exact h
  · exact multiObjectiveFitness_le_vuFitness hVU.le (by norm_num)
      (propertyCloseness_le_one hHBA hHBD 1 1)

/-- Strict Pareto monotonicity of the scalarized objective `F_MO` with respect to
`(V * U, C_prop)` on the positive quadrant for `0 < λ < 1` (`main.tex`, Eq. (12)). -/
theorem multiObjectiveFitness_strict_pareto_mono {V₁ U₁ C₁ V₂ U₂ C₂ lam : ℝ}
    (hVU₁ : 0 < V₁ * U₁) (hC₁ : 0 < C₁) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hVU : V₁ * U₁ ≤ V₂ * U₂) (hC : C₁ ≤ C₂) (hstrict : V₁ * U₁ < V₂ * U₂ ∨ C₁ < C₂) :
    multiObjectiveFitness V₁ U₁ lam C₁ < multiObjectiveFitness V₂ U₂ lam C₂ := by
  rw [multiObjectiveFitness_eq, multiObjectiveFitness_eq, vuFitness_eq, vuFitness_eq]
  have hfac1 : 0 < (1 - lam) + lam * C₁ := by nlinarith
  have hfac2 : (1 - lam) + lam * C₁ ≤ (1 - lam) + lam * C₂ := by nlinarith
  rcases hstrict with hVU_lt | hC_lt
  · calc
      V₁ * U₁ * ((1 - lam) + lam * C₁)
          < V₂ * U₂ * ((1 - lam) + lam * C₁) := mul_lt_mul_of_pos_right hVU_lt hfac1
      _ ≤ V₂ * U₂ * ((1 - lam) + lam * C₂) :=
          mul_le_mul_of_nonneg_left hfac2 (by linarith)
  · have hfac_lt : (1 - lam) + lam * C₁ < (1 - lam) + lam * C₂ := by nlinarith
    calc
      V₁ * U₁ * ((1 - lam) + lam * C₁)
          < V₁ * U₁ * ((1 - lam) + lam * C₂) := mul_lt_mul_of_pos_left hfac_lt hVU₁
      _ ≤ V₂ * U₂ * ((1 - lam) + lam * C₂) :=
          mul_le_mul_of_nonneg_right hVU (by linarith)

/-- Any global maximizer of `F_MO` over a parameter box `B` (for `0 < λ < 1`) is Pareto-optimal
with respect to `(V * U, C_prop)`: no feasible point can weakly improve both criteria and
strictly improve at least one (`main.tex`, Eqs. (4) and (12)). -/
theorem isGlobalMaximizer_multiObjective_pareto_optimal {D : ℕ} (B : ParamBox D)
    (V U C : EuclideanSpace ℝ (Fin D) → ℝ) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {θStar : EuclideanSpace ℝ (Fin D)}
    (hmax : IsGlobalMaximizer B (fun x ↦ multiObjectiveFitness (V x) (U x) lam (C x)) θStar)
    (hVUstar : 0 < V θStar * U θStar) (hCstar : 0 < C θStar) :
    ∀ x : EuclideanSpace ℝ (Fin D), B.mem x →
      V θStar * U θStar ≤ V x * U x → C θStar ≤ C x →
      ¬ (V θStar * U θStar < V x * U x ∨ C θStar < C x) := by
  intro x hx hVU hC hstrict
  have hlt := multiObjectiveFitness_strict_pareto_mono hVUstar hCstar hlam0 hlam1 hVU hC hstrict
  have hle := hmax.le hx
  linarith

end Papers.arxiv_2607_10284

end
