module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2608_21122.ModelSelectionPrep
public import Papers.arxiv_2608_21122.PopulationConstants
public import Papers.arxiv_2608_21122.WindowLocalization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strengthened SIC Model-Selection Assumptions and Deterministic Consistency Core

Formalizes the sSIC threshold path, noise/grid/path assumptions (Supplement Sections S5.1--S5.2
and Remark S5.2), universal RSS positivity under projected-noise control, and the deterministic
7-step sSIC consistency core (Supplement Section S5.4, Theorem S5.1) for both $N \ge 1$ and the
null regime $N = 0$.

## Main declarations

- `ssicThreshold`, `ssicGridPath`, `SsicNoiseAssump`, `SsicGridAssump`, `SsicGridAssumpNull`,
  `SsicPathAssump`: sSIC selection procedure and Supplement Section S5.2 assumptions.
- `ssicGridAssump_of_exists_gt_two`, `ssicGridAssumpNull_of_exists_gt_two`: grid sufficiency when
  the multiplier grid eventually contains a fixed multiplier $a_\star > 2$ (Remark S5.2).
- `rss_pos_of_projNoiseGoodEvent`, `rss_pos_of_projNoiseGoodEvent_null`: uniform lower bound
  $\mathrm{RSS}(\mathcal{T}) \ge \tfrac{1}{3} n \sigma^2 > 0$ on `projNoiseGoodEvent`.
- `sSIC_consistent_on_event`, `sSIC_consistent_on_event_null`: deterministic 7-step consistency
  of any sSIC-optimal candidate relative to a localized path element $\mathcal{T}^\star$.

## Source correspondence

Formalizes Section 5 (`\ref{sec:mms}`) and Supplement Sections S5.1--S5.2 (`\ref{sup:ssicproc}`,
`\ref{sup:ssiccond}`), S5.4 (`\ref{thm:ssic}` Steps 1--7), and Remark S5.2 (`\ref{rem:gridrange}`)
of Piotr Fryzlewicz, *"LABS: Extending the scope of binary segmentation via a look-ahead device"*,
`arXiv:2608.21122v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_21122

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

section ProceduresAndAssumptions

/-- Adaptive threshold $\lambda_a = a \hat\sigma \sqrt{2 \log n}$ for multiplier $a$. -/
def ssicThreshold (a σHat : ℝ) (n : ℕ) : ℝ :=
  a * σHat * Real.sqrt (2 * Real.log (n : ℝ))

/-- Definitional unfolding lemma for `ssicThreshold`. -/
theorem ssicThreshold_def (a σHat : ℝ) (n : ℕ) :
    ssicThreshold a σHat n = a * σHat * Real.sqrt (2 * Real.log (n : ℝ)) := by rfl

/-- Candidate solution path $\Pi_n = \{\hat{\mathcal{T}}(\lambda_a) : a \in A_n\}$ generated over
a finite multiplier grid `A` by segmentation procedure `algo`. -/
def ssicGridPath
    (algo : (ℕ → ℕ → Finset ℕ) → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ → Finset ℕ)
    (B : ℕ → ℕ → Finset ℕ) (C_obs : ℕ → ℕ → ℕ → ℝ)
    (σHat : ℝ) (A : Finset ℝ) (n : ℕ) : Finset (Finset ℕ) :=
  A.image fun a ↦ algo B C_obs 0 n (ssicThreshold a σHat n)

/-- Definitional unfolding lemma for `ssicGridPath`. -/
theorem ssicGridPath_def
    (algo : (ℕ → ℕ → Finset ℕ) → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ → Finset ℕ)
    (B : ℕ → ℕ → Finset ℕ) (C_obs : ℕ → ℕ → ℕ → ℝ)
    (σHat : ℝ) (A : Finset ℝ) (n : ℕ) :
    ssicGridPath algo B C_obs σHat A n =
      A.image fun a ↦ algo B C_obs 0 n (ssicThreshold a σHat n) := by rfl

/-- Membership characterization for `ssicGridPath`. -/
theorem mem_ssicGridPath
    (algo : (ℕ → ℕ → Finset ℕ) → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ → Finset ℕ)
    (B : ℕ → ℕ → Finset ℕ) (C_obs : ℕ → ℕ → ℕ → ℝ)
    (σHat : ℝ) (A : Finset ℝ) (n : ℕ) (T : Finset ℕ) :
    T ∈ ssicGridPath algo B C_obs σHat A n ↔
      ∃ a ∈ A, algo B C_obs 0 n (ssicThreshold a σHat n) = T := by
  rw [ssicGridPath_def, Finset.mem_image]

/-- Nonemptiness of `ssicGridPath` whenever the multiplier grid `A` is nonempty. -/
theorem ssicGridPath_nonempty
    (algo : (ℕ → ℕ → Finset ℕ) → (ℕ → ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ → Finset ℕ)
    (B : ℕ → ℕ → Finset ℕ) (C_obs : ℕ → ℕ → ℕ → ℝ)
    (σHat : ℝ) {A : Finset ℝ} (hA : A.Nonempty) (n : ℕ) :
    (ssicGridPath algo B C_obs σHat A n).Nonempty :=
  hA.image _

/-- **Supplement Assumption S5.1** (`\ref{ass:ssicnoise}`): independent identically distributed
$\sigma$-sub-Gaussian errors with variance $\sigma^2 > 0$, paired with a consistent scale
estimator $\hat\sigma / \sigma \to_p 1$. -/
def SsicNoiseAssump {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : ℝ≥0) (ε : ℕ → Ω → ℝ) (σHat : ℕ → Ω → ℝ) : Prop :=
  0 < (σ : ℝ) ∧
    ProbabilityTheory.iIndepFun ε μ ∧
    (∀ t : ℕ, ProbabilityTheory.IdentDistrib (ε t) (ε 0) μ μ) ∧
    (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) ∧
    (∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2) ∧
    ∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun n : ℕ ↦
      μ.real {ω | δ < |σHat n ω / (σ : ℝ) - 1|}) Filter.atTop (nhds 0)

/-- Definitional unfolding lemma for `SsicNoiseAssump`. -/
theorem SsicNoiseAssump_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (σ : ℝ≥0) (ε : ℕ → Ω → ℝ) (σHat : ℕ → Ω → ℝ) :
    SsicNoiseAssump μ σ ε σHat ↔
      0 < (σ : ℝ) ∧
        ProbabilityTheory.iIndepFun ε μ ∧
        (∀ t : ℕ, ProbabilityTheory.IdentDistrib (ε t) (ε 0) μ μ) ∧
        (∀ t : ℕ, ProbabilityTheory.HasSubgaussianMGF (ε t) (σ ^ 2) μ) ∧
        (∀ t : ℕ, ∫ ω, ε t ω ^ 2 ∂μ = (σ : ℝ) ^ 2) ∧
        ∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun n : ℕ ↦
          μ.real {ω | δ < |σHat n ω / (σ : ℝ) - 1|}) Filter.atTop (nhds 0) := by rfl

/-- **Supplement Assumption S5.2 ($N \ge 1$)** (`\ref{ass:ssicgrid}`): for fixed $\eta > 0$ and
$0 < \varsigma < \mathrm{lamUpper}$ (where $\mathrm{lamUpper} = \tfrac{1}{2}\Lambda_{\mathrm{det}}$
or $\tfrac{1}{2}\Lambda_{\mathrm{det}}^{M,R}$), with probability tending to $1$ the multiplier
grid $A_n$ contains some $a$ whose threshold $\lambda_a$ lies in
$[(1 + \eta)\sigma\sqrt{8 \log n}, \varsigma\sqrt{n}]$. -/
def SsicGridAssump {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (σ : ℝ≥0)
    (σHat : ℕ → Ω → ℝ) (A : ℕ → Finset ℝ) (lamUpper η ς : ℝ) : Prop :=
  0 < η ∧ 0 < ς ∧ ς < lamUpper ∧
    Filter.Tendsto (fun n : ℕ ↦ μ.real {ω | ∃ a ∈ A n,
      (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤
        ssicThreshold a (σHat n ω) n ∧
      ssicThreshold a (σHat n ω) n ≤ ς * Real.sqrt (n : ℝ)}) Filter.atTop (nhds 1)

/-- Definitional unfolding lemma for `SsicGridAssump`. -/
theorem SsicGridAssump_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (σ : ℝ≥0)
    (σHat : ℕ → Ω → ℝ) (A : ℕ → Finset ℝ) (lamUpper η ς : ℝ) :
    SsicGridAssump μ σ σHat A lamUpper η ς ↔
      0 < η ∧ 0 < ς ∧ ς < lamUpper ∧
        Filter.Tendsto (fun n : ℕ ↦ μ.real {ω | ∃ a ∈ A n,
          (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤
            ssicThreshold a (σHat n ω) n ∧
          ssicThreshold a (σHat n ω) n ≤ ς * Real.sqrt (n : ℝ)}) Filter.atTop (nhds 1) := by rfl

/-- **Supplement Assumption S5.2 ($N = 0$)** (`\ref{ass:ssicgrid}`): in the null model, for fixed
$\eta > 0$, with probability tending to $1$ the grid $A_n$ contains some $a$ with
$\lambda_a \ge (1 + \eta)\sigma\sqrt{8 \log n}$. -/
def SsicGridAssumpNull {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (σ : ℝ≥0)
    (σHat : ℕ → Ω → ℝ) (A : ℕ → Finset ℝ) (η : ℝ) : Prop :=
  0 < η ∧ Filter.Tendsto (fun n : ℕ ↦ μ.real {ω | ∃ a ∈ A n,
    (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤
      ssicThreshold a (σHat n ω) n}) Filter.atTop (nhds 1)

/-- Definitional unfolding lemma for `SsicGridAssumpNull`. -/
theorem SsicGridAssumpNull_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (σ : ℝ≥0)
    (σHat : ℕ → Ω → ℝ) (A : ℕ → Finset ℝ) (η : ℝ) :
    SsicGridAssumpNull μ σ σHat A η ↔
      0 < η ∧ Filter.Tendsto (fun n : ℕ ↦ μ.real {ω | ∃ a ∈ A n,
        (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤
          ssicThreshold a (σHat n ω) n}) Filter.atTop (nhds 1) := by rfl

/-- **Supplement Assumption S5.3** (`\ref{ass:ssicpath}`): the candidate model cardinalities are
uniformly bounded by $K_n$ (with probability tending to $1$) for a sequence $K_n \log n = o(n)$. -/
def SsicPathAssump {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Pi_n : ℕ → Ω → Finset (Finset ℕ)) (K : ℕ → ℕ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦ μ.real {ω | ∀ T ∈ Pi_n n ω, T.card ≤ K n})
      Filter.atTop (nhds 1)

/-- Definitional unfolding lemma for `SsicPathAssump`. -/
theorem SsicPathAssump_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Pi_n : ℕ → Ω → Finset (Finset ℕ)) (K : ℕ → ℕ) :
    SsicPathAssump μ Pi_n K ↔
      Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n : ℕ ↦ μ.real {ω | ∀ T ∈ Pi_n n ω, T.card ≤ K n})
          Filter.atTop (nhds 1) := by rfl

private lemma exists_nat_log_rpow_le_mul (γ C c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ C * (Real.log (n : ℝ)) ^ γ ≤ c * (n : ℝ) := by
  let m : ℕ := Nat.ceil (max γ 1)
  have hm1 : 1 ≤ m :=
    Nat.one_le_cast.mp ((by norm_num : (1 : ℝ) ≤ max γ 1).trans (Nat.le_ceil (max γ 1)))
  have hγm : γ ≤ (m : ℝ) := (le_max_left γ 1).trans (Nat.le_ceil _)
  let p : ℕ := 2 * (m + 1)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  let B : ℝ := max C 0 * (p : ℝ) ^ m
  obtain ⟨M, hM⟩ := exists_nat_ge (B / c + 4)
  refine ⟨max 4 (M ^ 2), fun n hn ↦ ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    linarith [Real.exp_one_lt_d9, show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4]
  have hlog_le : Real.log (n : ℝ) ≤ (p : ℝ) * (n : ℝ) ^ (1 / (p : ℝ)) := by
    have hr := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / (p : ℝ)))
    rw [Real.log_rpow hn_pos] at hr
    have hmul := mul_le_mul_of_nonneg_left hr hp_pos.le
    have hp_eq : (p : ℝ) * (1 / (p : ℝ)) = 1 := mul_one_div_cancel hp_pos.ne'
    rw [← mul_assoc, hp_eq, one_mul] at hmul
    linarith
  have hpow_m : (Real.log (n : ℝ)) ^ m ≤ (p : ℝ) ^ m * (n : ℝ) ^ ((m : ℝ) / (p : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by linarith) hlog_le m
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (p : ℝ))) m,
      ← Real.rpow_mul hn_pos.le, one_div_mul_eq_div] at h1
    exact h1
  have hexp_le : (m : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ hp_pos (by norm_num)]; push_cast [p]; linarith
  have hrpow_sqrt : (n : ℝ) ^ ((m : ℝ) / (p : ℝ)) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp_le
  have hγ_le : (Real.log (n : ℝ)) ^ γ ≤ (Real.log (n : ℝ)) ^ m := by
    rw [← Real.rpow_natCast (Real.log (n : ℝ)) m]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 hγm
  have hM_le : (M : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num; exact_mod_cast (le_max_right 4 (M ^ 2)).trans hn
  have hBc : B ≤ c * (n : ℝ) ^ (1 / 2 : ℝ) :=
    ((div_le_iff₀ hc).mp (by linarith [hM, hM_le] : B / c ≤ (n : ℝ) ^ (1 / 2 : ℝ))).trans_eq
      (mul_comm _ c)
  have hsqrt_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  calc C * (Real.log (n : ℝ)) ^ γ
      ≤ max C 0 * (Real.log (n : ℝ)) ^ m :=
        mul_le_mul (le_max_left _ _) hγ_le (Real.rpow_nonneg (by linarith) _) (le_max_right _ _)
    _ ≤ max C 0 * ((p : ℝ) ^ m * (n : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpow_m.trans (mul_le_mul_of_nonneg_left hrpow_sqrt
          (pow_nonneg hp_pos.le m))) (le_max_right _ _)
    _ = B * (n : ℝ) ^ (1 / 2 : ℝ) := by dsimp [B]; ring
    _ ≤ (c * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hBc (Real.rpow_nonneg hn_pos.le _)
    _ = c * (n : ℝ) := by rw [mul_assoc, hsqrt_sq]

private lemma tendsto_prob_compl_of_bad_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {bad good : ℕ → Set Ω}
    (hsub : ∀ᶠ n in Filter.atTop, (bad n)ᶜ ⊆ good n)
    (htend : Filter.Tendsto (fun n ↦ μ.real (bad n)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ μ.real (good n)) Filter.atTop (nhds 1) := by
  have hle : ∀ᶠ n in Filter.atTop, 1 - μ.real (bad n) ≤ μ.real (good n) := by
    filter_upwards [hsub] with n hn
    have h1 : (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
    have h2 : μ.real Set.univ ≤ μ.real (bad n ∪ (bad n)ᶜ) :=
      measureReal_mono (by simp) (measure_ne_top μ _)
    have h3 := (measureReal_union_le (bad n) (bad n)ᶜ).trans
      (add_le_add le_rfl (measureReal_mono hn (measure_ne_top μ _)))
    linarith
  have hlim : Filter.Tendsto (fun n ↦ 1 - μ.real (bad n)) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub htend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hle
    (Filter.Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ)

/-- **Supplement Remark S5.2 ($N \ge 1$)** (`\ref{rem:gridrange}`): whenever $\hat\sigma / \sigma
\to_p 1$ and the multiplier grid $A_n$ eventually contains a fixed value $a_\star > 2$,
Assumption S5.2 (`SsicGridAssump`) holds for any positive upper threshold bound `lamUpper`. -/
theorem ssicGridAssump_of_exists_gt_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {σHat : ℕ → Ω → ℝ}
    (hσHat : ∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun n : ℕ ↦
      μ.real {ω | δ < |σHat n ω / (σ : ℝ) - 1|}) Filter.atTop (nhds 0))
    {A : ℕ → Finset ℝ} {aStar : ℝ} (ha : 2 < aStar) (hA : ∀ᶠ n in Filter.atTop, aStar ∈ A n)
    {lamUpper : ℝ} (hlam : 0 < lamUpper) :
    ∃ η ς : ℝ, SsicGridAssump μ σ σHat A lamUpper η ς := by
  let η : ℝ := (aStar - 2) / 4
  let ς : ℝ := lamUpper / 2
  let δ : ℝ := min (1 / 2) ((aStar - 2) / (2 * aStar))
  have hη : 0 < η := by dsimp [η]; linarith
  have hς : 0 < ς := by dsimp [ς]; linarith
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  refine ⟨η, ς, hη, hς, by dsimp [ς]; linarith, ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_log_rpow_le_mul 1
    ((9 / 2) * aStar ^ 2 * (σ : ℝ) ^ 2) (ς ^ 2) (sq_pos_of_pos hς)
  have hsub : ∀ᶠ n in Filter.atTop,
      ({ω | δ < |σHat n ω / (σ : ℝ) - 1|} : Set Ω)ᶜ ⊆ {ω | ∃ a ∈ A n,
        (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤
          ssicThreshold a (σHat n ω) n ∧
        ssicThreshold a (σHat n ω) n ≤ ς * Real.sqrt (n : ℝ)} := by
    filter_upwards [hA, Filter.eventually_ge_atTop n₀] with n ha_mem hn ω hω
    obtain ⟨hn4, hlog_le⟩ := hn₀ n hn
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    have hlo_ratio : 1 - (aStar - 2) / (2 * aStar) ≤ σHat n ω / (σ : ℝ) := by
      linarith [(abs_le.mp hω).1, min_le_right (1 / 2) ((aStar - 2) / (2 * aStar))]
    have hhi_ratio : σHat n ω / (σ : ℝ) ≤ 3 / 2 := by
      linarith [(abs_le.mp hω).2, min_le_left (1 / 2) ((aStar - 2) / (2 * aStar))]
    have hσ_lo : (aStar + 2) / (2 * aStar) * (σ : ℝ) ≤ σHat n ω := by
      have h1 : (aStar + 2) / (2 * aStar) ≤ σHat n ω / (σ : ℝ) := by
        have heq : 1 - (aStar - 2) / (2 * aStar) = (aStar + 2) / (2 * aStar) := by
          field_simp; ring
        linarith
      exact (le_div_iff₀ hσ).mp h1
    have hσ_hi : σHat n ω ≤ (3 / 2) * (σ : ℝ) := (div_le_iff₀ hσ).mp hhi_ratio
    have hrt_pos : 0 ≤ Real.sqrt (2 * Real.log (n : ℝ)) := Real.sqrt_nonneg _
    have h8_eq : Real.sqrt (8 * Real.log (n : ℝ)) = 2 * Real.sqrt (2 * Real.log (n : ℝ)) := by
      rw [show (8 : ℝ) * Real.log (n : ℝ) = 4 * (2 * Real.log (n : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨aStar, ha_mem, ?_, ?_⟩
    · rw [ssicThreshold_def, h8_eq]
      have hcoef : (1 + η) * (σ : ℝ) * 2 ≤ aStar * σHat n ω := by
        have hmul := mul_le_mul_of_nonneg_left hσ_lo (by linarith : 0 ≤ aStar)
        have heq : aStar * ((aStar + 2) / (2 * aStar) * (σ : ℝ)) = (1 + η) * (σ : ℝ) * 2 := by
          dsimp [η]; field_simp; ring
        linarith
      calc (1 + η) * (σ : ℝ) * (2 * Real.sqrt (2 * Real.log (n : ℝ)))
          = ((1 + η) * (σ : ℝ) * 2) * Real.sqrt (2 * Real.log (n : ℝ)) := by ring
        _ ≤ (aStar * σHat n ω) * Real.sqrt (2 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef hrt_pos
    · rw [ssicThreshold_def]
      have hσHat_nn : 0 ≤ σHat n ω :=
        (mul_nonneg (div_nonneg (by linarith) (by linarith)) hσ.le).trans hσ_lo
      have hsq : (aStar * σHat n ω * Real.sqrt (2 * Real.log (n : ℝ))) ^ 2 ≤
          (ς * Real.sqrt (n : ℝ)) ^ 2 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
        rw [Real.rpow_one] at hlog_le
        have h1 : (aStar * σHat n ω) ^ 2 ≤ (aStar * ((3 / 2) * (σ : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hσ_hi (by linarith)) 2
        calc aStar ^ 2 * σHat n ω ^ 2 * (2 * Real.log (n : ℝ))
            = (aStar * σHat n ω) ^ 2 * (2 * Real.log (n : ℝ)) := by ring
          _ ≤ (aStar * ((3 / 2) * (σ : ℝ))) ^ 2 * (2 * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = ((9 / 2) * aStar ^ 2 * (σ : ℝ) ^ 2) * Real.log (n : ℝ) := by ring
          _ ≤ ς ^ 2 * (n : ℝ) := hlog_le
      exact le_of_sq_le_sq hsq (by positivity)
  exact tendsto_prob_compl_of_bad_zero hsub (hσHat δ hδ)

/-- **Supplement Remark S5.2 ($N = 0$)** (`\ref{rem:gridrange}`): whenever $\hat\sigma / \sigma
\to_p 1$ and $A_n$ eventually contains some $a_\star > 2$, `SsicGridAssumpNull` holds. -/
theorem ssicGridAssumpNull_of_exists_gt_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {σHat : ℕ → Ω → ℝ}
    (hσHat : ∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun n : ℕ ↦
      μ.real {ω | δ < |σHat n ω / (σ : ℝ) - 1|}) Filter.atTop (nhds 0))
    {A : ℕ → Finset ℝ} {aStar : ℝ} (ha : 2 < aStar) (hA : ∀ᶠ n in Filter.atTop, aStar ∈ A n) :
    ∃ η : ℝ, SsicGridAssumpNull μ σ σHat A η := by
  let η : ℝ := (aStar - 2) / 4
  let δ : ℝ := (aStar - 2) / (2 * aStar)
  have hη : 0 < η := by dsimp [η]; linarith
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  refine ⟨η, hη, ?_⟩
  have hsub : ∀ᶠ n in Filter.atTop,
      ({ω | δ < |σHat n ω / (σ : ℝ) - 1|} : Set Ω)ᶜ ⊆ {ω | ∃ a ∈ A n,
        (1 + η) * (σ : ℝ) * Real.sqrt (8 * Real.log (n : ℝ)) ≤
          ssicThreshold a (σHat n ω) n} := by
    filter_upwards [hA] with n ha_mem ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    have hσ_lo : (aStar + 2) / (2 * aStar) * (σ : ℝ) ≤ σHat n ω := by
      have h1 : (aStar + 2) / (2 * aStar) ≤ σHat n ω / (σ : ℝ) := by
        have heq : 1 - δ = (aStar + 2) / (2 * aStar) := by dsimp [δ]; field_simp; ring
        linarith [(abs_le.mp hω).1]
      exact (le_div_iff₀ hσ).mp h1
    have h8_eq : Real.sqrt (8 * Real.log (n : ℝ)) = 2 * Real.sqrt (2 * Real.log (n : ℝ)) := by
      rw [show (8 : ℝ) * Real.log (n : ℝ) = 4 * (2 * Real.log (n : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    refine ⟨aStar, ha_mem, ?_⟩
    rw [ssicThreshold_def, h8_eq]
    have hcoef : (1 + η) * (σ : ℝ) * 2 ≤ aStar * σHat n ω := by
      have hmul := mul_le_mul_of_nonneg_left hσ_lo (by linarith : 0 ≤ aStar)
      have heq : aStar * ((aStar + 2) / (2 * aStar) * (σ : ℝ)) = (1 + η) * (σ : ℝ) * 2 := by
        dsimp [η]; field_simp; ring
      linarith
    calc (1 + η) * (σ : ℝ) * (2 * Real.sqrt (2 * Real.log (n : ℝ)))
        = ((1 + η) * (σ : ℝ) * 2) * Real.sqrt (2 * Real.log (n : ℝ)) := by ring
      _ ≤ (aStar * σHat n ω) * Real.sqrt (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
  exact tendsto_prob_compl_of_bad_zero hsub (hσHat δ hδ)

end ProceduresAndAssumptions

section DeterministicSSIC

private lemma exists_nat_kn_add_le (K : ℕ → ℕ)
    (hK : Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0))
    (N : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ 2 * (K n + N) ≤ n ∧
      ((K n : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ) ≤ c * (n : ℝ) := by
  let c₀ : ℝ := min c (1 / 2)
  have hc₀ : 0 < c₀ := lt_min hc (by norm_num)
  obtain ⟨n₁, hn₁⟩ := exists_nat_log_rpow_le_mul 1 ((N : ℝ) + 2) (c₀ / 2) (by positivity)
  have hK_ev : ∀ᶠ n in Filter.atTop, (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ) < c₀ / 2 :=
    hK.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp hK_ev
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  obtain ⟨hn4, hN_le⟩ := hn₁ n ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    linarith [Real.exp_one_lt_d9, show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4]
  have hK_lt := hn₂ n ((le_max_right _ _).trans hn)
  have hK_mul : (K n : ℝ) * Real.log (n : ℝ) ≤ (c₀ / 2) * (n : ℝ) :=
    ((div_lt_iff₀ hn_pos).mp hK_lt).le
  rw [Real.rpow_one] at hN_le
  have hsum : ((K n : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ) ≤ c₀ * (n : ℝ) := by linarith
  have hcard_r : ((2 * (K n + N) : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hK_nn : (0 : ℝ) ≤ ((K n + N : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hlog1 hK_nn
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hsum_le : ((K n : ℝ) + (N : ℝ)) * Real.log (n : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := by
      have h1 : ((K n : ℝ) + (N : ℝ)) * Real.log (n : ℝ) ≤
          ((K n : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ) := by nlinarith
      exact h1.trans (hsum.trans (mul_le_mul_of_nonneg_right (min_le_right c (1 / 2)) hn_pos.le))
    push_cast at hmul ⊢
    linarith
  exact ⟨hn4, by exact_mod_cast hcard_r,
    hsum.trans (mul_le_mul_of_nonneg_right (min_le_left c (1 / 2)) hn_pos.le)⟩

private lemma exists_nat_log_mul_lt_rpow (γ C : ℝ) (hγ : 1 < γ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 ≤ n ∧ C * Real.log (n : ℝ) < (Real.log (n : ℝ)) ^ γ := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (γ - 1))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hγ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (max C 0))
  refine ⟨max 4 n₁, fun n hn ↦ ⟨le_max_left 4 n₁ |>.trans hn, ?_⟩⟩
  have hn4 : 4 ≤ n := (le_max_left 4 n₁).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    linarith [Real.exp_one_lt_d9, show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4]
  have hlt : C < (Real.log (n : ℝ)) ^ (γ - 1) :=
    (le_max_left C 0).trans_lt (hn₁ n ((le_max_right 4 n₁).trans hn))
  conv_rhs => rw [show γ = 1 + (γ - 1) by ring, Real.rpow_add (by linarith), Real.rpow_one]
  rw [mul_comm C (Real.log (n : ℝ))]
  exact mul_lt_mul_of_pos_left hlt (by linarith)

private lemma kink_intervals_disjoint_and_interior {N : ℕ} {q : Fin N → ℝ}
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      4 ≤ n ∧
      (∀ j : Fin N, 1 < triangularKink q n j ∧ triangularKink q n j < n) ∧
      (∀ i j : Fin N, i < j →
        triangularKink q n i + Nat.floor ((deltaMin q / 3) * (n : ℝ)) <
          triangularKink q n j - Nat.floor ((deltaMin q / 3) * (n : ℝ))) ∧
      (∀ j : Fin N,
        Nat.floor ((deltaMin q / 3) * (n : ℝ)) < triangularKink q n j ∧
        triangularKink q n j + Nat.floor ((deltaMin q / 3) * (n : ℝ)) < n) ∧
      (2 ≤ (deltaMin q / 3) * (n : ℝ) ∧ 2 ≤ (deltaMin q / 6) * (n : ℝ)) := by
  have hδ : 0 < deltaMin q := deltaMin_pos hq hq01
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (12 / deltaMin q + 4)
  refine ⟨max 4 n₀, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 n₀).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδn12 : 12 ≤ deltaMin q * (n : ℝ) := by
    have hn_ge : 12 / deltaMin q + 4 ≤ (n : ℝ) :=
      hn₀.trans (by exact_mod_cast (le_max_right 4 n₀).trans hn)
    exact (div_le_iff₀' hδ).mp (by linarith)
  let L : ℕ := Nat.floor ((deltaMin q / 3) * (n : ℝ))
  have hL_le : (L : ℝ) ≤ (deltaMin q / 3) * (n : ℝ) :=
    Nat.floor_le (mul_nonneg (by positivity) hn_pos.le)
  have hτ_le : ∀ j : Fin N, (triangularKink q n j : ℝ) ≤ q j * (n : ℝ) := fun j ↦ by
    rw [triangularKink_def]; exact Nat.floor_le (mul_nonneg (hq01 j).1.le hn_pos.le)
  have hτ_gt : ∀ j : Fin N, q j * (n : ℝ) - 1 < (triangularKink q n j : ℝ) := fun j ↦ by
    rw [triangularKink_def]; exact Nat.sub_one_lt_floor _
  have hL_bounds : ∀ j : Fin N, L < triangularKink q n j ∧ triangularKink q n j + L < n :=
    fun j ↦ by
      have hfirst := mul_le_mul_of_nonneg_right (deltaMin_le_first hq j) hn_pos.le
      have hlast := mul_le_mul_of_nonneg_right (deltaMin_le_one_sub hq j) hn_pos.le
      rw [sub_mul, one_mul] at hlast
      have h1 : (L : ℝ) < (triangularKink q n j : ℝ) := by linarith [hτ_gt j]
      have h2 : (triangularKink q n j : ℝ) + (L : ℝ) < (n : ℝ) := by linarith [hτ_le j]
      exact ⟨Nat.cast_lt.mp h1, by exact_mod_cast h2⟩
  have hτ_bounds : ∀ j : Fin N, 1 < triangularKink q n j ∧ triangularKink q n j < n :=
    fun j ↦ by
      have hL2 : 2 ≤ L := Nat.le_floor (by linarith)
      have h1 := (hL_bounds j).1
      have h2 := (hL_bounds j).2
      exact ⟨by omega, by omega⟩
  have hsep : ∀ i j : Fin N, i < j → triangularKink q n i + L < triangularKink q n j - L := by
    intro i j hij
    have hsub := mul_le_mul_of_nonneg_right (deltaMin_le_sub hq hij) hn_pos.le
    have hgap : ((triangularKink q n i + 2 * L : ℕ) : ℝ) < (triangularKink q n j : ℝ) := by
      push_cast
      linarith [hτ_le i, hτ_gt j]
    have hcast : triangularKink q n i + 2 * L < triangularKink q n j := by exact_mod_cast hgap
    omega
  exact ⟨hn4, hτ_bounds, hsep, hL_bounds, by linarith, by linarith⟩

private lemma rss_lower_core {n N : ℕ} {f z : ℕ → ℝ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hτ_mem : ∀ j : Fin N, τ j ∈ Finset.Icc 1 (n - 1))
    {C_P : ℝ} (hCP : 0 ≤ C_P) {σ : ℝ≥0}
    (hF : () ∈ projNoiseGoodEvent C_P n σ (fun t (_ : Unit) ↦ z t))
    {T : Finset ℕ} (hT_sub : T ⊆ Finset.Icc 1 (n - 1)) (h2card : 2 * (T.card + N) ≤ n) :
    let Φ_sq : ℝ := C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ)
    ‖obsVec n z‖ ^ 2 - Φ_sq + (max (Real.sqrt (approxError n f T) - Real.sqrt Φ_sq) 0) ^ 2 ≤
      rss n (fun t ↦ f t + z t) T := by
  intro Φ_sq
  let T₀ : Finset ℕ := Finset.univ.image τ
  let A : Finset ℕ := T ∪ T₀
  have hTA : T ⊆ A := Finset.subset_union_left
  have hA_sub : A ⊆ Finset.Icc 1 (n - 1) :=
    Finset.union_subset hT_sub (Finset.image_subset_iff.mpr fun j _ ↦ hτ_mem j)
  have hA_card : A.card ≤ T.card + N :=
    (Finset.card_union_le T T₀).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans_eq (Finset.card_fin N)) T.card)
  have hF_u :
      (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (n - 1) → 2 * S.card ≤ n →
        ‖(knotSubspace n S).starProjection (obsVec n z)‖ ^ 2 ≤
          C_P * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n) ∧
      |‖obsVec n z‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2| ≤ (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2 := by
    simpa only [projNoiseGoodEvent_def, Set.mem_ofPred_eq] using hF
  have hPA_le : ‖(knotSubspace n A).starProjection (obsVec n z)‖ ^ 2 ≤ Φ_sq := by
    have h1 := hF_u.1 A hA_sub (by omega)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hcard_le : (A.card : ℝ) ≤ (T.card : ℝ) + (N : ℝ) := by exact_mod_cast hA_card
    refine h1.trans ?_
    dsimp [Φ_sq]
    gcongr
  have hf_mem : obsVec n f ∈ knotSubspace n A :=
    obsVec_mem_knotSubspace_of_isContinuousPiecewiseLinear hf fun j ↦
      Finset.mem_union_right T (Finset.mem_image_of_mem τ (Finset.mem_univ j))
  have hPA_f : (knotSubspace n A).starProjection (obsVec n f) = obsVec n f :=
    Submodule.starProjection_eq_self_iff.mpr hf_mem
  have hX_eq : obsVec n (fun t ↦ f t + z t) = obsVec n f + obsVec n z := obsVec_add n f z
  have hrss_A : rss n (fun t ↦ f t + z t) A = rss n z A := by
    rw [rss_def, rss_def, hX_eq, map_add, hPA_f, add_sub_add_left_eq_sub]
  have hrss_Az : rss n z A =
      ‖obsVec n z‖ ^ 2 - ‖(knotSubspace n A).starProjection (obsVec n z)‖ ^ 2 :=
    rss_eq_norm_sq_sub_proj n z A
  have hdiff_z_le :
      ‖(knotSubspace n A).starProjection (obsVec n z) -
          (knotSubspace n T).starProjection (obsVec n z)‖ ^ 2 ≤
        ‖(knotSubspace n A).starProjection (obsVec n z)‖ ^ 2 := by
    have h1 := rss_eq_add_proj_diff n z hTA
    have h2 := rss_eq_norm_sq_sub_proj n z T
    have h3 := rss_eq_norm_sq_sub_proj n z A
    nlinarith [sq_nonneg ‖(knotSubspace n T).starProjection (obsVec n z)‖]
  have hproj_diff_z_norm :
      ‖(knotSubspace n A).starProjection (obsVec n z) -
          (knotSubspace n T).starProjection (obsVec n z)‖ ≤ Real.sqrt Φ_sq :=
    (Real.le_sqrt_of_sq_le hdiff_z_le).trans (Real.sqrt_le_sqrt hPA_le)
  have hproj_diff_eq :
      (knotSubspace n A).starProjection (obsVec n (fun t ↦ f t + z t)) -
          (knotSubspace n T).starProjection (obsVec n (fun t ↦ f t + z t)) =
        (obsVec n f - (knotSubspace n T).starProjection (obsVec n f)) +
          ((knotSubspace n A).starProjection (obsVec n z) -
            (knotSubspace n T).starProjection (obsVec n z)) := by
    rw [hX_eq, map_add, map_add, hPA_f]; abel
  have hnorm_diff :
      max (Real.sqrt (approxError n f T) - Real.sqrt Φ_sq) 0 ≤
        ‖(knotSubspace n A).starProjection (obsVec n (fun t ↦ f t + z t)) -
          (knotSubspace n T).starProjection (obsVec n (fun t ↦ f t + z t))‖ := by
    refine max_le ?_ (norm_nonneg _)
    rw [hproj_diff_eq, approxError_def, rss_def, Real.sqrt_sq (norm_nonneg _)]
    have htri := norm_add_le
      ((obsVec n f - (knotSubspace n T).starProjection (obsVec n f)) +
        ((knotSubspace n A).starProjection (obsVec n z) -
          (knotSubspace n T).starProjection (obsVec n z)))
      (-((knotSubspace n A).starProjection (obsVec n z) -
        (knotSubspace n T).starProjection (obsVec n z)))
    rw [add_neg_cancel_right, norm_neg] at htri
    linarith
  have hsq_diff := pow_le_pow_left₀ (le_max_right _ 0) hnorm_diff 2
  rw [rss_eq_add_proj_diff n (fun t ↦ f t + z t) hTA, hrss_A, hrss_Az]
  linarith

/-- Uniform RSS lower bound $\mathrm{RSS}(\mathcal{T}) \ge \tfrac{1}{3} n \sigma^2 > 0$ on
`projNoiseGoodEvent` for all candidate sets of size $|\mathcal{T}| \le K_n$ ($N \ge 1$). -/
theorem rss_pos_of_projNoiseGoodEvent {N : ℕ} {q : Fin N → ℝ}
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) {σ : ℝ≥0} (hσ : 0 < (σ : ℝ))
    {C_P : ℝ} (hCP : 0 < C_P) {K : ℕ → ℕ}
    (hK : Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {f z : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
      IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
      () ∈ projNoiseGoodEvent C_P n σ (fun t (_ : Unit) ↦ z t) →
      ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (n - 1) → T.card ≤ K n →
        (1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 ≤ rss n (fun t ↦ f t + z t) T ∧
          0 < rss n (fun t ↦ f t + z t) T := by
  obtain ⟨n₁, hn₁⟩ := kink_intervals_disjoint_and_interior hq hq01
  obtain ⟨n₂, hn₂⟩ := exists_nat_kn_add_le K hK N ((1 / 6 : ℝ) / C_P) (by positivity)
  refine ⟨max n₁ n₂, fun n hn {f z θ₁ θ₂} hf hF T hT_sub hT_card ↦ ?_⟩
  have hτ_b := (hn₁ n ((le_max_left _ _).trans hn)).2.1
  have hτ_mem : ∀ j : Fin N, triangularKink q n j ∈ Finset.Icc 1 (n - 1) := fun j ↦
    Finset.mem_Icc.mpr ⟨(hτ_b j).1.le, Nat.le_sub_one_of_lt (hτ_b j).2⟩
  obtain ⟨hn4, h2K, hΦ_le⟩ := hn₂ n ((le_max_right _ _).trans hn)
  have hlow := rss_lower_core hf hτ_mem hCP.le hF hT_sub (by omega)
  dsimp only at hlow
  have hnorm_lo : (1 / 2 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 ≤ ‖obsVec n z‖ ^ 2 := by
    have hF_u :
        (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (n - 1) → 2 * S.card ≤ n →
          ‖(knotSubspace n S).starProjection (obsVec n z)‖ ^ 2 ≤
            C_P * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n) ∧
        |‖obsVec n z‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2| ≤ (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2 := by
      simpa only [projNoiseGoodEvent_def, Set.mem_ofPred_eq] using hF
    linarith [(abs_le.mp hF_u.2).1]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hΦ_bound : C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ) ≤
      (1 / 6) * (σ : ℝ) ^ 2 * (n : ℝ) := by
    have hcard_le : (T.card : ℝ) + (N : ℝ) + 2 ≤ (K n : ℝ) + (N : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right hT_card N) 2
    calc C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ)
        ≤ C_P * (σ : ℝ) ^ 2 * (((K n : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ)) := by
          rw [mul_assoc (C_P * (σ : ℝ) ^ 2)]; gcongr
      _ ≤ C_P * (σ : ℝ) ^ 2 * (((1 / 6 : ℝ) / C_P) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hΦ_le (by positivity)
      _ = (1 / 6) * (σ : ℝ) ^ 2 * (n : ℝ) := by field_simp [hCP.ne']
  have hge : (1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 ≤ rss n (fun t ↦ f t + z t) T := by
    have hsq_nn : 0 ≤ (max (Real.sqrt (approxError n f T) -
        Real.sqrt (C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ))) 0) ^ 2 :=
      sq_nonneg _
    calc (1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2
        = (1 / 2 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 - (1 / 6 : ℝ) * (σ : ℝ) ^ 2 * (n : ℝ) := by ring
      _ ≤ ‖obsVec n z‖ ^ 2 -
            C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ) +
            (max (Real.sqrt (approxError n f T) -
              Real.sqrt (C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + (N : ℝ) + 2) *
                Real.log (n : ℝ))) 0) ^ 2 := by linarith only [hnorm_lo, hΦ_bound, hsq_nn]
      _ ≤ rss n (fun t ↦ f t + z t) T := hlow
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact ⟨hge, lt_of_lt_of_le (by positivity) hge⟩

/-- Uniform RSS lower bound $\mathrm{RSS}(\mathcal{T}) \ge \tfrac{1}{3} n \sigma^2 > 0$ on
`projNoiseGoodEvent` in the null ($N = 0$, affine) model. -/
theorem rss_pos_of_projNoiseGoodEvent_null {σ : ℝ≥0} (hσ : 0 < (σ : ℝ))
    {C_P : ℝ} (hCP : 0 < C_P) {K : ℕ → ℕ}
    (hK : Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {f z : ℕ → ℝ} {θ₁ θ₂ : Fin 1 → ℝ},
      IsContinuousPiecewiseLinear f n 0 Fin.elim0 θ₁ θ₂ →
      () ∈ projNoiseGoodEvent C_P n σ (fun t (_ : Unit) ↦ z t) →
      ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (n - 1) → T.card ≤ K n →
        (1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 ≤ rss n (fun t ↦ f t + z t) T ∧
          0 < rss n (fun t ↦ f t + z t) T := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_kn_add_le K hK 0 ((1 / 6 : ℝ) / C_P) (by positivity)
  refine ⟨n₀, fun n hn {f z θ₁ θ₂} hf hF T hT_sub hT_card ↦ ?_⟩
  obtain ⟨hn4, h2K, hΦ_le⟩ := hn₀ n hn
  have hlow := rss_lower_core hf (fun j ↦ j.elim0) hCP.le hF hT_sub (by omega)
  dsimp only at hlow
  have hnorm_lo : (1 / 2 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 ≤ ‖obsVec n z‖ ^ 2 := by
    have hF_u :
        (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (n - 1) → 2 * S.card ≤ n →
          ‖(knotSubspace n S).starProjection (obsVec n z)‖ ^ 2 ≤
            C_P * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n) ∧
        |‖obsVec n z‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2| ≤ (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2 := by
      simpa only [projNoiseGoodEvent_def, Set.mem_ofPred_eq] using hF
    linarith [(abs_le.mp hF_u.2).1]
  have hΦ_bound : C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + ((0 : ℕ) : ℝ) + 2) * Real.log (n : ℝ) ≤
      (1 / 6) * (σ : ℝ) ^ 2 * (n : ℝ) := by
    have hcard_le : (T.card : ℝ) + ((0 : ℕ) : ℝ) + 2 ≤ (K n : ℝ) + ((0 : ℕ) : ℝ) + 2 := by
      push_cast; exact_mod_cast Nat.add_le_add_right hT_card 2
    calc C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + ((0 : ℕ) : ℝ) + 2) * Real.log (n : ℝ)
        ≤ C_P * (σ : ℝ) ^ 2 * (((K n : ℝ) + ((0 : ℕ) : ℝ) + 2) * Real.log (n : ℝ)) := by
          rw [mul_assoc (C_P * (σ : ℝ) ^ 2)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) (by positivity)
      _ ≤ C_P * (σ : ℝ) ^ 2 * (((1 / 6 : ℝ) / C_P) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hΦ_le (by positivity)
      _ = (1 / 6) * (σ : ℝ) ^ 2 * (n : ℝ) := by field_simp [hCP.ne']
  have hge : (1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 ≤ rss n (fun t ↦ f t + z t) T := by
    have hsq_nn : 0 ≤ (max (Real.sqrt (approxError n f T) -
        Real.sqrt (C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + ((0 : ℕ) : ℝ) + 2) *
          Real.log (n : ℝ))) 0) ^ 2 := sq_nonneg _
    calc (1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2
        = (1 / 2 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 - (1 / 6 : ℝ) * (σ : ℝ) ^ 2 * (n : ℝ) := by ring
      _ ≤ ‖obsVec n z‖ ^ 2 -
            C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + ((0 : ℕ) : ℝ) + 2) * Real.log (n : ℝ) +
            (max (Real.sqrt (approxError n f T) -
              Real.sqrt (C_P * (σ : ℝ) ^ 2 * ((T.card : ℝ) + ((0 : ℕ) : ℝ) + 2) *
                Real.log (n : ℝ))) 0) ^ 2 :=
          le_add_of_le_of_nonneg (sub_le_sub hnorm_lo hΦ_bound) hsq_nn
      _ ≤ rss n (fun t ↦ f t + z t) T := hlow
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact ⟨hge, lt_of_lt_of_le (by positivity) hge⟩

private lemma step1_approx_good_le {N n : ℕ} {q d : Fin N → ℝ} {f : ℕ → ℝ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} {Cstar : ℝ} (hn : 1 ≤ n)
    (hf : IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂)
    (hd_eq : ∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ))
    {T_star : Finset ℕ} (hTs_card : T_star.card = N)
    (hTs_loc : ∀ j : Fin N, |(T_star.orderEmbOfFin hTs_card j : ℝ) -
      (triangularKink q n j : ℝ)| ≤ Cstar * rBar n) :
    approxError n f T_star ≤ (N : ℝ) ^ 2 * dMax d ^ 2 * Cstar ^ 2 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd_bar : ∀ j : Fin N, |θ₂ j.succ - θ₂ j.castSucc| ≤ dMax d / (n : ℝ) := fun j ↦ by
    rw [hd_eq j, abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (abs_le_dMax d j) hn_pos.le
  have hdist_sq : ∀ j : Fin N, (nearestKnotDist n T_star (triangularKink q n j) : ℝ) ^ 2 ≤
      Cstar ^ 2 * (n : ℝ) * Real.log (n : ℝ) := fun j ↦ by
    let u := T_star.orderEmbOfFin hTs_card j
    have hu_mem : u ∈ T_star ∪ {0, n} := Finset.mem_union_left _ (Finset.orderEmbOfFin_mem _ _ _)
    have hd_le : (nearestKnotDist n T_star (triangularKink q n j) : ℝ) ≤ Cstar * rBar n := by
      have h1 : (nearestKnotDist n T_star (triangularKink q n j) : ℝ) ≤
          (Nat.dist (triangularKink q n j) u : ℝ) := by exact_mod_cast nearestKnotDist_le hu_mem
      have h2 : (Nat.dist (triangularKink q n j) u : ℝ) =
          |(u : ℝ) - (triangularKink q n j : ℝ)| := by
        rcases le_total (triangularKink q n j) u with h | h
        · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
            abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
        · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      exact h1.trans (h2 ▸ hTs_loc j)
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    rw [mul_pow, rBar_def, Real.sq_sqrt (mul_nonneg hn_pos.le hlog_nn)] at hsq
    linarith
  calc approxError n f T_star
      ≤ (N : ℝ) * dMax d ^ 2 / (n : ℝ) *
          ∑ j : Fin N, (nearestKnotDist n T_star (triangularKink q n j) : ℝ) ^ 2 :=
        approxError_le hf hd_bar (dMax_nonneg d) hn T_star
    _ ≤ (N : ℝ) * dMax d ^ 2 / (n : ℝ) *
          ∑ _j : Fin N, (Cstar ^ 2 * (n : ℝ) * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hdist_sq j) (by positivity)
    _ = (N : ℝ) ^ 2 * dMax d ^ 2 * Cstar ^ 2 * Real.log (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne']

private lemma step2_rss_good_le {n N : ℕ} {f z : ℕ → ℝ} {τ : Fin N → ℕ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N τ θ₁ θ₂)
    (hτ_mem : ∀ j : Fin N, τ j ∈ Finset.Icc 1 (n - 1))
    {C_P c₁ : ℝ} (hc₁ : 0 ≤ c₁) (hCP : 0 ≤ C_P) {σ : ℝ≥0}
    (hF : () ∈ projNoiseGoodEvent C_P n σ (fun t (_ : Unit) ↦ z t))
    {T_star : Finset ℕ} (hTs_sub : T_star ⊆ Finset.Icc 1 (n - 1))
    (h2card : 2 * (T_star.card + N) ≤ n) (hn1 : 1 ≤ n)
    (hb : approxError n f T_star ≤ c₁ * Real.log (n : ℝ)) :
    rss n (fun t ↦ f t + z t) T_star ≤
      ‖obsVec n z‖ ^ 2 + (c₁ + 2 * Real.sqrt (c₁ * (C_P * (σ : ℝ) ^ 2 *
        ((T_star.card : ℝ) + (N : ℝ) + 2)))) * Real.log (n : ℝ) := by
  let A_star : Finset ℕ := T_star ∪ Finset.univ.image τ
  have hTsA : T_star ⊆ A_star := Finset.subset_union_left
  have hA_sub : A_star ⊆ Finset.Icc 1 (n - 1) :=
    Finset.union_subset hTs_sub (Finset.image_subset_iff.mpr fun j _ ↦ hτ_mem j)
  have hA_card : A_star.card ≤ T_star.card + N :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans_eq (Finset.card_fin N)) T_star.card)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hF_u :
      (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (n - 1) → 2 * S.card ≤ n →
        ‖(knotSubspace n S).starProjection (obsVec n z)‖ ^ 2 ≤
          C_P * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n) ∧
      |‖obsVec n z‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2| ≤ (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2 := by
    simpa only [projNoiseGoodEvent_def, Set.mem_ofPred_eq] using hF
  let ψ : ℝ := C_P * (σ : ℝ) ^ 2 * ((T_star.card : ℝ) + (N : ℝ) + 2)
  have hψ_nn : 0 ≤ ψ := by dsimp [ψ]; positivity
  have hPA_le :
      ‖(knotSubspace n A_star).starProjection (obsVec n z)‖ ^ 2 ≤ ψ * Real.log (n : ℝ) := by
    have h1 := hF_u.1 A_star hA_sub (by omega)
    have hcard_le : (A_star.card : ℝ) ≤ (T_star.card : ℝ) + (N : ℝ) := by exact_mod_cast hA_card
    dsimp [ψ]; exact h1.trans (by gcongr)
  let vf : EuclideanSpace ℝ (Fin n) :=
    obsVec n f - (knotSubspace n T_star).starProjection (obsVec n f)
  let vz : EuclideanSpace ℝ (Fin n) :=
    obsVec n z - (knotSubspace n T_star).starProjection (obsVec n z)
  have hvf_memA : vf ∈ knotSubspace n A_star := by
    have hfA : obsVec n f ∈ knotSubspace n A_star :=
      obsVec_mem_knotSubspace_of_isContinuousPiecewiseLinear hf fun j ↦
        Finset.mem_union_right T_star (Finset.mem_image_of_mem τ (Finset.mem_univ j))
    exact Submodule.sub_mem _ hfA (knotSubspace_mono hTsA (Submodule.starProjection_apply_mem _ _))
  have hinner_eq : inner ℝ vf vz =
      inner ℝ vf ((knotSubspace n A_star).starProjection (obsVec n z)) := by
    have hz_orth_T : inner ℝ vf ((knotSubspace n T_star).starProjection (obsVec n z)) = 0 := by
      rw [real_inner_comm]
      exact Submodule.sub_starProjection_mem_orthogonal (obsVec n f) _
        (Submodule.starProjection_apply_mem _ _)
    have hz_orth_A : inner ℝ vf (obsVec n z -
        (knotSubspace n A_star).starProjection (obsVec n z)) = 0 :=
      Submodule.sub_starProjection_mem_orthogonal (obsVec n z) vf hvf_memA
    rw [show vz = obsVec n z - (knotSubspace n T_star).starProjection (obsVec n z) from rfl,
      inner_sub_right, hz_orth_T, sub_zero]
    have hobs : obsVec n z = (knotSubspace n A_star).starProjection (obsVec n z) +
        (obsVec n z - (knotSubspace n A_star).starProjection (obsVec n z)) := by abel
    conv_lhs => rhs; rw [hobs]
    rw [inner_add_right, hz_orth_A, add_zero]
  have hcs : |inner ℝ vf vz| ≤ Real.sqrt (c₁ * ψ) * Real.log (n : ℝ) := by
    rw [hinner_eq]
    have h1 := abs_real_inner_le_norm vf ((knotSubspace n A_star).starProjection (obsVec n z))
    have hvf_n : ‖vf‖ ≤ Real.sqrt (c₁ * Real.log (n : ℝ)) := by
      rw [← Real.sqrt_sq (norm_nonneg vf)]
      exact Real.sqrt_le_sqrt (by simpa [approxError_def, rss_def] using hb)
    have hpz_n : ‖(knotSubspace n A_star).starProjection (obsVec n z)‖ ≤
        Real.sqrt (ψ * Real.log (n : ℝ)) := Real.le_sqrt_of_sq_le hPA_le
    refine h1.trans ((mul_le_mul hvf_n hpz_n (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [← Real.sqrt_mul (mul_nonneg hc₁ hlog_nn),
      show (c₁ * Real.log (n : ℝ)) * (ψ * Real.log (n : ℝ)) =
        (c₁ * ψ) * (Real.log (n : ℝ)) ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg hc₁ hψ_nn), Real.sqrt_sq hlog_nn]
  have hvz_sq : ‖vz‖ ^ 2 ≤ ‖obsVec n z‖ ^ 2 := by
    have h1 := rss_eq_norm_sq_sub_proj n z T_star
    rw [rss_def] at h1
    nlinarith [sq_nonneg ‖(knotSubspace n T_star).starProjection (obsVec n z)‖]
  have hrss_eq : rss n (fun t ↦ f t + z t) T_star = ‖vf‖ ^ 2 + 2 * inner ℝ vf vz + ‖vz‖ ^ 2 := by
    rw [rss_def, obsVec_add, map_add, show (obsVec n f + obsVec n z) -
        ((knotSubspace n T_star).starProjection (obsVec n f) +
          (knotSubspace n T_star).starProjection (obsVec n z)) = vf + vz by dsimp [vf, vz]; abel,
      norm_add_sq_real]
  have hvf_sq : ‖vf‖ ^ 2 ≤ c₁ * Real.log (n : ℝ) := by simpa [approxError_def, rss_def] using hb
  have hinner_le : inner ℝ vf vz ≤ Real.sqrt (c₁ * ψ) * Real.log (n : ℝ) :=
    (le_abs_self _).trans hcs
  have hbound : ‖vf‖ ^ 2 + 2 * inner ℝ vf vz + ‖vz‖ ^ 2 ≤
      c₁ * Real.log (n : ℝ) + 2 * (Real.sqrt (c₁ * ψ) * Real.log (n : ℝ)) + ‖obsVec n z‖ ^ 2 := by
    linarith
  linarith

private lemma step7_localization {N n : ℕ} {q d : Fin N → ℝ} {f : ℕ → ℝ}
    {θ₁ θ₂ : Fin (N + 1) → ℝ} (hf : IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂)
    (hd_bar : ∀ i : Fin N, dMin d / (n : ℝ) ≤ |θ₂ i.succ - θ₂ i.castSucc|)
    (hdU : 0 < dMin d) (hδ : 0 < deltaMin q) (hn4 : 4 ≤ n) (hlog_pos : 0 < Real.log (n : ℝ))
    (hsep_ij : ∀ i j : Fin N, i < j →
      triangularKink q n i + Nat.floor ((deltaMin q / 3) * (n : ℝ)) <
        triangularKink q n j - Nat.floor ((deltaMin q / 3) * (n : ℝ)))
    (hL3_bounds : ∀ j : Fin N,
      Nat.floor ((deltaMin q / 3) * (n : ℝ)) < triangularKink q n j ∧
        triangularKink q n j + Nat.floor ((deltaMin q / 3) * (n : ℝ)) < n)
    (hϱ3_ge2 : 2 ≤ (deltaMin q / 3) * (n : ℝ)) (hϱ6_ge2 : 2 ≤ (deltaMin q / 6) * (n : ℝ))
    {T_hat : Finset ℕ} (hcard_eq : T_hat.card = N)
    {c₄ c₆ : ℝ} (hc₄ : 0 ≤ c₄) (hc₆ : 0 < c₆)
    (hc₆_eq : c₆ = (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * sepLowerConst *
      dMin d ^ 2 * (deltaMin q / 3))
    (hc4_lt : c₄ * Real.log (n : ℝ) <
      (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * dMin d ^ 2 * (deltaMin q / 6) ^ 3 * (n : ℝ))
    (hb_That_log : approxError n f T_hat ≤ c₄ * Real.log (n : ℝ)) :
    ∀ j : Fin N, |(T_hat.orderEmbOfFin hcard_eq j : ℝ) - (triangularKink q n j : ℝ)| ≤
      Real.sqrt (c₄ / c₆) * rBar n := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let L₁ : ℕ := Nat.floor ((deltaMin q / 6) * (n : ℝ))
  let L₃ : ℕ := Nat.floor ((deltaMin q / 3) * (n : ℝ))
  have hL₁_le_L₃ : L₁ ≤ L₃ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith only [hδ]) hn_rpos.le)
  have hex_in_I1 : ∀ j : Fin N, ∃ u ∈ T_hat,
      triangularKink q n j - L₁ < u ∧ u ≤ triangularKink q n j + L₁ := by
    intro j
    by_contra hnone; push Not at hnone
    have hno : ∀ u ∈ T_hat ∪ {0, n},
        u ≤ triangularKink q n j - L₁ ∨ triangularKink q n j + L₁ < u := by
      intro u hu
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with huT | rfl | rfl
      · by_cases hlt : triangularKink q n j - L₁ < u
        · exact Or.inr (hnone u huT hlt)
        · exact Or.inl (not_lt.mp hlt)
      · exact Or.inl (by have := (hL3_bounds j).1; omega)
      · exact Or.inr (by have := (hL3_bounds j).2; omega)
    have hlow := approxError_ge_of_no_knot (dUnder := dMin d) (ϱ := deltaMin q / 6) hf hd_bar
      hdU.le (by omega) T_hat j (by positivity) hϱ6_ge2
      (hL₁_le_L₃.trans (hL3_bounds j).1.le) (by have := (hL3_bounds j).2; omega)
      (fun i hi ↦ by
        rcases lt_or_gt_of_ne hi with h | h
        · have := hsep_ij i j h; exact Or.inl (by omega)
        · have := hsep_ij j i h; exact Or.inr (by omega))
      hno
    linarith only [hlow, hb_That_log, hc4_lt]
  choose u hu_mem hu_lo hu_hi using hex_in_I1
  have hu_mono : StrictMono u := by
    intro i j hij
    have h1 := hu_hi i; have h2 := hu_lo j; have h3 := hsep_ij i j hij
    omega
  have hu_eq : u = ⇑(T_hat.orderEmbOfFin hcard_eq) :=
    Finset.orderEmbOfFin_unique hcard_eq hu_mem hu_mono
  intro j
  have hu_unique : ∀ v ∈ T_hat ∪ {0, n},
      triangularKink q n j - L₃ < v → v ≤ triangularKink q n j + L₃ → v = u j := by
    intro v hv hlo hhi
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hvT | rfl | rfl
    · have hv_mem : v ∈ Set.range u := by
        rw [hu_eq, Finset.range_orderEmbOfFin]; exact hvT
      obtain ⟨i, rfl⟩ := hv_mem
      rcases lt_trichotomy i j with hij | rfl | hji
      · have := hsep_ij i j hij; have := hu_hi i; omega
      · rfl
      · have := hsep_ij j i hji; have := hu_lo i; omega
    · have := (hL3_bounds j).1; omega
    · have := (hL3_bounds j).2; omega
  have hdist_u : nearestKnotDist n T_hat (triangularKink q n j) =
      Nat.dist (triangularKink q n j) (u j) := by
    refine le_antisymm (nearestKnotDist_le (Finset.mem_union_left _ (hu_mem j))) ?_
    rw [nearestKnotDist_def]
    refine Finset.le_inf' _ _ fun v hv ↦ ?_
    by_cases hv_in : triangularKink q n j - L₃ < v ∧ v ≤ triangularKink q n j + L₃
    · rw [hu_unique v hv hv_in.1 hv_in.2]
    · have hv_out : v ≤ triangularKink q n j - L₃ ∨ triangularKink q n j + L₃ < v := by omega
      have hdist_uj_le : Nat.dist (triangularKink q n j) (u j) ≤ L₃ := by
        rcases le_total (triangularKink q n j) (u j) with h | h
        · rw [Nat.dist_eq_sub_of_le h]; have := hu_hi j; omega
        · rw [Nat.dist_eq_sub_of_le_right h]; have := hu_lo j; omega
      refine hdist_uj_le.trans ?_
      have hL3_lt := (hL3_bounds j).1
      rcases hv_out with h1 | h2
      · rw [Nat.dist_eq_sub_of_le_right (by omega)]; omega
      · rw [Nat.dist_eq_sub_of_le (by omega)]; omega
  have hdist_le_half : (nearestKnotDist n T_hat (triangularKink q n j) : ℝ) ≤
      (deltaMin q / 3) * (n : ℝ) / 2 := by
    have hL1_le_r : (L₁ : ℝ) ≤ (deltaMin q / 6) * (n : ℝ) :=
      Nat.floor_le (mul_nonneg (by positivity) hn_rpos.le)
    have hdu : Nat.dist (triangularKink q n j) (u j) ≤ L₁ := by
      rcases le_total (triangularKink q n j) (u j) with h | h
      · rw [Nat.dist_eq_sub_of_le h]; have := hu_hi j; omega
      · rw [Nat.dist_eq_sub_of_le_right h]; have := hu_lo j; omega
    have hdu_r : (Nat.dist (triangularKink q n j) (u j) : ℝ) ≤ (L₁ : ℝ) := by exact_mod_cast hdu
    have hdist_r : (nearestKnotDist n T_hat (triangularKink q n j) : ℝ) =
        (Nat.dist (triangularKink q n j) (u j) : ℝ) := congrArg Nat.cast hdist_u
    rw [show (deltaMin q / 3) * (n : ℝ) / 2 = (deltaMin q / 6) * (n : ℝ) by ring]
    linarith only [hdist_r, hdu_r, hL1_le_r]
  have hlow_b := approxError_ge_of_unique_knot (dUnder := dMin d) (ϱ := deltaMin q / 3) hf hd_bar
    hdU.le (by omega) T_hat j (by positivity) hϱ3_ge2 (hL3_bounds j).1.le (hL3_bounds j).2.le
    (fun i hi ↦ by
      rcases lt_or_gt_of_ne hi with h | h
      · have := hsep_ij i j h; exact Or.inl (by omega)
      · have := hsep_ij j i h; exact Or.inr (by omega))
    (u j) (hu_unique) hdist_le_half
  have hsq_bound : (nearestKnotDist n T_hat (triangularKink q n j) : ℝ) ^ 2 ≤
      (Real.sqrt (c₄ / c₆) * rBar n) ^ 2 := by
    have h1 : c₆ * (nearestKnotDist n T_hat (triangularKink q n j) : ℝ) ^ 2 / (n : ℝ) ≤
        c₄ * Real.log (n : ℝ) := by rw [hc₆_eq]; exact hlow_b.trans hb_That_log
    have h2 : (nearestKnotDist n T_hat (triangularKink q n j) : ℝ) ^ 2 ≤
        (c₄ / c₆) * ((n : ℝ) * Real.log (n : ℝ)) := by
      calc (nearestKnotDist n T_hat (triangularKink q n j) : ℝ) ^ 2
          = ((n : ℝ) / c₆) *
              (c₆ * (nearestKnotDist n T_hat (triangularKink q n j) : ℝ) ^ 2 / (n : ℝ)) := by
            field_simp [hc₆.ne', hn_rpos.ne']
        _ ≤ ((n : ℝ) / c₆) * (c₄ * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (c₄ / c₆) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
    rwa [mul_pow, rBar_def, Real.sq_sqrt (mul_nonneg hn_rpos.le hlog_pos.le),
      Real.sq_sqrt (div_nonneg hc₄ hc₆.le)]
  have habs_eq : |(T_hat.orderEmbOfFin hcard_eq j : ℝ) - (triangularKink q n j : ℝ)| =
      (nearestKnotDist n T_hat (triangularKink q n j) : ℝ) := by
    rw [← congr_fun hu_eq j, hdist_u]
    rcases le_total (triangularKink q n j) (u j) with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  rw [habs_eq]
  exact le_of_sq_le_sq hsq_bound (mul_nonneg (Real.sqrt_nonneg _) (rBar_nonneg n))

/-- Deterministic 7-step consistency of any sSIC-optimal candidate relative to a localized path
element $\mathcal{T}^\star$ ($N \ge 1$, Supplement Theorem S5.1). The localization constant
$C \ge 0$ depends only on $(N, q, d, \sigma, C_P, C_\star)$. -/
theorem sSIC_consistent_on_event {N : ℕ} (hN : 0 < N) {q d : Fin N → ℝ}
    (hq : StrictMono q) (hq01 : ∀ j, q j ∈ Set.Ioo 0 1) (hd : ∀ j, d j ≠ 0)
    {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ)
    {C_P : ℝ} (hCP : 0 < C_P) (Cstar : ℝ) :
    ∃ C ≥ 0, ∀ {K : ℕ → ℕ},
      Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {f z : ℕ → ℝ} {θ₁ θ₂ : Fin (N + 1) → ℝ},
        IsContinuousPiecewiseLinear f n N (triangularKink q n) θ₁ θ₂ →
        (∀ j, θ₂ j.succ - θ₂ j.castSucc = d j / (n : ℝ)) →
        () ∈ projNoiseGoodEvent C_P n σ (fun t (_ : Unit) ↦ z t) →
        ∀ {𝒞 : Finset (Finset ℕ)} {T_star T_hat : Finset ℕ},
          (∀ T ∈ 𝒞, T ⊆ Finset.Icc 1 (n - 1)) →
          (∀ T ∈ 𝒞, T.card ≤ K n) →
          T_star ∈ 𝒞 →
          (∃ hcard : T_star.card = N, ∀ j : Fin N,
            |(T_star.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ Cstar * rBar n) →
          T_hat ∈ 𝒞 →
          sSIC n γ (fun t ↦ f t + z t) T_hat ≤ sSIC n γ (fun t ↦ f t + z t) T_star →
          ∃ hcard : T_hat.card = N, ∀ j : Fin N,
            |(T_hat.orderEmbOfFin hcard j : ℝ) - (triangularKink q n j : ℝ)| ≤ C * rBar n := by
  let δmin : ℝ := deltaMin q
  let dUnder : ℝ := dMin d
  have hδ : 0 < δmin := deltaMin_pos hq hq01
  have hdU : 0 < dUnder := dMin_pos hN hd
  have hsig : 0 < signalStrengthLowerConst := signalStrengthLowerConst_pos
  have hsep_pos : 0 < sepLowerConst := sepLowerConst_pos
  let c₁ : ℝ := (N : ℝ) ^ 2 * dMax d ^ 2 * Cstar ^ 2
  let c₂ : ℝ := c₁ + 2 * Real.sqrt (c₁ * (C_P * (σ : ℝ) ^ 2 * (2 * (N : ℝ) + 2)))
  let c₃ : ℝ := (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * dUnder ^ 2 * (δmin / 3) ^ 3
  let ε_cut : ℝ := min ((1 / 64 : ℝ) * (σ : ℝ) ^ 2) c₃
  let Φ_N_coef : ℝ := C_P * (σ : ℝ) ^ 2 * (2 * (N : ℝ) + 2)
  let c₄ : ℝ := (2 * Real.sqrt Φ_N_coef + Real.sqrt c₂) ^ 2
  let c₅ : ℝ := (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * dUnder ^ 2 * (δmin / 6) ^ 3
  let c₆ : ℝ := (1 / 8 : ℝ) * signalStrengthLowerConst ^ 2 * sepLowerConst * dUnder ^ 2 *
    (δmin / 3)
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hc₃ : 0 < c₃ := by dsimp [c₃]; positivity
  have hε : 0 < ε_cut := lt_min (by positivity) hc₃
  have hc₄ : 0 ≤ c₄ := sq_nonneg _
  have hc₅ : 0 < c₅ := by dsimp [c₅]; positivity
  have hc₆ : 0 < c₆ := by dsimp [c₆]; positivity
  let C : ℝ := Real.sqrt (c₄ / c₆)
  refine ⟨C, Real.sqrt_nonneg _, fun {K} hK ↦ ?_⟩
  let logGap : ℝ := Real.log (1 + ε_cut / (8 * (σ : ℝ) ^ 2))
  have hlogGap : 0 < logGap :=
    Real.log_pos (by linarith [show 0 < ε_cut / (8 * (σ : ℝ) ^ 2) by positivity])
  obtain ⟨n_sep, hn_sep⟩ := kink_intervals_disjoint_and_interior hq hq01
  obtain ⟨n_pos, hn_pos⟩ := rss_pos_of_projNoiseGoodEvent hq hq01 hσ hCP hK
  obtain ⟨n_kn, hn_kn⟩ := exists_nat_kn_add_le K hK N
    (min ((1 / 16) * ε_cut / (C_P * (σ : ℝ) ^ 2)) ((1 / 6) / C_P)) (by positivity)
  obtain ⟨n_c2, hn_c2⟩ := exists_nat_log_rpow_le_mul 1 (c₂ + 1)
    (min ((1 / 4) * ε_cut) ((1 / 2) * (σ : ℝ) ^ 2)) (by positivity)
  obtain ⟨n_gam, hn_gam⟩ := exists_nat_log_rpow_le_mul γ (2 * (N : ℝ) + 1) logGap hlogGap
  obtain ⟨n_over, hn_over⟩ := exists_nat_log_mul_lt_rpow γ
    ((3 * C_P * (2 * (N : ℝ) + 3) + 3 * c₂ / (σ : ℝ) ^ 2) / 2) hγ
  obtain ⟨n_loc, hn_loc⟩ := exists_nat_log_rpow_le_mul 1 (c₄ + 1) c₅ hc₅
  refine ⟨max (max (max n_sep n_pos) (max n_kn n_c2)) (max (max n_gam n_over) n_loc),
    fun n hn {f z θ₁ θ₂} hf hd_eq hF {𝒞 T_star T_hat} h𝒞_sub h𝒞_card hTs_mem hTs_loc_ex
      hThat_mem hThat_le ↦ ?_⟩
  have hn_sep_le : n_sep ≤ n :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hn
  have hn_pos_le : n_pos ≤ n :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _) |>.trans hn
  have hn_kn' :=
    hn_kn n (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hn)
  have hn_c2' :=
    hn_c2 n (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) |>.trans hn)
  have hn_gam' :=
    hn_gam n (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hn)
  have hn_over' :=
    hn_over n (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _) |>.trans hn)
  have hn_loc' := hn_loc n ((le_max_right _ _).trans (le_max_right _ _) |>.trans hn)
  rcases hn_sep n hn_sep_le with ⟨hn4, hτ_bounds, hsep_ij, hL3_bounds, hϱ3_ge2, hϱ6_ge2⟩
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hd_bar : ∀ i : Fin N, dUnder / (n : ℝ) ≤ |θ₂ i.succ - θ₂ i.castSucc| := fun i ↦ by
    rw [hd_eq i, abs_div, abs_of_pos hn_rpos]
    exact div_le_div_of_nonneg_right (dMin_le_abs d i) hn_rpos.le
  have hτ_mem : ∀ j : Fin N, triangularKink q n j ∈ Finset.Icc 1 (n - 1) := fun j ↦
    Finset.mem_Icc.mpr ⟨(hτ_bounds j).1.le, Nat.le_sub_one_of_lt (hτ_bounds j).2⟩
  rcases hTs_loc_ex with ⟨hTs_card, hTs_loc⟩
  -- Universal RSS positivity for T_hat and T_star
  obtain ⟨hrss_That_lo, hrss_That_pos⟩ :=
    hn_pos n hn_pos_le hf hF T_hat (h𝒞_sub T_hat hThat_mem) (h𝒞_card T_hat hThat_mem)
  obtain ⟨hrss_Ts_lo, hrss_Ts_pos⟩ :=
    hn_pos n hn_pos_le hf hF T_star (h𝒞_sub T_star hTs_mem) (h𝒞_card T_star hTs_mem)
  -- Step 1 & Step 2
  have hb_Ts : approxError n f T_star ≤ c₁ * Real.log (n : ℝ) :=
    step1_approx_good_le (by omega) hf hd_eq hTs_card hTs_loc
  have hrss_Ts_le :
      rss n (fun t ↦ f t + z t) T_star ≤ ‖obsVec n z‖ ^ 2 + c₂ * Real.log (n : ℝ) := by
    have h2 := step2_rss_good_le hf hτ_mem hc₁ hCP.le hF (h𝒞_sub T_star hTs_mem)
      (by have := hn_kn'.2.1; have := h𝒞_card T_star hTs_mem; omega) (by omega) hb_Ts
    rw [hTs_card, show (N : ℝ) + (N : ℝ) + 2 = 2 * (N : ℝ) + 2 by ring] at h2
    exact h2
  have hF_u :
      (∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (n - 1) → 2 * S.card ≤ n →
        ‖(knotSubspace n S).starProjection (obsVec n z)‖ ^ 2 ≤
          C_P * (σ : ℝ) ^ 2 * ((S.card : ℝ) + 2) * Real.log n) ∧
      |‖obsVec n z‖ ^ 2 - (n : ℝ) * (σ : ℝ) ^ 2| ≤ (1 / 2) * (n : ℝ) * (σ : ℝ) ^ 2 := by
    simpa only [projNoiseGoodEvent_def, Set.mem_ofPred_eq] using hF
  have hnorm_z_hi : ‖obsVec n z‖ ^ 2 ≤ (3 / 2 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 := by
    linarith only [(abs_le.mp hF_u.2).2]
  have hrss_Ts_hi : rss n (fun t ↦ f t + z t) T_star ≤ 2 * (n : ℝ) * (σ : ℝ) ^ 2 := by
    have hc2_bd := hn_c2'.2; rw [Real.rpow_one] at hc2_bd
    have : c₂ * Real.log (n : ℝ) ≤ (1 / 2) * (σ : ℝ) ^ 2 * (n : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith only [hc₂]) hlog_pos.le).trans
        (hc2_bd.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn_rpos.le))
    linarith only [hrss_Ts_le, hnorm_z_hi, this]
  -- Step 3 applied to T_hat
  let X : ℕ → ℝ := fun t ↦ f t + z t
  let Φ_hat_sq : ℝ := C_P * (σ : ℝ) ^ 2 * ((T_hat.card : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ)
  have hΦ_hat_nn : 0 ≤ Φ_hat_sq := by positivity
  have hrss_That_low := rss_lower_core hf hτ_mem hCP.le hF (h𝒞_sub T_hat hThat_mem)
    (by have := hn_kn'.2.1; have := h𝒞_card T_hat hThat_mem; omega)
  dsimp only at hrss_That_low
  have hΦ_hat_le_eps : Φ_hat_sq ≤ (1 / 16) * ε_cut * (n : ℝ) := by
    have hcard_le : (T_hat.card : ℝ) + (N : ℝ) + 2 ≤ (K n : ℝ) + (N : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right (h𝒞_card T_hat hThat_mem) N) 2
    calc Φ_hat_sq ≤ C_P * (σ : ℝ) ^ 2 * (((K n : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ)) := by
          dsimp [Φ_hat_sq]; rw [mul_assoc (C_P * (σ : ℝ) ^ 2)]; gcongr
      _ ≤ C_P * (σ : ℝ) ^ 2 * (((1 / 16) * ε_cut / (C_P * (σ : ℝ) ^ 2)) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (hn_kn'.2.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_rpos.le))
            (by positivity)
      _ = (1 / 16) * ε_cut * (n : ℝ) := by field_simp [hCP.ne', hσ.ne']
  -- Step 4: exclude large approximation error b(T_hat) ≥ ε_cut * n
  have hb_That_lt : approxError n f T_hat < ε_cut * (n : ℝ) := by
    by_contra hlarge; push Not at hlarge
    have hsqrt_ge : Real.sqrt (ε_cut * (n : ℝ)) ≤ Real.sqrt (approxError n f T_hat) :=
      Real.sqrt_le_sqrt hlarge
    have hsqrt_Φ : Real.sqrt Φ_hat_sq ≤ (1 / 4) * Real.sqrt (ε_cut * (n : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 4),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith only [hΦ_hat_le_eps])
    have hmax_sq : (9 / 16 : ℝ) * ε_cut * (n : ℝ) ≤
        (max (Real.sqrt (approxError n f T_hat) - Real.sqrt Φ_hat_sq) 0) ^ 2 := by
      have h1 : (3 / 4 : ℝ) * Real.sqrt (ε_cut * (n : ℝ)) ≤
          max (Real.sqrt (approxError n f T_hat) - Real.sqrt Φ_hat_sq) 0 :=
        le_max_of_le_left (by linarith only [hsqrt_ge, hsqrt_Φ])
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rwa [mul_pow, Real.sq_sqrt (by positivity),
        show ((3 / 4 : ℝ) ^ 2 * (ε_cut * (n : ℝ))) = (9 / 16) * ε_cut * (n : ℝ) by ring] at h2
    have hrss_That_eps : ‖obsVec n z‖ ^ 2 + (1 / 2) * ε_cut * (n : ℝ) ≤ rss n X T_hat := by
      have hlow' : ‖obsVec n z‖ ^ 2 - Φ_hat_sq +
          (max (Real.sqrt (approxError n f T_hat) - Real.sqrt Φ_hat_sq) 0) ^ 2 ≤ rss n X T_hat :=
        hrss_That_low
      linarith only [hlow', hmax_sq, hΦ_hat_le_eps]
    have hc2_eps : c₂ * Real.log (n : ℝ) ≤ (1 / 4) * ε_cut * (n : ℝ) := by
      have hc2_bd := hn_c2'.2; rw [Real.rpow_one] at hc2_bd
      exact (mul_le_mul_of_nonneg_right (by linarith only [hc₂]) hlog_pos.le).trans
        (hc2_bd.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_rpos.le))
    have hratio : 1 + ε_cut / (8 * (σ : ℝ) ^ 2) ≤ rss n X T_hat / rss n X T_star := by
      rw [le_div_iff₀ hrss_Ts_pos]
      have hrss_Ts_le' : rss n X T_star ≤ ‖obsVec n z‖ ^ 2 + c₂ * Real.log (n : ℝ) := hrss_Ts_le
      have h1 : rss n X T_star + (1 / 4) * ε_cut * (n : ℝ) ≤ rss n X T_hat := by
        linarith only [hrss_Ts_le', hrss_That_eps, hc2_eps]
      have h2 : (ε_cut / (8 * (σ : ℝ) ^ 2)) * rss n X T_star ≤ (1 / 4) * ε_cut * (n : ℝ) := by
        calc (ε_cut / (8 * (σ : ℝ) ^ 2)) * rss n X T_star
            ≤ (ε_cut / (8 * (σ : ℝ) ^ 2)) * (2 * (n : ℝ) * (σ : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hrss_Ts_hi (by positivity)
          _ = (1 / 4) * ε_cut * (n : ℝ) := by field_simp [hσ.ne']; ring
      rw [add_mul, one_mul]; linarith only [h1, h2]
    have hlog_div : Real.log (rss n X T_hat / (n : ℝ)) - Real.log (rss n X T_star / (n : ℝ)) =
        Real.log (rss n X T_hat / rss n X T_star) := by
      rw [← Real.log_div (div_pos hrss_That_pos hn_rpos).ne' (div_pos hrss_Ts_pos hn_rpos).ne',
        div_div_div_cancel_right₀ hn_rpos.ne']
    have hsSIC_diff :
        (n : ℝ) * logGap - 2 * (N : ℝ) * (Real.log (n : ℝ)) ^ γ ≤
          sSIC n γ X T_hat - sSIC n γ X T_star := by
      rw [sSIC_def, sSIC_def, hTs_card]
      have hlog_ge := Real.log_le_log (by positivity) hratio
      rw [← hlog_div] at hlog_ge
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hn_rpos.le
      rw [mul_sub] at hmul
      have hpen : -2 * (N : ℝ) * (Real.log (n : ℝ)) ^ γ ≤
          (2 * (T_hat.card : ℝ) + 3) * (Real.log (n : ℝ)) ^ γ -
            (2 * (N : ℝ) + 3) * (Real.log (n : ℝ)) ^ γ := by
        have h1 : (0 : ℝ) ≤ 2 * (T_hat.card : ℝ) * (Real.log (n : ℝ)) ^ γ :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hlog_pos.le _)
        linarith only [h1]
      linarith only [hmul, hpen]
    have hgam_lt : 2 * (N : ℝ) * (Real.log (n : ℝ)) ^ γ < (n : ℝ) * logGap := by
      have h1 := hn_gam'.2
      have hpow_pos : 0 < (Real.log (n : ℝ)) ^ γ := Real.rpow_pos_of_pos hlog_pos γ
      linarith only [h1, hpow_pos]
    linarith only [hsSIC_diff, hgam_lt, (hThat_le : sSIC n γ X T_hat ≤ sSIC n γ X T_star)]
  -- From b(T_hat) < ε_cut * n, exclude T_hat.card < N via pigeonhole + approxError_ge_of_no_knot
  have hcard_ge : N ≤ T_hat.card := by
    by_contra hlt_N; push Not at hlt_N
    let L₃ : ℕ := Nat.floor ((deltaMin q / 3) * (n : ℝ))
    let I : Fin N → Finset ℕ := fun j ↦
      Finset.Ioc (triangularKink q n j - L₃) (triangularKink q n j + L₃)
    have hdisj : Pairwise fun i j : Fin N ↦ Disjoint (I i) (I j) := fun i j hij ↦ by
      dsimp only; rw [Finset.disjoint_left]; intro u hui huj
      simp only [I, Finset.mem_Ioc] at hui huj
      rcases lt_or_gt_of_ne hij with h | h
      · have := hsep_ij i j h; omega
      · have := hsep_ij j i h; omega
    have hex_empty : ∃ j : Fin N, ∀ u ∈ T_hat, u ∉ I j := by
      by_contra hall; push Not at hall
      choose g hg_mem hg_I using hall
      have hg_inj : Function.Injective g := fun i j heq ↦ by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (hg_I i) (heq ▸ hg_I j)
      have hcard_le : N ≤ T_hat.card := by
        calc N = (Finset.univ.image g).card := by
              rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
          _ ≤ T_hat.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ ↦ hg_mem j)
      omega
    obtain ⟨j₀, hj₀⟩ := hex_empty
    have hno : ∀ u ∈ T_hat ∪ {0, n},
        u ≤ triangularKink q n j₀ - L₃ ∨ triangularKink q n j₀ + L₃ < u := by
      intro u hu
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with huT | rfl | rfl
      · have hnot := hj₀ u huT
        simp only [I, Finset.mem_Ioc, not_and, not_le] at hnot
        by_cases h1 : triangularKink q n j₀ - L₃ < u
        · exact Or.inr (hnot h1)
        · exact Or.inl (not_lt.mp h1)
      · exact Or.inl (by omega)
      · exact Or.inr (hL3_bounds j₀).2
    have hlow := approxError_ge_of_no_knot (dUnder := dUnder) (ϱ := deltaMin q / 3) hf hd_bar
      hdU.le (by omega) T_hat j₀ (by positivity) hϱ3_ge2 (hL3_bounds j₀).1.le
      (hL3_bounds j₀).2.le
      (fun i hi ↦ by
        rcases lt_or_gt_of_ne hi with h | h
        · have := hsep_ij i j₀ h; exact Or.inl (by omega)
        · have := hsep_ij j₀ i h; exact Or.inr (by omega))
      hno
    have hc3_le : ε_cut ≤ c₃ := min_le_right _ _
    have hn_le : c₃ * (n : ℝ) ≤ approxError n f T_hat := hlow
    have hcontr : ε_cut * (n : ℝ) ≤ approxError n f T_hat :=
      (mul_le_mul_of_nonneg_right hc3_le hn_rpos.le).trans hn_le
    linarith only [hcontr, hb_That_lt]
  -- Step 5: upper bound RSS(T_hat) ≤ 2 n σ² when b(T_hat) < ε_cut * n, and log-ratio bound
  have hrss_That_hi : rss n X T_hat ≤ 2 * (n : ℝ) * (σ : ℝ) ^ 2 := by
    have hb_sqrt : Real.sqrt (approxError n f T_hat) ≤ (1 / 8) * (σ : ℝ) * Real.sqrt (n : ℝ) := by
      have h1 : approxError n f T_hat ≤ (1 / 64) * (σ : ℝ) ^ 2 * (n : ℝ) :=
        hb_That_lt.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_rpos.le)
      rw [show (1 / 64 : ℝ) * (σ : ℝ) ^ 2 * (n : ℝ) =
          ((1 / 8) * (σ : ℝ) * Real.sqrt (n : ℝ)) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt hn_rpos.le]; ring] at h1
      exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    have hz_sqrt : ‖obsVec n z - (knotSubspace n T_hat).starProjection (obsVec n z)‖ ≤
        (5 / 4) * (σ : ℝ) * Real.sqrt (n : ℝ) := by
      have h1 : ‖obsVec n z - (knotSubspace n T_hat).starProjection (obsVec n z)‖ ^ 2 ≤
          (3 / 2 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 := by
        rw [← rss_def, rss_eq_norm_sq_sub_proj]
        linarith only [hnorm_z_hi, sq_nonneg ‖(knotSubspace n T_hat).starProjection (obsVec n z)‖]
      have h2 : (3 / 2 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 ≤
          ((5 / 4) * (σ : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hn_rpos.le]; nlinarith only [sq_nonneg (σ : ℝ), hn_rpos]
      exact le_of_sq_le_sq (h1.trans h2) (by positivity)
    have hX_norm : ‖obsVec n X - (knotSubspace n T_hat).starProjection (obsVec n X)‖ ≤
        (11 / 8) * (σ : ℝ) * Real.sqrt (n : ℝ) := by
      have hsub : obsVec n X - (knotSubspace n T_hat).starProjection (obsVec n X) =
          (obsVec n f - (knotSubspace n T_hat).starProjection (obsVec n f)) +
            (obsVec n z - (knotSubspace n T_hat).starProjection (obsVec n z)) := by
        change obsVec n (fun t ↦ f t + z t) - _ = _
        rw [obsVec_add, map_add]; abel
      rw [hsub]
      refine (norm_add_le _ _).trans ?_
      have hf_norm : ‖obsVec n f - (knotSubspace n T_hat).starProjection (obsVec n f)‖ =
          Real.sqrt (approxError n f T_hat) := by
        rw [approxError_def, rss_def, Real.sqrt_sq (norm_nonneg _)]
      linarith only [hb_sqrt, hz_sqrt, hf_norm]
    rw [rss_def]
    calc ‖obsVec n X - (knotSubspace n T_hat).starProjection (obsVec n X)‖ ^ 2
        ≤ ((11 / 8) * (σ : ℝ) * Real.sqrt (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hX_norm 2
      _ = (121 / 64) * (n : ℝ) * (σ : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hn_rpos.le]; ring
      _ ≤ 2 * (n : ℝ) * (σ : ℝ) ^ 2 := by
          nlinarith only [sq_nonneg (σ : ℝ), hn_rpos]
  let D : ℝ := rss n X T_hat - rss n X T_star
  have hD_low : (max (Real.sqrt (approxError n f T_hat) - Real.sqrt Φ_hat_sq) 0) ^ 2 -
      Φ_hat_sq - c₂ * Real.log (n : ℝ) ≤ D := by
    have hrss_That_low' : ‖obsVec n z‖ ^ 2 - Φ_hat_sq +
        (max (Real.sqrt (approxError n f T_hat) - Real.sqrt Φ_hat_sq) 0) ^ 2 ≤ rss n X T_hat :=
      hrss_That_low
    have hrss_Ts_le' : rss n X T_star ≤ ‖obsVec n z‖ ^ 2 + c₂ * Real.log (n : ℝ) := hrss_Ts_le
    dsimp [D]; linarith only [hrss_That_low', hrss_Ts_le']
  have hlog_step5 : (D ≤ 0 → 3 * D / (σ : ℝ) ^ 2 ≤
        (n : ℝ) * Real.log (rss n X T_hat / rss n X T_star)) ∧
      (0 < D → 0 ≤ (n : ℝ) * Real.log (rss n X T_hat / rss n X T_star)) := by
    refine ⟨fun hD0 ↦ ?_, fun hDpos ↦ ?_⟩
    · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hrss_That_pos hrss_Ts_pos)
      rw [inv_div, show 1 - rss n (fun t ↦ f t + z t) T_star / rss n (fun t ↦ f t + z t) T_hat =
          D / rss n (fun t ↦ f t + z t) T_hat by
        dsimp [D, X]; field_simp [hrss_That_pos.ne']] at h1
      have h2 : (n : ℝ) * (D / rss n X T_hat) ≤
          (n : ℝ) * Real.log (rss n X T_hat / rss n X T_star) :=
        mul_le_mul_of_nonneg_left h1 hn_rpos.le
      have h3 : 3 * D / (σ : ℝ) ^ 2 ≤ (n : ℝ) * (D / rss n X T_hat) := by
        have hpos_den : 0 < (1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 := by positivity
        have hdiv : (-D) / rss n X T_hat ≤ (-D) / ((1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by linarith only [hD0]) hpos_den hrss_That_lo
        have heq1 : (n : ℝ) * (D / rss n X T_hat) = -(n : ℝ) * ((-D) / rss n X T_hat) := by ring
        have heq2 : 3 * D / (σ : ℝ) ^ 2 =
            -(n : ℝ) * ((-D) / ((1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2)) := by
          field_simp [hn_rpos.ne', hσ.ne']
        rw [heq1, heq2]; linarith only [mul_le_mul_of_nonneg_left hdiv hn_rpos.le]
      exact h3.trans h2
    · refine mul_nonneg hn_rpos.le (Real.log_nonneg ((one_le_div hrss_Ts_pos).mpr ?_))
      dsimp [D] at hDpos; linarith only [hDpos]
  -- Step 6: exclude T_hat.card > N
  have hcard_le : T_hat.card ≤ N := by
    by_contra hgt_N; push Not at hgt_N
    have hm_pos : 1 ≤ T_hat.card - N := by omega
    have hlog_div : Real.log (rss n X T_hat / (n : ℝ)) - Real.log (rss n X T_star / (n : ℝ)) =
        Real.log (rss n X T_hat / rss n X T_star) := by
      rw [← Real.log_div (div_pos hrss_That_pos hn_rpos).ne' (div_pos hrss_Ts_pos hn_rpos).ne',
        div_div_div_cancel_right₀ hn_rpos.ne']
    have hmul_log :
        (n : ℝ) * Real.log (rss n X T_hat / (n : ℝ)) -
          (n : ℝ) * Real.log (rss n X T_star / (n : ℝ)) =
            (n : ℝ) * Real.log (rss n X T_hat / rss n X T_star) := by
      rw [← mul_sub, hlog_div]
    have hs_eq : sSIC n γ X T_hat - sSIC n γ X T_star =
        (n : ℝ) * Real.log (rss n X T_hat / rss n X T_star) +
          2 * ((T_hat.card - N : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ γ := by
      rw [sSIC_def, sSIC_def, Nat.cast_sub hgt_N.le, hTs_card]; linarith only [hmul_log]
    rcases le_or_gt D 0 with hD0 | hDpos
    · have hcard_rel : (T_hat.card : ℝ) + (N : ℝ) + 2 ≤
          (2 * (N : ℝ) + 3) * ((T_hat.card - N : ℕ) : ℝ) := by
        have hm1 : (1 : ℝ) ≤ ((T_hat.card - N : ℕ) : ℝ) := by exact_mod_cast hm_pos
        have hcast : (T_hat.card : ℝ) = (N : ℝ) + ((T_hat.card - N : ℕ) : ℝ) := by
          rw [← Nat.cast_add, Nat.add_sub_cancel' hgt_N.le]
        nlinarith only [hm1, hcast, (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ))]
      have hD_neg_bd : -(Φ_hat_sq + c₂ * Real.log (n : ℝ)) ≤ D := by
        have hsq_nn : 0 ≤
            (max (Real.sqrt (approxError n f T_hat) - Real.sqrt Φ_hat_sq) 0) ^ 2 :=
          sq_nonneg _
        linarith only [hD_low, hsq_nn]
      have hlog_lb : -(3 * (Φ_hat_sq + c₂ * Real.log (n : ℝ)) / (σ : ℝ) ^ 2) ≤
          (n : ℝ) * Real.log (rss n X T_hat / rss n X T_star) := by
        have h1 := hlog_step5.1 hD0
        have h2 : -(3 * (Φ_hat_sq + c₂ * Real.log (n : ℝ)) / (σ : ℝ) ^ 2) ≤
            3 * D / (σ : ℝ) ^ 2 := by
          rw [show -(3 * (Φ_hat_sq + c₂ * Real.log (n : ℝ)) / (σ : ℝ) ^ 2) =
            (3 / (σ : ℝ) ^ 2) * -(Φ_hat_sq + c₂ * Real.log (n : ℝ)) by ring,
            show 3 * D / (σ : ℝ) ^ 2 = (3 / (σ : ℝ) ^ 2) * D by ring]
          exact mul_le_mul_of_nonneg_left hD_neg_bd (by positivity)
        linarith only [h1, h2]
      have hlin_bd : 3 * (Φ_hat_sq + c₂ * Real.log (n : ℝ)) / (σ : ℝ) ^ 2 ≤
          ((T_hat.card - N : ℕ) : ℝ) *
            ((3 * C_P * (2 * (N : ℝ) + 3) + 3 * c₂ / (σ : ℝ) ^ 2) * Real.log (n : ℝ)) := by
        have hm1 : (1 : ℝ) ≤ ((T_hat.card - N : ℕ) : ℝ) := by exact_mod_cast hm_pos
        have h1 : 3 * Φ_hat_sq / (σ : ℝ) ^ 2 =
            3 * C_P * ((T_hat.card : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ) := by
          dsimp [Φ_hat_sq]; field_simp [hσ.ne']
        have h2 : 3 * C_P * ((T_hat.card : ℝ) + (N : ℝ) + 2) * Real.log (n : ℝ) ≤
            ((T_hat.card - N : ℕ) : ℝ) * (3 * C_P * (2 * (N : ℝ) + 3) * Real.log (n : ℝ)) := by
          rw [show ((T_hat.card - N : ℕ) : ℝ) *
              (3 * C_P * (2 * (N : ℝ) + 3) * Real.log (n : ℝ)) =
            3 * C_P * ((2 * (N : ℝ) + 3) * ((T_hat.card - N : ℕ) : ℝ)) * Real.log (n : ℝ) by ring]
          gcongr
        have h3 : 3 * c₂ * Real.log (n : ℝ) / (σ : ℝ) ^ 2 ≤
            ((T_hat.card - N : ℕ) : ℝ) * (3 * c₂ / (σ : ℝ) ^ 2 * Real.log (n : ℝ)) := by
          rw [show 3 * c₂ * Real.log (n : ℝ) / (σ : ℝ) ^ 2 =
            1 * (3 * c₂ / (σ : ℝ) ^ 2 * Real.log (n : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right hm1 (by positivity)
        linarith only [h1, h2, h3, show 3 * (Φ_hat_sq + c₂ * Real.log (n : ℝ)) / (σ : ℝ) ^ 2 =
          3 * Φ_hat_sq / (σ : ℝ) ^ 2 + 3 * c₂ * Real.log (n : ℝ) / (σ : ℝ) ^ 2 by ring]
      have hgam_strict : (3 * C_P * (2 * (N : ℝ) + 3) + 3 * c₂ / (σ : ℝ) ^ 2) * Real.log (n : ℝ) <
          2 * (Real.log (n : ℝ)) ^ γ := by linarith only [hn_over'.2]
      have hm_pos_r : (0 : ℝ) < ((T_hat.card - N : ℕ) : ℝ) := by exact_mod_cast hm_pos
      have hgap :
          ((T_hat.card - N : ℕ) : ℝ) *
              ((3 * C_P * (2 * (N : ℝ) + 3) + 3 * c₂ / (σ : ℝ) ^ 2) * Real.log (n : ℝ)) <
            2 * ((T_hat.card - N : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ γ := by
        have hmul := mul_lt_mul_of_pos_left hgam_strict hm_pos_r
        linarith only [hmul, show 2 * ((T_hat.card - N : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ γ =
          2 * (((T_hat.card - N : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ γ) by ring]
      linarith only [hs_eq, hlog_lb, hlin_bd, hgap,
        (hThat_le : sSIC n γ X T_hat ≤ sSIC n γ X T_star)]
    · have h1 := hlog_step5.2 hDpos
      have hm_pos_r : (0 : ℝ) < ((T_hat.card - N : ℕ) : ℝ) := by exact_mod_cast hm_pos
      have hpow_pos : 0 < (Real.log (n : ℝ)) ^ γ := Real.rpow_pos_of_pos hlog_pos γ
      linarith only [hs_eq, h1, mul_pos (mul_pos zero_lt_two hm_pos_r) hpow_pos,
        (hThat_le : sSIC n γ X T_hat ≤ sSIC n γ X T_star)]
  -- Step 7: T_hat.card = N and O(rBar n) localization
  have hcard_eq : T_hat.card = N := le_antisymm hcard_le hcard_ge
  refine ⟨hcard_eq, ?_⟩
  have hrss_le : rss n X T_hat ≤ rss n X T_star := by
    by_contra hgt; push Not at hgt
    have hThat_le' := hThat_le
    rw [sSIC_def, sSIC_def, hTs_card, hcard_eq] at hThat_le'
    have hlog_lt := Real.log_lt_log (div_pos hrss_Ts_pos hn_rpos)
      (div_lt_div_of_pos_right hgt hn_rpos)
    linarith only [hThat_le', mul_lt_mul_of_pos_left hlog_lt hn_rpos]
  have hD_le0 : D ≤ 0 := sub_nonpos.mpr hrss_le
  have hΦ_N_eq : Φ_hat_sq = Φ_N_coef * Real.log (n : ℝ) := by
    dsimp [Φ_hat_sq, Φ_N_coef]; rw [hcard_eq]; ring
  have hb_That_log : approxError n f T_hat ≤ c₄ * Real.log (n : ℝ) := by
    have h1 : (max (Real.sqrt (approxError n f T_hat) - Real.sqrt Φ_hat_sq) 0) ^ 2 ≤
        Φ_hat_sq + c₂ * Real.log (n : ℝ) := by linarith only [hD_low, hD_le0]
    have h2 : Real.sqrt (approxError n f T_hat) - Real.sqrt Φ_hat_sq ≤
        Real.sqrt (Φ_hat_sq + c₂ * Real.log (n : ℝ)) :=
      (le_max_left _ 0).trans (Real.le_sqrt_of_sq_le h1)
    have h3 : Real.sqrt (Φ_hat_sq + c₂ * Real.log (n : ℝ)) ≤
        Real.sqrt Φ_hat_sq + Real.sqrt (c₂ * Real.log (n : ℝ)) := by
      refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      rw [add_sq, Real.sq_sqrt hΦ_hat_nn, Real.sq_sqrt (mul_nonneg hc₂ hlog_pos.le)]
      nlinarith only [Real.sqrt_nonneg Φ_hat_sq, Real.sqrt_nonneg (c₂ * Real.log (n : ℝ))]
    have hΦN_nn : 0 ≤ Φ_N_coef := by dsimp [Φ_N_coef]; positivity
    have h4 : Real.sqrt (approxError n f T_hat) ≤
        (2 * Real.sqrt Φ_N_coef + Real.sqrt c₂) * Real.sqrt (Real.log (n : ℝ)) := by
      rw [hΦ_N_eq, Real.sqrt_mul hΦN_nn] at h2 h3
      rw [Real.sqrt_mul hc₂] at h3
      linarith only [h2, h3]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
    rwa [Real.sq_sqrt (approxError_nonneg n f T_hat), mul_pow, Real.sq_sqrt hlog_pos.le] at hsq
  have hc4_lt : c₄ * Real.log (n : ℝ) < c₅ * (n : ℝ) := by
    have hloc_bd := hn_loc'.2; rw [Real.rpow_one] at hloc_bd; linarith only [hloc_bd, hlog_pos]
  exact step7_localization hf hd_bar hdU hδ hn4 hlog_pos hsep_ij hL3_bounds hϱ3_ge2 hϱ6_ge2
    hcard_eq hc₄ hc₆ rfl hc4_lt hb_That_log

/-- Deterministic null-model consistency ($N = 0$, affine signal): whenever $\emptyset \in
\mathcal{C}$ and `projNoiseGoodEvent` holds, every sSIC-optimal candidate in $\mathcal{C}$
equals $\emptyset$ for all sufficiently large $n$. -/
theorem sSIC_consistent_on_event_null {σ : ℝ≥0} (hσ : 0 < (σ : ℝ)) {γ : ℝ} (hγ : 1 < γ)
    {C_P : ℝ} (hCP : 0 < C_P) {K : ℕ → ℕ}
    (hK : Filter.Tendsto (fun n : ℕ ↦ (K n : ℝ) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {f z : ℕ → ℝ} {θ₁ θ₂ : Fin 1 → ℝ},
      IsContinuousPiecewiseLinear f n 0 Fin.elim0 θ₁ θ₂ →
      () ∈ projNoiseGoodEvent C_P n σ (fun t (_ : Unit) ↦ z t) →
      ∀ {𝒞 : Finset (Finset ℕ)} {T_hat : Finset ℕ},
        (∀ T ∈ 𝒞, T ⊆ Finset.Icc 1 (n - 1)) →
        (∀ T ∈ 𝒞, T.card ≤ K n) →
        (∅ : Finset ℕ) ∈ 𝒞 →
        T_hat ∈ 𝒞 →
        sSIC n γ (fun t ↦ f t + z t) T_hat ≤ sSIC n γ (fun t ↦ f t + z t) ∅ →
        T_hat = ∅ := by
  obtain ⟨n_pos, hn_pos⟩ := rss_pos_of_projNoiseGoodEvent_null hσ hCP hK
  obtain ⟨n_kn, hn_kn⟩ := exists_nat_kn_add_le K hK 0 (1 / (6 * C_P)) (by positivity)
  obtain ⟨n_over, hn_over⟩ := exists_nat_log_mul_lt_rpow γ ((9 * C_P) / 2) hγ
  refine ⟨max (max n_pos n_kn) n_over, fun n hn {f z θ₁ θ₂} hf hF {𝒞 T_hat} h𝒞_sub h𝒞_card
    hEmpty hThat_mem hThat_le ↦ ?_⟩
  obtain ⟨hn4, h2K, _⟩ := hn_kn n ((le_max_right _ _).trans (le_max_left _ _) |>.trans hn)
  have hn_over' := hn_over n ((le_max_right _ _).trans hn)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨hrss_That_lo, hrss_That_pos⟩ :=
    hn_pos n ((le_max_left _ _).trans (le_max_left _ _) |>.trans hn) hf hF T_hat
      (h𝒞_sub T_hat hThat_mem) (h𝒞_card T_hat hThat_mem)
  obtain ⟨hrss_0_lo, hrss_0_pos⟩ :=
    hn_pos n ((le_max_left _ _).trans (le_max_left _ _) |>.trans hn) hf hF ∅
      (Finset.empty_subset _) (Nat.zero_le _)
  let X : ℕ → ℝ := fun t ↦ f t + z t
  have hf_mem0 : obsVec n f ∈ knotSubspace n ∅ :=
    obsVec_mem_knotSubspace_of_isContinuousPiecewiseLinear hf fun j ↦ j.elim0
  have hrss_0_le : rss n X ∅ ≤ ‖obsVec n z‖ ^ 2 := by
    change rss n (fun t ↦ f t + z t) ∅ ≤ ‖obsVec n z‖ ^ 2
    rw [rss_def, obsVec_add, map_add, Submodule.starProjection_eq_self_iff.mpr hf_mem0,
      add_sub_add_left_eq_sub, ← rss_def, rss_eq_norm_sq_sub_proj]
    linarith [sq_nonneg ‖(knotSubspace n ∅).starProjection (obsVec n z)‖]
  have hrss_That_low := rss_lower_core hf (fun j ↦ j.elim0) hCP.le hF (h𝒞_sub T_hat hThat_mem)
    (by have := h𝒞_card T_hat hThat_mem; omega)
  dsimp only at hrss_That_low
  have happrox0 : approxError n f T_hat = 0 := by
    rw [approxError_def, rss_def, Submodule.starProjection_eq_self_iff.mpr
      (knotSubspace_mono (Finset.empty_subset T_hat) hf_mem0), sub_self, norm_zero, sq, mul_zero]
  simp only [happrox0, Real.sqrt_zero, zero_sub] at hrss_That_low
  let Φ_sq : ℝ :=
    C_P * (σ : ℝ) ^ 2 * ((T_hat.card : ℝ) + ((0 : ℕ) : ℝ) + 2) * Real.log (n : ℝ)
  have hrss_That_low' : ‖obsVec n z‖ ^ 2 - Φ_sq ≤ rss n X T_hat := by
    have hmax0 : max (-Real.sqrt Φ_sq) 0 = 0 := max_eq_right (neg_nonpos.mpr (Real.sqrt_nonneg _))
    rw [hmax0, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hrss_That_low
    exact hrss_That_low
  by_contra hne
  have hcard_pos : 1 ≤ T_hat.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  let D : ℝ := rss n X T_hat - rss n X ∅
  have hlog_div : Real.log (rss n X T_hat / (n : ℝ)) - Real.log (rss n X ∅ / (n : ℝ)) =
      Real.log (rss n X T_hat / rss n X ∅) := by
    rw [← Real.log_div (div_pos hrss_That_pos hn_rpos).ne' (div_pos hrss_0_pos hn_rpos).ne',
      div_div_div_cancel_right₀ hn_rpos.ne']
  have hmul_log :
      (n : ℝ) * Real.log (rss n X T_hat / (n : ℝ)) - (n : ℝ) * Real.log (rss n X ∅ / (n : ℝ)) =
        (n : ℝ) * Real.log (rss n X T_hat / rss n X ∅) := by
    rw [← mul_sub, hlog_div]
  have hs_eq : sSIC n γ X T_hat - sSIC n γ X ∅ =
      (n : ℝ) * Real.log (rss n X T_hat / rss n X ∅) +
        2 * (T_hat.card : ℝ) * (Real.log (n : ℝ)) ^ γ := by
    rw [sSIC_def, sSIC_def, Finset.card_empty]; push_cast; linarith only [hmul_log]
  rcases le_or_gt D 0 with hD0 | hDpos
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hrss_That_pos hrss_0_pos)
    rw [inv_div, show 1 - rss n (fun t ↦ f t + z t) ∅ / rss n (fun t ↦ f t + z t) T_hat =
        D / rss n (fun t ↦ f t + z t) T_hat by
      dsimp [D, X]; field_simp [hrss_That_pos.ne']] at h1
    have h3_log : 3 * D / (σ : ℝ) ^ 2 ≤ (n : ℝ) * Real.log (rss n X T_hat / rss n X ∅) := by
      have hpos_den : 0 < (1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2 := by positivity
      have hdiv : (-D) / rss n X T_hat ≤ (-D) / ((1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by linarith only [hD0]) hpos_den hrss_That_lo
      have h2 := mul_le_mul_of_nonneg_left h1 hn_rpos.le
      have heq1 : (n : ℝ) * (D / rss n X T_hat) = -(n : ℝ) * ((-D) / rss n X T_hat) := by ring
      have heq2 : 3 * D / (σ : ℝ) ^ 2 =
          -(n : ℝ) * ((-D) / ((1 / 3 : ℝ) * (n : ℝ) * (σ : ℝ) ^ 2)) := by
        field_simp [hn_rpos.ne', hσ.ne']
      have hbd : 3 * D / (σ : ℝ) ^ 2 ≤ (n : ℝ) * (D / rss n X T_hat) := by
        rw [heq1, heq2]; linarith only [mul_le_mul_of_nonneg_left hdiv hn_rpos.le]
      linarith only [h2, hbd]
    have hD_bd : -Φ_sq ≤ D := by dsimp [D]; linarith only [hrss_That_low', hrss_0_le]
    have hcard_r1 : (1 : ℝ) ≤ (T_hat.card : ℝ) := by exact_mod_cast hcard_pos
    have hlog_lb : -(3 * C_P * (3 * (T_hat.card : ℝ)) * Real.log (n : ℝ)) ≤
        (n : ℝ) * Real.log (rss n X T_hat / rss n X ∅) := by
      have hΦ_eq : 3 * Φ_sq / (σ : ℝ) ^ 2 =
          3 * C_P * ((T_hat.card : ℝ) + 2) * Real.log (n : ℝ) := by
        dsimp [Φ_sq]; push_cast; field_simp [hσ.ne']; ring
      have h2 : 3 * C_P * ((T_hat.card : ℝ) + 2) * Real.log (n : ℝ) ≤
          3 * C_P * (3 * (T_hat.card : ℝ)) * Real.log (n : ℝ) := by
        gcongr; linarith only [hcard_r1]
      have h3_bd : -(3 * Φ_sq / (σ : ℝ) ^ 2) ≤ 3 * D / (σ : ℝ) ^ 2 := by
        rw [show -(3 * Φ_sq / (σ : ℝ) ^ 2) = (3 / (σ : ℝ) ^ 2) * -Φ_sq by ring,
          show 3 * D / (σ : ℝ) ^ 2 = (3 / (σ : ℝ) ^ 2) * D by ring]
        exact mul_le_mul_of_nonneg_left hD_bd (by positivity)
      linarith only [h3_log, h3_bd, hΦ_eq, h2]
    have hgam_strict : (9 * C_P) / 2 * Real.log (n : ℝ) < (Real.log (n : ℝ)) ^ γ := hn_over'.2
    have hcard_rpos : (0 : ℝ) < (T_hat.card : ℝ) := by linarith only [hcard_r1]
    have hgap : 3 * C_P * (3 * (T_hat.card : ℝ)) * Real.log (n : ℝ) <
        2 * (T_hat.card : ℝ) * (Real.log (n : ℝ)) ^ γ := by
      have hmul := mul_lt_mul_of_pos_left hgam_strict hcard_rpos
      linarith only [hmul, show 3 * C_P * (3 * (T_hat.card : ℝ)) * Real.log (n : ℝ) =
        2 * ((T_hat.card : ℝ) * ((9 * C_P) / 2 * Real.log (n : ℝ))) by ring,
        show 2 * (T_hat.card : ℝ) * (Real.log (n : ℝ)) ^ γ =
        2 * ((T_hat.card : ℝ) * (Real.log (n : ℝ)) ^ γ) by ring]
    linarith only [hs_eq, hlog_lb, hgap, (hThat_le : sSIC n γ X T_hat ≤ sSIC n γ X ∅)]
  · have hlog_nn : 0 ≤ (n : ℝ) * Real.log (rss n X T_hat / rss n X ∅) := by
      refine mul_nonneg hn_rpos.le (Real.log_nonneg ((one_le_div hrss_0_pos).mpr ?_))
      dsimp [D] at hDpos; linarith only [hDpos]
    have hcard_rpos : (0 : ℝ) < (T_hat.card : ℝ) := by exact_mod_cast hcard_pos
    have hpow_pos : 0 < (Real.log (n : ℝ)) ^ γ := Real.rpow_pos_of_pos hlog_pos γ
    linarith only [hs_eq, hlog_nn, mul_pos (mul_pos zero_lt_two hcard_rpos) hpow_pos,
      (hThat_le : sSIC n γ X T_hat ≤ sSIC n γ X ∅)]

end DeterministicSSIC

end Papers.arxiv_2608_21122

end

end
