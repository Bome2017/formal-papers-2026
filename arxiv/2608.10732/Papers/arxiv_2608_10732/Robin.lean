module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. Yu. Panov, "On a multi-phase Stefan problem in the half-line with different boundary conditions
at the fixed boundary", arXiv:2608.10732, https://arxiv.org/abs/2608.10732. Original paper
copyright (c) 2026 E. Yu. Panov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_10732.DirichletMonotonicity
public import Papers.arxiv_2608_10732.NeumannExistence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Self-Similar Multi-Phase Stefan Problem with Robin Boundary Condition

Formalizes Section 3 (`EPanov1.tex` lines 506–577) of `arXiv:2608.10732`:
1. **Positive connection coefficient (`\beta > 0`)**:
   - The Dirichlet-to-Robin map `\Phi^{DR}(r) = \Phi^{DN}(r) + \beta(r - u_0)` is a strictly
     increasing homeomorphism from `(u_0, +\infty)` onto `(0, +\infty)`.
   - `Theorem 3.1` (`\label{th6}`, `existsUnique_selfSimilarRobinSol`): for every `b_R > 0`, the
     self-similar Stefan–Robin problem `\eqref{1}`, `\eqref{St}`, `\eqref{Rob}` has a unique
     solution, whose type `n` is uniquely determined by
     `\gamma_n + \beta(u_n - u_0) < b_R \le \gamma_{n+1} + \beta(u_{n+1} - u_0)`.
2. **Negative connection coefficient (`\label{sec3neg}`, `\eqref{Robn}`)**:
   - Variational potential `E(\bar\xi)` (`robinNegPotential`) on `robinCone n \xi_n^*` where
     `\xi_n^* = a_n F^{-1}(F_n)` and `F_n = k_n / (a_n \beta \sqrt{\pi})`.
   - Strict convexity (`strictConvexOn_robinNegPotential`), sublevel compactness / coercivity
     (`isCompact_robinNegSublevel`), and uniqueness of the solution of type `n`
     (`unique_selfSimilarRobinNegSol`).
   - Necessity (`robinNegNecessityCond_of_sol`, `\eqref{nc}`): `F_n < F(\xi_n^{n+1}/a_n)`.
   - `Theorem 3.2` (`\label{th7}`, `existsUnique_selfSimilarRobinNegSol`): under condition
     `\eqref{nc}`, for every `u_R \in (u_n, u_n + \varepsilon)` with explicit
     `\varepsilon = \frac{k_n(u_{n+1} - u_n)}{a_n \beta \sqrt{\pi}}(1/F_n - 1/F(\xi_n^{n+1}/a_n))`,
     there exists a unique self-similar solution of type `n`.

## Main declarations

- `Papers.arxiv_2608_10732.dirichletToRobin`: `\Phi^{DR}(r) = \Phi^{DN}(r) + \beta(r - u_0)`.
- `Papers.arxiv_2608_10732.existsUnique_selfSimilarRobinSol`: `Theorem 3.1`.
- `Papers.arxiv_2608_10732.robinNegPotential`: variational potential `E(\bar\xi)` for negative
  connection.
- `Papers.arxiv_2608_10732.strictConvexOn_robinNegPotential`: strict convexity of `E(\bar\xi)`.
- `Papers.arxiv_2608_10732.isCompact_robinNegSublevel`: sublevel compactness of `E(\bar\xi)`.
- `Papers.arxiv_2608_10732.robinNegNecessityCond_of_sol`: necessity of `\eqref{nc}`.
- `Papers.arxiv_2608_10732.existsUnique_selfSimilarRobinNegSol`: `Theorem 3.2`.

## Source correspondence (`EPanov1.tex`, `arXiv:2608.10732`)

- Section 3.1, `\label{sec3pos}` and `Theorem 3.1`: `dirichletToRobin`,
  `bijOn_dirichletToRobin`, `existsUnique_selfSimilarRobinSol`.
- Section 3.2, Eq. `\eqref{nc}`, and `Theorem 3.2`:
  `robinThresholdF`, `robinLowerBound`, `robinNegPotential`, `strictConvexOn_robinNegPotential`,
  `isCompact_robinNegSublevel`, `unique_selfSimilarRobinNegSol`, `robinNegNecessityCond`,
  `robinNegNecessityCond_of_sol`, `robinNegThresholdEps`, `existsUnique_selfSimilarRobinNegSol`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `Example 2.1`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_10732

/-! ### Section 3.1: Positive connection coefficient (`\beta > 0`) -/

/-- The Dirichlet-to-Robin mapping `\Phi^{DR}(r) = \Phi^{DN}(r) + \beta(r - u_0)` on
`r \in (u_0, +\infty)` (`EPanov1.tex` §3.1). -/
def dirichletToRobin (p : StefanParams) (β r : ℝ) : ℝ :=
  dirichletToNeumann p r + β * (r - p.u 0)

/-- Definitional unfolding of `dirichletToRobin`. -/
theorem dirichletToRobin_def (p : StefanParams) (β r : ℝ) :
    dirichletToRobin p β r = dirichletToNeumann p r + β * (r - p.u 0) := rfl

@[simp]
theorem dirichletToRobin_u_zero (p : StefanParams) (β : ℝ) :
    dirichletToRobin p β (p.u 0) = 0 := by
  rw [dirichletToRobin_def, dirichletToNeumann_def]
  have h0 : p.dirichletType (p.u 0) = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (p.u_lt_succ 0).le)
  rw [h0, dirichletToNeumannPhase_zero]
  ring

@[simp]
theorem dirichletToRobin_u_succ (p : StefanParams) (β : ℝ) (n : ℕ) :
    dirichletToRobin p β (p.u (n + 1)) =
      neumannThreshold p (n + 1) + β * (p.u (n + 1) - p.u 0) := by
  simp [dirichletToRobin_def]

/-- Evaluation of `dirichletToRobin` at any phase transition temperature `p.u n`. -/
theorem dirichletToRobin_u_eq (p : StefanParams) (β : ℝ) (n : ℕ) :
    dirichletToRobin p β (p.u n) = neumannThreshold p n + β * (p.u n - p.u 0) := by
  cases n with
  | zero => simp [neumannThreshold_zero]
  | succ m => exact dirichletToRobin_u_succ p β m

/-- Positivity `0 < dirichletToRobin p β r` whenever `0 < β` and `p.u 0 < r`. -/
theorem dirichletToRobin_pos (p : StefanParams) {β : ℝ} (hβ : 0 < β) {r : ℝ} (hr : p.u 0 < r) :
    0 < dirichletToRobin p β r := by
  rw [dirichletToRobin_def]
  let n := p.dirichletType r
  have hm : r ∈ Set.Ioc (p.u n) (p.u (n + 1)) :=
    ⟨p.u_dirichletType_lt hr, p.le_u_dirichletType_succ r⟩
  have hdn : 0 < dirichletToNeumann p r := by
    rw [dirichletToNeumann_eq_phase p hm]
    exact dirichletToNeumannPhase_pos p n hm.1
  have hlin : 0 < β * (r - p.u 0) := mul_pos hβ (sub_pos.mpr hr)
  linarith

/-- Strict monotonicity of `\Phi^{DR}` on `(u_0, +\infty)` when `\beta > 0` (`EPanov1.tex` §3.1).
-/
theorem strictMonoOn_dirichletToRobin (p : StefanParams) {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (dirichletToRobin p β) (Set.Ioi (p.u 0)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [dirichletToRobin_def, dirichletToRobin_def]
  have hdn := strictMonoOn_dirichletToNeumann p hr₁ hr₂ hlt
  have hlin : β * (r₁ - p.u 0) < β * (r₂ - p.u 0) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right hlt _) hβ
  linarith

/-- Continuity of `\Phi^{DR}` on `(u_0, +\infty)` (`EPanov1.tex` §3.1). -/
theorem continuousOn_dirichletToRobin (p : StefanParams) (β : ℝ) :
    ContinuousOn (dirichletToRobin p β) (Set.Ioi (p.u 0)) := by
  have heq : dirichletToRobin p β = fun r ↦ dirichletToNeumann p r + β * (r - p.u 0) :=
    funext (dirichletToRobin_def p β)
  rw [heq]
  exact (continuousOn_dirichletToNeumann p).add (by fun_prop)

/-- Right limit `\Phi^{DR}(r) \to 0` as `r \to u_0+` (`EPanov1.tex` §3.1). -/
theorem tendsto_dirichletToRobin_right_u0 (p : StefanParams) (β : ℝ) :
    Tendsto (dirichletToRobin p β) (𝓝[Set.Ioi (p.u 0)] (p.u 0)) (𝓝 0) := by
  have heq : dirichletToRobin p β = fun r ↦ dirichletToNeumann p r + β * (r - p.u 0) :=
    funext (dirichletToRobin_def p β)
  rw [heq]
  have hlin : Tendsto (fun r : ℝ ↦ β * (r - p.u 0)) (𝓝[Set.Ioi (p.u 0)] (p.u 0)) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ ↦ β * (r - p.u 0)) (p.u 0) := by fun_prop
    simpa using hc.continuousWithinAt.tendsto
  simpa using (tendsto_dirichletToNeumann_right_u0 p).add hlin

/-- Asymptotic divergence `\Phi^{DR}(r) \to +\infty` as `r \to +\infty` when `\beta > 0`. -/
theorem tendsto_dirichletToRobin_atTop (p : StefanParams) {β : ℝ} (hβ : 0 < β) :
    Tendsto (dirichletToRobin p β) atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun r ↦ β * (r - p.u 0)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (p.u 0)] with r hr
    rw [dirichletToRobin_def]
    let n := p.dirichletType r
    have hm : r ∈ Set.Ioc (p.u n) (p.u (n + 1)) :=
      ⟨p.u_dirichletType_lt hr, p.le_u_dirichletType_succ r⟩
    have hdn : 0 ≤ dirichletToNeumann p r := by
      rw [dirichletToNeumann_eq_phase p hm]
      exact (dirichletToNeumannPhase_pos p n hm.1).le
    linarith
  · have h1 : Tendsto (fun r : ℝ ↦ r - p.u 0) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-p.u 0) tendsto_id
    simpa [sub_eq_add_neg] using Tendsto.const_mul_atTop hβ h1

/-- `\Phi^{DR}` is a bijection from `(u_0, +\infty)` onto `(0, +\infty)` when `\beta > 0`
(`EPanov1.tex` §3.1). -/
theorem bijOn_dirichletToRobin (p : StefanParams) {β : ℝ} (hβ : 0 < β) :
    Set.BijOn (dirichletToRobin p β) (Set.Ioi (p.u 0)) (Set.Ioi 0) := by
  refine ⟨fun r hr ↦ dirichletToRobin_pos p hβ hr,
    (strictMonoOn_dirichletToRobin p hβ).injOn, fun bR hbR ↦ ?_⟩
  change 0 < bR at hbR
  have hlim0 := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_dirichletToRobin_right_u0 p β)
    (bR / 2) (half_pos hbR)
  obtain ⟨δ₀, hδ₀, hspec0⟩ := hlim0
  let r₁ : ℝ := p.u 0 + min (δ₀ / 2) 1
  have hr₁_gt : p.u 0 < r₁ := by
    dsimp only [r₁]; linarith [lt_min (half_pos hδ₀) zero_lt_one]
  have hr₁_dist : dist r₁ (p.u 0) < δ₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr₁_gt)]
    dsimp only [r₁]
    linarith [min_le_left (δ₀ / 2) 1]
  have hval₁ : dirichletToRobin p β r₁ < bR := by
    have h1 := hspec0 hr₁_gt hr₁_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos (dirichletToRobin_pos p hβ hr₁_gt)] at h1
    linarith
  have hlimTop := (tendsto_atTop.mp (tendsto_dirichletToRobin_atTop p hβ)) (bR + 1)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlimTop
  let r₂ : ℝ := max r₁ M
  have hr₁₂ : r₁ ≤ r₂ := le_max_left r₁ M
  have hr₂_gt : p.u 0 < r₂ := hr₁_gt.trans_le hr₁₂
  have hval₂ : bR ≤ dirichletToRobin p β r₂ := by
    linarith [hM r₂ (le_max_right r₁ M)]
  have hcont_seg : ContinuousOn (dirichletToRobin p β) (Set.Icc r₁ r₂) :=
    (continuousOn_dirichletToRobin p β).mono fun x hx ↦ hr₁_gt.trans_le hx.1
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hr₁₂ hcont_seg ⟨hval₁.le, hval₂⟩
  exact ⟨r, hr₁_gt.trans_le hr_mem.1, hr_eq⟩

/-- Equivalence between `IsSelfSimilarRobinSol p β bR U` and solving `\Phi^{DR}(u_D) = b_R` with
`U = dirichletSolution p u_D`. -/
theorem isSelfSimilarRobinSol_iff (p : StefanParams) (β bR : ℝ) (U : ℝ → ℝ) :
    IsSelfSimilarRobinSol p β bR U ↔
      ∃ uD : ℝ, p.u 0 < uD ∧ dirichletToRobin p β uD = bR ∧ U = dirichletSolution p uD := by
  constructor
  · rintro ⟨n, ξ, uD, hlo, hhi, hξ, hjumps, hflux, rfl⟩
    have huD_gt : p.u 0 < uD := (p.u_le_of_le (Nat.zero_le n)).trans_lt hlo
    have htype : p.dirichletType uD = n := p.dirichletType_eq_of_mem hlo hhi
    have hξ_eq : ξ = dirichletMinimizer p n uD :=
      unique_dirichlet_jumpEqs_zero p n hlo hξ hjumps
        (dirichletMinimizer_mem_stefanCone p n uD) (dirichletMinimizer_jumpEqs_zero p n hlo)
    refine ⟨uD, huD_gt, ?_, ?_⟩
    · rw [dirichletToRobin_def, dirichletToNeumann_eq_phase p ⟨hlo, hhi⟩]
      rcases n with _ | m
      · rw [dirichletToNeumannPhase_zero]
        exact hflux
      · rw [dirichletToNeumannPhase_succ, ← hξ_eq]
        exact hflux
    · funext x
      rw [dirichletSolution_def, htype, ← hξ_eq]
  · rintro ⟨uD, huD_gt, hrobin, rfl⟩
    generalize hn_eq : p.dirichletType uD = n
    have hlo : p.u n < uD := hn_eq ▸ p.u_dirichletType_lt huD_gt
    have hhi : uD ≤ p.u (n + 1) := hn_eq ▸ p.le_u_dirichletType_succ uD
    refine ⟨n, dirichletMinimizer p n uD, uD, hlo, hhi,
      dirichletMinimizer_mem_stefanCone p n uD, dirichletMinimizer_jumpEqs_zero p n hlo,
      ?_, funext fun x ↦ by rw [dirichletSolution_def, hn_eq]⟩
    rw [dirichletToRobin_def, dirichletToNeumann_eq_phase p ⟨hlo, hhi⟩] at hrobin
    rcases n with _ | m
    · rw [dirichletToNeumannPhase_zero] at hrobin
      exact hrobin
    · rw [dirichletToNeumannPhase_succ] at hrobin
      exact hrobin

/-- Type characterization for `Theorem 3.1`: if `\beta > 0` and `U` solves the
self-similar Stefan–Robin problem with data `b_R`, then the type `n` of `U` is uniquely determined
by `\gamma_n + \beta(u_n - u_0) < b_R \le \gamma_{n+1} + \beta(u_{n+1} - u_0)`. -/
theorem selfSimilarRobinSol_type_bounds (p : StefanParams) {β bR : ℝ} (hβ : 0 < β)
    {U : ℝ → ℝ} (hU : IsSelfSimilarRobinSol p β bR U) :
    ∃! n : ℕ,
      neumannThreshold p n + β * (p.u n - p.u 0) < bR ∧
        bR ≤ neumannThreshold p (n + 1) + β * (p.u (n + 1) - p.u 0) := by
  obtain ⟨uD, huD_gt, hrobin, _⟩ := (isSelfSimilarRobinSol_iff p β bR U).mp hU
  generalize hn_eq : p.dirichletType uD = n
  have hlo : p.u n < uD := hn_eq ▸ p.u_dirichletType_lt huD_gt
  have hhi : uD ≤ p.u (n + 1) := hn_eq ▸ p.le_u_dirichletType_succ uD
  have hbounds : neumannThreshold p n + β * (p.u n - p.u 0) < bR ∧
      bR ≤ neumannThreshold p (n + 1) + β * (p.u (n + 1) - p.u 0) := by
    rw [← dirichletToRobin_u_eq, ← dirichletToRobin_u_succ, ← hrobin]
    refine ⟨?_, ?_⟩
    · rcases n with _ | m
      · rw [dirichletToRobin_u_zero]
        exact dirichletToRobin_pos p hβ huD_gt
      · exact strictMonoOn_dirichletToRobin p hβ (p.u_lt_of_lt (Nat.succ_pos m)) huD_gt hlo
    · exact (strictMonoOn_dirichletToRobin p hβ).monotoneOn huD_gt
        (p.u_lt_of_lt (Nat.succ_pos n)) hhi
  refine ⟨n, hbounds, fun m hm ↦ ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle_u : p.u (m + 1) ≤ p.u n := p.u_le_of_le (Nat.succ_le_of_lt hlt)
    have hthr : neumannThreshold p (m + 1) ≤ neumannThreshold p n :=
      (neumannThreshold_strictMono p).monotone (Nat.succ_le_of_lt hlt)
    have hlin : β * (p.u (m + 1) - p.u 0) ≤ β * (p.u n - p.u 0) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hle_u _) hβ.le
    linarith [hbounds.1, hm.2]
  · have hle_u : p.u (n + 1) ≤ p.u m := p.u_le_of_le (Nat.succ_le_of_lt hgt)
    have hthr : neumannThreshold p (n + 1) ≤ neumannThreshold p m :=
      (neumannThreshold_strictMono p).monotone (Nat.succ_le_of_lt hgt)
    have hlin : β * (p.u (n + 1) - p.u 0) ≤ β * (p.u m - p.u 0) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hle_u _) hβ.le
    linarith [hbounds.2, hm.1]

/-- Uniqueness of the self-similar Stefan–Robin solution for `\beta > 0` (`Theorem 3.1`). -/
theorem unique_selfSimilarRobinSol (p : StefanParams) {β : ℝ} (hβ : 0 < β) (bR : ℝ)
    {U₁ U₂ : ℝ → ℝ} (h₁ : IsSelfSimilarRobinSol p β bR U₁)
    (h₂ : IsSelfSimilarRobinSol p β bR U₂) :
    U₁ = U₂ := by
  obtain ⟨u₁, hu₁, hr₁, rfl⟩ := (isSelfSimilarRobinSol_iff p β bR U₁).mp h₁
  obtain ⟨u₂, hu₂, hr₂, rfl⟩ := (isSelfSimilarRobinSol_iff p β bR U₂).mp h₂
  have heq : u₁ = u₂ :=
    (strictMonoOn_dirichletToRobin p hβ).injOn hu₁ hu₂ (hr₁.trans hr₂.symm)
  rw [heq]

/-- `Theorem 3.1` (`\label{th6}`, `EPanov1.tex` lines 525–527): for any positive connection
coefficient `\beta > 0` and any Robin data `b_R > 0`, there exists a unique self-similar solution
`U` of the multi-phase Stefan–Robin problem `\eqref{1}`, `\eqref{St}`, `\eqref{Rob}`. -/
theorem existsUnique_selfSimilarRobinSol (p : StefanParams) {β bR : ℝ} (hβ : 0 < β)
    (hbR : 0 < bR) :
    ∃! U : ℝ → ℝ, IsSelfSimilarRobinSol p β bR U := by
  obtain ⟨uD, huD_gt, hrobin⟩ := (bijOn_dirichletToRobin p hβ).2.2 hbR
  refine ⟨dirichletSolution p uD, ?_, fun U hU ↦
    unique_selfSimilarRobinSol p hβ bR hU ((isSelfSimilarRobinSol_iff p β bR _).mpr
      ⟨uD, huD_gt, hrobin, rfl⟩)⟩
  exact (isSelfSimilarRobinSol_iff p β bR _).mpr ⟨uD, huD_gt, hrobin, rfl⟩

/-! ### Section 3.2: Negative connection coefficient (`\label{sec3neg}`, `\eqref{Robn}`) -/

/-- Threshold ratio `F_n = k_n / (a_n \beta \sqrt{\pi})` appearing in the negative-connection
Stefan–Robin problem (`EPanov1.tex` line 542). -/
def robinThresholdF (p : StefanParams) (n : ℕ) (β : ℝ) : ℝ :=
  p.k n / (p.a n * β * Real.sqrt Real.pi)

/-- Definitional unfolding of `robinThresholdF`. -/
theorem robinThresholdF_def (p : StefanParams) (n : ℕ) (β : ℝ) :
    robinThresholdF p n β = p.k n / (p.a n * β * Real.sqrt Real.pi) := rfl

/-- Positivity `0 < robinThresholdF p n β` whenever `0 < β`. -/
theorem robinThresholdF_pos (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    0 < robinThresholdF p n β := by
  rw [robinThresholdF_def]
  exact div_pos (p.k_pos n) (mul_pos (mul_pos (p.a_pos n) hβ) (Real.sqrt_pos.mpr Real.pi_pos))

/-- Lower cone threshold `\xi_n^* = a_n F^{-1}(F_n)` (`EPanov1.tex` line 542). -/
def robinLowerBound (p : StefanParams) (n : ℕ) (β : ℝ) : ℝ :=
  p.a n * stefanFInv (robinThresholdF p n β)

/-- Definitional unfolding of `robinLowerBound`. -/
theorem robinLowerBound_def (p : StefanParams) (n : ℕ) (β : ℝ) :
    robinLowerBound p n β = p.a n * stefanFInv (robinThresholdF p n β) := rfl

/-- When `0 < β` and `robinThresholdF p n β < 1`, `0 < robinLowerBound p n β`. -/
theorem robinLowerBound_pos (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (hF : robinThresholdF p n β < 1) :
    0 < robinLowerBound p n β := by
  rw [robinLowerBound_def]
  refine mul_pos (p.a_pos n) ?_
  rw [stefanFInv_pos_iff]
  exact ⟨robinThresholdF_pos p n hβ, hF⟩

/-- Identity `F(\xi_n^* / a_n) = F_n` (`EPanov1.tex` line 542). -/
theorem stefanF_robinLowerBound_div (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (hF : robinThresholdF p n β < 1) :
    stefanF (robinLowerBound p n β / p.a n) = robinThresholdF p n β := by
  rw [robinLowerBound_def, mul_div_cancel_left₀ _ (p.a_pos n).ne']
  exact stefanF_stefanFInv ⟨by linarith [robinThresholdF_pos p n hβ], hF⟩

/-- Variational potential `E(\bar\xi)` (`EPanov1.tex` lines 550–551) on `robinCone n \xi_n^*`
for the negative-connection Stefan–Robin problem `\eqref{Robn}` with `\beta > 0` and `u_R > u_n`.
-/
def robinNegPotential (p : StefanParams) (n : ℕ) (β uR : ℝ) (ξ : Fin n → ℝ) : ℝ :=
  -∑ i : Fin n, p.k i.val * (p.u (i.val + 1) - p.u i.val) *
      Real.log (upperF p ξ i - lowerF p ξ i) -
    p.k n * (uR - p.u n) *
      Real.log ((match n with
        | 0 => 1
        | m + 1 => stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) -
        robinThresholdF p n β) +
    (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4

/-- Definitional unfolding of `robinNegPotential`. -/
theorem robinNegPotential_def (p : StefanParams) (n : ℕ) (β uR : ℝ) (ξ : Fin n → ℝ) :
    robinNegPotential p n β uR ξ =
      -∑ i : Fin n, p.k i.val * (p.u (i.val + 1) - p.u i.val) *
          Real.log (upperF p ξ i - lowerF p ξ i) -
        p.k n * (uR - p.u n) *
          Real.log ((match n with
            | 0 => 1
            | m + 1 => stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) -
            robinThresholdF p n β) +
        (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4 := rfl

private lemma robinCone_mem_stefanCone {n : ℕ} {ξStar : ℝ} (hξStar : 0 < ξStar)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ robinCone n ξStar) :
    ξ ∈ stefanCone n :=
  ⟨hξ.1, fun i ↦ hξStar.trans (hξ.2 i)⟩

private lemma robinCone_last_diff_pos (p : StefanParams) {m : ℕ} {β : ℝ} (hβ : 0 < β)
    (hF : robinThresholdF p (m + 1) β < 1)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ robinCone (m + 1) (robinLowerBound p (m + 1) β)) :
    0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) - robinThresholdF p (m + 1) β := by
  have hlt : robinLowerBound p (m + 1) β / p.a (m + 1) <
      ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1) :=
    div_lt_div_of_pos_right (hξ.2 ⟨m, Nat.lt_succ_self m⟩) (p.a_pos (m + 1))
  have hFlt := strictMono_stefanF hlt
  rw [stefanF_robinLowerBound_div p (m + 1) hβ hF] at hFlt
  linarith

/-- Directional derivative of `robinNegPotential` along `t \mapsto \xi + t \cdot v` at `t = 0`
(`EPanov1.tex` line 548). -/
theorem hasDerivAt_robinNegPotential_line (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (hF : robinThresholdF p n β < 1) (uR : ℝ)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ robinCone n (robinLowerBound p n β)) (v : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ robinNegPotential p n β uR (ξ + t • v))
      (∑ j : Fin n, robinNegJumpEqs p n β uR ξ j * v j) 0 := by
  have hξ_cone : ξ ∈ stefanCone n :=
    robinCone_mem_stefanCone (robinLowerBound_pos p n hβ hF) hξ
  rcases n with _ | m
  · have heq : (fun t : ℝ ↦ robinNegPotential p 0 β uR (ξ + t • v)) =
        fun _ ↦ -p.k 0 * (uR - p.u 0) * Real.log (1 - robinThresholdF p 0 β) := by
      ext t; simp [robinNegPotential_def]
    rw [heq]; simpa using hasDerivAt_const (0 : ℝ) _
  · let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hdiff_pos := robinCone_last_diff_pos p hβ hF hξ
    have hdir_line := hasDerivAt_dirichletPotential_line p (m + 1) (p.u (m + 1)) hξ_cone v
    have hF_deriv : HasDerivAt
        (fun t : ℝ ↦ stefanF ((ξ + t • v) last / p.a (m + 1)) - robinThresholdF p (m + 1) β)
        (deriv stefanF (ξ last / p.a (m + 1)) * (v last / p.a (m + 1))) 0 := by
      have harg : HasDerivAt (fun t : ℝ ↦ (ξ + t • v) last / p.a (m + 1))
          (v last / p.a (m + 1)) 0 := by
        have hlin : (fun t : ℝ ↦ (ξ + t • v) last / p.a (m + 1)) =
            fun t ↦ ξ last / p.a (m + 1) + t * (v last / p.a (m + 1)) := by
          ext t; simp [smul_eq_mul]; ring
        rw [hlin]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v last / p.a (m + 1))).const_add
          (ξ last / p.a (m + 1))
      have hcomp := (hasDerivAt_stefanF ((ξ + (0 : ℝ) • v) last / p.a (m + 1))).comp (0 : ℝ) harg
      simpa using hcomp.sub_const (robinThresholdF p (m + 1) β)
    have hlog := hF_deriv.log (by simpa using hdiff_pos.ne')
    have htermB : HasDerivAt
        (fun t : ℝ ↦ -(p.k (m + 1) * (uR - p.u (m + 1)) *
          Real.log (stefanF ((ξ + t • v) last / p.a (m + 1)) - robinThresholdF p (m + 1) β)))
        (-(p.k (m + 1) * (uR - p.u (m + 1)) *
          (deriv stefanF (ξ last / p.a (m + 1)) * (v last / p.a (m + 1)) /
            (stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β)))) 0 := by
      convert (hlog.const_mul (p.k (m + 1) * (uR - p.u (m + 1)))).neg using 1
      simp
    have htot : (fun t : ℝ ↦ robinNegPotential p (m + 1) β uR (ξ + t • v)) =
        fun t ↦ dirichletPotential p (m + 1) (p.u (m + 1)) (ξ + t • v) +
          -(p.k (m + 1) * (uR - p.u (m + 1)) *
            Real.log (stefanF ((ξ + t • v) last / p.a (m + 1)) - robinThresholdF p (m + 1) β)) := by
      ext t
      rw [robinNegPotential_def, dirichletPotential_def, sub_self, mul_zero, zero_mul, sub_zero]
      dsimp only [last]
      ring
    rw [htot]
    convert hdir_line.add htermB using 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hrest : ∑ j ∈ Finset.univ.erase last, robinNegJumpEqs p (m + 1) β uR ξ j * v j =
        ∑ j ∈ Finset.univ.erase last, dirichletJumpEqs p (m + 1) (p.u (m + 1)) ξ j * v j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ last := (Finset.mem_erase.mp hj).1
      have hlt : j.val + 1 < m + 1 := by
        have hne_val : j.val ≠ m := fun hv ↦ hne (Fin.ext hv)
        have hle := j.isLt
        omega
      rw [robinNegJumpEqs_def, dirichletJumpEqs_def, dite_eq_left hlt, dite_eq_left hlt,
        ite_eq_right hlt.ne]
    rw [hrest, robinNegJumpEqs_def, dirichletJumpEqs_def,
      dite_eq_right (lt_irrefl (m + 1)), dite_eq_right (lt_irrefl (m + 1)), ite_eq_left rfl]
    dsimp only [last]
    rw [← robinThresholdF_def]
    have hden_ne : stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) -
        robinThresholdF p (m + 1) β ≠ 0 := hdiff_pos.ne'
    have hapos : p.a (m + 1) ≠ 0 := (p.a_pos (m + 1)).ne'
    have hsign : robinThresholdF p (m + 1) β -
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) =
        -(stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) -
          robinThresholdF p (m + 1) β) := by ring
    rw [hsign]
    simp only [Nat.add_sub_cancel]
    field_simp [hden_ne, hapos]
    ring

/-- Any minimizer of `robinNegPotential` on `robinCone` satisfies the negative-Robin Stefan jump
system `robinNegJumpEqs p n β uR ξ j = 0` (`EPanov1.tex` line 548). -/
theorem robinNegJumpEqs_eq_zero_of_isMinOn (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (hF : robinThresholdF p n β < 1) (uR : ℝ)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ robinCone n (robinLowerBound p n β))
    (hmin : IsMinOn (robinNegPotential p n β uR) (robinCone n (robinLowerBound p n β)) ξ) :
    ∀ j : Fin n, robinNegJumpEqs p n β uR ξ j = 0 := by
  intro j
  let v : Fin n → ℝ := Pi.single j 1
  have hopen : IsOpen (robinCone n (robinLowerBound p n β)) :=
    isOpen_robinCone n (robinLowerBound p n β)
  have hcont : ContinuousAt (fun t : ℝ ↦ ξ + t • v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hmem0 : ξ + (0 : ℝ) • v ∈ robinCone n (robinLowerBound p n β) := by simpa using hξ
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ξ + t • v ∈ robinCone n (robinLowerBound p n β) :=
    hcont.preimage_mem_nhds (hopen.mem_nhds hmem0)
  have hloc : IsLocalMin (fun t : ℝ ↦ robinNegPotential p n β uR (ξ + t • v)) 0 := by
    refine hev.mono fun t ht ↦ ?_
    simpa using hmin ht
  have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_robinNegPotential_line p n hβ hF uR hξ v)
  have hsum : (∑ i : Fin n, robinNegJumpEqs p n β uR ξ i * v i) =
      robinNegJumpEqs p n β uR ξ j := by
    simp [v, Pi.single_apply]
  linarith

/-- Strict convexity of `robinNegPotential p n β uR` on `robinCone n \xi_n^*` when `\beta > 0`,
`F_n < 1`, and `u_R > u_n` (`EPanov1.tex` lines 555–556). -/
theorem strictConvexOn_robinNegPotential (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (hF : robinThresholdF p n β < 1) {uR : ℝ} (huR : p.u n < uR) :
    StrictConvexOn ℝ (robinCone n (robinLowerBound p n β)) (robinNegPotential p n β uR) := by
  have h1 : StrictConvexOn ℝ (robinCone n (robinLowerBound p n β)) (decreasingPotential p n) :=
    (strictConvexOn_decreasingPotential p n).subset (fun _ h ↦ h.1)
      (convex_robinCone n (robinLowerBound p n β))
  let termQ : (Fin n → ℝ) → ℝ := fun ξ ↦ (∑ i : Fin n, p.d (i.val + 1) * (ξ i) ^ 2) / 4
  have h3 : ConvexOn ℝ (robinCone n (robinLowerBound p n β)) termQ := by
    have hsum : ConvexOn ℝ (robinCone n (robinLowerBound p n β))
        (∑ i : Fin n, fun ξ : Fin n → ℝ ↦
          (p.d (i.val + 1) / 4) •
            ((fun x : ℝ ↦ x ^ 2) ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ξ))) := by
      refine Finset.sum_induction _ (ConvexOn ℝ (robinCone n (robinLowerBound p n β)))
        (fun _ _ ha hb ↦ ha.add hb)
        (convexOn_const 0 (convex_robinCone n (robinLowerBound p n β))) fun i _ ↦ ?_
      refine ConvexOn.smul (div_nonneg (p.d_nonneg (i.val + 1) (by omega)) (by norm_num)) ?_
      exact ((Even.convexOn_pow (by decide : Even 2)).comp_linearMap
        (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)).subset
        (Set.subset_univ _) (convex_robinCone n (robinLowerBound p n β))
    have heq : termQ = ∑ i : Fin n, fun ξ : Fin n → ℝ ↦
        (p.d (i.val + 1) / 4) •
          ((fun x : ℝ ↦ x ^ 2) ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) ξ)) := by
      ext ξ
      dsimp only [termQ]
      rw [Finset.sum_div]
      simp only [Finset.sum_apply, LinearMap.coe_proj, Function.eval, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]; exact hsum
  rcases n with _ | m
  · have htot : robinNegPotential p 0 β uR =
        decreasingPotential p 0 +
          (fun _ ↦ -(p.k 0 * (uR - p.u 0) * Real.log (1 - robinThresholdF p 0 β))) + termQ := by
      ext ξ
      simp [robinNegPotential_def, decreasingPotential_def, termQ]
    rw [htot]
    exact (h1.add_convexOn (convexOn_const _ (convex_robinCone 0 _))).add_convexOn h3
  · let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let c₀ : ℝ := robinLowerBound p (m + 1) β / p.a (m + 1)
    have hFc₀ : stefanF c₀ = robinThresholdF p (m + 1) β :=
      stefanF_robinLowerBound_div p (m + 1) hβ hF
    let termB : (Fin (m + 1) → ℝ) → ℝ := fun ξ ↦
      -(p.k (m + 1) * (uR - p.u (m + 1)) *
        Real.log (stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β))
    have h2 : ConvexOn ℝ (robinCone (m + 1) (robinLowerBound p (m + 1) β)) termB := by
      have hc : 0 ≤ p.k (m + 1) * (uR - p.u (m + 1)) :=
        mul_nonneg (p.k_pos (m + 1)).le (sub_pos.mpr huR).le
      have hconv_prod : ConvexOn ℝ {q : ℝ × ℝ | q.2 < q.1}
          (fun q : ℝ × ℝ ↦ -Real.log (stefanF q.1 - stefanF q.2)) :=
        strictConvexOn_negLogDiffErf.convexOn
      have hconv_slice : ConvexOn ℝ (Set.Ioi c₀)
          (fun x : ℝ ↦ -Real.log (stefanF x - robinThresholdF p (m + 1) β)) := by
        refine ⟨convex_Ioi c₀, fun x hx y hy a b ha hb hab ↦ ?_⟩
        have hqx : (x, c₀) ∈ {q : ℝ × ℝ | q.2 < q.1} := hx
        have hqy : (y, c₀) ∈ {q : ℝ × ℝ | q.2 < q.1} := hy
        have hstep := hconv_prod.2 hqx hqy ha hb hab
        have hcomb : a • (x, c₀) + b • (y, c₀) = (a * x + b * y, c₀) := by
          ext
          · simp [smul_eq_mul]
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            calc a * c₀ + b * c₀ = (a + b) * c₀ := by ring
              _ = c₀ := by rw [hab, one_mul]
        rw [hcomb] at hstep
        simpa [hFc₀, smul_eq_mul] using hstep
      let L₁ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
        (p.a (m + 1))⁻¹ • (LinearMap.proj last : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ)
      have heq : termB = fun ξ : Fin (m + 1) → ℝ ↦
          (p.k (m + 1) * (uR - p.u (m + 1))) •
            ((fun x : ℝ ↦ -Real.log (stefanF x - robinThresholdF p (m + 1) β)) (L₁ ξ)) := by
        ext ξ
        simp [termB, L₁, div_eq_inv_mul, smul_eq_mul]
      rw [heq]
      refine ConvexOn.smul hc ((hconv_slice.comp_linearMap L₁).subset ?_
        (convex_robinCone (m + 1) (robinLowerBound p (m + 1) β)))
      intro ξ hξ
      change robinLowerBound p (m + 1) β / p.a (m + 1) < (p.a (m + 1))⁻¹ * ξ last
      rw [div_eq_inv_mul]
      exact mul_lt_mul_of_pos_left (hξ.2 last) (inv_pos.mpr (p.a_pos (m + 1)))
    have htot : robinNegPotential p (m + 1) β uR =
        decreasingPotential p (m + 1) + termB + termQ := by
      ext ξ
      rw [robinNegPotential_def, Pi.add_apply, Pi.add_apply, decreasingPotential_def]
      dsimp only [termB, termQ, last]
      ring
    rw [htot]
    exact (h1.add_convexOn h2).add_convexOn h3

/-- Coercivity and boundary blow-up (`EPanov1.tex` lines 555–556): every sublevel set
`{ξ ∈ robinCone n \xi_n^* | robinNegPotential p n β uR ξ ≤ M}` is compact. -/
theorem isCompact_robinNegSublevel (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (hF : robinThresholdF p n β < 1) {uR : ℝ} (huR : p.u n < uR) (M : ℝ) :
    IsCompact {ξ ∈ robinCone n (robinLowerBound p n β) |
      robinNegPotential p n β uR ξ ≤ M} := by
  cases n with
  | zero =>
    exact Set.Subsingleton.isCompact fun _ _ _ _ ↦ Subsingleton.elim _ _
  | succ m =>
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let ξStar : ℝ := robinLowerBound p (m + 1) β
    have hξStar_pos : 0 < ξStar := robinLowerBound_pos p (m + 1) hβ hF
    let S : Set (Fin (m + 1) → ℝ) :=
      {ξ ∈ robinCone (m + 1) ξStar | robinNegPotential p (m + 1) β uR ξ ≤ M}
    have htermB_nonneg : ∀ ξ ∈ robinCone (m + 1) ξStar,
        0 ≤ -(p.k (m + 1) * (uR - p.u (m + 1)) *
          Real.log (stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β)) := by
      intro ξ hξ
      have hpos := robinCone_last_diff_pos p hβ hF hξ
      have hlt : stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β < 1 := by
        linarith [stefanF_lt_one (ξ last / p.a (m + 1)), robinThresholdF_pos p (m + 1) hβ]
      have hlog : Real.log (stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β) ≤ 0 :=
        (Real.log_neg hpos hlt).le
      have hku : 0 ≤ p.k (m + 1) * (uR - p.u (m + 1)) :=
        mul_nonneg (p.k_pos (m + 1)).le (sub_pos.mpr huR).le
      nlinarith
    let C : ℝ := p.k (m + 1) * (p.u (m + 2) - p.u (m + 1)) *
      (-Real.log (robinThresholdF p (m + 1) β))
    have hS_sub_dir : S ⊆ {ξ ∈ stefanCone (m + 1) |
        dirichletPotential p (m + 1) (p.u (m + 2)) ξ ≤ M + C} := by
      intro ξ hξ
      have hcone := robinCone_mem_stefanCone hξStar_pos hξ.1
      refine ⟨hcone, ?_⟩
      have hE := hξ.2
      rw [robinNegPotential_def] at hE
      rw [dirichletPotential_def]
      have hF_gt : robinThresholdF p (m + 1) β < stefanF (ξ last / p.a (m + 1)) := by
        have hpos := robinCone_last_diff_pos p hβ hF hξ.1
        linarith
      have hlog_le : -Real.log (stefanF (ξ last / p.a (m + 1))) ≤
          -Real.log (robinThresholdF p (m + 1) β) :=
        neg_le_neg (Real.log_le_log (robinThresholdF_pos p (m + 1) hβ) hF_gt.le)
      have hku_pos : 0 ≤ p.k (m + 1) * (p.u (m + 2) - p.u (m + 1)) :=
        mul_nonneg (p.k_pos (m + 1)).le (p.u_sub_pos (m + 1)).le
      have hB_bound : -(p.k (m + 1) * (p.u (m + 2) - p.u (m + 1)) *
          Real.log (stefanF (ξ last / p.a (m + 1)))) ≤ C := by
        dsimp only [C]
        nlinarith
      dsimp only [last] at htermB_nonneg hB_bound
      linarith [htermB_nonneg ξ hξ.1]
    have hK_dir : IsCompact {ξ ∈ stefanCone (m + 1) |
        dirichletPotential p (m + 1) (p.u (m + 2)) ξ ≤ M + C} :=
      isCompact_dirichletSublevel p (m + 1) (p.u_lt_succ (m + 1)) (M + C)
    have hS_seq : IsSeqClosed S := by
      intro u u_lim hu_mem hu_tendsto
      have hu_dir : ∀ k, u k ∈ {ξ ∈ stefanCone (m + 1) |
          dirichletPotential p (m + 1) (p.u (m + 2)) ξ ≤ M + C} :=
        fun k ↦ hS_sub_dir (hu_mem k)
      have hu_lim_dir := hK_dir.isClosed.mem_of_tendsto hu_tendsto (Eventually.of_forall hu_dir)
      have hge_star : ∀ i : Fin (m + 1), ξStar ≤ u_lim i := by
        intro i
        have hcont_i : Tendsto (fun k ↦ u k i) atTop (𝓝 (u_lim i)) :=
          (continuous_apply i).continuousAt.tendsto.comp hu_tendsto
        exact ge_of_tendsto' hcont_i fun k ↦ ((hu_mem k).1.2 i).le
      have hgt_last : ξStar < u_lim last := by
        rcases eq_or_lt_of_le (hge_star last) with heq | hlt
        · exfalso
          have hpos_lim : ∀ k, 0 < stefanF (u k last / p.a (m + 1)) -
              robinThresholdF p (m + 1) β :=
            fun k ↦ robinCone_last_diff_pos p hβ hF (hu_mem k).1
          have ht_zero : Tendsto
              (fun k ↦ stefanF (u k last / p.a (m + 1)) - robinThresholdF p (m + 1) β)
              atTop (𝓝 0) := by
            have hc : ContinuousAt
                (fun ξ : Fin (m + 1) → ℝ ↦
                  stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β) u_lim :=
              ((continuous_stefanF.comp
                ((continuous_apply last : Continuous fun ξ : Fin (m + 1) → ℝ ↦ ξ last).div_const
                  _)).sub continuous_const).continuousAt
            have hval0 : stefanF (u_lim last / p.a (m + 1)) - robinThresholdF p (m + 1) β = 0 := by
              rw [← heq, stefanF_robinLowerBound_div p (m + 1) hβ hF, sub_self]
            rw [← hval0]
            exact hc.tendsto.comp hu_tendsto
          have hlog_bot : Tendsto
              (fun k ↦ Real.log (stefanF (u k last / p.a (m + 1)) -
                robinThresholdF p (m + 1) β))
              atTop atBot :=
            Real.tendsto_log_nhdsGT_zero.comp
              (tendsto_nhdsWithin_iff.mpr ⟨ht_zero, Eventually.of_forall hpos_lim⟩)
          have hku : 0 < p.k (m + 1) * (uR - p.u (m + 1)) :=
            mul_pos (p.k_pos (m + 1)) (sub_pos.mpr huR)
          have hB_top : Tendsto
              (fun k ↦ -(p.k (m + 1) * (uR - p.u (m + 1)) *
                Real.log (stefanF (u k last / p.a (m + 1)) - robinThresholdF p (m + 1) β)))
              atTop atTop :=
            Filter.tendsto_neg_atBot_atTop.comp (Filter.Tendsto.const_mul_atBot hku hlog_bot)
          have hE_top : Tendsto (fun k ↦ robinNegPotential p (m + 1) β uR (u k)) atTop atTop := by
            refine tendsto_atTop_mono (fun k ↦ ?_) hB_top
            rw [robinNegPotential_def]
            have h1 := dirichletPotential_nonneg p le_rfl (hu_dir k).1
            rw [dirichletPotential_def, sub_self, mul_zero, zero_mul, sub_zero] at h1
            linarith
          obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hE_top) (M + 1))
          linarith [hN N le_rfl, (hu_mem N).2]
        · exact hlt
      have hgt_all : ∀ i : Fin (m + 1), ξStar < u_lim i := by
        intro i
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with hil | hil
        · have : i = last := Fin.ext hil
          rwa [this]
        · exact hgt_last.trans (hu_lim_dir.1.1 (Fin.mk_lt_mk.mpr hil))
      have hcone_lim : u_lim ∈ robinCone (m + 1) ξStar := ⟨hu_lim_dir.1.1, hgt_all⟩
      have hcont_E : ContinuousAt (robinNegPotential p (m + 1) β uR) u_lim := by
        have hcont_dir : ContinuousAt (dirichletPotential p (m + 1) (p.u (m + 1))) u_lim :=
          (continuousOn_dirichletPotential p (m + 1) (p.u (m + 1)) u_lim
            hu_lim_dir.1).continuousAt
            ((isOpen_stefanCone (m + 1)).mem_nhds hu_lim_dir.1)
        have hcont_B : ContinuousAt
            (fun ξ : Fin (m + 1) → ℝ ↦ -(p.k (m + 1) * (uR - p.u (m + 1)) *
              Real.log (stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β)))
            u_lim := by
          refine ContinuousAt.neg (continuousAt_const.mul (ContinuousAt.log ?_ ?_))
          · exact ((continuous_stefanF.comp
              ((continuous_apply last : Continuous fun ξ : Fin (m + 1) → ℝ ↦ ξ last).div_const
                _)).sub continuous_const).continuousAt
          · exact (robinCone_last_diff_pos p hβ hF hcone_lim).ne'
        have heq_E : robinNegPotential p (m + 1) β uR = fun ξ : Fin (m + 1) → ℝ ↦
            dirichletPotential p (m + 1) (p.u (m + 1)) ξ +
              -(p.k (m + 1) * (uR - p.u (m + 1)) *
                Real.log (stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β)) := by
          ext ξ
          rw [robinNegPotential_def, dirichletPotential_def, sub_self, mul_zero, zero_mul,
            sub_zero]
          dsimp only [last]
          ring
        rw [heq_E]
        exact hcont_dir.add hcont_B
      exact ⟨hcone_lim, le_of_tendsto' (hcont_E.tendsto.comp hu_tendsto) fun k ↦ (hu_mem k).2⟩
    exact hK_dir.of_isClosed_subset hS_seq.isClosed hS_sub_dir

/-- Existence and uniqueness of the global minimizer of `robinNegPotential` on `robinCone`
(`EPanov1.tex` line 556). -/
theorem existsUnique_isMinOn_robinNegPotential (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (hF : robinThresholdF p n β < 1) {uR : ℝ} (huR : p.u n < uR) :
    ∃! ξ : Fin n → ℝ, ξ ∈ robinCone n (robinLowerBound p n β) ∧
      IsMinOn (robinNegPotential p n β uR) (robinCone n (robinLowerBound p n β)) ξ := by
  let ξStar := robinLowerBound p n β
  have hξStar_pos : 0 < ξStar := robinLowerBound_pos p n hβ hF
  obtain ⟨ξ₀, hξ₀⟩ := robinCone_nonempty n ξStar
  let M := robinNegPotential p n β uR ξ₀
  have hK : IsCompact {ξ ∈ robinCone n ξStar | robinNegPotential p n β uR ξ ≤ M} :=
    isCompact_robinNegSublevel p n hβ hF huR M
  have hne : {ξ ∈ robinCone n ξStar | robinNegPotential p n β uR ξ ≤ M}.Nonempty :=
    ⟨ξ₀, hξ₀, le_rfl⟩
  have hcont : ContinuousOn (robinNegPotential p n β uR)
      {ξ ∈ robinCone n ξStar | robinNegPotential p n β uR ξ ≤ M} := by
    rcases n with _ | m
    · have : robinNegPotential p 0 β uR =
          fun _ ↦ -(p.k 0 * (uR - p.u 0) * Real.log (1 - robinThresholdF p 0 β)) := by
        ext ξ; simp [robinNegPotential_def]
      rw [this]; exact continuousOn_const
    · let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      have heq_E : robinNegPotential p (m + 1) β uR = fun ξ : Fin (m + 1) → ℝ ↦
          dirichletPotential p (m + 1) (p.u (m + 1)) ξ +
            -(p.k (m + 1) * (uR - p.u (m + 1)) *
              Real.log (stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β)) := by
        ext ξ
        rw [robinNegPotential_def, dirichletPotential_def, sub_self, mul_zero, zero_mul, sub_zero]
        dsimp only [last]
        ring
      rw [heq_E]
      refine ((continuousOn_dirichletPotential p (m + 1) (p.u (m + 1))).mono ?_).add ?_
      · intro _ h
        exact robinCone_mem_stefanCone hξStar_pos h.1
      refine ContinuousOn.neg (continuousOn_const.mul (ContinuousOn.log ?_ ?_))
      · exact ((continuous_stefanF.comp
          ((continuous_apply last : Continuous fun ξ : Fin (m + 1) → ℝ ↦ ξ last).div_const
            _)).sub continuous_const).continuousOn
      · intro ξ hξ
        exact (robinCone_last_diff_pos p hβ hF hξ.1).ne'
  obtain ⟨ξmin, hξmin_mem, hξmin_le⟩ := hK.exists_isMinOn hne hcont
  have hmin : IsMinOn (robinNegPotential p n β uR) (robinCone n ξStar) ξmin := by
    intro ζ hζ
    by_cases hleM : robinNegPotential p n β uR ζ ≤ M
    · exact hξmin_le ⟨hζ, hleM⟩
    · push Not at hleM
      exact (hξmin_mem.2).trans hleM.le
  refine ⟨ξmin, ⟨hξmin_mem.1, hmin⟩, fun ζ hζ ↦ ?_⟩
  rcases hζ with ⟨hζ_cone, hζ_min⟩
  by_contra hne_ζ
  have hsc := strictConvexOn_robinNegPotential p n hβ hF huR
  have hmid_lt := hsc.2 hζ_cone hξmin_mem.1 hne_ζ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_mem : (1 / 2 : ℝ) • ζ + (1 / 2 : ℝ) • ξmin ∈ robinCone n ξStar :=
    convex_robinCone n ξStar hζ_cone hξmin_mem.1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hle_mid : robinNegPotential p n β uR ξmin ≤
      robinNegPotential p n β uR ((1 / 2 : ℝ) • ζ + (1 / 2 : ℝ) • ξmin) := hmin hmid_mem
  have hval_eq : robinNegPotential p n β uR ζ = robinNegPotential p n β uR ξmin :=
    le_antisymm (hζ_min hξmin_mem.1) (hmin hζ_cone)
  simp only [smul_eq_mul] at hmid_lt
  linarith

/-- Every critical point `\xi \in \text{robinCone } n\ \xi_n^*` of `robinNegPotential p n β uR`
is a strict global minimizer on `robinCone n \xi_n^*`. -/
theorem robinNegPotential_strictMin_of_jumpEqs_zero (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (hF : robinThresholdF p n β < 1) {uR : ℝ} (huR : p.u n < uR)
    {ξ η : Fin n → ℝ} (hξ : ξ ∈ robinCone n (robinLowerBound p n β))
    (hjump : ∀ j : Fin n, robinNegJumpEqs p n β uR ξ j = 0)
    (hη : η ∈ robinCone n (robinLowerBound p n β)) (hne : η ≠ ξ) :
    robinNegPotential p n β uR ξ < robinNegPotential p n β uR η := by
  let φ : ℝ → ℝ := fun t ↦ robinNegPotential p n β uR (ξ + t • (η - ξ))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ξ + t • (η - ξ) ∈ robinCone n (robinLowerBound p n β) := by
    rintro t ⟨ht0, ht1⟩
    have hcomb : ξ + t • (η - ξ) = (1 - t) • ξ + t • η := by
      ext i; simp [smul_eq_mul]; ring
    rw [hcomb]
    exact convex_robinCone n (robinLowerBound p n β) hξ hη (sub_nonneg.mpr ht1) ht0 (by ring)
  have hsc : StrictConvexOn ℝ (Set.Icc 0 1) φ := by
    refine ⟨convex_Icc 0 1, ?_⟩
    rintro t₁ ht₁ t₂ ht₂ ht_ne a b ha hb hab
    have hpt_ne : ξ + t₁ • (η - ξ) ≠ ξ + t₂ • (η - ξ) := by
      intro heq
      have hsmul : (t₁ - t₂) • (η - ξ) = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr (add_left_cancel heq)
      rcases smul_eq_zero.mp hsmul with ht0 | hdiff0
      · exact ht_ne (sub_eq_zero.mp ht0)
      · exact hne (sub_eq_zero.mp hdiff0)
    have harg : ξ + (a • t₁ + b • t₂) • (η - ξ) =
        a • (ξ + t₁ • (η - ξ)) + b • (ξ + t₂ • (η - ξ)) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc ξ i + (a * t₁ + b * t₂) * (η i - ξ i)
          = (a + b) * ξ i + (a * t₁ + b * t₂) * (η i - ξ i) := by rw [hab, one_mul]
        _ = a * (ξ i + t₁ * (η i - ξ i)) + b * (ξ i + t₂ * (η i - ξ i)) := by ring
    dsimp only [φ]
    rw [harg]
    exact (strictConvexOn_robinNegPotential p n hβ hF huR).2 (hseg t₁ ht₁) (hseg t₂ ht₂)
      hpt_ne ha hb hab
  have hd0 : HasDerivAt φ 0 0 := by
    have h := hasDerivAt_robinNegPotential_line p n hβ hF uR hξ (η - ξ)
    have hzero : (∑ j : Fin n, robinNegJumpEqs p n β uR ξ j * (η - ξ) j) = 0 := by
      simp [hjump]
    rwa [hzero] at h
  by_contra hle
  push Not at hle
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf_lt : φ (1 / 2) < φ 0 := by
    have hstep := hsc.2 h0_mem h1_mem zero_ne_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have harg : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
    rw [harg] at hstep
    have h0_eq : φ 0 = robinNegPotential p n β uR ξ := by simp [φ]
    have h1_eq : φ 1 = robinNegPotential p n β uR η := by simp [φ]
    simp only [smul_eq_mul, h0_eq, h1_eq] at hstep ⊢
    linarith
  set δ := φ 0 - φ (1 / 2)
  have hδ : 0 < δ := sub_pos.mpr hhalf_lt
  have hslope_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (φ (0 + s) - φ 0) ≤ -2 * δ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hconv := hsc.convexOn.2 h0_mem hhalf_mem (by linarith [hs.2] : (0 : ℝ) ≤ 1 - 2 * s)
      (by linarith [hs.1] : (0 : ℝ) ≤ 2 * s) (by ring)
    have harg : (1 - 2 * s) • (0 : ℝ) + (2 * s) • (1 / 2 : ℝ) = s := by
      simp [smul_eq_mul]; ring
    rw [harg] at hconv
    simp only [zero_add, smul_eq_mul] at hconv ⊢
    have hdiff : φ s - φ 0 ≤ s * (-2 * δ) := by
      dsimp only [δ]; linarith
    calc s⁻¹ * (φ s - φ 0) ≤ s⁻¹ * (s * (-2 * δ)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hs.1.le)
      _ = -2 * δ := by field_simp [hs.1.ne']
  have hlim := hd0.tendsto_slope_zero_right
  have hcontra : 0 ≤ -2 * δ := le_of_tendsto hlim hslope_le
  linarith

/-- Uniqueness of critical points / solutions of `robinNegJumpEqs p n β uR ξ = 0` in `robinCone`
(`EPanov1.tex` line 557). -/
theorem unique_robinNegJumpEqs_zero (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (hF : robinThresholdF p n β < 1) {uR : ℝ} (huR : p.u n < uR)
    {ξ₁ ξ₂ : Fin n → ℝ} (h₁ : ξ₁ ∈ robinCone n (robinLowerBound p n β))
    (h₂ : ξ₂ ∈ robinCone n (robinLowerBound p n β))
    (heq₁ : ∀ j : Fin n, robinNegJumpEqs p n β uR ξ₁ j = 0)
    (heq₂ : ∀ j : Fin n, robinNegJumpEqs p n β uR ξ₂ j = 0) :
    ξ₁ = ξ₂ := by
  by_contra hne
  have h12 := robinNegPotential_strictMin_of_jumpEqs_zero p n hβ hF huR h₁ heq₁ h₂ (Ne.symm hne)
  have h21 := robinNegPotential_strictMin_of_jumpEqs_zero p n hβ hF huR h₂ heq₂ h₁ hne
  linarith

/-- Uniqueness of the self-similar solution of type `n` for the negative-connection Stefan–Robin
problem (`EPanov1.tex` line 557, `Theorem 3.2`). -/
theorem unique_selfSimilarRobinNegSol (p : StefanParams) (n : ℕ) {β uR : ℝ} (hβ : 0 < β)
    (huR : p.u n < uR) {U₁ U₂ : ℝ → ℝ}
    (h₁ : IsSelfSimilarRobinNegSol p n β uR U₁)
    (h₂ : IsSelfSimilarRobinNegSol p n β uR U₂) :
    U₁ = U₂ := by
  rcases h₁ with ⟨ξ₁, hcone₁, hF₁, _, _, hjumps₁, hU₁⟩
  rcases h₂ with ⟨ξ₂, hcone₂, hF₂, _, _, hjumps₂, hU₂⟩
  rw [hU₁, hU₂]
  rcases n with _ | m
  · have hξ : ξ₁ = ξ₂ := Subsingleton.elim _ _
    rw [hξ]
  · have hF_lt : robinThresholdF p (m + 1) β < 1 := by
      have hgt := hF₁ (Nat.succ_pos m)
      simp only [Nat.add_sub_cancel] at hgt
      have hlt1 : stefanF (ξ₁ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) < 1 := stefanF_lt_one _
      dsimp only [robinThresholdF]
      linarith
    have hmem_cone : ∀ {ξ : Fin (m + 1) → ℝ}, ξ ∈ stefanCone (m + 1) →
        robinThresholdF p (m + 1) β <
          stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) →
        ξ ∈ robinCone (m + 1) (robinLowerBound p (m + 1) β) := by
      intro ξ hcone hgt
      refine ⟨hcone.1, fun i ↦ ?_⟩
      have hle_last : ξ ⟨m, Nat.lt_succ_self m⟩ ≤ ξ i := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with hil | hil
        · have : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hil
          rw [this]
        · exact (hcone.1 (Fin.mk_lt_mk.mpr hil)).le
      have hlt_last : robinLowerBound p (m + 1) β < ξ ⟨m, Nat.lt_succ_self m⟩ := by
        rw [robinLowerBound_def, ← lt_div_iff₀' (p.a_pos (m + 1))]
        have hposF := robinThresholdF_pos p (m + 1) hβ
        exact (stefanFInv_lt_iff ⟨by linarith, hF_lt⟩).mpr hgt
      exact hlt_last.trans_le hle_last
    have hrc₁ := hmem_cone hcone₁ (hF₁ (Nat.succ_pos m))
    have hrc₂ := hmem_cone hcone₂ (hF₂ (Nat.succ_pos m))
    have hξ_eq : ξ₁ = ξ₂ :=
      unique_robinNegJumpEqs_zero p (m + 1) hβ hF_lt huR hrc₁ hrc₂ hjumps₁ hjumps₂
    rw [hξ_eq]

/-- Necessary condition `\eqref{nc}` (`EPanov1.tex` line 559) for existence of a type-`n`
self-similar solution to the negative-connection Stefan–Robin problem `\eqref{Robn}`:
`F_n < F(\xi_n^{n+1} / a_n)` (or `F_0 < 1` when `n = 0`). -/
def robinNegNecessityCond (p : StefanParams) (n : ℕ) (β : ℝ) : Prop :=
  match n with
  | 0 => robinThresholdF p 0 β < 1
  | m + 1 =>
    robinThresholdF p (m + 1) β <
      stefanF (dirichletMinimizer p (m + 1) (p.u (m + 2)) ⟨m, Nat.lt_succ_self m⟩ /
        p.a (m + 1))

/-- Necessity of `\eqref{nc}` (`EPanov1.tex` lines 557–560): if `0 < \beta`, `u_R > u_n`, and
there exists a self-similar solution `U` of type `n` to `\eqref{1}`, `\eqref{St}`, `\eqref{Robn}`,
then `robinNegNecessityCond p n β` holds. -/
theorem robinNegNecessityCond_of_sol (p : StefanParams) (n : ℕ) {β uR : ℝ} (hβ : 0 < β)
    (huR : p.u n < uR) {U : ℝ → ℝ} (hU : IsSelfSimilarRobinNegSol p n β uR U) :
    robinNegNecessityCond p n β := by
  rcases hU with ⟨ξ, hcone, hF_gt, hF0_gt, hu0_le, hjumps, _⟩
  rcases n with _ | m
  · exact hF0_gt rfl
  · let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hF_cond : robinThresholdF p (m + 1) β < stefanF (ξ last / p.a (m + 1)) :=
      hF_gt (Nat.succ_pos m)
    have hF_pos : 0 < robinThresholdF p (m + 1) β := robinThresholdF_pos p (m + 1) hβ
    have hdiff_pos : 0 < stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β :=
      sub_pos.mpr hF_cond
    let u0_val : ℝ := selfSimilarRobinNegTemp p (m + 1) ξ β uR 0
    have hu0_gt : p.u (m + 1) < u0_val := by
      dsimp only [u0_val]
      rw [selfSimilarRobinNegTemp_eq, selfSimilarTemp_zero p hcone, ← robinThresholdF_def]
      have hnum : 0 < (uR - p.u (m + 1)) /
          (stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β) *
          stefanF (ξ last / p.a (m + 1)) :=
        mul_pos (div_pos (sub_pos.mpr huR) hdiff_pos) (by linarith)
      dsimp only [last]
      linarith
    have hu0_eq : u0_val = p.u (m + 1) + (uR - p.u (m + 1)) /
        (stefanF (ξ last / p.a (m + 1)) - robinThresholdF p (m + 1) β) *
        stefanF (ξ last / p.a (m + 1)) := by
      dsimp only [u0_val]
      rw [selfSimilarRobinNegTemp_eq, selfSimilarTemp_zero p hcone, ← robinThresholdF_def]
    have hdir_jumps : ∀ j : Fin (m + 1), dirichletJumpEqs p (m + 1) u0_val ξ j = 0 := by
      intro j
      have hj := hjumps j
      rw [robinNegJumpEqs_eq_dirichletJumpEqs p (Nat.succ_pos m) hcone
        (by simpa [robinThresholdF_def, last] using hdiff_pos.ne') j] at hj
      simpa [hu0_eq, robinThresholdF_def, last] using hj
    have hξ_dir : ξ = dirichletMinimizer p (m + 1) u0_val :=
      unique_dirichlet_jumpEqs_zero p (m + 1) hu0_gt hcone hdir_jumps
        (dirichletMinimizer_mem_stefanCone p (m + 1) u0_val)
        (dirichletMinimizer_jumpEqs_zero p (m + 1) hu0_gt)
    let ξNext := dirichletMinimizer p (m + 1) (p.u (m + 2))
    have hξ_le : ξ last ≤ ξNext last := by
      by_contra hlt_next
      push Not at hlt_next
      have hu0_lt_next : u0_val < p.u (m + 2) := by
        rcases lt_or_eq_of_le hu0_le with hlt | heq
        · exact hlt
        · exfalso
          have hu0_eq_next : u0_val = p.u (m + 2) := heq
          have hξ_eq_next : ξ = ξNext := by rw [hξ_dir, hu0_eq_next]
          rw [hξ_eq_next] at hlt_next
          exact lt_irrefl _ hlt_next
      have hu0_gt_u0 : p.u 0 < u0_val :=
        (p.u_le_of_le (Nat.zero_le (m + 1))).trans_lt hu0_gt
      have hx_pos : 0 < ξNext last := (dirichletMinimizer_mem_stefanCone p (m + 1) _).2 last
      have hmono := dirichletSolution_strictMono p hu0_gt_u0 hu0_lt_next hx_pos
      have hsol_next : dirichletSolution p (p.u (m + 2)) (ξNext last) = p.u (m + 1) := by
        rw [dirichletSolution_def, p.dirichletType_u_succ]
        exact selfSimilarTemp_at_transition p
          (dirichletMinimizer_mem_stefanCone p (m + 1) (p.u (m + 2))).1 (p.u (m + 2)) last
      have hsol_u0 : p.u (m + 1) < dirichletSolution p u0_val (ξNext last) := by
        rw [dirichletSolution_def, p.dirichletType_eq_of_mem hu0_gt hu0_le, ← hξ_dir,
          selfSimilarTemp_phaseN p hcone.1 u0_val (ξNext last) fun _ ↦ hlt_next,
          dirichletPhaseFormula_succ p ξ u0_val (lt_irrefl _)]
        have hF_ξ : 0 < stefanF (ξ last / p.a (m + 1)) :=
          stefanF_pos (div_pos (hcone.2 last) (p.a_pos (m + 1)))
        have hF_lt : stefanF (ξNext last / p.a (m + 1)) < stefanF (ξ last / p.a (m + 1)) :=
          strictMono_stefanF (div_lt_div_of_pos_right hlt_next (p.a_pos (m + 1)))
        have hterm : 0 < (u0_val - p.u (m + 1)) / stefanF (ξ last / p.a (m + 1)) *
            (stefanF (ξ last / p.a (m + 1)) - stefanF (ξNext last / p.a (m + 1))) :=
          mul_pos (div_pos (sub_pos.mpr hu0_gt) hF_ξ) (sub_pos.mpr hF_lt)
        dsimp only [last]
        linarith
      linarith
    have hF_mono : stefanF (ξ last / p.a (m + 1)) ≤ stefanF (ξNext last / p.a (m + 1)) :=
      strictMono_stefanF.monotone (div_le_div_of_nonneg_right hξ_le (p.a_pos (m + 1)).le)
    dsimp only [robinNegNecessityCond]
    exact hF_cond.trans_le hF_mono

/-- Explicit upper threshold `\varepsilon` for `u_R - u_n` in `Theorem 3.2` (`\label{th7}`,
`EPanov1.tex` line 574):
`\varepsilon = \frac{k_n (u_{n+1} - u_n)}{a_n \beta \sqrt{\pi}}`
`\cdot (1 / F_n - 1 / F(\xi_n^{n+1} / a_n))`. -/
def robinNegThresholdEps (p : StefanParams) (n : ℕ) (β : ℝ) : ℝ :=
  match n with
  | 0 =>
    p.k 0 * (p.u 1 - p.u 0) / (p.a 0 * β * Real.sqrt Real.pi) *
      (1 / robinThresholdF p 0 β - 1)
  | m + 1 =>
    p.k (m + 1) * (p.u (m + 2) - p.u (m + 1)) / (p.a (m + 1) * β * Real.sqrt Real.pi) *
      (1 / robinThresholdF p (m + 1) β -
        1 / stefanF (dirichletMinimizer p (m + 1) (p.u (m + 2)) ⟨m, Nat.lt_succ_self m⟩ /
          p.a (m + 1)))

/-- Positivity `0 < robinNegThresholdEps p n β` when `0 < \beta` and `\eqref{nc}` holds. -/
theorem robinNegThresholdEps_pos (p : StefanParams) (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (hnc : robinNegNecessityCond p n β) :
    0 < robinNegThresholdEps p n β := by
  rcases n with _ | m
  · dsimp only [robinNegThresholdEps]
    refine mul_pos (div_pos (mul_pos (p.k_pos 0) (p.u_sub_pos 0))
      (mul_pos (mul_pos (p.a_pos 0) hβ) (Real.sqrt_pos.mpr Real.pi_pos))) ?_
    have hF_pos := robinThresholdF_pos p 0 hβ
    have h1 : 1 < 1 / robinThresholdF p 0 β := (one_lt_div hF_pos).mpr hnc
    linarith
  · dsimp only [robinNegThresholdEps]
    refine mul_pos (div_pos (mul_pos (p.k_pos (m + 1)) (p.u_sub_pos (m + 1)))
      (mul_pos (mul_pos (p.a_pos (m + 1)) hβ) (Real.sqrt_pos.mpr Real.pi_pos))) ?_
    have hF_pos := robinThresholdF_pos p (m + 1) hβ
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hF_pos hnc)

/-- `Theorem 3.2` (`\label{th7}`, `EPanov1.tex` lines 563–577): assume `\beta > 0` and condition
`\eqref{nc}` holds (`robinNegNecessityCond p n β`). Then for all
`u_R \in (u_n, u_n + \varepsilon)` with `\varepsilon = robinNegThresholdEps p n β`, the
negative-connection Stefan–Robin problem `\eqref{1}`, `\eqref{St}`, `\eqref{Robn}` has a unique
self-similar solution of type `n`. -/
theorem existsUnique_selfSimilarRobinNegSol (p : StefanParams) (n : ℕ) {β uR : ℝ} (hβ : 0 < β)
    (hnc : robinNegNecessityCond p n β) (huR_lo : p.u n < uR)
    (huR_hi : uR < p.u n + robinNegThresholdEps p n β) :
    ∃! U : ℝ → ℝ, IsSelfSimilarRobinNegSol p n β uR U := by
  let f : ℝ → ℝ := fun r ↦ dirichletToNeumann p r - β * (r - uR)
  have hf_cont : ContinuousOn f (Set.Icc (p.u n) (p.u (n + 1))) := by
    rcases n with _ | m
    · intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · have hlim0 := tendsto_dirichletToNeumann_right_u0 p
        have hlim_sub : Tendsto f (𝓝[Set.Ioi (p.u 0)] (p.u 0))
            (𝓝 (0 - β * (p.u 0 - uR))) := by
          refine hlim0.sub ?_
          have hc : ContinuousAt (fun t : ℝ ↦ β * (t - uR)) (p.u 0) := by fun_prop
          exact hc.continuousWithinAt.tendsto
        have hf0 : f (p.u 0) = 0 - β * (p.u 0 - uR) := by
          dsimp only [f]
          have hdn0 : dirichletToNeumann p (p.u 0) = 0 := by
            have := dirichletToRobin_u_zero p 0
            simpa [dirichletToRobin_def] using this
          rw [hdn0]
        rw [ContinuousWithinAt, hf0, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hspec⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_sub ε hε
        refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
        rcases eq_or_lt_of_le ht.1 with rfl | hgt'
        · simpa [hf0] using hε
        · exact hspec hgt' hdist
      · have hc : ContinuousAt f r :=
          ((continuousOn_dirichletToNeumann p).continuousAt
            (Ioi_mem_nhds hgt)).sub (by fun_prop)
        exact hc.continuousWithinAt
    · refine ((continuousOn_dirichletToNeumann p).mono fun x hx ↦ ?_).sub (by fun_prop)
      exact (p.u_lt_of_lt (Nat.succ_pos m)).trans_le hx.1
  have hf_left : 0 < f (p.u n) := by
    dsimp only [f]
    have hdn : 0 ≤ dirichletToNeumann p (p.u n) := by
      rcases n with _ | m
      · have h0 := dirichletToRobin_u_zero p 0
        rw [dirichletToRobin_def, zero_mul, add_zero] at h0
        exact h0.ge
      · rw [dirichletToNeumann_u_succ]
        exact (neumannThreshold_pos p (Nat.succ_pos m)).le
    have hlin : 0 < β * (uR - p.u n) := mul_pos hβ (sub_pos.mpr huR_lo)
    linarith
  have hf_right : f (p.u (n + 1)) < 0 := by
    dsimp only [f]
    rw [dirichletToNeumann_u_succ]
    have hapos : p.a n ≠ 0 := (p.a_pos n).ne'
    have hβne : β ≠ 0 := hβ.ne'
    have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rcases n with _ | m
    · rw [neumannThreshold_one]
      have hid : p.k 0 * (p.u 1 - p.u 0) / (p.a 0 * Real.sqrt Real.pi) -
          β * (p.u 1 - uR) =
          β * (uR - p.u 0 - robinNegThresholdEps p 0 β) := by
        dsimp only [robinNegThresholdEps, robinThresholdF]
        have hk0 : p.k 0 ≠ 0 := (p.k_pos 0).ne'
        field_simp [hapos, hβne, hpine, hk0]
        ring
      rw [hid]
      exact mul_neg_of_pos_of_neg hβ (by linarith)
    · have hthr : neumannThreshold p (m + 2) =
          p.k (m + 1) * (p.u (m + 2) - p.u (m + 1)) /
            (p.a (m + 1) * Real.sqrt Real.pi *
              stefanF (dirichletMinimizer p (m + 1) (p.u (m + 2)) ⟨m, Nat.lt_succ_self m⟩ /
                p.a (m + 1))) := by
        rw [← dirichletToNeumannPhase_u_succ]
        rfl
      rw [hthr]
      have hF_pos := robinThresholdF_pos p (m + 1) hβ
      have hF_next_pos : 0 <
          stefanF (dirichletMinimizer p (m + 1) (p.u (m + 2)) ⟨m, Nat.lt_succ_self m⟩ /
            p.a (m + 1)) :=
        hF_pos.trans hnc
      have hk1 : p.k (m + 1) ≠ 0 := (p.k_pos (m + 1)).ne'
      have hid : p.k (m + 1) * (p.u (m + 2) - p.u (m + 1)) /
            (p.a (m + 1) * Real.sqrt Real.pi *
              stefanF (dirichletMinimizer p (m + 1) (p.u (m + 2)) ⟨m, Nat.lt_succ_self m⟩ /
                p.a (m + 1))) -
          β * (p.u (m + 2) - uR) =
          β * (uR - p.u (m + 1) - robinNegThresholdEps p (m + 1) β) := by
        dsimp only [robinNegThresholdEps, robinThresholdF]
        field_simp [hapos, hβne, hpine, hk1, hF_next_pos.ne']
        ring
      rw [hid]
      exact mul_neg_of_pos_of_neg hβ (by linarith)
  have hneg_cont : ContinuousOn (fun r ↦ -f r) (Set.Icc (p.u n) (p.u (n + 1))) := hf_cont.neg
  obtain ⟨u0_val, hu0_mem, hu0_neg_eq⟩ := intermediate_value_Icc (p.u_lt_succ n).le hneg_cont
    ⟨by change -f (p.u n) ≤ 0; linarith, by change 0 ≤ -f (p.u (n + 1)); linarith⟩
  have hf_zero : f u0_val = 0 := by
    have h1 : -f u0_val = 0 := hu0_neg_eq
    linarith
  have hu0_gt : p.u n < u0_val := by
    rcases eq_or_lt_of_le hu0_mem.1 with heq | hlt
    · rw [← heq] at hf_zero; linarith
    · exact hlt
  have hu0_lt : u0_val < p.u (n + 1) := by
    rcases eq_or_lt_of_le hu0_mem.2 with heq | hlt
    · rw [heq] at hf_zero; linarith
    · exact hlt
  have hdn_eq : dirichletToNeumannPhase p n u0_val = β * (u0_val - uR) := by
    have h1 : f u0_val = 0 := hf_zero
    dsimp only [f] at h1
    rw [dirichletToNeumann_eq_phase p ⟨hu0_gt, hu0_lt.le⟩] at h1
    linarith
  let ξ := dirichletMinimizer p n u0_val
  have hξ_cone : ξ ∈ stefanCone n := dirichletMinimizer_mem_stefanCone p n u0_val
  have hξ_dir : ∀ j : Fin n, dirichletJumpEqs p n u0_val ξ j = 0 :=
    dirichletMinimizer_jumpEqs_zero p n hu0_gt
  have hapos : p.a n ≠ 0 := (p.a_pos n).ne'
  have hβne : β ≠ 0 := hβ.ne'
  have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rcases n with _ | m
  · rw [dirichletToNeumannPhase_zero] at hdn_eq
    have h1sub : 1 - p.k 0 / (p.a 0 * β * Real.sqrt Real.pi) ≠ 0 := by
      dsimp only [robinNegNecessityCond, robinThresholdF] at hnc
      linarith
    have hlin : p.k 0 * (u0_val - p.u 0) =
        β * (u0_val - uR) * (p.a 0 * Real.sqrt Real.pi) :=
      (div_eq_iff (mul_ne_zero hapos hpine)).mp hdn_eq
    have hsol_u0 : p.u 0 + (uR - p.u 0) / (1 - p.k 0 / (p.a 0 * β * Real.sqrt Real.pi)) =
        u0_val := by
      rw [add_comm, eq_sub_iff_add_eq.symm, div_eq_iff h1sub]
      have hk0_mul : p.k 0 / (p.a 0 * β * Real.sqrt Real.pi) * (u0_val - p.u 0) =
          u0_val - uR := by
        field_simp [hapos, hβne, hpine]
        linarith
      linarith [sub_mul (1 : ℝ) (p.k 0 / (p.a 0 * β * Real.sqrt Real.pi)) (u0_val - p.u 0)]
    have hsol_mem : IsSelfSimilarRobinNegSol p 0 β uR (selfSimilarRobinNegTemp p 0 ξ β uR) := by
      refine ⟨ξ, hξ_cone, fun h ↦ absurd h (by omega), fun _ ↦ hnc, ?_, fun j ↦ Fin.elim0 j, rfl⟩
      rw [selfSimilarRobinNegTemp_eq]
      dsimp only
      rw [hsol_u0, selfSimilarTemp_zero p hξ_cone]
      exact hu0_lt.le
    exact ⟨selfSimilarRobinNegTemp p 0 ξ β uR, hsol_mem,
      fun U hU ↦ unique_selfSimilarRobinNegSol p 0 hβ huR_lo hU hsol_mem⟩
  · rw [dirichletToNeumannPhase_succ] at hdn_eq
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hF_ξ : 0 < stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1)) :=
      stefanF_pos (div_pos (hξ_cone.2 last) (p.a_pos (m + 1)))
    have hlin : p.k (m + 1) * (u0_val - p.u (m + 1)) =
        β * (u0_val - uR) * (p.a (m + 1) * Real.sqrt Real.pi *
          stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1))) :=
      (div_eq_iff (mul_ne_zero (mul_ne_zero hapos hpine) hF_ξ.ne')).mp hdn_eq
    have hu0_gt_uR : uR < u0_val := by
      have hpos_lhs : 0 < β * (u0_val - uR) := by
        rw [← hdn_eq]
        exact div_pos (mul_pos (p.k_pos (m + 1)) (sub_pos.mpr hu0_gt))
          (mul_pos (mul_pos (p.a_pos (m + 1)) (Real.sqrt_pos.mpr Real.pi_pos)) hF_ξ)
      exact sub_pos.mp ((mul_pos_iff_of_pos_left hβ).mp hpos_lhs)
    have hgt_F : p.k (m + 1) / (p.a (m + 1) * β * Real.sqrt Real.pi) <
        stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1)) := by
      have huR_ne : u0_val - uR ≠ 0 := (sub_pos.mpr hu0_gt_uR).ne'
      have hratio_gt : 1 < (u0_val - p.u (m + 1)) / (u0_val - uR) :=
        (one_lt_div (sub_pos.mpr hu0_gt_uR)).mpr (sub_lt_sub_left huR_lo u0_val)
      have hF_eq : stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1)) =
          p.k (m + 1) / (p.a (m + 1) * β * Real.sqrt Real.pi) *
            ((u0_val - p.u (m + 1)) / (u0_val - uR)) := by
        field_simp [hapos, hβne, hpine, hF_ξ.ne', huR_ne]
        linarith
      rw [hF_eq]
      have hF_pos := robinThresholdF_pos p (m + 1) hβ
      rw [robinThresholdF_def] at hF_pos
      simpa only [mul_one] using mul_lt_mul_of_pos_left hratio_gt hF_pos
    have hden_ne : stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1)) -
        p.k (m + 1) / (p.a (m + 1) * β * Real.sqrt Real.pi) ≠ 0 :=
      (sub_pos.mpr hgt_F).ne'
    have hsol_u0 : p.u (m + 1) + (uR - p.u (m + 1)) /
        (stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1)) -
          p.k (m + 1) / (p.a (m + 1) * β * Real.sqrt Real.pi)) *
        stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1)) = u0_val := by
      rw [add_comm, eq_sub_iff_add_eq.symm]
      have hdiv_eq : (uR - p.u (m + 1)) /
          (stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1)) -
            p.k (m + 1) / (p.a (m + 1) * β * Real.sqrt Real.pi)) *
          stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1)) =
          u0_val - p.u (m + 1) := by
        rw [div_mul_eq_mul_div, div_eq_iff hden_ne]
        have hF_mul : p.k (m + 1) / (p.a (m + 1) * β * Real.sqrt Real.pi) *
            (u0_val - p.u (m + 1)) =
            (u0_val - uR) *
              stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1)) := by
          field_simp [hapos, hβne, hpine]
          linarith
        linarith [sub_mul (stefanF (dirichletMinimizer p (m + 1) u0_val last / p.a (m + 1)))
          (p.k (m + 1) / (p.a (m + 1) * β * Real.sqrt Real.pi)) (u0_val - p.u (m + 1))]
      linarith
    have hsol_mem : IsSelfSimilarRobinNegSol p (m + 1) β uR
        (selfSimilarRobinNegTemp p (m + 1) ξ β uR) := by
      refine ⟨ξ, hξ_cone, fun _ ↦ hgt_F, fun h ↦ absurd h (Nat.succ_ne_zero m), ?_, ?_, rfl⟩
      · rw [selfSimilarRobinNegTemp_eq]
        dsimp only [ξ, last] at hsol_u0 ⊢
        rw [hsol_u0, selfSimilarTemp_zero p hξ_cone]
        exact hu0_lt.le
      · intro j
        rw [robinNegJumpEqs_eq_dirichletJumpEqs p (Nat.succ_pos m) hξ_cone
          (by simpa [last] using hden_ne) j]
        dsimp only [ξ, last] at hsol_u0 ⊢
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        rw [hsol_u0]
        exact hξ_dir j
    exact ⟨selfSimilarRobinNegTemp p (m + 1) ξ β uR, hsol_mem,
      fun U hU ↦ unique_selfSimilarRobinNegSol p (m + 1) hβ huR_lo hU hsol_mem⟩

end Papers.arxiv_2608_10732

end
