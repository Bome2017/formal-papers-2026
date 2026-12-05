module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nail Baloul, Amaury Hayat, Thibault Liard,
   Pierre Lissy, "Traffic Flow Reconstruction from Limited Collected Data", arXiv:2602.11336 (v1),
   https://arxiv.org/abs/2602.11336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FollowTheLeader.Convergence
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2602_11336.MicroscopicModel

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantile Atomization, Wasserstein Initialization, LWR Convergence, and Experiment Profiles

Formalization of Sections 5 and 6 of `article.tex`
(N. Baloul, A. Hayat, T. Liard, P. Lissy, "Traffic Flow Reconstruction from Limited Collected Data",
`arXiv:2602.11336v1`).

## Main declarations

* Section 5 (Quantile atomization and `\eqref{atom}`): `rawAtomizationSet`,
  `rawAtomizationSet_not_bddAbove_of_mass_le`, `rawAtomizationSet_not_bddAbove_witness`,
  `atomizationPts`, `atomizationPts_succ_eq_sSup`, `strictMono_atomizationPts`,
  `integral_atomizationPts_eq`, `ae_eq_zero_notMem_Icc_atomizationPts`, and
  `discreteDensity_atomizationPts_le`.
* Section 5 (Rescaled `1`-Wasserstein initialization `\eqref{wasserstein}`, Proposition
  `\label{alpha_assumpt}`, and Remark): `rescaledWassersteinDist`,
  `rescaledWassersteinDist_eq_wassersteinEDist_one`, `maxAlpha`,
  `isLittleO_maxAlpha_iff_tendsto_div`, `proposition_alpha_assumpt_wasserstein_init`,
  `proposition_alpha_assumpt_wasserstein_init_of_feasibleAlphaSet`,
  `remark_log_bound_implies_sublinear`, and `remark_log_bound_wasserstein_init`.
* Section 5 (Full-sequence LWR entropy convergence generalizing Di Francesco–Rosini Theorem 3):
  `tendsto_probe_eulerianDensity_lwr_general`, `tendsto_probe_eulerianDensity_lwr`,
  `tendsto_probe_eulerianDensity_lwr_of_contDiff`, and
  `tendsto_probe_eulerianDensity_lwr_of_log_bound`.
* Section 6 (Traffic parameters, Greenshields velocity, stop-and-go and shock profiles, and joint
  active convergence witness): `paperVMax`, `paperRhoMax`, `greenshieldsVelocity`,
  `greenshieldsVelocitySmooth`, `greenshieldsVelocity_eq_on_Icc`,
  `not_differentiableAt_greenshieldsVelocity_rhoMax`,
  `isVelocityAdmissible_greenshieldsVelocitySmooth`, `stopAndGoInitDensity`,
  `stopAndGoInitDensity_bounds`, `integral_stopAndGoInitDensity`,
  `eVariationOn_stopAndGoInitDensity_le`, `shockInitDensity`, `shockInitDensity_bounds`,
  `integral_shockInitDensity`, `eVariationOn_shockInitDensity_le`, and
  `paper_convergence_nondegenerate_witness`.

## Source correspondence

* `\eqref{atom}` (`article.tex`, Section 5): `rawAtomizationSet` (literal compiled `≤` set),
  `atomizationPts` (repaired strict `<` quantile atomization).
* `\eqref{wasserstein}` (`article.tex`, Section 5): `rescaledWassersteinDist`,
  `rescaledWassersteinDist_eq_wassersteinEDist_one`.
* Proposition `\label{alpha_assumpt}` (`article.tex`, Section 5):
  `maxAlpha`, `proposition_alpha_assumpt_wasserstein_init`,
  `proposition_alpha_assumpt_wasserstein_init_of_feasibleAlphaSet`.
* Remark on `C N log(N)⁻¹` growth (`article.tex`, Section 5):
  `remark_log_bound_implies_sublinear`, `remark_log_bound_wasserstein_init`.
* Generalization of Di Francesco–Rosini Theorem 3 (`article.tex`, Section 5):
  `tendsto_probe_eulerianDensity_lwr_general`, `tendsto_probe_eulerianDensity_lwr`,
  `tendsto_probe_eulerianDensity_lwr_of_contDiff`, and
  `tendsto_probe_eulerianDensity_lwr_of_log_bound`.
* Section 6 velocity and initial profiles (`article.tex`, Section 6):
  `paperVMax`, `paperRhoMax`, `greenshieldsVelocity`, `greenshieldsVelocitySmooth`,
  `stopAndGoInitDensity`, `shockInitDensity`, and `paper_convergence_nondegenerate_witness`.

## Formalization Notes

* In `arXiv:2602.11336v1` (`article.tex`, Section 5, `\eqref{atom}`), the supremum is taken over
  `{x ∈ ℝ : ∫_{\bar{x}_i}^x \bar{\rho}(y) dy ≤ α_i L / N}` with non-strict `≤`. At `i = n - 1`
  on any nonnegative density vanishing outside `[a, b]` with `∫_{\bar{x}_{n-1}}^b \bar{\rho} ≤
  α_{n-1} L / N`, every `x ≥ b` lies in this set, so it is unbounded above
  (`rawAtomizationSet_not_bddAbove_of_mass_le`, `rawAtomizationSet_not_bddAbove_witness`).
  Replacing `≤` with strict `<` on `[x_i, b]` (which agrees with the unbounded `<` set via
  `atomizationPts_succ_eq_sSup`) resolves the ambiguity and yields strict monotonicity and mass
  equipartition.
* In `arXiv:2602.11336v1` (`article.tex`, Section 5, Proposition `\label{alpha_assumpt}`), the
  sequence is denoted `(\rho^N(0))_{n ∈ ℕ}` with subscript `n` rather than `N`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_11336

open Filter MeasureTheory Set Topology
open scoped Asymptotics ENNReal

/-! ### Section 5.1: Quantile Atomization and `\eqref{atom}` Repair -/

section QuantileAtomization

/-- Literal `\eqref{atom}` candidate set `{x ∈ ℝ | ∫ y in xPrev..x, ρ₀ y ≤ αi * L / N}` from
the source paper using non-strict `≤`. -/
@[expose]
def rawAtomizationSet (ρ₀ : ℝ → ℝ) (xPrev L : ℝ) (N : ℕ) (αi : ℝ) : Set ℝ :=
  {x : ℝ | ∫ y in xPrev..x, ρ₀ y ≤ αi * L / (N : ℝ)}

/-- Definitional formula for `rawAtomizationSet`. -/
theorem rawAtomizationSet_def (ρ₀ : ℝ → ℝ) (xPrev L : ℝ) (N : ℕ) (αi : ℝ) :
    rawAtomizationSet ρ₀ xPrev L N αi =
      {x : ℝ | ∫ y in xPrev..x, ρ₀ y ≤ αi * L / (N : ℝ)} := rfl

@[simp, grind =]
theorem mem_rawAtomizationSet_iff (ρ₀ : ℝ → ℝ) (xPrev L : ℝ) (N : ℕ) (αi x : ℝ) :
    x ∈ rawAtomizationSet ρ₀ xPrev L N αi ↔
      ∫ y in xPrev..x, ρ₀ y ≤ αi * L / (N : ℝ) := Iff.rfl

/-- Unboundedness of literal `\eqref{atom}`: whenever `ρ₀` vanishes outside `[a, b]` and
`∫ y in xPrev..b, ρ₀ y ≤ αi * L / N`, the entire ray `[b, ∞)` belongs to `rawAtomizationSet`
and `rawAtomizationSet` is not bounded above. -/
theorem rawAtomizationSet_not_bddAbove_of_mass_le {ρ₀ : ℝ → ℝ} {a b xPrev L αi : ℝ} {N : ℕ}
    (hρ_int : Integrable ρ₀ volume) (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0)
    (hmass : ∫ y in xPrev..b, ρ₀ y ≤ αi * L / (N : ℝ)) :
    Set.Ici b ⊆ rawAtomizationSet ρ₀ xPrev L N αi ∧
      ¬ BddAbove (rawAtomizationSet ρ₀ xPrev L N αi) := by
  have hsub : Set.Ici b ⊆ rawAtomizationSet ρ₀ xPrev L N αi := by
    intro x hx
    rw [mem_rawAtomizationSet_iff,
      ← intervalIntegral.integral_add_adjacent_intervals (b := b)
        hρ_int.intervalIntegrable hρ_int.intervalIntegrable]
    have htail : ∫ y in b..x, ρ₀ y = 0 := by
      rw [intervalIntegral.integral_of_le (Set.mem_Ici.mp hx)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
        hρ_supp y fun hm ↦ (Set.mem_Ioc.mp hy).1.not_ge hm.2
    rw [htail, add_zero]
    exact hmass
  exact ⟨hsub, fun ⟨u, hu⟩ ↦
    (lt_irrefl (max u b + 1)) (lt_of_le_of_lt
      (hu (hsub (Set.mem_Ici.mpr ((le_max_right u b).trans (by linarith)))))
      (by linarith [le_max_left u b]))⟩

/-- Repaired strict quantile atomization points `x₀ < x₁ < ... < x_n` of an initial density `ρ₀` on
`[a, b]` with cell weights `probeWeights L N α`: `x₀ = a` and
`x_{i+1} = sSup {x ∈ [x_i, b] | ∫ y in x_i..x, ρ₀ y < α_i * L / N}`. -/
@[expose]
def atomizationPts {n : ℕ} (ρ₀ : ℝ → ℝ) (a b L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (k : Fin (n + 1)) : ℝ :=
  FollowTheLeader.strictAtomizationPts ρ₀ a b (probeWeights L N α) k

/-- Definitional formula for `atomizationPts`. -/
theorem atomizationPts_def {n : ℕ} (ρ₀ : ℝ → ℝ) (a b L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (k : Fin (n + 1)) :
    atomizationPts ρ₀ a b L N α k =
      FollowTheLeader.strictAtomizationPts ρ₀ a b (probeWeights L N α) k := rfl

@[simp, grind =]
theorem atomizationPts_zero {n : ℕ} (ρ₀ : ℝ → ℝ) (a b L : ℝ) (N : ℕ) (α : Fin n → ℝ) :
    atomizationPts ρ₀ a b L N α 0 = a := rfl

/-- Successor recurrence formula for `atomizationPts`. -/
theorem atomizationPts_succ {n : ℕ} (ρ₀ : ℝ → ℝ) (a b L : ℝ) (N : ℕ) (α : Fin n → ℝ)
    (i : Fin n) :
    atomizationPts ρ₀ a b L N α i.succ =
      sSup {x ∈ Set.Icc (atomizationPts ρ₀ a b L N α i.castSucc) b |
        ∫ y in atomizationPts ρ₀ a b L N α i.castSucc..x, ρ₀ y < α i * L / (N : ℝ)} :=
  FollowTheLeader.strictAtomizationPts_succ ρ₀ a b (probeWeights L N α) i

/-- Every `atomizationPts` node lies in `[a, b]`. -/
theorem atomizationPts_mem_Icc {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    (hab : a ≤ b) (hL : 0 < L) (hN : 0 < N) (hα : ∀ i, 0 < α i) (k : Fin (n + 1)) :
    atomizationPts ρ₀ a b L N α k ∈ Set.Icc a b :=
  FollowTheLeader.strictAtomizationPts_mem_Icc hab (probeWeights_pos hL hN hα) k

/-- Upper endpoint bound `x_n ≤ b` for `atomizationPts`. -/
theorem atomizationPts_last_le {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    (hab : a ≤ b) (hL : 0 < L) (hN : 0 < N) (hα : ∀ i, 0 < α i) :
    atomizationPts ρ₀ a b L N α ⟨n, Nat.lt_succ_self n⟩ ≤ b :=
  FollowTheLeader.strictAtomizationPts_last_le hab (probeWeights_pos hL hN hα)

private theorem sum_probeWeights_eq_L_of_sum {n : ℕ} {L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    (hN : 0 < N) (hα_sum : ∑ i : Fin n, α i = (N : ℝ)) :
    ∑ i : Fin n, probeWeights L N α i = L := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  calc ∑ i : Fin n, probeWeights L N α i
      = ∑ i : Fin n, α i * (L / (N : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [probeWeights_apply, mul_div_assoc]
    _ = (∑ i : Fin n, α i) * (L / (N : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = (N : ℝ) * (L / (N : ℝ)) := by rw [hα_sum]
    _ = L := mul_div_cancel₀ L hN_ne

/-- Strict monotonicity of `atomizationPts` when `∑ i, α i = N` and `∫ a..b, ρ₀ = L`. -/
theorem strictMono_atomizationPts {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    (hab : a ≤ b) (hL : 0 < L) (hN : 0 < N) (hρ_int : Integrable ρ₀ volume)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hα : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = (N : ℝ)) :
    StrictMono (atomizationPts ρ₀ a b L N α) :=
  FollowTheLeader.strictMono_strictAtomizationPts hab hρ_int hρ_mass
    (probeWeights_pos hL hN hα) (sum_probeWeights_eq_L_of_sum hN hα_sum)

/-- Cell mass equipartition `∫ y in x_i..x_{i+1}, ρ₀ y = α_i * L / N` along `atomizationPts`. -/
theorem integral_atomizationPts_eq {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    (hab : a ≤ b) (hL : 0 < L) (hN : 0 < N) (hρ_int : Integrable ρ₀ volume)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hα : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = (N : ℝ))
    (i : Fin n) :
    ∫ y in atomizationPts ρ₀ a b L N α i.castSucc..atomizationPts ρ₀ a b L N α i.succ,
      ρ₀ y = α i * L / (N : ℝ) :=
  FollowTheLeader.integral_strictAtomizationPts_eq hab hρ_int hρ_mass
    (probeWeights_pos hL hN hα) (sum_probeWeights_eq_L_of_sum hN hα_sum) i

/-- Equivalence between `atomizationPts` and the unbounded `ℝ`-supremum with strict `<`. -/
theorem atomizationPts_succ_eq_sSup {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    (hab : a ≤ b) (hL : 0 < L) (hN : 0 < N) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    (hα : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = (N : ℝ)) (i : Fin n) :
    atomizationPts ρ₀ a b L N α i.succ =
      sSup {x : ℝ | ∫ y in atomizationPts ρ₀ a b L N α i.castSucc..x, ρ₀ y < α i * L / (N : ℝ)} :=
  FollowTheLeader.strictAtomizationPts_succ_eq_sSup hab hρ_int hρ_supp hρ_mass
    (probeWeights_pos hL hN hα) (sum_probeWeights_eq_L_of_sum hN hα_sum) i

/-- Almost-everywhere vanishing of `ρ₀` outside `[x₀, x_n]` for `atomizationPts`. -/
theorem ae_eq_zero_notMem_Icc_atomizationPts {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L : ℝ} {N : ℕ}
    {α : Fin n → ℝ} (hab : a ≤ b) (hL : 0 < L) (hN : 0 < N) (hρ_nn : ∀ z, 0 ≤ ρ₀ z)
    (hρ_int : Integrable ρ₀ volume) (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hα : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = (N : ℝ)) :
    ∀ᵐ z ∂volume, z ∉ Set.Icc (atomizationPts ρ₀ a b L N α 0)
      (atomizationPts ρ₀ a b L N α ⟨n, Nat.lt_succ_self n⟩) → ρ₀ z = 0 :=
  FollowTheLeader.ae_eq_zero_notMem_Icc_strictAtomizationPts hab hρ_nn hρ_int hρ_supp hρ_mass
    (probeWeights_pos hL hN hα) (sum_probeWeights_eq_L_of_sum hN hα_sum)

/-- Preservation of an a.e. `L^∞` bound `ρ₀ ≤ M` by discrete densities on `atomizationPts`. -/
theorem discreteDensity_atomizationPts_le {n : ℕ} {ρ₀ : ℝ → ℝ} {a b L M : ℝ} {N : ℕ}
    {α : Fin n → ℝ} (hab : a ≤ b) (hL : 0 < L) (hN : 0 < N) (hρ_int : Integrable ρ₀ volume)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hα : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = (N : ℝ))
    (hM : ∀ᵐ z ∂volume, ρ₀ z ≤ M) (i : Fin n) :
    discreteDensity L N α (atomizationPts ρ₀ a b L N α) i ≤ M :=
  FollowTheLeader.ftlDiscreteDensity_strictAtomizationPts_le hab hρ_int hρ_mass
    (probeWeights_pos hL hN hα) (sum_probeWeights_eq_L_of_sum hN hα_sum) hM i

/-- Concrete counterexample showing failure of `BddAbove` for literal `\eqref{atom}` on a unit
box density `1_{[1, 2]}` with `N = 2`, `n = 2`, `L = 1`, `α = ![1, 1]` at the last step `i = 1`. -/
theorem rawAtomizationSet_not_bddAbove_witness :
    let ρ₀ : ℝ → ℝ := (Set.Icc (1 : ℝ) 2).indicator fun _ ↦ 1
    let α : Fin 2 → ℝ := ![1, 1]
    let x₁ := atomizationPts ρ₀ 1 2 1 2 α 1
    x₁ = 3 / 2 ∧
      Set.Ici (2 : ℝ) ⊆ rawAtomizationSet ρ₀ x₁ 1 2 (α 1) ∧
      ¬ BddAbove (rawAtomizationSet ρ₀ x₁ 1 2 (α 1)) := by
  intro ρ₀ α x₁
  have hρ_int : Integrable ρ₀ volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hρ_supp : ∀ z ∉ Set.Icc (1 : ℝ) 2, ρ₀ z = 0 := fun z hz ↦ Set.indicator_of_notMem hz _
  have hIcc_int : ∀ c d : ℝ, 1 ≤ c → c ≤ d → d ≤ 2 → ∫ y in c..d, ρ₀ y = d - c := by
    intro c d h1c hcd hd2
    rw [intervalIntegral.integral_of_le hcd, setIntegral_congr_fun measurableSet_Ioc
      fun y hy ↦ by
        have hym : y ∈ Set.Icc (1 : ℝ) 2 := ⟨h1c.trans hy.1.le, hy.2.trans hd2⟩
        exact Set.indicator_of_mem hym (fun _ : ℝ ↦ (1 : ℝ)), setIntegral_const,
      Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hcd), smul_eq_mul, mul_one]
  have hρ_mass : ∫ z in (1 : ℝ)..2, ρ₀ z = 1 := by
    rw [hIcc_int 1 2 le_rfl (by norm_num) le_rfl]; norm_num
  have hα_pos : ∀ i : Fin 2, 0 < α i := fun i ↦ by fin_cases i <;> norm_num [α]
  have hα_sum : ∑ i : Fin 2, α i = (2 : ℝ) := by norm_num [α, Fin.sum_univ_two]
  have hx1_eq : x₁ = 3 / 2 := by
    have hcell := integral_atomizationPts_eq (by norm_num : (1 : ℝ) ≤ 2) one_pos (by decide)
      hρ_int hρ_mass hα_pos hα_sum 0
    have hmem := atomizationPts_mem_Icc (n := 2) (ρ₀ := ρ₀) (a := 1) (b := 2) (L := 1) (N := 2)
      (by norm_num) one_pos (by decide) hα_pos 1
    change ∫ y in (1 : ℝ)..x₁, ρ₀ y = α 0 * 1 / (2 : ℝ) at hcell
    rw [hIcc_int 1 x₁ le_rfl hmem.1 hmem.2] at hcell
    norm_num [α] at hcell
    linarith
  have hlast : ∫ y in x₁..2, ρ₀ y ≤ α 1 * 1 / (2 : ℝ) := by
    rw [hx1_eq, hIcc_int (3 / 2) 2 (by norm_num) (by norm_num) le_rfl]
    norm_num [α]
  obtain ⟨hsub, hnot⟩ := rawAtomizationSet_not_bddAbove_of_mass_le hρ_int hρ_supp hlast
  exact ⟨hx1_eq, hsub, hnot⟩

end QuantileAtomization

/-! ### Section 5.2: Rescaled `1`-Wasserstein Distance and Proposition `\label{alpha_assumpt}` -/

section WassersteinInitAndAssumptions

/-- Rescaled `1`-Wasserstein distance `W_{L,1}(f, g) = ‖f((-∞, ·]) - g((-∞, ·])‖_{L¹(ℝ)}` between
integrable traffic densities on `ℝ`. -/
@[expose]
def rescaledWassersteinDist (f g : ℝ → ℝ) : ℝ :=
  FollowTheLeader.wassersteinL1Dist f g

/-- Definitional formula for `rescaledWassersteinDist`. -/
theorem rescaledWassersteinDist_def (f g : ℝ → ℝ) :
    rescaledWassersteinDist f g = FollowTheLeader.wassersteinL1Dist f g := rfl

@[simp, grind =]
theorem rescaledWassersteinDist_self (f : ℝ → ℝ) :
    rescaledWassersteinDist f f = 0 :=
  FollowTheLeader.wassersteinL1Dist_self f

/-- Nonnegativity of `rescaledWassersteinDist`. -/
theorem rescaledWassersteinDist_nonneg (f g : ℝ → ℝ) :
    0 ≤ rescaledWassersteinDist f g :=
  FollowTheLeader.wassersteinL1Dist_nonneg f g

/-- Symmetry of `rescaledWassersteinDist`. -/
theorem rescaledWassersteinDist_comm (f g : ℝ → ℝ) :
    rescaledWassersteinDist f g = rescaledWassersteinDist g f :=
  FollowTheLeader.wassersteinL1Dist_comm f g

/-- Bridge between `rescaledWassersteinDist` and `TauCeti.wassersteinEDist 1` for normalized
probability measures `L⁻¹ f dx` and `L⁻¹ g dx`. -/
theorem rescaledWassersteinDist_eq_wassersteinEDist_one {f g : ℝ → ℝ} {L : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hfg_int : Integrable (fun x ↦ FollowTheLeader.cdfDensity f x -
      FollowTheLeader.cdfDensity g x) volume)
    (hf_mass : ∫ x, f x = L) (hg_mass : ∫ x, g x = L) (hL : 0 < L) :
    ENNReal.ofReal (rescaledWassersteinDist f g) =
      ENNReal.ofReal L *
        TauCeti.wassersteinEDist 1
          ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
          ((ENNReal.ofReal L)⁻¹ • volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) :=
  FollowTheLeader.wassersteinL1Dist_eq_mul_wassersteinEDist_one hf_nn hg_nn hf_int hg_int
    hfg_int hf_mass hg_mass hL

/-- Maximum allocation coordinate `max_{0 ≤ i ≤ n - 1} α_i` (`0` when `n = 0`). -/
@[expose]
def maxAlpha {n : ℕ} (α : Fin n → ℝ) : ℝ :=
  if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ α else 0

/-- Definitional formula for `maxAlpha`. -/
theorem maxAlpha_def {n : ℕ} (α : Fin n → ℝ) :
    maxAlpha α =
      if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ α else 0 := rfl

/-- Evaluation of `maxAlpha` when `0 < n`. -/
theorem maxAlpha_eq_sup' {n : ℕ} (hn : 0 < n) (α : Fin n → ℝ) :
    maxAlpha α = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α := by
  rw [maxAlpha_def, dite_eq_left hn]

/-- Upper bound of each coordinate `α i` by `maxAlpha α`. -/
theorem le_maxAlpha {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    α i ≤ maxAlpha α := by
  rw [maxAlpha_eq_sup' (Nat.zero_lt_of_lt i.isLt)]
  exact Finset.le_sup' α (Finset.mem_univ i)

/-- Nonnegativity of `maxAlpha α` when all coordinates are nonnegative. -/
theorem maxAlpha_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) :
    0 ≤ maxAlpha α := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [maxAlpha_def]
  · exact (hα ⟨0, hn⟩).trans (le_maxAlpha α ⟨0, hn⟩)

private theorem sup'_probeWeights_eq {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (α : Fin n → ℝ) :
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (probeWeights L N α) =
      maxAlpha α * L / (N : ℝ) := by
  have hLN : 0 < L / (N : ℝ) := div_pos hL (Nat.cast_pos.mpr hN)
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [maxAlpha_eq_sup' hn]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun i _ ↦ ?_
    rw [probeWeights_apply, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' α (Finset.mem_univ i)) hLN.le
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne α
    have hi_le : probeWeights L N α i ≤ Finset.univ.sup' hne (probeWeights L N α) :=
      Finset.le_sup' (probeWeights L N α) (Finset.mem_univ i)
    rwa [probeWeights_apply, ← hi] at hi_le

/-- Equivalence between the Landau condition `max_i α_i^N = o(N)` (`=o[atTop]`) and
`max_i α_i^N / N → 0` for eventually nonnegative sequences `maxAlpha (α N)`. -/
theorem isLittleO_maxAlpha_iff_tendsto_div {n : ℕ → ℕ} {α : ∀ N, Fin (n N) → ℝ}
    (hnn : ∀ᶠ N in atTop, 0 ≤ maxAlpha (α N)) :
    (fun N ↦ maxAlpha (α N)) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) ↔
      Tendsto (fun N ↦ maxAlpha (α N) / (N : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro ho
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Asymptotics.isLittleO_iff] at ho
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      ((ho (half_pos hε)).and (hnn.and (eventually_ge_atTop 1)))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hbd, hN_nn, hN1⟩ := hN₀ N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    rw [Real.norm_eq_abs, abs_of_nonneg hN_nn, Real.norm_eq_abs, abs_of_pos hN_pos] at hbd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hN_nn hN_pos.le)]
    exact ((div_le_iff₀ hN_pos).mpr hbd).trans_lt (half_lt_self hε)
  · intro ht
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlt_ev : ∀ᶠ N in atTop, dist (maxAlpha (α N) / (N : ℝ)) 0 < c :=
      eventually_atTop.mpr (Metric.tendsto_atTop.mp ht c hc)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hlt_ev.and (hnn.and (eventually_ge_atTop 1)))
    refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hlt, hN_nn, hN1⟩ := hN₀ N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hN_nn hN_pos.le)] at hlt
    rw [Real.norm_eq_abs, abs_of_nonneg hN_nn, Real.norm_eq_abs, abs_of_pos hN_pos]
    exact ((div_lt_iff₀ hN_pos).mp hlt).le

private theorem rescaledWassersteinDist_atomization_le {n : ℕ} (hn : 0 < n)
    {ρ₀ : ℝ → ℝ} {a b L : ℝ} {N : ℕ} {α : Fin n → ℝ}
    (hab : a ≤ b) (hL : 0 < L) (hN : 0 < N)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    (hα : ∀ i, 0 < α i) (hα_sum : ∑ i, α i = (N : ℝ)) :
    rescaledWassersteinDist (eulerianDensity L N α (atomizationPts ρ₀ a b L N α)) ρ₀ ≤
      (maxAlpha α * L / (N : ℝ)) * (b - a) := by
  have hbound := FollowTheLeader.wassersteinL1Dist_ftlEulerianDensity_strictAtomization_le hn hab
    hρ_nn hρ_int hρ_supp hρ_mass (probeWeights_pos hL hN hα)
    (sum_probeWeights_eq_L_of_sum hN hα_sum)
  change rescaledWassersteinDist (eulerianDensity L N α (atomizationPts ρ₀ a b L N α)) ρ₀ ≤
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (probeWeights L N α)) *
        (atomizationPts ρ₀ a b L N α ⟨n, Nat.lt_succ_self n⟩ - a) at hbound
  rw [sup'_probeWeights_eq hn hL hN α] at hbound
  have hsup_nn : 0 ≤ maxAlpha α * L / (N : ℝ) :=
    div_nonneg (mul_nonneg (maxAlpha_nonneg fun i ↦ (hα i).le) hL.le) (Nat.cast_nonneg N)
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (atomizationPts_last_le hab hL hN hα) a) hsup_nn)

/-- Proposition `\label{alpha_assumpt}`: under quantile atomization `atomizationPts` and the
sublinear growth assumption `max_i α_i^N = o(N)`, the initial Eulerian density `ρ^N(0)` converges
to `ρ₀` in the rescaled `1`-Wasserstein distance `W_{L,1}`. -/
theorem proposition_alpha_assumpt_wasserstein_init {ρ₀ : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hL : 0 < L)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    {n : ℕ → ℕ} {α : ∀ N, Fin (n N) → ℝ}
    (hn : ∀ N ≥ 1, 0 < n N) (hα_pos : ∀ N ≥ 1, ∀ i, 0 < α N i)
    (hα_sum : ∀ N ≥ 1, ∑ i, α N i = (N : ℝ))
    (h_littleO : (fun N ↦ maxAlpha (α N)) =o[atTop] (fun N : ℕ ↦ (N : ℝ))) :
    Tendsto (fun N ↦
      rescaledWassersteinDist
        (eulerianDensity L N (α N) (atomizationPts ρ₀ a b L N (α N))) ρ₀)
      atTop (𝓝 0) := by
  have hnn : ∀ᶠ N in atTop, 0 ≤ maxAlpha (α N) :=
    eventually_atTop.mpr ⟨1, fun N hN ↦ maxAlpha_nonneg fun i ↦ (hα_pos N hN i).le⟩
  have hdiv := (isLittleO_maxAlpha_iff_tendsto_div hnn).mp h_littleO
  have hupper : Tendsto (fun N ↦ (maxAlpha (α N) * L / (N : ℝ)) * (b - a)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun N ↦ (maxAlpha (α N) / (N : ℝ)) * (L * (b - a))) atTop (𝓝 0) := by
      simpa only [zero_mul] using hdiv.mul_const (L * (b - a))
    exact hmul.congr fun N ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun N ↦ rescaledWassersteinDist_nonneg _ _) ?_
  refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
  exact rescaledWassersteinDist_atomization_le (hn N hN) hab hL hN hρ_nn hρ_int hρ_supp hρ_mass
    (hα_pos N hN) (hα_sum N hN)

/-- Variant of `proposition_alpha_assumpt_wasserstein_init` assuming membership
`α N ∈ feasibleAlphaSet L N (x₀ N) (y₀ N)` for `N ≥ 1`. -/
theorem proposition_alpha_assumpt_wasserstein_init_of_feasibleAlphaSet {ρ₀ : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hL : 0 < L)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    {n : ℕ → ℕ} {x₀ y₀ : ∀ N, Fin (n N + 1) → ℝ} {α : ∀ N, Fin (n N) → ℝ}
    (hn : ∀ N ≥ 1, 0 < n N)
    (hα_feas : ∀ N ≥ 1, α N ∈ feasibleAlphaSet L N (x₀ N) (y₀ N))
    (h_littleO : (fun N ↦ maxAlpha (α N)) =o[atTop] (fun N : ℕ ↦ (N : ℝ))) :
    Tendsto (fun N ↦
      rescaledWassersteinDist
        (eulerianDensity L N (α N) (atomizationPts ρ₀ a b L N (α N))) ρ₀)
      atTop (𝓝 0) :=
  proposition_alpha_assumpt_wasserstein_init hab hL hρ_nn hρ_int hρ_supp hρ_mass hn
    (fun N hN i ↦ pos_of_mem_feasibleAlphaSet (hα_feas N hN) i)
    (fun N hN ↦ (hα_feas N hN).2) h_littleO

/-- Remark on sublinear logarithmic growth: if `0 ≤ max_i α_i^N` and
`max_i α_i^N ≤ C * N * (log N)⁻¹` eventually for some `C > 0`, then `max_i α_i^N = o(N)`. -/
theorem remark_log_bound_implies_sublinear {n : ℕ → ℕ} {α : ∀ N, Fin (n N) → ℝ}
    (hnn : ∀ᶠ N in atTop, 0 ≤ maxAlpha (α N))
    (hlog : ∃ C > 0, ∀ᶠ N in atTop, maxAlpha (α N) ≤ C * (N : ℝ) * (Real.log (N : ℝ))⁻¹) :
    (fun N ↦ maxAlpha (α N)) =o[atTop] (fun N : ℕ ↦ (N : ℝ)) := by
  rcases hlog with ⟨C, hC_pos, hbd⟩
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hCinv : Tendsto (fun N : ℕ ↦ C * (Real.log (N : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp hlog_atTop).const_mul C
  have hdiv : Tendsto (fun N ↦ maxAlpha (α N) / (N : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCinv ?_ ?_
    · filter_upwards [hnn] with N hN_nn
      exact div_nonneg hN_nn (Nat.cast_nonneg N)
    · filter_upwards [hbd, eventually_ge_atTop 2] with N hN_bd hN2
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      refine (div_le_iff₀ hN_pos).mpr ?_
      exact hN_bd.trans_eq (by ring)
  exact (isLittleO_maxAlpha_iff_tendsto_div hnn).mpr hdiv

/-- Remark corollary: logarithmic growth `max_i α_i^N ≤ C N (log N)⁻¹` implies `W_{L,1}`
convergence of the initial Eulerian densities to `ρ₀`. -/
theorem remark_log_bound_wasserstein_init {ρ₀ : ℝ → ℝ} {a b L : ℝ}
    (hab : a ≤ b) (hL : 0 < L)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_int : Integrable ρ₀ volume)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    {n : ℕ → ℕ} {α : ∀ N, Fin (n N) → ℝ}
    (hn : ∀ N ≥ 1, 0 < n N) (hα_pos : ∀ N ≥ 1, ∀ i, 0 < α N i)
    (hα_sum : ∀ N ≥ 1, ∑ i, α N i = (N : ℝ))
    (hlog : ∃ C > 0, ∀ᶠ N in atTop, maxAlpha (α N) ≤ C * (N : ℝ) * (Real.log (N : ℝ))⁻¹) :
    Tendsto (fun N ↦
      rescaledWassersteinDist
        (eulerianDensity L N (α N) (atomizationPts ρ₀ a b L N (α N))) ρ₀)
      atTop (𝓝 0) := by
  have hnn : ∀ᶠ N in atTop, 0 ≤ maxAlpha (α N) :=
    eventually_atTop.mpr ⟨1, fun N hN ↦ maxAlpha_nonneg fun i ↦ (hα_pos N hN i).le⟩
  exact proposition_alpha_assumpt_wasserstein_init hab hL hρ_nn hρ_int hρ_supp hρ_mass hn
    hα_pos hα_sum (remark_log_bound_implies_sublinear hnn hlog)

end WassersteinInitAndAssumptions

/-! ### Section 5.3: Full-Sequence LWR Convergence (Di Francesco–Rosini Theorem 3) -/

section LWRConvergence

private theorem tendsto_sup'_probeWeights_shift {n : ℕ → ℕ} {α : ∀ N, Fin (n N) → ℝ} {L : ℝ}
    (hL : 0 < L) (hn : ∀ N ≥ 1, 0 < n N) (hα_pos : ∀ N ≥ 1, ∀ i, 0 < α N i)
    (h_littleO : (fun N ↦ maxAlpha (α N)) =o[atTop] (fun N : ℕ ↦ (N : ℝ))) :
    Tendsto (fun k : ℕ ↦
      Finset.univ.sup' ⟨⟨0, hn (k + 1) (Nat.succ_pos k)⟩, Finset.mem_univ _⟩
        (probeWeights L (k + 1) (α (k + 1)))) atTop (𝓝 0) := by
  have hnn : ∀ᶠ N in atTop, 0 ≤ maxAlpha (α N) :=
    eventually_atTop.mpr ⟨1, fun N hN ↦ maxAlpha_nonneg fun i ↦ (hα_pos N hN i).le⟩
  have hdiv : Tendsto (fun k : ℕ ↦ (maxAlpha (α (k + 1)) / ((k + 1 : ℕ) : ℝ)) * L)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      (((isLittleO_maxAlpha_iff_tendsto_div hnn).mp h_littleO).comp
        (tendsto_add_atTop_nat 1)).mul_const L
  refine hdiv.congr fun k ↦ ?_
  rw [sup'_probeWeights_eq (hn (k + 1) (Nat.succ_pos k)) hL (Nat.succ_pos k) (α (k + 1))]
  ring

private theorem tendsto_probe_of_shift {F : ℕ → ℝ} (hF : Tendsto (fun k ↦ F (k + 1)) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mp hF

private theorem forall_large_of_shift {P : ℕ → Prop} (hP : ∃ k₀ : ℕ, ∀ k ≥ k₀, P (k + 1)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, P N := by
  obtain ⟨k₀, hk₀⟩ := hP
  refine ⟨k₀ + 1, fun N hN ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
  exact hk₀ k (by omega)

/-- Full-sequence convergence predicate for the parametrized probe-vehicle Eulerian densities
`ρ^N` towards the unique Kružkov entropy solution `ρ` of the LWR conservation law in
`C([0, T]; L¹(ℝ))`, `L¹(ℝ)`, `W_{L,1}`, and `L¹_loc((0, ∞) × ℝ)`. -/
@[expose]
def ProbeLWRConvergence (v vExt : ℝ → ℝ) (vMax : ℝ) (ρ₀ : ℝ → ℝ) (a b L M : ℝ)
    {n : ℕ → ℕ} (α : ∀ N, Fin (n N) → ℝ) (x₀ : ∀ N, Fin (n N + 1) → ℝ) : Prop :=
  ∃ ρ : ℝ → ℝ → ℝ, Measurable (Function.uncurry ρ) ∧
    IsLWRSolution vExt ρ₀ ρ ∧
    (∀ ρ', IsLWRSolution vExt ρ₀ ρ' → ∀ t ≥ 0, ρ' t =ᵐ[volume] ρ t) ∧
    (∀ t ≥ 0, ∀ z, 0 ≤ ρ t z ∧ ρ t z ≤ M) ∧
    (∀ t ≥ 0, ∀ z ∉ Set.Icc (a + v M * t) (b + vMax * t), ρ t z = 0) ∧
    (∀ t ≥ 0, ∫ z, ρ t z = L) ∧
    (∀ T ≥ 0, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
      ∫ z, |eulerianDensity L N (α N) (probeTraj v vMax L N (α N) (x₀ N) t) z - ρ t z| < ε) ∧
    (∀ t ≥ 0, Tendsto (fun N ↦
      ∫ z, |eulerianDensity L N (α N) (probeTraj v vMax L N (α N) (x₀ N) t) z - ρ t z|)
      atTop (𝓝 0)) ∧
    (∀ t ≥ 0, Tendsto (fun N ↦
      rescaledWassersteinDist
        (eulerianDensity L N (α N) (probeTraj v vMax L N (α N) (x₀ N) t)) (ρ t))
      atTop (𝓝 0)) ∧
    (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi 0 ×ˢ Set.univ →
      Tendsto (fun N ↦ ∫ p in K,
        |eulerianDensity L N (α N) (probeTraj v vMax L N (α N) (x₀ N) p.1) p.2 - ρ p.1 p.2|)
        atTop (𝓝 0))

/-- Definitional formula for `ProbeLWRConvergence`. -/
theorem probeLWRConvergence_def (v vExt : ℝ → ℝ) (vMax : ℝ) (ρ₀ : ℝ → ℝ) (a b L M : ℝ)
    {n : ℕ → ℕ} (α : ∀ N, Fin (n N) → ℝ) (x₀ : ∀ N, Fin (n N + 1) → ℝ) :
    ProbeLWRConvergence v vExt vMax ρ₀ a b L M α x₀ =
      ∃ ρ : ℝ → ℝ → ℝ, Measurable (Function.uncurry ρ) ∧
        IsLWRSolution vExt ρ₀ ρ ∧
        (∀ ρ', IsLWRSolution vExt ρ₀ ρ' → ∀ t ≥ 0, ρ' t =ᵐ[volume] ρ t) ∧
        (∀ t ≥ 0, ∀ z, 0 ≤ ρ t z ∧ ρ t z ≤ M) ∧
        (∀ t ≥ 0, ∀ z ∉ Set.Icc (a + v M * t) (b + vMax * t), ρ t z = 0) ∧
        (∀ t ≥ 0, ∫ z, ρ t z = L) ∧
        (∀ T ≥ 0, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Set.Icc 0 T,
          ∫ z, |eulerianDensity L N (α N) (probeTraj v vMax L N (α N) (x₀ N) t) z - ρ t z| < ε) ∧
        (∀ t ≥ 0, Tendsto (fun N ↦
          ∫ z, |eulerianDensity L N (α N) (probeTraj v vMax L N (α N) (x₀ N) t) z - ρ t z|)
          atTop (𝓝 0)) ∧
        (∀ t ≥ 0, Tendsto (fun N ↦
          rescaledWassersteinDist
            (eulerianDensity L N (α N) (probeTraj v vMax L N (α N) (x₀ N) t)) (ρ t))
          atTop (𝓝 0)) ∧
        (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi 0 ×ˢ Set.univ →
          Tendsto (fun N ↦ ∫ p in K,
            |eulerianDensity L N (α N) (probeTraj v vMax L N (α N) (x₀ N) p.1) p.2 - ρ p.1 p.2|)
            atTop (𝓝 0)) := rfl

/-- General LWR convergence theorem for the parametrized probe-vehicle model with arbitrary
admissible initial particle positions `x₀ N` satisfying uniform initial density and total variation
bounds and `W_{L,1}` initialization convergence. -/
theorem tendsto_probe_eulerianDensity_lwr_general
    {v vExt : ℝ → ℝ} {vMax : ℝ} (hv : IsVelocityAdmissible v vMax)
    (hvExt : ContDiff ℝ 1 vExt) (hvExt_eq : Set.EqOn vExt v (Set.Ici 0))
    {ρ₀ : ℝ → ℝ} {a b L M V₀ : ℝ} (hab : a ≤ b) (hL : 0 < L) (hM : 0 < M) (hV₀ : 0 ≤ V₀)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_int : Integrable ρ₀ volume)
    (hρ₀_memLp : MemLp ρ₀ ∞ volume) (hρ_mass : ∫ z in a..b, ρ₀ z = L)
    {n : ℕ → ℕ} {α : ∀ N, Fin (n N) → ℝ}
    (hn : ∀ N ≥ 1, 0 < n N) (hα_pos : ∀ N ≥ 1, ∀ i, 0 < α N i)
    (hα_sum : ∀ N ≥ 1, ∑ i, α N i = (N : ℝ))
    (h_littleO : (fun N ↦ maxAlpha (α N)) =o[atTop] (fun N : ℕ ↦ (N : ℝ)))
    {x₀ : ∀ N, Fin (n N + 1) → ℝ} (hx₀ : ∀ N ≥ 1, StrictMono (x₀ N))
    (hx₀_a : ∀ N ≥ 1, a ≤ x₀ N 0)
    (hx₀_b : ∀ N ≥ 1, x₀ N ⟨n N, Nat.lt_succ_self (n N)⟩ ≤ b)
    (hM_bd : ∀ N (hN : 1 ≤ N), maxInitialDiscreteDensity (hn N hN) L N (α N) (x₀ N) ≤ M)
    (hTV_bd : ∀ N ≥ 1,
      FollowTheLeader.ftlDiscreteTV (discreteDensity L N (α N) (x₀ N)) ≤ V₀)
    (hW1_init : Tendsto (fun N ↦ rescaledWassersteinDist (eulerianDensity L N (α N) (x₀ N)) ρ₀)
      atTop (𝓝 0)) :
    ProbeLWRConvergence v vExt vMax ρ₀ a b L M α x₀ := by
  let n' : ℕ → ℕ := fun k ↦ n (k + 1)
  let w' : ∀ k, Fin (n' k) → ℝ := fun k ↦ probeWeights L (k + 1) (α (k + 1))
  let x₀' : ∀ k, Fin (n' k + 1) → ℝ := fun k ↦ x₀ (k + 1)
  have hW1_shift : Tendsto (fun k ↦ FollowTheLeader.wassersteinL1Dist
      (FollowTheLeader.ftlEulerianDensity (w' k) (x₀' k)) ρ₀) atTop (𝓝 0) :=
    hW1_init.comp (tendsto_add_atTop_nat 1)
  obtain ⟨ρ, hρ_meas, hρ_sol, hρ_mem, hρ_supp_t, hρ_mass_t, hUnif, hL1, hW1, hLoc⟩ :=
    FollowTheLeader.tendsto_ftlEulerianDensity_lwr hv hvExt hvExt_eq hab hM hV₀ hρ_supp hρ_int
      hρ₀_memLp hρ_mass (fun k ↦ hn (k + 1) (Nat.succ_pos k))
      (fun k i ↦ probeWeights_pos hL (Nat.succ_pos k) (hα_pos (k + 1) (Nat.succ_pos k)) i)
      (fun k ↦ sum_probeWeights_eq_L_of_sum (Nat.succ_pos k) (hα_sum (k + 1) (Nat.succ_pos k)))
      (tendsto_sup'_probeWeights_shift hL hn hα_pos h_littleO)
      (fun k ↦ hx₀ (k + 1) (Nat.succ_pos k))
      (fun k ↦ hx₀_a (k + 1) (Nat.succ_pos k))
      (fun k ↦ hx₀_b (k + 1) (Nat.succ_pos k))
      (fun k ↦ hM_bd (k + 1) (Nat.succ_pos k))
      (fun k ↦ hTV_bd (k + 1) (Nat.succ_pos k))
      hW1_shift
  have hρ_lwr : IsLWRSolution vExt ρ₀ ρ := hρ_sol
  refine ⟨ρ, hρ_meas, hρ_lwr,
    fun ρ' hρ' t ht ↦ lwrSolution_uniqueness_ae hvExt hρ₀_memLp hρ_lwr hρ' ht,
    hρ_mem, hρ_supp_t, hρ_mass_t, ?_, ?_, ?_, ?_⟩
  · intro T hT ε hε
    exact forall_large_of_shift (hUnif T hT ε hε)
  · intro t ht
    exact tendsto_probe_of_shift (hL1 t ht)
  · intro t ht
    exact tendsto_probe_of_shift (hW1 t ht)
  · intro K hK hKsub
    exact tendsto_probe_of_shift (hLoc K hK hKsub)

private theorem tendsto_probe_eulerianDensity_lwr_of_ext
    {v vExt : ℝ → ℝ} {vMax : ℝ} (hv : IsVelocityAdmissible v vMax)
    (hvExt : ContDiff ℝ 1 vExt) (hvExt_eq : Set.EqOn vExt v (Set.Ici 0))
    {ρ₀ : ℝ → ℝ} {a b L M V₀ : ℝ} (hab : a ≤ b) (hL : 0 < L) (hM : 0 < M) (hV₀ : 0 ≤ V₀)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_bd : ∀ᵐ z ∂volume, ρ₀ z ≤ M)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_int : Integrable ρ₀ volume)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hρ_tv : eVariationOn ρ₀ Set.univ ≤ ENNReal.ofReal V₀)
    {n : ℕ → ℕ} {α : ∀ N, Fin (n N) → ℝ}
    (hn : ∀ N ≥ 1, 0 < n N) (hα_pos : ∀ N ≥ 1, ∀ i, 0 < α N i)
    (hα_sum : ∀ N ≥ 1, ∑ i, α N i = (N : ℝ))
    (h_littleO : (fun N ↦ maxAlpha (α N)) =o[atTop] (fun N : ℕ ↦ (N : ℝ))) :
    ProbeLWRConvergence v vExt vMax ρ₀ a b L M α
      (fun N ↦ atomizationPts ρ₀ a b L N (α N)) := by
  have hρ₀_memLp : MemLp ρ₀ ∞ volume :=
    memLp_top_of_bound hρ_int.aestronglyMeasurable M (by
      filter_upwards [hρ_bd] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (hρ_nn z)]
      exact hz)
  obtain ⟨ρ, hρ_meas, hρ_sol, hρ_mem, hρ_supp_t, hρ_mass_t, hUnif, hL1, hW1, hLoc⟩ :=
    FollowTheLeader.tendsto_ftlEulerianDensity_strictAtomization_lwr hv hvExt hvExt_eq hab hM hV₀
      hρ_nn hρ_bd hρ_supp hρ_int hρ_mass hρ_tv
      (fun k ↦ hn (k + 1) (Nat.succ_pos k))
      (fun k i ↦ probeWeights_pos hL (Nat.succ_pos k) (hα_pos (k + 1) (Nat.succ_pos k)) i)
      (fun k ↦ sum_probeWeights_eq_L_of_sum (Nat.succ_pos k) (hα_sum (k + 1) (Nat.succ_pos k)))
      (tendsto_sup'_probeWeights_shift hL hn hα_pos h_littleO)
  have hρ_lwr : IsLWRSolution vExt ρ₀ ρ := hρ_sol
  refine ⟨ρ, hρ_meas, hρ_lwr,
    fun ρ' hρ' t ht ↦ lwrSolution_uniqueness_ae hvExt hρ₀_memLp hρ_lwr hρ' ht,
    hρ_mem, hρ_supp_t, hρ_mass_t, ?_, ?_, ?_, ?_⟩
  · intro T hT ε hε
    exact forall_large_of_shift (hUnif T hT ε hε)
  · intro t ht
    exact tendsto_probe_of_shift (hL1 t ht)
  · intro t ht
    exact tendsto_probe_of_shift (hW1 t ht)
  · intro K hK hKsub
    exact tendsto_probe_of_shift (hLoc K hK hKsub)

/-- Full-sequence LWR convergence using a `C¹(ℝ)` extension of any `IsVelocityAdmissible v vMax`
(generalizing Di Francesco–Rosini Theorem 3). -/
theorem tendsto_probe_eulerianDensity_lwr
    {v : ℝ → ℝ} {vMax : ℝ} (hv : IsVelocityAdmissible v vMax)
    {ρ₀ : ℝ → ℝ} {a b L M V₀ : ℝ} (hab : a ≤ b) (hL : 0 < L) (hM : 0 < M) (hV₀ : 0 ≤ V₀)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_bd : ∀ᵐ z ∂volume, ρ₀ z ≤ M)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_int : Integrable ρ₀ volume)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hρ_tv : eVariationOn ρ₀ Set.univ ≤ ENNReal.ofReal V₀)
    {n : ℕ → ℕ} {α : ∀ N, Fin (n N) → ℝ}
    (hn : ∀ N ≥ 1, 0 < n N) (hα_pos : ∀ N ≥ 1, ∀ i, 0 < α N i)
    (hα_sum : ∀ N ≥ 1, ∑ i, α N i = (N : ℝ))
    (h_littleO : (fun N ↦ maxAlpha (α N)) =o[atTop] (fun N : ℕ ↦ (N : ℝ))) :
    ∃ vExt : ℝ → ℝ, ContDiff ℝ 1 vExt ∧ Set.EqOn vExt v (Set.Ici 0) ∧
      ProbeLWRConvergence v vExt vMax ρ₀ a b L M α
        (fun N ↦ atomizationPts ρ₀ a b L N (α N)) := by
  obtain ⟨vExt, hvExt, hvExt_eq⟩ := FollowTheLeader.exists_contDiff_extension_Ici_one hv.contDiffOn
  exact ⟨vExt, hvExt, hvExt_eq, tendsto_probe_eulerianDensity_lwr_of_ext hv hvExt hvExt_eq hab hL hM
    hV₀ hρ_nn hρ_bd hρ_supp hρ_int hρ_mass hρ_tv hn hα_pos hα_sum h_littleO⟩

/-- Full-sequence LWR convergence directly in terms of `v` when `v` is globally `C^1(ℝ)`. -/
theorem tendsto_probe_eulerianDensity_lwr_of_contDiff
    {v : ℝ → ℝ} {vMax : ℝ} (hv : IsVelocityAdmissible v vMax) (hv1 : ContDiff ℝ 1 v)
    {ρ₀ : ℝ → ℝ} {a b L M V₀ : ℝ} (hab : a ≤ b) (hL : 0 < L) (hM : 0 < M) (hV₀ : 0 ≤ V₀)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_bd : ∀ᵐ z ∂volume, ρ₀ z ≤ M)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_int : Integrable ρ₀ volume)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hρ_tv : eVariationOn ρ₀ Set.univ ≤ ENNReal.ofReal V₀)
    {n : ℕ → ℕ} {α : ∀ N, Fin (n N) → ℝ}
    (hn : ∀ N ≥ 1, 0 < n N) (hα_pos : ∀ N ≥ 1, ∀ i, 0 < α N i)
    (hα_sum : ∀ N ≥ 1, ∑ i, α N i = (N : ℝ))
    (h_littleO : (fun N ↦ maxAlpha (α N)) =o[atTop] (fun N : ℕ ↦ (N : ℝ))) :
    ProbeLWRConvergence v v vMax ρ₀ a b L M α
      (fun N ↦ atomizationPts ρ₀ a b L N (α N)) :=
  tendsto_probe_eulerianDensity_lwr_of_ext hv hv1 (fun _ _ ↦ rfl) hab hL hM hV₀ hρ_nn hρ_bd
    hρ_supp hρ_int hρ_mass hρ_tv hn hα_pos hα_sum h_littleO

/-- Full-sequence LWR convergence under the logarithmic growth bound
`max_i α_i^N ≤ C N (log N)⁻¹`. -/
theorem tendsto_probe_eulerianDensity_lwr_of_log_bound
    {v : ℝ → ℝ} {vMax : ℝ} (hv : IsVelocityAdmissible v vMax) (hv1 : ContDiff ℝ 1 v)
    {ρ₀ : ℝ → ℝ} {a b L M V₀ : ℝ} (hab : a ≤ b) (hL : 0 < L) (hM : 0 < M) (hV₀ : 0 ≤ V₀)
    (hρ_nn : ∀ z, 0 ≤ ρ₀ z) (hρ_bd : ∀ᵐ z ∂volume, ρ₀ z ≤ M)
    (hρ_supp : ∀ z ∉ Set.Icc a b, ρ₀ z = 0) (hρ_int : Integrable ρ₀ volume)
    (hρ_mass : ∫ z in a..b, ρ₀ z = L) (hρ_tv : eVariationOn ρ₀ Set.univ ≤ ENNReal.ofReal V₀)
    {n : ℕ → ℕ} {α : ∀ N, Fin (n N) → ℝ}
    (hn : ∀ N ≥ 1, 0 < n N) (hα_pos : ∀ N ≥ 1, ∀ i, 0 < α N i)
    (hα_sum : ∀ N ≥ 1, ∑ i, α N i = (N : ℝ))
    (hlog : ∃ C > 0, ∀ᶠ N in atTop, maxAlpha (α N) ≤ C * (N : ℝ) * (Real.log (N : ℝ))⁻¹) :
    ProbeLWRConvergence v v vMax ρ₀ a b L M α
      (fun N ↦ atomizationPts ρ₀ a b L N (α N)) := by
  have hnn : ∀ᶠ N in atTop, 0 ≤ maxAlpha (α N) :=
    eventually_atTop.mpr ⟨1, fun N hN ↦ maxAlpha_nonneg fun i ↦ (hα_pos N hN i).le⟩
  exact tendsto_probe_eulerianDensity_lwr_of_contDiff hv hv1 hab hL hM hV₀ hρ_nn hρ_bd hρ_supp
    hρ_int hρ_mass hρ_tv hn hα_pos hα_sum (remark_log_bound_implies_sublinear hnn hlog)

end LWRConvergence

/-! ### Section 6: Experiment Parameters, Greenshields Velocity, Initial Profiles, and Witness -/

section NumericalExperimentProfiles

/-- Maximum traffic speed `v_max = 120` km/h used in the paper's numerical experiments. -/
@[expose]
def paperVMax : ℝ := 120

/-- Maximum traffic density `ρ_max = 200` cars/km used in the paper's numerical experiments. -/
@[expose]
def paperRhoMax : ℝ := 200

/-- Piecewise Greenshields velocity `v(ρ) = vMax * max (1 - ρ / ρMax) 0`. -/
@[expose]
def greenshieldsVelocity (vMax ρMax ρ : ℝ) : ℝ :=
  vMax * max (1 - ρ / ρMax) 0

/-- Definitional formula for `greenshieldsVelocity`. -/
theorem greenshieldsVelocity_def (vMax ρMax ρ : ℝ) :
    greenshieldsVelocity vMax ρMax ρ = vMax * max (1 - ρ / ρMax) 0 := rfl

@[simp, grind =]
theorem greenshieldsVelocity_apply (vMax ρMax ρ : ℝ) :
    greenshieldsVelocity vMax ρMax ρ = vMax * max (1 - ρ / ρMax) 0 := rfl

/-- Smooth affine Greenshields velocity `v(ρ) = vMax * (1 - ρ / ρMax)`, globally `C¹(ℝ)`. -/
@[expose]
def greenshieldsVelocitySmooth (vMax ρMax ρ : ℝ) : ℝ :=
  vMax * (1 - ρ / ρMax)

/-- Definitional formula for `greenshieldsVelocitySmooth`. -/
theorem greenshieldsVelocitySmooth_def (vMax ρMax ρ : ℝ) :
    greenshieldsVelocitySmooth vMax ρMax ρ = vMax * (1 - ρ / ρMax) := rfl

@[simp, grind =]
theorem greenshieldsVelocitySmooth_apply (vMax ρMax ρ : ℝ) :
    greenshieldsVelocitySmooth vMax ρMax ρ = vMax * (1 - ρ / ρMax) := rfl

/-- Agreement of `greenshieldsVelocity` and `greenshieldsVelocitySmooth` on `[0, ρMax]`. -/
theorem greenshieldsVelocity_eq_on_Icc {vMax ρMax : ℝ} (hρ : 0 < ρMax) :
    Set.EqOn (greenshieldsVelocity vMax ρMax) (greenshieldsVelocitySmooth vMax ρMax)
      (Set.Icc 0 ρMax) := by
  intro ρ hmem
  have hle : ρ / ρMax ≤ 1 := (div_le_one hρ).mpr hmem.2
  rw [greenshieldsVelocity_apply, greenshieldsVelocitySmooth_apply,
    max_eq_left (sub_nonneg.mpr hle)]

/-- `greenshieldsVelocitySmooth` satisfies `IsVelocityAdmissible` (and global `C^1(ℝ)` regularity)
whenever `0 ≤ vMax` and `0 < ρMax`. -/
theorem isVelocityAdmissible_greenshieldsVelocitySmooth {vMax ρMax : ℝ}
    (hv : 0 ≤ vMax) (hρ : 0 < ρMax) :
    IsVelocityAdmissible (greenshieldsVelocitySmooth vMax ρMax) vMax ∧
      ContDiff ℝ 1 (greenshieldsVelocitySmooth vMax ρMax) := by
  have hcd : ContDiff ℝ 1 (greenshieldsVelocitySmooth vMax ρMax) := by
    change ContDiff ℝ 1 fun ρ ↦ vMax * (1 - ρ / ρMax)
    exact contDiff_const.mul (contDiff_const.sub (contDiff_id.div_const ρMax))
  refine ⟨⟨hcd.contDiffOn, ?_, by simp⟩, hcd⟩
  intro a _ b _ hab
  have h1 : a / ρMax ≤ b / ρMax := div_le_div_of_nonneg_right hab hρ.le
  simp only [greenshieldsVelocitySmooth_apply]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h1 1) hv

/-- Negative regularity witness: for `vMax ≠ 0` and `0 < ρMax`, the piecewise cutoff
`greenshieldsVelocity` fails to be differentiable at `ρ = ρMax`. -/
theorem not_differentiableAt_greenshieldsVelocity_rhoMax {vMax ρMax : ℝ}
    (hv : vMax ≠ 0) (hρ : 0 < ρMax) :
    ¬ DifferentiableAt ℝ (greenshieldsVelocity vMax ρMax) ρMax := by
  intro hdiff
  have hL := hdiff.hasDerivAt
  let L := deriv (greenshieldsVelocity vMax ρMax) ρMax
  have hright : HasDerivWithinAt (greenshieldsVelocity vMax ρMax) 0 (Set.Ici ρMax) ρMax := by
    refine (hasDerivWithinAt_const ρMax (Set.Ici ρMax) 0).congr ?_ ?_
    · intro x hx
      rw [greenshieldsVelocity_apply, max_eq_right (sub_nonpos.mpr ((one_le_div hρ).mpr hx)),
        mul_zero]
    · simp [greenshieldsVelocity_apply, hρ.ne']
  have hleft : HasDerivWithinAt (greenshieldsVelocity vMax ρMax) (-vMax / ρMax)
      (Set.Iic ρMax) ρMax := by
    have hsm : HasDerivAt (greenshieldsVelocitySmooth vMax ρMax) (-vMax / ρMax) ρMax := by
      have hid := hasDerivAt_id' ρMax
      have hsub := (hasDerivAt_const ρMax (1 : ℝ)).sub (hid.div_const ρMax)
      have hmul : HasDerivAt (greenshieldsVelocitySmooth vMax ρMax) (vMax * (0 - 1 / ρMax)) ρMax :=
        hsub.const_mul vMax
      exact hmul.congr_deriv (by ring)
    refine hsm.hasDerivWithinAt.congr ?_ ?_
    · intro x hx
      have hle : x / ρMax ≤ 1 := (div_le_one hρ).mpr hx
      rw [greenshieldsVelocity_apply, greenshieldsVelocitySmooth_apply,
        max_eq_left (sub_nonneg.mpr hle)]
    · rw [greenshieldsVelocity_apply, greenshieldsVelocitySmooth_apply, div_self hρ.ne', sub_self,
        max_self]
  have hR_eq : 0 = L := by
    have h := DFunLike.congr_fun
      ((uniqueDiffWithinAt_Ici ρMax).eq hright hL.hasDerivWithinAt) 1
    simpa using h
  have hL_eq : -vMax / ρMax = L := by
    have h := DFunLike.congr_fun
      ((uniqueDiffWithinAt_Iic ρMax).eq hleft hL.hasDerivWithinAt) 1
    simpa using h
  have hzero : -vMax / ρMax = 0 := hL_eq.trans hR_eq.symm
  rcases div_eq_zero_iff.mp hzero with h1 | h2
  · exact hv (neg_eq_zero.mp h1)
  · exact hρ.ne' h2

/-- Stop-and-go initial density profile `0.6 ρ_max + 0.3 ρ_max sin(2π k x)` supported on
`[0, 1]`. -/
@[expose]
def stopAndGoInitDensity (ρMax : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) 1 then
    (0.6 : ℝ) * ρMax + 0.3 * ρMax * Real.sin (2 * Real.pi * (k : ℝ) * x)
  else 0

/-- Definitional formula for `stopAndGoInitDensity`. -/
theorem stopAndGoInitDensity_def (ρMax : ℝ) (k : ℕ) (x : ℝ) :
    stopAndGoInitDensity ρMax k x =
      if x ∈ Set.Icc (0 : ℝ) 1 then
        (0.6 : ℝ) * ρMax + 0.3 * ρMax * Real.sin (2 * Real.pi * (k : ℝ) * x)
      else 0 := rfl

/-- Support containment of `stopAndGoInitDensity` inside `[0, 1]`. -/
theorem stopAndGoInitDensity_eq_zero_of_notMem_Icc (ρMax : ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    stopAndGoInitDensity ρMax k x = 0 := by
  rw [stopAndGoInitDensity_def, ite_eq_right hx]

/-- Pointwise density bounds `0.3 * ρMax ≤ stopAndGoInitDensity ρMax k x ≤ 0.9 * ρMax` on
`[0, 1]`, and `0 ≤ stopAndGoInitDensity ρMax k x ≤ 0.9 * ρMax` globally on `ℝ`. -/
theorem stopAndGoInitDensity_bounds {ρMax : ℝ} (hρ : 0 ≤ ρMax) (k : ℕ) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      0.3 * ρMax ≤ stopAndGoInitDensity ρMax k x ∧
        stopAndGoInitDensity ρMax k x ≤ 0.9 * ρMax) ∧
    (∀ x : ℝ, 0 ≤ stopAndGoInitDensity ρMax k x ∧
      stopAndGoInitDensity ρMax k x ≤ 0.9 * ρMax) := by
  have hin : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0.3 * ρMax ≤ stopAndGoInitDensity ρMax k x ∧
        stopAndGoInitDensity ρMax k x ≤ 0.9 * ρMax := fun x hx ↦ by
    rw [stopAndGoInitDensity_def, ite_eq_left hx]
    have hsin := Real.sin_mem_Icc (2 * Real.pi * (k : ℝ) * x)
    constructor <;> nlinarith [hsin.1, hsin.2]
  refine ⟨hin, fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact ⟨(by linarith [(hin x hx).1] : 0 ≤ stopAndGoInitDensity ρMax k x), (hin x hx).2⟩
  · rw [stopAndGoInitDensity_eq_zero_of_notMem_Icc ρMax k hx]
    exact ⟨le_rfl, by linarith⟩

/-- Lebesgue integrability of `stopAndGoInitDensity`. -/
theorem integrable_stopAndGoInitDensity (ρMax : ℝ) (k : ℕ) :
    Integrable (stopAndGoInitDensity ρMax k) volume := by
  let g : ℝ → ℝ := fun x ↦ (0.6 : ℝ) * ρMax + 0.3 * ρMax * Real.sin (2 * Real.pi * (k : ℝ) * x)
  have hg_cont : Continuous g :=
    continuous_const.add (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))
  have heq : stopAndGoInitDensity ρMax k = (Set.Icc (0 : ℝ) 1).indicator g := by
    ext x
    simp [stopAndGoInitDensity_def, g, Set.indicator_apply]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact hg_cont.continuousOn.integrableOn_Icc

/-- Exact total mass `∫ x in 0..1, stopAndGoInitDensity ρMax k x = 0.6 * ρMax`. -/
theorem integral_stopAndGoInitDensity (ρMax : ℝ) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, stopAndGoInitDensity ρMax k x = 0.6 * ρMax := by
  let g : ℝ → ℝ := fun x ↦ (0.6 : ℝ) * ρMax + 0.3 * ρMax * Real.sin (2 * Real.pi * (k : ℝ) * x)
  have hcongr : ∫ x in (0 : ℝ)..1, stopAndGoInitDensity ρMax k x = ∫ x in (0 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [stopAndGoInitDensity_def, ite_eq_left ⟨hx.1.le, hx.2⟩]
  rw [hcongr]
  have hsin_int : ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * x) = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · let c : ℝ := 2 * Real.pi * (k : ℝ)
      have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Nat.cast_pos.mpr hk).ne'
      let F : ℝ → ℝ := fun x ↦ -Real.cos (c * x) / c
      have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (c * x)) x := fun x _ ↦ by
        have hlin : HasDerivAt (fun y ↦ c * y) c x := by
          simpa only [mul_one] using (hasDerivAt_id' x).const_mul c
        have hcos := (Real.hasDerivAt_cos (c * x)).comp x hlin
        have hneg := hcos.neg.div_const c
        refine hneg.congr_deriv ?_
        field_simp [hc]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hcos1 : Real.cos c = 1 := by
        rw [show c = (k : ℝ) * (2 * Real.pi) by dsimp [c]; ring]
        exact Real.cos_nat_mul_two_pi k
      dsimp only [F]
      rw [mul_one, mul_zero, Real.cos_zero, hcos1, sub_self]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (0.6 : ℝ) * ρMax) volume 0 1 :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (fun x ↦ 0.3 * ρMax * Real.sin (2 * Real.pi * (k : ℝ) * x))
      volume 0 1 :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  change ∫ x in (0 : ℝ)..1, ((0.6 : ℝ) * ρMax + 0.3 * ρMax * Real.sin (2 * Real.pi * (k : ℝ) * x)) =
    0.6 * ρMax
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, hsin_int]
  ring

private theorem eVariationOn_ite_Icc_le_of_lipschitz {g : ℝ → ℝ} {B K : ℝ}
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hg_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ B)
    (hg_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g x - g y| ≤ K * |x - y|) :
    eVariationOn (fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then g x else 0) Set.univ ≤
      ENNReal.ofReal (2 * B + K) := by
  let f : ℝ → ℝ := fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then g x else 0
  have hf_in : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → f x = g x := fun hx ↦ ite_eq_left hx
  have hf_out : ∀ {x : ℝ}, x ∉ Set.Icc (0 : ℝ) 1 → f x = 0 := fun hx ↦ ite_eq_right hx
  refine iSup_le ?_
  rintro ⟨m, u, hu, _⟩
  have hind : ∀ j : ℕ, ∑ i ∈ Finset.range j, edist (f (u (i + 1))) (f (u i)) ≤
      ENNReal.ofReal (if u j < 0 then 0 else if u j ≤ 1 then B + K * u j else 2 * B + K) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hle := hu (Nat.le_succ j)
      rw [Finset.sum_range_succ]
      rcases lt_or_ge (u (j + 1)) 0 with ha | ha <;> rcases lt_or_ge (u j) 0 with hb | hb
      · simp only [ha, hb, ↓reduceIte] at ih ⊢
        rw [hf_out fun h ↦ ha.not_ge h.1, hf_out fun h ↦ hb.not_ge h.1, edist_self, add_zero]
        exact ih
      · exfalso; linarith
      · simp only [ha.not_gt, hb, ↓reduceIte] at ih ⊢
        rcases le_or_gt (u (j + 1)) 1 with ha1 | ha1
        · simp only [ha1, ↓reduceIte]
          have hmem : u (j + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, ha1⟩
          have hed : edist (f (u (j + 1))) (f (u j)) ≤ ENNReal.ofReal (B + K * u (j + 1)) := by
            rw [hf_out fun h ↦ hb.not_ge h.1, edist_dist, Real.dist_eq, sub_zero, hf_in hmem]
            exact ENNReal.ofReal_le_ofReal ((hg_bd _ hmem).trans
              (le_add_of_nonneg_right (mul_nonneg hK ha)))
          exact (add_le_add ih hed).trans (by simp)
        · simp only [ha1.not_ge, ↓reduceIte]
          rw [hf_out fun h ↦ ha1.not_ge h.2, hf_out fun h ↦ hb.not_ge h.1, edist_self, add_zero]
          exact ih.trans (ENNReal.ofReal_le_ofReal (by positivity))
      · simp only [ha.not_gt, hb.not_gt, ↓reduceIte] at ih ⊢
        rcases le_or_gt (u (j + 1)) 1 with ha1 | ha1 <;> rcases le_or_gt (u j) 1 with hb1 | hb1
        · simp only [ha1, hb1, ↓reduceIte] at ih ⊢
          have hmem1 : u (j + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, ha1⟩
          have hmem0 : u j ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, hb1⟩
          have hed : edist (f (u (j + 1))) (f (u j)) ≤
              ENNReal.ofReal (K * (u (j + 1) - u j)) := by
            rw [edist_dist, Real.dist_eq, hf_in hmem1, hf_in hmem0]
            have hstep := hg_lip _ hmem1 _ hmem0
            rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hstep
            exact ENNReal.ofReal_le_ofReal hstep
          calc _ ≤ ENNReal.ofReal (B + K * u j) + ENNReal.ofReal (K * (u (j + 1) - u j)) :=
                add_le_add ih hed
            _ = ENNReal.ofReal ((B + K * u j) + K * (u (j + 1) - u j)) :=
                (ENNReal.ofReal_add (by positivity) (mul_nonneg hK (sub_nonneg.mpr hle))).symm
            _ = ENNReal.ofReal (B + K * u (j + 1)) := by ring_nf
        · exfalso; linarith
        · simp only [ha1.not_ge, hb1, ↓reduceIte] at ih ⊢
          have hmem0 : u j ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, hb1⟩
          have hed : edist (f (u (j + 1))) (f (u j)) ≤ ENNReal.ofReal B := by
            rw [hf_out fun h ↦ ha1.not_ge h.2, edist_dist, Real.dist_eq, zero_sub, abs_neg,
              hf_in hmem0]
            exact ENNReal.ofReal_le_ofReal (hg_bd _ hmem0)
          calc _ ≤ ENNReal.ofReal (B + K * u j) + ENNReal.ofReal B := add_le_add ih hed
            _ = ENNReal.ofReal ((B + K * u j) + B) :=
                (ENNReal.ofReal_add (by positivity) hB).symm
            _ ≤ ENNReal.ofReal (2 * B + K) := ENNReal.ofReal_le_ofReal (by
                nlinarith [hb1, hK])
        · simp only [ha1.not_ge, hb1.not_ge, ↓reduceIte] at ih ⊢
          rw [hf_out fun h ↦ ha1.not_ge h.2, hf_out fun h ↦ hb1.not_ge h.2, edist_self, add_zero]
          exact ih
  refine (hind m).trans ?_
  split_ifs with h1 h2
  · exact ENNReal.ofReal_le_ofReal (by positivity)
  · exact ENNReal.ofReal_le_ofReal (by nlinarith [h2, hK, hB])
  · exact le_rfl

/-- Explicit bounded total variation of `stopAndGoInitDensity` on `ℝ`. -/
theorem eVariationOn_stopAndGoInitDensity_le {ρMax : ℝ} (hρ : 0 ≤ ρMax) (k : ℕ) :
    eVariationOn (stopAndGoInitDensity ρMax k) Set.univ ≤
      ENNReal.ofReal ((1.8 + 0.6 * Real.pi * (k : ℝ)) * ρMax) := by
  let g : ℝ → ℝ := fun x ↦ (0.6 : ℝ) * ρMax + 0.3 * ρMax * Real.sin (2 * Real.pi * (k : ℝ) * x)
  have hg_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ 0.9 * ρMax := fun x _ ↦ by
    have hsin := Real.sin_mem_Icc (2 * Real.pi * (k : ℝ) * x)
    dsimp only [g]
    rw [abs_le]
    constructor <;> nlinarith [hsin.1, hsin.2]
  have hg_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |g x - g y| ≤ (0.6 * Real.pi * (k : ℝ) * ρMax) * |x - y| := fun x _ y _ ↦ by
    let c : ℝ := 2 * Real.pi * (k : ℝ)
    have hderiv : ∀ z : ℝ,
        HasDerivAt g (0.3 * ρMax * (Real.cos (c * z) * c)) z := fun z ↦ by
      have hlin : HasDerivAt (fun t ↦ c * t) c z := by
        simpa only [mul_one] using (hasDerivAt_id' z).const_mul c
      have hsin : HasDerivAt (fun t ↦ Real.sin (c * t)) (Real.cos (c * z) * c) z :=
        (Real.hasDerivAt_sin (c * z)).comp z hlin
      exact (hsin.const_mul (0.3 * ρMax)).const_add ((0.6 : ℝ) * ρMax)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hderiv z).differentiableAt)
      (fun z _ ↦ by
        rw [(hderiv z).deriv, Real.norm_eq_abs,
          show 0.3 * ρMax * (Real.cos (c * z) * c) = (0.3 * ρMax * c) * Real.cos (c * z) by ring,
          abs_mul, abs_of_nonneg (mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (Nat.cast_nonneg k)))]
        have hcos : |Real.cos (c * z)| ≤ 1 := Real.abs_cos_le_one _
        calc 0.3 * ρMax * c * |Real.cos (c * z)|
            ≤ 0.3 * ρMax * c * 1 := mul_le_mul_of_nonneg_left hcos (by positivity)
          _ = 0.6 * Real.pi * (k : ℝ) * ρMax := by dsimp [c]; ring)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using hmvt
  have heq : stopAndGoInitDensity ρMax k =
      fun x ↦ if x ∈ Set.Icc (0 : ℝ) 1 then g x else 0 := by
    ext x; rfl
  rw [heq]
  have hle := eVariationOn_ite_Icc_le_of_lipschitz (by linarith) (by positivity) hg_bd hg_lip
  exact hle.trans_eq (congrArg ENNReal.ofReal (by ring))

/-- Piecewise-constant shock initial density profile from Section 6:
`0.4 * ρMax` on `[0, 0.5)`, `0.9 * ρMax` on `[0.5, 1]`, and `0` elsewhere. -/
@[expose]
def shockInitDensity (ρMax x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) (1 / 2) then 0.4 * ρMax
  else if x ∈ Set.Icc (1 / 2 : ℝ) 1 then 0.9 * ρMax
  else 0

/-- Definitional formula for `shockInitDensity`. -/
theorem shockInitDensity_def (ρMax x : ℝ) :
    shockInitDensity ρMax x =
      if x ∈ Set.Ico (0 : ℝ) (1 / 2) then 0.4 * ρMax
      else if x ∈ Set.Icc (1 / 2 : ℝ) 1 then 0.9 * ρMax
      else 0 := rfl

/-- Support containment of `shockInitDensity` inside `[0, 1]`. -/
theorem shockInitDensity_eq_zero_of_notMem_Icc (ρMax : ℝ) {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    shockInitDensity ρMax x = 0 := by
  rw [shockInitDensity_def]
  split_ifs with h1 h2
  · exfalso; exact hx ⟨h1.1, h1.2.le.trans (by norm_num)⟩
  · exfalso; exact hx ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans h2.1, h2.2⟩
  · rfl

/-- Pointwise bounds `0 ≤ shockInitDensity ρMax x ≤ 0.9 * ρMax` for `0 ≤ ρMax`. -/
theorem shockInitDensity_bounds {ρMax : ℝ} (hρ : 0 ≤ ρMax) (x : ℝ) :
    0 ≤ shockInitDensity ρMax x ∧ shockInitDensity ρMax x ≤ 0.9 * ρMax := by
  rw [shockInitDensity_def]
  split_ifs <;> constructor <;> linarith

/-- Lebesgue integrability of `shockInitDensity`. -/
theorem integrable_shockInitDensity (ρMax : ℝ) :
    Integrable (shockInitDensity ρMax) volume := by
  have heq : shockInitDensity ρMax =
      (Set.Ico (0 : ℝ) (1 / 2)).indicator (fun _ ↦ 0.4 * ρMax) +
        (Set.Icc (1 / 2 : ℝ) 1).indicator (fun _ ↦ 0.9 * ρMax) := by
    ext x
    rw [shockInitDensity_def, Pi.add_apply]
    by_cases h1 : x ∈ Set.Ico (0 : ℝ) (1 / 2)
    · have h2 : x ∉ Set.Icc (1 / 2 : ℝ) 1 := fun h ↦ h1.2.not_ge h.1
      rw [ite_eq_left h1, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, add_zero]
    · rw [ite_eq_right h1, Set.indicator_of_notMem h1, zero_add]
      by_cases h2 : x ∈ Set.Icc (1 / 2 : ℝ) 1
      · rw [ite_eq_left h2, Set.indicator_of_mem h2]
      · rw [ite_eq_right h2, Set.indicator_of_notMem h2]
  rw [heq]
  have hi1 : Integrable ((Set.Ico (0 : ℝ) (1 / 2)).indicator fun _ ↦ 0.4 * ρMax) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  have hi2 : Integrable ((Set.Icc (1 / 2 : ℝ) 1).indicator fun _ ↦ 0.9 * ρMax) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  exact hi1.add hi2

/-- Exact total mass `∫ x in 0..1, shockInitDensity ρMax x = 0.65 * ρMax`. -/
theorem integral_shockInitDensity (ρMax : ℝ) :
    ∫ x in (0 : ℝ)..1, shockInitDensity ρMax x = 0.65 * ρMax := by
  have hint : ∀ c d : ℝ, IntervalIntegrable (shockInitDensity ρMax) volume c d :=
    fun c d ↦ (integrable_shockInitDensity ρMax).intervalIntegrable
  have h1 : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), shockInitDensity ρMax x = 0.2 * ρMax := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Ico_eq_integral_Ioc]
    have hc : ∫ x in Set.Ico (0 : ℝ) (1 / 2), shockInitDensity ρMax x =
        ∫ _ in Set.Ico (0 : ℝ) (1 / 2), (0.4 * ρMax : ℝ) :=
      setIntegral_congr_fun measurableSet_Ico fun x hx ↦ by
        rw [shockInitDensity_def, ite_eq_left hx]
    rw [hc, setIntegral_const, Real.volume_real_Ico,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2 - 0), smul_eq_mul]
    ring
  have h2 : ∫ x in (1 / 2 : ℝ)..1, shockInitDensity ρMax x = 0.45 * ρMax := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hc : ∫ x in Set.Ioc (1 / 2 : ℝ) 1, shockInitDensity ρMax x =
        ∫ _ in Set.Ioc (1 / 2 : ℝ) 1, (0.9 * ρMax : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        have hnot : x ∉ Set.Ico (0 : ℝ) (1 / 2) := fun h ↦ hx.1.not_gt h.2
        rw [shockInitDensity_def, ite_eq_right hnot, ite_eq_left ⟨hx.1.le, hx.2⟩]
    rw [hc, setIntegral_const, Real.volume_real_Ioc,
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2), smul_eq_mul]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1), h1, h2]
  ring

/-- Exact bounded total variation `eVariationOn (shockInitDensity ρMax) Set.univ ≤
ENNReal.ofReal (1.8 * ρMax)` for `0 ≤ ρMax`. -/
theorem eVariationOn_shockInitDensity_le {ρMax : ℝ} (hρ : 0 ≤ ρMax) :
    eVariationOn (shockInitDensity ρMax) Set.univ ≤ ENNReal.ofReal (1.8 * ρMax) := by
  let f := shockInitDensity ρMax
  have h0 : ∀ x, x < 0 → f x = 0 := fun x hx ↦
    shockInitDensity_eq_zero_of_notMem_Icc ρMax fun h ↦ hx.not_ge h.1
  have h1 : ∀ x, 0 ≤ x → x < 1 / 2 → f x = 0.4 * ρMax := fun x hx0 hx1 ↦ by
    have hm : x ∈ Set.Ico (0 : ℝ) (1 / 2) := ⟨hx0, hx1⟩
    change shockInitDensity ρMax x = 0.4 * ρMax
    rw [shockInitDensity_def, ite_eq_left hm]
  have h2 : ∀ x, 1 / 2 ≤ x → x ≤ 1 → f x = 0.9 * ρMax := fun x hx1 hx2 ↦ by
    have hnot : x ∉ Set.Ico (0 : ℝ) (1 / 2) := fun h ↦ hx1.not_gt h.2
    have hm : x ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hx1, hx2⟩
    change shockInitDensity ρMax x = 0.9 * ρMax
    rw [shockInitDensity_def, ite_eq_right hnot, ite_eq_left hm]
  have h3 : ∀ x, 1 < x → f x = 0 := fun x hx ↦
    shockInitDensity_eq_zero_of_notMem_Icc ρMax fun h ↦ hx.not_ge h.2
  have hstep_ed : ∀ a b : ℝ, edist (f a) (f b) ≤ ENNReal.ofReal (0.9 * ρMax) := fun a b ↦ by
    rw [edist_dist, Real.dist_eq]
    have ha := shockInitDensity_bounds hρ a
    have hb := shockInitDensity_bounds hρ b
    exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩)
  refine iSup_le ?_
  rintro ⟨m, u, hu, _⟩
  have hind : ∀ j : ℕ, ∑ i ∈ Finset.range j, edist (f (u (i + 1))) (f (u i)) ≤
      ENNReal.ofReal (if u j < 0 then 0 else if u j < 1 / 2 then 0.4 * ρMax
        else if u j ≤ 1 then 0.9 * ρMax else 1.8 * ρMax) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hle := hu (Nat.le_succ j)
      rw [Finset.sum_range_succ]
      rcases lt_or_ge (u (j + 1)) 0 with ha | ha <;> rcases lt_or_ge (u j) 0 with hb | hb
      · simp only [ha, hb, ↓reduceIte] at ih ⊢
        rw [h0 _ ha, h0 _ hb, edist_self, add_zero]; exact ih
      · exfalso; linarith
      · simp only [ha.not_gt, hb, ↓reduceIte] at ih ⊢
        rw [h0 _ hb]
        split_ifs with ha1 ha2
        · have hed : edist (f (u (j + 1))) 0 ≤ ENNReal.ofReal (0.4 * ρMax) := by
            rw [h1 _ ha ha1, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
          exact (add_le_add ih hed).trans (by simp)
        · have hed : edist (f (u (j + 1))) 0 ≤ ENNReal.ofReal (0.9 * ρMax) := by
            rw [h2 _ (not_lt.mp ha1) ha2, edist_dist, Real.dist_eq, sub_zero,
              abs_of_nonneg (by positivity)]
          exact (add_le_add ih hed).trans (by simp)
        · rw [h3 _ (not_le.mp ha2), edist_self, add_zero]
          exact ih.trans (ENNReal.ofReal_le_ofReal (by positivity))
      · simp only [ha.not_gt, hb.not_gt, ↓reduceIte] at ih ⊢
        rcases lt_or_ge (u (j + 1)) (1 / 2) with ha1 | ha1 <;>
          rcases lt_or_ge (u j) (1 / 2) with hb1 | hb1
        · simp only [ha1, hb1, ↓reduceIte] at ih ⊢
          rw [h1 _ ha ha1, h1 _ hb hb1, edist_self, add_zero]; exact ih
        · exfalso; linarith
        · simp only [ha1.not_gt, hb1, ↓reduceIte] at ih ⊢
          split_ifs with ha2
          · have hed : edist (f (u (j + 1))) (f (u j)) ≤ ENNReal.ofReal (0.5 * ρMax) := by
              rw [h2 _ ha1 ha2, h1 _ hb hb1, edist_dist, Real.dist_eq]
              exact ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩)
            calc _ ≤ ENNReal.ofReal (0.4 * ρMax) + ENNReal.ofReal (0.5 * ρMax) :=
                  add_le_add ih hed
              _ = ENNReal.ofReal (0.9 * ρMax) := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
          · have hed : edist (f (u (j + 1))) (f (u j)) ≤ ENNReal.ofReal (0.4 * ρMax) := by
              rw [h3 _ (not_le.mp ha2), h1 _ hb hb1, edist_dist, Real.dist_eq, zero_sub, abs_neg,
                abs_of_nonneg (by positivity)]
            calc _ ≤ ENNReal.ofReal (0.4 * ρMax) + ENNReal.ofReal (0.4 * ρMax) :=
                  add_le_add ih hed
              _ ≤ ENNReal.ofReal (1.8 * ρMax) := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                  exact ENNReal.ofReal_le_ofReal (by linarith)
        · simp only [ha1.not_gt, hb1.not_gt, ↓reduceIte] at ih ⊢
          rcases le_or_gt (u (j + 1)) 1 with ha2 | ha2 <;>
            rcases le_or_gt (u j) 1 with hb2 | hb2
          · simp only [ha2, hb2, ↓reduceIte] at ih ⊢
            rw [h2 _ ha1 ha2, h2 _ hb1 hb2, edist_self, add_zero]; exact ih
          · exfalso; linarith
          · simp only [ha2.not_ge, hb2, ↓reduceIte] at ih ⊢
            calc _ ≤ ENNReal.ofReal (0.9 * ρMax) + ENNReal.ofReal (0.9 * ρMax) :=
                  add_le_add ih (hstep_ed _ _)
              _ = ENNReal.ofReal (1.8 * ρMax) := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
          · simp only [ha2.not_ge, hb2.not_ge, ↓reduceIte] at ih ⊢
            rw [h3 _ ha2, h3 _ hb2, edist_self, add_zero]; exact ih
  refine (hind m).trans ?_
  split_ifs <;> exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Active non-degenerate joint convergence witness on the Section 6 parameters (`vMax = 120`,
`ρMax = 200`, Greenshields velocity, shock initial profile on `[0, 1]` with mass `L = 130`,
stop-and-go density with `k = 3`, and unbounded growing probe allocations
`α_i^N = N / ⌊√N⌋ = O(N / log N)`): verifies velocity admissibility, agreement with piecewise
Greenshields on `[0, 200]`, logarithmic growth bound, existence and uniqueness of the LWR entropy
solution `ρ` with `0 ≤ ρ(t, z) ≤ 180 ≤ 200`, full `C([0, T]; L^1)`, `L^1`, `W_{130, 1}`, and
`L^1_loc` convergence, plus stop-and-go mass `120` and bounds `[60, 180]`. -/
theorem paper_convergence_nondegenerate_witness :
    let v := greenshieldsVelocitySmooth paperVMax paperRhoMax
    let ρShock := shockInitDensity paperRhoMax
    let ρStop := stopAndGoInitDensity paperRhoMax 3
    let n : ℕ → ℕ := fun N ↦ max (Nat.sqrt N) 1
    let α : ∀ N, Fin (n N) → ℝ := fun N _ ↦ (N : ℝ) / (n N : ℝ)
    let x₀ := fun N ↦ atomizationPts ρShock 0 1 130 N (α N)
    IsVelocityAdmissible v paperVMax ∧
      Set.EqOn (greenshieldsVelocity paperVMax paperRhoMax) v (Set.Icc 0 paperRhoMax) ∧
      (∀ N ≥ 1, ∀ i : Fin (n N), 1 ≤ α N i) ∧
      (∀ N ≥ 1, ∑ i : Fin (n N), α N i = (N : ℝ)) ∧
      (∀ N ≥ 2, maxAlpha (α N) ≤ 4 * (N : ℝ) * (Real.log (N : ℝ))⁻¹) ∧
      (∫ x in (0 : ℝ)..1, ρStop x = 120 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, 60 ≤ ρStop x ∧ ρStop x ≤ 180) ∧
      ProbeLWRConvergence v v paperVMax ρShock 0 1 130 180 α x₀ := by
  intro v ρShock ρStop n α x₀
  have hρMax_nn : 0 ≤ paperRhoMax := by norm_num [paperRhoMax]
  have hv_adm : IsVelocityAdmissible v paperVMax ∧ ContDiff ℝ 1 v :=
    isVelocityAdmissible_greenshieldsVelocitySmooth (by norm_num [paperVMax])
      (by norm_num [paperRhoMax])
  have hv_eq : Set.EqOn (greenshieldsVelocity paperVMax paperRhoMax) v (Set.Icc 0 paperRhoMax) :=
    greenshieldsVelocity_eq_on_Icc (vMax := paperVMax) (ρMax := paperRhoMax)
      (by norm_num [paperRhoMax])
  have hn_pos : ∀ N ≥ 1, 0 < n N := fun N _ ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hα_ge : ∀ N ≥ 1, ∀ i : Fin (n N), 1 ≤ α N i := fun N hN _ ↦ by
    have hsqrt_le : max (Nat.sqrt N) 1 ≤ N := max_le (Nat.sqrt_le_self N) hN
    have hn_r : (0 : ℝ) < (n N : ℝ) := Nat.cast_pos.mpr (hn_pos N hN)
    exact (one_le_div hn_r).mpr (Nat.cast_le.mpr hsqrt_le)
  have hα_pos : ∀ N ≥ 1, ∀ i : Fin (n N), 0 < α N i := fun N hN i ↦
    lt_of_lt_of_le zero_lt_one (hα_ge N hN i)
  have hα_sum : ∀ N ≥ 1, ∑ i : Fin (n N), α N i = (N : ℝ) := fun N hN ↦ by
    have hn_ne : (n N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hn_pos N hN)).ne'
    simp [α, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn_ne]
  have hmax_le : ∀ N ≥ 2, maxAlpha (α N) ≤ 4 * (N : ℝ) * (Real.log (N : ℝ))⁻¹ := fun N hN2 ↦ by
    have hN1 : 1 ≤ N := by omega
    have hsqrt_pos : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr hN1
    have hn_eq : n N = Nat.sqrt N := max_eq_left hsqrt_pos
    have hlog_bd : Real.log (N : ℝ) ≤ 4 * (n N : ℝ) := by
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hlog_rt : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hrt_pos]
      have hlog_N : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
        have hsq := Real.log_pow (Real.sqrt (N : ℝ)) 2
        rw [Real.sq_sqrt hN_pos.le, Nat.cast_ofNat] at hsq
        exact hsq
      have hrt_lt : Real.sqrt (N : ℝ) < (Nat.sqrt N : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        exact_mod_cast Nat.lt_succ_sqrt' N
      have hsqrt_ge1 : (1 : ℝ) ≤ (Nat.sqrt N : ℝ) := Nat.one_le_cast.mpr hsqrt_pos
      rw [hn_eq]
      linarith
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hmax_eq : maxAlpha (α N) = (N : ℝ) / (n N : ℝ) := by
      rw [maxAlpha_eq_sup' (hn_pos N hN1)]
      exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (α N) (Finset.mem_univ ⟨0, hn_pos N hN1⟩))
    have hn_r : (0 : ℝ) < (n N : ℝ) := Nat.cast_pos.mpr (hn_pos N hN1)
    rw [hmax_eq, div_le_iff₀ hn_r]
    calc (N : ℝ) ≤ ((N : ℝ) * (4 * (n N : ℝ))) / Real.log (N : ℝ) := by
          rw [le_div_iff₀ hlog_pos]
          exact mul_le_mul_of_nonneg_left hlog_bd (Nat.cast_nonneg N)
      _ = 4 * (N : ℝ) * (Real.log (N : ℝ))⁻¹ * (n N : ℝ) := by ring
  have hstop_mass : ∫ x in (0 : ℝ)..1, ρStop x = 120 := by
    rw [show ρStop = stopAndGoInitDensity paperRhoMax 3 from rfl,
      integral_stopAndGoInitDensity]; norm_num [paperRhoMax]
  have hstop_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 60 ≤ ρStop x ∧ ρStop x ≤ 180 := fun x hx ↦ by
    have h := (stopAndGoInitDensity_bounds hρMax_nn 3).1 x hx
    norm_num [paperRhoMax] at h
    exact h
  have hshock_mass : ∫ x in (0 : ℝ)..1, ρShock x = 130 := by
    rw [show ρShock = shockInitDensity paperRhoMax from rfl, integral_shockInitDensity]
    norm_num [paperRhoMax]
  have hconv : ProbeLWRConvergence v v paperVMax ρShock 0 1 130 180 α x₀ :=
    tendsto_probe_eulerianDensity_lwr_of_log_bound hv_adm.1 hv_adm.2 zero_le_one
      (by norm_num : (0 : ℝ) < 130) (by norm_num : (0 : ℝ) < 180)
      (by norm_num : (0 : ℝ) ≤ 360)
      (fun z ↦ (shockInitDensity_bounds hρMax_nn z).1)
      (Eventually.of_forall fun z ↦ by
        have h := (shockInitDensity_bounds hρMax_nn z).2
        norm_num [paperRhoMax] at h; exact h)
      (fun z hz ↦ shockInitDensity_eq_zero_of_notMem_Icc paperRhoMax hz)
      (integrable_shockInitDensity paperRhoMax) hshock_mass
      ((eVariationOn_shockInitDensity_le hρMax_nn).trans
        (ENNReal.ofReal_le_ofReal (by norm_num [paperRhoMax])))
      hn_pos hα_pos hα_sum ⟨4, by norm_num, eventually_atTop.mpr ⟨2, hmax_le⟩⟩
  exact ⟨hv_adm.1, hv_eq, hα_ge, hα_sum, hmax_le, ⟨hstop_mass, hstop_bd⟩, hconv⟩

end NumericalExperimentProfiles

end Papers.arxiv_2602_11336
