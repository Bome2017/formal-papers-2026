module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144,
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.PlanGeometry
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Core Tractable Scalar Dual and Optimality for Forward Tangent-Centered Sinkhorn DRO

Proves the normalized self-potential gauge, coupling-budget reformulation, zero-budget recovery,
Lagrangian weak duality, derivative of the scalar dual with respect to the Lagrange
multiplier, strong duality at a positive minimizer
(`thm:dual`), and uniqueness of the worst-case coupling and marginal for `arXiv:2610.30144`.

## Main declarations

* `Papers.arxiv_2610_30144.normSelfPotential` and `Papers.arxiv_2610_30144.centeredCost`:
  normalized self-potential $\bar{\nu}_{\gamma, p}$ with $p^{\mathsf T} \bar{\nu}_{\gamma, p} =
  T_\gamma(p, p)$ and centered cost $\bar{C}_{ji} = C_{ji} - \bar{\nu}_{\gamma, p, j}$.
* `Papers.arxiv_2610_30144.tcDivergence_le_iff_exists_coupling`: coupling-budget equivalence.
* `Papers.arxiv_2610_30144.droPrimalRisk_zero`: exact nominal recovery $\Phi_{0,
  \gamma}^{\mathrm{TC}}(\ell) = p^{\mathsf T} \ell$ at $\rho = 0$.
* `Papers.arxiv_2610_30144.droPrimalRisk_le_droDualObjective`: weak duality bound.
* `Papers.arxiv_2610_30144.hasDerivAt_droDualObjective`: $\lambda$-derivative of $\Psi(\ell,
  \lambda)$.
* `Papers.arxiv_2610_30144.strongDuality_of_isMinOn`,
  `Papers.arxiv_2610_30144.droWorstPlan_unique`, and
  `Papers.arxiv_2610_30144.droWorstMarginal_unique`: scalar strong duality at an interior dual
  minimizer and uniqueness of the worst-case coupling and marginal (`thm:dual`).

## Source correspondence

* `main.tex`.
* `appendix.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_30144

section NormalizedGaugeAndBudget

variable {m : ℕ}

/-- Normalized self-potential $\bar{\nu}_{\gamma, p}$ shifted by a constant so that
$p^{\mathsf T} \bar{\nu}_{\gamma, p} = T_\gamma(p, p)$ (`main.tex:197-198`). -/
noncomputable def normSelfPotential (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (j : Fin m) : ℝ :=
  semiDualPotential C γ p p j + (eotValue C γ p p - vecDot (semiDualPotential C γ p p) p)

lemma normSelfPotential_apply (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (j : Fin m) :
    normSelfPotential C γ p j =
      semiDualPotential C γ p p j + (eotValue C γ p p - vecDot (semiDualPotential C γ p p) p) :=
  (rfl)

/-- Centered cost matrix $\bar{C}_{ji} = C_{ji} - \bar{\nu}_{\gamma, p, j}$ (`main.tex:199`). -/
noncomputable def centeredCost (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j i ↦ C j i - normSelfPotential C γ p j

lemma centeredCost_apply (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (j i : Fin m) :
    centeredCost C γ p j i = C j i - normSelfPotential C γ p j :=
  (rfl)

/-- Under the normalized gauge, $p^{\mathsf T} \bar{\nu}_{\gamma, p} = T_\gamma(p, p)$. -/
theorem vecDot_normSelfPotential {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    vecDot (normSelfPotential C γ p) p = eotValue C γ p p := by
  simp only [vecDot_def, normSelfPotential_apply, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, (mem_simplex_iff.1 hp).2, mul_one]
  ring

/-- Normalizing the self-potential gauge preserves $D_\gamma^{\mathrm{TC}}(q \Vert p)$ on
$\Delta_m$. -/
theorem tcDivergence_normSelfPotential {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    tcDivergence C γ (normSelfPotential C γ p) q p =
      tcDivergence C γ (semiDualPotential C γ p p) q p :=
  tcDivergence_add_const C γ (semiDualPotential C γ p p) _ hq hp

/-- Under the normalized gauge, $D_\gamma^{\mathrm{TC}}(q \Vert p) = T_\gamma(q, p) -
\bar{\nu}_{\gamma, p}^{\mathsf T} q$. -/
theorem tcDivergence_normSelfPotential_eq_sub {q p : Fin m → ℝ}
    (hp : p ∈ simplex m) (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    tcDivergence C γ (normSelfPotential C γ p) q p =
      eotValue C γ q p - vecDot (normSelfPotential C γ p) q := by
  rw [tcDivergence_def, vecDot_sub_right, vecDot_normSelfPotential hp C γ]
  ring

/-- Centered-cost entropic objective shifts by $-\bar{\nu}_{\gamma, p}^{\mathsf T} q$ for any
coupling with row marginals $q$. -/
theorem eotObjective_centeredCost {q p : Fin m → ℝ}
    (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hPr : ∀ j, ∑ i, P j i = q j) :
    eotObjective (centeredCost C γ p) γ P =
      eotObjective C γ P - vecDot (normSelfPotential C γ p) q := by
  simp only [eotObjective_def, centeredCost_apply, vecDot_def, sub_mul]
  have hrow (j : Fin m) :
      (∑ i, (C j i * P j i - normSelfPotential C γ p j * P j i +
        γ * (P j i * Real.log (P j i) - P j i))) =
      (∑ i, (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i))) -
        normSelfPotential C γ p j * q j := by
    simp only [sub_add_eq_add_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hPr j]
  rw [Finset.sum_congr rfl fun j _ ↦ hrow j, Finset.sum_sub_distrib]

/-- The nominal self-plan $\Pi_\gamma^{p, p}$ has zero centered-cost budget (`main.tex:200`,
`appendix.tex:172`). -/
theorem eotObjective_centeredCost_optimalPlan_self {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    eotObjective (centeredCost C γ p) γ (optimalPlan C γ p p) = 0 := by
  obtain ⟨_, hPm⟩ := Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hp hp C γ)
  obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  rw [eotObjective_centeredCost C γ hPr, ← eotValue_eq_eotObjective_optimalPlan hp hp C γ,
    vecDot_normSelfPotential hp C γ, sub_self]

/-- Coupling-budget equivalence: for $q, p \in \Delta_m$,
$D_\gamma^{\mathrm{TC}}(q \Vert p) \le \rho$ holds if and only if there exists $\Pi \in \Gamma(q,
p)$ with $\langle \bar{C}, \Pi \rangle + \gamma \sum_{j, i} \Pi_{ji} (\log \Pi_{ji} - 1) \le
\rho$. -/
theorem tcDivergence_le_iff_exists_coupling {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) (γ ρ : ℝ) :
    tcDivergence C γ (normSelfPotential C γ p) q p ≤ ρ ↔
      ∃ P ∈ Matrix.transportPolytope q p, eotObjective (centeredCost C γ p) γ P ≤ ρ := by
  rw [tcDivergence_normSelfPotential_eq_sub hp C γ]
  constructor
  · intro hle
    refine ⟨optimalPlan C γ q p, optimalPlan_mem_transportPolytope hq hp C γ, ?_⟩
    obtain ⟨_, hPm⟩ := Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq hp C γ)
    obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
    rw [eotObjective_centeredCost C γ hPr, ← eotValue_eq_eotObjective_optimalPlan hq hp C γ]
    exact hle
  · rintro ⟨P, hP, hbud⟩
    obtain ⟨_, hPm⟩ := Matrix.mem_transportPolytope.1 hP
    obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
    rw [eotObjective_centeredCost C γ hPr] at hbud
    have hmin : eotObjective C γ (optimalPlan C γ q p) ≤ eotObjective C γ P :=
      optimalPlan_isMinOn hq hp C γ hP
    rw [← eotValue_eq_eotObjective_optimalPlan hq hp C γ] at hmin
    linarith

/-- Exact nominal recovery at zero budget (`main.tex:225-226`):
$\Phi_{0, \gamma}^{\mathrm{TC}}(\ell) = p^{\mathsf T} \ell$ for every $\gamma > 0$. -/
theorem droPrimalRisk_zero {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) (L : Fin m → ℝ) :
    droPrimalRisk C γ (semiDualPotential C γ p p) p 0 L = vecDot p L := by
  rw [droPrimalRisk_def, (tcAmbiguitySet_zero_and_subset_klBall hp C hγ (ρ := 0)).1,
    Set.image_singleton, csSup_singleton]

/-- Zero-budget recovery under the normalized self-potential gauge. -/
theorem droPrimalRisk_zero_normSelfPotential {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) (L : Fin m → ℝ) :
    droPrimalRisk C γ (normSelfPotential C γ p) p 0 L = vecDot p L := by
  have hset : tcAmbiguitySet C γ (normSelfPotential C γ p) p 0 =
      tcAmbiguitySet C γ (semiDualPotential C γ p p) p 0 := by
    ext q
    simp only [mem_tcAmbiguitySet_iff]
    exact ⟨fun ⟨hq, hle⟩ ↦ ⟨hq, (tcDivergence_normSelfPotential hq
      (interiorSimplex_subset_simplex m hp) C γ) ▸ hle⟩,
      fun ⟨hq, hle⟩ ↦ ⟨hq, (tcDivergence_normSelfPotential hq
        (interiorSimplex_subset_simplex m hp) C γ).symm ▸ hle⟩⟩
  rw [droPrimalRisk_def, hset, ← droPrimalRisk_def, droPrimalRisk_zero hp C hγ L]

end NormalizedGaugeAndBudget

section LagrangianWeakDuality

variable {m : ℕ}

/-- Lagrangian dual objective before eliminating column multipliers $\beta \in \mathbb{R}^m$. -/
noncomputable def droDualBetaObjective (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) (lam : ℝ) (beta : Fin m → ℝ) : ℝ :=
  lam * ρ + vecDot p beta +
    lam * γ * ∑ j, ∑ i, Real.exp ((L j - beta i - lam * Cbar j i) / (lam * γ))

lemma droDualBetaObjective_def (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (ρ : ℝ) (L : Fin m → ℝ) (lam : ℝ) (beta : Fin m → ℝ) :
    droDualBetaObjective Cbar γ p ρ L lam beta =
      lam * ρ + vecDot p beta +
        lam * γ * ∑ j, ∑ i, Real.exp ((L j - beta i - lam * Cbar j i) / (lam * γ)) :=
  (rfl)

/-- Scalar Fenchel–Young bound for the negative entropy perspective (`appendix.tex:161-163`). -/
lemma scalar_fenchel_exp_le {a t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    a * x - t * (x * Real.log x - x) ≤ t * Real.exp (a / t) := by
  set y : ℝ := Real.exp (a / t)
  have hy : 0 < y := Real.exp_pos _
  have htan := mul_log_sub_tangent_le hx hy
  have hlogy : Real.log y = a / t := Real.log_exp _
  have hmul := mul_le_mul_of_nonneg_left htan ht.le
  have hlin : t * (y * Real.log y - y + Real.log y * (x - y)) = a * x - t * y := by
    rw [hlogy]
    field_simp [ht.ne']
    ring
  linarith

private lemma scalar_fenchel_exp_eq_iff {a t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    a * x - t * (x * Real.log x - x) = t * Real.exp (a / t) ↔ x = Real.exp (a / t) := by
  set y : ℝ := Real.exp (a / t)
  have hy : 0 < y := Real.exp_pos _
  have hlogy : Real.log y = a / t := Real.log_exp _
  have hlin : t * (y * Real.log y - y + Real.log y * (x - y)) = a * x - t * y := by
    rw [hlogy]
    field_simp [ht.ne']
    ring
  rw [← mul_log_sub_tangent_eq_iff hx hy]
  constructor
  · intro heq
    exact mul_left_cancel₀ ht.ne' (by linarith)
  · intro heq
    rw [← heq, hlin]
    ring

/-- Lagrangian saddle bound before eliminating column multipliers $\beta$: for any nonnegative
matrix $P$ with column marginals $p$ and any
$\lambda > 0$, $\langle P, L \rangle + \lambda (\rho - \mathrm{eotObjective}(\bar{C}, \gamma, P))
\le \mathrm{droDualBetaObjective}(\bar{C}, \gamma, p, \rho, L, \lambda, \beta)$. -/
theorem lagrangian_saddle_le_droDualBetaObjective (Cbar : Matrix (Fin m) (Fin m) ℝ)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (p : Fin m → ℝ) (ρ : ℝ) (L beta : Fin m → ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ}
    (hP0 : ∀ j i, 0 ≤ P j i) (hPc : ∀ i, ∑ j, P j i = p i) :
    (∑ j, ∑ i, P j i * L j) + lam * (ρ - eotObjective Cbar γ P) ≤
      droDualBetaObjective Cbar γ p ρ L lam beta := by
  have ht : 0 < lam * γ := mul_pos hlam hγ
  have hcell (j i : Fin m) :
      P j i * L j - P j i * beta i -
        lam * (Cbar j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) ≤
      lam * γ * Real.exp ((L j - beta i - lam * Cbar j i) / (lam * γ)) := by
    have h1 := scalar_fenchel_exp_le (a := L j - beta i - lam * Cbar j i) ht (hP0 j i)
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell j i
  have hbeta : ∑ j, ∑ i, P j i * beta i = vecDot p beta := by
    rw [Finset.sum_comm, vecDot_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hPc i, mul_comm]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hbeta] at hsum
  rw [droDualBetaObjective_def, eotObjective_def]
  linarith

private lemma lagrangian_saddle_eq_droDualBetaObjective_iff (Cbar : Matrix (Fin m) (Fin m) ℝ)
    {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (p : Fin m → ℝ) (ρ : ℝ) (L beta : Fin m → ℝ)
    {P : Matrix (Fin m) (Fin m) ℝ}
    (hP0 : ∀ j i, 0 ≤ P j i) (hPc : ∀ i, ∑ j, P j i = p i) :
    (∑ j, ∑ i, P j i * L j) + lam * (ρ - eotObjective Cbar γ P) =
      droDualBetaObjective Cbar γ p ρ L lam beta ↔
    ∀ j i, P j i = Real.exp ((L j - beta i - lam * Cbar j i) / (lam * γ)) := by
  have ht : 0 < lam * γ := mul_pos hlam hγ
  have hcell (j i : Fin m) :
      P j i * L j - P j i * beta i -
        lam * (Cbar j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) ≤
      lam * γ * Real.exp ((L j - beta i - lam * Cbar j i) / (lam * γ)) := by
    have h1 := scalar_fenchel_exp_le (a := L j - beta i - lam * Cbar j i) ht (hP0 j i)
    linarith
  have hbeta : ∑ j, ∑ i, P j i * beta i = vecDot p beta := by
    rw [Finset.sum_comm, vecDot_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hPc i, mul_comm]
  have hrewrite :
      (∑ j, ∑ i, (P j i * L j - P j i * beta i -
        lam * (Cbar j i * P j i + γ * (P j i * Real.log (P j i) - P j i)))) =
      (∑ j, ∑ i, P j i * L j) + lam * (ρ - eotObjective Cbar γ P) -
        (lam * ρ + vecDot p beta) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hbeta, eotObjective_def]
    ring
  constructor
  · intro heq j i
    have hsum_eq :
        (∑ j', ∑ i', (P j' i' * L j' - P j' i' * beta i' -
          lam * (Cbar j' i' * P j' i' + γ * (P j' i' * Real.log (P j' i') - P j' i')))) =
        ∑ j', ∑ i', lam * γ * Real.exp ((L j' - beta i' - lam * Cbar j' i') / (lam * γ)) := by
      simp_rw [← Finset.mul_sum]
      rw [hrewrite, heq, droDualBetaObjective_def]
      ring
    have hall := (Finset.sum_eq_sum_iff_of_le fun j' _ ↦
      Finset.sum_le_sum fun i' _ ↦ hcell j' i').1 hsum_eq
    have hji := (Finset.sum_eq_sum_iff_of_le fun i' _ ↦ hcell j i').1
      (hall j (Finset.mem_univ j)) i (Finset.mem_univ i)
    refine (scalar_fenchel_exp_eq_iff (a := L j - beta i - lam * Cbar j i) ht (hP0 j i)).1 ?_
    linarith
  · intro hP
    have hsum_eq :
        (∑ j', ∑ i', (P j' i' * L j' - P j' i' * beta i' -
          lam * (Cbar j' i' * P j' i' + γ * (P j' i' * Real.log (P j' i') - P j' i')))) =
        ∑ j', ∑ i', lam * γ * Real.exp ((L j' - beta i' - lam * Cbar j' i') / (lam * γ)) := by
      refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      have h1 := (scalar_fenchel_exp_eq_iff (a := L j' - beta i' - lam * Cbar j' i')
        ht (hP0 j' i')).2 (hP j' i')
      linarith
    simp_rw [← Finset.mul_sum] at hsum_eq
    rw [hrewrite] at hsum_eq
    rw [droDualBetaObjective_def]
    linarith

/-- Eliminating column multipliers $\beta$ lower-bounds `droDualBetaObjective` by the scalar dual
`droDualObjective` (`appendix.tex:174-180`). -/
theorem droDualObjective_le_droDualBetaObjective {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (ρ : ℝ) (L beta : Fin m → ℝ) :
    droDualObjective Cbar γ p ρ L lam ≤ droDualBetaObjective Cbar γ p ρ L lam beta := by
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have ht : 0 < lam * γ := mul_pos hlam hγ
  have hcol (i : Fin m) :
      lam * γ * p i * (1 + Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ))) ≤
      p i * beta i + lam * γ * ∑ j, Real.exp ((L j - beta i - lam * Cbar j i) / (lam * γ)) := by
    set S := ∑ j, Real.exp ((L j - beta i - lam * Cbar j i) / (lam * γ))
    have hS : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
    set u : ℝ := S / p i
    have hu : 0 < u := div_pos hS (hp0 i)
    have hlog := Real.log_le_sub_one_of_pos hu
    have hS_eq : S = (∑ j, Real.exp ((L j / lam - Cbar j i) / γ)) *
        Real.exp (-beta i / (lam * γ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : (L j - beta i - lam * Cbar j i) / (lam * γ) =
          (L j / lam - Cbar j i) / γ + -beta i / (lam * γ) := by
        field_simp [hlam.ne', hγ.ne']
        ring
      rw [hexp, Real.exp_add]
    have hu_eq : u = ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)) *
        Real.exp (-beta i / (lam * γ)) := by
      dsimp only [u]
      rw [hS_eq]
      ring
    have hden_pos : 0 < (p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ) :=
      mul_pos (inv_pos.mpr (hp0 i))
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)
    rw [hu_eq, Real.log_mul hden_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos ht (hp0 i)).le
    have hu_mul : lam * γ * p i * (((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)) *
        Real.exp (-beta i / (lam * γ)) - 1) = lam * γ * S - lam * γ * p i := by
      rw [← hu_eq]
      dsimp only [u]
      field_simp [(hp0 i).ne']
    have hbeta_mul : lam * γ * p i * (-beta i / (lam * γ)) = -(p i * beta i) := by
      field_simp [ht.ne']
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcol i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_comm] at hsum
  rw [droDualObjective_def, droDualBetaObjective_def, vecDot_def]
  have hexpand :
      lam * (ρ + γ + γ * ∑ i, p i *
        Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ))) =
      lam * ρ + ∑ i, lam * γ * p i *
        (1 + Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ))) := by
    have hsplit :
        (∑ i, lam * γ * p i *
          (1 + Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)))) =
        lam * γ * ∑ i, p i +
          lam * γ * ∑ i, p i * Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hp1, mul_one]
    ring
  rw [hexpand]
  linarith

/-- Optimal column multiplier $\beta_i^*(\lambda) = \lambda \gamma \log(S_i / p_i)$ eliminating
$\beta$ in `droDualBetaObjective` (`appendix.tex:178`). -/
noncomputable def optBeta (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (L : Fin m → ℝ) (lam : ℝ) (i : Fin m) : ℝ :=
  lam * γ * Real.log ((∑ j, Real.exp ((L j - lam * Cbar j i) / (lam * γ))) / p i)

lemma optBeta_apply (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (L : Fin m → ℝ) (lam : ℝ) (i : Fin m) :
    optBeta Cbar γ p L lam i =
      lam * γ * Real.log ((∑ j, Real.exp ((L j - lam * Cbar j i) / (lam * γ))) / p i) :=
  (rfl)

/-- Evaluating `droDualBetaObjective` at `optBeta` recovers `droDualObjective`
(`appendix.tex:178-180`). -/
lemma droDualBetaObjective_optBeta {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (ρ : ℝ) (L : Fin m → ℝ) :
    droDualBetaObjective Cbar γ p ρ L lam (optBeta Cbar γ p L lam) =
      droDualObjective Cbar γ p ρ L lam := by
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  rw [droDualBetaObjective_def, droDualObjective_def, vecDot_def]
  have hsum_exp :
      (∑ j, ∑ i, Real.exp ((L j - optBeta Cbar γ p L lam i - lam * Cbar j i) / (lam * γ))) = 1 := by
    rw [Finset.sum_comm]
    have hcol (i : Fin m) :
        (∑ j, Real.exp ((L j - optBeta Cbar γ p L lam i - lam * Cbar j i) / (lam * γ))) = p i := by
      set S := ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ))
      have hS : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
      have hterm (j : Fin m) :
          Real.exp ((L j - optBeta Cbar γ p L lam i - lam * Cbar j i) / (lam * γ)) =
            (p i / S) * Real.exp ((L j - lam * Cbar j i) / (lam * γ)) := by
        have hexp : (L j - optBeta Cbar γ p L lam i - lam * Cbar j i) / (lam * γ) =
            (L j - lam * Cbar j i) / (lam * γ) - Real.log (S / p i) := by
          rw [optBeta_apply]
          field_simp [hlam.ne', hγ.ne']
          ring
        rw [hexp, Real.exp_sub, Real.exp_log (div_pos hS (hp0 i))]
        field_simp [hS.ne', (hp0 i).ne']
      simp_rw [hterm, ← Finset.mul_sum]
      exact div_mul_cancel₀ (p i) hS.ne'
    simp_rw [hcol]
    exact hp1
  have hlog_eq (i : Fin m) :
      optBeta Cbar γ p L lam i = lam * γ * Real.log ((p i)⁻¹ *
        ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)) := by
    rw [optBeta_apply, div_eq_inv_mul]
    congr 3
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    field_simp [hlam.ne', hγ.ne']
  have hvec :
      ∑ i, p i * optBeta Cbar γ p L lam i =
      lam * (γ * ∑ i, p i * Real.log ((p i)⁻¹ *
        ∑ j, Real.exp ((L j / lam - Cbar j i) / γ))) := by
    simp_rw [hlog_eq]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_exp, mul_one, hvec]
  ring

/-- Weak duality (`thm:dual`): for every $\lambda > 0$ and $\rho \ge 0$,
$\Phi_{\rho, \gamma}^{\mathrm{TC}}(\ell) \le \Psi(\ell, \lambda)$. -/
theorem droPrimalRisk_le_droDualObjective {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ lam : ℝ}
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) (hlam : 0 < lam) (L : Fin m → ℝ) :
    droPrimalRisk C γ (normSelfPotential C γ p) p ρ L ≤
      droDualObjective (centeredCost C γ p) γ p ρ L lam := by
  have hp' := interiorSimplex_subset_simplex m hp
  have hne :
      ((fun q ↦ vecDot q L) '' tcAmbiguitySet C γ (normSelfPotential C γ p) p ρ).Nonempty := by
    refine ⟨vecDot p L, p, mem_tcAmbiguitySet_iff.2 ⟨hp', ?_⟩, rfl⟩
    rw [tcDivergence_self]
    exact hρ
  rw [droPrimalRisk_def]
  refine csSup_le hne ?_
  rintro _ ⟨q, hq_mem, rfl⟩
  obtain ⟨hq, hdiv⟩ := mem_tcAmbiguitySet_iff.1 hq_mem
  obtain ⟨P, hP_mem, hbud⟩ := (tcDivergence_le_iff_exists_coupling hq hp' C γ ρ).1 hdiv
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP_mem
  obtain ⟨hPr, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  have hqL : vecDot q L = ∑ j, ∑ i, P j i * L j := by
    rw [vecDot_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hPr j, Finset.sum_mul]
  have hsaddle := lagrangian_saddle_le_droDualBetaObjective (centeredCost C γ p) hγ hlam p ρ L
    (optBeta (centeredCost C γ p) γ p L lam) hP0 hPc
  have hbeta_eq := droDualBetaObjective_optBeta hp (centeredCost C γ p) hγ hlam ρ L
  have hbud_nonneg : 0 ≤ lam * (ρ - eotObjective (centeredCost C γ p) γ P) :=
    mul_nonneg hlam.le (sub_nonneg.mpr hbud)
  linarith

end LagrangianWeakDuality

section WorstPlanAndStrongDualityCore

variable {m : ℕ}

lemma droWorstPlan_pos {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (L : Fin m → ℝ) (lam : ℝ) (j i : Fin m) :
    0 < droWorstPlan Cbar γ p L lam j i := by
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  rw [droWorstPlan_apply]
  exact mul_pos (hp0 i) (div_pos (Real.exp_pos _)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩))

lemma droWorstPlan_nonneg {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (L : Fin m → ℝ) (lam : ℝ) (j i : Fin m) :
    0 ≤ droWorstPlan Cbar γ p L lam j i := by
  rw [droWorstPlan_apply]
  exact mul_nonneg ((mem_simplex_iff.1 hp).1 i) (div_nonneg (Real.exp_pos _).le
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))

lemma droWorstPlan_colSum [NeZero m] (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p : Fin m → ℝ) (L : Fin m → ℝ) (lam : ℝ) (i : Fin m) :
    ∑ j, droWorstPlan Cbar γ p L lam j i = p i := by
  simp only [droWorstPlan_apply, ← Finset.mul_sum, ← Finset.sum_div]
  have hden : 0 < ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ)) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [div_self hden.ne', mul_one]

lemma droWorstPlan_rowMarginal_mem_simplex {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (L : Fin m → ℝ) (lam : ℝ) :
    (fun j ↦ ∑ i, droWorstPlan Cbar γ p L lam j i) ∈ simplex m := by
  have : NeZero m := neZero_of_mem_simplex hp
  refine mem_simplex_iff.2
    ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ droWorstPlan_nonneg hp Cbar γ L lam j i, ?_⟩
  rw [Finset.sum_comm (f := fun j i ↦ droWorstPlan Cbar γ p L lam j i)]
  simp_rw [droWorstPlan_colSum]
  exact (mem_simplex_iff.1 hp).2

/-- Exact budget-residual decomposition of `droDualObjective` at `droWorstPlan`. -/
theorem droDualObjective_eq_sub_eotObjective {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (ρ : ℝ) (L : Fin m → ℝ) :
    droDualObjective Cbar γ p ρ L lam =
      (∑ j, ∑ i, droWorstPlan Cbar γ p L lam j i * L j) +
        lam * (ρ - eotObjective Cbar γ (droWorstPlan Cbar γ p L lam)) := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hcell (j i : Fin m) :
      lam * (Cbar j i * droWorstPlan Cbar γ p L lam j i +
        γ * (droWorstPlan Cbar γ p L lam j i * Real.log (droWorstPlan Cbar γ p L lam j i) -
          droWorstPlan Cbar γ p L lam j i)) =
      (droWorstPlan Cbar γ p L lam j i * L j - lam * γ * droWorstPlan Cbar γ p L lam j i) -
        lam * γ * droWorstPlan Cbar γ p L lam j i *
          Real.log ((p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ)) := by
    set S := ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ))
    have hS : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hS_eq : (p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ) = S / p i := by
      rw [div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      field_simp [hlam.ne', hγ.ne']
    have hlogP : Real.log (droWorstPlan Cbar γ p L lam j i) =
        (L j - lam * Cbar j i) / (lam * γ) - Real.log (S / p i) := by
      rw [droWorstPlan_apply,
        Real.log_mul (hp0 i).ne' (div_pos (Real.exp_pos _) hS).ne',
        Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp,
        Real.log_div hS.ne' (hp0 i).ne']
      ring
    rw [hS_eq, hlogP]
    field_simp [hlam.ne', hγ.ne']
    ring
  have hsumP : ∑ j, ∑ i, droWorstPlan Cbar γ p L lam j i = 1 := by
    rw [Finset.sum_comm (f := fun j i ↦ droWorstPlan Cbar γ p L lam j i)]
    simp_rw [droWorstPlan_colSum]
    exact hp1
  have hsum_log :
      (∑ j, ∑ i, lam * γ * droWorstPlan Cbar γ p L lam j i *
        Real.log ((p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ))) =
      lam * γ * ∑ i, p i *
        Real.log ((p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ)) := by
    rw [Finset.sum_comm (f := fun j i ↦ lam * γ * droWorstPlan Cbar γ p L lam j i *
      Real.log ((p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfac (j : Fin m) :
        lam * γ * droWorstPlan Cbar γ p L lam j i *
          Real.log ((p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ)) =
        droWorstPlan Cbar γ p L lam j i * (lam * γ *
          Real.log ((p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ))) := by ring
    simp_rw [hfac, ← Finset.sum_mul, droWorstPlan_colSum]
    ring
  have hsum_const : ∑ j, ∑ i, lam * γ * droWorstPlan Cbar γ p L lam j i = lam * γ := by
    simp_rw [← Finset.mul_sum]
    rw [hsumP, mul_one]
  rw [eotObjective_def, mul_sub, Finset.mul_sum]
  simp_rw [Finset.mul_sum, hcell, Finset.sum_sub_distrib]
  rw [hsum_const, hsum_log, droDualObjective_def]
  ring

/-- Derivative of the scalar dual objective $\Psi(\ell, \lambda)$ with respect to $\lambda > 0$. -/
theorem hasDerivAt_droDualObjective {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (ρ : ℝ) (L : Fin m → ℝ) :
    HasDerivAt (droDualObjective Cbar γ p ρ L)
      (ρ + γ + γ * ∑ i, p i *
        Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ)) -
        lam⁻¹ * ∑ i, p i * ∑ j,
          (Real.exp ((L j - lam * Cbar j i) / (lam * γ)) /
            ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ))) * L j)
      lam := by
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  have hexp_deriv (i j : Fin m) :
      HasDerivAt (fun t : ℝ ↦ Real.exp ((L j / t - Cbar j i) / γ))
        (Real.exp ((L j / lam - Cbar j i) / γ) * (-L j / (lam ^ 2 * γ))) lam := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ (L j / t - Cbar j i) / γ)
        (-L j / (lam ^ 2 * γ)) lam := by
      have h1 : HasDerivAt (fun t : ℝ ↦ L j / t) (-L j / lam ^ 2) lam := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv hlam.ne').const_mul (L j)
      have h2 := (h1.sub_const (Cbar j i)).div_const γ
      refine h2.congr_deriv ?_
      field_simp [hlam.ne', hγ.ne']
    exact hdiv.exp
  have hsum_deriv (i : Fin m) :
      HasDerivAt (fun t : ℝ ↦ (p i)⁻¹ * ∑ j, Real.exp ((L j / t - Cbar j i) / γ))
        ((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ) * (-L j / (lam ^ 2 * γ))) lam :=
    (HasDerivAt.fun_sum fun j _ ↦ hexp_deriv i j).const_mul (p i)⁻¹
  have hlog_deriv (i : Fin m) :
      HasDerivAt (fun t : ℝ ↦ Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / t - Cbar j i) / γ)))
        (((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ) * (-L j / (lam ^ 2 * γ))) /
          ((p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ))) lam := by
    have hpos : 0 < (p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ) :=
      mul_pos (inv_pos.mpr (hp0 i))
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)
    exact (hsum_deriv i).log hpos.ne'
  set g : ℝ → ℝ := fun t ↦ ρ + γ + γ * ∑ i, p i *
    Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / t - Cbar j i) / γ))
  have hg_deriv : HasDerivAt g
      (γ * ∑ i, p i *
        (((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ) * (-L j / (lam ^ 2 * γ))) /
          ((p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ)))) lam := by
    have hsum_i :
        HasDerivAt
          (fun t ↦ ∑ i, p i * Real.log ((p i)⁻¹ * ∑ j, Real.exp ((L j / t - Cbar j i) / γ)))
          (∑ i, p i *
            (((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ) * (-L j / (lam ^ 2 * γ))) /
              ((p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ)))) lam :=
      HasDerivAt.fun_sum fun i _ ↦ (hlog_deriv i).const_mul (p i)
    exact ((hsum_i.const_mul γ).const_add (ρ + γ)).congr_deriv (by ring)
  have hprod := (hasDerivAt_id lam).mul hg_deriv
  refine (hprod.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [droDualObjective_def, g])).congr_deriv ?_
  simp only [id_eq, one_mul]
  congr 1
  have hterm (i : Fin m) :
      lam * (γ * (p i *
        (((p i)⁻¹ * ∑ j, Real.exp ((L j / lam - Cbar j i) / γ) * (-L j / (lam ^ 2 * γ))) /
          ((p i)⁻¹ * ∑ k, Real.exp ((L k / lam - Cbar k i) / γ))))) =
      -(lam⁻¹ * (p i * ∑ j,
        (Real.exp ((L j - lam * Cbar j i) / (lam * γ)) /
          ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ))) * L j)) := by
    have hexp_eq (r : Fin m) :
        Real.exp ((L r / lam - Cbar r i) / γ) =
          Real.exp ((L r - lam * Cbar r i) / (lam * γ)) := by
      congr 1
      field_simp [hlam.ne', hγ.ne']
    simp_rw [hexp_eq]
    rw [mul_div_mul_left _ _ (inv_ne_zero (hp0 i).ne')]
    have hnum :
        (∑ j, Real.exp ((L j - lam * Cbar j i) / (lam * γ)) * (-L j / (lam ^ 2 * γ))) /
          (∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ))) =
        (-1 / (lam ^ 2 * γ)) * ∑ j,
          (Real.exp ((L j - lam * Cbar j i) / (lam * γ)) /
            ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ))) * L j := by
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hnum]
    field_simp [hlam.ne', hγ.ne']
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := hterm i
  linarith

/-- Simplified derivative formula $\partial_\lambda \Psi(\ell, \lambda) = \rho -
\mathrm{eotObjective}(\bar{C}, \gamma, P^*(\lambda))$. -/
theorem hasDerivAt_droDualObjective_eq_sub {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) {γ lam : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (ρ : ℝ) (L : Fin m → ℝ) :
    HasDerivAt (droDualObjective Cbar γ p ρ L)
      (ρ - eotObjective Cbar γ (droWorstPlan Cbar γ p L lam)) lam := by
  refine (hasDerivAt_droDualObjective hp Cbar hγ hlam ρ L).congr_deriv ?_
  have hdecomp := droDualObjective_eq_sub_eotObjective hp Cbar hγ hlam ρ L
  rw [droDualObjective_def] at hdecomp
  have hsum_eq : (∑ j, ∑ i, droWorstPlan Cbar γ p L lam j i * L j) =
      ∑ i, p i * ∑ j, (Real.exp ((L j - lam * Cbar j i) / (lam * γ)) /
        ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ))) * L j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [droWorstPlan_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq] at hdecomp
  have hinv : lam * (lam⁻¹ * ∑ i, p i * ∑ j,
      (Real.exp ((L j - lam * Cbar j i) / (lam * γ)) /
        ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ))) * L j) =
      ∑ i, p i * ∑ j, (Real.exp ((L j - lam * Cbar j i) / (lam * γ)) /
        ∑ k, Real.exp ((L k - lam * Cbar k i) / (lam * γ))) * L j := by
    rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  exact mul_left_cancel₀ hlam.ne' (by linarith)

/-- First-order optimality and complementary slackness at an interior dual minimizer $\lambda^* >
0$: $\mathrm{eotObjective}(\bar{C}, \gamma, P^*(\lambda^*)) = \rho$. -/
theorem eotObjective_droWorstPlan_eq_of_isMinOn {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (Cbar : Matrix (Fin m) (Fin m) ℝ) {γ lam_star : ℝ} (hγ : 0 < γ) (hlam : 0 < lam_star)
    (ρ : ℝ) (L : Fin m → ℝ)
    (hmin : IsMinOn (droDualObjective Cbar γ p ρ L) (Set.Ioi 0) lam_star) :
    HasDerivAt (droDualObjective Cbar γ p ρ L) 0 lam_star ∧
      eotObjective Cbar γ (droWorstPlan Cbar γ p L lam_star) = ρ := by
  have hderiv := hasDerivAt_droDualObjective_eq_sub hp Cbar hγ hlam ρ L
  have hloc : IsLocalMin (droDualObjective Cbar γ p ρ L) lam_star :=
    hmin.isLocalMin (Ioi_mem_nhds hlam)
  have h0 : ρ - eotObjective Cbar γ (droWorstPlan Cbar γ p L lam_star) = 0 :=
    hloc.hasDerivAt_eq_zero hderiv
  refine ⟨?_, by linarith⟩
  rwa [h0] at hderiv

/-- Upper bound for linear risk over the forward tangent-centered ambiguity set. -/
lemma bddAbove_tcAmbiguitySet {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ : ℝ} (hγ : 0 < γ) (L : Fin m → ℝ) :
    BddAbove
      ((fun q ↦ vecDot q L) '' tcAmbiguitySet C γ (normSelfPotential C γ p) p ρ) := by
  have hp' := interiorSimplex_subset_simplex m hp
  refine ⟨droDualBetaObjective (centeredCost C γ p) γ p ρ L 1 0, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  dsimp only
  obtain ⟨hrs, hrd⟩ := mem_tcAmbiguitySet_iff.1 hr
  obtain ⟨P', hP'm, hbud'⟩ := (tcDivergence_le_iff_exists_coupling hrs hp' C γ ρ).1 hrd
  obtain ⟨hP'0, hP'marg⟩ := Matrix.mem_transportPolytope.1 hP'm
  obtain ⟨hP'r, hP'c⟩ := (Matrix.hasMarginals_def _ _ _).1 hP'marg
  have hrL : vecDot r L = ∑ j, ∑ i, P' j i * L j := by
    rw [vecDot_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hP'r j, Finset.sum_mul]
  have hsad := lagrangian_saddle_le_droDualBetaObjective (centeredCost C γ p) hγ zero_lt_one
    p ρ L 0 hP'0 hP'c
  have hbud_nn : 0 ≤ (1 : ℝ) * (ρ - eotObjective (centeredCost C γ p) γ P') :=
    mul_nonneg zero_le_one (sub_nonneg.mpr hbud')
  linarith

/-- Filter limit of a finite sum of real-valued functions. -/
lemma tendsto_finset_sum_filter {ι : Type*} {l : Filter ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Scalar strong duality when attained at $\lambda^* > 0$ (`thm:dual`). -/
theorem strongDuality_of_isMinOn {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ lam_star : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hlam : 0 < lam_star) (L : Fin m → ℝ)
    (hmin : IsMinOn (droDualObjective (centeredCost C γ p) γ p ρ L) (Set.Ioi 0) lam_star) :
    (∀ i, ∑ j, droWorstPlan (centeredCost C γ p) γ p L lam_star j i = p i) ∧
    (fun j ↦ ∑ i, droWorstPlan (centeredCost C γ p) γ p L lam_star j i) ∈
      tcAmbiguitySet C γ (normSelfPotential C γ p) p ρ ∧
    droPrimalRisk C γ (normSelfPotential C γ p) p ρ L =
      droDualObjective (centeredCost C γ p) γ p ρ L lam_star ∧
    droPrimalRisk C γ (normSelfPotential C γ p) p ρ L =
      vecDot (fun j ↦ ∑ i, droWorstPlan (centeredCost C γ p) γ p L lam_star j i) L := by
  have hp' := interiorSimplex_subset_simplex m hp
  have : NeZero m := neZero_of_mem_simplex hp'
  set Cbar := centeredCost C γ p
  set P := droWorstPlan Cbar γ p L lam_star
  set q := fun j ↦ ∑ i, P j i
  have hPc : ∀ i, ∑ j, P j i = p i := fun i ↦ droWorstPlan_colSum Cbar γ p L lam_star i
  have hq_simp : q ∈ simplex m := droWorstPlan_rowMarginal_mem_simplex hp' Cbar γ L lam_star
  have hP_mem : P ∈ Matrix.transportPolytope q p :=
    Matrix.mem_transportPolytope.2 ⟨fun j i ↦ droWorstPlan_nonneg hp' Cbar γ L lam_star j i,
      (Matrix.hasMarginals_def _ _ _).2 ⟨fun _ ↦ rfl, hPc⟩⟩
  have hcs := (eotObjective_droWorstPlan_eq_of_isMinOn hp Cbar hγ hlam ρ L hmin).2
  have hq_amb : q ∈ tcAmbiguitySet C γ (normSelfPotential C γ p) p ρ :=
    mem_tcAmbiguitySet_iff.2 ⟨hq_simp,
      (tcDivergence_le_iff_exists_coupling hq_simp hp' C γ ρ).2 ⟨P, hP_mem, hcs.le⟩⟩
  have hdual_val : droDualObjective Cbar γ p ρ L lam_star = vecDot q L := by
    rw [droDualObjective_eq_sub_eotObjective hp Cbar hγ hlam ρ L, hcs, sub_self, mul_zero,
      add_zero, vecDot_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]
  have hweak := droPrimalRisk_le_droDualObjective hp C hγ hρ.le hlam L
  have hprimal_ge : vecDot q L ≤ droPrimalRisk C γ (normSelfPotential C γ p) p ρ L := by
    rw [droPrimalRisk_def]
    exact le_csSup (bddAbove_tcAmbiguitySet hp C hγ L) ⟨q, hq_amb, rfl⟩
  have hprimal_eq : droPrimalRisk C γ (normSelfPotential C γ p) p ρ L =
      droDualObjective Cbar γ p ρ L lam_star := by linarith
  exact ⟨hPc, hq_amb, hprimal_eq, by linarith⟩

/-- Uniqueness of the worst-case coupling at a positive optimal dual multiplier (`thm:dual`). -/
theorem droWorstPlan_unique {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ lam_star : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hlam : 0 < lam_star) (L : Fin m → ℝ)
    (hmin : IsMinOn (droDualObjective (centeredCost C γ p) γ p ρ L) (Set.Ioi 0) lam_star)
    {P : Matrix (Fin m) (Fin m) ℝ}
    (hP0 : ∀ j i, 0 ≤ P j i) (hPc : ∀ i, ∑ j, P j i = p i)
    (hbud : eotObjective (centeredCost C γ p) γ P ≤ ρ)
    (hmax : droPrimalRisk C γ (normSelfPotential C γ p) p ρ L ≤ ∑ j, ∑ i, P j i * L j) :
    P = droWorstPlan (centeredCost C γ p) γ p L lam_star := by
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  set Cbar := centeredCost C γ p
  set rhs := droDualBetaObjective Cbar γ p ρ L lam_star (optBeta Cbar γ p L lam_star)
  have hsaddle :
      (∑ j, ∑ i, P j i * L j) + lam_star * (ρ - eotObjective Cbar γ P) ≤ rhs :=
    lagrangian_saddle_le_droDualBetaObjective Cbar hγ hlam p ρ L
      (optBeta Cbar γ p L lam_star) hP0 hPc
  have hopt : rhs = droDualObjective Cbar γ p ρ L lam_star :=
    droDualBetaObjective_optBeta hp Cbar hγ hlam ρ L
  have hstrong : droPrimalRisk C γ (normSelfPotential C γ p) p ρ L =
      droDualObjective Cbar γ p ρ L lam_star :=
    (strongDuality_of_isMinOn hp C hγ hρ hlam L hmin).2.2.1
  have hbud_nn : 0 ≤ lam_star * (ρ - eotObjective Cbar γ P) :=
    mul_nonneg hlam.le (sub_nonneg.mpr hbud)
  have heq_beta :
      (∑ j, ∑ i, P j i * L j) + lam_star * (ρ - eotObjective Cbar γ P) =
        droDualBetaObjective Cbar γ p ρ L lam_star (optBeta Cbar γ p L lam_star) := by
    change _ = rhs
    linarith
  have hP_entry := (lagrangian_saddle_eq_droDualBetaObjective_iff Cbar hγ hlam p ρ L
    (optBeta Cbar γ p L lam_star) hP0 hPc).1 heq_beta
  ext j i
  rw [hP_entry j i, droWorstPlan_apply]
  set S := ∑ k, Real.exp ((L k - lam_star * Cbar k i) / (lam_star * γ))
  have hS : 0 < S := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  have hexp : (L j - optBeta Cbar γ p L lam_star i - lam_star * Cbar j i) / (lam_star * γ) =
      (L j - lam_star * Cbar j i) / (lam_star * γ) - Real.log (S / p i) := by
    rw [optBeta_apply]
    field_simp [hlam.ne', hγ.ne']
    ring
  rw [hexp, Real.exp_sub, Real.exp_log (div_pos hS (hp0 i))]
  field_simp [hS.ne', (hp0 i).ne']

/-- Uniqueness of the worst-case marginal distribution at a positive optimal dual multiplier
(`thm:dual`). -/
theorem droWorstMarginal_unique {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ lam_star : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hlam : 0 < lam_star) (L : Fin m → ℝ)
    (hmin : IsMinOn (droDualObjective (centeredCost C γ p) γ p ρ L) (Set.Ioi 0) lam_star)
    {q : Fin m → ℝ} (hq : q ∈ tcAmbiguitySet C γ (normSelfPotential C γ p) p ρ)
    (hmax : droPrimalRisk C γ (normSelfPotential C γ p) p ρ L ≤ vecDot q L) :
    q = fun j ↦ ∑ i, droWorstPlan (centeredCost C γ p) γ p L lam_star j i := by
  have hp' := interiorSimplex_subset_simplex m hp
  obtain ⟨hq_simp, hdiv⟩ := mem_tcAmbiguitySet_iff.1 hq
  obtain ⟨P, hP_mem, hbud⟩ := (tcDivergence_le_iff_exists_coupling hq_simp hp' C γ ρ).1 hdiv
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP_mem
  obtain ⟨hPr, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  have hsumL : ∑ j, ∑ i, P j i * L j = vecDot q L := by
    rw [vecDot_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hPr j, Finset.sum_mul]
  have hP_eq := droWorstPlan_unique hp C hγ hρ hlam L hmin hP0 hPc hbud (hsumL ▸ hmax)
  ext j
  rw [← hPr j, hP_eq]

end WorstPlanAndStrongDualityCore

end Papers.arxiv_2610_30144

end
