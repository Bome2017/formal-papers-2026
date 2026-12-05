module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Koellermeier, "A new Energy Equation
   Derivation for the Shallow Water Linearized Moment Equations", arXiv:2602.02247,
   https://arxiv.org/abs/2602.02247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02247.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Step-by-Step Energy Equation Derivation for SWLME

Formalization of the step-by-step derivation of the energy conservation law for the 1D Shallow
Water Linearized Moment Equations (SWLME) via potential energy balance, skew-symmetric momentum
and higher-order moment reformulations, partial kinetic energy equations, and total kinetic
energy balance, formalized under standard Lean axioms.

## Main declarations

* Potential energy balance: `swlme_potential_energy_eq`.
* Depth-averaged momentum transformations and mean kinetic energy balance:
  `swlme_momentum_alt_iff`, `swlme_advective_momentum_eq`, `swlme_skew_momentum_eq`,
  `swlme_mean_kinetic_energy_eq`.
* Higher-order moment transformations and partial kinetic energy balances:
  `swlme_moment_alt_iff`, `swlme_advective_moment_eq`, `swlme_skew_moment_eq`,
  `swlme_partial_kinetic_energy_unweighted_eq`, `swlme_partial_kinetic_energy_eq`.
* Kinetic coupling flux identity, total kinetic energy balance, and total energy conservation:
  `swlme_kinetic_coupling_flux_eq`, `swlme_total_kinetic_energy_eq`,
  `swlme_energy_conservation`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_02247

private lemma diffXAt_momentSqSum {N : ℕ} {q : ℝ × ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hu : ∀ j ∈ Finset.Icc 1 N, DiffTAt (u j) q ∧ DiffXAt (u j) q) :
    DiffXAt (fun p ↦ ∑ j ∈ Finset.Icc 1 N, u j p ^ 2 / (2 * (j : ℝ) + 1)) q :=
  diffXAt_finset_sum (Finset.Icc 1 N) fun j hj ↦
    diffXAt_div_const (diffXAt_sq (hu j hj).2) (2 * (j : ℝ) + 1)

private lemma dx_h_mul_momentSqSum (N : ℕ) (h : ℝ × ℝ → ℝ) (u : ℕ → ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    dx (fun p ↦ h p * ∑ j ∈ Finset.Icc 1 N, u j p ^ 2 / (2 * (j : ℝ) + 1)) q =
      dx (fun p ↦ ∑ j ∈ Finset.Icc 1 N, h p * u j p ^ 2 / (2 * (j : ℝ) + 1)) q := by
  refine dx_congr fun p ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Potential Energy Equation -/

/-- Potential energy balance for a classical SWLME solution:
`∂_t(g h^2 / 2 + g h b) + g (h + b) ∂_x(h u_m) = 0`. -/
theorem swlme_potential_energy_eq {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    DiffTAt (swlmePotentialEnergy g b h) (t, x) ∧
      dt (swlmePotentialEnergy g b h) (t, x) +
        g * (h (t, x) + b x) * dx (fun q ↦ h q * u_m q) (t, x) = 0 := by
  obtain ⟨hReg, hEqs⟩ := (isSWLMESolution_def N g b I Ω h u_m u).mp hSol
  obtain ⟨hht, _, _, _, _, _⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  obtain ⟨hCont, _, _⟩ := hEqs t ht x hx
  have h1 : DiffTAt (fun q ↦ g * h q ^ 2 / 2) (t, x) :=
    diffTAt_div_const (diffTAt_const_mul g (diffTAt_sq hht)) 2
  have h2 : DiffTAt (fun q ↦ g * h q * b q.2) (t, x) :=
    diffTAt_mul (diffTAt_const_mul g hht) (diffTAt_snd b (t, x))
  have hDiff : DiffTAt (swlmePotentialEnergy g b h) (t, x) :=
    (diffTAt_congr (swlmePotentialEnergy_apply g b h)).mpr (diffTAt_add h1 h2)
  refine ⟨hDiff, ?_⟩
  rw [dt_congr (swlmePotentialEnergy_apply g b h), dt_add h1 h2,
    dt_div_const, dt_const_mul, dt_sq hht,
    dt_mul (diffTAt_const_mul g hht) (diffTAt_snd b (t, x)),
    dt_const_mul, dt_snd]
  linear_combination g * (h (t, x) + b x) * hCont

/-! ### Depth-Averaged Momentum Transformations and Mean Kinetic Energy -/

/-- Equivalence between the conservative SWLME momentum balance and its free-surface gradient
form `∂_t(h u_m) + ∂_x(h u_m^2 + h ∑_{j=1}^N u_j^2 / (2j + 1)) + g h ∂_x(h + b) = 0`. -/
theorem swlme_momentum_alt_iff {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hReg : IsSWLMERegular N b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    (dt (fun q ↦ h q * u_m q) (t, x) +
      dx (fun q ↦ h q * u_m q ^ 2 +
        h q * ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1) +
        g * h q ^ 2 / 2) (t, x) = -g * h (t, x) * deriv b x) ↔
    (dt (fun q ↦ h q * u_m q) (t, x) +
      dx (fun q ↦ h q * u_m q ^ 2 +
        h q * ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1)) (t, x) +
      g * h (t, x) * dx (fun q ↦ h q + b q.2) (t, x) = 0) := by
  obtain ⟨_, hhx, _, humx, hbx, hu⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  have hFlux : DiffXAt (fun q ↦ h q * u_m q ^ 2 +
      h q * ∑ j ∈ Finset.Icc 1 N, u j q ^ 2 / (2 * (j : ℝ) + 1)) (t, x) :=
    diffXAt_add (diffXAt_mul hhx (diffXAt_sq humx)) (diffXAt_mul hhx (diffXAt_momentSqSum hu))
  have hPress : DiffXAt (fun q ↦ g * h q ^ 2 / 2) (t, x) :=
    diffXAt_div_const (diffXAt_const_mul g (diffXAt_sq hhx)) 2
  rw [dx_add hFlux hPress, dx_div_const, dx_const_mul, dx_sq hhx,
    dx_add hhx (diffXAt_snd hbx), dx_snd]
  constructor <;> intro hEq <;> linear_combination hEq

/-- Advective form of the SWLME depth-averaged momentum equation:
`h ∂_t u_m + h u_m ∂_x u_m + g h ∂_x(h + b) + ∂_x ∑_{j=1}^N h u_j^2 / (2j + 1) = 0`. -/
theorem swlme_advective_momentum_eq {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    h (t, x) * dt u_m (t, x) + h (t, x) * u_m (t, x) * dx u_m (t, x) +
      g * h (t, x) * dx (fun q ↦ h q + b q.2) (t, x) +
      dx (fun q ↦ ∑ j ∈ Finset.Icc 1 N, h q * u j q ^ 2 / (2 * (j : ℝ) + 1)) (t, x) = 0 := by
  obtain ⟨hReg, hEqs⟩ := (isSWLMESolution_def N g b I Ω h u_m u).mp hSol
  obtain ⟨hht, hhx, humt, humx, _, hu⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  obtain ⟨hCont, hMom, _⟩ := hEqs t ht x hx
  have hMomAlt := (swlme_momentum_alt_iff hReg ht hx).mp hMom
  rw [dt_mul hht humt,
    dx_add (diffXAt_mul hhx (diffXAt_sq humx)) (diffXAt_mul hhx (diffXAt_momentSqSum hu)),
    dx_mul hhx (diffXAt_sq humx), dx_sq humx, dx_h_mul_momentSqSum] at hMomAlt
  rw [dx_mul hhx humx] at hCont
  linear_combination hMomAlt - u_m (t, x) * hCont

/-- Skew-symmetric form of the SWLME depth-averaged momentum equation obtained by averaging the
conservative and advective momentum equations. -/
theorem swlme_skew_momentum_eq {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    (1 / 2) * (dt (fun q ↦ h q * u_m q) (t, x) + h (t, x) * dt u_m (t, x)) +
      (1 / 2) * (dx (fun q ↦ h q * u_m q ^ 2) (t, x) + h (t, x) * u_m (t, x) * dx u_m (t, x)) +
      g * h (t, x) * dx (fun q ↦ h q + b q.2) (t, x) +
      dx (fun q ↦ ∑ j ∈ Finset.Icc 1 N, h q * u j q ^ 2 / (2 * (j : ℝ) + 1)) (t, x) = 0 := by
  obtain ⟨hReg, hEqs⟩ := (isSWLMESolution_def N g b I Ω h u_m u).mp hSol
  obtain ⟨_, hhx, _, humx, _, hu⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  obtain ⟨_, hMom, _⟩ := hEqs t ht x hx
  have hMomAlt := (swlme_momentum_alt_iff hReg ht hx).mp hMom
  rw [dx_add (diffXAt_mul hhx (diffXAt_sq humx)) (diffXAt_mul hhx (diffXAt_momentSqSum hu)),
    dx_h_mul_momentSqSum] at hMomAlt
  have hAdv := swlme_advective_momentum_eq hSol ht hx
  linear_combination (1 / 2) * hMomAlt + (1 / 2) * hAdv

/-- Depth-averaged mean kinetic energy balance for a classical SWLME solution:
`∂_t(h u_m^2 / 2) + ∂_x(h u_m^3 / 2) + g h u_m ∂_x(h + b) +`
`u_m ∂_x ∑_{j=1}^N h u_j^2 / (2j + 1) = 0`. -/
theorem swlme_mean_kinetic_energy_eq {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    DiffTAt (swlmeMeanKineticEnergy h u_m) (t, x) ∧
      DiffXAt (fun q ↦ h q * u_m q ^ 3 / 2) (t, x) ∧
      dt (swlmeMeanKineticEnergy h u_m) (t, x) +
        dx (fun q ↦ h q * u_m q ^ 3 / 2) (t, x) +
        g * h (t, x) * u_m (t, x) * dx (fun q ↦ h q + b q.2) (t, x) +
        u_m (t, x) * dx (fun q ↦ ∑ j ∈ Finset.Icc 1 N, h q * u j q ^ 2 / (2 * (j : ℝ) + 1))
          (t, x) = 0 := by
  obtain ⟨hReg, _⟩ := (isSWLMESolution_def N g b I Ω h u_m u).mp hSol
  obtain ⟨hht, hhx, humt, humx, _, _⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  have hDiffT : DiffTAt (swlmeMeanKineticEnergy h u_m) (t, x) :=
    (diffTAt_congr (swlmeMeanKineticEnergy_apply h u_m)).mpr
      (diffTAt_div_const (diffTAt_mul hht (diffTAt_sq humt)) 2)
  have hDiffX : DiffXAt (fun q ↦ h q * u_m q ^ 3 / 2) (t, x) :=
    diffXAt_div_const (diffXAt_mul hhx (diffXAt_cube humx)) 2
  refine ⟨hDiffT, hDiffX, ?_⟩
  have hSkew := swlme_skew_momentum_eq hSol ht hx
  rw [dt_mul hht humt, dx_mul hhx (diffXAt_sq humx), dx_sq humx] at hSkew
  rw [dt_congr (swlmeMeanKineticEnergy_apply h u_m), dt_div_const, dt_mul hht (diffTAt_sq humt),
    dt_sq humt, dx_div_const, dx_mul hhx (diffXAt_cube humx), dx_cube humx]
  linear_combination u_m (t, x) * hSkew

/-! ### Higher-Order Moment Transformations and Partial Kinetic Energy -/

/-- Equivalence between the SWLME `i`-th moment equation and its expanded form
`∂_t(h u_i) + ∂_x(h u_m u_i) + h u_i ∂_x u_m = 0`. -/
theorem swlme_moment_alt_iff {N : ℕ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hReg : IsSWLMERegular N b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    (dt (fun q ↦ h q * u i q) (t, x) + dx (fun q ↦ 2 * h q * u_m q * u i q) (t, x) =
      u_m (t, x) * dx (fun q ↦ h q * u i q) (t, x)) ↔
    (dt (fun q ↦ h q * u i q) (t, x) + dx (fun q ↦ h q * u_m q * u i q) (t, x) +
      h (t, x) * u i (t, x) * dx u_m (t, x) = 0) := by
  obtain ⟨_, hhx, _, humx, _, hu⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  have huix := (hu i hi).2
  have h2 : dx (fun q ↦ 2 * h q * u_m q * u i q) (t, x) =
      dx (fun q ↦ 2 * ((h q * u_m q) * u i q)) (t, x) :=
    dx_congr fun q ↦ by ring
  rw [h2, dx_const_mul, dx_mul (diffXAt_mul hhx humx) huix, dx_mul hhx humx, dx_mul hhx huix]
  constructor <;> intro hEq <;> linear_combination hEq

/-- Advective form of the SWLME `i`-th moment equation:
`h ∂_t u_i + h u_m ∂_x u_i + h u_i ∂_x u_m = 0`. -/
theorem swlme_advective_moment_eq {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    h (t, x) * dt (u i) (t, x) + h (t, x) * u_m (t, x) * dx (u i) (t, x) +
      h (t, x) * u i (t, x) * dx u_m (t, x) = 0 := by
  obtain ⟨hReg, hEqs⟩ := (isSWLMESolution_def N g b I Ω h u_m u).mp hSol
  obtain ⟨hht, hhx, _, humx, _, hu⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  obtain ⟨hCont, _, hMoms⟩ := hEqs t ht x hx
  have huiAlt := (swlme_moment_alt_iff hReg ht hx hi).mp (hMoms i hi)
  rw [dt_mul hht (hu i hi).1, dx_mul (diffXAt_mul hhx humx) (hu i hi).2,
    dx_mul hhx humx] at huiAlt
  rw [dx_mul hhx humx] at hCont
  linear_combination huiAlt - u i (t, x) * hCont

/-- Skew-symmetric form of the SWLME `i`-th moment equation obtained by averaging the alternative
and advective moment equations. -/
theorem swlme_skew_moment_eq {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    (1 / 2) * (dt (fun q ↦ h q * u i q) (t, x) + h (t, x) * dt (u i) (t, x)) +
      (1 / 2) * (dx (fun q ↦ h q * u_m q * u i q) (t, x) +
        h (t, x) * u_m (t, x) * dx (u i) (t, x)) +
      h (t, x) * u i (t, x) * dx u_m (t, x) = 0 := by
  obtain ⟨hReg, hEqs⟩ := (isSWLMESolution_def N g b I Ω h u_m u).mp hSol
  obtain ⟨_, _, hMoms⟩ := hEqs t ht x hx
  have huiAlt := (swlme_moment_alt_iff hReg ht hx hi).mp (hMoms i hi)
  have hAdv := swlme_advective_moment_eq hSol ht hx hi
  linear_combination (1 / 2) * huiAlt + (1 / 2) * hAdv

/-- Unweighted partial kinetic energy balance for moment `i`:
`∂_t(h u_i^2 / 2) + ∂_x(h u_m u_i^2 / 2) + h u_i^2 ∂_x u_m = 0`. -/
theorem swlme_partial_kinetic_energy_unweighted_eq {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    dt (fun q ↦ h q * u i q ^ 2 / 2) (t, x) +
      dx (fun q ↦ h q * u_m q * u i q ^ 2 / 2) (t, x) +
      h (t, x) * u i (t, x) ^ 2 * dx u_m (t, x) = 0 := by
  obtain ⟨hReg, _⟩ := (isSWLMESolution_def N g b I Ω h u_m u).mp hSol
  obtain ⟨hht, hhx, _, humx, _, hu⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  obtain ⟨huit, huix⟩ := hu i hi
  have hSkew := swlme_skew_moment_eq hSol ht hx hi
  rw [dt_mul hht huit, dx_mul (diffXAt_mul hhx humx) huix] at hSkew
  rw [dt_div_const, dt_mul hht (diffTAt_sq huit), dt_sq huit,
    dx_div_const, dx_mul (diffXAt_mul hhx humx) (diffXAt_sq huix), dx_sq huix]
  linear_combination u i (t, x) * hSkew

/-- Weighted partial kinetic energy balance for moment `i`:
`∂_t((h / 2) u_i^2 / (2i + 1)) + ∂_x((h u_m / 2) u_i^2 / (2i + 1)) +`
`(h u_i^2 / (2i + 1)) ∂_x u_m = 0`. -/
theorem swlme_partial_kinetic_energy_eq {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    DiffTAt (swlmePartialKineticEnergy i h u) (t, x) ∧
      DiffXAt (fun q ↦ (h q * u_m q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1))) (t, x) ∧
      dt (swlmePartialKineticEnergy i h u) (t, x) +
        dx (fun q ↦ (h q * u_m q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1))) (t, x) +
        (h (t, x) * u i (t, x) ^ 2 / (2 * (i : ℝ) + 1)) * dx u_m (t, x) = 0 := by
  obtain ⟨hReg, _⟩ := (isSWLMESolution_def N g b I Ω h u_m u).mp hSol
  obtain ⟨hht, hhx, _, humx, _, hu⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  obtain ⟨huit, huix⟩ := hu i hi
  have hDiffT : DiffTAt (swlmePartialKineticEnergy i h u) (t, x) :=
    (diffTAt_congr (swlmePartialKineticEnergy_apply i h u)).mpr
      (diffTAt_mul (diffTAt_div_const hht 2) (diffTAt_div_const (diffTAt_sq huit) _))
  have hDiffX : DiffXAt (fun q ↦ (h q * u_m q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1))) (t, x) :=
    diffXAt_mul (diffXAt_div_const (diffXAt_mul hhx humx) 2)
      (diffXAt_div_const (diffXAt_sq huix) _)
  refine ⟨hDiffT, hDiffX, ?_⟩
  have hUnw := swlme_partial_kinetic_energy_unweighted_eq hSol ht hx hi
  have h1 : dt (swlmePartialKineticEnergy i h u) (t, x) =
      dt (fun q ↦ (h q * u i q ^ 2 / 2) / (2 * (i : ℝ) + 1)) (t, x) :=
    dt_congr fun q ↦ by rw [swlmePartialKineticEnergy_apply]; ring
  have h2 : dx (fun q ↦ (h q * u_m q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1))) (t, x) =
      dx (fun q ↦ (h q * u_m q * u i q ^ 2 / 2) / (2 * (i : ℝ) + 1)) (t, x) :=
    dx_congr fun q ↦ by ring
  rw [h1, h2, dt_div_const, dx_div_const]
  linear_combination (1 / (2 * (i : ℝ) + 1)) * hUnw

/-! ### Total Kinetic Energy and Total Energy Conservation -/

/-- Product-rule flux identity combining the three moment coupling spatial derivative terms into
`∂_x((3 h u_m / 2) ∑_{i=1}^N u_i^2 / (2i + 1))`. -/
theorem swlme_kinetic_coupling_flux_eq {N : ℕ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hReg : IsSWLMERegular N b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    u_m (t, x) * dx (fun q ↦ ∑ j ∈ Finset.Icc 1 N, h q * u j q ^ 2 / (2 * (j : ℝ) + 1)) (t, x) +
      (∑ i ∈ Finset.Icc 1 N, h (t, x) * u i (t, x) ^ 2 / (2 * (i : ℝ) + 1)) * dx u_m (t, x) +
      dx (fun q ↦ (h q * u_m q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1)) (t, x) =
      dx (fun q ↦ (3 * h q * u_m q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1))
        (t, x) := by
  obtain ⟨_, hhx, _, humx, _, hu⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  let S : ℝ × ℝ → ℝ := fun q ↦ ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1)
  have hSx : DiffXAt S (t, x) := diffXAt_momentSqSum hu
  have hSumEq : ∑ i ∈ Finset.Icc 1 N, h (t, x) * u i (t, x) ^ 2 / (2 * (i : ℝ) + 1) =
      h (t, x) * S (t, x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← dx_h_mul_momentSqSum, hSumEq,
    dx_mul hhx hSx,
    dx_mul (diffXAt_div_const (diffXAt_mul hhx humx) 2) hSx,
    dx_div_const, dx_mul hhx humx,
    dx_mul (diffXAt_div_const (diffXAt_mul (diffXAt_const_mul 3 hhx) humx) 2) hSx,
    dx_div_const, dx_mul (diffXAt_const_mul 3 hhx) humx, dx_const_mul]
  ring

/-- Total kinetic energy balance for a classical SWLME solution, obtained by summing the mean
kinetic energy equation and all weighted partial kinetic energy equations. -/
theorem swlme_total_kinetic_energy_eq {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    DiffTAt (swlmeTotalKineticEnergy N h u_m u) (t, x) ∧
      dt (swlmeTotalKineticEnergy N h u_m u) (t, x) +
        dx (fun q ↦ h q * u_m q ^ 3 / 2) (t, x) +
        g * h (t, x) * u_m (t, x) * dx (fun q ↦ h q + b q.2) (t, x) +
        dx (fun q ↦ (3 * h q * u_m q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1))
          (t, x) = 0 := by
  obtain ⟨hReg, _⟩ := (isSWLMESolution_def N g b I Ω h u_m u).mp hSol
  have hMean := swlme_mean_kinetic_energy_eq hSol ht hx
  have hPart : ∀ i ∈ Finset.Icc 1 N,
      DiffTAt (swlmePartialKineticEnergy i h u) (t, x) ∧
      DiffXAt (fun q ↦ (h q * u_m q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1))) (t, x) ∧
      dt (swlmePartialKineticEnergy i h u) (t, x) +
        dx (fun q ↦ (h q * u_m q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1))) (t, x) +
        (h (t, x) * u i (t, x) ^ 2 / (2 * (i : ℝ) + 1)) * dx u_m (t, x) = 0 :=
    fun i hi ↦ swlme_partial_kinetic_energy_eq hSol ht hx hi
  have hPartDiffT : DiffTAt (fun q ↦ ∑ i ∈ Finset.Icc 1 N, swlmePartialKineticEnergy i h u q)
      (t, x) :=
    diffTAt_finset_sum (Finset.Icc 1 N) fun i hi ↦ (hPart i hi).1
  have hTotEq : ∀ q, swlmeTotalKineticEnergy N h u_m u q =
      swlmeMeanKineticEnergy h u_m q +
        ∑ i ∈ Finset.Icc 1 N, swlmePartialKineticEnergy i h u q := by
    intro q
    simp only [swlmeTotalKineticEnergy_apply, swlmeMeanKineticEnergy_apply,
      swlmePartialKineticEnergy_apply, Finset.mul_sum]
  have hDiffT : DiffTAt (swlmeTotalKineticEnergy N h u_m u) (t, x) :=
    (diffTAt_congr hTotEq).mpr (diffTAt_add hMean.1 hPartDiffT)
  refine ⟨hDiffT, ?_⟩
  have hSumZero : ∑ i ∈ Finset.Icc 1 N,
      (dt (swlmePartialKineticEnergy i h u) (t, x) +
        dx (fun q ↦ (h q * u_m q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1))) (t, x) +
        (h (t, x) * u i (t, x) ^ 2 / (2 * (i : ℝ) + 1)) * dx u_m (t, x)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ (hPart i hi).2.2
  simp only [Finset.sum_add_distrib] at hSumZero
  have hDtSum : ∑ i ∈ Finset.Icc 1 N, dt (swlmePartialKineticEnergy i h u) (t, x) =
      dt (fun q ↦ ∑ i ∈ Finset.Icc 1 N, swlmePartialKineticEnergy i h u q) (t, x) :=
    (dt_finset_sum (Finset.Icc 1 N) fun i hi ↦ (hPart i hi).1).symm
  have hDxFluxSum :
      ∑ i ∈ Finset.Icc 1 N,
        dx (fun q ↦ (h q * u_m q / 2) * (u i q ^ 2 / (2 * (i : ℝ) + 1))) (t, x) =
      dx (fun q ↦ (h q * u_m q / 2) *
        ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1)) (t, x) := by
    rw [← dx_finset_sum (Finset.Icc 1 N) fun i hi ↦ (hPart i hi).2.1]
    exact dx_congr fun q ↦ (Finset.mul_sum _ _ _).symm
  have hVelSum :
      ∑ i ∈ Finset.Icc 1 N,
        (h (t, x) * u i (t, x) ^ 2 / (2 * (i : ℝ) + 1)) * dx u_m (t, x) =
      (∑ i ∈ Finset.Icc 1 N, h (t, x) * u i (t, x) ^ 2 / (2 * (i : ℝ) + 1)) * dx u_m (t, x) :=
    (Finset.sum_mul _ _ _).symm
  rw [hDtSum, hDxFluxSum, hVelSum] at hSumZero
  have hCoupling := swlme_kinetic_coupling_flux_eq hReg ht hx
  rw [dt_congr hTotEq, dt_add hMean.1 hPartDiffT]
  linear_combination hMean.2.2 + hSumZero - hCoupling

/-- Total energy conservation law `∂_t e + ∂_x f = 0` for a classical SWLME solution, obtained by
adding the total kinetic energy and potential energy balance equations. -/
theorem swlme_energy_conservation {N : ℕ} {g : ℝ} {b : ℝ → ℝ} {I Ω : Set ℝ}
    {h u_m : ℝ × ℝ → ℝ} {u : ℕ → ℝ × ℝ → ℝ}
    (hSol : IsSWLMESolution N g b I Ω h u_m u) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    DiffTAt (swlmeTotalEnergy N g b h u_m u) (t, x) ∧
      DiffXAt (swlmeEnergyFlux N g b h u_m u) (t, x) ∧
      dt (swlmeTotalEnergy N g b h u_m u) (t, x) +
        dx (swlmeEnergyFlux N g b h u_m u) (t, x) = 0 := by
  obtain ⟨hReg, _⟩ := (isSWLMESolution_def N g b I Ω h u_m u).mp hSol
  obtain ⟨_, hhx, _, humx, hbx, hu⟩ := (isSWLMERegular_def N b I Ω h u_m u).mp hReg t ht x hx
  have hPot := swlme_potential_energy_eq hSol ht hx
  have hMean := swlme_mean_kinetic_energy_eq hSol ht hx
  have hKin := swlme_total_kinetic_energy_eq hSol ht hx
  have hEnergyEq : ∀ q, swlmeTotalEnergy N g b h u_m u q =
      swlmeTotalKineticEnergy N h u_m u q + swlmePotentialEnergy g b h q := by
    intro q
    rw [swlmeTotalEnergy_apply, swlmeTotalKineticEnergy_apply, swlmePotentialEnergy_apply]
    ring
  have hDiffT : DiffTAt (swlmeTotalEnergy N g b h u_m u) (t, x) :=
    (diffTAt_congr hEnergyEq).mpr (diffTAt_add hKin.1 hPot.1)
  have hFlux1 : DiffXAt (fun q ↦ h q * u_m q ^ 3 / 2) (t, x) := hMean.2.1
  have hFlux2 : DiffXAt (fun q ↦ (3 * h q * u_m q / 2) *
      ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1)) (t, x) :=
    diffXAt_mul (diffXAt_div_const (diffXAt_mul (diffXAt_const_mul 3 hhx) humx) 2)
      (diffXAt_momentSqSum hu)
  have hHb : DiffXAt (fun q ↦ h q + b q.2) (t, x) :=
    diffXAt_add hhx (diffXAt_snd hbx)
  have hGHum : DiffXAt (fun q ↦ g * (h q * u_m q)) (t, x) :=
    diffXAt_const_mul g (diffXAt_mul hhx humx)
  have hFlux3 : DiffXAt (fun q ↦ g * (h q * u_m q) * (h q + b q.2)) (t, x) :=
    diffXAt_mul hGHum hHb
  have hFluxEq : ∀ q, swlmeEnergyFlux N g b h u_m u q =
      (h q * u_m q ^ 3 / 2 +
        (3 * h q * u_m q / 2) * ∑ i ∈ Finset.Icc 1 N, u i q ^ 2 / (2 * (i : ℝ) + 1)) +
      g * (h q * u_m q) * (h q + b q.2) := by
    intro q
    rw [swlmeEnergyFlux_apply]
    ring
  have hDiffX : DiffXAt (swlmeEnergyFlux N g b h u_m u) (t, x) :=
    (diffXAt_congr hFluxEq).mpr (diffXAt_add (diffXAt_add hFlux1 hFlux2) hFlux3)
  refine ⟨hDiffT, hDiffX, ?_⟩
  rw [dt_congr hEnergyEq, dt_add hKin.1 hPot.1,
    dx_congr hFluxEq, dx_add (diffXAt_add hFlux1 hFlux2) hFlux3, dx_add hFlux1 hFlux2,
    dx_mul hGHum hHb, dx_const_mul]
  linear_combination hKin.2 + hPot.2

end Papers.arxiv_2602_02247

end

end
