module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumyabrata Saha, Sandeep Jangid, Thibaut
   Arnoulx de Pirey, Juliane U. Klamser, Tridib Sadhu, "A bottom-up approach to fluctuating
   hydrodynamics: Coarse-graining of stochastic lattice gases and the Dean-Kawasaki equation",
   arXiv:2601.02319 (v1), https://arxiv.org/abs/2601.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lattice Exclusion Gradient Decompositions (`arXiv:2601.02319v1`)

This module formalizes the microscopic hopping rates, discrete gradient potentials, algebraic
current-gradient decompositions, and equilibrium transport averages for the Symmetric Simple Double
Exclusion Process (SSDEP, `M = 2`), Symmetric Simple Triple Exclusion Process (SSTEP, `M = 3`),
and general `M`-site Symmetric Simple Multiple Exclusion Process (SSMEP) from Section 2 of
Saha, Jangid, Arnoulx de Pirey, Klamser, and Sadhu (`arXiv:2601.02319v1`).

## Main declarations

- **SSDEP (`M = 2`)**: `ssdepRatePlus`, `ssdepRateMinus`, `ssdepPotential`,
  `ssdepDiffusivity`, `ssdepMobility`, `ssdep_current_eq_sub_potential`, `ssdep_meanPotential`,
  `ssdep_eq_averages`, `hasDerivAt_ssdep_meanPotential`, and `fig1_ssdep_scheme_rates`.
- **SSTEP (`M = 3`)**: `sstepRatePlus`, `sstepRateMinus`, `sstepPotential`,
  `sstepDiffusivity`, `sstepMobility`, `sstep_current_eq_sub_potential`, `sstep_eq_averages`,
  `hasDerivAt_sstep_meanPotential`, and `fig2_sstep_scheme_rates`.
- **General SSMEP (`M ≥ 1`)**: `ssmepRatePlus`, `ssmepRateMinus`, `ssmepPotential`,
  `ssmepDiffusivity`, `ssmepMobility`, `ssmep_current_eq_sub_potential`, `ssmep_two_eq_ssdep`,
  `ssmep_three_eq_sstep`, and `table1_fdr_ssep_and_ssdep`.

## Source correspondence (`manuscript.tex`, `arXiv:2601.02319v1`)

- Section 2.1 (`sec:ssdep`, `fig:ssdep_scheme`): `eq:right_left_rate_defn`, SSDEP potential and
  local-equilibrium averages, `eq:ssdep_fhd`.
- Section 2.2 (`fig:sstep_scheme`): `eq:ssmep_path_int`, `eq:ssmep_fhd`, `eq:ssmep_trans_param`,
  `eq:sstep_rgt_lft_rate`, `eq:sstep_loc_h_fn`, and general-`M` gradient decomposition.

## Axioms

All results are proved unconditionally using only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_02319

/-! ### 1. Symmetric Simple Double Exclusion Process (SSDEP, `M = 2`) -/

/-- Rightward hopping rate `r_i^+ = n_i (1 - n_{i+1}) (1 - n_{i+2})` across bond `(i, i + 1)`
in the Symmetric Simple Double Exclusion Process. -/
@[expose] def ssdepRatePlus {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) : R :=
  n i * (1 - n (i + 1)) * (1 - n (i + 2))

/-- Definition lemma for `ssdepRatePlus`. -/
theorem ssdepRatePlus_def {R : Type*} [CommRing R] (n : ℤ → R) :
    ssdepRatePlus n = fun i ↦ n i * (1 - n (i + 1)) * (1 - n (i + 2)) := rfl

/-- Evaluation lemma for `ssdepRatePlus`. -/
@[simp] theorem ssdepRatePlus_apply {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) :
    ssdepRatePlus n i = n i * (1 - n (i + 1)) * (1 - n (i + 2)) := rfl

/-- Leftward hopping rate `r_i^- = n_{i+1} (1 - n_i) (1 - n_{i-1})` across bond `(i, i + 1)`
in the Symmetric Simple Double Exclusion Process. -/
@[expose] def ssdepRateMinus {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) : R :=
  n (i + 1) * (1 - n i) * (1 - n (i - 1))

/-- Definition lemma for `ssdepRateMinus`. -/
theorem ssdepRateMinus_def {R : Type*} [CommRing R] (n : ℤ → R) :
    ssdepRateMinus n = fun i ↦ n (i + 1) * (1 - n i) * (1 - n (i - 1)) := rfl

/-- Evaluation lemma for `ssdepRateMinus`. -/
@[simp] theorem ssdepRateMinus_apply {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) :
    ssdepRateMinus n i = n (i + 1) * (1 - n i) * (1 - n (i - 1)) := rfl

/-- Local gradient potential `h_i(n) = n_i + n_{i-1} n_{i+1} - n_{i-1} n_i n_{i+1}` for the
SSDEP microscopic current. -/
@[expose] def ssdepPotential {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) : R :=
  n i + n (i - 1) * n (i + 1) - n (i - 1) * n i * n (i + 1)

/-- Definition lemma for `ssdepPotential`. -/
theorem ssdepPotential_def {R : Type*} [CommRing R] (n : ℤ → R) :
    ssdepPotential n = fun i ↦ n i + n (i - 1) * n (i + 1) - n (i - 1) * n i * n (i + 1) := rfl

/-- Evaluation lemma for `ssdepPotential`. -/
@[simp] theorem ssdepPotential_apply {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) :
    ssdepPotential n i = n i + n (i - 1) * n (i + 1) - n (i - 1) * n i * n (i + 1) := rfl

/-- Diffusivity `D(ρ) = 1 / (1 - ρ)^2` of the SSDEP. -/
@[expose] def ssdepDiffusivity (ρ : ℝ) : ℝ :=
  1 / (1 - ρ) ^ 2

/-- Definition lemma for `ssdepDiffusivity`. -/
theorem ssdepDiffusivity_def : ssdepDiffusivity = fun ρ ↦ 1 / (1 - ρ) ^ 2 := rfl

/-- Evaluation of `ssdepDiffusivity`. -/
@[simp] theorem ssdepDiffusivity_apply (ρ : ℝ) :
    ssdepDiffusivity ρ = 1 / (1 - ρ) ^ 2 := rfl

/-- Mobility `σ(ρ) = 2ρ(1 - 2ρ) / (1 - ρ)` of the SSDEP. -/
@[expose] def ssdepMobility (ρ : ℝ) : ℝ :=
  2 * ρ * (1 - 2 * ρ) / (1 - ρ)

/-- Definition lemma for `ssdepMobility`. -/
theorem ssdepMobility_def : ssdepMobility = fun ρ ↦ 2 * ρ * (1 - 2 * ρ) / (1 - ρ) := rfl

/-- Evaluation of `ssdepMobility`. -/
@[simp] theorem ssdepMobility_apply (ρ : ℝ) :
    ssdepMobility ρ = 2 * ρ * (1 - 2 * ρ) / (1 - ρ) := rfl

/-- Exact discrete gradient decomposition `r_i^+ - r_i^- = h_i(n) - h_{i+1}(n)` for the SSDEP
in any commutative ring `R`. -/
theorem ssdep_current_eq_sub_potential {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) :
    ssdepRatePlus n i - ssdepRateMinus n i = ssdepPotential n i - ssdepPotential n (i + 1) := by
  simp only [ssdepRatePlus_apply, ssdepRateMinus_apply, ssdepPotential_apply]
  have h1 : i + 1 - 1 = i := by omega
  have h2 : i + 1 + 1 = i + 2 := by omega
  rw [h1, h2]
  ring

/-- Verification of the SSDEP hopping rules on the lattice configuration illustrated in the
SSDEP schematic figure (`sites 0..15` occupied at `{2, 4, 6, 10, 13}`). -/
theorem fig1_ssdep_scheme_rates :
    let n : ℤ → ℤ := fun i ↦ if i ∈ ({2, 4, 6, 10, 13} : Finset ℤ) then 1 else 0
    ssdepRateMinus n 1 = 1 ∧ ssdepRatePlus n 2 = 0 ∧
      ssdepRateMinus n 3 = 0 ∧ ssdepRatePlus n 4 = 0 ∧
      ssdepRateMinus n 5 = 0 ∧ ssdepRatePlus n 6 = 1 ∧
      ssdepRateMinus n 9 = 1 ∧ ssdepRatePlus n 10 = 1 ∧
      ssdepRateMinus n 12 = 1 ∧ ssdepRatePlus n 13 = 1 := by
  intro n
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Local-equilibrium expectation of the SSDEP potential `h_i(n)`. -/
theorem ssdep_meanPotential (E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ) (ρ : ℝ) (i : ℤ)
    (hmean : ∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ)
    (h2 : E (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 1)) = ρ ^ 2 / (1 - ρ))
    (h3 : E (fun n : ℤ → ℝ ↦ n (i - 1) * n i * n (i + 1)) = 0)
    (hρ : ρ ≠ 1) :
    E (fun n : ℤ → ℝ ↦ ssdepPotential n i) = ρ / (1 - ρ) := by
  have hfun : (fun n : ℤ → ℝ ↦ ssdepPotential n i) =
      (fun n : ℤ → ℝ ↦ n i) + (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 1)) -
        (fun n : ℤ → ℝ ↦ n (i - 1) * n i * n (i + 1)) := by
    ext n
    simp [ssdepPotential_apply]
  rw [hfun, map_sub, map_add, hmean i, h2, h3]
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  field_simp [h1ρ]
  ring

/-- Local-equilibrium averages of the SSDEP potential and summed hopping rates. -/
theorem ssdep_eq_averages (E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ) (ρ : ℝ) (i : ℤ)
    (hmean : ∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ)
    (hexcl : ∀ (j : ℤ) (c : (ℤ → ℝ) → ℝ), E (fun n : ℤ → ℝ ↦ n j * n (j + 1) * c n) = 0)
    (h2 : ∀ j : ℤ, E (fun n : ℤ → ℝ ↦ n j * n (j + 2)) = ρ ^ 2 / (1 - ρ))
    (hρ : ρ ≠ 1) :
    E (fun n : ℤ → ℝ ↦ ssdepPotential n i) = ρ / (1 - ρ) ∧
      E (fun n : ℤ → ℝ ↦ ssdepRatePlus n i + ssdepRateMinus n i) = ssdepMobility ρ := by
  have hi2 : i - 1 + 2 = i + 1 := by omega
  have h2_shift : E (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 1)) = ρ ^ 2 / (1 - ρ) := by
    simpa [hi2] using h2 (i - 1)
  have h3_shift : E (fun n : ℤ → ℝ ↦ n (i - 1) * n i * n (i + 1)) = 0 := by
    have h0 : i - 1 + 1 = i := by omega
    simpa [h0] using hexcl (i - 1) (fun n ↦ n (i + 1))
  refine ⟨ssdep_meanPotential E ρ i hmean h2_shift h3_shift hρ, ?_⟩
  have hfun : (fun n : ℤ → ℝ ↦ ssdepRatePlus n i + ssdepRateMinus n i) =
      (fun n : ℤ → ℝ ↦ n i) + (fun n : ℤ → ℝ ↦ n (i + 1))
        - (fun n : ℤ → ℝ ↦ n i * n (i + 2)) - (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 1))
        - (fun n : ℤ → ℝ ↦ n i * n (i + 1) * (1 - n (i + 2)))
        - (fun n : ℤ → ℝ ↦ n i * n (i + 1) * (1 - n (i - 1))) := by
    ext n
    simp only [ssdepRatePlus_apply, ssdepRateMinus_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hadj1 : E (fun n : ℤ → ℝ ↦ n i * n (i + 1) * (1 - n (i + 2))) = 0 :=
    hexcl i (fun n ↦ 1 - n (i + 2))
  have hadj2 : E (fun n : ℤ → ℝ ↦ n i * n (i + 1) * (1 - n (i - 1))) = 0 :=
    hexcl i (fun n ↦ 1 - n (i - 1))
  rw [hfun, map_sub, map_sub, map_sub, map_sub, map_add,
    hmean i, hmean (i + 1), h2 i, h2_shift, hadj1, hadj2]
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [ssdepMobility_apply]
  field_simp [h1ρ]
  ring

/-- Derivative of the mean SSDEP potential `ρ ↦ ρ / (1 - ρ)` equals `ssdepDiffusivity ρ`. -/
theorem hasDerivAt_ssdep_meanPotential {ρ : ℝ} (hρ : ρ ≠ 1) :
    HasDerivAt (fun r ↦ r / (1 - r)) (ssdepDiffusivity ρ) ρ := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have hd := (hasDerivAt_id ρ).div ((hasDerivAt_id ρ).const_sub 1) h1ρ
  refine hd.congr_deriv ?_
  rw [ssdepDiffusivity_apply]
  simp only [id_eq]
  field_simp [h1ρ]
  ring

/-! ### 2. Symmetric Simple Triple Exclusion Process (SSTEP, `M = 3`) -/

/-- Rightward hopping rate `r_i^+ = n_i (1 - n_{i+1}) (1 - n_{i+2}) (1 - n_{i+3})` for SSTEP. -/
@[expose] def sstepRatePlus {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) : R :=
  n i * (1 - n (i + 1)) * (1 - n (i + 2)) * (1 - n (i + 3))

/-- Definition lemma for `sstepRatePlus`. -/
theorem sstepRatePlus_def {R : Type*} [CommRing R] (n : ℤ → R) :
    sstepRatePlus n = fun i ↦ n i * (1 - n (i + 1)) * (1 - n (i + 2)) * (1 - n (i + 3)) := rfl

/-- Evaluation lemma for `sstepRatePlus`. -/
@[simp] theorem sstepRatePlus_apply {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) :
    sstepRatePlus n i = n i * (1 - n (i + 1)) * (1 - n (i + 2)) * (1 - n (i + 3)) := rfl

/-- Leftward hopping rate `r_i^- = n_{i+1} (1 - n_i) (1 - n_{i-1}) (1 - n_{i-2})` for SSTEP. -/
@[expose] def sstepRateMinus {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) : R :=
  n (i + 1) * (1 - n i) * (1 - n (i - 1)) * (1 - n (i - 2))

/-- Definition lemma for `sstepRateMinus`. -/
theorem sstepRateMinus_def {R : Type*} [CommRing R] (n : ℤ → R) :
    sstepRateMinus n =
      fun i ↦ n (i + 1) * (1 - n i) * (1 - n (i - 1)) * (1 - n (i - 2)) := rfl

/-- Evaluation lemma for `sstepRateMinus`. -/
@[simp] theorem sstepRateMinus_apply {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) :
    sstepRateMinus n i = n (i + 1) * (1 - n i) * (1 - n (i - 1)) * (1 - n (i - 2)) := rfl

/-- Eleven-term local gradient potential `h_i(n)` for the SSTEP microscopic current. -/
@[expose] def sstepPotential {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) : R :=
  n i + n (i - 2) * n (i + 1) + n (i - 1) * n (i + 2) + n (i - 1) * n (i + 1)
    - n (i - 2) * n (i - 1) * n (i + 1) - n (i - 1) * n i * n (i + 2)
    - n (i - 2) * n i * n (i + 1) - n (i - 1) * n (i + 1) * n (i + 2)
    - n (i - 1) * n i * n (i + 1)
    + n (i - 2) * n (i - 1) * n i * n (i + 1)
    + n (i - 1) * n i * n (i + 1) * n (i + 2)

/-- Evaluation lemma for `sstepPotential`. -/
@[simp] theorem sstepPotential_apply {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) :
    sstepPotential n i =
      n i + n (i - 2) * n (i + 1) + n (i - 1) * n (i + 2) + n (i - 1) * n (i + 1)
        - n (i - 2) * n (i - 1) * n (i + 1) - n (i - 1) * n i * n (i + 2)
        - n (i - 2) * n i * n (i + 1) - n (i - 1) * n (i + 1) * n (i + 2)
        - n (i - 1) * n i * n (i + 1)
        + n (i - 2) * n (i - 1) * n i * n (i + 1)
        + n (i - 1) * n i * n (i + 1) * n (i + 2) := rfl

/-- Diffusivity `D(ρ) = 1 / (1 - 2ρ)^2` of the SSTEP (`M = 3`). -/
@[expose] def sstepDiffusivity (ρ : ℝ) : ℝ :=
  1 / (1 - 2 * ρ) ^ 2

/-- Definition lemma for `sstepDiffusivity`. -/
theorem sstepDiffusivity_def : sstepDiffusivity = fun ρ ↦ 1 / (1 - 2 * ρ) ^ 2 := rfl

/-- Evaluation of `sstepDiffusivity`. -/
@[simp] theorem sstepDiffusivity_apply (ρ : ℝ) :
    sstepDiffusivity ρ = 1 / (1 - 2 * ρ) ^ 2 := rfl

/-- Mobility `σ(ρ) = 2ρ(1 - 3ρ) / (1 - 2ρ)` of the SSTEP (`M = 3`). -/
@[expose] def sstepMobility (ρ : ℝ) : ℝ :=
  2 * ρ * (1 - 3 * ρ) / (1 - 2 * ρ)

/-- Definition lemma for `sstepMobility`. -/
theorem sstepMobility_def : sstepMobility = fun ρ ↦ 2 * ρ * (1 - 3 * ρ) / (1 - 2 * ρ) := rfl

/-- Evaluation of `sstepMobility`. -/
@[simp] theorem sstepMobility_apply (ρ : ℝ) :
    sstepMobility ρ = 2 * ρ * (1 - 3 * ρ) / (1 - 2 * ρ) := rfl

/-- Exact discrete gradient decomposition `r_i^+ - r_i^- = h_i(n) - h_{i+1}(n)` for the SSTEP
in any commutative ring `R`. -/
theorem sstep_current_eq_sub_potential {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) :
    sstepRatePlus n i - sstepRateMinus n i = sstepPotential n i - sstepPotential n (i + 1) := by
  simp only [sstepRatePlus_apply, sstepRateMinus_apply, sstepPotential_apply]
  have h1 : i + 1 - 2 = i - 1 := by omega
  have h2 : i + 1 - 1 = i := by omega
  have h3 : i + 1 + 1 = i + 2 := by omega
  have h4 : i + 1 + 2 = i + 3 := by omega
  rw [h1, h2, h3, h4]
  ring

/-- Verification of the SSTEP hopping rules on the lattice configuration illustrated in the
SSTEP schematic figure (`sites 0..19` occupied at `{0, 4, 9, 12, 15, 19}`). -/
theorem fig2_sstep_scheme_rates :
    let n : ℤ → ℤ := fun i ↦ if i ∈ ({0, 4, 9, 12, 15, 19} : Finset ℤ) then 1 else 0
    sstepRatePlus n 0 = 1 ∧ sstepRateMinus n 3 = 1 ∧ sstepRatePlus n 4 = 1 ∧
      sstepRateMinus n 8 = 1 ∧ sstepRatePlus n 9 = 0 ∧
      sstepRateMinus n 11 = 0 ∧ sstepRatePlus n 12 = 0 ∧
      sstepRateMinus n 14 = 0 ∧ sstepRatePlus n 15 = 1 ∧ sstepRateMinus n 18 = 1 := by
  intro n
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- Local-equilibrium averages of the SSTEP potential and summed hopping rates. -/
theorem sstep_eq_averages (E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ) (ρ : ℝ) (i : ℤ)
    (hmean : ∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ)
    (hexcl : ∀ (j d : ℤ), 1 ≤ d → d ≤ 2 → ∀ (c : (ℤ → ℝ) → ℝ),
      E (fun n : ℤ → ℝ ↦ n j * n (j + d) * c n) = 0)
    (h3 : ∀ j : ℤ, E (fun n : ℤ → ℝ ↦ n j * n (j + 3)) = ρ ^ 2 / (1 - 2 * ρ))
    (hρ : 1 - 2 * ρ ≠ 0) :
    E (fun n : ℤ → ℝ ↦ sstepPotential n i) = ρ / (1 - 2 * ρ) ∧
      E (fun n : ℤ → ℝ ↦ sstepRatePlus n i + sstepRateMinus n i) = sstepMobility ρ := by
  have hz (j d : ℤ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (c : (ℤ → ℝ) → ℝ) :
      E (fun n : ℤ → ℝ ↦ n j * n (j + d) * c n) = 0 := hexcl j d hd1 hd2 c
  have h3_1 : E (fun n : ℤ → ℝ ↦ n (i - 2) * n (i + 1)) = ρ ^ 2 / (1 - 2 * ρ) := by
    have hidx : i - 2 + 3 = i + 1 := by omega
    simpa [hidx] using h3 (i - 2)
  have h3_2 : E (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 2)) = ρ ^ 2 / (1 - 2 * ρ) := by
    have hidx : i - 1 + 3 = i + 2 := by omega
    simpa [hidx] using h3 (i - 1)
  have hpot_split : (fun n : ℤ → ℝ ↦ sstepPotential n i) =
      (fun n : ℤ → ℝ ↦ n i) + (fun n : ℤ → ℝ ↦ n (i - 2) * n (i + 1)) +
        (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 2))
        + (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 1) * 1)
        - (fun n : ℤ → ℝ ↦ n (i - 2) * n (i - 1) * n (i + 1))
        - (fun n : ℤ → ℝ ↦ n (i - 1) * n i * n (i + 2))
        - (fun n : ℤ → ℝ ↦ n (i - 2) * n i * n (i + 1))
        - (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 1) * n (i + 2))
        - (fun n : ℤ → ℝ ↦ n (i - 1) * n i * n (i + 1))
        + (fun n : ℤ → ℝ ↦ n (i - 2) * n (i - 1) * (n i * n (i + 1)))
        + (fun n : ℤ → ℝ ↦ n (i - 1) * n i * (n (i + 1) * n (i + 2))) := by
    ext n
    simp only [sstepPotential_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have e1 : E (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 1) * 1) = 0 := by
    have hidx : i - 1 + 2 = i + 1 := by omega
    simpa [hidx] using hz (i - 1) 2 (by omega) (by omega) (fun _ ↦ 1)
  have e2 : E (fun n : ℤ → ℝ ↦ n (i - 2) * n (i - 1) * n (i + 1)) = 0 := by
    have hidx : i - 2 + 1 = i - 1 := by omega
    simpa [hidx] using hz (i - 2) 1 (by omega) (by omega) (fun n ↦ n (i + 1))
  have e3 : E (fun n : ℤ → ℝ ↦ n (i - 1) * n i * n (i + 2)) = 0 := by
    have hidx : i - 1 + 1 = i := by omega
    simpa [hidx] using hz (i - 1) 1 (by omega) (by omega) (fun n ↦ n (i + 2))
  have e4 : E (fun n : ℤ → ℝ ↦ n (i - 2) * n i * n (i + 1)) = 0 := by
    have hidx : i - 2 + 2 = i := by omega
    simpa [hidx] using hz (i - 2) 2 (by omega) (by omega) (fun n ↦ n (i + 1))
  have e5 : E (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 1) * n (i + 2)) = 0 := by
    have hidx : i - 1 + 2 = i + 1 := by omega
    simpa [hidx] using hz (i - 1) 2 (by omega) (by omega) (fun n ↦ n (i + 2))
  have e6 : E (fun n : ℤ → ℝ ↦ n (i - 1) * n i * n (i + 1)) = 0 := by
    have hidx : i - 1 + 1 = i := by omega
    simpa [hidx] using hz (i - 1) 1 (by omega) (by omega) (fun n ↦ n (i + 1))
  have e7 : E (fun n : ℤ → ℝ ↦ n (i - 2) * n (i - 1) * (n i * n (i + 1))) = 0 := by
    have hidx : i - 2 + 1 = i - 1 := by omega
    simpa [hidx] using hz (i - 2) 1 (by omega) (by omega) (fun n ↦ n i * n (i + 1))
  have e8 : E (fun n : ℤ → ℝ ↦ n (i - 1) * n i * (n (i + 1) * n (i + 2))) = 0 := by
    have hidx : i - 1 + 1 = i := by omega
    simpa [hidx] using hz (i - 1) 1 (by omega) (by omega) (fun n ↦ n (i + 1) * n (i + 2))
  have hrate_split : (fun n : ℤ → ℝ ↦ sstepRatePlus n i + sstepRateMinus n i) =
      (fun n : ℤ → ℝ ↦ n i) + (fun n : ℤ → ℝ ↦ n (i + 1))
        - (fun n : ℤ → ℝ ↦ n i * n (i + 3)) - (fun n : ℤ → ℝ ↦ n (i - 2) * n (i + 1))
        - (fun n : ℤ → ℝ ↦ n i * n (i + 1) * ((1 - n (i + 2)) * (1 - n (i + 3))))
        - (fun n : ℤ → ℝ ↦ n i * n (i + 2) * (1 - n (i + 3)))
        - (fun n : ℤ → ℝ ↦ n i * n (i + 1) * ((1 - n (i - 1)) * (1 - n (i - 2))))
        - (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 1) * (1 - n (i - 2))) := by
    ext n
    simp only [sstepRatePlus_apply, sstepRateMinus_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have r1 : E (fun n : ℤ → ℝ ↦ n i * n (i + 1) * ((1 - n (i + 2)) * (1 - n (i + 3)))) = 0 :=
    hz i 1 (by omega) (by omega) _
  have r2 : E (fun n : ℤ → ℝ ↦ n i * n (i + 2) * (1 - n (i + 3))) = 0 :=
    hz i 2 (by omega) (by omega) _
  have r3 : E (fun n : ℤ → ℝ ↦ n i * n (i + 1) * ((1 - n (i - 1)) * (1 - n (i - 2)))) = 0 :=
    hz i 1 (by omega) (by omega) _
  have r4 : E (fun n : ℤ → ℝ ↦ n (i - 1) * n (i + 1) * (1 - n (i - 2))) = 0 := by
    have hidx : i - 1 + 2 = i + 1 := by omega
    simpa [hidx] using hz (i - 1) 2 (by omega) (by omega) (fun n ↦ 1 - n (i - 2))
  refine ⟨?_, ?_⟩
  · rw [hpot_split, map_add, map_add, map_sub, map_sub, map_sub, map_sub, map_sub,
      map_add, map_add, map_add, hmean i, h3_1, h3_2, e1, e2, e3, e4, e5, e6, e7, e8]
    apply mul_right_cancel₀ hρ
    simp only [add_mul, add_zero, sub_zero, div_mul_cancel₀ _ hρ]
    ring
  · rw [hrate_split, map_sub, map_sub, map_sub, map_sub, map_sub, map_sub, map_add,
      hmean i, hmean (i + 1), h3 i, h3_1, r1, r2, r3, r4, sstepMobility_apply]
    apply mul_right_cancel₀ hρ
    simp only [add_mul, sub_mul, sub_zero, div_mul_cancel₀ _ hρ]
    ring

/-- Derivative of the mean SSTEP potential `ρ ↦ ρ / (1 - 2ρ)` equals `sstepDiffusivity ρ`. -/
theorem hasDerivAt_sstep_meanPotential {ρ : ℝ} (hρ : 1 - 2 * ρ ≠ 0) :
    HasDerivAt (fun r ↦ r / (1 - 2 * r)) (sstepDiffusivity ρ) ρ := by
  have hd := (hasDerivAt_id ρ).div (((hasDerivAt_id ρ).const_mul 2).const_sub 1) hρ
  refine hd.congr_deriv ?_
  rw [sstepDiffusivity_apply]
  simp only [id_eq]
  apply mul_right_cancel₀ (pow_ne_zero 2 hρ)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hρ), div_mul_cancel₀ _ (pow_ne_zero 2 hρ)]
  ring

/-! ### 3. General Symmetric Simple Multiple Exclusion Process (SSMEP, `M ≥ 1`) -/

/-- Rightward hopping rate `r_i^+ = n_i ∏_{k=1}^M (1 - n_{i+k})` for SSMEP of range `M`. -/
@[expose] def ssmepRatePlus {R : Type*} [CommRing R] (M : ℕ) (n : ℤ → R) (i : ℤ) : R :=
  n i * ∏ k ∈ Finset.Icc 1 M, (1 - n (i + (k : ℤ)))

/-- Definition lemma for `ssmepRatePlus`. -/
theorem ssmepRatePlus_def {R : Type*} [CommRing R] (M : ℕ) (n : ℤ → R) :
    ssmepRatePlus M n = fun i ↦ n i * ∏ k ∈ Finset.Icc 1 M, (1 - n (i + (k : ℤ))) := rfl

/-- Evaluation lemma for `ssmepRatePlus`. -/
@[simp] theorem ssmepRatePlus_apply {R : Type*} [CommRing R] (M : ℕ) (n : ℤ → R) (i : ℤ) :
    ssmepRatePlus M n i = n i * ∏ k ∈ Finset.Icc 1 M, (1 - n (i + (k : ℤ))) := rfl

/-- Leftward hopping rate `r_i^- = n_{i+1} ∏_{k=0}^{M-1} (1 - n_{i-k})` for SSMEP of range `M`. -/
@[expose] def ssmepRateMinus {R : Type*} [CommRing R] (M : ℕ) (n : ℤ → R) (i : ℤ) : R :=
  n (i + 1) * ∏ k ∈ Finset.range M, (1 - n (i - (k : ℤ)))

/-- Definition lemma for `ssmepRateMinus`. -/
theorem ssmepRateMinus_def {R : Type*} [CommRing R] (M : ℕ) (n : ℤ → R) :
    ssmepRateMinus M n = fun i ↦ n (i + 1) * ∏ k ∈ Finset.range M, (1 - n (i - (k : ℤ))) := rfl

/-- Evaluation lemma for `ssmepRateMinus`. -/
@[simp] theorem ssmepRateMinus_apply {R : Type*} [CommRing R] (M : ℕ) (n : ℤ → R) (i : ℤ) :
    ssmepRateMinus M n i = n (i + 1) * ∏ k ∈ Finset.range M, (1 - n (i - (k : ℤ))) := rfl

/-- Local gradient potential `h_i(n)` for general SSMEP of hard-core range `M`. -/
@[expose] def ssmepPotential {R : Type*} [CommRing R] (M : ℕ) (n : ℤ → R) (i : ℤ) : R :=
  n i + ∑ m ∈ Finset.Icc 2 M, ∑ a ∈ Finset.Icc 1 (m - 1),
    n (i - a) * n (i - a + m) * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i - a + b))

/-- Evaluation lemma for `ssmepPotential`. -/
@[simp] theorem ssmepPotential_apply {R : Type*} [CommRing R] (M : ℕ) (n : ℤ → R) (i : ℤ) :
    ssmepPotential M n i =
      n i + ∑ m ∈ Finset.Icc 2 M, ∑ a ∈ Finset.Icc 1 (m - 1),
        n (i - a) * n (i - a + m) * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i - a + b)) := rfl

/-- Diffusivity `D(ρ) = 1 / [1 - (M - 1)ρ]^2` of the SSMEP. -/
@[expose] def ssmepDiffusivity (M : ℕ) (ρ : ℝ) : ℝ :=
  1 / (1 - ((M : ℝ) - 1) * ρ) ^ 2

/-- Definition lemma for `ssmepDiffusivity`. -/
theorem ssmepDiffusivity_def (M : ℕ) :
    ssmepDiffusivity M = fun ρ ↦ 1 / (1 - ((M : ℝ) - 1) * ρ) ^ 2 := rfl

/-- Evaluation of `ssmepDiffusivity`. -/
@[simp] theorem ssmepDiffusivity_apply (M : ℕ) (ρ : ℝ) :
    ssmepDiffusivity M ρ = 1 / (1 - ((M : ℝ) - 1) * ρ) ^ 2 := rfl

/-- Mobility `σ(ρ) = 2ρ(1 - Mρ) / [1 - (M - 1)ρ]` of the SSMEP. -/
@[expose] def ssmepMobility (M : ℕ) (ρ : ℝ) : ℝ :=
  2 * ρ * (1 - (M : ℝ) * ρ) / (1 - ((M : ℝ) - 1) * ρ)

/-- Definition lemma for `ssmepMobility`. -/
theorem ssmepMobility_def (M : ℕ) :
    ssmepMobility M = fun ρ ↦ 2 * ρ * (1 - (M : ℝ) * ρ) / (1 - ((M : ℝ) - 1) * ρ) := rfl

/-- Evaluation of `ssmepMobility`. -/
@[simp] theorem ssmepMobility_apply (M : ℕ) (ρ : ℝ) :
    ssmepMobility M ρ = 2 * ρ * (1 - (M : ℝ) * ρ) / (1 - ((M : ℝ) - 1) * ρ) := rfl

private theorem prod_Icc_sub_one_telescope {R : Type*} [CommRing R] (f : ℕ → R) (M : ℕ) :
    1 - ∏ k ∈ Finset.Icc 1 M, (1 - f k) =
      ∑ m ∈ Finset.Icc 1 M, f m * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - f b) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have htop : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [htop, Finset.prod_insert hmem, Finset.sum_insert hmem, Nat.add_sub_cancel]
    calc
      1 - (1 - f (M + 1)) * ∏ x ∈ Finset.Icc 1 M, (1 - f x)
        = (1 - ∏ x ∈ Finset.Icc 1 M, (1 - f x)) +
            f (M + 1) * ∏ x ∈ Finset.Icc 1 M, (1 - f x) := by ring
      _ = f (M + 1) * ∏ b ∈ Finset.Icc 1 M, (1 - f b) +
            ∑ m ∈ Finset.Icc 1 M, f m * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - f b) := by
          rw [ih]; ring

private theorem prod_range_sub_one_telescope {R : Type*} [CommRing R] (f : ℕ → R) (M : ℕ) :
    1 - ∏ k ∈ Finset.range M, (1 - f k) =
      ∑ k ∈ Finset.range M, f k * ∏ r ∈ Finset.range k, (1 - f r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    calc
      1 - (∏ k ∈ Finset.range M, (1 - f k)) * (1 - f M)
        = (1 - ∏ k ∈ Finset.range M, (1 - f k)) +
            f M * ∏ r ∈ Finset.range M, (1 - f r) := by ring
      _ = (∑ k ∈ Finset.range M, f k * ∏ r ∈ Finset.range k, (1 - f r)) +
            f M * ∏ r ∈ Finset.range M, (1 - f r) := by rw [ih]

private theorem ssmep_inner_telescope {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ)
    {m : ℕ} (hm : 2 ≤ m) :
    (∑ a ∈ Finset.Icc 1 (m - 1),
        n (i - a) * n (i - a + m) * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i - a + b))) -
      (∑ a ∈ Finset.Icc 1 (m - 1),
        n (i + 1 - a) * n (i + 1 - a + m) *
          ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i + 1 - a + b))) =
    n (i - ((m - 1 : ℕ) : ℤ)) * n (i + 1) *
        ∏ r ∈ Finset.range (m - 1), (1 - n (i - (r : ℤ))) -
      n i * n (i + (m : ℤ)) * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i + (b : ℤ))) := by
  set T : ℤ → R := fun j ↦
    n j * n (j + (m : ℤ)) * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (j + (b : ℤ)))
  have h1 : ∑ a ∈ Finset.Icc 1 (m - 1), T (i - (a : ℤ)) =
      (∑ a ∈ Finset.Icc 1 (m - 2), T (i - (a : ℤ))) + T (i - ((m - 1 : ℕ) : ℤ)) := by
    have hsplit : Finset.Icc 1 (m - 1) = insert (m - 1) (Finset.Icc 1 (m - 2)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : m - 1 ∉ Finset.Icc 1 (m - 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hmem, add_comm]
  have h2 : ∑ a ∈ Finset.Icc 1 (m - 1), T (i + 1 - (a : ℤ)) =
      T i + ∑ a ∈ Finset.Icc 1 (m - 2), T (i - (a : ℤ)) := by
    have hsplit : Finset.Icc 1 (m - 1) = insert 1 (Finset.Icc 2 (m - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : (1 : ℕ) ∉ Finset.Icc 2 (m - 1) := by simp
    rw [hsplit, Finset.sum_insert hmem]
    congr 1
    · congr 1
      omega
    · refine Finset.sum_nbij (fun a ↦ a - 1) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_Icc] at ha ⊢
        omega
      · intro a₁ ha₁ a₂ ha₂ h
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
        dsimp only at h
        omega
      · intro b hb
        simp only [Finset.mem_coe, Finset.mem_Icc] at hb
        exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        congr 1
        omega
  have htop_eq : T (i - ((m - 1 : ℕ) : ℤ)) =
      n (i - ((m - 1 : ℕ) : ℤ)) * n (i + 1) *
        ∏ r ∈ Finset.range (m - 1), (1 - n (i - (r : ℤ))) := by
    dsimp [T]
    have hidx : i - ((m - 1 : ℕ) : ℤ) + (m : ℤ) = i + 1 := by omega
    rw [hidx]
    congr 1
    refine Finset.prod_nbij (fun b ↦ m - 1 - b) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢
      omega
    · intro b₁ hb₁ b₂ hb₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂
      dsimp only at h
      omega
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_range] at hr
      exact ⟨m - 1 - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      congr 2
      omega
  change (∑ a ∈ Finset.Icc 1 (m - 1), T (i - (a : ℤ))) -
      (∑ a ∈ Finset.Icc 1 (m - 1), T (i + 1 - (a : ℤ))) = _
  rw [h1, h2, htop_eq]
  dsimp [T]
  ring

/-- Exact discrete gradient decomposition `r_i^+ - r_i^- = h_i(n) - h_{i+1}(n)` for general
SSMEP of hard-core range `M ≥ 1` in any commutative ring `R`. -/
theorem ssmep_current_eq_sub_potential {R : Type*} [CommRing R] (M : ℕ) (hM : 1 ≤ M)
    (n : ℤ → R) (i : ℤ) :
    ssmepRatePlus M n i - ssmepRateMinus M n i =
      ssmepPotential M n i - ssmepPotential M n (i + 1) := by
  have hplus_eq : n i - ssmepRatePlus M n i =
      n i * n (i + 1) + ∑ m ∈ Finset.Icc 2 M,
        n i * n (i + (m : ℤ)) * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i + (b : ℤ))) := by
    rw [ssmepRatePlus_apply]
    have htel := congrArg (fun x ↦ n i * x)
      (prod_Icc_sub_one_telescope (fun k ↦ n (i + (k : ℤ))) M)
    have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : (1 : ℕ) ∉ Finset.Icc 2 M := by simp
    rw [hsplit, Finset.sum_insert hmem] at htel
    simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
      Finset.prod_empty, mul_one, Nat.cast_one] at htel
    rw [← hsplit] at htel
    calc
      n i - n i * ∏ k ∈ Finset.Icc 1 M, (1 - n (i + (k : ℤ)))
        = n i * (1 - ∏ k ∈ Finset.Icc 1 M, (1 - n (i + (k : ℤ)))) := by ring
      _ = n i * (n (i + 1) +
            ∑ m ∈ Finset.Icc 2 M,
              n (i + (m : ℤ)) * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i + (b : ℤ)))) := htel
      _ = n i * n (i + 1) + ∑ m ∈ Finset.Icc 2 M,
            n i * n (i + (m : ℤ)) * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i + (b : ℤ))) := by
          rw [mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hminus_eq : n (i + 1) - ssmepRateMinus M n i =
      n (i + 1) * n i + ∑ m ∈ Finset.Icc 2 M,
        n (i - ((m - 1 : ℕ) : ℤ)) * n (i + 1) *
          ∏ r ∈ Finset.range (m - 1), (1 - n (i - (r : ℤ))) := by
    rw [ssmepRateMinus_apply]
    have htel := congrArg (fun x ↦ n (i + 1) * x)
      (prod_range_sub_one_telescope (fun k ↦ n (i - (k : ℤ))) M)
    have hM0 : M = (M - 1) + 1 := by omega
    rw [hM0, Finset.sum_range_succ'] at htel
    simp only [Nat.cast_zero, sub_zero, Finset.range_zero, Finset.prod_empty, mul_one] at htel
    have hshift : ∑ k ∈ Finset.range (M - 1),
        n (i - ((k + 1 : ℕ) : ℤ)) * ∏ r ∈ Finset.range (k + 1), (1 - n (i - (r : ℤ))) =
        ∑ m ∈ Finset.Icc 2 M,
          n (i - ((m - 1 : ℕ) : ℤ)) * ∏ r ∈ Finset.range (m - 1), (1 - n (i - (r : ℤ))) := by
      refine Finset.sum_nbij (fun k ↦ k + 2) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ _ k₂ _ h
        dsimp only at h
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨m - 2, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
      · intro k _
        have hidx : k + 2 - 1 = k + 1 := by omega
        rw [hidx]
    rw [hshift, ← hM0] at htel
    calc
      n (i + 1) - n (i + 1) * ∏ k ∈ Finset.range M, (1 - n (i - (k : ℤ)))
        = n (i + 1) * (1 - ∏ k ∈ Finset.range M, (1 - n (i - (k : ℤ)))) := by ring
      _ = n (i + 1) * ((∑ m ∈ Finset.Icc 2 M,
              n (i - ((m - 1 : ℕ) : ℤ)) * ∏ r ∈ Finset.range (m - 1), (1 - n (i - (r : ℤ)))) +
            n i) := htel
      _ = n (i + 1) * n i + ∑ m ∈ Finset.Icc 2 M,
            n (i - ((m - 1 : ℕ) : ℤ)) * n (i + 1) *
              ∏ r ∈ Finset.range (m - 1), (1 - n (i - (r : ℤ))) := by
          rw [mul_add, Finset.mul_sum, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hsum :
      (∑ m ∈ Finset.Icc 2 M, ∑ a ∈ Finset.Icc 1 (m - 1),
        n (i - (a : ℤ)) * n (i - (a : ℤ) + (m : ℤ)) *
          ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i - (a : ℤ) + (b : ℤ)))) -
      (∑ m ∈ Finset.Icc 2 M, ∑ a ∈ Finset.Icc 1 (m - 1),
        n (i + 1 - (a : ℤ)) * n (i + 1 - (a : ℤ) + (m : ℤ)) *
          ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i + 1 - (a : ℤ) + (b : ℤ)))) =
      ∑ m ∈ Finset.Icc 2 M,
        (n (i - ((m - 1 : ℕ) : ℤ)) * n (i + 1) *
            ∏ r ∈ Finset.range (m - 1), (1 - n (i - (r : ℤ))) -
          n i * n (i + (m : ℤ)) * ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i + (b : ℤ)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Icc] at hm
    exact ssmep_inner_telescope n i hm.1
  calc
    ssmepRatePlus M n i - ssmepRateMinus M n i
      = (n i - (n i - ssmepRatePlus M n i)) -
          (n (i + 1) - (n (i + 1) - ssmepRateMinus M n i)) := by ring
    _ = (n i - n (i + 1)) +
          ∑ m ∈ Finset.Icc 2 M,
            (n (i - ((m - 1 : ℕ) : ℤ)) * n (i + 1) *
                ∏ r ∈ Finset.range (m - 1), (1 - n (i - (r : ℤ))) -
              n i * n (i + (m : ℤ)) *
                ∏ b ∈ Finset.Icc 1 (m - 1), (1 - n (i + (b : ℤ)))) := by
        rw [hplus_eq, hminus_eq, Finset.sum_sub_distrib]
        ring
    _ = ssmepPotential M n i - ssmepPotential M n (i + 1) := by
        simp only [ssmepPotential_apply]
        rw [← hsum]
        ring

/-- SSMEP with range `M = 2` reduces identically to SSDEP (`ssdepRatePlus`, `ssdepRateMinus`,
`ssdepPotential`, `ssdepDiffusivity`, and `ssdepMobility`). -/
theorem ssmep_two_eq_ssdep {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) (ρ : ℝ) :
    ssmepRatePlus 2 n i = ssdepRatePlus n i ∧
      ssmepRateMinus 2 n i = ssdepRateMinus n i ∧
      ssmepPotential 2 n i = ssdepPotential n i ∧
      ssmepDiffusivity 2 ρ = ssdepDiffusivity ρ ∧
      ssmepMobility 2 ρ = ssdepMobility ρ := by
  have h12 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hr2 : Finset.range 2 = {0, 1} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ssmepRatePlus_apply, ssdepRatePlus_apply, h12, Finset.prod_insert, mul_assoc]
  · simp [ssmepRateMinus_apply, ssdepRateMinus_apply, hr2, Finset.prod_insert, mul_assoc]
  · simp [ssmepPotential_apply, ssdepPotential_apply]
    ring
  · simp [ssmepDiffusivity_apply, ssdepDiffusivity_apply]; norm_num
  · simp [ssmepMobility_apply, ssdepMobility_apply]; norm_num

/-- SSMEP with range `M = 3` reduces identically to SSTEP (`sstepRatePlus`, `sstepRateMinus`,
`sstepPotential`, `sstepDiffusivity`, and `sstepMobility`). -/
theorem ssmep_three_eq_sstep {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) (ρ : ℝ) :
    ssmepRatePlus 3 n i = sstepRatePlus n i ∧
      ssmepRateMinus 3 n i = sstepRateMinus n i ∧
      ssmepPotential 3 n i = sstepPotential n i ∧
      ssmepDiffusivity 3 ρ = sstepDiffusivity ρ ∧
      ssmepMobility 3 ρ = sstepMobility ρ := by
  have h13 : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  have hr3 : Finset.range 3 = {0, 1, 2} := by decide
  have h23 : Finset.Icc (2 : ℕ) 3 = {2, 3} := by decide
  have h12 : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ssmepRatePlus_apply, sstepRatePlus_apply, h13, Finset.prod_insert, mul_assoc]
  · simp [ssmepRateMinus_apply, sstepRateMinus_apply, hr3, Finset.prod_insert, mul_assoc]
  · simp [ssmepPotential_apply, sstepPotential_apply, h23, h12]
    ring
  · simp [ssmepDiffusivity_apply, sstepDiffusivity_apply]; norm_num
  · simp [ssmepMobility_apply, sstepMobility_apply]; norm_num

/-- Explicit fluctuation–dissipation relation `2 D(ρ) = σ(ρ) f''(ρ)` from Table 1 for the
Symmetric Simple Exclusion Process (`M = 1`, `f''(ρ) = 1 / (ρ(1 - ρ))`) and Symmetric Simple Double
Exclusion Process (`f''(ρ) = 1 / (ρ(1 - ρ)(1 - 2ρ))`). -/
theorem table1_fdr_ssep_and_ssdep {ρ : ℝ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) (h2 : 1 - 2 * ρ ≠ 0) :
    2 * ssmepDiffusivity 1 ρ = ssmepMobility 1 ρ * (1 / (ρ * (1 - ρ))) ∧
      2 * ssdepDiffusivity ρ = ssdepMobility ρ * (1 / (ρ * (1 - ρ) * (1 - 2 * ρ))) := by
  have h1' : 1 - ρ ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [ssmepDiffusivity_apply, ssmepMobility_apply, ssdepDiffusivity_apply, ssdepMobility_apply]
  norm_num
  refine ⟨?_, ?_⟩
  · field_simp [h0, h1']
  · field_simp [h0, h1', h2]

end Papers.arxiv_2601_02319
