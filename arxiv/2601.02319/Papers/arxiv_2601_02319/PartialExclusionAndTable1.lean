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

public import Papers.arxiv_2601_02319.LatticeExclusion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Partial Exclusion, Non-Gradient Counterexample, and Table 1 Models (`arXiv:2601.02319v1`)

This module formalizes Section 2.3 and Table 1 of Saha, Jangid, Arnoulx de Pirey, Klamser, and
Sadhu (`arXiv:2601.02319v1`):

- **Symmetric Simple Partial Exclusion Process (SSPEP)**: `sspepRatePlus`, `sspepRateMinus`,
  `sspepPotential`, `sspepDiffusivity`, `sspepMobility`, `sspep_current_eq_sub_potential`,
  `sspep_eq_averages`, `sspep_one_eq_ssep`, and `fig3_sspep_scheme_rates`.
- **Non-gradient constant-rate partial exclusion**: `constantRatePartialExclusion_not_gradient`
  exhibits an explicit `N = 2` configuration on `ZMod 3` with nonzero net cyclic current, ruling
  out any discrete gradient potential.
- **Symmetric Simple Inclusion Process (SSIP)**, **Zero Range Process (ZRP)**, and
  **Kipnis–Marchioro–Presutti (KMP)** heat conduction model: `ssip_current_eq_sub_potential`,
  `ssip_transport`, `zrp_current_eq_sub_potential`, `zrp_transport`, `kmpTransferMean`,
  `kmpTransferSecondMoment`, `kmp_transport`, and `table1_models_nonvacuous`.

## Source correspondence (`manuscript.tex`, `arXiv:2601.02319v1`)

- Section 1, Table 1 (`tab:trans_params`): ZRP, SSEP, SSMEP, SSPEP, SSIP, and KMP diffusivity
  and mobility formulas.
- Section 2.3 (`fig:sshep_scheme`): `eq:sspep_rgt_lft_rate`, `N = 2` hopping rates, local
  equilibrium averages, and constant-rate non-gradient counterexample.

## Formalization Notes

None.

## Axioms

All results are proved unconditionally using only the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

namespace Papers.arxiv_2601_02319

/-! ### 1. Symmetric Simple Partial Exclusion Process (SSPEP) -/

/-- Rightward hopping rate `r_i^+ = n_i (N - n_{i+1})` for SSPEP with capacity `N`. -/
@[expose] def sspepRatePlus {R : Type*} [CommRing R] (N : R) (n : ℤ → R) (i : ℤ) : R :=
  n i * (N - n (i + 1))

/-- Definition lemma for `sspepRatePlus`. -/
theorem sspepRatePlus_def {R : Type*} [CommRing R] (N : R) (n : ℤ → R) :
    sspepRatePlus N n = fun i ↦ n i * (N - n (i + 1)) := rfl

/-- Evaluation lemma for `sspepRatePlus`. -/
@[simp] theorem sspepRatePlus_apply {R : Type*} [CommRing R] (N : R) (n : ℤ → R) (i : ℤ) :
    sspepRatePlus N n i = n i * (N - n (i + 1)) := rfl

/-- Leftward hopping rate `r_i^- = n_{i+1} (N - n_i)` for SSPEP with capacity `N`. -/
@[expose] def sspepRateMinus {R : Type*} [CommRing R] (N : R) (n : ℤ → R) (i : ℤ) : R :=
  n (i + 1) * (N - n i)

/-- Definition lemma for `sspepRateMinus`. -/
theorem sspepRateMinus_def {R : Type*} [CommRing R] (N : R) (n : ℤ → R) :
    sspepRateMinus N n = fun i ↦ n (i + 1) * (N - n i) := rfl

/-- Evaluation lemma for `sspepRateMinus`. -/
@[simp] theorem sspepRateMinus_apply {R : Type*} [CommRing R] (N : R) (n : ℤ → R) (i : ℤ) :
    sspepRateMinus N n i = n (i + 1) * (N - n i) := rfl

/-- Local gradient potential `h_i(n) = N n_i` for SSPEP with capacity `N`. -/
@[expose] def sspepPotential {R : Type*} [CommRing R] (N : R) (n : ℤ → R) (i : ℤ) : R :=
  N * n i

/-- Definition lemma for `sspepPotential`. -/
theorem sspepPotential_def {R : Type*} [CommRing R] (N : R) (n : ℤ → R) :
    sspepPotential N n = fun i ↦ N * n i := rfl

/-- Evaluation lemma for `sspepPotential`. -/
@[simp] theorem sspepPotential_apply {R : Type*} [CommRing R] (N : R) (n : ℤ → R) (i : ℤ) :
    sspepPotential N n i = N * n i := rfl

/-- Diffusivity `D(ρ) = N` of the SSPEP. -/
@[expose] def sspepDiffusivity (N : ℝ) : ℝ :=
  N

/-- Definition lemma for `sspepDiffusivity`. -/
theorem sspepDiffusivity_def : sspepDiffusivity = fun N ↦ N := rfl

/-- Evaluation of `sspepDiffusivity`. -/
@[simp] theorem sspepDiffusivity_apply (N : ℝ) :
    sspepDiffusivity N = N := rfl

/-- Mobility `σ(ρ) = 2ρ(N - ρ)` of the SSPEP. -/
@[expose] def sspepMobility (N ρ : ℝ) : ℝ :=
  2 * ρ * (N - ρ)

/-- Definition lemma for `sspepMobility`. -/
theorem sspepMobility_def : sspepMobility = fun N ρ ↦ 2 * ρ * (N - ρ) := rfl

/-- Evaluation of `sspepMobility`. -/
@[simp] theorem sspepMobility_apply (N ρ : ℝ) :
    sspepMobility N ρ = 2 * ρ * (N - ρ) := rfl

/-- Exact discrete gradient decomposition `r_i^+ - r_i^- = h_i(n) - h_{i+1}(n)` for SSPEP. -/
theorem sspep_current_eq_sub_potential {R : Type*} [CommRing R] (N : R) (n : ℤ → R) (i : ℤ) :
    sspepRatePlus N n i - sspepRateMinus N n i =
      sspepPotential N n i - sspepPotential N n (i + 1) := by
  simp only [sspepRatePlus_apply, sspepRateMinus_apply, sspepPotential_apply]
  ring

/-- Verification of the `N = 2` SSPEP bond hopping rates on the configuration illustrated in the
SSPEP schematic figure (`n = [0, 1, 2, 0, 1, 0, 2, 1, 2, 1, 1]` on sites `0..10`). -/
theorem fig3_sspep_scheme_rates :
    let occ : Fin 11 → ℤ := ![0, 1, 2, 0, 1, 0, 2, 1, 2, 1, 1]
    let n : ℤ → ℤ := fun i ↦ if 0 ≤ i ∧ i < 11 then occ (Fin.ofNat 11 i.toNat) else 0
    sspepRateMinus 2 n 0 = 2 ∧ sspepRatePlus 2 n 1 = 0 ∧
      sspepRateMinus 2 n 1 = 2 ∧ sspepRatePlus 2 n 2 = 4 ∧
      sspepRateMinus 2 n 5 = 4 ∧ sspepRatePlus 2 n 6 = 2 ∧
      sspepRateMinus 2 n 8 = 0 ∧ sspepRatePlus 2 n 9 = 1 := by
  intro occ n
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Local-equilibrium averages and diffusivity derivative for SSPEP. -/
theorem sspep_eq_averages (E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ) (N ρ : ℝ) (i : ℤ)
    (hmean : ∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ)
    (hprod : E (fun n : ℤ → ℝ ↦ n i * n (i + 1)) = ρ ^ 2) :
    E (fun n : ℤ → ℝ ↦ sspepPotential N n i) = N * ρ ∧
      E (fun n : ℤ → ℝ ↦ sspepRatePlus N n i + sspepRateMinus N n i) = sspepMobility N ρ ∧
      HasDerivAt (fun r ↦ N * r) (sspepDiffusivity N) ρ := by
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun n : ℤ → ℝ ↦ sspepPotential N n i) = N • (fun n : ℤ → ℝ ↦ n i) := rfl
    rw [hfun, map_smul, hmean i, smul_eq_mul]
  · have hfun : (fun n : ℤ → ℝ ↦ sspepRatePlus N n i + sspepRateMinus N n i) =
        N • (fun n : ℤ → ℝ ↦ n i) + N • (fun n : ℤ → ℝ ↦ n (i + 1)) -
          (2 : ℝ) • (fun n : ℤ → ℝ ↦ n i * n (i + 1)) := by
      ext n
      simp only [sspepRatePlus_apply, sspepRateMinus_apply, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun, map_sub, map_add, map_smul, map_smul, map_smul, hmean i, hmean (i + 1), hprod,
      sspepMobility_apply]
    simp only [smul_eq_mul]
    ring
  · simpa [sspepDiffusivity_apply] using (hasDerivAt_id ρ).const_mul N

/-- Both `M = 1` SSMEP and `N = 1` SSPEP reduce to the Symmetric Simple Exclusion Process. -/
theorem sspep_one_eq_ssep {R : Type*} [CommRing R] (n : ℤ → R) (i : ℤ) (ρ : ℝ) :
    sspepRatePlus (1 : R) n i = ssmepRatePlus 1 n i ∧
      sspepRateMinus (1 : R) n i = ssmepRateMinus 1 n i ∧
      sspepPotential (1 : R) n i = ssmepPotential 1 n i ∧
      sspepDiffusivity 1 = ssmepDiffusivity 1 ρ ∧
      sspepMobility 1 ρ = ssmepMobility 1 ρ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [sspepRatePlus_apply, ssmepRatePlus_apply]
  · simp [sspepRateMinus_apply, ssmepRateMinus_apply]
  · simp [sspepPotential_apply, ssmepPotential_apply]
  · simp [sspepDiffusivity_apply, ssmepDiffusivity_apply]
  · simp [sspepMobility_apply, ssmepMobility_apply]

/-- Constant-rate partial exclusion with capacity `N = 2` fails the discrete gradient condition
on the 3-site periodic lattice `ℤ / 3ℤ`. -/
theorem constantRatePartialExclusion_not_gradient :
    let rPlus : (ZMod 3 → ℝ) → ZMod 3 → ℝ :=
      fun n i ↦ n i * (1 - n (i + 1) * (n (i + 1) - 1) / 2)
    let rMinus : (ZMod 3 → ℝ) → ZMod 3 → ℝ :=
      fun n i ↦ n (i + 1) * (1 - n i * (n i - 1) / 2)
    ∃ n : ZMod 3 → ℝ,
      (∀ i, n i ∈ ({0, 1, 2} : Set ℝ)) ∧
      (∑ i : ZMod 3, (rPlus n i - rMinus n i)) ≠ 0 ∧
      ¬ ∃ h : ZMod 3 → ℝ, ∀ i : ZMod 3, rPlus n i - rMinus n i = h i - h (i + 1) := by
  intro rPlus rMinus
  let n : ZMod 3 → ℝ := ![2, 1, 0]
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hsum3 : ∀ f : ZMod 3 → ℝ, ∑ i : ZMod 3, f i = f 0 + f 1 + f 2 := by
    intro f
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  refine ⟨n, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [n]
  · rw [hsum3]
    simp [rPlus, rMinus, n]
    norm_num
  · rintro ⟨h, hh⟩
    have hsum : ∑ i : ZMod 3, (rPlus n i - rMinus n i) = ∑ i : ZMod 3, (h i - h (i + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ hh i
    have hzero : ∑ i : ZMod 3, (h i - h (i + 1)) = 0 := by
      rw [hsum3]
      have h21 : (2 + 1 : ZMod 3) = 0 := by decide
      rw [h21]
      ring
    rw [hzero, hsum3] at hsum
    simp [rPlus, rMinus, n] at hsum
    norm_num at hsum

/-! ### 2. Symmetric Simple Inclusion Process (SSIP) -/

/-- Rightward hopping rate `r_i^+ = n_i (K + n_{i+1})` for the Symmetric Simple Inclusion
Process. -/
@[expose] def ssipRatePlus {R : Type*} [CommRing R] (K : R) (n : ℤ → R) (i : ℤ) : R :=
  n i * (K + n (i + 1))

/-- Evaluation lemma for `ssipRatePlus`. -/
@[simp] theorem ssipRatePlus_apply {R : Type*} [CommRing R] (K : R) (n : ℤ → R) (i : ℤ) :
    ssipRatePlus K n i = n i * (K + n (i + 1)) := rfl

/-- Leftward hopping rate `r_i^- = n_{i+1} (K + n_i)` for the Symmetric Simple Inclusion Process. -/
@[expose] def ssipRateMinus {R : Type*} [CommRing R] (K : R) (n : ℤ → R) (i : ℤ) : R :=
  n (i + 1) * (K + n i)

/-- Evaluation lemma for `ssipRateMinus`. -/
@[simp] theorem ssipRateMinus_apply {R : Type*} [CommRing R] (K : R) (n : ℤ → R) (i : ℤ) :
    ssipRateMinus K n i = n (i + 1) * (K + n i) := rfl

/-- Local gradient potential `h_i(n) = K n_i` for the SSIP. -/
@[expose] def ssipPotential {R : Type*} [CommRing R] (K : R) (n : ℤ → R) (i : ℤ) : R :=
  K * n i

/-- Evaluation lemma for `ssipPotential`. -/
@[simp] theorem ssipPotential_apply {R : Type*} [CommRing R] (K : R) (n : ℤ → R) (i : ℤ) :
    ssipPotential K n i = K * n i := rfl

/-- Gradient identity `r_i^+ - r_i^- = h_i(n) - h_{i+1}(n)` for the Symmetric Simple Inclusion
Process. -/
theorem ssip_current_eq_sub_potential {R : Type*} [CommRing R] (K : R) (n : ℤ → R) (i : ℤ) :
    ssipRatePlus K n i - ssipRateMinus K n i =
      ssipPotential K n i - ssipPotential K n (i + 1) := by
  simp only [ssipRatePlus_apply, ssipRateMinus_apply, ssipPotential_apply]
  ring

/-- Local-equilibrium averages and diffusivity derivative for SSIP. -/
theorem ssip_transport (E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ) (K ρ : ℝ) (i : ℤ)
    (hmean : ∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ)
    (hprod : E (fun n : ℤ → ℝ ↦ n i * n (i + 1)) = ρ ^ 2) :
    E (fun n : ℤ → ℝ ↦ ssipPotential K n i) = K * ρ ∧
      E (fun n : ℤ → ℝ ↦ ssipRatePlus K n i + ssipRateMinus K n i) = 2 * ρ * (K + ρ) ∧
      HasDerivAt (fun r ↦ K * r) K ρ := by
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun n : ℤ → ℝ ↦ ssipPotential K n i) = K • (fun n : ℤ → ℝ ↦ n i) := rfl
    rw [hfun, map_smul, hmean i, smul_eq_mul]
  · have hfun : (fun n : ℤ → ℝ ↦ ssipRatePlus K n i + ssipRateMinus K n i) =
        K • (fun n : ℤ → ℝ ↦ n i) + K • (fun n : ℤ → ℝ ↦ n (i + 1)) +
          (2 : ℝ) • (fun n : ℤ → ℝ ↦ n i * n (i + 1)) := by
      ext n
      simp only [ssipRatePlus_apply, ssipRateMinus_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun, map_add, map_add, map_smul, map_smul, map_smul, hmean i, hmean (i + 1), hprod]
    simp only [smul_eq_mul]
    ring
  · simpa using (hasDerivAt_id ρ).const_mul K

/-! ### 3. Zero Range Process (ZRP) -/

/-- Rightward hopping rate `r_i^+ = g(n_i)` for the Zero Range Process. -/
@[expose] def zrpRatePlus {α R : Type*} (g : α → R) (n : ℤ → α) (i : ℤ) : R :=
  g (n i)

/-- Definition lemma for `zrpRatePlus`. -/
theorem zrpRatePlus_def {α R : Type*} (g : α → R) (n : ℤ → α) :
    zrpRatePlus g n = fun i ↦ g (n i) := rfl

/-- Evaluation lemma for `zrpRatePlus`. -/
@[simp] theorem zrpRatePlus_apply {α R : Type*} (g : α → R) (n : ℤ → α) (i : ℤ) :
    zrpRatePlus g n i = g (n i) := rfl

/-- Leftward hopping rate `r_i^- = g(n_{i+1})` for the Zero Range Process. -/
@[expose] def zrpRateMinus {α R : Type*} (g : α → R) (n : ℤ → α) (i : ℤ) : R :=
  g (n (i + 1))

/-- Definition lemma for `zrpRateMinus`. -/
theorem zrpRateMinus_def {α R : Type*} (g : α → R) (n : ℤ → α) :
    zrpRateMinus g n = fun i ↦ g (n (i + 1)) := rfl

/-- Evaluation lemma for `zrpRateMinus`. -/
@[simp] theorem zrpRateMinus_apply {α R : Type*} (g : α → R) (n : ℤ → α) (i : ℤ) :
    zrpRateMinus g n i = g (n (i + 1)) := rfl

/-- Local gradient potential `h_i(n) = g(n_i)` for the Zero Range Process. -/
@[expose] def zrpPotential {α R : Type*} (g : α → R) (n : ℤ → α) (i : ℤ) : R :=
  g (n i)

/-- Definition lemma for `zrpPotential`. -/
theorem zrpPotential_def {α R : Type*} (g : α → R) (n : ℤ → α) :
    zrpPotential g n = fun i ↦ g (n i) := rfl

/-- Evaluation lemma for `zrpPotential`. -/
@[simp] theorem zrpPotential_apply {α R : Type*} (g : α → R) (n : ℤ → α) (i : ℤ) :
    zrpPotential g n i = g (n i) := rfl

/-- Gradient identity `r_i^+ - r_i^- = h_i(n) - h_{i+1}(n)` for the Zero Range Process. -/
theorem zrp_current_eq_sub_potential {α R : Type*} [Sub R] (g : α → R) (n : ℤ → α) (i : ℤ) :
    zrpRatePlus g n i - zrpRateMinus g n i = zrpPotential g n i - zrpPotential g n (i + 1) :=
  rfl

/-- Local-equilibrium averages and diffusivity derivative for the Zero Range Process. -/
theorem zrp_transport {α : Type*} (E : ((ℤ → α) → ℝ) →ₗ[ℝ] ℝ) (g : α → ℝ) (gBar : ℝ → ℝ)
    (ρ : ℝ) (i : ℤ)
    (hmean : ∀ k : ℤ, E (fun n : ℤ → α ↦ g (n k)) = gBar ρ)
    (hdiff : DifferentiableAt ℝ gBar ρ) :
    E (fun n : ℤ → α ↦ zrpPotential g n i) = gBar ρ ∧
      E (fun n : ℤ → α ↦ zrpRatePlus g n i + zrpRateMinus g n i) = 2 * gBar ρ ∧
      HasDerivAt gBar (deriv gBar ρ) ρ := by
  refine ⟨?_, ?_, hdiff.hasDerivAt⟩
  · simp only [zrpPotential_apply]
    exact hmean i
  · have hfun : (fun n : ℤ → α ↦ zrpRatePlus g n i + zrpRateMinus g n i) =
        (fun n : ℤ → α ↦ g (n i)) + (fun n : ℤ → α ↦ g (n (i + 1))) := by
      ext n
      simp only [zrpRatePlus_apply, zrpRateMinus_apply, Pi.add_apply]
    rw [hfun, map_add, hmean i, hmean (i + 1)]
    ring

/-! ### 4. Kipnis–Marchioro–Presutti (KMP) Model and Joint Non-Vacuity -/

/-- Rate-`2` expected energy transfer across bond `(i, i + 1)` in the KMP model under uniform
redistribution `p ∈ [0, 1]` of the bond energy `e_i + e_{i+1}`. -/
def kmpTransferMean (e : ℤ → ℝ) (i : ℤ) : ℝ :=
  2 * ∫ p in (0 : ℝ)..1, ((1 - p) * e i - p * e (i + 1))

/-- Unapplied definition of `kmpTransferMean`. -/
theorem kmpTransferMean_def (e : ℤ → ℝ) :
    kmpTransferMean e = fun i ↦ 2 * ∫ p in (0 : ℝ)..1, ((1 - p) * e i - p * e (i + 1)) := by
  unfold kmpTransferMean
  rfl

/-- Evaluation of `kmpTransferMean`. -/
theorem kmpTransferMean_apply (e : ℤ → ℝ) (i : ℤ) :
    kmpTransferMean e i = 2 * ∫ p in (0 : ℝ)..1, ((1 - p) * e i - p * e (i + 1)) := by
  unfold kmpTransferMean
  rfl

/-- Rate-`2` second moment of the energy transfer across bond `(i, i + 1)` in the KMP model under
uniform redistribution `p ∈ [0, 1]`. -/
def kmpTransferSecondMoment (e : ℤ → ℝ) (i : ℤ) : ℝ :=
  2 * ∫ p in (0 : ℝ)..1, ((1 - p) * e i - p * e (i + 1)) ^ 2

/-- Unapplied definition of `kmpTransferSecondMoment`. -/
theorem kmpTransferSecondMoment_def (e : ℤ → ℝ) :
    kmpTransferSecondMoment e =
      fun i ↦ 2 * ∫ p in (0 : ℝ)..1, ((1 - p) * e i - p * e (i + 1)) ^ 2 := by
  unfold kmpTransferSecondMoment
  rfl

/-- Evaluation of `kmpTransferSecondMoment`. -/
theorem kmpTransferSecondMoment_apply (e : ℤ → ℝ) (i : ℤ) :
    kmpTransferSecondMoment e i = 2 * ∫ p in (0 : ℝ)..1, ((1 - p) * e i - p * e (i + 1)) ^ 2 := by
  unfold kmpTransferSecondMoment
  rfl

/-- Closed-form gradient evaluation of `kmpTransferMean`: `2 ∫_0^1 ((1-p)e_i - p e_{i+1}) dp =
e_i - e_{i+1}`. -/
theorem kmpTransferMean_eq (e : ℤ → ℝ) (i : ℤ) :
    kmpTransferMean e i = e i - e (i + 1) := by
  let F : ℝ → ℝ := fun p ↦ -(1 - p) ^ 2 / 2 * e i - p ^ 2 / 2 * e (i + 1)
  have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - p) * e i - p * e (i + 1)) p := by
    intro p _
    have h1 : HasDerivAt (fun x ↦ -(1 - x) ^ 2 / 2 * e i) ((1 - p) * e i) p := by
      have hsub : HasDerivAt (fun x ↦ 1 - x) (-1) p := by
        simpa using (hasDerivAt_id p).const_sub 1
      have hsq : HasDerivAt (fun x ↦ (1 - x) ^ 2) (2 * (1 - p) ^ 1 * (-1)) p :=
        (hasDerivAt_pow 2 (1 - p)).comp p hsub
      exact ((hsq.neg.div_const 2).mul_const (e i)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x ↦ x ^ 2 / 2 * e (i + 1)) (p * e (i + 1)) p := by
      exact (((hasDerivAt_pow 2 p).div_const 2).mul_const (e (i + 1))).congr_deriv (by ring)
    exact h1.sub h2
  have hcont : Continuous (fun p : ℝ ↦ (1 - p) * e i - p * e (i + 1)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [kmpTransferMean_apply, hftc]
  dsimp [F]
  ring

/-- Closed-form quadratic evaluation of `kmpTransferSecondMoment`:
`2 ∫_0^1 ((1-p)e_i - p e_{i+1})^2 dp = (2/3)(e_i^2 - e_i e_{i+1} + e_{i+1}^2)`. -/
theorem kmpTransferSecondMoment_eq (e : ℤ → ℝ) (i : ℤ) :
    kmpTransferSecondMoment e i = (2 / 3 : ℝ) * (e i ^ 2 - e i * e (i + 1) + e (i + 1) ^ 2) := by
  let A : ℝ := e i
  let B : ℝ := e i + e (i + 1)
  let F : ℝ → ℝ := fun p ↦ A ^ 2 * p - A * B * p ^ 2 + B ^ 2 * p ^ 3 / 3
  have hderiv : ∀ p ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (((1 - p) * e i - p * e (i + 1)) ^ 2) p := by
    intro p _
    have hd : HasDerivAt F (A ^ 2 * 1 - A * B * (2 * p ^ 1) + B ^ 2 * (3 * p ^ 2) / 3) p := by
      have h1 : HasDerivAt (fun x ↦ A ^ 2 * x) (A ^ 2 * 1) p :=
        (hasDerivAt_id p).const_mul (A ^ 2)
      have h2 : HasDerivAt (fun x ↦ A * B * x ^ 2) (A * B * (2 * p ^ 1)) p :=
        (hasDerivAt_pow 2 p).const_mul (A * B)
      have h3 : HasDerivAt (fun x ↦ B ^ 2 * x ^ 3 / 3) (B ^ 2 * (3 * p ^ 2) / 3) p :=
        ((hasDerivAt_pow 3 p).const_mul (B ^ 2)).div_const 3
      exact (h1.sub h2).add h3
    refine hd.congr_deriv ?_
    dsimp [A, B]
    ring
  have hcont : Continuous (fun p : ℝ ↦ ((1 - p) * e i - p * e (i + 1)) ^ 2) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  rw [kmpTransferSecondMoment_apply, hftc]
  dsimp [F, A, B]
  ring

/-- Gradient identity and local-equilibrium transport coefficients `D(ρ) = 1`, `σ(ρ) = 2ρ^2`
for the Kipnis–Marchioro–Presutti (KMP) heat conduction model. -/
theorem kmp_transport (E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ) (ρ : ℝ) (i : ℤ)
    (hmean : ∀ k : ℤ, E (fun e : ℤ → ℝ ↦ e k) = ρ)
    (hsq : ∀ k : ℤ, E (fun e : ℤ → ℝ ↦ e k ^ 2) = 2 * ρ ^ 2)
    (hprod : E (fun e : ℤ → ℝ ↦ e i * e (i + 1)) = ρ ^ 2) :
    (∀ e : ℤ → ℝ, kmpTransferMean e i = e i - e (i + 1)) ∧
      E (fun e : ℤ → ℝ ↦ e i) = ρ ∧
      E (fun e : ℤ → ℝ ↦ kmpTransferSecondMoment e i) = 2 * ρ ^ 2 ∧
      HasDerivAt (fun r : ℝ ↦ r) 1 ρ := by
  refine ⟨fun e ↦ kmpTransferMean_eq e i, hmean i, ?_, hasDerivAt_id ρ⟩
  have hfun : (fun e : ℤ → ℝ ↦ kmpTransferSecondMoment e i) =
      (2 / 3 : ℝ) • ((fun e : ℤ → ℝ ↦ e i ^ 2) - (fun e : ℤ → ℝ ↦ e i * e (i + 1)) +
        (fun e : ℤ → ℝ ↦ e (i + 1) ^ 2)) := by
    ext e
    rw [kmpTransferSecondMoment_eq]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [hfun, map_smul, map_add, map_sub, hsq i, hsq (i + 1), hprod]
  simp only [smul_eq_mul]
  ring

/-- Joint non-vacuity and positivity witness for the local-equilibrium functional hypotheses of
SSPEP (`0 ≤ ρ ≤ N`), SSIP (`K > 0, ρ ≥ 0`), KMP (`ρ ≥ 0`), and ZRP (`α`, `[Nonempty α]`, `g`):
realized explicitly by normalized positive probability averages. -/
theorem table1_models_nonvacuous (N ρ : ℝ) (hN : 0 < N) (hρ0 : 0 ≤ ρ) (hρN : ρ ≤ N) (i : ℤ) :
    (∃ E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ,
      E (fun _ ↦ 1) = 1 ∧ (∀ f, (∀ n, 0 ≤ f n) → 0 ≤ E f) ∧
      (∀ k : ℤ, E (fun n : ℤ → ℝ ↦ n k) = ρ) ∧
      E (fun n : ℤ → ℝ ↦ n i * n (i + 1)) = ρ ^ 2) ∧
    (∃ E : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ,
      E (fun _ ↦ 1) = 1 ∧ (∀ f, (∀ e, 0 ≤ f e) → 0 ≤ E f) ∧
      (∀ k : ℤ, E (fun e : ℤ → ℝ ↦ e k) = ρ) ∧
      (∀ k : ℤ, E (fun e : ℤ → ℝ ↦ e k ^ 2) = 2 * ρ ^ 2) ∧
      E (fun e : ℤ → ℝ ↦ e i * e (i + 1)) = ρ ^ 2) ∧
    (∀ (α : Type*) [Nonempty α] (g : α → ℝ),
      ∃ (E : ((ℤ → α) → ℝ) →ₗ[ℝ] ℝ) (gBar : ℝ → ℝ),
        E (fun _ ↦ 1) = 1 ∧ (∀ f, (∀ n, 0 ≤ f n) → 0 ≤ E f) ∧
        (∀ k : ℤ, E (fun n : ℤ → α ↦ g (n k)) = gBar ρ) ∧
        DifferentiableAt ℝ gBar ρ) := by
  let cfg : ℝ → ℝ → ℤ → ℝ := fun a b k ↦ if k % 2 = 0 then a else b
  have hpar : (i % 2 = 0 ∧ (i + 1) % 2 ≠ 0) ∨ (i % 2 ≠ 0 ∧ (i + 1) % 2 = 0) := by omega
  let p : ℝ := ρ / N
  let q : ℝ := 1 - p
  have hp0 : 0 ≤ p := div_nonneg hρ0 hN.le
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hN).mpr hρN)
  let E_sspep : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦
        q * q * f (cfg 0 0) + q * p * f (cfg 0 N) + p * q * f (cfg N 0) + p * p * f (cfg N N)
      map_add' := fun f g ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c f ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let E_kmp : ((ℤ → ℝ) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦
        (1 / 4 : ℝ) * (f (cfg 0 0) + f (cfg 0 (2 * ρ)) +
          f (cfg (2 * ρ) 0) + f (cfg (2 * ρ) (2 * ρ)))
      map_add' := fun f g ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c f ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨⟨E_sspep, ?_, ?_, ?_, ?_⟩, ⟨E_kmp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp [E_sspep, p, q]; ring
  · intro f hf
    dsimp [E_sspep]
    have h1 := hf (cfg 0 0)
    have h2 := hf (cfg 0 N)
    have h3 := hf (cfg N 0)
    have h4 := hf (cfg N N)
    positivity
  · intro k
    dsimp [E_sspep, cfg]
    by_cases hk : k % 2 = 0 <;> simp [hk, p, q] <;> [ring_nf; ring_nf] <;> field_simp [hN.ne']
  · dsimp [E_sspep, cfg]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, p, q] <;> field_simp [hN.ne']
  · dsimp [E_kmp]; ring
  · intro f hf
    dsimp [E_kmp]
    have h1 := hf (cfg 0 0)
    have h2 := hf (cfg 0 (2 * ρ))
    have h3 := hf (cfg (2 * ρ) 0)
    have h4 := hf (cfg (2 * ρ) (2 * ρ))
    positivity
  · intro k
    dsimp [E_kmp, cfg]
    by_cases hk : k % 2 = 0 <;> simp [hk] <;> ring
  · intro k
    dsimp [E_kmp, cfg]
    by_cases hk : k % 2 = 0 <;> simp [hk] <;> ring
  · dsimp [E_kmp, cfg]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] <;> ring
  · intro α hα g
    obtain ⟨c⟩ := hα
    let E_zrp : ((ℤ → α) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ f (fun _ ↦ c)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨E_zrp, fun _ ↦ g c, rfl, fun f hf ↦ hf _, fun _ ↦ rfl, differentiableAt_const _⟩

end Papers.arxiv_2601_02319
