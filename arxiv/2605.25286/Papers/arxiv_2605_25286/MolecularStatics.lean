module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aagashram Neelakandan, Karsten Albe,
   Bernhard Eidel, "Atomistic-Continuum Coupling by Homogenization", arXiv:2605.25286 (v1),
   https://arxiv.org/abs/2605.25286v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25286.QRPolar
public import Papers.arxiv_2605_25286.StressTransfer
public import Papers.arxiv_2605_25286.VariationalForm

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Nanoscale Molecular Statics, EAM Potential Calculus, and Virial Cauchy Stress

Formalization of the periodic nanoscale molecular statics (MS) formulation, embedded atom method
(EAM) potential calculus, gauge-pinned energy minimization, and LAMMPS virial Cauchy stress
objectivity and cell-derivative work-conjugacy of A. Neelakandan, K. Albe, and B. Eidel,
*Atomistic-Continuum Coupling by Homogenization* (`arXiv:2605.25286v1`), proved under standard
Lean axioms.

## Main declarations

- **Periodic nanosimulation cell**: `unitReducedCell`, `periodicCellDomain`, `periodicCellVolume`,
  `volume_periodicCellDomain`, `cartesianFromReduced`, `reducedFromCartesian`, `periodicSepVec`,
  `periodicDist`, `finite_periodicImages_le_cutoff`.
- **EAM potential calculus and sign discrepancy witness**: `IsAntisymmImageTable`,
  `selectedSepVec`, `selectedDist`, `eamHostDensity`, `eamPotentialEnergy`, `eamPairForceScalar`,
  `eamPairForceVec`, `eamPairForceVec_swap`, `sum_eamPairForceVec_eq_zero`,
  `hasFDerivAt_eamPotentialEnergy_of_sep`, `hasFDerivAt_eamPotentialEnergy_coord`,
  `erratum3_eam_total_force_sign_discrepancy`.
- **Translation invariance and gauge-pinned minimization**: `reducedPotential`,
  `eamPotentialEnergy_translate`, `reducedPotential_eam_translate`, `gaugePinnedReducedSet`,
  `firstOrderOptimality_unconstrained`, `sum_coordFDeriv_eq_zero_of_translate_invariant`,
  `firstOrderOptimality_all_atoms`.
- **LAMMPS virial stress, `O(3)`/`SO(3)` objectivity, and cell work-conjugacy**:
  `lammpsPerAtomStress`, `isSymm_lammpsPerAtomStress`, `virialCauchyStress`,
  `isSymm_virialCauchyStress`, `virialCauchyStress_eq_sum_lammpsPerAtomStress_zero_vel`,
  `pairVirialTensor`, `eamVirialTensor`, `isSymm_eamVirialTensor`, `eamVirialCauchyStress`,
  `isSymm_eamVirialCauchyStress`, `selectedSepVec_mul`, `selectedDist_mul_of_mem_orthogonalGroup`,
  `eamHostDensity_mul_of_mem_orthogonalGroup`, `eamPotentialEnergy_mul_of_mem_orthogonalGroup`,
  `eamPairForceVec_mul_of_mem_orthogonalGroup`, `eamVirialTensor_mul_of_mem_orthogonalGroup`,
  `eamVirialCauchyStress_mul_of_mem_specialOrthogonalGroup`, `reducedEamEnergy`,
  `reducedEamEnergy_mul_of_mem_orthogonalGroup`, `hasFDerivAt_reducedEamEnergy_eq_virial`,
  `virialCauchyStress_unique_of_cell_power_eq`.

## Source correspondence

- `antrag_text.tex` (`arXiv:2605.25286v1`):
  - Section 4, `\label{subsec:KinematicsOfPeriodicSimBox}`
    (lines 315–329): `unitReducedCell`, `periodicCellDomain`, `periodicCellVolume`,
    `volume_periodicCellDomain`, `cartesianFromReduced`, `reducedFromCartesian`, `periodicSepVec`,
    `periodicDist`, `finite_periodicImages_le_cutoff`.
  - Section 4, `\label{eq:total_force}`
    (lines 349–370): `IsAntisymmImageTable`, `selectedSepVec`, `selectedDist`, `eamHostDensity`,
    `eamPotentialEnergy`, `eamPairForceScalar`, `eamPairForceVec`, `eamPairForceVec_swap`,
    `sum_eamPairForceVec_eq_zero`, `hasFDerivAt_eamPotentialEnergy_of_sep`,
    `hasFDerivAt_eamPotentialEnergy_coord`, `erratum3_eam_total_force_sign_discrepancy`,
    `virialCauchyStress_unique_of_cell_power_eq`.
  - Section 4, `\label{eq:force_equilibrium}` (lines 372–386):
    `reducedPotential`, `eamPotentialEnergy_translate`, `reducedPotential_eam_translate`,
    `gaugePinnedReducedSet`, `firstOrderOptimality_unconstrained`,
    `sum_coordFDeriv_eq_zero_of_translate_invariant`, `firstOrderOptimality_all_atoms`.
  - Section 4,
    `\label{eq:virial_pair}` (lines 388–408): `lammpsPerAtomStress`, `virialCauchyStress`,
    `virialCauchyStress_eq_sum_lammpsPerAtomStress_zero_vel`, `pairVirialTensor`,
    `eamVirialTensor`, `isSymm_eamVirialTensor`, `eamVirialCauchyStress`,
    `isSymm_eamVirialCauchyStress`, `eamPotentialEnergy_mul_of_mem_orthogonalGroup`,
    `eamVirialTensor_mul_of_mem_orthogonalGroup`,
    `eamVirialCauchyStress_mul_of_mem_specialOrthogonalGroup`, `reducedEamEnergy`,
    `reducedEamEnergy_mul_of_mem_orthogonalGroup`, `hasFDerivAt_reducedEamEnergy_eq_virial`.

## Formalization Notes

- Section 4, `\label{eq:total_force}` (line 366, `arXiv:2605.25286v1`): with
  $\bm{r}_{ij} := \bm{x}_j - \bm{x}_i + \bm{H}\bm{n}_{ij}$ and
  $\bm{f}_{ij} := -(\varphi'(r_{ij}) + \mathcal{F}'(\rho_i)\psi'(r_{ij}) +
  \mathcal{F}'(\rho_j)\psi'(r_{ij}))\,\bm{r}_{ij}/r_{ij}$, differentiating `\label{eq:EAM_energy}`
  yields $-\partial U / \partial \bm{x}_i = -\sum_{j \ne i} \bm{f}_{ij} = \sum_{j \ne i}
  \bm{f}_{ji}$ (`hasFDerivAt_eamPotentialEnergy_coord`), whereas `\label{eq:total_force}` states
  $-\partial U / \partial \bm{x}_i = \sum_{j \ne i} \bm{f}_{ij}$. Theorem
  `erratum3_eam_total_force_sign_discrepancy` exhibits an explicit two-atom 3D counterexample
  where the two sides equal `![1/2, 0, 0]` and `![-1/2, 0, 0]`, while verifying that force
  equilibrium and the virial Cauchy stress are unaffected.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_25286

open MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ### Part 1: Periodic Nanosimulation Cell -/

section PeriodicCell

/-- Unit reduced coordinate cell $[0, 1)^3 \subset \mathbb{R}^3$. -/
def unitReducedCell : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1
theorem unitReducedCell_def :
    unitReducedCell = Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ico (0 : ℝ) 1 := by rfl
@[simp, grind =] theorem mem_unitReducedCell_iff {s : Fin 3 → ℝ} :
    s ∈ unitReducedCell ↔ ∀ a : Fin 3, 0 ≤ s a ∧ s a < 1 := by simp [unitReducedCell_def]

/-- Periodic nanosimulation cell domain
$\Omega(\bm{H}) := \{\bm{H}\bm{s} \mid \bm{s} \in [0,1)^3\}$ associated with a `3 × 3` cell matrix
`H`. -/
def periodicCellDomain (H : Matrix (Fin 3) (Fin 3) ℝ) : Set (Fin 3 → ℝ) :=
  (fun s ↦ H.mulVec s) '' unitReducedCell
theorem periodicCellDomain_def (H : Matrix (Fin 3) (Fin 3) ℝ) :
    periodicCellDomain H = (fun s ↦ H.mulVec s) '' unitReducedCell := by rfl
@[simp, grind =] theorem mem_periodicCellDomain_iff {H : Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} : x ∈ periodicCellDomain H ↔ ∃ s ∈ unitReducedCell, H.mulVec s = x := Iff.rfl

/-- Oriented volume $V(\bm{H}) := \det \bm{H}$ of the periodic nanosimulation cell `H`. -/
def periodicCellVolume (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := H.det
theorem periodicCellVolume_def (H : Matrix (Fin 3) (Fin 3) ℝ) :
    periodicCellVolume H = H.det := by rfl
@[simp, grind =] theorem periodicCellVolume_one :
    periodicCellVolume (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := Matrix.det_one

/-- Exact Lebesgue volume of the periodic cell domain when `0 < H.det`. -/
theorem volume_periodicCellDomain {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : 0 < H.det) :
    volume (periodicCellDomain H) = ENNReal.ofReal (periodicCellVolume H) := by
  have himg : periodicCellDomain H = (Matrix.toLin' H) '' unitReducedCell := rfl
  have hunit : volume unitReducedCell = 1 := by
    rw [unitReducedCell_def, MeasureTheory.volume_pi_pi]; simp [Real.volume_Ico]
  rw [himg, Measure.addHaar_image_linearMap volume (Matrix.toLin' H) unitReducedCell,
    LinearMap.det_toLin', abs_of_pos hH, hunit, mul_one, periodicCellVolume_def]

/-- Cartesian position $\bm{x} := \bm{H}\bm{s}$ from reduced coordinates `s` in cell `H`. -/
def cartesianFromReduced (H : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ) : Fin 3 → ℝ := H.mulVec s
theorem cartesianFromReduced_def (H : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ) :
    cartesianFromReduced H s = H.mulVec s := by rfl
@[simp, grind =] theorem cartesianFromReduced_apply (H : Matrix (Fin 3) (Fin 3) ℝ)
    (s : Fin 3 → ℝ) (a : Fin 3) : cartesianFromReduced H s a = ∑ b : Fin 3, H a b * s b := by
  simp [cartesianFromReduced_def, Matrix.mulVec, dotProduct]

/-- Reduced coordinates $\bm{s} := \bm{H}^{-1}\bm{x}$ from Cartesian position `x` in cell `H`. -/
def reducedFromCartesian (H : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  H⁻¹.mulVec x
theorem reducedFromCartesian_def (H : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    reducedFromCartesian H x = H⁻¹.mulVec x := by rfl
@[simp, grind =] theorem reducedFromCartesian_apply (H : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (a : Fin 3) : reducedFromCartesian H x a = ∑ b : Fin 3, H⁻¹ a b * x b := by
  simp [reducedFromCartesian_def, Matrix.mulVec, dotProduct]
/-- Round-trip identity `cartesianFromReduced H (reducedFromCartesian H x) = x` for unit `H`. -/
theorem cartesianFromReduced_reducedFromCartesian {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : IsUnit H)
    (x : Fin 3 → ℝ) : cartesianFromReduced H (reducedFromCartesian H x) = x := by
  rw [cartesianFromReduced_def, reducedFromCartesian_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH), Matrix.one_mulVec]
/-- Round-trip identity `reducedFromCartesian H (cartesianFromReduced H s) = s` for unit `H`. -/
theorem reducedFromCartesian_cartesianFromReduced {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : IsUnit H)
    (s : Fin 3 → ℝ) : reducedFromCartesian H (cartesianFromReduced H s) = s := by
  rw [reducedFromCartesian_def, cartesianFromReduced_def, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).mp hH), Matrix.one_mulVec]

/-- Periodic separation vector $\bm{r}_{ij}(\bm{n}) := \bm{x}_j - \bm{x}_i + \bm{H}\bm{n}$ for
integer image shift `n : Fin 3 → ℤ`. -/
def periodicSepVec (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    Fin 3 → ℝ := xj - xi + H.mulVec (fun a ↦ (n a : ℝ))
theorem periodicSepVec_def (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    periodicSepVec H xi xj n = xj - xi + H.mulVec (fun a ↦ (n a : ℝ)) := by rfl
@[simp, grind =] theorem periodicSepVec_apply (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj : Fin 3 → ℝ)
    (n : Fin 3 → ℤ) (a : Fin 3) :
    periodicSepVec H xi xj n a = xj a - xi a + ∑ b : Fin 3, H a b * (n b : ℝ) := by
  simp [periodicSepVec_def, Matrix.mulVec, dotProduct]

/-- Euclidean periodic distance $r_{ij}(\bm{n}) := \lVert \bm{r}_{ij}(\bm{n}) \rVert_2$. -/
def periodicDist (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj : Fin 3 → ℝ) (n : Fin 3 → ℤ) : ℝ :=
  ‖WithLp.toLp 2 (periodicSepVec H xi xj n)‖
theorem periodicDist_def (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    periodicDist H xi xj n = ‖WithLp.toLp 2 (periodicSepVec H xi xj n)‖ := by rfl
/-- `periodicDist H xi xj n` is nonnegative. -/
theorem periodicDist_nonneg (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    0 ≤ periodicDist H xi xj n := norm_nonneg _
/-- Explicit Euclidean square-root formula for `periodicDist`. -/
theorem periodicDist_eq_sqrt (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    periodicDist H xi xj n = Real.sqrt (∑ a : Fin 3, periodicSepVec H xi xj n a ^ 2) := by
  rw [periodicDist_def, EuclideanSpace.norm_eq]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs, sq_abs]
/-- Periodic separation vectors are invariant under a common spatial translation `c`. -/
theorem periodicSepVec_add (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj c : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    periodicSepVec H (xi + c) (xj + c) n = periodicSepVec H xi xj n := by
  ext a; simp only [periodicSepVec_apply, Pi.add_apply]; ring
/-- Periodic distances are invariant under a common spatial translation `c`. -/
theorem periodicDist_add (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj c : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    periodicDist H (xi + c) (xj + c) n = periodicDist H xi xj n := by
  rw [periodicDist_def, periodicDist_def, periodicSepVec_add]
/-- Reversing atom order and negating the periodic image shift negates `periodicSepVec`. -/
theorem periodicSepVec_swap_neg (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj : Fin 3 → ℝ)
    (n : Fin 3 → ℤ) : periodicSepVec H xj xi (-n) = -periodicSepVec H xi xj n := by
  ext a; simp only [periodicSepVec_apply, Pi.neg_apply, Int.cast_neg, mul_neg,
    Finset.sum_neg_distrib]; ring
/-- Reversing atom order and negating the periodic image shift preserves `periodicDist`. -/
theorem periodicDist_swap_neg (H : Matrix (Fin 3) (Fin 3) ℝ) (xi xj : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    periodicDist H xj xi (-n) = periodicDist H xi xj n := by
  rw [periodicDist_def, periodicDist_def, periodicSepVec_swap_neg, WithLp.toLp_neg, norm_neg]
/-- Periodic separation vector evaluated on reduced coordinates factors linearly through `H`. -/
theorem periodicSepVec_cartesianFromReduced (H : Matrix (Fin 3) (Fin 3) ℝ) (si sj : Fin 3 → ℝ)
    (n : Fin 3 → ℤ) :
    periodicSepVec H (cartesianFromReduced H si) (cartesianFromReduced H sj) n =
      H.mulVec (sj - si + fun a ↦ (n a : ℝ)) := by
  rw [periodicSepVec_def, cartesianFromReduced_def, cartesianFromReduced_def,
    ← Matrix.mulVec_sub, ← Matrix.mulVec_add]

/-- **Finiteness of periodic neighbor images within any finite cutoff radius**: for every
invertible cell matrix `H`, positions `xi, xj`, and cutoff `rcut`, only finitely many integer
lattice shifts `n ∈ ℤ³` satisfy `periodicDist H xi xj n ≤ rcut`. -/
theorem finite_periodicImages_le_cutoff {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : IsUnit H)
    (xi xj : Fin 3 → ℝ) (rcut : ℝ) :
    {n : Fin 3 → ℤ | periodicDist H xi xj n ≤ rcut}.Finite := by
  let M : ℤ := ⌈∑ a : Fin 3, ∑ b : Fin 3, |H⁻¹ a b| * (max rcut 0 + |xj b - xi b|)⌉
  refine (Set.Finite.pi fun _ : Fin 3 ↦ Set.finite_Icc (-M) M).subset fun n hn a _ ↦ ?_
  have hmul : H.mulVec (fun b ↦ (n b : ℝ)) = periodicSepVec H xi xj n - (xj - xi) := by
    rw [periodicSepVec_def]; abel
  have hn_eq : (fun b ↦ (n b : ℝ)) = H⁻¹.mulVec (periodicSepVec H xi xj n - (xj - xi)) := by
    rw [← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul H ((Matrix.isUnit_iff_isUnit_det H).mp hH), Matrix.one_mulVec]
  have hcomp : ∀ b : Fin 3, |periodicSepVec H xi xj n b| ≤ max rcut 0 := fun b ↦ by
    have hsq : periodicSepVec H xi xj n b ^ 2 ≤ ∑ c : Fin 3, periodicSepVec H xi xj n c ^ 2 :=
      Finset.single_le_sum (fun c _ ↦ sq_nonneg _) (Finset.mem_univ b)
    exact ((by rw [periodicDist_eq_sqrt, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq :
      |periodicSepVec H xi xj n b| ≤ periodicDist H xi xj n).trans hn).trans (le_max_left _ _)
  have hna_abs : |(n a : ℝ)| ≤ (M : ℝ) := by
    rw [congrFun hn_eq a]
    calc |∑ b : Fin 3, H⁻¹ a b * (periodicSepVec H xi xj n b - (xj b - xi b))|
        ≤ ∑ b : Fin 3, |H⁻¹ a b * (periodicSepVec H xi xj n b - (xj b - xi b))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : Fin 3, |H⁻¹ a b| * (max rcut 0 + |xj b - xi b|) :=
          Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans (add_le_add (hcomp b) le_rfl)) (abs_nonneg _)
      _ ≤ ∑ c : Fin 3, ∑ b : Fin 3, |H⁻¹ c b| * (max rcut 0 + |xj b - xi b|) :=
          Finset.single_le_sum
            (f := fun c : Fin 3 ↦ ∑ b : Fin 3, |H⁻¹ c b| * (max rcut 0 + |xj b - xi b|))
            (fun c _ ↦ Finset.sum_nonneg fun b _ ↦ by positivity) (Finset.mem_univ a)
      _ ≤ (M : ℝ) := Int.le_ceil _
  exact abs_le.mp (by exact_mod_cast (by simpa only [Int.cast_abs] using hna_abs :
    ((|n a| : ℤ) : ℝ) ≤ (M : ℝ)))

end PeriodicCell

/-! ### Part 2: EAM Potential Energy, Pair Forces, Fréchet Calculus & Sign Discrepancy Witness -/

section EAMPotential

/-- Antisymmetry predicate `nImg j i = -nImg i j` for a periodic image-shift table. -/
def IsAntisymmImageTable {N : ℕ} (nImg : Fin N → Fin N → Fin 3 → ℤ) : Prop :=
  ∀ i j : Fin N, nImg j i = -nImg i j
theorem isAntisymmImageTable_def {N : ℕ} (nImg : Fin N → Fin N → Fin 3 → ℤ) :
    IsAntisymmImageTable nImg = ∀ i j : Fin N, nImg j i = -nImg i j := by rfl
@[simp, grind =] theorem isAntisymmImageTable_iff {N : ℕ} {nImg : Fin N → Fin N → Fin 3 → ℤ} :
    IsAntisymmImageTable nImg ↔ ∀ i j : Fin N, nImg j i = -nImg i j := Iff.rfl

/-- Selected periodic separation vector $\bm{r}_{ij} := \bm{r}_{ij}(\bm{n}_{ij})$. -/
def selectedSepVec {N : ℕ} (H : Matrix (Fin 3) (Fin 3) ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ)
    (x : Fin N → Fin 3 → ℝ) (i j : Fin N) : Fin 3 → ℝ := periodicSepVec H (x i) (x j) (nImg i j)
theorem selectedSepVec_def {N : ℕ} (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (i j : Fin N) :
    selectedSepVec H nImg x i j = periodicSepVec H (x i) (x j) (nImg i j) := by rfl
@[simp, grind =] theorem selectedSepVec_apply {N : ℕ} (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (i j : Fin N) (a : Fin 3) :
    selectedSepVec H nImg x i j a = x j a - x i a + ∑ b : Fin 3, H a b * (nImg i j b : ℝ) := by
  simp [selectedSepVec_def]
/-- Selected periodic Euclidean distance $r_{ij} := \lVert \bm{r}_{ij} \rVert_2$. -/
def selectedDist {N : ℕ} (H : Matrix (Fin 3) (Fin 3) ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ)
    (x : Fin N → Fin 3 → ℝ) (i j : Fin N) : ℝ := periodicDist H (x i) (x j) (nImg i j)
theorem selectedDist_def {N : ℕ} (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (i j : Fin N) :
    selectedDist H nImg x i j = periodicDist H (x i) (x j) (nImg i j) := by rfl
/-- Under an antisymmetric image table, swapping atom indices negates `selectedSepVec`. -/
theorem selectedSepVec_swap {N : ℕ} {nImg : Fin N → Fin N → Fin 3 → ℤ}
    (hn : IsAntisymmImageTable nImg) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin N → Fin 3 → ℝ) (i j : Fin N) :
    selectedSepVec H nImg x j i = -selectedSepVec H nImg x i j := by
  rw [selectedSepVec_def, selectedSepVec_def, hn i j, periodicSepVec_swap_neg]
/-- Under an antisymmetric image table, swapping atom indices preserves `selectedDist`. -/
theorem selectedDist_swap {N : ℕ} {nImg : Fin N → Fin N → Fin 3 → ℤ}
    (hn : IsAntisymmImageTable nImg) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin N → Fin 3 → ℝ) (i j : Fin N) :
    selectedDist H nImg x j i = selectedDist H nImg x i j := by
  rw [selectedDist_def, selectedDist_def, hn i j, periodicDist_swap_neg]

/-- EAM host electron density $\rho_i := \sum_{j \ne i} \psi(r_{ij})$ at atom `i`. -/
def eamHostDensity {N : ℕ} (ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ψ (selectedDist H nImg x i j)
theorem eamHostDensity_def {N : ℕ} (ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (i : Fin N) :
    eamHostDensity ψ H nImg x i = ∑ j ∈ Finset.univ.erase i, ψ (selectedDist H nImg x i j) := by
  rfl
/-- Total EAM potential energy $U(\bm{x};\bm{H}) := \sum_i \mathcal{F}(\rho_i) +
\frac{1}{2}\sum_i\sum_{j \ne i} \varphi(r_{ij})$. -/
def eamPotentialEnergy {N : ℕ} (Femb φ ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin N, Femb (eamHostDensity ψ H nImg x i)) +
    (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, φ (selectedDist H nImg x i j)
theorem eamPotentialEnergy_def {N : ℕ} (Femb φ ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) :
    eamPotentialEnergy Femb φ ψ H nImg x =
      (∑ i : Fin N, Femb (eamHostDensity ψ H nImg x i)) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, φ (selectedDist H nImg x i j) := by
  rfl
/-- Scalar prefactor $-(\varphi'(r_{ij}) + \mathcal{F}'(\rho_i)\psi'(r_{ij}) +
\mathcal{F}'(\rho_j)\psi'(r_{ij}))$ of the symmetric EAM pair force. -/
def eamPairForceScalar (Femb' φ' ψ' : ℝ → ℝ) (ρi ρj rij : ℝ) : ℝ :=
  -(φ' rij + Femb' ρi * ψ' rij + Femb' ρj * ψ' rij)
theorem eamPairForceScalar_def (Femb' φ' ψ' : ℝ → ℝ) (ρi ρj rij : ℝ) :
    eamPairForceScalar Femb' φ' ψ' ρi ρj rij =
      -(φ' rij + Femb' ρi * ψ' rij + Femb' ρj * ψ' rij) := by rfl
/-- `eamPairForceScalar` is symmetric in the host densities `ρi` and `ρj`. -/
theorem eamPairForceScalar_comm (Femb' φ' ψ' : ℝ → ℝ) (ρi ρj rij : ℝ) :
    eamPairForceScalar Femb' φ' ψ' ρj ρi rij = eamPairForceScalar Femb' φ' ψ' ρi ρj rij := by
  simp only [eamPairForceScalar_def]; ring

/-- Symmetric EAM pair force vector
$\bm{f}_{ij} := -(\varphi'(r_{ij}) + \mathcal{F}'(\rho_i)\psi'(r_{ij}) +
\mathcal{F}'(\rho_j)\psi'(r_{ij}))\,\bm{r}_{ij}/r_{ij}$. -/
def eamPairForceVec {N : ℕ} (Femb' φ' ψ' ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (i j : Fin N) : Fin 3 → ℝ :=
  (eamPairForceScalar Femb' φ' ψ' (eamHostDensity ψ H nImg x i) (eamHostDensity ψ H nImg x j)
      (selectedDist H nImg x i j) / selectedDist H nImg x i j) • selectedSepVec H nImg x i j
theorem eamPairForceVec_def {N : ℕ} (Femb' φ' ψ' ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (i j : Fin N) :
    eamPairForceVec Femb' φ' ψ' ψ H nImg x i j =
      (eamPairForceScalar Femb' φ' ψ' (eamHostDensity ψ H nImg x i) (eamHostDensity ψ H nImg x j)
          (selectedDist H nImg x i j) / selectedDist H nImg x i j) •
        selectedSepVec H nImg x i j := by rfl
/-- Action–reaction antisymmetry $\bm{f}_{ji} = -\bm{f}_{ij}$ under an antisymmetric image
table. -/
theorem eamPairForceVec_swap {N : ℕ} {nImg : Fin N → Fin N → Fin 3 → ℤ}
    (hn : IsAntisymmImageTable nImg) (Femb' φ' ψ' ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin N → Fin 3 → ℝ) (i j : Fin N) :
    eamPairForceVec Femb' φ' ψ' ψ H nImg x j i = -eamPairForceVec Femb' φ' ψ' ψ H nImg x i j := by
  rw [eamPairForceVec_def, eamPairForceVec_def, selectedDist_swap hn, selectedSepVec_swap hn,
    eamPairForceScalar_comm, smul_neg]

private lemma sum_erase_swap {N : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin N → Fin N → M) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g i j =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, g j i := by
  have h1 : ∀ f : Fin N → Fin N → M,
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j =
        ∑ i : Fin N, ∑ j : Fin N, if j = i then (0 : M) else f i j := fun f ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      exact Finset.sum_congr (by ext j; simp [Finset.mem_erase]) fun _ _ ↦ rfl
  rw [h1 g, Finset.sum_comm, h1 fun i j ↦ g j i]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : i = j <;> simp [h, eq_comm]

/-- Vanishing sum of all EAM pair forces across an antisymmetric periodic image table. -/
theorem sum_eamPairForceVec_eq_zero {N : ℕ} {nImg : Fin N → Fin N → Fin 3 → ℤ}
    (hn : IsAntisymmImageTable nImg) (Femb' φ' ψ' ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin N → Fin 3 → ℝ) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, eamPairForceVec Femb' φ' ψ' ψ H nImg x i j = 0 := by
  let S := ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, eamPairForceVec Femb' φ' ψ' ψ H nImg x i j
  have hneg : S = -S := by
    calc S = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              eamPairForceVec Femb' φ' ψ' ψ H nImg x j i := sum_erase_swap _
      _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              -eamPairForceVec Femb' φ' ψ' ψ H nImg x i j :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              eamPairForceVec_swap hn Femb' φ' ψ' ψ H x i j
      _ = -S := by simp only [Finset.sum_neg_distrib, S]
  ext a; have ha := congrFun hneg a; simp only [Pi.neg_apply, Pi.zero_apply] at ha ⊢; linarith

private lemma hasFDerivAt_euclidNorm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → Fin 3 → ℝ} {Lg : E →L[ℝ] (Fin 3 → ℝ)} {t₀ : E}
    (hg : HasFDerivAt g Lg t₀) (hne : ‖WithLp.toLp 2 (g t₀)‖ ≠ 0) :
    HasFDerivAt (fun t ↦ ‖WithLp.toLp 2 (g t)‖)
      (∑ a : Fin 3, (g t₀ a / ‖WithLp.toLp 2 (g t₀)‖) • ((ContinuousLinearMap.proj a).comp Lg))
      t₀ := by
  have hsq : ∀ t : E, ‖WithLp.toLp 2 (g t)‖ = Real.sqrt (∑ a : Fin 3, g t a ^ 2) := fun t ↦ by
    rw [EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hsum_pos : ∑ a : Fin 3, g t₀ a ^ 2 ≠ 0 :=
    fun h0 ↦ hne (by rw [hsq t₀, h0, Real.sqrt_zero])
  have hcomp : ∀ a : Fin 3, HasFDerivAt (fun t ↦ g t a ^ 2)
      ((2 * g t₀ a) • ((ContinuousLinearMap.proj a).comp Lg)) t₀ := fun a ↦ by
    have ha := (hasFDerivAt_pi'.mp hg) a; simp_rw [sq]
    exact (ha.fun_mul ha).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp; ring)
  have hsqrt := (Real.hasDerivAt_sqrt hsum_pos).comp_hasFDerivAt t₀
    (HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦ hcomp a)
  rw [show (fun t ↦ ‖WithLp.toLp 2 (g t)‖) = fun t ↦ Real.sqrt (∑ a : Fin 3, g t a ^ 2) from
    funext hsq]
  refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  rw [← hsq t₀]; exact Finset.sum_congr rfl fun a _ ↦ by field_simp [hne]
/-- General Fréchet derivative chain rule for `eamPotentialEnergy` along a differentiable family
of cells `H t` and atomic configurations `x t` parameterized by a normed space `E`. -/
theorem hasFDerivAt_eamPotentialEnergy_of_sep {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : ℕ} {Femb Femb' φ φ' ψ ψ' : ℝ → ℝ}
    {H : E → Matrix (Fin 3) (Fin 3) ℝ} {nImg : Fin N → Fin N → Fin 3 → ℤ}
    {x : E → Fin N → Fin 3 → ℝ} {Lsep : Fin N → Fin N → E →L[ℝ] (Fin 3 → ℝ)} {t₀ : E}
    (hn : IsAntisymmImageTable nImg) (hLanti : ∀ i j, Lsep j i = -Lsep i j)
    (hdist : ∀ i, ∀ j ≠ i, selectedDist (H t₀) nImg (x t₀) i j ≠ 0)
    (hsep : ∀ i, ∀ j ≠ i, HasFDerivAt (fun t ↦ selectedSepVec (H t) nImg (x t) i j) (Lsep i j) t₀)
    (hFemb : ∀ i, HasDerivAt Femb (Femb' (eamHostDensity ψ (H t₀) nImg (x t₀) i))
      (eamHostDensity ψ (H t₀) nImg (x t₀) i))
    (hφ : ∀ i, ∀ j ≠ i, HasDerivAt φ (φ' (selectedDist (H t₀) nImg (x t₀) i j))
      (selectedDist (H t₀) nImg (x t₀) i j))
    (hψ : ∀ i, ∀ j ≠ i, HasDerivAt ψ (ψ' (selectedDist (H t₀) nImg (x t₀) i j))
      (selectedDist (H t₀) nImg (x t₀) i j)) :
    HasFDerivAt (fun t ↦ eamPotentialEnergy Femb φ ψ (H t) nImg (x t))
      ((-(1 / 2 : ℝ)) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ∑ a : Fin 3, (eamPairForceVec Femb' φ' ψ' ψ (H t₀) nImg (x t₀) i j a) •
          ((ContinuousLinearMap.proj (R := ℝ) a).comp (Lsep i j))) t₀ := by
  let dr : Fin N → Fin N → E →L[ℝ] ℝ := fun i j ↦
    ∑ a : Fin 3, (selectedSepVec (H t₀) nImg (x t₀) i j a / selectedDist (H t₀) nImg (x t₀) i j) •
      ((ContinuousLinearMap.proj (R := ℝ) a).comp (Lsep i j))
  have hdr : ∀ i, ∀ j ≠ i,
      HasFDerivAt (fun t ↦ selectedDist (H t) nImg (x t) i j) (dr i j) t₀ := fun i j hji ↦
    hasFDerivAt_euclidNorm_comp (hsep i j hji) (hdist i j hji)
  have hdr_symm : ∀ i j, dr j i = dr i j := fun i j ↦ by
    ext v; simp only [dr, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [selectedDist_swap hn (H t₀) (x t₀) i j, hLanti i j]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [congrFun (selectedSepVec_swap hn (H t₀) (x t₀) i j) a]
    simp only [neg_apply, Pi.neg_apply]; ring
  have hemb : HasFDerivAt (fun t ↦ ∑ i : Fin N, Femb (eamHostDensity ψ (H t) nImg (x t) i))
      (∑ i : Fin N, Femb' (eamHostDensity ψ (H t₀) nImg (x t₀) i) •
        ∑ j ∈ Finset.univ.erase i, ψ' (selectedDist (H t₀) nImg (x t₀) i j) • dr i j) t₀ :=
    HasFDerivAt.fun_sum fun i _ ↦ (hFemb i).comp_hasFDerivAt t₀ <|
      HasFDerivAt.fun_sum fun j hj ↦ (hψ i j (Finset.mem_erase.mp hj).1).comp_hasFDerivAt t₀
        (hdr i j (Finset.mem_erase.mp hj).1)
  have hpair : HasFDerivAt
      (fun t ↦ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        φ (selectedDist (H t) nImg (x t) i j))
      ((1 / 2 : ℝ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        φ' (selectedDist (H t₀) nImg (x t₀) i j) • dr i j) t₀ :=
    (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j hj ↦
      (hφ i j (Finset.mem_erase.mp hj).1).comp_hasFDerivAt t₀
        (hdr i j (Finset.mem_erase.mp hj).1)).const_mul (1 / 2 : ℝ)
  refine (hemb.fun_add hpair).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hemb_symm :
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (Femb' (eamHostDensity ψ (H t₀) nImg (x t₀) i) *
          ψ' (selectedDist (H t₀) nImg (x t₀) i j)) * dr i j v =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (Femb' (eamHostDensity ψ (H t₀) nImg (x t₀) j) *
          ψ' (selectedDist (H t₀) nImg (x t₀) i j)) * dr i j v := by
    rw [sum_erase_swap]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [selectedDist_swap hn, hdr_symm]
  have hemb_val :
      (∑ i : Fin N, Femb' (eamHostDensity ψ (H t₀) nImg (x t₀) i) •
          ∑ j ∈ Finset.univ.erase i, ψ' (selectedDist (H t₀) nImg (x t₀) i j) • dr i j) v =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (Femb' (eamHostDensity ψ (H t₀) nImg (x t₀) i) *
            ψ' (selectedDist (H t₀) nImg (x t₀) i j) +
          Femb' (eamHostDensity ψ (H t₀) nImg (x t₀) j) *
            ψ' (selectedDist (H t₀) nImg (x t₀) i j)) * dr i j v := by
    simp only [sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, add_mul,
      Finset.sum_add_distrib]
    simp_rw [← mul_assoc]; rw [← hemb_symm]; ring
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hemb_val, ← mul_add, ← Finset.sum_add_distrib]
  rw [show -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
      eamPairForceVec Femb' φ' ψ' ψ (H t₀) nImg (x t₀) i j a * Lsep i j v a =
    (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      -(∑ a : Fin 3, eamPairForceVec Femb' φ' ψ' ψ (H t₀) nImg (x t₀) i j a * Lsep i j v a) by
    simp only [Finset.sum_neg_distrib, mul_neg, neg_mul]]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dr, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, eamPairForceVec_def, eamPairForceScalar_def,
    Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Exact Fréchet derivative of `eamPotentialEnergy` with respect to the Cartesian position `x k`
of atom `k`: `∂U/∂x_k(x; H)[v] = (∑_{j ≠ k} f_{kj}) ⬝ᵥ v`, so the physical force
`-∇_{x_k} U(x; H)` equals `-∑_{j ≠ k} f_{kj} = ∑_{j ≠ k} f_{jk}`. -/
theorem hasFDerivAt_eamPotentialEnergy_coord {N : ℕ} {Femb Femb' φ φ' ψ ψ' : ℝ → ℝ}
    {H : Matrix (Fin 3) (Fin 3) ℝ} {nImg : Fin N → Fin N → Fin 3 → ℤ}
    {x : Fin N → Fin 3 → ℝ} (hn : IsAntisymmImageTable nImg)
    (hdist : ∀ i : Fin N, ∀ j ≠ i, selectedDist H nImg x i j ≠ 0)
    (hFemb : ∀ i : Fin N,
      HasDerivAt Femb (Femb' (eamHostDensity ψ H nImg x i)) (eamHostDensity ψ H nImg x i))
    (hφ : ∀ i : Fin N, ∀ j ≠ i,
      HasDerivAt φ (φ' (selectedDist H nImg x i j)) (selectedDist H nImg x i j))
    (hψ : ∀ i : Fin N, ∀ j ≠ i,
      HasDerivAt ψ (ψ' (selectedDist H nImg x i j)) (selectedDist H nImg x i j)) (k : Fin N) :
    let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ∑ a : Fin 3,
      ((∑ j ∈ Finset.univ.erase k, eamPairForceVec Femb' φ' ψ' ψ H nImg x k j) a) •
        ContinuousLinearMap.proj (R := ℝ) a
    HasFDerivAt (fun y : Fin 3 → ℝ ↦ eamPotentialEnergy Femb φ ψ H nImg (Function.update x k y))
      L (x k) ∧
      (∀ v : Fin 3 → ℝ,
        -L v = (-∑ j ∈ Finset.univ.erase k, eamPairForceVec Femb' φ' ψ' ψ H nImg x k j) ⬝ᵥ v ∧
        -L v = (∑ j ∈ Finset.univ.erase k, eamPairForceVec Femb' φ' ψ' ψ H nImg x j k) ⬝ᵥ v) := by
  dsimp only
  let Lsep : Fin N → Fin N → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun i j ↦
    (if j = k then ContinuousLinearMap.id ℝ (Fin 3 → ℝ) else 0) -
      (if i = k then ContinuousLinearMap.id ℝ (Fin 3 → ℝ) else 0)
  have hupd : Function.update x k (x k) = x := Function.update_eq_self k x
  have hsep : ∀ i, ∀ j ≠ i,
      HasFDerivAt (fun y : Fin 3 → ℝ ↦ selectedSepVec H nImg (Function.update x k y) i j)
        (Lsep i j) (x k) := fun i j _ ↦ by
    have hfun : (fun y : Fin 3 → ℝ ↦ selectedSepVec H nImg (Function.update x k y) i j) =
        fun y ↦ Function.update x k y j - Function.update x k y i +
          H.mulVec (fun a ↦ (nImg i j a : ℝ)) := rfl
    have hpt : ∀ m : Fin N, HasFDerivAt (fun y : Fin 3 → ℝ ↦ Function.update x k y m)
        (if m = k then ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
          else (0 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) (x k) := fun m ↦ by
      by_cases hmk : m = k
      · subst hmk; simpa using hasFDerivAt_id (𝕜 := ℝ) (x m)
      · simpa [hmk] using hasFDerivAt_const (𝕜 := ℝ) (x m) (x k)
    rw [hfun]; exact ((hpt j).sub (hpt i)).add_const _
  have hraw := hasFDerivAt_eamPotentialEnergy_of_sep (H := fun _ ↦ H)
    (x := Function.update x k) (Lsep := Lsep) hn (fun i j ↦ by simp [Lsep])
    (by simpa [hupd] using hdist) hsep (by simpa [hupd] using hFemb)
    (by simpa [hupd] using hφ) (by simpa [hupd] using hψ)
  have hL : HasFDerivAt
      (fun y : Fin 3 → ℝ ↦ eamPotentialEnergy Femb φ ψ H nImg (Function.update x k y))
      (∑ a : Fin 3,
        ((∑ j ∈ Finset.univ.erase k, eamPairForceVec Femb' φ' ψ' ψ H nImg x k j) a) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) a) (x k) := by
    refine hraw.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [hupd, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_mul]
    let term : Fin N → Fin N → ℝ :=
      fun i j ↦ ∑ a : Fin 3, eamPairForceVec Femb' φ' ψ' ψ H nImg x i j a * v a
    have hsplit : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        ∑ a : Fin 3, eamPairForceVec Femb' φ' ψ' ψ H nImg x i j a * Lsep i j v a =
          (if j = k then term i j else 0) - (if i = k then term i j else 0) := fun i j hj ↦ by
      simp only [Lsep, sub_apply, term]
      rcases eq_or_ne j k with rfl | hjk
      · have hik : i ≠ j := (Finset.mem_erase.mp hj).1.symm; simp [hik]
      · by_cases hik : i = k <;> simp [hjk, hik]
    have hsum : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ∑ a : Fin 3, eamPairForceVec Femb' φ' ψ' ψ H nImg x i j a * Lsep i j v a =
        -2 * ∑ j ∈ Finset.univ.erase k, term k j := by
      have h1 : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ∑ a : Fin 3, eamPairForceVec Femb' φ' ψ' ψ H nImg x i j a * Lsep i j v a =
          (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, if j = k then term i j else 0) -
          (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, if i = k then term i j else 0) := by
        simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hsplit i j hj
      have hsec : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, if i = k then term i j else 0) =
          ∑ j ∈ Finset.univ.erase k, term k j := by
        rw [Finset.sum_eq_single k]
        · exact Finset.sum_congr rfl fun j _ ↦ by simp
        · intro i _ hik; exact Finset.sum_eq_zero fun j _ ↦ by simp [hik]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have hfst : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, if j = k then term i j else 0) =
          -∑ j ∈ Finset.univ.erase k, term k j := by
        rw [sum_erase_swap, Finset.sum_eq_single k]
        · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [↓reduceIte, term]; rw [eamPairForceVec_swap hn Femb' φ' ψ' ψ H x k j]
          simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
        · intro i _ hik; exact Finset.sum_eq_zero fun j _ ↦ by simp [hik]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [h1, hfst, hsec]; ring
    rw [hsum]; simp only [term, Finset.sum_comm (s := Finset.univ)]; ring
  refine ⟨hL, fun v ↦ ?_⟩
  have hdot : (∑ a : Fin 3, ((∑ j ∈ Finset.univ.erase k,
      eamPairForceVec Femb' φ' ψ' ψ H nImg x k j) a) • ContinuousLinearMap.proj (R := ℝ) a) v =
      (∑ j ∈ Finset.univ.erase k, eamPairForceVec Femb' φ' ψ' ψ H nImg x k j) ⬝ᵥ v := by
    simp [dotProduct]
  have hswap : -∑ j ∈ Finset.univ.erase k, eamPairForceVec Femb' φ' ψ' ψ H nImg x k j =
      ∑ j ∈ Finset.univ.erase k, eamPairForceVec Femb' φ' ψ' ψ H nImg x j k := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (eamPairForceVec_swap hn Femb' φ' ψ' ψ H x k j).symm
  exact ⟨by rw [hdot, neg_dotProduct], by rw [hdot, ← neg_dotProduct, hswap]⟩
/-- Concrete two-atom 3D counterexample establishing the sign discrepancy between `-∇_{x_0} U`
and `∑_{j ≠ 0} f_{0j}`, together with equilibrium sign-invariance
(`-∇_{x_k} U = 0 ↔ ∑_{j ≠ k} f_{kj} = 0`). -/
theorem erratum3_eam_total_force_sign_discrepancy :
    let H : Matrix (Fin 3) (Fin 3) ℝ := (4 : ℝ) • 1
    let nImg : Fin 2 → Fin 2 → Fin 3 → ℤ := 0
    let s : Fin 2 → Fin 3 → ℝ := ![![(1 / 4 : ℝ), 1 / 2, 1 / 2], ![1 / 2, 1 / 2, 1 / 2]]
    let x : Fin 2 → Fin 3 → ℝ := fun i ↦ cartesianFromReduced H (s i)
    let φ : ℝ → ℝ := fun r ↦ (r - 1 / 2) ^ 2 / 2; let φ' : ℝ → ℝ := fun r ↦ r - 1 / 2
    let negGrad0 : Fin 3 → ℝ := fun a ↦ -fderiv ℝ
      (fun y : Fin 3 → ℝ ↦ eamPotentialEnergy 0 φ 0 H nImg (Function.update x 0 y))
      (x 0) (Pi.single a 1)
    let pairSum0 : Fin 3 → ℝ :=
      ∑ j ∈ Finset.univ.erase (0 : Fin 2), eamPairForceVec 0 φ' 0 0 H nImg x 0 j
    0 < H.det ∧ IsAntisymmImageTable nImg ∧ (∀ i, s i ∈ unitReducedCell) ∧
      selectedDist H nImg x 0 1 = 1 ∧ negGrad0 = ![(1 / 2 : ℝ), 0, 0] ∧
      pairSum0 = ![-(1 / 2 : ℝ), 0, 0] ∧ negGrad0 ≠ pairSum0 ∧
      (∀ (N : ℕ) (Femb' φ'' ψ' ψ'' : ℝ → ℝ) (H' : Matrix (Fin 3) (Fin 3) ℝ)
          (nImg' : Fin N → Fin N → Fin 3 → ℤ) (x' : Fin N → Fin 3 → ℝ) (k : Fin N),
        (-∑ j ∈ Finset.univ.erase k, eamPairForceVec Femb' φ'' ψ' ψ'' H' nImg' x' k j) = 0 ↔
          (∑ j ∈ Finset.univ.erase k, eamPairForceVec Femb' φ'' ψ' ψ'' H' nImg' x' k j) = 0) := by
  dsimp only
  let H : Matrix (Fin 3) (Fin 3) ℝ := (4 : ℝ) • 1; let nImg : Fin 2 → Fin 2 → Fin 3 → ℤ := 0
  let s : Fin 2 → Fin 3 → ℝ := ![![(1 / 4 : ℝ), 1 / 2, 1 / 2], ![1 / 2, 1 / 2, 1 / 2]]
  let x : Fin 2 → Fin 3 → ℝ := fun i ↦ cartesianFromReduced H (s i)
  let φ : ℝ → ℝ := fun r ↦ (r - 1 / 2) ^ 2 / 2; let φ' : ℝ → ℝ := fun r ↦ r - 1 / 2
  have hHdet : 0 < H.det := by rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; norm_num
  have hn : IsAntisymmImageTable nImg := fun i j ↦ by simp [nImg]
  have hs : ∀ i : Fin 2, s i ∈ unitReducedCell := fun i ↦ by
    rw [mem_unitReducedCell_iff]; intro a; fin_cases i <;> fin_cases a <;> norm_num [s]
  have hx0 : x 0 = ![1, 2, 2] := by
    ext a; fin_cases a <;> norm_num [x, H, s, cartesianFromReduced_apply, Fin.sum_univ_three]
  have hx1 : x 1 = ![2, 2, 2] := by
    ext a; fin_cases a <;> norm_num [x, H, s, cartesianFromReduced_apply, Fin.sum_univ_three]
  have hr01 : selectedSepVec H nImg x 0 1 = ![1, 0, 0] := by
    ext a; fin_cases a <;> norm_num [selectedSepVec_apply, hx0, hx1, nImg, Fin.sum_univ_three]
  have hd01 : selectedDist H nImg x 0 1 = 1 := by
    rw [selectedDist_def, periodicDist_eq_sqrt]
    have ha : ∀ a, periodicSepVec H (x 0) (x 1) (nImg 0 1) a = (![1, 0, 0] : Fin 3 → ℝ) a :=
      fun a ↦ congrFun hr01 a
    simp only [ha, Fin.sum_univ_three]; norm_num
  have hdist : ∀ i : Fin 2, ∀ j ≠ i, selectedDist H nImg x i j ≠ 0 := by
    intro i j hji; fin_cases i <;> fin_cases j <;> dsimp only at hji ⊢
    · exact absurd rfl hji
    · change selectedDist H nImg x 0 1 ≠ 0; rw [hd01]; norm_num
    · change selectedDist H nImg x 1 0 ≠ 0; rw [selectedDist_swap hn, hd01]; norm_num
    · exact absurd rfl hji
  have hφ : ∀ i : Fin 2, ∀ j ≠ i,
      HasDerivAt φ (φ' (selectedDist H nImg x i j)) (selectedDist H nImg x i j) := fun i j _ ↦ by
    have h1 := ((hasDerivAt_id (selectedDist H nImg x i j)).sub_const (1 / 2 : ℝ)).pow 2
    simpa [φ, φ', div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.div_const 2
  have hfd := (hasFDerivAt_eamPotentialEnergy_coord (Femb := (0 : ℝ → ℝ)) (Femb' := 0)
    (φ := φ) (φ' := φ') (ψ := 0) (ψ' := 0) hn hdist
    (fun _ ↦ hasDerivAt_const _ (0 : ℝ)) hφ (fun _ _ _ ↦ hasDerivAt_const _ (0 : ℝ)) 0).1
  have hpair : ∑ j ∈ Finset.univ.erase (0 : Fin 2), eamPairForceVec 0 φ' 0 0 H nImg x 0 j =
      ![-(1 / 2 : ℝ), 0, 0] := by
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton,
      eamPairForceVec_def, eamPairForceScalar_def, hd01, hr01]
    ext a; fin_cases a <;> norm_num [φ']
  have hnegGrad : (fun a : Fin 3 ↦ -fderiv ℝ
      (fun y : Fin 3 → ℝ ↦ eamPotentialEnergy 0 φ 0 H nImg (Function.update x 0 y))
      (x 0) (Pi.single a 1)) = ![(1 / 2 : ℝ), 0, 0] := by
    ext a; rw [hfd.fderiv, hpair]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    fin_cases a <;> norm_num
  have hne : ![(1 / 2 : ℝ), 0, 0] ≠ ![-(1 / 2 : ℝ), 0, 0] :=
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0
  exact ⟨hHdet, hn, hs, hd01, hnegGrad, hpair, hnegGrad ▸ hpair ▸ hne,
    fun _ _ _ _ _ _ _ _ _ ↦ neg_eq_zero⟩

end EAMPotential

/-! ### Part 3: Translation Invariance and Gauge-Pinned MS Energy Minimization -/

section GaugePinnedMinimization

/-- Reduced-coordinate potential $\widehat{U}(\bm{s}; \bm{H}) := U(\bm{H}\bm{s}_1, \dots,
\bm{H}\bm{s}_N; \bm{H})$. -/
def reducedPotential {N : ℕ} (U : (Fin N → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin N → Fin 3 → ℝ) : ℝ :=
  U (fun i ↦ cartesianFromReduced H (s i)) H
theorem reducedPotential_def {N : ℕ} (U : (Fin N → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin N → Fin 3 → ℝ) :
    reducedPotential U H s = U (fun i ↦ cartesianFromReduced H (s i)) H := by rfl
/-- EAM potential energy is invariant under common spatial translation `x i ↦ x i + c`. -/
theorem eamPotentialEnergy_translate {N : ℕ} (Femb φ ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    eamPotentialEnergy Femb φ ψ H nImg (fun i ↦ x i + c) =
      eamPotentialEnergy Femb φ ψ H nImg x := by
  have hdist : ∀ i j : Fin N,
      selectedDist H nImg (fun m ↦ x m + c) i j = selectedDist H nImg x i j :=
    fun i j ↦ periodicDist_add H (x i) (x j) c (nImg i j)
  have hrho : ∀ i : Fin N,
      eamHostDensity ψ H nImg (fun m ↦ x m + c) i = eamHostDensity ψ H nImg x i :=
    fun i ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hdist i j]
  simp only [eamPotentialEnergy_def, hrho, hdist]
/-- Reduced-coordinate EAM potential energy is invariant under common reduced translation
`s i ↦ s i + a`. -/
theorem reducedPotential_eam_translate {N : ℕ} (Femb φ ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (s : Fin N → Fin 3 → ℝ) (a : Fin 3 → ℝ) :
    reducedPotential (fun x H' ↦ eamPotentialEnergy Femb φ ψ H' nImg x) H (fun i ↦ s i + a) =
      reducedPotential (fun x H' ↦ eamPotentialEnergy Femb φ ψ H' nImg x) H s := by
  have hcart : (fun i ↦ cartesianFromReduced H (s i + a)) =
      fun i ↦ cartesianFromReduced H (s i) + H.mulVec a :=
    funext fun i ↦ by rw [cartesianFromReduced_def, cartesianFromReduced_def, Matrix.mulVec_add]
  rw [reducedPotential_def, reducedPotential_def, hcart, eamPotentialEnergy_translate]

/-- Gauge-pinned reduced admissible set
`{s : Fin N → Fin 3 → ℝ | (∀ i, s i ∈ unitReducedCell) ∧ s k = sRef}`. -/
def gaugePinnedReducedSet (N : ℕ) (k : Fin N) (sRef : Fin 3 → ℝ) : Set (Fin N → Fin 3 → ℝ) :=
  {s | (∀ i, s i ∈ unitReducedCell) ∧ s k = sRef}
theorem gaugePinnedReducedSet_def (N : ℕ) (k : Fin N) (sRef : Fin 3 → ℝ) :
    gaugePinnedReducedSet N k sRef = {s | (∀ i, s i ∈ unitReducedCell) ∧ s k = sRef} := by rfl
@[simp, grind =] theorem mem_gaugePinnedReducedSet_iff {N : ℕ} {k : Fin N} {sRef : Fin 3 → ℝ}
    {s : Fin N → Fin 3 → ℝ} :
    s ∈ gaugePinnedReducedSet N k sRef ↔ (∀ i, s i ∈ unitReducedCell) ∧ s k = sRef := Iff.rfl

private def mulVecCLM (H : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin H)
private lemma hasFDerivAt_update {N : ℕ} (x : Fin N → Fin 3 → ℝ) (i : Fin N) :
    HasFDerivAt (Function.update x i) (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Fin 3 → ℝ) i)
      (x i) := by
  have hfun : Function.update x i =
      fun y ↦ x + ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Fin 3 → ℝ) i (y - x i) := by
    funext y; ext j a; by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  rw [hfun]
  simpa using (hasFDerivAt_const x (x i)).add
    ((ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Fin 3 → ℝ) i).hasFDerivAt.comp (x i)
      ((hasFDerivAt_id (x i)).sub_const (x i)))

/-- **First-order optimality for unconstrained atoms**: at an interior local minimizer `sStar`
of `reducedPotential U H` on `gaugePinnedReducedSet N k sRef` with invertible `H`, every
unconstrained atom `i ≠ k` satisfies zero Cartesian partial gradient
`fderiv ℝ (fun y ↦ U (Function.update xStar i y) H) (xStar i) = 0`. -/
theorem firstOrderOptimality_unconstrained {N : ℕ}
    {U : (Fin N → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {H : Matrix (Fin 3) (Fin 3) ℝ} {k : Fin N} {sRef : Fin 3 → ℝ} {sStar : Fin N → Fin 3 → ℝ}
    (hH : IsUnit H) (hsMem : sStar ∈ gaugePinnedReducedSet N k sRef)
    (hmin : IsLocalMinOn (reducedPotential U H) (gaugePinnedReducedSet N k sRef) sStar)
    (hint : ∀ i ≠ k, sStar i ∈ Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1)
    (hdiff : DifferentiableAt ℝ (fun x ↦ U x H) (fun j ↦ cartesianFromReduced H (sStar j))) :
    ∀ i ≠ k,
      fderiv ℝ
        (fun y : Fin 3 → ℝ ↦ U (Function.update (fun j ↦ cartesianFromReduced H (sStar j)) i y) H)
        (cartesianFromReduced H (sStar i)) = 0 := by
  intro i hik
  let xStar : Fin N → Fin 3 → ℝ := fun j ↦ cartesianFromReduced H (sStar j)
  let openBox : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1
  have hmem_nhds : openBox ∈ 𝓝 (sStar i) :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds (hint i hik)
  have hupd_cont : Continuous (Function.update sStar i) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hji]; exact continuous_const
  have hmaps : Set.MapsTo (Function.update sStar i) openBox (gaugePinnedReducedSet N k sRef) := by
    intro y hy; refine ⟨fun j ↦ ?_, by rw [Function.update_of_ne hik.symm]; exact hsMem.2⟩
    by_cases hji : j = i
    · subst hji; rw [Function.update_self, mem_unitReducedCell_iff]
      intro a; exact ⟨le_of_lt (hy a trivial).1, (hy a trivial).2⟩
    · rw [Function.update_of_ne hji]; exact hsMem.1 j
  have hmin_at : IsLocalMinOn (reducedPotential U H) (gaugePinnedReducedSet N k sRef)
      (Function.update sStar i (sStar i)) := by rw [Function.update_eq_self]; exact hmin
  have hfderiv_zero :
      fderiv ℝ (fun y : Fin 3 → ℝ ↦ reducedPotential U H (Function.update sStar i y)) (sStar i) =
        0 := (hmin_at.comp_continuousOn hmaps hupd_cont.continuousOn
          (hint i hik)).isLocalMin hmem_nhds |>.fderiv_eq_zero
  have hfun_eq :
      (fun y : Fin 3 → ℝ ↦ reducedPotential U H (Function.update sStar i y)) =
        (fun y : Fin 3 → ℝ ↦ U (Function.update xStar i y) H) ∘ (mulVecCLM H) := funext fun y ↦ by
    change U (fun j ↦ cartesianFromReduced H (Function.update sStar i y j)) H =
      U (Function.update xStar i (H.mulVec y)) H
    congr 1; funext j; by_cases hji : j = i
    · subst hji; simp [cartesianFromReduced_def]
    · simp [xStar, hji]
  have hdiff_at : HasFDerivAt (fun x ↦ U x H) (fderiv ℝ (fun x ↦ U x H) xStar)
      (Function.update xStar i (xStar i)) := by
    rw [Function.update_eq_self]; exact hdiff.hasFDerivAt
  have hchain : HasFDerivAt (fun y : Fin 3 → ℝ ↦ reducedPotential U H (Function.update sStar i y))
      ((fderiv ℝ (fun y : Fin 3 → ℝ ↦ U (Function.update xStar i y) H) (xStar i)).comp
        (mulVecCLM H)) (sStar i) := by
    rw [hfun_eq]
    exact (hdiff_at.comp (xStar i) (hasFDerivAt_update xStar i)).differentiableAt.hasFDerivAt.comp
      (sStar i) (mulVecCLM H).hasFDerivAt
  have hcomp_zero := hchain.fderiv.symm.trans hfderiv_zero
  ext v; have hv := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (H⁻¹.mulVec v)) hcomp_zero
  have hmul : (mulVecCLM H) (H⁻¹.mulVec v) = v := by
    change H.mulVec (H⁻¹.mulVec v) = v
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH), Matrix.one_mulVec]
  simpa [hmul] using hv

/-- For any common-translation-invariant potential differentiable at `x`, the sum of all `N`
atomic Cartesian partial Fréchet derivatives vanishes identically. -/
theorem sum_coordFDeriv_eq_zero_of_translate_invariant {N : ℕ}
    {U : (Fin N → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {H : Matrix (Fin 3) (Fin 3) ℝ} {x : Fin N → Fin 3 → ℝ}
    (htrans : ∀ c : Fin 3 → ℝ, U (fun i ↦ x i + c) H = U x H)
    (hdiff : DifferentiableAt ℝ (fun y ↦ U y H) x) :
    ∑ i : Fin N, fderiv ℝ (fun y : Fin 3 → ℝ ↦ U (Function.update x i y) H) (x i) = 0 := by
  let diagCLM : (Fin 3 → ℝ) →L[ℝ] (Fin N → Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  have hshift : HasFDerivAt (fun c : Fin 3 → ℝ ↦ fun i ↦ x i + c) diagCLM 0 := by
    have hadd : HasFDerivAt (fun c : Fin 3 → ℝ ↦ x + diagCLM c) (0 + diagCLM) 0 :=
      (hasFDerivAt_const x (0 : Fin 3 → ℝ)).fun_add diagCLM.hasFDerivAt
    rwa [zero_add] at hadd
  have hdiff_at : HasFDerivAt (fun y ↦ U y H) (fderiv ℝ (fun y ↦ U y H) x)
      (fun i : Fin N ↦ x i + (0 : Fin 3 → ℝ)) := by simpa only [add_zero] using hdiff.hasFDerivAt
  have hzero : (fderiv ℝ (fun y ↦ U y H) x).comp diagCLM = 0 :=
    (hdiff_at.comp (0 : Fin 3 → ℝ) hshift).unique <| by
      change HasFDerivAt (fun c : Fin 3 → ℝ ↦ U (fun i ↦ x i + c) H) 0 0
      rw [show (fun c : Fin 3 → ℝ ↦ U (fun i ↦ x i + c) H) = fun _ ↦ U x H from funext htrans]
      exact hasFDerivAt_const (𝕜 := ℝ) (U x H) (0 : Fin 3 → ℝ)
  have hslice : ∀ i : Fin N,
      fderiv ℝ (fun y : Fin 3 → ℝ ↦ U (Function.update x i y) H) (x i) =
        (fderiv ℝ (fun y ↦ U y H) x).comp
          (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Fin 3 → ℝ) i) := fun i ↦ by
    have hdiff_u : HasFDerivAt (fun y ↦ U y H) (fderiv ℝ (fun y ↦ U y H) x)
        (Function.update x i (x i)) := by rw [Function.update_eq_self]; exact hdiff.hasFDerivAt
    exact (hdiff_u.comp (x i) (hasFDerivAt_update x i)).fderiv
  ext v
  have hdiag_sum : diagCLM v =
      ∑ i : Fin N, ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ Fin 3 → ℝ) i v := by
    ext j a; rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [diagCLM]
    · intro i _ hij; simp [ContinuousLinearMap.single_apply, Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have h0 := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L v) hzero
  simp only [ContinuousLinearMap.comp_apply, zero_apply, hdiag_sum, map_sum] at h0
  simp only [sum_apply, hslice, ContinuousLinearMap.comp_apply, zero_apply]; exact h0

/-- **Full `N`-atom force equilibrium including the gauge-pinned atom**: at an interior local
minimizer of a translation-invariant potential on `gaugePinnedReducedSet N k sRef`, force
equilibrium holds for every atom `i : Fin N`, including the pinned atom `k`. -/
theorem firstOrderOptimality_all_atoms {N : ℕ}
    {U : (Fin N → Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {H : Matrix (Fin 3) (Fin 3) ℝ} {k : Fin N} {sRef : Fin 3 → ℝ} {sStar : Fin N → Fin 3 → ℝ}
    (hH : IsUnit H) (hsMem : sStar ∈ gaugePinnedReducedSet N k sRef)
    (hmin : IsLocalMinOn (reducedPotential U H) (gaugePinnedReducedSet N k sRef) sStar)
    (hint : ∀ i ≠ k, sStar i ∈ Set.pi Set.univ fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1)
    (htrans : ∀ c : Fin 3 → ℝ,
      U (fun j ↦ cartesianFromReduced H (sStar j) + c) H =
        U (fun j ↦ cartesianFromReduced H (sStar j)) H)
    (hdiff : DifferentiableAt ℝ (fun x ↦ U x H) (fun j ↦ cartesianFromReduced H (sStar j))) :
    ∀ i : Fin N,
      fderiv ℝ
        (fun y : Fin 3 → ℝ ↦ U (Function.update (fun j ↦ cartesianFromReduced H (sStar j)) i y) H)
        (cartesianFromReduced H (sStar i)) = 0 := by
  have huncon := firstOrderOptimality_unconstrained hH hsMem hmin hint hdiff
  have hsum := sum_coordFDeriv_eq_zero_of_translate_invariant htrans hdiff
  intro i; by_cases hik : i = k
  · subst hik; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    have herase : ∑ j ∈ Finset.univ.erase i,
        fderiv ℝ
          (fun y : Fin 3 → ℝ ↦
            U (Function.update (fun m ↦ cartesianFromReduced H (sStar m)) j y) H)
          (cartesianFromReduced H (sStar j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ huncon j (Finset.mem_erase.mp hj).1
    simpa [herase] using hsum
  · exact huncon i hik

end GaugePinnedMinimization

/-! ### Part 4: LAMMPS Virial Cauchy Stress, `O(3)` Objectivity, and Cell Work-Conjugacy -/

section VirialStressAndObjectivity

/-- LAMMPS per-atom stress tensor $\bm{S}^{(i)} := -m_i \bm{v}_i \otimes \bm{v}_i - \bm{W}^{(i)}$
for an atom of mass `m`, velocity `v`, and per-atom virial contribution `Wi`. -/
def lammpsPerAtomStress (m : ℝ) (v : Fin 3 → ℝ) (Wi : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := -(m • Matrix.vecMulVec v v) - Wi
theorem lammpsPerAtomStress_def (m : ℝ) (v : Fin 3 → ℝ) (Wi : Matrix (Fin 3) (Fin 3) ℝ) :
    lammpsPerAtomStress m v Wi = -(m • Matrix.vecMulVec v v) - Wi := by rfl
@[simp, grind =] theorem lammpsPerAtomStress_apply (m : ℝ) (v : Fin 3 → ℝ)
    (Wi : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    lammpsPerAtomStress m v Wi a b = -(m * (v a * v b)) - Wi a b := by
  simp [lammpsPerAtomStress_def, Matrix.vecMulVec_apply]
@[simp, grind =] theorem lammpsPerAtomStress_zero_vel (m : ℝ) (Wi : Matrix (Fin 3) (Fin 3) ℝ) :
    lammpsPerAtomStress m 0 Wi = -Wi := by ext a b; simp
/-- Symmetry of `lammpsPerAtomStress m v Wi` whenever the per-atom virial `Wi` is symmetric. -/
theorem isSymm_lammpsPerAtomStress (m : ℝ) (v : Fin 3 → ℝ) {Wi : Matrix (Fin 3) (Fin 3) ℝ}
    (hWi : Wi.IsSymm) : (lammpsPerAtomStress m v Wi).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, lammpsPerAtomStress_apply, hWi.apply a b]; ring

/-- Volume-averaged virial Cauchy stress tensor $\bm{\sigma}(\bm{H}) := -V(\bm{H})^{-1}\bm{W}$
associated with periodic cell `H` and global virial tensor `W`. -/
def virialCauchyStress (H W : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  -(periodicCellVolume H)⁻¹ • W
theorem virialCauchyStress_def (H W : Matrix (Fin 3) (Fin 3) ℝ) :
    virialCauchyStress H W = -(periodicCellVolume H)⁻¹ • W := by rfl
@[simp, grind =] theorem virialCauchyStress_apply (H W : Matrix (Fin 3) (Fin 3) ℝ)
    (a b : Fin 3) : virialCauchyStress H W a b = -((periodicCellVolume H)⁻¹ * W a b) := by
  simp [virialCauchyStress_def]
/-- Symmetry of `virialCauchyStress H W` whenever the virial tensor `W` is symmetric. -/
theorem isSymm_virialCauchyStress (H : Matrix (Fin 3) (Fin 3) ℝ) {W : Matrix (Fin 3) (Fin 3) ℝ}
    (hW : W.IsSymm) : (virialCauchyStress H W).IsSymm := by
  ext a b; simp [virialCauchyStress_apply, hW.apply a b]
/-- In athermal molecular statics (`v = 0`), volume-averaging the LAMMPS per-atom stresses
recovers `virialCauchyStress H (∑ i, Wi i)`. -/
theorem virialCauchyStress_eq_sum_lammpsPerAtomStress_zero_vel {N : ℕ}
    (H : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin N → ℝ) (Wi : Fin N → Matrix (Fin 3) (Fin 3) ℝ) :
    (periodicCellVolume H)⁻¹ • ∑ i : Fin N, lammpsPerAtomStress (m i) 0 (Wi i) =
      virialCauchyStress H (∑ i : Fin N, Wi i) := by
  simp only [lammpsPerAtomStress_zero_vel, Finset.sum_neg_distrib, smul_neg,
    virialCauchyStress_def, neg_smul]

/-- Pairwise virial tensor $\bm{W} := \frac{1}{2}\sum_i \sum_{j \ne i} \bm{r}_{ij} \otimes
\bm{f}_{ij}$ formed from pair separations `r` and pair force vectors `f`. -/
def pairVirialTensor {N : ℕ} (r f : Fin N → Fin N → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Matrix.vecMulVec (r i j) (f i j)
theorem pairVirialTensor_def {N : ℕ} (r f : Fin N → Fin N → Fin 3 → ℝ) :
    pairVirialTensor r f =
      (1 / 2 : ℝ) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, Matrix.vecMulVec (r i j) (f i j) := by
  rfl
@[simp, grind =] theorem pairVirialTensor_apply {N : ℕ} (r f : Fin N → Fin N → Fin 3 → ℝ)
    (a b : Fin 3) :
    pairVirialTensor r f a b =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, r i j a * f i j b := by
  simp [pairVirialTensor_def, Matrix.sum_apply, Matrix.vecMulVec_apply]
/-- Global EAM virial tensor evaluated from `selectedSepVec` and `eamPairForceVec`. -/
def eamVirialTensor {N : ℕ} (Femb' φ' ψ' ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  pairVirialTensor (selectedSepVec H nImg x) (eamPairForceVec Femb' φ' ψ' ψ H nImg x)
theorem eamVirialTensor_def {N : ℕ} (Femb' φ' ψ' ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) :
    eamVirialTensor Femb' φ' ψ' ψ H nImg x =
      pairVirialTensor (selectedSepVec H nImg x) (eamPairForceVec Femb' φ' ψ' ψ H nImg x) := by
  rfl
/-- Unconditional symmetry of `eamVirialTensor` by collinearity of each EAM pair force with its
pair separation vector. -/
theorem isSymm_eamVirialTensor {N : ℕ} (Femb' φ' ψ' ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) :
    (eamVirialTensor Femb' φ' ψ' ψ H nImg x).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, eamVirialTensor_def, pairVirialTensor_apply,
    eamPairForceVec_def, Pi.smul_apply, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
/-- Volume-averaged EAM virial Cauchy stress $\bm{\sigma}(\bm{H}) := -V(\bm{H})^{-1}\bm{W}$ for an
atomic configuration `x` in periodic cell `H`. -/
def eamVirialCauchyStress {N : ℕ} (Femb' φ' ψ' ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  virialCauchyStress H (eamVirialTensor Femb' φ' ψ' ψ H nImg x)
theorem eamVirialCauchyStress_def {N : ℕ} (Femb' φ' ψ' ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) :
    eamVirialCauchyStress Femb' φ' ψ' ψ H nImg x =
      virialCauchyStress H (eamVirialTensor Femb' φ' ψ' ψ H nImg x) := by rfl
/-- Unconditional symmetry of `eamVirialCauchyStress`. -/
theorem isSymm_eamVirialCauchyStress {N : ℕ} (Femb' φ' ψ' ψ : ℝ → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) :
    (eamVirialCauchyStress Femb' φ' ψ' ψ H nImg x).IsSymm :=
  isSymm_virialCauchyStress H (isSymm_eamVirialTensor Femb' φ' ψ' ψ H nImg x)

private lemma norm_toLp_mulVec_of_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    ‖WithLp.toLp 2 (Q.mulVec v)‖ = ‖WithLp.toLp 2 v‖ := by
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hQ
  have hdot : Q.mulVec v ⬝ᵥ Q.mulVec v = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQtQ, Matrix.vecMul_one]
  have hnorm : ∀ w : Fin 3 → ℝ, ‖WithLp.toLp 2 w‖ = Real.sqrt (w ⬝ᵥ w) := fun w ↦ by
    rw [EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs, sq]
  rw [hnorm, hnorm, hdot]
private lemma spatialCauchyPushforward_vecMulVec (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : Fin 3 → ℝ) :
    spatialCauchyPushforward Q (Matrix.vecMulVec u v) =
      Matrix.vecMulVec (Q.mulVec u) (Q.mulVec v) := by
  ext a b; simp only [spatialCauchyPushforward_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct]
  calc ∑ k : Fin 3, (∑ l : Fin 3, Q a l * (u l * v k)) * Q b k
      = ∑ k : Fin 3, (∑ l : Fin 3, Q a l * u l) * (Q b k * v k) :=
          Finset.sum_congr rfl fun k _ ↦ by simp only [← mul_assoc, ← Finset.sum_mul]; ring
    _ = (∑ l : Fin 3, Q a l * u l) * ∑ k : Fin 3, Q b k * v k := by rw [← Finset.mul_sum]

/-- Linear equivariance of `selectedSepVec` under simultaneous left action `A * H` on the cell
and `A.mulVec` on atomic Cartesian positions. -/
theorem selectedSepVec_mul {N : ℕ} (A H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (i j : Fin N) :
    selectedSepVec (A * H) nImg (fun m ↦ A.mulVec (x m)) i j =
      A.mulVec (selectedSepVec H nImg x i j) := by
  rw [selectedSepVec_def, selectedSepVec_def, periodicSepVec_def, periodicSepVec_def,
    ← Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add]
/-- `O(3)` invariance of periodic interatomic distances `selectedDist`. -/
theorem selectedDist_mul_of_mem_orthogonalGroup {N : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (i j : Fin N) :
    selectedDist (Q * H) nImg (fun m ↦ Q.mulVec (x m)) i j = selectedDist H nImg x i j := by
  change ‖WithLp.toLp 2 (selectedSepVec (Q * H) nImg (fun m ↦ Q.mulVec (x m)) i j)‖ =
    ‖WithLp.toLp 2 (selectedSepVec H nImg x i j)‖
  rw [selectedSepVec_mul, norm_toLp_mulVec_of_mem_orthogonalGroup hQ]
/-- `O(3)` invariance of the EAM host electron density `eamHostDensity`. -/
theorem eamHostDensity_mul_of_mem_orthogonalGroup {N : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) (i : Fin N) :
    eamHostDensity ψ (Q * H) nImg (fun m ↦ Q.mulVec (x m)) i = eamHostDensity ψ H nImg x i := by
  simp only [eamHostDensity_def, selectedDist_mul_of_mem_orthogonalGroup hQ]
/-- `O(3)` frame invariance of the total EAM potential energy `eamPotentialEnergy`. -/
theorem eamPotentialEnergy_mul_of_mem_orthogonalGroup {N : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (Femb φ ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) :
    eamPotentialEnergy Femb φ ψ (Q * H) nImg (fun m ↦ Q.mulVec (x m)) =
      eamPotentialEnergy Femb φ ψ H nImg x := by
  simp only [eamPotentialEnergy_def, eamHostDensity_mul_of_mem_orthogonalGroup hQ,
    selectedDist_mul_of_mem_orthogonalGroup hQ]
/-- `O(3)` equivariance of the EAM pair force vector `eamPairForceVec`. -/
theorem eamPairForceVec_mul_of_mem_orthogonalGroup {N : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (Femb' φ' ψ' ψ : ℝ → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ)
    (i j : Fin N) :
    eamPairForceVec Femb' φ' ψ' ψ (Q * H) nImg (fun m ↦ Q.mulVec (x m)) i j =
      Q.mulVec (eamPairForceVec Femb' φ' ψ' ψ H nImg x i j) := by
  rw [eamPairForceVec_def, eamPairForceVec_def, eamHostDensity_mul_of_mem_orthogonalGroup hQ,
    eamHostDensity_mul_of_mem_orthogonalGroup hQ, selectedDist_mul_of_mem_orthogonalGroup hQ,
    selectedSepVec_mul, Matrix.mulVec_smul]
/-- `O(3)` conjugation equivariance of `eamVirialTensor` via `spatialCauchyPushforward`. -/
theorem eamVirialTensor_mul_of_mem_orthogonalGroup {N : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (Femb' φ' ψ' ψ : ℝ → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ) (x : Fin N → Fin 3 → ℝ) :
    eamVirialTensor Femb' φ' ψ' ψ (Q * H) nImg (fun m ↦ Q.mulVec (x m)) =
      spatialCauchyPushforward Q (eamVirialTensor Femb' φ' ψ' ψ H nImg x) := by
  simp only [eamVirialTensor_def, pairVirialTensor_def, spatialCauchyPushforward_def,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [selectedSepVec_mul, eamPairForceVec_mul_of_mem_orthogonalGroup hQ,
    ← spatialCauchyPushforward_def, spatialCauchyPushforward_vecMulVec]
/-- `SO(3)` spatial objectivity of the EAM virial Cauchy stress `eamVirialCauchyStress`. -/
theorem eamVirialCauchyStress_mul_of_mem_specialOrthogonalGroup {N : ℕ}
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (Femb' φ' ψ' ψ : ℝ → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ)
    (x : Fin N → Fin 3 → ℝ) :
    eamVirialCauchyStress Femb' φ' ψ' ψ (Q * H) nImg (fun m ↦ Q.mulVec (x m)) =
      spatialCauchyPushforward Q (eamVirialCauchyStress Femb' φ' ψ' ψ H nImg x) := by
  obtain ⟨hQorth, hQdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hQ
  have hvol : periodicCellVolume (Q * H) = periodicCellVolume H := by
    rw [periodicCellVolume_def, periodicCellVolume_def, Matrix.det_mul, hQdet, one_mul]
  rw [eamVirialCauchyStress_def, eamVirialCauchyStress_def,
    eamVirialTensor_mul_of_mem_orthogonalGroup hQorth, virialCauchyStress_def,
    virialCauchyStress_def, hvol, spatialCauchyPushforward_def, spatialCauchyPushforward_def]
  simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- Reduced-coordinate EAM energy $\widehat{U}(\bm{s}; \bm{H}) := U(\bm{H}\bm{s}_1, \dots,
\bm{H}\bm{s}_N; \bm{H})$ viewed as a function of the periodic cell matrix `H` at fixed reduced
coordinates `s`. -/
def reducedEamEnergy {N : ℕ} (Femb φ ψ : ℝ → ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ)
    (s : Fin N → Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  eamPotentialEnergy Femb φ ψ H nImg (fun i ↦ cartesianFromReduced H (s i))
theorem reducedEamEnergy_def {N : ℕ} (Femb φ ψ : ℝ → ℝ) (nImg : Fin N → Fin N → Fin 3 → ℤ)
    (s : Fin N → Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    reducedEamEnergy Femb φ ψ nImg s H =
      eamPotentialEnergy Femb φ ψ H nImg (fun i ↦ cartesianFromReduced H (s i)) := by rfl
/-- `O(3)` left-multiplication invariance of `reducedEamEnergy`: rotating the cell `H ↦ Q * H` at
fixed reduced coordinates preserves the EAM potential energy identically. -/
theorem reducedEamEnergy_mul_of_mem_orthogonalGroup {N : ℕ} {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (Femb φ ψ : ℝ → ℝ)
    (nImg : Fin N → Fin N → Fin 3 → ℤ) (s : Fin N → Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    reducedEamEnergy Femb φ ψ nImg s (Q * H) = reducedEamEnergy Femb φ ψ nImg s H := by
  have hcart : (fun i ↦ cartesianFromReduced (Q * H) (s i)) =
      fun i ↦ Q.mulVec (cartesianFromReduced H (s i)) :=
    funext fun i ↦ by simp only [cartesianFromReduced_def, Matrix.mulVec_mulVec]
  rw [reducedEamEnergy_def, reducedEamEnergy_def, hcart,
    eamPotentialEnergy_mul_of_mem_orthogonalGroup hQ]

private def evalMulVecCLM (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.mulVec w
      map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ w
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }

/-- **Cell-derivative virial work-conjugacy**: at fixed reduced coordinates `s` in an invertible
periodic cell `H`, the Fréchet derivative of `reducedEamEnergy` with respect to `H` equals
`-tensorColon (W * H⁻¹ᵀ) ΔH = tensorColon (pk1FromCauchy H σ) ΔH`, where `W` is `eamVirialTensor`
and `σ` is `eamVirialCauchyStress`. -/
theorem hasFDerivAt_reducedEamEnergy_eq_virial {N : ℕ} {Femb Femb' φ φ' ψ ψ' : ℝ → ℝ}
    {H : Matrix (Fin 3) (Fin 3) ℝ} {nImg : Fin N → Fin N → Fin 3 → ℤ}
    {s : Fin N → Fin 3 → ℝ} (hH : IsUnit H) (hn : IsAntisymmImageTable nImg)
    (hdist : ∀ i : Fin N, ∀ j ≠ i,
      selectedDist H nImg (fun m ↦ cartesianFromReduced H (s m)) i j ≠ 0)
    (hFemb : ∀ i : Fin N, HasDerivAt Femb
      (Femb' (eamHostDensity ψ H nImg (fun m ↦ cartesianFromReduced H (s m)) i))
      (eamHostDensity ψ H nImg (fun m ↦ cartesianFromReduced H (s m)) i))
    (hφ : ∀ i : Fin N, ∀ j ≠ i, HasDerivAt φ
      (φ' (selectedDist H nImg (fun m ↦ cartesianFromReduced H (s m)) i j))
      (selectedDist H nImg (fun m ↦ cartesianFromReduced H (s m)) i j))
    (hψ : ∀ i : Fin N, ∀ j ≠ i, HasDerivAt ψ
      (ψ' (selectedDist H nImg (fun m ↦ cartesianFromReduced H (s m)) i j))
      (selectedDist H nImg (fun m ↦ cartesianFromReduced H (s m)) i j)) :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ,
      HasFDerivAt (reducedEamEnergy Femb φ ψ nImg s) L H ∧
      (∀ ΔH : Matrix (Fin 3) (Fin 3) ℝ, L ΔH = -tensorColon
        (eamVirialTensor Femb' φ' ψ' ψ H nImg (fun m ↦ cartesianFromReduced H (s m)) * H⁻¹ᵀ) ΔH) ∧
      (∀ ΔH : Matrix (Fin 3) (Fin 3) ℝ, L ΔH = tensorColon (pk1FromCauchy H
        (eamVirialCauchyStress Femb' φ' ψ' ψ H nImg (fun m ↦ cartesianFromReduced H (s m))))
        ΔH) := by
  let x : Fin N → Fin 3 → ℝ := fun m ↦ cartesianFromReduced H (s m)
  let d : Fin N → Fin N → Fin 3 → ℝ := fun i j ↦ s j - s i + fun c ↦ (nImg i j c : ℝ)
  let Lsep : Fin N → Fin N → Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) :=
    fun i j ↦ evalMulVecCLM (d i j)
  have hLanti : ∀ i j, Lsep j i = -Lsep i j := fun i j ↦ by
    ext M a; have hd : d j i = -d i j := by
      ext c; simp only [d, hn i j, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Int.cast_neg]; ring
    change M.mulVec (d j i) a = -(M.mulVec (d i j) a); rw [hd, Matrix.mulVec_neg, Pi.neg_apply]
  have hsep : ∀ i, ∀ j ≠ i,
      HasFDerivAt (fun G ↦ selectedSepVec G nImg (fun m ↦ cartesianFromReduced G (s m)) i j)
        (Lsep i j) H := fun i j _ ↦ by
    have hfun : (fun G ↦ selectedSepVec G nImg (fun m ↦ cartesianFromReduced G (s m)) i j) =
        Lsep i j := funext fun G ↦ by
      rw [selectedSepVec_def, periodicSepVec_cartesianFromReduced]; rfl
    rw [hfun]; exact (Lsep i j).hasFDerivAt
  have hfd := hasFDerivAt_eamPotentialEnergy_of_sep (H := fun G ↦ G)
    (x := fun G m ↦ cartesianFromReduced G (s m)) (Lsep := Lsep) hn hLanti hdist hsep hFemb hφ hψ
  have hvir : ∀ ΔH : Matrix (Fin 3) (Fin 3) ℝ,
      ((-(1 / 2 : ℝ)) • ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        ∑ a : Fin 3, (eamPairForceVec Femb' φ' ψ' ψ H nImg x i j a) •
          ((ContinuousLinearMap.proj (R := ℝ) a).comp (Lsep i j))) ΔH =
      -tensorColon (eamVirialTensor Femb' φ' ψ' ψ H nImg x * H⁻¹ᵀ) ΔH := by
    have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
    have hd_eq : ∀ i j, d i j = H⁻¹.mulVec (selectedSepVec H nImg x i j) := fun i j ↦ by
      rw [selectedSepVec_def, periodicSepVec_cartesianFromReduced, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul H hHdet, Matrix.one_mulVec]
    have hsymm := (isSymm_eamVirialTensor Femb' φ' ψ' ψ H nImg x).eq
    intro ΔH; rw [← tensorColon_mul_right, ← hsymm]
    simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, tensorColon_apply, Matrix.transpose_apply,
      eamVirialTensor_def, pairVirialTensor_apply]
    have hcomm : ∀ h : Fin N → Fin N → Fin 3 → ℝ,
        (∑ a : Fin 3, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, h i j a) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3, h i j a := fun h ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    have hrhs : ∑ a : Fin 3, ∑ c : Fin 3,
        (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          selectedSepVec H nImg x i j c * eamPairForceVec Femb' φ' ψ' ψ H nImg x i j a) *
          (ΔH * H⁻¹) a c =
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          ∑ a : Fin 3, ∑ c : Fin 3, selectedSepVec H nImg x i j c *
            (eamPairForceVec Femb' φ' ψ' ψ H nImg x i j a * (ΔH * H⁻¹) a c) := by
      simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum, hcomm, mul_assoc]
    rw [hrhs, neg_mul, neg_inj]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun a _ ↦ ?_
    change eamPairForceVec Femb' φ' ψ' ψ H nImg x i j a * ΔH.mulVec (d i j) a = _
    rw [hd_eq i j, Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hdet_ne : H.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det H).mp hH)
  have hpk1 : pk1FromCauchy H (eamVirialCauchyStress Femb' φ' ψ' ψ H nImg x) =
      -(eamVirialTensor Femb' φ' ψ' ψ H nImg x * H⁻¹ᵀ) := by
    rw [pk1FromCauchy_def, eamVirialCauchyStress_def, virialCauchyStress_def,
      periodicCellVolume_def, Matrix.smul_mul, smul_smul, mul_neg, mul_inv_cancel₀ hdet_ne,
      neg_one_smul]
  exact ⟨_, hfd, hvir, fun ΔH ↦ by rw [hpk1, tensorColon_neg_left]; exact hvir ΔH⟩

/-- Non-unique local force decompositions producing identical virtual cell stress power yield the
exact same global virial tensor and volume-averaged Cauchy stress. -/
theorem virialCauchyStress_unique_of_cell_power_eq {H W₁ W₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : IsUnit H)
    (hpow : ∀ ΔH : Matrix (Fin 3) (Fin 3) ℝ,
      -tensorColon (W₁ * H⁻¹ᵀ) ΔH = -tensorColon (W₂ * H⁻¹ᵀ) ΔH) :
    W₁ = W₂ ∧ virialCauchyStress H W₁ = virialCauchyStress H W₂ := by
  have hmul : W₁ * H⁻¹ᵀ = W₂ * H⁻¹ᵀ := by
    ext a b
    simpa only [tensorColon_single_right, mul_one] using neg_inj.mp (hpow (Matrix.single a b 1))
  have hinvT : H⁻¹ᵀ * Hᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH),
      Matrix.transpose_one]
  have hW : W₁ = W₂ := by
    calc W₁ = W₁ * H⁻¹ᵀ * Hᵀ := by rw [Matrix.mul_assoc, hinvT, Matrix.mul_one]
      _ = W₂ * H⁻¹ᵀ * Hᵀ := by rw [hmul]
      _ = W₂ := by rw [Matrix.mul_assoc, hinvT, Matrix.mul_one]
  exact ⟨hW, hW ▸ rfl⟩

end VirialStressAndObjectivity

end Papers.arxiv_2605_25286
