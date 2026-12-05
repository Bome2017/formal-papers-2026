module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Agarwal, "A Power-Diagram Upper Bound
   for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (v1),
   https://arxiv.org/abs/2610.13962. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import Papers.arxiv_2610_13962.GenericDefs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Removal of Genericity: Density of Generic Strict Disk Packings

This module establishes the density of strictly feasible unit-square disk packings whose clipped
Laguerre power diagrams are generic (`IsGenericClippedPowerDiagram`), allowing global upper bounds
proved on generic configurations to extend by continuity to all positive-radius packings.

## Main declarations

- `Papers.arxiv_2610_13962.powerAffineFunc`, `Papers.arxiv_2610_13962.diskToAffineCoeff`,
  `Papers.arxiv_2610_13962.laguerrePower_eq_norm_sq_add_powerAffineFunc`,
  `Papers.arxiv_2610_13962.clippedPowerCell_eq_lowerEnvelope`: affine comparison functions
  $\ell_{a, b}(x) = \langle a, x \rangle + b$, parameter-to-coefficient map, and lower-envelope
  characterization of clipped power cells.
- `Papers.arxiv_2610_13962.diskParamMap`, `Papers.arxiv_2610_13962.diskParamFDeriv`,
  `Papers.arxiv_2610_13962.hasFDerivAt_diskParamMap`,
  `Papers.arxiv_2610_13962.det_diskParamFDeriv`, `Papers.arxiv_2610_13962.affineCoeffToDisk`,
  `Papers.arxiv_2610_13962.diskToAffineOpenPartialHomeomorph`: coordinate Fréchet derivative with
  Jacobian determinant $-8 r \ne 0$ for $r > 0$ and open partial homeomorphism on $\{r > 0\}$.
- `Papers.arxiv_2610_13962.exists_affineCoeff_near_generic`,
  `Papers.arxiv_2610_13962.IsUnitSquareDiskPacking.exists_strict_generic_near`,
  `Papers.arxiv_2610_13962.IsUnitSquareDiskPacking.exists_tendsto_strict_generic`,
  `Papers.arxiv_2610_13962.IsUnitSquareDiskPacking.mem_closure_strict_generic`,
  `Papers.arxiv_2610_13962.setOf_isUnitSquareDiskPacking_subset_closure_strict_generic`:
  two-stage affine perturbation and metric, sequential, and closure density of generic strict
  unit-square disk packings under standard Lean axioms.

## Source correspondence

- `sections/proof.tex` (`\label{subsec:remove-genericity}`, `\label{lem:generic-density}`,
  lines 658--703): `powerAffineFunc`, `diskToAffineCoeff`,
  `laguerrePower_eq_norm_sq_add_powerAffineFunc`, `clippedPowerCell_eq_lowerEnvelope`,
  `diskParamMap`, `hasFDerivAt_diskParamMap`, `det_diskParamFDeriv`, `affineCoeffToDisk`,
  `diskToAffineOpenPartialHomeomorph`, `exists_affineCoeff_near_generic`,
  `IsUnitSquareDiskPacking.exists_strict_generic_near`,
  `IsUnitSquareDiskPacking.exists_tendsto_strict_generic`,
  `setOf_isUnitSquareDiskPacking_subset_closure_strict_generic`.

-/

public section

namespace Papers.arxiv_2610_13962

open EuclideanGeometry Function Metric Real Set
open scoped RealInnerProductSpace

private abbrev P2 := EuclideanSpace ℝ (Fin 2)

/-! ### Affine lower-envelope representation, Jacobian $-8r$, and positive-radius inverse -/

section AffineEnvelopeAndJacobian

/-- The affine comparison function $\ell_{a, b}(x) = \langle a, x \rangle + b$ associated with
slope vector $a \in \mathbb{R}^2$ and scalar intercept $b \in \mathbb{R}$. -/
noncomputable def powerAffineFunc (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪a, x⟫ + b
/-- Function-level unfolding of `powerAffineFunc`. -/
lemma powerAffineFunc_def (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    powerAffineFunc a b = fun x ↦ ⟪a, x⟫ + b := by rfl
@[simp, grind =] lemma powerAffineFunc_apply (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : powerAffineFunc a b x = ⟪a, x⟫ + b := by rfl

/-- The parameter-to-coefficient map $(z, r) \mapsto (-2 z, \|z\|^2 - r^2)$ sending a disk center
and radius to the slope and intercept of its affine Laguerre comparison function. -/
noncomputable def diskToAffineCoeff (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ := ((-2 : ℝ) • z, ‖z‖ ^ 2 - r ^ 2)
/-- Definitional unfolding of `diskToAffineCoeff`. -/
lemma diskToAffineCoeff_def (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    diskToAffineCoeff z r = ((-2 : ℝ) • z, ‖z‖ ^ 2 - r ^ 2) := by rfl
@[simp, grind =] lemma diskToAffineCoeff_fst (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (diskToAffineCoeff z r).1 = (-2 : ℝ) • z := by rfl
@[simp, grind =] lemma diskToAffineCoeff_snd (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (diskToAffineCoeff z r).2 = ‖z‖ ^ 2 - r ^ 2 := by rfl

/-- Decomposing the Laguerre power $\|x - z\|^2 - r^2$ into $\|x\|^2$ plus the affine comparison
function $\ell_i(x) = -2\langle z, x \rangle + \|z\|^2 - r^2$. -/
theorem laguerrePower_eq_norm_sq_add_powerAffineFunc (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.laguerrePower z (r ^ 2) x =
      ‖x‖ ^ 2 + powerAffineFunc (diskToAffineCoeff z r).1 (diskToAffineCoeff z r).2 x := by
  rw [Metric.laguerrePower_def, dist_eq_norm, norm_sub_sq_real, diskToAffineCoeff_fst,
    diskToAffineCoeff_snd, powerAffineFunc_apply, inner_smul_left, real_inner_comm z x]
  simp only [conj_trivial]; ring

/-- Comparing two Laguerre powers at $x$ is equivalent to comparing their affine functions. -/
theorem laguerrePower_le_iff_powerAffineFunc_le (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.laguerrePower z₁ (r₁ ^ 2) x ≤ Metric.laguerrePower z₂ (r₂ ^ 2) x ↔
      powerAffineFunc (diskToAffineCoeff z₁ r₁).1 (diskToAffineCoeff z₁ r₁).2 x ≤
        powerAffineFunc (diskToAffineCoeff z₂ r₂).1 (diskToAffineCoeff z₂ r₂).2 x := by
  rw [laguerrePower_eq_norm_sq_add_powerAffineFunc, laguerrePower_eq_norm_sq_add_powerAffineFunc,
    add_le_add_iff_left]

/-- Equality of two Laguerre powers at $x$ is equivalent to equality of their affine functions. -/
theorem laguerrePower_eq_iff_powerAffineFunc_eq (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Metric.laguerrePower z₁ (r₁ ^ 2) x = Metric.laguerrePower z₂ (r₂ ^ 2) x ↔
      powerAffineFunc (diskToAffineCoeff z₁ r₁).1 (diskToAffineCoeff z₁ r₁).2 x =
        powerAffineFunc (diskToAffineCoeff z₂ r₂).1 (diskToAffineCoeff z₂ r₂).2 x := by
  rw [laguerrePower_eq_norm_sq_add_powerAffineFunc, laguerrePower_eq_norm_sq_add_powerAffineFunc,
    add_right_inj]

/-- Lower-envelope representation of `clippedPowerCell` inside $[0, 1]^2$ via `powerAffineFunc`. -/
theorem clippedPowerCell_eq_lowerEnvelope {n : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin 2)) (r : Fin n → ℝ) (i : Fin n) :
    clippedPowerCell z r i =
      {x ∈ unitCoordSquare | ∀ j : Fin n,
        powerAffineFunc (diskToAffineCoeff (z i) (r i)).1 (diskToAffineCoeff (z i) (r i)).2 x ≤
        powerAffineFunc (diskToAffineCoeff (z j) (r j)).1 (diskToAffineCoeff (z j) (r j)).2 x} := by
  ext x; simp only [mem_clippedPowerCell_iff_laguerrePower, mem_ofPred_eq,
    laguerrePower_le_iff_powerAffineFunc_le]

/-- Coordinate form $(z_1, z_2, r) \mapsto (-2 z_1, -2 z_2, z_1^2 + z_2^2 - r^2)$ on $\mathbb{R}^3$.
-/
noncomputable def diskParamMap (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![-2 * p 0, -2 * p 1, p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2]
/-- Function-level unfolding of `diskParamMap`. -/
lemma diskParamMap_def :
    diskParamMap = fun p : Fin 3 → ℝ ↦ ![-2 * p 0, -2 * p 1, p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2] := by rfl
@[simp, grind =] lemma diskParamMap_apply_zero (p : Fin 3 → ℝ) : diskParamMap p 0 = -2 * p 0 := by
  rfl
@[simp, grind =] lemma diskParamMap_apply_one (p : Fin 3 → ℝ) : diskParamMap p 1 = -2 * p 1 := by
  rfl
@[simp, grind =] lemma diskParamMap_apply_two (p : Fin 3 → ℝ) :
    diskParamMap p 2 = p 0 ^ 2 + p 1 ^ 2 - p 2 ^ 2 := by rfl

/-- Compatibility between `diskParamMap` in coordinates and `diskToAffineCoeff`. -/
theorem diskParamMap_coord_eq (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    diskParamMap ![z 0, z 1, r] =
      ![(diskToAffineCoeff z r).1 0, (diskToAffineCoeff z r).1 1, (diskToAffineCoeff z r).2] := by
  have hnorm : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  ext k; fin_cases k <;> simp [diskParamMap_def, hnorm]

/-- The Fréchet derivative of `diskParamMap` at $p = (z_1, z_2, r) \in \mathbb{R}^3$. -/
noncomputable def diskParamFDeriv (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi
    ![(-2 : ℝ) • ContinuousLinearMap.proj 0, (-2 : ℝ) • ContinuousLinearMap.proj 1,
      (2 * p 0) • ContinuousLinearMap.proj 0 + (2 * p 1) • ContinuousLinearMap.proj 1 -
        (2 * p 2) • ContinuousLinearMap.proj 2]
/-- Definitional unfolding of `diskParamFDeriv`. -/
lemma diskParamFDeriv_def (p : Fin 3 → ℝ) :
    diskParamFDeriv p = ContinuousLinearMap.pi
      ![(-2 : ℝ) • ContinuousLinearMap.proj 0, (-2 : ℝ) • ContinuousLinearMap.proj 1,
        (2 * p 0) • ContinuousLinearMap.proj 0 + (2 * p 1) • ContinuousLinearMap.proj 1 -
          (2 * p 2) • ContinuousLinearMap.proj 2] := by rfl

private lemma hasFDerivAt_coord_sq (p : Fin 3 → ℝ) (k : Fin 3) :
    HasFDerivAt (fun q : Fin 3 → ℝ ↦ q k ^ 2)
      ((2 * p k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) p := by
  have hk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt (x := p)
  have hmul := hk.mul hk; rw [← add_smul, ← two_mul] at hmul
  convert hmul using 1; · ext q; exact sq (q k)
  · rfl

/-- `diskParamMap` has Fréchet derivative `diskParamFDeriv p` at every $p \in \mathbb{R}^3$. -/
theorem hasFDerivAt_diskParamMap (p : Fin 3 → ℝ) :
    HasFDerivAt diskParamMap (diskParamFDeriv p) p := by
  rw [diskParamMap_def, diskParamFDeriv_def, hasFDerivAt_pi]; intro i; fin_cases i
  · exact ((-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
  · exact ((-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    convert ((hasFDerivAt_coord_sq p 0).add (hasFDerivAt_coord_sq p 1)).sub
      (hasFDerivAt_coord_sq p 2) using 1

/-- The Jacobian determinant of `diskParamMap` at $p = (z_1, z_2, r)$ equals $-8 r$. -/
theorem det_diskParamFDeriv (p : Fin 3 → ℝ) : (diskParamFDeriv p).toLinearMap.det = -8 * p 2 := by
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, diskParamFDeriv_def]; ring

/-- For positive radius $r = p_2 > 0$, the Jacobian determinant of `diskParamMap` is nonzero. -/
theorem det_diskParamFDeriv_ne_zero {p : Fin 3 → ℝ} (hr : 0 < p 2) :
    (diskParamFDeriv p).toLinearMap.det ≠ 0 := by rw [det_diskParamFDeriv]; linarith

/-- Explicit inverse $(a, b) \mapsto (-\frac{1}{2} a, \sqrt{\|a\|^2 / 4 - b})$ recovering a disk
center and nonnegative radius from its affine comparison coefficients. -/
noncomputable def affineCoeffToDisk (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    EuclideanSpace ℝ (Fin 2) × ℝ := ((-1 / 2 : ℝ) • a, Real.sqrt (‖a‖ ^ 2 / 4 - b))
/-- Definitional unfolding of `affineCoeffToDisk`. -/
lemma affineCoeffToDisk_def (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    affineCoeffToDisk a b = ((-1 / 2 : ℝ) • a, Real.sqrt (‖a‖ ^ 2 / 4 - b)) := by rfl
@[simp, grind =] lemma affineCoeffToDisk_fst (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    (affineCoeffToDisk a b).1 = (-1 / 2 : ℝ) • a := by rfl
@[simp, grind =] lemma affineCoeffToDisk_snd (a : EuclideanSpace ℝ (Fin 2)) (b : ℝ) :
    (affineCoeffToDisk a b).2 = Real.sqrt (‖a‖ ^ 2 / 4 - b) := by rfl

/-- Evaluating $\|a\|^2 / 4 - b$ at $(a, b) = \mathrm{diskToAffineCoeff}(z, r)$ recovers $r^2$. -/
theorem norm_sq_div_four_sub_diskToAffineCoeff (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ‖(diskToAffineCoeff z r).1‖ ^ 2 / 4 - (diskToAffineCoeff z r).2 = r ^ 2 := by
  rw [diskToAffineCoeff_fst, diskToAffineCoeff_snd, norm_smul, Real.norm_eq_abs]; norm_num; ring

/-- Left-inverse identity on the nonnegative-radius locus $r \ge 0$. -/
theorem affineCoeffToDisk_diskToAffineCoeff {z : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    affineCoeffToDisk (diskToAffineCoeff z r).1 (diskToAffineCoeff z r).2 = (z, r) := by
  ext : 1
  · rw [affineCoeffToDisk_fst, diskToAffineCoeff_fst, smul_smul]; norm_num
  · rw [affineCoeffToDisk_snd, norm_sq_div_four_sub_diskToAffineCoeff, Real.sqrt_sq hr]

/-- Right-inverse identity on the feasible affine-coefficient locus $\|a\|^2 / 4 - b \ge 0$. -/
theorem diskToAffineCoeff_affineCoeffToDisk {a : EuclideanSpace ℝ (Fin 2)} {b : ℝ}
    (h : 0 ≤ ‖a‖ ^ 2 / 4 - b) :
    diskToAffineCoeff (affineCoeffToDisk a b).1 (affineCoeffToDisk a b).2 = (a, b) := by
  ext : 1
  · rw [diskToAffineCoeff_fst, affineCoeffToDisk_fst, smul_smul]; norm_num
  · rw [diskToAffineCoeff_snd, affineCoeffToDisk_fst, affineCoeffToDisk_snd, norm_smul,
      Real.norm_eq_abs, Real.sq_sqrt h]; norm_num; ring

/-- Continuity of the uncurried parameter-to-coefficient map `diskToAffineCoeff`. -/
theorem continuous_diskToAffineCoeff :
    Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ diskToAffineCoeff q.1 q.2) := by
  have h1 : Continuous (Prod.fst : P2 × ℝ → P2) := continuous_fst
  have h2 : Continuous (Prod.snd : P2 × ℝ → ℝ) := continuous_snd
  simp only [diskToAffineCoeff_def]
  exact (h1.const_smul (-2 : ℝ)).prodMk ((h1.norm.pow 2).sub (h2.pow 2))

/-- Continuity of the uncurried coefficient-to-disk map `affineCoeffToDisk`. -/
theorem continuous_affineCoeffToDisk :
    Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ affineCoeffToDisk q.1 q.2) := by
  have h1 : Continuous (Prod.fst : P2 × ℝ → P2) := continuous_fst
  have h2 : Continuous (Prod.snd : P2 × ℝ → ℝ) := continuous_snd
  simp only [affineCoeffToDisk_def]
  exact (h1.const_smul (-1 / 2 : ℝ)).prodMk
    (Real.continuous_sqrt.comp (((h1.norm.pow 2).div_const 4).sub h2))

/-- Open partial homeomorphism between positive-radius disks $\{(z, r) \mid 0 < r\}$ and feasible
affine coefficients $\{(a, b) \mid 0 < \|a\|^2 / 4 - b\}$. -/
noncomputable def diskToAffineOpenPartialHomeomorph :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) (EuclideanSpace ℝ (Fin 2) × ℝ) where
  toFun q := diskToAffineCoeff q.1 q.2
  invFun q := affineCoeffToDisk q.1 q.2
  source := {q | 0 < q.2}
  target := {q | 0 < ‖q.1‖ ^ 2 / 4 - q.2}
  map_source' _ hq := by
    rw [mem_ofPred_eq] at hq ⊢; rw [norm_sq_div_four_sub_diskToAffineCoeff]; exact sq_pos_of_pos hq
  map_target' _ hq := by
    rw [mem_ofPred_eq] at hq ⊢; rw [affineCoeffToDisk_snd]; exact Real.sqrt_pos.mpr hq
  left_inv' _ hq := affineCoeffToDisk_diskToAffineCoeff (le_of_lt hq)
  right_inv' _ hq := diskToAffineCoeff_affineCoeffToDisk (le_of_lt hq)
  open_source := isOpen_lt continuous_const continuous_snd
  open_target := isOpen_lt continuous_const
    (((continuous_fst.norm.pow 2).div_const 4).sub continuous_snd)
  continuousOn_toFun := continuous_diskToAffineCoeff.continuousOn
  continuousOn_invFun := continuous_affineCoeffToDisk.continuousOn

@[simp, grind =] lemma diskToAffineOpenPartialHomeomorph_source :
    diskToAffineOpenPartialHomeomorph.source = {q | 0 < q.2} := by rfl
@[simp, grind =] lemma diskToAffineOpenPartialHomeomorph_target :
    diskToAffineOpenPartialHomeomorph.target = {q | 0 < ‖q.1‖ ^ 2 / 4 - q.2} := by rfl
@[simp, grind =] lemma diskToAffineOpenPartialHomeomorph_apply (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    diskToAffineOpenPartialHomeomorph q = diskToAffineCoeff q.1 q.2 := by rfl
@[simp, grind =] lemma diskToAffineOpenPartialHomeomorph_symm_apply
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    diskToAffineOpenPartialHomeomorph.symm q = affineCoeffToDisk q.1 q.2 := by rfl

end AffineEnvelopeAndJacobian

/-! ### Two-stage density of generic affine coefficients -/

section AffineCoefficientDensity

private lemma exists_point_near_avoiding_lines {ι : Type*} [Finite ι]
    (q : P2) {δ : ℝ} (hδ : 0 < δ) (u : ι → P2) (hu : ∀ α, u α ≠ 0) (x : ι → P2) :
    ∃ p : P2, ‖p - q‖ < δ ∧ ∀ α : ι, stdPlaneOrientation.areaForm (u α) (p - x α) ≠ 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let badSlopes : Finset ℝ := Finset.univ.image (fun α ↦ u α 1 / u α 0)
  obtain ⟨s, hs_mem, hs_not⟩ :=
    ((Set.Ioo_infinite zero_lt_one).sdiff badSlopes.finite_toSet).nonempty
  let v : P2 := planarPoint 1 s
  have hv_area (α : ι) : stdPlaneOrientation.areaForm (u α) v ≠ 0 := fun hzero ↦ by
    rw [stdPlaneOrientation_areaForm_apply, planarPoint_apply_zero, planarPoint_apply_one] at hzero
    by_cases h0 : u α 0 = 0
    · rw [h0] at hzero; have h1 : u α 1 = 0 := by linarith
      exact hu α (by ext k; fin_cases k <;> [exact h0; exact h1])
    · exact hs_not <| Finset.mem_coe.mpr <| Finset.mem_image.mpr
        ⟨α, Finset.mem_univ α, (div_eq_iff h0).mpr (by linarith)⟩
  have hv_norm : ‖v‖ < 2 := by
    have hsq : ‖v‖ ^ 2 < 2 ^ 2 := by rw [norm_planarPoint_sq]; nlinarith [hs_mem.1, hs_mem.2]
    nlinarith [norm_nonneg v]
  let badSteps : Finset ℝ := Finset.univ.image fun α ↦
    -stdPlaneOrientation.areaForm (u α) (q - x α) / stdPlaneOrientation.areaForm (u α) v
  obtain ⟨t, ht_mem, ht_not⟩ :=
    ((Set.Ioo_infinite (half_pos hδ)).sdiff badSteps.finite_toSet).nonempty
  refine ⟨q + t • v, ?_, fun α hzero ↦ ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_mem.1.le]
    nlinarith [ht_mem.2, norm_nonneg v]
  · have hexpand : stdPlaneOrientation.areaForm (u α) (q + t • v - x α) =
        stdPlaneOrientation.areaForm (u α) (q - x α) +
          t * stdPlaneOrientation.areaForm (u α) v := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    rw [hexpand] at hzero
    exact ht_not <| Finset.mem_coe.mpr <| Finset.mem_image.mpr
      ⟨α, Finset.mem_univ α, (div_eq_iff (hv_area α)).mpr (by linarith)⟩

private lemma fin_eq_last_or_castSucc {n : ℕ} (i : Fin (n + 1)) :
    i = Fin.last n ∨ ∃ i₀ : Fin n, i = i₀.castSucc :=
  (eq_or_ne i (Fin.last n)).imp_right fun h ↦
    (Fin.eq_castSucc_of_ne_last h).imp fun _ hy ↦ hy.symm

private lemma exists_castSucc_of_lt {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    ∃ i₀ : Fin n, i = i₀.castSucc :=
  (Fin.eq_castSucc_of_ne_last (h.trans_le (Fin.le_last j)).ne).imp fun _ hy ↦ hy.symm

private lemma exists_generic_slopes_near {n : ℕ} (a : Fin n → P2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a' : Fin n → P2, (∀ i, ‖a' i - a i‖ < δ) ∧
      (∀ ⦃i j k : Fin n⦄, i ≠ j → i ≠ k → j ≠ k →
        stdPlaneOrientation.areaForm (a' j - a' i) (a' k - a' i) ≠ 0) ∧
      (∀ ⦃i j : Fin n⦄, i ≠ j → ∀ w : Fin 4,
        stdPlaneOrientation.areaForm (a' j - a' i) (unitSquareWallNormal w) ≠ 0) := by
  induction n with
  | zero => exact ⟨a, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a₀, hdist₀, htri₀, hwall₀⟩ := ih (fun i ↦ a i.castSucc)
    let ι := {ij : Fin n × Fin n // ij.1 ≠ ij.2} ⊕ (Fin n × Fin 4)
    let u : ι → P2 | Sum.inl ij => a₀ ij.1.2 - a₀ ij.1.1 | Sum.inr iw => unitSquareWallNormal iw.2
    let xBase : ι → P2 | Sum.inl ij => a₀ ij.1.1 | Sum.inr iw => a₀ iw.1
    have hu : ∀ α : ι, u α ≠ 0
      | Sum.inl ⟨_, hij⟩ => fun h ↦ by
        dsimp only [u] at h; exact hwall₀ hij 0 (by rw [h, map_zero, LinearMap.zero_apply])
      | Sum.inr ⟨_, w⟩ => unitSquareWallNormal_ne_zero w
    obtain ⟨p, hp_dist, hp_avoid⟩ :=
      exists_point_near_avoiding_lines (a (Fin.last n)) hδ u hu xBase
    have hp_pair (i j : Fin n) (hij : i ≠ j) :
        stdPlaneOrientation.areaForm (a₀ j - a₀ i) (p - a₀ i) ≠ 0 :=
      hp_avoid (Sum.inl ⟨(i, j), hij⟩)
    have hp_wall (i : Fin n) (w : Fin 4) :
        stdPlaneOrientation.areaForm (p - a₀ i) (unitSquareWallNormal w) ≠ 0 := fun hzero ↦
      hp_avoid (Sum.inr (i, w)) <| by
        dsimp only [u, xBase]
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hzero ⊢; linarith
    refine ⟨Fin.snoc a₀ p, fun i ↦ ?_, fun i j k hij hik hjk ↦ ?_, fun i j hij w ↦ ?_⟩
    · rcases fin_eq_last_or_castSucc i with rfl | ⟨i₀, rfl⟩
      · simpa only [Fin.snoc_last] using hp_dist
      · simpa only [Fin.snoc_castSucc] using hdist₀ i₀
    · rcases fin_eq_last_or_castSucc i with rfl | ⟨i₀, rfl⟩ <;>
        rcases fin_eq_last_or_castSucc j with rfl | ⟨j₀, rfl⟩ <;>
        rcases fin_eq_last_or_castSucc k with rfl | ⟨k₀, rfl⟩
      · exact (hij rfl).elim
      · exact (hij rfl).elim
      · exact (hik rfl).elim
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]; intro hzero
        apply hp_pair k₀ j₀ (Ne.symm (Fin.castSucc_inj.not.mp hjk))
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hzero ⊢
        linear_combination -hzero
      · exact (hjk rfl).elim
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]; intro hzero
        apply hp_pair i₀ k₀ (Fin.castSucc_inj.not.mp hik)
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hzero ⊢
        linear_combination -hzero
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact hp_pair i₀ j₀ (Fin.castSucc_inj.not.mp hij)
      · simp only [Fin.snoc_castSucc]
        exact htri₀ (Fin.castSucc_inj.not.mp hij) (Fin.castSucc_inj.not.mp hik)
          (Fin.castSucc_inj.not.mp hjk)
    · rcases fin_eq_last_or_castSucc i with rfl | ⟨i₀, rfl⟩ <;>
        rcases fin_eq_last_or_castSucc j with rfl | ⟨j₀, rfl⟩
      · exact (hij rfl).elim
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]; intro hzero; apply hp_wall j₀ w
        simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hzero ⊢
        linear_combination -hzero
      · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hp_wall i₀ w
      · simp only [Fin.snoc_castSucc]; exact hwall₀ (Fin.castSucc_inj.not.mp hij) w

private noncomputable def cramerPoint (u₁ u₂ : P2) (c₁ c₂ : ℝ) : P2 :=
  let D := stdPlaneOrientation.areaForm u₁ u₂
  planarPoint ((c₁ * u₂ 1 - u₁ 1 * c₂) / D) ((u₁ 0 * c₂ - c₁ * u₂ 0) / D)

private lemma eq_cramerPoint {u₁ u₂ x : P2} {c₁ c₂ : ℝ}
    (hD : stdPlaneOrientation.areaForm u₁ u₂ ≠ 0) (h₁ : ⟪u₁, x⟫ = c₁) (h₂ : ⟪u₂, x⟫ = c₂) :
    x = cramerPoint u₁ u₂ c₁ c₂ := by
  have hc₁ : u₁ 0 * x 0 + u₁ 1 * x 1 = c₁ := by
    rw [← planarPoint_eta u₁, inner_planarPoint_left] at h₁; exact h₁
  have hc₂ : u₂ 0 * x 0 + u₂ 1 * x 1 = c₂ := by
    rw [← planarPoint_eta u₂, inner_planarPoint_left] at h₂; exact h₂
  rw [← planarPoint_eta x, cramerPoint, planarPoint_inj]
  refine ⟨(eq_div_iff hD).mpr ?_, (eq_div_iff hD).mpr ?_⟩ <;>
    rw [stdPlaneOrientation_areaForm_apply]
  · linear_combination u₂ 1 * hc₁ - u₁ 1 * hc₂
  · linear_combination u₁ 0 * hc₂ - u₂ 0 * hc₁

private lemma inner_sub_eq_of_powerAffineFunc_eq {a₁ a₂ x : P2} {b₁ b₂ : ℝ}
    (h : powerAffineFunc a₁ b₁ x = powerAffineFunc a₂ b₂ x) : ⟪a₂ - a₁, x⟫ = b₁ - b₂ := by
  rw [powerAffineFunc_apply, powerAffineFunc_apply] at h; rw [inner_sub_left]; linarith

private lemma exists_generic_intercepts_near {n : ℕ} (a' : Fin n → P2)
    (htri : ∀ ⦃i j k : Fin n⦄, i ≠ j → i ≠ k → j ≠ k →
      stdPlaneOrientation.areaForm (a' j - a' i) (a' k - a' i) ≠ 0)
    (hwall : ∀ ⦃i j : Fin n⦄, i ≠ j → ∀ w : Fin 4,
      stdPlaneOrientation.areaForm (a' j - a' i) (unitSquareWallNormal w) ≠ 0)
    (b : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b' : Fin n → ℝ, (∀ i, |b' i - b i| < δ) ∧
      (∀ (i j k m : Fin n), i < j → j < k → k < m → ∀ x : P2,
        ¬ (powerAffineFunc (a' i) (b' i) x = powerAffineFunc (a' j) (b' j) x ∧
          powerAffineFunc (a' i) (b' i) x = powerAffineFunc (a' k) (b' k) x ∧
          powerAffineFunc (a' i) (b' i) x = powerAffineFunc (a' m) (b' m) x)) ∧
      (∀ (w : Fin 4) (i j m : Fin n), i < j → j < m → ∀ x : P2,
        ⟪unitSquareWallNormal w, x⟫ = unitSquareWallRhs w →
        ¬ (powerAffineFunc (a' i) (b' i) x = powerAffineFunc (a' j) (b' j) x ∧
          powerAffineFunc (a' i) (b' i) x = powerAffineFunc (a' m) (b' m) x)) ∧
      (∀ (c : Fin 4) (i m : Fin n), i < m →
        powerAffineFunc (a' i) (b' i) (unitSquareCorner c) ≠
          powerAffineFunc (a' m) (b' m) (unitSquareCorner c)) := by
  induction n with
  | zero =>
    exact ⟨b, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i,
      fun _ i ↦ Fin.elim0 i⟩
  | succ n ih =>
    let a₀ : Fin n → P2 := fun i ↦ a' i.castSucc
    have htri₀ : ∀ ⦃i j k : Fin n⦄, i ≠ j → i ≠ k → j ≠ k →
        stdPlaneOrientation.areaForm (a₀ j - a₀ i) (a₀ k - a₀ i) ≠ 0 :=
      fun _ _ _ hij hik hjk ↦ htri (Fin.castSucc_inj.not.mpr hij)
        (Fin.castSucc_inj.not.mpr hik) (Fin.castSucc_inj.not.mpr hjk)
    have hwall₀ : ∀ ⦃i j : Fin n⦄, i ≠ j → ∀ w : Fin 4,
        stdPlaneOrientation.areaForm (a₀ j - a₀ i) (unitSquareWallNormal w) ≠ 0 :=
      fun _ _ hij w ↦ hwall (Fin.castSucc_inj.not.mpr hij) w
    obtain ⟨b₀, hdist₀, h4₀, h3₀, h2₀⟩ := ih a₀ htri₀ hwall₀ (fun i ↦ b i.castSucc)
    classical
    let xTri (t : {q : Fin n × Fin n × Fin n // q.1 < q.2.1 ∧ q.2.1 < q.2.2}) :=
      cramerPoint (a₀ t.1.2.1 - a₀ t.1.1) (a₀ t.1.2.2 - a₀ t.1.1)
        (b₀ t.1.1 - b₀ t.1.2.1) (b₀ t.1.1 - b₀ t.1.2.2)
    let fTri : Finset ℝ := Finset.univ.image fun t ↦
      powerAffineFunc (a₀ t.1.1) (b₀ t.1.1) (xTri t) - ⟪a' (Fin.last n), xTri t⟫
    let xWall (t : Fin 4 × {q : Fin n × Fin n // q.1 < q.2}) :=
      cramerPoint (a₀ t.2.1.2 - a₀ t.2.1.1) (unitSquareWallNormal t.1)
        (b₀ t.2.1.1 - b₀ t.2.1.2) (unitSquareWallRhs t.1)
    let fWall : Finset ℝ := Finset.univ.image fun t ↦
      powerAffineFunc (a₀ t.2.1.1) (b₀ t.2.1.1) (xWall t) - ⟪a' (Fin.last n), xWall t⟫
    let fCorner : Finset ℝ := (Finset.univ : Finset (Fin 4 × Fin n)).image fun ci ↦
      powerAffineFunc (a₀ ci.2) (b₀ ci.2) (unitSquareCorner ci.1) -
        ⟪a' (Fin.last n), unitSquareCorner ci.1⟫
    obtain ⟨β, hβ_Ioo, hβ_not⟩ :=
      ((Set.Ioo_infinite (by linarith : b (Fin.last n) - δ < b (Fin.last n) + δ)).sdiff
        (fTri ∪ fWall ∪ fCorner).finite_toSet).nonempty
    rw [mem_Ioo] at hβ_Ioo
    refine ⟨Fin.snoc b₀ β, fun i ↦ ?_, fun i j k m hij hjk hkm x ⟨heq₁, heq₂, heq₃⟩ ↦ ?_,
      fun w i j m hij hjm x hwx ⟨heq₁, heq₂⟩ ↦ ?_, fun c i m him heq ↦ ?_⟩
    · rcases fin_eq_last_or_castSucc i with rfl | ⟨i₀, rfl⟩
      · simp only [Fin.snoc_last]; exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      · simpa only [Fin.snoc_castSucc] using hdist₀ i₀
    · rcases exists_castSucc_of_lt hij with ⟨i₀, rfl⟩
      rcases exists_castSucc_of_lt hjk with ⟨j₀, rfl⟩
      rcases exists_castSucc_of_lt hkm with ⟨k₀, rfl⟩
      have hij₀ : i₀ < j₀ := Fin.castSucc_lt_castSucc_iff.mp hij
      have hjk₀ : j₀ < k₀ := Fin.castSucc_lt_castSucc_iff.mp hjk
      simp only [Fin.snoc_castSucc] at heq₁ heq₂ heq₃
      rcases fin_eq_last_or_castSucc m with rfl | ⟨m₀, rfl⟩
      · simp only [Fin.snoc_last] at heq₃
        have hx : x = xTri ⟨(i₀, j₀, k₀), hij₀, hjk₀⟩ :=
          eq_cramerPoint (htri₀ hij₀.ne (hij₀.trans hjk₀).ne hjk₀.ne)
            (inner_sub_eq_of_powerAffineFunc_eq heq₁) (inner_sub_eq_of_powerAffineFunc_eq heq₂)
        exact hβ_not <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
          Finset.mem_image.mpr ⟨⟨(i₀, j₀, k₀), hij₀, hjk₀⟩, Finset.mem_univ _, by
            dsimp only [a₀]; rw [← hx]; simp only [powerAffineFunc_apply] at heq₃ ⊢; linarith⟩
      · simp only [Fin.snoc_castSucc] at heq₃
        exact h4₀ i₀ j₀ k₀ m₀ hij₀ hjk₀ (Fin.castSucc_lt_castSucc_iff.mp hkm) x ⟨heq₁, heq₂, heq₃⟩
    · rcases exists_castSucc_of_lt hij with ⟨i₀, rfl⟩
      rcases exists_castSucc_of_lt hjm with ⟨j₀, rfl⟩
      have hij₀ : i₀ < j₀ := Fin.castSucc_lt_castSucc_iff.mp hij
      simp only [Fin.snoc_castSucc] at heq₁ heq₂
      rcases fin_eq_last_or_castSucc m with rfl | ⟨m₀, rfl⟩
      · simp only [Fin.snoc_last] at heq₂
        have hx : x = xWall (w, ⟨(i₀, j₀), hij₀⟩) :=
          eq_cramerPoint (hwall₀ hij₀.ne w) (inner_sub_eq_of_powerAffineFunc_eq heq₁) hwx
        exact hβ_not <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
          Finset.mem_image.mpr ⟨(w, ⟨(i₀, j₀), hij₀⟩), Finset.mem_univ _, by
            dsimp only [a₀]; rw [← hx]; simp only [powerAffineFunc_apply] at heq₂ ⊢; linarith⟩
      · simp only [Fin.snoc_castSucc] at heq₂
        exact h3₀ w i₀ j₀ m₀ hij₀ (Fin.castSucc_lt_castSucc_iff.mp hjm) x hwx ⟨heq₁, heq₂⟩
    · rcases exists_castSucc_of_lt him with ⟨i₀, rfl⟩
      simp only [Fin.snoc_castSucc] at heq
      rcases fin_eq_last_or_castSucc m with rfl | ⟨m₀, rfl⟩
      · simp only [Fin.snoc_last] at heq
        exact hβ_not <| Finset.mem_coe.mpr <| Finset.mem_union_right _ <|
          Finset.mem_image.mpr ⟨(c, i₀), Finset.mem_univ _, by
            dsimp only [a₀]; simp only [powerAffineFunc_apply] at heq ⊢; linarith⟩
      · simp only [Fin.snoc_castSucc] at heq
        exact h2₀ c i₀ m₀ (Fin.castSucc_lt_castSucc_iff.mp him) heq

private lemma exists_orderEmb_of_lt_ncard {n k : ℕ} {S : Set (Fin n)} (hgt : k < S.ncard) :
    ∃ f : Fin (k + 1) ↪o Fin n, ∀ t, f t ∈ S := by
  have hfin : S.Finite := Set.toFinite S
  rw [Set.ncard_eq_toFinset_card S hfin] at hgt
  let e := hfin.toFinset.orderEmbOfFin rfl
  exact ⟨⟨⟨fun t ↦ e ⟨t.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp (e.injective h))⟩,
    fun {_ _} ↦ e.le_iff_le.trans Fin.mk_le_mk⟩,
    fun _ ↦ hfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ rfl _)⟩

/-- Two-stage affine perturbation: near any family of affine comparison coefficients $(a, b)$,
there exist perturbed coefficients $(a', b')$ within $< \delta$ such that any disk configuration
$(z', r')$ mapping to $(a', b')$ has a generic clipped power diagram. -/
theorem exists_affineCoeff_near_generic {n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin 2)) (b : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (a' : Fin n → EuclideanSpace ℝ (Fin 2)) (b' : Fin n → ℝ),
      (∀ i, ‖a' i - a i‖ < δ) ∧ (∀ i, |b' i - b i| < δ) ∧
      (∀ (z' : Fin n → EuclideanSpace ℝ (Fin 2)) (r' : Fin n → ℝ),
        (∀ i, diskToAffineCoeff (z' i) (r' i) = (a' i, b' i)) →
        IsGenericClippedPowerDiagram z' r') := by
  obtain ⟨a', ha'_dist, htri, hwall⟩ := exists_generic_slopes_near a hδ
  obtain ⟨b', hb'_dist, h4, h3, h2⟩ := exists_generic_intercepts_near a' htri hwall b hδ
  refine ⟨a', b', ha'_dist, hb'_dist, fun z' r' hcoeff ↦ ?_⟩
  have ha_eq (i : Fin n) : a' i = (-2 : ℝ) • z' i := by
    simpa only [diskToAffineCoeff_fst] using (congrArg Prod.fst (hcoeff i)).symm
  have hpow_eq {i j : Fin n} {x : P2} (hxi : x ∈ clippedPowerCell z' r' i)
      (hxj : x ∈ clippedPowerCell z' r' j) :
      powerAffineFunc (a' i) (b' i) x = powerAffineFunc (a' j) (b' j) x := by
    have hlag := (mem_clippedPowerCell_iff_laguerrePower_eq_of_mem hxi).mp hxj
    rw [laguerrePower_eq_iff_powerAffineFunc_eq, hcoeff i, hcoeff j] at hlag; exact hlag.symm
  refine ⟨fun x _ ↦ ?_, fun i j k hij hik hjk _ _ _ _ _ hzero ↦ ?_, fun w x hx ↦ ?_,
    fun w i j hij _ _ _ _ hzero ↦ ?_, fun c ↦ ?_⟩
  · by_contra! hgt; obtain ⟨f, hf⟩ := exists_orderEmb_of_lt_ncard hgt
    exact h4 (f 0) (f 1) (f 2) (f 3) (f.lt_iff_lt.mpr (by decide)) (f.lt_iff_lt.mpr (by decide))
      (f.lt_iff_lt.mpr (by decide)) x
      ⟨hpow_eq (hf 0) (hf 1), hpow_eq (hf 0) (hf 2), hpow_eq (hf 0) (hf 3)⟩
  · apply htri hij hik hjk; rw [ha_eq i, ha_eq j, ha_eq k]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at hzero ⊢
    linear_combination 4 * hzero
  · by_contra! hgt; obtain ⟨f, hf⟩ := exists_orderEmb_of_lt_ncard hgt
    exact h3 w (f 0) (f 1) (f 2) (f.lt_iff_lt.mpr (by decide)) (f.lt_iff_lt.mpr (by decide)) x
      (mem_openSquareSide_iff.mp hx).1 ⟨hpow_eq (hf 0) (hf 1), hpow_eq (hf 0) (hf 2)⟩
  · apply hwall hij w; rw [ha_eq i, ha_eq j]
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] at hzero ⊢
    linear_combination -2 * hzero
  · by_contra! hgt; obtain ⟨f, hf⟩ := exists_orderEmb_of_lt_ncard hgt
    exact h2 c (f 0) (f 1) (f.lt_iff_lt.mpr (by decide)) (hpow_eq (hf 0) (hf 1))

end AffineCoefficientDensity

/-! ### Density of generic strict unit-square disk packings -/

section GenericPackingDensity

/-- Every unit-square disk packing of $n$ positive-radius disks can be approximated within any
$\varepsilon > 0$ in center and radius coordinates by a strict unit-square disk packing whose
clipped power diagram is generic. -/
theorem IsUnitSquareDiskPacking.exists_strict_generic_near {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z' : Fin n → EuclideanSpace ℝ (Fin 2)) (r' : Fin n → ℝ),
      IsStrictUnitSquareDiskPacking z' r' ∧
      IsGenericClippedPowerDiagram z' r' ∧
      (∀ i, dist (z' i) (z i) < ε) ∧
      (∀ i, |r' i - r i| < ε) := by
  let τ : ℝ := min (1 / 2) (ε / 2)
  have hτ₀ : 0 < τ := lt_min (by norm_num) (half_pos hε)
  have hτ₁ : τ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let r₀ : Fin n → ℝ := (1 - τ) • r
  have hstrict₀ : IsStrictUnitSquareDiskPacking z r₀ := h.isStrictUnitSquareDiskPacking_smul hτ₀ hτ₁
  have hr₀_pos : ∀ i : Fin n, 0 < r₀ i := (isStrictUnitSquareDiskPacking_iff.mp hstrict₀).1
  have hr₀_near (i : Fin n) : |r₀ i - r i| < ε / 2 := by
    have hdiff : r₀ i - r i = -(τ * r i) := by simp only [r₀, Pi.smul_apply, smul_eq_mul]; ring
    rw [hdiff, abs_neg, abs_of_pos (mul_pos hτ₀ (h.radius_pos i))]
    nlinarith [h.radius_pos i, h.radius_le_half i, min_le_right (1 / 2) (ε / 2)]
  have hfst : Continuous (Prod.fst : (Fin n → P2) × (Fin n → ℝ) → Fin n → P2) := continuous_fst
  have hsnd : Continuous (Prod.snd : (Fin n → P2) × (Fin n → ℝ) → Fin n → ℝ) := continuous_snd
  have hcoord (i : Fin n) : Continuous (fun ab : (Fin n → P2) × (Fin n → ℝ) ↦
      affineCoeffToDisk (ab.1 i) (ab.2 i)) :=
    continuous_affineCoeffToDisk.comp
      (((continuous_apply i).comp hfst).prodMk ((continuous_apply i).comp hsnd))
  let pullBack (ab : (Fin n → P2) × (Fin n → ℝ)) : (Fin n → P2) × (Fin n → ℝ) :=
    (fun i ↦ (affineCoeffToDisk (ab.1 i) (ab.2 i)).1,
      fun i ↦ (affineCoeffToDisk (ab.1 i) (ab.2 i)).2)
  have hcont_pb : Continuous pullBack :=
    (continuous_pi fun i ↦ (hcoord i).fst).prodMk (continuous_pi fun i ↦ (hcoord i).snd)
  let V : Set ((Fin n → P2) × (Fin n → ℝ)) :=
    {p | IsStrictUnitSquareDiskPacking p.1 p.2} ∩
      (⋂ i : Fin n, {p | dist (p.1 i) (z i) < ε}) ∩ (⋂ i : Fin n, {p | |p.2 i - r₀ i| < ε / 2})
  have hV_open : IsOpen V :=
    ((isOpen_setOf_isStrictUnitSquareDiskPacking n).inter
      (isOpen_iInter_of_finite fun i ↦
        isOpen_lt (((continuous_apply i).comp hfst).dist continuous_const) continuous_const)).inter
      (isOpen_iInter_of_finite fun i ↦
        isOpen_lt (continuous_abs.comp (((continuous_apply i).comp hsnd).sub continuous_const))
          continuous_const)
  let Wpos : Set ((Fin n → P2) × (Fin n → ℝ)) := ⋂ i : Fin n, {ab | 0 < ‖ab.1 i‖ ^ 2 / 4 - ab.2 i}
  have hWpos_open : IsOpen Wpos :=
    isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
      (((((continuous_apply i).comp hfst).norm.pow 2).div_const 4).sub
        ((continuous_apply i).comp hsnd))
  let a₀ : Fin n → P2 := fun i ↦ (diskToAffineCoeff (z i) (r₀ i)).1
  let b₀ : Fin n → ℝ := fun i ↦ (diskToAffineCoeff (z i) (r₀ i)).2
  have hpb₀ : pullBack (a₀, b₀) = (z, r₀) := by
    ext i : 2
    · exact congrArg Prod.fst (affineCoeffToDisk_diskToAffineCoeff (hr₀_pos i).le)
    · exact congrArg Prod.snd (affineCoeffToDisk_diskToAffineCoeff (hr₀_pos i).le)
  have hmemW : (a₀, b₀) ∈ Wpos ∩ pullBack ⁻¹' V := by
    refine ⟨mem_iInter.mpr fun i ↦ ?_, ?_⟩
    · rw [mem_ofPred_eq, norm_sq_div_four_sub_diskToAffineCoeff]; exact sq_pos_of_pos (hr₀_pos i)
    · rw [mem_preimage, hpb₀]
      exact ⟨⟨hstrict₀, mem_iInter.mpr fun _ ↦ by simp [hε]⟩,
        mem_iInter.mpr fun _ ↦ by simp [half_pos hε]⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hWpos_open.inter (hV_open.preimage hcont_pb))
    (a₀, b₀) hmemW
  obtain ⟨a', b', ha'_dist, hb'_dist, hgen_ab⟩ := exists_affineCoeff_near_generic a₀ b₀ hδ
  have hab_mem : (a', b') ∈ Wpos ∩ pullBack ⁻¹' V := hball <| by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hδ, dist_pi_lt_iff hδ]
    exact ⟨fun i ↦ by rw [dist_eq_norm]; exact ha'_dist i,
      fun i ↦ by rw [Real.dist_eq]; exact hb'_dist i⟩
  let z' : Fin n → P2 := (pullBack (a', b')).1
  let r' : Fin n → ℝ := (pullBack (a', b')).2
  have hV_mem : (z', r') ∈ V := hab_mem.2
  have hcoeff (i : Fin n) : diskToAffineCoeff (z' i) (r' i) = (a' i, b' i) :=
    diskToAffineCoeff_affineCoeffToDisk (mem_iInter.mp hab_mem.1 i : (0 : ℝ) < _).le
  refine ⟨z', r', hV_mem.1.1, hgen_ab z' r' hcoeff,
    fun i ↦ mem_iInter.mp hV_mem.1.2 i, fun i ↦ ?_⟩
  have h1 : |r' i - r₀ i| < ε / 2 := mem_iInter.mp hV_mem.2 i
  have h2 : |r₀ i - r i| < ε / 2 := hr₀_near i
  have htri_abs : |r' i - r i| ≤ |r' i - r₀ i| + |r₀ i - r i| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (r' i - r₀ i) (r₀ i - r i)
  linarith

/-- Sequential density of generic strict packings: every unit-square disk packing of $n$
positive-radius disks is the limit of a sequence of strictly feasible packings whose clipped power
diagrams are generic. -/
theorem IsUnitSquareDiskPacking.exists_tendsto_strict_generic {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    ∃ (zSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)) (rSeq : ℕ → Fin n → ℝ),
      (∀ ν, IsStrictUnitSquareDiskPacking (zSeq ν) (rSeq ν)) ∧
      (∀ ν, IsGenericClippedPowerDiagram (zSeq ν) (rSeq ν)) ∧
      Filter.Tendsto zSeq Filter.atTop (nhds z) ∧
      Filter.Tendsto rSeq Filter.atTop (nhds r) := by
  have hex : ∀ ν : ℕ, ∃ (z' : Fin n → P2) (r' : Fin n → ℝ),
      IsStrictUnitSquareDiskPacking z' r' ∧ IsGenericClippedPowerDiagram z' r' ∧
      (∀ i, dist (z' i) (z i) < 1 / ((ν : ℝ) + 1)) ∧ (∀ i, |r' i - r i| < 1 / ((ν : ℝ) + 1)) :=
    fun ν ↦ h.exists_strict_generic_near (by positivity)
  choose zSeq rSeq hstrict hgen hz_dist hr_dist using hex
  have hzero : Filter.Tendsto (fun ν : ℕ ↦ (1 : ℝ) / ((ν : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨zSeq, rSeq, hstrict, hgen, tendsto_pi_nhds.mpr fun i ↦ ?_,
    tendsto_pi_nhds.mpr fun i ↦ ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun ν ↦ (hz_dist ν i).le) hzero)
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun ν ↦ by rw [Real.dist_eq]; exact (hr_dist ν i).le)
        hzero)

/-- Every unit-square disk packing lies in the topological closure of the set of generic strict
unit-square disk packings. -/
theorem IsUnitSquareDiskPacking.mem_closure_strict_generic {n : ℕ}
    {z : Fin n → EuclideanSpace ℝ (Fin 2)} {r : Fin n → ℝ}
    (h : IsUnitSquareDiskPacking z r) :
    (z, r) ∈ closure {p : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → ℝ) |
      IsStrictUnitSquareDiskPacking p.1 p.2 ∧ IsGenericClippedPowerDiagram p.1 p.2} := by
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨z', r', hstrict, hgen, hz', hr'⟩ := h.exists_strict_generic_near hε
  refine ⟨(z', r'), ⟨hstrict, hgen⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
  exact ⟨fun i ↦ by rw [dist_comm]; exact hz' i,
    fun i ↦ by rw [dist_comm, Real.dist_eq]; exact hr' i⟩

/-- Set-inclusion form of generic packing density: the closure of generic strict packings contains
all positive-radius unit-square disk packings. -/
theorem setOf_isUnitSquareDiskPacking_subset_closure_strict_generic (n : ℕ) :
    {p : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → ℝ) |
      IsUnitSquareDiskPacking p.1 p.2} ⊆
    closure {p : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → ℝ) |
      IsStrictUnitSquareDiskPacking p.1 p.2 ∧ IsGenericClippedPowerDiagram p.1 p.2} :=
  fun _ hp ↦ hp.mem_closure_strict_generic

end GenericPackingDensity

end Papers.arxiv_2610_13962
