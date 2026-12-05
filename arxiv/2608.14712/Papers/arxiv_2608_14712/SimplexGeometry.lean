module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.CompositionalSimplex
public import Papers.arxiv_2608_14712.SimplexCarriers
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Basic.Real.Basic

/-!
# Aitchison Geometry, Log-Ratio Transforms, and Sink Operations

Compositional operations, centered and isometric log-ratio transforms, the Aitchison metric $d_A$,
permutations, subcompositions, sink removal $R_0$, and the sink-content factorization on
`OpenSimplex D`, bridged to `PaperLib.Analysis.Convex.CenteredLogRatio` and
`PaperLib.Statistics.Multivariate.CompositionalSimplex`.

## Main declarations

* `closureVec`, `openClosure`, `uniformComp`: closure on positive vectors via
  `TauCeti.Probability.dirichletNormalize` / `Statistics.simplexClosure` and the uniform
  composition $e_D$.
* `perturb`, `powering`, `aitchisonInv`: Aitchison vector-space operations ($\oplus$, $\odot$,
  $\ominus$) backed by `Statistics.simplexPerturb` and `Statistics.simplexPower`.
* `geomMean`, `clr`, `closureExp`, `clrEquiv`, `ilr`, `dA`: geometric mean (`Statistics.geomMean`),
  CLR bijection `OpenSimplex D ≃ sumZeroHyperplane D` (`Convexity.centeredLogRatio`), ILR
  coordinates, and the Aitchison metric $d_A$ (`Statistics.aitchisonDistSq`).
* `permuteComp`, `subcomp`, `closedSubcompOpen`, `contentIdx`, `sinkDrop`, `sinkEmbed`:
  permutation action, arbitrary subcompositions, sink drop $R_0$, and $(s, (1 - s)\pi)$.

## Source correspondence

Formalizes the Aitchison simplex geometry and compositional operators of `sec:background`,
`app:incoherence`, and `app:characterization` in `arXiv:2608.14712v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_14712

open scoped InnerProductSpace

/-! ### Closure and compositional vector-space operations -/

/-- Closure operation $\mathcal{C}(x) = x / \sum_i x_i$ in `EuclideanSpace ℝ ι`, reusing
`TauCeti.Probability.dirichletNormalize`. -/
noncomputable def closureVec {ι : Type*} [Fintype ι] (x : ι → ℝ) : EuclideanSpace ℝ ι :=
  TauCeti.Probability.dirichletNormalize x

/-- Definition of `closureVec`. -/
theorem closureVec_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    closureVec x = TauCeti.Probability.dirichletNormalize x := by
  rw [closureVec]

/-- Coordinatewise formula for `closureVec`. -/
@[simp]
theorem closureVec_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) (i : ι) :
    closureVec x i = x i / ∑ j, x j := by
  rw [closureVec, TauCeti.Probability.dirichletNormalize_apply]

/-- Bridge between `closureVec` and `Statistics.simplexClosure`. -/
theorem closureVec_eq_simplexClosure {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    closureVec x = (EuclideanSpace.equiv ι ℝ).symm (Statistics.simplexClosure x) := by
  rw [closureVec_def, Statistics.dirichletNormalize_eq_simplexClosure]

/-- Positive scalar invariance of `closureVec`. -/
theorem closureVec_const_mul {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0) (x : ι → ℝ) :
    closureVec (fun i ↦ c * x i) = closureVec x := by
  rw [closureVec, closureVec, TauCeti.Probability.dirichletNormalize_const_mul hc]

/-- Closure on strictly positive vectors lands in `OpenSimplex D`. -/
noncomputable def openClosure {D : ℕ} (hD : 1 ≤ D) (x : Fin D → ℝ) (hx : ∀ i, 0 < x i) :
    OpenSimplex D :=
  ⟨closureVec x,
    ⟨fun i ↦ by
      rw [closureVec_apply]
      have hpos : 0 < ∑ j : Fin D, x j :=
        Finset.sum_pos (fun j _ ↦ hx j) ⟨⟨0, hD⟩, Finset.mem_univ _⟩
      exact div_pos (hx i) hpos,
     by
      have hne : ∑ j : Fin D, x j ≠ 0 :=
        (Finset.sum_pos (fun j _ ↦ hx j) ⟨⟨0, hD⟩, Finset.mem_univ _⟩).ne'
      rw [closureVec_def]
      exact TauCeti.Probability.sum_dirichletNormalize hne⟩⟩

/-- Coordinatewise formula for `openClosure`. -/
@[simp]
theorem openClosure_apply {D : ℕ} (hD : 1 ≤ D) (x : Fin D → ℝ) (hx : ∀ i, 0 < x i) (i : Fin D) :
    (openClosure hD x hx).1 i = x i / ∑ j, x j := by
  rw [openClosure, closureVec_apply]

/-- Bridge between `openClosure` and `Statistics.simplexClosure`. -/
theorem openClosure_apply_eq_simplexClosure {D : ℕ} (hD : 1 ≤ D) (x : Fin D → ℝ)
    (hx : ∀ i, 0 < x i) (i : Fin D) :
    (openClosure hD x hx).1 i = Statistics.simplexClosure x i := by
  rw [openClosure_apply, Statistics.simplexClosure_apply]

/-- Scalar invariance of `openClosure` under positive constant multipliers. -/
theorem openClosure_const_mul {D : ℕ} (hD : 1 ≤ D) {c : ℝ} (hc : 0 < c) (x : Fin D → ℝ)
    (hx : ∀ i, 0 < x i) :
    openClosure hD (fun i ↦ c * x i) (fun i ↦ mul_pos hc (hx i)) = openClosure hD x hx := by
  ext i
  rw [openClosure_apply, openClosure_apply, ← Finset.mul_sum]
  field_simp [hc.ne']

/-- Closure of a point already in `OpenSimplex D` is itself. -/
@[simp]
theorem openClosure_self {D : ℕ} (p : OpenSimplex D) :
    openClosure p.one_le_dim (fun i ↦ p.1 i) p.pos = p := by
  ext i
  simp [p.sum_eq_one]

/-- The uniform composition $e_D = \frac{1}{D}\mathbf{1}_D \in \mathcal{S}^D$. -/
noncomputable def uniformComp (D : ℕ) (hD : 1 ≤ D) : OpenSimplex D :=
  openClosure hD (fun _ ↦ 1) (fun _ ↦ one_pos)

/-- Coordinate formula for `uniformComp`. -/
@[simp]
theorem uniformComp_apply (D : ℕ) (hD : 1 ≤ D) (i : Fin D) :
    (uniformComp D hD).1 i = (D : ℝ)⁻¹ := by
  rw [uniformComp, openClosure_apply]
  simp

/-- Perturbation $p \oplus q = \mathcal{C}((p_i q_i)_i)$ on `OpenSimplex D`,
backed by `Statistics.simplexPerturb`. -/
noncomputable def perturb {D : ℕ} (p q : OpenSimplex D) : OpenSimplex D :=
  ⟨WithLp.toLp 2 (Statistics.simplexPerturb p.1 q.1), by
    have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp p.one_le_dim
    simpa [Convexity.mem_openSimplex_iff] using
      Convexity.mem_openSimplex_iff.mp (Statistics.mem_openSimplex_simplexPerturb p.pos q.pos)⟩

/-- Coordinate equality bridging `perturb` and `Statistics.simplexPerturb`. -/
theorem perturb_eq_simplexPerturb {D : ℕ} (p q : OpenSimplex D) :
    ((perturb p q).1 : Fin D → ℝ) = Statistics.simplexPerturb p.1 q.1 := by
  ext i; rw [perturb, PiLp.toLp_apply]

/-- Definition of `perturb`. -/
theorem perturb_def {D : ℕ} (p q : OpenSimplex D) :
    perturb p q = openClosure p.one_le_dim (fun i ↦ p.1 i * q.1 i)
      (fun i ↦ mul_pos (p.pos i) (q.pos i)) := by
  ext i
  rw [perturb, PiLp.toLp_apply, Statistics.simplexPerturb_apply, openClosure_apply]

/-- Coordinate formula for perturbation. -/
@[simp]
theorem perturb_apply {D : ℕ} (p q : OpenSimplex D) (i : Fin D) :
    (perturb p q).1 i = (p.1 i * q.1 i) / ∑ j, p.1 j * q.1 j := by
  rw [perturb_def, openClosure_apply]

/-- Powering $\alpha \odot p = \mathcal{C}((p_i^\alpha)_i)$ on `OpenSimplex D`,
backed by `Statistics.simplexPower`. -/
noncomputable def powering {D : ℕ} (α : ℝ) (p : OpenSimplex D) : OpenSimplex D :=
  ⟨WithLp.toLp 2 (Statistics.simplexPower α p.1), by
    have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp p.one_le_dim
    simpa [Convexity.mem_openSimplex_iff] using
      Convexity.mem_openSimplex_iff.mp (Statistics.mem_openSimplex_simplexPower α p.pos)⟩

/-- Coordinate equality bridging `powering` and `Statistics.simplexPower`. -/
theorem powering_eq_simplexPower {D : ℕ} (α : ℝ) (p : OpenSimplex D) :
    ((powering α p).1 : Fin D → ℝ) = Statistics.simplexPower α p.1 := by
  ext i; rw [powering, PiLp.toLp_apply]

/-- Definition of `powering`. -/
theorem powering_def {D : ℕ} (α : ℝ) (p : OpenSimplex D) :
    powering α p = openClosure p.one_le_dim (fun i ↦ (p.1 i) ^ α)
      (fun i ↦ Real.rpow_pos_of_pos (p.pos i) α) := by
  ext i
  rw [powering, PiLp.toLp_apply, Statistics.simplexPower_apply, openClosure_apply]

/-- Coordinate formula for powering. -/
@[simp]
theorem powering_apply {D : ℕ} (α : ℝ) (p : OpenSimplex D) (i : Fin D) :
    (powering α p).1 i = (p.1 i) ^ α / ∑ j, (p.1 j) ^ α := by
  rw [powering_def, openClosure_apply]

/-- Aitchison inverse $\ominus p = \mathcal{C}((p_i^{-1})_i)$ on `OpenSimplex D`. -/
noncomputable def aitchisonInv {D : ℕ} (p : OpenSimplex D) : OpenSimplex D :=
  openClosure p.one_le_dim (fun i ↦ (p.1 i)⁻¹) (fun i ↦ inv_pos.mpr (p.pos i))

/-- Definition of `aitchisonInv`. -/
theorem aitchisonInv_def {D : ℕ} (p : OpenSimplex D) :
    aitchisonInv p =
      openClosure p.one_le_dim (fun i ↦ (p.1 i)⁻¹) (fun i ↦ inv_pos.mpr (p.pos i)) := by
  rw [aitchisonInv]

/-- Coordinate formula for `aitchisonInv`. -/
@[simp]
theorem aitchisonInv_apply {D : ℕ} (p : OpenSimplex D) (i : Fin D) :
    (aitchisonInv p).1 i = (p.1 i)⁻¹ / ∑ j, (p.1 j)⁻¹ := by
  rw [aitchisonInv_def, openClosure_apply]

/-- `aitchisonInv p` equals `(-1) ⊙ p`. -/
@[simp]
theorem neg_one_powering_eq_inv {D : ℕ} (p : OpenSimplex D) :
    powering (-1) p = aitchisonInv p := by
  ext i
  simp [Real.rpow_neg_one]

/-- Commutativity of perturbation, via `Statistics.simplexPerturb_comm`. -/
theorem perturb_comm {D : ℕ} (p q : OpenSimplex D) : perturb p q = perturb q p := by
  ext i
  rw [perturb, perturb, PiLp.toLp_apply, PiLp.toLp_apply, Statistics.simplexPerturb_comm]

/-- Left identity law for perturbation with `uniformComp`, via
`Statistics.simplexPerturb_uniform_left`. -/
@[simp]
theorem uniform_perturb {D : ℕ} (hD : 1 ≤ D) (p : OpenSimplex D) :
    perturb (uniformComp D hD) p = p := by
  ext i
  have hfun : (fun _ : Fin D ↦ (Fintype.card (Fin D) : ℝ)⁻¹) = (uniformComp D hD).1 := by
    ext j; simp [uniformComp_apply]
  rw [perturb, PiLp.toLp_apply, ← hfun, Statistics.simplexPerturb_uniform_left p.2]

/-- Right identity law for perturbation with `uniformComp`. -/
@[simp]
theorem perturb_uniform {D : ℕ} (hD : 1 ≤ D) (p : OpenSimplex D) :
    perturb p (uniformComp D hD) = p := by
  rw [perturb_comm, uniform_perturb]

/-! ### Geometric mean, CLR bijection, ILR, and Aitchison distance -/

/-- Geometric mean $g(x) = (\prod_{i=1}^D x_i)^{1/D}$ of positive coordinates,
reusing `Statistics.geomMean`. -/
noncomputable def geomMean {D : ℕ} (x : Fin D → ℝ) : ℝ :=
  Statistics.geomMean x

/-- Definition of `geomMean`. -/
theorem geomMean_def {D : ℕ} (x : Fin D → ℝ) :
    geomMean x = (∏ i, x i) ^ ((D : ℝ)⁻¹) := by
  rw [geomMean, Statistics.geomMean_def, Fintype.card_fin]

/-- Positivity of `geomMean` for positive inputs, via `Statistics.geomMean_pos`. -/
theorem geomMean_pos {D : ℕ} {x : Fin D → ℝ} (hx : ∀ i, 0 < x i) : 0 < geomMean x :=
  Statistics.geomMean_pos hx

/-- Log of `geomMean` equals the arithmetic mean of component logs when all inputs are positive,
via `Statistics.log_geomMean`. -/
theorem log_geomMean {D : ℕ} {x : Fin D → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (geomMean x) = (D : ℝ)⁻¹ * ∑ i, Real.log (x i) := by
  simpa [geomMean] using Statistics.log_geomMean hx

/-- Centered log-ratio transform $\mathrm{clr}_D(p) \in \mathcal{H}_D$, backed by
`Convexity.centeredLogRatio`: $(\mathrm{clr}_D(p))_i = \log p_i - \frac{1}{D}\sum_j \log p_j$. -/
noncomputable def clr {D : ℕ} (p : OpenSimplex D) : sumZeroHyperplane D :=
  ⟨WithLp.toLp 2 (Convexity.centeredLogRatio (p.1 : Fin D → ℝ)),
    (mem_sumZeroHyperplane_iff _).mpr <| by
      have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp p.one_le_dim
      simpa [PiLp.toLp_apply] using Convexity.sum_centeredLogRatio (p.1 : Fin D → ℝ)⟩

/-- Coordinate equality bridging `clr` and `Convexity.centeredLogRatio`. -/
theorem clr_apply_eq_centeredLogRatio {D : ℕ} (p : OpenSimplex D) (i : Fin D) :
    (clr p).1 i = Convexity.centeredLogRatio (p.1 : Fin D → ℝ) i := by
  rw [clr, PiLp.toLp_apply]

/-- Definition of `clr`. -/
theorem clr_def {D : ℕ} (p : OpenSimplex D) :
    (clr p).1 = WithLp.toLp 2 (fun i ↦ Real.log (p.1 i) - (D : ℝ)⁻¹ * ∑ j, Real.log (p.1 j)) := by
  ext i
  rw [clr_apply_eq_centeredLogRatio, Convexity.centeredLogRatio_apply, PiLp.toLp_apply,
    Fintype.card_fin, div_eq_inv_mul, mul_comm]

/-- Coordinate formula for `clr p`. -/
@[simp]
theorem clr_apply {D : ℕ} (p : OpenSimplex D) (i : Fin D) :
    (clr p).1 i = Real.log (p.1 i) - (D : ℝ)⁻¹ * ∑ j, Real.log (p.1 j) := by
  rw [clr_def, PiLp.toLp_apply]

/-- Formula $\mathrm{clr}_D(p)_i = \log(p_i / g(p))$, via
`Statistics.centeredLogRatio_eq_log_div_geomMean`. -/
theorem clr_apply_eq_log_div_geomMean {D : ℕ} (p : OpenSimplex D) (i : Fin D) :
    (clr p).1 i = Real.log (p.1 i / geomMean p.1) := by
  rw [clr_apply_eq_centeredLogRatio, geomMean,
    Statistics.centeredLogRatio_eq_log_div_geomMean p.pos i]

/-- Helper: centering a vector cancels additive constant shifts. -/
private lemma sub_mean_shift {D : ℕ} (hD : 1 ≤ D) (x : Fin D → ℝ) (c : ℝ) (i : Fin D) :
    (x i + c) - (D : ℝ)⁻¹ * ∑ j, (x j + c) = x i - (D : ℝ)⁻¹ * ∑ j, x j := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

/-- `clr` of `openClosure` cancels the closure normalizing sum. -/
theorem clr_openClosure {D : ℕ} (hD : 1 ≤ D) (x : Fin D → ℝ) (hx : ∀ i, 0 < x i) (i : Fin D) :
    (clr (openClosure hD x hx)).1 i =
      Real.log (x i) - (D : ℝ)⁻¹ * ∑ j, Real.log (x j) := by
  have hS : 0 < ∑ j : Fin D, x j :=
    Finset.sum_pos (fun j _ ↦ hx j) ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  rw [clr_apply]
  have hlog : ∀ j : Fin D, Real.log ((openClosure hD x hx).1 j) =
      Real.log (x j) + (-Real.log (∑ k, x k)) := fun j ↦ by
    rw [openClosure_apply, Real.log_div (hx j).ne' hS.ne']
    ring
  simp_rw [hlog]
  exact sub_mean_shift hD (fun j ↦ Real.log (x j)) (-Real.log (∑ k, x k)) i

/-- `clr` of `uniformComp` is `0`, via `Convexity.centeredLogRatio_uniform`. -/
@[simp]
theorem clr_uniformComp {D : ℕ} (hD : 1 ≤ D) : clr (uniformComp D hD) = 0 := by
  ext i
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  have hfun :
      ((uniformComp D hD).1 : Fin D → ℝ) = fun _ : Fin D ↦ (Fintype.card (Fin D) : ℝ)⁻¹ := by
    ext j; simp [uniformComp_apply]
  rw [clr_apply_eq_centeredLogRatio, hfun, Convexity.centeredLogRatio_uniform]
  simp

/-- `clr` turns perturbation into addition in $\mathcal{H}_D$, via
`Statistics.centeredLogRatio_simplexPerturb`. -/
@[simp]
theorem clr_perturb {D : ℕ} (p q : OpenSimplex D) : clr (perturb p q) = clr p + clr q := by
  ext i
  rw [clr_apply_eq_centeredLogRatio, perturb_eq_simplexPerturb,
    Statistics.centeredLogRatio_simplexPerturb p.pos q.pos i, Submodule.coe_add, PiLp.add_apply,
    clr_apply_eq_centeredLogRatio, clr_apply_eq_centeredLogRatio]

/-- `clr` turns powering into scalar multiplication in $\mathcal{H}_D$, via
`Statistics.centeredLogRatio_simplexPower`. -/
@[simp]
theorem clr_powering {D : ℕ} (α : ℝ) (p : OpenSimplex D) :
    clr (powering α p) = α • clr p := by
  ext i
  rw [clr_apply_eq_centeredLogRatio, powering_eq_simplexPower,
    Statistics.centeredLogRatio_simplexPower α p.pos i, Submodule.coe_smul, PiLp.smul_apply,
    smul_eq_mul, clr_apply_eq_centeredLogRatio]

/-- `clr` turns `aitchisonInv` into negation in $\mathcal{H}_D$. -/
@[simp]
theorem clr_aitchisonInv {D : ℕ} (p : OpenSimplex D) : clr (aitchisonInv p) = -clr p := by
  rw [← neg_one_powering_eq_inv, clr_powering, neg_one_smul]

/-- Inverse of `clr`, given by $\mathcal{C}(\exp x)$. -/
noncomputable def closureExp {D : ℕ} (hD : 1 ≤ D) (x : EuclideanSpace ℝ (Fin D)) : OpenSimplex D :=
  openClosure hD (fun i ↦ Real.exp (x i)) (fun i ↦ Real.exp_pos (x i))

/-- Coordinate formula for `closureExp`. -/
@[simp]
theorem closureExp_apply {D : ℕ} (hD : 1 ≤ D) (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    (closureExp hD x).1 i = Real.exp (x i) / ∑ j, Real.exp (x j) := by
  rw [closureExp, openClosure_apply]

/-- Bridge between `closureExp` and `Finset.univ.softmax` (from `CenteredLogRatio`). -/
theorem closureExp_apply_eq_softmax {D : ℕ} (hD : 1 ≤ D) (x : EuclideanSpace ℝ (Fin D))
    (i : Fin D) :
    (closureExp hD x).1 i = Finset.univ.softmax (x : Fin D → ℝ) i := by
  rw [closureExp_apply, Finset.softmax_apply]

/-- `clr (closureExp x) = x` when `x ∈ sumZeroHyperplane D`, via
`Convexity.centeredLogRatio_softmax_of_mem_zeroSumHyperplane`. -/
@[simp]
theorem clr_closureExp {D : ℕ} (hD : 1 ≤ D) (x : sumZeroHyperplane D) :
    clr (closureExp hD x.1) = x := by
  ext i
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  have hmem : (x.1 : Fin D → ℝ) ∈ Convexity.zeroSumHyperplane (Fin D) :=
    Convexity.mem_zeroSumHyperplane.mpr ((mem_sumZeroHyperplane_iff x.1).mp x.2)
  have hsoft : ((closureExp hD x.1).1 : Fin D → ℝ) = Finset.univ.softmax (x.1 : Fin D → ℝ) := by
    ext j; exact closureExp_apply_eq_softmax hD x.1 j
  rw [clr_apply_eq_centeredLogRatio, hsoft,
    Convexity.centeredLogRatio_softmax_of_mem_zeroSumHyperplane hmem]

/-- `closureExp (clr p) = p` on `OpenSimplex D`, via
`Convexity.softmax_centeredLogRatio_of_mem_openSimplex`. -/
@[simp]
theorem closureExp_clr {D : ℕ} (p : OpenSimplex D) :
    closureExp p.one_le_dim (clr p).1 = p := by
  ext i
  have hclr_fun : ((clr p).1 : Fin D → ℝ) = Convexity.centeredLogRatio (p.1 : Fin D → ℝ) := by
    ext j; exact clr_apply_eq_centeredLogRatio p j
  rw [closureExp_apply_eq_softmax, hclr_fun,
    Convexity.softmax_centeredLogRatio_of_mem_openSimplex p.2]

/-- Explicit bijection `OpenSimplex D ≃ sumZeroHyperplane D` given by `clr` and `closureExp`. -/
noncomputable def clrEquiv (D : ℕ) (hD : 1 ≤ D) : OpenSimplex D ≃ sumZeroHyperplane D where
  toFun := clr
  invFun x := closureExp hD x.1
  left_inv p := closureExp_clr p
  right_inv x := clr_closureExp hD x

/-- Evaluation of `clrEquiv`. -/
@[simp]
theorem clrEquiv_apply {D : ℕ} (hD : 1 ≤ D) (p : OpenSimplex D) :
    clrEquiv D hD p = clr p := by
  rw [clrEquiv]; rfl

/-- Evaluation of `(clrEquiv D hD).symm`. -/
@[simp]
theorem clrEquiv_symm_apply {D : ℕ} (hD : 1 ≤ D) (x : sumZeroHyperplane D) :
    (clrEquiv D hD).symm x = closureExp hD x.1 := by
  rw [clrEquiv]; rfl

/-- `clr` is injective on `OpenSimplex D`. -/
theorem clr_injective {D : ℕ} : Function.Injective (clr (D := D)) := fun p q h ↦ by
  have hpq := congrArg (fun x : sumZeroHyperplane D ↦ closureExp p.one_le_dim x.1) h
  simpa [closureExp_clr] using hpq

/-- Associativity of perturbation on `OpenSimplex D`. -/
theorem perturb_assoc {D : ℕ} (p q r : OpenSimplex D) :
    perturb (perturb p q) r = perturb p (perturb q r) := by
  apply clr_injective
  simp [add_assoc]

/-- `powering` respects scalar identity `1`. -/
@[simp]
theorem one_powering {D : ℕ} (p : OpenSimplex D) : powering 1 p = p := by
  apply clr_injective
  simp

/-- `powering` respects `0` (`0 ⊙ p = e_D`). -/
@[simp]
theorem zero_powering {D : ℕ} (p : OpenSimplex D) :
    powering 0 p = uniformComp D p.one_le_dim := by
  apply clr_injective
  simp

/-- `powering` compatibility `(α * β) ⊙ p = α ⊙ (β ⊙ p)`. -/
theorem mul_powering {D : ℕ} (α β : ℝ) (p : OpenSimplex D) :
    powering (α * β) p = powering α (powering β p) := by
  apply clr_injective
  simp [mul_smul]

/-- Left distributivity of `powering` over `perturb`. -/
theorem powering_perturb {D : ℕ} (α : ℝ) (p q : OpenSimplex D) :
    powering α (perturb p q) = perturb (powering α p) (powering α q) := by
  apply clr_injective
  simp [smul_add]

/-- Right distributivity of `powering` over `perturb`. -/
theorem add_powering {D : ℕ} (α β : ℝ) (p : OpenSimplex D) :
    powering (α + β) p = perturb (powering α p) (powering β p) := by
  apply clr_injective
  simp [add_smul]

/-- `p ⊕ (⊖ p) = e_D`. -/
@[simp]
theorem perturb_aitchisonInv {D : ℕ} (p : OpenSimplex D) :
    perturb p (aitchisonInv p) = uniformComp D p.one_le_dim := by
  apply clr_injective
  simp

/-- `clr` is continuous on `OpenSimplex D`. -/
@[fun_prop]
theorem continuous_clr {D : ℕ} : Continuous (clr (D := D)) := by
  rw [continuous_induced_rng]
  change Continuous (fun p : OpenSimplex D ↦ (clr p).1)
  have hfun : (fun p : OpenSimplex D ↦ (clr p).1) = fun p : OpenSimplex D ↦
      WithLp.toLp 2 (fun i ↦ Real.log (p.1 i) - (D : ℝ)⁻¹ * ∑ j, Real.log (p.1 j)) := by
    ext p i; rw [clr_apply, PiLp.toLp_apply]
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin D) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  have hlog : ∀ k : Fin D, Continuous (fun p : OpenSimplex D ↦ Real.log (p.1 k)) := fun k ↦ by
    refine Continuous.log ?_ (fun p ↦ (p.pos k).ne')
    exact (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  exact (hlog i).sub (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ hlog j))

/-- Isometric log-ratio transform $\mathrm{ilr}_V(p) = V^*\mathrm{clr}_D(p)$ for an orthonormal
basis $V$ of $\mathcal{H}_D$. -/
noncomputable def ilr {D : ℕ}
    (V : OrthonormalBasis (Fin (D - 1)) ℝ (sumZeroHyperplane D)) (p : OpenSimplex D) :
    EuclideanSpace ℝ (Fin (D - 1)) :=
  V.repr (clr p)

/-- Definition of `ilr`. -/
theorem ilr_def {D : ℕ}
    (V : OrthonormalBasis (Fin (D - 1)) ℝ (sumZeroHyperplane D)) (p : OpenSimplex D) :
    ilr V p = V.repr (clr p) := by
  rw [ilr]

/-- Coordinate evaluation of `ilr V p` via inner products in $\mathcal{H}_D$. -/
@[simp]
theorem ilr_apply {D : ℕ}
    (V : OrthonormalBasis (Fin (D - 1)) ℝ (sumZeroHyperplane D)) (p : OpenSimplex D)
    (k : Fin (D - 1)) :
    ilr V p k = ⟪V k, clr p⟫_ℝ := by
  rw [ilr_def, V.repr_apply_apply]

/-- Aitchison distance $d_A(p, q) = \|\mathrm{clr}_D(p) - \mathrm{clr}_D(q)\|_2$. -/
noncomputable def dA {D : ℕ} (p q : OpenSimplex D) : ℝ :=
  ‖(clr p).1 - (clr q).1‖

/-- Definition of `dA`. -/
theorem dA_def {D : ℕ} (p q : OpenSimplex D) :
    dA p q = ‖(clr p).1 - (clr q).1‖ := by
  rw [dA]

/-- Squared Aitchison distance equals the sum of squared differences of CLR coordinates. -/
theorem dA_sq {D : ℕ} (p q : OpenSimplex D) :
    dA p q ^ 2 = ∑ i : Fin D, ((clr p).1 i - (clr q).1 i) ^ 2 := by
  rw [dA_def, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply]

/-- Squared Aitchison distance bridges directly to `Statistics.aitchisonDistSq`. -/
theorem dA_sq_eq_aitchisonDistSq {D : ℕ} (p q : OpenSimplex D) :
    dA p q ^ 2 = Statistics.aitchisonDistSq (p.1 : Fin D → ℝ) (q.1 : Fin D → ℝ) := by
  rw [dA_sq, Statistics.aitchisonDistSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [clr_apply_eq_centeredLogRatio, clr_apply_eq_centeredLogRatio]

/-- `dA` equals Euclidean distance in any ILR basis. -/
theorem dA_eq_ilr {D : ℕ}
    (V : OrthonormalBasis (Fin (D - 1)) ℝ (sumZeroHyperplane D)) (p q : OpenSimplex D) :
    dA p q = ‖ilr V p - ilr V q‖ := by
  rw [dA_def, ilr_def, ilr_def, ← map_sub V.repr, V.repr.norm_map]
  rfl

/-- Nonnegativity of `dA`. -/
theorem dA_nonneg {D : ℕ} (p q : OpenSimplex D) : 0 ≤ dA p q :=
  norm_nonneg _

/-- Self-distance under `dA` is zero. -/
@[simp]
theorem dA_self {D : ℕ} (p : OpenSimplex D) : dA p p = 0 := by
  simp [dA_def]

/-- Symmetry of `dA`. -/
theorem dA_symm {D : ℕ} (p q : OpenSimplex D) : dA p q = dA q p := by
  simp [dA_def, norm_sub_rev]

/-- Triangle inequality for `dA`. -/
theorem dA_triangle {D : ℕ} (p q r : OpenSimplex D) :
    dA p r ≤ dA p q + dA q r := by
  simpa [dA_def] using norm_sub_le_norm_sub_add_norm_sub (clr p).1 (clr q).1 (clr r).1

/-- Zero-distance iff identity for `dA`. -/
@[simp]
theorem dA_eq_zero_iff {D : ℕ} (p q : OpenSimplex D) : dA p q = 0 ↔ p = q := by
  rw [dA_def, norm_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ clr_injective (Subtype.ext h), fun h ↦ by rw [h]⟩

/-- Strict positivity of `dA` for distinct compositions. -/
theorem dA_pos_of_ne {D : ℕ} {p q : OpenSimplex D} (h : p ≠ q) : 0 < dA p q :=
  lt_of_le_of_ne (dA_nonneg p q) (fun h0 ↦ h ((dA_eq_zero_iff p q).mp h0.symm))

/-- In dimension `D = 1`, `dA` vanishes identically. -/
theorem dA_eq_zero_of_dim_one {p q : OpenSimplex 1} : dA p q = 0 := by
  have hpq : p = q := by
    ext i
    have hp := p.sum_eq_one
    have hq := q.sum_eq_one
    simp only [Fin.sum_univ_one] at hp hq
    rw [Subsingleton.elim i 0, hp, hq]
  rw [hpq, dA_self]

/-- Perturbation invariance of `dA`. -/
@[simp]
theorem dA_perturb_left {D : ℕ} (c p q : OpenSimplex D) :
    dA (perturb c p) (perturb c q) = dA p q := by
  simp [dA_def]

/-- Powering homogeneity of `dA`. -/
@[simp]
theorem dA_powering {D : ℕ} (α : ℝ) (p q : OpenSimplex D) :
    dA (powering α p) (powering α q) = |α| * dA p q := by
  rw [dA_def, dA_def, clr_powering, clr_powering]
  simp only [Submodule.coe_smul]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]

/-- Continuity of `dA` on pairs in `OpenSimplex D`. -/
@[fun_prop]
theorem continuous_dA {D : ℕ} :
    Continuous (fun pq : OpenSimplex D × OpenSimplex D ↦ dA pq.1 pq.2) := by
  have h1 : Continuous (fun pq : OpenSimplex D × OpenSimplex D ↦ (clr pq.1).1) :=
    continuous_subtype_val.comp (continuous_clr.comp continuous_fst)
  have h2 : Continuous (fun pq : OpenSimplex D × OpenSimplex D ↦ (clr pq.2).1) :=
    continuous_subtype_val.comp (continuous_clr.comp continuous_snd)
  simpa [dA_def] using (h1.sub h2).norm

/-! ### Permutations, subcompositions, sink drop, and sink embedding -/

/-- Left action of coordinate permutations on `OpenSimplex D`, defined by
$(\sigma p)_i = p_{\sigma^{-1} i}$. -/
noncomputable def permuteComp {D : ℕ} (σ : Equiv.Perm (Fin D)) (p : OpenSimplex D) :
    OpenSimplex D :=
  ⟨WithLp.toLp 2 (fun i ↦ p.1 (σ⁻¹ i)),
    ⟨fun i ↦ p.pos (σ⁻¹ i),
     by
      exact Equiv.sum_comp σ⁻¹ (fun i ↦ p.1 i) |>.trans p.sum_eq_one⟩⟩

/-- Coordinate formula for `permuteComp`. -/
@[simp]
theorem permuteComp_apply {D : ℕ} (σ : Equiv.Perm (Fin D)) (p : OpenSimplex D)
    (i : Fin D) :
    (permuteComp σ p).1 i = p.1 (σ⁻¹ i) := by
  rw [permuteComp, PiLp.toLp_apply]

/-- Identity permutation fixes every composition. -/
@[simp]
theorem one_permuteComp {D : ℕ} (p : OpenSimplex D) : permuteComp 1 p = p := by
  ext i
  rw [permuteComp_apply, inv_one, Equiv.Perm.coe_one, id_eq]

/-- Multiplicativity of the left permutation action. -/
theorem mul_permuteComp {D : ℕ} (σ τ : Equiv.Perm (Fin D)) (p : OpenSimplex D) :
    permuteComp (σ * τ) p = permuteComp σ (permuteComp τ p) := by
  ext i
  rw [permuteComp_apply, permuteComp_apply, permuteComp_apply, mul_inv_rev,
    Equiv.Perm.mul_apply]

/-- `permuteComp` fixes `uniformComp`. -/
@[simp]
theorem permuteComp_uniformComp {D : ℕ} (hD : 1 ≤ D) (σ : Equiv.Perm (Fin D)) :
    permuteComp σ (uniformComp D hD) = uniformComp D hD := by
  ext i; simp

/-- `clr` intertwines `permuteComp` with coordinate permutation on $\mathcal{H}_D$. -/
theorem clr_permuteComp_apply {D : ℕ} (σ : Equiv.Perm (Fin D)) (p : OpenSimplex D) (i : Fin D) :
    (clr (permuteComp σ p)).1 i = (clr p).1 (σ⁻¹ i) := by
  rw [clr_apply, clr_apply, permuteComp_apply]
  have hs : (∑ j : Fin D, Real.log ((permuteComp σ p).1 j)) = ∑ j : Fin D, Real.log (p.1 j) := by
    simp_rw [permuteComp_apply]
    exact Equiv.sum_comp σ⁻¹ (fun j ↦ Real.log (p.1 j))
  rw [hs]

/-- Permutation invariance of `dA`. -/
@[simp]
theorem dA_permuteComp {D : ℕ} (σ : Equiv.Perm (Fin D)) (p q : OpenSimplex D) :
    dA (permuteComp σ p) (permuteComp σ q) = dA p q := by
  have hsq : dA (permuteComp σ p) (permuteComp σ q) ^ 2 = dA p q ^ 2 := by
    rw [dA_sq, dA_sq]
    simp_rw [clr_permuteComp_apply]
    exact Equiv.sum_comp σ⁻¹ (fun i ↦ ((clr p).1 i - (clr q).1 i) ^ 2)
  nlinarith [dA_nonneg (permuteComp σ p) (permuteComp σ q), dA_nonneg p q]

/-- Subcomposition $p^{(S)} = \mathcal{C}((p_i)_{i \in S})$ in the inherited coordinate order. -/
noncomputable def subcomp {D : ℕ} (p : OpenSimplex D) (S : Finset (Fin D)) (hS : S.Nonempty) :
    OpenSimplex S.card :=
  openClosure hS.card_pos
    (fun k ↦ p.1 (S.orderEmbOfFin rfl k))
    (fun k ↦ p.pos (S.orderEmbOfFin rfl k))

/-- Coordinate formula for `subcomp`. -/
@[simp]
theorem subcomp_apply {D : ℕ} (p : OpenSimplex D) (S : Finset (Fin D)) (hS : S.Nonempty)
    (k : Fin S.card) :
    (subcomp p S hS).1 k = p.1 (S.orderEmbOfFin rfl k) / ∑ j : Fin S.card,
      p.1 (S.orderEmbOfFin rfl j) := by
  rw [subcomp, openClosure_apply]

/-- Subcomposition of a closed simplex point on a subset `S` whose coordinates in `S` are
strictly positive. -/
noncomputable def closedSubcompOpen {D : ℕ} (p : ClosedSimplex D) (S : Finset (Fin D))
    (hS : S.Nonempty) (hpos : ∀ i ∈ S, 0 < p.1 i) : OpenSimplex S.card :=
  openClosure hS.card_pos
    (fun k ↦ p.1 (S.orderEmbOfFin rfl k))
    (fun k ↦ hpos _ (Finset.orderEmbOfFin_mem S rfl k))

/-- Coordinate formula for `closedSubcompOpen`. -/
@[simp]
theorem closedSubcompOpen_apply {D : ℕ} (p : ClosedSimplex D) (S : Finset (Fin D))
    (hS : S.Nonempty) (hpos : ∀ i ∈ S, 0 < p.1 i) (k : Fin S.card) :
    (closedSubcompOpen p S hS hpos).1 k =
      p.1 (S.orderEmbOfFin rfl k) / ∑ j : Fin S.card, p.1 (S.orderEmbOfFin rfl j) := by
  rw [closedSubcompOpen, openClosure_apply]

/-- Embedding of content indices `Fin (D - 1)` into `{1, ..., D - 1} ⊆ Fin D`. -/
def contentIdx {D : ℕ} (hD : 2 ≤ D) (j : Fin (D - 1)) : Fin D :=
  ⟨j.1 + 1, by omega⟩

/-- Underlying natural number value of `contentIdx`. -/
@[simp]
theorem val_contentIdx {D : ℕ} (hD : 2 ≤ D) (j : Fin (D - 1)) :
    (contentIdx hD j).1 = j.1 + 1 := by
  rw [contentIdx]

/-- Underlying natural number value of `contentIdx` is nonzero. -/
theorem contentIdx_val_ne_zero {D : ℕ} (hD : 2 ≤ D) (j : Fin (D - 1)) :
    (contentIdx hD j).1 ≠ 0 := by
  rw [val_contentIdx]
  omega

/-- `contentIdx` returns nonzero coordinates. -/
theorem contentIdx_ne_zero {D : ℕ} (hD : 2 ≤ D) (j : Fin (D - 1)) :
    contentIdx hD j ≠ ⟨0, by omega⟩ := by
  rw [contentIdx]
  simp [Fin.ext_iff]

/-- `contentIdx` is injective. -/
theorem contentIdx_injective {D : ℕ} (hD : 2 ≤ D) : Function.Injective (contentIdx hD) := by
  intro a b h
  rw [contentIdx, contentIdx] at h
  ext
  simpa [Fin.ext_iff] using h

/-- Splitting a sum over `Fin D` into coordinate `0` plus the sum over `contentIdx`. -/
theorem sum_fin_eq_zero_add_content {D : ℕ} (hD : 2 ≤ D) (f : Fin D → ℝ) :
    ∑ i : Fin D, f i = f ⟨0, by omega⟩ + ∑ j : Fin (D - 1), f (contentIdx hD j) := by
  have heq : D = (D - 1) + 1 := by omega
  let e : Fin ((D - 1) + 1) ≃ Fin D := finCongr heq.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_succ]
  rfl

/-- The sum of the content coordinates of `p : OpenSimplex D` equals `1 - p_0`. -/
theorem sum_content_eq_one_sub {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    ∑ j : Fin (D - 1), p.1 (contentIdx hD j) = 1 - p.1 ⟨0, by omega⟩ := by
  have hs := p.sum_eq_one
  rw [sum_fin_eq_zero_add_content hD (fun i ↦ p.1 i)] at hs
  linarith

/-- Sink-removal and re-closure map $R_0(x) = (x_1, \dots, x_{D-1}) / (1 - x_0) \in
\mathcal{S}^{D-1}$. -/
noncomputable def sinkDrop {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) : OpenSimplex (D - 1) :=
  openClosure (by omega)
    (fun j ↦ p.1 (contentIdx hD j))
    (fun j ↦ p.pos (contentIdx hD j))

/-- Coordinate formula for `sinkDrop`. -/
@[simp]
theorem sinkDrop_apply {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) (j : Fin (D - 1)) :
    (sinkDrop hD p).1 j = p.1 (contentIdx hD j) / (1 - p.1 ⟨0, by omega⟩) := by
  rw [sinkDrop, openClosure_apply, sum_content_eq_one_sub hD p]

/-- `sinkDrop` commutes with perturbation. -/
@[simp]
theorem sinkDrop_perturb {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    sinkDrop hD (perturb p q) = perturb (sinkDrop hD p) (sinkDrop hD q) := by
  ext j
  have hpsum : 0 < 1 - p.1 ⟨0, by omega⟩ := sub_pos.mpr (p.lt_one hD _)
  have hqsum : 0 < 1 - q.1 ⟨0, by omega⟩ := sub_pos.mpr (q.lt_one hD _)
  have hpqsum : 0 < ∑ k : Fin D, p.1 k * q.1 k :=
    Finset.sum_pos (fun k _ ↦ mul_pos (p.pos k) (q.pos k)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hc_pos : 0 < ∑ l : Fin (D - 1), p.1 (contentIdx hD l) * q.1 (contentIdx hD l) :=
    Finset.sum_pos (fun l _ ↦ mul_pos (p.pos _) (q.pos _)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_drop :
      1 - (perturb p q).1 ⟨0, by omega⟩ =
        (∑ l : Fin (D - 1), p.1 (contentIdx hD l) * q.1 (contentIdx hD l)) /
          ∑ k : Fin D, p.1 k * q.1 k := by
    rw [perturb_apply, one_sub_div hpqsum.ne']
    rw [sum_fin_eq_zero_add_content hD (fun k ↦ p.1 k * q.1 k)]
    ring
  have hprod_sum :
      (∑ l : Fin (D - 1), (sinkDrop hD p).1 l * (sinkDrop hD q).1 l) =
        (∑ l : Fin (D - 1), p.1 (contentIdx hD l) * q.1 (contentIdx hD l)) /
          ((1 - p.1 ⟨0, by omega⟩) * (1 - q.1 ⟨0, by omega⟩)) := by
    simp_rw [sinkDrop_apply, div_mul_div_comm, ← Finset.sum_div]
  rw [sinkDrop_apply, hsum_drop, perturb_apply, perturb_apply, hprod_sum,
    sinkDrop_apply, sinkDrop_apply]
  field_simp [hpsum.ne', hqsum.ne', hpqsum.ne', hc_pos.ne']

/-- `sinkDrop` commutes with powering. -/
@[simp]
theorem sinkDrop_powering {D : ℕ} (hD : 2 ≤ D) (α : ℝ) (p : OpenSimplex D) :
    sinkDrop hD (powering α p) = powering α (sinkDrop hD p) := by
  ext j
  have hpsum : 0 < 1 - p.1 ⟨0, by omega⟩ := sub_pos.mpr (p.lt_one hD _)
  have hpows : 0 < ∑ k : Fin D, (p.1 k) ^ α :=
    Finset.sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (p.pos k) α) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hc_pos : 0 < ∑ l : Fin (D - 1), (p.1 (contentIdx hD l)) ^ α :=
    Finset.sum_pos (fun l _ ↦ Real.rpow_pos_of_pos (p.pos _) α) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum_drop :
      1 - (powering α p).1 ⟨0, by omega⟩ =
        (∑ l : Fin (D - 1), (p.1 (contentIdx hD l)) ^ α) / ∑ k : Fin D, (p.1 k) ^ α := by
    rw [powering_apply, one_sub_div hpows.ne']
    rw [sum_fin_eq_zero_add_content hD (fun k ↦ (p.1 k) ^ α)]
    ring
  have hpow_sum :
      (∑ l : Fin (D - 1), ((sinkDrop hD p).1 l) ^ α) =
        (∑ l : Fin (D - 1), (p.1 (contentIdx hD l)) ^ α) / (1 - p.1 ⟨0, by omega⟩) ^ α := by
    simp_rw [sinkDrop_apply, Real.div_rpow (p.nonneg _) hpsum.le α, ← Finset.sum_div]
  rw [sinkDrop_apply, hsum_drop, powering_apply, powering_apply, hpow_sum, sinkDrop_apply,
    Real.div_rpow (p.nonneg _) hpsum.le α]
  have hrpow_pos : 0 < (1 - p.1 ⟨0, by omega⟩) ^ α := Real.rpow_pos_of_pos hpsum α
  field_simp [hpows.ne', hc_pos.ne', hrpow_pos.ne']

/-- `sinkDrop` preserves `uniformComp`. -/
@[simp]
theorem sinkDrop_uniformComp {D : ℕ} (hD : 2 ≤ D) :
    sinkDrop hD (uniformComp D (by omega)) = uniformComp (D - 1) (by omega) := by
  ext j
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD1ne : ((D - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : (1 : ℝ) - (D : ℝ)⁻¹ = ((D - 1 : ℕ) : ℝ) / D := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  simp only [sinkDrop_apply, uniformComp_apply, hsub]
  field_simp

/-- `sinkDrop` is continuous on `OpenSimplex D`. -/
@[fun_prop]
theorem continuous_sinkDrop {D : ℕ} (hD : 2 ≤ D) : Continuous (sinkDrop hD) := by
  rw [continuous_induced_rng]
  change Continuous (fun p : OpenSimplex D ↦ (sinkDrop hD p).1)
  have hfun : (fun p : OpenSimplex D ↦ (sinkDrop hD p).1) = fun p : OpenSimplex D ↦
      WithLp.toLp 2 (fun j ↦ p.1 (contentIdx hD j) / (1 - p.1 ⟨0, by omega⟩)) := by
    ext p j; rw [sinkDrop_apply, PiLp.toLp_apply]
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin (D - 1)) ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
  refine Continuous.div ?_ ?_ (fun p : OpenSimplex D ↦ sub_ne_zero.mpr (p.lt_one hD _).ne')
  · exact (EuclideanSpace.proj (contentIdx hD j)).continuous.comp continuous_subtype_val
  · exact continuous_const.sub
      ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin D)).continuous.comp continuous_subtype_val)

private noncomputable def sinkEmbedFun (D : ℕ) (s : ℝ) (π : OpenSimplex (D - 1)) (i : Fin D) : ℝ :=
  if _ : i.1 = 0 then s else (1 - s) * π.1 ⟨i.1 - 1, by omega⟩

private lemma sinkEmbedFun_zero {D : ℕ} (hD : 2 ≤ D) (s : ℝ) (π : OpenSimplex (D - 1)) :
    sinkEmbedFun D s π ⟨0, by omega⟩ = s := by
  rw [sinkEmbedFun]
  split_ifs with h
  · rfl
  · exact False.elim (h rfl)

private lemma sinkEmbedFun_content {D : ℕ} (hD : 2 ≤ D) (s : ℝ) (π : OpenSimplex (D - 1))
    (j : Fin (D - 1)) :
    sinkEmbedFun D s π (contentIdx hD j) = (1 - s) * π.1 j := by
  rw [sinkEmbedFun]
  split_ifs with h
  · exact False.elim ((by rw [contentIdx]; simp : (contentIdx hD j).1 ≠ 0) h)
  · rfl

/-- Embedding $(s, (1 - s)\pi) \in \mathcal{S}^D$ for $s \in (0, 1)$ and $\pi \in
\mathcal{S}^{D-1}$. -/
noncomputable def sinkEmbed {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) : OpenSimplex D :=
  ⟨WithLp.toLp 2 (sinkEmbedFun D s π),
    ⟨fun i ↦ by
      rw [PiLp.toLp_apply, sinkEmbedFun]
      split_ifs
      · exact hs0
      · exact mul_pos (sub_pos.mpr hs1) (π.pos _),
     by
      have hcoord : (∑ i : Fin D, (WithLp.toLp 2 (sinkEmbedFun D s π) :
          EuclideanSpace ℝ (Fin D)) i) = ∑ i : Fin D, sinkEmbedFun D s π i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply]
      rw [hcoord, sum_fin_eq_zero_add_content hD, sinkEmbedFun_zero hD s π,
        Finset.sum_congr rfl fun j _ ↦ sinkEmbedFun_content hD s π j,
        ← Finset.mul_sum, π.sum_eq_one, mul_one]
      ring⟩⟩

/-- Zeroth coordinate of `sinkEmbed`. -/
@[simp]
theorem sinkEmbed_zero {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) :
    (sinkEmbed hD hs0 hs1 π).1 ⟨0, by omega⟩ = s := by
  rw [sinkEmbed, PiLp.toLp_apply]
  exact sinkEmbedFun_zero hD s π

/-- Content coordinate of `sinkEmbed`. -/
@[simp]
theorem sinkEmbed_content {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) (j : Fin (D - 1)) :
    (sinkEmbed hD hs0 hs1 π).1 (contentIdx hD j) = (1 - s) * π.1 j := by
  rw [sinkEmbed, PiLp.toLp_apply]
  exact sinkEmbedFun_content hD s π j

/-- `sinkDrop` recovers $\pi$ from $(s, (1 - s)\pi)$. -/
@[simp]
theorem sinkDrop_sinkEmbed {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) :
    sinkDrop hD (sinkEmbed hD hs0 hs1 π) = π := by
  ext j
  rw [sinkDrop_apply, sinkEmbed_zero, sinkEmbed_content]
  have hsne : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  field_simp

/-- Every $p \in \mathcal{S}^D$ factors uniquely as $(p_0, (1 - p_0) R_0(p))$. -/
@[simp]
theorem sinkEmbed_sinkDrop {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    sinkEmbed hD (p.pos ⟨0, by omega⟩) (p.lt_one hD ⟨0, by omega⟩) (sinkDrop hD p) = p := by
  ext i
  by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi0, sinkEmbed_zero]
  · let j : Fin (D - 1) := ⟨i.1 - 1, by omega⟩
    have hj : contentIdx hD j = i := by
      ext
      rw [contentIdx]
      simp [j]
      omega
    rw [← hj, sinkEmbed_content, sinkDrop_apply]
    have hsne : 1 - p.1 ⟨0, by omega⟩ ≠ 0 := (sub_pos.mpr (p.lt_one hD _)).ne'
    field_simp

end Papers.arxiv_2608_14712

end
