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

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import PaperLib.Statistics.Estimation.FrechetMean.Basic
public import Papers.arxiv_2608_14712.SimplexGeometry

import Mathlib.Basic.Real.Basic

/-!
# Coherent Aitchison Toolkit and Pythagorean Sink Decomposition

Formalizes the coherent compositional diagnostics (`def:toolkit`) and the orthogonal CLR
Pythagorean sink decomposition (`lem:pythagoras`).

## Main declarations

* `aitchisonCenter`, `aitchisonMetricSpace`, `mem_aitchisonFrechetMeanSet_iff`: the Aitchison
  mean $\mathrm{cen}(\{p_t\})$ and proof that it is the unique empirical Fréchet mean under $d_A$,
  bridged to `ProbabilityTheory.empiricalFrechetMeanSet`.
* `rhoA`, `sinkBalance`, `dAc`, `CAc`, `aitchisonTotalVar`: ILR-cosine similarity $\rho_A$,
  sink balance $b(p)$, content distance $d_A^\perp$, content log-ratio dispersion $C_A^\perp$,
  and total Aitchison variance.
* `balanceVec`, `contentSubspace`, `contentLift`, `projContent`,
  `clr_eq_balance_add_contentLift`, `dA_sq_eq_dAc_sq_add_balance_sq`, `sinkAdaptedBasisOf`:
  exact orthogonal decomposition $\mathrm{clr}(p) = b(p) u_b + J \mathrm{clr}(p')$, Pythagorean
  identity $d_A(p,q)^2 = d_A^\perp(p,q)^2 + (b(p) - b(q))^2$, and sink-adapted ILR basis.

## Source correspondence

Formalizes `def:toolkit` (`main.tex:158-166`) and `lem:pythagoras` (`main.tex:168-175`,
`appendix.tex:683-810`) in `arXiv:2608.14712v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_14712

open scoped InnerProductSpace

/-! ### Head signature / Aitchison center and Fréchet mean uniqueness (`def:toolkit` (a)) -/

/-- The Aitchison mean (head signature)
$\mathrm{cen}(\{p_t\}_{t \in \iota}) = \mathcal{C}(\exp(\frac{1}{|\iota|}\sum_t \log p_t))$ on
`OpenSimplex D`. -/
noncomputable def aitchisonCenter {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → OpenSimplex D) : OpenSimplex D :=
  openClosure (P (Classical.arbitrary ι)).one_le_dim
    (fun i ↦ Real.exp ((Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, Real.log ((P t).1 i)))
    (fun _ ↦ Real.exp_pos _)

/-- Coordinate formula for `aitchisonCenter`. -/
@[simp]
theorem aitchisonCenter_apply {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → OpenSimplex D) (i : Fin D) :
    (aitchisonCenter P).1 i =
      Real.exp ((Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, Real.log ((P t).1 i)) /
        ∑ j : Fin D, Real.exp ((Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, Real.log ((P t).1 j)) := by
  rw [aitchisonCenter, openClosure_apply]

/-- `clr` turns `aitchisonCenter` into the arithmetic mean in $\mathcal{H}_D$. -/
@[simp]
theorem clr_aitchisonCenter {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → OpenSimplex D) :
    clr (aitchisonCenter P) = (Fintype.card ι : ℝ)⁻¹ • ∑ t : ι, clr (P t) := by
  ext i
  rw [aitchisonCenter, clr_openClosure]
  have hcoe : (∑ t : ι, (clr (P t)).1) i = ∑ t : ι, (clr (P t)).1 i := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Submodule.coe_smul, PiLp.smul_apply, Submodule.coe_sum, hcoe]
  simp only [Real.log_exp, clr_apply, smul_eq_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  have hcomm :
      (∑ x : Fin D, ∑ t : ι, (D : ℝ)⁻¹ * ((Fintype.card ι : ℝ)⁻¹ * Real.log ((P t).1 x))) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, ∑ x : Fin D, (D : ℝ)⁻¹ * Real.log ((P t).1 x) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hcomm, ← Finset.mul_sum]
  ring

/-- `aitchisonCenter` of a constant family is that composition. -/
@[simp]
theorem aitchisonCenter_const {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : OpenSimplex D) :
    aitchisonCenter (fun _ : ι ↦ p) = p := by
  apply clr_injective
  rw [clr_aitchisonCenter, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hne, one_smul]

/-- Perturbation equivariance of `aitchisonCenter`. -/
theorem aitchisonCenter_perturb {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : OpenSimplex D) (P : ι → OpenSimplex D) :
    aitchisonCenter (fun t ↦ perturb c (P t)) = perturb c (aitchisonCenter P) := by
  apply clr_injective
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [clr_aitchisonCenter, clr_perturb, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Powering equivariance of `aitchisonCenter`. -/
theorem aitchisonCenter_powering {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ℝ) (P : ι → OpenSimplex D) :
    aitchisonCenter (fun t ↦ powering α (P t)) = powering α (aitchisonCenter P) := by
  apply clr_injective
  simp only [clr_aitchisonCenter, clr_powering, ← Finset.smul_sum, smul_comm α]

/-- Exact variance-bias decomposition around `aitchisonCenter P`:
$\sum_t d_A(q, P_t)^2 = \sum_t d_A(\mathrm{cen}(P), P_t)^2 + |\iota| d_A(q, \mathrm{cen}(P))^2$. -/
theorem sum_dA_sq_eq_add_card_mul {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → OpenSimplex D) (q : OpenSimplex D) :
    ∑ t : ι, dA q (P t) ^ 2 =
      ∑ t : ι, dA (aitchisonCenter P) (P t) ^ 2 +
        (Fintype.card ι : ℝ) * dA q (aitchisonCenter P) ^ 2 := by
  set m := aitchisonCenter P
  have hm : ∑ t : ι, ((clr m).1 - (clr (P t)).1) = 0 := by
    have hsum : ∑ t : ι, (clr m - clr (P t)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
      have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [clr_aitchisonCenter, smul_smul, mul_inv_cancel₀ hne, one_smul, sub_self]
    simpa [Submodule.coe_sum] using congrArg Subtype.val hsum
  have hexp : ∀ t : ι, dA q (P t) ^ 2 =
      dA m (P t) ^ 2 + dA q m ^ 2 + 2 * ⟪(clr q).1 - (clr m).1, (clr m).1 - (clr (P t)).1⟫_ℝ := by
    intro t
    have hsplit : (clr q).1 - (clr (P t)).1 =
        ((clr q).1 - (clr m).1) + ((clr m).1 - (clr (P t)).1) := by abel
    rw [dA_def, dA_def, dA_def, hsplit, norm_add_sq_real]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← inner_sum, hm, inner_zero_right, mul_zero, add_zero]

/-- `aitchisonCenter P` is the unique minimizer of $\sum_t d_A(q, P_t)^2$. -/
theorem aitchisonCenter_unique_min {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → OpenSimplex D) (q : OpenSimplex D) :
    (∀ z : OpenSimplex D, ∑ t : ι, dA q (P t) ^ 2 ≤ ∑ t : ι, dA z (P t) ^ 2) ↔
      q = aitchisonCenter P := by
  constructor
  · intro hmin
    have hle := hmin (aitchisonCenter P)
    rw [sum_dA_sq_eq_add_card_mul P q] at hle
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have hsq : dA q (aitchisonCenter P) ^ 2 ≤ 0 := by nlinarith
    have h0 : dA q (aitchisonCenter P) = 0 := by
      nlinarith [sq_nonneg (dA q (aitchisonCenter P)), dA_nonneg q (aitchisonCenter P)]
    exact (dA_eq_zero_iff q (aitchisonCenter P)).mp h0
  · rintro rfl z
    rw [sum_dA_sq_eq_add_card_mul P z]
    have hnonneg : 0 ≤ (Fintype.card ι : ℝ) * dA z (aitchisonCenter P) ^ 2 := by positivity
    linarith

/-- The Aitchison metric structure on `OpenSimplex D` induced by `clr`, packaged as an
explicit definition (not a global instance on `Subtype`) to preserve subtype hygiene. -/
@[instance_reducible]
noncomputable def aitchisonMetricSpace (D : ℕ) : MetricSpace (OpenSimplex D) :=
  MetricSpace.induced clr clr_injective inferInstance

/-- Distance under `aitchisonMetricSpace D` agrees definitionally with `dA`. -/
theorem aitchisonMetricSpace_dist {D : ℕ} (p q : OpenSimplex D) :
    @dist (OpenSimplex D) (aitchisonMetricSpace D).toDist p q = dA p q := by
  rw [aitchisonMetricSpace, dA_def]
  rfl

/-- Characterization of `ProbabilityTheory.empiricalFrechetMeanSet` under `aitchisonMetricSpace`:
the empirical Fréchet mean set is the singleton `{aitchisonCenter P}`. -/
theorem mem_aitchisonFrechetMeanSet_iff {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → OpenSimplex D) (q : OpenSimplex D) :
    q ∈ @PaperLib.ProbabilityTheory.empiricalFrechetMeanSet ι (OpenSimplex D) _
        (aitchisonMetricSpace D).toPseudoMetricSpace P ↔
      q = aitchisonCenter P := by
  rw [@PaperLib.ProbabilityTheory.mem_empiricalFrechetMeanSet_iff_sum_le ι (OpenSimplex D) _
    (aitchisonMetricSpace D).toPseudoMetricSpace _ P q]
  simp_rw [aitchisonMetricSpace_dist]
  exact aitchisonCenter_unique_min P q

/-- The empirical Aitchison Fréchet mean set equals `{aitchisonCenter P}`. -/
theorem aitchisonFrechetMeanSet_eq_singleton {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → OpenSimplex D) :
    @PaperLib.ProbabilityTheory.empiricalFrechetMeanSet ι (OpenSimplex D) _
        (aitchisonMetricSpace D).toPseudoMetricSpace P =
      {aitchisonCenter P} := by
  ext q
  exact mem_aitchisonFrechetMeanSet_iff P q

/-! ### Direction similarity, sink balance, content metrics, and Aitchison variance -/

/-- Aitchison direction similarity (ILR-cosine)
$\rho_A(p, q) = \langle \mathrm{clr}(p), \mathrm{clr}(q) \rangle /
(\|\mathrm{clr}(p)\| \|\mathrm{clr}(q)\|)$. -/
noncomputable def rhoA {D : ℕ} (p q : OpenSimplex D) : ℝ :=
  ⟪(clr p).1, (clr q).1⟫_ℝ / (‖(clr p).1‖ * ‖(clr q).1‖)

/-- Definition of `rhoA`. -/
theorem rhoA_def {D : ℕ} (p q : OpenSimplex D) :
    rhoA p q = ⟪(clr p).1, (clr q).1⟫_ℝ / (‖(clr p).1‖ * ‖(clr q).1‖) := by
  rw [rhoA]

/-- Symmetry of `rhoA`. -/
theorem rhoA_symm {D : ℕ} (p q : OpenSimplex D) : rhoA p q = rhoA q p := by
  rw [rhoA_def, rhoA_def, real_inner_comm, mul_comm ‖(clr p).1‖ ‖(clr q).1‖]

/-- `rhoA p p = 1` whenever `p ≠ uniformComp D p.one_le_dim`. -/
@[simp]
theorem rhoA_self {D : ℕ} {p : OpenSimplex D} (hp : p ≠ uniformComp D p.one_le_dim) :
    rhoA p p = 1 := by
  have hclr : (clr p).1 ≠ 0 := by
    intro h0
    apply hp
    apply clr_injective
    rw [clr_uniformComp]
    exact Subtype.ext h0
  rw [rhoA_def, real_inner_self_eq_norm_sq, sq]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr hclr) (norm_ne_zero_iff.mpr hclr))

/-- Cauchy–Schwarz bound `|rhoA p q| ≤ 1` for non-uniform compositions. -/
theorem abs_rhoA_le_one {D : ℕ} {p q : OpenSimplex D}
    (hp : p ≠ uniformComp D p.one_le_dim) (hq : q ≠ uniformComp D q.one_le_dim) :
    |rhoA p q| ≤ 1 := by
  have hclrp : (clr p).1 ≠ 0 := fun h0 ↦
    hp (clr_injective (by rw [clr_uniformComp]; exact Subtype.ext h0))
  have hclrq : (clr q).1 ≠ 0 := fun h0 ↦
    hq (clr_injective (by rw [clr_uniformComp]; exact Subtype.ext h0))
  rw [rhoA_def, abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    div_le_one (mul_pos (norm_pos_iff.mpr hclrp) (norm_pos_iff.mpr hclrq))]
  exact abs_real_inner_le_norm (clr p).1 (clr q).1

/-- `rhoA` agrees with the Euclidean cosine in any ILR orthonormal basis `V`. -/
theorem rhoA_eq_ilr {D : ℕ}
    (V : OrthonormalBasis (Fin (D - 1)) ℝ (sumZeroHyperplane D)) (p q : OpenSimplex D) :
    rhoA p q = ⟪ilr V p, ilr V q⟫_ℝ / (‖ilr V p‖ * ‖ilr V q‖) := by
  rw [rhoA_def, ilr_def, ilr_def, V.repr.inner_map_map, V.repr.norm_map, V.repr.norm_map]
  rfl

/-- Sink balance $b(p) = \sqrt{\frac{D - 1}{D}} \log \frac{p_0}{g(p_1, \dots, p_{D-1})}$. -/
noncomputable def sinkBalance {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) : ℝ :=
  Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
    Real.log (p.1 ⟨0, by omega⟩ / geomMean (fun j : Fin (D - 1) ↦ p.1 (contentIdx hD j)))

/-- Definition of `sinkBalance`. -/
theorem sinkBalance_def {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    sinkBalance hD p =
      Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
        Real.log (p.1 ⟨0, by omega⟩ / geomMean (fun j : Fin (D - 1) ↦ p.1 (contentIdx hD j))) := by
  rw [sinkBalance]

/-- Sink balance of `uniformComp` vanishes. -/
@[simp]
theorem sinkBalance_uniformComp {D : ℕ} (hD : 2 ≤ D) :
    sinkBalance hD (uniformComp D (by omega)) = 0 := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hg : geomMean (fun j : Fin (D - 1) ↦ (uniformComp D (by omega)).1 (contentIdx hD j)) =
      (D : ℝ)⁻¹ := by
    rw [geomMean_def]
    have hD1ne : ((D - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [uniformComp_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    simp [hD1ne]
  rw [sinkBalance_def, uniformComp_apply, hg, div_self (inv_ne_zero hDpos.ne'),
    Real.log_one, mul_zero]

/-- Content distance $d_A^\perp(p, q) = d_A(R_0 p, R_0 q)$ on `OpenSimplex D`. -/
noncomputable def dAc {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) : ℝ :=
  dA (sinkDrop hD p) (sinkDrop hD q)

/-- Definition of `dAc`. -/
theorem dAc_def {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    dAc hD p q = dA (sinkDrop hD p) (sinkDrop hD q) := by
  rw [dAc]

/-- Nonnegativity of `dAc`. -/
theorem dAc_nonneg {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) : 0 ≤ dAc hD p q :=
  dA_nonneg _ _

/-- Self content distance vanishes. -/
@[simp]
theorem dAc_self {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) : dAc hD p p = 0 :=
  dA_self _

/-- Symmetry of `dAc`. -/
theorem dAc_symm {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) : dAc hD p q = dAc hD q p :=
  dA_symm _ _

/-- Triangle inequality for `dAc`. -/
theorem dAc_triangle {D : ℕ} (hD : 2 ≤ D) (p q r : OpenSimplex D) :
    dAc hD p r ≤ dAc hD p q + dAc hD q r :=
  dA_triangle _ _ _

/-- `dAc p q = 0` iff `sinkDrop p = sinkDrop q`. -/
@[simp]
theorem dAc_eq_zero_iff {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    dAc hD p q = 0 ↔ sinkDrop hD p = sinkDrop hD q := by
  rw [dAc_def, dA_eq_zero_iff]

/-- Perturbation invariance of `dAc`. -/
@[simp]
theorem dAc_perturb {D : ℕ} (hD : 2 ≤ D) (c p q : OpenSimplex D) :
    dAc hD (perturb c p) (perturb c q) = dAc hD p q := by
  rw [dAc_def, dAc_def, sinkDrop_perturb, sinkDrop_perturb, dA_perturb_left]

/-- Powering homogeneity of `dAc`. -/
@[simp]
theorem dAc_powering {D : ℕ} (hD : 2 ≤ D) (α : ℝ) (p q : OpenSimplex D) :
    dAc hD (powering α p) (powering α q) = |α| * dAc hD p q := by
  rw [dAc_def, dAc_def, sinkDrop_powering, sinkDrop_powering, dA_powering]

/-- `dAc` depends only on the content factors under `sinkEmbed`. -/
@[simp]
theorem dAc_sinkEmbed {D : ℕ} (hD : 2 ≤ D) {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (π η : OpenSimplex (D - 1)) :
    dAc hD (sinkEmbed hD hs0 hs1 π) (sinkEmbed hD ht0 ht1 η) = dA π η := by
  rw [dAc_def, sinkDrop_sinkEmbed, sinkDrop_sinkEmbed]

/-- Continuity of `dAc` on `OpenSimplex D × OpenSimplex D`. -/
@[fun_prop]
theorem continuous_dAc {D : ℕ} (hD : 2 ≤ D) :
    Continuous (fun pq : OpenSimplex D × OpenSimplex D ↦ dAc hD pq.1 pq.2) := by
  have hfun : (fun pq : OpenSimplex D × OpenSimplex D ↦ dAc hD pq.1 pq.2) =
      fun pq ↦ dA (sinkDrop hD pq.1) (sinkDrop hD pq.2) := by
    ext pq; exact dAc_def hD pq.1 pq.2
  rw [hfun]
  exact continuous_dA.comp ((continuous_sinkDrop hD).prodMap (continuous_sinkDrop hD))

/-- Content log-ratio dispersion $C_A^\perp(p) = \|\clr_{D-1}(R_0 p)\|_2$. -/
noncomputable def CAc {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) : ℝ :=
  ‖(clr (sinkDrop hD p)).1‖

/-- Definition of `CAc`. -/
theorem CAc_def {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    CAc hD p = ‖(clr (sinkDrop hD p)).1‖ := by
  rw [CAc]

/-- `CAc p` equals `dA (sinkDrop hD p) (uniformComp (D - 1) _)`. -/
theorem CAc_eq_dA_uniform {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    CAc hD p = dA (sinkDrop hD p) (uniformComp (D - 1) (by omega)) := by
  rw [CAc_def, dA_def, clr_uniformComp, Submodule.coe_zero, sub_zero]

/-- Nonnegativity of `CAc`. -/
theorem CAc_nonneg {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) : 0 ≤ CAc hD p :=
  norm_nonneg _

/-- `CAc p = 0` iff the content subcomposition is uniform. -/
@[simp]
theorem CAc_eq_zero_iff {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    CAc hD p = 0 ↔ sinkDrop hD p = uniformComp (D - 1) (by omega) := by
  rw [CAc_eq_dA_uniform, dA_eq_zero_iff]

/-- `CAc` of `uniformComp` vanishes. -/
@[simp]
theorem CAc_uniformComp {D : ℕ} (hD : 2 ≤ D) : CAc hD (uniformComp D (by omega)) = 0 := by
  rw [CAc_eq_zero_iff, sinkDrop_uniformComp]

/-- Powering homogeneity of `CAc`. -/
@[simp]
theorem CAc_powering {D : ℕ} (hD : 2 ≤ D) (α : ℝ) (p : OpenSimplex D) :
    CAc hD (powering α p) = |α| * CAc hD p := by
  rw [CAc_eq_dA_uniform, CAc_eq_dA_uniform, sinkDrop_powering,
    ← zero_powering (sinkDrop hD p),
    ← dA_powering α (sinkDrop hD p) (powering 0 (sinkDrop hD p)),
    ← mul_powering, mul_zero]

/-- `CAc` depends only on the content factor under `sinkEmbed`. -/
@[simp]
theorem CAc_sinkEmbed {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) :
    CAc hD (sinkEmbed hD hs0 hs1 π) = ‖(clr π).1‖ := by
  rw [CAc_def, sinkDrop_sinkEmbed]

/-- Continuity of `CAc`. -/
@[fun_prop]
theorem continuous_CAc {D : ℕ} (hD : 2 ≤ D) : Continuous (CAc hD) := by
  have hfun : CAc hD = fun p ↦ ‖(clr (sinkDrop hD p)).1‖ := by
    ext p; exact CAc_def hD p
  rw [hfun]
  exact (continuous_subtype_val.comp (continuous_clr.comp (continuous_sinkDrop hD))).norm

/-- Total Aitchison variance $\mathrm{Var}_A(P) = \frac{1}{n}\sum_t d_A(P_t, \cen(P))^2$. -/
noncomputable def aitchisonTotalVar {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → OpenSimplex D) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, dA (P t) (aitchisonCenter P) ^ 2

/-- Definition of `aitchisonTotalVar`. -/
theorem aitchisonTotalVar_def {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → OpenSimplex D) :
    aitchisonTotalVar P = (Fintype.card ι : ℝ)⁻¹ * ∑ t : ι, dA (P t) (aitchisonCenter P) ^ 2 := by
  rw [aitchisonTotalVar]

/-- Nonnegativity of `aitchisonTotalVar`. -/
theorem aitchisonTotalVar_nonneg {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → OpenSimplex D) : 0 ≤ aitchisonTotalVar P := by
  rw [aitchisonTotalVar_def]
  positivity

/-- Perturbation invariance of `aitchisonTotalVar`. -/
@[simp]
theorem aitchisonTotalVar_perturb {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : OpenSimplex D) (P : ι → OpenSimplex D) :
    aitchisonTotalVar (fun t ↦ perturb c (P t)) = aitchisonTotalVar P := by
  simp only [aitchisonTotalVar_def, aitchisonCenter_perturb, dA_perturb_left]

/-- Powering homogeneity of `aitchisonTotalVar`. -/
@[simp]
theorem aitchisonTotalVar_powering {D : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ℝ) (P : ι → OpenSimplex D) :
    aitchisonTotalVar (fun t ↦ powering α (P t)) = α ^ 2 * aitchisonTotalVar P := by
  simp only [aitchisonTotalVar_def, aitchisonCenter_powering, dA_powering, mul_pow,
    sq_abs, ← Finset.mul_sum]
  ring

/-! ### Orthogonal sink decomposition and Pythagorean identity (`lem:pythagoras`) -/

private noncomputable def balanceVecFun (D : ℕ) (i : Fin D) : ℝ :=
  Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * if i.1 = 0 then 1 else -(((D - 1 : ℕ) : ℝ)⁻¹)

/-- Unit balance direction $u_b = \sqrt{\frac{D-1}{D}}(1, -\frac{1}{D-1}, \dots, -\frac{1}{D-1})$
in $\mathcal{H}_D$. -/
noncomputable def balanceVec {D : ℕ} (hD : 2 ≤ D) : sumZeroHyperplane D :=
  ⟨WithLp.toLp 2 (balanceVecFun D), by
    rw [mem_sumZeroHyperplane_iff]
    have hcoord : (∑ i : Fin D, (WithLp.toLp 2 (balanceVecFun D) :
        EuclideanSpace ℝ (Fin D)) i) = ∑ i : Fin D, balanceVecFun D i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply]
    rw [hcoord, sum_fin_eq_zero_add_content hD]
    have h0 : balanceVecFun D ⟨0, by omega⟩ = Real.sqrt (((D - 1 : ℕ) : ℝ) / D) := by
      rw [balanceVecFun]; simp
    have hc : ∀ j : Fin (D - 1), balanceVecFun D (contentIdx hD j) =
        -(Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * ((D - 1 : ℕ) : ℝ)⁻¹) := fun j ↦ by
      rw [balanceVecFun]
      simp
    rw [h0]
    simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hD1ne : ((D - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    ring⟩

/-- Zeroth coordinate of `balanceVec`. -/
@[simp]
theorem balanceVec_apply_zero {D : ℕ} (hD : 2 ≤ D) :
    (balanceVec hD).1.1 ⟨0, by omega⟩ = Real.sqrt (((D - 1 : ℕ) : ℝ) / D) := by
  rw [balanceVec, PiLp.toLp_apply, balanceVecFun]
  simp

/-- Content coordinate of `balanceVec`. -/
@[simp]
theorem balanceVec_apply_content {D : ℕ} (hD : 2 ≤ D) (j : Fin (D - 1)) :
    (balanceVec hD).1.1 (contentIdx hD j) =
      -(Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * ((D - 1 : ℕ) : ℝ)⁻¹) := by
  rw [balanceVec, PiLp.toLp_apply, balanceVecFun]
  simp

/-- `balanceVec hD` is a unit vector in `sumZeroHyperplane D`. -/
theorem norm_balanceVec {D : ℕ} (hD : 2 ≤ D) : ‖balanceVec hD‖ = 1 := by
  have hsq : ‖balanceVec hD‖ ^ 2 = 1 := by
    change ‖(balanceVec hD).1‖ ^ 2 = 1
    rw [EuclideanSpace.real_norm_sq_eq, sum_fin_eq_zero_add_content hD]
    simp only [balanceVec_apply_zero, balanceVec_apply_content, even_two, Even.neg_pow, mul_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
    have hD1pos : (0 : ℝ) < (D - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hsub : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [Real.sq_sqrt (by positivity), inv_pow]
    field_simp [hDpos.ne', hD1pos.ne']
    rw [hsub]
    ring
  nlinarith [norm_nonneg (balanceVec hD)]

/-- The content hyperplane $W = \{(0, z) : z \in \mathcal{H}_{D-1}\} \le \mathcal{H}_D$. -/
def contentSubspace {D : ℕ} (hD : 2 ≤ D) : Submodule ℝ (sumZeroHyperplane D) where
  carrier := { x | x.1 ⟨0, by omega⟩ = 0 }
  zero_mem' := by simp
  add_mem' hx hy := by
    simp only [Set.mem_ofPred_eq, Submodule.coe_add, PiLp.add_apply] at hx hy ⊢
    linarith
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul] at hx ⊢
    rw [hx, mul_zero]

/-- Membership in `contentSubspace hD`. -/
@[simp]
theorem mem_contentSubspace_iff {D : ℕ} (hD : 2 ≤ D) (x : sumZeroHyperplane D) :
    x ∈ contentSubspace hD ↔ x.1 ⟨0, by omega⟩ = 0 :=
  Iff.rfl

private noncomputable def contentLiftFun (D : ℕ) (hD : 2 ≤ D)
    (z : sumZeroHyperplane (D - 1)) (i : Fin D) : ℝ :=
  if _ : i.1 = 0 then 0 else z.1 ⟨i.1 - 1, by omega⟩

private lemma contentLiftFun_zero {D : ℕ} (hD : 2 ≤ D) (z : sumZeroHyperplane (D - 1)) :
    contentLiftFun D hD z ⟨0, by omega⟩ = 0 := by
  rw [contentLiftFun]; simp

private lemma contentLiftFun_content {D : ℕ} (hD : 2 ≤ D) (z : sumZeroHyperplane (D - 1))
    (j : Fin (D - 1)) :
    contentLiftFun D hD z (contentIdx hD j) = z.1 j := by
  rw [contentLiftFun]
  split_ifs with h
  · exact False.elim (contentIdx_val_ne_zero hD j h)
  · exact congrArg z.1 (Fin.ext (by simp))

private noncomputable def contentLiftVec {D : ℕ} (hD : 2 ≤ D)
    (z : sumZeroHyperplane (D - 1)) : sumZeroHyperplane D :=
  ⟨WithLp.toLp 2 (contentLiftFun D hD z), by
    rw [mem_sumZeroHyperplane_iff]
    have hcoord : (∑ i : Fin D, (WithLp.toLp 2 (contentLiftFun D hD z) :
        EuclideanSpace ℝ (Fin D)) i) = ∑ i : Fin D, contentLiftFun D hD z i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply]
    rw [hcoord, sum_fin_eq_zero_add_content hD, contentLiftFun_zero,
      Finset.sum_congr rfl fun j _ ↦ contentLiftFun_content hD z j]
    have hz := z.2
    rw [mem_sumZeroHyperplane_iff] at hz
    linarith⟩

private lemma contentLiftVec_apply_zero {D : ℕ} (hD : 2 ≤ D) (z : sumZeroHyperplane (D - 1)) :
    (contentLiftVec hD z).1.1 ⟨0, by omega⟩ = 0 := by
  rw [contentLiftVec, PiLp.toLp_apply, contentLiftFun_zero]

private lemma contentLiftVec_apply_content {D : ℕ} (hD : 2 ≤ D)
    (z : sumZeroHyperplane (D - 1)) (j : Fin (D - 1)) :
    (contentLiftVec hD z).1.1 (contentIdx hD j) = z.1 j := by
  rw [contentLiftVec, PiLp.toLp_apply, contentLiftFun_content]

private noncomputable def contentLiftMap {D : ℕ} (hD : 2 ≤ D) :
    sumZeroHyperplane (D - 1) →ₗ[ℝ] sumZeroHyperplane D where
  toFun := contentLiftVec hD
  map_add' x y := by
    ext i
    rw [Submodule.coe_add, PiLp.add_apply]
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0, contentLiftVec_apply_zero, contentLiftVec_apply_zero, contentLiftVec_apply_zero,
        add_zero]
    · let j : Fin (D - 1) := ⟨i.1 - 1, by omega⟩
      have hj : contentIdx hD j = i := Fin.ext (by simp [j]; omega)
      rw [← hj, contentLiftVec_apply_content, contentLiftVec_apply_content,
        contentLiftVec_apply_content, Submodule.coe_add, PiLp.add_apply]
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul]
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0, contentLiftVec_apply_zero, contentLiftVec_apply_zero, mul_zero]
    · let j : Fin (D - 1) := ⟨i.1 - 1, by omega⟩
      have hj : contentIdx hD j = i := Fin.ext (by simp [j]; omega)
      rw [← hj, contentLiftVec_apply_content, contentLiftVec_apply_content, Submodule.coe_smul,
        PiLp.smul_apply, smul_eq_mul]

/-- Isometric zero-extension $J : \mathcal{H}_{D-1} \to_{\text{iso}} \mathcal{H}_D$ sending
$z \mapsto (0, z)$. -/
noncomputable def contentLift {D : ℕ} (hD : 2 ≤ D) :
    sumZeroHyperplane (D - 1) →ₗᵢ[ℝ] sumZeroHyperplane D where
  toLinearMap := contentLiftMap hD
  norm_map' z := by
    have hsq : ‖contentLiftMap hD z‖ ^ 2 = ‖z‖ ^ 2 := by
      change ‖(contentLiftVec hD z).1‖ ^ 2 = ‖z.1‖ ^ 2
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        sum_fin_eq_zero_add_content hD, contentLiftVec_apply_zero, zero_pow two_ne_zero, zero_add]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [contentLiftVec_apply_content]
    nlinarith [norm_nonneg (contentLiftMap hD z), norm_nonneg z]

/-- Zeroth coordinate of `contentLift`. -/
@[simp]
theorem contentLift_apply_zero {D : ℕ} (hD : 2 ≤ D) (z : sumZeroHyperplane (D - 1)) :
    (contentLift hD z).1.1 ⟨0, by omega⟩ = 0 :=
  contentLiftVec_apply_zero hD z

/-- Content coordinate of `contentLift`. -/
@[simp]
theorem contentLift_apply_content {D : ℕ} (hD : 2 ≤ D) (z : sumZeroHyperplane (D - 1))
    (j : Fin (D - 1)) :
    (contentLift hD z).1.1 (contentIdx hD j) = z.1 j :=
  contentLiftVec_apply_content hD z j

/-- `contentLift hD z` belongs to `contentSubspace hD`. -/
theorem contentLift_mem_contentSubspace {D : ℕ} (hD : 2 ≤ D)
    (z : sumZeroHyperplane (D - 1)) :
    contentLift hD z ∈ contentSubspace hD :=
  contentLift_apply_zero hD z

/-- `balanceVec hD` is orthogonal to every element of `contentSubspace hD`. -/
theorem balanceVec_mem_orthogonal {D : ℕ} (hD : 2 ≤ D) :
    balanceVec hD ∈ (contentSubspace hD)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [mem_contentSubspace_iff] at hw
  change ⟪w.1, (balanceVec hD).1⟫_ℝ = 0
  rw [PiLp.inner_apply, sum_fin_eq_zero_add_content hD]
  have hw0 : w.1 ⟨0, by omega⟩ = 0 := hw
  have hsumw : ∑ j : Fin (D - 1), w.1 (contentIdx hD j) = 0 := by
    have htot := w.2
    rw [mem_sumZeroHyperplane_iff, sum_fin_eq_zero_add_content hD, hw0, zero_add] at htot
    exact htot
  simp only [hw0, RCLike.inner_apply, conj_trivial, mul_zero, zero_add, balanceVec_apply_content]
  rw [← Finset.mul_sum, hsumw, mul_zero]

/-- Inner product of `balanceVec hD` and `contentLift hD z` is zero. -/
theorem inner_balanceVec_contentLift {D : ℕ} (hD : 2 ≤ D) (z : sumZeroHyperplane (D - 1)) :
    ⟪balanceVec hD, contentLift hD z⟫_ℝ = 0 := by
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).mp (balanceVec_mem_orthogonal hD) _
    (contentLift_mem_contentSubspace hD z)

/-- Exact orthogonal decomposition in CLR space:
$\clr_D(p) = b(p) u_b + J \clr_{D-1}(R_0 p)$. -/
theorem clr_eq_balance_add_contentLift {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    clr p = (sinkBalance hD p) • balanceVec hD + contentLift hD (clr (sinkDrop hD p)) := by
  ext i
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hD1pos : (0 : ℝ) < (D - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsub : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsq : Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * Real.sqrt (((D - 1 : ℕ) : ℝ) / D) =
      ((D - 1 : ℕ) : ℝ) / D :=
    Real.mul_self_sqrt (by positivity)
  have hp0 : 0 < p.1 ⟨0, by omega⟩ := p.pos _
  have h1p0 : 0 < 1 - p.1 ⟨0, by omega⟩ := sub_pos.mpr (p.lt_one hD _)
  have hgpos : 0 < geomMean (fun j : Fin (D - 1) ↦ p.1 (contentIdx hD j)) :=
    geomMean_pos fun j ↦ p.pos (contentIdx hD j)
  have hlog_g : Real.log (geomMean (fun j : Fin (D - 1) ↦ p.1 (contentIdx hD j))) =
      ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (D - 1), Real.log (p.1 (contentIdx hD j)) :=
    log_geomMean fun j ↦ p.pos (contentIdx hD j)
  have hbal : sinkBalance hD p =
      Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
        (Real.log (p.1 ⟨0, by omega⟩) -
          ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (D - 1), Real.log (p.1 (contentIdx hD j))) := by
    rw [sinkBalance_def, Real.log_div hp0.ne' hgpos.ne', hlog_g]
  rw [Submodule.coe_add, Submodule.coe_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hi0, clr_apply, sum_fin_eq_zero_add_content hD (fun k ↦ Real.log (p.1 k)),
      balanceVec_apply_zero, contentLift_apply_zero, add_zero, hbal]
    have hmul_b : (Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
        (Real.log (p.1 ⟨0, by omega⟩) -
          ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (D - 1), Real.log (p.1 (contentIdx hD j)))) *
        Real.sqrt (((D - 1 : ℕ) : ℝ) / D) =
        (((D - 1 : ℕ) : ℝ) / D) * (Real.log (p.1 ⟨0, by omega⟩) -
          ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (D - 1), Real.log (p.1 (contentIdx hD j))) := by
      have hr : (Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
          (Real.log (p.1 ⟨0, by omega⟩) -
            ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (D - 1), Real.log (p.1 (contentIdx hD j)))) *
          Real.sqrt (((D - 1 : ℕ) : ℝ) / D) =
          (Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * Real.sqrt (((D - 1 : ℕ) : ℝ) / D)) *
            (Real.log (p.1 ⟨0, by omega⟩) -
              ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (D - 1), Real.log (p.1 (contentIdx hD j))) := by
        ring
      rw [hr, hsq]
    rw [hmul_b]
    field_simp [hDpos.ne', hD1pos.ne']
    rw [hsub]
    ring
  · let j : Fin (D - 1) := ⟨i.1 - 1, by omega⟩
    have hj : contentIdx hD j = i := Fin.ext (by simp [j]; omega)
    rw [← hj, clr_apply, sum_fin_eq_zero_add_content hD (fun k ↦ Real.log (p.1 k)),
      balanceVec_apply_content, contentLift_apply_content, clr_apply]
    have hdrop_logs : ∑ k : Fin (D - 1), Real.log ((sinkDrop hD p).1 k) =
        ∑ k : Fin (D - 1), (Real.log (p.1 (contentIdx hD k)) - Real.log (1 - p.1 ⟨0, by omega⟩)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [sinkDrop_apply, Real.log_div (p.pos _).ne' h1p0.ne']
    rw [sinkDrop_apply, Real.log_div (p.pos _).ne' h1p0.ne', hdrop_logs, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq_eq : Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
        -(Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * ((D - 1 : ℕ) : ℝ)⁻¹) = -(D : ℝ)⁻¹ := by
      have hmul : Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
          (Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * ((D - 1 : ℕ) : ℝ)⁻¹) =
          (((D - 1 : ℕ) : ℝ) / D) * ((D - 1 : ℕ) : ℝ)⁻¹ := by
        rw [← mul_assoc, hsq]
      rw [mul_neg, hmul]
      field_simp [hDpos.ne', hD1pos.ne']
    have hterm1 : sinkBalance hD p *
        -(Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * ((D - 1 : ℕ) : ℝ)⁻¹) =
        -(D : ℝ)⁻¹ * (Real.log (p.1 ⟨0, by omega⟩) -
          ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (D - 1), Real.log (p.1 (contentIdx hD k))) := by
      rw [hbal]
      have hassoc : (Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
          (Real.log (p.1 ⟨0, by omega⟩) -
            ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (D - 1), Real.log (p.1 (contentIdx hD k)))) *
          -(Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * ((D - 1 : ℕ) : ℝ)⁻¹) =
          (Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
            -(Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * ((D - 1 : ℕ) : ℝ)⁻¹)) *
          (Real.log (p.1 ⟨0, by omega⟩) -
            ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (D - 1), Real.log (p.1 (contentIdx hD k))) := by
        ring
      rw [hassoc, hsq_eq]
    rw [hterm1]
    field_simp [hDpos.ne', hD1pos.ne']
    rw [hsub]
    ring

/-- Sink balance equals the inner product $\langle \clr_D(p), u_b \rangle$. -/
theorem inner_clr_balanceVec {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    ⟪clr p, balanceVec hD⟫_ℝ = sinkBalance hD p := by
  conv_lhs => rw [clr_eq_balance_add_contentLift hD p]
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_balanceVec, one_pow,
    mul_one, real_inner_comm, inner_balanceVec_contentLift, add_zero]
  simp

/-- Powering homogeneity of `sinkBalance`. -/
@[simp]
theorem sinkBalance_powering {D : ℕ} (hD : 2 ≤ D) (α : ℝ) (p : OpenSimplex D) :
    sinkBalance hD (powering α p) = α * sinkBalance hD p := by
  rw [← inner_clr_balanceVec hD, clr_powering, inner_smul_left, inner_clr_balanceVec]
  simp

/-- Closed-form sink balance of `sinkEmbed hD hs0 hs1 π`. -/
theorem sinkBalance_sinkEmbed {D : ℕ} (hD : 2 ≤ D) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (π : OpenSimplex (D - 1)) :
    sinkBalance hD (sinkEmbed hD hs0 hs1 π) =
      Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
        Real.log (s / ((1 - s) * geomMean π.1)) := by
  rw [sinkBalance_def, sinkEmbed_zero]
  have hg : geomMean (fun j : Fin (D - 1) ↦ (sinkEmbed hD hs0 hs1 π).1 (contentIdx hD j)) =
      (1 - s) * geomMean π.1 := by
    have hD1ne : ((D - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [geomMean_def, geomMean_def]
    simp_rw [sinkEmbed_content, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [Real.mul_rpow (by positivity) (Finset.prod_pos fun j _ ↦ π.pos j).le,
      ← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr hs1).le]
    simp [hD1ne]
  rw [hg]

/-- Orthogonal projection $P_W : \mathcal{H}_D \to \mathcal{H}_D$ onto `contentSubspace hD`. -/
noncomputable def projContent {D : ℕ} (hD : 2 ≤ D) :
    sumZeroHyperplane D →L[ℝ] sumZeroHyperplane D :=
  (contentSubspace hD).starProjection

/-- Definition of `projContent`. -/
theorem projContent_def {D : ℕ} (hD : 2 ≤ D) :
    projContent hD = (contentSubspace hD).starProjection := by
  rw [projContent]

/-- `projContent` projects `clr p` to `contentLift hD (clr (sinkDrop hD p))`. -/
@[simp]
theorem projContent_clr {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    projContent hD (clr p) = contentLift hD (clr (sinkDrop hD p)) := by
  rw [projContent_def]
  exact Submodule.eq_starProjection_of_mem_orthogonal'
    (contentLift_mem_contentSubspace hD _)
    (Submodule.smul_mem _ _ (balanceVec_mem_orthogonal hD))
    ((clr_eq_balance_add_contentLift hD p).trans (add_comm _ _))

/-- **Pythagorean sink decomposition** (`lem:pythagoras`):
$\dA(p, q)^2 = \dAc(p, q)^2 + (b(p) - b(q))^2$. -/
theorem dA_sq_eq_dAc_sq_add_balance_sq {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    dA p q ^ 2 = dAc hD p q ^ 2 + (sinkBalance hD p - sinkBalance hD q) ^ 2 := by
  have hdiff : clr p - clr q =
      (sinkBalance hD p - sinkBalance hD q) • balanceVec hD +
        contentLift hD (clr (sinkDrop hD p) - clr (sinkDrop hD q)) := by
    rw [clr_eq_balance_add_contentLift hD p, clr_eq_balance_add_contentLift hD q,
      map_sub, sub_smul]
    abel
  have hnorm : dA p q ^ 2 = ‖clr p - clr q‖ ^ 2 := by
    rw [dA_def]
    rfl
  have horth : ⟪(sinkBalance hD p - sinkBalance hD q) • balanceVec hD,
      contentLift hD (clr (sinkDrop hD p) - clr (sinkDrop hD q))⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_balanceVec_contentLift, mul_zero]
  rw [hnorm, hdiff, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul,
    Real.norm_eq_abs, norm_balanceVec, mul_one, sq_abs, (contentLift hD).norm_map]
  have hdac : ‖clr (sinkDrop hD p) - clr (sinkDrop hD q)‖ ^ 2 = dAc hD p q ^ 2 := by
    rw [dAc_def, dA_def]
    rfl
  rw [hdac, add_comm]

/-- `dAc` as the norm of the projected CLR difference. -/
theorem dAc_eq_projContent {D : ℕ} (hD : 2 ≤ D) (p q : OpenSimplex D) :
    dAc hD p q = ‖projContent hD (clr p - clr q)‖ := by
  rw [map_sub, projContent_clr, projContent_clr, ← map_sub, (contentLift hD).norm_map, dAc_def,
    dA_def]
  rfl

/-- `CAc` as the norm of the projected CLR vector. -/
theorem CAc_eq_projContent {D : ℕ} (hD : 2 ≤ D) (p : OpenSimplex D) :
    CAc hD p = ‖projContent hD (clr p)‖ := by
  rw [projContent_clr, (contentLift hD).norm_map, CAc_def]
  rfl

private def sinkIdx {D : ℕ} (hD : 2 ≤ D) : Fin (D - 1) ≃ Fin ((D - 2) + 1) :=
  finCongr (by omega)

private noncomputable def sinkAdaptedFamily {D : ℕ} (hD : 2 ≤ D)
    (W : OrthonormalBasis (Fin (D - 2)) ℝ (sumZeroHyperplane (D - 1))) :
    Fin (D - 1) → sumZeroHyperplane D :=
  fun k ↦ Fin.cons (α := fun _ ↦ sumZeroHyperplane D)
    (balanceVec hD) (fun j ↦ contentLift hD (W j)) (sinkIdx hD k)

private lemma sinkAdaptedFamily_orthonormal {D : ℕ} (hD : 2 ≤ D)
    (W : OrthonormalBasis (Fin (D - 2)) ℝ (sumZeroHyperplane (D - 1))) :
    Orthonormal ℝ (sinkAdaptedFamily hD W) := by
  refine (orthonormal_iff_ite (𝕜 := ℝ)).mpr fun a b ↦ ?_
  dsimp only [sinkAdaptedFamily]
  rcases Fin.eq_zero_or_eq_succ (sinkIdx hD a) with ha | ⟨i, ha⟩ <;>
    rcases Fin.eq_zero_or_eq_succ (sinkIdx hD b) with hb | ⟨j, hb⟩
  · have hab : a = b := (sinkIdx hD).injective (ha.trans hb.symm)
    simp only [hab, hb, Fin.cons_zero, ↓reduceIte]
    exact (real_inner_self_eq_norm_sq (balanceVec hD)).trans (by rw [norm_balanceVec, one_pow])
  · have hne : a ≠ b := fun h ↦ by
      have : (0 : Fin ((D - 2) + 1)) = j.succ := ha.symm.trans (by rw [h, hb])
      exact Fin.succ_ne_zero j this.symm
    simp only [ha, hb, Fin.cons_zero, Fin.cons_succ, hne, ↓reduceIte, inner_balanceVec_contentLift]
  · have hne : a ≠ b := fun h ↦ by
      have : i.succ = (0 : Fin ((D - 2) + 1)) := ha.symm.trans (by rw [h, hb])
      exact Fin.succ_ne_zero i this
    simp only [ha, hb, Fin.cons_succ, Fin.cons_zero, hne, ↓reduceIte, real_inner_comm,
      inner_balanceVec_contentLift]
  · have hij : a = b ↔ i = j := by
      constructor
      · intro h
        exact Fin.succ_injective _ (ha.symm.trans (by rw [h, hb]))
      · intro h
        exact (sinkIdx hD).injective (ha.trans (by rw [h, hb]))
    simp only [ha, hb, Fin.cons_succ, (contentLift hD).inner_map_map]
    rw [(orthonormal_iff_ite (𝕜 := ℝ)).mp W.orthonormal i j]
    by_cases h : i = j
    · simp [hij.mpr h, h]
    · simp [mt hij.mp h, h]

private lemma sinkAdaptedFamily_orth_bot {D : ℕ} (hD : 2 ≤ D)
    (W : OrthonormalBasis (Fin (D - 2)) ℝ (sumZeroHyperplane (D - 1))) :
    (Submodule.span ℝ (Set.range (sinkAdaptedFamily hD W)))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal] at hx
  have hbal : ⟪x, balanceVec hD⟫_ℝ = 0 := by
    have hmem : balanceVec hD ∈ Submodule.span ℝ (Set.range (sinkAdaptedFamily hD W)) := by
      refine Submodule.subset_span ⟨(sinkIdx hD).symm 0, ?_⟩
      dsimp only [sinkAdaptedFamily]
      simp
    exact real_inner_comm (balanceVec hD) x ▸ hx _ hmem
  have hx0 : x.1 ⟨0, by omega⟩ = 0 := by
    have hxsum : x.1 ⟨0, by omega⟩ + ∑ j : Fin (D - 1), x.1 (contentIdx hD j) = 0 := by
      have htot := x.2
      rw [mem_sumZeroHyperplane_iff, sum_fin_eq_zero_add_content hD] at htot
      exact htot
    have hinner : ⟪x.1, (balanceVec hD).1⟫_ℝ = 0 := hbal
    rw [PiLp.inner_apply, sum_fin_eq_zero_add_content hD] at hinner
    simp only [balanceVec_apply_zero, balanceVec_apply_content, RCLike.inner_apply,
      conj_trivial] at hinner
    have hsum_term : (∑ j : Fin (D - 1),
        -(Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * ((D - 1 : ℕ) : ℝ)⁻¹) *
          x.1 (contentIdx hD j)) =
        -(Real.sqrt (((D - 1 : ℕ) : ℝ) / D) * ((D - 1 : ℕ) : ℝ)⁻¹) *
          ∑ j : Fin (D - 1), x.1 (contentIdx hD j) := by
      rw [← Finset.mul_sum]
    rw [hsum_term] at hinner
    have hsqrt_pos : 0 < Real.sqrt (((D - 1 : ℕ) : ℝ) / D) :=
      Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
    have hfac : Real.sqrt (((D - 1 : ℕ) : ℝ) / D) *
        (x.1 ⟨0, by omega⟩ - ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (D - 1), x.1 (contentIdx hD j)) =
        0 := by
      linarith
    have hdiff0 :
        x.1 ⟨0, by omega⟩ - ((D - 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (D - 1), x.1 (contentIdx hD j) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hsqrt_pos.ne'
    have hsum_neg : ∑ j : Fin (D - 1), x.1 (contentIdx hD j) = -x.1 ⟨0, by omega⟩ := by
      linarith
    rw [hsum_neg] at hdiff0
    have hmul0 : (1 + ((D - 1 : ℕ) : ℝ)⁻¹) * x.1 ⟨0, by omega⟩ = 0 := by linarith
    have hpos1 : 0 < 1 + ((D - 1 : ℕ) : ℝ)⁻¹ := by positivity
    exact (mul_eq_zero.mp hmul0).resolve_left hpos1.ne'
  let z : sumZeroHyperplane (D - 1) :=
    ⟨WithLp.toLp 2 (fun j ↦ x.1 (contentIdx hD j)), by
      rw [mem_sumZeroHyperplane_iff]
      have hcoord : (∑ j : Fin (D - 1), (WithLp.toLp 2 (fun j ↦ x.1 (contentIdx hD j)) :
          EuclideanSpace ℝ (Fin (D - 1))) j) = ∑ j : Fin (D - 1), x.1 (contentIdx hD j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.toLp_apply]
      have htot := x.2
      rw [mem_sumZeroHyperplane_iff, sum_fin_eq_zero_add_content hD, hx0, zero_add] at htot
      rw [hcoord, htot]⟩
  have hxz : contentLift hD z = x := by
    ext i
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0, contentLift_apply_zero, hx0]
    · let j : Fin (D - 1) := ⟨i.1 - 1, by omega⟩
      have hj : contentIdx hD j = i := Fin.ext (by simp [j]; omega)
      rw [← hj, contentLift_apply_content]
  have hz0 : z = 0 := by
    apply W.repr.injective
    ext j
    rw [map_zero, PiLp.zero_apply, W.repr_apply_apply]
    have hmem : contentLift hD (W j) ∈ Submodule.span ℝ (Set.range (sinkAdaptedFamily hD W)) := by
      refine Submodule.subset_span ⟨(sinkIdx hD).symm j.succ, ?_⟩
      dsimp only [sinkAdaptedFamily]
      simp
    have hinner := hx _ hmem
    rw [← hxz, (contentLift hD).inner_map_map] at hinner
    exact hinner
  rw [Submodule.mem_bot, ← hxz, hz0, map_zero]

/-- Sink-adapted orthonormal basis of $\mathcal{H}_D$ built from `balanceVec hD` and an
orthonormal basis `W` of $\mathcal{H}_{D-1}$. -/
noncomputable def sinkAdaptedBasisOf {D : ℕ} (hD : 2 ≤ D)
    (W : OrthonormalBasis (Fin (D - 2)) ℝ (sumZeroHyperplane (D - 1))) :
    OrthonormalBasis (Fin (D - 1)) ℝ (sumZeroHyperplane D) :=
  OrthonormalBasis.mkOfOrthogonalEqBot (sinkAdaptedFamily_orthonormal hD W)
    (sinkAdaptedFamily_orth_bot hD W)

/-- Zeroth basis vector of `sinkAdaptedBasisOf hD W` is `balanceVec hD`. -/
@[simp]
theorem sinkAdaptedBasisOf_zero {D : ℕ} (hD : 2 ≤ D)
    (W : OrthonormalBasis (Fin (D - 2)) ℝ (sumZeroHyperplane (D - 1))) :
    sinkAdaptedBasisOf hD W ⟨0, by omega⟩ = balanceVec hD := by
  rw [sinkAdaptedBasisOf, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
  dsimp only [sinkAdaptedFamily]
  have h0 : sinkIdx hD ⟨0, by omega⟩ = 0 := Fin.ext rfl
  rw [h0, Fin.cons_zero]

/-- Remaining basis vectors of `sinkAdaptedBasisOf hD W` are `contentLift hD (W j)`. -/
@[simp]
theorem sinkAdaptedBasisOf_succ {D : ℕ} (hD : 2 ≤ D)
    (W : OrthonormalBasis (Fin (D - 2)) ℝ (sumZeroHyperplane (D - 1))) (j : Fin (D - 2)) :
    sinkAdaptedBasisOf hD W ⟨j.1 + 1, by omega⟩ = contentLift hD (W j) := by
  rw [sinkAdaptedBasisOf, OrthonormalBasis.coe_of_orthogonal_eq_bot_mk]
  dsimp only [sinkAdaptedFamily]
  have hj : sinkIdx hD ⟨j.1 + 1, by omega⟩ = j.succ := Fin.ext rfl
  rw [hj, Fin.cons_succ]

/-- The first ILR coordinate in `sinkAdaptedBasisOf hD W` is the sink balance `sinkBalance hD p`. -/
theorem ilr_sinkAdaptedBasisOf_zero {D : ℕ} (hD : 2 ≤ D)
    (W : OrthonormalBasis (Fin (D - 2)) ℝ (sumZeroHyperplane (D - 1))) (p : OpenSimplex D) :
    ilr (sinkAdaptedBasisOf hD W) p ⟨0, by omega⟩ = sinkBalance hD p := by
  rw [ilr_apply, sinkAdaptedBasisOf_zero, real_inner_comm, inner_clr_balanceVec]

/-- The remaining `D - 2` ILR coordinates in `sinkAdaptedBasisOf hD W` equal those of
`sinkDrop hD p` under `W`. -/
theorem ilr_sinkAdaptedBasisOf_succ {D : ℕ} (hD : 2 ≤ D)
    (W : OrthonormalBasis (Fin (D - 2)) ℝ (sumZeroHyperplane (D - 1))) (p : OpenSimplex D)
    (j : Fin (D - 2)) :
    ilr (sinkAdaptedBasisOf hD W) p ⟨j.1 + 1, by omega⟩ = ilr W (sinkDrop hD p) j := by
  rw [ilr_apply, sinkAdaptedBasisOf_succ, ilr_apply]
  conv_lhs => rhs; rw [clr_eq_balance_add_contentLift hD p]
  have h0 : ⟪(contentLift hD) (W j), balanceVec hD⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_balanceVec_contentLift]
  rw [inner_add_right, inner_smul_right, h0, mul_zero, zero_add, (contentLift hD).inner_map_map]

/-- Existence of a sink-adapted orthonormal basis of $\mathcal{H}_D$ (`lem:pythagoras`). -/
theorem exists_sinkAdaptedBasis {D : ℕ} (hD : 2 ≤ D) :
    ∃ V : OrthonormalBasis (Fin (D - 1)) ℝ (sumZeroHyperplane D),
      (V ⟨0, by omega⟩ = balanceVec hD) ∧
      (∀ p : OpenSimplex D, ilr V p ⟨0, by omega⟩ = sinkBalance hD p) ∧
      ∃ W : OrthonormalBasis (Fin (D - 2)) ℝ (sumZeroHyperplane (D - 1)),
        ∀ p : OpenSimplex D, ∀ j : Fin (D - 2),
          ilr V p ⟨j.1 + 1, by omega⟩ = ilr W (sinkDrop hD p) j := by
  have hfin : Module.finrank ℝ (sumZeroHyperplane (D - 1)) = D - 2 := by
    rw [finrank_sumZeroHyperplane (by omega)]
    omega
  let W := stdOrthonormalBasis ℝ (sumZeroHyperplane (D - 1)) |>.reindex (finCongr hfin)
  refine ⟨sinkAdaptedBasisOf hD W, sinkAdaptedBasisOf_zero hD W,
    ilr_sinkAdaptedBasisOf_zero hD W, W, ilr_sinkAdaptedBasisOf_succ hD W⟩

end Papers.arxiv_2608_14712

end

