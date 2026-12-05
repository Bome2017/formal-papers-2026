/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ji, Kai Sheng, "Sharp Born--Infeld
   Sobolev inequality and extremal functions on the lattice graph $\mathbb Z^N$",
   arXiv:2609.18142, https://arxiv.org/abs/2609.18142. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Discrete.Sobolev
public import Papers.arxiv_2609_18142.Q1WeakGradient

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# $L^q$, Gradient $L^p$, and Difference Estimates for $Q_1$ Interpolation on $\mathbb{Z}^N$

This module establishes the quantitative $L^p$ and $L^q$ estimates comparing a lattice function
$u : \mathbb{Z}^N \to \mathbb{R}$, its piecewise constant extension $Pu$ (`piecewiseConstExt`),
its multilinear $Q_1$ interpolant $Iu$ (`q1Interpolant`), and its weak gradient $\nabla Iu$
(`q1GradVec`) under standard Lean axioms:

1. **$L^q$ isometry for $Pu$**: exact `eLpNorm` identity, `MemLp` equivalence with `Memℓp`, and
   real integral and norm identities for $q > 0$.
2. **$L^q$ contraction for $Iu$**: `‖Iu‖_{L^q} ≤ ‖Pu‖_{L^q}` and integral bound for $q \ge 1$,
   together with specialization to $q = p^*$ for $u \in D^{1,p}(\mathbb{Z}^N)$.
3. **$L^p$ gradient bound for $\nabla Iu$**: for $N \ge 1$ and $p \ge 2$,
   $\int_{\mathbb{R}^N} |\nabla Iu|^p \le N^{p/2 - 1} \sum_{\{x,y\}} |u(y) - u(x)|^p$, plus
   specialization to $u \in D^{1,p}(\mathbb{Z}^N)$.
4. **Difference estimates for $Iu - Pu$**: pointwise $L^\infty$ bound $|Iu - Pu| \le N$ when
   $|\nabla_{xy} u| \le 1$, and the $L^p$ difference estimate
   $\int_{\mathbb{R}^N} |Iu - Pu|^p \le \frac{N^{p-1}}{2} \sum_{\{x,y\}} |u(y) - u(x)|^p$
   for $p \ge 1$.

## Main declarations

- `Papers.arxiv_2609_18142.eLpNorm_piecewiseConstExt`,
  `Papers.arxiv_2609_18142.memLp_piecewiseConstExt_iff`,
  `Papers.arxiv_2609_18142.integral_abs_piecewiseConstExt_rpow`,
  `Papers.arxiv_2609_18142.eLpNorm_toReal_piecewiseConstExt`.
- `Papers.arxiv_2609_18142.eLpNorm_q1Interpolant_le`,
  `Papers.arxiv_2609_18142.memLp_q1Interpolant`,
  `Papers.arxiv_2609_18142.integral_abs_q1Interpolant_rpow_le`.
- `Papers.arxiv_2609_18142.memLp_q1GradVec`,
  `Papers.arxiv_2609_18142.integral_norm_q1GradVec_rpow_le`,
  `Papers.arxiv_2609_18142.memLp_q1GradVec_of_latticeD1p`,
  `Papers.arxiv_2609_18142.integral_norm_q1GradVec_rpow_le_of_latticeD1p`.
- `Papers.arxiv_2609_18142.memLp_q1Interpolant_sobolevConjugate_of_latticeD1p`,
  `Papers.arxiv_2609_18142.integral_abs_q1Interpolant_sobolevConjugate_le_of_latticeD1p`.
- `Papers.arxiv_2609_18142.abs_q1Interpolant_sub_piecewiseConstExt_le`,
  `Papers.arxiv_2609_18142.memLp_q1Interpolant_sub_piecewiseConstExt`,
  `Papers.arxiv_2609_18142.integral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le`, and
  `integral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le_of_latticeD1p`.

## Source correspondence

Formalizes the gradient and $L^{p^*}$ estimates of `\label{lem:Q1-gradient-estimate}`, together
with the $Pu$ isometry and $Iu - Pu$ difference estimates used in
`\label{lem:interpolant-norm-asymptotics}`, in Section 4.2 of
`Sharp_Born-Infeld_Sobolev_Inequality_and_Extremal_Functions_on_the_Lattice_Graph_ZN.tex`
(`arXiv:2609.18142`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18142

open DiscreteSobolev Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal

/-! ### $L^q$ isometry of $Pu$, $L^q$ bound for $Iu$, gradient $L^p$, and $Iu - Pu$ bounds -/

section LpEstimates

private lemma ennreal_tsum_finsetSum {α β : Type*} (s : Finset β) (f : α → β → ℝ≥0∞) :
    ∑' a : α, ∑ b ∈ s, f a b = ∑ b ∈ s, ∑' a : α, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    rw [tsum_add, ih]

private lemma lintegral_eq_tsum_setLIntegral_unitCubeIco {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) :
    ∫⁻ ξ, f ξ = ∑' x : Fin N → ℤ, ∫⁻ θ in unitCubeIco N, f (zLatticeVec x + θ) := by
  rw [(isAddFundamentalDomain_unitCubeIco N).lintegral_eq_tsum'' f]
  exact (Equiv.tsum_eq (zLatticeEquiv N) fun g : zLattice N ↦
    ∫⁻ θ in unitCubeIco N, f (g +ᵥ θ)).symm

private lemma lintegral_eq_tsum_setLIntegral_unitCube {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → ℝ≥0∞) :
    ∫⁻ ξ, f ξ = ∑' x : Fin N → ℤ, ∫⁻ θ in unitCube N, f (zLatticeVec x + θ) := by
  rw [lintegral_eq_tsum_setLIntegral_unitCubeIco f]
  congr 1; ext x
  rw [MeasureTheory.volume_restrict_unitCubeIco_eq N]

private lemma memLp_and_integral_rpow_le_of_lintegral_le {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin N) → E} (hf : AEStronglyMeasurable f volume)
    (hle : ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ p) ≤ ENNReal.ofReal R) :
    MemLp f (ENNReal.ofReal p) volume ∧ ∫ ξ, ‖f ξ‖ ^ p ≤ R := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hconv : ∫⁻ ξ, ‖f ξ‖ₑ ^ (ENNReal.ofReal p).toReal =
      ∫⁻ ξ, ENNReal.ofReal (‖f ξ‖ ^ p) := by
    refine lintegral_congr fun ξ ↦ ?_
    rw [ENNReal.toReal_ofReal hp.le, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hlt : ∫⁻ ξ, ‖f ξ‖ₑ ^ (ENNReal.ofReal p).toReal < ⊤ :=
    lt_of_le_of_lt (hconv ▸ hle) ENNReal.ofReal_lt_top
  have hmem : MemLp f (ENNReal.ofReal p) volume := by
    change eLpNorm f (ENNReal.ofReal p) volume < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
  have hint : ∫ ξ, ‖f ξ‖ ^ p ≤ R := by
    have hnonneg : 0 ≤ᵐ[volume] fun ξ ↦ ‖f ξ‖ ^ p :=
      Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hae : AEMeasurable (fun ξ ↦ ‖f ξ‖ ^ p) volume :=
      (hf.norm.aemeasurable).pow_const p
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg hae.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hR hle
  exact ⟨hmem, hint⟩

private lemma abs_sum_rpow_le_of_convex {ι : Type*} (s : Finset ι)
    {w : ι → ℝ} (a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    {p : ℝ} (hp : 1 ≤ p) :
    |∑ i ∈ s, w i * a i| ^ p ≤ ∑ i ∈ s, w i * |a i| ^ p := by
  have h1 : |∑ i ∈ s, w i * a i| ≤ ∑ i ∈ s, w i * |a i| := by
    calc |∑ i ∈ s, w i * a i|
        ≤ ∑ i ∈ s, |w i * a i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, w i * |a i| := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw i hi)]
  have h2 : |∑ i ∈ s, w i * a i| ^ p ≤ (∑ i ∈ s, w i * |a i|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
  have h3 := (convexOn_rpow hp).map_sum_le hw hsum (fun i _ ↦ abs_nonneg (a i))
  simpa [smul_eq_mul] using h2.trans h3

private lemma sum_rpow_le_card_rpow_sub_one_mul_sum {ι : Type*} [Fintype ι]
    (hcard : 0 < Fintype.card ι) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i : ι, a i) ^ r ≤ (Fintype.card ι : ℝ) ^ (r - 1) * ∑ i : ι, a i ^ r := by
  have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hcard
  have hw : ∀ i ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hc_pos.le
  have hsum : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    simp [hc_pos.ne']
  have hj := (convexOn_rpow hr).map_sum_le hw hsum (fun i _ ↦ ha i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (Finset.sum_nonneg fun i _ ↦ ha i)] at hj
  have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hc_pos.le r)
  have hL : (Fintype.card ι : ℝ) ^ r * ((Fintype.card ι : ℝ)⁻¹ ^ r * (∑ i : ι, a i) ^ r) =
      (∑ i : ι, a i) ^ r := by
    rw [← mul_assoc, ← Real.mul_rpow hc_pos.le (inv_nonneg.mpr hc_pos.le),
      mul_inv_cancel₀ hc_pos.ne', Real.one_rpow, one_mul]
  have hR : (Fintype.card ι : ℝ) ^ r * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, a i ^ r) =
      (Fintype.card ι : ℝ) ^ (r - 1) * ∑ i : ι, a i ^ r := by
    rw [← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hc_pos, sub_eq_add_neg]
  rwa [hL, hR] at hmul

private lemma lintegral_abs_piecewiseConstExt_rpow {N : ℕ} (q : ℝ)
    (u : (Fin N → ℤ) → ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (|piecewiseConstExt u ξ| ^ q) =
      ∑' x : Fin N → ℤ, ENNReal.ofReal (|u x| ^ q) := by
  rw [lintegral_eq_tsum_setLIntegral_unitCubeIco]
  congr 1; ext x
  have hcongr : ∫⁻ θ in unitCubeIco N,
      ENNReal.ofReal (|piecewiseConstExt u (zLatticeVec x + θ)| ^ q) =
      ∫⁻ _θ in unitCubeIco N, ENNReal.ofReal (|u x| ^ q) :=
    setLIntegral_congr_fun (measurableSet_unitCubeIco N) fun θ hθ ↦ by
      rw [piecewiseConstExt_zLatticeVec_add u x hθ]
  rw [hcongr, setLIntegral_const, volume_unitCubeIco, mul_one]

/-- Exact `eLpNorm` formula for `piecewiseConstExt u` for any `q > 0`. -/
theorem eLpNorm_piecewiseConstExt {N : ℕ} {q : ℝ} (hq : 0 < q) (u : (Fin N → ℤ) → ℝ) :
    eLpNorm (piecewiseConstExt u) (ENNReal.ofReal q) volume =
      (∑' x : Fin N → ℤ, ENNReal.ofReal (|u x| ^ q)) ^ (1 / q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := by simp [hq]
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop
    (measurable_piecewiseConstExt u).aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  congr 1
  have hconv : ∫⁻ ξ, ‖piecewiseConstExt u ξ‖ₑ ^ q =
      ∫⁻ ξ, ENNReal.ofReal (|piecewiseConstExt u ξ| ^ q) := by
    refine lintegral_congr fun ξ ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [hconv, lintegral_abs_piecewiseConstExt_rpow q u]

/-- `piecewiseConstExt u` lies in `L^q(ℝ^N)` if and only if `u ∈ ℓ^q(ℤ^N)` (`q > 0`). -/
theorem memLp_piecewiseConstExt_iff {N : ℕ} {q : ℝ} (hq : 0 < q) (u : (Fin N → ℤ) → ℝ) :
    MemLp (piecewiseConstExt u) (ENNReal.ofReal q) volume ↔
      Memℓp u (ENNReal.ofReal q) := by
  rw [DiscreteSobolev.memℓp_iff_summable_rpow hq]
  constructor
  · intro hmem
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_piecewiseConstExt hq u] at hlt
    have htsum_lt : ∑' x : Fin N → ℤ, ENNReal.ofReal (|u x| ^ q) < ⊤ := by
      by_contra htop
      rw [not_lt_top_iff.mp htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
      exact lt_irrefl ⊤ hlt
    have hto := ENNReal.summable_toReal htsum_lt.ne
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _)] using hto
  · intro hsum
    change eLpNorm (piecewiseConstExt u) (ENNReal.ofReal q) volume < ∞
    rw [eLpNorm_piecewiseConstExt hq u]
    have htsum_lt : ∑' x : Fin N → ℤ, ENNReal.ofReal (|u x| ^ q) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) htsum_lt.ne

/-- `L^q` isometry for the piecewise constant extension: `∫ |Pu|^q = ∑' x, |u x|^q`. -/
theorem integral_abs_piecewiseConstExt_rpow {N : ℕ} {q : ℝ} (hq : 0 < q)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal q)) :
    ∫ ξ, |piecewiseConstExt u ξ| ^ q = ∑' x : Fin N → ℤ, |u x| ^ q := by
  have hsum := (DiscreteSobolev.memℓp_iff_summable_rpow hq u).mp hu
  have hnonneg : 0 ≤ᵐ[volume] fun ξ ↦ |piecewiseConstExt u ξ| ^ q :=
    Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hmeas : AEStronglyMeasurable (fun ξ ↦ |piecewiseConstExt u ξ| ^ q) volume :=
    ((measurable_piecewiseConstExt u).norm.pow_const q).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas, lintegral_abs_piecewiseConstExt_rpow q u,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

/-- Real-valued `L^q` norm identity for `piecewiseConstExt u`. -/
theorem eLpNorm_toReal_piecewiseConstExt {N : ℕ} {q : ℝ} (hq : 0 < q)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal q)) :
    (eLpNorm (piecewiseConstExt u) (ENNReal.ofReal q) volume).toReal =
      (∑' x : Fin N → ℤ, |u x| ^ q) ^ (1 / q) := by
  have hsum := (DiscreteSobolev.memℓp_iff_summable_rpow hq u).mp hu
  have hnn : 0 ≤ ∑' x : Fin N → ℤ, |u x| ^ q :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [eLpNorm_piecewiseConstExt hq u,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum,
    ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)]

private lemma measurable_q1Weight_real {N : ℕ} (ν : Fin N → Fin 2) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin N) ↦ q1Weight ν (fun j ↦ θ j)) := by
  simp_rw [q1Weight_apply]
  refine Finset.measurable_prod _ fun j _ ↦ ?_
  split_ifs
  · exact measurable_const.sub (EuclideanSpace.proj j).continuous.measurable
  · exact (EuclideanSpace.proj j).continuous.measurable

private lemma continuous_q1Weight_real {N : ℕ} (ν : Fin N → Fin 2) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin N) ↦ q1Weight ν (fun j ↦ θ j)) := by
  simp_rw [q1Weight_apply]
  refine continuous_finsetProd Finset.univ fun j _ ↦ ?_
  split_ifs
  · exact continuous_const.sub (EuclideanSpace.proj j).continuous
  · exact (EuclideanSpace.proj j).continuous

private lemma setLIntegral_unitCube_q1Weight {N : ℕ} (ν : Fin N → Fin 2) :
    ∫⁻ θ in unitCube N, ENNReal.ofReal (q1Weight ν (fun j ↦ θ j)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((continuous_q1Weight_real ν).continuousOn.integrableOn_compact (isCompact_unitCube N))
    ((ae_restrict_iff' (measurableSet_unitCube N)).mpr
      (Filter.Eventually.of_forall fun θ hθ ↦ q1Weight_nonneg ν hθ)),
    setIntegral_unitCube_q1Weight ν]

private lemma setLIntegral_unitCube_sum_q1Weight_mul {N : ℕ} (c : (Fin N → Fin 2) → ℝ≥0∞) :
    ∫⁻ θ in unitCube N,
        ∑ ν : Fin N → Fin 2, ENNReal.ofReal (q1Weight ν (fun j ↦ θ j)) * c ν =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ N) * ∑ ν : Fin N → Fin 2, c ν := by
  have hmeas : ∀ ν : Fin N → Fin 2,
      Measurable (fun θ : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (q1Weight ν (fun j ↦ θ j)) * c ν) := fun ν ↦
    (ENNReal.measurable_ofReal.comp (measurable_q1Weight_real ν)).mul_const (c ν)
  rw [lintegral_finsetSum Finset.univ fun ν _ ↦ hmeas ν]
  have hterm : ∀ ν : Fin N → Fin 2,
      ∫⁻ θ in unitCube N, ENNReal.ofReal (q1Weight ν (fun j ↦ θ j)) * c ν =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ N) * c ν := fun ν ↦ by
    have hm : Measurable (fun θ : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (q1Weight ν (fun j ↦ θ j))) :=
      ENNReal.measurable_ofReal.comp (measurable_q1Weight_real ν)
    rw [lintegral_mul_const (c ν) hm, setLIntegral_unitCube_q1Weight ν]
  simp_rw [hterm, ← Finset.mul_sum]

private lemma cell_lintegral_abs_q1Interpolant_rpow_le {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    ∫⁻ θ in unitCube N, ENNReal.ofReal (|q1Interpolant u (zLatticeVec x + θ)| ^ q) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ N) *
        ∑ ν : Fin N → Fin 2, ENNReal.ofReal (|u (x + fun j ↦ ((ν j : ℕ) : ℤ))| ^ q) := by
  have hpt : ∀ θ ∈ unitCube N,
      ENNReal.ofReal (|q1Interpolant u (zLatticeVec x + θ)| ^ q) ≤
        ∑ ν : Fin N → Fin 2,
          ENNReal.ofReal (q1Weight ν (fun j ↦ θ j)) *
            ENNReal.ofReal (|u (x + fun j ↦ ((ν j : ℕ) : ℤ))| ^ q) := by
    intro θ hθ
    rw [q1Interpolant_zLatticeVec_add_of_mem_unitCube u x hθ]
    have hj := abs_sum_rpow_le_of_convex Finset.univ
      (fun ν : Fin N → Fin 2 ↦ u (x + fun j ↦ ((ν j : ℕ) : ℤ)))
      (fun ν _ ↦ q1Weight_nonneg ν hθ) (sum_q1Weight (fun j ↦ θ j)) hq
    refine (ENNReal.ofReal_le_ofReal hj).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun ν _ ↦
      mul_nonneg (q1Weight_nonneg ν hθ) (Real.rpow_nonneg (abs_nonneg _) _)]
    refine le_of_eq (Finset.sum_congr rfl fun ν _ ↦ ?_)
    rw [ENNReal.ofReal_mul (q1Weight_nonneg ν hθ)]
  refine (setLIntegral_mono' (measurableSet_unitCube N) hpt).trans_eq ?_
  exact setLIntegral_unitCube_sum_q1Weight_mul
    (fun ν ↦ ENNReal.ofReal (|u (x + fun j ↦ ((ν j : ℕ) : ℤ))| ^ q))

private lemma lintegral_abs_q1Interpolant_rpow_le {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (u : (Fin N → ℤ) → ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (|q1Interpolant u ξ| ^ q) ≤
      ∑' x : Fin N → ℤ, ENNReal.ofReal (|u x| ^ q) := by
  rw [lintegral_eq_tsum_setLIntegral_unitCube]
  calc ∑' x : Fin N → ℤ,
        ∫⁻ θ in unitCube N, ENNReal.ofReal (|q1Interpolant u (zLatticeVec x + θ)| ^ q)
      ≤ ∑' x : Fin N → ℤ, ENNReal.ofReal ((1 / 2 : ℝ) ^ N) *
          ∑ ν : Fin N → Fin 2, ENNReal.ofReal (|u (x + fun j ↦ ((ν j : ℕ) : ℤ))| ^ q) :=
        tsum_le_tsum (cell_lintegral_abs_q1Interpolant_rpow_le hq u)
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ N) *
          ∑ ν : Fin N → Fin 2, ∑' x : Fin N → ℤ,
            ENNReal.ofReal (|u (x + fun j ↦ ((ν j : ℕ) : ℤ))| ^ q) := by
        rw [ENNReal.tsum_mul_left, ennreal_tsum_finsetSum]
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ N) *
          ∑ _ν : Fin N → Fin 2, ∑' x : Fin N → ℤ, ENNReal.ofReal (|u x| ^ q) := by
        congr 1
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        exact Equiv.tsum_eq (Equiv.addRight (fun j ↦ ((ν j : ℕ) : ℤ)))
          (fun y ↦ ENNReal.ofReal (|u y| ^ q))
    _ = (ENNReal.ofReal ((1 / 2 : ℝ) ^ N) * ENNReal.ofReal ((2 : ℝ) ^ N)) *
          ∑' x : Fin N → ℤ, ENNReal.ofReal (|u x| ^ q) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        congr 2
        rw [ENNReal.ofReal_pow zero_le_two]
        simp
    _ = ∑' x : Fin N → ℤ, ENNReal.ofReal (|u x| ^ q) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        norm_num

/-- `L^q` contraction of the `Q₁` interpolant: `‖Iu‖_{L^q} ≤ ‖Pu‖_{L^q}` (`1 ≤ q`). -/
theorem eLpNorm_q1Interpolant_le {N : ℕ} {q : ℝ} (hq : 1 ≤ q) (u : (Fin N → ℤ) → ℝ) :
    eLpNorm (q1Interpolant u) (ENNReal.ofReal q) volume ≤
      eLpNorm (piecewiseConstExt u) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hqne0 : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqne0 hqtop
      (continuous_q1Interpolant u).aestronglyMeasurable,
    eLpNorm_piecewiseConstExt hq0 u, ENNReal.toReal_ofReal hq0.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hconv : ∫⁻ ξ, ‖q1Interpolant u ξ‖ₑ ^ q =
      ∫⁻ ξ, ENNReal.ofReal (|q1Interpolant u ξ| ^ q) := by
    refine lintegral_congr fun ξ ↦ ?_
    rw [← ofReal_norm, Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
  rw [hconv]
  exact lintegral_abs_q1Interpolant_rpow_le hq u

/-- For `1 ≤ q` and `u ∈ ℓ^q(ℤ^N)`, the `Q₁` interpolant `Iu` lies in `L^q(ℝ^N)`. -/
theorem memLp_q1Interpolant {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal q)) :
    MemLp (q1Interpolant u) (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  have hPu := (memLp_piecewiseConstExt_iff hq0 u).mpr hu
  exact lt_of_le_of_lt (eLpNorm_q1Interpolant_le hq u) hPu.eLpNorm_lt_top

/-- `L^q` integral bound `∫ |Iu|^q ≤ ∑' x, |u x|^q` for `1 ≤ q` and `u ∈ ℓ^q(ℤ^N)`. -/
theorem integral_abs_q1Interpolant_rpow_le {N : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {u : (Fin N → ℤ) → ℝ} (hu : Memℓp u (ENNReal.ofReal q)) :
    ∫ ξ, |q1Interpolant u ξ| ^ q ≤ ∑' x : Fin N → ℤ, |u x| ^ q := by
  have hq0 : 0 < q := by linarith
  have hsum := (DiscreteSobolev.memℓp_iff_summable_rpow hq0 u).mp hu
  have hR_nonneg : 0 ≤ ∑' x : Fin N → ℤ, |u x| ^ q :=
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hle : ∫⁻ ξ, ENNReal.ofReal (‖q1Interpolant u ξ‖ ^ q) ≤
      ENNReal.ofReal (∑' x : Fin N → ℤ, |u x| ^ q) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum]
    simpa [Real.norm_eq_abs] using lintegral_abs_q1Interpolant_rpow_le hq u
  simpa [Real.norm_eq_abs] using
    (memLp_and_integral_rpow_le_of_lintegral_le hq0 hR_nonneg
      (continuous_q1Interpolant u).aestronglyMeasurable hle).2

private lemma measurable_q1WeightFace_real {N : ℕ} (i : Fin N) (μ : Fin N → Fin 2) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin N) ↦ q1WeightFace i μ (fun j ↦ θ j)) := by
  simp_rw [q1WeightFace_apply]
  refine Finset.measurable_prod _ fun j _ ↦ ?_
  split_ifs
  · exact measurable_const.sub (EuclideanSpace.proj j).continuous.measurable
  · exact (EuclideanSpace.proj j).continuous.measurable

private lemma continuous_q1WeightFace_real {N : ℕ} (i : Fin N) (μ : Fin N → Fin 2) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin N) ↦ q1WeightFace i μ (fun j ↦ θ j)) := by
  simp_rw [q1WeightFace_apply]
  refine continuous_finsetProd (Finset.univ.erase i) fun j _ ↦ ?_
  split_ifs
  · exact continuous_const.sub (EuclideanSpace.proj j).continuous
  · exact (EuclideanSpace.proj j).continuous

private lemma setLIntegral_unitCube_q1WeightFace {N : ℕ} (i : Fin N) (μ : Fin N → Fin 2) :
    ∫⁻ θ in unitCube N, ENNReal.ofReal (q1WeightFace i μ (fun j ↦ θ j)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (N - 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((continuous_q1WeightFace_real i μ).continuousOn.integrableOn_compact (isCompact_unitCube N))
    ((ae_restrict_iff' (measurableSet_unitCube N)).mpr
      (Filter.Eventually.of_forall fun θ hθ ↦ q1WeightFace_nonneg i μ hθ)),
    setIntegral_unitCube_q1WeightFace i μ]

private lemma setLIntegral_unitCube_sum_q1WeightFace_mul {N : ℕ} (i : Fin N)
    (c : (Fin N → Fin 2) → ℝ≥0∞) :
    ∫⁻ θ in unitCube N,
        ∑ μ ∈ q1FaceSet N i, ENNReal.ofReal (q1WeightFace i μ (fun j ↦ θ j)) * c μ =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (N - 1)) * ∑ μ ∈ q1FaceSet N i, c μ := by
  have hmeas : ∀ μ ∈ q1FaceSet N i,
      Measurable (fun θ : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (q1WeightFace i μ (fun j ↦ θ j)) * c μ) := fun μ _ ↦
    (ENNReal.measurable_ofReal.comp (measurable_q1WeightFace_real i μ)).mul_const (c μ)
  rw [lintegral_finsetSum (q1FaceSet N i) hmeas]
  have hterm : ∀ μ ∈ q1FaceSet N i,
      ∫⁻ θ in unitCube N, ENNReal.ofReal (q1WeightFace i μ (fun j ↦ θ j)) * c μ =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (N - 1)) * c μ := fun μ _ ↦ by
    have hm : Measurable (fun θ : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (q1WeightFace i μ (fun j ↦ θ j))) :=
      ENNReal.measurable_ofReal.comp (measurable_q1WeightFace_real i μ)
    rw [lintegral_mul_const (c μ) hm, setLIntegral_unitCube_q1WeightFace i μ]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

private def fwdDiff {N : ℕ} (u : (Fin N → ℤ) → ℝ) (i : Fin N) (x : Fin N → ℤ) : ℝ :=
  u (x + Pi.single i (1 : ℤ)) - u x

private lemma fwdDiff_apply {N : ℕ} (u : (Fin N → ℤ) → ℝ) (i : Fin N) (x : Fin N → ℤ) :
    fwdDiff u i x = u (x + Pi.single i (1 : ℤ)) - u x :=
  rfl

private lemma cell_lintegral_abs_q1GradVec_coord_rpow_le {N : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (u : (Fin N → ℤ) → ℝ) (i : Fin N) (x : Fin N → ℤ) :
    ∫⁻ θ in unitCubeIco N, ENNReal.ofReal (|q1GradVec u (zLatticeVec x + θ) i| ^ p) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (N - 1)) *
        ∑ μ ∈ q1FaceSet N i,
          ENNReal.ofReal (|fwdDiff u i (x + fun j ↦ ((μ j : ℕ) : ℤ))| ^ p) := by
  have hpt : ∀ θ ∈ unitCubeIco N,
      ENNReal.ofReal (|q1GradVec u (zLatticeVec x + θ) i| ^ p) ≤
        ∑ μ ∈ q1FaceSet N i,
          ENNReal.ofReal (q1WeightFace i μ (fun j ↦ θ j)) *
            ENNReal.ofReal (|fwdDiff u i (x + fun j ↦ ((μ j : ℕ) : ℤ))| ^ p) := by
    intro θ hθ
    have hθc : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ Set.Ico_subset_Icc_self (hθ j)
    have hfl := latticeFloor_zLatticeVec_add x hθ
    have hfr : latticeFract (zLatticeVec x + θ) = fun j ↦ θ j :=
      funext (latticeFract_zLatticeVec_add x hθ)
    have hgrad : q1GradVec u (zLatticeVec x + θ) i =
        ∑ μ ∈ q1FaceSet N i, q1WeightFace i μ (fun j ↦ θ j) *
          fwdDiff u i (x + fun j ↦ ((μ j : ℕ) : ℤ)) := by
      rw [q1GradVec_apply, hfl, hfr]
      rfl
    rw [hgrad]
    have hj := abs_sum_rpow_le_of_convex (q1FaceSet N i)
      (fun μ : Fin N → Fin 2 ↦ fwdDiff u i (x + fun j ↦ ((μ j : ℕ) : ℤ)))
      (fun μ _ ↦ q1WeightFace_nonneg i μ hθc) (sum_q1WeightFace i (fun j ↦ θ j)) hp
    refine (ENNReal.ofReal_le_ofReal hj).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun μ _ ↦
      mul_nonneg (q1WeightFace_nonneg i μ hθc) (Real.rpow_nonneg (abs_nonneg _) _)]
    refine le_of_eq (Finset.sum_congr rfl fun μ _ ↦ ?_)
    rw [ENNReal.ofReal_mul (q1WeightFace_nonneg i μ hθc)]
  refine (setLIntegral_mono' (measurableSet_unitCubeIco N) hpt).trans_eq ?_
  rw [MeasureTheory.volume_restrict_unitCubeIco_eq N]
  exact setLIntegral_unitCube_sum_q1WeightFace_mul i (fun μ ↦
    ENNReal.ofReal (|fwdDiff u i (x + fun j ↦ ((μ j : ℕ) : ℤ))| ^ p))

private lemma lintegral_abs_q1GradVec_coord_rpow_le {N : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (u : (Fin N → ℤ) → ℝ) (i : Fin N) :
    ∫⁻ ξ, ENNReal.ofReal (|q1GradVec u ξ i| ^ p) ≤
      ∑' x : Fin N → ℤ, ENNReal.ofReal (|fwdDiff u i x| ^ p) := by
  rw [lintegral_eq_tsum_setLIntegral_unitCubeIco]
  calc ∑' x : Fin N → ℤ,
        ∫⁻ θ in unitCubeIco N, ENNReal.ofReal (|q1GradVec u (zLatticeVec x + θ) i| ^ p)
      ≤ ∑' x : Fin N → ℤ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (N - 1)) *
          ∑ μ ∈ q1FaceSet N i,
            ENNReal.ofReal (|fwdDiff u i (x + fun j ↦ ((μ j : ℕ) : ℤ))| ^ p) :=
        tsum_le_tsum (cell_lintegral_abs_q1GradVec_coord_rpow_le hp u i)
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (N - 1)) *
          ∑ μ ∈ q1FaceSet N i, ∑' x : Fin N → ℤ,
            ENNReal.ofReal (|fwdDiff u i (x + fun j ↦ ((μ j : ℕ) : ℤ))| ^ p) := by
        rw [ENNReal.tsum_mul_left, ennreal_tsum_finsetSum]
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (N - 1)) *
          ∑ _μ ∈ q1FaceSet N i, ∑' x : Fin N → ℤ, ENNReal.ofReal (|fwdDiff u i x| ^ p) := by
        congr 1
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        exact Equiv.tsum_eq (Equiv.addRight (fun j ↦ ((μ j : ℕ) : ℤ)))
          (fun y ↦ ENNReal.ofReal (|fwdDiff u i y| ^ p))
    _ = (ENNReal.ofReal ((1 / 2 : ℝ) ^ (N - 1)) * ENNReal.ofReal ((2 : ℝ) ^ (N - 1))) *
          ∑' x : Fin N → ℤ, ENNReal.ofReal (|fwdDiff u i x| ^ p) := by
        rw [Finset.sum_const, card_q1FaceSet i, nsmul_eq_mul, ← mul_assoc]
        congr 2
        rw [ENNReal.ofReal_pow zero_le_two]
        simp
    _ = ∑' x : Fin N → ℤ, ENNReal.ofReal (|fwdDiff u i x| ^ p) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        norm_num

private lemma tsum_fwd_kernel_eq_latticeEdgeEnergySum {N : ℕ}
    {f : (Fin N → ℤ) → (Fin N → ℤ) → ℝ}
    (hf0 : ∀ x y, 0 ≤ f x y) (hfsym : ∀ x y, f x y = f y x)
    (henergy : Summable fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x, f x y) :
    (∀ i : Fin N, Summable fun x : Fin N → ℤ ↦ f x (x + Pi.single i (1 : ℤ))) ∧
    DiscreteSobolev.latticeEdgeEnergySum N f =
      ∑ i : Fin N, ∑' x : Fin N → ℤ, f x (x + Pi.single i (1 : ℤ)) := by
  let g : Fin N → (Fin N → ℤ) → ℝ := fun i x ↦ f x (x + Pi.single i (1 : ℤ))
  have hfwd_sum : Summable (fun q : (Fin N → ℤ) × Fin N ↦ g q.2 q.1) :=
    (DiscreteSobolev.summable_latticeEdgeEnergy_iff_fwd hf0 hfsym).mp henergy
  have hsum_i : ∀ k : Fin N, Summable (g k) :=
    fun k ↦ hfwd_sum.comp_injective (i := fun x : Fin N → ℤ ↦ (x, k))
      fun _ _ h ↦ congrArg Prod.fst h
  refine ⟨hsum_i, ?_⟩
  rw [DiscreteSobolev.latticeEdgeEnergySum_eq_tsum_fwd hf0 hfsym]
  have hswap : (∑' q : (Fin N → ℤ) × Fin N, g q.2 q.1) =
      ∑' q : Fin N × (Fin N → ℤ), g q.1 q.2 :=
    ((Equiv.prodComm (Fin N) (Fin N → ℤ)).tsum_eq (fun q : (Fin N → ℤ) × Fin N ↦ g q.2 q.1)).symm
  have hprod_sum : Summable (fun q : Fin N × (Fin N → ℤ) ↦ g q.1 q.2) :=
    (Equiv.prodComm (Fin N) (Fin N → ℤ)).summable_iff.mpr hfwd_sum
  change (∑' q : (Fin N → ℤ) × Fin N, g q.2 q.1) = ∑ i : Fin N, ∑' x : Fin N → ℤ, g i x
  rw [hswap, hprod_sum.tsum_prod' hsum_i, tsum_fintype]

private lemma sum_tsum_fwdDiff_ofReal_eq_latticeEdgeEnergySum {N : ℕ} {p : ℝ}
    {u : (Fin N → ℤ) → ℝ}
    (henergy : Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) :
    ∑ i : Fin N, ∑' x : Fin N → ℤ, ENNReal.ofReal (|fwdDiff u i x| ^ p) =
      ENNReal.ofReal (DiscreteSobolev.latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)) := by
  have hf0 : ∀ x y : Fin N → ℤ, 0 ≤ |u y - u x| ^ p :=
    fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hfsym : ∀ x y : Fin N → ℤ, |u y - u x| ^ p = |u x - u y| ^ p :=
    fun _ _ ↦ by rw [abs_sub_comm]
  obtain ⟨hsum_i, htsum_eq⟩ := tsum_fwd_kernel_eq_latticeEdgeEnergySum hf0 hfsym henergy
  rw [htsum_eq, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    tsum_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsi : Summable (fun x : Fin N → ℤ ↦ |fwdDiff u i x| ^ p) := hsum_i i
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsi]
  rfl

private lemma euclidean_norm_rpow_le_sum_coord_rpow {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 ≤ p)
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ^ p ≤ (N : ℝ) ^ (p / 2 - 1) * ∑ i : Fin N, |v i| ^ p := by
  have hp2 : 1 ≤ p / 2 := by linarith
  have hnorm : ‖v‖ ^ p = (∑ i : Fin N, |v i| ^ 2) ^ (p / 2) := by
    have hsq : ‖v‖ = √(∑ i : Fin N, |v i| ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      simp_rw [Real.norm_eq_abs]
    rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    congr 1; ring
  rw [hnorm]
  have hsum := sum_rpow_le_card_rpow_sub_one_mul_sum (ι := Fin N)
    (by rw [Fintype.card_fin]; omega) (a := fun i ↦ |v i| ^ 2) (fun _ ↦ sq_nonneg _) hp2
  simp only [Fintype.card_fin] at hsum
  refine hsum.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; push_cast; ring

private lemma lintegral_norm_q1GradVec_rpow_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 ≤ p)
    {u : (Fin N → ℤ) → ℝ}
    (henergy : Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) :
    ∫⁻ ξ, ENNReal.ofReal (‖q1GradVec u ξ‖ ^ p) ≤
      ENNReal.ofReal ((N : ℝ) ^ (p / 2 - 1) *
        DiscreteSobolev.latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)) := by
  have hp1 : 1 ≤ p := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin N),
      ENNReal.ofReal (‖q1GradVec u ξ‖ ^ p) ≤
        ENNReal.ofReal ((N : ℝ) ^ (p / 2 - 1)) *
          ∑ i : Fin N, ENNReal.ofReal (|q1GradVec u ξ i| ^ p) := fun ξ ↦ by
    refine (ENNReal.ofReal_le_ofReal
      (euclidean_norm_rpow_le_sum_coord_rpow hN hp (q1GradVec u ξ))).trans ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
  have hmeas_coord : ∀ i : Fin N,
      Measurable (fun ξ : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (|q1GradVec u ξ i| ^ p)) := fun i ↦
    ENNReal.measurable_ofReal.comp
      (((EuclideanSpace.proj i).continuous.measurable.comp
        (measurable_q1GradVec u)).norm.pow_const p)
  calc ∫⁻ ξ, ENNReal.ofReal (‖q1GradVec u ξ‖ ^ p)
      ≤ ∫⁻ ξ, ENNReal.ofReal ((N : ℝ) ^ (p / 2 - 1)) *
          ∑ i : Fin N, ENNReal.ofReal (|q1GradVec u ξ i| ^ p) := lintegral_mono hpt
    _ = ENNReal.ofReal ((N : ℝ) ^ (p / 2 - 1)) *
          ∑ i : Fin N, ∫⁻ ξ, ENNReal.ofReal (|q1GradVec u ξ i| ^ p) := by
        rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ ↦ hmeas_coord i),
          lintegral_finsetSum Finset.univ fun i _ ↦ hmeas_coord i]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (p / 2 - 1)) *
          ∑ i : Fin N, ∑' x : Fin N → ℤ, ENNReal.ofReal (|fwdDiff u i x| ^ p) :=
        mul_le_mul_right (Finset.sum_le_sum fun i _ ↦
          lintegral_abs_q1GradVec_coord_rpow_le hp1 u i) _
    _ = ENNReal.ofReal ((N : ℝ) ^ (p / 2 - 1) *
          DiscreteSobolev.latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)) := by
        rw [sum_tsum_fwdDiff_ofReal_eq_latticeEdgeEnergySum henergy,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _)]

/-- For `1 ≤ N`, `2 ≤ p`, and finite discrete `p`-energy, `q1GradVec u` lies in `L^p(ℝ^N)`. -/
theorem memLp_q1GradVec {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 ≤ p)
    {u : (Fin N → ℤ) → ℝ}
    (henergy : Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) :
    MemLp (q1GradVec u) (ENNReal.ofReal p) volume :=
  (memLp_and_integral_rpow_le_of_lintegral_le (by linarith)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      (DiscreteSobolev.latticeEdgeEnergySum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _))
    (measurable_q1GradVec u).aestronglyMeasurable
    (lintegral_norm_q1GradVec_rpow_le hN hp henergy)).1

/-- `L^p` gradient estimate for `q1Interpolant u` (`1 ≤ N`, `2 ≤ p`):
`∫ ‖∇Iu‖^p ≤ N^(p/2 - 1) * latticeEdgeEnergySum N (|∇_{xy} u|^p)`. -/
theorem integral_norm_q1GradVec_rpow_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 2 ≤ p)
    {u : (Fin N → ℤ) → ℝ}
    (henergy : Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) :
    ∫ ξ : EuclideanSpace ℝ (Fin N), ‖q1GradVec u ξ‖ ^ p ≤
      (N : ℝ) ^ (p / 2 - 1) *
        DiscreteSobolev.latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p) :=
  (memLp_and_integral_rpow_le_of_lintegral_le (by linarith)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      (DiscreteSobolev.latticeEdgeEnergySum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _))
    (measurable_q1GradVec u).aestronglyMeasurable
    (lintegral_norm_q1GradVec_rpow_le hN hp henergy)).2

private lemma summable_edgeEnergy_toFun {N : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p hp1) :
    (Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        |LatticeD1p.toFun hp1 hpN u y - LatticeD1p.toFun hp1 hpN u x| ^ p) ∧
    ‖u‖ ^ p = DiscreteSobolev.latticeEdgeEnergySum N
      (fun x y ↦ |LatticeD1p.toFun hp1 hpN u y - LatticeD1p.toFun hp1 hpN u x| ^ p) := by
  obtain ⟨hsum, hnorm⟩ := LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum u
  have heq_sum : (fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
      |LatticeD1p.edgeDiff u x y| ^ p) =
      fun x : Fin N → ℤ ↦ ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        |LatticeD1p.toFun hp1 hpN u y - LatticeD1p.toFun hp1 hpN u x| ^ p := by
    ext x
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hadj : (SimpleGraph.intLatticeGraph N).Adj x y := by
      rwa [← SimpleGraph.intLatticeGraph_neighborFinset, SimpleGraph.mem_neighborFinset] at hy
    rw [LatticeD1p.edgeDiff_eq_sub_toFun hp1 hpN u hadj]
  have heq_E : DiscreteSobolev.latticeEdgeEnergySum N (fun x y ↦ |LatticeD1p.edgeDiff u x y| ^ p) =
      DiscreteSobolev.latticeEdgeEnergySum N
        (fun x y ↦ |LatticeD1p.toFun hp1 hpN u y - LatticeD1p.toFun hp1 hpN u x| ^ p) :=
    DiscreteSobolev.latticeEdgeEnergySum_congr fun x y hxy ↦ by
      rw [LatticeD1p.edgeDiff_eq_sub_toFun hp1 hpN u hxy]
  exact ⟨heq_sum ▸ hsum, hnorm.trans heq_E⟩

/-- For `2 ≤ p < N` and `u ∈ D^{1,p}(ℤ^N)`, `q1GradVec (toFun u)` lies in `L^p(ℝ^N)`. -/
theorem memLp_q1GradVec_of_latticeD1p {N : ℕ} {p : ℝ} (hp2 : 2 ≤ p) (hpN : p < N)
    (u : LatticeD1p N p (by linarith)) :
    MemLp (q1GradVec (LatticeD1p.toFun (by linarith) hpN u)) (ENNReal.ofReal p) volume := by
  have hN : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  exact memLp_q1GradVec hN hp2 (summable_edgeEnergy_toFun (by linarith) hpN u).1

/-- For `2 ≤ p < N` and `u ∈ D^{1,p}(ℤ^N)`,
`∫ ‖∇Iu‖^p ≤ N^(p/2 - 1) * ‖u‖^p`. -/
theorem integral_norm_q1GradVec_rpow_le_of_latticeD1p {N : ℕ} {p : ℝ} (hp2 : 2 ≤ p)
    (hpN : p < N) (u : LatticeD1p N p (by linarith)) :
    ∫ ξ : EuclideanSpace ℝ (Fin N), ‖q1GradVec (LatticeD1p.toFun (by linarith) hpN u) ξ‖ ^ p ≤
      (N : ℝ) ^ (p / 2 - 1) * ‖u‖ ^ p := by
  have hN : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  obtain ⟨hsum, hnorm⟩ := summable_edgeEnergy_toFun (by linarith) hpN u
  rw [hnorm]
  exact integral_norm_q1GradVec_rpow_le hN hp2 hsum

/-- For `1 ≤ p < N` and `u ∈ D^{1,p}(ℤ^N)`, `Iu` lies in `L^{p^*}(ℝ^N)` where
`p^* = TauCeti.sobolevConjugate N p`. -/
theorem memLp_q1Interpolant_sobolevConjugate_of_latticeD1p {N : ℕ} {p : ℝ}
    (hp1 : 1 ≤ p) (hpN : p < N) (u : LatticeD1p N p hp1) :
    MemLp (q1Interpolant (LatticeD1p.toFun hp1 hpN u))
      (ENNReal.ofReal (TauCeti.sobolevConjugate N p)) volume := by
  have hq1 : 1 ≤ TauCeti.sobolevConjugate N p := by
    rw [TauCeti.sobolevConjugate_def, le_div_iff₀ (sub_pos.mpr hpN)]
    nlinarith
  exact memLp_q1Interpolant hq1 (LatticeD1p.memℓp_toFun hp1 hpN u)

/-- For `1 ≤ p < N` and `u ∈ D^{1,p}(ℤ^N)`,
`∫ |Iu|^{p^*} ≤ ‖u‖_{\ell^{p^*}}^{p^*}`. -/
theorem integral_abs_q1Interpolant_sobolevConjugate_le_of_latticeD1p {N : ℕ} {p : ℝ}
    (hp1 : 1 ≤ p) (hpN : p < N) (u : LatticeD1p N p hp1) :
    ∫ ξ : EuclideanSpace ℝ (Fin N),
        |q1Interpolant (LatticeD1p.toFun hp1 hpN u) ξ| ^ TauCeti.sobolevConjugate N p ≤
      ‖LatticeD1p.toLpStar hp1 hpN u‖ ^ TauCeti.sobolevConjugate N p := by
  have hq1 : 1 ≤ TauCeti.sobolevConjugate N p := by
    rw [TauCeti.sobolevConjugate_def, le_div_iff₀ (sub_pos.mpr hpN)]
    nlinarith
  rw [LatticeD1p.norm_toLpStar_rpow_eq_tsum hp1 hpN u]
  exact integral_abs_q1Interpolant_rpow_le hq1 (LatticeD1p.memℓp_toFun hp1 hpN u)

private def prefixCorner {N : ℕ} (ν : Fin N → Fin 2) (k : ℕ) : Fin N → ℤ :=
  fun j ↦ if (j : ℕ) < k then ((ν j : ℕ) : ℤ) else 0

private lemma prefixCorner_step {N : ℕ} (ν : Fin N → Fin 2) (k : Fin N) :
    prefixCorner ν (k.1 + 1) =
      if (ν k : ℕ) = 0 then prefixCorner ν k.1 else prefixCorner ν k.1 + Pi.single k (1 : ℤ) := by
  ext j
  by_cases hjk : j = k
  · subst hjk
    have hval : (ν j : ℕ) = 0 ∨ (ν j : ℕ) = 1 := by omega
    rcases hval with h0 | h1
    · simp [prefixCorner, h0]
    · simp [prefixCorner, h1]
  · have hlt : ((j : ℕ) < k.1 + 1) ↔ ((j : ℕ) < k.1) := by
      have hne : (j : ℕ) ≠ k.1 := fun h ↦ hjk (Fin.ext h)
      omega
    split_ifs <;> simp [prefixCorner, hlt, Pi.single_eq_of_ne hjk]

private lemma corner_sub_eq_sum_edges {N : ℕ} (u : (Fin N → ℤ) → ℝ)
    (x : Fin N → ℤ) (ν : Fin N → Fin 2) :
    u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x =
      ∑ k : Fin N, if (ν k : ℕ) = 0 then (0 : ℝ) else
        fwdDiff u k (x + prefixCorner ν k.1) := by
  have h0 : x + prefixCorner ν 0 = x := by ext j; simp [prefixCorner]
  have hN : x + prefixCorner ν N = x + fun j ↦ ((ν j : ℕ) : ℤ) := by
    ext j; simp [prefixCorner, j.isLt]
  have htel : u (x + prefixCorner ν N) - u (x + prefixCorner ν 0) =
      ∑ k : Fin N, (u (x + prefixCorner ν (k.1 + 1)) - u (x + prefixCorner ν k.1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ u (x + prefixCorner ν (k + 1)) -
      u (x + prefixCorner ν k)) N, Finset.sum_range_sub (fun k ↦ u (x + prefixCorner ν k)) N]
  calc u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x
      = u (x + prefixCorner ν N) - u (x + prefixCorner ν 0) := by rw [hN, h0]
    _ = ∑ k : Fin N, (u (x + prefixCorner ν (k.1 + 1)) - u (x + prefixCorner ν k.1)) := htel
    _ = ∑ k : Fin N, if (ν k : ℕ) = 0 then (0 : ℝ) else
          fwdDiff u k (x + prefixCorner ν k.1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [prefixCorner_step ν k]
        split_ifs
        · simp
        · rw [fwdDiff_apply, add_assoc]

private lemma adj_add_single_one {N : ℕ} (z : Fin N → ℤ) (k : Fin N) :
    (SimpleGraph.intLatticeGraph N).Adj z (z + Pi.single k (1 : ℤ)) := by
  rw [SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord]
  refine ⟨k, fun j hj ↦ by simp [Pi.single_eq_of_ne hj], by simp⟩

/-- Pointwise uniform difference bound: if `|∇_{xy} u| ≤ 1` on every lattice edge, then
`|Iu(ξ) - Pu(ξ)| ≤ N` for every `ξ ∈ ℝ^N`. -/
theorem abs_q1Interpolant_sub_piecewiseConstExt_le {N : ℕ} {u : (Fin N → ℤ) → ℝ}
    (hu : ∀ x y : Fin N → ℤ, (SimpleGraph.intLatticeGraph N).Adj x y → |u y - u x| ≤ 1)
    (ξ : EuclideanSpace ℝ (Fin N)) :
    |q1Interpolant u ξ - piecewiseConstExt u ξ| ≤ (N : ℝ) := by
  let x := latticeFloor ξ
  let θ := latticeFract ξ
  have hθ : ∀ j : Fin N, θ j ∈ Set.Icc (0 : ℝ) 1 := latticeFract_mem_Icc ξ
  have hsub : q1Interpolant u ξ - piecewiseConstExt u ξ =
      ∑ ν : Fin N → Fin 2, q1Weight ν θ * (u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x) := by
    rw [q1Interpolant_apply, piecewiseConstExt_apply]
    have h1 : (∑ ν : Fin N → Fin 2, q1Weight ν θ * (u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x)) =
        (∑ ν : Fin N → Fin 2, q1Weight ν θ * u (x + fun j ↦ ((ν j : ℕ) : ℤ))) -
        (∑ ν : Fin N → Fin 2, q1Weight ν θ) * u x := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h1, sum_q1Weight θ, one_mul]
  have hcorner : ∀ ν : Fin N → Fin 2, |u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x| ≤ (N : ℝ) := by
    intro ν
    rw [corner_sub_eq_sum_edges u x ν]
    let g : Fin N → ℝ := fun k ↦
      if (ν k : ℕ) = 0 then (0 : ℝ) else fwdDiff u k (x + prefixCorner ν k.1)
    calc |∑ k : Fin N, g k|
        ≤ ∑ k : Fin N, |g k| := Finset.abs_sum_le_sum_abs g Finset.univ
      _ ≤ ∑ _k : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [g]
          split_ifs
          · rw [abs_zero]; exact zero_le_one
          · exact hu _ _ (adj_add_single_one (x + prefixCorner ν k.1) k)
      _ = (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsub]
  calc |∑ ν : Fin N → Fin 2, q1Weight ν θ * (u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x)|
      ≤ ∑ ν : Fin N → Fin 2, |q1Weight ν θ * (u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ν : Fin N → Fin 2, q1Weight ν θ * (N : ℝ) := by
        refine Finset.sum_le_sum fun ν _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (q1Weight_nonneg ν hθ)]
        exact mul_le_mul_of_nonneg_left (hcorner ν) (q1Weight_nonneg ν hθ)
    _ = (N : ℝ) := by rw [← Finset.sum_mul, sum_q1Weight θ, one_mul]

private lemma card_filter_coord_ne_zero {N : ℕ} (k : Fin N) :
    (Finset.univ.filter (fun ν : Fin N → Fin 2 ↦ (ν k : ℕ) ≠ 0)).card = 2 ^ (N - 1) := by
  let flip : (Fin N → Fin 2) → (Fin N → Fin 2) :=
    fun ν j ↦ if j = k then (if ν j = 0 then 1 else 0) else ν j
  have hcard : (Finset.univ.filter (fun ν : Fin N → Fin 2 ↦ (ν k : ℕ) ≠ 0)).card =
      (q1FaceSet N k).card := by
    refine Finset.card_bij (fun ν _ ↦ flip ν) ?_ ?_ ?_
    · intro ν hν
      have hne : ν k ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hν).2 (congrArg Fin.val h0)
      rw [mem_q1FaceSet_iff]
      simp [flip, hne]
    · intro ν₁ hν₁ ν₂ hν₂ heq
      have hne₁ : (ν₁ k : ℕ) ≠ 0 := (Finset.mem_filter.mp hν₁).2
      have hne₂ : (ν₂ k : ℕ) ≠ 0 := (Finset.mem_filter.mp hν₂).2
      ext j
      by_cases hjk : j = k
      · subst hjk; omega
      · have hval : flip ν₁ j = flip ν₂ j := congrFun heq j
        have hj : ν₁ j = ν₂ j := by simpa [flip, hjk] using hval
        exact congrArg Fin.val hj
    · intro μ hμ
      have h0 : μ k = 0 := Fin.ext (mem_q1FaceSet_iff.mp hμ)
      refine ⟨flip μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [flip, h0]⟩, ?_⟩
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [flip, h0]
      · simp [flip, hjk]
  exact hcard.trans (card_q1FaceSet k)

private lemma corner_sub_rpow_le_sum_edges {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) (ν : Fin N → Fin 2) :
    |u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x| ^ p ≤
      (N : ℝ) ^ (p - 1) *
        ∑ k : Fin N, if (ν k : ℕ) = 0 then (0 : ℝ) else
          |fwdDiff u k (x + prefixCorner ν k.1)| ^ p := by
  have hp0 : 0 < p := by linarith
  rw [corner_sub_eq_sum_edges u x ν]
  let g : Fin N → ℝ := fun k ↦
    if (ν k : ℕ) = 0 then (0 : ℝ) else fwdDiff u k (x + prefixCorner ν k.1)
  have htri : |∑ k : Fin N, g k| ≤ ∑ k : Fin N, |g k| :=
    Finset.abs_sum_le_sum_abs g Finset.univ
  have hpow := (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
    (sum_rpow_le_card_rpow_sub_one_mul_sum (ι := Fin N)
      (by rw [Fintype.card_fin]; omega) (fun _ ↦ abs_nonneg _) hp)
  simp only [Fintype.card_fin] at hpow
  refine hpow.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [g]
  split_ifs
  · simp [Real.zero_rpow hp0.ne']
  · rfl

private lemma cell_lintegral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p) (u : (Fin N → ℤ) → ℝ) (x : Fin N → ℤ) :
    ∫⁻ θ in unitCubeIco N,
        ENNReal.ofReal (|q1Interpolant u (zLatticeVec x + θ) -
          piecewiseConstExt u (zLatticeVec x + θ)| ^ p) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ N * (N : ℝ) ^ (p - 1)) *
        ∑ ν : Fin N → Fin 2, ∑ k : Fin N,
          if (ν k : ℕ) = 0 then 0 else
            ENNReal.ofReal (|fwdDiff u k (x + prefixCorner ν k.1)| ^ p) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let c : (Fin N → Fin 2) → ℝ≥0∞ := fun ν ↦
    ENNReal.ofReal ((N : ℝ) ^ (p - 1)) *
      ∑ k : Fin N, if (ν k : ℕ) = 0 then 0 else
        ENNReal.ofReal (|fwdDiff u k (x + prefixCorner ν k.1)| ^ p)
  have hpt : ∀ θ ∈ unitCubeIco N,
      ENNReal.ofReal (|q1Interpolant u (zLatticeVec x + θ) -
          piecewiseConstExt u (zLatticeVec x + θ)| ^ p) ≤
        ∑ ν : Fin N → Fin 2, ENNReal.ofReal (q1Weight ν (fun j ↦ θ j)) * c ν := by
    intro θ hθ
    have hθc : ∀ j, θ j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ Set.Ico_subset_Icc_self (hθ j)
    have hdiff : q1Interpolant u (zLatticeVec x + θ) -
        piecewiseConstExt u (zLatticeVec x + θ) =
        ∑ ν : Fin N → Fin 2, q1Weight ν (fun j ↦ θ j) *
          (u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x) := by
      rw [q1Interpolant_zLatticeVec_add_of_mem_unitCube u x (unitCubeIco_subset_unitCube N hθ),
        piecewiseConstExt_zLatticeVec_add u x hθ]
      have h1 : (∑ ν : Fin N → Fin 2, q1Weight ν (fun j ↦ θ j) *
            (u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x)) =
          (∑ ν : Fin N → Fin 2, q1Weight ν (fun j ↦ θ j) * u (x + fun j ↦ ((ν j : ℕ) : ℤ))) -
          (∑ ν : Fin N → Fin 2, q1Weight ν (fun j ↦ θ j)) * u x := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [h1, sum_q1Weight, one_mul]
    rw [hdiff]
    have hj := (abs_sum_rpow_le_of_convex Finset.univ
      (fun ν : Fin N → Fin 2 ↦ u (x + fun j ↦ ((ν j : ℕ) : ℤ)) - u x)
      (fun ν _ ↦ q1Weight_nonneg ν hθc) (sum_q1Weight (fun j ↦ θ j)) hp).trans
      (Finset.sum_le_sum fun ν _ ↦
        mul_le_mul_of_nonneg_left (corner_sub_rpow_le_sum_edges hN hp u x ν)
          (q1Weight_nonneg ν hθc))
    refine (ENNReal.ofReal_le_ofReal hj).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun ν _ ↦
      mul_nonneg (q1Weight_nonneg ν hθc) (mul_nonneg (Real.rpow_nonneg hN0.le _)
        (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact le_rfl; positivity]))]
    refine le_of_eq (Finset.sum_congr rfl fun ν _ ↦ ?_)
    rw [ENNReal.ofReal_mul (q1Weight_nonneg ν hθc),
      ENNReal.ofReal_mul (Real.rpow_nonneg hN0.le _),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by split_ifs <;> [exact le_rfl; positivity]]
    dsimp only [c]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  refine (setLIntegral_mono' (measurableSet_unitCubeIco N) hpt).trans_eq ?_
  rw [MeasureTheory.volume_restrict_unitCubeIco_eq N, setLIntegral_unitCube_sum_q1Weight_mul c]
  dsimp only [c]
  rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

private lemma sum_corner_tsum_eq {N : ℕ} (k : Fin N) (F : (Fin N → ℤ) → ℝ≥0∞) :
    (∑ ν : Fin N → Fin 2,
      if (ν k : ℕ) = 0 then (0 : ℝ≥0∞) else ∑' x : Fin N → ℤ, F (x + prefixCorner ν k.1)) =
      ENNReal.ofReal ((2 : ℝ) ^ (N - 1)) * ∑' x : Fin N → ℤ, F x := by
  have hshift : ∀ ν : Fin N → Fin 2,
      (if (ν k : ℕ) = 0 then (0 : ℝ≥0∞) else ∑' x : Fin N → ℤ, F (x + prefixCorner ν k.1)) =
        if (ν k : ℕ) = 0 then 0 else ∑' x : Fin N → ℤ, F x := by
    intro ν
    split_ifs
    · rfl
    · exact Equiv.tsum_eq (Equiv.addRight (prefixCorner ν k.1)) F
  simp_rw [hshift]
  have hsum_eq : (∑ ν : Fin N → Fin 2,
      if (ν k : ℕ) = 0 then (0 : ℝ≥0∞) else ∑' x : Fin N → ℤ, F x) =
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin N → Fin 2 ↦ (ν k : ℕ) ≠ 0),
        ∑' x : Fin N → ℤ, F x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    by_cases h0 : (ν k : ℕ) = 0 <;> simp [h0]
  rw [hsum_eq, Finset.sum_const, card_filter_coord_ne_zero k, nsmul_eq_mul]
  congr 1
  rw [ENNReal.ofReal_pow zero_le_two]
  simp

private lemma lintegral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 ≤ p) {u : (Fin N → ℤ) → ℝ}
    (henergy : Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) :
    ∫⁻ ξ, ENNReal.ofReal (|q1Interpolant u ξ - piecewiseConstExt u ξ| ^ p) ≤
      ENNReal.ofReal (((N : ℝ) ^ (p - 1) / 2) *
        DiscreteSobolev.latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)) := by
  rw [lintegral_eq_tsum_setLIntegral_unitCubeIco]
  calc ∑' x : Fin N → ℤ, ∫⁻ θ in unitCubeIco N,
        ENNReal.ofReal (|q1Interpolant u (zLatticeVec x + θ) -
          piecewiseConstExt u (zLatticeVec x + θ)| ^ p)
      ≤ ∑' x : Fin N → ℤ, ENNReal.ofReal ((1 / 2 : ℝ) ^ N * (N : ℝ) ^ (p - 1)) *
          ∑ ν : Fin N → Fin 2, ∑ k : Fin N,
            if (ν k : ℕ) = 0 then 0 else
              ENNReal.ofReal (|fwdDiff u k (x + prefixCorner ν k.1)| ^ p) :=
        tsum_le_tsum (cell_lintegral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le hN hp u)
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ N * (N : ℝ) ^ (p - 1)) *
          ∑ k : Fin N, ∑ ν : Fin N → Fin 2,
            if (ν k : ℕ) = 0 then 0 else
              ∑' x : Fin N → ℤ,
                ENNReal.ofReal (|fwdDiff u k (x + prefixCorner ν k.1)| ^ p) := by
        rw [ENNReal.tsum_mul_left, ennreal_tsum_finsetSum]
        congr 1
        simp_rw [ennreal_tsum_finsetSum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
        split_ifs
        · simp
        · rfl
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ N * (N : ℝ) ^ (p - 1)) *
          ∑ k : Fin N, ENNReal.ofReal ((2 : ℝ) ^ (N - 1)) *
            ∑' x : Fin N → ℤ, ENNReal.ofReal (|fwdDiff u k x| ^ p) := by
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact sum_corner_tsum_eq k (fun y ↦ ENNReal.ofReal (|fwdDiff u k y| ^ p))
    _ = ENNReal.ofReal (((N : ℝ) ^ (p - 1) / 2) *
          DiscreteSobolev.latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)) := by
        rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          sum_tsum_fwdDiff_ofReal_eq_latticeEdgeEnergySum henergy,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hpow : (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (N - 1) = 1 / 2 := by
          have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
          calc (1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (N - 1)
              = (1 / 2 : ℝ) ^ ((N - 1) + 1) * (2 : ℝ) ^ (N - 1) := by rw [← hN_eq]
            _ = ((1 / 2 : ℝ) * 2) ^ (N - 1) * (1 / 2 : ℝ) := by
                rw [pow_succ, mul_right_comm, ← mul_pow]
            _ = 1 / 2 := by norm_num
        calc (1 / 2 : ℝ) ^ N * (N : ℝ) ^ (p - 1) * (2 : ℝ) ^ (N - 1)
            = ((1 / 2 : ℝ) ^ N * (2 : ℝ) ^ (N - 1)) * (N : ℝ) ^ (p - 1) := by ring
          _ = (N : ℝ) ^ (p - 1) / 2 := by rw [hpow]; ring

/-- For `1 ≤ N`, `1 ≤ p`, and finite discrete `p`-energy, `Iu - Pu` lies in `L^p(ℝ^N)`. -/
theorem memLp_q1Interpolant_sub_piecewiseConstExt {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    {u : (Fin N → ℤ) → ℝ}
    (henergy : Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) :
    MemLp (fun ξ ↦ q1Interpolant u ξ - piecewiseConstExt u ξ) (ENNReal.ofReal p) volume := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin N) ↦ q1Interpolant u ξ - piecewiseConstExt u ξ) volume :=
    (continuous_q1Interpolant u).aestronglyMeasurable.sub
      (measurable_piecewiseConstExt u).aestronglyMeasurable
  have hle : ∫⁻ ξ, ENNReal.ofReal (‖q1Interpolant u ξ - piecewiseConstExt u ξ‖ ^ p) ≤
      ENNReal.ofReal (((N : ℝ) ^ (p - 1) / 2) *
        DiscreteSobolev.latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)) := by
    simpa only [Real.norm_eq_abs] using
      lintegral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le hN hp henergy
  exact (memLp_and_integral_rpow_le_of_lintegral_le (by linarith)
    (mul_nonneg (by positivity)
      (DiscreteSobolev.latticeEdgeEnergySum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _))
    hmeas hle).1

/-- `L^p` difference estimate between `Iu` and `Pu` (`1 ≤ N`, `1 ≤ p`):
`∫ |Iu - Pu|^p ≤ (N^(p - 1) / 2) * latticeEdgeEnergySum N (|∇_{xy} u|^p)`. -/
theorem integral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 1 ≤ p) {u : (Fin N → ℤ) → ℝ}
    (henergy : Summable fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |u y - u x| ^ p) :
    ∫ ξ : EuclideanSpace ℝ (Fin N), |q1Interpolant u ξ - piecewiseConstExt u ξ| ^ p ≤
      ((N : ℝ) ^ (p - 1) / 2) *
        DiscreteSobolev.latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p) := by
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin N) ↦ q1Interpolant u ξ - piecewiseConstExt u ξ) volume :=
    (continuous_q1Interpolant u).aestronglyMeasurable.sub
      (measurable_piecewiseConstExt u).aestronglyMeasurable
  have hle : ∫⁻ ξ, ENNReal.ofReal (‖q1Interpolant u ξ - piecewiseConstExt u ξ‖ ^ p) ≤
      ENNReal.ofReal (((N : ℝ) ^ (p - 1) / 2) *
        DiscreteSobolev.latticeEdgeEnergySum N (fun x y ↦ |u y - u x| ^ p)) := by
    simpa only [Real.norm_eq_abs] using
      lintegral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le hN hp henergy
  have h := (memLp_and_integral_rpow_le_of_lintegral_le (by linarith)
    (mul_nonneg (by positivity)
      (DiscreteSobolev.latticeEdgeEnergySum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _))
    hmeas hle).2
  simpa only [Real.norm_eq_abs] using h

/-- `L^p` difference estimate specialized to `u ∈ D^{1,p}(ℤ^N)` (`1 ≤ p < N`):
`∫ |Iu - Pu|^p ≤ (N^(p - 1) / 2) * ‖u‖^p`. -/
theorem integral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le_of_latticeD1p {N : ℕ}
    {p : ℝ} (hp1 : 1 ≤ p) (hpN : p < N) (u : LatticeD1p N p hp1) :
    ∫ ξ : EuclideanSpace ℝ (Fin N),
        |q1Interpolant (LatticeD1p.toFun hp1 hpN u) ξ -
          piecewiseConstExt (LatticeD1p.toFun hp1 hpN u) ξ| ^ p ≤
      ((N : ℝ) ^ (p - 1) / 2) * ‖u‖ ^ p := by
  have hN : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  obtain ⟨hsum, hnorm⟩ := summable_edgeEnergy_toFun hp1 hpN u
  rw [hnorm]
  exact integral_abs_q1Interpolant_sub_piecewiseConstExt_rpow_le hN hp1 hsum

end LpEstimates

end Papers.arxiv_2609_18142
