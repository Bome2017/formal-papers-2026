module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Nafia, Aziz El Ghazouani, M'hamed
   El Omari, "Relative Chaos for $C_0$-Semigroups Beyond Topological Notions", arXiv:2602.11009,
   https://arxiv.org/abs/2602.11009v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Papers.arxiv_2602_11009.Defs
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
import Mathlib.Topology.Baire.CompleteMetrizable
import Papers.arxiv_2602_11009.BoundedMarkushevich
import Papers.arxiv_2602_11009.TopologyCoarseEmbedding
import Papers.arxiv_2602_11009.TopologyMarkushevichOperator
import Papers.arxiv_2602_11009.WeightedShiftApproximation
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Topology-Sensitive Devaney Chaos on Real Infinite-Dimensional Separable Banach Spaces

This module extends the topology-sensitivity construction (`thm:topology_sensitive`,
`cor:not_intrinsic` of `arXiv:2602.11009v1`, Section 3) to arbitrary infinite-dimensional
separable **real** Banach spaces `X`, without assuming any complex scalar multiplication on `X`.

By pairing consecutive vectors `(e (2 * m), e (2 * m + 1))` and functionals
`(f (2 * m), f (2 * m + 1))` from a real `(3, 5)`-bounded Markushevich basis
(`exists_bounded_markushevich_basis ℝ X hX`) into real-linear embeddings `ℂ →L[ℝ] X` and dual
blocks `X →L[ℝ] ℂ`, we construct a bounded real-linear generator `realPairGenCLM : X →L[ℝ] X`
and an injective continuous real-linear embedding `realPairCoarseCLM : X →L[ℝ] Lp1C` inducing a
strictly coarser Hausdorff locally convex topology `τ` on `X` in which `exp(t G)` is
`τ`-Devaney chaotic while failing to be norm-hypercyclic, norm-periodic-dense, or norm-Devaney
chaotic.

## Main declarations

- `Papers.arxiv_2602_11009.exists_topology_sensitive_devaney_real_banach`,
  `Papers.arxiv_2602_11009.devaney_chaos_not_intrinsic_real`: realization of
  `thm:topology_sensitive` and `cor:not_intrinsic` on any infinite-dimensional separable real
  Banach space `X`.

## Source correspondence

- `Chaos_relative_Beyond_topolo.tex` (`arXiv:2602.11009v1`),
  Section 3 (`sec:topology_dependence`, `thm:topology_sensitive`, `cor:not_intrinsic`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_11009

open TauCeti.Semigroups

/-! ### Real-paired Markushevich blocks and rank-one operator series -/

section RealPairs

private def pairVecCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ℕ → X) (m : ℕ) : ℂ →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ z.re • e (2 * m) + z.im • e (2 * m + 1)
      map_add' := fun z w ↦ by
        simp only [Complex.add_re, Complex.add_im, add_smul]
        abel
      map_smul' := fun r z ↦ by
        simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.mul_im, add_zero, smul_smul, smul_add, RingHom.id_apply] }
    (‖e (2 * m)‖ + ‖e (2 * m + 1)‖) fun z ↦ by
      have hre : ‖z.re‖ ≤ ‖z‖ := by
        rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm z
      have him : ‖z.im‖ ≤ ‖z‖ := by
        rw [Real.norm_eq_abs]; exact Complex.abs_im_le_norm z
      calc ‖z.re • e (2 * m) + z.im • e (2 * m + 1)‖
          ≤ ‖z.re • e (2 * m)‖ + ‖z.im • e (2 * m + 1)‖ := norm_add_le _ _
        _ = ‖z.re‖ * ‖e (2 * m)‖ + ‖z.im‖ * ‖e (2 * m + 1)‖ := by rw [norm_smul, norm_smul]
        _ ≤ ‖z‖ * ‖e (2 * m)‖ + ‖z‖ * ‖e (2 * m + 1)‖ := by gcongr
        _ = (‖e (2 * m)‖ + ‖e (2 * m + 1)‖) * ‖z‖ := by ring

private lemma pairVecCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : ℕ → X) (m : ℕ) (z : ℂ) :
    pairVecCLM e m z = z.re • e (2 * m) + z.im • e (2 * m + 1) :=
  rfl

private lemma norm_pairVecCLM_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : ℕ → X} (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (m : ℕ) (z : ℂ) :
    ‖pairVecCLM e m z‖ ≤ 6 * ‖z‖ :=
  (pairVecCLM e m).le_opNorm z |>.trans (mul_le_mul_of_nonneg_right
    ((LinearMap.mkContinuous_norm_le _ (by positivity) _).trans
      (by linarith [he_norm (2 * m), he_norm (2 * m + 1)])) (norm_nonneg z))

private def pairDualCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (m : ℕ) : X →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (f (2 * m) x : ℂ) + (f (2 * m + 1) x : ℂ) * Complex.I
      map_add' := fun x y ↦ by
        simp only [map_add, Complex.ofReal_add]
        ring
      map_smul' := fun r x ↦ by
        simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul, RingHom.id_apply]
        ring }
    (‖f (2 * m)‖ + ‖f (2 * m + 1)‖) fun x ↦ by
      calc ‖(f (2 * m) x : ℂ) + (f (2 * m + 1) x : ℂ) * Complex.I‖
          ≤ ‖(f (2 * m) x : ℂ)‖ + ‖(f (2 * m + 1) x : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖f (2 * m) x‖ + ‖f (2 * m + 1) x‖ := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
        _ ≤ ‖f (2 * m)‖ * ‖x‖ + ‖f (2 * m + 1)‖ * ‖x‖ :=
            add_le_add ((f (2 * m)).le_opNorm x) ((f (2 * m + 1)).le_opNorm x)
        _ = (‖f (2 * m)‖ + ‖f (2 * m + 1)‖) * ‖x‖ := by ring

private lemma pairDualCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (m : ℕ) (x : X) :
    pairDualCLM f m x = (f (2 * m) x : ℂ) + (f (2 * m + 1) x : ℂ) * Complex.I :=
  rfl

private lemma norm_pairDualCLM_apply_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℕ → StrongDual ℝ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (m : ℕ) (x : X) :
    ‖pairDualCLM f m x‖ ≤ 10 * ‖x‖ :=
  (pairDualCLM f m).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right
    ((LinearMap.mkContinuous_norm_le _ (by positivity) _).trans
      (by linarith [hf_norm (2 * m), hf_norm (2 * m + 1)])) (norm_nonneg x))

private lemma pairDualCLM_pairVecCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) (i j : ℕ) (z : ℂ) :
    pairDualCLM f i (pairVecCLM e j z) = if i = j then z else 0 := by
  rw [pairDualCLM_apply, pairVecCLM_apply]
  have hre_part : f (2 * i) (z.re • e (2 * j) + z.im • e (2 * j + 1)) =
      if i = j then z.re else 0 := by
    have hne : 2 * i ≠ 2 * j + 1 := by omega
    have heq : (2 * i = 2 * j) ↔ (i = j) := by omega
    simp only [map_add, map_smul, smul_eq_mul, hbi, hne, ↓reduceIte, mul_zero, add_zero, heq]
    split_ifs <;> simp
  have him_part : f (2 * i + 1) (z.re • e (2 * j) + z.im • e (2 * j + 1)) =
      if i = j then z.im else 0 := by
    have hne : 2 * i + 1 ≠ 2 * j := by omega
    have heq : (2 * i + 1 = 2 * j + 1) ↔ (i = j) := by omega
    simp only [map_add, map_smul, smul_eq_mul, hbi, hne, ↓reduceIte, mul_zero, zero_add, heq]
    split_ifs <;> simp
  rw [hre_part, him_part]
  split_ifs
  · simp [Complex.re_add_im]
  · simp

private lemma pairDualCLM_total {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℕ → StrongDual ℝ X} (hf_tot : ∀ x : X, (∀ n : ℕ, f n x = 0) → x = 0) (x : X)
    (hx : ∀ m : ℕ, pairDualCLM f m x = 0) : x = 0 := by
  refine hf_tot x fun n ↦ ?_
  have hm := hx (n / 2)
  rw [pairDualCLM_apply] at hm
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · have hre := congrArg Complex.re hm
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero, Complex.zero_re] at hre
    rwa [show 2 * (n / 2) = n by omega] at hre
  · have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him
    rwa [show 2 * (n / 2) + 1 = n by omega] at him

private lemma summable_realGeomSeriesCLM {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (φ : ℕ → X →L[ℝ] ℂ) (v : ℕ → ℂ →L[ℝ] Y) (C : ℝ)
    (hbd : ∀ (x : X) (k : ℕ), ‖v k (φ k x)‖ ≤ (C * ‖x‖) * (1 / 2 : ℝ) ^ k) (x : X) :
    Summable fun k : ℕ ↦ v k (φ k x) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (C * ‖x‖)) (hbd x)

private def realGeomSeriesCLM {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (φ : ℕ → X →L[ℝ] ℂ) (v : ℕ → ℂ →L[ℝ] Y) (C : ℝ)
    (hbd : ∀ (x : X) (k : ℕ), ‖v k (φ k x)‖ ≤ (C * ‖x‖) * (1 / 2 : ℝ) ^ k) : X →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' k : ℕ, v k (φ k x)
      map_add' := fun x y ↦ by
        rw [← (summable_realGeomSeriesCLM φ v C hbd x).tsum_add
          (summable_realGeomSeriesCLM φ v C hbd y)]
        exact tsum_congr fun k ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by
        simp only [map_smul, RingHom.id_apply]
        exact (summable_realGeomSeriesCLM φ v C hbd x).tsum_const_smul r }
    (2 * C) fun x ↦ by
      have hgeom : HasSum (fun k : ℕ ↦ (C * ‖x‖) * (1 / 2 : ℝ) ^ k) (2 * C * ‖x‖) := by
        convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).mul_left (C * ‖x‖) using 1
        norm_num; ring
      have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbd x) hgeom.summable
      exact (norm_tsum_le_tsum_norm hsum).trans
        ((hsum.tsum_le_tsum (hbd x) hgeom.summable).trans_eq hgeom.tsum_eq)

private lemma realGeomSeriesCLM_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (φ : ℕ → X →L[ℝ] ℂ) (v : ℕ → ℂ →L[ℝ] Y) (C : ℝ)
    (hbd : ∀ (x : X) (k : ℕ), ‖v k (φ k x)‖ ≤ (C * ‖x‖) * (1 / 2 : ℝ) ^ k) (x : X) :
    realGeomSeriesCLM φ v C hbd x = ∑' k : ℕ, v k (φ k x) :=
  rfl

end RealPairs

/-! ### Bounded real-linear Markushevich generator and norm obstructions -/

section RealGenerator

private lemma norm_realPairOddDiag_term_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) (k : ℕ) :
    ‖pairVecCLM e (2 * k + 1)
        ((ContinuousLinearMap.mul ℝ ℂ (2 * zSeq (k + 1))).comp (pairDualCLM f (2 * k + 1)) x)‖ ≤
      (60 * ‖x‖) * (1 / 2 : ℝ) ^ k := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  calc ‖pairVecCLM e (2 * k + 1) (2 * zSeq (k + 1) * pairDualCLM f (2 * k + 1) x)‖
      ≤ 6 * ‖2 * zSeq (k + 1) * pairDualCLM f (2 * k + 1) x‖ :=
        norm_pairVecCLM_apply_le he_norm _ _
    _ = 6 * (‖2 * zSeq (k + 1)‖ * ‖pairDualCLM f (2 * k + 1) x‖) := by rw [norm_mul]
    _ ≤ 6 * ((1 / 2 : ℝ) ^ k * (10 * ‖x‖)) := by
        gcongr
        · exact norm_two_mul_zSeq_succ_le k
        · exact norm_pairDualCLM_apply_le hf_norm _ x
    _ = (60 * ‖x‖) * (1 / 2 : ℝ) ^ k := by ring

private def realPairOddDiagCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : ℕ → X) (f : ℕ → StrongDual ℝ X)
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) : X →L[ℝ] X :=
  realGeomSeriesCLM
    (fun k ↦ (ContinuousLinearMap.mul ℝ ℂ (2 * zSeq (k + 1))).comp (pairDualCLM f (2 * k + 1)))
    (fun k ↦ pairVecCLM e (2 * k + 1)) 60 (norm_realPairOddDiag_term_le he_norm hf_norm)

private lemma realPairOddDiagCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : ℕ → X) (f : ℕ → StrongDual ℝ X)
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) :
    realPairOddDiagCLM e f he_norm hf_norm x =
      ∑' k : ℕ, pairVecCLM e (2 * k + 1) (2 * zSeq (k + 1) * pairDualCLM f (2 * k + 1) x) :=
  realGeomSeriesCLM_apply _ _ 60 (norm_realPairOddDiag_term_le he_norm hf_norm) x

private lemma norm_realPairEvenShift_term_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) (k : ℕ) :
    ‖pairVecCLM e (2 * (k + 1))
        ((ContinuousLinearMap.mul ℝ ℂ ((1 : ℂ) / (2 : ℂ) ^ k)).comp
          (pairDualCLM f (2 * (k + 2))) x)‖ ≤ (60 * ‖x‖) * (1 / 2 : ℝ) ^ k := by
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  have hpow : ‖(1 : ℂ) / (2 : ℂ) ^ k‖ = (1 / 2 : ℝ) ^ k := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_ofNat, ← one_div_pow]
  calc ‖pairVecCLM e (2 * (k + 1))
          ((1 : ℂ) / (2 : ℂ) ^ k * pairDualCLM f (2 * (k + 2)) x)‖
      ≤ 6 * ‖(1 : ℂ) / (2 : ℂ) ^ k * pairDualCLM f (2 * (k + 2)) x‖ :=
        norm_pairVecCLM_apply_le he_norm _ _
    _ = 6 * ((1 / 2 : ℝ) ^ k * ‖pairDualCLM f (2 * (k + 2)) x‖) := by rw [norm_mul, hpow]
    _ ≤ 6 * ((1 / 2 : ℝ) ^ k * (10 * ‖x‖)) := by
        gcongr; exact norm_pairDualCLM_apply_le hf_norm _ x
    _ = (60 * ‖x‖) * (1 / 2 : ℝ) ^ k := by ring

private def realPairEvenShiftCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : ℕ → X) (f : ℕ → StrongDual ℝ X)
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) : X →L[ℝ] X :=
  realGeomSeriesCLM
    (fun k ↦
      (ContinuousLinearMap.mul ℝ ℂ ((1 : ℂ) / (2 : ℂ) ^ k)).comp (pairDualCLM f (2 * (k + 2))))
    (fun k ↦ pairVecCLM e (2 * (k + 1))) 60 (norm_realPairEvenShift_term_le he_norm hf_norm)

private lemma realPairEvenShiftCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : ℕ → X) (f : ℕ → StrongDual ℝ X)
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) :
    realPairEvenShiftCLM e f he_norm hf_norm x =
      ∑' k : ℕ,
        pairVecCLM e (2 * (k + 1)) ((1 : ℂ) / (2 : ℂ) ^ k * pairDualCLM f (2 * (k + 2)) x) :=
  realGeomSeriesCLM_apply _ _ 60 (norm_realPairEvenShift_term_le he_norm hf_norm) x

private def realPairGenCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : ℕ → X) (f : ℕ → StrongDual ℝ X)
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) : X →L[ℝ] X :=
  (pairVecCLM e 0).comp
      ((ContinuousLinearMap.mul ℝ ℂ (2 * zSeq 0)).comp (pairDualCLM f 0)) +
    realPairOddDiagCLM e f he_norm hf_norm + realPairEvenShiftCLM e f he_norm hf_norm

private lemma realPairGenCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : ℕ → X) (f : ℕ → StrongDual ℝ X)
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) :
    realPairGenCLM e f he_norm hf_norm x =
      pairVecCLM e 0 (2 * zSeq 0 * pairDualCLM f 0 x) +
        realPairOddDiagCLM e f he_norm hf_norm x + realPairEvenShiftCLM e f he_norm hf_norm x :=
  rfl

private lemma dual_zero_realPairGenCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) (x : X) :
    pairDualCLM f 0 (realPairGenCLM e f he_norm hf_norm x) =
      (-1 / 50 : ℂ) * pairDualCLM f 0 x := by
  have hodd : pairDualCLM f 0 (realPairOddDiagCLM e f he_norm hf_norm x) = 0 := by
    rw [realPairOddDiagCLM_apply,
      (pairDualCLM f 0).map_tsum (by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] using
          summable_realGeomSeriesCLM _ _ 60 (norm_realPairOddDiag_term_le he_norm hf_norm) x)]
    have h0 : ∀ k : ℕ, pairDualCLM f 0
        (pairVecCLM e (2 * k + 1) (2 * zSeq (k + 1) * pairDualCLM f (2 * k + 1) x)) = 0 :=
      fun k ↦ by rw [pairDualCLM_pairVecCLM hbi 0 (2 * k + 1), ite_eq_right_iff.mpr (by omega)]
    simp_rw [h0]; exact tsum_zero
  have heven : pairDualCLM f 0 (realPairEvenShiftCLM e f he_norm hf_norm x) = 0 := by
    rw [realPairEvenShiftCLM_apply,
      (pairDualCLM f 0).map_tsum (by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] using
          summable_realGeomSeriesCLM _ _ 60 (norm_realPairEvenShift_term_le he_norm hf_norm) x)]
    have h0 : ∀ k : ℕ, pairDualCLM f 0
        (pairVecCLM e (2 * (k + 1)) ((1 : ℂ) / (2 : ℂ) ^ k * pairDualCLM f (2 * (k + 2)) x)) =
          0 :=
      fun k ↦ by rw [pairDualCLM_pairVecCLM hbi 0 (2 * (k + 1)), ite_eq_right_iff.mpr (by omega)]
    simp_rw [h0]; exact tsum_zero
  simp only [realPairGenCLM_apply, map_add, pairDualCLM_pairVecCLM hbi 0 0, ↓reduceIte,
    hodd, heven, add_zero, zSeq_zero]
  ring

private lemma dual_zero_realOperator_realPairGen {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    pairDualCLM f 0 ((StronglyContinuousSemigroup.ofBounded
        (realPairGenCLM e f he_norm hf_norm)).realOperator t x) =
      Complex.exp (-(t : ℂ) / 50) * pairDualCLM f 0 x := by
  let G := realPairGenCLM e f he_norm hf_norm
  have hpow : ∀ n : ℕ, pairDualCLM f 0 ((G ^ n) x) = (-1 / 50 : ℂ) ^ n * pairDualCLM f 0 x :=
    fun n ↦ by
      induction n with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, dual_zero_realPairGenCLM he_norm hf_norm hbi, ih,
          pow_succ']
        ring
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg G ht]
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • G)).map
    (ContinuousLinearMap.apply ℝ X x) (ContinuousLinearMap.apply ℝ X x).continuous).map
    (pairDualCLM f 0) (pairDualCLM f 0).continuous
  have h2 := (Complex.exp_eq_exp_ℂ ▸
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (-(t : ℂ) / 50)).mul_right (pairDualCLM f 0 x)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, map_smul]
  rw [smul_pow, smul_apply, map_smul, hpow n, Complex.real_smul,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow,
    smul_eq_mul, show -(t : ℂ) / 50 = (t : ℂ) * (-1 / 50 : ℂ) by ring, mul_pow]
  ring

private lemma not_isHypercyclic_realPairGen {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) :
    ¬ IsHypercyclicSemigroup
        (StronglyContinuousSemigroup.ofBounded (realPairGenCLM e f he_norm hf_norm)) := by
  let S := StronglyContinuousSemigroup.ofBounded (realPairGenCLM e f he_norm hf_norm)
  rintro ⟨x, hx⟩
  let U : Set X := {y : X | ‖pairDualCLM f 0 x‖ + 1 < ‖pairDualCLM f 0 y‖}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_norm.comp (pairDualCLM f 0).continuous)
  have hU_ne : U.Nonempty := ⟨pairVecCLM e 0 ((‖pairDualCLM f 0 x‖ + 2 : ℝ) : ℂ), by
    simp only [U, Set.mem_ofPred_eq, pairDualCLM_pairVecCLM hbi 0 0, ↓reduceIte,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ ‖pairDualCLM f 0 x‖ + 2)]
    linarith⟩
  obtain ⟨_, hyU, t, ht, rfl⟩ := hx.inter_open_nonempty U hU_open hU_ne
  have hle : ‖pairDualCLM f 0 (S.realOperator t x)‖ ≤ ‖pairDualCLM f 0 x‖ := by
    rw [dual_zero_realOperator_realPairGen he_norm hf_norm hbi ht x, norm_mul,
      Complex.norm_exp, show (-(t : ℂ) / 50).re = -t / 50 by simp [div_eq_mul_inv]]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  linarith [show ‖pairDualCLM f 0 x‖ + 1 < ‖pairDualCLM f 0 (S.realOperator t x)‖ from hyU]

private lemma not_dense_periodicPoints_realPairGen {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) :
    ¬ Dense (periodicPoints
        (StronglyContinuousSemigroup.ofBounded (realPairGenCLM e f he_norm hf_norm))) := by
  let S := StronglyContinuousSemigroup.ofBounded (realPairGenCLM e f he_norm hf_norm)
  intro hdense
  obtain ⟨x, hxU, t₀, ht₀, hfix⟩ := hdense.inter_open_nonempty {y : X | 0 < ‖pairDualCLM f 0 y‖}
    (isOpen_lt continuous_const (continuous_norm.comp (pairDualCLM f 0).continuous))
    ⟨pairVecCLM e 0 1, by simp [pairDualCLM_pairVecCLM hbi 0 0]⟩
  have hnorm_eq : ‖pairDualCLM f 0 x‖ = Real.exp (-t₀ / 50) * ‖pairDualCLM f 0 x‖ := by
    calc ‖pairDualCLM f 0 x‖ = ‖pairDualCLM f 0 (S.realOperator t₀ x)‖ := by rw [hfix]
      _ = Real.exp (-t₀ / 50) * ‖pairDualCLM f 0 x‖ := by
          rw [dual_zero_realOperator_realPairGen he_norm hf_norm hbi ht₀.le x, norm_mul,
            Complex.norm_exp, show (-(t₀ : ℂ) / 50).re = -t₀ / 50 by simp [div_eq_mul_inv]]
  nlinarith [mul_lt_mul_of_pos_right (Real.exp_lt_one_iff.mpr (show -t₀ / 50 < 0 by linarith))
    (show 0 < ‖pairDualCLM f 0 x‖ from hxU)]

private lemma realPairGenCLM_odd_basis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) (k : ℕ) (z : ℂ) :
    realPairGenCLM e f he_norm hf_norm (pairVecCLM e (2 * k + 1) z) =
      pairVecCLM e (2 * k + 1) ((2 * zSeq (k + 1)) * z) := by
  have h0 : pairDualCLM f 0 (pairVecCLM e (2 * k + 1) z) = 0 := by
    rw [pairDualCLM_pairVecCLM hbi 0 (2 * k + 1), ite_eq_right_iff.mpr (by omega)]
  have heven : realPairEvenShiftCLM e f he_norm hf_norm (pairVecCLM e (2 * k + 1) z) = 0 := by
    rw [realPairEvenShiftCLM_apply]
    have hzero : ∀ m : ℕ, pairVecCLM e (2 * (m + 1))
        ((1 : ℂ) / (2 : ℂ) ^ m * pairDualCLM f (2 * (m + 2)) (pairVecCLM e (2 * k + 1) z)) =
          0 := fun m ↦ by
      rw [pairDualCLM_pairVecCLM hbi (2 * (m + 2)) (2 * k + 1), ite_eq_right_iff.mpr (by omega),
        mul_zero, map_zero]
    simp_rw [hzero]; exact tsum_zero
  have hodd : realPairOddDiagCLM e f he_norm hf_norm (pairVecCLM e (2 * k + 1) z) =
      pairVecCLM e (2 * k + 1) ((2 * zSeq (k + 1)) * z) := by
    rw [realPairOddDiagCLM_apply, tsum_eq_single k]
    · simp [pairDualCLM_pairVecCLM hbi (2 * k + 1) (2 * k + 1)]
    · intro m hmk
      rw [pairDualCLM_pairVecCLM hbi (2 * m + 1) (2 * k + 1), ite_eq_right_iff.mpr (by omega),
        mul_zero, map_zero]
  rw [realPairGenCLM_apply, h0, mul_zero, map_zero, zero_add, hodd, heven, add_zero]

private lemma realOperator_realPairGen_odd_basis {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) (k : ℕ) (z : ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    (StronglyContinuousSemigroup.ofBounded (realPairGenCLM e f he_norm hf_norm)).realOperator t
        (pairVecCLM e (2 * k + 1) z) =
      pairVecCLM e (2 * k + 1) (Complex.exp ((t : ℂ) * (2 * zSeq (k + 1))) * z) := by
  let G := realPairGenCLM e f he_norm hf_norm
  have hpow : ∀ n : ℕ, (G ^ n) (pairVecCLM e (2 * k + 1) z) =
      pairVecCLM e (2 * k + 1) ((2 * zSeq (k + 1)) ^ n * z) := fun n ↦ by
    induction n with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih,
        realPairGenCLM_odd_basis he_norm hf_norm hbi k, pow_succ']
      congr 1; ring
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg G ht]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • G)).map
    (ContinuousLinearMap.apply ℝ X (pairVecCLM e (2 * k + 1) z))
    (ContinuousLinearMap.apply ℝ X (pairVecCLM e (2 * k + 1) z)).continuous
  have h2 := ((Complex.exp_eq_exp_ℂ ▸
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) * (2 * zSeq (k + 1)))).mul_right z).map
    (pairVecCLM e (2 * k + 1)) (pairVecCLM e (2 * k + 1)).continuous
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_pow,
    smul_apply, hpow n]
  rw [← map_smul, ← map_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_pow, smul_eq_mul]
  congr 1
  rw [mul_pow]
  ring

end RealGenerator

/-! ### Coarse embedding, even synthesis, and backward-shift intertwining -/

section RealCoarseAndIntertwine

private lemma norm_realPairEvenAnalysis_term_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : ℕ → StrongDual ℝ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) (m : ℕ) :
    ‖wEven m * pairDualCLM f (2 * (m + 1)) x‖ ≤ (10 * ‖x‖) * (1 / 2 : ℝ) ^ m := by
  rw [norm_mul]
  have hfm := norm_pairDualCLM_apply_le hf_norm (2 * (m + 1)) x
  have hwm : ‖wEven m‖ ≤ (1 / 2 : ℝ) ^ m := by
    have h : 2 * m ≤ m * (m + 1) := by cases m with | zero => simp | succ n => nlinarith
    rw [norm_wEven]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc ‖wEven m‖ * ‖pairDualCLM f (2 * (m + 1)) x‖ ≤ (1 / 2 : ℝ) ^ m * (10 * ‖x‖) := by gcongr
    _ = (10 * ‖x‖) * (1 / 2 : ℝ) ^ m := by ring

private def realPairEvenAnalysisCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) : X →L[ℝ] Lp1C :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨show PreLp (fun _ : ℕ ↦ ℂ) from fun m ↦ wEven m * pairDualCLM f (2 * (m + 1)) x, by
          change Memℓp (fun m : ℕ ↦ wEven m * pairDualCLM f (2 * (m + 1)) x) 1
          rw [memℓp_gen_iff (by norm_num)]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
            (fun m ↦ by
              rw [ENNReal.toReal_one, Real.rpow_one]
              exact norm_realPairEvenAnalysis_term_le hf_norm x m)
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (10 * ‖x‖))⟩
      map_add' := fun x y ↦ by
        ext m
        rw [lp.coeFn_add, Pi.add_apply]
        change wEven m * pairDualCLM f (2 * (m + 1)) (x + y) =
          wEven m * pairDualCLM f (2 * (m + 1)) x + wEven m * pairDualCLM f (2 * (m + 1)) y
        rw [map_add, mul_add]
      map_smul' := fun r x ↦ by
        ext m
        change wEven m * pairDualCLM f (2 * (m + 1)) (r • x) =
          r • (wEven m * pairDualCLM f (2 * (m + 1)) x)
        rw [map_smul, Complex.real_smul, Complex.real_smul]
        ring }
    20 fun x ↦ by
      rw [lp.norm_eq_tsum_rpow (by norm_num)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, LinearMap.coe_mk,
        AddHom.coe_mk]
      have hgeom : HasSum (fun m : ℕ ↦ (10 * ‖x‖) * (1 / 2 : ℝ) ^ m) (20 * ‖x‖) := by
        convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).mul_left (10 * ‖x‖) using 1
        norm_num; ring
      have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (norm_realPairEvenAnalysis_term_le hf_norm x) hgeom.summable
      exact (hsum.tsum_le_tsum (norm_realPairEvenAnalysis_term_le hf_norm x)
        hgeom.summable).trans_eq hgeom.tsum_eq

private lemma realPairEvenAnalysisCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) (m : ℕ) :
    realPairEvenAnalysisCLM f hf_norm x m = wEven m * pairDualCLM f (2 * (m + 1)) x :=
  rfl

private def realPairDiagFunctional {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) : ℕ → X →L[ℝ] ℂ
  | 0 => pairDualCLM f 0
  | k + 1 => ((1 / 2 : ℝ) ^ (k + 1)) • pairDualCLM f (2 * k + 1)

private lemma realPairDiagFunctional_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) : realPairDiagFunctional f 0 = pairDualCLM f 0 :=
  rfl

private lemma realPairDiagFunctional_succ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (k : ℕ) :
    realPairDiagFunctional f (k + 1) = ((1 / 2 : ℝ) ^ (k + 1)) • pairDualCLM f (2 * k + 1) :=
  rfl

private lemma norm_realPairDiagFunctional_apply_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : ℕ → StrongDual ℝ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (r : ℕ) (x : X) :
    ‖realPairDiagFunctional f r x‖ ≤ (10 * ‖x‖) * (1 / 2 : ℝ) ^ r := by
  cases r with
  | zero =>
    simp only [realPairDiagFunctional_zero, pow_zero, mul_one]
    exact norm_pairDualCLM_apply_le hf_norm 0 x
  | succ k =>
    simp only [realPairDiagFunctional_succ, smul_apply, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (k + 1))]
    have hfk := norm_pairDualCLM_apply_le hf_norm (2 * k + 1) x
    calc (1 / 2 : ℝ) ^ (k + 1) * ‖pairDualCLM f (2 * k + 1) x‖
        ≤ (1 / 2 : ℝ) ^ (k + 1) * (10 * ‖x‖) := by gcongr
      _ = (10 * ‖x‖) * (1 / 2 : ℝ) ^ (k + 1) := by ring

private lemma norm_realPairDiagAnalysis_term_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : ℕ → StrongDual ℝ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) (r : ℕ) :
    ‖(((ContinuousLinearMap.id ℂ ℂ).smulRight (zExpVec r)).restrictScalars ℝ)
        (realPairDiagFunctional f r x)‖ ≤ (20 * ‖x‖) * (1 / 2 : ℝ) ^ r := by
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, norm_smul]
  have hdr := norm_realPairDiagFunctional_apply_le hf_norm r x
  have hzr : ‖zExpVec r‖ ≤ 2 := norm_expVec_le _ _
  calc ‖realPairDiagFunctional f r x‖ * ‖zExpVec r‖
      ≤ ((10 * ‖x‖) * (1 / 2 : ℝ) ^ r) * 2 := by gcongr
    _ = (20 * ‖x‖) * (1 / 2 : ℝ) ^ r := by ring

private def realPairDiagAnalysisCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) : X →L[ℝ] Lp1C :=
  realGeomSeriesCLM (realPairDiagFunctional f)
    (fun r ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight (zExpVec r)).restrictScalars ℝ) 20
    (norm_realPairDiagAnalysis_term_le hf_norm)

private lemma realPairDiagAnalysisCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) (x : X) (m : ℕ) :
    realPairDiagAnalysisCLM f hf_norm x m =
      ∑' r : ℕ, realPairDiagFunctional f r x * zSeq r ^ m := by
  have hcomp : ((lpEvalCLM m).restrictScalars ℝ) (realPairDiagAnalysisCLM f hf_norm x) =
      ∑' r : ℕ, realPairDiagFunctional f r x * zSeq r ^ m := by
    rw [realPairDiagAnalysisCLM, realGeomSeriesCLM_apply,
      ((lpEvalCLM m).restrictScalars ℝ).map_tsum
        (summable_realGeomSeriesCLM _ _ 20 (norm_realPairDiagAnalysis_term_le hf_norm) x)]
    exact tsum_congr fun r ↦ by
      simp [ContinuousLinearMap.coe_restrictScalars', lpEvalCLM_apply, expVec_apply]
  simpa [lpEvalCLM_apply] using hcomp

private def realPairCoarseCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → StrongDual ℝ X) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5) : X →L[ℝ] Lp1C :=
  realPairEvenAnalysisCLM f hf_norm + realPairDiagAnalysisCLM f hf_norm

private lemma realPairCoarseCLM_injective {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℕ → StrongDual ℝ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hf_tot : ∀ x : X, (∀ n : ℕ, f n x = 0) → x = 0) :
    Function.Injective (realPairCoarseCLM f hf_norm) := by
  classical
  let J := realPairCoarseCLM f hf_norm
  intro x y hxy
  rw [← sub_eq_zero]
  let v : X := x - y
  have hJv : J v = 0 := by rw [map_sub, hxy, sub_self]
  let a : ℕ → ℂ := fun r ↦ realPairDiagFunctional f r v
  have ha_sum : Summable fun r : ℕ ↦ ‖a r‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun r ↦ norm_realPairDiagFunctional_apply_le hf_norm r v)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (10 * ‖v‖))
  have hJv_coord :
      ∀ m : ℕ, wEven m * pairDualCLM f (2 * (m + 1)) v + ∑' r : ℕ, a r * zSeq r ^ m = 0 :=
    fun m ↦ by
      have hm := congrArg (fun u : Lp1C ↦ u m) hJv
      simpa only [J, realPairCoarseCLM, add_apply, lp.coeFn_add, Pi.add_apply,
        realPairEvenAnalysisCLM_apply, realPairDiagAnalysisCLM_apply, lp.coeFn_zero,
        Pi.zero_apply] using hm
  have hdiag_bound : ∀ m : ℕ,
      ‖∑' r : ℕ, a r * zSeq r ^ m‖ ≤ (10 * ‖v‖) * (1 / 2 : ℝ) ^ (m * (m + 1) / 2) := fun m ↦ by
    rw [eq_neg_of_add_eq_zero_right (hJv_coord m), norm_neg, norm_mul, norm_wEven]
    have hfv := norm_pairDualCLM_apply_le hf_norm (2 * (m + 1)) v
    calc (1 / 2 : ℝ) ^ (m * (m + 1) / 2) * ‖pairDualCLM f (2 * (m + 1)) v‖
        ≤ (1 / 2 : ℝ) ^ (m * (m + 1) / 2) * (10 * ‖v‖) := by gcongr
      _ = (10 * ‖v‖) * (1 / 2 : ℝ) ^ (m * (m + 1) / 2) := by ring
  have ha_zero : ∀ r : ℕ, a r = 0 := by
    by_contra hnot
    push Not at hnot
    let r₀ : ℕ := Nat.find hnot
    have hr₀_ne : a r₀ ≠ 0 := Nat.find_spec hnot
    have hr₀_min : ∀ r < r₀, a r = 0 := fun r hr ↦ not_not.mp (Nat.find_min hnot hr)
    let ρ : ℝ := ‖zSeq r₀‖
    have hρ_pos : 0 < ρ := norm_zSeq_pos r₀
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hρ_pos)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have htail_sum : Summable fun d : ℕ ↦ ‖a (d + 1 + r₀)‖ :=
      ha_sum.comp_injective fun i j hij ↦ by omega
    let tailSum : ℝ := ∑' d : ℕ, ‖a (d + 1 + r₀)‖
    have htail_nonneg : 0 ≤ tailSum := tsum_nonneg fun _ ↦ norm_nonneg _
    let C : ℝ := 10 * ‖v‖ + tailSum + 1
    have hC_pos : 0 < C := by positivity
    have hbound_m : ∀ m : ℕ, 2 * N ≤ m → ‖a r₀‖ ≤ C * (1 / 2 : ℝ) ^ m := fun m hm ↦ by
      let g : ℕ → ℂ := fun r ↦ a r * zSeq r ^ m
      have hg_norm_sum : Summable fun r : ℕ ↦ ‖g r‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (norm_nonneg _) ((norm_zSeq_lt_half r).le.trans (by norm_num)))) ha_sum
      have hg_sum : Summable g := Summable.of_norm hg_norm_sum
      have hfin0 : ∑ r ∈ Finset.range r₀, g r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by simp [g, hr₀_min r (Finset.mem_range.mp hr)]
      have hsplit2 := (hg_sum.comp_injective (fun i j (hij : i + r₀ = j + r₀) ↦ by
        omega)).tsum_eq_zero_add
      simp only [Function.comp_apply, Nat.zero_add] at hsplit2
      have hlead : a r₀ * zSeq r₀ ^ m = (∑' r : ℕ, g r) - ∑' d : ℕ, g (d + 1 + r₀) := by
        rw [(hg_sum.sum_add_tsum_nat_add r₀).symm, hfin0, zero_add, hsplit2]; ring
      have hg_tail_norm : Summable fun d : ℕ ↦ ‖g (d + 1 + r₀)‖ :=
        hg_norm_sum.comp_injective fun i j hij ↦ by omega
      have htri_ineq : ‖a r₀‖ * ρ ^ m ≤ ‖∑' r : ℕ, g r‖ + ∑' d : ℕ, ‖g (d + 1 + r₀)‖ := by
        calc ‖a r₀‖ * ρ ^ m = ‖(∑' r : ℕ, g r) - ∑' d : ℕ, g (d + 1 + r₀)‖ := by
              rw [← hlead, norm_mul, norm_pow]
          _ ≤ ‖∑' r : ℕ, g r‖ + ‖∑' d : ℕ, g (d + 1 + r₀)‖ := norm_sub_le _ _
          _ ≤ ‖∑' r : ℕ, g r‖ + ∑' d : ℕ, ‖g (d + 1 + r₀)‖ := by
              gcongr; exact norm_tsum_le_tsum_norm hg_tail_norm
      have hterm2 : ∑' d : ℕ, ‖g (d + 1 + r₀)‖ ≤ tailSum * ((1 / 2 : ℝ) ^ m * ρ ^ m) := by
        have hle_each : ∀ d : ℕ,
            ‖g (d + 1 + r₀)‖ ≤ ‖a (d + 1 + r₀)‖ * ((1 / 2 : ℝ) ^ m * ρ ^ m) := fun d ↦ by
          rw [norm_mul, norm_pow]
          have hz_le : ‖zSeq (d + 1 + r₀)‖ ≤ (1 / 2 : ℝ) * ρ := by
            have h1 := norm_zSeq_add_le r₀ (d + 1)
            rw [show r₀ + (d + 1) = d + 1 + r₀ by omega] at h1
            have hpow : (1 / 2 : ℝ) ^ (d + 1) ≤ 1 / 2 := by
              simpa using pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
                (show 1 ≤ d + 1 by omega)
            exact h1.trans (mul_le_mul_of_nonneg_right hpow hρ_pos.le)
          exact mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (norm_nonneg _) hz_le m).trans_eq (mul_pow _ _ _)) (norm_nonneg _)
        exact (hg_tail_norm.tsum_le_tsum hle_each (htail_sum.mul_right _)).trans_eq
          (htail_sum.tsum_mul_right _)
      have hterm1 : ‖∑' r : ℕ, g r‖ ≤ (10 * ‖v‖) * ((1 / 2 : ℝ) ^ m * ρ ^ m) := by
        have hexp_ge : N * m ≤ m * (m + 1) / 2 := by
          have : 2 * (N * m) ≤ m * (m + 1) := by nlinarith
          omega
        have hpow1 : (1 / 2 : ℝ) ^ (m * (m + 1) / 2) ≤ (1 / 2 : ℝ) ^ m * ρ ^ m := by
          calc (1 / 2 : ℝ) ^ (m * (m + 1) / 2) ≤ (1 / 2 : ℝ) ^ (N * m) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
            _ = ((1 / 2 : ℝ) ^ N) ^ m := pow_mul _ _ _
            _ ≤ (ρ / 2) ^ m := pow_le_pow_left₀ (by positivity) hN.le m
            _ = (1 / 2 : ℝ) ^ m * ρ ^ m := by rw [div_eq_inv_mul, mul_pow, one_div]
        exact (hdiag_bound m).trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
      have hC_le : 10 * ‖v‖ + tailSum ≤ C := by dsimp [C]; linarith
      have hcomb : ‖a r₀‖ * ρ ^ m ≤ (C * (1 / 2 : ℝ) ^ m) * ρ ^ m := by
        calc ‖a r₀‖ * ρ ^ m ≤ (10 * ‖v‖ + tailSum) * ((1 / 2 : ℝ) ^ m * ρ ^ m) := by
              linarith [htri_ineq, add_le_add hterm1 hterm2]
          _ ≤ C * ((1 / 2 : ℝ) ^ m * ρ ^ m) := mul_le_mul_of_nonneg_right hC_le (by positivity)
          _ = (C * (1 / 2 : ℝ) ^ m) * ρ ^ m := by ring
      exact le_of_mul_le_mul_right hcomb (pow_pos hρ_pos m)
    obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one
      (div_pos (norm_pos_iff.mpr hr₀_ne) (by positivity : 0 < 2 * C))
      (show (1 / 2 : ℝ) < 1 by norm_num)
    let m := max (2 * N) m₁
    have hlt_m : C * (1 / 2 : ℝ) ^ m < ‖a r₀‖ / 2 := by
      calc C * (1 / 2 : ℝ) ^ m ≤ C * (1 / 2 : ℝ) ^ m₁ :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)) hC_pos.le
        _ < C * (‖a r₀‖ / (2 * C)) := mul_lt_mul_of_pos_left hm₁ hC_pos
        _ = ‖a r₀‖ / 2 := by field_simp [hC_pos.ne']
    have ha_pos : 0 < ‖a r₀‖ := norm_pos_iff.mpr hr₀_ne
    linarith [hbound_m m (le_max_left _ _), hlt_m, ha_pos]
  have hfodd : ∀ k : ℕ, pairDualCLM f (2 * k + 1) v = 0 := fun k ↦ by
    have hk := ha_zero (k + 1)
    simp only [a, realPairDiagFunctional_succ, smul_apply, smul_eq_zero] at hk
    exact hk.resolve_left (pow_ne_zero _ (by norm_num))
  have hfeven : ∀ k : ℕ, pairDualCLM f (2 * (k + 1)) v = 0 := fun k ↦ by
    have hk := hJv_coord k
    simp_rw [ha_zero, zero_mul, tsum_zero, add_zero, mul_eq_zero] at hk
    exact hk.resolve_left (wEven_ne_zero k)
  refine pairDualCLM_total hf_tot v fun m ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ha_zero 0
  · rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · rw [show m = 2 * ((m / 2 - 1) + 1) by omega]; exact hfeven (m / 2 - 1)
    · rw [show m = 2 * (m / 2) + 1 by omega]; exact hfodd (m / 2)

private lemma realPairCoarseCLM_odd_basis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {e : ℕ → X} {f : ℕ → StrongDual ℝ X} (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) (k : ℕ) (z : ℂ) :
    realPairCoarseCLM f hf_norm (pairVecCLM e (2 * k + 1) z) =
      ((1 / 2 : ℂ) ^ (k + 1) * z) • zExpVec (k + 1) := by
  have heven : realPairEvenAnalysisCLM f hf_norm (pairVecCLM e (2 * k + 1) z) = 0 := by
    ext m
    rw [realPairEvenAnalysisCLM_apply, pairDualCLM_pairVecCLM hbi (2 * (m + 1)) (2 * k + 1),
      ite_eq_right_iff.mpr (by omega), mul_zero, lp.coeFn_zero, Pi.zero_apply]
  have hdiag : realPairDiagAnalysisCLM f hf_norm (pairVecCLM e (2 * k + 1) z) =
      ((1 / 2 : ℂ) ^ (k + 1) * z) • zExpVec (k + 1) := by
    rw [realPairDiagAnalysisCLM, realGeomSeriesCLM_apply, tsum_eq_single (k + 1)]
    · simp only [realPairDiagFunctional_succ, pairDualCLM_pairVecCLM hbi (2 * k + 1) (2 * k + 1),
        ↓reduceIte, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_apply, Complex.real_smul, one_div]
      push_cast; rfl
    · intro r hr
      cases r with
      | zero =>
        simp [realPairDiagFunctional_zero, pairDualCLM_pairVecCLM hbi 0 (2 * k + 1)]
      | succ j =>
        have hj : j ≠ k := fun h ↦ hr (congrArg Nat.succ h)
        simp [realPairDiagFunctional_succ, pairDualCLM_pairVecCLM hbi (2 * j + 1) (2 * k + 1), hj]
  rw [realPairCoarseCLM, add_apply, heven, hdiag, zero_add]

private lemma dense_periodicPoints_realCoarseTopology {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) :
    @Dense X (TopologicalSpace.induced (realPairCoarseCLM f hf_norm) inferInstance)
      (periodicPoints
        (StronglyContinuousSemigroup.ofBounded (realPairGenCLM e f he_norm hf_norm))) := by
  let S := StronglyContinuousSemigroup.ofBounded (realPairGenCLM e f he_norm hf_norm)
  let J := realPairCoarseCLM f hf_norm
  have hper_basis : ∀ (k : ℕ) (z : ℂ), ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      S.realOperator ((10 : ℝ) ^ (m + 3)) (pairVecCLM e (2 * k + 1) z) =
        pairVecCLM e (2 * k + 1) z := fun k z ↦ by
    refine ⟨k, fun m hkm ↦ ?_⟩
    have ht : 0 ≤ (10 : ℝ) ^ (m + 3) := by positivity
    rw [realOperator_realPairGen_odd_basis he_norm hf_norm hbi k z ht]
    have hexp : (((10 : ℝ) ^ (m + 3) : ℝ) : ℂ) * (2 * zSeq (k + 1)) =
        ((10 ^ (m - k) : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [zSeq_succ]; push_cast
      rw [show (10 : ℂ) ^ (m + 3) = (10 : ℂ) ^ (m - k) * (10 : ℂ) ^ (k + 3) by
        rw [← pow_add, show m - k + (k + 3) = m + 3 by omega]]
      have hne : (10 : ℂ) ^ (k + 3) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [hne]
    rw [hexp, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  have hdense_img : Dense (J '' periodicPoints S) := by
    refine dense_span_zExpVec_succ.mono ?_
    intro y hy
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy
    obtain ⟨c, rfl⟩ := hy
    let N : ℕ := c.support.sup id
    let x : X := ∑ k ∈ c.support, pairVecCLM e (2 * k + 1) ((2 : ℂ) ^ (k + 1) * c k)
    refine ⟨x, ⟨(10 : ℝ) ^ (N + 3), by positivity, ?_⟩, ?_⟩
    · rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨N_k, hN_k⟩ := hper_basis k ((2 : ℂ) ^ (k + 1) * c k)
      have hk_le : k ≤ N := Finset.le_sup (f := id) hk
      rw [realOperator_realPairGen_odd_basis he_norm hf_norm hbi k _ (by positivity)]
      have hexp : (((10 : ℝ) ^ (N + 3) : ℝ) : ℂ) * (2 * zSeq (k + 1)) =
          ((10 ^ (N - k) : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [zSeq_succ]; push_cast
        rw [show (10 : ℂ) ^ (N + 3) = (10 : ℂ) ^ (N - k) * (10 : ℂ) ^ (k + 3) by
          rw [← pow_add, show N - k + (k + 3) = N + 3 by omega]]
        have hne : (10 : ℂ) ^ (k + 3) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hne]
      rw [hexp, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
    · rw [map_sum]
      dsimp only [Finsupp.sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [realPairCoarseCLM_odd_basis hf_norm hbi k ((2 : ℂ) ^ (k + 1) * c k)]
      have hfac : (1 / 2 : ℂ) ^ (k + 1) * ((2 : ℂ) ^ (k + 1) * c k) = c k := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      rw [hfac]
  rw [@dense_iff_inter_open X (TopologicalSpace.induced J inferInstance)]
  rintro U ⟨V, hV_open, rfl⟩ ⟨x₀, hx₀⟩
  obtain ⟨_, hyV, a, haA, rfl⟩ := hdense_img.inter_open_nonempty V hV_open ⟨J x₀, hx₀⟩
  exact ⟨a, hyV, haA⟩

private lemma summable_realPairEvenSynthesis_term {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (c : Lp1C) :
    Summable fun k : ℕ ↦ pairVecCLM e (2 * (k + 1)) (c k) := by
  have hc : Summable fun k : ℕ ↦ ‖c k‖ := by
    simpa using (memℓp_gen_iff (by norm_num)).mp c.2
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ 6 * ‖c k‖) (hc.mul_left 6) fun k ↦ ?_
  exact norm_pairVecCLM_apply_le he_norm (2 * (k + 1)) (c k)

private def realPairEvenSynthesisCLM {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : ℕ → X) (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) : Lp1C →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑' k : ℕ, pairVecCLM e (2 * (k + 1)) (c k)
      map_add' := fun c d ↦ by
        rw [← (summable_realPairEvenSynthesis_term he_norm c).tsum_add
          (summable_realPairEvenSynthesis_term he_norm d)]
        exact tsum_congr fun k ↦ by rw [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun r c ↦ by
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        have hpull : (fun k : ℕ ↦ pairVecCLM e (2 * (k + 1)) (r • c k)) =
            fun k : ℕ ↦ r • pairVecCLM e (2 * (k + 1)) (c k) := by
          ext k; exact map_smul _ r (c k)
        rw [hpull, (summable_realPairEvenSynthesis_term he_norm c).tsum_const_smul r] }
    6 fun c ↦ by
      have hc : Summable fun k : ℕ ↦ ‖c k‖ := by
        simpa using (memℓp_gen_iff (by norm_num)).mp c.2
      have hle : ∀ k : ℕ, ‖pairVecCLM e (2 * (k + 1)) (c k)‖ ≤ 6 * ‖c k‖ := fun k ↦
        norm_pairVecCLM_apply_le he_norm (2 * (k + 1)) (c k)
      have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hc.mul_left 6)
      have hnorm : ‖c‖ = ∑' k : ℕ, ‖c k‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num)]
        simp
      calc ‖∑' k : ℕ, pairVecCLM e (2 * (k + 1)) (c k)‖
          ≤ ∑' k : ℕ, ‖pairVecCLM e (2 * (k + 1)) (c k)‖ := norm_tsum_le_tsum_norm hsum
        _ ≤ ∑' k : ℕ, 6 * ‖c k‖ := hsum.tsum_le_tsum hle (hc.mul_left 6)
        _ = 6 * ‖c‖ := by rw [hc.tsum_mul_left, hnorm]

private lemma realPairEvenSynthesisCLM_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (e : ℕ → X) (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (c : Lp1C) :
    realPairEvenSynthesisCLM e he_norm c = ∑' k : ℕ, pairVecCLM e (2 * (k + 1)) (c k) :=
  rfl

private lemma intertwine_realOperator_realPairGen {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) {t : ℝ} (ht : 0 ≤ t) (c : Lp1C) :
    realPairCoarseCLM f hf_norm
        ((StronglyContinuousSemigroup.ofBounded (realPairGenCLM e f he_norm hf_norm)).realOperator t
          (realPairEvenSynthesisCLM e he_norm c)) =
      (NormedSpace.exp (((2 * t : ℝ) : ℂ) • Dynamics.lpOneBackwardShift))
        (evenWeightCLM c) := by
  let E := realPairEvenSynthesisCLM e he_norm
  let G := realPairGenCLM e f he_norm hf_norm
  let J := realPairCoarseCLM f hf_norm
  have hf0 : ∀ u : Lp1C, pairDualCLM f 0 (E u) = 0 := fun u ↦ by
    rw [realPairEvenSynthesisCLM_apply,
      (pairDualCLM f 0).map_tsum (summable_realPairEvenSynthesis_term he_norm u)]
    have h0 : ∀ k : ℕ, pairDualCLM f 0 (pairVecCLM e (2 * (k + 1)) (u k)) = 0 := fun k ↦ by
      rw [pairDualCLM_pairVecCLM hbi 0 (2 * (k + 1)), ite_eq_right_iff.mpr (by omega)]
    simp_rw [h0]; exact tsum_zero
  have hfodd : ∀ (u : Lp1C) (m : ℕ), pairDualCLM f (2 * m + 1) (E u) = 0 := fun u m ↦ by
    rw [realPairEvenSynthesisCLM_apply,
      (pairDualCLM f (2 * m + 1)).map_tsum (summable_realPairEvenSynthesis_term he_norm u)]
    have h0 : ∀ k : ℕ, pairDualCLM f (2 * m + 1) (pairVecCLM e (2 * (k + 1)) (u k)) = 0 :=
      fun k ↦ by
        rw [pairDualCLM_pairVecCLM hbi (2 * m + 1) (2 * (k + 1)), ite_eq_right_iff.mpr (by omega)]
    simp_rw [h0]; exact tsum_zero
  have hfeven : ∀ (u : Lp1C) (m : ℕ), pairDualCLM f (2 * (m + 1)) (E u) = u m := fun u m ↦ by
    rw [realPairEvenSynthesisCLM_apply,
      (pairDualCLM f (2 * (m + 1))).map_tsum (summable_realPairEvenSynthesis_term he_norm u),
      tsum_eq_single m]
    · simp [pairDualCLM_pairVecCLM hbi (2 * (m + 1)) (2 * (m + 1))]
    · intro k hkm
      rw [pairDualCLM_pairVecCLM hbi (2 * (m + 1)) (2 * (k + 1)), ite_eq_right_iff.mpr (by omega)]
  have hJE : ∀ u : Lp1C, J (E u) = evenWeightCLM u := fun u ↦ by
    ext m
    simp only [J, realPairCoarseCLM, add_apply, lp.coeFn_add, Pi.add_apply,
      realPairEvenAnalysisCLM_apply, realPairDiagAnalysisCLM_apply, hfeven u m,
      evenWeightCLM_apply]
    have h0 : ∀ r : ℕ, realPairDiagFunctional f r (E u) * zSeq r ^ m = 0 := fun r ↦ by
      cases r with
      | zero => simp [realPairDiagFunctional_zero, hf0 u]
      | succ k => simp [realPairDiagFunctional_succ, hfodd u k]
    simp_rw [h0, tsum_zero, add_zero]
  have hGE : ∀ u : Lp1C, G (E u) = E (halfShiftCLM u) := fun u ↦ by
    have hodd0 : realPairOddDiagCLM e f he_norm hf_norm (E u) = 0 := by
      rw [realPairOddDiagCLM_apply]
      simp_rw [hfodd u, mul_zero, map_zero, tsum_zero]
    have heven_eq : realPairEvenShiftCLM e f he_norm hf_norm (E u) = E (halfShiftCLM u) := by
      rw [realPairEvenShiftCLM_apply, realPairEvenSynthesisCLM_apply e he_norm (halfShiftCLM u)]
      refine tsum_congr fun k ↦ ?_
      rw [hfeven u (k + 1), halfShiftCLM_apply]
    rw [realPairGenCLM_apply, hf0 u, mul_zero, map_zero, zero_add, hodd0, zero_add, heven_eq]
  have hDB : ∀ u : Lp1C,
      evenWeightCLM (halfShiftCLM u) =
        ((2 : ℂ) • Dynamics.lpOneBackwardShift) (evenWeightCLM u) := fun u ↦ by
    ext k
    simp only [evenWeightCLM_apply, halfShiftCLM_apply, smul_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Dynamics.lpOneBackwardShift_apply]
    rw [← mul_assoc, wEven_shift_rel k, mul_assoc]
  have hpow : ∀ (n : ℕ) (u : Lp1C),
      J ((G ^ n) (E u)) =
        (((2 : ℂ) • Dynamics.lpOneBackwardShift) ^ n) (evenWeightCLM u) := fun n ↦ by
    induction n with
    | zero => intro u; simp [ContinuousLinearMap.one_def, hJE u]
    | succ n ih =>
      intro u
      rw [pow_succ, mul_apply_eq_comp, hGE u, ih (halfShiftCLM u), hDB u,
        ← mul_apply_eq_comp, ← pow_succ]
  rw [StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg G ht]
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • G)).map
    (ContinuousLinearMap.apply ℝ X (E c))
    (ContinuousLinearMap.apply ℝ X (E c)).continuous).map J J.continuous
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
    (((2 * t : ℝ) : ℂ) • Dynamics.lpOneBackwardShift)).map
    (ContinuousLinearMap.apply ℂ Lp1C (evenWeightCLM c))
    (ContinuousLinearMap.apply ℂ Lp1C (evenWeightCLM c)).continuous
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, map_smul]
  rw [smul_pow, smul_apply, map_smul, hpow n c, clm_smul_pow_apply, clm_smul_pow_apply,
    ← algebraMap_smul ℂ (t ^ n), ← algebraMap_smul ℂ ((n.factorial : ℝ)⁻¹),
    smul_smul, smul_smul, smul_smul, Complex.coe_algebraMap]
  congr 1
  push_cast
  ring

private lemma isTopologicallyHypercyclic_realCoarseTopology {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {e : ℕ → X} {f : ℕ → StrongDual ℝ X}
    (he_norm : ∀ n : ℕ, ‖e n‖ ≤ 3) (hf_norm : ∀ n : ℕ, ‖f n‖ ≤ 5)
    (hbi : ∀ i j : ℕ, f i (e j) = if i = j then 1 else 0) :
    IsTopologicallyHypercyclic
      (TopologicalSpace.induced (realPairCoarseCLM f hf_norm) inferInstance)
      (StronglyContinuousSemigroup.ofBounded (realPairGenCLM e f he_norm hf_norm)) := by
  let J := realPairCoarseCLM f hf_norm
  let S := StronglyContinuousSemigroup.ofBounded (realPairGenCLM e f he_norm hf_norm)
  let B := Dynamics.lpOneBackwardShift
  have : TopologicalSpace.SeparableSpace Lp1C := Dynamics.separableSpace_lpOne
  obtain ⟨b, hb_cnt, hb_no_empty, hb_basis⟩ := TopologicalSpace.exists_countable_basis Lp1C
  have : Countable b := hb_cnt.to_subtype
  let U : b → Set Lp1C := fun V ↦
    {c : Lp1C | ∃ t : ℝ, 0 ≤ t ∧
      (NormedSpace.exp (((2 * t : ℝ) : ℂ) • B)) (evenWeightCLM c) ∈ (V : Set Lp1C)}
  have hU_open : ∀ V : b, IsOpen (U V) := fun V ↦ by
    have heq : U V = ⋃ t : {t : ℝ // 0 ≤ t},
        (((NormedSpace.exp (((2 * t.1 : ℝ) : ℂ) • B)).comp evenWeightCLM) ⁻¹' (V : Set Lp1C)) := by
      ext c; simp [U]
    rw [heq]
    exact isOpen_iUnion fun t ↦
      (hb_basis.isOpen V.2).preimage
        ((NormedSpace.exp (((2 * t.1 : ℝ) : ℂ) • B)).comp evenWeightCLM).continuous
  have hU_dense : ∀ V : b, Dense (U V) := fun V ↦
    dense_weighted_exp_preimage (hb_basis.isOpen V.2)
      (Set.nonempty_iff_ne_empty.mpr fun h0 ↦ hb_no_empty (h0 ▸ V.2))
  obtain ⟨cStar, hcStar⟩ := (dense_iInter_of_isOpen hU_open hU_dense).nonempty
  refine ⟨realPairEvenSynthesisCLM e he_norm cStar, ?_⟩
  rw [@dense_iff_inter_open X (TopologicalSpace.induced J inferInstance)]
  rintro W ⟨W₀, hW₀_open, rfl⟩ ⟨x₀, hx₀⟩
  obtain ⟨V₀, hV₀_b, hJx₀_V₀, hV₀_sub⟩ :=
    hb_basis.mem_nhds_iff.mp (hW₀_open.mem_nhds hx₀)
  obtain ⟨t, ht, ht_mem⟩ := Set.mem_iInter.mp hcStar ⟨V₀, hV₀_b⟩
  refine ⟨S.realOperator t (realPairEvenSynthesisCLM e he_norm cStar), ?_, t, ht, rfl⟩
  change J (S.realOperator t (realPairEvenSynthesisCLM e he_norm cStar)) ∈ W₀
  rw [intertwine_realOperator_realPairGen he_norm hf_norm hbi ht cStar]
  exact hV₀_sub ht_mem

end RealCoarseAndIntertwine

/-! ### Section 3.2 & 6.1: Topology Sensitivity on Real Infinite-Dimensional Banach Spaces -/

section RealTopologySensitive

/-- **Topology sensitivity of Devaney chaos on arbitrary infinite-dimensional separable real
Banach spaces (`thm:topology_sensitive`)**: every infinite-dimensional separable real Banach space
`X` admits a bounded linear generator `G : X →L[ℝ] X` and a strictly coarser Hausdorff locally
convex vector topology `τ` on `X` such that `exp(t G)` is `τ`-Devaney chaotic while failing to be
hypercyclic, failing to have dense periodic points, and failing to be Devaney chaotic in the norm
topology. -/
theorem exists_topology_sensitive_devaney_real_banach (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (hX : ¬ FiniteDimensional ℝ X) :
    ∃ G : X →L[ℝ] X,
      let S := StronglyContinuousSemigroup.ofBounded G
      ∃ τ : TopologicalSpace X,
        UniformSpace.toTopologicalSpace < τ ∧
        @T2Space X τ ∧
        @IsTopologicalAddGroup X τ _ ∧
        @ContinuousSMul ℝ X _ _ τ ∧
        @LocallyConvexSpace ℝ X _ _ _ _ τ ∧
        IsTopologicallyDevaneyChaotic τ S ∧
        ¬ IsHypercyclicSemigroup S ∧
        ¬ @Dense X UniformSpace.toTopologicalSpace (periodicPoints S) ∧
        ¬ IsDevaneyChaoticSemigroup S := by
  obtain ⟨e, f, he_norm, hf_norm, hbi, _, hf_tot⟩ := exists_bounded_markushevich_basis ℝ X hX
  let G := realPairGenCLM e f he_norm hf_norm
  let J := realPairCoarseCLM f hf_norm
  let J_rlin : X →ₗ[ℝ] Lp1C := J.toLinearMap
  have hJ_inj : Function.Injective J_rlin := realPairCoarseCLM_injective hf_norm hf_tot
  have hle : (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤
      TopologicalSpace.induced J_rlin inferInstance :=
    continuous_iff_le_induced.mp J.continuous
  have hhc_tau : IsTopologicallyHypercyclic
      (TopologicalSpace.induced J_rlin inferInstance) (StronglyContinuousSemigroup.ofBounded G) :=
    isTopologicallyHypercyclic_realCoarseTopology he_norm hf_norm hbi
  have hper_tau : @Dense X (TopologicalSpace.induced J_rlin inferInstance)
      (periodicPoints (StronglyContinuousSemigroup.ofBounded G)) :=
    dense_periodicPoints_realCoarseTopology he_norm hf_norm hbi
  have hnot_hc : ¬ IsHypercyclicSemigroup (StronglyContinuousSemigroup.ofBounded G) :=
    not_isHypercyclic_realPairGen he_norm hf_norm hbi
  have hnot_per : ¬ Dense (periodicPoints (StronglyContinuousSemigroup.ofBounded G)) :=
    not_dense_periodicPoints_realPairGen he_norm hf_norm hbi
  have hlt : (UniformSpace.toTopologicalSpace : TopologicalSpace X) <
      TopologicalSpace.induced J_rlin inferInstance :=
    lt_of_le_of_ne hle fun heq ↦ hnot_per (by rw [← heq] at hper_tau; exact hper_tau)
  have ht2 : @T2Space X (TopologicalSpace.induced J_rlin inferInstance) := by
    let _ : TopologicalSpace X := TopologicalSpace.induced J_rlin inferInstance
    exact (Topology.IsEmbedding.mk ⟨rfl⟩ hJ_inj).t2Space
  have hgrp : @IsTopologicalAddGroup X (TopologicalSpace.induced J_rlin inferInstance) _ := by
    let _ : TopologicalSpace X := TopologicalSpace.induced J_rlin inferInstance
    exact Topology.IsInducing.isTopologicalAddGroup J_rlin.toAddMonoidHom ⟨rfl⟩
  have hsmul : @ContinuousSMul ℝ X _ _ (TopologicalSpace.induced J_rlin inferInstance) := by
    let _ : TopologicalSpace X := TopologicalSpace.induced J_rlin inferInstance
    exact Topology.IsInducing.continuousSMul (g := J_rlin) (f := id) ⟨rfl⟩ continuous_id
      (fun {c x} ↦ map_smul J_rlin c x)
  have hlc : @LocallyConvexSpace ℝ X _ _ _ _
      (TopologicalSpace.induced J_rlin inferInstance) := by
    let _ : TopologicalSpace X := TopologicalSpace.induced J_rlin inferInstance
    have : LocallyConvexSpace ℝ Lp1C := (norm_withSeminorms ℝ Lp1C).toLocallyConvexSpace
    exact Topology.IsInducing.locallyConvexSpace (f := J_rlin) ⟨rfl⟩
  exact ⟨G, TopologicalSpace.induced J_rlin inferInstance, hlt, ht2, hgrp, hsmul, hlc,
    ⟨hhc_tau, hper_tau⟩, hnot_hc, hnot_per, fun hdev ↦ hnot_hc hdev.1⟩

/-- **Devaney chaos is not intrinsic to the linear evolution alone (`cor:not_intrinsic`)**: on any
infinite-dimensional separable real Banach space `X`, there exist a $C_0$-semigroup `S` and two
comparable Hausdorff locally convex topologies `τ₁ < τ₂` on `X` such that `S` is `τ₂`-Devaney
chaotic but not `τ₁`-Devaney chaotic. -/
theorem devaney_chaos_not_intrinsic_real (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] (hX : ¬ FiniteDimensional ℝ X) :
    ∃ (S : StronglyContinuousSemigroup X) (τ₁ τ₂ : TopologicalSpace X),
      τ₁ < τ₂ ∧
      @T2Space X τ₁ ∧ @IsTopologicalAddGroup X τ₁ _ ∧
      @ContinuousSMul ℝ X _ _ τ₁ ∧ @LocallyConvexSpace ℝ X _ _ _ _ τ₁ ∧
      @T2Space X τ₂ ∧ @IsTopologicalAddGroup X τ₂ _ ∧
      @ContinuousSMul ℝ X _ _ τ₂ ∧ @LocallyConvexSpace ℝ X _ _ _ _ τ₂ ∧
      IsTopologicallyDevaneyChaotic τ₂ S ∧ ¬ IsTopologicallyDevaneyChaotic τ₁ S := by
  have hlc_norm : LocallyConvexSpace ℝ X := (norm_withSeminorms ℝ X).toLocallyConvexSpace
  have ht2_norm : T2Space X := inferInstance
  have hgrp_norm : IsTopologicalAddGroup X := inferInstance
  have hsmul_norm : ContinuousSMul ℝ X := inferInstance
  obtain ⟨G, hG⟩ := exists_topology_sensitive_devaney_real_banach X hX
  let S := StronglyContinuousSemigroup.ofBounded G
  obtain ⟨τ, hlt, ht2, hgrp, hsmul, hlc, hdev_tau, _, _, hnot_dev⟩ := hG
  exact ⟨S, UniformSpace.toTopologicalSpace, τ, hlt,
    ht2_norm, hgrp_norm, hsmul_norm, hlc_norm,
    ht2, hgrp, hsmul, hlc, hdev_tau, hnot_dev⟩

end RealTopologySensitive

end Papers.arxiv_2602_11009

end
