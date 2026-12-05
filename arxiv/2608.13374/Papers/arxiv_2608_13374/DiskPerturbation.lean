module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Niles-Weed, Jacob Shkrob, "Nearly
   sharp comparison results for sliced and max-sliced Wasserstein distances",
   arXiv:2608.13374 (v1), https://arxiv.org/abs/2608.13374. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Disk Measures, One-Dimensional Mixtures, and Projected Perturbation Bounds

This module formalizes the one-dimensional moment-vanishing weight function $g$, the $(d - 1)$-disk
probability measure $\lambda_{(u, z, r)}$, its Hausdorff-measure and linear-isometry pushforward
characterizations, non-parallel hyperplane nullity, and its exact one-dimensional marginal density
$f_1(t) = c_d (1 - t^2)_+^{3d/2}$ for `arXiv:2608.13374v1`.

## Main declarations

- `IsMomentWeight`, `exists_isMomentWeight`: smooth weight functions
  supported in $(-1, 1)$ with unit mass, vanishing moments of orders $1, \dots, d + 1$, and
  strictly positive first absolute moment.
- `diskSet`, `diskMeasure`: shifted $(d - 1)$-dimensional disk
  $D(u, z, r)$ and canonical $(1 - \|y - z\|^2 / r^2)_+^{d + 1}$-weighted probability measure
  $\lambda_{(u, z, r)}$, with Hausdorff-measure and orthonormal-basis pushforward descriptions.
- `diskMarginalConst`, `diskMarginalDensity`, `diskMeasure_map_inner_eq_withDensity`: exact
  one-dimensional marginal density $f_1(t) = c_d (1 - t^2)_+^{3d / 2}$ along any unit direction
  orthogonal to $u$.

## Source correspondence

- Section 2.2 (`\label{sec:sharp_prelim}`), Eq. `\label{eq: g constr}`: `IsMomentWeight`,
  `exists_isMomentWeight`.
- Section 2.2, shifted disk $D(u, z, r)$, disk probability measure $\lambda_{(u, z, r)}$, and
  in-plane marginal density $f_1(t) = c_d (1 - t^2)_+^{3d / 2}$: `diskSet`, `diskMeasure`,
  `isProbabilityMeasure_diskMeasure`, `diskMeasure_compl_diskSet_eq_zero`,
  `diskMeasure_eq_map_zero_one`, `diskMeasure_eq_map_linearIsometry`,
  `diskMeasure_eq_smul_withDensity_euclideanHausdorffMeasure`,
  `diskMeasure_inter_nonparallel_eq_zero`, `diskMarginalConst`, `diskMarginalDensity`,
  `diskMeasure_map_inner_eq_withDensity`.

-/

@[expose] public section

noncomputable section

open MeasureTheory Module Polynomial Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_13374

section MomentWeight

/-- Smooth moment-vanishing weight function $g \in C_c^\infty((-1, 1))$ satisfying
$\int_{-1}^1 g(s)\,ds = 1$, $\int_{-1}^1 s^j g(s)\,ds = 0$ for $1 \le j \le d + 1$, and
$\int_{-1}^1 |s| g(s)\,ds > 0$. -/
def IsMomentWeight (d : ℕ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧
    Function.support g ⊆ Set.Ioo (-1 : ℝ) 1 ∧
    (∫ s in Set.Icc (-1 : ℝ) 1, g s = 1) ∧
    (∀ j ∈ Finset.Icc 1 (d + 1), ∫ s in Set.Icc (-1 : ℝ) 1, s ^ j * g s = 0) ∧
    (0 < ∫ s in Set.Icc (-1 : ℝ) 1, |s| * g s)

theorem isMomentWeight_def (d : ℕ) (g : ℝ → ℝ) :
    IsMomentWeight d g ↔
      ContDiff ℝ (⊤ : ℕ∞) g ∧
        Function.support g ⊆ Set.Ioo (-1 : ℝ) 1 ∧
        (∫ s in Set.Icc (-1 : ℝ) 1, g s = 1) ∧
        (∀ j ∈ Finset.Icc 1 (d + 1), ∫ s in Set.Icc (-1 : ℝ) 1, s ^ j * g s = 0) ∧
        (0 < ∫ s in Set.Icc (-1 : ℝ) 1, |s| * g s) := by
  rfl

@[simp, grind =]
theorem isMomentWeight_iff {d : ℕ} {g : ℝ → ℝ} :
    IsMomentWeight d g ↔
      ContDiff ℝ (⊤ : ℕ∞) g ∧
        Function.support g ⊆ Set.Ioo (-1 : ℝ) 1 ∧
        (∫ s in Set.Icc (-1 : ℝ) 1, g s = 1) ∧
        (∀ j ∈ Finset.Icc 1 (d + 1), ∫ s in Set.Icc (-1 : ℝ) 1, s ^ j * g s = 0) ∧
        (0 < ∫ s in Set.Icc (-1 : ℝ) 1, |s| * g s) := by
  rfl

/-- Smoothness of a moment-vanishing weight function. -/
theorem IsMomentWeight.contDiff {d : ℕ} {g : ℝ → ℝ} (hg : IsMomentWeight d g) :
    ContDiff ℝ (⊤ : ℕ∞) g :=
  hg.1

/-- Continuity of a moment-vanishing weight function. -/
theorem IsMomentWeight.continuous {d : ℕ} {g : ℝ → ℝ} (hg : IsMomentWeight d g) :
    Continuous g :=
  hg.contDiff.continuous

/-- Support inclusion $\mathrm{supp}(g) \subseteq (-1, 1)$ of a moment-vanishing weight function. -/
theorem IsMomentWeight.support_subset {d : ℕ} {g : ℝ → ℝ} (hg : IsMomentWeight d g) :
    Function.support g ⊆ Set.Ioo (-1 : ℝ) 1 :=
  hg.2.1

/-- Compact support of a moment-vanishing weight function. -/
theorem IsMomentWeight.hasCompactSupport {d : ℕ} {g : ℝ → ℝ} (hg : IsMomentWeight d g) :
    HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  exact hg.support_subset.trans Ioo_subset_Icc_self

/-- Unit-mass normalization $\int_{-1}^1 g(s)\,ds = 1$. -/
theorem IsMomentWeight.integral_eq_one {d : ℕ} {g : ℝ → ℝ} (hg : IsMomentWeight d g) :
    ∫ s in Set.Icc (-1 : ℝ) 1, g s = 1 :=
  hg.2.2.1

/-- Vanishing of polynomial moments $\int_{-1}^1 s^j g(s)\,ds = 0$ for $1 \le j \le d + 1$. -/
theorem IsMomentWeight.integral_pow_mul_eq_zero {d : ℕ} {g : ℝ → ℝ} (hg : IsMomentWeight d g)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (d + 1)) :
    ∫ s in Set.Icc (-1 : ℝ) 1, s ^ j * g s = 0 :=
  hg.2.2.2.1 j hj

/-- Positivity of the first absolute moment $\int_{-1}^1 |s| g(s)\,ds > 0$. -/
theorem IsMomentWeight.integral_abs_mul_pos {d : ℕ} {g : ℝ → ℝ} (hg : IsMomentWeight d g) :
    0 < ∫ s in Set.Icc (-1 : ℝ) 1, |s| * g s :=
  hg.2.2.2.2

/-- Integrability of a moment-vanishing weight function on $[-1, 1]$. -/
theorem IsMomentWeight.integrableOn_Icc {d : ℕ} {g : ℝ → ℝ} (hg : IsMomentWeight d g) :
    IntegrableOn g (Set.Icc (-1 : ℝ) 1) :=
  hg.continuous.integrableOn_Icc

/-- Global integrability of a moment-vanishing weight function on $\mathbb{R}$. -/
theorem IsMomentWeight.integrable {d : ℕ} {g : ℝ → ℝ} (hg : IsMomentWeight d g) :
    Integrable g :=
  hg.continuous.integrable_of_hasCompactSupport hg.hasCompactSupport

private def smoothUnitSupportSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | ContDiff ℝ (⊤ : ℕ∞) g ∧ Function.support g ⊆ Set.Ioo (-1 : ℝ) 1}
  zero_mem' := ⟨contDiff_const, by simp⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1,
    (Function.support_add f g).trans (union_subset hf.2 hg.2)⟩
  smul_mem' c {f} hf := ⟨hf.1.const_smul c, fun s hs ↦ by
    refine hf.2 ?_
    rw [Function.mem_support] at hs ⊢
    intro h0
    exact hs (by simp [Pi.smul_apply, h0])⟩

private lemma mem_smoothUnitSupportSubmodule {f : ℝ → ℝ} :
    f ∈ smoothUnitSupportSubmodule ↔
      ContDiff ℝ (⊤ : ℕ∞) f ∧ Function.support f ⊆ Set.Ioo (-1 : ℝ) 1 :=
  Iff.rfl

private def momentBasisFun (d : ℕ) (i : Fin (d + 3)) (s : ℝ) : ℝ :=
  if i.1 < d + 2 then s ^ i.1 else |s|

@[fun_prop]
private lemma continuous_momentBasisFun (d : ℕ) (i : Fin (d + 3)) :
    Continuous (momentBasisFun d i) := by
  unfold momentBasisFun
  split_ifs
  · exact continuous_pow i.1
  · exact continuous_abs

private def momentEvalLinearMap (d : ℕ) :
    smoothUnitSupportSubmodule →ₗ[ℝ] (Fin (d + 3) → ℝ) where
  toFun g i := ∫ s in Set.Icc (-1 : ℝ) 1, momentBasisFun d i s * g.1 s
  map_add' f g := by
    ext i
    have hf : IntegrableOn (fun s ↦ momentBasisFun d i s * f.1 s) (Set.Icc (-1 : ℝ) 1) :=
      ((continuous_momentBasisFun d i).mul
        (mem_smoothUnitSupportSubmodule.mp f.2).1.continuous).integrableOn_Icc
    have hg : IntegrableOn (fun s ↦ momentBasisFun d i s * g.1 s) (Set.Icc (-1 : ℝ) 1) :=
      ((continuous_momentBasisFun d i).mul
        (mem_smoothUnitSupportSubmodule.mp g.2).1.continuous).integrableOn_Icc
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add hf hg
  map_smul' c f := by
    ext i
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hcongr : (fun s ↦ momentBasisFun d i s * (c * f.1 s)) =
        fun s ↦ c * (momentBasisFun d i s * f.1 s) := by
      ext s; ring
    rw [hcongr, integral_const_mul]

private lemma eq_zero_of_forall_Ioo_sum_momentBasisFun_eq_zero {d : ℕ}
    {a : Fin (d + 3) → ℝ}
    (h : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, ∑ i : Fin (d + 3), a i * momentBasisFun d i s = 0) :
    a = 0 := by
  let lastIdx : Fin (d + 3) := Fin.last (d + 2)
  let P : ℝ[X] :=
    (∑ j : Fin (d + 2), Polynomial.C (a j.castSucc) * Polynomial.X ^ j.1) +
      Polynomial.C (a lastIdx) * Polynomial.X
  have hsum_eq : ∀ s : ℝ, ∑ i : Fin (d + 3), a i * momentBasisFun d i s =
      (∑ j : Fin (d + 2), a j.castSucc * s ^ j.1) + a lastIdx * |s| := by
    intro s
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [momentBasisFun, Fin.val_castSucc]
    · simp [momentBasisFun, lastIdx]
  have hP_eval : ∀ s ∈ Set.Ioo (0 : ℝ) 1, P.eval s = 0 := by
    intro s hs
    have hs' : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    have habs : |s| = s := abs_of_pos hs.1
    have h0 := h s hs'
    rw [hsum_eq, habs] at h0
    have heval : P.eval s = (∑ j : Fin (d + 2), a j.castSucc * s ^ j.1) + a lastIdx * s := by
      simp [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_finsetSum]
    exact heval.trans h0
  have hP_zero : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P ?_
    exact (Set.Ioo_infinite zero_lt_one).mono fun s hs ↦ hP_eval s hs
  have hcoeff : ∀ k : ℕ, (∑ j : Fin (d + 2), if j.1 = k then a j.castSucc else 0) +
      (if k = 1 then a lastIdx else 0) = 0 := by
    intro k
    have hc := congr_arg (fun q : ℝ[X] ↦ q.coeff k) hP_zero
    simpa [P, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      eq_comm] using hc
  have ha0 : a ⟨0, by omega⟩ = 0 := by
    have h0 := hcoeff 0
    have hsum0 : (∑ j : Fin (d + 2), if j.1 = 0 then a j.castSucc else 0) = a ⟨0, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro j _ hj
        have : j.1 ≠ 0 := fun hval ↦ hj (Fin.ext hval)
        simp [this]
      · simp
    simpa [hsum0] using h0
  have ha1_add : a ⟨1, by omega⟩ + a lastIdx = 0 := by
    have h1 := hcoeff 1
    have hsum1 : (∑ j : Fin (d + 2), if j.1 = 1 then a j.castSucc else 0) = a ⟨1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · simp
      · intro j _ hj
        have : j.1 ≠ 1 := fun hval ↦ hj (Fin.ext hval)
        simp [this]
      · simp
    simpa [hsum1] using h1
  have ha_ge : ∀ (j : Fin (d + 2)), 2 ≤ j.1 → a j.castSucc = 0 := by
    intro j hj2
    have hj := hcoeff j.1
    have hsumj : (∑ m : Fin (d + 2), if m.1 = j.1 then a m.castSucc else 0) = a j.castSucc := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm
        have : m.1 ≠ j.1 := fun hval ↦ hm (Fin.ext hval)
        simp [this]
      · simp
    have hjne1 : j.1 ≠ 1 := by omega
    simpa [hsumj, hjne1] using hj
  have hneg : a ⟨1, by omega⟩ - a lastIdx = 0 := by
    have hmem : (-1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    have h0 := h (-1 / 2) hmem
    rw [hsum_eq] at h0
    have hsplit : ∑ j : Fin (d + 2), a j.castSucc * (-1 / 2 : ℝ) ^ j.1 =
        a ⟨0, by omega⟩ + a ⟨1, by omega⟩ * (-1 / 2) := by
      have hcongr : ∀ j : Fin (d + 2),
          a j.castSucc * (-1 / 2 : ℝ) ^ j.1 =
            (if j.1 = 0 then a ⟨0, by omega⟩ else 0) +
              (if j.1 = 1 then a ⟨1, by omega⟩ * (-1 / 2) else 0) := by
        intro j
        rcases lt_trichotomy j.1 1 with hj0 | hj1 | hj2
        · have hj0' : j.1 = 0 := by omega
          have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0'
          rw [hjeq]
          simp
        · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
          rw [hjeq]
          simp
        · have hj_two : 2 ≤ j.1 := by omega
          have hne0 : j.1 ≠ 0 := by omega
          have hne1 : j.1 ≠ 1 := by omega
          simp [ha_ge j hj_two, hne0, hne1]
      simp_rw [hcongr, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro j _ hj
          have : j.1 ≠ 0 := fun hval ↦ hj (Fin.ext hval)
          simp [this]
        · simp
      · rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · simp
        · intro j _ hj
          have : j.1 ≠ 1 := fun hval ↦ hj (Fin.ext hval)
          simp [this]
        · simp
    have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [hsplit, ha0, zero_add, habs] at h0
    linarith
  have ha1 : a ⟨1, by omega⟩ = 0 := by linarith
  have halast : a lastIdx = 0 := by linarith
  ext i
  simp only [Pi.zero_apply]
  by_cases hi : i.1 < d + 2
  · let j : Fin (d + 2) := ⟨i.1, hi⟩
    have hij : j.castSucc = i := Fin.ext (by simp [j])
    rw [← hij]
    rcases lt_trichotomy j.1 1 with hj0 | hj1 | hj2
    · have hj0' : j.1 = 0 := by omega
      have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0'
      rw [hjeq]
      exact ha0
    · have hjeq : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hjeq]
      exact ha1
    · exact ha_ge j (by omega)
  · have hilast : i = lastIdx := Fin.ext (by simp [lastIdx]; omega)
    exact hilast ▸ halast

private lemma exists_smooth_bump_integral_pos {h : ℝ → ℝ} (hh : Continuous h)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (-1 : ℝ) 1) (hpos : 0 < h s₀) :
    ∃ g : smoothUnitSupportSubmodule, 0 < ∫ s in Set.Icc (-1 : ℝ) 1, h s * g.1 s := by
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) 1 ∩ {s | h s₀ / 2 < h s}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const hh)
  have hmem : s₀ ∈ Set.Ioo (-1 : ℝ) 1 ∩ {s | h s₀ / 2 < h s} := by
    refine ⟨hs₀, ?_⟩
    rw [Set.mem_ofPred_eq]
    linarith
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen s₀ hmem
  let f : ContDiffBump s₀ := ⟨δ / 2, δ, by positivity, by linarith⟩
  have hf_supp : Function.support (f : ℝ → ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := by
    rw [f.support_eq]
    exact fun s hs ↦ (hball hs).1
  have hf_contDiff : ContDiff ℝ (⊤ : ℕ∞) (f : ℝ → ℝ) := f.contDiff
  have hf_mem : (f : ℝ → ℝ) ∈ smoothUnitSupportSubmodule :=
    mem_smoothUnitSupportSubmodule.mpr ⟨hf_contDiff, hf_supp⟩
  let g : smoothUnitSupportSubmodule := ⟨f, hf_mem⟩
  refine ⟨g, ?_⟩
  have hnonneg : ∀ s, 0 ≤ h s * f s := by
    intro s
    by_cases hs : s ∈ Metric.ball s₀ δ
    · have hhs : 0 ≤ h s := le_trans (by positivity) (hball hs).2.le
      exact mul_nonneg hhs f.nonneg
    · have hfs : f s = 0 := by
        rw [← Function.notMem_support, f.support_eq]
        exact hs
      simp [hfs]
  have hsub : Metric.closedBall s₀ (δ / 2) ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro s hs
    have hs' : s ∈ Metric.ball s₀ δ :=
      Metric.closedBall_subset_ball (by linarith) hs
    exact Ioo_subset_Icc_self (hball hs').1
  have hint : IntegrableOn (fun s ↦ h s * f s) (Set.Icc (-1 : ℝ) 1) :=
    (hh.mul f.continuous).integrableOn_Icc
  have hle1 : ∫ s in Metric.closedBall s₀ (δ / 2), h s * f s ≤
      ∫ s in Set.Icc (-1 : ℝ) 1, h s * f s :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall hnonneg) hsub.eventuallySubset
  have hball_fin : volume (Metric.closedBall s₀ (δ / 2)) ≠ (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall s₀ (δ / 2)).measure_lt_top.ne
  have hle2 : ∫ _s in Metric.closedBall s₀ (δ / 2), (h s₀ / 2) ≤
      ∫ s in Metric.closedBall s₀ (δ / 2), h s * f s := by
    refine setIntegral_mono_on (integrableOn_const hball_fin)
      (hint.mono_set hsub) Metric.isClosed_closedBall.measurableSet fun s hs ↦ ?_
    have hs' : s ∈ Metric.ball s₀ δ := Metric.closedBall_subset_ball (by linarith) hs
    rw [f.one_of_mem_closedBall hs, mul_one]
    exact (hball hs').2.le
  have hpos_const : 0 < ∫ _s in Metric.closedBall s₀ (δ / 2), (h s₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_closedBall,
      ENNReal.toReal_ofReal (by positivity)]
    positivity
  exact lt_of_lt_of_le hpos_const (hle2.trans hle1)

private lemma range_momentEvalLinearMap_eq_top (d : ℕ) :
    LinearMap.range (momentEvalLinearMap d) = ⊤ := by
  by_contra hne
  have hlt : LinearMap.range (momentEvalLinearMap d) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  let a : Fin (d + 3) → ℝ := fun i ↦ φ (Pi.single i 1)
  have hφ_eval : ∀ w : Fin (d + 3) → ℝ, φ w = ∑ i, a i * w i := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsingle : Pi.single i (w i) = w i • (Pi.single i (1 : ℝ) : Fin (d + 3) → ℝ) := by
      ext j
      simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hsingle, map_smul, smul_eq_mul, mul_comm]
  have ha_ne : a ≠ 0 := by
    intro ha0
    apply hφ_ne
    ext i
    have := hφ_eval (Pi.single i 1)
    rw [ha0] at this
    simpa using this
  let P : ℝ → ℝ := fun s ↦ ∑ i : Fin (d + 3), a i * momentBasisFun d i s
  have hP_cont : Continuous P := by fun_prop
  have hP_orth : ∀ g : smoothUnitSupportSubmodule,
      ∫ s in Set.Icc (-1 : ℝ) 1, P s * g.1 s = 0 := by
    intro g
    have hmem : momentEvalLinearMap d g ∈ LinearMap.range (momentEvalLinearMap d) := ⟨g, rfl⟩
    have hφ0 : φ (momentEvalLinearMap d g) = 0 := by
      have := Submodule.mem_map_of_mem hmem (f := φ)
      rwa [hφ_ker, Submodule.mem_bot] at this
    rw [hφ_eval] at hφ0
    have hpull : ∫ s in Set.Icc (-1 : ℝ) 1, P s * g.1 s =
        ∑ i : Fin (d + 3), a i * momentEvalLinearMap d g i := by
      have hg_cont : Continuous g.1 := (mem_smoothUnitSupportSubmodule.mp g.2).1.continuous
      have hcongr : (fun s ↦ P s * g.1 s) =
          fun s ↦ ∑ i : Fin (d + 3), (a i * momentBasisFun d i s * g.1 s) := by
        ext s; simp [P, Finset.sum_mul]
      rw [hcongr, integral_finsetSum (f := fun i s ↦ a i * momentBasisFun d i s * g.1 s) _
        fun i _ ↦ (continuous_const.mul (continuous_momentBasisFun d i) |>.mul
          hg_cont).integrableOn_Icc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_assoc, integral_const_mul, momentEvalLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk]
    exact hpull.trans hφ0
  have hP_zero : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, P s = 0 := by
    intro s₀ hs₀
    by_contra hs₀_ne
    have hsq_pos : 0 < P s₀ * P s₀ := mul_self_pos.mpr hs₀_ne
    obtain ⟨g, hg_pos⟩ :=
      exists_smooth_bump_integral_pos (continuous_const.mul hP_cont) hs₀ hsq_pos
    have hg_zero : ∫ s in Set.Icc (-1 : ℝ) 1, (P s₀ * P s) * g.1 s = 0 := by
      have hcongr : (fun s ↦ (P s₀ * P s) * g.1 s) = fun s ↦ P s₀ * (P s * g.1 s) := by
        ext s; ring
      rw [hcongr, integral_const_mul, hP_orth g, mul_zero]
    exact hg_pos.ne' hg_zero
  exact ha_ne (eq_zero_of_forall_Ioo_sum_momentBasisFun_eq_zero hP_zero)

/-- For every dimension parameter $d \in \mathbb{N}$, there exists a smooth weight function
$g \in C_c^\infty((-1, 1))$ satisfying `IsMomentWeight d g`. -/
theorem exists_isMomentWeight (d : ℕ) : ∃ g : ℝ → ℝ, IsMomentWeight d g := by
  let target : Fin (d + 3) → ℝ := fun i ↦
    if i.1 = 0 then 1 else if i.1 < d + 2 then 0 else 1
  have hmem : target ∈ LinearMap.range (momentEvalLinearMap d) := by
    rw [range_momentEvalLinearMap_eq_top d]
    trivial
  obtain ⟨g, hg⟩ := hmem
  have hg_prop := mem_smoothUnitSupportSubmodule.mp g.2
  refine ⟨g.1, hg_prop.1, hg_prop.2, ?_, ?_, ?_⟩
  · have h0 := congr_fun hg ⟨0, by omega⟩
    simpa [momentEvalLinearMap, momentBasisFun, target] using h0
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj_lt : j < d + 2 := by omega
    have hj_ne : j ≠ 0 := by omega
    have hj_eq := congr_fun hg ⟨j, by omega⟩
    simpa [momentEvalLinearMap, momentBasisFun, target, hj_lt, hj_ne] using hj_eq
  · have hlast := congr_fun hg ⟨d + 2, by omega⟩
    have heq : ∫ s in Set.Icc (-1 : ℝ) 1, |s| * g.1 s = 1 := by
      simpa [momentEvalLinearMap, momentBasisFun, target] using hlast
    linarith

end MomentWeight

section DiskMeasure

/-- The shifted $(d - 1)$-dimensional closed disk
$D(u, z, r) = z + \{y \in u^\perp : \|y\| \le r\} \subseteq \mathbb{R}^d$. -/
def diskSet (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (z + ·) '' {y : EuclideanSpace ℝ (Fin d) |
    ⟪(u : EuclideanSpace ℝ (Fin d)), y⟫ = 0 ∧ ‖y‖ ≤ r}

theorem diskSet_def (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    diskSet d u z r = (z + ·) '' {y : EuclideanSpace ℝ (Fin d) |
      ⟪(u : EuclideanSpace ℝ (Fin d)), y⟫ = 0 ∧ ‖y‖ ≤ r} := by
  rfl

@[simp, grind =]
theorem mem_diskSet_iff {d : ℕ} {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    x ∈ diskSet d u z r ↔
      ⟪(u : EuclideanSpace ℝ (Fin d)), x - z⟫ = 0 ∧ ‖x - z‖ ≤ r := by
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    simpa using ⟨hy1, hy2⟩
  · rintro ⟨hx1, hx2⟩
    exact ⟨x - z, ⟨hx1, hx2⟩, add_sub_cancel z x⟩

theorem center_mem_diskSet {d : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    z ∈ diskSet d u z r := by
  simp [hr]

theorem diskSet_subset_closedBall {d : ℕ} (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    diskSet d u z r ⊆ Metric.closedBall z r := by
  intro x hx
  rw [mem_diskSet_iff] at hx
  simpa [dist_eq_norm] using hx.2

theorem isClosed_diskSet (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsClosed (diskSet d u z r) := by
  have heq : diskSet d u z r =
      {x : EuclideanSpace ℝ (Fin d) | ⟪(u : EuclideanSpace ℝ (Fin d)), x - z⟫ = 0} ∩
        Metric.closedBall z r := by
    ext x
    simp [mem_diskSet_iff, dist_eq_norm]
  rw [heq]
  exact (isClosed_eq (continuous_const.inner (continuous_id.sub continuous_const))
    continuous_const).inter Metric.isClosed_closedBall

theorem isCompact_diskSet (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsCompact (diskSet d u z r) :=
  (isCompact_closedBall z r).of_isClosed_subset (isClosed_diskSet d u z r)
    (diskSet_subset_closedBall u z r)

theorem measurableSet_diskSet (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    MeasurableSet (diskSet d u z r) :=
  (isClosed_diskSet d u z r).measurableSet

@[simp, grind =]
theorem diskSet_neg (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    diskSet d (-u) z r = diskSet d u z r := by
  ext x
  simp [mem_diskSet_iff]

private def diskModelWeight (d k : ℕ) (w : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (max 0 (1 - ‖w‖ ^ 2)) ^ (d + 1)

@[fun_prop]
private lemma continuous_diskModelWeight (d k : ℕ) : Continuous (diskModelWeight d k) := by
  unfold diskModelWeight
  fun_prop

private lemma diskModelWeight_nonneg (d k : ℕ) (w : EuclideanSpace ℝ (Fin k)) :
    0 ≤ diskModelWeight d k w := by
  unfold diskModelWeight
  positivity

private lemma diskModelWeight_eq_zero_of_one_lt_norm {d k : ℕ} {w : EuclideanSpace ℝ (Fin k)}
    (hw : 1 < ‖w‖) : diskModelWeight d k w = 0 := by
  unfold diskModelWeight
  have hsq : 1 < ‖w‖ ^ 2 := by nlinarith
  have hmax : max (0 : ℝ) (1 - ‖w‖ ^ 2) = 0 := max_eq_left (by linarith)
  rw [hmax, zero_pow (by omega)]

private lemma hasCompactSupport_diskModelWeight (d k : ℕ) :
    HasCompactSupport (diskModelWeight d k) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) fun w hw ↦ ?_
  rw [Function.mem_support] at hw
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  exact hw (diskModelWeight_eq_zero_of_one_lt_norm (lt_of_not_ge hlt))

private lemma integrable_diskModelWeight (d k : ℕ) :
    Integrable (diskModelWeight d k) :=
  (continuous_diskModelWeight d k).integrable_of_hasCompactSupport
    (hasCompactSupport_diskModelWeight d k)

private def diskModelMass (d k : ℕ) : ℝ :=
  ∫ w : EuclideanSpace ℝ (Fin k), diskModelWeight d k w

private lemma diskModelMass_pos (d k : ℕ) : 0 < diskModelMass d k := by
  unfold diskModelMass
  have hsub : ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (1 / 2),
      (3 / 4 : ℝ) ^ (d + 1) ≤ diskModelWeight d k w := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hnorm : 0 ≤ ‖w‖ := norm_nonneg w
    have hsq : ‖w‖ ^ 2 ≤ 1 / 4 := by nlinarith
    have h34 : (3 / 4 : ℝ) ≤ max 0 (1 - ‖w‖ ^ 2) :=
      le_trans (by linarith) (le_max_right 0 (1 - ‖w‖ ^ 2))
    unfold diskModelWeight
    exact pow_le_pow_left₀ (by norm_num) h34 (d + 1)
  have hball_fin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (1 / 2)) ≠ (⊤ : ℝ≥0∞) :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hball_pos : 0 < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (1 / 2))).toReal :=
    ENNReal.toReal_pos
      (ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by norm_num))
        (measure_mono Metric.ball_subset_closedBall))) hball_fin
  have hle1 : ∫ w in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (1 / 2),
      diskModelWeight d k w ≤ ∫ w, diskModelWeight d k w := by
    conv_rhs => rw [← setIntegral_univ]
    exact setIntegral_mono_set (integrable_diskModelWeight d k).integrableOn
      (Filter.Eventually.of_forall (diskModelWeight_nonneg d k))
      (Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
  have hle2 : ∫ _w in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (1 / 2),
      (3 / 4 : ℝ) ^ (d + 1) ≤
        ∫ w in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (1 / 2),
          diskModelWeight d k w :=
    setIntegral_mono_on (integrableOn_const hball_fin)
      (integrable_diskModelWeight d k).integrableOn Metric.isClosed_closedBall.measurableSet hsub
  have hconst_pos : 0 < ∫ _w in Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (1 / 2),
      (3 / 4 : ℝ) ^ (d + 1) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
    positivity
  exact lt_of_lt_of_le hconst_pos (hle2.trans hle1)

private def diskUnnormMeasure (d : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (μHE[d - 1].restrict (diskSet d u z r)).withDensity
    (fun y ↦ ENNReal.ofReal ((max 0 (1 - ‖y - z‖ ^ 2 / r ^ 2)) ^ (d + 1)))

private lemma exists_linearIsometry_orthogonal {d : ℕ} (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ ι : EuclideanSpace ℝ (Fin (d - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      LinearMap.range ι.toLinearMap = (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ := by
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp u.2
  have hu_ne : (u : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h0; simp [h0] at hu_norm
  have hdim : finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at hsum
    omega
  let e1 : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim).symm
  let e2 : EuclideanSpace ℝ (Fin (finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ)) ≃ₗᵢ[ℝ]
      (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ).repr.symm
  let ι : EuclideanSpace ℝ (Fin (d - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ).subtypeₗᵢ.comp (e1.trans e2).toLinearIsometry
  refine ⟨ι, ?_⟩
  ext x
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ((e1.trans e2) w).2
  · intro hx
    exact ⟨(e1.trans e2).symm ⟨x, hx⟩, by simp [ι]⟩

private lemma diskUnnormMeasure_eq_smul_map_linearIsometry {d : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {z : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (ι : EuclideanSpace ℝ (Fin (d - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι : LinearMap.range ι.toLinearMap = (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ) :
    diskUnnormMeasure d u z r =
      ENNReal.ofReal (r ^ (d - 1)) •
        ((volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).withDensity
          (fun w ↦ ENNReal.ofReal (diskModelWeight d (d - 1) w))).map (fun w ↦ z + r • ι w) := by
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) := fun w ↦ z + ι w
  have hψ_iso : Isometry ψ := (isometry_add_left z).comp ι.isometry
  have hpsi_range : Set.range ψ =
      {y : EuclideanSpace ℝ (Fin d) | ⟪(u : EuclideanSpace ℝ (Fin d)), y - z⟫ = 0} := by
    ext y
    simp only [ψ, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl⟩
      have hw : ι w ∈ (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ := by
        rw [← hι]; exact ⟨w, rfl⟩
      rw [add_sub_cancel_left]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    · intro hy
      have hy_mem : y - z ∈ LinearMap.range ι.toLinearMap := by
        rw [hι, Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact hy
      obtain ⟨w, hw⟩ := hy_mem
      exact ⟨w, by change z + ι.toLinearMap w = y; rw [hw, add_sub_cancel]⟩
  have hmap_ψ : (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).map ψ =
      μHE[d - 1].restrict
        {y : EuclideanSpace ℝ (Fin d) | ⟪(u : EuclideanSpace ℝ (Fin d)), y - z⟫ = 0} := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d - 1),
      hψ_iso.map_euclideanHausdorffMeasure, hpsi_range]
  have hdisk_sub : diskSet d u z r ⊆
      {y : EuclideanSpace ℝ (Fin d) | ⟪(u : EuclideanSpace ℝ (Fin d)), y - z⟫ = 0} := by
    intro y hy
    exact (mem_diskSet_iff.mp hy).1
  let φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) := fun w ↦ z + r • ι w
  have hvol_smul : (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) =
      ENNReal.ofReal (r ^ (d - 1)) •
        (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).map (r • ·) := by
    rw [Measure.map_addHaar_smul volume hr.ne', finrank_euclideanSpace_fin, smul_smul,
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
      mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), ENNReal.ofReal_one, one_smul]
  have hφ_meas : Measurable φ := by fun_prop
  have hhyp_meas : MeasurableSet
      {y : EuclideanSpace ℝ (Fin d) | ⟪(u : EuclideanSpace ℝ (Fin d)), y - z⟫ = 0} :=
    isClosed_eq (continuous_const.inner (continuous_id.sub continuous_const))
      continuous_const |>.measurableSet
  have hemb : MeasurableEmbedding ψ := hψ_iso.isClosedEmbedding.measurableEmbedding
  ext s hs
  have hinter : diskSet d u z r ∩ s =
      (diskSet d u z r ∩ s) ∩
        {y : EuclideanSpace ℝ (Fin d) | ⟪(u : EuclideanSpace ℝ (Fin d)), y - z⟫ = 0} :=
    (inter_eq_left.mpr (inter_subset_left.trans hdisk_sub)).symm
  rw [diskUnnormMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs,
    inter_comm s (diskSet d u z r),
    show (diskSet d u z r ∩ s : Set (EuclideanSpace ℝ (Fin d))) =
      (diskSet d u z r ∩ s) ∩
        {y : EuclideanSpace ℝ (Fin d) | ⟪(u : EuclideanSpace ℝ (Fin d)), y - z⟫ = 0} from hinter,
    ← Measure.restrict_restrict (measurableSet_diskSet d u z r |>.inter hs), ← hmap_ψ,
    setLIntegral_map ((measurableSet_diskSet d u z r).inter hs) (by fun_prop)
      hψ_iso.continuous.measurable]
  conv_lhs => rw [hvol_smul]
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply hφ_meas hs, withDensity_apply _ (hφ_meas hs),
    setLIntegral_smul_measure]
  congr 1
  have hsmul_emb : MeasurableEmbedding (r • · :
      EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1))) :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit).measurableEmbedding
  rw [setLIntegral_map
    ((hφ_meas hs |>.inter (measurableSet_diskSet d u z r |>.preimage hψ_iso.continuous.measurable))
      |> fun _ ↦
        (measurableSet_diskSet d u z r |>.inter hs |>.preimage hψ_iso.continuous.measurable))
    (by fun_prop) (measurable_const_smul r)]
  have hset_eq : (r • ·) ⁻¹' (ψ ⁻¹' (diskSet d u z r ∩ s)) =
      φ ⁻¹' s ∩ Metric.closedBall 0 1 := by
    ext w
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_diskSet_iff, ψ, φ, map_smul,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ι.norm_map,
      Metric.mem_closedBall, dist_zero_right]
    have hw_orth : ⟪(u : EuclideanSpace ℝ (Fin d)), r • ι w⟫ = 0 := by
      have hw : ι w ∈ (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ := by
        rw [← hι]; exact ⟨w, rfl⟩
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw, mul_zero]
    simp only [hw_orth, true_and, mul_le_iff_le_one_right hr]
    exact and_comm
  rw [hset_eq, inter_comm, ← Measure.restrict_restrict Metric.isClosed_closedBall.measurableSet,
    ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  refine setLIntegral_congr_fun (hφ_meas hs) fun w _ ↦ ?_
  by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 1
  · rw [Set.indicator_of_mem hw]
    simp only [ψ, map_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      ι.norm_map, diskModelWeight]
    have hdiv : (r * ‖w‖) ^ 2 / r ^ 2 = ‖w‖ ^ 2 := by field_simp
    rw [hdiv]
  · rw [Set.indicator_of_notMem hw]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
    rw [diskModelWeight_eq_zero_of_one_lt_norm hw, ENNReal.ofReal_zero]

private lemma diskUnnormMeasure_univ {d : ℕ} (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    diskUnnormMeasure d u z r Set.univ =
      ENNReal.ofReal (r ^ (d - 1) * diskModelMass d (d - 1)) := by
  obtain ⟨ι, hι⟩ := exists_linearIsometry_orthogonal hd u
  have hφ_meas : Measurable (fun w : EuclideanSpace ℝ (Fin (d - 1)) ↦ z + r • ι w) := by fun_prop
  rw [diskUnnormMeasure_eq_smul_map_linearIsometry hr ι hι, smul_apply, smul_eq_mul,
    Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_diskModelWeight d (d - 1))
      (Filter.Eventually.of_forall (diskModelWeight_nonneg d (d - 1))),
    ← diskModelMass, ENNReal.ofReal_mul (pow_nonneg hr.le _)]

/-- Bundled probability measure on the shifted disk $D(u, z, r)$ with density proportional to
$(1 - \|y - z\|^2 / r^2)_+^{d + 1}$ with respect to $(d - 1)$-dimensional Euclidean Hausdorff
measure $\mu\mathrm{HE}[d - 1]$. -/
def diskProbMeasure (d : ℕ) (hd : 2 ≤ d) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
  let ν : Measure (EuclideanSpace ℝ (Fin d)) :=
    (μHE[d - 1].restrict (diskSet d u z r)).withDensity
      (fun y ↦ ENNReal.ofReal ((max 0 (1 - ‖y - z‖ ^ 2 / r ^ 2)) ^ (d + 1)))
  ⟨(ν Set.univ)⁻¹ • ν, by
    refine ⟨?_⟩
    have hmass : ν Set.univ = ENNReal.ofReal (r ^ (d - 1) * diskModelMass d (d - 1)) :=
      diskUnnormMeasure_univ hd u z hr
    have hpos : 0 < r ^ (d - 1) * diskModelMass d (d - 1) :=
      mul_pos (pow_pos hr _) (diskModelMass_pos d (d - 1))
    have hne0 : ν Set.univ ≠ 0 := by
      rw [hmass]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
    have hnetop : ν Set.univ ≠ (⊤ : ℝ≥0∞) := by
      rw [hmass]; exact ENNReal.ofReal_ne_top
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne0 hnetop]⟩

/-- The canonical probability measure $\lambda_{(u, z, r)}$ on $D(u, z, r)$ with density
proportional to $(1 - \|y - z\|^2 / r^2)_+^{d + 1}$ with respect to $(d - 1)$-dimensional
Hausdorff measure. -/
def diskMeasure (d : ℕ) (hd : 2 ≤ d) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  diskProbMeasure d hd u z r hr

theorem diskMeasure_def (d : ℕ) (hd : 2 ≤ d) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    diskMeasure d hd u z r hr = (diskProbMeasure d hd u z r hr : Measure _) := by
  rfl

/-- `diskMeasure` is a probability measure. -/
instance isProbabilityMeasure_diskMeasure (d : ℕ) (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (diskMeasure d hd u z r hr) :=
  (diskProbMeasure d hd u z r hr).prop

private lemma diskMeasure_eq_inv_smul_diskUnnormMeasure (d : ℕ) (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    diskMeasure d hd u z r hr =
      (diskUnnormMeasure d u z r Set.univ)⁻¹ • diskUnnormMeasure d u z r :=
  rfl

/-- `diskMeasure` coincides with normalized
$(1 - \|y - z\|^2 / r^2)_+^{d + 1}\,d\mu\mathrm{HE}[d - 1]$ restricted to `diskSet d u z r`. -/
theorem diskMeasure_eq_smul_withDensity_euclideanHausdorffMeasure (d : ℕ) (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    diskMeasure d hd u z r hr =
      (((μHE[d - 1].restrict (diskSet d u z r)).withDensity
        (fun y ↦ ENNReal.ofReal ((max 0 (1 - ‖y - z‖ ^ 2 / r ^ 2)) ^ (d + 1)))) Set.univ)⁻¹ •
        (μHE[d - 1].restrict (diskSet d u z r)).withDensity
          (fun y ↦ ENNReal.ofReal ((max 0 (1 - ‖y - z‖ ^ 2 / r ^ 2)) ^ (d + 1))) :=
  diskMeasure_eq_inv_smul_diskUnnormMeasure d hd u z r hr

/-- `diskMeasure` also coincides with normalized
$(1 - \|y - z\|^2 / r^2)_+^{d + 1}\,d\mu\mathrm{H}[d - 1]$ restricted to `diskSet d u z r`. -/
theorem diskMeasure_eq_smul_withDensity_hausdorffMeasure (d : ℕ) (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    diskMeasure d hd u z r hr =
      (((μH[d - 1].restrict (diskSet d u z r)).withDensity
        (fun y ↦ ENNReal.ofReal ((max 0 (1 - ‖y - z‖ ^ 2 / r ^ 2)) ^ (d + 1)))) Set.univ)⁻¹ •
        (μH[d - 1].restrict (diskSet d u z r)).withDensity
          (fun y ↦ ENNReal.ofReal ((max 0 (1 - ‖y - z‖ ^ 2 / r ^ 2)) ^ (d + 1))) := by
  let c := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) / 2 ^ (d - 1)
  have hc0 : c ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero (d - 1)
  have hctop : c ≠ (⊤ : ℝ≥0∞) := EuclideanSpace.volume_ball_div_two_pow_ne_top (d - 1)
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  let ν := (μH[(d : ℝ) - 1].restrict (diskSet d u z r)).withDensity
    (fun y ↦ ENNReal.ofReal ((max 0 (1 - ‖y - z‖ ^ 2 / r ^ 2)) ^ (d + 1)))
  have hunnorm : diskUnnormMeasure d u z r = c • ν := by
    ext s hs
    rw [diskUnnormMeasure, withDensity_apply _ hs,
      TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure (d - 1),
      Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure,
      smul_apply, withDensity_apply _ hs, smul_eq_mul]
    simp [c, hcast]
  have hmass := diskUnnormMeasure_univ hd u z hr
  have hpos : 0 < r ^ (d - 1) * diskModelMass d (d - 1) :=
    mul_pos (pow_pos hr _) (diskModelMass_pos d (d - 1))
  have hun0 : diskUnnormMeasure d u z r Set.univ ≠ 0 := by
    rw [hmass]; exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have huntop : diskUnnormMeasure d u z r Set.univ ≠ (⊤ : ℝ≥0∞) := by
    rw [hmass]; exact ENNReal.ofReal_ne_top
  have hν0 : ν Set.univ ≠ 0 := by
    intro h0; apply hun0; simp [hunnorm, h0]
  have hνtop : ν Set.univ ≠ (⊤ : ℝ≥0∞) := by
    intro htop; apply huntop; simp [hunnorm, htop, hc0]
  have hleft := diskMeasure_eq_inv_smul_diskUnnormMeasure d hd u z r hr
  rw [hleft, hunnorm, smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop), mul_assoc, mul_comm (ν Set.univ)⁻¹,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Basis-independent orthonormal pushforward formula for `diskMeasure`: for every
linear isometry $\iota : \mathbb{R}^{d - 1} \to_{\ell i} \mathbb{R}^d$ onto $u^\perp$,
$\lambda_{(u, z, r)}$ is the pushforward along $w \mapsto z + r \cdot \iota(w)$ of normalized
$(1 - \|w\|^2)_+^{d + 1}$-weighted Lebesgue measure on $\mathbb{R}^{d - 1}$. -/
theorem diskMeasure_eq_map_linearIsometry (d : ℕ) (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r)
    (ι : EuclideanSpace ℝ (Fin (d - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hι : LinearMap.range ι.toLinearMap = (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ) :
    diskMeasure d hd u z r hr =
      ((volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).withDensity
        (fun w ↦ ENNReal.ofReal
          ((∫ q : EuclideanSpace ℝ (Fin (d - 1)), (max 0 (1 - ‖q‖ ^ 2)) ^ (d + 1))⁻¹ *
            (max 0 (1 - ‖w‖ ^ 2)) ^ (d + 1)))).map (fun w ↦ z + r • ι w) := by
  have hmass := diskUnnormMeasure_univ hd u z hr
  have hr_pos : 0 < r ^ (d - 1) := pow_pos hr _
  have hm_pos : 0 < diskModelMass d (d - 1) := diskModelMass_pos d (d - 1)
  have hleft := diskMeasure_eq_inv_smul_diskUnnormMeasure d hd u z r hr
  rw [hleft, hmass, diskUnnormMeasure_eq_smul_map_linearIsometry hr ι hι, smul_smul,
    ENNReal.ofReal_mul hr_pos.le,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hr_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
    mul_comm (ENNReal.ofReal (r ^ (d - 1)))⁻¹ (ENNReal.ofReal (diskModelMass d (d - 1)))⁻¹,
    mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top,
    mul_one, ← ENNReal.ofReal_inv_of_pos hm_pos]
  have hφ_meas : Measurable (fun w : EuclideanSpace ℝ (Fin (d - 1)) ↦ z + r • ι w) := by fun_prop
  ext s hs
  rw [smul_apply, smul_eq_mul, Measure.map_apply hφ_meas hs,
    Measure.map_apply hφ_meas hs, withDensity_apply _ (hφ_meas hs),
    withDensity_apply _ (hφ_meas hs), ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun (hφ_meas hs) fun w _ ↦ ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]
  rfl

/-- `diskMeasure` assigns mass zero to the complement of `diskSet d u z r`. -/
@[simp, grind =]
theorem diskMeasure_compl_diskSet_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    diskMeasure d hd u z r hr (diskSet d u z r)ᶜ = 0 := by
  have hleft := diskMeasure_eq_inv_smul_diskUnnormMeasure d hd u z r hr
  rw [hleft, smul_apply, smul_eq_mul, diskUnnormMeasure,
    withDensity_apply _ (measurableSet_diskSet d u z r).compl,
    Measure.restrict_restrict (measurableSet_diskSet d u z r).compl,
    compl_inter_self, Measure.restrict_empty, lintegral_zero_measure, mul_zero]

/-- `diskMeasure` assigns full mass $1$ to `diskSet d u z r`. -/
@[simp, grind =]
theorem diskMeasure_diskSet_eq_one (d : ℕ) (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    diskMeasure d hd u z r hr (diskSet d u z r) = 1 :=
  prob_compl_eq_zero_iff (measurableSet_diskSet d u z r) |>.mp
    (diskMeasure_compl_diskSet_eq_zero d hd u z r hr)

/-- Translation and dilation formula $\lambda_{(u, z, r)} = (y \mapsto z + r \cdot y)_\#
\lambda_{(u, 0, 1)}$. -/
theorem diskMeasure_eq_map_zero_one (d : ℕ) (hd : 2 ≤ d)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (z : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
    diskMeasure d hd u z r hr =
      (diskMeasure d hd u 0 1 one_pos).map (fun y ↦ z + r • y) := by
  obtain ⟨ι, hι⟩ := exists_linearIsometry_orthogonal hd u
  rw [diskMeasure_eq_map_linearIsometry d hd u z r hr ι hι,
    diskMeasure_eq_map_linearIsometry d hd u 0 1 one_pos ι hι,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext w
  simp

/-- Any affine hyperplane orthogonal to a unit vector $v \ne \pm u$ has measure zero under every
translate of `diskMeasure d hd u z r hr` along $u$. -/
theorem diskMeasure_inter_nonparallel_eq_zero (d : ℕ) (hd : 2 ≤ d)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hvu : v ≠ u ∧ v ≠ -u)
    (z w : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) (s : ℝ) :
    ((diskMeasure d hd u z r hr).map
      (fun x ↦ x + s • (u : EuclideanSpace ℝ (Fin d))))
        {y : EuclideanSpace ℝ (Fin d) |
          ⟪(v : EuclideanSpace ℝ (Fin d)), y - w⟫ = 0} = 0 := by
  obtain ⟨ι, hι⟩ := exists_linearIsometry_orthogonal hd u
  have hmeas_hyp : MeasurableSet {y : EuclideanSpace ℝ (Fin d) |
      ⟪(v : EuclideanSpace ℝ (Fin d)), y - w⟫ = 0} :=
    isClosed_eq (continuous_const.inner (continuous_id.sub continuous_const))
      continuous_const |>.measurableSet
  rw [Measure.map_apply (by fun_prop) hmeas_hyp,
    diskMeasure_eq_map_linearIsometry d hd u z r hr ι hι,
    Measure.map_apply (by fun_prop) (hmeas_hyp.preimage (by fun_prop)),
    withDensity_apply _ (hmeas_hyp.preimage (by fun_prop) |>.preimage (by fun_prop))]
  let ℓ : EuclideanSpace ℝ (Fin (d - 1)) →ₗ[ℝ] ℝ :=
    (innerSL ℝ (v : EuclideanSpace ℝ (Fin d))).toLinearMap.comp ι.toLinearMap
  have hℓ_ne : ℓ ≠ 0 := by
    intro hℓ0
    have hv_norm : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp v.2
    have hu_norm : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp u.2
    let α : ℝ := ⟪(u : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫
    let y : EuclideanSpace ℝ (Fin d) :=
      (v : EuclideanSpace ℝ (Fin d)) - α • (u : EuclideanSpace ℝ (Fin d))
    have hy_orth : y ∈ LinearMap.range ι.toLinearMap := by
      rw [hι, Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [y, α, inner_sub_right, real_inner_smul_right, hu_norm]
    obtain ⟨q, hq⟩ := hy_orth
    have hvy0 : ⟪(v : EuclideanSpace ℝ (Fin d)), y⟫ = 0 := by
      rw [← hq]
      exact LinearMap.congr_fun hℓ0 q
    have hy_sq : ‖y‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have huy : ⟪(u : EuclideanSpace ℝ (Fin d)), y⟫ = 0 := by
        rw [← hq]
        have hw : ι q ∈ (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ := by
          rw [← hι]; exact ⟨q, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
      have hcalc : ⟪y, y⟫ = ⟪(v : EuclideanSpace ℝ (Fin d)), y⟫ -
          α * ⟪(u : EuclideanSpace ℝ (Fin d)), y⟫ := by
        dsimp [y]
        rw [inner_sub_left, real_inner_smul_left]
      rw [hcalc, hvy0, huy]
      ring
    have hy0 : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hy_sq)
    have hv_eq : (v : EuclideanSpace ℝ (Fin d)) = α • (u : EuclideanSpace ℝ (Fin d)) :=
      sub_eq_zero.mp hy0
    have hα_abs : |α| = 1 := by
      have hnorm := (congr_arg norm hv_eq).symm
      rwa [hv_norm, norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at hnorm
    rcases abs_eq (zero_le_one' ℝ) |>.mp hα_abs with hα1 | hαneg1
    · apply hvu.1
      ext1
      simp [hv_eq, hα1]
    · apply hvu.2
      ext1
      simp [hv_eq, hαneg1]
  let c : ℝ := ⟪(v : EuclideanSpace ℝ (Fin d)),
    w - z - s • (u : EuclideanSpace ℝ (Fin d))⟫ / r
  let S : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
    (fun q ↦ z + r • ι q) ⁻¹' ((fun x ↦ x + s • (u : EuclideanSpace ℝ (Fin d))) ⁻¹'
      {y : EuclideanSpace ℝ (Fin d) | ⟪(v : EuclideanSpace ℝ (Fin d)), y - w⟫ = 0})
  have hS_sub : S ⊆ {q | ℓ q = c} := by
    intro q hq
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq] at hq
    have hlin : r * ℓ q =
        ⟪(v : EuclideanSpace ℝ (Fin d)), w - z - s • (u : EuclideanSpace ℝ (Fin d))⟫ := by
      have h1 : ⟪(v : EuclideanSpace ℝ (Fin d)),
          z + r • ι q + s • (u : EuclideanSpace ℝ (Fin d)) - w⟫ =
          r * ℓ q - ⟪(v : EuclideanSpace ℝ (Fin d)),
            w - z - s • (u : EuclideanSpace ℝ (Fin d))⟫ := by
        simp [ℓ, inner_add_right, inner_sub_right, real_inner_smul_right]
        ring
      linarith
    simp only [Set.mem_ofPred_eq, c, ← hlin, mul_div_cancel_left₀ _ hr.ne']
  have hvol_zero : (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) {q | ℓ q = c} = 0 := by
    by_cases hne : ({q | ℓ q = c} : Set (EuclideanSpace ℝ (Fin (d - 1)))).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      have hcoset : ({q | ℓ q = c} : Set (EuclideanSpace ℝ (Fin (d - 1)))) =
          (q₀ + ·) '' (LinearMap.ker ℓ : Set (EuclideanSpace ℝ (Fin (d - 1)))) := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
        constructor
        · intro hq
          refine ⟨q - q₀, ?_, add_sub_cancel q₀ q⟩
          rw [map_sub, hq, hq₀.out, sub_self]
        · rintro ⟨p, hp, rfl⟩
          rw [map_add, hp, add_zero]
          exact hq₀.out
      have hker_ne_top : LinearMap.ker ℓ ≠ ⊤ := by
        intro htop
        exact hℓ_ne (LinearMap.ker_eq_top.mp htop)
      rw [hcoset, image_add_left, measure_preimage_add]
      exact Measure.addHaar_submodule volume (LinearMap.ker ℓ) hker_ne_top
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  have hS_zero : (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) S = 0 :=
    measure_mono_null hS_sub hvol_zero
  change ∫⁻ a in S, _ = 0
  rw [Measure.restrict_eq_zero.mpr hS_zero, lintegral_zero_measure]

/-- Normalizing constant $c_d > 0$ of the one-dimensional in-plane marginal density
$f_1(t) = c_d (1 - t^2)_+^{3d / 2}$ of `diskMeasure`. -/
def diskMarginalConst (d : ℕ) : ℝ :=
  (∫ w : EuclideanSpace ℝ (Fin (d - 1)), (max 0 (1 - ‖w‖ ^ 2)) ^ (d + 1))⁻¹ *
    ∫ w : EuclideanSpace ℝ (Fin (d - 2)), (max 0 (1 - ‖w‖ ^ 2)) ^ (d + 1)

theorem diskMarginalConst_pos (d : ℕ) : 0 < diskMarginalConst d := by
  change 0 < (diskModelMass d (d - 1))⁻¹ * diskModelMass d (d - 2)
  exact mul_pos (inv_pos.mpr (diskModelMass_pos d (d - 1))) (diskModelMass_pos d (d - 2))

/-- Exact one-dimensional marginal density $f_1(t) = c_d (1 - t^2)_+^{3d / 2}$ of the unit disk
measure $\lambda_{(u, 0, 1)}$ along any unit direction $\omega \perp u$. -/
def diskMarginalDensity (d : ℕ) (t : ℝ) : ℝ :=
  diskMarginalConst d * (max 0 (1 - t ^ 2)) ^ ((3 * (d : ℝ)) / 2)

theorem diskMarginalDensity_def (d : ℕ) (t : ℝ) :
    diskMarginalDensity d t =
      diskMarginalConst d * (max 0 (1 - t ^ 2)) ^ ((3 * (d : ℝ)) / 2) := by
  rfl

theorem diskMarginalDensity_nonneg (d : ℕ) (t : ℝ) : 0 ≤ diskMarginalDensity d t := by
  unfold diskMarginalDensity
  exact mul_nonneg (diskMarginalConst_pos d).le (Real.rpow_nonneg (le_max_left 0 _) _)

theorem diskMarginalDensity_eq_zero_of_one_le_abs {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht : 1 ≤ |t|) : diskMarginalDensity d t = 0 := by
  unfold diskMarginalDensity
  have hsq : 1 ≤ t ^ 2 := by
    have := sq_le_sq.mpr (show |(1 : ℝ)| ≤ |t| by simpa using ht)
    simpa using this
  have hmax : max (0 : ℝ) (1 - t ^ 2) = 0 := max_eq_left (by linarith)
  have hexp : (3 * (d : ℝ)) / 2 ≠ 0 := by positivity
  rw [hmax, Real.zero_rpow hexp, mul_zero]

private lemma lintegral_slice_diskModelWeight {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    ∫⁻ y : EuclideanSpace ℝ (Fin (d - 2)),
        ENNReal.ofReal ((max 0 (1 - (t ^ 2 + ‖y‖ ^ 2))) ^ (d + 1)) =
      ENNReal.ofReal (diskModelMass d (d - 2) *
        (max 0 (1 - t ^ 2)) ^ ((3 * (d : ℝ)) / 2)) := by
  by_cases ht : 1 - t ^ 2 ≤ 0
  · have hmax : max (0 : ℝ) (1 - t ^ 2) = 0 := max_eq_left ht
    have hexp : (3 * (d : ℝ)) / 2 ≠ 0 := by positivity
    rw [hmax, Real.zero_rpow hexp, mul_zero, ENNReal.ofReal_zero]
    have hzero : ∀ y : EuclideanSpace ℝ (Fin (d - 2)),
        ENNReal.ofReal ((max 0 (1 - (t ^ 2 + ‖y‖ ^ 2))) ^ (d + 1)) = 0 := by
      intro y
      have hy : 1 - (t ^ 2 + ‖y‖ ^ 2) ≤ 0 := by
        have := sq_nonneg ‖y‖
        linarith
      rw [max_eq_left hy, zero_pow (by omega), ENNReal.ofReal_zero]
    simp [hzero]
  · push Not at ht
    let s : ℝ := Real.sqrt (1 - t ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
    have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht.le
    have hvol_smul : (volume : Measure (EuclideanSpace ℝ (Fin (d - 2)))) =
        ENNReal.ofReal (s ^ (d - 2)) •
          (volume : Measure (EuclideanSpace ℝ (Fin (d - 2)))).map (s • ·) := by
      rw [Measure.map_addHaar_smul volume hs_pos.ne', finrank_euclideanSpace_fin, smul_smul,
        abs_of_pos (inv_pos.mpr (pow_pos hs_pos _)),
        ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le _),
        mul_inv_cancel₀ (pow_ne_zero _ hs_pos.ne'), ENNReal.ofReal_one, one_smul]
    conv_lhs => rw [hvol_smul]
    rw [lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop)]
    have hscale : ∀ z : EuclideanSpace ℝ (Fin (d - 2)),
        (max 0 (1 - (t ^ 2 + ‖s • z‖ ^ 2))) ^ (d + 1) =
          s ^ (2 * (d + 1)) * diskModelWeight d (d - 2) z := by
      intro z
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      have h1 : 1 - (t ^ 2 + (s * ‖z‖) ^ 2) = s ^ 2 * (1 - ‖z‖ ^ 2) := by
        rw [mul_pow, hs_sq]
        ring
      have hmax_scale : max (0 : ℝ) (s ^ 2 * (1 - ‖z‖ ^ 2)) = s ^ 2 * max 0 (1 - ‖z‖ ^ 2) := by
        rw [mul_max_of_nonneg 0 (1 - ‖z‖ ^ 2) (sq_nonneg s), mul_zero]
      rw [h1, hmax_scale, mul_pow, ← pow_mul, diskModelWeight]
    simp_rw [hscale, ENNReal.ofReal_mul (pow_nonneg hs_pos.le _)]
    rw [lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal (integrable_diskModelWeight d (d - 2))
        (Filter.Eventually.of_forall (diskModelWeight_nonneg d (d - 2))),
      ← diskModelMass, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hs_pos.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs_pos.le _) (pow_nonneg hs_pos.le _))]
    congr 1
    rw [← pow_add]
    have hexp_nat : d - 2 + 2 * (d + 1) = 3 * d := by omega
    rw [hexp_nat, max_eq_right ht.le]
    have hs_rpow : s ^ (3 * d) = (1 - t ^ 2) ^ ((3 * (d : ℝ)) / 2) := by
      rw [← Real.rpow_natCast s (3 * d)]
      have : s = (1 - t ^ 2) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (1 - t ^ 2)
      rw [this, ← Real.rpow_mul ht.le]
      congr 1
      push_cast
      ring
    rw [hs_rpow, mul_comm]

/-- **Exact one-dimensional marginal density of `diskMeasure`**: for every unit vector
$v \in \mathbb{S}^{d - 1}$ orthogonal to $u$, pushing forward $\lambda_{(u, 0, 1)}$ along
$x \mapsto \langle v, x \rangle_{\mathbb{R}}$ yields Lebesgue measure on $\mathbb{R}$
weighted by `diskMarginalDensity d`. -/
theorem diskMeasure_map_inner_eq_withDensity (d : ℕ) (hd : 2 ≤ d)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (huv : ⟪(u : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫ = 0) :
    (diskMeasure d hd u 0 1 one_pos).map
      (fun x ↦ ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (diskMarginalDensity d t)) := by
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))ᗮ
  have hu_norm : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv_norm : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hu_ne : (u : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    intro h0; simp [h0] at hu_norm
  have hdimH : finrank ℝ H = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : EuclideanSpace ℝ (Fin d)))
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at hsum
    change 1 + finrank ℝ H = d at hsum
    omega
  let vH : H := ⟨(v : EuclideanSpace ℝ (Fin d)),
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr huv⟩
  have hvH_norm : ‖vH‖ = 1 := hv_norm
  have hvH_ne : vH ≠ 0 := by
    intro h0; simp [h0] at hvH_norm
  let W : Submodule ℝ H := (ℝ ∙ vH)ᗮ
  have hdimW : finrank ℝ W = d - 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ vH)
    rw [finrank_span_singleton hvH_ne, hdimH] at hsum
    change 1 + finrank ℝ W = d - 1 at hsum
    omega
  let e1 : EuclideanSpace ℝ (Fin (d - 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdimW).symm
  let e2 : EuclideanSpace ℝ (Fin (finrank ℝ W)) ≃ₗᵢ[ℝ] W := (stdOrthonormalBasis ℝ W).repr.symm
  let eW : EuclideanSpace ℝ (Fin (d - 2)) ≃ₗᵢ[ℝ] W := e1.trans e2
  let Φₗ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 2))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    { toFun := fun p ↦ (WithLp.ofLp p).1 • (v : EuclideanSpace ℝ (Fin d)) +
        ((eW (WithLp.ofLp p).2 : W) : H)
      map_add' := fun p q ↦ by
        simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, add_smul, map_add,
          Submodule.coe_add]
        abel
      map_smul' := fun c p ↦ by
        simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul,
          map_smul, Submodule.coe_smul_of_tower, RingHom.id_apply, smul_add] }
  have hΦ_norm : ∀ p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 2))), ‖Φₗ p‖ = ‖p‖ := by
    intro p
    let t := (WithLp.ofLp p).1
    let y := (WithLp.ofLp p).2
    have horth : ⟪t • (v : EuclideanSpace ℝ (Fin d)),
        (((eW y : W) : H) : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
      have hyW : (eW y : H) ∈ (ℝ ∙ vH)ᗮ := (eW y).2
      have h0 : ⟪vH, (eW y : H)⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hyW
      rw [real_inner_smul_left]
      exact mul_eq_zero_of_right t h0
    have hsq1 : ‖Φₗ p‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
      change ‖t • (v : EuclideanSpace ℝ (Fin d)) +
        (((eW y : W) : H) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hv_norm,
        mul_one, sq_abs]
      have hnorm_eW : ‖(((eW y : W) : H) : EuclideanSpace ℝ (Fin d))‖ = ‖y‖ := eW.norm_map y
      rw [hnorm_eW]
    have hsq2 : ‖p‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [t, y]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq1.trans hsq2.symm)
  let Φ : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 2))) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { Φₗ with norm_map' := hΦ_norm }
  have hΦ_range : Set.range Φ =
      {x : EuclideanSpace ℝ (Fin d) | ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫ = 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, rfl⟩
      have h2 : (((eW (WithLp.ofLp p).2 : W) : H) : EuclideanSpace ℝ (Fin d)) ∈ H :=
        ((eW (WithLp.ofLp p).2 : W) : H).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h2
      change ⟪(u : EuclideanSpace ℝ (Fin d)),
        (WithLp.ofLp p).1 • (v : EuclideanSpace ℝ (Fin d)) +
          (((eW (WithLp.ofLp p).2 : W) : H) : EuclideanSpace ℝ (Fin d))⟫ = 0
      rw [inner_add_right, real_inner_smul_right, huv, mul_zero, zero_add, h2]
    · intro hx
      let xH : H := ⟨x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx⟩
      let t : ℝ := ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫
      have hxW : xH - t • vH ∈ W := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        change ⟪(v : EuclideanSpace ℝ (Fin d)),
          x - t • (v : EuclideanSpace ℝ (Fin d))⟫ = 0
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]
        simp [t]
      refine ⟨WithLp.toLp 2 (t, eW.symm ⟨xH - t • vH, hxW⟩), ?_⟩
      change t • (v : EuclideanSpace ℝ (Fin d)) +
        (((eW (eW.symm ⟨xH - t • vH, hxW⟩) : W) : H) : EuclideanSpace ℝ (Fin d)) = x
      rw [LinearIsometryEquiv.apply_symm_apply]
      change t • (v : EuclideanSpace ℝ (Fin d)) + (x - t • (v : EuclideanSpace ℝ (Fin d))) = x
      abel
  have hdim_prod : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 2)))) = d - 1 := by
    have heq := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 2)))).toLinearEquiv.finrank_eq
    rw [heq, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  have hmap_Φ : ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin (d - 2))))).map
      (Φ ∘ WithLp.toLp 2) =
      μHE[d - 1].restrict
        {x : EuclideanSpace ℝ (Fin d) | ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫ = 0} := by
    rw [← Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _),
      ← Measure.volume_eq_prod,
      (WithLp.volume_preserving_toLp (U := ℝ)
        (V := EuclideanSpace ℝ (Fin (d - 2)))).map_eq,
      ← hdim_prod, ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
      Φ.isometry.map_euclideanHausdorffMeasure, hdim_prod, hΦ_range]
  have hinner_Φ : ∀ q : ℝ × EuclideanSpace ℝ (Fin (d - 2)),
      ⟪(v : EuclideanSpace ℝ (Fin d)), Φ (WithLp.toLp 2 q)⟫ = q.1 := by
    intro q
    have hyW : (eW q.2 : H) ∈ (ℝ ∙ vH)ᗮ := (eW q.2).2
    have h0 : ⟪(v : EuclideanSpace ℝ (Fin d)),
        (((eW q.2 : W) : H) : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
      change ⟪vH, (eW q.2 : H)⟫ = 0
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hyW
    change ⟪(v : EuclideanSpace ℝ (Fin d)),
      q.1 • (v : EuclideanSpace ℝ (Fin d)) +
        (((eW q.2 : W) : H) : EuclideanSpace ℝ (Fin d))⟫ = q.1
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, h0]
    ring
  ext A hA
  have hproj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫) := by fun_prop
  have hleft := diskMeasure_eq_inv_smul_diskUnnormMeasure d hd u 0 1 one_pos
  rw [Measure.map_apply hproj_meas hA, hleft, smul_apply, smul_eq_mul,
    diskUnnormMeasure_univ hd u 0 one_pos, one_pow, one_mul,
    ← ENNReal.ofReal_inv_of_pos (diskModelMass_pos d (d - 1)),
    diskUnnormMeasure, withDensity_apply _ (hproj_meas hA),
    Measure.restrict_restrict (hproj_meas hA)]
  have hdisk01 : diskSet d u 0 1 =
      {x : EuclideanSpace ℝ (Fin d) | ⟪(u : EuclideanSpace ℝ (Fin d)), x⟫ = 0} ∩
        Metric.closedBall 0 1 := by
    ext x; simp [mem_diskSet_iff, dist_zero_right]
  rw [hdisk01, ← inter_assoc, inter_right_comm _ _ (Metric.closedBall 0 1),
    ← Measure.restrict_restrict ((hproj_meas hA).inter Metric.isClosed_closedBall.measurableSet),
    ← hmap_Φ,
    setLIntegral_map ((hproj_meas hA).inter Metric.isClosed_closedBall.measurableSet)
      (by fun_prop) (Φ.continuous.measurable.comp (WithLp.measurable_toLp 2 _))]
  have hpre_eq : (Φ ∘ WithLp.toLp 2) ⁻¹'
      ((fun x ↦ ⟪(v : EuclideanSpace ℝ (Fin d)), x⟫) ⁻¹' A ∩ Metric.closedBall 0 1) =
      {q : ℝ × EuclideanSpace ℝ (Fin (d - 2)) | q.1 ^ 2 + ‖q.2‖ ^ 2 ≤ 1} ∩
        (A ×ˢ Set.univ) := by
    ext q
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_inter_iff, hinner_Φ,
      Metric.mem_closedBall, dist_zero_right, Φ.norm_map, Set.mem_prod, Set.mem_univ,
      and_true, Set.mem_ofPred_eq]
    rw [and_comm]
    refine and_congr_left fun _ ↦ ?_
    rw [← sq_le_one_iff₀ (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hball_meas : MeasurableSet
      {q : ℝ × EuclideanSpace ℝ (Fin (d - 2)) | q.1 ^ 2 + ‖q.2‖ ^ 2 ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const |>.measurableSet
  rw [hpre_eq, ← Measure.restrict_restrict hball_meas, ← lintegral_indicator hball_meas,
    ← Measure.prod_restrict, Measure.restrict_univ,
    lintegral_prod _ (by
      refine Measurable.aemeasurable ?_
      exact Measurable.indicator (by fun_prop) hball_meas),
    ← lintegral_const_mul _ (by
      refine Measurable.lintegral_prod_right' ?_
      exact Measurable.indicator (by fun_prop) hball_meas),
    withDensity_apply _ hA]
  refine setLIntegral_congr_fun hA fun t _ ↦ ?_
  have hinner_congr : (∫⁻ y : EuclideanSpace ℝ (Fin (d - 2)),
      Set.indicator {q : ℝ × EuclideanSpace ℝ (Fin (d - 2)) | q.1 ^ 2 + ‖q.2‖ ^ 2 ≤ 1}
        (fun x ↦ ENNReal.ofReal ((max 0 (1 - ‖Φ (WithLp.toLp 2 x) - 0‖ ^ 2 / 1 ^ 2)) ^ (d + 1)))
        (t, y)) =
      ∫⁻ y : EuclideanSpace ℝ (Fin (d - 2)),
        ENNReal.ofReal ((max 0 (1 - (t ^ 2 + ‖y‖ ^ 2))) ^ (d + 1)) := by
    refine lintegral_congr fun y ↦ ?_
    have hnorm_sq : ‖Φ (WithLp.toLp 2 (t, y)) - 0‖ ^ 2 / 1 ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
      rw [sub_zero, one_pow, div_one, Φ.norm_map, WithLp.prod_norm_sq_eq_of_L2]
      simp
    by_cases hty : t ^ 2 + ‖y‖ ^ 2 ≤ 1
    · rw [Set.indicator_of_mem hty, hnorm_sq]
    · rw [Set.indicator_of_notMem hty]
      have hmax : max (0 : ℝ) (1 - (t ^ 2 + ‖y‖ ^ 2)) = 0 := max_eq_left (by linarith)
      rw [hmax, zero_pow (by omega), ENNReal.ofReal_zero]
  simp only [Function.comp_apply]
  rw [hinner_congr, lintegral_slice_diskModelWeight hd t,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (diskModelMass_pos d (d - 1)).le),
    ← mul_assoc]
  rfl

end DiskMeasure

end Papers.arxiv_2608_13374
