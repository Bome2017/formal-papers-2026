module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, "Characterisations of
   Kullback--Leibler approximation by finite Gaussian mixtures", arXiv:2604.10899,
   https://arxiv.org/abs/2604.10899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_2604_10899.CountableScaleClass
public import Papers.arxiv_2604_10899.LogMomentClasses

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma

/-!
# Support-Geometry Counterexamples for Kullback–Leibler Approximation Classes

This module formalizes two one-dimensional probability-density counterexamples clarifying the
inclusions among the fixed-scale support-aware class $\mathcal{F}_{\mathrm{FSSA}}$, the
countable-scale support-aware class $\mathcal{F}_{\mathrm{CSSA}}$, the finite log-moment class
$\mathcal{F}_{\mathrm{Ent}}$, and the class of densities approximable in Kullback–Leibler
divergence by finite Gaussian mixtures on $\mathbb{R}$, under standard Lean axioms.

First, the gap-supported step density
$f_\star(x) = Z_\star^{-1} \sum_{n=1}^\infty \mathbf{1}_{J_n}(x)$ with $J_n = [n^2, n^2 + n^{-6}]$
and $Z_\star = \sum_{n=1}^\infty n^{-6}$ is a probability density with finite second moment
belonging to $\mathcal{F}_{\mathrm{CSSA}}$ while lying outside both $\mathcal{F}_{\mathrm{FSSA}}$
and $\mathcal{F}_{\mathrm{Ent}}$. Consequently,
$\mathcal{F}_{\mathrm{FSSA}} \subsetneq \mathcal{F}_{\mathrm{CSSA}}$ and
$\mathcal{F}_{\mathrm{CSSA}} \not\subseteq \mathcal{F}_{\mathrm{Ent}}$.

Second, for every fat Cantor set $A \subseteq [0, 1]$ (compact, nowhere dense, with strictly
positive Lebesgue measure, explicitly inhabited via a countable-gap construction removing small open
intervals around rationals), the normalized indicator density $f^\dagger = \lambda(A)^{-1}
\mathbf{1}_A$ has finite second moment and satisfies
$\inf_{g \in \mathcal{M}} \mathrm{KL}(f^\dagger \Vert g) = 0$, yet belongs neither to
$\mathcal{F}_{\mathrm{Ent}}$ nor to $\mathcal{F}_{\mathrm{CSSA}}$. Thus the union
$\mathcal{F}_{\mathrm{Ent}} \cup \mathcal{F}_{\mathrm{CSSA}}$ does not exhaust all Kullback–Leibler
approximable densities.

## Main declarations

- **Gap-supported countable-scale counterexample**: `gapNormConst`, `gapNormConst_def`,
  `gapNormConst_pos`, `gapSupportInterval`, `gapSupportInterval_def`, `mem_gapSupportInterval_iff`,
  `gapDensity`, `gapDensity_def`, `gapDensity_apply`, `isProbDensity_gapDensity`,
  `hasFiniteSecondMoment_gapDensity`, `gapDensity_mem_cssaClass`, `gapDensity_notMem_fssaClass`,
  `gapDensity_notMem_entClass`, `iInf_densityKL_gapDensity_eq_zero`,
  `fssaClass_ssubset_cssaClass`, `gapDensity_counterexample`, and `not_cssaClass_subset_entClass`.
- **Fat Cantor sets and explicit witness**: `IsFatCantorSet`, `isFatCantorSet_def`,
  `fatCantorExample`, `isFatCantorSet_fatCantorExample`, and `exists_isFatCantorSet`.
- **Fat Cantor singular-support counterexample**: `fatCantorDensity`, `fatCantorDensity_def`,
  `fatCantorDensity_apply`, `isProbDensity_fatCantorDensity`,
  `hasFiniteSecondMoment_fatCantorDensity`, `fatCantorDensity_notMem_entClass`,
  `fatCantorDensity_notMem_cssaClass`, `iInf_densityKL_fatCantorDensity_eq_zero`,
  `fatCantorDensity_counterexample`, and `exists_kl_approximable_notMem_entClass_union_cssaClass`.

## Source correspondence

- Strict extension of $\mathcal{F}_{\mathrm{FSSA}}$ by $\mathcal{F}_{\mathrm{CSSA}}$
  (`\label{prop:Scnt-strict}` in `arXiv:2604.10899v1`): `gapNormConst`, `gapSupportInterval`,
  `gapDensity`, `isProbDensity_gapDensity`, `hasFiniteSecondMoment_gapDensity`,
  `gapDensity_mem_cssaClass`, `gapDensity_notMem_fssaClass`, `gapDensity_notMem_entClass`,
  `iInf_densityKL_gapDensity_eq_zero`, `fssaClass_ssubset_cssaClass`, `gapDensity_counterexample`,
  `not_cssaClass_subset_entClass`.
- Fat Cantor set definition (`\label{def:fatcantor}` in `arXiv:2604.10899v1`):
  `IsFatCantorSet`, `isFatCantorSet_def`, `fatCantorExample`, `isFatCantorSet_fatCantorExample`,
  `exists_isFatCantorSet`.
- Non-exhaustiveness of $\mathcal{F}_{\mathrm{Ent}} \cup \mathcal{F}_{\mathrm{CSSA}}$
  (`\label{prop:routes-not-exhaustive}` in `arXiv:2604.10899v1`): `fatCantorDensity`,
  `isProbDensity_fatCantorDensity`, `hasFiniteSecondMoment_fatCantorDensity`,
  `fatCantorDensity_notMem_entClass`, `fatCantorDensity_notMem_cssaClass`,
  `iInf_densityKL_fatCantorDensity_eq_zero`, `fatCantorDensity_counterexample`,
  `exists_kl_approximable_notMem_entClass_union_cssaClass`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2604_10899

/-! ### Coordinate norm helper on one-dimensional Euclidean space -/

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma norm_sq_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [norm_fin_one, sq_abs]

/-! ### Gap-supported density separating countable-scale and fixed-scale classes -/

/-- Normalizing constant $Z_\star = \sum_{k=0}^\infty (k + 1)^{-6} = \sum_{n=1}^\infty n^{-6}$ for
the gap-supported one-dimensional step density. -/
noncomputable def gapNormConst : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℝ) ^ 6)⁻¹

/-- Unfolding equation for `gapNormConst`. -/
theorem gapNormConst_def : gapNormConst = ∑' k : ℕ, ((k + 1 : ℝ) ^ 6)⁻¹ := by rfl

private lemma summable_inv_add_one_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ p)⁻¹) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 hp)
  exact h.congr fun k ↦ by push_cast; rfl

/-- The normalizing constant `gapNormConst` is strictly positive. -/
theorem gapNormConst_pos : 0 < gapNormConst := by
  rw [gapNormConst_def]
  have h0 : (((0 : ℕ) + 1 : ℝ) ^ 6)⁻¹ ≤ ∑' k : ℕ, ((k + 1 : ℝ) ^ 6)⁻¹ :=
    (summable_inv_add_one_pow (by omega)).le_tsum 0 fun k _ ↦ by positivity
  norm_num at h0
  linarith

/-- The $(k + 1)$-th support interval
$J_{k+1} = [(k + 1)^2, (k + 1)^2 + (k + 1)^{-6}] \subseteq \mathbb{R}^1$ of the gap-supported
counterexample density. -/
noncomputable def gapSupportInterval (k : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  closedCube (fun _ ↦ (k + 1 : ℝ) ^ 2) (((k + 1 : ℝ) ^ 6)⁻¹)

/-- Unfolding equation for `gapSupportInterval`. -/
theorem gapSupportInterval_def (k : ℕ) :
    gapSupportInterval k = closedCube (fun _ ↦ (k + 1 : ℝ) ^ 2) (((k + 1 : ℝ) ^ 6)⁻¹) := by
  rfl

/-- Coordinate membership characterization for `gapSupportInterval`. -/
@[simp, grind =]
theorem mem_gapSupportInterval_iff {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ gapSupportInterval k ↔
      x 0 ∈ Set.Icc ((k + 1 : ℝ) ^ 2) ((k + 1 : ℝ) ^ 2 + ((k + 1 : ℝ) ^ 6)⁻¹) := by
  rw [gapSupportInterval_def, mem_closedCube_iff, Fin.forall_fin_one]

private lemma inv_add_one_pow_six_le_one (k : ℕ) : (((k + 1 : ℝ) ^ 6)⁻¹) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 6 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact inv_le_one_of_one_le₀ h1

private lemma gapSupportInterval_isolated {k m : ℕ} (hkm : m ≠ k)
    {x : EuclideanSpace ℝ (Fin 1)}
    (hlo : (k + 1 : ℝ) ^ 2 - 1 < x 0)
    (hhi : x 0 < (k + 1 : ℝ) ^ 2 + ((k + 1 : ℝ) ^ 6)⁻¹ + 1) :
    x ∉ gapSupportInterval m := by
  rw [mem_gapSupportInterval_iff]
  rintro ⟨hm1, hm2⟩
  rcases lt_or_gt_of_ne hkm with hlt | hgt
  · have hmk : (m + 1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by omega)
    have hsq : (m + 1 : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmk 2
    have hlen : (((m + 1 : ℝ) ^ 6)⁻¹) ≤ 1 := inv_add_one_pow_six_le_one m
    nlinarith
  · have hkm_nat : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hkm1 : (k + 1 : ℝ) + 1 ≤ (m + 1 : ℝ) := by linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hsq : ((k + 1 : ℝ) + 1) ^ 2 ≤ (m + 1 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hkm1 2
    have hlen : (((k + 1 : ℝ) ^ 6)⁻¹) ≤ 1 := inv_add_one_pow_six_le_one k
    nlinarith

private lemma pairwise_disjoint_gapSupportInterval :
    Pairwise (fun i j : ℕ ↦ Disjoint (gapSupportInterval i) (gapSupportInterval j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rcases mem_gapSupportInterval_iff.1 hxi with ⟨h1, h2⟩
  exact gapSupportInterval_isolated hij.symm (by linarith) (by linarith) hxj

private lemma measurableSet_gapSupportInterval (k : ℕ) :
    MeasurableSet (gapSupportInterval k) := by
  rw [gapSupportInterval_def]
  exact measurableSet_closedCube _ _

private lemma volume_gapSupportInterval (k : ℕ) :
    volume (gapSupportInterval k) = ENNReal.ofReal (((k + 1 : ℝ) ^ 6)⁻¹) := by
  rw [gapSupportInterval_def, volume_closedCube _ (by positivity), pow_one]

/-- The gap-supported step density
$f_\star(x) = Z_\star^{-1} \sum_{k=0}^\infty \mathbf{1}_{J_{k+1}}(x)$ on $\mathbb{R}^1$. -/
noncomputable def gapDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  gapNormConst⁻¹ * ∑' k : ℕ, (gapSupportInterval k).indicator (fun _ ↦ (1 : ℝ)) x

/-- Unfolding equation for `gapDensity`. -/
theorem gapDensity_def :
    gapDensity = fun x ↦
      gapNormConst⁻¹ * ∑' k : ℕ, (gapSupportInterval k).indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

/-- Pointwise evaluation of `gapDensity`. -/
@[simp, grind =]
theorem gapDensity_apply (x : EuclideanSpace ℝ (Fin 1)) :
    gapDensity x =
      gapNormConst⁻¹ * ∑' k : ℕ, (gapSupportInterval k).indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

private lemma gapDensity_eq_indicator_iUnion (x : EuclideanSpace ℝ (Fin 1)) :
    gapDensity x =
      gapNormConst⁻¹ * (⋃ k : ℕ, gapSupportInterval k).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [gapDensity_apply]
  congr 1
  by_cases hx : x ∈ ⋃ k : ℕ, gapSupportInterval k
  · rcases mem_iUnion.1 hx with ⟨k₀, hxk₀⟩
    rw [indicator_of_mem hx, tsum_eq_single k₀ fun m hm ↦ ?_, indicator_of_mem hxk₀]
    exact indicator_of_notMem
      (Set.disjoint_left.1 (pairwise_disjoint_gapSupportInterval hm.symm) hxk₀) _
  · rw [indicator_of_notMem hx]
    have hall : ∀ k : ℕ, (gapSupportInterval k).indicator (fun _ ↦ (1 : ℝ)) x = 0 := fun k ↦
      indicator_of_notMem (fun hxk ↦ hx (mem_iUnion.2 ⟨k, hxk⟩)) _
    simp [hall]

private lemma gapDensity_of_mem {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∈ gapSupportInterval k) : gapDensity x = gapNormConst⁻¹ := by
  rw [gapDensity_eq_indicator_iUnion, indicator_of_mem (mem_iUnion.2 ⟨k, hx⟩), mul_one]

private lemma gapDensity_of_notMem_iUnion {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ ⋃ k : ℕ, gapSupportInterval k) : gapDensity x = 0 := by
  rw [gapDensity_eq_indicator_iUnion, indicator_of_notMem hx, mul_zero]

private lemma posSupport_gapDensity :
    posSupport gapDensity = ⋃ k : ℕ, gapSupportInterval k := by
  ext x
  rw [mem_posSupport_iff, gapDensity_eq_indicator_iUnion]
  have hinv_pos : 0 < gapNormConst⁻¹ := inv_pos.2 gapNormConst_pos
  by_cases hx : x ∈ ⋃ k : ℕ, gapSupportInterval k
  · simp [hx, hinv_pos]
  · simp [hx]

/-- The gap-supported function `gapDensity` is a valid probability density on $\mathbb{R}^1$. -/
theorem isProbDensity_gapDensity : IsProbDensity gapDensity := by
  set S : Set (EuclideanSpace ℝ (Fin 1)) := ⋃ k : ℕ, gapSupportInterval k
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion measurableSet_gapSupportInterval
  have hfun : gapDensity = fun x ↦ gapNormConst⁻¹ * S.indicator (fun _ ↦ (1 : ℝ)) x :=
    funext gapDensity_eq_indicator_iUnion
  have hvol_S : volume S = ENNReal.ofReal gapNormConst := by
    rw [measure_iUnion pairwise_disjoint_gapSupportInterval measurableSet_gapSupportInterval]
    simp_rw [volume_gapSupportInterval]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_inv_add_one_pow (by omega)), gapNormConst_def]
  rw [isProbDensity_def]
  refine ⟨hfun ▸ measurable_const.mul (measurable_const.indicator hS_meas), fun x ↦ ?_, ?_⟩
  · rw [gapDensity_eq_indicator_iUnion]
    exact mul_nonneg (inv_nonneg.2 gapNormConst_pos.le)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  · rw [hfun, integral_const_mul, integral_indicator hS_meas, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def, hvol_S, ENNReal.toReal_ofReal gapNormConst_pos.le,
      inv_mul_cancel₀ gapNormConst_pos.ne']

/-- The gap-supported density `gapDensity` has finite second moment on $\mathbb{R}^1$. -/
theorem hasFiniteSecondMoment_gapDensity : HasFiniteSecondMoment gapDensity := by
  have hprob := isProbDensity_gapDensity
  rw [hasFiniteSecondMoment_iff_lintegral_lt_top hprob.measurable hprob.nonneg]
  set S : Set (EuclideanSpace ℝ (Fin 1)) := ⋃ k : ℕ, gapSupportInterval k
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion measurableSet_gapSupportInterval
  have heq_S : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2 * gapDensity x)) =
      ∫⁻ x in S, ENNReal.ofReal (‖x‖ ^ 2 * gapDensity x) := by
    rw [← lintegral_indicator hS_meas]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, gapDensity_of_notMem_iUnion hx, mul_zero, ENNReal.ofReal_zero]
  rw [heq_S, lintegral_iUnion measurableSet_gapSupportInterval pairwise_disjoint_gapSupportInterval]
  have hterm : ∀ k : ℕ, ∫⁻ x in gapSupportInterval k, ENNReal.ofReal (‖x‖ ^ 2 * gapDensity x) ≤
      ENNReal.ofReal (4 * gapNormConst⁻¹ * ((k + 1 : ℝ) ^ 2)⁻¹) := fun k ↦ by
    set M_k : ℝ := 4 * gapNormConst⁻¹ * (k + 1 : ℝ) ^ 4
    have hpt : ∀ x ∈ gapSupportInterval k,
        ENNReal.ofReal (‖x‖ ^ 2 * gapDensity x) ≤ ENNReal.ofReal M_k := fun x hx ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      rw [gapDensity_of_mem hx, norm_sq_fin_one]
      rcases mem_gapSupportInterval_iff.1 hx with ⟨hx1, hx2⟩
      have hlen : (((k + 1 : ℝ) ^ 6)⁻¹) ≤ (k + 1 : ℝ) ^ 2 :=
        (inv_add_one_pow_six_le_one k).trans
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      have hx_nn : 0 ≤ x 0 := (by positivity : 0 ≤ (k + 1 : ℝ) ^ 2).trans hx1
      have hx_le : x 0 ≤ 2 * (k + 1 : ℝ) ^ 2 := by linarith
      have hsq_le : (x 0) ^ 2 ≤ 4 * (k + 1 : ℝ) ^ 4 := by
        have h1 : (x 0) ^ 2 ≤ (2 * (k + 1 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ hx_nn hx_le 2
        have h2 : (2 * (k + 1 : ℝ) ^ 2) ^ 2 = 4 * (k + 1 : ℝ) ^ 4 := by ring
        linarith
      dsimp [M_k]
      have hinv_nn : 0 ≤ gapNormConst⁻¹ := inv_nonneg.2 gapNormConst_pos.le
      exact (mul_le_mul_of_nonneg_right hsq_le hinv_nn).trans_eq (by ring)
    calc
      ∫⁻ x in gapSupportInterval k, ENNReal.ofReal (‖x‖ ^ 2 * gapDensity x)
        ≤ ∫⁻ _x in gapSupportInterval k, ENNReal.ofReal M_k :=
          setLIntegral_mono measurable_const hpt
      _ = ENNReal.ofReal M_k * volume (gapSupportInterval k) := by
          rw [lintegral_const, Measure.restrict_apply .univ, univ_inter]
      _ = ENNReal.ofReal (4 * gapNormConst⁻¹ * ((k + 1 : ℝ) ^ 2)⁻¹) := by
          have hM_nn : 0 ≤ M_k := by
            dsimp [M_k]; exact mul_nonneg (mul_nonneg (by positivity)
              (inv_nonneg.2 gapNormConst_pos.le)) (by positivity)
          rw [volume_gapSupportInterval, ← ENNReal.ofReal_mul hM_nn]
          congr 1; dsimp [M_k]
          have hne : (k + 1 : ℝ) ≠ 0 := by positivity
          field_simp
  refine (tsum_le_tsum hterm).trans_lt ?_
  have hsum2 : Summable (fun k : ℕ ↦ 4 * gapNormConst⁻¹ * ((k + 1 : ℝ) ^ 2)⁻¹) :=
    (summable_inv_add_one_pow one_lt_two).mul_left (4 * gapNormConst⁻¹)
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.2 gapNormConst_pos.le))
      (by positivity)) hsum2]
  exact ENNReal.ofReal_lt_top

/-! ### Auxiliary subinterval partitions and comparison cubes on a closed interval -/

private def intervalSubcell (a₀ L : ℝ) (m : ℕ) (j : Fin m) :
    Set (EuclideanSpace ℝ (Fin 1)) :=
  if j.val + 1 < m then
    {x | x 0 ∈ Set.Ico (a₀ + (j.val : ℝ) * (L / m)) (a₀ + ((j.val : ℝ) + 1) * (L / m))}
  else
    {x | x 0 ∈ Set.Icc (a₀ + (j.val : ℝ) * (L / m)) (a₀ + L)}

private lemma isPartitionCube_intervalSubcell (a₀ : ℝ) {L : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    IsPartitionCube (L / (m : ℝ)) (intervalSubcell a₀ L m j) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hsum : a₀ + (j.val : ℝ) * (L / m) + L / (m : ℝ) =
      a₀ + ((j.val : ℝ) + 1) * (L / m) := by ring
  rw [isPartitionCube_def]
  refine ⟨div_pos hL hm_pos, fun _ ↦ a₀ + (j.val : ℝ) * (L / m), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 := hsum ▸ hx 0
    dsimp [intervalSubcell]; split_ifs with hj
    · exact ⟨hx0.1.le, hx0.2⟩
    · have hcast : (j.val : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast Nat.le_antisymm j.isLt (not_lt.1 hj)
      exact ⟨hx0.1.le, (hx0.2.trans_eq (by rw [hcast, mul_div_cancel₀ _ hm_pos.ne'])).le⟩
  · rw [mem_closedCube_iff, Fin.forall_fin_one, hsum]
    dsimp [intervalSubcell] at hx; split_ifs at hx with hj
    · exact ⟨hx.1, hx.2.le⟩
    · have hcast : (j.val : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast Nat.le_antisymm j.isLt (not_lt.1 hj)
      rwa [hcast, mul_div_cancel₀ _ hm_pos.ne']

private lemma pairwise_disjoint_intervalSubcell (a₀ : ℝ) {L : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 1 ≤ m) :
    Pairwise (fun i j : Fin m ↦
      Disjoint (intervalSubcell a₀ L m i) (intervalSubcell a₀ L m j)) := by
  have hstep_nn : 0 ≤ L / (m : ℝ) := (div_pos hL (Nat.cast_pos.2 hm)).le
  intro i j hij
  wlog hlt : i.val < j.val generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) (Fin.val_ne_of_ne hij.symm))).symm
  rw [Set.disjoint_left]; intro x hxi hxj
  dsimp [intervalSubcell] at hxi hxj
  rw [ite_eq_left (by omega : i.val + 1 < m)] at hxi
  have hnat : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hij_le : a₀ + ((i.val : ℝ) + 1) * (L / m) ≤ a₀ + (j.val : ℝ) * (L / m) := by
    linarith [mul_le_mul_of_nonneg_right hnat hstep_nn]
  split_ifs at hxj <;> linarith [hxi.2, hxj.1]

private lemma iUnion_intervalSubcell_eq_closedCube (a₀ : ℝ) {L : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 1 ≤ m) :
    (⋃ j : Fin m, intervalSubcell a₀ L m j) = closedCube (fun _ : Fin 1 ↦ a₀) L := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hstep : 0 < L / (m : ℝ) := div_pos hL hm_pos
  ext x; simp only [mem_iUnion, mem_closedCube_iff, Fin.forall_fin_one]
  constructor
  · rintro ⟨j, hj⟩
    have hj0 : 0 ≤ (j.val : ℝ) * (L / m) := by positivity
    dsimp [intervalSubcell] at hj; split_ifs at hj with hlt
    · have hnat : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt.le
      have hle : ((j.val : ℝ) + 1) * (L / m) ≤ L :=
        (mul_le_mul_of_nonneg_right hnat hstep.le).trans_eq (mul_div_cancel₀ _ hm_pos.ne')
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · exact ⟨by linarith [hj.1], hj.2⟩
  · rintro ⟨hx0, hx1⟩
    rcases hx1.eq_or_lt with hx_eq | hx_lt
    · refine ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, ?_⟩
      dsimp [intervalSubcell]; rw [ite_eq_right (by omega)]
      have hnat : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
      have hle : ((m - 1 : ℕ) : ℝ) * (L / m) ≤ L :=
        (mul_le_mul_of_nonneg_right hnat hstep.le).trans_eq (mul_div_cancel₀ _ hm_pos.ne')
      exact ⟨by linarith, hx_eq.le⟩
    · set t : ℝ := (x 0 - a₀) / (L / m)
      have ht_nn : 0 ≤ t := div_nonneg (by linarith) hstep.le
      have ht_lt : t < m := by rw [div_lt_iff₀ hstep, mul_div_cancel₀ _ hm_pos.ne']; linarith
      refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht_nn).2 ht_lt⟩, ?_⟩
      have h1 : (⌊t⌋₊ : ℝ) * (L / m) ≤ x 0 - a₀ := by
        simpa [t, div_mul_cancel₀ _ hstep.ne'] using
          mul_le_mul_of_nonneg_right (Nat.floor_le ht_nn) hstep.le
      have h2 : x 0 - a₀ < ((⌊t⌋₊ : ℝ) + 1) * (L / m) := by
        simpa [t, div_mul_cancel₀ _ hstep.ne'] using
          mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) hstep
      dsimp [intervalSubcell]; split_ifs <;> exact ⟨by linarith, by linarith⟩

private noncomputable def intervalComparisonCube (a₀ L : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Set (EuclideanSpace ℝ (Fin 1)) :=
  if x 0 < a₀ + L / 4 then closedCube (fun _ ↦ x 0) (L / 4)
  else if x 0 ≤ a₀ + L - L / 4 then closedCube (fun _ ↦ x 0 - (L / 4) / 2) (L / 4)
  else closedCube (fun _ ↦ x 0 - L / 4) (L / 4)

private lemma intervalComparisonCube_spec {a₀ L : ℝ} (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ closedCube (fun _ : Fin 1 ↦ a₀) L) :
    x ∈ intervalComparisonCube a₀ L x ∧
      IsClosedCube (L / 4) (intervalComparisonCube a₀ L x) ∧
      intervalComparisonCube a₀ L x ⊆ closedCube (fun _ : Fin 1 ↦ a₀) L ∧
      ∃ Q, IsAnchoredCube ((L / 4) / 2) x Q ∧ Q ⊆ intervalComparisonCube a₀ L x := by
  rcases (mem_closedCube_iff.1 hx) 0 with ⟨hx1, hx2⟩
  have hr : 0 < L / 4 := by positivity
  dsimp only [intervalComparisonCube]; split_ifs with h1 h2
  · refine ⟨by rw [mem_closedCube_iff, Fin.forall_fin_one]; exact ⟨le_rfl, by linarith⟩,
      (isClosedCube_def _ _).2 ⟨hr, _, rfl⟩, fun z hz ↦ ?_,
      ⟨closedCube (fun i ↦ x i) ((L / 4) / 2),
        (isAnchoredCube_def ((L / 4) / 2) x _).2 ⟨half_pos hr, fun _ ↦ true, by simp⟩,
        fun z hz ↦ ?_⟩⟩
    · rcases (mem_closedCube_iff.1 hz) 0 with ⟨_, _⟩
      rw [mem_closedCube_iff, Fin.forall_fin_one]; exact ⟨by linarith, by linarith⟩
    · rcases (mem_closedCube_iff.1 hz) 0 with ⟨hz1, _⟩
      rw [mem_closedCube_iff, Fin.forall_fin_one]; exact ⟨hz1, by linarith⟩
  · refine ⟨by rw [mem_closedCube_iff, Fin.forall_fin_one]; exact ⟨by linarith, by linarith⟩,
      (isClosedCube_def _ _).2 ⟨hr, _, rfl⟩, fun z hz ↦ ?_,
      ⟨closedCube (fun i ↦ x i) ((L / 4) / 2),
        (isAnchoredCube_def ((L / 4) / 2) x _).2 ⟨half_pos hr, fun _ ↦ true, by simp⟩,
        fun z hz ↦ ?_⟩⟩
    · rcases (mem_closedCube_iff.1 hz) 0 with ⟨_, _⟩
      rw [mem_closedCube_iff, Fin.forall_fin_one]; exact ⟨by linarith, by linarith⟩
    · rcases (mem_closedCube_iff.1 hz) 0 with ⟨_, _⟩
      rw [mem_closedCube_iff, Fin.forall_fin_one]; exact ⟨by linarith, by linarith⟩
  · refine ⟨by rw [mem_closedCube_iff, Fin.forall_fin_one]; exact ⟨by linarith, by linarith⟩,
      (isClosedCube_def _ _).2 ⟨hr, _, rfl⟩, fun z hz ↦ ?_,
      ⟨closedCube (fun i ↦ x i - (L / 4) / 2) ((L / 4) / 2),
        (isAnchoredCube_def ((L / 4) / 2) x _).2 ⟨half_pos hr, fun _ ↦ false, by simp⟩,
        fun z hz ↦ ?_⟩⟩
    · rcases (mem_closedCube_iff.1 hz) 0 with ⟨_, _⟩
      rw [mem_closedCube_iff, Fin.forall_fin_one]; exact ⟨by linarith, by linarith⟩
    · rcases (mem_closedCube_iff.1 hz) 0 with ⟨_, _⟩
      rw [mem_closedCube_iff, Fin.forall_fin_one]; exact ⟨by linarith, by linarith⟩

private lemma isFssaWitness_const_interval {a₀ L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    {q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hq_eq : ∀ x, q x = c * (closedCube (fun _ : Fin 1 ↦ a₀) L).indicator (fun _ ↦ (1 : ℝ)) x) :
    IsFssaWitness q (L / 4) (intervalComparisonCube a₀ L)
      (fun m ↦ L / (m : ℝ)) (fun _ ↦ ∅) (intervalSubcell a₀ L) 1 ∧
      ∫⁻ y in closedCube (fun _ : Fin 1 ↦ a₀) L,
        logOscillation q (intervalComparisonCube a₀ L y) y ∂densityMeasure q = 0 := by
  set J : Set (EuclideanSpace ℝ (Fin 1)) := closedCube (fun _ : Fin 1 ↦ a₀) L with hJ_def
  have hsupp : posSupport q = J := by
    ext x; rw [mem_posSupport_iff, hq_eq]; by_cases hx : x ∈ J <;> simp [hx, hc]
  have hosc_zero : ∀ y ∈ J, logOscillation q (intervalComparisonCube a₀ L y) y = 0 := by
    intro y hy
    obtain ⟨hyC, _, hC_sub, _⟩ := intervalComparisonCube_spec hL hy
    have himg : q '' intervalComparisonCube a₀ L y = {c} := by
      ext v; simp only [mem_image, mem_singleton_iff]
      refine ⟨?_, fun hv ↦ ⟨y, hyC, by rw [hq_eq, indicator_of_mem hy, mul_one, hv]⟩⟩
      rintro ⟨z, hz, rfl⟩; rw [hq_eq, indicator_of_mem (hC_sub hz), mul_one]
    have hinf : sInf (q '' intervalComparisonCube a₀ L y) = c := by rw [himg, csInf_singleton]
    rw [logOscillation_of_pos (hinf ▸ hc), hq_eq, indicator_of_mem hy, mul_one, hinf,
      div_self hc.ne', Real.log_one, ENNReal.ofReal_zero]
  have hlint_zero :
      ∫⁻ y in J, logOscillation q (intervalComparisonCube a₀ L y) y ∂densityMeasure q = 0 := by
    rw [setLIntegral_congr_fun (measurableSet_closedCube _ L) fun y hy ↦ hosc_zero y hy,
      lintegral_zero]
  refine ⟨(isFssaWitness_def ..).2 ⟨fun m hm ↦ ?_, ?_, ?_, fun m _ _ ↦ ?_⟩, hlint_zero⟩
  · refine ⟨by simp, pairwise_disjoint_intervalSubcell a₀ hL hm,
      by rw [empty_union, hsupp, hJ_def, iUnion_intervalSubcell_eq_closedCube a₀ hL hm], ?_⟩
    refine (isAdjacentCubeFamily_def ..).2 ⟨isPartitionCube_intervalSubcell a₀ hL hm,
      fun i j hij ↦ (pairwise_disjoint_intervalSubcell a₀ hL hm hij).mono
        interior_subset interior_subset, fun _ ↦ ?_⟩
    have hcl : (⋃ j : Fin m, closure (intervalSubcell a₀ L m j)) = J := Subset.antisymm
      (iUnion_subset fun j ↦ (isClosed_closedCube _ L).closure_subset_iff.2
        (iUnion_intervalSubcell_eq_closedCube a₀ hL hm ▸ subset_iUnion _ j))
      (by rw [hJ_def, ← iUnion_intervalSubcell_eq_closedCube a₀ hL hm]
          exact iUnion_mono fun _ ↦ subset_closure)
    exact hcl ▸ (convex_closedCube _ L).isConnected (nonempty_closedCube _ hL.le)
  · refine ae_of_all _ fun y hy ↦ (continuousWithinAt_const (b := c)).congr (fun z hz ↦ ?_) ?_
    · rw [hsupp] at hz; rw [hq_eq, indicator_of_mem hz, mul_one]
    · rw [hsupp] at hy; rw [hq_eq, indicator_of_mem hy, mul_one]
  · refine ⟨by positivity, fun y hy ↦ ?_, ?_, by rw [hsupp, hlint_zero]; exact ENNReal.zero_lt_top⟩
    · obtain ⟨hyC, hC_cube, _, _⟩ := intervalComparisonCube_spec hL (hsupp ▸ hy)
      exact ⟨hyC, hC_cube⟩
    · have hzero_sub : (fun y : posSupport q ↦
          logOscillation q (intervalComparisonCube a₀ L y) y) = fun _ ↦ 0 :=
        funext fun y ↦ hosc_zero y.1 (hsupp ▸ y.2)
      exact hzero_sub ▸ measurable_const
  · refine ⟨fun _ hy ↦ hy.elim, fun y hy ↦ ?_⟩
    obtain ⟨_, _, hC_sub, Q, hQ_anc, hQ_sub⟩ :=
      intervalComparisonCube_spec hL (by rwa [sdiff_empty, hsupp] at hy)
    refine ⟨Q, hQ_anc, fun z hz ↦ ?_⟩
    rw [sdiff_empty, hsupp]; exact ⟨hQ_sub hz, hC_sub (hQ_sub hz)⟩

/-! ### Main membership and separation theorems for `gapDensity` -/

private lemma pieceMass_gapDensity (k : ℕ) :
    pieceMass gapDensity (gapSupportInterval k) =
      gapNormConst⁻¹ * ((k + 1 : ℝ) ^ 6)⁻¹ := by
  rw [pieceMass_def]
  have hcongr : EqOn gapDensity (fun _ ↦ gapNormConst⁻¹) (gapSupportInterval k) :=
    fun _ hx ↦ gapDensity_of_mem hx
  rw [setIntegral_congr_fun (measurableSet_gapSupportInterval k) hcongr, setIntegral_const,
    Measure.real_def, volume_gapSupportInterval, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, mul_comm]

private lemma normalizedPieceDensity_gapDensity (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    normalizedPieceDensity gapDensity (gapSupportInterval k) x =
      ((k + 1 : ℝ) ^ 6) * (gapSupportInterval k).indicator (fun _ ↦ (1 : ℝ)) x := by
  rw [normalizedPieceDensity_apply, pieceMass_gapDensity]
  by_cases hx : x ∈ gapSupportInterval k
  · rw [indicator_of_mem hx, indicator_of_mem hx, gapDensity_of_mem hx]
    have h1 : gapNormConst ≠ 0 := gapNormConst_pos.ne'
    have h2 : ((k + 1 : ℝ) ^ 6) ≠ 0 := by positivity
    field_simp
  · simp [hx]

/-- The gap-supported density `gapDensity` belongs to the countable-scale support-aware class
$\mathcal{F}_{\mathrm{CSSA}}$ on $\mathbb{R}^1$. -/
theorem gapDensity_mem_cssaClass : gapDensity ∈ cssaClass 1 := by
  let r : ℕ → ℝ := fun k ↦ ((k + 1 : ℝ) ^ 6)⁻¹ / 4
  let C : ℕ → EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun k ↦ intervalComparisonCube ((k + 1 : ℝ) ^ 2) (((k + 1 : ℝ) ^ 6)⁻¹)
  let h : ℕ → ℕ → ℝ := fun k m ↦ (((k + 1 : ℝ) ^ 6)⁻¹) / (m : ℝ)
  let A0 : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun _ _ ↦ ∅
  let A : (k : ℕ) → (m : ℕ) → Fin m → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun k ↦ intervalSubcell ((k + 1 : ℝ) ^ 2) (((k + 1 : ℝ) ^ 6)⁻¹)
  have hpiece : ∀ k : ℕ,
      IsFssaWitness (normalizedPieceDensity gapDensity (gapSupportInterval k))
        (r k) (C k) (h k) (A0 k) (A k) 1 ∧
      ∫⁻ y in gapSupportInterval k,
        logOscillation (normalizedPieceDensity gapDensity (gapSupportInterval k)) (C k y) y
          ∂densityMeasure (normalizedPieceDensity gapDensity (gapSupportInterval k)) = 0 :=
    fun k ↦ isFssaWitness_const_interval
      (L := ((k + 1 : ℝ) ^ 6)⁻¹) (c := (k + 1 : ℝ) ^ 6) (by positivity) (by positivity) fun x ↦ by
        rw [normalizedPieceDensity_gapDensity, gapSupportInterval_def]
  refine mem_cssaClass_iff.2 ⟨isProbDensity_gapDensity, gapSupportInterval, r, C, h, A0, A,
    fun _ ↦ 1, (isCssaWitness_def ..).2 ⟨?_, fun k _ ↦ (hpiece k).1, ?_, ?_⟩⟩
  · exact ⟨measurableSet_gapSupportInterval, pairwise_disjoint_gapSupportInterval,
      posSupport_gapDensity.symm⟩
  · simp_rw [fun k ↦ (hpiece k).2, mul_zero, tsum_zero]
    exact ENNReal.zero_lt_top
  · have hdom : Summable (fun k : ℕ ↦ 9 * gapNormConst⁻¹ * ((k + 1 : ℝ) ^ 2)⁻¹) :=
      (summable_inv_add_one_pow one_lt_two).mul_left (9 * gapNormConst⁻¹)
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (pieceMass_nonneg isProbDensity_gapDensity
        (measurableSet_gapSupportInterval k)) Real.posLog_nonneg)
      (fun k ↦ ?_) hdom
    rw [pieceMass_gapDensity]
    have h1rk : 1 / r k = 4 * (k + 1 : ℝ) ^ 6 := by
      dsimp [r]; have hne : ((k + 1 : ℝ) ^ 6) ≠ 0 := by positivity
      field_simp
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk4 : (k + 1 : ℝ) ≤ (k + 1 : ℝ) ^ 4 := by
      nlinarith [one_le_pow₀ (n := 3) hk1]
    have hone_le_k4 : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 4 := one_le_pow₀ hk1
    have hlog4 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlogk : Real.log (k + 1 : ℝ) ≤ (k + 1 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (k + 1 : ℝ))]
    have hposLog_le : Real.posLog (1 / r k) ≤ 9 * (k + 1 : ℝ) ^ 4 := by
      rw [h1rk, Real.posLog_apply]; refine max_le (by positivity) ?_
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]; linarith
    have hmul := mul_le_mul_of_nonneg_left hposLog_le
      (mul_nonneg (inv_nonneg.2 gapNormConst_pos.le) (by positivity : 0 ≤ ((k + 1 : ℝ) ^ 6)⁻¹))
    refine hmul.trans_eq ?_
    have hne : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp

/-- The gap-supported density `gapDensity` does not belong to the fixed-scale support-aware class
$\mathcal{F}_{\mathrm{FSSA}}$ on $\mathbb{R}^1$. -/
theorem gapDensity_notMem_fssaClass : gapDensity ∉ fssaClass 1 := by
  rintro hf
  obtain ⟨hf_prob, r, C, h, A0, A, M, hw⟩ := mem_fssaClass_iff.1 hf
  rcases (isFssaWitness_def ..).1 hw with ⟨_, _, ⟨hr, hCy, _, _⟩, _⟩
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (r⁻¹)
  have hr_gt_len : (((k + 1 : ℝ) ^ 6)⁻¹) < r := by
    have hk1 : r⁻¹ < (k + 1 : ℝ) := by linarith [hk_gt]
    have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_pow : (k + 1 : ℝ) ≤ (k + 1 : ℝ) ^ 6 := by nlinarith [one_le_pow₀ (n := 5) h1]
    exact inv_lt_of_inv_lt₀ hr (hk1.trans_le hk_pow)
  have hlen_pos : 0 < ((k + 1 : ℝ) ^ 6)⁻¹ := by positivity
  have hnot_pos : ∀ y ∈ gapSupportInterval k, ¬ 0 < sInf (gapDensity '' C y) := by
    intro y hy hpos
    obtain ⟨hyC, hC_cube⟩ := hCy y (posSupport_gapDensity ▸ mem_iUnion.2 ⟨k, hy⟩)
    obtain ⟨_, a, hC_eq⟩ := (isClosedCube_def r (C y)).1 hC_cube
    rcases (mem_closedCube_iff.1 (hC_eq ▸ hyC)) 0 with ⟨hya1, hya2⟩
    rcases mem_gapSupportInterval_iff.1 hy with ⟨hyk1, hyk2⟩
    have hex_zero : ∃ z ∈ C y, gapDensity z = 0 := by
      by_cases ha_lt : a 0 < (k + 1 : ℝ) ^ 2
      · let z₀ : ℝ := max (a 0) ((k + 1 : ℝ) ^ 2 - 1 / 2)
        let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ z₀)
        have hz0 : z 0 = z₀ := rfl
        have hz_lt_sq : z₀ < (k + 1 : ℝ) ^ 2 := max_lt ha_lt (by linarith)
        have hz_gt_lo : (k + 1 : ℝ) ^ 2 - 1 < z₀ :=
          by linarith [le_max_right (a 0) ((k + 1 : ℝ) ^ 2 - 1 / 2)]
        have hzC : z ∈ C y := by
          rw [hC_eq, mem_closedCube_iff, Fin.forall_fin_one, hz0]
          exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
        refine ⟨z, hzC, gapDensity_of_notMem_iUnion fun hzU ↦ ?_⟩
        rcases mem_iUnion.1 hzU with ⟨m, hzm⟩
        rcases eq_or_ne k m with rfl | hkm
        · rcases mem_gapSupportInterval_iff.1 hzm with ⟨hz1, _⟩; rw [hz0] at hz1; linarith
        · exact gapSupportInterval_isolated hkm.symm (hz0 ▸ hz_gt_lo)
            (by rw [hz0]; linarith) hzm
      · have ha_ge : (k + 1 : ℝ) ^ 2 ≤ a 0 := not_lt.1 ha_lt
        let z₀ : ℝ := min (a 0 + r) ((k + 1 : ℝ) ^ 2 + ((k + 1 : ℝ) ^ 6)⁻¹ + 1 / 2)
        let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ z₀)
        have hz0 : z 0 = z₀ := rfl
        have hz_gt_rt : (k + 1 : ℝ) ^ 2 + ((k + 1 : ℝ) ^ 6)⁻¹ < z₀ :=
          lt_min (by linarith) (by linarith)
        have hz_lt_hi : z₀ < (k + 1 : ℝ) ^ 2 + ((k + 1 : ℝ) ^ 6)⁻¹ + 1 := by
          linarith [min_le_right (a 0 + r) ((k + 1 : ℝ) ^ 2 + ((k + 1 : ℝ) ^ 6)⁻¹ + 1 / 2)]
        have hzC : z ∈ C y := by
          rw [hC_eq, mem_closedCube_iff, Fin.forall_fin_one, hz0]
          exact ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩
        refine ⟨z, hzC, gapDensity_of_notMem_iUnion fun hzU ↦ ?_⟩
        rcases mem_iUnion.1 hzU with ⟨m, hzm⟩
        rcases eq_or_ne k m with rfl | hkm
        · rcases mem_gapSupportInterval_iff.1 hzm with ⟨_, hz2⟩; rw [hz0] at hz2; linarith
        · exact gapSupportInterval_isolated hkm.symm (by rw [hz0]; linarith)
            (hz0 ▸ hz_lt_hi) hzm
    obtain ⟨z, hzC, hfz⟩ := hex_zero
    have hbdd : BddBelow (gapDensity '' C y) :=
      ⟨0, by rintro _ ⟨w, -, rfl⟩; exact hf_prob.nonneg w⟩
    linarith [hfz ▸ csInf_le hbdd ⟨z, hzC, rfl⟩]
  have hnull : densityMeasure gapDensity {y | ¬ 0 < sInf (gapDensity '' C y)} = 0 :=
    ae_iff.1 ((ae_pos_sInf_of_isFssaWitness hf_prob hw).mono fun _ h ↦ h.2.1)
  have hJ_zero : densityMeasure gapDensity (gapSupportInterval k) = 0 :=
    measure_mono_null (fun y hy ↦ hnot_pos y hy) hnull
  have hJ_pos : 0 < densityMeasure gapDensity (gapSupportInterval k) := by
    rw [densityMeasure_apply gapDensity (measurableSet_gapSupportInterval k),
      ← ofReal_integral_eq_lintegral_ofReal hf_prob.integrable.integrableOn
        (ae_restrict_of_ae (ae_of_all _ hf_prob.nonneg)),
      ← pieceMass_def, pieceMass_gapDensity]
    exact ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 gapNormConst_pos) (by positivity))
  exact hJ_pos.ne' hJ_zero

/-- The gap-supported density `gapDensity` does not belong to the finite log-moment class
$\mathcal{F}_{\mathrm{Ent}}$ on $\mathbb{R}^1$. -/
theorem gapDensity_notMem_entClass : gapDensity ∉ entClass 1 := by
  intro hf
  have hpos := (mem_entClass_iff.1 hf).2.2.1 0
  have hnot : (0 : EuclideanSpace ℝ (Fin 1)) ∉ ⋃ k : ℕ, gapSupportInterval k := by
    rintro hx
    rcases mem_iUnion.1 hx with ⟨k, hxk⟩
    rcases mem_gapSupportInterval_iff.1 hxk with ⟨h1, _⟩
    simp only [PiLp.zero_apply] at h1
    have hk_pos : 0 < (k + 1 : ℝ) ^ 2 := by positivity
    linarith
  rw [gapDensity_of_notMem_iUnion hnot] at hpos
  exact lt_irrefl 0 hpos

/-- The Kullback–Leibler infimum from `gapDensity` to the finite Gaussian mixture class
$\mathcal{M}$ vanishes. -/
theorem iInf_densityKL_gapDensity_eq_zero :
    (⨅ g ∈ gmmClass 1, densityKL gapDensity g) = 0 :=
  (iInf_densityKL_eq_zero_iff_of_mem_cssaClass gapDensity_mem_cssaClass).2
    hasFiniteSecondMoment_gapDensity

/-- On $\mathbb{R}^1$, the fixed-scale support-aware class $\mathcal{F}_{\mathrm{FSSA}}$ is a
strict subset of the countable-scale support-aware class $\mathcal{F}_{\mathrm{CSSA}}$. -/
theorem fssaClass_ssubset_cssaClass : fssaClass 1 ⊂ cssaClass 1 :=
  Set.ssubset_iff_subset_ne.2 ⟨fssaClass_subset_cssaClass, fun h ↦
    gapDensity_notMem_fssaClass (h ▸ gapDensity_mem_cssaClass)⟩

/-- Combined summary of the gap-supported counterexample separating $\mathcal{F}_{\mathrm{CSSA}}$
from $\mathcal{F}_{\mathrm{FSSA}}$ and $\mathcal{F}_{\mathrm{Ent}}$. -/
theorem gapDensity_counterexample :
    IsProbDensity gapDensity ∧
      HasFiniteSecondMoment gapDensity ∧
      gapDensity ∈ cssaClass 1 ∧
      gapDensity ∉ fssaClass 1 ∧
      gapDensity ∉ entClass 1 ∧
      fssaClass 1 ⊂ cssaClass 1 :=
  ⟨isProbDensity_gapDensity, hasFiniteSecondMoment_gapDensity, gapDensity_mem_cssaClass,
    gapDensity_notMem_fssaClass, gapDensity_notMem_entClass, fssaClass_ssubset_cssaClass⟩

/-- The countable-scale support-aware class $\mathcal{F}_{\mathrm{CSSA}}$ is not contained in the
finite log-moment class $\mathcal{F}_{\mathrm{Ent}}$ on $\mathbb{R}^1$. -/
theorem not_cssaClass_subset_entClass : ¬ (cssaClass 1 ⊆ entClass 1) :=
  fun h ↦ gapDensity_notMem_entClass (h gapDensity_mem_cssaClass)

/-! ### Fat Cantor sets and explicit construction on the unit interval -/

/-- A subset $A \subseteq \mathbb{R}^1$ is a fat Cantor set if $A \subseteq [0, 1]$, $A$ is
compact, $A$ is nowhere dense, and $A$ has strictly positive Lebesgue measure. -/
def IsFatCantorSet (A : Set (EuclideanSpace ℝ (Fin 1))) : Prop :=
  A ⊆ closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) 1 ∧
    IsCompact A ∧
    IsNowhereDense A ∧
    0 < volume A

/-- Unfolding characterization for `IsFatCantorSet`. -/
theorem isFatCantorSet_def (A : Set (EuclideanSpace ℝ (Fin 1))) :
    IsFatCantorSet A ↔
      A ⊆ closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) 1 ∧
        IsCompact A ∧
        IsNowhereDense A ∧
        0 < volume A := by
  rfl

private def ratDecodeReal (k : ℕ) : ℝ :=
  ((Encodable.decode (α := ℚ) k).getD 0 : ℝ)

private noncomputable def fatCantorGap (k : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Ioo (ratDecodeReal k - (1 / 2 : ℝ) ^ (k + 3))
    (ratDecodeReal k + (1 / 2 : ℝ) ^ (k + 3))}

/-- Explicit fat Cantor set in $[0, 1] \subseteq \mathbb{R}^1$ obtained by removing an open
interval of half-width $2^{-(k+3)}$ around the $k$-th enumerated rational number for every
$k \in \mathbb{N}$. -/
noncomputable def fatCantorExample : Set (EuclideanSpace ℝ (Fin 1)) :=
  closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) 1 \ ⋃ k : ℕ, fatCantorGap k

/-- The explicit set `fatCantorExample` is a fat Cantor set. -/
theorem isFatCantorSet_fatCantorExample : IsFatCantorSet fatCantorExample := by
  have hopen : IsOpen (⋃ k : ℕ, fatCantorGap k) :=
    isOpen_iUnion fun k ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hcomp : IsCompact fatCantorExample :=
    IsCompact.of_isClosed_subset (isCompact_closedCube _ 1)
      ((isClosed_closedCube _ 1).sdiff hopen) sdiff_subset
  refine (isFatCantorSet_def _).2 ⟨sdiff_subset, hcomp, ?_, ?_⟩
  · change interior (closure fatCantorExample) = ∅
    rw [hcomp.isClosed.closure_eq]
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : x 0 < x 0 + ε / 2)
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (q : ℝ))
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, norm_fin_one, PiLp.sub_apply]
      change |(q : ℝ) - x 0| < ε
      rw [abs_of_pos (by linarith)]
      linarith
    have hy_mem : y ∈ fatCantorExample := hball hy_ball
    let k : ℕ := Encodable.encode q
    have hdec : ratDecodeReal k = (q : ℝ) := by
      dsimp [ratDecodeReal, k]
      rw [Encodable.encodek]
      rfl
    have hy_gap : y ∈ fatCantorGap k := by
      dsimp [fatCantorGap, y]
      rw [hdec]
      have hw : 0 < (1 / 2 : ℝ) ^ (k + 3) := by positivity
      exact ⟨by linarith, by linarith⟩
    exact hy_mem.2 (mem_iUnion.2 ⟨k, hy_gap⟩)
  · have hgap_vol : ∀ k : ℕ, volume (fatCantorGap k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) :=
      fun k ↦ by
      have hsub : fatCantorGap k ⊆
          closedCube (fun _ ↦ ratDecodeReal k - (1 / 2 : ℝ) ^ (k + 3))
            ((1 / 2 : ℝ) ^ (k + 2)) := by
        intro x hx
        rw [mem_closedCube_iff, Fin.forall_fin_one]
        dsimp [fatCantorGap] at hx
        exact ⟨hx.1.le, hx.2.le.trans_eq (by ring)⟩
      exact (measure_mono hsub).trans_eq
        (by rw [volume_closedCube _ (by positivity), pow_one])
    have hhasSum : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) (1 / 2) := by
      have h := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((1 / 2 : ℝ) ^ 2)
      have heq_fn : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) =
          fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) :=
        funext fun k ↦ by rw [← pow_add, add_comm 2 k]
      have hval : (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2)⁻¹ = 1 / 2 := by norm_num
      rwa [heq_fn, hval] at h
    have hu_le : volume (⋃ k : ℕ, fatCantorGap k) ≤ ENNReal.ofReal (1 / 2) := by
      calc
        volume (⋃ k : ℕ, fatCantorGap k)
          ≤ ∑' k : ℕ, volume (fatCantorGap k) := measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := tsum_le_tsum hgap_vol
        _ = ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhasSum.summable,
              hhasSum.tsum_eq]
    have hvol_unit : volume (closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) 1) = 1 := by
      rw [volume_closedCube _ zero_le_one, pow_one, ENNReal.ofReal_one]
    have hcover : closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) 1 ⊆
        fatCantorExample ∪ ⋃ k : ℕ, fatCantorGap k := fun x hx ↦ by
      by_cases hg : x ∈ ⋃ k : ℕ, fatCantorGap k
      · exact Or.inr hg
      · exact Or.inl ⟨hx, hg⟩
    have h1_le : (1 : ℝ≥0∞) ≤ volume fatCantorExample + ENNReal.ofReal (1 / 2) := by
      calc
        (1 : ℝ≥0∞) = volume (closedCube (fun _ : Fin 1 ↦ (0 : ℝ)) 1) := hvol_unit.symm
        _ ≤ volume (fatCantorExample ∪ ⋃ k : ℕ, fatCantorGap k) := measure_mono hcover
        _ ≤ volume fatCantorExample + volume (⋃ k : ℕ, fatCantorGap k) := measure_union_le _ _
        _ ≤ volume fatCantorExample + ENNReal.ofReal (1 / 2) := add_le_add le_rfl hu_le
    refine pos_iff_ne_zero.2 fun hzero ↦ ?_
    rw [hzero, zero_add, ← ENNReal.ofReal_one] at h1_le
    have hlt : ENNReal.ofReal (1 / 2) < ENNReal.ofReal 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
    exact h1_le.not_gt hlt

/-- There exists a fat Cantor set in $\mathbb{R}^1$. -/
theorem exists_isFatCantorSet : ∃ A : Set (EuclideanSpace ℝ (Fin 1)), IsFatCantorSet A :=
  ⟨fatCantorExample, isFatCantorSet_fatCantorExample⟩

/-! ### Normalized indicator density on a fat Cantor set and non-exhaustiveness -/

/-- Normalized indicator density $f^\dagger(x) = \lambda(A)^{-1} \mathbf{1}_A(x)$ associated with a
subset $A \subseteq \mathbb{R}^1$. -/
noncomputable def fatCantorDensity (A : Set (EuclideanSpace ℝ (Fin 1)))
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ((volume A).toReal)⁻¹ * A.indicator (fun _ ↦ (1 : ℝ)) x

/-- Unfolding equation for `fatCantorDensity`. -/
theorem fatCantorDensity_def (A : Set (EuclideanSpace ℝ (Fin 1))) :
    fatCantorDensity A =
      fun x ↦ ((volume A).toReal)⁻¹ * A.indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

/-- Pointwise evaluation of `fatCantorDensity`. -/
@[simp, grind =]
theorem fatCantorDensity_apply (A : Set (EuclideanSpace ℝ (Fin 1)))
    (x : EuclideanSpace ℝ (Fin 1)) :
    fatCantorDensity A x =
      ((volume A).toReal)⁻¹ * A.indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

private lemma IsFatCantorSet.measurableSet {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : IsFatCantorSet A) : MeasurableSet A :=
  ((isFatCantorSet_def A).1 hA).2.1.isClosed.measurableSet

private lemma IsFatCantorSet.toReal_volume_pos {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : IsFatCantorSet A) : 0 < (volume A).toReal := by
  rcases (isFatCantorSet_def A).1 hA with ⟨_, hcomp, _, hpos⟩
  exact ENNReal.toReal_pos hpos.ne' hcomp.measure_lt_top.ne

private lemma posSupport_fatCantorDensity {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : IsFatCantorSet A) : posSupport (fatCantorDensity A) = A := by
  ext x
  have hc : 0 < ((volume A).toReal)⁻¹ := inv_pos.2 hA.toReal_volume_pos
  by_cases hx : x ∈ A <;> simp [mem_posSupport_iff, hx, hc]

/-- For every fat Cantor set $A$, `fatCantorDensity A` is a probability density on $\mathbb{R}^1$.
-/
theorem isProbDensity_fatCantorDensity {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : IsFatCantorSet A) : IsProbDensity (fatCantorDensity A) := by
  have hc_pos : 0 < (volume A).toReal := hA.toReal_volume_pos
  rw [isProbDensity_def, fatCantorDensity_def]
  refine ⟨measurable_const.mul (measurable_const.indicator hA.measurableSet),
    fun x ↦ mul_nonneg (inv_nonneg.2 hc_pos.le) (indicator_nonneg (fun _ _ ↦ zero_le_one) x), ?_⟩
  rw [integral_const_mul, integral_indicator hA.measurableSet, setIntegral_const, smul_eq_mul,
    mul_one, Measure.real_def, inv_mul_cancel₀ hc_pos.ne']

/-- For every fat Cantor set $A$, `fatCantorDensity A` has finite second moment on $\mathbb{R}^1$.
-/
theorem hasFiniteSecondMoment_fatCantorDensity {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : IsFatCantorSet A) : HasFiniteSecondMoment (fatCantorDensity A) := by
  have hprob := isProbDensity_fatCantorDensity hA
  have hsub := ((isFatCantorSet_def A).1 hA).1
  rw [hasFiniteSecondMoment_def]
  refine hprob.integrable.mono'
    (((continuous_norm.pow 2).measurable).mul hprob.measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hprob.nonneg x))]
  by_cases hx : x ∈ A
  · rcases (mem_closedCube_iff.1 (hsub hx)) 0 with ⟨hx0, hx1⟩
    rw [zero_add] at hx1
    have hnorm_le : ‖x‖ ^ 2 ≤ 1 := by
      rw [norm_sq_fin_one]
      nlinarith
    calc
      ‖x‖ ^ 2 * fatCantorDensity A x ≤ 1 * fatCantorDensity A x :=
        mul_le_mul_of_nonneg_right hnorm_le (hprob.nonneg x)
      _ = fatCantorDensity A x := one_mul _
  · simp [hx]

/-- For every fat Cantor set $A$, `fatCantorDensity A` does not belong to the finite log-moment
class $\mathcal{F}_{\mathrm{Ent}}$ on $\mathbb{R}^1$. -/
theorem fatCantorDensity_notMem_entClass {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : IsFatCantorSet A) : fatCantorDensity A ∉ entClass 1 := by
  intro hf
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  have hpos := (mem_entClass_iff.1 hf).2.2.1 x₀
  have hx₀_not : x₀ ∉ A := by
    intro hxA
    rcases (mem_closedCube_iff.1 (((isFatCantorSet_def A).1 hA).1 hxA)) 0 with ⟨h0, _⟩
    change (0 : ℝ) ≤ -1 at h0
    linarith
  simp [hx₀_not] at hpos

/-- For every fat Cantor set $A$, `fatCantorDensity A` does not belong to the countable-scale
support-aware class $\mathcal{F}_{\mathrm{CSSA}}$ on $\mathbb{R}^1$. -/
theorem fatCantorDensity_notMem_cssaClass {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : IsFatCantorSet A) : fatCantorDensity A ∉ cssaClass 1 := by
  rintro hf
  obtain ⟨hf_prob, Y, r, C, h, A0, Apart, M, hw⟩ := mem_cssaClass_iff.1 hf
  rcases (isCssaWitness_def ..).1 hw with ⟨⟨hY_meas, hY_disj, hY_union⟩, hpiece, _, _⟩
  have hsum := hasSum_pieceMass hf_prob hY_meas hY_disj hY_union
  have hex_pos : ∃ ℓ : ℕ, 0 < pieceMass (fatCantorDensity A) (Y ℓ) := by
    by_contra! hle
    have hzero : ∀ ℓ, pieceMass (fatCantorDensity A) (Y ℓ) = 0 := fun ℓ ↦
      le_antisymm (hle ℓ) (pieceMass_nonneg hf_prob (hY_meas ℓ))
    have h01 : (0 : ℝ) = 1 := hasSum_zero.unique (by simpa [hzero] using hsum)
    norm_num at h01
  obtain ⟨ℓ, hp_pos⟩ := hex_pos
  set f_ℓ := normalizedPieceDensity (fatCantorDensity A) (Y ℓ)
  have hf_ℓ_prob : IsProbDensity f_ℓ :=
    isProbDensity_normalizedPieceDensity hf_prob (hY_meas ℓ) hp_pos
  have hw_ℓ := hpiece ℓ hp_pos
  have hprob_meas : IsProbabilityMeasure (densityMeasure f_ℓ) :=
    hf_ℓ_prob.isProbabilityMeasure_densityMeasure
  obtain ⟨y, hy_supp, hinf_pos, _⟩ := (ae_pos_sInf_of_isFssaWitness hf_ℓ_prob hw_ℓ).exists
  rcases (isFssaWitness_def ..).1 hw_ℓ with ⟨_, _, ⟨hr_pos, hCy, _, _⟩, _⟩
  obtain ⟨_, hC_cube⟩ := hCy y hy_supp
  obtain ⟨_, a, hC_eq⟩ := (isClosedCube_def (r ℓ) (C ℓ y)).1 hC_cube
  have hC_sub_A : C ℓ y ⊆ A := by
    intro z hz
    have hbdd : BddBelow (f_ℓ '' C ℓ y) :=
      ⟨0, by rintro _ ⟨w, -, rfl⟩; exact hf_ℓ_prob.nonneg w⟩
    have hfz_pos : 0 < f_ℓ z := hinf_pos.trans_le (csInf_le hbdd ⟨z, hz, rfl⟩)
    have hz_supp : z ∈ posSupport f_ℓ := mem_posSupport_iff.2 hfz_pos
    rw [posSupport_normalizedPieceDensity hp_pos, posSupport_fatCantorDensity hA] at hz_supp
    exact hz_supp.2
  let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun i ↦ a i + r ℓ / 2)
  have hw_int : w ∈ interior (C ℓ y) := by
    rw [hC_eq, interior_closedCube]
    intro i
    change a i < a i + r ℓ / 2 ∧ a i + r ℓ / 2 < a i + r ℓ
    exact ⟨by linarith, by linarith⟩
  have hw_cl : w ∈ interior (closure A) :=
    interior_mono (hC_sub_A.trans subset_closure) hw_int
  have hnd : interior (closure A) = ∅ := ((isFatCantorSet_def A).1 hA).2.2.1
  rw [hnd] at hw_cl
  exact hw_cl

private lemma abs_log_div_le_of_lower_bound {u v b : ℝ} (hb : 0 < b) (hu : b ≤ u) (hv : b ≤ v) :
    |Real.log (u / v)| ≤ |u - v| / b := by
  have hu_pos : 0 < u := hb.trans_le hu
  have hv_pos : 0 < v := hb.trans_le hv
  rcases le_total v u with hvu | huv
  · have hge1 : 1 ≤ u / v := (one_le_div hv_pos).2 hvu
    rw [abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonneg (sub_nonneg.2 hvu)]
    calc
      Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
      _ = (u - v) / v := by rw [sub_div, div_self hv_pos.ne']
      _ ≤ (u - v) / b := div_le_div_of_nonneg_left (sub_nonneg.2 hvu) hb hv
  · have hge1 : 1 ≤ v / u := (one_le_div hu_pos).2 huv
    have hinv : Real.log (u / v) = -Real.log (v / u) := by rw [← Real.log_inv, inv_div]
    rw [hinv, abs_neg, abs_of_nonneg (Real.log_nonneg hge1), abs_of_nonpos (sub_nonpos.2 huv),
      neg_sub]
    calc
      Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
      _ = (v - u) / u := by rw [sub_div, div_self hu_pos.ne']
      _ ≤ (v - u) / b := div_le_div_of_nonneg_left (sub_nonneg.2 huv) hb hu

private lemma exists_mem_gmmClass_densityKL_fatCantorDensity_le
    {A : Set (EuclideanSpace ℝ (Fin 1))} (hA : IsFatCantorSet A) (m : ℕ) :
    ∃ g ∈ gmmClass 1,
      densityKL (fatCantorDensity A) g ≤
        ENNReal.ofReal ((((volume A).toReal)⁻¹ + 1) / (m + 1 : ℝ)) := by
  rcases (isFatCantorSet_def A).1 hA with ⟨hA_sub, hA_comp, _, _⟩
  set f := fatCantorDensity A
  have hf : IsProbDensity f := isProbDensity_fatCantorDensity hA
  have hprob_F : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  set vA : ℝ := (volume A).toReal
  have hvA_pos : 0 < vA := hA.toReal_volume_pos
  set c : ℝ := vA⁻¹
  have hc_pos : 0 < c := inv_pos.2 hvA_pos
  set δ : ℝ := ((m + 1 : ℝ))⁻¹
  have hδ_pos : 0 < δ := by positivity
  let B_open : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (-1 : ℝ) 2}
  have hB_open : IsOpen B_open := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hA_sub_B : A ⊆ B_open := fun x hx ↦ by
    rcases (mem_closedCube_iff.1 (hA_sub hx)) 0 with ⟨hx0, hx1⟩; rw [zero_add] at hx1
    exact ⟨by linarith, by linarith⟩
  have hB_vol_lt : volume B_open < ⊤ := by
    have hsub_cube : B_open ⊆ closedCube (fun _ ↦ (-1 : ℝ)) 3 := fun x hx ↦ by
      rw [mem_closedCube_iff, Fin.forall_fin_one]; exact ⟨hx.1.le, by linarith [hx.2]⟩
    exact (measure_mono hsub_cube).trans_lt
      (by rw [volume_closedCube _ (by norm_num)]; exact ENNReal.ofReal_lt_top)
  obtain ⟨U, hAU, hU_open, hU_vol⟩ :=
    hA_comp.exists_isOpen_lt_add (μ := volume) (ENNReal.ofReal_pos.2 hδ_pos).ne'
  set O : Set (EuclideanSpace ℝ (Fin 1)) := U ∩ B_open
  have hAO : A ⊆ O := subset_inter hAU hA_sub_B
  have hO_open : IsOpen O := hU_open.inter hB_open
  have hO_vol_lt : volume O < ⊤ := (measure_mono inter_subset_right).trans_lt hB_vol_lt
  have hO_toReal_le : (volume O).toReal ≤ vA + δ := by
    have hle : volume O ≤ volume A + ENNReal.ofReal δ :=
      (measure_mono inter_subset_left).trans hU_vol.le
    have hne : volume A + ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hA_comp.measure_lt_top.ne, ENNReal.ofReal_ne_top⟩
    exact (ENNReal.toReal_mono hne hle).trans_eq
      (by rw [ENNReal.toReal_add hA_comp.measure_lt_top.ne ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hδ_pos.le])
  obtain ⟨u, hu0, hu1, hu_Icc⟩ := exists_continuous_zero_one_of_isClosed
    hO_open.isClosed_compl hA_comp.isClosed (Set.disjoint_compl_left_iff_subset.2 hAO)
  have hu_ge : ∀ x, A.indicator (fun _ ↦ (1 : ℝ)) x ≤ u x := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, hu1 hx]; rfl
    · rw [indicator_of_notMem hx]; exact (hu_Icc x).1
  have hu_le : ∀ x, u x ≤ O.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx]; exact (hu_Icc x).2
    · have hx_compl : x ∈ Oᶜ := hx; rw [indicator_of_notMem hx, hu0 hx_compl]; rfl
  have hint_A : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff hA.measurableSet).2
      (integrableOn_const (hs := hA_comp.measure_lt_top.ne))
  have hint_O : Integrable (O.indicator (fun _ ↦ (1 : ℝ))) volume :=
    (integrable_indicator_iff hO_open.measurableSet).2 (integrableOn_const (hs := hO_vol_lt.ne))
  have hint_u : Integrable u volume :=
    hint_O.mono' u.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hu_Icc x).1]; exact hu_le x)
  set I_m : ℝ := ∫ x, u x
  have hvA_le_I : vA ≤ I_m := by
    have heq : ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x = vA := by
      rw [integral_indicator hA.measurableSet, setIntegral_const, Measure.real_def, smul_eq_mul,
        mul_one]
    exact heq ▸ integral_mono hint_A hint_u hu_ge
  have hI_le_add : I_m ≤ vA + δ := by
    have heq : ∫ x, O.indicator (fun _ ↦ (1 : ℝ)) x = (volume O).toReal := by
      rw [integral_indicator hO_open.measurableSet, setIntegral_const, Measure.real_def,
        smul_eq_mul, mul_one]
    exact (integral_mono hint_u hint_O hu_le).trans (heq.trans_le hO_toReal_le)
  have hI_pos : 0 < I_m := hvA_pos.trans_le hvA_le_I
  set c_m : ℝ := I_m⁻¹
  have hc_m_pos : 0 < c_m := inv_pos.2 hI_pos
  let s_m : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ c_m * u x
  have hs_prob : IsProbDensity s_m := by
    rw [isProbDensity_def]; refine ⟨(continuous_const.mul u.continuous).measurable,
      fun x ↦ mul_nonneg hc_m_pos.le (hu_Icc x).1, ?_⟩
    dsimp [s_m]; rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  have hs_cont : Continuous s_m := continuous_const.mul u.continuous
  set η_m : ℝ := c_m / (2 * (m + 2 : ℝ))
  obtain ⟨g, hg_mem, -, hg_close⟩ :=
    exists_mem_gmmClass_abs_sub_lt_on_closedBall hs_prob hs_cont
      (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < η_m)
  have hg_prob : IsProbDensity g := isProbDensity_of_mem_gmmClass hg_mem
  have hg_pos : ∀ x, 0 < g x := pos_of_mem_gmmClass hg_mem
  have hlog_bound : ∀ x ∈ A, |Real.log (f x / g x)| ≤ (c + 1) / (m + 1 : ℝ) := by
    intro x hx
    rcases (mem_closedCube_iff.1 (hA_sub hx)) 0 with ⟨hx0, hx1⟩; rw [zero_add] at hx1
    have hx_ball : x ∈ Metric.closedBall 0 2 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one, abs_of_nonneg hx0]; linarith
    have hs_eq : s_m x = c_m := by dsimp [s_m]; rw [hu1 hx, Pi.one_apply, mul_one]
    have hclose : |g x - c_m| < η_m := hs_eq ▸ hg_close x hx_ball
    have hη_le_half : η_m ≤ c_m / 2 :=
      div_le_div_of_nonneg_left hc_m_pos.le (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hg_ge : c_m / 2 ≤ g x := by linarith [(abs_lt.1 hclose).1]
    have hlog2 : |Real.log (c_m / g x)| ≤ δ := by
      calc
        |Real.log (c_m / g x)| ≤ |c_m - g x| / (c_m / 2) :=
            abs_log_div_le_of_lower_bound (half_pos hc_m_pos) (by linarith) hg_ge
        _ ≤ η_m / (c_m / 2) := by
            rw [abs_sub_comm]; exact div_le_div_of_nonneg_right hclose.le (half_pos hc_m_pos).le
        _ = ((m + 2 : ℝ))⁻¹ := by
            dsimp [η_m]; have h1 := hc_m_pos.ne'; have h2 : (m + 2 : ℝ) ≠ 0 := by positivity
            field_simp
        _ ≤ δ := inv_anti₀ (by positivity) (by linarith)
    have hratio_eq : c / c_m = c * I_m := by dsimp [c_m]; rw [div_inv_eq_mul]
    have hratio_ge1 : 1 ≤ c / c_m := by
      rw [hratio_eq, ← inv_mul_cancel₀ hvA_pos.ne']
      exact mul_le_mul_of_nonneg_left hvA_le_I hc_pos.le
    have hratio_le : c / c_m ≤ 1 + c * δ := by
      rw [hratio_eq]
      exact (mul_le_mul_of_nonneg_left hI_le_add hc_pos.le).trans_eq
        (by rw [mul_add, inv_mul_cancel₀ hvA_pos.ne'])
    have hlog1 : |Real.log (c / c_m)| ≤ c * δ := by
      rw [abs_of_nonneg (Real.log_nonneg hratio_ge1)]
      linarith [Real.log_le_sub_one_of_pos (div_pos hc_pos hc_m_pos)]
    have hfx : f x = c := by simp [f, hx, c, vA]
    have hdiv_prod : c / g x = (c / c_m) * (c_m / g x) :=
      (div_mul_div_cancel₀ hc_m_pos.ne').symm
    have hsplit : Real.log (f x / g x) = Real.log (c / c_m) + Real.log (c_m / g x) := by
      rw [hfx, hdiv_prod,
        Real.log_mul (div_pos hc_pos hc_m_pos).ne' (div_pos hc_m_pos (hg_pos x)).ne']
    have htri : |Real.log (f x / g x)| ≤ |Real.log (c / c_m)| + |Real.log (c_m / g x)| :=
      hsplit ▸ abs_add_le _ _
    have hcomb : c * δ + δ = (c + 1) / (m + 1 : ℝ) := by dsimp [δ]; ring
    linarith
  have hae_A : ∀ᵐ x ∂densityMeasure f, x ∈ A :=
    posSupport_fatCantorDensity hA ▸ hf.ae_mem_posSupport
  have hint_log : Integrable (fun x ↦ Real.log (f x / g x)) (densityMeasure f) :=
    (integrable_const ((c + 1) / (m + 1 : ℝ))).mono'
      (Real.measurable_log.comp (hf.measurable.div hg_prob.measurable)).aestronglyMeasurable
      (hae_A.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hlog_bound x hx)
  refine ⟨g, hg_mem, ?_⟩
  rw [densityKL_eq_ofReal_integral hf hg_prob (ae_of_all _ hg_pos) hint_log]
  refine ENNReal.ofReal_le_ofReal ?_
  exact (integral_mono_ae hint_log (integrable_const _)
    (hae_A.mono fun x hx ↦ (le_abs_self _).trans (hlog_bound x hx))).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- For every fat Cantor set $A$, the Kullback–Leibler infimum from `fatCantorDensity A` to the
finite Gaussian mixture class $\mathcal{M}$ vanishes. -/
theorem iInf_densityKL_fatCantorDensity_eq_zero {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : IsFatCantorSet A) :
    (⨅ g ∈ gmmClass 1, densityKL (fatCantorDensity A) g) = 0 := by
  choose g hg_mem hg_kl using exists_mem_gmmClass_densityKL_fatCantorDensity_le hA
  set C : ℝ := ((volume A).toReal)⁻¹ + 1
  have hlim_real : Tendsto (fun m : ℕ ↦ C / (m + 1 : ℝ)) atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat C)
  have hlim_ennreal :
      Tendsto (fun m : ℕ ↦ ENNReal.ofReal (C / (m + 1 : ℝ))) atTop (nhds 0) :=
    ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hlim_real
  have htend : Tendsto (fun m : ℕ ↦ densityKL (fatCantorDensity A) (g m)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_ennreal
      (fun _ ↦ zero_le) hg_kl
  exact nonpos_iff_eq_zero.1
    (ge_of_tendsto' htend fun m ↦ biInf_le (fun g' ↦ densityKL (fatCantorDensity A) g') (hg_mem m))

/-- Combined summary of the fat Cantor singular-support counterexample showing that for every fat
Cantor set $A \subseteq [0, 1]$, `fatCantorDensity A` is a probability density with finite second
moment that is Kullback–Leibler approximable by finite Gaussian mixtures while lying outside both
$\mathcal{F}_{\mathrm{Ent}}$ and $\mathcal{F}_{\mathrm{CSSA}}$. -/
theorem fatCantorDensity_counterexample {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hA : IsFatCantorSet A) :
    IsProbDensity (fatCantorDensity A) ∧
      HasFiniteSecondMoment (fatCantorDensity A) ∧
      (⨅ g ∈ gmmClass 1, densityKL (fatCantorDensity A) g) = 0 ∧
      fatCantorDensity A ∉ entClass 1 ∧
      fatCantorDensity A ∉ cssaClass 1 :=
  ⟨isProbDensity_fatCantorDensity hA, hasFiniteSecondMoment_fatCantorDensity hA,
    iInf_densityKL_fatCantorDensity_eq_zero hA, fatCantorDensity_notMem_entClass hA,
    fatCantorDensity_notMem_cssaClass hA⟩

/-- There exists a probability density on $\mathbb{R}^1$ with finite second moment that is
Kullback–Leibler approximable by finite Gaussian mixtures yet belongs neither to the finite
log-moment class $\mathcal{F}_{\mathrm{Ent}}$ nor to the countable-scale support-aware class
$\mathcal{F}_{\mathrm{CSSA}}$. -/
theorem exists_kl_approximable_notMem_entClass_union_cssaClass :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      IsProbDensity f ∧
        HasFiniteSecondMoment f ∧
        (⨅ g ∈ gmmClass 1, densityKL f g) = 0 ∧
        f ∉ entClass 1 ∪ cssaClass 1 := by
  obtain ⟨hprob, hmom, hkl, hnot_ent, hnot_cssa⟩ :=
    fatCantorDensity_counterexample isFatCantorSet_fatCantorExample
  refine ⟨fatCantorDensity fatCantorExample, hprob, hmom, hkl, ?_⟩
  rintro (hent | hcssa)
  · exact hnot_ent hent
  · exact hnot_cssa hcssa

end Papers.arxiv_2604_10899
