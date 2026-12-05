module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Hofgard, Asaf Cohen, Mathieu
   Laurière, "Operator Learning for Families of Finite-State Mean-Field Games",
   arXiv:2602.13169 (v1), https://arxiv.org/abs/2602.13169v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Fold
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2602_13169.ReLUNetwork

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Quantitative ReLU Approximation of Lipschitz Functions on the Unit Cube

This module formalizes the unit cube $[0, 1]^d$, the unit ball of $\mathcal{C}^{0, 1}([0, 1]^d)$,
the Kuhn simplicial hat partition of unity, its binary-tree ReLU network realization, and
quantitative uniform approximation rates $C K^{-1/(d + 1)}$ over $\mathcal{NN}(W, L, K)$ in Lean
with standard axioms for `arXiv:2602.13169v1`.

## Main declarations

- `Papers.arxiv_2602_13169.unitCube`, `Papers.arxiv_2602_13169.InUnitLipschitzBall`,
  `Papers.arxiv_2602_13169.kuhnHat`, `Papers.arxiv_2602_13169.kuhnHat_eq_intervalIntegral`,
  `Papers.arxiv_2602_13169.sum_kuhnHat_partition_of_unity`,
  `Papers.arxiv_2602_13169.abs_sub_kuhnHat_interpolant_le`: Kuhn hat partition-of-unity
  construction and $O(1 / N)$ interpolation error on $[0, 1]^d$.
- `Papers.arxiv_2602_13169.jiao_approx_bound_layer_budget`,
  `Papers.arxiv_2602_13169.jiao_approx_bound`,
  `Papers.arxiv_2602_13169.jiao_approx_bound_vector`: quantitative uniform approximation rate
  $C K^{-1/(d + 1)}$ over the unit Lipschitz ball on $[0, 1]^d$ (scalar, layer-budgeted, and
  vector-valued via parallel stacking).
- `Papers.arxiv_2602_13169.unbounded_lipschitz_approx_unbounded`: counterexample showing that
  omitting a uniform norm bound on $\mathcal{C}^{0, 1}([0, 1]^d)$ makes the supremum approximation
  error over $\mathcal{NN}(W, L, K)$ infinite.

## Source correspondence

- Section 4 (`Proposition 4.2`, `prop:jiao-approx-bound`): `unitCube`, `InUnitLipschitzBall`,
  `kuhnHat`, `jiao_approx_bound`, `jiao_approx_bound_layer_budget`.
- Appendix E.2 (`Proof of Corollary 4.3`): `jiao_approx_bound_vector`.

## Formalization Notes

In `arXiv:2602.13169v1`, Proposition 4.2 (`prop:jiao-approx-bound`) writes the supremum over all
$\Phi \in \mathcal{C}^{0, 1}([0, 1]^d)$ without restricting to a bounded ball of
$\mathcal{C}^{0, 1}([0, 1]^d)$ (whereas Theorem 3.2 of Jiao, Wang, and Yang (2023) restricts to the
unit ball of $\mathcal{C}^{0, 1}([0, 1]^d)$). Because every $\Psi \in \mathcal{NN}(W, L, K)$
satisfies $|\Psi(x)| \le K$ on $[0, 1]^d$, constant functions $\Phi \equiv K + |M| + 1$ belong to
$\mathcal{C}^{0, 1}([0, 1]^d)$ and force $\|\Phi - \Psi\|_{\mathcal{C}([0, 1]^d)} > M$
(`unbounded_lipschitz_approx_unbounded`). Proposition 4.2 is therefore formalized on the unit
Lipschitz ball `InUnitLipschitzBall d`, with general Lipschitz functions handled via scaling.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2602_13169

open NeuralNetwork (relu relu_def relu_zero relu_nonneg relu_eq_self_of_nonneg
  relu_eq_zero_of_nonpos relu_mul_of_nonneg)

/-! ### 1. Unit Cube, Lipschitz Ball, and Kuhn Hat Partition of Unity -/

/-- The $d$-dimensional unit cube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube_def (d : ℕ) : unitCube d = {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_unitCube_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

theorem zero_mem_unitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCube d := fun _ ↦ ⟨le_rfl, zero_le_one⟩

theorem abs_le_one_of_mem_unitCube {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) (i : Fin d) :
    |x i| ≤ 1 := abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩

/-- Unit ball of $\mathcal{C}^{0, 1}([0, 1]^d)$ under the $\ell^\infty$ norm and Lipschitz
constant. -/
def InUnitLipschitzBall (d : ℕ) (Φ : (Fin d → ℝ) → ℝ) : Prop :=
  (∀ x ∈ unitCube d, |Φ x| ≤ 1) ∧
    ∀ x ∈ unitCube d, ∀ y ∈ unitCube d, |Φ x - Φ y| ≤ Finset.univ.fold max 0 (fun i ↦ |x i - y i|)

theorem inUnitLipschitzBall_def (d : ℕ) (Φ : (Fin d → ℝ) → ℝ) :
    InUnitLipschitzBall d Φ ↔ (∀ x ∈ unitCube d, |Φ x| ≤ 1) ∧
      ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
        |Φ x - Φ y| ≤ Finset.univ.fold max 0 (fun i ↦ |x i - y i|) := Iff.rfl

/-- Norm comparison $\|x - y\|_\infty \le \|x - y\|_2 \le \sqrt{d}\,\|x - y\|_\infty$. -/
theorem fold_max_abs_sub_le_euclidean_norm {d : ℕ} (x y : Fin d → ℝ) :
    Finset.univ.fold max 0 (fun i ↦ |x i - y i|) ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ :=
  (fold_max_zero_le_iff _ _).mpr ⟨norm_nonneg _, fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x - WithLp.toLp 2 y) i⟩

theorem euclidean_norm_sub_le_sqrt_mul_fold_max {d : ℕ} (x y : Fin d → ℝ) :
    ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ≤
      Real.sqrt (d : ℝ) * Finset.univ.fold max 0 (fun i ↦ |x i - y i|) := by
  set M : ℝ := Finset.univ.fold max 0 (fun i ↦ |x i - y i|)
  have hM0 : 0 ≤ M := fold_max_zero_nonneg _ _
  have hsq : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖(WithLp.toLp 2 x - WithLp.toLp 2 y).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hM0]
          exact le_fold_max_zero (fun r ↦ |x r - y r|) i
      _ = (d : ℝ) * M ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hM0)

theorem inUnitLipschitzBall_of_euclidean_lipschitz {d : ℕ} {Φ : (Fin d → ℝ) → ℝ}
    (hbdd : ∀ x ∈ unitCube d, |Φ x| ≤ 1)
    (hlip : ∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
      |Φ x - Φ y| ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖) :
    InUnitLipschitzBall d (fun x ↦ (1 + Real.sqrt (d : ℝ))⁻¹ * Φ x) := by
  have hden : 1 ≤ 1 + Real.sqrt (d : ℝ) := by linarith [Real.sqrt_nonneg (d : ℝ)]
  have hden_pos : 0 < 1 + Real.sqrt (d : ℝ) := lt_of_lt_of_le zero_lt_one hden
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
    exact (mul_le_mul_of_nonneg_left (hbdd x hx) (inv_nonneg.mpr hden_pos.le)).trans
      ((inv_le_one_of_one_le₀ hden).trans' (by linarith [inv_nonneg.mpr hden_pos.le]))
  · rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hden_pos)]
    calc (1 + Real.sqrt (d : ℝ))⁻¹ * |Φ x - Φ y|
        ≤ (1 + Real.sqrt (d : ℝ))⁻¹ * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ :=
          mul_le_mul_of_nonneg_left (hlip x hx y hy) (inv_nonneg.mpr hden_pos.le)
      _ ≤ (1 + Real.sqrt (d : ℝ))⁻¹ *
            (Real.sqrt (d : ℝ) * Finset.univ.fold max 0 (fun i ↦ |x i - y i|)) :=
          mul_le_mul_of_nonneg_left (euclidean_norm_sub_le_sqrt_mul_fold_max x y)
            (inv_nonneg.mpr hden_pos.le)
      _ = ((1 + Real.sqrt (d : ℝ))⁻¹ * Real.sqrt (d : ℝ)) *
            Finset.univ.fold max 0 (fun i ↦ |x i - y i|) := by ring
      _ ≤ 1 * Finset.univ.fold max 0 (fun i ↦ |x i - y i|) :=
          mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ hden_pos).mpr (by linarith))
            (fold_max_zero_nonneg _ _)
      _ = Finset.univ.fold max 0 (fun i ↦ |x i - y i|) := one_mul _

/-- Kuhn simplicial hat basis function on $\mathbb{R}^d$. -/
def kuhnHat (d : ℕ) (z : Fin d → ℝ) : ℝ :=
  relu (1 - Finset.univ.fold max 0 (fun i ↦ relu (z i)) -
    Finset.univ.fold max 0 (fun i ↦ relu (-z i)))

theorem kuhnHat_def (d : ℕ) (z : Fin d → ℝ) : kuhnHat d z =
    relu (1 - Finset.univ.fold max 0 (fun i ↦ relu (z i)) -
      Finset.univ.fold max 0 (fun i ↦ relu (-z i))) := rfl

@[simp] theorem kuhnHat_nonneg (d : ℕ) (z : Fin d → ℝ) : 0 ≤ kuhnHat d z := relu_nonneg _

theorem kuhnHat_le_one (d : ℕ) (z : Fin d → ℝ) : kuhnHat d z ≤ 1 := by
  rw [kuhnHat, relu_def]
  exact max_le (by linarith [fold_max_zero_nonneg Finset.univ (fun i : Fin d ↦ relu (z i)),
    fold_max_zero_nonneg Finset.univ (fun i : Fin d ↦ relu (-z i))]) zero_le_one

private theorem indicator_prod_Ico_eq_on_Ico {d : ℕ} (z : Fin d → ℝ) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (∏ i : Fin d, Set.indicator (Set.Ico (0 : ℝ) 1) (1 : ℝ → ℝ) (t + z i)) =
      Set.indicator (Set.Ico (Finset.univ.fold max 0 (fun i ↦ relu (-z i)))
        (1 - Finset.univ.fold max 0 (fun i ↦ relu (z i)))) (1 : ℝ → ℝ) t := by
  set a : ℝ := Finset.univ.fold max 0 (fun i ↦ relu (-z i))
  set b : ℝ := 1 - Finset.univ.fold max 0 (fun i ↦ relu (z i))
  have hiff : (∀ i : Fin d, t + z i ∈ Set.Ico (0 : ℝ) 1) ↔ t ∈ Set.Ico a b := by
    constructor
    · intro h
      refine ⟨(fold_max_zero_le_iff _ t).mpr ⟨ht.1, fun i ↦ ?_⟩, ?_⟩
      · rw [relu_def]; exact max_le (by linarith [(h i).1]) ht.1
      · have hlt : Finset.univ.fold max 0 (fun i ↦ relu (z i)) < 1 - t :=
          (fold_max_zero_lt_iff _ (1 - t)).mpr ⟨by linarith [ht.2], fun i ↦ by
            rw [relu_def]; exact max_lt (by linarith [(h i).2]) (by linarith [ht.2])⟩
        linarith
    · rintro ⟨hta, htb⟩ i
      have h1 : relu (-z i) ≤ t := (le_fold_max_zero (fun r ↦ relu (-z r)) i).trans hta
      have h2 : relu (z i) < 1 - t :=
        lt_of_le_of_lt (le_fold_max_zero (fun r ↦ relu (z r)) i) (by linarith)
      exact ⟨by linarith [le_relu (-z i)], by linarith [le_relu (z i)]⟩
  by_cases hab : t ∈ Set.Ico a b
  · rw [Set.indicator_of_mem hab, Pi.one_apply]
    exact Finset.prod_eq_one fun i _ ↦ by rw [Set.indicator_of_mem ((hiff.mpr hab) i), Pi.one_apply]
  · have hnot : ¬ ∀ i : Fin d, t + z i ∈ Set.Ico (0 : ℝ) 1 := fun h ↦ hab (hiff.mp h)
    push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    rw [Set.indicator_of_notMem hab]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ 1)

private theorem prod_indicator_Ico_eq_indicator {d : ℕ} (z : Fin d → ℝ) (t : ℝ) :
    (∏ i : Fin d, Set.indicator (Set.Ico (0 : ℝ) 1) (1 : ℝ → ℝ) (t + z i)) =
      Set.indicator (⋂ i : Fin d, {s : ℝ | s + z i ∈ Set.Ico (0 : ℝ) 1}) (1 : ℝ → ℝ) t := by
  by_cases h : t ∈ ⋂ i : Fin d, {s : ℝ | s + z i ∈ Set.Ico (0 : ℝ) 1}
  · rw [Set.indicator_of_mem h, Pi.one_apply]; rw [Set.mem_iInter] at h
    exact Finset.prod_eq_one fun i _ ↦ by
      have hi : t + z i ∈ Set.Ico (0 : ℝ) 1 := h i
      rw [Set.indicator_of_mem hi, Pi.one_apply]
  · rw [Set.indicator_of_notMem h]; rw [Set.mem_iInter] at h
    push Not at h; obtain ⟨i₀, hi₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ 1)

private theorem intervalIntegrable_prod_indicator_Ico {d : ℕ} (z : Fin d → ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ ∏ i : Fin d, Set.indicator (Set.Ico (0 : ℝ) 1) (1 : ℝ → ℝ) (t + z i))
      volume 0 1 := by
  have hmeas : MeasurableSet (⋂ i : Fin d, {s : ℝ | s + z i ∈ Set.Ico (0 : ℝ) 1}) :=
    MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage (measurable_id.add_const (z i))
  have heq : (fun t : ℝ ↦ ∏ i : Fin d, Set.indicator (Set.Ico (0 : ℝ) 1) (1 : ℝ → ℝ) (t + z i)) =
      Set.indicator (⋂ i : Fin d, {s : ℝ | s + z i ∈ Set.Ico (0 : ℝ) 1}) (1 : ℝ → ℝ) :=
    funext (prod_indicator_Ico_eq_indicator z)
  rw [heq, intervalIntegrable_iff]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hmeas

/-- Exact 1D integral identity for the Kuhn simplicial hat function. -/
theorem kuhnHat_eq_intervalIntegral (d : ℕ) (z : Fin d → ℝ) :
    kuhnHat d z =
      ∫ t in (0 : ℝ)..1, ∏ i : Fin d, Set.indicator (Set.Ico (0 : ℝ) 1) (1 : ℝ → ℝ) (t + z i) := by
  set a : ℝ := Finset.univ.fold max 0 (fun i ↦ relu (-z i))
  set b : ℝ := 1 - Finset.univ.fold max 0 (fun i ↦ relu (z i))
  have hsub : Set.Ico a b ⊆ Set.Ico (0 : ℝ) 1 :=
    fun t ht ↦ ⟨(fold_max_zero_nonneg _ _).trans ht.1, ht.2.trans_le
      (by linarith [fold_max_zero_nonneg Finset.univ (fun i : Fin d ↦ relu (z i))])⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  have hcongr :
      (∫ t in Set.Ico (0 : ℝ) 1,
        ∏ i : Fin d, Set.indicator (Set.Ico (0 : ℝ) 1) (1 : ℝ → ℝ) (t + z i)) =
        ∫ t in Set.Ico (0 : ℝ) 1, Set.indicator (Set.Ico a b) (1 : ℝ → ℝ) t :=
    setIntegral_congr_fun measurableSet_Ico fun t ht ↦ indicator_prod_Ico_eq_on_Ico z ht
  rw [hcongr, setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_self_of_subset_right hsub]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Real.volume_Ico, kuhnHat, relu_def, ENNReal.toReal_ofReal']
  congr 1

/-- Exact partition of unity on $[0, 1]^d$ formed by integer shifts of `kuhnHat`. -/
theorem sum_kuhnHat_partition_of_unity {d N : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    (∑ m : Fin d → Fin (N + 1), kuhnHat d (fun i ↦ (N : ℝ) * x i - (m i : ℝ))) = 1 := by
  simp_rw [kuhnHat_eq_intervalIntegral]
  rw [← intervalIntegral.integral_finsetSum
    (fun m _ ↦ intervalIntegrable_prod_indicator_Ico (fun i ↦ (N : ℝ) * x i - (m i : ℝ)))]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have h1 :
      (∫ t in Set.Ioo (0 : ℝ) 1, ∑ m : Fin d → Fin (N + 1),
          ∏ i : Fin d, Set.indicator (Set.Ico (0 : ℝ) 1) (1 : ℝ → ℝ)
            (t + ((N : ℝ) * x i - (m i : ℝ)))) = ∫ _t in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hprod := (Fintype.prod_sum fun (i : Fin d) (m : Fin (N + 1)) ↦
      Set.indicator (Set.Ico (0 : ℝ) 1) (1 : ℝ → ℝ) (t + ((N : ℝ) * x i - (m : ℝ)))).symm
    rw [hprod]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hxi := hx i
    have hpos : 0 ≤ t + (N : ℝ) * x i := by
      linarith [ht.1, mul_nonneg (Nat.cast_nonneg N) hxi.1]
    have hlt : t + (N : ℝ) * x i < (N : ℝ) + 1 := by
      have hmul : (N : ℝ) * x i ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hxi.2 (Nat.cast_nonneg N)
      linarith [ht.2]
    let k₀ : ℕ := ⌊t + (N : ℝ) * x i⌋₊
    have hk₀_lt : k₀ < N + 1 := by
      have : (k₀ : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.floor_le hpos]
      exact Nat.cast_lt.mp this
    let m₀ : Fin (N + 1) := ⟨k₀, hk₀_lt⟩
    rw [Finset.sum_eq_single m₀]
    · have hm₀ : t + ((N : ℝ) * x i - (m₀ : ℝ)) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by change 0 ≤ t + ((N : ℝ) * x i - (k₀ : ℝ)); linarith [Nat.floor_le hpos],
          by change t + ((N : ℝ) * x i - (k₀ : ℝ)) < 1
             linarith [Nat.lt_floor_add_one (t + (N : ℝ) * x i)]⟩
      rw [Set.indicator_of_mem hm₀, Pi.one_apply]
    · intro m' _ hm'
      have hnot : t + ((N : ℝ) * x i - (m' : ℝ)) ∉ Set.Ico (0 : ℝ) 1 := by
        rintro ⟨hge, hlt'⟩; apply hm'; ext
        have hfl_ge : k₀ ≤ m'.val := by
          by_contra hlt_m; push Not at hlt_m
          have : (m'.val : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt_m
          linarith [Nat.floor_le hpos]
        have hfl_le : m'.val ≤ k₀ := by
          by_contra hgt_m; push Not at hgt_m
          have : (k₀ : ℝ) + 1 ≤ (m'.val : ℝ) := by exact_mod_cast hgt_m
          linarith [Nat.lt_floor_add_one (t + (N : ℝ) * x i)]
        have hm0_val : m₀.val = k₀ := rfl
        omega
      exact Set.indicator_of_notMem hnot 1
    · intro hm₀; exact absurd (Finset.mem_univ m₀) hm₀
  rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo]
  norm_num

/-- Support localization of `kuhnHat`: $\mathrm{kuhnHat}_d(z) > 0 \implies \forall i, |z_i| < 1$. -/
theorem abs_lt_one_of_kuhnHat_pos {d : ℕ} {z : Fin d → ℝ} (hpos : 0 < kuhnHat d z)
    (i : Fin d) : |z i| < 1 := by
  rw [kuhnHat, relu_def] at hpos
  have hlt : Finset.univ.fold max 0 (fun r ↦ relu (z r)) +
      Finset.univ.fold max 0 (fun r ↦ relu (-z r)) < 1 := by
    by_contra hge; push Not at hge
    rw [max_eq_right (by linarith : 1 - Finset.univ.fold max 0 (fun r ↦ relu (z r)) -
      Finset.univ.fold max 0 (fun r ↦ relu (-z r)) ≤ 0)] at hpos
    exact lt_irrefl 0 hpos
  exact abs_lt.mpr ⟨by linarith [le_relu (-z i), le_fold_max_zero (fun r ↦ relu (-z r)) i,
    fold_max_zero_nonneg Finset.univ (fun r : Fin d ↦ relu (z r))],
    by linarith [le_relu (z i), le_fold_max_zero (fun r ↦ relu (z r)) i,
      fold_max_zero_nonneg Finset.univ (fun r : Fin d ↦ relu (-z r))]⟩

theorem grid_point_mem_unitCube {d N : ℕ} (hN : 1 ≤ N) (m : Fin d → Fin (N + 1)) :
    (fun i : Fin d ↦ (m i : ℝ) / (N : ℝ)) ∈ unitCube d := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  intro i
  exact ⟨div_nonneg (Nat.cast_nonneg _) hN0.le,
    (div_le_one hN0).mpr (by exact_mod_cast Nat.le_of_lt_succ (m i).isLt)⟩

/-- Uniform interpolation error $\le 1 / N$ of the Kuhn hat interpolant on `unitCube d`. -/
theorem abs_sub_kuhnHat_interpolant_le {d N : ℕ} (hN : 1 ≤ N) {Φ : (Fin d → ℝ) → ℝ}
    (hΦ : InUnitLipschitzBall d Φ) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    |Φ x - ∑ m : Fin d → Fin (N + 1),
        Φ (fun i ↦ (m i : ℝ) / (N : ℝ)) * kuhnHat d (fun i ↦ (N : ℝ) * x i - (m i : ℝ))| ≤
      1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpou := sum_kuhnHat_partition_of_unity (N := N) hx
  have hrewrite : Φ x - ∑ m : Fin d → Fin (N + 1),
        Φ (fun i ↦ (m i : ℝ) / (N : ℝ)) * kuhnHat d (fun i ↦ (N : ℝ) * x i - (m i : ℝ)) =
      ∑ m : Fin d → Fin (N + 1), (Φ x - Φ (fun i ↦ (m i : ℝ) / (N : ℝ))) *
        kuhnHat d (fun i ↦ (N : ℝ) * x i - (m i : ℝ)) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hpou, mul_one]
  rw [hrewrite]
  calc |∑ m : Fin d → Fin (N + 1), (Φ x - Φ (fun i ↦ (m i : ℝ) / (N : ℝ))) *
          kuhnHat d (fun i ↦ (N : ℝ) * x i - (m i : ℝ))|
      ≤ ∑ m : Fin d → Fin (N + 1), |Φ x - Φ (fun i ↦ (m i : ℝ) / (N : ℝ))| *
          kuhnHat d (fun i ↦ (N : ℝ) * x i - (m i : ℝ)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ by
          rw [abs_mul, abs_of_nonneg (kuhnHat_nonneg _ _)])
    _ ≤ ∑ m : Fin d → Fin (N + 1), (1 / (N : ℝ)) *
          kuhnHat d (fun i ↦ (N : ℝ) * x i - (m i : ℝ)) := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rcases eq_or_lt_of_le (kuhnHat_nonneg d (fun i ↦ (N : ℝ) * x i - (m i : ℝ))) with hw0 | hw
        · simp [← hw0]
        · refine mul_le_mul_of_nonneg_right ((hΦ.2 x hx _ (grid_point_mem_unitCube hN m)).trans
            ((fold_max_zero_le_iff _ _).mpr ⟨by positivity, fun i ↦ ?_⟩)) hw.le
          have hdiv : |x i - (m i : ℝ) / (N : ℝ)| = |(N : ℝ) * x i - (m i : ℝ)| / (N : ℝ) := by
            rw [show (N : ℝ) * x i - (m i : ℝ) = (N : ℝ) * (x i - (m i : ℝ) / (N : ℝ)) by
              field_simp [hN_pos.ne'], abs_mul, abs_of_pos hN_pos,
              mul_div_cancel_left₀ _ hN_pos.ne']
          rw [hdiv, div_le_div_iff_of_pos_right hN_pos]
          exact (abs_lt_one_of_kuhnHat_pos hw i).le
    _ = (1 / (N : ℝ)) * ∑ m : Fin d → Fin (N + 1),
          kuhnHat d (fun i ↦ (N : ℝ) * x i - (m i : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ = 1 / (N : ℝ) := by rw [hpou, mul_one]

/-! ### 2. Binary-Tree ReLU Realization and Proposition 4.2 -/

/-- Binary ceiling-logarithm comparison $\lceil \log_2 d \rceil \le 2 \lceil \log d \rceil$. -/
theorem clog_two_le_two_mul_ceil_log {d : ℕ} (hd : 1 ≤ d) :
    Nat.clog 2 d ≤ 2 * ⌈Real.log (d : ℝ)⌉₊ := by
  have hexp1 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_three.le (by norm_num)
  set k : ℕ := ⌈Real.log (d : ℝ)⌉₊
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_le_exp : (d : ℝ) ≤ Real.exp 1 ^ k := by
    rw [Real.exp_one_pow]
    exact (Real.exp_log hd_pos).symm.le.trans (Real.exp_le_exp.mpr (Nat.le_ceil _))
  have hexp_le_pow : Real.exp 1 ^ k ≤ (2 ^ (2 * k) : ℝ) := by
    have h4 : (4 : ℝ) ^ k = (2 ^ (2 * k) : ℝ) := by rw [pow_mul]; norm_num
    rw [← h4]; exact pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 k
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by exact_mod_cast hd_le_exp.trans hexp_le_pow)

private theorem two_pow_clog_le_two_mul {d : ℕ} (hd : 1 ≤ d) : 2 ^ Nat.clog 2 d ≤ 2 * d := by
  rcases eq_or_lt_of_le hd with rfl | hd_gt
  · simp
  · have hs_pos : 0 < Nat.clog 2 d := Nat.clog_pos (by decide) hd_gt
    have hlt : 2 ^ (Nat.clog 2 d - 1) < d := by
      by_contra hge; push Not at hge
      have hle := (Nat.clog_le_iff_le_pow (by decide)).mpr hge; omega
    have hpow : 2 ^ Nat.clog 2 d = 2 * 2 ^ (Nat.clog 2 d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs_pos, pow_succ, mul_comm]
    omega

private def singleHatWidth (s L' : ℕ) (j : Fin (L' + 1)) : ℕ :=
  if j.val ≤ s then 4 * 2 ^ (s - j.val) else 1

private theorem singleHatWidth_of_le {s L' : ℕ} (j : Fin (L' + 1)) (hj : j.val ≤ s) :
    singleHatWidth s L' j = 4 * 2 ^ (s - j.val) := by simp [singleHatWidth, hj]

private theorem singleHatWidth_of_gt {s L' : ℕ} (j : Fin (L' + 1)) (hj : s < j.val) :
    singleHatWidth s L' j = 1 := by simp [singleHatWidth, show ¬ j.val ≤ s by omega]

private def treeIdxEquiv {s L' : ℕ} (j : Fin (L' + 1)) (hj : j.val ≤ s) :
    Fin (singleHatWidth s L' j) ≃ Bool × Fin (2 ^ (s - j.val)) × Bool :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, singleHatWidth_of_le j hj]
    ring)

private def treeLeftChild {s L' : ℕ} {t : Fin L'} (ht : t.val < s)
    (q : Fin (2 ^ (s - t.succ.val))) : Fin (2 ^ (s - t.castSucc.val)) :=
  ⟨2 * q.val, by
    have hsub : s - t.castSucc.val = (s - t.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hsub, pow_succ]; omega⟩

private def treeRightChild {s L' : ℕ} {t : Fin L'} (ht : t.val < s)
    (q : Fin (2 ^ (s - t.succ.val))) : Fin (2 ^ (s - t.castSucc.val)) :=
  ⟨2 * q.val + 1, by
    have hsub : s - t.castSucc.val = (s - t.succ.val) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hsub, pow_succ]; omega⟩

private theorem treeLeftChild_ne_rightChild {s L' : ℕ} {t : Fin L'} (ht : t.val < s)
    (q : Fin (2 ^ (s - t.succ.val))) : treeLeftChild ht q ≠ treeRightChild ht q := by
  intro h; have hval := congrArg Fin.val h; dsimp [treeLeftChild, treeRightChild] at hval; omega

private def singleHatWeights {d N L' : ℕ} :
    ∀ j : Fin (L' + 1), Matrix (Fin (singleHatWidth (Nat.clog 2 d) L' j))
      (Fin (layerDim d (singleHatWidth (Nat.clog 2 d) L') j.castSucc)) ℝ :=
  let s := Nat.clog 2 d
  Fin.cases
    (fun row col ↦
      let idx := treeIdxEquiv (s := s) (L' := L') 0 (Nat.zero_le s) row
      if idx.2.2 then 0 else if idx.2.1.val = col.val then (if idx.1 then -(N : ℝ) else (N : ℝ))
      else 0)
    (fun t row col ↦
      if ht : t.val < s then
        let outIdx := treeIdxEquiv t.succ (Nat.succ_le_of_lt ht) row
        let inIdx := treeIdxEquiv t.castSucc (Nat.le_of_lt ht) col
        if inIdx.1 = outIdx.1 then
          if outIdx.2.2 then
            if inIdx.2.1 = treeRightChild ht outIdx.2.1 then 1
            else if inIdx.2.1 = treeLeftChild ht outIdx.2.1 then -1 else 0
          else if inIdx.2.1 = treeLeftChild ht outIdx.2.1 then 1 else 0
        else 0
      else if t.val = s then -1 else 1)

private def singleHatBiases {d N L' : ℕ} (m : Fin d → Fin (N + 1)) :
    ∀ j : Fin (L' + 1), Fin (singleHatWidth (Nat.clog 2 d) L' j) → ℝ :=
  let s := Nat.clog 2 d
  Fin.cases
    (fun row ↦
      let idx := treeIdxEquiv (s := s) (L' := L') 0 (Nat.zero_le s) row
      if idx.2.2 then 0 else if hq : idx.2.1.val < d then
        if idx.1 then (m ⟨idx.2.1.val, hq⟩ : ℝ) else -(m ⟨idx.2.1.val, hq⟩ : ℝ) else 0)
    (fun t _row ↦ if t.val = s then 1 else 0)

private def singleHatNet {d N L' : ℕ} (m : Fin d → Fin (N + 1)) : ReLUNetwork d 1 (L' + 1) where
  hiddenWidths := singleHatWidth (Nat.clog 2 d) L'
  weights := singleHatWeights (d := d) (N := N) (L' := L')
  biases := singleHatBiases m
  outWeight := fun _ _ ↦ 1

private theorem singleHatWeights_zero {d N L' : ℕ}
    (row : Fin (singleHatWidth (Nat.clog 2 d) L' 0)) (col : Fin d) :
    singleHatWeights (d := d) (N := N) (L' := L') 0 row col =
      let idx := treeIdxEquiv (s := Nat.clog 2 d) (L' := L') 0 (Nat.zero_le _) row
      if idx.2.2 then 0 else if idx.2.1.val = col.val then (if idx.1 then -(N : ℝ) else (N : ℝ))
      else 0 := rfl

private theorem singleHatWeights_succ_lt {d N L' : ℕ} {t : Fin L'} (ht : t.val < Nat.clog 2 d)
    (row : Fin (singleHatWidth (Nat.clog 2 d) L' t.succ))
    (col : Fin (singleHatWidth (Nat.clog 2 d) L' t.castSucc)) :
    singleHatWeights (d := d) (N := N) (L' := L') t.succ row col =
      let outIdx := treeIdxEquiv t.succ (Nat.succ_le_of_lt ht) row
      let inIdx := treeIdxEquiv t.castSucc (Nat.le_of_lt ht) col
      if inIdx.1 = outIdx.1 then
        if outIdx.2.2 then
          if inIdx.2.1 = treeRightChild ht outIdx.2.1 then 1
          else if inIdx.2.1 = treeLeftChild ht outIdx.2.1 then -1 else 0
        else if inIdx.2.1 = treeLeftChild ht outIdx.2.1 then 1 else 0
      else 0 := by
  change (if ht' : t.val < Nat.clog 2 d then
      let outIdx := treeIdxEquiv t.succ (Nat.succ_le_of_lt ht') row
      let inIdx := treeIdxEquiv t.castSucc (Nat.le_of_lt ht') col
      if inIdx.1 = outIdx.1 then
        if outIdx.2.2 then
          if inIdx.2.1 = treeRightChild ht' outIdx.2.1 then (1 : ℝ)
          else if inIdx.2.1 = treeLeftChild ht' outIdx.2.1 then -1 else 0
        else if inIdx.2.1 = treeLeftChild ht' outIdx.2.1 then 1 else 0
      else 0 else if t.val = Nat.clog 2 d then -1 else 1) = _
  simp only [ht, ↓reduceDIte]

private theorem singleHatWeights_succ_eq {d N L' : ℕ} {t : Fin L'} (ht : t.val = Nat.clog 2 d)
    (row : Fin (singleHatWidth (Nat.clog 2 d) L' t.succ))
    (col : Fin (singleHatWidth (Nat.clog 2 d) L' t.castSucc)) :
    singleHatWeights (d := d) (N := N) (L' := L') t.succ row col = -1 := by
  change (if ht' : t.val < Nat.clog 2 d then _ else if t.val = Nat.clog 2 d then (-1 : ℝ) else 1) =
    -1
  have hnot : ¬ t.val < Nat.clog 2 d := by omega
  rw [dite_eq_right hnot, ite_eq_left ht]

private theorem singleHatWeights_succ_gt {d N L' : ℕ} {t : Fin L'} (ht : Nat.clog 2 d < t.val)
    (row : Fin (singleHatWidth (Nat.clog 2 d) L' t.succ))
    (col : Fin (singleHatWidth (Nat.clog 2 d) L' t.castSucc)) :
    singleHatWeights (d := d) (N := N) (L' := L') t.succ row col = 1 := by
  change (if ht' : t.val < Nat.clog 2 d then _ else if t.val = Nat.clog 2 d then (-1 : ℝ) else 1) =
    1
  have hnot : ¬ t.val < Nat.clog 2 d := by omega
  have hne : t.val ≠ Nat.clog 2 d := by omega
  rw [dite_eq_right hnot, ite_eq_right hne]

private theorem singleHatBiases_zero {d N L' : ℕ} (m : Fin d → Fin (N + 1))
    (row : Fin (singleHatWidth (Nat.clog 2 d) L' 0)) :
    singleHatBiases m 0 row =
      let idx := treeIdxEquiv (s := Nat.clog 2 d) (L' := L') 0 (Nat.zero_le _) row
      if idx.2.2 then 0 else if hq : idx.2.1.val < d then
        if idx.1 then (m ⟨idx.2.1.val, hq⟩ : ℝ) else -(m ⟨idx.2.1.val, hq⟩ : ℝ) else 0 := rfl

private theorem singleHatBiases_succ_eq {d N L' : ℕ} (m : Fin d → Fin (N + 1))
    {t : Fin L'} (ht : t.val = Nat.clog 2 d)
    (row : Fin (singleHatWidth (Nat.clog 2 d) L' t.succ)) :
    singleHatBiases m t.succ row = 1 := by
  dsimp only [singleHatBiases, Fin.cases_succ]; simp only [ht, ↓reduceIte]

private theorem singleHatBiases_succ_ne {d N L' : ℕ} (m : Fin d → Fin (N + 1))
    {t : Fin L'} (ht : t.val ≠ Nat.clog 2 d)
    (row : Fin (singleHatWidth (Nat.clog 2 d) L' t.succ)) :
    singleHatBiases m t.succ row = 0 := by
  dsimp only [singleHatBiases, Fin.cases_succ]; simp only [ht, ↓reduceIte]

private def singleHatPairSum {d N L' : ℕ} (m : Fin d → Fin (N + 1))
    (j : Fin (L' + 1)) (hj : j.val ≤ Nat.clog 2 d) (x : Fin d → ℝ)
    (sgn : Bool) (q : Fin (2 ^ (Nat.clog 2 d - j.val))) : ℝ :=
  let e := treeIdxEquiv j hj
  (singleHatNet m).evalHidden j.succ x (e.symm (sgn, q, false)) +
    (singleHatNet m).evalHidden j.succ x (e.symm (sgn, q, true))

private theorem singleHatPairSum_zero {d N L' : ℕ} (m : Fin d → Fin (N + 1))
    (hj : (0 : Fin (L' + 1)).val ≤ Nat.clog 2 d) (x : Fin d → ℝ) (sgn : Bool) :
    (∀ q, 0 ≤ singleHatPairSum m 0 hj x sgn q) ∧
      Finset.univ.fold max 0 (singleHatPairSum m 0 hj x sgn) = Finset.univ.fold max 0
        (fun i : Fin d ↦ relu (if sgn then -((N : ℝ) * x i - (m i : ℝ))
          else (N : ℝ) * x i - (m i : ℝ))) := by
  let s := Nat.clog 2 d
  set f : Fin d → ℝ := fun i ↦
    relu (if sgn then -((N : ℝ) * x i - (m i : ℝ)) else (N : ℝ) * x i - (m i : ℝ))
  let e := treeIdxEquiv (s := s) (L' := L') 0 hj
  have hq_val : ∀ q : Fin (2 ^ (s - (0 : Fin (L' + 1)).val)),
      singleHatPairSum m 0 hj x sgn q = if hq : q.val < d then f ⟨q.val, hq⟩ else 0 := by
    intro q
    have htrue : (singleHatNet m).evalHidden (Fin.succ 0) x (e.symm (sgn, q, true)) = 0 := by
      change relu ((∑ col : Fin d,
          singleHatWeights (d := d) (N := N) (L' := L') 0 (e.symm (sgn, q, true)) col * x col) +
          singleHatBiases m 0 (e.symm (sgn, q, true))) = 0
      simp only [singleHatWeights_zero, singleHatBiases_zero]
      have he : e (e.symm (sgn, q, true)) = (sgn, q, true) := e.apply_symm_apply _
      change relu ((∑ col : Fin d, (if (e (e.symm (sgn, q, true))).2.2 then (0 : ℝ) else _) *
          x col) + (if (e (e.symm (sgn, q, true))).2.2 then (0 : ℝ) else _)) = 0
      rw [he]; simp
    have hfalse : (singleHatNet m).evalHidden (Fin.succ 0) x (e.symm (sgn, q, false)) =
        if hq : q.val < d then f ⟨q.val, hq⟩ else 0 := by
      change relu ((∑ col : Fin d,
          singleHatWeights (d := d) (N := N) (L' := L') 0 (e.symm (sgn, q, false)) col * x col) +
          singleHatBiases m 0 (e.symm (sgn, q, false))) = _
      simp only [singleHatWeights_zero, singleHatBiases_zero]
      have he : e (e.symm (sgn, q, false)) = (sgn, q, false) := e.apply_symm_apply _
      change relu ((∑ col : Fin d, (if (e (e.symm (sgn, q, false))).2.2 then (0 : ℝ) else
            if (e (e.symm (sgn, q, false))).2.1.val = col.val then
              (if (e (e.symm (sgn, q, false))).1 then -(N : ℝ) else (N : ℝ)) else 0) * x col) +
          (if (e (e.symm (sgn, q, false))).2.2 then 0 else
            if hq : (e (e.symm (sgn, q, false))).2.1.val < d then
              if (e (e.symm (sgn, q, false))).1 then (m ⟨_, hq⟩ : ℝ) else -(m ⟨_, hq⟩ : ℝ)
            else 0)) = _
      rw [he]; dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hq : q.val < d
      · simp only [hq, ↓reduceDIte]
        let i₀ : Fin d := ⟨q.val, hq⟩
        have hsum : (∑ col : Fin d, (if q.val = col.val then
              (if sgn then -(N : ℝ) else (N : ℝ)) else 0) * x col) =
            (if sgn then -(N : ℝ) else (N : ℝ)) * x i₀ := by
          rw [Finset.sum_eq_single i₀]
          · simp [i₀]
          · intro col _ hcol; simp [show q.val ≠ col.val from fun hv ↦ hcol (Fin.ext hv.symm)]
          · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
        rw [hsum]; cases sgn <;> simp [f, i₀, sub_eq_add_neg]; ring_nf
      · simp only [hq, ↓reduceDIte]
        have hsum : (∑ col : Fin d, (if q.val = col.val then
            (if sgn then -(N : ℝ) else (N : ℝ)) else 0) * x col) = 0 :=
          Finset.sum_eq_zero fun col _ ↦ by simp [show q.val ≠ col.val by omega]
        rw [hsum, add_zero, relu_zero]
    change (singleHatNet m).evalHidden (Fin.succ 0) x (e.symm (sgn, q, false)) +
      (singleHatNet m).evalHidden (Fin.succ 0) x (e.symm (sgn, q, true)) = _
    rw [hfalse, htrue, add_zero]
  refine ⟨fun q ↦ ?_, le_antisymm ?_ ?_⟩
  · rw [hq_val q]; split_ifs; exacts [relu_nonneg _, le_rfl]
  · refine (fold_max_zero_le_iff _ _).mpr ⟨fold_max_zero_nonneg _ _, fun q ↦ ?_⟩
    rw [hq_val q]
    split_ifs with hq
    · exact le_fold_max_zero f ⟨q.val, hq⟩
    · exact fold_max_zero_nonneg _ _
  · have hd_pow : d ≤ 2 ^ (s - (0 : Fin (L' + 1)).val) :=
      (Nat.clog_le_iff_le_pow (by decide)).mp le_rfl
    refine (fold_max_zero_le_iff _ _).mpr ⟨fold_max_zero_nonneg _ _, fun i ↦ ?_⟩
    let q₀ : Fin (2 ^ (s - (0 : Fin (L' + 1)).val)) := ⟨i.val, i.isLt.trans_le hd_pow⟩
    have hval' : singleHatPairSum m 0 hj x sgn q₀ = f i := by simpa [q₀, i.isLt] using hq_val q₀
    exact hval'.symm.le.trans (le_fold_max_zero _ q₀)

private theorem singleHatPairSum_invariant {d N L' : ℕ} (m : Fin d → Fin (N + 1))
    (j : Fin (L' + 1)) (hj : j.val ≤ Nat.clog 2 d) (x : Fin d → ℝ) (sgn : Bool) :
    (∀ q, 0 ≤ singleHatPairSum m j hj x sgn q) ∧
      Finset.univ.fold max 0 (singleHatPairSum m j hj x sgn) = Finset.univ.fold max 0
        (fun i : Fin d ↦ relu (if sgn then -((N : ℝ) * x i - (m i : ℝ))
          else (N : ℝ) * x i - (m i : ℝ))) := by
  let s := Nat.clog 2 d
  induction j using Fin.induction with
  | zero => exact singleHatPairSum_zero m hj x sgn
  | succ t ih =>
    have ht : t.val < s := by simp only [Fin.val_succ] at hj; omega
    obtain ⟨hnonneg_prev, hfold_prev⟩ := ih (Nat.le_of_lt ht)
    let e_out := treeIdxEquiv t.succ hj
    let e_in := treeIdxEquiv t.castSucc (Nat.le_of_lt ht)
    have hq_step : ∀ q : Fin (2 ^ (s - t.succ.val)), singleHatPairSum m t.succ hj x sgn q =
        max (singleHatPairSum m t.castSucc (Nat.le_of_lt ht) x sgn (treeLeftChild ht q))
          (singleHatPairSum m t.castSucc (Nat.le_of_lt ht) x sgn (treeRightChild ht q)) := by
      intro q
      let pL := treeLeftChild ht q; let pR := treeRightChild ht q
      have hne_LR : pL ≠ pR := treeLeftChild_ne_rightChild ht q
      have hfalse : (singleHatNet m).evalHidden t.succ.succ x (e_out.symm (sgn, q, false)) =
          singleHatPairSum m t.castSucc (Nat.le_of_lt ht) x sgn pL := by
        change relu ((∑ col : Fin (singleHatWidth s L' t.castSucc),
            singleHatWeights (d := d) (N := N) (L' := L') t.succ (e_out.symm (sgn, q, false)) col *
              (singleHatNet m).evalHidden t.castSucc.succ x col) +
            singleHatBiases m t.succ (e_out.symm (sgn, q, false))) = _
        simp_rw [singleHatWeights_succ_lt ht, singleHatBiases_succ_ne m (by omega : t.val ≠ s)]
        have he_out : treeIdxEquiv t.succ (Nat.succ_le_of_lt ht) (e_out.symm (sgn, q, false)) =
            (sgn, q, false) := e_out.apply_symm_apply _
        have hsum : (∑ col : Fin (singleHatWidth s L' t.castSucc),
            (let outIdx := treeIdxEquiv t.succ (Nat.succ_le_of_lt ht) (e_out.symm (sgn, q, false))
            let inIdx := treeIdxEquiv t.castSucc (Nat.le_of_lt ht) col
            if inIdx.1 = outIdx.1 then if outIdx.2.2 then
              if inIdx.2.1 = treeRightChild ht outIdx.2.1 then (1 : ℝ)
              else if inIdx.2.1 = treeLeftChild ht outIdx.2.1 then -1 else 0
            else if inIdx.2.1 = treeLeftChild ht outIdx.2.1 then 1 else 0 else 0) *
              (singleHatNet m).evalHidden t.castSucc.succ x col) =
            singleHatPairSum m t.castSucc (Nat.le_of_lt ht) x sgn pL := by
          have he_sum : (∑ col : Fin (singleHatWidth s L' t.castSucc),
              (let outIdx := treeIdxEquiv t.succ (Nat.succ_le_of_lt ht) (e_out.symm (sgn, q, false))
              let inIdx := treeIdxEquiv t.castSucc (Nat.le_of_lt ht) col
              if inIdx.1 = outIdx.1 then if outIdx.2.2 then
                if inIdx.2.1 = treeRightChild ht outIdx.2.1 then (1 : ℝ)
                else if inIdx.2.1 = treeLeftChild ht outIdx.2.1 then -1 else 0
              else if inIdx.2.1 = treeLeftChild ht outIdx.2.1 then 1 else 0 else 0) *
                (singleHatNet m).evalHidden t.castSucc.succ x col) =
              ∑ b : Bool × Fin (2 ^ (s - t.castSucc.val)) × Bool,
                (if b.1 = sgn then if false then
                  if b.2.1 = pR then (1 : ℝ) else if b.2.1 = pL then -1 else 0
                else if b.2.1 = pL then 1 else 0 else 0) *
                  (singleHatNet m).evalHidden t.castSucc.succ x (e_in.symm b) := by
            refine Fintype.sum_equiv e_in _ _ fun col ↦ ?_
            simp only [he_out, e_in, pL, pR, Equiv.symm_apply_apply]
          rw [he_sum, Fintype.sum_prod_type, Fintype.sum_bool]
          cases sgn
          · simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
            simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero, Finset.sum_const_zero,
              zero_add]
            rw [Finset.sum_eq_single pL]
            · simp [singleHatPairSum, e_in, add_comm]
            · intro p _ hp; simp [hp]
            · intro hpL; exact absurd (Finset.mem_univ pL) hpL
          · simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, Finset.sum_const_zero]
            rw [Finset.sum_eq_single pL]
            · simp [singleHatPairSum, e_in, add_comm]
            · intro p _ hp; simp [hp]
            · intro hpL; exact absurd (Finset.mem_univ pL) hpL
        rw [hsum, add_zero, relu_eq_self_of_nonneg (hnonneg_prev pL)]
      have htrue : (singleHatNet m).evalHidden t.succ.succ x (e_out.symm (sgn, q, true)) =
          relu (singleHatPairSum m t.castSucc (Nat.le_of_lt ht) x sgn pR -
            singleHatPairSum m t.castSucc (Nat.le_of_lt ht) x sgn pL) := by
        change relu ((∑ col : Fin (singleHatWidth s L' t.castSucc),
            singleHatWeights (d := d) (N := N) (L' := L') t.succ (e_out.symm (sgn, q, true)) col *
              (singleHatNet m).evalHidden t.castSucc.succ x col) +
            singleHatBiases m t.succ (e_out.symm (sgn, q, true))) = _
        simp_rw [singleHatWeights_succ_lt ht, singleHatBiases_succ_ne m (by omega : t.val ≠ s)]
        rw [add_zero]; congr 1
        have he_out : treeIdxEquiv t.succ (Nat.succ_le_of_lt ht) (e_out.symm (sgn, q, true)) =
            (sgn, q, true) := e_out.apply_symm_apply _
        have he_sum : (∑ col : Fin (singleHatWidth s L' t.castSucc),
            (let outIdx := treeIdxEquiv t.succ (Nat.succ_le_of_lt ht) (e_out.symm (sgn, q, true))
            let inIdx := treeIdxEquiv t.castSucc (Nat.le_of_lt ht) col
            if inIdx.1 = outIdx.1 then if outIdx.2.2 then
              if inIdx.2.1 = treeRightChild ht outIdx.2.1 then (1 : ℝ)
              else if inIdx.2.1 = treeLeftChild ht outIdx.2.1 then -1 else 0
            else if inIdx.2.1 = treeLeftChild ht outIdx.2.1 then 1 else 0 else 0) *
              (singleHatNet m).evalHidden t.castSucc.succ x col) =
            ∑ b : Bool × Fin (2 ^ (s - t.castSucc.val)) × Bool,
              (if b.1 = sgn then if b.2.1 = pR then (1 : ℝ) else if b.2.1 = pL then -1 else 0
              else 0) *
                (singleHatNet m).evalHidden t.castSucc.succ x (e_in.symm b) := by
          refine Fintype.sum_equiv e_in _ _ fun col ↦ ?_
          simp only [he_out, e_in, pL, pR, Equiv.symm_apply_apply]; simp
        rw [he_sum, Fintype.sum_prod_type, Fintype.sum_bool]
        have hinner : ∀ sgn' : Bool, sgn' = sgn → (∑ p : Fin (2 ^ (s - t.castSucc.val)),
            ∑ b : Bool, (if p = pR then (1 : ℝ) else if p = pL then -1 else 0) *
              (singleHatNet m).evalHidden t.castSucc.succ x
                ((treeIdxEquiv t.castSucc (Nat.le_of_lt ht)).symm (sgn', p, b))) =
            singleHatPairSum m t.castSucc (Nat.le_of_lt ht) x sgn pR -
              singleHatPairSum m t.castSucc (Nat.le_of_lt ht) x sgn pL := by
          intro sgn' hsgn'
          subst hsgn'
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ pR),
            ← Finset.sum_erase_add (Finset.univ.erase pR) _
              (Finset.mem_erase.mpr ⟨hne_LR, Finset.mem_univ pL⟩)]
          have hrest : ∑ p ∈ (Finset.univ.erase pR).erase pL, ∑ b : Bool,
              (if p = pR then (1 : ℝ) else if p = pL then -1 else 0) *
                (singleHatNet m).evalHidden t.castSucc.succ x
                  ((treeIdxEquiv t.castSucc (Nat.le_of_lt ht)).symm (sgn', p, b)) = 0 :=
            Finset.sum_eq_zero fun p hp ↦ by
              simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1, (Finset.mem_erase.mp hp).1]
          rw [hrest, zero_add]
          simp_rw [Fintype.sum_bool]
          simp only [↓reduceIte, hne_LR, one_mul, neg_one_mul, singleHatPairSum]; ring
        cases sgn
        · simp only [Fintype.sum_prod_type, Bool.true_eq_false, ↓reduceIte, zero_mul,
            Finset.sum_const_zero, zero_add]
          exact hinner false rfl
        · simp only [Fintype.sum_prod_type, Bool.false_eq_true, ↓reduceIte, zero_mul,
            Finset.sum_const_zero, add_zero]
          exact hinner true rfl
      change (singleHatNet m).evalHidden t.succ.succ x (e_out.symm (sgn, q, false)) +
        (singleHatNet m).evalHidden t.succ.succ x (e_out.symm (sgn, q, true)) = _
      rw [hfalse, htrue, relu_def]
      cases le_total (singleHatPairSum m t.castSucc (Nat.le_of_lt ht) x sgn pL)
          (singleHatPairSum m t.castSucc (Nat.le_of_lt ht) x sgn pR) with
      | inl hle => rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right hle]; ring
      | inr hge => rw [max_eq_right (sub_nonpos.mpr hge), max_eq_left hge, add_zero]
    refine ⟨fun q ↦ (hq_step q).symm ▸ (hnonneg_prev _).trans (le_max_left _ _), ?_⟩
    rw [← hfold_prev]
    refine le_antisymm
      ((fold_max_zero_le_iff _ _).mpr ⟨fold_max_zero_nonneg _ _, fun q ↦
        (hq_step q).symm ▸ max_le (le_fold_max_zero _ _) (le_fold_max_zero _ _)⟩)
      ((fold_max_zero_le_iff _ _).mpr ⟨fold_max_zero_nonneg _ _, fun p ↦ ?_⟩)
    have hdiv : p.val / 2 < 2 ^ (s - t.succ.val) := by
      have hpow : 2 ^ (s - t.castSucc.val) = 2 ^ (s - t.succ.val) * 2 := by
        rw [show s - t.castSucc.val = (s - t.succ.val) + 1 by
          simp only [Fin.val_castSucc, Fin.val_succ]; omega, pow_succ]
      have hp : p.val < 2 ^ (s - t.succ.val) * 2 := hpow ▸ p.isLt
      omega
    let q : Fin (2 ^ (s - t.succ.val)) := ⟨p.val / 2, hdiv⟩
    rcases Nat.mod_two_eq_zero_or_one p.val with hmod | hmod
    · have hp_eq : p = treeLeftChild ht q := Fin.ext (by dsimp [treeLeftChild, q]; omega)
      rw [hp_eq]
      exact (le_max_left _ _).trans ((hq_step q).symm.le.trans (le_fold_max_zero _ q))
    · have hp_eq : p = treeRightChild ht q := Fin.ext (by dsimp [treeRightChild, q]; omega)
      rw [hp_eq]
      exact (le_max_right _ _).trans ((hq_step q).symm.le.trans (le_fold_max_zero _ q))

private theorem singleHatNet_evalHidden_of_gt {d N L' : ℕ} (m : Fin d → Fin (N + 1))
    (j : Fin (L' + 1)) (hj : Nat.clog 2 d < j.val) (x : Fin d → ℝ)
    (i : Fin (singleHatWidth (Nat.clog 2 d) L' j)) :
    (singleHatNet m).evalHidden j.succ x i = kuhnHat d (fun r ↦ (N : ℝ) * x r - (m r : ℝ)) := by
  let s := Nat.clog 2 d
  induction j using Fin.induction with
  | zero => simp only [Fin.val_zero] at hj; omega
  | succ t ih =>
    have ht_le : s ≤ t.val := by simp only [Fin.val_succ] at hj; omega
    rcases eq_or_lt_of_le ht_le with ht_eq | ht_gt
    · have hinner_eval : (singleHatNet m).evalHidden t.succ.succ x i =
          relu ((∑ col : Fin (singleHatWidth s L' t.castSucc),
              (-1 : ℝ) * (singleHatNet m).evalHidden t.castSucc.succ x col) + 1) := by
        change relu ((∑ col : Fin (singleHatWidth s L' t.castSucc),
            singleHatWeights (d := d) (N := N) (L' := L') t.succ i col *
              (singleHatNet m).evalHidden t.castSucc.succ x col) +
            singleHatBiases m t.succ i) = _
        simp_rw [singleHatWeights_succ_eq ht_eq.symm, singleHatBiases_succ_eq m ht_eq.symm]
      have ht_cs_le : t.castSucc.val ≤ s := by simp [ht_eq]
      let e_in := treeIdxEquiv t.castSucc ht_cs_le
      let q₀ : Fin (2 ^ (s - t.castSucc.val)) := ⟨0, Nat.two_pow_pos _⟩
      have huniv : (Finset.univ : Finset (Fin (2 ^ (s - t.castSucc.val)))) = {q₀} := by
        ext q; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext
        have hpow : 2 ^ (s - t.castSucc.val) = 1 := by simp [ht_eq]
        omega
      have hroot : ∀ sgn : Bool, singleHatPairSum m t.castSucc ht_cs_le x sgn q₀ =
          Finset.univ.fold max 0 (fun r : Fin d ↦
            relu (if sgn then -((N : ℝ) * x r - (m r : ℝ)) else (N : ℝ) * x r - (m r : ℝ))) := by
        intro sgn
        obtain ⟨hnonneg, hfold⟩ := singleHatPairSum_invariant m t.castSucc ht_cs_le x sgn
        rw [← hfold, huniv, Finset.fold_singleton, max_eq_left (hnonneg q₀)]
      have hsum : (∑ col : Fin (singleHatWidth s L' t.castSucc),
          (-1 : ℝ) * (singleHatNet m).evalHidden t.castSucc.succ x col) =
          -(singleHatPairSum m t.castSucc ht_cs_le x false q₀ +
            singleHatPairSum m t.castSucc ht_cs_le x true q₀) := by
        have he_sum : (∑ col : Fin (singleHatWidth s L' t.castSucc),
            (-1 : ℝ) * (singleHatNet m).evalHidden t.castSucc.succ x col) =
            ∑ b : Bool × Fin (2 ^ (s - t.castSucc.val)) × Bool,
              (-1 : ℝ) * (singleHatNet m).evalHidden t.castSucc.succ x (e_in.symm b) :=
          Fintype.sum_equiv e_in _ _ fun col ↦ by simp [e_in]
        rw [he_sum]
        simp_rw [Fintype.sum_prod_type]
        rw [Fintype.sum_bool]
        simp only [huniv, Finset.sum_singleton, Fintype.sum_bool, e_in, singleHatPairSum]
        ring
      rw [hinner_eval, hsum, hroot false, hroot true]
      simp only [Bool.false_eq_true, ↓reduceIte, kuhnHat]
      congr 1; ring
    · have hinner_eval : (singleHatNet m).evalHidden t.succ.succ x i =
          relu ((∑ col : Fin (singleHatWidth s L' t.castSucc),
              (1 : ℝ) * (singleHatNet m).evalHidden t.castSucc.succ x col) + 0) := by
        change relu ((∑ col : Fin (singleHatWidth s L' t.castSucc),
            singleHatWeights (d := d) (N := N) (L' := L') t.succ i col *
              (singleHatNet m).evalHidden t.castSucc.succ x col) +
            singleHatBiases m t.succ i) = _
        have hgt_nat : Nat.clog 2 d < t.val := ht_gt
        have hne_nat : t.val ≠ Nat.clog 2 d := Nat.ne_of_gt hgt_nat
        simp_rw [singleHatWeights_succ_gt hgt_nat, singleHatBiases_succ_ne m hne_nat]
      have hw1 : singleHatWidth s L' t.castSucc = 1 := singleHatWidth_of_gt t.castSucc ht_gt
      have hsum : (∑ col : Fin (singleHatWidth s L' t.castSucc),
          (1 : ℝ) * (singleHatNet m).evalHidden t.castSucc.succ x col) =
          kuhnHat d (fun r ↦ (N : ℝ) * x r - (m r : ℝ)) := by
        have hprev : ∀ col : Fin (singleHatWidth s L' t.castSucc),
            (singleHatNet m).evalHidden t.castSucc.succ x col =
              kuhnHat d (fun r ↦ (N : ℝ) * x r - (m r : ℝ)) := fun col ↦ ih ht_gt col
        simp only [one_mul, hprev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hw1,
          one_smul]
      rw [hinner_eval, hsum, add_zero, relu_eq_self_of_nonneg (kuhnHat_nonneg _ _)]

private theorem singleHatNet_eval {d N L' : ℕ} (hL' : Nat.clog 2 d + 1 ≤ L')
    (m : Fin d → Fin (N + 1)) (x : Fin d → ℝ) :
    (singleHatNet m (L' := L')).eval x 0 = kuhnHat d (fun r ↦ (N : ℝ) * x r - (m r : ℝ)) := by
  have hgt : Nat.clog 2 d < (Fin.last L').val := by simp only [Fin.val_last]; omega
  have hw1 : singleHatWidth (Nat.clog 2 d) L' (Fin.last L') = 1 :=
    singleHatWidth_of_gt (Fin.last L') hgt
  rw [ReLUNetwork.eval_apply]
  have hprev : ∀ col : Fin (singleHatWidth (Nat.clog 2 d) L' (Fin.last L')),
      (singleHatNet m).evalHidden (Fin.last (L' + 1)) x col =
        kuhnHat d (fun r ↦ (N : ℝ) * x r - (m r : ℝ)) :=
    fun col ↦ singleHatNet_evalHidden_of_gt m (Fin.last L') hgt x col
  change ∑ col : Fin (singleHatWidth (Nat.clog 2 d) L' (Fin.last L')),
      (1 : ℝ) * (singleHatNet m).evalHidden (Fin.last (L' + 1)) x col = _
  simp only [one_mul, hprev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hw1, one_smul]

private theorem singleHatNet_width_le {d N L' : ℕ} (hd : 1 ≤ d) (m : Fin d → Fin (N + 1)) :
    (singleHatNet m (L' := L')).width ≤ 8 * d := by
  rw [ReLUNetwork.width_def]
  simp only [singleHatNet, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
  intro j; dsimp only [singleHatWidth]
  split_ifs with hj
  · have hpow : 2 ^ (Nat.clog 2 d - j.val) ≤ 2 ^ Nat.clog 2 d :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hclog := two_pow_clog_le_two_mul hd; omega
  · omega

private theorem singleHatNet_outRowNorm {d N L' : ℕ} (hL' : Nat.clog 2 d + 1 ≤ L')
    (m : Fin d → Fin (N + 1)) : (singleHatNet m (L' := L')).outRowNorm ≤ 1 := by
  have hgt : Nat.clog 2 d < (Fin.last L').val := by simp only [Fin.val_last]; omega
  have hw1 : singleHatWidth (Nat.clog 2 d) L' (Fin.last L') = 1 :=
    singleHatWidth_of_gt (Fin.last L') hgt
  rw [ReLUNetwork.outRowNorm_def]
  refine (fold_max_zero_le_iff _ 1).mpr ⟨zero_le_one, fun _ ↦ ?_⟩
  change ∑ _col : Fin (singleHatWidth (Nat.clog 2 d) L' (Fin.last L')), |(1 : ℝ)| ≤ 1
  simp [hw1]

private def hatLayerBound (d N L' : ℕ) (j : Fin (L' + 1)) : ℝ :=
  if j.val = 0 then 2 * (N : ℝ) else if j.val ≤ Nat.clog 2 d then 4
  else if j.val = Nat.clog 2 d + 1 then 5 else 1

private theorem one_le_hatLayerBound {d N L' : ℕ} (hN : 1 ≤ N) (j : Fin (L' + 1)) :
    1 ≤ hatLayerBound d N L' j := by
  dsimp only [hatLayerBound]; split_ifs
  · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  · norm_num
  · norm_num
  · exact le_rfl

private theorem singleHatNet_augRowNorm_le {d N L' : ℕ} (hN : 1 ≤ N)
    (m : Fin d → Fin (N + 1)) (j : Fin (L' + 1)) :
    (singleHatNet m (L' := L')).augRowNorm j ≤ hatLayerBound d N L' j := by
  let s := Nat.clog 2 d
  have hB0 : 0 ≤ hatLayerBound d N L' j := le_trans zero_le_one (one_le_hatLayerBound hN j)
  rw [ReLUNetwork.augRowNorm_def]
  refine (fold_max_zero_le_iff _ _).mpr ⟨hB0, fun row ↦ ?_⟩
  cases j using Fin.cases with
  | zero =>
    dsimp only [singleHatNet, Fin.cases_zero, hatLayerBound, Fin.val_zero]
    simp only [↓reduceIte]
    let idx := treeIdxEquiv (s := s) (L' := L') 0 (Nat.zero_le s) row
    change (∑ col : Fin d, |if idx.2.2 then (0 : ℝ)
        else if idx.2.1.val = col.val then (if idx.1 then -(N : ℝ) else (N : ℝ)) else 0|) +
      |if idx.2.2 then (0 : ℝ) else if hq : idx.2.1.val < d then
        (if idx.1 then (m ⟨idx.2.1.val, hq⟩ : ℝ) else -(m ⟨idx.2.1.val, hq⟩ : ℝ)) else 0| ≤
      2 * (N : ℝ)
    by_cases hp : idx.2.2
    · simp only [hp, ↓reduceIte, abs_zero, Finset.sum_const_zero, add_zero]
      exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    · simp only [hp]
      by_cases hq : idx.2.1.val < d
      · simp only [hq, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        let i₀ : Fin d := ⟨idx.2.1.val, hq⟩
        have hsum : (∑ col : Fin d, |if idx.2.1.val = col.val then
            (if idx.1 then -(N : ℝ) else (N : ℝ)) else 0|) = (N : ℝ) := by
          rw [Finset.sum_eq_single i₀]
          · cases idx.1 <;> simp [i₀]
          · intro col _ hcol; simp [show idx.2.1.val ≠ col.val from fun hv ↦ hcol (Fin.ext hv.symm)]
          · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
        have hbias : |if idx.1 then (m ⟨idx.2.1.val, hq⟩ : ℝ)
            else -(m ⟨idx.2.1.val, hq⟩ : ℝ)| ≤ (N : ℝ) := by
          have hm_le : (m i₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ (m i₀).isLt
          have hm0 : (0 : ℝ) ≤ (m i₀ : ℝ) := Nat.cast_nonneg (m i₀).val
          cases idx.1 <;> simp [abs_of_nonneg hm0, hm_le, i₀]
        linarith
      · have hsum : (∑ col : Fin d, |if idx.2.1.val = col.val then
            (if idx.1 then -(N : ℝ) else (N : ℝ)) else 0|) = 0 :=
          Finset.sum_eq_zero fun col _ ↦ by simp [show idx.2.1.val ≠ col.val by omega]
        simp only [hq, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hsum, abs_zero, add_zero]
        exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  | succ t =>
    dsimp only [singleHatNet] at row ⊢
    have hval_t : t.succ.val = t.val + 1 := Fin.val_succ t
    by_cases ht : t.val < s
    · have hbound : hatLayerBound d N L' t.succ = 4 := by
        dsimp only [hatLayerBound]; rw [hval_t]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hbound]
      let outIdx := treeIdxEquiv t.succ (Nat.succ_le_of_lt ht) row
      let e_in := treeIdxEquiv t.castSucc (Nat.le_of_lt ht)
      let pL := treeLeftChild ht outIdx.2.1; let pR := treeRightChild ht outIdx.2.1
      have hne_LR : pL ≠ pR := treeLeftChild_ne_rightChild ht outIdx.2.1
      have hterm : (∑ col : Fin (singleHatWidth s L' t.castSucc),
          |singleHatWeights (d := d) (N := N) (L' := L') t.succ row col|) +
          |singleHatBiases m t.succ row| =
          (∑ col : Fin (singleHatWidth s L' t.castSucc),
            |if (e_in col).1 = outIdx.1 then if outIdx.2.2 then
                if (e_in col).2.1 = pR then (1 : ℝ) else if (e_in col).2.1 = pL then -1 else 0
              else if (e_in col).2.1 = pL then 1 else 0 else 0|) := by
        have ht' : t.val < Nat.clog 2 d := ht
        have hne' : t.val ≠ Nat.clog 2 d := by omega
        have hw_congr : ∀ col : Fin (singleHatWidth s L' t.castSucc),
            singleHatWeights (d := d) (N := N) (L' := L') t.succ row col =
              if (e_in col).1 = outIdx.1 then if outIdx.2.2 then
                if (e_in col).2.1 = pR then (1 : ℝ) else if (e_in col).2.1 = pL then -1 else 0
              else if (e_in col).2.1 = pL then 1 else 0 else 0 :=
          fun col ↦ singleHatWeights_succ_lt ht' row col
        have hb0 : singleHatBiases m t.succ row = 0 := singleHatBiases_succ_ne m hne' row
        simp_rw [hw_congr]; rw [hb0, abs_zero, add_zero]
      have he_sum : (∑ col : Fin (singleHatWidth s L' t.castSucc),
            |if (e_in col).1 = outIdx.1 then if outIdx.2.2 then
                if (e_in col).2.1 = pR then (1 : ℝ) else if (e_in col).2.1 = pL then -1 else 0
              else if (e_in col).2.1 = pL then 1 else 0 else 0|) =
          ∑ b : Bool × Fin (2 ^ (s - t.castSucc.val)) × Bool,
            |if b.1 = outIdx.1 then if outIdx.2.2 then
                if b.2.1 = pR then (1 : ℝ) else if b.2.1 = pL then -1 else 0
              else if b.2.1 = pL then 1 else 0 else 0| :=
        Fintype.sum_equiv e_in _ _ fun col ↦ by simp [e_in]
      change (∑ col : Fin (singleHatWidth s L' t.castSucc),
          |singleHatWeights (d := d) (N := N) (L' := L') t.succ row col|) +
          |singleHatBiases m t.succ row| ≤ 4
      rw [hterm, he_sum]
      simp_rw [Fintype.sum_prod_type]
      have hterm_le : ∀ sgn' : Bool, ∀ p : Fin (2 ^ (s - t.castSucc.val)), ∀ _b : Bool,
          |if sgn' = outIdx.1 then if outIdx.2.2 then
              if p = pR then (1 : ℝ) else if p = pL then -1 else 0
            else if p = pL then 1 else 0 else 0| ≤
            if sgn' = outIdx.1 ∧ (p = pR ∨ p = pL) then 1 else 0 := fun sgn' p _ ↦ by
        by_cases hsgn : sgn' = outIdx.1
        · rw [ite_eq_left hsgn]
          by_cases hR : p = pR
          · rw [ite_eq_left (⟨hsgn, Or.inl hR⟩ : sgn' = outIdx.1 ∧ (p = pR ∨ p = pL)),
              ite_eq_left hR]; split_ifs <;> norm_num
          · rw [ite_eq_right hR]
            by_cases hL : p = pL
            · rw [ite_eq_left (⟨hsgn, Or.inr hL⟩ : sgn' = outIdx.1 ∧ (p = pR ∨ p = pL)),
                ite_eq_left hL]; split_ifs <;> norm_num
            · rw [ite_eq_right hL, ite_eq_right
                (fun (h : sgn' = outIdx.1 ∧ (p = pR ∨ p = pL)) ↦ h.2.elim hR hL)]
              split_ifs <;> norm_num
        · rw [ite_eq_right hsgn, ite_eq_right (fun h ↦ hsgn h.1)]; norm_num
      refine (Finset.sum_le_sum fun sgn' _ ↦ Finset.sum_le_sum fun p _ ↦
        Finset.sum_le_sum fun b _ ↦ hterm_le sgn' p b).trans ?_
      rw [Finset.sum_eq_single outIdx.1]
      · simp only [true_and]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ pR),
          ← Finset.sum_erase_add (Finset.univ.erase pR) _
            (Finset.mem_erase.mpr ⟨hne_LR, Finset.mem_univ pL⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase pR).erase pL,
            ∑ _b : Bool, (if x = pR ∨ x = pL then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
        rw [hrest, zero_add]; simp; norm_num
      · intro sgn' _ hsgn'; simp [hsgn']
      · intro hmem; exact absurd (Finset.mem_univ outIdx.1) hmem
    · by_cases ht_eq : t.val = s
      · have hbound : hatLayerBound d N L' t.succ = 5 := by
          dsimp only [hatLayerBound]; rw [hval_t]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hbound]
        have hterm : (∑ col : Fin (singleHatWidth s L' t.castSucc),
            |singleHatWeights (d := d) (N := N) (L' := L') t.succ row col|) +
            |singleHatBiases m t.succ row| =
            (∑ _col : Fin (singleHatWidth s L' t.castSucc), |(-1 : ℝ)|) + |(1 : ℝ)| := by
          have heq' : t.val = Nat.clog 2 d := ht_eq
          have hw_congr : ∀ col : Fin (singleHatWidth s L' t.castSucc),
              singleHatWeights (d := d) (N := N) (L' := L') t.succ row col = -1 :=
            fun col ↦ singleHatWeights_succ_eq heq' row col
          have hb1 : singleHatBiases m t.succ row = 1 := singleHatBiases_succ_eq m heq' row
          simp_rw [hw_congr]; rw [hb1]
        have hw4 : singleHatWidth s L' t.castSucc = 4 := by
          rw [singleHatWidth_of_le t.castSucc (by simp [ht_eq])]; simp [ht_eq]
        change (∑ col : Fin (singleHatWidth s L' t.castSucc),
            |singleHatWeights (d := d) (N := N) (L' := L') t.succ row col|) +
            |singleHatBiases m t.succ row| ≤ 5
        rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hw4]
        norm_num
      · have hbound : hatLayerBound d N L' t.succ = 1 := by
          dsimp only [hatLayerBound]; rw [hval_t]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hbound]
        have hterm : (∑ col : Fin (singleHatWidth s L' t.castSucc),
            |singleHatWeights (d := d) (N := N) (L' := L') t.succ row col|) +
            |singleHatBiases m t.succ row| =
            (∑ _col : Fin (singleHatWidth s L' t.castSucc), |(1 : ℝ)|) + |(0 : ℝ)| := by
          have hgt : Nat.clog 2 d < t.val := by omega
          have hne' : t.val ≠ Nat.clog 2 d := ht_eq
          have hw_congr : ∀ col : Fin (singleHatWidth s L' t.castSucc),
              singleHatWeights (d := d) (N := N) (L' := L') t.succ row col = 1 :=
            fun col ↦ singleHatWeights_succ_gt hgt row col
          have hb0 : singleHatBiases m t.succ row = 0 := singleHatBiases_succ_ne m hne' row
          simp_rw [hw_congr]; rw [hb0]
        have hw1 : singleHatWidth s L' t.castSucc = 1 :=
          singleHatWidth_of_gt t.castSucc (by omega : s < t.val)
        change (∑ col : Fin (singleHatWidth s L' t.castSucc),
            |singleHatWeights (d := d) (N := N) (L' := L') t.succ row col|) +
            |singleHatBiases m t.succ row| ≤ 1
        rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hw1]
        norm_num

private theorem prod_hatLayerBound_eq {d N L' : ℕ} (hL' : Nat.clog 2 d + 1 ≤ L') :
    (∏ j : Fin (L' + 1), hatLayerBound d N L' j) = 10 * (4 : ℝ) ^ Nat.clog 2 d * (N : ℝ) := by
  let s := Nat.clog 2 d
  let emb : Fin (s + 2) ↪ Fin (L' + 1) := Fin.castLEEmb (by omega)
  have hsub : (∏ j : Fin (L' + 1), hatLayerBound d N L' j) =
      ∏ k : Fin (s + 2), hatLayerBound d N L' (emb k) := by
    rw [← Finset.prod_map Finset.univ emb]
    refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have hj_ge : s + 2 ≤ j.val := by
      by_contra hlt; push Not at hlt
      exact hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    dsimp only [hatLayerBound]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hsub, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  have h0 : hatLayerBound d N L' (emb 0) = 2 * (N : ℝ) := by simp [hatLayerBound, emb]
  have hmid : ∀ k : Fin s, hatLayerBound d N L' (emb k.castSucc.succ) = 4 := fun k ↦ by
    have hk : k.val < s := k.isLt
    have hval : (emb k.castSucc.succ).val = k.val + 1 := rfl
    dsimp only [hatLayerBound]
    rw [hval, ite_eq_right (by omega), ite_eq_left (by omega)]
  have hend : hatLayerBound d N L' (emb (Fin.last s).succ) = 5 := by
    have hval : (emb (Fin.last s).succ).val = s + 1 := rfl
    dsimp only [hatLayerBound]
    rw [hval, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  rw [h0, hend]
  simp only [hmid, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private def kuhnGridApproxNet {d N L' : ℕ} (Φ : (Fin d → ℝ) → ℝ) : ReLUNetwork d 1 (L' + 1) :=
  linearCombineScalarNetworks (fun m : Fin d → Fin (N + 1) ↦ singleHatNet m (L' := L'))
    (fun m ↦ Φ (fun i ↦ (m i : ℝ) / (N : ℝ)))

private theorem card_grid_le {d N : ℕ} (hN : 1 ≤ N) :
    Fintype.card (Fin d → Fin (N + 1)) ≤ 2 ^ d * N ^ d := by
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d

private theorem kuhnGridApproxNet_properties {d N L' : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hL' : Nat.clog 2 d + 1 ≤ L') {Φ : (Fin d → ℝ) → ℝ} (hΦ : InUnitLipschitzBall d Φ) :
    (kuhnGridApproxNet (N := N) (L' := L') Φ).width ≤ (8 * d * 2 ^ d) * N ^ d ∧
      (∀ j : Fin (L' + 1),
        (kuhnGridApproxNet (N := N) (L' := L') Φ).augRowNorm j ≤ hatLayerBound d N L' j) ∧
      (kuhnGridApproxNet (N := N) (L' := L') Φ).outRowNorm ≤ (2 ^ d * N ^ d : ℝ) ∧
      (∀ x ∈ unitCube d,
        |Φ x - (kuhnGridApproxNet (N := N) (L' := L') Φ).eval x 0| ≤ 1 / (N : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hw := linearCombineScalarNetworks_width_le
      (fun m : Fin d → Fin (N + 1) ↦ singleHatNet m (L' := L'))
      (fun m ↦ Φ (fun i ↦ (m i : ℝ) / (N : ℝ))) (fun m ↦ singleHatNet_width_le hd m)
    calc (kuhnGridApproxNet (N := N) (L' := L') Φ).width
        ≤ Fintype.card (Fin d → Fin (N + 1)) * (8 * d) := hw
      _ ≤ (2 ^ d * N ^ d) * (8 * d) := Nat.mul_le_mul_right _ (card_grid_le (d := d) hN)
      _ = (8 * d * 2 ^ d) * N ^ d := by ring
  · exact fun j ↦ linearCombineScalarNetworks_augRowNorm_le _ _ j
      (le_trans zero_le_one (one_le_hatLayerBound hN j)) (fun m ↦ singleHatNet_augRowNorm_le hN m j)
  · have hout := linearCombineScalarNetworks_outRowNorm_le
      (fun m : Fin d → Fin (N + 1) ↦ singleHatNet m (L' := L'))
      (fun m ↦ Φ (fun i ↦ (m i : ℝ) / (N : ℝ))) zero_le_one zero_le_one
      (fun m ↦ hΦ.1 _ (grid_point_mem_unitCube hN m)) (fun m ↦ singleHatNet_outRowNorm hL' m)
    have hc : (Fintype.card (Fin d → Fin (N + 1)) : ℝ) ≤ (2 ^ d * N ^ d : ℝ) := by
      exact_mod_cast card_grid_le (d := d) hN
    exact hout.trans (by linarith)
  · intro x hx; rw [kuhnGridApproxNet, linearCombineScalarNetworks_eval]
    simp_rw [singleHatNet_eval hL']; exact abs_sub_kuhnHat_interpolant_le hN hΦ hx

/-- Per-layer-budget quantitative uniform approximation theorem on `[0, 1]^d`: the norm bounds
$B_j \ge 1$ and $B_{\mathrm{out}} \ge 0$ depend only on $(d, L, K)$ and NOT on $\Phi$. -/
theorem jiao_approx_bound_layer_budget {d : ℕ} (hd : 1 ≤ d) :
    ∃ c > 0, ∃ C > 0,
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {W L : ℕ}, c * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) ≤ (W : ℝ) →
        2 * ⌈Real.log (d : ℝ)⌉₊ + 2 ≤ L →
        ∃ (B : Fin L → ℝ) (B_out : ℝ),
          (∀ j, 1 ≤ B j) ∧ 0 ≤ B_out ∧ B_out * (∏ j : Fin L, B j) ≤ K ∧
          ∀ {Φ : (Fin d → ℝ) → ℝ}, InUnitLipschitzBall d Φ →
            ∃ Ψ : ReLUNetwork d 1 L,
              Ψ.width ≤ W ∧ (∀ j, Ψ.augRowNorm j ≤ B j) ∧ Ψ.outRowNorm ≤ B_out ∧
              ∀ x ∈ unitCube d, |Φ x - Ψ.eval x 0| ≤ C * K ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
  let C₀ : ℝ := 10 * (2 : ℝ) ^ d * (4 : ℝ) ^ Nat.clog 2 d
  have hC₀_ge : 10 ≤ C₀ := by
    have hmul : (1 : ℝ) ≤ (2 : ℝ) ^ d * (4 : ℝ) ^ Nat.clog 2 d :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    dsimp [C₀]; linarith
  have hC₀_pos : 0 < C₀ := by linarith
  let c : ℝ := (8 * d * 2 ^ d : ℝ)
  let C : ℝ := 2 * C₀ ^ ((1 : ℝ) / ((d : ℝ) + 1))
  refine ⟨c, by dsimp [c]; positivity, C, by dsimp [C]; positivity, ?_⟩
  intro K hK W L hW hL
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  by_cases hK_small : K < C₀
  · refine ⟨fun _ ↦ 1, 0, fun _ ↦ le_rfl, le_rfl, by simp; linarith, ?_⟩
    intro Φ hΦ
    refine ⟨zeroNetwork d 1 L, by simp, fun j ↦ by simp, by simp, fun x hx ↦ ?_⟩
    rw [zeroNetwork_eval, Pi.zero_apply, sub_zero]
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hrpow : C₀ ^ (-(1 : ℝ) / ((d : ℝ) + 1)) ≤ K ^ (-(1 : ℝ) / ((d : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_nonpos hK_pos hK_small.le
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
    have hcancel : C₀ ^ ((1 : ℝ) / ((d : ℝ) + 1)) * C₀ ^ (-(1 : ℝ) / ((d : ℝ) + 1)) = 1 := by
      rw [← Real.rpow_add hC₀_pos]; ring_nf; exact Real.rpow_zero C₀
    have hpow_ge : 1 ≤ C * K ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := calc (1 : ℝ) ≤ 2 * 1 := by norm_num
      _ = 2 * (C₀ ^ ((1 : ℝ) / ((d : ℝ) + 1)) * C₀ ^ (-(1 : ℝ) / ((d : ℝ) + 1))) := by rw [hcancel]
      _ ≤ 2 * (C₀ ^ ((1 : ℝ) / ((d : ℝ) + 1)) * K ^ (-(1 : ℝ) / ((d : ℝ) + 1))) := by gcongr
      _ = C * K ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by ring
    exact (hΦ.1 x hx).trans hpow_ge
  · push Not at hK_small
    cases L with
    | zero => omega
    | succ L' =>
      have hclog := clog_two_le_two_mul_ceil_log hd
      have hL' : Nat.clog 2 d + 1 ≤ L' := by omega
      set t : ℝ := (K / C₀) ^ ((1 : ℝ) / ((d : ℝ) + 1))
      have ht_ge1 : (1 : ℝ) ≤ t := by
        have h1 : (1 : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) ≤ t :=
          Real.rpow_le_rpow zero_le_one ((one_le_div hC₀_pos).mpr hK_small) (by positivity)
        simpa using h1
      let N : ℕ := ⌊t⌋₊
      have hN : 1 ≤ N := Nat.le_floor (by simpa using ht_ge1)
      have hN_le_t : (N : ℝ) ≤ t := Nat.floor_le (le_trans zero_le_one ht_ge1)
      have hNd1 : (N : ℝ) ^ (d + 1) ≤ K / C₀ := by
        have hpow_t : t ^ (d + 1) = K / C₀ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          push_cast; rw [one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_t (d + 1)).trans_eq hpow_t
      refine ⟨hatLayerBound d N L', (2 ^ d * N ^ d : ℝ),
        fun j ↦ one_le_hatLayerBound hN j, by positivity, ?_, ?_⟩
      · rw [prod_hatLayerBound_eq hL']
        have hprod_eq : (2 ^ d * N ^ d : ℝ) * (10 * (4 : ℝ) ^ Nat.clog 2 d * (N : ℝ)) =
            C₀ * (N : ℝ) ^ (d + 1) := by dsimp [C₀]; rw [pow_succ]; ring
        rw [hprod_eq]; exact (le_div_iff₀' hC₀_pos).mp hNd1
      · intro Φ hΦ
        obtain ⟨hw, haug, hout, herr⟩ := kuhnGridApproxNet_properties hd hN hL' hΦ
        refine ⟨kuhnGridApproxNet (N := N) (L' := L') Φ, ?_, haug, hout, ?_⟩
        · have h1 : (N : ℝ) ^ d ≤ K ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
            have ht_le : t ≤ K ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
              Real.rpow_le_rpow (by positivity) (div_le_self (by linarith) (by linarith))
                (by positivity)
            have hpow_le : (N : ℝ) ^ d ≤ (K ^ ((1 : ℝ) / ((d : ℝ) + 1))) ^ d :=
              pow_le_pow_left₀ (Nat.cast_nonneg N) (hN_le_t.trans ht_le) d
            calc (N : ℝ) ^ d ≤ (K ^ ((1 : ℝ) / ((d : ℝ) + 1))) ^ d := hpow_le
              _ = K ^ ((d : ℝ) / ((d : ℝ) + 1)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_eq_div]
          have hexp_le : (d : ℝ) / ((d : ℝ) + 1) ≤ (2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2) := by
            rw [div_le_div_iff₀ hd_pos (by positivity)]; linarith
          have hrpow_le : K ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤
              K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) :=
            Real.rpow_le_rpow_of_exponent_le hK hexp_le
          have hNd_le : ((8 * d * 2 ^ d) * N ^ d : ℝ) ≤ (W : ℝ) := calc
              ((8 * d * 2 ^ d) * N ^ d : ℝ) = c * (N : ℝ) ^ d := by dsimp [c]
            _ ≤ c * K ^ ((d : ℝ) / ((d : ℝ) + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ c * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) :=
                mul_le_mul_of_nonneg_left hrpow_le (by positivity)
            _ ≤ (W : ℝ) := hW
          exact hw.trans (by exact_mod_cast hNd_le)
        · intro x hx
          refine (herr x hx).trans ?_
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
          have ht_lt_2N : t ≤ 2 * (N : ℝ) := by
            have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            linarith [Nat.lt_floor_add_one t]
          have hinv_N : 1 / (N : ℝ) ≤ 2 / t := by
            rw [div_le_div_iff₀ hN_pos (lt_of_lt_of_le zero_lt_one ht_ge1)]; linarith
          have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
          have h2_div_t : 2 / t = C * K ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
            dsimp [t, C]
            rw [Real.div_rpow hK_pos.le hC₀_pos.le, div_div_eq_mul_div, div_eq_mul_inv,
              ← Real.rpow_neg hK_pos.le, neg_div]
          exact hinv_N.trans_eq h2_div_t

/-- Quantitative uniform ReLU approximation rate over the unit ball of
$\mathcal{C}^{0, 1}([0, 1]^d)$ (Jiao, Wang, and Yang 2023). -/
theorem jiao_approx_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ c > 0, ∃ C > 0,
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {W L : ℕ}, c * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) ≤ (W : ℝ) →
        2 * ⌈Real.log (d : ℝ)⌉₊ + 2 ≤ L →
      ∀ {Φ : (Fin d → ℝ) → ℝ}, InUnitLipschitzBall d Φ →
        ∃ Ψ : ReLUNetwork d 1 L, InNNClass Ψ W K ∧
          ∀ x ∈ unitCube d, |Φ x - Ψ.eval x 0| ≤ C * K ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
  obtain ⟨c, hc, C, hC, hmain⟩ := jiao_approx_bound_layer_budget hd
  refine ⟨c, hc, C, hC, fun {K} hK {W L} hW hL {Φ} hΦ ↦ ?_⟩
  obtain ⟨B, B_out, hB1, hB_out0, hBK, hΨ_ex⟩ := hmain hK hW hL
  obtain ⟨Ψ, hΨW, hΨaug, hΨout, hΨerr⟩ := hΨ_ex hΦ
  refine ⟨Ψ, ⟨hΨW, ?_⟩, hΨerr⟩
  have hprod : (∏ j : Fin L, max (Ψ.augRowNorm j) 1) ≤ ∏ j : Fin L, B j :=
    Finset.prod_le_prod₀ (fun j _ ↦ le_trans zero_le_one (le_max_right _ 1))
      fun j _ ↦ max_le (hΨaug j) (hB1 j)
  calc Ψ.weightNormProd = Ψ.outRowNorm * ∏ j : Fin L, max (Ψ.augRowNorm j) 1 :=
      Ψ.weightNormProd_def
    _ ≤ B_out * ∏ j : Fin L, B j := mul_le_mul hΨout hprod
        (Finset.prod_nonneg fun j _ ↦ le_trans zero_le_one (le_max_right _ 1)) hB_out0
    _ ≤ K := hBK

/-- Vector-valued extension of `jiao_approx_bound` obtained by parallel stacking. -/
theorem jiao_approx_bound_vector {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∃ c > 0, ∃ C > 0,
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {W L : ℕ}, (m : ℝ) * (c * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) + 1) ≤ (W : ℝ) →
        2 * ⌈Real.log (d : ℝ)⌉₊ + 2 ≤ L →
      ∀ {Φ : (Fin d → ℝ) → Fin m → ℝ}, (∀ r : Fin m, InUnitLipschitzBall d (fun x ↦ Φ x r)) →
        ∃ Ψ : ReLUNetwork d m L, InNNClass Ψ W K ∧
          ∀ x ∈ unitCube d, ∀ r : Fin m,
            |Φ x r - Ψ.eval x r| ≤ C * K ^ (-(1 : ℝ) / ((d : ℝ) + 1)) := by
  obtain ⟨c, hc, C, hC, hmain⟩ := jiao_approx_bound_layer_budget hd
  refine ⟨c, hc, C, hC, fun {K} hK {W L} hW hL {Φ} hΦ ↦ ?_⟩
  let W₀ : ℕ := ⌈c * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2))⌉₊
  obtain ⟨B, B_out, hB1, hB_out0, hBK, hΨ_ex⟩ := hmain (W := W₀) hK (Nat.le_ceil _) hL
  classical
  have hall : ∀ r : Fin m, ∃ Ψ : ReLUNetwork d 1 L,
      Ψ.width ≤ W₀ ∧ (∀ j, Ψ.augRowNorm j ≤ B j) ∧ Ψ.outRowNorm ≤ B_out ∧
      ∀ x ∈ unitCube d, |Φ x r - Ψ.eval x 0| ≤ C * K ^ (-(1 : ℝ) / ((d : ℝ) + 1)) :=
    fun r ↦ hΨ_ex (hΦ r)
  choose nets hnets_W hnets_aug hnets_out hnets_err using hall
  have hmW₀_le_W : m * W₀ ≤ W := by
    have hceil_lt : (W₀ : ℝ) ≤ c * K ^ ((2 * (d : ℝ) + 1) / (2 * (d : ℝ) + 2)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmul_le : ((m * W₀ : ℕ) : ℝ) ≤ (W : ℝ) := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left hceil_lt (Nat.cast_nonneg m)).trans hW
    exact_mod_cast hmul_le
  have hstack := stackScalarNetworks_inNNClass nets hB1 hB_out0 hBK hnets_W hnets_aug hnets_out
  refine ⟨stackScalarNetworks nets, ⟨hstack.1.trans hmW₀_le_W, hstack.2⟩, fun x hx r ↦ ?_⟩
  rw [stackScalarNetworks_eval]; exact hnets_err r x hx

/-! ### 3. Counterexample on Unbounded $\mathcal{C}^{0, 1}([0, 1]^d)$ -/

/-- Without restricting $\Phi \in \mathcal{C}^{0, 1}([0, 1]^d)$ to a bounded ball, the worst-case
approximation error of $\mathcal{NN}(W, L, K)$ on $[0, 1]^d$ is infinite. -/
theorem unbounded_lipschitz_approx_unbounded (d W L : ℕ) (K M_err : ℝ) :
    ∃ Φ : (Fin d → ℝ) → ℝ, LipschitzWith 1 Φ ∧
      (∀ x ∈ unitCube d, ∀ y ∈ unitCube d,
        |Φ x - Φ y| ≤ Finset.univ.fold max 0 (fun i ↦ |x i - y i|)) ∧
      ∀ Ψ : ReLUNetwork d 1 L, InNNClass Ψ W K →
        ∃ x ∈ unitCube d, M_err < |Φ x - Ψ.eval x 0| := by
  refine ⟨fun _ ↦ |K| + |M_err| + 1, (LipschitzWith.const _).weaken (by norm_num),
    fun _ _ _ _ ↦ ?_, fun Ψ hΨ ↦ ?_⟩
  · simp [fold_max_zero_nonneg]
  · refine ⟨0, zero_mem_unitCube d, ?_⟩
    have hΨ_le : |Ψ.eval 0 0| ≤ |K| :=
      (Ψ.abs_eval_le_weightNormProd_of_abs_le_one
        (fun r ↦ abs_le_one_of_mem_unitCube (zero_mem_unitCube d) r) 0).trans
        (hΨ.2.trans (le_abs_self K))
    have hpos : 0 < |K| + |M_err| + 1 - Ψ.eval 0 0 := by
      linarith [(abs_le.mp hΨ_le).2, abs_nonneg M_err]
    have hge : |M_err| + 1 ≤ |K| + |M_err| + 1 - Ψ.eval 0 0 := by
      linarith [(abs_le.mp hΨ_le).2]
    rw [abs_of_pos hpos]
    linarith [le_abs_self M_err]

end Papers.arxiv_2602_13169
