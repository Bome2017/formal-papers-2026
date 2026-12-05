module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Core Definitions for Gradient Descent with Pruning in Deep Neural Network Regression

This module defines the mathematical objects from Sections 1–3 and 5 of Kohler, Krzyżak, and
Molinero Römer (`arXiv:2608.25743v1`):

- Truncation operator `trunc β z`, `(p, C)`-smoothness `IsPSmooth`, and domain cubes.
- Parameter spaces `WeightIdx d L r_n` and `WeightVec d L r_n`, feedforward logistic-sigmoid
  neural networks `evalLayerNet`, `evalNet`, and their canonical `NeuralNetwork.ANN` bridge `toANN`.
- Pruning masks `IsActiveBoundedBy`, orthogonal weight projection `pruneProj`, empirical `L²` risk
  `empiricalRisk`, Armijo backtracking step sizes (`alg2`), gradient descent iterates, and
  truncated neural network regression estimator `truncatedEstimate`.
- Random uniform weight initialization laws, independent uniform `r`-subset pruning laws, and
  regression assumptions `(A1)`–`(A4)`.
- Compact `d*`-dimensional Lipschitz manifolds `IsLipschitzManifold` (via `BiLipschitzOnWith`)
  and `δ`-neighborhoods `deltaNeighborhood`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- , –: `evalLayerNet`, `evalNet`, `toANN`.
- –, , : `IsZeroOutputInit`,
  `IsUniformWeightInit`, `IsUniformPruneLaw`, `empiricalRisk`, `armijoAccept`, `gdIterate`,
  `alg2StopTime`, `truncatedEstimate`.
- : `smoothOrder`, `smoothFrac`, `IsPSmooth`.
- `(A1)`–`(A4)`: `IsRegressionSetting`.
- , : `IsLipschitzManifold`, `deltaNeighborhood`.
- –: `pruneProj`, `prunedEmpiricalRisk`.

## Formalization Notes

None in the definitions themselves (notational note: `supp(P_X)` in Section 1.7 had `>` in place
of `≤` inside the ball probability; Section 1.2/5.3 figure and risk formulas confirm input and
output layers remain unpruned while hidden layers `1 ≤ l ≤ L - 1` have active in-degree `≤ r`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory
  RealInnerProductSpace Topology

namespace Papers.arxiv_2608_25743

/-! ### Truncation and Domain Cubes -/

section TruncationAndCubes

/-- Symmetric truncation operator `T_β(z) = max (-β) (min β z)`. -/
def trunc (β z : ℝ) : ℝ := max (-β) (min β z)

lemma trunc_def (β z : ℝ) : trunc β z = max (-β) (min β z) := rfl

@[simp, grind =]
lemma trunc_apply (β z : ℝ) : trunc β z = max (-β) (min β z) := rfl

/-- Boundedness `|trunc β z| ≤ β` whenever `0 ≤ β`. -/
theorem abs_trunc_le {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) : |trunc β z| ≤ β := by
  rw [trunc_def, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- Idempotence `trunc β z = z` whenever `|z| ≤ β`. -/
theorem trunc_eq_self {β z : ℝ} (hz : |z| ≤ β) : trunc β z = z := by
  rw [trunc_def]
  have h1 : min β z = z := min_eq_right (abs_le.mp hz).2
  rw [h1]
  exact max_eq_right (abs_le.mp hz).1

/-- Truncation decreases distance to any target `y` with `|y| ≤ β`. -/
theorem abs_trunc_sub_le {β y z : ℝ} (hy : |y| ≤ β) : |trunc β z - y| ≤ |z - y| := by
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  rw [trunc_def]
  rcases le_total z (-β) with hz1 | hz1
  · have hmin : min β z = z := min_eq_right (by linarith)
    rw [hmin, max_eq_left hz1, abs_sub_comm (-β) y, abs_sub_comm z y]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rcases le_total z β with hz2 | hz2
    · have hmin : min β z = z := min_eq_right hz2
      rw [hmin, max_eq_right hz1]
    · have hmin : min β z = β := min_eq_left hz2
      rw [hmin, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

/-- Truncation is `1`-Lipschitz on `ℝ`. -/
theorem abs_trunc_sub_trunc_le (β z₁ z₂ : ℝ) :
    |trunc β z₁ - trunc β z₂| ≤ |z₁ - z₂| := by
  have hmax : ∀ a b c : ℝ, |max a b - max a c| ≤ |b - c| := fun a b c ↦ by
    rcases le_total a b with hab | hab <;> rcases le_total a c with hac | hac
    · simp [max_eq_right hab, max_eq_right hac]
    · rw [max_eq_right hab, max_eq_left hac, abs_of_nonneg (sub_nonneg.mpr hab),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hab, max_eq_right hac, abs_of_nonpos (sub_nonpos.mpr hac),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left hab, max_eq_left hac]
  have hmin : ∀ a b c : ℝ, |min a b - min a c| ≤ |b - c| := fun a b c ↦ by
    rcases le_total b a with hba | hba <;> rcases le_total c a with hca | hca
    · simp [min_eq_right hba, min_eq_right hca]
    · rw [min_eq_right hba, min_eq_left hca, abs_of_nonpos (sub_nonpos.mpr hba),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left hba, min_eq_right hca, abs_of_nonneg (sub_nonneg.mpr hca),
        abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_left hba, min_eq_left hca]
  rw [trunc_def, trunc_def]
  exact (hmax (-β) (min β z₁) (min β z₂)).trans (hmin β z₁ z₂)

@[fun_prop]
theorem continuous_trunc (β : ℝ) : Continuous (trunc β) := by
  unfold trunc
  fun_prop

@[fun_prop]
theorem measurable_trunc (β : ℝ) : Measurable (trunc β) :=
  (continuous_trunc β).measurable

/-- Closed coordinate hypercube `[-α, α]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def closedCube (d : ℕ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-α) α}

lemma closedCube_def (d : ℕ) (α : ℝ) :
    closedCube d α = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (-α) α} := rfl

/-- Half-open coordinate hypercube `[-α, α)^d` in `EuclideanSpace ℝ (Fin d)`. -/
def halfOpenCube (d : ℕ) (α : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ico (-α) α}

lemma halfOpenCube_def (d : ℕ) (α : ℝ) :
    halfOpenCube d α = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ico (-α) α} := rfl

@[simp, grind =]
lemma mem_closedCube_iff {d : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube d α ↔ ∀ i : Fin d, x i ∈ Set.Icc (-α) α := Iff.rfl

lemma mem_closedCube_iff_abs_le {d : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube d α ↔ ∀ i : Fin d, |x i| ≤ α := by
  simp only [mem_closedCube_iff, Set.mem_Icc, abs_le]

@[simp, grind =]
lemma mem_halfOpenCube_iff {d : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfOpenCube d α ↔ ∀ i : Fin d, x i ∈ Set.Ico (-α) α := Iff.rfl

lemma halfOpenCube_subset_closedCube (d : ℕ) (α : ℝ) :
    halfOpenCube d α ⊆ closedCube d α := fun _ hx i ↦ ⟨(hx i).1, (hx i).2.le⟩

lemma zero_mem_closedCube {d : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ closedCube d α := fun _ ↦
  ⟨neg_nonpos.mpr hα, hα⟩

/-- `closedCube d α` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_closedCube (d : ℕ) (α : ℝ) : IsCompact (closedCube d α) := by
  have hpi : closedCube d α =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-α) α) := by
    ext x
    simp only [mem_closedCube_iff, Set.mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph,
      PiLp.continuousLinearEquiv_apply, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  rw [hpi]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- `closedCube d α` is measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_closedCube (d : ℕ) (α : ℝ) : MeasurableSet (closedCube d α) :=
  (isCompact_closedCube d α).measurableSet

/-- Euclidean norm bound on `closedCube d α`: `‖x‖ ≤ √d * α` when `0 ≤ α`. -/
theorem norm_le_of_mem_closedCube {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedCube d α) :
    ‖x‖ ≤ Real.sqrt (d : ℝ) * α := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * α ^ 2 := by
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _ : Fin d, α ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          have hi := hx i
          nlinarith [hi.1, hi.2]
      _ = (d : ℝ) * α ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hα])

end TruncationAndCubes

/-! ### `(p, C)`-Smoothness -/

section PSmooth

/-- Integer smoothness order `q = ⌈p⌉₊ - 1` (`q ∈ ℕ` with `p = q + s`, `s ∈ (0, 1]` for `p > 0`). -/
noncomputable def smoothOrder (p : ℝ) : ℕ := ⌈p⌉₊ - 1

lemma smoothOrder_def (p : ℝ) : smoothOrder p = ⌈p⌉₊ - 1 := rfl

/-- Fractional Hölder exponent `s = p - q` (`s ∈ (0, 1]` for `p > 0`). -/
noncomputable def smoothFrac (p : ℝ) : ℝ := p - (smoothOrder p : ℝ)

lemma smoothFrac_def (p : ℝ) : smoothFrac p = p - (smoothOrder p : ℝ) := rfl

lemma smoothOrder_add_smoothFrac (p : ℝ) :
    (smoothOrder p : ℝ) + smoothFrac p = p := by
  rw [smoothFrac]; ring

lemma smoothFrac_pos {p : ℝ} (hp : 0 < p) : 0 < smoothFrac p := by
  have hpos : 1 ≤ ⌈p⌉₊ := Nat.one_le_ceil_iff.mpr hp
  have hlt : ((⌈p⌉₊ - 1 : ℕ) : ℝ) < p := by
    have := Nat.lt_ceil.mp (Nat.sub_lt hpos Nat.one_pos)
    exact this
  rw [smoothFrac, smoothOrder]
  linarith

lemma smoothFrac_le_one {p : ℝ} (hp : 0 < p) : smoothFrac p ≤ 1 := by
  have hpos : 1 ≤ ⌈p⌉₊ := Nat.one_le_ceil_iff.mpr hp
  have hle : p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
  rw [smoothFrac, smoothOrder, Nat.cast_sub hpos, Nat.cast_one]
  linarith

lemma smoothOrder_eq_of_add {q : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    smoothOrder ((q : ℝ) + s) = q := by
  rw [smoothOrder_def]
  have hceil : ⌈(q : ℝ) + s⌉₊ = q + 1 := by
    rw [Nat.ceil_eq_iff (by positivity)]
    constructor
    · push_cast; linarith
    · push_cast; linarith
  rw [hceil]
  omega

lemma smoothFrac_eq_of_add {q : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    smoothFrac ((q : ℝ) + s) = s := by
  rw [smoothFrac_def, smoothOrder_eq_of_add hs0 hs1]
  ring

/-- Definition of `(p, C)`-smoothness on `EuclideanSpace ℝ (Fin d)`: `m` is `C^{smoothOrder p}`
on `ℝ^d` and every coordinate partial derivative of order `smoothOrder p` is globally
`smoothFrac p`-Hölder continuous with constant `C` in Euclidean norm. -/
def IsPSmooth {d : ℕ} (p C : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (smoothOrder p : ℕ∞) m ∧
    ∀ (idx : Fin (smoothOrder p) → Fin d) (x z : EuclideanSpace ℝ (Fin d)),
      |iteratedFDeriv ℝ (smoothOrder p) m x (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ)) -
        iteratedFDeriv ℝ (smoothOrder p) m z (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| ≤
          C * ‖x - z‖ ^ smoothFrac p

lemma isPSmooth_def {d : ℕ} (p C : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPSmooth p C m =
      (ContDiff ℝ (smoothOrder p : ℕ∞) m ∧
        ∀ (idx : Fin (smoothOrder p) → Fin d) (x z : EuclideanSpace ℝ (Fin d)),
          |iteratedFDeriv ℝ (smoothOrder p) m x (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ)) -
            iteratedFDeriv ℝ (smoothOrder p) m z (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| ≤
              C * ‖x - z‖ ^ smoothFrac p) := rfl

lemma isPSmooth_iff {d : ℕ} {p C : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPSmooth p C m ↔
      ContDiff ℝ (smoothOrder p : ℕ∞) m ∧
        ∀ (idx : Fin (smoothOrder p) → Fin d) (x z : EuclideanSpace ℝ (Fin d)),
          |iteratedFDeriv ℝ (smoothOrder p) m x (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ)) -
            iteratedFDeriv ℝ (smoothOrder p) m z (fun j ↦ EuclideanSpace.single (idx j) (1 : ℝ))| ≤
              C * ‖x - z‖ ^ smoothFrac p := Iff.rfl

theorem IsPSmooth.contDiff {d : ℕ} {p C : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : IsPSmooth p C m) : ContDiff ℝ (smoothOrder p : ℕ∞) m := hm.1

theorem IsPSmooth.continuous {d : ℕ} {p C : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : IsPSmooth p C m) : Continuous m := hm.1.continuous

@[fun_prop]
theorem IsPSmooth.measurable {d : ℕ} {p C : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : IsPSmooth p C m) : Measurable m := hm.continuous.measurable

/-- Every `(p, C)`-smooth function is bounded on any closed cube `[-α, α]^d`. -/
theorem IsPSmooth.exists_bound_on_closedCube {d : ℕ} {p C : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : IsPSmooth p C m) (α : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedCube d α, |m x| ≤ M := by
  by_cases hne : (closedCube d α).Nonempty
  · obtain ⟨B, hB⟩ := (isCompact_closedCube d α).exists_bound_of_continuousOn
      hm.continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx ↦ ?_⟩
    exact le_trans (by simpa [Real.norm_eq_abs] using hB x hx) (le_max_left _ _)
  · refine ⟨0, le_rfl, fun x hx ↦ False.elim (hne ⟨x, hx⟩)⟩

/-- Every `(p, C)`-smooth function is `(p, C)`-smooth when `C ≤ C'`. -/
theorem IsPSmooth.mono_const {d : ℕ} {p C C' : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : IsPSmooth p C m) (hCC' : C ≤ C') : IsPSmooth p C' m :=
  ⟨hm.1, fun idx x z ↦ (hm.2 idx x z).trans
    (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg (norm_nonneg _) _))⟩

end PSmooth

/-! ### Weight Vector Indexing, Feedforward Networks, and `NeuralNetwork.ANN` Bridge -/

section NeuralNetDefs

/-- Index set for all scalar weights and biases of a depth-`L`, width-`r` neural network with input
dimension `d` and scalar output without output bias (`(se2eq1)`–`(se2eq3)`). -/
inductive WeightIdx (d L r : ℕ) : Type
  | inputW (i : Fin r) (j : Fin d)
  | inputB (i : Fin r)
  | hiddenW (l : Fin (L - 1)) (i k : Fin r)
  | hiddenB (l : Fin (L - 1)) (i : Fin r)
  | outputW (k : Fin r)
  deriving DecidableEq

/-- Equivalence between `WeightIdx d L r` and a concrete sum of products for `Fintype`. -/
def weightIdxEquiv (d L r : ℕ) :
    WeightIdx d L r ≃
      ((Fin r × Fin d) ⊕ Fin r) ⊕ ((Fin (L - 1) × Fin r × Fin r) ⊕ (Fin (L - 1) × Fin r)) ⊕
        Fin r where
  toFun
    | .inputW i j => Sum.inl (Sum.inl (i, j))
    | .inputB i => Sum.inl (Sum.inr i)
    | .hiddenW l i k => Sum.inr (Sum.inl (Sum.inl (l, i, k)))
    | .hiddenB l i => Sum.inr (Sum.inl (Sum.inr (l, i)))
    | .outputW k => Sum.inr (Sum.inr k)
  invFun
    | Sum.inl (Sum.inl (i, j)) => .inputW i j
    | Sum.inl (Sum.inr i) => .inputB i
    | Sum.inr (Sum.inl (Sum.inl (l, i, k))) => .hiddenW l i k
    | Sum.inr (Sum.inl (Sum.inr (l, i))) => .hiddenB l i
    | Sum.inr (Sum.inr k) => .outputW k
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (⟨_, _⟩ | _) | (⟨_, _, _⟩ | ⟨_, _⟩) | _ <;> rfl

instance instFintypeWeightIdx (d L r : ℕ) : Fintype (WeightIdx d L r) :=
  Fintype.ofEquiv _ (weightIdxEquiv d L r).symm

/-- Weight vector carrier in Euclidean space `ℝ^{WeightIdx d L r}` so standard Euclidean norms and
gradients `∇` apply directly. -/
abbrev WeightVec (d L r : ℕ) : Type := EuclideanSpace ℝ (WeightIdx d L r)

/-- Recursive evaluation `f_{w,i}^{(l + 1)}(x)` (`0 ≤ l < L`) at hidden layer `l + 1` with
logistic squasher `Real.sigmoid`. -/
noncomputable def evalLayerNet {d L r : ℕ} (w : WeightVec d L r) :
    ℕ → Fin r → EuclideanSpace ℝ (Fin d) → ℝ
  | 0, i, x =>
    Real.sigmoid ((∑ j : Fin d, w (.inputW i j) * x j) + w (.inputB i))
  | l + 1, i, x =>
    if hl : l < L - 1 then
      Real.sigmoid
        ((∑ k : Fin r, w (.hiddenW ⟨l, hl⟩ i k) * evalLayerNet w l k x) + w (.hiddenB ⟨l, hl⟩ i))
    else 0

@[simp, grind =]
lemma evalLayerNet_zero {d L r : ℕ} (w : WeightVec d L r) (i : Fin r)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalLayerNet w 0 i x =
      Real.sigmoid ((∑ j : Fin d, w (.inputW i j) * x j) + w (.inputB i)) := rfl

lemma evalLayerNet_succ {d L r : ℕ} (w : WeightVec d L r) {l : ℕ} (hl : l < L - 1)
    (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) :
    evalLayerNet w (l + 1) i x =
      Real.sigmoid
        ((∑ k : Fin r, w (.hiddenW ⟨l, hl⟩ i k) * evalLayerNet w l k x) +
          w (.hiddenB ⟨l, hl⟩ i)) := by
  rw [evalLayerNet]
  simp only [hl, ↓reduceDIte]

/-- Hidden neuron activations lie strictly in `(0, 1)` for `l < L`. -/
theorem evalLayerNet_pos {d L r : ℕ} (w : WeightVec d L r) {l : ℕ} (hl : l < L)
    (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) : 0 < evalLayerNet w l i x := by
  cases l with
  | zero => exact Real.sigmoid_pos _
  | succ l' =>
    rw [evalLayerNet_succ w (by omega)]
    exact Real.sigmoid_pos _

/-- Hidden neuron activations lie strictly below `1` everywhere. -/
theorem evalLayerNet_lt_one {d L r : ℕ} (w : WeightVec d L r) (l : ℕ)
    (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) : evalLayerNet w l i x < 1 := by
  cases l with
  | zero => exact Real.sigmoid_lt_one _
  | succ l' =>
    rw [evalLayerNet]
    split_ifs
    · exact Real.sigmoid_lt_one _
    · exact zero_lt_one

lemma fintype_card_weightIdx (d L r : ℕ) :
    Fintype.card (WeightIdx d L r) = r * (d + 1) + (L - 1) * r * (r + 1) + r := by
  have h := Fintype.card_congr (weightIdxEquiv d L r)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  rw [h]
  ring

/-- Hidden neuron activations are nonnegative for all layers and inputs. -/
theorem evalLayerNet_nonneg {d L r : ℕ} (w : WeightVec d L r) (l : ℕ)
    (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ evalLayerNet w l i x := by
  cases l with
  | zero => exact (Real.sigmoid_pos _).le
  | succ l' =>
    rw [evalLayerNet]
    split_ifs
    · exact (Real.sigmoid_pos _).le
    · exact le_rfl

/-- Hidden neuron activations are at most `1` for all layers and inputs. -/
theorem evalLayerNet_le_one {d L r : ℕ} (w : WeightVec d L r) (l : ℕ)
    (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) : evalLayerNet w l i x ≤ 1 :=
  (evalLayerNet_lt_one w l i x).le

/-- Boundedness `|evalLayerNet w l i x| ≤ 1` for all layers and inputs. -/
theorem abs_evalLayerNet_le_one {d L r : ℕ} (w : WeightVec d L r) (l : ℕ)
    (i : Fin r) (x : EuclideanSpace ℝ (Fin d)) : |evalLayerNet w l i x| ≤ 1 := by
  rw [abs_of_nonneg (evalLayerNet_nonneg w l i x)]
  exact evalLayerNet_le_one w l i x

/-- Scalar network realization `f_w(x) = ∑ k, w_{1,k}^{(L)} f_{w,k}^{(L)}(x)` (`(se2eq1)`). -/
noncomputable def evalNet {d L r : ℕ} (w : WeightVec d L r)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if L = 0 then 0 else ∑ k : Fin r, w (.outputW k) * evalLayerNet w (L - 1) k x

lemma evalNet_def {d L r : ℕ} (w : WeightVec d L r) (x : EuclideanSpace ℝ (Fin d)) :
    evalNet w x = if L = 0 then 0 else ∑ k : Fin r, w (.outputW k) * evalLayerNet w (L - 1) k x :=
  rfl

@[simp, grind =]
lemma evalNet_eq_sum {d L r : ℕ} (hL : 1 ≤ L) (w : WeightVec d L r)
    (x : EuclideanSpace ℝ (Fin d)) :
    evalNet w x = ∑ k : Fin r, w (.outputW k) * evalLayerNet w (L - 1) k x := by
  have hne : L ≠ 0 := by omega
  rw [evalNet_def]
  simp only [hne, ↓reduceIte]

theorem abs_evalNet_le {d L r : ℕ} (w : WeightVec d L r) (x : EuclideanSpace ℝ (Fin d)) :
    |evalNet w x| ≤ ∑ k : Fin r, |w (.outputW k)| := by
  by_cases hL : L = 0
  · simp only [evalNet_def, hL, ↓reduceIte, abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · rw [evalNet_eq_sum (Nat.pos_of_ne_zero hL)]
    calc |∑ k : Fin r, w (.outputW k) * evalLayerNet w (L - 1) k x|
        ≤ ∑ k : Fin r, |w (.outputW k) * evalLayerNet w (L - 1) k x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin r, |w (.outputW k)| * 1 := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_evalLayerNet_le_one w (L - 1) k x) (abs_nonneg _)
      _ = ∑ k : Fin r, |w (.outputW k)| := by simp

/-- Helper tail chain from hidden layer `m + 1` to output for building `toANN`. -/
def toANNChainTail {d L r : ℕ} (w : WeightVec d L r) :
    (m : ℕ) → m < L → NeuralNetwork.ANNChain r 1
  | 0, _ =>
    NeuralNetwork.ANNChain.single
      ⟨Matrix.of fun _ k ↦ w (.outputW k), 0⟩
  | m + 1, hm =>
    let idx : Fin (L - 1) := ⟨L - 1 - (m + 1), by omega⟩
    NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun i k ↦ w (.hiddenW idx i k), fun i ↦ w (.hiddenB idx i)⟩
      (toANNChainTail w m (by omega))

/-- Canonical `NeuralNetwork.ANN` representation of `w : WeightVec d L r` (`1 ≤ L`). -/
def toANN {d L r : ℕ} (hL : 1 ≤ L) (w : WeightVec d L r) : NeuralNetwork.ANN where
  inDim := d
  outDim := 1
  chain :=
    NeuralNetwork.ANNChain.cons
      ⟨Matrix.of fun i j ↦ w (.inputW i j), fun i ↦ w (.inputB i)⟩
      (toANNChainTail w (L - 1) (by omega))

@[simp, grind =]
lemma inDim_toANN {d L r : ℕ} (hL : 1 ≤ L) (w : WeightVec d L r) :
    (toANN hL w).inDim = d := rfl

@[simp, grind =]
lemma outDim_toANN {d L r : ℕ} (hL : 1 ≤ L) (w : WeightVec d L r) :
    (toANN hL w).outDim = 1 := rfl

private lemma length_toANNChainTail {d L r : ℕ} (w : WeightVec d L r) :
    ∀ (m : ℕ) (hm : m < L), (toANNChainTail w m hm).length = m + 1
  | 0, _ => rfl
  | m + 1, hm => by
    rw [toANNChainTail, NeuralNetwork.ANNChain.length_cons, length_toANNChainTail w m (by omega)]

@[simp, grind =]
lemma length_toANN {d L r : ℕ} (hL : 1 ≤ L) (w : WeightVec d L r) :
    (toANN hL w).length = L + 1 := by
  rw [toANN, NeuralNetwork.ANN.length_mk, NeuralNetwork.ANNChain.length_cons,
    length_toANNChainTail]
  omega

private lemma realize_toANNChainTail {d L r : ℕ} (w : WeightVec d L r)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ (m : ℕ) (hm : m < L),
      (toANNChainTail w m hm).realize Real.sigmoid (fun i ↦ evalLayerNet w (L - 1 - m) i x) 0 =
        ∑ k : Fin r, w (.outputW k) * evalLayerNet w (L - 1) k x
  | 0, _ => by
    simp [toANNChainTail, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct]
  | m + 1, hm => by
    rw [toANNChainTail, NeuralNetwork.ANNChain.realize_cons]
    have hnext :
        NeuralNetwork.multidimAct Real.sigmoid
          ((⟨Matrix.of fun i k ↦ w (.hiddenW ⟨L - 1 - (m + 1), by omega⟩ i k),
            fun i ↦ w (.hiddenB ⟨L - 1 - (m + 1), by omega⟩ i)⟩ :
            NeuralNetwork.AffineLayer r r).eval (fun i ↦ evalLayerNet w (L - 1 - (m + 1)) i x)) =
          fun i ↦ evalLayerNet w (L - 1 - m) i x := by
      ext i
      have hsub : L - 1 - (m + 1) + 1 = L - 1 - m := by omega
      rw [NeuralNetwork.multidimAct_apply, NeuralNetwork.AffineLayer.eval_apply, ← hsub,
        evalLayerNet_succ w (by omega)]
      simp [Matrix.mulVec, dotProduct]
    rw [hnext]
    exact realize_toANNChainTail w x m (by omega)

/-- Exact equivalence between `NeuralNetwork.ANN.realizeEuclidScalar` on `toANN` and `evalNet`. -/
@[grind =]
theorem realizeEuclidScalar_toANN {d L r : ℕ} (hL : 1 ≤ L) (w : WeightVec d L r)
    (x : EuclideanSpace ℝ (Fin d)) :
    (toANN hL w).realizeEuclidScalar Real.sigmoid (inDim_toANN hL w) (outDim_toANN hL w) x =
      evalNet w x := by
  rw [NeuralNetwork.ANN.realizeEuclidScalar_apply, NeuralNetwork.ANN.realizeAt_apply]
  dsimp only [toANN]
  rw [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons, evalNet_eq_sum hL]
  have h0 :
      NeuralNetwork.multidimAct Real.sigmoid
        ((⟨Matrix.of fun i j ↦ w (.inputW i j), fun i ↦ w (.inputB i)⟩ :
          NeuralNetwork.AffineLayer d r).eval
          (NeuralNetwork.castVec (inDim_toANN hL w) x.ofLp)) =
        fun i ↦ evalLayerNet w 0 i x := by
    ext i
    simp [NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct, add_comm]
  have hLsub : L - 1 - (L - 1) = 0 := Nat.sub_self _
  have hfun : (fun i ↦ evalLayerNet w 0 i x) = fun i ↦ evalLayerNet w (L - 1 - (L - 1)) i x := by
    simp only [hLsub]
  rw [h0, hfun]
  refine Eq.trans ?_ (realize_toANNChainTail w x (L - 1) (by omega))
  exact congrArg _ (Fin.ext rfl)

private lemma contDiff_weightCoord {d L r : ℕ} (e : WeightIdx d L r) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : WeightVec d L r × EuclideanSpace ℝ (Fin d) ↦ p.1 e) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) e).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : WeightIdx d L r ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (WeightVec d L r) (EuclideanSpace ℝ (Fin d))))).contDiff

private lemma contDiff_spaceCoord {d L r : ℕ} (j : Fin d) :
    ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun p : WeightVec d L r × EuclideanSpace ℝ (Fin d) ↦ p.2 j) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ (WeightVec d L r) (EuclideanSpace ℝ (Fin d))))).contDiff

/-- Smoothness of `evalLayerNet w l i x` jointly in `(w, x)`. -/
theorem contDiff_evalLayerNet {d L r : ℕ} (l : ℕ) (i : Fin r) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : WeightVec d L r × EuclideanSpace ℝ (Fin d) ↦
      evalLayerNet p.1 l i p.2) := by
  induction l generalizing i with
  | zero =>
    simp_rw [evalLayerNet_zero]
    refine NeuralNetwork.contDiff_sigmoid'.comp ?_
    exact (ContDiff.sum fun j _ ↦
      (contDiff_weightCoord (.inputW i j)).mul (contDiff_spaceCoord j)).add
      (contDiff_weightCoord (.inputB i))
  | succ l' ih =>
    by_cases hl : l' < L - 1
    · simp_rw [evalLayerNet_succ _ hl]
      refine NeuralNetwork.contDiff_sigmoid'.comp ?_
      exact (ContDiff.sum fun k _ ↦
        (contDiff_weightCoord (.hiddenW ⟨l', hl⟩ i k)).mul (ih k)).add
        (contDiff_weightCoord (.hiddenB ⟨l', hl⟩ i))
    · have heq : (fun p : WeightVec d L r × EuclideanSpace ℝ (Fin d) ↦
          evalLayerNet p.1 (l' + 1) i p.2) = fun _ ↦ 0 := by
        ext p
        rw [evalLayerNet]
        simp only [hl, ↓reduceDIte]
      rw [heq]
      exact contDiff_const

/-- Joint `C^∞` smoothness of `evalNet` in `(w, x)`. -/
theorem contDiff_evalNet {d L r : ℕ} :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun p : WeightVec d L r × EuclideanSpace ℝ (Fin d) ↦
      evalNet p.1 p.2) := by
  by_cases hL : L = 0
  · have heq : (fun p : WeightVec d L r × EuclideanSpace ℝ (Fin d) ↦ evalNet p.1 p.2) =
        fun _ ↦ 0 := by
      ext p; simp [evalNet_def, hL]
    rw [heq]
    exact contDiff_const
  · have h1 : 1 ≤ L := Nat.pos_of_ne_zero hL
    have heq : (fun p : WeightVec d L r × EuclideanSpace ℝ (Fin d) ↦ evalNet p.1 p.2) =
        fun p ↦ ∑ k : Fin r, p.1 (.outputW k) * evalLayerNet p.1 (L - 1) k p.2 := by
      ext p; exact evalNet_eq_sum h1 p.1 p.2
    rw [heq]
    exact ContDiff.sum fun k _ ↦
      (contDiff_weightCoord (.outputW k)).mul (contDiff_evalLayerNet (L - 1) k)

/-- For fixed `w`, `x ↦ evalNet w x` is `C^∞` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_evalNet_x {d L r : ℕ} (w : WeightVec d L r) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ evalNet w x) :=
  (contDiff_evalNet (d := d) (L := L) (r := r)).comp
    (contDiff_const.prodMk contDiff_id)

/-- For fixed `x`, `w ↦ evalNet w x` is `C^∞` on `WeightVec d L r`. -/
theorem contDiff_evalNet_w {d L r : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun w : WeightVec d L r ↦ evalNet w x) :=
  (contDiff_evalNet (d := d) (L := L) (r := r)).comp
    (contDiff_id.prodMk contDiff_const)

end NeuralNetDefs

/-! ### Pruning Masks, Orthogonal Projection, Risk, and Algorithm 2 -/

section PruningAndAlgorithm

/-- Sparse pruning mask `active l i` of allowed incoming neuron indices from layer `l` into neuron
`i` of layer `l + 1` (`1 ≤ l + 1 ≤ L - 1`), each of cardinality at most `r`. -/
abbrev PruneMask (L r_n : ℕ) : Type := Fin (L - 1) → Fin r_n → Finset (Fin r_n)

/-- Degree bound `(le6eq*)`: each hidden neuron receives connections from at most `r` neurons of
the previous hidden layer. -/
def IsActiveBoundedBy {L r_n : ℕ} (mask : PruneMask L r_n) (r : ℕ) : Prop :=
  ∀ (l : Fin (L - 1)) (i : Fin r_n), (mask l i).card ≤ r

lemma isActiveBoundedBy_def {L r_n : ℕ} (mask : PruneMask L r_n) (r : ℕ) :
    IsActiveBoundedBy mask r = ∀ (l : Fin (L - 1)) (i : Fin r_n), (mask l i).card ≤ r := rfl

/-- Exact `r`-pruning predicate from Section 2: each hidden neuron in layers `2..L` keeps
exactly `r` active incoming neurons from the previous layer. -/
def IsExactPruned {L r_n : ℕ} (mask : PruneMask L r_n) (r : ℕ) : Prop :=
  ∀ (l : Fin (L - 1)) (i : Fin r_n), (mask l i).card = r

lemma isExactPruned_def {L r_n : ℕ} (mask : PruneMask L r_n) (r : ℕ) :
    IsExactPruned mask r = ∀ (l : Fin (L - 1)) (i : Fin r_n), (mask l i).card = r := rfl

lemma IsExactPruned.isActiveBoundedBy {L r_n r : ℕ} {mask : PruneMask L r_n}
    (h : IsExactPruned mask r) : IsActiveBoundedBy mask r := fun l i ↦ (h l i).le

/-- Membership predicate for active indices in `WeightIdx d L r_n` under a pruning mask `mask`. -/
def isActiveIdx {d L r_n : ℕ} (mask : PruneMask L r_n) : WeightIdx d L r_n → Bool
  | .inputW _ _ => true
  | .inputB _ => true
  | .hiddenW l i k => decide (k ∈ mask l i)
  | .hiddenB _ _ => true
  | .outputW _ => true

@[simp]
lemma isActiveIdx_inputW {d L r_n : ℕ} (mask : PruneMask L r_n) (i : Fin r_n) (j : Fin d) :
    isActiveIdx mask (.inputW i j) = true := rfl

@[simp]
lemma isActiveIdx_inputB (d : ℕ) {L r_n : ℕ} (mask : PruneMask L r_n) (i : Fin r_n) :
    isActiveIdx (d := d) mask (.inputB i) = true := rfl

@[simp]
lemma isActiveIdx_hiddenW (d : ℕ) {L r_n : ℕ} (mask : PruneMask L r_n) (l : Fin (L - 1))
    (i k : Fin r_n) :
    isActiveIdx (d := d) mask (.hiddenW l i k) = decide (k ∈ mask l i) := rfl

@[simp]
lemma isActiveIdx_hiddenB (d : ℕ) {L r_n : ℕ} (mask : PruneMask L r_n) (l : Fin (L - 1))
    (i : Fin r_n) : isActiveIdx (d := d) mask (.hiddenB l i) = true := rfl

@[simp]
lemma isActiveIdx_outputW (d : ℕ) {L r_n : ℕ} (mask : PruneMask L r_n) (k : Fin r_n) :
    isActiveIdx (d := d) mask (.outputW k) = true := rfl

/-- Orthogonal projection onto unpruned weights: zeros out pruned hidden edges while leaving
input, bias, output, and active hidden weights untouched. -/
noncomputable def pruneProj {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n) :
    WeightVec d L r_n :=
  WithLp.toLp 2 fun e ↦ if isActiveIdx mask e then w e else 0

lemma pruneProj_def {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n) :
    pruneProj mask w = WithLp.toLp 2 fun e ↦ if isActiveIdx mask e then w e else 0 := rfl

@[simp, grind =]
lemma pruneProj_apply {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n)
    (e : WeightIdx d L r_n) :
    pruneProj mask w e = if isActiveIdx mask e then w e else 0 := rfl

lemma pruneProj_idempotent {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n) :
    pruneProj mask (pruneProj mask w) = pruneProj mask w := by
  ext e
  simp only [pruneProj_apply]
  split_ifs <;> rfl

/-- Bounded linear map version of `pruneProj mask`, showing smoothness and self-adjointness. -/
noncomputable def pruneProjCLM {d L r_n : ℕ} (mask : PruneMask L r_n) :
    WeightVec d L r_n →L[ℝ] WeightVec d L r_n :=
  { toFun := pruneProj mask
    map_add' := fun u v ↦ by
      ext e
      simp only [PiLp.add_apply, pruneProj_apply]
      split_ifs <;> ring
    map_smul' := fun c u ↦ by
      ext e
      simp only [PiLp.smul_apply, smul_eq_mul, pruneProj_apply, RingHom.id_apply]
      split_ifs <;> simp
    cont := by
      refine (PiLp.continuous_toLp 2 (fun _ : WeightIdx d L r_n ↦ ℝ)).comp
        (continuous_pi fun e ↦ ?_)
      by_cases ha : isActiveIdx mask e
      · simp only [ha, ↓reduceIte]
        exact (continuous_apply e).comp (PiLp.continuous_ofLp 2 _)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte]
        exact continuous_const }

@[simp]
lemma pruneProjCLM_apply {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n) :
    pruneProjCLM mask w = pruneProj mask w := rfl

lemma inner_pruneProj_left {d L r_n : ℕ} (mask : PruneMask L r_n)
    (u v : WeightVec d L r_n) : ⟪pruneProj mask u, v⟫_ℝ = ⟪u, pruneProj mask v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pruneProj_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> ring

lemma norm_pruneProj_le {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n) :
    ‖pruneProj mask w‖ ≤ ‖w‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun e _ ↦ ?_)
  simp only [Real.norm_eq_abs, pruneProj_apply]
  split_ifs
  · exact le_rfl
  · rw [abs_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Predicate asserting weight vector `w` respects pruning mask `mask` (pruned weights are `0`). -/
def RespectsMask {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n) : Prop :=
  pruneProj mask w = w

lemma respectsMask_def {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n) :
    RespectsMask mask w = (pruneProj mask w = w) := rfl

lemma pruneProj_eq_self {d L r_n : ℕ} {mask : PruneMask L r_n} {w : WeightVec d L r_n}
    (h : RespectsMask mask w) : pruneProj mask w = w := h

@[simp, grind =]
lemma respectsMask_iff {d L r_n : ℕ} (mask : PruneMask L r_n) (w : WeightVec d L r_n) :
    RespectsMask mask w ↔ ∀ l i k, k ∉ mask l i → w (.hiddenW l i k) = 0 := by
  constructor
  · intro h l i k hk
    have heq := congrArg (fun v : WeightVec d L r_n ↦ v (.hiddenW l i k)) h
    simpa [pruneProj, isActiveIdx, hk] using heq.symm
  · intro h
    ext e
    cases e with
    | inputW _ _ | inputB _ | hiddenB _ _ | outputW _ => simp [pruneProj, isActiveIdx]
    | hiddenW l i k =>
      simp only [pruneProj_apply, isActiveIdx, decide_eq_true_eq]
      split_ifs with hm
      · rfl
      · exact (h l i k hm).symm

/-- Empirical `L²` risk `F_n(w) = (1 / n) ∑_{i=1}^n (f_w(X_i) - Y_i)²` (`(se2eq7)`). -/
noncomputable def empiricalRisk {d L r_n n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (w : WeightVec d L r_n) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (evalNet w (X i) - Y i) ^ 2

lemma empiricalRisk_def {d L r_n n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (w : WeightVec d L r_n) :
    empiricalRisk X Y w = (n : ℝ)⁻¹ * ∑ i : Fin n, (evalNet w (X i) - Y i) ^ 2 := rfl

lemma empiricalRisk_nonneg {d L r_n n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (w : WeightVec d L r_n) : 0 ≤ empiricalRisk X Y w := by
  rw [empiricalRisk_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Smoothness `C^∞` of `empiricalRisk X Y` on `WeightVec d L r_n`. -/
theorem contDiff_empiricalRisk {d L r_n n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (empiricalRisk (L := L) (r_n := r_n) X Y) := by
  unfold empiricalRisk
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  exact ((contDiff_evalNet_w (L := L) (r := r_n) (X i)).sub contDiff_const).pow 2

/-- Pruned empirical `L²` risk restricting `w` to active connections via `pruneProj mask`. -/
noncomputable def prunedEmpiricalRisk {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) : ℝ :=
  empiricalRisk X Y (pruneProj mask w)

lemma prunedEmpiricalRisk_def {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) :
    prunedEmpiricalRisk mask X Y w = empiricalRisk X Y (pruneProj mask w) := rfl

lemma prunedEmpiricalRisk_nonneg {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) :
    0 ≤ prunedEmpiricalRisk mask X Y w :=
  empiricalRisk_nonneg X Y (pruneProj mask w)

lemma prunedEmpiricalRisk_eq_of_respectsMask {d L r_n n : ℕ} {mask : PruneMask L r_n}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ} {w : WeightVec d L r_n}
    (h : RespectsMask mask w) :
    prunedEmpiricalRisk mask X Y w = empiricalRisk X Y w := by
  rw [prunedEmpiricalRisk_def, pruneProj_eq_self h]

/-- Smoothness `C^∞` of `prunedEmpiricalRisk mask X Y`. -/
theorem contDiff_prunedEmpiricalRisk {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (prunedEmpiricalRisk mask X Y) :=
  (contDiff_empiricalRisk X Y).comp (pruneProjCLM mask).contDiff

lemma hasGradientAt_prunedEmpiricalRisk {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) :
    HasGradientAt (prunedEmpiricalRisk mask X Y)
      (pruneProj mask (gradient (empiricalRisk X Y) (pruneProj mask w))) w := by
  have hdiff : DifferentiableAt ℝ (empiricalRisk (L := L) (r_n := r_n) X Y) (pruneProj mask w) :=
    (contDiff_empiricalRisk X Y).differentiable (by simp) _
  rw [hasGradientAt_iff_hasFDerivAt]
  have hg := hdiff.hasGradientAt.hasFDerivAt.comp w (pruneProjCLM mask).hasFDerivAt
  have hfun : prunedEmpiricalRisk mask X Y = empiricalRisk X Y ∘ pruneProj mask := rfl
  have hderivEq :
      InnerProductSpace.toDual ℝ (WeightVec d L r_n)
          (pruneProj mask (gradient (empiricalRisk X Y) (pruneProj mask w))) =
        (InnerProductSpace.toDual ℝ (WeightVec d L r_n)
          (gradient (empiricalRisk X Y) (pruneProj mask w))).comp
          (pruneProjCLM mask) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      pruneProjCLM_apply]
    exact inner_pruneProj_left mask _ v
  rw [hfun, hderivEq]
  exact hg

lemma gradient_prunedEmpiricalRisk_eq {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) :
    gradient (prunedEmpiricalRisk mask X Y) w =
      pruneProj mask (gradient (empiricalRisk X Y) (pruneProj mask w)) :=
  (hasGradientAt_prunedEmpiricalRisk mask X Y w).gradient

/-- Gradient of `prunedEmpiricalRisk` respects the pruning mask `mask`. -/
theorem gradient_prunedEmpiricalRisk_respectsMask {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) :
    RespectsMask mask (gradient (prunedEmpiricalRisk mask X Y) w) := by
  rw [gradient_prunedEmpiricalRisk_eq]
  exact pruneProj_idempotent mask _

/-- Minimum Armijo threshold `λ_min = ((log n)^{2L+3} * r_n^{3/2})⁻¹` from Algorithm 2 (`alg2`). -/
noncomputable def lambdaMin (L r_n n : ℕ) : ℝ :=
  ((Real.log (n : ℝ)) ^ (2 * L + 3) * ((r_n : ℝ) * Real.sqrt (r_n : ℝ)))⁻¹

lemma lambdaMin_def (L r_n n : ℕ) :
    lambdaMin L r_n n = ((Real.log (n : ℝ)) ^ (2 * L + 3) * ((r_n : ℝ) * Real.sqrt (r_n : ℝ)))⁻¹ :=
  rfl

theorem lambdaMin_pos {L r_n n : ℕ} (hr : 1 ≤ r_n) (hn : 2 ≤ n) : 0 < lambdaMin L r_n n := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hrpos : (0 : ℝ) < r_n := by exact_mod_cast hr
  rw [lambdaMin_def]
  positivity

/-- Armijo sufficient-decrease test `(inteq2)` along the negative gradient direction at `w`. -/
def armijoAccept {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : WeightVec d L r_n) (lam : ℝ) : Prop :=
  let g := gradient (prunedEmpiricalRisk mask X Y) w
  prunedEmpiricalRisk mask X Y (w - lam • g) ≤
    prunedEmpiricalRisk mask X Y w - (lam / 2) * ‖g‖ ^ 2

lemma armijoAccept_def {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : WeightVec d L r_n) (lam : ℝ) :
    armijoAccept mask X Y w lam =
      (prunedEmpiricalRisk mask X Y (w - lam • gradient (prunedEmpiricalRisk mask X Y) w) ≤
        prunedEmpiricalRisk mask X Y w -
          (lam / 2) * ‖gradient (prunedEmpiricalRisk mask X Y) w‖ ^ 2) :=
  rfl

/-- Bridge between `armijoAccept` and `Optimization.SatisfiesArmijo` from
`PaperLib.Optimization.FirstOrder.WolfeLineSearch`. -/
theorem armijoAccept_iff_satisfiesArmijo {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : WeightVec d L r_n) {lam : ℝ} (hlam : 0 < lam) :
    armijoAccept mask X Y w lam ↔
      Optimization.SatisfiesArmijo
        (fun t : ℝ ↦
          prunedEmpiricalRisk mask X Y (w - t • gradient (prunedEmpiricalRisk mask X Y) w))
        (1 / 2) lam := by
  let g := gradient (prunedEmpiricalRisk mask X Y) w
  have hF : HasGradientAt (prunedEmpiricalRisk mask X Y) g w :=
    ((contDiff_prunedEmpiricalRisk mask X Y).differentiable (by simp) w).hasGradientAt
  have hF0 : HasFDerivAt (prunedEmpiricalRisk mask X Y)
      (InnerProductSpace.toDual ℝ (WeightVec d L r_n) g) (w - (0 : ℝ) • g) := by
    simpa [zero_smul, sub_zero] using hF.hasFDerivAt
  have hlineF : HasFDerivAt (fun t : ℝ ↦ w - t • g)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (-g)) 0 := by
    have h1 : HasFDerivAt (fun t : ℝ ↦ w + t • (-g))
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (-g)) 0 := by
      simpa using ((hasFDerivAt_id (0 : ℝ)).smul_const (-g)).const_add w
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [sub_eq_add_neg, smul_neg])
  have hcompF := (hF0.comp (0 : ℝ) hlineF).hasDerivAt
  have hderivVal :
      InnerProductSpace.toDual ℝ (WeightVec d L r_n) g
          (((ContinuousLinearMap.id ℝ ℝ).smulRight (-g)) 1) = -‖g‖ ^ 2 := by
    simp [InnerProductSpace.toDual_apply_apply, inner_neg_right]
  have hderiv : deriv
      (fun t : ℝ ↦ prunedEmpiricalRisk mask X Y
        (w - t • gradient (prunedEmpiricalRisk mask X Y) w)) 0 = -‖g‖ ^ 2 := by
    have hd := hcompF.deriv
    rw [ContinuousLinearMap.comp_apply, hderivVal] at hd
    exact hd
  rw [Optimization.satisfiesArmijo_iff, armijoAccept]
  rw [hderiv, zero_smul, sub_zero]
  constructor
  · intro h
    refine ⟨hlam, ?_⟩
    linarith
  · intro h
    linarith [h.2]

/-- Dyadic halving step size `(n * 2^k)⁻¹` tried at inner-loop depth `k : ℕ` (with `k = 0` giving
`1 / n` on the first repeat-until halving from `2 / n`). -/
noncomputable def dyadicStep (n k : ℕ) : ℝ := ((n : ℝ) * (2 : ℝ) ^ k)⁻¹

lemma dyadicStep_def (n k : ℕ) : dyadicStep n k = ((n : ℝ) * (2 : ℝ) ^ k)⁻¹ := rfl

/-- Inner repeat-until Armijo backtracking loop of Algorithm 2: finds the smallest `k : ℕ` such
that `dyadicStep n k` satisfies `armijoAccept` or drops to `≤ lambdaMin L r_n n`. -/
noncomputable def innerBacktrack {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) : ℝ :=
  @dite _
    (∃ k : ℕ, armijoAccept mask X Y w (dyadicStep n k) ∨ dyadicStep n k ≤ lambdaMin L r_n n)
    (Classical.propDecidable _)
    (fun h ↦ dyadicStep n (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h))
    (fun _ ↦ 0)

lemma innerBacktrack_def {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w : WeightVec d L r_n) :
    innerBacktrack mask X Y w =
      @dite _
        (∃ k : ℕ, armijoAccept mask X Y w (dyadicStep n k) ∨ dyadicStep n k ≤ lambdaMin L r_n n)
        (Classical.propDecidable _)
        (fun h ↦ dyadicStep n (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h))
        (fun _ ↦ 0) := rfl

theorem innerBacktrack_pos_and_le {d L r_n n : ℕ} (hr : 1 ≤ r_n) (hn : 2 ≤ n)
    (mask : PruneMask L r_n) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : WeightVec d L r_n) :
    let lam := innerBacktrack mask X Y w
    0 < lam ∧ lam ≤ (n : ℝ)⁻¹ ∧
      (armijoAccept mask X Y w lam ∨ lam ≤ lambdaMin L r_n n) ∧
      min ((n : ℝ)⁻¹) (lambdaMin L r_n n / 2) ≤ lam := by
  have hmin : 0 < lambdaMin L r_n n := lambdaMin_pos hr hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hex : ∃ k : ℕ,
      armijoAccept mask X Y w (dyadicStep n k) ∨ dyadicStep n k ≤ lambdaMin L r_n n := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((n : ℝ) * lambdaMin L r_n n)⁻¹ one_lt_two
    refine ⟨k, Or.inr ?_⟩
    have hpow : (0 : ℝ) < (n : ℝ) * (2 : ℝ) ^ k := by positivity
    rw [dyadicStep, inv_le_comm₀ hpow hmin]
    have heq : (lambdaMin L r_n n)⁻¹ = (n : ℝ) * ((n : ℝ) * lambdaMin L r_n n)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    rw [heq]
    exact (mul_lt_mul_of_pos_left hk hn_pos).le
  rw [innerBacktrack]
  simp only [hex, ↓reduceDIte]
  set k := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
  have hspec := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
  have hpos_k : 0 < dyadicStep n k := by rw [dyadicStep]; positivity
  have hle_n : dyadicStep n k ≤ (n : ℝ)⁻¹ := by
    rw [dyadicStep, inv_le_inv₀ (by positivity) hn_pos]
    exact le_mul_of_one_le_right hn_pos.le (one_le_pow₀ one_le_two)
  refine ⟨hpos_k, hle_n, hspec, ?_⟩
  cases hk_case : k with
  | zero =>
    have h0 : dyadicStep n 0 = (n : ℝ)⁻¹ := by simp [dyadicStep]
    rw [h0]
    exact min_le_left _ _
  | succ k' =>
    have hprev := @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex k'
      (by change k' < k; rw [hk_case]; exact Nat.lt_succ_self k')
    push Not at hprev
    have hgt : lambdaMin L r_n n < dyadicStep n k' := hprev.2
    have hhalf : dyadicStep n k' / 2 = dyadicStep n (k' + 1) := by
      simp [dyadicStep, pow_succ]; ring
    rw [← hhalf]
    exact (min_le_right _ _).trans (by linarith)

theorem innerBacktrack_armijoAccept_of_forall {d L r_n n : ℕ} (hr : 1 ≤ r_n) (hn : 2 ≤ n)
    (mask : PruneMask L r_n) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w : WeightVec d L r_n)
    (hsmall : ∀ lam : ℝ, 0 < lam → lam ≤ lambdaMin L r_n n → armijoAccept mask X Y w lam) :
    armijoAccept mask X Y w (innerBacktrack mask X Y w) := by
  have h := innerBacktrack_pos_and_le hr hn mask X Y w
  rcases h.2.2.1 with hacc | hle
  · exact hacc
  · exact hsmall _ h.1 hle

/-- Joint state `(w^{(t)}, ∑_{s<t} λ_s, λ_t)` along Algorithm 2 (`se2eq8`, `alg2`). -/
noncomputable def gdIterate {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w0 : WeightVec d L r_n) :
    ℕ → WeightVec d L r_n
  | 0 => pruneProj mask w0
  | t + 1 =>
    let wt := gdIterate mask X Y w0 t
    let lam := innerBacktrack mask X Y wt
    wt - lam • gradient (prunedEmpiricalRisk mask X Y) wt

@[simp, grind =]
lemma gdIterate_zero {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w0 : WeightVec d L r_n) :
    gdIterate mask X Y w0 0 = pruneProj mask w0 := rfl

@[simp, grind =]
lemma gdIterate_succ {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w0 : WeightVec d L r_n) (t : ℕ) :
    gdIterate mask X Y w0 (t + 1) =
      gdIterate mask X Y w0 t -
        innerBacktrack mask X Y (gdIterate mask X Y w0 t) •
          gradient (prunedEmpiricalRisk mask X Y) (gdIterate mask X Y w0 t) := rfl

/-- Step size `λ_t` chosen by Algorithm 2 at step `t`. -/
noncomputable def alg2StepSize {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w0 : WeightVec d L r_n)
    (t : ℕ) : ℝ :=
  innerBacktrack mask X Y (gdIterate mask X Y w0 t)

lemma alg2StepSize_def {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w0 : WeightVec d L r_n) (t : ℕ) :
    alg2StepSize mask X Y w0 t = innerBacktrack mask X Y (gdIterate mask X Y w0 t) := rfl

/-- Every gradient descent iterate `gdIterate` keeps pruned hidden weights at zero. -/
theorem respectsMask_gdIterate {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w0 : WeightVec d L r_n)
    (t : ℕ) : RespectsMask mask (gdIterate mask X Y w0 t) := by
  induction t with
  | zero => exact pruneProj_idempotent mask w0
  | succ t ih =>
    rw [gdIterate]
    have hg := gradient_prunedEmpiricalRisk_respectsMask mask X Y (gdIterate mask X Y w0 t)
    rw [respectsMask_iff] at ih hg ⊢
    intro l i k hk
    simp [ih l i k hk, hg l i k hk]

/-- Stopping time `t_n ≥ 1` of Algorithm 2: smallest `t ≥ 1` with `1 ≤ ∑_{s<t} λ_s`. -/
noncomputable def alg2StopTime {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w0 : WeightVec d L r_n) : ℕ :=
  @dite _
    (∃ t : ℕ, 1 ≤ t ∧ 1 ≤ ∑ s ∈ Finset.range t, alg2StepSize mask X Y w0 s)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
    (fun _ ↦ 1)

lemma alg2StopTime_def {d L r_n n : ℕ} (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w0 : WeightVec d L r_n) :
    alg2StopTime mask X Y w0 =
      @dite _
        (∃ t : ℕ, 1 ≤ t ∧ 1 ≤ ∑ s ∈ Finset.range t, alg2StepSize mask X Y w0 s)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
        (fun _ ↦ 1) := rfl

theorem alg2StopTime_spec {d L r_n n : ℕ} (hr : 1 ≤ r_n) (hn : 2 ≤ n)
    (mask : PruneMask L r_n) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : WeightVec d L r_n) :
    let tn := alg2StopTime mask X Y w0
    1 ≤ tn ∧
      1 ≤ (∑ s ∈ Finset.range tn, alg2StepSize mask X Y w0 s) ∧
      (∑ s ∈ Finset.range tn, alg2StepSize mask X Y w0 s) ≤ 2 ∧
      ∀ s ∈ Finset.range tn,
        0 < alg2StepSize mask X Y w0 s ∧ alg2StepSize mask X Y w0 s ≤ (n : ℝ)⁻¹ := by
  set δ := min ((n : ℝ)⁻¹) (lambdaMin L r_n n / 2)
  have hδ : 0 < δ := lt_min (by positivity) (div_pos (lambdaMin_pos hr hn) two_pos)
  have hstep : ∀ s, δ ≤ alg2StepSize mask X Y w0 s ∧
      0 < alg2StepSize mask X Y w0 s ∧ alg2StepSize mask X Y w0 s ≤ (n : ℝ)⁻¹ := fun s ↦ by
    have h := innerBacktrack_pos_and_le hr hn mask X Y (gdIterate mask X Y w0 s)
    exact ⟨h.2.2.2, h.1, h.2.1⟩
  have hex : ∃ t : ℕ, 1 ≤ t ∧ 1 ≤ ∑ s ∈ Finset.range t, alg2StepSize mask X Y w0 s := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * δ := by
      have hmpos : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
      have hlt := (div_lt_iff₀ hmpos).mp hm
      push_cast
      linarith
    refine h1.trans ?_
    calc ((m + 1 : ℕ) : ℝ) * δ = ∑ _ ∈ Finset.range (m + 1), δ := by simp
      _ ≤ ∑ s ∈ Finset.range (m + 1), alg2StepSize mask X Y w0 s :=
        Finset.sum_le_sum fun s _ ↦ (hstep s).1
  rw [alg2StopTime]
  simp only [hex, ↓reduceDIte]
  set tn := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
  have htn := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex
  have hsum_le : ∑ s ∈ Finset.range tn, alg2StepSize mask X Y w0 s ≤ 2 := by
    rcases Nat.eq_or_lt_of_le htn.1 with h1 | hgt
    · rw [show tn = 1 from h1.symm, Finset.range_one, Finset.sum_singleton]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact (hstep 0).2.2.trans ((inv_le_one_of_one_le₀ hn1).trans one_le_two)
    · have hprev : ¬ (1 ≤ tn - 1 ∧ 1 ≤ ∑ s ∈ Finset.range (tn - 1), alg2StepSize mask X Y w0 s) :=
        @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex (tn - 1)
          (Nat.sub_lt htn.1 Nat.one_pos)
      have hlt_one : ∑ s ∈ Finset.range (tn - 1), alg2StepSize mask X Y w0 s < 1 := by
        by_contra! hge
        exact hprev ⟨by omega, hge⟩
      have hsplit : ∑ s ∈ Finset.range tn, alg2StepSize mask X Y w0 s =
          ∑ s ∈ Finset.range (tn - 1), alg2StepSize mask X Y w0 s +
            alg2StepSize mask X Y w0 (tn - 1) := by
        have htneq : tn = tn - 1 + 1 := by omega
        conv_lhs => rw [htneq, Finset.sum_range_succ]
      rw [hsplit]
      have hlast : alg2StepSize mask X Y w0 (tn - 1) ≤ 1 :=
        (hstep (tn - 1)).2.2.trans (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n)))
      linarith
  exact ⟨htn.1, htn.2, hsum_le, fun s _ ↦ (hstep s).2⟩

/-- Truncated GD regression estimate `m_n(x) = T_{β_n} f_{w^{(t_n)}}(x)` (`(se2eq10)`). -/
noncomputable def truncatedEstimate {d L r_n n : ℕ} (β : ℝ) (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w0 : WeightVec d L r_n)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  trunc β (evalNet (gdIterate mask X Y w0 (alg2StopTime mask X Y w0)) x)

lemma truncatedEstimate_def {d L r_n n : ℕ} (β : ℝ) (mask : PruneMask L r_n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ) (w0 : WeightVec d L r_n)
    (x : EuclideanSpace ℝ (Fin d)) :
    truncatedEstimate β mask X Y w0 x =
      trunc β (evalNet (gdIterate mask X Y w0 (alg2StopTime mask X Y w0)) x) := rfl

theorem abs_truncatedEstimate_le {d L r_n n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (mask : PruneMask L r_n) (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (w0 : WeightVec d L r_n) (x : EuclideanSpace ℝ (Fin d)) :
    |truncatedEstimate β mask X Y w0 x| ≤ β :=
  abs_trunc_le hβ _

end PruningAndAlgorithm

/-! ### Initialization Laws, Random Pruning, and Regression Hypotheses `(A1)`–`(A4)` -/

section ProbabilityAndDataAssumptions

/-- Zero output weight initialization `(w^{(0)})_{1,i}^{(L)} = 0` (`(se2eq4)`). -/
def IsZeroOutputInit {d L r_n : ℕ} (w0 : WeightVec d L r_n) : Prop :=
  ∀ i : Fin r_n, w0 (.outputW i) = 0

lemma isZeroOutputInit_def {d L r_n : ℕ} (w0 : WeightVec d L r_n) :
    IsZeroOutputInit w0 = ∀ i : Fin r_n, w0 (.outputW i) = 0 := rfl

/-- Deterministic range predicate for bounded initial weights `(w^{(0)})`: inner weights in
`[-B, B]` and input weights + biases in `[-A_n, A_n]` (`(se2eq5)`–`(se2eq6)` support). -/
def IsInInitSupport {d L r_n : ℕ} (A B : ℝ) (w0 : WeightVec d L r_n) : Prop :=
  IsZeroOutputInit w0 ∧
    (∀ i j, w0 (.inputW i j) ∈ Set.Icc (-A) A) ∧
    (∀ i, w0 (.inputB i) ∈ Set.Icc (-A) A) ∧
    (∀ l i k, w0 (.hiddenW l i k) ∈ Set.Icc (-B) B) ∧
    (∀ l i, w0 (.hiddenB l i) ∈ Set.Icc (-B) B)

lemma isInInitSupport_def {d L r_n : ℕ} (A B : ℝ) (w0 : WeightVec d L r_n) :
    IsInInitSupport A B w0 =
      (IsZeroOutputInit w0 ∧
        (∀ i j, w0 (.inputW i j) ∈ Set.Icc (-A) A) ∧
        (∀ i, w0 (.inputB i) ∈ Set.Icc (-A) A) ∧
        (∀ l i k, w0 (.hiddenW l i k) ∈ Set.Icc (-B) B) ∧
        (∀ l i, w0 (.hiddenB l i) ∈ Set.Icc (-B) B)) := rfl

/-- Continuous uniform law on `[-R, R]` via normalized Lebesgue measure. -/
noncomputable def uniformIccMeasure (R : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * R))⁻¹ • volume.restrict (Set.Icc (-R) R)

lemma uniformIccMeasure_def (R : ℝ) :
    uniformIccMeasure R = (ENNReal.ofReal (2 * R))⁻¹ • volume.restrict (Set.Icc (-R) R) := rfl

lemma uniformIccMeasure_apply_Icc {R : ℝ} (hR : 0 < R) {a b : ℝ}
    (ha : -R ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    (uniformIccMeasure R).real (Set.Icc a b) = (b - a) / (2 * R) := by
  rw [uniformIccMeasure, Measure.real_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb), Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  ring

lemma isProbabilityMeasure_uniformIccMeasure {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (uniformIccMeasure R) := by
  constructor
  rw [uniformIccMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
    show R - -R = 2 * R by ring, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

/-- Product uniform initialization law for `(w^{(0)})` on `WeightVec d L r_n`
(`(se2eq4)`–`(se2eq6)`): independent uniform `[-A, A]` input weights/biases, independent uniform
`[-B, B]` inner weights/biases, and `0` output weights. -/
def IsUniformWeightInit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d L r_n : ℕ} (A B : ℝ) (w0 : Ω → WeightVec d L r_n) : Prop :=
  Measurable w0 ∧
    (∀ᵐ ω ∂μ, IsInInitSupport A B (w0 ω)) ∧
    iIndepFun (fun e ω ↦ w0 ω e) μ ∧
    (∀ i j, μ.map (fun ω ↦ w0 ω (.inputW i j)) = uniformIccMeasure A) ∧
    (∀ i, μ.map (fun ω ↦ w0 ω (.inputB i)) = uniformIccMeasure A) ∧
    (∀ l i k, μ.map (fun ω ↦ w0 ω (.hiddenW l i k)) = uniformIccMeasure B) ∧
    (∀ l i, μ.map (fun ω ↦ w0 ω (.hiddenB l i)) = uniformIccMeasure B)

lemma isUniformWeightInit_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d L r_n : ℕ} (A B : ℝ) (w0 : Ω → WeightVec d L r_n) :
    IsUniformWeightInit μ A B w0 =
      (Measurable w0 ∧
        (∀ᵐ ω ∂μ, IsInInitSupport A B (w0 ω)) ∧
        iIndepFun (fun e ω ↦ w0 ω e) μ ∧
        (∀ i j, μ.map (fun ω ↦ w0 ω (.inputW i j)) = uniformIccMeasure A) ∧
        (∀ i, μ.map (fun ω ↦ w0 ω (.inputB i)) = uniformIccMeasure A) ∧
        (∀ l i k, μ.map (fun ω ↦ w0 ω (.hiddenW l i k)) = uniformIccMeasure B) ∧
        (∀ l i, μ.map (fun ω ↦ w0 ω (.hiddenB l i)) = uniformIccMeasure B)) := rfl

/-- Uniform `r`-subset law on `{S : Finset (Fin r_n) | S.card = r}` via counting measure. -/
noncomputable def uniformSubsetMeasure (r_n r : ℕ) : Measure (Finset (Fin r_n)) :=
  (Measure.count : Measure (Finset (Fin r_n)))[| {S : Finset (Fin r_n) | S.card = r}]

lemma uniformSubsetMeasure_def (r_n r : ℕ) :
    uniformSubsetMeasure r_n r =
      (Measure.count : Measure (Finset (Fin r_n)))[| {S : Finset (Fin r_n) | S.card = r}] :=
  rfl

private lemma count_subset_card_eq (r_n r : ℕ) :
    (Measure.count : Measure (Finset (Fin r_n))) {S : Finset (Fin r_n) | S.card = r} =
      (Nat.choose r_n r : ℝ≥0∞) := by
  have heq : {S : Finset (Fin r_n) | S.card = r} =
      ((Finset.powersetCard r (Finset.univ : Finset (Fin r_n)) : Finset (Finset (Fin r_n))) :
        Set (Finset (Fin r_n))) := by
    ext S
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
  rw [heq, Measure.count_apply_finset, Finset.card_powersetCard, Finset.card_fin]

lemma isProbabilityMeasure_uniformSubsetMeasure {r_n r : ℕ} (hr : r ≤ r_n) :
    IsProbabilityMeasure (uniformSubsetMeasure r_n r) := by
  rw [uniformSubsetMeasure_def]
  have hpos : (Measure.count : Measure (Finset (Fin r_n)))
      {S : Finset (Fin r_n) | S.card = r} ≠ 0 := by
    rw [count_subset_card_eq]
    exact_mod_cast (Nat.choose_pos hr).ne'
  exact ProbabilityTheory.cond_isProbabilityMeasure hpos

lemma uniformSubsetMeasure_real_singleton {r_n r : ℕ} {S : Finset (Fin r_n)}
    (hS : S.card = r) :
    (uniformSubsetMeasure r_n r).real {S} = (Nat.choose r_n r : ℝ)⁻¹ := by
  have heq : {T : Finset (Fin r_n) | T.card = r} =
      ((Finset.powersetCard r (Finset.univ : Finset (Fin r_n)) : Finset (Finset (Fin r_n))) :
        Set (Finset (Fin r_n))) := by
    ext T
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
  have hm : MeasurableSet ({T : Finset (Fin r_n) | T.card = r}) := by
    rw [heq]
    exact Finset.measurableSet _
  rw [uniformSubsetMeasure_def, Measure.real_def,
    ProbabilityTheory.cond_apply hm, count_subset_card_eq]
  have hinter : {T : Finset (Fin r_n) | T.card = r} ∩ {S} = {S} := by
    ext T
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hS, h⟩⟩
  rw [hinter, Measure.count_singleton, mul_one, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Independent uniform `r`-subset pruning law across `(l, i)` (`se2`), mutually independent of
`w0` and the sample. -/
def IsUniformPruneLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L r_n : ℕ} (r : ℕ) (mask : Ω → PruneMask L r_n) : Prop :=
  Measurable mask ∧
    (∀ᵐ ω ∂μ, IsExactPruned (mask ω) r) ∧
    iIndepFun (fun p : Fin (L - 1) × Fin r_n ↦ fun ω ↦ mask ω p.1 p.2) μ ∧
    ∀ l i, μ.map (fun ω ↦ mask ω l i) = uniformSubsetMeasure r_n r

lemma isUniformPruneLaw_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {L r_n : ℕ} (r : ℕ) (mask : Ω → PruneMask L r_n) :
    IsUniformPruneLaw μ r mask =
      (Measurable mask ∧
        (∀ᵐ ω ∂μ, IsExactPruned (mask ω) r) ∧
        iIndepFun (fun p : Fin (L - 1) × Fin r_n ↦ fun ω ↦ mask ω p.1 p.2) μ ∧
        ∀ l i, μ.map (fun ω ↦ mask ω l i) = uniformSubsetMeasure r_n r) := rfl

/-- Regression data setting capturing `(A1)`–`(A4)` together with independent initialization and
pruning on a probability space `(Ω, μ)`. Here `(X_0, Y_0)` denotes the generic test pair `(X, Y)`
with the same distribution as `(X_i, Y_i)` (`i ∈ Fin n`), and `m(x) = E{Y | X = x}`. -/
def IsRegressionSetting {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d L r_n n : ℕ} (p C c2 α A_n B : ℝ) (r : ℕ)
    (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ)
    (w0 : Ω → WeightVec d L r_n) (mask : Ω → PruneMask L r_n)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
    Measurable X0 ∧ Measurable Y0 ∧
    (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
    (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω))) ∧
    (μ.map X0 (closedCube d α) = 1) ∧
    Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ ∧
    IsPSmooth p C m ∧
    (∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω)) ∧
    IsUniformWeightInit μ A_n B w0 ∧
    IsUniformPruneLaw μ r mask ∧
    IndepFun w0 mask μ ∧
    IndepFun (fun ω ↦ (w0 ω, mask ω)) (fun ω i ↦ (X i ω, Y i ω)) μ

lemma isRegressionSetting_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d L r_n n : ℕ} (p C c2 α A_n B : ℝ) (r : ℕ)
    (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ)
    (w0 : Ω → WeightVec d L r_n) (mask : Ω → PruneMask L r_n)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m =
      (IsProbabilityMeasure μ ∧
        Measurable X0 ∧ Measurable Y0 ∧
        (∀ i, Measurable (X i)) ∧ (∀ i, Measurable (Y i)) ∧
        iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ ∧
        (∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω))) ∧
        (μ.map X0 (closedCube d α) = 1) ∧
        Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ ∧
        IsPSmooth p C m ∧
        (∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω)) ∧
        IsUniformWeightInit μ A_n B w0 ∧
        IsUniformPruneLaw μ r mask ∧
        IndepFun w0 mask μ ∧
        IndepFun (fun ω ↦ (w0 ω, mask ω)) (fun ω i ↦ (X i ω, Y i ω)) μ) := rfl

end ProbabilityAndDataAssumptions

/-! ### Lipschitz Manifolds and `δ`-Neighborhoods -/

section Manifolds

/-- Unit cube `[0, 1]^{d*}` and open unit cube `(0, 1)^{d*}` in `EuclideanSpace ℝ (Fin d*)`. -/
def unitCube (dStar : ℕ) : Set (EuclideanSpace ℝ (Fin dStar)) :=
  {x | ∀ i : Fin dStar, x i ∈ Set.Icc (0 : ℝ) 1}

lemma unitCube_def (dStar : ℕ) :
    unitCube dStar =
      {x : EuclideanSpace ℝ (Fin dStar) | ∀ i : Fin dStar, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

@[simp, grind =]
lemma mem_unitCube_iff {dStar : ℕ} {x : EuclideanSpace ℝ (Fin dStar)} :
    x ∈ unitCube dStar ↔ ∀ i : Fin dStar, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

/-- Open unit cube `(0, 1)^{d*}` in `EuclideanSpace ℝ (Fin d*)`. -/
def openUnitCube (dStar : ℕ) : Set (EuclideanSpace ℝ (Fin dStar)) :=
  {x | ∀ i : Fin dStar, x i ∈ Set.Ioo (0 : ℝ) 1}

lemma openUnitCube_def (dStar : ℕ) :
    openUnitCube dStar =
      {x : EuclideanSpace ℝ (Fin dStar) | ∀ i : Fin dStar, x i ∈ Set.Ioo (0 : ℝ) 1} := rfl

@[simp, grind =]
lemma mem_openUnitCube_iff {dStar : ℕ} {x : EuclideanSpace ℝ (Fin dStar)} :
    x ∈ openUnitCube dStar ↔ ∀ i : Fin dStar, x i ∈ Set.Ioo (0 : ℝ) 1 := Iff.rfl

lemma openUnitCube_subset_unitCube (dStar : ℕ) :
    openUnitCube dStar ⊆ unitCube dStar := fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

lemma biLipschitzOnWith_iff_se3de1 {dStar d : ℕ} {cLo cHi : ℝ} (hcLo : 0 < cLo)
    (hcHi : 0 ≤ cHi) (ψ : EuclideanSpace ℝ (Fin dStar) → EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin dStar))) :
    BiLipschitzOnWith cLo.toNNReal⁻¹ cHi.toNNReal ψ S ↔
      ∀ x₁ ∈ S, ∀ x₂ ∈ S,
        cLo * ‖x₁ - x₂‖ ≤ ‖ψ x₁ - ψ x₂‖ ∧ ‖ψ x₁ - ψ x₂‖ ≤ cHi * ‖x₁ - x₂‖ := by
  rw [biLipschitzOnWith_iff_dist]
  have h1 : ((cLo.toNNReal⁻¹ : ℝ≥0) : ℝ) = cLo⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_toNNReal cLo hcLo.le]
  have h2 : ((cHi.toNNReal : ℝ≥0) : ℝ) = cHi := Real.coe_toNNReal cHi hcHi
  simp only [dist_eq_norm, h1, h2]
  refine ⟨fun h x₁ hx₁ x₂ hx₂ ↦ ⟨?_, (h x₁ hx₁ x₂ hx₂).2⟩,
    fun h x₁ hx₁ x₂ hx₂ ↦ ⟨?_, (h x₁ hx₁ x₂ hx₂).2⟩⟩
  · have ha := (h x₁ hx₁ x₂ hx₂).1
    rwa [inv_mul_eq_div, le_div_iff₀ hcLo, mul_comm] at ha
  · have ha := (h x₁ hx₁ x₂ hx₂).1
    rwa [inv_mul_eq_div, le_div_iff₀ hcLo, mul_comm]

/-- Compact `d*`-dimensional Lipschitz manifold in `ℝ^d` (`(se3de1)`), bridged to
`BiLipschitzOnWith`. -/
def IsLipschitzManifold (d dStar s : ℕ) (cLo cHi : ℝ)
    (M : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  1 ≤ dStar ∧ dStar ≤ d ∧ 1 ≤ s ∧ IsCompact M ∧
    0 < cLo ∧ cLo ≤ cHi ∧
    ∃ (U : Fin s → Set (EuclideanSpace ℝ (Fin d)))
      (ψ : Fin s → EuclideanSpace ℝ (Fin dStar) → EuclideanSpace ℝ (Fin d)),
      (∀ l : Fin s, IsOpen (U l)) ∧
      M ⊆ ⋃ l : Fin s, U l ∧
      (∀ l : Fin s, BiLipschitzOnWith cLo.toNNReal⁻¹ cHi.toNNReal (ψ l) (unitCube dStar)) ∧
      (∀ l : Fin s, ψ l '' openUnitCube dStar = M ∩ U l)

lemma isLipschitzManifold_def (d dStar s : ℕ) (cLo cHi : ℝ)
    (M : Set (EuclideanSpace ℝ (Fin d))) :
    IsLipschitzManifold d dStar s cLo cHi M =
      (1 ≤ dStar ∧ dStar ≤ d ∧ 1 ≤ s ∧ IsCompact M ∧
        0 < cLo ∧ cLo ≤ cHi ∧
        ∃ (U : Fin s → Set (EuclideanSpace ℝ (Fin d)))
          (ψ : Fin s → EuclideanSpace ℝ (Fin dStar) → EuclideanSpace ℝ (Fin d)),
          (∀ l : Fin s, IsOpen (U l)) ∧
          M ⊆ ⋃ l : Fin s, U l ∧
          (∀ l : Fin s, BiLipschitzOnWith cLo.toNNReal⁻¹ cHi.toNNReal (ψ l) (unitCube dStar)) ∧
          (∀ l : Fin s, ψ l '' openUnitCube dStar = M ∩ U l)) := rfl

theorem IsLipschitzManifold.nonempty {d dStar s : ℕ} {cLo cHi : ℝ}
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsLipschitzManifold d dStar s cLo cHi M) :
    M.Nonempty := by
  rcases hM with ⟨_, _, hs, _, _, _, U, ψ, _, _, _, himg⟩
  let x0 : EuclideanSpace ℝ (Fin dStar) := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  have hx0 : x0 ∈ openUnitCube dStar := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hmem : ψ ⟨0, hs⟩ x0 ∈ M ∩ U ⟨0, hs⟩ := by
    rw [← himg ⟨0, hs⟩]
    exact ⟨x0, hx0, rfl⟩
  exact ⟨ψ ⟨0, hs⟩ x0, hmem.1⟩

/-- Closed `δ`-neighborhood `M_δ = {x ∈ ℝ^d : inf_{y ∈ M} ‖x - y‖ ≤ δ}` (`(se3de2)`). -/
def deltaNeighborhood {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ y ∈ M, ‖x - y‖ ≤ δ}

lemma deltaNeighborhood_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    deltaNeighborhood M δ = {x : EuclideanSpace ℝ (Fin d) | ∃ y ∈ M, ‖x - y‖ ≤ δ} := rfl

@[simp, grind =]
lemma mem_deltaNeighborhood_iff {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ deltaNeighborhood M δ ↔ ∃ y ∈ M, ‖x - y‖ ≤ δ := Iff.rfl

lemma deltaNeighborhood_eq_infDist {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hMc : IsCompact M) (hMne : M.Nonempty) (δ : ℝ) :
    deltaNeighborhood M δ = {x | Metric.infDist x M ≤ δ} := by
  ext x
  simp only [deltaNeighborhood, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hyM, hxy⟩
    exact (Metric.infDist_le_dist_of_mem hyM).trans (by simpa [dist_eq_norm] using hxy)
  · intro hle
    obtain ⟨y, hyM, hy⟩ := hMc.exists_infDist_eq_dist hMne x
    exact ⟨y, hyM, by simpa [dist_eq_norm, hy] using hle⟩

/-- `supp(P_X) ⊆ M_δ` implies `P_X(M_δ) = 1`. -/
theorem ae_mem_deltaNeighborhood_of_support_subset {d : ℕ}
    {P_X : Measure (EuclideanSpace ℝ (Fin d))}
    {M : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (hsupp : P_X.support ⊆ deltaNeighborhood M δ) :
    ∀ᵐ x ∂P_X, x ∈ deltaNeighborhood M δ :=
  (ae_iff.mpr P_X.support_mem_ae).mono fun _ hx ↦ hsupp hx

end Manifolds

end Papers.arxiv_2608_25743
