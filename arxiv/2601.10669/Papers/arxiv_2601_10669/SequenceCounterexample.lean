module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasil Zhelinski, "On Necessary and
   Sufficient Conditions for Fixed Point Convergence: A Contractive Iteration Principle",
   arXiv:2601.10669 (v1), https://arxiv.org/abs/2601.10669. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.FixedPoint.HardyRogers
public import PaperLib.Topology.FixedPoint.MeirKeeler
public import Papers.arxiv_2601_10669.ContractiveIteration

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.PNat.Interval

/-!
# Classical Fixed-Point Theorems and $\ell_1$ Separation Counterexample

Formalization of Section 1 (Theorems 1–4) and Section 4, Example 2 of Vasil Zhelinski, *On
Necessary and Sufficient Conditions for Fixed Point Convergence: A Contractive Iteration
Principle* (`arXiv:2601.10669v1`).

## Main declarations

- `hardyRogers_fixedPt`, `meirKeeler_fixedPt`, `bryant_fixedPt`, `guseman_fixedPt`,
  `sehgal_fixedPt`: Section 1 fixed-point theorems of Hardy–Rogers, Meir–Keeler, Bryant,
  Guseman, and Sehgal.
- `IsGusemanContraction`, `IsGusemanContraction.isUniversalIterativeContraction`: Guseman's
  pointwise contractive iterate condition and its implication for universal iterative
  contractivity.
- `l1DiagonalFixedPt`, `l1DiagonalMap`, `iterate_l1DiagonalMap_apply`,
  `isFixedPt_l1DiagonalFixedPt`: the diagonal affine self-mapping $T : \ell_1(\mathbb{N}_+) \to
  \ell_1(\mathbb{N}_+)$ with coordinate action $(T x)_i = 2^{-1/i} x_i + (1 - 2^{-1/i}) i^{-2}$
  and fixed point $(i^{-2})_{i \in \mathbb{N}_+}$.
- `isUniversalIterativeContraction_l1DiagonalMap`, `existsUnique_fixedPt_l1DiagonalMap`,
  `eq_l1DiagonalFixedPt_of_isFixedPt`, `tendsto_iterate_l1DiagonalMap`: verification that $T$ is
  a universal iterative contraction with $k = 1/2$, uniqueness of its fixed point, and global
  Picard convergence.
- `not_isMeirKeelerContraction_l1DiagonalMap`, `not_isHardyRogersContraction_l1DiagonalMap`,
  `not_isHardyRogersFiveContraction_l1DiagonalMap`, `not_contractingWith_l1DiagonalMap`,
  `not_isKannanContraction_l1DiagonalMap`, `not_isChatterjeaContraction_l1DiagonalMap`,
  `not_isGusemanContraction_l1DiagonalMap`: proofs that $T$ fails Meir–Keeler, three- and
  five-parameter Hardy–Rogers, Banach, Kannan, Chatterjea, and Guseman contractive conditions.

## Source correspondence

- `arXiv:2601.10669v1`, `Zhelinski.tex`
- Section 1, Theorem 1 (`\label{HR-thm}`, Eq. `(1)` `\label{HR-contraction}`):
  `hardyRogers_fixedPt` (via `IsHardyRogersContraction` from
  `PaperLib.Topology.FixedPoint.HardyRogers`)
- Section 1, Theorem 2 (`\label{meir-keeler-thm}`, Eq. `(2)` `\label{meir-keeler-contraction}`):
  `meirKeeler_fixedPt` (via `IsMeirKeelerContraction` from
  `PaperLib.Topology.FixedPoint.MeirKeeler`)
- Section 1, Theorem 3 (Bryant, Eq. `(3)` `\label{in-e-1}`): `bryant_fixedPt`
- Section 1, Theorem 4 (`\label{CI-thm}`, Sehgal and Guseman without continuity):
  `IsGusemanContraction`, `IsGusemanContraction.isUniversalIterativeContraction`,
  `guseman_fixedPt`, `sehgal_fixedPt`
- Section 2, Theorem 5: applied via `ContractiveIteration`
  (`universalIterativeContraction_iff_existsUnique_fixedPt`) in
  `existsUnique_fixedPt_l1DiagonalMap` and `tendsto_iterate_l1DiagonalMap`
- Section 4, Example 2: `l1DiagonalFixedPt`, `l1DiagonalMap`,
  `iterate_l1DiagonalMap_apply`, `isUniversalIterativeContraction_l1DiagonalMap`,
  `not_isMeirKeelerContraction_l1DiagonalMap`, `not_isHardyRogersContraction_l1DiagonalMap`,
  `not_isHardyRogersFiveContraction_l1DiagonalMap`, `not_contractingWith_l1DiagonalMap`,
  `not_isKannanContraction_l1DiagonalMap`, `not_isChatterjeaContraction_l1DiagonalMap`,
  `not_isGusemanContraction_l1DiagonalMap`
-/

@[expose] public section

namespace Papers.arxiv_2601_10669

open Filter Function Set
open scoped Topology ENNReal

section ClassicalFixedPointTheorems

/-- A self-mapping $T : X \to X$ on a metric space is a *Guseman contraction* with constant
$k \in [0, 1)$ and pointwise step count $n : X \to \mathbb{N}$ if $n(x) \ge 1$ and
$\mathrm{dist}(T^{[n(x)]} x, T^{[n(x)]} y) \le k\,\mathrm{dist}(x, y)$ for all $x, y \in X$. -/
def IsGusemanContraction {X : Type*} [MetricSpace X] (k : ℝ) (n : X → ℕ) (T : X → X) : Prop :=
  0 ≤ k ∧ k < 1 ∧ (∀ x : X, 0 < n x) ∧
    ∀ x y : X, dist (T^[n x] x) (T^[n x] y) ≤ k * dist x y

/-- Unfolding identity for `IsGusemanContraction`. -/
lemma isGusemanContraction_def {X : Type*} [MetricSpace X] (k : ℝ) (n : X → ℕ) (T : X → X) :
    IsGusemanContraction k n T =
      (0 ≤ k ∧ k < 1 ∧ (∀ x : X, 0 < n x) ∧
        ∀ x y : X, dist (T^[n x] x) (T^[n x] y) ≤ k * dist x y) :=
  rfl

/-- Unfolding equivalence for `IsGusemanContraction`. -/
@[simp, grind =]
lemma isGusemanContraction_iff {X : Type*} [MetricSpace X] {k : ℝ} {n : X → ℕ} {T : X → X} :
    IsGusemanContraction k n T ↔
      0 ≤ k ∧ k < 1 ∧ (∀ x : X, 0 < n x) ∧
        ∀ x y : X, dist (T^[n x] x) (T^[n x] y) ≤ k * dist x y :=
  Iff.rfl

/-- Every Guseman contraction with constant $k \in [0, 1)$ is a universal iterative contraction
with the same constant $k$. -/
theorem IsGusemanContraction.isUniversalIterativeContraction {X : Type*} [MetricSpace X] {k : ℝ}
    {n : X → ℕ} {T : X → X} (hT : IsGusemanContraction k n T) :
    IsUniversalIterativeContraction k T := by
  refine ⟨hT.1, hT.2.1, fun x y _ ↦ ⟨n x, hT.2.2.1 x, hT.2.2.2 x y⟩,
    fun x ↦ ⟨n x, hT.2.2.1 x, fun m _ ↦ ?_⟩⟩
  rw [iterate_add_apply]
  exact hT.2.2.2 x (T^[m] x)

private theorem existsUnique_tendsto_of_universalIterativeContraction
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {k : ℝ} {T : X → X}
    (hT : IsUniversalIterativeContraction k T) :
    ∃ α : X, IsFixedPt T α ∧ (∀ β : X, IsFixedPt T β → β = α) ∧
      ∀ x : X, Tendsto (fun m ↦ T^[m] x) atTop (𝓝 α) := by
  obtain ⟨α, hlim⟩ := hT.exists_forall_tendsto_iterate
  refine ⟨α, hT.isFixedPt_of_tendsto_iterate (hlim α), fun β hβ ↦ ?_, hlim⟩
  have hβlim : Tendsto (fun m ↦ T^[m] β) atTop (𝓝 β) := by
    simpa only [show (fun m ↦ T^[m] β) = fun _ ↦ β from funext fun m ↦ (hβ.iterate m).eq] using
      (tendsto_const_nhds (x := β) (f := atTop))
  exact tendsto_nhds_unique hβlim (hlim β)

/-- **Hardy–Rogers fixed-point theorem**: every three-parameter Hardy–Rogers contraction on a
nonempty complete metric space admits a unique fixed point to which every Picard orbit
converges. -/
theorem hardyRogers_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {k₁ k₂ k₃ : ℝ} {T : X → X} (hT : _root_.IsHardyRogersContraction k₁ (k₂ / 2) (k₃ / 2) T) :
    ∃ α : X, IsFixedPt T α ∧ (∀ β : X, IsFixedPt T β → β = α) ∧
      ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α) :=
  ⟨hT.fixedPoint, hT.isFixedPt_fixedPoint, fun _ hβ ↦ hT.eq_fixedPoint_of_isFixedPt hβ,
    hT.tendsto_iterate⟩

/-- **Meir–Keeler fixed-point theorem**: every Meir–Keeler contraction on a nonempty complete
metric space admits a unique fixed point to which every Picard orbit converges. -/
theorem meirKeeler_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {T : X → X}
    (hT : IsMeirKeelerContraction T) :
    ∃ α : X, IsFixedPt T α ∧ (∀ β : X, IsFixedPt T β → β = α) ∧
      ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α) :=
  ⟨hT.fixedPoint, hT.isFixedPt_fixedPoint, fun _ hβ ↦ hT.eq_fixedPoint_of_isFixedPt hβ,
    hT.tendsto_iterate⟩

/-- **Bryant's fixed-point theorem**: if some positive iterate $T^{[n]}$ of a self-mapping $T$ on a
nonempty complete metric space is a Banach contraction with constant $k \in [0, 1)$, then $T$ admits
a unique fixed point to which every Picard orbit converges. -/
theorem bryant_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {k : ℝ}
    {n : ℕ} {T : X → X} (hk0 : 0 ≤ k) (hk1 : k < 1) (hn : 0 < n)
    (hT : ∀ u v : X, dist (T^[n] u) (T^[n] v) ≤ k * dist u v) :
    ∃ α : X, IsFixedPt T α ∧ (∀ β : X, IsFixedPt T β → β = α) ∧
      ∀ x : X, Tendsto (fun n ↦ T^[n] x) atTop (𝓝 α) := by
  refine existsUnique_tendsto_of_universalIterativeContraction ⟨hk0, hk1, ?_, ?_⟩
  · exact fun x y _ ↦ ⟨n, hn, hT x y⟩
  · refine fun x ↦ ⟨n, hn, fun m _ ↦ ?_⟩
    rw [iterate_add_apply]
    exact hT x (T^[m] x)

/-- **Guseman's fixed-point theorem**: every Guseman contraction on a nonempty complete metric space
admits a unique fixed point to which every Picard orbit converges, without assuming continuity of
$T$. -/
theorem guseman_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {k : ℝ}
    {n : X → ℕ} {T : X → X} (hT : IsGusemanContraction k n T) :
    ∃ α : X, IsFixedPt T α ∧ (∀ β : X, IsFixedPt T β → β = α) ∧
      ∀ x : X, Tendsto (fun m ↦ T^[m] x) atTop (𝓝 α) :=
  existsUnique_tendsto_of_universalIterativeContraction hT.isUniversalIterativeContraction

/-- **Sehgal's fixed-point theorem**: every continuous Guseman contraction on a nonempty complete
metric space admits a unique fixed point to which every Picard orbit converges. -/
theorem sehgal_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {k : ℝ}
    {n : X → ℕ} {T : X → X} (hcont : Continuous T) (hT : IsGusemanContraction k n T) :
    ∃ α : X, IsFixedPt T α ∧ (∀ β : X, IsFixedPt T β → β = α) ∧
      ∀ x : X, Tendsto (fun m ↦ T^[m] x) atTop (𝓝 α) := by
  obtain ⟨α, _, huniq, hlim⟩ := guseman_fixedPt hT
  exact ⟨α, _root_.isFixedPt_of_tendsto_iterate (hlim α) hcont.continuousAt, huniq, hlim⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `IsGusemanContraction`,
`guseman_fixedPt`, and `sehgal_fixedPt` on `ℝ`. -/
theorem exists_nontrivial_complete_continuous_isGusemanContraction :
    ∃ (X : Type) (m : MetricSpace X) (k : ℝ) (n : X → ℕ) (T : X → X),
      Nontrivial X ∧ @CompleteSpace X m.toUniformSpace ∧
        @Continuous X X m.toUniformSpace.toTopologicalSpace
          m.toUniformSpace.toTopologicalSpace T ∧
        @IsGusemanContraction X m k n T := by
  refine ⟨ℝ, inferInstance, 1 / 2, fun _ ↦ 2, fun x ↦ (2 / 3 : ℝ) * x,
    inferInstance, inferInstance, continuous_const.mul continuous_id,
    by norm_num, by norm_num, fun _ ↦ by norm_num, fun x y ↦ ?_⟩
  simp only [iterate_succ, iterate_zero, comp_apply, id_eq, Real.dist_eq]
  have hdiff : (2 / 3 : ℝ) * ((2 / 3 : ℝ) * x) - (2 / 3 : ℝ) * ((2 / 3 : ℝ) * y) =
      (4 / 9 : ℝ) * (x - y) := by ring
  rw [hdiff, abs_mul, abs_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)

end ClassicalFixedPointTheorems

section DiagonalMap

private lemma one_toReal_pos : 0 < (1 : ℝ≥0∞).toReal := by norm_num

private lemma two_rpow_pos (t : ℝ) : 0 < (2 : ℝ) ^ t :=
  Real.rpow_pos_of_pos (by norm_num) t

private lemma two_rpow_neg_div_lt_one {x : ℝ} (hx : 0 < x) (i : ℕ+) :
    (2 : ℝ) ^ (-x / (i : ℝ)) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (neg_lt_zero.mpr hx)
    (Nat.cast_pos.mpr i.pos))

private lemma two_rpow_neg_div_le_one {x : ℝ} (hx : 0 ≤ x) (i : ℕ+) :
    (2 : ℝ) ^ (-x / (i : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hx) (Nat.cast_nonneg i))

private lemma two_rpow_neg_div_mono {x : ℝ} (hx : 0 ≤ x) {i j : ℕ+} (hij : i ≤ j) :
    (2 : ℝ) ^ (-x / (i : ℝ)) ≤ (2 : ℝ) ^ (-x / (j : ℝ)) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hi : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr i.pos
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have hdiv : x / (j : ℝ) ≤ x / (i : ℝ) := div_le_div_of_nonneg_left hx hi hij'
  linarith [neg_div (j : ℝ) x, neg_div (i : ℝ) x]

private lemma two_rpow_neg_two_mul_div_self (J : ℕ+) :
    (2 : ℝ) ^ (-((2 * (J : ℕ) : ℕ) : ℝ) / (J : ℝ)) = 1 / 4 := by
  have hJ : (J : ℝ) ≠ 0 := (Nat.cast_pos.mpr J.pos).ne'
  have hexp : -((2 * (J : ℕ) : ℕ) : ℝ) / (J : ℝ) = (-2 : ℝ) := by
    push_cast
    field_simp [hJ]
  rw [hexp, Real.rpow_neg (by norm_num)]
  norm_num

/-- The canonical fixed point $(i^{-2})_{i \in \mathbb{N}_+} \in \ell_1(\mathbb{N}_+)$ of the
diagonal contraction operator. -/
noncomputable def l1DiagonalFixedPt : lp (fun _ : ℕ+ ↦ ℝ) 1 :=
  ⟨fun i : ℕ+ ↦ ((i : ℝ) ^ 2)⁻¹, by
    refine memℓp_gen ?_
    have hnat : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
      simpa only [one_div] using Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    refine (hnat.comp_injective Subtype.val_injective).congr fun i ↦ ?_
    rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rfl⟩

@[simp]
lemma l1DiagonalFixedPt_apply (i : ℕ+) : l1DiagonalFixedPt i = ((i : ℝ) ^ 2)⁻¹ :=
  rfl

/-- The diagonal self-mapping $T : \ell_1(\mathbb{N}_+) \to \ell_1(\mathbb{N}_+)$ given in
coordinates by $(T x)_i = 2^{-1/i} x_i + (1 - 2^{-1/i}) i^{-2}$. -/
noncomputable def l1DiagonalMap (x : lp (fun _ : ℕ+ ↦ ℝ) 1) : lp (fun _ : ℕ+ ↦ ℝ) 1 :=
  ⟨fun i : ℕ+ ↦
    (2 : ℝ) ^ (-(1 : ℝ) / i) * x i + (1 - (2 : ℝ) ^ (-(1 : ℝ) / i)) * ((i : ℝ) ^ 2)⁻¹, by
    refine Memℓp.mono ((lp.memℓp x).norm.add (lp.memℓp l1DiagonalFixedPt).norm) fun i ↦ ?_
    have hr0 : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) := (two_rpow_pos _).le
    have hr1 : (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) ≤ 1 := two_rpow_neg_div_le_one zero_le_one i
    rw [Pi.add_apply]
    change
      ‖(2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) * x i +
          (1 - (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) * ((i : ℝ) ^ 2)⁻¹‖ ≤
        ‖x i‖ + ‖l1DiagonalFixedPt i‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      |(2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) * x i +
          (1 - (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) * ((i : ℝ) ^ 2)⁻¹|
          ≤ |(2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) * x i| +
              |(1 - (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) * ((i : ℝ) ^ 2)⁻¹| := abs_add_le _ _
      _ = (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) * |x i| +
            (1 - (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) * |((i : ℝ) ^ 2)⁻¹| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg (sub_nonneg.mpr hr1)]
      _ ≤ 1 * |x i| + 1 * |((i : ℝ) ^ 2)⁻¹| := by
          gcongr
          linarith
      _ = |x i| + |l1DiagonalFixedPt i| := by
          rw [one_mul, one_mul]
          rfl⟩

@[simp]
lemma l1DiagonalMap_apply (x : lp (fun _ : ℕ+ ↦ ℝ) 1) (i : ℕ+) :
    l1DiagonalMap x i =
      (2 : ℝ) ^ (-(1 : ℝ) / i) * x i + (1 - (2 : ℝ) ^ (-(1 : ℝ) / i)) * ((i : ℝ) ^ 2)⁻¹ :=
  rfl

/-- `l1DiagonalFixedPt` is a fixed point of `l1DiagonalMap`. -/
theorem isFixedPt_l1DiagonalFixedPt : IsFixedPt l1DiagonalMap l1DiagonalFixedPt := by
  refine lp.ext (funext fun i ↦ ?_)
  change
    (2 : ℝ) ^ (-(1 : ℝ) / i) * ((i : ℝ) ^ 2)⁻¹ +
      (1 - (2 : ℝ) ^ (-(1 : ℝ) / i)) * ((i : ℝ) ^ 2)⁻¹ = ((i : ℝ) ^ 2)⁻¹
  ring

/-- Closed-form coordinate formula for iterates of `l1DiagonalMap`:
$(T^{[p]} x)_i = 2^{-p/i}(x_i - i^{-2}) + i^{-2}$. -/
theorem iterate_l1DiagonalMap_apply (p : ℕ) (x : lp (fun _ : ℕ+ ↦ ℝ) 1) (i : ℕ+) :
    (l1DiagonalMap^[p] x) i =
      (2 : ℝ) ^ (-(p : ℝ) / i) * (x i - ((i : ℝ) ^ 2)⁻¹) + ((i : ℝ) ^ 2)⁻¹ := by
  induction p with
  | zero =>
    simp
  | succ p ih =>
    rw [iterate_succ_apply', l1DiagonalMap_apply, ih]
    have hexp : -(1 : ℝ) / (i : ℝ) + -(p : ℝ) / (i : ℝ) = -((p + 1 : ℕ) : ℝ) / (i : ℝ) := by
      push_cast
      ring
    calc
      (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) *
          ((2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * (x i - ((i : ℝ) ^ 2)⁻¹) + ((i : ℝ) ^ 2)⁻¹) +
          (1 - (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) * ((i : ℝ) ^ 2)⁻¹
          = ((2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) * (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ))) *
              (x i - ((i : ℝ) ^ 2)⁻¹) + ((i : ℝ) ^ 2)⁻¹ := by ring
      _ = (2 : ℝ) ^ (-((p + 1 : ℕ) : ℝ) / (i : ℝ)) *
            (x i - ((i : ℝ) ^ 2)⁻¹) + ((i : ℝ) ^ 2)⁻¹ := by
          rw [← Real.rpow_add (by norm_num), hexp]

end DiagonalMap

section UniversalIterativeContraction

private lemma summable_abs_sub (x y : lp (fun _ : ℕ+ ↦ ℝ) 1) :
    Summable (fun i : ℕ+ ↦ |x i - y i|) := by
  have h := (lp.memℓp (x - y)).summable one_toReal_pos
  refine h.congr fun i ↦ ?_
  rw [ENNReal.toReal_one, Real.rpow_one, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

private lemma dist_eq_tsum_abs_sub (x y : lp (fun _ : ℕ+ ↦ ℝ) 1) :
    dist x y = ∑' i : ℕ+, |x i - y i| := by
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow one_toReal_pos, ENNReal.toReal_one, one_div_one,
    Real.rpow_one]
  refine tsum_congr fun i ↦ ?_
  rw [Real.rpow_one, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

private lemma dist_iterate_eq_tsum (p : ℕ) (x y : lp (fun _ : ℕ+ ↦ ℝ) 1) :
    dist (l1DiagonalMap^[p] x) (l1DiagonalMap^[p] y) =
      ∑' i : ℕ+, (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * |x i - y i| := by
  rw [dist_eq_tsum_abs_sub]
  refine tsum_congr fun i ↦ ?_
  rw [iterate_l1DiagonalMap_apply, iterate_l1DiagonalMap_apply]
  have hdiff :
      ((2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * (x i - ((i : ℝ) ^ 2)⁻¹) + ((i : ℝ) ^ 2)⁻¹) -
        ((2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * (y i - ((i : ℝ) ^ 2)⁻¹) + ((i : ℝ) ^ 2)⁻¹) =
        (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * (x i - y i) := by ring
  rw [hdiff, abs_mul, abs_of_pos (two_rpow_pos _)]

private lemma dist_iterate_add_eq_tsum (p n : ℕ) (x : lp (fun _ : ℕ+ ↦ ℝ) 1) :
    dist (l1DiagonalMap^[p] x) (l1DiagonalMap^[p + n] x) =
      ∑' i : ℕ+,
        (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) *
          (1 - (2 : ℝ) ^ (-(n : ℝ) / (i : ℝ))) * |x i - l1DiagonalFixedPt i| := by
  rw [dist_eq_tsum_abs_sub]
  refine tsum_congr fun i ↦ ?_
  rw [iterate_l1DiagonalMap_apply, iterate_l1DiagonalMap_apply, l1DiagonalFixedPt_apply]
  have hexp : -((p + n : ℕ) : ℝ) / (i : ℝ) = -(p : ℝ) / (i : ℝ) + -(n : ℝ) / (i : ℝ) := by
    push_cast
    ring
  have hdiff :
      ((2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * (x i - ((i : ℝ) ^ 2)⁻¹) + ((i : ℝ) ^ 2)⁻¹) -
        ((2 : ℝ) ^ (-((p + n : ℕ) : ℝ) / (i : ℝ)) * (x i - ((i : ℝ) ^ 2)⁻¹) + ((i : ℝ) ^ 2)⁻¹) =
        ((2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * (1 - (2 : ℝ) ^ (-(n : ℝ) / (i : ℝ)))) *
          (x i - ((i : ℝ) ^ 2)⁻¹) := by
    rw [hexp, Real.rpow_add (by norm_num)]
    ring
  have hnonneg :
      0 ≤ (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * (1 - (2 : ℝ) ^ (-(n : ℝ) / (i : ℝ))) :=
    mul_nonneg (two_rpow_pos _).le (sub_nonneg.mpr (two_rpow_neg_div_le_one (Nat.cast_nonneg n) i))
  rw [hdiff, abs_mul, abs_of_nonneg hnonneg]

private lemma exists_finset_Iic_tsum_compl_le {a : ℕ+ → ℝ}
    (ha_sum : Summable a) (ha_pos : 0 < ∑' i, a i) :
    ∃ J : ℕ+, ∑' i : ↑(↑(Finset.Iic J) : Set ℕ+)ᶜ, a i ≤ (1 / 4) * ∑ i ∈ Finset.Iic J, a i := by
  let e : ℕ+ ≃ {n : ℕ // 0 < n} :=
    { toFun := fun i ↦ ⟨i.1, i.2⟩
      invFun := fun n ↦ ⟨n.1, n.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let f : {n : ℕ // 0 < n} → ℝ := fun n ↦ a ⟨n.1, n.2⟩
  let g : ℕ → ℝ := fun n ↦ if h : 0 < n then f ⟨n, h⟩ else 0
  let b : ℕ → ℝ := {n : ℕ | 0 < n}.indicator g
  have ha_sub : Summable f := (e.summable_iff).mp ha_sum
  have hb_sum : Summable b :=
    summable_subtype_iff_indicator.mp (ha_sub.congr fun n ↦ (dite_eq_left n.2 : g n.1 = f n).symm)
  have hb_tsum : ∑' n : ℕ, b n = ∑' i : ℕ+, a i := by
    have hind : ∑' n : {n : ℕ // 0 < n}, g n.1 = ∑' n : ℕ, b n :=
      tsum_subtype {n : ℕ | 0 < n} g
    rw [← hind]
    exact (tsum_congr fun n ↦ (dite_eq_left n.2 : g n.1 = f n)).trans (e.tsum_eq f).symm
  have hlt : (4 / 5) * ∑' n : ℕ, b n < ∑' n : ℕ, b n := by
    rw [hb_tsum]
    linarith
  have hev : ∀ᶠ M in atTop, (4 / 5) * ∑' n : ℕ, b n < ∑ n ∈ Finset.range (M + 1), b n :=
    (hb_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_gt_nhds hlt)
  obtain ⟨M, hM⟩ := hev.exists
  have hMpos : 0 < M := by
    by_contra hM0
    have hMeq : M = 0 := Nat.eq_zero_of_not_pos hM0
    subst hMeq
    have hb0 : b 0 = 0 := by simp [b]
    rw [Finset.range_one, Finset.sum_singleton, hb0] at hM
    linarith
  let J : ℕ+ := ⟨M, hMpos⟩
  have hrange_eq : ∑ n ∈ Finset.range (M + 1), b n = ∑ i ∈ Finset.Iic J, a i := by
    have h0 : ∑ n ∈ Finset.range (M + 1), b n =
        ∑ n ∈ (Finset.range (M + 1)).filter (0 < ·), b n := by
      symm
      refine Finset.sum_filter_of_ne fun n _ hbne ↦ ?_
      by_contra hnot
      simp [b, hnot] at hbne
    rw [h0]
    refine Finset.sum_bij (fun n hn ↦ (⟨n, (Finset.mem_filter.mp hn).2⟩ : ℕ+)) ?_ ?_ ?_ ?_
    · intro n hn
      have hltM : n < M + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hltM)
    · intro n₁ _ n₂ _ h
      exact congrArg Subtype.val h
    · intro i hi
      have hleJ : i ≤ J := Finset.mem_Iic.mp hi
      refine ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hleJ), i.2⟩,
        Subtype.ext rfl⟩
    · intro n hn
      have hn0 : 0 < n := (Finset.mem_filter.mp hn).2
      simp [b, g, f, hn0]
  have hhead : (4 / 5) * ∑' i : ℕ+, a i ≤ ∑ i ∈ Finset.Iic J, a i := by
    rw [← hb_tsum, ← hrange_eq]
    exact hM.le
  have hsplit := ha_sum.sum_add_tsum_compl (s := Finset.Iic J)
  refine ⟨J, ?_⟩
  linarith

/-- `l1DiagonalMap` is a universal iterative contraction map with constant $k = 1 / 2$. -/
theorem isUniversalIterativeContraction_l1DiagonalMap :
    IsUniversalIterativeContraction (1 / 2) l1DiagonalMap := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro x y hxy
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    rw [dist_eq_tsum_abs_sub] at hpos
    obtain ⟨J, hJ⟩ := exists_finset_Iic_tsum_compl_le (summable_abs_sub x y) hpos
    let p : ℕ := 2 * (J : ℕ)
    refine ⟨p, Nat.mul_pos (by norm_num) J.pos, ?_⟩
    have hsum_p : Summable (fun i : ℕ+ ↦ (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * |x i - y i|) := by
      refine (summable_abs_sub x y).of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
      have hle := mul_le_mul_of_nonneg_right
        (two_rpow_neg_div_le_one (Nat.cast_nonneg p) i) (abs_nonneg (x i - y i))
      rwa [one_mul] at hle
    have hhead_le :
        ∑ i ∈ Finset.Iic J, (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * |x i - y i| ≤
          (1 / 4) * ∑ i ∈ Finset.Iic J, |x i - y i| := by
      calc
        ∑ i ∈ Finset.Iic J, (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * |x i - y i|
            ≤ ∑ i ∈ Finset.Iic J, (2 : ℝ) ^ (-(p : ℝ) / (J : ℝ)) * |x i - y i| := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              exact mul_le_mul_of_nonneg_right
                (two_rpow_neg_div_mono (Nat.cast_nonneg p) (Finset.mem_Iic.mp hi))
                (abs_nonneg _)
        _ = (1 / 4) * ∑ i ∈ Finset.Iic J, |x i - y i| := by
              rw [← Finset.mul_sum, two_rpow_neg_two_mul_div_self J]
    have htail_le :
        ∑' i : ↑(↑(Finset.Iic J) : Set ℕ+)ᶜ,
            (2 : ℝ) ^ (-(p : ℝ) / (i.1 : ℝ)) * |x i.1 - y i.1| ≤
          ∑' i : ↑(↑(Finset.Iic J) : Set ℕ+)ᶜ, |x i.1 - y i.1| := by
      refine (hsum_p.subtype _).tsum_le_tsum (fun i ↦ ?_) ((summable_abs_sub x y).subtype _)
      have hle := mul_le_mul_of_nonneg_right
        (two_rpow_neg_div_le_one (Nat.cast_nonneg p) i.1) (abs_nonneg (x i.1 - y i.1))
      rwa [one_mul] at hle
    have htail_nonneg : 0 ≤ ∑' i : ↑(↑(Finset.Iic J) : Set ℕ+)ᶜ, |x i.1 - y i.1| :=
      tsum_nonneg fun _ ↦ abs_nonneg _
    have hsplit_p := hsum_p.sum_add_tsum_compl (s := Finset.Iic J)
    have hsplit_0 := (summable_abs_sub x y).sum_add_tsum_compl (s := Finset.Iic J)
    rw [dist_iterate_eq_tsum, dist_eq_tsum_abs_sub]
    linarith
  · intro x
    by_cases hx : x = l1DiagonalFixedPt
    · subst hx
      refine ⟨1, Nat.one_pos, fun n _ ↦ ?_⟩
      rw [isFixedPt_l1DiagonalFixedPt.iterate 1,
        isFixedPt_l1DiagonalFixedPt.iterate (1 + n), dist_self]
      exact mul_nonneg (by norm_num) dist_nonneg
    · have hpos : 0 < dist x l1DiagonalFixedPt := dist_pos.mpr hx
      rw [dist_eq_tsum_abs_sub] at hpos
      obtain ⟨J₀, hJ₀⟩ :=
        exists_finset_Iic_tsum_compl_le (summable_abs_sub x l1DiagonalFixedPt) hpos
      let J : ℕ+ := ⟨(J₀ : ℕ) + 1, Nat.succ_pos _⟩
      have hJsub : (J : ℕ) - 1 = (J₀ : ℕ) := Nat.add_sub_cancel _ 1
      let p : ℕ := 2 * ((J : ℕ) - 1)
      have hp_eq : p = 2 * (J₀ : ℕ) := by simp [p, hJsub]
      refine ⟨p, ?_, fun n _ ↦ ?_⟩
      · rw [hp_eq]
        exact Nat.mul_pos (by norm_num) J₀.pos
      · let w : ℕ+ → ℝ := fun i ↦ 1 - (2 : ℝ) ^ (-(n : ℝ) / (i : ℝ))
        have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦
          sub_nonneg.mpr (two_rpow_neg_div_le_one (Nat.cast_nonneg n) i)
        have hw_le_one : ∀ i, w i ≤ 1 := fun i ↦ by
          dsimp [w]
          linarith [(two_rpow_pos (-(n : ℝ) / (i : ℝ))).le]
        have hw_anti : ∀ {i j : ℕ+}, i ≤ j → w j ≤ w i := fun hij ↦ by
          dsimp [w]
          linarith [two_rpow_neg_div_mono (Nat.cast_nonneg n) hij]
        have hsum_w : Summable (fun i : ℕ+ ↦ w i * |x i - l1DiagonalFixedPt i|) := by
          refine (summable_abs_sub x l1DiagonalFixedPt).of_nonneg_of_le
            (fun i ↦ mul_nonneg (hw_nonneg i) (abs_nonneg _)) fun i ↦ ?_
          have hle := mul_le_mul_of_nonneg_right
            (hw_le_one i) (abs_nonneg (x i - l1DiagonalFixedPt i))
          rwa [one_mul] at hle
        have hsum_pw : Summable (fun i : ℕ+ ↦
            (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * w i * |x i - l1DiagonalFixedPt i|) := by
          refine hsum_w.of_nonneg_of_le
            (fun i ↦ mul_nonneg (mul_nonneg (two_rpow_pos _).le (hw_nonneg i)) (abs_nonneg _))
            fun i ↦ ?_
          have h1 := mul_le_mul_of_nonneg_right
            (two_rpow_neg_div_le_one (Nat.cast_nonneg p) i) (hw_nonneg i)
          rw [one_mul] at h1
          exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        have hhead_le :
            ∑ i ∈ Finset.Iic J₀,
                (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * w i * |x i - l1DiagonalFixedPt i| ≤
              (1 / 4) * ∑ i ∈ Finset.Iic J₀, w i * |x i - l1DiagonalFixedPt i| := by
          calc
            ∑ i ∈ Finset.Iic J₀,
                (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * w i * |x i - l1DiagonalFixedPt i|
                ≤ ∑ i ∈ Finset.Iic J₀,
                    (2 : ℝ) ^ (-(p : ℝ) / (J₀ : ℝ)) * (w i * |x i - l1DiagonalFixedPt i|) := by
                  refine Finset.sum_le_sum fun i hi ↦ ?_
                  rw [mul_assoc ((2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)))]
                  exact mul_le_mul_of_nonneg_right
                    (two_rpow_neg_div_mono (Nat.cast_nonneg p) (Finset.mem_Iic.mp hi))
                    (mul_nonneg (hw_nonneg i) (abs_nonneg _))
            _ = (1 / 4) * ∑ i ∈ Finset.Iic J₀, w i * |x i - l1DiagonalFixedPt i| := by
                  rw [← Finset.mul_sum, hp_eq, two_rpow_neg_two_mul_div_self J₀]
        have htail_le :
            ∑' i : ↑(↑(Finset.Iic J₀) : Set ℕ+)ᶜ,
                (2 : ℝ) ^ (-(p : ℝ) / (i.1 : ℝ)) * w i.1 * |x i.1 - l1DiagonalFixedPt i.1| ≤
              (1 / 4) * ∑ i ∈ Finset.Iic J₀, w i * |x i - l1DiagonalFixedPt i| := by
          have hstep1 :
              ∑' i : ↑(↑(Finset.Iic J₀) : Set ℕ+)ᶜ,
                  (2 : ℝ) ^ (-(p : ℝ) / (i.1 : ℝ)) * w i.1 * |x i.1 - l1DiagonalFixedPt i.1| ≤
                ∑' i : ↑(↑(Finset.Iic J₀) : Set ℕ+)ᶜ,
                  w J₀ * |x i.1 - l1DiagonalFixedPt i.1| := by
            refine (hsum_pw.subtype _).tsum_le_tsum (fun i ↦ ?_)
              (((summable_abs_sub x l1DiagonalFixedPt).subtype _).mul_left (w J₀))
            have hnotle : ¬ i.1 ≤ J₀ := by simpa using i.2
            have hleJ₀ : J₀ ≤ i.1 := le_of_not_ge hnotle
            have h1 := mul_le_mul_of_nonneg_right
              (two_rpow_neg_div_le_one (Nat.cast_nonneg p) i.1) (hw_nonneg i.1)
            rw [one_mul] at h1
            exact mul_le_mul_of_nonneg_right (h1.trans (hw_anti hleJ₀)) (abs_nonneg _)
          have hstep2 :
              ∑' i : ↑(↑(Finset.Iic J₀) : Set ℕ+)ᶜ, w J₀ * |x i.1 - l1DiagonalFixedPt i.1| ≤
                (1 / 4) * ∑ i ∈ Finset.Iic J₀, w i * |x i - l1DiagonalFixedPt i| := by
            rw [tsum_mul_left]
            calc
              w J₀ * ∑' i : ↑(↑(Finset.Iic J₀) : Set ℕ+)ᶜ, |x i.1 - l1DiagonalFixedPt i.1|
                  ≤ w J₀ * ((1 / 4) * ∑ i ∈ Finset.Iic J₀, |x i - l1DiagonalFixedPt i|) :=
                    mul_le_mul_of_nonneg_left hJ₀ (hw_nonneg J₀)
              _ = (1 / 4) * (w J₀ * ∑ i ∈ Finset.Iic J₀, |x i - l1DiagonalFixedPt i|) := by
                    ring
              _ = (1 / 4) * ∑ i ∈ Finset.Iic J₀, w J₀ * |x i - l1DiagonalFixedPt i| := by
                    rw [Finset.mul_sum]
              _ ≤ (1 / 4) * ∑ i ∈ Finset.Iic J₀, w i * |x i - l1DiagonalFixedPt i| := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by norm_num)
                    exact mul_le_mul_of_nonneg_right
                      (hw_anti (Finset.mem_Iic.mp hi)) (abs_nonneg _)
          exact hstep1.trans hstep2
        have htail_w_nonneg :
            0 ≤ ∑' i : ↑(↑(Finset.Iic J₀) : Set ℕ+)ᶜ, w i.1 * |x i.1 - l1DiagonalFixedPt i.1| :=
          tsum_nonneg fun i ↦ mul_nonneg (hw_nonneg i.1) (abs_nonneg _)
        have hsplit_pw := hsum_pw.sum_add_tsum_compl (s := Finset.Iic J₀)
        have hsplit_w := hsum_w.sum_add_tsum_compl (s := Finset.Iic J₀)
        have hrhs :
            dist x (l1DiagonalMap^[n] x) =
              dist (l1DiagonalMap^[0] x) (l1DiagonalMap^[0 + n] x) := by
          simp
        rw [dist_iterate_add_eq_tsum, hrhs, dist_iterate_add_eq_tsum]
        simp only [Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, one_mul]
        change ∑' i : ℕ+,
            (2 : ℝ) ^ (-(p : ℝ) / (i : ℝ)) * w i * |x i - l1DiagonalFixedPt i| ≤
          (1 / 2) * ∑' i : ℕ+, w i * |x i - l1DiagonalFixedPt i|
        linarith

/-- `l1DiagonalFixedPt` is the unique fixed point of `l1DiagonalMap` in $\ell_1(\mathbb{N}_+)$. -/
theorem existsUnique_fixedPt_l1DiagonalMap :
    ∃! α : lp (fun _ : ℕ+ ↦ ℝ) 1, IsFixedPt l1DiagonalMap α := by
  obtain ⟨α, hα, huniq, _⟩ :=
    (universalIterativeContraction_iff_existsUnique_fixedPt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) l1DiagonalMap).mp
      isUniversalIterativeContraction_l1DiagonalMap
  exact ⟨α, hα, huniq⟩

/-- Every fixed point of `l1DiagonalMap` equals `l1DiagonalFixedPt`. -/
theorem eq_l1DiagonalFixedPt_of_isFixedPt {β : lp (fun _ : ℕ+ ↦ ℝ) 1}
    (hβ : IsFixedPt l1DiagonalMap β) : β = l1DiagonalFixedPt := by
  obtain ⟨_, _, huniq⟩ := existsUnique_fixedPt_l1DiagonalMap
  exact (huniq β hβ).trans (huniq l1DiagonalFixedPt isFixedPt_l1DiagonalFixedPt).symm

/-- For every $x \in \ell_1(\mathbb{N}_+)$, the Picard orbit $(T^{[n]} x)_{n \ge 0}$ converges to
`l1DiagonalFixedPt`. -/
theorem tendsto_iterate_l1DiagonalMap (x : lp (fun _ : ℕ+ ↦ ℝ) 1) :
    Tendsto (fun n ↦ l1DiagonalMap^[n] x) atTop (𝓝 l1DiagonalFixedPt) := by
  obtain ⟨α, _, huniq, hlim⟩ :=
    (universalIterativeContraction_iff_existsUnique_fixedPt (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) l1DiagonalMap).mp
      isUniversalIterativeContraction_l1DiagonalMap
  have hαeq : l1DiagonalFixedPt = α := huniq l1DiagonalFixedPt isFixedPt_l1DiagonalFixedPt
  rw [hαeq]
  exact hlim x

end UniversalIterativeContraction

section FailureOfClassicalContractions

private lemma exists_pnat_lt_two_rpow_neg_div (m : ℕ) {r : ℝ} (hr : r < 1) :
    ∃ N : ℕ+, r < (2 : ℝ) ^ (-(m : ℝ) / (N : ℝ)) := by
  have hdiv : Tendsto (fun n : ℕ ↦ -(m : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ ↦ (2 : ℝ) ^ t) :=
      Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)
    have hcomp := (hcont.tendsto 0).comp hdiv
    rw [Real.rpow_zero] at hcomp
    exact hcomp
  obtain ⟨n, hn⟩ := (hpow.eventually (eventually_gt_nhds hr)).exists
  refine ⟨⟨n + 1, Nat.succ_pos n⟩, ?_⟩
  simpa only [PNat.mk_coe, Nat.cast_add, Nat.cast_one] using hn

private lemma dist_self_add_single (x : lp (fun _ : ℕ+ ↦ ℝ) 1) (N : ℕ+) (c : ℝ) :
    dist x (x + lp.single 1 N c) = |c| := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, lp.norm_single zero_lt_one, Real.norm_eq_abs]

private lemma dist_iterate_self_add_single (m : ℕ) (x : lp (fun _ : ℕ+ ↦ ℝ) 1) (N : ℕ+) (c : ℝ) :
    dist (l1DiagonalMap^[m] x) (l1DiagonalMap^[m] (x + lp.single 1 N c)) =
      (2 : ℝ) ^ (-(m : ℝ) / (N : ℝ)) * |c| := by
  rw [dist_iterate_eq_tsum, tsum_eq_single N]
  · simp
  · intro i hi
    simp [lp.single_apply, Pi.single_eq_of_ne hi]

/-- `l1DiagonalMap` is not a Meir–Keeler contraction on $\ell_1(\mathbb{N}_+)$. -/
theorem not_isMeirKeelerContraction_l1DiagonalMap :
    ¬ IsMeirKeelerContraction l1DiagonalMap := by
  intro hMK
  obtain ⟨δ, hδ, hstep⟩ := hMK 1 zero_lt_one
  let c : ℝ := 1 + δ / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hratio : (1 + δ / 4) / c < 1 := by
    rw [div_lt_one hc]
    dsimp [c]
    linarith
  obtain ⟨N, hN⟩ := exists_pnat_lt_two_rpow_neg_div 1 hratio
  rw [Nat.cast_one] at hN
  let x : lp (fun _ : ℕ+ ↦ ℝ) 1 := 0
  let y : lp (fun _ : ℕ+ ↦ ℝ) 1 := x + lp.single 1 N c
  have hdist_xy : dist x y = c := by
    rw [dist_self_add_single, abs_of_pos hc]
  have hdist_T : dist (l1DiagonalMap x) (l1DiagonalMap y) = (2 : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) * c := by
    have h1 := dist_iterate_self_add_single 1 x N c
    rw [iterate_one, Nat.cast_one, abs_of_pos hc] at h1
    exact h1
  have hlt1 : dist (l1DiagonalMap x) (l1DiagonalMap y) < 1 := by
    refine hstep x y ?_ ?_
    · rw [hdist_xy]; dsimp [c]; linarith
    · rw [hdist_xy]; dsimp [c]; linarith
  have hgt1 : 1 < dist (l1DiagonalMap x) (l1DiagonalMap y) := by
    have hmul : 1 + δ / 4 < (2 : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) * c := (div_lt_iff₀ hc).mp hN
    rw [hdist_T]
    linarith
  linarith

/-- `l1DiagonalMap` is not a three-parameter Hardy–Rogers contraction for any parameters
$k_1, k_2, k_3 \in \mathbb{R}$. -/
theorem not_isHardyRogersContraction_l1DiagonalMap :
    ∀ k₁ k₂ k₃ : ℝ, ¬ _root_.IsHardyRogersContraction k₁ k₂ k₃ l1DiagonalMap := by
  intro k₁ k₂ k₃ ⟨hk₁, hk₂, hk₃, hk, hcond⟩
  let k : ℝ := k₁ + 2 * k₂ + 2 * k₃
  have hthresh : 3 / 4 + k / 4 < 1 := by dsimp [k]; linarith
  obtain ⟨N, hN⟩ := exists_pnat_lt_two_rpow_neg_div 1 hthresh
  rw [Nat.cast_one] at hN
  let r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (N : ℝ))
  have hr0 : 0 ≤ r := (two_rpow_pos _).le
  have hr1 : r < 1 := two_rpow_neg_div_lt_one zero_lt_one N
  let x : lp (fun _ : ℕ+ ↦ ℝ) 1 := l1DiagonalFixedPt
  let y : lp (fun _ : ℕ+ ↦ ℝ) 1 := x + lp.single 1 N 1
  have hTx : l1DiagonalMap x = x := isFixedPt_l1DiagonalFixedPt
  have hdist_xy : dist x y = 1 := by
    rw [dist_self_add_single, abs_one]
  have hdist_TxTy : dist (l1DiagonalMap x) (l1DiagonalMap y) = r := by
    have h1 := dist_iterate_self_add_single 1 x N 1
    rw [iterate_one, Nat.cast_one, abs_one, mul_one] at h1
    exact h1
  have hdist_yTy : dist y (l1DiagonalMap y) = 1 - r := by
    rw [dist_eq_tsum_abs_sub, tsum_eq_single N]
    · have hyN : y N = ((N : ℝ) ^ 2)⁻¹ + 1 := by
        change l1DiagonalFixedPt N + (lp.single (E := fun _ : ℕ+ ↦ ℝ) 1 N (1 : ℝ)) N = _
        rw [l1DiagonalFixedPt_apply, lp.single_apply_self]
      have hTyN : (l1DiagonalMap y) N = r * (((N : ℝ) ^ 2)⁻¹ + 1) + (1 - r) * ((N : ℝ) ^ 2)⁻¹ := by
        rw [l1DiagonalMap_apply, hyN]
      rw [hyN, hTyN]
      have hcoord :
          (((N : ℝ) ^ 2)⁻¹ + 1) -
            (r * (((N : ℝ) ^ 2)⁻¹ + 1) + (1 - r) * ((N : ℝ) ^ 2)⁻¹) = 1 - r := by ring
      rw [hcoord, abs_of_nonneg (sub_nonneg.mpr hr1.le)]
    · intro i hi
      have hyi : y i = ((i : ℝ) ^ 2)⁻¹ := by
        simp [y, x, Pi.single_eq_of_ne hi]
      have hTyi :
          (l1DiagonalMap y) i =
            (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) * ((i : ℝ) ^ 2)⁻¹ +
              (1 - (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) * ((i : ℝ) ^ 2)⁻¹ := by
        rw [l1DiagonalMap_apply, hyi]
      rw [hyi, hTyi]
      have hcoord :
          ((i : ℝ) ^ 2)⁻¹ -
            ((2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) * ((i : ℝ) ^ 2)⁻¹ +
              (1 - (2 : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) * ((i : ℝ) ^ 2)⁻¹) = 0 := by ring
      rw [hcoord, abs_zero]
  have hineq := hcond x y
  have hdist_xTy : dist x (l1DiagonalMap y) = r := by
    rw [← hTx, hdist_TxTy]
  rw [hdist_TxTy, hdist_xy, hTx, dist_self, hdist_yTy, hdist_xTy, dist_comm y x, hdist_xy] at hineq
  have hterm2 : k₂ * (0 + (1 - r)) ≤ 2 * k₂ := by nlinarith
  have hterm3 : k₃ * (r + 1) ≤ 2 * k₃ := by nlinarith
  linarith

/-- `l1DiagonalMap` is not a five-parameter Hardy–Rogers contraction for any parameters
$a_1, a_2, a_3, a_4, a_5 \in \mathbb{R}$. -/
theorem not_isHardyRogersFiveContraction_l1DiagonalMap :
    ∀ a₁ a₂ a₃ a₄ a₅ : ℝ, ¬ _root_.IsHardyRogersFiveContraction a₁ a₂ a₃ a₄ a₅ l1DiagonalMap :=
  fun _ _ _ _ _ h ↦ not_isHardyRogersContraction_l1DiagonalMap _ _ _ h.isHardyRogersContraction

/-- `l1DiagonalMap` is not a Banach contraction `ContractingWith K` for any `K : ℝ≥0`. -/
theorem not_contractingWith_l1DiagonalMap :
    ∀ K : NNReal, ¬ ContractingWith K l1DiagonalMap :=
  fun _ h ↦ not_isHardyRogersContraction_l1DiagonalMap _ _ _ h.isHardyRogersContraction

/-- `l1DiagonalMap` is not a Kannan contraction for any parameter $a \in \mathbb{R}$. -/
theorem not_isKannanContraction_l1DiagonalMap :
    ∀ a : ℝ, ¬ IsKannanContraction a l1DiagonalMap :=
  fun _ h ↦ not_isHardyRogersContraction_l1DiagonalMap _ _ _ h.isHardyRogersContraction

/-- `l1DiagonalMap` is not a Chatterjea contraction for any parameter $b \in \mathbb{R}$. -/
theorem not_isChatterjeaContraction_l1DiagonalMap :
    ∀ b : ℝ, ¬ IsChatterjeaContraction b l1DiagonalMap :=
  fun _ h ↦ not_isHardyRogersContraction_l1DiagonalMap _ _ _ h.isHardyRogersContraction

/-- `l1DiagonalMap` is not a Guseman contraction for any $k \in \mathbb{R}$ and any
pointwise iterate order $n : \ell_1(\mathbb{N}_+) \to \mathbb{N}$. -/
theorem not_isGusemanContraction_l1DiagonalMap :
    ∀ (k : ℝ) (n : lp (fun _ : ℕ+ ↦ ℝ) 1 → ℕ), ¬ IsGusemanContraction k n l1DiagonalMap := by
  intro k n ⟨_, hk1, _, hcond⟩
  let x : lp (fun _ : ℕ+ ↦ ℝ) 1 := 0
  obtain ⟨N, hN⟩ := exists_pnat_lt_two_rpow_neg_div (n x) hk1
  let y : lp (fun _ : ℕ+ ↦ ℝ) 1 := x + lp.single 1 N 1
  have hdist_xy : dist x y = 1 := by
    rw [dist_self_add_single, abs_one]
  have hdist_T :
      dist (l1DiagonalMap^[n x] x) (l1DiagonalMap^[n x] y) =
        (2 : ℝ) ^ (-(n x : ℝ) / (N : ℝ)) := by
    simpa only [abs_one, mul_one] using dist_iterate_self_add_single (n x) x N 1
  have hineq := hcond x y
  rw [hdist_T, hdist_xy, mul_one] at hineq
  linarith

end FailureOfClassicalContractions

end Papers.arxiv_2601_10669
