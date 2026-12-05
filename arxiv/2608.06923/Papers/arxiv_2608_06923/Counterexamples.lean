module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang, "Stability of Differential Stochastic
Variational Inequalities with History-Dependent Responses and Transfer Learning",
arXiv:2608.06923v1 (2026-08-07), https://arxiv.org/abs/2608.06923v1.
Original paper copyright (c) 2026 Xiaojun Chen, Jian Guo, Xin Guo, and Guan Wang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_06923.Defs
public import Papers.arxiv_2608_06923.TransferStability
public import Papers.arxiv_2608_06923.WellPosedness

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Errata Counterexamples for Unbounded $\Xi$ and Unbounded $\mathcal{X}$

This module formalizes two genuine-carrier counterexamples under standard Lean axioms showing
why the unguarded global bounds in Lemma 5 (`lem:second_stage_holder_history`) and Theorem 6
(`thm:transfer_stability_x`) of Chen, Guo, Guo, and Wang (`arXiv:2608.06923`) require either
compactness of both $\mathcal{X}$ and $\Xi$ or an explicit integrable bound $M_\Psi(t)$ on
`secondStageOp`:

1. **Unbounded $\Xi = \mathbb{R}^2$, compact $\mathcal{X} = [-1, 1]^2$**:
   With $\overline{\mathcal{Y}} = [0, 1]^2$,
   $\mathcal{Y}(t, \xi) = \{(u\,\mathrm{clamp}_{[0,1]}(\xi_1), u) : u \in [0, 1]\}$,
   $R = 0$, $F(t, \xi, \mathbf{x}, \mathbf{y}) = \mathbf{y} - (\xi_0, 0)$, and
   $\Phi(t, \xi, \mathbf{x}, \mathbf{y}) = -\frac{1}{2}\mathbf{y}$, all hypotheses of
   Theorem 2, Lemma 5, and Theorem 6 (apart from compactness of $\Xi$ and finite $M_\Psi$) hold,
   yet $M_\Psi$ is unbounded, global mixed $1/2$-Hölder continuity of `pathSpaceSol` fails, and
   no uniform transfer constant $C_T$ holds across constant path laws $\xi_\alpha \equiv (M, 0)$
   and $\xi_\beta \equiv (M, 1/M)$ as $M \to \infty$.
2. **Compact $\Xi = \{0\} \times [0, 1]$, unbounded $\mathcal{X} = \mathbb{R}^2$**:
   Keeping $R$, $\Phi$, $\mathcal{Y}$, and $\overline{\mathcal{Y}}$ and setting
   $F(t, \xi, \mathbf{x}, \mathbf{y}) = \mathbf{y} - (x_0, 0)$, all hypotheses of Theorem 2,
   Lemma 5, and Theorem 6 (apart from compactness of $\mathcal{X}$ and finite $M_\Psi$) hold,
   yet $M_\Psi$ is unbounded, global mixed $1/2$-Hölder continuity of `pathSpaceSol` fails, and
   no uniform transfer constant $C_T$ holds over initial states $(M, 0) \in \mathcal{X}$ and
   constant path laws $\xi_\alpha \equiv (0, 0)$, $\xi_\beta \equiv (0, 1/M)$ as $M \to \infty$.

## Main declarations

- Part 1: `X_cx1`, `YBar_cx1`, `clamp01`, `Y_cx1`, `R_cx1`, `F_cx1`, `Φ_cx1`, `Φ_cx1_def`,
  `isAdmissibleStateSet_X_cx1`, `isCompact_X_cx1`, `isAdmissibleResponseSet_Y_cx1`,
  `hasHausdorffLipschitz_Y_cx1`, `hasAssumptionA1_R_cx1`, `hasAssumptionA2_F_cx1`,
  `integrableOn_betaModulus_cx1`, `hasAssumptionA3_Φ_cx1`,
  `erratum_lem5_MPsi_unbounded_of_unbounded_Xi`,
  `erratum_lem5_holder_fails_of_unbounded_Xi`,
  `erratum_thm6_M_family_of_unbounded_Xi`,
  `erratum_thm6_uniform_bound_fails_of_unbounded_Xi`.
- Part 2: `Ξ_cx2`, `Ξ_cx2_def`, `X_cx2`, `F_cx2`, `isCompact_Ξ_cx2`, `nonempty_Ξ_cx2`,
  `isAdmissibleStateSet_X_cx2`, `isAdmissibleResponseSet_Y_cx2`,
  `hasHausdorffLipschitz_Y_cx2`, `hasAssumptionA1_R_cx2`, `hasAssumptionA2_F_cx2`,
  `hasAssumptionA3_Φ_cx2`,
  `erratum_lem5_MPsi_unbounded_of_unbounded_X`,
  `erratum_lem5_holder_fails_of_unbounded_X`,
  `erratum_thm6_M_family_of_unbounded_X`,
  `erratum_thm6_uniform_bound_fails_of_unbounded_X`.

## Source correspondence

- Section 2 (`ass:existence_first_stage`), Section 4.2 (`lem:second_stage_holder_history`),
  and Section 4.3 (`thm:transfer_stability_x`): local statement-discrepancy witnesses for omitting
  boundedness or compactness of $\Xi$ and $\mathcal{X}$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2608_06923

/-! ### Private Euclidean, Path, and Asymptotic Helpers -/

section Helpers

private lemma norm_sq_eucl2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_eucl2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg v), norm_sq_eucl2]

private lemma inner_eucl2 (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma coord_eq_inner_single (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) v = v i := by
  rw [inner_eucl2]
  fin_cases i <;> simp

private lemma abs_coord_le_norm_eucl2 (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma norm_toLp2_fst_zero (a : ℝ) : ‖WithLp.toLp 2 ![a, (0 : ℝ)]‖ = |a| := by
  rw [norm_eucl2]; simp [Real.sqrt_sq_eq_abs]

private lemma norm_toLp2_zero_snd (b : ℝ) : ‖WithLp.toLp 2 ![(0 : ℝ), b]‖ = |b| := by
  rw [norm_eucl2]; simp [Real.sqrt_sq_eq_abs]

private lemma continuousOn_toLp2 {α : Type*} [TopologicalSpace α] {s : Set α}
    {f g : α → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun a ↦ WithLp.toLp 2 ![f a, g a]) s := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).continuousOn.comp ?_ (mapsTo_univ _ _)
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

private lemma isCompact_box_eucl2 (a₀ b₀ a₁ b₁ : ℝ) :
    IsCompact {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ Icc a₀ b₀ ∧ v 1 ∈ Icc a₁ b₁} := by
  let e : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
  have himg :
      e '' Set.pi univ (fun i : Fin 2 ↦ if i = 0 then Icc a₀ b₀ else Icc a₁ b₁) =
        {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ Icc a₀ b₀ ∧ v 1 ∈ Icc a₁ b₁} := by
    ext v
    simp only [mem_image, Set.mem_pi, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨by simpa using hf 0 (mem_univ 0), by simpa using hf 1 (mem_univ 1)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨WithLp.ofLp v, fun i _ ↦ ?_, rfl⟩
      fin_cases i
      · simpa using h0
      · simpa using h1
  rw [← himg]
  refine (isCompact_univ_pi fun i ↦ ?_).image (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))
  fin_cases i <;> exact isCompact_Icc

private lemma convex_box_eucl2 (a₀ b₀ a₁ b₁ : ℝ) :
    Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | v 0 ∈ Icc a₀ b₀ ∧ v 1 ∈ Icc a₁ b₁} := by
  intro u hu v hv c d hc hd hcd
  exact ⟨by simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      convex_Icc a₀ b₀ hu.1 hv.1 hc hd hcd,
    by simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      convex_Icc a₁ b₁ hu.2 hv.2 hc hd hcd⟩

private lemma exists_large_M_mul_inv_add_sqrt_lt (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ C * (1 / M + Real.sqrt (1 / M)) < ε := by
  let K : ℝ := max C 0 + 1
  let M : ℝ := (2 * K / ε) ^ 2 + 1
  have hK : 0 < K := by positivity
  have hM1 : 1 ≤ M := by nlinarith [sq_nonneg (2 * K / ε)]
  have hM_pos : 0 < M := by linarith
  have hsqrt_le : Real.sqrt (1 / M) ≤ ε / (2 * K) := by
    have hsq : (2 * K / ε) ^ 2 ≤ M := by dsimp [M]; linarith
    calc Real.sqrt (1 / M)
        ≤ Real.sqrt (1 / (2 * K / ε) ^ 2) :=
          Real.sqrt_le_sqrt (one_div_le_one_div_of_le (by positivity) hsq)
      _ = ε / (2 * K) := by
          rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity), inv_div]
  have h1M_le : 1 / M ≤ Real.sqrt (1 / M) := by
    have h1M_le1 : 1 / M ≤ 1 := div_le_one_of_le₀ hM1 hM_pos.le
    calc 1 / M = Real.sqrt (1 / M) * Real.sqrt (1 / M) :=
          (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ 1 * Real.sqrt (1 / M) := mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_sqrt h1M_le1).trans_eq Real.sqrt_one) (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 / M) := one_mul _
  refine ⟨M, hM1, ?_⟩
  have hpos : 0 < 1 / M + Real.sqrt (1 / M) := by positivity
  calc C * (1 / M + Real.sqrt (1 / M))
      < K * (1 / M + Real.sqrt (1 / M)) :=
        mul_lt_mul_of_pos_right (by linarith [le_max_left C 0]) hpos
    _ ≤ K * (ε / (2 * K) + ε / (2 * K)) :=
        mul_le_mul_of_nonneg_left (add_le_add (h1M_le.trans hsqrt_le) hsqrt_le) hK.le
    _ = ε := by field_simp [hK.ne']; ring

private noncomputable def constPath {ℓ : ℕ} (T : ℝ) {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))}
    (v : EuclideanSpace ℝ (Fin ℓ)) (hv : v ∈ Ξ) : PathSpace T Ξ :=
  ⟨ContinuousMap.const (Icc (0 : ℝ) T) v, fun _ ↦ hv⟩

private lemma extendPath_constPath {ℓ : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} (v : EuclideanSpace ℝ (Fin ℓ)) (hv : v ∈ Ξ)
    (s : ℝ) : extendPath hT (constPath T v hv) s = v := by
  rw [extendPath_def]; rfl

private lemma dist_constPath {ℓ : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} (u v : EuclideanSpace ℝ (Fin ℓ))
    (hu : u ∈ Ξ) (hv : v ∈ Ξ) : dist (constPath T u hu) (constPath T v hv) = ‖u - v‖ := by
  rw [PathSpace.dist_eq]
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.dist_le (norm_nonneg _)]
    intro _
    exact (dist_eq_norm u v).le
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
    have hle := ContinuousMap.dist_apply_le_dist
      (f := (constPath T u hu).1) (g := (constPath T v hv).1) (⟨0, h0⟩ : Icc (0 : ℝ) T)
    simpa only [constPath, ContinuousMap.const_apply, dist_eq_norm] using hle

private lemma map_dirac_constPath {ℓ : ℕ} {T : ℝ}
    {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} {ξ : ℝ≥0 → Unit → EuclideanSpace ℝ (Fin ℓ)}
    {hξ_cont : ∀ ω, Continuous (fun t : Icc (0 : ℝ) T ↦ ξ t.1.toNNReal ω)}
    {hξ_mem : ∀ t ∈ Icc (0 : ℝ) T, ∀ ω, ξ t.toNNReal ω ∈ Ξ}
    {v : EuclideanSpace ℝ (Fin ℓ)} (hv : v ∈ Ξ) (hξ_eq : ∀ t ω, ξ t ω = v) :
    (Measure.dirac ()).map (pathOfContinuous ξ hξ_cont hξ_mem) =
      Measure.dirac (constPath T v hv) := by
  have hfn : pathOfContinuous ξ hξ_cont hξ_mem = fun _ ↦ constPath T v hv := by
    funext ω
    refine PathSpace.ext fun t ↦ ?_
    rw [pathOfContinuous_apply, hξ_eq]
    rfl
  rw [hfn, Measure.map_dirac' measurable_const]

private lemma wassersteinEDist_constPath {ℓ : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {Ξ : Set (EuclideanSpace ℝ (Fin ℓ))} (u v : EuclideanSpace ℝ (Fin ℓ))
    (hu : u ∈ Ξ) (hv : v ∈ Ξ) :
    TauCeti.wassersteinEDist 1
        (Measure.dirac (constPath T u hu)) (Measure.dirac (constPath T v hv)) =
      ENNReal.ofReal ‖u - v‖ := by
  rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, dist_constPath hT u v hu hv]

end Helpers

/-! ### Part 1 Definitions: Unbounded $\Xi = \mathbb{R}^2$, Compact $\mathcal{X} = [-1, 1]^2$ -/

section Part1Defs

/-- First-stage compact state set $\mathcal{X}_1 = [-1, 1]^2 \subset \mathbb{R}^2$. -/
def X_cx1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1}

/-- Definitional unfolding of `X_cx1`. -/
lemma X_cx1_def :
    X_cx1 = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1} := by rfl

/-- Membership characterization for `X_cx1`. -/
@[simp, grind =]
lemma mem_X_cx1_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ X_cx1 ↔ x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1 := by rfl

/-- Compact envelope $\overline{\mathcal{Y}}_1 = [0, 1]^2 \subset \mathbb{R}^2$. -/
def YBar_cx1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 1}

/-- Definitional unfolding of `YBar_cx1`. -/
lemma YBar_cx1_def :
    YBar_cx1 = {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 1} := by rfl

/-- Membership characterization for `YBar_cx1`. -/
@[simp, grind =]
lemma mem_YBar_cx1_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ YBar_cx1 ↔ y 0 ∈ Icc 0 1 ∧ y 1 ∈ Icc 0 1 := by rfl

/-- Metric clamping onto $[0, 1]$: $\mathrm{clamp}_{[0, 1]}(u) = \max(0, \min(1, u))$. -/
def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

/-- Definitional unfolding of `clamp01`. -/
lemma clamp01_def (u : ℝ) : clamp01 u = max 0 (min 1 u) := by rfl

lemma clamp01_nonneg (u : ℝ) : 0 ≤ clamp01 u := by rw [clamp01_def]; exact le_max_left _ _

lemma clamp01_le_one (u : ℝ) : clamp01 u ≤ 1 := by
  rw [clamp01_def]; exact max_le (by norm_num) (min_le_left _ _)

lemma clamp01_mem_Icc (u : ℝ) : clamp01 u ∈ Icc 0 1 :=
  ⟨clamp01_nonneg u, clamp01_le_one u⟩

lemma clamp01_of_mem_Icc {u : ℝ} (hu : u ∈ Icc 0 1) : clamp01 u = u := by
  rw [clamp01_def, min_eq_right hu.2, max_eq_right hu.1]

lemma abs_clamp01_sub_le (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  rw [clamp01_def, clamp01_def]
  simpa only [Real.dist_eq, GameTheory.unitIntervalProj_def, NNReal.coe_one, one_mul] using
    GameTheory.lipschitzWith_one_unitIntervalProj.dist_le_mul a b

/-- Second-stage moving feasible line segment
$\mathcal{Y}_1(t, \xi) = \{(u \cdot \mathrm{clamp}_{[0,1]}(\xi_1), u) : u \in [0, 1]\}$. -/
def Y_cx1 (_t : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun u : ℝ ↦ WithLp.toLp 2 ![u * clamp01 (ξ 1), u]) '' Icc 0 1

/-- Definitional unfolding of `Y_cx1`. -/
lemma Y_cx1_def :
    Y_cx1 = fun _ (ξ : EuclideanSpace ℝ (Fin 2)) ↦
      (fun u : ℝ ↦ WithLp.toLp 2 ![u * clamp01 (ξ 1), u]) '' Icc 0 1 := by rfl

/-- Membership characterization for `Y_cx1`. -/
@[simp, grind =]
lemma mem_Y_cx1_iff {t : ℝ} {ξ y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ Y_cx1 t ξ ↔ y 1 ∈ Icc 0 1 ∧ y 0 = y 1 * clamp01 (ξ 1) := by
  rw [Y_cx1_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨hu, rfl⟩
  · rintro ⟨hy1, hy0⟩
    refine ⟨y 1, hy1, ?_⟩
    ext i; fin_cases i
    · simpa using hy0.symm
    · rfl

/-- Zero history-integral operator $R_1 \equiv 0$. -/
def R_cx1 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0

/-- Definitional unfolding of `R_cx1`. -/
lemma R_cx1_def : R_cx1 = 0 := by rfl

/-- Evaluation of `R_cx1`. -/
@[simp, grind =]
lemma R_cx1_apply (t : ℝ) (ξ x y : EuclideanSpace ℝ (Fin 2)) : R_cx1 t ξ x y = 0 := by rfl

/-- Second-stage terminal operator $F_1(t, \xi, \mathbf{x}, \mathbf{y}) = \mathbf{y} - (\xi_0, 0)$.
-/
noncomputable def F_cx1 (_t : ℝ) (ξ _x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  y - WithLp.toLp 2 ![ξ 0, 0]

/-- Definitional unfolding of `F_cx1`. -/
lemma F_cx1_def :
    F_cx1 = fun _ (ξ _ y : EuclideanSpace ℝ (Fin 2)) ↦ y - WithLp.toLp 2 ![ξ 0, 0] := by rfl

/-- Evaluation of `F_cx1`. -/
@[simp, grind =]
lemma F_cx1_apply (t : ℝ) (ξ x y : EuclideanSpace ℝ (Fin 2)) :
    F_cx1 t ξ x y = y - WithLp.toLp 2 ![ξ 0, 0] := by rfl

/-- First-stage feedback operator $\Phi_1(t, \xi, \mathbf{x}, \mathbf{y}) = -\frac{1}{2}\mathbf{y}$.
-/
noncomputable def Φ_cx1 (_t : ℝ) (_ξ _x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  -(1 / 2 : ℝ) • y

/-- Definitional unfolding of `Φ_cx1`. -/
lemma Φ_cx1_def :
    Φ_cx1 = fun _ _ _ (y : EuclideanSpace ℝ (Fin 2)) ↦ -(1 / 2 : ℝ) • y := by rfl

/-- Evaluation of `Φ_cx1`. -/
@[simp, grind =]
lemma Φ_cx1_apply (t : ℝ) (ξ x y : EuclideanSpace ℝ (Fin 2)) :
    Φ_cx1 t ξ x y = -(1 / 2 : ℝ) • y := by rfl

/-- Exact second-stage vertical coordinate $u^*(M) = (1 + M^{-2})^{-1}$ for $1 \le M$. -/
noncomputable def uStar (M : ℝ) : ℝ := 1 / (1 + (1 / M) ^ 2)

/-- Exact second-stage solution $y_\beta(M) = (u^*(M)/M, u^*(M))$ for the perturbed path. -/
noncomputable def yBeta (M : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![uStar M * (1 / M), uStar M]

lemma uStar_def (M : ℝ) : uStar M = 1 / (1 + (1 / M) ^ 2) := by rfl
lemma yBeta_def (M : ℝ) : yBeta M = WithLp.toLp 2 ![uStar M * (1 / M), uStar M] := by rfl
lemma yBeta_apply_zero (M : ℝ) : yBeta M 0 = uStar M * (1 / M) := by rw [yBeta_def]; rfl
lemma yBeta_apply_one (M : ℝ) : yBeta M 1 = uStar M := by rw [yBeta_def]; rfl

end Part1Defs

/-! ### Shared Admissibility, Assumption, and Second-Stage Solver Helpers -/

section SharedHelpers

private lemma isAdmissibleResponseSet_Y_cx1_on (Ξ : Set (EuclideanSpace ℝ (Fin 2))) :
    IsAdmissibleResponseSet 1 Ξ Y_cx1 YBar_cx1 := by
  rw [isAdmissibleResponseSet_iff]
  refine ⟨isCompact_box_eucl2 0 1 0 1, ⟨0, by simp⟩, fun t _ ξ _ ↦ ?_⟩
  refine ⟨⟨0, by simp⟩, ?_, ?_, ?_⟩
  · rw [Y_cx1_def]
    exact (isCompact_Icc.image_of_continuousOn
      (continuousOn_toLp2 (continuousOn_id.mul continuousOn_const) continuousOn_id)).isClosed
  · intro u hu v hv a b ha hb hab
    rw [mem_Y_cx1_iff] at hu hv ⊢
    refine ⟨convex_Icc (0 : ℝ) 1 hu.1 hv.1 ha hb hab, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hu.2, hv.2]; ring
  · intro y hy
    rw [mem_Y_cx1_iff] at hy; rw [mem_YBar_cx1_iff]
    refine ⟨⟨?_, ?_⟩, hy.1⟩
    · rw [hy.2]; exact mul_nonneg hy.1.1 (clamp01_nonneg _)
    · rw [hy.2]; simpa only [one_mul] using
        mul_le_mul hy.1.2 (clamp01_le_one _) (clamp01_nonneg _) zero_le_one

private lemma hasHausdorffLipschitz_Y_cx1_on (Ξ : Set (EuclideanSpace ℝ (Fin 2))) :
    HasHausdorffLipschitz 1 Ξ Y_cx1 1 := by
  rw [hasHausdorffLipschitz_iff]
  refine ⟨zero_le_one, fun t _ ξ₁ _ ξ₂ _ ↦ ?_⟩
  rw [one_mul]
  have hhalf : ∀ (a b y : EuclideanSpace ℝ (Fin 2)),
      y ∈ Y_cx1 t a → ∃ z ∈ Y_cx1 t b, dist y z ≤ ‖a - b‖ := by
    intro a b y hy
    rw [mem_Y_cx1_iff] at hy
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![y 1 * clamp01 (b 1), y 1]
    refine ⟨z, mem_Y_cx1_iff.mpr ⟨hy.1, rfl⟩, ?_⟩
    rw [dist_eq_norm, norm_eucl2]
    have hdiff0 : (y - z) 0 = y 1 * (clamp01 (a 1) - clamp01 (b 1)) := by
      change y 0 - z 0 = _; rw [hy.2]; change y 1 * clamp01 (a 1) - y 1 * clamp01 (b 1) = _; ring
    have hdiff1 : (y - z) 1 = 0 := by change y 1 - y 1 = 0; ring
    rw [hdiff0, hdiff1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg hy.1.1]
    calc y 1 * |clamp01 (a 1) - clamp01 (b 1)|
        ≤ 1 * |clamp01 (a 1) - clamp01 (b 1)| := mul_le_mul_of_nonneg_right hy.1.2 (abs_nonneg _)
      _ = |clamp01 (a 1) - clamp01 (b 1)| := one_mul _
      _ ≤ |a 1 - b 1| := abs_clamp01_sub_le (a 1) (b 1)
      _ ≤ ‖a - b‖ := abs_coord_le_norm_eucl2 (a - b) 1
  exact hausdorffDist_le_of_mem_dist (norm_nonneg _) (hhalf ξ₁ ξ₂)
    fun z hz ↦ by simpa only [dist_comm, norm_sub_rev] using hhalf ξ₂ ξ₁ z hz

private lemma hasAssumptionA1_R_cx1_on (Ξ : Set (EuclideanSpace ℝ (Fin 2))) :
    HasAssumptionA1 1 Ξ YBar_cx1 R_cx1 (fun _ ↦ 0) := by
  rw [hasAssumptionA1_iff]
  exact ⟨continuousOn_const, fun _ _ _ _ _ _ _ _ _ ↦ by simp,
    fun K _ ↦ ⟨fun _ ↦ 0, integrableOn_zero, fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp⟩,
    integrableOn_zero, fun _ _ ↦ le_rfl, fun _ _ _ _ _ _ _ _ _ _ ↦ by simp⟩

private lemma hasAssumptionA3_Φ_cx1_on {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ξ : Set (EuclideanSpace ℝ (Fin 2))) (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) :
    HasAssumptionA3 P 1 Ξ Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) ξ := by
  rw [hasAssumptionA3_iff]
  refine ⟨?_, integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ _ ↦ by norm_num, ?_, fun _ _ _ _ ↦ ⟨le_rfl, by simp⟩,
    Eventually.of_forall fun _ ↦ integrable_zero _ _ P, ?_⟩
  · have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ Φ_cx1 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
      simp only [Φ_cx1_apply]
      have h3 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ p.2.2.2) :=
        continuous_snd.comp (continuous_snd.comp continuous_snd)
      exact h3.const_smul (-(1 / 2 : ℝ))
    exact hcont.continuousOn
  · intro t _ ξ₁ _ ξ₂ _ x₁ x₂ y₁ y₂
    rw [Φ_cx1_apply, Φ_cx1_apply, ← smul_sub, norm_smul, norm_neg,
      Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_nonneg (ξ₁ - ξ₂), norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
  · simpa only [integral_zero] using integrableOn_zero

private lemma measurableSet_graph_const_cx1 {Ω : Type*} [MeasurableSpace Ω]
    (c : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet {p : (Icc (0 : ℝ) 1 × Ω) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ Y_cx1 p.1.1.1 c} := by
  have heq : {p : (Icc (0 : ℝ) 1 × Ω) × EuclideanSpace ℝ (Fin 2) | p.2 ∈ Y_cx1 p.1.1.1 c} =
      {p | p.2 1 ∈ Icc (0 : ℝ) 1} ∩ {p | p.2 0 = p.2 1 * clamp01 (c 1)} := by
    ext p; simp [mem_Y_cx1_iff]
  rw [heq]
  have hm0 : Measurable (fun p : (Icc (0 : ℝ) 1 × Ω) × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_snd
  have hm1 : Measurable (fun p : (Icc (0 : ℝ) 1 × Ω) × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_snd
  exact (measurableSet_Icc.preimage hm1).inter (measurableSet_eq_fun hm0 (hm1.mul measurable_const))

private lemma uStar_mem_Icc {M : ℝ} (hM : 1 ≤ M) : uStar M ∈ Icc (1 / 2 : ℝ) 1 := by
  have hM_pos : 0 < M := by linarith
  have hsq_pos : 0 < (1 / M) ^ 2 := by positivity
  have hsq_le : (1 / M) ^ 2 ≤ 1 := by
    rw [one_div, inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hM)
  have hden_pos : 0 < 1 + (1 / M) ^ 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [uStar_def, one_div, one_div]; exact inv_anti₀ hden_pos (by linarith)
  · rw [uStar_def, div_le_one hden_pos]; linarith

private lemma yBeta_mem_YBar {M : ℝ} (hM : 1 ≤ M) : yBeta M ∈ YBar_cx1 := by
  have hM_pos : 0 < M := by linarith
  have hu := uStar_mem_Icc hM
  have hu01 : uStar M ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  rw [mem_YBar_cx1_iff, yBeta_apply_zero, yBeta_apply_one]
  refine ⟨⟨mul_nonneg hu01.1 (by positivity), ?_⟩, hu01⟩
  simpa only [mul_one] using
    mul_le_mul hu01.2 (div_le_one_of_le₀ hM hM_pos.le) (by positivity) zero_le_one

private lemma isVISol_zero_of_snd_zero {t a : ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ1 : ξ 1 = 0) :
    GameTheory.IsVariationalInequalitySol (Y_cx1 t ξ) (fun y ↦ y - WithLp.toLp 2 ![a, 0]) 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff, mem_Y_cx1_iff]
  refine ⟨⟨⟨le_rfl, zero_le_one⟩, by simp⟩, fun z hz ↦ ?_⟩
  rw [mem_Y_cx1_iff] at hz
  have hz0 : z 0 = 0 := by rw [hz.2, hξ1, clamp01_of_mem_Icc ⟨le_rfl, zero_le_one⟩, mul_zero]
  rw [inner_eucl2]
  change (0 - a) * (z 0 - 0) + (0 - 0) * (z 1 - 0) ≥ 0
  rw [hz0]; ring_nf; exact le_rfl

private lemma isVISol_yBeta {M : ℝ} (hM : 1 ≤ M) {t : ℝ} {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ1 : ξ 1 = 1 / M) :
    GameTheory.IsVariationalInequalitySol (Y_cx1 t ξ)
      (fun y ↦ y - WithLp.toLp 2 ![M, 0]) (yBeta M) := by
  have hM_pos : 0 < M := by linarith
  have hu := uStar_mem_Icc hM
  have h1M : 1 / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hM hM_pos.le⟩
  have hclamp : clamp01 (ξ 1) = 1 / M := by rw [hξ1, clamp01_of_mem_Icc h1M]
  rw [GameTheory.isVariationalInequalitySol_iff, mem_Y_cx1_iff, yBeta_apply_zero, yBeta_apply_one,
    hclamp]
  refine ⟨⟨⟨by linarith [hu.1], hu.2⟩, rfl⟩, fun z hz ↦ ?_⟩
  rw [mem_Y_cx1_iff] at hz; rw [inner_eucl2]
  change (yBeta M 0 - M) * (z 0 - yBeta M 0) + (yBeta M 1 - 0) * (z 1 - yBeta M 1) ≥ 0
  rw [yBeta_apply_zero, yBeta_apply_one, hz.2, hclamp]
  have hden_ne : 1 + (1 / M) ^ 2 ≠ 0 := by positivity
  have hid : (uStar M * (1 / M) - M) * (z 1 * (1 / M) - uStar M * (1 / M)) +
      (uStar M - 0) * (z 1 - uStar M) =
      (z 1 - uStar M) * (uStar M * (1 + (1 / M) ^ 2) - 1) := by
    field_simp [hM_pos.ne']; ring
  have hzero : uStar M * (1 + (1 / M) ^ 2) - 1 = 0 := by
    rw [uStar_def]; field_simp [hden_ne]; ring
  rw [hid, hzero, mul_zero]

private lemma isStronglyMonotone_sub_const (K : Set (EuclideanSpace ℝ (Fin 2))) (a : ℝ) :
    GameTheory.IsStronglyMonotoneOperatorOn K 1
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - WithLp.toLp 2 ![a, 0]) := by
  intro u _ v _
  rw [show (u - WithLp.toLp 2 ![a, 0]) - (v - WithLp.toLp 2 ![a, 0]) = u - v by abel,
    real_inner_self_eq_norm_sq, one_mul]

private lemma eq_pathSpaceSol_const_cx1 {Ξ : Set (EuclideanSpace ℝ (Fin 2))}
    {F' : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {t a : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ Ξ)
    {x y₀ : EuclideanSpace ℝ (Fin 2)}
    (hF : ∀ y, F' t v x y = y - WithLp.toLp 2 ![a, 0])
    (hvi : GameTheory.IsVariationalInequalitySol (Y_cx1 t v)
      (fun y ↦ y - WithLp.toLp 2 ![a, 0]) y₀) :
    pathSpaceSol zero_le_one R_cx1 F' Y_cx1 t (constPath 1 v hv) x = y₀ := by
  rw [pathSpaceSol_def]; symm
  have hfn : secondStageOp R_cx1 F' t (extendPath zero_le_one (constPath 1 v hv)) x =
      fun y ↦ y - WithLp.toLp 2 ![a, 0] := by
    funext y
    rw [secondStageOp_def]
    simp only [R_cx1_apply, intervalIntegral.integral_zero, zero_add]
    rw [extendPath_constPath, hF]
  have hsol : IsSecondStageVISol R_cx1 F' Y_cx1 t
      (extendPath zero_le_one (constPath 1 v hv)) x y₀ := by
    rw [isSecondStageVISol_def, extendPath_constPath, hfn]
    exact hvi
  refine eq_secondStageSol_of_existsUnique ⟨y₀, hsol, fun z hz ↦ ?_⟩ hsol
  dsimp only at hz
  rw [isSecondStageVISol_def, extendPath_constPath, hfn] at hz
  exact GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    ((isStronglyMonotone_sub_const (Y_cx1 t v) a).isStrictlyMonotoneOperatorOn zero_lt_one) hz hvi

end SharedHelpers

/-! ### Part 1 Theorems and Explicit $M$-Indexed Counterexample Family -/

section Part1Theorems

/-- `X_cx1` is compact. -/
theorem isCompact_X_cx1 : IsCompact X_cx1 := isCompact_box_eucl2 (-1) 1 (-1) 1

/-- `X_cx1` is an admissible first-stage state set (nonempty, closed, convex). -/
theorem isAdmissibleStateSet_X_cx1 : IsAdmissibleStateSet X_cx1 := by
  rw [isAdmissibleStateSet_iff]
  exact ⟨⟨0, by norm_num⟩, isCompact_X_cx1.isClosed, convex_box_eucl2 (-1) 1 (-1) 1⟩

/-- `Y_cx1` is an admissible response set on `[0, 1] × ℝ²` inside `YBar_cx1`. -/
theorem isAdmissibleResponseSet_Y_cx1 :
    IsAdmissibleResponseSet 1 (univ : Set (EuclideanSpace ℝ (Fin 2))) Y_cx1 YBar_cx1 :=
  isAdmissibleResponseSet_Y_cx1_on univ

/-- `Y_cx1` is Hausdorff-Lipschitz with constant `1` on `[0, 1] × ℝ²`. -/
theorem hasHausdorffLipschitz_Y_cx1 :
    HasHausdorffLipschitz 1 (univ : Set (EuclideanSpace ℝ (Fin 2))) Y_cx1 1 :=
  hasHausdorffLipschitz_Y_cx1_on univ

/-- `R_cx1` satisfies Assumption 1(A1) on `[0, 1] × ℝ²`. -/
theorem hasAssumptionA1_R_cx1 :
    HasAssumptionA1 1 (univ : Set (EuclideanSpace ℝ (Fin 2))) YBar_cx1 R_cx1 (fun _ ↦ 0) :=
  hasAssumptionA1_R_cx1_on univ

/-- `F_cx1` satisfies Assumption 1(A2) on `[0, 1] × ℝ²` with `ℓF ≡ 1` and `mF = 1`. -/
theorem hasAssumptionA2_F_cx1 :
    HasAssumptionA2 1 (univ : Set (EuclideanSpace ℝ (Fin 2))) F_cx1 (fun _ ↦ 1) 1 := by
  rw [hasAssumptionA2_iff]
  refine ⟨?_, integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ _ ↦ zero_le_one, zero_lt_one, ?_, ?_⟩
  · have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ F_cx1 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
      simp only [F_cx1_apply]
      have hξ0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ p.2.1 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (continuous_fst.comp continuous_snd)
      exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        ((continuousOn_toLp2 hξ0.continuousOn continuousOn_const).comp_continuous
          continuous_id (fun _ ↦ mem_univ _))
    exact hcont.continuousOn
  · intro t _ ξ₁ _ ξ₂ _ x₁ x₂ y₁ y₂
    rw [F_cx1_apply, F_cx1_apply, one_mul]
    have hdiff : (y₁ - WithLp.toLp 2 ![ξ₁ 0, 0]) - (y₂ - WithLp.toLp 2 ![ξ₂ 0, 0]) =
        (y₁ - y₂) - WithLp.toLp 2 ![ξ₁ 0 - ξ₂ 0, 0] := by
      ext i; fin_cases i
      · simp; ring
      · simp
    rw [hdiff]
    have hξ : ‖WithLp.toLp 2 ![ξ₁ 0 - ξ₂ 0, 0]‖ ≤ ‖ξ₁ - ξ₂‖ := by
      rw [norm_toLp2_fst_zero]; exact abs_coord_le_norm_eucl2 (ξ₁ - ξ₂) 0
    calc ‖(y₁ - y₂) - WithLp.toLp 2 ![ξ₁ 0 - ξ₂ 0, 0]‖
        ≤ ‖y₁ - y₂‖ + ‖WithLp.toLp 2 ![ξ₁ 0 - ξ₂ 0, 0]‖ := norm_sub_le _ _
      _ ≤ ‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by linarith [norm_nonneg (x₁ - x₂)]
  · intro t _ ξ _ x y₁ _ y₂ _
    dsimp only
    rw [F_cx1_apply, F_cx1_apply, show (y₁ - WithLp.toLp 2 ![ξ 0, 0]) -
      (y₂ - WithLp.toLp 2 ![ξ 0, 0]) = y₁ - y₂ by abel, real_inner_self_eq_norm_sq, one_mul]

/-- The composite Lipschitz weight `betaModulus` for Part 1 and Part 2 is integrable on `[0, 1]`.
-/
theorem integrableOn_betaModulus_cx1 :
    IntegrableOn (betaModulus (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 1) (Icc 0 1) := by
  have heq : betaModulus (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1 / 2) 1 = fun _ ↦ (1 / 2 : ℝ) := by
    funext t; rw [betaModulus_def, kappaY_def]; simp
  rw [heq]; exact integrableOn_const (hs := measure_Icc_lt_top.ne)

/-- `Φ_cx1` satisfies Assumption 1(A3) for every measure and process `ξ`. -/
theorem hasAssumptionA3_Φ_cx1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) :
    HasAssumptionA3 P 1 (univ : Set (EuclideanSpace ℝ (Fin 2)))
      Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) ξ :=
  hasAssumptionA3_Φ_cx1_on P univ ξ

/-- Constant path $\gamma_\alpha(M) \equiv (M, 0)$ in `PathSpace 1 univ`. -/
noncomputable def pathAlpha1 (M : ℝ) : PathSpace 1 (univ : Set (EuclideanSpace ℝ (Fin 2))) :=
  constPath 1 (WithLp.toLp 2 ![M, 0]) (mem_univ _)

/-- Definitional unfolding of `pathAlpha1`. -/
lemma pathAlpha1_def (M : ℝ) :
    pathAlpha1 M =
      ⟨ContinuousMap.const (Icc (0 : ℝ) 1) (WithLp.toLp 2 ![M, 0]),
        fun _ ↦ mem_univ _⟩ := by rfl

private lemma pathAlpha1_eq_constPath (M : ℝ) :
    pathAlpha1 M = constPath 1 (WithLp.toLp 2 ![M, 0]) (mem_univ _) := by
  rw [pathAlpha1_def]; rfl

/-- Constant path $\gamma_\beta(M) \equiv (M, 1/M)$ in `PathSpace 1 univ`. -/
noncomputable def pathBeta1 (M : ℝ) : PathSpace 1 (univ : Set (EuclideanSpace ℝ (Fin 2))) :=
  constPath 1 (WithLp.toLp 2 ![M, 1 / M]) (mem_univ _)

/-- Definitional unfolding of `pathBeta1`. -/
lemma pathBeta1_def (M : ℝ) :
    pathBeta1 M =
      ⟨ContinuousMap.const (Icc (0 : ℝ) 1) (WithLp.toLp 2 ![M, 1 / M]),
        fun _ ↦ mem_univ _⟩ := by rfl

private lemma pathBeta1_eq_constPath (M : ℝ) :
    pathBeta1 M = constPath 1 (WithLp.toLp 2 ![M, 1 / M]) (mem_univ _) := by
  rw [pathBeta1_def]; rfl

/-- Constant `Unit`-indexed process $\xi_\alpha(M) \equiv (M, 0)$. -/
noncomputable def procAlpha1 (M : ℝ) : ℝ≥0 → Unit → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ ↦ WithLp.toLp 2 ![M, 0]

/-- Definitional unfolding of `procAlpha1`. -/
lemma procAlpha1_def (M : ℝ) :
    procAlpha1 M = fun _ _ ↦ WithLp.toLp 2 ![M, 0] := by rfl

/-- Evaluation of `procAlpha1`. -/
@[simp, grind =]
lemma procAlpha1_apply (M : ℝ) (t : ℝ≥0) (ω : Unit) :
    procAlpha1 M t ω = WithLp.toLp 2 ![M, 0] := by
  rw [procAlpha1_def]

/-- Constant `Unit`-indexed process $\xi_\beta(M) \equiv (M, 1/M)$. -/
noncomputable def procBeta1 (M : ℝ) : ℝ≥0 → Unit → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ ↦ WithLp.toLp 2 ![M, 1 / M]

/-- Definitional unfolding of `procBeta1`. -/
lemma procBeta1_def (M : ℝ) :
    procBeta1 M = fun _ _ ↦ WithLp.toLp 2 ![M, 1 / M] := by rfl

/-- Evaluation of `procBeta1`. -/
@[simp, grind =]
lemma procBeta1_apply (M : ℝ) (t : ℝ≥0) (ω : Unit) :
    procBeta1 M t ω = WithLp.toLp 2 ![M, 1 / M] := by
  rw [procBeta1_def]

lemma dist_pathAlpha1_pathBeta1 {M : ℝ} (hM : 1 ≤ M) :
    dist (pathAlpha1 M) (pathBeta1 M) = 1 / M := by
  have hM_pos : 0 < M := by linarith
  rw [pathAlpha1_eq_constPath, pathBeta1_eq_constPath, dist_constPath zero_le_one]
  have hdiff : WithLp.toLp 2 ![M, (0 : ℝ)] - WithLp.toLp 2 ![M, 1 / M] =
      WithLp.toLp 2 ![(0 : ℝ), -(1 / M)] := by ext i; fin_cases i <;> simp
  rw [hdiff, norm_toLp2_zero_snd, abs_neg, abs_of_nonneg (by positivity)]

private lemma pathSpaceSol_cx1_alpha {M : ℝ} (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pathSpaceSol zero_le_one R_cx1 F_cx1 Y_cx1 t (pathAlpha1 M) x = 0 := by
  rw [pathAlpha1_eq_constPath]
  exact eq_pathSpaceSol_const_cx1 (mem_univ _) (fun y ↦ F_cx1_apply _ _ _ y)
    (isVISol_zero_of_snd_zero (a := M) (ξ := WithLp.toLp 2 ![M, 0]) (by rfl))

private lemma pathSpaceSol_cx1_beta {M : ℝ} (hM : 1 ≤ M) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    pathSpaceSol zero_le_one R_cx1 F_cx1 Y_cx1 t (pathBeta1 M) x = yBeta M := by
  rw [pathBeta1_eq_constPath]
  exact eq_pathSpaceSol_const_cx1 (mem_univ _) (fun y ↦ F_cx1_apply _ _ _ y)
    (isVISol_yBeta hM (ξ := WithLp.toLp 2 ![M, 1 / M]) (by rfl))

/-- **Counterexample (unbounded $\Xi$)**: $M_\Psi$ is unbounded over `PathSpace 1 univ`. -/
theorem erratum_lem5_MPsi_unbounded_of_unbounded_Xi :
    ¬ ∃ MPsi : ℝ, ∀ γ : PathSpace 1 (univ : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ x ∈ X_cx1, ∀ y ∈ YBar_cx1,
      ‖secondStageOp R_cx1 F_cx1 1 (extendPath zero_le_one γ) x y‖ ≤ MPsi := by
  rintro ⟨MPsi, hMPsi⟩
  let M : ℝ := max 1 (MPsi + 1)
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left 1 (MPsi + 1))
  have hbound := hMPsi (pathAlpha1 M) 0 (by simp) 0 (by simp)
  rw [secondStageOp_def] at hbound
  simp only [R_cx1_apply, intervalIntegral.integral_zero, zero_add, F_cx1_apply] at hbound
  rw [pathAlpha1_eq_constPath, extendPath_constPath, zero_sub, norm_neg,
    norm_toLp2_fst_zero] at hbound
  have hcoord : (WithLp.toLp 2 ![M, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0 = M := rfl
  rw [hcoord, abs_of_nonneg hM_nn] at hbound
  linarith [le_max_right (1 : ℝ) (MPsi + 1)]

/-- **Counterexample (unbounded $\Xi$)**: global mixed $1/2$-Hölder continuity of
`pathSpaceSol` fails on `PathSpace 1 univ`. -/
theorem erratum_lem5_holder_fails_of_unbounded_Xi :
    ¬ ∃ C : ℝ, ∀ γ₁ γ₂ : PathSpace 1 (univ : Set (EuclideanSpace ℝ (Fin 2))),
      ‖pathSpaceSol zero_le_one R_cx1 F_cx1 Y_cx1 1 γ₁ 0 -
          pathSpaceSol zero_le_one R_cx1 F_cx1 Y_cx1 1 γ₂ 0‖ ≤
        C * (dist γ₁ γ₂ + Real.sqrt (dist γ₁ γ₂)) := by
  rintro ⟨C, hC⟩
  obtain ⟨M, hM1, hlt⟩ := exists_large_M_mul_inv_add_sqrt_lt C (by norm_num : (0 : ℝ) < 1 / 2)
  have hbound := hC (pathAlpha1 M) (pathBeta1 M)
  rw [pathSpaceSol_cx1_alpha, pathSpaceSol_cx1_beta hM1, zero_sub, norm_neg,
    dist_pathAlpha1_pathBeta1 hM1] at hbound
  have hu := uStar_mem_Icc hM1
  have hleft : (1 / 2 : ℝ) ≤ ‖yBeta M‖ :=
    hu.1.trans ((abs_of_nonneg (by linarith [hu.1])).symm.le.trans
      (abs_coord_le_norm_eucl2 (yBeta M) 1))
  linarith

private lemma isClosedLoopDSVISol_cx1_alpha (M : ℝ) :
    IsClosedLoopDSVISol (Measure.dirac ()) 1 X_cx1 isAdmissibleStateSet_X_cx1
      R_cx1 F_cx1 Φ_cx1 Y_cx1 (procAlpha1 M) 0 (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  rw [isClosedLoopDSVISol_iff]; dsimp only
  have hproj : GameTheory.hilbertProjection X_cx1 isAdmissibleStateSet_X_cx1.nonempty
      isAdmissibleStateSet_X_cx1.isClosed.isComplete isAdmissibleStateSet_X_cx1.convex 0 = 0 :=
    GameTheory.hilbertProjection_eq_self isAdmissibleStateSet_X_cx1.nonempty
      isAdmissibleStateSet_X_cx1.isClosed.isComplete isAdmissibleStateSet_X_cx1.convex (by simp)
  have hrhs0 : ∀ s : ℝ, GameTheory.hilbertProjection X_cx1 isAdmissibleStateSet_X_cx1.nonempty
      isAdmissibleStateSet_X_cx1.isClosed.isComplete isAdmissibleStateSet_X_cx1.convex
      (0 - ∫ ω, Φ_cx1 s ((procAlpha1 M) s.toNNReal ω) 0 0 ∂Measure.dirac ()) - 0 = 0 :=
    fun s ↦ by
      have hint : ∫ ω, Φ_cx1 s ((procAlpha1 M) s.toNNReal ω) 0 0
          ∂Measure.dirac () = 0 := by simp [Φ_cx1_apply]
      rw [hint, sub_zero, sub_zero, hproj]
  have hx_ac :
      AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 2))) 0 1 :=
    LipschitzOnWith.absolutelyContinuousOnInterval
      (LipschitzWith.const (0 : EuclideanSpace ℝ (Fin 2))).lipschitzOnWith
  refine ⟨hx_ac, fun _ _ ↦ by simp, rfl,
    Eventually.of_forall fun _ ↦ integrable_dirac (by norm_num), ?_, ?_, ?_⟩
  · exact (integrableOn_zero (μ := volume) (s := Icc (0 : ℝ) 1)).congr_fun
      (fun s _ ↦ (hrhs0 s).symm) measurableSet_Icc
  · intro t _
    have hcongr : EqOn (fun s ↦ GameTheory.hilbertProjection X_cx1
        isAdmissibleStateSet_X_cx1.nonempty isAdmissibleStateSet_X_cx1.isClosed.isComplete
        isAdmissibleStateSet_X_cx1.convex
        (0 - ∫ ω, Φ_cx1 s ((procAlpha1 M) s.toNNReal ω) 0 0
          ∂Measure.dirac ()) - 0)
        (fun _ ↦ 0) (uIcc 0 t) := fun s _ ↦ hrhs0 s
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, add_zero]
  · refine fun t _ ↦ Eventually.of_forall fun ω ↦ ?_
    have hfn : secondStageOp R_cx1 F_cx1 t (historyPath (procAlpha1 M) t ω) 0 =
        fun y ↦ y - WithLp.toLp 2 ![M, 0] := by
      funext y
      rw [secondStageOp_def]
      simp only [R_cx1_apply, intervalIntegral.integral_zero, zero_add, F_cx1_apply,
        historyPath_apply_self, procAlpha1_apply, Matrix.cons_val_zero]
    rw [isSecondStageVISol_def, historyPath_apply_self, procAlpha1_apply, hfn]
    exact isVISol_zero_of_snd_zero (a := M) (ξ := WithLp.toLp 2 ![M, 0]) (by rfl)

private lemma isClosedLoopDSVISol_cx1_beta {M : ℝ} (hM : 1 ≤ M) :
    IsClosedLoopDSVISol (Measure.dirac ()) 1 X_cx1 isAdmissibleStateSet_X_cx1
      R_cx1 F_cx1 Φ_cx1 Y_cx1 (procBeta1 M) 0
      (fun t ↦ (t / 2) • yBeta M) (fun _ _ ↦ yBeta M) := by
  rw [isClosedLoopDSVISol_iff]; dsimp only
  have hyB := yBeta_mem_YBar hM
  rw [mem_YBar_cx1_iff] at hyB
  have hx_mem : ∀ t ∈ Icc (0 : ℝ) 1, (t / 2) • yBeta M ∈ X_cx1 := by
    intro t ht; rw [mem_X_cx1_iff]; simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨⟨by nlinarith [ht.1, hyB.1.1], ?_⟩, ⟨by nlinarith [ht.1, hyB.2.1], ?_⟩⟩
    · calc t / 2 * yBeta M 0 ≤ (1 / 2) * 1 :=
            mul_le_mul (by linarith [ht.2]) hyB.1.2 hyB.1.1 (by norm_num)
        _ ≤ 1 := by norm_num
    · calc t / 2 * yBeta M 1 ≤ (1 / 2) * 1 :=
            mul_le_mul (by linarith [ht.2]) hyB.2.2 hyB.2.1 (by norm_num)
        _ ≤ 1 := by norm_num
  have hrhs_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      GameTheory.hilbertProjection X_cx1 isAdmissibleStateSet_X_cx1.nonempty
        isAdmissibleStateSet_X_cx1.isClosed.isComplete isAdmissibleStateSet_X_cx1.convex
        ((t / 2) • yBeta M - ∫ ω, Φ_cx1 t ((procBeta1 M) t.toNNReal ω) ((t / 2) • yBeta M)
          (yBeta M) ∂Measure.dirac ()) - (t / 2) • yBeta M = (1 / 2 : ℝ) • yBeta M := by
    intro t ht
    have hint : ∫ ω, Φ_cx1 t ((procBeta1 M) t.toNNReal ω) ((t / 2) • yBeta M) (yBeta M)
        ∂Measure.dirac () = -(1 / 2 : ℝ) • yBeta M := by simp [Φ_cx1_apply]
    have hsum_mem : (t / 2) • yBeta M - (-(1 / 2 : ℝ) • yBeta M) ∈ X_cx1 := by
      rw [mem_X_cx1_iff]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_mul]
      refine ⟨⟨by nlinarith [ht.1, hyB.1.1], ?_⟩, ⟨by nlinarith [ht.1, hyB.2.1], ?_⟩⟩
      · calc t / 2 * yBeta M 0 - -(1 / 2 * yBeta M 0) = ((t + 1) / 2) * yBeta M 0 := by ring
          _ ≤ 1 * 1 := mul_le_mul (by linarith [ht.2]) hyB.1.2 hyB.1.1 zero_le_one
          _ = 1 := one_mul 1
      · calc t / 2 * yBeta M 1 - -(1 / 2 * yBeta M 1) = ((t + 1) / 2) * yBeta M 1 := by ring
          _ ≤ 1 * 1 := mul_le_mul (by linarith [ht.2]) hyB.2.2 hyB.2.1 zero_le_one
          _ = 1 := one_mul 1
    rw [hint, GameTheory.hilbertProjection_eq_self isAdmissibleStateSet_X_cx1.nonempty
      isAdmissibleStateSet_X_cx1.isClosed.isComplete isAdmissibleStateSet_X_cx1.convex hsum_mem,
      sub_sub_cancel_left, ← neg_smul, neg_neg]
  have hx_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ (t / 2) • yBeta M) 0 1 := by
    have hlip : LipschitzWith (‖(1 / 2 : ℝ) • yBeta M‖₊) (fun t : ℝ ↦ (t / 2) • yBeta M) := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
      have hdiff : (t₁ / 2) • yBeta M - (t₂ / 2) • yBeta M =
          (t₁ - t₂) • ((1 / 2 : ℝ) • yBeta M) := by
        rw [div_eq_mul_one_div t₁, div_eq_mul_one_div t₂, mul_smul, mul_smul, ← sub_smul]
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, ← Real.dist_eq, coe_nnNorm, mul_comm]
    exact hlip.lipschitzOnWith.absolutelyContinuousOnInterval
  refine ⟨hx_ac, hx_mem, by simp,
    Eventually.of_forall fun _ ↦ integrable_dirac (by norm_num), ?_, ?_, ?_⟩
  · exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).congr_fun
      (fun t ht ↦ (hrhs_eq t ht).symm) measurableSet_Icc
  · intro t ht; rw [zero_add]
    have hcongr : EqOn (fun s ↦ GameTheory.hilbertProjection X_cx1
        isAdmissibleStateSet_X_cx1.nonempty isAdmissibleStateSet_X_cx1.isClosed.isComplete
        isAdmissibleStateSet_X_cx1.convex
        ((s / 2) • yBeta M - ∫ ω, Φ_cx1 s ((procBeta1 M) s.toNNReal ω) ((s / 2) • yBeta M)
          (yBeta M) ∂Measure.dirac ()) - (s / 2) • yBeta M)
        (fun _ ↦ (1 / 2 : ℝ) • yBeta M) (uIcc 0 t) := fun s hs ↦
      hrhs_eq s (by rw [uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_smul, mul_one_div]
  · refine fun t _ ↦ Eventually.of_forall fun ω ↦ ?_
    have hfn : secondStageOp R_cx1 F_cx1 t (historyPath (procBeta1 M) t ω)
        ((t / 2) • yBeta M) = fun y ↦ y - WithLp.toLp 2 ![M, 0] := by
      funext y
      rw [secondStageOp_def]
      simp only [R_cx1_apply, intervalIntegral.integral_zero, zero_add, F_cx1_apply,
        historyPath_apply_self, procBeta1_apply, Matrix.cons_val_zero]
    rw [isSecondStageVISol_def, historyPath_apply_self, procBeta1_apply, hfn]
    exact isVISol_yBeta hM (ξ := WithLp.toLp 2 ![M, 1 / M]) (by rfl)

/-- Explicit $M$-indexed witness family for unbounded $\Xi$ (`1 ≤ M`): all well-posedness and
`HasHausdorffLipschitz` hypotheses hold at `x0 = 0` on `Measure.dirac ()`, `w = 1 / M`, and the
solutions `x_α ≡ 0` and `x_β t = (t / 2) • yBeta M` satisfy `1 / 4 ≤ ⨆ t, ‖x_α t - x_β t‖`. -/
theorem erratum_thm6_M_family_of_unbounded_Xi {M : ℝ} (hM : 1 ≤ M) :
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) := ⊤
    let hξ_mem_α : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, procAlpha1 M t.toNNReal ω ∈ (univ : Set _) :=
      fun _ _ _ ↦ mem_univ _
    let hξ_cont_α : ∀ ω, Continuous (fun t : Icc (0 : ℝ) 1 ↦ procAlpha1 M t.1.toNNReal ω) :=
      fun _ ↦ by simp only [procAlpha1_apply]; exact continuous_const
    let hξ_mem_β : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, procBeta1 M t.toNNReal ω ∈ (univ : Set _) :=
      fun _ _ _ ↦ mem_univ _
    let hξ_cont_β : ∀ ω, Continuous (fun t : Icc (0 : ℝ) 1 ↦ procBeta1 M t.1.toNNReal ω) :=
      fun _ ↦ by simp only [procBeta1_apply]; exact continuous_const
    let μ_α := P.map (pathOfContinuous (procAlpha1 M) hξ_cont_α hξ_mem_α)
    let μ_β := P.map (pathOfContinuous (procBeta1 M) hξ_cont_β hξ_mem_β)
    IsProgressive ℱ (procAlpha1 M) ∧ IsProgressive ℱ (procBeta1 M) ∧
      HasAssumptionA3 P 1 univ Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) (procAlpha1 M) ∧
      HasAssumptionA3 P 1 univ Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) (procBeta1 M) ∧
      MeasurableSet {p : (Icc (0 : ℝ) 1 × Unit) × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ Y_cx1 p.1.1.1 (procAlpha1 M p.1.1.1.toNNReal p.1.2)} ∧
      MeasurableSet {p : (Icc (0 : ℝ) 1 × Unit) × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ Y_cx1 p.1.1.1 (procBeta1 M p.1.1.1.toNNReal p.1.2)} ∧
      TauCeti.wassersteinEDist 1 μ_α μ_β = ENNReal.ofReal (1 / M) ∧
      TauCeti.wassersteinEDist 1 μ_α μ_β ≠ ⊤ ∧
      (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal = 1 / M ∧
      IsClosedLoopDSVISol P 1 X_cx1 isAdmissibleStateSet_X_cx1
        R_cx1 F_cx1 Φ_cx1 Y_cx1 (procAlpha1 M) 0 (fun _ ↦ 0) (fun _ _ ↦ 0) ∧
      IsClosedLoopDSVISol P 1 X_cx1 isAdmissibleStateSet_X_cx1
        R_cx1 F_cx1 Φ_cx1 Y_cx1 (procBeta1 M) 0
        (fun t ↦ (t / 2) • yBeta M) (fun _ _ ↦ yBeta M) ∧
      (1 / 4 : ℝ) ≤ ⨆ t : Icc (0 : ℝ) 1, ‖(0 : EuclideanSpace ℝ (Fin 2)) - (t.1 / 2) • yBeta M‖
    := by
  intro P ℱ hξ_mem_α hξ_cont_α hξ_mem_β hξ_cont_β μ_α μ_β
  have hM_pos : 0 < M := by linarith
  have hξ_α : IsProgressive ℱ (procAlpha1 M) :=
    fun _ ↦ by rw [procAlpha1_def]; exact measurable_const
  have hξ_β : IsProgressive ℱ (procBeta1 M) :=
    fun _ ↦ by rw [procBeta1_def]; exact measurable_const
  have hw_eq : TauCeti.wassersteinEDist 1 μ_α μ_β = ENNReal.ofReal (1 / M) := by
    dsimp only [μ_α, μ_β]
    rw [map_dirac_constPath (mem_univ _) (fun _ _ ↦ procAlpha1_apply M _ _),
      map_dirac_constPath (mem_univ _) (fun _ _ ↦ procBeta1_apply M _ _),
      wassersteinEDist_constPath zero_le_one]
    have hdiff : WithLp.toLp 2 ![M, (0 : ℝ)] - WithLp.toLp 2 ![M, 1 / M] =
        WithLp.toLp 2 ![(0 : ℝ), -(1 / M)] := by ext i; fin_cases i <;> simp
    rw [hdiff, norm_toLp2_zero_snd, abs_neg, abs_of_nonneg (by positivity)]
  have hbdd : BddAbove (range fun t : Icc (0 : ℝ) 1 ↦
      ‖(0 : EuclideanSpace ℝ (Fin 2)) - (t.1 / 2) • yBeta M‖) := by
    refine ⟨‖yBeta M‖, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith [t.2.1])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.2])
  have h14 : (1 / 4 : ℝ) ≤ ⨆ t : Icc (0 : ℝ) 1,
      ‖(0 : EuclideanSpace ℝ (Fin 2)) - (t.1 / 2) • yBeta M‖ := by
    have hu := uStar_mem_Icc hM
    have hval : (1 / 4 : ℝ) ≤ ‖(0 : EuclideanSpace ℝ (Fin 2)) - ((1 : ℝ) / 2) • yBeta M‖ := by
      rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hy1 : (1 / 2 : ℝ) ≤ ‖yBeta M‖ :=
        hu.1.trans ((abs_of_nonneg (by linarith [hu.1])).symm.le.trans
          (abs_coord_le_norm_eucl2 (yBeta M) 1))
      linarith
    exact hval.trans (le_ciSup hbdd ⟨1, zero_le_one, le_rfl⟩)
  refine ⟨hξ_α, hξ_β, hasAssumptionA3_Φ_cx1 P _, hasAssumptionA3_Φ_cx1 P _,
    measurableSet_graph_const_cx1 _, measurableSet_graph_const_cx1 _,
    hw_eq, hw_eq ▸ ENNReal.ofReal_ne_top, ?_,
    isClosedLoopDSVISol_cx1_alpha M, isClosedLoopDSVISol_cx1_beta hM, h14⟩
  rw [hw_eq, ENNReal.toReal_ofReal (by positivity)]

/-- **Counterexample (unbounded $\Xi$)**: no uniform transfer constant `CT : ℝ` can hold over
all admissible processes satisfying the closed-loop well-posedness and `HasHausdorffLipschitz`
hypotheses when $\Xi$ is unbounded (even when $\mathcal{X}$ is compact). -/
theorem erratum_thm6_uniform_bound_fails_of_unbounded_Xi :
    ¬ ∃ CT : ℝ,
      ∀ {Ω_α Ω_β : Type} [MeasurableSpace Ω_α] [MeasurableSpace Ω_β]
        (P_α : Measure Ω_α) (P_β : Measure Ω_β)
        [IsProbabilityMeasure P_α] [IsProbabilityMeasure P_β]
        {ℱ_α : Filtration ℝ≥0 ‹_›} {ℱ_β : Filtration ℝ≥0 ‹_›}
        {ξ_α : ℝ≥0 → Ω_α → EuclideanSpace ℝ (Fin 2)}
        {ξ_β : ℝ≥0 → Ω_β → EuclideanSpace ℝ (Fin 2)}
        (hξ_α : IsProgressive ℱ_α ξ_α)
        (hξ_mem_α : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, ξ_α t.toNNReal ω ∈ (univ : Set _))
        (hξ_cont_α : ∀ ω, Continuous (fun t : Icc (0 : ℝ) 1 ↦ ξ_α t.1.toNNReal ω))
        (hξ_β : IsProgressive ℱ_β ξ_β)
        (hξ_mem_β : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, ξ_β t.toNNReal ω ∈ (univ : Set _))
        (hξ_cont_β : ∀ ω, Continuous (fun t : Icc (0 : ℝ) 1 ↦ ξ_β t.1.toNNReal ω)),
        HasAssumptionA3 P_α 1 univ Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) ξ_α →
        HasAssumptionA3 P_β 1 univ Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) ξ_β →
        MeasurableSet {p : (Icc (0 : ℝ) 1 × Ω_α) × EuclideanSpace ℝ (Fin 2) |
          p.2 ∈ Y_cx1 p.1.1.1 (ξ_α p.1.1.1.toNNReal p.1.2)} →
        MeasurableSet {p : (Icc (0 : ℝ) 1 × Ω_β) × EuclideanSpace ℝ (Fin 2) |
          p.2 ∈ Y_cx1 p.1.1.1 (ξ_β p.1.1.1.toNNReal p.1.2)} →
        ∀ {x0_α x0_β : EuclideanSpace ℝ (Fin 2)}, x0_α ∈ X_cx1 → x0_β ∈ X_cx1 →
        let μ_α := P_α.map (pathOfContinuous ξ_α hξ_cont_α hξ_mem_α)
        let μ_β := P_β.map (pathOfContinuous ξ_β hξ_cont_β hξ_mem_β)
        TauCeti.wassersteinEDist 1 μ_α μ_β ≠ ⊤ →
        ∀ {x_α x_β : ℝ → EuclideanSpace ℝ (Fin 2)} {y_α y_β},
          IsClosedLoopDSVISol P_α 1 X_cx1 isAdmissibleStateSet_X_cx1
            R_cx1 F_cx1 Φ_cx1 Y_cx1 ξ_α x0_α x_α y_α →
          IsClosedLoopDSVISol P_β 1 X_cx1 isAdmissibleStateSet_X_cx1
            R_cx1 F_cx1 Φ_cx1 Y_cx1 ξ_β x0_β x_β y_β →
          (⨆ t : Icc (0 : ℝ) 1, ‖x_α t.1 - x_β t.1‖) ≤
            CT * (‖x0_α - x0_β‖ + (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal +
              Real.sqrt (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal) := by
  rintro ⟨CT, hCT⟩
  obtain ⟨M, hM, hlt⟩ := exists_large_M_mul_inv_add_sqrt_lt CT (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨_, _, hA3α, hA3β, hGα, hGβ, _, hw_fin, hw_real, hsolα, hsolβ, h14⟩ :=
    erratum_thm6_M_family_of_unbounded_Xi hM
  have h0X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X_cx1 := by simp
  have hbound := hCT (Measure.dirac ()) (Measure.dirac ()) (ℱ_α := ⊤) (ℱ_β := ⊤)
    (fun _ ↦ by rw [procAlpha1_def]; exact measurable_const)
    (fun _ _ _ ↦ mem_univ _)
    (fun _ ↦ by simp only [procAlpha1_apply]; exact continuous_const)
    (fun _ ↦ by rw [procBeta1_def]; exact measurable_const)
    (fun _ _ _ ↦ mem_univ _)
    (fun _ ↦ by simp only [procBeta1_apply]; exact continuous_const)
    hA3α hA3β hGα hGβ h0X h0X hw_fin hsolα hsolβ
  rw [sub_self, norm_zero, zero_add, hw_real] at hbound
  linarith

end Part1Theorems

/-! ### Part 2: Compact $\Xi = \{0\} \times [0, 1]$, Unbounded $\mathcal{X} = \mathbb{R}^2$ -/

section Part2

/-- Compact parameter support $\Xi_2 = \{0\} \times [0, 1] \subset \mathbb{R}^2$. -/
def Ξ_cx2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | ξ 0 = 0 ∧ ξ 1 ∈ Icc 0 1}

/-- Definitional unfolding of `Ξ_cx2`. -/
lemma Ξ_cx2_def :
    Ξ_cx2 = {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 = 0 ∧ ξ 1 ∈ Icc 0 1} := by rfl

/-- Membership characterization for `Ξ_cx2`. -/
@[simp, grind =]
lemma mem_Ξ_cx2_iff {ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ Ξ_cx2 ↔ ξ 0 = 0 ∧ ξ 1 ∈ Icc 0 1 := by rfl

/-- Unbounded first-stage state set $\mathcal{X}_2 = \mathbb{R}^2$. -/
def X_cx2 : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ

/-- Definitional unfolding of `X_cx2`. -/
lemma X_cx2_def : X_cx2 = (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

/-- Membership characterization for `X_cx2`. -/
@[simp, grind =]
lemma mem_X_cx2_iff {x : EuclideanSpace ℝ (Fin 2)} : x ∈ X_cx2 ↔ True := by simp [X_cx2_def]

/-- Second-stage terminal operator $F_2(t, \xi, \mathbf{x}, \mathbf{y}) = \mathbf{y} - (x_0, 0)$.
-/
noncomputable def F_cx2 (_t : ℝ) (_ξ x y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  y - WithLp.toLp 2 ![x 0, 0]

/-- Definitional unfolding of `F_cx2`. -/
lemma F_cx2_def :
    F_cx2 = fun _ _ (x y : EuclideanSpace ℝ (Fin 2)) ↦ y - WithLp.toLp 2 ![x 0, 0] := by rfl

/-- Evaluation of `F_cx2`. -/
@[simp, grind =]
lemma F_cx2_apply (t : ℝ) (ξ x y : EuclideanSpace ℝ (Fin 2)) :
    F_cx2 t ξ x y = y - WithLp.toLp 2 ![x 0, 0] := by rfl

/-- `Ξ_cx2` is compact. -/
theorem isCompact_Ξ_cx2 : IsCompact Ξ_cx2 := by
  have heq : Ξ_cx2 = {ξ : EuclideanSpace ℝ (Fin 2) | ξ 0 ∈ Icc 0 0 ∧ ξ 1 ∈ Icc 0 1} := by
    ext ξ; simp [Ξ_cx2_def, Icc_self]
  rw [heq]; exact isCompact_box_eucl2 0 0 0 1

/-- `Ξ_cx2` is nonempty. -/
theorem nonempty_Ξ_cx2 : Ξ_cx2.Nonempty := ⟨0, by simp⟩

/-- `X_cx2` is an admissible first-stage state set (nonempty, closed, convex). -/
theorem isAdmissibleStateSet_X_cx2 : IsAdmissibleStateSet X_cx2 := by
  rw [isAdmissibleStateSet_iff, X_cx2_def]
  exact ⟨univ_nonempty, isClosed_univ, convex_univ⟩

/-- `Y_cx1` is an admissible response set on `[0, 1] × Ξ_cx2` inside `YBar_cx1`. -/
theorem isAdmissibleResponseSet_Y_cx2 : IsAdmissibleResponseSet 1 Ξ_cx2 Y_cx1 YBar_cx1 :=
  isAdmissibleResponseSet_Y_cx1_on Ξ_cx2

/-- `Y_cx1` is Hausdorff-Lipschitz with constant `1` on `[0, 1] × Ξ_cx2`. -/
theorem hasHausdorffLipschitz_Y_cx2 : HasHausdorffLipschitz 1 Ξ_cx2 Y_cx1 1 :=
  hasHausdorffLipschitz_Y_cx1_on Ξ_cx2

/-- `R_cx1` satisfies Assumption 1(A1) on `[0, 1] × Ξ_cx2`. -/
theorem hasAssumptionA1_R_cx2 : HasAssumptionA1 1 Ξ_cx2 YBar_cx1 R_cx1 (fun _ ↦ 0) :=
  hasAssumptionA1_R_cx1_on Ξ_cx2

/-- `F_cx2` satisfies Assumption 1(A2) on `[0, 1] × Ξ_cx2` with `ℓF ≡ 1` and `mF = 1`. -/
theorem hasAssumptionA2_F_cx2 : HasAssumptionA2 1 Ξ_cx2 F_cx2 (fun _ ↦ 1) 1 := by
  rw [hasAssumptionA2_iff]
  refine ⟨?_, integrableOn_const (hs := measure_Icc_lt_top.ne),
    fun _ _ ↦ zero_le_one, zero_lt_one, ?_, ?_⟩
  · have hcont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2) ↦ F_cx2 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
      simp only [F_cx2_apply]
      have hx0 : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 2) ↦ p.2.2.1 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))
      exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
        ((continuousOn_toLp2 hx0.continuousOn continuousOn_const).comp_continuous
          continuous_id (fun _ ↦ mem_univ _))
    exact hcont.continuousOn
  · intro t _ ξ₁ _ ξ₂ _ x₁ x₂ y₁ y₂
    rw [F_cx2_apply, F_cx2_apply, one_mul]
    have hdiff : (y₁ - WithLp.toLp 2 ![x₁ 0, 0]) - (y₂ - WithLp.toLp 2 ![x₂ 0, 0]) =
        (y₁ - y₂) - WithLp.toLp 2 ![x₁ 0 - x₂ 0, 0] := by
      ext i; fin_cases i
      · simp; ring
      · simp
    rw [hdiff]
    have hx : ‖WithLp.toLp 2 ![x₁ 0 - x₂ 0, 0]‖ ≤ ‖x₁ - x₂‖ := by
      rw [norm_toLp2_fst_zero]; exact abs_coord_le_norm_eucl2 (x₁ - x₂) 0
    calc ‖(y₁ - y₂) - WithLp.toLp 2 ![x₁ 0 - x₂ 0, 0]‖
        ≤ ‖y₁ - y₂‖ + ‖WithLp.toLp 2 ![x₁ 0 - x₂ 0, 0]‖ := norm_sub_le _ _
      _ ≤ ‖ξ₁ - ξ₂‖ + ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by linarith [norm_nonneg (ξ₁ - ξ₂)]
  · intro t _ ξ _ x y₁ _ y₂ _
    dsimp only
    rw [F_cx2_apply, F_cx2_apply, show (y₁ - WithLp.toLp 2 ![x 0, 0]) -
      (y₂ - WithLp.toLp 2 ![x 0, 0]) = y₁ - y₂ by abel, real_inner_self_eq_norm_sq, one_mul]

/-- `Φ_cx1` satisfies Assumption 1(A3) on `[0, 1] × Ξ_cx2` for every measure and process `ξ`. -/
theorem hasAssumptionA3_Φ_cx2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) :
    HasAssumptionA3 P 1 Ξ_cx2 Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) ξ :=
  hasAssumptionA3_Φ_cx1_on P Ξ_cx2 ξ

/-- Initial state $x_0(M) = (M, 0) \in \mathcal{X}_2$. -/
noncomputable def x0_cx2 (M : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![M, 0]

/-- Definitional unfolding of `x0_cx2`. -/
lemma x0_cx2_def (M : ℝ) : x0_cx2 M = WithLp.toLp 2 ![M, 0] := by rfl

/-- First coordinate of `x0_cx2`. -/
@[simp, grind =]
lemma x0_cx2_apply_zero (M : ℝ) : x0_cx2 M 0 = M := by rw [x0_cx2_def]; rfl

/-- Second coordinate of `x0_cx2`. -/
@[simp, grind =]
lemma x0_cx2_apply_one (M : ℝ) : x0_cx2 M 1 = 0 := by rw [x0_cx2_def]; rfl

/-- Membership of `(0, 1 / M)` in `Ξ_cx2` whenever `1 ≤ M`. -/
lemma mem_Ξ_cx2_inv {M : ℝ} (hM : 1 ≤ M) :
    WithLp.toLp 2 ![0, 1 / M] ∈ Ξ_cx2 := by
  have hM0 : 0 ≤ M := by linarith
  rw [mem_Ξ_cx2_iff]
  exact ⟨rfl, div_nonneg zero_le_one hM0, div_le_one_of_le₀ hM hM0⟩

/-- Constant path $\gamma_\alpha \equiv (0, 0) \in \Xi_2$. -/
noncomputable def pathAlpha2 : PathSpace 1 Ξ_cx2 := constPath 1 0 (by simp)

/-- Definitional unfolding of `pathAlpha2`. -/
lemma pathAlpha2_def :
    pathAlpha2 = ⟨ContinuousMap.const (Icc (0 : ℝ) 1) 0, fun _ ↦ by simp⟩ := by rfl

private lemma pathAlpha2_eq_constPath :
    pathAlpha2 = constPath 1 0 (by simp) := by rw [pathAlpha2_def]; rfl

/-- Constant path $\gamma_\beta(M) \equiv (0, 1/M) \in \Xi_2$ for $1 \le M$. -/
noncomputable def pathBeta2 {M : ℝ} (hM : 1 ≤ M) : PathSpace 1 Ξ_cx2 :=
  constPath 1 (WithLp.toLp 2 ![0, 1 / M]) (mem_Ξ_cx2_inv hM)

/-- Definitional unfolding of `pathBeta2`. -/
lemma pathBeta2_def {M : ℝ} (hM : 1 ≤ M) :
    pathBeta2 hM =
      ⟨ContinuousMap.const (Icc (0 : ℝ) 1) (WithLp.toLp 2 ![0, 1 / M]),
        fun _ ↦ mem_Ξ_cx2_inv hM⟩ := by rfl

private lemma pathBeta2_eq_constPath {M : ℝ} (hM : 1 ≤ M) :
    pathBeta2 hM = constPath 1 (WithLp.toLp 2 ![0, 1 / M]) (mem_Ξ_cx2_inv hM) := by
  rw [pathBeta2_def]; rfl

/-- Constant `Unit`-indexed process $\xi_\alpha \equiv (0, 0) \in \Xi_2$. -/
noncomputable def procAlpha2 : ℝ≥0 → Unit → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0

/-- Definitional unfolding of `procAlpha2`. -/
lemma procAlpha2_def : procAlpha2 = fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Evaluation of `procAlpha2`. -/
@[simp, grind =]
lemma procAlpha2_apply (t : ℝ≥0) (ω : Unit) : procAlpha2 t ω = 0 := by
  rw [procAlpha2_def]

/-- Constant `Unit`-indexed process $\xi_\beta(M) \equiv (0, 1/M)$. -/
noncomputable def procBeta2 (M : ℝ) : ℝ≥0 → Unit → EuclideanSpace ℝ (Fin 2) :=
  fun _ _ ↦ WithLp.toLp 2 ![0, 1 / M]

/-- Definitional unfolding of `procBeta2`. -/
lemma procBeta2_def (M : ℝ) :
    procBeta2 M = fun _ _ ↦ WithLp.toLp 2 ![0, 1 / M] := by rfl

/-- Evaluation of `procBeta2`. -/
@[simp, grind =]
lemma procBeta2_apply (M : ℝ) (t : ℝ≥0) (ω : Unit) :
    procBeta2 M t ω = WithLp.toLp 2 ![0, 1 / M] := by
  rw [procBeta2_def]

private lemma dist_pathAlpha2_pathBeta2 {M : ℝ} (hM : 1 ≤ M) :
    dist pathAlpha2 (pathBeta2 hM) = 1 / M := by
  have hM_pos : 0 < M := by linarith
  rw [pathAlpha2_eq_constPath, pathBeta2_eq_constPath, dist_constPath zero_le_one, zero_sub,
    norm_neg, norm_toLp2_zero_snd, abs_of_nonneg (by positivity)]

private lemma pathSpaceSol_cx2_alpha (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pathSpaceSol zero_le_one R_cx1 F_cx2 Y_cx1 t pathAlpha2 x = 0 := by
  rw [pathAlpha2_eq_constPath]
  exact eq_pathSpaceSol_const_cx1 (by simp : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ξ_cx2)
    (fun y ↦ F_cx2_apply _ _ _ y) (isVISol_zero_of_snd_zero (a := x 0) (ξ := 0) (by simp))

private lemma pathSpaceSol_cx2_beta {M : ℝ} (hM : 1 ≤ M) (t : ℝ) :
    pathSpaceSol zero_le_one R_cx1 F_cx2 Y_cx1 t (pathBeta2 hM) (x0_cx2 M) = yBeta M := by
  rw [pathBeta2_eq_constPath]
  exact eq_pathSpaceSol_const_cx1 (mem_Ξ_cx2_inv hM)
    (fun y ↦ F_cx2_apply _ _ _ y)
    (isVISol_yBeta hM (ξ := WithLp.toLp 2 ![0, 1 / M]) (by rfl))

/-- **Counterexample (unbounded $\mathcal{X}$)**: $M_\Psi$ is unbounded over `X_cx2` even
though $\Xi_2$ is compact. -/
theorem erratum_lem5_MPsi_unbounded_of_unbounded_X :
    ¬ ∃ MPsi : ℝ, ∀ γ : PathSpace 1 Ξ_cx2, ∀ x ∈ X_cx2, ∀ y ∈ YBar_cx1,
      ‖secondStageOp R_cx1 F_cx2 1 (extendPath zero_le_one γ) x y‖ ≤ MPsi := by
  rintro ⟨MPsi, hMPsi⟩
  let M : ℝ := max 1 (MPsi + 1)
  have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left 1 (MPsi + 1))
  have hbound := hMPsi pathAlpha2 (x0_cx2 M) trivial 0 (by simp)
  rw [secondStageOp_def] at hbound
  simp only [R_cx1_apply, intervalIntegral.integral_zero, zero_add, F_cx2_apply] at hbound
  rw [x0_cx2_apply_zero, zero_sub, norm_neg, norm_toLp2_fst_zero, abs_of_nonneg hM_nn] at hbound
  linarith [le_max_right (1 : ℝ) (MPsi + 1)]

/-- **Counterexample (unbounded $\mathcal{X}$)**: global mixed $1/2$-Hölder continuity of
`pathSpaceSol` fails over `x ∈ X_cx2` even though $\Xi_2$ is compact. -/
theorem erratum_lem5_holder_fails_of_unbounded_X :
    ¬ ∃ C : ℝ, ∀ x ∈ X_cx2, ∀ γ₁ γ₂ : PathSpace 1 Ξ_cx2,
      ‖pathSpaceSol zero_le_one R_cx1 F_cx2 Y_cx1 1 γ₁ x -
          pathSpaceSol zero_le_one R_cx1 F_cx2 Y_cx1 1 γ₂ x‖ ≤
        C * (dist γ₁ γ₂ + Real.sqrt (dist γ₁ γ₂)) := by
  rintro ⟨C, hC⟩
  obtain ⟨M, hM1, hlt⟩ := exists_large_M_mul_inv_add_sqrt_lt C (by norm_num : (0 : ℝ) < 1 / 2)
  have hbound := hC (x0_cx2 M) trivial pathAlpha2 (pathBeta2 hM1)
  rw [pathSpaceSol_cx2_alpha, pathSpaceSol_cx2_beta hM1, zero_sub, norm_neg,
    dist_pathAlpha2_pathBeta2 hM1] at hbound
  have hu := uStar_mem_Icc hM1
  have hleft : (1 / 2 : ℝ) ≤ ‖yBeta M‖ :=
    hu.1.trans ((abs_of_nonneg (by linarith [hu.1])).symm.le.trans
      (abs_coord_le_norm_eucl2 (yBeta M) 1))
  linarith

private lemma half_le_snd_of_isVISol_cx2 {M a : ℝ} (hM : 1 ≤ M) (ha : M ≤ a)
    {t : ℝ} {ξ y : EuclideanSpace ℝ (Fin 2)} (hξ1 : ξ 1 = 1 / M)
    (hy : GameTheory.IsVariationalInequalitySol (Y_cx1 t ξ)
      (fun z ↦ z - WithLp.toLp 2 ![a, 0]) y) : 1 / 2 ≤ y 1 := by
  have hM_pos : 0 < M := by linarith
  rw [GameTheory.isVariationalInequalitySol_iff, mem_Y_cx1_iff] at hy
  have h1M : 1 / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hM hM_pos.le⟩
  have hclamp : clamp01 (ξ 1) = 1 / M := by rw [hξ1, clamp01_of_mem_Icc h1M]
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / M, 1]
  have hz₁ : z₁ ∈ Y_cx1 t ξ := mem_Y_cx1_iff.mpr
    ⟨⟨zero_le_one, le_rfl⟩, by change 1 / M = 1 * clamp01 (ξ 1); rw [hclamp, one_mul]⟩
  have hvi := hy.2 z₁ hz₁
  rw [inner_eucl2] at hvi
  have hvi' : 0 ≤ (y 0 - a) * (z₁ 0 - y 0) + (y 1 - 0) * (z₁ 1 - y 1) := hvi
  have hz10 : z₁ 0 = 1 / M := rfl
  have hz11 : z₁ 1 = 1 := rfl
  rw [hz10, hz11, hy.1.2, hclamp] at hvi'
  have hfac : (y 1 * (1 / M) - a) * (1 / M - y 1 * (1 / M)) + (y 1 - 0) * (1 - y 1) =
      (1 - y 1) * (y 1 * (1 + (1 / M) ^ 2) - a / M) := by field_simp [hM_pos.ne']; ring
  rw [hfac] at hvi'
  by_contra! hlt
  have hpos : 0 < 1 - y 1 := by linarith
  have hneg : y 1 * (1 + (1 / M) ^ 2) - a / M < 0 := by
    have hsq_le : (1 / M) ^ 2 ≤ 1 := by
      rw [one_div, inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hM)
    have haM : 1 ≤ a / M := (le_div_iff₀ hM_pos).mpr (by simpa only [one_mul] using ha)
    have hmul : y 1 * (1 + (1 / M) ^ 2) < 1 := by
      calc y 1 * (1 + (1 / M) ^ 2) < (1 / 2) * (1 + (1 / M) ^ 2) :=
            mul_lt_mul_of_pos_right hlt (by positivity)
        _ ≤ (1 / 2) * 2 := by linarith
        _ = 1 := by norm_num
    linarith
  linarith [mul_neg_of_pos_of_neg hpos hneg]

private lemma isClosedLoopDSVISol_cx2_alpha_eq {M : ℝ} {x_α : ℝ → EuclideanSpace ℝ (Fin 2)}
    {y_α : ℝ → (ℝ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsClosedLoopDSVISol (Measure.dirac ()) 1 X_cx2 isAdmissibleStateSet_X_cx2
      R_cx1 F_cx2 Φ_cx1 Y_cx1 procAlpha2 (x0_cx2 M) x_α y_α) :
    x_α 1 = x0_cx2 M := by
  obtain ⟨_, _, _, _, _, hx_eq, hy_vi⟩ := isClosedLoopDSVISol_iff.mp hsol
  have hy0 : ∀ s ∈ Icc (0 : ℝ) 1, y_α s (historyPath procAlpha2 s ()) = 0 := by
    intro s hs
    have hvi : IsSecondStageVISol R_cx1 F_cx2 Y_cx1 s (historyPath procAlpha2 s ())
        (x_α s) (y_α s (historyPath procAlpha2 s ())) := by
      have h := hy_vi s hs
      rwa [ae_dirac_iff] at h
      exact Subsingleton.set_cases (p := MeasurableSet) MeasurableSet.empty MeasurableSet.univ _
    have hfn : secondStageOp R_cx1 F_cx2 s (historyPath procAlpha2 s ()) (x_α s) =
        fun y ↦ y - WithLp.toLp 2 ![x_α s 0, 0] := by
      funext y; rw [secondStageOp_def]
      simp only [R_cx1_apply, intervalIntegral.integral_zero, zero_add, F_cx2_apply]
    rw [isSecondStageVISol_def, historyPath_apply_self, procAlpha2_apply, hfn] at hvi
    exact GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
      ((isStronglyMonotone_sub_const (Y_cx1 s 0) (x_α s 0)).isStrictlyMonotoneOperatorOn
        zero_lt_one)
      hvi (isVISol_zero_of_snd_zero (a := x_α s 0) (ξ := 0) (by simp))
  have hrhs0 : ∀ s ∈ uIcc (0 : ℝ) 1,
      GameTheory.hilbertProjection X_cx2 isAdmissibleStateSet_X_cx2.nonempty
        isAdmissibleStateSet_X_cx2.isClosed.isComplete isAdmissibleStateSet_X_cx2.convex
        (x_α s - ∫ ω, Φ_cx1 s (procAlpha2 s.toNNReal ω) (x_α s)
          (y_α s (historyPath procAlpha2 s ω)) ∂Measure.dirac ()) - x_α s = 0 := by
    intro s hs; rw [uIcc_of_le zero_le_one] at hs
    have hint : ∫ ω, Φ_cx1 s (procAlpha2 s.toNNReal ω) (x_α s)
        (y_α s (historyPath procAlpha2 s ω)) ∂Measure.dirac () = 0 := by
      rw [integral_dirac, Φ_cx1_apply, hy0 s hs, smul_zero]
    have hproj := GameTheory.hilbertProjection_eq_self isAdmissibleStateSet_X_cx2.nonempty
      isAdmissibleStateSet_X_cx2.isClosed.isComplete isAdmissibleStateSet_X_cx2.convex
      (show x_α s - 0 ∈ X_cx2 by simp)
    rw [hint, hproj]; abel
  rw [hx_eq 1 ⟨zero_le_one, le_rfl⟩, intervalIntegral.integral_congr hrhs0,
    intervalIntegral.integral_zero, add_zero]

private lemma isClosedLoopDSVISol_cx2_beta_lower {M : ℝ} (hM : 1 ≤ M)
    {x_β : ℝ → EuclideanSpace ℝ (Fin 2)}
    {y_β : ℝ → (ℝ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2)}
    (hsol : IsClosedLoopDSVISol (Measure.dirac ()) 1 X_cx2 isAdmissibleStateSet_X_cx2
      R_cx1 F_cx2 Φ_cx1 Y_cx1 (procBeta2 M) (x0_cx2 M) x_β y_β) :
    (1 / 4 : ℝ) ≤ x_β 1 1 := by
  have hM_pos : 0 < M := by linarith
  obtain ⟨_, _, _, _, hrhs_int, hx_eq, hy_vi⟩ := isClosedLoopDSVISol_iff.mp hsol
  let yb : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ y_β s (historyPath (procBeta2 M) s ())
  have hy_sol : ∀ s ∈ Icc (0 : ℝ) 1,
      GameTheory.IsVariationalInequalitySol (Y_cx1 s (WithLp.toLp 2 ![0, 1 / M]))
        (fun z ↦ z - WithLp.toLp 2 ![x_β s 0, 0]) (yb s) := by
    intro s hs
    have hvi : IsSecondStageVISol R_cx1 F_cx2 Y_cx1 s (historyPath (procBeta2 M) s ())
        (x_β s) (yb s) := by
      have h := hy_vi s hs
      rwa [ae_dirac_iff] at h
      exact Subsingleton.set_cases (p := MeasurableSet) MeasurableSet.empty MeasurableSet.univ _
    have hfn : secondStageOp R_cx1 F_cx2 s (historyPath (procBeta2 M) s ()) (x_β s) =
        fun z ↦ z - WithLp.toLp 2 ![x_β s 0, 0] := by
      funext z; rw [secondStageOp_def]
      simp only [R_cx1_apply, intervalIntegral.integral_zero, zero_add, F_cx2_apply]
    rw [isSecondStageVISol_def, historyPath_apply_self, procBeta2_apply, hfn] at hvi
    exact hvi
  have hy_mem : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ yb s 0 ∧ 0 ≤ yb s 1 := by
    intro s hs
    have hm := (GameTheory.isVariationalInequalitySol_iff.mp (hy_sol s hs)).1
    rw [mem_Y_cx1_iff] at hm
    have h1M : 1 / M ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hM hM_pos.le⟩
    have hclamp : clamp01 ((WithLp.toLp 2 ![(0 : ℝ), 1 / M] : EuclideanSpace ℝ (Fin 2)) 1) =
        1 / M := clamp01_of_mem_Icc h1M
    refine ⟨?_, hm.1.1⟩
    rw [hm.2, hclamp]; exact mul_nonneg hm.1.1 (by positivity)
  have hrhs_eq : (fun s ↦ GameTheory.hilbertProjection X_cx2 isAdmissibleStateSet_X_cx2.nonempty
      isAdmissibleStateSet_X_cx2.isClosed.isComplete isAdmissibleStateSet_X_cx2.convex
      (x_β s - ∫ ω, Φ_cx1 s ((procBeta2 M) s.toNNReal ω) (x_β s)
        (y_β s (historyPath (procBeta2 M) s ω)) ∂Measure.dirac ()) - x_β s) =
      fun s ↦ (1 / 2 : ℝ) • yb s := by
    funext s
    have hint : ∫ ω, Φ_cx1 s ((procBeta2 M) s.toNNReal ω) (x_β s)
        (y_β s (historyPath (procBeta2 M) s ω)) ∂Measure.dirac () =
        -(1 / 2 : ℝ) • yb s := by rw [integral_dirac, Φ_cx1_apply]
    have hproj := GameTheory.hilbertProjection_eq_self isAdmissibleStateSet_X_cx2.nonempty
      isAdmissibleStateSet_X_cx2.isClosed.isComplete isAdmissibleStateSet_X_cx2.convex
      (show x_β s - -(1 / 2 : ℝ) • yb s ∈ X_cx2 by simp)
    rw [hint, hproj, sub_sub_cancel_left, ← neg_smul, neg_neg]
  rw [hrhs_eq] at hrhs_int
  have hx_eq' : ∀ t ∈ Icc (0 : ℝ) 1, x_β t = x0_cx2 M + ∫ s in (0 : ℝ)..t, (1 / 2 : ℝ) • yb s :=
    fun t ht ↦ by simpa only [hrhs_eq] using hx_eq t ht
  have hcoord : ∀ (i : Fin 2) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      x_β t i = x0_cx2 M i + ∫ s in (0 : ℝ)..t, (1 / 2 : ℝ) * yb s i := by
    intro i t ht
    have hiv : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) • yb s) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hrhs_int.mono_set (Icc_subset_Icc_right ht.2))
    let Li : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
    have hcomm := Li.intervalIntegral_comp_comm hiv
    have hLapply : ∀ v : EuclideanSpace ℝ (Fin 2), Li v = v i := fun v ↦
      coord_eq_inner_single v i
    have hval := congrArg Li (hx_eq' t ht)
    rw [map_add, hLapply, hLapply, ← hcomm] at hval
    simpa only [hLapply, PiLp.smul_apply, smul_eq_mul] using hval
  have hx0_ge : ∀ s ∈ Icc (0 : ℝ) 1, M ≤ x_β s 0 := by
    intro s hs; rw [hcoord 0 hs]
    have hx00 : x0_cx2 M 0 = M := x0_cx2_apply_zero M
    have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..s, (1 / 2 : ℝ) * yb r 0 :=
      intervalIntegral.integral_nonneg hs.1 fun r hr ↦
        mul_nonneg (by norm_num) (hy_mem r ⟨hr.1, hr.2.trans hs.2⟩).1
    linarith
  have hy1_ge : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ yb s 1 := fun s hs ↦
    half_le_snd_of_isVISol_cx2 hM (hx0_ge s hs) rfl (hy_sol s hs)
  rw [hcoord 1 ⟨zero_le_one, le_rfl⟩]
  have hx01 : x0_cx2 M 1 = 0 := x0_cx2_apply_one M
  rw [hx01, zero_add]
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))
  have hiv1 : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * yb s 1) volume 0 1 := by
    have hL1 : (fun s ↦ L1 ((1 / 2 : ℝ) • yb s)) = fun s ↦ (1 / 2 : ℝ) * yb s 1 := by
      funext s; exact (coord_eq_inner_single _ 1 : L1 _ = _)
    rw [← hL1]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (L1.integrable_comp hrhs_int)
  have hint_ge := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := (1 / 4 : ℝ))) hiv1 fun s hs ↦ by linarith [hy1_ge s hs]
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hint_ge

/-- Explicit $M$-indexed witness family for unbounded $\mathcal{X}$ (`1 ≤ M`): all well-posedness
and `HasHausdorffLipschitz` hypotheses hold at `x0 = (M, 0) ∈ X_cx2` with compact `Ξ_cx2` and
`w = 1 / M`, closed-loop solutions exist uniquely by `exists_unique_isClosedLoopDSVISol`, and any
solutions satisfy `1 / 4 ≤ ⨆ t, ‖x_α t - x_β t‖`. -/
theorem erratum_thm6_M_family_of_unbounded_X {M : ℝ} (hM : 1 ≤ M) :
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit) := ⊤
    let hξ_mem_α : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, procAlpha2 t.toNNReal ω ∈ Ξ_cx2 :=
      fun _ _ _ ↦ by simp
    let hξ_cont_α : ∀ ω, Continuous (fun t : Icc (0 : ℝ) 1 ↦ procAlpha2 t.1.toNNReal ω) :=
      fun _ ↦ by simp only [procAlpha2_apply]; exact continuous_const
    let hξ_mem_β : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, procBeta2 M t.toNNReal ω ∈ Ξ_cx2 :=
      fun _ _ _ ↦ by rw [procBeta2_apply]; exact mem_Ξ_cx2_inv hM
    let hξ_cont_β : ∀ ω, Continuous (fun t : Icc (0 : ℝ) 1 ↦ procBeta2 M t.1.toNNReal ω) :=
      fun _ ↦ by simp only [procBeta2_apply]; exact continuous_const
    let μ_α := P.map (pathOfContinuous procAlpha2 hξ_cont_α hξ_mem_α)
    let μ_β := P.map (pathOfContinuous (procBeta2 M) hξ_cont_β hξ_mem_β)
    IsProgressive ℱ procAlpha2 ∧ IsProgressive ℱ (procBeta2 M) ∧
      HasAssumptionA3 P 1 Ξ_cx2 Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) procAlpha2 ∧
      HasAssumptionA3 P 1 Ξ_cx2 Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) (procBeta2 M) ∧
      MeasurableSet {p : (Icc (0 : ℝ) 1 × Unit) × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ Y_cx1 p.1.1.1 (procAlpha2 p.1.1.1.toNNReal p.1.2)} ∧
      MeasurableSet {p : (Icc (0 : ℝ) 1 × Unit) × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ Y_cx1 p.1.1.1 (procBeta2 M p.1.1.1.toNNReal p.1.2)} ∧
      TauCeti.wassersteinEDist 1 μ_α μ_β = ENNReal.ofReal (1 / M) ∧
      TauCeti.wassersteinEDist 1 μ_α μ_β ≠ ⊤ ∧
      (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal = 1 / M ∧
      (∃ x_α, IsClosedLoopDSVISol P 1 X_cx2 isAdmissibleStateSet_X_cx2
        R_cx1 F_cx2 Φ_cx1 Y_cx1 procAlpha2 (x0_cx2 M) x_α
        (fun t γ ↦ secondStageSol R_cx1 F_cx2 Y_cx1 t γ (x_α t))) ∧
      (∃ x_β, IsClosedLoopDSVISol P 1 X_cx2 isAdmissibleStateSet_X_cx2
        R_cx1 F_cx2 Φ_cx1 Y_cx1 (procBeta2 M) (x0_cx2 M) x_β
        (fun t γ ↦ secondStageSol R_cx1 F_cx2 Y_cx1 t γ (x_β t))) ∧
      (∀ ⦃x_α x_β y_α y_β⦄,
        IsClosedLoopDSVISol P 1 X_cx2 isAdmissibleStateSet_X_cx2
          R_cx1 F_cx2 Φ_cx1 Y_cx1 procAlpha2 (x0_cx2 M) x_α y_α →
        IsClosedLoopDSVISol P 1 X_cx2 isAdmissibleStateSet_X_cx2
          R_cx1 F_cx2 Φ_cx1 Y_cx1 (procBeta2 M) (x0_cx2 M) x_β y_β →
        (1 / 4 : ℝ) ≤ ⨆ t : Icc (0 : ℝ) 1, ‖x_α t.1 - x_β t.1‖) := by
  intro P ℱ hξ_mem_α hξ_cont_α hξ_mem_β hξ_cont_β μ_α μ_β
  have hM_pos : 0 < M := by linarith
  have hξ_α : IsProgressive ℱ procAlpha2 :=
    fun _ ↦ by rw [procAlpha2_def]; exact measurable_const
  have hξ_β : IsProgressive ℱ (procBeta2 M) :=
    fun _ ↦ by rw [procBeta2_def]; exact measurable_const
  have hA3α := hasAssumptionA3_Φ_cx2 P procAlpha2
  have hA3β := hasAssumptionA3_Φ_cx2 P (procBeta2 M)
  have hGα := measurableSet_graph_const_cx1 (Ω := Unit) (0 : EuclideanSpace ℝ (Fin 2))
  have hGβ := measurableSet_graph_const_cx1 (Ω := Unit) (WithLp.toLp 2 ![0, 1 / M])
  have hw_eq : TauCeti.wassersteinEDist 1 μ_α μ_β = ENNReal.ofReal (1 / M) := by
    dsimp only [μ_α, μ_β]
    rw [map_dirac_constPath (by simp) (fun _ _ ↦ procAlpha2_apply _ _),
      map_dirac_constPath (mem_Ξ_cx2_inv hM) (fun _ _ ↦ procBeta2_apply M _ _),
      wassersteinEDist_constPath zero_le_one, zero_sub, norm_neg, norm_toLp2_zero_snd,
      abs_of_nonneg (by positivity)]
  have hex_α := (exists_unique_isClosedLoopDSVISol P zero_le_one isAdmissibleStateSet_X_cx2
    hξ_α hξ_mem_α isAdmissibleResponseSet_Y_cx2 hasAssumptionA1_R_cx2 hasAssumptionA2_F_cx2
    hA3α hGα integrableOn_betaModulus_cx1 (by simp : x0_cx2 M ∈ X_cx2)).1
  have hex_β := (exists_unique_isClosedLoopDSVISol P zero_le_one isAdmissibleStateSet_X_cx2
    hξ_β hξ_mem_β isAdmissibleResponseSet_Y_cx2 hasAssumptionA1_R_cx2 hasAssumptionA2_F_cx2
    hA3β hGβ integrableOn_betaModulus_cx1 (by simp : x0_cx2 M ∈ X_cx2)).1
  refine ⟨hξ_α, hξ_β, hA3α, hA3β, hGα, hGβ, hw_eq, hw_eq ▸ ENNReal.ofReal_ne_top, ?_,
    hex_α, hex_β, ?_⟩
  · rw [hw_eq, ENNReal.toReal_ofReal (by positivity)]
  · intro x_α x_β y_α y_β hsol_α hsol_β
    have hxα_ac := (isClosedLoopDSVISol_iff.mp hsol_α).1
    have hxβ_ac := (isClosedLoopDSVISol_iff.mp hsol_β).1
    have hcont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ ‖x_α t.1 - x_β t.1‖) := by
      have hα_c : Continuous (fun t : Icc (0 : ℝ) 1 ↦ x_α t.1) :=
        continuousOn_iff_continuous_domRestrict.mp
          (hxα_ac.continuousOn.mono (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]))
      have hβ_c : Continuous (fun t : Icc (0 : ℝ) 1 ↦ x_β t.1) :=
        continuousOn_iff_continuous_domRestrict.mp
          (hxβ_ac.continuousOn.mono (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]))
      exact (hα_c.sub hβ_c).norm
    have hbdd : BddAbove (range fun t : Icc (0 : ℝ) 1 ↦ ‖x_α t.1 - x_β t.1‖) := by
      rw [← image_univ]; exact (isCompact_univ.image hcont).bddAbove
    have hxα1 : x_α 1 1 = 0 := by
      rw [isClosedLoopDSVISol_cx2_alpha_eq hsol_α, x0_cx2_apply_one]
    have hxβ1 : (1 / 4 : ℝ) ≤ x_β 1 1 := isClosedLoopDSVISol_cx2_beta_lower hM hsol_β
    have h14 : (1 / 4 : ℝ) ≤ ‖x_α 1 - x_β 1‖ := by
      have hcoord1 : (1 / 4 : ℝ) ≤ |(x_α 1 - x_β 1) 1| := by
        change (1 / 4 : ℝ) ≤ |x_α 1 1 - x_β 1 1|
        rw [hxα1, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
        exact hxβ1
      exact hcoord1.trans (abs_coord_le_norm_eucl2 (x_α 1 - x_β 1) 1)
    exact h14.trans (le_ciSup hbdd ⟨1, zero_le_one, le_rfl⟩)

/-- **Counterexample (unbounded $\mathcal{X}$)**: no uniform transfer constant `CT : ℝ` can hold
over all admissible initial states `x0_α, x0_β ∈ X_cx2` and processes satisfying the closed-loop
well-posedness and `HasHausdorffLipschitz` hypotheses when $\mathcal{X}$ is unbounded (even when
$\Xi$ is compact). -/
theorem erratum_thm6_uniform_bound_fails_of_unbounded_X :
    ¬ ∃ CT : ℝ,
      ∀ {Ω_α Ω_β : Type} [MeasurableSpace Ω_α] [MeasurableSpace Ω_β]
        (P_α : Measure Ω_α) (P_β : Measure Ω_β)
        [IsProbabilityMeasure P_α] [IsProbabilityMeasure P_β]
        {ℱ_α : Filtration ℝ≥0 ‹_›} {ℱ_β : Filtration ℝ≥0 ‹_›}
        {ξ_α : ℝ≥0 → Ω_α → EuclideanSpace ℝ (Fin 2)}
        {ξ_β : ℝ≥0 → Ω_β → EuclideanSpace ℝ (Fin 2)}
        (hξ_α : IsProgressive ℱ_α ξ_α)
        (hξ_mem_α : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, ξ_α t.toNNReal ω ∈ Ξ_cx2)
        (hξ_cont_α : ∀ ω, Continuous (fun t : Icc (0 : ℝ) 1 ↦ ξ_α t.1.toNNReal ω))
        (hξ_β : IsProgressive ℱ_β ξ_β)
        (hξ_mem_β : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω, ξ_β t.toNNReal ω ∈ Ξ_cx2)
        (hξ_cont_β : ∀ ω, Continuous (fun t : Icc (0 : ℝ) 1 ↦ ξ_β t.1.toNNReal ω)),
        HasAssumptionA3 P_α 1 Ξ_cx2 Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) ξ_α →
        HasAssumptionA3 P_β 1 Ξ_cx2 Φ_cx1 (fun _ ↦ 1 / 2) (fun _ _ ↦ 0) ξ_β →
        MeasurableSet {p : (Icc (0 : ℝ) 1 × Ω_α) × EuclideanSpace ℝ (Fin 2) |
          p.2 ∈ Y_cx1 p.1.1.1 (ξ_α p.1.1.1.toNNReal p.1.2)} →
        MeasurableSet {p : (Icc (0 : ℝ) 1 × Ω_β) × EuclideanSpace ℝ (Fin 2) |
          p.2 ∈ Y_cx1 p.1.1.1 (ξ_β p.1.1.1.toNNReal p.1.2)} →
        ∀ {x0_α x0_β : EuclideanSpace ℝ (Fin 2)}, x0_α ∈ X_cx2 → x0_β ∈ X_cx2 →
        let μ_α := P_α.map (pathOfContinuous ξ_α hξ_cont_α hξ_mem_α)
        let μ_β := P_β.map (pathOfContinuous ξ_β hξ_cont_β hξ_mem_β)
        TauCeti.wassersteinEDist 1 μ_α μ_β ≠ ⊤ →
        ∀ {x_α x_β : ℝ → EuclideanSpace ℝ (Fin 2)} {y_α y_β},
          IsClosedLoopDSVISol P_α 1 X_cx2 isAdmissibleStateSet_X_cx2
            R_cx1 F_cx2 Φ_cx1 Y_cx1 ξ_α x0_α x_α y_α →
          IsClosedLoopDSVISol P_β 1 X_cx2 isAdmissibleStateSet_X_cx2
            R_cx1 F_cx2 Φ_cx1 Y_cx1 ξ_β x0_β x_β y_β →
          (⨆ t : Icc (0 : ℝ) 1, ‖x_α t.1 - x_β t.1‖) ≤
            CT * (‖x0_α - x0_β‖ + (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal +
              Real.sqrt (TauCeti.wassersteinEDist 1 μ_α μ_β).toReal) := by
  rintro ⟨CT, hCT⟩
  obtain ⟨M, hM, hlt⟩ := exists_large_M_mul_inv_add_sqrt_lt CT (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨_, _, hA3α, hA3β, hGα, hGβ, _, hw_fin, hw_real, ⟨x_α, hsol_α⟩, ⟨x_β, hsol_β⟩, hge⟩ :=
    erratum_thm6_M_family_of_unbounded_X hM
  have h14 := hge hsol_α hsol_β
  have hx0M : x0_cx2 M ∈ X_cx2 := by simp
  have hmem_β : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω : Unit, procBeta2 M t.toNNReal ω ∈ Ξ_cx2 :=
    fun _ _ _ ↦ by rw [procBeta2_apply]; exact mem_Ξ_cx2_inv hM
  have hbound := hCT (Measure.dirac ()) (Measure.dirac ()) (ℱ_α := ⊤) (ℱ_β := ⊤)
    (fun _ ↦ by rw [procAlpha2_def]; exact measurable_const)
    (fun _ _ _ ↦ by simp)
    (fun _ ↦ by simp only [procAlpha2_apply]; exact continuous_const)
    (fun _ ↦ by rw [procBeta2_def]; exact measurable_const)
    hmem_β
    (fun _ ↦ by simp only [procBeta2_apply]; exact continuous_const)
    hA3α hA3β hGα hGβ hx0M hx0M hw_fin hsol_α hsol_β
  rw [sub_self, norm_zero, zero_add, hw_real] at hbound
  linarith

end Part2

end Papers.arxiv_2608_06923
