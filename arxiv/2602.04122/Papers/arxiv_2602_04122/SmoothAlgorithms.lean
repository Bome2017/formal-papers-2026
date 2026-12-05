/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, He-Yi Liu, Bo Zeng, "New Outer
   Approximation Algorithms for Nonsmooth Convex MINLP Problems", arXiv:2602.04122,
   https://arxiv.org/abs/2602.04122. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_04122/README.md.
-/

public import Papers.arxiv_2602_04122.MasterEquivalence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Continuous

/-!
# Smooth Convex MINLP Specialization and Algorithms 2–3 (`arXiv:2602.04122v1`)

Formalization of the smooth specialization in Section 3.4 (`Compared with Classic OA for Convex
MINLP`, lines 991–1165) of `arXiv:2602.04122v1` under standard Lean axioms:

1. **Gradient–subdifferential unification**: for globally convex differentiable functions on a real
   Hilbert space, `HasGradientAt φ v z` forces `∂φ(z) = {v}`, identifying partial and joint
   subgradients in the KKT systems with gradients (`IsSmoothFeasibleKKT`, `IsSmoothInfeasibleKKT`).
2. **Smooth parameters and full master equivalences**: `smoothPiParam`, `smoothRhoParam`
   (`\eqref{3.33-251030}`, repaired to require `0 < Π_k`), `smoothNewMasterSet`, and
   `classicOAMasterSet`, with full MILP master equivalences (`smoothNewMaster_equiv_minlp` and
   `classicOAMaster_equiv_minlp`).
3. **Relaxed master programs (`\eqref{3.35-251030}`, `\eqref{3.34-251030}`) and Algorithms 2–3**:
   `smoothNewMPSet`, `classicOAMPSet`, `Alg2Step`, `Alg2Run`, `Alg3Step`, `Alg3Run`, finite
   termination (`thm_alg2_finite_termination`, `thm_alg3_finite_termination`), and end-to-end
   existence under Slater's condition `(A1)`.

## Main declarations

- Smooth KKT & gradients: `Papers.arxiv_2602_04122.IsSmoothMINLPStanding`,
  `Papers.arxiv_2602_04122.hasGradientAt_mem_subdifferential`,
  `Papers.arxiv_2602_04122.hasGradientAt_subdifferential_eq_singleton`,
  `Papers.arxiv_2602_04122.IsSmoothFeasibleKKT`,
  `Papers.arxiv_2602_04122.IsSmoothInfeasibleKKT`,
  `Papers.arxiv_2602_04122.exists_isSmoothFeasibleKKT_of_isNLPOptimal`,
  `Papers.arxiv_2602_04122.exists_isSmoothInfeasibleKKT_of_isInfeasOpt`.
- Smooth parameters & masters: `Papers.arxiv_2602_04122.smoothPiParam`,
  `Papers.arxiv_2602_04122.smoothRhoParam`,
  `Papers.arxiv_2602_04122.smoothNewMasterSet`,
  `Papers.arxiv_2602_04122.classicOAMasterSet`,
  `Papers.arxiv_2602_04122.smoothNewMaster_equiv_minlp`,
  `Papers.arxiv_2602_04122.classicOAMaster_equiv_minlp`.
- Relaxed masters & Algorithms 2–3: `Papers.arxiv_2602_04122.smoothNewMPSet`,
  `Papers.arxiv_2602_04122.classicOAMPSet`, `Papers.arxiv_2602_04122.Alg2Step`,
  `Papers.arxiv_2602_04122.Alg2Run`, `Papers.arxiv_2602_04122.Alg3Step`,
  `Papers.arxiv_2602_04122.Alg3Run`, `Papers.arxiv_2602_04122.thm_alg2_finite_termination`,
  `Papers.arxiv_2602_04122.thm_alg3_finite_termination`,
  `Papers.arxiv_2602_04122.thm_alg2_exists_terminating_run_of_slater`,
  `Papers.arxiv_2602_04122.thm_alg3_exists_terminating_run_of_slater`.

## Source correspondence

Formalizes Section 3.4 (lines 991–1165) of
`New_OA_for_convex_MINLP-WLZ-v1.tex` (`arXiv:2602.04122v1`):
`\eqref{3.33-251030}`, `\eqref{3.35-251030}`, Algorithm 2 (lines 1067–1096),
`\eqref{3.34-251030}`, and Algorithm 3 (lines 1118–1147).

## Formalization Notes

See `README.md#formalization-notes` for `\eqref{3.33-251030}` (`Π_k ≥ 0` allowing division
by zero when `Π_k = 0`) and typographical index slips in Section 3.4 (`x - x_j` at line 1020 and
`\eqref{3.28-251030}` at line 1014).
-/

public section

open Filter Set TauCeti Optimization VariationalAnalysis
open scoped Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2602_04122

private lemma sub_toLp_pair {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z : WithLp 2 (E × F)) (x : E) (y : F) :
    z - WithLp.toLp 2 (x, y) = WithLp.toLp 2 (z.fst - x, z.snd - y) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E F).injective
  simp only [map_sub, WithLp.prodContinuousLinearEquiv_apply]; ext <;> rfl

private lemma toLp_fst_snd_eq {E F : Type*} (u : WithLp 2 (E × F)) :
    WithLp.toLp 2 (u.fst, u.snd) = u :=
  rfl

private lemma inner_pair_fst_snd {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (v z : WithLp 2 (E × F)) (x : E) (y : F) :
    ⟪v, z - WithLp.toLp 2 (x, y)⟫_ℝ =
      ⟪WithLp.toLp 2 (v.fst, v.snd), WithLp.toLp 2 (z.fst - x, z.snd - y)⟫_ℝ := by
  rw [sub_toLp_pair, toLp_fst_snd_eq]

/-! ### 1. Gradient–Subdifferential Unification and Smooth KKT Systems -/

/-- Smooth standing assumptions for problem `(P)` in Section 3.4 (line 997): `IsMINLPStanding`
together with continuous differentiability (`ContDiff ℝ 1`) of `f` and every `g_i`. -/
def IsSmoothMINLPStanding {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p))) : Prop :=
  IsMINLPStanding f g X Y ∧ ContDiff ℝ 1 f ∧ ∀ i : Fin m, ContDiff ℝ 1 (g i)

lemma isSmoothMINLPStanding_def {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) :
    IsSmoothMINLPStanding f g X Y ↔
      IsMINLPStanding f g X Y ∧ ContDiff ℝ 1 f ∧ ∀ i : Fin m, ContDiff ℝ 1 (g i) :=
  Iff.rfl

@[simp]
lemma isSmoothMINLPStanding_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} :
    IsSmoothMINLPStanding f g X Y ↔
      IsMINLPStanding f g X Y ∧ ContDiff ℝ 1 f ∧ ∀ i : Fin m, ContDiff ℝ 1 (g i) :=
  Iff.rfl

lemma IsSmoothMINLPStanding.toMINLPStanding {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsSmoothMINLPStanding f g X Y) :
    IsMINLPStanding f g X Y :=
  h.1

lemma IsSmoothMINLPStanding.differentiable_f {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsSmoothMINLPStanding f g X Y) :
    Differentiable ℝ f :=
  h.2.1.differentiable one_ne_zero

lemma IsSmoothMINLPStanding.differentiable_g {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (h : IsSmoothMINLPStanding f g X Y) (i : Fin m) :
    Differentiable ℝ (g i) :=
  (h.2.2 i).differentiable one_ne_zero

/-- For a globally convex function on a real Hilbert space, any gradient vector `v` at `z`
belongs to the convex subdifferential `∂φ(z)`. -/
theorem hasGradientAt_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {v z : H}
    (hv : HasGradientAt φ v z) :
    v ∈ subdifferential (innerₗ H) (fun w ↦ (φ w : EReal)) z := by
  rw [mem_subdifferential_coe_iff]; intro y
  have hψ : HasDerivAt (fun t : ℝ ↦ φ (z + t • (y - z))) ⟪v, y - z⟫_ℝ 0 := by
    have h0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ H v) (z + (0 : ℝ) • (y - z)) := by
      simpa using hv.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ z + t • (y - z)) (y - z) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - z)).const_add z
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h0.comp_hasDerivAt 0 h1
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ (z + t • (y - z)) - φ z) ≤ φ y - φ z := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ⟨ht0, ht1⟩
    have hc := hφ.2 (Set.mem_univ z) (Set.mem_univ y) (sub_nonneg.2 ht1.le) ht0.le (by ring)
    rw [show (1 - t) • z + t • y = z + t • (y - z) by rw [sub_smul, one_smul, smul_sub]; abel,
      smul_eq_mul, smul_eq_mul] at hc
    simpa [← mul_assoc, ht0.ne'] using mul_le_mul_of_nonneg_left
      (by linarith : φ (z + t • (y - z)) - φ z ≤ t * (φ y - φ z)) (inv_nonneg.2 ht0.le)
  have ht : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (z + t • (y - z)) - φ z))
      (𝓝[>] 0) (𝓝 ⟪v, y - z⟫_ℝ) := by
    simpa [Function.comp_def, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hψ).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.1 ht))
  have hle := le_of_tendsto ht hle_ev
  rw [innerₗ_apply_apply, real_inner_comm]; linarith

/-- For a globally convex differentiable function on a real Hilbert space, the subdifferential
`∂φ(z)` reduces to the singleton `{v}` of its gradient (justifying lines 1007–1010). -/
theorem hasGradientAt_subdifferential_eq_singleton {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {v z : H} (hv : HasGradientAt φ v z) :
    subdifferential (innerₗ H) (fun w ↦ (φ w : EReal)) z = {v} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hasGradientAt_mem_subdifferential hφ hv, fun w hw ↦ ?_⟩
  have hsub := (mem_subdifferential_coe_iff _ _).1 hw
  set d : H := w - v
  have hψ : HasDerivAt (fun t : ℝ ↦ φ (z + t • d)) ⟪v, d⟫_ℝ 0 := by
    have h0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ H v) (z + (0 : ℝ) • d) := by
      simpa using hv.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ z + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using h0.comp_hasDerivAt 0 h1
  have hge_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪w, d⟫_ℝ ≤ t⁻¹ * (φ (z + t • d) - φ z) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := Set.mem_Ioi.1 ht
    have hz := hsub (z + t • d)
    rw [innerₗ_apply_apply, add_sub_cancel_left, real_inner_comm, real_inner_smul_right] at hz
    have hmul := mul_le_mul_of_nonneg_left (by linarith : t * ⟪w, d⟫_ℝ ≤ φ (z + t • d) - φ z)
      (inv_nonneg.2 ht0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at hmul
  have ht : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (z + t • d) - φ z)) (𝓝[>] 0) (𝓝 ⟪v, d⟫_ℝ) := by
    simpa [Function.comp_def, smul_eq_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.1 hψ).mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (Set.mem_Ioi.1 ht))
  have hle : ⟪w, d⟫_ℝ ≤ ⟪v, d⟫_ℝ := ge_of_tendsto ht hge_ev
  have hinner : ⟪d, d⟫_ℝ ≤ 0 := by dsimp [d]; rw [inner_sub_left]; linarith
  have hsq : ‖d‖ ^ 2 ≤ 0 := by rwa [real_inner_self_eq_norm_sq] at hinner
  have hd0 : d = 0 := norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg d]) (norm_nonneg d))
  exact sub_eq_zero.1 hd0

/-- Gradient vector belongs to `∂φ(z)` for a globally convex differentiable function on
`JointSpace n p`. -/
theorem differentiableAt_gradient_mem_subdifferential {n p : ℕ} {φ : JointSpace n p → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {z : JointSpace n p} (hd : DifferentiableAt ℝ φ z) :
    gradient φ z ∈ subdifferential (innerₗ (JointSpace n p)) (fun w ↦ (φ w : EReal)) z :=
  hasGradientAt_mem_subdifferential hφ hd.hasGradientAt

/-- Subdifferential equals `{gradient φ z}` for a globally convex differentiable function on
`JointSpace n p`. -/
theorem differentiableAt_subdifferential_eq_singleton_gradient {n p : ℕ} {φ : JointSpace n p → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {z : JointSpace n p} (hd : DifferentiableAt ℝ φ z) :
    subdifferential (innerₗ (JointSpace n p)) (fun w ↦ (φ w : EReal)) z = {gradient φ z} :=
  hasGradientAt_subdifferential_eq_singleton hφ hd.hasGradientAt

/-- Smooth KKT system at `x` for `NLP(y)` expressed directly in terms of `gradient f` and
`gradient (g i)`. -/
def IsSmoothFeasibleKKT {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin p)) (lam : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ lam i) ∧
  (∀ i : Fin m, lam i * g i (WithLp.toLp 2 (x, y)) = 0) ∧
  -((gradient f (WithLp.toLp 2 (x, y))).fst +
    ∑ i : Fin m, lam i • (gradient (g i) (WithLp.toLp 2 (x, y))).fst) ∈ normalCone X x

lemma isSmoothFeasibleKKT_def {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin p)) (lam : Fin m → ℝ) :
    IsSmoothFeasibleKKT f g X x y lam ↔
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, lam i * g i (WithLp.toLp 2 (x, y)) = 0) ∧
      -((gradient f (WithLp.toLp 2 (x, y))).fst +
        ∑ i : Fin m, lam i • (gradient (g i) (WithLp.toLp 2 (x, y))).fst) ∈ normalCone X x :=
  Iff.rfl

@[simp]
lemma isSmoothFeasibleKKT_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ} :
    IsSmoothFeasibleKKT f g X x y lam ↔
      (∀ i : Fin m, 0 ≤ lam i) ∧
      (∀ i : Fin m, lam i * g i (WithLp.toLp 2 (x, y)) = 0) ∧
      -((gradient f (WithLp.toLp 2 (x, y))).fst +
        ∑ i : Fin m, lam i • (gradient (g i) (WithLp.toLp 2 (x, y))).fst) ∈ normalCone X x :=
  Iff.rfl

/-- Uniqueness of feasible KKT subgradients when `f` and `g_i` are differentiable: any
`IsFeasibleKKT` tuple agrees with `gradient f` and `gradient (g i)`. -/
theorem isFeasibleKKT_eq_gradient_of_differentiable {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    (hf_diff : DifferentiableAt ℝ f (WithLp.toLp 2 (x, y)))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) (WithLp.toLp 2 (x, y)))
    {lam : Fin m → ℝ} {alpha : EuclideanSpace ℝ (Fin n)} {beta : EuclideanSpace ℝ (Fin p)}
    {xi : Fin m → EuclideanSpace ℝ (Fin n)} {eta : Fin m → EuclideanSpace ℝ (Fin p)}
    (hkkt : IsFeasibleKKT f g X x y lam alpha beta xi eta) :
    WithLp.toLp 2 (alpha, beta) = gradient f (WithLp.toLp 2 (x, y)) ∧
    ∀ i : Fin m, WithLp.toLp 2 (xi i, eta i) = gradient (g i) (WithLp.toLp 2 (x, y)) := by
  obtain ⟨_, _, _, hf_sub, hg_sub⟩ := isFeasibleKKT_iff.1 hkkt
  refine ⟨?_, fun i ↦ ?_⟩
  · simpa [differentiableAt_subdifferential_eq_singleton_gradient hf_conv hf_diff] using hf_sub
  · simpa [differentiableAt_subdifferential_eq_singleton_gradient (hg_conv i) (hg_diff i)]
      using hg_sub i

theorem isSmoothFeasibleKKT_iff_isFeasibleKKT {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin p)}
    (hf_diff : DifferentiableAt ℝ f (WithLp.toLp 2 (x, y)))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) (WithLp.toLp 2 (x, y)))
    {lam : Fin m → ℝ} :
    IsSmoothFeasibleKKT f g X x y lam ↔
      IsFeasibleKKT f g X x y lam
        (gradient f (WithLp.toLp 2 (x, y))).fst (gradient f (WithLp.toLp 2 (x, y))).snd
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (x, y))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (x, y))).snd) := by
  rw [isSmoothFeasibleKKT_iff, isFeasibleKKT_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, ?_, fun i ↦ ?_⟩
    · rw [toLp_fst_snd_eq]
      exact differentiableAt_gradient_mem_subdifferential hf_conv hf_diff
    · rw [toLp_fst_snd_eq]
      exact differentiableAt_gradient_mem_subdifferential (hg_conv i) (hg_diff i)
  · rintro ⟨h1, h2, h3, _, _⟩; exact ⟨h1, h2, h3⟩

/-- Existence of smooth feasible KKT multipliers at any optimal solution `x_j` of `NLP(y_j)` under
`IsSmoothMINLPStanding` and Slater CQ `(A1)`. -/
theorem exists_isSmoothFeasibleKKT_of_isNLPOptimal {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    (hslater : HasMINLPSlater g X Y) {yJ : EuclideanSpace ℝ (Fin p)}
    (hyJ : yJ ∈ feasibleYSet g X Y) {xJ : EuclideanSpace ℝ (Fin n)}
    (hopt : IsNLPOptimal f g X yJ xJ) :
    ∃ lam : Fin m → ℝ, IsSmoothFeasibleKKT f g X xJ yJ lam := by
  obtain ⟨lam, alpha, beta, xi, eta, hkkt⟩ :=
    exists_isFeasibleKKT_of_isNLPOptimal hsmooth.toMINLPStanding hslater hyJ hopt
  have hstand := isMINLPStanding_iff.1 hsmooth.toMINLPStanding
  obtain ⟨hf_eq, hg_eq⟩ := isFeasibleKKT_eq_gradient_of_differentiable hstand.1 hstand.2.2.1
    (hsmooth.differentiable_f _) (fun i ↦ hsmooth.differentiable_g i _) hkkt
  have ha : alpha = (gradient f (WithLp.toLp 2 (xJ, yJ))).fst :=
    congrArg WithLp.fst hf_eq
  have hx : ∀ i, xi i = (gradient (g i) (WithLp.toLp 2 (xJ, yJ))).fst := fun i ↦
    congrArg WithLp.fst (hg_eq i)
  refine ⟨lam, isSmoothFeasibleKKT_iff.2 ⟨(isFeasibleKKT_iff.1 hkkt).1,
    (isFeasibleKKT_iff.1 hkkt).2.1, ?_⟩⟩
  simpa [ha, hx] using (isFeasibleKKT_iff.1 hkkt).2.2.1

/-- Smooth infeasible-subproblem KKT condition at `x_l ∈ X` solving `F(y_l)'`. -/
def IsSmoothInfeasibleKKT {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (xL : EuclideanSpace ℝ (Fin n))
    (yL : EuclideanSpace ℝ (Fin p)) (lam : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) < 0 → lam i = 0) ∧
  (∀ i : Fin m, 0 < g i (WithLp.toLp 2 (xL, yL)) → lam i = 1) ∧
  (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) = 0 → lam i ∈ Set.Icc (0 : ℝ) 1) ∧
  -(∑ i : Fin m, lam i • (gradient (g i) (WithLp.toLp 2 (xL, yL))).fst) ∈ normalCone X xL

lemma isSmoothInfeasibleKKT_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (xL : EuclideanSpace ℝ (Fin n))
    (yL : EuclideanSpace ℝ (Fin p)) (lam : Fin m → ℝ) :
    IsSmoothInfeasibleKKT g X xL yL lam ↔
      (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) < 0 → lam i = 0) ∧
      (∀ i : Fin m, 0 < g i (WithLp.toLp 2 (xL, yL)) → lam i = 1) ∧
      (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) = 0 → lam i ∈ Set.Icc (0 : ℝ) 1) ∧
      -(∑ i : Fin m, lam i • (gradient (g i) (WithLp.toLp 2 (xL, yL))).fst) ∈ normalCone X xL :=
  Iff.rfl

@[simp]
lemma isSmoothInfeasibleKKT_iff {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xL : EuclideanSpace ℝ (Fin n)}
    {yL : EuclideanSpace ℝ (Fin p)} {lam : Fin m → ℝ} :
    IsSmoothInfeasibleKKT g X xL yL lam ↔
      (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) < 0 → lam i = 0) ∧
      (∀ i : Fin m, 0 < g i (WithLp.toLp 2 (xL, yL)) → lam i = 1) ∧
      (∀ i : Fin m, g i (WithLp.toLp 2 (xL, yL)) = 0 → lam i ∈ Set.Icc (0 : ℝ) 1) ∧
      -(∑ i : Fin m, lam i • (gradient (g i) (WithLp.toLp 2 (xL, yL))).fst) ∈ normalCone X xL :=
  Iff.rfl

theorem isSmoothInfeasibleKKT_iff_isInfeasibleKKT {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    {xL : EuclideanSpace ℝ (Fin n)} {yL : EuclideanSpace ℝ (Fin p)}
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) (WithLp.toLp 2 (xL, yL)))
    {lam : Fin m → ℝ} :
    IsSmoothInfeasibleKKT g X xL yL lam ↔
      IsInfeasibleKKT g X xL yL lam
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xL, yL))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xL, yL))).snd) := by
  rw [isSmoothInfeasibleKKT_iff, isInfeasibleKKT_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4, fun i ↦ by
      rw [toLp_fst_snd_eq]
      exact differentiableAt_gradient_mem_subdifferential (hg_conv i) (hg_diff i)⟩
  · rintro ⟨h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩

/-- Existence of smooth infeasible KKT multipliers at any minimizer `x_l` of `F(y_l)'` under
`IsSmoothMINLPStanding`. -/
theorem exists_isSmoothInfeasibleKKT_of_isInfeasOpt {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    {yL : EuclideanSpace ℝ (Fin p)} {xL : EuclideanSpace ℝ (Fin n)}
    (hopt : IsInfeasOpt g X yL xL) :
    ∃ lam : Fin m → ℝ, IsSmoothInfeasibleKKT g X xL yL lam := by
  obtain ⟨lam, xi, eta, hkkt⟩ := exists_isInfeasibleKKT_of_isInfeasOpt hsmooth.toMINLPStanding hopt
  have hstand := isMINLPStanding_iff.1 hsmooth.toMINLPStanding
  have hsub := (isInfeasibleKKT_iff.1 hkkt).2.2.2.2
  have hxg : ∀ i, xi i = (gradient (g i) (WithLp.toLp 2 (xL, yL))).fst := fun i ↦ by
    have heq : WithLp.toLp 2 (xi i, eta i) = gradient (g i) (WithLp.toLp 2 (xL, yL)) := by
      simpa [differentiableAt_subdifferential_eq_singleton_gradient (hstand.2.2.1 i)
        (hsmooth.differentiable_g i _)] using hsub i
    exact congrArg WithLp.fst heq
  refine ⟨lam, isSmoothInfeasibleKKT_iff.2 ⟨(isInfeasibleKKT_iff.1 hkkt).1,
    (isInfeasibleKKT_iff.1 hkkt).2.1, (isInfeasibleKKT_iff.1 hkkt).2.2.1, ?_⟩⟩
  simpa [hxg] using (isInfeasibleKKT_iff.1 hkkt).2.2.2.1

/-! ### 2. Smooth Scaling Parameters and Full Master Equivalences -/

/-- Smooth specialization of `Π_k` (Section 3.4, lines 1019–1021) using `gradient (g i)`. -/
noncomputable def smoothPiParam {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xJ : EuclideanSpace ℝ (Fin n)) (yJ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  piParam g X Y xJ yJ
    (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xJ, yJ))).fst)
    (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xJ, yJ))).snd)

lemma smoothPiParam_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xJ : EuclideanSpace ℝ (Fin n)) (yJ : EuclideanSpace ℝ (Fin p)) :
    smoothPiParam g X Y xJ yJ =
      piParam g X Y xJ yJ
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xJ, yJ))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xJ, yJ))).snd) := by
  rfl

/-- Smooth specialization of `ρ_k > 0` (`\eqref{3.33-251030}`, repaired to require `0 < Π_k`). -/
noncomputable def smoothRhoParam {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xJ : EuclideanSpace ℝ (Fin n)) (yJ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  rhoParam g X Y xJ yJ
    (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xJ, yJ))).fst)
    (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xJ, yJ))).snd)

lemma smoothRhoParam_def {n p m : ℕ} (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xJ : EuclideanSpace ℝ (Fin n)) (yJ : EuclideanSpace ℝ (Fin p)) :
    smoothRhoParam g X Y xJ yJ =
      rhoParam g X Y xJ yJ
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xJ, yJ))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xJ, yJ))).snd) := by
  rfl

theorem smoothRhoParam_pos {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xJ : EuclideanSpace ℝ (Fin n)} {yJ : EuclideanSpace ℝ (Fin p)}
    (hxJ : xJ ∈ nlpFeasibleSet g X yJ) :
    0 < smoothRhoParam g X Y xJ yJ :=
  rhoParam_pos hxJ

/-- Feasible set of the full smooth New OA master MILP (`\eqref{3.28-251030}` with gradients). -/
noncomputable def smoothNewMasterSet {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) : Set (JointSpace n p × ℝ) :=
  {q | q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧
    (∀ yJ ∈ feasibleYSet g X Y,
      f (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪gradient f (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ q.2) ∧
    (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) +
        smoothRhoParam g X Y (xT yJ) yJ *
          ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ 0) ∧
    (∀ yL ∈ infeasibleYSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xS yL, yL)) +
        ⟪gradient (g i) (WithLp.toLp 2 (xS yL, yL)), q.1 - WithLp.toLp 2 (xS yL, yL)⟫_ℝ ≤ 0)}

@[simp]
lemma mem_smoothNewMasterSet_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)} {q : JointSpace n p × ℝ} :
    q ∈ smoothNewMasterSet f g X Y xT xS ↔
      q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧
      (∀ yJ ∈ feasibleYSet g X Y,
        f (WithLp.toLp 2 (xT yJ, yJ)) +
          ⟪gradient f (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ q.2) ∧
      (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin m,
        g i (WithLp.toLp 2 (xT yJ, yJ)) +
          smoothRhoParam g X Y (xT yJ) yJ *
            ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)),
              q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ 0) ∧
      (∀ yL ∈ infeasibleYSet g X Y, ∀ i : Fin m,
        g i (WithLp.toLp 2 (xS yL, yL)) +
          ⟪gradient (g i) (WithLp.toLp 2 (xS yL, yL)),
            q.1 - WithLp.toLp 2 (xS yL, yL)⟫_ℝ ≤ 0) :=
  Iff.rfl

lemma smoothNewMasterSet_eq_mpSet {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    smoothNewMasterSet f g X Y xT xS =
      mpSet f g X Y xT
        (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
        (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
        (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
        (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
        (fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ)
        xS
        (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
        (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) := by
  ext q
  simp only [mem_smoothNewMasterSet_iff, mem_mpSet_iff, smoothRhoParam_def, inner_pair_fst_snd]

/-- Feasible set of the full classical OA master MILP (`\eqref{3.28-251030}` with `ρ_j = 1`). -/
noncomputable def classicOAMasterSet {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) : Set (JointSpace n p × ℝ) :=
  {q | q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧
    (∀ yJ ∈ feasibleYSet g X Y,
      f (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪gradient f (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ q.2) ∧
    (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ 0) ∧
    (∀ yL ∈ infeasibleYSet g X Y, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xS yL, yL)) +
        ⟪gradient (g i) (WithLp.toLp 2 (xS yL, yL)), q.1 - WithLp.toLp 2 (xS yL, yL)⟫_ℝ ≤ 0)}

@[simp]
lemma mem_classicOAMasterSet_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)} {q : JointSpace n p × ℝ} :
    q ∈ classicOAMasterSet f g X Y xT xS ↔
      q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧
      (∀ yJ ∈ feasibleYSet g X Y,
        f (WithLp.toLp 2 (xT yJ, yJ)) +
          ⟪gradient f (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ q.2) ∧
      (∀ yJ ∈ feasibleYSet g X Y, ∀ i : Fin m,
        g i (WithLp.toLp 2 (xT yJ, yJ)) +
          ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)),
            q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ 0) ∧
      (∀ yL ∈ infeasibleYSet g X Y, ∀ i : Fin m,
        g i (WithLp.toLp 2 (xS yL, yL)) +
          ⟪gradient (g i) (WithLp.toLp 2 (xS yL, yL)),
            q.1 - WithLp.toLp 2 (xS yL, yL)⟫_ℝ ≤ 0) :=
  Iff.rfl

lemma classicOAMasterSet_eq_mpSet {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    classicOAMasterSet f g X Y xT xS =
      mpSet f g X Y xT
        (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
        (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
        (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
        (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
        (fun _ ↦ 1)
        xS
        (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
        (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) := by
  ext q
  simp only [mem_classicOAMasterSet_iff, mem_mpSet_iff, one_mul, inner_pair_fst_snd]

/-- Optimal value of `smoothNewMasterSet`. -/
noncomputable def smoothNewMasterOptVal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ q ∈ smoothNewMasterSet f g X Y xT xS, (q.2 : EReal)

lemma smoothNewMasterOptVal_def {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    smoothNewMasterOptVal f g X Y xT xS =
      ⨅ q ∈ smoothNewMasterSet f g X Y xT xS, (q.2 : EReal) := by
  rfl

/-- Optimal value of `classicOAMasterSet`. -/
noncomputable def classicOAMasterOptVal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) : EReal :=
  ⨅ q ∈ classicOAMasterSet f g X Y xT xS, (q.2 : EReal)

lemma classicOAMasterOptVal_def {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    classicOAMasterOptVal f g X Y xT xS =
      ⨅ q ∈ classicOAMasterSet f g X Y xT xS, (q.2 : EReal) := by
  rfl

/-- Optimality predicate for `smoothNewMasterSet`. -/
def IsSmoothNewMasterOptimal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) (q : JointSpace n p × ℝ) : Prop :=
  q ∈ smoothNewMasterSet f g X Y xT xS ∧
    IsMinOn Prod.snd (smoothNewMasterSet f g X Y xT xS) q

@[simp]
lemma isSmoothNewMasterOptimal_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)} {q : JointSpace n p × ℝ} :
    IsSmoothNewMasterOptimal f g X Y xT xS q ↔
      q ∈ smoothNewMasterSet f g X Y xT xS ∧
        IsMinOn Prod.snd (smoothNewMasterSet f g X Y xT xS) q :=
  Iff.rfl

/-- Optimality predicate for `classicOAMasterSet`. -/
def IsClassicOAMasterOptimal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) (q : JointSpace n p × ℝ) : Prop :=
  q ∈ classicOAMasterSet f g X Y xT xS ∧
    IsMinOn Prod.snd (classicOAMasterSet f g X Y xT xS) q

@[simp]
lemma isClassicOAMasterOptimal_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)} {q : JointSpace n p × ℝ} :
    IsClassicOAMasterOptimal f g X Y xT xS q ↔
      q ∈ classicOAMasterSet f g X Y xT xS ∧
        IsMinOn Prod.snd (classicOAMasterSet f g X Y xT xS) q :=
  Iff.rfl

private lemma smoothNewMasterOptVal_eq_mpOptVal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    mpOptVal f g X Y xT
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ)
      xS
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) =
      smoothNewMasterOptVal f g X Y xT xS := by
  rw [mpOptVal_def, smoothNewMasterOptVal_def, smoothNewMasterSet_eq_mpSet]

private lemma isSmoothNewMasterOptimal_iff_isMPOptimal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) (q : JointSpace n p × ℝ) :
    IsMPOptimal f g X Y xT
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ)
      xS
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) q ↔
      IsSmoothNewMasterOptimal f g X Y xT xS q := by
  rw [isMPOptimal_iff, isSmoothNewMasterOptimal_iff, smoothNewMasterSet_eq_mpSet]

private lemma classicOAMasterOptVal_eq_mpOptVal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    mpOptVal f g X Y xT
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun _ ↦ 1)
      xS
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) =
      classicOAMasterOptVal f g X Y xT xS := by
  rw [mpOptVal_def, classicOAMasterOptVal_def, classicOAMasterSet_eq_mpSet]

private lemma isClassicOAMasterOptimal_iff_isMPOptimal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) (q : JointSpace n p × ℝ) :
    IsMPOptimal f g X Y xT
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun _ ↦ 1)
      xS
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) q ↔
      IsClassicOAMasterOptimal f g X Y xT xS q := by
  rw [isMPOptimal_iff, isClassicOAMasterOptimal_iff, classicOAMasterSet_eq_mpSet]

private lemma lift_smoothFeasibleKKT {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsSmoothFeasibleKKT f g X (xT yJ) yJ lam) :
    ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsFeasibleKKT f g X (xT yJ) yJ lam
        (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst
        (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd) := fun yJ hyJ ↦ by
  have hstand := isMINLPStanding_iff.1 hsmooth.toMINLPStanding
  obtain ⟨lam, hlam⟩ := hKKT_T yJ hyJ
  exact ⟨lam, (isSmoothFeasibleKKT_iff_isFeasibleKKT hstand.1 hstand.2.2.1
    (hsmooth.differentiable_f _) (fun i ↦ hsmooth.differentiable_g i _)).1 hlam⟩

private lemma lift_smoothInfeasibleKKT {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    {xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsSmoothInfeasibleKKT g X (xS yL) yL lam) :
    ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsInfeasibleKKT g X (xS yL) yL lam
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
        (fun i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) := fun yL hyL ↦ by
  have hstand := isMINLPStanding_iff.1 hsmooth.toMINLPStanding
  obtain ⟨lam, hlam⟩ := hKKT_S yL hyL
  exact ⟨lam, (isSmoothInfeasibleKKT_iff_isInfeasibleKKT hstand.2.2.1
    (fun i ↦ hsmooth.differentiable_g i _)).1 hlam⟩

/-- Equivalence between convex MINLP `(P)` and the full smooth New OA master MILP. -/
theorem smoothNewMaster_equiv_minlp {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    (hYfin : (intSubset Y).Finite)
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ))
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsSmoothFeasibleKKT f g X (xT yJ) yJ lam)
    (hxS : ∀ yL ∈ infeasibleYSet g X Y, xS yL ∈ X)
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsSmoothInfeasibleKKT g X (xS yL) yL lam) :
    minlpOptVal f g X Y = smoothNewMasterOptVal f g X Y xT xS ∧
    (∀ z : JointSpace n p, IsMINLPOptimal f g X Y z →
      IsSmoothNewMasterOptimal f g X Y xT xS (z, f z)) ∧
    (∀ q : JointSpace n p × ℝ, IsSmoothNewMasterOptimal f g X Y xT xS q →
      q.1.snd ∈ feasibleYSet g X Y ∧
      IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) ∧
      q.2 = f (WithLp.toLp 2 (xT q.1.snd, q.1.snd))) := by
  have hres := thm_3_2 (rho := fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ)
    hsmooth.toMINLPStanding hYfin hxT (lift_smoothFeasibleKKT hsmooth hKKT_T)
    (fun _ _ ↦ smoothRhoParam_def _ _ _ _ _) hxS (lift_smoothInfeasibleKKT hsmooth hKKT_S)
  rw [smoothNewMasterOptVal_eq_mpOptVal] at hres
  simp_rw [isSmoothNewMasterOptimal_iff_isMPOptimal] at hres
  exact hres

private lemma smooth_feasible_cut_le {n p m : ℕ} {g : Fin m → JointSpace n p → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {Y : Set (EuclideanSpace ℝ (Fin p))}
    (hg_conv : ∀ i : Fin m, ConvexOn ℝ Set.univ (g i))
    (hg_diff : ∀ i : Fin m, Differentiable ℝ (g i))
    {xT : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (yJ : EuclideanSpace ℝ (Fin p)) (w : JointSpace n p) (hw : w ∈ minlpFeasibleSet g X Y)
    (i : Fin m) :
    g i (WithLp.toLp 2 (xT yJ, yJ)) +
      (1 : ℝ) * ⟪WithLp.toLp 2 ((gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst,
        (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd),
        WithLp.toLp 2 (w.fst - xT yJ, w.snd - yJ)⟫_ℝ ≤ 0 := by
  rw [one_mul, toLp_fst_snd_eq, ← sub_toLp_pair]
  have hsub := (mem_subdifferential_coe_iff (innerₗ (JointSpace n p)) (g i)
    (x := WithLp.toLp 2 (xT yJ, yJ))).1
    (differentiableAt_gradient_mem_subdifferential (hg_conv i) (hg_diff i _)) w
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  exact hsub.trans ((mem_minlpFeasibleSet_iff.1 hw).2.2 i)

/-- Equivalence between convex MINLP `(P)` and the full classical OA master MILP (`ρ_j = 1`). -/
theorem classicOAMaster_equiv_minlp {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ))
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsSmoothFeasibleKKT f g X (xT yJ) yJ lam)
    (hxS : ∀ yL ∈ infeasibleYSet g X Y, xS yL ∈ X)
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsSmoothInfeasibleKKT g X (xS yL) yL lam) :
    minlpOptVal f g X Y = classicOAMasterOptVal f g X Y xT xS ∧
    (∀ z : JointSpace n p, IsMINLPOptimal f g X Y z →
      IsClassicOAMasterOptimal f g X Y xT xS (z, f z)) ∧
    (∀ q : JointSpace n p × ℝ, IsClassicOAMasterOptimal f g X Y xT xS q →
      q.1.snd ∈ feasibleYSet g X Y ∧
      IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT q.1.snd, q.1.snd)) ∧
      q.2 = f (WithLp.toLp 2 (xT q.1.snd, q.1.snd))) := by
  have hstand := isMINLPStanding_iff.1 hsmooth.toMINLPStanding
  have hres := thm_3_2_of_rho_pos_cut (rho := fun _ ↦ 1) hsmooth.toMINLPStanding.convex_X
    (fun yJ hyJ ↦ (isNLPOptimal_iff.1 (hxT yJ hyJ)).1) (lift_smoothFeasibleKKT hsmooth hKKT_T)
    (fun _ _ ↦ one_pos)
    (fun yJ _ w hw i ↦ smooth_feasible_cut_le hstand.2.2.1 hsmooth.differentiable_g yJ w hw i)
    hxS (lift_smoothInfeasibleKKT hsmooth hKKT_S)
  rw [classicOAMasterOptVal_eq_mpOptVal] at hres
  simp_rw [isClassicOAMasterOptimal_iff_isMPOptimal] at hres
  exact hres

/-! ### 3. Relaxed Master Programs (`\eqref{3.35-251030}`, `\eqref{3.34-251030}`) -/

/-- Feasible set of the relaxed New OA master program `\widetilde{MP}^k` (`\eqref{3.35-251030}`).
-/
noncomputable def smoothNewMPSet {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) : Set (JointSpace n p × ℝ) :=
  {q | q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧ (q.2 : EReal) < ubdVal f xT Tk ∧
    (∀ yJ ∈ Tk,
      f (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪gradient f (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ q.2) ∧
    (∀ yJ ∈ Tk, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) +
        smoothRhoParam g X Y (xT yJ) yJ *
          ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ 0) ∧
    (∀ yL ∈ Sk, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xS yL, yL)) +
        ⟪gradient (g i) (WithLp.toLp 2 (xS yL, yL)), q.1 - WithLp.toLp 2 (xS yL, yL)⟫_ℝ ≤ 0)}

@[simp]
lemma mem_smoothNewMPSet_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {Tk Sk : Finset (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)} {q : JointSpace n p × ℝ} :
    q ∈ smoothNewMPSet f g X Y Tk Sk xT xS ↔
      q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧ (q.2 : EReal) < ubdVal f xT Tk ∧
      (∀ yJ ∈ Tk,
        f (WithLp.toLp 2 (xT yJ, yJ)) +
          ⟪gradient f (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ q.2) ∧
      (∀ yJ ∈ Tk, ∀ i : Fin m,
        g i (WithLp.toLp 2 (xT yJ, yJ)) +
          smoothRhoParam g X Y (xT yJ) yJ *
            ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)),
              q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ 0) ∧
      (∀ yL ∈ Sk, ∀ i : Fin m,
        g i (WithLp.toLp 2 (xS yL, yL)) +
          ⟪gradient (g i) (WithLp.toLp 2 (xS yL, yL)),
            q.1 - WithLp.toLp 2 (xS yL, yL)⟫_ℝ ≤ 0) :=
  Iff.rfl

lemma smoothNewMPSet_eq_relaxedMPSet {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    smoothNewMPSet f g X Y Tk Sk xT xS =
      relaxedMPSet f g X Y Tk Sk xT
        (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
        (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
        (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
        (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
        (fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ)
        xS
        (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
        (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) := by
  ext q
  simp only [mem_smoothNewMPSet_iff, mem_relaxedMPSet_iff, smoothRhoParam_def,
    inner_pair_fst_snd]

/-- Optimality predicate for `\widetilde{MP}^k` (`\eqref{3.35-251030}`). -/
def IsSmoothNewMPOptimal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) (q : JointSpace n p × ℝ) : Prop :=
  q ∈ smoothNewMPSet f g X Y Tk Sk xT xS ∧
    IsMinOn Prod.snd (smoothNewMPSet f g X Y Tk Sk xT xS) q

@[simp]
lemma isSmoothNewMPOptimal_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {Tk Sk : Finset (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)} {q : JointSpace n p × ℝ} :
    IsSmoothNewMPOptimal f g X Y Tk Sk xT xS q ↔
      q ∈ smoothNewMPSet f g X Y Tk Sk xT xS ∧
        IsMinOn Prod.snd (smoothNewMPSet f g X Y Tk Sk xT xS) q :=
  Iff.rfl

/-- Feasible set of the classical OA relaxed master program `MP^k` (`\eqref{3.34-251030}`). -/
noncomputable def classicOAMPSet {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) : Set (JointSpace n p × ℝ) :=
  {q | q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧ (q.2 : EReal) < ubdVal f xT Tk ∧
    (∀ yJ ∈ Tk,
      f (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪gradient f (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ q.2) ∧
    (∀ yJ ∈ Tk, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xT yJ, yJ)) +
        ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ 0) ∧
    (∀ yL ∈ Sk, ∀ i : Fin m,
      g i (WithLp.toLp 2 (xS yL, yL)) +
        ⟪gradient (g i) (WithLp.toLp 2 (xS yL, yL)), q.1 - WithLp.toLp 2 (xS yL, yL)⟫_ℝ ≤ 0)}

@[simp]
lemma mem_classicOAMPSet_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {Tk Sk : Finset (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)} {q : JointSpace n p × ℝ} :
    q ∈ classicOAMPSet f g X Y Tk Sk xT xS ↔
      q.1.fst ∈ X ∧ q.1.snd ∈ intSubset Y ∧ (q.2 : EReal) < ubdVal f xT Tk ∧
      (∀ yJ ∈ Tk,
        f (WithLp.toLp 2 (xT yJ, yJ)) +
          ⟪gradient f (WithLp.toLp 2 (xT yJ, yJ)), q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ q.2) ∧
      (∀ yJ ∈ Tk, ∀ i : Fin m,
        g i (WithLp.toLp 2 (xT yJ, yJ)) +
          ⟪gradient (g i) (WithLp.toLp 2 (xT yJ, yJ)),
            q.1 - WithLp.toLp 2 (xT yJ, yJ)⟫_ℝ ≤ 0) ∧
      (∀ yL ∈ Sk, ∀ i : Fin m,
        g i (WithLp.toLp 2 (xS yL, yL)) +
          ⟪gradient (g i) (WithLp.toLp 2 (xS yL, yL)),
            q.1 - WithLp.toLp 2 (xS yL, yL)⟫_ℝ ≤ 0) :=
  Iff.rfl

lemma classicOAMPSet_eq_relaxedMPSet {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    classicOAMPSet f g X Y Tk Sk xT xS =
      relaxedMPSet f g X Y Tk Sk xT
        (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
        (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
        (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
        (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
        (fun _ ↦ 1)
        xS
        (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
        (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) := by
  ext q
  simp only [mem_classicOAMPSet_iff, mem_relaxedMPSet_iff, one_mul, inner_pair_fst_snd]

/-- Optimality predicate for `MP^k` (`\eqref{3.34-251030}`). -/
def IsClassicOAMPOptimal {n p m : ℕ} (f : JointSpace n p → ℝ)
    (g : Fin m → JointSpace n p → ℝ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (Y : Set (EuclideanSpace ℝ (Fin p))) (Tk Sk : Finset (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) (q : JointSpace n p × ℝ) : Prop :=
  q ∈ classicOAMPSet f g X Y Tk Sk xT xS ∧
    IsMinOn Prod.snd (classicOAMPSet f g X Y Tk Sk xT xS) q

@[simp]
lemma isClassicOAMPOptimal_iff {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} {Tk Sk : Finset (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)} {q : JointSpace n p × ℝ} :
    IsClassicOAMPOptimal f g X Y Tk Sk xT xS q ↔
      q ∈ classicOAMPSet f g X Y Tk Sk xT xS ∧
        IsMinOn Prod.snd (classicOAMPSet f g X Y Tk Sk xT xS) q :=
  Iff.rfl

/-- Single iteration of Algorithm 2 (New OA Algorithm for smooth convex MINLP, lines 1067–1096). -/
structure Alg2Step {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (Tk Sk Tk' Sk' : Finset (EuclideanSpace ℝ (Fin p))) (y' : EuclideanSpace ℝ (Fin p)) : Prop where
  step_nonempty :
    (smoothNewMPSet f g X Y Tk Sk xT xS).Nonempty →
      ∃ q ∈ smoothNewMPSet f g X Y Tk Sk xT xS,
        (Tk.Nonempty → IsSmoothNewMPOptimal f g X Y Tk Sk xT xS q) ∧
        y' = q.1.snd ∧
        ((y' ∈ feasibleYSet g X Y ∧ Tk' = insert y' Tk ∧ Sk' = Sk) ∨
         (y' ∈ infeasibleYSet g X Y ∧ Tk' = Tk ∧ Sk' = insert y' Sk))
  step_empty : smoothNewMPSet f g X Y Tk Sk xT xS = ∅ → Tk' = Tk ∧ Sk' = Sk

/-- Full execution sequence of Algorithm 2 (lines 1067–1096). -/
structure Alg2Run {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) where
  /-- Feasible integer iterate history `T^k`. -/
  Tk : ℕ → Finset (EuclideanSpace ℝ (Fin p))
  /-- Infeasible integer iterate history `S^k`. -/
  Sk : ℕ → Finset (EuclideanSpace ℝ (Fin p))
  /-- Generated integer iterate sequence `y^k`. -/
  ySeq : ℕ → EuclideanSpace ℝ (Fin p)
  init_Tk : Tk 0 = ∅
  init_Sk : Sk 0 = ∅
  init_y : ySeq 0 ∈ intSubset Y
  step : ∀ k : ℕ, Alg2Step f g X Y xT xS (Tk k) (Sk k) (Tk (k + 1)) (Sk (k + 1)) (ySeq (k + 1))

/-- Every `Alg2Run` is an `Alg1Run` using gradients and `smoothRhoParam`. -/
noncomputable def Alg2Run.toAlg1Run {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (run : Alg2Run f g X Y xT xS) :
    Alg1Run f g X Y xT
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ)
      xS
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) where
  Tk := run.Tk
  Sk := run.Sk
  ySeq := run.ySeq
  init_Tk := run.init_Tk
  init_Sk := run.init_Sk
  init_y := run.init_y
  step k :=
    { step_nonempty := fun hne ↦ by
        rw [← smoothNewMPSet_eq_relaxedMPSet] at hne ⊢
        simpa only [isSmoothNewMPOptimal_iff, isRelaxedMPOptimal_iff,
          smoothNewMPSet_eq_relaxedMPSet] using (run.step k).step_nonempty hne
      step_empty := fun heq ↦ by
        rw [← smoothNewMPSet_eq_relaxedMPSet] at heq
        exact (run.step k).step_empty heq }

/-- Single iteration of Algorithm 3 (Classical OA Algorithm, lines 1118–1147). -/
structure Alg3Step {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (Tk Sk Tk' Sk' : Finset (EuclideanSpace ℝ (Fin p))) (y' : EuclideanSpace ℝ (Fin p)) : Prop where
  step_nonempty :
    (classicOAMPSet f g X Y Tk Sk xT xS).Nonempty →
      ∃ q ∈ classicOAMPSet f g X Y Tk Sk xT xS,
        (Tk.Nonempty → IsClassicOAMPOptimal f g X Y Tk Sk xT xS q) ∧
        y' = q.1.snd ∧
        ((y' ∈ feasibleYSet g X Y ∧ Tk' = insert y' Tk ∧ Sk' = Sk) ∨
         (y' ∈ infeasibleYSet g X Y ∧ Tk' = Tk ∧ Sk' = insert y' Sk))
  step_empty : classicOAMPSet f g X Y Tk Sk xT xS = ∅ → Tk' = Tk ∧ Sk' = Sk

/-- Full execution sequence of Algorithm 3 (lines 1118–1147). -/
structure Alg3Run {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) where
  /-- Feasible integer iterate history `T^k`. -/
  Tk : ℕ → Finset (EuclideanSpace ℝ (Fin p))
  /-- Infeasible integer iterate history `S^k`. -/
  Sk : ℕ → Finset (EuclideanSpace ℝ (Fin p))
  /-- Generated integer iterate sequence `y^k`. -/
  ySeq : ℕ → EuclideanSpace ℝ (Fin p)
  init_Tk : Tk 0 = ∅
  init_Sk : Sk 0 = ∅
  init_y : ySeq 0 ∈ intSubset Y
  step : ∀ k : ℕ, Alg3Step f g X Y xT xS (Tk k) (Sk k) (Tk (k + 1)) (Sk (k + 1)) (ySeq (k + 1))

/-- Every `Alg3Run` is an `Alg1Run` using gradients and constant scaling `ρ = 1`. -/
noncomputable def Alg3Run.toAlg1Run {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))}
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (run : Alg3Run f g X Y xT xS) :
    Alg1Run f g X Y xT
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
      (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
      (fun _ ↦ 1)
      xS
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
      (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd) where
  Tk := run.Tk
  Sk := run.Sk
  ySeq := run.ySeq
  init_Tk := run.init_Tk
  init_Sk := run.init_Sk
  init_y := run.init_y
  step k :=
    { step_nonempty := fun hne ↦ by
        rw [← classicOAMPSet_eq_relaxedMPSet] at hne ⊢
        simpa only [isClassicOAMPOptimal_iff, isRelaxedMPOptimal_iff,
          classicOAMPSet_eq_relaxedMPSet] using (run.step k).step_nonempty hne
      step_empty := fun heq ↦ by
        rw [← classicOAMPSet_eq_relaxedMPSet] at heq
        exact (run.step k).step_empty heq }

/-- Existence of an Algorithm 2 execution sequence whenever `X` is compact and `Y ∩ ℤ^p` is
finite nonempty. -/
theorem exists_alg2Run {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (hX_comp : IsCompact X) (hYfin : (intSubset Y).Finite) (hYne : (intSubset Y).Nonempty)
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    Nonempty (Alg2Run f g X Y xT xS) := by
  obtain ⟨r⟩ := exists_alg1Run f g X Y hX_comp hYfin hYne xT
    (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
    (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
    (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
    (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
    (fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ)
    xS
    (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
    (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd)
  exact ⟨{
    Tk := r.Tk, Sk := r.Sk, ySeq := r.ySeq, init_Tk := r.init_Tk, init_Sk := r.init_Sk,
    init_y := r.init_y, step := fun k ↦
      { step_nonempty := fun hne ↦ by
          rw [smoothNewMPSet_eq_relaxedMPSet] at hne ⊢
          simpa only [isSmoothNewMPOptimal_iff, isRelaxedMPOptimal_iff,
            smoothNewMPSet_eq_relaxedMPSet] using (r.step k).step_nonempty hne
        step_empty := fun heq ↦ by
          rw [smoothNewMPSet_eq_relaxedMPSet] at heq
          exact (r.step k).step_empty heq } }⟩

/-- Existence of an Algorithm 3 execution sequence whenever `X` is compact and `Y ∩ ℤ^p` is
finite nonempty. -/
theorem exists_alg3Run {n p m : ℕ} (f : JointSpace n p → ℝ) (g : Fin m → JointSpace n p → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (Y : Set (EuclideanSpace ℝ (Fin p)))
    (hX_comp : IsCompact X) (hYfin : (intSubset Y).Finite) (hYne : (intSubset Y).Nonempty)
    (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)) :
    Nonempty (Alg3Run f g X Y xT xS) := by
  obtain ⟨r⟩ := exists_alg1Run f g X Y hX_comp hYfin hYne xT
    (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).fst)
    (fun yJ ↦ (gradient f (WithLp.toLp 2 (xT yJ, yJ))).snd)
    (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).fst)
    (fun yJ i ↦ (gradient (g i) (WithLp.toLp 2 (xT yJ, yJ))).snd)
    (fun _ ↦ 1)
    xS
    (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).fst)
    (fun yL i ↦ (gradient (g i) (WithLp.toLp 2 (xS yL, yL))).snd)
  exact ⟨{
    Tk := r.Tk, Sk := r.Sk, ySeq := r.ySeq, init_Tk := r.init_Tk, init_Sk := r.init_Sk,
    init_y := r.init_y, step := fun k ↦
      { step_nonempty := fun hne ↦ by
          rw [classicOAMPSet_eq_relaxedMPSet] at hne ⊢
          simpa only [isClassicOAMPOptimal_iff, isRelaxedMPOptimal_iff,
            classicOAMPSet_eq_relaxedMPSet] using (r.step k).step_nonempty hne
        step_empty := fun heq ↦ by
          rw [classicOAMPSet_eq_relaxedMPSet] at heq
          exact (r.step k).step_empty heq } }⟩

/-- Finite termination of Algorithm 2 (smooth New OA, lines 1067–1096). -/
theorem thm_alg2_finite_termination {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    (hYfin : (intSubset Y).Finite)
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ))
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsSmoothFeasibleKKT f g X (xT yJ) yJ lam)
    (hxS : ∀ yL ∈ infeasibleYSet g X Y, xS yL ∈ X)
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsSmoothInfeasibleKKT g X (xS yL) yL lam)
    (run : Alg2Run f g X Y xT xS) :
    ∃ K : ℕ,
      smoothNewMPSet f g X Y (run.Tk K) (run.Sk K) xT xS = ∅ ∧
      ((run.Tk K = ∅ ∧ minlpFeasibleSet g X Y = ∅) ∨
       (∃ yStar ∈ run.Tk K, IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar)))) := by
  have hterm := thm_3_3_finite_termination
    (rho := fun yJ ↦ smoothRhoParam g X Y (xT yJ) yJ) hsmooth.toMINLPStanding hYfin hxT
    (lift_smoothFeasibleKKT hsmooth hKKT_T) (fun _ _ ↦ smoothRhoParam_def _ _ _ _ _) hxS
    (lift_smoothInfeasibleKKT hsmooth hKKT_S) run.toAlg1Run
  obtain ⟨K, hK₁, hK₂⟩ := hterm
  refine ⟨K, ?_, hK₂⟩
  rw [smoothNewMPSet_eq_relaxedMPSet]
  exact hK₁

/-- Finite termination of Algorithm 3 (classical OA, lines 1118–1147). -/
theorem thm_alg3_finite_termination {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    (hYfin : (intSubset Y).Finite)
    {xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    (hxT : ∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ))
    (hKKT_T : ∀ yJ ∈ feasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsSmoothFeasibleKKT f g X (xT yJ) yJ lam)
    (hxS : ∀ yL ∈ infeasibleYSet g X Y, xS yL ∈ X)
    (hKKT_S : ∀ yL ∈ infeasibleYSet g X Y, ∃ lam : Fin m → ℝ,
      IsSmoothInfeasibleKKT g X (xS yL) yL lam)
    (run : Alg3Run f g X Y xT xS) :
    ∃ K : ℕ,
      classicOAMPSet f g X Y (run.Tk K) (run.Sk K) xT xS = ∅ ∧
      ((run.Tk K = ∅ ∧ minlpFeasibleSet g X Y = ∅) ∨
       (∃ yStar ∈ run.Tk K, IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar)))) := by
  have hstand := isMINLPStanding_iff.1 hsmooth.toMINLPStanding
  have hterm := thm_3_3_finite_termination_of_rho_pos_cut (rho := fun _ ↦ 1)
    hsmooth.toMINLPStanding.convex_X hYfin
    (fun yJ hyJ ↦ (isNLPOptimal_iff.1 (hxT yJ hyJ)).1) (lift_smoothFeasibleKKT hsmooth hKKT_T)
    (fun _ _ ↦ one_pos)
    (fun yJ _ w hw i ↦ smooth_feasible_cut_le hstand.2.2.1 hsmooth.differentiable_g yJ w hw i)
    hxS (lift_smoothInfeasibleKKT hsmooth hKKT_S) run.toAlg1Run
  obtain ⟨K, hK₁, hK₂⟩ := hterm
  refine ⟨K, ?_, hK₂⟩
  rw [classicOAMPSet_eq_relaxedMPSet]
  exact hK₁

private lemma exists_smooth_oa_data_of_slater {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    (hslater : HasMINLPSlater g X Y) :
    ∃ xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n),
      (∀ yJ ∈ feasibleYSet g X Y, IsNLPOptimal f g X yJ (xT yJ) ∧
        ∃ lam : Fin m → ℝ, IsSmoothFeasibleKKT f g X (xT yJ) yJ lam) ∧
      (∀ yL ∈ infeasibleYSet g X Y, IsInfeasOpt g X yL (xS yL) ∧
        ∃ lam : Fin m → ℝ, IsSmoothInfeasibleKKT g X (xS yL) yL lam) := by
  classical
  have hT_ex : ∀ yJ : EuclideanSpace ℝ (Fin p), ∃ xJ : EuclideanSpace ℝ (Fin n),
      yJ ∈ feasibleYSet g X Y → IsNLPOptimal f g X yJ xJ ∧
        ∃ lam : Fin m → ℝ, IsSmoothFeasibleKKT f g X xJ yJ lam := by
    intro yJ
    by_cases hyJ : yJ ∈ feasibleYSet g X Y
    · obtain ⟨xJ, hxJ⟩ := exists_isNLPOptimal_of_mem_feasibleYSet hsmooth.toMINLPStanding hyJ
      obtain ⟨lam, hlam⟩ := exists_isSmoothFeasibleKKT_of_isNLPOptimal hsmooth hslater hyJ hxJ
      exact ⟨xJ, fun _ ↦ ⟨hxJ, lam, hlam⟩⟩
    · exact ⟨0, fun h ↦ absurd h hyJ⟩
  have hS_ex : ∀ yL : EuclideanSpace ℝ (Fin p), ∃ xL : EuclideanSpace ℝ (Fin n),
      yL ∈ infeasibleYSet g X Y → IsInfeasOpt g X yL xL ∧
        ∃ lam : Fin m → ℝ, IsSmoothInfeasibleKKT g X xL yL lam := by
    intro yL
    by_cases hyL : yL ∈ infeasibleYSet g X Y
    · obtain ⟨xL, hxL⟩ := hsmooth.toMINLPStanding.exists_isInfeasOpt yL
      obtain ⟨lam, hlam⟩ := exists_isSmoothInfeasibleKKT_of_isInfeasOpt hsmooth hxL
      exact ⟨xL, fun _ ↦ ⟨hxL, lam, hlam⟩⟩
    · exact ⟨0, fun h ↦ absurd h hyL⟩
  choose xT hxT using hT_ex; choose xS hxS using hS_ex
  exact ⟨xT, xS, fun yJ hyJ ↦ hxT yJ hyJ, fun yL hyL ↦ hxS yL hyL⟩

/-- End-to-end existence and finite termination for Algorithm 2 under `IsSmoothMINLPStanding`,
Slater CQ `(A1)`, and finite nonempty `Y ∩ ℤ^p`. -/
theorem thm_alg2_exists_terminating_run_of_slater {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    (hslater : HasMINLPSlater g X Y) (hYfin : (intSubset Y).Finite)
    (hYne : (intSubset Y).Nonempty) :
    ∃ (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
      (run : Alg2Run f g X Y xT xS) (K : ℕ),
      smoothNewMPSet f g X Y (run.Tk K) (run.Sk K) xT xS = ∅ ∧
      ((run.Tk K = ∅ ∧ minlpFeasibleSet g X Y = ∅) ∨
       (∃ yStar ∈ run.Tk K, IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar)))) := by
  obtain ⟨xT, xS, hT, hS⟩ := exists_smooth_oa_data_of_slater hsmooth hslater
  obtain ⟨run⟩ := exists_alg2Run f g X Y hsmooth.toMINLPStanding.isCompact_X hYfin hYne xT xS
  obtain ⟨K, hK⟩ := thm_alg2_finite_termination hsmooth hYfin (fun yJ hyJ ↦ (hT yJ hyJ).1)
    (fun yJ hyJ ↦ (hT yJ hyJ).2) (fun yL hyL ↦ (isInfeasOpt_iff.1 (hS yL hyL).1).1)
    (fun yL hyL ↦ (hS yL hyL).2) run
  exact ⟨xT, xS, run, K, hK⟩

/-- End-to-end existence and finite termination for Algorithm 3 (classical OA) under
`IsSmoothMINLPStanding`, Slater CQ `(A1)`, and finite nonempty `Y ∩ ℤ^p`. -/
theorem thm_alg3_exists_terminating_run_of_slater {n p m : ℕ} {f : JointSpace n p → ℝ}
    {g : Fin m → JointSpace n p → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {Y : Set (EuclideanSpace ℝ (Fin p))} (hsmooth : IsSmoothMINLPStanding f g X Y)
    (hslater : HasMINLPSlater g X Y) (hYfin : (intSubset Y).Finite)
    (hYne : (intSubset Y).Nonempty) :
    ∃ (xT xS : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
      (run : Alg3Run f g X Y xT xS) (K : ℕ),
      classicOAMPSet f g X Y (run.Tk K) (run.Sk K) xT xS = ∅ ∧
      ((run.Tk K = ∅ ∧ minlpFeasibleSet g X Y = ∅) ∨
       (∃ yStar ∈ run.Tk K, IsMINLPOptimal f g X Y (WithLp.toLp 2 (xT yStar, yStar)))) := by
  obtain ⟨xT, xS, hT, hS⟩ := exists_smooth_oa_data_of_slater hsmooth hslater
  obtain ⟨run⟩ := exists_alg3Run f g X Y hsmooth.toMINLPStanding.isCompact_X hYfin hYne xT xS
  obtain ⟨K, hK⟩ := thm_alg3_finite_termination hsmooth hYfin (fun yJ hyJ ↦ (hT yJ hyJ).1)
    (fun yJ hyJ ↦ (hT yJ hyJ).2) (fun yL hyL ↦ (isInfeasOpt_iff.1 (hS yL hyL).1).1)
    (fun yL hyL ↦ (hS yL hyL).2) run
  exact ⟨xT, xS, run, K, hK⟩

end Papers.arxiv_2602_04122
