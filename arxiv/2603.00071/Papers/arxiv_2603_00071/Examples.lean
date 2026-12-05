module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manohar Choudhary, Triloki Nath, Ram K.
   Pandey, "A Generalized Heron-Waist Problem: Optimality Conditions and Convergence Analysis",
   arXiv:2603.00071, https://arxiv.org/abs/2603.00071. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00071.Algorithm
public import Papers.arxiv_2603_00071.Witnesses

import Mathlib.Analysis.InnerProductSpace.Convex
import Papers.arxiv_2603_00071.Connectivity
import Papers.arxiv_2603_00071.Existence
import Papers.arxiv_2603_00071.Uniqueness

/-!
# Generalized Heron–Waist Problem: Concrete Instances

This module formalizes the mathematical problem instances of Section 5 (`Numerical
Illustrations`, lines 1432–1631) of
`Heron_Waist_Final.tex` (`arXiv:2603.00071v1`), while publicly
re-exporting `Papers.arxiv_2603_00071.Witnesses` (`strictWitness_*`,
`additionalWitnesses_theory`, and `extendedConvexityWitness_theory`):

1. **Planar four-chain instance in `EuclideanSpace ℝ (Fin 2)` (`m = 4`)**:
   unit Euclidean disc chain sets centered at `(7, -6), (4, 5), (-3, 4), (-6, -4)`, a closed
   `L^∞` unit square hub set centered at `(1, -1)`, nonuniform weights `ρ = (1, 2, 2, 1)` and
   `ω = (2, 1, 1, 2)`, feasible initial point `ex1Init`, general position (`ex1_isGeneralPosition`),
   existence and uniqueness of the optimal configuration (`ex1_existsUnique_optimal`), `(O1)`–`(O3)`
   equilibrium characterization, and harmonic Projected Subgradient Algorithm (PSA) convergence and
   bounded-run guarantees (`ex1_theory`).
2. **Spatial five-chain instance in `EuclideanSpace ℝ (Fin 3)` (`m = 5`)**:
   unit axis-aligned cube chain sets centered at
   `(-2, -4, 2), (5, 6, 5), (1, 7, 3), (-4, 2, -3), (6, -6, -2)`, a unit Euclidean ball hub set
   centered at `(-1, 2, 1)`, asymmetric weights `ρ = (3/2, 11/10, 6/5, 9/10, 4/5)` and
   `ω = (1, 13/10, 3/2, 1, 19/20)`, feasible initial point `ex2Init`, pairwise disjointness, a
   concrete convex-combination witness showing failure of general position
   (`ex2_not_isGeneralPosition`), existence of optimal solutions (`ex2_exists_optimal`),
   `(O1)`–`(O3)` equilibrium characterization, and harmonic PSA convergence and bounded-run
   guarantees (`ex2_theory`).

Only the mathematical problem instances and their theoretical guarantees in Section 5 are
formalized here; the empirical multi-hundred-thousand-step floating-point Python run tables and CPU
timings reported in Tables 1–4 and Figures 1–2
lie outside formalization scope.

## Main declarations

- **Planar four-chain instance (`m = 4` in `ℝ²`)**:
  `Papers.arxiv_2603_00071.ex1Centers`, `Papers.arxiv_2603_00071.ex1ChainSets`,
  `Papers.arxiv_2603_00071.ex1HubCenter`, `Papers.arxiv_2603_00071.ex1HubSet`,
  `Papers.arxiv_2603_00071.ex1Rho`, `Papers.arxiv_2603_00071.ex1Omega`,
  `Papers.arxiv_2603_00071.ex1Init` (with `_def`/`_apply`/`mem_*_iff` API),
  `Papers.arxiv_2603_00071.ex1_isPolygonalChainWithHub`,
  `Papers.arxiv_2603_00071.ex1_isNondegenerateWeights`,
  `Papers.arxiv_2603_00071.ex1_isGeneralPosition`,
  `Papers.arxiv_2603_00071.ex1_existsUnique_optimal`, `Papers.arxiv_2603_00071.ex1_theory`.
- **Spatial five-chain instance (`m = 5` in `ℝ³`)**:
  `Papers.arxiv_2603_00071.ex2Centers`, `Papers.arxiv_2603_00071.ex2ChainSets`,
  `Papers.arxiv_2603_00071.ex2HubSet`, `Papers.arxiv_2603_00071.ex2Rho`,
  `Papers.arxiv_2603_00071.ex2Omega`, `Papers.arxiv_2603_00071.ex2Init`
  (with `_def`/`_apply`/`mem_*_iff` API), `Papers.arxiv_2603_00071.ex2_disjoint_chain`,
  `Papers.arxiv_2603_00071.ex2_disjoint_hub`,
  `Papers.arxiv_2603_00071.ex2_not_isGeneralPosition`,
  `Papers.arxiv_2603_00071.ex2_exists_optimal`, `Papers.arxiv_2603_00071.ex2_theory`.
- **Re-exported non-vacuity and extended convexity witnesses (`Witnesses`)**:
  `Papers.arxiv_2603_00071.strictWitness_*`,
  `Papers.arxiv_2603_00071.additionalWitnesses_theory`,
  `Papers.arxiv_2603_00071.extendedConvexityWitness_theory`.

## Source correspondence

- `\label{GHWPEX1}` (lines 1467–1492): `Papers.arxiv_2603_00071.ex1Centers`,
  `Papers.arxiv_2603_00071.ex1ChainSets`, `Papers.arxiv_2603_00071.ex1HubCenter`,
  `Papers.arxiv_2603_00071.ex1HubSet`, `Papers.arxiv_2603_00071.ex1Rho`,
  `Papers.arxiv_2603_00071.ex1Omega`, `Papers.arxiv_2603_00071.ex1Init`,
  `Papers.arxiv_2603_00071.ex1_isGeneralPosition`,
  `Papers.arxiv_2603_00071.ex1_existsUnique_optimal`, and
  `Papers.arxiv_2603_00071.ex1_theory`.
- `\label{GHWPEX2}` (lines 1543–1587): `Papers.arxiv_2603_00071.ex2Centers`,
  `Papers.arxiv_2603_00071.ex2ChainSets`, `Papers.arxiv_2603_00071.ex2HubSet`,
  `Papers.arxiv_2603_00071.ex2Rho`, `Papers.arxiv_2603_00071.ex2Omega`,
  `Papers.arxiv_2603_00071.ex2Init`, `Papers.arxiv_2603_00071.ex2_disjoint_chain`,
  `Papers.arxiv_2603_00071.ex2_disjoint_hub`,
  `Papers.arxiv_2603_00071.ex2_not_isGeneralPosition`,
  `Papers.arxiv_2603_00071.ex2_exists_optimal`, and `Papers.arxiv_2603_00071.ex2_theory`.
- Scope note on Section 5 (`\label{numerical}`, lines 1497–1540 and 1591–1631): Tables 1–4 and
  Figures 1–2 report empirical floating-point Python execution traces and CPU timings and are
  outside formalization scope.

## Formalization notes

- In `\label{GHWPEX1}`, the hub set `S` is a closed axis-aligned square (convex, not strictly
  convex), so the source's uniqueness hypothesis in `\label{thm:uniqueness}` (strict convexity of
  all `C_i` and `S`) does not hold verbatim; uniqueness of the optimal configuration still holds via
  `Papers.arxiv_2603_00071.existsUnique_isGHWPOptimal_of_isGeneralPosition` because `m = 4 ≥ 3`,
  the chain discs are strictly convex, `S` is convex, and `{C_i}` is in general position with
  respect to `S`.
- In `\label{GHWPEX2}`, the chain sets `C_1, ..., C_5` are axis-aligned cubes (not strictly convex)
  and violate `\label{def:general_position}` (`Papers.arxiv_2603_00071.ex2_not_isGeneralPosition`,
  witnessed by `(3 / 4) • (4, 7, 6) + (1 / 4) • (-4, 3, -2) = (2, 6, 4)` in
  `C_3 ∩ \mathrm{conv}(C_2 ∪ C_4)`, in `1`-based indexing). Because
  `Papers.arxiv_2603_00071.exists_isGHWPOptimal_of_pos_omega`,
  `Papers.arxiv_2603_00071.isGHWPOptimal_iff_equilibrium`, and
  `Papers.arxiv_2603_00071.psa_convergence_harmonic` drop the unused general-position assumption
  and rely only on pairwise disjointness, existence, `(O1)`–`(O3)` equilibrium characterization, and
  harmonic PSA convergence still hold for `\label{GHWPEX2}`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2603_00071

/-! ### Private Euclidean box, ball, and hyperplane separation helpers -/

section Helpers

private lemma abs_sub_apply_le_of_mem_closedBall {d : ℕ} {c x : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hx : x ∈ Metric.closedBall c r) (k : Fin d) :
    |x k - c k| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hk : ‖(x - c) k‖ ≤ ‖x - c‖ := PiLp.norm_apply_le (x - c) k
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hk.trans hx

private lemma mem_closedBall_of_sum_sq_le {d : ℕ} {c x : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 ≤ r) (hsq : ∑ k : Fin d, (x k - c k) ^ 2 ≤ r ^ 2) :
    x ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← Real.sqrt_sq hr]
  refine Real.le_sqrt_of_sq_le ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq

private lemma nonempty_linfBox {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    ({x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |x k - c k| ≤ r}).Nonempty :=
  ⟨c, fun k ↦ by simp [hr]⟩

private lemma isClosed_linfBox {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |x k - c k| ≤ r} := by
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |x k - c k| ≤ r} =
      ⋂ k : Fin d, {x : EuclideanSpace ℝ (Fin d) | |x k - c k| ≤ r} := by
    ext x
    simp
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_le ?_ continuous_const
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).sub continuous_const).abs

private lemma isBounded_linfBox {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |x k - c k| ≤ r} := by
  refine isBounded_iff_forall_norm_le.mpr
    ⟨√(∑ _k : Fin d, (max r 0) ^ 2) + ‖c‖, fun x hx ↦ ?_⟩
  have hsub : ‖x - c‖ ≤ √(∑ _k : Fin d, (max r 0) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    have hk : |x k - c k| ≤ max r 0 := (hx k).trans (le_max_left _ _)
    exact sq_le_sq' (by linarith [abs_nonneg (x k - c k)]) hk
  calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
    _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ √(∑ _k : Fin d, (max r 0) ^ 2) + ‖c‖ := add_le_add hsub le_rfl

private lemma convex_linfBox {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) | ∀ k : Fin d, |x k - c k| ≤ r} := by
  intro x hx y hy a b ha hb hab k
  have hcomb : (a • x + b • y) k - c k = a * (x k - c k) + b * (y k - c k) := by
    calc (a • x + b • y) k - c k = a * x k + b * y k - 1 * c k := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul]
      _ = a * x k + b * y k - (a + b) * c k := by rw [hab]
      _ = a * (x k - c k) + b * (y k - c k) := by ring
  rw [hcomb]
  calc |a * (x k - c k) + b * (y k - c k)|
      ≤ |a * (x k - c k)| + |b * (y k - c k)| := abs_add_le _ _
    _ = a * |x k - c k| + b * |y k - c k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left (hx k) ha)
        (mul_le_mul_of_nonneg_left (hy k) hb)
    _ = (a + b) * r := by ring
    _ = r := by rw [hab, one_mul]

private def linComb2 (c₀ c₁ : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun x := c₀ * x 0 + c₁ * x 1
  map_add' x y := by simp only [PiLp.add_apply]; ring
  map_smul' r x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma linComb2_apply (c₀ c₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    linComb2 c₀ c₁ x = c₀ * x 0 + c₁ * x 1 := rfl

private lemma disjoint_convexHull_of_linear_sep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : Set E} (f : E →ₗ[ℝ] ℝ) {α β : ℝ} (hαβ : α < β)
    (hA : ∀ x ∈ A, β ≤ f x) (hB : ∀ y ∈ B, f y ≤ α) :
    Disjoint A (convexHull ℝ B) := by
  have hsub : convexHull ℝ B ⊆ {z : E | f z ≤ α} :=
    convexHull_min hB ((convex_Iic α).linear_preimage f)
  refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
  have hfx : f x ≤ α := hsub hxB
  linarith [hA x hxA]

private lemma disjoint_of_coord_sep {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    {cA cB : EuclideanSpace ℝ (Fin d)} {rA rB : ℝ}
    (hA : ∀ x ∈ A, ∀ k, |x k - cA k| ≤ rA)
    (hB : ∀ x ∈ B, ∀ k, |x k - cB k| ≤ rB)
    {k : Fin d} (hsep : rA + rB < |cA k - cB k|) :
    Disjoint A B := by
  refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
  have h1 := hA x hxA k
  have h2 := hB x hxB k
  have htri : |cA k - cB k| ≤ |x k - cA k| + |x k - cB k| := by
    rw [abs_sub_comm (x k) (cA k)]
    exact abs_sub_le (cA k) (x k) (cB k)
  linarith

end Helpers

/-! ### Planar four-chain instance (`m = 4` in `ℝ²`) -/

section PlanarExample

/-- Centers `(7, -6), (4, 5), (-3, 4), (-6, -4)` of the four unit-disc chain constraint sets in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def ex1Centers : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(7 : ℝ), -6],
    WithLp.toLp 2 ![(4 : ℝ), 5],
    WithLp.toLp 2 ![(-3 : ℝ), 4],
    WithLp.toLp 2 ![(-6 : ℝ), -4]]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex1Centers`. -/
theorem ex1Centers_def :
    ex1Centers =
      ![WithLp.toLp 2 ![(7 : ℝ), -6],
        WithLp.toLp 2 ![(4 : ℝ), 5],
        WithLp.toLp 2 ![(-3 : ℝ), 4],
        WithLp.toLp 2 ![(-6 : ℝ), -4]] := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ex1Centers`. -/
@[simp, grind =]
theorem ex1Centers_apply (i : Fin 4) :
    ex1Centers i =
      (![WithLp.toLp 2 ![(7 : ℝ), -6],
        WithLp.toLp 2 ![(4 : ℝ), 5],
        WithLp.toLp 2 ![(-3 : ℝ), 4],
        WithLp.toLp 2 ![(-6 : ℝ), -4]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) i := rfl

/-- Unit closed Euclidean disc chain constraint sets `Metric.closedBall (ex1Centers i) 1` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def ex1ChainSets (i : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (ex1Centers i) 1

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex1ChainSets`. -/
theorem ex1ChainSets_def (i : Fin 4) :
    ex1ChainSets i = Metric.closedBall (ex1Centers i) 1 := rfl

/-- Membership characterization for `Papers.arxiv_2603_00071.ex1ChainSets`. -/
@[simp, grind =]
theorem mem_ex1ChainSets_iff {i : Fin 4} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex1ChainSets i ↔ dist x (ex1Centers i) ≤ 1 :=
  Metric.mem_closedBall

/-- Center `(1, -1)` of the planar square hub constraint set `ex1HubSet`. -/
@[expose] def ex1HubCenter : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), -1]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex1HubCenter`. -/
theorem ex1HubCenter_def : ex1HubCenter = WithLp.toLp 2 ![(1 : ℝ), -1] := rfl

/-- Coordinate evaluation of `Papers.arxiv_2603_00071.ex1HubCenter`. -/
@[simp, grind =]
theorem ex1HubCenter_apply (k : Fin 2) :
    ex1HubCenter k = (![(1 : ℝ), -1] : Fin 2 → ℝ) k := rfl

/-- Closed axis-aligned square hub set `{x | ∀ k, |x k - ex1HubCenter k| ≤ 1}` in
`EuclideanSpace ℝ (Fin 2)` centered at `(1, -1)` with half-side length `1`. -/
@[expose] def ex1HubSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ k : Fin 2, |x k - ex1HubCenter k| ≤ 1}

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex1HubSet`. -/
theorem ex1HubSet_def :
    ex1HubSet = {x : EuclideanSpace ℝ (Fin 2) | ∀ k : Fin 2, |x k - ex1HubCenter k| ≤ 1} := rfl

/-- Membership characterization for `Papers.arxiv_2603_00071.ex1HubSet`. -/
@[simp, grind =]
theorem mem_ex1HubSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex1HubSet ↔ ∀ k : Fin 2, |x k - ex1HubCenter k| ≤ 1 := Iff.rfl

/-- Cyclic waist weights `ρ = (1, 2, 2, 1)` for the planar four-chain instance. -/
@[expose] def ex1Rho : Fin 4 → ℝ :=
  ![(1 : ℝ), 2, 2, 1]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex1Rho`. -/
theorem ex1Rho_def : ex1Rho = ![(1 : ℝ), 2, 2, 1] := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ex1Rho`. -/
@[simp, grind =]
theorem ex1Rho_apply (i : Fin 4) :
    ex1Rho i = (![(1 : ℝ), 2, 2, 1] : Fin 4 → ℝ) i := rfl

/-- Radial Heron weights `ω = (2, 1, 1, 2)` for the planar four-chain instance. -/
@[expose] def ex1Omega : Fin 4 → ℝ :=
  ![(2 : ℝ), 1, 1, 2]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex1Omega`. -/
theorem ex1Omega_def : ex1Omega = ![(2 : ℝ), 1, 1, 2] := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ex1Omega`. -/
@[simp, grind =]
theorem ex1Omega_apply (i : Fin 4) :
    ex1Omega i = (![(2 : ℝ), 1, 1, 2] : Fin 4 → ℝ) i := rfl

/-- Initial feasible configuration `a₀ = (8, -6), a₁ = (4, 6), a₂ = (-3, 5), a₃ = (-7, -4)` and
`x₀ = (2, -2)` in `GHWPPoint 4 (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] def ex1Init : GHWPPoint 4 (EuclideanSpace ℝ (Fin 2)) :=
  ghwpMk
    ![WithLp.toLp 2 ![(8 : ℝ), -6],
      WithLp.toLp 2 ![(4 : ℝ), 6],
      WithLp.toLp 2 ![(-3 : ℝ), 5],
      WithLp.toLp 2 ![(-7 : ℝ), -4]]
    (WithLp.toLp 2 ![(2 : ℝ), -2])

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex1Init`. -/
theorem ex1Init_def :
    ex1Init =
      ghwpMk
        ![WithLp.toLp 2 ![(8 : ℝ), -6],
          WithLp.toLp 2 ![(4 : ℝ), 6],
          WithLp.toLp 2 ![(-3 : ℝ), 5],
          WithLp.toLp 2 ![(-7 : ℝ), -4]]
        (WithLp.toLp 2 ![(2 : ℝ), -2]) := rfl

/-- Evaluating the `i`-th chain coordinate of `ex1Init`. -/
@[grind =]
theorem ex1Init_fst_apply (i : Fin 4) :
    ex1Init.ofLp.1 i =
      (![WithLp.toLp 2 ![(8 : ℝ), -6],
        WithLp.toLp 2 ![(4 : ℝ), 6],
        WithLp.toLp 2 ![(-3 : ℝ), 5],
        WithLp.toLp 2 ![(-7 : ℝ), -4]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) i := by
  rw [ex1Init_def, ghwpMk_fst_apply]

/-- Evaluating the `i`-th chain coordinate of `ex1Init` via `WithLp.fst`. -/
@[simp, grind =]
theorem ex1Init_withLp_fst_apply (i : Fin 4) :
    (WithLp.fst ex1Init) i =
      (![WithLp.toLp 2 ![(8 : ℝ), -6],
        WithLp.toLp 2 ![(4 : ℝ), 6],
        WithLp.toLp 2 ![(-3 : ℝ), 5],
        WithLp.toLp 2 ![(-7 : ℝ), -4]] : Fin 4 → EuclideanSpace ℝ (Fin 2)) i := by
  rw [ex1Init_def, ghwpMk_withLp_fst_apply]

/-- Evaluating the hub coordinate of `ex1Init`. -/
@[grind =]
theorem ex1Init_snd :
    ex1Init.ofLp.2 = WithLp.toLp 2 ![(2 : ℝ), -2] := by
  rw [ex1Init_def, ghwpMk_snd]

/-- Evaluating the hub coordinate of `ex1Init` via `WithLp.snd`. -/
@[simp, grind =]
theorem ex1Init_withLp_snd :
    WithLp.snd ex1Init = WithLp.toLp 2 ![(2 : ℝ), -2] := by
  rw [ex1Init_def, ghwpMk_withLp_snd]

/-- Every chain disc `ex1ChainSets i` is nonempty. -/
theorem ex1ChainSets_nonempty : ∀ i : Fin 4, (ex1ChainSets i).Nonempty := fun i ↦ by
  rw [ex1ChainSets_def]
  exact Metric.nonempty_closedBall.mpr zero_le_one

/-- Every chain disc `ex1ChainSets i` is closed. -/
theorem isClosed_ex1ChainSets : ∀ i : Fin 4, IsClosed (ex1ChainSets i) := fun i ↦ by
  rw [ex1ChainSets_def]
  exact Metric.isClosed_closedBall

/-- Every chain disc `ex1ChainSets i` is bounded. -/
theorem isBounded_ex1ChainSets : ∀ i : Fin 4, Bornology.IsBounded (ex1ChainSets i) := fun i ↦ by
  rw [ex1ChainSets_def]
  exact Metric.isBounded_closedBall

/-- Every chain disc `ex1ChainSets i` is strictly convex. -/
theorem strictConvex_ex1ChainSets : ∀ i : Fin 4, StrictConvex ℝ (ex1ChainSets i) := fun i ↦ by
  rw [ex1ChainSets_def]
  exact strictConvex_closedBall ℝ (ex1Centers i) 1

/-- Every chain disc `ex1ChainSets i` is convex. -/
theorem convex_ex1ChainSets : ∀ i : Fin 4, Convex ℝ (ex1ChainSets i) := fun i ↦
  (strictConvex_ex1ChainSets i).convex

/-- The square hub set `ex1HubSet` is nonempty. -/
theorem ex1HubSet_nonempty : ex1HubSet.Nonempty := by
  rw [ex1HubSet_def]
  exact nonempty_linfBox ex1HubCenter zero_le_one

/-- The square hub set `ex1HubSet` is closed. -/
theorem isClosed_ex1HubSet : IsClosed ex1HubSet := by
  rw [ex1HubSet_def]
  exact isClosed_linfBox ex1HubCenter 1

/-- The square hub set `ex1HubSet` is bounded. -/
theorem isBounded_ex1HubSet : Bornology.IsBounded ex1HubSet := by
  rw [ex1HubSet_def]
  exact isBounded_linfBox ex1HubCenter 1

/-- The square hub set `ex1HubSet` is convex. -/
theorem convex_ex1HubSet : Convex ℝ ex1HubSet := by
  rw [ex1HubSet_def]
  exact convex_linfBox ex1HubCenter 1

/-- The initial configuration `ex1Init` belongs to `ghwpFeasible ex1ChainSets ex1HubSet`. -/
theorem ex1Init_mem_ghwpFeasible : ex1Init ∈ ghwpFeasible ex1ChainSets ex1HubSet := by
  rw [mem_ghwpFeasible_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [ex1ChainSets_def, ex1Init_fst_apply]
    refine mem_closedBall_of_sum_sq_le zero_le_one ?_
    rw [Fin.sum_univ_two]
    fin_cases i <;> norm_num
  · rw [mem_ex1HubSet_iff, ex1Init_snd]
    intro k
    fin_cases k <;> norm_num

/-- The weight pair `(ex1Rho, ex1Omega)` defines a polygonal chain of sets with hub. -/
theorem ex1_isPolygonalChainWithHub : IsPolygonalChainWithHub ex1Rho ex1Omega := by
  rw [isPolygonalChainWithHub_iff]
  intro i
  fin_cases i <;> norm_num

/-- The weight pair `(ex1Rho, ex1Omega)` satisfies nondegeneracy at every chain index. -/
theorem ex1_isNondegenerateWeights : IsNondegenerateWeights ex1Rho ex1Omega := by
  rw [isNondegenerateWeights_iff]
  intro k
  fin_cases k <;> norm_num

private lemma abs_sub_ex1Centers_le {j : Fin 4} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ ex1ChainSets j) (k : Fin 2) :
    |x k - ex1Centers j k| ≤ 1 := by
  rw [ex1ChainSets_def] at hx
  exact abs_sub_apply_le_of_mem_closedBall hx k

/-- The planar four-chain sets `ex1ChainSets` are in general position with respect to `ex1HubSet`,
witnessed by the coordinate functionals `x₀`, `x₀ + x₁`, `-x₀ + x₁`, and `-x₀`. -/
theorem ex1_isGeneralPosition : IsGeneralPosition ex1ChainSets ex1HubSet := by
  rw [isGeneralPosition_iff]
  intro i
  rw [exclConvexHull_def]
  fin_cases i
  · refine disjoint_convexHull_of_linear_sep (linComb2 1 0) (α := 5) (β := 6) (by norm_num)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · have h0 := (abs_le.mp (abs_sub_ex1Centers_le hx 0)).1
      simp only [ex1Centers_apply, linComb2_apply] at h0 ⊢; norm_num at h0 ⊢; linarith
    · rcases hy with hyC | hyS
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hyC
        obtain ⟨j, hj, hyj⟩ := hyC
        have h0 := (abs_le.mp (abs_sub_ex1Centers_le hyj 0)).2
        fin_cases j <;> first
          | exact absurd rfl hj
          | (simp only [ex1Centers_apply, linComb2_apply] at h0 ⊢; norm_num at h0 ⊢; linarith)
      · have h0 := (abs_le.mp (mem_ex1HubSet_iff.mp hyS 0)).2
        simp only [ex1HubCenter_apply, Matrix.cons_val_zero, linComb2_apply] at h0 ⊢; linarith
  · refine disjoint_convexHull_of_linear_sep (linComb2 1 1) (α := 3) (β := 7) (by norm_num)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · have h0 := (abs_le.mp (abs_sub_ex1Centers_le hx 0)).1
      have h1 := (abs_le.mp (abs_sub_ex1Centers_le hx 1)).1
      simp only [ex1Centers_apply, linComb2_apply] at h0 h1 ⊢; norm_num at h0 h1 ⊢; linarith
    · rcases hy with hyC | hyS
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hyC
        obtain ⟨j, hj, hyj⟩ := hyC
        have h0 := (abs_le.mp (abs_sub_ex1Centers_le hyj 0)).2
        have h1 := (abs_le.mp (abs_sub_ex1Centers_le hyj 1)).2
        fin_cases j <;> first
          | exact absurd rfl hj
          | (simp only [ex1Centers_apply, linComb2_apply] at h0 h1 ⊢;
              norm_num at h0 h1 ⊢; linarith)
      · have h0 := (abs_le.mp (mem_ex1HubSet_iff.mp hyS 0)).2
        have h1 := (abs_le.mp (mem_ex1HubSet_iff.mp hyS 1)).2
        simp only [ex1HubCenter_apply, linComb2_apply] at h0 h1 ⊢; norm_num at h0 h1 ⊢; linarith
  · refine disjoint_convexHull_of_linear_sep (linComb2 (-1) 1) (α := 4) (β := 5) (by norm_num)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · have h0 := (abs_le.mp (abs_sub_ex1Centers_le hx 0)).2
      have h1 := (abs_le.mp (abs_sub_ex1Centers_le hx 1)).1
      simp only [ex1Centers_apply, linComb2_apply] at h0 h1 ⊢; norm_num at h0 h1 ⊢; linarith
    · rcases hy with hyC | hyS
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hyC
        obtain ⟨j, hj, hyj⟩ := hyC
        have h0 := (abs_le.mp (abs_sub_ex1Centers_le hyj 0)).1
        have h1 := (abs_le.mp (abs_sub_ex1Centers_le hyj 1)).2
        fin_cases j <;> first
          | exact absurd rfl hj
          | (simp only [ex1Centers_apply, linComb2_apply] at h0 h1 ⊢;
              norm_num at h0 h1 ⊢; linarith)
      · have h0 := (abs_le.mp (mem_ex1HubSet_iff.mp hyS 0)).1
        have h1 := (abs_le.mp (mem_ex1HubSet_iff.mp hyS 1)).2
        simp only [ex1HubCenter_apply, linComb2_apply] at h0 h1 ⊢; norm_num at h0 h1 ⊢; linarith
  · refine disjoint_convexHull_of_linear_sep (linComb2 (-1) 0) (α := 4) (β := 5) (by norm_num)
      (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · have h0 := (abs_le.mp (abs_sub_ex1Centers_le hx 0)).2
      simp only [ex1Centers_apply, linComb2_apply] at h0 ⊢; norm_num at h0 ⊢; linarith
    · rcases hy with hyC | hyS
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hyC
        obtain ⟨j, hj, hyj⟩ := hyC
        have h0 := (abs_le.mp (abs_sub_ex1Centers_le hyj 0)).1
        fin_cases j <;> first
          | exact absurd rfl hj
          | (simp only [ex1Centers_apply, linComb2_apply] at h0 ⊢; norm_num at h0 ⊢; linarith)
      · have h0 := (abs_le.mp (mem_ex1HubSet_iff.mp hyS 0)).1
        simp only [ex1HubCenter_apply, Matrix.cons_val_zero, linComb2_apply] at h0 ⊢; linarith

/-- The planar four-chain instance admits a unique globally optimal configuration, even though
`ex1HubSet` is a square rather than strictly convex, because `4 ≥ 3` and `ex1ChainSets` are
strictly convex in general position with respect to `ex1HubSet`. -/
theorem ex1_existsUnique_optimal :
    ∃! u : GHWPPoint 4 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal ex1Rho ex1Omega ex1ChainSets ex1HubSet u :=
  existsUnique_isGHWPOptimal_of_isGeneralPosition (by decide : 3 ≤ 4)
    ex1ChainSets_nonempty ex1HubSet_nonempty
    isClosed_ex1ChainSets isClosed_ex1HubSet
    strictConvex_ex1ChainSets convex_ex1HubSet
    ex1_isGeneralPosition (Or.inl isBounded_ex1HubSet)
    (fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp ex1_isPolygonalChainWithHub i).1.le)
    (fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp ex1_isPolygonalChainWithHub i).2)

/-- Combined existence, uniqueness, `(O1)`–`(O3)` force-equilibrium characterization, harmonic
Projected Subgradient Algorithm convergence, and finite-horizon `psaRun` guarantees for the planar
four-chain instance (`ex1ChainSets`, `ex1HubSet`, `ex1Rho`, `ex1Omega`, `ex1Init`). -/
theorem ex1_theory :
    (∃! u : GHWPPoint 4 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal ex1Rho ex1Omega ex1ChainSets ex1HubSet u) ∧
    (∀ u : GHWPPoint 4 (EuclideanSpace ℝ (Fin 2)),
      IsGHWPOptimal ex1Rho ex1Omega ex1ChainSets ex1HubSet u ↔
        ∃ (nC : Fin 4 → EuclideanSpace ℝ (Fin 2)) (nS : EuclideanSpace ℝ (Fin 2)),
          (∀ i : Fin 4, nC i ∈ Optimization.normalCone (ex1ChainSets i) (u.ofLp.1 i)) ∧
          nS ∈ Optimization.normalCone ex1HubSet u.ofLp.2 ∧
          (∀ i : Fin 4, ghwpChainForce ex1Rho ex1Omega u i + nC i = 0) ∧
          (ghwpHubForce ex1Omega u + nS = 0) ∧
          ((∑ i : Fin 4, nC i) + nS = 0)) ∧
    (Tendsto
        (fun N ↦ psaBestVal
          (fun k ↦ ghwpObj ex1Rho ex1Omega
            (psaIter ex1ChainSets ex1HubSet ex1Rho ex1Omega ex1Init harmonicStep k)) N)
        atTop (𝓝 (ghwpOptVal ex1Rho ex1Omega ex1ChainSets ex1HubSet)) ∧
      ∃ u_star : GHWPPoint 4 (EuclideanSpace ℝ (Fin 2)),
        IsGHWPOptimal ex1Rho ex1Omega ex1ChainSets ex1HubSet u_star ∧
          Tendsto (psaIter ex1ChainSets ex1HubSet ex1Rho ex1Omega ex1Init harmonicStep)
            atTop (𝓝 u_star)) ∧
    (∀ (ε : ℝ) (K_max : ℕ),
      (psaRun ex1ChainSets ex1HubSet ex1Rho ex1Omega ex1Init ε K_max).1 ∈
          ghwpFeasible ex1ChainSets ex1HubSet ∧
        (psaRun ex1ChainSets ex1HubSet ex1Rho ex1Omega ex1Init ε K_max).2 ≤
          ghwpObj ex1Rho ex1Omega ex1Init) := by
  have hρ : ∀ i : Fin 4, 0 ≤ ex1Rho i :=
    fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp ex1_isPolygonalChainWithHub i).1.le
  have hω_pos : ∀ i : Fin 4, 0 < ex1Omega i :=
    fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp ex1_isPolygonalChainWithHub i).2
  have hω : ∀ i : Fin 4, 0 ≤ ex1Omega i := fun i ↦ (hω_pos i).le
  refine ⟨ex1_existsUnique_optimal,
    fun u ↦ isGHWPOptimal_iff_equilibrium (by decide : 2 ≤ 4) convex_ex1ChainSets convex_ex1HubSet
      (fun _ _ hij ↦ ex1_isGeneralPosition.disjoint_chain hij) ex1_isGeneralPosition.disjoint_hub
      hρ hω u,
    psa_convergence_harmonic (by decide : 2 ≤ 4) ex1ChainSets_nonempty ex1HubSet_nonempty
      isClosed_ex1ChainSets isClosed_ex1HubSet convex_ex1ChainSets convex_ex1HubSet
      (fun _ _ hij ↦ ex1_isGeneralPosition.disjoint_chain hij) ex1_isGeneralPosition.disjoint_hub
      hρ hω_pos (Or.inl isBounded_ex1HubSet) ex1Init_mem_ghwpFeasible,
    fun ε K_max ↦ ⟨psaRun_mem_ghwpFeasible isClosed_ex1ChainSets isClosed_ex1HubSet
      convex_ex1ChainSets convex_ex1HubSet ex1Rho ex1Omega ex1Init_mem_ghwpFeasible ε K_max,
      psaRun_obj_le_init ex1ChainSets ex1HubSet ex1Rho ex1Omega ex1Init ε K_max⟩⟩

end PlanarExample

/-! ### Spatial five-chain instance (`m = 5` in `ℝ³`) -/

section SpatialExample

/-- Centers `(-2, -4, 2), (5, 6, 5), (1, 7, 3), (-4, 2, -3), (6, -6, -2)` of the five unit-cube
chain constraint sets in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def ex2Centers : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![(-2 : ℝ), -4, 2],
    WithLp.toLp 2 ![(5 : ℝ), 6, 5],
    WithLp.toLp 2 ![(1 : ℝ), 7, 3],
    WithLp.toLp 2 ![(-4 : ℝ), 2, -3],
    WithLp.toLp 2 ![(6 : ℝ), -6, -2]]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex2Centers`. -/
theorem ex2Centers_def :
    ex2Centers =
      ![WithLp.toLp 2 ![(-2 : ℝ), -4, 2],
        WithLp.toLp 2 ![(5 : ℝ), 6, 5],
        WithLp.toLp 2 ![(1 : ℝ), 7, 3],
        WithLp.toLp 2 ![(-4 : ℝ), 2, -3],
        WithLp.toLp 2 ![(6 : ℝ), -6, -2]] := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ex2Centers`. -/
@[simp, grind =]
theorem ex2Centers_apply (i : Fin 5) :
    ex2Centers i =
      (![WithLp.toLp 2 ![(-2 : ℝ), -4, 2],
        WithLp.toLp 2 ![(5 : ℝ), 6, 5],
        WithLp.toLp 2 ![(1 : ℝ), 7, 3],
        WithLp.toLp 2 ![(-4 : ℝ), 2, -3],
        WithLp.toLp 2 ![(6 : ℝ), -6, -2]] : Fin 5 → EuclideanSpace ℝ (Fin 3)) i := rfl

/-- Axis-aligned unit cubes `{x | ∀ k : Fin 3, |x k - ex2Centers i k| ≤ 1}` in
`EuclideanSpace ℝ (Fin 3)` with half-side length `1`. -/
@[expose] def ex2ChainSets (i : Fin 5) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, |x k - ex2Centers i k| ≤ 1}

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex2ChainSets`. -/
theorem ex2ChainSets_def (i : Fin 5) :
    ex2ChainSets i = {x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, |x k - ex2Centers i k| ≤ 1} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2603_00071.ex2ChainSets`. -/
@[simp, grind =]
theorem mem_ex2ChainSets_iff {i : Fin 5} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ ex2ChainSets i ↔ ∀ k : Fin 3, |x k - ex2Centers i k| ≤ 1 := Iff.rfl

/-- Closed unit Euclidean ball hub constraint set centered at `(-1, 2, 1)` in
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def ex2HubSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall (WithLp.toLp 2 ![(-1 : ℝ), 2, 1]) 1

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex2HubSet`. -/
theorem ex2HubSet_def :
    ex2HubSet = Metric.closedBall (WithLp.toLp 2 ![(-1 : ℝ), 2, 1]) 1 := rfl

/-- Membership characterization for `Papers.arxiv_2603_00071.ex2HubSet`. -/
@[simp, grind =]
theorem mem_ex2HubSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ ex2HubSet ↔ dist x (WithLp.toLp 2 ![(-1 : ℝ), 2, 1]) ≤ 1 :=
  Metric.mem_closedBall

/-- Asymmetric cyclic waist weights `ρ = (3/2, 11/10, 6/5, 9/10, 4/5)` for the spatial five-chain
instance. -/
@[expose] noncomputable def ex2Rho : Fin 5 → ℝ :=
  ![(3 / 2 : ℝ), 11 / 10, 6 / 5, 9 / 10, 4 / 5]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex2Rho`. -/
theorem ex2Rho_def : ex2Rho = ![(3 / 2 : ℝ), 11 / 10, 6 / 5, 9 / 10, 4 / 5] := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ex2Rho`. -/
@[simp, grind =]
theorem ex2Rho_apply (i : Fin 5) :
    ex2Rho i = (![(3 / 2 : ℝ), 11 / 10, 6 / 5, 9 / 10, 4 / 5] : Fin 5 → ℝ) i := rfl

/-- Asymmetric radial Heron weights `ω = (1, 13/10, 3/2, 1, 19/20)` for the spatial five-chain
instance. -/
@[expose] noncomputable def ex2Omega : Fin 5 → ℝ :=
  ![(1 : ℝ), 13 / 10, 3 / 2, 1, 19 / 20]

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex2Omega`. -/
theorem ex2Omega_def : ex2Omega = ![(1 : ℝ), 13 / 10, 3 / 2, 1, 19 / 20] := rfl

/-- Evaluation formula for `Papers.arxiv_2603_00071.ex2Omega`. -/
@[simp, grind =]
theorem ex2Omega_apply (i : Fin 5) :
    ex2Omega i = (![(1 : ℝ), 13 / 10, 3 / 2, 1, 19 / 20] : Fin 5 → ℝ) i := rfl

/-- Initial feasible configuration `a₀ = (-1, -5, 1), a₁ = (4, 7, 6), a₂ = (0, 8, 2),
a₃ = (-5, 3, -4), a₄ = (7, -7, -3)` and `x₀ = (-1, 3, 1)` in
`GHWPPoint 5 (EuclideanSpace ℝ (Fin 3))`. -/
@[expose] def ex2Init : GHWPPoint 5 (EuclideanSpace ℝ (Fin 3)) :=
  ghwpMk
    ![WithLp.toLp 2 ![(-1 : ℝ), -5, 1],
      WithLp.toLp 2 ![(4 : ℝ), 7, 6],
      WithLp.toLp 2 ![(0 : ℝ), 8, 2],
      WithLp.toLp 2 ![(-5 : ℝ), 3, -4],
      WithLp.toLp 2 ![(7 : ℝ), -7, -3]]
    (WithLp.toLp 2 ![(-1 : ℝ), 3, 1])

/-- Definitional unfolding of `Papers.arxiv_2603_00071.ex2Init`. -/
theorem ex2Init_def :
    ex2Init =
      ghwpMk
        ![WithLp.toLp 2 ![(-1 : ℝ), -5, 1],
          WithLp.toLp 2 ![(4 : ℝ), 7, 6],
          WithLp.toLp 2 ![(0 : ℝ), 8, 2],
          WithLp.toLp 2 ![(-5 : ℝ), 3, -4],
          WithLp.toLp 2 ![(7 : ℝ), -7, -3]]
        (WithLp.toLp 2 ![(-1 : ℝ), 3, 1]) := rfl

/-- Evaluating the `i`-th chain coordinate of `ex2Init`. -/
@[grind =]
theorem ex2Init_fst_apply (i : Fin 5) :
    ex2Init.ofLp.1 i =
      (![WithLp.toLp 2 ![(-1 : ℝ), -5, 1],
        WithLp.toLp 2 ![(4 : ℝ), 7, 6],
        WithLp.toLp 2 ![(0 : ℝ), 8, 2],
        WithLp.toLp 2 ![(-5 : ℝ), 3, -4],
        WithLp.toLp 2 ![(7 : ℝ), -7, -3]] : Fin 5 → EuclideanSpace ℝ (Fin 3)) i := by
  rw [ex2Init_def, ghwpMk_fst_apply]

/-- Evaluating the `i`-th chain coordinate of `ex2Init` via `WithLp.fst`. -/
@[simp, grind =]
theorem ex2Init_withLp_fst_apply (i : Fin 5) :
    (WithLp.fst ex2Init) i =
      (![WithLp.toLp 2 ![(-1 : ℝ), -5, 1],
        WithLp.toLp 2 ![(4 : ℝ), 7, 6],
        WithLp.toLp 2 ![(0 : ℝ), 8, 2],
        WithLp.toLp 2 ![(-5 : ℝ), 3, -4],
        WithLp.toLp 2 ![(7 : ℝ), -7, -3]] : Fin 5 → EuclideanSpace ℝ (Fin 3)) i := by
  rw [ex2Init_def, ghwpMk_withLp_fst_apply]

/-- Evaluating the hub coordinate of `ex2Init`. -/
@[grind =]
theorem ex2Init_snd :
    ex2Init.ofLp.2 = WithLp.toLp 2 ![(-1 : ℝ), 3, 1] := by
  rw [ex2Init_def, ghwpMk_snd]

/-- Evaluating the hub coordinate of `ex2Init` via `WithLp.snd`. -/
@[simp, grind =]
theorem ex2Init_withLp_snd :
    WithLp.snd ex2Init = WithLp.toLp 2 ![(-1 : ℝ), 3, 1] := by
  rw [ex2Init_def, ghwpMk_withLp_snd]

/-- Every cube chain set `ex2ChainSets i` is nonempty. -/
theorem ex2ChainSets_nonempty : ∀ i : Fin 5, (ex2ChainSets i).Nonempty := fun i ↦ by
  rw [ex2ChainSets_def]
  exact nonempty_linfBox (ex2Centers i) zero_le_one

/-- Every cube chain set `ex2ChainSets i` is closed. -/
theorem isClosed_ex2ChainSets : ∀ i : Fin 5, IsClosed (ex2ChainSets i) := fun i ↦ by
  rw [ex2ChainSets_def]
  exact isClosed_linfBox (ex2Centers i) 1

/-- Every cube chain set `ex2ChainSets i` is bounded. -/
theorem isBounded_ex2ChainSets : ∀ i : Fin 5, Bornology.IsBounded (ex2ChainSets i) := fun i ↦ by
  rw [ex2ChainSets_def]
  exact isBounded_linfBox (ex2Centers i) 1

/-- Every cube chain set `ex2ChainSets i` is convex. -/
theorem convex_ex2ChainSets : ∀ i : Fin 5, Convex ℝ (ex2ChainSets i) := fun i ↦ by
  rw [ex2ChainSets_def]
  exact convex_linfBox (ex2Centers i) 1

/-- The spherical ball hub set `ex2HubSet` is nonempty. -/
theorem ex2HubSet_nonempty : ex2HubSet.Nonempty := by
  rw [ex2HubSet_def]
  exact Metric.nonempty_closedBall.mpr zero_le_one

/-- The spherical ball hub set `ex2HubSet` is closed. -/
theorem isClosed_ex2HubSet : IsClosed ex2HubSet := by
  rw [ex2HubSet_def]
  exact Metric.isClosed_closedBall

/-- The spherical ball hub set `ex2HubSet` is bounded. -/
theorem isBounded_ex2HubSet : Bornology.IsBounded ex2HubSet := by
  rw [ex2HubSet_def]
  exact Metric.isBounded_closedBall

/-- The spherical ball hub set `ex2HubSet` is strictly convex. -/
theorem strictConvex_ex2HubSet : StrictConvex ℝ ex2HubSet := by
  rw [ex2HubSet_def]
  exact strictConvex_closedBall ℝ (WithLp.toLp 2 ![(-1 : ℝ), 2, 1]) 1

/-- The spherical ball hub set `ex2HubSet` is convex. -/
theorem convex_ex2HubSet : Convex ℝ ex2HubSet :=
  strictConvex_ex2HubSet.convex

/-- The initial configuration `ex2Init` belongs to `ghwpFeasible ex2ChainSets ex2HubSet`. -/
theorem ex2Init_mem_ghwpFeasible : ex2Init ∈ ghwpFeasible ex2ChainSets ex2HubSet := by
  rw [mem_ghwpFeasible_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [mem_ex2ChainSets_iff, ex2Init_fst_apply]
    intro k
    fin_cases i <;> fin_cases k <;> norm_num
  · rw [ex2HubSet_def, ex2Init_snd]
    refine mem_closedBall_of_sum_sq_le zero_le_one ?_
    rw [Fin.sum_univ_three]
    norm_num

/-- Distinct cube chain sets `ex2ChainSets i` and `ex2ChainSets j` are pairwise disjoint. -/
theorem ex2_disjoint_chain :
    ∀ i j : Fin 5, i ≠ j → Disjoint (ex2ChainSets i) (ex2ChainSets j) := by
  intro i j hij
  have hA : ∀ (idx : Fin 5) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ ex2ChainSets idx → ∀ k, |x k - ex2Centers idx k| ≤ 1 :=
    fun idx x hx ↦ mem_ex2ChainSets_iff.mp hx
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (refine disjoint_of_coord_sep (hA _) (hA _) (k := 0) ?_; norm_num; done)
    | (refine disjoint_of_coord_sep (hA _) (hA _) (k := 1) ?_; norm_num)

/-- Every cube chain set `ex2ChainSets i` is disjoint from the ball hub set `ex2HubSet`. -/
theorem ex2_disjoint_hub : ∀ i : Fin 5, Disjoint (ex2ChainSets i) ex2HubSet := by
  intro i
  have hA : ∀ (idx : Fin 5) (x : EuclideanSpace ℝ (Fin 3)),
      x ∈ ex2ChainSets idx → ∀ k, |x k - ex2Centers idx k| ≤ 1 :=
    fun idx x hx ↦ mem_ex2ChainSets_iff.mp hx
  have hB : ∀ x ∈ ex2HubSet,
      ∀ k : Fin 3, |x k - (WithLp.toLp 2 ![(-1 : ℝ), 2, 1] : EuclideanSpace ℝ (Fin 3)) k| ≤ 1 :=
    fun x hx k ↦ abs_sub_apply_le_of_mem_closedBall (ex2HubSet_def ▸ hx) k
  fin_cases i <;> first
    | (refine disjoint_of_coord_sep (hA _) hB (k := 0) ?_; norm_num; done)
    | (refine disjoint_of_coord_sep (hA _) hB (k := 1) ?_; norm_num)

/-- The weight pair `(ex2Rho, ex2Omega)` defines a polygonal chain of sets with hub. -/
theorem ex2_isPolygonalChainWithHub : IsPolygonalChainWithHub ex2Rho ex2Omega := by
  rw [isPolygonalChainWithHub_iff]
  intro i
  fin_cases i <;> norm_num

/-- The weight pair `(ex2Rho, ex2Omega)` satisfies nondegeneracy at every chain index. -/
theorem ex2_isNondegenerateWeights : IsNondegenerateWeights ex2Rho ex2Omega := by
  rw [isNondegenerateWeights_iff]
  intro k
  fin_cases k <;> norm_num

/-- The spatial five-chain instance is NOT in general position: `(3 / 4) • (4, 7, 6) +
(1 / 4) • (-4, 3, -2) = (2, 6, 4)` belongs both to `ex2ChainSets 2` and to
`exclConvexHull ex2ChainSets ex2HubSet 2` (since `(4, 7, 6) ∈ ex2ChainSets 1` and
`(-4, 3, -2) ∈ ex2ChainSets 3`). -/
theorem ex2_not_isGeneralPosition : ¬ IsGeneralPosition ex2ChainSets ex2HubSet := by
  intro hgp
  rw [isGeneralPosition_iff] at hgp
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(4 : ℝ), 7, 6]
  let p₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-4 : ℝ), 3, -2]
  let q : EuclideanSpace ℝ (Fin 3) := (3 / 4 : ℝ) • p₁ + (1 / 4 : ℝ) • p₃
  have hp₁ : p₁ ∈ ex2ChainSets 1 := by
    rw [mem_ex2ChainSets_iff]
    intro k
    fin_cases k <;> norm_num [p₁]
  have hp₃ : p₃ ∈ ex2ChainSets 3 := by
    rw [mem_ex2ChainSets_iff]
    intro k
    fin_cases k <;> norm_num [p₃]
  have hp₁_excl : p₁ ∈ exclConvexHull ex2ChainSets ex2HubSet 2 := by
    rw [mem_exclConvexHull_iff]
    exact subset_convexHull ℝ _ (Or.inl (Set.mem_biUnion (by decide : (1 : Fin 5) ≠ 2) hp₁))
  have hp₃_excl : p₃ ∈ exclConvexHull ex2ChainSets ex2HubSet 2 := by
    rw [mem_exclConvexHull_iff]
    exact subset_convexHull ℝ _ (Or.inl (Set.mem_biUnion (by decide : (3 : Fin 5) ≠ 2) hp₃))
  have hq_excl : q ∈ exclConvexHull ex2ChainSets ex2HubSet 2 := by
    rw [exclConvexHull_def] at hp₁_excl hp₃_excl ⊢
    exact (convex_convexHull ℝ _) hp₁_excl hp₃_excl (by norm_num) (by norm_num) (by norm_num)
  have hq_mem : q ∈ ex2ChainSets 2 := by
    rw [mem_ex2ChainSets_iff]
    intro k
    fin_cases k <;> norm_num [q, p₁, p₃]
  exact (hgp 2).notMem_of_mem_left hq_mem hq_excl

/-- Despite failing general position, the spatial five-chain instance admits at least one globally
optimal configuration. -/
theorem ex2_exists_optimal :
    ∃ u : GHWPPoint 5 (EuclideanSpace ℝ (Fin 3)),
      IsGHWPOptimal ex2Rho ex2Omega ex2ChainSets ex2HubSet u :=
  exists_isGHWPOptimal_of_pos_omega ex2ChainSets_nonempty ex2HubSet_nonempty
    isClosed_ex2ChainSets isClosed_ex2HubSet
    (fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp ex2_isPolygonalChainWithHub i).1.le)
    (fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp ex2_isPolygonalChainWithHub i).2)
    (Or.inl isBounded_ex2HubSet)

/-- Combined existence, `(O1)`–`(O3)` force-equilibrium characterization, harmonic Projected
Subgradient Algorithm convergence, and finite-horizon `psaRun` guarantees for the spatial five-chain
instance (`ex2ChainSets`, `ex2HubSet`, `ex2Rho`, `ex2Omega`, `ex2Init`). -/
theorem ex2_theory :
    (∃ u : GHWPPoint 5 (EuclideanSpace ℝ (Fin 3)),
      IsGHWPOptimal ex2Rho ex2Omega ex2ChainSets ex2HubSet u) ∧
    (∀ u : GHWPPoint 5 (EuclideanSpace ℝ (Fin 3)),
      IsGHWPOptimal ex2Rho ex2Omega ex2ChainSets ex2HubSet u ↔
        ∃ (nC : Fin 5 → EuclideanSpace ℝ (Fin 3)) (nS : EuclideanSpace ℝ (Fin 3)),
          (∀ i : Fin 5, nC i ∈ Optimization.normalCone (ex2ChainSets i) (u.ofLp.1 i)) ∧
          nS ∈ Optimization.normalCone ex2HubSet u.ofLp.2 ∧
          (∀ i : Fin 5, ghwpChainForce ex2Rho ex2Omega u i + nC i = 0) ∧
          (ghwpHubForce ex2Omega u + nS = 0) ∧
          ((∑ i : Fin 5, nC i) + nS = 0)) ∧
    (Tendsto
        (fun N ↦ psaBestVal
          (fun k ↦ ghwpObj ex2Rho ex2Omega
            (psaIter ex2ChainSets ex2HubSet ex2Rho ex2Omega ex2Init harmonicStep k)) N)
        atTop (𝓝 (ghwpOptVal ex2Rho ex2Omega ex2ChainSets ex2HubSet)) ∧
      ∃ u_star : GHWPPoint 5 (EuclideanSpace ℝ (Fin 3)),
        IsGHWPOptimal ex2Rho ex2Omega ex2ChainSets ex2HubSet u_star ∧
          Tendsto (psaIter ex2ChainSets ex2HubSet ex2Rho ex2Omega ex2Init harmonicStep)
            atTop (𝓝 u_star)) ∧
    (∀ (ε : ℝ) (K_max : ℕ),
      (psaRun ex2ChainSets ex2HubSet ex2Rho ex2Omega ex2Init ε K_max).1 ∈
          ghwpFeasible ex2ChainSets ex2HubSet ∧
        (psaRun ex2ChainSets ex2HubSet ex2Rho ex2Omega ex2Init ε K_max).2 ≤
          ghwpObj ex2Rho ex2Omega ex2Init) := by
  have hρ : ∀ i : Fin 5, 0 ≤ ex2Rho i :=
    fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp ex2_isPolygonalChainWithHub i).1.le
  have hω_pos : ∀ i : Fin 5, 0 < ex2Omega i :=
    fun i ↦ ((isPolygonalChainWithHub_iff _ _).mp ex2_isPolygonalChainWithHub i).2
  have hω : ∀ i : Fin 5, 0 ≤ ex2Omega i := fun i ↦ (hω_pos i).le
  refine ⟨ex2_exists_optimal,
    fun u ↦ isGHWPOptimal_iff_equilibrium (by decide : 2 ≤ 5) convex_ex2ChainSets convex_ex2HubSet
      ex2_disjoint_chain ex2_disjoint_hub hρ hω u,
    psa_convergence_harmonic (by decide : 2 ≤ 5) ex2ChainSets_nonempty ex2HubSet_nonempty
      isClosed_ex2ChainSets isClosed_ex2HubSet convex_ex2ChainSets convex_ex2HubSet
      ex2_disjoint_chain ex2_disjoint_hub hρ hω_pos (Or.inl isBounded_ex2HubSet)
      ex2Init_mem_ghwpFeasible,
    fun ε K_max ↦ ⟨psaRun_mem_ghwpFeasible isClosed_ex2ChainSets isClosed_ex2HubSet
      convex_ex2ChainSets convex_ex2HubSet ex2Rho ex2Omega ex2Init_mem_ghwpFeasible ε K_max,
      psaRun_obj_le_init ex2ChainSets ex2HubSet ex2Rho ex2Omega ex2Init ε K_max⟩⟩

end SpatialExample

end Papers.arxiv_2603_00071
