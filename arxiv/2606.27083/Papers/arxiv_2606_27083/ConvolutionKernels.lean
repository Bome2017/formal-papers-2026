module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Bašić, Lejla Smajlović, and
   Zenan Šabanac, "Discrete space-time wave kernels on regular trees", arXiv:2606.27083 (v1),
   https://arxiv.org/abs/2606.27083. Original paper copyright (c) 2026 Amar Bašić, Lejla
   Smajlović, and Zenan Šabanac, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section
   5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_27083/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeBoundary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_27083.Defs
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radial Convolution Wave Kernels and Discrete Bessel Integral Representations

Radial step-convolution representation of the fundamental discrete space-time wave kernels on
$(q + 1)$-regular trees together with Fourier moment formulas for powers of cosine and sine and
Hansen--Bessel integral representations for discrete $I$-Bessel and $J$-Bessel functions from
Amar Bašić, Lejla Smajlović, and Zenan Šabanac, *"Discrete space-time wave kernels on regular
trees"* (`arXiv:2606.27083v1`), proved under standard Lean axioms.

## Main declarations
* `radialDelta0`, `radialNu`, `radialConv`, `radialConv_eq_sum_ballFinset`,
  `radialConv_eq_sum_sphereFinset`, `genCombLaplacian_eq_radialConv`, `radialConv_comp_iso`.
* `iterRadialStepConv`, `iterRadialStepConv_zero`, `iterRadialStepConv_one`,
  `iterRadialStepConv_succ`, `iterRadialStepConv_comp_iso`, `iterRadialStepConv_eq_of_dist_eq`,
  `iterRadialStepConv_eq_zero_of_lt_dist`, `mul_iterRadialStepConv_eq_iterate`.
* `convWaveKernelW`, `convWaveKernelV`, `convWaveKernelW_eq_of_dist_eq`,
  `convWaveKernelV_eq_of_dist_eq`, `convWaveKernelW_eq_waveOpW_single`,
  `convWaveKernelV_eq_waveOpV_single`, `convWaveKernelV_eq_sum_range`,
  `fwdDiff_sq_convWaveKernelW_eq_neg_genCombLaplacian`,
  `fwdDiff_sq_convWaveKernelV_eq_neg_genCombLaplacian`,
  `isDiscreteWaveSolution_convWaveKernelW`, `isDiscreteWaveSolution_convWaveKernelV`.
* `cos_pow_fourier_integral`, `sin_pow_fourier_integral`,
  `complex_discreteBesselI_integral_piecewise`, `complex_discreteBesselJ_integral_piecewise`,
  `discreteBesselI_integral_piecewise`, `discreteBesselJ_integral_piecewise`,
  `discreteBesselI_integral_eq`, `discreteBesselJ_integral_eq`.

## Source correspondence
Corresponds to `arXiv_Wave_Kernels_on_Trees.tex`
(`arXiv:2606.27083v1`): Section 2.2 (`\eqref{eq. def. conv}`,
`\eqref{wave w as conv}`, `\eqref{wave V as conv}`, `\eqref{eq. wave eq. prop}`) and Section 3
(`\label{sec:int-repr}`, `\eqref{eq:def-I-Bessel}`, `\eqref{eq:def-J-Bessel}`).

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2606_27083
open Finset MeasureTheory SimpleGraph

/-! ### 1. Radial Measures and Radial Graph Convolution -/
/-- Radial Dirac mass $\delta_0(n) = \mathbf{1}_{n = 0}$ on $\mathbb{N}_0$. -/
def radialDelta0 (n : ℕ) : ℝ := if n = 0 then 1 else 0
/-- Definitional formula for `radialDelta0`. -/
theorem radialDelta0_def (n : ℕ) : radialDelta0 n = if n = 0 then 1 else 0 := by rfl
/-- Evaluation of `radialDelta0` at `0`. -/
@[simp, grind =] theorem radialDelta0_zero : radialDelta0 0 = 1 := by rfl
/-- Evaluation of `radialDelta0` away from `0`. -/
@[simp, grind =] theorem radialDelta0_of_ne_zero {n : ℕ} (hn : n ≠ 0) : radialDelta0 n = 0 := by
  rw [radialDelta0_def, ite_eq_right_iff]; exact fun h ↦ absurd h hn
/-- On a tree, `radialDelta0 (G.dist x₀ x)` agrees with the vertex Kronecker delta at `x₀`. -/
theorem radialDelta0_dist_eq_ite {V : Type*} (G : SimpleGraph V) (hG : G.IsTree) (x₀ x : V) :
    radialDelta0 (G.dist x₀ x) = by classical exact if x = x₀ then 1 else 0 := by
  rcases eq_or_ne x x₀ with rfl | hx
  · simp
  · simp [hx, (hG.connected.pos_dist_of_ne hx.symm).ne']
/-- Normalized unit-sphere radial mass $\nu_d(n) = d^{-1}\mathbf{1}_{n = 1}$ on $\mathbb{N}_0$. -/
noncomputable def radialNu (d n : ℕ) : ℝ := if n = 1 then (d : ℝ)⁻¹ else 0
/-- Definitional formula for `radialNu`. -/
theorem radialNu_def (d n : ℕ) : radialNu d n = if n = 1 then (d : ℝ)⁻¹ else 0 := by rfl
/-- Evaluation of `radialNu` at `1`. -/
@[simp, grind =] theorem radialNu_one (d : ℕ) : radialNu d 1 = (d : ℝ)⁻¹ := by rfl
/-- Evaluation of `radialNu` away from `1`. -/
@[simp, grind =] theorem radialNu_of_ne_one (d : ℕ) {n : ℕ} (hn : n ≠ 1) : radialNu d n = 0 := by
  rw [radialNu_def, ite_eq_right_iff]; exact fun h ↦ absurd h hn
/-- Convolution $(f \ast g)(x) = \sum_{y \in V} f(d(x, y))\,g(y)$ on a simple graph `G`. -/
noncomputable def radialConv {V : Type*} (G : SimpleGraph V) (f : ℕ → ℝ) (g : V → ℝ) (x : V) :
    ℝ := ∑ᶠ y : V, f (G.dist x y) * g y
/-- Definitional formula for `radialConv`. -/
theorem radialConv_def {V : Type*} (G : SimpleGraph V) (f : ℕ → ℝ) (g : V → ℝ) (x : V) :
    radialConv G f g x = ∑ᶠ y : V, f (G.dist x y) * g y := by rfl
/-- Finite-ball reduction of `radialConv G f g x` for kernels supported in `{0, …, R}`. -/
theorem radialConv_eq_sum_ballFinset {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) (f : ℕ → ℝ) (g : V → ℝ) (x : V) (R : ℕ) (hf : ∀ r > R, f r = 0) :
    radialConv G f g x = ∑ y ∈ hG.ballFinset x R, f (G.dist x y) * g y := by
  rw [radialConv_def]
  refine finsum_eq_sum_of_support_subset (fun y ↦ f (G.dist x y) * g y) (s := hG.ballFinset x R)
    fun y hy ↦ ?_
  by_contra hy_ball; rw [Finset.mem_coe, hG.mem_ballFinset_iff, vertexLength_def] at hy_ball
  simp only [Function.mem_support, ne_eq, hf (G.dist x y) (Nat.lt_of_not_ge hy_ball), zero_mul,
    not_true_eq_false] at hy
/-- Shell decomposition of `radialConv G f g x` over `hG.sphereFinset x r` ($0 \le r \le R$). -/
theorem radialConv_eq_sum_sphereFinset {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) (f : ℕ → ℝ) (g : V → ℝ) (x : V) (R : ℕ) (hf : ∀ r > R, f r = 0) :
    radialConv G f g x = ∑ r ∈ range (R + 1), ∑ y ∈ hG.sphereFinset x r, f r * g y := by
  classical
  have hpart : hG.ballFinset x R = (range (R + 1)).biUnion (hG.sphereFinset x) := by
    ext y; simp only [hG.mem_ballFinset_iff, mem_biUnion, mem_range, hG.mem_sphereFinset_iff]
    exact ⟨fun h ↦ ⟨G.vertexLength x y, by omega, rfl⟩, fun ⟨_, hr, hy⟩ ↦ by omega⟩
  rw [radialConv_eq_sum_ballFinset G hG f g x R hf, hpart, sum_biUnion fun _ _ _ _ hne ↦
    disjoint_left.mpr fun _ h₁ h₂ ↦
      hne (((hG.mem_sphereFinset_iff).mp h₁).symm.trans ((hG.mem_sphereFinset_iff).mp h₂))]
  exact sum_congr rfl fun r _ ↦ sum_congr rfl fun y hy ↦ by
    rw [show G.dist x y = r by simpa only [vertexLength_def] using (hG.mem_sphereFinset_iff).mp hy]
/-- Graph isomorphism equivariance of `radialConv`. -/
theorem radialConv_comp_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (f : ℕ → ℝ) (g : W → ℝ) (x : V) :
    radialConv G f (g ∘ φ) x = radialConv G' f g (φ x) := by
  simp only [radialConv_def, Function.comp_apply]; rw [← finsum_comp_equiv φ.toEquiv]
  exact finsum_congr fun y ↦ by simp only [RelIso.coe_fn_toEquiv, φ.dist_eq]
/-- Radial convolution representation of `G.genCombLaplacian a b` on any $(q + 1)$-regular tree. -/
theorem genCombLaplacian_eq_radialConv {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (a b : ℝ) (f : V → ℝ) (x : V) :
    G.genCombLaplacian a b f x = ((q : ℝ) + 1) *
      radialConv G (fun n ↦ (b - a / ((q : ℝ) + 1)) * radialDelta0 n - b * radialNu (q + 1) n)
        f x := by
  classical
  let k : ℕ → ℝ := fun n ↦ (b - a / ((q : ℝ) + 1)) * radialDelta0 n - b * radialNu (q + 1) n
  have hk_supp : ∀ r > 1, k r = 0 := fun r hr ↦ by
    simp [k, show r ≠ 0 by omega, show r ≠ 1 by omega]
  have hball : hG.ballFinset x 1 = insert x (G.neighborFinset x) := by
    ext y; simp only [hG.mem_ballFinset_iff, vertexLength_def, Finset.mem_insert,
      mem_neighborFinset, ← dist_eq_one_iff_adj]
    rw [eq_comm (a := y), ← hG.connected.dist_eq_zero_iff]; omega
  rw [radialConv_eq_sum_ballFinset G hG k f x 1 hk_supp, hball,
    Finset.sum_insert (G.notMem_neighborFinset_self x)]
  have hnb : ∑ y ∈ G.neighborFinset x, k (G.dist x y) * f y =
      (-b * ((q : ℝ) + 1)⁻¹) * G.adjOp f x := by
    rw [G.adjOp_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hd1 : G.dist x y = 1 := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x y).mp hy)
    simp only [k, hd1, radialDelta0_of_ne_zero one_ne_zero, mul_zero, radialNu_one, zero_sub,
      Nat.cast_add, Nat.cast_one, neg_mul, mul_assoc]
  have hq1_ne : ((q : ℝ) + 1) ≠ 0 := by positivity
  rw [dist_self, hnb, show k 0 = b - a / ((q : ℝ) + 1) by simp [k],
    G.genCombLaplacian_of_isRegularOfDegree hreg]
  push_cast; field_simp [hq1_ne]; ring

/-! ### 2. Iterated Radial Step Convolutions and Fundamental Wave Kernels -/
/-- Inductively defined $k$-fold radial step convolution $(B \delta_0 - A \nu_d)^{(\ast k)}(x)$
centered at the root vertex `x₀`. -/
noncomputable def iterRadialStepConv {V : Type*} (G : SimpleGraph V) (d : ℕ) (x₀ : V) (B A : ℝ) :
    ℕ → V → ℝ
  | 0, x => by classical exact if x = x₀ then 1 else 0
  | 1, x => B * radialDelta0 (G.dist x₀ x) - A * radialNu d (G.dist x₀ x)
  | k + 2, x => radialConv G (fun n ↦ B * radialDelta0 n - A * radialNu d n)
      (iterRadialStepConv G d x₀ B A (k + 1)) x
/-- At `k = 0`, `iterRadialStepConv G d x₀ B A 0 x` is the Kronecker delta at `x₀`. -/
@[simp] theorem iterRadialStepConv_zero {V : Type*} (G : SimpleGraph V) (d : ℕ) (x₀ : V)
    (B A : ℝ) (x : V) :
    iterRadialStepConv G d x₀ B A 0 x = by classical exact if x = x₀ then 1 else 0 := by rfl
/-- At `k = 1`, `iterRadialStepConv` evaluates the radial step kernel at `G.dist x₀ x`. -/
@[simp] theorem iterRadialStepConv_one {V : Type*} (G : SimpleGraph V) (d : ℕ) (x₀ : V)
    (B A : ℝ) (x : V) : iterRadialStepConv G d x₀ B A 1 x =
      B * radialDelta0 (G.dist x₀ x) - A * radialNu d (G.dist x₀ x) := by rfl
/-- Inductive step formula for `iterRadialStepConv` at `k + 2`. -/
theorem iterRadialStepConv_add_two {V : Type*} (G : SimpleGraph V) (d : ℕ) (x₀ : V) (B A : ℝ)
    (k : ℕ) (x : V) : iterRadialStepConv G d x₀ B A (k + 2) x =
      radialConv G (fun n ↦ B * radialDelta0 n - A * radialNu d n)
        (iterRadialStepConv G d x₀ B A (k + 1)) x := by rfl
/-- Unified step-convolution recurrence for `iterRadialStepConv` valid for all `k : ℕ`. -/
theorem iterRadialStepConv_succ {V : Type*} (G : SimpleGraph V) (d : ℕ) (x₀ : V) (B A : ℝ)
    (k : ℕ) (x : V) : iterRadialStepConv G d x₀ B A (k + 1) x =
      radialConv G (fun n ↦ B * radialDelta0 n - A * radialNu d n)
        (iterRadialStepConv G d x₀ B A k) x := by
  classical
  cases k with
  | zero =>
    rw [radialConv_def, iterRadialStepConv_one]
    have hpt (y : V) : (B * radialDelta0 (G.dist x y) - A * radialNu d (G.dist x y)) *
          iterRadialStepConv G d x₀ B A 0 y =
        if y = x₀ then B * radialDelta0 (G.dist x₀ x) - A * radialNu d (G.dist x₀ x) else 0 := by
      rw [iterRadialStepConv_zero]; split_ifs with hy
      · subst hy; rw [mul_one, G.dist_comm]
      · rw [mul_zero]
    simp_rw [hpt]; symm
    exact (finsum_eq_single (fun y ↦
        if y = x₀ then B * radialDelta0 (G.dist x₀ x) - A * radialNu d (G.dist x₀ x) else 0)
      x₀ (fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy)).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
  | succ _ => exact iterRadialStepConv_add_two G d x₀ B A _ x
/-- Graph isomorphism equivariance of `iterRadialStepConv`. -/
theorem iterRadialStepConv_comp_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (d : ℕ) (x₀ : V) (B A : ℝ) (k : ℕ) (x : V) :
    iterRadialStepConv G d x₀ B A k x = iterRadialStepConv G' d (φ x₀) B A k (φ x) := by
  classical
  induction k generalizing x with
  | zero => simp [iterRadialStepConv_zero, φ.injective.eq_iff]
  | succ k ih =>
    rw [iterRadialStepConv_succ, iterRadialStepConv_succ, ← radialConv_comp_iso φ]
    exact congrArg (fun h ↦ radialConv G _ h x) (funext ih)
/-- Radiality of `iterRadialStepConv` on any `d`-regular tree. -/
theorem iterRadialStepConv_eq_of_dist_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {d : ℕ} (hreg : G.IsRegularOfDegree d) (x₀ : V) (B A : ℝ) (k : ℕ)
    {x₁ x₂ : V} (hdist : G.dist x₀ x₁ = G.dist x₀ x₂) :
    iterRadialStepConv G d x₀ B A k x₁ = iterRadialStepConv G d x₀ B A k x₂ := by
  obtain ⟨φ, hx₀, hx⟩ := exists_iso_of_isTree_isRegularOfDegree_dist_eq hG hreg hdist
  rw [iterRadialStepConv_comp_iso φ, hx₀, hx]
/-- Finite support of `iterRadialStepConv`: vanishes whenever `k < G.dist x₀ x`. -/
theorem iterRadialStepConv_eq_zero_of_lt_dist {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) (d : ℕ) (x₀ : V) (B A : ℝ) {k : ℕ} {x : V} (hk : k < G.dist x₀ x) :
    iterRadialStepConv G d x₀ B A k x = 0 := by
  classical
  induction k generalizing x with
  | zero => rw [iterRadialStepConv_zero, ite_eq_right_iff]; rintro rfl; simp at hk
  | succ k ih =>
    let step : ℕ → ℝ := fun n ↦ B * radialDelta0 n - A * radialNu d n
    have hsupp : ∀ r > 1, step r = 0 := fun r hr ↦ by
      simp [step, show r ≠ 0 by omega, show r ≠ 1 by omega]
    rw [iterRadialStepConv_succ, radialConv_eq_sum_ballFinset G hG step _ x 1 hsupp]
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hxy : G.dist x y ≤ 1 := by
      simpa only [vertexLength_def] using (hG.mem_ballFinset_iff).mp hy
    have htri : G.dist x₀ x ≤ G.dist x₀ y + G.dist y x := hG.connected.dist_triangle
    rw [G.dist_comm (u := y) (v := x)] at htri
    rw [ih (by omega : k < G.dist x₀ y), mul_zero]
/-- Bridge between $k$-fold radial step convolution, iterates of `G.genCombLaplacian`, and powers
of `G.genCombLaplacianCLM` applied to `lp.single 2 x₀ 1`. -/
theorem mul_iterRadialStepConv_eq_iterate {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V)
    (a b : ℝ) (k : ℕ) (x : V) :
    ((q : ℝ) + 1) ^ k * iterRadialStepConv G (q + 1) x₀ (b - a / ((q : ℝ) + 1)) b k x =
      ((G.genCombLaplacian a b)^[k] (fun y ↦ if y = x₀ then 1 else 0)) x ∧
      ((G.genCombLaplacian a b)^[k] (fun y ↦ if y = x₀ then 1 else 0)) x =
        (((G.genCombLaplacianCLM hreg a b) ^ k) (lp.single 2 x₀ 1) : V → ℝ) x := by
  have h1 : ∀ k x, ((q : ℝ) + 1) ^ k *
        iterRadialStepConv G (q + 1) x₀ (b - a / ((q : ℝ) + 1)) b k x =
      ((G.genCombLaplacian a b)^[k] (fun y ↦ if y = x₀ then 1 else 0)) x := by
    intro k; induction k with
    | zero =>
      intro x; rw [pow_zero, one_mul, iterRadialStepConv_zero, Function.iterate_zero_apply]
      split_ifs <;> rfl
    | succ k ih =>
      intro x; rw [pow_succ', mul_assoc, iterRadialStepConv_succ, Function.iterate_succ_apply']
      let step : ℕ → ℝ :=
        fun n ↦ (b - a / ((q : ℝ) + 1)) * radialDelta0 n - b * radialNu (q + 1) n
      have hsupp : ∀ r > 1, step r = 0 := fun r hr ↦ by
        simp [step, show r ≠ 0 by omega, show r ≠ 1 by omega]
      have hconv : radialConv G step (fun y ↦ ((q : ℝ) + 1) ^ k *
            iterRadialStepConv G (q + 1) x₀ (b - a / ((q : ℝ) + 1)) b k y) x =
          ((q : ℝ) + 1) ^ k * radialConv G step
            (iterRadialStepConv G (q + 1) x₀ (b - a / ((q : ℝ) + 1)) b k) x := by
        rw [radialConv_eq_sum_ballFinset G hG step _ x 1 hsupp,
          radialConv_eq_sum_ballFinset G hG step _ x 1 hsupp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [← hconv, genCombLaplacian_eq_radialConv G hG hreg]; congr 2; ext y; exact ih y
  have h2 : ∀ k (f : lp (fun _ : V ↦ ℝ) 2) x, ((G.genCombLaplacian a b)^[k] f) x =
        ((((G.genCombLaplacianCLM hreg a b) ^ k) f) : V → ℝ) x := by
    intro k f; induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply']
      simp only [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        G.genCombLaplacianCLM_apply]
      exact congrArg (fun g ↦ G.genCombLaplacian a b g x) (funext ih)
  have hs : ((lp.single (E := fun _ : V ↦ ℝ) 2 x₀ 1 : lp (fun _ : V ↦ ℝ) 2) : V → ℝ) =
      fun y ↦ if y = x₀ then 1 else 0 := by ext y; rw [lp.coeFn_single, Pi.single_apply, eq_comm]
  exact ⟨h1 k x, (congrArg (fun g ↦ ((G.genCombLaplacian a b)^[k] g) x) hs.symm).trans
    (h2 k (lp.single 2 x₀ 1) x)⟩
/-- Convolution series representation of the even fundamental wave kernel $W_{q+1}^{a,b}$. -/
noncomputable def convWaveKernelW {V : Type*} (G : SimpleGraph V) (q : ℕ) (x₀ : V) (a b : ℝ)
    (x : V) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t / 2 + 1), (-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ) * ((q : ℝ) + 1) ^ k *
    iterRadialStepConv G (q + 1) x₀ (b - a / ((q : ℝ) + 1)) b k x
/-- Definitional formula for `convWaveKernelW`. -/
theorem convWaveKernelW_def {V : Type*} (G : SimpleGraph V) (q : ℕ) (x₀ : V) (a b : ℝ)
    (x : V) (t : ℕ) : convWaveKernelW G q x₀ a b x t = ∑ k ∈ Finset.range (t / 2 + 1),
      (-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ) * ((q : ℝ) + 1) ^ k *
        iterRadialStepConv G (q + 1) x₀ (b - a / ((q : ℝ) + 1)) b k x := by rfl
/-- Convolution series representation of the odd fundamental wave kernel $V_{q+1}^{a,b}$. -/
noncomputable def convWaveKernelV {V : Type*} (G : SimpleGraph V) (q : ℕ) (x₀ : V) (a b : ℝ)
    (x : V) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range ((t + 1) / 2), (-1 : ℝ) ^ k * (t.choose (2 * k + 1) : ℝ) * ((q : ℝ) + 1) ^ k *
    iterRadialStepConv G (q + 1) x₀ (b - a / ((q : ℝ) + 1)) b k x
/-- Definitional formula for `convWaveKernelV`. -/
theorem convWaveKernelV_def {V : Type*} (G : SimpleGraph V) (q : ℕ) (x₀ : V) (a b : ℝ)
    (x : V) (t : ℕ) : convWaveKernelV G q x₀ a b x t = ∑ k ∈ Finset.range ((t + 1) / 2),
      (-1 : ℝ) ^ k * (t.choose (2 * k + 1) : ℝ) * ((q : ℝ) + 1) ^ k *
        iterRadialStepConv G (q + 1) x₀ (b - a / ((q : ℝ) + 1)) b k x := by rfl
/-- Radiality of `convWaveKernelW` on any $(q + 1)$-regular tree. -/
theorem convWaveKernelW_eq_of_dist_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (a b : ℝ) (t : ℕ)
    {x₁ x₂ : V} (hdist : G.dist x₀ x₁ = G.dist x₀ x₂) :
    convWaveKernelW G q x₀ a b x₁ t = convWaveKernelW G q x₀ a b x₂ t := by
  simp only [convWaveKernelW_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iterRadialStepConv_eq_of_dist_eq G hG hreg x₀ _ b k hdist]
/-- Radiality of `convWaveKernelV` on any $(q + 1)$-regular tree. -/
theorem convWaveKernelV_eq_of_dist_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (a b : ℝ) (t : ℕ)
    {x₁ x₂ : V} (hdist : G.dist x₀ x₁ = G.dist x₀ x₂) :
    convWaveKernelV G q x₀ a b x₁ t = convWaveKernelV G q x₀ a b x₂ t := by
  simp only [convWaveKernelV_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iterRadialStepConv_eq_of_dist_eq G hG hreg x₀ _ b k hdist]
/-- Identification of `convWaveKernelW` with `waveOpW` applied to `lp.single 2 x₀ 1`. -/
theorem convWaveKernelW_eq_waveOpW_single {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V)
    (a b : ℝ) (x : V) (t : ℕ) :
    convWaveKernelW G q x₀ a b x t = ((waveOpW G hreg a b t (lp.single 2 x₀ 1)) : V → ℝ) x := by
  rw [convWaveKernelW_def, waveOpW_def, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbr := (mul_iterRadialStepConv_eq_iterate G hG hreg x₀ a b k x).1.trans
    (mul_iterRadialStepConv_eq_iterate G hG hreg x₀ a b k x).2
  rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← hbr]; ring
/-- Identification of `convWaveKernelV` with `waveOpV` applied to `lp.single 2 x₀ 1`. -/
theorem convWaveKernelV_eq_waveOpV_single {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    [DecidableEq V] (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V)
    (a b : ℝ) (x : V) (t : ℕ) :
    convWaveKernelV G q x₀ a b x t = ((waveOpV G hreg a b t (lp.single 2 x₀ 1)) : V → ℝ) x := by
  rw [convWaveKernelV_def, waveOpV_def, sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbr := (mul_iterRadialStepConv_eq_iterate G hG hreg x₀ a b k x).1.trans
    (mul_iterRadialStepConv_eq_iterate G hG hreg x₀ a b k x).2
  rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← hbr]; ring
/-- Time-summation identity $V_{q+1}^{a,b}(x; t) = \sum_{m=0}^{t-1} W_{q+1}^{a,b}(x; m)$. -/
theorem convWaveKernelV_eq_sum_range {V : Type*} (G : SimpleGraph V) (q : ℕ) (x₀ : V) (a b : ℝ)
    (x : V) (t : ℕ) :
    convWaveKernelV G q x₀ a b x t = ∑ m ∈ Finset.range t, convWaveKernelW G q x₀ a b x m := by
  rcases Nat.eq_zero_or_pos t with rfl | ht; · simp [convWaveKernelV_def]
  let S (k : ℕ) : ℝ := (-1 : ℝ) ^ k * ((q : ℝ) + 1) ^ k *
    iterRadialStepConv G (q + 1) x₀ (b - a / ((q : ℝ) + 1)) b k x
  have hexp (m : ℕ) (hm : m ∈ Finset.range t) : convWaveKernelW G q x₀ a b x m =
      ∑ k ∈ Finset.range ((t + 1) / 2), (m.choose (2 * k) : ℝ) * S k := by
    rw [convWaveKernelW_def, Finset.sum_congr rfl fun k _ ↦ (by dsimp only [S]; ring :
      _ = (m.choose (2 * k) : ℝ) * S k)]
    have hm' := Finset.mem_range.mp hm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hk; omega : m < 2 * k)]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, convWaveKernelV_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, sum_range_choose_eq_real]; dsimp only [S]; ring
/-- Initial value of `convWaveKernelW` at `t = 0`. -/
@[simp] theorem convWaveKernelW_zero_right {V : Type*} (G : SimpleGraph V) (q : ℕ) (x₀ : V)
    (a b : ℝ) (x : V) :
    convWaveKernelW G q x₀ a b x 0 = by classical exact if x = x₀ then 1 else 0 := by
  simp [convWaveKernelW_def]
/-- Initial forward difference of `convWaveKernelW` at `t = 0`. -/
theorem fwdDiff_convWaveKernelW_zero {V : Type*} (G : SimpleGraph V) (q : ℕ) (x₀ : V) (a b : ℝ)
    (x : V) : fwdDiff 1 (convWaveKernelW G q x₀ a b x) 0 = 0 := by
  simp [fwdDiff_one_apply, convWaveKernelW_def]
/-- Initial value of `convWaveKernelV` at `t = 0`. -/
@[simp] theorem convWaveKernelV_zero_right {V : Type*} (G : SimpleGraph V) (q : ℕ) (x₀ : V)
    (a b : ℝ) (x : V) : convWaveKernelV G q x₀ a b x 0 = 0 := by simp [convWaveKernelV_def]
/-- Forward difference of `convWaveKernelV` in time equals `convWaveKernelW`. -/
theorem fwdDiff_convWaveKernelV_eq_convWaveKernelW {V : Type*} (G : SimpleGraph V) (q : ℕ)
    (x₀ : V) (a b : ℝ) (x : V) (t : ℕ) :
    fwdDiff 1 (convWaveKernelV G q x₀ a b x) t = convWaveKernelW G q x₀ a b x t := by
  rw [fwdDiff_one_apply, convWaveKernelV_eq_sum_range, convWaveKernelV_eq_sum_range,
    Finset.sum_range_succ, add_sub_cancel_left]
/-- Initial forward difference of `convWaveKernelV` at `t = 0`. -/
theorem fwdDiff_convWaveKernelV_zero {V : Type*} (G : SimpleGraph V) (q : ℕ) (x₀ : V) (a b : ℝ)
    (x : V) :
    fwdDiff 1 (convWaveKernelV G q x₀ a b x) 0 = by classical exact if x = x₀ then 1 else 0 := by
  rw [fwdDiff_convWaveKernelV_eq_convWaveKernelW, convWaveKernelW_zero_right]
/-- Direct binomial-difference and step-convolution identity
$\partial_t^2 W_{q+1}^{a,b}(x; t) = -\Delta_G^{a,b} W_{q+1}^{a,b}(x; t)$. -/
theorem fwdDiff_sq_convWaveKernelW_eq_neg_genCombLaplacian {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V)
    (a b : ℝ) (x : V) (t : ℕ) : (fwdDiff 1)^[2] (convWaveKernelW G q x₀ a b x) t =
      -G.genCombLaplacian a b (fun y ↦ convWaveKernelW G q x₀ a b y t) x := by
  let B : ℝ := b - a / ((q : ℝ) + 1); let M : ℕ := t / 2 + 1
  let step : ℕ → ℝ := fun n ↦ B * radialDelta0 n - b * radialNu (q + 1) n
  have hsupp : ∀ r > 1, step r = 0 := fun r hr ↦ by
    simp [step, show r ≠ 0 by omega, show r ≠ 1 by omega]
  have hexp (m : ℕ) (hm : m ≤ t + 2) (y : V) : convWaveKernelW G q x₀ a b y m =
      ∑ k ∈ range (M + 1), (-1 : ℝ) ^ k * (m.choose (2 * k) : ℝ) * ((q : ℝ) + 1) ^ k *
        iterRadialStepConv G (q + 1) x₀ B b k y := by
    rw [convWaveKernelW_def]; refine sum_subset (range_mono (by omega)) fun k _ hk ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hk; omega : m < 2 * k)]
  have hdiff : (fwdDiff 1)^[2] (convWaveKernelW G q x₀ a b x) t = ∑ k ∈ range M,
      -((-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ) * ((q : ℝ) + 1) ^ (k + 1) *
        iterRadialStepConv G (q + 1) x₀ B b (k + 1) x) := by
    rw [fwdDiff_one_sq_apply, hexp (t + 2) (by omega) x, hexp (t + 1) (by omega) x,
      hexp t (by omega) x, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_range_succ']
    have hk0 : (-1 : ℝ) ^ 0 * ((t + 2).choose (2 * 0) : ℝ) * ((q : ℝ) + 1) ^ 0 *
          iterRadialStepConv G (q + 1) x₀ B b 0 x -
        2 * ((-1 : ℝ) ^ 0 * ((t + 1).choose (2 * 0) : ℝ) * ((q : ℝ) + 1) ^ 0 *
          iterRadialStepConv G (q + 1) x₀ B b 0 x) +
        (-1 : ℝ) ^ 0 * (t.choose (2 * 0) : ℝ) * ((q : ℝ) + 1) ^ 0 *
          iterRadialStepConv G (q + 1) x₀ B b 0 x = 0 := by
      simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]; ring
    rw [hk0, add_zero]; refine sum_congr rfl fun k _ ↦ ?_
    have hch : ((t + 2).choose (2 * (k + 1)) : ℝ) - 2 * ((t + 1).choose (2 * (k + 1)) : ℝ) +
        (t.choose (2 * (k + 1)) : ℝ) = (t.choose (2 * k) : ℝ) := by
      simpa only [fwdDiff_one_sq_apply, Nat.mul_succ] using fwdDiff_one_sq_choose_add_two (2 * k) t
    rw [pow_succ (-1 : ℝ) k]; linear_combination (-1 : ℝ) ^ k *
      -(((q : ℝ) + 1) ^ (k + 1) * iterRadialStepConv G (q + 1) x₀ B b (k + 1) x) * hch
  rw [hdiff, genCombLaplacian_eq_radialConv G hG hreg a b _ x,
    radialConv_eq_sum_ballFinset G hG step _ x 1 hsupp]
  have hrhs : ∑ y ∈ hG.ballFinset x 1, step (G.dist x y) * convWaveKernelW G q x₀ a b y t =
      ∑ k ∈ range M, (-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ) * ((q : ℝ) + 1) ^ k *
        ∑ y ∈ hG.ballFinset x 1, step (G.dist x y) * iterRadialStepConv G (q + 1) x₀ B b k y := by
    rw [sum_congr rfl fun y _ ↦ show step (G.dist x y) * convWaveKernelW G q x₀ a b y t =
        ∑ k ∈ range M, (-1 : ℝ) ^ k * (t.choose (2 * k) : ℝ) * ((q : ℝ) + 1) ^ k *
          (step (G.dist x y) * iterRadialStepConv G (q + 1) x₀ B b k y) by
      rw [convWaveKernelW_def, mul_sum]; exact sum_congr rfl fun k _ ↦ by ring, sum_comm]
    exact sum_congr rfl fun k _ ↦ (mul_sum _ _ _).symm
  rw [hrhs, mul_sum, ← sum_neg_distrib]; refine sum_congr rfl fun k _ ↦ ?_
  rw [iterRadialStepConv_succ, radialConv_eq_sum_ballFinset G hG step _ x 1 hsupp,
    pow_succ' ((q : ℝ) + 1) k]; ring
/-- Fundamental convolution kernel theorem for $W_{q+1}^{a,b}$ on any $(q + 1)$-regular tree. -/
theorem isDiscreteWaveSolution_convWaveKernelW {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (a b : ℝ) :
    let W := convWaveKernelW G q x₀ a b
    IsDiscreteWaveSolution G a b W ∧
      (∀ x, W x 0 = by classical exact if x = x₀ then 1 else 0) ∧ (∀ x, fwdDiff 1 (W x) 0 = 0) ∧
      ∀ W' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b W' →
        (∀ x, W' x 0 = by classical exact if x = x₀ then 1 else 0) →
        (∀ x, fwdDiff 1 (W' x) 0 = 0) → W' = W := by
  intro W
  have hsol : IsDiscreteWaveSolution G a b W := (isDiscreteWaveSolution_def G a b W).mpr fun x t ↦
    by linarith [fwdDiff_sq_convWaveKernelW_eq_neg_genCombLaplacian G hG hreg x₀ a b x t]
  have h0 := convWaveKernelW_zero_right G q x₀ a b
  have h0' := fwdDiff_convWaveKernelW_zero G q x₀ a b
  exact ⟨hsol, h0, h0', fun W' hW' hW'0 hW'0' ↦ eq_of_isDiscreteWaveSolution hW' hsol
    (fun x ↦ (hW'0 x).trans (h0 x).symm) (fun x ↦ (hW'0' x).trans (h0' x).symm)⟩
/-- Fundamental convolution kernel theorem for $V_{q+1}^{a,b}$ on any $(q + 1)$-regular tree. -/
theorem isDiscreteWaveSolution_convWaveKernelV {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V) (a b : ℝ) :
    let Vfn := convWaveKernelV G q x₀ a b
    IsDiscreteWaveSolution G a b Vfn ∧ (∀ x, Vfn x 0 = 0) ∧
      (∀ x, fwdDiff 1 (Vfn x) 0 = by classical exact if x = x₀ then 1 else 0) ∧
      ∀ V' : V → ℕ → ℝ, IsDiscreteWaveSolution G a b V' → (∀ x, V' x 0 = 0) →
        (∀ x, fwdDiff 1 (V' x) 0 = by classical exact if x = x₀ then 1 else 0) → V' = Vfn := by
  intro Vfn
  have hW := isDiscreteWaveSolution_convWaveKernelW G hG hreg x₀ a b
  have heq : Vfn = fun x t ↦ ∑ m ∈ range t, convWaveKernelW G q x₀ a b x m :=
    funext fun x ↦ funext (convWaveKernelV_eq_sum_range G q x₀ a b x)
  have hsol : IsDiscreteWaveSolution G a b Vfn :=
    heq ▸ (isDiscreteWaveSolution_sum_range hW.1 hW.2.2.1).1
  have h0 := convWaveKernelV_zero_right G q x₀ a b
  have h0' := fwdDiff_convWaveKernelV_zero G q x₀ a b
  exact ⟨hsol, h0, h0', fun V' hV' hV'0 hV'0' ↦ eq_of_isDiscreteWaveSolution hV' hsol
    (fun x ↦ (hV'0 x).trans (h0 x).symm) (fun x ↦ (hV'0' x).trans (h0' x).symm)⟩
/-- Wave equation identity $\partial_t^2 V_{q+1}^{a,b} = -\Delta_G^{a,b} V_{q+1}^{a,b}$. -/
theorem fwdDiff_sq_convWaveKernelV_eq_neg_genCombLaplacian {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (x₀ : V)
    (a b : ℝ) (x : V) (t : ℕ) : (fwdDiff 1)^[2] (convWaveKernelV G q x₀ a b x) t =
      -G.genCombLaplacian a b (fun y ↦ convWaveKernelV G q x₀ a b y t) x := by
  linarith [(isDiscreteWaveSolution_def G a b _).mp
    (isDiscreteWaveSolution_convWaveKernelV G hG hreg x₀ a b).1 x t]

/-! ### 3. Trigonometric Fourier Moments and Discrete Bessel Integral Representations -/
private lemma euler_pow_fourier_eval (a d : ℂ) (j n : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        ((a * Complex.exp (-(u * Complex.I)) + Complex.exp (u * Complex.I)) / d) ^ j *
          Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ j ∧ Even (j - n) then
        a ^ ((j + n) / 2) / d ^ j * (j.choose ((j - n) / 2) : ℂ) else 0 := by
  let c (k : ℕ) : ℂ := a ^ k / d ^ j * (j.choose k : ℂ)
  have hexp (u : ℝ) :
      ((a * Complex.exp (-(u * Complex.I)) + Complex.exp (u * Complex.I)) / d) ^ j *
        Complex.exp (Complex.I * (n : ℂ) * u) = ∑ k ∈ range (j + 1),
          c k * Complex.exp (((j + n - 2 * k : ℤ) : ℂ) * u * Complex.I) := by
    rw [div_pow, div_mul_eq_mul_div, add_pow, sum_mul, sum_div]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≤ j := mem_range_succ_iff.mp hk
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have he : Complex.exp ((k : ℂ) * -(u * Complex.I)) *
          Complex.exp (((j - k : ℕ) : ℂ) * (u * Complex.I)) *
          Complex.exp (Complex.I * (n : ℂ) * u) =
        Complex.exp (((j + n - 2 * k : ℤ) : ℂ) * u * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast [hkj]; ring
    dsimp only [c]; rw [← he]; ring
  have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp_rw [hexp]; rw [intervalIntegral.integral_finsetSum fun k _ ↦
    (by fun_prop : Continuous fun u : ℝ ↦
      c k * Complex.exp (((j + n - 2 * k : ℤ) : ℂ) * u * Complex.I)).intervalIntegrable _ _,
    sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]]
  split_ifs with h
  · rcases h with ⟨hnj, m, hm⟩
    have hk_mem : (j + n) / 2 ∈ range (j + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single ((j + n) / 2)]
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (by omega) hc]; dsimp only [c]
      rw [← Nat.choose_symm (by omega : (j + n) / 2 ≤ j),
        show j - (j + n) / 2 = (j - n) / 2 by omega]; field_simp [hpi]
    · intro k _ hk_ne
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega), mul_zero]
    · intro hnot; exact absurd hk_mem hnot
  · rw [sum_eq_zero fun k hk ↦ by
      have hkj : k ≤ j := mem_range_succ_iff.mp hk
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 fun h0' ↦ h ⟨by omega, j - k, by omega⟩,
        mul_zero], mul_zero]
/-- Fourier integral of $(\cos u)^j e^{i n u}$ over $[-\pi, \pi]$ normalized by $(2\pi)^{-1}$. -/
theorem cos_pow_fourier_integral (j n : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        (Real.cos u : ℂ) ^ j * Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ j ∧ Even (j - n) then (1 / 2 : ℂ) ^ j * (j.choose ((j - n) / 2) : ℂ) else 0 := by
  have hcos (u : ℝ) : (Real.cos u : ℂ) =
      ((1 : ℂ) * Complex.exp (-(u * Complex.I)) + Complex.exp (u * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; ring
  simp_rw [hcos]; rw [euler_pow_fourier_eval]; split_ifs <;> simp [one_div, inv_pow]
/-- Fourier integral of $(\sin u)^j e^{i n u}$ over $[-\pi, \pi]$ normalized by $(2\pi)^{-1}$. -/
theorem sin_pow_fourier_integral (j n : ℕ) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        (Real.sin u : ℂ) ^ j * Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ j ∧ Even (j - n) then
        (-1 : ℂ) ^ ((j + n) / 2) / (2 * Complex.I) ^ j * (j.choose ((j - n) / 2) : ℂ) else 0 := by
  have hsin (u : ℝ) : (Real.sin u : ℂ) =
      ((-1 : ℂ) * Complex.exp (-(u * Complex.I)) + Complex.exp (u * Complex.I)) /
        (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin, eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    ring_nf; rw [Complex.I_sq]; ring
  simp_rw [hsin]; exact euler_pow_fourier_eval (-1) (2 * Complex.I) j n

private lemma binomial_trig_fourier_sum (n k : ℕ) (β : ℂ) (f : ℝ → ℂ) (hf : Continuous f) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        (1 + β * f u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      ∑ j ∈ range (k + 1), (k.choose j : ℂ) * β ^ j *
        ((2 * Real.pi : ℂ)⁻¹ *
          ∫ u in (-Real.pi)..Real.pi, f u ^ j * Complex.exp (Complex.I * (n : ℂ) * u)) := by
  have hexp (u : ℝ) : (1 + β * f u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u) =
      ∑ j ∈ range (k + 1), ((k.choose j : ℂ) * β ^ j) *
        (f u ^ j * Complex.exp (Complex.I * (n : ℂ) * u)) := by
    rw [add_comm 1, add_pow, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_pow]; ring
  simp_rw [hexp]; rw [intervalIntegral.integral_finsetSum fun j _ ↦
    (by fun_prop : Continuous fun u : ℝ ↦ ((k.choose j : ℂ) * β ^ j) *
      (f u ^ j * Complex.exp (Complex.I * (n : ℂ) * u))).intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun j _ ↦ by rw [intervalIntegral.integral_const_mul]; ring

private lemma sum_ite_even_sub_reindex (n k : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range (k + 1), if n ≤ j ∧ Even (j - n) then f j else 0) =
      if n ≤ k then ∑ ℓ ∈ Finset.range ((k - n) / 2 + 1), f (n + 2 * ℓ) else 0 := by
  split_ifs with hnk
  · rw [← Finset.sum_filter]; symm
    refine Finset.sum_bij' (fun ℓ _ ↦ n + 2 * ℓ) (fun j _ ↦ (j - n) / 2) ?_ ?_ ?_ ?_ ?_
    · intro ℓ hℓ; simp only [Finset.mem_range] at hℓ
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, ℓ, by omega⟩⟩
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hj_range, _, _, _⟩
      simp only [Finset.mem_range] at hj_range ⊢; omega
    · intro _ _; omega
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨_, _, _, _⟩; omega
    · intro _ _; rfl
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≤ k := Finset.mem_range_succ_iff.mp hj
    exact ite_eq_right_iff.mpr fun hc ↦ absurd (hc.1.trans hjk) hnk

private lemma choose_mul_choose_eq_trinomial {n k ℓ : ℕ} (h : n + 2 * ℓ ≤ k) :
    (k.choose (n + 2 * ℓ) : ℂ) * ((n + 2 * ℓ).choose ℓ : ℂ) = (k.factorial : ℂ) /
      ((ℓ.factorial : ℂ) * ((k - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) := by
  have h1 : (n + 2 * ℓ).choose ℓ * ℓ.factorial * (n + ℓ).factorial = (n + 2 * ℓ).factorial := by
    simpa only [show n + 2 * ℓ - ℓ = n + ℓ by omega] using
      Nat.choose_mul_factorial_mul_factorial (by omega : ℓ ≤ n + 2 * ℓ)
  have h2 :
      k.choose (n + 2 * ℓ) * (n + 2 * ℓ).factorial * (k - 2 * ℓ - n).factorial = k.factorial := by
    simpa only [show k - (n + 2 * ℓ) = k - 2 * ℓ - n by omega] using
      Nat.choose_mul_factorial_mul_factorial h
  have hden :
      ((ℓ.factorial : ℂ) * ((k - 2 * ℓ - n).factorial : ℂ) * ((n + ℓ).factorial : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hden]; exact_mod_cast (by
    rw [show k.choose (n + 2 * ℓ) * (n + 2 * ℓ).choose ℓ *
        (ℓ.factorial * (k - 2 * ℓ - n).factorial * (n + ℓ).factorial) =
      k.choose (n + 2 * ℓ) * ((n + 2 * ℓ).choose ℓ * ℓ.factorial * (n + ℓ).factorial) *
        (k - 2 * ℓ - n).factorial by ring, h1, h2])
/-- Piecewise Hansen--Bessel integral representation of `Complex.discreteBesselI`. -/
theorem complex_discreteBesselI_integral_piecewise (n k : ℕ) (α : ℂ) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        (1 + α * Real.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ k then Complex.discreteBesselI α n k else 0 := by
  rw [binomial_trig_fourier_sum n k α (fun u ↦ (Real.cos u : ℂ)) (by fun_prop)]
  simp_rw [cos_pow_fourier_integral, mul_ite, mul_zero]; rw [sum_ite_even_sub_reindex]
  split_ifs with hnk
  · rw [Complex.discreteBesselI_of_le α hnk]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_bound : n + 2 * ℓ ≤ k := by rw [Finset.mem_range] at hℓ; omega
    rw [show (n + 2 * ℓ - n) / 2 = ℓ by omega, show 2 * ℓ + n = n + 2 * ℓ by omega,
      div_eq_mul_inv, mul_pow]
    linear_combination α ^ (n + 2 * ℓ) * (2 : ℂ)⁻¹ ^ (n + 2 * ℓ) *
      choose_mul_choose_eq_trinomial hℓ_bound
  · rfl
/-- Piecewise Hansen--Bessel integral representation of `Complex.discreteBesselJ`. -/
theorem complex_discreteBesselJ_integral_piecewise (n k : ℕ) (α : ℂ) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        (1 - Complex.I * α * Real.sin u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ k then Complex.discreteBesselJ α n k else 0 := by
  simp_rw [show ∀ u : ℝ, 1 - Complex.I * α * (Real.sin u : ℂ) =
      1 + (-Complex.I * α) * (Real.sin u : ℂ) from fun _ ↦ by ring]
  rw [binomial_trig_fourier_sum n k (-Complex.I * α) (fun u ↦ (Real.sin u : ℂ)) (by fun_prop)]
  simp_rw [sin_pow_fourier_integral, mul_ite, mul_zero]; rw [sum_ite_even_sub_reindex]
  split_ifs with hnk
  · rw [Complex.discreteBesselJ_of_le α hnk]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_bound : n + 2 * ℓ ≤ k := by rw [Finset.mem_range] at hℓ; omega
    rw [show (n + 2 * ℓ - n) / 2 = ℓ by omega, show (n + 2 * ℓ + n) / 2 = n + ℓ by omega,
      show 2 * ℓ + n = n + 2 * ℓ by omega]
    have hsign : (-Complex.I * α) ^ (n + 2 * ℓ) *
          ((-1 : ℂ) ^ (n + ℓ) / (2 * Complex.I) ^ (n + 2 * ℓ)) =
        (-1 : ℂ) ^ ℓ * (α / 2) ^ (n + 2 * ℓ) := by
      rw [show (-Complex.I * α) ^ (n + 2 * ℓ) *
          ((-1 : ℂ) ^ (n + ℓ) / (2 * Complex.I) ^ (n + 2 * ℓ)) =
        ((-Complex.I * α) ^ (n + 2 * ℓ) / (2 * Complex.I) ^ (n + 2 * ℓ)) *
          (-1 : ℂ) ^ (n + ℓ) by ring, ← div_pow,
        show -Complex.I * α / (2 * Complex.I) = (-1 : ℂ) * (α / 2) by
          field_simp [Complex.I_ne_zero], mul_pow,
        show ((-1 : ℂ) ^ (n + 2 * ℓ) * (α / 2) ^ (n + 2 * ℓ)) * (-1 : ℂ) ^ (n + ℓ) =
          ((-1 : ℂ) ^ (n + 2 * ℓ) * (-1 : ℂ) ^ (n + ℓ)) * (α / 2) ^ (n + 2 * ℓ) by ring,
        ← pow_add, show n + 2 * ℓ + (n + ℓ) = 2 * (n + ℓ) + ℓ by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [show (k.choose (n + 2 * ℓ) : ℂ) * (-Complex.I * α) ^ (n + 2 * ℓ) *
        ((-1 : ℂ) ^ (n + ℓ) / (2 * Complex.I) ^ (n + 2 * ℓ) * ((n + 2 * ℓ).choose ℓ : ℂ)) =
      ((k.choose (n + 2 * ℓ) : ℂ) * ((n + 2 * ℓ).choose ℓ : ℂ)) * ((-Complex.I * α) ^ (n + 2 * ℓ) *
        ((-1 : ℂ) ^ (n + ℓ) / (2 * Complex.I) ^ (n + 2 * ℓ))) by ring,
      choose_mul_choose_eq_trinomial hℓ_bound, hsign]; ring
  · rfl
/-- Piecewise integral representation of the discrete $I$-Bessel function $I_n^\alpha(k)$ over
$[-\pi, \pi]$ for any real parameter $\alpha$. -/
theorem discreteBesselI_integral_piecewise (n k : ℕ) (α : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        (1 + (α : ℂ) * Real.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ k then (Real.discreteBesselI α n k : ℂ) else 0 := by
  rw [complex_discreteBesselI_integral_piecewise, ← Complex.ofReal_discreteBesselI]
/-- Unconditional integral representation of `(Real.discreteBesselI α n k : ℂ)`. -/
theorem discreteBesselI_integral_eq (n k : ℕ) (α : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        (1 + (α : ℂ) * Real.cos u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      (Real.discreteBesselI α n k : ℂ) := by
  rw [discreteBesselI_integral_piecewise]; split_ifs with hnk; · rfl
  rw [Real.discreteBesselI_of_lt α (Nat.lt_of_not_ge hnk), Complex.ofReal_zero]
/-- Piecewise integral representation of the discrete $J$-Bessel function $J_n^\alpha(k)$ over
$[-\pi, \pi]$ for any real parameter $\alpha$. -/
theorem discreteBesselJ_integral_piecewise (n k : ℕ) (α : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        (1 - Complex.I * (α : ℂ) * Real.sin u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      if n ≤ k then (Real.discreteBesselJ α n k : ℂ) else 0 := by
  rw [complex_discreteBesselJ_integral_piecewise, ← Complex.ofReal_discreteBesselJ]
/-- Unconditional integral representation of `(Real.discreteBesselJ α n k : ℂ)`. -/
theorem discreteBesselJ_integral_eq (n k : ℕ) (α : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * (∫ u in (-Real.pi)..Real.pi,
        (1 - Complex.I * (α : ℂ) * Real.sin u) ^ k * Complex.exp (Complex.I * (n : ℂ) * u)) =
      (Real.discreteBesselJ α n k : ℂ) := by
  rw [discreteBesselJ_integral_piecewise]; split_ifs with hnk; · rfl
  rw [Real.discreteBesselJ_of_lt α (Nat.lt_of_not_ge hnk), Complex.ofReal_zero]

end Papers.arxiv_2606_27083
