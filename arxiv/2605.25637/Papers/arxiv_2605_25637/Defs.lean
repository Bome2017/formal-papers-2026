module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.MeasureTheory.Function.Lp.Norm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Definitions, Sobolev Space `H^k_0(0,1)`, and Integration by Parts

This module formalizes the foundational spaces, boundary conditions, boundary value problems,
nonlinear eigenvalue problem, and optimal Sobolev constant for weighted 1D Sobolev inequalities
on `(0, 1)`, using canonical iterated-integral representatives on `[0, 1]` (shown equivalent to
`TauCeti.Wkp0 volume unitIntervalOpen 2 k` in `SobolevEquiv.lean`).

## Main declarations

* `Papers.arxiv_2605_25637.unitIntervalOpen`: the canonical open interval `(0, 1) : Opens ℝ`.
* `Papers.arxiv_2605_25637.dirichletBC`: homogeneous Dirichlet boundary conditions
  `u^{[j]}(0) = u^{[j]}(1) = 0` for `0 ≤ j < k`, using `iteratedDerivWithin j u (Icc 0 1)`.
* `Papers.arxiv_2605_25637.InH1k0`: membership in the one-dimensional Sobolev space
  `H^k_0(0, 1)` (`k ≥ 1`) via iterated interval integrals of `u^{[k]} ∈ L^2(0, 1)` and
  homogeneous Dirichlet conditions at `0` and `1`.
* `Papers.arxiv_2605_25637.IsPolyharmonicBVP`: strong solution predicate for
  `(-1)^k w^{(2k)} = f` on `[0, 1]` with `dirichletBC k w`.
* `Papers.arxiv_2605_25637.IsEigenpair`: nonlinear polyharmonic eigenvalue problem
  `(-1)^k u^{(2k)} = μ ρ sign(u)`, `∫_0^1 |u| ρ = 1`, `dirichletBC k u`.
* `Papers.arxiv_2605_25637.sobolevRayleighQuotient`,
  `Papers.arxiv_2605_25637.invOptimalConstant`, `Papers.arxiv_2605_25637.optimalConstant`:
  Rayleigh quotient and sharp weighted Sobolev constant `Λ(k, ρ)`.
* `Papers.arxiv_2605_25637.integral_iteratedDeriv_mul_polyharmonicBVP`,
  `Papers.arxiv_2605_25637.integral_iteratedDeriv_sq_of_polyharmonicBVP`,
  `Papers.arxiv_2605_25637.integral_iteratedDeriv_sq_of_eigenpair`:
  `k`-fold integration by parts pairing `u ∈ H^k_0(0, 1)` with solutions of
  `(-1)^k w^{(2k)} = f` and `\eqref{mu}`.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - `\eqref{eq:bc}` (`dirichletBC`), `\eqref{sobolev}`, `\eqref{inf}` (`invOptimalConstant`),
    `\eqref{eq:eigenproblem}` (`IsEigenpair`), `\eqref{mu}`
    (`integral_iteratedDeriv_sq_of_eigenpair`), and Section 2 BVP setup (`IsPolyharmonicBVP`).

## Formalization Notes

* Line 122 of `Final_arxiv_valid.tex` contains a minor typographical slip writing `H^k_0(-1,1)`
  while defining functions on `(0,1)` with boundary conditions at `0` and `1`; all definitions
  below use `(0, 1)` and `[0, 1]` consistently with the rest of the paper.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff ENNReal Topology

/-- The canonical open unit interval `(0, 1)` as an element of `Opens ℝ`. -/
def unitIntervalOpen : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Abbreviation for the closed unit interval `[0, 1] ⊆ ℝ`. -/
abbrev unitIcc : Set ℝ := Icc (0 : ℝ) 1

private lemma zero_le_one_real : (0 : ℝ) ≤ 1 := zero_le_one

private lemma zero_mem_uIcc01 : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_real]
  exact left_mem_Icc.mpr zero_le_one_real

private lemma mem_uIcc_of_mem_Icc01 {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : x ∈ uIcc (0 : ℝ) 1 := by
  rw [uIcc_of_le zero_le_one_real]
  exact hx

/-! ### Helper lemmas for `iteratedDerivWithin` on `[0, 1]` -/

/-- On the open interior `(0, 1)`, `iteratedDerivWithin n u (Icc 0 1)` agrees with
`iteratedDeriv n u`. -/
theorem iteratedDerivWithin_Icc_eq_iteratedDeriv {n : ℕ} {u : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDerivWithin n u (Icc (0 : ℝ) 1) x = iteratedDeriv n u x := by
  have h1 : iteratedDerivWithin n u (Icc (0 : ℝ) 1) x =
      iteratedDerivWithin n u ((Icc (0 : ℝ) 1) ∩ Ioo (0 : ℝ) 1) x := by
    simp [iteratedDerivWithin, iteratedFDerivWithin_inter_open isOpen_Ioo hx]
  have hinter : (Icc (0 : ℝ) 1 : Set ℝ) ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
    inter_eq_right.mpr Ioo_subset_Icc_self
  rw [h1, hinter]
  exact iteratedDerivWithin_of_isOpen isOpen_Ioo hx

/-- For `m ≤ n`, `iteratedDerivWithin m (u + v) (Icc 0 1) = iteratedDerivWithin m u (Icc 0 1) +
iteratedDerivWithin m v (Icc 0 1)` on `[0, 1]` whenever `u` and `v` are `C^n` on `[0, 1]`. -/
theorem iteratedDerivWithin_Icc_add {m n : ℕ} (hmn : m ≤ n) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ n u (Icc (0 : ℝ) 1)) (hv : ContDiffOn ℝ n v (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (u + v) (Icc (0 : ℝ) 1) x =
      iteratedDerivWithin m u (Icc (0 : ℝ) 1) x + iteratedDerivWithin m v (Icc (0 : ℝ) 1) x :=
  iteratedDerivWithin_add hx uniqueDiffOn_Icc_zero_one
    ((hu x hx).of_le (by exact_mod_cast hmn)) ((hv x hx).of_le (by exact_mod_cast hmn))

/-- For `m ≤ n`, `iteratedDerivWithin m (u - v) (Icc 0 1) = iteratedDerivWithin m u (Icc 0 1) -
iteratedDerivWithin m v (Icc 0 1)` on `[0, 1]` whenever `u` and `v` are `C^n` on `[0, 1]`. -/
theorem iteratedDerivWithin_Icc_sub {m n : ℕ} (hmn : m ≤ n) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ n u (Icc (0 : ℝ) 1)) (hv : ContDiffOn ℝ n v (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin m (u - v) (Icc (0 : ℝ) 1) x =
      iteratedDerivWithin m u (Icc (0 : ℝ) 1) x - iteratedDerivWithin m v (Icc (0 : ℝ) 1) x :=
  iteratedDerivWithin_sub hx uniqueDiffOn_Icc_zero_one
    ((hu x hx).of_le (by exact_mod_cast hmn)) ((hv x hx).of_le (by exact_mod_cast hmn))

/-! ### Dirichlet boundary conditions and `H^k_0(0,1)` -/

/-- Homogeneous Dirichlet boundary conditions of order `k` on `[0, 1]`:
`u^{(j)}(0) = u^{(j)}(1) = 0` for all `0 ≤ j < k`, using `iteratedDerivWithin j u (Icc 0 1)`. -/
def dirichletBC (k : ℕ) (u : ℝ → ℝ) : Prop :=
  ∀ j < k,
    iteratedDerivWithin j u (Icc (0 : ℝ) 1) 0 = 0 ∧
      iteratedDerivWithin j u (Icc (0 : ℝ) 1) 1 = 0

/-- Definitional characterization of `dirichletBC`. -/
theorem dirichletBC_def (k : ℕ) (u : ℝ → ℝ) :
    dirichletBC k u =
      ∀ j < k,
        iteratedDerivWithin j u (Icc (0 : ℝ) 1) 0 = 0 ∧
          iteratedDerivWithin j u (Icc (0 : ℝ) 1) 1 = 0 := rfl

/-- Characterization of `dirichletBC` as an `Iff`. -/
@[simp, grind =]
theorem dirichletBC_iff {k : ℕ} {u : ℝ → ℝ} :
    dirichletBC k u ↔
      ∀ j < k,
        iteratedDerivWithin j u (Icc (0 : ℝ) 1) 0 = 0 ∧
          iteratedDerivWithin j u (Icc (0 : ℝ) 1) 1 = 0 := Iff.rfl

/-- Every function trivially satisfies homogeneous Dirichlet conditions of order `0`. -/
theorem dirichletBC_zero_order (u : ℝ → ℝ) : dirichletBC 0 u := by simp

/-- The zero function satisfies homogeneous Dirichlet boundary conditions of every order `k`. -/
theorem dirichletBC_zero_fun (k : ℕ) : dirichletBC k 0 := fun j _ => by
  simp [iteratedDerivWithin_const_zero]

/-- Monotonicity of `dirichletBC`: boundary vanishing of order `k` implies order `m ≤ k`. -/
theorem dirichletBC.mono {k m : ℕ} (hmk : m ≤ k) {u : ℝ → ℝ} (hu : dirichletBC k u) :
    dirichletBC m u := fun j hj => hu j (lt_of_lt_of_le hj hmk)

/-- Scalar multiplication preserves homogeneous Dirichlet boundary conditions. -/
theorem dirichletBC.smul {k : ℕ} {u : ℝ → ℝ} (hu : dirichletBC k u) (c : ℝ) :
    dirichletBC k (c • u) := fun j hj => by
  rw [iteratedDerivWithin_const_smul_field c u, iteratedDerivWithin_const_smul_field c u,
    (hu j hj).1, (hu j hj).2, smul_zero]
  exact ⟨rfl, rfl⟩

/-- Negation preserves homogeneous Dirichlet boundary conditions. -/
theorem dirichletBC.neg {k : ℕ} {u : ℝ → ℝ} (hu : dirichletBC k u) :
    dirichletBC k (-u) := fun j hj => by
  rw [iteratedDerivWithin_neg, iteratedDerivWithin_neg, (hu j hj).1, (hu j hj).2, neg_zero]
  exact ⟨rfl, rfl⟩

/-- Addition of `C^{k-1}` functions on `[0, 1]` preserves `dirichletBC k`. -/
theorem dirichletBC.add {k : ℕ} {u v : ℝ → ℝ} (hu : dirichletBC k u) (hv : dirichletBC k v)
    (hu_cd : ContDiffOn ℝ (k - 1 : ℕ) u (Icc (0 : ℝ) 1))
    (hv_cd : ContDiffOn ℝ (k - 1 : ℕ) v (Icc (0 : ℝ) 1)) :
    dirichletBC k (u + v) := fun j hj => by
  have hj1 : j ≤ k - 1 := Nat.le_pred_of_lt hj
  rw [iteratedDerivWithin_Icc_add hj1 hu_cd hv_cd (left_mem_Icc.mpr zero_le_one_real),
    iteratedDerivWithin_Icc_add hj1 hu_cd hv_cd (right_mem_Icc.mpr zero_le_one_real),
    (hu j hj).1, (hv j hj).1, (hu j hj).2, (hv j hj).2, add_zero]
  exact ⟨rfl, rfl⟩

/-- Subtraction of `C^{k-1}` functions on `[0, 1]` preserves `dirichletBC k`. -/
theorem dirichletBC.sub {k : ℕ} {u v : ℝ → ℝ} (hu : dirichletBC k u) (hv : dirichletBC k v)
    (hu_cd : ContDiffOn ℝ (k - 1 : ℕ) u (Icc (0 : ℝ) 1))
    (hv_cd : ContDiffOn ℝ (k - 1 : ℕ) v (Icc (0 : ℝ) 1)) :
    dirichletBC k (u - v) := fun j hj => by
  have hj1 : j ≤ k - 1 := Nat.le_pred_of_lt hj
  rw [iteratedDerivWithin_Icc_sub hj1 hu_cd hv_cd (left_mem_Icc.mpr zero_le_one_real),
    iteratedDerivWithin_Icc_sub hj1 hu_cd hv_cd (right_mem_Icc.mpr zero_le_one_real),
    (hu j hj).1, (hv j hj).1, (hu j hj).2, (hv j hj).2, sub_zero]
  exact ⟨rfl, rfl⟩

/-- Membership in the one-dimensional Sobolev space `H^k_0(0, 1)` (`k ≥ 1`):
`u^{(k)} ∈ L^2(0, 1)`, every lower derivative `u^{(j)}` (`j < k`) is given on `[0, 1]` by the
interval integral `u^{(j)}(x) = ∫_0^x u^{(j+1)}(t) dt`, and `u^{(j)}(1) = 0` for `j < k`.
All derivatives are `iteratedDerivWithin _ u (Icc 0 1)` so one-sided boundary values and
piecewise/interior formulas match cleanly. -/
structure InH1k0 (k : ℕ) (u : ℝ → ℝ) : Prop where
  /-- Positivity of the Sobolev order `k ≥ 1`. -/
  hk : 1 ≤ k
  /-- Square-integrability of the top derivative `u^{(k)}` on `(0, 1)`. -/
  memLp_top : MemLp (iteratedDerivWithin k u (Icc (0 : ℝ) 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1))
  /-- Fundamental theorem of calculus representation for all derivatives of order `j < k`. -/
  integral_iteratedDeriv : ∀ j < k, ∀ x ∈ Icc (0 : ℝ) 1,
    iteratedDerivWithin j u (Icc (0 : ℝ) 1) x =
      ∫ t in (0 : ℝ)..x, iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) t
  /-- Right-endpoint homogeneous Dirichlet boundary conditions at `x = 1` for `j < k`. -/
  right_zero : ∀ j < k, iteratedDerivWithin j u (Icc (0 : ℝ) 1) 1 = 0

/-- Left-endpoint vanishing `u^{(j)}(0) = 0` for every `j < k` and `u ∈ H^k_0(0, 1)`. -/
theorem InH1k0.left_zero {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) {j : ℕ} (hj : j < k) :
    iteratedDerivWithin j u (Icc (0 : ℝ) 1) 0 = 0 := by
  rw [hu.integral_iteratedDeriv j hj 0 (left_mem_Icc.mpr zero_le_one_real),
    intervalIntegral.integral_same]

/-- Every `u ∈ H^k_0(0, 1)` satisfies homogeneous Dirichlet boundary conditions of order `k`. -/
theorem InH1k0.dirichletBC {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) : dirichletBC k u :=
  fun j hj => ⟨hu.left_zero hj, hu.right_zero j hj⟩

/-- The zero function belongs to `H^k_0(0, 1)` for every `k ≥ 1`. -/
theorem InH1k0.zero {k : ℕ} (hk : 1 ≤ k) : InH1k0 k 0 where
  hk := hk
  memLp_top := by
    have h0 : iteratedDerivWithin k (0 : ℝ → ℝ) (Icc (0 : ℝ) 1) = 0 := by
      ext x
      exact iteratedDerivWithin_const_zero
    rw [h0]
    exact MemLp.zero
  integral_iteratedDeriv j _ x _ := by
    simp [iteratedDerivWithin_const_zero]
  right_zero j _ := iteratedDerivWithin_const_zero

/-- `H^k_0(0, 1)` is closed under scalar multiplication. -/
theorem InH1k0.smul {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) (c : ℝ) : InH1k0 k (c • u) where
  hk := hu.hk
  memLp_top := by
    have hsmul : iteratedDerivWithin k (c • u) (Icc (0 : ℝ) 1) =
        c • iteratedDerivWithin k u (Icc (0 : ℝ) 1) := by
      ext x
      exact iteratedDerivWithin_const_smul_field c u
    rw [hsmul]
    exact hu.memLp_top.const_smul c
  integral_iteratedDeriv j hj x hx := by
    have h1 : iteratedDerivWithin j (c • u) (Icc (0 : ℝ) 1) x =
        c * iteratedDerivWithin j u (Icc (0 : ℝ) 1) x := by
      simp [smul_eq_mul]
    have h2 : (∫ t in (0 : ℝ)..x, iteratedDerivWithin (j + 1) (c • u) (Icc (0 : ℝ) 1) t) =
        c * ∫ t in (0 : ℝ)..x, iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) t := by
      have heq : (fun t => iteratedDerivWithin (j + 1) (c • u) (Icc (0 : ℝ) 1) t) =
          fun t => c * iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) t := by
        ext t
        simp [smul_eq_mul]
      rw [heq, intervalIntegral.integral_const_mul]
    rw [h1, h2, hu.integral_iteratedDeriv j hj x hx]
  right_zero j hj := by
    rw [iteratedDerivWithin_const_smul_field c u, hu.right_zero j hj, smul_zero]

/-- `H^k_0(0, 1)` is closed under pointwise negation. -/
theorem InH1k0.neg {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) : InH1k0 k (-u) := by
  have hneg : (-u : ℝ → ℝ) = (-1 : ℝ) • u := by
    ext x
    simp
  rw [hneg]
  exact hu.smul (-1)

/-- For `u ∈ H^k_0(0, 1)`, `u^{(k)}` is integrable on `[0, 1]`. -/
theorem InH1k0.intervalIntegrable_top {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) :
    IntervalIntegrable (iteratedDerivWithin k u (Icc (0 : ℝ) 1)) volume 0 1 := by
  have h1 : MemLp (iteratedDerivWithin k u (Icc (0 : ℝ) 1)) 1
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hu.memLp_top.mono_exponent one_le_two
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_real]
  exact memLp_one_iff_integrable.mp h1

/-- For `u ∈ H^k_0(0, 1)`, `(u^{(k)})^2` is integrable on `[0, 1]`. -/
theorem InH1k0.intervalIntegrable_top_sq {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) :
    IntervalIntegrable (fun x => (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_real]
  have h := (memLp_two_iff_integrable_sq_norm hu.memLp_top.aestronglyMeasurable).mp hu.memLp_top
  change Integrable (fun x => (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2)
    (volume.restrict (Ioo (0 : ℝ) 1))
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- For `u ∈ H^k_0(0, 1)`, every derivative `u^{(j)}` (`j < k`) is continuous on `[0, 1]` and
interval integrable on `[0, 1]`. -/
theorem InH1k0.continuousOn_and_intervalIntegrable {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u)
    {j : ℕ} (hj : j < k) :
    ContinuousOn (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) ∧
      IntervalIntegrable (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) volume 0 1 := by
  induction hd : (k - j) generalizing j with
  | zero => omega
  | succ d ih =>
    have h_int_next :
        IntervalIntegrable (iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1)) volume 0 1 := by
      by_cases hjk : j + 1 = k
      · rw [hjk]
        exact hu.intervalIntegrable_top
      · have hj1 : j + 1 < k := by omega
        exact (ih hj1 (by omega)).2
    have hcont_prim :
        ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) t)
          (Icc (0 : ℝ) 1) := by
      simpa only [uIcc_of_le zero_le_one_real] using
        intervalIntegral.continuousOn_primitive_interval' h_int_next zero_mem_uIcc01
    have hcont : ContinuousOn (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      hcont_prim.congr fun x hx => hu.integral_iteratedDeriv j hj x hx
    exact ⟨hcont, hcont.intervalIntegrable_of_Icc zero_le_one_real⟩

/-- For `u ∈ H^k_0(0, 1)` and `j < k`, `u^{(j)}` is continuous on `[0, 1]`. -/
theorem InH1k0.continuousOn_iteratedDeriv {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u)
    {j : ℕ} (hj : j < k) :
    ContinuousOn (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
  (hu.continuousOn_and_intervalIntegrable hj).1

/-- For `u ∈ H^k_0(0, 1)` and `j ≤ k`, `u^{(j)}` is interval integrable on `[0, 1]`. -/
theorem InH1k0.intervalIntegrable_iteratedDeriv {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u)
    {j : ℕ} (hj : j ≤ k) :
    IntervalIntegrable (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) volume 0 1 := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact hu.intervalIntegrable_top
  · exact (hu.continuousOn_and_intervalIntegrable hlt).2

/-- For `u ∈ H^k_0(0, 1)` and `j ≤ k`, `u^{(j)}` is in `L^2(0, 1)`. -/
theorem InH1k0.memLp_iteratedDeriv {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u)
    {j : ℕ} (hj : j ≤ k) :
    MemLp (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact hu.memLp_top
  · have hcont := hu.continuousOn_iteratedDeriv hlt
    exact (memLp_two_iff_integrable_sq
      ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).2
      ((hcont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)

/-- For `u ∈ H^k_0(0, 1)` and `j < k`, `u^{(j)}` is absolutely continuous on `[0, 1]`. -/
theorem InH1k0.absolutelyContinuousOnInterval_iteratedDeriv {k : ℕ} {u : ℝ → ℝ}
    (hu : InH1k0 k u) {j : ℕ} (hj : j < k) :
    AbsolutelyContinuousOnInterval (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) 0 1 := by
  have h_int := hu.intervalIntegrable_iteratedDeriv (Nat.succ_le_of_lt hj)
  have h_ac := h_int.absolutelyContinuousOnInterval_intervalIntegral zero_mem_uIcc01
  refine h_ac.congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one_real] at hx
  exact (hu.integral_iteratedDeriv j hj x hx).symm

/-- For `u ∈ H^k_0(0, 1)` and `j < k`, `u^{(j)}` has derivative `u^{(j+1)}` a.e. on `(0, 1]`. -/
theorem InH1k0.ae_hasDerivAt_iteratedDeriv {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u)
    {j : ℕ} (hj : j < k) :
    ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (iteratedDerivWithin j u (Icc (0 : ℝ) 1))
        (iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) x) x := by
  have h_int := hu.intervalIntegrable_iteratedDeriv (Nat.succ_le_of_lt hj)
  filter_upwards [h_int.ae_hasDerivAt_integral, volume.ae_ne 1] with x hx hx1 hmem
  have hmem' : x ∈ uIcc (0 : ℝ) 1 := uIoc_subset_uIcc hmem
  rw [uIoc_of_le zero_le_one_real] at hmem
  have hx_nhds :
      (fun t => ∫ s in (0 : ℝ)..t, iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) s) =ᶠ[𝓝 x]
        iteratedDerivWithin j u (Icc (0 : ℝ) 1) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hmem.1 (lt_of_le_of_ne hmem.2 hx1))
      fun t ht => (hu.integral_iteratedDeriv j hj t (Ioo_subset_Icc_self ht)).symm
  exact (hx hmem' 0 zero_mem_uIcc01).congr_of_eventuallyEq hx_nhds.symm

/-- For `u ∈ H^k_0(0, 1)`, `u` is `C^{k-1}` on `[0, 1]` and `u^{(j)}` agrees on `(0, 1)`
with `iteratedDeriv j u`. -/
theorem InH1k0.contDiffOn_pred {k : ℕ} {u : ℝ → ℝ} (hu : InH1k0 k u) :
    ContDiffOn ℝ (k - 1 : ℕ) u (Icc (0 : ℝ) 1) := by
  have hk1 : 1 ≤ k := hu.hk
  have hgen : ∀ m : ℕ, m ≤ k - 1 → ContDiffOn ℝ m u (Icc (0 : ℝ) 1) := by
    intro m hm
    induction m with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact hu.continuousOn_iteratedDeriv hk1
    | succ r ih =>
      have hr : r ≤ k - 1 := by omega
      have h_ih := ih hr
      rw [contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin uniqueDiffOn_Icc_zero_one]
      refine ⟨h_ih, ?_⟩
      rw [contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one]
      have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
          HasDerivWithinAt (iteratedDerivWithin r u (Icc (0 : ℝ) 1))
            (iteratedDerivWithin (r + 1) u (Icc (0 : ℝ) 1) x) (Icc (0 : ℝ) 1) x := by
        intro x hx
        have h_int := hu.intervalIntegrable_iteratedDeriv (by omega : r + 1 ≤ k)
        have hcont : ContinuousOn (iteratedDerivWithin (r + 1) u (Icc (0 : ℝ) 1))
            (Icc (0 : ℝ) 1) := hu.continuousOn_iteratedDeriv (by omega : r + 1 < k)
        have hmeas : StronglyMeasurableAtFilter (iteratedDerivWithin (r + 1) u (Icc (0 : ℝ) 1))
            (𝓝[Icc (0 : ℝ) 1] x) volume :=
          ⟨Icc (0 : ℝ) 1, self_mem_nhdsWithin, hcont.aestronglyMeasurable measurableSet_Icc⟩
        have hd_prim : HasDerivWithinAt
            (fun y => ∫ t in (0 : ℝ)..y, iteratedDerivWithin (r + 1) u (Icc (0 : ℝ) 1) t)
            (iteratedDerivWithin (r + 1) u (Icc (0 : ℝ) 1) x) (Icc (0 : ℝ) 1) x := by
          have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
          exact intervalIntegral.integral_hasDerivWithinAt_right
            (h_int.mono_set (uIcc_subset_uIcc zero_mem_uIcc01 (mem_uIcc_of_mem_Icc01 hx)))
            hmeas (hcont x hx)
        refine hd_prim.congr (fun y hy => hu.integral_iteratedDeriv r (by omega) y hy)
          (hu.integral_iteratedDeriv r (by omega) x hx)
      refine ⟨fun x hx => (hderiv x hx).differentiableWithinAt, ?_⟩
      have heq_deriv : EqOn (derivWithin (iteratedDerivWithin r u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1))
          (iteratedDerivWithin (r + 1) u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := fun x hx =>
        (hderiv x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
      exact (hu.continuousOn_iteratedDeriv (by omega : r + 1 < k)).congr heq_deriv
  exact hgen (k - 1) le_rfl

/-- Bridge from classical `ContDiffOn ℝ k` functions on `[0, 1]` satisfying homogeneous Dirichlet
boundary conditions `dirichletBC k u` to `InH1k0 k u`. -/
theorem inH1k0_of_contDiffOn {k : ℕ} (hk : 1 ≤ k) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ k u (Icc (0 : ℝ) 1)) (hbc : dirichletBC k u) :
    InH1k0 k u where
  hk := hk
  memLp_top := by
    have hcont : ContinuousOn (iteratedDerivWithin k u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      hu.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one
    exact (memLp_two_iff_integrable_sq
      ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).2
      ((hcont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  integral_iteratedDeriv j hj x hx := by
    have hcd1 : ContDiffOn ℝ 1 (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
      have hsub := hu.of_le (show ((j + 1 : ℕ) : ℕ∞ω) ≤ k by exact_mod_cast hj)
      exact (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        uniqueDiffOn_Icc_zero_one).mp hsub |>.2
    by_cases hx0 : x = 0
    · subst hx0
      simp [(hbc j hj).1]
    · have hpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hftc := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc
        (hcd1.mono (Icc_subset_Icc_right hx.2)) hx.1
      have heq : EqOn (derivWithin (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) x))
          (iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) x) := by
        intro t ht
        rw [iteratedDerivWithin_succ]
        have hd := (hcd1.differentiableOn one_ne_zero t (Icc_subset_Icc_right hx.2 ht))
        exact derivWithin_subset (Icc_subset_Icc_right hx.2) (uniqueDiffOn_Icc hpos t ht) hd
      have h_int_congr :
          ∫ t in (0 : ℝ)..x,
              derivWithin (iteratedDerivWithin j u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) x) t =
            ∫ t in (0 : ℝ)..x, iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) t :=
        intervalIntegral.integral_congr fun t ht => heq (uIcc_of_le hx.1 ▸ ht)
      rw [← h_int_congr, hftc, (hbc j hj).1, sub_zero]
  right_zero j hj := (hbc j hj).2

private lemma iteratedDerivWithin_Icc_add_pred {k : ℕ} {u v : ℝ → ℝ}
    (hu : InH1k0 k u) (hv : InH1k0 k v) {j : ℕ} (hj : j < k) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin j (u + v) (Icc (0 : ℝ) 1) x =
      iteratedDerivWithin j u (Icc (0 : ℝ) 1) x + iteratedDerivWithin j v (Icc (0 : ℝ) 1) x :=
  iteratedDerivWithin_Icc_add (Nat.le_pred_of_lt hj) hu.contDiffOn_pred hv.contDiffOn_pred hx

private lemma iteratedDerivWithin_Icc_add_top_ae {k : ℕ} {u v : ℝ → ℝ}
    (hu : InH1k0 k u) (hv : InH1k0 k v) :
    iteratedDerivWithin k (u + v) (Icc (0 : ℝ) 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x => iteratedDerivWithin k u (Icc (0 : ℝ) 1) x +
        iteratedDerivWithin k v (Icc (0 : ℝ) 1) x := by
  have hk1 : 1 ≤ k := hu.hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
  have hua := hu.ae_hasDerivAt_iteratedDeriv (j := m) (Nat.lt_succ_self m)
  have hva := hv.ae_hasDerivAt_iteratedDeriv (j := m) (Nat.lt_succ_self m)
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [hua, hva] with x hxu hxv hx
  have hx_uoc : x ∈ uIoc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one_real]
    exact ⟨hx.1, hx.2.le⟩
  have hdu := hxu hx_uoc
  have hdv := hxv hx_uoc
  have h_eqOn : EqOn (iteratedDerivWithin m (u + v) (Icc (0 : ℝ) 1))
      (fun y => iteratedDerivWithin m u (Icc (0 : ℝ) 1) y +
        iteratedDerivWithin m v (Icc (0 : ℝ) 1) y) (Ioo (0 : ℝ) 1) :=
    fun y hy => iteratedDerivWithin_Icc_add_pred hu hv (Nat.lt_succ_self m) (Ioo_subset_Icc_self hy)
  have h_nhds : iteratedDerivWithin m (u + v) (Icc (0 : ℝ) 1) =ᶠ[𝓝 x]
      fun y => iteratedDerivWithin m u (Icc (0 : ℝ) 1) y +
        iteratedDerivWithin m v (Icc (0 : ℝ) 1) y :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) h_eqOn
  have hd_add : HasDerivAt (iteratedDerivWithin m (u + v) (Icc (0 : ℝ) 1))
      (iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) x +
        iteratedDerivWithin (m + 1) v (Icc (0 : ℝ) 1) x) x :=
    (hdu.add hdv).congr_of_eventuallyEq h_nhds
  rw [show m.succ = m + 1 from rfl, iteratedDerivWithin_succ]
  have hd_w : HasDerivWithinAt (iteratedDerivWithin m (u + v) (Icc (0 : ℝ) 1))
      (iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) x +
        iteratedDerivWithin (m + 1) v (Icc (0 : ℝ) 1) x) (Icc (0 : ℝ) 1) x :=
    hd_add.hasDerivWithinAt
  exact hd_w.derivWithin (uniqueDiffOn_Icc_zero_one x (Ioo_subset_Icc_self hx))

/-- `H^k_0(0, 1)` is closed under addition. -/
theorem InH1k0.add {k : ℕ} {u v : ℝ → ℝ} (hu : InH1k0 k u) (hv : InH1k0 k v) :
    InH1k0 k (u + v) where
  hk := hu.hk
  memLp_top := (hu.memLp_top.add hv.memLp_top).ae_eq (iteratedDerivWithin_Icc_add_top_ae hu hv).symm
  integral_iteratedDeriv j hj x hx := by
    rw [iteratedDerivWithin_Icc_add_pred hu hv hj hx]
    have h_int_u := hu.intervalIntegrable_iteratedDeriv (Nat.succ_le_of_lt hj)
    have h_int_v := hv.intervalIntegrable_iteratedDeriv (Nat.succ_le_of_lt hj)
    have h_int_ux := h_int_u.mono_set (uIcc_subset_uIcc zero_mem_uIcc01 (mem_uIcc_of_mem_Icc01 hx))
    have h_int_vx := h_int_v.mono_set (uIcc_subset_uIcc zero_mem_uIcc01 (mem_uIcc_of_mem_Icc01 hx))
    have hae_next :
        ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) x →
          iteratedDerivWithin (j + 1) (u + v) (Icc (0 : ℝ) 1) t =
            iteratedDerivWithin (j + 1) u (Icc (0 : ℝ) 1) t +
              iteratedDerivWithin (j + 1) v (Icc (0 : ℝ) 1) t := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hjk | hjk
      · change j + 1 = k at hjk
        have htop :=
          (ae_restrict_iff' measurableSet_Ioo).mp (iteratedDerivWithin_Icc_add_top_ae hu hv)
        filter_upwards [htop, volume.ae_ne 0, volume.ae_ne 1] with t ht ht0 ht1 hmem
        rw [uIoc_of_le hx.1] at hmem
        have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne (le_of_lt hmem.1) ht0.symm, lt_of_le_of_ne (hmem.2.trans hx.2) ht1⟩
        rw [hjk]
        exact ht ht_oo
      · refine Filter.Eventually.of_forall fun t hmem => ?_
        rw [uIoc_of_le hx.1] at hmem
        have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hmem.1.le, hmem.2.trans hx.2⟩
        exact iteratedDerivWithin_Icc_add_pred hu hv hjk htI
    have hint_eq := intervalIntegral.integral_congr_ae hae_next
    rw [hint_eq, intervalIntegral.integral_add h_int_ux h_int_vx,
      hu.integral_iteratedDeriv j hj x hx, hv.integral_iteratedDeriv j hj x hx]
  right_zero j hj := by
    rw [iteratedDerivWithin_Icc_add_pred hu hv hj (right_mem_Icc.mpr zero_le_one_real),
      hu.right_zero j hj, hv.right_zero j hj, add_zero]

/-- `H^k_0(0, 1)` is closed under subtraction. -/
theorem InH1k0.sub {k : ℕ} {u v : ℝ → ℝ} (hu : InH1k0 k u) (hv : InH1k0 k v) :
    InH1k0 k (u - v) := by
  have hsub : u - v = u + (-v) := sub_eq_add_neg u v
  rw [hsub]
  exact hu.add hv.neg

/-! ### Polyharmonic boundary value problem and nonlinear eigenvalue problem -/

/-- Strong solution predicate for the polyharmonic boundary value problem on `[0, 1]`:
`(-1)^k w^{(2k)}(x) = f(x)` a.e. on `(0, 1)` with `dirichletBC k w`, where `w` is `C^{2k-1}` on
`[0, 1]`, `w^{(2k-1)}` is absolutely continuous on `[0, 1]` with `a.e.` derivative `w^{(2k)}`,
and `f ∈ L^1(0, 1)`. All derivatives are `iteratedDerivWithin _ w (Icc 0 1)`. -/
structure IsPolyharmonicBVP (k : ℕ) (w f : ℝ → ℝ) : Prop where
  /-- Positivity of the half-order `k ≥ 1`. -/
  hk : 1 ≤ k
  /-- Integrability of the right-hand side `f` on `[0, 1]`. -/
  f_int : IntervalIntegrable f volume 0 1
  /-- `C^{2k - 1}` regularity of `w` on `[0, 1]`. -/
  contDiff : ContDiffOn ℝ (2 * k - 1 : ℕ) w (Icc (0 : ℝ) 1)
  /-- Absolute continuity of the `(2k - 1)`-st derivative on `[0, 1]`. -/
  ac_top : AbsolutelyContinuousOnInterval
    (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1)) 0 1
  /-- Almost everywhere differentiability of `w^{(2k - 1)}` with derivative `w^{(2k)}`. -/
  ae_deriv_top : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
    HasDerivAt (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1))
      (iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x) x
  /-- Homogeneous Dirichlet boundary conditions of order `k` at `0` and `1`. -/
  bc : dirichletBC k w
  /-- Almost everywhere satisfaction of `(-1)^k w^{(2k)} = f` on `(0, 1)`. -/
  ode : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 →
    (-1 : ℝ) ^ k * iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x = f x

/-- Smooth `C^{2k}` solutions on `[0, 1]` satisfying `(-1)^k w^{(2k)} = f` everywhere on `(0, 1)`
and `dirichletBC k w` satisfy `IsPolyharmonicBVP k w f`. -/
theorem isPolyharmonicBVP_of_contDiffOn {k : ℕ} (hk : 1 ≤ k) {w f : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume 0 1)
    (hw : ContDiffOn ℝ (2 * k : ℕ) w (Icc (0 : ℝ) 1))
    (hbc : dirichletBC k w)
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, (-1 : ℝ) ^ k * iteratedDeriv (2 * k) w x = f x) :
    IsPolyharmonicBVP k w f where
  hk := hk
  f_int := hf_int
  contDiff := hw.of_le (by exact_mod_cast Nat.sub_le (2 * k) 1)
  ac_top := by
    have hcd1 : ContDiffOn ℝ 1
        (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
      have hsub : ((2 * k - 1 + 1 : ℕ) : ℕ∞ω) ≤ 2 * k := by
        norm_cast
        omega
      exact (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        uniqueDiffOn_Icc_zero_one).mp (hw.of_le hsub) |>.2
    have hcd1' :
        ContDiffOn ℝ 1 (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one_real]
      exact hcd1
    exact hcd1'.absolutelyContinuousOnInterval
  ae_deriv_top := by
    have hcd1 : ContDiffOn ℝ 1
        (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
      have hsub : ((2 * k - 1 + 1 : ℕ) : ℕ∞ω) ≤ 2 * k := by
        norm_cast
        omega
      exact (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        uniqueDiffOn_Icc_zero_one).mp (hw.of_le hsub) |>.2
    filter_upwards [volume.ae_ne 0, volume.ae_ne 1] with x hx0 hx1 hxmem
    rw [uIoc_of_le zero_le_one_real] at hxmem
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hx1⟩
    have hd_within : HasDerivWithinAt (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1))
        (derivWithin (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x)
        (Icc (0 : ℝ) 1) x :=
      (hcd1.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx_oo)).hasDerivWithinAt
    have hd : HasDerivAt (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1))
        (derivWithin (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x) x :=
      hd_within.hasDerivAt (Icc_mem_nhds hx_oo.1 hx_oo.2)
    have hsucc : derivWithin (iteratedDerivWithin (2 * k - 1) w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x =
        iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x := by
      rw [← iteratedDerivWithin_succ]
      congr 1
      omega
    rwa [hsucc] at hd
  bc := hbc
  ode := by
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hx]
    exact hode x hx

/-- Every strong solution of `IsPolyharmonicBVP k w f` belongs to `InH1k0 k w`. -/
theorem IsPolyharmonicBVP.inH1k0 {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f) :
    InH1k0 k w :=
  inH1k0_of_contDiffOn hw.hk
    (hw.contDiff.of_le (by exact_mod_cast (by omega : k ≤ 2 * k - 1))) hw.bc

/-- Any `IsPolyharmonicBVP k w f` has `w^{(j)}` continuous on `[0, 1]` for all `j ≤ 2k - 1`. -/
theorem IsPolyharmonicBVP.continuousOn_iteratedDeriv {k : ℕ} {w f : ℝ → ℝ}
    (hw : IsPolyharmonicBVP k w f) {j : ℕ} (hj : j ≤ 2 * k - 1) :
    ContinuousOn (iteratedDerivWithin j w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
  hw.contDiff.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) uniqueDiffOn_Icc_zero_one

/-- For `j < 2k - 1`, `w^{(j)}` is `C¹` on `[0, 1]` and its derivative within `[0, 1]` is
`w^{(j+1)}`. -/
theorem IsPolyharmonicBVP.hasDerivAt_iteratedDeriv_Ioo {k : ℕ} {w f : ℝ → ℝ}
    (hw : IsPolyharmonicBVP k w f) {j : ℕ} (hj : j < 2 * k - 1) :
    ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (iteratedDerivWithin j w (Icc (0 : ℝ) 1))
      (iteratedDerivWithin (j + 1) w (Icc (0 : ℝ) 1) x) x := by
  intro x hx
  have hcd1 : ContDiffOn ℝ 1 (iteratedDerivWithin j w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
    have hsub : ((j + 1 : ℕ) : ℕ∞ω) ≤ (2 * k - 1 : ℕ) := by norm_cast
    exact (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
      uniqueDiffOn_Icc_zero_one).mp (hw.contDiff.of_le hsub) |>.2
  have hd_within : HasDerivWithinAt (iteratedDerivWithin j w (Icc (0 : ℝ) 1))
      (iteratedDerivWithin (j + 1) w (Icc (0 : ℝ) 1) x) (Icc (0 : ℝ) 1) x := by
    rw [iteratedDerivWithin_succ]
    exact (hcd1.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
  exact hd_within.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

/-- For `j ≤ 2k - 1`, `w^{(j)}` is absolutely continuous on `[0, 1]`. -/
theorem IsPolyharmonicBVP.absolutelyContinuousOnInterval_iteratedDeriv {k : ℕ} {w f : ℝ → ℝ}
    (hw : IsPolyharmonicBVP k w f) {j : ℕ} (hj : j ≤ 2 * k - 1) :
    AbsolutelyContinuousOnInterval (iteratedDerivWithin j w (Icc (0 : ℝ) 1)) 0 1 := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact hw.ac_top
  · have hcd1 : ContDiffOn ℝ 1 (iteratedDerivWithin j w (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
      have hsub : ((j + 1 : ℕ) : ℕ∞ω) ≤ (2 * k - 1 : ℕ) := by norm_cast
      exact (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin
        uniqueDiffOn_Icc_zero_one).mp (hw.contDiff.of_le hsub) |>.2
    have hcd1' : ContDiffOn ℝ 1 (iteratedDerivWithin j w (Icc (0 : ℝ) 1)) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one_real]
      exact hcd1
    exact hcd1'.absolutelyContinuousOnInterval

/-- For `j ≤ 2k - 1`, `w^{(j)}` has `a.e.` derivative `w^{(j+1)}` on `(0, 1]`. -/
theorem IsPolyharmonicBVP.ae_hasDerivAt_iteratedDeriv {k : ℕ} {w f : ℝ → ℝ}
    (hw : IsPolyharmonicBVP k w f) {j : ℕ} (hj : j ≤ 2 * k - 1) :
    ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      HasDerivAt (iteratedDerivWithin j w (Icc (0 : ℝ) 1))
        (iteratedDerivWithin (j + 1) w (Icc (0 : ℝ) 1) x) x := by
  rcases eq_or_lt_of_le hj with hEq | hlt
  · have hk1 : 1 ≤ k := hw.hk
    have h2k : 2 * k - 1 + 1 = 2 * k := by omega
    rw [hEq]
    simpa only [h2k] using hw.ae_deriv_top
  · filter_upwards [volume.ae_ne 1] with x hx1 hmem
    rw [uIoc_of_le zero_le_one_real] at hmem
    exact hw.hasDerivAt_iteratedDeriv_Ioo hlt x ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩

/-- Nonlinear polyharmonic eigenvalue problem for `(u, μ)` with weight `ρ`:
`(-1)^k u^{(2k)} = μ ρ sign(u)` a.e. on `(0, 1)`, `∫_0^1 |u| ρ = 1`, and `dirichletBC k u`. -/
structure IsEigenpair (k : ℕ) (ρ u : ℝ → ℝ) (μ : ℝ) : Prop where
  /-- Strong polyharmonic boundary value solution with right-hand side `μ * ρ * Real.sign u`. -/
  bvp : IsPolyharmonicBVP k u (fun x => μ * ρ x * Real.sign (u x))
  /-- Weighted `L^1` normalization `∫_0^1 |u(x)| ρ(x) dx = 1`. -/
  norm_eq_one : ∫ x in (0 : ℝ)..1, |u x| * ρ x = 1

/-- The weighted Sobolev Rayleigh quotient `(∫_0^1 (u^{(k)})^2)^{1/2} / ∫_0^1 |u| ρ`. -/
noncomputable def sobolevRayleighQuotient (k : ℕ) (ρ u : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) /
    ∫ x in (0 : ℝ)..1, |u x| * ρ x

/-- Definitional expansion of `sobolevRayleighQuotient`. -/
theorem sobolevRayleighQuotient_def (k : ℕ) (ρ u : ℝ → ℝ) :
    sobolevRayleighQuotient k ρ u =
      Real.sqrt (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2) /
        ∫ x in (0 : ℝ)..1, |u x| * ρ x := rfl

/-- The reciprocal optimal weighted Sobolev constant `1 / Λ(k, ρ)`, defined as the infimum of
`sobolevRayleighQuotient k ρ u` over all `u ∈ H^k_0(0, 1)` with `∫_0^1 |u(x)| ρ(x) dx ≠ 0`. -/
noncomputable def invOptimalConstant (k : ℕ) (ρ : ℝ → ℝ) : ℝ :=
  sInf (sobolevRayleighQuotient k ρ ''
    {u : ℝ → ℝ | InH1k0 k u ∧ ∫ x in (0 : ℝ)..1, |u x| * ρ x ≠ 0})

/-- Definitional expansion of `invOptimalConstant`. -/
theorem invOptimalConstant_def (k : ℕ) (ρ : ℝ → ℝ) :
    invOptimalConstant k ρ =
      sInf (sobolevRayleighQuotient k ρ ''
        {u : ℝ → ℝ | InH1k0 k u ∧ ∫ x in (0 : ℝ)..1, |u x| * ρ x ≠ 0}) := rfl

/-- The optimal weighted Sobolev constant `Λ(k, ρ) = (1 / Λ(k, ρ))⁻¹`. -/
noncomputable def optimalConstant (k : ℕ) (ρ : ℝ → ℝ) : ℝ :=
  (invOptimalConstant k ρ)⁻¹

/-- Definitional expansion of `optimalConstant`. -/
theorem optimalConstant_def (k : ℕ) (ρ : ℝ → ℝ) :
    optimalConstant k ρ = (invOptimalConstant k ρ)⁻¹ := rfl

/-! ### Integration by parts and eigenpair energy identity -/

/-- Partial `m`-step integration by parts (`0 ≤ m ≤ k`) pairing `u ∈ H^k_0(0, 1)` with
`w` satisfying `IsPolyharmonicBVP k w f`:
`∫_0^1 u^{(k)} w^{(k)} = (-1)^m ∫_0^1 u^{(k - m)} w^{(k + m)}`. -/
theorem integral_iteratedDeriv_mul_step {k m : ℕ} (hmk : m ≤ k) {u w f : ℝ → ℝ}
    (hu : InH1k0 k u) (hw : IsPolyharmonicBVP k w f) :
    ∫ x in (0 : ℝ)..1,
        iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
          iteratedDerivWithin k w (Icc (0 : ℝ) 1) x =
      (-1 : ℝ) ^ m *
        ∫ x in (0 : ℝ)..1,
          iteratedDerivWithin (k - m) u (Icc (0 : ℝ) 1) x *
            iteratedDerivWithin (k + m) w (Icc (0 : ℝ) 1) x := by
  induction m with
  | zero => simp
  | succ r ih =>
    have hrk : r < k := hmk
    have hk1 : 1 ≤ k := hu.hk
    have hstep := ih (Nat.le_of_succ_le hmk)
    have hkm_lt : k - (r + 1) < k := by omega
    have hkr_le : k + r ≤ 2 * k - 1 := by omega
    have h_ac_u : AbsolutelyContinuousOnInterval
        (iteratedDerivWithin (k - (r + 1)) u (Icc (0 : ℝ) 1)) 0 1 :=
      hu.absolutelyContinuousOnInterval_iteratedDeriv hkm_lt
    have h_ac_w : AbsolutelyContinuousOnInterval
        (iteratedDerivWithin (k + r) w (Icc (0 : ℝ) 1)) 0 1 :=
      hw.absolutelyContinuousOnInterval_iteratedDeriv hkr_le
    have h_du := hu.ae_hasDerivAt_iteratedDeriv hkm_lt
    have h_dw := hw.ae_hasDerivAt_iteratedDeriv hkr_le
    have h_ibp := h_ac_u.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt h_ac_w h_du h_dw
    have hu0 : iteratedDerivWithin (k - (r + 1)) u (Icc (0 : ℝ) 1) 0 = 0 :=
      hu.left_zero hkm_lt
    have hu1 : iteratedDerivWithin (k - (r + 1)) u (Icc (0 : ℝ) 1) 1 = 0 :=
      hu.right_zero (k - (r + 1)) hkm_lt
    rw [hu0, hu1, zero_mul, zero_mul, sub_zero, zero_sub] at h_ibp
    have h_succ_u : k - (r + 1) + 1 = k - r := by omega
    have h_succ_w : k + r + 1 = k + (r + 1) := by omega
    have h_swap :
        ∫ t in (0 : ℝ)..1,
            iteratedDerivWithin (k - r) u (Icc (0 : ℝ) 1) t *
              iteratedDerivWithin (k + r) w (Icc (0 : ℝ) 1) t =
          -∫ t in (0 : ℝ)..1,
            iteratedDerivWithin (k - (r + 1)) u (Icc (0 : ℝ) 1) t *
              iteratedDerivWithin (k + (r + 1)) w (Icc (0 : ℝ) 1) t := by
      rw [← h_succ_u, ← h_succ_w]
      linarith
    rw [hstep, h_swap, pow_succ]
    ring

/-- Full `k`-fold integration by parts for `u ∈ H^k_0(0, 1)` paired with `IsPolyharmonicBVP k w f`:
`∫_0^1 u^{(k)}(x) w^{(k)}(x) dx = ∫_0^1 u(x) f(x) dx`. -/
theorem integral_iteratedDeriv_mul_polyharmonicBVP {k : ℕ} {u w f : ℝ → ℝ}
    (hu : InH1k0 k u) (hw : IsPolyharmonicBVP k w f) :
    ∫ x in (0 : ℝ)..1,
        iteratedDerivWithin k u (Icc (0 : ℝ) 1) x *
          iteratedDerivWithin k w (Icc (0 : ℝ) 1) x =
      ∫ x in (0 : ℝ)..1, u x * f x := by
  have hfull := integral_iteratedDeriv_mul_step (m := k) le_rfl hu hw
  rw [Nat.sub_self, iteratedDerivWithin_zero, show k + k = 2 * k by omega,
    ← intervalIntegral.integral_const_mul] at hfull
  rw [hfull]
  refine intervalIntegral.integral_congr_ae ?_
  have hae := hw.ode
  filter_upwards [hae, volume.ae_ne 1] with x hx hx1 hmem
  rw [uIoc_of_le zero_le_one_real] at hmem
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
  calc
    (-1 : ℝ) ^ k * (u x * iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x)
      = u x * ((-1 : ℝ) ^ k * iteratedDerivWithin (2 * k) w (Icc (0 : ℝ) 1) x) := by ring
    _ = u x * f x := by rw [hx hx_oo]

/-- Energy identity for any `IsPolyharmonicBVP k w f`:
`∫_0^1 (w^{(k)}(x))^2 dx = ∫_0^1 w(x) f(x) dx`. -/
theorem integral_iteratedDeriv_sq_of_polyharmonicBVP {k : ℕ} {w f : ℝ → ℝ}
    (hw : IsPolyharmonicBVP k w f) :
    ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 =
      ∫ x in (0 : ℝ)..1, w x * f x := by
  have h := integral_iteratedDeriv_mul_polyharmonicBVP hw.inH1k0 hw
  simpa only [← sq] using h

/-- Energy identity for any eigenpair `(u, μ)` of `IsEigenpair k ρ u μ`:
`∫_0^1 (u^{(k)}(x))^2 dx = μ`. -/
theorem integral_iteratedDeriv_sq_of_eigenpair {k : ℕ} {ρ u : ℝ → ℝ} {μ : ℝ}
    (heig : IsEigenpair k ρ u μ) :
    ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u (Icc (0 : ℝ) 1) x) ^ 2 = μ := by
  have h := integral_iteratedDeriv_sq_of_polyharmonicBVP heig.bvp
  have h_eq : ∀ x : ℝ, u x * (μ * ρ x * Real.sign (u x)) = μ * (|u x| * ρ x) := fun x => by
    have hs : u x * Real.sign (u x) = |u x| := by
      rcases lt_trichotomy (u x) 0 with hx | hx | hx
      · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
      · simp [hx]
      · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring
    calc
      u x * (μ * ρ x * Real.sign (u x)) = μ * (u x * Real.sign (u x) * ρ x) := by ring
      _ = μ * (|u x| * ρ x) := by rw [hs]
  simp_rw [h_eq, intervalIntegral.integral_const_mul, heig.norm_eq_one, mul_one] at h
  exact h

end Papers.arxiv_2605_25637
