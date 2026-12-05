module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Continuum dynamics from quantised interaction rules", arXiv:2604.06947,
   https://arxiv.org/abs/2604.06947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Fast Quantised Numerical Method (FQNM): Core Definitions

Core definitions and basic algebraic API for the Fast Quantised Numerical Method (FQNM) on
uniform periodic grids (`ZMod N` and `Fin d → ZMod N`), stated on canonical Mathlib/PaperLib
carriers (`ℤ`, `ℝ`, `ZMod N`, `Real.negMulLog`).

## Main declarations

- `Papers.arxiv_2604_06947.IsMonotoneFluxSplitting`,
  `Papers.arxiv_2604_06947.laxFriedrichsPosFlux`,
  `Papers.arxiv_2604_06947.laxFriedrichsNegFlux`,
  `Papers.arxiv_2604_06947.isMonotoneFluxSplitting_laxFriedrichs`.
- `Papers.arxiv_2604_06947.transferPos`, `Papers.arxiv_2604_06947.transferNeg`,
  `Papers.arxiv_2604_06947.countFlux`, `Papers.arxiv_2604_06947.fqnmStep1D`,
  `Papers.arxiv_2604_06947.fqnmTraj1D`, `Papers.arxiv_2604_06947.reconstruct`,
  `Papers.arxiv_2604_06947.quantise`,
  `Papers.arxiv_2604_06947.abs_reconstruct_quantise_sub_le`,
  `Papers.arxiv_2604_06947.meanFieldClosure`,
  `Papers.arxiv_2604_06947.classicalSplitFlux`,
  `Papers.arxiv_2604_06947.classicalSplitOp1D`.
- `Papers.arxiv_2604_06947.discreteMass`, `Papers.arxiv_2604_06947.l1NormInt`,
  `Papers.arxiv_2604_06947.l1DistInt`, `Papers.arxiv_2604_06947.tvInt`,
  `Papers.arxiv_2604_06947.tvReal`, `Papers.arxiv_2604_06947.fqnmStepOps1D`.

## Source correspondence

- `main.tex` (`arXiv:2604.06947`, Section 2):
  - `\label{eq:quantisation}`: `quantise`, `abs_reconstruct_quantise_sub_le`.
  - `\label{eq:flux_splitting}`: `IsMonotoneFluxSplitting`, `laxFriedrichsPosFlux`,
    `laxFriedrichsNegFlux`, `isMonotoneFluxSplitting_laxFriedrichs`.
  - `\label{eq:flux_table}`: `transferPos`, `transferNeg`.
  - `\label{eq:numerical_count_flux_definition}`: `countFlux`.
  - `\label{eq:update_rule}`, `\label{eq:update_rule_conservative_form}`: `fqnmStep1D`,
    `fqnmTraj1D`.
  - `\label{eq:reconstruction_operator}`,
    `\label{eq:classical_operator_definition}`: `reconstruct`,
    `reconstruct_fqnmStep1D_div_dt`, `classicalSplitFlux`,
    `classicalSplitFlux_laxFriedrichs_eq`, `classicalSplitOp1D`.
  - `\label{eq:mean_field_closure}`: `meanFieldClosure`, `meanFieldClosure_sub_nonneg`,
    `sub_meanFieldClosure_lt_one`.
  - `\label{eq:l1_contraction}`: `discreteMass`, `l1NormInt`, `l1DistInt`, `tvInt`, `tvReal`.
  - `\label{eq:complexity}`: `fqnmStepOps1D`, `fqnm_1d_work_count`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Lemma 2.2).
-/

@[expose] public section

namespace Papers.arxiv_2604_06947

open scoped BigOperators

/-! ### 1. Monotone Flux Splittings -/

section FluxSplitting

/-- A monotone flux splitting $f(u) = f^+(u) + f^-(u)$ into a nondecreasing right-going part
$f^+$ and a nonincreasing left-going part $f^-$. -/
def IsMonotoneFluxSplitting (f fPos fNeg : ℝ → ℝ) : Prop :=
  (∀ u : ℝ, fPos u + fNeg u = f u) ∧ Monotone fPos ∧ Antitone fNeg

@[simp, grind =]
theorem isMonotoneFluxSplitting_iff (f fPos fNeg : ℝ → ℝ) :
    IsMonotoneFluxSplitting f fPos fNeg ↔
      (∀ u : ℝ, fPos u + fNeg u = f u) ∧ Monotone fPos ∧ Antitone fNeg :=
  Iff.rfl

/-- Right-going Lax–Friedrichs split flux $f^+(u) = \frac{1}{2}(f(u) + \alpha u)$. -/
noncomputable def laxFriedrichsPosFlux (f : ℝ → ℝ) (α u : ℝ) : ℝ :=
  (f u + α * u) / 2

/-- Left-going Lax–Friedrichs split flux $f^-(u) = \frac{1}{2}(f(u) - \alpha u)$. -/
noncomputable def laxFriedrichsNegFlux (f : ℝ → ℝ) (α u : ℝ) : ℝ :=
  (f u - α * u) / 2

theorem laxFriedrichsPosFlux_def (f : ℝ → ℝ) (α u : ℝ) :
    laxFriedrichsPosFlux f α u = (f u + α * u) / 2 := rfl

theorem laxFriedrichsNegFlux_def (f : ℝ → ℝ) (α u : ℝ) :
    laxFriedrichsNegFlux f α u = (f u - α * u) / 2 := rfl

@[simp, grind =]
theorem laxFriedrichsPosFlux_add_laxFriedrichsNegFlux (f : ℝ → ℝ) (α u : ℝ) :
    laxFriedrichsPosFlux f α u + laxFriedrichsNegFlux f α u = f u := by
  rw [laxFriedrichsPosFlux_def, laxFriedrichsNegFlux_def]; ring

/-- For any $\alpha$-Lipschitz flux $f$ (`|f y - f x| ≤ α * |y - x|`), the Lax–Friedrichs
splitting `(laxFriedrichsPosFlux f α, laxFriedrichsNegFlux f α)` is a monotone flux splitting. -/
theorem isMonotoneFluxSplitting_laxFriedrichs {f : ℝ → ℝ} {α : ℝ}
    (hlip : ∀ x y : ℝ, |f y - f x| ≤ α * |y - x|) :
    IsMonotoneFluxSplitting f (laxFriedrichsPosFlux f α) (laxFriedrichsNegFlux f α) := by
  refine ⟨laxFriedrichsPosFlux_add_laxFriedrichsNegFlux f α, ?_, ?_⟩
  · intro x y hxy
    rw [laxFriedrichsPosFlux_def, laxFriedrichsPosFlux_def]
    have h1 := hlip x y
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_le] at h1
    linarith
  · intro x y hxy
    rw [laxFriedrichsNegFlux_def, laxFriedrichsNegFlux_def]
    have h1 := hlip x y
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_le] at h1
    linarith

/-- If `f` is `α`-Lipschitz (`|f y - f x| ≤ α * |y - x|`), then `laxFriedrichsPosFlux f α` is
also `α`-Lipschitz. -/
theorem lipschitz_laxFriedrichsPosFlux {f : ℝ → ℝ} {α : ℝ}
    (hlip : ∀ x y : ℝ, |f y - f x| ≤ α * |y - x|) (x y : ℝ) :
    |laxFriedrichsPosFlux f α y - laxFriedrichsPosFlux f α x| ≤ α * |y - x| := by
  rw [laxFriedrichsPosFlux_def, laxFriedrichsPosFlux_def]
  have h1 := hlip x y
  have hrew : (f y + α * y) / 2 - (f x + α * x) / 2 = ((f y - f x) + α * (y - x)) / 2 := by ring
  rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(f y - f x) + α * (y - x)| ≤ |f y - f x| + |α * (y - x)| := abs_add_le _ _
  have hα : 0 ≤ α := by
    have h0 := (abs_nonneg (f 1 - f 0)).trans (hlip 0 1)
    simpa using h0
  rw [abs_mul, abs_of_nonneg hα] at htri
  linarith

/-- If `f` is `α`-Lipschitz (`|f y - f x| ≤ α * |y - x|`), then `laxFriedrichsNegFlux f α` is
also `α`-Lipschitz. -/
theorem lipschitz_laxFriedrichsNegFlux {f : ℝ → ℝ} {α : ℝ}
    (hlip : ∀ x y : ℝ, |f y - f x| ≤ α * |y - x|) (x y : ℝ) :
    |laxFriedrichsNegFlux f α y - laxFriedrichsNegFlux f α x| ≤ α * |y - x| := by
  rw [laxFriedrichsNegFlux_def, laxFriedrichsNegFlux_def]
  have h1 := hlip x y
  have hrew : (f y - α * y) / 2 - (f x - α * x) / 2 = ((f y - f x) - α * (y - x)) / 2 := by ring
  rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri : |(f y - f x) - α * (y - x)| ≤ |f y - f x| + |α * (y - x)| := abs_sub _ _
  have hα : 0 ≤ α := by
    have h0 := (abs_nonneg (f 1 - f 0)).trans (hlip 0 1)
    simpa using h0
  rw [abs_mul, abs_of_nonneg hα] at htri
  linarith

private lemma laxFriedrichs_split_increments {f : ℝ → ℝ} {α : ℝ}
    (hlip : ∀ x y : ℝ, |f y - f x| ≤ α * |y - x|) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ laxFriedrichsPosFlux f α y - laxFriedrichsPosFlux f α x ∧
      laxFriedrichsPosFlux f α y - laxFriedrichsPosFlux f α x ≤ α * (y - x) ∧
      0 ≤ laxFriedrichsNegFlux f α x - laxFriedrichsNegFlux f α y ∧
      laxFriedrichsNegFlux f α x - laxFriedrichsNegFlux f α y ≤ α * (y - x) ∧
      (laxFriedrichsPosFlux f α y - laxFriedrichsPosFlux f α x) +
        (laxFriedrichsNegFlux f α x - laxFriedrichsNegFlux f α y) = α * (y - x) := by
  have h1 := hlip x y
  rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_le] at h1
  rw [laxFriedrichsPosFlux_def, laxFriedrichsPosFlux_def,
    laxFriedrichsNegFlux_def, laxFriedrichsNegFlux_def]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩

end FluxSplitting

/-! ### 2. Quantised Transfer Maps, Conservative Update, and Reconstruction -/

section QuantisedUpdate

/-- Right-going integer transfer map
$\phi^+(q) = \mathrm{round}(f^+(\delta q) \frac{\Delta t}{\Delta x} \delta^{-1})$. -/
noncomputable def transferPos (fPos : ℝ → ℝ) (dt dx δ : ℝ) (q : ℤ) : ℤ :=
  round (fPos (δ * (q : ℝ)) * (dt / dx) * δ⁻¹)

/-- Left-going integer transfer map
$\phi^-(q) = \mathrm{round}(f^-(\delta q) \frac{\Delta t}{\Delta x} \delta^{-1})$. -/
noncomputable def transferNeg (fNeg : ℝ → ℝ) (dt dx δ : ℝ) (q : ℤ) : ℤ :=
  round (fNeg (δ * (q : ℝ)) * (dt / dx) * δ⁻¹)

theorem transferPos_def (fPos : ℝ → ℝ) (dt dx δ : ℝ) (q : ℤ) :
    transferPos fPos dt dx δ q = round (fPos (δ * (q : ℝ)) * (dt / dx) * δ⁻¹) := rfl

theorem transferNeg_def (fNeg : ℝ → ℝ) (dt dx δ : ℝ) (q : ℤ) :
    transferNeg fNeg dt dx δ q = round (fNeg (δ * (q : ℝ)) * (dt / dx) * δ⁻¹) := rfl

/-- Interface integer count flux $F(q_L, q_R) = \phi^+(q_L) + \phi^-(q_R)$. -/
def countFlux (ϕPos ϕNeg : ℤ → ℤ) (qL qR : ℤ) : ℤ :=
  ϕPos qL + ϕNeg qR

theorem countFlux_def (ϕPos ϕNeg : ℤ → ℤ) (qL qR : ℤ) :
    countFlux ϕPos ϕNeg qL qR = ϕPos qL + ϕNeg qR := rfl

/-- One-step 1D periodic FQNM conservative update
$q_i^{n+1} = q_i^n - (\Phi(q_i^n, q_{i+1}^n) - \Phi(q_{i-1}^n, q_i^n))$ on `ZMod N`. -/
def fqnmStep1D {N : ℕ} (Φ : ℤ → ℤ → ℤ) (q : ZMod N → ℤ) (i : ZMod N) : ℤ :=
  q i - (Φ (q i) (q (i + 1)) - Φ (q (i - 1)) (q i))

theorem fqnmStep1D_def {N : ℕ} (Φ : ℤ → ℤ → ℤ) (q : ZMod N → ℤ) (i : ZMod N) :
    fqnmStep1D Φ q i = q i - (Φ (q i) (q (i + 1)) - Φ (q (i - 1)) (q i)) := rfl

/-- Multi-step 1D FQNM trajectory $q^n = T^n(q^0)$. -/
def fqnmTraj1D {N : ℕ} (Φ : ℤ → ℤ → ℤ) (q₀ : ZMod N → ℤ) (n : ℕ) : ZMod N → ℤ :=
  (fqnmStep1D Φ)^[n] q₀

@[simp]
theorem fqnmTraj1D_zero {N : ℕ} (Φ : ℤ → ℤ → ℤ) (q₀ : ZMod N → ℤ) :
    fqnmTraj1D Φ q₀ 0 = q₀ := rfl

@[simp]
theorem fqnmTraj1D_succ {N : ℕ} (Φ : ℤ → ℤ → ℤ) (q₀ : ZMod N → ℤ) (n : ℕ) :
    fqnmTraj1D Φ q₀ (n + 1) = fqnmStep1D Φ (fqnmTraj1D Φ q₀ n) :=
  Function.iterate_succ_apply' (fqnmStep1D Φ) n q₀

/-- Any constant integer profile is fixed by `fqnmStep1D Φ`. -/
@[simp]
theorem fqnmStep1D_const {N : ℕ} (Φ : ℤ → ℤ → ℤ) (c : ℤ) (i : ZMod N) :
    fqnmStep1D Φ (fun _ ↦ c) i = c := by
  simp [fqnmStep1D]

/-- Any constant integer profile is fixed by `fqnmTraj1D Φ`. -/
@[simp]
theorem fqnmTraj1D_const {N : ℕ} (Φ : ℤ → ℤ → ℤ) (c : ℤ) (n : ℕ) :
    fqnmTraj1D (N := N) Φ (fun _ ↦ c) n = fun _ ↦ c := by
  induction n with
  | zero => rfl
  | succ n ih => ext i; simp [fqnmTraj1D_succ, ih]

/-- Spatial translation equivariance of `fqnmStep1D Φ` on `ZMod N`. -/
theorem fqnmStep1D_shift {N : ℕ} (Φ : ℤ → ℤ → ℤ) (q : ZMod N → ℤ) (s i : ZMod N) :
    fqnmStep1D Φ (fun j ↦ q (j + s)) i = fqnmStep1D Φ q (i + s) := by
  simp only [fqnmStep1D_def]
  have h1 : i + 1 + s = i + s + 1 := by ring
  have h2 : i - 1 + s = i + s - 1 := by ring
  rw [h1, h2]

/-- Observable reconstruction operator $(\mathcal{R}_\delta q)_i = \delta q_i$. -/
def reconstruct {α : Type*} (δ : ℝ) (q : α → ℤ) (i : α) : ℝ :=
  δ * (q i : ℝ)

theorem reconstruct_def {α : Type*} (δ : ℝ) (q : α → ℤ) (i : α) :
    reconstruct δ q i = δ * (q i : ℝ) := rfl

@[simp, grind =]
theorem reconstruct_zero {α : Type*} (q : α → ℤ) (i : α) :
    reconstruct 0 q i = 0 := by
  simp [reconstruct]

/-- Field quantisation operator $q_i = \mathrm{round}(u_i / \delta)$. -/
noncomputable def quantise {α : Type*} (δ : ℝ) (u : α → ℝ) (i : α) : ℤ :=
  round (u i / δ)

theorem quantise_def {α : Type*} (δ : ℝ) (u : α → ℝ) (i : α) :
    quantise δ u i = round (u i / δ) := rfl

/-- Quantisation followed by observable reconstruction approximates $u_i$ within $|\delta|/2$
for any $\delta \ne 0$: $|\mathcal{R}_\delta(\mathrm{round}(u/\delta))_i - u_i| \le |\delta|/2$. -/
theorem abs_reconstruct_quantise_sub_le {α : Type*} {δ : ℝ} (hδ : δ ≠ 0) (u : α → ℝ) (i : α) :
    |reconstruct δ (quantise δ u) i - u i| ≤ |δ| / 2 := by
  rw [reconstruct_def, quantise_def]
  have hr : |u i / δ - (round (u i / δ) : ℝ)| ≤ 1 / 2 := abs_sub_round (u i / δ)
  calc
    |δ * (round (u i / δ) : ℝ) - u i|
      = |δ * ((round (u i / δ) : ℝ) - u i / δ)| := by
        congr 1; field_simp [hδ]
    _ = |δ| * |u i / δ - (round (u i / δ) : ℝ)| := by
        rw [abs_mul, abs_sub_comm]
    _ ≤ |δ| * (1 / 2) := mul_le_mul_of_nonneg_left hr (abs_nonneg δ)
    _ = |δ| / 2 := by ring

/-- Deterministic mean-field closure $n = \lfloor N p \rfloor$
replacing binomial sampling $n \sim \mathrm{Binomial}(N, p)$ by its truncated expectation. -/
noncomputable def meanFieldClosure (N : ℕ) (p : ℝ) : ℤ :=
  ⌊(N : ℝ) * p⌋

theorem meanFieldClosure_def (N : ℕ) (p : ℝ) :
    meanFieldClosure N p = ⌊(N : ℝ) * p⌋ := rfl

theorem meanFieldClosure_sub_nonneg (N : ℕ) (p : ℝ) :
    0 ≤ (N : ℝ) * p - (meanFieldClosure N p : ℝ) :=
  sub_nonneg.mpr (Int.floor_le _)

theorem sub_meanFieldClosure_lt_one (N : ℕ) (p : ℝ) :
    (N : ℝ) * p - (meanFieldClosure N p : ℝ) < 1 :=
  sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)

/-- Classical two-point split numerical flux $\mathcal{F}(u_L, u_R) = f^+(u_L) + f^-(u_R)$. -/
def classicalSplitFlux (fPos fNeg : ℝ → ℝ) (uL uR : ℝ) : ℝ :=
  fPos uL + fNeg uR

theorem classicalSplitFlux_def (fPos fNeg : ℝ → ℝ) (uL uR : ℝ) :
    classicalSplitFlux fPos fNeg uL uR = fPos uL + fNeg uR := rfl

/-- The classical split numerical flux induced by `(laxFriedrichsPosFlux f α,
laxFriedrichsNegFlux f α)` coincides identically with the canonical Lax–Friedrichs numerical flux
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f α`. -/
theorem classicalSplitFlux_laxFriedrichs_eq (f : ℝ → ℝ) (α uL uR : ℝ) :
    classicalSplitFlux (laxFriedrichsPosFlux f α) (laxFriedrichsNegFlux f α) uL uR =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f α uL uR := by
  rw [classicalSplitFlux_def, laxFriedrichsPosFlux_def, laxFriedrichsNegFlux_def,
    NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def, smul_eq_mul, smul_eq_mul]
  ring

/-- Reconstructed conservative flux-difference update:
$\frac{u_i^{n+1} - u_i^n}{\Delta t} = -\frac{\delta}{\Delta t}(F_{i+1/2}^n - F_{i-1/2}^n)$. -/
theorem reconstruct_fqnmStep1D_div_dt {N : ℕ} (δ dt : ℝ) (Φ : ℤ → ℤ → ℤ)
    (q : ZMod N → ℤ) (i : ZMod N) :
    (reconstruct δ (fqnmStep1D Φ q) i - reconstruct δ q i) / dt =
      -(δ / dt) * ((Φ (q i) (q (i + 1)) : ℝ) - (Φ (q (i - 1)) (q i) : ℝ)) := by
  simp only [reconstruct_def, fqnmStep1D_def, Int.cast_sub]
  ring

/-- Classical 1D split finite-volume spatial operator
$\mathcal{O}_h[u]_i = -\frac{\mathcal{F}(u_i, u_{i+1}) - \mathcal{F}(u_{i-1}, u_i)}{\Delta x}$. -/
noncomputable def classicalSplitOp1D {N : ℕ} (fPos fNeg : ℝ → ℝ) (dx : ℝ)
    (u : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  -((classicalSplitFlux fPos fNeg (u i) (u (i + 1)) -
      classicalSplitFlux fPos fNeg (u (i - 1)) (u i)) / dx)

theorem classicalSplitOp1D_def {N : ℕ} (fPos fNeg : ℝ → ℝ) (dx : ℝ)
    (u : ZMod N → ℝ) (i : ZMod N) :
    classicalSplitOp1D fPos fNeg dx u i =
      -((classicalSplitFlux fPos fNeg (u i) (u (i + 1)) -
          classicalSplitFlux fPos fNeg (u (i - 1)) (u i)) / dx) := rfl

end QuantisedUpdate

/-! ### 3. Discrete Mass, $\ell^1$ Norm, and Total Variation on Periodic Grids -/

section DiscreteFunctionals

variable {N : ℕ} [NeZero N]

/-- Total discrete integer mass $\sum_{i \in \mathbb{Z}/N\mathbb{Z}} q_i$. -/
def discreteMass (q : ZMod N → ℤ) : ℤ :=
  ∑ i : ZMod N, q i

theorem discreteMass_def (q : ZMod N → ℤ) :
    discreteMass q = ∑ i : ZMod N, q i := rfl

/-- Discrete $\ell^1$ norm $\|q\|_{\ell^1} = \sum_{i \in \mathbb{Z}/N\mathbb{Z}} |q_i|$. -/
def l1NormInt (q : ZMod N → ℤ) : ℤ :=
  ∑ i : ZMod N, |q i|

theorem l1NormInt_def (q : ZMod N → ℤ) :
    l1NormInt q = ∑ i : ZMod N, |q i| := rfl

/-- Discrete $\ell^1$ distance $\|q - \tilde{q}\|_{\ell^1} = \sum_i |q_i - \tilde{q}_i|$. -/
def l1DistInt (q p : ZMod N → ℤ) : ℤ :=
  ∑ i : ZMod N, |q i - p i|

theorem l1DistInt_def (q p : ZMod N → ℤ) :
    l1DistInt q p = ∑ i : ZMod N, |q i - p i| := rfl

@[simp]
theorem l1DistInt_self (q : ZMod N → ℤ) :
    l1DistInt q q = 0 := by
  simp [l1DistInt]

theorem l1DistInt_nonneg (q p : ZMod N → ℤ) :
    0 ≤ l1DistInt q p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1DistInt_comm (q p : ZMod N → ℤ) :
    l1DistInt q p = l1DistInt p q := by
  simp only [l1DistInt_def]
  exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (q i) (p i)

/-- Periodic total variation $\mathrm{TV}(q) = \sum_{i \in \mathbb{Z}/N\mathbb{Z}} |q_{i+1} - q_i|$
on integer states. -/
def tvInt (q : ZMod N → ℤ) : ℤ :=
  ∑ i : ZMod N, |q (i + 1) - q i|

theorem tvInt_def (q : ZMod N → ℤ) :
    tvInt q = ∑ i : ZMod N, |q (i + 1) - q i| := rfl

@[simp]
theorem tvInt_const (c : ℤ) :
    tvInt (fun _ : ZMod N ↦ c) = 0 := by
  simp [tvInt]

theorem tvInt_nonneg (q : ZMod N → ℤ) :
    0 ≤ tvInt q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Periodic total variation $\mathrm{TV}(u) = \sum_{i \in \mathbb{Z}/N\mathbb{Z}} |u_{i+1} - u_i|$
on real-valued grid profiles. -/
noncomputable def tvReal (u : ZMod N → ℝ) : ℝ :=
  ∑ i : ZMod N, |u (i + 1) - u i|

theorem tvReal_def (u : ZMod N → ℝ) :
    tvReal u = ∑ i : ZMod N, |u (i + 1) - u i| := rfl

theorem tvReal_reconstruct {δ : ℝ} (hδ : 0 ≤ δ) (q : ZMod N → ℤ) :
    tvReal (reconstruct δ q) = δ * (tvInt q : ℝ) := by
  simp only [tvReal_def, tvInt_def, reconstruct_def, Int.cast_sum, Int.cast_abs, Int.cast_sub]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hδ]

end DiscreteFunctionals

section WorkCount

/-- Per-step 1D arithmetic operation count $4 N$: $2$ transfer table
evaluations and $1$ integer addition per cell interface together with $1$ conservative state
update per cell ($4$ operations per cell). -/
def fqnmStepOps1D (N : ℕ) : ℕ :=
  4 * N

theorem fqnmStepOps1D_def (N : ℕ) :
    fqnmStepOps1D N = 4 * N := rfl

theorem fqnm_1d_work_count (N : ℕ) [NeZero N] :
    fqnmStepOps1D N = 4 * Fintype.card (ZMod N) := by
  simp [fqnmStepOps1D_def, ZMod.card]

end WorkCount

end Papers.arxiv_2604_06947
