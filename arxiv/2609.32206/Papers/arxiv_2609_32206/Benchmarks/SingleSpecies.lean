module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2609_32206.DGSpaces
public import Papers.arxiv_2609_32206.Splitting.Algorithms
public import Papers.arxiv_2609_32206.VlasovAmpere.OneDim

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Intro and Single-Species Benchmarks (MMS, Two-Stream, Landau Damping)

Formalization under standard Lean axioms of the Section 4 introduction and Section 4.1
single-species benchmarks of Gambo and Rossmanith,
*Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
Vlasov–Ampère models of plasma* (`arXiv:2609.32206v1`, `main.tex`
lines 1578–1861).

## Main declarations

* **CFL, discrete relative $L^2$ error, and forced Problem $\mathcal{A}$**: `vaCFL`, `vaCFL_def`,
  `vaCFL_nonneg`, `vaCFL_streaming_le`, `vaCFL_accel_le`, `vaCFL_singleSpecies`,
  `dgBasisCard_le_succ`, `dgBasisCard_sub_one_eq`, `discreteRelL2Error`,
  `discreteRelL2Error_def`, `discreteRelL2Error_nonneg`, `discreteRelL2Error_eq_zero_iff`,
  `discreteRelL2Error_eq_zero_iff_exact`, `discreteRelL2Error_zero_left`,
  `forcedProblemA_char_duhamel`.
* **Single-species MMS (`\S\ref{subsec:mms_single}`)**: `mmsSingleF`, `mmsSingleE`,
  `mmsSinglePsi`, `mmsSingleS1`, `mmsSingleF_nonneg`, `mmsSingle_va1DRho`, `mmsSingle_va1DRhoU`,
  `mmsSingle_vlasov_eq`, `mmsSingle_gauss_eq`, `mmsSingle_ampere_eq`, `mmsSingle_periodicity`.
* **Two-stream instability (`\S\ref{subsec:twostream}`)**: `twoStreamF0`, `twoStreamE0`,
  `twoStreamF0_nonneg`, `twoStream_va1DRho`, `twoStream_va1DRhoU`, `twoStream_gauss_eq`,
  `twoStream_periodicity`, `twoStream_particle_integral`.
* **Weak and strong Landau damping (`\S\ref{subsec:weak_landau}`, `\S\ref{subsec:strong_landau}`)**:
  `landauF0`, `landauE0`, `landauF0_nonneg`, `landau_va1DRho`, `landau_va1DRhoU`,
  `landau_gauss_eq`, `landau_periodicity`, `landau_particle_integral`, `landauE0_L2_norm`,
  `weak_strong_landau_witness`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`), lines 1578–1861:
  CFL formula (1582–1588), `\eqref{eqn:error}` (1688–1691), `\eqref{eq:mms_SL_update_A_single}`,
  `\eqref{eq:mms_SL_update_A_two}`,
  `\eqref{eq:mms_vlasov_single}`–`\eqref{eq:mms_source_S1_single}`,
  `\eqref{eq:initial_dist_two_stream}`, `\eqref{eq:ld_ic}`, `\eqref{eq:ld_E_L2}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval BigOperators

namespace Papers.arxiv_2609_32206

/-! ### 1. CFL Number, Discrete Relative $L^2$ Error, and Forced Problem A Duhamel Formula -/

section CFLAndError

/-- Multi-species Courant–Friedrichs–Lewy (CFL) number:
`CFL = dt * max ((max_s max |vMin s| |vMax s|) / dx) (max_s |qm s| * maxAbsE / dv s)`. -/
def vaCFL {S : ℕ} [NeZero S] (M : PhaseMesh1D1V S) (qm : Fin S → ℝ)
    (maxAbsE dt : ℝ) : ℝ :=
  dt * max
    ((Finset.univ.sup' Finset.univ_nonempty fun s ↦ max |M.vMin s| |M.vMax s|) / M.dx)
    (Finset.univ.sup' Finset.univ_nonempty fun s ↦ |qm s| * maxAbsE / M.dv s)

/-- Explicit defining formula for `vaCFL`. -/
theorem vaCFL_def {S : ℕ} [NeZero S] (M : PhaseMesh1D1V S) (qm : Fin S → ℝ)
    (maxAbsE dt : ℝ) :
    vaCFL M qm maxAbsE dt =
      dt * max
        ((Finset.univ.sup' Finset.univ_nonempty fun s ↦ max |M.vMin s| |M.vMax s|) / M.dx)
        (Finset.univ.sup' Finset.univ_nonempty fun s ↦ |qm s| * maxAbsE / M.dv s) := rfl

/-- Nonnegativity of `vaCFL` for `0 ≤ dt` (holds for any `maxAbsE` since the spatial streaming
branch is already nonnegative). -/
theorem vaCFL_nonneg {S : ℕ} [NeZero S] (M : PhaseMesh1D1V S) (qm : Fin S → ℝ)
    {maxAbsE dt : ℝ} (hdt : 0 ≤ dt) : 0 ≤ vaCFL M qm maxAbsE dt := by
  rw [vaCFL_def]
  refine mul_nonneg hdt (le_max_of_le_left (div_nonneg ?_ M.dx_pos.le))
  exact le_trans (le_max_of_le_left (abs_nonneg _))
    (Finset.le_sup' (fun s : Fin S ↦ max |M.vMin s| |M.vMax s|) (Finset.mem_univ (0 : Fin S)))

/-- Spatial streaming bound `dt * (max |vMin s| |vMax s| / dx) ≤ vaCFL` for `0 ≤ dt`. -/
theorem vaCFL_streaming_le {S : ℕ} [NeZero S] (M : PhaseMesh1D1V S) (qm : Fin S → ℝ)
    {maxAbsE dt : ℝ} (hdt : 0 ≤ dt) (s : Fin S) :
    dt * (max |M.vMin s| |M.vMax s| / M.dx) ≤ vaCFL M qm maxAbsE dt :=
  mul_le_mul_of_nonneg_left (le_max_of_le_left (div_le_div_of_nonneg_right
    (Finset.le_sup' (fun s' : Fin S ↦ max |M.vMin s'| |M.vMax s'|) (Finset.mem_univ s))
    M.dx_pos.le)) hdt

/-- Velocity acceleration bound `dt * (|qm s| * maxAbsE / dv s) ≤ vaCFL` for `0 ≤ dt`. -/
theorem vaCFL_accel_le {S : ℕ} [NeZero S] (M : PhaseMesh1D1V S) (qm : Fin S → ℝ)
    {maxAbsE dt : ℝ} (hdt : 0 ≤ dt) (s : Fin S) :
    dt * (|qm s| * maxAbsE / M.dv s) ≤ vaCFL M qm maxAbsE dt :=
  mul_le_mul_of_nonneg_left (le_max_of_le_right
    (Finset.le_sup' (fun s' : Fin S ↦ |qm s'| * maxAbsE / M.dv s') (Finset.mem_univ s))) hdt

/-- Single-species (`S = 1`) specialization of `vaCFL`. -/
@[simp, grind =]
theorem vaCFL_singleSpecies (M : PhaseMesh1D1V 1) (qm : Fin 1 → ℝ) (maxAbsE dt : ℝ) :
    vaCFL M qm maxAbsE dt =
      dt * max (max |M.vMin 0| |M.vMax 0| / M.dx) (|qm 0| * maxAbsE / M.dv 0) := by
  rw [vaCFL_def]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sup'_singleton]

/-- Monotonicity of 2D DG basis cardinality under degree increment:
`dgBasisCard Mdeg ≤ dgBasisCard (Mdeg + 1)`. -/
theorem dgBasisCard_le_succ (Mdeg : ℕ) : dgBasisCard Mdeg ≤ dgBasisCard (Mdeg + 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

/-- For `0 < Morder`, `dgBasisCard (Morder - 1) = Morder * (Morder + 1) / 2`. -/
theorem dgBasisCard_sub_one_eq {Morder : ℕ} (h : 0 < Morder) :
    dgBasisCard (Morder - 1) = Morder * (Morder + 1) / 2 := by
  simp only [dgBasisCard_def]
  rw [show Morder - 1 + 1 = Morder by omega, show Morder - 1 + 2 = Morder + 1 by omega]

/-- Discrete approximate relative $L^2$ error for polynomial degree `Mdeg` (formal order
`Morder = dgOrder Mdeg = Mdeg + 1`), comparing numerical DG coefficients `Q` of degree `Mdeg`
against exact projection coefficients `Qexact` of degree `Mdeg + 1`. -/
def discreteRelL2Error {S : ℕ} (M : PhaseMesh1D1V S) (Mdeg : ℕ)
    (Q : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard Mdeg) → ℝ)
    (Qexact : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard (Mdeg + 1)) → ℝ) : ℝ :=
  Real.sqrt
    ((∑ i : Fin M.Nx, ∑ j : Fin M.Nv,
        ((∑ ℓ : Fin (dgBasisCard Mdeg),
            (Q i j ℓ - Qexact i j (Fin.castLE (dgBasisCard_le_succ Mdeg) ℓ)) ^ 2) +
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (dgBasisCard (Mdeg + 1)) ↦
              dgBasisCard Mdeg ≤ ℓ.1),
            (Qexact i j ℓ) ^ 2)) /
      (∑ i : Fin M.Nx, ∑ j : Fin M.Nv, ∑ ℓ : Fin (dgBasisCard (Mdeg + 1)), (Qexact i j ℓ) ^ 2))

/-- Explicit defining formula for `discreteRelL2Error`. -/
theorem discreteRelL2Error_def {S : ℕ} (M : PhaseMesh1D1V S) (Mdeg : ℕ)
    (Q : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard Mdeg) → ℝ)
    (Qexact : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard (Mdeg + 1)) → ℝ) :
    discreteRelL2Error M Mdeg Q Qexact =
      Real.sqrt
        ((∑ i : Fin M.Nx, ∑ j : Fin M.Nv,
            ((∑ ℓ : Fin (dgBasisCard Mdeg),
                (Q i j ℓ - Qexact i j (Fin.castLE (dgBasisCard_le_succ Mdeg) ℓ)) ^ 2) +
              ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (dgBasisCard (Mdeg + 1)) ↦
                  dgBasisCard Mdeg ≤ ℓ.1),
                (Qexact i j ℓ) ^ 2)) /
          (∑ i : Fin M.Nx, ∑ j : Fin M.Nv,
            ∑ ℓ : Fin (dgBasisCard (Mdeg + 1)), (Qexact i j ℓ) ^ 2)) :=
  rfl

/-- Nonnegativity of `discreteRelL2Error`. -/
theorem discreteRelL2Error_nonneg {S : ℕ} (M : PhaseMesh1D1V S) (Mdeg : ℕ)
    (Q : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard Mdeg) → ℝ)
    (Qexact : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard (Mdeg + 1)) → ℝ) :
    0 ≤ discreteRelL2Error M Mdeg Q Qexact :=
  Real.sqrt_nonneg _

private lemma sum_sq_filter_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i) ^ 2) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i hi ↦ sq_eq_zero_iff.mp (h i hi), fun h i hi ↦ by rw [h i hi, zero_pow two_ne_zero]⟩

/-- Exact zero-error characterization for `discreteRelL2Error` when the denominator is positive. -/
theorem discreteRelL2Error_eq_zero_iff {S : ℕ} (M : PhaseMesh1D1V S) (Mdeg : ℕ)
    (Q : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard Mdeg) → ℝ)
    (Qexact : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard (Mdeg + 1)) → ℝ)
    (hden : 0 < ∑ i : Fin M.Nx, ∑ j : Fin M.Nv,
      ∑ ℓ : Fin (dgBasisCard (Mdeg + 1)), (Qexact i j ℓ) ^ 2) :
    discreteRelL2Error M Mdeg Q Qexact = 0 ↔
      (∀ i j ℓ, Q i j ℓ = Qexact i j (Fin.castLE (dgBasisCard_le_succ Mdeg) ℓ)) ∧
      (∀ i j (ℓ : Fin (dgBasisCard (Mdeg + 1))),
        dgBasisCard Mdeg ≤ ℓ.1 → Qexact i j ℓ = 0) := by
  let a : Fin M.Nx → Fin M.Nv → ℝ := fun i j ↦ ∑ ℓ : Fin (dgBasisCard Mdeg),
    (Q i j ℓ - Qexact i j (Fin.castLE (dgBasisCard_le_succ Mdeg) ℓ)) ^ 2
  let b : Fin M.Nx → Fin M.Nv → ℝ := fun i j ↦ ∑ ℓ ∈ Finset.univ.filter
    (fun ℓ : Fin (dgBasisCard (Mdeg + 1)) ↦ dgBasisCard Mdeg ≤ ℓ.1), (Qexact i j ℓ) ^ 2
  have ha : ∀ i j, 0 ≤ a i j := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb : ∀ i j, 0 ≤ b i j := fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiv : 0 ≤ (∑ i, ∑ j, (a i j + b i j)) /
      (∑ i, ∑ j, ∑ ℓ : Fin (dgBasisCard (Mdeg + 1)), (Qexact i j ℓ) ^ 2) :=
    div_nonneg
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ add_nonneg (ha i j) (hb i j))
      hden.le
  change Real.sqrt ((∑ i, ∑ j, (a i j + b i j)) / _) = 0 ↔ _
  rw [Real.sqrt_eq_zero hdiv, div_eq_zero_iff, or_iff_left hden.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ add_nonneg (ha i j) (hb i j)]
  simp_rw [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ add_nonneg (ha _ j) (hb _ j)),
    Finset.mem_univ, forall_true_left, add_eq_zero_iff_of_nonneg (ha _ _) (hb _ _)]
  simp only [a, b, sum_sq_filter_eq_zero_iff, Finset.mem_univ, forall_true_left, sub_eq_zero,
    Finset.mem_filter, true_and, forall_and]

/-- When the exact $L^2$ denominator is positive and exact modes above `dgBasisCard Mdeg`
vanish, `discreteRelL2Error` vanishes iff `Q` agrees with `Qexact` on all lower modes. -/
theorem discreteRelL2Error_eq_zero_iff_exact {S : ℕ} (M : PhaseMesh1D1V S) (Mdeg : ℕ)
    (Q : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard Mdeg) → ℝ)
    (Qexact : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard (Mdeg + 1)) → ℝ)
    (hden : 0 < ∑ i : Fin M.Nx, ∑ j : Fin M.Nv,
      ∑ ℓ : Fin (dgBasisCard (Mdeg + 1)), (Qexact i j ℓ) ^ 2)
    (htail : ∀ i j (ℓ : Fin (dgBasisCard (Mdeg + 1))),
      dgBasisCard Mdeg ≤ ℓ.1 → Qexact i j ℓ = 0) :
    discreteRelL2Error M Mdeg Q Qexact = 0 ↔
      ∀ i j ℓ, Q i j ℓ = Qexact i j (Fin.castLE (dgBasisCard_le_succ Mdeg) ℓ) := by
  rw [discreteRelL2Error_eq_zero_iff M Mdeg Q Qexact hden]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, htail⟩⟩

/-- When `Q = 0` and the exact $L^2$ denominator is positive, `discreteRelL2Error` equals `1`. -/
theorem discreteRelL2Error_zero_left {S : ℕ} (M : PhaseMesh1D1V S) (Mdeg : ℕ)
    (Qexact : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard (Mdeg + 1)) → ℝ)
    (hden : 0 < ∑ i : Fin M.Nx, ∑ j : Fin M.Nv,
      ∑ ℓ : Fin (dgBasisCard (Mdeg + 1)), (Qexact i j ℓ) ^ 2) :
    discreteRelL2Error M Mdeg 0 Qexact = 1 := by
  rw [discreteRelL2Error_def]
  have hcell : ∀ i j,
      (∑ ℓ : Fin (dgBasisCard Mdeg),
          ((0 : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard Mdeg) → ℝ) i j ℓ -
            Qexact i j (Fin.castLE (dgBasisCard_le_succ Mdeg) ℓ)) ^ 2) +
        (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (dgBasisCard (Mdeg + 1)) ↦
            dgBasisCard Mdeg ≤ ℓ.1), (Qexact i j ℓ) ^ 2) =
      ∑ ℓ : Fin (dgBasisCard (Mdeg + 1)), (Qexact i j ℓ) ^ 2 := fun i j ↦ by
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin (dgBasisCard (Mdeg + 1))))
      (fun ℓ ↦ dgBasisCard Mdeg ≤ ℓ.1) (fun ℓ ↦ (Qexact i j ℓ) ^ 2)).symm
    have hlt : (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (dgBasisCard (Mdeg + 1)) ↦
          ¬dgBasisCard Mdeg ≤ ℓ.1), (Qexact i j ℓ) ^ 2) =
        ∑ ℓ : Fin (dgBasisCard Mdeg),
          ((0 : Fin M.Nx → Fin M.Nv → Fin (dgBasisCard Mdeg) → ℝ) i j ℓ -
            Qexact i j (Fin.castLE (dgBasisCard_le_succ Mdeg) ℓ)) ^ 2 :=
      Finset.sum_bij (fun ℓ hℓ ↦ ⟨ℓ.1, Nat.lt_of_not_ge (Finset.mem_filter.mp hℓ).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun ℓ _ ↦ ⟨Fin.castLE (dgBasisCard_le_succ Mdeg) ℓ,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_le.mpr ℓ.2⟩, rfl⟩)
        (fun ℓ _ ↦ by simp only [Pi.zero_apply, zero_sub, neg_sq]; rfl)
    linarith [hsplit, hlt]
  simp_rw [hcell]; rw [div_self hden.ne', Real.sqrt_one]

/-- Characteristic Duhamel formula for forced Problem $\mathcal{A}$: for any `C^1`
solution of `f_{,t} + v f_{,x} = ψ(t, x, v)`,
`f t₁ x v = f t₀ (x - v * (t₁ - t₀)) v + ∫ τ in t₀..t₁, ψ τ (x - v * (t₁ - τ)) v`. -/
theorem forcedProblemA_char_duhamel (f ψ : ℝ → ℝ → ℝ → ℝ) (t₀ t₁ x v : ℝ)
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ f q.1 q.2 v))
    (hpde : ∀ τ y, deriv (fun r ↦ f r y v) τ + v * deriv (fun z ↦ f τ z v) y = ψ τ y v) :
    f t₁ x v = f t₀ (x - v * (t₁ - t₀)) v + ∫ τ in t₀..t₁, ψ τ (x - v * (t₁ - τ)) v := by
  let x₀ : ℝ := x - v * t₁
  let g : ℝ × ℝ → ℝ := fun q ↦ f q.1 q.2 v
  let c : ℝ → ℝ × ℝ := fun τ ↦ (τ, x₀ + v * τ)
  let γ : ℝ → ℝ := fun τ ↦ g (c τ)
  have hγ_cd : ContDiff ℝ 1 γ :=
    hf.comp (contDiff_id.prodMk (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (ψ τ (x - v * (t₁ - τ)) v) τ := fun τ ↦ by
    let yτ := x₀ + v * τ
    let L := fderiv ℝ g (τ, yτ)
    have hL : HasFDerivAt g L (τ, yτ) := (hf.differentiable one_ne_zero (τ, yτ)).hasFDerivAt
    have ht : HasDerivAt (fun r ↦ f r yτ v) (L (1, 0)) τ := by
      simpa [g, Function.comp_def] using hL.comp_hasDerivAt τ
        ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ yτ))
    have hx : HasDerivAt (fun z ↦ f τ z v) (L (0, 1)) yτ := by
      simpa [g, Function.comp_def] using hL.comp_hasDerivAt yτ
        ((hasDerivAt_const yτ τ).prodMk (hasDerivAt_id yτ))
    have hcurve : HasDerivAt c (1, v) τ :=
      (hasDerivAt_id τ).prodMk (by simpa using ((hasDerivAt_id τ).const_mul v).const_add x₀)
    have hvec : ((1 : ℝ), v) = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    have hx_eq : yτ = x - v * (t₁ - τ) := by dsimp [yτ, x₀]; ring
    refine (hL.comp_hasDerivAt τ hcurve).congr_deriv ?_
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
      ← ht.deriv, ← hx.deriv, hpde, hx_eq]
  have hcont_rhs : Continuous fun τ ↦ ψ τ (x - v * (t₁ - τ)) v := by
    have heq : (fun τ ↦ ψ τ (x - v * (t₁ - τ)) v) = fun τ ↦ fderiv ℝ γ τ 1 := by
      ext τ; rw [← (hγ_deriv τ).deriv]; simp
    rw [heq]; exact (hγ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hγ_deriv τ)
    (hcont_rhs.intervalIntegrable t₀ t₁)
  have ht1 : γ t₁ = f t₁ x v := by simp [γ, g, c, x₀]
  have ht0 : γ t₀ = f t₀ (x - v * (t₁ - t₀)) v := by
    have h : x₀ + v * t₀ = x - v * (t₁ - t₀) := by dsimp [x₀]; ring
    simp [γ, g, c, h]
  linarith

end CFLAndError

/-! ### 2. Private Gaussian Moment Helpers -/

section GaussianHelpers

private lemma odd_integral_zero {g : ℝ → ℝ} (hodd : ∀ v : ℝ, g (-v) = -g v) :
    ∫ v : ℝ, g v = 0 := by
  have hneg : (∫ v : ℝ, g (-v)) = ∫ v : ℝ, g v := integral_neg_eq_self g volume
  rw [show (fun v : ℝ ↦ g (-v)) = fun v ↦ -g v from funext hodd, integral_neg] at hneg
  linarith

private lemma integral_exp_neg_half_sq :
    ∫ v : ℝ, Real.exp (-(v ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
  have h := integral_gaussian (1 / 2 : ℝ)
  rw [show (fun v : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * v ^ 2)) =
    fun v ↦ Real.exp (-(v ^ 2 / 2)) from funext fun v ↦ by ring_nf] at h
  simpa [div_eq_mul_inv, mul_comm] using h

private lemma integral_sq_exp_neg_half_sq :
    ∫ v : ℝ, v ^ 2 * Real.exp (-(v ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
  have hcd : ContDiff ℝ 1 (fun v : ℝ ↦ v * Real.exp (-(v ^ 2 / 2))) := by fun_prop
  have he : Integrable (fun v : ℝ ↦ Real.exp (-(v ^ 2 / 2))) volume :=
    (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).congr
      (ae_of_all _ fun _ ↦ by ring_nf)
  have hv2 : Integrable (fun v : ℝ ↦ v ^ 2 * Real.exp (-(v ^ 2 / 2))) volume :=
    (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := 2)
      (by norm_num)).congr
      (ae_of_all _ fun _ ↦ by simp only [Real.rpow_two]; ring_nf)
  have h0 : Integrable (fun v : ℝ ↦ v * Real.exp (-(v ^ 2 / 2))) volume :=
    (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).congr
      (ae_of_all _ fun _ ↦ by ring_nf)
  have hderiv : ∀ v : ℝ, deriv (fun w : ℝ ↦ w * Real.exp (-(w ^ 2 / 2))) v =
      Real.exp (-(v ^ 2 / 2)) - v ^ 2 * Real.exp (-(v ^ 2 / 2)) := fun v ↦ by
    have hexp : HasDerivAt (fun w : ℝ ↦ -(w ^ 2 / 2)) (-v) v := by
      simpa using ((hasDerivAt_pow 2 v).div_const 2).fun_neg
    rw [((hasDerivAt_id' v).fun_mul hexp.exp).deriv]; ring
  have h1 : Integrable (deriv fun v : ℝ ↦ v * Real.exp (-(v ^ 2 / 2))) volume := by
    change Integrable (fun v ↦ deriv (fun w ↦ w * Real.exp (-(w ^ 2 / 2))) v) volume
    simp_rw [hderiv]; exact he.sub hv2
  have hdf : ∀ v : ℝ, (1 : ℝ) • fderiv ℝ (fun w ↦ w * Real.exp (-(w ^ 2 / 2))) v 1 =
      deriv (fun w ↦ w * Real.exp (-(w ^ 2 / 2))) v := fun _ ↦ by simp
  have hzero := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure ℝ))
    (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun w : ℝ ↦ w * Real.exp (-(w ^ 2 / 2))) (v := (1 : ℝ))
    (by simp) (h1.congr (ae_of_all _ fun v ↦ (hdf v).symm))
    (by simpa only [smul_eq_mul, one_mul] using h0) (fun _ _ ↦ differentiableAt_const 1)
    (fun v _ ↦ hcd.differentiable one_ne_zero v)
  simp_rw [hdf, hderiv] at hzero
  rw [integral_sub he hv2, integral_exp_neg_half_sq] at hzero
  have hzeroRhs : (∫ x : ℝ, (fderiv ℝ (fun _ : ℝ ↦ (1 : ℝ)) x) 1 •
      (x * Real.exp (-(x ^ 2 / 2)))) = 0 := by simp
  rw [hzeroRhs, neg_zero] at hzero
  linarith

private lemma integral_mms_gaussian :
    ∫ v : ℝ, Real.exp (-((4 * v - 1) ^ 2 / 4)) = Real.sqrt Real.pi / 2 := by
  rw [show (fun v : ℝ ↦ Real.exp (-((4 * v - 1) ^ 2 / 4))) =
    fun v ↦ Real.exp (-4 * (v - 1 / 4) ^ 2) from funext fun _ ↦ by ring_nf,
    integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-4 * v ^ 2)) (1 / 4)]
  have hg := integral_gaussian (4 : ℝ)
  rw [show (fun v : ℝ ↦ Real.exp (-(4 : ℝ) * v ^ 2)) =
    fun v ↦ Real.exp (-4 * v ^ 2) from funext fun _ ↦ by ring_nf] at hg
  rw [hg, Real.sqrt_div Real.pi_pos.le,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma integral_mul_mms_gaussian :
    ∫ v : ℝ, v * Real.exp (-((4 * v - 1) ^ 2 / 4)) = Real.sqrt Real.pi / 8 := by
  have h0b : Integrable (fun v : ℝ ↦ Real.exp (-4 * v ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (b := (4 : ℝ)) (by norm_num)).congr (ae_of_all _ fun _ ↦ by ring_nf)
  have h1b : Integrable (fun v : ℝ ↦ v * Real.exp (-4 * v ^ 2)) volume :=
    (integrable_mul_exp_neg_mul_sq (b := (4 : ℝ)) (by norm_num)).congr
      (ae_of_all _ fun _ ↦ by ring_nf)
  have hfun : (fun v : ℝ ↦ v * Real.exp (-((4 * v - 1) ^ 2 / 4))) =
      fun v ↦ (v - 1 / 4) * Real.exp (-4 * (v - 1 / 4) ^ 2) +
        (1 / 4 : ℝ) * Real.exp (-4 * (v - 1 / 4) ^ 2) := funext fun _ ↦ by ring_nf
  rw [hfun, integral_add (h1b.comp_sub_right (1 / 4)) ((h0b.comp_sub_right (1 / 4)).const_mul _),
    integral_const_mul,
    integral_sub_right_eq_self (fun v : ℝ ↦ v * Real.exp (-4 * v ^ 2)) (1 / 4),
    odd_integral_zero (fun _ ↦ by ring_nf), zero_add,
    show (fun v : ℝ ↦ Real.exp (-4 * (v - 1 / 4) ^ 2)) =
      fun v ↦ Real.exp (-((4 * v - 1) ^ 2 / 4)) from funext fun _ ↦ by ring_nf,
    integral_mms_gaussian]
  ring

end GaussianHelpers

/-! ### 3. Single-Species Method of Manufactured Solution (`\S\ref{subsec:mms_single}`) -/

section SingleSpeciesMMS

/-- Exact manufactured distribution:
`f(t, x, v) = exp(-(4v - 1)^2 / 4) * (2 - cos(2x - 2πt))`. -/
def mmsSingleF (t x v : ℝ) : ℝ :=
  Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 - Real.cos (2 * x - 2 * Real.pi * t))

/-- Explicit defining formula for `mmsSingleF`. -/
theorem mmsSingleF_def (t x v : ℝ) :
    mmsSingleF t x v =
      Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 - Real.cos (2 * x - 2 * Real.pi * t)) := rfl

/-- Exact manufactured electric field:
`E(t, x) = (√π / 4) * sin(2x - 2πt)`. -/
def mmsSingleE (t x : ℝ) : ℝ := (Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t)

/-- Explicit defining formula for `mmsSingleE`. -/
theorem mmsSingleE_def (t x : ℝ) :
    mmsSingleE t x = (Real.sqrt Real.pi / 4) * Real.sin (2 * x - 2 * Real.pi * t) := rfl

/-- Artificial Vlasov forcing term `ψ(t, x, v)` for the single-species manufactured solution. -/
def mmsSinglePsi (t x v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sin (2 * x - 2 * Real.pi * t) * Real.exp (-((4 * v - 1) ^ 2 / 4)) *
    (4 * (v - Real.pi) +
      Real.sqrt Real.pi * (4 * v - 1) * (2 - Real.cos (2 * x - 2 * Real.pi * t)))

/-- Explicit defining formula for `mmsSinglePsi`. -/
theorem mmsSinglePsi_def (t x v : ℝ) :
    mmsSinglePsi t x v =
      (1 / 2 : ℝ) * Real.sin (2 * x - 2 * Real.pi * t) * Real.exp (-((4 * v - 1) ^ 2 / 4)) *
        (4 * (v - Real.pi) +
          Real.sqrt Real.pi * (4 * v - 1) * (2 - Real.cos (2 * x - 2 * Real.pi * t))) := rfl

/-- Artificial Ampère forcing term `S₁(t, x)` for the single-species manufactured solution. -/
def mmsSingleS1 (t x : ℝ) : ℝ :=
  (Real.sqrt Real.pi / 8) * ((1 - 4 * Real.pi) * Real.cos (2 * x - 2 * Real.pi * t) - 2)

/-- Explicit defining formula for `mmsSingleS1`. -/
theorem mmsSingleS1_def (t x : ℝ) :
    mmsSingleS1 t x =
      (Real.sqrt Real.pi / 8) * ((1 - 4 * Real.pi) * Real.cos (2 * x - 2 * Real.pi * t) - 2) := rfl

/-- Pointwise nonnegativity `0 ≤ mmsSingleF t x v`. -/
theorem mmsSingleF_nonneg (t x v : ℝ) : 0 ≤ mmsSingleF t x v :=
  mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one (2 * x - 2 * Real.pi * t)])

/-- Exact density moment `\rho(t, x) = \sqrt{\pi} - \frac{\sqrt{\pi}}{2} \cos(2x - 2\pi t)`. -/
theorem mmsSingle_va1DRho (t x : ℝ) :
    va1DRho mmsSingleF t x =
      Real.sqrt Real.pi - (Real.sqrt Real.pi / 2) * Real.cos (2 * x - 2 * Real.pi * t) := by
  rw [va1DRho_apply, show (fun v ↦ mmsSingleF t x v) = fun v ↦
      (2 - Real.cos (2 * x - 2 * Real.pi * t)) * Real.exp (-((4 * v - 1) ^ 2 / 4)) from
    funext fun _ ↦ by rw [mmsSingleF_def]; ring, integral_const_mul, integral_mms_gaussian]
  ring

/-- Exact momentum moment `(\rho u)(t, x) = \frac{\sqrt{\pi}}{8} (2 - \cos(2x - 2\pi t))`. -/
theorem mmsSingle_va1DRhoU (t x : ℝ) :
    va1DRhoU mmsSingleF t x =
      (Real.sqrt Real.pi / 8) * (2 - Real.cos (2 * x - 2 * Real.pi * t)) := by
  rw [va1DRhoU_apply, show (fun v ↦ v * mmsSingleF t x v) = fun v ↦
      (2 - Real.cos (2 * x - 2 * Real.pi * t)) * (v * Real.exp (-((4 * v - 1) ^ 2 / 4))) from
    funext fun _ ↦ by rw [mmsSingleF_def]; ring, integral_const_mul, integral_mul_mms_gaussian]
  ring

/-- Exact forced Vlasov equation `f_{,t} + v f_{,x} - E f_{,v} = \psi` for the single-species
manufactured solution. -/
theorem mmsSingle_vlasov_eq (t x v : ℝ) :
    deriv (fun τ ↦ mmsSingleF τ x v) t + v * deriv (fun y ↦ mmsSingleF t y v) x -
        mmsSingleE t x * deriv (fun w ↦ mmsSingleF t x w) v =
      mmsSinglePsi t x v := by
  have hdt : HasDerivAt (fun τ ↦ mmsSingleF τ x v)
      (Real.exp (-((4 * v - 1) ^ 2 / 4)) * (-2 * Real.pi * Real.sin (2 * x - 2 * Real.pi * t))) t :=
    ((((hasDerivAt_id t).const_mul (2 * Real.pi)).const_sub (2 * x)).cos.const_sub 2 |>.const_mul
      (Real.exp (-((4 * v - 1) ^ 2 / 4)))).congr_deriv (by simp; ring)
  have hdx : HasDerivAt (fun y ↦ mmsSingleF t y v)
      (Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 * Real.sin (2 * x - 2 * Real.pi * t))) x :=
    ((((hasDerivAt_id x).const_mul 2).sub_const (2 * Real.pi * t)).cos.const_sub 2 |>.const_mul
      (Real.exp (-((4 * v - 1) ^ 2 / 4)))).congr_deriv (by simp; ring)
  have hdv : HasDerivAt (fun w ↦ mmsSingleF t x w)
      (-2 * (4 * v - 1) * Real.exp (-((4 * v - 1) ^ 2 / 4)) *
        (2 - Real.cos (2 * x - 2 * Real.pi * t))) v := by
    have hpow : HasDerivAt (fun w : ℝ ↦ -((4 * w - 1) ^ 2 / 4)) (-2 * (4 * v - 1)) v :=
      ((((((hasDerivAt_id v).const_mul 4).sub_const 1).pow 2).div_const 4).fun_neg).congr_deriv
        (by simp)
    exact ((hpow.exp).mul_const (2 - Real.cos (2 * x - 2 * Real.pi * t))).congr_deriv (by ring)
  rw [hdt.deriv, hdx.deriv, hdv.deriv, mmsSingleE_def, mmsSinglePsi_def]; ring

/-- Exact Gauss's law `E_{,x} = \sqrt{\pi} - \rho` for the single-species manufactured solution. -/
theorem mmsSingle_gauss_eq (t x : ℝ) :
    deriv (fun y ↦ mmsSingleE t y) x = Real.sqrt Real.pi - va1DRho mmsSingleF t x := by
  have hdx : HasDerivAt (fun y ↦ mmsSingleE t y)
      ((Real.sqrt Real.pi / 2) * Real.cos (2 * x - 2 * Real.pi * t)) x :=
    ((((hasDerivAt_id x).const_mul 2).sub_const (2 * Real.pi * t)).sin.const_mul
      (Real.sqrt Real.pi / 4)).congr_deriv (by simp; ring)
  rw [hdx.deriv, mmsSingle_va1DRho]; ring

/-- Exact forced Ampère equation `E_{,t} - \rho u = S₁` for the single-species manufactured
solution. -/
theorem mmsSingle_ampere_eq (t x : ℝ) :
    deriv (fun τ ↦ mmsSingleE τ x) t - va1DRhoU mmsSingleF t x = mmsSingleS1 t x := by
  have hdt : HasDerivAt (fun τ ↦ mmsSingleE τ x)
      (-(Real.pi * Real.sqrt Real.pi / 2) * Real.cos (2 * x - 2 * Real.pi * t)) t :=
    ((((hasDerivAt_id t).const_mul (2 * Real.pi)).const_sub (2 * x)).sin.const_mul
      (Real.sqrt Real.pi / 4)).congr_deriv (by simp; ring)
  rw [hdt.deriv, mmsSingle_va1DRhoU, mmsSingleS1_def]; ring

/-- Spatial `π`-periodicity (hence `2π`-periodicity) on `[-π, π]` of `mmsSingleF`, `mmsSingleE`,
`mmsSinglePsi`, and `mmsSingleS1`. -/
theorem mmsSingle_periodicity (t v : ℝ) :
    (Function.Periodic (fun x ↦ mmsSingleF t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsSingleE t x) Real.pi ∧
      Function.Periodic (fun x ↦ mmsSinglePsi t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsSingleS1 t x) Real.pi) ∧
    (Function.Periodic (fun x ↦ mmsSingleF t x v) (2 * Real.pi) ∧
      Function.Periodic (fun x ↦ mmsSingleE t x) (2 * Real.pi) ∧
      Function.Periodic (fun x ↦ mmsSinglePsi t x v) (2 * Real.pi) ∧
      Function.Periodic (fun x ↦ mmsSingleS1 t x) (2 * Real.pi)) := by
  have hcos : ∀ x, Real.cos (2 * (x + Real.pi) - 2 * Real.pi * t) =
      Real.cos (2 * x - 2 * Real.pi * t) := fun x ↦ by
    rw [show 2 * (x + Real.pi) - 2 * Real.pi * t =
      (2 * x - 2 * Real.pi * t) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hsin : ∀ x, Real.sin (2 * (x + Real.pi) - 2 * Real.pi * t) =
      Real.sin (2 * x - 2 * Real.pi * t) := fun x ↦ by
    rw [show 2 * (x + Real.pi) - 2 * Real.pi * t =
      (2 * x - 2 * Real.pi * t) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hpi : Function.Periodic (fun x ↦ mmsSingleF t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsSingleE t x) Real.pi ∧
      Function.Periodic (fun x ↦ mmsSinglePsi t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsSingleS1 t x) Real.pi :=
    ⟨fun x ↦ by simp only [mmsSingleF_def, hcos x],
     fun x ↦ by simp only [mmsSingleE_def, hsin x],
     fun x ↦ by simp only [mmsSinglePsi_def, hsin x, hcos x],
     fun x ↦ by simp only [mmsSingleS1_def, hcos x]⟩
  exact ⟨hpi,
    by simpa [mul_comm] using hpi.1.nat_mul 2,
    by simpa [mul_comm] using hpi.2.1.nat_mul 2,
    by simpa [mul_comm] using hpi.2.2.1.nat_mul 2,
    by simpa [mul_comm] using hpi.2.2.2.nat_mul 2⟩

end SingleSpeciesMMS

/-! ### 4. Two-Stream Instability -/

section TwoStreamInstability

/-- Initial two-stream distribution:
`f(0, x, v) = (v^2 / √(8π)) * (2 - cos(x / 2)) * exp(-v^2 / 2)`. -/
def twoStreamF0 (x v : ℝ) : ℝ :=
  (v ^ 2 / Real.sqrt (8 * Real.pi)) * (2 - Real.cos (x / 2)) * Real.exp (-(v ^ 2 / 2))

/-- Explicit defining formula for `twoStreamF0`. -/
theorem twoStreamF0_def (x v : ℝ) :
    twoStreamF0 x v =
      (v ^ 2 / Real.sqrt (8 * Real.pi)) * (2 - Real.cos (x / 2)) * Real.exp (-(v ^ 2 / 2)) := rfl

/-- Initial two-stream electric field:
`E(0, x) = sin(x / 2)`. -/
def twoStreamE0 (x : ℝ) : ℝ := Real.sin (x / 2)

/-- Explicit defining formula for `twoStreamE0`. -/
theorem twoStreamE0_def (x : ℝ) : twoStreamE0 x = Real.sin (x / 2) := rfl

/-- Pointwise nonnegativity `0 ≤ twoStreamF0 x v`. -/
theorem twoStreamF0_nonneg (x v : ℝ) : 0 ≤ twoStreamF0 x v :=
  mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg v) (Real.sqrt_nonneg _))
    (by linarith [Real.cos_le_one (x / 2)])) (Real.exp_pos _).le

/-- Exact initial density `\rho(0, x) = 1 - \frac{1}{2}\cos(x/2)` for `twoStreamF0`. -/
theorem twoStream_va1DRho (x : ℝ) :
    va1DRho (fun _ ↦ twoStreamF0) 0 x = 1 - (1 / 2 : ℝ) * Real.cos (x / 2) := by
  rw [va1DRho_apply, show (fun v ↦ twoStreamF0 x v) = fun v ↦
      ((2 - Real.cos (x / 2)) / Real.sqrt (8 * Real.pi)) * (v ^ 2 * Real.exp (-(v ^ 2 / 2))) from
    funext fun _ ↦ by rw [twoStreamF0_def]; ring]
  have hsqrt8 : Real.sqrt (8 * Real.pi) = 2 * Real.sqrt (2 * Real.pi) := by
    rw [show (8 * Real.pi : ℝ) = 2 ^ 2 * (2 * Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq (by norm_num)]
  have hsqrt_pos : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [integral_const_mul, integral_sq_exp_neg_half_sq, hsqrt8]; field_simp [hsqrt_pos]

/-- Exact initial momentum density `(\rho u)(0, x) = 0` for `twoStreamF0` (`J₀ = 0`). -/
theorem twoStream_va1DRhoU (x : ℝ) : va1DRhoU (fun _ ↦ twoStreamF0) 0 x = 0 := by
  rw [va1DRhoU_apply, show (fun v ↦ v * twoStreamF0 x v) = fun v ↦
      ((2 - Real.cos (x / 2)) / Real.sqrt (8 * Real.pi)) * (v ^ 3 * Real.exp (-(v ^ 2 / 2))) from
    funext fun _ ↦ by rw [twoStreamF0_def]; ring,
    integral_const_mul, odd_integral_zero (fun _ ↦ by ring_nf), mul_zero]

/-- Exact Gauss's law `E_{,x} = 1 - \rho` (`\rho_0 = 1`) for the two-stream initial data. -/
theorem twoStream_gauss_eq (x : ℝ) :
    deriv twoStreamE0 x = 1 - va1DRho (fun _ ↦ twoStreamF0) 0 x := by
  have hdx : HasDerivAt twoStreamE0 ((1 / 2 : ℝ) * Real.cos (x / 2)) x :=
    ((hasDerivAt_id x).div_const 2).sin.congr_deriv (by simp; ring)
  rw [hdx.deriv, twoStream_va1DRho]; ring

/-- Spatial `4π`-periodicity on `[-2π, 2π]` of `twoStreamF0` and `twoStreamE0`. -/
theorem twoStream_periodicity (v : ℝ) :
    Function.Periodic (fun x ↦ twoStreamF0 x v) (4 * Real.pi) ∧
    Function.Periodic twoStreamE0 (4 * Real.pi) := by
  have hcos : ∀ x, Real.cos ((x + 4 * Real.pi) / 2) = Real.cos (x / 2) := fun x ↦ by
    rw [show (x + 4 * Real.pi) / 2 = x / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hsin : ∀ x, Real.sin ((x + 4 * Real.pi) / 2) = Real.sin (x / 2) := fun x ↦ by
    rw [show (x + 4 * Real.pi) / 2 = x / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi]
  exact ⟨fun x ↦ by simp only [twoStreamF0_def, hcos x],
    fun x ↦ by simp only [twoStreamE0_def, hsin x]⟩

/-- Total initial particle integral `\int_{-2\pi}^{2\pi} \rho(0, x)\,dx = 4\pi` (`\rho_0 = 1`). -/
theorem twoStream_particle_integral :
    ∫ x in (-2 * Real.pi)..(2 * Real.pi), va1DRho (fun _ ↦ twoStreamF0) 0 x = 4 * Real.pi := by
  simp_rw [twoStream_va1DRho]
  have hG : ∀ x ∈ [[(-2 * Real.pi), 2 * Real.pi]],
      HasDerivAt (fun y ↦ y - Real.sin (y / 2)) (1 - (1 / 2 : ℝ) * Real.cos (x / 2)) x :=
    fun x _ ↦ ((hasDerivAt_id x).sub ((hasDerivAt_id x).div_const 2).sin).congr_deriv
      (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [show 2 * Real.pi / 2 = Real.pi by ring,
    show -2 * Real.pi / 2 = -Real.pi by ring, Real.sin_neg, Real.sin_pi]
  ring

end TwoStreamInstability

/-! ### 5. Weak & Strong Landau Damping -/

section LandauDamping

/-- Initial Landau damping distribution:
`f(0, x, v) = (1 / √(2π)) * (1 + α cos(k x)) * exp(-v^2 / 2)`. -/
def landauF0 (α k x v : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * (1 + α * Real.cos (k * x)) * Real.exp (-(v ^ 2 / 2))

/-- Explicit defining formula for `landauF0`. -/
theorem landauF0_def (α k x v : ℝ) :
    landauF0 α k x v =
      (1 / Real.sqrt (2 * Real.pi)) * (1 + α * Real.cos (k * x)) * Real.exp (-(v ^ 2 / 2)) := rfl

/-- Initial Landau damping electric field: `E(0, x) = -(α / k) * sin(k x)`. -/
def landauE0 (α k x : ℝ) : ℝ := -(α / k) * Real.sin (k * x)

/-- Explicit defining formula for `landauE0`. -/
theorem landauE0_def (α k x : ℝ) : landauE0 α k x = -(α / k) * Real.sin (k * x) := rfl

/-- Pointwise nonnegativity `0 ≤ landauF0 α k x v` whenever `|α| ≤ 1`. -/
theorem landauF0_nonneg {α : ℝ} (hα : |α| ≤ 1) (k x v : ℝ) : 0 ≤ landauF0 α k x v := by
  rw [landauF0_def]
  have hbound : |α * Real.cos (k * x)| ≤ 1 := by
    rw [abs_mul]
    calc |α| * |Real.cos (k * x)| ≤ 1 * 1 :=
          mul_le_mul hα (Real.abs_cos_le_one (k * x)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact mul_nonneg (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
    (by linarith [(abs_le.mp hbound).1])) (Real.exp_pos _).le

/-- Exact initial density `\rho(0, x) = 1 + \alpha \cos(k x)` for `landauF0`. -/
theorem landau_va1DRho (α k x : ℝ) :
    va1DRho (fun _ ↦ landauF0 α k) 0 x = 1 + α * Real.cos (k * x) := by
  rw [va1DRho_apply, show (fun v ↦ landauF0 α k x v) = fun v ↦
      ((1 + α * Real.cos (k * x)) / Real.sqrt (2 * Real.pi)) * Real.exp (-(v ^ 2 / 2)) from
    funext fun _ ↦ by rw [landauF0_def]; ring]
  have hsqrt_pos : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [integral_const_mul, integral_exp_neg_half_sq]; field_simp [hsqrt_pos]

/-- Exact initial momentum density `(\rho u)(0, x) = 0` for `landauF0` (`J₀ = 0`). -/
theorem landau_va1DRhoU (α k x : ℝ) : va1DRhoU (fun _ ↦ landauF0 α k) 0 x = 0 := by
  rw [va1DRhoU_apply, show (fun v ↦ v * landauF0 α k x v) = fun v ↦
      ((1 + α * Real.cos (k * x)) / Real.sqrt (2 * Real.pi)) * (v * Real.exp (-(v ^ 2 / 2))) from
    funext fun _ ↦ by rw [landauF0_def]; ring,
    integral_const_mul, odd_integral_zero (fun _ ↦ by ring_nf), mul_zero]

/-- Exact Gauss's law `E_{,x} = 1 - \rho` (`\rho_0 = 1`) for Landau damping when `k ≠ 0`. -/
theorem landau_gauss_eq (α : ℝ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) :
    deriv (landauE0 α k) x = 1 - va1DRho (fun _ ↦ landauF0 α k) 0 x := by
  have hdx : HasDerivAt (landauE0 α k) (-α * Real.cos (k * x)) x :=
    (((hasDerivAt_id x).const_mul k).sin.const_mul (-(α / k))).congr_deriv
      (by simp; field_simp [hk])
  rw [hdx.deriv, landau_va1DRho]; ring

/-- Spatial `4π`-periodicity on `[-2π, 2π]` of `landauF0 α (1 / 2)` and `landauE0 α (1 / 2)`. -/
theorem landau_periodicity (α v : ℝ) :
    Function.Periodic (fun x ↦ landauF0 α (1 / 2) x v) (4 * Real.pi) ∧
    Function.Periodic (landauE0 α (1 / 2)) (4 * Real.pi) := by
  have hcos : ∀ x, Real.cos ((1 / 2 : ℝ) * (x + 4 * Real.pi)) = Real.cos ((1 / 2 : ℝ) * x) :=
    fun x ↦ by
      rw [show (1 / 2 : ℝ) * (x + 4 * Real.pi) = (1 / 2 : ℝ) * x + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
  have hsin : ∀ x, Real.sin ((1 / 2 : ℝ) * (x + 4 * Real.pi)) = Real.sin ((1 / 2 : ℝ) * x) :=
    fun x ↦ by
      rw [show (1 / 2 : ℝ) * (x + 4 * Real.pi) = (1 / 2 : ℝ) * x + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
  exact ⟨fun x ↦ by simp only [landauF0_def, hcos x],
    fun x ↦ by simp only [landauE0_def, hsin x]⟩

/-- Total initial particle integral `\int_{-2\pi}^{2\pi} \rho(0, x)\,dx = 4\pi` (`\rho_0 = 1`). -/
theorem landau_particle_integral (α : ℝ) :
    ∫ x in (-2 * Real.pi)..(2 * Real.pi), va1DRho (fun _ ↦ landauF0 α (1 / 2)) 0 x =
      4 * Real.pi := by
  simp_rw [landau_va1DRho]
  have hG : ∀ x ∈ [[(-2 * Real.pi), 2 * Real.pi]],
      HasDerivAt (fun y ↦ y + 2 * α * Real.sin ((1 / 2 : ℝ) * y))
        (1 + α * Real.cos ((1 / 2 : ℝ) * x)) x := fun x _ ↦
    ((hasDerivAt_id x).add
      (((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).sin.const_mul (2 * α))).congr_deriv
      (by simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring,
    show (1 / 2 : ℝ) * (-2 * Real.pi) = -Real.pi by ring, Real.sin_neg, Real.sin_pi]
  ring

/-- Exact initial electric-field $L^2([-2\pi, 2\pi])$ norm for `k = 1 / 2`:
`\sqrt{\int_{-2\pi}^{2\pi} (E_0(x))^2\,dx} = 2 \sqrt{2\pi} |\alpha|`. -/
theorem landauE0_L2_norm (α : ℝ) :
    Real.sqrt (∫ x in (-2 * Real.pi)..(2 * Real.pi), (landauE0 α (1 / 2) x) ^ 2) =
      2 * Real.sqrt (2 * Real.pi) * |α| := by
  have heq : (fun x : ℝ ↦ (landauE0 α (1 / 2) x) ^ 2) =
      fun x ↦ (4 * α ^ 2) * Real.sin (x / 2) ^ 2 := funext fun x ↦ by
    rw [landauE0_def, show (1 / 2 : ℝ) * x = x / 2 by ring]; ring
  have hG : ∀ x ∈ [[(-2 * Real.pi), 2 * Real.pi]],
      HasDerivAt (fun y : ℝ ↦ (y - Real.sin y) / 2) (Real.sin (x / 2) ^ 2) x := fun x _ ↦ by
    refine (((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).div_const 2).congr_deriv ?_
    have h1 := Real.cos_two_mul (x / 2)
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith
  have hint_sin : ∫ x in (-2 * Real.pi)..(2 * Real.pi), Real.sin (x / 2) ^ 2 = 2 * Real.pi := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp [Real.sin_neg]; ring
  rw [heq, intervalIntegral.integral_const_mul, hint_sin]
  have hsq : 4 * α ^ 2 * (2 * Real.pi) = (2 * Real.sqrt (2 * Real.pi) * |α|) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Concrete parameter verification for weak (`\alpha = 0.01`, `k = 0.5`) and strong
(`\alpha = 0.5`, `k = 0.5`) Landau damping. -/
theorem weak_strong_landau_witness (x v : ℝ) :
    (0 ≤ landauF0 0.01 0.5 x v ∧
      deriv (landauE0 0.01 0.5) x = 1 - va1DRho (fun _ ↦ landauF0 0.01 0.5) 0 x ∧
      Real.sqrt (∫ y in (-2 * Real.pi)..(2 * Real.pi), (landauE0 0.01 0.5 y) ^ 2) =
        (1 / 50 : ℝ) * Real.sqrt (2 * Real.pi)) ∧
    (0 ≤ landauF0 0.5 0.5 x v ∧
      deriv (landauE0 0.5 0.5) x = 1 - va1DRho (fun _ ↦ landauF0 0.5 0.5) 0 x ∧
      Real.sqrt (∫ y in (-2 * Real.pi)..(2 * Real.pi), (landauE0 0.5 0.5 y) ^ 2) =
        Real.sqrt (2 * Real.pi)) := by
  have hk : (0.5 : ℝ) = 1 / 2 := by norm_num
  refine ⟨⟨landauF0_nonneg (by norm_num) 0.5 x v,
    landau_gauss_eq 0.01 (by norm_num) x, ?_⟩,
    ⟨landauF0_nonneg (by norm_num) 0.5 x v,
    landau_gauss_eq 0.5 (by norm_num) x, ?_⟩⟩
  · rw [hk, landauE0_L2_norm]; norm_num; ring
  · rw [hk, landauE0_L2_norm]; norm_num; ring

end LandauDamping

end Papers.arxiv_2609_32206

end
