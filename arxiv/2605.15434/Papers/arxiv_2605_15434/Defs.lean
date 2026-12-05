module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.Preliminaries
public import PaperLib.NumberTheory.ArithmeticFunction.ReciprocalDivisorMoment
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.ZetaValues

/-!
# Shared Local-Density, Singular-Series, and Error Definitions

This module defines the local $p$-adic and Archimedean densities, the singular series Euler product,
the real dilogarithm wrapper on `TauCeti.Polylog.polylog 2`, and the near-square error term
$E(h, N)$ for Chapman and Mudgal's paper *Counting solutions to the quadratic determinant equation*
(`arXiv:2605.15434v1`), under standard Lean axioms.

## Main declarations

- `pAdicQuadDetCount`, `pAdicSolCount`, `pAdicQuadDetCount_eq_pAdicSolCount`: solution counts modulo
  $p^k$ for $x_1 x_4 - x_2 x_3 \equiv h \pmod{p^k}$ and $x_1 x_2 + x_3 x_4 \equiv h \pmod{p^k}$.
- `sigmaP`, `singularSeries`: local $p$-adic density $\sigma_p(h)$ and singular series
  $\mathfrak{S}_h = \prod_p \sigma_p(h)$.
- `addRealDensity`, `addRealDensityApprox`, `addRealDensityTrunc`: additive Archimedean density
  $J(\lambda)$ and its $\eta$-smoothed and $\eta$-truncated approximations.
- `diffRealDensity`, `diffRealDensityApprox`, `diffRealDensityTrunc`: difference Archimedean density
  $K(\lambda)$ and its $\eta$-smoothed and $\eta$-truncated approximations.
- `sigmaInfApprox`, `sigmaInf`: full Archimedean density $\sigma_\infty(\lambda)$ on $[-1, 1]^4$.
- `realDilog`: real dilogarithm $\mathrm{Li}_2(x) = \mathrm{Re}\,\mathrm{Li}_2(x)$ via
  `TauCeti.Polylog.polylog 2`.
- `quadDetError`: near-square asymptotic remainder
  $E(h, N) = T(h, N) - (8 \zeta(2)^{-1} - 4) N^2 \sum_{d \mid h} d^{-1}$.

## Source correspondence

Corresponds to `QuadraticDeterminantPaper_arXiv.tex`
(`arXiv:2605.15434v1`):

- Section 1 (Introduction): `pAdicQuadDetCount`, `sigmaP`, `singularSeries`, `sigmaInfApprox`,
  `sigmaInf`, `quadDetError`.
- Section 3 (`\eqref{eqn3.7}`): `addRealDensity`, `volume_real_Ioc_inter_sub_Ioc`.
- Section 4 (`\eqref{eqn4.4}`): `diffRealDensity`, `volume_real_Icc_inter_Icc`.
- Section 5 (`\eqref{eqn5.4}` and Subsections 5.1–5.3): `pAdicSolCount`,
  `pAdicQuadDetCount_eq_pAdicSolCount`, `addRealDensityApprox`, `addRealDensityTrunc`,
  `diffRealDensityApprox`, `diffRealDensityTrunc`, `realDilog`.
-/

public section

namespace Papers.arxiv_2605_15434

open MeasureTheory Set Filter
open scoped Topology

/-! ### Riemann Zeta(2) Real-Part API -/

/-- Closed-form value $\mathrm{Re}\,\zeta(2) = \pi^2 / 6$. -/
theorem re_riemannZeta_two : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  have hzeta : riemannZeta 2 = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one (by decide : 1 < 2)]
    have hsum : HasSum (fun n : ℕ ↦ ((1 / (n : ℝ) ^ 2 : ℝ) : ℂ)) ((Real.pi ^ 2 / 6 : ℝ) : ℂ) :=
      Complex.hasSum_ofReal.mpr hasSum_zeta_two
    have hcongr : (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ 2) =
        fun n : ℕ ↦ ((1 / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      ext n
      push_cast
      rfl
    rw [hcongr]
    exact hsum.tsum_eq
  rw [hzeta, Complex.ofReal_re]

/-- Strict positivity $0 < \mathrm{Re}\,\zeta(2)$. -/
theorem re_riemannZeta_two_pos : 0 < (riemannZeta 2).re := by
  rw [re_riemannZeta_two]
  positivity

/-- Reciprocal identity $(\mathrm{Re}\,\zeta(2))^{-1} = 6 / \pi^2$. -/
theorem re_riemannZeta_two_inv : (riemannZeta 2).re⁻¹ = 6 / Real.pi ^ 2 := by
  rw [re_riemannZeta_two]
  ring

/-! ### Local p-Adic Counts and Singular Series -/

/-- Number of solutions $(x_1, x_2, x_3, x_4) \in (\mathbb{Z}/p^k\mathbb{Z})^4$ to the congruence
$x_1 x_4 - x_2 x_3 \equiv h \pmod{p^k}$ when $p^k \ne 0$ (and $0$ otherwise). -/
def pAdicQuadDetCount (p k : ℕ) (h : ℤ) : ℕ :=
  if hpk : p ^ k = 0 then 0 else by
    have : NeZero (p ^ k) := ⟨hpk⟩
    classical
    exact ((Finset.univ :
      Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))).filter
        (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = (h : ZMod (p ^ k)))).card

/-- Definitional unfolding of `pAdicQuadDetCount`. -/
theorem pAdicQuadDetCount_def (p k : ℕ) (h : ℤ) :
    pAdicQuadDetCount p k h =
      if hpk : p ^ k = 0 then 0 else by
        have : NeZero (p ^ k) := ⟨hpk⟩
        classical
        exact ((Finset.univ :
          Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))).filter
            (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = (h : ZMod (p ^ k)))).card := by rfl

/-- Card characterization of `pAdicQuadDetCount` when `NeZero (p ^ k)`. -/
theorem pAdicQuadDetCount_eq_card (p k : ℕ) [NeZero (p ^ k)] (h : ℤ) :
    pAdicQuadDetCount p k h = by
      classical
      exact ((Finset.univ :
        Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))).filter
          (fun x ↦ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = (h : ZMod (p ^ k)))).card := by
  rw [pAdicQuadDetCount_def]
  split_ifs with hpk
  · exact False.elim (NeZero.ne (p ^ k) hpk)
  · rfl

/-- Number of solutions $(x_1, x_2, x_3, x_4) \in (\mathbb{Z}/p^k\mathbb{Z})^4$ to the congruence
$x_1 x_2 + x_3 x_4 \equiv h \pmod{p^k}$ when $p^k \ne 0$ (and $0$ otherwise). -/
def pAdicSolCount (p k : ℕ) (h : ℤ) : ℕ :=
  if hpk : p ^ k = 0 then 0 else by
    have : NeZero (p ^ k) := ⟨hpk⟩
    classical
    exact ((Finset.univ :
      Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))).filter
        (fun x ↦ x.1 * x.2.1 + x.2.2.1 * x.2.2.2 = (h : ZMod (p ^ k)))).card

/-- Definitional unfolding of `pAdicSolCount`. -/
theorem pAdicSolCount_def (p k : ℕ) (h : ℤ) :
    pAdicSolCount p k h =
      if hpk : p ^ k = 0 then 0 else by
        have : NeZero (p ^ k) := ⟨hpk⟩
        classical
        exact ((Finset.univ :
          Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))).filter
            (fun x ↦ x.1 * x.2.1 + x.2.2.1 * x.2.2.2 = (h : ZMod (p ^ k)))).card := by rfl

/-- Card characterization of `pAdicSolCount` when `NeZero (p ^ k)`. -/
theorem pAdicSolCount_eq_card (p k : ℕ) [NeZero (p ^ k)] (h : ℤ) :
    pAdicSolCount p k h = by
      classical
      exact ((Finset.univ :
        Finset (ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k) × ZMod (p ^ k))).filter
          (fun x ↦ x.1 * x.2.1 + x.2.2.1 * x.2.2.2 = (h : ZMod (p ^ k)))).card := by
  rw [pAdicSolCount_def]
  split_ifs with hpk
  · exact False.elim (NeZero.ne (p ^ k) hpk)
  · rfl

/-- Exact equality between the determinant congruence count $x_1 x_4 - x_2 x_3 \equiv h$ and the
additive congruence count $x_1 x_2 + x_3 x_4 \equiv h$ modulo $p^k$. -/
@[simp, grind =]
theorem pAdicQuadDetCount_eq_pAdicSolCount (p k : ℕ) (h : ℤ) :
    pAdicQuadDetCount p k h = pAdicSolCount p k h := by
  rw [pAdicQuadDetCount_def, pAdicSolCount_def]
  split_ifs with hpk
  · rfl
  · have : NeZero (p ^ k) := ⟨hpk⟩
    classical
    refine Finset.card_bij (fun x _ ↦ (x.1, x.2.2.2, -x.2.1, x.2.2.1))
      (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_) (fun y hy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      linear_combination hx
    · rcases x₁ with ⟨a₁, b₁, c₁, d₁⟩
      rcases x₂ with ⟨a₂, b₂, c₂, d₂⟩
      simp only [Prod.mk.injEq, neg_inj] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · rcases y with ⟨y₁, y₂, y₃, y₄⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(y₁, -y₃, y₄, y₂), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      linear_combination hy

/-- Local $p$-adic density $\sigma_p(h) = \lim_{k \to \infty} p^{-3k} N_{p,k}(h)$. -/
noncomputable def sigmaP (p : ℕ) (h : ℤ) : ℝ :=
  Filter.limUnder Filter.atTop (fun k : ℕ ↦ (pAdicSolCount p k h : ℝ) / (p : ℝ) ^ (3 * k))

/-- Definitional unfolding of `sigmaP`. -/
theorem sigmaP_def (p : ℕ) (h : ℤ) :
    sigmaP p h = Filter.limUnder Filter.atTop
      (fun k : ℕ ↦ (pAdicSolCount p k h : ℝ) / (p : ℝ) ^ (3 * k)) := by rfl

/-- Singular series $\mathfrak{S}_h = \prod_p \sigma_p(h)$ over all primes $p$. -/
noncomputable def singularSeries (h : ℤ) : ℝ :=
  ∏' p : Nat.Primes, sigmaP (p : ℕ) h

/-- Definitional unfolding of `singularSeries`. -/
theorem singularSeries_def (h : ℤ) :
    singularSeries h = ∏' p : Nat.Primes, sigmaP (p : ℕ) h := by rfl

/-! ### Archimedean Densities, Dilogarithm, and Error Term -/

/-- Real density $J(\lambda)$ for additive-type solutions $x_1 x_4 + x_2 x_3 = h$. -/
noncomputable def addRealDensity (lam : ℝ) : ℝ :=
  ∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1,
    (MeasureTheory.volume.real
      (Set.Ioc (0 : ℝ) β ∩ ((fun x ↦ lam - x) '' Set.Ioc (0 : ℝ) α))) / (α * β)

/-- Definitional unfolding of `addRealDensity`. -/
theorem addRealDensity_def (lam : ℝ) :
    addRealDensity lam =
      ∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1,
        (MeasureTheory.volume.real
          (Set.Ioc (0 : ℝ) β ∩ ((fun x ↦ lam - x) '' Set.Ioc (0 : ℝ) α))) / (α * β) := by rfl

/-- Smoothed $\eta$-approximation $J_\eta(\lambda)$ to the additive real density on $(0, 1)^4$. -/
noncomputable def addRealDensityApprox (lam eta : ℝ) : ℝ :=
  (2 * eta)⁻¹ * ∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
    if |x 0 * x 3 + x 1 * x 2 - lam| < eta then (1 : ℝ) else 0

/-- Definitional unfolding of `addRealDensityApprox`. -/
theorem addRealDensityApprox_def (lam eta : ℝ) :
    addRealDensityApprox lam eta =
      (2 * eta)⁻¹ * ∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
        if |x 0 * x 3 + x 1 * x 2 - lam| < eta then (1 : ℝ) else 0 := by rfl

/-- Truncated additive real density $\widetilde{J}_\eta(\lambda)$ on $(\eta, 1)^2$. -/
noncomputable def addRealDensityTrunc (lam eta : ℝ) : ℝ :=
  ∫ α in Set.Ioo eta 1, ∫ β in Set.Ioo eta 1,
    (MeasureTheory.volume.real
      (Set.Ioc (0 : ℝ) β ∩ ((fun x ↦ lam - x) '' Set.Ioc (0 : ℝ) α))) / (α * β)

/-- Definitional unfolding of `addRealDensityTrunc`. -/
theorem addRealDensityTrunc_def (lam eta : ℝ) :
    addRealDensityTrunc lam eta =
      ∫ α in Set.Ioo eta 1, ∫ β in Set.Ioo eta 1,
        (MeasureTheory.volume.real
          (Set.Ioc (0 : ℝ) β ∩ ((fun x ↦ lam - x) '' Set.Ioc (0 : ℝ) α))) / (α * β) := by rfl

/-- Real density $K(\lambda)$ for difference-type solutions $x_1 x_4 - x_2 x_3 = h$. -/
noncomputable def diffRealDensity (lam : ℝ) : ℝ :=
  ∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1,
    (MeasureTheory.volume.real (Set.Icc lam (β + lam) ∩ Set.Icc (0 : ℝ) α)) / (α * β)

/-- Definitional unfolding of `diffRealDensity`. -/
theorem diffRealDensity_def (lam : ℝ) :
    diffRealDensity lam =
      ∫ α in Set.Ioo (0 : ℝ) 1, ∫ β in Set.Ioo (0 : ℝ) 1,
        (MeasureTheory.volume.real (Set.Icc lam (β + lam) ∩ Set.Icc (0 : ℝ) α)) / (α * β) := by rfl

/-- Smoothed $\eta$-approximation $K_\eta(\lambda)$ to the difference real density on $(0, 1)^4$. -/
noncomputable def diffRealDensityApprox (lam eta : ℝ) : ℝ :=
  (2 * eta)⁻¹ * ∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
    if |x 0 * x 3 - x 1 * x 2 - lam| < eta then (1 : ℝ) else 0

/-- Definitional unfolding of `diffRealDensityApprox`. -/
theorem diffRealDensityApprox_def (lam eta : ℝ) :
    diffRealDensityApprox lam eta =
      (2 * eta)⁻¹ * ∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Ioo (0 : ℝ) 1),
        if |x 0 * x 3 - x 1 * x 2 - lam| < eta then (1 : ℝ) else 0 := by rfl

/-- Truncated difference real density $\widetilde{K}_\eta(\lambda)$ on $(\eta, 1)^2$. -/
noncomputable def diffRealDensityTrunc (lam eta : ℝ) : ℝ :=
  ∫ α in Set.Ioo eta 1, ∫ β in Set.Ioo eta 1,
    (MeasureTheory.volume.real (Set.Icc lam (β + lam) ∩ Set.Icc (0 : ℝ) α)) / (α * β)

/-- Definitional unfolding of `diffRealDensityTrunc`. -/
theorem diffRealDensityTrunc_def (lam eta : ℝ) :
    diffRealDensityTrunc lam eta =
      ∫ α in Set.Ioo eta 1, ∫ β in Set.Ioo eta 1,
        (MeasureTheory.volume.real (Set.Icc lam (β + lam) ∩ Set.Icc (0 : ℝ) α)) / (α * β) := by rfl

/-- Smoothed $\eta$-approximation to the full Archimedean density $\sigma_\infty(\lambda)$ on
$[-1, 1]^4$. -/
noncomputable def sigmaInfApprox (lam eta : ℝ) : ℝ :=
  (2 * eta)⁻¹ * ∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Icc (-1 : ℝ) 1),
    if |x 0 * x 3 - x 1 * x 2 - lam| < eta then (1 : ℝ) else 0

/-- Definitional unfolding of `sigmaInfApprox`. -/
theorem sigmaInfApprox_def (lam eta : ℝ) :
    sigmaInfApprox lam eta =
      (2 * eta)⁻¹ * ∫ x in Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Icc (-1 : ℝ) 1),
        if |x 0 * x 3 - x 1 * x 2 - lam| < eta then (1 : ℝ) else 0 := by rfl

/-- Full Archimedean density $\sigma_\infty(\lambda)$ as $\eta \to 0^+$. -/
noncomputable def sigmaInf (lam : ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (sigmaInfApprox lam)

/-- Definitional unfolding of `sigmaInf`. -/
theorem sigmaInf_def (lam : ℝ) :
    sigmaInf lam = Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) (sigmaInfApprox lam) := by rfl

/-- Real dilogarithm $\mathrm{Li}_2(x) = \mathrm{Re}\,\mathrm{Li}_2(x)$ via
`TauCeti.Polylog.polylog 2`. -/
noncomputable def realDilog (x : ℝ) : ℝ :=
  (TauCeti.Polylog.polylog 2 (x : ℂ)).re

/-- Definitional unfolding of `realDilog`. -/
theorem realDilog_def (x : ℝ) :
    realDilog x = (TauCeti.Polylog.polylog 2 (x : ℂ)).re := by rfl

/-- Near-square asymptotic remainder
$E(h, N) = T(h, N) - (8 \zeta(2)^{-1} - 4) N^2 \sum_{d \mid h} d^{-1}$. -/
noncomputable def quadDetError (h N : ℕ) : ℝ :=
  (solCount h N : ℝ) - (8 * (riemannZeta 2).re⁻¹ - 4) * (N : ℝ) ^ 2 * Nat.reciprocalDivisorSum h

/-- Definitional unfolding of `quadDetError`. -/
theorem quadDetError_def (h N : ℕ) :
    quadDetError h N =
      (solCount h N : ℝ) -
        (8 * (riemannZeta 2).re⁻¹ - 4) * (N : ℝ) ^ 2 * Nat.reciprocalDivisorSum h := by rfl

/-- Closed-form Lebesgue measure of $(0, \beta] \cap (\lambda - (0, \alpha])$. -/
theorem volume_real_Ioc_inter_sub_Ioc (α β lam : ℝ) :
    MeasureTheory.volume.real
        (Set.Ioc (0 : ℝ) β ∩ ((fun x ↦ lam - x) '' Set.Ioc (0 : ℝ) α)) =
      max 0 (min β lam - max 0 (lam - α)) := by
  by_cases hα : α ≤ 0
  · have hmax : min β lam ≤ max 0 (lam - α) :=
      le_trans (min_le_right β lam) (le_trans (by linarith) (le_max_right 0 (lam - α)))
    simp [Set.Ioc_eq_empty (not_lt.mpr hα), sub_nonpos.mpr hmax]
  push Not at hα
  have him : (fun x : ℝ ↦ lam - x) '' Set.Ioc (0 : ℝ) α = Set.Ico (lam - α) lam := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioc, Set.mem_Ico]
    exact ⟨fun ⟨x, ⟨hx0, hxα⟩, hxy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨lam - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [him]
  set L : ℝ := max 0 (lam - α)
  set R : ℝ := min β lam
  have hsub1 : Set.Ioo L R ⊆ Set.Ioc (0 : ℝ) β ∩ Set.Ico (lam - α) lam := fun y hy ↦
    ⟨⟨lt_of_le_of_lt (le_max_left 0 (lam - α)) hy.1, le_trans hy.2.le (min_le_left β lam)⟩,
      ⟨le_trans (le_max_right 0 (lam - α)) hy.1.le, lt_of_lt_of_le hy.2 (min_le_right β lam)⟩⟩
  have hsub2 : Set.Ioc (0 : ℝ) β ∩ Set.Ico (lam - α) lam ⊆ Set.Icc L R :=
    fun y ⟨⟨hy0, hyβ⟩, ⟨hy1, hy2⟩⟩ ↦ ⟨max_le hy0.le hy1, le_min hyβ hy2.le⟩
  have hvol : MeasureTheory.volume (Set.Ioc (0 : ℝ) β ∩ Set.Ico (lam - α) lam) =
      ENNReal.ofReal (R - L) :=
    le_antisymm ((measure_mono hsub2).trans_eq Real.volume_Icc)
      ((Real.volume_Ioo (a := L) (b := R)).symm.trans_le (measure_mono hsub1))
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal', max_comm _ 0]

/-- Closed-form Lebesgue measure of $[\lambda, \beta + \lambda] \cap [0, \alpha]$. -/
theorem volume_real_Icc_inter_Icc (α β lam : ℝ) :
    MeasureTheory.volume.real (Set.Icc lam (β + lam) ∩ Set.Icc (0 : ℝ) α) =
      max 0 (min α (β + lam) - max 0 lam) := by
  rw [Set.Icc_inter_Icc, MeasureTheory.measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal',
    max_comm lam 0, min_comm (β + lam) α, max_comm _ 0]

end Papers.arxiv_2605_15434
