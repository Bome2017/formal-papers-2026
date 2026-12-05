module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
E. Yu. Panov, "On a multi-phase Stefan problem in the half-line with different boundary conditions
at the fixed boundary", arXiv:2608.10732, https://arxiv.org/abs/2608.10732. Original paper
copyright (c) 2026 E. Yu. Panov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2608_10732.DirichletDependence
public import Papers.arxiv_2608_10732.NeumannPotential

import Mathlib.Topology.Order.IntermediateValue

/-!
# Dirichlet-to-Neumann Map, Existence and Uniqueness for the Stefan–Neumann Problem, and Example 2.1

Formalizes the remainder of Section 2 of `EPanov1.tex` (`arXiv:2608.10732`): the phasewise and
global Dirichlet-to-Neumann maps (`\eqref{dnn}`, `\eqref{dn0}`, `\eqref{mapDN}`), the
Neumann-to-Dirichlet map (`\eqref{conn}`), continuous dependence of the Neumann minimizer on the
boundary flux, `Lemma 2.1`, `Theorem 2.1`, and `Example 2.1`
(finite threshold supremum `\gamma_\infty = 2 / \sqrt{\pi} < +\infty`).

## Main declarations

- `Papers.arxiv_2608_10732.dirichletToNeumannPhase`,
  `Papers.arxiv_2608_10732.neumannToDirichletPhase`: phasewise Dirichlet-to-Neumann
  (`\Phi^{DN}_n`) and Neumann-to-Dirichlet (`\Phi^{ND}_n`) mappings (`\eqref{dnn}`, `\eqref{dn0}`,
  `\eqref{conn}`).
- `Papers.arxiv_2608_10732.neumannMinimizer_neg_dirichletToNeumannPhase`,
  `Papers.arxiv_2608_10732.neumannToDirichletPhase_dirichletToNeumannPhase`,
  `Papers.arxiv_2608_10732.dirichletSolution_isSelfSimilarNeumannSol`: exact correspondence
  between Dirichlet and Neumann minimizers and self-similar solutions.
- `Papers.arxiv_2608_10732.continuousOn_neumannMinimizer`,
  `Papers.arxiv_2608_10732.continuousOn_neumannToDirichletPhase`: continuity of
  `s ↦ neumannMinimizer p n (-s)` and `neumannToDirichletPhase p n` on `(0, +∞)`.
- `Papers.arxiv_2608_10732.continuousOn_dirichletToNeumannPhase`,
  `Papers.arxiv_2608_10732.dirichletToNeumannPhase_u_succ`,
  `Papers.arxiv_2608_10732.tendsto_dirichletToNeumannPhase_right_u`,
  `Papers.arxiv_2608_10732.strictMonoOn_dirichletToNeumannPhase`,
  `Papers.arxiv_2608_10732.neumannThreshold_strictMono`: `Lemma 2.1`.
- `Papers.arxiv_2608_10732.dirichletToNeumann`,
  `Papers.arxiv_2608_10732.neumannThresholdSup`,
  `Papers.arxiv_2608_10732.continuousOn_dirichletToNeumann`,
  `Papers.arxiv_2608_10732.strictMonoOn_dirichletToNeumann`,
  `Papers.arxiv_2608_10732.tendsto_dirichletToNeumann_right_u0`,
  `Papers.arxiv_2608_10732.tendsto_dirichletToNeumann_atTop`: global Dirichlet-to-Neumann map
  `\Phi^{DN}` (`\eqref{mapDN}`) and threshold supremum `\gamma_\infty`.
- `Papers.arxiv_2608_10732.existsUnique_selfSimilarNeumannSol`,
  `Papers.arxiv_2608_10732.selfSimilarNeumannSol_type_bounds`,
  `Papers.arxiv_2608_10732.neumann_flux_lt_thresholdSup_of_sol`: `Theorem 2.1`.
- `Papers.arxiv_2608_10732.example21Params`,
  `Papers.arxiv_2608_10732.neumannThreshold_example21Params`,
  `Papers.arxiv_2608_10732.neumannThresholdSup_example21Params`: `Example 2.1` with repaired
  diffusivity `a_i ≡ 1`, `u_i = i`, `k_i = 2^{-i}`, `d_i ≡ 0`.

## Source correspondence (`EPanov1.tex`, `arXiv:2608.10732`)

- Section 2, Eqs. `\eqref{conn}`, `\eqref{dnn}`, `\eqref{dn0}`: `dirichletToNeumannPhase`,
  `neumannToDirichletPhase`.
- Section 2, `Lemma 2.1`: `continuousOn_dirichletToNeumannPhase`,
  `dirichletToNeumannPhase_u_succ`, `tendsto_dirichletToNeumannPhase_right_u`,
  `strictMonoOn_dirichletToNeumannPhase`, `neumannThreshold_strictMono`.
- Section 2, Eq. `\eqref{mapDN}` and `Theorem 2.1`: `dirichletToNeumann`,
  `neumannThresholdSup`, `existsUnique_selfSimilarNeumannSol`,
  `neumann_flux_lt_thresholdSup_of_sol`.
- Section 2, `Example 2.1`: `example21Params`, `neumannThreshold_example21Params`,
  `neumannThresholdSup_example21Params`.

## Formalization Notes

In `Example 2.1` (`EPanov1.tex`), `a_i ≡ 0` is a typographical misprint for `a_i ≡ 1` (since
`a_i > 0` in `StefanParams` and `F(\xi / a_i) = F(\xi)` is used in the example); see
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_10732

/-! ### Phasewise Dirichlet-to-Neumann and Neumann-to-Dirichlet mappings -/

/-- Phasewise Dirichlet-to-Neumann mapping `\Phi^{DN}_n(r)` (`EPanov1.tex` `\eqref{dnn}`,
`\eqref{dn0}`) sending `r ∈ (u_n, u_{n+1}]` to the boundary heat flux `-k_n u'(0)`. -/
def dirichletToNeumannPhase (p : StefanParams) (n : ℕ) (r : ℝ) : ℝ :=
  match n with
  | 0 => p.k 0 * (r - p.u 0) / (p.a 0 * Real.sqrt Real.pi)
  | m + 1 =>
    p.k (m + 1) * (r - p.u (m + 1)) /
      (p.a (m + 1) * Real.sqrt Real.pi *
        stefanF (dirichletMinimizer p (m + 1) r ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)))

@[simp]
theorem dirichletToNeumannPhase_zero (p : StefanParams) (r : ℝ) :
    dirichletToNeumannPhase p 0 r = p.k 0 * (r - p.u 0) / (p.a 0 * Real.sqrt Real.pi) := rfl

theorem dirichletToNeumannPhase_succ (p : StefanParams) (m : ℕ) (r : ℝ) :
    dirichletToNeumannPhase p (m + 1) r =
      p.k (m + 1) * (r - p.u (m + 1)) /
        (p.a (m + 1) * Real.sqrt Real.pi *
          stefanF (dirichletMinimizer p (m + 1) r ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) := rfl

/-- Positivity `0 < dirichletToNeumannPhase p n r` whenever `p.u n < r`. -/
theorem dirichletToNeumannPhase_pos (p : StefanParams) (n : ℕ) {r : ℝ} (hr : p.u n < r) :
    0 < dirichletToNeumannPhase p n r := by
  cases n with
  | zero =>
    rw [dirichletToNeumannPhase_zero]
    exact div_pos (mul_pos (p.k_pos 0) (sub_pos.mpr hr))
      (mul_pos (p.a_pos 0) (Real.sqrt_pos.mpr Real.pi_pos))
  | succ m =>
    rw [dirichletToNeumannPhase_succ]
    refine div_pos (mul_pos (p.k_pos (m + 1)) (sub_pos.mpr hr))
      (mul_pos (mul_pos (p.a_pos (m + 1)) (Real.sqrt_pos.mpr Real.pi_pos)) ?_)
    exact stefanF_pos (div_pos
      ((dirichletMinimizer_mem_stefanCone p (m + 1) r).2 _) (p.a_pos (m + 1)))

/-- Phasewise Neumann-to-Dirichlet mapping `\Phi^{ND}_n(s)` (`EPanov1.tex` `\eqref{conn}`) sending
`s = -b_N > 0` to the boundary temperature `u(0)`. -/
def neumannToDirichletPhase (p : StefanParams) (n : ℕ) (s : ℝ) : ℝ :=
  match n with
  | 0 => p.u 0 + p.a 0 * s * Real.sqrt Real.pi / p.k 0
  | m + 1 =>
    p.u (m + 1) +
      p.a (m + 1) * s * Real.sqrt Real.pi *
        stefanF (neumannMinimizer p (m + 1) (-s) ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) /
        p.k (m + 1)

@[simp]
theorem neumannToDirichletPhase_zero (p : StefanParams) (s : ℝ) :
    neumannToDirichletPhase p 0 s = p.u 0 + p.a 0 * s * Real.sqrt Real.pi / p.k 0 := rfl

theorem neumannToDirichletPhase_succ (p : StefanParams) (m : ℕ) (s : ℝ) :
    neumannToDirichletPhase p (m + 1) s =
      p.u (m + 1) +
        p.a (m + 1) * s * Real.sqrt Real.pi *
          stefanF (neumannMinimizer p (m + 1) (-s) ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) /
          p.k (m + 1) := rfl

/-- At `s = neumannThreshold p (m + 1)`, `neumannToDirichletPhase p (m + 1)` equals `p.u (m + 1)`.
-/
theorem neumannToDirichletPhase_threshold (p : StefanParams) (m : ℕ) :
    neumannToDirichletPhase p (m + 1) (neumannThreshold p (m + 1)) = p.u (m + 1) := by
  have hbN : -neumannThreshold p (m + 1) < 0 :=
    neg_lt_zero.mpr (neumannThreshold_pos p (Nat.succ_pos m))
  have hlast : neumannMinimizer p (m + 1) (-neumannThreshold p (m + 1))
      ⟨m, Nat.lt_succ_self m⟩ = 0 :=
    (neumannMinimizer_last_eq_zero_iff p m hbN).mpr (by simp)
  rw [neumannToDirichletPhase_succ, hlast, zero_div, stefanF_zero]
  ring

/-- `selfSimilarNeumannTemp` evaluated at `neumannMinimizer p n (-s)` and `-s` coincides with
`selfSimilarTemp` at Dirichlet boundary temperature `neumannToDirichletPhase p n s`. -/
theorem selfSimilarNeumannTemp_minimizer_eq (p : StefanParams) (n : ℕ) (s x : ℝ) :
    selfSimilarNeumannTemp p n (neumannMinimizer p n (-s)) (-s) x =
      selfSimilarTemp p n (neumannMinimizer p n (-s)) (neumannToDirichletPhase p n s) x := by
  rw [selfSimilarNeumannTemp_eq]
  cases n with
  | zero =>
    rw [neumannToDirichletPhase_zero]
    congr 1
    ring
  | succ m =>
    rw [neumannToDirichletPhase_succ]
    congr 1
    ring

/-! ### Bridge between Dirichlet and Neumann minimizers -/

private lemma isMinOn_neumannPotential_of_jumpEqs_zero (p : StefanParams) (n : ℕ) {bN : ℝ}
    (hbN : bN ≤ 0) {ξ : Fin n → ℝ} (hξ : ξ ∈ nonnegStefanCone n)
    (hjump : ∀ j : Fin n, neumannJumpEqs p n bN ξ j = 0) :
    IsMinOn (neumannPotential p n bN) (nonnegStefanCone n) ξ := by
  intro η hη
  let φ : ℝ → ℝ := fun t ↦ neumannPotential p n bN (ξ + t • (η - ξ))
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ξ + t • (η - ξ) ∈ nonnegStefanCone n := by
    rintro t ⟨ht0, ht1⟩
    have hcomb : ξ + t • (η - ξ) = (1 - t) • ξ + t • η := by
      ext i; simp [smul_eq_mul]; ring
    rw [hcomb]
    exact convex_nonnegStefanCone n hξ hη (sub_nonneg.mpr ht1) ht0 (by ring)
  have hconv : ConvexOn ℝ (Set.Icc 0 1) φ := by
    refine ⟨convex_Icc 0 1, ?_⟩
    rintro t₁ ht₁ t₂ ht₂ a b ha hb hab
    have harg : ξ + (a • t₁ + b • t₂) • (η - ξ) =
        a • (ξ + t₁ • (η - ξ)) + b • (ξ + t₂ • (η - ξ)) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc ξ i + (a * t₁ + b * t₂) * (η i - ξ i)
          = (a + b) * ξ i + (a * t₁ + b * t₂) * (η i - ξ i) := by rw [hab, one_mul]
        _ = a * (ξ i + t₁ * (η i - ξ i)) + b * (ξ i + t₂ * (η i - ξ i)) := by ring
    dsimp only [φ]
    rw [harg]
    exact (convexOn_neumannPotential p n hbN).2 (hseg t₁ ht₁) (hseg t₂ ht₂) ha hb hab
  have hd0 : HasDerivAt φ 0 0 := by
    have h := hasDerivAt_neumannPotential_line_of_mem_decreasingCone p n bN hξ.1 (η - ξ)
    have hzero : (∑ j : Fin n, neumannJumpEqs p n bN ξ j * (η - ξ) j) = 0 := by
      simp [hjump]
    rwa [hzero] at h
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (φ (0 + t) - φ 0) ≤ φ 1 - φ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hc := hconv.2 h0_mem h1_mem (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1.le (by ring)
    have harg : (1 - t) • (0 : ℝ) + t • (1 : ℝ) = t := by simp [smul_eq_mul]
    rw [harg] at hc
    simp only [zero_add, smul_eq_mul] at hc ⊢
    have hdiff : φ t - φ 0 ≤ t * (φ 1 - φ 0) := by linarith
    calc t⁻¹ * (φ t - φ 0) ≤ t⁻¹ * (t * (φ 1 - φ 0)) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.1.le)
      _ = φ 1 - φ 0 := by field_simp [ht.1.ne']
  have hle : 0 ≤ φ 1 - φ 0 := le_of_tendsto hd0.tendsto_slope_zero_right hslope_le
  have h0_eq : φ 0 = neumannPotential p n bN ξ := by simp [φ]
  have h1_eq : φ 1 = neumannPotential p n bN η := by simp [φ]
  change neumannPotential p n bN ξ ≤ neumannPotential p n bN η
  linarith

/-- For `p.u n < r` and `s = dirichletToNeumannPhase p n r`, `neumannMinimizer p n (-s)` coincides
with `dirichletMinimizer p n r`. -/
theorem neumannMinimizer_neg_dirichletToNeumannPhase (p : StefanParams) (n : ℕ) {r : ℝ}
    (hr : p.u n < r) :
    neumannMinimizer p n (-dirichletToNeumannPhase p n r) = dirichletMinimizer p n r := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    set s := dirichletToNeumannPhase p (m + 1) r
    have hs : 0 < s := dirichletToNeumannPhase_pos p (m + 1) hr
    set ξ := dirichletMinimizer p (m + 1) r
    have hξ : ξ ∈ stefanCone (m + 1) := dirichletMinimizer_mem_stefanCone p (m + 1) r
    have hFpos : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
      stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
    have hapos : p.a (m + 1) ≠ 0 := (p.a_pos (m + 1)).ne'
    have hkpos : p.k (m + 1) ≠ 0 := (p.k_pos (m + 1)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hu_eq : p.u (m + 1) - p.a (m + 1) * (-s) * Real.sqrt Real.pi / p.k (m + 1) *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) = r := by
      dsimp only [s]
      rw [dirichletToNeumannPhase_succ]
      change p.u (m + 1) - p.a (m + 1) *
        (-(p.k (m + 1) * (r - p.u (m + 1)) / (p.a (m + 1) * Real.sqrt Real.pi *
          stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))))) *
        Real.sqrt Real.pi / p.k (m + 1) *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) = r
      field_simp [hFpos.ne', hapos, hkpos, hpi]
      ring
    have hjump : ∀ j : Fin (m + 1), neumannJumpEqs p (m + 1) (-s) ξ j = 0 := by
      intro j
      rw [neumannJumpEqs_eq_dirichletJumpEqs p (Nat.succ_pos m) hξ (-s) j]
      have harg : p.u (m + 1) - p.a (m + 1) * (-s) * Real.sqrt Real.pi / p.k (m + 1) *
          stefanF (ξ ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ / p.a (m + 1)) =
          r := hu_eq
      rw [harg]
      exact dirichletMinimizer_jumpEqs_zero p (m + 1) hr j
    exact neumannMinimizer_eq_of_isMinOn p (m + 1) (neg_lt_zero.mpr hs)
      (stefanCone_subset_nonnegStefanCone (m + 1) hξ)
      (isMinOn_neumannPotential_of_jumpEqs_zero p (m + 1) (neg_nonpos.mpr hs.le)
        (stefanCone_subset_nonnegStefanCone (m + 1) hξ) hjump)

/-- Left-inverse relation `\Phi^{ND}_n(\Phi^{DN}_n(r)) = r` for `p.u n < r`. -/
theorem neumannToDirichletPhase_dirichletToNeumannPhase (p : StefanParams) (n : ℕ) {r : ℝ}
    (hr : p.u n < r) :
    neumannToDirichletPhase p n (dirichletToNeumannPhase p n r) = r := by
  have hapos : p.a n ≠ 0 := (p.a_pos n).ne'
  have hkpos : p.k n ≠ 0 := (p.k_pos n).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  cases n with
  | zero =>
    rw [neumannToDirichletPhase_zero, dirichletToNeumannPhase_zero]
    field_simp [hapos, hkpos, hpi]
    ring
  | succ m =>
    rw [neumannToDirichletPhase_succ, neumannMinimizer_neg_dirichletToNeumannPhase p (m + 1) hr,
      dirichletToNeumannPhase_succ]
    have hFpos : 0 < stefanF
        (dirichletMinimizer p (m + 1) r ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
      stefanF_pos (div_pos
        ((dirichletMinimizer_mem_stefanCone p (m + 1) r).2 _) (p.a_pos (m + 1)))
    field_simp [hapos, hkpos, hpi, hFpos.ne']
    ring

/-- Right-inverse relation `\Phi^{DN}_n(\Phi^{ND}_n(s)) = s` when `neumannThreshold p n < s`. -/
theorem dirichletToNeumannPhase_neumannToDirichletPhase (p : StefanParams) (n : ℕ) {s : ℝ}
    (hs_gt : neumannThreshold p n < s) :
    p.u n < neumannToDirichletPhase p n s ∧
      dirichletToNeumannPhase p n (neumannToDirichletPhase p n s) = s := by
  have hs : 0 < s := by
    cases n with
    | zero => rw [neumannThreshold_zero] at hs_gt; exact hs_gt
    | succ m => exact (neumannThreshold_pos p (Nat.succ_pos m)).trans hs_gt
  have hapos : p.a n ≠ 0 := (p.a_pos n).ne'
  have hkpos : p.k n ≠ 0 := (p.k_pos n).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  cases n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [neumannToDirichletPhase_zero]
      have hpos : 0 < p.a 0 * s * Real.sqrt Real.pi / p.k 0 :=
        div_pos (mul_pos (mul_pos (p.a_pos 0) hs) (Real.sqrt_pos.mpr Real.pi_pos)) (p.k_pos 0)
      linarith
    · rw [dirichletToNeumannPhase_zero, neumannToDirichletPhase_zero]
      field_simp [hapos, hkpos, hpi]
      ring
  | succ m =>
    set ξ := neumannMinimizer p (m + 1) (-s)
    have hξ : ξ ∈ stefanCone (m + 1) :=
      neumannMinimizer_mem_stefanCone_of_threshold_lt p m
        (neg_lt_zero.mpr hs) (by simpa using hs_gt)
    have hFpos : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
      stefanF_pos (div_pos (hξ.2 _) (p.a_pos (m + 1)))
    set r := neumannToDirichletPhase p (m + 1) s
    have hr_gt : p.u (m + 1) < r := by
      dsimp only [r]
      rw [neumannToDirichletPhase_succ]
      have hpos : 0 < p.a (m + 1) * s * Real.sqrt Real.pi *
          stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) / p.k (m + 1) :=
        div_pos (mul_pos (mul_pos (mul_pos (p.a_pos (m + 1)) hs)
          (Real.sqrt_pos.mpr Real.pi_pos)) hFpos) (p.k_pos (m + 1))
      linarith
    have hu_eq : p.u (m + 1) - p.a (m + 1) * (-s) * Real.sqrt Real.pi / p.k (m + 1) *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) = r := by
      dsimp only [r]
      rw [neumannToDirichletPhase_succ]
      ring
    have hdir_eq : dirichletMinimizer p (m + 1) r = ξ := by
      refine dirichletMinimizer_eq_of_jumpEqs_zero p (m + 1) hr_gt hξ fun j ↦ ?_
      have harg : p.u (m + 1) - p.a (m + 1) * (-s) * Real.sqrt Real.pi / p.k (m + 1) *
          stefanF (ξ ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ / p.a (m + 1)) =
          r := hu_eq
      rw [← harg, ← neumannJumpEqs_eq_dirichletJumpEqs p (Nat.succ_pos m) hξ (-s) j]
      exact neumannMinimizer_jumpEqs_zero_of_threshold_lt p m
        (neg_lt_zero.mpr hs) (by simpa using hs_gt) j
    refine ⟨hr_gt, ?_⟩
    rw [dirichletToNeumannPhase_succ, hdir_eq]
    dsimp only [r]
    rw [neumannToDirichletPhase_succ]
    field_simp [hapos, hkpos, hpi, hFpos.ne']
    ring

/-- For `r ∈ (u_n, u_{n+1}]`, the self-similar Dirichlet solution `dirichletSolution p r` is also a
self-similar Neumann solution with flux `b_N = -\Phi^{DN}_n(r)`. -/
theorem dirichletSolution_isSelfSimilarNeumannSol (p : StefanParams) (n : ℕ) {r : ℝ}
    (hr : r ∈ Set.Ioc (p.u n) (p.u (n + 1))) :
    IsSelfSimilarNeumannSol p (-dirichletToNeumannPhase p n r) (dirichletSolution p r) := by
  set s := dirichletToNeumannPhase p n r
  have hn_eq : p.dirichletType r = n := p.dirichletType_eq_of_mem hr.1 hr.2
  have hsol_eq : dirichletSolution p r =
      selfSimilarNeumannTemp p n (dirichletMinimizer p n r) (-s) := by
    ext x
    dsimp only [s]
    rw [← neumannMinimizer_neg_dirichletToNeumannPhase p n hr.1,
      selfSimilarNeumannTemp_minimizer_eq,
      neumannMinimizer_neg_dirichletToNeumannPhase p n hr.1,
      neumannToDirichletPhase_dirichletToNeumannPhase p n hr.1,
      dirichletSolution_def, hn_eq]
  have hcone : dirichletMinimizer p n r ∈ stefanCone n := dirichletMinimizer_mem_stefanCone p n r
  have h0_le : selfSimilarNeumannTemp p n (dirichletMinimizer p n r) (-s) 0 ≤ p.u (n + 1) := by
    rw [← hsol_eq, dirichletSolution_def, hn_eq, selfSimilarTemp_zero p hcone r]
    exact hr.2
  have hjump : ∀ j : Fin n, neumannJumpEqs p n (-s) (dirichletMinimizer p n r) j = 0 := by
    cases n with
    | zero => intro j; exact j.elim0
    | succ m =>
      intro j
      rw [← neumannMinimizer_neg_dirichletToNeumannPhase p (m + 1) hr.1]
      have hs : 0 < s := dirichletToNeumannPhase_pos p (m + 1) hr.1
      have hlast_pos : 0 < neumannMinimizer p (m + 1) (-s) ⟨m, Nat.lt_succ_self m⟩ := by
        rw [neumannMinimizer_neg_dirichletToNeumannPhase p (m + 1) hr.1]
        exact (dirichletMinimizer_mem_stefanCone p (m + 1) r).2 _
      have hgt : neumannThreshold p (m + 1) < -(-s) :=
        (neumannMinimizer_last_pos_iff p m (neg_lt_zero.mpr hs)).mp hlast_pos
      exact neumannMinimizer_jumpEqs_zero_of_threshold_lt p m (neg_lt_zero.mpr hs) hgt j
  exact ⟨n, dirichletMinimizer p n r, hcone, h0_le, hjump, hsol_eq⟩

/-! ### Continuity of `neumannMinimizer` and `neumannToDirichletPhase` on `(0, +∞)` -/

private lemma neumannPotential_le_of_bN_le (p : StefanParams) (n : ℕ) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ nonnegStefanCone n) :
    neumannPotential p n b₁ ξ ≤ neumannPotential p n b₂ ξ := by
  cases n with
  | zero => simp
  | succ m =>
    rw [neumannPotential_def, neumannPotential_def]
    have hF_nn : 0 ≤ stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
      stefanF_nonneg (div_nonneg (hξ.2 _) (p.a_pos (m + 1)).le)
    have ha_nn : 0 ≤ p.a (m + 1) * Real.sqrt Real.pi *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
      mul_nonneg (mul_nonneg (p.a_pos (m + 1)).le (Real.sqrt_nonneg _)) hF_nn
    have hmul : p.a (m + 1) * b₁ * Real.sqrt Real.pi *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) ≤
        p.a (m + 1) * b₂ * Real.sqrt Real.pi *
          stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) := by
      calc p.a (m + 1) * b₁ * Real.sqrt Real.pi *
            stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))
          = b₁ * (p.a (m + 1) * Real.sqrt Real.pi *
              stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) := by ring
        _ ≤ b₂ * (p.a (m + 1) * Real.sqrt Real.pi *
              stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) :=
            mul_le_mul_of_nonneg_right hb ha_nn
        _ = p.a (m + 1) * b₂ * Real.sqrt Real.pi *
              stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) := by ring
    linarith

private lemma continuousOn_neumannPotential_prod (p : StefanParams) (n : ℕ) :
    ContinuousOn (fun q : ℝ × (Fin n → ℝ) ↦ neumannPotential p n q.1 q.2)
      (Set.univ ×ˢ decreasingCone n) := by
  have heq : (fun q : ℝ × (Fin n → ℝ) ↦ neumannPotential p n q.1 q.2) =
      fun q ↦ neumannPotential p n 0 q.2 +
        match n with
        | 0 => 0
        | m + 1 => p.a (m + 1) * q.1 * Real.sqrt Real.pi *
            stefanF (q.2 ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) := by
    ext ⟨bN, ξ⟩
    cases n with
    | zero => simp
    | succ m =>
      rw [neumannPotential_def, neumannPotential_def]
      ring
  rw [heq]
  have hmaps : Set.MapsTo (Prod.snd : ℝ × (Fin n → ℝ) → Fin n → ℝ)
      (Set.univ ×ˢ decreasingCone n) (decreasingCone n) :=
    fun _ hq ↦ hq.2
  refine ((continuousOn_neumannPotential p n 0).comp continuousOn_snd hmaps).add ?_
  cases n with
  | zero => exact continuousOn_const
  | succ m => fun_prop

/-- Continuous dependence of the Neumann free-boundary minimizer `s ↦ neumannMinimizer p n (-s)`
on the flux parameter `s ∈ (0, +∞)`. -/
theorem continuousOn_neumannMinimizer (p : StefanParams) (n : ℕ) :
    ContinuousOn (fun s : ℝ ↦ neumannMinimizer p n (-s)) (Set.Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀
  change 0 < s₀ at hs₀
  rw [← Metric.tendsto_nhdsWithin_nhds]
  refine tendsto_of_subseq_tendsto fun u hu_tendsto ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hu_tendsto).2
  have hu_lim : Tendsto u atTop (𝓝 s₀) := (tendsto_nhdsWithin_iff.mp hu_tendsto).1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hu_lim (s₀ / 2) (half_pos hs₀))
  let N : ℕ := max N₀ N₁
  let v : ℕ → ℝ := fun r ↦ u (r + N)
  have hv_lim : Tendsto v atTop (𝓝 s₀) := hu_lim.comp (tendsto_add_atTop_nat N)
  let sLo : ℝ := s₀ / 2
  let sHi : ℝ := 3 * s₀ / 2
  obtain ⟨ξ_init, hξ_init⟩ := nonnegStefanCone_nonempty n
  let c : ℝ := neumannPotential p n (-sLo) ξ_init
  let K : Set (Fin n → ℝ) := {ξ ∈ nonnegStefanCone n | neumannPotential p n (-sHi) ξ ≤ c}
  have hK_compact : IsCompact K := isCompact_neumannSublevel p n (-sHi) c
  let y : ℕ → Fin n → ℝ := fun r ↦ neumannMinimizer p n (-v r)
  have hy_mem : ∀ r : ℕ, y r ∈ K := by
    intro r
    have hdist : |v r - s₀| < s₀ / 2 := by
      simpa [Real.dist_eq] using hN₁ (r + N) ((le_max_right N₀ N₁).trans (Nat.le_add_left N r))
    have hsLo_le : sLo ≤ v r := by dsimp only [sLo]; linarith [(abs_lt.mp hdist).1]
    have hv_le : v r ≤ sHi := by dsimp only [sHi]; linarith [(abs_lt.mp hdist).2]
    have hyr : y r ∈ nonnegStefanCone n := neumannMinimizer_mem_nonnegStefanCone p n (-v r)
    refine ⟨hyr, ?_⟩
    calc
      neumannPotential p n (-sHi) (y r)
        ≤ neumannPotential p n (-v r) (y r) :=
          neumannPotential_le_of_bN_le p n (by linarith) hyr
      _ ≤ neumannPotential p n (-v r) ξ_init :=
          neumannMinimizer_isMinOn p n (-v r) hξ_init
      _ ≤ c :=
          neumannPotential_le_of_bN_le p n (by linarith) hξ_init
  obtain ⟨ξStar, hξStar_K, ψ, hψ_mono, hψ_lim⟩ := hK_compact.tendsto_subseq hy_mem
  let Φ : ℝ × (Fin n → ℝ) → ℝ := fun q ↦ neumannPotential p n q.1 q.2
  have hΦ : ContinuousOn Φ (Set.univ ×ˢ decreasingCone n) :=
    continuousOn_neumannPotential_prod p n
  have hminStar : IsMinOn (neumannPotential p n (-s₀)) (nonnegStefanCone n) ξStar := by
    intro η hη
    have hcont_at : ContinuousWithinAt Φ (Set.univ ×ˢ decreasingCone n) (-s₀, ξStar) :=
      hΦ (-s₀, ξStar) ⟨Set.mem_univ _, hξStar_K.1.1⟩
    have hpair : Tendsto (fun k : ℕ ↦ (-v (ψ k), y (ψ k))) atTop (𝓝 (-s₀, ξStar)) :=
      (hv_lim.comp hψ_mono.tendsto_atTop).neg.prodMk_nhds hψ_lim
    have hwithinL : Tendsto (fun k : ℕ ↦ (-v (ψ k), y (ψ k))) atTop
        (𝓝[Set.univ ×ˢ decreasingCone n] (-s₀, ξStar)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
        (Eventually.of_forall fun k ↦ ⟨Set.mem_univ _, (hy_mem (ψ k)).1.1⟩)
    have hlimL : Tendsto (fun k : ℕ ↦ Φ (-v (ψ k), y (ψ k))) atTop (𝓝 (Φ (-s₀, ξStar))) :=
      hcont_at.tendsto.comp hwithinL
    have hcont_eta : ContinuousWithinAt Φ (Set.univ ×ˢ decreasingCone n) (-s₀, η) :=
      hΦ (-s₀, η) ⟨Set.mem_univ _, hη.1⟩
    have hpair_eta : Tendsto (fun k : ℕ ↦ (-v (ψ k), η)) atTop (𝓝 (-s₀, η)) :=
      (hv_lim.comp hψ_mono.tendsto_atTop).neg.prodMk_nhds tendsto_const_nhds
    have hwithinR : Tendsto (fun k : ℕ ↦ (-v (ψ k), η)) atTop
        (𝓝[Set.univ ×ˢ decreasingCone n] (-s₀, η)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_eta
        (Eventually.of_forall fun _ ↦ ⟨Set.mem_univ _, hη.1⟩)
    have hlimR : Tendsto (fun k : ℕ ↦ Φ (-v (ψ k), η)) atTop (𝓝 (Φ (-s₀, η))) :=
      hcont_eta.tendsto.comp hwithinR
    exact le_of_tendsto_of_tendsto hlimL hlimR
      (Eventually.of_forall fun k ↦ neumannMinimizer_isMinOn p n (-v (ψ k)) hη)
  have hξStar_eq : ξStar = neumannMinimizer p n (-s₀) :=
    (neumannMinimizer_eq_of_isMinOn p n (neg_lt_zero.mpr hs₀) hξStar_K.1 hminStar).symm
  refine ⟨fun k ↦ ψ k + N, ?_⟩
  rw [← hξStar_eq]
  exact hψ_lim

/-- Continuity of `neumannToDirichletPhase p n` on `(0, +∞)`. -/
theorem continuousOn_neumannToDirichletPhase (p : StefanParams) (n : ℕ) :
    ContinuousOn (neumannToDirichletPhase p n) (Set.Ioi 0) := by
  cases n with
  | zero =>
    have heq : neumannToDirichletPhase p 0 =
        fun s ↦ p.u 0 + p.a 0 * s * Real.sqrt Real.pi / p.k 0 :=
      funext (neumannToDirichletPhase_zero p)
    rw [heq]; fun_prop
  | succ m =>
    have heq : neumannToDirichletPhase p (m + 1) =
        fun s ↦ p.u (m + 1) + p.a (m + 1) * s * Real.sqrt Real.pi *
          stefanF (neumannMinimizer p (m + 1) (-s) ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) /
          p.k (m + 1) :=
      funext (neumannToDirichletPhase_succ p m)
    rw [heq]
    have hcoord : ContinuousOn
        (fun s : ℝ ↦ neumannMinimizer p (m + 1) (-s) ⟨m, Nat.lt_succ_self m⟩) (Set.Ioi 0) :=
      (continuous_apply (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))).comp_continuousOn
        (continuousOn_neumannMinimizer p (m + 1))
    refine continuousOn_const.add (ContinuousOn.div_const (ContinuousOn.mul ?_ ?_) _)
    · fun_prop
    · exact continuous_stefanF.comp_continuousOn (hcoord.div_const _)

/-! ### `Lemma 2.1`: Monotonicity, continuity, and limits of `\Phi^{DN}_n` -/

/-- `Lemma 2.1` (`\label{lem2}`, continuity): `\Phi^{DN}_n` is continuous on `(u_n, u_{n+1}]`. -/
theorem continuousOn_dirichletToNeumannPhase (p : StefanParams) (n : ℕ) :
    ContinuousOn (dirichletToNeumannPhase p n) (Set.Ioc (p.u n) (p.u (n + 1))) := by
  cases n with
  | zero =>
    have heq : dirichletToNeumannPhase p 0 =
        fun r ↦ p.k 0 * (r - p.u 0) / (p.a 0 * Real.sqrt Real.pi) :=
      funext (dirichletToNeumannPhase_zero p)
    rw [heq]; fun_prop
  | succ m =>
    have heq : dirichletToNeumannPhase p (m + 1) =
        fun r ↦ p.k (m + 1) * (r - p.u (m + 1)) /
          (p.a (m + 1) * Real.sqrt Real.pi *
            stefanF (dirichletMinimizer p (m + 1) r ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) :=
      funext (dirichletToNeumannPhase_succ p m)
    rw [heq]
    have hcoord : ContinuousOn
        (fun r : ℝ ↦ dirichletMinimizer p (m + 1) r ⟨m, Nat.lt_succ_self m⟩)
        (Set.Ioc (p.u (m + 1)) (p.u (m + 2))) :=
      (continuous_apply (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1))).comp_continuousOn
        (continuousOn_dirichletMinimizer p (m + 1))
    refine ContinuousOn.div (by fun_prop) (continuousOn_const.mul
      (continuous_stefanF.comp_continuousOn (hcoord.div_const _))) fun r _ ↦ ?_
    have hFpos : 0 < stefanF
        (dirichletMinimizer p (m + 1) r ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
      stefanF_pos (div_pos
        ((dirichletMinimizer_mem_stefanCone p (m + 1) r).2 _) (p.a_pos (m + 1)))
    exact mul_ne_zero (mul_pos (p.a_pos (m + 1)) (Real.sqrt_pos.mpr Real.pi_pos)).ne' hFpos.ne'

/-- `Lemma 2.1` (`\label{lem2}`, right endpoint): `\Phi^{DN}_n(u_{n+1}) = \gamma_{n+1}`. -/
theorem dirichletToNeumannPhase_u_succ (p : StefanParams) (n : ℕ) :
    dirichletToNeumannPhase p n (p.u (n + 1)) = neumannThreshold p (n + 1) := by
  cases n with
  | zero => simp [dirichletToNeumannPhase_zero, neumannThreshold_one]
  | succ m => rfl

/-- Lower bound `neumannThreshold p n < dirichletToNeumannPhase p n r` for `p.u n < r`. -/
theorem neumannThreshold_lt_dirichletToNeumannPhase (p : StefanParams) (n : ℕ) {r : ℝ}
    (hr : p.u n < r) :
    neumannThreshold p n < dirichletToNeumannPhase p n r := by
  cases n with
  | zero =>
    rw [neumannThreshold_zero]
    exact dirichletToNeumannPhase_pos p 0 hr
  | succ m =>
    have hs : 0 < dirichletToNeumannPhase p (m + 1) r :=
      dirichletToNeumannPhase_pos p (m + 1) hr
    have hlast_pos : 0 < neumannMinimizer p (m + 1) (-dirichletToNeumannPhase p (m + 1) r)
        ⟨m, Nat.lt_succ_self m⟩ := by
      rw [neumannMinimizer_neg_dirichletToNeumannPhase p (m + 1) hr]
      exact (dirichletMinimizer_mem_stefanCone p (m + 1) r).2 _
    have hgt := (neumannMinimizer_last_pos_iff p m (neg_lt_zero.mpr hs)).mp hlast_pos
    simpa using hgt

/-- `Lemma 2.1` (`\label{lem2}`, threshold monotonicity): `\gamma_n < \gamma_{n+1}` for all `n`.
-/
theorem neumannThreshold_strictMono (p : StefanParams) : StrictMono (neumannThreshold p) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [← dirichletToNeumannPhase_u_succ]
  exact neumannThreshold_lt_dirichletToNeumannPhase p n (p.u_lt_succ n)

private lemma exists_seq_dirichletToNeumannPhase_tendsto (p : StefanParams) (n : ℕ) :
    ∃ r : ℕ → ℝ,
      (∀ k : ℕ, r k ∈ Set.Ioc (p.u n) (p.u (n + 1))) ∧
      Tendsto r atTop (𝓝 (p.u n)) ∧
      Tendsto (fun k : ℕ ↦ dirichletToNeumannPhase p n (r k)) atTop
        (𝓝 (neumannThreshold p n)) := by
  let s : ℕ → ℝ := fun k ↦ neumannThreshold p n + 1 / ((k : ℝ) + 1)
  have hs_gt : ∀ k : ℕ, neumannThreshold p n < s k := by
    intro k
    dsimp only [s]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hs_lim : Tendsto s atTop (𝓝 (neumannThreshold p n)) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [s] using tendsto_const_nhds.add h0
  let r₀ : ℕ → ℝ := fun k ↦ neumannToDirichletPhase p n (s k)
  have hr₀_gt : ∀ k : ℕ, p.u n < r₀ k :=
    fun k ↦ (dirichletToNeumannPhase_neumannToDirichletPhase p n (hs_gt k)).1
  have hr₀_dn : ∀ k : ℕ, dirichletToNeumannPhase p n (r₀ k) = s k :=
    fun k ↦ (dirichletToNeumannPhase_neumannToDirichletPhase p n (hs_gt k)).2
  have hr₀_lim : Tendsto r₀ atTop (𝓝 (p.u n)) := by
    cases n with
    | zero =>
      have h0 : Tendsto r₀ atTop (𝓝 (neumannToDirichletPhase p 0 (neumannThreshold p 0))) := by
        have hcont : ContinuousAt (neumannToDirichletPhase p 0) (neumannThreshold p 0) := by
          have heq : neumannToDirichletPhase p 0 =
              fun t ↦ p.u 0 + p.a 0 * t * Real.sqrt Real.pi / p.k 0 :=
            funext (neumannToDirichletPhase_zero p)
          rw [heq]; fun_prop
        exact hcont.tendsto.comp hs_lim
      simpa [neumannToDirichletPhase_zero, neumannThreshold_zero] using h0
    | succ m =>
      have hpos_th : 0 < neumannThreshold p (m + 1) := neumannThreshold_pos p (Nat.succ_pos m)
      have hcont : ContinuousAt (neumannToDirichletPhase p (m + 1))
          (neumannThreshold p (m + 1)) :=
        (continuousOn_neumannToDirichletPhase p (m + 1)).continuousAt (Ioi_mem_nhds hpos_th)
      have hlim := hcont.tendsto.comp hs_lim
      rwa [neumannToDirichletPhase_threshold] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr₀_lim.eventually (eventually_lt_nhds (p.u_lt_succ n)))
  refine ⟨fun k ↦ r₀ (k + N), fun k ↦ ⟨hr₀_gt (k + N), (hN (k + N) (Nat.le_add_left N k)).le⟩,
    hr₀_lim.comp (tendsto_add_atTop_nat N), ?_⟩
  have hcomp := hs_lim.comp (tendsto_add_atTop_nat N)
  refine hcomp.congr fun k ↦ (hr₀_dn (k + N)).symm

/-- `Lemma 2.1` (`\label{lem2}`, strict monotonicity): `\Phi^{DN}_n` is strictly increasing on
`(u_n, u_{n+1}]`. -/
theorem strictMonoOn_dirichletToNeumannPhase (p : StefanParams) (n : ℕ) :
    StrictMonoOn (dirichletToNeumannPhase p n) (Set.Ioc (p.u n) (p.u (n + 1))) := by
  let f := dirichletToNeumannPhase p n
  have hinj : Set.InjOn f (Set.Ioc (p.u n) (p.u (n + 1))) := by
    intro r₁ hr₁ r₂ hr₂ heq
    calc
      r₁ = neumannToDirichletPhase p n (f r₁) :=
        (neumannToDirichletPhase_dirichletToNeumannPhase p n hr₁.1).symm
      _ = neumannToDirichletPhase p n (f r₂) := by rw [heq]
      _ = r₂ := neumannToDirichletPhase_dirichletToNeumannPhase p n hr₂.1
  have hcont : ContinuousOn f (Set.Ioc (p.u n) (p.u (n + 1))) :=
    continuousOn_dirichletToNeumannPhase p n
  obtain ⟨rseq, hrseq_mem, hrseq_lim, hfrseq_lim⟩ :=
    exists_seq_dirichletToNeumannPhase_tendsto p n
  have hth_lt : neumannThreshold p n < f (p.u (n + 1)) := by
    dsimp only [f]
    rw [dirichletToNeumannPhase_u_succ]
    exact neumannThreshold_strictMono p (Nat.lt_succ_self n)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((hrseq_lim.eventually (eventually_lt_nhds (p.u_lt_succ n))).and
      (hfrseq_lim.eventually (eventually_lt_nhds hth_lt)))
  let c₀ : ℝ := rseq K
  have hc₀_mem : c₀ ∈ Set.Ioc (p.u n) (p.u (n + 1)) := hrseq_mem K
  have hc₀_lt_hi : c₀ < p.u (n + 1) := (hK K le_rfl).1
  have hfc₀_lt_hi : f c₀ < f (p.u (n + 1)) := (hK K le_rfl).2
  have hbetween : ∀ x y z, x ∈ Set.Ioc (p.u n) (p.u (n + 1)) →
      y ∈ Set.Ioc (p.u n) (p.u (n + 1)) → z ∈ Set.Ioc (p.u n) (p.u (n + 1)) →
      x < y → y < z → (f x < f y ∧ f y < f z) ∨ (f z < f y ∧ f y < f x) := by
    intro x y z hx hy hz hxy hyz
    have hne_xy : f x ≠ f y := fun h ↦ hxy.ne (hinj hx hy h)
    have hne_yz : f y ≠ f z := fun h ↦ hyz.ne (hinj hy hz h)
    have hIcc_xy : Set.Icc x y ⊆ Set.Ioc (p.u n) (p.u (n + 1)) :=
      fun w hw ↦ ⟨hx.1.trans_le hw.1, hw.2.trans hy.2⟩
    have hIcc_yz : Set.Icc y z ⊆ Set.Ioc (p.u n) (p.u (n + 1)) :=
      fun w hw ↦ ⟨hy.1.trans_le hw.1, hw.2.trans hz.2⟩
    rcases lt_or_gt_of_ne hne_xy with h1 | h1
    · refine Or.inl ⟨h1, ?_⟩
      by_contra h2
      push Not at h2
      have h2' : f z < f y := lt_of_le_of_ne h2 hne_yz.symm
      let m := max (f x) (f z)
      have hm_lt : m < f y := max_lt h1 h2'
      have hm_xy : m ∈ Set.Icc (f x) (f y) := ⟨le_max_left _ _, hm_lt.le⟩
      have hm_yz : m ∈ Set.Icc (f z) (f y) := ⟨le_max_right _ _, hm_lt.le⟩
      obtain ⟨w₁, hw₁, hfw₁⟩ := intermediate_value_Icc hxy.le (hcont.mono hIcc_xy) hm_xy
      obtain ⟨w₂, hw₂, hfw₂⟩ := intermediate_value_Icc' hyz.le (hcont.mono hIcc_yz) hm_yz
      have hw₁_ne : w₁ ≠ y := fun h ↦ hm_lt.ne ((h ▸ hfw₁).symm)
      have hw₂_ne : w₂ ≠ y := fun h ↦ hm_lt.ne ((h ▸ hfw₂).symm)
      have hw_lt : w₁ < w₂ :=
        (lt_of_le_of_ne hw₁.2 hw₁_ne).trans (lt_of_le_of_ne hw₂.1 hw₂_ne.symm)
      exact hw_lt.ne (hinj (hIcc_xy hw₁) (hIcc_yz hw₂) (hfw₁.trans hfw₂.symm))
    · refine Or.inr ⟨?_, h1⟩
      by_contra h2
      push Not at h2
      have h2' : f y < f z := lt_of_le_of_ne h2 hne_yz
      let m := min (f x) (f z)
      have hm_gt : f y < m := lt_min h1 h2'
      have hm_xy : m ∈ Set.Icc (f y) (f x) := ⟨hm_gt.le, min_le_left _ _⟩
      have hm_yz : m ∈ Set.Icc (f y) (f z) := ⟨hm_gt.le, min_le_right _ _⟩
      obtain ⟨w₁, hw₁, hfw₁⟩ := intermediate_value_Icc' hxy.le (hcont.mono hIcc_xy) hm_xy
      obtain ⟨w₂, hw₂, hfw₂⟩ := intermediate_value_Icc hyz.le (hcont.mono hIcc_yz) hm_yz
      have hw₁_ne : w₁ ≠ y := fun h ↦ hm_gt.ne' ((h ▸ hfw₁).symm)
      have hw₂_ne : w₂ ≠ y := fun h ↦ hm_gt.ne' ((h ▸ hfw₂).symm)
      have hw_lt : w₁ < w₂ :=
        (lt_of_le_of_ne hw₁.2 hw₁_ne).trans (lt_of_le_of_ne hw₂.1 hw₂_ne.symm)
      exact hw_lt.ne (hinj (hIcc_xy hw₁) (hIcc_yz hw₂) (hfw₁.trans hfw₂.symm))
  have hhi_mem : p.u (n + 1) ∈ Set.Ioc (p.u n) (p.u (n + 1)) := ⟨p.u_lt_succ n, le_rfl⟩
  have h_lt_hi : ∀ x ∈ Set.Ioc (p.u n) (p.u (n + 1)),
      x < p.u (n + 1) → f x < f (p.u (n + 1)) := by
    intro x hx hx_lt
    rcases lt_trichotomy x c₀ with hxc | rfl | hcx
    · rcases hbetween x c₀ (p.u (n + 1)) hx hc₀_mem hhi_mem hxc hc₀_lt_hi with h | h
      · exact h.1.trans h.2
      · linarith
    · exact hfc₀_lt_hi
    · rcases hbetween c₀ x (p.u (n + 1)) hc₀_mem hx hhi_mem hcx hx_lt with h | h
      · exact h.2
      · linarith
  intro a ha b hb hab
  rcases lt_or_eq_of_le hb.2 with hb_lt | rfl
  · rcases hbetween a b (p.u (n + 1)) ha hb hhi_mem hab hb_lt with h | h
    · exact h.1
    · linarith [h_lt_hi a ha (hab.trans hb_lt)]
  · exact h_lt_hi a ha hab

/-- `Lemma 2.1` (`\label{lem2}`, right limit): `\Phi^{DN}_n(r) → \gamma_n` as `r → u_n+`. -/
theorem tendsto_dirichletToNeumannPhase_right_u (p : StefanParams) (n : ℕ) :
    Tendsto (dirichletToNeumannPhase p n)
      (𝓝[Set.Ioc (p.u n) (p.u (n + 1))] (p.u n)) (𝓝 (neumannThreshold p n)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨rseq, hrseq_mem, _, hfrseq_lim⟩ :=
    exists_seq_dirichletToNeumannPhase_tendsto p n
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp hfrseq_lim ε hε)
  let r₀ := rseq K
  have hr₀_mem : r₀ ∈ Set.Ioc (p.u n) (p.u (n + 1)) := hrseq_mem K
  have hfr₀_lt : dirichletToNeumannPhase p n r₀ < neumannThreshold p n + ε := by
    have hd : |dirichletToNeumannPhase p n r₀ - neumannThreshold p n| < ε := by
      simpa [Real.dist_eq] using hK K le_rfl
    linarith [(abs_lt.mp hd).2]
  refine ⟨r₀ - p.u n, sub_pos.mpr hr₀_mem.1, fun r hr hdist ↦ ?_⟩
  have hr_lt : r < r₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)] at hdist
    linarith
  have hlo : neumannThreshold p n < dirichletToNeumannPhase p n r :=
    neumannThreshold_lt_dirichletToNeumannPhase p n hr.1
  have hhi : dirichletToNeumannPhase p n r < dirichletToNeumannPhase p n r₀ :=
    strictMonoOn_dirichletToNeumannPhase p n hr hr₀_mem hr_lt
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlo)]
  linarith

/-! ### Global map `\Phi^{DN}` (`\eqref{mapDN}`) and `Theorem 2.1` -/

/-- Global Dirichlet-to-Neumann mapping `\Phi^{DN} : (u_0, +\infty) → (0, \gamma_\infty)` defined
piecewise by `\Phi^{DN}(r) = \Phi^{DN}_n(r)` on `(u_n, u_{n+1}]` (`EPanov1.tex` `\eqref{mapDN}`). -/
def dirichletToNeumann (p : StefanParams) (r : ℝ) : ℝ :=
  dirichletToNeumannPhase p (p.dirichletType r) r

theorem dirichletToNeumann_def (p : StefanParams) (r : ℝ) :
    dirichletToNeumann p r = dirichletToNeumannPhase p (p.dirichletType r) r := rfl

theorem dirichletToNeumann_eq_phase (p : StefanParams) {n : ℕ} {r : ℝ}
    (hr : r ∈ Set.Ioc (p.u n) (p.u (n + 1))) :
    dirichletToNeumann p r = dirichletToNeumannPhase p n r := by
  rw [dirichletToNeumann_def, p.dirichletType_eq_of_mem hr.1 hr.2]

@[simp]
theorem dirichletToNeumann_u_succ (p : StefanParams) (n : ℕ) :
    dirichletToNeumann p (p.u (n + 1)) = neumannThreshold p (n + 1) := by
  rw [dirichletToNeumann_def, p.dirichletType_u_succ, dirichletToNeumannPhase_u_succ]

/-- Supremum `\gamma_\infty = \sup_{n \in \mathbb{N}} \gamma_n \in (0, +\infty]` of the
Neumann threshold fluxes (`EPanov1.tex` §2). -/
def neumannThresholdSup (p : StefanParams) : ENNReal :=
  ⨆ n : ℕ, ENNReal.ofReal (neumannThreshold p n)

theorem neumannThresholdSup_def (p : StefanParams) :
    neumannThresholdSup p = ⨆ n : ℕ, ENNReal.ofReal (neumannThreshold p n) := rfl

/-- Continuity of the global Dirichlet-to-Neumann map `\Phi^{DN}` on `(u_0, +\infty)`. -/
theorem continuousOn_dirichletToNeumann (p : StefanParams) :
    ContinuousOn (dirichletToNeumann p) (Set.Ioi (p.u 0)) := by
  intro r₀ hr₀
  change p.u 0 < r₀ at hr₀
  let n := p.dirichletType r₀
  have hlo : p.u n < r₀ := p.u_dirichletType_lt hr₀
  have hhi : r₀ ≤ p.u (n + 1) := p.le_u_dirichletType_succ r₀
  rcases lt_or_eq_of_le hhi with hlt | hr_eq
  · have hsub : Set.Ioo (p.u n) (p.u (n + 1)) ⊆ Set.Ioc (p.u n) (p.u (n + 1)) :=
      fun _ h ↦ ⟨h.1, h.2.le⟩
    have hcont_at : ContinuousAt (dirichletToNeumannPhase p n) r₀ :=
      ((continuousOn_dirichletToNeumannPhase p n).mono hsub).continuousAt
        (Ioo_mem_nhds hlo hlt)
    have hev : dirichletToNeumann p =ᶠ[𝓝 r₀] dirichletToNeumannPhase p n := by
      filter_upwards [Ioo_mem_nhds hlo hlt] with r hr
      exact dirichletToNeumann_eq_phase p ⟨hr.1, hr.2.le⟩
    exact (hcont_at.congr_of_eventuallyEq hev).continuousWithinAt
  · rw [hr_eq]
    have hL : ContinuousWithinAt (dirichletToNeumann p) (Set.Iic (p.u (n + 1))) (p.u (n + 1)) := by
      have hc1 : ContinuousWithinAt (dirichletToNeumannPhase p n)
          (Set.Ioc (p.u n) (p.u (n + 1))) (p.u (n + 1)) :=
        continuousOn_dirichletToNeumannPhase p n (p.u (n + 1)) ⟨p.u_lt_succ n, le_rfl⟩
      have hc2 : ContinuousWithinAt (dirichletToNeumann p)
          (Set.Ioc (p.u n) (p.u (n + 1))) (p.u (n + 1)) :=
        hc1.congr (fun _ hr ↦ dirichletToNeumann_eq_phase p hr)
          (dirichletToNeumann_eq_phase p ⟨p.u_lt_succ n, le_rfl⟩)
      rwa [ContinuousWithinAt, ← nhdsWithin_Ioc_eq_nhdsLE (p.u_lt_succ n)]
    have hR : ContinuousWithinAt (dirichletToNeumann p) (Set.Ici (p.u (n + 1))) (p.u (n + 1)) := by
      have ht := tendsto_dirichletToNeumannPhase_right_u p (n + 1)
      have ht' : Tendsto (dirichletToNeumann p)
          (𝓝[Set.Ioc (p.u (n + 1)) (p.u (n + 2))] (p.u (n + 1)))
          (𝓝 (neumannThreshold p (n + 1))) :=
        ht.congr' (eventually_nhdsWithin_of_forall fun _ hr ↦
          (dirichletToNeumann_eq_phase p hr).symm)
      have heq_nhds : 𝓝[Set.Ioi (p.u (n + 1))] (p.u (n + 1)) =
          𝓝[Set.Ioc (p.u (n + 1)) (p.u (n + 2))] (p.u (n + 1)) :=
        (nhdsWithin_Ioc_eq_nhdsGT (p.u_lt_succ (n + 1))).symm
      have ht_gt : Tendsto (dirichletToNeumann p)
          (𝓝[Set.Ioi (p.u (n + 1))] (p.u (n + 1)))
          (𝓝 (neumannThreshold p (n + 1))) := by
        rwa [heq_nhds]
      have hinsert : Set.Ici (p.u (n + 1)) = insert (p.u (n + 1)) (Set.Ioi (p.u (n + 1))) := by
        ext x; simp [le_iff_eq_or_lt]
      have hpure : Tendsto (dirichletToNeumann p) (pure (p.u (n + 1)))
          (𝓝 (neumannThreshold p (n + 1))) := by
        rw [← dirichletToNeumann_u_succ]
        exact tendsto_pure_nhds (dirichletToNeumann p) (p.u (n + 1))
      rw [ContinuousWithinAt, hinsert, nhdsWithin_insert, tendsto_sup, dirichletToNeumann_u_succ]
      exact ⟨hpure, ht_gt⟩
    have hcat : ContinuousAt (dirichletToNeumann p) (p.u (n + 1)) := by
      have hu := hL.union hR
      rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hu
    exact hcat.continuousWithinAt

/-- Strict monotonicity of the global Dirichlet-to-Neumann map `\Phi^{DN}` on `(u_0, +\infty)`. -/
theorem strictMonoOn_dirichletToNeumann (p : StefanParams) :
    StrictMonoOn (dirichletToNeumann p) (Set.Ioi (p.u 0)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  change p.u 0 < r₁ at hr₁
  change p.u 0 < r₂ at hr₂
  let n₁ := p.dirichletType r₁
  let n₂ := p.dirichletType r₂
  have hm₁ : r₁ ∈ Set.Ioc (p.u n₁) (p.u (n₁ + 1)) :=
    ⟨p.u_dirichletType_lt hr₁, p.le_u_dirichletType_succ r₁⟩
  have hm₂ : r₂ ∈ Set.Ioc (p.u n₂) (p.u (n₂ + 1)) :=
    ⟨p.u_dirichletType_lt hr₂, p.le_u_dirichletType_succ r₂⟩
  have hn_le : n₁ ≤ n₂ := by
    by_contra hgt
    push Not at hgt
    have : p.u (n₂ + 1) ≤ p.u n₁ := p.u_le_of_le (Nat.succ_le_of_lt hgt)
    linarith [hm₁.1, hm₂.2]
  rw [dirichletToNeumann_eq_phase p hm₁, dirichletToNeumann_eq_phase p hm₂]
  rcases eq_or_lt_of_le hn_le with hn_eq | hn_lt
  · rw [hn_eq] at hm₁ ⊢
    exact strictMonoOn_dirichletToNeumannPhase p n₂ hm₁ hm₂ hlt
  · have h1 : dirichletToNeumannPhase p n₁ r₁ ≤ neumannThreshold p (n₁ + 1) := by
      rw [← dirichletToNeumannPhase_u_succ]
      exact (strictMonoOn_dirichletToNeumannPhase p n₁).monotoneOn
        hm₁ ⟨p.u_lt_succ n₁, le_rfl⟩ hm₁.2
    have h2 : neumannThreshold p (n₁ + 1) ≤ neumannThreshold p n₂ :=
      (neumannThreshold_strictMono p).monotone (Nat.succ_le_of_lt hn_lt)
    have h3 : neumannThreshold p n₂ < dirichletToNeumannPhase p n₂ r₂ :=
      neumannThreshold_lt_dirichletToNeumannPhase p n₂ hm₂.1
    linarith

/-- Right limit `\Phi^{DN}(r) → 0` as `r → u_0+`. -/
theorem tendsto_dirichletToNeumann_right_u0 (p : StefanParams) :
    Tendsto (dirichletToNeumann p) (𝓝[Set.Ioi (p.u 0)] (p.u 0)) (𝓝 0) := by
  have heq_nhds : 𝓝[Set.Ioi (p.u 0)] (p.u 0) =
      𝓝[Set.Ioc (p.u 0) (p.u 1)] (p.u 0) :=
    (nhdsWithin_Ioc_eq_nhdsGT (p.u_lt_succ 0)).symm
  rw [heq_nhds]
  have ht := tendsto_dirichletToNeumannPhase_right_u p 0
  rw [neumannThreshold_zero] at ht
  exact ht.congr' (eventually_nhdsWithin_of_forall fun _ hr ↦
    (dirichletToNeumann_eq_phase p hr).symm)

/-- Asymptotic limit `ENNReal.ofReal (\Phi^{DN}(r)) → \gamma_\infty` as `r → +\infty`. -/
theorem tendsto_dirichletToNeumann_atTop (p : StefanParams) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (dirichletToNeumann p r)) atTop
      (𝓝 (neumannThresholdSup p)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [neumannThresholdSup_def, lt_iSup_iff] at ha
    obtain ⟨n, hn⟩ := ha
    filter_upwards [eventually_ge_atTop (p.u (n + 1))] with r hr
    have hu_gt : p.u 0 < p.u (n + 1) := p.u_lt_of_lt (Nat.succ_pos n)
    have hr_gt : p.u 0 < r := hu_gt.trans_le hr
    have hle_val : neumannThreshold p (n + 1) ≤ dirichletToNeumann p r := by
      rw [← dirichletToNeumann_u_succ]
      exact (strictMonoOn_dirichletToNeumann p).monotoneOn hu_gt hr_gt hr
    have hle_th : neumannThreshold p n ≤ neumannThreshold p (n + 1) :=
      (neumannThreshold_strictMono p).monotone (Nat.le_succ n)
    exact hn.trans_le (ENNReal.ofReal_le_ofReal (hle_th.trans hle_val))
  · filter_upwards [eventually_gt_atTop (p.u 0)] with r hr
    let n := p.dirichletType r
    have hle : dirichletToNeumann p r ≤ neumannThreshold p (n + 1) := by
      rw [dirichletToNeumann_eq_phase p ⟨p.u_dirichletType_lt hr, p.le_u_dirichletType_succ r⟩,
        ← dirichletToNeumannPhase_u_succ]
      exact (strictMonoOn_dirichletToNeumannPhase p n).monotoneOn
        ⟨p.u_dirichletType_lt hr, p.le_u_dirichletType_succ r⟩
        ⟨p.u_lt_succ n, le_rfl⟩ (p.le_u_dirichletType_succ r)
    have hsup : ENNReal.ofReal (dirichletToNeumann p r) ≤ neumannThresholdSup p :=
      (ENNReal.ofReal_le_ofReal hle).trans
        (le_iSup (fun m ↦ ENNReal.ofReal (neumannThreshold p m)) _)
    exact hsup.trans_lt hb

private def neumannBoundaryTemp (p : StefanParams) (n : ℕ) (ξ : Fin n → ℝ) (bN : ℝ) : ℝ :=
  match n with
  | 0 => p.u 0 - p.a 0 * bN * Real.sqrt Real.pi / p.k 0
  | m + 1 =>
    p.u (m + 1) - p.a (m + 1) * bN * Real.sqrt Real.pi / p.k (m + 1) *
      stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))

/-- Type characterization for any self-similar solution of the Stefan–Neumann problem: if `(n, ξ)`
is a self-similar Neumann solution witness for `bN < 0`, then `\gamma_n < -bN ≤ \gamma_{n+1}` and
the solution coincides with `dirichletSolution p uD` where `\Phi^{DN}(uD) = -bN`. -/
theorem selfSimilarNeumannSol_type_bounds (p : StefanParams) {bN : ℝ} (hbN : bN < 0)
    {n : ℕ} {ξ : Fin n → ℝ} (hcone : ξ ∈ stefanCone n)
    (hconn : selfSimilarNeumannTemp p n ξ bN 0 ≤ p.u (n + 1))
    (hjump : ∀ j : Fin n, neumannJumpEqs p n bN ξ j = 0) :
    neumannThreshold p n < -bN ∧ -bN ≤ neumannThreshold p (n + 1) ∧
      ∃ uD : ℝ, uD ∈ Set.Ioc (p.u n) (p.u (n + 1)) ∧
        dirichletToNeumann p uD = -bN ∧
        selfSimilarNeumannTemp p n ξ bN = dirichletSolution p uD := by
  let uD := neumannBoundaryTemp p n ξ bN
  have h0_eq : selfSimilarNeumannTemp p n ξ bN 0 = uD := by
    rw [selfSimilarNeumannTemp_eq, selfSimilarTemp_zero p hcone]
    rfl
  have huD_hi : uD ≤ p.u (n + 1) := h0_eq ▸ hconn
  have huD_lo : p.u n < uD := by
    cases n with
    | zero =>
      change p.u 0 < p.u 0 - p.a 0 * bN * Real.sqrt Real.pi / p.k 0
      have hpos : 0 < p.a 0 * (-bN) * Real.sqrt Real.pi / p.k 0 :=
        div_pos (mul_pos (mul_pos (p.a_pos 0) (neg_pos.mpr hbN))
          (Real.sqrt_pos.mpr Real.pi_pos)) (p.k_pos 0)
      linarith [show p.u 0 - p.a 0 * bN * Real.sqrt Real.pi / p.k 0 =
        p.u 0 + p.a 0 * (-bN) * Real.sqrt Real.pi / p.k 0 by ring]
    | succ m =>
      change p.u (m + 1) < p.u (m + 1) - p.a (m + 1) * bN * Real.sqrt Real.pi / p.k (m + 1) *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))
      have hFpos : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
        stefanF_pos (div_pos (hcone.2 _) (p.a_pos (m + 1)))
      have hpos : 0 < p.a (m + 1) * (-bN) * Real.sqrt Real.pi / p.k (m + 1) *
          stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
        mul_pos (div_pos (mul_pos (mul_pos (p.a_pos (m + 1)) (neg_pos.mpr hbN))
          (Real.sqrt_pos.mpr Real.pi_pos)) (p.k_pos (m + 1))) hFpos
      linarith [show p.u (m + 1) - p.a (m + 1) * bN * Real.sqrt Real.pi / p.k (m + 1) *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) =
        p.u (m + 1) + p.a (m + 1) * (-bN) * Real.sqrt Real.pi / p.k (m + 1) *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) by ring]
  have hξ_eq : dirichletMinimizer p n uD = ξ := by
    cases n with
    | zero => exact Subsingleton.elim _ _
    | succ m =>
      refine dirichletMinimizer_eq_of_jumpEqs_zero p (m + 1) huD_lo hcone fun j ↦ ?_
      have harg : p.u (m + 1) - p.a (m + 1) * bN * Real.sqrt Real.pi / p.k (m + 1) *
          stefanF (ξ ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ / p.a (m + 1)) =
          uD := rfl
      rw [← harg, ← neumannJumpEqs_eq_dirichletJumpEqs p (Nat.succ_pos m) hcone bN j]
      exact hjump j
  have hapos : p.a n ≠ 0 := (p.a_pos n).ne'
  have hkpos : p.k n ≠ 0 := (p.k_pos n).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hdn_eq : dirichletToNeumannPhase p n uD = -bN := by
    cases n with
    | zero =>
      rw [dirichletToNeumannPhase_zero]
      change p.k 0 * (p.u 0 - p.a 0 * bN * Real.sqrt Real.pi / p.k 0 - p.u 0) /
        (p.a 0 * Real.sqrt Real.pi) = -bN
      field_simp [hapos, hkpos, hpi]
      ring
    | succ m =>
      rw [dirichletToNeumannPhase_succ, hξ_eq]
      change p.k (m + 1) * (p.u (m + 1) - p.a (m + 1) * bN * Real.sqrt Real.pi / p.k (m + 1) *
        stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) - p.u (m + 1)) /
        (p.a (m + 1) * Real.sqrt Real.pi *
          stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1))) = -bN
      have hFpos : 0 < stefanF (ξ ⟨m, Nat.lt_succ_self m⟩ / p.a (m + 1)) :=
        stefanF_pos (div_pos (hcone.2 _) (p.a_pos (m + 1)))
      field_simp [hapos, hkpos, hpi, hFpos.ne']
      ring
  have hth_lo : neumannThreshold p n < -bN := by
    rw [← hdn_eq]
    exact neumannThreshold_lt_dirichletToNeumannPhase p n huD_lo
  have hth_hi : -bN ≤ neumannThreshold p (n + 1) := by
    rw [← hdn_eq, ← dirichletToNeumannPhase_u_succ]
    exact (strictMonoOn_dirichletToNeumannPhase p n).monotoneOn
      ⟨huD_lo, huD_hi⟩ ⟨p.u_lt_succ n, le_rfl⟩ huD_hi
  have hdn_glob : dirichletToNeumann p uD = -bN := by
    rw [dirichletToNeumann_eq_phase p ⟨huD_lo, huD_hi⟩, hdn_eq]
  have hsol : selfSimilarNeumannTemp p n ξ bN = dirichletSolution p uD := by
    ext x
    rw [selfSimilarNeumannTemp_eq, dirichletSolution_def,
      p.dirichletType_eq_of_mem huD_lo huD_hi, hξ_eq]
    rfl
  exact ⟨hth_lo, hth_hi, uD, ⟨huD_lo, huD_hi⟩, hdn_glob, hsol⟩

/-- Necessity of `-bN < \gamma_\infty` (`EPanov1.tex` §2): any self-similar solution of the
Stefan–Neumann problem with `bN < 0` satisfies `ENNReal.ofReal (-bN) < neumannThresholdSup p`. -/
theorem neumann_flux_lt_thresholdSup_of_sol (p : StefanParams) {bN : ℝ} (hbN : bN < 0)
    {U : ℝ → ℝ} (hU : IsSelfSimilarNeumannSol p bN U) :
    ENNReal.ofReal (-bN) < neumannThresholdSup p := by
  rcases hU with ⟨n, ξ, hcone, hconn, hjump, _⟩
  obtain ⟨_, hth_hi, _⟩ := selfSimilarNeumannSol_type_bounds p hbN hcone hconn hjump
  have hstrict : neumannThreshold p (n + 1) < neumannThreshold p (n + 2) :=
    neumannThreshold_strictMono p (Nat.lt_succ_self (n + 1))
  have hpos2 : 0 < neumannThreshold p (n + 2) := neumannThreshold_pos p (by omega)
  have hlt_enn : ENNReal.ofReal (-bN) < ENNReal.ofReal (neumannThreshold p (n + 2)) :=
    (ENNReal.ofReal_lt_ofReal_iff hpos2).mpr (hth_hi.trans_lt hstrict)
  exact hlt_enn.trans_le (le_iSup (fun m ↦ ENNReal.ofReal (neumannThreshold p m)) (n + 2))

/-- Uniqueness of self-similar solutions to the Stefan–Neumann problem for `bN < 0`. -/
theorem unique_selfSimilarNeumannSol (p : StefanParams) {bN : ℝ} (hbN : bN < 0)
    {U₁ U₂ : ℝ → ℝ} (hU₁ : IsSelfSimilarNeumannSol p bN U₁)
    (hU₂ : IsSelfSimilarNeumannSol p bN U₂) :
    U₁ = U₂ := by
  rcases hU₁ with ⟨n₁, ξ₁, hcone₁, hconn₁, hjump₁, rfl⟩
  rcases hU₂ with ⟨n₂, ξ₂, hcone₂, hconn₂, hjump₂, rfl⟩
  obtain ⟨_, _, uD₁, hm₁, hdn₁, hsol₁⟩ :=
    selfSimilarNeumannSol_type_bounds p hbN hcone₁ hconn₁ hjump₁
  obtain ⟨_, _, uD₂, hm₂, hdn₂, hsol₂⟩ :=
    selfSimilarNeumannSol_type_bounds p hbN hcone₂ hconn₂ hjump₂
  have hu₁_gt : p.u 0 < uD₁ := (p.u_le_of_le (Nat.zero_le n₁)).trans_lt hm₁.1
  have hu₂_gt : p.u 0 < uD₂ := (p.u_le_of_le (Nat.zero_le n₂)).trans_lt hm₂.1
  have hu_eq : uD₁ = uD₂ :=
    (strictMonoOn_dirichletToNeumann p).injOn hu₁_gt hu₂_gt (hdn₁.trans hdn₂.symm)
  rw [hsol₁, hsol₂, hu_eq]

/-- `Theorem 2.1`: for any Neumann data `b_N < 0` with `-b_N ∈ (0, \gamma_\infty)`,
there exists a unique self-similar solution of the multi-phase Stefan–Neumann problem
`\eqref{1}`, `\eqref{St}`, `\eqref{Neu}`. -/
theorem existsUnique_selfSimilarNeumannSol (p : StefanParams) {bN : ℝ} (hbN : bN < 0)
    (hlt : ENNReal.ofReal (-bN) < neumannThresholdSup p) :
    ∃! U : ℝ → ℝ, IsSelfSimilarNeumannSol p bN U := by
  have hs_pos : 0 < -bN := neg_pos.mpr hbN
  rw [neumannThresholdSup_def, lt_iSup_iff] at hlt
  obtain ⟨N, hN⟩ := hlt
  have hN_gt : -bN < neumannThreshold p N :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs_pos.le).mp hN
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp at hN_gt
    linarith
  have huN_gt : p.u 0 < p.u N := p.u_lt_of_lt hN_pos
  have hev_lt : ∀ᶠ r in 𝓝[Set.Ioi (p.u 0)] (p.u 0), dirichletToNeumann p r < -bN :=
    (tendsto_dirichletToNeumann_right_u0 p).eventually (eventually_lt_nhds hs_pos)
  obtain ⟨rLo, hdn_rLo, hrLo_gt, hrLo_lt⟩ :=
    (hev_lt.and (Ioo_mem_nhdsGT huN_gt)).exists
  have hdn_rHi : -bN ≤ dirichletToNeumann p (p.u N) := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN_pos) with ⟨m, rfl⟩
    rw [dirichletToNeumann_u_succ]
    exact hN_gt.le
  have hsub : Set.Icc rLo (p.u N) ⊆ Set.Ioi (p.u 0) :=
    fun _ hr ↦ hrLo_gt.trans_le hr.1
  obtain ⟨r, hr_mem, hdn_r⟩ := intermediate_value_Icc hrLo_lt.le
    ((continuousOn_dirichletToNeumann p).mono hsub) ⟨hdn_rLo.le, hdn_rHi⟩
  have hr_gt : p.u 0 < r := hrLo_gt.trans_le hr_mem.1
  let n := p.dirichletType r
  have hr_phase : r ∈ Set.Ioc (p.u n) (p.u (n + 1)) :=
    ⟨p.u_dirichletType_lt hr_gt, p.le_u_dirichletType_succ r⟩
  have hdn_phase : dirichletToNeumannPhase p n r = -bN := by
    rw [← dirichletToNeumann_eq_phase p hr_phase, hdn_r]
  have hsol : IsSelfSimilarNeumannSol p bN (dirichletSolution p r) := by
    have h1 := dirichletSolution_isSelfSimilarNeumannSol p n hr_phase
    rwa [hdn_phase, neg_neg] at h1
  exact ⟨dirichletSolution p r, hsol, fun V hV ↦ unique_selfSimilarNeumannSol p hbN hV hsol⟩

/-! ### `Example 2.1`: Finite threshold supremum `\gamma_\infty = 2 / \sqrt{\pi} < +\infty` -/

/-- Stefan problem parameters for `Example 2.1` (`EPanov1.tex` lines 491–503, with corrected
diffusivity `a_i ≡ 1`): `u_i = i`, `a_i ≡ 1`, `k_i = 2^{-i}`, `d_i ≡ 0`. -/
def example21Params : StefanParams where
  u i := (i : ℝ)
  a _ := 1
  k i := (2 : ℝ) ^ (-(i : ℤ))
  d _ := 0
  u_strictMono _ _ hij := Nat.cast_lt.mpr hij
  u_tendsto := tendsto_natCast_atTop_atTop
  a_pos _ := zero_lt_one
  k_pos i := zpow_pos two_pos (-(i : ℤ))
  d_nonneg _ _ := le_rfl

private lemma example21Params_u (i : ℕ) : example21Params.u i = (i : ℝ) := rfl
private lemma example21Params_a (i : ℕ) : example21Params.a i = 1 := rfl
private lemma example21Params_k (i : ℕ) : example21Params.k i = (2 : ℝ) ^ (-(i : ℤ)) := rfl
private lemma example21Params_d (i : ℕ) : example21Params.d i = 0 := rfl

private lemma half_pow_strictAnti : StrictAnti (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [pow_succ]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
  linarith

/-- Normalized error-function values `F(\xi_j)` for the exact Dirichlet minimizer at
`u_D = u_{m+2} = m + 2` in `Example 2.1`. -/
def example21FVal (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  ((1 / 2 : ℝ) ^ (j.val + 1) - (1 / 2 : ℝ) ^ (m + 2)) / (1 - (1 / 2 : ℝ) ^ (m + 2))

private lemma example21FVal_pos (m : ℕ) (j : Fin (m + 1)) : 0 < example21FVal m j := by
  dsimp only [example21FVal]
  have hq_lt : (1 / 2 : ℝ) ^ (m + 2) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hnum : (1 / 2 : ℝ) ^ (m + 2) < (1 / 2 : ℝ) ^ (j.val + 1) :=
    half_pow_strictAnti (by omega)
  exact div_pos (sub_pos.mpr hnum) (sub_pos.mpr hq_lt)

private lemma example21FVal_lt_one (m : ℕ) (j : Fin (m + 1)) : example21FVal m j < 1 := by
  dsimp only [example21FVal]
  have hq_lt : (1 / 2 : ℝ) ^ (m + 2) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hle : (1 / 2 : ℝ) ^ (j.val + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  rw [div_lt_one (sub_pos.mpr hq_lt)]
  linarith

private lemma example21FVal_strictAnti (m : ℕ) : StrictAnti (example21FVal m) := by
  intro a b hab
  dsimp only [example21FVal]
  have hq_lt : (1 / 2 : ℝ) ^ (m + 2) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  refine div_lt_div_of_pos_right ?_ (sub_pos.mpr hq_lt)
  have hpow : (1 / 2 : ℝ) ^ (b.val + 1) < (1 / 2 : ℝ) ^ (a.val + 1) :=
    half_pow_strictAnti (Nat.succ_lt_succ hab)
  linarith

/-- Exact closed-form Dirichlet free-boundary minimizer at `u_D = u_{m+2} = m + 2` in
`Example 2.1`. -/
theorem dirichletMinimizer_example21Params (m : ℕ) :
    dirichletMinimizer example21Params (m + 1) (example21Params.u (m + 2)) =
      fun j : Fin (m + 1) ↦ stefanFInv (example21FVal m j) := by
  let ξStar : Fin (m + 1) → ℝ := fun j ↦ stefanFInv (example21FVal m j)
  have hmem_Ioo : ∀ j : Fin (m + 1), example21FVal m j ∈ Set.Ioo (-1 : ℝ) 1 :=
    fun j ↦ ⟨by linarith [example21FVal_pos m j], example21FVal_lt_one m j⟩
  have hF_eq : ∀ j : Fin (m + 1), stefanF (ξStar j) = example21FVal m j :=
    fun j ↦ stefanF_stefanFInv (hmem_Ioo j)
  have hcone : ξStar ∈ stefanCone (m + 1) := by
    refine ⟨fun a b hab ↦ strictMonoOn_stefanFInv (hmem_Ioo b) (hmem_Ioo a)
      (example21FVal_strictAnti m hab), fun j ↦ ?_⟩
    rw [stefanFInv_pos_iff]
    exact ⟨example21FVal_pos m j, example21FVal_lt_one m j⟩
  have hq_lt : (1 / 2 : ℝ) ^ (m + 2) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hden_ne : 1 - (1 / 2 : ℝ) ^ (m + 2) ≠ 0 := (sub_pos.mpr hq_lt).ne'
  refine dirichletMinimizer_eq_of_jumpEqs_zero example21Params (m + 1)
    (example21Params.u_lt_succ (m + 1)) hcone fun j ↦ ?_
  rw [dirichletJumpEqs_def]
  simp only [example21Params_u, example21Params_a, example21Params_k, example21Params_d,
    div_one, zero_mul, zero_div, zero_add]
  have hu1 : ((j.val + 1 : ℕ) : ℝ) - (j.val : ℝ) = 1 := by push_cast; ring
  have huNext : (if j.val + 1 = m + 1 then ((m + 2 : ℕ) : ℝ) else ((j.val + 2 : ℕ) : ℝ)) -
      ((j.val + 1 : ℕ) : ℝ) = 1 := by
    by_cases h : j.val + 1 = m + 1
    · have hj_eq : (j.val : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : j.val = m)
      rw [ite_eq_left h]
      push_cast
      rw [hj_eq]
      ring
    · rw [ite_eq_right h]; push_cast; ring
  rw [hu1, huNext, mul_one, mul_one]
  have hk_j : (2 : ℝ) ^ (-(j.val : ℤ)) = (1 / 2 : ℝ) ^ j.val := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hk_j1 : (2 : ℝ) ^ (-((j.val + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (j.val + 1) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  rw [hk_j, hk_j1]
  have hnum_diff :
      (if h : j.val + 1 < m + 1 then stefanF (ξStar ⟨j.val + 1, h⟩) else 0) -
        stefanF (ξStar j) =
      -((1 / 2 : ℝ) ^ (j.val + 2)) / (1 - (1 / 2 : ℝ) ^ (m + 2)) := by
    by_cases hlt : j.val + 1 < m + 1
    · rw [dite_eq_left hlt, hF_eq, hF_eq]
      dsimp only [example21FVal]
      rw [show j.val + 1 + 1 = j.val + 2 by omega]
      have hpow : (1 / 2 : ℝ) ^ (j.val + 1) = 2 * (1 / 2 : ℝ) ^ (j.val + 2) := by
        rw [show j.val + 2 = (j.val + 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      field_simp [hden_ne]
      ring
    · have heq : j.val = m := by omega
      rw [dite_eq_right hlt, hF_eq]
      dsimp only [example21FVal]
      rw [heq]
      have hpow : (1 / 2 : ℝ) ^ (m + 1) = 2 * (1 / 2 : ℝ) ^ (m + 2) := by
        rw [pow_succ]; ring
      rw [hpow]
      field_simp [hden_ne]
      ring
  have hden_diff : lowerF example21Params ξStar j - upperF example21Params ξStar j =
      -((1 / 2 : ℝ) ^ (j.val + 1)) / (1 - (1 / 2 : ℝ) ^ (m + 2)) := by
    rcases j with ⟨jv, hjv⟩
    cases jv with
    | zero =>
      rw [lowerF_eq, upperF_zero]
      simp only [example21Params_a, div_one, hF_eq]
      dsimp only [example21FVal]
      field_simp [hden_ne]
      ring
    | succ r =>
      rw [lowerF_eq, upperF_succ]
      simp only [example21Params_a, div_one, hF_eq]
      dsimp only [example21FVal]
      have hpow : (1 / 2 : ℝ) ^ (r + 1) = 2 * (1 / 2 : ℝ) ^ (r + 1 + 1) := by
        rw [pow_succ]; ring
      rw [hpow]
      field_simp [hden_ne]
      ring
  rw [hnum_diff, hden_diff, one_mul, one_mul]
  have hp1 : (1 / 2 : ℝ) ^ (j.val + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp2 : (1 / 2 : ℝ) ^ (j.val + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hp0 : (1 / 2 : ℝ) ^ j.val ≠ 0 := pow_ne_zero _ (by norm_num)
  have hstep1 : (1 / 2 : ℝ) ^ (j.val + 1) = (1 / 2 : ℝ) ^ j.val * (1 / 2) := pow_succ _ _
  have hstep2 : (1 / 2 : ℝ) ^ (j.val + 2) = (1 / 2 : ℝ) ^ j.val * (1 / 2) * (1 / 2) := by
    rw [pow_succ, pow_succ]
  field_simp [hden_ne, hp1, hp2, hp0]
  rw [hstep2, hstep1]
  ring

/-- Closed-form Neumann threshold fluxes `\gamma_n = (2 - 2^{1 - n}) / \sqrt{\pi}` in
`Example 2.1`. -/
theorem neumannThreshold_example21Params (n : ℕ) :
    neumannThreshold example21Params n =
      (2 - (2 : ℝ) ^ (1 - (n : ℤ))) / Real.sqrt Real.pi := by
  have hzpow : (2 : ℝ) ^ (1 - (n : ℤ)) = 2 * (1 / 2 : ℝ) ^ n := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast, div_eq_mul_inv, one_div, inv_pow]
  rw [hzpow]
  rcases n with _ | _ | m
  · simp [neumannThreshold_zero]
  · rw [neumannThreshold_one]
    simp only [example21Params_u, example21Params_a, example21Params_k,
      Nat.cast_zero, Nat.cast_one, sub_zero, mul_one, one_mul]
    ring
  · rw [neumannThreshold_succ_succ, dirichletMinimizer_example21Params m]
    simp only [example21Params_u, example21Params_a, example21Params_k, div_one]
    rw [stefanF_stefanFInv ⟨by linarith [example21FVal_pos m ⟨m, Nat.lt_succ_self m⟩],
      example21FVal_lt_one m ⟨m, Nat.lt_succ_self m⟩⟩]
    dsimp only [example21FVal]
    have hu : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
    have hk : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (1 / 2 : ℝ) ^ (m + 1) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [hu, hk, mul_one, one_mul]
    have hq_lt : (1 / 2 : ℝ) ^ (m + 2) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hden_ne : 1 - (1 / 2 : ℝ) ^ (m + 2) ≠ 0 := (sub_pos.mpr hq_lt).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hp2 : (1 / 2 : ℝ) ^ (m + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpow1 : (1 / 2 : ℝ) ^ (m + 1) = 2 * (1 / 2 : ℝ) ^ (m + 2) := by
      rw [pow_succ]; ring
    rw [hpow1]
    field_simp [hden_ne, hpi, hp2]
    ring

/-- Finite threshold supremum `\gamma_\infty = 2 / \sqrt{\pi} < +\infty` in `Example 2.1`
(`EPanov1.tex` line 501). -/
theorem neumannThresholdSup_example21Params :
    neumannThresholdSup example21Params = ENNReal.ofReal (2 / Real.sqrt Real.pi) := by
  apply le_antisymm
  · rw [neumannThresholdSup_def, iSup_le_iff]
    intro n
    rw [neumannThreshold_example21Params]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hpos : 0 ≤ (2 : ℝ) ^ (1 - (n : ℤ)) := zpow_nonneg (by norm_num) _
    linarith
  · have hlim_real : Tendsto (neumannThreshold example21Params) atTop
        (𝓝 (2 / Real.sqrt Real.pi)) := by
      have heq : neumannThreshold example21Params =
          fun n : ℕ ↦ (2 - 2 * (1 / 2 : ℝ) ^ n) / Real.sqrt Real.pi := by
        ext n
        rw [neumannThreshold_example21Params, zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast,
          div_eq_mul_inv, one_div, inv_pow]
        ring
      rw [heq]
      have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hnum : Tendsto (fun n : ℕ ↦ 2 - 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 (2 - 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)
      simpa using hnum.div_const (Real.sqrt Real.pi)
    have hlim_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (neumannThreshold example21Params n))
        atTop (𝓝 (ENNReal.ofReal (2 / Real.sqrt Real.pi))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hlim_real
    exact le_of_tendsto' hlim_enn fun n ↦
      le_iSup (fun m ↦ ENNReal.ofReal (neumannThreshold example21Params m)) n

/-- Counterexample verifying `README.md#formalization-notes`: no `StefanParams` instance can
have `a_i ≡ 0` as printed in `Example 2.1` (`EPanov1.tex` line 493), since standing assumptions
require `a_i > 0` (`StefanParams.a_pos`) and division by `0` collapses `F(x / 0) = F(0) = 0`. -/
theorem example21_zero_diffusivity_invalid :
    ¬∃ p : StefanParams, ∀ i : ℕ, p.a i = 0 := by
  rintro ⟨p, ha⟩
  linarith [p.a_pos 0, ha 0]

end Papers.arxiv_2608_10732

end
