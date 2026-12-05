module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Fabiano, Sedigheh Barootkoob,
   Hossein Lakzian, "Discontinuity at the fixed point in suprametric spaces", arXiv:2605.06694
   (v1), https://arxiv.org/abs/2605.06694v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06694.Continuity

import Mathlib.Tactic

/-!
# Ćirić and Sehgal Quasi-Contractions in Suprametric Spaces

This module formalizes Section 2 of Fabiano, Barootkoob, and Lakzian (`arXiv:2605.06694v1`):

1. **Ćirić quasi-contraction maximum**: `Papers.arxiv_2605_06694.ciricMax` and its monotonicity,
   nonnegativity, and fixed-point API.
2. **Ćirić's fixed point theorem in suprametric spaces (`\ref{sc}`)**: orbit boundedness under the
   suprametric step-size condition (`Papers.arxiv_2605_06694.ciric_orbit_bounded_of_step_bound`),
   Cauchy property via the induced metric `Suprametric.inducedMetricDist`
   (`Papers.arxiv_2605_06694.ciric_orbit_isCauchySeq_of_bounded`), and existence, uniqueness, and
   global Picard convergence (`Papers.arxiv_2605_06694.ciric_quasiContraction_fixedPoint` and
   `Papers.arxiv_2605_06694.ciric_quasiContraction_fixedPoint_uniform`).
3. **Sehgal's theorem (`\ref{t211}`) and constant-order Ćirić quasi-contractions (`\ref{sc1}`)**:
   `Papers.arxiv_2605_06694.sehgal_fixedPoint` and
   `Papers.arxiv_2605_06694.ciric_constOrder_fixedPoint` under $k$-continuity, $T$-orbital lower
   semicontinuity of $\mathfrak{D}$, or condition $(C; k)$.
4. **Section 2 examples and sharpness counterexamples**:
   - `Papers.arxiv_2605_06694.fourPointCiricExample` (four-point suprametric with $\rho = 1$),
   - `Papers.arxiv_2605_06694.intervalCubeCiricExample` ($[0, 2]$ with `mulAddDist 1 dist`),
   - `Papers.arxiv_2605_06694.discontinuousCiricCounterexample` ($T(x) = x/2$ for $x \neq 0$,
     $T(0) = 2$ on $[0, 2]$),
   - `Papers.arxiv_2605_06694.ciric_discontinuous_counterexample` and
     `Papers.arxiv_2605_06694.ciric_unbounded_counterexample`.

## Main declarations

- `Papers.arxiv_2605_06694.ciricMax`,
  `Papers.arxiv_2605_06694.ciric_orbit_bounded_of_step_bound`,
  `Papers.arxiv_2605_06694.ciric_orbit_isCauchySeq_of_bounded`.
- `Papers.arxiv_2605_06694.ciric_quasiContraction_fixedPoint`,
  `Papers.arxiv_2605_06694.ciric_quasiContraction_fixedPoint_uniform`.
- `Papers.arxiv_2605_06694.sehgal_fixedPoint`,
  `Papers.arxiv_2605_06694.ciric_constOrder_fixedPoint`.
- `Papers.arxiv_2605_06694.fourPointCiricExample`,
  `Papers.arxiv_2605_06694.intervalCubeCiricExample`,
  `Papers.arxiv_2605_06694.discontinuousCiricCounterexample`,
  `Papers.arxiv_2605_06694.ciric_discontinuous_counterexample`,
  `Papers.arxiv_2605_06694.ciric_unbounded_counterexample`.

## Source correspondence

- `supra-net-nsh.tex`:
  - Lines 398–412 (`\label{sc}`, `\eqref{M-def}`): `Papers.arxiv_2605_06694.ciricMax`,
    `Papers.arxiv_2605_06694.ciric_quasiContraction_fixedPoint`.
  - Lines 553–562 (four-point example): `Papers.arxiv_2605_06694.fourPointCiricExample`.
  - Lines 563–583 ($[0, 2]$ Berzig suprametric example):
    `Papers.arxiv_2605_06694.intervalCubeCiricExample`.
  - Lines 587–592: `Papers.arxiv_2605_06694.sehgal_fixedPoint`.
  - Lines 601–614: `Papers.arxiv_2605_06694.ciric_constOrder_fixedPoint`.
  - Lines 624–633 (discontinuous counterexample):
    `Papers.arxiv_2605_06694.discontinuousCiricCounterexample`.

## Formalization Notes

  - In Theorem `\ref{sc}` (`supra-net-nsh.tex`, lines 398–546), three implicit assumptions are
    needed for the statement and proof to hold as written:
    (a) in Step 1 (line 473), the algebraic bound
    $C(1 + \lambda + \rho \lambda C) + \lambda C_0(1 + \rho C)^2 \le C$ is invalid without a
    step-size bound $\rho \lambda d(x, T^{n(x)} x) < 1 - \lambda$ (which the authors explicitly
    verify in all three Section 2 examples on lines 560, 569, and 625, and which holds
    automatically in metric spaces $\rho = 0$); without orbit boundedness, Picard orbits can grow
    double-exponentially in a complete $\rho = 1$ suprametric space
    (`Papers.arxiv_2605_06694.ciric_unbounded_counterexample`);
    (b) in Step 3 (line 508), the source omits orbital continuity of $T$ (present in Ćirić 1983
    and in Theorems `\ref{t211}` and `\ref{sc1}`) and writes
    $\max_{0 \le j \le n^*} d(x^*, T^j x^*) = d(x^*, T^{n^*} x^*)$, which fails on the compact
    metric space $\{0\} \cup \{1/2^k : k \in \mathbb{N}\}$ with $T(0) = 1$,
    $T(1/2^k) = 1/2^{k+1}$ (`Papers.arxiv_2605_06694.ciric_discontinuous_counterexample`);
    (c) $\lambda \in [0, 1)$ is a uniform constant (or uniformly bounded below $1$).
  - In the final example of Section 2 (`supra-net-nsh.tex`, lines 624–633), line 628 claims
    $d(T^2 x, T^2 y) \le \frac{1}{2} M(x, y)$ holds for all $x, y \in [0, 2]$; at $(x, y) = (1, 0)$
    the left-hand side is $d(1/4, 1) = 3/4$ while the right-hand side is $\frac{1}{2} \cdot 1 = 1/2$
    (`Papers.arxiv_2605_06694.discontinuousCiricCounterexample`).
-/

@[expose] public section

open Filter Function Set Suprametric
open scoped Topology ENNReal

namespace Papers.arxiv_2605_06694

/-! ### Ćirić Quasi-Contraction Maximum -/

section CiricMax

variable {X : Type*}

/-- The Ćirić quasi-contraction maximum
$M(x, y) = \max\bigl(\{d(x, T^i y) : 0 \le i \le n\} \cup \{d(x, T^j x) : 0 \le j \le n\}\bigr)$
from `\eqref{M-def}`. -/
def ciricMax (d : X → X → ℝ) (T : X → X) (n : ℕ) (x y : X) : ℝ :=
  max ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦ d x (T^[i] y))
    ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun j ↦ d x (T^[j] x))

/-- Definitional unfolding of `ciricMax`. -/
lemma ciricMax_def (d : X → X → ℝ) (T : X → X) (n : ℕ) (x y : X) :
    ciricMax d T n x y =
      max ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦ d x (T^[i] y))
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun j ↦ d x (T^[j] x)) :=
  rfl

/-- Pointwise evaluation of `ciricMax`. -/
@[simp, grind =]
lemma ciricMax_apply (d : X → X → ℝ) (T : X → X) (n : ℕ) (x y : X) :
    ciricMax d T n x y =
      max ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦ d x (T^[i] y))
        ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun j ↦ d x (T^[j] x)) :=
  rfl

/-- Every orbit term $d(x, T^i y)$ with $i \le n$ is bounded above by `ciricMax d T n x y`. -/
lemma le_ciricMax_left (d : X → X → ℝ) (T : X → X) {n i : ℕ} (hi : i ≤ n) (x y : X) :
    d x (T^[i] y) ≤ ciricMax d T n x y :=
  le_trans
    (Finset.le_sup' (f := fun k ↦ d x (T^[k] y))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    (le_max_left _ _)

/-- Every self-orbit term $d(x, T^j x)$ with $j \le n$ is bounded above by `ciricMax d T n x y`. -/
lemma le_ciricMax_right (d : X → X → ℝ) (T : X → X) {n j : ℕ} (hj : j ≤ n) (x y : X) :
    d x (T^[j] x) ≤ ciricMax d T n x y :=
  le_trans
    (Finset.le_sup' (f := fun k ↦ d x (T^[k] x))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    (le_max_right _ _)

/-- Characterization of upper bounds on `ciricMax d T n x y`. -/
lemma ciricMax_le_iff {d : X → X → ℝ} {T : X → X} {n : ℕ} {x y : X} {c : ℝ} :
    ciricMax d T n x y ≤ c ↔
      (∀ i ≤ n, d x (T^[i] y) ≤ c) ∧ (∀ j ≤ n, d x (T^[j] x) ≤ c) := by
  simp only [ciricMax_apply, max_le_iff, Finset.sup'_le_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Nonnegativity of `ciricMax` in a suprametric space. -/
lemma ciricMax_nonneg {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) (T : X → X) (n : ℕ)
    (x y : X) : 0 ≤ ciricMax d T n x y :=
  (hd.nonneg x y).trans (by simpa using le_ciricMax_left d T (Nat.zero_le n) x y)

/-- At two fixed points $x, y$ of $T$, `ciricMax d T n x y` collapses to $d(x, y)$. -/
lemma ciricMax_fix {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d) {T : X → X} {x y : X}
    (hx : T x = x) (hy : T y = y) (n : ℕ) : ciricMax d T n x y = d x y := by
  refine le_antisymm (ciricMax_le_iff.mpr ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩) ?_
  · rw [Function.iterate_fixed hy]
  · rw [Function.iterate_fixed hx, hd.self x]
    exact hd.nonneg x y
  · simpa using le_ciricMax_left d T (Nat.zero_le n) x y

end CiricMax

/-! ### Orbit Boundedness, Cauchy Property, and Ćirić's Theorem (`\ref{sc}`) -/

section CiricTheorem

variable {X : Type*}

/-- **Step 1 of Theorem `\ref{sc}`**: If $T$ satisfies Ćirić's quasi-contraction inequality at
$x_0$ with order $n_0 \ge 1$ and constant $\lambda_0 \in [0, 1)$, and the suprametric step-size
condition $\rho \lambda_0 d(x_0, T^{n_0} x_0) < 1 - \lambda_0$ holds (automatic when $\rho = 0$),
then the forward orbit $\{T^k x_0 : k \in \mathbb{N}\}$ is $d$-bounded. -/
theorem ciric_orbit_bounded_of_step_bound {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {T : X → X} {x₀ : X} {n₀ : ℕ} {lam₀ : ℝ} (hlam₀0 : 0 ≤ lam₀)
    (hstep : ρ * lam₀ * d x₀ (T^[n₀] x₀) < 1 - lam₀)
    (hT : ∀ y : X, d (T^[n₀] x₀) (T^[n₀] y) ≤ lam₀ * ciricMax d T n₀ x₀ y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, d x₀ (T^[k] x₀) ≤ C := by
  set C₀ : ℝ :=
    (Finset.range (n₀ + 1)).sup' Finset.nonempty_range_add_one fun j ↦ d x₀ (T^[j] x₀)
  have hC₀_nonneg : 0 ≤ C₀ := by
    have h0 : d x₀ (T^[0] x₀) ≤ C₀ :=
      Finset.le_sup' (f := fun j ↦ d x₀ (T^[j] x₀)) (Finset.mem_range.mpr (Nat.zero_lt_succ n₀))
    simpa [hd.self x₀] using h0
  have hC₀_le : ∀ j ≤ n₀, d x₀ (T^[j] x₀) ≤ C₀ := fun j hj ↦
    Finset.le_sup' (f := fun k ↦ d x₀ (T^[k] x₀)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  set γ : ℝ := lam₀ * (1 + ρ * d x₀ (T^[n₀] x₀))
  have hγ0 : 0 ≤ γ :=
    mul_nonneg hlam₀0 (by linarith [mul_nonneg hd.rho_nonneg (hd.nonneg x₀ (T^[n₀] x₀))])
  have hγ1 : γ < 1 := by
    dsimp [γ]
    linarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set C : ℝ := C₀ / (1 - γ)
  have hC_nonneg : 0 ≤ C := div_nonneg hC₀_nonneg h1γ.le
  refine ⟨C, hC_nonneg, ?_⟩
  have hprefix : ∀ k : ℕ, ∀ s ≤ k, d x₀ (T^[s] x₀) ≤ C := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hs
      subst hs0
      simpa [hd.self x₀] using hC_nonneg
    | succ k _ =>
      set M : ℝ := (Finset.range (k + 2)).sup' Finset.nonempty_range_add_one fun a ↦ d x₀ (T^[a] x₀)
      have hM_le : ∀ a ≤ k + 1, d x₀ (T^[a] x₀) ≤ M := fun a ha ↦
        Finset.le_sup' (f := fun b ↦ d x₀ (T^[b] x₀)) (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))
      have hM_bound : M ≤ C₀ + γ * M := by
        refine (Finset.sup'_le_iff Finset.nonempty_range_add_one
          (fun a ↦ d x₀ (T^[a] x₀))).mpr fun s hs ↦ ?_
        have hsk : s ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        by_cases hsn : s ≤ n₀
        · have hM_nn : 0 ≤ M := (hd.nonneg x₀ (T^[s] x₀)).trans (hM_le s hsk)
          linarith [hC₀_le s hsn, mul_nonneg hγ0 hM_nn]
        · push Not at hsn
          have hn_le_s : n₀ ≤ s := le_of_lt hsn
          have hmax : ciricMax d T n₀ x₀ (T^[s - n₀] x₀) ≤ M := by
            refine ciricMax_le_iff.mpr ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
            · rw [← Function.iterate_add_apply]
              have hidx : i + (s - n₀) ≤ k + 1 := by omega
              exact hM_le _ hidx
            · exact hM_le j (hj.trans (hn_le_s.trans hsk))
          have hiter : T^[n₀] (T^[s - n₀] x₀) = T^[s] x₀ := by
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hn_le_s]
          have hq : d (T^[n₀] x₀) (T^[s] x₀) ≤ lam₀ * M := by
            rw [← hiter]
            exact (hT (T^[s - n₀] x₀)).trans (mul_le_mul_of_nonneg_left hmax hlam₀0)
          have htri := hd.triangle x₀ (T^[s] x₀) (T^[n₀] x₀)
          have hdn₀ : 0 ≤ d x₀ (T^[n₀] x₀) := hd.nonneg _ _
          have hprod :
              ρ * d x₀ (T^[n₀] x₀) * d (T^[n₀] x₀) (T^[s] x₀) ≤
                ρ * d x₀ (T^[n₀] x₀) * (lam₀ * M) := by
            have h1 : 0 ≤ ρ * d x₀ (T^[n₀] x₀) := mul_nonneg hd.rho_nonneg hdn₀
            exact mul_le_mul_of_nonneg_left hq h1
          have hstep_s : d x₀ (T^[s] x₀) ≤ d x₀ (T^[n₀] x₀) + γ * M := by
            dsimp [γ]
            linarith
          have hn₀_C₀ : d x₀ (T^[n₀] x₀) ≤ C₀ := hC₀_le n₀ le_rfl
          linarith
      have hMC : M ≤ C := by
        rw [le_div_iff₀ h1γ]
        linarith
      intro s hs
      exact (hM_le s hs).trans hMC
  exact fun k ↦ hprefix k k le_rfl

private lemma div_one_add_mul_le_of_le {ρ s t : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hst : s ≤ t) :
    s / (1 + ρ * s) ≤ t / (1 + ρ * t) := by
  have h1 : 0 < 1 + ρ * s := by nlinarith
  have h2 : 0 < 1 + ρ * t := by nlinarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

private lemma inducedMetricDist_ciric_contract {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {T : X → X} {n : ℕ} {x y : X} {C₁ lam Λ : ℝ}
    (hx_y : ∀ i ≤ n, d x (T^[i] y) ≤ C₁) (hx_x : ∀ j ≤ n, d x (T^[j] x) ≤ C₁)
    (hlam0 : 0 ≤ lam) (hlamΛ : lam ≤ Λ) (hΛ1 : Λ < 1)
    (hT : d (T^[n] x) (T^[n] y) ≤ lam * ciricMax d T n x y) :
    inducedMetricDist ρ d (T^[n] x) (T^[n] y) ≤
      (Λ * (1 + ρ * C₁) / (1 + ρ * Λ * C₁)) * ciricMax (inducedMetricDist ρ d) T n x y := by
  set t : ℝ := ciricMax d T n x y
  have ht0 : 0 ≤ t := ciricMax_nonneg hd T n x y
  have htC₁ : t ≤ C₁ := ciricMax_le_iff.mpr ⟨hx_y, hx_x⟩
  have hC₁0 : 0 ≤ C₁ := ht0.trans htC₁
  have hΛ0 : 0 ≤ Λ := hlam0.trans hlamΛ
  have hu : d (T^[n] x) (T^[n] y) ≤ Λ * t :=
    hT.trans (mul_le_mul_of_nonneg_right hlamΛ ht0)
  have h1 : inducedMetricDist ρ d (T^[n] x) (T^[n] y) ≤ (Λ * t) / (1 + ρ * (Λ * t)) :=
    div_one_add_mul_le_of_le hd.rho_nonneg (hd.nonneg _ _) hu
  have h2 :
      (Λ * t) / (1 + ρ * (Λ * t)) ≤
        (Λ * (1 + ρ * C₁) / (1 + ρ * Λ * C₁)) * (t / (1 + ρ * t)) := by
    have hd1 : 0 < 1 + ρ * (Λ * t) := by
      have hnn : 0 ≤ ρ * (Λ * t) := mul_nonneg hd.rho_nonneg (mul_nonneg hΛ0 ht0)
      linarith
    have hρΛC : 0 ≤ ρ * Λ * C₁ := mul_nonneg (mul_nonneg hd.rho_nonneg hΛ0) hC₁0
    have hd2 : 0 < 1 + ρ * Λ * C₁ := by linarith
    have hd3 : 0 < 1 + ρ * t := by
      have hnn : 0 ≤ ρ * t := mul_nonneg hd.rho_nonneg ht0
      linarith
    rw [div_mul_div_comm, div_le_div_iff₀ hd1 (mul_pos hd2 hd3)]
    have hdiff : 0 ≤ ρ * (1 - Λ) * (C₁ - t) :=
      mul_nonneg (mul_nonneg hd.rho_nonneg (by linarith)) (by linarith)
    have hΛt : 0 ≤ Λ * t := mul_nonneg hΛ0 ht0
    nlinarith
  have h3 : t / (1 + ρ * t) ≤ ciricMax (inducedMetricDist ρ d) T n x y := by
    have ht_den : 0 < 1 + ρ * t := by nlinarith [hd.rho_nonneg]
    rw [div_le_iff₀ ht_den]
    dsimp [t]
    rw [max_le_iff]
    constructor
    · have hs₁_le :
          ∀ i ∈ Finset.range (n + 1),
            d x (T^[i] y) ≤
              ciricMax (inducedMetricDist ρ d) T n x y * (1 + ρ * ciricMax d T n x y) := by
        intro i hi
        have hle := le_ciricMax_left (inducedMetricDist ρ d) T
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) x y
        rw [inducedMetricDist_apply] at hle
        have hden_i : 0 < 1 + ρ * d x (T^[i] y) := by
          nlinarith [hd.rho_nonneg, hd.nonneg x (T^[i] y)]
        have hdiv_i := (div_le_iff₀ hden_i).mp hle
        have hcm_nn : 0 ≤ ciricMax (inducedMetricDist ρ d) T n x y :=
          ciricMax_nonneg hd.isSuprametric_zero_inducedMetricDist T n x y
        have hi_le_t : d x (T^[i] y) ≤ ciricMax d T n x y :=
          le_ciricMax_left d T (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) x y
        have h1_le : 1 + ρ * d x (T^[i] y) ≤ 1 + ρ * ciricMax d T n x y := by
          nlinarith [hd.rho_nonneg]
        exact hdiv_i.trans (mul_le_mul_of_nonneg_left h1_le hcm_nn)
      exact (Finset.sup'_le_iff Finset.nonempty_range_add_one _).mpr hs₁_le
    · have hs₂_le :
          ∀ j ∈ Finset.range (n + 1),
            d x (T^[j] x) ≤
              ciricMax (inducedMetricDist ρ d) T n x y * (1 + ρ * ciricMax d T n x y) := by
        intro j hj
        have hle := le_ciricMax_right (inducedMetricDist ρ d) T
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x y
        rw [inducedMetricDist_apply] at hle
        have hden_j : 0 < 1 + ρ * d x (T^[j] x) := by
          nlinarith [hd.rho_nonneg, hd.nonneg x (T^[j] x)]
        have hdiv_j := (div_le_iff₀ hden_j).mp hle
        have hcm_nn : 0 ≤ ciricMax (inducedMetricDist ρ d) T n x y :=
          ciricMax_nonneg hd.isSuprametric_zero_inducedMetricDist T n x y
        have hj_le_t : d x (T^[j] x) ≤ ciricMax d T n x y :=
          le_ciricMax_right d T (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x y
        have h1_le : 1 + ρ * d x (T^[j] x) ≤ 1 + ρ * ciricMax d T n x y := by
          nlinarith [hd.rho_nonneg]
        exact hdiv_j.trans (mul_le_mul_of_nonneg_left h1_le hcm_nn)
      exact (Finset.sup'_le_iff Finset.nonempty_range_add_one _).mpr hs₂_le
  have hρΛC : 0 ≤ ρ * Λ * C₁ := mul_nonneg (mul_nonneg hd.rho_nonneg hΛ0) hC₁0
  have hΛ'0 : 0 ≤ Λ * (1 + ρ * C₁) / (1 + ρ * Λ * C₁) :=
    div_nonneg (mul_nonneg hΛ0 (by nlinarith [hd.rho_nonneg])) (by linarith)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hΛ'0))

/-- **Step 2 of Theorem `\ref{sc}`**: Any $d$-bounded forward orbit $\{T^k x_0 : k \in \mathbb{N}\}$
of a Ćirić quasi-contraction with uniformly bounded contractive constants
$\lambda(x) \le \Lambda < 1$ is a $d$-Cauchy sequence. -/
theorem ciric_orbit_isCauchySeq_of_bounded {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {T : X → X} {x₀ : X} {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ k : ℕ, d x₀ (T^[k] x₀) ≤ C)
    {n : X → ℕ} {lam : X → ℝ} {Λ : ℝ} (hΛ1 : Λ < 1)
    (hlam : ∀ x : X, 0 ≤ lam x ∧ lam x ≤ Λ)
    (hT : ∀ x y : X, d (T^[n x] x) (T^[n x] y) ≤ lam x * ciricMax d T (n x) x y) :
    IsCauchySeq d (fun k ↦ T^[k] x₀) := by
  set C₁ : ℝ := 2 * C + ρ * C ^ 2
  have hC₁0 : 0 ≤ C₁ := by positivity [hd.rho_nonneg]
  have hpair : ∀ p q : ℕ, d (T^[p] x₀) (T^[q] x₀) ≤ C₁ := by
    intro p q
    have htri := hd.triangle (T^[p] x₀) (T^[q] x₀) x₀
    have hp : d (T^[p] x₀) x₀ ≤ C := by rw [hd.symm]; exact hbound p
    have hq : d x₀ (T^[q] x₀) ≤ C := hbound q
    have hprod : ρ * d (T^[p] x₀) x₀ * d x₀ (T^[q] x₀) ≤ ρ * C ^ 2 := by
      have h1 : ρ * d (T^[p] x₀) x₀ ≤ ρ * C := mul_le_mul_of_nonneg_left hp hd.rho_nonneg
      have h2 := mul_le_mul h1 hq (hd.nonneg x₀ (T^[q] x₀)) (mul_nonneg hd.rho_nonneg hC)
      linarith [show ρ * C * C = ρ * C ^ 2 by ring]
    dsimp [C₁]
    linarith
  have hΛ0 : 0 ≤ Λ := (hlam x₀).1.trans (hlam x₀).2
  have hρΛC : 0 ≤ ρ * Λ * C₁ := mul_nonneg (mul_nonneg hd.rho_nonneg hΛ0) hC₁0
  set Λ' : ℝ := Λ * (1 + ρ * C₁) / (1 + ρ * Λ * C₁)
  have hden_pos : 0 < 1 + ρ * Λ * C₁ := by linarith
  have hΛ'0 : 0 ≤ Λ' :=
    div_nonneg (mul_nonneg hΛ0 (by nlinarith [hd.rho_nonneg])) hden_pos.le
  have hΛ'1 : Λ' < 1 := by
    rw [div_lt_one hden_pos]
    have hρC : 0 ≤ ρ * C₁ := mul_nonneg hd.rho_nonneg hC₁0
    nlinarith
  set D : X → X → ℝ := inducedMetricDist ρ d
  have hD_pair : ∀ p q : ℕ, D (T^[p] x₀) (T^[q] x₀) ≤ C₁ := fun p q ↦
    (hd.inducedMetricDist_le _ _).trans (hpair p q)
  have hD_contr :
      ∀ p q : ℕ,
        D (T^[n (T^[p] x₀)] (T^[p] x₀)) (T^[n (T^[p] x₀)] (T^[q] x₀)) ≤
          Λ' * ciricMax D T (n (T^[p] x₀)) (T^[p] x₀) (T^[q] x₀) := by
    intro p q
    refine inducedMetricDist_ciric_contract hd
      (fun i _ ↦ ?_) (fun j _ ↦ ?_) (hlam (T^[p] x₀)).1 (hlam (T^[p] x₀)).2 hΛ1
      (hT (T^[p] x₀) (T^[q] x₀))
    · rw [← Function.iterate_add_apply]
      exact hpair p (i + q)
    · rw [← Function.iterate_add_apply]
      exact hpair p (j + p)
  rw [hd.isCauchySeq_inducedMetricDist_iff]
  intro ε hε
  have hlim : Tendsto (fun s : ℕ ↦ 2 * (Λ' ^ s * C₁)) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hΛ'0 hΛ'1).mul_const C₁
    simpa using hpow.const_mul 2
  rcases (Metric.tendsto_atTop.mp hlim) ε hε with ⟨S, hS⟩
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ prev + n (T^[prev] x₀))
  have hdecay : ∀ s : ℕ, ∀ p ≥ idx s, D (T^[idx s] x₀) (T^[p] x₀) ≤ Λ' ^ s * C₁ := by
    intro s
    induction s with
    | zero =>
      intro p _
      simpa using hD_pair (idx 0) p
    | succ s ih =>
      intro p hp
      set a : ℕ := idx s
      set na : ℕ := n (T^[a] x₀)
      have hidx_succ : idx (s + 1) = a + na := rfl
      rw [hidx_succ] at hp ⊢
      have hiter_a : T^[a + na] x₀ = T^[na] (T^[a] x₀) := by
        rw [Nat.add_comm, Function.iterate_add_apply]
      have hiter_p : T^[p] x₀ = T^[na] (T^[p - na] x₀) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega)]
      rw [hiter_a, hiter_p]
      have hcm : ciricMax D T na (T^[a] x₀) (T^[p - na] x₀) ≤ Λ' ^ s * C₁ := by
        refine ciricMax_le_iff.mpr ⟨fun i _ ↦ ?_, fun j _ ↦ ?_⟩
        · rw [← Function.iterate_add_apply]
          exact ih (i + (p - na)) (by omega)
        · rw [← Function.iterate_add_apply]
          exact ih (j + a) (by omega)
      calc
        D (T^[na] (T^[a] x₀)) (T^[na] (T^[p - na] x₀))
            ≤ Λ' * ciricMax D T na (T^[a] x₀) (T^[p - na] x₀) := hD_contr a (p - na)
        _ ≤ Λ' * (Λ' ^ s * C₁) := mul_le_mul_of_nonneg_left hcm hΛ'0
        _ = Λ' ^ (s + 1) * C₁ := by rw [pow_succ']; ring
  refine ⟨idx S, fun p hp q hq ↦ ?_⟩
  have htri := hd.inducedMetricDist_triangle (T^[p] x₀) (T^[q] x₀) (T^[idx S] x₀)
  have hp' : inducedMetricDist ρ d (T^[p] x₀) (T^[idx S] x₀) ≤ Λ' ^ S * C₁ := by
    rw [hd.inducedMetricDist_symm]
    exact hdecay S p hp
  have hq' : inducedMetricDist ρ d (T^[idx S] x₀) (T^[q] x₀) ≤ Λ' ^ S * C₁ := hdecay S q hq
  have hS_lt := hS S le_rfl
  have hrhs_nn : 0 ≤ 2 * (Λ' ^ S * C₁) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hrhs_nn] at hS_lt
  linarith

private lemma ciric_fixedPoint_unique {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {T : X → X} {n : X → ℕ} {lam : X → ℝ} (hlam1 : ∀ x : X, lam x < 1)
    (hT : ∀ x y : X, d (T^[n x] x) (T^[n x] y) ≤ lam x * ciricMax d T (n x) x y)
    {x y : X} (hx : T x = x) (hy : T y = y) : x = y := by
  by_contra hxy
  have hpos : 0 < d x y := hd.pos_of_ne hxy
  have hfix : d x y ≤ lam x * d x y := by
    calc
      d x y = d (T^[n x] x) (T^[n x] y) := by
        rw [Function.iterate_fixed hx, Function.iterate_fixed hy]
      _ ≤ lam x * ciricMax d T (n x) x y := hT x y
      _ = lam x * d x y := by rw [ciricMax_fix hd hx hy]
  nlinarith [hlam1 x]

/-- **Theorem `\ref{sc}` (Ćirić quasi-contraction fixed point theorem in suprametric spaces)**:
Let $(X, d)$ be a nonempty complete suprametric space with constant $\rho \ge 0$, and let
$T : X \to X$ satisfy
$$d(T^{n(x)} x, T^{n(x)} y) \le \lambda(x) \cdot M(x, y)$$
with $0 \le \lambda(x) \le \Lambda < 1$, the suprametric step-size condition
$\rho \lambda(x) d(x, T^{n(x)} x) < 1 - \lambda(x)$ (which holds automatically when $\rho = 0$),
and $T$-orbital continuity along forward orbits. Then $T$ has a unique fixed point $x^* \in X$,
and for every $x_0 \in X$ the Picard iteration $T^k x_0$ converges to $x^*$. -/
theorem ciric_quasiContraction_fixedPoint [Nonempty X] {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) (hcomp : IsComplete d) {T : X → X} {n : X → ℕ} {lam : X → ℝ}
    {Λ : ℝ} (hΛ1 : Λ < 1) (hlam : ∀ x : X, 0 ≤ lam x ∧ lam x ≤ Λ)
    (hstep : ∀ x : X, ρ * lam x * d x (T^[n x] x) < 1 - lam x)
    (hcont : ∀ x₀ : X, IsTOrbitallyContinuousAt d T x₀)
    (hT : ∀ x y : X, d (T^[n x] x) (T^[n x] y) ≤ lam x * ciricMax d T (n x) x y) :
    ∃! xstar : X, T xstar = xstar ∧ ∀ x₀ : X, ConvergesTo d (fun k ↦ T^[k] x₀) xstar := by
  have hex : ∀ x₀ : X, ∃ u : X, T u = u ∧ ConvergesTo d (fun k ↦ T^[k] x₀) u := by
    intro x₀
    rcases ciric_orbit_bounded_of_step_bound hd (hlam x₀).1 (hstep x₀) (hT x₀) with ⟨C, hC, hb⟩
    have hcauchy := ciric_orbit_isCauchySeq_of_bounded hd hC hb hΛ1 hlam hT
    rcases hcomp _ hcauchy with ⟨u, hu⟩
    have hshift : ConvergesTo d (fun k ↦ T^[k + 1] x₀) u := hu.shift 1
    have hTlim : ConvergesTo d (fun k ↦ T^[k + 1] x₀) (T u) := by
      simpa [Function.iterate_succ_apply'] using hcont x₀ (fun k ↦ T^[k] x₀) u
        (fun k ↦ iterate_mem_orbitSet T x₀ k) hu
    exact ⟨u, hd.convergesTo_unique hTlim hshift, hu⟩
  rcases Classical.arbitrary X with x₀
  rcases hex x₀ with ⟨xstar, hxstar, _⟩
  refine ⟨xstar, ⟨hxstar, fun y₀ ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rcases hex y₀ with ⟨u, hu_fix, hu_conv⟩
    have heq : u = xstar :=
      ciric_fixedPoint_unique hd (fun x ↦ (hlam x).2.trans_lt hΛ1) hT hu_fix hxstar
    rwa [heq] at hu_conv
  · exact ciric_fixedPoint_unique hd (fun x ↦ (hlam x).2.trans_lt hΛ1) hT hy.1 hxstar

/-- Uniform-$\lambda$ specialization of `ciric_quasiContraction_fixedPoint` (`\ref{sc}`). -/
theorem ciric_quasiContraction_fixedPoint_uniform [Nonempty X] {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) (hcomp : IsComplete d) {T : X → X} {n : X → ℕ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hstep : ∀ x : X, ρ * lam * d x (T^[n x] x) < 1 - lam)
    (hcont : ∀ x₀ : X, IsTOrbitallyContinuousAt d T x₀)
    (hT : ∀ x y : X, d (T^[n x] x) (T^[n x] y) ≤ lam * ciricMax d T (n x) x y) :
    ∃! xstar : X, T xstar = xstar ∧ ∀ x₀ : X, ConvergesTo d (fun k ↦ T^[k] x₀) xstar :=
  ciric_quasiContraction_fixedPoint hd hcomp hlam1 (fun _ ↦ ⟨hlam0, le_rfl⟩) hstep hcont hT

end CiricTheorem

/-! ### Sehgal's Theorem (`\ref{t211}`) and Constant-Order Quasi-Contractions (`\ref{sc1}`) -/

section SehgalAndConstantOrder

variable {X : Type*}

/-- **Theorem `\ref{t211}` (Sehgal's fixed point theorem in suprametric spaces)**:
Let $(X, d)$ be a nonempty complete suprametric space and $T : X \to X$ be $T$-orbitally continuous
such that for each $x \in X$ there exists $n(x) \in \mathbb{N}$ with
$$d(T^{n(x)} y, T^{n(x)} x) \le \lambda \cdot d(y, x)$$
for all $y \in X$, where $0 \le \lambda < 1$ and $\rho \lambda d(x, T^{n(x)} x) < 1 - \lambda$.
Then $T$ has a unique fixed point $x^* \in X$ and $T^k x_0 \to x^*$ for every $x_0 \in X$. -/
theorem sehgal_fixedPoint [Nonempty X] {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    (hcomp : IsComplete d) {T : X → X} {n : X → ℕ} {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hstep : ∀ x : X, ρ * lam * d x (T^[n x] x) < 1 - lam)
    (hcont : ∀ x₀ : X, IsTOrbitallyContinuousAt d T x₀)
    (hT : ∀ x y : X, d (T^[n x] y) (T^[n x] x) ≤ lam * d y x) :
    ∃! xstar : X, T xstar = xstar ∧ ∀ x₀ : X, ConvergesTo d (fun k ↦ T^[k] x₀) xstar := by
  refine ciric_quasiContraction_fixedPoint_uniform hd hcomp hlam0 hlam1 hstep hcont fun x y ↦ ?_
  calc
    d (T^[n x] x) (T^[n x] y) = d (T^[n x] y) (T^[n x] x) := hd.symm _ _
    _ ≤ lam * d y x := hT x y
    _ = lam * d x y := by rw [hd.symm y x]
    _ ≤ lam * ciricMax d T (n x) x y :=
      mul_le_mul_of_nonneg_left
        (by simpa using le_ciricMax_left d T (Nat.zero_le (n x)) x y) hlam0

private lemma tendsto_disp_iterate_of_isCauchySeq {ρ : ℝ} {d : X → X → ℝ} (hd : IsSuprametric ρ d)
    {T : X → X} {x₀ : X} (hc : IsCauchySeq d (fun m ↦ T^[m] x₀)) :
    Tendsto (fun m ↦ disp d T (T^[m] x₀)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hc ε hε with ⟨N, hN⟩
  refine ⟨N, fun m hm ↦ ?_⟩
  have hlt : d (T^[m] x₀) (T^[m + 1] x₀) < ε := hN m hm (m + 1) (Nat.le_succ_of_le hm)
  have hnn : 0 ≤ disp d T (T^[m] x₀) := disp_nonneg hd T (T^[m] x₀)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, disp_apply,
    ← Function.iterate_succ_apply' T m x₀]
  exact hlt

/-- **Theorem `\ref{sc1}` (Constant-order Ćirić quasi-contractions in suprametric spaces)**:
Let $(X, d)$ be a nonempty complete suprametric space and let $T : X \to X$ satisfy the
constant-order quasi-contraction condition
$$d(T^n x, T^n y) \le \lambda \cdot M(x, y)$$
for all $x, y \in X$, where $0 \le \lambda < 1$ and $\rho \lambda d(x, T^n x) < 1 - \lambda$.
If at least one of the following holds:
- (i) $T$ is $k$-continuous for some $k \in \mathbb{N}$;
- (ii) $\mathfrak{D}(x) = d(x, T x)$ is $T$-orbitally lower semicontinuous at every $x_0 \in X$;
- (iii) $T$ satisfies condition $(C; k)$ for some $k \ge 0$,
then $T$ has a unique fixed point $u \in X$, and $T^m x_0 \to u$ for every $x_0 \in X$. -/
theorem ciric_constOrder_fixedPoint [Nonempty X] {ρ : ℝ} {d : X → X → ℝ}
    (hd : IsSuprametric ρ d) (hcomp : IsComplete d) {T : X → X} {n : ℕ} {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hstep : ∀ x : X, ρ * lam * d x (T^[n] x) < 1 - lam)
    (hT : ∀ x y : X, d (T^[n] x) (T^[n] y) ≤ lam * ciricMax d T n x y)
    (hreg :
      (∃ k : ℕ, IsKContinuous d k T) ∨
      (∀ x₀ : X, IsTOrbitallyLowerSemicontinuousAt d T (disp d T) x₀) ∨
      (∃ k : ℝ, SatisfiesConditionCK d k T)) :
    ∃! u : X, T u = u ∧ ∀ x₀ : X, ConvergesTo d (fun m ↦ T^[m] x₀) u := by
  have hex : ∀ x₀ : X, ∃ u : X, T u = u ∧ ConvergesTo d (fun m ↦ T^[m] x₀) u := by
    intro x₀
    rcases ciric_orbit_bounded_of_step_bound hd hlam0 (hstep x₀) (hT x₀) with ⟨C, hC, hb⟩
    have hcauchy :=
      ciric_orbit_isCauchySeq_of_bounded hd hC hb hlam1 (fun _ ↦ ⟨hlam0, le_rfl⟩) hT
    rcases hcomp _ hcauchy with ⟨u, hu⟩
    refine ⟨u, ?_, hu⟩
    rcases hreg with ⟨k, hk⟩ | hlsc | ⟨k, hck⟩
    · rcases hk with ⟨hk1, hcont_k⟩
      have hsub : ∀ m : ℕ, T^[k - 1] (T^[m] x₀) = T^[m + (k - 1)] x₀ := fun m ↦ by
        rw [← Function.iterate_add_apply, Nat.add_comm]
      have hsub' : ∀ m : ℕ, T^[k] (T^[m] x₀) = T^[m + k] x₀ := fun m ↦ by
        rw [← Function.iterate_add_apply, Nat.add_comm]
      have hy : ConvergesTo d (fun m ↦ T^[k - 1] (T^[m] x₀)) u := by
        simpa [hsub] using hu.shift (k - 1)
      have hTk : ConvergesTo d (fun m ↦ T^[m + k] x₀) (T u) := by
        simpa [hsub'] using hcont_k (fun m ↦ T^[m] x₀) u hy
      exact hd.convergesTo_unique hTk (hu.shift k)
    · exact satisfiesConditionCAt_of_orbitallyLsc hd (hlsc x₀) (fun m ↦ T^[m] x₀) u
        (fun m ↦ iterate_mem_orbitSet T x₀ m) hu (tendsto_disp_iterate_of_isCauchySeq hd hcauchy)
    · exact satisfiesConditionCAt_of_conditionCK hd hck x₀ (fun m ↦ T^[m] x₀) u
        (fun m ↦ iterate_mem_orbitSet T x₀ m) hu (tendsto_disp_iterate_of_isCauchySeq hd hcauchy)
  rcases Classical.arbitrary X with x₀
  rcases hex x₀ with ⟨u, hu_fix, _⟩
  refine ⟨u, ⟨hu_fix, fun y₀ ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rcases hex y₀ with ⟨v, hv_fix, hv_conv⟩
    have heq : v = u :=
      ciric_fixedPoint_unique hd (fun _ ↦ hlam1) hT hv_fix hu_fix
    rwa [heq] at hv_conv
  · exact ciric_fixedPoint_unique hd (fun _ ↦ hlam1) hT hy.1 hu_fix

end SehgalAndConstantOrder

/-! ### Section 2 Examples and Sharpness Counterexamples -/

section SectionTwoExamples

/-- Distance function on the four-point suprametric space (`supra-net-nsh.tex`, lines 553–562). -/
def fourPointDist (a b : Fin 4) : ℝ :=
  if a = b then 0 else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 3 else 1

/-- Self-mapping $T : \{0, 1, 2, 3\} \to \{0, 1, 2, 3\}$ with $T(0)=1, T(1)=2, T(2)=2, T(3)=0$
(`supra-net-nsh.tex`, line 558). -/
def fourPointMap : Fin 4 → Fin 4 := ![1, 2, 2, 0]

/-- Contractive iterate orders $n(0) = n(1) = 2$, $n(2) = n(3) = 3$
(`supra-net-nsh.tex`, line 560). -/
def fourPointOrder : Fin 4 → ℕ := ![2, 2, 3, 3]

private lemma fourPointDist_nonneg (a b : Fin 4) : 0 ≤ fourPointDist a b := by
  fin_cases a <;> fin_cases b <;> simp [fourPointDist]

private lemma fourPointDist_eq_zero_iff (a b : Fin 4) : fourPointDist a b = 0 ↔ a = b := by
  fin_cases a <;> fin_cases b <;> simp [fourPointDist]

private lemma fourPointDist_symm (a b : Fin 4) : fourPointDist a b = fourPointDist b a := by
  fin_cases a <;> fin_cases b <;> simp [fourPointDist]

private lemma fourPointDist_triangle (a b c : Fin 4) :
    fourPointDist a b ≤ fourPointDist a c + fourPointDist c b +
      1 * fourPointDist a c * fourPointDist c b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [fourPointDist] <;> norm_num

private lemma fourPoint_step_bound (t : Fin 4) :
    1 * (1 / 3 : ℝ) * fourPointDist t (fourPointMap^[fourPointOrder t] t) < 1 - 1 / 3 := by
  fin_cases t <;> simp [fourPointOrder, fourPointMap, fourPointDist] <;> norm_num

private lemma sup'_range_three (f : ℕ → ℝ) :
    (Finset.range 3).sup' Finset.nonempty_range_add_one f = max (max (f 0) (f 1)) (f 2) := by
  refine le_antisymm
    ((Finset.sup'_le_iff Finset.nonempty_range_add_one f).mpr fun i hi ↦ ?_)
    (max_le (max_le
      (Finset.le_sup' f (Finset.mem_range.mpr (by omega)))
      (Finset.le_sup' f (Finset.mem_range.mpr (by omega))))
      (Finset.le_sup' f (Finset.mem_range.mpr (by omega))))
  have hi3 : i < 3 := Finset.mem_range.mp hi
  interval_cases i <;> simp [le_max_iff]

private lemma sup'_range_four (f : ℕ → ℝ) :
    (Finset.range 4).sup' Finset.nonempty_range_add_one f =
      max (max (max (f 0) (f 1)) (f 2)) (f 3) := by
  refine le_antisymm
    ((Finset.sup'_le_iff Finset.nonempty_range_add_one f).mpr fun i hi ↦ ?_)
    (max_le (max_le (max_le
      (Finset.le_sup' f (Finset.mem_range.mpr (by omega)))
      (Finset.le_sup' f (Finset.mem_range.mpr (by omega))))
      (Finset.le_sup' f (Finset.mem_range.mpr (by omega))))
      (Finset.le_sup' f (Finset.mem_range.mpr (by omega))))
  have hi4 : i < 4 := Finset.mem_range.mp hi
  interval_cases i <;> simp [le_max_iff]

private lemma fourPoint_ciric_ineq (a b : Fin 4) :
    fourPointDist (fourPointMap^[fourPointOrder a] a) (fourPointMap^[fourPointOrder a] b) ≤
      (1 / 3 : ℝ) * ciricMax fourPointDist fourPointMap (fourPointOrder a) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [fourPointOrder, ciricMax, sup'_range_three, sup'_range_four,
      fourPointMap, fourPointDist]

/-- **Section 2, First Example (`supra-net-nsh.tex`, lines 553–562)**:
On the four-point set $X = \{0, 1, 2, 3\}$, `fourPointDist` is a complete suprametric with
constant $\rho = 1$ that is not an ordinary metric ($d(0, 1) = 3 > 2 = d(0, 2) + d(2, 1)$), and
`fourPointMap` satisfies Ćirić's quasi-contraction condition with $n = (2, 2, 3, 3)$ and
$\lambda = 1/3$, possessing the unique fixed point $2$ ($z$). -/
theorem fourPointCiricExample :
    IsSuprametric 1 fourPointDist ∧
    ¬ IsSuprametric 0 fourPointDist ∧
    IsComplete fourPointDist ∧
    (∀ t : Fin 4,
      1 * (1 / 3 : ℝ) * fourPointDist t (fourPointMap^[fourPointOrder t] t) < 1 - 1 / 3) ∧
    (∀ a b : Fin 4,
      fourPointDist (fourPointMap^[fourPointOrder a] a) (fourPointMap^[fourPointOrder a] b) ≤
        (1 / 3 : ℝ) * ciricMax fourPointDist fourPointMap (fourPointOrder a) a b) ∧
    (∃! u : Fin 4, fourPointMap u = u ∧ u = 2) := by
  refine ⟨⟨zero_le_one, fourPointDist_nonneg, fourPointDist_eq_zero_iff, fourPointDist_symm,
      fourPointDist_triangle⟩, ?_, ?_, fourPoint_step_bound, fourPoint_ciric_ineq, ?_⟩
  · intro h0
    have htri := h0.triangle 0 1 2
    simp [fourPointDist] at htri
    norm_num at htri
  · intro u hu
    rcases hu (1 / 2) (by norm_num) with ⟨N, hN⟩
    refine ⟨u N, ?_⟩
    rw [convergesTo_iff, Metric.tendsto_atTop]
    intro ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : fourPointDist (u n) (u N) < 1 / 2 := hN n hn N le_rfl
    have heq : u n = u N := by
      by_contra hne
      have hge : (1 : ℝ) ≤ fourPointDist (u n) (u N) := by
        generalize hun : u n = a
        generalize huN : u N = b
        have hab : a ≠ b := by rw [← hun, ← huN]; exact hne
        fin_cases a <;> fin_cases b <;> simp_all [fourPointDist]
      linarith
    simp [heq, fourPointDist, hε]
  · refine ⟨2, ⟨rfl, rfl⟩, fun y hy ↦ hy.2⟩

/-- Self-mapping $T(x) = x / 3$ on $[0, 2]$ (`supra-net-nsh.tex`, line 564). -/
noncomputable def intervalCubeMap (x : Set.Icc (0 : ℝ) 2) : Set.Icc (0 : ℝ) 2 :=
  ⟨x.1 / 3, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

@[simp, grind =]
lemma intervalCubeMap_val (x : Set.Icc (0 : ℝ) 2) : (intervalCubeMap x).1 = x.1 / 3 := rfl

private lemma intervalCubeMap_three_val (x : Set.Icc (0 : ℝ) 2) :
    (intervalCubeMap^[3] x).1 = x.1 / 27 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, intervalCubeMap_val]
  ring

/-- **Section 2, Second Example (`supra-net-nsh.tex`, lines 563–583)**:
On $X = [0, 2]$ equipped with Berzig's suprametric $\delta^1(x, y) = |x - y|(|x - y| + 1)$
($\rho = 2$), the map $T(x) = x / 3$ satisfies the step-size bound
$2 \lambda \delta^1(x, T^3 x) < 1 - \lambda$ and Ćirić's quasi-contraction condition of order
$n = 3$ with $\lambda = 29 / 27^2$, having unique fixed point $0$. -/
theorem intervalCubeCiricExample :
    let d : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 2 → ℝ := mulAddDist 1 dist
    let lam : ℝ := 29 / (27 : ℝ) ^ 2
    IsSuprametric 2 d ∧
    IsComplete d ∧
    (∀ x : Set.Icc (0 : ℝ) 2, 2 * lam * d x (intervalCubeMap^[3] x) < 1 - lam) ∧
    (∀ x y : Set.Icc (0 : ℝ) 2,
      d (intervalCubeMap^[3] x) (intervalCubeMap^[3] y) ≤
        lam * ciricMax d intervalCubeMap 3 x y) ∧
    (∃! u : Set.Icc (0 : ℝ) 2, intervalCubeMap u = u ∧ u.1 = 0) := by
  have : CompleteSpace (Set.Icc (0 : ℝ) 2) :=
    (isClosed_Icc (a := (0 : ℝ)) (b := (2 : ℝ))).completeSpace_coe
  have hd_supra : IsSuprametric 2 (mulAddDist (X := Set.Icc (0 : ℝ) 2) 1 dist) := by
    simpa using
      isSuprametric_mulAddDist_of_one_le le_rfl (isSuprametric_dist (X := Set.Icc (0 : ℝ) 2))
  refine ⟨hd_supra, isComplete_mulAddDist (X := Set.Icc (0 : ℝ) 2) zero_lt_one, ?_, ?_, ?_⟩
  · intro x
    have hx0 : 0 ≤ x.1 := x.2.1
    have hx2 : x.1 ≤ 2 := x.2.2
    simp only [mulAddDist_apply, Subtype.dist_eq, Real.dist_eq, intervalCubeMap_three_val]
    have habs : |x.1 - x.1 / 27| = 26 * x.1 / 27 := by
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [habs]
    nlinarith
  · intro x y
    have hx0 : 0 ≤ x.1 := x.2.1
    have hx2 : x.1 ≤ 2 := x.2.2
    have hy0 : 0 ≤ y.1 := y.2.1
    have hy2 : y.1 ≤ 2 := y.2.2
    have hxy_bound : |x.1 - y.1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hxy_nn : 0 ≤ |x.1 - y.1| := abs_nonneg _
    have hstep :
        mulAddDist 1 dist (intervalCubeMap^[3] x) (intervalCubeMap^[3] y) ≤
          (29 / (27 : ℝ) ^ 2) * mulAddDist 1 dist x y := by
      simp only [mulAddDist_apply, Subtype.dist_eq, Real.dist_eq, intervalCubeMap_three_val]
      have habs : |x.1 / 27 - y.1 / 27| = |x.1 - y.1| / 27 := by
        rw [show x.1 / 27 - y.1 / 27 = (x.1 - y.1) / 27 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 27)]
      rw [habs]
      nlinarith [sq_nonneg |x.1 - y.1|]
    have hcm : mulAddDist 1 dist x y ≤ ciricMax (mulAddDist 1 dist) intervalCubeMap 3 x y := by
      simpa using le_ciricMax_left (mulAddDist 1 dist) intervalCubeMap (Nat.zero_le 3) x y
    exact hstep.trans (mul_le_mul_of_nonneg_left hcm (by positivity))
  · refine ⟨⟨0, by norm_num⟩, ⟨Subtype.ext (by simp [intervalCubeMap_val]), rfl⟩,
      fun y hy ↦ Subtype.ext hy.2⟩

/-- Discontinuous self-mapping $T : [0, 2] \to [0, 2]$ defined by $T(0) = 2$ and $T(x) = x / 2$
for $x \neq 0$ (`supra-net-nsh.tex`, line 625). -/
noncomputable def discontinuousIntervalMap (x : Set.Icc (0 : ℝ) 2) : Set.Icc (0 : ℝ) 2 := by
  classical
  exact if x.1 = 0 then ⟨2, by norm_num⟩ else ⟨x.1 / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

private lemma discontinuousIntervalMap_zero :
    discontinuousIntervalMap ⟨0, by norm_num⟩ = ⟨2, by norm_num⟩ := by
  classical
  simp [discontinuousIntervalMap]

private lemma discontinuousIntervalMap_of_ne_zero {x : Set.Icc (0 : ℝ) 2} (hx : x.1 ≠ 0) :
    (discontinuousIntervalMap x).1 = x.1 / 2 := by
  classical
  simp [discontinuousIntervalMap, hx]

private lemma discontinuousIntervalMap_iter_pow_two (m : ℕ) :
    (discontinuousIntervalMap^[m] ⟨1, by norm_num⟩).1 = (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hne : (discontinuousIntervalMap^[m] ⟨1, by norm_num⟩).1 ≠ 0 := by
      rw [ih]
      positivity
    rw [discontinuousIntervalMap_of_ne_zero hne, ih]
    ring

private lemma tendsto_pow_half_zero : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- **Section 2, Final Counterexample (`supra-net-nsh.tex`, lines 624–633)**:
On $X = [0, 2]$ with Euclidean distance ($\rho = 1/2$), the map $T(x) = x / 2$ ($x \neq 0$),
$T(0) = 2$:
1. has no fixed point in $[0, 2]$;
2. is not $k$-continuous for any $k \in \mathbb{N}$;
3. fails $T$-orbital lower semicontinuity of $\mathfrak{D}(x) = d(x, T x)$ at $x_0 = 1$;
4. fails condition $(C; k)$ for every $k \ge 0$;
5. also violates `\eqref{1c1}` with $n = 2$, $\lambda = 1/2$ at $(x, y) = (1, 0)$ (where the
   left-hand side is $3/4 > 1/2$). -/
theorem discontinuousCiricCounterexample :
    IsSuprametric (1 / 2 : ℝ) (dist : Set.Icc (0 : ℝ) 2 → Set.Icc (0 : ℝ) 2 → ℝ) ∧
    (∀ x : Set.Icc (0 : ℝ) 2, discontinuousIntervalMap x ≠ x) ∧
    (∀ k : ℕ, ¬ IsKContinuous dist k discontinuousIntervalMap) ∧
    (¬ IsTOrbitallyLowerSemicontinuousAt dist discontinuousIntervalMap
      (disp dist discontinuousIntervalMap) ⟨1, by norm_num⟩) ∧
    (∀ k : ℝ, ¬ SatisfiesConditionCK dist k discontinuousIntervalMap) ∧
    ((1 / 2 : ℝ) *
        ciricMax dist discontinuousIntervalMap 2 ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ <
      dist (discontinuousIntervalMap^[2] ⟨1, by norm_num⟩)
        (discontinuousIntervalMap^[2] ⟨0, by norm_num⟩)) := by
  let x₁ : Set.Icc (0 : ℝ) 2 := ⟨1, by norm_num⟩
  let z₀ : Set.Icc (0 : ℝ) 2 := ⟨0, by norm_num⟩
  let seq : ℕ → Set.Icc (0 : ℝ) 2 := fun n ↦ discontinuousIntervalMap^[n] x₁
  have hseq_conv : ConvergesTo dist seq z₀ := by
    rw [convergesTo_iff]
    have hval : (fun n ↦ dist (seq n) z₀) = fun n ↦ (1 / 2 : ℝ) ^ n := by
      ext n
      simp only [seq, z₀, Subtype.dist_eq, Real.dist_eq, sub_zero]
      rw [discontinuousIntervalMap_iter_pow_two]
      exact abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
    rw [hval]
    exact tendsto_pow_half_zero
  have hdisp_seq : Tendsto (fun n ↦ disp dist discontinuousIntervalMap (seq n)) atTop (𝓝 0) := by
    have hval :
        (fun n ↦ disp dist discontinuousIntervalMap (seq n)) = fun n ↦ (1 / 2 : ℝ) ^ (n + 1) := by
      ext n
      simp only [disp_apply, seq, Subtype.dist_eq, Real.dist_eq]
      have hne : (discontinuousIntervalMap^[n] x₁).1 ≠ 0 := by
        rw [discontinuousIntervalMap_iter_pow_two]
        positivity
      rw [discontinuousIntervalMap_of_ne_zero hne, discontinuousIntervalMap_iter_pow_two]
      have hsub : (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ n / 2 = (1 / 2 : ℝ) ^ (n + 1) := by ring
      rw [hsub, abs_of_pos (by positivity)]
    rw [hval]
    exact tendsto_pow_half_zero.comp (tendsto_add_atTop_nat 1)
  have hdisp_z₀ : disp dist discontinuousIntervalMap z₀ = 2 := by
    simp only [disp_apply, z₀, discontinuousIntervalMap_zero, Subtype.dist_eq, Real.dist_eq]
    norm_num
  refine ⟨isSuprametric_dist.mono_const (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hfix
    by_cases hx0 : x.1 = 0
    · have hxeq : x = z₀ := Subtype.ext hx0
      rw [hxeq, discontinuousIntervalMap_zero] at hfix
      have hval := congrArg Subtype.val hfix
      norm_num at hval
    · have hval := congrArg Subtype.val hfix
      rw [discontinuousIntervalMap_of_ne_zero hx0] at hval
      exact hx0 (by linarith)
  · intro k hk
    rcases hk with ⟨_, hcont⟩
    have hshift1 : ConvergesTo dist (fun n ↦ discontinuousIntervalMap^[k - 1] (seq n)) z₀ := by
      have heq :
          (fun n ↦ discontinuousIntervalMap^[k - 1] (seq n)) = fun n ↦ seq (n + (k - 1)) := by
        ext n
        simp only [seq, ← Function.iterate_add_apply, Nat.add_comm]
      rw [heq]
      exact hseq_conv.shift (k - 1)
    have hshift2 :
        ConvergesTo dist (fun n ↦ discontinuousIntervalMap^[k] (seq n)) z₀ := by
      have heq : (fun n ↦ discontinuousIntervalMap^[k] (seq n)) = fun n ↦ seq (n + k) := by
        ext n
        simp only [seq, ← Function.iterate_add_apply, Nat.add_comm]
      rw [heq]
      exact hseq_conv.shift k
    have hTz₀ := hcont seq z₀ hshift1
    have heq_lim : discontinuousIntervalMap z₀ = z₀ :=
      isSuprametric_dist.convergesTo_unique hTz₀ hshift2
    rw [discontinuousIntervalMap_zero] at heq_lim
    have hval := congrArg Subtype.val heq_lim
    norm_num at hval
  · intro hlsc
    have hlim0 :
        Tendsto (fun n ↦ ENNReal.ofReal (disp dist discontinuousIntervalMap (seq n)))
          atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hdisp_seq
    have hle := hlsc seq z₀ (fun n ↦ iterate_mem_orbitSet discontinuousIntervalMap x₁ n) hseq_conv
    rw [hlim0.liminf_eq, hdisp_z₀] at hle
    norm_num at hle
  · intro k hck
    have hlim0 :
        Tendsto (fun n ↦ ENNReal.ofReal (disp dist discontinuousIntervalMap (seq n)))
          atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hdisp_seq
    have hle := hck.2 seq z₀ hseq_conv
    rw [hlim0.limsup_eq, mul_zero, hdisp_z₀] at hle
    norm_num at hle
  · have hT1_1 : (discontinuousIntervalMap^[1] x₁).1 = 1 / 2 := by
      simpa [x₁] using discontinuousIntervalMap_iter_pow_two 1
    have hT2_1 : (discontinuousIntervalMap^[2] x₁).1 = 1 / 4 := by
      have h := discontinuousIntervalMap_iter_pow_two 2
      norm_num at h
      exact h
    have hT1_0 : discontinuousIntervalMap^[1] z₀ = ⟨2, by norm_num⟩ := by
      simpa [z₀] using discontinuousIntervalMap_zero
    have hT2_0 : (discontinuousIntervalMap^[2] z₀).1 = 1 := by
      change (discontinuousIntervalMap (discontinuousIntervalMap^[1] z₀)).1 = 1
      rw [hT1_0, discontinuousIntervalMap_of_ne_zero (by norm_num)]
      norm_num
    have hcm_le : ciricMax dist discontinuousIntervalMap 2 x₁ z₀ ≤ 1 := by
      rw [ciricMax_le_iff]
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · interval_cases i
        · simp [x₁, z₀, Subtype.dist_eq]
        · simp only [Subtype.dist_eq, Real.dist_eq, x₁, hT1_0]
          norm_num
        · simp only [Subtype.dist_eq, Real.dist_eq, x₁, hT2_0]
          norm_num
      · interval_cases j
        · simp [x₁]
        · simp only [Subtype.dist_eq, Real.dist_eq, x₁, hT1_1]
          norm_num
        · simp only [Subtype.dist_eq, Real.dist_eq, x₁, hT2_1]
          norm_num
    have hlhs :
        dist (discontinuousIntervalMap^[2] x₁) (discontinuousIntervalMap^[2] z₀) = 3 / 4 := by
      simp only [Subtype.dist_eq, Real.dist_eq, hT2_1, hT2_0]
      norm_num
    change (1 / 2 : ℝ) * ciricMax dist discontinuousIntervalMap 2 x₁ z₀ <
      dist (discontinuousIntervalMap^[2] x₁) (discontinuousIntervalMap^[2] z₀)
    linarith

/-- Real embedding of $\{0\} \cup \{1 / 2^k : k \in \mathbb{N}\}$ indexed by `Option ℕ`. -/
noncomputable def optVal : Option ℕ → ℝ
  | none => 0
  | some k => (1 / 2 : ℝ) ^ k

/-- Induced Euclidean metric on `Option ℕ` (`none ↦ 0`, `some k ↦ 1 / 2^k`). -/
noncomputable def optDist (a b : Option ℕ) : ℝ := |optVal a - optVal b|

/-- Discontinuous shift on `Option ℕ` sending `none ↦ some 0` and `some k ↦ some (k + 1)`. -/
def optMap : Option ℕ → Option ℕ
  | none => some 0
  | some k => some (k + 1)

/-- Contractive iterate orders `optOrder none = 2`, `optOrder (some k) = k + 2`. -/
def optOrder : Option ℕ → ℕ
  | none => 2
  | some k => k + 2

private lemma optVal_injective : Function.Injective optVal := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some m =>
      simp only [optVal] at hab
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity]
  | some k =>
    cases b with
    | none =>
      simp only [optVal] at hab
      linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]
    | some m =>
      simp only [optVal] at hab
      have hinj :=
        pow_right_injective₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 1)
      exact congrArg some (hinj hab)

private lemma optMap_iter_none : ∀ m : ℕ, 1 ≤ m → optMap^[m] none = some (m - 1)
  | 0, h => by omega
  | 1, _ => rfl
  | m + 2, _ => by
    rw [Function.iterate_succ_apply']
    rw [optMap_iter_none (m + 1) (by omega)]
    rfl

private lemma optMap_iter_some (k m : ℕ) : optMap^[m] (some k) = some (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- **Sharpness counterexample for orbital continuity in Theorem `\ref{sc}`**:
On the compact metric space $X = \{0\} \cup \{1 / 2^k : k \in \mathbb{N}\}$ ($\rho = 0$), the map
$T(0) = 1$, $T(1/2^k) = 1/2^{k+1}$ satisfies Ćirić's quasi-contraction condition with
$n(0) = 2$, $n(1/2^k) = k + 2$, and $\lambda = 1/2$, yet has no fixed point because $T$ fails to
be orbitally continuous at $0$. -/
theorem ciric_discontinuous_counterexample :
    IsSuprametric 0 optDist ∧
    IsComplete optDist ∧
    (∀ x : Option ℕ, 1 ≤ optOrder x) ∧
    (∀ x y : Option ℕ,
      optDist (optMap^[optOrder x] x) (optMap^[optOrder x] y) ≤
        (1 / 2 : ℝ) * ciricMax optDist optMap (optOrder x) x y) ∧
    (∀ x : Option ℕ, optMap x ≠ x) := by
  refine ⟨isSuprametric_zero_iff.mpr ⟨fun _ _ ↦ abs_nonneg _, fun x y ↦ ?_,
      fun x y ↦ abs_sub_comm _ _, fun x y z ↦ abs_sub_le _ _ _⟩, ?_, ?_, ?_, ?_⟩
  · rw [optDist, abs_eq_zero, sub_eq_zero]
    exact optVal_injective.eq_iff
  · intro u hu
    by_cases hinf : ∀ N : ℕ, ∃ n ≥ N, u n = none
    · refine ⟨none, ?_⟩
      rw [convergesTo_iff, Metric.tendsto_atTop]
      intro ε hε
      rcases hu ε hε with ⟨N, hN⟩
      rcases hinf N with ⟨m, hm, hnone⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt : optDist (u n) none < ε := by
        simpa [hnone] using hN n hn m hm
      dsimp [optDist] at hlt ⊢
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
      exact hlt
    · push Not at hinf
      rcases hinf with ⟨N₀, hN₀⟩
      by_cases hbdd : ∃ K : ℕ, ∀ n ≥ N₀, ∃ k ≤ K, u n = some k
      · rcases hbdd with ⟨K, hK⟩
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (K + 1) := by positivity
        rcases hu ((1 / 2 : ℝ) ^ (K + 1)) hpos with ⟨N₁, hN₁⟩
        set N := max N₀ N₁
        refine ⟨u N, ?_⟩
        rw [convergesTo_iff, Metric.tendsto_atTop]
        intro ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have heq : u n = u N := by
          rcases hK n (le_trans (le_max_left _ _) hn) with ⟨kn, hkn, h_un⟩
          rcases hK N (le_max_left _ _) with ⟨kN, hkN, h_uN⟩
          by_contra hne
          have hkne : kn ≠ kN := fun h ↦ hne (by rw [h_un, h_uN, h])
          have hlt := hN₁ n (le_trans (le_max_right _ _) hn) N (le_max_right _ _)
          rw [h_un, h_uN, optDist, optVal, optVal] at hlt
          rcases lt_or_gt_of_ne hkne with hlt_k | hgt_k
          · have h1 : (1 / 2 : ℝ) ^ kN ≤ (1 / 2 : ℝ) ^ (kn + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have h2 : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ (kn + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have h3 : (1 / 2 : ℝ) ^ kn - (1 / 2 : ℝ) ^ (kn + 1) = (1 / 2 : ℝ) ^ (kn + 1) := by
              rw [pow_succ]
              ring
            rw [abs_of_pos (by linarith)] at hlt
            linarith
          · have h1 : (1 / 2 : ℝ) ^ kn ≤ (1 / 2 : ℝ) ^ (kN + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have h2 : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ (kN + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have h3 : (1 / 2 : ℝ) ^ kN - (1 / 2 : ℝ) ^ (kN + 1) = (1 / 2 : ℝ) ^ (kN + 1) := by
              rw [pow_succ]
              ring
            rw [abs_sub_comm, abs_of_pos (by linarith)] at hlt
            linarith
        rw [heq, optDist, sub_self, abs_zero, Real.dist_eq, sub_zero, abs_zero]
        exact hε
      · push Not at hbdd
        refine ⟨none, ?_⟩
        rw [convergesTo_iff, Metric.tendsto_atTop]
        intro ε hε
        rcases (Metric.tendsto_atTop.mp tendsto_pow_half_zero) (ε / 2) (half_pos hε) with ⟨K, hK⟩
        rcases hu (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
        let M₀ : ℕ := (Finset.range (max N₀ N₁)).sup fun n ↦
          match u n with
          | none => 0
          | some k => k
        rcases hbdd (max K M₀) with ⟨m, hm₀, hmK⟩
        have hmk : ∃ k > max K M₀, u m = some k := by
          cases h_um : u m with
          | none => exact False.elim (hN₀ m hm₀ h_um)
          | some k =>
            refine ⟨k, ?_, rfl⟩
            by_contra hle
            exact hmK k (not_lt.mp hle) h_um
        rcases hmk with ⟨k, hkK, h_um⟩
        have hm_ge : max N₀ N₁ ≤ m := by
          by_contra hlt_m
          have hle_M₀ : k ≤ M₀ := by
            have hmem := Finset.mem_range.mpr (not_le.mp hlt_m)
            have hle := Finset.le_sup
              (f := fun n ↦ match u n with | none => 0 | some k => k) hmem
            simpa [h_um] using hle
          omega
        have hm_dist : optDist (u m) none < ε / 2 := by
          rw [h_um, optDist, optVal, optVal, sub_zero, abs_of_pos (by positivity)]
          have hKk := hK k (by omega)
          rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hKk
        refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
        have hmn : optDist (u n) (u m) < ε / 2 :=
          hN₁ n (le_trans (le_max_right _ _) hn) m (le_trans (le_max_right _ _) hm_ge)
        have htri : optDist (u n) none ≤ optDist (u n) (u m) + optDist (u m) none :=
          abs_sub_le _ _ _
        dsimp [optDist] at hmn hm_dist htri ⊢
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)]
        linarith
  · intro x
    cases x <;> simp [optOrder]
  · intro x y
    cases x with
    | none =>
      have hT1 : optMap^[1] none = some 0 := rfl
      have hT2 : optMap^[2] none = some 1 := rfl
      have hcm : (1 : ℝ) ≤ ciricMax optDist optMap 2 none y := by
        have h1 := le_ciricMax_right optDist optMap (by omega : 1 ≤ 2) none y
        have hval : optDist none (optMap^[1] none) = 1 := by simp [optMap, optDist, optVal]
        linarith
      cases y with
      | none =>
        simp only [optOrder, optDist, sub_self, abs_zero]
        exact mul_nonneg (by norm_num) (ciricMax_nonneg (d := optDist)
          (isSuprametric_zero_iff.mpr ⟨fun _ _ ↦ abs_nonneg _,
            fun a b ↦ by
              dsimp [optDist]
              rw [abs_eq_zero, sub_eq_zero]
              exact optVal_injective.eq_iff,
            fun a b ↦ abs_sub_comm _ _, fun a b c ↦ abs_sub_le _ _ _⟩)
          optMap 2 none none)
      | some m =>
        have hTy : optMap^[2] (some m) = some (m + 2) := optMap_iter_some m 2
        have hlhs : optDist (optMap^[2] none) (optMap^[2] (some m)) ≤ 1 / 2 := by
          rw [hT2, hTy, optDist, optVal, optVal]
          have hle : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ m + 2 by omega)
          norm_num at hle
          rw [abs_of_nonneg (by linarith)]
          linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 2) by positivity]
        simp only [optOrder]
        linarith
    | some k =>
      have hTx : optMap^[k + 2] (some k) = some (k + (k + 2)) := optMap_iter_some k (k + 2)
      cases y with
      | none =>
        have hT0 : optMap^[k + 2] none = some (k + 1) := optMap_iter_none (k + 2) (by omega)
        have hcm : (1 / 2 : ℝ) ^ k ≤ ciricMax optDist optMap (k + 2) (some k) none := by
          have h0 := le_ciricMax_left optDist optMap (Nat.zero_le (k + 2)) (some k) none
          simpa [optDist, optVal, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k)] using h0
        have hlhs :
            optDist (optMap^[k + 2] (some k)) (optMap^[k + 2] none) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
          rw [hTx, hT0, optDist, optVal, optVal, abs_sub_comm]
          have hle : (1 / 2 : ℝ) ^ (k + (k + 2)) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (show k + 1 ≤ k + (k + 2) by omega)
          rw [abs_of_nonneg (by linarith)]
          linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + (k + 2)) by positivity]
        simp only [optOrder]
        rw [pow_succ'] at hlhs
        linarith
      | some m =>
        have hTy : optMap^[k + 2] (some m) = some (m + (k + 2)) := optMap_iter_some m (k + 2)
        have hcm :
            |(1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m| ≤
              ciricMax optDist optMap (k + 2) (some k) (some m) := by
          have h0 := le_ciricMax_left optDist optMap (Nat.zero_le (k + 2)) (some k) (some m)
          simpa [optDist, optVal] using h0
        have hlhs :
            optDist (optMap^[k + 2] (some k)) (optMap^[k + 2] (some m)) ≤
              (1 / 2 : ℝ) * |(1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m| := by
          rw [hTx, hTy, optDist, optVal, optVal]
          have hpow :
              (1 / 2 : ℝ) ^ (k + (k + 2)) - (1 / 2 : ℝ) ^ (m + (k + 2)) =
                (1 / 2 : ℝ) ^ (k + 2) * ((1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ m) := by
            rw [pow_add, pow_add]
            ring
          rw [hpow, abs_mul, abs_of_pos (by positivity)]
          have hle : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ k + 2 by omega)
          norm_num at hle
          exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        simp only [optOrder]
        linarith
  · intro x
    cases x <;> simp [optMap]

/-- Auxiliary pair recursion generating `(u_m, ∏_{k=0}^m (1 + u_k))` for `fastStep`. -/
def fastStepPair : ℕ → ℕ × ℕ
  | 0 => (10, 11)
  | m + 1 =>
    let p := fastStepPair m
    (3 * p.2, p.2 * (1 + 3 * p.2))

/-- Super-exponentially growing step sizes $u_0 = 10$ and
$u_{m+1} = 3 \prod_{k=0}^m (1 + u_k)$ used in `ciric_unbounded_counterexample`. -/
def fastStep (m : ℕ) : ℕ := (fastStepPair m).1

private lemma fastStepPair_snd (m : ℕ) :
    (fastStepPair m).2 = ∏ k ∈ Finset.range (m + 1), (1 + fastStep k) := by
  induction m with
  | zero =>
    simp [fastStepPair, fastStep]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    simp only [fastStepPair, fastStep]

private lemma fastStep_succ (m : ℕ) :
    fastStep (m + 1) = 3 * ∏ k ∈ Finset.range (m + 1), (1 + fastStep k) := by
  rw [← fastStepPair_snd]
  rfl

private lemma ten_le_fastStep (m : ℕ) : 10 ≤ fastStep m := by
  cases m with
  | zero => simp [fastStep, fastStepPair]
  | succ m =>
    have h0 : 1 + fastStep 0 ≤ ∏ k ∈ Finset.range (m + 1), (1 + fastStep k) :=
      Finset.single_le_prod (f := fun k ↦ 1 + fastStep k) (fun k _ ↦ by omega)
        (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    have hf0 : fastStep 0 = 10 := rfl
    rw [fastStep_succ]
    omega

/-- Multiplicative suprametric path distance on $\mathbb{N}$ defined by
$d(a, b) = \prod_{k = \min(a, b)}^{\max(a, b) - 1} (1 + u_k) - 1$ for $a \neq b$. -/
noncomputable def chainDist (a b : ℕ) : ℝ :=
  if a = b then 0
  else ((∏ k ∈ Finset.Ico (min a b) (max a b), (1 + fastStep k) : ℕ) : ℝ) - 1

private lemma one_add_chainDist_of_le {a b : ℕ} (hab : a ≤ b) :
    1 + chainDist a b = ((∏ k ∈ Finset.Ico a b, (1 + fastStep k) : ℕ) : ℝ) := by
  by_cases h : a = b
  · subst h
    simp [chainDist]
  · simp [chainDist, h, min_eq_left hab, max_eq_right hab]

private lemma chainDist_nonneg (a b : ℕ) : 0 ≤ chainDist a b := by
  by_cases h : a = b
  · simp [chainDist, h]
  · have hprod : 1 ≤ ∏ k ∈ Finset.Ico (min a b) (max a b), (1 + fastStep k) :=
      Finset.one_le_prod fun k _ ↦ by omega
    have hprod_r : (1 : ℝ) ≤ ((∏ k ∈ Finset.Ico (min a b) (max a b), (1 + fastStep k) : ℕ) : ℝ) :=
      by exact_mod_cast hprod
    simp only [chainDist, h, ↓reduceIte]
    linarith

private lemma chainDist_symm (a b : ℕ) : chainDist a b = chainDist b a := by
  simp [chainDist, eq_comm, min_comm, max_comm]

private lemma ten_le_chainDist_of_ne {a b : ℕ} (hne : a ≠ b) : (10 : ℝ) ≤ chainDist a b := by
  have hlt : min a b < max a b := by
    rcases lt_or_gt_of_ne hne with hab | hba
    · rw [min_eq_left hab.le, max_eq_right hab.le]; exact hab
    · rw [min_eq_right hba.le, max_eq_left hba.le]; exact hba
  have hmem : min a b ∈ Finset.Ico (min a b) (max a b) := Finset.left_mem_Ico.mpr hlt
  have hprod :
      1 + fastStep (min a b) ≤ ∏ k ∈ Finset.Ico (min a b) (max a b), (1 + fastStep k) :=
    Finset.single_le_prod (f := fun k ↦ 1 + fastStep k) (fun k _ ↦ by omega) hmem
  have h10 : 11 ≤ ∏ k ∈ Finset.Ico (min a b) (max a b), (1 + fastStep k) :=
    le_trans (by have := ten_le_fastStep (min a b); omega) hprod
  have h10_r : (11 : ℝ) ≤ ((∏ k ∈ Finset.Ico (min a b) (max a b), (1 + fastStep k) : ℕ) : ℝ) :=
    by exact_mod_cast h10
  simp only [chainDist, hne, ↓reduceIte]
  linarith

private lemma chainDist_eq_zero_iff (a b : ℕ) : chainDist a b = 0 ↔ a = b := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ by simp [chainDist, heq]⟩
  by_contra hne
  linarith [ten_le_chainDist_of_ne hne]

private lemma chainDist_le_of_le_of_le {a b c d : ℕ} (ha : c ≤ a) (hb : b ≤ d) (hab : a ≤ b) :
    chainDist a b ≤ chainDist c d := by
  have hsub : Finset.Ico a b ⊆ Finset.Ico c d := Finset.Ico_subset_Ico ha hb
  have hprod :
      ∏ k ∈ Finset.Ico a b, (1 + fastStep k) ≤ ∏ k ∈ Finset.Ico c d, (1 + fastStep k) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun k _ _ ↦ by omega
  have hprod_r :
      ((∏ k ∈ Finset.Ico a b, (1 + fastStep k) : ℕ) : ℝ) ≤
        ((∏ k ∈ Finset.Ico c d, (1 + fastStep k) : ℕ) : ℝ) := by exact_mod_cast hprod
  have h1 := one_add_chainDist_of_le hab
  have h2 := one_add_chainDist_of_le (ha.trans (hab.trans hb))
  linarith

private lemma chainDist_triangle (a b c : ℕ) :
    chainDist a b ≤ chainDist a c + chainDist c b + 1 * chainDist a c * chainDist c b := by
  rcases le_total a b with hab | hba
  · rcases le_total c a with hca | hac
    · have hle : chainDist a b ≤ chainDist c b := chainDist_le_of_le_of_le hca le_rfl hab
      nlinarith [chainDist_nonneg a c, chainDist_nonneg c b]
    · rcases le_total c b with hcb | hbc
      · have h1 := one_add_chainDist_of_le hac
        have h2 := one_add_chainDist_of_le hcb
        have h3 := one_add_chainDist_of_le hab
        have hprod :
            (∏ k ∈ Finset.Ico a c, (1 + fastStep k)) *
              (∏ k ∈ Finset.Ico c b, (1 + fastStep k)) =
            ∏ k ∈ Finset.Ico a b, (1 + fastStep k) :=
          Finset.prod_Ico_consecutive (fun k ↦ 1 + fastStep k) hac hcb
        have hprod_r :
            ((∏ k ∈ Finset.Ico a c, (1 + fastStep k) : ℕ) : ℝ) *
              ((∏ k ∈ Finset.Ico c b, (1 + fastStep k) : ℕ) : ℝ) =
            ((∏ k ∈ Finset.Ico a b, (1 + fastStep k) : ℕ) : ℝ) := by exact_mod_cast hprod
        nlinarith
      · have hle : chainDist a b ≤ chainDist a c := chainDist_le_of_le_of_le le_rfl hbc hab
        nlinarith [chainDist_nonneg a c, chainDist_nonneg c b]
  · rw [chainDist_symm a b, chainDist_symm a c, chainDist_symm c b]
    rcases le_total c b with hcb | hbc
    · have hle : chainDist b a ≤ chainDist c a := chainDist_le_of_le_of_le hcb le_rfl hba
      nlinarith [chainDist_nonneg b c, chainDist_nonneg c a]
    · rcases le_total c a with hca | hac
      · have h1 := one_add_chainDist_of_le hbc
        have h2 := one_add_chainDist_of_le hca
        have h3 := one_add_chainDist_of_le hba
        have hprod :
            (∏ k ∈ Finset.Ico b c, (1 + fastStep k)) *
              (∏ k ∈ Finset.Ico c a, (1 + fastStep k)) =
            ∏ k ∈ Finset.Ico b a, (1 + fastStep k) :=
          Finset.prod_Ico_consecutive (fun k ↦ 1 + fastStep k) hbc hca
        have hprod_r :
            ((∏ k ∈ Finset.Ico b c, (1 + fastStep k) : ℕ) : ℝ) *
              ((∏ k ∈ Finset.Ico c a, (1 + fastStep k) : ℕ) : ℝ) =
            ((∏ k ∈ Finset.Ico b a, (1 + fastStep k) : ℕ) : ℝ) := by exact_mod_cast hprod
        nlinarith
      · have hle : chainDist b a ≤ chainDist b c := chainDist_le_of_le_of_le le_rfl hac hba
        nlinarith [chainDist_nonneg b c, chainDist_nonneg c a]

/-- **Sharpness counterexample for the suprametric step-size bound in Theorem `\ref{sc}`**:
On $\mathbb{N}$ equipped with the complete $\rho = 1$ suprametric `chainDist`, the shift map
$T(k) = k + 1$ satisfies Ćirić's quasi-contraction condition with $n(k) = k + 2$ and
$\lambda = 1/2$, yet has unbounded orbits and no fixed point because
$\rho \lambda d(k, T^{k+2} k) \ge 1 - \lambda$. -/
theorem ciric_unbounded_counterexample :
    IsSuprametric 1 chainDist ∧
    IsComplete chainDist ∧
    (∀ a b : ℕ,
      chainDist ((fun k ↦ k + 1)^[a + 2] a) ((fun k ↦ k + 1)^[a + 2] b) ≤
        (1 / 2 : ℝ) * ciricMax chainDist (fun k ↦ k + 1) (a + 2) a b) ∧
    (∀ a : ℕ, a + 1 ≠ a) := by
  refine ⟨⟨zero_le_one, chainDist_nonneg, chainDist_eq_zero_iff, chainDist_symm,
      chainDist_triangle⟩, ?_, ?_, fun a ↦ Nat.succ_ne_self a⟩
  · intro u hu
    rcases hu 1 zero_lt_one with ⟨N, hN⟩
    refine ⟨u N, ?_⟩
    rw [convergesTo_iff, Metric.tendsto_atTop]
    intro ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : chainDist (u n) (u N) < 1 := hN n hn N le_rfl
    have heq : u n = u N := by
      by_contra hne
      linarith [ten_le_chainDist_of_ne hne]
    simp [heq, chainDist, hε]
  · intro a b
    have hiter : ∀ m x : ℕ, (fun k ↦ k + 1)^[m] x = x + m := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih => intro x; rw [Function.iterate_succ_apply', ih]; omega
    rw [hiter, hiter]
    rcases lt_trichotomy a b with hab | rfl | hba
    · have h1 := one_add_chainDist_of_le (by omega : a + (a + 2) ≤ b + (a + 2))
      have h2 := one_add_chainDist_of_le (by omega : a ≤ b + (a + 2))
      have hsplit :
          (∏ k ∈ Finset.Ico a (a + (a + 2)), (1 + fastStep k)) *
            (∏ k ∈ Finset.Ico (a + (a + 2)) (b + (a + 2)), (1 + fastStep k)) =
          ∏ k ∈ Finset.Ico a (b + (a + 2)), (1 + fastStep k) :=
        Finset.prod_Ico_consecutive (fun k ↦ 1 + fastStep k)
          (by omega : a ≤ a + (a + 2)) (by omega : a + (a + 2) ≤ b + (a + 2))
      have hsplit_r :
          ((∏ k ∈ Finset.Ico a (a + (a + 2)), (1 + fastStep k) : ℕ) : ℝ) *
            ((∏ k ∈ Finset.Ico (a + (a + 2)) (b + (a + 2)), (1 + fastStep k) : ℕ) : ℝ) =
          ((∏ k ∈ Finset.Ico a (b + (a + 2)), (1 + fastStep k) : ℕ) : ℝ) := by
        exact_mod_cast hsplit
      have hfirst_nat : 11 ≤ ∏ k ∈ Finset.Ico a (a + (a + 2)), (1 + fastStep k) := by
        have hmem : a ∈ Finset.Ico a (a + (a + 2)) := Finset.left_mem_Ico.mpr (by omega)
        have hsingle :=
          Finset.single_le_prod (f := fun k ↦ 1 + fastStep k) (fun k _ ↦ by omega) hmem
        have h10 := ten_le_fastStep a
        omega
      have hfirst : (11 : ℝ) ≤ ((∏ k ∈ Finset.Ico a (a + (a + 2)), (1 + fastStep k) : ℕ) : ℝ) :=
        by exact_mod_cast hfirst_nat
      have hnn_lhs : 0 ≤ chainDist (a + (a + 2)) (b + (a + 2)) := chainDist_nonneg _ _
      have hcm :
          chainDist a (b + (a + 2)) ≤
            ciricMax chainDist (fun k ↦ k + 1) (a + 2) a b := by
        have hle := le_ciricMax_left chainDist (fun k ↦ k + 1) (le_rfl : a + 2 ≤ a + 2) a b
        rwa [hiter] at hle
      nlinarith
    · simp only [chainDist, ↓reduceIte]
      exact mul_nonneg (by norm_num)
        (ciricMax_nonneg ⟨zero_le_one, chainDist_nonneg, chainDist_eq_zero_iff, chainDist_symm,
          chainDist_triangle⟩ (fun k ↦ k + 1) (a + 2) a a)
    · rw [chainDist_symm (a + (a + 2)) (b + (a + 2))]
      have h1 := one_add_chainDist_of_le (by omega : b + (a + 2) ≤ a + (a + 2))
      have ha_mem : a ∈ Finset.Ico a (a + (a + 2)) := by
        rw [Finset.mem_Ico]
        omega
      have hsub :
          Finset.Ico (b + (a + 2)) (a + (a + 2)) ⊆ (Finset.Ico a (a + (a + 2))).erase a := by
        intro x hx
        rw [Finset.mem_Ico] at hx
        rw [Finset.mem_erase, Finset.mem_Ico]
        omega
      have herase_le :
          ∏ k ∈ Finset.Ico (b + (a + 2)) (a + (a + 2)), (1 + fastStep k) ≤
            ∏ k ∈ (Finset.Ico a (a + (a + 2))).erase a, (1 + fastStep k) :=
        Finset.prod_le_prod_of_subset_of_one_le hsub fun k _ _ ↦ by omega
      have ha_ge : 10 ≤ fastStep a := ten_le_fastStep a
      have hprod_nat :
          11 * ∏ k ∈ Finset.Ico (b + (a + 2)) (a + (a + 2)), (1 + fastStep k) ≤
            ∏ k ∈ Finset.Ico a (a + (a + 2)), (1 + fastStep k) := by
        rw [← Finset.mul_prod_erase (Finset.Ico a (a + (a + 2))) (fun k ↦ 1 + fastStep k) ha_mem]
        exact Nat.mul_le_mul (by omega) herase_le
      have hprod_real :
          11 * ((∏ k ∈ Finset.Ico (b + (a + 2)) (a + (a + 2)), (1 + fastStep k) : ℕ) : ℝ) ≤
            ((∏ k ∈ Finset.Ico a (a + (a + 2)), (1 + fastStep k) : ℕ) : ℝ) := by
        exact_mod_cast hprod_nat
      have h2 := one_add_chainDist_of_le (by omega : a ≤ a + (a + 2))
      have hcm :
          chainDist a (a + (a + 2)) ≤
            ciricMax chainDist (fun k ↦ k + 1) (a + 2) a b := by
        have hle := le_ciricMax_right chainDist (fun k ↦ k + 1) (le_rfl : a + 2 ≤ a + 2) a b
        rwa [hiter] at hle
      have hnn := chainDist_nonneg (b + (a + 2)) (a + (a + 2))
      linarith

end SectionTwoExamples

end Papers.arxiv_2605_06694
