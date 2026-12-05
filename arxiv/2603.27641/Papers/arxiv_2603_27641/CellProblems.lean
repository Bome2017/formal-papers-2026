module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Waves within a network of slowly time-modulated
   interfaces: time-dependent effective properties, reciprocity and high-order dispersion",
   arXiv:2603.27641 (v1), https://arxiv.org/abs/2603.27641. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_27641.JumpCalculus

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Interface Cell Problems: Green Identity, Characterizations, and Existence

Proves the master Green/Betti reciprocity identity for `SolvesCellBVP`, the general constant-flux
characterization for zero-source cell problems, the explicit characterizations of cell problems
$(\mathscr{P}_1)$ (`\label{Beta0Def}`, `\label{dyP1}`, `\label{Beta0}`),
$(\mathscr{P}_2)$ (`\label{P1dP2}`), $(\mathscr{P}_5)$ (`\label{P2dP5}`), and
$(\mathscr{Q})$ (`\label{Gamma0Defvs}`), general uniqueness on subintervals, and explicit
closed-form existence for zero-source periodic interface cell problems.

## Main declarations

- `Papers.«arxiv-2603.27641».SolvesCellBVP.green_identity`: master Green/Betti reciprocity
  identity for any two solutions of periodic elliptic interface cell problems.
- `Papers.«arxiv-2603.27641».SolvesCellBVP.const_flux_formula`: exact constant flux for
  zero-bulk-source, zero-flux-jump cell problems.
- `Papers.«arxiv-2603.27641».SolvesCellP1.characterization`: closed-form effective rigidity
  $\beta_0 = (\langle 1/\beta \rangle + \sum_\ell c_\ell)^{-1} > 0$,
  $\beta(1 + \partial_y P_1) = \beta_0$, $\partial_y P_1 = \beta_0/\beta - 1$, and
  $\llbracket P_1 \rrbracket_\ell = c_\ell \beta_0$.
- `Papers.«arxiv-2603.27641».SolvesCellP2.add_deriv_eq_zero`: $P_1 + \partial_y P_2 = 0$.
- `Papers.«arxiv-2603.27641».SolvesCellP5.add_deriv_eq_zero`: $P_2 + \partial_y P_5 = 0$.
- `Papers.«arxiv-2603.27641».SolvesCellQ.characterization`:
  $\beta \partial_y Q = -\beta_0 \sum_\ell (c_\ell' + q_{c,\ell})$.
- `Papers.«arxiv-2603.27641».SolvesCellBVP.unique_on_subintervals`: uniqueness of cell-problem
  solutions on bulk subintervals.
- `Papers.«arxiv-2603.27641».exists_solvesCellBVP_zero_source`,
  `Papers.«arxiv-2603.27641».exists_solvesCellP1`,
  `Papers.«arxiv-2603.27641».exists_solvesCellQ`: constructive existence of cell solutions.

## Source correspondence

- `main-unformat.tex` (`arXiv:2603.27641v1`):
  - Section 3.b (`\label{SecNHomogOrdre0}`): eqs. `\label{Beta0Def}`, `\label{dyP1}`,
    `\label{Beta0}`.
  - Appendix A (`\label{SecNHomogOrdre0vs}`): eqs. `\label{pb_cell_P2vs}`, `\label{Gamma0Defvs}`.
  - Appendices C & D (`\label{AppCellU2}`, `\label{AppCellU3}`): eqs. `\label{P1dP2}`,
    `\label{P2dP5}`.

See `README.md#formalization-notes` for formalization notes.
-/

namespace Papers.arxiv_2603_27641

open scoped Topology
open Filter MeasureTheory Set

public section

/-! ### Master Green/Betti identity for `SolvesCellBVP` -/

/-- Master Green/Betti reciprocity identity for any two solutions `p, q` of periodic elliptic
interface cell problems `SolvesCellBVP` on the same partition `P` and bulk stiffness `β`. -/
theorem SolvesCellBVP.green_identity {N : ℕ} {P : InterfacePartition N}
    {β s₁ s₂ g₁ g₂ : ℝ → ℝ} {c₁ c₂ jU₁ jU₂ jS₁ jS₂ : Fin N → ℝ} {p q : ℝ → ℝ}
    (hp : SolvesCellBVP P β s₁ g₁ c₁ jU₁ jS₁ p)
    (hq : SolvesCellBVP P β s₂ g₂ c₂ jU₂ jS₂ q)
    (hg₁ : PiecewiseCont P g₁) (hg₂ : PiecewiseCont P g₂) :
    cellMean (fun y ↦ g₁ y * q y - g₂ y * p y) =
      cellMean (fun y ↦ β y * (s₁ y * deriv q y - s₂ y * deriv p y)) +
        ∑ ℓ : Fin N,
          (jS₁ ℓ * ifaceMean q (P.pos ℓ) +
            ifaceMean (fun z ↦ β z * (s₁ z + deriv p z)) (P.pos ℓ) * jU₂ ℓ -
            jS₂ ℓ * ifaceMean p (P.pos ℓ) -
            ifaceMean (fun z ↦ β z * (s₂ z + deriv q z)) (P.pos ℓ) * jU₁ ℓ +
            (c₂ ℓ - c₁ ℓ) *
              ifaceMean (fun z ↦ β z * (s₁ z + deriv p z)) (P.pos ℓ) *
              ifaceMean (fun z ↦ β z * (s₂ z + deriv q z)) (P.pos ℓ)) := by
  set σ₁ : ℝ → ℝ := fun z ↦ β z * (s₁ z + deriv p z)
  set σ₂ : ℝ → ℝ := fun z ↦ β z * (s₂ z + deriv q z)
  have h1 := cellMean_deriv_mul_expanded hp.flux_reg hq.reg
  have h2 := cellMean_deriv_mul_expanded hq.flux_reg hp.reg
  have hg₁q : cellMean (fun y ↦ g₁ y * q y) = -cellMean (fun y ↦ deriv σ₁ y * q y) := by
    rw [← cellMean_neg]
    refine cellMean_congr_subintervals (hg₁.mul hq.reg.toPiecewiseCont)
      (hp.flux_reg.deriv_piecewiseCont.mul hq.reg.toPiecewiseCont).neg ?_
    intro ℓ y hy
    have hode := hp.ode ℓ y hy
    linarith [mul_eq_zero_of_left hode (q y)]
  have hg₂p : cellMean (fun y ↦ g₂ y * p y) = -cellMean (fun y ↦ deriv σ₂ y * p y) := by
    rw [← cellMean_neg]
    refine cellMean_congr_subintervals (hg₂.mul hp.reg.toPiecewiseCont)
      (hq.flux_reg.deriv_piecewiseCont.mul hp.reg.toPiecewiseCont).neg ?_
    intro ℓ y hy
    have hode := hq.ode ℓ y hy
    linarith [mul_eq_zero_of_left hode (p y)]
  have hflux_diff :
      cellMean (fun y ↦ σ₁ y * deriv q y) - cellMean (fun y ↦ σ₂ y * deriv p y) =
        cellMean (fun y ↦ β y * (s₁ y * deriv q y - s₂ y * deriv p y)) := by
    rw [← cellMean_sub (hp.flux_reg.toPiecewiseCont.mul hq.reg.deriv_piecewiseCont)
      (hq.flux_reg.toPiecewiseCont.mul hp.reg.deriv_piecewiseCont)]
    congr 1
    funext y
    ring
  have hsum_diff :
      ∑ ℓ : Fin N,
          (jump σ₁ (P.pos ℓ) * ifaceMean q (P.pos ℓ) +
            ifaceMean σ₁ (P.pos ℓ) * jump q (P.pos ℓ)) -
        ∑ ℓ : Fin N,
          (jump σ₂ (P.pos ℓ) * ifaceMean p (P.pos ℓ) +
            ifaceMean σ₂ (P.pos ℓ) * jump p (P.pos ℓ)) =
      ∑ ℓ : Fin N,
        (jS₁ ℓ * ifaceMean q (P.pos ℓ) + ifaceMean σ₁ (P.pos ℓ) * jU₂ ℓ -
          jS₂ ℓ * ifaceMean p (P.pos ℓ) - ifaceMean σ₂ (P.pos ℓ) * jU₁ ℓ +
          (c₂ ℓ - c₁ ℓ) * ifaceMean σ₁ (P.pos ℓ) * ifaceMean σ₂ (P.pos ℓ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hp.jump_flux ℓ, hq.jump_flux ℓ, hp.jump_val ℓ, hq.jump_val ℓ]
    ring
  rw [cellMean_sub (hg₁.mul hq.reg.toPiecewiseCont) (hg₂.mul hp.reg.toPiecewiseCont),
    hg₁q, hg₂p, h1, h2]
  linarith

/-! ### Characterization of zero-source cell problems (`P₁`, `P₂`, `P₅`, `Q`) -/

/-- Strict positivity of $\langle 1/\beta \rangle + \sum_\ell c_\ell$ for any `PiecewiseCont`
$\beta \ge m > 0$ and nonnegative compliances $c_\ell \ge 0$. -/
theorem cellMean_inv_add_sum_pos {N : ℕ} {P : InterfacePartition N}
    {β : ℝ → ℝ} {c : Fin N → ℝ} (hβ : PiecewiseCont P β)
    {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y) (hc : ∀ ℓ, 0 ≤ c ℓ) :
    0 < cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ := by
  have hinv_pc : PiecewiseCont P (fun y ↦ (β y)⁻¹) := hβ.inv_of_pos_bound hm hβ_bound
  rcases hβ.exists_upper_bound with ⟨B, hBpos, hBle⟩
  have hMle : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, B⁻¹ ≤ (β y)⁻¹ := fun ℓ y hy ↦
    inv_anti₀ (lt_of_lt_of_le hm (hβ_bound y)) (hBle ℓ y hy)
  have hle := cellMean_le_cellMean (piecewiseCont_const P B⁻¹) hinv_pc hMle
  rw [cellMean_const] at hle
  have hinv_pos : 0 < cellMean (fun y ↦ (β y)⁻¹) := lt_of_lt_of_le (inv_pos.mpr hBpos) hle
  have hsum_nn : 0 ≤ ∑ ℓ : Fin N, c ℓ := Finset.sum_nonneg fun ℓ _ ↦ hc ℓ
  linarith

/-- General solver characterization for zero-bulk-source, zero-flux-jump cell problems
$\partial_y(\beta(s + p')) = 0$, $\llbracket \beta(s + p') \rrbracket_\ell = 0$,
$\llbracket p \rrbracket_\ell = j_{U,\ell} + c_\ell \llangle \beta(s + p') \rrangle_\ell$. -/
theorem SolvesCellBVP.const_flux_formula {N : ℕ} {P : InterfacePartition N}
    {β s : ℝ → ℝ} {c jU : Fin N → ℝ} {p : ℝ → ℝ}
    (hp : SolvesCellBVP P β s (fun _ ↦ 0) c jU (fun _ ↦ 0) p)
    (hβ : PiecewiseCont P β) (hs : PiecewiseCont P s)
    {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y) (hc : ∀ ℓ, 0 ≤ c ℓ) :
    0 < cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ ∧
    ∃ C : ℝ,
      C = (cellMean s - ∑ ℓ : Fin N, jU ℓ) *
        (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹ ∧
      (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, β y * (s y + deriv p y) = C) ∧
      (∀ ℓ : Fin N, ifaceMean (fun z ↦ β z * (s z + deriv p z)) (P.pos ℓ) = C) ∧
      cellMean (fun y ↦ β y * (s y + deriv p y)) = C := by
  have hinv_pc : PiecewiseCont P (fun y ↦ (β y)⁻¹) := hβ.inv_of_pos_bound hm hβ_bound
  have hdenom_pos := cellMean_inv_add_sum_pos hβ hm hβ_bound hc
  have hderiv_zero : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      deriv (fun z ↦ β z * (s z + deriv p z)) y = 0 := by
    intro ℓ y hy
    linarith [hp.ode ℓ y hy]
  rcases hp.flux_reg.eq_const_of_deriv_zero_jump_zero hderiv_zero hp.jump_flux with
    ⟨C, hC_sub, _, hC_mean, hC_avg⟩
  have hderiv_eq : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      deriv p y = C * (β y)⁻¹ - s y := by
    intro ℓ y hy
    have hβpos : β y ≠ 0 := ne_of_gt (lt_of_lt_of_le hm (hβ_bound y))
    have hCy := hC_sub ℓ y hy
    have h1 : s y + deriv p y = C * (β y)⁻¹ := by
      calc s y + deriv p y = (β y * (s y + deriv p y)) * (β y)⁻¹ := by
            field_simp [hβpos]
        _ = C * (β y)⁻¹ := by rw [hCy]
    linarith
  have hmean_dp : cellMean (deriv p) = C * cellMean (fun y ↦ (β y)⁻¹) - cellMean s := by
    rw [← cellMean_const_mul C, ← cellMean_sub (hinv_pc.const_mul C) hs]
    exact cellMean_congr_subintervals hp.reg.deriv_piecewiseCont
      ((hinv_pc.const_mul C).sub hs) hderiv_eq
  have hmean_dp2 : cellMean (deriv p) = -∑ ℓ : Fin N, (jU ℓ + c ℓ * C) := by
    rw [cellMean_deriv hp.reg]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [hp.jump_val ℓ, hC_mean ℓ]
  have hC_eq : C * (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ) =
      cellMean s - ∑ ℓ : Fin N, jU ℓ := by
    have hsum_split : ∑ ℓ : Fin N, (jU ℓ + c ℓ * C) =
        (∑ ℓ : Fin N, jU ℓ) + (∑ ℓ : Fin N, c ℓ) * C := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    linarith
  have hC_formula : C = (cellMean s - ∑ ℓ : Fin N, jU ℓ) *
      (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹ := by
    have hne : cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ ≠ 0 := ne_of_gt hdenom_pos
    calc C = (C * (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)) *
          (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹ := by
          rw [mul_inv_cancel_right₀ hne]
      _ = (cellMean s - ∑ ℓ : Fin N, jU ℓ) *
          (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹ := by
          rw [hC_eq]
  exact ⟨hdenom_pos, C, hC_formula, hC_sub, hC_mean, hC_avg⟩

/-- Characterization of cell problem $(\mathscr{P}_1)$ (eqs. `\label{Beta0Def}`, `\label{dyP1}`,
`\label{Beta0}`): $\beta(1 + \partial_y P_1) = \beta_0
  = (\langle 1/\beta \rangle + \sum c_\ell)^{-1} > 0$,
$\partial_y P_1 = \beta_0/\beta - 1$, and $\llbracket P_1 \rrbracket_\ell = c_\ell \beta_0$. -/
theorem SolvesCellP1.characterization {N : ℕ} {P : InterfacePartition N}
    {β : ℝ → ℝ} {c : Fin N → ℝ} {p₁ : ℝ → ℝ}
    (hp₁ : SolvesCellP1 P β c p₁)
    (hβ : PiecewiseCont P β) {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y)
    (hc : ∀ ℓ, 0 ≤ c ℓ) :
    0 < (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹ ∧
    (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      β y * (1 + deriv p₁ y) = (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹) ∧
    (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      deriv p₁ y = (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹ / β y - 1) ∧
    (∀ ℓ : Fin N,
      jump p₁ (P.pos ℓ) = c ℓ * (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹) ∧
    cellMean (fun y ↦ β y * (1 + deriv p₁ y)) =
      (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹ := by
  rw [solvesCellP1_iff] at hp₁
  rcases hp₁.const_flux_formula hβ (piecewiseCont_const P 1) hm hβ_bound hc with
    ⟨hdenom_pos, C, hC_eq, hC_sub, hC_mean, hC_avg⟩
  simp only [cellMean_const, Finset.sum_const_zero, sub_zero, one_mul] at hC_eq
  subst hC_eq
  refine ⟨inv_pos.mpr hdenom_pos, hC_sub, ?_, ?_, hC_avg⟩
  · intro ℓ y hy
    have hβpos : β y ≠ 0 := ne_of_gt (lt_of_lt_of_le hm (hβ_bound y))
    have hflux := hC_sub ℓ y hy
    field_simp [hβpos] at hflux ⊢
    linarith
  · intro ℓ
    have hjp := hp₁.jump_val ℓ
    rw [zero_add, hC_mean ℓ] at hjp
    exact hjp

/-- **Eq. `\label{P1dP2}`**: Any solution $P_2$ of $(\mathscr{P}_2)$ with $\langle P_1 \rangle = 0$
satisfies $P_1 + \partial_y P_2 = 0$ on every subinterval, $\llbracket P_2 \rrbracket_\ell = 0$,
and $\langle \beta(P_1 + \partial_y P_2) \rangle = 0$. -/
theorem SolvesCellP2.add_deriv_eq_zero {N : ℕ} {P : InterfacePartition N}
    {β p₁ p₂ : ℝ → ℝ} {c : Fin N → ℝ}
    (hp₂ : SolvesCellP2 P β c p₁ p₂)
    (hβ : PiecewiseCont P β) (hp₁ : PiecewiseCont P p₁) (hp₁_mean : cellMean p₁ = 0)
    {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y) (hc : ∀ ℓ, 0 ≤ c ℓ) :
    (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, p₁ y + deriv p₂ y = 0) ∧
    (∀ ℓ : Fin N, jump p₂ (P.pos ℓ) = 0) ∧
    cellMean (fun y ↦ β y * (p₁ y + deriv p₂ y)) = 0 := by
  rw [solvesCellP2_iff] at hp₂
  rcases hp₂.const_flux_formula hβ hp₁ hm hβ_bound hc with
    ⟨_, C, hC_eq, hC_sub, hC_mean, hC_avg⟩
  simp only [hp₁_mean, Finset.sum_const_zero, sub_zero, zero_mul] at hC_eq
  subst hC_eq
  refine ⟨?_, ?_, hC_avg⟩
  · intro ℓ y hy
    have hβpos : β y ≠ 0 := ne_of_gt (lt_of_lt_of_le hm (hβ_bound y))
    exact (mul_eq_zero.mp (hC_sub ℓ y hy)).resolve_left hβpos
  · intro ℓ
    have hjp := hp₂.jump_val ℓ
    rw [zero_add, hC_mean ℓ, mul_zero] at hjp
    exact hjp

/-- **Eq. `\label{P2dP5}`**: Any solution $P_5$ of $(\mathscr{P}_5)$ with $\langle P_2 \rangle = 0$
satisfies $P_2 + \partial_y P_5 = 0$ on every subinterval, $\llbracket P_5 \rrbracket_\ell = 0$,
and $\langle \beta(P_2 + \partial_y P_5) \rangle = 0$. -/
theorem SolvesCellP5.add_deriv_eq_zero {N : ℕ} {P : InterfacePartition N}
    {β p₂ p₅ : ℝ → ℝ} {c : Fin N → ℝ}
    (hp₅ : SolvesCellP5 P β c p₂ p₅)
    (hβ : PiecewiseCont P β) (hp₂ : PiecewiseCont P p₂) (hp₂_mean : cellMean p₂ = 0)
    {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y) (hc : ∀ ℓ, 0 ≤ c ℓ) :
    (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, p₂ y + deriv p₅ y = 0) ∧
    (∀ ℓ : Fin N, jump p₅ (P.pos ℓ) = 0) ∧
    cellMean (fun y ↦ β y * (p₂ y + deriv p₅ y)) = 0 := by
  rw [solvesCellP5_iff] at hp₅
  exact SolvesCellP2.add_deriv_eq_zero ((solvesCellP2_iff P β c p₂ p₅).mpr hp₅)
    hβ hp₂ hp₂_mean hm hβ_bound hc

/-- **Eq. `\label{Gamma0Defvs}`**: Any solution $Q$ of the dissipative cell problem
$(\mathscr{Q})$ satisfies
$\beta \partial_y Q = \langle \beta \partial_y Q \rangle
  = -\beta_0 \sum_\ell (c_\ell' + q_{c,\ell})$. -/
theorem SolvesCellQ.characterization {N : ℕ} {P : InterfacePartition N}
    {β : ℝ → ℝ} {c c' qC : Fin N → ℝ} {q : ℝ → ℝ}
    (hq : SolvesCellQ P β c c' qC q)
    (hβ : PiecewiseCont P β) {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y)
    (hc : ∀ ℓ, 0 ≤ c ℓ) :
    (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      β y * deriv q y =
        -(cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹ *
          ∑ ℓ : Fin N, (c' ℓ + qC ℓ)) ∧
    cellMean (fun y ↦ β y * deriv q y) =
      -(cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹ *
        ∑ ℓ : Fin N, (c' ℓ + qC ℓ) := by
  rw [solvesCellQ_iff] at hq
  rcases hq.const_flux_formula hβ (piecewiseCont_const P 0) hm hβ_bound hc with
    ⟨_, C, hC_eq, hC_sub, _, hC_avg⟩
  simp only [cellMean_const, zero_sub] at hC_eq
  have hC_rewrite : C = -(cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹ *
      ∑ ℓ : Fin N, (c' ℓ + qC ℓ) := by
    rw [hC_eq]; ring
  refine ⟨?_, ?_⟩
  · intro ℓ y hy
    simpa [zero_add, hC_rewrite] using hC_sub ℓ y hy
  · simpa [zero_add, hC_rewrite] using hC_avg

/-! ### Uniqueness of solutions to `SolvesCellBVP` -/

/-- Uniqueness of solutions to `SolvesCellBVP` on subintervals: any two solutions with identical
parameters agree on every open subinterval when $\beta \ge m > 0$ and $c_\ell \ge 0$. -/
theorem SolvesCellBVP.unique_on_subintervals {N : ℕ} {P : InterfacePartition N}
    {β s g : ℝ → ℝ} {c jU jS : Fin N → ℝ} {p q : ℝ → ℝ}
    (hp : SolvesCellBVP P β s g c jU jS p)
    (hq : SolvesCellBVP P β s g c jU jS q)
    (hβ : PiecewiseCont P β) {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y)
    (hc : ∀ ℓ, 0 ≤ c ℓ) :
    ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, p y = q y := by
  set d : ℝ → ℝ := fun y ↦ p y - q y
  have hd_reg : PiecewiseC1 P d := hp.reg.sub hq.reg
  have hflux_eq : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      β y * (0 + deriv d y) =
        β y * (s y + deriv p y) - β y * (s y + deriv q y) := by
    intro ℓ y hy
    have hdp : DifferentiableAt ℝ p y :=
      (hp.reg.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
    have hdq : DifferentiableAt ℝ q y :=
      (hq.reg.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
    have hdd : deriv d y = deriv p y - deriv q y := deriv_sub hdp hdq
    rw [hdd]; ring
  have hflux_diff_c1 : PiecewiseC1 P (fun y ↦ β y * (s y + deriv p y) - β y * (s y + deriv q y)) :=
    hp.flux_reg.sub hq.flux_reg
  have hflux_d_pc : PiecewiseCont P (fun y ↦ β y * (0 + deriv d y)) := by
    refine hflux_diff_c1.toPiecewiseCont.congr_subintervals ?_ hflux_eq
    intro y
    simp [hβ.periodic y, periodic_deriv hd_reg.toPiecewiseCont.periodic y]
  have hflux_d_c1 : PiecewiseC1 P (fun y ↦ β y * (0 + deriv d y)) := by
    refine ⟨hflux_d_pc, ?_, ?_⟩
    · intro ℓ y hy
      have hd1 : DifferentiableAt ℝ (fun z ↦ β z * (s z + deriv p z) - β z * (s z + deriv q z)) y :=
        (hflux_diff_c1.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
      have hd2 : DifferentiableAt ℝ (fun z ↦ β z * (0 + deriv d z)) y := by
        refine hd1.congr_of_eventuallyEq ?_
        filter_upwards [(P.isOpen_subinterval ℓ).mem_nhds hy] with z hz
        exact hflux_eq ℓ z hz
      exact hd2.differentiableWithinAt
    · refine hflux_diff_c1.deriv_piecewiseCont.congr_subintervals
        (periodic_deriv hflux_d_pc.periodic) ?_
      intro ℓ y hy
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(P.isOpen_subinterval ℓ).mem_nhds hy] with z hz
      exact hflux_eq ℓ z hz
  have hd_bvp : SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c (fun _ ↦ 0) (fun _ ↦ 0) d := by
    refine ⟨hd_reg, hflux_d_c1, ?_, ?_, ?_, ?_⟩
    · intro ℓ y hy
      have heq_d : deriv (fun z ↦ β z * (0 + deriv d z)) y =
          deriv (fun z ↦ β z * (s z + deriv p z) - β z * (s z + deriv q z)) y := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [(P.isOpen_subinterval ℓ).mem_nhds hy] with z hz
        exact hflux_eq ℓ z hz
      have hdp : DifferentiableAt ℝ (fun z ↦ β z * (s z + deriv p z)) y :=
        (hp.flux_reg.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
      have hdq : DifferentiableAt ℝ (fun z ↦ β z * (s z + deriv q z)) y :=
        (hq.flux_reg.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
      rw [heq_d, deriv_fun_sub hdp hdq]
      linarith [hp.ode ℓ y hy, hq.ode ℓ y hy]
    · intro ℓ
      rw [zero_add, jump_sub_pos hp.reg.toPiecewiseCont hq.reg.toPiecewiseCont ℓ,
        hp.jump_val ℓ, hq.jump_val ℓ]
      have hcongr := (jump_congr_subintervals hflux_d_pc hflux_diff_c1.toPiecewiseCont hflux_eq ℓ).2
      rw [hcongr, ifaceMean_sub_pos hp.flux_reg.toPiecewiseCont hq.flux_reg.toPiecewiseCont ℓ]
      ring
    · intro ℓ
      have hcongr := (jump_congr_subintervals hflux_d_pc hflux_diff_c1.toPiecewiseCont hflux_eq ℓ).1
      rw [hcongr, jump_sub_pos hp.flux_reg.toPiecewiseCont hq.flux_reg.toPiecewiseCont ℓ,
        hp.jump_flux ℓ, hq.jump_flux ℓ, sub_self]
    · rw [cellMean_sub hp.reg.toPiecewiseCont hq.reg.toPiecewiseCont,
        hp.mean_zero, hq.mean_zero, sub_self]
  rcases hd_bvp.const_flux_formula hβ (piecewiseCont_const P 0) hm hβ_bound hc with
    ⟨_, C, hC_eq, hC_sub, hC_mean, _⟩
  simp only [cellMean_const, Finset.sum_const_zero, sub_zero, zero_mul] at hC_eq
  subst hC_eq
  have hd_deriv0 : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv d y = 0 := by
    intro ℓ y hy
    have hβpos : β y ≠ 0 := ne_of_gt (lt_of_lt_of_le hm (hβ_bound y))
    have h0 := hC_sub ℓ y hy
    rw [zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hβpos
  have hd_jump0 : ∀ ℓ : Fin N, jump d (P.pos ℓ) = 0 := by
    intro ℓ
    have hjp := hd_bvp.jump_val ℓ
    rw [zero_add, hC_mean ℓ, mul_zero] at hjp
    exact hjp
  rcases hd_reg.eq_const_of_deriv_zero_jump_zero hd_deriv0 hd_jump0 with
    ⟨D, hD_sub, _, _, hD_avg⟩
  have hD0 : D = 0 := by linarith [hd_bvp.mean_zero]
  subst hD0
  intro ℓ y hy
  exact sub_eq_zero.mp (hD_sub ℓ y hy)

/-! ### Constructive existence for zero-source cell problems -/

private noncomputable def rawZeroSourceCell {N : ℕ} (P : InterfacePartition N)
    (d : ℝ → ℝ) (J : Fin N → ℝ) (y : ℝ) : ℝ :=
  let u := Int.fract y
  (∫ z in (0 : ℝ)..u, d z) + ∑ ℓ : Fin N, if 0 < ℓ.1 ∧ P.pos ℓ ≤ u then J ℓ else 0

private theorem rawZeroSourceCell_periodic {N : ℕ} (P : InterfacePartition N)
    (d : ℝ → ℝ) (J : Fin N → ℝ) :
    Function.Periodic (rawZeroSourceCell P d J) 1 := by
  intro y
  simp [rawZeroSourceCell]

private theorem rawZeroSourceCell_eq_on_subinterval {N : ℕ} (P : InterfacePartition N)
    (d : ℝ → ℝ) (J : Fin N → ℝ) (ℓ : Fin N) {y : ℝ} (hy : y ∈ P.subinterval ℓ) :
    rawZeroSourceCell P d J y =
      (∫ z in (0 : ℝ)..y, d z) + ∑ k : Fin N, if 0 < k.1 ∧ k.1 ≤ ℓ.1 then J k else 0 := by
  rw [InterfacePartition.mem_subinterval_iff] at hy
  have hy0 : 0 ≤ y := le_trans (P.nodes_mem_Icc ℓ.castSucc).1 hy.1.le
  have hy1 : y < 1 := lt_of_lt_of_le hy.2 (P.nodes_mem_Icc ℓ.succ).2
  have hfract : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy0, hy1⟩
  simp only [rawZeroSourceCell, hfract]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hiff : P.pos k ≤ y ↔ k.1 ≤ ℓ.1 := by
    rw [InterfacePartition.pos_def]
    constructor
    · intro hle
      by_contra hgt
      have hlt : ℓ.succ ≤ k.castSucc := by
        change ℓ.1 + 1 ≤ k.1
        omega
      have hnode : P.nodes ℓ.succ ≤ P.nodes k.castSucc := P.strictMono.monotone hlt
      linarith
    · intro hle
      have hk_le : k.castSucc ≤ ℓ.castSucc := hle
      exact le_trans (P.strictMono.monotone hk_le) hy.1.le
  simp [hiff]

private theorem rawZeroSourceCell_piecewiseC1 {N : ℕ} {P : InterfacePartition N}
    {d : ℝ → ℝ} (hd : PiecewiseCont P d) (J : Fin N → ℝ) :
    PiecewiseC1 P (rawZeroSourceCell P d J) ∧
    (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv (rawZeroSourceCell P d J) y = d y) ∧
    (∀ ℓ : Fin N, 0 < ℓ.1 → jump (rawZeroSourceCell P d J) (P.pos ℓ) = J ℓ) ∧
    jump (rawZeroSourceCell P d J) (P.pos ⟨0, P.pos_N⟩) =
      -(cellMean d + ∑ k : Fin N, if 0 < k.1 then J k else 0) := by
  have hint_sub : ∀ y ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable d volume 0 y := by
    intro y hy
    exact hd.intervalIntegrable.mono_set (by
      rw [Set.uIcc_of_le hy.1, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right hy.2)
  have hint_uIcc : IntegrableOn d (Set.uIcc (0 : ℝ) 1) volume := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hd.intervalIntegrable
  have hcont_int : ContinuousOn (fun y ↦ ∫ z in (0 : ℝ)..y, d z) (Set.Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hint_uIcc
    rwa [Set.uIcc_of_le zero_le_one] at h
  have hS : ∀ ℓ : Fin N,
      let Cℓ := ∑ k : Fin N, if 0 < k.1 ∧ k.1 ≤ ℓ.1 then J k else 0
      ContinuousOn (rawZeroSourceCell P d J) (P.subinterval ℓ) ∧
      Tendsto (rawZeroSourceCell P d J) (𝓝[>] (P.nodes ℓ.castSucc))
        (𝓝 ((∫ z in (0 : ℝ)..(P.nodes ℓ.castSucc), d z) + Cℓ)) ∧
      Tendsto (rawZeroSourceCell P d J) (𝓝[<] (P.nodes ℓ.succ))
        (𝓝 ((∫ z in (0 : ℝ)..(P.nodes ℓ.succ), d z) + Cℓ)) := by
    intro ℓ
    set Cℓ := ∑ k : Fin N, if 0 < k.1 ∧ k.1 ≤ ℓ.1 then J k else 0
    have hsub_icc : P.subinterval ℓ ⊆ Set.Icc (0 : ℝ) 1 := by
      intro y hy
      rw [InterfacePartition.mem_subinterval_iff] at hy
      exact ⟨le_trans (P.nodes_mem_Icc ℓ.castSucc).1 hy.1.le,
        le_trans hy.2.le (P.nodes_mem_Icc ℓ.succ).2⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ((hcont_int.mono hsub_icc).add (continuousOn_const (c := Cℓ))).congr ?_
      intro y hy
      exact rawZeroSourceCell_eq_on_subinterval P d J ℓ hy
    · have h1 : Tendsto (fun y ↦ (∫ z in (0 : ℝ)..y, d z) + Cℓ)
          (𝓝[>] (P.nodes ℓ.castSucc))
          (𝓝 ((∫ z in (0 : ℝ)..(P.nodes ℓ.castSucc), d z) + Cℓ)) := by
        have ht := (hcont_int (P.nodes ℓ.castSucc) (P.nodes_mem_Icc ℓ.castSucc)).tendsto
        have hle : 𝓝[>] (P.nodes ℓ.castSucc) ≤ 𝓝[Set.Icc 0 1] (P.nodes ℓ.castSucc) := by
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsGT (P.node_lt_succ ℓ)] with y hy
          exact hsub_icc (by rwa [InterfacePartition.subinterval_def])
        exact (ht.mono_left hle).add tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (P.node_lt_succ ℓ)] with y hy
      exact (rawZeroSourceCell_eq_on_subinterval P d J ℓ
        (by rwa [InterfacePartition.subinterval_def])).symm
    · have h1 : Tendsto (fun y ↦ (∫ z in (0 : ℝ)..y, d z) + Cℓ)
          (𝓝[<] (P.nodes ℓ.succ))
          (𝓝 ((∫ z in (0 : ℝ)..(P.nodes ℓ.succ), d z) + Cℓ)) := by
        have ht := (hcont_int (P.nodes ℓ.succ) (P.nodes_mem_Icc ℓ.succ)).tendsto
        have hle : 𝓝[<] (P.nodes ℓ.succ) ≤ 𝓝[Set.Icc 0 1] (P.nodes ℓ.succ) := by
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsLT (P.node_lt_succ ℓ)] with y hy
          exact hsub_icc (by rwa [InterfacePartition.subinterval_def])
        exact (ht.mono_left hle).add tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (P.node_lt_succ ℓ)] with y hy
      exact (rawZeroSourceCell_eq_on_subinterval P d J ℓ
        (by rwa [InterfacePartition.subinterval_def])).symm
  have hpc : PiecewiseCont P (rawZeroSourceCell P d J) :=
    { periodic := rawZeroSourceCell_periodic P d J
      continuousOn := fun ℓ ↦ (hS ℓ).1
      hasRightLim := fun ℓ ↦ ⟨_, (hS ℓ).2.1⟩
      hasLeftLim := fun ℓ ↦ ⟨_, (hS ℓ).2.2⟩ }
  have hderiv_at : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      HasDerivAt (rawZeroSourceCell P d J) (d y) y := by
    intro ℓ y hy
    have hcont_y : ContinuousAt d y :=
      (hd.continuousOn ℓ).continuousAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
    have hint_y : IntervalIntegrable d volume 0 y := by
      rw [InterfacePartition.mem_subinterval_iff] at hy
      exact hint_sub y ⟨le_trans (P.nodes_mem_Icc ℓ.castSucc).1 hy.1.le,
        le_trans hy.2.le (P.nodes_mem_Icc ℓ.succ).2⟩
    have hmeas : StronglyMeasurableAtFilter d (𝓝 y) volume := by
      have h1 := (hd.continuousOn ℓ).stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
        (P.isOpen_subinterval ℓ).measurableSet y
      rwa [nhdsWithin_eq_nhds.mpr ((P.isOpen_subinterval ℓ).mem_nhds hy)] at h1
    have hd_int : HasDerivAt (fun z ↦ ∫ w in (0 : ℝ)..z, d w) (d y) y :=
      intervalIntegral.integral_hasDerivAt_right hint_y hmeas hcont_y
    have hd_sum : HasDerivAt
        (fun z ↦ (∫ w in (0 : ℝ)..z, d w) +
          ∑ k : Fin N, if 0 < k.1 ∧ k.1 ≤ ℓ.1 then J k else 0) (d y) y := by
      simpa using hd_int.add_const (∑ k : Fin N, if 0 < k.1 ∧ k.1 ≤ ℓ.1 then J k else 0)
    refine hd_sum.congr_of_eventuallyEq ?_
    filter_upwards [(P.isOpen_subinterval ℓ).mem_nhds hy] with z hz
    exact rawZeroSourceCell_eq_on_subinterval P d J ℓ hz
  have hderiv_eq : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
      deriv (rawZeroSourceCell P d J) y = d y :=
    fun ℓ y hy ↦ (hderiv_at ℓ y hy).deriv
  have hc1 : PiecewiseC1 P (rawZeroSourceCell P d J) :=
    { toPiecewiseCont := hpc
      differentiableOn := fun ℓ y hy ↦ (hderiv_at ℓ y hy).differentiableAt.differentiableWithinAt
      deriv_piecewiseCont := hd.congr_subintervals (periodic_deriv hpc.periodic) hderiv_eq }
  refine ⟨hc1, hderiv_eq, ?_, ?_⟩
  · intro ℓ hℓpos
    let prev : Fin N := ⟨ℓ.1 - 1, by omega⟩
    have hprev_succ : prev.succ = ℓ.castSucc := Fin.ext (by change ℓ.1 - 1 + 1 = ℓ.1; omega)
    have hR := rightLim_eq_of_tendsto (hS ℓ).2.1
    have hL := leftLim_eq_of_tendsto (hS prev).2.2
    rw [hprev_succ] at hL
    rw [jump_def, InterfacePartition.pos_def, hR, hL]
    have hdiff :
        (∑ k : Fin N, if 0 < k.1 ∧ k.1 ≤ ℓ.1 then J k else 0) -
          (∑ k : Fin N, if 0 < k.1 ∧ k.1 ≤ prev.1 then J k else 0) = J ℓ := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ℓ]
      · have hnot : ¬ (ℓ.1 ≤ prev.1) := by change ¬ (ℓ.1 ≤ ℓ.1 - 1); omega
        simp [hℓpos, hnot]
      · intro k _ hk
        have hne : k.1 ≠ ℓ.1 := fun h ↦ hk (Fin.ext h)
        have hiff : (0 < k.1 ∧ k.1 ≤ ℓ.1) ↔ (0 < k.1 ∧ k.1 ≤ prev.1) := by
          change (0 < k.1 ∧ k.1 ≤ ℓ.1) ↔ (0 < k.1 ∧ k.1 ≤ ℓ.1 - 1)
          omega
        by_cases hcond : 0 < k.1 ∧ k.1 ≤ ℓ.1
        · simp only [hcond, hiff.mp hcond, sub_self]
        · simp only [hcond, mt hiff.mpr hcond, ↓reduceIte, sub_self]
      · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem
    linarith
  · let ℓ0 : Fin N := ⟨0, P.pos_N⟩
    let last : Fin N := ⟨N - 1, Nat.sub_lt P.pos_N Nat.one_pos⟩
    have hN : 0 < N := P.pos_N
    have hlast_succ : last.succ = Fin.last N := Fin.ext (by change N - 1 + 1 = N; omega)
    have hpos0 : P.pos ℓ0 = 0 := by rw [InterfacePartition.pos_def]; exact P.nodes_zero
    rw [hpos0, jump_zero_eq_of_periodic hpc.periodic]
    have hR : Function.rightLim (rawZeroSourceCell P d J) 0 = 0 := by
      have h := rightLim_eq_of_tendsto (hS ℓ0).2.1
      have h0cast : ℓ0.castSucc = 0 := Fin.ext rfl
      rw [h0cast, P.nodes_zero, intervalIntegral.integral_same, zero_add] at h
      have hsum0 : (∑ k : Fin N, if 0 < k.1 ∧ k.1 ≤ ℓ0.1 then J k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : ¬ (0 < k.1 ∧ k.1 ≤ ℓ0.1) := by change ¬ (0 < k.1 ∧ k.1 ≤ 0); omega
        simp only [hnot, ↓reduceIte]
      rwa [hsum0] at h
    have hL : Function.leftLim (rawZeroSourceCell P d J) 1 =
        cellMean d + ∑ k : Fin N, if 0 < k.1 then J k else 0 := by
      have h := leftLim_eq_of_tendsto (hS last).2.2
      rw [hlast_succ, P.nodes_last] at h
      rw [h, cellMean_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk : k.1 ≤ last.1 := by change k.1 ≤ N - 1; omega
      simp [hk]
    rw [hR, hL, zero_sub]

/-- Constructive existence for any zero-bulk-source, zero-flux-jump cell problem
`SolvesCellBVP P β s 0 c jU 0` when $\beta \ge m > 0$ and $c_\ell \ge 0$. -/
theorem exists_solvesCellBVP_zero_source {N : ℕ} (P : InterfacePartition N)
    {β s : ℝ → ℝ} (hβ : PiecewiseCont P β) (hs : PiecewiseCont P s)
    {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y)
    {c jU : Fin N → ℝ} (hc : ∀ ℓ, 0 ≤ c ℓ) :
    ∃ p : ℝ → ℝ, SolvesCellBVP P β s (fun _ ↦ 0) c jU (fun _ ↦ 0) p := by
  have hdenom_pos := cellMean_inv_add_sum_pos hβ hm hβ_bound hc
  have hdenom_ne : cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ ≠ 0 := ne_of_gt hdenom_pos
  set C : ℝ := (cellMean s - ∑ ℓ : Fin N, jU ℓ) *
    (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ)⁻¹
  set d : ℝ → ℝ := fun y ↦ C * (β y)⁻¹ - s y
  set J : Fin N → ℝ := fun ℓ ↦ jU ℓ + c ℓ * C
  have hinv_pc : PiecewiseCont P (fun y ↦ (β y)⁻¹) := hβ.inv_of_pos_bound hm hβ_bound
  have hd_pc : PiecewiseCont P d := (hinv_pc.const_mul C).sub hs
  rcases rawZeroSourceCell_piecewiseC1 hd_pc J with ⟨hraw_c1, hraw_deriv, hraw_jpos, hraw_j0⟩
  set p₀ := rawZeroSourceCell P d J
  set p : ℝ → ℝ := fun y ↦ p₀ y - cellMean p₀
  have hp_c1 : PiecewiseC1 P p := hraw_c1.sub (piecewiseC1_const P (cellMean p₀))
  have hp_deriv : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv p y = d y := by
    intro ℓ y hy
    have hd0 : DifferentiableAt ℝ p₀ y :=
      (hraw_c1.differentiableOn ℓ).differentiableAt ((P.isOpen_subinterval ℓ).mem_nhds hy)
    have : deriv p y = deriv p₀ y - deriv (fun _ : ℝ ↦ cellMean p₀) y :=
      deriv_sub hd0 (differentiableAt_const _)
    rw [this, deriv_const, sub_zero, hraw_deriv ℓ y hy]
  have hflux_eq : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, β y * (s y + deriv p y) = C := by
    intro ℓ y hy
    have hβpos : β y ≠ 0 := ne_of_gt (lt_of_lt_of_le hm (hβ_bound y))
    rw [hp_deriv ℓ y hy]
    dsimp only [d]
    field_simp [hβpos]
    ring
  have hflux_pc : PiecewiseCont P (fun y ↦ β y * (s y + deriv p y)) := by
    refine (piecewiseCont_const P C).congr_subintervals ?_ hflux_eq
    intro y
    simp [hβ.periodic y, hs.periodic y, periodic_deriv hp_c1.toPiecewiseCont.periodic y]
  have hflux_c1 : PiecewiseC1 P (fun y ↦ β y * (s y + deriv p y)) := by
    refine ⟨hflux_pc, ?_, ?_⟩
    · intro ℓ y hy
      have hd1 : DifferentiableAt ℝ (fun z ↦ β z * (s z + deriv p z)) y := by
        refine (differentiableAt_const C).congr_of_eventuallyEq ?_
        filter_upwards [(P.isOpen_subinterval ℓ).mem_nhds hy] with z hz
        exact hflux_eq ℓ z hz
      exact hd1.differentiableWithinAt
    · refine (piecewiseCont_const P 0).congr_subintervals (periodic_deriv hflux_pc.periodic) ?_
      intro ℓ y hy
      have heq : deriv (fun z ↦ β z * (s z + deriv p z)) y = deriv (fun _ : ℝ ↦ C) y := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [(P.isOpen_subinterval ℓ).mem_nhds hy] with z hz
        exact hflux_eq ℓ z hz
      rw [heq, deriv_const]
  refine ⟨p, hp_c1, hflux_c1, ?_, ?_, ?_, ?_⟩
  · intro ℓ y hy
    have heq : deriv (fun z ↦ β z * (s z + deriv p z)) y = deriv (fun _ : ℝ ↦ C) y := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(P.isOpen_subinterval ℓ).mem_nhds hy] with z hz
      exact hflux_eq ℓ z hz
    rw [heq, deriv_const, add_zero]
  · intro ℓ
    have hmean_flux : ifaceMean (fun z ↦ β z * (s z + deriv p z)) (P.pos ℓ) = C := by
      rw [(jump_congr_subintervals hflux_pc (piecewiseCont_const P C) hflux_eq ℓ).2,
        ifaceMean_const]
    rw [hmean_flux]
    have hjp : jump p (P.pos ℓ) = jump p₀ (P.pos ℓ) := by
      rw [jump_sub_pos hraw_c1.toPiecewiseCont (piecewiseCont_const P (cellMean p₀)) ℓ,
        jump_const, sub_zero]
    rw [hjp]
    by_cases h0 : 0 < ℓ.1
    · exact hraw_jpos ℓ h0
    · have hℓ0 : ℓ = ⟨0, P.pos_N⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hℓ0, hraw_j0]
      have hmd : cellMean d = C * cellMean (fun y ↦ (β y)⁻¹) - cellMean s := by
        rw [cellMean_sub (hinv_pc.const_mul C) hs, cellMean_const_mul]
      have hC_bal : C * (cellMean (fun y ↦ (β y)⁻¹) + ∑ k : Fin N, c k) =
          cellMean s - ∑ k : Fin N, jU k := by
        dsimp only [C]
        rw [inv_mul_cancel_right₀ hdenom_ne]
      have hsumJ : ∑ k : Fin N, J k = J ⟨0, P.pos_N⟩ + ∑ k : Fin N, if 0 < k.1 then J k else 0 := by
        have h1 : ∀ k : Fin N, J k =
            (if k = ⟨0, P.pos_N⟩ then J k else 0) + (if 0 < k.1 then J k else 0) := by
          intro k
          by_cases hk : k = ⟨0, P.pos_N⟩
          · subst hk; simp
          · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h ↦ hk (Fin.ext h))
            simp [hk, hkpos]
        calc ∑ k : Fin N, J k
            = ∑ k : Fin N,
                ((if k = ⟨0, P.pos_N⟩ then J k else 0) + (if 0 < k.1 then J k else 0)) :=
              Finset.sum_congr rfl fun k _ ↦ h1 k
          _ = (∑ k : Fin N, if k = ⟨0, P.pos_N⟩ then J k else 0) +
                ∑ k : Fin N, if 0 < k.1 then J k else 0 := Finset.sum_add_distrib
          _ = J ⟨0, P.pos_N⟩ + ∑ k : Fin N, if 0 < k.1 then J k else 0 := by simp
      have hsumJ_exp : ∑ k : Fin N, J k = (∑ k : Fin N, jU k) + (∑ k : Fin N, c k) * C := by
        dsimp only [J]
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      dsimp only [J] at hsumJ hsumJ_exp ⊢
      linarith
  · intro ℓ
    rw [(jump_congr_subintervals hflux_pc (piecewiseCont_const P C) hflux_eq ℓ).1, jump_const]
  · rw [cellMean_sub hraw_c1.toPiecewiseCont (piecewiseCont_const P (cellMean p₀)),
      cellMean_const, sub_self]

/-- Constructive existence of a solution to cell problem $(\mathscr{P}_1)$. -/
theorem exists_solvesCellP1 {N : ℕ} (P : InterfacePartition N)
    {β : ℝ → ℝ} (hβ : PiecewiseCont P β) {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y)
    {c : Fin N → ℝ} (hc : ∀ ℓ, 0 ≤ c ℓ) :
    ∃ p₁ : ℝ → ℝ, SolvesCellP1 P β c p₁ := by
  simpa [solvesCellP1_iff] using
    exists_solvesCellBVP_zero_source P hβ (piecewiseCont_const P 1) hm hβ_bound (jU := fun _ ↦ 0) hc

/-- Constructive existence of a solution to the dissipative cell problem $(\mathscr{Q})$. -/
theorem exists_solvesCellQ {N : ℕ} (P : InterfacePartition N)
    {β : ℝ → ℝ} (hβ : PiecewiseCont P β) {m : ℝ} (hm : 0 < m) (hβ_bound : ∀ y, m ≤ β y)
    {c c' qC : Fin N → ℝ} (hc : ∀ ℓ, 0 ≤ c ℓ) :
    ∃ q : ℝ → ℝ, SolvesCellQ P β c c' qC q := by
  simpa [solvesCellQ_iff] using
    exists_solvesCellBVP_zero_source P hβ (piecewiseCont_const P 0) hm hβ_bound
      (jU := fun ℓ ↦ c' ℓ + qC ℓ) hc

end

end Papers.arxiv_2603_27641
