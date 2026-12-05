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

public import Papers.arxiv_2604_06947.Defs
public import Papers.arxiv_2604_06947.ConservationAndDimension

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# CFL Stability, Monotonicity, TVD, Crandall–Tartar Contraction, and Lemma 2.2 Repair

Formalization of Lemma 2.2 of Park, Ha, and Kang (`arXiv:2604.06947`),
together with:
1. Compiling counterexamples (`erratum_lemma_cfl_monotone_counterexample` and
   `erratum_lemma_cfl_laxFriedrichs_counterexample`) showing that under $\nu = \alpha \Delta t /
   \Delta x \le 1$ (even strictly below $1$, at $\nu = 4/5$, for the canonical Lax–Friedrichs
   splitting `laxFriedrichsPosFlux`/`laxFriedrichsNegFlux`), independent rounding of two-sided
   split fluxes $\phi^+, \phi^-$ can jointly jump by $2$ quanta across a single integer step
   $q \mapsto q + 1$, violating monotonicity, the discrete maximum principle, TVD, and $\ell^1$
   contraction.
2. The exact necessary and sufficient repaired stability condition `HasDiscreteCFLSlope ϕPos ϕNeg`
   (`hasDiscreteCFLSlope_iff_monotone_diagUpdate`), which holds automatically at $\nu \le 1$ for
   one-sided upwind fluxes (`hasDiscreteCFLSlope_of_right_upwind`,
   `hasDiscreteCFLSlope_of_left_upwind`), proving monotonicity, discrete maximum principle, TVD,
   and Crandall–Tartar $\ell^1$ contraction unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_06947.erratum_lemma_cfl_monotone_counterexample`,
  `Papers.arxiv_2604_06947.erratum_lemma_cfl_laxFriedrichs_counterexample`.
- `Papers.arxiv_2604_06947.monotone_transferPos`,
  `Papers.arxiv_2604_06947.antitone_transferNeg`,
  `Papers.arxiv_2604_06947.HasDiscreteCFLSlope`,
  `Papers.arxiv_2604_06947.HasDiscreteCFLSlope.step_pos_le_one`,
  `Papers.arxiv_2604_06947.HasDiscreteCFLSlope.step_neg_le_one`,
  `Papers.arxiv_2604_06947.hasDiscreteCFLSlope_of_right_upwind`,
  `Papers.arxiv_2604_06947.hasDiscreteCFLSlope_of_left_upwind`.
- `Papers.arxiv_2604_06947.hasDiscreteCFLSlope_iff_monotone_diagUpdate`,
  `Papers.arxiv_2604_06947.monotone_fqnmStep1D`,
  `Papers.arxiv_2604_06947.monotone_fqnmTraj1D`,
  `Papers.arxiv_2604_06947.fqnmStep1D_le_sup'`,
  `Papers.arxiv_2604_06947.inf'_le_fqnmStep1D`,
  `Papers.arxiv_2604_06947.fqnmTraj1D_le_sup'`,
  `Papers.arxiv_2604_06947.inf'_le_fqnmTraj1D`.
- `Papers.arxiv_2604_06947.crandall_tartar_l1_contraction`,
  `Papers.arxiv_2604_06947.l1DistInt_fqnmStep1D_le`,
  `Papers.arxiv_2604_06947.l1DistInt_fqnmTraj1D_le`,
  `Papers.arxiv_2604_06947.tvInt_fqnmStep1D_le`,
  `Papers.arxiv_2604_06947.tvInt_fqnmTraj1D_le`.

## Source correspondence

- `main.tex` (`arXiv:2604.06947`, Section 2.2):
  - `\label{lem:cfl_monotone}`, `\label{eq:l1_contraction}`:
    all declarations in this module.

## Formalization Notes

- Lemma 2.2: the statement asserts monotonicity, discrete maximum
  principle, TVD, and $\ell^1$ contraction solely under $\alpha \ge \max |f'(u)|$ and
  $\nu = \alpha \Delta t / \Delta x \le 1$. Even for the canonical Lax–Friedrichs splitting at
  $\nu = 4/5 < 1$, independent rounding of $\phi^+$ and $\phi^-$ allows a two-quantum diagonal
  jump; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2604_06947

open scoped BigOperators

/-! ### 1. Counterexample to Unmodified Borderline CFL ($\nu = 1$) in Lemma 2.2 -/

section ErratumCounterexample

/-- Zero physical flux $f(u) = 0$ used in the borderline CFL counterexample. -/
def erratumFlux (_u : ℝ) : ℝ := 0

/-- Right-going split flux $f^+(u) = \frac{1}{2}u + \frac{2}{5}$ (nondecreasing, slope $1/2$). -/
noncomputable def erratumFluxPos (u : ℝ) : ℝ := u / 2 + 2 / 5

/-- Left-going split flux $f^-(u) = -\frac{1}{2}u - \frac{2}{5}$ (nonincreasing, slope $-1/2$). -/
noncomputable def erratumFluxNeg (u : ℝ) : ℝ := -u / 2 - 2 / 5

/-- Uniform zero grid state $q^0 = (0, 0, 0)$ on $\mathbb{Z}/3\mathbb{Z}$. -/
def erratumStateZero : ZMod 3 → ℤ := fun _ ↦ 0

/-- Single-cell unit bump state $\tilde{q}^0 = (0, 1, 0)$ on $\mathbb{Z}/3\mathbb{Z}$. -/
def erratumStateBump : ZMod 3 → ℤ := fun i ↦ if i = 1 then 1 else 0

private lemma erratum_transfer_values :
    transferPos erratumFluxPos 1 1 1 0 = 0 ∧
    transferPos erratumFluxPos 1 1 1 1 = 1 ∧
    transferNeg erratumFluxNeg 1 1 1 0 = 0 ∧
    transferNeg erratumFluxNeg 1 1 1 1 = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transferPos_def, erratumFluxPos, round_eq_iff]; norm_num
  · rw [transferPos_def, erratumFluxPos, round_eq_iff]; norm_num
  · rw [transferNeg_def, erratumFluxNeg, round_eq_iff]; norm_num
  · rw [transferNeg_def, erratumFluxNeg, round_eq_iff]; norm_num

/-- **Counterexample to Lemma 2.2 at $\nu = 1$**:
For $f(u) = 0 = f^+(u) + f^-(u)$ with $f^\pm(u) = \pm(\frac{1}{2}u + \frac{2}{5})$, $\alpha = 1 \ge
\sup |f'| = 0$, $\Delta x = \Delta t = \delta = 1$ ($\nu = 1 \le 1$), and $N = 3$, the quantised
update violates monotonicity, the discrete maximum principle, TVD, and $\ell^1$ contraction. -/
theorem erratum_lemma_cfl_monotone_counterexample :
    let ϕPos := transferPos erratumFluxPos 1 1 1
    let ϕNeg := transferNeg erratumFluxNeg 1 1 1
    let Φ := countFlux ϕPos ϕNeg
    IsMonotoneFluxSplitting erratumFlux erratumFluxPos erratumFluxNeg ∧
      (∀ x y : ℝ, |erratumFlux y - erratumFlux x| ≤ 1 * |y - x|) ∧
      (1 : ℝ) * (1 / 1) ≤ 1 ∧
      erratumStateZero ≤ erratumStateBump ∧
      fqnmStep1D Φ erratumStateBump 1 < fqnmStep1D Φ erratumStateZero 1 ∧
      fqnmStep1D Φ erratumStateBump 1 <
        Finset.inf' Finset.univ Finset.univ_nonempty erratumStateBump ∧
      tvInt erratumStateBump < tvInt (fqnmStep1D Φ erratumStateBump) ∧
      l1DistInt erratumStateBump erratumStateZero <
        l1DistInt (fqnmStep1D Φ erratumStateBump) (fqnmStep1D Φ erratumStateZero) := by
  dsimp only
  obtain ⟨hp0, hp1, hm0, hm1⟩ := erratum_transfer_values
  set ϕPos := transferPos erratumFluxPos 1 1 1
  set ϕNeg := transferNeg erratumFluxNeg 1 1 1
  set Φ := countFlux ϕPos ϕNeg
  have hstepZero : fqnmStep1D Φ erratumStateZero = fun _ ↦ 0 := by
    ext i
    simp [fqnmStep1D_def, Φ, countFlux_def, ϕPos, ϕNeg, erratumStateZero, hp0, hm0]
  have h0ne1 : ((0 : ZMod 3) = 1) ↔ False := by decide
  have h2ne1 : ((2 : ZMod 3) = 1) ↔ False := by decide
  have hbump0 : fqnmStep1D Φ erratumStateBump (0 : ZMod 3) = 1 := by
    have h01 : ((0 : ZMod 3) + 1) = 1 := by decide
    have h0m1 : ((0 : ZMod 3) - 1) = 2 := by decide
    simp [fqnmStep1D_def, Φ, countFlux_def, ϕPos, ϕNeg, erratumStateBump, h01, h0m1,
      h0ne1, h2ne1, hp0, hm0, hm1]
  have hbump1 : fqnmStep1D Φ erratumStateBump (1 : ZMod 3) = -1 := by
    have h11 : ((1 : ZMod 3) + 1) = 2 := by decide
    simp [fqnmStep1D_def, Φ, countFlux_def, ϕPos, ϕNeg, erratumStateBump, h11,
      h0ne1, h2ne1, hp0, hp1, hm0, hm1]
  have hbump2 : fqnmStep1D Φ erratumStateBump (2 : ZMod 3) = 1 := by
    have h21 : ((2 : ZMod 3) + 1) = 0 := by decide
    have h2m1 : ((2 : ZMod 3) - 1) = 1 := by decide
    simp [fqnmStep1D_def, Φ, countFlux_def, ϕPos, ϕNeg, erratumStateBump, h21, h2m1,
      h0ne1, h2ne1, hp0, hp1, hm0]
  have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hsum3 : ∀ g : ZMod 3 → ℤ, ∑ x ∈ (Finset.univ : Finset (ZMod 3)), g x = g 0 + g 1 + g 2 := by
    intro g
    rw [huniv3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  have h01 : ((0 : ZMod 3) + 1) = 1 := by decide
  have h11 : ((1 : ZMod 3) + 1) = 2 := by decide
  have h21 : ((2 : ZMod 3) + 1) = 0 := by decide
  refine ⟨⟨fun u ↦ by simp [erratumFlux, erratumFluxPos, erratumFluxNeg]; ring,
      fun x y hxy ↦ by simp [erratumFluxPos]; linarith,
      fun x y hxy ↦ by simp [erratumFluxNeg]; linarith⟩,
    fun x y ↦ by simp [erratumFlux, abs_nonneg],
    by norm_num,
    fun i ↦ by fin_cases i <;> decide,
    ?_, ?_, ?_, ?_⟩
  · rw [hbump1, hstepZero]; norm_num
  · have hinf : 0 ≤ Finset.inf' Finset.univ Finset.univ_nonempty erratumStateBump := by
      rw [Finset.le_inf'_iff]
      intro i _; fin_cases i <;> decide
    rw [hbump1]; linarith
  · have htv0 : tvInt erratumStateBump = 2 := by
      rw [tvInt_def, hsum3]
      simp [erratumStateBump, h01, h11, h21, h0ne1, h2ne1]
    have htv1 : tvInt (fqnmStep1D Φ erratumStateBump) = 4 := by
      rw [tvInt_def, hsum3]
      simp [hbump0, hbump1, hbump2, h01, h11, h21]
    linarith
  · have hd0 : l1DistInt erratumStateBump erratumStateZero = 1 := by
      rw [l1DistInt_def, hsum3]
      simp [erratumStateBump, erratumStateZero, h0ne1, h2ne1]
    have hd1 : l1DistInt (fqnmStep1D Φ erratumStateBump) (fqnmStep1D Φ erratumStateZero) = 3 := by
      rw [l1DistInt_def, hsum3]
      simp [hstepZero, hbump0, hbump1, hbump2]
    linarith

/-- Uniform level-$1$ grid state $q_{\mathrm{LF}}^0 = (1, 1, 1)$ on $\mathbb{Z}/3\mathbb{Z}$. -/
def erratumLFStateBase : ZMod 3 → ℤ := fun _ ↦ 1

/-- Single-cell bump state $\tilde{q}_{\mathrm{LF}}^0 = (1, 2, 1)$ on $\mathbb{Z}/3\mathbb{Z}$. -/
def erratumLFStateBump : ZMod 3 → ℤ := fun i ↦ if i = 1 then 2 else 1

/-- **Counterexample to Lemma 2.2 for the canonical Lax–Friedrichs splitting at $\nu = 4/5 < 1$**:
Even for the unshifted Lax–Friedrichs splitting `laxFriedrichsPosFlux erratumFlux 1` and
`laxFriedrichsNegFlux erratumFlux 1` ($f(u) = 0$, $f^\pm(u) = \pm u / 2$, $\alpha = 1 \ge
\sup |f'| = 0$) with $\Delta t = 4/5$, $\Delta x = 1$, $\delta = 1$ ($\nu = 4/5 < 1$), we have
$\phi^\pm(1) = \mathrm{round}(\pm 2/5) = 0$ and $\phi^\pm(2) = \mathrm{round}(\pm 4/5) = \pm 1$,
so one FQNM step on $\mathbb{Z}/3\mathbb{Z}$ maps $(1, 2, 1) \mapsto (2, 0, 2)$, violating
monotonicity, the discrete maximum principle, TVD, and $\ell^1$ contraction. -/
theorem erratum_lemma_cfl_laxFriedrichs_counterexample :
    let fPos := laxFriedrichsPosFlux erratumFlux 1
    let fNeg := laxFriedrichsNegFlux erratumFlux 1
    let ϕPos := transferPos fPos (4 / 5) 1 1
    let ϕNeg := transferNeg fNeg (4 / 5) 1 1
    let Φ := countFlux ϕPos ϕNeg
    IsMonotoneFluxSplitting erratumFlux fPos fNeg ∧
      (∀ x y : ℝ, |erratumFlux y - erratumFlux x| ≤ 1 * |y - x|) ∧
      (1 : ℝ) * ((4 / 5 : ℝ) / 1) < 1 ∧
      erratumLFStateBase ≤ erratumLFStateBump ∧
      fqnmStep1D Φ erratumLFStateBump 1 < fqnmStep1D Φ erratumLFStateBase 1 ∧
      fqnmStep1D Φ erratumLFStateBump 1 <
        Finset.inf' Finset.univ Finset.univ_nonempty erratumLFStateBump ∧
      tvInt erratumLFStateBump < tvInt (fqnmStep1D Φ erratumLFStateBump) ∧
      l1DistInt erratumLFStateBump erratumLFStateBase <
        l1DistInt (fqnmStep1D Φ erratumLFStateBump) (fqnmStep1D Φ erratumLFStateBase) := by
  dsimp only
  set fPos := laxFriedrichsPosFlux erratumFlux 1
  set fNeg := laxFriedrichsNegFlux erratumFlux 1
  set ϕPos := transferPos fPos (4 / 5) 1 1
  set ϕNeg := transferNeg fNeg (4 / 5) 1 1
  set Φ := countFlux ϕPos ϕNeg
  have hp1 : ϕPos 1 = 0 := by
    simp only [ϕPos, transferPos_def, fPos, laxFriedrichsPosFlux_def, erratumFlux, round_eq_iff]
    norm_num
  have hp2 : ϕPos 2 = 1 := by
    simp only [ϕPos, transferPos_def, fPos, laxFriedrichsPosFlux_def, erratumFlux, round_eq_iff]
    norm_num
  have hm1 : ϕNeg 1 = 0 := by
    simp only [ϕNeg, transferNeg_def, fNeg, laxFriedrichsNegFlux_def, erratumFlux, round_eq_iff]
    norm_num
  have hm2 : ϕNeg 2 = -1 := by
    simp only [ϕNeg, transferNeg_def, fNeg, laxFriedrichsNegFlux_def, erratumFlux, round_eq_iff]
    norm_num
  have hstepBase : fqnmStep1D Φ erratumLFStateBase = fun _ ↦ 1 := by
    ext i; exact fqnmStep1D_const Φ 1 i
  have h0ne1 : ((0 : ZMod 3) = 1) ↔ False := by decide
  have h2ne1 : ((2 : ZMod 3) = 1) ↔ False := by decide
  have h01 : ((0 : ZMod 3) + 1) = 1 := by decide
  have h11 : ((1 : ZMod 3) + 1) = 2 := by decide
  have h21 : ((2 : ZMod 3) + 1) = 0 := by decide
  have h0m1 : ((0 : ZMod 3) - 1) = 2 := by decide
  have h2m1 : ((2 : ZMod 3) - 1) = 1 := by decide
  have hbump0 : fqnmStep1D Φ erratumLFStateBump (0 : ZMod 3) = 2 := by
    simp [fqnmStep1D_def, Φ, countFlux_def, erratumLFStateBump, h01, h0m1, h0ne1, h2ne1,
      hp1, hm1, hm2]
  have hbump1 : fqnmStep1D Φ erratumLFStateBump (1 : ZMod 3) = 0 := by
    simp [fqnmStep1D_def, Φ, countFlux_def, erratumLFStateBump, h11, h0ne1, h2ne1,
      hp1, hp2, hm1, hm2]
  have hbump2 : fqnmStep1D Φ erratumLFStateBump (2 : ZMod 3) = 2 := by
    simp [fqnmStep1D_def, Φ, countFlux_def, erratumLFStateBump, h21, h2m1, h0ne1, h2ne1,
      hp1, hp2, hm1]
  have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hsum3 : ∀ g : ZMod 3 → ℤ, ∑ x ∈ (Finset.univ : Finset (ZMod 3)), g x = g 0 + g 1 + g 2 := by
    intro g
    rw [huniv3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  have hlip0 : ∀ x y : ℝ, |erratumFlux y - erratumFlux x| ≤ 1 * |y - x| := by
    intro x y; simp [erratumFlux, abs_nonneg]
  refine ⟨isMonotoneFluxSplitting_laxFriedrichs hlip0, hlip0, by norm_num,
    fun i ↦ by fin_cases i <;> decide, ?_, ?_, ?_, ?_⟩
  · rw [hbump1, hstepBase]; norm_num
  · have hinf : 1 ≤ Finset.inf' Finset.univ Finset.univ_nonempty erratumLFStateBump := by
      rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> decide
    rw [hbump1]; linarith
  · have htv0 : tvInt erratumLFStateBump = 2 := by
      rw [tvInt_def, hsum3]
      simp [erratumLFStateBump, h01, h11, h21, h0ne1, h2ne1]
    have htv1 : tvInt (fqnmStep1D Φ erratumLFStateBump) = 4 := by
      rw [tvInt_def, hsum3]
      simp [hbump0, hbump1, hbump2, h01, h11, h21]
    linarith
  · have hd0 : l1DistInt erratumLFStateBump erratumLFStateBase = 1 := by
      rw [l1DistInt_def, hsum3]
      simp [erratumLFStateBump, erratumLFStateBase, h0ne1, h2ne1]
    have hd1 :
        l1DistInt (fqnmStep1D Φ erratumLFStateBump) (fqnmStep1D Φ erratumLFStateBase) = 3 := by
      rw [l1DistInt_def, hsum3]
      simp [hstepBase, hbump0, hbump1, hbump2]
    linarith

end ErratumCounterexample

/-! ### 2. Monotonicity of Rounded Tables and Discrete CFL Slope Condition -/

section MonotoneTransfer

/-- Step 1 of Lemma 2.2: if $f^+$ is nondecreasing, $\Delta t / \Delta x \ge 0$, and $\delta > 0$,
then $\phi^+(q) = \mathrm{round}(f^+(\delta q) \frac{\Delta t}{\Delta x} \delta^{-1})$ is
nondecreasing on $\mathbb{Z}$. -/
theorem monotone_transferPos {fPos : ℝ → ℝ} (hfPos : Monotone fPos)
    {dt dx δ : ℝ} (hcfl : 0 ≤ dt / dx) (hδ : 0 < δ) :
    Monotone (transferPos fPos dt dx δ) := by
  intro q₁ q₂ hq
  rw [transferPos_def, transferPos_def, round_eq, round_eq]
  have harg : δ * (q₁ : ℝ) ≤ δ * (q₂ : ℝ) :=
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr hq) hδ.le
  have hf : fPos (δ * (q₁ : ℝ)) ≤ fPos (δ * (q₂ : ℝ)) := hfPos harg
  have hmul :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hcfl) (inv_nonneg.mpr hδ.le)
  exact Int.floor_mono (by linarith)

/-- Step 1 of Lemma 2.2: if $f^-$ is nonincreasing, $\Delta t / \Delta x \ge 0$, and $\delta > 0$,
then $\phi^-(q) = \mathrm{round}(f^-(\delta q) \frac{\Delta t}{\Delta x} \delta^{-1})$ is
nonincreasing on $\mathbb{Z}$. -/
theorem antitone_transferNeg {fNeg : ℝ → ℝ} (hfNeg : Antitone fNeg)
    {dt dx δ : ℝ} (hcfl : 0 ≤ dt / dx) (hδ : 0 < δ) :
    Antitone (transferNeg fNeg dt dx δ) := by
  intro q₁ q₂ hq
  rw [transferNeg_def, transferNeg_def, round_eq, round_eq]
  have harg : δ * (q₁ : ℝ) ≤ δ * (q₂ : ℝ) :=
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr hq) hδ.le
  have hf : fNeg (δ * (q₂ : ℝ)) ≤ fNeg (δ * (q₁ : ℝ)) := hfNeg harg
  have hmul :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hcfl) (inv_nonneg.mpr hδ.le)
  exact Int.floor_mono (by linarith)

/-- Discrete diagonal CFL condition ensuring that the diagonal stencil map
$q \mapsto q - \phi^+(q) + \phi^-(q)$ is nondecreasing: across every unit quantum step
$q \mapsto q + 1$, the combined jump $(\phi^+(q+1) - \phi^+(q)) - (\phi^-(q+1) - \phi^-(q))$
is at most $1$. -/
def HasDiscreteCFLSlope (ϕPos ϕNeg : ℤ → ℤ) : Prop :=
  ∀ q : ℤ, (ϕPos (q + 1) - ϕPos q) - (ϕNeg (q + 1) - ϕNeg q) ≤ 1

@[simp, grind =]
theorem hasDiscreteCFLSlope_iff (ϕPos ϕNeg : ℤ → ℤ) :
    HasDiscreteCFLSlope ϕPos ϕNeg ↔
      ∀ q : ℤ, (ϕPos (q + 1) - ϕPos q) - (ϕNeg (q + 1) - ϕNeg q) ≤ 1 :=
  Iff.rfl

/-- Under `Antitone ϕNeg`, `HasDiscreteCFLSlope ϕPos ϕNeg` implies the unit-step bound
$\phi^+(q + 1) - \phi^+(q) \le 1$ for every $q \in \mathbb{Z}$. -/
theorem HasDiscreteCFLSlope.step_pos_le_one {ϕPos ϕNeg : ℤ → ℤ}
    (hcfl : HasDiscreteCFLSlope ϕPos ϕNeg) (hNeg : Antitone ϕNeg) (q : ℤ) :
    ϕPos (q + 1) - ϕPos q ≤ 1 := by
  have h1 := hcfl q
  have h2 : ϕNeg (q + 1) ≤ ϕNeg q := hNeg (by omega)
  omega

/-- Under `Monotone ϕPos`, `HasDiscreteCFLSlope ϕPos ϕNeg` implies the unit-step bound
$\phi^-(q) - \phi^-(q + 1) \le 1$ for every $q \in \mathbb{Z}$. -/
theorem HasDiscreteCFLSlope.step_neg_le_one {ϕPos ϕNeg : ℤ → ℤ}
    (hcfl : HasDiscreteCFLSlope ϕPos ϕNeg) (hPos : Monotone ϕPos) (q : ℤ) :
    ϕNeg q - ϕNeg (q + 1) ≤ 1 := by
  have h1 := hcfl q
  have h2 : ϕPos q ≤ ϕPos (q + 1) := hPos (by omega)
  omega

private lemma round_sub_round_le_one_of_sub_le_one {a b : ℝ} (hab : a - b ≤ 1) :
    round a - round b ≤ 1 := by
  have ha : (round a : ℝ) ≤ a + 1 / 2 := by
    rw [round_eq]; exact Int.floor_le _
  have hb : b - 1 / 2 < (round b : ℝ) := by
    rw [round_eq]
    have := Int.lt_floor_add_one (b + 1 / 2)
    linarith
  have hlt : ((round a - round b : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by
    push_cast; linarith
  exact Int.lt_add_one_iff.mp (Int.cast_lt.mp hlt)

/-- For a right-going upwind flux ($f^- = 0$, $0 \le f^+(y) - f^+(x) \le \alpha(y - x)$ for
$x \le y$), the classical CFL condition $\nu = \alpha \Delta t / \Delta x \le 1$ implies
`HasDiscreteCFLSlope`. -/
theorem hasDiscreteCFLSlope_of_right_upwind {fPos fNeg : ℝ → ℝ}
    (hfNeg0 : ∀ u : ℝ, fNeg u = 0)
    {α dt dx δ : ℝ} (hδ : 0 < δ) (hcfl_nonneg : 0 ≤ dt / dx)
    (hlip : ∀ x y : ℝ, x ≤ y → fPos y - fPos x ≤ α * (y - x))
    (hnu : α * (dt / dx) ≤ 1) :
    HasDiscreteCFLSlope (transferPos fPos dt dx δ) (transferNeg fNeg dt dx δ) := by
  intro q
  have hneg : ∀ z : ℤ, transferNeg fNeg dt dx δ z = 0 := fun z ↦ by
    simp [transferNeg_def, hfNeg0]
  rw [hneg (q + 1), hneg q, sub_self, sub_zero]
  rw [transferPos_def, transferPos_def]
  refine round_sub_round_le_one_of_sub_le_one ?_
  have hxy : δ * (q : ℝ) ≤ δ * ((q + 1 : ℤ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr (by omega)) hδ.le
  have hstep : fPos (δ * ((q + 1 : ℤ) : ℝ)) - fPos (δ * (q : ℝ)) ≤ α * δ := by
    have h1 := hlip _ _ hxy
    have h2 : δ * ((q + 1 : ℤ) : ℝ) - δ * (q : ℝ) = δ := by push_cast; ring
    rwa [h2] at h1
  calc
    fPos (δ * ((q + 1 : ℤ) : ℝ)) * (dt / dx) * δ⁻¹ -
        fPos (δ * (q : ℝ)) * (dt / dx) * δ⁻¹
      = (fPos (δ * ((q + 1 : ℤ) : ℝ)) - fPos (δ * (q : ℝ))) * ((dt / dx) * δ⁻¹) := by ring
    _ ≤ (α * δ) * ((dt / dx) * δ⁻¹) :=
        mul_le_mul_of_nonneg_right hstep (mul_nonneg hcfl_nonneg (inv_nonneg.mpr hδ.le))
    _ = α * (dt / dx) * (δ * δ⁻¹) := by ring
    _ = α * (dt / dx) := by rw [mul_inv_cancel₀ hδ.ne', mul_one]
    _ ≤ 1 := hnu

/-- For a left-going upwind flux ($f^+ = 0$, $0 \le f^-(x) - f^-(y) \le \alpha(y - x)$ for
$x \le y$), the classical CFL condition $\nu = \alpha \Delta t / \Delta x \le 1$ implies
`HasDiscreteCFLSlope`. -/
theorem hasDiscreteCFLSlope_of_left_upwind {fPos fNeg : ℝ → ℝ}
    (hfPos0 : ∀ u : ℝ, fPos u = 0)
    {α dt dx δ : ℝ} (hδ : 0 < δ) (hcfl_nonneg : 0 ≤ dt / dx)
    (hlip : ∀ x y : ℝ, x ≤ y → fNeg x - fNeg y ≤ α * (y - x))
    (hnu : α * (dt / dx) ≤ 1) :
    HasDiscreteCFLSlope (transferPos fPos dt dx δ) (transferNeg fNeg dt dx δ) := by
  intro q
  have hpos : ∀ z : ℤ, transferPos fPos dt dx δ z = 0 := fun z ↦ by
    simp [transferPos_def, hfPos0]
  rw [hpos (q + 1), hpos q, sub_self, zero_sub, neg_sub]
  rw [transferNeg_def, transferNeg_def]
  refine round_sub_round_le_one_of_sub_le_one ?_
  have hxy : δ * (q : ℝ) ≤ δ * ((q + 1 : ℤ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr (by omega)) hδ.le
  have hstep : fNeg (δ * (q : ℝ)) - fNeg (δ * ((q + 1 : ℤ) : ℝ)) ≤ α * δ := by
    have h1 := hlip _ _ hxy
    have h2 : δ * ((q + 1 : ℤ) : ℝ) - δ * (q : ℝ) = δ := by push_cast; ring
    rwa [h2] at h1
  calc
    fNeg (δ * (q : ℝ)) * (dt / dx) * δ⁻¹ -
        fNeg (δ * ((q + 1 : ℤ) : ℝ)) * (dt / dx) * δ⁻¹
      = (fNeg (δ * (q : ℝ)) - fNeg (δ * ((q + 1 : ℤ) : ℝ))) * ((dt / dx) * δ⁻¹) := by ring
    _ ≤ (α * δ) * ((dt / dx) * δ⁻¹) :=
        mul_le_mul_of_nonneg_right hstep (mul_nonneg hcfl_nonneg (inv_nonneg.mpr hδ.le))
    _ = α * (dt / dx) * (δ * δ⁻¹) := by ring
    _ = α * (dt / dx) := by rw [mul_inv_cancel₀ hδ.ne', mul_one]
    _ ≤ 1 := hnu

end MonotoneTransfer

/-! ### 3. Monotonicity, Maximum Principle, TVD, and Crandall–Tartar $\ell^1$ Contraction -/

section MonotoneSchemeProperties

/-- Under `HasDiscreteCFLSlope ϕPos ϕNeg`, the diagonal self-update map
$q \mapsto q - \phi^+(q) + \phi^-(q)$ is monotone on $\mathbb{Z}$. -/
theorem monotone_diagUpdate {ϕPos ϕNeg : ℤ → ℤ} (hcfl : HasDiscreteCFLSlope ϕPos ϕNeg) :
    Monotone (fun q : ℤ ↦ q - ϕPos q + ϕNeg q) := by
  intro q₁ q₂ hq
  dsimp only
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, q₂ = q₁ + (k : ℤ) := ⟨(q₂ - q₁).toNat, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hcfl (q₁ + (k : ℤ))
    have hcast : q₁ + ((k + 1 : ℕ) : ℤ) = (q₁ + (k : ℤ)) + 1 := by push_cast; ring
    rw [hcast]
    omega

/-- `HasDiscreteCFLSlope ϕPos ϕNeg` is both necessary and sufficient for monotonicity of the
diagonal self-update map $q \mapsto q - \phi^+(q) + \phi^-(q)$ on $\mathbb{Z}$. -/
theorem hasDiscreteCFLSlope_iff_monotone_diagUpdate (ϕPos ϕNeg : ℤ → ℤ) :
    HasDiscreteCFLSlope ϕPos ϕNeg ↔ Monotone (fun q : ℤ ↦ q - ϕPos q + ϕNeg q) := by
  refine ⟨monotone_diagUpdate, fun hmono q ↦ ?_⟩
  have h := hmono (show q ≤ q + 1 by omega)
  dsimp only at h
  omega

/-- **Lemma 2.2 (Scheme monotonicity)**:
Whenever $\phi^+$ is nondecreasing, $\phi^-$ is nonincreasing, and `HasDiscreteCFLSlope ϕPos ϕNeg`
holds, the one-step FQNM update `fqnmStep1D (countFlux ϕPos ϕNeg)` is monotone on $\mathbb{Z}^N$. -/
theorem monotone_fqnmStep1D {N : ℕ} {ϕPos ϕNeg : ℤ → ℤ}
    (hPos : Monotone ϕPos) (hNeg : Antitone ϕNeg) (hcfl : HasDiscreteCFLSlope ϕPos ϕNeg) :
    Monotone (fqnmStep1D (N := N) (countFlux ϕPos ϕNeg)) := by
  intro q p hqp i
  have hdiag := monotone_diagUpdate hcfl (hqp i)
  dsimp only at hdiag
  have hleft := hPos (hqp (i - 1))
  have hright := hNeg (hqp (i + 1))
  simp only [fqnmStep1D_def, countFlux_def]
  omega

/-- Multi-step monotonicity of `fqnmTraj1D` in the initial condition. -/
theorem monotone_fqnmTraj1D {N : ℕ} {ϕPos ϕNeg : ℤ → ℤ}
    (hPos : Monotone ϕPos) (hNeg : Antitone ϕNeg) (hcfl : HasDiscreteCFLSlope ϕPos ϕNeg) (n : ℕ) :
    Monotone (fun q₀ : ZMod N → ℤ ↦ fqnmTraj1D (countFlux ϕPos ϕNeg) q₀ n) :=
  (monotone_fqnmStep1D hPos hNeg hcfl).iterate n

/-- **Lemma 2.2 (i) (Discrete maximum principle — upper bound)**:
For any monotone flux-difference update on a nonempty periodic grid $\mathbb{Z}/N\mathbb{Z}$,
$q_i^{n+1} \le \max_j q_j^n$. -/
theorem fqnmStep1D_le_sup' {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ)) (q : ZMod N → ℤ) (i : ZMod N) :
    fqnmStep1D Φ q i ≤ Finset.sup' Finset.univ Finset.univ_nonempty q := by
  set M := Finset.sup' Finset.univ Finset.univ_nonempty q
  have hle : q ≤ fun _ : ZMod N ↦ M := fun j ↦ Finset.le_sup' q (Finset.mem_univ j)
  calc
    fqnmStep1D Φ q i ≤ fqnmStep1D Φ (fun _ ↦ M) i := hmono hle i
    _ = M := fqnmStep1D_const Φ M i

/-- **Lemma 2.2 (i) (Discrete maximum principle — lower bound)**:
$\min_j q_j^n \le q_i^{n+1}$. -/
theorem inf'_le_fqnmStep1D {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ)) (q : ZMod N → ℤ) (i : ZMod N) :
    Finset.inf' Finset.univ Finset.univ_nonempty q ≤ fqnmStep1D Φ q i := by
  set m := Finset.inf' Finset.univ Finset.univ_nonempty q
  have hle : (fun _ : ZMod N ↦ m) ≤ q := fun j ↦ Finset.inf'_le q (Finset.mem_univ j)
  calc
    m = fqnmStep1D Φ (fun _ ↦ m) i := (fqnmStep1D_const Φ m i).symm
    _ ≤ fqnmStep1D Φ q i := hmono hle i

/-- Multi-step discrete maximum principle (upper bound) for `fqnmTraj1D`. -/
theorem fqnmTraj1D_le_sup' {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ)) (q₀ : ZMod N → ℤ) (n : ℕ) (i : ZMod N) :
    fqnmTraj1D Φ q₀ n i ≤ Finset.sup' Finset.univ Finset.univ_nonempty q₀ := by
  induction n generalizing i with
  | zero => exact Finset.le_sup' q₀ (Finset.mem_univ i)
  | succ n ih =>
    rw [fqnmTraj1D_succ]
    refine (fqnmStep1D_le_sup' hmono (fqnmTraj1D Φ q₀ n) i).trans ?_
    rw [Finset.sup'_le_iff]
    intro j _
    exact ih j

/-- Multi-step discrete maximum principle (lower bound) for `fqnmTraj1D`. -/
theorem inf'_le_fqnmTraj1D {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ)) (q₀ : ZMod N → ℤ) (n : ℕ) (i : ZMod N) :
    Finset.inf' Finset.univ Finset.univ_nonempty q₀ ≤ fqnmTraj1D Φ q₀ n i := by
  induction n generalizing i with
  | zero => exact Finset.inf'_le q₀ (Finset.mem_univ i)
  | succ n ih =>
    rw [fqnmTraj1D_succ]
    refine le_trans ?_ (inf'_le_fqnmStep1D hmono (fqnmTraj1D Φ q₀ n) i)
    rw [Finset.le_inf'_iff]
    intro j _
    exact ih j

/-- **Crandall–Tartar Lemma (1980)**:
Any order-preserving (`Monotone`) and mass-conserving map $T : (\iota \to \mathbb{Z}) \to
(\iota \to \mathbb{Z})$ on a finite index set $\iota$ is $\ell^1$-contractive:
$\sum_{i \in \iota} |T u_i - T v_i| \le \sum_{i \in \iota} |u_i - v_i|$. -/
theorem crandall_tartar_l1_contraction {ι : Type*} [Fintype ι]
    {T : (ι → ℤ) → (ι → ℤ)} (hmono : Monotone T)
    (hcons : ∀ u : ι → ℤ, ∑ i : ι, T u i = ∑ i : ι, u i) (u v : ι → ℤ) :
    ∑ i : ι, |T u i - T v i| ≤ ∑ i : ι, |u i - v i| := by
  let w : ι → ℤ := fun i ↦ max (u i) (v i)
  have huw : u ≤ w := fun i ↦ le_max_left (u i) (v i)
  have hvw : v ≤ w := fun i ↦ le_max_right (u i) (v i)
  have hmax_le : ∀ i : ι, max (T u i) (T v i) ≤ T w i := fun i ↦
    max_le (hmono huw i) (hmono hvw i)
  have habs_eq : ∀ a b : ℤ, |a - b| = 2 * max a b - (a + b) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; omega
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; omega
  calc
    ∑ i : ι, |T u i - T v i|
      = ∑ i : ι, (2 * max (T u i) (T v i) - (T u i + T v i)) :=
        Finset.sum_congr rfl fun i _ ↦ habs_eq (T u i) (T v i)
    _ = 2 * (∑ i : ι, max (T u i) (T v i)) - (∑ i : ι, T u i) - (∑ i : ι, T v i) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]; ring
    _ ≤ 2 * (∑ i : ι, T w i) - (∑ i : ι, T u i) - (∑ i : ι, T v i) := by
        have hsum : ∑ i : ι, max (T u i) (T v i) ≤ ∑ i : ι, T w i :=
          Finset.sum_le_sum fun i _ ↦ hmax_le i
        omega
    _ = 2 * (∑ i : ι, w i) - (∑ i : ι, u i) - (∑ i : ι, v i) := by
        rw [hcons w, hcons u, hcons v]
    _ = ∑ i : ι, (2 * max (u i) (v i) - (u i + v i)) := by
        simp only [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]; ring
    _ = ∑ i : ι, |u i - v i| :=
        Finset.sum_congr rfl fun i _ ↦ (habs_eq (u i) (v i)).symm

/-- **Lemma 2.2 (iii) ($\ell^1$ contraction / stability)**:
For any monotone 1D conservative FQNM update,
$\|q^{n+1} - \tilde{q}^{n+1}\|_{\ell^1} \le \|q^n - \tilde{q}^n\|_{\ell^1}$. -/
theorem l1DistInt_fqnmStep1D_le {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ))
    (q p : ZMod N → ℤ) :
    l1DistInt (fqnmStep1D Φ q) (fqnmStep1D Φ p) ≤ l1DistInt q p :=
  crandall_tartar_l1_contraction hmono (discrete_stokes_1d Φ) q p

/-- Multi-step $\ell^1$ contraction for `fqnmTraj1D`. -/
theorem l1DistInt_fqnmTraj1D_le {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ))
    (q₀ p₀ : ZMod N → ℤ) (n : ℕ) :
    l1DistInt (fqnmTraj1D Φ q₀ n) (fqnmTraj1D Φ p₀ n) ≤ l1DistInt q₀ p₀ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [fqnmTraj1D_succ, fqnmTraj1D_succ]
    exact (l1DistInt_fqnmStep1D_le hmono _ _).trans ih

/-- **Lemma 2.2 (ii) (Total Variation Diminishing — TVD)**:
For any monotone 1D conservative FQNM update, $\mathrm{TV}(q^{n+1}) \le \mathrm{TV}(q^n)$.
This follows immediately from Crandall–Tartar $\ell^1$ contraction applied to $q$ and its unit
spatial shift $i \mapsto q_{i+1}$. -/
theorem tvInt_fqnmStep1D_le {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ))
    (q : ZMod N → ℤ) :
    tvInt (fqnmStep1D Φ q) ≤ tvInt q := by
  have hshift : (fun i : ZMod N ↦ fqnmStep1D Φ q (i + 1)) =
      fqnmStep1D Φ (fun i : ZMod N ↦ q (i + 1)) := by
    ext i; exact (fqnmStep1D_shift Φ q 1 i).symm
  rw [tvInt_def]
  change l1DistInt (fun i ↦ fqnmStep1D Φ q (i + 1)) (fqnmStep1D Φ q) ≤
    l1DistInt (fun i ↦ q (i + 1)) q
  rw [hshift]
  exact crandall_tartar_l1_contraction hmono (discrete_stokes_1d Φ) (fun i ↦ q (i + 1)) q

/-- Multi-step Total Variation Diminishing bound $\mathrm{TV}(q^n) \le \mathrm{TV}(q^0)$. -/
theorem tvInt_fqnmTraj1D_le {N : ℕ} [NeZero N] {Φ : ℤ → ℤ → ℤ}
    (hmono : Monotone (fqnmStep1D (N := N) Φ))
    (q₀ : ZMod N → ℤ) (n : ℕ) :
    tvInt (fqnmTraj1D Φ q₀ n) ≤ tvInt q₀ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [fqnmTraj1D_succ]
    exact (tvInt_fqnmStep1D_le hmono _).trans ih

/-- **Lemma 2.2 (Repaired CFL stability, monotonicity, DMP, TVD, and $\ell^1$ contraction)**:
For any monotone flux splitting $f = f^+ + f^-$ with $\Delta t / \Delta x \ge 0$, $\delta > 0$,
and discrete diagonal CFL slope condition `HasDiscreteCFLSlope ϕPos ϕNeg`, the quantised
conservative scheme is monotone and satisfies (i) the discrete maximum principle, (ii) TVD, and
(iii) $\ell^1$ contraction on $\mathbb{Z}/N\mathbb{Z}$. -/
theorem lemma_cfl_monotone_repaired {N : ℕ} [NeZero N] {f fPos fNeg : ℝ → ℝ}
    (hsplit : IsMonotoneFluxSplitting f fPos fNeg)
    {dt dx δ : ℝ} (hcfl_nonneg : 0 ≤ dt / dx) (hδ : 0 < δ)
    (hcfl : HasDiscreteCFLSlope (transferPos fPos dt dx δ) (transferNeg fNeg dt dx δ)) :
    let Φ := countFlux (transferPos fPos dt dx δ) (transferNeg fNeg dt dx δ)
    Monotone (fqnmStep1D (N := N) Φ) ∧
      (∀ (q₀ : ZMod N → ℤ) (n : ℕ) (i : ZMod N),
        Finset.inf' Finset.univ Finset.univ_nonempty q₀ ≤ fqnmTraj1D Φ q₀ n i ∧
        fqnmTraj1D Φ q₀ n i ≤ Finset.sup' Finset.univ Finset.univ_nonempty q₀) ∧
      (∀ (q₀ : ZMod N → ℤ) (n : ℕ), tvInt (fqnmTraj1D Φ q₀ n) ≤ tvInt q₀) ∧
      (∀ (q₀ p₀ : ZMod N → ℤ) (n : ℕ),
        l1DistInt (fqnmTraj1D Φ q₀ n) (fqnmTraj1D Φ p₀ n) ≤ l1DistInt q₀ p₀) := by
  dsimp only
  have hPos : Monotone (transferPos fPos dt dx δ) :=
    monotone_transferPos hsplit.2.1 hcfl_nonneg hδ
  have hNeg : Antitone (transferNeg fNeg dt dx δ) :=
    antitone_transferNeg hsplit.2.2 hcfl_nonneg hδ
  have hmono := monotone_fqnmStep1D (N := N) hPos hNeg hcfl
  exact ⟨hmono,
    fun q₀ n i ↦ ⟨inf'_le_fqnmTraj1D hmono q₀ n i, fqnmTraj1D_le_sup' hmono q₀ n i⟩,
    tvInt_fqnmTraj1D_le hmono,
    l1DistInt_fqnmTraj1D_le hmono⟩

end MonotoneSchemeProperties

end Papers.arxiv_2604_06947
