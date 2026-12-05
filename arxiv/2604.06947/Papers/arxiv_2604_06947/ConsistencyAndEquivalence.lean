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

import Mathlib.Topology.Algebra.Order.Field

/-!
# Update-Level Correspondence, Consistency, and Transfer-Operator Equivalence

Formalization of Proposition 2.1, Theorem 2.3, and Theorem 2.5 of
Park, Ha, and Kang (`arXiv:2604.06947`).

## Main declarations

- `Papers.arxiv_2604_06947.transferPos_residual_bound`,
  `Papers.arxiv_2604_06947.transferNeg_residual_bound`,
  `Papers.arxiv_2604_06947.operator_quantisation_error_step`,
  `Papers.arxiv_2604_06947.operator_quantisation_error_rate`,
  `Papers.arxiv_2604_06947.operator_quantisation_error_cfl`.
- `Papers.arxiv_2604_06947.fqnm_consistency_tendsto_zero`.
- `Papers.arxiv_2604_06947.quantisedFluxFromClassical`,
  `Papers.arxiv_2604_06947.transfer_operator_equivalence`,
  `Papers.arxiv_2604_06947.transfer_operator_equivalence_reconstructed`,
  `Papers.arxiv_2604_06947.godunov_laxFriedrichs_collapse_witness`.

## Source correspondence

- `main.tex` (`arXiv:2604.06947`, Section 2.1–2.2):
  - `\label{prop:operator_quantisation_error}`,
    `\label{eq:operator_quantisation_error_asymptotic}`: `operator_quantisation_error_step`,
    `operator_quantisation_error_rate`, `operator_quantisation_error_cfl`.
  - `\label{thm:consistency}`: `fqnm_consistency_tendsto_zero`.
  - `\label{thm:transfer_operator_equivalence}`,
    `\label{eq:transfer_operator_equivalence_condition}`: `quantisedFluxFromClassical`,
    `transfer_operator_equivalence`, `transfer_operator_equivalence_reconstructed`,
    `godunov_laxFriedrichs_collapse_witness`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_06947

open Filter Topology

/-! ### 1. Proposition 2.1: Update-Level Correspondence with Classical Split Scheme -/

section OperatorQuantisationError

/-- Rounding error of the right-going transfer map $\phi^+(q)$ is bounded by $1/2$:
$|\phi^+(q) - f^+(\delta q) \frac{\Delta t}{\Delta x} \delta^{-1}| \le 1/2$. -/
theorem transferPos_residual_bound (fPos : ℝ → ℝ) (dt dx δ : ℝ) (q : ℤ) :
    |(transferPos fPos dt dx δ q : ℝ) - fPos (δ * (q : ℝ)) * (dt / dx) * δ⁻¹| ≤ 1 / 2 := by
  rw [transferPos_def, abs_sub_comm]
  exact abs_sub_round _

/-- Rounding error of the left-going transfer map $\phi^-(q)$ is bounded by $1/2$:
$|\phi^-(q) - f^-(\delta q) \frac{\Delta t}{\Delta x} \delta^{-1}| \le 1/2$. -/
theorem transferNeg_residual_bound (fNeg : ℝ → ℝ) (dt dx δ : ℝ) (q : ℤ) :
    |(transferNeg fNeg dt dx δ q : ℝ) - fNeg (δ * (q : ℝ)) * (dt / dx) * δ⁻¹| ≤ 1 / 2 := by
  rw [transferNeg_def, abs_sub_comm]
  exact abs_sub_round _

/-- **Proposition 2.1 (Update-level correspondence)**:
For $u_i = \delta q_i$ with $\delta \ne 0$, the reconstructed one-step FQNM increment differs
from the classical split finite-volume increment by at most $2|\delta| = \mathcal{O}(\delta)$. -/
theorem operator_quantisation_error_step {N : ℕ} (fPos fNeg : ℝ → ℝ)
    (dt dx δ : ℝ) (hδ : δ ≠ 0) (q : ZMod N → ℤ) (i : ZMod N) :
    let ϕPos := transferPos fPos dt dx δ
    let ϕNeg := transferNeg fNeg dt dx δ
    let u := reconstruct δ q
    let uNext := reconstruct δ (fqnmStep1D (countFlux ϕPos ϕNeg) q)
    |(uNext i - u i) -
        (-(dt / dx) *
          (classicalSplitFlux fPos fNeg (u i) (u (i + 1)) -
            classicalSplitFlux fPos fNeg (u (i - 1)) (u i)))| ≤ 2 * |δ| := by
  dsimp only
  set ϕPos := transferPos fPos dt dx δ
  set ϕNeg := transferNeg fNeg dt dx δ
  set u := reconstruct δ q
  have hdiff :
      (reconstruct δ (fqnmStep1D (countFlux ϕPos ϕNeg) q) i - u i) -
        (-(dt / dx) *
          (classicalSplitFlux fPos fNeg (u i) (u (i + 1)) -
            classicalSplitFlux fPos fNeg (u (i - 1)) (u i))) =
      (-δ) * ((ϕPos (q i) : ℝ) - fPos (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹) +
      (-δ) * ((ϕNeg (q (i + 1)) : ℝ) - fNeg (δ * (q (i + 1) : ℝ)) * (dt / dx) * δ⁻¹) +
      δ * ((ϕPos (q (i - 1)) : ℝ) - fPos (δ * (q (i - 1) : ℝ)) * (dt / dx) * δ⁻¹) +
      δ * ((ϕNeg (q i) : ℝ) - fNeg (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹) := by
    simp only [u, reconstruct_def, fqnmStep1D_def, countFlux_def, classicalSplitFlux_def,
      Int.cast_sub, Int.cast_add]
    have hmul : ∀ z : ℝ, δ * (z * (dt / dx) * δ⁻¹) = (dt / dx) * z := fun z ↦ by
      calc δ * (z * (dt / dx) * δ⁻¹) = (δ * δ⁻¹) * ((dt / dx) * z) := by ring
        _ = 1 * ((dt / dx) * z) := by rw [mul_inv_cancel₀ hδ]
        _ = (dt / dx) * z := one_mul _
    linear_combination
      -(hmul (fPos (δ * (q i : ℝ)))) - hmul (fNeg (δ * (q (i + 1) : ℝ))) +
      hmul (fPos (δ * (q (i - 1) : ℝ))) + hmul (fNeg (δ * (q i : ℝ)))
  rw [hdiff]
  have e1 := transferPos_residual_bound fPos dt dx δ (q i)
  have e2 := transferNeg_residual_bound fNeg dt dx δ (q (i + 1))
  have e3 := transferPos_residual_bound fPos dt dx δ (q (i - 1))
  have e4 := transferNeg_residual_bound fNeg dt dx δ (q i)
  calc
    |(-δ) * ((ϕPos (q i) : ℝ) - fPos (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹) +
        (-δ) * ((ϕNeg (q (i + 1)) : ℝ) - fNeg (δ * (q (i + 1) : ℝ)) * (dt / dx) * δ⁻¹) +
        δ * ((ϕPos (q (i - 1)) : ℝ) - fPos (δ * (q (i - 1) : ℝ)) * (dt / dx) * δ⁻¹) +
        δ * ((ϕNeg (q i) : ℝ) - fNeg (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹)|
      ≤ |(-δ) * ((ϕPos (q i) : ℝ) - fPos (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹) +
          (-δ) * ((ϕNeg (q (i + 1)) : ℝ) - fNeg (δ * (q (i + 1) : ℝ)) * (dt / dx) * δ⁻¹) +
          δ * ((ϕPos (q (i - 1)) : ℝ) - fPos (δ * (q (i - 1) : ℝ)) * (dt / dx) * δ⁻¹)| +
        |δ * ((ϕNeg (q i) : ℝ) - fNeg (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹)| :=
        abs_add_le _ _
    _ ≤ |(-δ) * ((ϕPos (q i) : ℝ) - fPos (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹) +
          (-δ) * ((ϕNeg (q (i + 1)) : ℝ) - fNeg (δ * (q (i + 1) : ℝ)) * (dt / dx) * δ⁻¹)| +
        |δ * ((ϕPos (q (i - 1)) : ℝ) - fPos (δ * (q (i - 1) : ℝ)) * (dt / dx) * δ⁻¹)| +
        |δ * ((ϕNeg (q i) : ℝ) - fNeg (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹)| := by
        linarith [abs_add_le
          ((-δ) * ((ϕPos (q i) : ℝ) - fPos (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹) +
            (-δ) * ((ϕNeg (q (i + 1)) : ℝ) - fNeg (δ * (q (i + 1) : ℝ)) * (dt / dx) * δ⁻¹))
          (δ * ((ϕPos (q (i - 1)) : ℝ) - fPos (δ * (q (i - 1) : ℝ)) * (dt / dx) * δ⁻¹))]
    _ ≤ |(-δ) * ((ϕPos (q i) : ℝ) - fPos (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹)| +
        |(-δ) * ((ϕNeg (q (i + 1)) : ℝ) - fNeg (δ * (q (i + 1) : ℝ)) * (dt / dx) * δ⁻¹)| +
        |δ * ((ϕPos (q (i - 1)) : ℝ) - fPos (δ * (q (i - 1) : ℝ)) * (dt / dx) * δ⁻¹)| +
        |δ * ((ϕNeg (q i) : ℝ) - fNeg (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹)| := by
        linarith [abs_add_le
          ((-δ) * ((ϕPos (q i) : ℝ) - fPos (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹))
          ((-δ) * ((ϕNeg (q (i + 1)) : ℝ) - fNeg (δ * (q (i + 1) : ℝ)) * (dt / dx) * δ⁻¹))]
    _ = |δ| * |(ϕPos (q i) : ℝ) - fPos (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹| +
        |δ| * |(ϕNeg (q (i + 1)) : ℝ) - fNeg (δ * (q (i + 1) : ℝ)) * (dt / dx) * δ⁻¹| +
        |δ| * |(ϕPos (q (i - 1)) : ℝ) - fPos (δ * (q (i - 1) : ℝ)) * (dt / dx) * δ⁻¹| +
        |δ| * |(ϕNeg (q i) : ℝ) - fNeg (δ * (q i : ℝ)) * (dt / dx) * δ⁻¹| := by
        simp only [abs_mul, abs_neg]
    _ ≤ |δ| * (1 / 2) + |δ| * (1 / 2) + |δ| * (1 / 2) + |δ| * (1 / 2) := by
        have hδ0 : 0 ≤ |δ| := abs_nonneg δ
        nlinarith
    _ = 2 * |δ| := by ring

/-- **Proposition 2.1 (Operator-level correspondence)**:
Dividing the update-level residual by $\Delta t \ne 0$ yields the operator-level residual bound
$|\frac{u_i^{n+1} - u_i^n}{\Delta t} - \mathcal{O}_h[u]_i| \le 2|\delta|/|\Delta t|$. -/
theorem operator_quantisation_error_rate {N : ℕ} (fPos fNeg : ℝ → ℝ)
    (dt dx δ : ℝ) (hdt : dt ≠ 0) (hδ : δ ≠ 0) (q : ZMod N → ℤ) (i : ZMod N) :
    let ϕPos := transferPos fPos dt dx δ
    let ϕNeg := transferNeg fNeg dt dx δ
    let u := reconstruct δ q
    let uNext := reconstruct δ (fqnmStep1D (countFlux ϕPos ϕNeg) q)
    |(uNext i - u i) / dt - classicalSplitOp1D fPos fNeg dx u i| ≤ 2 * |δ| / |dt| := by
  dsimp only
  have hstep := operator_quantisation_error_step fPos fNeg dt dx δ hδ q i
  set u := reconstruct δ q
  set uNext := reconstruct δ (fqnmStep1D (countFlux (transferPos fPos dt dx δ)
    (transferNeg fNeg dt dx δ)) q)
  have hrew :
      (uNext i - u i) / dt - classicalSplitOp1D fPos fNeg dx u i =
      ((uNext i - u i) -
        (-(dt / dx) *
          (classicalSplitFlux fPos fNeg (u i) (u (i + 1)) -
            classicalSplitFlux fPos fNeg (u (i - 1)) (u i)))) / dt := by
    rw [classicalSplitOp1D_def]
    field_simp [hdt]
  rw [hrew, abs_div]
  exact div_le_div_of_nonneg_right hstep (abs_nonneg dt)

/-- **Proposition 2.1 (Fixed CFL scaling)**:
Under $\Delta t = \lambda \Delta x$ with $\lambda > 0$, $\delta > 0$, $\Delta x > 0$, the
operator-level residual is bounded by $(2/\lambda)(\delta/\Delta x) = \mathcal{O}(\delta/\Delta x)$.
-/
theorem operator_quantisation_error_cfl {N : ℕ} (fPos fNeg : ℝ → ℝ)
    (lam dx δ : ℝ) (hlam : 0 < lam) (hdx : 0 < dx) (hδ : 0 < δ)
    (q : ZMod N → ℤ) (i : ZMod N) :
    let dt := lam * dx
    let ϕPos := transferPos fPos dt dx δ
    let ϕNeg := transferNeg fNeg dt dx δ
    let u := reconstruct δ q
    let uNext := reconstruct δ (fqnmStep1D (countFlux ϕPos ϕNeg) q)
    |(uNext i - u i) / dt - classicalSplitOp1D fPos fNeg dx u i| ≤ (2 / lam) * (δ / dx) := by
  dsimp only
  have hdt : lam * dx ≠ 0 := mul_ne_zero hlam.ne' hdx.ne'
  have hrate := operator_quantisation_error_rate fPos fNeg (lam * dx) dx δ hdt hδ.ne' q i
  rw [abs_of_pos hδ, abs_of_pos (mul_pos hlam hdx)] at hrate
  calc
    |(reconstruct δ (fqnmStep1D (countFlux (transferPos fPos (lam * dx) dx δ)
          (transferNeg fNeg (lam * dx) dx δ)) q) i - reconstruct δ q i) / (lam * dx) -
        classicalSplitOp1D fPos fNeg dx (reconstruct δ q) i|
      ≤ 2 * δ / (lam * dx) := hrate
    _ = (2 / lam) * (δ / dx) := by ring

end OperatorQuantisationError

/-! ### 2. Theorem 2.3: Consistency as $\delta / \Delta x \to 0$ -/

section Consistency

/-- **Theorem 2.3 (Consistency of the reconstructed FQNM update)**:
Along any sequence/filter of positive resolutions $\delta_k > 0$ and grid spacings
$\Delta x_k > 0$ with fixed CFL ratio $\Delta t_k = \lambda \Delta x_k$ ($\lambda > 0$) and
$\delta_k/\Delta x_k \to 0$, the operator-level residual at every cell $i$ converges to $0$. -/
theorem fqnm_consistency_tendsto_zero {ι : Type*} {l : Filter ι} {N : ℕ}
    (fPos fNeg : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {dx δ : ι → ℝ} (hdx : ∀ k, 0 < dx k) (hδ : ∀ k, 0 < δ k)
    (hlim : Tendsto (fun k ↦ δ k / dx k) l (𝓝 0))
    (q : ι → ZMod N → ℤ) (i : ZMod N) :
    Tendsto
      (fun k ↦
        let dt := lam * dx k
        let ϕPos := transferPos fPos dt (dx k) (δ k)
        let ϕNeg := transferNeg fNeg dt (dx k) (δ k)
        let u := reconstruct (δ k) (q k)
        let uNext := reconstruct (δ k) (fqnmStep1D (countFlux ϕPos ϕNeg) (q k))
        |(uNext i - u i) / dt - classicalSplitOp1D fPos fNeg (dx k) u i|)
      l (𝓝 0) := by
  have hupper : Tendsto (fun k ↦ (2 / lam) * (δ k / dx k)) l (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ abs_nonneg _)
    (fun k ↦ operator_quantisation_error_cfl fPos fNeg lam (dx k) (δ k) hlam
      (hdx k) (hδ k) (q k) i)

end Consistency

/-! ### 3. Theorem 2.5: Transfer-Operator Equivalence under Quantisation -/

section TransferOperatorEquivalence

/-- Quantised interface transfer rule induced by a general two-point classical numerical flux
$\mathcal{F}(u_L, u_R)$:
$\Phi(q_L, q_R) = \mathrm{round}(\mathcal{F}(\delta q_L, \delta q_R)
\frac{\Delta t}{\Delta x} \delta^{-1})$. -/
noncomputable def quantisedFluxFromClassical (F : ℝ → ℝ → ℝ) (dt dx δ : ℝ)
    (qL qR : ℤ) : ℤ :=
  round (F (δ * (qL : ℝ)) (δ * (qR : ℝ)) * (dt / dx) * δ⁻¹)

theorem quantisedFluxFromClassical_def (F : ℝ → ℝ → ℝ) (dt dx δ : ℝ) (qL qR : ℤ) :
    quantisedFluxFromClassical F dt dx δ qL qR =
      round (F (δ * (qL : ℝ)) (δ * (qR : ℝ)) * (dt / dx) * δ⁻¹) := rfl

/-- **Theorem 2.5 (Transfer-operator equivalence under quantisation)**:
If two quantised interface transfer rules $\Phi^{(1)}, \Phi^{(2)}$ agree on every adjacent
interface pair $(q_i^m, q_{i+1}^m)$ visited during steps $0 \le m < n$, then starting from the
same initial state $q^0$, their induced FQNM trajectories coincide for all timesteps $m \le n$. -/
theorem transfer_operator_equivalence {N : ℕ} (Φ₁ Φ₂ : ℤ → ℤ → ℤ)
    (q₀ : ZMod N → ℤ) (n : ℕ)
    (hvisit : ∀ m < n, ∀ i : ZMod N,
      Φ₁ (fqnmTraj1D Φ₁ q₀ m i) (fqnmTraj1D Φ₁ q₀ m (i + 1)) =
      Φ₂ (fqnmTraj1D Φ₁ q₀ m i) (fqnmTraj1D Φ₁ q₀ m (i + 1))) :
    ∀ m ≤ n, fqnmTraj1D Φ₁ q₀ m = fqnmTraj1D Φ₂ q₀ m := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    have hprev := ih (Nat.le_of_lt hm_lt)
    ext i
    rw [fqnmTraj1D_succ, fqnmTraj1D_succ, ← hprev, fqnmStep1D_def, fqnmStep1D_def]
    have hR := hvisit m hm_lt i
    have hL := hvisit m hm_lt (i - 1)
    rw [sub_add_cancel] at hL
    rw [hR, hL]

/-- Reconstructed observables $\mathcal{R}_\delta q^m$ also coincide for all $m \le n$ whenever
two classical numerical fluxes induce the same quantised interface transfer map on visited states.
-/
theorem transfer_operator_equivalence_reconstructed {N : ℕ}
    (F₁ F₂ : ℝ → ℝ → ℝ) (dt dx δ : ℝ) (q₀ : ZMod N → ℤ) (n : ℕ)
    (hvisit : ∀ m < n, ∀ i : ZMod N,
      let Φ₁ := quantisedFluxFromClassical F₁ dt dx δ
      let Φ₂ := quantisedFluxFromClassical F₂ dt dx δ
      Φ₁ (fqnmTraj1D Φ₁ q₀ m i) (fqnmTraj1D Φ₁ q₀ m (i + 1)) =
      Φ₂ (fqnmTraj1D Φ₁ q₀ m i) (fqnmTraj1D Φ₁ q₀ m (i + 1))) :
    ∀ m ≤ n,
      reconstruct δ (fqnmTraj1D (quantisedFluxFromClassical F₁ dt dx δ) q₀ m) =
      reconstruct δ (fqnmTraj1D (quantisedFluxFromClassical F₂ dt dx δ) q₀ m) := by
  intro m hm
  rw [transfer_operator_equivalence _ _ q₀ n hvisit m hm]

/-- **Remark 2.6 witness (Collapse of distinct classical fluxes under quantisation)**:
For the linear advection flux $f(u) = \frac{3}{4} u$ with wave-speed bound $\alpha = 1 \ge |f'|$,
the exact Godunov upwind flux $F_{\mathrm{God}}(u_L, u_R) = f(u_L) = \frac{3}{4} u_L$ and the
canonical Lax–Friedrichs flux
$F_{\mathrm{LF}}(u_L, u_R) = \frac{1}{2}(f(u_L) + f(u_R)) + \frac{\alpha}{2}(u_L - u_R)
= \frac{7}{8} u_L - \frac{1}{8} u_R$
are both consistent with $f$ ($F_{\mathrm{God}}(u, u) = F_{\mathrm{LF}}(u, u) = f(u)$), differ
continuously ($F_{\mathrm{God}}(1, 0) = \frac{3}{4} \ne \frac{7}{8} = F_{\mathrm{LF}}(1, 0)$),
yet induce identical non-trivial quantised transfer rules on $\{0, 1\} \times \{0, 1\}$ at
$\Delta t = \Delta x = \delta = 1$ (taking values $0$ on $\{(0,0), (0,1)\}$ and $1$ on
$\{(1,0), (1,1)\}$). -/
theorem godunov_laxFriedrichs_collapse_witness :
    let f : ℝ → ℝ := fun u ↦ (3 / 4 : ℝ) * u
    let FGod : ℝ → ℝ → ℝ := fun uL _ ↦ f uL
    let FLF : ℝ → ℝ → ℝ :=
      classicalSplitFlux (laxFriedrichsPosFlux f 1) (laxFriedrichsNegFlux f 1)
    (∀ u : ℝ, FGod u u = f u ∧ FLF u u = f u) ∧
      FGod 1 0 ≠ FLF 1 0 ∧
      quantisedFluxFromClassical FGod 1 1 1 0 0 = 0 ∧
      quantisedFluxFromClassical FGod 1 1 1 1 0 = 1 ∧
      ∀ qL ∈ ({0, 1} : Finset ℤ), ∀ qR ∈ ({0, 1} : Finset ℤ),
        quantisedFluxFromClassical FGod 1 1 1 qL qR =
        quantisedFluxFromClassical FLF 1 1 1 qL qR := by
  dsimp only
  refine ⟨fun u ↦ ⟨rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [classicalSplitFlux_def, laxFriedrichsPosFlux_def, laxFriedrichsNegFlux_def]
    ring
  · simp only [classicalSplitFlux_def, laxFriedrichsPosFlux_def, laxFriedrichsNegFlux_def]
    norm_num
  · simp only [quantisedFluxFromClassical_def]; norm_num
  · simp only [quantisedFluxFromClassical_def, round_eq_iff]; norm_num
  · intro qL hqL qR hqR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqL hqR
    rcases hqL with rfl | rfl <;> rcases hqR with rfl | rfl
    · simp only [quantisedFluxFromClassical_def, classicalSplitFlux_def,
        laxFriedrichsPosFlux_def, laxFriedrichsNegFlux_def]
      norm_num
    · simp only [quantisedFluxFromClassical_def, classicalSplitFlux_def,
        laxFriedrichsPosFlux_def, laxFriedrichsNegFlux_def]
      exact Eq.trans (by rw [round_eq_iff]; norm_num : _ = (0 : ℤ))
        (by symm; rw [round_eq_iff]; norm_num)
    · simp only [quantisedFluxFromClassical_def, classicalSplitFlux_def,
        laxFriedrichsPosFlux_def, laxFriedrichsNegFlux_def]
      exact Eq.trans (by rw [round_eq_iff]; norm_num : _ = (1 : ℤ))
        (by symm; rw [round_eq_iff]; norm_num)
    · simp only [quantisedFluxFromClassical_def, classicalSplitFlux_def,
        laxFriedrichsPosFlux_def, laxFriedrichsNegFlux_def]
      exact Eq.trans (by rw [round_eq_iff]; norm_num : _ = (1 : ℤ))
        (by symm; rw [round_eq_iff]; norm_num)

end TransferOperatorEquivalence

end Papers.arxiv_2604_06947
