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

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.ModalBasis
public import Papers.arxiv_2609_32206.Limiter.MeanPositivity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zhang–Shu Positivity Limiter and Positive Kinetic Energy

Formalizes Sections 3.4.3–3.4.4 (`main.tex` lines 1392–1461) of
Gambo and Rossmanith, *Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for
multi-species Vlasov–Ampère models of plasma* (`arXiv:2609.32206v1`).

## Main declarations

* **Zhang–Shu damped DG coefficients and fundamental properties (`\eqref{eqn:damped_pdf}`)**:
  `zhangShuDampedCoeff`, `zhangShuDampedCoeff_def`, `zhangShuDampedCoeff_apply`,
  `zhangShuDampedCoeff_zeroIdx`, `zhangShuDampedCoeff_zero_param`, `zhangShuDampedCoeff_one_param`,
  `dgCellEval_zhangShuDampedCoeff`, `dgCellEval_zhangShuDampedCoeff_eq_entropyScalingPath`,
  `dgCellEval_zhangShuDampedCoeff_convex`, `exists_zhangShu_param_positivity`,
  `dgCellEval_zhangShuDampedCoeff_ge_of_le`.
* **Damping parameter `zhangShuParam`, closed form at `ε = 0`, and `ε > 0` counterexample**:
  `zhangShuParam`, `zhangShuParam_def`, `zhangShuParam_mem_Icc`, `le_dgCellEval_zhangShuParam`,
  `zhangShuParam_eq_one_of_forall_le`, `le_zhangShuParam_of_forall_le`,
  `zhangShuParam_zero_eq_ite`, `zhangShuParam_zero_eq_min`,
  `zhangShu_paper_theta_pos_eps_counterexample`.
* **Coupling with Problem $\mathcal{A}$ and $\mathcal{B}$ positivity quadrature**:
  `posPointsA`, `posPointsA_def`, `posPointsA_apply`, `card_posPointsA_idx`, `posPointsA_mem_Icc`,
  `posPointsB`, `posPointsB_def`, `posPointsB_apply`, `card_posPointsB_idx`, `posPointsB_mem_Icc`,
  `zhangShuLimitX`, `zhangShuLimitX_def`, `zhangShuLimitX_apply`,
  `zhangShuLimitV`, `zhangShuLimitV_def`, `zhangShuLimitV_apply`,
  `sldgUpdateX_zhangShu_totalMass_conserved`, `sldgUpdateVPeriodic_zhangShu_totalMass_conserved`,
  `sldgUpdateX_zhangShu_positivity_mean`, `sldgUpdateVPeriodic_zhangShu_positivity_mean`,
  `sldgUpdateV_zhangShu_positivity_mean_of_interior`.
* **Section 3.4.4 kinetic-energy positivity and exact moment quadrature**:
  `posPointsEnergy`, `posPointsEnergy_def`, `posPointsEnergy_apply`, `card_posPointsEnergy_idx`,
  `posPointsEnergy_mem_Icc`, `dgMomentRho_eq_quad`, `dgMomentRhoU_eq_quad`,
  `dgMomentEnergy_eq_quad`, `dgMomentEnergy_deg0_eq`, `dgMomentEnergy_deg0_sub_quad`,
  `dgMomentEnergy_deg0_ne_quad`, `zhangShuLimitEnergy`, `zhangShuLimitEnergy_def`,
  `zhangShuLimitEnergy_apply`, `dgMomentRho_zhangShuLimitEnergy_eq`,
  `dgMomentEnergy_nonneg_of_posPointsEnergy`, `dgMomentEnergy_zhangShu_nonneg`.
* **Active cubic (`Mdeg = 3`) kinetic-energy limiting witness**:
  `exists_zhangShu_energy_witness`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`), Section 3.4.3
  (`lines 1392–1448`):
  - Damped DG expansion `\eqref{eqn:damped_pdf}` and Facts 1–3: `zhangShuDampedCoeff`,
    `dgCellEval_zhangShuDampedCoeff`, `exists_zhangShu_param_positivity`,
    `dgCellEval_zhangShuDampedCoeff_ge_of_le`, `zhangShuDampedCoeff_zeroIdx`.
  - Optimal parameter `\eqref{eqn:theta_val}` (via `pointwisePositivityParam`): `zhangShuParam`,
    `zhangShuParam_mem_Icc`, `le_dgCellEval_zhangShuParam`, `le_zhangShuParam_of_forall_le`,
    `zhangShuParam_zero_eq_min`.
  - Problem $\mathcal{A}$ and $\mathcal{B}$ positivity point families and limited updates:
    `posPointsA`, `posPointsB`, `zhangShuLimitX`, `zhangShuLimitV`,
    `sldgUpdateX_zhangShu_totalMass_conserved`, `sldgUpdateVPeriodic_zhangShu_totalMass_conserved`,
    `sldgUpdateX_zhangShu_positivity_mean`, `sldgUpdateVPeriodic_zhangShu_positivity_mean`,
    `sldgUpdateV_zhangShu_positivity_mean_of_interior`.
* `main.tex` (`arXiv:2609.32206v1`), Section 3.4.4
  (`lines 1449–1461`):
  - Tensor-product Gauss–Legendre points `\chi_{M_{\mathrm{pos}}}` and moment quadrature
    `\eqref{eqn:dg-moments-expansion-integrals}`: `posPointsEnergy`, `dgMomentRho_eq_quad`,
    `dgMomentRhoU_eq_quad`, `dgMomentEnergy_eq_quad`, `dgMomentEnergy_deg0_eq`,
    `dgMomentEnergy_deg0_ne_quad`, `zhangShuLimitEnergy`, `dgMomentRho_zhangShuLimitEnergy_eq`,
    `dgMomentEnergy_nonneg_of_posPointsEnergy`, `dgMomentEnergy_zhangShu_nonneg`,
    `exists_zhangShu_energy_witness`.

## Formalization Notes

* In `main.tex` (`arXiv:2609.32206v1`, line 1430), `\eqref{eqn:theta_val}` defines
  `\theta = \min\{1, Q_{(i,j,s,1)} / (Q_{(i,j,s,1)} - F^{\min})\}` with numerator `Q_{(i,j,s,1)}`
  rather than `Q_{(i,j,s,1)} - \varepsilon`. While exact at `\varepsilon = 0`, when
  `0 \le F^{\min} < \varepsilon \le Q_{(i,j,s,1)}` the ratio `Q_0 / (Q_0 - F^{\min})` exceeds `1`
  so `\eqref{eqn:theta_val}` returns `\theta = 1` and fails to enforce `F \ge \varepsilon`.
  `zhangShu_paper_theta_pos_eps_counterexample` constructs an `Mdeg = 3` witness on
  `twoSpeciesWitnessMesh` with `\varepsilon = 1`.
* In `main.tex` (`arXiv:2609.32206v1`, lines 1417–1418 and 1437–1438), the Problem $\mathcal{A}$
  and $\mathcal{B}$ positivity sets repeat the Lemma 3/4 sign error, and Problem $\mathcal{B}$
  misprints `\nu_{(i,s,k)}` as `\mu_{(i,s,k)}` in the second branch
  `(\xi_k, \mu_{(i,s,k)} + \alpha_\ell(1 - \nu_{(i,s,k)}))`.
* In `main.tex` (`arXiv:2609.32206v1`, lines 1451–1461), the claim that the kinetic-energy
  integrals `\eqref{eqn:dg-moments-expansion-integrals}` are integrated exactly by the
  `(Mdeg + 1)^2`-point Gauss–Legendre rule requires `1 \le Mdeg` (`Mdeg + 2 \le 2 Mdeg + 1`);
  for piecewise constants (`Mdeg = 0`), `dgMomentEnergy_deg0_ne_quad` shows the 1-point rule
  differs from the exact kinetic energy by `(\Delta v^{(s)})^3 / 24 \sum_j Q_{(i,j,s,0)}`, though
  nonnegativity `dgMomentEnergy_nonneg_of_posPointsEnergy` still holds unconditionally.
-/

@[expose] public section

open Finset MeasureTheory Polynomial
open scoped BigOperators

namespace Papers.arxiv_2609_32206

open NumericalAnalysis.DiscontinuousGalerkin

/-! ### 1. Zhang–Shu Damped DG Coefficients (`\eqref{eqn:damped_pdf}`) -/

section ZhangShuDamping

/-- Damped DG modal coefficients `Q^θ` preserving the cell average `p = (0, 0)` and scaling all
higher-order modes (`p ≠ (0, 0)`) by `θ`. -/
def zhangShuDampedCoeff {Mdeg : ℕ} (θ : ℝ) (Q : MultiIdx2D Mdeg → ℝ) :
    MultiIdx2D Mdeg → ℝ :=
  fun p ↦ if p.1 = (0, 0) then Q p else θ * Q p

/-- Definitional equation for `zhangShuDampedCoeff`. -/
theorem zhangShuDampedCoeff_def {Mdeg : ℕ} (θ : ℝ) (Q : MultiIdx2D Mdeg → ℝ) :
    zhangShuDampedCoeff θ Q = fun p ↦ if p.1 = (0, 0) then Q p else θ * Q p := rfl

/-- Evaluation formula for `zhangShuDampedCoeff`. -/
@[simp, grind =]
theorem zhangShuDampedCoeff_apply {Mdeg : ℕ} (θ : ℝ) (Q : MultiIdx2D Mdeg → ℝ)
    (p : MultiIdx2D Mdeg) :
    zhangShuDampedCoeff θ Q p = if p.1 = (0, 0) then Q p else θ * Q p := rfl

/-- Zhang–Shu damping preserves the cell-average coefficient `p = (0, 0)` identically for every
damping parameter `θ`. -/
@[simp, grind =]
theorem zhangShuDampedCoeff_zeroIdx {Mdeg : ℕ} (θ : ℝ) (Q : MultiIdx2D Mdeg → ℝ) :
    zhangShuDampedCoeff θ Q ⟨(0, 0), Nat.zero_le Mdeg⟩ = Q ⟨(0, 0), Nat.zero_le Mdeg⟩ := rfl

/-- At `θ = 0`, `zhangShuDampedCoeff 0 Q` zeroes all non-constant modal coefficients. -/
@[simp, grind =]
theorem zhangShuDampedCoeff_zero_param {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) :
    zhangShuDampedCoeff 0 Q = fun p ↦ if p.1 = (0, 0) then Q p else 0 := by
  ext p; simp

/-- At `θ = 1`, `zhangShuDampedCoeff 1 Q` leaves the modal coefficients `Q` unchanged. -/
@[simp, grind =]
theorem zhangShuDampedCoeff_one_param {Mdeg : ℕ} (Q : MultiIdx2D Mdeg → ℝ) :
    zhangShuDampedCoeff 1 Q = Q := by
  ext p; simp

/-- Evaluating the damped DG polynomial equals `Q_{(0,0)} + θ * (F(ξ, η) - Q_{(0,0)})`. -/
theorem dgCellEval_zhangShuDampedCoeff {Mdeg : ℕ} (θ : ℝ) (Q : MultiIdx2D Mdeg → ℝ)
    (ξ η : ℝ) :
    dgCellEval (zhangShuDampedCoeff θ Q) ξ η =
      Q ⟨(0, 0), Nat.zero_le Mdeg⟩ +
        θ * (dgCellEval Q ξ η - Q ⟨(0, 0), Nat.zero_le Mdeg⟩) := by
  let p0 : MultiIdx2D Mdeg := ⟨(0, 0), Nat.zero_le Mdeg⟩
  have hp0_mem : p0 ∈ (Finset.univ : Finset (MultiIdx2D Mdeg)) := Finset.mem_univ p0
  have h1 : dgCellEval (zhangShuDampedCoeff θ Q) ξ η =
      Q p0 + ∑ p ∈ Finset.univ.erase p0, θ * (Q p * phi2D p.1 ξ η) := by
    rw [dgCellEval_def, ← Finset.add_sum_erase Finset.univ _ hp0_mem]
    congr 1
    · simp [p0]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p.1 ≠ (0, 0) := fun h ↦ (Finset.ne_of_mem_erase hp) (MultiIdx2D.ext h)
      simp only [zhangShuDampedCoeff_apply, hne, ↓reduceIte]; ring
  have h2 : dgCellEval Q ξ η = Q p0 + ∑ p ∈ Finset.univ.erase p0, Q p * phi2D p.1 ξ η := by
    rw [dgCellEval_def, ← Finset.add_sum_erase Finset.univ _ hp0_mem]
    simp [p0]
  rw [h1, h2, ← Finset.mul_sum]
  ring

/-- Bridge identifying damped DG evaluation with `entropyScalingPath` centered at the cell
average `Q ⟨(0, 0), _⟩`. -/
theorem dgCellEval_zhangShuDampedCoeff_eq_entropyScalingPath {Mdeg : ℕ} (θ : ℝ)
    (Q : MultiIdx2D Mdeg → ℝ) (ξ η : ℝ) :
    dgCellEval (zhangShuDampedCoeff θ Q) ξ η =
      entropyScalingPath (Q ⟨(0, 0), Nat.zero_le Mdeg⟩)
        (fun z : ℝ × ℝ ↦ dgCellEval Q z.1 z.2) θ (ξ, η) := by
  rw [dgCellEval_zhangShuDampedCoeff, entropyScalingPath_apply, smul_eq_mul]

/-- Convex-combination form `(1 - θ) * Q_{(0,0)} + θ * F(ξ, η)` of the damped DG distribution. -/
theorem dgCellEval_zhangShuDampedCoeff_convex {Mdeg : ℕ} (θ : ℝ) (Q : MultiIdx2D Mdeg → ℝ)
    (ξ η : ℝ) :
    dgCellEval (zhangShuDampedCoeff θ Q) ξ η =
      (1 - θ) * Q ⟨(0, 0), Nat.zero_le Mdeg⟩ + θ * dgCellEval Q ξ η := by
  rw [dgCellEval_zhangShuDampedCoeff]; ring

/-- Existence of a positivity-preserving damping parameter: whenever the cell average satisfies
`ε ≤ Q_{(0,0)}`, there exists `θ ∈ [0, 1]` (specifically `θ = 0`) making the damped DG expansion
`≥ ε` at every point in `pts`. -/
theorem exists_zhangShu_param_positivity {P : Type*} {Mdeg : ℕ} (pts : P → ℝ × ℝ)
    {ε : ℝ} {Q : MultiIdx2D Mdeg → ℝ} (hε : ε ≤ Q ⟨(0, 0), Nat.zero_le Mdeg⟩) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, ∀ p : P,
      ε ≤ dgCellEval (zhangShuDampedCoeff θ Q) (pts p).1 (pts p).2 :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, fun p ↦ by
    rw [dgCellEval_zhangShuDampedCoeff]; simpa using hε⟩

/-- Downward monotonicity of positivity under damping: if the cell average satisfies
`ε ≤ Q_{(0,0)}` and the damped expansion is `≥ ε` at `θStar`, then it remains `≥ ε` for all
`0 ≤ θ ≤ θStar`. -/
theorem dgCellEval_zhangShuDampedCoeff_ge_of_le {Mdeg : ℕ} {θ θStar ε : ℝ}
    {Q : MultiIdx2D Mdeg → ℝ} {ξ η : ℝ}
    (hε : ε ≤ Q ⟨(0, 0), Nat.zero_le Mdeg⟩) (hθ0 : 0 ≤ θ) (hθ : θ ≤ θStar)
    (hStar : ε ≤ dgCellEval (zhangShuDampedCoeff θStar Q) ξ η) :
    ε ≤ dgCellEval (zhangShuDampedCoeff θ Q) ξ η := by
  rw [dgCellEval_zhangShuDampedCoeff] at hStar ⊢
  by_cases hFQ : Q ⟨(0, 0), Nat.zero_le Mdeg⟩ ≤ dgCellEval Q ξ η
  · nlinarith
  · push Not at hFQ
    have hmul : θStar * (dgCellEval Q ξ η - Q ⟨(0, 0), Nat.zero_le Mdeg⟩) ≤
        θ * (dgCellEval Q ξ η - Q ⟨(0, 0), Nat.zero_le Mdeg⟩) :=
      mul_le_mul_of_nonpos_right hθ (by linarith)
    linarith

end ZhangShuDamping

/-! ### 2. Optimal Zhang–Shu Parameter and `ε > 0` Counterexample -/

section ZhangShuParam

/-- Optimal Zhang–Shu damping parameter `θ` over an arbitrary point family `pts : P → ℝ × ℝ`,
instantiated via `pointwisePositivityParam` for the concave linear functional `id`. -/
noncomputable def zhangShuParam {P : Type*} {Mdeg : ℕ} (pts : P → ℝ × ℝ) (ε : ℝ)
    (Q : MultiIdx2D Mdeg → ℝ) : ℝ :=
  pointwisePositivityParam (fun x : ℝ ↦ x) (Q ⟨(0, 0), Nat.zero_le Mdeg⟩) ε pts
    (fun z ↦ dgCellEval Q z.1 z.2)

/-- Definitional equation for `zhangShuParam`. -/
theorem zhangShuParam_def {P : Type*} {Mdeg : ℕ} (pts : P → ℝ × ℝ) (ε : ℝ)
    (Q : MultiIdx2D Mdeg → ℝ) :
    zhangShuParam pts ε Q =
      pointwisePositivityParam (fun x : ℝ ↦ x) (Q ⟨(0, 0), Nat.zero_le Mdeg⟩) ε pts
        (fun z ↦ dgCellEval Q z.1 z.2) := rfl

private lemma concaveOn_id_univ : ConcaveOn ℝ (Set.univ : Set ℝ) (fun x : ℝ ↦ x) :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul, le_refl]⟩

/-- When `ε ≤ Q_{(0,0)}`, `zhangShuParam pts ε Q` lies in `[0, 1]`. -/
theorem zhangShuParam_mem_Icc {P : Type*} {Mdeg : ℕ} (pts : P → ℝ × ℝ)
    {ε : ℝ} {Q : MultiIdx2D Mdeg → ℝ} (hε : ε ≤ Q ⟨(0, 0), Nat.zero_le Mdeg⟩) :
    zhangShuParam pts ε Q ∈ Set.Icc (0 : ℝ) 1 :=
  pointwisePositivityParam_mem_Icc (g := fun x : ℝ ↦ x) hε pts (fun z ↦ dgCellEval Q z.1 z.2)

/-- When `ε ≤ Q_{(0,0)}`, damping by `zhangShuParam pts ε Q` guarantees `ε ≤ F^θ(pts q)` for
every point `q : P`. -/
theorem le_dgCellEval_zhangShuParam {P : Type*} {Mdeg : ℕ} (pts : P → ℝ × ℝ)
    {ε : ℝ} {Q : MultiIdx2D Mdeg → ℝ} (hε : ε ≤ Q ⟨(0, 0), Nat.zero_le Mdeg⟩) (q : P) :
    ε ≤ dgCellEval (zhangShuDampedCoeff (zhangShuParam pts ε Q) Q) (pts q).1 (pts q).2 := by
  rw [dgCellEval_zhangShuDampedCoeff_eq_entropyScalingPath, zhangShuParam_def]
  exact le_pointwisePositivity_entropyScalingPath concaveOn_id_univ (Set.mem_univ _)
    (fun _ ↦ Set.mem_univ _) hε q

/-- Non-activation consistency: if `ε ≤ dgCellEval Q (pts q).1 (pts q).2` already holds for all
`q : P`, then `zhangShuParam pts ε Q = 1`. -/
theorem zhangShuParam_eq_one_of_forall_le {P : Type*} {Mdeg : ℕ} (pts : P → ℝ × ℝ)
    {ε : ℝ} {Q : MultiIdx2D Mdeg → ℝ} (h : ∀ q : P, ε ≤ dgCellEval Q (pts q).1 (pts q).2) :
    zhangShuParam pts ε Q = 1 :=
  pointwisePositivityParam_eq_one_of_forall_le h

/-- **Maximality of `zhangShuParam`**: any parameter `θ ∈ [0, 1]` ensuring `ε ≤ F^θ(pts q)` for
all `q : P` satisfies `θ ≤ zhangShuParam pts ε Q`. -/
theorem le_zhangShuParam_of_forall_le {P : Type*} {Mdeg : ℕ} (pts : P → ℝ × ℝ)
    {θ ε : ℝ} {Q : MultiIdx2D Mdeg → ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hε : ε ≤ Q ⟨(0, 0), Nat.zero_le Mdeg⟩)
    (hpts : ∀ q : P, ε ≤ dgCellEval (zhangShuDampedCoeff θ Q) (pts q).1 (pts q).2) :
    θ ≤ zhangShuParam pts ε Q := by
  rw [zhangShuParam_def]
  by_cases hP : Nonempty P
  · have : Nonempty P := hP
    rw [pointwisePositivityParam_eq_iInf]
    refine le_ciInf fun q ↦ ?_
    rw [singlePositivityParam_def]
    split_ifs with hq
    · exact hθ.2
    · push Not at hq
      have hden : 0 < Q ⟨(0, 0), Nat.zero_le Mdeg⟩ - dgCellEval Q (pts q).1 (pts q).2 := by
        linarith
      refine (le_div_iff₀ hden).mpr ?_
      have hq' := hpts q
      rw [dgCellEval_zhangShuDampedCoeff] at hq'
      linarith
  · have : IsEmpty P := not_nonempty_iff.mp hP
    rw [pointwisePositivityParam_of_isEmpty]
    exact hθ.2

/-- Piecewise closed form for `zhangShuParam` at `ε = 0` without assuming `Fmin < Q_{(0,0)}`:
equals `1` if `0 ≤ Fmin`, and `Q_{(0,0)} / (Q_{(0,0)} - Fmin)` if `Fmin < 0`. -/
theorem zhangShuParam_zero_eq_ite {P : Type*} [Fintype P] [Nonempty P] {Mdeg : ℕ}
    (pts : P → ℝ × ℝ) {Q : MultiIdx2D Mdeg → ℝ}
    (hQ0 : 0 ≤ Q ⟨(0, 0), Nat.zero_le Mdeg⟩) :
    let Fmin := Finset.univ.inf' Finset.univ_nonempty (fun q ↦ dgCellEval Q (pts q).1 (pts q).2)
    zhangShuParam pts 0 Q =
      if 0 ≤ Fmin then 1
      else Q ⟨(0, 0), Nat.zero_le Mdeg⟩ / (Q ⟨(0, 0), Nat.zero_le Mdeg⟩ - Fmin) := by
  intro Fmin
  set Q0 : ℝ := Q ⟨(0, 0), Nat.zero_le Mdeg⟩
  by_cases hF : 0 ≤ Fmin
  · simp only [hF, ↓reduceIte]
    exact zhangShuParam_eq_one_of_forall_le pts fun q ↦
      hF.trans (Finset.inf'_le (f := fun r ↦ dgCellEval Q (pts r).1 (pts r).2) (Finset.mem_univ q))
  · simp only [hF, ↓reduceIte]
    push Not at hF
    obtain ⟨qmin, _, hqmin⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun q ↦ dgCellEval Q (pts q).1 (pts q).2)
    have hqmin' : dgCellEval Q (pts qmin).1 (pts qmin).2 = Fmin := hqmin.symm
    rw [zhangShuParam_def, pointwisePositivityParam_eq_iInf]
    refine le_antisymm ?_ (le_ciInf fun q ↦ ?_)
    · have hle : ⨅ q : P, singlePositivityParam (fun x : ℝ ↦ x) Q0 0
            (dgCellEval Q (pts q).1 (pts q).2) ≤
          singlePositivityParam (fun x : ℝ ↦ x) Q0 0 (dgCellEval Q (pts qmin).1 (pts qmin).2) :=
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun r ↦ by
          rw [singlePositivityParam_def]; split_ifs with hr
          · exact zero_le_one
          · push Not at hr
            exact div_nonneg (sub_nonneg.mpr hQ0) (by linarith)⟩ qmin
      refine hle.trans_eq ?_
      rw [singlePositivityParam_def, hqmin', sub_zero, ite_eq_right_iff]
      intro hF_ge; exact absurd hF_ge (not_le.mpr hF)
    · rw [singlePositivityParam_def]; split_ifs with hq
      · have hden : 0 < Q0 - Fmin := by linarith
        exact (div_le_one hden).mpr (by linarith)
      · push Not at hq
        have hF_le : Fmin ≤ dgCellEval Q (pts q).1 (pts q).2 :=
          Finset.inf'_le (f := fun r ↦ dgCellEval Q (pts r).1 (pts r).2) (Finset.mem_univ q)
        have hden : 0 < Q0 - dgCellEval Q (pts q).1 (pts q).2 := by linarith
        change Q0 / (Q0 - Fmin) ≤ (Q0 - 0) / (Q0 - dgCellEval Q (pts q).1 (pts q).2)
        rw [sub_zero]
        exact div_le_div_of_nonneg_left hQ0 hden (by linarith)

/-- Closed form at `ε = 0`: when `0 ≤ Q_{(0,0)}` and `Fmin < Q_{(0,0)}`,
`zhangShuParam pts 0 Q = min 1 (Q_{(0,0)} / (Q_{(0,0)} - Fmin))`. -/
theorem zhangShuParam_zero_eq_min {P : Type*} [Fintype P] [Nonempty P] {Mdeg : ℕ}
    (pts : P → ℝ × ℝ) {Q : MultiIdx2D Mdeg → ℝ}
    (hQ0 : 0 ≤ Q ⟨(0, 0), Nat.zero_le Mdeg⟩)
    (hFlt : Finset.univ.inf' Finset.univ_nonempty (fun q ↦ dgCellEval Q (pts q).1 (pts q).2) <
      Q ⟨(0, 0), Nat.zero_le Mdeg⟩) :
    let Fmin := Finset.univ.inf' Finset.univ_nonempty (fun q ↦ dgCellEval Q (pts q).1 (pts q).2)
    zhangShuParam pts 0 Q =
      min 1 (Q ⟨(0, 0), Nat.zero_le Mdeg⟩ / (Q ⟨(0, 0), Nat.zero_le Mdeg⟩ - Fmin)) := by
  intro Fmin
  rw [zhangShuParam_zero_eq_ite pts hQ0]
  split_ifs with hF
  · have hden : 0 < Q ⟨(0, 0), Nat.zero_le Mdeg⟩ - Fmin := sub_pos.mpr hFlt
    have hge : 1 ≤ Q ⟨(0, 0), Nat.zero_le Mdeg⟩ / (Q ⟨(0, 0), Nat.zero_le Mdeg⟩ - Fmin) :=
      (one_le_div hden).mpr (by linarith)
    exact (min_eq_left hge).symm
  · push Not at hF
    have hden : 0 < Q ⟨(0, 0), Nat.zero_le Mdeg⟩ - Fmin := sub_pos.mpr hFlt
    have hle : Q ⟨(0, 0), Nat.zero_le Mdeg⟩ / (Q ⟨(0, 0), Nat.zero_le Mdeg⟩ - Fmin) ≤ 1 :=
      (div_le_one hden).mpr (by linarith)
    exact (min_eq_right hle).symm

end ZhangShuParam

/-! ### 3. Coupling with Problem A and Problem B Positivity Points -/

section CouplingProblemsAB

/-- Problem $\mathcal{A}$ positivity quadrature point family
`(1 + μ_k (α_ℓ - 1), η_k)` (`true`) and `(-μ_k + α_ℓ (1 - μ_k), η_k)` (`false`). -/
noncomputable def posPointsA {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) (Mdeg : ℕ) (dt : ℝ)
    (j : Fin M.Nv) (q : Bool × Fin (Mdeg + 1) × Fin (posQuadOrder Mdeg + 1)) : ℝ × ℝ :=
  let μ := shiftFrac (M.vCenter s j + gaussLegendreRefNodes Mdeg q.2.1 * (M.dv s / 2)) dt M.dx
  if q.1 then posPointALeft μ (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2)
  else posPointARight μ (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2)

/-- Definitional equation for `posPointsA`. -/
theorem posPointsA_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) (Mdeg : ℕ) (dt : ℝ)
    (j : Fin M.Nv) :
    posPointsA M s Mdeg dt j = fun q ↦
      let μ := shiftFrac (M.vCenter s j + gaussLegendreRefNodes Mdeg q.2.1 * (M.dv s / 2)) dt M.dx
      if q.1 then posPointALeft μ (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2)
      else posPointARight μ (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2) := rfl

/-- Evaluation formula for `posPointsA`. -/
@[simp, grind =]
theorem posPointsA_apply {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) (Mdeg : ℕ) (dt : ℝ)
    (j : Fin M.Nv) (q : Bool × Fin (Mdeg + 1) × Fin (posQuadOrder Mdeg + 1)) :
    posPointsA M s Mdeg dt j q =
      let μ := shiftFrac (M.vCenter s j + gaussLegendreRefNodes Mdeg q.2.1 * (M.dv s / 2)) dt M.dx
      if q.1 then posPointALeft μ (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2)
      else posPointARight μ (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2) := rfl

/-- Cardinality of the Problem $\mathcal{A}$ positivity index set: `2 * M_o * ⌈M_o / 2⌉`. -/
theorem card_posPointsA_idx (Mdeg : ℕ) :
    Fintype.card (Bool × Fin (Mdeg + 1) × Fin (posQuadOrder Mdeg + 1)) =
      2 * dgOrder Mdeg * (posQuadOrder Mdeg + 1) := by
  simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, dgOrder_def, mul_assoc]

/-- Every Problem $\mathcal{A}$ positivity point lies in the reference square `[-1, 1]^2`. -/
theorem posPointsA_mem_Icc {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) (Mdeg : ℕ) (dt : ℝ)
    (j : Fin M.Nv) (q : Bool × Fin (Mdeg + 1) × Fin (posQuadOrder Mdeg + 1)) :
    posPointsA M s Mdeg dt j q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  rw [posPointsA_apply]
  have hμ : shiftFrac (M.vCenter s j + gaussLegendreRefNodes Mdeg q.2.1 * (M.dv s / 2)) dt M.dx ∈
      Set.Icc (0 : ℝ) 1 :=
    ⟨shiftFrac_nonneg _ _ _, (shiftFrac_lt_one _ _ _).le⟩
  split_ifs
  · exact posPointALeft_mem_Icc hμ (gaussLegendreRefNodes_mem_Icc Mdeg q.2.1)
      (posQuadNode_mem_Icc Mdeg q.2.2)
  · exact posPointARight_mem_Icc hμ (gaussLegendreRefNodes_mem_Icc Mdeg q.2.1)
      (posQuadNode_mem_Icc Mdeg q.2.2)

/-- Repaired Problem $\mathcal{B}$ positivity quadrature point family
`(ξ_k, 1 + ν_k (α_ℓ - 1))` (`true`) and `(ξ_k, -ν_k + α_ℓ (1 - ν_k))` (`false`). -/
noncomputable def posPointsB {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ) (i : Fin M.Nx)
    (q : Bool × Fin (Mdeg + 1) × Fin (posQuadOrder Mdeg + 1)) : ℝ × ℝ :=
  let ν := shiftFrac (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg q.2.1)) dt (M.dv s)
  if q.1 then posPointBLeft ν (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2)
  else posPointBRight ν (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2)

/-- Definitional equation for `posPointsB`. -/
theorem posPointsB_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ) (i : Fin M.Nx) :
    posPointsB M s Estar qm dt i = fun q ↦
      let ν := shiftFrac (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg q.2.1))
        dt (M.dv s)
      if q.1 then posPointBLeft ν (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2)
      else posPointBRight ν (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2) := rfl

/-- Evaluation formula for `posPointsB`. -/
@[simp, grind =]
theorem posPointsB_apply {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ) (i : Fin M.Nx)
    (q : Bool × Fin (Mdeg + 1) × Fin (posQuadOrder Mdeg + 1)) :
    posPointsB M s Estar qm dt i q =
      let ν := shiftFrac (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg q.2.1))
        dt (M.dv s)
      if q.1 then posPointBLeft ν (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2)
      else posPointBRight ν (gaussLegendreRefNodes Mdeg q.2.1) (posQuadNode Mdeg q.2.2) := rfl

/-- Cardinality of the Problem $\mathcal{B}$ positivity index set: `2 * M_o * ⌈M_o / 2⌉`. -/
theorem card_posPointsB_idx (Mdeg : ℕ) :
    Fintype.card (Bool × Fin (Mdeg + 1) × Fin (posQuadOrder Mdeg + 1)) =
      2 * dgOrder Mdeg * (posQuadOrder Mdeg + 1) :=
  card_posPointsA_idx Mdeg

/-- Every Problem $\mathcal{B}$ positivity point lies in the reference square `[-1, 1]^2`. -/
theorem posPointsB_mem_Icc {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt : ℝ) (i : Fin M.Nx)
    (q : Bool × Fin (Mdeg + 1) × Fin (posQuadOrder Mdeg + 1)) :
    posPointsB M s Estar qm dt i q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
  rw [posPointsB_apply]
  have hν : shiftFrac (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg q.2.1)) dt (M.dv s) ∈
      Set.Icc (0 : ℝ) 1 :=
    ⟨shiftFrac_nonneg _ _ _, (shiftFrac_lt_one _ _ _).le⟩
  split_ifs
  · exact posPointBLeft_mem_Icc hν (gaussLegendreRefNodes_mem_Icc Mdeg q.2.1)
      (posQuadNode_mem_Icc Mdeg q.2.2)
  · exact posPointBRight_mem_Icc hν (gaussLegendreRefNodes_mem_Icc Mdeg q.2.1)
      (posQuadNode_mem_Icc Mdeg q.2.2)

/-- Zhang–Shu limited DG coefficients for Problem $\mathcal{A}$ enforcing `F ≥ ε` on
`posPointsA M s Mdeg dt j`. -/
noncomputable def zhangShuLimitX {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ) (dt ε : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) : MultiIdx2D Mdeg → ℝ :=
  zhangShuDampedCoeff (zhangShuParam (posPointsA M s Mdeg dt j) ε (Q i j)) (Q i j)

/-- Definitional equation for `zhangShuLimitX`. -/
theorem zhangShuLimitX_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ) (dt ε : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) :
    zhangShuLimitX M s Q dt ε i j =
      zhangShuDampedCoeff (zhangShuParam (posPointsA M s Mdeg dt j) ε (Q i j)) (Q i j) := rfl

/-- Evaluation formula for `zhangShuLimitX`. -/
@[simp, grind =]
theorem zhangShuLimitX_apply {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ) (dt ε : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) (p : MultiIdx2D Mdeg) :
    zhangShuLimitX M s Q dt ε i j p =
      zhangShuDampedCoeff (zhangShuParam (posPointsA M s Mdeg dt j) ε (Q i j)) (Q i j) p := rfl

/-- Zhang–Shu limited DG coefficients for Problem $\mathcal{B}$ enforcing `F ≥ ε` on
`posPointsB M s Estar qm dt i`. -/
noncomputable def zhangShuLimitV {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt ε : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) : MultiIdx2D Mdeg → ℝ :=
  zhangShuDampedCoeff (zhangShuParam (posPointsB M s Estar qm dt i) ε (Q i j)) (Q i j)

/-- Definitional equation for `zhangShuLimitV`. -/
theorem zhangShuLimitV_def {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt ε : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) :
    zhangShuLimitV M s Q Estar qm dt ε i j =
      zhangShuDampedCoeff (zhangShuParam (posPointsB M s Estar qm dt i) ε (Q i j)) (Q i j) := rfl

/-- Evaluation formula for `zhangShuLimitV`. -/
@[simp, grind =]
theorem zhangShuLimitV_apply {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt ε : ℝ)
    (i : Fin M.Nx) (j : Fin M.Nv) (p : MultiIdx2D Mdeg) :
    zhangShuLimitV M s Q Estar qm dt ε i j p =
      zhangShuDampedCoeff (zhangShuParam (posPointsB M s Estar qm dt i) ε (Q i j))
        (Q i j) p := rfl

/-- **Exact discrete mass conservation** for the Zhang–Shu limited Problem $\mathcal{A}$ update. -/
theorem sldgUpdateX_zhangShu_totalMass_conserved {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    {Mdeg : ℕ} (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ) (dt ε : ℝ) :
    ∑ i : Fin M.Nx, ∑ j : Fin M.Nv,
        sldgUpdateX M s (zhangShuLimitX M s Q dt ε) dt i j ⟨(0, 0), Nat.zero_le Mdeg⟩ =
      ∑ i : Fin M.Nx, ∑ j : Fin M.Nv, Q i j ⟨(0, 0), Nat.zero_le Mdeg⟩ := by
  rw [sldgUpdateX_totalMass_conserved]
  have h0 (i : Fin M.Nx) (j : Fin M.Nv) :
      zhangShuLimitX M s Q dt ε i j ⟨(0, 0), Nat.zero_le Mdeg⟩ =
        Q i j ⟨(0, 0), Nat.zero_le Mdeg⟩ :=
    zhangShuDampedCoeff_zeroIdx _ _
  simp_rw [h0]

/-- **Exact discrete mass conservation** for the Zhang–Shu limited periodic Problem $\mathcal{B}$
update. -/
theorem sldgUpdateVPeriodic_zhangShu_totalMass_conserved {S : ℕ} (M : PhaseMesh1D1V S)
    (s : Fin S) {Mdeg : ℕ} (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt ε : ℝ) :
    ∑ i : Fin M.Nx, ∑ j : Fin M.Nv,
        sldgUpdateVPeriodic M s (zhangShuLimitV M s Q Estar qm dt ε) Estar qm dt i j
          ⟨(0, 0), Nat.zero_le Mdeg⟩ =
      ∑ i : Fin M.Nx, ∑ j : Fin M.Nv, Q i j ⟨(0, 0), Nat.zero_le Mdeg⟩ := by
  rw [sldgUpdateVPeriodic_totalMass_conserved]
  have h0 (i : Fin M.Nx) (j : Fin M.Nv) :
      zhangShuLimitV M s Q Estar qm dt ε i j ⟨(0, 0), Nat.zero_le Mdeg⟩ =
        Q i j ⟨(0, 0), Nat.zero_le Mdeg⟩ :=
    zhangShuDampedCoeff_zeroIdx _ _
  simp_rw [h0]

/-- **Positivity-in-the-mean for Problem $\mathcal{A}$ with Zhang–Shu limiting**: if every initial
cell average satisfies `ε ≤ Q i j ⟨(0, 0), _⟩`, then the limited SLDG spatial update preserves
`ε ≤ Q^{n+1} i j ⟨(0, 0), _⟩` everywhere. -/
theorem sldgUpdateX_zhangShu_positivity_mean {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    {Mdeg : ℕ} (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ) (dt ε : ℝ)
    (hε : ∀ (i : Fin M.Nx) (j : Fin M.Nv), ε ≤ Q i j ⟨(0, 0), Nat.zero_le Mdeg⟩) :
    ∀ (i : Fin M.Nx) (j : Fin M.Nv),
      ε ≤ sldgUpdateX M s (zhangShuLimitX M s Q dt ε) dt i j ⟨(0, 0), Nat.zero_le Mdeg⟩ :=
  sldgUpdateX_positivity_mean M s (zhangShuLimitX M s Q dt ε) dt ε
    (fun i j k ℓ ↦ by
      simpa only [zhangShuLimitX_def, posPointsA_apply, posPointALeft_def, ↓reduceIte] using
        le_dgCellEval_zhangShuParam (posPointsA M s Mdeg dt j) (hε i j) (true, k, ℓ))
    (fun i j k ℓ ↦ by
      simpa only [zhangShuLimitX_def, posPointsA_apply, posPointARight_def, Bool.false_eq_true,
        ↓reduceIte] using
        le_dgCellEval_zhangShuParam (posPointsA M s Mdeg dt j) (hε i j) (false, k, ℓ))

/-- **Positivity-in-the-mean for periodic Problem $\mathcal{B}$ with Zhang–Shu limiting**: if every
initial cell average satisfies `ε ≤ Q i j ⟨(0, 0), _⟩`, then the limited SLDG velocity update
preserves `ε ≤ Q^{n+1} i j ⟨(0, 0), _⟩` everywhere. -/
theorem sldgUpdateVPeriodic_zhangShu_positivity_mean {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    {Mdeg : ℕ} (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt ε : ℝ)
    (hε : ∀ (i : Fin M.Nx) (j : Fin M.Nv), ε ≤ Q i j ⟨(0, 0), Nat.zero_le Mdeg⟩) :
    ∀ (i : Fin M.Nx) (j : Fin M.Nv),
      ε ≤ sldgUpdateVPeriodic M s (zhangShuLimitV M s Q Estar qm dt ε) Estar qm dt i j
        ⟨(0, 0), Nat.zero_le Mdeg⟩ :=
  sldgUpdateVPeriodic_positivity_mean M s (zhangShuLimitV M s Q Estar qm dt ε) Estar qm dt ε
    (fun i j k ℓ ↦ by
      simpa only [zhangShuLimitV_def, posPointsB_apply, posPointBLeft_def, ↓reduceIte] using
        le_dgCellEval_zhangShuParam (posPointsB M s Estar qm dt i) (hε i j) (true, k, ℓ))
    (fun i j k ℓ ↦ by
      simpa only [zhangShuLimitV_def, posPointsB_apply, posPointBRight_def, Bool.false_eq_true,
        ↓reduceIte] using
        le_dgCellEval_zhangShuParam (posPointsB M s Estar qm dt i) (hε i j) (false, k, ℓ))

/-- **Positivity-in-the-mean for zero-extrapolation Problem $\mathcal{B}$ at an interior cell with
Zhang–Shu limiting**. -/
theorem sldgUpdateV_zhangShu_positivity_mean_of_interior {S : ℕ} (M : PhaseMesh1D1V S)
    (s : Fin S) {Mdeg : ℕ} (Q : Fin M.Nx → Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (Estar : Fin M.Nx → Fin (Mdeg + 1) → ℝ) (qm dt ε : ℝ) (i : Fin M.Nx) (j : Fin M.Nv)
    (hlo : ∀ k : Fin (Mdeg + 1),
      0 ≤ (j : ℤ) - 1 -
        shiftInt (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)) dt (M.dv s))
    (hhi : ∀ k : Fin (Mdeg + 1),
      (j : ℤ) - shiftInt (qm * dgFieldEval (Estar i) (gaussLegendreRefNodes Mdeg k)) dt (M.dv s) <
        (M.Nv : ℤ))
    (hε : ∀ j' : Fin M.Nv, ε ≤ Q i j' ⟨(0, 0), Nat.zero_le Mdeg⟩) :
    ε ≤ sldgUpdateV M s (zhangShuLimitV M s Q Estar qm dt ε) Estar qm dt i j
      ⟨(0, 0), Nat.zero_le Mdeg⟩ :=
  sldgUpdateV_positivity_mean_of_interior M s (zhangShuLimitV M s Q Estar qm dt ε) Estar qm dt ε
    i j hlo hhi
    (fun j' k ℓ ↦ by
      simpa only [zhangShuLimitV_def, posPointsB_apply, posPointBLeft_def, ↓reduceIte] using
        le_dgCellEval_zhangShuParam (posPointsB M s Estar qm dt i) (hε j') (true, k, ℓ))
    (fun j' k ℓ ↦ by
      simpa only [zhangShuLimitV_def, posPointsB_apply, posPointBRight_def, Bool.false_eq_true,
        ↓reduceIte] using
        le_dgCellEval_zhangShuParam (posPointsB M s Estar qm dt i) (hε j') (false, k, ℓ))

end CouplingProblemsAB

/-! ### 4. Section 3.4.4 Counterexample for `\eqref{eqn:theta_val}` at `ε > 0` -/

section ThetaPosEpsCounterexample

private lemma sqrt3_bounds : (3 / 2 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma inv_sqrt3_bounds : (1 / 2 : ℝ) < 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 < 2 / 3 := by
  have ⟨hlo, hhi⟩ := sqrt3_bounds
  exact ⟨(div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith),
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩

private lemma sum_fin_ten (f : Fin 10 → ℝ) :
    ∑ m : Fin 10, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma dgCellEval_affine_x_deg3 (ξ η : ℝ) :
    let Q : MultiIdx2D 3 → ℝ :=
      fun p ↦ if p = basisIdx3Equiv 0 then 2
        else if p = basisIdx3Equiv 1 then 2 / Real.sqrt 3
        else 0
    dgCellEval Q ξ η = 2 + 2 * ξ := by
  intro Q
  rw [dgCellEval_def, ← Fintype.sum_equiv basisIdx3Equiv _ _ fun _ ↦ rfl, sum_fin_ten]
  simp only [Q, basisIdx3Equiv.apply_eq_iff_eq, Fin.reduceEq, ↓reduceIte,
    phi2D_basisIdx3Equiv_0, phi2D_basisIdx3Equiv_1, zero_mul]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3]; ring

/-- Positive-threshold counterexample when `ε > 0`: on `twoSpeciesWitnessMesh` (`s = 0`,
`Mdeg = 3`, `dt = 1 / 24`, `j = 1`) with `ε = 1` and `Q(ξ, η) = 2 + 2 ξ` (`Q_0 = 2 ≥ 1`), every
point in `pts := posPointsA ...` satisfies `0 ≤ F`, so `0 ≤ Fmin < 1 = ε`. Hence the unshifted
formula `min 1 (Q_0 / (Q_0 - Fmin))` evaluates to `1`, leaving `F(pts (false, 0, 0)) < 1 = ε`,
whereas `zhangShuParam pts 1 Q ∈ (0, 1)` enforces `1 ≤ F^θ(pts q)` for all `q`. -/
theorem zhangShu_paper_theta_pos_eps_counterexample :
    let M := twoSpeciesWitnessMesh
    let j1 : Fin M.Nv := ⟨1, by decide⟩
    let pts := posPointsA M 0 3 (1 / 24) j1
    let Q : MultiIdx2D 3 → ℝ :=
      fun p ↦ if p = basisIdx3Equiv 0 then 2
        else if p = basisIdx3Equiv 1 then 2 / Real.sqrt 3
        else 0
    let zeroIdx : MultiIdx2D 3 := ⟨(0, 0), Nat.zero_le 3⟩
    let Fmin := Finset.univ.inf' Finset.univ_nonempty (fun q ↦ dgCellEval Q (pts q).1 (pts q).2)
    let θPaper := min (1 : ℝ) (Q zeroIdx / (Q zeroIdx - Fmin))
    let θTrue := zhangShuParam pts 1 Q
    1 ≤ Q zeroIdx ∧ 0 ≤ Fmin ∧ Fmin < 1 ∧ θPaper = 1 ∧
      dgCellEval (zhangShuDampedCoeff θPaper Q)
        (pts (false, 0, 0)).1 (pts (false, 0, 0)).2 < 1 ∧
      θTrue ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ q, 1 ≤ dgCellEval (zhangShuDampedCoeff θTrue Q) (pts q).1 (pts q).2 := by
  intro M j1 pts Q zeroIdx Fmin θPaper θTrue
  have hQ0 : Q zeroIdx = 2 := by
    have h0 : zeroIdx = basisIdx3Equiv 0 := rfl
    simp [Q, h0]
  have hQ0_ge : 1 ≤ Q zeroIdx := by rw [hQ0]; norm_num
  have heval : ∀ ξ η : ℝ, dgCellEval Q ξ η = 2 + 2 * ξ := dgCellEval_affine_x_deg3
  have hF_nonneg : ∀ q, 0 ≤ dgCellEval Q (pts q).1 (pts q).2 := fun q ↦ by
    have hmem := (posPointsA_mem_Icc M 0 3 (1 / 24) j1 q).1
    simp only [Set.mem_Icc] at hmem
    rw [heval]; linarith
  have hFmin_nonneg : 0 ≤ Fmin :=
    Finset.le_inf' Finset.univ_nonempty _ fun q _ ↦ hF_nonneg q
  have hpt0_lt : dgCellEval Q (pts (false, 0, 0)).1 (pts (false, 0, 0)).2 < 1 := by
    set μ := shiftFrac
      (M.vCenter 0 j1 + gaussLegendreRefNodes 3 0 * (M.dv 0 / 2)) (1 / 24) M.dx
    have hμ0 : 0 ≤ μ := shiftFrac_nonneg _ _ _
    have hα0 : posQuadNode 3 0 = -1 / Real.sqrt 3 := posQuadNode_three_zero
    have hinv : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := inv_sqrt3_bounds.1
    have hinv1 : 1 / Real.sqrt 3 < 1 := inv_sqrt3_bounds.2.trans (by norm_num)
    have harg : (pts (false, 0, 0)).1 = -μ + posQuadNode 3 0 * (1 - μ) := by
      simp [pts, posPointsA_apply, posPointARight_def, μ]
    have hprod : 0 ≤ μ * (1 - 1 / Real.sqrt 3) := mul_nonneg hμ0 (by linarith)
    have hlin : -μ + (-1 / Real.sqrt 3) * (1 - μ) =
        -(1 / Real.sqrt 3) - μ * (1 - 1 / Real.sqrt 3) := by ring
    rw [heval, harg, hα0, hlin]
    linarith
  have hFmin_lt : Fmin < 1 :=
    (Finset.inf'_le (f := fun q ↦ dgCellEval Q (pts q).1 (pts q).2)
      (Finset.mem_univ (false, 0, 0))).trans_lt hpt0_lt
  have hθPaper : θPaper = 1 := by
    dsimp only [θPaper]; rw [hQ0]
    have hden : (0 : ℝ) < 2 - Fmin := by linarith
    have hge : 1 ≤ 2 / (2 - Fmin) := (one_le_div hden).mpr (by linarith)
    exact min_eq_left hge
  have hfail : dgCellEval (zhangShuDampedCoeff θPaper Q)
      (pts (false, 0, 0)).1 (pts (false, 0, 0)).2 < 1 := by
    rw [hθPaper, zhangShuDampedCoeff_one_param]; exact hpt0_lt
  have hθTrue_gt0 : 0 < θTrue := by
    dsimp only [θTrue]
    rw [zhangShuParam_def, pointwisePositivityParam_eq_iInf]
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_ciInf fun q ↦ ?_)
    rw [singlePositivityParam_def, hQ0]
    split_ifs with hq
    · norm_num
    · push Not at hq
      have h0 : 0 ≤ dgCellEval Q (pts q).1 (pts q).2 := hF_nonneg q
      have hden : 0 < 2 - dgCellEval Q (pts q).1 (pts q).2 := by linarith
      exact (le_div_iff₀ hden).mpr (by linarith)
  have hθTrue_lt1 : θTrue < 1 := by
    dsimp only [θTrue]
    rw [zhangShuParam_def, pointwisePositivityParam_eq_iInf]
    have hle : (⨅ q, singlePositivityParam (fun x : ℝ ↦ x) (Q zeroIdx) 1
          (dgCellEval Q (pts q).1 (pts q).2)) ≤
        singlePositivityParam (fun x : ℝ ↦ x) (Q zeroIdx) 1
          (dgCellEval Q (pts (false, 0, 0)).1 (pts (false, 0, 0)).2) :=
      ciInf_le ⟨0, Set.forall_mem_range.mpr fun r ↦ by
        rw [singlePositivityParam_def, hQ0]; split_ifs with hr
        · exact zero_le_one
        · push Not at hr
          exact div_nonneg (by norm_num) (by linarith)⟩ (false, 0, 0)
    refine hle.trans_lt ?_
    rw [singlePositivityParam_def, hQ0]
    simp only [not_le.mpr hpt0_lt, ↓reduceIte]
    have h0 : 0 ≤ dgCellEval Q (pts (false, 0, 0)).1 (pts (false, 0, 0)).2 :=
      hF_nonneg (false, 0, 0)
    have hden : 0 < 2 - dgCellEval Q (pts (false, 0, 0)).1 (pts (false, 0, 0)).2 := by linarith
    exact (div_lt_one hden).mpr (by linarith)
  exact ⟨hQ0_ge, hFmin_nonneg, hFmin_lt, hθPaper, hfail, ⟨hθTrue_gt0, hθTrue_lt1⟩,
    le_dgCellEval_zhangShuParam pts hQ0_ge⟩

end ThetaPosEpsCounterexample

/-! ### 5. Positive Kinetic Energy and Moment Quadrature -/

section KineticEnergyPositivity

/-- Tensor-product `(Mdeg + 1)^2`-point Gauss–Legendre points `χ_{M_pos} = {(ξ_a, ξ_b)}_{a,b}`
used for velocity-moment evaluation and kinetic-energy positivity limiting. -/
noncomputable def posPointsEnergy (Mdeg : ℕ) (ab : Fin (Mdeg + 1) × Fin (Mdeg + 1)) : ℝ × ℝ :=
  (gaussLegendreRefNodes Mdeg ab.1, gaussLegendreRefNodes Mdeg ab.2)

/-- Definitional equation for `posPointsEnergy`. -/
theorem posPointsEnergy_def (Mdeg : ℕ) :
    posPointsEnergy Mdeg =
      fun ab ↦ (gaussLegendreRefNodes Mdeg ab.1, gaussLegendreRefNodes Mdeg ab.2) := rfl

/-- Evaluation formula for `posPointsEnergy`. -/
@[simp, grind =]
theorem posPointsEnergy_apply (Mdeg : ℕ) (ab : Fin (Mdeg + 1) × Fin (Mdeg + 1)) :
    posPointsEnergy Mdeg ab =
      (gaussLegendreRefNodes Mdeg ab.1, gaussLegendreRefNodes Mdeg ab.2) := rfl

/-- Cardinality of `Fin (Mdeg + 1) × Fin (Mdeg + 1)` equals `(dgOrder Mdeg)^2` (`M_o^2`). -/
theorem card_posPointsEnergy_idx (Mdeg : ℕ) :
    Fintype.card (Fin (Mdeg + 1) × Fin (Mdeg + 1)) = (dgOrder Mdeg) ^ 2 := by
  simp [Fintype.card_prod, Fintype.card_fin, dgOrder_def, sq]

/-- Every tensor-product Gauss–Legendre point `posPointsEnergy Mdeg ab` lies in `[-1, 1]^2`. -/
theorem posPointsEnergy_mem_Icc (Mdeg : ℕ) (ab : Fin (Mdeg + 1) × Fin (Mdeg + 1)) :
    posPointsEnergy Mdeg ab ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
  ⟨gaussLegendreRefNodes_mem_Icc Mdeg ab.1, gaussLegendreRefNodes_mem_Icc Mdeg ab.2⟩

private lemma continuous_sum_univ {α ι : Type*} [Fintype ι] [TopologicalSpace α]
    {f : ι → α → ℝ} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma double_integral_poly_mul_dgCellEval_mul_phi1D_eq_quad {Mdeg : ℕ}
    (Q : MultiIdx2D Mdeg → ℝ) (wPoly : ℝ[X])
    (hw : wPoly.natDegree + Mdeg ≤ 2 * Mdeg + 1) (ℓ : Fin (Mdeg + 1)) :
    ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        wPoly.eval η * dgCellEval Q ξ η * phi1D ℓ.1 ξ =
      ∑ ab : Fin (Mdeg + 1) × Fin (Mdeg + 1),
        gaussLegendreRefWeights Mdeg ab.1 * gaussLegendreRefWeights Mdeg ab.2 *
          (wPoly.eval (posPointsEnergy Mdeg ab).2 *
            dgCellEval Q (posPointsEnergy Mdeg ab).1 (posPointsEnergy Mdeg ab).2 *
            phi1D ℓ.1 (posPointsEnergy Mdeg ab).1) := by
  have hinner : ∀ η : ℝ,
      ∫ ξ in (-1 : ℝ)..1, wPoly.eval η * dgCellEval Q ξ η * phi1D ℓ.1 ξ =
        ∑ a : Fin (Mdeg + 1), gaussLegendreRefWeights Mdeg a *
          (wPoly.eval η * dgCellEval Q (gaussLegendreRefNodes Mdeg a) η *
            phi1D ℓ.1 (gaussLegendreRefNodes Mdeg a)) := fun η ↦ by
    let pXi : ℝ[X] :=
      (∑ p : MultiIdx2D Mdeg,
        Polynomial.C (wPoly.eval η * Q p * phi1D p.1.2 η) * phi1DPoly p.1.1) *
        phi1DPoly ℓ.1
    have hpXi_eval : ∀ ξ : ℝ, pXi.eval ξ = wPoly.eval η * dgCellEval Q ξ η * phi1D ℓ.1 ξ :=
      fun ξ ↦ by
        dsimp only [pXi]
        rw [Polynomial.eval_mul, ← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          eval_phi1DPoly, dgCellEval_def, phi2D_def]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hpXi_sum_deg :
        (∑ p : MultiIdx2D Mdeg,
          Polynomial.C (wPoly.eval η * Q p * phi1D p.1.2 η) * phi1DPoly p.1.1).natDegree ≤ Mdeg :=
      Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun p _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans <| by
          rw [natDegree_phi1DPoly]; have := p.2; omega
    have hpXi_deg : pXi.natDegree ≤ 2 * Mdeg + 1 := by
      dsimp only [pXi]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [natDegree_phi1DPoly]
      have hℓ : ℓ.1 ≤ Mdeg := Nat.lt_succ_iff.mp ℓ.2
      omega
    have hcongr : ∫ ξ in (-1 : ℝ)..1, wPoly.eval η * dgCellEval Q ξ η * phi1D ℓ.1 ξ =
        ∫ ξ in (-1 : ℝ)..1, pXi.eval ξ :=
      intervalIntegral.integral_congr fun ξ _ ↦ (hpXi_eval ξ).symm
    rw [hcongr, integral_eq_sum_gaussLegendreRefWeights Mdeg pXi hpXi_deg]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hpXi_eval]
  simp_rw [hinner]
  rw [intervalIntegral.integral_finsetSum]
  · have houter : ∀ a : Fin (Mdeg + 1),
        ∫ η in (-1 : ℝ)..1, gaussLegendreRefWeights Mdeg a *
            (wPoly.eval η * dgCellEval Q (gaussLegendreRefNodes Mdeg a) η *
              phi1D ℓ.1 (gaussLegendreRefNodes Mdeg a)) =
          ∑ b : Fin (Mdeg + 1),
            gaussLegendreRefWeights Mdeg a * gaussLegendreRefWeights Mdeg b *
              (wPoly.eval (gaussLegendreRefNodes Mdeg b) *
                dgCellEval Q (gaussLegendreRefNodes Mdeg a) (gaussLegendreRefNodes Mdeg b) *
                phi1D ℓ.1 (gaussLegendreRefNodes Mdeg a)) := fun a ↦ by
      rw [intervalIntegral.integral_const_mul]
      let pEta : ℝ[X] :=
        wPoly *
          (∑ p : MultiIdx2D Mdeg,
            Polynomial.C (Q p * phi1D p.1.1 (gaussLegendreRefNodes Mdeg a)) * phi1DPoly p.1.2) *
          Polynomial.C (phi1D ℓ.1 (gaussLegendreRefNodes Mdeg a))
      have hpEta_eval : ∀ η : ℝ,
          pEta.eval η =
            wPoly.eval η * dgCellEval Q (gaussLegendreRefNodes Mdeg a) η *
              phi1D ℓ.1 (gaussLegendreRefNodes Mdeg a) := fun η ↦ by
        dsimp only [pEta]
        rw [Polynomial.eval_mul, Polynomial.eval_mul, ← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          eval_phi1DPoly, dgCellEval_def, phi2D_def]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      have hpEta_sum_deg :
          (∑ p : MultiIdx2D Mdeg,
            Polynomial.C (Q p * phi1D p.1.1 (gaussLegendreRefNodes Mdeg a)) *
              phi1DPoly p.1.2).natDegree ≤ Mdeg :=
        Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun p _ ↦
          (Polynomial.natDegree_C_mul_le _ _).trans <| by
            rw [natDegree_phi1DPoly]; have := p.2; omega
      have hpEta_deg : pEta.natDegree ≤ 2 * Mdeg + 1 := by
        dsimp only [pEta]
        refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
        exact (Polynomial.natDegree_mul_le).trans (by omega)
      have hcongr : ∫ η in (-1 : ℝ)..1,
            wPoly.eval η * dgCellEval Q (gaussLegendreRefNodes Mdeg a) η *
              phi1D ℓ.1 (gaussLegendreRefNodes Mdeg a) =
          ∫ η in (-1 : ℝ)..1, pEta.eval η :=
        intervalIntegral.integral_congr fun η _ ↦ (hpEta_eval η).symm
      rw [hcongr, integral_eq_sum_gaussLegendreRefWeights Mdeg pEta hpEta_deg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hpEta_eval]; ring
    rw [Finset.sum_congr rfl fun a _ ↦ houter a]
    simp_rw [posPointsEnergy_apply]
    symm
    exact Fintype.sum_prod_type _
  · intro a _
    refine Continuous.intervalIntegrable ?_ (-1) 1
    have hcont : Continuous (fun η : ℝ ↦ dgCellEval Q (gaussLegendreRefNodes Mdeg a) η) := by
      simp_rw [dgCellEval_def, phi2D_def]
      exact continuous_sum_univ fun p ↦
        continuous_const.mul (continuous_const.mul (continuous_phi1D p.1.2))
    exact continuous_const.mul ((wPoly.continuous.mul hcont).mul continuous_const)

/-- Exact `(Mdeg + 1)^2`-point Gauss–Legendre quadrature for density moments `dgMomentRho`,
valid for every `Mdeg : ℕ`. -/
theorem dgMomentRho_eq_quad {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) (Mdeg : ℕ)
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (ℓ : Fin (Mdeg + 1)) :
    dgMomentRho M s Q ℓ =
      (M.dv s / 4) * ∑ j : Fin M.Nv,
        ∑ ab : Fin (Mdeg + 1) × Fin (Mdeg + 1),
          gaussLegendreRefWeights Mdeg ab.1 * gaussLegendreRefWeights Mdeg ab.2 *
            dgCellEval (Q j) (posPointsEnergy Mdeg ab).1 (posPointsEnergy Mdeg ab).2 *
            phi1D ℓ.1 (posPointsEnergy Mdeg ab).1 := by
  rw [dgMomentRho_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hw := double_integral_poly_mul_dgCellEval_mul_phi1D_eq_quad (Q j) (1 : ℝ[X])
    (by simp; omega) ℓ
  simpa only [Polynomial.eval_one, one_mul, mul_assoc] using hw

/-- Exact `(Mdeg + 1)^2`-point Gauss–Legendre quadrature for momentum moments `dgMomentRhoU`,
valid for every `Mdeg : ℕ`. -/
theorem dgMomentRhoU_eq_quad {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) (Mdeg : ℕ)
    (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (ℓ : Fin (Mdeg + 1)) :
    dgMomentRhoU M s Q ℓ =
      (M.dv s / 4) * ∑ j : Fin M.Nv,
        ∑ ab : Fin (Mdeg + 1) × Fin (Mdeg + 1),
          gaussLegendreRefWeights Mdeg ab.1 * gaussLegendreRefWeights Mdeg ab.2 *
            (M.vCenter s j + (posPointsEnergy Mdeg ab).2 * (M.dv s / 2)) *
            dgCellEval (Q j) (posPointsEnergy Mdeg ab).1 (posPointsEnergy Mdeg ab).2 *
            phi1D ℓ.1 (posPointsEnergy Mdeg ab).1 := by
  rw [dgMomentRhoU_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let wPoly : ℝ[X] := Polynomial.C (M.vCenter s j) + Polynomial.X * Polynomial.C (M.dv s / 2)
  have hw_deg : wPoly.natDegree + Mdeg ≤ 2 * Mdeg + 1 := by
    have h1 : wPoly.natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_mul_C_le _ _).trans (by simp)))
    omega
  have hw := double_integral_poly_mul_dgCellEval_mul_phi1D_eq_quad (Q j) wPoly hw_deg ℓ
  simpa only [wPoly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, mul_assoc] using hw

/-- Exact `(Mdeg + 1)^2`-point Gauss–Legendre quadrature for kinetic-energy moments
`dgMomentEnergy`, valid whenever `1 ≤ Mdeg` (`Mdeg + 2 ≤ 2 * Mdeg + 1`). -/
theorem dgMomentEnergy_eq_quad {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S) {Mdeg : ℕ}
    (hdeg : 1 ≤ Mdeg) (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (ℓ : Fin (Mdeg + 1)) :
    dgMomentEnergy M s Q ℓ =
      (M.dv s / 4) * ∑ j : Fin M.Nv,
        ∑ ab : Fin (Mdeg + 1) × Fin (Mdeg + 1),
          gaussLegendreRefWeights Mdeg ab.1 * gaussLegendreRefWeights Mdeg ab.2 *
            (1 / 2 * (M.vCenter s j + (posPointsEnergy Mdeg ab).2 * (M.dv s / 2)) ^ 2) *
            dgCellEval (Q j) (posPointsEnergy Mdeg ab).1 (posPointsEnergy Mdeg ab).2 *
            phi1D ℓ.1 (posPointsEnergy Mdeg ab).1 := by
  rw [dgMomentEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let lin : ℝ[X] := Polynomial.C (M.vCenter s j) + Polynomial.X * Polynomial.C (M.dv s / 2)
  let wPoly : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * lin ^ 2
  have hlin_deg : lin.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_C_le _ _).trans (by simp)))
  have hw_deg : wPoly.natDegree + Mdeg ≤ 2 * Mdeg + 1 := by
    have h2 : wPoly.natDegree ≤ 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_pow_le).trans (by omega))
    omega
  have hw := double_integral_poly_mul_dgCellEval_mul_phi1D_eq_quad (Q j) wPoly hw_deg ℓ
  simpa only [wPoly, lin, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, mul_assoc] using hw

private lemma dgCellEval_deg0 (Q : MultiIdx2D 0 → ℝ) (ξ η : ℝ) :
    dgCellEval Q ξ η = Q ⟨(0, 0), Nat.zero_le 0⟩ := by
  rw [dgCellEval_def, Finset.sum_eq_single ⟨(0, 0), Nat.zero_le 0⟩]
  · simp
  · intro p _ hp
    exfalso; apply hp; apply MultiIdx2D.ext
    exact Prod.ext (by have := p.2; dsimp; omega) (by have := p.2; dsimp; omega)
  · intro hn; exact absurd (Finset.mem_univ _) hn

/-- Exact `Mdeg = 0` (piecewise-constant) kinetic-energy moment formula: equals
`M.dv s * ∑ j, (1 / 2 * (M.vCenter s j)^2 + 1 / 24 * (M.dv s)^2) * Q j ⟨(0, 0), _⟩`. -/
theorem dgMomentEnergy_deg0_eq {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    (Q : Fin M.Nv → MultiIdx2D 0 → ℝ) (ℓ : Fin 1) :
    dgMomentEnergy M s Q ℓ =
      M.dv s * ∑ j : Fin M.Nv,
        (1 / 2 * (M.vCenter s j) ^ 2 + 1 / 24 * (M.dv s) ^ 2) *
          Q j ⟨(0, 0), Nat.zero_le 0⟩ := by
  have hℓ0 : ℓ.1 = 0 := Nat.lt_one_iff.mp ℓ.2
  rw [dgMomentEnergy_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1,
        1 / 2 * (M.vCenter s j + η * (M.dv s / 2)) ^ 2 * dgCellEval (Q j) ξ η * phi1D ℓ.1 ξ =
      ∫ η in (-1 : ℝ)..1, 2 * (1 / 2 * (M.vCenter s j + η * (M.dv s / 2)) ^ 2 *
        Q j ⟨(0, 0), Nat.zero_le 0⟩) := by
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    simp_rw [dgCellEval_deg0, hℓ0, phi1D_zero, mul_one, intervalIntegral.integral_const]
    norm_num
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hpoly : (fun η : ℝ ↦ 1 / 2 * (M.vCenter s j + η * (M.dv s / 2)) ^ 2) =
      fun η ↦ (1 / 2 * M.vCenter s j ^ 2) + (M.vCenter s j * (M.dv s / 2)) * η +
        ((M.dv s) ^ 2 / 8) * η ^ 2 := by
    ext η; ring
  have hint0 : ∫ _η in (-1 : ℝ)..1, (1 / 2 * M.vCenter s j ^ 2) = M.vCenter s j ^ 2 := by
    rw [intervalIntegral.integral_const]; norm_num; ring
  have hint1 : ∫ η in (-1 : ℝ)..1, (M.vCenter s j * (M.dv s / 2)) * η = 0 := by
    rw [intervalIntegral.integral_const_mul]; simp
  have hint2 : ∫ η in (-1 : ℝ)..1, ((M.dv s) ^ 2 / 8) * η ^ 2 = (M.dv s) ^ 2 / 12 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
  have h01 : IntervalIntegrable (fun η : ℝ ↦ 1 / 2 * M.vCenter s j ^ 2) volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have h02 : IntervalIntegrable (fun η : ℝ ↦ (M.vCenter s j * (M.dv s / 2)) * η)
      volume (-1) 1 := (continuous_const.mul continuous_id).intervalIntegrable _ _
  have h03 : IntervalIntegrable (fun η : ℝ ↦ ((M.dv s) ^ 2 / 8) * η ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [hpoly, intervalIntegral.integral_add (h01.add h02) h03, intervalIntegral.integral_add h01 h02,
    hint0, hint1, hint2]
  ring

private lemma gaussLegendreRefWeights_deg0 : gaussLegendreRefWeights 0 0 = 2 := by
  have h := sum_gaussLegendreRefWeights 0
  rwa [Fin.sum_univ_one] at h

private lemma gaussLegendreRefNodes_deg0 : gaussLegendreRefNodes 0 0 = 0 := by
  have h := integral_eq_sum_gaussLegendreRefWeights 0 Polynomial.X (by simp)
  have hint : ∫ ξ in (-1 : ℝ)..1, (Polynomial.X : ℝ[X]).eval ξ = 0 := by simp
  rw [hint, Fin.sum_univ_one, gaussLegendreRefWeights_deg0, Polynomial.eval_X] at h
  linarith

/-- At `Mdeg = 0`, the exact kinetic-energy moment differs from the 1-point Gauss–Legendre
quadrature by `(M.dv s ^ 3 / 24) * ∑ j, Q j ⟨(0, 0), _⟩`. -/
theorem dgMomentEnergy_deg0_sub_quad {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    (Q : Fin M.Nv → MultiIdx2D 0 → ℝ) (ℓ : Fin 1) :
    dgMomentEnergy M s Q ℓ -
        (M.dv s / 4) * ∑ j : Fin M.Nv,
          ∑ ab : Fin 1 × Fin 1,
            gaussLegendreRefWeights 0 ab.1 * gaussLegendreRefWeights 0 ab.2 *
              (1 / 2 * (M.vCenter s j + (posPointsEnergy 0 ab).2 * (M.dv s / 2)) ^ 2) *
              dgCellEval (Q j) (posPointsEnergy 0 ab).1 (posPointsEnergy 0 ab).2 *
              phi1D ℓ.1 (posPointsEnergy 0 ab).1 =
      (M.dv s ^ 3 / 24) * ∑ j : Fin M.Nv, Q j ⟨(0, 0), Nat.zero_le 0⟩ := by
  have hℓ0 : ℓ.1 = 0 := Nat.lt_one_iff.mp ℓ.2
  rw [dgMomentEnergy_deg0_eq]
  have hquad : (M.dv s / 4) * ∑ j : Fin M.Nv,
        ∑ ab : Fin 1 × Fin 1,
          gaussLegendreRefWeights 0 ab.1 * gaussLegendreRefWeights 0 ab.2 *
            (1 / 2 * (M.vCenter s j + (posPointsEnergy 0 ab).2 * (M.dv s / 2)) ^ 2) *
            dgCellEval (Q j) (posPointsEnergy 0 ab).1 (posPointsEnergy 0 ab).2 *
            phi1D ℓ.1 (posPointsEnergy 0 ab).1 =
      M.dv s * ∑ j : Fin M.Nv, (1 / 2 * (M.vCenter s j) ^ 2) * Q j ⟨(0, 0), Nat.zero_le 0⟩ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [posPointsEnergy_apply, gaussLegendreRefWeights_deg0, gaussLegendreRefNodes_deg0,
      dgCellEval_deg0, hℓ0, phi1D_zero, mul_one, zero_mul, add_zero]
    ring
  rw [hquad, ← mul_sub, ← Finset.sum_sub_distrib]
  calc M.dv s * ∑ j : Fin M.Nv,
          ((1 / 2 * M.vCenter s j ^ 2 + 1 / 24 * M.dv s ^ 2) * Q j ⟨(0, 0), Nat.zero_le 0⟩ -
            1 / 2 * M.vCenter s j ^ 2 * Q j ⟨(0, 0), Nat.zero_le 0⟩)
      = M.dv s * ∑ j : Fin M.Nv, (1 / 24 * M.dv s ^ 2) * Q j ⟨(0, 0), Nat.zero_le 0⟩ := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (M.dv s ^ 3 / 24) * ∑ j : Fin M.Nv, Q j ⟨(0, 0), Nat.zero_le 0⟩ := by
          rw [← Finset.mul_sum]; ring

/-- Whenever `∑ j, Q j ⟨(0, 0), _⟩ ≠ 0` at `Mdeg = 0`, `dgMomentEnergy M s Q ℓ` strictly differs
from the 1-point Gauss–Legendre quadrature sum. -/
theorem dgMomentEnergy_deg0_ne_quad {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    (Q : Fin M.Nv → MultiIdx2D 0 → ℝ) (ℓ : Fin 1)
    (hsum : ∑ j : Fin M.Nv, Q j ⟨(0, 0), Nat.zero_le 0⟩ ≠ 0) :
    dgMomentEnergy M s Q ℓ ≠
      (M.dv s / 4) * ∑ j : Fin M.Nv,
        ∑ ab : Fin 1 × Fin 1,
          gaussLegendreRefWeights 0 ab.1 * gaussLegendreRefWeights 0 ab.2 *
            (1 / 2 * (M.vCenter s j + (posPointsEnergy 0 ab).2 * (M.dv s / 2)) ^ 2) *
            dgCellEval (Q j) (posPointsEnergy 0 ab).1 (posPointsEnergy 0 ab).2 *
            phi1D ℓ.1 (posPointsEnergy 0 ab).1 := by
  intro heq
  have hsub := dgMomentEnergy_deg0_sub_quad M s Q ℓ
  rw [heq, sub_self] at hsub
  have hdv : 0 < M.dv s ^ 3 / 24 := div_pos (pow_pos (M.dv_pos s) 3) (by norm_num)
  exact hsum ((mul_eq_zero.mp hsub.symm).resolve_left hdv.ne')

/-- Zhang–Shu energy-positivity limiter applying `zhangShuParam (posPointsEnergy Mdeg) ε` to
every velocity cell `j`. -/
noncomputable def zhangShuLimitEnergy {Nv Mdeg : ℕ} (Q : Fin Nv → MultiIdx2D Mdeg → ℝ) (ε : ℝ)
    (j : Fin Nv) : MultiIdx2D Mdeg → ℝ :=
  zhangShuDampedCoeff (zhangShuParam (posPointsEnergy Mdeg) ε (Q j)) (Q j)

/-- Definitional equation for `zhangShuLimitEnergy`. -/
theorem zhangShuLimitEnergy_def {Nv Mdeg : ℕ} (Q : Fin Nv → MultiIdx2D Mdeg → ℝ) (ε : ℝ)
    (j : Fin Nv) :
    zhangShuLimitEnergy Q ε j =
      zhangShuDampedCoeff (zhangShuParam (posPointsEnergy Mdeg) ε (Q j)) (Q j) := rfl

/-- Evaluation formula for `zhangShuLimitEnergy`. -/
@[simp, grind =]
theorem zhangShuLimitEnergy_apply {Nv Mdeg : ℕ} (Q : Fin Nv → MultiIdx2D Mdeg → ℝ) (ε : ℝ)
    (j : Fin Nv) (p : MultiIdx2D Mdeg) :
    zhangShuLimitEnergy Q ε j p =
      zhangShuDampedCoeff (zhangShuParam (posPointsEnergy Mdeg) ε (Q j)) (Q j) p := rfl

/-- The Zhang–Shu kinetic-energy limiter preserves the cell-averaged density moment
`dgMomentRho M s · 0` identically. -/
theorem dgMomentRho_zhangShuLimitEnergy_eq {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    {Mdeg : ℕ} (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) (ε : ℝ) :
    dgMomentRho M s (zhangShuLimitEnergy Q ε) 0 = dgMomentRho M s Q 0 := by
  simp_rw [dgMomentRho_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set Q0 : ℝ := Q j ⟨(0, 0), Nat.zero_le Mdeg⟩
  set θ : ℝ := zhangShuParam (posPointsEnergy Mdeg) ε (Q j)
  have hinner : ∀ η : ℝ,
      ∫ ξ in (-1 : ℝ)..1, dgCellEval (zhangShuLimitEnergy Q ε j) ξ η * phi1D 0 ξ =
        2 * Q0 + θ * ((∫ ξ in (-1 : ℝ)..1, dgCellEval (Q j) ξ η) - 2 * Q0) := fun η ↦ by
    have hfun : (fun ξ : ℝ ↦ dgCellEval (zhangShuLimitEnergy Q ε j) ξ η * phi1D 0 ξ) =
        fun ξ ↦ (1 - θ) * Q0 + θ * dgCellEval (Q j) ξ η := by
      ext ξ
      rw [phi1D_zero, mul_one, zhangShuLimitEnergy_def, dgCellEval_zhangShuDampedCoeff_convex]
    have hcont : Continuous (fun ξ : ℝ ↦ dgCellEval (Q j) ξ η) := by
      simp_rw [dgCellEval_def, phi2D_def]
      exact continuous_sum_univ fun p ↦
        continuous_const.mul ((continuous_phi1D p.1.1).mul continuous_const)
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (1 - θ) * Q0) volume (-1) 1 :=
      continuous_const.intervalIntegrable _ _
    have hc2 : IntervalIntegrable (fun ξ : ℝ ↦ θ * dgCellEval (Q j) ξ η) volume (-1) 1 :=
      (continuous_const.mul hcont).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul]
    norm_num; ring
  have hinner0 : ∀ η : ℝ,
      ∫ ξ in (-1 : ℝ)..1, dgCellEval (Q j) ξ η * phi1D 0 ξ =
        ∫ ξ in (-1 : ℝ)..1, dgCellEval (Q j) ξ η := fun η ↦ by simp
  simp_rw [Fin.val_zero, hinner, hinner0]
  have hxy : (fun η : ℝ ↦ ∫ ξ in (-1 : ℝ)..1, dgCellEval (Q j) ξ η) =
      fun η ↦ ∑ p : MultiIdx2D Mdeg, Q j p * phi1D p.1.2 η *
        ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ := by
    ext η
    have hsub : (fun ξ : ℝ ↦ dgCellEval (Q j) ξ η) =
        fun ξ ↦ ∑ p : MultiIdx2D Mdeg, (Q j p * phi1D p.1.2 η) * phi1D p.1.1 ξ := by
      ext ξ
      simp only [dgCellEval_def, phi2D_def]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsub, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    · intro p _
      have hc : Continuous (fun ξ : ℝ ↦ (Q j p * phi1D p.1.2 η) * phi1D p.1.1 ξ) :=
        continuous_const.mul (continuous_phi1D p.1.1)
      exact hc.intervalIntegrable _ _
  have hcont_y : Continuous (fun η : ℝ ↦ ∑ p : MultiIdx2D Mdeg,
      Q j p * phi1D p.1.2 η * ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ) :=
    continuous_sum_univ fun p ↦
      (continuous_const.mul (continuous_phi1D p.1.2)).mul continuous_const
  have h0int : ∫ η in (-1 : ℝ)..1, ∫ ξ in (-1 : ℝ)..1, dgCellEval (Q j) ξ η = 4 * Q0 := by
    rw [hxy, intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_eq_single ⟨(0, 0), Nat.zero_le Mdeg⟩]
      · change ∫ η in (-1 : ℝ)..1, Q0 * phi1D 0 η * ∫ ξ in (-1 : ℝ)..1, phi1D 0 ξ = 4 * Q0
        simp; norm_num; ring
      · intro p _ hp
        by_cases hp1 : p.1.1 = 0
        · have hp2 : p.1.2 ≠ 0 := fun h ↦ hp (MultiIdx2D.ext (Prod.ext hp1 h))
          have hor := phi1D_orthonormal p.1.2 0
          simp only [hp2, ↓reduceIte, phi1D_zero, mul_one] at hor
          have hint2 : ∫ η in (-1 : ℝ)..1, phi1D p.1.2 η = 0 := by linarith
          have hc : ∫ η in (-1 : ℝ)..1,
                Q j p * phi1D p.1.2 η * ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ =
              (Q j p * ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ) *
                ∫ η in (-1 : ℝ)..1, phi1D p.1.2 η := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun η _ ↦ by ring
          rw [hc, hint2, mul_zero]
        · have hor := phi1D_orthonormal p.1.1 0
          simp only [hp1, ↓reduceIte, phi1D_zero, mul_one] at hor
          have hint1 : ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ = 0 := by linarith
          simp only [hint1, mul_zero, intervalIntegral.integral_zero]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · intro p _
      have hcp : Continuous (fun η : ℝ ↦
          Q j p * phi1D p.1.2 η * ∫ ξ in (-1 : ℝ)..1, phi1D p.1.1 ξ) :=
        (continuous_const.mul (continuous_phi1D p.1.2)).mul continuous_const
      exact hcp.intervalIntegrable _ _
  have hsub_int : IntervalIntegrable (fun η : ℝ ↦ ∫ ξ in (-1 : ℝ)..1, dgCellEval (Q j) ξ η)
      volume (-1) 1 := by
    rw [hxy]
    exact hcont_y.intervalIntegrable (-1) 1
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ 2 * Q0) volume (-1) 1 :=
    continuous_const.intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun η : ℝ ↦ θ *
      ((∫ ξ in (-1 : ℝ)..1, dgCellEval (Q j) ξ η) - 2 * Q0)) volume (-1) 1 :=
    (hsub_int.sub hc1).const_mul θ
  rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hsub_int hc1,
    intervalIntegral.integral_const, h0int]
  norm_num; ring

/-- Nonnegative kinetic energy from pointwise energy-point nonnegativity, valid for all
polynomial degrees `Mdeg : ℕ` (including `Mdeg = 0`). -/
theorem dgMomentEnergy_nonneg_of_posPointsEnergy {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    {Mdeg : ℕ} (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ)
    (hpos : ∀ (j : Fin M.Nv) (ab : Fin (Mdeg + 1) × Fin (Mdeg + 1)),
      0 ≤ dgCellEval (Q j) (posPointsEnergy Mdeg ab).1 (posPointsEnergy Mdeg ab).2) :
    0 ≤ dgMomentEnergy M s Q 0 := by
  by_cases hM : Mdeg = 0
  · subst hM
    rw [dgMomentEnergy_deg0_eq]
    refine mul_nonneg (M.dv_pos s).le (Finset.sum_nonneg fun j _ ↦ ?_)
    have h0 : 0 ≤ Q j ⟨(0, 0), Nat.zero_le 0⟩ := by
      simpa only [dgCellEval_deg0] using hpos j (0, 0)
    exact mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))) h0
  · have hdeg : 1 ≤ Mdeg := Nat.pos_of_ne_zero hM
    rw [dgMomentEnergy_eq_quad M s hdeg]
    refine mul_nonneg (div_nonneg (M.dv_pos s).le (by norm_num))
      (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun ab _ ↦ ?_)
    simp only [Fin.val_zero, phi1D_zero, mul_one]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (gaussLegendreRefWeights_pos Mdeg ab.1).le
          (gaussLegendreRefWeights_pos Mdeg ab.2).le)
        (mul_nonneg (by norm_num) (sq_nonneg _)))
      (hpos j ab)

/-- Zhang–Shu kinetic-energy nonnegativity: for every `Mdeg : ℕ`, whenever `0 ≤ ε` and every
velocity cell average satisfies `ε ≤ Q j ⟨(0, 0), _⟩`, applying `zhangShuLimitEnergy Q ε`
guarantees `0 ≤ dgMomentEnergy M s (zhangShuLimitEnergy Q ε) 0`. -/
theorem dgMomentEnergy_zhangShu_nonneg {S : ℕ} (M : PhaseMesh1D1V S) (s : Fin S)
    {Mdeg : ℕ} (Q : Fin M.Nv → MultiIdx2D Mdeg → ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hQ : ∀ j : Fin M.Nv, ε ≤ Q j ⟨(0, 0), Nat.zero_le Mdeg⟩) :
    0 ≤ dgMomentEnergy M s (zhangShuLimitEnergy Q ε) 0 :=
  dgMomentEnergy_nonneg_of_posPointsEnergy M s (zhangShuLimitEnergy Q ε) fun j ab ↦
    hε0.trans (le_dgCellEval_zhangShuParam (posPointsEnergy Mdeg) (hQ j) ab)

end KineticEnergyPositivity

/-! ### 6. Active Cubic (`Mdeg = 3`) Kinetic-Energy Limiting Witness -/

section Witnesses

private lemma dgCellEval_affine_x_deg3_unit (ξ η : ℝ) :
    let Q : MultiIdx2D 3 → ℝ :=
      fun p ↦ if p = basisIdx3Equiv 0 then 1
        else if p = basisIdx3Equiv 1 then 2 / Real.sqrt 3
        else 0
    dgCellEval Q ξ η = 1 + 2 * ξ := by
  intro Q
  rw [dgCellEval_def, ← Fintype.sum_equiv basisIdx3Equiv _ _ fun _ ↦ rfl, sum_fin_ten]
  simp only [Q, basisIdx3Equiv.apply_eq_iff_eq, Fin.reduceEq, ↓reduceIte,
    phi2D_basisIdx3Equiv_0, phi2D_basisIdx3Equiv_1, zero_mul]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3]; ring

/-- **Active cubic (`Mdeg = 3`) Zhang–Shu kinetic-energy witness on `twoSpeciesWitnessMesh`**:
with `ε = 1 / 2` and `Q_j(ξ, η) = 1 + 2 ξ`, the limiter is strictly active (`θ_j ∈ (0, 1)`),
preserves the cell density moment `dgMomentRho = 12`, enforces `1 / 2 ≤ F^θ_j` at all 16
`posPointsEnergy 3` quadrature points, and gives strictly positive kinetic energy `= 72 > 0`. -/
theorem exists_zhangShu_energy_witness :
    let M := twoSpeciesWitnessMesh
    let Q : Fin M.Nv → MultiIdx2D 3 → ℝ :=
      fun _ p ↦ if p = basisIdx3Equiv 0 then 1
        else if p = basisIdx3Equiv 1 then 2 / Real.sqrt 3
        else 0
    let Qlim := zhangShuLimitEnergy Q (1 / 2)
    (∀ j : Fin M.Nv, zhangShuParam (posPointsEnergy 3) (1 / 2) (Q j) ∈ Set.Ioo (0 : ℝ) 1) ∧
      dgMomentRho M 0 Qlim 0 = dgMomentRho M 0 Q 0 ∧
      dgMomentRho M 0 Qlim 0 = 12 ∧
      (∀ (j : Fin M.Nv) (ab : Fin 4 × Fin 4),
        1 / 2 ≤ dgCellEval (Qlim j) (posPointsEnergy 3 ab).1 (posPointsEnergy 3 ab).2) ∧
      dgMomentEnergy M 0 Qlim 0 = 72 ∧
      0 < dgMomentEnergy M 0 Qlim 0 := by
  intro M Q Qlim
  have hQ0 : ∀ j : Fin M.Nv, (1 / 2 : ℝ) ≤ Q j ⟨(0, 0), Nat.zero_le 3⟩ := fun _ ↦ by
    have h0 : (⟨(0, 0), Nat.zero_le 3⟩ : MultiIdx2D 3) = basisIdx3Equiv 0 := rfl
    simp [Q, h0]; norm_num
  have hη0_lt : gaussLegendreRefNodes 3 0 < -3 / 4 := by
    obtain ⟨h0_neg, _, _, _, _, _, hsq0, _⟩ := gaussLegendreRefNodes_deg3_sq
    have h65_gt : (1 : ℝ) < Real.sqrt (6 / 5) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq_gt : (9 / 16 : ℝ) < gaussLegendreRefNodes 3 0 ^ 2 := by linarith
    nlinarith
  have hη0_gt : -1 < gaussLegendreRefNodes 3 0 := (gaussLegendreRefNodes_mem_Ioo 3 0).1
  have heval : ∀ j ξ η, dgCellEval (Q j) ξ η = 1 + 2 * ξ := fun _ ↦ dgCellEval_affine_x_deg3_unit
  have hθ_active : ∀ j : Fin M.Nv,
      zhangShuParam (posPointsEnergy 3) (1 / 2) (Q j) ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ by
    refine ⟨lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 6) ?_, ?_⟩
    · rw [zhangShuParam_def, pointwisePositivityParam_eq_iInf]
      refine le_ciInf fun ab ↦ ?_
      rw [singlePositivityParam_def, show Q j ⟨(0, 0), Nat.zero_le 3⟩ = 1 from by
        have h0 : (⟨(0, 0), Nat.zero_le 3⟩ : MultiIdx2D 3) = basisIdx3Equiv 0 := rfl
        simp [Q, h0]]
      split_ifs with hge
      · norm_num
      · push Not at hge
        have hgt : -1 < (posPointsEnergy 3 ab).1 := (gaussLegendreRefNodes_mem_Ioo 3 ab.1).1
        rw [heval j] at hge ⊢
        have hden : 0 < 1 - (1 + 2 * (posPointsEnergy 3 ab).1) := by linarith
        exact (le_div_iff₀ hden).mpr (by linarith)
    · rw [zhangShuParam_def, pointwisePositivityParam_eq_iInf]
      have hle : (⨅ ab : Fin 4 × Fin 4,
            singlePositivityParam (fun x : ℝ ↦ x) (Q j ⟨(0, 0), Nat.zero_le 3⟩) (1 / 2)
              (dgCellEval (Q j) (posPointsEnergy 3 ab).1 (posPointsEnergy 3 ab).2)) ≤
          singlePositivityParam (fun x : ℝ ↦ x) (Q j ⟨(0, 0), Nat.zero_le 3⟩) (1 / 2)
            (dgCellEval (Q j) (posPointsEnergy 3 (0, 0)).1 (posPointsEnergy 3 (0, 0)).2) :=
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun ab ↦ by
          rw [singlePositivityParam_def]; split_ifs with hab
          · exact zero_le_one
          · push Not at hab
            have h1 := hQ0 j
            have hden : 0 < Q j ⟨(0, 0), Nat.zero_le 3⟩ -
                dgCellEval (Q j) (posPointsEnergy 3 ab).1 (posPointsEnergy 3 ab).2 := by
              linarith
            exact div_nonneg (by linarith) hden.le⟩ (0, 0)
      refine hle.trans_lt ?_
      have hQ0_one : Q j ⟨(0, 0), Nat.zero_le 3⟩ = 1 := by
        have h0 : (⟨(0, 0), Nat.zero_le 3⟩ : MultiIdx2D 3) = basisIdx3Equiv 0 := rfl
        simp [Q, h0]
      have hF0 : dgCellEval (Q j) (posPointsEnergy 3 (0, 0)).1 (posPointsEnergy 3 (0, 0)).2 <
          1 / 2 := by
        rw [posPointsEnergy_apply, heval j]; linarith
      rw [singlePositivityParam_def, hQ0_one]
      simp only [not_le.mpr hF0, ↓reduceIte]
      have hden : 0 < 1 - dgCellEval (Q j) (posPointsEnergy 3 (0, 0)).1
          (posPointsEnergy 3 (0, 0)).2 := by linarith
      exact (div_lt_one hden).mpr (by linarith)
  have hrho_eq : dgMomentRho M 0 Qlim 0 = dgMomentRho M 0 Q 0 :=
    dgMomentRho_zhangShuLimitEnergy_eq M 0 Q (1 / 2)
  have hNv : M.Nv = 2 := rfl
  let j0 : Fin M.Nv := ⟨0, M.hNv⟩
  let j1 : Fin M.Nv := ⟨1, by omega⟩
  have hdv : M.dv 0 = 6 := by
    change ((![(6 : ℝ), 4] 0) - (![(-6 : ℝ), -4] 0)) / (2 : ℕ) = 6; norm_num
  have hv0 : M.vCenter 0 j0 = -3 := by
    rw [PhaseMesh1D1V.vCenter_def, hdv]
    change (![(-6 : ℝ), -4] 0) + (((0 : ℕ) : ℝ) + 1 / 2) * 6 = -3; norm_num
  have hv1 : M.vCenter 0 j1 = 3 := by
    rw [PhaseMesh1D1V.vCenter_def, hdv]
    change (![(-6 : ℝ), -4] 0) + (((1 : ℕ) : ℝ) + 1 / 2) * 6 = 3; norm_num
  have hsum_nv : ∀ f : Fin M.Nv → ℝ, (∑ j : Fin M.Nv, f j) = f j0 + f j1 := fun f ↦ by
    have he := Fintype.sum_equiv (finCongr hNv) f (fun k ↦ f ((finCongr hNv).symm k))
      fun _ ↦ by simp
    rw [he, Fin.sum_univ_two]; rfl
  obtain ⟨⟨hrhoQ, _⟩, _, _⟩ := dgMoments_deg3_eq M 0 Q
  obtain ⟨_, _, ⟨henergyQlim, _⟩⟩ := dgMoments_deg3_eq M 0 Qlim
  have hrho_12 : dgMomentRho M 0 Q 0 = 12 := by
    rw [hrhoQ, momentSum0_def, hsum_nv, hdv]
    simp [Q]; norm_num
  have hpts_ge : ∀ (j : Fin M.Nv) (ab : Fin 4 × Fin 4),
      1 / 2 ≤ dgCellEval (Qlim j) (posPointsEnergy 3 ab).1 (posPointsEnergy 3 ab).2 :=
    fun j ab ↦ le_dgCellEval_zhangShuParam (posPointsEnergy 3) (hQ0 j) ab
  have henergy_72 : dgMomentEnergy M 0 Qlim 0 = 72 := by
    rw [henergyQlim, momentSum2_def, momentSum1_def, momentSum0_def]
    have hm2 : M.dv 0 * ∑ j : Fin M.Nv,
          (1 / 2 * M.vCenter 0 j ^ 2 + 1 / 24 * M.dv 0 ^ 2) * Qlim j (basisIdx3Equiv 0) = 72 := by
      rw [hsum_nv, hdv, hv0, hv1]
      have h0 : basisIdx3Equiv 0 = ⟨(0, 0), Nat.zero_le 3⟩ := rfl
      have hQ_0 : ∀ j : Fin M.Nv, Q j ⟨(0, 0), Nat.zero_le 3⟩ = 1 := fun _ ↦ by
        rw [← h0]; simp [Q]
      dsimp only [Qlim]
      simp_rw [zhangShuLimitEnergy_apply, h0, zhangShuDampedCoeff_zeroIdx, hQ_0]
      norm_num
    have hm1 : ∑ j : Fin M.Nv, M.vCenter 0 j * Qlim j (basisIdx3Equiv 2) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [Qlim]
      simp [Q]
    have hm0 : ∑ j : Fin M.Nv, Qlim j (basisIdx3Equiv 5) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      dsimp only [Qlim]
      simp [Q]
    rw [hm2, hm1, hm0]; simp
  exact ⟨hθ_active, hrho_eq, hrho_eq.trans hrho_12, hpts_ge, henergy_72, by linarith⟩

end Witnesses

end Papers.arxiv_2609_32206

end
