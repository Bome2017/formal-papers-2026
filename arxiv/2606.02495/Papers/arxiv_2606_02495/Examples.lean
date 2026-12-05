module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Ward, Nicos Georgiou, Peter Giesl,
   "Construction of Lyapunov Functions for Switched Systems using Meshfree Collocation",
   arXiv:2606.02495, https://arxiv.org/abs/2606.02495, DOI:
   https://doi.org/10.1016/j.ifacol.2025.11.009. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2606_02495.SwitchedStability

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wendland $\phi_{4,2}$ Radial Basis Kernel and Switched System Examples

Formalizes Section 4 (`\label{secEx}`, lines 648–767) and the radial basis derivatives from
Section 3.3 (`main.tex`, line 453) of Jay Ward, Nicos Georgiou, and Peter Giesl, *"Construction of
Lyapunov Functions for Switched Systems using Meshfree Collocation"* (`arXiv:2606.02495`):

1. **Wendland $\phi_{4,2}$ kernel and recursive radial derivatives (`wendlandPhi42`,
   `wendlandPsi1`, `wendlandPsi2`)**: closed-form polynomial representation
   $\phi_{4,2}(r) = (1 - r)_+^6 (35 r^2 + 18 r + 3)$, identification with the twofold Wendland
   dimension walk $1680 \, I^2 \phi_4(r)$ for $r \ge 0$, positivity on $[0, 1)$, compact support
   on $[0, 1]$, and closed-form verification of $\Psi_i(r) = \frac{1}{r}\frac{d\Psi_{i-1}(r)}{dr}$
   for $i = 1, 2$ with shape parameter $c = 5 / 6$.
2. **Meshfree collocation grid (`collocationGrid49`)**: the $49$-point uniform grid
   $\frac{1}{6}\mathbb{Z}^2 \cap [-0.5, 0.5]^2$ inside the domain $\Omega = B(0, 3/4)$, with $48$
   nonzero collocation nodes after excluding the equilibrium at the origin.
3. **Example 4.1 (`exArb`)**: arbitrary switching on $\Omega = B(0, 3/4)$
   between the two nonlinear planar systems $\mathbf{f}_1$ and $\mathbf{f}_2$, single-cell
   partition $\Omega^{\{1,2\}} = \Omega$, explicit strict switched Lyapunov function
   $V(x, y) = \frac{1}{2}(x^2 + y^2) - \frac{1}{16} x y$ with class-$\mathcal{K}$ decay rate
   $\gamma(r) = \frac{1}{32} r^2$, and asymptotic stability via `thmStability`.
4. **Example 4.2 (`exVarStruct`) & quadrant errata counterexample**:
   the two unstable linear modes $A_1, A_2$ ($\mathrm{tr} A_i = 1/5$,
   $\det A_i = 201/100$), proof that the source's literal intersection definition
   $Q_k = \{\dots\} \cap \{(0,0)\}$ collapses all four quadrants to $\emptyset$ and fails to
   cover $\mathbb{R}^2$, and the repaired union quadrants $Q_k = \{\dots\} \cup \{(0,0)\}$
   covering $\mathbb{R}^2$ with punctured cells $\Omega^{\{1\}} = (Q_2 \cup Q_4) \setminus \{0\}$
   and $\Omega^{\{2\}} = (Q_1 \cup Q_3) \setminus \{0\}$.
5. **Example 4.3 (`exCombo`)**: combined arbitrary and state-dependent
   switching among $\mathbf{f}_1, \mathbf{f}_2(x) = A_1 x, \mathbf{f}_3(x) = A_2 x$ with
   active-mode partition cells $\Omega^{\{1,2\}} = (\Omega \cap (Q_2 \cup Q_4)) \setminus \{0\}$,
   $\Omega^{\{1,3\}} = (\Omega \cap (Q_1 \cup Q_3)) \setminus \{0\}$, and
   $\Omega^{\{1,2,3\}} = \{0\}$.

## Source correspondence

- `main.tex` (`arXiv:2606.02495`, lines 453, 648–767):
  - Line 453 & Equations (18) (`main.tex:653–656`): `wendlandPhi42`, `wendlandScaleC`,
    `wendlandPhi42Scaled`, `wendlandPhi42_eq_wendlandWalk`, `wendlandPsi1`, `wendlandPsi2`,
    `deriv_wendlandPhi42Scaled`, `deriv_wendlandPsi1`, `collocationGrid49`.
  - Example 4.1 (`\label{exArb}`, lines 667–703): `arbOmega`, `arbField1`, `arbField2`,
    `arbLyapunov`, `arbDecayRate`, `exArb_partition`, `exArb_lyapunov_and_asympStable`.
  - Example 4.2 (`\label{exVarStruct}`, lines 705–744): `varStructA1`, `varStructA2`,
    `brokenQ1`–`brokenQ4`, `brokenQuadrants_errata_counterexample`, `quadrant1`–`quadrant4`,
    `exVarStruct_partition`.
  - Example 4.3 (`\label{exCombo}`, lines 746–767): `comboField1`, `comboField2`, `comboField3`,
    `exCombo_partition`.

## Formalization Notes

- In Example 4.2 (`main.tex`, lines 720–723), the four quadrants
  $Q_1, Q_2, Q_3, Q_4$ are printed with set intersection $\cap \{(0,0)\}$ instead of set union
  $\cup \{(0,0)\}$. Formalized in `brokenQuadrants_errata_counterexample`, which proves
  $Q_1 = Q_2 = Q_3 = Q_4 = \emptyset$ under the literal source formula, and repaired via
  `quadrant1`–`quadrant4` using $\cup \{(0,0)\}$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2606_02495

open Filter MeasureTheory Metric Set Topology
open scoped Matrix

/-! ### 1. Wendland $\phi_{4,2}$ Kernel and Recursive Radial Derivatives -/

section WendlandPhi42

/-- The Wendland radial basis profile
$\phi_{4,2}(r) = \max(1 - r, 0)^6 (35 r^2 + 18 r + 3)$ from `main.tex:654`. -/
def wendlandPhi42 (r : ℝ) : ℝ :=
  max (1 - r) 0 ^ 6 * (35 * r ^ 2 + 18 * r + 3)

theorem wendlandPhi42_def :
    wendlandPhi42 = fun r : ℝ ↦ max (1 - r) 0 ^ 6 * (35 * r ^ 2 + 18 * r + 3) := by
  ext r; rw [wendlandPhi42]

@[simp]
theorem wendlandPhi42_apply (r : ℝ) :
    wendlandPhi42 r = max (1 - r) 0 ^ 6 * (35 * r ^ 2 + 18 * r + 3) := by
  rw [wendlandPhi42]

/-- Shape parameter $c = 5 / 6$ used in Section 4 (`main.tex:656`). -/
noncomputable def wendlandScaleC : ℝ :=
  5 / 6

theorem wendlandScaleC_def : wendlandScaleC = 5 / 6 := by
  rw [wendlandScaleC]

/-- Scaled Wendland profile $\Psi_0(r) = \phi_{4,2}(c r)$ from `main.tex:654`. -/
def wendlandPhi42Scaled (c r : ℝ) : ℝ :=
  wendlandPhi42 (c * r)

theorem wendlandPhi42Scaled_def :
    wendlandPhi42Scaled = fun c r : ℝ ↦ wendlandPhi42 (c * r) := by
  ext c r; rw [wendlandPhi42Scaled]

@[simp]
theorem wendlandPhi42Scaled_apply (c r : ℝ) :
    wendlandPhi42Scaled c r = wendlandPhi42 (c * r) := by
  rw [wendlandPhi42Scaled]

/-- First recursive radial derivative
$\Psi_1(r) = \frac{1}{r}\frac{d\Psi_0}{dr}(r) = -56 c^2 \max(1 - c r, 0)^5 (5 c r + 1)$. -/
def wendlandPsi1 (c r : ℝ) : ℝ :=
  -56 * c ^ 2 * max (1 - c * r) 0 ^ 5 * (5 * c * r + 1)

theorem wendlandPsi1_def :
    wendlandPsi1 = fun c r : ℝ ↦ -56 * c ^ 2 * max (1 - c * r) 0 ^ 5 * (5 * c * r + 1) := by
  ext c r; rw [wendlandPsi1]

@[simp]
theorem wendlandPsi1_apply (c r : ℝ) :
    wendlandPsi1 c r = -56 * c ^ 2 * max (1 - c * r) 0 ^ 5 * (5 * c * r + 1) := by
  rw [wendlandPsi1]

/-- Second recursive radial derivative
$\Psi_2(r) = \frac{1}{r}\frac{d\Psi_1}{dr}(r) = 1680 c^4 \max(1 - c r, 0)^4$. -/
def wendlandPsi2 (c r : ℝ) : ℝ :=
  1680 * c ^ 4 * max (1 - c * r) 0 ^ 4

theorem wendlandPsi2_def :
    wendlandPsi2 = fun c r : ℝ ↦ 1680 * c ^ 4 * max (1 - c * r) 0 ^ 4 := by
  ext c r; rw [wendlandPsi2]

@[simp]
theorem wendlandPsi2_apply (c r : ℝ) :
    wendlandPsi2 c r = 1680 * c ^ 4 * max (1 - c * r) 0 ^ 4 := by
  rw [wendlandPsi2]

private lemma wendlandWalk_truncPow4_eq (s : ℝ) :
    Wendland.wendlandWalk (Wendland.wendlandTruncPow 4) s =
      (1 / 30 : ℝ) * max (1 - s) 0 ^ 5 * (5 * s + 1) := by
  rcases le_or_gt s 1 with hs | hs
  · have hmax : max (1 - s) 0 = 1 - s := max_eq_left (sub_nonneg.mpr hs)
    rw [Wendland.wendlandWalk_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h), hmax]
    have hcongr :
        ∫ t in s..1, t * Wendland.wendlandTruncPow 4 t = ∫ t in s..1, t * (1 - t) ^ 4 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hs] at ht
      rw [Wendland.wendlandTruncPow_def, max_eq_left (sub_nonneg.mpr ht.2)]
    rw [hcongr]
    let G : ℝ → ℝ := fun u ↦ -(1 / 30 : ℝ) * (1 - u) ^ 5 * (5 * u + 1)
    have hG : ∀ u ∈ Set.uIcc s 1, HasDerivAt G (u * (1 - u) ^ 4) u := fun u _ ↦ by
      dsimp [G]
      convert ((((hasDerivAt_id' u).const_sub 1).pow 5).const_mul (-(1 / 30 : ℝ))).mul
        (((hasDerivAt_id' u).const_mul 5).add_const 1) using 1
      norm_num
      ring
    have hint : IntervalIntegrable (fun u : ℝ ↦ u * (1 - u) ^ 4) volume s 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦ u * (1 - u) ^ 4).intervalIntegrable s 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    dsimp [G]
    ring
  · have hmax : max (1 - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hs.le)
    rw [Wendland.wendlandWalk_of_one_le _ hs.le, hmax]
    ring

/-- For $r \ge 0$, Wendland's $\phi_{4,2}(r)$ equals $1680$ times the twofold Wendland dimension
walk applied to the truncated power $(1 - t)_+^4$. -/
theorem wendlandPhi42_eq_wendlandWalk {r : ℝ} (_hr : 0 ≤ r) :
    wendlandPhi42 r =
      1680 * Wendland.wendlandWalk (Wendland.wendlandWalk (Wendland.wendlandTruncPow 4)) r := by
  rcases le_or_gt r 1 with hr | hr
  · have hmax : max (1 - r) 0 = 1 - r := max_eq_left (sub_nonneg.mpr hr)
    rw [wendlandPhi42_apply, Wendland.wendlandWalk_def,
      ite_eq_left_iff.mpr (fun h ↦ absurd hr h), hmax]
    have hcongr :
        ∫ t in r..1, t * Wendland.wendlandWalk (Wendland.wendlandTruncPow 4) t =
          ∫ t in r..1, t * ((1 / 30 : ℝ) * (1 - t) ^ 5 * (5 * t + 1)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hr] at ht
      rw [wendlandWalk_truncPow4_eq, max_eq_left (sub_nonneg.mpr ht.2)]
    rw [hcongr]
    let G : ℝ → ℝ := fun u ↦ -(1 / 1680 : ℝ) * (1 - u) ^ 6 * (35 * u ^ 2 + 18 * u + 3)
    have hG : ∀ u ∈ Set.uIcc r 1,
        HasDerivAt G (u * ((1 / 30 : ℝ) * (1 - u) ^ 5 * (5 * u + 1))) u := fun u _ ↦ by
      dsimp [G]
      convert ((((hasDerivAt_id' u).const_sub 1).pow 6).const_mul (-(1 / 1680 : ℝ))).mul
        (((((hasDerivAt_id' u).pow 2).const_mul 35).add
          ((hasDerivAt_id' u).const_mul 18)).add_const 3) using 1
      norm_num
      ring
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ u * ((1 / 30 : ℝ) * (1 - u) ^ 5 * (5 * u + 1))) volume r 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦
        u * ((1 / 30 : ℝ) * (1 - u) ^ 5 * (5 * u + 1))).intervalIntegrable r 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    dsimp [G]
    ring
  · have hmax : max (1 - r) 0 = 0 := max_eq_right (sub_nonpos.mpr hr.le)
    rw [wendlandPhi42_apply, Wendland.wendlandWalk_of_one_le _ hr.le, hmax]
    ring

/-- $\phi_{4,2}(r)$ is strictly positive on $[0, 1)$. -/
theorem wendlandPhi42_pos_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < wendlandPhi42 r := by
  have h1 : 0 < 1 - r := sub_pos.mpr hr1
  rw [wendlandPhi42_apply, max_eq_left h1.le]
  have hp : 0 < (1 - r) ^ 6 := pow_pos h1 6
  have hq : 0 < 35 * r ^ 2 + 18 * r + 3 := by nlinarith [sq_nonneg r]
  exact mul_pos hp hq

/-- $\phi_{4,2}(r)$ vanishes for $r \ge 1$. -/
theorem wendlandPhi42_eq_zero_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    wendlandPhi42 r = 0 := by
  rw [wendlandPhi42_apply, max_eq_right (sub_nonpos.mpr hr)]
  norm_num

private lemma hasDerivAt_wendlandPhi42Poly (c r : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (1 - c * s) ^ 6 * (35 * (c * s) ^ 2 + 18 * (c * s) + 3))
      (r * (-56 * c ^ 2 * (1 - c * r) ^ 5 * (5 * c * r + 1))) r := by
  have hcs : HasDerivAt (fun s : ℝ ↦ c * s) c r := by
    simpa using (hasDerivAt_id' r).const_mul c
  convert (((hcs.const_sub 1).pow 6)).mul
    ((((hcs.pow 2).const_mul 35).add (hcs.const_mul 18)).add_const 3) using 1
  norm_num
  ring

private lemma hasDerivAt_wendlandPsi1Poly (c r : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ -56 * c ^ 2 * (1 - c * s) ^ 5 * (5 * c * s + 1))
      (r * (1680 * c ^ 4 * (1 - c * r) ^ 4)) r := by
  have hcs : HasDerivAt (fun s : ℝ ↦ c * s) c r := by
    simpa using (hasDerivAt_id' r).const_mul c
  have hp : HasDerivAt (fun s : ℝ ↦ -56 * c ^ 2 * (1 - c * s) ^ 5)
      (-56 * c ^ 2 * (5 * (1 - c * r) ^ 4 * (-c))) r := by
    convert ((hcs.const_sub 1).pow 5).const_mul (-56 * c ^ 2) using 1
  convert hp.mul ((hcs.const_mul 5).add_const 1) using 1
  · ext s
    dsimp [Pi.mul_apply]
    ring
  · ring

/-- On the open support $c r < 1$, $\Psi_0'(r) = r \Psi_1(r)$. -/
theorem deriv_wendlandPhi42Scaled {c r : ℝ} (hcr : c * r < 1) :
    deriv (wendlandPhi42Scaled c) r = r * wendlandPsi1 c r := by
  have hopen : IsOpen {s : ℝ | c * s < 1} :=
    isOpen_lt (continuous_const.mul continuous_id) continuous_const
  have hd : HasDerivAt (wendlandPhi42Scaled c)
      (r * (-56 * c ^ 2 * (1 - c * r) ^ 5 * (5 * c * r + 1))) r := by
    refine (hasDerivAt_wendlandPhi42Poly c r).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hcr] with s hs
    rw [wendlandPhi42Scaled_apply, wendlandPhi42_apply, max_eq_left (sub_nonneg.mpr hs.le)]
  rw [hd.deriv, wendlandPsi1_apply, max_eq_left (sub_nonneg.mpr hcr.le)]

/-- On the open support $c r < 1$, $\Psi_1'(r) = r \Psi_2(r)$. -/
theorem deriv_wendlandPsi1 {c r : ℝ} (hcr : c * r < 1) :
    deriv (wendlandPsi1 c) r = r * wendlandPsi2 c r := by
  have hopen : IsOpen {s : ℝ | c * s < 1} :=
    isOpen_lt (continuous_const.mul continuous_id) continuous_const
  have hd : HasDerivAt (wendlandPsi1 c) (r * (1680 * c ^ 4 * (1 - c * r) ^ 4)) r := by
    refine (hasDerivAt_wendlandPsi1Poly c r).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hcr] with s hs
    rw [wendlandPsi1_apply, max_eq_left (sub_nonneg.mpr hs.le)]
  rw [hd.deriv, wendlandPsi2_apply, max_eq_left (sub_nonneg.mpr hcr.le)]

end WendlandPhi42

/-! ### 2. Collocation Grid (`main.tex:656`) -/

section CollocationGrid

/-- One-dimensional coordinate grid $\{-3/6, -2/6, -1/6, 0, 1/6, 2/6, 3/6\} \subset [-1/2, 1/2]$. -/
def gridCoords1D : Finset ℚ :=
  {-3 / 6, -2 / 6, -1 / 6, 0, 1 / 6, 2 / 6, 3 / 6}

theorem gridCoords1D_def :
    gridCoords1D = {-3 / 6, -2 / 6, -1 / 6, 0, 1 / 6, 2 / 6, 3 / 6} := by
  rw [gridCoords1D]

/-- Embeds a rational coordinate pair $(q_1, q_2) \in \mathbb{Q}^2$ into $\mathbb{R}^2$. -/
noncomputable def gridPoint (p : ℚ × ℚ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(p.1 : ℝ), (p.2 : ℝ)]

theorem gridPoint_def (p : ℚ × ℚ) :
    gridPoint p = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(p.1 : ℝ), (p.2 : ℝ)] := by
  rw [gridPoint]

@[simp]
theorem gridPoint_apply_zero (p : ℚ × ℚ) : gridPoint p 0 = (p.1 : ℝ) := by
  rw [gridPoint]; rfl

@[simp]
theorem gridPoint_apply_one (p : ℚ × ℚ) : gridPoint p 1 = (p.2 : ℝ) := by
  rw [gridPoint]; rfl

private lemma gridPoint_injective : Function.Injective gridPoint := by
  intro p q hpq
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
  exact Prod.ext (Rat.cast_injective h0) (Rat.cast_injective h1)

/-- The $49$-point collocation grid $\frac{1}{6}\mathbb{Z}^2 \cap [-0.5, 0.5]^2$
(`main.tex:656`). -/
noncomputable def collocationGrid49 : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (gridCoords1D ×ˢ gridCoords1D).image gridPoint

theorem collocationGrid49_def :
    collocationGrid49 = (gridCoords1D ×ˢ gridCoords1D).image gridPoint := by
  rw [collocationGrid49]

/-- The collocation grid $\frac{1}{6}\mathbb{Z}^2 \cap [-0.5, 0.5]^2$ has cardinality $49$. -/
theorem collocationGrid49_card : collocationGrid49.card = 49 := by
  rw [collocationGrid49_def, Finset.card_image_of_injective _ gridPoint_injective,
    Finset.card_product, gridCoords1D_def]
  simp
  norm_num

/-- Every point of `collocationGrid49` has coordinates in $[-0.5, 0.5]$. -/
theorem collocationGrid49_mem_box {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ collocationGrid49) :
    ∀ i : Fin 2, (-1 / 2 : ℝ) ≤ x i ∧ x i ≤ 1 / 2 := by
  rw [collocationGrid49_def, Finset.mem_image] at hx
  obtain ⟨⟨q₁, q₂⟩, hq, rfl⟩ := hx
  rw [Finset.mem_product, gridCoords1D_def] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  intro i
  fin_cases i
  · change (-1 / 2 : ℝ) ≤ gridPoint (q₁, q₂) 0 ∧ gridPoint (q₁, q₂) 0 ≤ 1 / 2
    rw [gridPoint_apply_zero]
    rcases hq.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · change (-1 / 2 : ℝ) ≤ gridPoint (q₁, q₂) 1 ∧ gridPoint (q₁, q₂) 1 ≤ 1 / 2
    rw [gridPoint_apply_one]
    rcases hq.2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The origin $(0, 0)$ belongs to `collocationGrid49`. -/
theorem zero_mem_collocationGrid49 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ collocationGrid49 := by
  rw [collocationGrid49_def, Finset.mem_image]
  refine ⟨(0, 0), ?_, ?_⟩
  · rw [Finset.mem_product, gridCoords1D_def]
    simp
  · ext i
    fin_cases i <;> simp

/-- Removing the equilibrium $(0, 0)$ from `collocationGrid49` leaves $48$ nonzero collocation
points (Algorithm 1, Step 2). -/
theorem collocationGrid49_erase_zero_card :
    (collocationGrid49.erase 0).card = 48 := by
  rw [Finset.card_erase_of_mem zero_mem_collocationGrid49, collocationGrid49_card]

end CollocationGrid

/-! ### 3. Example 4.1: Arbitrary Switched System (`\label{exArb}`, `main.tex:667–703`) -/

section Example41

/-- State-space domain $\Omega = B(0, 3/4) \subset \mathbb{R}^2$ containing $[-0.5, 0.5]^2$. -/
noncomputable def arbOmega : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 (3 / 4)

theorem arbOmega_def : arbOmega = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) := by
  rw [arbOmega]

/-- Every collocation grid point lies inside `arbOmega`. -/
theorem collocationGrid49_subset_arbOmega {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ collocationGrid49) : x ∈ arbOmega := by
  have hb := collocationGrid49_mem_box hx
  rw [arbOmega_def, Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < (3 / 4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [(hb 0).1, (hb 0).2, (hb 1).1, (hb 1).2]
  nlinarith [norm_nonneg x]

/-- First vector field $\mathbf{f}_1(x, y) = (-y, x - y(1 - x^2 + 0.1 x^4))$
from `\eqref{eqnArbExf1}`. -/
noncomputable def arbField1 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![-x 1, x 0 - x 1 * (1 - x 0 ^ 2 + (1 / 10 : ℝ) * x 0 ^ 4)]

theorem arbField1_def :
    arbField1 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![-x 1, x 0 - x 1 * (1 - x 0 ^ 2 + (1 / 10 : ℝ) * x 0 ^ 4)] := by
  ext x; rw [arbField1]

@[simp]
theorem arbField1_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : arbField1 x 0 = -x 1 := by
  rw [arbField1]; rfl

@[simp]
theorem arbField1_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    arbField1 x 1 = x 0 - x 1 * (1 - x 0 ^ 2 + (1 / 10 : ℝ) * x 0 ^ 4) := by
  rw [arbField1]; rfl

/-- Second vector field $\mathbf{f}_2(x, y) = (-y + x(x^2 + y^2 - 1), x + y(x^2 + y^2 - 1))$
from `\eqref{eqnArbExf2}`. -/
noncomputable def arbField2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![-x 1 + x 0 * (x 0 ^ 2 + x 1 ^ 2 - 1), x 0 + x 1 * (x 0 ^ 2 + x 1 ^ 2 - 1)]

theorem arbField2_def :
    arbField2 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![-x 1 + x 0 * (x 0 ^ 2 + x 1 ^ 2 - 1), x 0 + x 1 * (x 0 ^ 2 + x 1 ^ 2 - 1)] := by
  ext x; rw [arbField2]

@[simp]
theorem arbField2_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    arbField2 x 0 = -x 1 + x 0 * (x 0 ^ 2 + x 1 ^ 2 - 1) := by
  rw [arbField2]; rfl

@[simp]
theorem arbField2_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    arbField2 x 1 = x 0 + x 1 * (x 0 ^ 2 + x 1 ^ 2 - 1) := by
  rw [arbField2]; rfl

/-- Both $\mathbf{f}_1$ and $\mathbf{f}_2$ vanish at the origin. -/
@[simp]
theorem arbField1_zero : arbField1 0 = 0 := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem arbField2_zero : arbField2 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- In Example 4.1 (`C_1 = C_2 = Ω`), the two-mode partition produces a single nonempty cell
$\Omega^{\{1,2\}} = \Omega$ and empty singleton cells
$\Omega^{\{1\}} = \Omega^{\{2\}} = \emptyset$. -/
theorem exArb_partition :
    partitionCell ({0, 1} : Finset (Fin 2)) (fun _ ↦ arbOmega) {0, 1} = arbOmega ∧
      partitionCell ({0, 1} : Finset (Fin 2)) (fun _ ↦ arbOmega) {0} = ∅ ∧
      partitionCell ({0, 1} : Finset (Fin 2)) (fun _ ↦ arbOmega) {1} = ∅ := by
  obtain ⟨h0, h1, h01⟩ := partitionCell_two_modes (fun _ : Fin 2 ↦ arbOmega)
  refine ⟨?_, ?_, ?_⟩
  · rw [h01, Set.inter_self]
  · rw [h0, Set.inter_compl_self]
  · rw [h1, Set.inter_compl_self]

/-- Strict quadratic Lyapunov function $V(x, y) = \frac{1}{2}(x^2 + y^2) - \frac{1}{16} x y$
for the arbitrary switched system of Example 4.1 on $\Omega = B(0, 3/4)$. -/
noncomputable def arbLyapunov (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 16 : ℝ) * (x 0 * x 1)

theorem arbLyapunov_def :
    arbLyapunov = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 16 : ℝ) * (x 0 * x 1) := by
  ext x; rw [arbLyapunov]

@[simp]
theorem arbLyapunov_apply (x : EuclideanSpace ℝ (Fin 2)) :
    arbLyapunov x = (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 16 : ℝ) * (x 0 * x 1) := by
  rw [arbLyapunov]

/-- Class-$\mathcal{K}$ decay rate $\gamma(r) = \frac{1}{32} r^2$ for Example 4.1. -/
noncomputable def arbDecayRate (r : ℝ) : ℝ :=
  (1 / 32 : ℝ) * r ^ 2

theorem arbDecayRate_def : arbDecayRate = fun r : ℝ ↦ (1 / 32 : ℝ) * r ^ 2 := by
  ext r; rw [arbDecayRate]

@[simp]
theorem arbDecayRate_apply (r : ℝ) : arbDecayRate r = (1 / 32 : ℝ) * r ^ 2 := by
  rw [arbDecayRate]

private lemma arbDecayRate_isClassK : ODE.IsClassK arbDecayRate := by
  rw [ODE.isClassK_iff, arbDecayRate_def]
  refine ⟨(by fun_prop : Continuous fun r : ℝ ↦ (1 / 32 : ℝ) * r ^ 2).continuousOn, by simp, ?_⟩
  intro a ha b _ hab
  rw [Set.mem_Ici] at ha
  dsimp only
  nlinarith [sq_nonneg a, sq_nonneg (b - a)]

private lemma arbLyapunov_eq_coord (x : EuclideanSpace ℝ (Fin 2)) :
    arbLyapunov x = (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - (1 / 16 : ℝ) * (x 0 * x 1) := by
  rw [arbLyapunov_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma hasFDerivAt_arbLyapunov (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt arbLyapunov
      ((1 / 2 : ℝ) •
          ((2 * x 0) •
              (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
            (2 * x 1) •
              (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) -
        (1 / 16 : ℝ) •
          (x 1 • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
            x 0 •
              (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) p0 x := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) p1 x := p1.hasFDerivAt
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2))
      ((1 / 2 : ℝ) • ((2 * x 0) • p0 + (2 * x 1) • p1)) x := by
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • p0) x := by
      simpa using hp0.pow 2
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) ((2 * x 1) • p1) x := by
      simpa using hp1.pow 2
    exact (h0.add h1).const_mul (1 / 2 : ℝ)
  have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 16 : ℝ) * (y 0 * y 1))
      ((1 / 16 : ℝ) • (x 1 • p0 + x 0 • p1)) x := by
    convert (hp0.mul hp1).const_mul (1 / 16 : ℝ) using 1
    ext v
    simp [p0, p1, add_comm]
  exact (hsq.sub hprod).congr_of_eventuallyEq (Filter.Eventually.of_forall arbLyapunov_eq_coord)

private lemma fderiv_arbLyapunov_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ arbLyapunov x v =
      x 0 * v 0 + x 1 * v 1 - (1 / 16 : ℝ) * (x 1 * v 0 + x 0 * v 1) := by
  rw [(hasFDerivAt_arbLyapunov x).fderiv]
  change (1 / 2 : ℝ) * ((2 * x 0) * v 0 + (2 * x 1) * v 1) -
      (1 / 16 : ℝ) * (x 1 * v 0 + x 0 * v 1) = _
  ring

private lemma contDiff_arbLyapunov : ContDiff ℝ 1 arbLyapunov := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).sub
    (contDiff_const.mul (p0.contDiff.mul p1.contDiff))

/-- Example 4.1: on $\Omega = B(0, 3/4)$ with $C_1 = C_2 = \Omega$,
`arbLyapunov` is a strict switched Lyapunov function for `![arbField1, arbField2]` with
class-$\mathcal{K}$ rate `arbDecayRate`, and hence the origin is asymptotically stable by
Theorem 3.1 (`thmStability`). -/
theorem exArb_lyapunov_and_asympStable :
    IsSwitchedLyapunovFunction arbOmega ({0, 1} : Finset (Fin 2)) (fun _ ↦ arbOmega)
        ![arbField1, arbField2] arbLyapunov arbDecayRate ∧
      IsSwitchedAsympStable ({0, 1} : Finset (Fin 2)) (fun _ ↦ arbOmega)
        ![arbField1, arbField2] := by
  have hlyap : IsSwitchedLyapunovFunction arbOmega ({0, 1} : Finset (Fin 2)) (fun _ ↦ arbOmega)
      ![arbField1, arbField2] arbLyapunov arbDecayRate := by
    rw [isSwitchedLyapunovFunction_iff]
    refine ⟨contDiff_arbLyapunov.contDiffOn, by simp, arbDecayRate_isClassK, ?_⟩
    intro i _ x ⟨hxΩ, hx0⟩
    rw [arbOmega_def, Metric.mem_ball, dist_zero_right] at hxΩ
    have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
    have hball_sq : x 0 ^ 2 + x 1 ^ 2 < 9 / 16 := by
      rw [← hnorm_sq]
      nlinarith [norm_nonneg x]
    have hpos_norm : 0 < ‖x‖ ^ 2 := by
      rw [sq_pos_iff]
      exact norm_ne_zero_iff.mpr hx0
    refine ⟨?_, ?_⟩
    · rw [arbLyapunov_apply, hnorm_sq]
      nlinarith [sq_nonneg (x 0 + x 1)]
    · rw [arbDecayRate_apply, hnorm_sq]
      fin_cases i
      · change fderiv ℝ arbLyapunov x (arbField1 x) ≤ -(1 / 32 * (x 0 ^ 2 + x 1 ^ 2))
        rw [fderiv_arbLyapunov_apply, arbField1_apply_zero, arbField1_apply_one]
        set a := x 0
        set b := x 1
        set g := 1 - a ^ 2 + (1 / 10 : ℝ) * a ^ 4
        have hg_lo : 7 / 16 ≤ g := by
          dsimp [g]
          nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
        have hg_hi : g ≤ 1 := by
          dsimp [g]
          nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a ^ 2)]
        have hab : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
        have hgab : g * (a * b) ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
          nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
        nlinarith [sq_nonneg a, sq_nonneg b]
      · change fderiv ℝ arbLyapunov x (arbField2 x) ≤ -(1 / 32 * (x 0 ^ 2 + x 1 ^ 2))
        rw [fderiv_arbLyapunov_apply, arbField2_apply_zero, arbField2_apply_one]
        set a := x 0
        set b := x 1
        set s := 1 - (a ^ 2 + b ^ 2)
        have hs_lo : 7 / 16 ≤ s := by dsimp [s]; linarith
        have hs_hi : s ≤ 1 := by dsimp [s]; nlinarith [sq_nonneg a, sq_nonneg b]
        have hab : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
        have hsab : s * (2 * (a * b)) ≤ a ^ 2 + b ^ 2 := by
          nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
        nlinarith [sq_nonneg a, sq_nonneg b]
  refine ⟨hlyap, thmStability Metric.isOpen_ball ?_ (fun _ _ ↦ Set.Subset.rfl) ?_ ?_ hlyap⟩
  · rw [Metric.mem_ball, dist_self]
    norm_num
  · intro x hx
    exact Set.mem_iUnion₂.mpr ⟨0, by simp, hx⟩
  · intro i _
    fin_cases i <;> simp

end Example41

/-! ### 4. Example 4.2: Variable Structure System & Errata Counterexample -/

section Example42

/-- First unstable linear matrix $A_1 = \begin{pmatrix} 0.1 & -1 \\ 2 & 0.1 \end{pmatrix}$
from `\eqref{eqnVarStrucA1}`. -/
noncomputable def varStructA1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 10, -1], ![2, 1 / 10]]

theorem varStructA1_def :
    varStructA1 = Matrix.of ![![1 / 10, -1], ![2, 1 / 10]] := by
  rw [varStructA1]

/-- Second unstable linear matrix $A_2 = \begin{pmatrix} 0.1 & -2 \\ 1 & 0.1 \end{pmatrix}$
from `\eqref{eqnVarStrucA1}`. -/
noncomputable def varStructA2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 10, -2], ![1, 1 / 10]]

theorem varStructA2_def :
    varStructA2 = Matrix.of ![![1 / 10, -2], ![1, 1 / 10]] := by
  rw [varStructA2]

/-- Trace and determinant of $A_1$: $\mathrm{tr}(A_1) = 1/5$ and $\det(A_1) = 201/100$. -/
theorem varStructA1_trace : Matrix.trace varStructA1 = 1 / 5 := by
  rw [varStructA1_def, Matrix.trace_fin_two]
  norm_num

theorem varStructA1_det : Matrix.det varStructA1 = 201 / 100 := by
  rw [varStructA1_def, Matrix.det_fin_two]
  norm_num

/-- Trace and determinant of $A_2$: $\mathrm{tr}(A_2) = 1/5$ and $\det(A_2) = 201/100$. -/
theorem varStructA2_trace : Matrix.trace varStructA2 = 1 / 5 := by
  rw [varStructA2_def, Matrix.trace_fin_two]
  norm_num

theorem varStructA2_det : Matrix.det varStructA2 = 201 / 100 := by
  rw [varStructA2_def, Matrix.det_fin_two]
  norm_num

/-- Literal first quadrant from `main.tex:720` using set intersection $\cap \{(0, 0)\}$. -/
def brokenQ1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ 0 ≤ x 1} ∩ {0}

theorem brokenQ1_def :
    brokenQ1 = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 ≤ x 1} ∩ {0} := by
  rw [brokenQ1]

/-- Literal second quadrant from `main.tex:721` using set intersection $\cap \{(0, 0)\}$. -/
def brokenQ2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ≤ 0 ∧ 0 < x 1} ∩ {0}

theorem brokenQ2_def :
    brokenQ2 = {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ 0 < x 1} ∩ {0} := by
  rw [brokenQ2]

/-- Literal third quadrant from `main.tex:722` using set intersection $\cap \{(0, 0)\}$. -/
def brokenQ3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 < 0 ∧ x 1 ≤ 0} ∩ {0}

theorem brokenQ3_def :
    brokenQ3 = {x : EuclideanSpace ℝ (Fin 2) | x 0 < 0 ∧ x 1 ≤ 0} ∩ {0} := by
  rw [brokenQ3]

/-- Literal fourth quadrant from `main.tex:723` using set intersection $\cap \{(0, 0)\}$. -/
def brokenQ4 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 1 < 0} ∩ {0}

theorem brokenQ4_def :
    brokenQ4 = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 < 0} ∩ {0} := by
  rw [brokenQ4]

/-- **Section 4 Errata Counterexample (`main.tex:720–723`)**: because each quadrant is written
with $\cap \{(0,0)\}$ and $(0,0)$ violates every strict coordinate inequality, all four literal
quadrants equal $\emptyset$, $(0,0) \notin Q_2 \cup Q_4$, and
$(Q_2 \cup Q_4) \cup (Q_1 \cup Q_3) \ne \mathbb{R}^2$. -/
theorem brokenQuadrants_errata_counterexample :
    brokenQ1 = ∅ ∧ brokenQ2 = ∅ ∧ brokenQ3 = ∅ ∧ brokenQ4 = ∅ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ brokenQ2 ∪ brokenQ4 ∧
      (brokenQ2 ∪ brokenQ4) ∪ (brokenQ1 ∪ brokenQ3) ≠ Set.univ := by
  have h1 : brokenQ1 = ∅ := by
    ext x
    simp [brokenQ1_def]
  have h2 : brokenQ2 = ∅ := by
    ext x
    simp [brokenQ2_def]
  have h3 : brokenQ3 = ∅ := by
    ext x
    simp [brokenQ3_def]
  have h4 : brokenQ4 = ∅ := by
    ext x
    simp [brokenQ4_def]
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · simp [h2, h4]
  · rw [h1, h2, h3, h4, Set.empty_union, Set.empty_union]
    exact Set.empty_ne_univ

/-- Repaired first quadrant $Q_1 = \{(x, y) : x > 0 \text{ and } y \ge 0\} \cup \{(0, 0)\}$. -/
def quadrant1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 < x 0 ∧ 0 ≤ x 1} ∪ {0}

theorem quadrant1_def :
    quadrant1 = {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ 0 ≤ x 1} ∪ {0} := by
  rw [quadrant1]

/-- Repaired second quadrant $Q_2 = \{(x, y) : x \le 0 \text{ and } y > 0\} \cup \{(0, 0)\}$. -/
def quadrant2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ≤ 0 ∧ 0 < x 1} ∪ {0}

theorem quadrant2_def :
    quadrant2 = {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 0 ∧ 0 < x 1} ∪ {0} := by
  rw [quadrant2]

/-- Repaired third quadrant $Q_3 = \{(x, y) : x < 0 \text{ and } y \le 0\} \cup \{(0, 0)\}$. -/
def quadrant3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 < 0 ∧ x 1 ≤ 0} ∪ {0}

theorem quadrant3_def :
    quadrant3 = {x : EuclideanSpace ℝ (Fin 2) | x 0 < 0 ∧ x 1 ≤ 0} ∪ {0} := by
  rw [quadrant3]

/-- Repaired fourth quadrant $Q_4 = \{(x, y) : x \ge 0 \text{ and } y < 0\} \cup \{(0, 0)\}$. -/
def quadrant4 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 1 < 0} ∪ {0}

theorem quadrant4_def :
    quadrant4 = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 < 0} ∪ {0} := by
  rw [quadrant4]

/-- The four repaired quadrants cover $\mathbb{R}^2$. -/
theorem quadrant_iUnion_eq_univ :
    quadrant1 ∪ quadrant2 ∪ quadrant3 ∪ quadrant4 = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true,
    quadrant1_def, quadrant2_def, quadrant3_def, quadrant4_def]
  rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0 <;>
    rcases lt_trichotomy (x 1) 0 with hx1 | hx1 | hx1
  · left; right; left; exact ⟨hx0, hx1.le⟩
  · left; right; left; exact ⟨hx0, hx1.le⟩
  · left; left; right; left; exact ⟨hx0.le, hx1⟩
  · right; left; exact ⟨hx0.ge, hx1⟩
  · left; left; left; right
    ext i
    fin_cases i <;> simp [hx0, hx1]
  · left; left; right; left; exact ⟨hx0.le, hx1⟩
  · right; left; exact ⟨hx0.le, hx1⟩
  · left; left; left; left; exact ⟨hx0, hx1.ge⟩
  · left; left; left; left; exact ⟨hx0, hx1.le⟩

/-- The origin lies in the intersection $(Q_2 \cup Q_4) \cap (Q_1 \cup Q_3)$. -/
theorem zero_mem_quadrant_inter :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ (quadrant2 ∪ quadrant4) ∩ (quadrant1 ∪ quadrant3) := by
  simp [quadrant1_def, quadrant2_def, quadrant3_def, quadrant4_def]

/-- Example 4.2: with $C_1 = Q_2 \cup Q_4$ and $C_2 = Q_1 \cup Q_3$,
the active-mode cells are $\Omega^{\{1\}} = (Q_2 \cup Q_4) \setminus \{0\}$,
$\Omega^{\{2\}} = (Q_1 \cup Q_3) \setminus \{0\}$, and $\Omega^{\{1,2\}} = \{0\}$. -/
theorem exVarStruct_partition :
    partitionCell ({0, 1} : Finset (Fin 2)) ![quadrant2 ∪ quadrant4, quadrant1 ∪ quadrant3] {0} =
        (quadrant2 ∪ quadrant4) \ {0} ∧
      partitionCell ({0, 1} : Finset (Fin 2)) ![quadrant2 ∪ quadrant4, quadrant1 ∪ quadrant3] {1} =
        (quadrant1 ∪ quadrant3) \ {0} ∧
      partitionCell ({0, 1} : Finset (Fin 2))
          ![quadrant2 ∪ quadrant4, quadrant1 ∪ quadrant3] {0, 1} = {0} := by
  obtain ⟨h0, h1, h01⟩ :=
    partitionCell_two_modes ![quadrant2 ∪ quadrant4, quadrant1 ∪ quadrant3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h01
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_sdiff, Set.mem_ofPred_eq, quadrant1_def, quadrant2_def, quadrant3_def, quadrant4_def]
    constructor
    · rintro ⟨hx24, hx13⟩
      refine ⟨hx24, fun hx0 ↦ hx13 (Or.inl (Or.inr hx0))⟩
    · rintro ⟨hx24, hx0⟩
      refine ⟨hx24, ?_⟩
      rcases hx24 with (⟨hx0_le, hx1_pos⟩ | h0') | (⟨hx0_ge, hx1_neg⟩ | h0')
      · intro h
        rcases h with (⟨hx0_pos, _⟩ | h0') | (⟨hx0_lt, hx1_le⟩ | h0')
        · linarith
        · exact hx0 h0'
        · linarith
        · exact hx0 h0'
      · exact absurd h0' hx0
      · intro h
        rcases h with (⟨hx0_pos, hx1_ge⟩ | h0') | (⟨hx0_lt, _⟩ | h0')
        · linarith
        · exact hx0 h0'
        · linarith
        · exact hx0 h0'
      · exact absurd h0' hx0
  · rw [h1]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_sdiff, Set.mem_ofPred_eq, quadrant1_def, quadrant2_def, quadrant3_def, quadrant4_def]
    constructor
    · rintro ⟨hx13, hx24⟩
      refine ⟨hx13, fun hx0 ↦ hx24 (Or.inl (Or.inr hx0))⟩
    · rintro ⟨hx13, hx0⟩
      refine ⟨hx13, ?_⟩
      rcases hx13 with (⟨hx0_pos, hx1_ge⟩ | h0') | (⟨hx0_lt, hx1_le⟩ | h0')
      · intro h
        rcases h with (⟨hx0_le, _⟩ | h0') | (⟨_, hx1_neg⟩ | h0')
        · linarith
        · exact hx0 h0'
        · linarith
        · exact hx0 h0'
      · exact absurd h0' hx0
      · intro h
        rcases h with (⟨_, hx1_pos⟩ | h0') | (⟨hx0_ge, _⟩ | h0')
        · linarith
        · exact hx0 h0'
        · linarith
        · exact hx0 h0'
      · exact absurd h0' hx0
  · rw [h01]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      quadrant1_def, quadrant2_def, quadrant3_def, quadrant4_def]
    constructor
    · rintro ⟨hx24, hx13⟩
      rcases hx24 with (⟨hx0_le, hx1_pos⟩ | h0') | (⟨hx0_ge, hx1_neg⟩ | h0')
      · rcases hx13 with (⟨hx0_pos, _⟩ | h0') | (⟨hx0_lt, hx1_le⟩ | h0') <;>
          first | exact h0' | linarith
      · exact h0'
      · rcases hx13 with (⟨hx0_pos, hx1_ge⟩ | h0') | (⟨hx0_lt, _⟩ | h0') <;>
          first | exact h0' | linarith
      · exact h0'
    · rintro rfl
      simp

end Example42

/-! ### 5. Example 4.3: Combined Arbitrary and Variable Structure System -/

section Example43

/-- First mode $\mathbf{f}_1$ of Example 4.3 (`main.tex:749`), inherited from Example 4.1. -/
noncomputable def comboField1 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  arbField1 x

theorem comboField1_def :
    comboField1 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![-x 1, x 0 - x 1 * (1 - x 0 ^ 2 + (1 / 10 : ℝ) * x 0 ^ 4)] := by
  ext x; rw [comboField1, arbField1_def]

theorem comboField1_eq_arbField1 : comboField1 = arbField1 := by
  ext x; rw [comboField1]

/-- Second mode $\mathbf{f}_2(x) = A_1 x$ of Example 4.3 (`main.tex:749`). -/
noncomputable def comboField2 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (varStructA1 *ᵥ EuclideanSpace.equiv (Fin 2) ℝ x)

theorem comboField2_def :
    comboField2 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (varStructA1 *ᵥ EuclideanSpace.equiv (Fin 2) ℝ x) := by
  ext x; rw [comboField2]

/-- Third mode $\mathbf{f}_3(x) = A_2 x$ of Example 4.3 (`main.tex:749`). -/
noncomputable def comboField3 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (varStructA2 *ᵥ EuclideanSpace.equiv (Fin 2) ℝ x)

theorem comboField3_def :
    comboField3 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (varStructA2 *ᵥ EuclideanSpace.equiv (Fin 2) ℝ x) := by
  ext x; rw [comboField3]

/-- All three vector fields $\mathbf{f}_1, \mathbf{f}_2, \mathbf{f}_3$ vanish at the origin. -/
@[simp]
theorem comboField1_zero : comboField1 0 = 0 := by
  rw [comboField1_eq_arbField1, arbField1_zero]

@[simp]
theorem comboField2_zero : comboField2 0 = 0 := by
  simp [comboField2_def]

@[simp]
theorem comboField3_zero : comboField3 0 = 0 := by
  simp [comboField3_def]

/-- Example 4.3: with $C_1 = \Omega$, $C_2 = \Omega \cap (Q_2 \cup Q_4)$, and
$C_3 = \Omega \cap (Q_1 \cup Q_3)$, the active-mode partition of $\{1, 2, 3\}$ consists of
$\Omega^{\{1,2\}} = (\Omega \cap (Q_2 \cup Q_4)) \setminus \{0\}$,
$\Omega^{\{1,3\}} = (\Omega \cap (Q_1 \cup Q_3)) \setminus \{0\}$, and
$\Omega^{\{1,2,3\}} = \{0\}$. -/
theorem exCombo_partition :
    partitionCell ({0, 1, 2} : Finset (Fin 3))
        ![arbOmega, arbOmega ∩ (quadrant2 ∪ quadrant4), arbOmega ∩ (quadrant1 ∪ quadrant3)]
        {0, 1} = (arbOmega ∩ (quadrant2 ∪ quadrant4)) \ {0} ∧
      partitionCell ({0, 1, 2} : Finset (Fin 3))
        ![arbOmega, arbOmega ∩ (quadrant2 ∪ quadrant4), arbOmega ∩ (quadrant1 ∪ quadrant3)]
        {0, 2} = (arbOmega ∩ (quadrant1 ∪ quadrant3)) \ {0} ∧
      partitionCell ({0, 1, 2} : Finset (Fin 3))
        ![arbOmega, arbOmega ∩ (quadrant2 ∪ quadrant4), arbOmega ∩ (quadrant1 ∪ quadrant3)]
        {0, 1, 2} = {0} := by
  obtain ⟨h0, h1, h01⟩ := exVarStruct_partition
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ arbOmega := by
    rw [arbOmega_def, Metric.mem_ball, dist_self]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [mem_partitionCell_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    have hx0 : x ∈ (quadrant2 ∪ quadrant4) \ {0} ↔
        x ∈ quadrant2 ∪ quadrant4 ∧ x ∉ quadrant1 ∪ quadrant3 := by
      rw [← h0, mem_partitionCell_iff]
      simp
    have h2eq : ({0, 1, 2} : Finset (Fin 3)) \ {0, 1} = {2} := by decide
    rw [h2eq]
    simp only [Finset.mem_singleton, forall_eq, Matrix.cons_val_two]
    constructor
    · rintro ⟨⟨hxΩ, _, hx24⟩, hnot⟩
      have hnot' : x ∉ quadrant1 ∪ quadrant3 := fun h ↦ hnot ⟨hxΩ, h⟩
      obtain ⟨_, hxne⟩ := hx0.mpr ⟨hx24, hnot'⟩
      exact ⟨⟨hxΩ, hx24⟩, hxne⟩
    · rintro ⟨⟨hxΩ, hx24⟩, hxne⟩
      obtain ⟨_, hnot'⟩ := hx0.mp ⟨hx24, hxne⟩
      exact ⟨⟨hxΩ, ⟨hxΩ, hx24⟩⟩, fun h ↦ hnot' h.2⟩
  · ext x
    rw [mem_partitionCell_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      Matrix.cons_val_zero, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    have hx1 : x ∈ (quadrant1 ∪ quadrant3) \ {0} ↔
        x ∈ quadrant1 ∪ quadrant3 ∧ x ∉ quadrant2 ∪ quadrant4 := by
      rw [← h1, mem_partitionCell_iff]
      simp
    have h1eq : ({0, 1, 2} : Finset (Fin 3)) \ {0, 2} = {1} := by decide
    rw [h1eq]
    simp only [Finset.mem_singleton, forall_eq, Matrix.cons_val_one]
    constructor
    · rintro ⟨⟨hxΩ, _, hx13⟩, hnot⟩
      have hnot' : x ∉ quadrant2 ∪ quadrant4 := fun h ↦ hnot ⟨hxΩ, h⟩
      obtain ⟨_, hxne⟩ := hx1.mpr ⟨hx13, hnot'⟩
      exact ⟨⟨hxΩ, hx13⟩, hxne⟩
    · rintro ⟨⟨hxΩ, hx13⟩, hxne⟩
      obtain ⟨_, hnot'⟩ := hx1.mp ⟨hx13, hxne⟩
      exact ⟨⟨hxΩ, ⟨hxΩ, hx13⟩⟩, fun h ↦ hnot' h.2⟩
  · ext x
    rw [mem_partitionCell_iff]
    have heq : ({0, 1, 2} : Finset (Fin 3)) \ {0, 1, 2} = ∅ := by decide
    rw [heq]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      Matrix.cons_val_zero, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true]
    have hx01 : x ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) ↔
        x ∈ quadrant2 ∪ quadrant4 ∧ x ∈ quadrant1 ∪ quadrant3 := by
      rw [← h01, mem_partitionCell_iff]
      simp
    constructor
    · rintro ⟨hxΩ, ⟨_, hx24⟩, _, hx13⟩
      exact hx01.mpr ⟨hx24, hx13⟩
    · rintro rfl
      obtain ⟨h24, h13⟩ := hx01.mp rfl
      exact ⟨h0_mem, ⟨h0_mem, h24⟩, ⟨h0_mem, h13⟩⟩

end Example43

end Papers.arxiv_2606_02495
