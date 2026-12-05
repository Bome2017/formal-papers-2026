module

/- Source paper attribution (adapted work):
   Adapted from: Christian Klein, Svetlana Roudenko, and Nikola Stoilov,
   "The 3D critical Zakharov--Kuznetsov equation: blow-up and soliton dynamics",
   arXiv:2608.15086 (v1), https://arxiv.org/abs/2608.15086v1.
   Copyright (c) 2026 Christian Klein, Svetlana Roudenko, and Nikola Stoilov;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: adapted into an AI-generated Lean 4
   formalization; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.SemilinearEllipticSplitting.KwongUniqueProof
public import PaperLib.Analysis.SemilinearEllipticSplitting.WeinsteinGagliardoNirenberg
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.SemilinearEllipticSplitting.KwongEllipticReg
import PaperLib.Analysis.SemilinearEllipticSplitting.PohozaevVirial
import PaperLib.Analysis.SemilinearEllipticSplitting.YukawaAsymptotics
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Ground States, Yukawa Asymptotics, Pokhozhaev Identities, and Sharp Coercivity for 3D Critical ZK

Formalizes under standard Lean axioms the mass and energy conservation functionals, centered
positive radial ground states, refined 3D Yukawa asymptotics, truncated-domain Robin boundary
decay, Pokhozhaev--Nehari identities, and Weinstein's sharp Gagliardo--Nirenberg energy coercivity
from Sections 1 and 3 of Christian Klein, Svetlana Roudenko, and Nikola Stoilov,
*"The 3D critical Zakharov--Kuznetsov equation: blow-up and soliton dynamics"*, arXiv:2608.15086v1.

## Main declarations

* `Papers.arxiv_2608_15086.zkMass`, `Papers.arxiv_2608_15086.zkEnergyPow`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D`:
  mass $M[u] = \int_{\mathbb{R}^d} |u|^2 \, dx$, focusing energy $E_p[u]$, and 3D critical energy
  $E[u] = E_{7/3}[u]$.
* `Papers.arxiv_2608_15086.critGroundState`, `Papers.arxiv_2608_15086.critGroundStateRad`,
  `Papers.arxiv_2608_15086.critGroundStateFun`, `Papers.arxiv_2608_15086.groundState3D`,
  `Papers.arxiv_2608_15086.groundState3DRad`, `Papers.arxiv_2608_15086.groundState3DFun`,
  `Papers.arxiv_2608_15086.groundState3DPow`, `Papers.arxiv_2608_15086.groundState3DPowRad`,
  `Papers.arxiv_2608_15086.groundState3DPowFun`: centered positive radial ground states for
  $-Q_d + \Delta Q_d + Q_d^{1+4/d} = 0$ ($d \ge 1$), 3D critical $p = 7/3$, and 3D $1 < p < 5$.
* `Papers.arxiv_2608_15086.exists_groundState3DPowRad_yukawa_isBigO`,
  `Papers.arxiv_2608_15086.deriv_groundState3DPowRad_robin_isBigO`,
  `Papers.arxiv_2608_15086.tendsto_groundState3DPowRad_robin_div`: refined 3D Yukawa expansion and
  truncated-domain Robin boundary decay.
* `Papers.arxiv_2608_15086.groundState3DPow_nehari`,
  `Papers.arxiv_2608_15086.groundState3DPow_pokhozhaev`,
  `Papers.arxiv_2608_15086.groundState3DPow_norm_gradient_sq`,
  `Papers.arxiv_2608_15086.groundState3DPow_integral_rpow`,
  `Papers.arxiv_2608_15086.zkEnergyPow_groundState3DPow`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_groundState3D`,
  `Papers.arxiv_2608_15086.groundState3D_norm_gradient_sq`,
  `Papers.arxiv_2608_15086.groundState3D_integral_rpow`: 3D Nehari, Pokhozhaev, and energy
  identities.
* `Papers.arxiv_2608_15086.sharpGNConst3D`, `Papers.arxiv_2608_15086.gagliardoNirenberg_3d`,
  `Papers.arxiv_2608_15086.gagliardoNirenberg_3d_eq_groundState`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_ge_coercive`,
  `Papers.arxiv_2608_15086.zkMass_gt_groundState3D_of_zkCritEnergy3D_neg`,
  `Papers.arxiv_2608_15086.norm_gradient_sq_le_of_zkMass_lt`: sharp 3D Gagliardo--Nirenberg
  inequality
  and energy coercivity below/above the ground-state mass threshold.

## Source correspondence

From `ZK3crit-August2026.tex` (arXiv:2608.15086v1):

* `\label{MC}`, `\label{dilation}` —
  `Papers.arxiv_2608_15086.zkMass`,
  `Papers.arxiv_2608_15086.zkMass_eq_integral_sq`,
  `Papers.arxiv_2608_15086.zkMass_fiberDilateUniv`,
  `Papers.arxiv_2608_15086.zkEnergyPow`, `Papers.arxiv_2608_15086.zkCritEnergy3D`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_eq`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_fiberDilateUniv`.
* `\label{E:Q}`, Section 2.5 (lines 583, 605) —
  `Papers.arxiv_2608_15086.critGroundState`, `Papers.arxiv_2608_15086.critGroundStateRad`,
  `Papers.arxiv_2608_15086.critGroundStateFun`,
  `Papers.arxiv_2608_15086.critGroundStateFun_pde`,
  `Papers.arxiv_2608_15086.critGroundStateRad_ode`,
  `Papers.arxiv_2608_15086.critGroundState_norm_eq_weinsteinGroundState`,
  `Papers.arxiv_2608_15086.groundState3D`, `Papers.arxiv_2608_15086.groundState3DRad`,
  `Papers.arxiv_2608_15086.groundState3DFun`, `Papers.arxiv_2608_15086.groundState3DFun_pde`,
  `Papers.arxiv_2608_15086.groundState3DRad_ode`.
* `\label{E:Qgen}`, Section 3 (lines 621--636) — `Papers.arxiv_2608_15086.groundState3DPow`,
  `Papers.arxiv_2608_15086.groundState3DPowRad`, `Papers.arxiv_2608_15086.groundState3DPowFun`,
  `Papers.arxiv_2608_15086.groundState3DPowFun_pde`,
  `Papers.arxiv_2608_15086.groundState3DPowRad_ode`,
  `Papers.arxiv_2608_15086.mul_groundState3DPowRad_ode`,
  `Papers.arxiv_2608_15086.exists_groundState3DPowRad_yukawa_isBigO`,
  `Papers.arxiv_2608_15086.deriv_groundState3DPowRad_robin_isBigO`,
  `Papers.arxiv_2608_15086.tendsto_groundState3DPowRad_robin_div`,
  `Papers.arxiv_2608_15086.exists_groundState3DRad_yukawa_isBigO`,
  `Papers.arxiv_2608_15086.deriv_groundState3DRad_robin_isBigO`,
  `Papers.arxiv_2608_15086.tendsto_groundState3DRad_robin_div`.
* `\label{E:P1}`, Section 3 (lines 639--659) —
  `Papers.arxiv_2608_15086.groundState3DPow_nehari`,
  `Papers.arxiv_2608_15086.groundState3DPow_pokhozhaev`,
  `Papers.arxiv_2608_15086.groundState3DPow_norm_gradient_sq`,
  `Papers.arxiv_2608_15086.groundState3DPow_integral_rpow`,
  `Papers.arxiv_2608_15086.zkEnergyPow_groundState3DPow`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_groundState3D`,
  `Papers.arxiv_2608_15086.groundState3D_norm_gradient_sq`,
  `Papers.arxiv_2608_15086.groundState3D_integral_rpow`,
  `Papers.arxiv_2608_15086.integral_groundState3DFun_sq`,
  `Papers.arxiv_2608_15086.integral_norm_gradient_groundState3DFun_sq`,
  `Papers.arxiv_2608_15086.integral_groundState3DFun_rpow`.
* `\label{E:GN}`, Section 1 (line 203) — `Papers.arxiv_2608_15086.sharpGNConst3D`,
  `Papers.arxiv_2608_15086.sharpGNConst3D_eq_norm_rpow`,
  `Papers.arxiv_2608_15086.gagliardoNirenberg_3d`,
  `Papers.arxiv_2608_15086.gagliardoNirenberg_3d_eq_groundState`,
  `Papers.arxiv_2608_15086.zkCritEnergy3D_ge_coercive`,
  `Papers.arxiv_2608_15086.zkMass_gt_groundState3D_of_zkCritEnergy3D_neg`,
  `Papers.arxiv_2608_15086.norm_gradient_sq_le_of_zkMass_lt`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_15086

open Asymptotics Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Laplacian Topology

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "⊤Ω[" d "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Mass and energy functionals -/

section MassAndEnergy

/-- The $L^2(\mathbb{R}^d)$ mass functional $M[u] = \|u\|_{L^2(\mathbb{R}^d)}^2$ on
$H^1(\mathbb{R}^d)$. -/
def zkMass {d : ℕ} (u : H₀¹(⊤Ω[d])) : ℝ := ‖TauCeti.W1p.value (u : H¹(⊤Ω[d]))‖ ^ 2
/-- Definitional equality for `Papers.arxiv_2608_15086.zkMass`. -/
theorem zkMass_def {d : ℕ} (u : H₀¹(⊤Ω[d])) :
    zkMass u = ‖TauCeti.W1p.value (u : H¹(⊤Ω[d]))‖ ^ 2 := by rfl
@[simp, grind =] theorem zkMass_zero {d : ℕ} : zkMass (0 : H₀¹(⊤Ω[d])) = 0 := by
  rw [zkMass_def, Submodule.coe_zero, TauCeti.W1p.value_zero, norm_zero, zero_pow two_ne_zero]
@[simp, grind =] theorem zkMass_neg {d : ℕ} (u : H₀¹(⊤Ω[d])) : zkMass (-u) = zkMass u := by
  rw [zkMass_def, zkMass_def, Submodule.coe_neg, TauCeti.W1p.value_neg, norm_neg]
/-- The mass functional $M[u]$ is nonnegative for every $u \in H^1(\mathbb{R}^d)$. -/
theorem zkMass_nonneg {d : ℕ} (u : H₀¹(⊤Ω[d])) : 0 ≤ zkMass u := by
  rw [zkMass_def]; exact sq_nonneg _
@[simp, grind =] theorem zkMass_eq_zero_iff {d : ℕ} {u : H₀¹(⊤Ω[d])} : zkMass u = 0 ↔ u = 0 := by
  rw [zkMass_def, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ TauCeti.W1p0.ext_value (p := 2)
      (by rwa [Submodule.coe_zero, TauCeti.W1p.value_zero]),
    fun h ↦ by rw [h, Submodule.coe_zero, TauCeti.W1p.value_zero]⟩
@[simp, grind =] theorem zkMass_pos_iff {d : ℕ} {u : H₀¹(⊤Ω[d])} : 0 < zkMass u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (zkMass_nonneg u), ne_comm, Ne, zkMass_eq_zero_iff]
/-- Quadratic scaling of `zkMass` under scalar multiplication: $M[c u] = c^2 M[u]$. -/
@[simp, grind =] theorem zkMass_smul {d : ℕ} (c : ℝ) (u : H₀¹(⊤Ω[d])) :
    zkMass (c • u) = c ^ 2 * zkMass u := by
  rw [zkMass_def, zkMass_def, Submodule.coe_smul, TauCeti.W1p.value_smul, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
/-- Spatial translation invariance of `zkMass`: $M[u(\cdot - y)] = M[u]$. -/
@[grind =] theorem zkMass_translateUniv {d : ℕ} (y : ℝ^[d]) (u : H₀¹(⊤Ω[d])) :
    zkMass (TauCeti.W1p0.translateUniv y u) = zkMass u := by
  rw [zkMass_def, zkMass_def, TauCeti.W1p0.norm_value_translateUniv]
/-- $L^2$-critical fiber-dilation invariance $M[t^{d/2} u(t \cdot)] = M[u]$ ($t > 0$). -/
@[simp, grind =] theorem zkMass_fiberDilateUniv {d : ℕ} (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[d])) :
    zkMass (TauCeti.W1p0.fiberDilateUniv t ht u) = zkMass u := by
  rw [zkMass_def, zkMass_def, TauCeti.W1p0.norm_value_fiberDilateUniv]
/-- Integral representation $M[u] = \int_{\mathbb{R}^d} |u(x)|^2 \, dx$ of `zkMass`. -/
theorem zkMass_eq_integral_sq {d : ℕ} (u : H₀¹(⊤Ω[d])) :
    zkMass u = ∫ x : ℝ^[d], |TauCeti.W1p.value (u : H¹(⊤Ω[d])) x| ^ 2 := by
  rw [zkMass_def]
  have h := Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.value (u : H¹(⊤Ω[d])))
  simp only [Opens.coe_top, Measure.restrict_univ, Real.norm_eq_abs] at h; exact h.symm

/-- General-power ZK focusing Hamiltonian energy functional
$E_p[u] = \frac{1}{2} \|\nabla u\|_{L^2(\mathbb{R}^d)}^2 -
\frac{1}{p + 1} \int_{\mathbb{R}^d} |u(x)|^{p + 1} \, dx$ on $H^1(\mathbb{R}^d)$. -/
def zkEnergyPow {d : ℕ} (p : ℝ) (u : H₀¹(⊤Ω[d])) : ℝ :=
  TauCeti.autonomousEnergy ⊤Ω[d] (p + 1) u
/-- Definitional equality for `Papers.arxiv_2608_15086.zkEnergyPow`. -/
theorem zkEnergyPow_def {d : ℕ} (p : ℝ) (u : H₀¹(⊤Ω[d])) :
    zkEnergyPow p u = TauCeti.autonomousEnergy ⊤Ω[d] (p + 1) u := by rfl
/-- Explicit gradient-norm and whole-space potential-integral formula for `zkEnergyPow`. -/
theorem zkEnergyPow_eq {d : ℕ} (p : ℝ) (u : H₀¹(⊤Ω[d])) :
    zkEnergyPow p u = (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
      (1 / (p + 1)) * ∫ x : ℝ^[d], |TauCeti.W1p.value (u : H¹(⊤Ω[d])) x| ^ (p + 1) := by
  rw [zkEnergyPow_def, TauCeti.autonomousEnergy_def]; simp only [Opens.coe_top, setIntegral_univ]
@[simp, grind =] theorem zkEnergyPow_zero {d : ℕ} {p : ℝ} (hp : -1 < p) :
    zkEnergyPow p (0 : H₀¹(⊤Ω[d])) = 0 := by
  rw [zkEnergyPow_def]; exact TauCeti.autonomousEnergy_zero ⊤Ω[d] (by linarith)
@[simp, grind =] theorem zkEnergyPow_neg {d : ℕ} (p : ℝ) (u : H₀¹(⊤Ω[d])) :
    zkEnergyPow p (-u) = zkEnergyPow p u := by
  rw [zkEnergyPow_def, zkEnergyPow_def, TauCeti.autonomousEnergy_neg]
/-- Spatial translation invariance of `zkEnergyPow`. -/
@[grind =] theorem zkEnergyPow_translateUniv {d : ℕ} (y : ℝ^[d]) (p : ℝ) (u : H₀¹(⊤Ω[d])) :
    zkEnergyPow p (TauCeti.W1p0.translateUniv y u) = zkEnergyPow p u := by
  rw [zkEnergyPow_def, zkEnergyPow_def, TauCeti.autonomousEnergy_translateUniv]

/-- The 3D $L^2$-critical ZK Hamiltonian energy functional $E[u] = E_{7/3}[u]$ on
$H^1(\mathbb{R}^3)$. -/
def zkCritEnergy3D (u : H₀¹(⊤Ω[3])) : ℝ := zkEnergyPow (7 / 3 : ℝ) u
/-- Definitional equality for `Papers.arxiv_2608_15086.zkCritEnergy3D`. -/
theorem zkCritEnergy3D_def (u : H₀¹(⊤Ω[3])) : zkCritEnergy3D u = zkEnergyPow (7 / 3 : ℝ) u := by rfl

private lemma crit_energy_eq_alg {g I₁ I₂ : ℝ} (hI : I₁ = I₂) :
    (1 / 2 : ℝ) * g ^ 2 - (1 / ((7 / 3 : ℝ) + 1)) * I₁ =
      (1 / 2 : ℝ) * g ^ 2 - (3 / 10 : ℝ) * I₂ := by rw [hI]; norm_num
private lemma crit_fiber_alg {t g I₁ I₂ : ℝ} (hI : I₁ = I₂) :
    (1 / 2 : ℝ) * t ^ 2 * g ^ 2 -
        (1 / ((7 / 3 : ℝ) + 1)) * t ^ (((3 : ℕ) : ℝ) * ((7 / 3 : ℝ) + 1 - 2) / 2) * I₁ =
      t ^ 2 * ((1 / 2 : ℝ) * g ^ 2 - (3 / 10 : ℝ) * I₂) := by
  rw [show ((3 : ℕ) : ℝ) * ((7 / 3 : ℝ) + 1 - 2) / 2 = (2 : ℝ) by norm_num, Real.rpow_two, hI]
  norm_num; ring
private lemma integral_rpow_seven_thirds_add_one (u : H₀¹(⊤Ω[3])) :
    (∫ x : ℝ^[3], |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ ((7 / 3 : ℝ) + 1)) =
      ∫ x : ℝ^[3], |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ) :=
  congrArg (fun q : ℝ ↦ ∫ x : ℝ^[3], |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ q) (by norm_num)

/-- Explicit formula
$E[u] = \frac{1}{2} \|\nabla u\|_{L^2(\mathbb{R}^3)}^2 -
\frac{3}{10} \int_{\mathbb{R}^3} |u(x)|^{10/3} \, dx$ for `zkCritEnergy3D`. -/
theorem zkCritEnergy3D_eq (u : H₀¹(⊤Ω[3])) :
    zkCritEnergy3D u = (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[3]))‖ ^ 2 -
      (3 / 10 : ℝ) * ∫ x : ℝ^[3], |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ) :=
  (zkEnergyPow_eq (7 / 3 : ℝ) u).trans (crit_energy_eq_alg (integral_rpow_seven_thirds_add_one u))
@[simp, grind =] theorem zkCritEnergy3D_zero : zkCritEnergy3D 0 = 0 := by
  rw [zkCritEnergy3D_def]; exact zkEnergyPow_zero (by norm_num)
@[simp, grind =] theorem zkCritEnergy3D_neg (u : H₀¹(⊤Ω[3])) :
    zkCritEnergy3D (-u) = zkCritEnergy3D u := by
  rw [zkCritEnergy3D_def, zkCritEnergy3D_def, zkEnergyPow_neg]
/-- Spatial translation invariance of `zkCritEnergy3D`. -/
@[grind =] theorem zkCritEnergy3D_translateUniv (y : ℝ^[3]) (u : H₀¹(⊤Ω[3])) :
    zkCritEnergy3D (TauCeti.W1p0.translateUniv y u) = zkCritEnergy3D u := by
  rw [zkCritEnergy3D_def, zkCritEnergy3D_def, zkEnergyPow_translateUniv]
/-- Under $L^2$-preserving fiber dilation $u_t(x) = t^{3/2} u(t x)$ ($t > 0$),
$E[u_t] = t^2 E[u]$. -/
theorem zkCritEnergy3D_fiberDilateUniv (t : ℝ) (ht : 0 < t) (u : H₀¹(⊤Ω[3])) :
    zkCritEnergy3D (TauCeti.W1p0.fiberDilateUniv t ht u) = t ^ 2 * zkCritEnergy3D u := by
  rw [zkCritEnergy3D_def, zkEnergyPow_def]
  exact (TauCeti.autonomousEnergy_fiberDilateUniv t ht ((7 / 3 : ℝ) + 1) u).trans
    ((crit_fiber_alg (integral_rpow_seven_thirds_add_one u)).trans
      (congrArg (t ^ 2 * ·) (zkCritEnergy3D_eq u).symm))

end MassAndEnergy

/-! ### Energy-subcritical centered radial ground-state engine -/

section SubcriticalGroundStateEngine

private def subcritGroundState (N : ℕ) (p_var : ℝ)
    (hp : TauCeti.IsEnergySubcritical N p_var) : H₀¹(⊤Ω[N]) :=
  (TauCeti.kwong_fixedFreq_uniqueness_proof hp zero_lt_one).choose
private def subcritGroundStateRad (N : ℕ) (p_var : ℝ)
    (hp : TauCeti.IsEnergySubcritical N p_var) : ℝ → ℝ :=
  (TauCeti.kwong_fixedFreq_uniqueness_proof hp zero_lt_one).choose_spec.choose
private abbrev subcritGroundStateFun (N : ℕ) (p_var : ℝ)
    (hp : TauCeti.IsEnergySubcritical N p_var) (x : ℝ^[N]) : ℝ :=
  subcritGroundStateRad N p_var hp ‖x‖

private lemma subcritGroundState_congr {N : ℕ} {p₁ p₂ : ℝ}
    (hp₁ : TauCeti.IsEnergySubcritical N p₁) (hp₂ : TauCeti.IsEnergySubcritical N p₂)
    (h : p₁ = p₂) :
    subcritGroundState N p₁ hp₁ = subcritGroundState N p₂ hp₂ ∧
      subcritGroundStateRad N p₁ hp₁ = subcritGroundStateRad N p₂ hp₂ := by
  subst h; exact ⟨rfl, rfl⟩

private lemma subcritGroundState_raw_spec {N : ℕ} {p_var : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p_var) :
    let w := subcritGroundState N p_var hp; let w_rad := subcritGroundStateRad N p_var hp
    w ≠ 0 ∧ ContDiff ℝ 2 w_rad ∧ TauCeti.IsAutonomousLimitSol p_var 1 w ∧
    (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧ StrictAntiOn w_rad (Ici 0) ∧
    ((TauCeti.W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
    (∀ v : H₀¹(⊤Ω[N]), v ≠ 0 → (∀ᵐ x : ℝ^[N], 0 ≤ TauCeti.W1p.value (v : H¹(⊤Ω[N])) x) →
      TauCeti.IsAutonomousLimitSol p_var 1 v → ∃ y : ℝ^[N], v = TauCeti.W1p0.translateUniv y w) ∧
    (∀ v : H₀¹(⊤Ω[N]), TauCeti.IsMassNehariMember ⊤Ω[N] p_var 1 0 v →
      TauCeti.autonomousAction ⊤Ω[N] p_var 1 w ≤ TauCeti.autonomousAction ⊤Ω[N] p_var 1 v ∧
      (TauCeti.autonomousAction ⊤Ω[N] p_var 1 v = TauCeti.autonomousAction ⊤Ω[N] p_var 1 w ↔
        ∃ y : ℝ^[N], v = TauCeti.W1p0.translateUniv y w ∨
          v = -TauCeti.W1p0.translateUniv y w)) :=
  (TauCeti.kwong_fixedFreq_uniqueness_proof hp zero_lt_one).choose_spec.choose_spec

private lemma subcritGroundStateFun_c2_and_pde {N : ℕ} {p_var : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p_var) :
    let w := subcritGroundState N p_var hp; let w_fun := subcritGroundStateFun N p_var hp
    ContDiff ℝ 2 w_fun ∧ (∀ x : ℝ^[N], 0 < w_fun x) ∧
    (∀ x : ℝ^[N], -Δ w_fun x + w_fun x = (w_fun x) ^ (p_var - 1)) ∧
    Tendsto w_fun (cocompact ℝ^[N]) (𝓝 0) ∧
    ((TauCeti.W1p.gradient (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume] ∇ w_fun) := by
  obtain ⟨hw_ne, hrad_cd, hw_sol, hrad_pos, _, hw_val, _, _⟩ := subcritGroundState_raw_spec hp
  have hw_nn : ∀ᵐ x : ℝ^[N],
      0 ≤ TauCeti.W1p.value (subcritGroundState N p_var hp : H¹(⊤Ω[N])) x :=
    hw_val.mono fun x hx ↦ hx.symm ▸ (hrad_pos ‖x‖ (norm_nonneg x)).le
  obtain ⟨g, hg_cd, hug, _, hg_pde, hg_lim, _⟩ :=
    TauCeti.kwong_classical_regularity_one hp hw_ne hw_nn hw_sol
  have hfun_eq : subcritGroundStateFun N p_var hp = g :=
    ((hrad_cd.continuous.comp continuous_norm).ae_eq_iff_eq volume hg_cd.continuous).mp
      (hw_val.symm.trans hug)
  have hfun_cd : ContDiff ℝ 2 (subcritGroundStateFun N p_var hp) := hfun_eq ▸ hg_cd
  have hval_res : (TauCeti.W1p.value (subcritGroundState N p_var hp : H¹(⊤Ω[N])) : ℝ^[N] → ℝ)
      =ᵐ[volume.restrict (⊤Ω[N] : Set ℝ^[N])] subcritGroundStateFun N p_var hp := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hw_val
  have hdual := (TauCeti.W1p.hasWeakFDerivOn
    (subcritGroundState N p_var hp : H¹(⊤Ω[N]))).ae_eq
      ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume) (Ω := ⊤Ω[N])
        (hfun_cd.contDiffOn.of_le (by norm_num))).congr_ae hval_res.symm)
  simp only [Opens.coe_top, Measure.restrict_univ] at hdual
  exact ⟨hfun_cd, fun x ↦ hrad_pos ‖x‖ (norm_nonneg x), hfun_eq ▸ hg_pde, hfun_eq ▸ hg_lim,
    hdual.mono fun _ hx ↦ (InnerProductSpace.toDual ℝ ℝ^[N]).injective hx⟩

private lemma norm_unit_single {N : ℕ} (hN : 1 ≤ N) :
    ‖EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, one_mul,
      RCLike.conj_to_real]; simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ))]

private lemma subcritGroundStateRad_deriv_zero_and_ode {N : ℕ} {p_var : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p_var) :
    let w_rad := subcritGroundStateRad N p_var hp
    deriv w_rad 0 = 0 ∧
    (∀ r : ℝ, 0 < r → deriv (deriv w_rad) r + (((N : ℝ) - 1) / r) * deriv w_rad r -
      w_rad r + (w_rad r) ^ (p_var - 1) = 0) := by
  have hN : 1 ≤ N := (TauCeti.isEnergySubcritical_iff.mp hp).1
  obtain ⟨_, hrad_cd, _, _, hrad_anti, _, _, _⟩ := subcritGroundState_raw_spec hp
  obtain ⟨hfun_cd, _, hfun_pde, _, _⟩ := subcritGroundStateFun_c2_and_pde hp
  let w_rad := subcritGroundStateRad N p_var hp; let w_fun := subcritGroundStateFun N p_var hp
  let e₀ : ℝ^[N] := EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := norm_unit_single hN
  have hd0 : deriv w_rad 0 = 0 := by
    let ray : ℝ → ℝ := fun t ↦ w_fun (t • e₀)
    have hray_eq : ∀ t : ℝ, ray t = w_rad |t| := fun t ↦ by
      change w_rad ‖t • e₀‖ = w_rad |t|; rw [norm_smul, Real.norm_eq_abs, he₀, mul_one]
    have hray_diff : DifferentiableAt ℝ ray 0 :=
      (hfun_cd.comp (contDiff_id.smul contDiff_const)).differentiable (by norm_num) 0
    have hray_max : IsLocalMax ray 0 := Eventually.of_forall fun t ↦ by
      rw [hray_eq t, hray_eq 0, abs_zero]
      exact hrad_anti.antitoneOn (le_refl 0) (abs_nonneg t) (abs_nonneg t)
    have hray_hd0 : HasDerivWithinAt ray 0 (Ici 0) 0 :=
      (hray_max.hasDerivAt_eq_zero hray_diff.hasDerivAt ▸ hray_diff.hasDerivAt).hasDerivWithinAt
    have hw_hd : HasDerivWithinAt w_rad (deriv w_rad 0) (Ici 0) 0 :=
      (hrad_cd.differentiable (by norm_num) 0).hasDerivAt.hasDerivWithinAt
    have hcongr : HasDerivWithinAt w_rad 0 (Ici 0) 0 :=
      hray_hd0.congr (fun t ht ↦ by rw [hray_eq t, abs_of_nonneg ht])
        (by rw [hray_eq 0, abs_zero])
    rw [← hw_hd.derivWithin (uniqueDiffWithinAt_Ici 0),
      hcongr.derivWithin (uniqueDiffWithinAt_Ici 0)]
  refine ⟨hd0, fun r hr ↦ ?_⟩
  let x : ℝ^[N] := r • e₀
  have hx_norm : ‖x‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, he₀, mul_one]
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; linarith
  have hΔ_comp : Δ w_fun x = deriv (deriv w_rad) ‖x‖ * ‖∇ (fun z : ℝ^[N] ↦ ‖z‖) x‖ ^ 2 +
      deriv w_rad ‖x‖ * Δ (fun z : ℝ^[N] ↦ ‖z‖) x :=
    hrad_cd.contDiffAt.laplacian_comp (contDiffAt_norm ℝ hx_ne)
  have hgrad_norm : ‖∇ (fun z : ℝ^[N] ↦ ‖z‖) x‖ = 1 := by
    have hgr : ∇ (fun z : ℝ^[N] ↦ ‖z‖) x = ‖x‖⁻¹ • x := by
      apply (InnerProductSpace.toDual ℝ ℝ^[N]).injective; ext v
      rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left,
        (TauCeti.hasFDerivAt_norm_of_ne hx_ne).fderiv, InnerProductSpace.toDual_apply_apply]
      simp only [smul_apply, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
    rw [hgr, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
  have hΔ_norm : Δ (fun z : ℝ^[N] ↦ ‖z‖) x = ((N : ℝ) - 1) / r := by
    rw [show (fun z : ℝ^[N] ↦ ‖z‖) = fun z : ℝ^[N] ↦ ‖z‖ ^ (1 : ℝ) from
        funext fun z ↦ (Real.rpow_one ‖z‖).symm,
      TauCeti.laplacian_norm_rpow_of_ne 1 hx_ne, finrank_euclideanSpace_fin, hx_norm,
      show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; ring
  have hpde_x := hfun_pde x
  change -Δ w_fun x + w_rad ‖x‖ = (w_rad ‖x‖) ^ (p_var - 1) at hpde_x
  rw [hΔ_comp, hgrad_norm, hΔ_norm, hx_norm] at hpde_x; linarith

private lemma subcritGroundStateFun_gradient_eq {N : ℕ} {p_var : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p_var) (x : ℝ^[N]) :
    ∇ (subcritGroundStateFun N p_var hp) x =
      (deriv (subcritGroundStateRad N p_var hp) ‖x‖ / ‖x‖) • x := by
  obtain ⟨_, hrad_cd, _, _, hrad_anti, _, _, _⟩ := subcritGroundState_raw_spec hp
  by_cases hx : x = 0
  · subst hx; rw [norm_zero, div_zero, zero_smul]
    have hmax : IsLocalMax (subcritGroundStateFun N p_var hp) 0 := Eventually.of_forall fun z ↦ by
      change subcritGroundStateRad N p_var hp ‖z‖ ≤ subcritGroundStateRad N p_var hp ‖(0 : ℝ^[N])‖
      rw [norm_zero]; exact hrad_anti.antitoneOn (le_refl 0) (norm_nonneg z) (norm_nonneg z)
    apply (InnerProductSpace.toDual ℝ ℝ^[N]).injective; ext v
    rw [map_zero, zero_apply, InnerProductSpace.toDual_apply_apply,
      inner_gradient_left, hmax.fderiv_eq_zero, zero_apply]
  · have hfd : HasFDerivAt (subcritGroundStateFun N p_var hp)
        (deriv (subcritGroundStateRad N p_var hp) ‖x‖ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
      (hrad_cd.differentiable (by norm_num) ‖x‖).hasDerivAt.comp_hasFDerivAt x
        (TauCeti.hasFDerivAt_norm_of_ne hx)
    apply (InnerProductSpace.toDual ℝ ℝ^[N]).injective; ext v
    rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hfd.fderiv,
      InnerProductSpace.toDual_apply_apply]
    simp only [smul_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul, div_eq_mul_inv]; ring

private lemma subcritGroundStateRad_shoot_and_yukawa {N : ℕ} {p_var : ℝ}
    (hp : TauCeti.IsEnergySubcritical N p_var) :
    let w_rad := subcritGroundStateRad N p_var hp
    1 < w_rad 0 ∧ (∀ r : ℝ, 0 < r → deriv w_rad r < 0) ∧ Tendsto w_rad atTop (𝓝 0) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧
      Tendsto (fun r : ℝ ↦ w_rad r * Real.exp r * r ^ (((N : ℝ) - 1) / 2)) atTop (𝓝 c₁) ∧
      Tendsto (fun r : ℝ ↦ deriv w_rad r * Real.exp r * r ^ (((N : ℝ) - 1) / 2))
        atTop (𝓝 (-c₁))) := by
  rcases TauCeti.isEnergySubcritical_iff.mp hp with ⟨hN, hp2, _⟩
  obtain ⟨_, hrad_cd, _, hrad_pos, hrad_anti, _, _, _⟩ := subcritGroundState_raw_spec hp
  obtain ⟨hd0, hode⟩ := subcritGroundStateRad_deriv_zero_and_ode hp
  obtain ⟨hshoot, heq⟩ := TauCeti.radialGround_eq_radU hN hp2 hrad_cd hrad_pos hrad_anti hd0
    (fun r hr ↦ by linarith [hode r hr])
  obtain ⟨c₁, hc₁_pos, hlim_u, hlim_v⟩ :=
    TauCeti.tendsto_radU_yukawa_of_mem_shootGround hN hp2 hshoot
  obtain ⟨hten_u, _, _, _⟩ := TauCeti.radU_exp_decay_of_mem_shootGround hN hp2 hshoot
  refine ⟨hshoot.1, fun r hr ↦ by rw [(heq r hr.le).2]; exact (hshoot.2 r hr).2,
    hten_u.congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; exact ((heq r hr).1).symm),
    ⟨c₁, hc₁_pos,
      hlim_u.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; rw [(heq r hr).1]),
      hlim_v.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr; rw [(heq r hr).2])⟩⟩

end SubcriticalGroundStateEngine

/-! ### General-$d$ $L^2$-critical ground state ($d \ge 1$, $p = 1 + 4 / d$) -/

section CriticalGroundStateGeneralDim

/-- Canonical centered positive radial $L^2$-critical ground state $Q_d \in H^1(\mathbb{R}^d)$
solving $-Q_d + \Delta_{\mathbb{R}^d} Q_d + Q_d^{1 + 4/d} = 0$ for $d \ge 1$. -/
def critGroundState (d : ℕ) (hd : 1 ≤ d) : H₀¹(⊤Ω[d]) :=
  subcritGroundState d (2 + 4 / (d : ℝ)) (TauCeti.isEnergySubcritical_massCritical hd)
/-- Definitional equality for `Papers.arxiv_2608_15086.critGroundState`. -/
theorem critGroundState_def (d : ℕ) (hd : 1 ≤ d) :
    critGroundState d hd = (TauCeti.kwong_fixedFreq_uniqueness_proof
      (TauCeti.isEnergySubcritical_massCritical hd) zero_lt_one).choose := by rfl
/-- Canonical $C^2$ radial profile $Q_d(r)$ of `critGroundState d hd`. -/
def critGroundStateRad (d : ℕ) (hd : 1 ≤ d) : ℝ → ℝ :=
  subcritGroundStateRad d (2 + 4 / (d : ℝ)) (TauCeti.isEnergySubcritical_massCritical hd)
/-- Definitional equality for `Papers.arxiv_2608_15086.critGroundStateRad`. -/
theorem critGroundStateRad_def (d : ℕ) (hd : 1 ≤ d) :
    critGroundStateRad d hd = (TauCeti.kwong_fixedFreq_uniqueness_proof
      (TauCeti.isEnergySubcritical_massCritical hd) zero_lt_one).choose_spec.choose := by rfl
/-- Classical $C^2(\mathbb{R}^d)$ radial representative $x \mapsto Q_d(\|x\|)$ of
`critGroundState d hd`. -/
def critGroundStateFun (d : ℕ) (hd : 1 ≤ d) (x : ℝ^[d]) : ℝ := critGroundStateRad d hd ‖x‖
/-- Definitional equality for `Papers.arxiv_2608_15086.critGroundStateFun`. -/
theorem critGroundStateFun_def (d : ℕ) (hd : 1 ≤ d) :
    critGroundStateFun d hd = fun x : ℝ^[d] ↦ critGroundStateRad d hd ‖x‖ := by rfl
@[simp, grind =] theorem critGroundStateFun_apply (d : ℕ) (hd : 1 ≤ d) (x : ℝ^[d]) :
    critGroundStateFun d hd x = critGroundStateRad d hd ‖x‖ := by rfl
/-- `critGroundState d hd` is nonzero in $H^1(\mathbb{R}^d)$. -/
theorem critGroundState_ne_zero (d : ℕ) (hd : 1 ≤ d) : critGroundState d hd ≠ 0 := by
  exact (subcritGroundState_raw_spec (TauCeti.isEnergySubcritical_massCritical hd)).1
/-- The $L^2$ mass of `critGroundState d hd` is strictly positive. -/
theorem zkMass_critGroundState_pos (d : ℕ) (hd : 1 ≤ d) : 0 < zkMass (critGroundState d hd) :=
  zkMass_pos_iff.mpr (critGroundState_ne_zero d hd)
/-- `critGroundState d hd` solves $-\Delta Q_d + Q_d = |Q_d|^{4/d} Q_d$ weakly on $\mathbb{R}^d$. -/
theorem critGroundState_isAutonomousLimitSol (d : ℕ) (hd : 1 ≤ d) :
    TauCeti.IsAutonomousLimitSol (2 + 4 / (d : ℝ)) 1 (critGroundState d hd) := by
  exact (subcritGroundState_raw_spec (TauCeti.isEnergySubcritical_massCritical hd)).2.2.1
/-- `critGroundStateRad d hd` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_critGroundStateRad (d : ℕ) (hd : 1 ≤ d) :
    ContDiff ℝ 2 (critGroundStateRad d hd) := by
  exact (subcritGroundState_raw_spec (TauCeti.isEnergySubcritical_massCritical hd)).2.1
/-- `critGroundStateFun d hd` is $C^2$ on $\mathbb{R}^d$. -/
theorem contDiff_critGroundStateFun (d : ℕ) (hd : 1 ≤ d) :
    ContDiff ℝ 2 (critGroundStateFun d hd) := by
  exact (subcritGroundStateFun_c2_and_pde (TauCeti.isEnergySubcritical_massCritical hd)).1
/-- `critGroundStateRad d hd` is strictly positive on $[0, \infty)$. -/
theorem critGroundStateRad_pos (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    0 < critGroundStateRad d hd r := by
  exact (subcritGroundState_raw_spec (TauCeti.isEnergySubcritical_massCritical hd)).2.2.2.1 r hr
/-- `critGroundStateFun d hd` is strictly positive everywhere on $\mathbb{R}^d$. -/
theorem critGroundStateFun_pos (d : ℕ) (hd : 1 ≤ d) (x : ℝ^[d]) :
    0 < critGroundStateFun d hd x := by
  rw [critGroundStateFun_apply]; exact critGroundStateRad_pos d hd (norm_nonneg x)
/-- `critGroundStateRad d hd` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_critGroundStateRad (d : ℕ) (hd : 1 ≤ d) :
    StrictAntiOn (critGroundStateRad d hd) (Ici 0) := by
  exact (subcritGroundState_raw_spec (TauCeti.isEnergySubcritical_massCritical hd)).2.2.2.2.1
/-- At the origin, the radial ground-state profile satisfies $1 < Q_d(0)$. -/
theorem one_lt_critGroundStateRad_zero (d : ℕ) (hd : 1 ≤ d) : 1 < critGroundStateRad d hd 0 := by
  exact (subcritGroundStateRad_shoot_and_yukawa (TauCeti.isEnergySubcritical_massCritical hd)).1
@[simp, grind =] theorem deriv_critGroundStateRad_zero (d : ℕ) (hd : 1 ≤ d) :
    deriv (critGroundStateRad d hd) 0 = 0 := by
  exact (subcritGroundStateRad_deriv_zero_and_ode (TauCeti.isEnergySubcritical_massCritical hd)).1
/-- The radial derivative $Q_d'(r)$ is strictly negative for every $r > 0$. -/
theorem deriv_critGroundStateRad_neg (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    deriv (critGroundStateRad d hd) r < 0 := by
  exact (subcritGroundStateRad_shoot_and_yukawa
    (TauCeti.isEnergySubcritical_massCritical hd)).2.1 r hr
/-- `critGroundStateRad d hd r` tends to $0$ as $r \to \infty$. -/
theorem tendsto_critGroundStateRad_atTop (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (critGroundStateRad d hd) atTop (𝓝 0) := by
  exact (subcritGroundStateRad_shoot_and_yukawa
    (TauCeti.isEnergySubcritical_massCritical hd)).2.2.1
/-- Almost-everywhere agreement of `W1p.value (critGroundState d hd)` with
`critGroundStateFun d hd`. -/
theorem value_critGroundState_ae (d : ℕ) (hd : 1 ≤ d) :
    (TauCeti.W1p.value (critGroundState d hd : H¹(⊤Ω[d])) : ℝ^[d] → ℝ) =ᵐ[volume]
      critGroundStateFun d hd := by
  exact (subcritGroundState_raw_spec (TauCeti.isEnergySubcritical_massCritical hd)).2.2.2.2.2.1
/-- Almost-everywhere agreement of `W1p.gradient (critGroundState d hd)` with
`∇ (critGroundStateFun d hd)`. -/
theorem gradient_critGroundState_ae (d : ℕ) (hd : 1 ≤ d) :
    (TauCeti.W1p.gradient (critGroundState d hd : H¹(⊤Ω[d])) : ℝ^[d] → ℝ^[d]) =ᵐ[volume]
      ∇ (critGroundStateFun d hd) := by
  exact (subcritGroundStateFun_c2_and_pde (TauCeti.isEnergySubcritical_massCritical hd)).2.2.2.2
/-- Explicit radial gradient formula $\nabla Q_d(x) = (Q_d'(\|x\|) / \|x\|) x$ on $\mathbb{R}^d$. -/
theorem gradient_critGroundStateFun (d : ℕ) (hd : 1 ≤ d) (x : ℝ^[d]) :
    ∇ (critGroundStateFun d hd) x = (deriv (critGroundStateRad d hd) ‖x‖ / ‖x‖) • x := by
  exact subcritGroundStateFun_gradient_eq (TauCeti.isEnergySubcritical_massCritical hd) x
/-- Pointwise classical elliptic PDE $-Q_d(x) + \Delta Q_d(x) + Q_d(x)^{1 + 4/d} = 0$. -/
theorem critGroundStateFun_pde (d : ℕ) (hd : 1 ≤ d) (x : ℝ^[d]) :
    -critGroundStateFun d hd x + Δ (critGroundStateFun d hd) x +
      (critGroundStateFun d hd x) ^ (1 + 4 / (d : ℝ)) = 0 := by
  have hpde :=
    (subcritGroundStateFun_c2_and_pde (TauCeti.isEnergySubcritical_massCritical hd)).2.2.1 x
  change -Δ (critGroundStateFun d hd) x + critGroundStateFun d hd x =
    (critGroundStateFun d hd x) ^ (2 + 4 / (d : ℝ) - 1) at hpde
  rw [show 2 + 4 / (d : ℝ) - 1 = 1 + 4 / (d : ℝ) by ring] at hpde; linarith
/-- Radial ODE $Q_d''(r) + \frac{d - 1}{r} Q_d'(r) - Q_d(r) + Q_d(r)^{1 + 4/d} = 0$ for $r > 0$. -/
theorem critGroundStateRad_ode (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (critGroundStateRad d hd)) r +
      (((d : ℝ) - 1) / r) * deriv (critGroundStateRad d hd) r -
      critGroundStateRad d hd r + (critGroundStateRad d hd r) ^ (1 + 4 / (d : ℝ)) = 0 := by
  have hode :=
    (subcritGroundStateRad_deriv_zero_and_ode (TauCeti.isEnergySubcritical_massCritical hd)).2 r hr
  change deriv (deriv (critGroundStateRad d hd)) r +
      (((d : ℝ) - 1) / r) * deriv (critGroundStateRad d hd) r -
      critGroundStateRad d hd r + (critGroundStateRad d hd r) ^ (2 + 4 / (d : ℝ) - 1) = 0 at hode
  rwa [show 2 + 4 / (d : ℝ) - 1 = 1 + 4 / (d : ℝ) by ring] at hode
/-- Kwong orbital uniqueness for $L^2$-critical ground states up to spatial translation. -/
theorem critGroundState_unique_pos_translate (d : ℕ) (hd : 1 ≤ d) {v : H₀¹(⊤Ω[d])}
    (hv_ne : v ≠ 0) (hv_nn : ∀ᵐ x : ℝ^[d], 0 ≤ TauCeti.W1p.value (v : H¹(⊤Ω[d])) x)
    (hv_sol : TauCeti.IsAutonomousLimitSol (2 + 4 / (d : ℝ)) 1 v) :
    ∃ y : ℝ^[d], v = TauCeti.W1p0.translateUniv y (critGroundState d hd) := by
  exact (subcritGroundState_raw_spec (TauCeti.isEnergySubcritical_massCritical hd)).2.2.2.2.2.2.1
    v hv_ne hv_nn hv_sol
/-- Exact Yukawa asymptotics for `critGroundStateRad d hd` and its derivative as $r \to \infty$. -/
theorem critGroundStateRad_yukawa_asymptotics (d : ℕ) (hd : 1 ≤ d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      Tendsto (fun r : ℝ ↦ critGroundStateRad d hd r * Real.exp r * r ^ (((d : ℝ) - 1) / 2))
        atTop (𝓝 c₁) ∧
      Tendsto
        (fun r : ℝ ↦ deriv (critGroundStateRad d hd) r * Real.exp r * r ^ (((d : ℝ) - 1) / 2))
        atTop (𝓝 (-c₁)) := by
  exact (subcritGroundStateRad_shoot_and_yukawa
    (TauCeti.isEnergySubcritical_massCritical hd)).2.2.2
/-- `critGroundState d hd` has the exact same $L^2(\mathbb{R}^d)$ norm as
`TauCeti.weinsteinGroundState d hd`. -/
theorem critGroundState_norm_eq_weinsteinGroundState (d : ℕ) (hd : 1 ≤ d) :
    ‖TauCeti.W1p.value (critGroundState d hd : H¹(⊤Ω[d]))‖ =
      ‖TauCeti.W1p.value (TauCeti.weinsteinGroundState d hd : H¹(⊤Ω[d]))‖ := by
  obtain ⟨y, hy⟩ := critGroundState_unique_pos_translate d hd
    (TauCeti.weinsteinGroundState_ne_zero hd) (TauCeti.weinsteinGroundState_ae_nonneg hd)
    (TauCeti.weinsteinGroundState_isAutonomousLimitSol hd)
  rw [hy, TauCeti.W1p0.norm_value_translateUniv]

end CriticalGroundStateGeneralDim

/-! ### 3D critical ground state ($p = 7 / 3$) and general-$p$ 3D ground state ($1 < p < 5$) -/

section ThreeDimGroundStates

/-- Centered positive radial ground state $Q \in H^1(\mathbb{R}^3)$ solving
$-Q + \Delta_{\mathbb{R}^3} Q + Q^{7/3} = 0$. -/
def groundState3D : H₀¹(⊤Ω[3]) := critGroundState 3 (by decide)
/-- Definitional equality for `Papers.arxiv_2608_15086.groundState3D`. -/
theorem groundState3D_def : groundState3D = critGroundState 3 (by decide) := by rfl
/-- Canonical $C^2$ radial profile $Q(r)$ of `groundState3D`. -/
def groundState3DRad : ℝ → ℝ := critGroundStateRad 3 (by decide)
/-- Definitional equality for `Papers.arxiv_2608_15086.groundState3DRad`. -/
theorem groundState3DRad_def : groundState3DRad = critGroundStateRad 3 (by decide) := by rfl
/-- Classical $C^2(\mathbb{R}^3)$ radial representative $X \mapsto Q(\|X\|)$ of `groundState3D`. -/
def groundState3DFun : ℝ^[3] → ℝ := critGroundStateFun 3 (by decide)
/-- Definitional equality for `Papers.arxiv_2608_15086.groundState3DFun`. -/
theorem groundState3DFun_def : groundState3DFun = critGroundStateFun 3 (by decide) := by rfl
@[simp, grind =] theorem groundState3DFun_apply (x : ℝ^[3]) :
    groundState3DFun x = groundState3DRad ‖x‖ := by rfl
/-- `groundState3D` is nonzero in $H^1(\mathbb{R}^3)$. -/
theorem groundState3D_ne_zero : groundState3D ≠ 0 := by exact critGroundState_ne_zero 3 (by decide)
/-- The mass $M[Q]$ of the 3D critical ground state is strictly positive. -/
theorem zkMass_groundState3D_pos : 0 < zkMass groundState3D :=
  zkMass_pos_iff.mpr groundState3D_ne_zero
/-- `groundState3DRad` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_groundState3DRad : ContDiff ℝ 2 groundState3DRad := by
  exact contDiff_critGroundStateRad 3 (by decide)
/-- `groundState3DFun` is $C^2$ on $\mathbb{R}^3$. -/
theorem contDiff_groundState3DFun : ContDiff ℝ 2 groundState3DFun := by
  exact contDiff_critGroundStateFun 3 (by decide)
/-- `groundState3DRad r > 0` for all $r \ge 0$. -/
theorem groundState3DRad_pos {r : ℝ} (hr : 0 ≤ r) : 0 < groundState3DRad r := by
  exact critGroundStateRad_pos 3 (by decide) hr
/-- `groundState3DFun x > 0` for all $x \in \mathbb{R}^3$. -/
theorem groundState3DFun_pos (x : ℝ^[3]) : 0 < groundState3DFun x := by
  exact critGroundStateFun_pos 3 (by decide) x
/-- `groundState3DRad` is strictly decreasing on $[0, \infty)$. -/
theorem strictAntiOn_groundState3DRad : StrictAntiOn groundState3DRad (Ici 0) := by
  exact strictAntiOn_critGroundStateRad 3 (by decide)
/-- At the origin, $1 < Q_{\mathrm{rad}}(0)$. -/
theorem one_lt_groundState3DRad_zero : 1 < groundState3DRad 0 := by
  exact one_lt_critGroundStateRad_zero 3 (by decide)
/-- At the origin in $\mathbb{R}^3$, $1 < Q(0)$. -/
theorem one_lt_groundState3DFun_zero : 1 < groundState3DFun 0 := by
  rw [groundState3DFun_apply, norm_zero]; exact one_lt_groundState3DRad_zero
@[simp, grind =] theorem deriv_groundState3DRad_zero : deriv groundState3DRad 0 = 0 := by
  exact deriv_critGroundStateRad_zero 3 (by decide)
/-- Strict negativity $\partial_r Q(r) < 0$ for every $r > 0$. -/
theorem deriv_groundState3DRad_neg {r : ℝ} (hr : 0 < r) : deriv groundState3DRad r < 0 := by
  exact deriv_critGroundStateRad_neg 3 (by decide) hr
/-- `groundState3DRad r` decays to $0$ as $r \to \infty$. -/
theorem tendsto_groundState3DRad_atTop : Tendsto groundState3DRad atTop (𝓝 0) := by
  exact tendsto_critGroundStateRad_atTop 3 (by decide)
/-- Almost-everywhere agreement of `W1p.value groundState3D` with `groundState3DFun`. -/
theorem value_groundState3D_ae :
    (TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume] groundState3DFun := by
  exact value_critGroundState_ae 3 (by decide)
/-- Almost-everywhere agreement of `W1p.gradient groundState3D` with `∇ groundState3DFun`. -/
theorem gradient_groundState3D_ae :
    (TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3])) : ℝ^[3] → ℝ^[3]) =ᵐ[volume]
      ∇ groundState3DFun := by exact gradient_critGroundState_ae 3 (by decide)
/-- Radial gradient formula $\nabla Q(X) = (Q'(\|X\|) / \|X\|) X$ on $\mathbb{R}^3$. -/
theorem gradient_groundState3DFun (x : ℝ^[3]) :
    ∇ groundState3DFun x = (deriv groundState3DRad ‖x‖ / ‖x‖) • x := by
  exact gradient_critGroundStateFun 3 (by decide) x
/-- Pointwise 3D critical ground-state equation
$-Q(X) + \Delta_{\mathbb{R}^3} Q(X) + Q(X)^{7/3} = 0$ on $\mathbb{R}^3$. -/
theorem groundState3DFun_pde (x : ℝ^[3]) :
    -groundState3DFun x + Δ groundState3DFun x + (groundState3DFun x) ^ (7 / 3 : ℝ) = 0 := by
  have hpde := critGroundStateFun_pde 3 (by decide) x
  change -groundState3DFun x + Δ groundState3DFun x +
    (groundState3DFun x) ^ ((1 : ℝ) + 4 / (3 : ℕ)) = 0 at hpde
  rwa [show (1 : ℝ) + 4 / (3 : ℕ) = 7 / 3 by norm_num] at hpde
/-- Radial ODE $Q''(r) + \frac{2}{r} Q'(r) - Q(r) + Q(r)^{7/3} = 0$ for $r > 0$. -/
theorem groundState3DRad_ode {r : ℝ} (hr : 0 < r) :
    deriv (deriv groundState3DRad) r + (2 / r) * deriv groundState3DRad r -
      groundState3DRad r + (groundState3DRad r) ^ (7 / 3 : ℝ) = 0 := by
  have hode := critGroundStateRad_ode 3 (by decide) hr
  change deriv (deriv groundState3DRad) r + (((3 : ℕ) : ℝ) - 1) / r * deriv groundState3DRad r -
    groundState3DRad r + (groundState3DRad r) ^ ((1 : ℝ) + 4 / (3 : ℕ)) = 0 at hode
  rwa [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num,
    show (1 : ℝ) + 4 / (3 : ℕ) = 7 / 3 by norm_num] at hode
/-- Orbital uniqueness of `groundState3D` up to spatial translation. -/
theorem groundState3D_unique_pos_translate {v : H₀¹(⊤Ω[3])} (hv_ne : v ≠ 0)
    (hv_nn : ∀ᵐ x : ℝ^[3], 0 ≤ TauCeti.W1p.value (v : H¹(⊤Ω[3])) x)
    (hv_sol : TauCeti.IsAutonomousLimitSol (10 / 3 : ℝ) 1 v) :
    ∃ y : ℝ^[3], v = TauCeti.W1p0.translateUniv y groundState3D := by
  have hv_sol' : TauCeti.IsAutonomousLimitSol (2 + 4 / (3 : ℕ)) 1 v :=
    (congrArg (fun q : ℝ ↦ TauCeti.IsAutonomousLimitSol q 1 v) (by norm_num)).mp hv_sol
  exact critGroundState_unique_pos_translate 3 (by decide) hv_ne hv_nn hv_sol'

/-- In dimension $3$, for $1 < p < 5$, the variational exponent $p + 1$ is energy-subcritical. -/
theorem isEnergySubcritical_three_add_one {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    TauCeti.IsEnergySubcritical 3 (p + 1) := by
  rw [TauCeti.isEnergySubcritical_iff, TauCeti.sobolevCriticalExp_def]
  exact ⟨by decide, by linarith, fun _ ↦ by norm_num; linarith⟩
/-- Canonical centered positive radial 3D ground state $Q \in H^1(\mathbb{R}^3)$ solving
$\Delta_{\mathbb{R}^3} Q - Q + Q^p = 0$ for $1 < p < 5$. -/
def groundState3DPow (p : ℝ) (hp1 : 1 < p) (hp5 : p < 5) : H₀¹(⊤Ω[3]) :=
  subcritGroundState 3 (p + 1) (isEnergySubcritical_three_add_one hp1 hp5)
/-- Definitional equality for `Papers.arxiv_2608_15086.groundState3DPow`. -/
theorem groundState3DPow_def (p : ℝ) (hp1 : 1 < p) (hp5 : p < 5) :
    groundState3DPow p hp1 hp5 = (TauCeti.kwong_fixedFreq_uniqueness_proof
      (isEnergySubcritical_three_add_one hp1 hp5) zero_lt_one).choose := by rfl
/-- Canonical $C^2$ radial profile $Q(r)$ of `groundState3DPow p hp1 hp5`. -/
def groundState3DPowRad (p : ℝ) (hp1 : 1 < p) (hp5 : p < 5) : ℝ → ℝ :=
  subcritGroundStateRad 3 (p + 1) (isEnergySubcritical_three_add_one hp1 hp5)
/-- Definitional equality for `Papers.arxiv_2608_15086.groundState3DPowRad`. -/
theorem groundState3DPowRad_def (p : ℝ) (hp1 : 1 < p) (hp5 : p < 5) :
    groundState3DPowRad p hp1 hp5 = (TauCeti.kwong_fixedFreq_uniqueness_proof
      (isEnergySubcritical_three_add_one hp1 hp5) zero_lt_one).choose_spec.choose := by rfl
/-- Classical $C^2(\mathbb{R}^3)$ radial representative $X \mapsto Q(\|X\|)$ of
`groundState3DPow p hp1 hp5`. -/
def groundState3DPowFun (p : ℝ) (hp1 : 1 < p) (hp5 : p < 5) (x : ℝ^[3]) : ℝ :=
  groundState3DPowRad p hp1 hp5 ‖x‖
/-- Definitional equality for `Papers.arxiv_2608_15086.groundState3DPowFun`. -/
theorem groundState3DPowFun_def (p : ℝ) (hp1 : 1 < p) (hp5 : p < 5) :
    groundState3DPowFun p hp1 hp5 = fun x : ℝ^[3] ↦ groundState3DPowRad p hp1 hp5 ‖x‖ := by rfl
@[simp, grind =] theorem groundState3DPowFun_apply (p : ℝ) (hp1 : 1 < p) (hp5 : p < 5) (x : ℝ^[3]) :
    groundState3DPowFun p hp1 hp5 x = groundState3DPowRad p hp1 hp5 ‖x‖ := by rfl
/-- At $p = 7 / 3$, `groundState3D` coincides with `groundState3DPow (7 / 3)`. -/
theorem groundState3D_eq_groundState3DPow (hp1 : (1 : ℝ) < 7 / 3) (hp5 : (7 / 3 : ℝ) < 5) :
    groundState3D = groundState3DPow (7 / 3) hp1 hp5 := by
  exact (subcritGroundState_congr (TauCeti.isEnergySubcritical_massCritical (by decide))
    (isEnergySubcritical_three_add_one hp1 hp5) (by norm_num)).1
/-- At $p = 7 / 3$, `groundState3DRad` coincides with `groundState3DPowRad (7 / 3)`. -/
theorem groundState3DRad_eq_groundState3DPowRad (hp1 : (1 : ℝ) < 7 / 3) (hp5 : (7 / 3 : ℝ) < 5) :
    groundState3DRad = groundState3DPowRad (7 / 3) hp1 hp5 := by
  exact (subcritGroundState_congr (TauCeti.isEnergySubcritical_massCritical (by decide))
    (isEnergySubcritical_three_add_one hp1 hp5) (by norm_num)).2
/-- At $p = 7 / 3$, `groundState3DFun` coincides with `groundState3DPowFun (7 / 3)`. -/
theorem groundState3DFun_eq_groundState3DPowFun (hp1 : (1 : ℝ) < 7 / 3) (hp5 : (7 / 3 : ℝ) < 5) :
    groundState3DFun = groundState3DPowFun (7 / 3) hp1 hp5 := by
  ext x; rw [groundState3DFun_apply, groundState3DPowFun_apply,
    groundState3DRad_eq_groundState3DPowRad hp1 hp5]
/-- `groundState3DPow p hp1 hp5` is nonzero in $H^1(\mathbb{R}^3)$. -/
theorem groundState3DPow_ne_zero {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    groundState3DPow p hp1 hp5 ≠ 0 := by
  exact (subcritGroundState_raw_spec (isEnergySubcritical_three_add_one hp1 hp5)).1
/-- The mass $M[Q]$ of `groundState3DPow p hp1 hp5` is strictly positive. -/
theorem zkMass_groundState3DPow_pos {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    0 < zkMass (groundState3DPow p hp1 hp5) := zkMass_pos_iff.mpr (groundState3DPow_ne_zero hp1 hp5)
/-- `groundState3DPow p hp1 hp5` solves $-\Delta Q + Q = |Q|^{p-1} Q$ weakly on $\mathbb{R}^3$. -/
theorem groundState3DPow_isAutonomousLimitSol {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    TauCeti.IsAutonomousLimitSol (p + 1) 1 (groundState3DPow p hp1 hp5) := by
  exact (subcritGroundState_raw_spec (isEnergySubcritical_three_add_one hp1 hp5)).2.2.1
/-- `groundState3DPowRad p hp1 hp5` is $C^2$ on $\mathbb{R}$. -/
theorem contDiff_groundState3DPowRad {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    ContDiff ℝ 2 (groundState3DPowRad p hp1 hp5) := by
  exact (subcritGroundState_raw_spec (isEnergySubcritical_three_add_one hp1 hp5)).2.1
/-- `groundState3DPowFun p hp1 hp5` is $C^2$ on $\mathbb{R}^3$. -/
theorem contDiff_groundState3DPowFun {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    ContDiff ℝ 2 (groundState3DPowFun p hp1 hp5) := by
  exact (subcritGroundStateFun_c2_and_pde (isEnergySubcritical_three_add_one hp1 hp5)).1
/-- Strict positivity $Q(r) > 0$ for all $r \ge 0$ (`groundState3DPowRad`). -/
theorem groundState3DPowRad_pos {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) {r : ℝ} (hr : 0 ≤ r) :
    0 < groundState3DPowRad p hp1 hp5 r := by
  exact (subcritGroundState_raw_spec (isEnergySubcritical_three_add_one hp1 hp5)).2.2.2.1 r hr
/-- Strict positivity $Q(X) > 0$ for all $X \in \mathbb{R}^3$ (`groundState3DPowFun`). -/
theorem groundState3DPowFun_pos {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) (x : ℝ^[3]) :
    0 < groundState3DPowFun p hp1 hp5 x := by
  rw [groundState3DPowFun_apply]; exact groundState3DPowRad_pos hp1 hp5 (norm_nonneg x)
/-- Strict radial decay of `groundState3DPowRad p hp1 hp5` on $[0, \infty)$. -/
theorem strictAntiOn_groundState3DPowRad {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    StrictAntiOn (groundState3DPowRad p hp1 hp5) (Ici 0) := by
  exact (subcritGroundState_raw_spec (isEnergySubcritical_three_add_one hp1 hp5)).2.2.2.2.1
/-- At the origin, $1 < Q(0)$ for `groundState3DPowRad`. -/
theorem one_lt_groundState3DPowRad_zero {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    1 < groundState3DPowRad p hp1 hp5 0 := by
  exact (subcritGroundStateRad_shoot_and_yukawa (isEnergySubcritical_three_add_one hp1 hp5)).1
@[simp, grind =] theorem deriv_groundState3DPowRad_zero {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    deriv (groundState3DPowRad p hp1 hp5) 0 = 0 := by
  exact (subcritGroundStateRad_deriv_zero_and_ode (isEnergySubcritical_three_add_one hp1 hp5)).1
/-- Strict negativity $Q'(r) < 0$ for all $r > 0$ (`groundState3DPowRad`). -/
theorem deriv_groundState3DPowRad_neg {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) {r : ℝ} (hr : 0 < r) :
    deriv (groundState3DPowRad p hp1 hp5) r < 0 := by
  exact (subcritGroundStateRad_shoot_and_yukawa
    (isEnergySubcritical_three_add_one hp1 hp5)).2.1 r hr
/-- Decay $Q(r) \to 0$ as $r \to \infty$ (`groundState3DPowRad`). -/
theorem tendsto_groundState3DPowRad_atTop {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    Tendsto (groundState3DPowRad p hp1 hp5) atTop (𝓝 0) := by
  exact (subcritGroundStateRad_shoot_and_yukawa
    (isEnergySubcritical_three_add_one hp1 hp5)).2.2.1
/-- Almost-everywhere agreement of `W1p.value (groundState3DPow p hp1 hp5)` with
`groundState3DPowFun p hp1 hp5`. -/
theorem value_groundState3DPow_ae {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    (TauCeti.W1p.value (groundState3DPow p hp1 hp5 : H¹(⊤Ω[3])) : ℝ^[3] → ℝ) =ᵐ[volume]
      groundState3DPowFun p hp1 hp5 := by
  exact (subcritGroundState_raw_spec (isEnergySubcritical_three_add_one hp1 hp5)).2.2.2.2.2.1
/-- Almost-everywhere agreement of `W1p.gradient (groundState3DPow p hp1 hp5)` with
`∇ (groundState3DPowFun p hp1 hp5)`. -/
theorem gradient_groundState3DPow_ae {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    (TauCeti.W1p.gradient (groundState3DPow p hp1 hp5 : H¹(⊤Ω[3])) : ℝ^[3] → ℝ^[3]) =ᵐ[volume]
      ∇ (groundState3DPowFun p hp1 hp5) := by
  exact (subcritGroundStateFun_c2_and_pde (isEnergySubcritical_three_add_one hp1 hp5)).2.2.2.2
/-- Pointwise classical 3D ground-state PDE
$\Delta_{\mathbb{R}^3} Q(X) - Q(X) + Q(X)^p = 0$ for $1 < p < 5$. -/
theorem groundState3DPowFun_pde {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) (x : ℝ^[3]) :
    Δ (groundState3DPowFun p hp1 hp5) x - groundState3DPowFun p hp1 hp5 x +
      (groundState3DPowFun p hp1 hp5 x) ^ p = 0 := by
  have hpde :=
    (subcritGroundStateFun_c2_and_pde (isEnergySubcritical_three_add_one hp1 hp5)).2.2.1 x
  change -Δ (groundState3DPowFun p hp1 hp5) x + groundState3DPowFun p hp1 hp5 x =
    (groundState3DPowFun p hp1 hp5 x) ^ (p + 1 - 1) at hpde
  rw [add_sub_cancel_right] at hpde; linarith
/-- Radial ODE $Q''(r) + \frac{2}{r} Q'(r) - Q(r) + Q(r)^p = 0$ for $1 < p < 5$ and $r > 0$. -/
theorem groundState3DPowRad_ode {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (groundState3DPowRad p hp1 hp5)) r +
      (2 / r) * deriv (groundState3DPowRad p hp1 hp5) r -
      groundState3DPowRad p hp1 hp5 r + (groundState3DPowRad p hp1 hp5 r) ^ p = 0 := by
  have hode :=
    (subcritGroundStateRad_deriv_zero_and_ode (isEnergySubcritical_three_add_one hp1 hp5)).2 r hr
  change deriv (deriv (groundState3DPowRad p hp1 hp5)) r +
      (((3 : ℕ) : ℝ) - 1) / r * deriv (groundState3DPowRad p hp1 hp5) r -
      groundState3DPowRad p hp1 hp5 r + (groundState3DPowRad p hp1 hp5 r) ^ (p + 1 - 1) = 0 at hode
  rwa [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, add_sub_cancel_right] at hode
/-- Exact leading Yukawa limits $Q(r) e^r r \to c_1$ and $Q'(r) e^r r \to -c_1$ ($c_1 > 0$) for
`groundState3DPowRad p hp1 hp5`. -/
theorem groundState3DPowRad_yukawa_asymptotics {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      Tendsto (fun r : ℝ ↦ groundState3DPowRad p hp1 hp5 r * Real.exp r * r) atTop (𝓝 c₁) ∧
      Tendsto (fun r : ℝ ↦ deriv (groundState3DPowRad p hp1 hp5) r * Real.exp r * r)
        atTop (𝓝 (-c₁)) := by
  obtain ⟨c₁, hc₁, h1, h2⟩ :=
    (subcritGroundStateRad_shoot_and_yukawa (isEnergySubcritical_three_add_one hp1 hp5)).2.2.2
  change Tendsto (fun r : ℝ ↦ groundState3DPowRad p hp1 hp5 r * Real.exp r *
    r ^ ((((3 : ℕ) : ℝ) - 1) / 2)) atTop (𝓝 c₁) at h1
  change Tendsto (fun r : ℝ ↦ deriv (groundState3DPowRad p hp1 hp5) r * Real.exp r *
    r ^ ((((3 : ℕ) : ℝ) - 1) / 2)) atTop (𝓝 (-c₁)) at h2
  rw [show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num] at h1 h2
  exact ⟨c₁, hc₁,
    h1.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r _; rw [Real.rpow_one]),
    h2.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with r _; rw [Real.rpow_one])⟩
/-- Exact leading Yukawa limits $Q(r) e^r r \to c_1$ and $Q'(r) e^r r \to -c_1$ ($c_1 > 0$) for
`groundState3DRad`. -/
theorem groundState3DRad_yukawa_asymptotics :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      Tendsto (fun r : ℝ ↦ groundState3DRad r * Real.exp r * r) atTop (𝓝 c₁) ∧
      Tendsto (fun r : ℝ ↦ deriv groundState3DRad r * Real.exp r * r) atTop (𝓝 (-c₁)) := by
  rw [groundState3DRad_eq_groundState3DPowRad (by norm_num) (by norm_num)]
  exact groundState3DPowRad_yukawa_asymptotics (by norm_num) (by norm_num)

end ThreeDimGroundStates

/-! ### 3D Yukawa expansion and truncated-domain Robin boundary condition -/

section YukawaAndRobin3D

private lemma exp_neg_mul_tendsto_zero_pow {a : ℝ} (ha : 0 < a) (m : ℕ) :
    Tendsto (fun r : ℝ ↦ r ^ m * Real.exp (-a * r)) atTop (𝓝 0) := by
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
    (tendsto_id.const_mul_atTop ha)).const_mul (a ^ m)⁻¹
  rw [mul_zero] at h2
  exact h2.congr fun r ↦ by
    simp only [Function.comp_apply, id_eq, mul_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos ha m).ne', one_mul, neg_mul]

private lemma sub_lim_le_of_deriv_le_exp {R₀ M a L : ℝ} (ha : 0 < a)
    {F F' : ℝ → ℝ} (hF_d : ∀ s : ℝ, R₀ ≤ s → HasDerivAt F (F' s) s)
    (hF'_le : ∀ s : ℝ, R₀ ≤ s → F' s ≤ M * Real.exp (-a * s))
    (hF_lim : Tendsto F atTop (𝓝 L)) {r : ℝ} (hr : R₀ ≤ r) :
    L - F r ≤ (M / a) * Real.exp (-a * r) := by
  let G : ℝ → ℝ := fun s ↦ F s + (M / a) * Real.exp (-a * s)
  have hGd : ∀ s : ℝ, R₀ ≤ s → HasDerivAt G (F' s + -M * Real.exp (-a * s)) s := fun s hs ↦
    (hF_d s hs).add (((((hasDerivAt_id' s).const_mul (-a)).exp).const_mul (M / a)).congr_deriv
      (by field_simp [ha.ne']))
  have hG_anti : AntitoneOn G (Ici R₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici R₀)
      (fun s hs ↦ (hGd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rw [interior_Ici] at hs; exact (hGd s hs.le).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [interior_Ici] at hs; rw [(hGd s hs.le).deriv]; linarith [hF'_le s hs.le])
  have hexp_lim : Tendsto (fun s : ℝ ↦ (M / a) * Real.exp (-a * s)) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul, mul_zero] using
      (exp_neg_mul_tendsto_zero_pow ha 0).const_mul (M / a)
  have hge : L ≤ G r := le_of_tendsto (by simpa only [add_zero] using hF_lim.add hexp_lim)
    (by filter_upwards [eventually_ge_atTop r] with s hs; exact hG_anti hr (hr.trans hs) hs)
  dsimp only [G] at hge; linarith

private lemma abs_sub_lim_le_of_abs_deriv_le_exp {R₀ M a L : ℝ} (ha : 0 < a)
    {F F' : ℝ → ℝ} (hF_d : ∀ s : ℝ, R₀ ≤ s → HasDerivAt F (F' s) s)
    (hF'_bd : ∀ s : ℝ, R₀ ≤ s → |F' s| ≤ M * Real.exp (-a * s))
    (hF_lim : Tendsto F atTop (𝓝 L)) :
    ∀ r : ℝ, R₀ ≤ r → |F r - L| ≤ (M / a) * Real.exp (-a * r) := fun r hr ↦ by
  have hlo := sub_lim_le_of_deriv_le_exp ha hF_d (fun s hs ↦ (abs_le.mp (hF'_bd s hs)).2) hF_lim hr
  have hhi := sub_lim_le_of_deriv_le_exp (M := M) ha (fun s hs ↦ (hF_d s hs).neg)
    (fun s hs ↦ by linarith [(abs_le.mp (hF'_bd s hs)).1]) hF_lim.neg hr
  change -L - -F r ≤ (M / a) * Real.exp (-a * r) at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In dimension $3$, $w(r) = r Q(r)$ satisfies $w''(r) - w(r) = -r Q(r)^p$ for all $r > 0$,
with integrating-factor derivatives
$\frac{d}{dr}\bigl(e^{-r} (w'(r) + w(r))\bigr) = -e^{-r} r Q(r)^p$ and
$\frac{d}{dr}\bigl(e^r (w(r) - w'(r))\bigr) = e^r r Q(r)^p$. -/
theorem mul_groundState3DPowRad_ode {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) {r : ℝ} (hr : 0 < r) :
    let Q := groundState3DPowRad p hp1 hp5; let w : ℝ → ℝ := fun s ↦ s * Q s
    deriv w r = Q r + r * deriv Q r ∧ deriv (deriv w) r - w r = -r * (Q r) ^ p ∧
    HasDerivAt (fun s ↦ Real.exp (-s) * (deriv w s + w s)) (-Real.exp (-r) * r * (Q r) ^ p) r ∧
    HasDerivAt (fun s ↦ Real.exp s * (w s - deriv w s)) (Real.exp r * r * (Q r) ^ p) r := by
  intro Q w
  have hQ_c2 : ContDiff ℝ 2 Q := contDiff_groundState3DPowRad hp1 hp5
  have hdQ_c1 : ContDiff ℝ 1 (deriv Q) := (contDiff_succ_iff_deriv.mp hQ_c2).2.2
  have hw_d1 : ∀ s : ℝ, HasDerivAt w (Q s + s * deriv Q s) s := fun s ↦
    ((hasDerivAt_id' s).mul ((hQ_c2.differentiable (by norm_num) s).hasDerivAt)).congr_deriv
      (by ring)
  have hw_d2 : HasDerivAt (deriv w) (2 * deriv Q r + r * deriv (deriv Q) r) r := by
    rw [show deriv w = fun s ↦ Q s + s * deriv Q s from funext fun s ↦ (hw_d1 s).deriv]
    have h2 : HasDerivAt (fun s ↦ s * deriv Q s) (deriv Q r + r * deriv (deriv Q) r) r :=
      ((hasDerivAt_id' r).mul ((hdQ_c1.differentiable one_ne_zero r).hasDerivAt)).congr_deriv
        (by ring)
    exact ((hQ_c2.differentiable (by norm_num) r).hasDerivAt.add h2).congr_deriv (by ring)
  have hw2_sub : 2 * deriv Q r + r * deriv (deriv Q) r - w r = -r * (Q r) ^ p := by
    dsimp only [w]
    have hr_mul := congrArg (r * ·) (groundState3DPowRad_ode hp1 hp5 hr)
    have hsimp : r * ((2 / r) * deriv Q r) = 2 * deriv Q r := by field_simp [hr.ne']
    nlinarith [hr_mul, hsimp]
  have hf1 : HasDerivAt (fun s ↦ Real.exp (-s) * (deriv w s + w s))
      (-Real.exp (-r) * r * (Q r) ^ p) r := by
    refine (((hasDerivAt_id' r).neg.exp).mul (hw_d2.add (hw_d1 r))).congr_deriv ?_
    dsimp only [Pi.add_apply]; rw [(hw_d1 r).deriv]; linear_combination Real.exp (-r) * hw2_sub
  have hf2 : HasDerivAt (fun s ↦ Real.exp s * (w s - deriv w s))
      (Real.exp r * r * (Q r) ^ p) r := by
    refine ((Real.hasDerivAt_exp r).mul ((hw_d1 r).sub hw_d2)).congr_deriv ?_
    dsimp only [Pi.sub_apply]; rw [(hw_d1 r).deriv]; linear_combination -Real.exp r * hw2_sub
  exact ⟨(hw_d1 r).deriv, by rw [hw_d2.deriv]; exact hw2_sub, hf1, hf2⟩

private lemma groundState3DPowRad_yukawa_remainder_bounds {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    ∃ (c R K : ℝ), 0 < c ∧ 1 ≤ R ∧
      ∀ r : ℝ, R ≤ r →
        |groundState3DPowRad p hp1 hp5 r - c * Real.exp (-r) / r| ≤
          K * (Real.exp (-r) / r ^ 2) ∧
        |deriv (groundState3DPowRad p hp1 hp5) r +
            (1 + 1 / r) * groundState3DPowRad p hp1 hp5 r| ≤
          (2 * K / c) * (groundState3DPowRad p hp1 hp5 r / r ^ 2) := by
  let Q := groundState3DPowRad p hp1 hp5; let w : ℝ → ℝ := fun s ↦ s * Q s
  obtain ⟨c, hc_pos, hlim_Q, hlim_dQ⟩ := groundState3DPowRad_yukawa_asymptotics hp1 hp5
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hlim_Q.eventually
    (Ioo_mem_nhds (by linarith : c / 2 < c) (by linarith : c < 2 * c)))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    ((exp_neg_mul_tendsto_zero_pow (sub_pos.mpr hp1) 2).eventually (Iio_mem_nhds zero_lt_one))
  set R₀ : ℝ := max (max 1 R₁) R₂
  have hR₀_ge1 : 1 ≤ R₀ := (le_max_left 1 R₁).trans (le_max_left _ R₂)
  have hQ_bd : ∀ r : ℝ, R₀ ≤ r →
      (c / 2) * Real.exp (-r) / r ≤ Q r ∧ Q r ≤ (2 * c) * Real.exp (-r) / r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR₀_ge1.trans hr)
    have hb := hR₁ r (((le_max_right 1 R₁).trans (le_max_left _ R₂)).trans hr)
    have hident : Q r * Real.exp r * r * (Real.exp r)⁻¹ = Q r * r := by
      rw [mul_right_comm (Q r) (Real.exp r) r, mul_assoc,
        mul_inv_cancel₀ (Real.exp_pos r).ne', mul_one]
    exact ⟨(div_le_iff₀ hr_pos).mpr (Real.exp_neg r ▸ hident ▸
        mul_le_mul_of_nonneg_right hb.1.le (inv_nonneg.mpr (Real.exp_pos r).le)),
      (le_div_iff₀ hr_pos).mpr (Real.exp_neg r ▸ hident ▸
        mul_le_mul_of_nonneg_right hb.2.le (inv_nonneg.mpr (Real.exp_pos r).le))⟩
  have hlim_ew : Tendsto (fun r : ℝ ↦ Real.exp r * w r) atTop (𝓝 c) :=
    hlim_Q.congr fun r ↦ by dsimp only [w]; ring
  have hlim_edw : Tendsto (fun r : ℝ ↦ Real.exp r * deriv w r) atTop (𝓝 (-c)) := by
    have hQe : Tendsto (fun r : ℝ ↦ (Q r * Real.exp r * r) / r) atTop (𝓝 0) :=
      (hlim_Q.div_atTop tendsto_id).congr fun _ ↦ rfl
    have hsum := hQe.add hlim_dQ; rw [zero_add] at hsum
    exact hsum.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [(mul_groundState3DPowRad_ode hp1 hp5 hr).1]; field_simp [hr.ne']; ring)
  let U : ℝ → ℝ := fun s ↦ Real.exp (-s) * (deriv w s + w s)
  let V : ℝ → ℝ := fun s ↦ Real.exp s * (w s - deriv w s)
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have hexp2 : Tendsto (fun r : ℝ ↦ Real.exp (-2 * r)) atTop (𝓝 0) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)).congr
        fun r ↦ by simp only [Function.comp_apply, id_eq, neg_mul]
    have h1 := hexp2.mul (hlim_edw.add hlim_ew); rw [zero_mul] at h1
    exact h1.congr fun r ↦ by
      have hexp : Real.exp (-2 * r) * Real.exp r = Real.exp (-r) := by
        rw [← Real.exp_add]; congr 1; ring
      dsimp only [U]
      calc Real.exp (-2 * r) * (Real.exp r * deriv w r + Real.exp r * w r)
          = (Real.exp (-2 * r) * Real.exp r) * (deriv w r + w r) := by ring
        _ = Real.exp (-r) * (deriv w r + w r) := by rw [hexp]
  have hV_lim : Tendsto V atTop (𝓝 (2 * c)) := by
    have hsub := hlim_ew.sub hlim_edw; rw [show c - -c = 2 * c by ring] at hsub
    exact hsub.congr fun r ↦ by dsimp only [V]; ring
  set M : ℝ := (2 * c) ^ p
  have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) p
  have hrQp_bd : ∀ s : ℝ, R₀ ≤ s → s * (Q s) ^ p ≤ M * Real.exp (-p * s) := fun s hs ↦ by
    have hs1 : 1 ≤ s := hR₀_ge1.trans hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    have hpow : (Q s) ^ p ≤ M * Real.exp (-p * s) / s ^ p := by
      refine (Real.rpow_le_rpow (groundState3DPowRad_pos hp1 hp5 hs_pos.le).le
        (hQ_bd s hs).2 (by linarith)).trans_eq ?_
      rw [Real.div_rpow (by positivity) hs_pos.le,
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        show -s * p = -p * s by ring]
    have hs_le_sp : s ≤ s ^ p :=
      (Real.rpow_one s).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hs1 hp1.le)
    calc s * (Q s) ^ p ≤ (s / s ^ p) * (M * Real.exp (-p * s)) :=
          (mul_le_mul_of_nonneg_left hpow hs_pos.le).trans_eq (by ring)
      _ ≤ 1 * (M * Real.exp (-p * s)) := mul_le_mul_of_nonneg_right
          ((div_le_one (Real.rpow_pos_of_pos hs_pos p)).mpr hs_le_sp) (by positivity)
      _ = M * Real.exp (-p * s) := one_mul _
  have hU_bd : ∀ r : ℝ, R₀ ≤ r → |U r| ≤ (M / (p + 1)) * Real.exp (-(p + 1) * r) := by
    have hbd := abs_sub_lim_le_of_abs_deriv_le_exp (a := p + 1) (M := M) (L := 0) (by linarith)
      (fun s hs ↦ (mul_groundState3DPowRad_ode hp1 hp5
        (lt_of_lt_of_le zero_lt_one (hR₀_ge1.trans hs))).2.2.1)
      (fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (hR₀_ge1.trans hs)
        have hQp : 0 ≤ (Q s) ^ p :=
          Real.rpow_nonneg (groundState3DPowRad_pos hp1 hp5 hs_pos.le).le p
        rw [show -Real.exp (-s) * s * (Q s) ^ p = -(Real.exp (-s) * (s * (Q s) ^ p)) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hrQp_bd s hs) (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add, show -s + -p * s = -(p + 1) * s by ring])) hU_lim
    exact fun r hr ↦ by simpa only [sub_zero] using hbd r hr
  have hV_bd : ∀ r : ℝ, R₀ ≤ r → |V r - 2 * c| ≤ (M / (p - 1)) * Real.exp (-(p - 1) * r) :=
    abs_sub_lim_le_of_abs_deriv_le_exp (a := p - 1) (M := M) (L := 2 * c) (by linarith)
      (fun s hs ↦ (mul_groundState3DPowRad_ode hp1 hp5
        (lt_of_lt_of_le zero_lt_one (hR₀_ge1.trans hs))).2.2.2)
      (fun s hs ↦ by
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (hR₀_ge1.trans hs)
        have hQp : 0 ≤ (Q s) ^ p :=
          Real.rpow_nonneg (groundState3DPowRad_pos hp1 hp5 hs_pos.le).le p
        rw [show Real.exp s * s * (Q s) ^ p = Real.exp s * (s * (Q s) ^ p) by ring,
          abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_left (hrQp_bd s hs) (Real.exp_pos _).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add, show s + -p * s = -(p - 1) * s by ring])) hV_lim
  set K : ℝ := M / (p - 1) + M / (p + 1)
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨c, R₀, K, hc_pos, hR₀_ge1, fun r hr ↦ ?_⟩
  have hr1 : 1 ≤ r := hR₀_ge1.trans hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have he1 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_le_sq : Real.exp (-(p - 1) * r) ≤ 1 / r ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hr_pos)).mpr (hR₂ r ((le_max_right _ R₂).trans hr)).le
  have hexp_le_inv : Real.exp (-(p - 1) * r) ≤ 1 / r :=
    hexp_le_sq.trans (one_div_le_one_div_of_le hr_pos (by nlinarith))
  refine ⟨?_, ?_⟩
  · have hnum : ((V r - 2 * c) + Real.exp (2 * r) * U r) * Real.exp (-r) =
        2 * (r * Q r - c * Real.exp (-r)) := by
      dsimp only [U, V, w]
      have he2 : Real.exp (2 * r) * Real.exp (-r) = Real.exp r := by
        rw [← Real.exp_add, show 2 * r + -r = r by ring]
      linear_combination (2 * r * Q r) * he1 + Real.exp (-r) * (deriv w r + r * Q r) * he2
    rw [show Q r - c * Real.exp (-r) / r =
        ((V r - 2 * c) + Real.exp (2 * r) * U r) * Real.exp (-r) / (2 * r) by
          rw [hnum]; field_simp [hr_pos.ne'],
      abs_div, abs_mul, abs_of_pos (Real.exp_pos (-r)), abs_of_pos (by positivity : 0 < 2 * r)]
    have he2U : |Real.exp (2 * r) * U r| ≤ (M / (p + 1)) * Real.exp (-(p - 1) * r) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hU_bd r hr) (Real.exp_pos _).le).trans_eq
        (by rw [mul_left_comm, ← Real.exp_add, show 2 * r + -(p + 1) * r = -(p - 1) * r by ring])
    have hsum_abs : |(V r - 2 * c) + Real.exp (2 * r) * U r| ≤ K * (1 / r) :=
      ((abs_add_le _ _).trans ((add_le_add (hV_bd r hr) he2U).trans_eq
        (by dsimp only [K]; ring))).trans (mul_le_mul_of_nonneg_left hexp_le_inv hK_nn)
    have hnn : 0 ≤ K * (Real.exp (-r) / r ^ 2) := by positivity
    calc |(V r - 2 * c) + Real.exp (2 * r) * U r| * Real.exp (-r) / (2 * r)
        ≤ (K * (1 / r)) * Real.exp (-r) / (2 * r) := by gcongr
      _ = (K * (Real.exp (-r) / r ^ 2)) / 2 := by field_simp [hr_pos.ne']
      _ ≤ K * (Real.exp (-r) / r ^ 2) := by linarith
  · have hrobin_eq : deriv Q r + (1 + 1 / r) * Q r = Real.exp r * U r / r := by
      dsimp only [U, w]; rw [(mul_groundState3DPowRad_ode hp1 hp5 hr_pos).1]
      calc deriv Q r + (1 + 1 / r) * Q r
          = (Real.exp r * Real.exp (-r)) * (Q r + r * deriv Q r + r * Q r) / r := by
            rw [he1, one_mul]; field_simp [hr_pos.ne']; ring
        _ = Real.exp r * (Real.exp (-r) * (Q r + r * deriv Q r + r * Q r)) / r := by ring
    rw [hrobin_eq, abs_div, abs_mul, abs_of_pos (Real.exp_pos r), abs_of_pos hr_pos]
    have heU : Real.exp r * |U r| ≤ K * Real.exp (-(p - 1) * r) * Real.exp (-r) := by
      have h1 : Real.exp r * |U r| ≤ (M / (p + 1)) * (Real.exp (-(p - 1) * r) * Real.exp (-r)) :=
        (mul_le_mul_of_nonneg_left (hU_bd r hr) (Real.exp_pos r).le).trans_eq
          (by rw [mul_left_comm, ← Real.exp_add, ← Real.exp_add,
            show r + -(p + 1) * r = -(p - 1) * r + -r by ring])
      have hle_K : M / (p + 1) ≤ K := by dsimp only [K]; linarith [div_pos hM_pos (sub_pos.mpr hp1)]
      exact h1.trans ((mul_le_mul_of_nonneg_right hle_K (by positivity)).trans_eq
        (mul_assoc _ _ _).symm)
    have her_le_Q : Real.exp (-r) / r ≤ (2 / c) * Q r := by
      calc Real.exp (-r) / r = (2 / c) * ((c / 2) * Real.exp (-r) / r) := by field_simp [hc_pos.ne']
        _ ≤ (2 / c) * Q r := mul_le_mul_of_nonneg_left (hQ_bd r hr).1 (by positivity)
    calc Real.exp r * |U r| / r
        ≤ (K * Real.exp (-(p - 1) * r)) * (Real.exp (-r) / r) := by
          simpa only [mul_div_assoc] using div_le_div_of_nonneg_right heU hr_pos.le
      _ ≤ (K * (1 / r ^ 2)) * ((2 / c) * Q r) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le_sq hK_nn) her_le_Q
            (by positivity) (by positivity)
      _ = (2 * K / c) * (Q r / r ^ 2) := by ring

/-- **Refined 3D Yukawa asymptotic expansion** ($1 < p < 5$): there exists $c > 0$ such that
$Q(r) - c e^{-r} / r = O(e^{-r} / r^2)$ as $r \to \infty$. -/
theorem exists_groundState3DPowRad_yukawa_isBigO {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    ∃ c : ℝ, 0 < c ∧
      (fun r : ℝ ↦ groundState3DPowRad p hp1 hp5 r - c * Real.exp (-r) / r) =O[atTop]
        (fun r : ℝ ↦ Real.exp (-r) / r ^ 2) := by
  obtain ⟨c, R, K, hc_pos, hR, hbd⟩ := groundState3DPowRad_yukawa_remainder_bounds hp1 hp5
  refine ⟨c, hc_pos, isBigO_iff.mpr ⟨K, ?_⟩⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR.trans hr)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < Real.exp (-r) / r ^ 2)]
  exact (hbd r hr).1

/-- **Refined 3D radial derivative expansion** ($1 < p < 5$):
$Q'(r) + (1 + 1 / r) Q(r) = O(Q(r) / r^2)$ as $r \to \infty$. -/
theorem deriv_groundState3DPowRad_robin_isBigO {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    (fun r : ℝ ↦ deriv (groundState3DPowRad p hp1 hp5) r +
      (1 + 1 / r) * groundState3DPowRad p hp1 hp5 r) =O[atTop]
      (fun r : ℝ ↦ groundState3DPowRad p hp1 hp5 r / r ^ 2) := by
  obtain ⟨c, R, K, _, hR, hbd⟩ := groundState3DPowRad_yukawa_remainder_bounds hp1 hp5
  refine isBigO_iff.mpr ⟨2 * K / c, ?_⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (hR.trans hr)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (div_pos (groundState3DPowRad_pos hp1 hp5 hr_pos.le) (sq_pos_of_pos hr_pos))]
  exact (hbd r hr).2

/-- **Truncated-domain asymptotic Robin boundary condition** ($1 < p < 5$):
$\bigl(Q'(R) + (1 + 1 / R) Q(R)\bigr) / Q(R) \to 0$ as $R \to \infty$. -/
theorem tendsto_groundState3DPowRad_robin_div {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    Tendsto (fun R : ℝ ↦
      (deriv (groundState3DPowRad p hp1 hp5) R +
        (1 + 1 / R) * groundState3DPowRad p hp1 hp5 R) /
        groundState3DPowRad p hp1 hp5 R) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (deriv_groundState3DPowRad_robin_isBigO hp1 hp5)
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds (x := |C|).div_atTop (tendsto_pow_atTop two_ne_zero))
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with R hR hR_pos
  have hQ_pos : 0 < groundState3DPowRad p hp1 hp5 R := groundState3DPowRad_pos hp1 hp5 hR_pos.le
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hQ_pos, div_le_iff₀ hQ_pos]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hQ_pos (sq_pos_of_pos hR_pos))] at hR
  exact hR.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans_eq (by ring))

/-- Refined 3D Yukawa asymptotic expansion $Q(r) - c e^{-r} / r = O(e^{-r} / r^2)$ for
`groundState3DRad`. -/
theorem exists_groundState3DRad_yukawa_isBigO :
    ∃ c : ℝ, 0 < c ∧ (fun r : ℝ ↦ groundState3DRad r - c * Real.exp (-r) / r) =O[atTop]
      (fun r : ℝ ↦ Real.exp (-r) / r ^ 2) := by
  rw [groundState3DRad_eq_groundState3DPowRad (by norm_num) (by norm_num)]
  exact exists_groundState3DPowRad_yukawa_isBigO (by norm_num) (by norm_num)
/-- Refined 3D radial derivative expansion $Q'(r) + (1 + 1 / r) Q(r) = O(Q(r) / r^2)$ for
`groundState3DRad`. -/
theorem deriv_groundState3DRad_robin_isBigO :
    (fun r : ℝ ↦ deriv groundState3DRad r + (1 + 1 / r) * groundState3DRad r) =O[atTop]
      (fun r : ℝ ↦ groundState3DRad r / r ^ 2) := by
  rw [groundState3DRad_eq_groundState3DPowRad (by norm_num) (by norm_num)]
  exact deriv_groundState3DPowRad_robin_isBigO (by norm_num) (by norm_num)
/-- Truncated-domain asymptotic Robin boundary condition
$\bigl(Q'(R) + (1 + 1 / R) Q(R)\bigr) / Q(R) \to 0$ as $R \to \infty$ for `groundState3DRad`. -/
theorem tendsto_groundState3DRad_robin_div :
    Tendsto (fun R : ℝ ↦
      (deriv groundState3DRad R + (1 + 1 / R) * groundState3DRad R) / groundState3DRad R)
      atTop (𝓝 0) := by
  rw [groundState3DRad_eq_groundState3DPowRad (by norm_num) (by norm_num)]
  exact tendsto_groundState3DPowRad_robin_div (by norm_num) (by norm_num)

end YukawaAndRobin3D

/-! ### 3D Pokhozhaev identities and Weinstein sharp Gagliardo--Nirenberg coercivity -/

section PokhozhaevAndCoercivity3D

/-- **3D Nehari identity** ($1 < p < 5$):
$\|Q\|_{L^2(\mathbb{R}^3)}^2 + \|\nabla Q\|_{L^2(\mathbb{R}^3)}^2 =
\int_{\mathbb{R}^3} |Q(X)|^{p + 1} \, dX$. -/
theorem groundState3DPow_nehari {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    zkMass (groundState3DPow p hp1 hp5) +
      ‖TauCeti.W1p.gradient (groundState3DPow p hp1 hp5 : H¹(⊤Ω[3]))‖ ^ 2 =
      ∫ x : ℝ^[3],
        |TauCeti.W1p.value (groundState3DPow p hp1 hp5 : H¹(⊤Ω[3])) x| ^ (p + 1) := by
  have heq := ((TauCeti.isAutonomousLimitSol_iff.mp
    (groundState3DPow_isAutonomousLimitSol hp1 hp5)).nehari_eq (by linarith : 2 < p + 1)).2.2
  simp only [one_mul, Pi.zero_apply, zero_mul, integral_zero, add_zero,
    Opens.coe_top, setIntegral_univ] at heq
  rw [zkMass_def, add_comm]; exact heq

/-- **3D Pokhozhaev virial identity** ($1 < p < 5$):
$\frac{1}{2} \|Q\|_{L^2(\mathbb{R}^3)}^2 + \frac{1}{6} \|\nabla Q\|_{L^2(\mathbb{R}^3)}^2 =
\frac{1}{p + 1} \int_{\mathbb{R}^3} |Q(X)|^{p + 1} \, dX$. -/
theorem groundState3DPow_pokhozhaev {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    (1 / 2 : ℝ) * zkMass (groundState3DPow p hp1 hp5) +
      (1 / 6 : ℝ) * ‖TauCeti.W1p.gradient (groundState3DPow p hp1 hp5 : H¹(⊤Ω[3]))‖ ^ 2 =
      (1 / (p + 1)) * ∫ x : ℝ^[3],
        |TauCeti.W1p.value (groundState3DPow p hp1 hp5 : H¹(⊤Ω[3])) x| ^ (p + 1) := by
  have hpoh := TauCeti.pohozaev_wholeSpace_identity_proof
    (isEnergySubcritical_three_add_one hp1 hp5) (groundState3DPow_isAutonomousLimitSol hp1 hp5)
  rw [zkMass_def]
  rw [show (((3 : ℕ) : ℝ) - 2) / 2 = (1 / 2 : ℝ) by norm_num,
    show (((3 : ℕ) : ℝ) / 2) * (1 : ℝ) = (3 / 2 : ℝ) by norm_num,
    show ((3 : ℕ) : ℝ) / (p + 1) = 3 * (1 / (p + 1)) by ring] at hpoh
  linarith

/-- **3D Pokhozhaev gradient-norm identity** ($1 < p < 5$):
$\|\nabla Q\|_{L^2(\mathbb{R}^3)}^2 = \frac{3 (p - 1)}{5 - p} \|Q\|_{L^2(\mathbb{R}^3)}^2$. -/
theorem groundState3DPow_norm_gradient_sq {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    ‖TauCeti.W1p.gradient (groundState3DPow p hp1 hp5 : H¹(⊤Ω[3]))‖ ^ 2 =
      (3 * (p - 1) / (5 - p)) * zkMass (groundState3DPow p hp1 hp5) := by
  have hpoh := groundState3DPow_pokhozhaev hp1 hp5
  rw [← groundState3DPow_nehari hp1 hp5] at hpoh
  field_simp [show p + 1 ≠ 0 by linarith, show 5 - p ≠ 0 by linarith] at hpoh ⊢; nlinarith

/-- **3D Pokhozhaev potential-integral identity** ($1 < p < 5$):
$\int_{\mathbb{R}^3} |Q(X)|^{p + 1} \, dX = \frac{2 (p + 1)}{5 - p} \|Q\|_{L^2(\mathbb{R}^3)}^2$. -/
theorem groundState3DPow_integral_rpow {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    (∫ x : ℝ^[3],
      |TauCeti.W1p.value (groundState3DPow p hp1 hp5 : H¹(⊤Ω[3])) x| ^ (p + 1)) =
      (2 * (p + 1) / (5 - p)) * zkMass (groundState3DPow p hp1 hp5) := by
  rw [← groundState3DPow_nehari hp1 hp5, groundState3DPow_norm_gradient_sq hp1 hp5]
  field_simp [show 5 - p ≠ 0 by linarith]; ring

/-- **3D ground-state energy formula** ($1 < p < 5$):
$E_p[Q] = \frac{3 p - 7}{2 (5 - p)} M[Q]$. -/
theorem zkEnergyPow_groundState3DPow {p : ℝ} (hp1 : 1 < p) (hp5 : p < 5) :
    zkEnergyPow p (groundState3DPow p hp1 hp5) =
      ((3 * p - 7) / (2 * (5 - p))) * zkMass (groundState3DPow p hp1 hp5) := by
  rw [zkEnergyPow_eq, groundState3DPow_norm_gradient_sq hp1 hp5,
    groundState3DPow_integral_rpow hp1 hp5]
  field_simp [show p + 1 ≠ 0 by linarith, show 5 - p ≠ 0 by linarith]; ring

/-- In the 3D $L^2$-critical case $p = 7 / 3$, the ground state carries zero energy: $E[Q] = 0$. -/
@[simp, grind =] theorem zkCritEnergy3D_groundState3D : zkCritEnergy3D groundState3D = 0 := by
  have heq := groundState3D_eq_groundState3DPow (by norm_num) (by norm_num)
  rw [zkCritEnergy3D_def, congrArg (zkEnergyPow (7 / 3 : ℝ)) heq, zkEnergyPow_groundState3DPow]
  norm_num
/-- For the 3D critical ground state, $\|\nabla Q\|_{L^2(\mathbb{R}^3)}^2 = \frac{3}{2} M[Q]$. -/
theorem groundState3D_norm_gradient_sq :
    ‖TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3]))‖ ^ 2 =
      (3 / 2 : ℝ) * zkMass groundState3D := by
  have heq := groundState3D_eq_groundState3DPow (by norm_num) (by norm_num)
  rw [congrArg (fun w : H₀¹(⊤Ω[3]) ↦ ‖TauCeti.W1p.gradient (w : H¹(⊤Ω[3]))‖ ^ 2) heq,
    congrArg zkMass heq, groundState3DPow_norm_gradient_sq]; norm_num
/-- For the 3D $L^2$-critical ground state,
$\int_{\mathbb{R}^3} |Q(X)|^{10/3} \, dX = \frac{5}{2} M[Q]$. -/
theorem groundState3D_integral_rpow :
    (∫ x : ℝ^[3], |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) =
      (5 / 2 : ℝ) * zkMass groundState3D := by
  have heq := groundState3D_eq_groundState3DPow (by norm_num) (by norm_num)
  have hI : (∫ x : ℝ^[3], |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) =
      ∫ x : ℝ^[3], |TauCeti.W1p.value
        (groundState3DPow (7 / 3) (by norm_num) (by norm_num) : H¹(⊤Ω[3])) x| ^
        ((7 / 3 : ℝ) + 1) := by
    refine (congrArg (fun w : H₀¹(⊤Ω[3]) ↦
      ∫ x : ℝ^[3], |TauCeti.W1p.value (w : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) heq).trans ?_
    exact congrArg (fun q : ℝ ↦ ∫ x : ℝ^[3], |TauCeti.W1p.value
      (groundState3DPow (7 / 3) (by norm_num) (by norm_num) : H¹(⊤Ω[3])) x| ^ q) (by norm_num)
  rw [hI, congrArg zkMass heq, groundState3DPow_integral_rpow]; norm_num

/-- `groundState3DFun^2` is integrable on $\mathbb{R}^3$. -/
theorem integrable_groundState3DFun_sq :
    Integrable (fun x : ℝ^[3] ↦ (groundState3DFun x) ^ 2) volume := by
  have hint : Integrable (fun x : ℝ^[3] ↦
      (TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x) ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])))).integrable_sq
  exact hint.congr (value_groundState3D_ae.mono fun x hx ↦ by dsimp only; rw [hx])
/-- Integral mass identity $\int_{\mathbb{R}^3} Q(X)^2 \, dX = M[Q]$ for `groundState3DFun`. -/
theorem integral_groundState3DFun_sq :
    (∫ x : ℝ^[3], (groundState3DFun x) ^ 2) = zkMass groundState3D := by
  rw [zkMass_eq_integral_sq]
  exact integral_congr_ae (value_groundState3D_ae.symm.mono fun x hx ↦ by
    dsimp only; rw [← hx, sq_abs])
/-- `‖∇ groundState3DFun ·‖^2` is integrable on $\mathbb{R}^3$. -/
theorem integrable_norm_gradient_groundState3DFun_sq :
    Integrable (fun x : ℝ^[3] ↦ ‖∇ groundState3DFun x‖ ^ 2) volume := by
  have hint : Integrable (fun x : ℝ^[3] ↦
      ‖TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3])) x‖ ^ 2) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp (TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3])))).norm.integrable_sq
  exact hint.congr (gradient_groundState3D_ae.mono fun x hx ↦ by dsimp only; rw [hx])
/-- Classical gradient Pokhozhaev identity
$\int_{\mathbb{R}^3} \|\nabla Q(X)\|^2 \, dX = \frac{3}{2} M[Q]$ for `groundState3DFun`. -/
theorem integral_norm_gradient_groundState3DFun_sq :
    (∫ x : ℝ^[3], ‖∇ groundState3DFun x‖ ^ 2) = (3 / 2 : ℝ) * zkMass groundState3D := by
  rw [← groundState3D_norm_gradient_sq]
  have h := Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3])))
  simp only [Opens.coe_top, Measure.restrict_univ] at h; rw [← h]
  exact integral_congr_ae (gradient_groundState3D_ae.symm.mono fun x hx ↦ by dsimp only; rw [← hx])
/-- `groundState3DFun^(10/3)` is integrable on $\mathbb{R}^3$. -/
theorem integrable_groundState3DFun_rpow :
    Integrable (fun x : ℝ^[3] ↦ (groundState3DFun x) ^ (10 / 3 : ℝ)) volume := by
  have hint0 := (TauCeti.weinstein_gagliardoNirenberg_real (N := 3) (by decide) groundState3D).1
  have hint : Integrable (fun x : ℝ^[3] ↦
      |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) volume :=
    (congrArg (fun q : ℝ ↦ Integrable (fun x : ℝ^[3] ↦
      |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ q) volume) (by norm_num)).mp hint0
  exact hint.congr (value_groundState3D_ae.mono fun x hx ↦ by
    dsimp only; rw [hx, abs_of_pos (groundState3DFun_pos x)])
/-- Classical potential Pokhozhaev identity
$\int_{\mathbb{R}^3} Q(X)^{10/3} \, dX = \frac{5}{2} M[Q]$ for `groundState3DFun`. -/
theorem integral_groundState3DFun_rpow :
    (∫ x : ℝ^[3], (groundState3DFun x) ^ (10 / 3 : ℝ)) = (5 / 2 : ℝ) * zkMass groundState3D := by
  rw [← groundState3D_integral_rpow]
  exact integral_congr_ae (value_groundState3D_ae.symm.mono fun x hx ↦ by
    dsimp only; rw [← hx, abs_of_pos (groundState3DFun_pos x)])

private lemma norm_value_groundState3D_pos :
    0 < ‖TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3]))‖ :=
  norm_pos_iff.mpr fun h0 ↦ groundState3D_ne_zero <|
    TauCeti.W1p0.ext_value (p := 2) (by rwa [Submodule.coe_zero, TauCeti.W1p.value_zero])

/-- The sharp 3D mass-critical Gagliardo--Nirenberg constant
$C_{\mathrm{GN}} = \frac{5}{3} M[Q]^{-2/3}$. -/
def sharpGNConst3D : ℝ := (5 / 3 : ℝ) * (zkMass groundState3D) ^ (-(2 / 3 : ℝ))
/-- Definitional equality for `Papers.arxiv_2608_15086.sharpGNConst3D`. -/
theorem sharpGNConst3D_def :
    sharpGNConst3D = (5 / 3 : ℝ) * (zkMass groundState3D) ^ (-(2 / 3 : ℝ)) := by rfl
/-- `sharpGNConst3D` is strictly positive. -/
theorem sharpGNConst3D_pos : 0 < sharpGNConst3D := by
  rw [sharpGNConst3D_def]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos zkMass_groundState3D_pos _)

private lemma sharp_const_rpow_alg {qN : ℝ} (hq : 0 < qN) :
    (5 / 3 : ℝ) * (qN ^ 2) ^ (-(2 / 3 : ℝ)) = (5 / 3 : ℝ) * qN ^ (-(4 / 3 : ℝ)) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hq.le,
    show (2 : ℝ) * -(2 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num]

/-- Equivalent $L^2$-norm power representation
$C_{\mathrm{GN}} = \frac{5}{3} \|Q\|_{L^2(\mathbb{R}^3)}^{-4/3}$ of `sharpGNConst3D`. -/
theorem sharpGNConst3D_eq_norm_rpow :
    sharpGNConst3D =
      (5 / 3 : ℝ) * ‖TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3]))‖ ^ (-(4 / 3 : ℝ)) :=
  (sharpGNConst3D_def.trans (congrArg (fun m ↦ (5 / 3 : ℝ) * m ^ (-(2 / 3 : ℝ)))
    (zkMass_def groundState3D))).trans (sharp_const_rpow_alg norm_value_groundState3D_pos)

private lemma gn_3d_alg {I uN wN qN gN C : ℝ}
    (hu : 0 ≤ uN) (hq : 0 < qN) (hw : qN = wN) (hC : C = (5 / 3 : ℝ) * qN ^ (-(4 / 3 : ℝ)))
    (hle : I ≤ (((3 : ℕ) : ℝ) + 2) / ((3 : ℕ) : ℝ) * (uN / wN) ^ (4 / ((3 : ℕ) : ℝ)) * gN ^ 2) :
    I ≤ C * uN ^ (4 / 3 : ℝ) * gN ^ 2 := by
  refine hle.trans_eq ?_
  rw [← hw, show ((3 : ℕ) : ℝ) + 2 = 5 by norm_num, show ((3 : ℕ) : ℝ) = 3 by norm_num,
    Real.div_rpow hu hq.le, hC, Real.rpow_neg hq.le]; ring

/-- **Weinstein's sharp 3D Gagliardo--Nirenberg inequality**: for every $u \in H^1(\mathbb{R}^3)$,
$u \in L^{10/3}(\mathbb{R}^3)$ and
$\int_{\mathbb{R}^3} |u(X)|^{10/3} \, dX \le
C_{\mathrm{GN}} \|u\|_{L^2(\mathbb{R}^3)}^{4/3} \|\nabla u\|_{L^2(\mathbb{R}^3)}^2$. -/
theorem gagliardoNirenberg_3d (u : H₀¹(⊤Ω[3])) :
    Integrable (fun x : ℝ^[3] ↦
      |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) volume ∧
    (∫ x : ℝ^[3], |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) ≤
      sharpGNConst3D * ‖TauCeti.W1p.value (u : H¹(⊤Ω[3]))‖ ^ (4 / 3 : ℝ) *
        ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[3]))‖ ^ 2 := by
  rcases TauCeti.weinstein_gagliardoNirenberg_real (N := 3) (by decide) u with ⟨hint, hle⟩
  have hexp : (2 : ℝ) + 4 / (3 : ℕ) = 10 / 3 := by norm_num
  have hint' : Integrable (fun x : ℝ^[3] ↦
      |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) volume :=
    (congrArg (fun q : ℝ ↦ Integrable (fun x : ℝ^[3] ↦
      |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ q) volume) hexp).mp hint
  have hI_eq : (∫ x : ℝ^[3], |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) =
      ∫ x : ℝ^[3], |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ ((2 : ℝ) + 4 / (3 : ℕ)) :=
    congrArg (fun q : ℝ ↦ ∫ x : ℝ^[3], |TauCeti.W1p.value (u : H¹(⊤Ω[3])) x| ^ q) hexp.symm
  exact ⟨hint', hI_eq.trans_le (gn_3d_alg (norm_nonneg _) norm_value_groundState3D_pos
    (critGroundState_norm_eq_weinsteinGroundState 3 (by decide))
    sharpGNConst3D_eq_norm_rpow hle)⟩

private lemma gn_3d_eq_alg {I M qN gSq C : ℝ} (hq : 0 < qN)
    (hI : I = (5 / 2 : ℝ) * M) (hg : gSq = (3 / 2 : ℝ) * M)
    (hC : C = (5 / 3 : ℝ) * qN ^ (-(4 / 3 : ℝ))) :
    I = C * qN ^ (4 / 3 : ℝ) * gSq := by
  rw [hI, hg, hC, mul_assoc (5 / 3 : ℝ), ← Real.rpow_add hq, neg_add_cancel, Real.rpow_zero,
    mul_one]; ring

/-- Equality in `gagliardoNirenberg_3d` is attained at the ground state $u = Q$. -/
theorem gagliardoNirenberg_3d_eq_groundState :
    (∫ x : ℝ^[3], |TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3])) x| ^ (10 / 3 : ℝ)) =
      sharpGNConst3D * ‖TauCeti.W1p.value (groundState3D : H¹(⊤Ω[3]))‖ ^ (4 / 3 : ℝ) *
        ‖TauCeti.W1p.gradient (groundState3D : H¹(⊤Ω[3]))‖ ^ 2 :=
  gn_3d_eq_alg norm_value_groundState3D_pos groundState3D_integral_rpow
    groundState3D_norm_gradient_sq sharpGNConst3D_eq_norm_rpow

private lemma coercive_3d_alg {E gSq I uN mu mq C : ℝ}
    (hu : 0 ≤ uN) (hmu : 0 ≤ mu) (hmq : 0 < mq)
    (hE : E = (1 / 2 : ℝ) * gSq - (3 / 10 : ℝ) * I) (hmu_eq : mu = uN ^ 2)
    (hC : C = (5 / 3 : ℝ) * mq ^ (-(2 / 3 : ℝ))) (hgn : I ≤ C * uN ^ (4 / 3 : ℝ) * gSq) :
    (1 / 2 : ℝ) * (1 - (mu / mq) ^ (2 / 3 : ℝ)) * gSq ≤ E := by
  have hu_pow : uN ^ (4 / 3 : ℝ) = mu ^ (2 / 3 : ℝ) := by
    rw [hmu_eq, ← Real.rpow_two, ← Real.rpow_mul hu,
      show (2 : ℝ) * (2 / 3 : ℝ) = 4 / 3 by norm_num]
  have hprod : C * uN ^ (4 / 3 : ℝ) = (5 / 3 : ℝ) * (mu / mq) ^ (2 / 3 : ℝ) := by
    rw [hu_pow, hC, Real.div_rpow hmu hmq.le, Real.rpow_neg hmq.le]; ring
  rw [hprod] at hgn; linarith

/-- **Sharp 3D energy coercivity lower bound**: for every $u \in H^1(\mathbb{R}^3)$,
$\frac{1}{2} \bigl(1 - (M[u] / M[Q])^{2/3}\bigr) \|\nabla u\|_{L^2(\mathbb{R}^3)}^2 \le E[u]$. -/
theorem zkCritEnergy3D_ge_coercive (u : H₀¹(⊤Ω[3])) :
    (1 / 2 : ℝ) * (1 - (zkMass u / zkMass groundState3D) ^ (2 / 3 : ℝ)) *
      ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[3]))‖ ^ 2 ≤ zkCritEnergy3D u :=
  coercive_3d_alg (norm_nonneg _) (zkMass_nonneg u) zkMass_groundState3D_pos
    (zkCritEnergy3D_eq u) (zkMass_def u) sharpGNConst3D_def (gagliardoNirenberg_3d u).2

/-- Negative 3D critical energy forces strictly supercritical mass:
if $E[u] < 0$, then $M[Q] < M[u]$. -/
theorem zkMass_gt_groundState3D_of_zkCritEnergy3D_neg {u : H₀¹(⊤Ω[3])}
    (hE : zkCritEnergy3D u < 0) : zkMass groundState3D < zkMass u := by
  by_contra hle; push Not at hle
  have hrpow_le : (zkMass u / zkMass groundState3D) ^ (2 / 3 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (zkMass_nonneg u) zkMass_groundState3D_pos.le)
      ((div_le_one zkMass_groundState3D_pos).mpr hle) (by norm_num)
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * (1 - (zkMass u / zkMass groundState3D) ^ (2 / 3 : ℝ)) *
      ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[3]))‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  linarith [zkCritEnergy3D_ge_coercive u]

/-- **Subthreshold energy nonnegativity and $H^1$ gradient control**: if $M[u] < M[Q]$, then
$0 \le E[u]$ and
$\|\nabla u\|_{L^2(\mathbb{R}^3)}^2 \le 2 E[u] \bigl(1 - (M[u] / M[Q])^{2/3}\bigr)^{-1}$. -/
theorem norm_gradient_sq_le_of_zkMass_lt {u : H₀¹(⊤Ω[3])}
    (hmass : zkMass u < zkMass groundState3D) :
    0 ≤ zkCritEnergy3D u ∧
      ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[3]))‖ ^ 2 ≤
        2 * zkCritEnergy3D u * (1 - (zkMass u / zkMass groundState3D) ^ (2 / 3 : ℝ))⁻¹ := by
  have hrpow_lt : (zkMass u / zkMass groundState3D) ^ (2 / 3 : ℝ) < 1 :=
    Real.rpow_lt_one (div_nonneg (zkMass_nonneg u) zkMass_groundState3D_pos.le)
      ((div_lt_one zkMass_groundState3D_pos).mpr hmass) (by norm_num)
  set δ : ℝ := 1 - (zkMass u / zkMass groundState3D) ^ (2 / 3 : ℝ)
  have hδ_pos : 0 < δ := sub_pos.mpr hrpow_lt
  have hcoercive := zkCritEnergy3D_ge_coercive u
  change (1 / 2 : ℝ) * δ * ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[3]))‖ ^ 2 ≤ zkCritEnergy3D u
    at hcoercive
  refine ⟨le_trans (mul_nonneg (mul_nonneg (by norm_num) hδ_pos.le) (sq_nonneg _)) hcoercive, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hcoercive (inv_nonneg.mpr hδ_pos.le)
  have hlhs : (1 / 2 : ℝ) * δ * ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[3]))‖ ^ 2 * δ⁻¹ =
      (1 / 2 : ℝ) * ‖TauCeti.W1p.gradient (u : H¹(⊤Ω[3]))‖ ^ 2 := by field_simp [hδ_pos.ne']
  rw [hlhs] at hmul; linarith

end PokhozhaevAndCoercivity3D

end Papers.arxiv_2608_15086

end
end
