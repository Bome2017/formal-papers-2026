module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Lepsveridze, Sam Zhang, "Graphs with
   connectivity $3/4 - \varepsilon$ are globally synchronizing", arXiv:2608.20010,
   https://arxiv.org/abs/2608.20010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Defs

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Kuramoto Energy, Equilibrium Conditions, Order Parameters, and Critical Connectivity

Foundational definitions and variational optimality conditions for the Kuramoto model on a finite
simple graph `G : SimpleGraph V` with phase configurations `θ : V → Real.Angle`.

## Main declarations

- `Papers.arxiv_2608_20010.quarterTurn`, `Papers.arxiv_2608_20010.iPow`: quarter-turn map
  `ZMod 4 →+ Real.Angle` and complex quarter-turn map `j ↦ i ^ j.val`.
- `Papers.arxiv_2608_20010.adjWeight`, `Papers.arxiv_2608_20010.loopAdjWeight`: indicator
  weights of `G.Adj` and `u = v ∨ G.Adj u v`.
- `Papers.arxiv_2608_20010.kuramotoEnergy`: the Kuramoto energy $\mathcal{E}_G(\theta)$.
- `Papers.arxiv_2608_20010.IsSynchronized`, `Papers.arxiv_2608_20010.IsEquilibrium`,
  `Papers.arxiv_2608_20010.IsSecondOrderStable`,
  `Papers.arxiv_2608_20010.IsGloballySynchronizing`: synchronization, first- and second-order
  stationarity, and global synchronization predicates.
- `Papers.arxiv_2608_20010.connectivity`, `Papers.arxiv_2608_20010.criticalConnectivity`:
  normalized minimum-degree connectivity $\mu(G)$ and critical connectivity $\mu_{\mathrm{c}}$.
- `Papers.arxiv_2608_20010.phaseVec`, `Papers.arxiv_2608_20010.orderParam1`,
  `Papers.arxiv_2608_20010.orderParam2`, `Papers.arxiv_2608_20010.cFunc`,
  `Papers.arxiv_2608_20010.quadForm`: phase vectors, Kuramoto order parameters $\rho_1,\rho_2$,
  cosine quadratic polynomial $C(x) = \cos x - \cos^2 x$, and Hessian quadratic form $\mathcal{Q}$.
- `Papers.arxiv_2608_20010.isEquilibrium_of_isLocalMin`,
  `Papers.arxiv_2608_20010.isSecondOrderStable_of_isLocalMin`: first- and second-order
  optimality conditions derived from `IsLocalMin (kuramotoEnergy G) θ`.
- `Papers.arxiv_2608_20010.connected_of_half_lt_connectivity`: connectivity criterion
  $\mu(G) > 1/2 \implies G.\mathrm{Connected}$.
- `Papers.arxiv_2608_20010.isGloballySynchronizing_of_iso`,
  `Papers.arxiv_2608_20010.connectivity_of_iso`: graph isomorphism invariance.
- `Papers.arxiv_2608_20010.orderParam1_fin_eq_kuramotoMeanField`: compatibility with
  `Dynamics.kuramotoMeanField`.

## Source correspondence

Corresponds to Section 1 (`Introduction`) and Section `\label{sec:order-parameters}` of
`main.tex` (`arXiv:2608.20010`):
- `\label{eq:energy}`: `kuramotoEnergy`.
- `\label{eq:first-order-condition-statement}`: `IsEquilibrium`, `isEquilibrium_of_isLocalMin`.
- `\label{eq:second-order-condition-statement}`: `IsSecondOrderStable`,
  `isSecondOrderStable_of_isLocalMin`, `quadForm`.
- `\label{eq:order-parameters}`: `orderParam1`, `orderParam2`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter Topology

namespace Papers.arxiv_2608_20010

/-! ### Quarter-turn homomorphisms and unit complex phase vectors -/

private lemma zmod4_cases (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  fin_cases j
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl

/-- Quarter-turn additive homomorphism `j ↦ j * (π / 2)` from `ZMod 4` into `Real.Angle`. -/
noncomputable def quarterTurn : ZMod 4 →+ Real.Angle where
  toFun j := ((j.val : ℝ) * (Real.pi / 2) : ℝ)
  map_zero' := by simp
  map_add' a b := by
    rw [← Real.Angle.coe_add, ← add_mul, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    have hval : ((a + b).val : ℤ) = (a.val : ℤ) + b.val ∨
        ((a + b).val : ℤ) + 4 = (a.val : ℤ) + b.val := by
      fin_cases a <;> fin_cases b <;> decide
    rcases hval with h | h
    · refine ⟨0, ?_⟩
      have hR : ((a + b).val : ℝ) = (a.val : ℝ) + b.val := by exact_mod_cast h
      rw [hR]
      ring
    · refine ⟨-1, ?_⟩
      have hR : ((a + b).val : ℝ) + 4 = (a.val : ℝ) + b.val := by exact_mod_cast h
      calc ((a + b).val : ℝ) * (Real.pi / 2) - ((a.val : ℝ) + b.val) * (Real.pi / 2)
          = (((a + b).val : ℝ) - ((a.val : ℝ) + b.val)) * (Real.pi / 2) := by ring
        _ = (-4 : ℝ) * (Real.pi / 2) := by rw [← hR]; ring
        _ = 2 * Real.pi * ((-1 : ℤ) : ℝ) := by norm_num; ring

theorem quarterTurn_def (j : ZMod 4) :
    quarterTurn j = ((j.val : ℝ) * (Real.pi / 2) : ℝ) := rfl

@[simp]
theorem quarterTurn_zero : quarterTurn 0 = 0 := map_zero quarterTurn

@[simp]
theorem quarterTurn_one : quarterTurn 1 = ((Real.pi / 2 : ℝ) : Real.Angle) := by
  have h : (1 : ZMod 4).val = 1 := rfl
  rw [quarterTurn_def, h]
  simp

@[simp]
theorem quarterTurn_two : quarterTurn 2 = (Real.pi : Real.Angle) := by
  have h : (2 : ZMod 4).val = 2 := rfl
  rw [quarterTurn_def, h]
  congr 1
  norm_num
  ring

@[simp]
theorem quarterTurn_three : quarterTurn 3 = ((-Real.pi / 2 : ℝ) : Real.Angle) := by
  have h : (3 : ZMod 4) = -1 := by decide
  rw [h, map_neg, quarterTurn_one, ← Real.Angle.coe_neg, neg_div]

private lemma norm_toReal_eq_norm_aux (θ : Real.Angle) : |θ.toReal| = ‖θ‖ := by
  nth_rw 2 [← Real.Angle.coe_toReal θ]
  exact ((AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').mpr
    (by simpa [abs_of_pos Real.two_pi_pos] using Real.Angle.abs_toReal_le_pi θ)).symm

private lemma quarterTurn_norm_ge_of_ne_zero {j : ZMod 4} (hj : j ≠ 0) :
    Real.pi / 2 ≤ ‖quarterTurn j‖ := by
  rw [← norm_toReal_eq_norm_aux]
  rcases zmod4_cases j with rfl | rfl | rfl | rfl
  · exact absurd rfl hj
  · rw [quarterTurn_one, Real.Angle.toReal_pi_div_two, abs_of_pos (half_pos Real.pi_pos)]
  · rw [quarterTurn_two, Real.Angle.toReal_pi, abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  · rw [quarterTurn_three, Real.Angle.toReal_neg_pi_div_two, abs_div, abs_neg,
      abs_of_pos Real.pi_pos, abs_of_pos two_pos]

/-- Distinct quarter-turn angles are separated by circular distance at least `π / 2`. -/
theorem norm_quarterTurn_sub {j k : ZMod 4} (hjk : j ≠ k) :
    Real.pi / 2 ≤ ‖quarterTurn j - quarterTurn k‖ := by
  rw [← map_sub]
  exact quarterTurn_norm_ge_of_ne_zero (sub_ne_zero.mpr hjk)

/-- The quarter-turn homomorphism `quarterTurn : ZMod 4 →+ Real.Angle` is injective. -/
theorem quarterTurn_injective : Function.Injective quarterTurn := by
  intro j k h
  by_contra hjk
  have hpos : 0 < ‖quarterTurn j - quarterTurn k‖ :=
    lt_of_lt_of_le (by positivity [Real.pi_pos]) (norm_quarterTurn_sub hjk)
  rw [h, sub_self, norm_zero] at hpos
  exact lt_irrefl 0 hpos

@[simp]
theorem quarterTurn_inj {j k : ZMod 4} : quarterTurn j = quarterTurn k ↔ j = k :=
  quarterTurn_injective.eq_iff

/-- Complex quarter-turn power `j ↦ i ^ j.val` for `j : ZMod 4`. -/
def iPow (j : ZMod 4) : ℂ := Complex.I ^ j.val

theorem iPow_def (j : ZMod 4) : iPow j = Complex.I ^ j.val := rfl

@[simp]
theorem iPow_zero : iPow 0 = 1 := by
  have h : (0 : ZMod 4).val = 0 := rfl
  simp [iPow, h]

@[simp]
theorem iPow_one : iPow 1 = Complex.I := by
  have h : (1 : ZMod 4).val = 1 := rfl
  simp [iPow, h]

@[simp]
theorem iPow_two : iPow 2 = -1 := by
  have h : (2 : ZMod 4).val = 2 := rfl
  simp [iPow, h]

@[simp]
theorem iPow_three : iPow 3 = -Complex.I := by
  have h : (3 : ZMod 4).val = 3 := rfl
  rw [iPow, h, pow_succ, Complex.I_sq]
  ring

@[simp]
theorem iPow_add (j k : ZMod 4) : iPow (j + k) = iPow j * iPow k := by
  rw [iPow_def, ZMod.val_add, iPow_def, iPow_def, ← pow_add]
  conv_rhs =>
    rw [← Nat.div_add_mod (j.val + k.val) 4, pow_add, pow_mul, Complex.I_pow_four,
      one_pow, one_mul]

@[simp]
theorem iPow_neg (j : ZMod 4) : iPow (-j) = (iPow j)⁻¹ := by
  rcases zmod4_cases j with rfl | rfl | rfl | rfl
  · simp
  · rw [show (-1 : ZMod 4) = 3 by decide]; simp
  · rw [show (-2 : ZMod 4) = 2 by decide]; simp
  · rw [show (-3 : ZMod 4) = 1 by decide]; simp

@[simp]
theorem iPow_sub (j k : ZMod 4) : iPow (j - k) = iPow j * (iPow k)⁻¹ := by
  rw [sub_eq_add_neg, iPow_add, iPow_neg]

@[simp]
theorem norm_iPow (j : ZMod 4) : ‖iPow j‖ = 1 := by
  simp [iPow]

@[simp]
theorem star_iPow (j : ZMod 4) : star (iPow j) = iPow (-j) := by
  rcases zmod4_cases j with rfl | rfl | rfl | rfl
  · simp
  · rw [show (-1 : ZMod 4) = 3 by decide]; simp
  · rw [show (-2 : ZMod 4) = 2 by decide]; simp
  · rw [show (-3 : ZMod 4) = 1 by decide]; simp

/-- Unit complex phase vector `cos θ + i sin θ` associated to an angle `θ : Real.Angle`. -/
noncomputable def phaseVec (θ : Real.Angle) : ℂ :=
  (Real.Angle.cos θ : ℂ) + Complex.I * (Real.Angle.sin θ : ℂ)

theorem phaseVec_def (θ : Real.Angle) :
    phaseVec θ = (Real.Angle.cos θ : ℂ) + Complex.I * (Real.Angle.sin θ : ℂ) := rfl

theorem phaseVec_coe (x : ℝ) : phaseVec (x : Real.Angle) = Complex.exp (Complex.I * x) := by
  rw [phaseVec_def, Real.Angle.cos_coe, Real.Angle.sin_coe, mul_comm Complex.I (x : ℂ),
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

theorem phaseVec_eq_exp_toReal (θ : Real.Angle) :
    phaseVec θ = Complex.exp (Complex.I * θ.toReal) := by
  rw [← phaseVec_coe, Real.Angle.coe_toReal]

@[simp]
theorem phaseVec_zero : phaseVec 0 = 1 := by simp [phaseVec]

@[simp]
theorem phaseVec_pi : phaseVec (Real.pi : Real.Angle) = -1 := by
  simp [phaseVec]

@[simp]
theorem phaseVec_quarterTurn (j : ZMod 4) : phaseVec (quarterTurn j) = iPow j := by
  rcases zmod4_cases j with rfl | rfl | rfl | rfl
  · simp [phaseVec]
  · simp [phaseVec]
  · simp [phaseVec]
  · simp [phaseVec, Real.Angle.sin_coe, Real.Angle.cos_coe, neg_div]

@[simp]
theorem phaseVec_add (θ ψ : Real.Angle) :
    phaseVec (θ + ψ) = phaseVec θ * phaseVec ψ := by
  simp only [phaseVec_def, Real.Angle.cos_add, Real.Angle.sin_add]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

@[simp]
theorem phaseVec_neg (θ : Real.Angle) : phaseVec (-θ) = star (phaseVec θ) := by
  simp only [phaseVec_def, Real.Angle.cos_neg, Real.Angle.sin_neg]
  simp [Complex.conj_ofReal]

@[simp]
theorem phaseVec_sub (θ ψ : Real.Angle) :
    phaseVec (θ - ψ) = phaseVec θ * star (phaseVec ψ) := by
  rw [sub_eq_add_neg, phaseVec_add, phaseVec_neg]

@[simp]
theorem norm_phaseVec (θ : Real.Angle) : ‖phaseVec θ‖ = 1 := by
  rw [phaseVec_eq_exp_toReal, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I θ.toReal

theorem phaseVec_two_nsmul (θ : Real.Angle) : phaseVec ((2 : ℕ) • θ) = phaseVec θ ^ 2 := by
  rw [two_nsmul, phaseVec_add, sq]

theorem re_phaseVec_mul_star (θ ψ : Real.Angle) :
    (phaseVec θ * star (phaseVec ψ)).re = Real.Angle.cos (θ - ψ) := by
  rw [← phaseVec_sub, phaseVec_def]
  simp

theorem norm_phaseVec_sub_sq (θ ψ : Real.Angle) :
    ‖phaseVec θ - phaseVec ψ‖ ^ 2 = 2 * (1 - Real.Angle.cos (θ - ψ)) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : (phaseVec θ - phaseVec ψ).re = Real.Angle.cos θ - Real.Angle.cos ψ := by
    simp [phaseVec_def]
  have him : (phaseVec θ - phaseVec ψ).im = Real.Angle.sin θ - Real.Angle.sin ψ := by
    simp [phaseVec_def]
  rw [hre, him]
  have hcos_sub : Real.Angle.cos (θ - ψ) =
      Real.Angle.cos θ * Real.Angle.cos ψ + Real.Angle.sin θ * Real.Angle.sin ψ := by
    rw [sub_eq_add_neg, Real.Angle.cos_add, Real.Angle.cos_neg, Real.Angle.sin_neg]
    ring
  rw [hcos_sub]
  have h1 := Real.Angle.cos_sq_add_sin_sq θ
  have h2 := Real.Angle.cos_sq_add_sin_sq ψ
  linarith [sq (Real.Angle.cos θ - Real.Angle.cos ψ), sq (Real.Angle.sin θ - Real.Angle.sin ψ)]

/-! ### Graph weights, Kuramoto energy, synchronization, and connectivity -/

section GraphDefs

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adjacency indicator weight `w_{uv} ∈ {0, 1}` for a simple graph `G`. -/
def adjWeight (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- Self-looped adjacency indicator weight `w'_{uv} = 1` iff `u = v ∨ G.Adj u v`. -/
def loopAdjWeight [DecidableEq V] (u v : V) : ℝ := if u = v ∨ G.Adj u v then 1 else 0

theorem adjWeight_def (u v : V) : adjWeight G u v = if G.Adj u v then 1 else 0 := rfl

theorem loopAdjWeight_def [DecidableEq V] (u v : V) :
    loopAdjWeight G u v = if u = v ∨ G.Adj u v then 1 else 0 := rfl

@[simp]
theorem adjWeight_self (u : V) : adjWeight G u u = 0 := by simp [adjWeight]

@[simp]
theorem loopAdjWeight_self [DecidableEq V] (u : V) : loopAdjWeight G u u = 1 := by
  simp [loopAdjWeight]

theorem adjWeight_symm (u v : V) : adjWeight G u v = adjWeight G v u := by
  simp [adjWeight, G.adj_comm]

theorem loopAdjWeight_symm [DecidableEq V] (u v : V) :
    loopAdjWeight G u v = loopAdjWeight G v u := by
  simp [loopAdjWeight, eq_comm, G.adj_comm]

theorem adjWeight_nonneg (u v : V) : 0 ≤ adjWeight G u v := by
  unfold adjWeight; split_ifs <;> norm_num

theorem adjWeight_le_one (u v : V) : adjWeight G u v ≤ 1 := by
  unfold adjWeight; split_ifs <;> norm_num

theorem adjWeight_eq_zero_or_one (u v : V) : adjWeight G u v = 0 ∨ adjWeight G u v = 1 := by
  unfold adjWeight; split_ifs <;> simp

theorem loopAdjWeight_nonneg [DecidableEq V] (u v : V) : 0 ≤ loopAdjWeight G u v := by
  unfold loopAdjWeight; split_ifs <;> norm_num

theorem loopAdjWeight_le_one [DecidableEq V] (u v : V) : loopAdjWeight G u v ≤ 1 := by
  unfold loopAdjWeight; split_ifs <;> norm_num

theorem one_sub_adjWeight_nonneg (u v : V) : 0 ≤ 1 - adjWeight G u v :=
  sub_nonneg.mpr (adjWeight_le_one G u v)

theorem one_sub_loopAdjWeight_nonneg [DecidableEq V] (u v : V) :
    0 ≤ 1 - loopAdjWeight G u v := by
  unfold loopAdjWeight; split_ifs <;> norm_num

theorem one_sub_loopAdjWeight_sq [DecidableEq V] (u v : V) :
    (1 - loopAdjWeight G u v) ^ 2 = 1 - loopAdjWeight G u v := by
  unfold loopAdjWeight; split_ifs <;> norm_num

theorem loopAdjWeight_eq_adjWeight_of_ne [DecidableEq V] {u v : V} (huv : u ≠ v) :
    loopAdjWeight G u v = adjWeight G u v := by
  simp [loopAdjWeight, adjWeight, huv]

/-- A phase configuration `θ : V → Real.Angle` is synchronized if all vertices share one phase. -/
def IsSynchronized (θ : V → Real.Angle) : Prop := ∀ u v : V, θ u = θ v

theorem isSynchronized_def (θ : V → Real.Angle) :
    IsSynchronized θ ↔ ∀ u v : V, θ u = θ v := Iff.rfl

/-- Global rotation of a phase configuration by `α : Real.Angle`. -/
noncomputable def rotateConfig (θ : V → Real.Angle) (α : Real.Angle) : V → Real.Angle :=
  fun v ↦ θ v + α

@[simp]
theorem rotateConfig_apply (θ : V → Real.Angle) (α : Real.Angle) (v : V) :
    rotateConfig θ α v = θ v + α := rfl

@[simp]
theorem rotateConfig_zero (θ : V → Real.Angle) : rotateConfig θ 0 = θ := by
  ext v; simp

@[simp]
theorem rotateConfig_add (θ : V → Real.Angle) (α β : Real.Angle) :
    rotateConfig (rotateConfig θ α) β = rotateConfig θ (α + β) := by
  ext v; simp [add_assoc]

@[simp]
theorem isSynchronized_rotateConfig (θ : V → Real.Angle) (α : Real.Angle) :
    IsSynchronized (rotateConfig θ α) ↔ IsSynchronized θ := by
  simp [IsSynchronized, rotateConfig]

variable [Fintype V]

theorem sum_loopAdjWeight_eq_degree_add_one [DecidableEq V] (u : V) :
    ∑ v : V, loopAdjWeight G u v = (G.degree u : ℝ) + 1 := by
  have h1 : ∀ v : V, loopAdjWeight G u v = (if u = v then 1 else 0) + adjWeight G u v := by
    intro v
    by_cases huv : u = v
    · subst huv; simp [loopAdjWeight, adjWeight]
    · simp [loopAdjWeight, adjWeight, huv]
  have hadj : ∑ v : V, adjWeight G u v = (G.degree u : ℝ) := by
    have hmem : ∀ v : V, adjWeight G u v = if v ∈ G.neighborFinset u then (1 : ℝ) else 0 :=
      fun v ↦ by simp [adjWeight, G.mem_neighborFinset]
    simp_rw [hmem, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one, G.card_neighborFinset_eq_degree]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hadj]
  ring

theorem sum_one_sub_loopAdjWeight_eq [DecidableEq V] (u : V) :
    ∑ v : V, (1 - loopAdjWeight G u v) = (Fintype.card V : ℝ) - ((G.degree u : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sum_loopAdjWeight_eq_degree_add_one]

/-- The Kuramoto Hamiltonian
$\mathcal{E}_G(\theta) = \frac{1}{2}\sum_{u,v} w_{uv}(1 - \cos(\theta_u - \theta_v))$. -/
noncomputable def kuramotoEnergy (θ : V → Real.Angle) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, adjWeight G u v * (1 - Real.Angle.cos (θ u - θ v))

theorem kuramotoEnergy_def (θ : V → Real.Angle) :
    kuramotoEnergy G θ =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, adjWeight G u v * (1 - Real.Angle.cos (θ u - θ v)) :=
  rfl

theorem kuramotoEnergy_nonneg (θ : V → Real.Angle) : 0 ≤ kuramotoEnergy G θ := by
  rw [kuramotoEnergy_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  have hcos : Real.Angle.cos (θ u - θ v) ≤ 1 := by
    rw [← Real.Angle.cos_toReal]
    exact Real.cos_le_one _
  exact mul_nonneg (adjWeight_nonneg G u v) (sub_nonneg.mpr hcos)

@[simp]
theorem kuramotoEnergy_rotateConfig (θ : V → Real.Angle) (α : Real.Angle) :
    kuramotoEnergy G (rotateConfig θ α) = kuramotoEnergy G θ := by
  simp [kuramotoEnergy, rotateConfig, add_sub_add_right_eq_sub]

theorem isLocalMin_rotateConfig (θ : V → Real.Angle) (α : Real.Angle) :
    IsLocalMin (kuramotoEnergy G) (rotateConfig θ α) ↔ IsLocalMin (kuramotoEnergy G) θ := by
  let fwd : (V → Real.Angle) → (V → Real.Angle) := fun ψ ↦ rotateConfig ψ α
  let bwd : (V → Real.Angle) → (V → Real.Angle) := fun ψ ↦ rotateConfig ψ (-α)
  have hfwd : Continuous fwd := continuous_pi fun v ↦ (continuous_apply v).add continuous_const
  have hbwd : Continuous bwd := continuous_pi fun v ↦ (continuous_apply v).add continuous_const
  constructor
  · intro h
    have hcomp : IsLocalMin (kuramotoEnergy G ∘ fwd) θ :=
      h.comp_continuous (g := fwd) hfwd.continuousAt
    refine hcomp.congr (Filter.Eventually.of_forall fun ψ ↦ ?_)
    exact kuramotoEnergy_rotateConfig G ψ α
  · intro h
    have h0 : bwd (rotateConfig θ α) = θ := by ext v; simp [bwd]
    have h' : IsLocalMin (kuramotoEnergy G) (bwd (rotateConfig θ α)) := by rwa [h0]
    have hcomp : IsLocalMin (kuramotoEnergy G ∘ bwd) (rotateConfig θ α) :=
      h'.comp_continuous (g := bwd) hbwd.continuousAt
    refine hcomp.congr (Filter.Eventually.of_forall fun ψ ↦ ?_)
    exact kuramotoEnergy_rotateConfig G ψ (-α)

/-- A finite graph `G` is globally synchronizing if every local minimum of `kuramotoEnergy G`
is synchronized. -/
def IsGloballySynchronizing : Prop :=
  ∀ θ : V → Real.Angle, IsLocalMin (kuramotoEnergy G) θ → IsSynchronized θ

theorem isGloballySynchronizing_def :
    IsGloballySynchronizing G ↔
      ∀ θ : V → Real.Angle, IsLocalMin (kuramotoEnergy G) θ → IsSynchronized θ :=
  Iff.rfl

/-- First-order equilibrium condition `\sum_v w_{uv} \sin(\theta_u - \theta_v) = 0` for all `u`. -/
def IsEquilibrium (θ : V → Real.Angle) : Prop :=
  ∀ u : V, ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v) = 0

theorem isEquilibrium_def (θ : V → Real.Angle) :
    IsEquilibrium G θ ↔ ∀ u : V, ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v) = 0 :=
  Iff.rfl

@[simp]
theorem isEquilibrium_rotateConfig (θ : V → Real.Angle) (α : Real.Angle) :
    IsEquilibrium G (rotateConfig θ α) ↔ IsEquilibrium G θ := by
  simp [IsEquilibrium, rotateConfig]

/-- Second-order stability condition `\sum_{u,v} w_{uv}\cos(\theta_u - \theta_v)|F u - F v|^2 ≥ 0`
for every `F : V → ℂ`. -/
def IsSecondOrderStable (θ : V → Real.Angle) : Prop :=
  ∀ F : V → ℂ, 0 ≤ ∑ u : V, ∑ v : V,
    adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖F u - F v‖ ^ 2

theorem isSecondOrderStable_def (θ : V → Real.Angle) :
    IsSecondOrderStable G θ ↔
      ∀ F : V → ℂ, 0 ≤ ∑ u : V, ∑ v : V,
        adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖F u - F v‖ ^ 2 :=
  Iff.rfl

@[simp]
theorem isSecondOrderStable_rotateConfig (θ : V → Real.Angle) (α : Real.Angle) :
    IsSecondOrderStable G (rotateConfig θ α) ↔ IsSecondOrderStable G θ := by
  simp [IsSecondOrderStable, rotateConfig]

/-- Normalized minimum-degree connectivity `(minDegree G + 1) / |V|`. -/
noncomputable def connectivity : ℝ :=
  ((G.minDegree : ℝ) + 1) / (Fintype.card V : ℝ)

theorem connectivity_def :
    connectivity G = ((G.minDegree : ℝ) + 1) / (Fintype.card V : ℝ) := rfl

theorem connectivity_nonneg : 0 ≤ connectivity G := by
  rw [connectivity_def]
  positivity

theorem connectivity_eq_zero_of_isEmpty [IsEmpty V] : connectivity G = 0 := by
  simp [connectivity_def]

theorem nonempty_of_connectivity_pos (h : 0 < connectivity G) : Nonempty V := by
  by_contra hempty
  have : IsEmpty V := not_nonempty_iff.mp hempty
  rw [connectivity_eq_zero_of_isEmpty] at h
  exact lt_irrefl 0 h

theorem connectivity_pos [Nonempty V] : 0 < connectivity G := by
  rw [connectivity_def]
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  positivity

theorem connectivity_le_one [Nonempty V] : connectivity G ≤ 1 := by
  rw [connectivity_def]
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hcard]
  have hlt : G.minDegree + 1 ≤ Fintype.card V := G.minDegree_lt_card
  exact_mod_cast hlt

theorem sum_one_sub_loopAdjWeight_le [DecidableEq V] [Nonempty V]
    {μ : ℝ} (hμ : μ ≤ connectivity G) (u : V) :
    ∑ v : V, (1 - loopAdjWeight G u v) ≤ (1 - μ) * (Fintype.card V : ℝ) := by
  rw [sum_one_sub_loopAdjWeight_eq]
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdeg : (G.minDegree : ℝ) ≤ G.degree u := by exact_mod_cast G.minDegree_le_degree u
  have hμn : μ * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ) + 1 := by
    rw [connectivity_def] at hμ
    exact (le_div_iff₀ hcard).mp hμ
  linarith

end GraphDefs

/-- Critical connectivity `\mu_c` above which every finite graph is globally synchronizing. -/
noncomputable def criticalConnectivity : ℝ :=
  sInf {μ : ℝ | μ ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      μ ≤ connectivity G → IsGloballySynchronizing G}

theorem criticalConnectivity_def :
    criticalConnectivity =
      sInf {μ : ℝ | μ ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          μ ≤ connectivity G → IsGloballySynchronizing G} :=
  rfl

/-! ### Optimality conditions and connectivity criteria -/

section Optimality

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma kuramotoEnergy_line_eq (θ : V → Real.Angle) (F : V → ℝ) (t : ℝ) :
    kuramotoEnergy G (fun v ↦ θ v + ((t * F v : ℝ) : Real.Angle)) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        adjWeight G u v * (1 - Real.cos ((θ u - θ v).toReal + t * (F u - F v))) := by
  rw [kuramotoEnergy_def]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  have hcos : Real.Angle.cos ((θ u + ((t * F u : ℝ) : Real.Angle)) -
      (θ v + ((t * F v : ℝ) : Real.Angle))) =
      Real.cos ((θ u - θ v).toReal + t * (F u - F v)) := by
    rw [← Real.Angle.cos_coe, Real.Angle.coe_add, Real.Angle.coe_toReal]
    congr 1
    have hdiff : (θ u + ((t * F u : ℝ) : Real.Angle)) -
        (θ v + ((t * F v : ℝ) : Real.Angle)) =
        (θ u - θ v) + (((t * F u - t * F v : ℝ)) : Real.Angle) := by
      rw [Real.Angle.coe_sub]
      abel
    rw [hdiff, mul_sub]
  rw [hcos]

private lemma hasDerivAt_kuramotoEnergy_line (θ : V → Real.Angle) (F : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ kuramotoEnergy G (fun v ↦ θ v + ((s * F v : ℝ) : Real.Angle)))
      ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        adjWeight G u v * (F u - F v) *
          Real.sin ((θ u - θ v).toReal + t * (F u - F v))) t := by
  have hfun : (fun s ↦ kuramotoEnergy G (fun v ↦ θ v + ((s * F v : ℝ) : Real.Angle))) =
      fun s ↦ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        adjWeight G u v * (1 - Real.cos ((θ u - θ v).toReal + s * (F u - F v))) :=
    funext (kuramotoEnergy_line_eq G θ F)
  rw [hfun]
  have hd : ∀ u v : V, HasDerivAt
      (fun s ↦ adjWeight G u v * (1 - Real.cos ((θ u - θ v).toReal + s * (F u - F v))))
      (adjWeight G u v * (F u - F v) *
        Real.sin ((θ u - θ v).toReal + t * (F u - F v))) t := by
    intro u v
    have harg : HasDerivAt (fun s : ℝ ↦ (θ u - θ v).toReal + s * (F u - F v)) (F u - F v) t := by
      simpa using ((hasDerivAt_id t).mul_const (F u - F v)).const_add (θ u - θ v).toReal
    have hcos := harg.cos
    have hsub := hcos.const_sub 1
    have hmul := hsub.const_mul (adjWeight G u v)
    convert hmul using 1
    ring
  have hsum : HasDerivAt (fun s ↦ ∑ u : V, ∑ v : V,
      adjWeight G u v * (1 - Real.cos ((θ u - θ v).toReal + s * (F u - F v))))
      (∑ u : V, ∑ v : V, adjWeight G u v * (F u - F v) *
        Real.sin ((θ u - θ v).toReal + t * (F u - F v))) t :=
    HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ hd u v
  simpa using hsum.const_mul (1 / 2 : ℝ)

private lemma hasDerivAt_kuramotoEnergy_line_deriv (θ : V → Real.Angle) (F : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ kuramotoEnergy G
        (fun v ↦ θ v + ((r * F v : ℝ) : Real.Angle))) s)
      ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        adjWeight G u v * (F u - F v) ^ 2 *
          Real.cos ((θ u - θ v).toReal + t * (F u - F v))) t := by
  have heq : deriv (fun r ↦ kuramotoEnergy G (fun v ↦ θ v + ((r * F v : ℝ) : Real.Angle))) =
      fun s ↦ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        adjWeight G u v * (F u - F v) *
          Real.sin ((θ u - θ v).toReal + s * (F u - F v)) := by
    ext s
    exact (hasDerivAt_kuramotoEnergy_line G θ F s).deriv
  rw [heq]
  have hd : ∀ u v : V, HasDerivAt
      (fun s ↦ adjWeight G u v * (F u - F v) *
        Real.sin ((θ u - θ v).toReal + s * (F u - F v)))
      (adjWeight G u v * (F u - F v) ^ 2 *
        Real.cos ((θ u - θ v).toReal + t * (F u - F v))) t := by
    intro u v
    have harg : HasDerivAt (fun s : ℝ ↦ (θ u - θ v).toReal + s * (F u - F v)) (F u - F v) t := by
      simpa using ((hasDerivAt_id t).mul_const (F u - F v)).const_add (θ u - θ v).toReal
    have hsin := harg.sin
    have hmul := hsin.const_mul (adjWeight G u v * (F u - F v))
    convert hmul using 1
    ring
  have hsum : HasDerivAt (fun s ↦ ∑ u : V, ∑ v : V,
      adjWeight G u v * (F u - F v) *
        Real.sin ((θ u - θ v).toReal + s * (F u - F v)))
      (∑ u : V, ∑ v : V, adjWeight G u v * (F u - F v) ^ 2 *
        Real.cos ((θ u - θ v).toReal + t * (F u - F v))) t :=
    HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ hd u v
  simpa using hsum.const_mul (1 / 2 : ℝ)

private lemma symmetrize_first_deriv (θ : V → Real.Angle) (F : V → ℝ) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      adjWeight G u v * (F u - F v) * Real.Angle.sin (θ u - θ v) =
      ∑ u : V, F u * ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v) := by
  have hsplit : ∀ u v : V,
      adjWeight G u v * (F u - F v) * Real.Angle.sin (θ u - θ v) =
        F u * (adjWeight G u v * Real.Angle.sin (θ u - θ v)) -
          F v * (adjWeight G u v * Real.Angle.sin (θ u - θ v)) := fun u v ↦ by ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hswap : (∑ u : V, ∑ v : V, F v * (adjWeight G u v * Real.Angle.sin (θ u - θ v))) =
      -(∑ u : V, ∑ v : V, F u * (adjWeight G u v * Real.Angle.sin (θ u - θ v))) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [adjWeight_symm G u v, show θ u - θ v = -(θ v - θ u) by abel, Real.Angle.sin_neg]
    ring
  rw [hswap]
  have hfac : ∀ u : V, (∑ v : V, F u * (adjWeight G u v * Real.Angle.sin (θ u - θ v))) =
      F u * ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v) :=
    fun u ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hfac]
  ring

/-- Every local minimum of `kuramotoEnergy G` satisfies the first-order equilibrium equations. -/
theorem isEquilibrium_of_isLocalMin {θ : V → Real.Angle}
    (hmin : IsLocalMin (kuramotoEnergy G) θ) : IsEquilibrium G θ := by
  classical
  intro u₀
  let F : V → ℝ := Pi.single u₀ 1
  let line : ℝ → (V → Real.Angle) := fun t v ↦ θ v + ((t * F v : ℝ) : Real.Angle)
  have hcont : Continuous line := continuous_pi fun v ↦
    continuous_const.add (Real.Angle.continuous_coe.comp (continuous_id.mul continuous_const))
  have h0 : line 0 = θ := by ext v; simp [line]
  have hmin0 : IsLocalMin (kuramotoEnergy G) (line 0) := by rwa [h0]
  have hlmin : IsLocalMin (fun t ↦ kuramotoEnergy G (line t)) 0 :=
    hmin0.comp_continuous (g := line) hcont.continuousAt
  have hd := hasDerivAt_kuramotoEnergy_line G θ F 0
  have hzero : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      adjWeight G u v * (F u - F v) * Real.sin ((θ u - θ v).toReal + 0 * (F u - F v)) = 0 :=
    IsLocalMin.hasDerivAt_eq_zero hlmin hd
  simp only [zero_mul, add_zero, Real.Angle.sin_toReal] at hzero
  rw [symmetrize_first_deriv] at hzero
  have hsingle : (∑ u : V, F u * ∑ v : V, adjWeight G u v * Real.Angle.sin (θ u - θ v)) =
      ∑ v : V, adjWeight G u₀ v * Real.Angle.sin (θ u₀ - θ v) := by
    simp [F, Pi.single_apply]
  linarith

private lemma real_second_order_of_isLocalMin {θ : V → Real.Angle}
    (hmin : IsLocalMin (kuramotoEnergy G) θ) (F : V → ℝ) :
    0 ≤ ∑ u : V, ∑ v : V, adjWeight G u v * Real.Angle.cos (θ u - θ v) * (F u - F v) ^ 2 := by
  let line : ℝ → (V → Real.Angle) := fun t v ↦ θ v + ((t * F v : ℝ) : Real.Angle)
  have hcont : Continuous line := continuous_pi fun v ↦
    continuous_const.add (Real.Angle.continuous_coe.comp (continuous_id.mul continuous_const))
  have h0 : line 0 = θ := by ext v; simp [line]
  have hmin0 : IsLocalMin (kuramotoEnergy G) (line 0) := by rwa [h0]
  have hlmin : IsLocalMin (fun t ↦ kuramotoEnergy G (line t)) 0 :=
    hmin0.comp_continuous (g := line) hcont.continuousAt
  have hf1 : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun s ↦ kuramotoEnergy G (line s)) t :=
    Filter.Eventually.of_forall fun t ↦ (hasDerivAt_kuramotoEnergy_line G θ F t).differentiableAt
  have hf2 : DifferentiableAt ℝ (deriv (fun s ↦ kuramotoEnergy G (line s))) 0 :=
    (hasDerivAt_kuramotoEnergy_line_deriv G θ F 0).differentiableAt
  have hnonneg : 0 ≤ deriv (deriv (fun s ↦ kuramotoEnergy G (line s))) 0 :=
    ContDiff.second_deriv_nonneg_of_isLocalMin hf1 hf2 hlmin
  rw [(hasDerivAt_kuramotoEnergy_line_deriv G θ F 0).deriv] at hnonneg
  simp only [zero_mul, add_zero, Real.Angle.cos_toReal] at hnonneg
  have hrewrite : (∑ u : V, ∑ v : V,
      adjWeight G u v * (F u - F v) ^ 2 * Real.Angle.cos (θ u - θ v)) =
      ∑ u : V, ∑ v : V, adjWeight G u v * Real.Angle.cos (θ u - θ v) * (F u - F v) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

/-- Every local minimum of `kuramotoEnergy G` satisfies the second-order Hessian stability
condition. -/
theorem isSecondOrderStable_of_isLocalMin {θ : V → Real.Angle}
    (hmin : IsLocalMin (kuramotoEnergy G) θ) : IsSecondOrderStable G θ := by
  intro F
  have hre := real_second_order_of_isLocalMin G hmin (fun v ↦ (F v).re)
  have him := real_second_order_of_isLocalMin G hmin (fun v ↦ (F v).im)
  have hnorm_sq : ∀ u v : V,
      ‖F u - F v‖ ^ 2 = ((F u).re - (F v).re) ^ 2 + ((F u).im - (F v).im) ^ 2 := by
    intro u v
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, sq]
  simp_rw [hnorm_sq, mul_add, Finset.sum_add_distrib]
  linarith

/-- If `μ(G) > 1 / 2`, then `G` is connected. -/
theorem connected_of_half_lt_connectivity (h : (1 / 2 : ℝ) < connectivity G) : G.Connected := by
  classical
  have hpos : 0 < connectivity G := lt_trans (by norm_num) h
  have hne : Nonempty V := nonempty_of_connectivity_pos G hpos
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (@Fintype.card_pos V _ hne)
  rw [connectivity_def, div_lt_div_iff₀ (by norm_num) hcard] at h
  have hdeg_nat : Fintype.card V < 2 * G.minDegree + 2 := by
    have : (Fintype.card V : ℝ) < 2 * ((G.minDegree : ℝ) + 1) := by linarith
    exact_mod_cast this
  refine @SimpleGraph.Connected.mk _ G ?_ hne
  intro u v
  by_cases huv : u = v
  · subst huv; rfl
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · have hu_mem : u ∉ G.neighborFinset u := G.notMem_neighborFinset_self u
      have hv_mem : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
      let A : Finset V := insert u (G.neighborFinset u)
      let B : Finset V := insert v (G.neighborFinset v)
      have hA : A.card = G.degree u + 1 := by
        rw [Finset.card_insert_of_notMem hu_mem, SimpleGraph.card_neighborFinset_eq_degree]
      have hB : B.card = G.degree v + 1 := by
        rw [Finset.card_insert_of_notMem hv_mem, SimpleGraph.card_neighborFinset_eq_degree]
      have hsum : Fintype.card V < A.card + B.card := by
        have hdu := G.minDegree_le_degree u
        have hdv := G.minDegree_le_degree v
        omega
      have hunion : (A ∪ B).card ≤ Fintype.card V := Finset.card_le_univ _
      have hinter : (A ∩ B).Nonempty := by
        rw [← Finset.card_pos]
        have hinc := Finset.card_union_add_card_inter A B
        omega
      obtain ⟨w, hw⟩ := hinter
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert] at hw
      rcases hw.1 with rfl | hwu
      · rcases hw.2 with huv' | hwv
        · exact absurd huv' huv
        · exact ((G.mem_neighborFinset v w).mp hwv).symm.reachable
      · rcases hw.2 with rfl | hwv
        · exact ((G.mem_neighborFinset u w).mp hwu).reachable
        · exact ((G.mem_neighborFinset u w).mp hwu).reachable.trans
            ((G.mem_neighborFinset v w).mp hwv).symm.reachable

end Optimality

/-! ### Graph isomorphism invariance -/

section IsoInvariance

variable {V W : Type*} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem kuramotoEnergy_comp_iso (e : G ≃g H) (ψ : W → Real.Angle) :
    kuramotoEnergy G (ψ ∘ e) = kuramotoEnergy H ψ := by
  rw [kuramotoEnergy_def, kuramotoEnergy_def]
  congr 1
  rw [← Equiv.sum_comp e.toEquiv (fun w ↦ ∑ w' : W,
      adjWeight H w w' * (1 - Real.Angle.cos (ψ w - ψ w')))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Equiv.sum_comp e.toEquiv (fun w' ↦
      adjWeight H (e.toEquiv u) w' * (1 - Real.Angle.cos (ψ (e.toEquiv u) - ψ w')))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [adjWeight, Function.comp_apply, RelIso.coe_fn_toEquiv, e.map_rel_iff]

theorem isLocalMin_comp_iso (e : G ≃g H) (ψ : W → Real.Angle) :
    IsLocalMin (kuramotoEnergy G) (ψ ∘ e) ↔ IsLocalMin (kuramotoEnergy H) ψ := by
  let pullback : (W → Real.Angle) → (V → Real.Angle) := fun ϕ ↦ ϕ ∘ e
  let pushforward : (V → Real.Angle) → (W → Real.Angle) := fun ϕ ↦ ϕ ∘ e.symm
  have hpull : Continuous pullback := continuous_pi fun v ↦ continuous_apply (e v)
  have hpush : Continuous pushforward := continuous_pi fun w ↦ continuous_apply (e.symm w)
  constructor
  · intro h
    have hcomp : IsLocalMin (kuramotoEnergy G ∘ pullback) ψ :=
      h.comp_continuous (g := pullback) hpull.continuousAt
    refine hcomp.congr (Filter.Eventually.of_forall fun ϕ ↦ ?_)
    exact kuramotoEnergy_comp_iso e ϕ
  · intro h
    have h0 : pushforward (ψ ∘ e) = ψ := by ext w; simp [pushforward]
    have h' : IsLocalMin (kuramotoEnergy H) (pushforward (ψ ∘ e)) := by rwa [h0]
    have hcomp : IsLocalMin (kuramotoEnergy H ∘ pushforward) (ψ ∘ e) :=
      h'.comp_continuous (g := pushforward) hpush.continuousAt
    refine hcomp.congr (Filter.Eventually.of_forall fun ϕ ↦ ?_)
    change kuramotoEnergy H (ϕ ∘ e.symm) = kuramotoEnergy G ϕ
    have hcomp' : (ϕ ∘ e.symm) ∘ e = ϕ := by ext v; simp
    rw [← kuramotoEnergy_comp_iso e (ϕ ∘ e.symm), hcomp']

/-- Normalized connectivity `μ` is invariant under graph isomorphisms. -/
theorem connectivity_of_iso (e : G ≃g H) : connectivity G = connectivity H := by
  rw [connectivity_def, connectivity_def, e.minDegree_eq, Fintype.card_congr e.toEquiv]

/-- Global synchronization is invariant under graph isomorphisms. -/
theorem isGloballySynchronizing_of_iso (e : G ≃g H) :
    IsGloballySynchronizing G ↔ IsGloballySynchronizing H := by
  constructor
  · intro hG ψ hmin u w
    have hmin' : IsLocalMin (kuramotoEnergy G) (ψ ∘ e) := (isLocalMin_comp_iso e ψ).mpr hmin
    have hsync := hG (ψ ∘ e) hmin' (e.symm u) (e.symm w)
    simpa using hsync
  · intro hH θ hmin u v
    have hθ : ((θ ∘ e.symm) ∘ e) = θ := by ext x; simp
    have hmin' : IsLocalMin (kuramotoEnergy H) (θ ∘ e.symm) :=
      (isLocalMin_comp_iso e (θ ∘ e.symm)).mp (by rwa [hθ])
    have hsync := hH (θ ∘ e.symm) hmin' (e u) (e v)
    simpa using hsync

end IsoInvariance

/-! ### Order parameters, quadratic test polynomial, and Hessian quadratic form -/

section OrderParametersAndQuadForm

variable {V : Type*}

/-- First complex Kuramoto order parameter `\rho_1(\theta) = |V|^{-1} \sum_v e^{i\theta_v}`. -/
noncomputable def orderParam1 [Fintype V] (θ : V → Real.Angle) : ℂ :=
  ((Fintype.card V : ℝ)⁻¹ : ℂ) * ∑ v : V, phaseVec (θ v)

/-- Second complex Kuramoto order parameter `\rho_2(\theta) = |V|^{-1} \sum_v e^{2i\theta_v}`. -/
noncomputable def orderParam2 [Fintype V] (θ : V → Real.Angle) : ℂ :=
  ((Fintype.card V : ℝ)⁻¹ : ℂ) * ∑ v : V, phaseVec ((2 : ℕ) • θ v)

/-- Quadratic cosine expression `C(x) = \cos x - \cos^2 x`. -/
noncomputable def cFunc (x : Real.Angle) : ℝ :=
  Real.Angle.cos x - Real.Angle.cos x ^ 2

/-- Hessian quadratic form
`\mathcal{Q}_{S_1 \times S_2}(H) = \sum_{u \in S_1} \sum_{v \in S_2}
w_{uv}\cos(\theta_u - \theta_v)|H(u) - H(v)|^2`. -/
noncomputable def quadForm (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → Real.Angle)
    (S₁ S₂ : Finset V) (H : V → ℂ) : ℝ :=
  ∑ u ∈ S₁, ∑ v ∈ S₂, adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖H u - H v‖ ^ 2

theorem orderParam1_def [Fintype V] (θ : V → Real.Angle) :
    orderParam1 θ = ((Fintype.card V : ℝ)⁻¹ : ℂ) * ∑ v : V, phaseVec (θ v) := rfl

theorem orderParam2_def [Fintype V] (θ : V → Real.Angle) :
    orderParam2 θ = ((Fintype.card V : ℝ)⁻¹ : ℂ) * ∑ v : V, phaseVec ((2 : ℕ) • θ v) := rfl

theorem cFunc_def (x : Real.Angle) :
    cFunc x = Real.Angle.cos x - Real.Angle.cos x ^ 2 := rfl

theorem quadForm_def (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → Real.Angle)
    (S₁ S₂ : Finset V) (H : V → ℂ) :
    quadForm G θ S₁ S₂ H =
      ∑ u ∈ S₁, ∑ v ∈ S₂, adjWeight G u v * Real.Angle.cos (θ u - θ v) * ‖H u - H v‖ ^ 2 :=
  rfl

@[simp]
theorem cFunc_zero : cFunc 0 = 0 := by simp [cFunc]

@[simp]
theorem cFunc_neg (x : Real.Angle) : cFunc (-x) = cFunc x := by simp [cFunc]

@[simp]
theorem cFunc_pi : cFunc (Real.pi : Real.Angle) = -2 := by
  simp [cFunc]
  norm_num

theorem cFunc_add_two_eq (x : Real.Angle) :
    cFunc x + 2 = (1 + Real.Angle.cos x) * (2 - Real.Angle.cos x) := by
  rw [cFunc_def]
  ring

theorem cFunc_ge_neg_two (x : Real.Angle) : -2 ≤ cFunc x := by
  have hcos_lb : -1 ≤ Real.Angle.cos x := by
    rw [← Real.Angle.cos_toReal]; exact Real.neg_one_le_cos _
  have hcos_ub : Real.Angle.cos x ≤ 1 := by
    rw [← Real.Angle.cos_toReal]; exact Real.cos_le_one _
  have h1 : 0 ≤ 1 + Real.Angle.cos x := by linarith
  have h2 : 0 ≤ 2 - Real.Angle.cos x := by linarith
  have hmul : 0 ≤ cFunc x + 2 := by
    rw [cFunc_add_two_eq]
    exact mul_nonneg h1 h2
  linarith

theorem cFunc_ge_neg_two_mul_abs (x : Real.Angle) : -(2 * |Real.Angle.cos x|) ≤ cFunc x := by
  rw [cFunc_def]
  have hcos_lb : -1 ≤ Real.Angle.cos x := by
    rw [← Real.Angle.cos_toReal]; exact Real.neg_one_le_cos _
  have hcos_ub : Real.Angle.cos x ≤ 1 := by
    rw [← Real.Angle.cos_toReal]; exact Real.cos_le_one _
  have hcos : |Real.Angle.cos x| ≤ 1 := abs_le.mpr ⟨hcos_lb, hcos_ub⟩
  have hsq : Real.Angle.cos x ^ 2 ≤ |Real.Angle.cos x| := by
    calc Real.Angle.cos x ^ 2 = |Real.Angle.cos x| * |Real.Angle.cos x| := by
          rw [← sq_abs, sq]
      _ ≤ 1 * |Real.Angle.cos x| := mul_le_mul_of_nonneg_right hcos (abs_nonneg _)
      _ = |Real.Angle.cos x| := one_mul _
  have hneg : -|Real.Angle.cos x| ≤ Real.Angle.cos x := neg_abs_le _
  linarith

theorem norm_orderParam1_le_one [Fintype V] (θ : V → Real.Angle) :
    ‖orderParam1 θ‖ ≤ 1 := by
  by_cases hcard : Fintype.card V = 0
  · simp [orderParam1_def, hcard]
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [orderParam1_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
    calc (Fintype.card V : ℝ)⁻¹ * ‖∑ v : V, phaseVec (θ v)‖
        ≤ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ‖phaseVec (θ v)‖ := by
          gcongr
          exact norm_sum_le _ _
      _ = (Fintype.card V : ℝ)⁻¹ * ∑ _v : V, (1 : ℝ) := by simp
      _ = 1 := by simp [hpos.ne']

theorem norm_orderParam2_le_one [Fintype V] (θ : V → Real.Angle) :
    ‖orderParam2 θ‖ ≤ 1 := by
  by_cases hcard : Fintype.card V = 0
  · simp [orderParam2_def, hcard]
  · have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [orderParam2_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
    calc (Fintype.card V : ℝ)⁻¹ * ‖∑ v : V, phaseVec ((2 : ℕ) • θ v)‖
        ≤ (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ‖phaseVec ((2 : ℕ) • θ v)‖ := by
          gcongr
          exact norm_sum_le _ _
      _ = (Fintype.card V : ℝ)⁻¹ * ∑ _v : V, (1 : ℝ) := by simp
      _ = 1 := by simp [hpos.ne']

theorem orderParam1_rotateConfig [Fintype V] (θ : V → Real.Angle) (α : Real.Angle) :
    orderParam1 (rotateConfig θ α) = phaseVec α * orderParam1 θ := by
  simp only [orderParam1_def, rotateConfig_apply, add_comm _ α, phaseVec_add, ← Finset.mul_sum]
  ring

@[simp]
theorem norm_orderParam1_rotateConfig [Fintype V] (θ : V → Real.Angle) (α : Real.Angle) :
    ‖orderParam1 (rotateConfig θ α)‖ = ‖orderParam1 θ‖ := by
  rw [orderParam1_rotateConfig, norm_mul, norm_phaseVec, one_mul]

theorem orderParam2_rotateConfig [Fintype V] (θ : V → Real.Angle) (α : Real.Angle) :
    orderParam2 (rotateConfig θ α) = phaseVec ((2 : ℕ) • α) * orderParam2 θ := by
  simp only [orderParam2_def, rotateConfig_apply, nsmul_add, add_comm _ ((2 : ℕ) • α),
    phaseVec_add, ← Finset.mul_sum]
  ring

@[simp]
theorem norm_orderParam2_rotateConfig [Fintype V] (θ : V → Real.Angle) (α : Real.Angle) :
    ‖orderParam2 (rotateConfig θ α)‖ = ‖orderParam2 θ‖ := by
  rw [orderParam2_rotateConfig, norm_mul, norm_phaseVec, one_mul]

/-- Any configuration can be globally rotated so that its first order parameter `ρ₁` is real
and nonnegative. -/
theorem exists_rotateConfig_orderParam1_eq_norm [Fintype V] (θ : V → Real.Angle) :
    ∃ α : Real.Angle, orderParam1 (rotateConfig θ α) = (‖orderParam1 θ‖ : ℂ) := by
  let z : ℂ := orderParam1 θ
  refine ⟨((-Complex.arg z : ℝ) : Real.Angle), ?_⟩
  rw [orderParam1_rotateConfig, phaseVec_coe]
  have hz : (‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  have hexp : Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) *
      Complex.exp (Complex.arg z * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have hzero : Complex.I * ((-Complex.arg z : ℝ) : ℂ) + Complex.arg z * Complex.I = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero]
  calc Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) * z
      = Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) *
          ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I)) := by rw [hz]
    _ = (‖z‖ : ℂ) * (Complex.exp (Complex.I * ((-Complex.arg z : ℝ) : ℂ)) *
          Complex.exp (Complex.arg z * Complex.I)) := by ring
    _ = (‖z‖ : ℂ) := by rw [hexp, mul_one]

/-- Compatibility of `orderParam1` with `Dynamics.kuramotoMeanField`. -/
theorem orderParam1_fin_eq_kuramotoMeanField (n : ℕ) (ϕ : Fin n → ℝ) :
    orderParam1 (fun j : Fin n ↦ (ϕ j : Real.Angle)) = Dynamics.kuramotoMeanField n ϕ := by
  rw [orderParam1_def, Dynamics.kuramotoMeanField_def, Fintype.card_fin]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ phaseVec_coe (ϕ j)

section QuadFormProps

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem quadForm_symm (θ : V → Real.Angle) (S₁ S₂ : Finset V) (H : V → ℂ) :
    quadForm G θ S₁ S₂ H = quadForm G θ S₂ S₁ H := by
  rw [quadForm_def, quadForm_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [adjWeight_symm G u v, show θ u - θ v = -(θ v - θ u) by abel, Real.Angle.cos_neg,
    norm_sub_rev (H u) (H v)]

theorem quadForm_rotateConfig (θ : V → Real.Angle) (α : Real.Angle)
    (S₁ S₂ : Finset V) (H : V → ℂ) :
    quadForm G (rotateConfig θ α) S₁ S₂ H = quadForm G θ S₁ S₂ H := by
  simp [quadForm_def, rotateConfig_apply, add_sub_add_right_eq_sub]

theorem quadForm_univ_nonneg_of_isSecondOrderStable [Fintype V] {θ : V → Real.Angle}
    (h2 : IsSecondOrderStable G θ) (H : V → ℂ) :
    0 ≤ quadForm G θ Finset.univ Finset.univ H :=
  h2 H

theorem quadForm_union_left [DecidableEq V] (θ : V → Real.Angle)
    {S₁ S₂ T : Finset V} (hdisj : Disjoint S₁ S₂) (H : V → ℂ) :
    quadForm G θ (S₁ ∪ S₂) T H = quadForm G θ S₁ T H + quadForm G θ S₂ T H := by
  simp only [quadForm_def, Finset.sum_union hdisj]

theorem quadForm_union_right [DecidableEq V] (θ : V → Real.Angle)
    {S T₁ T₂ : Finset V} (hdisj : Disjoint T₁ T₂) (H : V → ℂ) :
    quadForm G θ S (T₁ ∪ T₂) H = quadForm G θ S T₁ H + quadForm G θ S T₂ H := by
  simp only [quadForm_def, Finset.sum_union hdisj, Finset.sum_add_distrib]

end QuadFormProps

end OrderParametersAndQuadForm

end Papers.arxiv_2608_20010
