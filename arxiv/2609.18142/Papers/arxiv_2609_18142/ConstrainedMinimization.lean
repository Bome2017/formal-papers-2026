/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ji, Kai Sheng, "Sharp Born--Infeld
   Sobolev inequality and extremal functions on the lattice graph $\mathbb Z^N$",
   arXiv:2609.18142, https://arxiv.org/abs/2609.18142. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2609_18142.Functional

import PaperLib.Analysis.Sobolev.Discrete.Riesz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Constrained Minimization, Born--Infeld Rearrangement, and Quotient Semicontinuity on `ℤ^N`

This module formalizes the constrained minimization analysis on the integer lattice graph
$\mathbb{Z}^N$ ($N \ge 3$) for the supercritical Born--Infeld Sobolev problem ($\alpha > 2^*$):

1. **Constrained energy level $m(t)$**: `Papers.arxiv_2609_18142.constrainedMin`,
   lower-boundedness,
   nonemptiness of the admissible sphere for $\alpha > 2$ and $t > 0$, nonnegativity, and
   variational comparison bounds.
2. **Born--Infeld Pólya--Szegő inequality**: regularized convex energy kernels
   `Papers.arxiv_2609_18142.regEnergyKernel` ($H_n$), $C^1$ regularity, monotonicity, and
   convexity on
   $[0, \infty)$, convexity and monotonicity of $s \mapsto H_n(s^2)$, pointwise comparison bounds,
   pointwise convergence as $n \to \infty$, and
   `Papers.arxiv_2609_18142.exists_latticeSchwarzRearr_admissible` showing $u^* \in X \cap \Sigma$
   and
   $J(u^*) \le J(u)$ for every $u \in X$.
3. **Attainment of $m(t)$**: `Papers.arxiv_2609_18142.exists_minimizer_constrainedMin`, proving
   that for
   $\alpha > 2^*$ and $t > 0$, $m(t)$ is attained in $X \cap \Sigma$.
4. **Quotient characterization of $C_{N,\alpha}$**:
   `Papers.arxiv_2609_18142.optimalConst_eq_sInf_constrainedMin_div`, expressing
   $C_{N,\alpha} = \inf_{t > 0} m(t) / t^{p_\alpha}$ for $\alpha > 2^*$.
5. **Lower semicontinuity of $t \mapsto m(t) / t^{p_\alpha}$**: sequential `EReal` lower
   semicontinuity `Papers.arxiv_2609_18142.constrainedMin_div_le_liminf` and topological lower
   semicontinuity `Papers.arxiv_2609_18142.lowerSemicontinuousOn_constrainedMin_div` on $(0,
   \infty)$.

## Main declarations

- `Papers.arxiv_2609_18142.constrainedMin`, `Papers.arxiv_2609_18142.constrainedMin_nonneg`,
  `Papers.arxiv_2609_18142.constrainedMin_le_of_mem`,
  `Papers.arxiv_2609_18142.constrainedMin_set_nonempty`,
  `Papers.arxiv_2609_18142.constrainedMin_bddBelow`.
- `Papers.arxiv_2609_18142.regEnergyKernel`,
  `Papers.arxiv_2609_18142.continuousOn_regEnergyKernel`,
  `Papers.arxiv_2609_18142.hasDerivAt_regEnergyKernel`,
  `Papers.arxiv_2609_18142.monotoneOn_regEnergyKernel`,
  `Papers.arxiv_2609_18142.convexOn_regEnergyKernel`,
  `Papers.arxiv_2609_18142.monotoneOn_regEnergyKernel_sq`,
  `Papers.arxiv_2609_18142.convexOn_regEnergyKernel_sq`,
  `Papers.arxiv_2609_18142.regEnergyKernel_two_ge_half`,
  `Papers.arxiv_2609_18142.regEnergyKernel_le_one`,
  `Papers.arxiv_2609_18142.regEnergyKernel_le_self`,
  `Papers.arxiv_2609_18142.tendsto_regEnergyKernel`,
  `Papers.arxiv_2609_18142.tendsto_regEnergyKernel_atTop_of_one_lt`,
  `Papers.arxiv_2609_18142.exists_latticeSchwarzRearr_admissible`.
- `Papers.arxiv_2609_18142.exists_minimizer_constrainedMin`.
- `Papers.arxiv_2609_18142.optimalConst_le_constrainedMin_div`,
  `Papers.arxiv_2609_18142.optimalConst_eq_sInf_constrainedMin_div`.
- `Papers.arxiv_2609_18142.constrainedMin_div_le_liminf`,
  `Papers.arxiv_2609_18142.lowerSemicontinuousOn_constrainedMin_div`.

## Source correspondence

Formalizes Section 4.1 of
`Sharp_Born-Infeld_Sobolev_Inequality_and_Extremal_Functions_on_the_Lattice_Graph_ZN.tex`
(`arXiv:2609.18142`, Lemma 4.1, Proposition 4.2, Proposition 4.3, Lemma 4.4).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2609_18142

open DiscreteSobolev

/-! ### 1. Constrained minimization level `m(t)` (`constrainedMin`) -/

section ConstrainedMin

/-- The constrained Born--Infeld minimization level
`m(t) = inf {J(u) : u ∈ X ∩ ℓ^α(ℤ^N), ∑_x |u(x)| ^ α = t ^ α}` (`3 ≤ N`). -/
noncomputable def constrainedMin {N : ℕ} (hN : 3 ≤ N) (α t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ admissibleSet N,
    Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
      (ENNReal.ofReal α) ∧
    (∑' x : Fin N → ℤ,
      |LatticeD1p.toFun (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) u x| ^ α = t ^ α) ∧
    r = bornInfeldEnergy u}

/-- Definitional unfolding of `Papers.arxiv_2609_18142.constrainedMin`. -/
lemma constrainedMin_def {N : ℕ} (hN : 3 ≤ N) (α t : ℝ) :
    constrainedMin hN α t =
      sInf {r : ℝ | ∃ u ∈ admissibleSet N,
        Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
          (ENNReal.ofReal α) ∧
        (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u x| ^ α = t ^ α) ∧
        r = bornInfeldEnergy u} :=
  rfl

/-- Lower-boundedness (by `0`) of the energy set defining `constrainedMin`. -/
theorem constrainedMin_bddBelow {N : ℕ} (hN : 3 ≤ N) (α t : ℝ) :
    BddBelow {r : ℝ | ∃ u ∈ admissibleSet N,
      Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
        (ENNReal.ofReal α) ∧
      (∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ α = t ^ α) ∧
      r = bornInfeldEnergy u} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, _, _, _, rfl⟩
  exact bornInfeldEnergy_nonneg u

/-- Nonemptiness of the constrained admissible energy set for `3 ≤ N`, `2 < α`, and `0 < t`. -/
theorem constrainedMin_set_nonempty {N : ℕ} (hN : 3 ≤ N) {α t : ℝ} (hα : 2 < α) (ht : 0 < t) :
    {r : ℝ | ∃ u ∈ admissibleSet N,
      Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
        (ENNReal.ofReal α) ∧
      (∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ α = t ^ α) ∧
      r = bornInfeldEnergy u}.Nonempty := by
  obtain ⟨u, hu_adm, hu_lp, hu_tsum⟩ := exists_mem_admissibleSet_tsum_rpow_eq hN hα ht
  exact ⟨bornInfeldEnergy u, u, hu_adm, hu_lp, hu_tsum, rfl⟩

/-- Nonnegativity of `constrainedMin hN α t`. -/
theorem constrainedMin_nonneg {N : ℕ} (hN : 3 ≤ N) (α t : ℝ) :
    0 ≤ constrainedMin hN α t := by
  rw [constrainedMin_def]
  exact Real.sInf_nonneg fun _ ⟨u, _, _, _, hr⟩ ↦ hr ▸ bornInfeldEnergy_nonneg u

/-- Variational upper bound `constrainedMin hN α t ≤ bornInfeldEnergy u` for any admissible `u`
with `ℓ^α` norm power `t ^ α`. -/
theorem constrainedMin_le_of_mem {N : ℕ} (hN : 3 ≤ N) {α t : ℝ}
    {u : LatticeD1p N 2 (by norm_num)} (hu : u ∈ admissibleSet N)
    (hℓp : Memℓp (LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
      (ENNReal.ofReal α))
    (htsum : ∑' x : Fin N → ℤ,
      |LatticeD1p.toFun (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) u x| ^ α = t ^ α) :
    constrainedMin hN α t ≤ bornInfeldEnergy u := by
  rw [constrainedMin_def]
  exact csInf_le (constrainedMin_bddBelow hN α t) ⟨u, hu, hℓp, htsum, rfl⟩

end ConstrainedMin

/-! ### 2. Regularized convex kernels `H_n` and Born--Infeld Pólya--Szegő inequality -/

section EnergyRearrangement

/-- Regularized convex approximation `H_n(b)` (`2 ≤ n`) to the Born--Infeld kernel `1 - √(1 - b)`,
continuing affinely with slope `n / 2` for `b ≥ 1 - n⁻²`. -/
noncomputable def regEnergyKernel (n : ℕ) (b : ℝ) : ℝ :=
  if b < 1 - ((n : ℝ)⁻¹) ^ 2 then
    1 - √(1 - b)
  else
    1 - (n : ℝ)⁻¹ + ((n : ℝ) / 2) * (b - 1 + ((n : ℝ)⁻¹) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2609_18142.regEnergyKernel`. -/
lemma regEnergyKernel_def (n : ℕ) (b : ℝ) :
    regEnergyKernel n b =
      if b < 1 - ((n : ℝ)⁻¹) ^ 2 then
        1 - √(1 - b)
      else
        1 - (n : ℝ)⁻¹ + ((n : ℝ) / 2) * (b - 1 + ((n : ℝ)⁻¹) ^ 2) :=
  rfl

private lemma inv_sq_le_quarter {n : ℕ} (hn : 2 ≤ n) : ((n : ℝ)⁻¹) ^ 2 ≤ 1 / 4 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hn2
  nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (n : ℝ))]

/-- For `2 ≤ n`, `regEnergyKernel n 0 = 0`. -/
theorem regEnergyKernel_zero {n : ℕ} (hn : 2 ≤ n) : regEnergyKernel n 0 = 0 := by
  have hlt : (0 : ℝ) < 1 - ((n : ℝ)⁻¹) ^ 2 := by linarith [inv_sq_le_quarter hn]
  rw [regEnergyKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  norm_num

private lemma hasDerivAt_one_sub_sqrt {b : ℝ} (hb : b < 1) :
    HasDerivAt (fun x : ℝ ↦ 1 - √(1 - x)) (1 / (2 * √(1 - b))) b := by
  have hpos : 0 < 1 - b := sub_pos.mpr hb
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) b := (hasDerivAt_id b).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ √(1 - x)) ((1 / (2 * √(1 - b))) * (-1)) b :=
    (Real.hasDerivAt_sqrt hpos.ne').comp b h1
  exact (h2.const_sub (1 : ℝ)).congr_deriv (by ring)

/-- Explicit derivative of `regEnergyKernel n` (`2 ≤ n`), including across the join point
`1 - n⁻²`. -/
theorem hasDerivAt_regEnergyKernel {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    HasDerivAt (regEnergyKernel n)
      (if b < 1 - ((n : ℝ)⁻¹) ^ 2 then 1 / (2 * √(1 - b)) else (n : ℝ) / 2) b := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set bn : ℝ := 1 - ((n : ℝ)⁻¹) ^ 2
  have hbn_lt1 : bn < 1 := by
    dsimp [bn]
    nlinarith [sq_pos_of_pos (inv_pos.mpr hn0)]
  rcases lt_trichotomy b bn with hlt | rfl | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    refine (hasDerivAt_one_sub_sqrt (hlt.trans hbn_lt1)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with x (hx : x < bn)
    rw [regEnergyKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl bn)]
    have hsqrt_bn : √(1 - bn) = (n : ℝ)⁻¹ := by
      have h1 : 1 - bn = ((n : ℝ)⁻¹) ^ 2 := by dsimp [bn]; ring
      rw [h1, Real.sqrt_sq (inv_nonneg.mpr hn0.le)]
    have hslope_eq : 1 / (2 * √(1 - bn)) = (n : ℝ) / 2 := by
      rw [hsqrt_bn]
      field_simp [hn0.ne']
    have hleft : HasDerivWithinAt (regEnergyKernel n) ((n : ℝ) / 2) (Set.Iic bn) bn := by
      have hd := (hslope_eq ▸ hasDerivAt_one_sub_sqrt hbn_lt1).hasDerivWithinAt (s := Set.Iic bn)
      refine hd.congr (fun x (hx : x ≤ bn) ↦ ?_) ?_
      · rcases eq_or_lt_of_le hx with rfl | hxlt
        · rw [regEnergyKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl bn), hsqrt_bn]
          dsimp [bn]; ring
        · rw [regEnergyKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hxlt h]
      · rw [regEnergyKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl bn), hsqrt_bn]
        dsimp [bn]; ring
    have hright : HasDerivWithinAt (regEnergyKernel n) ((n : ℝ) / 2) (Set.Ici bn) bn := by
      have hlin : HasDerivAt (fun x : ℝ ↦ x - 1 + ((n : ℝ)⁻¹) ^ 2) 1 bn :=
        ((hasDerivAt_id bn).sub_const (1 : ℝ)).add_const (((n : ℝ)⁻¹) ^ 2)
      have hd_aff : HasDerivAt
          (fun x : ℝ ↦ 1 - (n : ℝ)⁻¹ + ((n : ℝ) / 2) * (x - 1 + ((n : ℝ)⁻¹) ^ 2))
          ((n : ℝ) / 2) bn :=
        ((hlin.const_mul ((n : ℝ) / 2)).const_add (1 - (n : ℝ)⁻¹)).congr_deriv (by ring)
      refine hd_aff.hasDerivWithinAt.congr (fun x (hx : bn ≤ x) ↦ ?_) ?_
      · rw [regEnergyKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]
      · rw [regEnergyKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl bn)]
    exact hasDerivWithinAt_univ.mp (Set.Iic_union_Ici (a := bn) ▸ hleft.union hright)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_gt]
    have hlin : HasDerivAt (fun x : ℝ ↦ x - 1 + ((n : ℝ)⁻¹) ^ 2) 1 b :=
      ((hasDerivAt_id b).sub_const (1 : ℝ)).add_const (((n : ℝ)⁻¹) ^ 2)
    have hd_aff : HasDerivAt
        (fun x : ℝ ↦ 1 - (n : ℝ)⁻¹ + ((n : ℝ) / 2) * (x - 1 + ((n : ℝ)⁻¹) ^ 2))
        ((n : ℝ) / 2) b :=
      ((hlin.const_mul ((n : ℝ) / 2)).const_add (1 - (n : ℝ)⁻¹)).congr_deriv (by ring)
    refine hd_aff.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with x (hx : bn < x)
    rw [regEnergyKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_gt]

private lemma continuous_regEnergyKernel {n : ℕ} (hn : 2 ≤ n) :
    Continuous (regEnergyKernel n) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_regEnergyKernel hn x).continuousAt

/-- Continuity of `regEnergyKernel n` (`2 ≤ n`) on `[0, ∞)`. -/
theorem continuousOn_regEnergyKernel {n : ℕ} (hn : 2 ≤ n) :
    ContinuousOn (regEnergyKernel n) (Set.Ici 0) :=
  (continuous_regEnergyKernel hn).continuousOn

/-- Monotonicity of `regEnergyKernel n` (`2 ≤ n`) on `[0, ∞)`. -/
theorem monotoneOn_regEnergyKernel {n : ℕ} (hn : 2 ≤ n) :
    MonotoneOn (regEnergyKernel n) (Set.Ici 0) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_regEnergyKernel hn)
    (fun x _ ↦ (hasDerivAt_regEnergyKernel hn x).differentiableAt.differentiableWithinAt) ?_
  intro x _
  rw [(hasDerivAt_regEnergyKernel hn x).deriv]
  split_ifs with hx
  · have hpos : 0 < 1 - x := by
      have : 0 < ((n : ℝ)⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hn0)
      linarith
    positivity
  · positivity

/-- Nonnegativity of `regEnergyKernel n b` for `2 ≤ n` and `0 ≤ b`. -/
theorem regEnergyKernel_nonneg {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ regEnergyKernel n b := by
  rw [← regEnergyKernel_zero hn]
  exact monotoneOn_regEnergyKernel hn le_rfl hb hb

/-- Convexity of `regEnergyKernel n` (`2 ≤ n`) on `[0, ∞)`. -/
theorem convexOn_regEnergyKernel {n : ℕ} (hn : 2 ≤ n) :
    ConvexOn ℝ (Set.Ici 0) (regEnergyKernel n) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set bn : ℝ := 1 - ((n : ℝ)⁻¹) ^ 2
  have hdiff : DifferentiableOn ℝ (regEnergyKernel n) (interior (Set.Ici 0)) :=
    fun x _ ↦ (hasDerivAt_regEnergyKernel hn x).differentiableAt.differentiableWithinAt
  have hmono_deriv : MonotoneOn (deriv (regEnergyKernel n)) (interior (Set.Ici 0)) := by
    intro a _ b _ hab
    rw [(hasDerivAt_regEnergyKernel hn a).deriv, (hasDerivAt_regEnergyKernel hn b).deriv]
    by_cases ha : a < bn <;> by_cases hb : b < bn
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      have h1b : 0 < 1 - b := by
        have : 0 < ((n : ℝ)⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hn0)
        dsimp [bn] at hb; linarith
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      have h1a : ((n : ℝ)⁻¹) ^ 2 < 1 - a := by dsimp [bn] at ha; linarith
      have hsq : (n : ℝ)⁻¹ ≤ √(1 - a) := by
        rw [← Real.sqrt_sq (inv_nonneg.mpr hn0.le)]
        exact Real.sqrt_le_sqrt h1a.le
      have hle : 1 / (2 * √(1 - a)) ≤ 1 / (2 * (n : ℝ)⁻¹) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (by norm_num))
      refine hle.trans_eq ?_
      field_simp [hn0.ne']
    · exfalso; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ite_eq_right_iff.mpr fun h ↦ absurd h hb]
  exact hmono_deriv.convexOn_of_deriv (convex_Ici 0) (continuousOn_regEnergyKernel hn) hdiff

/-- Monotonicity of `s ↦ regEnergyKernel n (s ^ 2)` (`2 ≤ n`) on `[0, ∞)`. -/
theorem monotoneOn_regEnergyKernel_sq {n : ℕ} (hn : 2 ≤ n) :
    MonotoneOn (fun s : ℝ ↦ regEnergyKernel n (s ^ 2)) (Set.Ici 0) :=
  fun _ hs₁ _ _ hs ↦ monotoneOn_regEnergyKernel hn (sq_nonneg _) (sq_nonneg _)
    (pow_le_pow_left₀ hs₁ hs 2)

/-- Convexity of `s ↦ regEnergyKernel n (s ^ 2)` (`2 ≤ n`) on `[0, ∞)`. -/
theorem convexOn_regEnergyKernel_sq {n : ℕ} (hn : 2 ≤ n) :
    ConvexOn ℝ (Set.Ici 0) (fun s : ℝ ↦ regEnergyKernel n (s ^ 2)) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    nlinarith [mul_nonneg ha (by linarith : 0 ≤ 1 - a), sq_nonneg (x - y)]
  have hcomb_nn : 0 ≤ a * x ^ 2 + b * y ^ 2 :=
    add_nonneg (mul_nonneg ha (sq_nonneg x)) (mul_nonneg hb (sq_nonneg y))
  calc regEnergyKernel n ((a * x + b * y) ^ 2)
      ≤ regEnergyKernel n (a * x ^ 2 + b * y ^ 2) :=
        monotoneOn_regEnergyKernel hn (sq_nonneg _) hcomb_nn hsq
    _ ≤ a * regEnergyKernel n (x ^ 2) + b * regEnergyKernel n (y ^ 2) := by
        simpa only [smul_eq_mul] using
          (convexOn_regEnergyKernel hn).2 (sq_nonneg x) (sq_nonneg y) ha hb hab

/-- Quadratic coercivity lower bound `b / 2 ≤ regEnergyKernel 2 b` for every `b : ℝ`. -/
theorem regEnergyKernel_two_ge_half (b : ℝ) :
    b / 2 ≤ regEnergyKernel 2 b := by
  rw [regEnergyKernel_def]
  split_ifs with hlt
  · have hb1 : b < 3 / 4 := by norm_num at hlt; exact hlt
    have hsq : √(1 - b) ≤ 1 - b / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
      nlinarith [sq_nonneg b]
    linarith
  · norm_num at hlt ⊢
    linarith

/-- Uniform upper bound `regEnergyKernel n b ≤ 1` for `2 ≤ n` and `b ∈ [0, 1]`. -/
theorem regEnergyKernel_le_one {n : ℕ} (hn : 2 ≤ n) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    regEnergyKernel n b ≤ 1 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : regEnergyKernel n b ≤ regEnergyKernel n 1 :=
    monotoneOn_regEnergyKernel hn hb.1 zero_le_one hb.2
  refine h1.trans ?_
  have hnlt : ¬ (1 : ℝ) < 1 - ((n : ℝ)⁻¹) ^ 2 := by
    nlinarith [sq_pos_of_pos (inv_pos.mpr hn0)]
  rw [regEnergyKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]
  have hval : 1 - (n : ℝ)⁻¹ + (n : ℝ) / 2 * (1 - 1 + ((n : ℝ)⁻¹) ^ 2) = 1 - (2 * (n : ℝ))⁻¹ := by
    field_simp [hn0.ne']; ring
  rw [hval]
  linarith [inv_pos.mpr (by positivity : (0 : ℝ) < 2 * (n : ℝ))]

/-- Linear upper bound `regEnergyKernel n b ≤ b` for `2 ≤ n` and `b ∈ [0, 1 / 4]`. -/
theorem regEnergyKernel_le_self {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    regEnergyKernel n b ≤ b := by
  have hlt : b < 1 - ((n : ℝ)⁻¹) ^ 2 := by linarith [hb.2, inv_sq_le_quarter hn]
  rw [regEnergyKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  have hsq : 1 - b ≤ √(1 - b) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hb.1, hb.2]
  linarith

private lemma regEnergyKernel_le_four_mul {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    regEnergyKernel n b ≤ 4 * b := by
  rcases le_or_gt b (1 / 4) with hle | hgt
  · linarith [regEnergyKernel_le_self hn ⟨hb.1, hle⟩, hb.1]
  · linarith [regEnergyKernel_le_one hn hb]

/-- Pointwise convergence `regEnergyKernel n b → 1 - √(1 - b)` as `n → ∞` for `b ∈ [0, 1]`. -/
theorem tendsto_regEnergyKernel {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ regEnergyKernel n b) atTop (𝓝 (1 - √(1 - b))) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  rcases eq_or_lt_of_le hb.2 with rfl | hblt1
  · have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (1 / 2 : ℝ) * (n : ℝ)⁻¹) atTop
        (𝓝 (1 - √(1 - 1))) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul (1 / 2 : ℝ))
      simpa using h
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnlt : ¬ (1 : ℝ) < 1 - ((n : ℝ)⁻¹) ^ 2 := by
      nlinarith [sq_pos_of_pos (inv_pos.mpr hn0)]
    rw [regEnergyKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]
    field_simp [hn0.ne']; ring
  · have hpos : 0 < 1 - b := sub_pos.mpr hblt1
    have hinv_sq : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa only [sq, mul_zero] using hinv.mul hinv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv_sq.eventually (gt_mem_nhds hpos)] with n hn_lt
    have hlt : b < 1 - ((n : ℝ)⁻¹) ^ 2 := by linarith
    rw [regEnergyKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]

/-- Divergence `regEnergyKernel n b → +∞` as `n → ∞` whenever `1 < b`. -/
theorem tendsto_regEnergyKernel_atTop_of_one_lt {b : ℝ} (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦ regEnergyKernel n b) atTop atTop := by
  have hc : 0 < (b - 1) / 2 := by linarith
  have hlin : Tendsto (fun n : ℕ ↦ ((b - 1) / 2) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hinv_le1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hnlt : ¬ b < 1 - ((n : ℝ)⁻¹) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ)⁻¹)]
  rw [regEnergyKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity) (sq_nonneg ((n : ℝ)⁻¹))]

private lemma abs_max_sub_zero_sub_le (a b c : ℝ) :
    |max (a - c) 0 - max (b - c) 0| ≤ |a - b| := by
  rcases le_total 0 (a - c) with ha | ha <;> rcases le_total 0 (b - c) with hb | hb
  · rw [max_eq_left ha, max_eq_left hb, show (a - c) - (b - c) = a - b by ring]
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
    exact (by linarith : a - c ≤ a - b).trans (le_abs_self _)
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact (by linarith : b - c ≤ -(a - b)).trans (neg_le_abs _)
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma summable_rpow_latticeSchwarzRearr {N : ℕ} {f : (Fin N → ℤ) → ℝ}
    (hf : IsDiscreteRearrangeable f) {q : ℝ} (hq : 0 < q)
    (hs : Summable (fun x ↦ |f x| ^ q)) :
    Summable (fun x ↦ |latticeSchwarzRearr N f x| ^ q) := by
  by_cases hzero : ∀ x, f x = 0
  · have hf0 : f = 0 := funext hzero
    rw [hf0, latticeSchwarzRearr_zero]
    exact summable_zero.congr fun x ↦ by simp [Real.zero_rpow hq.ne']
  · push Not at hzero
    obtain ⟨x₀, hx₀⟩ := hzero
    have hpos : 0 < ∑' x : Fin N → ℤ, |f x| ^ q :=
      (Real.rpow_pos_of_pos (abs_pos.mpr hx₀) q).trans_le
        (hs.le_tsum x₀ fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have htsum_eq := tsum_rpow_latticeSchwarzRearr hf hq
    by_contra hnot
    rw [tsum_eq_zero_of_not_summable hnot] at htsum_eq
    linarith

private lemma summable_neighbor_of_finite_support {N : ℕ} {F : ℝ → ℝ} (hF₀ : F 0 = 0)
    {w : (Fin N → ℤ) → ℝ} (hw : (Function.support w).Finite) :
    Summable (fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |w y - w x|) := by
  classical
  let S := hw.toFinset ∪ hw.toFinset.biUnion SimpleGraph.intLatticeNeighbors
  refine summable_latticeEdgeEnergy_of_support S fun x hx y hy ↦ ?_
  have hx0 : w x = 0 := by_contra fun hne ↦
    hx (Finset.mem_union_left _ (hw.mem_toFinset.mpr hne))
  have hy0 : w y = 0 := by_contra fun hne ↦
    hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨y, hw.mem_toFinset.mpr hne,
        SimpleGraph.mem_intLatticeNeighbors.mpr (SimpleGraph.mem_intLatticeNeighbors.mp hy).symm⟩))
  simp [hx0, hy0, hF₀]

private lemma regEnergyKernel_polya_szego_step {N n : ℕ} (hN : 3 ≤ N) (hn : 2 ≤ n)
    {u : LatticeD1p N 2 one_le_two} (hu : u ∈ admissibleSet N)
    {f : (Fin N → ℤ) → ℝ}
    (hf_eq : f = fun x ↦
      |LatticeD1p.toFun (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) u x|)
    (hf_rearr : IsDiscreteRearrangeable f) :
    let fStar := latticeSchwarzRearr N f
    Summable (fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, regEnergyKernel n (|fStar y - fStar x| ^ 2)) ∧
    Summable (fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        regEnergyKernel n (|LatticeD1p.edgeDiff u x y| ^ 2)) ∧
    (∑' x : Fin N → ℤ,
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, regEnergyKernel n (|fStar y - fStar x| ^ 2)) ≤
      ∑' x : Fin N → ℤ,
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          regEnergyKernel n (|LatticeD1p.edgeDiff u x y| ^ 2) := by
  intro fStar
  have hfStar_rearr : IsDiscreteRearrangeable fStar :=
    isDiscreteRearrangeable_latticeSchwarzRearr hf_rearr
  let F : ℝ → ℝ := fun s ↦ regEnergyKernel n (s ^ 2)
  have hF0 : F 0 = 0 := by simp [F, regEnergyKernel_zero hn]
  have hF_nn : ∀ s : ℝ, 0 ≤ F s := fun s ↦ regEnergyKernel_nonneg hn (sq_nonneg s)
  have hF_cont : Continuous F :=
    (continuous_regEnergyKernel hn).comp (continuous_pow 2)
  have hsumm_sq := (LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum u).1
  have hsumm_maj : Summable (fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, 4 * |LatticeD1p.edgeDiff u x y| ^ 2) := by
    simpa only [Real.rpow_two, ← Finset.mul_sum] using hsumm_sq.mul_left 4
  have hsumm_rhs : Summable (fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        regEnergyKernel n (|LatticeD1p.edgeDiff u x y| ^ 2)) := by
    refine hsumm_maj.of_nonneg_of_le
      (fun x ↦ Finset.sum_nonneg fun y _ ↦ regEnergyKernel_nonneg hn (sq_nonneg _)) fun x ↦ ?_
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
    have hle1 : |LatticeD1p.edgeDiff u x y| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (LatticeD1p.edgeDiff u x y), hu x y hxy]
    exact regEnergyKernel_le_four_mul hn ⟨sq_nonneg _, hle1⟩
  have hf_le_edge : ∀ x : Fin N → ℤ, ∀ y ∈ SimpleGraph.intLatticeNeighbors x,
      |f y - f x| ≤ |LatticeD1p.edgeDiff u x y| := fun x y hy ↦ by
    have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
    rw [hf_eq, LatticeD1p.edgeDiff_eq_sub_toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) u hxy]
    exact abs_abs_sub_abs_le_abs_sub _ _
  let R : ℝ := ∑' x : Fin N → ℤ,
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
      regEnergyKernel n (|LatticeD1p.edgeDiff u x y| ^ 2)
  have hfin_bound : ∀ S : Finset (Fin N → ℤ),
      (∑ x ∈ S, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |fStar y - fStar x|) ≤ R := by
    intro S
    let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let fk : ℕ → (Fin N → ℤ) → ℝ := fun k x ↦ max (f x - c k) 0
    let fStark : ℕ → (Fin N → ℤ) → ℝ := fun k x ↦ max (fStar x - c k) 0
    have hfk_bound : ∀ k : ℕ,
        (∑ x ∈ S, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |fStark k y - fStark k x|) ≤ R := by
      intro k
      have hck_pos : 0 < c k := by dsimp [c]; positivity
      have hsupp_fk : (Function.support (fk k)).Finite := by
        refine (hf_rearr.finite_setOf_lt hck_pos).subset fun x hx ↦ ?_
        rw [Function.mem_support] at hx
        rw [Set.mem_ofPred_eq]
        by_contra! hle
        exact hx (max_eq_right (by linarith))
      have hsupp_fStark : (Function.support (fStark k)).Finite := by
        refine (hfStar_rearr.finite_setOf_lt hck_pos).subset fun x hx ↦ ?_
        rw [Function.mem_support] at hx
        rw [Set.mem_ofPred_eq]
        by_contra! hle
        exact hx (max_eq_right (by linarith))
      have hrearr_eq : latticeSchwarzRearr N (fk k) = fStark k :=
        latticeSchwarzRearr_sub_const_max hf_rearr hck_pos.le
      have hsumm_fk := summable_neighbor_of_finite_support hF0 hsupp_fk
      have hsumm_fStark := summable_neighbor_of_finite_support hF0 hsupp_fStark
      have hps := polya_szego_lattice_convex (convexOn_regEnergyKernel_sq hn)
        (monotoneOn_regEnergyKernel_sq hn) hF0 (fun _ ↦ le_max_right _ _) hsupp_fk
      rw [hrearr_eq] at hps
      have hrhs_le : (∑' x : Fin N → ℤ,
          ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |fk k y - fk k x|) ≤ R := by
        refine hsumm_fk.tsum_le_tsum (fun x ↦ Finset.sum_le_sum fun y hy ↦ ?_) hsumm_rhs
        exact monotoneOn_regEnergyKernel_sq hn (abs_nonneg _) (abs_nonneg _)
          ((abs_max_sub_zero_sub_le _ _ _).trans (hf_le_edge x y hy))
      exact (hsumm_fStark.sum_le_tsum S
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hF_nn _)).trans (hps.trans hrhs_le)
    have hc_tend : Tendsto c atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hpt_fStark : ∀ z : Fin N → ℤ, Tendsto (fun k ↦ fStark k z) atTop (𝓝 (fStar z)) := by
      intro z
      have h1 : Tendsto (fun k ↦ max (fStar z - c k) 0) atTop (𝓝 (max (fStar z - 0) 0)) :=
        ((tendsto_const_nhds.sub hc_tend).max tendsto_const_nhds)
      simpa only [fStark, sub_zero, max_eq_left (hfStar_rearr.nonneg z)] using h1
    have hsum_tend : Tendsto
        (fun k ↦ ∑ x ∈ S, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |fStark k y - fStark k x|)
        atTop
        (𝓝 (∑ x ∈ S, ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |fStar y - fStar x|)) := by
      refine tendsto_finsetSum S fun x _ ↦ tendsto_finsetSum _ fun y _ ↦ ?_
      exact (hF_cont.tendsto _).comp (((hpt_fStark y).sub (hpt_fStark x)).abs)
    exact le_of_tendsto hsum_tend (Eventually.of_forall hfk_bound)
  have hsumm_lhs : Summable (fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, F |fStar y - fStar x|) :=
    summable_of_sum_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hF_nn _) hfin_bound
  exact ⟨hsumm_lhs, hsumm_rhs, hsumm_lhs.tsum_le_of_sum_le hfin_bound⟩

private lemma tendsto_regEnergyKernel_edgeSum {N : ℕ}
    {w : LatticeD1p N 2 one_le_two} (hw : w ∈ admissibleSet N) :
    Tendsto (fun n : ℕ ↦
      latticeEdgeEnergySum N
        (fun x y ↦ regEnergyKernel n (|LatticeD1p.edgeDiff w x y| ^ 2)))
      atTop (𝓝 (bornInfeldEnergy w)) := by
  have hsumm_sq := (LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum w).1
  let maj : (Fin N → ℤ) → ℝ := fun x ↦
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x, 4 * |LatticeD1p.edgeDiff w x y| ^ 2
  have hmaj_summ : Summable maj := by
    simpa only [maj, Real.rpow_two, ← Finset.mul_sum] using hsumm_sq.mul_left 4
  have hpt : ∀ x : Fin N → ℤ,
      Tendsto (fun n : ℕ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          regEnergyKernel n (|LatticeD1p.edgeDiff w x y| ^ 2))
        atTop
        (𝓝 (∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          (1 - √(1 - |LatticeD1p.edgeDiff w x y| ^ 2)))) := by
    intro x
    refine tendsto_finsetSum _ fun y hy ↦ ?_
    have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
    have hle1 : |LatticeD1p.edgeDiff w x y| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (LatticeD1p.edgeDiff w x y), hw x y hxy]
    exact tendsto_regEnergyKernel ⟨sq_nonneg _, hle1⟩
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ x : Fin N → ℤ,
      ‖∑ y ∈ SimpleGraph.intLatticeNeighbors x,
        regEnergyKernel n (|LatticeD1p.edgeDiff w x y| ^ 2)‖ ≤ maj x := by
    filter_upwards [eventually_ge_atTop 2] with n hn x
    rw [Real.norm_of_nonneg
      (Finset.sum_nonneg fun y _ ↦ regEnergyKernel_nonneg hn (sq_nonneg _))]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
    have hle1 : |LatticeD1p.edgeDiff w x y| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (LatticeD1p.edgeDiff w x y), hw x y hxy]
    exact regEnergyKernel_le_four_mul hn ⟨sq_nonneg _, hle1⟩
  have htend_tsum := tendsto_tsum_of_dominated_convergence hmaj_summ hpt hdom
  rw [bornInfeldEnergy_def]
  simp only [latticeEdgeEnergySum_def]
  exact htend_tsum.const_mul (1 / 2 : ℝ)

/-- Born--Infeld Pólya--Szegő rearrangement inequality on `ℤ^N` (`3 ≤ N`): for every
`u ∈ admissibleSet N`, the discrete Schwarz rearrangement `u* = (|u|)*` belongs to
`admissibleSet N ∩ symmetricCone hN` and satisfies `bornInfeldEnergy u* ≤ bornInfeldEnergy u`. -/
theorem exists_latticeSchwarzRearr_admissible {N : ℕ} (hN : 3 ≤ N)
    {u : LatticeD1p N 2 (by norm_num)} (hu : u ∈ admissibleSet N) :
    ∃ uStar ∈ admissibleSet N ∩ symmetricCone hN,
      LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) uStar =
        latticeSchwarzRearr N
          (fun x ↦ |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) u x|) ∧
      bornInfeldEnergy uStar ≤ bornInfeldEnergy u := by
  let f : (Fin N → ℤ) → ℝ := fun x ↦
    |LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u x|
  have hpstar_pos : 0 < TauCeti.sobolevConjugate N 2 := by
    rw [← criticalExp_eq_sobolevConjugate]
    exact criticalExp_pos hN
  have hf_summ : Summable (fun x ↦ |f x| ^ TauCeti.sobolevConjugate N 2) := by
    have hm := (memℓp_iff_summable_rpow hpstar_pos _).mp
      (LatticeD1p.memℓp_toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u)
    exact hm.congr fun x ↦ by simp [f]
  have hf_rearr : IsDiscreteRearrangeable f :=
    IsDiscreteRearrangeable.of_summable_rpow hpstar_pos (fun _ ↦ abs_nonneg _) hf_summ
  let fStar : (Fin N → ℤ) → ℝ := latticeSchwarzRearr N f
  have hfStar_symm : IsLatticeSchwarzSymm fStar :=
    isLatticeSchwarzSymm_latticeSchwarzRearr hf_rearr
  have hfStar_mem : Memℓp fStar (ENNReal.ofReal (TauCeti.sobolevConjugate N 2)) :=
    (memℓp_iff_summable_rpow hpstar_pos fStar).mpr
      (summable_rpow_latticeSchwarzRearr hf_rearr hpstar_pos hf_summ)
  have hstep : ∀ n : ℕ, 2 ≤ n →
      Summable (fun x : Fin N → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, regEnergyKernel n (|fStar y - fStar x| ^ 2)) ∧
      Summable (fun x : Fin N → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
          regEnergyKernel n (|LatticeD1p.edgeDiff u x y| ^ 2)) ∧
      (∑' x : Fin N → ℤ,
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, regEnergyKernel n (|fStar y - fStar x| ^ 2)) ≤
        ∑' x : Fin N → ℤ,
          ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            regEnergyKernel n (|LatticeD1p.edgeDiff u x y| ^ 2) :=
    fun n hn ↦ regEnergyKernel_polya_szego_step hN hn hu rfl hf_rearr
  have hsumm_sq := (LatticeD1p.norm_rpow_eq_latticeEdgeEnergySum u).1
  have hsumm_maj : Summable (fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, 4 * |LatticeD1p.edgeDiff u x y| ^ 2) := by
    simpa only [Real.rpow_two, ← Finset.mul_sum] using hsumm_sq.mul_left 4
  let M : ℝ := ∑' x : Fin N → ℤ,
    ∑ y ∈ SimpleGraph.intLatticeNeighbors x, 4 * |LatticeD1p.edgeDiff u x y| ^ 2
  have hgrad_le_one : ∀ x y : Fin N → ℤ,
      (SimpleGraph.intLatticeGraph N).Adj x y → |fStar y - fStar x| ≤ 1 := by
    intro x₀ y₀ hxy₀
    by_contra! hgt
    have hsq_gt : 1 < |fStar y₀ - fStar x₀| ^ 2 := by nlinarith [abs_nonneg (fStar y₀ - fStar x₀)]
    have hy₀ : y₀ ∈ SimpleGraph.intLatticeNeighbors x₀ :=
      SimpleGraph.mem_intLatticeNeighbors.mpr hxy₀
    have htend := tendsto_regEnergyKernel_atTop_of_one_lt hsq_gt
    have hev := (htend.eventually (eventually_gt_atTop M)).and (eventually_ge_atTop 2)
    obtain ⟨n, hn_gt, hn2⟩ := hev.exists
    obtain ⟨hs_lhs, hs_rhs, hle_n⟩ := hstep n hn2
    have hterm_le : regEnergyKernel n (|fStar y₀ - fStar x₀| ^ 2) ≤ M := by
      have h1 : regEnergyKernel n (|fStar y₀ - fStar x₀| ^ 2) ≤
          ∑ y ∈ SimpleGraph.intLatticeNeighbors x₀, regEnergyKernel n (|fStar y - fStar x₀| ^ 2) :=
        Finset.single_le_sum (f := fun y ↦ regEnergyKernel n (|fStar y - fStar x₀| ^ 2))
          (fun y _ ↦ regEnergyKernel_nonneg hn2 (sq_nonneg _)) hy₀
      have h2 := hs_lhs.le_tsum x₀
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ regEnergyKernel_nonneg hn2 (sq_nonneg _))
      have h3 : (∑' x : Fin N → ℤ,
          ∑ y ∈ SimpleGraph.intLatticeNeighbors x,
            regEnergyKernel n (|LatticeD1p.edgeDiff u x y| ^ 2)) ≤ M := by
        refine hs_rhs.tsum_le_tsum (fun x ↦ Finset.sum_le_sum fun y hy ↦ ?_) hsumm_maj
        have hxy := SimpleGraph.mem_intLatticeNeighbors.mp hy
        have hle1 : |LatticeD1p.edgeDiff u x y| ^ 2 ≤ 1 := by
          nlinarith [abs_nonneg (LatticeD1p.edgeDiff u x y), hu x y hxy]
        exact regEnergyKernel_le_four_mul hn2 ⟨sq_nonneg _, hle1⟩
      exact h1.trans (h2.trans (hle_n.trans h3))
    linarith
  have henergy_fStar : Summable (fun x : Fin N → ℤ ↦
      ∑ y ∈ SimpleGraph.intLatticeNeighbors x, |fStar y - fStar x| ^ (2 : ℝ)) := by
    obtain ⟨hs2, _, _⟩ := hstep 2 le_rfl
    have hhalf : Summable (fun x : Fin N → ℤ ↦
        ∑ y ∈ SimpleGraph.intLatticeNeighbors x, (|fStar y - fStar x| ^ 2) / 2) :=
      hs2.of_nonneg_of_le (fun x ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
        (fun x ↦ Finset.sum_le_sum fun y _ ↦ regEnergyKernel_two_ge_half _)
    refine (hhalf.mul_left 2).congr fun x ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.rpow_two]; ring
  obtain ⟨uStar, huStar_fun, _⟩ :=
    exists_latticeD1p_of_memℓp_of_summable_edgeEnergy (p := 2) (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) hfStar_mem henergy_fStar
  have huStar_adm : uStar ∈ admissibleSet N := by
    intro x y hxy
    rw [LatticeD1p.edgeDiff_eq_sub_toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) uStar hxy, huStar_fun]
    exact hgrad_le_one x y hxy
  have huStar_symm : uStar ∈ symmetricCone hN := by
    rw [mem_symmetricCone_iff, huStar_fun]
    exact hfStar_symm
  refine ⟨uStar, ⟨huStar_adm, huStar_symm⟩, huStar_fun, ?_⟩
  refine le_of_tendsto_of_tendsto (tendsto_regEnergyKernel_edgeSum huStar_adm)
    (tendsto_regEnergyKernel_edgeSum hu) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨_, _, hle_n⟩ := hstep n hn
  have hcongr : latticeEdgeEnergySum N
      (fun x y ↦ regEnergyKernel n (|LatticeD1p.edgeDiff uStar x y| ^ 2)) =
      latticeEdgeEnergySum N (fun x y ↦ regEnergyKernel n (|fStar y - fStar x| ^ 2)) := by
    refine latticeEdgeEnergySum_congr fun x y hxy ↦ ?_
    rw [LatticeD1p.edgeDiff_eq_sub_toFun (by norm_num)
      (by exact_mod_cast (by omega : 2 < N)) uStar hxy, huStar_fun]
  rw [hcongr, latticeEdgeEnergySum_def, latticeEdgeEnergySum_def]
  exact mul_le_mul_of_nonneg_left hle_n (by norm_num)

end EnergyRearrangement

/-! ### 3. Attainment of `m(t)` (`exists_minimizer_constrainedMin`) -/

section ConstrainedMinimizer

private lemma exists_weak_tendsto_subseq_of_norm_le {N : ℕ} {M : ℝ}
    {u : ℕ → LatticeD1p N 2 (by norm_num)} (hu_bdd : ∀ n, ‖u n‖ ≤ M) :
    ∃ (w : LatticeD1p N 2 (by norm_num)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) ∘ u ∘ φ) atTop
        (𝓝 (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) w)) := by
  let E := LatticeD1p N 2 (by norm_num)
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    surjective_inclusionInDoubleDual_latticeD1p N 2 (by norm_num : (1 : ℝ) < 2)
  have hcpt : IsCompact (closure (toWeakSpace ℝ E '' Metric.closedBall (0 : E) M)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hsurj Metric.isBounded_closedBall
  have hmem : ∀ n, u n ∈ Metric.closedBall (0 : E) M := fun n ↦
    Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hu_bdd n)
  obtain ⟨w, φ, hφ, hlim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcpt hmem
  exact ⟨w, φ, hφ, hlim⟩

private lemma exists_weak_and_tsum_rpow_tendsto_subseq {N : ℕ} (hN : 3 ≤ N) {α M : ℝ}
    (hα : criticalExp N < α)
    {u : ℕ → LatticeD1p N 2 one_le_two}
    (hu_adm : ∀ n, u n ∈ admissibleSet N) (hu_symm : ∀ n, u n ∈ symmetricCone hN)
    (hu_bdd : ∀ n, ‖u n‖ ≤ M) :
    ∃ (w : LatticeD1p N 2 one_le_two) (ψ : ℕ → ℕ),
      StrictMono ψ ∧
      w ∈ admissibleSet N ∩ symmetricCone hN ∧
      Tendsto (toWeakSpace ℝ (LatticeD1p N 2 one_le_two) ∘ u ∘ ψ) atTop
        (𝓝 (toWeakSpace ℝ (LatticeD1p N 2 one_le_two) w)) ∧
      Tendsto (fun k ↦ ∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) (u (ψ k)) x| ^ α) atTop
        (𝓝 (∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) w x| ^ α)) := by
  have hα_pos : 0 < α := (criticalExp_pos hN).trans hα
  have hα_ge1 : 1 ≤ α := (by norm_num : (1 : ℝ) ≤ 2).trans ((two_lt_criticalExp hN).trans hα).le
  have hle_sob : TauCeti.sobolevConjugate N 2 ≤ α := by
    rw [← criticalExp_eq_sobolevConjugate]; exact hα.le
  obtain ⟨w, φ₁, hφ₁, hweak₁⟩ := exists_weak_tendsto_subseq_of_norm_le hu_bdd
  obtain ⟨φ₂, v, hφ₂, _, _, _, htend_diff, hident⟩ :=
    compact_embedding_symmetricCone hN hα (fun k ↦ hu_symm (φ₁ k)) (fun k ↦ hu_bdd (φ₁ k))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hweak : Tendsto (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) ∘ u ∘ ψ) atTop
      (𝓝 (toWeakSpace ℝ (LatticeD1p N 2 (by norm_num)) w)) :=
    hweak₁.comp hφ₂.tendsto_atTop
  obtain ⟨hw_eq, hw_symm⟩ := hident w hweak
  have hw_adm : w ∈ admissibleSet N :=
    mem_admissibleSet_of_tendsto_weakSpace (Eventually.of_forall fun k ↦ hu_adm (ψ k)) hweak
  let : Fact (1 ≤ ENNReal.ofReal α) := ⟨ENNReal.one_le_ofReal.mpr hα_ge1⟩
  let L : LatticeD1p N 2 (by norm_num) →L[ℝ]
      lp (fun _ : Fin N → ℤ ↦ ℝ) (ENNReal.ofReal α) :=
    LatticeD1p.toLp (by norm_num) (by exact_mod_cast (by omega : 2 < N)) α hle_sob
  have hnorm_diff_rpow : ∀ k : ℕ, ‖L (u (ψ k)) - L w‖ ^ α =
      ∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) (u (ψ k)) x - v x| ^ α := by
    intro k
    rw [norm_lp_rpow_eq_tsum hα_ge1, ← hw_eq]
    refine tsum_congr fun x ↦ ?_
    simp [L]
  have htend_norm_diff : Tendsto (fun k ↦ ‖L (u (ψ k)) - L w‖) atTop (𝓝 0) := by
    have h1 := (Real.continuous_rpow_const (one_div_nonneg.mpr hα_pos.le)).continuousAt.tendsto.comp
      (htend_diff.congr fun k ↦ (hnorm_diff_rpow k).symm)
    simpa only [Function.comp_def, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hα_pos.ne', Real.rpow_one, Real.zero_rpow (one_div_pos.mpr hα_pos).ne']
      using h1
  have htend_lp : Tendsto (fun k ↦ L (u (ψ k))) atTop (𝓝 (L w)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm_diff
  have htend_norm_rpow : Tendsto (fun k ↦ ‖L (u (ψ k))‖ ^ α) atTop (𝓝 (‖L w‖ ^ α)) :=
    ((Real.continuous_rpow_const hα_pos.le).comp continuous_norm).continuousAt.tendsto.comp htend_lp
  have htsum_eq : ∀ z : LatticeD1p N 2 (by norm_num),
      ‖L z‖ ^ α = ∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) z x| ^ α :=
    fun z ↦ norm_lp_rpow_eq_tsum hα_ge1 (L z)
  simp_rw [htsum_eq] at htend_norm_rpow
  exact ⟨w, ψ, hψ, ⟨hw_adm, hw_symm⟩, hweak, htend_norm_rpow⟩

/-- Attainment of the constrained minimization problem (`3 ≤ N`, `criticalExp N < α`, `0 < t`):
`constrainedMin hN α t` is achieved by a nonnegative Schwarz-symmetric admissible function in
`admissibleSet N ∩ symmetricCone hN`. -/
theorem exists_minimizer_constrainedMin {N : ℕ} (hN : 3 ≤ N) {α t : ℝ}
    (hα : criticalExp N < α) (ht : 0 < t) :
    ∃ u ∈ admissibleSet N ∩ symmetricCone hN,
      (∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ α = t ^ α) ∧
      bornInfeldEnergy u = constrainedMin hN α t := by
  have hα2 : 2 < α := (two_lt_criticalExp hN).trans hα
  have hα0 : 0 < α := (criticalExp_pos hN).trans hα
  have hpstar_pos : 0 < TauCeti.sobolevConjugate N 2 := by
    rw [← criticalExp_eq_sobolevConjugate]; exact criticalExp_pos hN
  have hex_seq : ∀ n : ℕ, ∃ u ∈ admissibleSet N ∩ symmetricCone hN,
      (∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ α = t ^ α) ∧
      bornInfeldEnergy u ≤ constrainedMin hN α t + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : constrainedMin hN α t < constrainedMin hN α t + 1 / ((n : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨r, ⟨v, hv_adm, _, hv_tsum, rfl⟩, hrv⟩ :=
      exists_lt_of_csInf_lt (constrainedMin_set_nonempty hN hα2 ht) hlt
    obtain ⟨uStar, huStar_mem, huStar_fun, huStar_J⟩ :=
      exists_latticeSchwarzRearr_admissible hN hv_adm
    have hfv_rearr : IsDiscreteRearrangeable
        (fun x ↦ |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) v x|) := by
      have hm := (memℓp_iff_summable_rpow hpstar_pos _).mp
        (LatticeD1p.memℓp_toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) v)
      exact IsDiscreteRearrangeable.of_summable_rpow hpstar_pos (fun _ ↦ abs_nonneg _)
        (hm.congr fun x ↦ by simp)
    have huStar_tsum : ∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) uStar x| ^ α = t ^ α := by
      rw [huStar_fun, tsum_rpow_latticeSchwarzRearr hfv_rearr hα0]
      simpa only [abs_abs] using hv_tsum
    exact ⟨uStar, huStar_mem, huStar_tsum, huStar_J.trans hrv.le⟩
  choose u hu_mem hu_tsum hu_J_le using hex_seq
  have hu_J_ge : ∀ n : ℕ, constrainedMin hN α t ≤ bornInfeldEnergy (u n) := fun n ↦
    constrainedMin_le_of_mem hN (hu_mem n).1 (memℓp_toFun_of_criticalExp_le hN hα.le (u n))
      (hu_tsum n)
  let M : ℝ := √(2 * (constrainedMin hN α t + 1))
  have hu_norm_le : ∀ n : ℕ, ‖u n‖ ≤ M := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hJ : bornInfeldEnergy (u n) ≤ constrainedMin hN α t + 1 := (hu_J_le n).trans (by linarith)
    have hsq : ‖u n‖ ^ 2 ≤ 2 * (constrainedMin hN α t + 1) := by
      linarith [half_norm_sq_le_bornInfeldEnergy (hu_mem n).1]
    exact Real.le_sqrt_of_sq_le hsq
  obtain ⟨w, ψ, hψ, hw_mem, hweak, htend_tsum⟩ :=
    exists_weak_and_tsum_rpow_tendsto_subseq hN hα (fun n ↦ (hu_mem n).1) (fun n ↦ (hu_mem n).2)
      hu_norm_le
  have hw_tsum : ∑' x : Fin N → ℤ,
      |LatticeD1p.toFun (by norm_num)
        (by exact_mod_cast (by omega : 2 < N)) w x| ^ α = t ^ α := by
    have hconst : Tendsto (fun k ↦ ∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) (u (ψ k)) x| ^ α) atTop (𝓝 (t ^ α)) :=
      tendsto_const_nhds.congr fun k ↦ (hu_tsum (ψ k)).symm
    exact tendsto_nhds_unique htend_tsum hconst
  have htend_J : Tendsto (fun n ↦ bornInfeldEnergy (u n)) atTop (𝓝 (constrainedMin hN α t)) := by
    have hup : Tendsto (fun n : ℕ ↦ constrainedMin hN α t + 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (constrainedMin hN α t)) := by
      simpa using (tendsto_const_nhds (x := constrainedMin hN α t)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hu_J_ge hu_J_le
  have hw_J_le : bornInfeldEnergy w ≤ constrainedMin hN α t :=
    (bornInfeldEnergy_le_of_tendsto_weakSpace (fun k ↦ (hu_mem (ψ k)).1) hweak
      (htend_J.comp hψ.tendsto_atTop)).2
  have hw_J_ge : constrainedMin hN α t ≤ bornInfeldEnergy w :=
    constrainedMin_le_of_mem hN hw_mem.1 (memℓp_toFun_of_criticalExp_le hN hα.le w) hw_tsum
  exact ⟨w, hw_mem, hw_tsum, le_antisymm hw_J_le hw_J_ge⟩

end ConstrainedMinimizer

/-! ### 4. Quotient characterization of `C_{N,α}` (`optimalConst_eq_sInf_constrainedMin_div`) -/

section QuotientRelation

/-- Variational bound `optimalConst hN α ≤ constrainedMin hN α t / t ^ (pAlpha N α)` for
`3 ≤ N`, `2 < α`, and `0 < t`. -/
theorem optimalConst_le_constrainedMin_div {N : ℕ} (hN : 3 ≤ N) {α t : ℝ}
    (hα : 2 < α) (ht : 0 < t) :
    optimalConst hN α ≤ constrainedMin hN α t / t ^ (pAlpha N α) := by
  have hα0 : 0 < α := (by norm_num : (0 : ℝ) < 2).trans hα
  have htp_pos : 0 < t ^ (pAlpha N α) := Real.rpow_pos_of_pos ht _
  rw [le_div_iff₀ htp_pos, constrainedMin_def]
  refine le_csInf (constrainedMin_set_nonempty hN hα ht) ?_
  rintro _ ⟨u, hu_adm, hu_lp, hu_tsum, rfl⟩
  have hbound := optimalConst_mul_rpow_le_bornInfeldEnergy hN hα0 hu_adm hu_lp
  rw [hu_tsum, ← Real.rpow_mul ht.le,
    show α * ((N : ℝ) / ((N : ℝ) + α)) = pAlpha N α by rw [pAlpha_def]; ring] at hbound
  exact hbound

/-- Characterization of the optimal Born--Infeld Sobolev constant via constrained energy quotients
(`3 ≤ N`, `criticalExp N < α`):
`optimalConst hN α = inf_{t > 0} constrainedMin hN α t / t ^ (pAlpha N α)`. -/
theorem optimalConst_eq_sInf_constrainedMin_div {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : criticalExp N < α) :
    optimalConst hN α =
      sInf {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = constrainedMin hN α t / t ^ (pAlpha N α)} := by
  have hα2 : 2 < α := (two_lt_criticalExp hN).trans hα
  have hα0 : 0 < α := (criticalExp_pos hN).trans hα
  set Q : Set ℝ := {r : ℝ | ∃ t : ℝ, 0 < t ∧ r = constrainedMin hN α t / t ^ (pAlpha N α)}
  have hQ_ne : Q.Nonempty := ⟨_, 1, zero_lt_one, rfl⟩
  have hQ_bdd : BddBelow Q := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact div_nonneg (constrainedMin_nonneg hN α t) (Real.rpow_nonneg ht.le _)
  refine le_antisymm ?_ ?_
  · refine le_csInf hQ_ne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact optimalConst_le_constrainedMin_div hN hα2 ht
  · rw [optimalConst_def]
    refine le_csInf (optimalConst_set_nonempty hN α) ?_
    rintro _ ⟨u, hu_adm, hu_lp, hu0, rfl⟩
    have hex_x : ∃ x₀ : Fin N → ℤ,
        LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x₀ ≠ 0 := by
      by_contra! hall
      exact hu0 (LatticeD1p.toFun_injective (by norm_num)
        (by exact_mod_cast (by omega : 2 < N))
        (by rw [LatticeD1p.toFun_zero]; exact funext hall))
    obtain ⟨x₀, hx₀⟩ := hex_x
    have hsumm : Summable fun x : Fin N → ℤ ↦
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) u x| ^ α :=
      (memℓp_iff_summable_rpow hα0 _).mp hu_lp
    let S : ℝ := ∑' x : Fin N → ℤ,
      |LatticeD1p.toFun (by norm_num) (by exact_mod_cast (by omega : 2 < N)) u x| ^ α
    have hS_pos : 0 < S :=
      (Real.rpow_pos_of_pos (abs_pos.mpr hx₀) α).trans_le
        (hsumm.le_tsum x₀ fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    let t : ℝ := S ^ (1 / α)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hS_pos _
    have ht_alpha : t ^ α = S := by
      dsimp [t]
      rw [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have ht_pAlpha : t ^ (pAlpha N α) = S ^ ((N : ℝ) / ((N : ℝ) + α)) := by
      rw [← ht_alpha, ← Real.rpow_mul ht_pos.le]
      congr 1
      rw [pAlpha_def]; ring
    have hm_le : constrainedMin hN α t ≤ bornInfeldEnergy u :=
      constrainedMin_le_of_mem hN hu_adm hu_lp ht_alpha.symm
    calc sInf Q ≤ constrainedMin hN α t / t ^ (pAlpha N α) := csInf_le hQ_bdd ⟨t, ht_pos, rfl⟩
      _ ≤ bornInfeldEnergy u / t ^ (pAlpha N α) :=
          div_le_div_of_nonneg_right hm_le (Real.rpow_nonneg ht_pos.le _)
      _ = bornInfeldEnergy u / S ^ ((N : ℝ) / ((N : ℝ) + α)) := by rw [ht_pAlpha]

end QuotientRelation

/-! ### 5. Lower semicontinuity of `t ↦ m(t) / t^{p_α}` -/

section LowerSemicontinuity

/-- Sequential lower semicontinuity of `t ↦ constrainedMin hN α t / t ^ (pAlpha N α)` on `(0, ∞)`
valued in `EReal` (`3 ≤ N`, `criticalExp N < α`). -/
theorem constrainedMin_div_le_liminf {N : ℕ} (hN : 3 ≤ N) {α t₀ : ℝ}
    (hα : criticalExp N < α) (ht₀ : 0 < t₀) {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (ht_lim : Tendsto t atTop (𝓝 t₀)) :
    ((constrainedMin hN α t₀ / t₀ ^ (pAlpha N α) : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦
        ((constrainedMin hN α (t n) / (t n) ^ (pAlpha N α) : ℝ) : EReal)) atTop := by
  have hα0 : 0 < α := (criticalExp_pos hN).trans hα
  have hp_pos : 0 < pAlpha N α := pAlpha_pos (by omega) hα0
  let q : ℕ → ℝ := fun n ↦ constrainedMin hN α (t n) / (t n) ^ (pAlpha N α)
  have hq_nn : ∀ n, 0 ≤ q n := fun n ↦
    div_nonneg (constrainedMin_nonneg hN α (t n)) (Real.rpow_nonneg (ht n).le _)
  have hL_nonneg : (0 : EReal) ≤ Filter.liminf (fun n ↦ (q n : EReal)) atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr (hq_nn n))
  match hL : Filter.liminf (fun n ↦ (q n : EReal)) atTop with
  | ⊥ =>
    rw [hL] at hL_nonneg
    exact absurd hL_nonneg (not_le_of_gt EReal.bot_lt_zero)
  | ⊤ => exact le_top
  | (c : ℝ) =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt_eps : Filter.liminf (fun n ↦ (q n : EReal)) atTop < ((c + ε : ℝ) : EReal) := by
      rw [hL]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hfreq : ∃ᶠ n in atTop, q n < c + ε := by
      have hf := Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_eps
      exact hf.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
    obtain ⟨φ, hφ, hqφ⟩ := Filter.extraction_of_frequently_atTop hfreq
    let s : ℕ → ℝ := t ∘ φ
    have hs_pos : ∀ k, 0 < s k := fun k ↦ ht (φ k)
    have hs_lim : Tendsto s atTop (𝓝 t₀) := ht_lim.comp hφ.tendsto_atTop
    choose u hu_mem hu_tsum hu_J using
      fun k ↦ exists_minimizer_constrainedMin hN hα (hs_pos k)
    have hu_J_le : ∀ k, bornInfeldEnergy (u k) ≤ (c + ε) * (s k) ^ (pAlpha N α) := by
      intro k
      have hsp_pos : 0 < (s k) ^ (pAlpha N α) := Real.rpow_pos_of_pos (hs_pos k) _
      rw [hu_J k]
      exact ((div_lt_iff₀ hsp_pos).mp (hqφ k)).le
    have hs_rpow_lim : Tendsto (fun k ↦ (s k) ^ (pAlpha N α)) atTop (𝓝 (t₀ ^ (pAlpha N α))) :=
      (Real.continuous_rpow_const hp_pos.le).continuousAt.tendsto.comp hs_lim
    have hmaj_lim : Tendsto (fun k ↦ (c + ε) * (s k) ^ (pAlpha N α)) atTop
        (𝓝 ((c + ε) * t₀ ^ (pAlpha N α))) :=
      hs_rpow_lim.const_mul (c + ε)
    obtain ⟨B, hB⟩ := hmaj_lim.isBoundedUnder_le
    rw [eventually_map, eventually_atTop] at hB
    obtain ⟨K, hK⟩ := hB
    let u' : ℕ → LatticeD1p N 2 (by norm_num) := fun k ↦ u (k + K)
    let s' : ℕ → ℝ := fun k ↦ s (k + K)
    have hs'_lim : Tendsto s' atTop (𝓝 t₀) := hs_lim.comp (tendsto_add_atTop_nat K)
    have hB_nn : 0 ≤ B := (bornInfeldEnergy_nonneg (u K)).trans
      ((hu_J_le K).trans (hK K le_rfl))
    have hu'_norm_le : ∀ k : ℕ, ‖u' k‖ ≤ √(2 * B) := by
      intro k
      have hJ : bornInfeldEnergy (u' k) ≤ B :=
        (hu_J_le (k + K)).trans (hK (k + K) (Nat.le_add_left K k))
      exact Real.le_sqrt_of_sq_le
        (by linarith [half_norm_sq_le_bornInfeldEnergy (hu_mem (k + K)).1])
    obtain ⟨w, ψ, hψ, hw_mem, hweak, htend_tsum⟩ :=
      exists_weak_and_tsum_rpow_tendsto_subseq hN hα (fun k ↦ (hu_mem (k + K)).1)
        (fun k ↦ (hu_mem (k + K)).2) hu'_norm_le
    have hw_tsum : ∑' x : Fin N → ℤ,
        |LatticeD1p.toFun (by norm_num)
          (by exact_mod_cast (by omega : 2 < N)) w x| ^ α = t₀ ^ α := by
      have hrhs_lim : Tendsto (fun m ↦ (s' (ψ m)) ^ α) atTop (𝓝 (t₀ ^ α)) :=
        (Real.continuous_rpow_const hα0.le).continuousAt.tendsto.comp
          (hs'_lim.comp hψ.tendsto_atTop)
      have heq_seq : Tendsto (fun m ↦ ∑' x : Fin N → ℤ,
          |LatticeD1p.toFun (by norm_num)
            (by exact_mod_cast (by omega : 2 < N)) (u' (ψ m)) x| ^ α) atTop (𝓝 (t₀ ^ α)) :=
        hrhs_lim.congr fun m ↦ (hu_tsum (ψ m + K)).symm
      exact tendsto_nhds_unique htend_tsum heq_seq
    have hm_t0_le : constrainedMin hN α t₀ ≤ bornInfeldEnergy w :=
      constrainedMin_le_of_mem hN hw_mem.1 (memℓp_toFun_of_criticalExp_le hN hα.le w) hw_tsum
    have hsub_maj_lim : Tendsto (fun m ↦ (c + ε) * (s' (ψ m)) ^ (pAlpha N α)) atTop
        (𝓝 ((c + ε) * t₀ ^ (pAlpha N α))) :=
      (hmaj_lim.comp (tendsto_add_atTop_nat K)).comp hψ.tendsto_atTop
    have hbdd_sub : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ bornInfeldEnergy (u' (ψ m))) :=
      ⟨B, eventually_map.mpr (Eventually.of_forall fun m ↦
        (hu_J_le (ψ m + K)).trans (hK (ψ m + K) (Nat.le_add_left K (ψ m))))⟩
    have hw_J_le : bornInfeldEnergy w ≤ (c + ε) * t₀ ^ (pAlpha N α) := by
      have h1 := bornInfeldEnergy_le_liminf_of_bddAbove (fun m ↦ (hu_mem (ψ m + K)).1) hweak
        hbdd_sub
      have h2 : Filter.liminf (fun m ↦ bornInfeldEnergy (u' (ψ m))) atTop ≤
          Filter.liminf (fun m ↦ (c + ε) * (s' (ψ m)) ^ (pAlpha N α)) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall fun m ↦ hu_J_le (ψ m + K))
          ⟨0, eventually_map.mpr (Eventually.of_forall fun m ↦ bornInfeldEnergy_nonneg _)⟩
          hsub_maj_lim.isBoundedUnder_le.isCoboundedUnder_ge
      exact h1.trans (h2.trans_eq hsub_maj_lim.liminf_eq)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos ht₀ _)).mpr (hm_t0_le.trans hw_J_le)

/-- Topological lower semicontinuity of `t ↦ constrainedMin hN α t / t ^ (pAlpha N α)` on `(0, ∞)`
(`3 ≤ N`, `criticalExp N < α`). -/
theorem lowerSemicontinuousOn_constrainedMin_div {N : ℕ} (hN : 3 ≤ N) {α : ℝ}
    (hα : criticalExp N < α) :
    LowerSemicontinuousOn (fun t ↦ constrainedMin hN α t / t ^ (pAlpha N α)) (Set.Ioi 0) := by
  let F : ℝ → ℝ := fun t ↦ constrainedMin hN α t / t ^ (pAlpha N α)
  intro t₀ (ht₀ : 0 < t₀) y hy
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht₀)]
  by_contra hnot
  have hfreq : ∃ᶠ t in 𝓝 t₀, F t ≤ y := by
    rw [Filter.not_eventually] at hnot
    exact hnot.mono fun t ht ↦ not_lt.mp ht
  have hex_seq : ∀ n : ℕ, ∃ tn : ℝ,
      0 < tn ∧ dist tn t₀ < 1 / ((n : ℝ) + 1) ∧ F tn ≤ y := by
    intro n
    have hball : Metric.ball t₀ (1 / ((n : ℝ) + 1)) ∩ Set.Ioi 0 ∈ 𝓝 t₀ :=
      Filter.inter_mem (Metric.ball_mem_nhds t₀ (by positivity)) (Ioi_mem_nhds ht₀)
    obtain ⟨tn, hle, hmem⟩ := (hfreq.and_eventually hball).exists
    exact ⟨tn, hmem.2, Metric.mem_ball.mp hmem.1, hle⟩
  choose t ht_pos ht_dist ht_le using hex_seq
  have ht_lim : Tendsto t atTop (𝓝 t₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (ht_dist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlsc := constrainedMin_div_le_liminf hN hα ht₀ ht_pos ht_lim
  have hliminf_le : Filter.liminf (fun n ↦ (F (t n) : EReal)) atTop ≤ (y : EReal) :=
    (Filter.liminf_le_liminf
      (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (ht_le n))).trans_eq
      tendsto_const_nhds.liminf_eq
  have hle_y : F t₀ ≤ y := EReal.coe_le_coe_iff.mp (hlsc.trans hliminf_le)
  linarith

end LowerSemicontinuity

end Papers.arxiv_2609_18142
