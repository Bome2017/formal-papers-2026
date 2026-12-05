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

public import Papers.arxiv_2603_27641.LeadingOrder
public import Papers.arxiv_2603_27641.HighOrder
public import Papers.arxiv_2603_27641.EnergyAndPWE

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Source Discrepancy Counterexamples and Intended-Domain Non-Vacuity Witnesses

Formalizes Counterexamples 1–3 (`\label{IRv}`–`\label{IRvii}` / `\label{WaveAdim1}`,
`\label{propNRJ2}` / `\label{Balance-NRJ2}`, Remark 2 `\label{FU0_perf_contact}`) and Section 4.c.1
/ Appendix B non-vacuity witnesses (`README.md#formalization-notes`). -/

namespace Papers.arxiv_2603_27641
open scoped Topology Matrix
open Filter MeasureTheory Set
public section

private theorem fin2_cases (ℓ : Fin 2) : ℓ = 0 ∨ ℓ = 1 := by fin_cases ℓ <;> simp
private theorem piecewiseC1_congr_subintervals {N : ℕ} {P : InterfacePartition N} {f g : ℝ → ℝ}
    (hg : PiecewiseC1 P g) (hper : Function.Periodic f 1)
    (heq : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, f y = g y) :
    PiecewiseC1 P f ∧ (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv f y = deriv g y) ∧
    (∀ ℓ : Fin N, jump f (P.pos ℓ) = jump g (P.pos ℓ) ∧
      ifaceMean f (P.pos ℓ) = ifaceMean g (P.pos ℓ)) := by
  have hpc := hg.toPiecewiseCont.congr_subintervals hper heq
  have hev : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, f =ᶠ[𝓝 y] g := fun ℓ y hy ↦
    Filter.eventually_of_mem ((P.isOpen_subinterval ℓ).mem_nhds hy) (heq ℓ)
  have hd := fun ℓ y (hy : y ∈ P.subinterval ℓ) ↦ (hev ℓ y hy).deriv_eq
  exact ⟨⟨hpc, fun ℓ y hy ↦ (((hg.differentiableOn ℓ).differentiableAt
      ((P.isOpen_subinterval ℓ).mem_nhds hy)).congr_of_eventuallyEq
      (hev ℓ y hy)).differentiableWithinAt,
    hg.deriv_piecewiseCont.congr_subintervals (periodic_deriv hpc.periodic) hd⟩, hd,
    jump_congr_subintervals hpc hg.toPiecewiseCont heq⟩
private theorem flux_const_c1 {N : ℕ} {P : InterfacePartition N} {f : ℝ → ℝ} {C : ℝ}
    (hper : Function.Periodic f 1) (heq : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, f y = C) :
    PiecewiseC1 P f ∧ (∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ, deriv f y = 0) ∧
    (∀ ℓ : Fin N, jump f (P.pos ℓ) = 0 ∧ ifaceMean f (P.pos ℓ) = C) := by
  rcases piecewiseC1_congr_subintervals (piecewiseC1_const P C) hper heq with ⟨hc1, hd, hj⟩
  exact ⟨hc1, fun ℓ y hy ↦ (hd ℓ y hy).trans (deriv_const y C),
    fun ℓ ↦ ⟨(hj ℓ).1.trans (jump_const C _), (hj ℓ).2.trans (ifaceMean_const C _)⟩⟩
private theorem inv_add_sin_derivs (A k t₀ : ℝ) {f : ℝ → ℝ}
    (hf : f = fun τ ↦ (A + k * Real.sin τ)⁻¹) (hpos : ∀ τ, 0 < A + k * Real.sin τ) :
    (∀ τ, HasDerivAt f (-(k * Real.cos τ) * ((A + k * Real.sin τ) ^ 2)⁻¹) τ) ∧
    DifferentiableAt ℝ (deriv f) t₀ ∧
    deriv (deriv f) t₀ = k * Real.sin t₀ * ((A + k * Real.sin t₀) ^ 2)⁻¹ -
      -(k * Real.cos t₀) * (2 * (A + k * Real.sin t₀) * (k * Real.cos t₀)) /
        ((A + k * Real.sin t₀) ^ 2) ^ 2 := by
  subst hf; have hd1 : ∀ τ, HasDerivAt (fun s ↦ (A + k * Real.sin s)⁻¹)
      (-(k * Real.cos τ) * ((A + k * Real.sin τ) ^ 2)⁻¹) τ := fun τ ↦
    ((((Real.hasDerivAt_sin τ).const_mul k).const_add A).inv (ne_of_gt (hpos τ))).congr_deriv
      (by ring)
  have hc : HasDerivAt (fun τ ↦ -(k * Real.cos τ)) (k * Real.sin t₀) t₀ :=
    (((Real.hasDerivAt_cos t₀).const_mul k).fun_neg).congr_deriv (by ring)
  have hsq : HasDerivAt (fun τ ↦ (A + k * Real.sin τ) ^ 2)
      (2 * (A + k * Real.sin t₀) * (k * Real.cos t₀)) t₀ :=
    ((((Real.hasDerivAt_sin t₀).const_mul k).const_add A).pow 2).congr_deriv (by simp)
  have hd2 := hc.fun_mul (hsq.fun_inv (pow_ne_zero 2 (ne_of_gt (hpos t₀))))
  rw [show (fun τ ↦ -(k * Real.cos τ) * ((A + k * Real.sin τ) ^ 2)⁻¹) =
      deriv (fun s ↦ (A + k * Real.sin s)⁻¹) from (funext fun τ ↦ (hd1 τ).deriv).symm] at hd2
  exact ⟨hd1, hd2.differentiableAt, hd2.deriv.trans (by ring)⟩
private theorem tendsto_nhdsWithin_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (vR vL : ℝ) (hab : a < b)
    (hg : Continuous g) (ha : g a = vR) (hb : g b = vL) (heq : ∀ y ∈ Set.Ioo a b, f y = g y) :
    Tendsto f (𝓝[>] a) (𝓝 vR) ∧ Tendsto f (𝓝[<] b) (𝓝 vL) :=
  ⟨(ha ▸ (hg.tendsto a).mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun y hy ↦ (heq y hy).symm),
    (hb ▸ (hg.tendsto b).mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun y hy ↦ (heq y hy).symm)⟩

/-- Two-interface partition of $[0, 1]$ with interfaces at $y_0 = 0$ and $y_1 = 1/4$. -/
noncomputable def twoIfacePartition : InterfacePartition 2 :=
  ⟨![0, 1 / 4, 1], rfl, rfl, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num⟩
@[simp] theorem twoIfacePartition_nodes_zero : twoIfacePartition.nodes 0 = 0 := by rfl
@[simp] theorem twoIfacePartition_nodes_one : twoIfacePartition.nodes 1 = 1 / 4 := by rfl
@[simp] theorem twoIfacePartition_nodes_two : twoIfacePartition.nodes 2 = 1 := by rfl
@[simp] theorem twoIfacePartition_pos_zero : twoIfacePartition.pos 0 = 0 := by
  rw [InterfacePartition.pos_def]; rfl
@[simp] theorem twoIfacePartition_pos_one : twoIfacePartition.pos 1 = 1 / 4 := by
  rw [InterfacePartition.pos_def]; rfl
@[simp] theorem twoIfacePartition_subinterval_zero :
    twoIfacePartition.subinterval 0 = Set.Ioo (0 : ℝ) (1 / 4) := by
  rw [InterfacePartition.subinterval_def]; rfl
@[simp] theorem twoIfacePartition_subinterval_one :
    twoIfacePartition.subinterval 1 = Set.Ioo (1 / 4 : ℝ) 1 := by
  rw [InterfacePartition.subinterval_def]; rfl

private noncomputable def twoIfaceQuad (q d c₀ J₁ y : ℝ) : ℝ :=
  let z := Int.fract y; q * z ^ 2 + d * z + c₀ + if z < 1 / 4 then 0 else J₁
private theorem twoIfaceQuad_sub (q d c₀ J₁ : ℝ) :
    (∀ y ∈ Set.Ioo (0 : ℝ) (1 / 4), twoIfaceQuad q d c₀ J₁ y = q * y ^ 2 + d * y + c₀) ∧
    (∀ y ∈ Set.Ioo (1 / 4 : ℝ) 1, twoIfaceQuad q d c₀ J₁ y = q * y ^ 2 + d * y + (c₀ + J₁)) :=
  ⟨fun y hy ↦ by rw [twoIfaceQuad, Int.fract_eq_self.mpr ⟨hy.1.le, by linarith [hy.2]⟩]
                 simp only [hy.2, ↓reduceIte, add_zero],
   fun y hy ↦ by rw [twoIfaceQuad, Int.fract_eq_self.mpr ⟨by linarith [hy.1], hy.2⟩]
                 simp only [not_lt.mpr hy.1.le, ↓reduceIte]; ring⟩
private theorem twoIfaceQuad_sub0 (q d c₀ : ℝ) (ℓ : Fin 2) {y : ℝ}
    (hy : y ∈ twoIfacePartition.subinterval ℓ) :
    twoIfaceQuad q d c₀ 0 y = q * y ^ 2 + d * y + c₀ := by
  rcases fin2_cases ℓ with rfl | rfl
  · exact (twoIfaceQuad_sub q d c₀ 0).1 y (twoIfacePartition_subinterval_zero ▸ hy)
  · simpa using (twoIfaceQuad_sub q d c₀ 0).2 y (twoIfacePartition_subinterval_one ▸ hy)
private theorem twoIfaceQuad_pc (q d c₀ J₁ : ℝ) :
    PiecewiseCont twoIfacePartition (twoIfaceQuad q d c₀ J₁) ∧
    Function.rightLim (twoIfaceQuad q d c₀ J₁) 0 = c₀ ∧
    Function.leftLim (twoIfaceQuad q d c₀ J₁) (1 / 4) = q / 16 + d / 4 + c₀ ∧
    Function.rightLim (twoIfaceQuad q d c₀ J₁) (1 / 4) = q / 16 + d / 4 + c₀ + J₁ ∧
    Function.leftLim (twoIfaceQuad q d c₀ J₁) 1 = q + d + c₀ + J₁ := by
  have hp : ∀ k : ℝ, Continuous fun z ↦ q * z ^ 2 + d * z + k := fun _ ↦ by fun_prop
  rcases twoIfaceQuad_sub q d c₀ J₁ with ⟨hs0, hs1⟩
  rcases tendsto_nhdsWithin_congr_Ioo c₀ (q / 16 + d / 4 + c₀) (by norm_num : (0 : ℝ) < 1 / 4)
      (hp c₀) (by ring) (by ring) hs0 with ⟨htR0, htL0⟩
  rcases tendsto_nhdsWithin_congr_Ioo (q / 16 + d / 4 + c₀ + J₁) (q + d + c₀ + J₁)
      (by norm_num : (1 / 4 : ℝ) < 1) (hp (c₀ + J₁)) (by ring) (by ring) hs1 with ⟨htR1, htL1⟩
  exact ⟨⟨fun y ↦ by simp [twoIfaceQuad], fun ℓ ↦ by rcases fin2_cases ℓ with rfl | rfl; exacts
      [twoIfacePartition_subinterval_zero ▸ (hp c₀).continuousOn.congr hs0,
       twoIfacePartition_subinterval_one ▸ (hp (c₀ + J₁)).continuousOn.congr hs1],
    fun ℓ ↦ by rcases fin2_cases ℓ with rfl | rfl; exacts [⟨_, htR0⟩, ⟨_, htR1⟩],
    fun ℓ ↦ by rcases fin2_cases ℓ with rfl | rfl; exacts [⟨_, htL0⟩, ⟨_, htL1⟩]⟩,
    rightLim_eq_of_tendsto htR0, leftLim_eq_of_tendsto htL0,
    rightLim_eq_of_tendsto htR1, leftLim_eq_of_tendsto htL1⟩
private theorem twoIfaceQuad_props (q d c₀ J₁ : ℝ) :
    PiecewiseC1 twoIfacePartition (twoIfaceQuad q d c₀ J₁) ∧
    (∀ ℓ : Fin 2, ∀ y ∈ twoIfacePartition.subinterval ℓ,
      deriv (twoIfaceQuad q d c₀ J₁) y = 2 * q * y + d) ∧
    jump (twoIfaceQuad q d c₀ J₁) 0 = -(q + d + J₁) ∧ jump (twoIfaceQuad q d c₀ J₁) (1 / 4) = J₁ ∧
    ifaceMean (twoIfaceQuad q d c₀ J₁) 0 = c₀ + (q + d + J₁) / 2 ∧
    ifaceMean (twoIfaceQuad q d c₀ J₁) (1 / 4) = q / 16 + d / 4 + c₀ + J₁ / 2 ∧
    cellMean (twoIfaceQuad q d c₀ J₁) = q / 3 + d / 2 + c₀ + 3 / 4 * J₁ := by
  rcases twoIfaceQuad_pc q d c₀ J₁ with ⟨hpc, hR0, hL0, hR1, hL1⟩
  rcases twoIfaceQuad_sub q d c₀ J₁ with ⟨hs0, hs1⟩
  have hpoly : ∀ k y : ℝ, HasDerivAt (fun z : ℝ ↦ q * z ^ 2 + d * z + k) (2 * q * y + d) y :=
    fun k y ↦ ((((hasDerivAt_pow 2 y).const_mul q).fun_add
      ((hasDerivAt_id y).const_mul d)).add_const k).congr_deriv (by simp; ring)
  have hhd : ∀ ℓ : Fin 2, ∀ y ∈ twoIfacePartition.subinterval ℓ,
      HasDerivAt (twoIfaceQuad q d c₀ J₁) (2 * q * y + d) y := fun ℓ y hy ↦ by
    rcases fin2_cases ℓ with rfl | rfl
    · exact (hpoly c₀ y).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds (twoIfacePartition_subinterval_zero ▸ hy)) hs0)
    · exact (hpoly (c₀ + J₁) y).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_Ioo.mem_nhds (twoIfacePartition_subinterval_one ▸ hy)) hs1)
  have hder := fun ℓ y (hy : y ∈ twoIfacePartition.subinterval ℓ) ↦ (hhd ℓ y hy).deriv
  have hd_pc := (twoIfaceQuad_pc 0 (2 * q) d 0).1.congr_subintervals (periodic_deriv hpc.periodic)
    fun ℓ y hy ↦ by rw [hder ℓ y hy, twoIfaceQuad_sub0 _ _ _ ℓ hy]; ring
  have hc : ∀ a b k : ℝ, a ≤ b →
      (∀ y ∈ Set.Ioo a b, twoIfaceQuad q d c₀ J₁ y = q * y ^ 2 + d * y + k) →
      (∫ y in a..b, twoIfaceQuad q d c₀ J₁ y) =
        (q / 3 * b ^ 3 + d / 2 * b ^ 2 + k * b) - (q / 3 * a ^ 3 + d / 2 * a ^ 2 + k * a) :=
    fun a b k hab heq ↦ (intervalIntegral.integral_congr_ae (g := fun y ↦ q * y ^ 2 + d * y + k)
      (by filter_upwards [show ∀ᵐ y ∂volume, y ≠ b by rw [ae_iff]; simp] with y hyb hy
          rw [Set.uIoc_of_le hab] at hy; exact heq y ⟨hy.1, lt_of_le_of_ne hy.2 hyb⟩)).trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
        ((((hasDerivAt_pow 3 x).const_mul (q / 3)).fun_add ((hasDerivAt_pow 2 x).const_mul
          (d / 2))).fun_add ((hasDerivAt_id x).const_mul k)).congr_deriv (by simp; ring))
        ((by fun_prop : Continuous _).intervalIntegrable _ _))
  exact ⟨⟨hpc, fun ℓ y hy ↦ (hhd ℓ y hy).differentiableAt.differentiableWithinAt, hd_pc⟩, hder,
    by rw [jump_zero_eq_of_periodic hpc.periodic, hR0, hL1]; ring, by rw [jump_def, hR1, hL0]; ring,
    by rw [ifaceMean_zero_eq_of_periodic hpc.periodic, hR0, hL1]; ring,
    by rw [ifaceMean_def, hR1, hL0]; ring, by
      rw [cellMean_eq_sum_subintervals twoIfacePartition hpc, Fin.sum_univ_two]
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
        twoIfacePartition_nodes_zero, twoIfacePartition_nodes_one, twoIfacePartition_nodes_two]
      rw [hc 0 (1 / 4) c₀ (by norm_num) hs0, hc (1 / 4) 1 (c₀ + J₁) (by norm_num) hs1]; ring⟩
private noncomputable def twoIfaceAffine (d J₁ : ℝ) : ℝ → ℝ :=
  twoIfaceQuad 0 d (-d / 2 - 3 / 4 * J₁) J₁
private theorem twoIfaceAffine_props (d J₁ : ℝ) :
    PiecewiseC1 twoIfacePartition (twoIfaceAffine d J₁) ∧
    (∀ ℓ : Fin 2, ∀ y ∈ twoIfacePartition.subinterval ℓ, deriv (twoIfaceAffine d J₁) y = d) ∧
    jump (twoIfaceAffine d J₁) 0 = -(d + J₁) ∧ jump (twoIfaceAffine d J₁) (1 / 4) = J₁ ∧
    ifaceMean (twoIfaceAffine d J₁) 0 = -(1 / 4) * J₁ ∧ cellMean (twoIfaceAffine d J₁) = 0 := by
  rcases twoIfaceQuad_props 0 d (-d / 2 - 3 / 4 * J₁) J₁ with ⟨hc1, hd, hj0, hj1, hm0, _, hcell⟩
  exact ⟨hc1, fun ℓ y hy ↦ by change deriv (twoIfaceQuad _ _ _ _) y = d; rw [hd ℓ y hy]; ring,
    by change jump (twoIfaceQuad _ _ _ _) 0 = _; rw [hj0]; ring, hj1,
    by change ifaceMean (twoIfaceQuad _ _ _ _) 0 = _; rw [hm0]; ring,
    by change cellMean (twoIfaceQuad _ _ _ _) = 0; rw [hcell]; ring⟩

/-! ### Counterexample 1: `(IRv)`–`(IRvii)` and First-Order Willis Coupling -/

/-- Time-modulated compliances $c_0(t) = 1$, $c_1(t) = 2 + \sin t \ge 1$ for Counterexample 1. -/
noncomputable def willisCexCompliance : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun t ↦ 2 + Real.sin t]
@[simp] theorem willisCexCompliance_zero_apply (t : ℝ) : willisCexCompliance 0 t = 1 := by rfl
@[simp] theorem willisCexCompliance_one_apply (t : ℝ) :
    willisCexCompliance 1 t = 2 + Real.sin t := by rfl
/-- Time-modulated masses $m_0(t) = 2 + 2\sin t \ge 0$, $m_1(t) = 0$ for Counterexample 1. -/
noncomputable def willisCexMass : Fin 2 → ℝ → ℝ := ![fun t ↦ 2 + 2 * Real.sin t, fun _ ↦ 0]
@[simp] theorem willisCexMass_zero_apply (t : ℝ) : willisCexMass 0 t = 2 + 2 * Real.sin t := by rfl
@[simp] theorem willisCexMass_one_apply (t : ℝ) : willisCexMass 1 t = 0 := by rfl
/-- Effective rigidity $\beta_0(t) = (4 + \sin t)^{-1}$ of the Counterexample 1 system. -/
noncomputable def willisCexBeta0 (t : ℝ) : ℝ := (4 + Real.sin t)⁻¹
/-- Corrector $P_1(y, t)$ solving $(\mathscr{P}_1)$ for all $t \in \mathbb{R}$. -/
noncomputable def willisCexP1 (y t : ℝ) : ℝ :=
  twoIfaceAffine (willisCexBeta0 t - 1) (1 - 2 * willisCexBeta0 t) y
/-- Corrector $p_3 = p_4$ solving $(\mathscr{P}_3)$ and $(\mathscr{P}_4)$ at $t = 0$. -/
noncomputable def willisCexP3AtZero (y : ℝ) : ℝ := twoIfaceQuad (-1) (3 / 4) (-5 / 12) (1 / 2) y

/-- `willisCexP1` solves $(\mathscr{P}_1)$ for all $t$, with zero-mean time derivatives and
$\llangle \partial_t P_1 \rrangle_0 = -1/32$, $\llangle \partial_{tt}^2 P_1 \rrangle_0 = 1/64$. -/
theorem willisCexP1_solves_all (t : ℝ) :
    (∀ τ, 1 ≤ willisCexCompliance 0 τ ∧ 1 ≤ willisCexCompliance 1 τ ∧
      0 ≤ willisCexMass 0 τ ∧ 0 ≤ willisCexMass 1 τ) ∧
    SolvesCellP1 twoIfacePartition (fun _ ↦ 1) (fun ℓ ↦ willisCexCompliance ℓ t)
      (fun y ↦ willisCexP1 y t) ∧ cellMean (fun y ↦ partialT willisCexP1 y 0) = 0 ∧
    ifaceMean (fun y ↦ partialT willisCexP1 y 0) 0 = -1 / 32 ∧
    cellMean (fun y ↦ partialTT willisCexP1 y 0) = 0 ∧
    ifaceMean (fun y ↦ partialTT willisCexP1 y 0) 0 = 1 / 64 := by
  have hpos4 : 4 + Real.sin t ≠ 0 := ne_of_gt (by linarith [Real.neg_one_le_sin t])
  rcases twoIfaceAffine_props (willisCexBeta0 t - 1) (1 - 2 * willisCexBeta0 t) with
    ⟨hc1_p1, hder_p1, hj0_p1, hj1_p1, _, hmean_p1⟩
  rcases flux_const_c1 (f := fun z ↦ (1 : ℝ) * (1 + deriv (fun y ↦ willisCexP1 y t) z))
      (C := willisCexBeta0 t) (fun z ↦ by
        change 1 * (1 + deriv (twoIfaceAffine _ _) (z + 1)) = _
        rw [periodic_deriv hc1_p1.toPiecewiseCont.periodic z]; rfl)
      (fun ℓ y hy ↦ by change _ * (1 + deriv (twoIfaceAffine _ _) y) = _; rw [hder_p1 ℓ y hy]; ring)
    with ⟨hfl_c1, hfl_d, hfl_jm⟩
  have hp1 : SolvesCellP1 twoIfacePartition (fun _ ↦ 1) (fun ℓ ↦ willisCexCompliance ℓ t)
      (fun y ↦ willisCexP1 y t) := by
    rw [solvesCellP1_iff]; refine ⟨hc1_p1, hfl_c1, fun ℓ y hy ↦ by rw [hfl_d ℓ y hy, add_zero],
      fun ℓ ↦ ?_, fun ℓ ↦ (hfl_jm ℓ).1, hmean_p1⟩
    rw [(hfl_jm ℓ).2]; rcases fin2_cases ℓ with rfl | rfl
    · rw [twoIfacePartition_pos_zero]; change jump (twoIfaceAffine _ _) 0 = _
      rw [hj0_p1]; simp; ring
    · rw [twoIfacePartition_pos_one]; change jump (twoIfaceAffine _ _) (1 / 4) = _
      rw [hj1_p1]; simp [willisCexBeta0]; field_simp [hpos4]; ring
  rcases inv_add_sin_derivs 4 1 0 (f := willisCexBeta0) (funext fun _ ↦ by simp [willisCexBeta0])
      (fun τ ↦ by linarith [Real.neg_one_le_sin τ]) with ⟨hd1, hd_diff, hd2⟩
  have hβ_d : deriv willisCexBeta0 0 = -1 / 16 ∧ deriv (deriv willisCexBeta0) 0 = 1 / 32 :=
    ⟨by rw [(hd1 0).deriv, Real.sin_zero, Real.cos_zero]; norm_num,
      by rw [hd2, Real.sin_zero, Real.cos_zero]; norm_num⟩
  have hlin : ∀ {f : ℝ → ℝ} (c τ : ℝ) (hf : HasDerivAt f (deriv f τ) τ) (y : ℝ),
      deriv (fun s ↦ twoIfaceAffine (f s - c) (c - 2 * f s) y) τ =
        twoIfaceAffine (deriv f τ) (-2 * deriv f τ) y := fun {f} c τ hf y ↦ by
    set z := Int.fract y; set r : ℝ := if z < 1 / 4 then 0 else 1
    rw [show (fun s ↦ twoIfaceAffine (f s - c) (c - 2 * f s) y) = fun s ↦
        (z + 1 - 2 * r) * f s + c * (-z - 1 / 4 + r) from funext fun s ↦ by
      simp only [twoIfaceAffine, twoIfaceQuad, z, r]; split_ifs <;> ring,
      ((hf.const_mul _).add_const _).deriv]
    simp only [twoIfaceAffine, twoIfaceQuad, z, r]; split_ifs <;> ring
  have hpt : ∀ y τ, partialT willisCexP1 y τ =
      twoIfaceAffine (deriv willisCexBeta0 τ) (-2 * deriv willisCexBeta0 τ) y := fun y τ ↦ by
    rw [partialT_apply]; exact hlin 1 τ (hd1 τ).differentiableAt.hasDerivAt y
  have hdt_fn : (fun y ↦ partialT willisCexP1 y 0) = twoIfaceAffine (-1 / 16) (1 / 8) :=
    funext fun y ↦ by rw [hpt y 0, hβ_d.1]; norm_num
  have hdtt_fn : (fun y ↦ partialTT willisCexP1 y 0) = twoIfaceAffine (1 / 32) (-1 / 16) :=
    funext fun y ↦ by
      rw [partialTT_apply, partialT_apply, show (fun τ ↦ partialT willisCexP1 y τ) =
        fun τ ↦ twoIfaceAffine (deriv willisCexBeta0 τ - 0) (0 - 2 * deriv willisCexBeta0 τ) y from
          funext fun τ ↦ by rw [hpt y τ]; simp only [sub_zero, zero_sub, neg_mul],
        hlin 0 0 hd_diff.hasDerivAt y, hβ_d.2]; norm_num
  rcases twoIfaceAffine_props (-1 / 16) (1 / 8) with ⟨_, _, _, _, hdt_m0, hdt_cm⟩
  rcases twoIfaceAffine_props (1 / 32) (-1 / 16) with ⟨_, _, _, _, hdtt_m0, hdtt_cm⟩
  exact ⟨fun τ ↦ by
      have hs := Real.neg_one_le_sin τ
      simp only [willisCexCompliance_zero_apply, willisCexCompliance_one_apply,
        willisCexMass_zero_apply, willisCexMass_one_apply]
      exact ⟨le_rfl, by linarith, by linarith, le_rfl⟩,
    hp1, by rw [hdt_fn, hdt_cm], by rw [hdt_fn, hdt_m0]; norm_num,
    by rw [hdtt_fn, hdtt_cm], by rw [hdtt_fn, hdtt_m0]; norm_num⟩

private theorem willisCexMass_deriv_zero :
    (fun ℓ ↦ deriv (willisCexMass ℓ) 0) = fun ℓ ↦ willisCexMass ℓ 0 := funext fun ℓ ↦ by
  rcases fin2_cases ℓ with rfl | rfl; exacts [by
    rw [willisCexMass_zero_apply, show willisCexMass 0 = fun τ ↦ 2 + 2 * Real.sin τ from rfl,
      (((Real.hasDerivAt_sin 0).const_mul 2).const_add 2).deriv]; simp, deriv_const 0 0]

/-- `willisCexP3AtZero` solves $(\mathscr{P}_3)$ and $(\mathscr{P}_4)$ at $t = 0$. -/
theorem willisCexP3AtZero_solves :
    SolvesCellP3 twoIfacePartition (fun _ ↦ 1) (fun _ ↦ 1) (fun ℓ ↦ willisCexCompliance ℓ 0)
      (fun ℓ ↦ willisCexMass ℓ 0) willisCexP3AtZero ∧
    SolvesCellP4 twoIfacePartition (fun _ ↦ 1) (fun ℓ ↦ willisCexCompliance ℓ 0)
      (fun ℓ ↦ deriv (willisCexMass ℓ) 0) willisCexP3AtZero := by
  have hp3_eq : willisCexP3AtZero = twoIfaceQuad (-1) (3 / 4) (-5 / 12) (1 / 2) := rfl
  rcases twoIfaceQuad_props (-1) (3 / 4) (-5 / 12) (1 / 2) with ⟨hc1, hder, hj0, hj1, _, _, hmean⟩
  rcases twoIfaceQuad_props 0 (-2) (3 / 4) 0 with ⟨hg_c1, hg_der, hg_j0, hg_j1, hg_m0, hg_m1, _⟩
  rcases piecewiseC1_congr_subintervals hg_c1
      (f := fun y ↦ (1 : ℝ) * (0 + deriv willisCexP3AtZero y))
      (fun y ↦ by dsimp only; rw [hp3_eq, periodic_deriv hc1.toPiecewiseCont.periodic y])
      (fun ℓ y hy ↦ by rw [hp3_eq, hder ℓ y hy, twoIfaceQuad_sub0 _ _ _ ℓ hy]; ring)
    with ⟨hfl_c1, hfl_d, hjm⟩
  have hbvp3 : SolvesCellP3 twoIfacePartition (fun _ ↦ 1) (fun _ ↦ 1)
      (fun ℓ ↦ willisCexCompliance ℓ 0) (fun ℓ ↦ willisCexMass ℓ 0) willisCexP3AtZero := by
    rw [solvesCellP3_iff]; refine ⟨hp3_eq ▸ hc1, hfl_c1, fun ℓ y hy ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_,
      by rw [hp3_eq, hmean]; norm_num⟩
    · rw [hfl_d ℓ y hy, hg_der ℓ y hy, cellMean_const, Fin.sum_univ_two]; simp
    · rcases fin2_cases ℓ with rfl | rfl; exacts
        [by rw [(hjm 0).2, twoIfacePartition_pos_zero, hp3_eq, hj0, hg_m0]; simp; norm_num,
         by rw [(hjm 1).2, twoIfacePartition_pos_one, hp3_eq, hj1, hg_m1]; simp; norm_num]
    · rcases fin2_cases ℓ with rfl | rfl; exacts
        [by rw [(hjm 0).1, twoIfacePartition_pos_zero, hg_j0]; simp,
         by rw [(hjm 1).1, twoIfacePartition_pos_one, hg_j1]; simp]
  have hb3 := (solvesCellP3_iff _ _ _ _ _ _).mp hbvp3
  refine ⟨hbvp3, (solvesCellP4_iff _ _ _ _ _).mpr ?_⟩; rw [willisCexMass_deriv_zero]
  exact ⟨hb3.reg, hb3.flux_reg, fun ℓ y hy ↦ by simpa [cellMean_const] using hb3.ode ℓ y hy,
    hb3.jump_val, hb3.jump_flux, hb3.mean_zero⟩

/-- **Counterexample 1 (`Appendix E`, `\label{IRv}`–`\label{IRvii}` & `\label{WaveAdim1}`)**:
`(IRv)`–`(IRvii)` equal $1/16, -1/32, 1/16$, $W(0) = 1/16$, $W'(0) = 1/32$, and
`firstOrderForcing = 1/8 ≠ 0` on $\overline{u}_0(x, t) = x t$. -/
theorem counterexample_IRv_vi_vii_and_willis :
    let dtP₁ : ℝ → ℝ := fun y ↦ partialT willisCexP1 y 0
    let dttP₁ : ℝ → ℝ := fun y ↦ partialTT willisCexP1 y 0; let u0 : ℝ → ℝ → ℝ := fun x t ↦ x * t
    ∃ p₂ : ℝ → ℝ, SolvesCellP2 twoIfacePartition (fun _ ↦ 1) (fun ℓ ↦ willisCexCompliance ℓ 0)
      (fun y ↦ willisCexP1 y 0) p₂ ∧ (cellMean (fun y ↦ -((1 : ℝ) * dtP₁ y)) -
        ∑ ℓ : Fin 2, willisCexMass ℓ 0 * ifaceMean dtP₁ (twoIfacePartition.pos ℓ) = 1 / 16) ∧
    (cellMean (fun y ↦ -((1 : ℝ) * dttP₁ y)) -
        ∑ ℓ : Fin 2, willisCexMass ℓ 0 * ifaceMean dttP₁ (twoIfacePartition.pos ℓ) = -1 / 32) ∧
    (-∑ ℓ : Fin 2, deriv (willisCexMass ℓ) 0 * ifaceMean dtP₁ (twoIfacePartition.pos ℓ) = 1 / 16) ∧
    willisCoupling twoIfacePartition (fun _ ↦ 1) willisCexMass willisCexP1 0 = 1 / 16 ∧
    willisCouplingDeriv twoIfacePartition (fun _ ↦ 1) willisCexMass willisCexP1 0 = 1 / 32 ∧
    firstOrderForcing twoIfacePartition (fun _ ↦ 1) (fun _ ↦ 1) willisCexMass willisCexP1
      (fun y _ ↦ p₂ y) (fun y _ ↦ willisCexP3AtZero y) (fun y _ ↦ willisCexP3AtZero y)
      u0 0 0 = 1 / 8 := by
  intro dtP₁ dttP₁ u0
  rcases willisCexP1_solves_all 0 with ⟨hadm, hp₁, hdt_cm, hdt_m0, hdtt_cm, hdtt_m0⟩
  rcases willisCexP3AtZero_solves with ⟨hp₃, hp₄⟩
  have hα_pc := piecewiseCont_const twoIfacePartition 1
  have hc_nn : ∀ ℓ : Fin 2, 0 ≤ willisCexCompliance ℓ 0 := fun ℓ ↦ by
    rcases fin2_cases ℓ with rfl | rfl <;> linarith [(hadm 0).1, (hadm 0).2.1]
  rcases exists_solvesCellBVP_zero_source twoIfacePartition hα_pc
      ((solvesCellP1_iff _ _ _ _).mp hp₁).reg.toPiecewiseCont one_pos (fun _ ↦ le_rfl)
      (jU := fun _ ↦ 0) hc_nn with ⟨p₂, hp₂_bvp⟩
  have hp₂ := (solvesCellP2_iff _ _ _ _ _).mpr hp₂_bvp
  have hir : ∀ {g : ℝ → ℝ} {v : ℝ}, cellMean g = 0 → ifaceMean g 0 = v →
      cellMean (fun y ↦ -((1 : ℝ) * g y)) -
        ∑ ℓ : Fin 2, willisCexMass ℓ 0 * ifaceMean g (twoIfacePartition.pos ℓ) = -2 * v :=
    fun {g} {v} hcm hm0 ↦ by
      simp only [one_mul, cellMean_neg, Fin.sum_univ_two, twoIfacePartition_pos_zero,
        willisCexMass_zero_apply, willisCexMass_one_apply, Real.sin_zero]; rw [hcm, hm0]; ring
  have hir5 : cellMean (fun y ↦ -((1 : ℝ) * dtP₁ y)) -
      ∑ ℓ : Fin 2, willisCexMass ℓ 0 * ifaceMean dtP₁ (twoIfacePartition.pos ℓ) = 1 / 16 :=
    (hir hdt_cm hdt_m0).trans (by norm_num)
  have hir6 : cellMean (fun y ↦ -((1 : ℝ) * dttP₁ y)) -
      ∑ ℓ : Fin 2, willisCexMass ℓ 0 * ifaceMean dttP₁ (twoIfacePartition.pos ℓ) = -1 / 32 :=
    (hir hdtt_cm hdtt_m0).trans (by norm_num)
  have hir7 : -∑ ℓ : Fin 2, deriv (willisCexMass ℓ) 0 * ifaceMean dtP₁ (twoIfacePartition.pos ℓ) =
      1 / 16 := by
    simp only [congrFun willisCexMass_deriv_zero, Fin.sum_univ_two, twoIfacePartition_pos_zero,
      willisCexMass_zero_apply, willisCexMass_one_apply, Real.sin_zero, dtP₁, hdt_m0]; norm_num
  have hW : willisCoupling twoIfacePartition (fun _ ↦ 1) willisCexMass willisCexP1 0 = 1 / 16 := by
    rw [willisCoupling_def, ← cellMean_neg]; exact hir5
  have hW' : willisCouplingDeriv twoIfacePartition (fun _ ↦ 1) willisCexMass willisCexP1 0 =
      1 / 32 := by rw [willisCouplingDeriv_def, ← cellMean_neg, Finset.sum_add_distrib]; linarith
  refine ⟨p₂, hp₂, hir5, hir6, hir7, hW, hW', ?_⟩
  set F0 := firstOrderForcing twoIfacePartition (fun _ ↦ 1) (fun _ ↦ 1) willisCexMass willisCexP1
    (fun y _ ↦ p₂ y) (fun y _ ↦ willisCexP3AtZero y) (fun y _ ↦ willisCexP3AtZero y) u0 0 0
  let u1 : ℝ → ℝ → ℝ := fun _ τ ↦ F0 / 6 * τ ^ 2
  have hu1_t : ∀ τ, partialT u1 0 τ = F0 / 3 * τ := fun τ ↦ by
    rw [partialT_apply]; exact (((hasDerivAt_pow 2 τ).const_mul (F0 / 6)).congr_deriv
      (by simp; ring)).deriv
  have hu1_xx : partialXX u1 0 0 = 0 := by
    rw [partialXX_apply, partialX_apply, show (fun ξ ↦ partialX u1 ξ 0) = fun _ ↦ 0 from
      funext fun ξ ↦ by rw [partialX_apply]; exact deriv_const ξ _, deriv_const]
  have hlhs : deriv (fun τ ↦ effectiveAlpha0 (fun _ ↦ 1) willisCexMass τ * partialT u1 0 τ) 0 -
      effectiveBeta0 (fun _ ↦ 1) willisCexCompliance 0 * partialXX u1 0 0 = F0 := by
    rw [hu1_xx, mul_zero, sub_zero, show (fun τ ↦ effectiveAlpha0 (fun _ ↦ 1) willisCexMass τ *
        partialT u1 0 τ) = fun τ ↦ (3 + 2 * Real.sin τ) * (F0 / 3 * τ) from funext fun τ ↦ by
      rw [effectiveAlpha0_def, cellMean_const, Fin.sum_univ_two, willisCexMass_zero_apply,
        willisCexMass_one_apply, hu1_t]; ring]
    exact ((((Real.hasDerivAt_sin 0).const_mul 2).const_add 3).fun_mul
      ((hasDerivAt_id (0 : ℝ)).const_mul (F0 / 3))).deriv.trans (by simp; ring)
  have hgen := first_order_effective_eq_general (u0 := u0) (u1 := u1) (x := 0) (t := 0)
    (P₂ := fun y _ ↦ p₂ y) (P₃ := fun y _ ↦ willisCexP3AtZero y)
    (P₄ := fun y _ ↦ willisCexP3AtZero y) hp₁ hp₂ hp₃ hp₄ hα_pc hα_pc one_pos (fun _ ↦ le_rfl)
    hc_nn hlhs
  have huxt0 : partialXT u0 0 0 = 1 := by
    rw [partialXT_apply, partialT_apply, show (fun τ ↦ partialX u0 0 τ) = id from
      funext fun τ ↦ by rw [partialX_apply]; simp [u0], deriv_id]
  rw [hlhs] at hgen; rw [hgen, hW, hW', huxt0, show partialX u0 0 0 = 0 by
    rw [partialX_apply]; simp [u0]]; norm_num

/-! ### Counterexample 2: Sign Error in Proposition 2 (`propNRJ2`, `Balance-NRJ2`) -/

/-- Smooth localized Gaussian displacement field $U(X, T) = \exp(-X^2)$ for Counterexample 2. -/
noncomputable def nrjCexField (X _T : ℝ) : ℝ := Real.exp (-X ^ 2)
@[simp] theorem nrjCexField_apply (X T : ℝ) : nrjCexField X T = Real.exp (-X ^ 2) := by rfl
/-- Exact dimensional second-order forcing $F(X, T) = -(2 + \sin T)(4X^2 - 2)\exp(-X^2)$. -/
noncomputable def nrjCexForcing (X T : ℝ) : ℝ :=
  -(2 + Real.sin T) * ((4 * X ^ 2 - 2) * Real.exp (-X ^ 2))

private theorem partialT_timeConst (g : ℝ → ℝ) : partialT (fun X _ ↦ g X) = fun _ _ ↦ 0 :=
  funext₂ fun _ _ ↦ by rw [partialT_apply, deriv_const]
private theorem dominatedL2TimeDeriv_timeConst {g : ℝ → ℝ} (hg : Continuous g)
    (hint : Integrable fun X ↦ (g X) ^ 2) (T : ℝ) : DominatedL2TimeDeriv (fun X _ ↦ g X) T := by
  rw [dominatedL2TimeDeriv_iff]; exact ⟨Set.univ, Filter.univ_mem, fun _ ↦ 0, integrable_zero _ _ _,
    fun _ _ ↦ hg.aestronglyMeasurable, hint,
    by simpa [partialT_apply] using aestronglyMeasurable_const,
    fun _ _ _ ↦ differentiableAt_const _, fun _ _ _ ↦ by simp [partialT_apply]⟩

/-- **Counterexample 2 & Non-Vacuity of `energy_balance_repaired` (`\label{propNRJ2}`)**:
$U = \mathrm{nrjCexField}$ solves `\label{eq:dim_order2}` and $\frac{d}{dT}\mathcal{E}(0) > 0$,
while the minus-sign RHS in `\label{Balance-NRJ2}` is `< 0`. -/
theorem counterexample_energy_balance_sign :
    let E₀ : ℝ → ℝ := fun T ↦ 2 + Real.sin T; let B₀ : ℝ → ℝ := fun _ ↦ 0
    let paperRHS : ℝ := externalPower nrjCexForcing nrjCexField 0 -
      (1 / 2) * (∫ X, (deriv E₀ 0 + 1 ^ 2 * 1 * deriv B₀ 0) * (partialX nrjCexField X 0) ^ 2) -
      (1 ^ 2 / 2) * (∫ X, 1 * deriv B₀ 0 * (partialXT nrjCexField X 0) ^ 2)
    (∀ X T, 1 * partialTT nrjCexField X T - (E₀ T + 1 ^ 2 * 1 * B₀ T) * partialXX nrjCexField X T -
        1 ^ 2 * 1 * (deriv B₀ T * partialXXT nrjCexField X T +
          B₀ T * partialXXTT nrjCexField X T) = nrjCexForcing X T) ∧
    0 < deriv (bulkEnergy 1 1 E₀ B₀ B₀ nrjCexField) 0 ∧ paperRHS < 0 ∧
    deriv (bulkEnergy 1 1 E₀ B₀ B₀ nrjCexField) 0 ≠ paperRHS := by
  intro E₀ B₀ paperRHS
  have hd_exp : ∀ ξ, HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2)) (-2 * ξ * Real.exp (-ξ ^ 2)) ξ :=
    fun ξ ↦ (((hasDerivAt_pow 2 ξ).neg).exp).congr_deriv (by simp; ring)
  have hX_c : partialX nrjCexField = fun ξ _ ↦ -2 * ξ * Real.exp (-ξ ^ 2) :=
    funext₂ fun ξ _ ↦ by rw [partialX_apply]; exact (hd_exp ξ).deriv
  have hd2_X : ∀ ξ τ, HasDerivAt (fun z ↦ partialX nrjCexField z τ)
      ((4 * ξ ^ 2 - 2) * Real.exp (-ξ ^ 2)) ξ := fun ξ _ ↦ by
    rw [hX_c]; exact (((hasDerivAt_id ξ).const_mul (-2)).mul (hd_exp ξ)).congr_deriv (by simp; ring)
  have hXX_c : partialXX nrjCexField = fun ξ _ ↦ (4 * ξ ^ 2 - 2) * Real.exp (-ξ ^ 2) :=
    funext₂ fun ξ τ ↦ by rw [partialXX_apply, partialX_apply]; exact (hd2_X ξ τ).deriv
  have hT_z : partialT nrjCexField = fun _ _ ↦ 0 := partialT_timeConst _
  have hTT_z : partialTT nrjCexField = fun _ _ ↦ 0 :=
    funext₂ fun _ _ ↦ by rw [partialTT_apply, hT_z, partialT_timeConst]
  have hXT_z : partialXT nrjCexField = fun _ _ ↦ 0 :=
    funext₂ fun _ _ ↦ by rw [partialXT_apply, hX_c, partialT_timeConst]
  have hXXT_z : partialXXT nrjCexField = fun _ _ ↦ 0 :=
    funext₂ fun _ _ ↦ by rw [partialXXT_apply, hXX_c, partialT_timeConst]
  have hXXTT_z : partialXXTT nrjCexField = fun _ _ ↦ 0 := funext₂ fun _ _ ↦ by
    rw [partialXXTT_apply, partialTT_apply, hXX_c, partialT_timeConst, partialT_timeConst]
  have hpde : ∀ X T, 1 * partialTT nrjCexField X T -
      (E₀ T + 1 ^ 2 * 1 * B₀ T) * partialXX nrjCexField X T -
      1 ^ 2 * 1 * (deriv B₀ T * partialXXT nrjCexField X T +
        B₀ T * partialXXTT nrjCexField X T) = nrjCexForcing X T := fun X T ↦ by
    rw [hTT_z, hXX_c, hXXT_z, hXXTT_z]; dsimp only [E₀, B₀, nrjCexForcing]; simp [deriv_const]; ring
  have hsq_int : Integrable (fun X ↦ (-2 * X * Real.exp (-X ^ 2)) ^ 2) := by
    have heq : (fun X ↦ (-2 * X * Real.exp (-X ^ 2)) ^ 2) =
        fun X ↦ 4 * ((X : ℝ) ^ (2 : ℝ) * Real.exp (-2 * X ^ 2)) := funext fun X ↦ by
      rw [Real.rpow_two, show -2 * X ^ 2 = -X ^ 2 + -X ^ 2 by ring, Real.exp_add]; ring
    exact heq ▸ (integrable_rpow_mul_exp_neg_mul_sq (by norm_num) (by norm_num)).const_mul 4
  have hreg0 : DominatedL2TimeDeriv (fun _ _ ↦ (0 : ℝ)) 0 :=
    dominatedL2TimeDeriv_timeConst continuous_const (by simp) 0
  have hE₀_d : HasDerivAt E₀ 1 0 := by simpa [E₀] using (Real.hasDerivAt_sin 0).const_add 2
  have hint_z : ∀ g : ℝ → ℝ, Integrable (fun X ↦ g X * partialT nrjCexField X 0) :=
    fun _ ↦ by rw [hT_z]; simp only [mul_zero]; exact integrable_zero _ _ _
  have hbal := energy_balance_repaired (ρ := 1) (h := 1) (E₀ := E₀) (B₁ := B₀) (B₂ := B₀)
    (F := nrjCexForcing) (U := nrjCexField) (T := 0)
    hE₀_d.differentiableAt (differentiableAt_const 0) (differentiableAt_const 0)
    (hT_z ▸ hreg0) (hX_c ▸ dominatedL2TimeDeriv_timeConst (by fun_prop) hsq_int 0) (hXT_z ▸ hreg0)
    (fun X ↦ by rw [hXX_c]; exact hd2_X X 0)
    (fun X ↦ by rw [hT_z, hXT_z]; exact hasDerivAt_const X 0)
    (fun X ↦ by rw [hXT_z, hXXT_z]; exact hasDerivAt_const X 0)
    (fun X ↦ by rw [hXT_z, hXXTT_z]; simpa [partialT_apply] using hasDerivAt_const X 0)
    (hint_z _) (hint_z _) (hint_z _) (hint_z _) (fun X ↦ hpde X 0)
  have hpow0 : externalPower nrjCexForcing nrjCexField 0 = 0 := by simp [externalPower_def]
  have hint_pos : 0 < ∫ X, (partialX nrjCexField X 0) ^ 2 := by
    rw [hX_c]; exact integral_pos_of_integrable_nonneg_ne_zero (x := 1) (by fun_prop) hsq_int
      (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 (mul_ne_zero (by norm_num) (Real.exp_ne_zero _)))
  have hder_val : deriv (bulkEnergy 1 1 E₀ B₀ B₀ nrjCexField) 0 =
      (1 / 2) * ∫ X, (partialX nrjCexField X 0) ^ 2 := by
    rw [hbal.deriv, hpow0, hE₀_d.deriv]; simp [B₀]
  have hrhs_val : paperRHS = -(1 / 2) * ∫ X, (partialX nrjCexField X 0) ^ 2 := by
    dsimp only [paperRHS]; rw [hpow0, hE₀_d.deriv]; simp [B₀]
  exact ⟨hpde, by rw [hder_val]; positivity, by rw [hrhs_val]; linarith,
    by rw [hder_val, hrhs_val]; linarith⟩

/-! ### Counterexample 3 & Non-Vacuity Witnesses (Remark 2, Section 4.c.1 & Appendix B) -/

/-- Smooth 1-periodic density $\alpha(y) = 2 + \cos(2\pi y) \ge 1$ for Counterexample 3. -/
noncomputable def perfContactCexAlpha (y : ℝ) : ℝ := 2 + Real.cos (2 * Real.pi * y)
/-- Smooth 1-periodic corrector $p_3(y) = -\cos(2\pi y) / (8\pi^2)$ for Counterexample 3. -/
noncomputable def perfContactCexP3 (y : ℝ) : ℝ := -Real.cos (2 * Real.pi * y) / (8 * Real.pi ^ 2)
/-- Effective rigidity $\beta_0(t) = (2 + \frac{1}{2}\sin t)^{-1}$ for Section 4.c.1. -/
noncomputable def singleModBeta0 (t : ℝ) : ℝ := (2 + 1 / 2 * Real.sin t)⁻¹
/-- Closed-form corrector $P_1(y, t) = (\beta_0(t) - 1)(\mathrm{fract}(y) - 1/2)$. -/
noncomputable def singleModP1 (y t : ℝ) : ℝ := (singleModBeta0 t - 1) * (Int.fract y - 1 / 2)

private theorem periodic_two_pi {g : ℝ → ℝ} (hg : Function.Periodic g (2 * Real.pi)) :
    Function.Periodic (fun y ↦ g (2 * Real.pi * y)) 1 := fun y ↦ by
  dsimp only; rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring, hg _]
private theorem piecewiseC1_of_smooth_periodic {N : ℕ} (P : InterfacePartition N) {f f' : ℝ → ℝ}
    (hper : Function.Periodic f 1) (hd : ∀ y, HasDerivAt f (f' y) y) (hc' : Continuous f') :
    PiecewiseC1 P f ∧ deriv f = f' ∧ ∀ ℓ : Fin N, jump f (P.pos ℓ) = 0 := by
  have hcf := Differentiable.continuous fun y ↦ (hd y).differentiableAt
  have hder : deriv f = f' := funext fun y ↦ (hd y).deriv
  refine ⟨⟨piecewiseCont_of_continuous P hper hcf,
      fun _ y _ ↦ (hd y).differentiableAt.differentiableWithinAt,
      by rw [hder]; exact piecewiseCont_of_continuous P (hder ▸ periodic_deriv hper) hc'⟩, hder,
    fun ℓ ↦ ?_⟩
  rw [jump_def, rightLim_eq_of_tendsto ((hcf.tendsto (P.pos ℓ)).mono_left nhdsWithin_le_nhds),
    leftLim_eq_of_tendsto ((hcf.tendsto (P.pos ℓ)).mono_left nhdsWithin_le_nhds), sub_self]

/-- **Counterexample 3 (Remark 2, `\label{FU0_perf_contact}`, lines 618–620)**:
$\mathfrak{B} = \mathrm{coeffB} = \frac{1}{16\pi^2}$, whereas $\langle (p_3')^2 \rangle =
\frac{1}{32\pi^2}$ and $\langle (\beta p_3')^2 \rangle = \frac{1}{8\pi^2}$. -/
theorem counterexample_remark3_perfect_contact :
    let P := InterfacePartition.single; let β : ℝ → ℝ := fun _ ↦ 2
    let z1 : Fin 1 → ℝ := fun _ ↦ 0; let zt : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
    (∀ y, 1 ≤ perfContactCexAlpha y) ∧
    SolvesCellP1 P β z1 (fun _ ↦ 0) ∧ SolvesCellP2 P β z1 (fun _ ↦ 0) (fun _ ↦ 0) ∧
    SolvesCellP3 P perfContactCexAlpha β z1 z1 perfContactCexP3 ∧
    coeffB P perfContactCexAlpha zt (fun y _ ↦ perfContactCexP3 y) 0 = 1 / (16 * Real.pi ^ 2) ∧
    cellMean (fun y ↦ (deriv perfContactCexP3 y) ^ 2) = 1 / (32 * Real.pi ^ 2) ∧
    cellMean (fun y ↦ (β y * deriv perfContactCexP3 y) ^ 2) = 1 / (8 * Real.pi ^ 2) ∧
    coeffB P perfContactCexAlpha zt (fun y _ ↦ perfContactCexP3 y) 0 ≠
      cellMean (fun y ↦ (deriv perfContactCexP3 y) ^ 2) ∧
    coeffB P perfContactCexAlpha zt (fun y _ ↦ perfContactCexP3 y) 0 ≠
      cellMean (fun y ↦ (β y * deriv perfContactCexP3 y) ^ 2) := by
  intro P β z1 zt; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hp_cos := periodic_two_pi Real.cos_periodic; have hp_sin := periodic_two_pi Real.sin_periodic
  have hfl_d : ∀ y, HasDerivAt (fun z ↦ Real.sin (2 * Real.pi * z) / (2 * Real.pi))
      (Real.cos (2 * Real.pi * y)) y := fun y ↦
    (((Real.hasDerivAt_sin (2 * Real.pi * y)).comp y ((hasDerivAt_id y).const_mul
      (2 * Real.pi))).div_const (2 * Real.pi)).congr_deriv (by simp [hpi])
  have hcos_int : cellMean (fun y ↦ Real.cos (2 * Real.pi * y)) = 0 := by
    rw [cellMean_def, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hfl_d y)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]; simp [Real.sin_two_pi]
  have hα_eq : perfContactCexAlpha = fun y ↦ 2 + Real.cos (2 * Real.pi * y) := rfl
  have hα_pc : PiecewiseCont P perfContactCexAlpha := piecewiseCont_of_continuous P
    (fun y ↦ by simp [perfContactCexAlpha, hp_cos y]) (hα_eq ▸ by fun_prop)
  have hp3_d : ∀ y, HasDerivAt perfContactCexP3 (Real.sin (2 * Real.pi * y) / (4 * Real.pi)) y :=
    fun y ↦ ((((Real.hasDerivAt_cos (2 * Real.pi * y)).comp y ((hasDerivAt_id y).const_mul
      (2 * Real.pi))).neg).div_const (8 * Real.pi ^ 2)).congr_deriv
      (by simp; field_simp [hpi]; ring)
  rcases piecewiseC1_of_smooth_periodic P (fun y ↦ by simp [perfContactCexP3, hp_cos y]) hp3_d
      (by fun_prop) with ⟨hp3_c1, hp3_der, hp3_j⟩
  have hfl_eq : (fun y ↦ β y * (0 + deriv perfContactCexP3 y)) =
      fun y ↦ Real.sin (2 * Real.pi * y) / (2 * Real.pi) :=
    funext fun y ↦ by rw [hp3_der]; dsimp only [β]; field_simp [hpi]; ring
  rcases piecewiseC1_of_smooth_periodic P (fun y ↦ by simp [hp_sin y]) hfl_d
      (by fun_prop) with ⟨hfl_c1, hfl_der, hfl_j⟩
  have hzero_bvp : ∀ s₀ : ℝ, SolvesCellBVP P β (fun _ ↦ s₀) (fun _ ↦ 0) z1 z1 z1 (fun _ ↦ 0) :=
    fun s₀ ↦ by
      have hfl0 : (fun z : ℝ ↦ β z * (s₀ + deriv (fun _ : ℝ ↦ (0 : ℝ)) z)) = fun _ ↦ 2 * s₀ := by
        funext; simp [β]
      exact ⟨piecewiseC1_const P 0, hfl0 ▸ piecewiseC1_const P _, fun _ _ _ ↦ by rw [hfl0]; simp,
        fun _ ↦ by rw [hfl0]; simp [z1], fun _ ↦ by rw [hfl0]; simp [z1], cellMean_const 0⟩
  have hp3_sol : SolvesCellP3 P perfContactCexAlpha β z1 z1 perfContactCexP3 := by
    rw [solvesCellP3_iff]; refine ⟨hp3_c1, hfl_eq ▸ hfl_c1, fun _ y _ ↦ ?_,
      fun ℓ ↦ by rw [hp3_j ℓ]; simp [z1], fun ℓ ↦ by rw [hfl_eq, hfl_j ℓ], ?_⟩
    · rw [hfl_eq, hfl_der, hα_eq, cellMean_add (piecewiseCont_const P 2)
        (piecewiseCont_of_continuous P hp_cos (by fun_prop)), cellMean_const, hcos_int]
      simp only [z1, Finset.sum_const_zero]; ring
    · rw [show perfContactCexP3 = fun y ↦ -(1 / (8 * Real.pi ^ 2)) * Real.cos (2 * Real.pi * y)
        from funext fun _ ↦ by dsimp only [perfContactCexP3]; ring,
        cellMean_const_mul, hcos_int, mul_zero]
  have hdp3_sq : cellMean (fun y ↦ (deriv perfContactCexP3 y) ^ 2) = 1 / (32 * Real.pi ^ 2) := by
    have hd_s2 : ∀ y, HasDerivAt (fun z ↦ z / 2 - Real.sin (4 * Real.pi * z) / (8 * Real.pi))
        (Real.sin (2 * Real.pi * y) ^ 2) y := fun y ↦ (((hasDerivAt_id y).div_const 2).sub
      (((Real.hasDerivAt_sin (4 * Real.pi * y)).comp y ((hasDerivAt_id y).const_mul
        (4 * Real.pi))).div_const (8 * Real.pi))).congr_deriv (by
      rw [show 4 * Real.pi * y = 2 * (2 * Real.pi * y) by ring, Real.cos_two_mul, Real.cos_sq']
      simp; field_simp [hpi]; ring)
    rw [show (fun y ↦ (deriv perfContactCexP3 y) ^ 2) =
        fun y ↦ (1 / (16 * Real.pi ^ 2)) * Real.sin (2 * Real.pi * y) ^ 2 from funext fun y ↦ by
      rw [hp3_der]; field_simp [hpi]; ring, cellMean_const_mul, cellMean_def,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd_s2 y)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      show 4 * Real.pi * 1 = 2 * Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_two_pi, mul_zero, Real.sin_zero]; ring
  have hβdp3_sq : cellMean (fun y ↦ (β y * deriv perfContactCexP3 y) ^ 2) =
      1 / (8 * Real.pi ^ 2) := by rw [show (fun y ↦ (β y * deriv perfContactCexP3 y) ^ 2) =
    fun y ↦ 4 * (deriv perfContactCexP3 y) ^ 2 from funext fun _ ↦ by dsimp only [β]; ring,
    cellMean_const_mul, hdp3_sq]; ring
  have hcoeffB : coeffB P perfContactCexAlpha zt (fun y _ ↦ perfContactCexP3 y) 0 =
      1 / (16 * Real.pi ^ 2) := by
    rw [coeffB_def]; simp only [zt, zero_mul, Finset.sum_const_zero, sub_zero]
    rw [perfect_contact_coeffB_eq hp3_sol hα_pc, show (fun y ↦ β y * (deriv perfContactCexP3 y) ^ 2)
      = fun y ↦ 2 * (deriv perfContactCexP3 y) ^ 2 from funext fun _ ↦ rfl,
      cellMean_const_mul, hdp3_sq]; ring
  have hp : 0 < Real.pi⁻¹ ^ 2 := by positivity
  refine ⟨fun y ↦ by dsimp [perfContactCexAlpha]; linarith [Real.neg_one_le_cos (2 * Real.pi * y)],
    (solvesCellP1_iff _ _ _ _).mpr (hzero_bvp 1), (solvesCellP2_iff _ _ _ _ _).mpr (hzero_bvp 0),
    hp3_sol, hcoeffB, hdp3_sq, hβdp3_sq,
    by rw [hcoeffB, hdp3_sq]; exact ne_of_gt (by ring_nf; linarith),
    by rw [hcoeffB, hβdp3_sq]; exact ne_of_lt (by ring_nf; linarith)⟩

/-- **Section 4.c.1 & 4.c.2 Non-Vacuity Witness (line 713)**: `singleModP1` solves $(\mathscr{P}_1)$
with $\mathfrak{b}_2(t) = (1 - \beta_0(t))^2 / 12 > 0$ and $\mathfrak{b}_1(\pi/2) = -1/250 < 0$. -/
theorem nonvacuity_single_modulated_interface (t : ℝ) :
    0 < 1 + 1 / 2 * Real.sin t ∧ SolvesCellP1 InterfacePartition.single (fun _ ↦ 1)
      (fun _ ↦ 1 + 1 / 2 * Real.sin t) (fun y ↦ singleModP1 y t) ∧
    limitParamB2 singleModP1 t = (1 - singleModBeta0 t) ^ 2 / 12 ∧ 0 < limitParamB2 singleModP1 t ∧
    limitParamB1 singleModP1 (Real.pi / 2) = -1 / 250 ∧
    limitParamB1 singleModP1 (Real.pi / 2) < 0 := by
  have hc_pos : 0 < 1 + 1 / 2 * Real.sin t := by linarith [Real.neg_one_le_sin t]
  have hden_pos : ∀ τ, 0 < 2 + 1 / 2 * Real.sin τ := fun τ ↦ by linarith [Real.neg_one_le_sin τ]
  set saw : ℝ → ℝ := fun y ↦ Int.fract y - 1 / 2
  have hsaw_two : saw = twoIfaceAffine 1 0 :=
    funext fun y ↦ by simp only [saw, twoIfaceAffine, twoIfaceQuad]; split_ifs <;> ring
  rcases twoIfaceAffine_props 1 0 with ⟨_, _, hsaw_j2, _, _, hsaw_mean2⟩
  have hsaw_sq : cellMean (fun y ↦ saw y ^ 2) = 1 / 12 := by
    rw [show (fun y ↦ saw y ^ 2) = twoIfaceQuad 1 (-1) (1 / 4) 0 from funext fun y ↦ by
      simp only [saw, twoIfaceQuad, ite_self, add_zero]; ring,
      (twoIfaceQuad_props 1 (-1) (1 / 4) 0).2.2.2.2.2.2]; norm_num
  rcases tendsto_nhdsWithin_congr_Ioo (f := saw) (g := fun z ↦ z - 1 / 2) (-1 / 2) (1 / 2)
      zero_lt_one (by fun_prop) (by ring) (by ring) (fun y hy ↦ by
        dsimp only [saw]; rw [Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩]) with ⟨ht0, ht1⟩
  have hsaw_pc : PiecewiseCont InterfacePartition.single saw := ⟨fun y ↦ by simp [saw], fun ℓ ↦ by
      rw [Subsingleton.elim ℓ 0, InterfacePartition.single_subinterval_zero]
      exact (continuousOn_id.sub continuousOn_const).congr fun y hy ↦ by
        dsimp [saw]; rw [Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩],
    fun ℓ ↦ by rw [Subsingleton.elim ℓ 0]; simpa using ⟨-1 / 2, ht0⟩,
    fun ℓ ↦ by rw [Subsingleton.elim ℓ 0]; simpa using ⟨1 / 2, ht1⟩⟩
  have hsaw_hd : ∀ ℓ : Fin 1, ∀ y ∈ InterfacePartition.single.subinterval ℓ, HasDerivAt saw 1 y :=
    fun ℓ y hy ↦ (((hasDerivAt_id y).sub_const (1 / 2)).congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds
        (by rwa [Subsingleton.elim ℓ 0, InterfacePartition.single_subinterval_zero] at hy))
        fun z hz ↦ by dsimp only [saw]; rw [Int.fract_eq_self.mpr ⟨hz.1.le, hz.2⟩]; rfl)
  have hsaw_c1 : PiecewiseC1 InterfacePartition.single saw :=
    ⟨hsaw_pc, fun ℓ y hy ↦ (hsaw_hd ℓ y hy).differentiableAt.differentiableWithinAt,
      (piecewiseCont_const _ 1).congr_subintervals (periodic_deriv hsaw_pc.periodic)
        fun ℓ y hy ↦ (hsaw_hd ℓ y hy).deriv⟩
  have hp1 : SolvesCellP1 InterfacePartition.single (fun _ ↦ 1)
      (fun _ ↦ 1 + 1 / 2 * Real.sin t) (fun y ↦ singleModP1 y t) := by
    rw [solvesCellP1_iff, show (fun y ↦ singleModP1 y t) = fun y ↦ (singleModBeta0 t - 1) * saw y
      from rfl]; have hp_c1 := hsaw_c1.const_mul (singleModBeta0 t - 1)
    rcases flux_const_c1 (C := singleModBeta0 t)
        (f := fun z ↦ (1 : ℝ) * (1 + deriv (fun w ↦ (singleModBeta0 t - 1) * saw w) z))
        (fun z ↦ by dsimp only; rw [periodic_deriv hp_c1.toPiecewiseCont.periodic z])
        (fun ℓ y hy ↦ by
          rw [deriv_const_mul _ (hsaw_hd ℓ y hy).differentiableAt, (hsaw_hd ℓ y hy).deriv]; ring)
      with ⟨hfl_c1, hfl_d, hfl_jm⟩
    refine ⟨hp_c1, hfl_c1, fun ℓ y hy ↦ by rw [hfl_d ℓ y hy, add_zero], fun ℓ ↦ ?_,
      fun ℓ ↦ (hfl_jm ℓ).1, by rw [cellMean_const_mul, hsaw_two, hsaw_mean2, mul_zero]⟩
    rw [(hfl_jm ℓ).2, zero_add, Subsingleton.elim ℓ 0, jump_const_mul_pos _ hsaw_pc 0,
      InterfacePartition.single_pos_zero, hsaw_two, hsaw_j2]
    linarith [show (2 + 1 / 2 * Real.sin t) * singleModBeta0 t = 1 from
      mul_inv_cancel₀ (ne_of_gt (hden_pos t))]
  have hb2 : limitParamB2 singleModP1 t = (1 - singleModBeta0 t) ^ 2 / 12 := by
    rw [limitParamB2_def, show (fun y ↦ (singleModP1 y t) ^ 2) =
      fun y ↦ (1 - singleModBeta0 t) ^ 2 * saw y ^ 2 from funext fun _ ↦ by
        dsimp only [singleModP1, saw]; ring, cellMean_const_mul, hsaw_sq]; ring
  have hb2_pos : 0 < limitParamB2 singleModP1 t := by
    rw [hb2]; exact div_pos (sq_pos_of_pos (sub_pos.mpr (by
      rw [singleModBeta0, inv_lt_one_iff₀]; right; linarith [Real.neg_one_le_sin t]))) (by norm_num)
  rcases inv_add_sin_derivs 2 (1 / 2) (Real.pi / 2) (f := singleModBeta0) rfl hden_pos with
    ⟨hd_β, hd_diff, hd2_raw⟩
  have hdtt_pi2 : ∀ y, partialTT singleModP1 y (Real.pi / 2) = 2 / 25 * saw y := fun y ↦ by
    have hpt : ∀ τ, partialT singleModP1 y τ = deriv singleModBeta0 τ * saw y := fun τ ↦ by
      rw [partialT_apply, show (fun s ↦ singleModP1 y s) = fun s ↦ saw y * singleModBeta0 s - saw y
        from funext fun _ ↦ by dsimp only [singleModP1, saw]; ring,
        (((hd_β τ).const_mul (saw y)).sub_const (saw y)).deriv, (hd_β τ).deriv]; ring
    rw [partialTT_apply, partialT_apply, funext hpt, (hd_diff.hasDerivAt.mul_const (saw y)).deriv,
      hd2_raw, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hb1 : limitParamB1 singleModP1 (Real.pi / 2) = -1 / 250 := by
    rw [limitParamB1_def, show (fun y ↦ singleModP1 y (Real.pi / 2) *
        partialTT singleModP1 y (Real.pi / 2)) = fun y ↦ (-6 / 125) * saw y ^ 2 from
      funext fun y ↦ by rw [hdtt_pi2 y]; dsimp [singleModP1, singleModBeta0, saw]
                        rw [Real.sin_pi_div_two]; norm_num; ring,
      cellMean_const_mul, hsaw_sq]; norm_num
  exact ⟨hc_pos, hp1, hb2, hb2_pos, hb1, by rw [hb1]; norm_num⟩

/-- **Appendix B PWE Spectral Non-Vacuity Witness**: Instantiates `pwe_generalized_eigenbasis` on
smooth 1-periodic moduli $E_0(T) = 2 + \sin(2\pi T) > 0$, $\rho_0(T) = 2 + \cos(2\pi T) > 0$. -/
theorem nonvacuity_pwe_time_modulated (Nf : ℕ) (ω : ℝ) :
    let E₀ : ℝ → ℝ := fun T ↦ 2 + Real.sin (2 * Real.pi * T)
    let ρ₀ : ℝ → ℝ := fun T ↦ 2 + Real.cos (2 * Real.pi * T)
    Function.Periodic E₀ 1 ∧ Function.Periodic ρ₀ 1 ∧
    ∃ (V : Matrix (Fin (2 * Nf + 1)) (Fin (2 * Nf + 1)) ℂ) (lam : Fin (2 * Nf + 1) → ℝ),
      IsUnit V ∧ (∀ j, 0 ≤ lam j) ∧ Vᴴ * pweMatrixQ Nf 1 E₀ * V = 1 ∧
      pweMatrixP Nf 1 ω ρ₀ * V =
        pweMatrixQ Nf 1 E₀ * V * Matrix.diagonal (fun j ↦ (lam j : ℂ)) := by
  intro E₀ ρ₀
  rcases pwe_generalized_eigenbasis (Nf := Nf) (ω := ω) zero_lt_one
      (show Continuous E₀ by dsimp only [E₀]; fun_prop).continuousOn
      (fun T _ ↦ by dsimp only [E₀]; linarith [Real.neg_one_le_sin (2 * Real.pi * T)])
      (show Continuous ρ₀ by dsimp only [ρ₀]; fun_prop).continuousOn
      (fun T _ ↦ by dsimp only [ρ₀]; linarith [Real.neg_one_le_cos (2 * Real.pi * T)]) with
    ⟨V, lam, hVu, hlam, hVQ, hPV, _⟩
  exact ⟨fun T ↦ by simp [E₀, periodic_two_pi Real.sin_periodic T],
    fun T ↦ by simp [ρ₀, periodic_two_pi Real.cos_periodic T], V, lam, hVu, hlam, hVQ, hPV⟩

end
end Papers.arxiv_2603_27641
