module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144,
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.NhdsWithin
import TauCeti.Data.Matrix.Scaling.Basic

/-!
# Semi-Dual Representation and Smoothness of Entropic Optimal Transport

Proves existence, strict positivity, and uniqueness of the entropic optimal coupling
$\Pi_\gamma^{q, p}$, the semi-dual representation `lem:semidual`
$$T_\gamma(q, p) = \sup_{u \in \mathbb{R}^m} \{u^{\mathsf T} q - A_{\gamma, p}(u)\}
  + \gamma \sum_i p_i \log p_i - \gamma,$$
first and second derivatives of $A_{\gamma, p}(u)$, uniqueness of maximizing potentials modulo
$\mathrm{span}\{\mathbf{1}\}$, and differentiability of $q \mapsto T_\gamma(q, p)$ on
$\Delta_m^\circ$ for `arXiv:2610.30144`.

## Main declarations

* `Papers.arxiv_2610_30144.optimalPlan`: optimal transport plan
  $\Pi_\gamma^{q, p} \in \Gamma(q, p)$.
* `Papers.arxiv_2610_30144.semiDualPotential`: semi-dual potential $u_q$ with
  $\Pi_{\gamma, ji}^{q, p} = p_i s_{ji}(u_q)$ and $\nabla A_{\gamma, p}(u_q) = q$.
* `Papers.arxiv_2610_30144.eotValue_eq_sSup_semidual`: semi-dual supremum (`lem:semidual`).
* `Papers.arxiv_2610_30144.hasFDerivAt_logPartitionA`: gradient of $A_{\gamma, p}$.
* `Papers.arxiv_2610_30144.hessianLogPartitionA_quadraticForm`: variance formula for
  $z^{\mathsf T} \nabla^2 A_{\gamma, p}(u) z$ and characterization of its nullspace
  $\mathrm{span}\{\mathbf{1}\}$.
* `Papers.arxiv_2610_30144.hasFDerivWithinAt_eotValue`: relative gradient of
  $q \mapsto T_\gamma(q, p)$ on $\Delta_m^\circ$.

## Source correspondence

* `appendix.tex`.

## Formalization Notes

None.
-/

public section

open Finset Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_30144

section OptimalPlan

variable {m : ℕ}

/-- The transport polytope $\Gamma(q, p)$ is nonempty for any $q, p \in \Delta_m$. -/
theorem transportPolytope_nonempty {q p : Fin m → ℝ} (hq : q ∈ simplex m) (hp : p ∈ simplex m) :
    (Matrix.transportPolytope q p).Nonempty := by
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  refine ⟨fun j i ↦ q j * (p i * (∑ k, q k)⁻¹), Matrix.mem_transportPolytope.2 ⟨fun j i ↦ ?_,
    Matrix.hasMarginals_mul_mul_inv (by rw [hq1, hp1]) (by rw [hq1]; exact one_ne_zero)⟩⟩
  have hqj := hq0 j
  have hpi := hp0 i
  rw [hq1]
  positivity

/-- An optimal coupling minimizing `eotObjective C γ` over $\Gamma(q, p)$ exists for any
$q, p \in \Delta_m$. -/
theorem exists_isMinOn_eotObjective {q p : Fin m → ℝ} (hq : q ∈ simplex m) (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    ∃ P ∈ Matrix.transportPolytope q p,
      IsMinOn (eotObjective C γ) (Matrix.transportPolytope q p) P := by
  obtain ⟨P, hP, hmin⟩ :=
    Matrix.exists_isMinOn_entropicTransportObjective C γ (transportPolytope_nonempty hq hp)
  refine ⟨P, hP, isMinOn_iff.2 fun Q hQ ↦ ?_⟩
  rw [eotObjective_eq_entropicTransportObjective_add hq C γ hP,
    eotObjective_eq_entropicTransportObjective_add hq C γ hQ]
  linarith [isMinOn_iff.1 hmin Q hQ]

/-- Chosen optimal entropic transport plan $\Pi_\gamma^{q, p} \in \Gamma(q, p)$. -/
noncomputable def optimalPlan (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  by classical
  exact if h : q ∈ simplex m ∧ p ∈ simplex m then
    (exists_isMinOn_eotObjective h.1 h.2 C γ).choose
  else 0

theorem optimalPlan_mem_transportPolytope {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m) (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    optimalPlan C γ q p ∈ Matrix.transportPolytope q p := by
  classical
  unfold optimalPlan
  split_ifs with h
  · exact (exists_isMinOn_eotObjective h.1 h.2 C γ).choose_spec.1
  · exact absurd (And.intro hq hp) h

theorem optimalPlan_isMinOn {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m) (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    IsMinOn (eotObjective C γ) (Matrix.transportPolytope q p) (optimalPlan C γ q p) := by
  classical
  unfold optimalPlan
  split_ifs with h
  · exact (exists_isMinOn_eotObjective h.1 h.2 C γ).choose_spec.2
  · exact absurd (And.intro hq hp) h

theorem optimalPlan_isMinOn_entropicTransportObjective {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m) (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    IsMinOn (C.entropicTransportObjective γ q p) (Matrix.transportPolytope q p)
      (optimalPlan C γ q p) := by
  have hP := optimalPlan_mem_transportPolytope hq hp C γ
  have hmin := optimalPlan_isMinOn hq hp C γ
  refine isMinOn_iff.2 fun Q hQ ↦ ?_
  have hle := isMinOn_iff.1 hmin Q hQ
  rw [eotObjective_eq_entropicTransportObjective_add hq C γ hP,
    eotObjective_eq_entropicTransportObjective_add hq C γ hQ] at hle
  linarith

/-- The entropic OT value $T_\gamma(q, p)$ equals the objective at `optimalPlan C γ q p`. -/
theorem eotValue_eq_eotObjective_optimalPlan {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ simplex m) (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    eotValue C γ q p = eotObjective C γ (optimalPlan C γ q p) := by
  have hP := optimalPlan_mem_transportPolytope hq hp C γ
  rw [eotValue_eq_entropicTransportValue_add hq hp C γ,
    Matrix.entropicTransportValue_eq_of_isMinOn hP
      (optimalPlan_isMinOn_entropicTransportObjective hq hp C γ),
    eotObjective_eq_entropicTransportObjective_add hq C γ hP]

/-- Every entry of `optimalPlan C γ q p` is strictly positive for $\gamma > 0$ and
$q, p \in \Delta_m^\circ$. -/
theorem optimalPlan_pos {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) (j i : Fin m) :
    0 < optimalPlan C γ q p j i :=
  Matrix.pos_of_isMinOn_entropicTransportObjective hγ
    (mem_interiorSimplex_iff.1 hq).1 (mem_interiorSimplex_iff.1 hp).1
    (optimalPlan_mem_transportPolytope (interiorSimplex_subset_simplex m hq)
      (interiorSimplex_subset_simplex m hp) C γ)
    (optimalPlan_isMinOn_entropicTransportObjective (interiorSimplex_subset_simplex m hq)
      (interiorSimplex_subset_simplex m hp) C γ) j i

/-- Uniqueness of the optimal coupling for $\gamma > 0$ and $q, p \in \Delta_m^\circ$. -/
theorem eq_optimalPlan_of_isMinOn {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {P : Matrix (Fin m) (Fin m) ℝ} (hP : P ∈ Matrix.transportPolytope q p)
    (hmin : IsMinOn (eotObjective C γ) (Matrix.transportPolytope q p) P) :
    P = optimalPlan C γ q p := by
  have hq' := interiorSimplex_subset_simplex m hq
  have hp' := interiorSimplex_subset_simplex m hp
  have hmin' : IsMinOn (C.entropicTransportObjective γ q p) (Matrix.transportPolytope q p) P := by
    refine isMinOn_iff.2 fun Q hQ ↦ ?_
    have hle := isMinOn_iff.1 hmin Q hQ
    rw [eotObjective_eq_entropicTransportObjective_add hq' C γ hP,
      eotObjective_eq_entropicTransportObjective_add hq' C γ hQ] at hle
    linarith
  exact Matrix.eq_of_isMinOn_entropicTransportObjective hγ
    (mem_interiorSimplex_iff.1 hq).1 (mem_interiorSimplex_iff.1 hp).1 hP hmin'
    (optimalPlan_mem_transportPolytope hq' hp' C γ)
    (optimalPlan_isMinOn_entropicTransportObjective hq' hp' C γ)

/-- Symmetry of the self-plan $\Pi_\gamma^{p, p}$ when $C = C^{\mathsf T}$. -/
theorem optimalPlan_self_transpose {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    {C : Matrix (Fin m) (Fin m) ℝ} (hC : Cᵀ = C) {γ : ℝ} (hγ : 0 < γ) :
    (optimalPlan C γ p p)ᵀ = optimalPlan C γ p p := by
  have hp' := interiorSimplex_subset_simplex m hp
  have hP := optimalPlan_mem_transportPolytope hp' hp' C γ
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
  obtain ⟨hPr, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  have hPt : (optimalPlan C γ p p)ᵀ ∈ Matrix.transportPolytope p p :=
    Matrix.mem_transportPolytope.2 ⟨fun j i ↦ hP0 i j,
      (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ hPc j, fun i ↦ hPr i⟩⟩
  have hobj :
      eotObjective C γ (optimalPlan C γ p p)ᵀ = eotObjective C γ (optimalPlan C γ p p) := by
    simp only [eotObjective_def, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hCji : C i j = C j i := by
      simpa using congrFun (congrFun hC j) i
    rw [hCji]
  refine eq_optimalPlan_of_isMinOn hp hp C hγ hPt (isMinOn_iff.2 fun Q hQ ↦ ?_)
  rw [hobj]
  exact isMinOn_iff.1 (optimalPlan_isMinOn hp' hp' C γ) Q hQ

end OptimalPlan

section SemiDual

variable {m : ℕ}

private lemma mul_log_sub_mul_log_ge_aux {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    x * (Real.log r + 1) - r ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hr hxpos)
    rw [Real.log_div hr.ne' hxpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hxpos.le
    have hdiv : x * (r / x - 1) = r - x := by field_simp [hxpos.ne']
    linarith

/-- Existence of a semi-dual potential $u_q \in \mathbb{R}^m$ representing $\Pi_\gamma^{q, p}$
via conditional softmax and attaining the semi-dual supremum (`lem:semidual`). -/
theorem exists_semiDualPotential {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ u : Fin m → ℝ,
      (∀ j i, optimalPlan C γ q p j i = p i * condSoftmax C γ u j i) ∧
      gradLogPartitionA C γ p u = q ∧
      eotValue C γ q p =
        vecDot u q - logPartitionA C γ p u + γ * ∑ i, p i * Real.log (p i) - γ := by
  obtain ⟨hq0, _⟩ := mem_interiorSimplex_iff.1 hq
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  have hq' := interiorSimplex_subset_simplex m hq
  have hp' := interiorSimplex_subset_simplex m hp
  have hP := optimalPlan_mem_transportPolytope hq' hp' C γ
  have hmin := optimalPlan_isMinOn_entropicTransportObjective hq' hp' C γ
  obtain ⟨f, g, hfg⟩ := (Matrix.isMinOn_entropicTransportObjective_iff hγ hq0 hp0 hP).1 hmin
  let u : Fin m → ℝ := fun j ↦ f j + γ * Real.log (q j)
  have hcol_norm (i : Fin m) :
      Real.exp (g i / γ) * ∑ j, Real.exp ((u j - C j i) / γ) = 1 := by
    have hcol_sum : ∑ j, optimalPlan C γ q p j i = p i :=
      ((Matrix.hasMarginals_def _ _ _).1 (Matrix.mem_transportPolytope.1 hP).2).2 i
    have hterm (j : Fin m) :
        optimalPlan C γ q p j i =
          p i * Real.exp (g i / γ) * Real.exp ((u j - C j i) / γ) := by
      rw [hfg j i]
      have hexp : (f j + g i - C j i) / γ =
          (u j - C j i) / γ - Real.log (q j) + g i / γ := by
        simp only [u]
        field_simp [hγ.ne']
        ring
      rw [hexp, Real.exp_add, Real.exp_sub, Real.exp_log (hq0 j)]
      field_simp [(hq0 j).ne']
    simp_rw [hterm, ← Finset.mul_sum] at hcol_sum
    have h1 : p i * (Real.exp (g i / γ) * ∑ j, Real.exp ((u j - C j i) / γ)) = p i := by
      linarith
    exact (mul_eq_left₀ (hp0 i).ne').1 h1
  have hplan (j i : Fin m) : optimalPlan C γ q p j i = p i * condSoftmax C γ u j i := by
    rw [hfg j i, condSoftmax_def]
    have hden : ∑ k, Real.exp ((u k - C k i) / γ) = (Real.exp (g i / γ))⁻¹ :=
      eq_inv_of_mul_eq_one_right (hcol_norm i)
    rw [hden, div_inv_eq_mul]
    have hexp : (f j + g i - C j i) / γ =
        (u j - C j i) / γ - Real.log (q j) + g i / γ := by
      simp only [u]
      field_simp [hγ.ne']
      ring
    rw [hexp, Real.exp_add, Real.exp_sub, Real.exp_log (hq0 j)]
    field_simp [(hq0 j).ne']
  have hgrad : gradLogPartitionA C γ p u = q := by
    ext j
    simp only [gradLogPartitionA_def, ← hplan j]
    exact ((Matrix.hasMarginals_def _ _ _).1 (Matrix.mem_transportPolytope.1 hP).2).1 j
  have hval : eotValue C γ q p =
      vecDot u q - logPartitionA C γ p u + γ * ∑ i, p i * Real.log (p i) - γ := by
    rw [eotValue_eq_entropicTransportValue_add hq' hp' C γ,
      Matrix.entropicTransportValue_eq_of_eq_mul_exp hγ hP hfg]
    have hlog_sum : ∑ i, p i * Real.log (∑ j, Real.exp ((u j - C j i) / γ)) =
        -(∑ i, p i * (g i / γ)) := by
      have hterm (i : Fin m) :
          Real.log (∑ j, Real.exp ((u j - C j i) / γ)) = -(g i / γ) := by
        have hden : ∑ j, Real.exp ((u j - C j i) / γ) = Real.exp (-(g i / γ)) := by
          rw [Real.exp_neg]
          exact eq_inv_of_mul_eq_one_right (hcol_norm i)
        rw [hden, Real.log_exp]
      simp_rw [hterm, mul_neg, Finset.sum_neg_distrib]
    simp only [vecDot_def, logPartitionA_def, hlog_sum, u]
    have hq_expand : ∑ j, (f j + γ * Real.log (q j)) * q j =
        ∑ j, q j * f j + γ * ∑ j, q j * Real.log (q j) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hp_expand : ∑ i, p i * g i = γ * ∑ i, p i * (g i / γ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hγ.ne']
    rw [hq_expand, hp_expand]
    ring
  exact ⟨u, hplan, hgrad, hval⟩

/-- Chosen semi-dual potential $u_q \in \mathbb{R}^m$ for $q, p \in \Delta_m^\circ$. -/
noncomputable def semiDualPotential (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (q p : Fin m → ℝ) : Fin m → ℝ :=
  by classical
  exact if h : q ∈ interiorSimplex m ∧ p ∈ interiorSimplex m ∧ 0 < γ then
    (exists_semiDualPotential h.1 h.2.1 C h.2.2).choose
  else 0

theorem optimalPlan_eq_mul_condSoftmax {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) (j i : Fin m) :
    optimalPlan C γ q p j i = p i * condSoftmax C γ (semiDualPotential C γ q p) j i := by
  classical
  unfold semiDualPotential
  split_ifs with h
  · exact (exists_semiDualPotential h.1 h.2.1 C h.2.2).choose_spec.1 j i
  · exact absurd (And.intro hq (And.intro hp hγ)) h

theorem gradLogPartitionA_semiDualPotential {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    gradLogPartitionA C γ p (semiDualPotential C γ q p) = q := by
  classical
  unfold semiDualPotential
  split_ifs with h
  · exact (exists_semiDualPotential h.1 h.2.1 C h.2.2).choose_spec.2.1
  · exact absurd (And.intro hq (And.intro hp hγ)) h

theorem eotValue_eq_semiDualPotential {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    eotValue C γ q p =
      vecDot (semiDualPotential C γ q p) q -
        logPartitionA C γ p (semiDualPotential C γ q p) +
        γ * ∑ i, p i * Real.log (p i) - γ := by
  classical
  unfold semiDualPotential
  split_ifs with h
  · exact (exists_semiDualPotential h.1 h.2.1 C h.2.2).choose_spec.2.2
  · exact absurd (And.intro hq (And.intro hp hγ)) h

/-- Weak semi-dual inequality: for every $w \in \mathbb{R}^m$ and $q \in \Delta_m$,
$w^{\mathsf T} q - A_{\gamma, p}(w) + \gamma \sum_i p_i \log p_i - \gamma \le T_\gamma(q, p)$. -/
theorem semiDualObj_le_eotValue {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) (w : Fin m → ℝ) :
    vecDot w q - logPartitionA C γ p w + γ * ∑ i, p i * Real.log (p i) - γ ≤
      eotValue C γ q p := by
  obtain ⟨_, hq1⟩ := mem_simplex_iff.1 hq
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hp' := interiorSimplex_subset_simplex m hp
  have hP := optimalPlan_mem_transportPolytope hq hp' C γ
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
  obtain ⟨hPr, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  rw [eotValue_eq_eotObjective_optimalPlan hq hp' C γ, eotObjective_def, vecDot_def,
    logPartitionA_def]
  set P := optimalPlan C γ q p
  have hwq : ∑ j, w j * q j = ∑ j, ∑ i, P j i * w j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hPr j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hlogA : γ * ∑ i, p i * Real.log (∑ j, Real.exp ((w j - C j i) / γ)) =
      ∑ j, ∑ i, P j i * (γ * Real.log (∑ k, Real.exp ((w k - C k i) / γ))) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hPc i, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hplogp : γ * ∑ i, p i * Real.log (p i) =
      ∑ j, ∑ i, P j i * (γ * Real.log (p i)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hPc i, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hwq, hlogA, hplogp]
  have hcell (j i : Fin m) :
      P j i * w j - P j i * (γ * Real.log (∑ k, Real.exp ((w k - C k i) / γ))) +
        P j i * (γ * Real.log (p i)) + γ * (P j i - p i * condSoftmax C γ w j i) ≤
        C j i * P j i + γ * (P j i * Real.log (P j i)) := by
    set R := p i * condSoftmax C γ w j i
    have hR : 0 < R := mul_pos (hp0 i) (condSoftmax_pos C γ w j i)
    have hlogR : γ * Real.log R =
        γ * Real.log (p i) + (w j - C j i) -
          γ * Real.log (∑ k, Real.exp ((w k - C k i) / γ)) := by
      have hden : 0 < ∑ k, Real.exp ((w k - C k i) / γ) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
      have hR_eq : R = p i * (Real.exp ((w j - C j i) / γ) /
          ∑ k, Real.exp ((w k - C k i) / γ)) := by
        simp [R, condSoftmax_def]
      rw [hR_eq, Real.log_mul (hp0 i).ne' (div_pos (Real.exp_pos _) hden).ne',
        Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]
      field_simp [hγ.ne']
      ring
    have hsupp := mul_log_sub_mul_log_ge_aux hR (hP0 j i)
    have hmul := mul_le_mul_of_nonneg_left hsupp hγ.le
    have hlin : P j i * (γ * Real.log R) =
        P j i * (γ * Real.log (p i)) + P j i * w j - C j i * P j i -
          P j i * (γ * Real.log (∑ k, Real.exp ((w k - C k i) / γ))) := by
      rw [hlogR]; ring
    linarith
  have hm_pos : Nonempty (Fin m) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hq1
  have : NeZero m := ⟨(Fin.pos (Classical.arbitrary (Fin m))).ne'⟩
  have hsumR : ∑ j, ∑ i, p i * condSoftmax C γ w j i = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_condSoftmax, mul_one]
    exact hp1
  have hsumP : ∑ j, ∑ i, P j i = 1 := by
    rw [hPm.sum_sum_eq, hq1]
  have htot := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell j i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsumP, hsumR] at htot
  have hobj : ∑ j, ∑ i, (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) =
      (∑ j, ∑ i, C j i * P j i) + γ * (∑ j, ∑ i, P j i * Real.log (P j i)) - γ := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumP]
    ring
  rw [hobj]
  linarith

/-- Semi-dual supremum representation (`lem:semidual`). -/
theorem eotValue_eq_sSup_semidual {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    eotValue C γ q p =
      sSup (Set.range fun w : Fin m → ℝ ↦ vecDot w q - logPartitionA C γ p w) +
        γ * ∑ i, p i * Real.log (p i) - γ := by
  have hq' := interiorSimplex_subset_simplex m hq
  set c : ℝ := γ * ∑ i, p i * Real.log (p i) - γ
  set u := semiDualPotential C γ q p
  have hb : BddAbove (Set.range fun w : Fin m → ℝ ↦ vecDot w q - logPartitionA C γ p w) := by
    refine ⟨eotValue C γ q p - c, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hle := semiDualObj_le_eotValue hq' hp C hγ w
    linarith
  have hsup_ge : vecDot u q - logPartitionA C γ p u ≤
      sSup (Set.range fun w : Fin m → ℝ ↦ vecDot w q - logPartitionA C γ p w) :=
    le_csSup hb ⟨u, rfl⟩
  have hsup_le : sSup (Set.range fun w : Fin m → ℝ ↦ vecDot w q - logPartitionA C γ p w) ≤
      eotValue C γ q p - c := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w, rfl⟩
    have hle := semiDualObj_le_eotValue hq' hp C hγ w
    linarith
  have heq := eotValue_eq_semiDualPotential hq hp C hγ
  linarith

/-- Uniqueness of maximizing semi-dual potentials modulo $\mathrm{span}\{\mathbf{1}\}$
(`lem:semidual`, `appendix.tex:23`). -/
theorem semiDualPotential_unique_mod_ones {q p : Fin m → ℝ}
    (hq : q ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {w : Fin m → ℝ}
    (hw : eotValue C γ q p =
      vecDot w q - logPartitionA C γ p w + γ * ∑ i, p i * Real.log (p i) - γ) :
    ∃ c : ℝ, ∀ j, w j - semiDualPotential C γ q p j = c := by
  obtain ⟨hq0, hq1⟩ := mem_interiorSimplex_iff.1 hq
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hq' := interiorSimplex_subset_simplex m hq
  have hp' := interiorSimplex_subset_simplex m hp
  have hm_pos : Nonempty (Fin m) := ⟨⟨0, by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    subst hm0
    simp at hq1⟩⟩
  have : NeZero m := ⟨(Fin.pos (Classical.arbitrary (Fin m))).ne'⟩
  obtain ⟨i₀⟩ := hm_pos
  have hP := optimalPlan_mem_transportPolytope hq' hp' C γ
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
  obtain ⟨hPr, hPc⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  set P := optimalPlan C γ q p
  have hP_pos : ∀ j i, 0 < P j i := optimalPlan_pos hq hp C hγ
  -- Tightness of the Fenchel-Young inequality forces $P_{ji} = p_i s_{ji}(w)$
  have hcell_tight (j i : Fin m) :
      P j i * (Real.log (p i * condSoftmax C γ w j i) + 1) - p i * condSoftmax C γ w j i =
        P j i * Real.log (P j i) := by
    have hle_all (j' i' : Fin m) :
        P j' i' * (Real.log (p i' * condSoftmax C γ w j' i') + 1) - p i' * condSoftmax C γ w j' i' ≤
          P j' i' * Real.log (P j' i') :=
      mul_log_sub_mul_log_ge_aux (mul_pos (hp0 i') (condSoftmax_pos C γ w j' i')) (hP0 j' i')
    have hsum_eq :
        (∑ j', ∑ i', (P j' i' * (Real.log (p i' * condSoftmax C γ w j' i') + 1) -
          p i' * condSoftmax C γ w j' i')) =
        ∑ j', ∑ i', P j' i' * Real.log (P j' i') := by
      have hsumP : ∑ j', ∑ i', P j' i' = 1 := by rw [hPm.sum_sum_eq, hq1]
      have hsumR : ∑ j', ∑ i', p i' * condSoftmax C γ w j' i' = 1 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, sum_condSoftmax, mul_one]
        exact hp1
      have hlogR_sum :
          (∑ j', ∑ i', P j' i' * Real.log (p i' * condSoftmax C γ w j' i')) =
            ∑ i', p i' * Real.log (p i') + γ⁻¹ * vecDot w q -
              γ⁻¹ * logPartitionA C γ p w - γ⁻¹ * ∑ j', ∑ i', C j' i' * P j' i' := by
        have hterm (j' i' : Fin m) :
            P j' i' * Real.log (p i' * condSoftmax C γ w j' i') =
              P j' i' * Real.log (p i') + γ⁻¹ * (w j' * P j' i') -
                γ⁻¹ * (P j' i' * (γ * Real.log (∑ k, Real.exp ((w k - C k i') / γ)))) -
                γ⁻¹ * (C j' i' * P j' i') := by
          have hden : 0 < ∑ k, Real.exp ((w k - C k i') / γ) :=
            Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j', Finset.mem_univ j'⟩
          rw [condSoftmax_def, Real.log_mul (hp0 i').ne' (div_pos (Real.exp_pos _) hden).ne',
            Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]
          field_simp [hγ.ne']
          ring
        have hsum_term :
            (∑ j', ∑ i', P j' i' * Real.log (p i' * condSoftmax C γ w j' i')) =
              (∑ j', ∑ i', P j' i' * Real.log (p i')) +
                γ⁻¹ * (∑ j', ∑ i', w j' * P j' i') -
                γ⁻¹ * (∑ j', ∑ i', P j' i' * (γ * Real.log (∑ k, Real.exp ((w k - C k i') / γ)))) -
                γ⁻¹ * (∑ j', ∑ i', C j' i' * P j' i') := by
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h1 : (∑ j', ∑ i', P j' i' * Real.log (p i')) = ∑ i', p i' * Real.log (p i') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [← Finset.sum_mul, hPc i']
        have h2 : (∑ j', ∑ i', w j' * P j' i') = vecDot w q := by
          rw [vecDot_def]
          refine Finset.sum_congr rfl fun j' _ ↦ ?_
          rw [← Finset.mul_sum, hPr j']
        have h3 : (∑ j', ∑ i', P j' i' * (γ * Real.log (∑ k, Real.exp ((w k - C k i') / γ)))) =
            logPartitionA C γ p w := by
          rw [Finset.sum_comm, logPartitionA_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          rw [← Finset.sum_mul, hPc i']
          ring
        rw [hsum_term, h1, h2, h3]
      have heot := eotValue_eq_eotObjective_optimalPlan hq' hp' C γ
      rw [eotObjective_def] at heot
      have heot' : eotValue C γ q p =
          (∑ j', ∑ i', C j' i' * P j' i') +
            γ * (∑ j', ∑ i', P j' i' * Real.log (P j' i')) - γ := by
        rw [heot]
        have hexpand :
            (∑ j', ∑ i', (C j' i' * P j' i' + γ * (P j' i' * Real.log (P j' i') - P j' i'))) =
              (∑ j', ∑ i', C j' i' * P j' i') +
                γ * (∑ j', ∑ i', P j' i' * Real.log (P j' i')) -
                γ * (∑ j', ∑ i', P j' i') := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
        rw [hexpand, hsumP, mul_one]
      have hLHS :
          (∑ j', ∑ i', (P j' i' * (Real.log (p i' * condSoftmax C γ w j' i') + 1) -
            p i' * condSoftmax C γ w j' i')) =
          (∑ j', ∑ i', P j' i' * Real.log (p i' * condSoftmax C γ w j' i')) +
            (∑ j', ∑ i', P j' i') -
            (∑ j', ∑ i', p i' * condSoftmax C γ w j' i') := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hLHS, hlogR_sum, hsumP, hsumR]
      have hdiff : γ * ((∑ j', ∑ i', P j' i' * Real.log (P j' i')) -
          (∑ i', p i' * Real.log (p i') + γ⁻¹ * vecDot w q - γ⁻¹ * logPartitionA C γ p w -
            γ⁻¹ * ∑ j', ∑ i', C j' i' * P j' i' + 1 - 1)) = 0 := by
        have hmul_logA : γ * (γ⁻¹ * logPartitionA C γ p w) = logPartitionA C γ p w := by
          field_simp [hγ.ne']
        have hmul_wq : γ * (γ⁻¹ * vecDot w q) = vecDot w q := by field_simp [hγ.ne']
        have hmul_C : γ * (γ⁻¹ * ∑ j', ∑ i', C j' i' * P j' i') =
            ∑ j', ∑ i', C j' i' * P j' i' := by field_simp [hγ.ne']
        linarith
      have h0 := (mul_eq_zero.mp hdiff).resolve_left hγ.ne'
      linarith
    have hall := (Finset.sum_eq_sum_iff_of_le fun j' _ ↦
      Finset.sum_le_sum fun i' _ ↦ hle_all j' i').1 hsum_eq
    exact (Finset.sum_eq_sum_iff_of_le fun i' _ ↦ hle_all j i').1
      (hall j (Finset.mem_univ j)) i (Finset.mem_univ i)
  have hP_w (j i : Fin m) : P j i = p i * condSoftmax C γ w j i := by
    have ht := hcell_tight j i
    set R := p i * condSoftmax C γ w j i
    have hR : 0 < R := mul_pos (hp0 i) (condSoftmax_pos C γ w j i)
    have hPji : 0 < P j i := hP_pos j i
    by_contra hne
    have hdiv_ne : R / P j i ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hPji.ne').mp h1).symm
    have hlog_lt := Real.log_lt_sub_one_of_pos (div_pos hR hPji) hdiv_ne
    rw [Real.log_div hR.ne' hPji.ne'] at hlog_lt
    have hmul := mul_lt_mul_of_pos_left hlog_lt hPji
    have hdiv : P j i * (R / P j i - 1) = R - P j i := by field_simp [hPji.ne']
    linarith
  set u := semiDualPotential C γ q p
  refine ⟨w i₀ - u i₀, fun j ↦ ?_⟩
  have h1 := hP_w j i₀
  have h2 : P j i₀ = p i₀ * condSoftmax C γ u j i₀ :=
    optimalPlan_eq_mul_condSoftmax hq hp C hγ j i₀
  have h3 := hP_w i₀ i₀
  have h4 : P i₀ i₀ = p i₀ * condSoftmax C γ u i₀ i₀ :=
    optimalPlan_eq_mul_condSoftmax hq hp C hγ i₀ i₀
  rw [h1] at h2
  rw [h3] at h4
  have hlog1 := congrArg Real.log h2
  have hlog2 := congrArg Real.log h4
  simp only [condSoftmax_def] at hlog1 hlog2
  have hden_w : 0 < ∑ k, Real.exp ((w k - C k i₀) / γ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  have hden_u : 0 < ∑ k, Real.exp ((u k - C k i₀) / γ) :=
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  rw [Real.log_mul (hp0 i₀).ne' (div_pos (Real.exp_pos _) hden_w).ne',
    Real.log_div (Real.exp_pos _).ne' hden_w.ne', Real.log_exp,
    Real.log_mul (hp0 i₀).ne' (div_pos (Real.exp_pos _) hden_u).ne',
    Real.log_div (Real.exp_pos _).ne' hden_u.ne', Real.log_exp] at hlog1 hlog2
  have hmul1 := congrArg (γ * ·) hlog1
  have hmul2 := congrArg (γ * ·) hlog2
  field_simp [hγ.ne'] at hmul1 hmul2
  linarith

end SemiDual

section Smoothness

variable {m : ℕ}

/-- First derivative of `logPartitionA C γ p` at `u`. -/
theorem hasFDerivAt_logPartitionA (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (p u : Fin m → ℝ) :
    HasFDerivAt (logPartitionA C γ p)
      (∑ j, gradLogPartitionA C γ p u j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) u := by
  have hterm (i : Fin m) :
      HasFDerivAt (fun w : Fin m → ℝ ↦ Real.log (∑ j, Real.exp ((w j - C j i) / γ)))
        (∑ j, (γ⁻¹ * condSoftmax C γ u j i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) u := by
    have hexp (j : Fin m) :
        HasFDerivAt (fun w : Fin m → ℝ ↦ Real.exp ((w j - C j i) / γ))
          (Real.exp ((u j - C j i) / γ) •
            (γ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)) u := by
      have hlin : HasFDerivAt (fun w : Fin m → ℝ ↦ (w j - C j i) / γ)
          (γ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) u := by
        simpa [div_eq_mul_inv, mul_comm] using
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt.sub_const
            (C j i)).mul_const γ⁻¹
      exact (Real.hasDerivAt_exp ((u j - C j i) / γ)).comp_hasFDerivAt u hlin
    have hsum : HasFDerivAt (fun w : Fin m → ℝ ↦ ∑ j, Real.exp ((w j - C j i) / γ))
        (∑ j, Real.exp ((u j - C j i) / γ) •
          (γ⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)) u :=
      HasFDerivAt.fun_sum fun j _ ↦ hexp j
    have hpos : ∑ j, Real.exp ((u j - C j i) / γ) ≠ 0 :=
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩).ne'
    have hlog := (Real.hasDerivAt_log hpos).comp_hasFDerivAt u hsum
    refine hlog.congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      condSoftmax_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hγ.ne']
  have houter : HasFDerivAt (logPartitionA C γ p)
      (γ • ∑ i, p i • ∑ j, (γ⁻¹ * condSoftmax C γ u j i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) u := by
    rw [funext (logPartitionA_def C γ p)]
    exact (HasFDerivAt.fun_sum fun i _ ↦ (hterm i).const_mul (p i)).const_mul γ
  refine houter.congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    gradLogPartitionA_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hγ.ne']

/-- Quadratic form of $\nabla^2 A_{\gamma, p}(u)$ equals $\gamma^{-1}$ times the $p$-weighted
conditional variance (`\label{eq:grad-A-app}`, `appendix.tex:44-46`). -/
theorem hessianLogPartitionA_quadraticForm [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p u z : Fin m → ℝ) :
    (∑ j, ∑ k, z j * (hessianLogPartitionA C γ p u j k * z k)) =
      γ⁻¹ * ∑ i, p i * ∑ j, condSoftmax C γ u j i *
        (z j - ∑ l, condSoftmax C γ u l i * z l) ^ 2 := by
  have hcol (i : Fin m) :
      (∑ j, ∑ k, z j * (((if j = k then condSoftmax C γ u j i else 0) -
          condSoftmax C γ u j i * condSoftmax C γ u k i) * z k)) =
        ∑ j, condSoftmax C γ u j i * (z j - ∑ l, condSoftmax C γ u l i * z l) ^ 2 := by
    set μ := ∑ l, condSoftmax C γ u l i * z l
    have hs1 : ∑ j, condSoftmax C γ u j i = 1 := sum_condSoftmax C γ u i
    have hdiag : (∑ j, ∑ k, z j * ((if j = k then condSoftmax C γ u j i else 0) * z k)) =
        ∑ j, condSoftmax C γ u j i * z j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Ne.symm hkj]) (by simp)]
      simp only [↓reduceIte]
      ring
    have hoff : (∑ j, ∑ k, z j * ((condSoftmax C γ u j i * condSoftmax C γ u k i) * z k)) =
        μ ^ 2 := by
      have hsep : (∑ j, ∑ k, z j * ((condSoftmax C γ u j i * condSoftmax C γ u k i) * z k)) =
          (∑ j, condSoftmax C γ u j i * z j) * (∑ k, condSoftmax C γ u k i * z k) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsep]
      ring
    have hrhs : (∑ j, condSoftmax C γ u j i * (z j - μ) ^ 2) =
        (∑ j, condSoftmax C γ u j i * z j ^ 2) - μ ^ 2 := by
      have hterm (j : Fin m) : condSoftmax C γ u j i * (z j - μ) ^ 2 =
          condSoftmax C γ u j i * z j ^ 2 - 2 * μ * (condSoftmax C γ u j i * z j) +
            μ ^ 2 * condSoftmax C γ u j i := by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1]
      ring
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [hdiag, hoff, hrhs]
  have hterm_all (j k : Fin m) :
      z j * (hessianLogPartitionA C γ p u j k * z k) =
        γ⁻¹ * ∑ i, p i * (z j * (((if j = k then condSoftmax C γ u j i else 0) -
          condSoftmax C γ u j i * condSoftmax C γ u k i) * z k)) := by
    simp only [hessianLogPartitionA_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hterm_all, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  exact hcol i

/-- Positive semidefiniteness of $z^{\mathsf T} \nabla^2 A_{\gamma, p}(u) z$ for $\gamma > 0$
and $p \in \Delta_m$. -/
theorem hessianLogPartitionA_quadraticForm_nonneg [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ simplex m) (u z : Fin m → ℝ) :
    0 ≤ ∑ j, ∑ k, z j * (hessianLogPartitionA C γ p u j k * z k) := by
  obtain ⟨hp0, _⟩ := mem_simplex_iff.1 hp
  rw [hessianLogPartitionA_quadraticForm]
  refine mul_nonneg (inv_nonneg.mpr hγ.le) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (hp0 i) (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (condSoftmax_pos C γ u j i).le (sq_nonneg _))

/-- Nullspace characterization: for $\gamma > 0$ and $p \in \Delta_m^\circ$,
$z^{\mathsf T} \nabla^2 A_{\gamma, p}(u) z = 0 \iff z \in \mathrm{span}\{\mathbf{1}\}$. -/
theorem hessianLogPartitionA_quadraticForm_eq_zero_iff [NeZero m] (C : Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ} (hγ : 0 < γ) {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m) (u z : Fin m → ℝ) :
    (∑ j, ∑ k, z j * (hessianLogPartitionA C γ p u j k * z k)) = 0 ↔
      ∃ c : ℝ, ∀ j, z j = c := by
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  rw [hessianLogPartitionA_quadraticForm]
  constructor
  · intro h0
    have hsum0 : (∑ i, p i * ∑ j, condSoftmax C γ u j i *
        (z j - ∑ l, condSoftmax C γ u l i * z l) ^ 2) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hγ.ne')
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hp0 i).le
      (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (condSoftmax_pos C γ u j i).le (sq_nonneg _)))).1 hsum0
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin m))
    have hi₀ := (mul_eq_zero.mp (hall i₀ (Finset.mem_univ i₀))).resolve_left (hp0 i₀).ne'
    have hjall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (condSoftmax_pos C γ u j i₀).le (sq_nonneg _))).1 hi₀
    refine ⟨∑ l, condSoftmax C γ u l i₀ * z l, fun j ↦ ?_⟩
    have hj := (mul_eq_zero.mp (hjall j (Finset.mem_univ j))).resolve_left
      (condSoftmax_pos C γ u j i₀).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro ⟨c, hc⟩
    have hinner (i : Fin m) : ∑ l, condSoftmax C γ u l i * c = c := by
      rw [← Finset.sum_mul, sum_condSoftmax, one_mul]
    simp [hc, hinner]

/-- Envelope derivative of $q \mapsto T_\gamma(q, p)$ along the hyperplane $\{\sum_j q_j = 1\}$
at $r \in \Delta_m^\circ$: its relative gradient is the semi-dual potential $u_r$. -/
theorem hasFDerivWithinAt_eotValue {r p : Fin m → ℝ}
    (hr : r ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    HasFDerivWithinAt (fun q : Fin m → ℝ ↦ eotValue C γ q p)
      (∑ j, semiDualPotential C γ r p j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
      {q : Fin m → ℝ | ∑ j, q j = 1} r := by
  obtain ⟨hr0, hr1⟩ := mem_interiorSimplex_iff.1 hr
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hr' := interiorSimplex_subset_simplex m hr
  have hp' := interiorSimplex_subset_simplex m hp
  have hP := optimalPlan_mem_transportPolytope hr' hp' C γ
  have hmin := optimalPlan_isMinOn_entropicTransportObjective hr' hp' C γ
  obtain ⟨f, g, hfg⟩ := (Matrix.isMinOn_entropicTransportObjective_iff hγ hr0 hp0 hP).1 hmin
  have hH_prod := Matrix.hasFDerivWithinAt_entropicTransportValue_marginals_fixedMass
    hγ hr0 hp0 hP hfg
  have hemb_deriv : HasFDerivAt (fun q : Fin m → ℝ ↦ (q, p))
      ((ContinuousLinearMap.id ℝ (Fin m → ℝ)).prod 0) r :=
    (hasFDerivAt_id r).prodMk (hasFDerivAt_const p r)
  have hemb_maps : Set.MapsTo (fun q : Fin m → ℝ ↦ (q, p)) {q : Fin m → ℝ | ∑ j, q j = 1}
      {z : (Fin m → ℝ) × (Fin m → ℝ) | ∑ j, z.1 j = ∑ j, r j ∧ ∑ i, z.2 i = ∑ i, p i} := by
    intro q hq
    rw [Set.mem_ofPred_eq] at hq ⊢
    exact ⟨by simp [hq, hr1], rfl⟩
  have hH_comp := hH_prod.comp r hemb_deriv.hasFDerivWithinAt hemb_maps
  have hent_term (j : Fin m) :
      HasFDerivAt (fun q : Fin m → ℝ ↦ q j * Real.log (q j))
        ((Real.log (r j) + 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) r := by
    have hd := (Real.hasDerivAt_mul_log (hr0 j).ne').comp_hasFDerivAt r
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).hasFDerivAt
    exact hd.congr_fderiv (by ext v; simp [mul_comm])
  have hent_sum : HasFDerivAt (fun q : Fin m → ℝ ↦ ∑ j, q j * Real.log (q j))
      (∑ j, (Real.log (r j) + 1) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) r :=
    HasFDerivAt.fun_sum fun j _ ↦ hent_term j
  have hent : HasFDerivWithinAt
      (fun q : Fin m → ℝ ↦ γ * (∑ j, q j * Real.log (q j) + ∑ i, p i * Real.log (p i) - 1))
      (∑ j, (γ * (Real.log (r j) + 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
      {q : Fin m → ℝ | ∑ j, q j = 1} r := by
    have h1 : HasFDerivAt
        (fun q : Fin m → ℝ ↦ γ * (∑ j, q j * Real.log (q j) + ∑ i, p i * Real.log (p i) - 1))
        (γ • ∑ j, (Real.log (r j) + 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) r :=
      ((hent_sum.add_const (∑ i, p i * Real.log (p i) - 1)).const_mul γ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by ring)
    refine h1.hasFDerivWithinAt.congr_fderiv ?_
    ext v
    simp [Finset.mul_sum, mul_assoc]
  have hsum := hH_comp.add hent
  have hev_eq : (fun q : Fin m → ℝ ↦ eotValue C γ q p) =ᶠ[𝓝[{q : Fin m → ℝ | ∑ j, q j = 1}] r]
      fun q ↦ C.entropicTransportValue γ q p +
        γ * (∑ j, q j * Real.log (q j) + ∑ i, p i * Real.log (p i) - 1) := by
    have hopen : IsOpen {q : Fin m → ℝ | ∀ j, 0 < q j} := by
      have heq : {q : Fin m → ℝ | ∀ j, 0 < q j} = ⋂ j : Fin m, {q : Fin m → ℝ | 0 < q j} := by
        ext q; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)
    have hnhds : {q : Fin m → ℝ | ∀ j, 0 < q j} ∈ 𝓝 r := hopen.mem_nhds hr0
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with q hq_pos hq_sum
    exact eotValue_eq_entropicTransportValue_add
      (mem_simplex_iff.2 ⟨fun j ↦ (hq_pos j).le, hq_sum⟩) hp' C γ
  have hconst : ∃ c : ℝ, ∀ j, f j + γ * Real.log (r j) - semiDualPotential C γ r p j = c := by
    set u := semiDualPotential C γ r p
    have hm_pos : Nonempty (Fin m) := ⟨⟨0, by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      subst hm0
      simp at hr1⟩⟩
    obtain ⟨i₀⟩ := hm_pos
    refine ⟨f i₀ + γ * Real.log (r i₀) - u i₀, fun j ↦ ?_⟩
    have h1 := hfg j i₀
    have h2 := optimalPlan_eq_mul_condSoftmax hr hp C hγ j i₀
    have h3 := hfg i₀ i₀
    have h4 := optimalPlan_eq_mul_condSoftmax hr hp C hγ i₀ i₀
    rw [h1] at h2
    rw [h3] at h4
    have hlog1 := congrArg Real.log h2
    have hlog2 := congrArg Real.log h4
    simp only [condSoftmax_def] at hlog1 hlog2
    have hden : 0 < ∑ k, Real.exp ((u k - C k i₀) / γ) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
    rw [Real.log_mul (mul_pos (hr0 j) (hp0 i₀)).ne' (Real.exp_pos _).ne',
      Real.log_mul (hr0 j).ne' (hp0 i₀).ne', Real.log_exp,
      Real.log_mul (hp0 i₀).ne' (div_pos (Real.exp_pos _) hden).ne',
      Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp] at hlog1
    rw [Real.log_mul (mul_pos (hr0 i₀) (hp0 i₀)).ne' (Real.exp_pos _).ne',
      Real.log_mul (hr0 i₀).ne' (hp0 i₀).ne', Real.log_exp,
      Real.log_mul (hp0 i₀).ne' (div_pos (Real.exp_pos _) hden).ne',
      Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp] at hlog2
    have hmul1 : γ * (Real.log (r j) + Real.log (p i₀) + (f j + g i₀ - C j i₀) / γ) =
        γ * (Real.log (p i₀) + ((u j - C j i₀) / γ -
          Real.log (∑ k, Real.exp ((u k - C k i₀) / γ)))) := congrArg (γ * ·) hlog1
    have hmul2 : γ * (Real.log (r i₀) + Real.log (p i₀) + (f i₀ + g i₀ - C i₀ i₀) / γ) =
        γ * (Real.log (p i₀) + ((u i₀ - C i₀ i₀) / γ -
          Real.log (∑ k, Real.exp ((u k - C k i₀) / γ)))) := congrArg (γ * ·) hlog2
    field_simp [hγ.ne'] at hmul1 hmul2
    linarith
  obtain ⟨c, hc⟩ := hconst
  have hraw : HasFDerivWithinAt (fun q : Fin m → ℝ ↦ eotValue C γ q p) _
      {q : Fin m → ℝ | ∑ j, q j = 1} r :=
    hsum.congr_of_eventuallyEq hev_eq (eotValue_eq_entropicTransportValue_add hr' hp' C γ)
  rw [hasFDerivWithinAt_iff_isLittleO] at hraw ⊢
  refine hraw.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq_sum : ∑ j, (q - r) j = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    have hq1 : ∑ j, q j = 1 := hq
    linarith
  congr 1
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply,
    sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have hdiff :
      ∑ j, (f j + γ * (Real.log (r j) + 1) - semiDualPotential C γ r p j) * (q - r) j = 0 := by
    have hterm (j : Fin m) :
        f j + γ * (Real.log (r j) + 1) - semiDualPotential C γ r p j = c + γ := by
      linarith [hc j]
    calc ∑ j, (f j + γ * (Real.log (r j) + 1) - semiDualPotential C γ r p j) * (q - r) j
      _ = ∑ j, (c + γ) * (q - r) j := Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]
      _ = (c + γ) * ∑ j, (q - r) j := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hq_sum, mul_zero]
  linarith [show (∑ j, f j * (q - r) j) + (∑ j, γ * (Real.log (r j) + 1) * (q - r) j) -
      (∑ j, semiDualPotential C γ r p j * (q - r) j) =
      ∑ j, (f j + γ * (Real.log (r j) + 1) - semiDualPotential C γ r p j) * (q - r) j by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring]

end Smoothness

end Papers.arxiv_2610_30144

end
