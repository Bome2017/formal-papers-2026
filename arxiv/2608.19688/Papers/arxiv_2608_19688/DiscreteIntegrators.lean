module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.VariationalPrinciple

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discrete Lagrange-d'Alembert Principle and Composition of Integrators

Discrete variational integrators for forced Hamiltonian systems on `PhaseSpace n` under standard
Lean axioms: implicit one-step Lagrange-d'Alembert integrator equations, specialization to exact
Type-I generating functions, multi-step discrete action and the discrete Lagrange-d'Alembert
variational principle (`↔`), equivalence with auxiliary discrete momentum variables (`↔`),
composition of two Lagrange-d'Alembert integrators along an intermediate configuration map (`↔`),
and exact variational characterization of explicit quadratic-kinetic LDE steps.

## Main declarations

- **Discrete Lagrange-d'Alembert integrators**: `IsLagrangeDAlembertIntegratorStep`,
  `isLagrangeDAlembertIntegratorStep_iff`, `isLagrangeDAlembertIntegratorStep_typeIGeneratingFun`.
- **Discrete variational principle & momentum matching**: `discreteAction`,
  `IsDiscreteForcedEulerLagrange`, `hasDerivAt_discreteAction`,
  `isDiscreteLagrangeDAlembertStationary_iff_eulerLagrange`,
  `deriv_discreteAction_add_eq_zero_iff_eulerLagrange`,
  `isDiscreteForcedEulerLagrange_iff_exists_momenta`.
- **Composition of Lagrange-d'Alembert integrators**: `compDiscreteLagrangian`,
  `compDiscreteForcePlus`, `compDiscreteForceMinus`, `intermediate_condition_of_steps`,
  `isLagrangeDAlembertIntegratorStep_comp_iff`, `isLagrangeDAlembertIntegratorStep_comp`,
  `isLagrangeDAlembertIntegratorStep_iff_ldeMap_quadratic`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`):
- `\label{eq: Lagrange-d'Alembert integrator}`, `\label{eq: Condition for qc(q_k,q_{k+1})}`:
  `IsLagrangeDAlembertIntegratorStep`, `discreteAction`, `IsDiscreteForcedEulerLagrange`,
  `isDiscreteLagrangeDAlembertStationary_iff_eulerLagrange`,
  `deriv_discreteAction_add_eq_zero_iff_eulerLagrange`,
  `isDiscreteForcedEulerLagrange_iff_exists_momenta`, `compDiscreteLagrangian`,
  `compDiscreteForcePlus`, `compDiscreteForceMinus`, `intermediate_condition_of_steps`,
  `isLagrangeDAlembertIntegratorStep_comp_iff`, `isLagrangeDAlembertIntegratorStep_comp`.

## Formalization Notes

None.
-/
@[expose] public section
noncomputable section
open scoped ContDiff InnerProductSpace
namespace Papers.arxiv_2608_19688

section CalculusHelpers
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma hasFDerivAt_prodMk_left (x : E) (y : F) :
    HasFDerivAt (fun x' : E ↦ (x', y)) (ContinuousLinearMap.inl ℝ E F) x :=
  (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const y x)

private lemma hasFDerivAt_prodMk_right (x : E) (y : F) :
    HasFDerivAt (fun y' : F ↦ (x, y')) (ContinuousLinearMap.inr ℝ E F) y :=
  (hasFDerivAt_const x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)

private lemma hasDerivAt_prod {u : ℝ → E} {v : ℝ → F} {u' : E} {v' : F} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ (u τ, v τ)) (u', v') t := by
  convert (hu.hasFDerivAt.prodMk hv.hasFDerivAt).hasDerivAt using 1; simp

private lemma hasFDerivAt_comp {g : F → G} {g' : F →L[ℝ] G} {f : E → F} {f' : E →L[ℝ] F}
    {x : E} {y : F} (hg : HasFDerivAt g g' y) (hf : HasFDerivAt f f' x) (hy : y = f x := by rfl) :
    HasFDerivAt (fun x' ↦ g (f x')) (g'.comp f') x := by subst hy; exact hg.comp x hf
end CalculusHelpers

/-! ### 1. Discrete Lagrange-d'Alembert Principle & Integrator Composition -/

section DiscreteLagrangeDAlembert
/-- Implicit one-step Lagrange-d'Alembert integrator equations:
`z₀.2 = -∇₁ Ld(z₀.1, z₁.1) - fdMinus(z₀.1, z₁.1)` and
`z₁.2 = ∇₂ Ld(z₀.1, z₁.1) + fdPlus(z₀.1, z₁.1)`. -/
def IsLagrangeDAlembertIntegratorStep {n : ℕ} (Ld : ConfigSpace n → ConfigSpace n → ℝ)
    (fdMinus fdPlus : ConfigSpace n → ConfigSpace n → ConfigSpace n) (z₀ z₁ : PhaseSpace n) :
    Prop :=
  z₀.2 = -gradVec (fun q ↦ Ld q z₁.1) z₀.1 - fdMinus z₀.1 z₁.1 ∧
    z₁.2 = gradVec (fun q ↦ Ld z₀.1 q) z₁.1 + fdPlus z₀.1 z₁.1

@[simp, grind =] theorem isLagrangeDAlembertIntegratorStep_iff {n : ℕ}
    {Ld : ConfigSpace n → ConfigSpace n → ℝ}
    {fdMinus fdPlus : ConfigSpace n → ConfigSpace n → ConfigSpace n} {z₀ z₁ : PhaseSpace n} :
    IsLagrangeDAlembertIntegratorStep Ld fdMinus fdPlus z₀ z₁ ↔
      z₀.2 = -gradVec (fun q ↦ Ld q z₁.1) z₀.1 - fdMinus z₀.1 z₁.1 ∧
        z₁.2 = gradVec (fun q ↦ Ld z₀.1 q) z₁.1 + fdPlus z₀.1 z₁.1 := Iff.rfl

/-- Endpoint states `(γBar (qa, qb) ta, γBar (qa, qb) tb)` of a smooth boundary-parameterized
forced Hamiltonian trajectory family satisfy `IsLagrangeDAlembertIntegratorStep`. -/
theorem isLagrangeDAlembertIntegratorStep_typeIGeneratingFun {n : ℕ}
    {H : PhaseSpace n × ℝ → ℝ} {f : PhaseSpace n × ℝ → ConfigSpace n} {ta tb : ℝ} (hab : ta < tb)
    {W : Set (ConfigSpace n × ConfigSpace n)} (hW : IsOpen W)
    {γBar : ConfigSpace n × ConfigSpace n → ℝ → PhaseSpace n} {qa qb : ConfigSpace n}
    (hqab : (qa, qb) ∈ W) (hH : ContDiffOn ℝ 1 H (Set.univ ×ˢ Set.Icc ta tb))
    (hf : ContinuousOn f (Set.univ ×ˢ Set.Icc ta tb))
    (hγBar : ContDiffOn ℝ 2 (fun p : (ConfigSpace n × ConfigSpace n) × ℝ ↦ γBar p.1 p.2)
      (W ×ˢ Set.Icc ta tb))
    (htraj : ∀ x ∈ W, IsForcedHamiltonianTrajectory H f ta tb (γBar x))
    (hbc : ∀ x ∈ W, (γBar x ta).1 = x.1 ∧ (γBar x tb).1 = x.2) :
    IsLagrangeDAlembertIntegratorStep
      (fun q₀ q₁ ↦ typeIGeneratingFun H ta tb γBar (q₀, q₁))
      (exactDiscreteForceMinus f ta tb γBar) (exactDiscreteForcePlus f ta tb γBar)
      (γBar (qa, qb) ta) (γBar (qa, qb) tb) := by
  obtain ⟨hqa_eq, hqb_eq⟩ := hbc (qa, qb) hqab
  rw [isLagrangeDAlembertIntegratorStep_iff, hqa_eq, hqb_eq]
  exact ⟨eq_neg_gradVec_typeIGeneratingFun_sub_exactDiscreteForceMinus
      hab hW hqab hH hf hγBar htraj hbc,
    eq_gradVec_typeIGeneratingFun_add_exactDiscreteForcePlus hab hW hqab hH hf hγBar htraj hbc⟩

/-- Multi-step discrete action functional
$\mathcal{B}_d[\{q_k\}_{k=0}^N] = \sum_{k=0}^{N-1} L_{d,k}(q_k, q_{k+1})$. -/
def discreteAction {n N : ℕ} (Ld : Fin N → ConfigSpace n → ConfigSpace n → ℝ)
    (q : Fin (N + 1) → ConfigSpace n) : ℝ := ∑ k : Fin N, Ld k (q k.castSucc) (q k.succ)

theorem discreteAction_def {n N : ℕ} (Ld : Fin N → ConfigSpace n → ConfigSpace n → ℝ)
    (q : Fin (N + 1) → ConfigSpace n) :
    discreteAction Ld q = ∑ k : Fin N, Ld k (q k.castSucc) (q k.succ) := rfl

@[simp, grind =] theorem discreteAction_zero {n : ℕ}
    (Ld : Fin 0 → ConfigSpace n → ConfigSpace n → ℝ) (q : Fin 1 → ConfigSpace n) :
    discreteAction Ld q = 0 := by simp [discreteAction_def]

/-- Forced discrete Euler-Lagrange equations at interior nodes `k = 1, ..., N - 1`. -/
def IsDiscreteForcedEulerLagrange {n N : ℕ} (Ld : Fin N → ConfigSpace n → ConfigSpace n → ℝ)
    (fdMinus fdPlus : Fin N → ConfigSpace n → ConfigSpace n → ConfigSpace n)
    (q : Fin (N + 1) → ConfigSpace n) : Prop :=
  ∀ (j : Fin N) (hj : j.1 + 1 < N),
    gradVec (fun y ↦ Ld j (q j.castSucc) y) (q j.succ) +
      gradVec (fun x ↦ Ld ⟨j.1 + 1, hj⟩ x (q (⟨j.1 + 1, hj⟩ : Fin N).succ)) (q j.succ) +
      fdPlus j (q j.castSucc) (q j.succ) +
      fdMinus ⟨j.1 + 1, hj⟩ (q j.succ) (q (⟨j.1 + 1, hj⟩ : Fin N).succ) = 0

@[simp, grind =] theorem isDiscreteForcedEulerLagrange_iff {n N : ℕ}
    {Ld : Fin N → ConfigSpace n → ConfigSpace n → ℝ}
    {fdMinus fdPlus : Fin N → ConfigSpace n → ConfigSpace n → ConfigSpace n}
    {q : Fin (N + 1) → ConfigSpace n} :
    IsDiscreteForcedEulerLagrange Ld fdMinus fdPlus q ↔ ∀ (j : Fin N) (hj : j.1 + 1 < N),
      gradVec (fun y ↦ Ld j (q j.castSucc) y) (q j.succ) +
        gradVec (fun x ↦ Ld ⟨j.1 + 1, hj⟩ x (q (⟨j.1 + 1, hj⟩ : Fin N).succ)) (q j.succ) +
        fdPlus j (q j.castSucc) (q j.succ) +
        fdMinus ⟨j.1 + 1, hj⟩ (q j.succ) (q (⟨j.1 + 1, hj⟩ : Fin N).succ) = 0 := Iff.rfl

private lemma fderiv_uncurry_split {n : ℕ} {L : ConfigSpace n → ConfigSpace n → ℝ}
    {a b : ConfigSpace n} (hL : DifferentiableAt ℝ (Function.uncurry L) (a, b))
    (u w : ConfigSpace n) :
    fderiv ℝ (Function.uncurry L) (a, b) (u, w) =
      ⟪gradVec (fun x ↦ L x b) a, u⟫_ℝ + ⟪gradVec (fun y ↦ L a y) b, w⟫_ℝ := by
  have h1 : fderiv ℝ (fun x ↦ L x b) a = _ :=
    (hasFDerivAt_comp hL.hasFDerivAt (hasFDerivAt_prodMk_left a b)).fderiv
  have h2 : fderiv ℝ (fun y ↦ L a y) b = _ :=
    (hasFDerivAt_comp hL.hasFDerivAt (hasFDerivAt_prodMk_right a b)).fderiv
  rw [inner_gradVec_left, inner_gradVec_left, h1, h2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add]
  congr 1; ext <;> simp

private lemma hasDerivAt_panel_perturbation {n : ℕ} {L : ConfigSpace n → ConfigSpace n → ℝ}
    {q₀ q₁ : ConfigSpace n} (δq₀ δq₁ : ConfigSpace n)
    (hL : DifferentiableAt ℝ (Function.uncurry L) (q₀, q₁)) :
    HasDerivAt (fun ε : ℝ ↦ L (q₀ + ε • δq₀) (q₁ + ε • δq₁))
      (⟪gradVec (fun x ↦ L x q₁) q₀, δq₀⟫_ℝ + ⟪gradVec (fun y ↦ L q₀ y) q₁, δq₁⟫_ℝ) 0 := by
  have h0 : HasDerivAt (fun ε : ℝ ↦ q₀ + ε • δq₀) δq₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δq₀).const_add q₀
  have h1 : HasDerivAt (fun ε : ℝ ↦ q₁ + ε • δq₁) δq₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δq₁).const_add q₁
  have hF0 : HasFDerivAt (Function.uncurry L) (fderiv ℝ (Function.uncurry L) (q₀, q₁))
      ((fun ε : ℝ ↦ (q₀ + ε • δq₀, q₁ + ε • δq₁)) 0) := by simpa using hL.hasFDerivAt
  have hcomp := hF0.comp_hasDerivAt 0 (hasDerivAt_prod h0 h1)
  change HasDerivAt (fun ε : ℝ ↦ L (q₀ + ε • δq₀) (q₁ + ε • δq₁)) _ 0 at hcomp
  rwa [fderiv_uncurry_split hL] at hcomp

/-- First variation of `discreteAction` along any perturbation `δq`. -/
theorem hasDerivAt_discreteAction {n N : ℕ} {Ld : Fin N → ConfigSpace n → ConfigSpace n → ℝ}
    (q δq : Fin (N + 1) → ConfigSpace n)
    (hLd : ∀ k : Fin N, DifferentiableAt ℝ (Function.uncurry (Ld k)) (q k.castSucc, q k.succ)) :
    HasDerivAt (fun ε : ℝ ↦ discreteAction Ld (fun i ↦ q i + ε • δq i))
      (∑ k : Fin N,
        (⟪gradVec (fun x ↦ Ld k x (q k.succ)) (q k.castSucc), δq k.castSucc⟫_ℝ +
          ⟪gradVec (fun y ↦ Ld k (q k.castSucc) y) (q k.succ), δq k.succ⟫_ℝ)) 0 := by
  simpa [discreteAction_def] using HasDerivAt.fun_sum fun (k : Fin N) (_ : k ∈ Finset.univ) ↦
    hasDerivAt_panel_perturbation (δq k.castSucc) (δq k.succ) (hLd k)

private lemma sum_by_parts_fin_real {M : ℕ} (a b : Fin (M + 1) → ℝ) :
    (∑ j : Fin (M + 1), (a j + b j)) =
      a 0 + b (Fin.last M) + ∑ k : Fin M, (b k.castSucc + a k.succ) := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  ring

/-- **Discrete Lagrange-d'Alembert Principle (`↔`, Eq. 2.8)**: a discrete path `q` satisfies
`IsDiscreteForcedEulerLagrange` iff the action variation plus discrete virtual work vanishes for
every variation `δq` with `δq 0 = 0` and `δq (Fin.last N) = 0`. -/
theorem isDiscreteLagrangeDAlembertStationary_iff_eulerLagrange {n N : ℕ}
    {Ld : Fin N → ConfigSpace n → ConfigSpace n → ℝ}
    {fdMinus fdPlus : Fin N → ConfigSpace n → ConfigSpace n → ConfigSpace n}
    {q : Fin (N + 1) → ConfigSpace n}
    (hLd : ∀ k : Fin N, DifferentiableAt ℝ (Function.uncurry (Ld k)) (q k.castSucc, q k.succ)) :
    (∀ δq : Fin (N + 1) → ConfigSpace n, δq 0 = 0 → δq (Fin.last N) = 0 →
      HasDerivAt (fun ε : ℝ ↦ discreteAction Ld (fun i ↦ q i + ε • δq i))
        (-∑ k : Fin N,
          (⟪fdMinus k (q k.castSucc) (q k.succ), δq k.castSucc⟫_ℝ +
            ⟪fdPlus k (q k.castSucc) (q k.succ), δq k.succ⟫_ℝ)) 0) ↔
      IsDiscreteForcedEulerLagrange Ld fdMinus fdPlus q := by
  cases N with
  | zero =>
    refine ⟨fun _ j ↦ Fin.elim0 j, fun _ _ _ _ ↦ ?_⟩
    simpa [discreteAction_def] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ M =>
    let g₁ : Fin (M + 1) → ConfigSpace n := fun k ↦
      gradVec (fun x ↦ Ld k x (q k.succ)) (q k.castSucc)
    let g₂ : Fin (M + 1) → ConfigSpace n := fun k ↦
      gradVec (fun y ↦ Ld k (q k.castSucc) y) (q k.succ)
    let f₁ : Fin (M + 1) → ConfigSpace n := fun k ↦ fdMinus k (q k.castSucc) (q k.succ)
    let f₂ : Fin (M + 1) → ConfigSpace n := fun k ↦ fdPlus k (q k.castSucc) (q k.succ)
    let elVec : Fin M → ConfigSpace n := fun k ↦
      g₂ k.castSucc + g₁ k.succ + f₂ k.castSucc + f₁ k.succ
    have htotal : ∀ δq : Fin (M + 2) → ConfigSpace n, δq 0 = 0 → δq (Fin.last (M + 1)) = 0 →
        (∑ k : Fin (M + 1), (⟪g₁ k, δq k.castSucc⟫_ℝ + ⟪g₂ k, δq k.succ⟫_ℝ)) +
        (∑ k : Fin (M + 1), (⟪f₁ k, δq k.castSucc⟫_ℝ + ⟪f₂ k, δq k.succ⟫_ℝ)) =
        ∑ k : Fin M, ⟪elVec k, δq k.castSucc.succ⟫_ℝ := by
      intro δq h0 hlast; rw [← Finset.sum_add_distrib]
      have hcomb : (∑ j : Fin (M + 1),
          ((⟪g₁ j, δq j.castSucc⟫_ℝ + ⟪g₂ j, δq j.succ⟫_ℝ) +
           (⟪f₁ j, δq j.castSucc⟫_ℝ + ⟪f₂ j, δq j.succ⟫_ℝ))) =
          ∑ j : Fin (M + 1), (⟪g₁ j + f₁ j, δq j.castSucc⟫_ℝ + ⟪g₂ j + f₂ j, δq j.succ⟫_ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [inner_add_left, inner_add_left]; ring
      rw [hcomb, sum_by_parts_fin_real, Fin.castSucc_zero, h0, inner_zero_right, Fin.succ_last,
        hlast, inner_zero_right, add_zero, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [elVec]; rw [Fin.succ_castSucc]; simp only [inner_add_left]; ring
    constructor
    · intro hstat j hj
      apply ext_inner_right ℝ; intro v; rw [inner_zero_left]
      let δq : Fin (M + 2) → ConfigSpace n := Pi.single j.succ v
      have h0 : δq 0 = 0 :=
        Pi.single_eq_of_ne (M := fun _ : Fin (M + 2) ↦ ConfigSpace n) (Fin.succ_ne_zero j).symm v
      have hlast : δq (Fin.last (M + 1)) = 0 :=
        Pi.single_eq_of_ne (M := fun _ : Fin (M + 2) ↦ ConfigSpace n)
          (fun h ↦ hj.ne (congrArg Fin.val h.symm)) v
      have heq := (hasDerivAt_discreteAction q δq hLd).unique (hstat δq h0 hlast)
      have hsum0 : (∑ k : Fin (M + 1), (⟪g₁ k, δq k.castSucc⟫_ℝ + ⟪g₂ k, δq k.succ⟫_ℝ)) +
          (∑ k : Fin (M + 1), (⟪f₁ k, δq k.castSucc⟫_ℝ + ⟪f₂ k, δq k.succ⟫_ℝ)) = 0 := by linarith
      rw [htotal δq h0 hlast] at hsum0
      let k₀ : Fin M := ⟨j.1, by omega⟩
      rw [Finset.sum_eq_single k₀] at hsum0
      · have hcast : k₀.castSucc = j := Fin.ext rfl
        have hsucc : k₀.succ = ⟨j.1 + 1, hj⟩ := Fin.ext rfl
        have hv_eq : δq j.succ = v :=
          Pi.single_eq_same (M := fun _ : Fin (M + 2) ↦ ConfigSpace n) j.succ v
        rw [show k₀.castSucc.succ = j.succ by rw [hcast], hv_eq] at hsum0
        dsimp only [elVec, g₁, g₂, f₁, f₂] at hsum0
        have hcs : k₀.succ.castSucc = j.succ := by rw [← Fin.succ_castSucc, hcast]
        rw [hcast, hcs, hsucc] at hsum0
        exact hsum0
      · intro k _ hk
        have hne : k.castSucc.succ ≠ j.succ := fun h ↦
          hk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
        rw [show δq k.castSucc.succ = 0 from
          Pi.single_eq_of_ne (M := fun _ : Fin (M + 2) ↦ ConfigSpace n) hne v, inner_zero_right]
      · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
    · intro hel δq h0 hlast
      convert hasDerivAt_discreteAction q δq hLd using 1
      have hsum := htotal δq h0 hlast
      have hrhs : (∑ k : Fin M, ⟪elVec k, δq k.castSucc.succ⟫_ℝ) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk := hel k.castSucc (Nat.add_lt_add_right k.isLt 1)
        rw [show (⟨k.castSucc.1 + 1, Nat.add_lt_add_right k.isLt 1⟩ : Fin (M + 1)) = k.succ from
          Fin.ext rfl] at hk
        change ⟪g₂ k.castSucc + g₁ k.succ + f₂ k.castSucc + f₁ k.succ, _⟫_ℝ = 0
        have hk' : g₂ k.castSucc + g₁ k.succ + f₂ k.castSucc + f₁ k.succ = 0 := by
          dsimp only [g₁, g₂, f₁, f₂]
          rw [Fin.succ_castSucc]
          exact hk
        rw [hk', inner_zero_left]
      linarith

/-- **Discrete Lagrange-d'Alembert Principle (`deriv` form, `↔`, Eq. 2.8)**:
`deriv (ε ↦ discreteAction ...) 0 + ∑ (⟪fdMinus, δq_k⟫ + ⟪fdPlus, δq_{k+1}⟫) = 0` for all
fixed-endpoint variations `δq` iff `IsDiscreteForcedEulerLagrange` holds. -/
theorem deriv_discreteAction_add_eq_zero_iff_eulerLagrange {n N : ℕ}
    {Ld : Fin N → ConfigSpace n → ConfigSpace n → ℝ}
    {fdMinus fdPlus : Fin N → ConfigSpace n → ConfigSpace n → ConfigSpace n}
    {q : Fin (N + 1) → ConfigSpace n}
    (hLd : ∀ k : Fin N, DifferentiableAt ℝ (Function.uncurry (Ld k)) (q k.castSucc, q k.succ)) :
    (∀ δq : Fin (N + 1) → ConfigSpace n, δq 0 = 0 → δq (Fin.last N) = 0 →
      deriv (fun ε : ℝ ↦ discreteAction Ld (fun i ↦ q i + ε • δq i)) 0 +
        (∑ k : Fin N,
          (⟪fdMinus k (q k.castSucc) (q k.succ), δq k.castSucc⟫_ℝ +
            ⟪fdPlus k (q k.castSucc) (q k.succ), δq k.succ⟫_ℝ)) = 0) ↔
      IsDiscreteForcedEulerLagrange Ld fdMinus fdPlus q := by
  rw [← isDiscreteLagrangeDAlembertStationary_iff_eulerLagrange hLd]
  refine forall_congr' fun δq ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hex := hasDerivAt_discreteAction q δq hLd
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.deriv]; ring⟩
  have hval : deriv (fun ε : ℝ ↦ discreteAction Ld (fun i ↦ q i + ε • δq i)) 0 =
      -∑ k : Fin N, (⟪fdMinus k (q k.castSucc) (q k.succ), δq k.castSucc⟫_ℝ +
        ⟪fdPlus k (q k.castSucc) (q k.succ), δq k.succ⟫_ℝ) := by linarith
  rwa [← hex.deriv, hval] at hex

/-- **Momentum-Variable Equivalence (`↔`)**: `q` satisfies `IsDiscreteForcedEulerLagrange` iff
there exists a discrete momentum sequence `p` satisfying `IsLagrangeDAlembertIntegratorStep` on
every panel. -/
theorem isDiscreteForcedEulerLagrange_iff_exists_momenta {n N : ℕ}
    (Ld : Fin N → ConfigSpace n → ConfigSpace n → ℝ)
    (fdMinus fdPlus : Fin N → ConfigSpace n → ConfigSpace n → ConfigSpace n)
    (q : Fin (N + 1) → ConfigSpace n) :
    IsDiscreteForcedEulerLagrange Ld fdMinus fdPlus q ↔
      ∃ p : Fin (N + 1) → ConfigSpace n, ∀ k : Fin N,
        IsLagrangeDAlembertIntegratorStep (Ld k) (fdMinus k) (fdPlus k)
          (q k.castSucc, p k.castSucc) (q k.succ, p k.succ) := by
  let mMinus : Fin N → ConfigSpace n := fun k ↦
    -gradVec (fun x ↦ Ld k x (q k.succ)) (q k.castSucc) - fdMinus k (q k.castSucc) (q k.succ)
  let mPlus : Fin N → ConfigSpace n := fun k ↦
    gradVec (fun y ↦ Ld k (q k.castSucc) y) (q k.succ) + fdPlus k (q k.castSucc) (q k.succ)
  constructor
  · intro hel
    refine ⟨fun i ↦ if hi : i.1 < N then mMinus ⟨i.1, hi⟩
      else if hN : 0 < N then mPlus ⟨N - 1, by omega⟩ else 0, fun j ↦ ?_⟩
    rw [isLagrangeDAlembertIntegratorStep_iff]
    refine ⟨by simp only [Fin.val_castSucc, j.2, ↓reduceDIte, mMinus], ?_⟩
    by_cases hj : j.1 + 1 < N
    · simp only [Fin.val_succ, hj, ↓reduceDIte]; have h0 := hel j hj
      change mMinus ⟨j.1 + 1, hj⟩ = mPlus j; dsimp only [mMinus, mPlus]
      rw [show (⟨j.1 + 1, hj⟩ : Fin N).castSucc = j.succ from Fin.ext rfl]
      apply sub_eq_zero.mp; rw [← neg_zero, ← h0]; abel
    · have hN : 0 < N := by omega
      have hjN : (⟨N - 1, by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
      simp only [Fin.val_succ, hj, ↓reduceDIte, hN, hjN, mPlus]
  · rintro ⟨p, hp⟩ j hj
    let j' : Fin N := ⟨j.1 + 1, hj⟩
    have h1 := (hp j).2; have h2 := (hp j').1
    rw [show j'.castSucc = j.succ from Fin.ext rfl] at h2
    have hzero := sub_eq_zero.mpr (h1.symm.trans h2); abel_nf at hzero ⊢; exact hzero

/-- Composite discrete Lagrangian `L_d(q₀, q₂) = L₁(q₀, qc(q₀, q₂)) + L₂(qc(q₀, q₂), q₂)`. -/
def compDiscreteLagrangian {n : ℕ} (L₁ L₂ : ConfigSpace n → ConfigSpace n → ℝ)
    (qc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₂ : ConfigSpace n) : ℝ :=
  L₁ q₀ (qc (q₀, q₂)) + L₂ (qc (q₀, q₂)) q₂

theorem compDiscreteLagrangian_def {n : ℕ} (L₁ L₂ : ConfigSpace n → ConfigSpace n → ℝ)
    (qc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₂ : ConfigSpace n) :
    compDiscreteLagrangian L₁ L₂ qc q₀ q₂ = L₁ q₀ (qc (q₀, q₂)) + L₂ (qc (q₀, q₂)) q₂ := rfl

/-- Composite right discrete force
$f_d^+(q_0, q_2) = f_2^+(q_c, q_2) + (f_1^+(q_0, q_c) + f_2^-(q_c, q_2)) \cdot
\frac{\partial q_c}{\partial q_2}$. -/
noncomputable def compDiscreteForcePlus {n : ℕ}
    (fd₁Plus fd₂Minus fd₂Plus : ConfigSpace n → ConfigSpace n → ConfigSpace n)
    (qc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₂ : ConfigSpace n) :
    ConfigSpace n :=
  let qm := qc (q₀, q₂)
  fd₂Plus qm q₂ + (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
    ((InnerProductSpace.toDual ℝ (ConfigSpace n) (fd₁Plus q₀ qm + fd₂Minus qm q₂)).comp
      (fderiv ℝ (fun q₂' ↦ qc (q₀, q₂')) q₂))

theorem compDiscreteForcePlus_def {n : ℕ}
    (fd₁Plus fd₂Minus fd₂Plus : ConfigSpace n → ConfigSpace n → ConfigSpace n)
    (qc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₂ : ConfigSpace n) :
    compDiscreteForcePlus fd₁Plus fd₂Minus fd₂Plus qc q₀ q₂ =
      fd₂Plus (qc (q₀, q₂)) q₂ + (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
        ((InnerProductSpace.toDual ℝ (ConfigSpace n)
          (fd₁Plus q₀ (qc (q₀, q₂)) + fd₂Minus (qc (q₀, q₂)) q₂)).comp
          (fderiv ℝ (fun q₂' ↦ qc (q₀, q₂')) q₂)) := rfl

@[simp, grind =] theorem inner_compDiscreteForcePlus {n : ℕ}
    (fd₁Plus fd₂Minus fd₂Plus : ConfigSpace n → ConfigSpace n → ConfigSpace n)
    (qc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₂ v : ConfigSpace n) :
    ⟪compDiscreteForcePlus fd₁Plus fd₂Minus fd₂Plus qc q₀ q₂, v⟫_ℝ =
      ⟪fd₂Plus (qc (q₀, q₂)) q₂, v⟫_ℝ +
        ⟪fd₁Plus q₀ (qc (q₀, q₂)) + fd₂Minus (qc (q₀, q₂)) q₂,
          fderiv ℝ (fun q₂' ↦ qc (q₀, q₂')) q₂ v⟫_ℝ := by
  rw [compDiscreteForcePlus_def, inner_add_left, InnerProductSpace.toDual_symm_apply]; rfl

/-- Composite left discrete force
$f_d^-(q_0, q_2) = f_1^-(q_0, q_c) + (f_1^+(q_0, q_c) + f_2^-(q_c, q_2)) \cdot
\frac{\partial q_c}{\partial q_0}$. -/
noncomputable def compDiscreteForceMinus {n : ℕ}
    (fd₁Minus fd₁Plus fd₂Minus : ConfigSpace n → ConfigSpace n → ConfigSpace n)
    (qc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₂ : ConfigSpace n) :
    ConfigSpace n :=
  let qm := qc (q₀, q₂)
  fd₁Minus q₀ qm + (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
    ((InnerProductSpace.toDual ℝ (ConfigSpace n) (fd₁Plus q₀ qm + fd₂Minus qm q₂)).comp
      (fderiv ℝ (fun q₀' ↦ qc (q₀', q₂)) q₀))

theorem compDiscreteForceMinus_def {n : ℕ}
    (fd₁Minus fd₁Plus fd₂Minus : ConfigSpace n → ConfigSpace n → ConfigSpace n)
    (qc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₂ : ConfigSpace n) :
    compDiscreteForceMinus fd₁Minus fd₁Plus fd₂Minus qc q₀ q₂ =
      fd₁Minus q₀ (qc (q₀, q₂)) + (InnerProductSpace.toDual ℝ (ConfigSpace n)).symm
        ((InnerProductSpace.toDual ℝ (ConfigSpace n)
          (fd₁Plus q₀ (qc (q₀, q₂)) + fd₂Minus (qc (q₀, q₂)) q₂)).comp
          (fderiv ℝ (fun q₀' ↦ qc (q₀', q₂)) q₀)) := rfl

@[simp, grind =] theorem inner_compDiscreteForceMinus {n : ℕ}
    (fd₁Minus fd₁Plus fd₂Minus : ConfigSpace n → ConfigSpace n → ConfigSpace n)
    (qc : ConfigSpace n × ConfigSpace n → ConfigSpace n) (q₀ q₂ v : ConfigSpace n) :
    ⟪compDiscreteForceMinus fd₁Minus fd₁Plus fd₂Minus qc q₀ q₂, v⟫_ℝ =
      ⟪fd₁Minus q₀ (qc (q₀, q₂)), v⟫_ℝ +
        ⟪fd₁Plus q₀ (qc (q₀, q₂)) + fd₂Minus (qc (q₀, q₂)) q₂,
          fderiv ℝ (fun q₀' ↦ qc (q₀', q₂)) q₀ v⟫_ℝ := by
  rw [compDiscreteForceMinus_def, inner_add_left, InnerProductSpace.toDual_symm_apply]; rfl

private lemma inner_gradVec_compDiscreteLagrangian_fst {n : ℕ}
    {L₁ L₂ : ConfigSpace n → ConfigSpace n → ℝ}
    {qc : ConfigSpace n × ConfigSpace n → ConfigSpace n} {q₀ q₂ : ConfigSpace n}
    (hL₁ : DifferentiableAt ℝ (Function.uncurry L₁) (q₀, qc (q₀, q₂)))
    (hL₂ : DifferentiableAt ℝ (Function.uncurry L₂) (qc (q₀, q₂), q₂))
    (hqc : DifferentiableAt ℝ qc (q₀, q₂)) (v : ConfigSpace n) :
    ⟪gradVec (fun q₀' ↦ compDiscreteLagrangian L₁ L₂ qc q₀' q₂) q₀, v⟫_ℝ =
      ⟪gradVec (fun x ↦ L₁ x (qc (q₀, q₂))) q₀, v⟫_ℝ +
        ⟪gradVec (fun y ↦ L₁ q₀ y) (qc (q₀, q₂)) + gradVec (fun x ↦ L₂ x q₂) (qc (q₀, q₂)),
          fderiv ℝ (fun q₀' ↦ qc (q₀', q₂)) q₀ v⟫_ℝ := by
  have hqc1 := hasFDerivAt_comp hqc.hasFDerivAt (hasFDerivAt_prodMk_left q₀ q₂)
  have hid : HasFDerivAt (fun x : ConfigSpace n ↦ x) (ContinuousLinearMap.id ℝ (ConfigSpace n))
      q₀ := hasFDerivAt_id q₀
  have ht1 := hasFDerivAt_comp hL₁.hasFDerivAt (hid.prodMk hqc1)
  have ht2 := hasFDerivAt_comp hL₂.hasFDerivAt (hqc1.prodMk (hasFDerivAt_const q₂ q₀))
  have hsum_f : fderiv ℝ (fun q₀' ↦ compDiscreteLagrangian L₁ L₂ qc q₀' q₂) q₀ = _ :=
    (ht1.add ht2).fderiv
  rw [inner_gradVec_left, hsum_f, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, fderiv_uncurry_split hL₁, fderiv_uncurry_split hL₂,
    ← hqc1.fderiv, inner_zero_right, add_zero, inner_add_left]; ring

private lemma inner_gradVec_compDiscreteLagrangian_snd {n : ℕ}
    {L₁ L₂ : ConfigSpace n → ConfigSpace n → ℝ}
    {qc : ConfigSpace n × ConfigSpace n → ConfigSpace n} {q₀ q₂ : ConfigSpace n}
    (hL₁ : DifferentiableAt ℝ (Function.uncurry L₁) (q₀, qc (q₀, q₂)))
    (hL₂ : DifferentiableAt ℝ (Function.uncurry L₂) (qc (q₀, q₂), q₂))
    (hqc : DifferentiableAt ℝ qc (q₀, q₂)) (v : ConfigSpace n) :
    ⟪gradVec (fun q₂' ↦ compDiscreteLagrangian L₁ L₂ qc q₀ q₂') q₂, v⟫_ℝ =
      ⟪gradVec (fun y ↦ L₂ (qc (q₀, q₂)) y) q₂, v⟫_ℝ +
        ⟪gradVec (fun y ↦ L₁ q₀ y) (qc (q₀, q₂)) + gradVec (fun x ↦ L₂ x q₂) (qc (q₀, q₂)),
          fderiv ℝ (fun q₂' ↦ qc (q₀, q₂')) q₂ v⟫_ℝ := by
  have hqc2 := hasFDerivAt_comp hqc.hasFDerivAt (hasFDerivAt_prodMk_right q₀ q₂)
  have hid : HasFDerivAt (fun x : ConfigSpace n ↦ x) (ContinuousLinearMap.id ℝ (ConfigSpace n))
      q₂ := hasFDerivAt_id q₂
  have ht1 := hasFDerivAt_comp hL₁.hasFDerivAt ((hasFDerivAt_const q₀ q₂).prodMk hqc2)
  have ht2 := hasFDerivAt_comp hL₂.hasFDerivAt (hqc2.prodMk hid)
  have hsum_f : fderiv ℝ (fun q₂' ↦ compDiscreteLagrangian L₁ L₂ qc q₀ q₂') q₂ = _ :=
    (ht1.add ht2).fderiv
  rw [inner_gradVec_left, hsum_f, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, fderiv_uncurry_split hL₁, fderiv_uncurry_split hL₂,
    ← hqc2.fderiv, inner_zero_right, zero_add, inner_add_left]; ring

/-- **Intermediate-Node Condition (Eq. 2.11)**: consecutive `IsLagrangeDAlembertIntegratorStep`
transitions `z₀ ↦ (qc (z₀.1, z₂.1), pc) ↦ z₂` imply the compatibility condition at `qc`. -/
theorem intermediate_condition_of_steps {n : ℕ} {L₁ L₂ : ConfigSpace n → ConfigSpace n → ℝ}
    {fd₁Minus fd₁Plus fd₂Minus fd₂Plus : ConfigSpace n → ConfigSpace n → ConfigSpace n}
    {qc : ConfigSpace n × ConfigSpace n → ConfigSpace n} {z₀ z₂ : PhaseSpace n} {pc : ConfigSpace n}
    (h₁ : IsLagrangeDAlembertIntegratorStep L₁ fd₁Minus fd₁Plus z₀ (qc (z₀.1, z₂.1), pc))
    (h₂ : IsLagrangeDAlembertIntegratorStep L₂ fd₂Minus fd₂Plus (qc (z₀.1, z₂.1), pc) z₂) :
    gradVec (fun y ↦ L₁ z₀.1 y) (qc (z₀.1, z₂.1)) +
      gradVec (fun x ↦ L₂ x z₂.1) (qc (z₀.1, z₂.1)) +
      fd₁Plus z₀.1 (qc (z₀.1, z₂.1)) + fd₂Minus (qc (z₀.1, z₂.1)) z₂.1 = 0 := by
  have hzero := sub_eq_zero.mpr (h₁.2.symm.trans h₂.1); abel_nf at hzero ⊢; exact hzero

/-- **Composition Equivalence for Lagrange-d'Alembert Integrators (Eqs. 2.10–2.11, `↔`)**:
under Eq. (2.11) at `(z₀.1, z₂.1)`, `z₀ ↦ z₂` satisfies the composite
`IsLagrangeDAlembertIntegratorStep` iff there exists `pc` satisfying both component steps. -/
theorem isLagrangeDAlembertIntegratorStep_comp_iff {n : ℕ}
    {L₁ L₂ : ConfigSpace n → ConfigSpace n → ℝ}
    {fd₁Minus fd₁Plus fd₂Minus fd₂Plus : ConfigSpace n → ConfigSpace n → ConfigSpace n}
    {qc : ConfigSpace n × ConfigSpace n → ConfigSpace n} {z₀ z₂ : PhaseSpace n}
    (hL₁ : DifferentiableAt ℝ (Function.uncurry L₁) (z₀.1, qc (z₀.1, z₂.1)))
    (hL₂ : DifferentiableAt ℝ (Function.uncurry L₂) (qc (z₀.1, z₂.1), z₂.1))
    (hqc : DifferentiableAt ℝ qc (z₀.1, z₂.1))
    (hcond : gradVec (fun y ↦ L₁ z₀.1 y) (qc (z₀.1, z₂.1)) +
      gradVec (fun x ↦ L₂ x z₂.1) (qc (z₀.1, z₂.1)) +
      fd₁Plus z₀.1 (qc (z₀.1, z₂.1)) + fd₂Minus (qc (z₀.1, z₂.1)) z₂.1 = 0) :
    IsLagrangeDAlembertIntegratorStep (compDiscreteLagrangian L₁ L₂ qc)
      (compDiscreteForceMinus fd₁Minus fd₁Plus fd₂Minus qc)
      (compDiscreteForcePlus fd₁Plus fd₂Minus fd₂Plus qc) z₀ z₂ ↔
      ∃ pc : ConfigSpace n,
        IsLagrangeDAlembertIntegratorStep L₁ fd₁Minus fd₁Plus z₀ (qc (z₀.1, z₂.1), pc) ∧
        IsLagrangeDAlembertIntegratorStep L₂ fd₂Minus fd₂Plus (qc (z₀.1, z₂.1), pc) z₂ := by
  have hsum_neg : gradVec (fun y ↦ L₁ z₀.1 y) (qc (z₀.1, z₂.1)) +
      gradVec (fun x ↦ L₂ x z₂.1) (qc (z₀.1, z₂.1)) =
      -(fd₁Plus z₀.1 (qc (z₀.1, z₂.1)) + fd₂Minus (qc (z₀.1, z₂.1)) z₂.1) :=
    eq_neg_of_add_eq_zero_left (by rw [← hcond]; abel)
  have hleft_id : -gradVec (fun q ↦ compDiscreteLagrangian L₁ L₂ qc q z₂.1) z₀.1 -
      compDiscreteForceMinus fd₁Minus fd₁Plus fd₂Minus qc z₀.1 z₂.1 =
      -gradVec (fun q ↦ L₁ q (qc (z₀.1, z₂.1))) z₀.1 - fd₁Minus z₀.1 (qc (z₀.1, z₂.1)) := by
    apply ext_inner_right ℝ; intro v
    rw [inner_sub_left, inner_neg_left, inner_compDiscreteForceMinus,
      inner_gradVec_compDiscreteLagrangian_fst hL₁ hL₂ hqc v, hsum_neg, inner_neg_left,
      inner_sub_left, inner_neg_left]; ring
  have hright_id : gradVec (fun q ↦ compDiscreteLagrangian L₁ L₂ qc z₀.1 q) z₂.1 +
      compDiscreteForcePlus fd₁Plus fd₂Minus fd₂Plus qc z₀.1 z₂.1 =
      gradVec (fun q ↦ L₂ (qc (z₀.1, z₂.1)) q) z₂.1 + fd₂Plus (qc (z₀.1, z₂.1)) z₂.1 := by
    apply ext_inner_right ℝ; intro v
    rw [inner_add_left, inner_compDiscreteForcePlus,
      inner_gradVec_compDiscreteLagrangian_snd hL₁ hL₂ hqc v, hsum_neg, inner_neg_left,
      inner_add_left, inner_add_left]; ring
  constructor
  · rintro ⟨hp₀, hp₂⟩
    refine ⟨gradVec (fun y ↦ L₁ z₀.1 y) (qc (z₀.1, z₂.1)) + fd₁Plus z₀.1 (qc (z₀.1, z₂.1)),
      ⟨by rwa [hleft_id] at hp₀, rfl⟩, ⟨?_, by rwa [hright_id] at hp₂⟩⟩
    dsimp; apply sub_eq_zero.mp; rw [← hcond]; abel
  · rintro ⟨pc, ⟨hp₀, _⟩, ⟨_, hp₂⟩⟩; exact ⟨by rwa [hleft_id], by rwa [hright_id]⟩

/-- **Composition of Lagrange-d'Alembert Integrators (Eqs. 2.10–2.11)**: composing two consecutive
`IsLagrangeDAlembertIntegratorStep` transitions along `qc` yields an
`IsLagrangeDAlembertIntegratorStep` for `compDiscreteLagrangian` and composite discrete forces. -/
theorem isLagrangeDAlembertIntegratorStep_comp {n : ℕ} {L₁ L₂ : ConfigSpace n → ConfigSpace n → ℝ}
    {fd₁Minus fd₁Plus fd₂Minus fd₂Plus : ConfigSpace n → ConfigSpace n → ConfigSpace n}
    {qc : ConfigSpace n × ConfigSpace n → ConfigSpace n} {z₀ z₂ : PhaseSpace n} {pc : ConfigSpace n}
    (hL₁ : DifferentiableAt ℝ (Function.uncurry L₁) (z₀.1, qc (z₀.1, z₂.1)))
    (hL₂ : DifferentiableAt ℝ (Function.uncurry L₂) (qc (z₀.1, z₂.1), z₂.1))
    (hqc : DifferentiableAt ℝ qc (z₀.1, z₂.1))
    (h₁ : IsLagrangeDAlembertIntegratorStep L₁ fd₁Minus fd₁Plus z₀ (qc (z₀.1, z₂.1), pc))
    (h₂ : IsLagrangeDAlembertIntegratorStep L₂ fd₂Minus fd₂Plus (qc (z₀.1, z₂.1), pc) z₂) :
    IsLagrangeDAlembertIntegratorStep (compDiscreteLagrangian L₁ L₂ qc)
      (compDiscreteForceMinus fd₁Minus fd₁Plus fd₂Minus qc)
      (compDiscreteForcePlus fd₁Plus fd₂Minus fd₂Plus qc) z₀ z₂ :=
  (isLagrangeDAlembertIntegratorStep_comp_iff hL₁ hL₂ hqc
    (intermediate_condition_of_steps h₁ h₂)).mpr ⟨pc, h₁, h₂⟩

/-- For quadratic kinetic energy $T(p) = \frac{1}{2}\|p\|^2$, any potential `U` differentiable at
`z₁.1`, and any force `f`, `ldeMap (fun p ↦ (1 / 2) * ‖p‖ ^ 2) U f` is an exact
`IsLagrangeDAlembertIntegratorStep`. -/
theorem isLagrangeDAlembertIntegratorStep_iff_ldeMap_quadratic {n : ℕ}
    {U : ConfigSpace n → ℝ} (f : PhaseSpace n → ConfigSpace n) {z₀ z₁ : PhaseSpace n}
    (hU : DifferentiableAt ℝ U z₁.1) :
    IsLagrangeDAlembertIntegratorStep (fun q₀ q₁ ↦ (1 / 2 : ℝ) * ‖q₁ - q₀‖ ^ 2 - U q₁)
      0 (fun q₀ q₁ ↦ f (q₁, q₁ - q₀)) z₀ z₁ ↔
      z₁ = ldeMap (fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) U f z₀ := by
  have hnorm_d : ∀ y : ConfigSpace n,
      DifferentiableAt ℝ (fun w : ConfigSpace n ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) y :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).differentiable one_ne_zero
  have hgrad1 : gradVec (fun q ↦ (1 / 2 : ℝ) * ‖z₁.1 - q‖ ^ 2 - U z₁.1) z₀.1 = z₀.1 - z₁.1 := by
    have hsub := (hasFDerivAt_const z₁.1 z₀.1).sub (hasFDerivAt_id (𝕜 := ℝ) z₀.1)
    have hd := (hasFDerivAt_comp (hnorm_d (z₁.1 - z₀.1)).hasFDerivAt hsub).sub
      (hasFDerivAt_const (U z₁.1) z₀.1)
    have hdf : fderiv ℝ (fun q : ConfigSpace n ↦ (1 / 2 : ℝ) * ‖z₁.1 - q‖ ^ 2 - U z₁.1) z₀.1 = _ :=
      hd.fderiv
    apply ext_inner_right ℝ; intro v
    rw [inner_gradVec_left, hdf, sub_apply, ContinuousLinearMap.comp_apply, sub_apply,
      zero_apply, zero_apply, ContinuousLinearMap.id_apply, zero_sub, sub_zero, map_neg,
      ← inner_gradVec_left, gradVec_half_norm_sq, ← inner_neg_left, neg_sub]
  have hgrad2 : gradVec (fun q ↦ (1 / 2 : ℝ) * ‖q - z₀.1‖ ^ 2 - U q) z₁.1 =
      (z₁.1 - z₀.1) - gradVec U z₁.1 := by
    have hsub := (hasFDerivAt_id (𝕜 := ℝ) z₁.1).sub (hasFDerivAt_const z₀.1 z₁.1)
    have hd := hasFDerivAt_comp (hnorm_d (z₁.1 - z₀.1)).hasFDerivAt hsub
    have hdf : fderiv ℝ (fun q : ConfigSpace n ↦ (1 / 2 : ℝ) * ‖q - z₀.1‖ ^ 2) z₁.1 = _ :=
      hd.fderiv
    have hdd : DifferentiableAt ℝ (fun q : ConfigSpace n ↦ (1 / 2 : ℝ) * ‖q - z₀.1‖ ^ 2) z₁.1 :=
      hd.differentiableAt
    rw [gradVec_sub hdd hU]; congr 1; apply ext_inner_right ℝ; intro v
    rw [inner_gradVec_left, hdf, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.id_apply, zero_apply, sub_zero, ← inner_gradVec_left,
      gradVec_half_norm_sq]
  rw [isLagrangeDAlembertIntegratorStep_iff, hgrad1, hgrad2, Pi.zero_apply, Pi.zero_apply,
    sub_zero, neg_sub, Prod.ext_iff, ldeMap_fst, ldeMap_snd, gradVec_half_norm_sq]
  refine ⟨fun ⟨hp₀, hp₁⟩ ↦ ?_, fun ⟨hq₁, hp₁⟩ ↦ ?_⟩
  · have hq₁ : z₁.1 = z₀.1 + z₀.2 := by rw [hp₀]; abel
    exact ⟨hq₁, by rw [hp₁, ← hp₀, hq₁]⟩
  · have hp₀ : z₀.2 = z₁.1 - z₀.1 := by rw [hq₁]; abel
    exact ⟨hp₀, by rw [hp₁, ← hq₁, hp₀]⟩
end DiscreteLagrangeDAlembert

end Papers.arxiv_2608_19688
end
end
