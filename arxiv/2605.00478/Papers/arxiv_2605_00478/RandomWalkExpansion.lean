module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kaminaga, "Strong-disorder
   expansion of the root-averaged density of states for the Anderson model on the Bethe
   lattice", arXiv:2605.00478 (v1), https://arxiv.org/abs/2605.00478v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00478.BetheWalks
public import Papers.arxiv_2605_00478.Model
public import Papers.arxiv_2605_00478.SingleSiteContinuation

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Random Walk Expansion and Coefficient Functions

This module formalizes Section 3 (`\label{sec:randomwalkexpansion}`, lines 487–757) of Masahiro
Kaminaga, *Strong-disorder expansion of the root-averaged density of states for the Anderson
model on the Bethe lattice* (`arXiv:2605.00478v1`), proving all results under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_00478.norm_adjacencyOp_mul_diagResolventInvOp_le`,
  `Papers.arxiv_2605_00478.norm_adjacencyOp_mul_diagResolventInvOp_lt_one`,
  `Papers.arxiv_2605_00478.hasSum_andersonResolventOp_neumann`,
  `Papers.arxiv_2605_00478.andersonResolventOp_eq_tsum_neumann`: operator-norm bound
  $\|A D_{\lambda,\omega}(z)^{-1}\| \le (q + 1) / \mathrm{Im}\, z < 1$ and norm-convergent
  Neumann series expansion of $(H_{\lambda,\omega} - z)^{-1}$ for $\mathrm{Im}\, z > q + 1$.
* `Papers.arxiv_2605_00478.inner_deltaVertex_neumannTerm_deltaVertex`,
  `Papers.arxiv_2605_00478.diagGreen_eq_tsum_closedWalk`,
  `Papers.arxiv_2605_00478.summable_norm_closedWalk_series`: matrix element expansion in terms
  of closed walks $\Gamma_n(0, 0)$, the walk expansion of $G_{\lambda,\omega}(0,0;z)$, and its
  uniformly summable majorant $\sum_{n=0}^\infty (q + 1)^n / (\mathrm{Im}\, z)^{n+1}$.
* `Papers.arxiv_2605_00478.prod_vert_eq_prod_visitedVertices`,
  `Papers.arxiv_2605_00478.integral_prod_walk_weight`,
  `Papers.arxiv_2605_00478.walkCoeff`,
  `Papers.arxiv_2605_00478.avgDiagResolvent_eq_tsum_walkCoeff`: factorization of walk weights by
  occupation numbers under `IsBetheIIDPotential`, definition of the coefficient functions
  $M_n(\zeta)$, and the scaled series $m_\lambda(\lambda\zeta) = \sum_{n=0}^\infty \lambda^{-n-1}
  M_n(\zeta)$ for $\mathrm{Im}\, \zeta > (q + 1)/\lambda$.
* `Papers.arxiv_2605_00478.walkCoeff_of_odd`, `Papers.arxiv_2605_00478.walkCoeff_zero`,
  `Papers.arxiv_2605_00478.walkCoeff_two`, `Papers.arxiv_2605_00478.walkCoeff_four`,
  `Papers.arxiv_2605_00478.profileWalkCount`,
  `Papers.arxiv_2605_00478.walkCoeff_monomial_expansion`: vanishing of odd coefficients $M_n$
  for odd $n$, explicit formulas for $M_0, M_2, M_4$, and the monomial expansion of $M_n(\zeta)$
  for even $n$ in terms of occupation-profile walk counts.

## Source correspondence

* `BetheLatticeDSarXiv.tex` (`arXiv:2605.00478v1`):
  * Equation `\label{eq:resolvent-neumann}` (lines 511–524):
    `norm_adjacencyOp_mul_diagResolventInvOp_le`,
    `norm_adjacencyOp_mul_diagResolventInvOp_lt_one`,
    `hasSum_andersonResolventOp_neumann`, `andersonResolventOp_eq_tsum_neumann`.
  * Equation `\label{eq:path-expansion-z}` (lines 526–619):
    `inner_deltaVertex_neumannTerm_deltaVertex`, `diagGreen_eq_tsum_closedWalk`,
    `summable_norm_closedWalk_series`.
  * Equations `\label{eq:averaged-walk-weight}`, `\label{eq:Mn-def}`
    (lines 621–662): `prod_vert_eq_prod_visitedVertices`, `integral_prod_walk_weight`,
    `walkCoeff`, `avgDiagResolvent_eq_tsum_walkCoeff`.
  * Lemma `\label{lem:odd-vanish}` (lines 666–679): `walkCoeff_of_odd`.
  * Lemma `\label{lem:low-coefficients}` (lines 683–724): `walkCoeff_zero`, `walkCoeff_two`,
    `walkCoeff_four`.
  * Lemma `\label{lem:coefficient-structure}` (lines 729–757): `profileWalkCount`,
    `validOccupationProfiles`, `walkCoeff_monomial_expansion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_00478

open scoped InnerProductSpace Topology
open MeasureTheory Set Filter SimpleGraph

/-! ### Operator-norm Neumann series (`eq:resolvent-neumann`) -/

section NeumannSeries

/-- Operator-norm bound $\|A D_{\lambda,\omega}(z)^{-1}\| \le (q + 1) / \mathrm{Im}\, z$ for
$\mathrm{Im}\, z > 0$. -/
theorem norm_adjacencyOp_mul_diagResolventInvOp_le (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    ‖adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz‖ ≤ (q + 1 : ℝ) / z.im := by
  calc
    ‖adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz‖
        ≤ ‖adjacencyOp q‖ * ‖diagResolventInvOp q ω lam ω₀ z hz‖ := norm_mul_le _ _
    _ ≤ (q + 1 : ℝ) * (z.im)⁻¹ :=
          mul_le_mul (norm_adjacencyOp_le q) (norm_diagResolventInvOp_le q ω lam ω₀ hz)
            (norm_nonneg _) (by positivity)
    _ = (q + 1 : ℝ) / z.im := div_eq_mul_inv _ _

/-- For $\mathrm{Im}\, z > q + 1$, the perturbation operator satisfies
$\|A D_{\lambda,\omega}(z)^{-1}\| < 1$. -/
theorem norm_adjacencyOp_mul_diagResolventInvOp_lt_one (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im)
    (hz_gt : (q + 1 : ℝ) < z.im) :
    ‖adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz‖ < 1 :=
  (norm_adjacencyOp_mul_diagResolventInvOp_le q ω lam ω₀ hz).trans_lt ((div_lt_one hz).mpr hz_gt)

private lemma hasSum_neg_pow_of_norm_lt_one {R : Type*} [NormedRing R] [CompleteSpace R]
    {x : R} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ (-x) ^ n) (Ring.inverse (1 + x)) := by
  have hneg : ‖-x‖ < 1 := by rwa [norm_neg]
  have hgeom : HasSum (fun n : ℕ ↦ (-x) ^ n) (Ring.inverse (1 - (-x))) :=
    hasSum_geom_series_inverse (-x) hneg
  have h1x : 1 - (-x) = 1 + x := sub_neg_eq_add 1 x
  rwa [← h1x]

private lemma isUnit_one_add_of_norm_lt_one {R : Type*} [NormedRing R] [CompleteSpace R]
    {x : R} (hx : ‖x‖ < 1) : IsUnit (1 + x) := by
  have hneg : ‖-x‖ < 1 := by rwa [norm_neg]
  have h1x : 1 - (-x) = 1 + x := sub_neg_eq_add 1 x
  rw [← h1x]
  exact isUnit_one_sub_of_norm_lt_one hneg

private lemma ring_inverse_mul_of_isUnit {R : Type*} [Ring R] {a b : R}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse b * Ring.inverse a := by
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨v, rfl⟩
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
    Units.val_mul]

/-- Norm-convergent Neumann `HasSum` representation of $(H_{\lambda,\omega} - z)^{-1}$ for
$\mathrm{Im}\, z > q + 1$. -/
theorem hasSum_andersonResolventOp_neumann (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B)
    (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) (hz_gt : (q + 1 : ℝ) < z.im) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℂ) ^ n •
        (diagResolventInvOp q ω lam ω₀ z hz *
          (adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz) ^ n))
      (andersonResolventOp q ω hω_bdd lam ω₀ z) := by
  let X : BetheL2 q →L[ℂ] BetheL2 q := adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz
  let Dinv : BetheL2 q →L[ℂ] BetheL2 q := diagResolventInvOp q ω lam ω₀ z hz
  let D : BetheL2 q →L[ℂ] BetheL2 q :=
    (lam : ℂ) • potentialOp q ω hω_bdd ω₀ - z • (1 : BetheL2 q →L[ℂ] BetheL2 q)
  have hX : ‖X‖ < 1 := norm_adjacencyOp_mul_diagResolventInvOp_lt_one q ω lam ω₀ hz hz_gt
  have hgeom : HasSum (fun n : ℕ ↦ (-X) ^ n) (Ring.inverse (1 + X)) :=
    hasSum_neg_pow_of_norm_lt_one hX
  have hleft_mul : HasSum (fun n : ℕ ↦ Dinv * (-X) ^ n) (Dinv * Ring.inverse (1 + X)) :=
    (ContinuousLinearMap.mul ℂ (BetheL2 q →L[ℂ] BetheL2 q) Dinv).hasSum hgeom
  have hterm : (fun n : ℕ ↦ Dinv * (-X) ^ n) =
      (fun n : ℕ ↦ (-1 : ℂ) ^ n • (Dinv * X ^ n)) := by
    ext n
    rw [← neg_one_smul ℂ X, smul_pow, mul_smul_comm]
  have hD_unit : IsUnit D :=
    ⟨⟨D, Dinv, diagOp_mul_diagResolventInvOp q ω hω_bdd lam ω₀ hz,
      diagResolventInvOp_mul_diagOp q ω hω_bdd lam ω₀ hz⟩, rfl⟩
  have hD_inv : Ring.inverse D = Dinv := by
    have hspec : (⟨D, Dinv, diagOp_mul_diagResolventInvOp q ω hω_bdd lam ω₀ hz,
        diagResolventInvOp_mul_diagOp q ω hω_bdd lam ω₀ hz⟩ : (BetheL2 q →L[ℂ] BetheL2 q)ˣ) =
        hD_unit.unit := Units.ext rfl
    rw [← hD_unit.unit_spec, Ring.inverse_unit, ← hspec]
    rfl
  have hres_eq : andersonResolventOp q ω hω_bdd lam ω₀ z = Dinv * Ring.inverse (1 + X) := by
    rw [andersonResolventOp_def, andersonOp_sub_smul_eq q ω hω_bdd lam ω₀ hz,
      ring_inverse_mul_of_isUnit (isUnit_one_add_of_norm_lt_one hX) hD_unit, hD_inv]
  rwa [hterm, ← hres_eq] at hleft_mul

/-- Operator-norm Neumann series identity:
$(H_{\lambda,\omega} - z)^{-1} = \sum_{n=0}^\infty (-1)^n D_{\lambda,\omega}(z)^{-1}
(A D_{\lambda,\omega}(z)^{-1})^n$ for $\mathrm{Im}\, z > q + 1$. -/
theorem andersonResolventOp_eq_tsum_neumann (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B)
    (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) (hz_gt : (q + 1 : ℝ) < z.im) :
    andersonResolventOp q ω hω_bdd lam ω₀ z =
      ∑' n : ℕ, (-1 : ℂ) ^ n •
        (diagResolventInvOp q ω lam ω₀ z hz *
          (adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz) ^ n) :=
  (hasSum_andersonResolventOp_neumann q ω hω_bdd lam ω₀ hz hz_gt).tsum_eq.symm

end NeumannSeries

/-! ### Matrix element walk expansion (`eq:path-expansion-z`) -/

section MatrixElementWalkExpansion

private abbrev WalkToRoot (q : ℕ) (u : BetheVertex q) (n : ℕ) : Type :=
  {p : (betheGraph q).Walk u (betheRoot q) // p.length = n}

private def walkToRootSuccEquiv (q n : ℕ) (u : BetheVertex q) :
    WalkToRoot q u (n + 1) ≃
      Σ w : {w : BetheVertex q // (betheGraph q).Adj u w}, WalkToRoot q w.1 n where
  toFun := fun ⟨p, hp⟩ ↦ by
    cases p with
    | nil => simp only [Walk.length_nil] at hp; omega
    | cons hadj q' => exact ⟨⟨_, hadj⟩, ⟨q', by simp only [Walk.length_cons] at hp; omega⟩⟩
  invFun
    | ⟨⟨_, hadj⟩, ⟨q', hq'⟩⟩ =>
      ⟨Walk.cons hadj q', by simp only [Walk.length_cons, hq']⟩
  left_inv := by
    rintro ⟨p, hp⟩
    cases p with
    | nil => simp only [Walk.length_nil] at hp; omega
    | cons hadj q' => rfl
  right_inv := by
    rintro ⟨⟨w, hadj⟩, ⟨q', hq'⟩⟩
    rfl

@[instance_reducible]
private def fintypeWalkToRoot (q : ℕ) : (n : ℕ) → (u : BetheVertex q) → Fintype (WalkToRoot q u n)
  | 0, u =>
    Fintype.ofEquiv (PLift (u = betheRoot q))
      { toFun := fun ⟨h⟩ ↦ ⟨h ▸ Walk.nil, by cases h; rfl⟩
        invFun := fun ⟨p, hp⟩ ↦ by
          cases p with
          | nil => exact ⟨rfl⟩
          | cons _ _ => simp only [Walk.length_cons] at hp; omega
        left_inv := by
          rintro ⟨rfl⟩
          rfl
        right_inv := by
          rintro ⟨p, hp⟩
          cases p with
          | nil => rfl
          | cons _ _ => simp only [Walk.length_cons] at hp; omega }
  | n + 1, u => by
    let _ : Fintype {w : BetheVertex q // (betheGraph q).Adj u w} := adjVertexFintype q u
    let _ : ∀ w : {w : BetheVertex q // (betheGraph q).Adj u w}, Fintype (WalkToRoot q w.1 n) :=
      fun w ↦ fintypeWalkToRoot q n w.1
    exact Fintype.ofEquiv
      (Σ w : {w : BetheVertex q // (betheGraph q).Adj u w}, WalkToRoot q w.1 n)
      (walkToRootSuccEquiv q n u).symm

private lemma inner_deltaVertex_diagResolventInvOp_mul (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im)
    (T : BetheL2 q →L[ℂ] BetheL2 q) (u v : BetheVertex q) :
    ⟪deltaVertex q u,
      (diagResolventInvOp q ω lam ω₀ z hz * T) (deltaVertex q v)⟫_ℂ =
      ((lam : ℂ) * (ω u ω₀ : ℂ) - z)⁻¹ *
        ⟪deltaVertex q u, T (deltaVertex q v)⟫_ℂ := by
  change ⟪deltaVertex q u, diagResolventInvOp q ω lam ω₀ z hz (T (deltaVertex q v))⟫_ℂ = _
  rw [inner_deltaVertex_apply, diagResolventInvOp_apply, inner_deltaVertex_apply]

private lemma inner_deltaVertex_adjacencyOp_mul (q : ℕ)
    (T : BetheL2 q →L[ℂ] BetheL2 q) (u v : BetheVertex q) :
    ⟪deltaVertex q u, (adjacencyOp q * T) (deltaVertex q v)⟫_ℂ =
      ∑ w ∈ (betheGraph q).neighborFinset u, ⟪deltaVertex q w, T (deltaVertex q v)⟫_ℂ := by
  change ⟪deltaVertex q u, adjacencyOp q (T (deltaVertex q v))⟫_ℂ = _
  rw [inner_deltaVertex_apply, adjacencyOp_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [inner_deltaVertex_apply]

private lemma inner_deltaVertex_neumannTerm_walkToRoot (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) :
    ∀ (n : ℕ) (u : BetheVertex q),
      ⟪deltaVertex q u,
        (diagResolventInvOp q ω lam ω₀ z hz *
          (adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz) ^ n)
          (deltaVertex q (betheRoot q))⟫_ℂ =
        @Finset.sum (WalkToRoot q u n) ℂ _
          (@Finset.univ (WalkToRoot q u n) (fintypeWalkToRoot q n u))
          (fun p ↦ ∏ j : Fin (n + 1), ((lam : ℂ) * (ω (p.val.getVert j.val) ω₀ : ℂ) - z)⁻¹)
  | 0, u => by
    let _ : Fintype (WalkToRoot q u 0) := fintypeWalkToRoot q 0 u
    simp only [pow_zero, mul_one, inner_deltaVertex_diagResolventInvOp_deltaVertex]
    by_cases hu : u = betheRoot q
    · subst hu
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
      have huniv : (Finset.univ : Finset (WalkToRoot q (betheRoot q) 0)) =
          {⟨Walk.nil, rfl⟩} := by
        ext ⟨p, hp⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        cases p with
        | nil => rfl
        | cons _ _ => simp only [Walk.length_cons] at hp; omega
      rw [huniv, Finset.sum_singleton, Fin.prod_univ_one]
      rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hu h))]
      have hemp : IsEmpty (WalkToRoot q u 0) := by
        refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
        cases p with
        | nil => exact hu rfl
        | cons _ _ => simp only [Walk.length_cons] at hp; omega
      rw [Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, u => by
    let _ : Fintype (WalkToRoot q u (n + 1)) := fintypeWalkToRoot q (n + 1) u
    let _ : Fintype {w : BetheVertex q // (betheGraph q).Adj u w} := adjVertexFintype q u
    let _ : ∀ w : {w : BetheVertex q // (betheGraph q).Adj u w}, Fintype (WalkToRoot q w.1 n) :=
      fun w ↦ fintypeWalkToRoot q n w.1
    simp only [pow_succ', mul_assoc]
    rw [inner_deltaVertex_diagResolventInvOp_mul q ω lam ω₀ hz,
      inner_deltaVertex_adjacencyOp_mul]
    have hsum_adj :
        ∑ w ∈ (betheGraph q).neighborFinset u,
          ⟪deltaVertex q w,
            (diagResolventInvOp q ω lam ω₀ z hz *
              (adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz) ^ n)
              (deltaVertex q (betheRoot q))⟫_ℂ =
        ∑ w : {w : BetheVertex q // (betheGraph q).Adj u w},
          ⟪deltaVertex q w.1,
            (diagResolventInvOp q ω lam ω₀ z hz *
              (adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz) ^ n)
              (deltaVertex q (betheRoot q))⟫_ℂ := by
      refine Finset.sum_bij (fun w hw ↦ ⟨w, (mem_neighborFinset ..).mp hw⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun w _ ↦ ⟨w.1, (mem_neighborFinset ..).mpr w.2, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_adj]
    simp_rw [inner_deltaVertex_neumannTerm_walkToRoot q ω lam ω₀ hz n, Finset.mul_sum]
    rw [← Fintype.sum_sigma
      (f := fun p : Σ w : {w : BetheVertex q // (betheGraph q).Adj u w}, WalkToRoot q w.1 n ↦
        ((lam : ℂ) * (ω u ω₀ : ℂ) - z)⁻¹ *
          ∏ j : Fin (n + 1), ((lam : ℂ) * (ω (p.2.val.getVert j.val) ω₀ : ℂ) - z)⁻¹)]
    refine Fintype.sum_equiv (walkToRootSuccEquiv q n u).symm _ _ fun ⟨⟨w, hadj⟩, ⟨q', hq'⟩⟩ ↦ ?_
    simp only [walkToRootSuccEquiv, Equiv.coe_fn_symm_mk]
    symm
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Walk.getVert_zero, Fin.val_succ, Walk.getVert_cons_succ]

/-- Matrix element of the $n$-th Neumann term at the root:
$\langle \delta_0, D_{\lambda,\omega}(z)^{-1}(A D_{\lambda,\omega}(z)^{-1})^n \delta_0 \rangle =
\sum_{\gamma \in \Gamma_n(0, 0)} \prod_{j=0}^n (\lambda\omega_{x_j} - z)^{-1}$. -/
theorem inner_deltaVertex_neumannTerm_deltaVertex (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) (n : ℕ) :
    ⟪deltaVertex q (betheRoot q),
      (diagResolventInvOp q ω lam ω₀ z hz *
        (adjacencyOp q * diagResolventInvOp q ω lam ω₀ z hz) ^ n)
        (deltaVertex q (betheRoot q))⟫_ℂ =
      ∑ γ : ClosedWalk q n, ∏ j : Fin (n + 1), ((lam : ℂ) * (ω (γ.vert j) ω₀ : ℂ) - z)⁻¹ := by
  rw [inner_deltaVertex_neumannTerm_walkToRoot q ω lam ω₀ hz n (betheRoot q)]
  refine Finset.sum_congr (Finset.ext fun _ ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_univ]

/-- Walk expansion of the diagonal Green function:
$G_{\lambda,\omega}(0,0;z) = \sum_{n=0}^\infty (-1)^n \sum_{\gamma \in \Gamma_n(0, 0)}
\prod_{j=0}^n (\lambda\omega_{x_j} - z)^{-1}$ for $\mathrm{Im}\, z > q + 1$. -/
theorem diagGreen_eq_tsum_closedWalk (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B)
    (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) (hz_gt : (q + 1 : ℝ) < z.im) :
    diagGreen q ω hω_bdd lam ω₀ z =
      ∑' n : ℕ, (-1 : ℂ) ^ n *
        ∑ γ : ClosedWalk q n, ∏ j : Fin (n + 1), ((lam : ℂ) * (ω (γ.vert j) ω₀ : ℂ) - z)⁻¹ := by
  let L : (BetheL2 q →L[ℂ] BetheL2 q) →L[ℂ] ℂ :=
    (innerSL ℂ (deltaVertex q (betheRoot q))).comp
      (ContinuousLinearMap.apply ℂ (BetheL2 q) (deltaVertex q (betheRoot q)))
  have hsum := L.hasSum (hasSum_andersonResolventOp_neumann q ω hω_bdd lam ω₀ hz hz_gt)
  rw [diagGreen_def]
  change L (andersonResolventOp q ω hω_bdd lam ω₀ z) = _
  rw [← hsum.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  exact inner_deltaVertex_neumannTerm_deltaVertex q ω lam ω₀ hz n

private lemma prod_norm_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ∏ i ∈ s, ‖f i‖ ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hC

/-- Uniform norm bound on the $n$-th walk expansion term independent of $\omega_0$:
$\left|(-1)^n \sum_{\gamma \in \Gamma_n(0, 0)} \prod_{j=0}^n (\lambda\omega_{x_j} - z)^{-1}\right|
\le \frac{(q + 1)^n}{(\mathrm{Im}\, z)^{n+1}}$. -/
theorem norm_closedWalk_series_term_le (q : ℕ) {Ω : Type*}
    (ω : BetheVertex q → Ω → ℝ) (lam : ℝ) (ω₀ : Ω) {z : ℂ} (hz : 0 < z.im) (n : ℕ) :
    ‖(-1 : ℂ) ^ n *
      ∑ γ : ClosedWalk q n, ∏ j : Fin (n + 1), ((lam : ℂ) * (ω (γ.vert j) ω₀ : ℂ) - z)⁻¹‖ ≤
      (q + 1 : ℝ) ^ n / (z.im) ^ (n + 1) := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    ‖∑ γ : ClosedWalk q n, ∏ j : Fin (n + 1), ((lam : ℂ) * (ω (γ.vert j) ω₀ : ℂ) - z)⁻¹‖
        ≤ ∑ _γ : ClosedWalk q n, ((z.im)⁻¹) ^ (n + 1) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
          calc
            ‖∏ j : Fin (n + 1), ((lam : ℂ) * (ω (γ.vert j) ω₀ : ℂ) - z)⁻¹‖
                = ∏ j : Fin (n + 1), ‖((lam : ℂ) * (ω (γ.vert j) ω₀ : ℂ) - z)⁻¹‖ :=
                  norm_prod _ _
            _ ≤ ((z.im)⁻¹) ^ (Finset.univ : Finset (Fin (n + 1))).card :=
                  prod_norm_le_pow _ _ (inv_nonneg.mpr hz.le) fun j _ ↦
                    norm_diagResolvent_entry_le lam (ω (γ.vert j) ω₀) hz
            _ = ((z.im)⁻¹) ^ (n + 1) := by simp
    _ = (Fintype.card (ClosedWalk q n) : ℝ) * ((z.im)⁻¹) ^ (n + 1) := by
          simp [Finset.sum_const]
    _ ≤ (q + 1 : ℝ) ^ n * ((z.im)⁻¹) ^ (n + 1) := by
          have hcard : (Fintype.card (ClosedWalk q n) : ℝ) ≤ (q + 1 : ℝ) ^ n := by
            exact_mod_cast card_closedWalk_le q n
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (q + 1 : ℝ) ^ n / (z.im) ^ (n + 1) := by
          rw [inv_pow, div_eq_mul_inv]

/-- Summability of the uniform majorant
$\sum_{n=0}^\infty \frac{(q + 1)^n}{(\mathrm{Im}\, z)^{n+1}}$ for $\mathrm{Im}\, z > q + 1$. -/
theorem summable_norm_closedWalk_series (q : ℕ) {z : ℂ} (hz : 0 < z.im)
    (hz_gt : (q + 1 : ℝ) < z.im) :
    Summable (fun n : ℕ ↦ (q + 1 : ℝ) ^ n / (z.im) ^ (n + 1)) := by
  have hr_nonneg : 0 ≤ (q + 1 : ℝ) / z.im := by positivity
  have hr_lt_one : (q + 1 : ℝ) / z.im < 1 := (div_lt_one hz).mpr hz_gt
  have hgeom : Summable (fun n : ℕ ↦ (z.im)⁻¹ * ((q + 1 : ℝ) / z.im) ^ n) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (z.im)⁻¹
  refine hgeom.congr fun n ↦ ?_
  rw [div_pow, pow_succ', div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end MatrixElementWalkExpansion

/-! ### Independence expectation and scaling (`eq:averaged-walk-weight`, `eq:scaled-series`) -/

section ExpectationAndScaling

private lemma walk_support_getElem {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ∀ (i : ℕ) (hi : i < p.support.length), p.support[i] = p.getVert i := by
  induction p with
  | nil =>
    intro i hi
    simp only [Walk.support_nil, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  | cons hadj q ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
      exact ih i (by simpa using hi)

private lemma support_eq_list_ofFn {q n : ℕ} (γ : ClosedWalk q n) :
    γ.val.support = List.ofFn γ.vert := by
  apply List.ext_getElem
  · rw [γ.val.length_support, γ.property, List.length_ofFn]
  · intro i h1 _
    rw [walk_support_getElem γ.val i h1, List.getElem_ofFn]
    rfl

private lemma card_filter_vert_eq_occupationNum {q n : ℕ} (γ : ClosedWalk q n)
    (x : BetheVertex q) :
    ((Finset.univ : Finset (Fin (n + 1))).filter fun j ↦ γ.vert j = x).card =
      occupationNum γ x := by
  rw [occupationNum_def, support_eq_list_ofFn γ, List.count_ofFn]

/-- Grouping a vertex product along a closed walk $\gamma \in \Gamma_n(0, 0)$ by visited vertices
and occupation numbers:
$\prod_{j=0}^n f(x_j) = \prod_{x : \nu_\gamma(x) > 0} f(x)^{\nu_\gamma(x)}$. -/
theorem prod_vert_eq_prod_visitedVertices {M : Type*} [CommMonoid M] {q n : ℕ}
    (γ : ClosedWalk q n) (f : BetheVertex q → M) :
    ∏ j : Fin (n + 1), f (γ.vert j) =
      ∏ x ∈ visitedVertices γ, f x ^ occupationNum γ x := by
  have hmaps : Set.MapsTo γ.vert (Finset.univ : Finset (Fin (n + 1))) (visitedVertices γ) := by
    intro j _
    rw [Finset.mem_coe, mem_visitedVertices_iff]
    exact γ.val.getVert_mem_support j.val
  rw [← Finset.prod_fiberwise_of_maps_to (g := γ.vert) (f := fun j ↦ f (γ.vert j)) hmaps]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hinner :
      ∏ j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ γ.vert j = x), f (γ.vert j) =
      ∏ _j ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun j ↦ γ.vert j = x), f x :=
    Finset.prod_congr rfl fun j hj ↦ congrArg f (Finset.mem_filter.mp hj).2
  rw [hinner, Finset.prod_const, card_filter_vert_eq_occupationNum]

private lemma continuous_diagResolvent_pow (lam : ℝ) {z : ℂ} (hz : 0 < z.im) (k : ℕ) :
    Continuous (fun t : ℝ ↦ ((lam : ℂ) * (t : ℂ) - z)⁻¹ ^ k) := by
  refine Continuous.pow ?_ k
  refine Continuous.inv₀ (by fun_prop) fun t h ↦ ?_
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, add_zero, Complex.zero_im, zero_sub, neg_eq_zero] at him
  linarith

/-- Factorization of the disorder expectation of a walk weight by independence:
$\mathbb{E}\left[\prod_{j=0}^n (\lambda\omega_{x_j} - z)^{-1}\right] =
\prod_{x : \nu_\gamma(x) > 0} \int_{\mathbb{R}} (\lambda t - z)^{-\nu_\gamma(x)}\,d\mu(t)$. -/
theorem integral_prod_walk_weight {q n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ω : BetheVertex q → Ω → ℝ} {μ : Measure ℝ}
    {hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B}
    (hω : IsBetheIIDPotential q P ω μ hω_bdd)
    (lam : ℝ) {z : ℂ} (hz : 0 < z.im) (γ : ClosedWalk q n) :
    ∫ ω₀, (∏ j : Fin (n + 1), ((lam : ℂ) * (ω (γ.vert j) ω₀ : ℂ) - z)⁻¹) ∂P =
      ∏ x ∈ visitedVertices γ,
        ∫ t : ℝ, ((lam : ℂ) * (t : ℂ) - z)⁻¹ ^ occupationNum γ x ∂μ := by
  have hgroup : (fun ω₀ : Ω ↦ ∏ j : Fin (n + 1), ((lam : ℂ) * (ω (γ.vert j) ω₀ : ℂ) - z)⁻¹) =
      fun ω₀ : Ω ↦
        ∏ x : visitedVertices γ,
          ((lam : ℂ) * (ω x.1 ω₀ : ℂ) - z)⁻¹ ^ occupationNum γ x.1 := by
    ext ω₀
    rw [prod_vert_eq_prod_visitedVertices γ (fun x ↦ ((lam : ℂ) * (ω x ω₀ : ℂ) - z)⁻¹),
      ← Finset.prod_coe_sort (visitedVertices γ)
        (fun x ↦ ((lam : ℂ) * (ω x ω₀ : ℂ) - z)⁻¹ ^ occupationNum γ x)]
  rw [hgroup]
  have hind : ProbabilityTheory.iIndepFun (fun x : visitedVertices γ ↦ ω x.1) P :=
    hω.indep.precomp Subtype.val_injective
  rw [hind.integral_fun_prod_comp
    (fun x ↦ (hω.measurable_coord x.1).aemeasurable)
    (fun x ↦ (continuous_diagResolvent_pow lam hz (occupationNum γ x.1)).aestronglyMeasurable)]
  change (∏ x : visitedVertices γ,
      ∫ ω₀, ((lam : ℂ) * (ω x.1 ω₀ : ℂ) - z)⁻¹ ^ occupationNum γ x.1 ∂P) = _
  rw [Finset.prod_coe_sort (visitedVertices γ)
    (fun x ↦ ∫ ω₀, ((lam : ℂ) * (ω x ω₀ : ℂ) - z)⁻¹ ^ occupationNum γ x ∂P)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← hω.identDistrib x,
    MeasureTheory.integral_map (hω.measurable_coord x).aemeasurable
      (continuous_diagResolvent_pow lam hz (occupationNum γ x)).aestronglyMeasurable]

/-- The $n$-th expansion coefficient function:
$M_n(\zeta) = (-1)^n \sum_{\gamma \in \Gamma_n(0, 0)} \prod_{x : \nu_\gamma(x) > 0}
s_{\nu_\gamma(x)}(\zeta)$, defined for an arbitrary family of single-site functions $s_k(\zeta)$. -/
def walkCoeff (q n : ℕ) (s : ℕ → ℂ → ℂ) (ζ : ℂ) : ℂ :=
  (-1 : ℂ) ^ n * ∑ γ : ClosedWalk q n, ∏ x ∈ visitedVertices γ, s (occupationNum γ x) ζ

/-- Definitional unfolding of `walkCoeff`. -/
theorem walkCoeff_def (q n : ℕ) (s : ℕ → ℂ → ℂ) (ζ : ℂ) :
    walkCoeff q n s ζ =
      (-1 : ℂ) ^ n * ∑ γ : ClosedWalk q n, ∏ x ∈ visitedVertices γ, s (occupationNum γ x) ζ :=
  rfl

/-- Elementary scaling identity $(\lambda t - \lambda \zeta)^{-1} = \lambda^{-1}(t - \zeta)^{-1}$
for $\lambda \ne 0$. -/
theorem inv_mul_sub_mul_eq {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) (ζ : ℂ) :
    ((lam : ℂ) * (t : ℂ) - (lam : ℂ) * ζ)⁻¹ = (lam : ℂ)⁻¹ * ((t : ℂ) - ζ)⁻¹ := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  rw [← mul_sub, mul_inv_rev, mul_comm]

private lemma prod_scaled_singleSite_eq {q n : ℕ} (μ : Measure ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (ζ : ℂ) (γ : ClosedWalk q n) :
    (∏ x ∈ visitedVertices γ,
      ∫ t : ℝ, ((lam : ℂ) * (t : ℂ) - (lam : ℂ) * ζ)⁻¹ ^ occupationNum γ x ∂μ) =
      ((lam : ℂ) ^ (n + 1))⁻¹ *
        ∏ x ∈ visitedVertices γ, singleSiteTransform μ (occupationNum γ x) ζ := by
  have hterm : ∀ x ∈ visitedVertices γ,
      (∫ t : ℝ, ((lam : ℂ) * (t : ℂ) - (lam : ℂ) * ζ)⁻¹ ^ occupationNum γ x ∂μ) =
        (lam : ℂ)⁻¹ ^ occupationNum γ x * singleSiteTransform μ (occupationNum γ x) ζ := by
    intro x _
    simp_rw [inv_mul_sub_mul_eq hlam, mul_pow]
    rw [integral_const_mul, singleSiteTransform_def]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_occupationNum γ, inv_pow]

private lemma integral_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω₀, (∑ i ∈ s, f i ω₀) ∂P = ∑ i ∈ s, ∫ ω₀, f i ω₀ ∂P := by
  classical
  suffices h : Integrable (fun ω₀ ↦ ∑ i ∈ s, f i ω₀) P ∧
      ∫ ω₀, (∑ i ∈ s, f i ω₀) ∂P = ∑ i ∈ s, ∫ ω₀, f i ω₀ ∂P from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs_int, hfs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hfs_int, (MeasureTheory.integral_add hfa hfs_int).trans (by rw [hfs_eq])⟩

/-- Strong-disorder expansion of the averaged diagonal resolvent:
$m_\lambda(\lambda\zeta) = \sum_{n=0}^\infty \lambda^{-n-1} M_n(\zeta)$ for $\lambda > 0$ and
$\mathrm{Im}\, \zeta > (q + 1)/\lambda$. -/
theorem avgDiagResolvent_eq_tsum_walkCoeff {q : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ω : BetheVertex q → Ω → ℝ} {μ : Measure ℝ}
    {hω_bdd : ∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B}
    (hω : IsBetheIIDPotential q P ω μ hω_bdd)
    {lam : ℝ} (hlam : 0 < lam) {ζ : ℂ} (hζ_gt : (q + 1 : ℝ) / lam < ζ.im) :
    avgDiagResolvent q P ω hω_bdd lam ((lam : ℂ) * ζ) =
      ∑' n : ℕ, ((lam : ℂ) ^ (n + 1))⁻¹ * walkCoeff q n (singleSiteTransform μ) ζ := by
  have hζ : 0 < ζ.im := lt_of_le_of_lt (by positivity) hζ_gt
  have hz : 0 < ((lam : ℂ) * ζ).im := by
    simp [mul_pos hlam hζ]
  have hz_gt : (q + 1 : ℝ) < ((lam : ℂ) * ζ).im := by
    have hmul : (q + 1 : ℝ) < ζ.im * lam := (div_lt_iff₀ hlam).mp hζ_gt
    simpa [Complex.mul_im, mul_comm lam] using hmul
  let F : ℕ → Ω → ℂ := fun n ω₀ ↦
    (-1 : ℂ) ^ n *
      ∑ γ : ClosedWalk q n,
        ∏ j : Fin (n + 1), ((lam : ℂ) * (ω (γ.vert j) ω₀ : ℂ) - (lam : ℂ) * ζ)⁻¹
  have hF_meas : ∀ n : ℕ, Measurable (F n) := by
    intro n
    refine measurable_const.mul (Finset.measurable_sum _ fun γ _ ↦ ?_)
    refine Finset.measurable_prod _ fun j _ ↦ ?_
    have hcont : Continuous (fun r : ℝ ↦ ((lam : ℂ) * (r : ℂ) - (lam : ℂ) * ζ)⁻¹) := by
      simpa using continuous_diagResolvent_pow lam hz 1
    exact hcont.measurable.comp (hω.measurable_coord (γ.vert j))
  have hF_int : ∀ n : ℕ, Integrable (F n) P := fun n ↦
    Integrable.of_bound (hF_meas n).aestronglyMeasurable
      ((q + 1 : ℝ) ^ n / ((lam : ℂ) * ζ).im ^ (n + 1))
      (Filter.Eventually.of_forall fun ω₀ ↦ norm_closedWalk_series_term_le q ω lam ω₀ hz n)
  have hF_sum : Summable (fun n : ℕ ↦ ∫ ω₀, ‖F n ω₀‖ ∂P) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (summable_norm_closedWalk_series q hz hz_gt)
    calc
      ∫ ω₀, ‖F n ω₀‖ ∂P
          ≤ ∫ _ω₀, (q + 1 : ℝ) ^ n / ((lam : ℂ) * ζ).im ^ (n + 1) ∂P :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _)
              (Filter.Eventually.of_forall fun ω₀ ↦
                norm_closedWalk_series_term_le q ω lam ω₀ hz n)
      _ = (q + 1 : ℝ) ^ n / ((lam : ℂ) * ζ).im ^ (n + 1) := by simp
  rw [avgDiagResolvent_def]
  have hcongr : (fun ω₀ : Ω ↦ diagGreen q ω hω_bdd lam ω₀ ((lam : ℂ) * ζ)) =
      fun ω₀ : Ω ↦ ∑' n : ℕ, F n ω₀ := by
    ext ω₀
    exact diagGreen_eq_tsum_closedWalk q ω hω_bdd lam ω₀ hz hz_gt
  rw [hcongr, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rw [MeasureTheory.integral_const_mul, integral_finset_sum_complex _ fun γ _ ↦ ?_]
  · simp_rw [integral_prod_walk_weight hω lam hz, prod_scaled_singleSite_eq μ hlam.ne' ζ,
      ← Finset.mul_sum]
    rw [walkCoeff_def]
    ring
  · refine Integrable.of_bound ?_ (((lam : ℂ) * ζ).im⁻¹ ^ (n + 1))
      (Filter.Eventually.of_forall fun ω₀ ↦ ?_)
    · exact (Finset.measurable_prod _ fun j _ ↦ by
        have hcont : Continuous (fun r : ℝ ↦ ((lam : ℂ) * (r : ℂ) - (lam : ℂ) * ζ)⁻¹) := by
          simpa using continuous_diagResolvent_pow lam hz 1
        exact hcont.measurable.comp (hω.measurable_coord (γ.vert j))).aestronglyMeasurable
    · rw [norm_prod]
      calc
        ∏ j : Fin (n + 1), ‖((lam : ℂ) * (ω (γ.vert j) ω₀ : ℂ) - (lam : ℂ) * ζ)⁻¹‖
            ≤ ((lam : ℂ) * ζ).im⁻¹ ^ (Finset.univ : Finset (Fin (n + 1))).card :=
              prod_norm_le_pow _ _ (inv_nonneg.mpr hz.le) fun j _ ↦
                norm_diagResolvent_entry_le lam (ω (γ.vert j) ω₀) hz
        _ = ((lam : ℂ) * ζ).im⁻¹ ^ (n + 1) := by simp

end ExpectationAndScaling

/-! ### Vanishing of odd coefficients, low-order formulas, and monomial structure -/

section CoefficientFormulas

/-- Vanishing of odd expansion coefficients: $M_n(\zeta) = 0$ for every
odd $n \in \mathbb{N}$. -/
theorem walkCoeff_of_odd (q n : ℕ) (s : ℕ → ℂ → ℂ) (ζ : ℂ) (hn : Odd n) :
    walkCoeff q n s ζ = 0 := by
  have : IsEmpty (ClosedWalk q n) := isEmpty_closedWalk_of_odd (q := q) hn
  simp [walkCoeff_def]

/-- Zeroth expansion coefficient: $M_0(\zeta) = s_1(\zeta)$. -/
theorem walkCoeff_zero (q : ℕ) (s : ℕ → ℂ → ℂ) (ζ : ℂ) :
    walkCoeff q 0 s ζ = s 1 ζ := by
  rw [walkCoeff_def]
  have huniv : (Finset.univ : Finset (ClosedWalk q 0)) = {closedWalkZero q} := by
    ext γ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    rcases γ with ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp only [Walk.length_cons] at hp; omega
  obtain ⟨hvis, hocc⟩ := closedWalk_zero_spec q (closedWalkZero q)
  rw [huniv, Finset.sum_singleton, hvis, Finset.prod_singleton, hocc]
  simp

/-- Second expansion coefficient:
$M_2(\zeta) = (q + 1) s_2(\zeta) s_1(\zeta)$. -/
theorem walkCoeff_two (q : ℕ) (s : ℕ → ℂ → ℂ) (ζ : ℂ) :
    walkCoeff q 2 s ζ = (q + 1 : ℂ) * s 2 ζ * s 1 ζ := by
  rw [walkCoeff_def]
  have hterm : ∀ γ ∈ (Finset.univ : Finset (ClosedWalk q 2)),
      (∏ x ∈ visitedVertices γ, s (occupationNum γ x) ζ) = s 2 ζ * s 1 ζ := by
    intro γ _
    obtain ⟨x, hx, hvis, hocc0, hoccx⟩ := closedWalk_two_spec q γ
    have hne : betheRoot q ≠ x := (betheGraph q).ne_of_adj hx
    rw [hvis, Finset.prod_pair hne, hocc0, hoccx]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, card_closedWalk_two q,
    nsmul_eq_mul]
  push_cast
  ring

/-- Fourth expansion coefficient:
$M_4(\zeta) = (q + 1) s_3(\zeta) s_2(\zeta) + (q + 1) q\, s_3(\zeta) s_1(\zeta)^2 +
(q + 1) q\, s_2(\zeta)^2 s_1(\zeta)$. -/
theorem walkCoeff_four (q : ℕ) (s : ℕ → ℂ → ℂ) (ζ : ℂ) :
    walkCoeff q 4 s ζ =
      (q + 1 : ℂ) * s 3 ζ * s 2 ζ +
        (q + 1 : ℂ) * (q : ℂ) * s 3 ζ * s 1 ζ ^ 2 +
        (q + 1 : ℂ) * (q : ℂ) * s 2 ζ ^ 2 * s 1 ζ := by
  rw [walkCoeff_def]
  have hdisj123 : Disjoint (closedWalkFourType1 q ∪ closedWalkFourType2 q)
      (closedWalkFourType3 q) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_closedWalkFourType1_type3 q, disjoint_closedWalkFourType2_type3 q⟩
  have hsum1 :
      ∑ γ ∈ closedWalkFourType1 q, ∏ x ∈ visitedVertices γ, s (occupationNum γ x) ζ =
        (q + 1 : ℂ) * (s 3 ζ * s 2 ζ) := by
    have hterm : ∀ γ ∈ closedWalkFourType1 q,
        (∏ x ∈ visitedVertices γ, s (occupationNum γ x) ζ) = s 3 ζ * s 2 ζ := by
      intro γ hγ
      obtain ⟨x, hx, hvis, hocc0, hoccx⟩ := mem_closedWalkFourType1_spec hγ
      have hne : betheRoot q ≠ x := (betheGraph q).ne_of_adj hx
      rw [hvis, Finset.prod_pair hne, hocc0, hoccx]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_closedWalkFourType1 q, nsmul_eq_mul]
    push_cast
    ring
  have hsum2 :
      ∑ γ ∈ closedWalkFourType2 q, ∏ x ∈ visitedVertices γ, s (occupationNum γ x) ζ =
        ((q + 1 : ℂ) * (q : ℂ)) * (s 3 ζ * s 1 ζ ^ 2) := by
    have hterm : ∀ γ ∈ closedWalkFourType2 q,
        (∏ x ∈ visitedVertices γ, s (occupationNum γ x) ζ) = s 3 ζ * s 1 ζ ^ 2 := by
      intro γ hγ
      obtain ⟨x, y, hx, hy, hxy, hvis, hocc0, hoccx, hoccy⟩ := mem_closedWalkFourType2_spec hγ
      have h0x : betheRoot q ≠ x := (betheGraph q).ne_of_adj hx
      have h0y : betheRoot q ≠ y := (betheGraph q).ne_of_adj hy
      have h0_not : betheRoot q ∉ ({x, y} : Finset (BetheVertex q)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h0x, h0y⟩
      rw [hvis, Finset.prod_insert h0_not, Finset.prod_pair hxy, hocc0, hoccx, hoccy]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_closedWalkFourType2 q, nsmul_eq_mul]
    push_cast
    ring
  have hsum3 :
      ∑ γ ∈ closedWalkFourType3 q, ∏ x ∈ visitedVertices γ, s (occupationNum γ x) ζ =
        ((q + 1 : ℂ) * (q : ℂ)) * (s 2 ζ ^ 2 * s 1 ζ) := by
    have hterm : ∀ γ ∈ closedWalkFourType3 q,
        (∏ x ∈ visitedVertices γ, s (occupationNum γ x) ζ) = s 2 ζ ^ 2 * s 1 ζ := by
      intro γ hγ
      obtain ⟨x, u, hx, hxu, hu0, hvis, hocc0, hoccx, hoccu⟩ := mem_closedWalkFourType3_spec hγ
      have h0x : betheRoot q ≠ x := (betheGraph q).ne_of_adj hx
      have hxu_ne : x ≠ u := (betheGraph q).ne_of_adj hxu
      have h0_not : betheRoot q ∉ ({x, u} : Finset (BetheVertex q)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h0x, hu0.symm⟩
      rw [hvis, Finset.prod_insert h0_not, Finset.prod_pair hxu_ne, hocc0, hoccx, hoccu]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_closedWalkFourType3 q, nsmul_eq_mul]
    push_cast
    ring
  rw [← union_closedWalkFourTypes q, Finset.sum_union hdisj123,
    Finset.sum_union (disjoint_closedWalkFourType1_type2 q), hsum1, hsum2, hsum3]
  ring

/-- The occupation profile vector `(m_1(γ), ..., m_{n+1}(γ))` indexed by `k : Fin (n + 1)`
corresponding to multiplicity `k.1 + 1`. -/
def walkProfileVec {q n : ℕ} (γ : ClosedWalk q n) : Fin (n + 1) → ℕ :=
  fun k ↦ occupationProfile γ (k.1 + 1)

/-- Definitional unfolding of `walkProfileVec`. -/
theorem walkProfileVec_def {q n : ℕ} (γ : ClosedWalk q n) (k : Fin (n + 1)) :
    walkProfileVec γ k = occupationProfile γ (k.1 + 1) := rfl

/-- Number of closed walks $\gamma \in \Gamma_n(0, 0)$ with occupation profile vector
`m : Fin (n + 1) → ℕ`, i.e., $m_{k+1}(\gamma) = m(k)$ for all $k \in \{0, \ldots, n\}$. -/
def profileWalkCount (q n : ℕ) (m : Fin (n + 1) → ℕ) : ℕ :=
  ((Finset.univ : Finset (ClosedWalk q n)).filter fun γ ↦
    ∀ k : Fin (n + 1), occupationProfile γ (k.1 + 1) = m k).card

/-- Definitional unfolding of `profileWalkCount`. -/
theorem profileWalkCount_def (q n : ℕ) (m : Fin (n + 1) → ℕ) :
    profileWalkCount q n m =
      ((Finset.univ : Finset (ClosedWalk q n)).filter fun γ ↦
        ∀ k : Fin (n + 1), occupationProfile γ (k.1 + 1) = m k).card := rfl

/-- The finite set of all occupation profile vectors `m : Fin (n + 1) → ℕ` satisfying the
partition identity $\sum_{k=0}^n (k + 1) m(k) = n + 1$. -/
def validOccupationProfiles (n : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 2))).image fun f k ↦ (f k).1).filter fun m ↦
    ∑ k : Fin (n + 1), (k.1 + 1) * m k = n + 1

/-- Definitional unfolding of `validOccupationProfiles`. -/
theorem validOccupationProfiles_def (n : ℕ) :
    validOccupationProfiles n =
      ((Finset.univ : Finset (Fin (n + 1) → Fin (n + 2))).image fun f k ↦ (f k).1).filter fun m ↦
        ∑ k : Fin (n + 1), (k.1 + 1) * m k = n + 1 := rfl

/-- Membership in `validOccupationProfiles n` is equivalent to the partition identity
$\sum_{k=0}^n (k + 1) m(k) = n + 1$. -/
theorem mem_validOccupationProfiles_iff (n : ℕ) (m : Fin (n + 1) → ℕ) :
    m ∈ validOccupationProfiles n ↔ ∑ k : Fin (n + 1), (k.1 + 1) * m k = n + 1 := by
  rw [validOccupationProfiles_def, Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ?_⟩
  refine ⟨⟨fun k ↦ ⟨m k, ?_⟩, Finset.mem_univ _, funext fun _ ↦ rfl⟩, hsum⟩
  have hle1 : m k ≤ (k.1 + 1) * m k := Nat.le_mul_of_pos_left (m k) (Nat.succ_pos k.1)
  have hle2 : (k.1 + 1) * m k ≤ ∑ j : Fin (n + 1), (j.1 + 1) * m j :=
    Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ (j.1 + 1) * m j)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  omega

private lemma walkProfileVec_mem_validOccupationProfiles {q n : ℕ} (γ : ClosedWalk q n) :
    walkProfileVec γ ∈ validOccupationProfiles n := by
  rw [mem_validOccupationProfiles_iff]
  have h := sum_mul_occupationProfile γ
  have hbij : ∑ k : Fin (n + 1), (k.1 + 1) * occupationProfile γ (k.1 + 1) =
      ∑ m ∈ Finset.Icc 1 (n + 1), m * occupationProfile γ m := by
    refine Finset.sum_bij (fun k _ ↦ k.1 + 1)
      (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ _ k₂ _ heq ↦ Fin.ext (by omega))
      (fun m hm ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  simp_rw [walkProfileVec_def]
  rw [hbij]
  exact h

private lemma prod_visitedVertices_eq_prod_profile {q n : ℕ} (γ : ClosedWalk q n)
    (s : ℕ → ℂ → ℂ) (ζ : ℂ) :
    (∏ x ∈ visitedVertices γ, s (occupationNum γ x) ζ) =
      ∏ k : Fin (n + 1), s (k.1 + 1) ζ ^ walkProfileVec γ k := by
  let g : BetheVertex q → Fin (n + 1) := fun x ↦
    ⟨occupationNum γ x - 1, by
      have hle := occupationNum_le_succ γ x
      omega⟩
  have hmaps : Set.MapsTo g (visitedVertices γ) (Finset.univ : Finset (Fin (n + 1))) :=
    fun _ _ ↦ Finset.mem_univ _
  rw [← Finset.prod_fiberwise_of_maps_to (g := g) (f := fun x ↦ s (occupationNum γ x) ζ) hmaps]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hfilt : (visitedVertices γ).filter (fun x ↦ g x = k) =
      (visitedVertices γ).filter (fun x ↦ occupationNum γ x = k.1 + 1) := by
    ext x
    simp only [Finset.mem_filter, g, Fin.ext_iff]
    refine ⟨fun ⟨hx, hgx⟩ ↦ ?_, fun ⟨hx, hocc⟩ ↦ ⟨hx, by omega⟩⟩
    have hpos := (occupationNum_pos_iff_mem_visitedVertices γ x).mpr hx
    exact ⟨hx, by omega⟩
  have hinner :
      ∏ x ∈ (visitedVertices γ).filter (fun x ↦ g x = k), s (occupationNum γ x) ζ =
      ∏ _x ∈ (visitedVertices γ).filter (fun x ↦ g x = k), s (k.1 + 1) ζ := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [hfilt, Finset.mem_filter] at hx
    rw [hx.2]
  rw [hinner, Finset.prod_const, hfilt, ← occupationProfile_def, walkProfileVec_def]

/-- Monomial expansion of the $n$-th coefficient function:
for every even $n \ge 0$, $M_n(\zeta)$ is the finite sum over occupation profile vectors
$m : \mathrm{Fin}(n+1) \to \mathbb{N}$ (with $\sum_{k=0}^n (k+1) m(k) = n + 1$) of
$c_{n,m} \prod_{k=0}^n s_{k+1}(\zeta)^{m(k)}$, where $c_{n,m} = \mathrm{profileWalkCount}(q, n, m)
\in \mathbb{N}$ counts the closed walks with profile $m$. -/
theorem walkCoeff_monomial_expansion (q n : ℕ) (hn : Even n) (s : ℕ → ℂ → ℂ) (ζ : ℂ) :
    walkCoeff q n s ζ =
      ∑ m ∈ validOccupationProfiles n,
        (profileWalkCount q n m : ℂ) * ∏ k : Fin (n + 1), s (k.1 + 1) ζ ^ m k := by
  rw [walkCoeff_def, hn.neg_one_pow, one_mul]
  simp_rw [prod_visitedVertices_eq_prod_profile]
  rw [← Finset.sum_fiberwise_of_maps_to (g := walkProfileVec)
    (f := fun γ ↦ ∏ k : Fin (n + 1), s (k.1 + 1) ζ ^ walkProfileVec γ k)
    (fun γ _ ↦ walkProfileVec_mem_validOccupationProfiles γ)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hinner :
      ∑ γ ∈ (Finset.univ : Finset (ClosedWalk q n)).filter (fun γ ↦ walkProfileVec γ = m),
        (∏ k : Fin (n + 1), s (k.1 + 1) ζ ^ walkProfileVec γ k) =
      ∑ _γ ∈ (Finset.univ : Finset (ClosedWalk q n)).filter (fun γ ↦ walkProfileVec γ = m),
        (∏ k : Fin (n + 1), s (k.1 + 1) ζ ^ m k) :=
    Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2]
  have hfilt :
      ((Finset.univ : Finset (ClosedWalk q n)).filter fun γ ↦ walkProfileVec γ = m) =
      ((Finset.univ : Finset (ClosedWalk q n)).filter fun γ ↦
        ∀ k : Fin (n + 1), occupationProfile γ (k.1 + 1) = m k) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, walkProfileVec_def, funext_iff]
  rw [hinner, Finset.sum_const, hfilt, ← profileWalkCount_def, nsmul_eq_mul]

end CoefficientFormulas

end Papers.arxiv_2605_00478
