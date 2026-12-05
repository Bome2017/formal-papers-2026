module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gombojav O Ariunbold, Vaidyanathan
   Sivaraman, "Time-Resolved Edge Flux on the SU(3) Triangle: A Cooperative-Decay Graph
   Framework with Exact Bateman Solutions", arXiv:2608.22664 (v1),
   https://arxiv.org/abs/2608.22664v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.BatemanSolver
public import Papers.arxiv_2608_22664.FluxDynamics

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Bateman Recursion on Finite DAGs and the SU(3) Cooperative-Decay Lattice

This module formalizes the exact Bateman-type closed-form solver on finite depth-equipped
directed acyclic graphs (`Digraph V`), the degeneracy-free polynomial-exponential recursion across
exact exit-rate coincidences, and its specialization to all three dipole-allowed $\mathrm{SU}(3)$
three-level cooperative-decay topologies (`.ladder`, `.lambda`, `.vee`), in Lean with standard
axioms.

1. **Bateman closed-form theorem on finite DAGs (`dag_bateman_solution`)**:
   for any finite DAG with strict depth descent `Φ v < Φ u`, edge-supported transition weights
   `w`, source `s`, and master-equation solution initialized at `s`, (i) every depth-decreasing
   reindexing renders `Digraph.generatorMatrix w` lower triangular with diagonal
   `-Digraph.exitRate w`, (ii) `spectrum ℝ (Digraph.generatorMatrix w) = { -Digraph.exitRate w u |
   u : V }`, and (iii) `P` satisfies variation-of-constants integral recursion and the
   polynomial-exponential sum
   `∑ v ∈ D.ancestors u, (Digraph.batemanPoly ... u v).eval t *`
   `Real.exp (-Digraph.exitRate w v * t)`
   with polynomial degrees bounded by
   `D.ancestorRateMult (Digraph.exitRate w) u (Digraph.exitRate w v) - 1`.
2. **Degeneracy-free polynomial-exponential recursion (`polyExpIntegral_closedForm`,
   `batemanGen_closedForm`)**:
   closed-form evaluation of `Real.polyExpIntegral k a t` across both `a ≠ 0` and `a = 0`,
   together with the general coefficient recurrence, resonant multiplicity increase, closed-form
   solution theorem, and direct ODE verification without any non-degeneracy hypothesis on exit
   rates.
3. **SU(3) Bateman recursion, two-parent structure, and concrete secular witnesses**:
   `su3BatemanPoly` and `su3BatemanSol` specialized to `topologicalDecayDigraph τ N`, existence
   and uniqueness of solutions (`su3_masterEq_eq_bateman` across `.ladder`, `.lambda`, `.vee`,
   `su3BatemanSol_initial`, `su3BatemanSol_isMasterEquationSol`), two-parent characterizations for
   interior states, palindromic boundary secular multiplicity `≥ 2` on Ladder row `q₁ = 0`,
   inter-row source-partner secular multiplicity `≥ 2` on even-`N` Lambda lattices (`N = 2 * m`,
   `m ≥ 2`), and exact match against `singleAtomLadderTrajectory` at `N = 1`.

## Main declarations

- `dag_bateman_solution`, `dag_bateman_solution_of_pos`
- `polyExpIntegral_closedForm`, `batemanGen_closedForm`
- `topologyDepth_lt_of_adj`, `su3BatemanPoly`, `su3BatemanPoly_def`, `su3BatemanPoly_source`,
  `su3BatemanPoly_eq_zero_of_not_mem_ancestors`, `su3BatemanPoly_natDegree_le`,
  `su3BatemanPoly_coeff_ne`, `su3BatemanPoly_coeff_self_zero`, `su3BatemanPoly_coeff_self_succ`
- `su3BatemanSol`, `su3BatemanSol_def`, `su3BatemanSol_apply`, `su3BatemanSol_eq_sum_univ`,
  `isMasterEquationSol_iff_digraph`, `su3_masterEq_eq_bateman`,
  `su3_masterEq_eq_bateman_ladder`, `su3_masterEq_eq_bateman_lambda`,
  `su3_masterEq_eq_bateman_vee`, `su3BatemanSol_initial`, `su3BatemanSol_isMasterEquationSol`
- `ladder_parents_filter`, `card_ladder_parents_interior`, `lambda_parents_filter`,
  `card_lambda_parents_interior`, `vee_parents_filter`, `card_vee_parents_interior`
- `ladder_boundary_palindrome_ancestorRateMult_ge_two`, `lambdaPartnerState`,
  `lambdaPartnerState_def`, `topState_mem_ancestors_lambda`,
  `lambda_source_partner_ancestorRateMult_ge_two`, `singleAtomLadderTrajectory_eq_su3BatemanSol`,
  `su3BatemanSol_singleAtom_ladder_mid`, `su3BatemanSol_singleAtom_ladder_ground`

## Source correspondence

- `TREF_SU3_Ariunbold_Vaidy_Arxiv.tex` (`arXiv:2608.22664v1`):
  - Section 3.2:
    `dag_bateman_solution`, `dag_bateman_solution_of_pos`.
  - Section 3.3: `polyExpIntegral_closedForm`, `batemanGen_closedForm`.
  - Section 4: `su3BatemanPoly`,
    `su3BatemanSol`, `su3_masterEq_eq_bateman`, topology specializations, two-parent
    characterizations, `ladder_boundary_palindrome_ancestorRateMult_ge_two`,
    `lambda_source_partner_ancestorRateMult_ge_two`, and
    `singleAtomLadderTrajectory_eq_su3BatemanSol`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2608_22664

/-! ### Section 1: Exact Bateman Closed-Form Solution on Any Finite DAG -/

section DagBateman

private theorem sum_eq_filter_adj_of_supp {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] {w : V → V → ℝ} (hw : ∀ u v, w u v ≠ 0 → D.Adj u v)
    (P : V → ℝ → ℝ) (u : V) (t : ℝ) :
    (∑ p : V, w p u * P p t) =
      ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u), w p u * P p t := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with hp
  · rfl
  · have hw0 : w p u = 0 := by_contra fun h ↦ hp (hw p u h)
    rw [hw0, zero_mul]

/-- Full three-part Bateman theorem on any finite depth-equipped DAG `D : Digraph V` with
edge-supported transition weights `w`: (i) every depth-decreasing vertex ordering renders the
generator matrix lower triangular with diagonal `-Digraph.exitRate w`, (ii) the real spectrum is
`{-Digraph.exitRate w u | u : V}`, and (iii) any master-equation solution initialized at `1` on a
source `s` and `0` elsewhere satisfies the variation-of-constants integral recursion and equals
the ancestor polynomial-exponential sum with polynomial degrees bounded by
`D.ancestorRateMult (Digraph.exitRate w) u (Digraph.exitRate w v) - 1`. -/
theorem dag_bateman_solution {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (Φ : V → ℕ)
    (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (hw_supp : ∀ u v, w u v ≠ 0 → D.Adj u v)
    {s : V} (hs : D.IsSource s) {P : V → ℝ → ℝ}
    (hP : ∀ u t, HasDerivAt (P u)
      ((∑ p : V, w p u * P p t) - Digraph.exitRate w u * P u t) t)
    (hPs : P s 0 = 1) (hPu0 : ∀ u ≠ s, P u 0 = 0) :
    (∀ (σ : Fin (Fintype.card V) ≃ V),
        (∀ ⦃u v : V⦄, Φ v < Φ u → σ.symm u < σ.symm v) →
        ((Digraph.generatorMatrix w).reindex σ.symm σ.symm).IsLowerTriangular ∧
          ∀ i : Fin (Fintype.card V),
            ((Digraph.generatorMatrix w).reindex σ.symm σ.symm) i i =
              -Digraph.exitRate w (σ i)) ∧
      (spectrum ℝ (Digraph.generatorMatrix w) = { -Digraph.exitRate w u | u : V }) ∧
      ((∀ t : ℝ, P s t = Real.exp (-Digraph.exitRate w s * t) ∧
          ∀ u ≠ s, P u t =
            ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
              w p u * ∫ tau in (0 : ℝ)..t, Real.exp (-Digraph.exitRate w u * (t - tau)) *
                P p tau) ∧
        (∀ u t, P u t =
          ∑ v ∈ D.ancestors u,
            (Digraph.batemanPoly D Φ hΦ w (Digraph.exitRate w) s u v).eval t *
              Real.exp (-Digraph.exitRate w v * t)) ∧
        (∀ u v, (Digraph.batemanPoly D Φ hΦ w (Digraph.exitRate w) s u v).natDegree ≤
          D.ancestorRateMult (Digraph.exitRate w) u (Digraph.exitRate w v) - 1)) := by
  have hw_depth : ∀ u v, w u v ≠ 0 → Φ v < Φ u := fun u v huv ↦ hΦ (hw_supp u v huv)
  have hP_filt : ∀ u t, HasDerivAt (P u)
      ((∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u), w p u * P p t) -
        Digraph.exitRate w u * P u t) t := fun u t ↦ by
    rw [← sum_eq_filter_adj_of_supp D hw_supp P u t]
    exact hP u t
  refine ⟨?_, Digraph.spectrum_generatorMatrix_of_depth hw_depth, ?_, ?_, ?_⟩
  · intro σ hσ
    refine ⟨Digraph.isLowerTriangular_generatorMatrix_of_depth hw_depth hσ, fun i ↦ ?_⟩
    rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Digraph.generatorMatrix_apply_self]
  · intro t
    exact Digraph.variationOfConstants_of_masterEq hs w (Digraph.exitRate w) hP_filt hPs hPu0 t
  · intro u t
    exact Digraph.masterEq_eq_sum_batemanPoly D Φ hΦ w (Digraph.exitRate w) hs hP_filt hPs
      hPu0 u t
  · intro u v
    exact Digraph.natDegree_batemanPoly_le D Φ hΦ w (Digraph.exitRate w) s u v

/-- Positivity-hypothesis version of `dag_bateman_solution`: when `0 < w u v` on every arc of `D`
and `w u v = 0` off `D`, every non-sink has strictly positive exit rate `0 < Digraph.exitRate w u`
and all three conclusions of `dag_bateman_solution` hold. -/
theorem dag_bateman_solution_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (Φ : V → ℕ)
    (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (hw_pos : ∀ u v, D.Adj u v → 0 < w u v)
    (hw_off : ∀ u v, ¬ D.Adj u v → w u v = 0)
    {s : V} (hs : D.IsSource s) {P : V → ℝ → ℝ}
    (hP : ∀ u t, HasDerivAt (P u)
      ((∑ p : V, w p u * P p t) - Digraph.exitRate w u * P u t) t)
    (hPs : P s 0 = 1) (hPu0 : ∀ u ≠ s, P u 0 = 0) :
    (∀ u : V, ¬ D.IsSink u → 0 < Digraph.exitRate w u) ∧
      (∀ (σ : Fin (Fintype.card V) ≃ V),
          (∀ ⦃u v : V⦄, Φ v < Φ u → σ.symm u < σ.symm v) →
          ((Digraph.generatorMatrix w).reindex σ.symm σ.symm).IsLowerTriangular ∧
            ∀ i : Fin (Fintype.card V),
              ((Digraph.generatorMatrix w).reindex σ.symm σ.symm) i i =
                -Digraph.exitRate w (σ i)) ∧
      (spectrum ℝ (Digraph.generatorMatrix w) = { -Digraph.exitRate w u | u : V }) ∧
      ((∀ t : ℝ, P s t = Real.exp (-Digraph.exitRate w s * t) ∧
          ∀ u ≠ s, P u t =
            ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
              w p u * ∫ tau in (0 : ℝ)..t, Real.exp (-Digraph.exitRate w u * (t - tau)) *
                P p tau) ∧
        (∀ u t, P u t =
          ∑ v ∈ D.ancestors u,
            (Digraph.batemanPoly D Φ hΦ w (Digraph.exitRate w) s u v).eval t *
              Real.exp (-Digraph.exitRate w v * t)) ∧
        (∀ u v, (Digraph.batemanPoly D Φ hΦ w (Digraph.exitRate w) s u v).natDegree ≤
          D.ancestorRateMult (Digraph.exitRate w) u (Digraph.exitRate w v) - 1)) := by
  have hw_supp : ∀ u v, w u v ≠ 0 → D.Adj u v := fun u v hne ↦ by
    by_contra hnot
    exact hne (hw_off u v hnot)
  have hnonneg : ∀ u v, 0 ≤ w u v := fun u v ↦ by
    by_cases hadj : D.Adj u v
    · exact (hw_pos u v hadj).le
    · rw [hw_off u v hadj]
  refine ⟨fun u hu ↦ ?_, dag_bateman_solution D Φ hΦ w hw_supp hs hP hPs hPu0⟩
  rw [Digraph.isSink_iff, not_forall] at hu
  rcases hu with ⟨v, hv⟩
  have hnot : D.Adj u v := not_not.mp hv
  rw [Digraph.exitRate_apply]
  exact lt_of_lt_of_le (hw_pos u v hnot)
    (Finset.single_le_sum (fun x _ ↦ hnonneg u x) (Finset.mem_univ v))

end DagBateman

/-! ### Section 2: Degeneracy-Free Polynomial-Exponential Integral and General Recursion -/

section DegeneracyFreeRecursion

/-- Closed-form antiderivative evaluation of the polynomial-exponential integral
`Real.polyExpIntegral k a t = ∫ s in (0 : ℝ)..t, s ^ k * Real.exp (a * s)` across both
the resonant (`a = 0`) and non-resonant (`a ≠ 0`) branches. -/
theorem polyExpIntegral_closedForm (k : ℕ) (a t : ℝ) :
    Real.polyExpIntegral k a t =
      if a = 0 then t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
      else
        Real.exp (a * t) *
          (∑ j ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ j * ((Nat.factorial k : ℝ) / (Nat.factorial (k - j) : ℝ)) *
              (t ^ (k - j) / a ^ (j + 1))) +
          (-1 : ℝ) ^ (k + 1) * ((Nat.factorial k : ℝ) / a ^ (k + 1)) :=
  Real.polyExpIntegral_eq k a t

/-- General degeneracy-free Bateman recursion on any finite depth-equipped digraph `D` with no
non-degeneracy restriction on `r : V → ℝ`, packaging: (1) the source polynomial base case,
(2) off-diagonal polynomial coefficient updates, (3) diagonal constant-term updates,
(4) diagonal secular degree-raising updates, (5) strict multiplicity increase along resonant
edges, (6) equality of any source-initialized master-equation solution with the Bateman sum, and
(7) direct initial-condition and ODE verification of the Bateman sum. -/
theorem batemanGen_closedForm {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (Φ : V → ℕ)
    (hΦ : ∀ ⦃u v : V⦄, D.Adj u v → Φ v < Φ u)
    (w : V → V → ℝ) (r : V → ℝ) {s : V} (hs : D.IsSource s) :
    (∀ v : V, Digraph.batemanPoly D Φ hΦ w r s s v = if v = s then 1 else 0) ∧
      (∀ {u v : V}, u ≠ s → v ≠ u → ∀ m : ℕ,
        (Digraph.batemanPoly D Φ hΦ w r s u v).coeff m =
          if r v = r u then 0
          else
            ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
              w p u * ∑ k ∈ Finset.Icc m (Digraph.batemanPoly D Φ hΦ w r s p v).natDegree,
                (Digraph.batemanPoly D Φ hΦ w r s p v).coeff k * (-1 : ℝ) ^ (k - m) *
                  ((Nat.factorial k : ℝ) /
                    ((Nat.factorial m : ℝ) * (r u - r v) ^ (k - m + 1)))) ∧
      (∀ {u : V}, u ≠ s →
        (Digraph.batemanPoly D Φ hΦ w r s u u).coeff 0 =
          ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
            w p u * ∑ v' ∈ Finset.univ.filter (fun v' ↦ r v' ≠ r u),
              ∑ k ∈ Finset.range ((Digraph.batemanPoly D Φ hΦ w r s p v').natDegree + 1),
                (Digraph.batemanPoly D Φ hΦ w r s p v').coeff k * (-1 : ℝ) ^ (k + 1) *
                  ((Nat.factorial k : ℝ) / (r u - r v') ^ (k + 1))) ∧
      (∀ {u : V}, u ≠ s → ∀ m : ℕ,
        (Digraph.batemanPoly D Φ hΦ w r s u u).coeff (m + 1) =
          ∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
            w p u * ∑ v' ∈ Finset.univ.filter (fun v' ↦ r v' = r u),
              (Digraph.batemanPoly D Φ hΦ w r s p v').coeff m / ((m + 1 : ℕ) : ℝ)) ∧
      (∀ {p u v : V}, D.Adj p u → r v = r u →
        D.ancestorRateMult r p (r v) + 1 ≤ D.ancestorRateMult r u (r u)) ∧
      (∀ {P : V → ℝ → ℝ},
        (∀ u t, HasDerivAt (P u)
          ((∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u), w p u * P p t) - r u * P u t) t) →
        P s 0 = 1 → (∀ u ≠ s, P u 0 = 0) → ∀ u t,
          P u t = ∑ v ∈ D.ancestors u,
            (Digraph.batemanPoly D Φ hΦ w r s u v).eval t * Real.exp (-r v * t)) ∧
      ((∀ u : V,
          (∑ v ∈ D.ancestors u,
            (Digraph.batemanPoly D Φ hΦ w r s u v).eval 0 * Real.exp (-r v * 0)) =
            if u = s then 1 else 0) ∧
        (∀ u t,
          HasDerivAt
            (fun tau ↦ ∑ v ∈ D.ancestors u,
              (Digraph.batemanPoly D Φ hΦ w r s u v).eval tau * Real.exp (-r v * tau))
            ((∑ p ∈ Finset.univ.filter (fun p ↦ D.Adj p u),
                w p u * ∑ v ∈ D.ancestors p,
                  (Digraph.batemanPoly D Φ hΦ w r s p v).eval t * Real.exp (-r v * t)) -
              r u * ∑ v ∈ D.ancestors u,
                (Digraph.batemanPoly D Φ hΦ w r s u v).eval t * Real.exp (-r v * t)) t)) :=
  ⟨fun v ↦ Digraph.batemanPoly_source D Φ hΦ w r s v,
   fun {_ _} hu hvu m ↦ Digraph.batemanPoly_coeff_ne D Φ hΦ w r hu hvu m,
   fun {_} hu ↦ Digraph.batemanPoly_coeff_self_zero D Φ hΦ w r hu,
   fun {_} hu m ↦ Digraph.batemanPoly_coeff_self_succ D Φ hΦ w r hu m,
   fun hpu hrv ↦ Digraph.ancestorRateMult_lt_of_adj_of_eq r hΦ hpu hrv,
   fun hP hPs hPu0 u t ↦ Digraph.masterEq_eq_sum_batemanPoly D Φ hΦ w r hs hP hPs hPu0 u t,
   Digraph.hasDerivAt_sum_batemanPoly D Φ hΦ w r hs⟩

end DegeneracyFreeRecursion

/-! ### Section 3: General Bateman Recursion on All Three SU(3) Topologies -/

section Su3BatemanRecursion

/-- Every arc `u → v` in `topologicalDecayDigraph τ N` strictly decreases `topologyDepth τ N`. -/
theorem topologyDepth_lt_of_adj (τ : Topology) (N : ℕ) ⦃u v : LatticeState N⦄
    (huv : (topologicalDecayDigraph τ N).Adj u v) :
    topologyDepth τ N v < topologyDepth τ N u :=
  (isUniformlyLeveled_topologicalDecayDigraph τ N).isDepthFunction.lt_of_adj huv

/-- Generalized Bateman polynomial `Q_{u, v}(t)` multiplying `exp (-totalExitRate τ Γ v * t)` on
the `N`-atom $\mathrm{SU}(3)$ lattice for topology `τ` and single-atom rates `Γ`, initialized at
source `s`. -/
noncomputable def su3BatemanPoly (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (s u v : LatticeState N) : Polynomial ℝ :=
  Digraph.batemanPoly (topologicalDecayDigraph τ N) (topologyDepth τ N)
    (topologyDepth_lt_of_adj τ N) (decayRate τ Γ) (totalExitRate τ Γ) s u v

/-- Definitional unfolding of `su3BatemanPoly`. -/
lemma su3BatemanPoly_def (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (s u v : LatticeState N) :
    su3BatemanPoly τ Γ N s u v =
      Digraph.batemanPoly (topologicalDecayDigraph τ N) (topologyDepth τ N)
        (topologyDepth_lt_of_adj τ N) (decayRate τ Γ) (totalExitRate τ Γ) s u v := by rfl

/-- Base-case evaluation of `su3BatemanPoly` at the initial state `s`. -/
@[simp] theorem su3BatemanPoly_source (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (s v : LatticeState N) :
    su3BatemanPoly τ Γ N s s v = if v = s then 1 else 0 := by
  rw [su3BatemanPoly_def, Digraph.batemanPoly_source]

/-- `su3BatemanPoly τ Γ N s u v` vanishes whenever `v` is not an ancestor of `u` in
`topologicalDecayDigraph τ N`. -/
theorem su3BatemanPoly_eq_zero_of_not_mem_ancestors (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (N : ℕ) (s u v : LatticeState N)
    (hv : v ∉ (topologicalDecayDigraph τ N).ancestors u) :
    su3BatemanPoly τ Γ N s u v = 0 := by
  rw [su3BatemanPoly_def]
  exact Digraph.batemanPoly_eq_zero_of_not_mem_ancestors _ _ _ _ _ s u v hv

/-- Degree bound on `su3BatemanPoly`: `(su3BatemanPoly τ Γ N s u v).natDegree` is at most
`ancestorRateMult - 1` along `topologicalDecayDigraph τ N`. -/
theorem su3BatemanPoly_natDegree_le (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (s u v : LatticeState N) :
    (su3BatemanPoly τ Γ N s u v).natDegree ≤
      (topologicalDecayDigraph τ N).ancestorRateMult (totalExitRate τ Γ) u
        (totalExitRate τ Γ v) - 1 := by
  rw [su3BatemanPoly_def]
  exact Digraph.natDegree_batemanPoly_le _ _ _ _ _ s u v

/-- Off-diagonal (`v ≠ u`) coefficient update of `su3BatemanPoly`. -/
theorem su3BatemanPoly_coeff_ne (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    {s u v : LatticeState N} (hu : u ≠ s) (hvu : v ≠ u) (m : ℕ) :
    (su3BatemanPoly τ Γ N s u v).coeff m =
      if totalExitRate τ Γ v = totalExitRate τ Γ u then 0
      else
        ∑ p ∈ Finset.univ.filter (fun p ↦ (topologicalDecayDigraph τ N).Adj p u),
          decayRate τ Γ p u *
            ∑ k ∈ Finset.Icc m (su3BatemanPoly τ Γ N s p v).natDegree,
              (su3BatemanPoly τ Γ N s p v).coeff k * (-1 : ℝ) ^ (k - m) *
                ((Nat.factorial k : ℝ) /
                  ((Nat.factorial m : ℝ) *
                    (totalExitRate τ Γ u - totalExitRate τ Γ v) ^ (k - m + 1))) := by
  simp_rw [su3BatemanPoly_def]
  exact Digraph.batemanPoly_coeff_ne _ _ _ _ _ hu hvu m

/-- Constant-term (`m = 0`) diagonal coefficient update of `su3BatemanPoly`. -/
theorem su3BatemanPoly_coeff_self_zero (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    {s u : LatticeState N} (hu : u ≠ s) :
    (su3BatemanPoly τ Γ N s u u).coeff 0 =
      ∑ p ∈ Finset.univ.filter (fun p ↦ (topologicalDecayDigraph τ N).Adj p u),
        decayRate τ Γ p u *
          ∑ v' ∈ Finset.univ.filter (fun v' ↦ totalExitRate τ Γ v' ≠ totalExitRate τ Γ u),
            ∑ k ∈ Finset.range ((su3BatemanPoly τ Γ N s p v').natDegree + 1),
              (su3BatemanPoly τ Γ N s p v').coeff k * (-1 : ℝ) ^ (k + 1) *
                ((Nat.factorial k : ℝ) /
                  (totalExitRate τ Γ u - totalExitRate τ Γ v') ^ (k + 1)) := by
  simp_rw [su3BatemanPoly_def]
  exact Digraph.batemanPoly_coeff_self_zero _ _ _ _ _ hu

/-- Secular (`m + 1`) diagonal coefficient update of `su3BatemanPoly`. -/
theorem su3BatemanPoly_coeff_self_succ (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    {s u : LatticeState N} (hu : u ≠ s) (m : ℕ) :
    (su3BatemanPoly τ Γ N s u u).coeff (m + 1) =
      ∑ p ∈ Finset.univ.filter (fun p ↦ (topologicalDecayDigraph τ N).Adj p u),
        decayRate τ Γ p u *
          ∑ v' ∈ Finset.univ.filter (fun v' ↦ totalExitRate τ Γ v' = totalExitRate τ Γ u),
            (su3BatemanPoly τ Γ N s p v').coeff m / ((m + 1 : ℕ) : ℝ) := by
  simp_rw [su3BatemanPoly_def]
  exact Digraph.batemanPoly_coeff_self_succ _ _ _ _ _ hu m

/-- Closed-form generalized Bateman trajectory `∑ v ∈ ancestors u, Q_{u, v}(t) exp (-r(v) t)` on
the $\mathrm{SU}(3)$ occupation lattice for topology `τ`, rates `Γ`, and initial state `s`. -/
noncomputable def su3BatemanSol (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (s u : LatticeState N) (t : ℝ) : ℝ :=
  ∑ v ∈ (topologicalDecayDigraph τ N).ancestors u,
    (su3BatemanPoly τ Γ N s u v).eval t * Real.exp (-totalExitRate τ Γ v * t)

/-- Definitional unfolding of `su3BatemanSol`. -/
lemma su3BatemanSol_def (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (s u : LatticeState N) (t : ℝ) :
    su3BatemanSol τ Γ N s u t =
      ∑ v ∈ (topologicalDecayDigraph τ N).ancestors u,
        (su3BatemanPoly τ Γ N s u v).eval t * Real.exp (-totalExitRate τ Γ v * t) := by rfl

/-- Evaluation of `su3BatemanSol τ Γ N s u t` as an ancestor sum. -/
theorem su3BatemanSol_apply (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (s u : LatticeState N) (t : ℝ) :
    su3BatemanSol τ Γ N s u t =
      ∑ v ∈ (topologicalDecayDigraph τ N).ancestors u,
        (su3BatemanPoly τ Γ N s u v).eval t * Real.exp (-totalExitRate τ Γ v * t) := by rfl

/-- Full-lattice sum form of `su3BatemanSol`, extending the ancestor sum to `Finset.univ`. -/
theorem su3BatemanSol_eq_sum_univ (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ) (N : ℕ)
    (s u : LatticeState N) (t : ℝ) :
    su3BatemanSol τ Γ N s u t =
      ∑ v : LatticeState N,
        (su3BatemanPoly τ Γ N s u v).eval t * Real.exp (-totalExitRate τ Γ v * t) := by
  rw [su3BatemanSol_apply]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  rw [su3BatemanPoly_eq_zero_of_not_mem_ancestors τ Γ N s u v hv, Polynomial.eval_zero, zero_mul]

/-- Equivalence between `IsMasterEquationSol τ Γ p` and the digraph master-equation ODE system on
`topologicalDecayDigraph τ N` with transition weights `decayRate τ Γ` and exit rates
`totalExitRate τ Γ`. -/
theorem isMasterEquationSol_iff_digraph {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    (p : LatticeState N → ℝ → ℝ) :
    IsMasterEquationSol τ Γ p ↔
      ∀ (u : LatticeState N) (t : ℝ),
        HasDerivAt (p u)
          ((∑ q ∈ Finset.univ.filter (fun q ↦ (topologicalDecayDigraph τ N).Adj q u),
              decayRate τ Γ q u * p q t) - totalExitRate τ Γ u * p u t) t := by
  rw [isMasterEquationSol_iff]
  refine forall₂_congr fun u t ↦ ?_
  rw [masterEqRhs_eq_digraphSum, exitRate_decayRate_eq_totalExitRate]
  have hsum :
      (∑ q : LatticeState N, decayRate τ Γ q u * p q t) =
        ∑ q ∈ Finset.univ.filter (fun q ↦ (topologicalDecayDigraph τ N).Adj q u),
          decayRate τ Γ q u * p q t := by
    refine sum_eq_filter_adj_of_supp (topologicalDecayDigraph τ N) (fun x y hne ↦ ?_) p u t
    by_contra hnadj
    exact hne (decayRate_eq_zero_of_not_adj τ Γ hnadj)
  rw [hsum]

/-- Every solution `p` of the $\mathrm{SU}(3)$ Pauli master equation initialized at `1` on a
source `s` of `topologicalDecayDigraph τ N` and `0` elsewhere equals `su3BatemanSol τ Γ N s`. -/
theorem su3_masterEq_eq_bateman {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    {p : LatticeState N → ℝ → ℝ} (hp : IsMasterEquationSol τ Γ p)
    {s : LatticeState N} (hs : (topologicalDecayDigraph τ N).IsSource s)
    (hps : p s 0 = 1) (hpu : ∀ u ≠ s, p u 0 = 0) (u : LatticeState N) (t : ℝ) :
    p u t = su3BatemanSol τ Γ N s u t := by
  rw [su3BatemanSol_apply]
  simp_rw [su3BatemanPoly_def]
  exact Digraph.masterEq_eq_sum_batemanPoly (topologicalDecayDigraph τ N) (topologyDepth τ N)
    (topologyDepth_lt_of_adj τ N) (decayRate τ Γ) (totalExitRate τ Γ) hs
    ((isMasterEquationSol_iff_digraph τ Γ p).mp hp) hps hpu u t

/-- Ladder specialization of `su3_masterEq_eq_bateman`, initialized at `LatticeState.topState N`.
-/
theorem su3_masterEq_eq_bateman_ladder {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    {p : LatticeState N → ℝ → ℝ} (hp : IsMasterEquationSol .ladder Γ p)
    (hps : p (LatticeState.topState N) 0 = 1)
    (hpu : ∀ u ≠ LatticeState.topState N, p u 0 = 0) (u : LatticeState N) (t : ℝ) :
    p u t = su3BatemanSol .ladder Γ N (LatticeState.topState N) u t :=
  su3_masterEq_eq_bateman .ladder Γ hp
    ((isSource_topologicalDecayDigraph_ladder_iff N _).mpr rfl) hps hpu u t

/-- Lambda specialization of `su3_masterEq_eq_bateman`, initialized at `LatticeState.topState N`.
-/
theorem su3_masterEq_eq_bateman_lambda {N : ℕ} (Γ : Fin 3 → Fin 3 → ℝ)
    {p : LatticeState N → ℝ → ℝ} (hp : IsMasterEquationSol .lambda Γ p)
    (hps : p (LatticeState.topState N) 0 = 1)
    (hpu : ∀ u ≠ LatticeState.topState N, p u 0 = 0) (u : LatticeState N) (t : ℝ) :
    p u t = su3BatemanSol .lambda Γ N (LatticeState.topState N) u t :=
  su3_masterEq_eq_bateman .lambda Γ hp
    ((isSource_topologicalDecayDigraph_lambda_iff N _).mpr rfl) hps hpu u t

/-- Vee specialization of `su3_masterEq_eq_bateman`, initialized at
`LatticeState.veeInitialState a b hab` for `a + b = N`. -/
theorem su3_masterEq_eq_bateman_vee {N a b : ℕ} (hab : a + b = N) (Γ : Fin 3 → Fin 3 → ℝ)
    {p : LatticeState N → ℝ → ℝ} (hp : IsMasterEquationSol .vee Γ p)
    (hps : p (LatticeState.veeInitialState a b hab) 0 = 1)
    (hpu : ∀ u ≠ LatticeState.veeInitialState a b hab, p u 0 = 0)
    (u : LatticeState N) (t : ℝ) :
    p u t = su3BatemanSol .vee Γ N (LatticeState.veeInitialState a b hab) u t :=
  su3_masterEq_eq_bateman .vee Γ hp
    ((isSource_topologicalDecayDigraph_vee_iff N _).mpr
      (LatticeState.veeInitialState_q_two a b hab))
    hps hpu u t

/-- Initial condition of `su3BatemanSol` at `t = 0` for any source `s`. -/
theorem su3BatemanSol_initial {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    {s : LatticeState N} (hs : (topologicalDecayDigraph τ N).IsSource s) (u : LatticeState N) :
    su3BatemanSol τ Γ N s u 0 = if u = s then 1 else 0 := by
  rw [su3BatemanSol_apply]
  simp_rw [su3BatemanPoly_def]
  exact (Digraph.hasDerivAt_sum_batemanPoly (topologicalDecayDigraph τ N) (topologyDepth τ N)
    (topologyDepth_lt_of_adj τ N) (decayRate τ Γ) (totalExitRate τ Γ) hs).1 u

/-- `su3BatemanSol τ Γ N s` is a global solution to the $\mathrm{SU}(3)$ Pauli master equation for
any source `s` of `topologicalDecayDigraph τ N`. -/
theorem su3BatemanSol_isMasterEquationSol {N : ℕ} (τ : Topology) (Γ : Fin 3 → Fin 3 → ℝ)
    {s : LatticeState N} (hs : (topologicalDecayDigraph τ N).IsSource s) :
    IsMasterEquationSol τ Γ (su3BatemanSol τ Γ N s) := by
  rw [isMasterEquationSol_iff_digraph]
  intro u t
  have hpt : ∀ q tau, su3BatemanSol τ Γ N s q tau =
      ∑ v ∈ (topologicalDecayDigraph τ N).ancestors q,
        (Digraph.batemanPoly (topologicalDecayDigraph τ N) (topologyDepth τ N)
          (topologyDepth_lt_of_adj τ N) (decayRate τ Γ) (totalExitRate τ Γ) s q v).eval tau *
          Real.exp (-totalExitRate τ Γ v * tau) := fun q tau ↦ by
    rw [su3BatemanSol_apply]; simp_rw [su3BatemanPoly_def]
  have hsol : su3BatemanSol τ Γ N s u = fun tau ↦
      ∑ v ∈ (topologicalDecayDigraph τ N).ancestors u,
        (Digraph.batemanPoly (topologicalDecayDigraph τ N) (topologyDepth τ N)
          (topologyDepth_lt_of_adj τ N) (decayRate τ Γ) (totalExitRate τ Γ) s u v).eval tau *
          Real.exp (-totalExitRate τ Γ v * tau) := funext (hpt u)
  rw [hsol]
  simp_rw [hpt _ t]
  exact (Digraph.hasDerivAt_sum_batemanPoly (topologicalDecayDigraph τ N)
    (topologyDepth τ N) (topologyDepth_lt_of_adj τ N) (decayRate τ Γ)
    (totalExitRate τ Γ) hs).2 u t

end Su3BatemanRecursion

/-! ### Section 4: Two-Parent Structure and Concrete Secular Multiplicity Witnesses -/

section TwoParentsAndWitnesses

private theorem channel_parents_filter {N : ℕ} {m n : Fin 3} (hmn : m ≠ n)
    (u : LatticeState N) :
    (Finset.univ.filter fun p : LatticeState N ↦ (channelDigraph m n N).Adj p u) =
      if hn : 1 ≤ u.q n then {u.predState m n hmn hn} else ∅ := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, channelDigraph_adj]
  by_cases hn : 1 ≤ u.q n
  · rw [dite_eq_left hn, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hm, rfl⟩
      exact (p.predState_stepState m n hmn hm).symm
    · rintro rfl
      exact ⟨hmn, u.one_le_q_left_predState m n hmn hn, (u.stepState_predState m n hmn hn).symm⟩
  · rw [dite_eq_right hn]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨_, hm, heq⟩
    have hq : u.q n = p.q n + 1 := by rw [heq, LatticeState.stepState_q_self_right]
    omega

private theorem pair_topology_parents_filter {N : ℕ} {τ : Topology} {m₁ n₁ m₂ n₂ : Fin 3}
    (hch : τ.channels = {(m₁, n₁), (m₂, n₂)}) (u : LatticeState N) :
    (Finset.univ.filter fun p : LatticeState N ↦ (topologicalDecayDigraph τ N).Adj p u) =
      (Finset.univ.filter fun p : LatticeState N ↦ (channelDigraph m₁ n₁ N).Adj p u) ∪
        (Finset.univ.filter fun p : LatticeState N ↦ (channelDigraph m₂ n₂ N).Adj p u) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [topologicalDecayDigraph_def]
  dsimp only
  rw [hch]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]

/-- Exact parent set `(q₁ + 1, q₂ - 1, q₃)` and `(q₁, q₂ + 1, q₃ - 1)` of an interior state `u`
(`1 ≤ u.q 1`, `1 ≤ u.q 2`) in the Ladder topology. -/
theorem ladder_parents_filter {N : ℕ} {u : LatticeState N} (h1 : 1 ≤ u.q 1) (h2 : 1 ≤ u.q 2) :
    (Finset.univ.filter fun p : LatticeState N ↦ (topologicalDecayDigraph .ladder N).Adj p u) =
      {u.predState 0 1 (by decide) h1, u.predState 1 2 (by decide) h2} := by
  rw [pair_topology_parents_filter rfl u, channel_parents_filter (by decide) u,
    channel_parents_filter (by decide) u, dite_eq_left h1, dite_eq_left h2,
    Finset.insert_eq, Finset.union_singleton]

/-- Every interior Ladder state (`1 ≤ u.q 1`, `1 ≤ u.q 2`) has exactly `2` parents. -/
theorem card_ladder_parents_interior {N : ℕ} {u : LatticeState N}
    (h1 : 1 ≤ u.q 1) (h2 : 1 ≤ u.q 2) :
    (Finset.univ.filter fun p : LatticeState N ↦
      (topologicalDecayDigraph .ladder N).Adj p u).card = 2 := by
  rw [ladder_parents_filter h1 h2]
  refine Finset.card_pair fun heq ↦ ?_
  have h0 := congrArg (fun s : LatticeState N ↦ s.q 0) heq
  rw [LatticeState.predState_q_self_left, LatticeState.predState_q_of_ne _ (by decide) h2
    (by decide) (by decide)] at h0
  omega

/-- Exact parent set `(q₁ + 1, q₂ - 1, q₃)` and `(q₁ + 1, q₂, q₃ - 1)` of an interior state `u`
(`1 ≤ u.q 1`, `1 ≤ u.q 2`) in the Lambda topology. -/
theorem lambda_parents_filter {N : ℕ} {u : LatticeState N} (h1 : 1 ≤ u.q 1) (h2 : 1 ≤ u.q 2) :
    (Finset.univ.filter fun p : LatticeState N ↦ (topologicalDecayDigraph .lambda N).Adj p u) =
      {u.predState 0 1 (by decide) h1, u.predState 0 2 (by decide) h2} := by
  rw [pair_topology_parents_filter rfl u, channel_parents_filter (by decide) u,
    channel_parents_filter (by decide) u, dite_eq_left h1, dite_eq_left h2,
    Finset.insert_eq, Finset.union_singleton]

/-- Every interior Lambda state (`1 ≤ u.q 1`, `1 ≤ u.q 2`) has exactly `2` parents. -/
theorem card_lambda_parents_interior {N : ℕ} {u : LatticeState N}
    (h1 : 1 ≤ u.q 1) (h2 : 1 ≤ u.q 2) :
    (Finset.univ.filter fun p : LatticeState N ↦
      (topologicalDecayDigraph .lambda N).Adj p u).card = 2 := by
  rw [lambda_parents_filter h1 h2]
  refine Finset.card_pair fun heq ↦ ?_
  have hq1 := congrArg (fun s : LatticeState N ↦ s.q 1) heq
  rw [LatticeState.predState_q_self_right, LatticeState.predState_q_of_ne _ (by decide) h2
    (by decide) (by decide)] at hq1
  omega

/-- Exact parent set `(q₁ + 1, q₂, q₃ - 1)` and `(q₁, q₂ + 1, q₃ - 1)` of a Vee state `u` with
`1 ≤ u.q 2`. -/
theorem vee_parents_filter {N : ℕ} {u : LatticeState N} (h2 : 1 ≤ u.q 2) :
    (Finset.univ.filter fun p : LatticeState N ↦ (topologicalDecayDigraph .vee N).Adj p u) =
      {u.predState 0 2 (by decide) h2, u.predState 1 2 (by decide) h2} := by
  rw [pair_topology_parents_filter rfl u, channel_parents_filter (by decide) u,
    channel_parents_filter (by decide) u, dite_eq_left h2, dite_eq_left h2,
    Finset.insert_eq, Finset.union_singleton]

/-- Every Vee state with `1 ≤ u.q 2` (in particular every interior state) has exactly `2` parents.
-/
theorem card_vee_parents_interior {N : ℕ} {u : LatticeState N} (h2 : 1 ≤ u.q 2) :
    (Finset.univ.filter fun p : LatticeState N ↦
      (topologicalDecayDigraph .vee N).Adj p u).card = 2 := by
  rw [vee_parents_filter h2]
  refine Finset.card_pair fun heq ↦ ?_
  have h0 := congrArg (fun s : LatticeState N ↦ s.q 0) heq
  rw [LatticeState.predState_q_self_left, LatticeState.predState_q_of_ne _ (by decide) h2
    (by decide) (by decide)] at h0
  omega

private theorem totalExitRate_ladder_darkState (N k : ℕ) (hk : k ≤ N) (Γ : Fin 3 → Fin 3 → ℝ) :
    totalExitRate .ladder Γ (LatticeState.darkState N k hk) =
      Γ 2 1 * (k : ℝ) * (((N - k : ℕ) : ℝ) + 1) := by
  rw [totalExitRate_ladder, LatticeState.darkState_q_zero, LatticeState.darkState_q_one,
    LatticeState.darkState_q_two]
  simp

private theorem darkState_step_ladder (N j : ℕ) (hj : j + 1 ≤ N) :
    (topologicalDecayDigraph .ladder N).Adj
      (LatticeState.darkState N (j + 1) hj) (LatticeState.darkState N j (by omega)) := by
  have hm : 1 ≤ (LatticeState.darkState N (j + 1) hj).q 1 := by
    rw [LatticeState.darkState_q_one]; omega
  refine ⟨(1, 2), by simp, by decide, hm, ?_⟩
  ext i
  rcases i with ⟨_ | _ | _ | _, _⟩
  · change (LatticeState.darkState N j (by omega)).q 0 =
      ((LatticeState.darkState N (j + 1) hj).stepState 1 2 (by decide) hm).q 0
    rw [LatticeState.stepState_q_of_ne _ (by decide) hm (by decide) (by decide),
      LatticeState.darkState_q_zero, LatticeState.darkState_q_zero]
  · change (LatticeState.darkState N j (by omega)).q 1 =
      ((LatticeState.darkState N (j + 1) hj).stepState 1 2 (by decide) hm).q 1
    rw [LatticeState.stepState_q_self_left, LatticeState.darkState_q_one,
      LatticeState.darkState_q_one]
    omega
  · change (LatticeState.darkState N j (by omega)).q 2 =
      ((LatticeState.darkState N (j + 1) hj).stepState 1 2 (by decide) hm).q 2
    rw [LatticeState.stepState_q_self_right, LatticeState.darkState_q_two,
      LatticeState.darkState_q_two]
    omega
  · omega

private theorem darkState_reflTransGen_ladder (N : ℕ) :
    ∀ d j : ℕ, ∀ (hi : j + d ≤ N) (hj : j ≤ N),
      Relation.ReflTransGen (topologicalDecayDigraph .ladder N).Adj
        (LatticeState.darkState N (j + d) hi) (LatticeState.darkState N j hj)
  | 0, j, hi, hj => by
      have heq : LatticeState.darkState N (j + 0) hi = LatticeState.darkState N j hj := by
        ext i; rcases i with ⟨_ | _ | _ | _, _⟩ <;> simp
      rw [heq]
  | d + 1, j, hi, hj => by
      have hi' : j + 1 + d ≤ N := by omega
      have hj' : j + 1 ≤ N := by omega
      have h1 := darkState_reflTransGen_ladder N d (j + 1) hi' hj'
      have heq : LatticeState.darkState N (j + (d + 1)) hi =
          LatticeState.darkState N (j + 1 + d) hi' := by
        ext i; rcases i with ⟨_ | _ | _ | _, _⟩ <;>
          [simp; (simp; omega); (simp; omega); omega]
      rw [heq]
      exact h1.tail (darkState_step_ladder N j hj')

/-- Boundary palindrome secular degeneracy on Ladder row `q₁ = 0`: for every `N ≥ 2` and
`k : Fin (N / 2)`, `darkState N (N - k.1) _` is a distinct ancestor of `darkState N (k.1 + 1) _`
with identical `totalExitRate .ladder Γ`, forcing `ancestorRateMult ≥ 2` for all rate parameters
`Γ`. -/
theorem ladder_boundary_palindrome_ancestorRateMult_ge_two {N : ℕ} (_ : 2 ≤ N)
    (k : Fin (N / 2)) (Γ : Fin 3 → Fin 3 → ℝ) :
    LatticeState.darkState N (N - k.1) (Nat.sub_le N k.1) ∈
        (topologicalDecayDigraph .ladder N).ancestors
          (LatticeState.darkState N (k.1 + 1) (by have := k.2; omega)) ∧
      totalExitRate .ladder Γ (LatticeState.darkState N (N - k.1) (Nat.sub_le N k.1)) =
        totalExitRate .ladder Γ (LatticeState.darkState N (k.1 + 1) (by have := k.2; omega)) ∧
      2 ≤ (topologicalDecayDigraph .ladder N).ancestorRateMult (totalExitRate .ladder Γ)
        (LatticeState.darkState N (k.1 + 1) (by have := k.2; omega))
        (totalExitRate .ladder Γ
          (LatticeState.darkState N (k.1 + 1) (by have := k.2; omega))) := by
  have hk_lt : k.1 < N / 2 := k.2
  have hsplit : k.1 + 1 < N - k.1 := by omega
  have hi : N - k.1 ≤ N := Nat.sub_le N k.1
  have hj : k.1 + 1 ≤ N := by omega
  have hanc : LatticeState.darkState N (N - k.1) hi ∈
      (topologicalDecayDigraph .ladder N).ancestors (LatticeState.darkState N (k.1 + 1) hj) := by
    rw [Digraph.mem_ancestors_iff]
    have heq : LatticeState.darkState N (N - k.1) hi =
        LatticeState.darkState N (k.1 + 1 + (N - k.1 - (k.1 + 1))) (by omega) := by
      ext i; rcases i with ⟨_ | _ | _ | _, _⟩ <;> [simp; (simp; omega); (simp; omega); omega]
    rw [heq]
    exact darkState_reflTransGen_ladder N (N - k.1 - (k.1 + 1)) (k.1 + 1) (by omega) hj
  have hrate : totalExitRate .ladder Γ (LatticeState.darkState N (N - k.1) hi) =
      totalExitRate .ladder Γ (LatticeState.darkState N (k.1 + 1) hj) := by
    rw [totalExitRate_ladder_darkState, totalExitRate_ladder_darkState,
      Nat.sub_sub_self (by omega : k.1 ≤ N), Nat.cast_sub (by omega : k.1 ≤ N),
      Nat.cast_sub hj, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨hanc, hrate, ?_⟩
  classical
  rw [Digraph.ancestorRateMult_apply]
  let src := LatticeState.darkState N (N - k.1) hi
  let tgt := LatticeState.darkState N (k.1 + 1) hj
  have hne : src ≠ tgt := fun heq ↦ by
    have hq1 := congrArg (fun s : LatticeState N ↦ s.q 1) heq
    simp only [src, tgt, LatticeState.darkState_q_one] at hq1
    omega
  have hsub : ({src, tgt} : Finset (LatticeState N)) ⊆
      ((topologicalDecayDigraph .ladder N).ancestors tgt).filter
        (fun v ↦ totalExitRate .ladder Γ v = totalExitRate .ladder Γ tgt) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hanc, hrate⟩
    · exact Finset.mem_filter.mpr ⟨Digraph.self_mem_ancestors _ _, rfl⟩
  exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)

/-- Reflection partner `(2, m - 1, m - 1)` of `topState (2 * m)` in the even-`N` Lambda lattice
(`N = 2 * m`, `1 ≤ m`). -/
def lambdaPartnerState (m : ℕ) (hm : 1 ≤ m) : LatticeState (2 * m) where
  q := ![2, m - 1, m - 1]
  sum_eq := by dsimp; omega

/-- Definitional unfolding of `lambdaPartnerState`. -/
lemma lambdaPartnerState_def (m : ℕ) (hm : 1 ≤ m) :
    lambdaPartnerState m hm = ⟨![2, m - 1, m - 1], by dsimp; omega⟩ := by rfl

/-- Occupation `q₁` of `lambdaPartnerState m hm` equals `2`. -/
@[simp] theorem lambdaPartnerState_q_zero (m : ℕ) (hm : 1 ≤ m) :
    (lambdaPartnerState m hm).q 0 = 2 := by rfl

/-- Occupation `q₂` of `lambdaPartnerState m hm` equals `m - 1`. -/
@[simp] theorem lambdaPartnerState_q_one (m : ℕ) (hm : 1 ≤ m) :
    (lambdaPartnerState m hm).q 1 = m - 1 := by rfl

/-- Occupation `q₃` of `lambdaPartnerState m hm` equals `m - 1`. -/
@[simp] theorem lambdaPartnerState_q_two (m : ℕ) (hm : 1 ≤ m) :
    (lambdaPartnerState m hm).q 2 = m - 1 := by rfl

private theorem topState_reflTransGen_lambda_row (N : ℕ) :
    ∀ k : ℕ, ∀ hk : k ≤ N,
      Relation.ReflTransGen (topologicalDecayDigraph .lambda N).Adj
        (LatticeState.topState N) ⟨![N - k, k, 0], by dsimp; omega⟩
  | 0, hk => by
      have heq : (⟨![N - 0, 0, 0], by simp⟩ : LatticeState N) =
          LatticeState.topState N := by
        ext i; rcases i with ⟨_ | _ | _ | _, _⟩ <;> [simp; simp; simp; omega]
      rw [heq]
  | k + 1, hk => by
      let prev : LatticeState N := ⟨![N - k, k, 0], by dsimp; omega⟩
      have hm : 1 ≤ prev.q 0 := by dsimp [prev]; omega
      have hadj : (topologicalDecayDigraph .lambda N).Adj
          prev ⟨![N - (k + 1), k + 1, 0], by dsimp; omega⟩ := by
        refine ⟨(0, 1), by simp, by decide, hm, ?_⟩
        ext i
        rcases i with ⟨_ | _ | _ | _, _⟩ <;>
          [ (change N - (k + 1) = (prev.stepState 0 1 (by decide) hm).q 0;
             rw [LatticeState.stepState_q_self_left]; dsimp [prev]; omega);
            (change k + 1 = (prev.stepState 0 1 (by decide) hm).q 1;
             rw [LatticeState.stepState_q_self_right]; rfl);
            (change 0 = (prev.stepState 0 1 (by decide) hm).q 2;
             rw [LatticeState.stepState_q_of_ne _ (by decide) hm (by decide) (by decide)]; rfl);
            omega ]
      exact (topState_reflTransGen_lambda_row N k (by omega)).tail hadj

private theorem lambda_col_reflTransGen (N b c : ℕ) (hbc : b + c ≤ N) :
    ∀ l : ℕ, ∀ hl : l ≤ c,
      Relation.ReflTransGen (topologicalDecayDigraph .lambda N).Adj
        ⟨![N - b, b, 0], by dsimp; omega⟩ ⟨![N - b - l, b, l], by dsimp; omega⟩
  | 0, hl => by
      have heq : (⟨![N - b - 0, b, 0], by dsimp; omega⟩ : LatticeState N) =
          ⟨![N - b, b, 0], by dsimp; omega⟩ := by
        ext i; rcases i with ⟨_ | _ | _ | _, _⟩ <;> [simp; simp; simp; omega]
      rw [heq]
  | l + 1, hl => by
      let prev : LatticeState N := ⟨![N - b - l, b, l], by dsimp; omega⟩
      have hm : 1 ≤ prev.q 0 := by dsimp [prev]; omega
      have hadj : (topologicalDecayDigraph .lambda N).Adj
          prev ⟨![N - b - (l + 1), b, l + 1], by dsimp; omega⟩ := by
        refine ⟨(0, 2), by simp, by decide, hm, ?_⟩
        ext i
        rcases i with ⟨_ | _ | _ | _, _⟩ <;>
          [ (change N - b - (l + 1) = (prev.stepState 0 2 (by decide) hm).q 0;
             rw [LatticeState.stepState_q_self_left]; dsimp [prev]; omega);
            (change b = (prev.stepState 0 2 (by decide) hm).q 1;
             rw [LatticeState.stepState_q_of_ne _ (by decide) hm (by decide) (by decide)]; rfl);
            (change l + 1 = (prev.stepState 0 2 (by decide) hm).q 2;
             rw [LatticeState.stepState_q_self_right]; rfl);
            omega ]
      exact (lambda_col_reflTransGen N b c hbc l (by omega)).tail hadj

/-- In `topologicalDecayDigraph .lambda N`, `LatticeState.topState N` is an ancestor of every
occupation state `u : LatticeState N`. -/
theorem topState_mem_ancestors_lambda (N : ℕ) (u : LatticeState N) :
    LatticeState.topState N ∈ (topologicalDecayDigraph .lambda N).ancestors u := by
  rw [Digraph.mem_ancestors_iff]
  have hsum := u.sum_eq
  have h1 := topState_reflTransGen_lambda_row N (u.q 1) (by omega)
  have h2 := lambda_col_reflTransGen N (u.q 1) (u.q 2) (by omega) (u.q 2) le_rfl
  have heq : (⟨![N - u.q 1 - u.q 2, u.q 1, u.q 2], by dsimp; omega⟩ : LatticeState N) = u := by
    ext i
    rcases i with ⟨_ | _ | _ | _, _⟩ <;> [ (dsimp; omega); rfl; rfl; omega ]
  rw [heq] at h2
  exact h1.trans h2

/-- Inter-row reflection secular degeneracy on even-`N` Lambda lattices (`N = 2 * m`, `m ≥ 2`):
`topState (2 * m)` is an ancestor of `lambdaPartnerState m _` (`(2, m - 1, m - 1)`) with
identical `totalExitRate .lambda Γ`, forcing `ancestorRateMult ≥ 2` at all rate values `Γ`. -/
theorem lambda_source_partner_ancestorRateMult_ge_two {m : ℕ} (hm : 2 ≤ m)
    (Γ : Fin 3 → Fin 3 → ℝ) :
    LatticeState.topState (2 * m) ∈
        (topologicalDecayDigraph .lambda (2 * m)).ancestors (lambdaPartnerState m (by omega)) ∧
      totalExitRate .lambda Γ (LatticeState.topState (2 * m)) =
        totalExitRate .lambda Γ (lambdaPartnerState m (by omega)) ∧
      2 ≤ (topologicalDecayDigraph .lambda (2 * m)).ancestorRateMult (totalExitRate .lambda Γ)
        (lambdaPartnerState m (by omega))
        (totalExitRate .lambda Γ (lambdaPartnerState m (by omega))) := by
  let u := lambdaPartnerState m (by omega)
  have hanc : LatticeState.topState (2 * m) ∈
      (topologicalDecayDigraph .lambda (2 * m)).ancestors u :=
    topState_mem_ancestors_lambda (2 * m) u
  have hrate : totalExitRate .lambda Γ (LatticeState.topState (2 * m)) =
      totalExitRate .lambda Γ u := by
    rw [totalExitRate_lambda, totalExitRate_lambda,
      LatticeState.topState_q_zero, LatticeState.topState_q_one, LatticeState.topState_q_two,
      lambdaPartnerState_q_zero, lambdaPartnerState_q_one, lambdaPartnerState_q_two,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_mul, Nat.cast_ofNat]
    push_cast
    ring
  refine ⟨hanc, hrate, ?_⟩
  classical
  rw [Digraph.ancestorRateMult_apply]
  have hne : LatticeState.topState (2 * m) ≠ u := fun heq ↦ by
    have hq0 := congrArg (fun s : LatticeState (2 * m) ↦ s.q 0) heq
    simp only [u, LatticeState.topState_q_zero, lambdaPartnerState_q_zero] at hq0
    omega
  have hsub : ({LatticeState.topState (2 * m), u} : Finset (LatticeState (2 * m))) ⊆
      ((topologicalDecayDigraph .lambda (2 * m)).ancestors u).filter
        (fun v ↦ totalExitRate .lambda Γ v = totalExitRate .lambda Γ u) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hanc, hrate⟩
    · exact Finset.mem_filter.mpr ⟨Digraph.self_mem_ancestors _ _, rfl⟩
  exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)

/-- Exact identification of the single-atom (`N = 1`) homogeneous Ladder trajectory
`singleAtomLadderTrajectory γ` with `su3BatemanSol .ladder (fun _ _ ↦ γ) 1 (topState 1)`. -/
theorem singleAtomLadderTrajectory_eq_su3BatemanSol (γ : ℝ) (u : LatticeState 1) (t : ℝ) :
    singleAtomLadderTrajectory γ u t =
      su3BatemanSol .ladder (fun _ _ ↦ γ) 1 (LatticeState.topState 1) u t := by
  refine su3_masterEq_eq_bateman_ladder (fun _ _ ↦ γ)
    (singleAtomLadderTrajectory_isMasterEquationSol γ) ?_ ?_ u t
  · rw [singleAtomLadderTrajectory_apply, LatticeState.topState_q_zero, ite_eq_left rfl]
    simp
  · intro s hs
    have hsum := s.sum_eq
    have hq0 : s.q 0 = 0 := by
      by_contra hne
      have h1 : s.q 1 = 0 := by omega
      have h2 : s.q 2 = 0 := by omega
      exact hs ((LatticeState.eq_topState_iff s).mpr ⟨h1, h2⟩)
    rw [singleAtomLadderTrajectory_apply, hq0, ite_eq_right (by omega)]
    split_ifs <;> simp

/-- Secular term witness on `N = 1`: `su3BatemanSol` evaluates to `γ * t * Real.exp (-γ * t)` at
the intermediate state `(0, 1, 0)`. -/
theorem su3BatemanSol_singleAtom_ladder_mid (γ t : ℝ) :
    su3BatemanSol .ladder (fun _ _ ↦ γ) 1 (LatticeState.topState 1)
      (LatticeState.darkState 1 1 le_rfl) t = γ * t * Real.exp (-γ * t) := by
  rw [← singleAtomLadderTrajectory_eq_su3BatemanSol, singleAtomLadderTrajectory_apply,
    LatticeState.darkState_q_zero, ite_eq_right (by omega), LatticeState.darkState_q_one,
    ite_eq_left rfl]

/-- Ground-state population on `N = 1`: `su3BatemanSol` evaluates to
`1 - (1 + γ * t) * Real.exp (-γ * t)` at `(0, 0, 1)`. -/
theorem su3BatemanSol_singleAtom_ladder_ground (γ t : ℝ) :
    su3BatemanSol .ladder (fun _ _ ↦ γ) 1 (LatticeState.topState 1)
      (LatticeState.groundState 1) t = 1 - (1 + γ * t) * Real.exp (-γ * t) := by
  rw [← singleAtomLadderTrajectory_eq_su3BatemanSol, singleAtomLadderTrajectory_apply,
    LatticeState.groundState_q_zero, ite_eq_right (by omega), LatticeState.groundState_q_one,
    ite_eq_right (by omega)]

end TwoParentsAndWitnesses

end Papers.arxiv_2608_22664
