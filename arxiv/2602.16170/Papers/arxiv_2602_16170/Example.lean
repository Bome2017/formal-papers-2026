module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Salazar, Abraham Duarte, Mauricio G.
   C. Resende, J. Manuel Colmenar, "Metaheuristic algorithms for the induced P-median problem
   with upgrades", arXiv:2602.16170v1, https://arxiv.org/abs/2602.16170v1, DOI:
   https://doi.org/10.1016/j.knosys.2026.115579. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16170.Heuristics
public import Papers.arxiv_2602_16170.SearchSpaceGraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Induced *p*-Median Problem with Upgrades: Worked Instance of Figures 1–2

Formalization of the 5-vertex, 9-arc instance from Figures 1–2 (`IpMU.tex`, lines 332–348;
`EJemploIpMU.pdf`, `SOlutionIpMU.drawio.pdf`) of Sergio Salazar, Abraham Duarte, Mauricio G. C.
Resende, and J. Manuel Colmenar, *Metaheuristic algorithms for the induced $p$-median problem with
upgrades* (`IpMU.tex`, arXiv:2602.16170v1):
1. Figure 1 digraph (`fig1Adj`, `fig1Quiver`, `fig1Time`, `fig1Cost`, `fig1Demand`) on `Fin 5`
   (`0 = A, 1 = B, 2 = C, 3 = D, 4 = E`), `c^1 > 0`, `c^2 > 0`, `\omega = 1`, `B = 2`, `p = 2`,
   and `fig1StronglyConnected`.
2. All-pairs shortest `c^1`-paths via `Quiver.IsFeasiblePotential` and complementary slackness.
3. Figure 2 optimal solution `S^\star = \{0, 1\}` (`serveMedian`, `edgeUpgradeWeight`, `relaxEdges`
   allocating `2` to `(0, 4)`, objective `7`, `IsIpMUSolFeasible`, `IsIpMUMilpFeasible`).
4. Exhaustive evaluation of all 10 subsets, unique global minimum `7`, MILP lower bound (including
   `{3, 4}`), and unique MILP optimality.
5. Search Space Graph (`localOptCount = 1`, `arcCount = 9`, `Nat.card WCC = 1`) and convergence of
   `localSearch` and `grasp` to `{0, 1}` with objective `7`.

## Main declarations

- `Papers.arxiv_2602_16170.fig1Adj`, `fig1Quiver`, `instFintypeFig1Hom`,
  `instDecidableEqFig1Hom`, `fig1Time`, `fig1Cost`, `fig1Demand`, `fig1Time_pos`,
  `fig1Time_nonneg`, `fig1Cost_pos`, `fig1Demand_pos`, `fig1StronglyConnected`,
  `fig1_fastestTime_values`, `fig1_fastestCost_values`, `fig1_fastestArcs_values`,
  `fig1_serveMedian_01`, `fig1_edgeUpgradeWeight_01`, `fig1_relaxEdges_01`,
  `fig1_evalMedians_01`, `fig1_sol01_feasible`, `fig1_evalMedians_all_pairs`,
  `fig1_globalMin_evalMedians`, `fig1_evalMedians_eq_seven_iff`,
  `fig1_evalMedians_le_ipmuObjective`, `fig1_milp_lower_bound`, `fig1_milp_unique_opt`,
  `fig1_ssg_unique_localOpt`, `fig1_localSearch_eq`, `fig1_grasp_eq`.

## Source correspondence

- `IpMU.tex` (`\label{fig:ejemplo}`,
  lines 332–348).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_16170

open PaperLib

/-! ### Bi-weighted digraph instance of Figure 1 -/

section Fig1Adjacency

/-- Boolean adjacency predicate for the 9 directed arcs of Figure 1 on `Fin 5`
(`0 = A, 1 = B, 2 = C, 3 = D, 4 = E`). -/
def fig1Adj (u v : Fin 5) : Bool :=
  match u.1, v.1 with
  | 0, 1 => true | 1, 2 => true | 2, 0 => true | 0, 2 => true | 0, 4 => true
  | 4, 0 => true | 4, 2 => true | 4, 3 => true | 3, 2 => true | _, _ => false

/-- Definitional unfolding of `Papers.arxiv_2602_16170.fig1Adj`. -/
lemma fig1Adj_def (u v : Fin 5) : fig1Adj u v = match u.1, v.1 with
    | 0, 1 => true | 1, 2 => true | 2, 0 => true | 0, 2 => true | 0, 4 => true
    | 4, 0 => true | 4, 2 => true | 4, 3 => true | 3, 2 => true | _, _ => false := rfl

/-- Directed quiver `fig1Quiver` on `Fin 5` induced by `fig1Adj`. -/
@[instance_reducible] def fig1Quiver : Quiver (Fin 5) where
  Hom u v := PLift (fig1Adj u v = true)

/-- Definitional unfolding of `Papers.arxiv_2602_16170.fig1Quiver`. -/
lemma fig1Quiver_def :
    fig1Quiver = ⟨fun u v : Fin 5 ↦ PLift (fig1Adj u v = true)⟩ := rfl

end Fig1Adjacency

attribute [local instance] fig1Quiver

/-- Finite arrow-type instance for `fig1Quiver` on `Fin 5`. -/
local instance instFintypeFig1Hom (a b : Fin 5) : Fintype (a ⟶ b) :=
  inferInstanceAs (Fintype (PLift (fig1Adj a b = true)))

/-- Decidable equality for arrows in `fig1Quiver` on `Fin 5`. -/
local instance instDecidableEqFig1Hom (a b : Fin 5) : DecidableEq (a ⟶ b) :=
  fun x y ↦ isTrue (by cases x; cases y; rfl)

section Fig1Instance

private def fig1TimeNat (u v : Fin 5) : ℕ := match u.1, v.1 with
  | 0, 1 => 1 | 1, 2 => 2 | 2, 0 => 6 | 0, 2 => 4 | 0, 4 => 8
  | 4, 0 => 3 | 4, 2 => 5 | 4, 3 => 8 | 3, 2 => 5 | _, _ => 0

private def fig1CostNat (u v : Fin 5) : ℕ := match u.1, v.1 with
  | 0, 1 => 4 | 1, 2 => 3 | 2, 0 => 9 | 0, 2 => 7 | 0, 4 => 3
  | 4, 0 => 9 | 4, 2 => 1 | 4, 3 => 2 | 3, 2 => 6 | _, _ => 0

/-- Traversal time `c^1` on the directed arcs of `fig1Quiver`. -/
def fig1Time (a : Arc (Fin 5)) : ℝ := match a.1.1, a.2.1.1 with
  | 0, 1 => 1 | 1, 2 => 2 | 2, 0 => 6 | 0, 2 => 4 | 0, 4 => 8
  | 4, 0 => 3 | 4, 2 => 5 | 4, 3 => 8 | 3, 2 => 5 | _, _ => 0

/-- Definitional unfolding of `Papers.arxiv_2602_16170.fig1Time`. -/
lemma fig1Time_def (a : Arc (Fin 5)) : fig1Time a = match a.1.1, a.2.1.1 with
    | 0, 1 => 1 | 1, 2 => 2 | 2, 0 => 6 | 0, 2 => 4 | 0, 4 => 8
    | 4, 0 => 3 | 4, 2 => 5 | 4, 3 => 8 | 3, 2 => 5 | _, _ => 0 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_16170.fig1Time` on an arc `⟨u, v, e⟩`. -/
@[simp, grind =] lemma fig1Time_mk {u v : Fin 5} (e : u ⟶ v) :
    fig1Time ⟨u, v, e⟩ = match u.1, v.1 with
      | 0, 1 => 1 | 1, 2 => 2 | 2, 0 => 6 | 0, 2 => 4 | 0, 4 => 8
      | 4, 0 => 3 | 4, 2 => 5 | 4, 3 => 8 | 3, 2 => 5 | _, _ => 0 := rfl

/-- Unit transport cost `c^2` (and upgrade capacity `u`) on the arcs of `fig1Quiver`. -/
def fig1Cost (a : Arc (Fin 5)) : ℝ := match a.1.1, a.2.1.1 with
  | 0, 1 => 4 | 1, 2 => 3 | 2, 0 => 9 | 0, 2 => 7 | 0, 4 => 3
  | 4, 0 => 9 | 4, 2 => 1 | 4, 3 => 2 | 3, 2 => 6 | _, _ => 0

/-- Definitional unfolding of `Papers.arxiv_2602_16170.fig1Cost`. -/
lemma fig1Cost_def (a : Arc (Fin 5)) : fig1Cost a = match a.1.1, a.2.1.1 with
    | 0, 1 => 4 | 1, 2 => 3 | 2, 0 => 9 | 0, 2 => 7 | 0, 4 => 3
    | 4, 0 => 9 | 4, 2 => 1 | 4, 3 => 2 | 3, 2 => 6 | _, _ => 0 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_16170.fig1Cost` on an arc `⟨u, v, e⟩`. -/
@[simp, grind =] lemma fig1Cost_mk {u v : Fin 5} (e : u ⟶ v) :
    fig1Cost ⟨u, v, e⟩ = match u.1, v.1 with
      | 0, 1 => 4 | 1, 2 => 3 | 2, 0 => 9 | 0, 2 => 7 | 0, 4 => 3
      | 4, 0 => 9 | 4, 2 => 1 | 4, 3 => 2 | 3, 2 => 6 | _, _ => 0 := rfl

/-- Uniform unit client demand `\omega_i = 1` on `Fin 5`. -/
def fig1Demand (_ : Fin 5) : ℝ := 1

/-- Definitional unfolding of `Papers.arxiv_2602_16170.fig1Demand`. -/
lemma fig1Demand_def (i : Fin 5) : fig1Demand i = 1 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2602_16170.fig1Demand`. -/
@[simp, grind =] lemma fig1Demand_apply (i : Fin 5) : fig1Demand i = 1 := rfl

private lemma fig1Hom_cases {u v : Fin 5} (e : u ⟶ v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨
    (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 2) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  have h := e.down; fin_cases u <;> fin_cases v <;> simp_all [fig1Adj]

private lemma arc_eq_iff {u v : Fin 5} (h : fig1Adj u v = true) {a : Arc (Fin 5)} :
    a = ⟨u, v, ⟨h⟩⟩ ↔ a.1 = u ∧ a.2.1 = v := by
  refine ⟨fun ha ↦ ha ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rcases a with ⟨u', v', e'⟩; dsimp at h1 h2; subst h1 h2; cases e'; rfl

private lemma sum_arc_fig1 (f : Arc (Fin 5) → ℝ) :
    ∑ a : Arc (Fin 5), f a =
      f ⟨0, 1, ⟨by decide⟩⟩ + f ⟨1, 2, ⟨by decide⟩⟩ + f ⟨2, 0, ⟨by decide⟩⟩ +
      f ⟨0, 2, ⟨by decide⟩⟩ + f ⟨0, 4, ⟨by decide⟩⟩ + f ⟨4, 0, ⟨by decide⟩⟩ +
      f ⟨4, 2, ⟨by decide⟩⟩ + f ⟨4, 3, ⟨by decide⟩⟩ + f ⟨3, 2, ⟨by decide⟩⟩ := by
  have hinner : ∀ s t : Fin 5, (∑ e : s ⟶ t, f ⟨s, t, e⟩) =
      if h : fig1Adj s t = true then f ⟨s, t, ⟨h⟩⟩ else 0 := fun s t ↦ by
    split_ifs with h
    · exact Fintype.sum_eq_single (⟨h⟩ : s ⟶ t) fun e he ↦ absurd (by cases e; rfl) he
    · exact Finset.sum_eq_zero fun e _ ↦ absurd e.down h
  rw [Fintype.sum_sigma]; simp_rw [Fintype.sum_sigma, hinner, Fin.sum_univ_five]
  norm_num [fig1Adj]; ring

private lemma fig1Time_eq_nat (a : Arc (Fin 5)) : fig1Time a = (fig1TimeNat a.1 a.2.1 : ℝ) := by
  rcases fig1Hom_cases a.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rcases a with ⟨u, v, e⟩; dsimp at h1 h2; subst h1 h2; norm_num [fig1Time_mk, fig1TimeNat]

private lemma fig1Cost_eq_nat (a : Arc (Fin 5)) : fig1Cost a = (fig1CostNat a.1 a.2.1 : ℝ) := by
  rcases fig1Hom_cases a.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rcases a with ⟨u, v, e⟩; dsimp at h1 h2; subst h1 h2; norm_num [fig1Cost_mk, fig1CostNat]

/-- Every directed arc of Figure 1 has strictly positive traversal time `fig1Time`. -/
theorem fig1Time_pos (a : Arc (Fin 5)) : 0 < fig1Time a := by
  rw [fig1Time_eq_nat]; exact Nat.cast_pos.mpr
    ((by decide : ∀ u v : Fin 5, fig1Adj u v = true → 0 < fig1TimeNat u v) a.1 a.2.1 a.2.2.down)

/-- Every directed arc of Figure 1 has nonnegative traversal time `fig1Time`. -/
theorem fig1Time_nonneg (a : Arc (Fin 5)) : 0 ≤ fig1Time a := (fig1Time_pos a).le

/-- Every directed arc of Figure 1 has strictly positive transport cost `fig1Cost`. -/
theorem fig1Cost_pos (a : Arc (Fin 5)) : 0 < fig1Cost a := by
  rw [fig1Cost_eq_nat]; exact Nat.cast_pos.mpr
    ((by decide : ∀ u v : Fin 5, fig1Adj u v = true → 0 < fig1CostNat u v) a.1 a.2.1 a.2.2.down)

/-- Every client of Figure 1 has strictly positive demand `fig1Demand`. -/
theorem fig1Demand_pos (i : Fin 5) : 0 < fig1Demand i := by simp [fig1Demand_apply]

end Fig1Instance

/-! ### All-pairs shortest `c^1`-paths via feasible potentials -/

section ShortestPaths

private def fig1Dist (j i : Fin 5) : ℝ :=
  match j.1, i.1 with
  | 0, 0 => 0  | 0, 1 => 1  | 0, 2 => 3  | 0, 3 => 16 | 0, 4 => 8
  | 1, 0 => 8  | 1, 1 => 0  | 1, 2 => 2  | 1, 3 => 24 | 1, 4 => 16
  | 2, 0 => 6  | 2, 1 => 7  | 2, 2 => 0  | 2, 3 => 22 | 2, 4 => 14
  | 3, 0 => 11 | 3, 1 => 12 | 3, 2 => 5  | 3, 3 => 0  | 3, 4 => 19
  | 4, 0 => 3  | 4, 1 => 4  | 4, 2 => 5  | 4, 3 => 8  | 4, 4 => 0
  | _, _ => 0

private def fig1E (u v : Fin 5) (h : fig1Adj u v = true := by decide) : u ⟶ v := ⟨h⟩

private def fig1Path : ∀ j i : Fin 5, Quiver.Path j i
  | ⟨0, _⟩, ⟨0, _⟩ => Quiver.Path.nil
  | ⟨0, _⟩, ⟨1, _⟩ => Quiver.Path.nil.cons (fig1E 0 1)
  | ⟨0, _⟩, ⟨2, _⟩ => (Quiver.Path.nil.cons (fig1E 0 1)).cons (fig1E 1 2)
  | ⟨0, _⟩, ⟨3, _⟩ => (Quiver.Path.nil.cons (fig1E 0 4)).cons (fig1E 4 3)
  | ⟨0, _⟩, ⟨4, _⟩ => Quiver.Path.nil.cons (fig1E 0 4)
  | ⟨1, _⟩, ⟨0, _⟩ => (Quiver.Path.nil.cons (fig1E 1 2)).cons (fig1E 2 0)
  | ⟨1, _⟩, ⟨1, _⟩ => Quiver.Path.nil
  | ⟨1, _⟩, ⟨2, _⟩ => Quiver.Path.nil.cons (fig1E 1 2)
  | ⟨1, _⟩, ⟨3, _⟩ =>
    (((Quiver.Path.nil.cons (fig1E 1 2)).cons (fig1E 2 0)).cons (fig1E 0 4)).cons (fig1E 4 3)
  | ⟨1, _⟩, ⟨4, _⟩ => ((Quiver.Path.nil.cons (fig1E 1 2)).cons (fig1E 2 0)).cons (fig1E 0 4)
  | ⟨2, _⟩, ⟨0, _⟩ => Quiver.Path.nil.cons (fig1E 2 0)
  | ⟨2, _⟩, ⟨1, _⟩ => (Quiver.Path.nil.cons (fig1E 2 0)).cons (fig1E 0 1)
  | ⟨2, _⟩, ⟨2, _⟩ => Quiver.Path.nil
  | ⟨2, _⟩, ⟨3, _⟩ => ((Quiver.Path.nil.cons (fig1E 2 0)).cons (fig1E 0 4)).cons (fig1E 4 3)
  | ⟨2, _⟩, ⟨4, _⟩ => (Quiver.Path.nil.cons (fig1E 2 0)).cons (fig1E 0 4)
  | ⟨3, _⟩, ⟨0, _⟩ => (Quiver.Path.nil.cons (fig1E 3 2)).cons (fig1E 2 0)
  | ⟨3, _⟩, ⟨1, _⟩ => ((Quiver.Path.nil.cons (fig1E 3 2)).cons (fig1E 2 0)).cons (fig1E 0 1)
  | ⟨3, _⟩, ⟨2, _⟩ => Quiver.Path.nil.cons (fig1E 3 2)
  | ⟨3, _⟩, ⟨3, _⟩ => Quiver.Path.nil
  | ⟨3, _⟩, ⟨4, _⟩ => ((Quiver.Path.nil.cons (fig1E 3 2)).cons (fig1E 2 0)).cons (fig1E 0 4)
  | ⟨4, _⟩, ⟨0, _⟩ => Quiver.Path.nil.cons (fig1E 4 0)
  | ⟨4, _⟩, ⟨1, _⟩ => (Quiver.Path.nil.cons (fig1E 4 0)).cons (fig1E 0 1)
  | ⟨4, _⟩, ⟨2, _⟩ => Quiver.Path.nil.cons (fig1E 4 2)
  | ⟨4, _⟩, ⟨3, _⟩ => Quiver.Path.nil.cons (fig1E 4 3)
  | ⟨4, _⟩, ⟨4, _⟩ => Quiver.Path.nil

/-- The Figure 1 directed graph `fig1Quiver` on `Fin 5` is strongly connected. -/
theorem fig1StronglyConnected : IsStronglyConnected (Fin 5) := fun j i ↦ ⟨fig1Path j i⟩

private lemma fig1Path_addWeight (j i : Fin 5) :
    (fig1Path j i).addWeight (arcWeight fig1Time) = fig1Dist j i := by
  fin_cases j <;> fin_cases i <;> simp [fig1Path, fig1Dist, fig1E] <;> norm_num

private lemma isFeasiblePotential_fig1Dist (j : Fin 5) :
    Quiver.IsFeasiblePotential (arcWeight fig1Time) (fig1Dist j) := fun u v e ↦ by
  rcases fig1Hom_cases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases j <;> norm_num [fig1Dist]

private lemma fig1Path_cons_of_tight {j u v : Fin 5} (e : u ⟶ v)
    (htight : fig1Dist j v - fig1Dist j u = fig1Time ⟨u, v, e⟩) :
    (fig1Path j u).cons e = fig1Path j v := by
  rcases fig1Hom_cases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases j <;>
    first | ((simp [fig1Dist] at htight; try norm_num at htight); done) | (dsimp; cases e; rfl)

private lemma eq_fig1Path_of_tight (j : Fin 5) :
    ∀ {i : Fin 5} (q : Quiver.Path j i),
      (∀ ⦃u v : Fin 5⦄ (e : u ⟶ v) (p₁ : Quiver.Path j u) (p₂ : Quiver.Path v i),
        q = (p₁.cons e).comp p₂ → fig1Dist j v - fig1Dist j u = fig1Time ⟨u, v, e⟩) →
      q = fig1Path j i
  | _, .nil, _ => by fin_cases j <;> rfl
  | _, .cons q' e, htight => by
    rw [eq_fig1Path_of_tight j q' fun u v e' p₁ p₂ hq' ↦
        htight e' p₁ (p₂.cons e) (by rw [hq', Quiver.Path.comp_cons]),
      fig1Path_cons_of_tight e (htight e q' .nil rfl)]

private lemma fig1_fastestPath_eq (i j : Fin 5) :
    fastestPath fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i j = fig1Path j i := by
  have hπ := isFeasiblePotential_fig1Dist j
  have hpath_eq : (fig1Path j i).addWeight (arcWeight fig1Time) =
      fig1Dist j i - fig1Dist j j := by
    rw [fig1Path_addWeight, (by fin_cases j <;> rfl : fig1Dist j j = 0), sub_zero]
  have htime_eq :
      (fastestPath fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i j).addWeight
        (arcWeight fig1Time) = fig1Dist j i - fig1Dist j j := by
    rw [← WithTop.coe_inj (α := ℝ),
      fastestPath_time_eq_dist fig1Time_nonneg fig1StronglyConnected i j, timeDist_def,
      ← (hπ.isConservativeWeight.coe_addWeight_eq_shortestPathDist_iff (fig1Path j i)).mpr
        (hπ.optimality_of_addWeight_eq_sub hpath_eq).1,
      WithTop.coe_inj, hpath_eq]
  have htfae := ((hπ.complementary_slackness_pair_tfae
    (fastestPath fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i j)).out 1 4).mp
    htime_eq
  exact eq_fig1Path_of_tight j _ fun u v e p₁ p₂ hp ↦ by
    simpa only [arcWeight_apply] using htfae e p₁ p₂ hp

private def fig1C1Nat (i j : Fin 5) : ℕ :=
  ((pathArcList (fig1Path j i)).map fun a ↦ fig1TimeNat a.1 a.2.1).sum
private def fig1C2Nat (i j : Fin 5) : ℕ :=
  ((pathArcList (fig1Path j i)).map fun a ↦ fig1CostNat a.1 a.2.1).sum
private def fig1HasArc (i j u v : Fin 5) : Bool :=
  (pathArcList (fig1Path j i)).any fun a ↦ a.1 == u && a.2.1 == v

private lemma list_map_nat_sum (f : Arc (Fin 5) → ℝ) (g : Arc (Fin 5) → ℕ)
    (hfg : ∀ a, f a = (g a : ℝ)) : ∀ L : List (Arc (Fin 5)), (L.map f).sum = ((L.map g).sum : ℝ)
  | [] => by simp
  | a :: L => by simp [hfg a, list_map_nat_sum f g hfg L]

private lemma fig1_fastestTime_eq_nat (i j : Fin 5) :
    fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i j =
      (fig1C1Nat i j : ℝ) := by
  rw [fastestTime_def, fig1_fastestPath_eq, arcWeight_def,
    ← sum_pathArcList_eq_addWeight _ (fun a ↦ fig1Time a), fig1C1Nat]
  exact list_map_nat_sum fig1Time (fun a ↦ fig1TimeNat a.1 a.2.1) fig1Time_eq_nat _

private lemma fig1_fastestCost_eq_nat (i j : Fin 5) :
    fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i j =
      (fig1C2Nat i j : ℝ) := by
  rw [fastestCost_def, fig1_fastestPath_eq, arcWeight_def,
    ← sum_pathArcList_eq_addWeight _ (fun a ↦ fig1Cost a), fig1C2Nat]
  exact list_map_nat_sum fig1Cost (fun a ↦ fig1CostNat a.1 a.2.1) fig1Cost_eq_nat _

private lemma mem_fastestArcs_iff_hasArc (i j : Fin 5) (a : Arc (Fin 5)) :
    a ∈ fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i j ↔
      fig1HasArc i j a.1 a.2.1 = true := by
  rw [fastestArcs_def, fig1_fastestPath_eq, mem_pathArcFinset_iff, fig1HasArc,
    List.any_eq_true]
  refine ⟨fun hmem ↦ ⟨a, hmem, by simp⟩, ?_⟩
  rintro ⟨b, hb_mem, hb_eq⟩; simp only [Bool.and_eq_true, beq_iff_eq] at hb_eq
  rcases a with ⟨u, v, e⟩; rcases b with ⟨u', v', e'⟩
  dsimp at hb_eq; rcases hb_eq with ⟨rfl, rfl⟩; cases e; cases e'; exact hb_mem

/-- Exact shortest traversal times `C^1_{i,j}` for all 25 `(client, median)` pairs on
`fig1Quiver`. -/
theorem fig1_fastestTime_values :
    let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    (C1 0 0 = 0 ∧ C1 0 1 = 8 ∧ C1 0 2 = 6 ∧ C1 0 3 = 11 ∧ C1 0 4 = 3) ∧
    (C1 1 0 = 1 ∧ C1 1 1 = 0 ∧ C1 1 2 = 7 ∧ C1 1 3 = 12 ∧ C1 1 4 = 4) ∧
    (C1 2 0 = 3 ∧ C1 2 1 = 2 ∧ C1 2 2 = 0 ∧ C1 2 3 = 5 ∧ C1 2 4 = 5) ∧
    (C1 3 0 = 16 ∧ C1 3 1 = 24 ∧ C1 3 2 = 22 ∧ C1 3 3 = 0 ∧ C1 3 4 = 8) ∧
    (C1 4 0 = 8 ∧ C1 4 1 = 16 ∧ C1 4 2 = 14 ∧ C1 4 3 = 19 ∧ C1 4 4 = 0) := by
  intro C1; simp only [C1, fig1_fastestTime_eq_nat]; norm_cast

/-- Exact induced transport costs `C^2_{i,j}` along `fastestPath` for all 25 `(client, median)`
pairs on `fig1Quiver`. -/
theorem fig1_fastestCost_values :
    let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    (C2 0 0 = 0 ∧ C2 0 1 = 12 ∧ C2 0 2 = 9 ∧ C2 0 3 = 15 ∧ C2 0 4 = 9) ∧
    (C2 1 0 = 4 ∧ C2 1 1 = 0 ∧ C2 1 2 = 13 ∧ C2 1 3 = 19 ∧ C2 1 4 = 13) ∧
    (C2 2 0 = 7 ∧ C2 2 1 = 3 ∧ C2 2 2 = 0 ∧ C2 2 3 = 6 ∧ C2 2 4 = 1) ∧
    (C2 3 0 = 5 ∧ C2 3 1 = 17 ∧ C2 3 2 = 14 ∧ C2 3 3 = 0 ∧ C2 3 4 = 2) ∧
    (C2 4 0 = 3 ∧ C2 4 1 = 15 ∧ C2 4 2 = 12 ∧ C2 4 3 = 18 ∧ C2 4 4 = 0) := by
  intro C2; simp only [C2, fig1_fastestCost_eq_nat]; norm_cast

private lemma fig1_arcFinset_eq_of_eq {i j : Fin 5} {S : Finset (Arc (Fin 5))}
    (h : ∀ a : Arc (Fin 5), fig1HasArc i j a.1 a.2.1 = true ↔ a ∈ S) :
    fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i j = S := by
  ext a; rw [mem_fastestArcs_iff_hasArc, h a]

/-- Exact fastest-path arc sets `\mathit{FP}(i, j)` for all 25 `(client, median)` pairs on
`fig1Quiver`. -/
theorem fig1_fastestArcs_values :
    let FP := fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let a01 : Arc (Fin 5) := ⟨0, 1, ⟨by decide⟩⟩; let a12 : Arc (Fin 5) := ⟨1, 2, ⟨by decide⟩⟩
    let a20 : Arc (Fin 5) := ⟨2, 0, ⟨by decide⟩⟩; let a04 : Arc (Fin 5) := ⟨0, 4, ⟨by decide⟩⟩
    let a40 : Arc (Fin 5) := ⟨4, 0, ⟨by decide⟩⟩; let a42 : Arc (Fin 5) := ⟨4, 2, ⟨by decide⟩⟩
    let a43 : Arc (Fin 5) := ⟨4, 3, ⟨by decide⟩⟩; let a32 : Arc (Fin 5) := ⟨3, 2, ⟨by decide⟩⟩
    (FP 0 0 = ∅ ∧ FP 0 1 = {a12, a20} ∧ FP 0 2 = {a20} ∧
      FP 0 3 = {a32, a20} ∧ FP 0 4 = {a40}) ∧
    (FP 1 0 = {a01} ∧ FP 1 1 = ∅ ∧ FP 1 2 = {a20, a01} ∧
      FP 1 3 = {a32, a20, a01} ∧ FP 1 4 = {a40, a01}) ∧
    (FP 2 0 = {a01, a12} ∧ FP 2 1 = {a12} ∧ FP 2 2 = ∅ ∧
      FP 2 3 = {a32} ∧ FP 2 4 = {a42}) ∧
    (FP 3 0 = {a04, a43} ∧ FP 3 1 = {a12, a20, a04, a43} ∧ FP 3 2 = {a20, a04, a43} ∧
      FP 3 3 = ∅ ∧ FP 3 4 = {a43}) ∧
    (FP 4 0 = {a04} ∧ FP 4 1 = {a12, a20, a04} ∧ FP 4 2 = {a20, a04} ∧
      FP 4 3 = {a32, a20, a04} ∧ FP 4 4 = ∅) := by
  intro FP a01 a12 a20 a04 a40 a42 a43 a32
  repeat' constructor
  all_goals first | exact fastestArcs_self fig1Time_nonneg fig1StronglyConnected _ |
    (refine fig1_arcFinset_eq_of_eq fun a ↦ ?_
     rcases fig1Hom_cases a.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
       ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
     · rcases a with ⟨u, v, e⟩; dsimp at h1 h2; subst h1 h2
       dsimp only [a01, a12, a20, a04, a40, a42, a43, a32]
       repeat rw [Finset.mem_insert]
       rw [Finset.mem_singleton]; simp only [arc_eq_iff]; decide)

end ShortestPaths

/-! ### Pairwise median evaluation helpers -/

section PairEvalHelpers

private def fig1PairWinner (x y i : Fin 5) : Fin 5 :=
  if fig1C1Nat i x < fig1C1Nat i y then x
  else if fig1C1Nat i y < fig1C1Nat i x then y
  else if fig1C2Nat i x < fig1C2Nat i y then x
  else y

private def fig1PairArcCountNat (x y u v : Fin 5) : ℕ :=
  (Finset.univ.filter fun i : Fin 5 ↦ fig1HasArc i (fig1PairWinner x y i) u v).card

private def fig1PairBaseCostNat (x y : Fin 5) : ℕ :=
  ∑ i : Fin 5, fig1C2Nat i (fig1PairWinner x y i)

private def fig1PairBestArc (x y : Fin 5) : Arc (Fin 5) :=
  match x.1, y.1 with
  | 0, 1 => ⟨0, 4, ⟨by decide⟩⟩ | 0, 2 => ⟨0, 4, ⟨by decide⟩⟩ | 0, 3 => ⟨0, 1, ⟨by decide⟩⟩
  | 0, 4 => ⟨0, 1, ⟨by decide⟩⟩ | 1, 2 => ⟨2, 0, ⟨by decide⟩⟩ | 1, 3 => ⟨1, 2, ⟨by decide⟩⟩
  | 1, 4 => ⟨1, 2, ⟨by decide⟩⟩ | 2, 3 => ⟨2, 0, ⟨by decide⟩⟩ | 2, 4 => ⟨4, 0, ⟨by decide⟩⟩
  | 3, 4 => ⟨4, 0, ⟨by decide⟩⟩ | _, _ => ⟨0, 1, ⟨by decide⟩⟩

private def fig1PairMaxWeightNat (x y : Fin 5) : ℕ :=
  fig1PairArcCountNat x y (fig1PairBestArc x y).1 (fig1PairBestArc x y).2.1

private lemma fig1_serveMedian_pair {x y : Fin 5} (hxy : x ≠ y) (i : Fin 5) :
    serveMedian (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      ({x, y} : Finset (Fin 5)) i = fig1PairWinner x y i := by
  let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  have hmem : fig1PairWinner x y i ∈ ({x, y} : Finset (Fin 5)) := by
    dsimp [fig1PairWinner]; split_ifs <;> simp
  refine serveMedian_eq_of_unique_lex_min C1 C2 hmem fun s hs hsne ↦ ?_
  have hsxy : s = x ∨ s = y := by simpa [Finset.mem_insert, Finset.mem_singleton] using hs
  have hdec : ∀ a b k : Fin 5, a ≠ b →
      (fig1PairWinner a b k = a → fig1C1Nat k a < fig1C1Nat k b ∨
        (fig1C1Nat k b = fig1C1Nat k a ∧ fig1C2Nat k a < fig1C2Nat k b)) ∧
      (fig1PairWinner a b k = b → fig1C1Nat k b < fig1C1Nat k a ∨
        (fig1C1Nat k a = fig1C1Nat k b ∧ fig1C2Nat k b < fig1C2Nat k a)) := by decide
  have hwin : fig1PairWinner x y i = x ∨ fig1PairWinner x y i = y := by
    dsimp [fig1PairWinner]; split_ifs <;> simp
  have hspec : fig1C1Nat i (fig1PairWinner x y i) < fig1C1Nat i s ∨
      (fig1C1Nat i s = fig1C1Nat i (fig1PairWinner x y i) ∧
        fig1C2Nat i (fig1PairWinner x y i) < fig1C2Nat i s) := by
    rcases hwin with hw | hw
    · rw [hw, hsxy.resolve_left fun h ↦ hsne (h.trans hw.symm)]; exact (hdec x y i hxy).1 hw
    · rw [hw, hsxy.resolve_right fun h ↦ hsne (h.trans hw.symm)]; exact (hdec x y i hxy).2 hw
  rcases hspec with hlt | ⟨heq, hclt⟩
  · left; simpa only [C1, fig1_fastestTime_eq_nat, Nat.cast_lt] using hlt
  · right; exact ⟨by simpa only [C1, fig1_fastestTime_eq_nat, Nat.cast_inj] using heq,
      by simpa only [C2, fig1_fastestCost_eq_nat, Nat.cast_lt] using hclt⟩

private lemma fig1_edgeUpgradeWeight_pair {x y : Fin 5} (hxy : x ≠ y) (a : Arc (Fin 5)) :
    edgeUpgradeWeight fig1Demand
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      ({x, y} : Finset (Fin 5)) a = (fig1PairArcCountNat x y a.1 a.2.1 : ℝ) := by
  classical
  rw [edgeUpgradeWeight_def]
  have hfilt : servedClients
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      ({x, y} : Finset (Fin 5)) a =
      Finset.univ.filter fun i : Fin 5 ↦ fig1HasArc i (fig1PairWinner x y i) a.1 a.2.1 := by
    ext i; rw [mem_servedClients_iff, fig1_serveMedian_pair hxy i, mem_fastestArcs_iff_hasArc]
    simp
  rw [hfilt]; simp only [fig1Demand_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
    fig1PairArcCountNat]

private lemma fig1_baseServCost_pair {x y : Fin 5} (hxy : x ≠ y) :
    baseServCost fig1Demand
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      ({x, y} : Finset (Fin 5)) = (fig1PairBaseCostNat x y : ℝ) := by
  rw [baseServCost_def, fig1PairBaseCostNat]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [fig1Demand_apply, one_mul, fig1_serveMedian_pair hxy i, fig1_fastestCost_eq_nat]

private def fig1ArcPairs : List (Fin 5 × Fin 5) :=
  [(0, 1), (1, 2), (2, 0), (0, 2), (0, 4), (4, 0), (4, 2), (4, 3), (3, 2)]

private lemma fig1_evalMedians_pair {x y : Fin 5} (hxy : x < y) :
    evalMedians fig1Demand 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      ({x, y} : Finset (Fin 5)) =
      (fig1PairBaseCostNat x y : ℝ) - 2 * (fig1PairMaxWeightNat x y : ℝ) := by
  classical
  let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  let FP := fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  let wTilde := edgeUpgradeWeight fig1Demand C1 C2 FP ({x, y} : Finset (Fin 5))
  let a₀ := fig1PairBestArc x y; let M : ℝ := (fig1PairMaxWeightNat x y : ℝ)
  have hu_nn : ∀ a : Arc (Fin 5), 0 ≤ fig1Cost a := fun a ↦ (fig1Cost_pos a).le
  have harc : ∀ a : Arc (Fin 5), (a.1, a.2.1) ∈ fig1ArcPairs := fun a ↦ by
    rcases fig1Hom_cases a.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [fig1ArcPairs, h1, h2]
  have hw_le : ∀ a : Arc (Fin 5), wTilde a ≤ M := fun a ↦ by
    rw [show wTilde a = (fig1PairArcCountNat x y a.1 a.2.1 : ℝ) from
      fig1_edgeUpgradeWeight_pair hxy.ne a]
    exact Nat.cast_le.mpr ((by decide : ∀ s t : Fin 5, ∀ uv ∈ fig1ArcPairs, s < t →
      fig1PairArcCountNat s t uv.1 uv.2 ≤ fig1PairMaxWeightNat s t) x y (a.1, a.2.1)
      (harc a) hxy)
  have hw_at : wTilde a₀ = M := fig1_edgeUpgradeWeight_pair hxy.ne a₀
  have hu_at : (2 : ℝ) ≤ fig1Cost a₀ := by
    rw [fig1Cost_eq_nat]; exact_mod_cast (by decide : ∀ s t : Fin 5, s < t →
      2 ≤ fig1CostNat (fig1PairBestArc s t).1 (fig1PairBestArc s t).2.1) x y hxy
  have hfeas := relaxEdges_feasible (V := Fin 5) hu_nn (by norm_num : (0 : ℝ) ≤ 2) wTilde
  have hup : ∑ a : Arc (Fin 5), wTilde a * relaxEdges (Fin 5) 2 fig1Cost wTilde a ≤ 2 * M :=
    (Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_right (hw_le a) (hfeas.nonneg (Finset.mem_univ a))).trans <|
    (Finset.mul_sum _ _ _).symm.le.trans <|
    (mul_le_mul_of_nonneg_left (by simpa using hfeas.budget_le) (Nat.cast_nonneg _)).trans
      (mul_comm M 2).le
  let b' : Arc (Fin 5) → ℝ := fun a ↦ if a = a₀ then 2 else 0
  have hb'_box : ∀ a : Arc (Fin 5), 0 ≤ b' a ∧ b' a ≤ fig1Cost a := fun a ↦ by
    by_cases ha : a = a₀
    · subst ha; simp only [b', ↓reduceIte]; exact ⟨by norm_num, hu_at⟩
    · simp only [b', ha, ↓reduceIte]; exact ⟨le_rfl, hu_nn a⟩
  have hlow : 2 * M ≤ ∑ a : Arc (Fin 5), wTilde a * relaxEdges (Fin 5) 2 fig1Cost wTilde a := by
    have hopt := relaxEdges_optimal (V := Fin 5) (B := 2)
      (edgeUpgradeWeight_nonneg (fun i ↦ (fig1Demand_pos i).le) C1 C2 FP ({x, y} : Finset (Fin 5)))
      hu_nn (by norm_num) hb'_box (by simp [b'])
    exact (by simp only [b', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hw_at]; ring : ∑ a : Arc (Fin 5), wTilde a * b' a = 2 * M) ▸ hopt
  rw [evalMedians_eq_sub_relaxEdges fig1Demand 2 fig1Cost C1 C2 FP (Finset.insert_nonempty x {y}),
    fig1_baseServCost_pair hxy.ne, le_antisymm hup hlow]

private lemma fig1_evalMedians_pair_eq {x y : Fin 5} (hxy : x < y) (val : ℕ)
    (hval : fig1PairBaseCostNat x y - 2 * fig1PairMaxWeightNat x y = val)
    (hle : 2 * fig1PairMaxWeightNat x y ≤ fig1PairBaseCostNat x y) :
    evalMedians fig1Demand 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      ({x, y} : Finset (Fin 5)) = (val : ℝ) := by
  rw [fig1_evalMedians_pair hxy, ← hval, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]

end PairEvalHelpers

/-! ### Optimal Figure 2 solution `S^\star = {0, 1}` (`{A, B}`) -/

section Fig2Solution

/-- Under `S^\star = \{0, 1\}` (`\{A, B\}`), `serveMedian` assigns clients `0, 3, 4` to `0` (`A`)
and clients `1, 2` to `1` (`B`). -/
theorem fig1_serveMedian_01 :
    let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let assign := serveMedian C1 C2 ({0, 1} : Finset (Fin 5))
    assign 0 = 0 ∧ assign 1 = 1 ∧ assign 2 = 1 ∧ assign 3 = 0 ∧ assign 4 = 0 := by
  intro C1 C2 assign; dsimp only [assign, C1, C2]
  simp_rw [fig1_serveMedian_pair (by decide : (0 : Fin 5) ≠ 1)]; decide

/-- Under `S^\star = \{0, 1\}`, `edgeUpgradeWeight` equals `2` on `(0, 4)` (`A → E`), `1` on
`(1, 2)` and `(4, 3)`, and `0` on all remaining arcs. -/
theorem fig1_edgeUpgradeWeight_01 :
    let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let FP := fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let w := edgeUpgradeWeight fig1Demand C1 C2 FP ({0, 1} : Finset (Fin 5))
    ∀ a : Arc (Fin 5), w a = if a.1 = 0 ∧ a.2.1 = 4 then 2
      else if (a.1 = 1 ∧ a.2.1 = 2) ∨ (a.1 = 4 ∧ a.2.1 = 3) then 1 else 0 := by
  intro C1 C2 FP w a
  rw [show w a = (fig1PairArcCountNat 0 1 a.1 a.2.1 : ℝ) from
    fig1_edgeUpgradeWeight_pair (by decide : (0 : Fin 5) ≠ 1) a,
    (by decide : ∀ u v : Fin 5, fig1Adj u v = true → fig1PairArcCountNat 0 1 u v =
      if u = 0 ∧ v = 4 then 2 else if (u = 1 ∧ v = 2) ∨ (u = 4 ∧ v = 3) then 1 else 0)
      a.1 a.2.1 a.2.2.down]
  split_ifs <;> norm_num

/-- Under `S^\star = \{0, 1\}` and budget `B = 2`, `relaxEdges` allocates `2` to arc `(0, 4)`
(`A → E`, reducing its cost from `3` to `1`) and `0` to every other arc. -/
theorem fig1_relaxEdges_01 :
    let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let FP := fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let b := relaxEdges (Fin 5) 2 fig1Cost
      (edgeUpgradeWeight fig1Demand C1 C2 FP ({0, 1} : Finset (Fin 5)))
    (∀ a : Arc (Fin 5), b a = if a.1 = 0 ∧ a.2.1 = 4 then 2 else 0) ∧
      fig1Cost ⟨0, 4, ⟨by decide⟩⟩ - b ⟨0, 4, ⟨by decide⟩⟩ = 1 := by
  intro C1 C2 FP b
  let w := edgeUpgradeWeight fig1Demand C1 C2 FP ({0, 1} : Finset (Fin 5))
  let a04 : Arc (Fin 5) := ⟨0, 4, ⟨by decide⟩⟩
  have hw04 : w a04 = 2 := by simpa [w, a04] using fig1_edgeUpgradeWeight_01 a04
  have hw_other : ∀ a : Arc (Fin 5), a ≠ a04 → w a ≤ 1 := fun a ha ↦ by
    have hnot : ¬ (a.1 = 0 ∧ a.2.1 = 4) := fun ⟨h1, h2⟩ ↦
      ha ((arc_eq_iff (by decide : fig1Adj 0 4 = true)).mpr ⟨h1, h2⟩)
    dsimp only [w]; rw [fig1_edgeUpgradeWeight_01 a]; simp only [hnot, ↓reduceIte]
    split_ifs <;> norm_num
  let L := Optimization.knapsackSortedList (Finset.univ : Finset (Arc (Fin 5))) w (fun _ ↦ 1)
  have hmem : a04 ∈ L := Optimization.mem_knapsackSortedList.mpr (Finset.mem_univ a04)
  obtain ⟨hd, tl, hL⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  have hhd : hd = a04 := by
    by_contra hne
    have hpair := Optimization.pairwise_knapsackSortedList
      (Finset.univ : Finset (Arc (Fin 5))) w (fun _ ↦ 1)
    change List.Pairwise (fun a b ↦ w b / 1 ≤ w a / 1) L at hpair
    rw [hL, List.pairwise_cons] at hpair
    have hle := hpair.1 a04 ((List.mem_cons.mp (hL ▸ hmem)).resolve_left (Ne.symm hne))
    simp only [div_one, hw04] at hle
    exact absurd hle (not_le_of_gt ((hw_other hd hne).trans_lt (by norm_num)))
  subst hhd
  have hb04 : b a04 = 2 := by
    dsimp only [b]; rw [relaxEdges_def]
    change Optimization.greedyBudgetAlloc (fun _ ↦ 1) fig1Cost 2 L a04 = 2
    rw [hL, Optimization.greedyBudgetAlloc_cons_self]; norm_num [fig1Cost_mk, a04]
  have hu_nn : ∀ a : Arc (Fin 5), 0 ≤ fig1Cost a := fun a ↦ (fig1Cost_pos a).le
  have hb_nn : ∀ a : Arc (Fin 5), 0 ≤ b a := relaxEdges_nonneg hu_nn (by norm_num) w
  have hb_sum : ∑ a : Arc (Fin 5), b a = 2 := by
    dsimp only [b]; rw [relaxEdges_sum_eq_min hu_nn (by norm_num)]
    exact min_eq_left ((by norm_num [fig1Cost_mk, a04] : (2 : ℝ) ≤ fig1Cost a04).trans
      (Finset.single_le_sum (fun a _ ↦ hu_nn a) (Finset.mem_univ a04)))
  refine ⟨fun a ↦ ?_, by rw [hb04]; norm_num [fig1Cost_mk, a04]⟩
  by_cases ha : a = a04
  · subst ha; simp [show a04.1 = 0 ∧ a04.2.1 = 4 from ⟨rfl, rfl⟩, hb04]
  · have hnot : ¬ (a.1 = 0 ∧ a.2.1 = 4) := fun ⟨h1, h2⟩ ↦
      ha ((arc_eq_iff (by decide : fig1Adj 0 4 = true)).mpr ⟨h1, h2⟩)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, a04})
      fun x _ _ ↦ hb_nn x
    rw [Finset.sum_pair ha, hb_sum, hb04] at hle
    simp [hnot, (by linarith [hb_nn a] : b a = 0)]

/-- Two-phase evaluation of Figure 2's optimal median set `S^\star = \{0, 1\}` equals `7`
(`3 + 1 + 3 = 7`). -/
theorem fig1_evalMedians_01 :
    evalMedians fig1Demand 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      ({0, 1} : Finset (Fin 5)) = 7 := by
  simpa using fig1_evalMedians_pair_eq (by decide : (0 : Fin 5) < 1) 7 (by decide) (by decide)

/-- The Figure 2 solution `(S^\star, serveMedian, relaxEdges)` satisfies both `IsIpMUSolFeasible`
and `IsIpMUMilpFeasible` with objective value `7`. -/
theorem fig1_sol01_feasible :
    let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let FP := fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let S : Finset (Fin 5) := {0, 1}
    let assign := serveMedian C1 C2 S
    let b := relaxEdges (Fin 5) 2 fig1Cost (edgeUpgradeWeight fig1Demand C1 C2 FP S)
    IsIpMUSolFeasible 2 2 fig1Cost C1 S assign b ∧
    IsIpMUMilpFeasible 2 2 fig1Cost C1 (solMedianVec S) (solAssignMat assign) b ∧
    ipmuSolObjective fig1Demand C2 FP assign b = 7 ∧
    ipmuObjective fig1Demand C2 FP (solAssignMat assign) b = 7 := by
  intro C1 C2 FP S assign b
  have hsol := isIpMUSolFeasible_of_card_evalMedians (p := 2) (B := 2) (u := fig1Cost) (C1 := C1)
    (C2 := C2) (FP := FP) (ω := fig1Demand) (S := S) (by decide) (by decide)
    (fun a ↦ (fig1Cost_pos a).le) (by norm_num)
  exact ⟨hsol.1, hsol.1.toMilp, hsol.2.trans fig1_evalMedians_01,
    (ipmuObjective_solAssignMat fig1Demand C2 FP assign b).trans (hsol.2.trans fig1_evalMedians_01)⟩

end Fig2Solution

/-! ### Exhaustive 2-median evaluations and global / MILP optimality -/

section GlobalAndMilpOptimality

/-- Exact `evalMedians` values on Figure 1 across all `\binom{5}{2} = 10` size-`2` median sets. -/
theorem fig1_evalMedians_all_pairs :
    let f := evalMedians fig1Demand 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
    f ({0, 1} : Finset (Fin 5)) = 7 ∧ f ({0, 2} : Finset (Fin 5)) = 8 ∧
    f ({0, 4} : Finset (Fin 5)) = 9 ∧ f ({0, 3} : Finset (Fin 5)) = 10 ∧
    f ({1, 4} : Finset (Fin 5)) = 12 ∧ f ({3, 4} : Finset (Fin 5)) = 19 ∧
    f ({2, 4} : Finset (Fin 5)) = 20 ∧ f ({1, 3} : Finset (Fin 5)) = 24 ∧
    f ({2, 3} : Finset (Fin 5)) = 28 ∧ f ({1, 2} : Finset (Fin 5)) = 29 := by
  intro f
  refine ⟨fig1_evalMedians_01, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [f]; rw [fig1_evalMedians_pair_eq (by decide) 8 (by decide) (by decide)]; norm_num
  · dsimp only [f]; rw [fig1_evalMedians_pair_eq (by decide) 9 (by decide) (by decide)]; norm_num
  · dsimp only [f]; rw [fig1_evalMedians_pair_eq (by decide) 10 (by decide) (by decide)]; norm_num
  · dsimp only [f]; rw [fig1_evalMedians_pair_eq (by decide) 12 (by decide) (by decide)]; norm_num
  · dsimp only [f]; rw [fig1_evalMedians_pair_eq (by decide) 19 (by decide) (by decide)]; norm_num
  · dsimp only [f]; rw [fig1_evalMedians_pair_eq (by decide) 20 (by decide) (by decide)]; norm_num
  · dsimp only [f]; rw [fig1_evalMedians_pair_eq (by decide) 24 (by decide) (by decide)]; norm_num
  · dsimp only [f]; rw [fig1_evalMedians_pair_eq (by decide) 28 (by decide) (by decide)]; norm_num
  · dsimp only [f]; rw [fig1_evalMedians_pair_eq (by decide) 29 (by decide) (by decide)]; norm_num

private lemma fin5_two_cases (S : Finset (Fin 5)) (hS : S.card = 2) :
    S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {0, 4} ∨ S = {1, 2} ∨
    S = {1, 3} ∨ S = {1, 4} ∨ S = {2, 3} ∨ S = {2, 4} ∨ S = {3, 4} := by
  have hall : ∀ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
      T = {0, 1} ∨ T = {0, 2} ∨ T = {0, 3} ∨ T = {0, 4} ∨ T = {1, 2} ∨
      T = {1, 3} ∨ T = {1, 4} ∨ T = {2, 3} ∨ T = {2, 4} ∨ T = {3, 4} := by decide
  exact hall S (Finset.mem_powersetCard_univ.mpr hS)

private lemma fig1_evalMedians_ge_eight_of_ne (S : Finset (Fin 5)) (hS : S.card = 2)
    (hne : S ≠ ({0, 1} : Finset (Fin 5))) :
    8 ≤ evalMedians fig1Demand 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected) S := by
  obtain ⟨_, h02, h04, h03, h14, h34, h24, h13, h23, h12⟩ := fig1_evalMedians_all_pairs
  rcases fin5_two_cases S hS with h | h | h | h | h | h | h | h | h | h
  · exact absurd h hne
  all_goals
    rw [h]
    (try rw [h02]); (try rw [h03]); (try rw [h04]); (try rw [h12]); (try rw [h13])
    (try rw [h14]); (try rw [h23]); (try rw [h24]); (try rw [h34])
  all_goals norm_num

/-- `7` lower-bounds `evalMedians` across every `2`-median configuration on Figure 1. -/
theorem fig1_globalMin_evalMedians (S : MedianConfig (Fin 5) 2) :
    7 ≤ evalMedians fig1Demand 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected) S.1 := by
  by_cases h01 : S.1 = ({0, 1} : Finset (Fin 5))
  · rw [h01, fig1_evalMedians_01]
  · linarith [fig1_evalMedians_ge_eight_of_ne S.1 S.2 h01]

/-- `S^\star = \{0, 1\}` is the unique `2`-median configuration achieving `evalMedians = 7` on
Figure 1. -/
theorem fig1_evalMedians_eq_seven_iff (S : MedianConfig (Fin 5) 2) :
    evalMedians fig1Demand 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected) S.1 = 7 ↔
      S.1 = ({0, 1} : Finset (Fin 5)) := by
  refine ⟨fun heq ↦ ?_, fun hS ↦ hS ▸ fig1_evalMedians_01⟩
  by_contra hne; linarith [fig1_evalMedians_ge_eight_of_ne S.1 S.2 hne]

private lemma fig1_no_tie_of_ne_34 {S : Finset (Fin 5)} (hS : S.card = 2)
    (hne34 : S ≠ ({3, 4} : Finset (Fin 5))) :
    ∀ i : Fin 5, ∀ j₁ ∈ S, ∀ j₂ ∈ S,
      (∀ s ∈ S, fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i j₁ ≤
        fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i s) →
      (∀ s ∈ S, fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i j₂ ≤
        fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i s) →
      j₁ = j₂ := by
  intro i j₁ hj₁ j₂ hj₂ hmin₁ hmin₂; by_contra hne
  have h1 := hmin₁ j₂ hj₂; have h2 := hmin₂ j₁ hj₁
  simp only [fig1_fastestTime_eq_nat, Nat.cast_le] at h1 h2
  rcases (by decide : ∀ k a b : Fin 5, a ≠ b → fig1C1Nat k a = fig1C1Nat k b →
      k = 2 ∧ ((a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3))) i j₁ j₂ hne (le_antisymm h1 h2) with
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hne34 (Finset.eq_of_subset_of_card_le (fun x (hx : x ∈ ({3, 4} : Finset (Fin 5))) ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        [exact hj₁; exact (Finset.mem_singleton.mp hx') ▸ hj₂]) (by rw [hS]; decide)).symm
  · exact hne34 (Finset.eq_of_subset_of_card_le (fun x (hx : x ∈ ({3, 4} : Finset (Fin 5))) ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        [exact hj₂; exact (Finset.mem_singleton.mp hx') ▸ hj₁]) (by rw [hS]; decide)).symm

private lemma fig1_milp_34_lower_bound {assign : Fin 5 → Fin 5} {b : Arc (Fin 5) → ℝ}
    (hmem : ∀ i, assign i ∈ ({3, 4} : Finset (Fin 5)))
    (hfast : ∀ i, ∀ s ∈ ({3, 4} : Finset (Fin 5)),
      fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i (assign i) ≤
        fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected i s)
    (hb_box : ∀ a, 0 ≤ b a ∧ b a ≤ fig1Cost a) (hb_sum : ∑ a : Arc (Fin 5), b a ≤ 2) :
    evalMedians fig1Demand 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      ({3, 4} : Finset (Fin 5)) ≤
    ipmuSolObjective fig1Demand
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected) assign b := by
  let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  let FP := fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  have huniq : ∀ i : Fin 5, i ≠ 2 → assign i = fig1PairWinner 3 4 i := fun i hi2 ↦ by
    have hi_le := hfast i (fig1PairWinner 3 4 i) (by dsimp [fig1PairWinner]; split_ifs <;> simp)
    have hmi := hmem i; simp only [fig1_fastestTime_eq_nat, Nat.cast_le] at hi_le
    exact (by decide : ∀ k s : Fin 5, k ≠ 2 → s ∈ ({3, 4} : Finset (Fin 5)) →
      fig1C1Nat k s ≤ fig1C1Nat k (fig1PairWinner 3 4 k) → s = fig1PairWinner 3 4 k)
      i (assign i) hi2 hmi hi_le
  rcases Finset.mem_insert.mp (hmem 2) with h23 | h24
  · rw [(fig1_evalMedians_all_pairs.2.2.2.2.2.1 :
        evalMedians fig1Demand 2 fig1Cost C1 C2 FP ({3, 4} : Finset (Fin 5)) = 19),
      ipmuSolObjective_def, Fin.sum_univ_five,
      (huniq 0 (by decide)).trans (by decide : fig1PairWinner 3 4 0 = 4),
      (huniq 1 (by decide)).trans (by decide : fig1PairWinner 3 4 1 = 4), h23,
      (huniq 3 (by decide)).trans (by decide : fig1PairWinner 3 4 3 = 3),
      (huniq 4 (by decide)).trans (by decide : fig1PairWinner 3 4 4 = 4)]
    have hC2 : C2 0 4 = 9 ∧ C2 1 4 = 13 ∧ C2 2 3 = 6 := by
      simp only [C2, fig1_fastestCost_eq_nat]; norm_cast
    dsimp only [C2] at hC2
    rw [hC2.1, hC2.2.1, hC2.2.2, fig1_fastestArcs_values.1.2.2.2.2,
      fig1_fastestArcs_values.2.1.2.2.2.2, fig1_fastestArcs_values.2.2.1.2.2.2.1,
      fastestCost_self, fastestCost_self, fastestArcs_self, fastestArcs_self, Finset.sum_singleton,
      Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
    simp only [fig1Demand_apply, one_mul, sub_zero, add_zero]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ {⟨4, 0, ⟨by decide⟩⟩, ⟨0, 1, ⟨by decide⟩⟩, ⟨3, 2, ⟨by decide⟩⟩})
      fun a _ _ ↦ (hb_box a).1
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle
    linarith [(hb_box ⟨4, 0, ⟨by decide⟩⟩).1, (hb_box ⟨0, 1, ⟨by decide⟩⟩).1,
      (hb_box ⟨3, 2, ⟨by decide⟩⟩).1]
  · have hassign : assign = serveMedian C1 C2 ({3, 4} : Finset (Fin 5)) := by
      funext i; rw [fig1_serveMedian_pair (by decide : (3 : Fin 5) ≠ 4)]
      by_cases hi2 : i = 2
      · subst hi2; exact Finset.mem_singleton.mp h24
      · exact huniq i hi2
    rw [hassign]; exact evalMedians_le_serveMedian (by simp) (fun i ↦ (fig1Demand_pos i).le)
      (fun a ↦ (fig1Cost_pos a).le) (by norm_num) hb_box hb_sum

/-- On Figure 1, two-phase evaluation `evalMedians` lower-bounds `ipmuObjective` for every
repaired MILP feasible solution `(y, x, b)` (including when `milpMedians y = {3, 4}`). -/
theorem fig1_evalMedians_le_ipmuObjective {y : Fin 5 → ℝ} {x : Fin 5 → Fin 5 → ℝ}
    {b : Arc (Fin 5) → ℝ}
    (h : IsIpMUMilpFeasible 2 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected) y x b) :
    evalMedians fig1Demand 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (milpMedians y) ≤
    ipmuObjective fig1Demand
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected) x b := by
  have hcard : (milpMedians y).card = 2 := by
    simpa only [milpMedians_def] using card_filter_eq_of_isIpMUMilpFeasible h
  by_cases h34 : milpMedians y = ({3, 4} : Finset (Fin 5))
  · have hsol := h.toSol; rw [h34] at hsol ⊢; rw [h.ipmuObjective_eq_solObjective]
    exact fig1_milp_34_lower_bound hsol.2.1 hsol.2.2.1 hsol.2.2.2.1 hsol.2.2.2.2
  · exact evalMedians_le_ipmuObjective_of_unique_c1 h (Finset.card_pos.mp (hcard ▸ by decide))
      (fun i ↦ (fig1Demand_pos i).le) (fig1_no_tie_of_ne_34 hcard h34)

/-- Global MILP lower bound on Figure 1: every repaired MILP feasible solution `(y, x, b)` has
objective at least `7`. -/
theorem fig1_milp_lower_bound {y : Fin 5 → ℝ} {x : Fin 5 → Fin 5 → ℝ} {b : Arc (Fin 5) → ℝ}
    (h : IsIpMUMilpFeasible 2 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected) y x b) :
    7 ≤ ipmuObjective fig1Demand
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected) x b := by
  have hcard : (milpMedians y).card = 2 := by
    simpa only [milpMedians_def] using card_filter_eq_of_isIpMUMilpFeasible h
  exact (fig1_globalMin_evalMedians ⟨milpMedians y, hcard⟩).trans
    (fig1_evalMedians_le_ipmuObjective h)

/-- Unique global MILP optimality on Figure 1: any repaired MILP feasible solution `(y, x, b)`
attaining objective `7` must equal Figure 2's solution. -/
theorem fig1_milp_unique_opt {y : Fin 5 → ℝ} {x : Fin 5 → Fin 5 → ℝ} {b : Arc (Fin 5) → ℝ}
    (h : IsIpMUMilpFeasible 2 2 fig1Cost
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected) y x b)
    (hobj : ipmuObjective fig1Demand
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected) x b = 7) :
    y = solMedianVec ({0, 1} : Finset (Fin 5)) ∧
    x = solAssignMat (serveMedian
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      ({0, 1} : Finset (Fin 5))) ∧
    b = relaxEdges (Fin 5) 2 fig1Cost (edgeUpgradeWeight fig1Demand
      (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
      ({0, 1} : Finset (Fin 5))) := by
  let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  let FP := fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
  let S₀ : Finset (Fin 5) := {0, 1}
  have hcard : (milpMedians y).card = 2 := by
    simpa only [milpMedians_def] using card_filter_eq_of_isIpMUMilpFeasible h
  have hS : milpMedians y = S₀ := (fig1_evalMedians_eq_seven_iff ⟨milpMedians y, hcard⟩).mp
    (le_antisymm ((fig1_evalMedians_le_ipmuObjective h).trans hobj.le)
      (fig1_globalMin_evalMedians ⟨milpMedians y, hcard⟩))
  have hy : y = solMedianVec S₀ := funext fun j ↦ by
    classical
    rw [solMedianVec_def]; split_ifs with hj
    · exact mem_milpMedians_iff.mp (hS.symm ▸ hj)
    · exact (h.2.2.2.2.2.2.2.2 j).resolve_right fun hy1 ↦ hj (hS ▸ mem_milpMedians_iff.mpr hy1)
  have hassign : h.solAssign = serveMedian C1 C2 S₀ := funext fun i ↦ by
    have hsol := h.toSol; rw [hS] at hsol
    exact fig1_no_tie_of_ne_34 (by decide) (by decide) i (h.solAssign i) (hsol.2.1 i)
      (serveMedian C1 C2 S₀ i) (serveMedian_mem ⟨0, by simp [S₀]⟩ i)
      (fun s hs ↦ hsol.2.2.1 i s hs) (fun s hs ↦ serveMedian_time_le ⟨0, by simp [S₀]⟩ i hs)
  have hx : x = solAssignMat (serveMedian C1 C2 S₀) := funext fun i ↦ funext fun j ↦ by
    classical
    rw [solAssignMat_def, ← hassign]; split_ifs with hj
    · exact h.eq_solAssign_iff.mp hj
    · exact (h.2.2.2.2.2.2.2.1 i j).resolve_right (mt h.eq_solAssign_iff.mpr hj)
  have hb : b = relaxEdges (Fin 5) 2 fig1Cost (edgeUpgradeWeight fig1Demand C1 C2 FP S₀) := by
    have hsol_obj : ipmuSolObjective fig1Demand C2 FP (serveMedian C1 C2 S₀) b = 7 := by
      rw [← hassign, ← h.ipmuObjective_eq_solObjective fig1Demand C2 FP]; exact hobj
    rw [ipmuSolObjective_serveMedian_eq_sub, fig1_baseServCost_pair (by decide : (0 : Fin 5) ≠ 1),
      show fig1PairBaseCostNat 0 1 = 11 from by decide] at hsol_obj
    let a04 : Arc (Fin 5) := ⟨0, 4, ⟨by decide⟩⟩
    let a12 : Arc (Fin 5) := ⟨1, 2, ⟨by decide⟩⟩
    let a43 : Arc (Fin 5) := ⟨4, 3, ⟨by decide⟩⟩
    have hsum_w : ∑ a : Arc (Fin 5), edgeUpgradeWeight fig1Demand C1 C2 FP S₀ a * b a =
        2 * b a04 + b a12 + b a43 := by
      dsimp only [S₀, C1, C2, FP]; rw [sum_arc_fig1]
      simp [fig1_edgeUpgradeWeight_01, a04, a12, a43]; ring
    have hb_nn := h.2.2.2.2.2.2.1; have hb_sum := h.2.2.2.2.1
    have hle3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a04, a12, a43})
      fun a _ _ ↦ hb_nn a
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hle3
    have hb04 : b a04 = 2 := by norm_num at hsol_obj; linarith [hb_nn a12, hb_nn a43]
    ext a; rw [fig1_relaxEdges_01.1 a]
    by_cases ha : a = a04
    · subst ha; simp [show a04.1 = 0 ∧ a04.2.1 = 4 from ⟨rfl, rfl⟩, hb04]
    · have hnot : ¬ (a.1 = 0 ∧ a.2.1 = 4) := fun ⟨h1, h2⟩ ↦
        ha ((arc_eq_iff (by decide : fig1Adj 0 4 = true)).mpr ⟨h1, h2⟩)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, a04})
        fun x _ _ ↦ hb_nn x
      rw [Finset.sum_pair ha] at hle
      simp [hnot, (by linarith [hb_nn a] : b a = 0)]
  exact ⟨hy, hx, hb⟩

end GlobalAndMilpOptimality

/-! ### Search Space Graph and heuristic convergence on Figure 1 -/

section SearchSpaceAndHeuristics

private lemma fig1_isSwapLocalMinimum_iff (S : MedianConfig (Fin 5) 2) :
    IsSwapLocalMinimum
      (evalMedians fig1Demand 2 fig1Cost
        (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
        (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
        (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected))
      2 S.1 ↔ S.1 = ({0, 1} : Finset (Fin 5)) := by
  let f := evalMedians fig1Demand 2 fig1Cost
    (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
    (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
    (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
  change IsSwapLocalMinimum f 2 S.1 ↔ S.1 = ({0, 1} : Finset (Fin 5))
  have hloc01 : IsSwapLocalMinimum f 2 ({0, 1} : Finset (Fin 5)) :=
    isSwapLocalMinimum_of_globalMin (S := ⟨{0, 1}, by decide⟩) fun T ↦ by
      dsimp only [f]; rw [fig1_evalMedians_01]; exact fig1_globalMin_evalMedians T
  have hf := fig1_evalMedians_all_pairs; dsimp only at hf
  rcases hf with ⟨hf01, hf02, hf04, hf03, hf14, hf34, hf24, hf13, hf23, hf12⟩
  refine ⟨fun hS ↦ ?_, fun h ↦ h ▸ hloc01⟩
  have hkill : ∀ A T : Finset (Fin 5), S.1 = A →
      (A.card = 2 ∧ T.card = 2 ∧ (A \ T).card = 1) → f T < f A → False := fun A T hA ⟨h1, h2, h3⟩
      hlt ↦ absurd hlt (not_lt_of_ge ((hA ▸ hS) T (mem_swapNeighborhood_iff.mpr
        ⟨h2, (medianHammingDist_eq_card_sdiff (h1.trans h2.symm)).trans h3⟩)))
  rcases fin5_two_cases S.1 S.2 with h | h | h | h | h | h | h | h | h | h
  · exact h
  all_goals
    exfalso
    first
    | refine hkill _ {0, 1} h (by decide) ?_
    | refine hkill _ {0, 2} h (by decide) ?_
    | refine hkill _ {0, 4} h (by decide) ?_
    dsimp only [f]
    (try rw [hf01]); (try rw [hf02]); (try rw [hf04]); (try rw [hf03]); (try rw [hf14])
    (try rw [hf34]); (try rw [hf24]); (try rw [hf13]); (try rw [hf23]); (try rw [hf12])
    norm_num

private lemma fig1_localMin_eq_01 (T : Finset (Fin 5)) (hTc : T.card = 2)
    (hTl : IsSwapLocalMinimum
      (evalMedians fig1Demand 2 fig1Cost
        (fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
        (fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)
        (fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected)) 2 T) :
    T = ({0, 1} : Finset (Fin 5)) :=
  (fig1_isSwapLocalMinimum_iff ⟨T, hTc⟩).mp hTl

/-- On Figure 1, the Search Space Graph `ipmuSSG` has `10` vertices, `{0, 1}` is the unique swap
local minimum (`localOptCount = 1`), `ipmuSSG` has `9` arcs and `1` connected tree (`WCC = 1`),
and every `2`-median configuration reaches `{0, 1}` in `ipmuSSG`. -/
theorem fig1_ssg_unique_localOpt :
    let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let FP := fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let f := evalMedians fig1Demand 2 fig1Cost C1 C2 FP
    let G := ipmuSSG (Fin 5) fig1Demand 2 fig1Cost C1 C2 FP 2
    Fintype.card (MedianConfig (Fin 5) 2) = 10 ∧
    IsSwapLocalMinimum f 2 ({0, 1} : Finset (Fin 5)) ∧
    (∀ S : MedianConfig (Fin 5) 2,
      IsSwapLocalMinimum f 2 S.1 ↔ S.1 = ({0, 1} : Finset (Fin 5))) ∧
    localOptCount (Fin 5) f 2 = 1 ∧ G.arcCount = 9 ∧ Nat.card G.WCC = 1 ∧
    (∀ S : MedianConfig (Fin 5) 2,
      Relation.ReflTransGen G.Adj S ⟨({0, 1} : Finset (Fin 5)), by decide⟩) := by
  intro C1 C2 FP f G
  let S01 : MedianConfig (Fin 5) 2 := ⟨{0, 1}, by decide⟩
  have hloc01 := (fig1_isSwapLocalMinimum_iff S01).mpr rfl
  have hcount : localOptCount (Fin 5) f 2 = 1 := by
    classical
    have hfilt : (Finset.univ.filter fun S : MedianConfig (Fin 5) 2 ↦
        IsSwapLocalMinimum f 2 S.1) = {S01} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Subtype.ext_iff]; exact fig1_isSwapLocalMinimum_iff S
    rw [localOptCount_def]; exact (congrArg Finset.card hfilt).trans (Finset.card_singleton S01)
  exact ⟨by rw [card_medianConfig]; decide, hloc01, fig1_isSwapLocalMinimum_iff, hcount,
    by dsimp only [G]; rw [ipmuSSG_arcCount_eq, hcount]; decide,
    by dsimp only [G]; rw [ipmuSSG_wcc_card_eq_localOptCount, hcount],
    ssg_reflTransGen_of_localOptCount_eq_one hcount hloc01⟩

/-- On Figure 1, `localSearch` converges from every `2`-median starting configuration `S₀` to the
unique optimum `{0, 1}` with objective `7`. -/
theorem fig1_localSearch_eq (S₀ : Finset (Fin 5)) (hS₀ : S₀.card = 2) :
    let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let FP := fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let f := evalMedians fig1Demand 2 fig1Cost C1 C2 FP
    localSearch (Fin 5) f 2 S₀ = ({0, 1} : Finset (Fin 5)) ∧
      f (localSearch (Fin 5) f 2 S₀) = 7 := by
  intro C1 C2 FP f
  have heq := fig1_localMin_eq_01 _ (localSearch_card f hS₀) (localSearch_isSwapLocalMinimum f hS₀)
  refine ⟨heq, ?_⟩; rw [heq]; exact fig1_evalMedians_01

/-- On Figure 1, `grasp` converges to the unique optimum `{0, 1}` with objective `7` for every
`α ≤ 1`, `1 ≤ maxIters`, `1 ≤ maxItersWi`, and any candidate-selection function `pick`. -/
theorem fig1_grasp_eq {α : ℝ} {maxIters maxItersWi : ℕ}
    (pick : ℕ → ℕ → Finset (Fin 5) → Fin 5) (hα1 : α ≤ 1)
    (hIters : 1 ≤ maxIters) (hWi : 1 ≤ maxItersWi) :
    let C1 := fastestTime fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let C2 := fastestCost fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let FP := fastestArcs fig1Time fig1Cost fig1Time_nonneg fig1StronglyConnected
    let f := evalMedians fig1Demand 2 fig1Cost C1 C2 FP
    grasp (Fin 5) f α 2 maxIters maxItersWi pick = ({0, 1} : Finset (Fin 5)) ∧
      f (grasp (Fin 5) f α 2 maxIters maxItersWi pick) = 7 := by
  intro C1 C2 FP f
  have hpV : 2 ≤ Fintype.card (Fin 5) := by decide
  have heq := fig1_localMin_eq_01 _ (grasp_card f pick hα1 hpV hIters hWi)
    (grasp_isSwapLocalMinimum f pick hα1 hpV hIters hWi)
  refine ⟨heq, ?_⟩; rw [heq]; exact fig1_evalMedians_01

end SearchSpaceAndHeuristics

end Papers.arxiv_2602_16170
