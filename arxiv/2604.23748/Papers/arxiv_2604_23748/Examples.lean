module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart van Rossum, Rui Chen, and Andrea Lodi,
   "Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes", arXiv:2604.23748 (v1),
   https://arxiv.org/abs/2604.23748v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23748.Formulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Figure Instances and Non-Vacuity Witnesses

Formalization of the two worked examples illustrated in Figures 1 and 2 of Bart van Rossum,
Rui Chen, and Andrea Lodi, *Enforcing TSP-Optimality in Fair Vehicle Routing by Cutting Planes*
(`arXiv:2604.23748v1`):

1. **Range non-monotonicity and joint F-CVRP-TSP MILP non-vacuity (`Figure 1`)**:
   - Planar depot and seven customer coordinates `exampleCoords : Fin 8 → ℤ × ℤ`, symmetric
     integer-rounded Euclidean travel distances `exampleDist`, and admissible two-vehicle instance
     `exampleInst : CVRPInstance (Fin 8)` (`capacity = 4`, `vehicles = 2`, `budget = 3000`).
   - TSP-optimal solution `exampleTSPOptSol` with routes `[1, 2, 3]` (length `1297`) and
     `[4, 5, 6, 7]` (length `1524`), attaining `solutionRange = 227` and certifying joint
     feasibility of `IsTSPMILPFeasible` with `η - γ = 227`.
   - TSP-violating solution `exampleTSPViolSol` replacing `[1, 2, 3]` by `[1, 3, 2]` (length
     `1437`), which remains feasible for F-CVRP with strictly smaller range `87 < 227` while
     violating `IsFVRPTSPSolution`.
2. **Forward lifting of a TSP-optimality cut (`Figure 2`)**:
   - Five-vertex instance `liftingInst : CVRPInstance (Fin 5)` (`0 = depot`, `1 = v₁`, `2 = v₂`,
     `3 = v₃`, `4 = v₄`) demonstrating both the base TSP-violating path `[0, 1, 2, 3]`
     (`4 < 11` via `[0, 2, 1, 3]`) and the TSP-optimality lifted extension `[0, 1, 2, 4]`
     (`4 < 11` via `[0, 2, 1, 4]`), together with route non-optimality along `(v₂, v₄)` and a
     full feasible F-CVRP-TSP solution.

## Main declarations

- `Papers.arxiv_2604_23748.exampleCoords`, `Papers.arxiv_2604_23748.exampleDist`,
  `Papers.arxiv_2604_23748.exampleInst`, `Papers.arxiv_2604_23748.exampleInst_isAdmissible`
- `Papers.arxiv_2604_23748.exampleShortOptRoute`,
  `Papers.arxiv_2604_23748.exampleShortViolRoute`,
  `Papers.arxiv_2604_23748.exampleLongRoute`
- `Papers.arxiv_2604_23748.exampleTSPOptSol`,
  `Papers.arxiv_2604_23748.exampleTSPOptSol_isFVRPTSPSolution`,
  `Papers.arxiv_2604_23748.exampleTSPOptSol_range`
- `Papers.arxiv_2604_23748.exampleTSPViolSol`,
  `Papers.arxiv_2604_23748.exampleTSPViolSol_isFeasibleSolution`,
  `Papers.arxiv_2604_23748.exampleTSPViolSol_not_isFVRPTSPSolution`,
  `Papers.arxiv_2604_23748.exampleTSPViolSol_range`
- `Papers.arxiv_2604_23748.example_range_nonmonotone`,
  `Papers.arxiv_2604_23748.exampleInst_exists_isTSPMILPFeasible`
- `Papers.arxiv_2604_23748.liftingCoords`, `Papers.arxiv_2604_23748.liftingDist`,
  `Papers.arxiv_2604_23748.liftingInst`, `Papers.arxiv_2604_23748.liftingInst_isAdmissible`
- `Papers.arxiv_2604_23748.liftingInst_isTSPViolating_P`,
  `Papers.arxiv_2604_23748.liftingInst_isTSPViolating_ext`,
  `Papers.arxiv_2604_23748.liftingInst_not_isTSPOptimalRoute_of_prefix_ext`,
  `Papers.arxiv_2604_23748.liftingInst_exists_isFVRPTSPSolution`

## Source correspondence

- `figures/example.tex`:
  `exampleCoords`, `exampleDist`, `exampleInst`, `exampleTSPOptSol`, `exampleTSPViolSol`,
  `example_range_nonmonotone`, `exampleInst_exists_isTSPMILPFeasible`.
- `figures/lifting.tex`:
  `liftingCoords`, `liftingDist`, `liftingInst`, `liftingInst_isTSPViolating_P`,
  `liftingInst_isTSPViolating_ext`, `liftingInst_not_isTSPOptimalRoute_of_prefix_ext`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Optimization

namespace Papers.arxiv_2604_23748

section Helpers

private lemma natCast_nonneg (n : ℕ) : (0 : ℝ) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith

private lemma pathWeight_natCast {V : Type*} (w : V → V → ℕ) (P : List V) :
    pathWeight (fun u v ↦ (w u v : ℝ)) P = ((pathWeight w P : ℕ) : ℝ) := by
  induction P with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' => simp only [pathWeight_cons_cons, ih, Nat.cast_add]

private lemma perm_three_cases {α : Type*} {l : List α} {a b c : α}
    (h : l.Perm [a, b, c]) (hnd : [a, b, c].Nodup) :
    ∃ x y z : α,
      x ∈ [a, b, c] ∧ y ∈ [a, b, c] ∧ z ∈ [a, b, c] ∧
      [x, y, z].Nodup ∧ l = [x, y, z] := by
  have hlen : l.length = 3 := h.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨x, y, z, h.mem_iff.mp (by simp), h.mem_iff.mp (by simp),
    h.mem_iff.mp (by simp), h.nodup_iff.mpr hnd, rfl⟩

private lemma perm_four_cases {α : Type*} {l : List α} {a b c d : α}
    (h : l.Perm [a, b, c, d]) (hnd : [a, b, c, d].Nodup) :
    ∃ x y z w : α,
      x ∈ [a, b, c, d] ∧ y ∈ [a, b, c, d] ∧ z ∈ [a, b, c, d] ∧ w ∈ [a, b, c, d] ∧
      [x, y, z, w].Nodup ∧ l = [x, y, z, w] := by
  have hlen : l.length = 4 := h.length_eq
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | _⟩⟩⟩⟩ <;> simp at hlen
  refine ⟨x, y, z, w, h.mem_iff.mp (by simp), h.mem_iff.mp (by simp),
    h.mem_iff.mp (by simp), h.mem_iff.mp (by simp), h.nodup_iff.mpr hnd, rfl⟩

private lemma isFeasibleSolution_pair {V : Type*} [Fintype V] [DecidableEq V]
    {I : CVRPInstance V} {r₁ r₂ : FeasibleRoute I} (hne : r₁ ≠ r₂)
    (hpart : ∀ i ∈ I.customers, (i ∈ r₁.1.customers ∧ i ∉ r₂.1.customers) ∨
      (i ∉ r₁.1.customers ∧ i ∈ r₂.1.customers))
    (hveh : I.vehicles = 2)
    (hbud : r₁.1.length I + r₂.1.length I ≤ I.budget) :
    IsFeasibleSolution I {r₁, r₂} := by
  rw [isFeasibleSolution_def]
  refine ⟨(Finset.card_pair hne).trans hveh.symm, ?_, ?_⟩
  · intro i hi
    rcases hpart i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨r₁, ⟨by simp, h1⟩, ?_⟩
      rintro r ⟨hr, hir⟩
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · rfl
      · rw [Finset.mem_singleton.mp hr'] at hir
        exact absurd hir h2
    · refine ⟨r₂, ⟨by simp, h2⟩, ?_⟩
      rintro r ⟨hr, hir⟩
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact absurd hir h1
      · exact Finset.mem_singleton.mp hr'
  · rw [Finset.sum_pair hne]
    exact hbud

private lemma solutionRange_pair {V : Type*} [DecidableEq V] {I : CVRPInstance V}
    (r₁ r₂ : FeasibleRoute I) {a b : ℝ}
    (h1 : r₁.1.length I = a) (h2 : r₂.1.length I = b) (hab : a ≤ b) :
    solutionRange I {r₁, r₂} ⟨r₁, by simp⟩ = b - a := by
  let f : FeasibleRoute I → ℝ := fun r ↦ r.1.length I
  have hne : ({r₁, r₂} : Finset (FeasibleRoute I)).Nonempty := ⟨r₁, by simp⟩
  have hmax : (({r₁, r₂} : Finset (FeasibleRoute I)).image f).max' (hne.image f) = b := by
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) ?_
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · dsimp [f]; rw [h1]; exact hab
      · rw [Finset.mem_singleton.mp hr']; dsimp [f]; rw [h2]
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨r₂, by simp, by dsimp [f]; exact h2⟩)
  have hmin : (({r₁, r₂} : Finset (FeasibleRoute I)).image f).min' (hne.image f) = a := by
    refine le_antisymm ?_ (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r₁, by simp, by dsimp [f]; exact h1⟩)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · dsimp [f]; rw [h1]
      · rw [Finset.mem_singleton.mp hr']; dsimp [f]; rw [h2]; exact hab
  exact (solutionRange_def I {r₁, r₂} hne).trans (by rw [hmax, hmin])

end Helpers

section Figure1RangeNonMonotonicity

/-- Planar coordinates of depot `0` and customers `1, ..., 7` in Figure 1. -/
def exampleCoords : Fin 8 → ℤ × ℤ
  | 0 => (500, 80)
  | 1 => (600, 400)
  | 2 => (750, 600)
  | 3 => (850, 350)
  | 4 => (350, 250)
  | 5 => (180, 370)
  | 6 => (120, 570)
  | 7 => (280, 710)

theorem exampleCoords_injective : Function.Injective exampleCoords := by
  decide

/-- Upper-triangular integer-rounded Euclidean arc lengths for Figure 1. -/
def exampleArcUpper : Fin 8 → Fin 8 → ℕ
  | 0, 1 => 335
  | 0, 2 => 578
  | 0, 3 => 443
  | 1, 2 => 250
  | 1, 3 => 255
  | 2, 3 => 269
  | 0, 4 => 227
  | 4, 5 => 208
  | 5, 6 => 209
  | 6, 7 => 213
  | 0, 7 => 667
  | _, _ => 1000

/-- Symmetric integer-valued distance matrix for Figure 1 (`1000` on unused off-tour pairs). -/
def exampleDistNat (u v : Fin 8) : ℕ :=
  if u = v then 0 else if u < v then exampleArcUpper u v else exampleArcUpper v u

/-- Symmetric integer-rounded Euclidean travel distances between the eight vertices of Figure 1,
matching the exact rounded tour lengths `1297`, `1437`, and
`1524` (`1000` on unused off-tour pairs). -/
def exampleDist (u v : Fin 8) : ℝ :=
  (exampleDistNat u v : ℝ)

@[simp] theorem exampleDist_diag (u : Fin 8) : exampleDist u u = 0 := by
  simp [exampleDist, exampleDistNat]

theorem exampleDist_symm (u v : Fin 8) : exampleDist u v = exampleDist v u := by
  have h : exampleDistNat u v = exampleDistNat v u := by revert u v; decide
  simp [exampleDist, h]

theorem exampleDist_nonneg (u v : Fin 8) : 0 ≤ exampleDist u v :=
  natCast_nonneg (exampleDistNat u v)

/-- Two-vehicle CVRP instance of Figure 1 on `Fin 8`, with
depot `0`, unit customer demands, vehicle capacity `4`, fleet size `2`, distances `exampleDist`,
and total routing budget `3000`. -/
def exampleInst : CVRPInstance (Fin 8) where
  depot := 0
  demand := fun v ↦ if v = 0 then 0 else 1
  capacity := 4
  vehicles := 2
  dist := exampleDist
  budget := 3000

lemma exampleInst_def :
    exampleInst =
      { depot := 0
        demand := fun v ↦ if v = 0 then 0 else 1
        capacity := 4
        vehicles := 2
        dist := exampleDist
        budget := 3000 } := rfl

theorem exampleInst_isAdmissible : exampleInst.IsAdmissible := by
  refine ⟨rfl, ?_, ?_, by decide⟩
  · intro v hv
    simp only [exampleInst] at hv ⊢
    simp [hv]
  · intro v hv
    simp only [exampleInst] at hv ⊢
    simp [hv]

/-- TSP-optimal short route `[1, 2, 3]` (left panel of Figure 1), with tour length `1297`. -/
def exampleShortOptRoute : Route (Fin 8) :=
  ⟨[1, 2, 3]⟩

/-- TSP-violating short route `[1, 3, 2]` (right panel of Figure 1), with tour length `1437`. -/
def exampleShortViolRoute : Route (Fin 8) :=
  ⟨[1, 3, 2]⟩

/-- TSP-optimal long route `[4, 5, 6, 7]` (both panels of Figure 1), with tour length `1524`. -/
def exampleLongRoute : Route (Fin 8) :=
  ⟨[4, 5, 6, 7]⟩

lemma exampleShortOptRoute_def : exampleShortOptRoute = ⟨[1, 2, 3]⟩ := rfl

lemma exampleShortViolRoute_def : exampleShortViolRoute = ⟨[1, 3, 2]⟩ := rfl

lemma exampleLongRoute_def : exampleLongRoute = ⟨[4, 5, 6, 7]⟩ := rfl

theorem exampleShortOptRoute_isFeasibleRoute :
    exampleShortOptRoute.IsFeasibleRoute exampleInst := by
  rw [Route.isFeasibleRoute_iff]
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [Route.load_def]
  decide

theorem exampleShortViolRoute_isFeasibleRoute :
    exampleShortViolRoute.IsFeasibleRoute exampleInst := by
  rw [Route.isFeasibleRoute_iff]
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [Route.load_def]
  decide

theorem exampleLongRoute_isFeasibleRoute :
    exampleLongRoute.IsFeasibleRoute exampleInst := by
  rw [Route.isFeasibleRoute_iff]
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [Route.load_def]
  decide

@[simp] theorem exampleShortOptRoute_length :
    exampleShortOptRoute.length exampleInst = 1297 := by
  rw [Route.length_def]
  change pathWeight (fun u v ↦ (exampleDistNat u v : ℝ)) [0, 1, 2, 3, 0] = 1297
  rw [pathWeight_natCast]
  have h : pathWeight exampleDistNat [0, 1, 2, 3, 0] = 1297 := rfl
  rw [h]
  norm_num

@[simp] theorem exampleShortViolRoute_length :
    exampleShortViolRoute.length exampleInst = 1437 := by
  rw [Route.length_def]
  change pathWeight (fun u v ↦ (exampleDistNat u v : ℝ)) [0, 1, 3, 2, 0] = 1437
  rw [pathWeight_natCast]
  have h : pathWeight exampleDistNat [0, 1, 3, 2, 0] = 1437 := rfl
  rw [h]
  norm_num

@[simp] theorem exampleLongRoute_length :
    exampleLongRoute.length exampleInst = 1524 := by
  rw [Route.length_def]
  change pathWeight (fun u v ↦ (exampleDistNat u v : ℝ)) [0, 4, 5, 6, 7, 0] = 1524
  rw [pathWeight_natCast]
  have h : pathWeight exampleDistNat [0, 4, 5, 6, 7, 0] = 1524 := rfl
  rw [h]
  norm_num

theorem exampleShortOptRoute_isTSPOptimalRoute :
    IsTSPOptimalRoute exampleInst exampleShortOptRoute := by
  rw [isTSPOptimalRoute_def]
  intro r' hr' hmem
  have hperm : r'.customers.Perm [1, 2, 3] :=
    (List.perm_ext_iff_of_nodup hr'.customers_nodup (by decide)).mpr hmem
  obtain ⟨a, b, c, ha, hb, hc, hnd, hrc⟩ := perm_three_cases hperm (by decide)
  have hle : 1297 ≤ pathWeight exampleDistNat [0, a, b, c, 0] := by
    fin_cases a <;> first | exact absurd ha (by decide) |
    (fin_cases b <;> first | exact absurd hb (by decide) |
    (fin_cases c <;> first | exact absurd hc (by decide) |
    (first | exact absurd hnd (by decide) | decide)))
  rw [exampleShortOptRoute_length, Route.length_def]
  have hv : r'.vertices exampleInst = [0, a, b, c, 0] := by
    rw [Route.vertices_def, hrc]
    rfl
  rw [hv]
  change (1297 : ℝ) ≤ pathWeight (fun u v ↦ (exampleDistNat u v : ℝ)) [0, a, b, c, 0]
  rw [pathWeight_natCast]
  exact_mod_cast hle

theorem exampleShortViolRoute_isTSPViolatingRoute :
    IsTSPViolatingRoute exampleInst exampleShortViolRoute := by
  rw [isTSPViolatingRoute_def]
  refine ⟨exampleShortOptRoute, exampleShortOptRoute_isFeasibleRoute, ?_, ?_⟩
  · intro c
    simp [exampleShortOptRoute, exampleShortViolRoute]
    tauto
  · rw [exampleShortOptRoute_length, exampleShortViolRoute_length]
    norm_num

theorem exampleShortViolRoute_not_isTSPOptimalRoute :
    ¬ IsTSPOptimalRoute exampleInst exampleShortViolRoute :=
  isTSPViolatingRoute_iff_not_isTSPOptimalRoute.mp exampleShortViolRoute_isTSPViolatingRoute

theorem exampleLongRoute_isTSPOptimalRoute :
    IsTSPOptimalRoute exampleInst exampleLongRoute := by
  rw [isTSPOptimalRoute_def]
  intro r' hr' hmem
  have hperm : r'.customers.Perm [4, 5, 6, 7] :=
    (List.perm_ext_iff_of_nodup hr'.customers_nodup (by decide)).mpr hmem
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hnd, hrc⟩ := perm_four_cases hperm (by decide)
  have hle : 1524 ≤ pathWeight exampleDistNat [0, a, b, c, d, 0] := by
    fin_cases a <;> first | exact absurd ha (by decide) |
    (fin_cases b <;> first | exact absurd hb (by decide) |
    (fin_cases c <;> first | exact absurd hc (by decide) |
    (fin_cases d <;> first | exact absurd hd (by decide) |
    (first | exact absurd hnd (by decide) | decide))))
  rw [exampleLongRoute_length, Route.length_def]
  have hv : r'.vertices exampleInst = [0, a, b, c, d, 0] := by
    rw [Route.vertices_def, hrc]
    rfl
  rw [hv]
  change (1524 : ℝ) ≤ pathWeight (fun u v ↦ (exampleDistNat u v : ℝ)) [0, a, b, c, d, 0]
  rw [pathWeight_natCast]
  exact_mod_cast hle

/-- Feasible route wrapper for `exampleShortOptRoute`. -/
def exampleShortOptFeas : FeasibleRoute exampleInst :=
  ⟨exampleShortOptRoute, exampleShortOptRoute_isFeasibleRoute⟩

/-- Feasible route wrapper for `exampleShortViolRoute`. -/
def exampleShortViolFeas : FeasibleRoute exampleInst :=
  ⟨exampleShortViolRoute, exampleShortViolRoute_isFeasibleRoute⟩

/-- Feasible route wrapper for `exampleLongRoute`. -/
def exampleLongFeas : FeasibleRoute exampleInst :=
  ⟨exampleLongRoute, exampleLongRoute_isFeasibleRoute⟩

/-- Left-panel TSP-optimal solution `{[1, 2, 3], [4, 5, 6, 7]}` of Figure 1. -/
def exampleTSPOptSol : Finset (FeasibleRoute exampleInst) :=
  {exampleShortOptFeas, exampleLongFeas}

/-- Right-panel TSP-violating solution `{[1, 3, 2], [4, 5, 6, 7]}` of Figure 1. -/
def exampleTSPViolSol : Finset (FeasibleRoute exampleInst) :=
  {exampleShortViolFeas, exampleLongFeas}

private lemma exampleShortOptFeas_ne_long : exampleShortOptFeas ≠ exampleLongFeas := by
  intro h
  have hcust := congrArg (fun r : FeasibleRoute exampleInst ↦ r.1.customers) h
  simp [exampleShortOptFeas, exampleLongFeas, exampleShortOptRoute, exampleLongRoute] at hcust

private lemma exampleShortViolFeas_ne_long : exampleShortViolFeas ≠ exampleLongFeas := by
  intro h
  have hcust := congrArg (fun r : FeasibleRoute exampleInst ↦ r.1.customers) h
  simp [exampleShortViolFeas, exampleLongFeas, exampleShortViolRoute, exampleLongRoute] at hcust

theorem exampleTSPOptSol_nonempty : exampleTSPOptSol.Nonempty :=
  ⟨exampleShortOptFeas, by simp [exampleTSPOptSol]⟩

theorem exampleTSPViolSol_nonempty : exampleTSPViolSol.Nonempty :=
  ⟨exampleShortViolFeas, by simp [exampleTSPViolSol]⟩

theorem exampleTSPOptSol_isFeasibleSolution :
    IsFeasibleSolution exampleInst exampleTSPOptSol := by
  refine isFeasibleSolution_pair exampleShortOptFeas_ne_long (fun i hi ↦ ?_) rfl ?_
  · rw [CVRPInstance.mem_customers_iff] at hi
    fin_cases i
    · exact absurd rfl hi
    · exact Or.inl ⟨by decide, by decide⟩
    · exact Or.inl ⟨by decide, by decide⟩
    · exact Or.inl ⟨by decide, by decide⟩
    · exact Or.inr ⟨by decide, by decide⟩
    · exact Or.inr ⟨by decide, by decide⟩
    · exact Or.inr ⟨by decide, by decide⟩
    · exact Or.inr ⟨by decide, by decide⟩
  · change exampleShortOptRoute.length exampleInst + exampleLongRoute.length exampleInst ≤ 3000
    rw [exampleShortOptRoute_length, exampleLongRoute_length]
    norm_num

theorem exampleTSPOptSol_isFVRPTSPSolution :
    IsFVRPTSPSolution exampleInst exampleTSPOptSol := by
  rw [isFVRPTSPSolution_def]
  refine ⟨exampleTSPOptSol_isFeasibleSolution, ?_⟩
  intro r hr
  simp only [exampleTSPOptSol, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · exact exampleShortOptRoute_isTSPOptimalRoute
  · exact exampleLongRoute_isTSPOptimalRoute

theorem exampleTSPOptSol_range :
    solutionRange exampleInst exampleTSPOptSol exampleTSPOptSol_nonempty = 227 := by
  have h := solutionRange_pair exampleShortOptFeas exampleLongFeas
    exampleShortOptRoute_length exampleLongRoute_length (by norm_num : (1297 : ℝ) ≤ 1524)
  exact h.trans (by norm_num)

theorem exampleTSPViolSol_isFeasibleSolution :
    IsFeasibleSolution exampleInst exampleTSPViolSol := by
  refine isFeasibleSolution_pair exampleShortViolFeas_ne_long (fun i hi ↦ ?_) rfl ?_
  · rw [CVRPInstance.mem_customers_iff] at hi
    fin_cases i
    · exact absurd rfl hi
    · exact Or.inl ⟨by decide, by decide⟩
    · exact Or.inl ⟨by decide, by decide⟩
    · exact Or.inl ⟨by decide, by decide⟩
    · exact Or.inr ⟨by decide, by decide⟩
    · exact Or.inr ⟨by decide, by decide⟩
    · exact Or.inr ⟨by decide, by decide⟩
    · exact Or.inr ⟨by decide, by decide⟩
  · change exampleShortViolRoute.length exampleInst + exampleLongRoute.length exampleInst ≤ 3000
    rw [exampleShortViolRoute_length, exampleLongRoute_length]
    norm_num

theorem exampleTSPViolSol_not_isFVRPTSPSolution :
    ¬ IsFVRPTSPSolution exampleInst exampleTSPViolSol := by
  intro h
  exact exampleShortViolRoute_not_isTSPOptimalRoute
    (h.tspOptimal (r := exampleShortViolFeas) (by simp [exampleTSPViolSol]))

theorem exampleTSPViolSol_range :
    solutionRange exampleInst exampleTSPViolSol exampleTSPViolSol_nonempty = 87 := by
  have h := solutionRange_pair exampleShortViolFeas exampleLongFeas
    exampleShortViolRoute_length exampleLongRoute_length (by norm_num : (1437 : ℝ) ≤ 1524)
  exact h.trans (by norm_num)

/-- Non-monotonicity of the fairness range objective (Figure 1):
replacing the TSP-optimal short route `[1, 2, 3]` by the strictly longer TSP-violating route
`[1, 3, 2]` over the same customer set yields a feasible F-CVRP solution with strictly smaller
range (`87 < 227`), while violating F-CVRP-TSP feasibility. -/
theorem example_range_nonmonotone :
    IsFeasibleSolution exampleInst exampleTSPViolSol ∧
      ¬ IsFVRPTSPSolution exampleInst exampleTSPViolSol ∧
      IsFVRPTSPSolution exampleInst exampleTSPOptSol ∧
      solutionRange exampleInst exampleTSPViolSol exampleTSPViolSol_nonempty <
        solutionRange exampleInst exampleTSPOptSol exampleTSPOptSol_nonempty := by
  refine ⟨exampleTSPViolSol_isFeasibleSolution, exampleTSPViolSol_not_isFVRPTSPSolution,
    exampleTSPOptSol_isFVRPTSPSolution, ?_⟩
  rw [exampleTSPViolSol_range, exampleTSPOptSol_range]
  norm_num

/-- Joint non-vacuity of the F-CVRP-TSP MILP formulation on `exampleInst`: there exist Big-`M`,
range variables `(η, γ)`, and a binary route vector `x` satisfying `IsTSPMILPFeasible` with
exact range `η - γ = 227`. -/
theorem exampleInst_exists_isTSPMILPFeasible :
    ∃ M η γ x, IsTSPMILPFeasible exampleInst M η γ x ∧ η - γ = 227 := by
  have hnn : ∀ r ∈ exampleTSPOptSol, 0 ≤ r.1.length exampleInst := by
    intro r _
    rw [Route.length_def]
    change 0 ≤ pathWeight (fun u v ↦ (exampleDistNat u v : ℝ)) (r.1.vertices exampleInst)
    rw [pathWeight_natCast]
    exact natCast_nonneg _
  have hM : ∃ r ∈ exampleTSPOptSol, r.1.length exampleInst ≤ (3000 : ℝ) := by
    refine ⟨exampleLongFeas, by simp [exampleTSPOptSol], ?_⟩
    change exampleLongRoute.length exampleInst ≤ 3000
    rw [exampleLongRoute_length]
    norm_num
  have hspec :=
    exampleTSPOptSol_isFeasibleSolution.isMILPFeasible_solIndicator_range
      exampleInst_isAdmissible hnn hM
  dsimp only at hspec
  refine ⟨3000, _, _, solIndicator exampleTSPOptSol, ⟨hspec.1, ?_⟩, ?_⟩
  · intro r hr
    exact exampleTSPOptSol_isFVRPTSPSolution.tspOptimal (solIndicator_eq_one_iff.mp hr)
  · rw [← hspec.2, exampleTSPOptSol_range]

end Figure1RangeNonMonotonicity

section Figure2LiftingInstance

/-- Planar coordinates of depot `0` and customers `v₁ = 1, v₂ = 2, v₃ = 3, v₄ = 4` in Figure 2. -/
def liftingCoords : Fin 5 → ℤ × ℤ
  | 0 => (500, 80)
  | 1 => (220, 700)
  | 2 => (780, 200)
  | 3 => (780, 700)
  | 4 => (500, 850)

theorem liftingCoords_injective : Function.Injective liftingCoords := by
  decide

/-- Integer-valued directed arc weights for the five-vertex lifting instance of Figure 2. -/
def liftingDistNat : Fin 5 → Fin 5 → ℕ
  | 0, 1 => 2
  | 0, 2 => 1
  | 1, 2 => 5
  | 2, 1 => 1
  | 2, 3 => 4
  | 1, 3 => 2
  | 2, 4 => 4
  | 1, 4 => 2
  | u, v => if u = v then 0 else 10

/-- Directed travel distances on the five-vertex lifting instance of Figure 2, making both `[0,
1, 2, 3]` (`4 < 11` via `[0, 2, 1, 3]`) and its
extension `[0, 1, 2, 4]` (`4 < 11` via `[0, 2, 1, 4]`) TSP-violating. -/
def liftingDist (u v : Fin 5) : ℝ :=
  (liftingDistNat u v : ℝ)

@[simp] theorem liftingDist_diag (u : Fin 5) : liftingDist u u = 0 := by
  fin_cases u <;> simp [liftingDist, liftingDistNat]

theorem liftingDist_nonneg (u v : Fin 5) : 0 ≤ liftingDist u v :=
  natCast_nonneg (liftingDistNat u v)

/-- Single-vehicle CVRP instance of Figure 2 on `Fin 5` (`0 = depot`,
`1 = v₁`, `2 = v₂`, `3 = v₃`, `4 = v₄`), with unit customer demands, capacity `4`, fleet size `1`,
distances `liftingDist`, and budget `100`. -/
def liftingInst : CVRPInstance (Fin 5) where
  depot := 0
  demand := fun v ↦ if v = 0 then 0 else 1
  capacity := 4
  vehicles := 1
  dist := liftingDist
  budget := 100

lemma liftingInst_def :
    liftingInst =
      { depot := 0
        demand := fun v ↦ if v = 0 then 0 else 1
        capacity := 4
        vehicles := 1
        dist := liftingDist
        budget := 100 } := rfl

theorem liftingInst_isAdmissible : liftingInst.IsAdmissible := by
  refine ⟨rfl, ?_, ?_, by decide⟩
  · intro v hv
    simp only [liftingInst] at hv ⊢
    simp [hv]
  · intro v hv
    simp only [liftingInst] at hv ⊢
    simp [hv]

private lemma liftingInst_isRouteSubpath_P : IsRouteSubpath liftingInst [0, 1, 2, 3] := by
  rw [isRouteSubpath_def]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ ([1, 2] : List (Fin 5)) := by simpa [Digraph.pathInterior_def] using hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl <;> decide
  · intro _
    simp [Digraph.pathInterior_def]
  · intro _
    simp [Digraph.pathInterior_def]
  · intro _ hhl
    simp at hhl

private lemma liftingInst_isRouteSubpath_ext : IsRouteSubpath liftingInst [0, 1, 2, 4] := by
  rw [isRouteSubpath_def]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ ([1, 2] : List (Fin 5)) := by simpa [Digraph.pathInterior_def] using hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl <;> decide
  · intro _
    simp [Digraph.pathInterior_def]
  · intro _
    simp [Digraph.pathInterior_def]
  · intro _ hhl
    simp at hhl

/-- The base path `P = [0, 1, 2, 3]` (`0 → v₁ → v₂ → v₃`) of Figure 2 is
TSP-violating because `[0, 2, 1, 3]` visits the same interior customers `{v₁, v₂}` with weight
`4 < 11`. -/
theorem liftingInst_isTSPViolating_P : IsTSPViolatingPath liftingInst [0, 1, 2, 3] := by
  rw [isTSPViolatingPath_def]
  refine ⟨liftingInst_isRouteSubpath_P, [0, 2, 1, 3], by decide, rfl, rfl, by decide, ?_, ?_⟩
  · intro v
    simp [Digraph.pathInterior_def]
    tauto
  · change pathWeight (fun u v ↦ (liftingDistNat u v : ℝ)) [0, 2, 1, 3] <
      pathWeight (fun u v ↦ (liftingDistNat u v : ℝ)) [0, 1, 2, 3]
    rw [pathWeight_natCast, pathWeight_natCast]
    have h1 : pathWeight liftingDistNat [0, 2, 1, 3] = 4 := rfl
    have h2 : pathWeight liftingDistNat [0, 1, 2, 3] = 11 := rfl
    rw [h1, h2]
    norm_num

/-- The lifted extension `[0, 1, 2, 4]` (`0 → v₁ → v₂ → v₄`, dotted arc `(v₂, v₄)` in Figure 2)
is TSP-violating because `[0, 2, 1, 4]` visits the same interior customers
`{v₁, v₂}` with weight `4 < 11`. -/
theorem liftingInst_isTSPViolating_ext : IsTSPViolatingPath liftingInst [0, 1, 2, 4] := by
  rw [isTSPViolatingPath_def]
  refine ⟨liftingInst_isRouteSubpath_ext, [0, 2, 1, 4], by decide, rfl, rfl, by decide, ?_, ?_⟩
  · intro v
    simp [Digraph.pathInterior_def]
    tauto
  · change pathWeight (fun u v ↦ (liftingDistNat u v : ℝ)) [0, 2, 1, 4] <
      pathWeight (fun u v ↦ (liftingDistNat u v : ℝ)) [0, 1, 2, 4]
    rw [pathWeight_natCast, pathWeight_natCast]
    have h1 : pathWeight liftingDistNat [0, 2, 1, 4] = 4 := rfl
    have h2 : pathWeight liftingDistNat [0, 1, 2, 4] = 11 := rfl
    rw [h1, h2]
    norm_num

/-- Any feasible route in `liftingInst` extending `[0, 1, 2, 4]` from the depot fails to be
TSP-optimal. -/
theorem liftingInst_not_isTSPOptimalRoute_of_prefix_ext {r : Route (Fin 5)}
    (hr : r.IsFeasibleRoute liftingInst) {suf : List (Fin 5)}
    (heq : [0, 1, 2, 4] ++ suf = r.vertices liftingInst) :
    ¬ IsTSPOptimalRoute liftingInst r :=
  not_isTSPOptimalRoute_of_infix_isTSPViolatingPath hr
    (by rw [List.nil_append]; exact heq) liftingInst_isTSPViolating_ext

/-- TSP-optimal single-vehicle tour `[2, 1, 3, 4]` for `liftingInst` with tour length `24`. -/
def liftingOptRoute : Route (Fin 5) :=
  ⟨[2, 1, 3, 4]⟩

theorem liftingOptRoute_isFeasibleRoute : liftingOptRoute.IsFeasibleRoute liftingInst := by
  rw [Route.isFeasibleRoute_iff]
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [Route.load_def]
  decide

@[simp] theorem liftingOptRoute_length : liftingOptRoute.length liftingInst = 24 := by
  rw [Route.length_def]
  change pathWeight (fun u v ↦ (liftingDistNat u v : ℝ)) [0, 2, 1, 3, 4, 0] = 24
  rw [pathWeight_natCast]
  have h : pathWeight liftingDistNat [0, 2, 1, 3, 4, 0] = 24 := rfl
  rw [h]
  norm_num

theorem liftingOptRoute_isTSPOptimalRoute :
    IsTSPOptimalRoute liftingInst liftingOptRoute := by
  rw [isTSPOptimalRoute_def]
  intro r' hr' hmem
  have hperm : r'.customers.Perm [2, 1, 3, 4] :=
    (List.perm_ext_iff_of_nodup hr'.customers_nodup (by decide)).mpr hmem
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hnd, hrc⟩ := perm_four_cases hperm (by decide)
  have hle : 24 ≤ pathWeight liftingDistNat [0, a, b, c, d, 0] := by
    fin_cases a <;> first | exact absurd ha (by decide) |
    (fin_cases b <;> first | exact absurd hb (by decide) |
    (fin_cases c <;> first | exact absurd hc (by decide) |
    (fin_cases d <;> first | exact absurd hd (by decide) |
    (first | exact absurd hnd (by decide) | decide))))
  rw [liftingOptRoute_length, Route.length_def]
  have hv : r'.vertices liftingInst = [0, a, b, c, d, 0] := by
    rw [Route.vertices_def, hrc]
    rfl
  rw [hv]
  change (24 : ℝ) ≤ pathWeight (fun u v ↦ (liftingDistNat u v : ℝ)) [0, a, b, c, d, 0]
  rw [pathWeight_natCast]
  exact_mod_cast hle

/-- Non-vacuity of `liftingInst`: the single-vehicle tour `[2, 1, 3, 4]` is TSP-optimal and
yields a feasible F-CVRP-TSP solution of length `24 ≤ 100`. -/
theorem liftingInst_exists_isFVRPTSPSolution :
    ∃ S : Finset (FeasibleRoute liftingInst), IsFVRPTSPSolution liftingInst S := by
  let rFeas : FeasibleRoute liftingInst := ⟨liftingOptRoute, liftingOptRoute_isFeasibleRoute⟩
  refine ⟨{rFeas}, ?_⟩
  rw [isFVRPTSPSolution_def, isFeasibleSolution_def]
  refine ⟨⟨Finset.card_singleton _, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [CVRPInstance.mem_customers_iff] at hi
    refine ⟨rFeas, ⟨Finset.mem_singleton_self _, ?_⟩, ?_⟩
    · fin_cases i
      · exact absurd rfl hi
      · decide
      · decide
      · decide
      · decide
    · rintro r' ⟨hr', _⟩
      exact Finset.mem_singleton.mp hr'
  · rw [Finset.sum_singleton]
    change liftingOptRoute.length liftingInst ≤ 100
    rw [liftingOptRoute_length]
    norm_num
  · intro r' hr'
    rw [Finset.mem_singleton.mp hr']
    exact liftingOptRoute_isTSPOptimalRoute

end Figure2LiftingInstance

end Papers.arxiv_2604_23748
