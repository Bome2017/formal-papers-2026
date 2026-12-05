module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Emil Korladinov, Antonin Novak,
   Zdeněk Hanzálek, Erik Sonntag, František Štěpánek, "Integrated packing, placement,
   scheduling, and routing of personalized production: a pharmaceutical Industry 4.0 use-case
   with a planar transport system", arXiv:2604.21029 (v1), https://arxiv.org/abs/2604.21029.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21029.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Worked Placement Example ($4 \times 4 \sim 2$ Square Layout)

Formalizes and verifies the concrete $4 \times 4 \sim 2$ square layout placement example from
Section 5 (Figure 6, , ,
, `main_arxiv.tex:629-673` and
`figs/square_4x4_placement.tex`) of `arXiv:2604.21029v1`.

Proves exact SHPPN costs `3`, `6`, and `3` for the three historical orders (both upper bounds via
explicit routes and lower bounds over all feasible routes, including both dispensers of
atorvastatin) and the exact mean placement objective `placementObj = 4`.

## Main declarations

- `ExampleDrug`, `examplePacking`, `examplePlacement`, `exampleOrders`
- `example_shppnCost_order1`, `example_shppnCost_order2`, `example_shppnCost_order3`
- `example_placementObj_eq_four`

## Source correspondence

- `main_arxiv.tex` (`arXiv:2604.21029v1`, Section 5, Figure 6,
  , lines 629–673) and
  `figs/square_4x4_placement.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_21029

/-- The 18 pharmaceutical active ingredients appearing in the worked $4 \times 4 \sim 2$
placement instance. -/
inductive ExampleDrug : Type
  | omeprazole
  | levothyroxine
  | lovastatin
  | valsartan
  | metformin
  | glipizide
  | pravastatin
  | lisinopril
  | simvastatin
  | metoprolol
  | clopidogrel
  | hydrochlorothiazide
  | losartan
  | amlodipine
  | atorvastatin
  | warfarin
  | atenolol
  | furosemide
  deriving DecidableEq, Repr

/-- Coordinates of the 14 unplaced dispensing tiles and 2 interfaces in the worked
$4 \times 4 \sim 2$ layout, using 1-based `(x, y)` coordinates. -/
def exampleSlotCoord : Fin 14 ⊕ Fin 2 → ℕ × ℕ
  | .inl 0 => (1, 4)
  | .inl 1 => (1, 3)
  | .inl 2 => (1, 2)
  | .inl 3 => (1, 1)
  | .inl 4 => (2, 4)
  | .inl 5 => (2, 3)
  | .inl 6 => (2, 2)
  | .inl 7 => (3, 4)
  | .inl 8 => (3, 2)
  | .inl 9 => (3, 1)
  | .inl 10 => (4, 4)
  | .inl 11 => (4, 3)
  | .inl 12 => (4, 2)
  | .inl 13 => (4, 1)
  | .inr 0 => (2, 1)
  | .inr 1 => (3, 3)

/-- Inverse lookup mapping coordinates of `squareLayout 4` back to tile/interface slots. -/
def exampleCoordToSlot (p : ℕ × ℕ) : Fin 14 ⊕ Fin 2 :=
  match p with
  | (1, 4) => .inl 0
  | (1, 3) => .inl 1
  | (1, 2) => .inl 2
  | (1, 1) => .inl 3
  | (2, 4) => .inl 4
  | (2, 3) => .inl 5
  | (2, 2) => .inl 6
  | (3, 4) => .inl 7
  | (3, 2) => .inl 8
  | (3, 1) => .inl 9
  | (4, 4) => .inl 10
  | (4, 3) => .inl 11
  | (4, 2) => .inl 12
  | (4, 1) => .inl 13
  | (2, 1) => .inr 0
  | _ => .inr 1

/-- The bijective placement $\varphi$ on `squareLayout 4` for the worked $4 \times 4 \sim 2$
instance. -/
def examplePlacement : Placement (squareLayout 4) 14 2 where
  toFun s := ⟨exampleSlotCoord s, by
    rcases s with j | i
    · fin_cases j <;> simp [exampleSlotCoord]
    · fin_cases i <;> simp [exampleSlotCoord]⟩
  invFun h := exampleCoordToSlot h.1
  left_inv s := by
    rcases s with j | i
    · fin_cases j <;> rfl
    · fin_cases i <;> rfl
  right_inv := by
    rintro ⟨⟨x, y⟩, hxy⟩
    simp only [mem_squareLayout_iff] at hxy
    rcases hxy with ⟨⟨hx1, hx4⟩, ⟨hy1, hy4⟩⟩
    have hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
    have hy : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;> rfl

/-- Drug packing on the 14 dispensing tiles of the worked $4 \times 4 \sim 2$ instance.
Note that `atorvastatin` is dispensed on two tiles: tile `9` at `(3, 1)` and tile `11` at
`(4, 3)`. -/
def examplePacking : Fin 14 → Finset ExampleDrug
  | 0 => {.omeprazole}
  | 1 => {.levothyroxine}
  | 2 => {.lovastatin}
  | 3 => {.valsartan}
  | 4 => {.metformin, .glipizide, .pravastatin}
  | 5 => {.lisinopril}
  | 6 => {.simvastatin}
  | 7 => {.metoprolol, .clopidogrel}
  | 8 => {.hydrochlorothiazide}
  | 9 => {.losartan, .amlodipine, .atorvastatin}
  | 10 => {.warfarin}
  | 11 => {.atorvastatin}
  | 12 => {.atenolol}
  | 13 => {.furosemide}

/-- The three historical customer orders in the worked $4 \times 4 \sim 2$ placement instance. -/
def exampleOrders : Fin 3 → Finset ExampleDrug
  | 0 => {.atorvastatin, .hydrochlorothiazide}
  | 1 => {.omeprazole}
  | 2 => {.lisinopril, .simvastatin}

private lemma example_disp_at (j : Fin 14) :
    dispCoord examplePlacement j = exampleSlotCoord (.inl j) := rfl

private lemma example_iface_at (i : Fin 2) :
    ifaceCoord examplePlacement i = exampleSlotCoord (.inr i) := rfl

private lemma example_order_feasible (p : Fin 3) :
    OrderFeasible examplePacking 2 (exampleOrders p) := by
  refine ⟨by omega, fun g hg ↦ ?_⟩
  fin_cases p <;> simp only [exampleOrders, Finset.mem_insert, Finset.mem_singleton] at hg
  · rcases hg with rfl | rfl
    · exact ⟨9, by simp [examplePacking]⟩
    · exact ⟨8, by simp [examplePacking]⟩
  · subst hg
    exact ⟨0, by simp [examplePacking]⟩
  · rcases hg with rfl | rfl
    · exact ⟨5, by simp [examplePacking]⟩
    · exact ⟨6, by simp [examplePacking]⟩

private lemma sublist_append_drop_left {α : Type*} {l₁ l₂ : List α} (p : List α)
    (h : l₁.Sublist l₂) : l₁.Sublist (p ++ l₂) := by
  induction p with
  | nil => exact h
  | cons a p ih => exact List.Sublist.cons a ih

private lemma route_length_ge_via_one {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {S : Finset G} (φ : Placement H k m) (r : SHPPNRoute D m S)
    {j : Fin k} (hj : j ∈ r.tiles) :
    manhattanDist (ifaceCoord φ r.startIface) (dispCoord φ j) +
      manhattanDist (dispCoord φ j) (ifaceCoord φ r.endIface) ≤ r.length φ := by
  have hmem : dispCoord φ j ∈ r.tiles.map (dispCoord φ) := List.mem_map_of_mem hj
  rcases List.append_of_mem hmem with ⟨p, q, hpq⟩
  have hsub : [ifaceCoord φ r.startIface, dispCoord φ j, ifaceCoord φ r.endIface].Sublist
      (r.coords φ) := by
    rw [SHPPNRoute.coords_def, hpq, List.append_assoc, List.cons_append]
    refine List.Sublist.cons_cons _ ?_
    exact sublist_append_drop_left p (List.Sublist.cons_cons _
      (sublist_append_drop_left q (List.Sublist.cons_cons _ (List.nil_sublist _))))
  have hle := coordPathLength_sublist_le hsub
  simpa [SHPPNRoute.length_def, coordPathLength_cons_cons, coordPathLength_singleton] using hle

private lemma route_length_ge_via_two {G : Type*} {H : Finset (ℕ × ℕ)} {k m : ℕ}
    {D : Fin k → Finset G} {S : Finset G} (φ : Placement H k m) (r : SHPPNRoute D m S)
    {j₁ j₂ : Fin k} (hj₁ : j₁ ∈ r.tiles) (hj₂ : j₂ ∈ r.tiles) :
    min (manhattanDist (ifaceCoord φ r.startIface) (dispCoord φ j₁) +
          manhattanDist (dispCoord φ j₁) (dispCoord φ j₂) +
          manhattanDist (dispCoord φ j₂) (ifaceCoord φ r.endIface))
        (manhattanDist (ifaceCoord φ r.startIface) (dispCoord φ j₂) +
          manhattanDist (dispCoord φ j₂) (dispCoord φ j₁) +
          manhattanDist (dispCoord φ j₁) (ifaceCoord φ r.endIface)) ≤ r.length φ := by
  have hmem₁ : dispCoord φ j₁ ∈ r.tiles.map (dispCoord φ) := List.mem_map_of_mem hj₁
  have hmem₂ : dispCoord φ j₂ ∈ r.tiles.map (dispCoord φ) := List.mem_map_of_mem hj₂
  rcases List.append_of_mem hmem₁ with ⟨p, q, hpq⟩
  have hmem₂' : dispCoord φ j₂ ∈ p ∨ dispCoord φ j₂ = dispCoord φ j₁ ∨ dispCoord φ j₂ ∈ q := by
    rw [hpq] at hmem₂
    simpa [List.mem_append, List.mem_cons] using hmem₂
  rcases hmem₂' with hp | heq | hq
  · rcases List.append_of_mem hp with ⟨p₁, p₂, rfl⟩
    have hsub : [ifaceCoord φ r.startIface, dispCoord φ j₂, dispCoord φ j₁,
        ifaceCoord φ r.endIface].Sublist (r.coords φ) := by
      rw [SHPPNRoute.coords_def, hpq, List.append_assoc, List.append_assoc, List.cons_append,
        List.cons_append]
      refine List.Sublist.cons_cons _ ?_
      exact sublist_append_drop_left p₁ (List.Sublist.cons_cons _
        (sublist_append_drop_left p₂ (List.Sublist.cons_cons _
          (sublist_append_drop_left q (List.Sublist.cons_cons _ (List.nil_sublist _))))))
    have hle := coordPathLength_sublist_le hsub
    simp only [coordPathLength_cons_cons, coordPathLength_singleton, Nat.add_zero] at hle
    exact (min_le_right _ _).trans (by rw [SHPPNRoute.length_def]; omega)
  · have h1 := route_length_ge_via_one φ r hj₁
    rw [heq, manhattanDist_self]
    exact (min_le_left _ _).trans (by omega)
  · rcases List.append_of_mem hq with ⟨q₁, q₂, rfl⟩
    have hsub : [ifaceCoord φ r.startIface, dispCoord φ j₁, dispCoord φ j₂,
        ifaceCoord φ r.endIface].Sublist (r.coords φ) := by
      rw [SHPPNRoute.coords_def, hpq, List.append_assoc, List.cons_append, List.append_assoc,
        List.cons_append]
      refine List.Sublist.cons_cons _ ?_
      exact sublist_append_drop_left p (List.Sublist.cons_cons _
        (sublist_append_drop_left q₁ (List.Sublist.cons_cons _
          (sublist_append_drop_left q₂ (List.Sublist.cons_cons _ (List.nil_sublist _))))))
    have hle := coordPathLength_sublist_le hsub
    simp only [coordPathLength_cons_cons, coordPathLength_singleton, Nat.add_zero] at hle
    exact (min_le_left _ _).trans (by rw [SHPPNRoute.length_def]; omega)

/-- Order `#1` (`{atorvastatin, hydrochlorothiazide}`) has exact SHPPN cost `3`, attained by
`(2, 1) → (3, 1) → (3, 2) → (3, 3)`. -/
theorem example_shppnCost_order1 :
    shppnCost examplePacking examplePlacement (exampleOrders 0) = 3 := by
  apply le_antisymm
  · let r : SHPPNRoute examplePacking 2 (exampleOrders 0) := {
      startIface := 0
      endIface := 1
      tiles := [9, 8]
      covers := fun g hg ↦ by
        simp only [exampleOrders, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact ⟨9, by simp, by simp [examplePacking]⟩
        · exact ⟨8, by simp, by simp [examplePacking]⟩
    }
    have hlen : r.length examplePlacement = 3 := by
      simp [r, SHPPNRoute.length_def, SHPPNRoute.coords_def, dispCoord_def, ifaceCoord_def,
        examplePlacement, exampleSlotCoord, manhattanDist_def, Nat.dist]
    exact (shppnCost_le r).trans hlen.le
  · rw [le_shppnCost_iff (example_order_feasible 0)]
    intro r
    rcases r.covers .atorvastatin (by simp [exampleOrders]) with ⟨ja, hja, hga⟩
    rcases r.covers .hydrochlorothiazide (by simp [exampleOrders]) with ⟨jh, hjh, hgh⟩
    have hja_cases : ja = 9 ∨ ja = 11 := by
      fin_cases ja <;> simp [examplePacking] at hga ⊢
    have hjh_eq : jh = 8 := by
      fin_cases jh <;> simp [examplePacking] at hgh ⊢
    subst hjh_eq
    have htwo := route_length_ge_via_two examplePlacement r hja hjh
    generalize r.startIface = s at htwo
    generalize r.endIface = e at htwo
    rcases hja_cases with rfl | rfl <;>
      (fin_cases s <;> fin_cases e <;>
        (simp only [example_disp_at, example_iface_at, exampleSlotCoord, manhattanDist_def,
          Nat.dist] at htwo; omega))

/-- Order `#2` (`{omeprazole}`) has exact SHPPN cost `6`, attained by
`(3, 3) → (1, 4) → (3, 3)`. -/
theorem example_shppnCost_order2 :
    shppnCost examplePacking examplePlacement (exampleOrders 1) = 6 := by
  apply le_antisymm
  · let r : SHPPNRoute examplePacking 2 (exampleOrders 1) := {
      startIface := 1
      endIface := 1
      tiles := [0]
      covers := fun g hg ↦ by
        simp only [exampleOrders, Finset.mem_singleton] at hg
        subst hg
        exact ⟨0, by simp, by simp [examplePacking]⟩
    }
    have hlen : r.length examplePlacement = 6 := by
      simp [r, SHPPNRoute.length_def, SHPPNRoute.coords_def, dispCoord_def, ifaceCoord_def,
        examplePlacement, exampleSlotCoord, manhattanDist_def, Nat.dist]
    exact (shppnCost_le r).trans hlen.le
  · rw [le_shppnCost_iff (example_order_feasible 1)]
    intro r
    rcases r.covers .omeprazole (by simp [exampleOrders]) with ⟨jo, hjo, hgo⟩
    have hjo_eq : jo = 0 := by
      fin_cases jo <;> simp [examplePacking] at hgo ⊢
    subst hjo_eq
    have hone := route_length_ge_via_one examplePlacement r hjo
    generalize r.startIface = s at hone
    generalize r.endIface = e at hone
    fin_cases s <;> fin_cases e <;>
      (simp only [example_disp_at, example_iface_at, exampleSlotCoord, manhattanDist_def,
        Nat.dist] at hone; omega)

/-- Order `#3` (`{lisinopril, simvastatin}`) has exact SHPPN cost `3`, attained by
`(3, 3) → (2, 3) → (2, 2) → (2, 1)`. -/
theorem example_shppnCost_order3 :
    shppnCost examplePacking examplePlacement (exampleOrders 2) = 3 := by
  apply le_antisymm
  · let r : SHPPNRoute examplePacking 2 (exampleOrders 2) := {
      startIface := 1
      endIface := 0
      tiles := [5, 6]
      covers := fun g hg ↦ by
        simp only [exampleOrders, Finset.mem_insert, Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact ⟨5, by simp, by simp [examplePacking]⟩
        · exact ⟨6, by simp, by simp [examplePacking]⟩
    }
    have hlen : r.length examplePlacement = 3 := by
      simp [r, SHPPNRoute.length_def, SHPPNRoute.coords_def, dispCoord_def, ifaceCoord_def,
        examplePlacement, exampleSlotCoord, manhattanDist_def, Nat.dist]
    exact (shppnCost_le r).trans hlen.le
  · rw [le_shppnCost_iff (example_order_feasible 2)]
    intro r
    rcases r.covers .lisinopril (by simp [exampleOrders]) with ⟨jl, hjl, hgl⟩
    rcases r.covers .simvastatin (by simp [exampleOrders]) with ⟨js, hjs, hgs⟩
    have hjl_eq : jl = 5 := by fin_cases jl <;> simp [examplePacking] at hgl ⊢
    have hjs_eq : js = 6 := by fin_cases js <;> simp [examplePacking] at hgs ⊢
    subst hjl_eq; subst hjs_eq
    have htwo := route_length_ge_via_two examplePlacement r hjl hjs
    generalize r.startIface = s at htwo
    generalize r.endIface = e at htwo
    fin_cases s <;> fin_cases e <;>
      (simp only [example_disp_at, example_iface_at, exampleSlotCoord, manhattanDist_def,
        Nat.dist] at htwo; omega)

/-- The mean placement objective of the worked $4 \times 4 \sim 2$ instance is
`placement(φ) = (3 + 6 + 3) / 3 = 4`. -/
theorem example_placementObj_eq_four :
    placementObj examplePacking examplePlacement exampleOrders = 4 := by
  rw [placementObj_def, placementTotalCost_def, Fin.sum_univ_three,
    example_shppnCost_order1, example_shppnCost_order2, example_shppnCost_order3]
  norm_num

end Papers.arxiv_2604_21029
