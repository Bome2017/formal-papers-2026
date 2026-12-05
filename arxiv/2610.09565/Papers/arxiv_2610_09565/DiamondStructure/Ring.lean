module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.DiamondStructure
public import Papers.arxiv_2610_09565.DiamondStructure.Local

/-!
# Ring-of-Diamonds Case of the Extended Oum Decomposition

This module packages block-extraction helpers for triangle and diamond connected components of
`triGraph G` and proves Case 2 of the extended Oum decomposition (`isRingOfDiamonds_of_all_diamond_`
`blocks`): if every `triGraph G` component in a finite connected claw-free `3`-regular graph
`G ≇ K₄` is a diamond, then `G` is a ring of diamonds (`IsRingOfDiamonds G`).

## Main declarations

- `Papers.arxiv_2610_09565.isRingOfDiamonds_of_all_diamond_blocks`: ring-of-diamonds case of
  `prop:oum-extended`.

## Source correspondence

Corresponds to the all-degree-2 block case inside
`sections/cubic.tex` (lines 158--167).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph

section BlockExtraction

lemma block_ncard_eq_three {V : Type*} {G : SimpleGraph V}
    {C : (triGraph G).ConnectedComponent} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hsupp : C.supp = {a, b, c}) :
    C.supp.ncard = 3 := by
  rw [hsupp, Set.ncard_insert_of_notMem, Set.ncard_pair hbc]
  simp [hab, hac]

lemma block_ncard_eq_four {V : Type*} {G : SimpleGraph V}
    {C : (triGraph G).ConnectedComponent} {d₀ d₁ d₂ d₃ : V}
    (hnod : [d₀, d₁, d₂, d₃].Nodup) (hsupp : C.supp = {d₀, d₁, d₂, d₃}) :
    C.supp.ncard = 4 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnod
  rw [hsupp, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair hnod.2.2.1]
  · simp [hnod.2.1]
  · simp [hnod.1]

/-- Extracted diamond-block witnesses for a `triGraph G` component whose cardinality is not `3`. -/
structure DiaBlock {V : Type*} (G : SimpleGraph V) (C : (triGraph G).ConnectedComponent) where
  /-- First degree-2 endpoint of the diamond. -/
  d0 : V
  /-- First degree-3 middle vertex of the diamond. -/
  d1 : V
  /-- Second degree-3 middle vertex of the diamond. -/
  d2 : V
  /-- Second degree-2 endpoint of the diamond. -/
  d3 : V
  /-- External neighbor of `d0`. -/
  u0 : V
  /-- External neighbor of `d3`. -/
  u3 : V
  nodup : [d0, d1, d2, d3].Nodup
  supp_eq : C.supp = {d0, d1, d2, d3}
  a01 : G.Adj d0 d1
  a02 : G.Adj d0 d2
  a12 : G.Adj d1 d2
  a13 : G.Adj d1 d3
  a23 : G.Adj d2 d3
  na03 : ¬ G.Adj d0 d3
  hNd1 : G.neighborSet d1 = {d0, d2, d3}
  hNd2 : G.neighborSet d2 = {d0, d1, d3}
  hu0_not : u0 ∉ C.supp
  hu0_nbr : G.neighborSet d0 = {d1, d2, u0}
  hu3_not : u3 ∉ C.supp
  hu3_nbr : G.neighborSet d3 = {d1, d2, u3}

/-- Extracts a `DiaBlock` witness from a `triGraph G` component of size not equal to `3`. -/
noncomputable def extractDiaBlock {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hnotK4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (C : (triGraph G).ConnectedComponent) (hnotTri : C.supp.ncard ≠ 3) :
    DiaBlock G C := by
  classical
  have hex : Nonempty (DiaBlock G C) := by
    rcases triGraph_component_classification hconn hcf hreg hnotK4 C with
      ⟨a, b, c, hab, hac, hbc, hsupp, _⟩ |
      ⟨d₀, d₁, d₂, d₃, hnod, hsupp, a01, a02, a12, a13, a23, na03, hNd1, hNd2,
        ⟨u₀, hu01, hu02, _⟩, ⟨u₃, hu31, hu32, _⟩, _⟩
    · exact absurd (block_ncard_eq_three hab hac hbc hsupp) hnotTri
    · exact ⟨⟨d₀, d₁, d₂, d₃, u₀, u₃, hnod, hsupp, a01, a02, a12, a13, a23, na03,
        hNd1, hNd2, hu01, hu02, hu31, hu32⟩⟩
  exact Classical.choice hex

/-- Extracted triangle-block witnesses for a `triGraph G` component of cardinality `3`. -/
structure TriBlock {V : Type*} (G : SimpleGraph V) (C : (triGraph G).ConnectedComponent) where
  /-- First vertex of the triangle. -/
  v0 : V
  /-- Second vertex of the triangle. -/
  v1 : V
  /-- Third vertex of the triangle. -/
  v2 : V
  /-- External neighbor of `v0`. -/
  w0 : V
  /-- External neighbor of `v1`. -/
  w1 : V
  /-- External neighbor of `v2`. -/
  w2 : V
  h01 : v0 ≠ v1
  h02 : v0 ≠ v2
  h12 : v1 ≠ v2
  supp_eq : C.supp = {v0, v1, v2}
  a01 : G.Adj v0 v1
  a02 : G.Adj v0 v2
  a12 : G.Adj v1 v2
  hw0_not : w0 ∉ C.supp
  hw0_nbr : G.neighborSet v0 = {v1, v2, w0}
  hw1_not : w1 ∉ C.supp
  hw1_nbr : G.neighborSet v1 = {v0, v2, w1}
  hw2_not : w2 ∉ C.supp
  hw2_nbr : G.neighborSet v2 = {v0, v1, w2}

/-- Extracts a `TriBlock` witness from a `triGraph G` component of size `3`. -/
noncomputable def extractTriBlock {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hnotK4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (C : (triGraph G).ConnectedComponent) (hTri : C.supp.ncard = 3) :
    TriBlock G C := by
  classical
  have hex : Nonempty (TriBlock G C) := by
    rcases triGraph_component_classification hconn hcf hreg hnotK4 C with
      ⟨a, b, c, hab, hac, hbc, hsupp, habG, hacG, hbcG, ⟨wa, hwa1, hwa2, _⟩,
        ⟨wb, hwb1, hwb2, _⟩, ⟨wc, hwc1, hwc2, _⟩⟩ |
      ⟨d₀, d₁, d₂, d₃, hnod, hsupp, _⟩
    · exact ⟨⟨a, b, c, wa, wb, wc, hab, hac, hbc, hsupp, habG, hacG, hbcG,
        hwa1, hwa2, hwb1, hwb2, hwc1, hwc2⟩⟩
    · have hc4 := block_ncard_eq_four hnod hsupp
      omega
  exact Classical.choice hex

/-- Orientation permutation on `Fin 4` swapping endpoints `0` and `3` of `diamondGraph` when `b`
is `true`. -/
def diaBoolVert : Bool → Fin 4 → Fin 4
  | false => id
  | true => ![3, 1, 2, 0]

/-- Definitional expansion of `diaBoolVert`. -/
theorem diaBoolVert_def (b : Bool) (u : Fin 4) :
    diaBoolVert b u = match b with | false => u | true => ![3, 1, 2, 0] u := by
  cases b <;> rfl

/-- When `b = false`, `diaBoolVert false` is the identity on `Fin 4`. -/
@[simp, grind =]
lemma diaBoolVert_false (u : Fin 4) : diaBoolVert false u = u := rfl

/-- Values of `diaBoolVert true` on `Fin 4`. -/
@[simp, grind =]
lemma diaBoolVert_true_zero : diaBoolVert true 0 = 3 := rfl
@[simp, grind =]
lemma diaBoolVert_true_one : diaBoolVert true 1 = 1 := rfl
@[simp, grind =]
lemma diaBoolVert_true_two : diaBoolVert true 2 = 2 := rfl
@[simp, grind =]
lemma diaBoolVert_true_three : diaBoolVert true 3 = 0 := rfl

lemma diaBoolVert_mid (b : Bool) {u : Fin 4} (hu0 : u ≠ 0) (hu3 : u ≠ 3) :
    diaBoolVert b u = 1 ∨ diaBoolVert b u = 2 := by
  cases b <;> fin_cases u <;> first | exact absurd rfl hu0 | exact absurd rfl hu3 | simp

lemma diaBoolVert_inj (b : Bool) : Function.Injective (diaBoolVert b) := by
  cases b <;> intro x y h <;> fin_cases x <;> fin_cases y <;> simp_all [diaBoolVert]

private lemma fin4_cases_adj {V : Type*} {G : SimpleGraph V} {d₀ d₁ d₂ d₃ : V}
    (a01 : G.Adj d₀ d₁) (a02 : G.Adj d₀ d₂) (a12 : G.Adj d₁ d₂)
    (a13 : G.Adj d₁ d₃) (a23 : G.Adj d₂ d₃) (na03 : ¬ G.Adj d₀ d₃) (u v : Fin 4) :
    diamondGraph.Adj u v ↔
      G.Adj
        (match u with | 0 => d₀ | 1 => d₁ | 2 => d₂ | 3 => d₃)
        (match v with | 0 => d₀ | 1 => d₁ | 2 => d₂ | 3 => d₃) := by
  fin_cases u <;> fin_cases v
  · exact ⟨fun h ↦ absurd h (diamondGraph.loopless.irrefl _),
      fun h ↦ absurd h (G.loopless.irrefl _)⟩
  · exact ⟨fun _ ↦ a01, fun _ ↦ by decide⟩
  · exact ⟨fun _ ↦ a02, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h na03⟩
  · exact ⟨fun _ ↦ a01.symm, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (diamondGraph.loopless.irrefl _),
      fun h ↦ absurd h (G.loopless.irrefl _)⟩
  · exact ⟨fun _ ↦ a12, fun _ ↦ by decide⟩
  · exact ⟨fun _ ↦ a13, fun _ ↦ by decide⟩
  · exact ⟨fun _ ↦ a02.symm, fun _ ↦ by decide⟩
  · exact ⟨fun _ ↦ a12.symm, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (diamondGraph.loopless.irrefl _),
      fun h ↦ absurd h (G.loopless.irrefl _)⟩
  · exact ⟨fun _ ↦ a23, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h.symm na03⟩
  · exact ⟨fun _ ↦ a13.symm, fun _ ↦ by decide⟩
  · exact ⟨fun _ ↦ a23.symm, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (diamondGraph.loopless.irrefl _),
      fun h ↦ absurd h (G.loopless.irrefl _)⟩

lemma diamond_adj_bool_iff {V : Type*} {G : SimpleGraph V}
    {d₀ d₁ d₂ d₃ : V} (a01 : G.Adj d₀ d₁) (a02 : G.Adj d₀ d₂) (a12 : G.Adj d₁ d₂)
    (a13 : G.Adj d₁ d₃) (a23 : G.Adj d₂ d₃) (na03 : ¬ G.Adj d₀ d₃) (b : Bool) (u v : Fin 4) :
    diamondGraph.Adj u v ↔
      G.Adj
        (match diaBoolVert b u with | 0 => d₀ | 1 => d₁ | 2 => d₂ | 3 => d₃)
        (match diaBoolVert b v with | 0 => d₀ | 1 => d₁ | 2 => d₂ | 3 => d₃) := by
  cases b
  · exact fin4_cases_adj a01 a02 a12 a13 a23 na03 u v
  · have hswap :
        diamondGraph.Adj u v ↔ diamondGraph.Adj (diaBoolVert true u) (diaBoolVert true v) := by
      fin_cases u <;> fin_cases v <;> decide
    rw [hswap]
    exact fin4_cases_adj a01 a02 a12 a13 a23 na03 (diaBoolVert true u) (diaBoolVert true v)

end BlockExtraction

section RingCase

private lemma mod_succ_eq_iff_ring {m : ℕ} (hm : 2 ≤ m) {a b : Fin m} :
    b.1 = (a.1 + 1) % m ↔ a.1 = (b.1 + m - 1) % m := by
  have ha := a.isLt; have hb := b.isLt
  by_cases ha1 : a.1 + 1 = m
  · have hmod1 : (a.1 + 1) % m = 0 := by rw [ha1, Nat.mod_self]
    rw [hmod1]
    constructor
    · intro hb0; rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · intro ha'
      by_cases hb0 : b.1 = 0
      · exact hb0
      · have hmod2 : (b.1 + m - 1) % m = b.1 - 1 := by
          rw [show b.1 + m - 1 = (b.1 - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
  · have hmod1 : (a.1 + 1) % m = a.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    constructor
    · intro hb'
      rw [hb', show a.1 + 1 + m - 1 = a.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    · intro ha'
      by_cases hb0 : b.1 = 0
      · rw [hb0, zero_add, Nat.mod_eq_of_lt (by omega)] at ha'; omega
      · rw [show b.1 + m - 1 = (b.1 - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at ha'; omega

/-- Case 2 of the extended Oum decomposition: if every `triGraph G` block is a diamond, then `G`
is a ring of diamonds. -/
theorem isRingOfDiamonds_of_all_diamond_blocks {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hnotK4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hnoTri : ∀ C : (triGraph G).ConnectedComponent, C.supp.ncard ≠ 3) :
    IsRingOfDiamonds G := by
  classical
  let Comp := (triGraph G).ConnectedComponent
  have : Finite Comp := inferInstance
  let data (C : Comp) : DiaBlock G C := extractDiaBlock hconn hcf hreg hnotK4 C (hnoTri C)
  let diaVert : Comp → Fin 4 → V := fun D j ↦
    match j with | 0 => (data D).d0 | 1 => (data D).d1 | 2 => (data D).d2 | 3 => (data D).d3
  have hdia_mem : ∀ D j, diaVert D j ∈ D.supp := fun D j ↦ by
    have hs := (data D).supp_eq
    fin_cases j <;> simp [diaVert, hs]
  have hdia_inj : ∀ D, Function.Injective (diaVert D) := fun D i j hij ↦ by
    have hnod := (data D).nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnod
    fin_cases i <;> fin_cases j <;> simp_all [diaVert]
  let diaEndIdx : Bool → Fin 4 := fun b ↦ if b then 3 else 0
  let extDia : Comp → Bool → V := fun D b ↦ if b then (data D).u3 else (data D).u0
  have hext_not : ∀ D b, extDia D b ∉ D.supp := fun D b ↦ by
    cases b
    · exact (data D).hu0_not
    · exact (data D).hu3_not
  have hext_adj : ∀ D b, G.Adj (diaVert D (diaEndIdx b)) (extDia D b) := fun D b ↦ by
    cases b
    · have hmem : (data D).u0 ∈ G.neighborSet (data D).d0 := by rw [(data D).hu0_nbr]; simp
      exact hmem
    · have hmem : (data D).u3 ∈ G.neighborSet (data D).d3 := by rw [(data D).hu3_nbr]; simp
      exact hmem
  have hext_uniq : ∀ D b w, G.Adj (diaVert D (diaEndIdx b)) w → w ∉ D.supp → w = extDia D b := by
    intro D b w hadj hw_not
    have hsupp := (data D).supp_eq
    cases b
    · have hm : w ∈ G.neighborSet (data D).d0 := hadj
      rw [(data D).hu0_nbr] at hm
      rcases hm with rfl | rfl | rfl
      · exact absurd (by rw [hsupp]; simp) hw_not
      · exact absurd (by rw [hsupp]; simp) hw_not
      · rfl
    · have hm : w ∈ G.neighborSet (data D).d3 := hadj
      rw [(data D).hu3_nbr] at hm
      rcases hm with rfl | rfl | rfl
      · exact absurd (by rw [hsupp]; simp) hw_not
      · exact absurd (by rw [hsupp]; simp) hw_not
      · rfl
  have hmid_no_ext : ∀ D j w, j = 1 ∨ j = 2 → G.Adj (diaVert D j) w → w ∈ D.supp := by
    intro D j w hj hadj
    have hsupp := (data D).supp_eq
    rcases hj with rfl | rfl
    · have hm : w ∈ G.neighborSet (data D).d1 := hadj
      rw [(data D).hNd1] at hm
      rcases hm with rfl | rfl | rfl <;> rw [hsupp] <;> simp
    · have hm : w ∈ G.neighborSet (data D).d2 := hadj
      rw [(data D).hNd2] at hm
      rcases hm with rfl | rfl | rfl <;> rw [hsupp] <;> simp
  let Boundary := Comp × Bool
  let toV : Boundary → V := fun d ↦ diaVert d.1 (diaEndIdx d.2)
  have htoV_inj : Function.Injective toV := fun x y hxy ↦ by
    have hC : x.1 = y.1 := by
      have hx := (ConnectedComponent.mem_supp_iff _ _).mp (hdia_mem x.1 (diaEndIdx x.2))
      have hy := (ConnectedComponent.mem_supp_iff _ _).mp (hdia_mem y.1 (diaEndIdx y.2))
      change (triGraph G).connectedComponentMk (toV x) = x.1 at hx
      change (triGraph G).connectedComponentMk (toV y) = y.1 at hy
      rw [← hx, ← hy, hxy]
    rcases x with ⟨Dx, bx⟩; rcases y with ⟨Dy, by_⟩
    dsimp only at hC; subst hC
    have hinj := hdia_inj Dx hxy
    cases bx <;> cases by_ <;> simp_all [diaEndIdx]
  have hex_mate : ∀ x : Boundary,
      ∃! y : Boundary, toV y = extDia x.1 x.2 ∧ extDia y.1 y.2 = toV x := by
    intro x
    let Cy := (triGraph G).connectedComponentMk (extDia x.1 x.2)
    have hCy_mem : extDia x.1 x.2 ∈ Cy.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    have hCy_ne : Cy ≠ x.1 := fun h ↦ hext_not x.1 x.2 (h ▸ hCy_mem)
    have hmem' : extDia x.1 x.2 ∈ ({(data Cy).d0, (data Cy).d1,
        (data Cy).d2, (data Cy).d3} : Set V) := (data Cy).supp_eq ▸ hCy_mem
    have htoV_not : toV x ∉ Cy.supp := fun h ↦ by
      have h1 := (ConnectedComponent.mem_supp_iff _ _).mp h
      have h2 := (ConnectedComponent.mem_supp_iff _ _).mp (hdia_mem x.1 (diaEndIdx x.2))
      exact hCy_ne (h1.symm.trans h2)
    have hadj := hext_adj x.1 x.2
    have hex_y : ∃ y : Boundary, toV y = extDia x.1 x.2 ∧ extDia y.1 y.2 = toV x := by
      rcases hmem' with h | h | h | h
      · refine ⟨(Cy, false), h.symm, ?_⟩
        exact (hext_uniq Cy false (toV x)
          (by change G.Adj (data Cy).d0 (toV x); rw [← h]; exact hadj.symm) htoV_not).symm
      · exact absurd (hmid_no_ext Cy 1 (toV x) (Or.inl rfl)
          (by change G.Adj (data Cy).d1 (toV x); rw [← h]; exact hadj.symm)) htoV_not
      · exact absurd (hmid_no_ext Cy 2 (toV x) (Or.inr rfl)
          (by change G.Adj (data Cy).d2 (toV x); rw [← h]; exact hadj.symm)) htoV_not
      · refine ⟨(Cy, true), h.symm, ?_⟩
        exact (hext_uniq Cy true (toV x)
          (by change G.Adj (data Cy).d3 (toV x); rw [← h]; exact hadj.symm) htoV_not).symm
    obtain ⟨y, hy1, hy2⟩ := hex_y
    exact ⟨y, ⟨hy1, hy2⟩, fun y' ⟨hy1', _⟩ ↦ htoV_inj (hy1'.trans hy1.symm)⟩
  let mate : Boundary → Boundary := fun x ↦ (hex_mate x).choose
  have hmate_toV : ∀ x, toV (mate x) = extDia x.1 x.2 := fun x ↦ (hex_mate x).choose_spec.1.1
  have hmate_ext : ∀ x, extDia (mate x).1 (mate x).2 = toV x :=
    fun x ↦ (hex_mate x).choose_spec.1.2
  have hmate_invol : ∀ x, mate (mate x) = x := fun x ↦
    ((hex_mate (mate x)).choose_spec.2 x ⟨(hmate_ext x).symm, (hmate_toV x).symm⟩).symm
  have hmate_ne_comp : ∀ x : Boundary, (mate x).1 ≠ x.1 := fun x h ↦ by
    have hmem := hdia_mem (mate x).1 (diaEndIdx (mate x).2)
    change toV (mate x) ∈ (mate x).1.supp at hmem
    rw [hmate_toV, h] at hmem
    exact hext_not x.1 x.2 hmem
  let flipEnd : Boundary → Boundary := fun d ↦ (d.1, !d.2)
  let step : Boundary → Boundary := fun x ↦ mate (flipEnd x)
  have hflip_invol : ∀ x, flipEnd (flipEnd x) = x := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  have hstep_inj : Function.Injective step := fun x y h ↦ by
    have h1 : flipEnd x = flipEnd y := by simpa [step, hmate_invol] using congrArg mate h
    simpa [hflip_invol] using congrArg flipEnd h1
  have : Nonempty V := hconn.nonempty
  let x₀ : Boundary := ((triGraph G).connectedComponentMk (Classical.arbitrary V), false)
  have hex_m : ∃ m : ℕ, 0 < m ∧ step^[m] x₀ = x₀ := by
    have hfin : ¬ Function.Injective (fun m : ℕ ↦ step^[m] x₀) := not_injective_infinite_finite _
    rw [Function.Injective] at hfin; push Not at hfin
    obtain ⟨i, j, hij, hne⟩ := hfin
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨j - i, by omega, ?_⟩
      rw [show j = i + (j - i) by omega, Function.iterate_add_apply] at hij
      exact (Function.Injective.iterate hstep_inj i) hij.symm
    · refine ⟨i - j, by omega, ?_⟩
      rw [show i = j + (i - j) by omega, Function.iterate_add_apply] at hij
      exact (Function.Injective.iterate hstep_inj j) hij
  let m : ℕ := Nat.find hex_m
  have hm_pos : 0 < m := (Nat.find_spec hex_m).1
  have hm_eq : step^[m] x₀ = x₀ := (Nat.find_spec hex_m).2
  have hm_min : ∀ k, 0 < k → k < m → step^[k] x₀ ≠ x₀ := fun k hk hlt heq ↦
    Nat.find_min hex_m hlt ⟨hk, heq⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have h1 := hm_eq
    rw [hm1, Function.iterate_one] at h1
    have hne := hmate_ne_comp (flipEnd x₀)
    change (step x₀).1 ≠ (flipEnd x₀).1 at hne
    rw [h1] at hne
    exact hne rfl
  have hcomp_inj : ∀ i j : Fin m, (step^[i.1] x₀).1 = (step^[j.1] x₀).1 → i = j := by
    intro i j hij
    wlog hle : i.1 ≤ j.1 generalizing i j
    · exact (this j i hij.symm (le_of_not_ge hle)).symm
    by_cases heq : i.1 = j.1
    · exact Fin.ext heq
    · exfalso
      let k := j.1 - i.1
      let y := step^[i.1] x₀
      have hk_pos : 0 < k := by omega
      have hk_lt : k < m := by omega
      have hy_comp : (step^[k] y).1 = y.1 := by
        dsimp only [k, y]
        rw [← Function.iterate_add_apply, show j.1 - i.1 + i.1 = j.1 by omega]
        exact hij.symm
      by_cases hsame : step^[k] y = y
      · dsimp only [y] at hsame
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply] at hsame
        exact hm_min k hk_pos hk_lt ((Function.Injective.iterate hstep_inj i.1) hsame)
      · have hflip_y : step^[k] y = flipEnd y := by
          rcases hs : step^[k] y with ⟨D1, b1⟩
          rcases hy' : y with ⟨D2, b2⟩
          rw [hs, hy'] at hy_comp hsame
          dsimp only at hy_comp; subst hy_comp
          cases b1 <;> cases b2 <;> simp_all [flipEnd]
        have hconj : ∀ t, t ≤ k → step^[k - t] y = flipEnd (step^[t] y) := by
          intro t ht
          induction t with
          | zero => simpa using hflip_y
          | succ t ih =>
            have h1 : step^[k - t] y = step (step^[k - (t + 1)] y) := by
              have hsub : (k - (t + 1)).succ = k - t := by omega
              rw [← hsub, Function.iterate_succ_apply']
            have ih' := ih (by omega)
            rw [h1] at ih'
            have h2 := congrArg mate ih'
            have h3 : flipEnd (step^[k - (t + 1)] y) = mate (flipEnd (step^[t] y)) := by
              simpa [step, hmate_invol] using h2
            simpa [hflip_invol, step, Function.iterate_succ_apply'] using congrArg flipEnd h3
        by_cases hodd : k % 2 = 1
        · let s := k / 2
          have hs := hconj s (by omega)
          rw [show k - s = s + 1 by omega, Function.iterate_succ_apply'] at hs
          exact hmate_ne_comp (flipEnd (step^[s] y)) (congrArg Prod.fst hs)
        · let s := k / 2
          have hs := hconj s (by omega)
          rw [show k - s = s by omega] at hs
          exact (Bool.eq_not_self (step^[s] y).2).mp (congrArg Prod.snd hs)
  have hsucc_mod : ∀ u : Fin m, step^[(u.1 + 1) % m] x₀ = step (step^[u.1] x₀) := fun u ↦ by
    by_cases hum : u.1 + 1 = m
    · rw [hum, Nat.mod_self, Function.iterate_zero_apply]
      have heq1 : step^[u.1 + 1] x₀ = x₀ := by rw [hum, hm_eq]
      rw [Function.iterate_succ_apply'] at heq1
      exact heq1.symm
    · rw [Nat.mod_eq_of_lt (by have := u.isLt; omega), Function.iterate_succ_apply']
  have hcomp_surj : ∀ D : Comp, ∃ i : Fin m, (step^[i.1] x₀).1 = D := by
    let S_V : Set V := { v | ∃ i : Fin m, v ∈ (step^[i.1] x₀).1.supp }
    have hSV_ne : S_V.Nonempty := ⟨diaVert x₀.1 0, ⟨0, hm_pos⟩, hdia_mem x₀.1 0⟩
    have hSV_closed : ∀ u ∈ S_V, ∀ w, G.Adj u w → w ∈ S_V := by
      intro u ⟨i, hu⟩ w huw
      let Di := (step^[i.1] x₀).1
      by_cases hwD : w ∈ Di.supp
      · exact ⟨i, hwD⟩
      · have hv_mem : u ∈ ({(data Di).d0, (data Di).d1, (data Di).d2, (data Di).d3} : Set V) :=
          (data Di).supp_eq ▸ hu
        have hex_b : ∃ b : Bool, u = diaVert Di (diaEndIdx b) := by
          rcases hv_mem with rfl | rfl | rfl | rfl
          · exact ⟨false, rfl⟩
          · exact absurd (hmid_no_ext Di 1 w (Or.inl rfl) huw) hwD
          · exact absurd (hmid_no_ext Di 2 w (Or.inr rfl) huw) hwD
          · exact ⟨true, rfl⟩
        obtain ⟨b, rfl⟩ := hex_b
        have hw_ext : w = extDia Di b := hext_uniq Di b w huw hwD
        by_cases hb : b = (step^[i.1] x₀).2
        · let iprev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm_pos⟩
          have hmod : (iprev.1 + 1) % m = i.1 := ((mod_succ_eq_iff_ring hm_ge2).mpr rfl).symm
          have hstep_prev : step (step^[iprev.1] x₀) = step^[i.1] x₀ := by
            have := hsucc_mod iprev; rw [hmod] at this; exact this.symm
          have hmate_eq : mate (step^[i.1] x₀) = flipEnd (step^[iprev.1] x₀) := by
            rw [← hstep_prev]; simp [step, hmate_invol]
          refine ⟨iprev, ?_⟩
          have hmem := hdia_mem (mate (step^[i.1] x₀)).1 (diaEndIdx (mate (step^[i.1] x₀)).2)
          change toV (mate (step^[i.1] x₀)) ∈ (mate (step^[i.1] x₀)).1.supp at hmem
          rw [hmate_toV] at hmem
          have hsub : extDia (step^[i.1] x₀).1 (step^[i.1] x₀).2 = extDia Di b := by
            cases hb1 : (step^[i.1] x₀).2 <;> simp [Di, hb, hb1]
          rw [hsub, ← hw_ext, hmate_eq] at hmem
          exact hmem
        · have hb' : (!(step^[i.1] x₀).2) = b := by
            cases hb1 : b <;> cases hb2 : (step^[i.1] x₀).2
            · exact absurd (hb1.trans hb2.symm) hb
            · rfl
            · rfl
            · exact absurd (hb1.trans hb2.symm) hb
          let inext : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
          have hstep_next : step^[inext.1] x₀ = mate (Di, b) := by
            rw [hsucc_mod i]
            change mate (flipEnd (step^[i.1] x₀)) = mate (Di, b)
            congr 1; exact Prod.ext rfl hb'
          refine ⟨inext, ?_⟩
          have hmem := hdia_mem (mate (Di, b)).1 (diaEndIdx (mate (Di, b)).2)
          change toV (mate (Di, b)) ∈ (mate (Di, b)).1.supp at hmem
          rw [hmate_toV] at hmem
          change extDia Di b ∈ (mate (Di, b)).1.supp at hmem
          rw [← hw_ext, ← hstep_next] at hmem
          exact hmem
    intro D
    obtain ⟨u₀, hu₀⟩ := hSV_ne
    obtain ⟨p⟩ := hconn u₀ (diaVert D 0)
    have hall : ∀ {u z : V} (q : G.Walk u z), u ∈ S_V → z ∈ S_V := fun q hu ↦ by
      induction q with
      | nil => exact hu
      | cons hadj _ ih => exact ih (hSV_closed _ hu _ hadj)
    obtain ⟨i, hi⟩ := hall p hu₀
    have hC : (step^[i.1] x₀).1 = D := by
      have h1 := (ConnectedComponent.mem_supp_iff _ _).mp hi
      have h2 := (ConnectedComponent.mem_supp_iff _ _).mp (hdia_mem D 0)
      exact h1.symm.trans h2
    exact ⟨i, hC⟩
  let ψV : Fin m × Fin 4 → V := fun ⟨i, a⟩ ↦
    let st := step^[i.1] x₀
    diaVert st.1 (diaBoolVert st.2 a)
  have hψV_bij : Function.Bijective ψV := by
    refine ⟨fun ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h ↦ ?_, fun v ↦ ?_⟩
    · have hC : (step^[i₁.1] x₀).1 = (step^[i₂.1] x₀).1 := by
        have h1 := (ConnectedComponent.mem_supp_iff _ _).mp
          (hdia_mem (step^[i₁.1] x₀).1 (diaBoolVert (step^[i₁.1] x₀).2 a₁))
        have h2 := (ConnectedComponent.mem_supp_iff _ _).mp
          (hdia_mem (step^[i₂.1] x₀).1 (diaBoolVert (step^[i₂.1] x₀).2 a₂))
        change (triGraph G).connectedComponentMk (ψV (i₁, a₁)) = (step^[i₁.1] x₀).1 at h1
        change (triGraph G).connectedComponentMk (ψV (i₂, a₂)) = (step^[i₂.1] x₀).1 at h2
        rw [← h1, ← h2, h]
      have hi : i₁ = i₂ := hcomp_inj i₁ i₂ hC
      subst hi
      exact Prod.ext rfl (diaBoolVert_inj _ (hdia_inj _ h))
    · let D := (triGraph G).connectedComponentMk v
      have hvD : v ∈ D.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
      obtain ⟨i, hi⟩ := hcomp_surj D
      have hv' : v ∈ ({(data D).d0, (data D).d1, (data D).d2, (data D).d3} : Set V) :=
        (data D).supp_eq ▸ hvD
      have ha : ∃ a : Fin 4, diaVert D (diaBoolVert (step^[i.1] x₀).2 a) = v := by
        cases (step^[i.1] x₀).2
        · rcases hv' with hv0 | hv1 | hv2 | hv3
          exacts [⟨0, hv0.symm⟩, ⟨1, hv1.symm⟩, ⟨2, hv2.symm⟩, ⟨3, hv3.symm⟩]
        · rcases hv' with hv0 | hv1 | hv2 | hv3
          exacts [⟨3, hv0.symm⟩, ⟨1, hv1.symm⟩, ⟨2, hv2.symm⟩, ⟨0, hv3.symm⟩]
      obtain ⟨a, ha⟩ := ha
      refine ⟨⟨i, a⟩, ?_⟩
      dsimp only [ψV]; rw [hi]; exact ha
  have hψ_adj : ∀ u v : Fin m × Fin 4, (diamondRingGraph m).Adj u v ↔ G.Adj (ψV u) (ψV v) := by
    have hdia_adj_iff : ∀ D b u v, diamondGraph.Adj u v ↔
        G.Adj (diaVert D (diaBoolVert b u)) (diaVert D (diaBoolVert b v)) := fun D b u v ↦
      diamond_adj_bool_iff (data D).a01 (data D).a02 (data D).a12 (data D).a13
        (data D).a23 (data D).na03 b u v
    have hsucc_adj : ∀ i j : Fin m, j.1 = (i.1 + 1) % m → G.Adj (ψV (i, 3)) (ψV (j, 0)) := by
      intro i j hij
      have hstep_j : step^[j.1] x₀ = step (step^[i.1] x₀) := by
        rw [← hsucc_mod i]; exact congrArg (fun k ↦ step^[k] x₀) hij
      have h3 : diaBoolVert (step^[i.1] x₀).2 3 = diaEndIdx (!(step^[i.1] x₀).2) := by
        cases (step^[i.1] x₀).2 <;> rfl
      have h0 : diaBoolVert (step^[j.1] x₀).2 0 = diaEndIdx (step^[j.1] x₀).2 := by
        cases (step^[j.1] x₀).2 <;> rfl
      dsimp only [ψV]
      rw [h3, h0, hstep_j]
      change G.Adj (toV (flipEnd (step^[i.1] x₀))) (toV (mate (flipEnd (step^[i.1] x₀))))
      rw [hmate_toV]
      exact hext_adj _ _
    rintro ⟨i, a⟩ ⟨j, b⟩
    rw [diamondRingGraph_adj]
    constructor
    · rintro (⟨rfl, hab⟩ | ⟨_, ⟨hij, rfl, rfl⟩ | ⟨hij, rfl, rfl⟩⟩)
      · exact (hdia_adj_iff _ _ a b).mp hab
      · exact hsucc_adj i j hij
      · exact (hsucc_adj j i hij).symm
    · intro hadj
      by_cases hij : i = j
      · subst hij; exact Or.inl ⟨rfl, (hdia_adj_iff _ _ a b).mpr hadj⟩
      · have hneC : (step^[i.1] x₀).1 ≠ (step^[j.1] x₀).1 := fun h ↦ hij (hcomp_inj i j h)
        have hnot_j : ψV (j, b) ∉ (step^[i.1] x₀).1.supp := fun hmem ↦ by
          have h1 := (ConnectedComponent.mem_supp_iff _ _).mp hmem
          have h2 := (ConnectedComponent.mem_supp_iff _ _).mp
            (hdia_mem (step^[j.1] x₀).1 (diaBoolVert (step^[j.1] x₀).2 b))
          change (triGraph G).connectedComponentMk (ψV (j, b)) = (step^[j.1] x₀).1 at h2
          exact hneC (h1.symm.trans h2)
        have hnot_i : ψV (i, a) ∉ (step^[j.1] x₀).1.supp := fun hmem ↦ by
          have h1 := (ConnectedComponent.mem_supp_iff _ _).mp hmem
          have h2 := (ConnectedComponent.mem_supp_iff _ _).mp
            (hdia_mem (step^[i.1] x₀).1 (diaBoolVert (step^[i.1] x₀).2 a))
          change (triGraph G).connectedComponentMk (ψV (i, a)) = (step^[i.1] x₀).1 at h2
          exact hneC (h2.symm.trans h1)
        have ha_end : a = 0 ∨ a = 3 := by
          by_contra hmid
          have ha_ne0 : a ≠ 0 := fun h ↦ hmid (Or.inl h)
          have ha_ne3 : a ≠ 3 := fun h ↦ hmid (Or.inr h)
          have h12 : diaBoolVert (step^[i.1] x₀).2 a = 1 ∨
              diaBoolVert (step^[i.1] x₀).2 a = 2 := by
            cases hb1 : (step^[i.1] x₀).2 <;> fin_cases a <;>
              first | exact absurd rfl ha_ne0 | exact absurd rfl ha_ne3 | simp [diaBoolVert]
          exact hnot_j (hmid_no_ext (step^[i.1] x₀).1 _ _ h12 hadj)
        have hb_end : b = 0 ∨ b = 3 := by
          by_contra hmid
          have hb_ne0 : b ≠ 0 := fun h ↦ hmid (Or.inl h)
          have hb_ne3 : b ≠ 3 := fun h ↦ hmid (Or.inr h)
          have h12 : diaBoolVert (step^[j.1] x₀).2 b = 1 ∨
              diaBoolVert (step^[j.1] x₀).2 b = 2 := by
            cases hb2 : (step^[j.1] x₀).2 <;> fin_cases b <;>
              first | exact absurd rfl hb_ne0 | exact absurd rfl hb_ne3 | simp [diaBoolVert]
          exact hnot_i (hmid_no_ext (step^[j.1] x₀).1 _ _ h12 hadj.symm)
        let ba : Bool := if a = 0 then (step^[i.1] x₀).2 else !(step^[i.1] x₀).2
        let bb : Bool := if b = 0 then (step^[j.1] x₀).2 else !(step^[j.1] x₀).2
        have hva : diaBoolVert (step^[i.1] x₀).2 a = diaEndIdx ba := by
          rcases ha_end with rfl | rfl <;> cases hb1 : (step^[i.1] x₀).2 <;>
            simp [ba, hb1, diaBoolVert, diaEndIdx]
        have hvb : diaBoolVert (step^[j.1] x₀).2 b = diaEndIdx bb := by
          rcases hb_end with rfl | rfl <;> cases hb2 : (step^[j.1] x₀).2 <;>
            simp [bb, hb2, diaBoolVert, diaEndIdx]
        have hmate : mate ((step^[i.1] x₀).1, ba) = ((step^[j.1] x₀).1, bb) := by
          apply Eq.symm
          apply (hex_mate ((step^[i.1] x₀).1, ba)).choose_spec.2
          change G.Adj (diaVert (step^[i.1] x₀).1 (diaBoolVert (step^[i.1] x₀).2 a))
            (diaVert (step^[j.1] x₀).1 (diaBoolVert (step^[j.1] x₀).2 b)) at hadj
          change diaVert (step^[j.1] x₀).1 (diaBoolVert (step^[j.1] x₀).2 b) ∉
            (step^[i.1] x₀).1.supp at hnot_j
          change diaVert (step^[i.1] x₀).1 (diaBoolVert (step^[i.1] x₀).2 a) ∉
            (step^[j.1] x₀).1.supp at hnot_i
          rw [hva] at hadj hnot_i
          rw [hvb] at hadj hnot_j
          refine ⟨hext_uniq (step^[i.1] x₀).1 ba _ hadj hnot_j,
            (hext_uniq (step^[j.1] x₀).1 bb _ hadj.symm hnot_i).symm⟩
        rcases ha_end with rfl | rfl <;> rcases hb_end with rfl | rfl
        · exfalso
          have hba : ba = (step^[i.1] x₀).2 := by simp [ba]
          have hbb : bb = (step^[j.1] x₀).2 := by simp [bb]
          rw [hba, hbb] at hmate
          let iprev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm_pos⟩
          have hmod : (iprev.1 + 1) % m = i.1 := ((mod_succ_eq_iff_ring hm_ge2).mpr rfl).symm
          have hstep_prev : step (step^[iprev.1] x₀) = step^[i.1] x₀ := by
            have := hsucc_mod iprev; rw [hmod] at this; exact this.symm
          have hmate2 : mate (step^[i.1] x₀) = flipEnd (step^[iprev.1] x₀) := by
            rw [← hstep_prev]; simp [step, hmate_invol]
          rw [hmate2] at hmate
          have heq_ij : iprev = j :=
            hcomp_inj iprev j (by simpa [flipEnd] using congrArg Prod.fst hmate)
          rw [heq_ij] at hmate
          exact (Bool.eq_not_self (step^[j.1] x₀).2).mp (congrArg Prod.snd hmate).symm
        · have hba : ba = (step^[i.1] x₀).2 := by simp [ba]
          have hbb : bb = !(step^[j.1] x₀).2 := by simp [bb]
          rw [hba, hbb] at hmate
          let jnext : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
          have hmate3 : mate ((step^[j.1] x₀).1, !(step^[j.1] x₀).2) = step^[jnext.1] x₀ :=
            (hsucc_mod j).symm
          have heq_j : step^[i.1] x₀ = step^[jnext.1] x₀ := by
            have := congrArg mate hmate
            simpa [hmate_invol, hmate3] using this
          exact Or.inr ⟨hm_ge2, Or.inr ⟨congrArg Fin.val (hcomp_inj i jnext
            (congrArg Prod.fst heq_j)), rfl, rfl⟩⟩
        · have hba : ba = !(step^[i.1] x₀).2 := by simp [ba]
          have hbb : bb = (step^[j.1] x₀).2 := by simp [bb]
          rw [hba, hbb] at hmate
          let inext : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
          have heq_i : step^[inext.1] x₀ = step^[j.1] x₀ := by rw [hsucc_mod i]; exact hmate
          exact Or.inr ⟨hm_ge2, Or.inl ⟨(congrArg Fin.val (hcomp_inj inext j
            (congrArg Prod.fst heq_i))).symm, rfl, rfl⟩⟩
        · exfalso
          have hba : ba = !(step^[i.1] x₀).2 := by simp [ba]
          have hbb : bb = !(step^[j.1] x₀).2 := by simp [bb]
          rw [hba, hbb] at hmate
          let inext : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
          have heq_i : step^[inext.1] x₀ = flipEnd (step^[j.1] x₀) := by
            rw [hsucc_mod i]; exact hmate
          have hC : inext = j :=
            hcomp_inj inext j (by simpa [flipEnd] using congrArg Prod.fst heq_i)
          rw [hC] at heq_i
          exact (Bool.eq_not_self (step^[j.1] x₀).2).mp (congrArg Prod.snd heq_i)
  exact ⟨m, hm_ge2, ⟨(RelIso.symm ⟨Equiv.ofBijective ψV hψV_bij, fun {u v} ↦ (hψ_adj u v).symm⟩)⟩⟩

end RingCase

end Papers.arxiv_2610_09565
