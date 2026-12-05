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

public import Papers.arxiv_2610_09565.DiamondStructure.PortContraction

/-!
# Boundary Walk Construction for Claw-Free Cubic Expansions

This module constructs `Internal.mkPortContractData`, deriving the fixed-point-free boundary
involution `mate`, finiteness-enforced return lengths `retLen`, chain reversal identities, and the
fixed-point-free port involution `portEnd` on `TriComp G × Fin 3`.

## Main declarations

- `Papers.arxiv_2610_09565.Internal.mkPortContractData`: builds `PortContractData G` from a
  finite connected claw-free `3`-regular graph `G ≇ K₄` having at least one triangle component.

## Source correspondence

Corresponds to the diamond-string suppression and port-pairing step in
`sections/cubic.tex` (lines 168--183).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph
open scoped Graph

namespace Internal

/-- Builds `PortContractData G` from a finite connected claw-free `3`-regular graph `G ≇ K₄`
having at least one triangle component. -/
noncomputable def mkPortContractData {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hK4 : ¬ Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))))
    (hHasTri : ∃ C : (triGraph G).ConnectedComponent, C.supp.ncard = 3) :
    PortContractData G := by
  classical
  let Comp := (triGraph G).ConnectedComponent
  have : Finite Comp := inferInstance
  let triData (C : Comp) (hC : C.supp.ncard = 3) : TriBlock G C :=
    extractTriBlock hconn hcf hreg hK4 C hC
  let diaData (C : Comp) (hC : C.supp.ncard ≠ 3) : DiaBlock G C :=
    extractDiaBlock hconn hcf hreg hK4 C hC
  have : Finite (TriComp G) := inferInstance
  have : Fintype (TriComp G) := Fintype.ofFinite (TriComp G)
  let N := Fintype.card (TriComp G)
  let eTri : Fin N ≃ TriComp G := (Fintype.equivFin (TriComp G)).symm
  let triVert := triVertOf triData
  let diaVert := diaVertOf diaData
  let extTri := extTriOf triData
  let extDia := extDiaOf diaData
  let toV := toVOf triData diaData
  let extV := extVOf triData diaData
  have htri_mem : ∀ (C : TriComp G) (i : Fin 3), triVert C i ∈ C.1.supp := fun C i ↦ by
    have hs := (triData C.1 C.2).supp_eq
    fin_cases i <;> simp [triVert, hs]
  have hdia_mem : ∀ (D : DiaComp G) (j : Fin 4), diaVert D j ∈ D.1.supp := fun D j ↦ by
    have hs := (diaData D.1 D.2).supp_eq
    fin_cases j <;> simp [diaVert, hs]
  have htri_inj : ∀ C : TriComp G, Function.Injective (triVert C) := fun C i j hij ↦ by
    have h01 := (triData C.1 C.2).h01
    have h02 := (triData C.1 C.2).h02
    have h12 := (triData C.1 C.2).h12
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd hij h01, absurd hij h02, absurd hij.symm h01, rfl,
      absurd hij h12, absurd hij.symm h02, absurd hij.symm h12, rfl]
  have hdia_inj : ∀ D : DiaComp G, Function.Injective (diaVert D) := fun D i j hij ↦ by
    have hnod := (diaData D.1 D.2).nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnod
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd hij hnod.1.1, absurd hij hnod.1.2.1, absurd hij hnod.1.2.2,
      absurd hij.symm hnod.1.1, rfl, absurd hij hnod.2.1.1, absurd hij hnod.2.1.2,
      absurd hij.symm hnod.1.2.1, absurd hij.symm hnod.2.1.1, rfl, absurd hij hnod.2.2.1,
      absurd hij.symm hnod.1.2.2, absurd hij.symm hnod.2.1.2, absurd hij.symm hnod.2.2.1, rfl]
  have hextTri_not : ∀ (C : TriComp G) (i : Fin 3), extTri C i ∉ C.1.supp := fun C i ↦ by
    fin_cases i
    exacts [(triData C.1 C.2).hw0_not, (triData C.1 C.2).hw1_not, (triData C.1 C.2).hw2_not]
  have hextTri_adj : ∀ (C : TriComp G) (i : Fin 3), G.Adj (triVert C i) (extTri C i) := by
    intro C i; fin_cases i
    · have hw : (triData C.1 C.2).w0 ∈ G.neighborSet (triData C.1 C.2).v0 := by
        rw [(triData C.1 C.2).hw0_nbr]; simp
      exact hw
    · have hw : (triData C.1 C.2).w1 ∈ G.neighborSet (triData C.1 C.2).v1 := by
        rw [(triData C.1 C.2).hw1_nbr]; simp
      exact hw
    · have hw : (triData C.1 C.2).w2 ∈ G.neighborSet (triData C.1 C.2).v2 := by
        rw [(triData C.1 C.2).hw2_nbr]; simp
      exact hw
  have hextTri_uniq : ∀ (C : TriComp G) (i : Fin 3) w,
      G.Adj (triVert C i) w → w ∉ C.1.supp → w = extTri C i := by
    intro C i w hadj hw_not
    have hsupp := (triData C.1 C.2).supp_eq
    fin_cases i
    · have hm : w ∈ G.neighborSet (triData C.1 C.2).v0 := hadj
      rw [(triData C.1 C.2).hw0_nbr] at hm
      rcases hm with rfl | rfl | rfl
      exacts [absurd (by rw [hsupp]; simp) hw_not, absurd (by rw [hsupp]; simp) hw_not, rfl]
    · have hm : w ∈ G.neighborSet (triData C.1 C.2).v1 := hadj
      rw [(triData C.1 C.2).hw1_nbr] at hm
      rcases hm with rfl | rfl | rfl
      exacts [absurd (by rw [hsupp]; simp) hw_not, absurd (by rw [hsupp]; simp) hw_not, rfl]
    · have hm : w ∈ G.neighborSet (triData C.1 C.2).v2 := hadj
      rw [(triData C.1 C.2).hw2_nbr] at hm
      rcases hm with rfl | rfl | rfl
      exacts [absurd (by rw [hsupp]; simp) hw_not, absurd (by rw [hsupp]; simp) hw_not, rfl]
  have hextDia_not : ∀ (D : DiaComp G) (b : Bool), extDia D b ∉ D.1.supp := fun D b ↦ by
    cases b; exacts [(diaData D.1 D.2).hu0_not, (diaData D.1 D.2).hu3_not]
  have hextDia_adj : ∀ (D : DiaComp G) (b : Bool),
      G.Adj (diaVert D (diaEndIdx b)) (extDia D b) := fun D b ↦ by
    cases b
    · have hw : (diaData D.1 D.2).u0 ∈ G.neighborSet (diaData D.1 D.2).d0 := by
        rw [(diaData D.1 D.2).hu0_nbr]; simp
      exact hw
    · have hw : (diaData D.1 D.2).u3 ∈ G.neighborSet (diaData D.1 D.2).d3 := by
        rw [(diaData D.1 D.2).hu3_nbr]; simp
      exact hw
  have hextDia_uniq : ∀ (D : DiaComp G) (b : Bool) w,
      G.Adj (diaVert D (diaEndIdx b)) w → w ∉ D.1.supp → w = extDia D b := by
    intro D b w hadj hw_not
    have hsupp := (diaData D.1 D.2).supp_eq
    cases b
    · have hm : w ∈ G.neighborSet (diaData D.1 D.2).d0 := hadj
      rw [(diaData D.1 D.2).hu0_nbr] at hm
      rcases hm with rfl | rfl | rfl
      exacts [absurd (by rw [hsupp]; simp) hw_not, absurd (by rw [hsupp]; simp) hw_not, rfl]
    · have hm : w ∈ G.neighborSet (diaData D.1 D.2).d3 := hadj
      rw [(diaData D.1 D.2).hu3_nbr] at hm
      rcases hm with rfl | rfl | rfl
      exacts [absurd (by rw [hsupp]; simp) hw_not, absurd (by rw [hsupp]; simp) hw_not, rfl]
  have hdia_mid_no_ext : ∀ (D : DiaComp G) (j : Fin 4) (w : V),
      j = 1 ∨ j = 2 → G.Adj (diaVert D j) w → w ∈ D.1.supp := by
    intro D j w hj hadj
    have hsupp := (diaData D.1 D.2).supp_eq
    rcases hj with rfl | rfl
    · have hm : w ∈ G.neighborSet (diaData D.1 D.2).d1 := hadj
      rw [(diaData D.1 D.2).hNd1] at hm
      rcases hm with rfl | rfl | rfl <;> rw [hsupp] <;> simp
    · have hm : w ∈ G.neighborSet (diaData D.1 D.2).d2 := hadj
      rw [(diaData D.1 D.2).hNd2] at hm
      rcases hm with rfl | rfl | rfl <;> rw [hsupp] <;> simp
  have htoV_mem : ∀ x : Boundary G, toV x ∈ (toComp x).supp := by
    rintro (⟨C, i⟩ | ⟨D, b⟩)
    · exact htri_mem C i
    · exact hdia_mem D (diaEndIdx b)
  have htoV_inj : Function.Injective toV := fun x y hxy ↦ by
    have hcomp : toComp x = toComp y := by
      have hx := (ConnectedComponent.mem_supp_iff _ _).mp (htoV_mem x)
      have hy := (ConnectedComponent.mem_supp_iff _ _).mp (htoV_mem y)
      change (triGraph G).connectedComponentMk (toV x) = toComp x at hx
      change (triGraph G).connectedComponentMk (toV y) = toComp y at hy
      rw [← hx, ← hy, hxy]
    rcases x with ⟨Cx, ix⟩ | ⟨Dx, bx⟩ <;> rcases y with ⟨Cy, iy⟩ | ⟨Dy, by_⟩
    · have hCeq : Cx = Cy := Subtype.ext hcomp
      subst hCeq
      exact congrArg (Sum.inl ∘ Prod.mk Cx) (htri_inj Cx hxy)
    · change Cx.1 = Dy.1 at hcomp; exact absurd (hcomp ▸ Cx.2) Dy.2
    · change Dx.1 = Cy.1 at hcomp; exact absurd (hcomp.symm ▸ Cy.2) Dx.2
    · have hDeq : Dx = Dy := Subtype.ext hcomp
      subst hDeq
      have hinj := hdia_inj Dx hxy
      cases bx <;> cases by_
      exacts [rfl, by simp at hinj, by simp at hinj, rfl]
  have hextV_adj : ∀ x : Boundary G, G.Adj (toV x) (extV x) := by
    rintro (⟨C, i⟩ | ⟨D, b⟩); exacts [hextTri_adj C i, hextDia_adj D b]
  have hextV_not : ∀ x : Boundary G, extV x ∉ (toComp x).supp := by
    rintro (⟨C, i⟩ | ⟨D, b⟩); exacts [hextTri_not C i, hextDia_not D b]
  have hex_boundary_of_adj_not : ∀ (C : Comp) (u w : V),
      u ∈ C.supp → w ∉ C.supp → G.Adj u w → ∃ x : Boundary G, toV x = u ∧ extV x = w := by
    intro C u w hu hw hadj
    by_cases hC : C.supp.ncard = 3
    · let C' : TriComp G := ⟨C, hC⟩
      have hu' : u ∈ ({(triData C hC).v0, (triData C hC).v1,
          (triData C hC).v2} : Set V) := (triData C hC).supp_eq ▸ hu
      rcases hu' with rfl | rfl | rfl
      · exact ⟨.inl (C', 0), rfl, (hextTri_uniq C' 0 w hadj hw).symm⟩
      · exact ⟨.inl (C', 1), rfl, (hextTri_uniq C' 1 w hadj hw).symm⟩
      · exact ⟨.inl (C', 2), rfl, (hextTri_uniq C' 2 w hadj hw).symm⟩
    · let D' : DiaComp G := ⟨C, hC⟩
      have hu' : u ∈ ({(diaData D'.1 D'.2).d0, (diaData D'.1 D'.2).d1,
          (diaData D'.1 D'.2).d2, (diaData D'.1 D'.2).d3} : Set V) :=
        (diaData D'.1 D'.2).supp_eq ▸ hu
      rcases hu' with rfl | rfl | rfl | rfl
      · exact ⟨.inr (D', false), rfl, (hextDia_uniq D' false w hadj hw).symm⟩
      · exact absurd (hdia_mid_no_ext D' 1 w (Or.inl rfl) hadj) hw
      · exact absurd (hdia_mid_no_ext D' 2 w (Or.inr rfl) hadj) hw
      · exact ⟨.inr (D', true), rfl, (hextDia_uniq D' true w hadj hw).symm⟩
  have hex_mate : ∀ x : Boundary G, ∃! y : Boundary G, toV y = extV x ∧ extV y = toV x := by
    intro x
    let Cy := (triGraph G).connectedComponentMk (extV x)
    have hCy_mem : extV x ∈ Cy.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    have hCy_ne : Cy ≠ toComp x := fun h ↦ hextV_not x (h ▸ hCy_mem)
    have htoV_not : toV x ∉ Cy.supp := fun h ↦ by
      have h' := (ConnectedComponent.mem_supp_iff _ _).mp h
      have hx := (ConnectedComponent.mem_supp_iff _ _).mp (htoV_mem x)
      exact hCy_ne (h'.symm.trans hx)
    obtain ⟨y, hy1, hy2⟩ := hex_boundary_of_adj_not Cy (extV x) (toV x) hCy_mem htoV_not
      (hextV_adj x).symm
    exact ⟨y, ⟨hy1, hy2⟩, fun y' ⟨hy1', _⟩ ↦ htoV_inj (hy1'.trans hy1.symm)⟩
  let mate : Boundary G → Boundary G := fun x ↦ (hex_mate x).choose
  have hmate_toV : ∀ x, toV (mate x) = extV x := fun x ↦ (hex_mate x).choose_spec.1.1
  have hmate_extV : ∀ x, extV (mate x) = toV x := fun x ↦ (hex_mate x).choose_spec.1.2
  have hmate_invol : ∀ x, mate (mate x) = x := fun x ↦
    ((hex_mate (mate x)).choose_spec.2 x ⟨(hmate_extV x).symm, (hmate_toV x).symm⟩).symm
  have hmate_ne : ∀ x, mate x ≠ x := fun x h ↦ by
    have h1 := hmate_toV x; rw [h] at h1; exact (hextV_adj x).ne h1
  let step : Boundary G → Boundary G := stepOf mate
  have hstep_inj : Function.Injective step := fun x y h ↦ by
    have h1 : flipEnd x = flipEnd y := by simpa [step, hmate_invol] using congrArg mate h
    simpa [flipEnd_flipEnd] using congrArg flipEnd h1
  have hno_diamond_cycle : ∀ (x : Boundary G),
      (∀ k : ℕ, ∃ d, step^[k] x = .inr d) → False := by
    intro x hx
    let S_V : Set V :=
      { v | ∃ k : ℕ, ∃ d : DiaComp G × Bool, step^[k] x = .inr d ∧ v ∈ d.1.1.supp }
    have hSV_ne : S_V.Nonempty := by
      obtain ⟨d, hd⟩ := hx 0
      exact ⟨diaVert d.1 0, 0, d, hd, hdia_mem d.1 0⟩
    have hSV_closed : ∀ u ∈ S_V, ∀ w, G.Adj u w → w ∈ S_V := by
      intro u ⟨k, ⟨D, b⟩, hk, huD⟩ w huw
      by_cases hwD : w ∈ D.1.supp
      · exact ⟨k, ⟨D, b⟩, hk, hwD⟩
      · obtain ⟨z, hz1, hz2⟩ := hex_boundary_of_adj_not D.1 u w huD hwD huw
        have hzD : ∃ bz : Bool, z = .inr (D, bz) := by
          have hzc : toComp z = D.1 := by
            have h1 := (ConnectedComponent.mem_supp_iff _ _).mp (htoV_mem z)
            have h2 := (ConnectedComponent.mem_supp_iff _ _).mp huD
            rw [hz1] at h1; exact h1.symm.trans h2
          rcases z with ⟨Cz, _⟩ | ⟨_, bz⟩
          · exact absurd (hzc ▸ Cz.2) D.2
          · exact ⟨bz, congrArg (fun D' ↦ Sum.inr (D', bz)) (Subtype.ext hzc)⟩
        obtain ⟨bz, rfl⟩ := hzD
        by_cases hbz : bz = b
        · subst hbz
          have hex_pos : ∃ m : ℕ, 0 < m ∧ step^[m] (.inr (D, bz)) = .inr (D, bz) := by
            have hfin : ¬ Function.Injective (fun m : ℕ ↦ step^[m] (.inr (D, bz))) :=
              not_injective_infinite_finite _
            rw [Function.Injective] at hfin; push Not at hfin
            obtain ⟨i, j, hij, hne⟩ := hfin
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · refine ⟨j - i, by omega, ?_⟩
              rw [show j = i + (j - i) by omega, Function.iterate_add_apply] at hij
              exact (Function.Injective.iterate hstep_inj i) hij.symm
            · refine ⟨i - j, by omega, ?_⟩
              rw [show i = j + (i - j) by omega, Function.iterate_add_apply] at hij
              exact (Function.Injective.iterate hstep_inj j) hij
          obtain ⟨m, hm_pos, hm_eq⟩ := hex_pos
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
          have hprev : step (step^[m'] (.inr (D, bz))) = .inr (D, bz) := by
            simpa [Function.iterate_succ_apply'] using hm_eq
          have hprev_k : step^[k + m'] x = step^[m'] (.inr (D, bz)) := by
            rw [add_comm, Function.iterate_add_apply, hk]
          obtain ⟨d', hd'⟩ := hx (k + m')
          rw [hprev_k] at hd'
          have hmate_eq : mate (.inr (D, bz)) = .inr (d'.1, !d'.2) := by
            rw [hd'] at hprev
            have h1 : flipEnd (.inr d') = mate (.inr (D, bz)) := by
              simpa [step, hmate_invol] using congrArg mate hprev
            exact h1.symm
          refine ⟨k + m', d', hprev_k ▸ hd', ?_⟩
          have hmem := htoV_mem (mate (.inr (D, bz)))
          rw [hmate_toV, hz2, hmate_eq] at hmem
          exact hmem
        · have hbz' : (!b) = bz := by
            cases hb1 : bz <;> cases hb2 : b
            · exact absurd (hb1.trans hb2.symm) hbz
            · rfl
            · rfl
            · exact absurd (hb1.trans hb2.symm) hbz
          have hk1 : step^[k + 1] x = mate (.inr (D, bz)) := by
            rw [Function.iterate_succ_apply', hk]
            change mate (flipEnd (.inr (D, b))) = mate (.inr (D, bz))
            exact congrArg mate (congrArg (fun u : Bool ↦ (Sum.inr (D, u) : Boundary G)) hbz')
          obtain ⟨d', hd'⟩ := hx (k + 1)
          rw [hk1] at hd'
          refine ⟨k + 1, d', hk1 ▸ hd', ?_⟩
          have hmem := htoV_mem (mate (.inr (D, bz)))
          rw [hmate_toV, hz2, hd'] at hmem
          exact hmem
    obtain ⟨C₀, hC₀⟩ := hHasTri
    obtain ⟨u₀, hu₀⟩ := hSV_ne
    obtain ⟨p⟩ := hconn u₀ (triVert ⟨C₀, hC₀⟩ 0)
    have hall : ∀ {u z : V} (q : G.Walk u z), u ∈ S_V → z ∈ S_V := fun q hu ↦ by
      induction q with
      | nil => exact hu
      | cons hadj _ ih => exact ih (hSV_closed _ hu _ hadj)
    obtain ⟨_, d, _, hmem⟩ := hall p hu₀
    have hcomp_eq : C₀ = d.1.1 := by
      have h1 := (ConnectedComponent.mem_supp_iff _ _).mp (htri_mem ⟨C₀, hC₀⟩ 0)
      have h2 := (ConnectedComponent.mem_supp_iff _ _).mp hmem
      exact h1.symm.trans h2
    exact d.1.2 (hcomp_eq ▸ hC₀)
  have hex_return : ∀ x : Boundary G, ∃ k : ℕ, 0 < k ∧ (step^[k] x).isLeft := by
    intro x
    by_contra hno; push Not at hno
    refine hno_diamond_cycle (step x) (fun k ↦ ?_)
    have hnotL := hno (k + 1) (Nat.succ_pos k)
    rw [Function.iterate_succ_apply] at hnotL
    cases hval : step^[k] (step x) with
    | inl _ => simp [hval] at hnotL
    | inr d => exact ⟨d, rfl⟩
  let retLen : Boundary G → ℕ := fun x ↦ Nat.find (hex_return x)
  have hretLen_pos : ∀ x, 0 < retLen x := fun x ↦ (Nat.find_spec (hex_return x)).1
  have hretLen_left : ∀ x, (step^[retLen x] x).isLeft := fun x ↦ (Nat.find_spec (hex_return x)).2
  have hretLen_min : ∀ x k, 0 < k → k < retLen x → ¬ (step^[k] x).isLeft :=
    fun x k hk hlt hL ↦ Nat.find_min (hex_return x) hlt ⟨hk, hL⟩
  let portEnd : TriComp G × Fin 3 → TriComp G × Fin 3 := fun p ↦
    match h : step^[retLen (.inl p)] (.inl p) with
    | .inl q => q
    | .inr _ => False.elim (by have hl := hretLen_left (.inl p); rw [h] at hl; simp at hl)
  have hportEnd_inl : ∀ p, step^[retLen (.inl p)] (.inl p) = .inl (portEnd p) := fun p ↦ by
    dsimp only [portEnd]; split
    next _ hq => exact hq
    next _ hd => have hl := hretLen_left (.inl p); rw [hd] at hl; simp at hl
  have hchain_rev : ∀ (p : TriComp G × Fin 3),
      (∀ k : ℕ, 1 ≤ k → k < retLen (.inl p) → ∃ d, step^[k] (.inl p) = .inr d) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ retLen (.inl p) →
        step^[k] (.inl (portEnd p)) = flipEnd (step^[retLen (.inl p) - k] (.inl p))) := by
    intro p
    have hmid : ∀ k : ℕ, 1 ≤ k → k < retLen (.inl p) → ∃ d, step^[k] (.inl p) = .inr d := by
      intro k hk1 hlt
      have hnotL := hretLen_min (.inl p) k hk1 hlt
      cases hval : step^[k] (.inl p) with
      | inl _ => simp [hval] at hnotL
      | inr d => exact ⟨d, rfl⟩
    refine ⟨hmid, fun k hk1 hk_le ↦ ?_⟩
    induction k, hk1 using Nat.le_induction with
    | base =>
      rw [Function.iterate_one]
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (hretLen_pos (.inl p)).ne'
      have hstep_r : step (step^[r'] (.inl p)) = .inl (portEnd p) := by
        have := hportEnd_inl p; rwa [hr', Function.iterate_succ_apply'] at this
      have hmate_q : mate (.inl (portEnd p)) = flipEnd (step^[r'] (.inl p)) := by
        rw [← hstep_r]; simp [step, hmate_invol]
      simpa [step, hr', Nat.succ_sub_one] using hmate_q
    | succ k hk1 ih =>
      have hk_lt : k < retLen (.inl p) := Nat.lt_of_succ_le hk_le
      rw [Function.iterate_succ_apply', ih hk_lt.le]
      have hsub : (retLen (.inl p) - (k + 1)).succ = retLen (.inl p) - k := by omega
      have hx : step^[retLen (.inl p) - k] (.inl p) =
          step (step^[retLen (.inl p) - (k + 1)] (.inl p)) := by
        rw [← hsub, Function.iterate_succ_apply']
      calc step (flipEnd (step^[retLen (.inl p) - k] (.inl p)))
          = mate (flipEnd (flipEnd (step^[retLen (.inl p) - k] (.inl p)))) := rfl
        _ = mate (step^[retLen (.inl p) - k] (.inl p)) := by rw [flipEnd_flipEnd]
        _ = mate (step (step^[retLen (.inl p) - (k + 1)] (.inl p))) := by rw [hx]
        _ = flipEnd (step^[retLen (.inl p) - (k + 1)] (.inl p)) := by simp [step,
            hmate_invol]
  have hportEnd_retLen : ∀ p, retLen (.inl (portEnd p)) = retLen (.inl p) := fun p ↦ by
    have hle : retLen (.inl (portEnd p)) ≤ retLen (.inl p) := by
      apply Nat.find_min' (hex_return (.inl (portEnd p)))
      refine ⟨hretLen_pos (.inl p), ?_⟩
      rw [(hchain_rev p).2 (retLen (.inl p)) (hretLen_pos (.inl p)) le_rfl, Nat.sub_self]
      simp
    by_contra hne
    have hk1 : 1 ≤ retLen (.inl (portEnd p)) := hretLen_pos (.inl (portEnd p))
    have hrev := (hchain_rev p).2 (retLen (.inl (portEnd p))) hk1 hle
    have hL := hretLen_left (.inl (portEnd p))
    rw [hrev] at hL
    have hnotL := hretLen_min (.inl p) (retLen (.inl p) - retLen (.inl (portEnd p)))
      (by omega) (by omega)
    cases hval : step^[retLen (.inl p) - retLen (.inl (portEnd p))] (.inl p) with
    | inl _ => simp [hval] at hnotL
    | inr _ => simp [hval] at hL
  have hportEnd_invol : ∀ p, portEnd (portEnd p) = p := fun p ↦ by
    have h1 := hportEnd_inl (portEnd p)
    rw [hportEnd_retLen p, (hchain_rev p).2 (retLen (.inl p)) (hretLen_pos (.inl p)) le_rfl,
      Nat.sub_self, Function.iterate_zero_apply] at h1
    exact Sum.inl.inj h1.symm
  have hportEnd_ne : ∀ p, portEnd p ≠ p := fun p heq ↦ by
    let r := retLen (.inl p)
    have hr : 1 ≤ r := hretLen_pos (.inl p)
    have hstep_symm : ∀ k, 1 ≤ k → k ≤ r →
        step^[k] (.inl p) = flipEnd (step^[r - k] (.inl p)) := fun k hk1 hk_le ↦ by
      have := (hchain_rev p).2 k hk1 hk_le; rwa [heq] at this
    by_cases hodd : r % 2 = 1
    · let t := r / 2
      have hs := hstep_symm (t + 1) (by omega) (by omega)
      rw [show r - (t + 1) = t by omega, Function.iterate_succ_apply'] at hs
      exact hmate_ne (flipEnd (step^[t] (.inl p))) hs
    · let t := r / 2
      have hs := hstep_symm t (by omega) (by omega)
      rw [show r - t = t by omega] at hs
      obtain ⟨d, hd⟩ := (hchain_rev p).1 t (by omega) (by omega)
      rw [hd] at hs
      change Sum.inr d = Sum.inr (d.1, !d.2) at hs
      exact (Bool.eq_not_self d.2).mp (congrArg Prod.snd (Sum.inr.inj hs))
  let portEndFin : Fin N × Fin 3 → Fin N × Fin 3 := portEndFinOf N eTri portEnd
  have hportEndFin_invol : ∀ p, portEndFin (portEndFin p) = p :=
    portEndFinOf_invol N eTri portEnd hportEnd_invol
  let H := portContractGraph N portEndFin hportEndFin_invol
  let hex_port_of_edge : ∀ e : E(H), ∃ p : Fin N × Fin 3, e.1 = s(p, portEndFin p) := fun e ↦ e.2
  let srcFin : E(H) → Fin N × Fin 3 := fun e ↦ (hex_port_of_edge e).choose
  exact
    { triData, diaData, N, eTri, mate, retLen, portEnd, srcFin
      portEnd_invol := hportEnd_invol
      portEnd_ne := hportEnd_ne
      htri_mem, hdia_mem, htri_inj, hdia_inj, hextTri_uniq, hextDia_uniq, hdia_mid_no_ext
      hex_mate, hmate_invol, hmate_ne, hstep_inj
      hmate_spec := fun _ ↦ rfl
      hretLen_pos, hretLen_left, hretLen_min
      hretLen_find_min := fun x k hk hL ↦ Nat.find_min' (hex_return x) ⟨hk, hL⟩
      hportEnd_inl, hchain_rev, hportEnd_retLen
      hsrc_tgt_eq := fun e ↦ (hex_port_of_edge e).choose_spec }

end Internal

end Papers.arxiv_2610_09565
