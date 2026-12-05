module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams",
   arXiv:2603.09580v1, https://arxiv.org/abs/2603.09580v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09580.GraphStateBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Clifford Graph-State Normal Form

Building on `GraphStateBasic`, this module constructs the `n + m` generating Pauli webs on a
`graphStateDiagram` and proves that every Clifford ZX-diagram `D : ZXDiagram n m` has the exact
same linear-map semantics `eval` and boundary Pauli-web subspace `boundaryWebSubspace` as a
concrete `graphStateDiagram` with Clifford phases and optional boundary Hadamards.

## Main results

- `pauliWeb_graphStateDiagram`: explicit Pauli-web generator at each spider `p : Fin (n + m)`.
- `exists_graphStateDiagram_eq_clifford`: every Clifford ZX-diagram `D` is matched in both `eval`
  and `boundaryWebSubspace` by a `graphStateDiagram`.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.3 and Appendix E.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding
open scoped Matrix

universe u

/-! ### 1. Pauli-web basis on `graphStateDiagram` -/

section GraphStatePauliWebs

/-- Explicit Pauli-web generator for spider `p` in `graphStateDiagram`. -/
theorem pauliWeb_graphStateDiagram {n m : ℕ}
    (adj : Fin (n + m) → Fin (n + m) → Bool)
    (hadj_symm : ∀ p q, adj p q = adj q p)
    (hadj_irrefl : ∀ p, adj p p = false)
    (A : Fin (n + m) → Fin (n + m) → ZMod 2)
    (hA_off : ∀ p q, p ≠ q → (A p q = 1 ↔ adj p q = true))
    (ph : Fin (n + m) → ℝ)
    (hph_cl : ∀ q, IsCliffordPhase (ph q))
    (hph_diag : ∀ q, IsOddHalfPiMultiple (ph q) ↔ A q q = 1)
    (Hbd : Fin (n + m) → Bool) (c : ℂ) (p : Fin (n + m)) :
    ∃ w : PauliOp (graphStateDiagram n m adj ph Hbd c).Wire,
      (graphStateDiagram n m adj ph Hbd c).IsPauliWeb w ∧
      (graphStateDiagram n m adj ph Hbd c).boundarySymplectic w =
        swapH (fun q ↦ Hbd (finSumFinEquiv q))
          (fun q ↦ (if finSumFinEquiv q = p then 1 else 0, A p (finSumFinEquiv q))) := by
  let G := graphStateDiagram n m adj ph Hbd c
  let xF : G.Wire → ZMod 2 := fun w ↦
    match w with
    | .inl q => if Hbd q then A p q else (if q = p then 1 else 0)
    | .inr (.inl (e, false)) => if e.1.1 = p then 1 else 0
    | .inr (.inl (e, true)) => if e.1.2 = p then 1 else 0
    | .inr (.inr q) => if q.1 = p then 1 else 0
  let zF : G.Wire → ZMod 2 := fun w ↦
    match w with
    | .inl q => if Hbd q then (if q = p then 1 else 0) else A p q
    | .inr (.inl (e, false)) => if e.1.2 = p then 1 else 0
    | .inr (.inl (e, true)) => if e.1.1 = p then 1 else 0
    | .inr (.inr q) => A p q.1
  let w : PauliOp G.Wire := PauliOp.ofLocalFactors 0 (fun e ↦ (xF e, zF e))
  have hx : ∀ e, w.xVec e = xF e := fun e ↦ ofLocalFactors_xVec 0 _ e
  have hz : ∀ e, w.zVec e = zF e := fun e ↦ ofLocalFactors_zVec 0 _ e
  refine ⟨w, ?_, ?_⟩
  · rw [G.isPauliWeb_iff_conds]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [G.condH_iff]
      intro ν w₁ w₂ hH hne hadjW
      rw [G.isHGate_iff] at hH
      cases ν with
      | inl _ => nomatch hH
      | inr ν' =>
        cases ν' with
        | inl e =>
          let νe : G.Node := Sum.inr (.inl e)
          let wf : G.Wire := Sum.inr (.inl (e, false))
          let wt : G.Wire := Sum.inr (.inl (e, true))
          have hset : G.adjWires νe = {wf, wt} := graphStateDiagram_adjWires_edge adj ph Hbd c e
          have hadjW' : G.adjWires νe = {w₁, w₂} := hadjW
          rw [hset] at hadjW'
          have hw1 : w₁ = wf ∨ w₁ = wt := by
            have hm : w₁ ∈ ({w₁, w₂} : Finset G.Wire) := Finset.mem_insert_self _ _
            rw [← hadjW', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
          have hw2 : w₂ = wf ∨ w₂ = wt := by
            have hm : w₂ ∈ ({w₁, w₂} : Finset G.Wire) := by simp
            rw [← hadjW', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
          rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
          · exact (hne rfl).elim
          · exact ⟨by rw [hx, hz], by rw [hx, hz]⟩
          · exact ⟨by rw [hx, hz], by rw [hx, hz]⟩
          · exact (hne rfl).elim
        | inr q =>
          let νq : G.Node := Sum.inr (.inr q)
          let w1 : G.Wire := Sum.inl q.1
          let w2 : G.Wire := Sum.inr (.inr q)
          have hset : G.adjWires νq = {w1, w2} := graphStateDiagram_adjWires_port adj ph Hbd c q
          have hadjW' : G.adjWires νq = {w₁, w₂} := hadjW
          rw [hset] at hadjW'
          have hw1 : w₁ = w1 ∨ w₁ = w2 := by
            have hm : w₁ ∈ ({w₁, w₂} : Finset G.Wire) := Finset.mem_insert_self _ _
            rw [← hadjW', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
          have hw2 : w₂ = w1 ∨ w₂ = w2 := by
            have hm : w₂ ∈ ({w₁, w₂} : Finset G.Wire) := by simp
            rw [← hadjW', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
          rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
          · exact (hne rfl).elim
          · exact ⟨by rw [hx, hz]; simp [xF, zF, w1, w2, q.2],
              by rw [hx, hz]; simp [xF, zF, w1, w2, q.2]⟩
          · exact ⟨by rw [hx, hz]; simp [xF, zF, w1, w2, q.2],
              by rw [hx, hz]; simp [xF, zF, w1, w2, q.2]⟩
          · exact (hne rfl).elim
    · rw [G.condAllOrNothing_iff]
      intro ν hsp
      rw [G.isSpider_iff] at hsp
      cases ν with
      | inr _ => rcases hsp with h | h <;> nomatch h
      | inl q =>
        let νq : G.Node := Sum.inl q
        have hconst : ∀ e ∈ G.adjWires νq, w.xVec e = if q = p then 1 else 0 := by
          intro e he
          have hadj := (G.mem_adjWires_iff νq e).mp he
          rw [hx]
          cases e with
          | inl q' => obtain ⟨rfl, hH⟩ := hadj; simp [xF, hH]
          | inr e' =>
            cases e' with
            | inl eb =>
              rcases eb with ⟨e0, b⟩
              cases b with
              | false =>
                have hq0 : e0.1.1 = q :=
                  (graphStateDiagram_adj_spider_edge_false adj ph Hbd c q e0).mp hadj
                simp [xF, hq0]
              | true =>
                have hq0 : e0.1.2 = q :=
                  (graphStateDiagram_adj_spider_edge_true adj ph Hbd c q e0).mp hadj
                simp [xF, hq0]
            | inr q' =>
              have hq0 : q'.1 = q :=
                (graphStateDiagram_adj_spider_port adj ph Hbd c q q').mp hadj
              simp [xF, hq0]
        by_cases hqp : q = p
        · right
          intro e he
          change G.hasOppSupport νq w e
          rw [G.hasOppSupport_Z (ν := νq) rfl, hasXSupport_iff_eq_one, hconst e he]
          simp [hqp]
        · left
          intro e he
          change ¬ G.hasOppSupport νq w e
          rw [G.hasOppSupport_Z (ν := νq) rfl, hasXSupport_iff_ne_zero, hconst e he]
          simp [hqp]
    · rw [G.condParity_iff]
      intro ν hsp
      rw [G.isSpider_iff] at hsp
      cases ν with
      | inr _ => rcases hsp with h | h <;> nomatch h
      | inl q =>
        let νq : G.Node := Sum.inl q
        change G.CondParityAt νq w
        rw [G.condParityAt_iff]
        have hsum_z : (∑ e ∈ G.adjWires νq, w.zVec e) =
            A p q + (if p ≠ q ∧ adj p q = true then 1 else 0) := by
          let wPort : G.Wire :=
            if hH : Hbd q = true then Sum.inr (.inr ⟨q, hH⟩) else Sum.inl q
          have hwPort_mem : wPort ∈ G.adjWires νq := by
            rw [G.mem_adjWires_iff νq wPort]
            cases hH : Hbd q with
            | false =>
              simp only [wPort, hH, Bool.false_eq_true, ↓reduceDIte]
              exact (graphStateDiagram_adj_spider_ext adj ph Hbd c q q).mpr ⟨rfl, hH⟩
            | true =>
              simp only [wPort, hH, ↓reduceDIte]
              exact (graphStateDiagram_adj_spider_port adj ph Hbd c q ⟨q, hH⟩).mpr rfl
          have hwPort_z : w.zVec wPort = A p q := by
            rw [hz]
            cases hH : Hbd q <;> simp [wPort, hH, zF]
          rw [← Finset.add_sum_erase _ _ hwPort_mem, hwPort_z]
          congr 1
          by_cases hEdge : p ≠ q ∧ adj p q = true
          · obtain ⟨hne, hadj⟩ := hEdge
            rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hne, hadj⟩).elim]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · let e0 : GraphEdge (n + m) adj := ⟨(p, q), hlt, hadj⟩
              let wE : G.Wire := Sum.inr (.inl (e0, true))
              have hwE_mem : wE ∈ (G.adjWires νq).erase wPort := by
                refine Finset.mem_erase.mpr ⟨?_, (G.mem_adjWires_iff νq wE).mpr rfl⟩
                cases hH : Hbd q with
                | false =>
                  simp only [wPort, wE, hH, Bool.false_eq_true, ↓reduceDIte]; intro h; cases h
                | true => simp only [wPort, wE, hH, ↓reduceDIte]; intro h; cases h
              rw [Finset.sum_eq_single wE]
              · rw [hz]; change (if e0.1.1 = p then 1 else 0) = 1; simp [e0]
              · intro u hu hneU
                have hu_adj := (G.mem_adjWires_iff νq u).mp (Finset.mem_of_mem_erase hu)
                have hu_neP := Finset.ne_of_mem_erase hu
                rw [hz]
                cases u with
                | inl q' =>
                  obtain ⟨rfl, hH⟩ := hu_adj
                  exact (hu_neP (by
                    simp only [wPort, hH, Bool.false_eq_true, ↓reduceDIte]; rfl)).elim
                | inr u' =>
                  cases u' with
                  | inr q' =>
                    rcases q' with ⟨qv, hqv⟩
                    change qv = q at hu_adj; subst hu_adj
                    exact (hu_neP (by simp only [wPort, hqv, ↓reduceDIte]; rfl)).elim
                  | inl eb =>
                    rcases eb with ⟨e', b⟩
                    cases b with
                    | false =>
                      change e'.1.1 = q at hu_adj
                      change (if e'.1.2 = p then 1 else 0) = 0
                      refine ite_eq_right_iff.mpr fun h2 ↦ ?_
                      have hlt' := e'.2.1; rw [hu_adj, h2] at hlt'; exact (lt_asymm hlt hlt').elim
                    | true =>
                      change e'.1.2 = q at hu_adj
                      change (if e'.1.1 = p then 1 else 0) = 0
                      refine ite_eq_right_iff.mpr fun h1 ↦ (hneU ?_).elim
                      have heEq : e' = e0 := Subtype.ext (Prod.ext h1 hu_adj)
                      subst heEq; rfl
              · intro h; exact (h hwE_mem).elim
            · have hadj' : adj q p = true := by rw [hadj_symm]; exact hadj
              let e0 : GraphEdge (n + m) adj := ⟨(q, p), hgt, hadj'⟩
              let wE : G.Wire := Sum.inr (.inl (e0, false))
              have hwE_mem : wE ∈ (G.adjWires νq).erase wPort := by
                refine Finset.mem_erase.mpr ⟨?_, (G.mem_adjWires_iff νq wE).mpr rfl⟩
                cases hH : Hbd q with
                | false =>
                  simp only [wPort, wE, hH, Bool.false_eq_true, ↓reduceDIte]; intro h; cases h
                | true => simp only [wPort, wE, hH, ↓reduceDIte]; intro h; cases h
              rw [Finset.sum_eq_single wE]
              · rw [hz]; change (if e0.1.2 = p then 1 else 0) = 1; simp [e0]
              · intro u hu hneU
                have hu_adj := (G.mem_adjWires_iff νq u).mp (Finset.mem_of_mem_erase hu)
                have hu_neP := Finset.ne_of_mem_erase hu
                rw [hz]
                cases u with
                | inl q' =>
                  obtain ⟨rfl, hH⟩ := hu_adj
                  exact (hu_neP (by
                    simp only [wPort, hH, Bool.false_eq_true, ↓reduceDIte]; rfl)).elim
                | inr u' =>
                  cases u' with
                  | inr q' =>
                    rcases q' with ⟨qv, hqv⟩
                    change qv = q at hu_adj; subst hu_adj
                    exact (hu_neP (by simp only [wPort, hqv, ↓reduceDIte]; rfl)).elim
                  | inl eb =>
                    rcases eb with ⟨e', b⟩
                    cases b with
                    | false =>
                      change e'.1.1 = q at hu_adj
                      change (if e'.1.2 = p then 1 else 0) = 0
                      refine ite_eq_right_iff.mpr fun h2 ↦ (hneU ?_).elim
                      have heEq : e' = e0 := Subtype.ext (Prod.ext hu_adj h2)
                      subst heEq; rfl
                    | true =>
                      change e'.1.2 = q at hu_adj
                      change (if e'.1.1 = p then 1 else 0) = 0
                      refine ite_eq_right_iff.mpr fun h1 ↦ ?_
                      have hlt' := e'.2.1; rw [hu_adj, h1] at hlt'; exact (lt_asymm hgt hlt').elim
              · intro h; exact (h hwE_mem).elim
          · rw [ite_eq_right_iff.mpr fun h ↦ (hEdge h).elim]
            refine Finset.sum_eq_zero fun u hu ↦ ?_
            have hu_adj := (G.mem_adjWires_iff νq u).mp (Finset.mem_of_mem_erase hu)
            have hu_neP := Finset.ne_of_mem_erase hu
            rw [hz]
            cases u with
            | inl q' =>
              obtain ⟨rfl, hH⟩ := hu_adj
              exact (hu_neP (by simp only [wPort, hH, Bool.false_eq_true, ↓reduceDIte]; rfl)).elim
            | inr u' =>
              cases u' with
              | inr q' =>
                rcases q' with ⟨qv, hqv⟩
                change qv = q at hu_adj; subst hu_adj
                exact (hu_neP (by simp only [wPort, hqv, ↓reduceDIte]; rfl)).elim
              | inl eb =>
                rcases eb with ⟨e', b⟩
                cases b with
                | false =>
                  change e'.1.1 = q at hu_adj
                  change (if e'.1.2 = p then 1 else 0) = 0
                  refine ite_eq_right_iff.mpr fun h2 ↦ (hEdge ⟨?_, ?_⟩).elim
                  · intro hpq
                    have hlt := e'.2.1; rw [hu_adj, h2, hpq] at hlt; exact lt_irrefl _ hlt
                  · rw [hadj_symm, ← hu_adj, ← h2]; exact e'.2.2
                | true =>
                  change e'.1.2 = q at hu_adj
                  change (if e'.1.1 = p then 1 else 0) = 0
                  refine ite_eq_right_iff.mpr fun h1 ↦ (hEdge ⟨?_, ?_⟩).elim
                  · intro hpq
                    have hlt := e'.2.1; rw [hu_adj, h1, hpq] at hlt; exact lt_irrefl _ hlt
                  · rw [← h1, ← hu_adj]; exact e'.2.2
        have hsum_card :
            Even ((G.adjWires νq).filter (G.hasSameSupport νq w)).card ↔
              (∑ e ∈ G.adjWires νq, w.zVec e) = 0 := by
          have hfilt : (G.adjWires νq).filter (G.hasSameSupport νq w) =
              (G.adjWires νq).filter (fun e ↦ w.zVec e ≠ 0) :=
            Finset.filter_congr fun e _ ↦ by
              rw [G.hasSameSupport_Z (ν := νq) rfl, hasZSupport_iff_ne_zero]
          rw [hfilt, ← card_filter_ne_zero_even_iff]
        have hpar_val : (∑ e ∈ G.adjWires νq, w.zVec e) =
            if q = p then A p p else 0 := by
          rw [hsum_z]
          by_cases hqp : q = p
          · subst hqp; simp [hadj_irrefl]
          · have hne : p ≠ q := Ne.symm hqp
            simp only [hqp, ↓reduceIte]
            by_cases hadj : adj p q = true
            · have hA1 : A p q = 1 := (hA_off p q hne).mpr hadj
              rw [hA1, ite_eq_left_iff.mpr fun h ↦ (h ⟨hne, hadj⟩).elim]
              decide
            · have hA0 : A p q = 0 := by
                rcases zmod2_cases (A p q) with h | h
                · exact h
                · exact (hadj ((hA_off p q hne).mp h)).elim
              simp [hne, hadj, hA0]
        have hneW : (G.adjWires νq).Nonempty := by
          cases hH : Hbd q with
          | false => exact ⟨Sum.inl q, (G.mem_adjWires_iff νq _).mpr ⟨rfl, hH⟩⟩
          | true => exact ⟨Sum.inr (.inr ⟨q, hH⟩), (G.mem_adjWires_iff νq _).mpr rfl⟩
        have hconst_x : ∀ e ∈ G.adjWires νq, w.xVec e = if q = p then 1 else 0 := by
          intro e he
          have hadj := (G.mem_adjWires_iff νq e).mp he
          rw [hx]
          cases e with
          | inl q' => obtain ⟨rfl, hH⟩ := hadj; simp [xF, hH]
          | inr e' =>
            cases e' with
            | inl eb =>
              rcases eb with ⟨e0, b⟩
              cases b with
              | false =>
                have hq0 : e0.1.1 = q :=
                  (graphStateDiagram_adj_spider_edge_false adj ph Hbd c q e0).mp hadj
                simp [xF, hq0]
              | true =>
                have hq0 : e0.1.2 = q :=
                  (graphStateDiagram_adj_spider_edge_true adj ph Hbd c q e0).mp hadj
                simp [xF, hq0]
            | inr q' =>
              have hq0 : q'.1 = q :=
                (graphStateDiagram_adj_spider_port adj ph Hbd c q q').mp hadj
              simp [xF, hq0]
        constructor
        · intro hodd
          have hA1 : A q q = 1 := (hph_diag q).mp hodd
          rw [hsum_card, hpar_val]
          by_cases hqp : q = p
          · subst hqp
            simp only [↓reduceIte, hA1]
            constructor
            · intro h; exact absurd h (by decide)
            · intro hno
              obtain ⟨e0, he0⟩ := hneW
              have hopp : G.hasOppSupport νq w e0 := by
                rw [G.hasOppSupport_Z (ν := νq) rfl, hasXSupport_iff_eq_one, hconst_x e0 he0]
                simp
              exact (hno e0 he0 hopp).elim
          · simp only [hqp, ↓reduceIte, true_iff]
            intro e he
            rw [G.hasOppSupport_Z (ν := νq) rfl, hasXSupport_iff_ne_zero, hconst_x e he]
            simp [hqp]
        · intro hnodd
          have hA0 : A q q = 0 := by
            rcases zmod2_cases (A q q) with h | h
            · exact h
            · exact (hnodd ((hph_diag q).mpr h)).elim
          rw [hsum_card, hpar_val]
          by_cases hqp : q = p
          · subst hqp; simp [hA0]
          · simp [hqp]
    · rw [G.condClifford_iff]
      intro ν hsp _
      rw [G.isSpider_iff] at hsp
      cases ν with
      | inl q => exact hph_cl q
      | inr _ => rcases hsp with h | h <;> nomatch h
  · funext q
    cases q with
    | inl i =>
      rw [G.boundarySymplectic_inl, PauliOp.symplecticVec_apply, hx, hz, swapH_apply]
      change (xF (.inl (finSumFinEquiv (.inl i))), zF (.inl (finSumFinEquiv (.inl i)))) = _
      dsimp only [xF, zF]
      cases Hbd (finSumFinEquiv (.inl i)) <;> rfl
    | inr j =>
      rw [G.boundarySymplectic_inr, PauliOp.symplecticVec_apply, hx, hz, swapH_apply]
      change (xF (.inl (finSumFinEquiv (.inr j))), zF (.inl (finSumFinEquiv (.inr j)))) = _
      dsimp only [xF, zF]
      cases Hbd (finSumFinEquiv (.inr j)) <;> rfl

end GraphStatePauliWebs

/-! ### 2. Main Clifford graph-state normal form theorem -/

section CliffordNormalForm

/-- Flip bit `p : Fin (n + m)` on the input component `Fin n → ZMod 2`. -/
def flipIn {n m : ℕ} (p : Fin (n + m)) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ x i + if finSumFinEquiv (.inl i) = p then 1 else 0

/-- Flip bit `p : Fin (n + m)` on the output component `Fin m → ZMod 2`. -/
def flipOut {n m : ℕ} (p : Fin (n + m)) (y : Fin m → ZMod 2) : Fin m → ZMod 2 :=
  fun j ↦ y j + if finSumFinEquiv (.inr j) = p then 1 else 0

/-- Action of `Q * X * P` at entry `(y, x)` for a Pauli vector with single `X`-support at `p`
depends on `X` only through `X (flipOut p y) (flipIn p x)` times a fixed nonzero factor `u`. -/
theorem entry_pauli_mul_eq_flip {n m : ℕ} (p : Fin (n + m))
    (v : (Fin n ⊕ Fin m) → ZMod 2 × ZMod 2)
    (hvx : ∀ q, (v q).1 = if finSumFinEquiv q = p then 1 else 0)
    (y : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ X : Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ,
      ((PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))).toMatrix * X *
        (PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))).toMatrix) y x =
      u * X (flipOut p y) (flipIn p x) := by
  let Q := PauliOp.ofLocalFactors 0 (fun j ↦ v (.inr j))
  let P := PauliOp.ofLocalFactors 0 (fun i ↦ v (.inl i))
  have hQx : Q.xVec = fun j ↦ if finSumFinEquiv (.inr j) = p then 1 else 0 :=
    funext fun j ↦ (ofLocalFactors_xVec 0 _ j).trans (hvx (.inr j))
  have hPx : P.xVec = fun i ↦ if finSumFinEquiv (.inl i) = p then 1 else 0 :=
    funext fun i ↦ (ofLocalFactors_xVec 0 _ i).trans (hvx (.inl i))
  have hy_eq : ∀ y' : Fin m → ZMod 2, (y = y' + Q.xVec) ↔ y' = flipOut p y := fun y' ↦ by
    constructor
    · intro h; funext j
      have hj := congrFun h j; simp only [Pi.add_apply, hQx] at hj
      dsimp only [flipOut]; rw [hj, add_assoc, zmod2_add_self, add_zero]
    · rintro rfl; funext j
      simp only [Pi.add_apply, flipOut, hQx, add_assoc, zmod2_add_self, add_zero]
  have hx_eq : ∀ x' : Fin n → ZMod 2, (x' = x + P.xVec) ↔ x' = flipIn p x := fun x' ↦ by
    rw [hPx]; rfl
  refine ⟨Q.toMatrix y (flipOut p y) * P.toMatrix (flipIn p x) x, ?_, fun X ↦ ?_⟩
  · refine mul_ne_zero ?_ ?_
    · rw [PauliOp.toMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h ((hy_eq _).mpr rfl)).elim)]
      exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num))
    · rw [PauliOp.toMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h ((hx_eq _).mpr rfl)).elim)]
      exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num))
  · rw [Matrix.mul_apply, Finset.sum_eq_single (flipIn p x)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (flipOut p y)]
      · ring
      · intro y' _ hne
        rw [PauliOp.toMatrix_apply,
          ite_eq_right_iff.mpr (fun h ↦ (hne ((hy_eq y').mp h)).elim), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x' _ hne
      rw [PauliOp.toMatrix_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hne ((hx_eq x').mp h)).elim), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Clifford Graph-State Normal Form**: every Clifford ZX-diagram `D : ZXDiagram.{u} n m` is
matched in both exact linear-map semantics `eval` and boundary Pauli-web subspace
`boundaryWebSubspace` by a concrete `graphStateDiagram` with symmetric irreflexive adjacency
and Clifford phases. -/
theorem exists_graphStateDiagram_eq_clifford {n m : ℕ}
    (D : ZXDiagram.{u} n m) (hC : D.IsClifford) :
    ∃ (adj : Fin (n + m) → Fin (n + m) → Bool)
      (ph : Fin (n + m) → ℝ)
      (Hbd : Fin (n + m) → Bool)
      (c : ℂ),
      (∀ p q, adj p q = adj q p) ∧
      (∀ p, adj p p = false) ∧
      (∀ q, IsCliffordPhase (ph q)) ∧
      (graphStateDiagram n m adj ph Hbd c).eval = D.eval ∧
      (graphStateDiagram n m adj ph Hbd c).boundaryWebSubspace = D.boundaryWebSubspace := by
  classical
  let eL : ((Fin n ⊕ Fin m) → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2]
      (Fin (n + m) → ZMod 2 × ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2 × ZMod 2) finSumFinEquiv.symm
  let L : Submodule (ZMod 2) (Fin (n + m) → ZMod 2 × ZMod 2) :=
    D.boundaryWebSubspace.map eL.toLinearMap
  have heL_inner : ∀ u v : (Fin n ⊕ Fin m) → ZMod 2 × ZMod 2,
      PauliOp.symplecticInner (eL u) (eL v) = PauliOp.symplecticInner u v := fun u v ↦ by
    rw [PauliOp.symplecticInner_def, PauliOp.symplecticInner_def]
    exact Fintype.sum_equiv finSumFinEquiv.symm _ _ fun q ↦ by simp [eL]
  have hL_orth : PauliOp.symplecticBilin.orthogonal L = L := by
    ext v
    constructor
    · intro hv
      have hpre : eL.symm v ∈ PauliOp.symplecticBilin.orthogonal D.boundaryWebSubspace := by
        intro u hu
        have h0 := hv (eL u) ⟨u, hu, rfl⟩
        rw [PauliOp.symplecticBilin_apply] at h0 ⊢
        rw [← eL.apply_symm_apply v, heL_inner] at h0
        exact h0
      rw [D.boundaryWebSubspace_orthogonal_eq hC] at hpre
      exact ⟨eL.symm v, hpre, eL.apply_symm_apply v⟩
    · rintro ⟨u, hu, rfl⟩ w ⟨u', hu', rfl⟩
      rw [PauliOp.symplecticBilin_apply]
      change PauliOp.symplecticInner (eL u') (eL u) = 0
      rw [heL_inner]
      have hu_orth : u ∈ PauliOp.symplecticBilin.orthogonal D.boundaryWebSubspace := by
        rw [D.boundaryWebSubspace_orthogonal_eq hC]; exact hu
      have h0 := hu_orth u' hu'
      rw [PauliOp.symplecticBilin_apply] at h0
      exact h0
  obtain ⟨Hbd, A, hA_symm, hA_mem⟩ := lagrangian_exists_hadamard_basis L hL_orth
  let adj : Fin (n + m) → Fin (n + m) → Bool := fun p q ↦ (p != q) && (A p q == 1)
  have hadj_symm : ∀ p q, adj p q = adj q p := fun p q ↦ by
    simp only [adj, hA_symm p q]
    congr 1
    exact Bool.eq_iff_iff.mpr (by simp [bne_iff_ne, ne_comm])
  have hadj_irrefl : ∀ p, adj p p = false := fun p ↦ by simp [adj]
  have hA_off : ∀ p q, p ≠ q → (A p q = 1 ↔ adj p q = true) := fun p q hne ↦ by
    simp [adj, hne]
  have hbd_eq : ∀ (ph : Fin (n + m) → ℝ) (c : ℂ),
      (∀ q, IsCliffordPhase (ph q)) →
      (∀ q, IsOddHalfPiMultiple (ph q) ↔ A q q = 1) →
      (graphStateDiagram n m adj ph Hbd c).boundaryWebSubspace = D.boundaryWebSubspace := by
    intro ph c hph_cl hph_diag
    let G := graphStateDiagram n m adj ph Hbd c
    have hGC : G.IsClifford := isClifford_graphStateDiagram adj ph Hbd c hph_cl
    have hgen_mem : ∀ p : Fin (n + m),
        swapH (fun q ↦ Hbd (finSumFinEquiv q))
          (fun q ↦ (if finSumFinEquiv q = p then 1 else 0, A p (finSumFinEquiv q))) ∈
          D.boundaryWebSubspace := by
      intro p
      obtain ⟨v, hv, hvEq⟩ := hA_mem p
      have hEq : v = swapH (fun q ↦ Hbd (finSumFinEquiv q))
          (fun q ↦ (if finSumFinEquiv q = p then 1 else 0, A p (finSumFinEquiv q))) := by
        funext q
        have hq := congrFun hvEq (finSumFinEquiv q)
        rw [swapH_apply] at hq ⊢
        simpa [eL] using hq
      rwa [← hEq]
    let gens : Fin (n + m) → ((Fin n ⊕ Fin m) → ZMod 2 × ZMod 2) := fun p ↦
      swapH (fun q ↦ Hbd (finSumFinEquiv q))
        (fun q ↦ (if finSumFinEquiv q = p then 1 else 0, A p (finSumFinEquiv q)))
    have hli : LinearIndependent (ZMod 2) gens := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum p
      have h1 := congrArg (swapH (fun q ↦ Hbd (finSumFinEquiv q))) hsum
      rw [map_sum, map_zero] at h1
      have h2 := congrArg Prod.fst (congrFun h1 (finSumFinEquiv.symm p))
      simp only [Finset.sum_apply, Pi.smul_apply, map_smul, swapH_swapH, gens,
        Prod.fst_sum, Prod.smul_fst, smul_eq_mul, Equiv.apply_symm_apply] at h2
      simpa using h2
    have hspan_le_D : Submodule.span (ZMod 2) (Set.range gens) ≤ D.boundaryWebSubspace := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact hgen_mem p
    have hspan_le_G : Submodule.span (ZMod 2) (Set.range gens) ≤ G.boundaryWebSubspace := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      obtain ⟨w, hw, hbw⟩ :=
        pauliWeb_graphStateDiagram adj hadj_symm hadj_irrefl A hA_off ph hph_cl hph_diag Hbd c p
      exact (G.mem_boundaryWebSubspace_iff _).mpr ⟨w, hw, hbw⟩
    have hfr_span : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range gens)) = n + m := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hspan_eq_D : Submodule.span (ZMod 2) (Set.range gens) = D.boundaryWebSubspace :=
      Submodule.eq_of_le_of_finrank_eq hspan_le_D
        (by rw [hfr_span, D.finrank_boundaryWebSubspace hC])
    have hspan_eq_G : Submodule.span (ZMod 2) (Set.range gens) = G.boundaryWebSubspace :=
      Submodule.eq_of_le_of_finrank_eq hspan_le_G
        (by rw [hfr_span, G.finrank_boundaryWebSubspace hGC])
    exact hspan_eq_G.symm.trans hspan_eq_D
  by_cases hD0 : D.eval = 0
  · let ph0 : Fin (n + m) → ℝ := fun q ↦ if A q q = 1 then Real.pi / 2 else 0
    have hph0_cl : ∀ q, IsCliffordPhase (ph0 q) := fun q ↦ by
      dsimp only [ph0]; split_ifs
      · exact (isCliffordPhase_iff _).mpr (.inr isOddHalfPiMultiple_pi_div_two)
      · exact isCliffordPhase_zero
    have hph0_diag : ∀ q, IsOddHalfPiMultiple (ph0 q) ↔ A q q = 1 := fun q ↦ by
      dsimp only [ph0]; split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ isOddHalfPiMultiple_pi_div_two⟩
      · exact ⟨fun hodd ↦ (not_isPiMultiple_and_isOddHalfPiMultiple 0
          ⟨isPiMultiple_zero, hodd⟩).elim, fun h1 ↦ (h h1).elim⟩
    refine ⟨adj, ph0, Hbd, 0, hadj_symm, hadj_irrefl, hph0_cl, ?_,
      hbd_eq ph0 0 hph0_cl hph0_diag⟩
    rw [hD0]
    ext y x
    rw [ZXDiagram.eval_apply, Matrix.zero_apply]
    change (0 : ℂ) * _ = 0
    exact zero_mul _
  · let HL := hadamardLayer (fun j : Fin m ↦ Hbd (finSumFinEquiv (.inr j)))
    let HR := hadamardLayer (fun i : Fin n ↦ Hbd (finSumFinEquiv (.inl i)))
    have hHL : HL * HL = 1 := hadamardLayer_mul_self _
    have hHR : HR * HR = 1 := hadamardLayer_mul_self _
    let M : Matrix (Fin m → ZMod 2) (Fin n → ZMod 2) ℂ := HL * D.eval * HR
    have hD_from_M : D.eval = HL * M * HR := by
      dsimp only [M]
      calc
        D.eval = (HL * HL) * D.eval * (HR * HR) := by
          rw [hHL, hHR, Matrix.one_mul, Matrix.mul_one]
        _ = HL * (HL * D.eval * HR) * HR := by simp only [Matrix.mul_assoc]
    let g_vec : Fin (n + m) → (Fin n ⊕ Fin m) → ZMod 2 × ZMod 2 :=
      fun p q ↦ (if finSumFinEquiv q = p then 1 else 0, A p (finSumFinEquiv q))
    have hM_stab : ∀ p : Fin (n + m),
        ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
          M = σ • ((PauliOp.ofLocalFactors 0 (fun j ↦ g_vec p (.inr j))).toMatrix * M *
            (PauliOp.ofLocalFactors 0 (fun i ↦ g_vec p (.inl i))).toMatrix) := by
      intro p
      obtain ⟨v, hv, hvEq⟩ := hA_mem p
      have hv_eq : v = swapH (fun q ↦ Hbd (finSumFinEquiv q)) (g_vec p) := by
        funext q
        have hq := congrFun hvEq (finSumFinEquiv q)
        rw [swapH_apply] at hq ⊢
        simpa [eL, g_vec] using hq
      obtain ⟨wD, hwD, hbwD⟩ := (D.mem_boundaryWebSubspace_iff v).mp hv
      obtain ⟨s, hs, hstD⟩ := D.pauliWeb_stabilizes_eval_sign hwD
      rw [D.inputPauli_eq_ofLocalFactors_boundary, D.outputPauli_eq_ofLocalFactors_boundary,
        hbwD] at hstD
      have hstM := conj_hadamardLayer_stabilizes Hbd hs hstD
      rw [hv_eq, swapH_swapH] at hstM
      exact hstM
    choose σ hσ_sign hσ_eq using hM_stab
    let phS (s : Fin (n + m) → ZMod 2) (q : Fin (n + m)) : ℝ :=
      (if A q q = 1 then Real.pi / 2 else 0) + (if s q = 1 then Real.pi else 0)
    have hphS_cl : ∀ s q, IsCliffordPhase (phS s q) := fun s q ↦ by
      dsimp only [phS]
      have h2 : IsCliffordPhase (if s q = 1 then Real.pi else 0) := by
        split_ifs
        · exact (isCliffordPhase_iff _).mpr (.inl isPiMultiple_pi)
        · exact isCliffordPhase_zero
      rw [isCliffordPhase_add_of_right h2]
      split_ifs
      · exact (isCliffordPhase_iff _).mpr (.inr isOddHalfPiMultiple_pi_div_two)
      · exact isCliffordPhase_zero
    have hphS_diag : ∀ s q, IsOddHalfPiMultiple (phS s q) ↔ A q q = 1 := fun s q ↦ by
      dsimp only [phS]
      have hpi : IsPiMultiple (if s q = 1 then Real.pi else 0) := by
        split_ifs
        · exact isPiMultiple_pi
        · exact isPiMultiple_zero
      constructor
      · intro hodd
        by_contra hne
        have h0 : (if A q q = 1 then Real.pi / 2 else 0) = 0 := by simp [hne]
        rw [h0, zero_add] at hodd
        exact not_isPiMultiple_and_isOddHalfPiMultiple _ ⟨hpi, hodd⟩
      · intro h1
        rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
        obtain ⟨k, hk⟩ := (isPiMultiple_iff _).mp hpi
        exact (isOddHalfPiMultiple_iff _).mpr ⟨k, by rw [hk]; ring⟩
    have hG_stab : ∀ (s : Fin (n + m) → ZMod 2) (p : Fin (n + m)),
        ∃ τ : ℂ, (τ = 1 ∨ τ = -1) ∧
          (graphStateDiagram n m adj (phS s) (fun _ ↦ false) 1).eval =
            τ • ((PauliOp.ofLocalFactors 0 (fun j ↦ g_vec p (.inr j))).toMatrix *
              (graphStateDiagram n m adj (phS s) (fun _ ↦ false) 1).eval *
              (PauliOp.ofLocalFactors 0 (fun i ↦ g_vec p (.inl i))).toMatrix) := by
      intro s p
      let Gtmp := graphStateDiagram n m adj (phS s) (fun _ ↦ false) 1
      obtain ⟨w, hw, hbw⟩ := pauliWeb_graphStateDiagram adj hadj_symm hadj_irrefl A hA_off
        (phS s) (hphS_cl s) (hphS_diag s) (fun _ ↦ false) 1 p
      obtain ⟨τ, hτ, hEq⟩ := Gtmp.pauliWeb_stabilizes_eval_sign hw
      refine ⟨τ, hτ, ?_⟩
      have hbw' : Gtmp.boundarySymplectic w = g_vec p := by
        rw [hbw]; funext q; rw [swapH_apply]; rfl
      rw [ZXDiagram.inputPauli_eq_ofLocalFactors_boundary,
        ZXDiagram.outputPauli_eq_ofLocalFactors_boundary, hbw'] at hEq
      exact hEq
    choose τ0 hτ0_sign hτ0_eq using hG_stab 0
    let sOpt : Fin (n + m) → ZMod 2 := fun p ↦ if σ p = τ0 p then 0 else 1
    let G0 := graphStateDiagram n m adj (phS 0) (fun _ ↦ false) 1
    let Gs := graphStateDiagram n m adj (phS sOpt) (fun _ ↦ false) 1
    have hGs_eq : ∀ p : Fin (n + m),
        Gs.eval = σ p •
          ((PauliOp.ofLocalFactors 0 (fun j ↦ g_vec p (.inr j))).toMatrix * Gs.eval *
            (PauliOp.ofLocalFactors 0 (fun i ↦ g_vec p (.inl i))).toMatrix) := by
      intro p
      obtain ⟨τs, hτs_sign, hτs_eq⟩ := hG_stab sOpt p
      suffices hEqSign : τs = σ p by rwa [← hEqSign]
      obtain ⟨u0, hu0_ne, hu0⟩ := entry_pauli_mul_eq_flip p (g_vec p) (fun _ ↦ rfl)
        (0 : Fin m → ZMod 2) (0 : Fin n → ZMod 2)
      have h00_eq : ∀ s : Fin (n + m) → ZMod 2,
          (graphStateDiagram n m adj (phS s) (fun _ ↦ false) 1).eval 0 0 =
            (Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj) := fun s ↦ by
        rw [eval_graphStateDiagram_noH]
        have h1 : ∀ q : Fin (n + m), (finSumFinEquiv.symm q).elim (0 : Fin n → ZMod 2)
            (0 : Fin m → ZMod 2) = 0 := fun q ↦ by cases finSumFinEquiv.symm q <;> rfl
        simp [h1]
      have hflip_eq : ∀ s : Fin (n + m) → ZMod 2,
          (graphStateDiagram n m adj (phS s) (fun _ ↦ false) 1).eval (flipOut p 0) (flipIn p 0) =
            (Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj) *
              Complex.exp (Complex.I * (phS s p : ℂ)) := fun s ↦ by
        rw [eval_graphStateDiagram_noH]
        have hbit : ∀ q : Fin (n + m),
            (finSumFinEquiv.symm q).elim (flipIn p 0) (flipOut p 0) =
              if q = p then 1 else 0 := fun q ↦ by
          cases hq : finSumFinEquiv.symm q with
          | inl i =>
            have hEq : finSumFinEquiv (.inl i) = q := by rw [← hq, Equiv.apply_symm_apply]
            simp [flipIn, hEq]
          | inr j =>
            have hEq : finSumFinEquiv (.inr j) = q := by rw [← hq, Equiv.apply_symm_apply]
            simp [flipOut, hEq]
        simp_rw [hbit]
        have hprod1 : (∏ q : Fin (n + m),
            Complex.exp (Complex.I * (phS s q : ℂ)) ^ (if q = p then (1 : ZMod 2) else 0).val) =
            Complex.exp (Complex.I * (phS s p : ℂ)) := by
          rw [Finset.prod_eq_single p]
          · simp [ZMod.val_one]
          · intro q _ hne; simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hprod2 : (∏ e : GraphEdge (n + m) adj,
            (-1 : ℂ) ^ ((if e.1.1 = p then (1 : ZMod 2) else 0) *
              (if e.1.2 = p then (1 : ZMod 2) else 0)).val) = 1 := by
          refine Finset.prod_eq_one fun e _ ↦ ?_
          by_cases h1 : e.1.1 = p
          · have h2 : e.1.2 ≠ p := fun h2 ↦ by
              have hlt := e.2.1; rw [h1, h2] at hlt; exact lt_irrefl p hlt
            simp [h1, h2]
          · simp [h1]
        rw [hprod1, hprod2, one_mul, mul_one]
      have hG0_00 := congrFun (congrFun (hτ0_eq p) 0) 0
      have hGs_00 := congrFun (congrFun hτs_eq 0) 0
      simp only [Matrix.smul_apply, smul_eq_mul] at hG0_00 hGs_00
      rw [hu0 G0.eval, h00_eq 0, hflip_eq 0] at hG0_00
      rw [hu0 Gs.eval, h00_eq sOpt, hflip_eq sOpt] at hGs_00
      have hexp_ratio : Complex.exp (Complex.I * (phS sOpt p : ℂ)) =
          (if sOpt p = 1 then (-1 : ℂ) else 1) * Complex.exp (Complex.I * (phS 0 p : ℂ)) := by
        dsimp only [phS]
        have h0p : (0 : Fin (n + m) → ZMod 2) p ≠ 1 := by simp
        simp only [h0p, ↓reduceIte, add_zero]
        by_cases hs1 : sOpt p = 1
        · simp only [hs1, ↓reduceIte]
          push_cast
          rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
          ring
        · simp [hs1]
      rw [hexp_ratio] at hGs_00
      have hfac_ne : u0 * ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj) *
          Complex.exp (Complex.I * (phS 0 p : ℂ))) ≠ 0 :=
        mul_ne_zero hu0_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))))
          (Complex.exp_ne_zero _))
      have hEqProd : τs * (if sOpt p = 1 then (-1 : ℂ) else 1) = τ0 p := by
        apply mul_right_cancel₀ hfac_ne
        calc
          τs * (if sOpt p = 1 then (-1 : ℂ) else 1) *
              (u0 * ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj) *
                Complex.exp (Complex.I * (phS 0 p : ℂ))))
            = τs * (u0 * ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj) *
                ((if sOpt p = 1 then (-1 : ℂ) else 1) *
                  Complex.exp (Complex.I * (phS 0 p : ℂ))))) := by ring
          _ = (Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj) := hGs_00.symm
          _ = τ0 p * (u0 * ((Real.sqrt 2 : ℂ)⁻¹ ^ Fintype.card (GraphEdge (n + m) adj) *
                Complex.exp (Complex.I * (phS 0 p : ℂ)))) := hG0_00
      dsimp only [sOpt] at hEqProd
      by_cases hst : σ p = τ0 p
      · simp only [hst, ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide, mul_one] at hEqProd
        exact hEqProd.trans hst.symm
      · simp only [hst, ↓reduceIte] at hEqProd
        rcases hσ_sign p with hσ1 | hσ1 <;> rcases hτ0_sign p with hτ1 | hτ1
        · exact (hst (hσ1.trans hτ1.symm)).elim
        · rw [hσ1]; rw [hτ1] at hEqProd; linear_combination -hEqProd
        · rw [hσ1]; rw [hτ1] at hEqProd; linear_combination -hEqProd
        · exact (hst (hσ1.trans hτ1.symm)).elim
    let r0 : ℂ := M 0 0 / Gs.eval 0 0
    have hstep : ∀ (p : Fin (n + m)) (y : Fin m → ZMod 2) (x : Fin n → ZMod 2),
        M y x / Gs.eval y x =
          M (flipOut p y) (flipIn p x) / Gs.eval (flipOut p y) (flipIn p x) := by
      intro p y x
      obtain ⟨u, _, hu⟩ := entry_pauli_mul_eq_flip p (g_vec p) (fun _ ↦ rfl) y x
      have hMyx := congrFun (congrFun (hσ_eq p) y) x
      have hGyx := congrFun (congrFun (hGs_eq p) y) x
      simp only [Matrix.smul_apply, smul_eq_mul] at hMyx hGyx
      rw [hu M] at hMyx; rw [hu Gs.eval] at hGyx
      have hG1 : Gs.eval y x ≠ 0 := eval_graphStateDiagram_noH_ne_zero adj (phS sOpt) y x
      have hG2 : Gs.eval (flipOut p y) (flipIn p x) ≠ 0 :=
        eval_graphStateDiagram_noH_ne_zero adj (phS sOpt) _ _
      rw [div_eq_div_iff hG1 hG2, hMyx, hGyx]
      ring
    have hconst : ∀ (y : Fin m → ZMod 2) (x : Fin n → ZMod 2), M y x / Gs.eval y x = r0 := by
      let wt (y : Fin m → ZMod 2) (x : Fin n → ZMod 2) : ℕ :=
        (Finset.univ.filter fun q : Fin (n + m) ↦ (finSumFinEquiv.symm q).elim x y ≠ 0).card
      suffices hall : ∀ k : ℕ, ∀ (y : Fin m → ZMod 2) (x : Fin n → ZMod 2),
          wt y x = k → M y x / Gs.eval y x = r0 from
        fun y x ↦ hall (wt y x) y x rfl
      intro k
      induction k with
      | zero =>
        intro y x hwt
        dsimp only [wt] at hwt
        have h0 : ∀ q : Fin (n + m), (finSumFinEquiv.symm q).elim x y = 0 := by
          intro q; by_contra hne
          have hmem : q ∈ Finset.univ.filter (fun q : Fin (n + m) ↦
              (finSumFinEquiv.symm q).elim x y ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hpos := Finset.card_pos.mpr ⟨q, hmem⟩
          omega
        have hx0 : x = 0 := funext fun i ↦ by
          simpa using h0 (finSumFinEquiv (.inl i))
        have hy0 : y = 0 := funext fun j ↦ by
          simpa using h0 (finSumFinEquiv (.inr j))
        rw [hx0, hy0]
      | succ k ih =>
        intro y x hwt
        have hpos : 0 < wt y x := by omega
        obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
        have hp_ne : (finSumFinEquiv.symm p).elim x y ≠ 0 := (Finset.mem_filter.mp hp).2
        have hp_one : (finSumFinEquiv.symm p).elim x y = 1 := by
          rcases zmod2_cases ((finSumFinEquiv.symm p).elim x y) with h | h
          · exact (hp_ne h).elim
          · exact h
        have hfilt_eq : (Finset.univ.filter fun q : Fin (n + m) ↦
            (finSumFinEquiv.symm q).elim (flipIn p x) (flipOut p y) ≠ 0) =
            (Finset.univ.filter fun q : Fin (n + m) ↦
              (finSumFinEquiv.symm q).elim x y ≠ 0).erase p := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          have hqbit : (finSumFinEquiv.symm q).elim (flipIn p x) (flipOut p y) =
              (finSumFinEquiv.symm q).elim x y + if q = p then 1 else 0 := by
            cases hq : finSumFinEquiv.symm q with
            | inl i =>
              have hEq : finSumFinEquiv (.inl i) = q := by rw [← hq, Equiv.apply_symm_apply]
              simp [flipIn, hEq]
            | inr j =>
              have hEq : finSumFinEquiv (.inr j) = q := by rw [← hq, Equiv.apply_symm_apply]
              simp [flipOut, hEq]
          rw [hqbit]
          by_cases hqp : q = p
          · subst hqp; simp [hp_one, zmod2_add_self]
          · simp [hqp]
        have hwt' : wt (flipOut p y) (flipIn p x) = k := by
          dsimp only [wt] at hwt ⊢
          rw [hfilt_eq, Finset.card_erase_of_mem hp]
          omega
        rw [hstep p y x]
        exact ih (flipOut p y) (flipIn p x) hwt'
    have hM_eq : M = r0 • Gs.eval := by
      ext y x
      rw [Matrix.smul_apply, smul_eq_mul, ← hconst y x]
      exact (div_mul_cancel₀ _ (eval_graphStateDiagram_noH_ne_zero adj (phS sOpt) y x)).symm
    have hGs_scale : (graphStateDiagram n m adj (phS sOpt) (fun _ ↦ false) r0).eval =
        r0 • Gs.eval := by
      ext y x
      rw [Matrix.smul_apply, smul_eq_mul, eval_graphStateDiagram_noH, eval_graphStateDiagram_noH]
      ring
    refine ⟨adj, phS sOpt, Hbd, r0, hadj_symm, hadj_irrefl, hphS_cl sOpt, ?_,
      hbd_eq (phS sOpt) r0 (hphS_cl sOpt) (hphS_diag sOpt)⟩
    rw [eval_graphStateDiagram_eq_hadamardLayer, hGs_scale, ← hM_eq, ← hD_from_M]

end CliffordNormalForm

end Papers.arxiv_2603_09580
