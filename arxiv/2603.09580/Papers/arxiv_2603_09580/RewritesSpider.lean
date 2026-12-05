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

public import Papers.arxiv_2603_09580.RewritesLocal

import Mathlib.Tactic.Ring

/-!
# Local Semiweb Transfers for Spider Fusion `(sp)`

This module establishes the unified restriction (`spiderPair_restrict`) and extension
(`spiderPair_extend`) lemmas for Pauli semiwebs on `spiderPairDiagram` vs `spiderDiagram`, together
with `parityBit_spider_eq_of_const_opp` and `spiderPair_boundaryWebSubspace_eq` (valid even when
`eval = 0`), supporting both Theorem 4.8 (`(sp)` with at least one Clifford spider) and Theorem 4.9
(full spider fusion between non-Clifford spiders).

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.1 and Appendix D.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

universe u

namespace ZXDiagram

variable {n m : ℕ}

private theorem xVec_eq_fst {α : Type*} (w : PauliOp α) (e : α) :
    w.xVec e = (w.symplecticVec e).1 := by
  rw [PauliOp.symplecticVec_apply]

private theorem zVec_eq_snd {α : Type*} (w : PauliOp α) (e : α) :
    w.zVec e = (w.symplecticVec e).2 := by
  rw [PauliOp.symplecticVec_apply]

/-- Unified restriction of any Pauli semiweb on `spiderPairDiagram` (`k > 0`) to `spiderDiagram`.
Gives exact boundary preservation, common opposite-support bit `o`, and the fundamental mod-2
sum identity `∑_{bd} same = ∑_{adj(F)} same + ∑_{adj(T)} same`. -/
theorem spiderPair_restrict (col : SpiderColor) (p₁ q₁ p₂ q₂ k : ℕ) (hk : 0 < k) (α β : ℝ)
    {w₁ : PauliOp (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).Wire}
    (hsw₁ : (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).IsPauliSemiweb w₁) :
    ∃ (w₂ : PauliOp (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).Wire) (o : ZMod 2),
      (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).IsPauliSemiweb w₂ ∧
      (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).boundarySymplectic w₂ =
        (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).boundarySymplectic w₁ ∧
      (∀ e : (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).Wire, col.oppBit w₁ e = o) ∧
      (∀ e : (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).Wire, col.oppBit w₂ e = o) ∧
      (∑ e ∈ (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).adjWires (), col.sameBit w₂ e) =
        (∑ e ∈ (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).adjWires false, col.sameBit w₁ e) +
        (∑ e ∈ (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).adjWires true, col.sameBit w₁ e) := by
  let A := spiderPairDiagram col p₁ q₁ p₂ q₂ k α β
  let B := spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)
  let νF : A.Node := false; let νT : A.Node := true; let νB : B.Node := ()
  have hspF : A.IsSpider νF :=
    (A.isSpider_iff νF).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hspT : A.IsSpider νT :=
    (A.isSpider_iff νT).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hAONF := (A.condAllOrNothing_iff w₁).mp ((A.isPauliSemiweb_iff_conds w₁).mp hsw₁).2 νF hspF
  have hAONT := (A.condAllOrNothing_iff w₁).mp ((A.isPauliSemiweb_iff_conds w₁).mp hsw₁).2 νT hspT
  have hopp_eq : ∀ b : A.Node, ∀ e, A.hasOppSupport b w₁ e ↔ col.oppBit w₁ e = 1 := fun b e ↦ by
    cases col with
    | Z =>
      have ht : A.nodeType b = .Z := rfl
      rw [A.hasOppSupport_Z ht, hasXSupport_iff_eq_one]; rfl
    | X =>
      have ht : A.nodeType b = .X := rfl
      rw [A.hasOppSupport_X ht, hasZSupport_iff_eq_one]; rfl
  let e0 : A.Wire := .inr (.inr ⟨0, hk⟩)
  let o : ZMod 2 := col.oppBit w₁ e0
  have he0F : e0 ∈ A.adjWires νF := (A.mem_adjWires_iff _ _).mpr trivial
  have he0T : e0 ∈ A.adjWires νT := (A.mem_adjWires_iff _ _).mpr trivial
  have ho_all : ∀ e : A.Wire, col.oppBit w₁ e = o := by
    have hF_all : ∀ e ∈ A.adjWires νF, col.oppBit w₁ e = o := by
      rcases hAONF with hno | hfull
      · have h0 : o = 0 := by
          have := hno e0 he0F; rw [hopp_eq] at this
          rcases zmod2_eq_zero_or_one o with h | h <;> simp_all [o]
        intro e he; have := hno e he; rw [hopp_eq] at this
        rcases zmod2_eq_zero_or_one (col.oppBit w₁ e) with h | h <;> simp_all
      · have h1 : o = 1 := (hopp_eq νF e0).mp (hfull e0 he0F)
        intro e he; exact ((hopp_eq νF e).mp (hfull e he)).trans h1.symm
    have hT_all : ∀ e ∈ A.adjWires νT, col.oppBit w₁ e = o := by
      rcases hAONT with hno | hfull
      · have h0 : o = 0 := by
          have := hno e0 he0T; rw [hopp_eq] at this
          rcases zmod2_eq_zero_or_one o with h | h <;> simp_all [o]
        intro e he; have := hno e he; rw [hopp_eq] at this
        rcases zmod2_eq_zero_or_one (col.oppBit w₁ e) with h | h <;> simp_all
      · have h1 : o = 1 := (hopp_eq νT e0).mp (hfull e0 he0T)
        intro e he; exact ((hopp_eq νT e).mp (hfull e he)).trans h1.symm
    intro e
    cases e with
    | inl s => cases s with
      | inl i => exact hF_all _ ((A.mem_adjWires_iff _ _).mpr trivial)
      | inr i => exact hT_all _ ((A.mem_adjWires_iff _ _).mpr trivial)
    | inr s => cases s with
      | inl s' => cases s' with
        | inl j => exact hF_all _ ((A.mem_adjWires_iff _ _).mpr trivial)
        | inr j => exact hT_all _ ((A.mem_adjWires_iff _ _).mpr trivial)
      | inr r => exact hF_all _ ((A.mem_adjWires_iff _ _).mpr trivial)
  let mapB : B.Wire → A.Wire := fun s ↦ match s with
    | .inl i => .inl (finSumFinEquiv.symm i)
    | .inr j => .inr (.inl (finSumFinEquiv.symm j))
  let w₂ : PauliOp B.Wire := PauliOp.ofLocalFactors 0 (fun s ↦ w₁.symplecticVec (mapB s))
  have hw₂_symp : ∀ s : B.Wire, w₂.symplecticVec s = w₁.symplecticVec (mapB s) :=
    fun s ↦ congrFun (PauliOp.symplecticVec_ofLocalFactors 0
      (fun s : B.Wire ↦ w₁.symplecticVec (mapB s))) s
  have hw₂_opp : ∀ s : B.Wire, col.oppBit w₂ s = o := fun s ↦ by
    cases col with
    | Z =>
      change w₂.xVec s = o
      rw [xVec_eq_fst, hw₂_symp, ← xVec_eq_fst]; exact ho_all (mapB s)
    | X =>
      change w₂.zVec s = o
      rw [zVec_eq_snd, hw₂_symp, ← zVec_eq_snd]; exact ho_all (mapB s)
  have hw₂_same : ∀ s : B.Wire, col.sameBit w₂ s = col.sameBit w₁ (mapB s) := fun s ↦ by
    cases col with
    | Z => change w₂.zVec s = w₁.zVec (mapB s); rw [zVec_eq_snd, hw₂_symp, ← zVec_eq_snd]
    | X => change w₂.xVec s = w₁.xVec (mapB s); rw [xVec_eq_fst, hw₂_symp, ← xVec_eq_fst]
  have hsw₂ : B.IsPauliSemiweb w₂ := by
    rw [B.isPauliSemiweb_iff_conds, B.condH_iff, B.condAllOrNothing_iff]
    refine ⟨(fun h _ _ hh _ _ ↦ by
        have hh' := (B.isHGate_iff h).mp hh; cases col <;> cases hh'),
      fun ν _ ↦ ?_⟩
    have hν : ν = νB := Subsingleton.elim (α := Unit) ν νB
    subst hν
    rcases zmod2_eq_zero_or_one o with ho0 | ho1
    · left; intro e _
      cases col with
      | Z =>
        have ht : B.nodeType νB = .Z := rfl
        rw [B.hasOppSupport_Z ht, hasXSupport_iff_eq_one]
        exact fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) (ho0.symm.trans ((hw₂_opp e).symm.trans h))
      | X =>
        have ht : B.nodeType νB = .X := rfl
        rw [B.hasOppSupport_X ht, hasZSupport_iff_eq_one]
        exact fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) (ho0.symm.trans ((hw₂_opp e).symm.trans h))
    · right; intro e _
      cases col with
      | Z =>
        have ht : B.nodeType νB = .Z := rfl
        rw [B.hasOppSupport_Z ht, hasXSupport_iff_eq_one]; exact (hw₂_opp e).trans ho1
      | X =>
        have ht : B.nodeType νB = .X := rfl
        rw [B.hasOppSupport_X ht, hasZSupport_iff_eq_one]; exact (hw₂_opp e).trans ho1
  let eInA : Fin p₁ ⊕ Fin p₂ → A.Wire := Sum.inl
  let eOutA : Fin q₁ ⊕ Fin q₂ → A.Wire := fun s ↦ .inr (.inl s)
  let eIntA : Fin k → A.Wire := fun r ↦ .inr (.inr r)
  let eB : (Fin (p₁ + p₂) ⊕ Fin (q₁ + q₂)) ≃ B.Wire := Equiv.refl _
  let eF : (Fin p₁ ⊕ Fin q₁ ⊕ Fin k) ≃ A.adjWires νF :=
    { toFun := fun s ↦ match s with
        | .inl i => ⟨eInA (.inl i), (A.mem_adjWires_iff _ _).mpr trivial⟩
        | .inr (.inl j) => ⟨eOutA (.inl j), (A.mem_adjWires_iff _ _).mpr trivial⟩
        | .inr (.inr r) => ⟨eIntA r, (A.mem_adjWires_iff _ _).mpr trivial⟩
      invFun := fun w ↦ match w with
        | ⟨.inl (.inl i), _⟩ => .inl i
        | ⟨.inl (.inr _), hw⟩ => (((A.mem_adjWires_iff _ _).mp hw) : False).elim
        | ⟨.inr (.inl (.inl j)), _⟩ => .inr (.inl j)
        | ⟨.inr (.inl (.inr _)), hw⟩ => (((A.mem_adjWires_iff _ _).mp hw) : False).elim
        | ⟨.inr (.inr r), _⟩ => .inr (.inr r)
      left_inv := fun s ↦ by rcases s with i | j | r <;> rfl
      right_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | inl s => cases s with
          | inl _ => rfl | inr _ => exact (((A.mem_adjWires_iff _ _).mp hw) : False).elim
        | inr s => cases s with
          | inl s' => cases s' with
            | inl _ => rfl | inr _ => exact (((A.mem_adjWires_iff _ _).mp hw) : False).elim
          | inr _ => rfl }
  let eT : (Fin p₂ ⊕ Fin q₂ ⊕ Fin k) ≃ A.adjWires νT :=
    { toFun := fun s ↦ match s with
        | .inl i => ⟨eInA (.inr i), (A.mem_adjWires_iff _ _).mpr trivial⟩
        | .inr (.inl j) => ⟨eOutA (.inr j), (A.mem_adjWires_iff _ _).mpr trivial⟩
        | .inr (.inr r) => ⟨eIntA r, (A.mem_adjWires_iff _ _).mpr trivial⟩
      invFun := fun w ↦ match w with
        | ⟨.inl (.inl _), hw⟩ => (((A.mem_adjWires_iff _ _).mp hw) : False).elim
        | ⟨.inl (.inr i), _⟩ => .inl i
        | ⟨.inr (.inl (.inl _)), hw⟩ => (((A.mem_adjWires_iff _ _).mp hw) : False).elim
        | ⟨.inr (.inl (.inr j)), _⟩ => .inr (.inl j)
        | ⟨.inr (.inr r), _⟩ => .inr (.inr r)
      left_inv := fun s ↦ by rcases s with i | j | r <;> rfl
      right_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | inl s => cases s with
          | inl _ => exact (((A.mem_adjWires_iff _ _).mp hw) : False).elim | inr _ => rfl
        | inr s => cases s with
          | inl s' => cases s' with
            | inl _ => exact (((A.mem_adjWires_iff _ _).mp hw) : False).elim | inr _ => rfl
          | inr _ => rfl }
  have hsumF : (∑ e ∈ A.adjWires νF, col.sameBit w₁ e) =
      (∑ i : Fin p₁, col.sameBit w₁ (eInA (.inl i))) +
      (∑ j : Fin q₁, col.sameBit w₁ (eOutA (.inl j))) +
      (∑ r : Fin k, col.sameBit w₁ (eIntA r)) := by
    rw [← Finset.sum_coe_sort, ← Equiv.sum_comp eF]
    simp only [Fintype.sum_sum_type, eF, Equiv.coe_fn_mk]; ring
  have hsumT : (∑ e ∈ A.adjWires νT, col.sameBit w₁ e) =
      (∑ i : Fin p₂, col.sameBit w₁ (eInA (.inr i))) +
      (∑ j : Fin q₂, col.sameBit w₁ (eOutA (.inr j))) +
      (∑ r : Fin k, col.sameBit w₁ (eIntA r)) := by
    rw [← Finset.sum_coe_sort, ← Equiv.sum_comp eT]
    simp only [Fintype.sum_sum_type, eT, Equiv.coe_fn_mk]; ring
  have hsumB : (∑ e ∈ B.adjWires νB, col.sameBit w₂ e) =
      (∑ i : Fin p₁, col.sameBit w₁ (eInA (.inl i))) +
      (∑ i : Fin p₂, col.sameBit w₁ (eInA (.inr i))) +
      (∑ j : Fin q₁, col.sameBit w₁ (eOutA (.inl j))) +
      (∑ j : Fin q₂, col.sameBit w₁ (eOutA (.inr j))) := by
    rw [spiderDiagram_adjWires]
    have h1 : (∑ e : B.Wire, col.sameBit w₂ e) =
        (∑ i : Fin (p₁ + p₂), col.sameBit w₁ (eInA (finSumFinEquiv.symm i))) +
        (∑ j : Fin (q₁ + q₂), col.sameBit w₁ (eOutA (finSumFinEquiv.symm j))) := by
      rw [← Equiv.sum_comp eB, Fintype.sum_sum_type]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ hw₂_same _
    rw [h1, ← Equiv.sum_comp finSumFinEquiv, ← Equiv.sum_comp finSumFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]; ring
  have hsum_eq : (∑ e ∈ B.adjWires νB, col.sameBit w₂ e) =
      (∑ e ∈ A.adjWires νF, col.sameBit w₁ e) + (∑ e ∈ A.adjWires νT, col.sameBit w₁ e) := by
    rw [hsumB, hsumF, hsumT]
    set S := ∑ r : Fin k, col.sameBit w₁ (eIntA r)
    have hS : S + S = 0 := zmod2_add_self S
    calc _ = (∑ i : Fin p₁, col.sameBit w₁ (eInA (.inl i))) +
          (∑ i : Fin p₂, col.sameBit w₁ (eInA (.inr i))) +
          (∑ j : Fin q₁, col.sameBit w₁ (eOutA (.inl j))) +
          (∑ j : Fin q₂, col.sameBit w₁ (eOutA (.inr j))) + (S + S) := by rw [hS, add_zero]
      _ = _ := by ring
  refine ⟨w₂, o, hsw₂, ?_, ho_all, hw₂_opp, hsum_eq⟩
  funext s; cases s with
  | inl i =>
    rw [B.boundarySymplectic_inl, A.boundarySymplectic_inl]
    exact hw₂_symp (B.inputs i)
  | inr j =>
    rw [B.boundarySymplectic_inr, A.boundarySymplectic_inr]
    exact hw₂_symp (B.outputs j)

/-- Unified extension of any Pauli semiweb `w₂` on `spiderDiagram` to `spiderPairDiagram` (`k > 0`)
with tunable parity `flip : ZMod 2` at `true`: gives `∑_{adj(T)} same = flip` and
`∑_{adj(F)} same = ∑_{bd(B)} same + flip`. -/
theorem spiderPair_extend (col : SpiderColor) (p₁ q₁ p₂ q₂ k : ℕ) (hk : 0 < k) (α β : ℝ)
    {w₂ : PauliOp (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).Wire}
    (hsw₂ : (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).IsPauliSemiweb w₂)
    (flip : ZMod 2) :
    ∃ (w₁ : PauliOp (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).Wire) (o : ZMod 2),
      (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).IsPauliSemiweb w₁ ∧
      (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).boundarySymplectic w₁ =
        (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).boundarySymplectic w₂ ∧
      (∀ e : (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).Wire, col.oppBit w₂ e = o) ∧
      (∀ e : (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).Wire, col.oppBit w₁ e = o) ∧
      (∑ e ∈ (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).adjWires true, col.sameBit w₁ e) = flip ∧
      (∑ e ∈ (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).adjWires false, col.sameBit w₁ e) =
        (∑ e ∈ (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).adjWires (), col.sameBit w₂ e) +
          flip := by
  classical
  let A := spiderPairDiagram col p₁ q₁ p₂ q₂ k α β
  let B := spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)
  let νF : A.Node := false; let νT : A.Node := true; let νB : B.Node := ()
  have hspB : B.IsSpider νB :=
    (B.isSpider_iff νB).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hAONB := (B.condAllOrNothing_iff w₂).mp ((B.isPauliSemiweb_iff_conds w₂).mp hsw₂).2 νB hspB
  have hoppB : ∀ e : B.Wire, B.hasOppSupport νB w₂ e ↔ col.oppBit w₂ e = 1 := fun e ↦ by
    cases col with
    | Z =>
      have ht : B.nodeType νB = .Z := rfl
      rw [B.hasOppSupport_Z ht, hasXSupport_iff_eq_one]; rfl
    | X =>
      have ht : B.nodeType νB = .X := rfl
      rw [B.hasOppSupport_X ht, hasZSupport_iff_eq_one]; rfl
  let o : ZMod 2 := if ∃ e : B.Wire, col.oppBit w₂ e = 1 then 1 else 0
  have hoB : ∀ e : B.Wire, col.oppBit w₂ e = o := by
    intro e
    rcases hAONB with hno | hfull
    · have h0 : ∀ e' : B.Wire, col.oppBit w₂ e' = 0 := fun e' ↦ by
        have := hno e' (by rw [spiderDiagram_adjWires]; exact Finset.mem_univ _)
        rw [hoppB] at this
        rcases zmod2_eq_zero_or_one (col.oppBit w₂ e') with h | h <;> simp_all
      have hnex : ¬ ∃ e' : B.Wire, col.oppBit w₂ e' = 1 := fun ⟨e', he'⟩ ↦
        (by decide : (0 : ZMod 2) ≠ 1) ((h0 e').symm.trans he')
      simp [o, hnex, h0 e]
    · have h1 : ∀ e' : B.Wire, col.oppBit w₂ e' = 1 := fun e' ↦
        (hoppB e').mp (hfull e' (by rw [spiderDiagram_adjWires]; exact Finset.mem_univ _))
      have hex : ∃ e' : B.Wire, col.oppBit w₂ e' = 1 := ⟨e, h1 e⟩
      simp [o, hex, h1 e]
  let eInA : Fin p₁ ⊕ Fin p₂ → A.Wire := Sum.inl
  let eOutA : Fin q₁ ⊕ Fin q₂ → A.Wire := fun s ↦ .inr (.inl s)
  let eIntA : Fin k → A.Wire := fun r ↦ .inr (.inr r)
  let eInB : Fin (p₁ + p₂) → B.Wire := Sum.inl
  let eOutB : Fin (q₁ + q₂) → B.Wire := Sum.inr
  let sT : ZMod 2 :=
    (∑ i : Fin p₂, col.sameBit w₂ (eInB (finSumFinEquiv (.inr i)))) +
    (∑ j : Fin q₂, col.sameBit w₂ (eOutB (finSumFinEquiv (.inr j))))
  let r₀ : Fin k := ⟨0, hk⟩
  let vecA : A.Wire → ZMod 2 × ZMod 2 := fun e ↦
    match e with
    | .inl s => w₂.symplecticVec (eInB (finSumFinEquiv s))
    | .inr (.inl s) => w₂.symplecticVec (eOutB (finSumFinEquiv s))
    | .inr (.inr r) => col.mkSymp (if r = r₀ then sT + flip else 0) o
  let w₁ : PauliOp A.Wire := PauliOp.ofLocalFactors 0 vecA
  have hw₁_symp : ∀ e : A.Wire, w₁.symplecticVec e = vecA e :=
    fun e ↦ congrFun (PauliOp.symplecticVec_ofLocalFactors 0 vecA) e
  have hw₁_inl : ∀ s : Fin p₁ ⊕ Fin p₂,
      w₁.symplecticVec (eInA s) = w₂.symplecticVec (eInB (finSumFinEquiv s)) :=
    fun s ↦ hw₁_symp (eInA s)
  have hw₁_out : ∀ s : Fin q₁ ⊕ Fin q₂,
      w₁.symplecticVec (eOutA s) = w₂.symplecticVec (eOutB (finSumFinEquiv s)) :=
    fun s ↦ hw₁_symp (eOutA s)
  have hw₁_int : ∀ r : Fin k,
      w₁.symplecticVec (eIntA r) = col.mkSymp (if r = r₀ then sT + flip else 0) o :=
    fun r ↦ hw₁_symp (eIntA r)
  have hoA : ∀ e : A.Wire, col.oppBit w₁ e = o := fun e ↦ by
    cases e with
    | inl s =>
      cases col with
      | Z =>
        change w₁.xVec (eInA s) = o
        rw [xVec_eq_fst, hw₁_inl, ← xVec_eq_fst]; exact hoB _
      | X =>
        change w₁.zVec (eInA s) = o
        rw [zVec_eq_snd, hw₁_inl, ← zVec_eq_snd]; exact hoB _
    | inr s => cases s with
      | inl s' =>
        cases col with
        | Z =>
          change w₁.xVec (eOutA s') = o
          rw [xVec_eq_fst, hw₁_out, ← xVec_eq_fst]; exact hoB _
        | X =>
          change w₁.zVec (eOutA s') = o
          rw [zVec_eq_snd, hw₁_out, ← zVec_eq_snd]; exact hoB _
      | inr r =>
        cases col with
        | Z => change w₁.xVec (eIntA r) = o; rw [xVec_eq_fst, hw₁_int]; rfl
        | X => change w₁.zVec (eIntA r) = o; rw [zVec_eq_snd, hw₁_int]; rfl
  have hsw₁ : A.IsPauliSemiweb w₁ := by
    rw [A.isPauliSemiweb_iff_conds, A.condH_iff, A.condAllOrNothing_iff]
    refine ⟨(fun h _ _ hh _ _ ↦ by
        have hh' := (A.isHGate_iff h).mp hh; cases col <;> cases hh'),
      fun ν _ ↦ ?_⟩
    rcases zmod2_eq_zero_or_one o with ho0 | ho1
    · left; intro e _
      cases col with
      | Z =>
        have ht : A.nodeType ν = .Z := rfl
        rw [A.hasOppSupport_Z ht, hasXSupport_iff_eq_one]
        exact fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) (ho0.symm.trans ((hoA e).symm.trans h))
      | X =>
        have ht : A.nodeType ν = .X := rfl
        rw [A.hasOppSupport_X ht, hasZSupport_iff_eq_one]
        exact fun h ↦ (by decide : (0 : ZMod 2) ≠ 1) (ho0.symm.trans ((hoA e).symm.trans h))
    · right; intro e _
      cases col with
      | Z =>
        have ht : A.nodeType ν = .Z := rfl
        rw [A.hasOppSupport_Z ht, hasXSupport_iff_eq_one]; exact (hoA e).trans ho1
      | X =>
        have ht : A.nodeType ν = .X := rfl
        rw [A.hasOppSupport_X ht, hasZSupport_iff_eq_one]; exact (hoA e).trans ho1
  have hbd : A.boundarySymplectic w₁ = B.boundarySymplectic w₂ := by
    funext s; cases s with
    | inl i =>
      rw [A.boundarySymplectic_inl, B.boundarySymplectic_inl]
      have hAi : A.inputs i = eInA (finSumFinEquiv.symm i) := rfl
      have hBi : B.inputs i = eInB i := rfl
      rw [hBi, hAi, hw₁_inl, Equiv.apply_symm_apply]
    | inr j =>
      rw [A.boundarySymplectic_inr, B.boundarySymplectic_inr]
      have hAo : A.outputs j = eOutA (finSumFinEquiv.symm j) := rfl
      have hBo : B.outputs j = eOutB j := rfl
      rw [hBo, hAo, hw₁_out, Equiv.apply_symm_apply]
  have hsame_int : ∀ r : Fin k, col.sameBit w₁ (eIntA r) =
      if r = r₀ then sT + flip else 0 := fun r ↦ by
    cases col with
    | Z => change w₁.zVec (eIntA r) = _; rw [zVec_eq_snd, hw₁_int]; rfl
    | X => change w₁.xVec (eIntA r) = _; rw [xVec_eq_fst, hw₁_int]; rfl
  have hsame_inl : ∀ s : Fin p₁ ⊕ Fin p₂,
      col.sameBit w₁ (eInA s) = col.sameBit w₂ (eInB (finSumFinEquiv s)) := fun s ↦ by
    cases col with
    | Z =>
      change w₁.zVec (eInA s) = w₂.zVec (eInB (finSumFinEquiv s))
      rw [zVec_eq_snd, hw₁_inl, ← zVec_eq_snd]
    | X =>
      change w₁.xVec (eInA s) = w₂.xVec (eInB (finSumFinEquiv s))
      rw [xVec_eq_fst, hw₁_inl, ← xVec_eq_fst]
  have hsame_out : ∀ s : Fin q₁ ⊕ Fin q₂,
      col.sameBit w₁ (eOutA s) = col.sameBit w₂ (eOutB (finSumFinEquiv s)) := fun s ↦ by
    cases col with
    | Z =>
      change w₁.zVec (eOutA s) = w₂.zVec (eOutB (finSumFinEquiv s))
      rw [zVec_eq_snd, hw₁_out, ← zVec_eq_snd]
    | X =>
      change w₁.xVec (eOutA s) = w₂.xVec (eOutB (finSumFinEquiv s))
      rw [xVec_eq_fst, hw₁_out, ← xVec_eq_fst]
  let eT : (Fin p₂ ⊕ Fin q₂ ⊕ Fin k) ≃ A.adjWires νT :=
    { toFun := fun s ↦ match s with
        | .inl i => ⟨eInA (.inr i), (A.mem_adjWires_iff _ _).mpr trivial⟩
        | .inr (.inl j) => ⟨eOutA (.inr j), (A.mem_adjWires_iff _ _).mpr trivial⟩
        | .inr (.inr r) => ⟨eIntA r, (A.mem_adjWires_iff _ _).mpr trivial⟩
      invFun := fun w ↦ match w with
        | ⟨.inl (.inl _), hw⟩ => (((A.mem_adjWires_iff _ _).mp hw) : False).elim
        | ⟨.inl (.inr i), _⟩ => .inl i
        | ⟨.inr (.inl (.inl _)), hw⟩ => (((A.mem_adjWires_iff _ _).mp hw) : False).elim
        | ⟨.inr (.inl (.inr j)), _⟩ => .inr (.inl j)
        | ⟨.inr (.inr r), _⟩ => .inr (.inr r)
      left_inv := fun s ↦ by rcases s with i | j | r <;> rfl
      right_inv := fun ⟨w, hw⟩ ↦ by
        cases w with
        | inl s => cases s with
          | inl _ => exact (((A.mem_adjWires_iff _ _).mp hw) : False).elim | inr _ => rfl
        | inr s => cases s with
          | inl s' => cases s' with
            | inl _ => exact (((A.mem_adjWires_iff _ _).mp hw) : False).elim | inr _ => rfl
          | inr _ => rfl }
  have hsumT : (∑ e ∈ A.adjWires νT, col.sameBit w₁ e) = flip := by
    rw [← Finset.sum_coe_sort, ← Equiv.sum_comp eT]
    simp only [Fintype.sum_sum_type, eT, Equiv.coe_fn_mk, hsame_inl, hsame_out, hsame_int,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hss : sT + sT = 0 := zmod2_add_self sT
    calc _ = (sT + sT) + flip := by dsimp only [sT]; ring
      _ = flip := by rw [hss, zero_add]
  obtain ⟨w₂', _, _, hbd', _, _, hsum_eq⟩ := spiderPair_restrict col p₁ q₁ p₂ q₂ k hk α β hsw₁
  have hw₂'_eq : ∀ s : B.Wire, w₂'.symplecticVec s = w₂.symplecticVec s := fun s ↦ by
    cases s with
    | inl i =>
      have h := congrFun (hbd'.trans hbd) (.inl i)
      rw [B.boundarySymplectic_inl, B.boundarySymplectic_inl] at h
      have hBi : B.inputs i = Sum.inl i := by cases col <;> rfl
      rwa [hBi] at h
    | inr j =>
      have h := congrFun (hbd'.trans hbd) (.inr j)
      rw [B.boundarySymplectic_inr, B.boundarySymplectic_inr] at h
      have hBo : B.outputs j = Sum.inr j := by cases col <;> rfl
      rwa [hBo] at h
  have hsumB_eq : (∑ e ∈ B.adjWires (), col.sameBit w₂' e) =
      (∑ e ∈ B.adjWires (), col.sameBit w₂ e) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases col with
    | Z =>
      change w₂'.zVec e = w₂.zVec e
      rw [zVec_eq_snd, zVec_eq_snd, hw₂'_eq]
    | X =>
      change w₂'.xVec e = w₂.xVec e
      rw [xVec_eq_fst, xVec_eq_fst, hw₂'_eq]
  have hsumF : (∑ e ∈ A.adjWires νF, col.sameBit w₁ e) =
      (∑ e ∈ B.adjWires (), col.sameBit w₂ e) + flip := by
    rw [← hsumB_eq, hsum_eq, hsumT]
    have hff : flip + flip = 0 := zmod2_add_self flip
    calc _ = (∑ e ∈ A.adjWires νF, col.sameBit w₁ e) + (flip + flip) := by rw [hff, add_zero]
      _ = _ := by ring
  exact ⟨w₁, o, hsw₁, hbd, hoB, hoA, hsumT, hsumF⟩

/-- Express `parityBit` of a `col`-spider with constant opposite bit `o` on its adjacent wires. -/
theorem parityBit_spider_eq_of_const_opp {D : ZXDiagram.{u} n m} (col : SpiderColor) {ν : D.Node}
    (ht : D.nodeType ν = col.toNodeType) {w : PauliOp D.Wire} (hsw : D.IsPauliSemiweb w)
    {o : ZMod 2} (hne : (D.adjWires ν).Nonempty)
    (ho : ∀ e ∈ D.adjWires ν, col.oppBit w e = o) :
    D.parityBit ν w = (∑ e ∈ D.adjWires ν, col.sameBit w e) + o * oddHalfPiBit (D.phase ν) := by
  have hsp : D.IsSpider ν :=
    (D.isSpider_iff ν).mpr (by cases col <;> [exact .inl ht; exact .inr ht])
  suffices h0 : D.parityBit ν w = 0 ↔
      (∑ e ∈ D.adjWires ν, col.sameBit w e) + o * oddHalfPiBit (D.phase ν) = 0 by
    rcases zmod2_eq_zero_or_one (D.parityBit ν w) with ha | ha <;>
      rcases zmod2_eq_zero_or_one
        ((∑ e ∈ D.adjWires ν, col.sameBit w e) + o * oddHalfPiBit (D.phase ν)) with hb | hb <;>
      simp_all
  rw [← D.condParityAt_iff_parityBit_eq_zero hsw hsp, D.condParityAt_iff]
  obtain ⟨e₀, he₀⟩ := hne
  have hev : Even ((D.adjWires ν).filter (D.hasSameSupport ν w)).card ↔
      (∑ e ∈ D.adjWires ν, col.sameBit w e) = 0 := by
    have hf : (D.adjWires ν).filter (D.hasSameSupport ν w) =
        (D.adjWires ν).filter (fun e ↦ col.sameBit w e ≠ 0) := by
      ext e; simp only [Finset.mem_filter]
      cases col with
      | Z => rw [D.hasSameSupport_Z ht, hasZSupport_iff_ne_zero]; rfl
      | X => rw [D.hasSameSupport_X ht, hasXSupport_iff_ne_zero]; rfl
    rw [hf, card_filter_ne_zero_even_iff]
  have hnoOpp : (∀ e ∈ D.adjWires ν, ¬ D.hasOppSupport ν w e) ↔ o = 0 := by
    have hopp : ∀ e ∈ D.adjWires ν, D.hasOppSupport ν w e ↔ o = 1 := fun e he ↦ by
      cases col with
      | Z => rw [D.hasOppSupport_Z ht, hasXSupport_iff_eq_one]; exact (ho e he) ▸ Iff.rfl
      | X => rw [D.hasOppSupport_X ht, hasZSupport_iff_eq_one]; exact (ho e he) ▸ Iff.rfl
    constructor
    · intro h
      have h1 := h e₀ he₀; rw [hopp e₀ he₀] at h1
      rcases zmod2_eq_zero_or_one o with rfl | rfl <;> simp_all
    · intro ho0 e he h1; rw [hopp e he, ho0] at h1; exact (by decide : (0 : ZMod 2) ≠ 1) h1
  rw [hev, hnoOpp]
  by_cases hodd : IsOddHalfPiMultiple (D.phase ν)
  · rw [oddHalfPiBit_of_isOddHalfPiMultiple hodd, mul_one]
    simp only [hodd, true_implies, not_true_eq_false, false_implies, and_true]
    rcases zmod2_eq_zero_or_one (∑ e ∈ D.adjWires ν, col.sameBit w e) with hs | hs <;>
      rcases zmod2_eq_zero_or_one o with rfl | rfl <;> rw [hs] <;> decide
  · rw [oddHalfPiBit_of_not_isOddHalfPiMultiple hodd, mul_zero, add_zero]
    simp only [hodd, false_implies, not_false_eq_true, true_implies, true_and]

/-- For two Clifford spiders of the same colour connected by `k > 0` wires, `spiderPairDiagram`
and `spiderDiagram` have the exact same `boundaryWebSubspace` (even when `eval = 0`). -/
theorem spiderPair_boundaryWebSubspace_eq (col : SpiderColor) (p₁ q₁ p₂ q₂ k : ℕ) (hk : 0 < k)
    {α β : ℝ} (hα : IsCliffordPhase α) (hβ : IsCliffordPhase β) :
    (spiderPairDiagram col p₁ q₁ p₂ q₂ k α β).boundaryWebSubspace =
      (spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)).boundaryWebSubspace := by
  let A := spiderPairDiagram col p₁ q₁ p₂ q₂ k α β
  let B := spiderDiagram col (p₁ + p₂) (q₁ + q₂) (α + β)
  let νF : A.Node := false; let νT : A.Node := true; let νB : B.Node := ()
  have hαβ : IsCliffordPhase (α + β) := by
    rcases (isCliffordPhase_iff_exists α).mp hα with ⟨a, rfl⟩
    rcases (isCliffordPhase_iff_exists β).mp hβ with ⟨b, rfl⟩
    exact (isCliffordPhase_iff_exists _).mpr ⟨a + b, by push_cast; ring⟩
  have hspF : A.IsSpider νF :=
    (A.isSpider_iff νF).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hspT : A.IsSpider νT :=
    (A.isSpider_iff νT).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hspB : B.IsSpider νB :=
    (B.isSpider_iff νB).mpr (by cases col <;> [exact .inl rfl; exact .inr rfl])
  have hneF : (A.adjWires νF).Nonempty :=
    ⟨.inr (.inr ⟨0, hk⟩), (A.mem_adjWires_iff _ _).mpr trivial⟩
  have hneT : (A.adjWires νT).Nonempty :=
    ⟨.inr (.inr ⟨0, hk⟩), (A.mem_adjWires_iff _ _).mpr trivial⟩
  ext v
  simp only [mem_boundaryWebSubspace_iff]
  constructor
  · rintro ⟨w₁, hweb₁, rfl⟩
    obtain ⟨w₂, o, hsw₂, hbd, hoA, hoB, hsum⟩ :=
      spiderPair_restrict col p₁ q₁ p₂ q₂ k hk α β hweb₁.isPauliSemiweb
    refine ⟨w₂, (B.isPauliWeb_iff_semiweb_and_no_defects w₂).mpr ⟨hsw₂, fun ν ↦ ?_⟩, hbd⟩
    have hν : ν = νB := Subsingleton.elim (α := Unit) ν νB
    subst hν
    by_cases hneB : (B.adjWires νB).Nonempty
    · rw [B.hasDefect_iff_of_semiweb hsw₂ hspB, B.condParityAt_iff_parityBit_eq_zero hsw₂ hspB]
      have hphB : B.phase νB = α + β := rfl
      have hclB : IsCliffordPhase (B.phase νB) := hphB ▸ hαβ
      have hparF : A.parityBit νF w₁ = 0 :=
        (A.condParityAt_iff_parityBit_eq_zero hweb₁.isPauliSemiweb hspF).mp
          ((A.condParity_iff w₁).mp (((A.isPauliWeb_iff_conds w₁).mp hweb₁).2.2.1) νF hspF)
      have hparT : A.parityBit νT w₁ = 0 :=
        (A.condParityAt_iff_parityBit_eq_zero hweb₁.isPauliSemiweb hspT).mp
          ((A.condParity_iff w₁).mp (((A.isPauliWeb_iff_conds w₁).mp hweb₁).2.2.1) νT hspT)
      have hpF := parityBit_spider_eq_of_const_opp col (ν := νF) rfl hweb₁.isPauliSemiweb hneF
        (fun e _ ↦ hoA e)
      have hpT := parityBit_spider_eq_of_const_opp col (ν := νT) rfl hweb₁.isPauliSemiweb hneT
        (fun e _ ↦ hoA e)
      have hpB := parityBit_spider_eq_of_const_opp col (ν := νB) rfl hsw₂ hneB (fun e _ ↦ hoB e)
      have hphF : A.phase νF = α := rfl
      have hphT : A.phase νT = β := rfl
      have hzero : B.parityBit νB w₂ = 0 := by
        rw [hpB, hphB, hsum, oddHalfPiBit_add hα hβ]
        calc _ = ((∑ e ∈ A.adjWires νF, col.sameBit w₁ e) + o * oddHalfPiBit α) +
              ((∑ e ∈ A.adjWires νT, col.sameBit w₁ e) + o * oddHalfPiBit β) := by ring
          _ = A.parityBit νF w₁ + A.parityBit νT w₁ := by
            rw [hpF, hpT, hphF, hphT]
          _ = 0 := by rw [hparF, hparT, add_zero]
      simp [hclB, hzero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hneB
      exact B.not_hasDefect_of_adjWires_empty hneB
  · rintro ⟨w₂, hweb₂, rfl⟩
    by_cases hneB : (B.adjWires νB).Nonempty
    · obtain ⟨w₁, o, hsw₁, hbd, hoB, hoA, hsumT, hsumF⟩ :=
        spiderPair_extend col p₁ q₁ p₂ q₂ k hk α β hweb₂.isPauliSemiweb
          (if ∃ e : B.Wire, col.oppBit w₂ e = 1 then oddHalfPiBit β else 0)
      have hflip : (if ∃ e : B.Wire, col.oppBit w₂ e = 1 then oddHalfPiBit β else 0) =
          o * oddHalfPiBit β := by
        obtain ⟨e₀, _⟩ := hneB
        have hex : (∃ e : B.Wire, col.oppBit w₂ e = 1) ↔ o = 1 :=
          ⟨fun ⟨e, h1⟩ ↦ (hoB e).symm.trans h1, fun h1 ↦ ⟨e₀, (hoB e₀).trans h1⟩⟩
        simp only [hex]
        rcases zmod2_eq_zero_or_one o with rfl | rfl <;> simp
      rw [hflip] at hsumT hsumF
      refine ⟨w₁, (A.isPauliWeb_iff_semiweb_and_no_defects w₁).mpr ⟨hsw₁, fun ν ↦ ?_⟩, hbd⟩
      have hparB : B.parityBit νB w₂ = 0 :=
        (B.condParityAt_iff_parityBit_eq_zero hweb₂.isPauliSemiweb hspB).mp
          ((B.condParity_iff w₂).mp (((B.isPauliWeb_iff_conds w₂).mp hweb₂).2.2.1) νB hspB)
      have hpB := parityBit_spider_eq_of_const_opp col (ν := νB) rfl hweb₂.isPauliSemiweb hneB
        (fun e _ ↦ hoB e)
      have hphB : B.phase νB = α + β := rfl
      have hpB' : (∑ e ∈ B.adjWires νB, col.sameBit w₂ e) + o * oddHalfPiBit (α + β) = 0 := by
        rw [hphB] at hpB; rw [← hpB, hparB]
      cases ν with
      | false =>
        change ¬ A.HasDefect w₁ νF
        rw [A.hasDefect_iff_of_semiweb hsw₁ hspF, A.condParityAt_iff_parityBit_eq_zero hsw₁ hspF]
        have hphF : A.phase νF = α := rfl
        have hpF := parityBit_spider_eq_of_const_opp col (ν := νF) rfl hsw₁ hneF (fun e _ ↦ hoA e)
        have hzero : A.parityBit νF w₁ = 0 := by
          rw [hpF, hphF, hsumF]
          have h1 : (∑ e ∈ B.adjWires νB, col.sameBit w₂ e) +
              o * (oddHalfPiBit α + oddHalfPiBit β) = 0 := by
            rw [← oddHalfPiBit_add hα hβ]; exact hpB'
          calc _ = (∑ e ∈ B.adjWires νB, col.sameBit w₂ e) +
                o * (oddHalfPiBit α + oddHalfPiBit β) := by ring
            _ = 0 := h1
        simp [hphF, hα, hzero]
      | true =>
        change ¬ A.HasDefect w₁ νT
        rw [A.hasDefect_iff_of_semiweb hsw₁ hspT, A.condParityAt_iff_parityBit_eq_zero hsw₁ hspT]
        have hphT : A.phase νT = β := rfl
        have hpT := parityBit_spider_eq_of_const_opp col (ν := νT) rfl hsw₁ hneT (fun e _ ↦ hoA e)
        have hzero : A.parityBit νT w₁ = 0 := by
          rw [hpT, hphT, hsumT]; exact zmod2_add_self _
        simp [hphT, hβ, hzero]
    · refine ⟨1, A.isPauliWeb_one, ?_⟩
      funext s
      have hs : s ∈ B.adjWires νB := by rw [spiderDiagram_adjWires]; exact Finset.mem_univ _
      exact (hneB ⟨s, hs⟩).elim

end ZXDiagram

end Papers.arxiv_2603_09580
