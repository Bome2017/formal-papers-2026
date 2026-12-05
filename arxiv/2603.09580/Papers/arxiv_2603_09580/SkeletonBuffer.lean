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

public import Papers.arxiv_2603_09580.GraphState

/-!
# Buffered Graph-State Clifford Normal Form

This module defines `bufferedGraphStateDiagram` for the normal-form construction in Theorem 4.11
(`thm:zxflow-iff-pauli-flow`) of Aleks Kissinger and John van de Wetering, *"ZX-Flow: A Flexible
Criterion for Deterministic Computation with ZX-Diagrams"* (`arXiv:2603.09580`):

- `isExtPort` and `hasBufPort`: identify the `n + m` external boundary ports inside
  `Fin (n + (m + k))` and those bearing boundary `H`-gates.
- `bufferedGraphStateDiagram`: places a 2-legged `Z(0)` buffer spider outside every boundary
  `H`-gate on an external port so that all external inputs and outputs are directly adjacent to
  plain `Z`-spiders (as required by `IsGraphLike`).
- `isClifford_bufferedGraphStateDiagram`, `eval_bufferedGraphStateDiagram`, and
  `boundaryWebSubspace_bufferedGraphStateDiagram`: exact Cliffordness, semantics, and boundary
  Pauli web subspace equivalence with `graphStateDiagram`.

## References

- Aleks Kissinger and John van de Wetering, *ZX-Flow: A Flexible Criterion for Deterministic
  Computation with ZX-Diagrams*, arXiv:2603.09580 (2026), Section 4.2 and Appendix E.
-/

public section

namespace Papers.arxiv_2603_09580

open InformationTheory.Coding Finset

namespace ZXDiagram

variable {n m : ℕ}

/-- Whether port `q : Fin (n + (m + k))` is an external input or output port (i.e., in the `Fin n`
or `Fin m` slice, not the `Fin k` phase-gadget slice). -/
@[expose]
def isExtPort (n m k : ℕ) (q : Fin (n + (m + k))) : Bool :=
  match finSumFinEquiv.symm q with
  | .inl _ => true
  | .inr jk =>
    match finSumFinEquiv.symm jk with
    | .inl _ => true
    | .inr _ => false

/-- Whether port `q` receives a 2-legged `Z(0)` external boundary buffer spider. -/
@[expose]
def hasBufPort (n m k : ℕ) (Hbd : Fin (n + (m + k)) → Bool) (q : Fin (n + (m + k))) : Bool :=
  Hbd q && isExtPort n m k q

/-- `isExtPort` evaluated on an input port is `true`. -/
theorem isExtPort_inl (n m k : ℕ) (i : Fin n) :
    isExtPort n m k (finSumFinEquiv (.inl i)) = true := by
  simp [isExtPort]

/-- `isExtPort` evaluated on an output port is `true`. -/
theorem isExtPort_inr_inl (n m k : ℕ) (j : Fin m) :
    isExtPort n m k (finSumFinEquiv (.inr (finSumFinEquiv (.inl j)))) = true := by
  simp [isExtPort]

/-- `isExtPort` evaluated on a leaf-gadget port is `false`. -/
theorem isExtPort_inr_inr (n m k : ℕ) (r : Fin k) :
    isExtPort n m k (finSumFinEquiv (.inr (finSumFinEquiv (.inr r)))) = false := by
  simp [isExtPort]

/-- When `isExtPort n m k q = true`, `hasBufPort n m k Hbd q = Hbd q`. -/
theorem hasBufPort_of_isExtPort_true {n m k : ℕ} {Hbd : Fin (n + (m + k)) → Bool}
    {q : Fin (n + (m + k))} (h : isExtPort n m k q = true) :
    hasBufPort n m k Hbd q = Hbd q := by
  simp [hasBufPort, h]

/-- When `isExtPort n m k q = false`, `hasBufPort n m k Hbd q = false`. -/
theorem hasBufPort_of_isExtPort_false {n m k : ℕ} {Hbd : Fin (n + (m + k)) → Bool}
    {q : Fin (n + (m + k))} (h : isExtPort n m k q = false) :
    hasBufPort n m k Hbd q = false := by
  simp [hasBufPort, h]

/-- Graph-state Clifford diagram on `n` inputs and `m + k` outputs with 2-legged `Z(0)` buffer
spiders placed outside every boundary `H`-gate on the `n + m` external ports. -/
@[expose]
def bufferedGraphStateDiagram (n m k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ)
    (Hbd : Fin (n + (m + k)) → Bool) (c : ℂ) : ZXDiagram.{0} n (m + k) :=
  let embIn : Fin n ↪
      (Fin (n + (m + k)) ⊕ (GraphEdge (n + (m + k)) adj × Bool) ⊕
        {q : Fin (n + (m + k)) // Hbd q = true} ⊕
        {q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true}) :=
    ⟨fun i ↦ .inl (finSumFinEquiv (.inl i)),
      fun _ _ h ↦ Sum.inl.inj (finSumFinEquiv.injective (Sum.inl.inj h))⟩
  let embOut : Fin (m + k) ↪
      (Fin (n + (m + k)) ⊕ (GraphEdge (n + (m + k)) adj × Bool) ⊕
        {q : Fin (n + (m + k)) // Hbd q = true} ⊕
        {q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true}) :=
    ⟨fun j ↦ .inl (finSumFinEquiv (.inr j)),
      fun _ _ h ↦ Sum.inr.inj (finSumFinEquiv.injective (Sum.inl.inj h))⟩
  { Node := Fin (n + (m + k)) ⊕ GraphEdge (n + (m + k)) adj ⊕
      {q : Fin (n + (m + k)) // Hbd q = true} ⊕
      {q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true}
    Wire := Fin (n + (m + k)) ⊕ (GraphEdge (n + (m + k)) adj × Bool) ⊕
      {q : Fin (n + (m + k)) // Hbd q = true} ⊕
      {q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true}
    adj := fun ν w ↦
      match ν, w with
      | .inl q, .inl q' => q' = q ∧ Hbd q = false
      | .inl q, .inr (.inl (e, false)) => e.1.1 = q
      | .inl q, .inr (.inl (e, true)) => e.1.2 = q
      | .inl q, .inr (.inr (.inl q')) => q'.1 = q
      | .inr (.inl e), .inr (.inl (e', _)) => e' = e
      | .inr (.inr (.inl q)), .inl q' => q' = q.1 ∧ hasBufPort n m k Hbd q.1 = false
      | .inr (.inr (.inl q)), .inr (.inr (.inl q')) => q' = q
      | .inr (.inr (.inl q)), .inr (.inr (.inr qb)) => qb.1 = q.1
      | .inr (.inr (.inr qb)), .inl q' => q' = qb.1
      | .inr (.inr (.inr qb)), .inr (.inr (.inr qb')) => qb' = qb
      | _, _ => False
    decAdj := fun ν w ↦ by
      cases ν with
      | inl _ =>
        cases w with
        | inl _ => infer_instance
        | inr w' => cases w' with
          | inl eb => rcases eb with ⟨_, b⟩; cases b <;> infer_instance
          | inr w'' => cases w'' <;> infer_instance
      | inr ν' =>
        cases ν' with
        | inl _ =>
          cases w with
          | inl _ => infer_instance
          | inr w' => cases w' <;> infer_instance
        | inr ν'' =>
          cases ν'' with
          | inl _ =>
            cases w with
            | inl _ => infer_instance
            | inr w' => cases w' with
              | inl _ => infer_instance
              | inr w'' => cases w'' <;> infer_instance
          | inr _ =>
            cases w with
            | inl _ => infer_instance
            | inr w' => cases w' with
              | inl _ => infer_instance
              | inr w'' => cases w'' <;> infer_instance
    nodeType := fun ν ↦
      match ν with
      | .inl _ => .Z
      | .inr (.inl _) => .H
      | .inr (.inr (.inl _)) => .H
      | .inr (.inr (.inr _)) => .Z
    phase := fun ν ↦
      match ν with
      | .inl q => ph q
      | .inr _ => 0
    inputs := embIn
    outputs := embOut
    scalar := c
    phase_H := fun ν h ↦ by
      cases ν with
      | inl _ => nomatch h
      | inr _ => rfl
    card_adj_H := fun ν h ↦ by
      classical
      cases ν with
      | inl _ => nomatch h
      | inr ν' =>
        cases ν' with
        | inl e =>
          refine Finset.card_eq_two.mpr
            ⟨.inr (.inl (e, false)), .inr (.inl (e, true)), (by simp), ?_⟩
          ext w
          cases w with
          | inl _ => simp
          | inr w' =>
            cases w' with
            | inl eb => rcases eb with ⟨e', b⟩; cases b <;> simp
            | inr w'' => cases w'' <;> simp
        | inr ν'' =>
          cases ν'' with
          | inr _ => nomatch h
          | inl q =>
            cases hb : hasBufPort n m k Hbd q.1 with
            | false =>
              refine Finset.card_eq_two.mpr
                ⟨.inl q.1, .inr (.inr (.inl q)), (by intro hEq; nomatch hEq), ?_⟩
              ext w
              cases w with
              | inl q' => simp [hb]
              | inr w' =>
                cases w' with
                | inl _ => simp
                | inr w'' =>
                  cases w'' with
                  | inl q' => simp
                  | inr qb =>
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                      Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false, iff_false]
                    intro hEq; have := qb.2; rw [hEq, hb] at this; exact Bool.false_ne_true this
            | true =>
              refine Finset.card_eq_two.mpr
                ⟨.inr (.inr (.inl q)), .inr (.inr (.inr ⟨q.1, hb⟩)),
                  (by intro hEq; nomatch hEq), ?_⟩
              ext w
              cases w with
              | inl q' => simp [hb]
              | inr w' =>
                cases w' with
                | inl _ => simp
                | inr w'' =>
                  cases w'' with
                  | inl q' => simp
                  | inr qb =>
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                      Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or, Subtype.ext_iff]
    wire_endpoints := fun w ↦ by
      classical
      cases w with
      | inl q =>
        have hbd1 : (if (Sum.inl q : _) ∈ Set.range embIn then 1 else 0) +
            (if (Sum.inl q : _) ∈ Set.range embOut then 1 else 0) = 1 := by
          cases hs : finSumFinEquiv.symm q with
          | inl i =>
            have hI : (Sum.inl q : _) ∈ Set.range embIn :=
              ⟨i, by change Sum.inl (finSumFinEquiv (.inl i)) = Sum.inl q
                     rw [← hs, Equiv.apply_symm_apply]⟩
            have hnotO : (Sum.inl q : _) ∉ Set.range embOut := by
              rintro ⟨j, hj⟩
              have := congrArg finSumFinEquiv.symm (Sum.inl.inj hj)
              rw [Equiv.symm_apply_apply, hs] at this; nomatch this
            simp [hI, hnotO]
          | inr j =>
            have hO : (Sum.inl q : _) ∈ Set.range embOut :=
              ⟨j, by change Sum.inl (finSumFinEquiv (.inr j)) = Sum.inl q
                     rw [← hs, Equiv.apply_symm_apply]⟩
            have hnotI : (Sum.inl q : _) ∉ Set.range embIn := by
              rintro ⟨i, hi⟩
              have := congrArg finSumFinEquiv.symm (Sum.inl.inj hi)
              rw [Equiv.symm_apply_apply, hs] at this; nomatch this
            simp [hnotI, hO]
        have hadj1 : (Finset.univ.filter fun ν :
            Fin (n + (m + k)) ⊕ GraphEdge (n + (m + k)) adj ⊕
              {q : Fin (n + (m + k)) // Hbd q = true} ⊕
              {q : Fin (n + (m + k)) // hasBufPort n m k Hbd q = true} ↦
            match ν with
            | .inl q0 => q = q0 ∧ Hbd q0 = false
            | .inr (.inl _) => False
            | .inr (.inr (.inl q0)) => q = q0.1 ∧ hasBufPort n m k Hbd q0.1 = false
            | .inr (.inr (.inr qb)) => q = qb.1).card = 1 := by
          cases hH : Hbd q with
          | false =>
            have hnb : hasBufPort n m k Hbd q = false := by simp [hasBufPort, hH]
            refine Finset.card_eq_one.mpr ⟨.inl q, ?_⟩
            ext ν
            cases ν with
            | inl q0 =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Sum.inl.injEq]
              constructor
              · rintro ⟨rfl, _⟩; rfl
              · rintro rfl; exact ⟨rfl, hH⟩
            | inr ν' =>
              cases ν' with
              | inl _ => simp
              | inr ν'' =>
                cases ν'' with
                | inl q0 =>
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                    reduceCtorEq, iff_false]
                  rintro ⟨hEq, _⟩; rw [hEq, q0.2] at hH; exact Bool.false_ne_true hH.symm
                | inr qb =>
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                    reduceCtorEq, iff_false]
                  intro hEq; rw [hEq, qb.2] at hnb; exact Bool.false_ne_true hnb.symm
          | true =>
            cases hb : hasBufPort n m k Hbd q with
            | false =>
              refine Finset.card_eq_one.mpr ⟨.inr (.inr (.inl ⟨q, hH⟩)), ?_⟩
              ext ν
              cases ν with
              | inl q0 =>
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  reduceCtorEq, iff_false]
                rintro ⟨rfl, hf⟩; rw [hH] at hf; exact Bool.false_ne_true hf.symm
              | inr ν' =>
                cases ν' with
                | inl _ => simp
                | inr ν'' =>
                  cases ν'' with
                  | inl q0 =>
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                      Sum.inr.injEq, Sum.inl.injEq, Subtype.ext_iff]
                    constructor
                    · rintro ⟨hEq, _⟩; exact hEq.symm
                    · intro hEq; exact ⟨hEq.symm, hEq ▸ hb⟩
                  | inr qb =>
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                      Sum.inr.injEq, reduceCtorEq, iff_false]
                    intro hEq; rw [hEq, qb.2] at hb; exact Bool.false_ne_true hb.symm
            | true =>
              refine Finset.card_eq_one.mpr ⟨.inr (.inr (.inr ⟨q, hb⟩)), ?_⟩
              ext ν
              cases ν with
              | inl q0 =>
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  reduceCtorEq, iff_false]
                rintro ⟨rfl, hf⟩; rw [hH] at hf; exact Bool.false_ne_true hf.symm
              | inr ν' =>
                cases ν' with
                | inl _ => simp
                | inr ν'' =>
                  cases ν'' with
                  | inl q0 =>
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                      Sum.inr.injEq, reduceCtorEq, iff_false]
                    rintro ⟨hEq, hf⟩; rw [hEq, hf] at hb; exact Bool.false_ne_true hb
                  | inr qb =>
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                      Sum.inr.injEq, Subtype.ext_iff]
                    exact eq_comm
        rw [Nat.add_assoc, hbd1]
        refine congrArg (· + 1) ?_
        convert hadj1 using 2
        ext ν
        cases ν with
        | inl _ => simp
        | inr ν' => cases ν' with | inl _ => simp | inr ν'' => cases ν'' <;> simp
      | inr w' =>
        have hnoIn : (Sum.inr w' : _) ∉ Set.range embIn := by rintro ⟨_, h⟩; nomatch h
        have hnoOut : (Sum.inr w' : _) ∉ Set.range embOut := by rintro ⟨_, h⟩; nomatch h
        simp only [hnoIn, hnoOut, ↓reduceIte, add_zero]
        cases w' with
        | inl eb =>
          rcases eb with ⟨e, b⟩
          cases b with
          | false =>
            refine Finset.card_eq_two.mpr
              ⟨.inl e.1.1, .inr (.inl e), (by intro h; nomatch h), ?_⟩
            ext ν
            cases ν with
            | inl q0 =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Sum.inl.injEq, Finset.mem_singleton, reduceCtorEq, or_false]
              exact eq_comm
            | inr ν' =>
              cases ν' with
              | inl e0 =>
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, reduceCtorEq, false_or, Sum.inr.injEq, Sum.inl.injEq]
                exact eq_comm
              | inr ν'' => cases ν'' <;> simp
          | true =>
            refine Finset.card_eq_two.mpr
              ⟨.inl e.1.2, .inr (.inl e), (by intro h; nomatch h), ?_⟩
            ext ν
            cases ν with
            | inl q0 =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Sum.inl.injEq, Finset.mem_singleton, reduceCtorEq, or_false]
              exact eq_comm
            | inr ν' =>
              cases ν' with
              | inl e0 =>
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, reduceCtorEq, false_or, Sum.inr.injEq, Sum.inl.injEq]
                exact eq_comm
              | inr ν'' => cases ν'' <;> simp
        | inr w'' =>
          cases w'' with
          | inl q =>
            refine Finset.card_eq_two.mpr
              ⟨.inl q.1, .inr (.inr (.inl q)), (by intro h; nomatch h), ?_⟩
            ext ν
            cases ν with
            | inl q0 =>
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Sum.inl.injEq, Finset.mem_singleton, reduceCtorEq, or_false]
              exact eq_comm
            | inr ν' =>
              cases ν' with
              | inl _ => simp
              | inr ν'' =>
                cases ν'' with
                | inl q0 =>
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton, reduceCtorEq, false_or, Sum.inr.injEq, Sum.inl.injEq]
                  exact eq_comm
                | inr _ => simp
          | inr qb =>
            have hH : Hbd qb.1 = true := (Bool.and_eq_true _ _).mp qb.2 |>.1
            refine Finset.card_eq_two.mpr
              ⟨.inr (.inr (.inl ⟨qb.1, hH⟩)), .inr (.inr (.inr qb)),
                (by intro h; nomatch h), ?_⟩
            ext ν
            cases ν with
            | inl _ => simp
            | inr ν' =>
              cases ν' with
              | inl _ => simp
              | inr ν'' =>
                cases ν'' with
                | inl q0 =>
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, or_false, Sum.inl.injEq,
                    Subtype.ext_iff]
                  exact eq_comm
                | inr qb0 =>
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq, false_or]
                  exact eq_comm }

/-- `bufferedGraphStateDiagram` is Clifford whenever all core phases are Clifford. -/
theorem isClifford_bufferedGraphStateDiagram (k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ) (Hbd : Fin (n + (m + k)) → Bool) (c : ℂ)
    (hph : ∀ q, IsCliffordPhase (ph q)) :
    (bufferedGraphStateDiagram n m k adj ph Hbd c).IsClifford := by
  let G := bufferedGraphStateDiagram n m k adj ph Hbd c
  change G.IsClifford
  rw [G.isClifford_iff]
  intro ν hsp
  rw [G.isSpider_iff] at hsp
  cases ν with
  | inl q => exact hph q
  | inr ν' =>
    cases ν' with
    | inl _ => rcases hsp with h | h <;> nomatch h
    | inr ν'' =>
      cases ν'' with
      | inl _ => rcases hsp with h | h <;> nomatch h
      | inr _ => exact isCliffordPhase_zero

/-- Inserting the 2-legged `Z(0)` external boundary buffers preserves exact linear-map semantics
`eval`. -/
theorem eval_bufferedGraphStateDiagram (k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ) (Hbd : Fin (n + (m + k)) → Bool) (c : ℂ) :
    (bufferedGraphStateDiagram n m k adj ph Hbd c).eval =
      (graphStateDiagram n (m + k) adj ph Hbd c).eval := by
  classical
  let N := n + (m + k)
  let B := bufferedGraphStateDiagram n m k adj ph Hbd c
  let G := graphStateDiagram n (m + k) adj ph Hbd c
  change B.eval = G.eval
  let liftF (fG : G.Wire → ZMod 2) : B.Wire → ZMod 2 := fun w ↦
    match w with
    | .inl q => fG (.inl q)
    | .inr (.inl eb) => fG (.inr (.inl eb))
    | .inr (.inr (.inl q)) => fG (.inr (.inr q))
    | .inr (.inr (.inr qb)) => fG (.inl qb.1)
  let dropF (fB : B.Wire → ZMod 2) : G.Wire → ZMod 2 := fun w ↦
    match w with
    | .inl q => fB (.inl q)
    | .inr (.inl eb) => fB (.inr (.inl eb))
    | .inr (.inr q) => fB (.inr (.inr (.inl q)))
  have hbuf_amp : ∀ (fB : B.Wire → ZMod 2) (qb : {q : Fin N // hasBufPort n m k Hbd q = true}),
      B.localAmp (.inr (.inr (.inr qb))) fB =
        if fB (.inl qb.1) = fB (.inr (.inr (.inr qb))) then 1 else 0 := by
    intro fB qb
    let νb : B.Node := .inr (.inr (.inr qb))
    let w1 : B.Wire := .inl qb.1
    let w2 : B.Wire := .inr (.inr (.inr qb))
    have hadj : B.adjWires νb = {w1, w2} := by
      ext w; rw [B.mem_adjWires_iff νb w, Finset.mem_insert, Finset.mem_singleton]
      cases w with
      | inl q' => simp [νb, w1, w2, B, bufferedGraphStateDiagram]
      | inr w' => cases w' with
        | inl _ => simp [νb, w1, w2, B, bufferedGraphStateDiagram]
        | inr w'' => cases w'' with
          | inl _ => simp [νb, w1, w2, B, bufferedGraphStateDiagram]
          | inr qb' => simp [νb, w1, w2, B, bufferedGraphStateDiagram]
    change B.localAmp νb fB = if fB w1 = fB w2 then 1 else 0
    rw [B.localAmp_Z (ν := νb) rfl, hadj]
    have hph0 : B.phase νb = 0 := rfl
    rw [hph0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rcases zmod2_cases (fB w1) with h1 | h1 <;> rcases zmod2_cases (fB w2) with h2 | h2 <;>
      simp [h1, h2]
  have hprod_eq : ∀ fG : G.Wire → ZMod 2,
      (∏ ν : B.Node, B.localAmp ν (liftF fG)) = ∏ ν : G.Node, G.localAmp ν fG := by
    intro fG
    change (∏ ν : Fin N ⊕ GraphEdge N adj ⊕ {q : Fin N // Hbd q = true} ⊕
        {q : Fin N // hasBufPort n m k Hbd q = true}, B.localAmp ν (liftF fG)) =
      ∏ ν : Fin N ⊕ GraphEdge N adj ⊕ {q : Fin N // Hbd q = true}, G.localAmp ν fG
    simp only [Fintype.prod_sum_type]
    have h4 : (∏ qb : {q : Fin N // hasBufPort n m k Hbd q = true},
        B.localAmp (.inr (.inr (.inr qb))) (liftF fG)) = 1 :=
      Finset.prod_eq_one fun qb _ ↦ by rw [hbuf_amp]; simp [liftF]
    rw [h4, mul_one]
    congr 1
    · refine Finset.prod_congr rfl fun q _ ↦ ?_
      let νB : B.Node := .inl q
      let νG : G.Node := .inl q
      rw [B.localAmp_Z (ν := νB) rfl, G.localAmp_Z (ν := νG) rfl]
      have hph : B.phase νB = G.phase νG := rfl
      rw [hph]
      have hiff : ∀ b : ZMod 2,
          (∀ w ∈ B.adjWires νB, liftF fG w = b) ↔ (∀ w ∈ G.adjWires νG, fG w = b) := by
        intro b; constructor
        · intro h w hw
          have hadj := (G.mem_adjWires_iff νG w).mp hw
          cases w with
          | inl q' =>
            refine h (.inl q') ((B.mem_adjWires_iff νB _).mpr ?_)
            rcases hadj with ⟨rfl, hH⟩; exact ⟨rfl, hH⟩
          | inr w' => cases w' with
            | inl eb =>
              rcases eb with ⟨e, t⟩
              cases t with
              | false => exact h (.inr (.inl (e, false))) ((B.mem_adjWires_iff νB _).mpr hadj)
              | true => exact h (.inr (.inl (e, true))) ((B.mem_adjWires_iff νB _).mpr hadj)
            | inr q' => exact h (.inr (.inr (.inl q'))) ((B.mem_adjWires_iff νB _).mpr hadj)
        · intro h w hw
          have hadj := (B.mem_adjWires_iff νB w).mp hw
          cases w with
          | inl q' =>
            refine h (.inl q') ((G.mem_adjWires_iff νG _).mpr ?_)
            rcases hadj with ⟨rfl, hH⟩; exact ⟨rfl, hH⟩
          | inr w' => cases w' with
            | inl eb =>
              rcases eb with ⟨e, t⟩
              cases t with
              | false => exact h (.inr (.inl (e, false))) ((G.mem_adjWires_iff νG _).mpr hadj)
              | true => exact h (.inr (.inl (e, true))) ((G.mem_adjWires_iff νG _).mpr hadj)
            | inr w'' => cases w'' with
              | inl q' => exact h (.inr (.inr q')) ((G.mem_adjWires_iff νG _).mpr hadj)
              | inr _ => exact hadj.elim
      simp only [hiff]
    · congr 1
      · refine Finset.prod_congr rfl fun e _ ↦ ?_
        let νB : B.Node := .inr (.inl e)
        let νG : G.Node := .inr (.inl e)
        let wB1 : B.Wire := .inr (.inl (e, false))
        let wB2 : B.Wire := .inr (.inl (e, true))
        let wG1 : G.Wire := .inr (.inl (e, false))
        let wG2 : G.Wire := .inr (.inl (e, true))
        have hBset : B.adjWires νB = {wB1, wB2} := by
          ext w; rw [B.mem_adjWires_iff νB w, Finset.mem_insert, Finset.mem_singleton]
          cases w with
          | inl _ => simp [νB, wB1, wB2, B, bufferedGraphStateDiagram]
          | inr w' => cases w' with
            | inl eb => rcases eb with ⟨e', b⟩; cases b <;>
                simp [νB, wB1, wB2, B, bufferedGraphStateDiagram]
            | inr w'' => cases w'' <;> simp [νB, wB1, wB2, B, bufferedGraphStateDiagram]
        have hGset : G.adjWires νG = {wG1, wG2} := graphStateDiagram_adjWires_edge adj ph Hbd c e
        have hneB : wB1 ≠ wB2 := fun h ↦ by
          have := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2; exact Bool.false_ne_true this
        have hneG : wG1 ≠ wG2 := fun h ↦ by
          have := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2; exact Bool.false_ne_true this
        rw [B.localAmp_H_pair rfl hneB hBset, G.localAmp_H_pair rfl hneG hGset]
      · refine Finset.prod_congr rfl fun q _ ↦ ?_
        let νB : B.Node := .inr (.inr (.inl q))
        let νG : G.Node := .inr (.inr q)
        let wG1 : G.Wire := .inl q.1
        let wG2 : G.Wire := .inr (.inr q)
        have hGset : G.adjWires νG = {wG1, wG2} := graphStateDiagram_adjWires_port adj ph Hbd c q
        rw [G.localAmp_H_pair rfl (by intro h; nomatch h : wG1 ≠ wG2) hGset]
        cases hb : hasBufPort n m k Hbd q.1 with
        | false =>
          let wB1 : B.Wire := .inl q.1
          let wB2 : B.Wire := .inr (.inr (.inl q))
          have hBset : B.adjWires νB = {wB1, wB2} := by
            ext w; rw [B.mem_adjWires_iff νB w, Finset.mem_insert, Finset.mem_singleton]
            cases w with
            | inl q' => simp [νB, wB1, wB2, hb, B, bufferedGraphStateDiagram]
            | inr w' => cases w' with
              | inl _ => simp [νB, wB1, wB2, B, bufferedGraphStateDiagram]
              | inr w'' => cases w'' with
                | inl q' => simp [νB, wB1, wB2, B, bufferedGraphStateDiagram]
                | inr qb =>
                  simp only [νB, wB1, wB2, B, bufferedGraphStateDiagram, Sum.inr.injEq,
                    reduceCtorEq, or_false, iff_false]
                  intro hEq; have := qb.2; rw [hEq, hb] at this; exact Bool.false_ne_true this
          have hneB : wB1 ≠ wB2 := fun h ↦ nomatch h
          rw [B.localAmp_H_pair rfl hneB hBset]
        | true =>
          let wB1 : B.Wire := .inr (.inr (.inr ⟨q.1, hb⟩))
          let wB2 : B.Wire := .inr (.inr (.inl q))
          have hBset : B.adjWires νB = {wB1, wB2} := by
            ext w; rw [B.mem_adjWires_iff νB w, Finset.mem_insert, Finset.mem_singleton]
            cases w with
            | inl q' => simp [νB, wB1, wB2, hb, B, bufferedGraphStateDiagram]
            | inr w' => cases w' with
              | inl _ => simp [νB, wB1, wB2, B, bufferedGraphStateDiagram]
              | inr w'' => cases w'' with
                | inl q' => simp [νB, wB1, wB2, B, bufferedGraphStateDiagram]
                | inr qb =>
                  simp only [νB, wB1, wB2, B, bufferedGraphStateDiagram, Sum.inr.injEq,
                    reduceCtorEq, or_false, Subtype.ext_iff]
          have hneB : wB1 ≠ wB2 := fun h ↦ by cases Sum.inr.inj (Sum.inr.inj h)
          rw [B.localAmp_H_pair rfl hneB hBset]
  ext y x
  rw [B.eval_apply, G.eval_apply]
  have hsc : B.scalar = G.scalar := rfl
  rw [hsc]
  congr 1
  symm
  refine Finset.sum_bij_ne_zero (fun fG _ _ ↦ liftF fG) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro f₁ _ _ f₂ _ _ hEq
    funext w
    cases w with
    | inl q => exact congrFun hEq (.inl q)
    | inr w' => cases w' with
      | inl eb => exact congrFun hEq (.inr (.inl eb))
      | inr q => exact congrFun hEq (.inr (.inr (.inl q)))
  · intro fB _ hne
    have hmatch : ∀ qb : {q : Fin N // hasBufPort n m k Hbd q = true},
        fB (.inl qb.1) = fB (.inr (.inr (.inr qb))) := by
      intro qb; by_contra hdiff
      apply hne
      split_ifs with hIO
      · refine Finset.prod_eq_zero (Finset.mem_univ (.inr (.inr (.inr qb)))) ?_
        rw [hbuf_amp]; simp [hdiff]
      · rfl
    refine ⟨dropF fB, Finset.mem_univ _, ?_, ?_⟩
    · intro h0; apply hne
      have hfEq : liftF (dropF fB) = fB := by
        funext w
        cases w with
        | inl q => rfl
        | inr w' => cases w' with
          | inl eb => rfl
          | inr w'' => cases w'' with
            | inl q => rfl
            | inr qb => exact hmatch qb
      rw [← hfEq]
      have hIO_drop :
          ((∀ i, liftF (dropF fB) (B.inputs i) = x i) ∧
            (∀ j, liftF (dropF fB) (B.outputs j) = y j)) ↔
          ((∀ i, dropF fB (G.inputs i) = x i) ∧
            (∀ j, dropF fB (G.outputs j) = y j)) := Iff.rfl
      simp only [hIO_drop, hprod_eq]
      exact h0
    · funext w
      cases w with
      | inl q => rfl
      | inr w' => cases w' with
        | inl eb => rfl
        | inr w'' => cases w'' with
          | inl q => rfl
          | inr qb => exact hmatch qb
  · intro fG _ _
    have hIO : ((∀ i, fG (G.inputs i) = x i) ∧ (∀ j, fG (G.outputs j) = y j)) ↔
        ((∀ i, liftF fG (B.inputs i) = x i) ∧ (∀ j, liftF fG (B.outputs j) = y j)) := Iff.rfl
    simp only [hIO, hprod_eq]

/-- Inserting the 2-legged `Z(0)` external boundary buffers preserves `boundaryWebSubspace`. -/
theorem boundaryWebSubspace_bufferedGraphStateDiagram (k : ℕ)
    (adj : Fin (n + (m + k)) → Fin (n + (m + k)) → Bool)
    (ph : Fin (n + (m + k)) → ℝ) (Hbd : Fin (n + (m + k)) → Bool) (c : ℂ) :
    (bufferedGraphStateDiagram n m k adj ph Hbd c).boundaryWebSubspace =
      (graphStateDiagram n (m + k) adj ph Hbd c).boundaryWebSubspace := by
  classical
  let N := n + (m + k)
  let B := bufferedGraphStateDiagram n m k adj ph Hbd c
  let G := graphStateDiagram n (m + k) adj ph Hbd c
  change B.boundaryWebSubspace = G.boundaryWebSubspace
  let nCoreB (q : Fin N) : B.Node := .inl q
  let nEdgeB (e : GraphEdge N adj) : B.Node := .inr (.inl e)
  let nPortB (q : {q : Fin N // Hbd q = true}) : B.Node := .inr (.inr (.inl q))
  let nBufB (qb : {q : Fin N // hasBufPort n m k Hbd q = true}) : B.Node := .inr (.inr (.inr qb))
  let wExtB (q : Fin N) : B.Wire := .inl q
  let wEdgeB (eb : GraphEdge N adj × Bool) : B.Wire := .inr (.inl eb)
  let wPortB (q : {q : Fin N // Hbd q = true}) : B.Wire := .inr (.inr (.inl q))
  let wBufB (qb : {q : Fin N // hasBufPort n m k Hbd q = true}) : B.Wire := .inr (.inr (.inr qb))
  let nCoreG (q : Fin N) : G.Node := .inl q
  let nEdgeG (e : GraphEdge N adj) : G.Node := .inr (.inl e)
  let nPortG (q : {q : Fin N // Hbd q = true}) : G.Node := .inr (.inr q)
  let wExtG (q : Fin N) : G.Wire := .inl q
  let wEdgeG (eb : GraphEdge N adj × Bool) : G.Wire := .inr (.inl eb)
  let wPortG (q : {q : Fin N // Hbd q = true}) : G.Wire := .inr (.inr q)
  let liftW (w : PauliOp G.Wire) : PauliOp B.Wire :=
    PauliOp.ofLocalFactors 0 fun e ↦
      match e with
      | .inl q => w.symplecticVec (wExtG q)
      | .inr (.inl eb) => w.symplecticVec (wEdgeG eb)
      | .inr (.inr (.inl q)) => w.symplecticVec (wPortG q)
      | .inr (.inr (.inr qb)) => w.symplecticVec (wExtG qb.1)
  let dropW (w : PauliOp B.Wire) : PauliOp G.Wire :=
    PauliOp.ofLocalFactors 0 fun e ↦
      match e with
      | .inl q => w.symplecticVec (wExtB q)
      | .inr (.inl eb) => w.symplecticVec (wEdgeB eb)
      | .inr (.inr q) => w.symplecticVec (wPortB q)
  have hBuf_adj : ∀ qb : {q : Fin N // hasBufPort n m k Hbd q = true},
      B.adjWires (nBufB qb) = {wExtB qb.1, wBufB qb} := by
    intro qb
    ext e; rw [B.mem_adjWires_iff (nBufB qb) e, Finset.mem_insert, Finset.mem_singleton]
    cases e with
    | inl q' => simp [nBufB, wExtB, wBufB, B, bufferedGraphStateDiagram]
    | inr w' => cases w' with
      | inl _ => simp [nBufB, wExtB, wBufB, B, bufferedGraphStateDiagram]
      | inr w'' => cases w'' with
        | inl _ => simp [nBufB, wExtB, wBufB, B, bufferedGraphStateDiagram]
        | inr qb' => simp [nBufB, wExtB, wBufB, B, bufferedGraphStateDiagram]
  have hHedgeB : ∀ e : GraphEdge N adj,
      B.adjWires (nEdgeB e) = {wEdgeB (e, false), wEdgeB (e, true)} := by
    intro e
    ext w; rw [B.mem_adjWires_iff (nEdgeB e) w, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | inl _ => simp [nEdgeB, wEdgeB, B, bufferedGraphStateDiagram]
    | inr w' => cases w' with
      | inl eb =>
        rcases eb with ⟨e', b⟩; cases b <;> simp [nEdgeB, wEdgeB, B, bufferedGraphStateDiagram]
      | inr w'' => cases w'' <;> simp [nEdgeB, wEdgeB, B, bufferedGraphStateDiagram]
  have hHedgeG : ∀ e : GraphEdge N adj,
      G.adjWires (nEdgeG e) = {wEdgeG (e, false), wEdgeG (e, true)} :=
    fun e ↦ graphStateDiagram_adjWires_edge adj ph Hbd c e
  have hHportG : ∀ q : {q : Fin N // Hbd q = true},
      G.adjWires (nPortG q) = {wExtG q.1, wPortG q} :=
    fun q ↦ graphStateDiagram_adjWires_port adj ph Hbd c q
  have hHportB_f : ∀ (q : {q : Fin N // Hbd q = true}), hasBufPort n m k Hbd q.1 = false →
      B.adjWires (nPortB q) = {wExtB q.1, wPortB q} := by
    intro q hb
    ext w; rw [B.mem_adjWires_iff (nPortB q) w, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | inl q' => simp [nPortB, wExtB, wPortB, hb, B, bufferedGraphStateDiagram]
    | inr w' => cases w' with
      | inl _ => simp [nPortB, wExtB, wPortB, B, bufferedGraphStateDiagram]
      | inr w'' => cases w'' with
        | inl q' => simp [nPortB, wExtB, wPortB, B, bufferedGraphStateDiagram]
        | inr qb =>
          simp only [nPortB, wExtB, wPortB, B, bufferedGraphStateDiagram, Sum.inr.injEq,
            reduceCtorEq, or_false, iff_false]
          intro hEq; have := qb.2; rw [hEq, hb] at this; exact Bool.false_ne_true this
  have hHportB_t : ∀ (q : {q : Fin N // Hbd q = true}) (hb : hasBufPort n m k Hbd q.1 = true),
      B.adjWires (nPortB q) = {wBufB ⟨q.1, hb⟩, wPortB q} := by
    intro q hb
    ext w; rw [B.mem_adjWires_iff (nPortB q) w, Finset.mem_insert, Finset.mem_singleton]
    cases w with
    | inl q' => simp [nPortB, wBufB, wPortB, hb, B, bufferedGraphStateDiagram]
    | inr w' => cases w' with
      | inl _ => simp [nPortB, wBufB, wPortB, B, bufferedGraphStateDiagram]
      | inr w'' => cases w'' with
        | inl q' => simp [nPortB, wBufB, wPortB, B, bufferedGraphStateDiagram]
        | inr qb =>
          simp only [nPortB, wBufB, wPortB, B, bufferedGraphStateDiagram, Sum.inr.injEq,
            reduceCtorEq, or_false, Subtype.ext_iff]
  let embWire : G.Wire ↪ B.Wire :=
    ⟨fun e ↦
      match e with
      | .inl q => wExtB q
      | .inr (.inl eb) => wEdgeB eb
      | .inr (.inr q) => wPortB q,
     fun e₁ e₂ h ↦ by
      cases e₁ with
      | inl _ =>
        cases e₂ with
        | inl _ => exact congrArg Sum.inl (Sum.inl.inj h)
        | inr w => cases w <;> nomatch h
      | inr w₁ => cases w₁ with
        | inl _ =>
          cases e₂ with
          | inl _ => nomatch h
          | inr w₂ =>
            cases w₂ with
            | inl _ => exact congrArg (Sum.inr ∘ Sum.inl) (Sum.inl.inj (Sum.inr.inj h))
            | inr _ => cases Sum.inr.inj h
        | inr _ =>
          cases e₂ with
          | inl _ => nomatch h
          | inr w₂ =>
            cases w₂ with
            | inl _ => cases Sum.inr.inj h
            | inr _ =>
              exact congrArg (Sum.inr ∘ Sum.inr) (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))⟩
  have hCoreMap : ∀ q : Fin N, B.adjWires (nCoreB q) = (G.adjWires (nCoreG q)).map embWire := by
    intro q
    ext w
    rw [B.mem_adjWires_iff (nCoreB q) w, Finset.mem_map]
    cases w with
    | inl q' =>
      constructor
      · intro h
        refine ⟨wExtG q', (G.mem_adjWires_iff (nCoreG q) _).mpr ?_, rfl⟩
        rcases h with ⟨rfl, hH⟩; exact ⟨rfl, hH⟩
      · rintro ⟨e, he, hEq⟩
        cases e with
        | inl q'' =>
          have hq := Sum.inl.inj hEq; subst hq
          rcases (G.mem_adjWires_iff (nCoreG q) _).mp he with ⟨rfl, hH⟩; exact ⟨rfl, hH⟩
        | inr w' => cases w' <;> nomatch hEq
    | inr w' =>
      cases w' with
      | inl eb =>
        rcases eb with ⟨e0, b⟩
        constructor
        · intro h
          cases b with
          | false => exact ⟨wEdgeG (e0, false), (G.mem_adjWires_iff (nCoreG q) _).mpr h, rfl⟩
          | true => exact ⟨wEdgeG (e0, true), (G.mem_adjWires_iff (nCoreG q) _).mpr h, rfl⟩
        · rintro ⟨e, he, hEq⟩
          cases e with
          | inl _ => nomatch hEq
          | inr e' => cases e' with
            | inl eb' =>
              have := Sum.inl.inj (Sum.inr.inj hEq); subst this
              cases b with
              | false => exact (G.mem_adjWires_iff (nCoreG q) _).mp he
              | true => exact (G.mem_adjWires_iff (nCoreG q) _).mp he
            | inr _ => nomatch hEq
      | inr w'' =>
        cases w'' with
        | inl q' =>
          constructor
          · intro h; exact ⟨wPortG q', (G.mem_adjWires_iff (nCoreG q) _).mpr h, rfl⟩
          · rintro ⟨e, he, hEq⟩
            cases e with
            | inl _ => nomatch hEq
            | inr e' => cases e' with
              | inl _ => nomatch hEq
              | inr q'' =>
                have := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj hEq)); subst this
                exact (G.mem_adjWires_iff (nCoreG q) _).mp he
        | inr _ =>
          simp only [nCoreB, B, bufferedGraphStateDiagram, false_iff, not_exists, not_and]
          intro e _ hEq
          cases e with
          | inl _ => nomatch hEq
          | inr e' => cases e' <;> nomatch hEq
  ext s
  rw [B.mem_boundaryWebSubspace_iff, G.mem_boundaryWebSubspace_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hbuf_eq : ∀ qb : {q : Fin N // hasBufPort n m k Hbd q = true},
        w.symplecticVec (wBufB qb) = w.symplecticVec (wExtB qb.1) := by
      intro qb
      have hsp : B.IsSpider (nBufB qb) := (B.isSpider_iff (nBufB qb)).mpr (.inl rfl)
      have hconds := (B.isPauliWeb_iff_conds w).mp hw
      have hAON := (B.condAllOrNothing_iff w).mp hconds.2.1 (nBufB qb) hsp
      have hPar := (B.condParity_iff w).mp hconds.2.2.1 (nBufB qb) hsp
      have hXeq : w.xVec (wBufB qb) = w.xVec (wExtB qb.1) := by
        rcases hAON with hno | hfull
        · have h1 := hno (wExtB qb.1) (by rw [hBuf_adj qb]; exact Finset.mem_insert_self _ _)
          have h2 := hno (wBufB qb) (by rw [hBuf_adj qb]; simp)
          rw [B.hasOppSupport_Z (ν := nBufB qb) rfl, hasXSupport_iff_ne_zero, not_not] at h1 h2
          rw [h1, h2]
        · have h1 := hfull (wExtB qb.1) (by rw [hBuf_adj qb]; exact Finset.mem_insert_self _ _)
          have h2 := hfull (wBufB qb) (by rw [hBuf_adj qb]; simp)
          rw [B.hasOppSupport_Z (ν := nBufB qb) rfl, hasXSupport_iff_eq_one] at h1 h2
          rw [h1, h2]
      have hZeq : w.zVec (wBufB qb) = w.zVec (wExtB qb.1) := by
        rw [B.condParityAt_iff] at hPar
        have hnotOdd : ¬ IsOddHalfPiMultiple (B.phase (nBufB qb)) := fun h ↦
          not_isPiMultiple_and_isOddHalfPiMultiple 0 ⟨isPiMultiple_zero, h⟩
        have hev := hPar.2 hnotOdd
        have hfilt : (B.adjWires (nBufB qb)).filter (B.hasSameSupport (nBufB qb) w) =
            (B.adjWires (nBufB qb)).filter (fun e ↦ w.zVec e ≠ 0) :=
          Finset.filter_congr fun e _ ↦ by
            rw [B.hasSameSupport_Z (ν := nBufB qb) rfl, hasZSupport_iff_ne_zero]
        rw [hfilt, card_filter_ne_zero_even_iff, hBuf_adj qb,
          Finset.sum_pair (by intro h; nomatch h)] at hev
        rcases zmod2_cases (w.zVec (wExtB qb.1)) with h1 | h1 <;>
          rcases zmod2_cases (w.zVec (wBufB qb)) with h2 | h2 <;> rw [h1, h2] at hev ⊢
        · exfalso; revert hev; decide
        · exfalso; revert hev; decide
      rw [PauliOp.symplecticVec_apply, PauliOp.symplecticVec_apply]
      exact Prod.ext hXeq hZeq
    refine ⟨dropW w, ?_, ?_⟩
    · have hconds := (B.isPauliWeb_iff_conds w).mp hw
      have hxD_ext : ∀ q, (dropW w).xVec (wExtG q) = w.xVec (wExtB q) := fun q ↦ by
        dsimp only [dropW]
        rw [ofLocalFactors_xVec]; exact congrArg Prod.fst (PauliOp.symplecticVec_apply w (wExtB q))
      have hzD_ext : ∀ q, (dropW w).zVec (wExtG q) = w.zVec (wExtB q) := fun q ↦ by
        dsimp only [dropW]
        rw [ofLocalFactors_zVec]; exact congrArg Prod.snd (PauliOp.symplecticVec_apply w (wExtB q))
      have hxD_edge : ∀ eb, (dropW w).xVec (wEdgeG eb) = w.xVec (wEdgeB eb) := fun eb ↦ by
        dsimp only [dropW]
        rw [ofLocalFactors_xVec]
        exact congrArg Prod.fst (PauliOp.symplecticVec_apply w (wEdgeB eb))
      have hzD_edge : ∀ eb, (dropW w).zVec (wEdgeG eb) = w.zVec (wEdgeB eb) := fun eb ↦ by
        dsimp only [dropW]
        rw [ofLocalFactors_zVec]
        exact congrArg Prod.snd (PauliOp.symplecticVec_apply w (wEdgeB eb))
      have hxD_port : ∀ q, (dropW w).xVec (wPortG q) = w.xVec (wPortB q) := fun q ↦ by
        dsimp only [dropW]
        rw [ofLocalFactors_xVec]; exact congrArg Prod.fst (PauliOp.symplecticVec_apply w (wPortB q))
      have hzD_port : ∀ q, (dropW w).zVec (wPortG q) = w.zVec (wPortB q) := fun q ↦ by
        dsimp only [dropW]
        rw [ofLocalFactors_zVec]; exact congrArg Prod.snd (PauliOp.symplecticVec_apply w (wPortB q))
      have hxD_emb : ∀ e : G.Wire, (dropW w).xVec e = w.xVec (embWire e) := fun e ↦ by
        cases e with
        | inl q => exact hxD_ext q
        | inr e' => cases e' with
          | inl eb => exact hxD_edge eb
          | inr q => exact hxD_port q
      have hzD_emb : ∀ e : G.Wire, (dropW w).zVec e = w.zVec (embWire e) := fun e ↦ by
        cases e with
        | inl q => exact hzD_ext q
        | inr e' => cases e' with
          | inl eb => exact hzD_edge eb
          | inr q => exact hzD_port q
      rw [G.isPauliWeb_iff_conds]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [G.condH_iff]
        intro ν w₁ w₂ hH hne hpair
        rw [G.isHGate_iff] at hH
        cases ν with
        | inl _ => nomatch hH
        | inr ν' =>
          cases ν' with
          | inl e =>
            have hpair' : ({wEdgeG (e, false), wEdgeG (e, true)} : Finset G.Wire) = {w₁, w₂} :=
              (hHedgeG e).symm.trans hpair
            have hw1 : w₁ = wEdgeG (e, false) ∨ w₁ = wEdgeG (e, true) := by
              have hm : w₁ ∈ ({w₁, w₂} : Finset G.Wire) := Finset.mem_insert_self _ _
              rw [← hpair', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
            have hw2 : w₂ = wEdgeG (e, false) ∨ w₂ = wEdgeG (e, true) := by
              have hm : w₂ ∈ ({w₁, w₂} : Finset G.Wire) := by simp
              rw [← hpair', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
            have hHB := (B.condH_iff w).mp hconds.1 (nEdgeB e)
              (wEdgeB (e, false)) (wEdgeB (e, true))
              ((B.isHGate_iff _).mpr rfl)
              (fun h ↦ Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)
              (hHedgeB e)
            rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
            · exact (hne rfl).elim
            · rw [hxD_edge, hzD_edge, hxD_edge, hzD_edge]; exact hHB
            · rw [hxD_edge, hzD_edge, hxD_edge, hzD_edge]; exact ⟨hHB.2.symm, hHB.1.symm⟩
            · exact (hne rfl).elim
          | inr q =>
            have hpair' : ({wExtG q.1, wPortG q} : Finset G.Wire) = {w₁, w₂} :=
              (hHportG q).symm.trans hpair
            have hw1 : w₁ = wExtG q.1 ∨ w₁ = wPortG q := by
              have hm : w₁ ∈ ({w₁, w₂} : Finset G.Wire) := Finset.mem_insert_self _ _
              rw [← hpair', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
            have hw2 : w₂ = wExtG q.1 ∨ w₂ = wPortG q := by
              have hm : w₂ ∈ ({w₁, w₂} : Finset G.Wire) := by simp
              rw [← hpair', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
            have hHB : w.xVec (wExtB q.1) = w.zVec (wPortB q) ∧
                w.zVec (wExtB q.1) = w.xVec (wPortB q) := by
              cases hb : hasBufPort n m k Hbd q.1 with
              | false =>
                exact (B.condH_iff w).mp hconds.1 (nPortB q) (wExtB q.1) (wPortB q)
                  ((B.isHGate_iff _).mpr rfl) (by intro h; nomatch h) (hHportB_f q hb)
              | true =>
                have h := (B.condH_iff w).mp hconds.1 (nPortB q) (wBufB ⟨q.1, hb⟩) (wPortB q)
                  ((B.isHGate_iff _).mpr rfl) (by intro h; nomatch h) (hHportB_t q hb)
                have hbeq := hbuf_eq ⟨q.1, hb⟩
                have hxEq := congrArg Prod.fst hbeq
                have hzEq := congrArg Prod.snd hbeq
                simp only [PauliOp.symplecticVec_apply] at hxEq hzEq
                rw [hxEq, hzEq] at h; exact h
            rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
            · exact (hne rfl).elim
            · rw [hxD_ext, hzD_ext, hxD_port, hzD_port]; exact hHB
            · rw [hxD_ext, hzD_ext, hxD_port, hzD_port]; exact ⟨hHB.2.symm, hHB.1.symm⟩
            · exact (hne rfl).elim
      · rw [G.condAllOrNothing_iff]
        intro ν hsp; rw [G.isSpider_iff] at hsp
        cases ν with
        | inr _ => rcases hsp with h | h <;> nomatch h
        | inl q =>
          have hAON := (B.condAllOrNothing_iff w).mp hconds.2.1 (nCoreB q)
            ((B.isSpider_iff (nCoreB q)).mpr (.inl rfl))
          rw [hCoreMap q] at hAON
          rcases hAON with hno | hfull
          · left; intro e he
            have h1 := hno (embWire e) (Finset.mem_map.mpr ⟨e, he, rfl⟩)
            change ¬ G.hasOppSupport (nCoreG q) (dropW w) e
            rw [G.hasOppSupport_Z (ν := nCoreG q) rfl, hasXSupport_iff_ne_zero, hxD_emb]
            rwa [B.hasOppSupport_Z (ν := nCoreB q) rfl, hasXSupport_iff_ne_zero] at h1
          · right; intro e he
            have h1 := hfull (embWire e) (Finset.mem_map.mpr ⟨e, he, rfl⟩)
            change G.hasOppSupport (nCoreG q) (dropW w) e
            rw [G.hasOppSupport_Z (ν := nCoreG q) rfl, hasXSupport_iff_ne_zero, hxD_emb]
            rwa [B.hasOppSupport_Z (ν := nCoreB q) rfl, hasXSupport_iff_ne_zero] at h1
      · rw [G.condParity_iff]
        intro ν hsp; rw [G.isSpider_iff] at hsp
        cases ν with
        | inr _ => rcases hsp with h | h <;> nomatch h
        | inl q =>
          have hPar := (B.condParity_iff w).mp hconds.2.2.1 (nCoreB q)
            ((B.isSpider_iff (nCoreB q)).mpr (.inl rfl))
          change G.CondParityAt (nCoreG q) (dropW w)
          rw [G.condParityAt_iff]; rw [B.condParityAt_iff] at hPar
          have hphEq : B.phase (nCoreB q) = G.phase (nCoreG q) := rfl
          rw [hphEq] at hPar
          have hcard : ((B.adjWires (nCoreB q)).filter (B.hasSameSupport (nCoreB q) w)).card =
              ((G.adjWires (nCoreG q)).filter (G.hasSameSupport (nCoreG q) (dropW w))).card := by
            rw [hCoreMap q, Finset.filter_map, Finset.card_map]
            congr 1; ext e
            simp only [Finset.mem_filter, Function.comp_apply, and_congr_right_iff]
            intro _
            rw [B.hasSameSupport_Z (ν := nCoreB q) rfl, G.hasSameSupport_Z (ν := nCoreG q) rfl,
              hasZSupport_iff_ne_zero, hasZSupport_iff_ne_zero, hzD_emb]
          have hnoOpp : (∀ e ∈ B.adjWires (nCoreB q), ¬ B.hasOppSupport (nCoreB q) w e) ↔
              (∀ e ∈ G.adjWires (nCoreG q), ¬ G.hasOppSupport (nCoreG q) (dropW w) e) := by
            rw [hCoreMap q]
            simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
            refine forall₂_congr fun e _ ↦ ?_
            rw [B.hasOppSupport_Z (ν := nCoreB q) rfl, G.hasOppSupport_Z (ν := nCoreG q) rfl,
              hasXSupport_iff_ne_zero, hasXSupport_iff_ne_zero, hxD_emb]
          rwa [hcard, hnoOpp] at hPar
      · rw [G.condClifford_iff]
        intro ν hsp hopp; rw [G.isSpider_iff] at hsp
        cases ν with
        | inr _ => rcases hsp with h | h <;> nomatch h
        | inl q =>
          obtain ⟨e, he, ho⟩ := hopp
          refine (B.condClifford_iff w).mp hconds.2.2.2 (nCoreB q)
            ((B.isSpider_iff (nCoreB q)).mpr (.inl rfl))
            ⟨embWire e, by rw [hCoreMap q]; exact Finset.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
          rw [B.hasOppSupport_Z (ν := nCoreB q) rfl, hasXSupport_iff_ne_zero, ← hxD_emb]
          change G.hasOppSupport (nCoreG q) (dropW w) e at ho
          rwa [G.hasOppSupport_Z (ν := nCoreG q) rfl, hasXSupport_iff_ne_zero] at ho
    · funext p
      cases p with
      | inl i =>
        rw [G.boundarySymplectic_inl, B.boundarySymplectic_inl,
          PauliOp.symplecticVec_apply, PauliOp.symplecticVec_apply]
        change ((dropW w).xVec (wExtG (finSumFinEquiv (.inl i))),
          (dropW w).zVec (wExtG (finSumFinEquiv (.inl i)))) =
          (w.xVec (wExtB (finSumFinEquiv (.inl i))), w.zVec (wExtB (finSumFinEquiv (.inl i))))
        dsimp only [dropW]
        rw [ofLocalFactors_xVec, ofLocalFactors_zVec]
        exact PauliOp.symplecticVec_apply w (wExtB (finSumFinEquiv (.inl i)))
      | inr j =>
        rw [G.boundarySymplectic_inr, B.boundarySymplectic_inr,
          PauliOp.symplecticVec_apply, PauliOp.symplecticVec_apply]
        change ((dropW w).xVec (wExtG (finSumFinEquiv (.inr j))),
          (dropW w).zVec (wExtG (finSumFinEquiv (.inr j)))) =
          (w.xVec (wExtB (finSumFinEquiv (.inr j))), w.zVec (wExtB (finSumFinEquiv (.inr j))))
        dsimp only [dropW]
        rw [ofLocalFactors_xVec, ofLocalFactors_zVec]
        exact PauliOp.symplecticVec_apply w (wExtB (finSumFinEquiv (.inr j)))
  · rintro ⟨w, hw, rfl⟩
    refine ⟨liftW w, ?_, ?_⟩
    · have hconds := (G.isPauliWeb_iff_conds w).mp hw
      have hxL_ext : ∀ q, (liftW w).xVec (wExtB q) = w.xVec (wExtG q) := fun q ↦ by
        dsimp only [liftW]
        rw [ofLocalFactors_xVec]; exact congrArg Prod.fst (PauliOp.symplecticVec_apply w (wExtG q))
      have hzL_ext : ∀ q, (liftW w).zVec (wExtB q) = w.zVec (wExtG q) := fun q ↦ by
        dsimp only [liftW]
        rw [ofLocalFactors_zVec]; exact congrArg Prod.snd (PauliOp.symplecticVec_apply w (wExtG q))
      have hxL_edge : ∀ eb, (liftW w).xVec (wEdgeB eb) = w.xVec (wEdgeG eb) := fun eb ↦ by
        dsimp only [liftW]
        rw [ofLocalFactors_xVec]
        exact congrArg Prod.fst (PauliOp.symplecticVec_apply w (wEdgeG eb))
      have hzL_edge : ∀ eb, (liftW w).zVec (wEdgeB eb) = w.zVec (wEdgeG eb) := fun eb ↦ by
        dsimp only [liftW]
        rw [ofLocalFactors_zVec]
        exact congrArg Prod.snd (PauliOp.symplecticVec_apply w (wEdgeG eb))
      have hxL_port : ∀ q, (liftW w).xVec (wPortB q) = w.xVec (wPortG q) := fun q ↦ by
        dsimp only [liftW]
        rw [ofLocalFactors_xVec]; exact congrArg Prod.fst (PauliOp.symplecticVec_apply w (wPortG q))
      have hzL_port : ∀ q, (liftW w).zVec (wPortB q) = w.zVec (wPortG q) := fun q ↦ by
        dsimp only [liftW]
        rw [ofLocalFactors_zVec]; exact congrArg Prod.snd (PauliOp.symplecticVec_apply w (wPortG q))
      have hxL_buf : ∀ qb, (liftW w).xVec (wBufB qb) = w.xVec (wExtG qb.1) := fun qb ↦ by
        dsimp only [liftW]
        rw [ofLocalFactors_xVec]
        exact congrArg Prod.fst (PauliOp.symplecticVec_apply w (wExtG qb.1))
      have hzL_buf : ∀ qb, (liftW w).zVec (wBufB qb) = w.zVec (wExtG qb.1) := fun qb ↦ by
        dsimp only [liftW]
        rw [ofLocalFactors_zVec]
        exact congrArg Prod.snd (PauliOp.symplecticVec_apply w (wExtG qb.1))
      have hxL_emb : ∀ e : G.Wire, (liftW w).xVec (embWire e) = w.xVec e := fun e ↦ by
        cases e with
        | inl q => exact hxL_ext q
        | inr e' => cases e' with
          | inl eb => exact hxL_edge eb
          | inr q => exact hxL_port q
      have hzL_emb : ∀ e : G.Wire, (liftW w).zVec (embWire e) = w.zVec e := fun e ↦ by
        cases e with
        | inl q => exact hzL_ext q
        | inr e' => cases e' with
          | inl eb => exact hzL_edge eb
          | inr q => exact hzL_port q
      rw [B.isPauliWeb_iff_conds]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [B.condH_iff]
        intro ν w₁ w₂ hH hne hpair
        rw [B.isHGate_iff] at hH
        cases ν with
        | inl _ => nomatch hH
        | inr ν' =>
          cases ν' with
          | inl e =>
            have hpair' : ({wEdgeB (e, false), wEdgeB (e, true)} : Finset B.Wire) = {w₁, w₂} :=
              (hHedgeB e).symm.trans hpair
            have hw1 : w₁ = wEdgeB (e, false) ∨ w₁ = wEdgeB (e, true) := by
              have hm : w₁ ∈ ({w₁, w₂} : Finset B.Wire) := Finset.mem_insert_self _ _
              rw [← hpair', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
            have hw2 : w₂ = wEdgeB (e, false) ∨ w₂ = wEdgeB (e, true) := by
              have hm : w₂ ∈ ({w₁, w₂} : Finset B.Wire) := by simp
              rw [← hpair', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
            have hHG := (G.condH_iff w).mp hconds.1 (nEdgeG e)
              (wEdgeG (e, false)) (wEdgeG (e, true))
              ((G.isHGate_iff _).mpr rfl)
              (fun h ↦ Bool.false_ne_true (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2)
              (hHedgeG e)
            rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
            · exact (hne rfl).elim
            · rw [hxL_edge, hzL_edge, hxL_edge, hzL_edge]; exact hHG
            · rw [hxL_edge, hzL_edge, hxL_edge, hzL_edge]; exact ⟨hHG.2.symm, hHG.1.symm⟩
            · exact (hne rfl).elim
          | inr ν'' =>
            cases ν'' with
            | inr _ => nomatch hH
            | inl q =>
              have hHG := (G.condH_iff w).mp hconds.1 (nPortG q) (wExtG q.1) (wPortG q)
                ((G.isHGate_iff _).mpr rfl) (by intro h; nomatch h) (hHportG q)
              cases hb : hasBufPort n m k Hbd q.1 with
              | false =>
                have hpair' : ({wExtB q.1, wPortB q} : Finset B.Wire) = {w₁, w₂} :=
                  (hHportB_f q hb).symm.trans hpair
                have hw1 : w₁ = wExtB q.1 ∨ w₁ = wPortB q := by
                  have hm : w₁ ∈ ({w₁, w₂} : Finset B.Wire) := Finset.mem_insert_self _ _
                  rw [← hpair', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
                have hw2 : w₂ = wExtB q.1 ∨ w₂ = wPortB q := by
                  have hm : w₂ ∈ ({w₁, w₂} : Finset B.Wire) := by simp
                  rw [← hpair', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
                rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
                · exact (hne rfl).elim
                · rw [hxL_ext, hzL_ext, hxL_port, hzL_port]; exact hHG
                · rw [hxL_ext, hzL_ext, hxL_port, hzL_port]; exact ⟨hHG.2.symm, hHG.1.symm⟩
                · exact (hne rfl).elim
              | true =>
                have hpair' : ({wBufB ⟨q.1, hb⟩, wPortB q} : Finset B.Wire) = {w₁, w₂} :=
                  (hHportB_t q hb).symm.trans hpair
                have hw1 : w₁ = wBufB ⟨q.1, hb⟩ ∨ w₁ = wPortB q := by
                  have hm : w₁ ∈ ({w₁, w₂} : Finset B.Wire) := Finset.mem_insert_self _ _
                  rw [← hpair', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
                have hw2 : w₂ = wBufB ⟨q.1, hb⟩ ∨ w₂ = wPortB q := by
                  have hm : w₂ ∈ ({w₁, w₂} : Finset B.Wire) := by simp
                  rw [← hpair', Finset.mem_insert, Finset.mem_singleton] at hm; exact hm
                rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
                · exact (hne rfl).elim
                · rw [hxL_buf, hzL_buf, hxL_port, hzL_port]; exact hHG
                · rw [hxL_buf, hzL_buf, hxL_port, hzL_port]; exact ⟨hHG.2.symm, hHG.1.symm⟩
                · exact (hne rfl).elim
      · rw [B.condAllOrNothing_iff]
        intro ν hsp; rw [B.isSpider_iff] at hsp
        cases ν with
        | inl q =>
          have hAON := (G.condAllOrNothing_iff w).mp hconds.2.1 (nCoreG q)
            ((G.isSpider_iff (nCoreG q)).mpr (.inl rfl))
          change (∀ e ∈ B.adjWires (nCoreB q), ¬ B.hasOppSupport (nCoreB q) (liftW w) e) ∨
            (∀ e ∈ B.adjWires (nCoreB q), B.hasOppSupport (nCoreB q) (liftW w) e)
          rw [hCoreMap q]
          rcases hAON with hno | hfull
          · left; intro e he
            obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
            have h1 := hno e' he'
            rw [B.hasOppSupport_Z (ν := nCoreB q) rfl, hasXSupport_iff_ne_zero, hxL_emb]
            rwa [G.hasOppSupport_Z (ν := nCoreG q) rfl, hasXSupport_iff_ne_zero] at h1
          · right; intro e he
            obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
            have h1 := hfull e' he'
            rw [B.hasOppSupport_Z (ν := nCoreB q) rfl, hasXSupport_iff_ne_zero, hxL_emb]
            rwa [G.hasOppSupport_Z (ν := nCoreG q) rfl, hasXSupport_iff_ne_zero] at h1
        | inr ν' =>
          cases ν' with
          | inl _ => rcases hsp with h | h <;> nomatch h
          | inr ν'' =>
            cases ν'' with
            | inl _ => rcases hsp with h | h <;> nomatch h
            | inr qb =>
              change (∀ e ∈ B.adjWires (nBufB qb), ¬ B.hasOppSupport (nBufB qb) (liftW w) e) ∨
                (∀ e ∈ B.adjWires (nBufB qb), B.hasOppSupport (nBufB qb) (liftW w) e)
              by_cases hx0 : w.xVec (wExtG qb.1) = 0
              · left; intro e he
                rw [hBuf_adj qb, Finset.mem_insert, Finset.mem_singleton] at he
                rw [B.hasOppSupport_Z (ν := nBufB qb) rfl, hasXSupport_iff_ne_zero, not_not]
                rcases he with rfl | rfl
                · rw [hxL_ext]; exact hx0
                · rw [hxL_buf]; exact hx0
              · right; intro e he
                rw [hBuf_adj qb, Finset.mem_insert, Finset.mem_singleton] at he
                rw [B.hasOppSupport_Z (ν := nBufB qb) rfl, hasXSupport_iff_ne_zero]
                rcases he with rfl | rfl
                · rw [hxL_ext]; exact hx0
                · rw [hxL_buf]; exact hx0
      · rw [B.condParity_iff]
        intro ν hsp; rw [B.isSpider_iff] at hsp
        cases ν with
        | inl q =>
          have hPar := (G.condParity_iff w).mp hconds.2.2.1 (nCoreG q)
            ((G.isSpider_iff (nCoreG q)).mpr (.inl rfl))
          change B.CondParityAt (nCoreB q) (liftW w)
          rw [B.condParityAt_iff]; rw [G.condParityAt_iff] at hPar
          have hphEq : B.phase (nCoreB q) = G.phase (nCoreG q) := rfl
          rw [hphEq]
          have hcard :
              ((B.adjWires (nCoreB q)).filter (B.hasSameSupport (nCoreB q) (liftW w))).card =
              ((G.adjWires (nCoreG q)).filter (G.hasSameSupport (nCoreG q) w)).card := by
            rw [hCoreMap q, Finset.filter_map, Finset.card_map]
            congr 1; ext e
            simp only [Finset.mem_filter, Function.comp_apply, and_congr_right_iff]
            intro _
            rw [B.hasSameSupport_Z (ν := nCoreB q) rfl, G.hasSameSupport_Z (ν := nCoreG q) rfl,
              hasZSupport_iff_ne_zero, hasZSupport_iff_ne_zero, hzL_emb]
          have hnoOpp : (∀ e ∈ B.adjWires (nCoreB q), ¬ B.hasOppSupport (nCoreB q) (liftW w) e) ↔
              (∀ e ∈ G.adjWires (nCoreG q), ¬ G.hasOppSupport (nCoreG q) w e) := by
            rw [hCoreMap q]
            simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
            refine forall₂_congr fun e _ ↦ ?_
            rw [B.hasOppSupport_Z (ν := nCoreB q) rfl, G.hasOppSupport_Z (ν := nCoreG q) rfl,
              hasXSupport_iff_ne_zero, hasXSupport_iff_ne_zero, hxL_emb]
          rwa [hcard, hnoOpp]
        | inr ν' =>
          cases ν' with
          | inl _ => rcases hsp with h | h <;> nomatch h
          | inr ν'' =>
            cases ν'' with
            | inl _ => rcases hsp with h | h <;> nomatch h
            | inr qb =>
              change B.CondParityAt (nBufB qb) (liftW w)
              rw [B.condParityAt_iff]
              have hnotOdd : ¬ IsOddHalfPiMultiple (B.phase (nBufB qb)) := fun h ↦
                not_isPiMultiple_and_isOddHalfPiMultiple 0 ⟨isPiMultiple_zero, h⟩
              refine ⟨fun h ↦ (hnotOdd h).elim, fun _ ↦ ?_⟩
              have hfilt : (B.adjWires (nBufB qb)).filter (B.hasSameSupport (nBufB qb) (liftW w)) =
                  (B.adjWires (nBufB qb)).filter (fun e ↦ (liftW w).zVec e ≠ 0) :=
                Finset.filter_congr fun e _ ↦ by
                  rw [B.hasSameSupport_Z (ν := nBufB qb) rfl, hasZSupport_iff_ne_zero]
              rw [hfilt, card_filter_ne_zero_even_iff, hBuf_adj qb,
                Finset.sum_pair (by intro h; nomatch h), hzL_ext, hzL_buf]
              exact zmod2_add_self _
      · rw [B.condClifford_iff]
        intro ν hsp hopp; rw [B.isSpider_iff] at hsp
        cases ν with
        | inl q =>
          obtain ⟨e, he, ho⟩ := hopp
          change e ∈ B.adjWires (nCoreB q) at he
          rw [hCoreMap q] at he
          obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
          refine (G.condClifford_iff w).mp hconds.2.2.2 (nCoreG q)
            ((G.isSpider_iff (nCoreG q)).mpr (.inl rfl)) ⟨e', he', ?_⟩
          rw [G.hasOppSupport_Z (ν := nCoreG q) rfl, hasXSupport_iff_ne_zero, ← hxL_emb]
          change B.hasOppSupport (nCoreB q) (liftW w) (embWire e') at ho
          rwa [B.hasOppSupport_Z (ν := nCoreB q) rfl, hasXSupport_iff_ne_zero] at ho
        | inr ν' =>
          cases ν' with
          | inl _ => rcases hsp with h | h <;> nomatch h
          | inr ν'' =>
            cases ν'' with
            | inl _ => rcases hsp with h | h <;> nomatch h
            | inr _ => exact isCliffordPhase_zero
    · funext p
      cases p with
      | inl i =>
        rw [B.boundarySymplectic_inl, G.boundarySymplectic_inl,
          PauliOp.symplecticVec_apply, PauliOp.symplecticVec_apply]
        change ((liftW w).xVec (wExtB (finSumFinEquiv (.inl i))),
          (liftW w).zVec (wExtB (finSumFinEquiv (.inl i)))) =
          (w.xVec (wExtG (finSumFinEquiv (.inl i))), w.zVec (wExtG (finSumFinEquiv (.inl i))))
        dsimp only [liftW]
        rw [ofLocalFactors_xVec, ofLocalFactors_zVec]
        exact PauliOp.symplecticVec_apply w (wExtG (finSumFinEquiv (.inl i)))
      | inr j =>
        rw [B.boundarySymplectic_inr, G.boundarySymplectic_inr,
          PauliOp.symplecticVec_apply, PauliOp.symplecticVec_apply]
        change ((liftW w).xVec (wExtB (finSumFinEquiv (.inr j))),
          (liftW w).zVec (wExtB (finSumFinEquiv (.inr j)))) =
          (w.xVec (wExtG (finSumFinEquiv (.inr j))), w.zVec (wExtG (finSumFinEquiv (.inr j))))
        dsimp only [liftW]
        rw [ofLocalFactors_xVec, ofLocalFactors_zVec]
        exact PauliOp.symplecticVec_apply w (wExtG (finSumFinEquiv (.inr j)))

end ZXDiagram

end Papers.arxiv_2603_09580
