module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Yordzhev, "On A. V. Anisimov's
   problem for finding a polynomial algorithm checking inclusion of context-free languages in
   group languages", arXiv:2602.18305 (v1), https://arxiv.org/abs/2602.18305, DOI:
   https://doi.org/10.2298/FIL2412157Y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18305.Defs
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA

import PaperLib.Computability.ContextFree.Closure
public import Papers.arxiv_2602_18305.GraphRepresentation

/-!
# Chomsky–Schützenberger Theorem via Transition Diagrams

This module formalizes Theorem 3.5 (`\label{Chomskyth}`, Chomsky–Schützenberger Theorem) from
Section 3 of Krasimir Yordzhev, *"On A. V. Anisimov's problem for finding a polynomial algorithm
checking inclusion of context-free languages in group languages"*, `arXiv:2602.18305v1`
(*Filomat* 38(12), 2024, pp. 4157–4166).

## Main definitions and results

- `chomskySchutzenberger`: a language $L \subseteq \Sigma^*$ is context-free if and only if
  there exist a positive integer $n$, a regular language $L_1$ over $2n$ bracket letters, and a
  free-monoid homomorphism $h : (\mathrm{Fin}\ n \oplus \mathrm{Fin}\ n)^* \to \Sigma^*$ such
  that $L = h(\mathfrak{D}_{2n} \cap L_1)$.
- `chomskySchutzenberger_nonvacuous`: non-vacuity witness for Theorem 3.5 on `Bool`.
-/

public section

namespace Papers.arxiv_2602_18305

open TauCeti
open RestrictedDyckMonoid

private def csWalkTrace {T : Type*} {g : ContextFreeGrammar T} {n : ℕ}
    (ntIdx : g.NT → Fin n)
    (ruleIdx : (r : ContextFreeRule T g.NT) → r ∈ g.rules → Fin n)
    {u v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v) : List (Fin n ⊕ Fin n) :=
  @Quiver.Path.rec (GraphVertex g.NT) ⟨DiagramArc g⟩ u
    (fun _ _ => List (Fin n ⊕ Fin n))
    []
    (fun {_ _} _ e acc => acc ++ match e with
      | .termArc r hr _ _ => [.inl (ruleIdx r hr), .inr (ruleIdx r hr)]
      | .epsArc r hr _ => [.inl (ruleIdx r hr), .inr (ruleIdx r hr)]
      | .binLeftArc _ _ _ C _ => [.inl (ntIdx C)]
      | .binRightArc _ _ _ C _ => [.inr (ntIdx C)])
    v π

private lemma csWalkTrace_nil {T : Type*} {g : ContextFreeGrammar T} {n : ℕ}
    (ntIdx : g.NT → Fin n)
    (ruleIdx : (r : ContextFreeRule T g.NT) → r ∈ g.rules → Fin n)
    (u : GraphVertex g.NT) :
    csWalkTrace ntIdx ruleIdx (ArrowWalk.nil u : ArrowWalk (DiagramArc g) u u) = [] :=
  rfl

private lemma csWalkTrace_cons {T : Type*} {g : ContextFreeGrammar T} {n : ℕ}
    (ntIdx : g.NT → Fin n)
    (ruleIdx : (r : ContextFreeRule T g.NT) → r ∈ g.rules → Fin n)
    {u v w : GraphVertex g.NT}
    (p : ArrowWalk (DiagramArc g) u v) (e : DiagramArc g v w) :
    csWalkTrace ntIdx ruleIdx (p.cons e) = csWalkTrace ntIdx ruleIdx p ++ match e with
      | .termArc r hr _ _ => [.inl (ruleIdx r hr), .inr (ruleIdx r hr)]
      | .epsArc r hr _ => [.inl (ruleIdx r hr), .inr (ruleIdx r hr)]
      | .binLeftArc _ _ _ C _ => [.inl (ntIdx C)]
      | .binRightArc _ _ _ C _ => [.inr (ntIdx C)] := by
  cases e <;> rfl

/-- **Theorem 3.5 (`\label{Chomskyth}`, Chomsky–Schützenberger Theorem)**: A language
$L \subseteq \Sigma^*$ is context-free if and only if there exist a positive integer $n$, a
regular language $L_1$ over $2n$ bracket letters, and a free-monoid homomorphism
$h : (\mathrm{Fin}\ n \oplus \mathrm{Fin}\ n)^* \to \Sigma^*$ such that
$L = h(\mathfrak{D}_{2n} \cap L_1)$.
Proved constructively from Theorem 3.3 (`mem_languageAt_iff_exists_walk`) via `NFA.toDFA`. -/
theorem chomskySchutzenberger {T : Type*} (L : Language T) :
    L.IsContextFree ↔
      ∃ (n : ℕ) (L₁ : Language (Fin n ⊕ Fin n))
        (h : FreeMonoid (Fin n ⊕ Fin n) →* FreeMonoid T),
        0 < n ∧ L₁.IsRegular ∧
        L = { α : List T |
          ∃ w ∈ restrictedDyckLanguage (Fin n) ⊓ L₁,
            h (FreeMonoid.ofList w) = FreeMonoid.ofList α } := by
  refine ⟨fun hL => ?_, ?_⟩
  · classical
    obtain ⟨g, ⟨instNT⟩, hweak, rfl⟩ := hL.exists_weakCNF_fintype
    let _ : Fintype g.NT := instNT
    let nNT : ℕ := Fintype.card g.NT
    let nR : ℕ := Fintype.card g.rules
    let n : ℕ := nNT + nR + 1
    let eNT : g.NT ≃ Fin nNT := Fintype.equivFin g.NT
    let eR : { r // r ∈ g.rules } ≃ Fin nR := Fintype.equivFin g.rules
    let ntIdx (C : g.NT) : Fin n :=
      Fin.castSucc (Fin.castAdd nR (eNT C))
    let ruleIdx (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) : Fin n :=
      Fin.castSucc (Fin.natAdd nNT (eR ⟨r, hr⟩))
    have hntIdx_inj : Function.Injective ntIdx := by
      intro C₁ C₂ h
      exact eNT.injective (Fin.castAdd_injective nNT nR (Fin.castSucc_injective (nNT + nR) h))
    have hruleIdx_inj : ∀ {r₁ r₂ : ContextFreeRule T g.NT} {hr₁ : r₁ ∈ g.rules}
        {hr₂ : r₂ ∈ g.rules}, ruleIdx r₁ hr₁ = ruleIdx r₂ hr₂ → r₁ = r₂ := by
      intro r₁ r₂ hr₁ hr₂ h
      have h1 := Fin.natAdd_injective nR nNT (Fin.castSucc_injective (nNT + nR) h)
      exact congrArg Subtype.val (eR.injective h1)
    have hnt_ne_rule : ∀ (C : g.NT) (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules),
        ntIdx C ≠ ruleIdx r hr := by
      intro C r hr h
      have h1 := Fin.castSucc_injective _ h
      have hlt : (eNT C).1 < nNT := (eNT C).2
      have hge : nNT ≤ nNT + (eR ⟨r, hr⟩).1 := Nat.le_add_right _ _
      have hval := congrArg Fin.val h1
      simp at hval
      omega
    let φ : Fin n ⊕ Fin n → FreeMonoid T
      | .inl i =>
        if h : ∃ r : { r // r ∈ g.rules }, ruleIdx r.1 r.2 = i ∧
            ∃ a : T, r.1.output = [.terminal a] then
          FreeMonoid.ofList [Classical.choose (Classical.choose_spec h).2]
        else 1
      | .inr _ => 1
    let h : FreeMonoid (Fin n ⊕ Fin n) →* FreeMonoid T := FreeMonoid.lift φ
    let Q := Option (GraphVertex g.NT)
    let stV (v : GraphVertex g.NT) : Q := some v
    let stMid : Q := none
    let step : Q → Fin n ⊕ Fin n → Set Q
      | some (.some A), .inl i =>
        { q | ∃ (r : { r // r ∈ g.rules }) (B C : g.NT),
            ntIdx C = i ∧ r.1.input = A ∧ r.1.output = [.nonterminal B, .nonterminal C] ∧
            q = stV (.some B) } ∪
        { q | ∃ r : { r // r ∈ g.rules },
            ruleIdx r.1 r.2 = i ∧ r.1.input = A ∧
            (r.1.output = [] ∨ ∃ a : T, r.1.output = [.terminal a]) ∧ q = stMid }
      | none, .inr i =>
        { q | ∃ r : { r // r ∈ g.rules },
            ruleIdx r.1 r.2 = i ∧
            (r.1.output = [] ∨ ∃ a : T, r.1.output = [.terminal a]) ∧ q = stV .none }
      | some .none, .inr i =>
        { q | ∃ (r : { r // r ∈ g.rules }) (B C : g.NT),
            ntIdx C = i ∧ r.1.output = [.nonterminal B, .nonterminal C] ∧
            q = stV (.some C) }
      | _, _ => ∅
    let d : NFA (Fin n ⊕ Fin n) Q :=
      { step := step
        start := {stV (.some g.initial)}
        accept := {stV .none} }
    have hφ_term : ∀ (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules) (a : T)
        (ha : r.output = [.terminal a]),
        φ (.inl (ruleIdx r hr)) = FreeMonoid.ofList [a] := by
      intro r hr a ha
      have hex : ∃ r' : { r // r ∈ g.rules }, ruleIdx r'.1 r'.2 = ruleIdx r hr ∧
          ∃ a' : T, r'.1.output = [.terminal a'] := ⟨⟨r, hr⟩, rfl, a, ha⟩
      simp only [φ, hex, ↓reduceDIte]
      have hch_eq : Classical.choose hex = ⟨r, hr⟩ :=
        Subtype.ext (hruleIdx_inj (Classical.choose_spec hex).1)
      have hch_val : (Classical.choose hex).1 = r := congrArg Subtype.val hch_eq
      have ha_eq : Classical.choose (Classical.choose_spec hex).2 = a := by
        have hspec : r.output =
            [Symbol.terminal (Classical.choose (Classical.choose_spec hex).2)] := by
          convert Classical.choose_spec (Classical.choose_spec hex).2 using 1
          exact congrArg ContextFreeRule.output hch_val.symm
        rw [ha] at hspec
        exact Symbol.terminal.inj (List.cons.inj hspec).1.symm
      rw [ha_eq]
    have hφ_eps : ∀ (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
        (h0 : r.output = []), φ (.inl (ruleIdx r hr)) = 1 := by
      intro r hr h0
      have hnex : ¬ ∃ r' : { r // r ∈ g.rules }, ruleIdx r'.1 r'.2 = ruleIdx r hr ∧
          ∃ a' : T, r'.1.output = [.terminal a'] := by
        rintro ⟨r', hr', a', ha'⟩
        have heq : r'.1 = r := hruleIdx_inj hr'
        rw [heq, h0] at ha'
        cases ha'
      simp only [φ, hnex, ↓reduceDIte]
    have hφ_nt : ∀ C : g.NT, φ (.inl (ntIdx C)) = 1 := by
      intro C
      have hnex : ¬ ∃ r' : { r // r ∈ g.rules }, ruleIdx r'.1 r'.2 = ntIdx C ∧
          ∃ a' : T, r'.1.output = [.terminal a'] := by
        rintro ⟨r', hr', _⟩
        exact hnt_ne_rule C r'.1 r'.2 hr'.symm
      simp only [φ, hnex, ↓reduceDIte]
    let walkTrace {u v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v) :
        List (Fin n ⊕ Fin n) :=
      csWalkTrace ntIdx ruleIdx π
    let projNT : Fin n ⊕ Fin n → List (g.NT ⊕ g.NT)
      | .inl i =>
        if h : ∃ C : g.NT, ntIdx C = i then [.inl (Classical.choose h)] else []
      | .inr i =>
        if h : ∃ C : g.NT, ntIdx C = i then [.inr (Classical.choose h)] else []
    have hproj_nt : ∀ C : g.NT,
        projNT (.inl (ntIdx C)) = [.inl C] ∧ projNT (.inr (ntIdx C)) = [.inr C] := by
      intro C
      have hex : ∃ C' : g.NT, ntIdx C' = ntIdx C := ⟨C, rfl⟩
      have hch : Classical.choose hex = C := hntIdx_inj (Classical.choose_spec hex)
      simp [projNT, hex, hch]
    have hproj_rule : ∀ (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules),
        projNT (.inl (ruleIdx r hr)) = [] ∧ projNT (.inr (ruleIdx r hr)) = [] := by
      intro r hr
      have hnex : ¬ ∃ C : g.NT, ntIdx C = ruleIdx r hr := by
        rintro ⟨C, hC⟩; exact hnt_ne_rule C r hr hC
      simp [projNT, hnex]
    have htrace_props : ∀ {u v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v),
        stV v ∈ d.evalFrom {stV u} (walkTrace π) ∧
        h (FreeMonoid.ofList (walkTrace π)) = FreeMonoid.ofList (walkTerminalWord π) ∧
        (walkTrace π).flatMap projNT = walkDyckWord π := by
      intro u v π
      induction π with
      | nil => simp [walkTrace, csWalkTrace_nil, h]
      | cons p e ih =>
        obtain ⟨hstep, hh, hdy⟩ := ih
        cases e with
        | termArc r hr a ha =>
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
            refine ⟨stV (.some r.input), hstep, ?_⟩
            rw [NFA.evalFrom_cons, NFA.evalFrom_singleton,
              NFA.mem_stepSet, NFA.stepSet_singleton]
            refine ⟨stMid, Or.inr ⟨⟨r, hr⟩, rfl, rfl, Or.inr ⟨a, ha⟩, rfl⟩, ?_⟩
            exact ⟨⟨r, hr⟩, rfl, Or.inr ⟨a, ha⟩, rfl⟩
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, FreeMonoid.ofList_append, map_mul, hh,
              walkTerminalWord_cons_termArc, FreeMonoid.ofList_append]
            simp only [h, FreeMonoid.lift_ofList, List.map_cons, List.map_nil, List.prod_cons,
              List.prod_nil, mul_one, hφ_term r hr a ha, φ]
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, List.flatMap_append, hdy, walkDyckWord_cons_termArc]
            simp [hproj_rule r hr]
        | epsArc r hr h0 =>
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
            refine ⟨stV (.some r.input), hstep, ?_⟩
            rw [NFA.evalFrom_cons, NFA.evalFrom_singleton,
              NFA.mem_stepSet, NFA.stepSet_singleton]
            refine ⟨stMid, Or.inr ⟨⟨r, hr⟩, rfl, rfl, Or.inl h0, rfl⟩, ?_⟩
            exact ⟨⟨r, hr⟩, rfl, Or.inl h0, rfl⟩
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, FreeMonoid.ofList_append, map_mul, hh,
              walkTerminalWord_cons_epsArc]
            simp only [h, FreeMonoid.lift_ofList, List.map_cons, List.map_nil, List.prod_cons,
              List.prod_nil, mul_one, hφ_eps r hr h0, φ]
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, List.flatMap_append, hdy, walkDyckWord_cons_epsArc]
            simp [hproj_rule r hr]
        | binLeftArc r hr B C hBC =>
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
            refine ⟨stV (.some r.input), hstep, ?_⟩
            rw [NFA.evalFrom_singleton, NFA.stepSet_singleton]
            exact Or.inl ⟨⟨r, hr⟩, B, C, rfl, rfl, hBC, rfl⟩
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, FreeMonoid.ofList_append, map_mul, hh,
              walkTerminalWord_cons_binLeftArc]
            simp [h, hφ_nt C]
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, List.flatMap_append, hdy, walkDyckWord_cons_binLeftArc]
            simp [(hproj_nt C).1]
        | binRightArc r hr B C hBC =>
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
            refine ⟨stV .none, hstep, ?_⟩
            rw [NFA.evalFrom_singleton, NFA.stepSet_singleton]
            exact ⟨⟨r, hr⟩, B, C, rfl, hBC, rfl⟩
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, FreeMonoid.ofList_append, map_mul, hh,
              walkTerminalWord_cons_binRightArc]
            simp [h, φ]
          · dsimp only [walkTrace]
            rw [csWalkTrace_cons, List.flatMap_append, hdy, walkDyckWord_cons_binRightArc]
            simp [(hproj_nt C).2]
    have hrun_to_walk : ∀ (w : List (Fin n ⊕ Fin n)) (u : GraphVertex g.NT),
        (∀ v : GraphVertex g.NT, stV v ∈ d.evalFrom {stV u} w →
          ∃ π : ArrowWalk (DiagramArc g) u v,
            h (FreeMonoid.ofList w) = FreeMonoid.ofList (walkTerminalWord π) ∧
            w.flatMap projNT = walkDyckWord π) ∧
        (stMid ∈ d.evalFrom {stV u} w →
          ∃ (A : g.NT) (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules)
            (π : ArrowWalk (DiagramArc g) u (.some A)),
            r.input = A ∧ (r.output = [] ∨ ∃ a : T, r.output = [.terminal a]) ∧
            h (FreeMonoid.ofList w) =
              FreeMonoid.ofList (walkTerminalWord π) * φ (.inl (ruleIdx r hr)) ∧
            w.flatMap projNT = walkDyckWord π) := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        intro u
        refine ⟨fun v hv => ?_, fun hm => ?_⟩
        · simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, stV] at hv
          obtain rfl := Option.some.inj hv
          exact ⟨ArrowWalk.nil v, by simp, by simp⟩
        · simp only [NFA.evalFrom_nil, Set.mem_singleton_iff, stV, stMid] at hm
          cases hm
      | append_singleton w x ih =>
        intro u
        refine ⟨fun v hv => ?_, fun hm => ?_⟩
        · rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hv
          obtain ⟨q₁, hq₁, hstep⟩ := hv
          rw [NFA.evalFrom_singleton, NFA.stepSet_singleton] at hstep
          cases q₁ with
          | none =>
            obtain ⟨A, r, hr, π, rfl, hrout, hh, hdy⟩ := (ih u).2 hq₁
            cases x with
            | inl i => simp [d, step, stMid] at hstep
            | inr i =>
              obtain ⟨r', hr'_eq, _, hv_eq⟩ := hstep
              have hv' : v = .none := Option.some.inj hv_eq
              subst hv'
              rcases hrout with h0 | ⟨a, ha⟩
              · refine ⟨π.cons (DiagramArc.epsArc r hr h0), ?_, ?_⟩
                · rw [FreeMonoid.ofList_append, map_mul, hh, hφ_eps r hr h0,
                    walkTerminalWord_cons_epsArc]
                  simp [h, φ]
                · rw [List.flatMap_append, hdy, ← hr'_eq, walkDyckWord_cons_epsArc]
                  simp [hproj_rule r'.1 r'.2]
              · refine ⟨π.cons (DiagramArc.termArc r hr a ha), ?_, ?_⟩
                · rw [FreeMonoid.ofList_append, map_mul, hh, hφ_term r hr a ha,
                    walkTerminalWord_cons_termArc, FreeMonoid.ofList_append]
                  simp [h, φ]
                · rw [List.flatMap_append, hdy, ← hr'_eq, walkDyckWord_cons_termArc]
                  simp [hproj_rule r'.1 r'.2]
          | some v₀ =>
            obtain ⟨π, hh, hdy⟩ := (ih u).1 v₀ hq₁
            cases v₀ with
            | none =>
              cases x with
              | inl i => simp [d, step, stV] at hstep
              | inr i =>
                obtain ⟨r', B, C, hC_eq, hBC, hv_eq⟩ := hstep
                have hv' : v = .some C := Option.some.inj hv_eq
                subst hv'
                refine ⟨π.cons (DiagramArc.binRightArc r'.1 r'.2 B C hBC), ?_, ?_⟩
                · rw [FreeMonoid.ofList_append, map_mul, hh, walkTerminalWord_cons_binRightArc]
                  simp [h, φ]
                · rw [List.flatMap_append, hdy, ← hC_eq, walkDyckWord_cons_binRightArc]
                  simp [(hproj_nt C).2]
            | some A =>
              cases x with
              | inr i => simp [d, step, stV] at hstep
              | inl i =>
                rcases hstep with ⟨⟨⟨A', out⟩, hr'⟩, B, C, hC_eq, hin, hBC, hv_eq⟩ |
                    ⟨_, _, _, _, hm_eq⟩
                · dsimp only at hin hBC
                  subst hin
                  have hv' : v = .some B := Option.some.inj hv_eq
                  subst hv'
                  refine ⟨π.cons (DiagramArc.binLeftArc
                    ⟨A', out⟩ hr' B C hBC), ?_, ?_⟩
                  · rw [FreeMonoid.ofList_append, map_mul, hh, ← hC_eq,
                      walkTerminalWord_cons_binLeftArc ⟨A', out⟩ hr' B C hBC π]
                    simp [h, hφ_nt C]
                  · rw [List.flatMap_append, hdy, ← hC_eq,
                      walkDyckWord_cons_binLeftArc ⟨A', out⟩ hr' B C hBC π]
                    simp [(hproj_nt C).1]
                · simp [stV, stMid] at hm_eq
        · rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists] at hm
          obtain ⟨q₁, hq₁, hstep⟩ := hm
          rw [NFA.evalFrom_singleton, NFA.stepSet_singleton] at hstep
          cases q₁ with
          | none =>
            cases x with
            | inl i => simp [d, step, stMid] at hstep
            | inr i =>
              obtain ⟨_, _, _, hv_eq⟩ := hstep
              simp [stV, stMid] at hv_eq
          | some v₀ =>
            obtain ⟨π, hh, hdy⟩ := (ih u).1 v₀ hq₁
            cases v₀ with
            | none =>
              cases x with
              | inl i => simp [d, step, stV] at hstep
              | inr i =>
                obtain ⟨_, _, _, _, _, hv_eq⟩ := hstep
                simp [stV, stMid] at hv_eq
            | some A =>
              cases x with
              | inr i => simp [d, step, stV] at hstep
              | inl i =>
                rcases hstep with ⟨_, _, _, _, _, _, hv_eq⟩ | ⟨r', hr'_eq, hin, hrout, _⟩
                · simp [stV, stMid] at hv_eq
                · rcases hrout with h0 | ⟨a, ha⟩
                  · have hr_val : r'.1 = ⟨A, []⟩ := ContextFreeRule.ext hin h0
                    have hrA : (⟨A, []⟩ : ContextFreeRule T g.NT) ∈ g.rules := hr_val ▸ r'.2
                    have hi_eq : i = ruleIdx ⟨A, []⟩ hrA := by rw [← hr'_eq]; congr 1
                    refine ⟨A, ⟨A, []⟩, hrA, π, rfl, Or.inl rfl, ?_, ?_⟩
                    · rw [FreeMonoid.ofList_append, map_mul, hh, hi_eq]; simp [h]
                    · rw [List.flatMap_append, hdy, hi_eq]; simp [hproj_rule ⟨A, []⟩ hrA]
                  · have hr_val : r'.1 = ⟨A, [.terminal a]⟩ := ContextFreeRule.ext hin ha
                    have hrA : (⟨A, [.terminal a]⟩ : ContextFreeRule T g.NT) ∈ g.rules :=
                      hr_val ▸ r'.2
                    have hi_eq : i = ruleIdx ⟨A, [.terminal a]⟩ hrA := by rw [← hr'_eq]; congr 1
                    refine ⟨A, ⟨A, [.terminal a]⟩, hrA, π, rfl, Or.inr ⟨a, rfl⟩, ?_, ?_⟩
                    · rw [FreeMonoid.ofList_append, map_mul, hh, hi_eq]; simp [h]
                    · rw [List.flatMap_append, hdy, hi_eq]
                      simp [hproj_rule ⟨A, [.terminal a]⟩ hrA]
    have hproj_dyck : ∀ w : List (Fin n ⊕ Fin n),
        evalWord w = 1 → evalWord (w.flatMap projNT) = 1 := by
      let ψ : RestrictedDyckMonoid (Fin n) →* RestrictedDyckMonoid g.NT :=
        lift (fun x => evalWord (projNT x)) fun i => by
          by_cases h : ∃ C : g.NT, ntIdx C = i
          · simp [projNT, h, ← openGen_def, ← closeGen_def]
          · simp [projNT, h]
      have hψ_word : ∀ w : List (Fin n ⊕ Fin n),
          ψ (evalWord w) = evalWord (w.flatMap projNT) := by
        intro w; induction w with
        | nil => rfl
        | cons x xs ih => simp [ψ, ih]
      intro w hw
      rw [← hψ_word, hw, map_one]
    refine ⟨n, d.accepts, h, Nat.succ_pos _,
      ⟨Set Q, inferInstance, d.toDFA, d.toDFA_correct⟩, ?_⟩
    ext α
    rw [ContextFreeGrammar.language_eq_languageAt_initial,
      mem_languageAt_iff_exists_walk hweak g.initial α]
    simp only [Language.mem_inf, mem_restrictedDyckLanguage_iff,
      NFA.mem_accepts, d, Set.mem_singleton_iff]
    constructor
    · rintro ⟨π, hπ⟩
      obtain ⟨hα_eq, hdyck⟩ := (prodLabel_diagramLabel_eq_mkU_one_iff g π α).mp hπ
      obtain ⟨hstep, hh, _⟩ := htrace_props π
      refine ⟨walkTrace π, ⟨?_, stV .none, rfl, hstep⟩, ?_⟩
      · let ι : RestrictedDyckMonoid g.NT →* RestrictedDyckMonoid (Fin n) :=
          lift (fun x => match x with
            | .inl C => openGen (ntIdx C)
            | .inr C => closeGen (ntIdx C)) fun C => openGen_mul_closeGen (ntIdx C)
        have hι_trace : ∀ {u v : GraphVertex g.NT} (σ : ArrowWalk (DiagramArc g) u v),
            evalWord (walkTrace σ) = ι (evalWord (walkDyckWord σ)) := by
          intro u v σ
          induction σ with
          | nil =>
            dsimp only [walkTrace]
            rw [csWalkTrace_nil, walkDyckWord_nil, evalWord_nil, evalWord_nil, map_one]
          | cons p e ihs =>
            dsimp only [walkTrace] at ihs ⊢
            rw [csWalkTrace_cons, evalWord_append, ihs]
            cases e with
            | termArc r hr _ _ =>
              simp [← openGen_def, ← closeGen_def]
            | epsArc r hr _ =>
              simp [← openGen_def, ← closeGen_def]
            | binLeftArc _ _ _ C _ =>
              simp [ι, openGen_def]
            | binRightArc _ _ _ C _ =>
              simp [ι, closeGen_def]
        rw [hι_trace π, hdyck, map_one]
      · rw [hh, hα_eq]
    · rintro ⟨w, ⟨hw_dyck, qf, rfl, hw_acc⟩, hh_eq⟩
      obtain ⟨π, hh, hdy⟩ := (hrun_to_walk w (.some g.initial)).1 .none hw_acc
      refine ⟨π, (prodLabel_diagramLabel_eq_mkU_one_iff g π α).mpr ⟨?_, ?_⟩⟩
      · exact congrArg FreeMonoid.toList (hh.symm.trans hh_eq)
      · rw [← hdy]
        exact hproj_dyck w hw_dyck
  · rintro ⟨n, L₁, h, _, hL₁, rfl⟩
    let φ : Fin n ⊕ Fin n → List T := fun x => (h (FreeMonoid.of x)).toList
    have hφ : ∀ w : List (Fin n ⊕ Fin n),
        w.flatMap φ = (h (FreeMonoid.ofList w)).toList := by
      intro w
      induction w with
      | nil => simp [FreeMonoid.ofList_nil]
      | cons x xs ih =>
        rw [List.flatMap_cons, FreeMonoid.ofList_cons, map_mul, FreeMonoid.toList_mul, ih]
    have heq :
        { α : List T |
          ∃ w ∈ restrictedDyckLanguage (Fin n) ⊓ L₁,
            h (FreeMonoid.ofList w) = FreeMonoid.ofList α } =
          List.flatMap φ '' (restrictedDyckLanguage (Fin n) ⊓ L₁) := by
      ext α
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨w, hw, hα⟩ => ⟨w, hw, ?_⟩, fun ⟨w, hw, hα⟩ => ⟨w, hw, ?_⟩⟩
      · rw [hφ, hα]
      · have h1 := congrArg FreeMonoid.ofList hα
        rw [hφ, FreeMonoid.ofList_toList] at h1
        exact h1
    rw [heq]
    exact ((isContextFree_dyckLanguage (Fin n)).inf_isRegular hL₁).image_flatMap φ

/-- Non-vacuity witness for Theorem 3.5 on the non-regular context-free language
`example34Grammar.language` over `Bool`. -/
theorem chomskySchutzenberger_nonvacuous :
    Language.IsContextFree (ContextFreeGrammar.language example34Grammar) ∧
      ∃ (n : ℕ) (L₁ : Language (Fin n ⊕ Fin n))
        (h : FreeMonoid (Fin n ⊕ Fin n) →* FreeMonoid Bool),
        0 < n ∧ L₁.IsRegular ∧
        ContextFreeGrammar.language example34Grammar = { α : List Bool |
          ∃ w ∈ restrictedDyckLanguage (Fin n) ⊓ L₁,
            h (FreeMonoid.ofList w) = FreeMonoid.ofList α } := by
  have hcf : Language.IsContextFree (ContextFreeGrammar.language example34Grammar) :=
    ⟨example34Grammar, rfl⟩
  exact ⟨hcf,
    (chomskySchutzenberger (ContextFreeGrammar.language example34Grammar)).mp hcf⟩

end Papers.arxiv_2602_18305
