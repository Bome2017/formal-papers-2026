module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur F. Ramos, David Barros Hulak, Ruy J.
   G. B. de Queiroz, "Pair-Trace Absorption Certificates for Regular Induced Subgraphs",
   arXiv:2604.23882, https://arxiv.org/abs/2604.23882. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23882.TailObstruction
public import Papers.arxiv_2604_23882.TwinTailAbsorption
public import Papers.arxiv_2604_23882.DualCertificateAndRandom
public import Papers.arxiv_2604_23882.Calibrations

/-!
# Absorption-or-Obstruction Certificate Package (§9.5)

This module packages the finite absorption-or-obstruction certificate of Section 9.5 of Ramos,
Hulak, and de Queiroz, *Pair-Trace Absorption Certificates for Regular Induced Subgraphs*
(`arXiv:2604.23882`), under standard Lean axioms:

- `absorption_or_obstruction_certificate` (`thm:package`): combines the exact quotient obstruction
  (§6), `q`-fold twin-tail absorption (§8), basis-tail absorption (§9.1), the span and finite `F_2`
  linear-system characterization (§8), rank-rich, connected pair-trace, and random/uniform
  reservoir absorption (§8), and the even parity-cut failure certificate (§8).
- `three_part_dyadic_certificate`: packages the three-part certificate for one dyadic lift of a
  fixed witness and core (exact quotient obstruction, connected pair-trace absorption, and exact
  absorption-or-parity-cut dichotomy).
-/

namespace Papers.arxiv_2604_23882

public section

universe u v w

/-- Absorption-or-obstruction certificate (`thm:package`, §9.5): for every `q > 0` (in particular
every power of two `q = 2^j`), combines:
1. the exact quotient obstruction `[ρ_D - q b_A]` in `(ZMod (2q))^U / ⟨1_U⟩`
   (`affine_dyadic_obstruction`),
2. `q`-fold twin-tail absorption (`qFold_twin_tail_absorption`),
3. singleton-trace basis-tail absorption (`basis_tail_absorption`),
4. the span criterion and decidable `ZMod 2` linear-system characterization
   (`exists_core_correction_iff_mem_span`, `algorithmic_verification_span_certificate`),
5. rank-rich, connected pair-trace, random, and uniform trace-reservoir absorption
   (`rank_rich_reservoir_absorption`, `connected_pair_trace_absorption`,
   `random_trace_reservoir_absorption`, `uniform_random_trace_reservoir`), and
6. the even parity-cut failure certificate (`parity_cut_obstruction_iff`). -/
theorem absorption_or_obstruction_certificate
    {V : Type u} [DecidableEq V] {ι : Type v} {Ω : Type w}
    {q : ℕ} (hq : 0 < q) :
    (∀ {G : SimpleGraph V} {d : ℕ} {A U : Finset V} {b : V → ZMod 2},
      U ⊆ A → IsTopBitLabel G q A d b →
      (IsModular G (2 * q) U ↔
        quotMk (ZMod (2 * q)) U
          (fun u : U => (tailCount G (A \ U) u.1 : ZMod (2 * q)) -
            (q : ZMod (2 * q)) * ((b u.1).val : ZMod (2 * q))) = 0)) ∧
    (∀ {G : SimpleGraph V} {d : ℕ} {A U : Finset V} {b : V → ZMod 2}
      [Fintype ι] {P : ι → Finset V} {B : ι → Finset U},
      IsTopBitLabel G q A d b → U ⊆ A → IsQFoldTwinTail G q A U P B →
      quotMk (ZMod 2) U (fun u : U => b u.1) =
        ∑ i : ι, quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)) →
      IsModular G (2 * q) U ∧ (U.card ≤ 2 * q → IsRegularInduced G U)) ∧
    (∀ {G : SimpleGraph V} {d : ℕ} {A U : Finset V} {b : V → ZMod 2} (u₀ : U)
      [Fintype ι] {P : ι → Finset V} {B : ι → Finset U},
      IsTopBitLabel G q A d b → U ⊆ A → IsQFoldTwinTail G q A U P B →
      (∀ u : U, u ≠ u₀ →
        ((Finset.univ.filter (fun i : ι => B i = ({u} : Finset U))).card : ZMod 2) =
          b u.1 + b u₀.1) →
      (∑ i ∈ Finset.univ.filter (fun i : ι => ∀ u : U, u ≠ u₀ → B i ≠ ({u} : Finset U)),
          quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)) = 0) →
      IsModular G (2 * q) U ∧ (U.card ≤ 2 * q → IsRegularInduced G U)) ∧
    (∀ {G : SimpleGraph V} {d : ℕ} {A U : Finset V} {b : V → ZMod 2} (u₀ : U)
      [Fintype ι] {P : ι → Finset V} {B : ι → Finset U},
      IsTopBitLabel G q A d b → U ⊆ A → IsQFoldTwinTail G q A U P B →
      ((∃ I : Finset ι, CoreSynchronized G (2 * q) (A \ I.biUnion P) U) ↔
        quotMk (ZMod 2) U (fun u : U => b u.1) ∈
          Submodule.span (ZMod 2)
            (Set.range (fun i => quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i))))) ∧
      ((∃ I : Finset ι, CoreSynchronized G (2 * q) (A \ I.biUnion P) U) ↔
        ∃ ε : ι → ZMod 2,
          (traceColumnMatrix u₀ B).mulVec ε = targetCoordVec u₀ (fun u : U => b u.1)) ∧
      Nonempty (Decidable (∃ ε : ι → ZMod 2,
        (traceColumnMatrix u₀ B).mulVec ε = targetCoordVec u₀ (fun u : U => b u.1)))) ∧
    ((∀ {G : SimpleGraph V} {A U : Finset V},
      IsModular G q A → U.Nonempty → U ⊆ A →
      Submodule.span (ZMod 2) (availableTraceClasses G q A U) = ⊤ →
      ∃ (E : Finset V) (k : ℕ),
        k ≤ U.card - 1 ∧ IsDisjointEqualTraceTuplesCard G q A U E k ∧
        E.card ≤ q * (U.card - 1) ∧ CoreSynchronized G (2 * q) (A \ E) U) ∧
     (∀ {G : SimpleGraph V} {A U : Finset V},
      IsModular G q A → U ⊆ A → 2 ≤ U.card → (pairTraceGraph G q A U).Connected →
      (Even U.card → ∃ C : Finset U, Odd C.card ∧ q ≤ traceMultiplicity G U (A \ U) C) →
      ∃ (E : Finset V) (k : ℕ),
        k ≤ U.card - 1 ∧ IsDisjointEqualTraceTuplesCard G q A U E k ∧
        E.card ≤ q * (U.card - 1) ∧ CoreSynchronized G (2 * q) (A \ E) U) ∧
     (∀ [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
      {A U : Finset V} [MeasurableSpace (Finset U)] [DiscreteMeasurableSpace (Finset U)]
      {p : ℝ} (G : Ω → SimpleGraph V),
      U ⊆ A → 1 ≤ U.card → (∀ ω, IsModular (G ω) q A) →
      ∀ (B : Fin (U.card - 1) → Finset U),
      Submodule.span (ZMod 2)
        (Set.range (fun i => quotMk (ZMod 2) U (indicatorVec (ZMod 2) (B i)))) = ⊤ →
      (∀ x : (A \ U : Finset V), Measurable (fun ω => traceOn (G ω) U x.1)) →
      ProbabilityTheory.iIndepFun
        (fun (x : (A \ U : Finset V)) (ω : Ω) => traceOn (G ω) U x.1) P →
      (∀ (x : (A \ U : Finset V)) (i : Fin (U.card - 1)),
        p ≤ P.real {ω | traceOn (G ω) U x.1 = B i}) →
      2 * (q : ℝ) ≤ ((A \ U).card : ℝ) * p →
      1 - ((U.card - 1 : ℕ) : ℝ) * Real.exp (-(((A \ U).card : ℝ) * p) / 8) ≤
        P.real (RandomReservoirGoodEvent G q A U)) ∧
     (∀ [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
      {A U : Finset V} [MeasurableSpace (Finset U)] [DiscreteMeasurableSpace (Finset U)]
      {δ : ℝ} (G : Ω → SimpleGraph V),
      U ⊆ A → 2 ≤ U.card → 0 < δ → (∀ ω, IsModular (G ω) q A) →
      (∀ x : (A \ U : Finset V), Measurable (fun ω => traceOn (G ω) U x.1)) →
      ProbabilityTheory.iIndepFun
        (fun (x : (A \ U : Finset V)) (ω : Ω) => traceOn (G ω) U x.1) P →
      (∀ (x : (A \ U : Finset V)) (B : Finset U),
        P.real {ω | traceOn (G ω) U x.1 = B} = ((2 ^ U.card : ℕ) : ℝ)⁻¹) →
      max ((2 ^ (U.card + 1) : ℝ) * (q : ℝ))
          (8 * (2 ^ U.card : ℝ) * Real.log (((U.card - 1 : ℕ) : ℝ) / δ)) ≤
        ((A \ U).card : ℝ) →
      1 - δ ≤ P.real (RandomReservoirGoodEvent G q A U))) ∧
    (∀ {G : SimpleGraph V} {d : ℕ} {A U : Finset V} {b : V → ZMod 2},
      IsTopBitLabel G q A d b → U ⊆ A →
      (¬ (∃ E : Finset V, IsDisjointEqualTraceTuples G q A U E ∧
          CoreSynchronized G (2 * q) (A \ E) U) ↔
        ∃ Y : Finset U, Y.Nonempty ∧ Even Y.card ∧
          (∑ u ∈ Y, b u.1) = 1 ∧
          ∀ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B → Even (B ∩ Y).card)) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G d A U b hUA hb
    exact affine_dyadic_obstruction hUA hb
  · intro G d A U b _ P B hb hUA hP heq
    exact qFold_twin_tail_absorption hq hb hUA hP heq
  · intro G d A U b u₀ _ P B hb hUA hP hsing hrem
    exact basis_tail_absorption hq hb hUA u₀ hP hsing hrem
  · intro G d A U b u₀ _ P B hb hUA hP
    have halg := algorithmic_verification_span_certificate hq hb hUA u₀ hP
    exact ⟨exists_core_correction_iff_mem_span hq hb hUA hP, halg.1, halg.2.1⟩
  · intro G A U hA hU hUA hspan
    exact rank_rich_reservoir_absorption hq hA hU hUA hspan
  · intro G A U hA hUA hcard hconn heven
    exact connected_pair_trace_absorption hq hA hUA hcard hconn heven
  · intro _ P _ A U _ _ p G hUA hU hmod B hspan hmeas hindep hprob hNp
    exact random_trace_reservoir_absorption hq hUA hU G hmod B hspan hmeas hindep hprob hNp
  · intro _ P _ A U _ _ δ G hUA hU hδ0 hmod hmeas hindep hunif hN
    exact uniform_random_trace_reservoir hq hUA hU hδ0 G hmod hmeas hindep hunif hN
  · intro G d A U b hb hUA
    exact parity_cut_obstruction_iff hq hb hUA

/-- Three-part finite certificate for a single dyadic lift of a fixed `q`-modular witness `A` and
core `U ⊆ A`: combines the exact quotient obstruction, the connected pair-trace absorption
condition, and the absorption-versus-parity-cut dichotomy. -/
theorem three_part_dyadic_certificate {V : Type u} [DecidableEq V] {G : SimpleGraph V}
    {q d : ℕ} (hq : 0 < q) {A U : Finset V} {b : V → ZMod 2}
    (hA : IsModular G q A) (hb : IsTopBitLabel G q A d b) (hUA : U ⊆ A) :
    (IsModular G (2 * q) U ↔
      quotMk (ZMod (2 * q)) U
        (fun u : U => (tailCount G (A \ U) u.1 : ZMod (2 * q)) -
          (q : ZMod (2 * q)) * ((b u.1).val : ZMod (2 * q))) = 0) ∧
    (2 ≤ U.card → (pairTraceGraph G q A U).Connected →
      (Even U.card → ∃ C : Finset U, Odd C.card ∧ q ≤ traceMultiplicity G U (A \ U) C) →
      ∃ (E : Finset V) (k : ℕ),
        k ≤ U.card - 1 ∧ IsDisjointEqualTraceTuplesCard G q A U E k ∧
        E.card ≤ q * (U.card - 1) ∧ CoreSynchronized G (2 * q) (A \ E) U) ∧
    Xor
      (∃ E : Finset V, IsDisjointEqualTraceTuples G q A U E ∧
        CoreSynchronized G (2 * q) (A \ E) U)
      (∃ Y : Finset U, Y.Nonempty ∧ Even Y.card ∧
        (∑ u ∈ Y, b u.1) = 1 ∧
        ∀ B : Finset U, q ≤ traceMultiplicity G U (A \ U) B → Even (B ∩ Y).card) :=
  ⟨affine_dyadic_obstruction hUA hb,
   fun hcard hconn heven => connected_pair_trace_absorption hq hA hUA hcard hconn heven,
   absorption_xor_parity_cut hq hb hUA⟩

end

end Papers.arxiv_2604_23882
