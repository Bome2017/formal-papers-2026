module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24492.EncodedApex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Probability.BitString
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithmic Applications (Corollary `corollary:main:applications`) and Joint Witnesses

This module composes the encoded reductions (`EncodedApex.lean`, `ProblemReductions.lean`) with
`generalPccCert` (`GeneralReduction.lean`) to prove **Corollary `corollary:main:applications`**
(`main.tex:167-170`): `4 ^ τ · poly(|input|)`-time, polynomial-space fair-coin multi-tape
probabilistic Turing machines with zero false positives and false-negative probability at most
`1 / 2` for **Hamiltonian Cycle**, **Min Cycle Cover**, **Hamiltonian Path**,
**`s`-`t` Hamiltonian Path**, **Long Path**, and **Long Cycle**.

It also provides concrete unconditional non-degenerate joint witnesses (`witness_c4_joint` on the
bipartite 4-cycle `C₄` and `witness_k4_joint` on the non-bipartite 4-clique `K₄`).

## Main results

* `Papers.arxiv_2603_24492.theorem_hamiltonian_cycle`, `theorem_min_cycle_cover`,
  `theorem_hamiltonian_path`, `theorem_st_hamiltonian_path`, `theorem_long_path`,
  `theorem_long_cycle`: individual `4 ^ τ · poly(|input|)`-time, polynomial-space Monte-Carlo PTMs.
* `Papers.arxiv_2603_24492.corollary_main_applications`: **Corollary
  `corollary:main:applications`** (`main.tex:167-170`).
* `Papers.arxiv_2603_24492.witness_c4_joint`, `witness_k4_joint`: concrete unconditional
  non-degenerate joint witnesses on `C₄` and `K₄`.
-/

public section

namespace Papers.arxiv_2603_24492

open Cslib Cslib.Complexity Cslib.GenericRAM
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- File-local decidable adjacency instance for `UGraphInstance.graph`. -/
local instance instDecidableRelUGraphApp (G : UGraphInstance) : DecidableRel G.graph.Adj :=
  ugraphDecidableAdj G

/-- `machine` halts on input `w` along every random branch within `C · 4 ^ τ · (|w| + 1) ^ E` steps
and uses workspace at most `C · (|w| + 1) ^ E` on every prefix of every branch (`RunsInSpace`). -/
@[expose]
def HaltsInFactorTimePolySpace {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State)
    (C E tau : ℕ) (w : List Bool) : Prop :=
  (∀ final ∈ (ProbComp.eval (machine.runClosedConfigFrom (C * 4 ^ tau * (w.length + 1) ^ E)
    (machine.initialConfig w))).support, final.tapes.state = none) ∧
  machine.toNTM.RunsInSpace w (C * (w.length + 1) ^ E)

/-- `machine` solves decision predicate `P` on encoded input `w` with elimination forest `ef` in
worst-case halting time `C · 4 ^ tauEst ef · (|w| + 1) ^ E` and all-branch workspace
`C · (|w| + 1) ^ E`, with exact depth `tauEst ef = (ef.elimForest hef).depth`, zero false
positives (`PMF.pure [false]`), and false-negative probability at most `1 / 2`. -/
@[expose]
def DecidesOneSided {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State)
    (C E : ℕ) (ef : ElimForestInput) (w : List Bool) (P : Prop) : Prop :=
  let Tbound := C * 4 ^ tauEst ef * (w.length + 1) ^ E
  HaltsInFactorTimePolySpace machine C E (tauEst ef) w ∧
  ∀ (hef : ef.IsValid),
    tauEst ef = (ef.elimForest hef).depth ∧
    (¬P → ProbComp.eval (machine.runClosed Tbound w) = PMF.pure [false]) ∧
    (P → (1 / 2 : ENNReal) ≤ ProbComp.eval (machine.runClosed Tbound w) [true])

/-- Helper: poly-time computability of the coin count after reduction to `PartialCycleCover`. -/
private theorem randBitCount_subdivide_comp_polyTime {α : Type} {encX : α ↪ List Bool}
    {toPcc : α → PartialCycleCoverInput}
    (htoPcc : ComputableInPolyTime toPcc encX encPartialCycleCoverInput) :
    ComputableInPolyTime (fun x => randBitCount (subdivideInput (toPcc x)).ef.graph)
      encX encUnary :=
  randBitCount_polyTime.comp
    (elimForestInput_graph_polyTime.comp
      (pccInput_ef_polyTime.comp (subdivideInput_polyTime.comp htoPcc)))

/-- Compile a `FactorTimePolySpace (4 ^ tauEst)` deterministic verifier into a fair-coin
`MultiTapePTM` satisfying `DecidesOneSided`. -/
private theorem decidesOneSided_of_verifier {α : Type} {encX : α ↪ List Bool}
    {efOf : α → ElimForestInput} {P : α → Prop}
    {randLen : α → ℕ} {V : α × List Bool → Bool}
    {cV : NativeCertificate V (encPair encX encBits) encBool}
    (hℓ_poly : ComputableInPolyTime randLen encX encUnary)
    (hV_ftps : cV.FactorTimePolySpace (fun p => 4 ^ tauEst (efOf p.1)))
    (hno : ∀ x, (efOf x).IsValid → ¬P x → ∀ w, V (x, w) = false)
    (hyes : ∀ x, (efOf x).IsValid → P x →
      (1 / 2 : ENNReal) ≤
        ((Cslib.BitString.uniformList (randLen x)).map fun w => [V (x, w)]) [true]) :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ x : α, DecidesOneSided machine C E (efOf x) (encX x) (P x) := by
  obtain ⟨C, E, k, State, hFin, machine, hmach⟩ :=
    exists_monteCarlo_of_verifier (tau := fun x => tauEst (efOf x)) hℓ_poly hV_ftps
  refine ⟨C, E, k, State, hFin, machine, fun x => ?_⟩
  obtain ⟨hhalt, hspace, heval⟩ := hmach x
  refine ⟨⟨hhalt, hspace⟩, fun hef => ⟨tauEst_eq_depth hef, ?_, ?_⟩⟩
  · intro hnot
    rw [heval]
    have hconst : (fun w : List Bool => [V (x, w)]) = Function.const _ [false] := by
      funext w
      rw [hno x hef hnot w]
      rfl
    rw [hconst, PMF.map_const]
  · intro hok
    rw [heval]
    exact hyes x hef hok

/-- Helper: `FactorTimePolySpace (4 ^ tauEst)` certificate for a two-branch verifier
`if c1 p then true else if c2 p then generalPccVerifier (toPcc p.1, p.2) else false`
whenever `tauEst (toPcc x).ef ≤ tauEst (efOf x) + 1`. -/
private theorem twoBranchPcc_factorTimePolySpace {α : Type} {encX : α ↪ List Bool}
    {efOf : α → ElimForestInput} {c1 c2 : α × List Bool → Bool}
    {toPcc : α → PartialCycleCoverInput}
    (hc1 : ComputableInPolyTime c1 (encPair encX encBits) encBool)
    (hc2 : ComputableInPolyTime c2 (encPair encX encBits) encBool)
    (htoPcc : ComputableInPolyTime toPcc encX encPartialCycleCoverInput)
    (htau : ∀ x, tauEst (toPcc x).ef ≤ tauEst (efOf x) + 1) :
    ∃ cert : NativeCertificate
      (fun p : α × List Bool =>
        if c1 p then true else if c2 p then generalPccVerifier (toPcc p.1, p.2) else false)
      (encPair encX encBits) encBool,
      cert.FactorTimePolySpace (fun p => 4 ^ tauEst (efOf p.1)) := by
  let enc := encPair encX encBits
  have hmap : ComputableInPolyTime (fun p : α × List Bool => (toPcc p.1, p.2))
      enc (encPair encPartialCycleCoverInput encBits) :=
    (htoPcc.comp (fst _ _)).prod (snd _ _)
  let cV2 : NativeCertificate
      (fun p : α × List Bool =>
        if c2 p then generalPccVerifier (toPcc p.1, p.2) else false)
      enc encBool :=
    NativeCertificate.branch (NativeCertificate.ofPolyTime hc2)
      (generalPccCert.comp (NativeCertificate.ofPolyTime hmap))
      (NativeCertificate.const false)
  let cV : NativeCertificate
      (fun p : α × List Bool =>
        if c1 p then true else if c2 p then generalPccVerifier (toPcc p.1, p.2) else false)
      enc encBool :=
    NativeCertificate.branch (NativeCertificate.ofPolyTime hc1) (NativeCertificate.const true) cV2
  refine ⟨cV, ?_⟩
  have hcore : (generalPccCert.comp (NativeCertificate.ofPolyTime hmap)).FactorTimePolySpace
      (fun p => 4 ^ tauEst (efOf p.1)) :=
    (generalPccCert_factorTimePolySpace.comp_polyPre
      (K₂ := fun q : PartialCycleCoverInput × List Bool => 4 ^ tauEst q.1.ef)
      hmap (fun _ => Nat.one_le_pow _ _ (by omega))).mono_const 4 fun p => by
        calc 4 ^ tauEst (toPcc p.1).ef
            ≤ 4 ^ (tauEst (efOf p.1) + 1) := Nat.pow_le_pow_right (by omega) (htau p.1)
          _ = 4 * 4 ^ tauEst (efOf p.1) := by rw [pow_succ, Nat.mul_comm]
  have hV2 : cV2.FactorTimePolySpace (fun p => 4 ^ tauEst (efOf p.1)) :=
    NativeCertificate.FactorTimePolySpace.branch
      ((NativeCertificate.FactorTimePolySpace.ofPolyTime hc2).mono
        (K' := fun p : α × List Bool => 4 ^ tauEst (efOf p.1))
        fun _ => Nat.one_le_pow _ _ (by omega))
      hcore (fun _ _ => le_rfl)
      ((NativeCertificate.FactorTimePolySpace.ofIsPolynomial
        (NativeCertificate.const_isPolynomial (eb := encBool) false)).mono
        (K' := fun p : α × List Bool => 4 ^ tauEst (efOf p.1))
        fun _ => Nat.one_le_pow _ _ (by omega))
  exact NativeCertificate.FactorTimePolySpace.branch
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime hc1).mono
      (K' := fun p : α × List Bool => 4 ^ tauEst (efOf p.1))
      fun _ => Nat.one_le_pow _ _ (by omega))
    ((NativeCertificate.FactorTimePolySpace.ofIsPolynomial
      (NativeCertificate.const_isPolynomial (eb := encBool) true)).mono
      (K' := fun p : α × List Bool => 4 ^ tauEst (efOf p.1))
      fun _ => Nat.one_le_pow _ _ (by omega))
    (fun _ _ => le_rfl) hV2

/-! ### 1. Hamiltonian Cycle (`theorem_hamiltonian_cycle`) -/

/-- **Hamiltonian Cycle** (`Corollary corollary:main:applications`, `main.tex:167-170`):
`4 ^ τ · poly(|input|)`-time, polynomial-space fair-coin multi-tape PTM with zero false positives
and false-negative probability at most `1 / 2`. -/
theorem theorem_hamiltonian_cycle :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (ef : ElimForestInput),
        DecidesOneSided machine C E ef (encElimForestInput ef)
          (HasHamiltonianCycle ef.graph.graph) := by
  let toPcc : ElimForestInput → PartialCycleCoverInput := fun ef => ⟨ef, 1, ef.graph.n⟩
  have htoPcc : ComputableInPolyTime toPcc encElimForestInput encPartialCycleCoverInput :=
    pccInput_mk_polyTime (id' (encIn := encElimForestInput)) (const (encOut := encNat) 1)
      (unary_to_binary.comp (ugraphN_polyTime.comp elimForestInput_graph_polyTime))
  have hℓ_poly := randBitCount_subdivide_comp_polyTime htoPcc
  let V : ElimForestInput × List Bool → Bool := fun p =>
    if decide (3 ≤ p.1.graph.n) then generalPccVerifier (toPcc p.1, p.2) else false
  let enc := encPair encElimForestInput encBits
  have hcond :
      ComputableInPolyTime (fun p : ElimForestInput × List Bool => decide (3 ≤ p.1.graph.n))
        enc encBool :=
    (unary_le' (const (encOut := encUnary) 3)
      (ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp (fst _ _)))).of_enc_eq fun _ => by
        simp only [Function.comp_apply]
  have hmap : ComputableInPolyTime
      (fun p : ElimForestInput × List Bool => (toPcc p.1, p.2))
      enc (encPair encPartialCycleCoverInput encBits) :=
    (htoPcc.comp (fst _ _)).prod (snd _ _)
  let cV : NativeCertificate V enc encBool :=
    NativeCertificate.branch (NativeCertificate.ofPolyTime hcond)
      (generalPccCert.comp (NativeCertificate.ofPolyTime hmap))
      (NativeCertificate.const false)
  have hV_ftps : cV.FactorTimePolySpace (fun p => 4 ^ tauEst p.1) := by
    refine NativeCertificate.FactorTimePolySpace.branch
      ((NativeCertificate.FactorTimePolySpace.ofPolyTime hcond).mono
        (K' := fun p : ElimForestInput × List Bool => 4 ^ tauEst p.1)
        fun p => Nat.one_le_pow _ _ (by omega))
      (generalPccCert_factorTimePolySpace.comp_polyPre
        (K₂ := fun q : PartialCycleCoverInput × List Bool => 4 ^ tauEst q.1.ef)
        hmap (fun p => Nat.one_le_pow _ _ (by omega)))
      (fun _ _ => le_rfl)
      ((NativeCertificate.FactorTimePolySpace.ofIsPolynomial
        (NativeCertificate.const_isPolynomial (eb := encBool) false)).mono
        (K' := fun p : ElimForestInput × List Bool => 4 ^ tauEst p.1)
        fun p => Nat.one_le_pow _ _ (by omega))
  obtain ⟨C, E, k, State, hFin, machine, hmach⟩ :=
    exists_monteCarlo_of_verifier (tau := tauEst) hℓ_poly hV_ftps
  refine ⟨C, E, k, State, hFin, machine, fun ef => ?_⟩
  obtain ⟨hhalt, hspace, heval⟩ := hmach ef
  refine ⟨⟨hhalt, hspace⟩, fun hef => ⟨tauEst_eq_depth hef, ?_, ?_⟩⟩
  · intro hno
    rw [heval]
    have hconst : (fun w : List Bool => [V (ef, w)]) = Function.const _ [false] := by
      funext w
      dsimp only [V, Function.const_apply]
      by_cases h3 : 3 ≤ ef.graph.n
      · have hnoPcc : ¬HasPartialCycleCover ef.graph.graph 1 ef.graph.n := by
          intro hcov
          apply hno
          rw [hasHamiltonianCycle_iff_hasPartialCycleCover, Fintype.card_fin]
          exact ⟨h3, hcov⟩
        simp only [h3, decide_true, ↓reduceIte]
        rw [(generalPccVerifier_sound (x := toPcc ef) hef).1 hnoPcc w]
      · simp [h3]
    rw [hconst, PMF.map_const]
  · intro hyes
    rw [heval]
    rw [hasHamiltonianCycle_iff_hasPartialCycleCover, Fintype.card_fin] at hyes
    have hVeq : (fun w : List Bool => [V (ef, w)]) =
        fun w : List Bool => [generalPccVerifier (toPcc ef, w)] := by
      funext w; simp [V, hyes.1]
    rw [hVeq]
    exact (generalPccVerifier_sound (x := toPcc ef) hef).2 hyes.2

/-! ### 2. Min Cycle Cover (`theorem_min_cycle_cover`) -/

/-- **Min Cycle Cover** (`Corollary corollary:main:applications`, `main.tex:167-170`):
`4 ^ τ · poly(|input|)`-time, polynomial-space fair-coin multi-tape PTM with zero false positives
and false-negative probability at most `1 / 2`. -/
theorem theorem_min_cycle_cover :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : ElimForestInput × ℕ),
        DecidesOneSided machine C E x.1 (encPair encElimForestInput encNat x)
          (HasMinCycleCover x.1.graph.graph x.2) := by
  let encX := encPair encElimForestInput encNat
  let toPcc : ElimForestInput × ℕ → PartialCycleCoverInput := fun x => ⟨x.1, x.2, x.1.graph.n⟩
  have htoPcc : ComputableInPolyTime toPcc encX encPartialCycleCoverInput :=
    pccInput_mk_polyTime (fst _ _) (snd _ _)
      (unary_to_binary.comp (ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp (fst _ _))))
  have hℓ_poly := randBitCount_subdivide_comp_polyTime htoPcc
  let V : (ElimForestInput × ℕ) × List Bool → Bool := fun p => generalPccVerifier (toPcc p.1, p.2)
  let enc := encPair encX encBits
  have hmap : ComputableInPolyTime
      (fun p : (ElimForestInput × ℕ) × List Bool => (toPcc p.1, p.2))
      enc (encPair encPartialCycleCoverInput encBits) :=
    (htoPcc.comp (fst _ _)).prod (snd _ _)
  let cV : NativeCertificate V enc encBool :=
    generalPccCert.comp (NativeCertificate.ofPolyTime hmap)
  have hV_ftps : cV.FactorTimePolySpace (fun p => 4 ^ tauEst p.1.1) :=
    generalPccCert_factorTimePolySpace.comp_polyPre
      (K₂ := fun q : PartialCycleCoverInput × List Bool => 4 ^ tauEst q.1.ef)
      hmap (fun p => Nat.one_le_pow _ _ (by omega))
  refine decidesOneSided_of_verifier (efOf := Prod.fst) hℓ_poly hV_ftps (fun x hef hno w => ?_)
    (fun x hef hyes => ?_)
  · have hnoPcc : ¬HasPartialCycleCover x.1.graph.graph x.2 x.1.graph.n := by
      simpa [hasMinCycleCover_iff_hasPartialCycleCover, Fintype.card_fin] using hno
    exact (generalPccVerifier_sound (x := toPcc x) hef).1 hnoPcc w
  · have hyesPcc : HasPartialCycleCover x.1.graph.graph x.2 x.1.graph.n := by
      simpa [hasMinCycleCover_iff_hasPartialCycleCover, Fintype.card_fin] using hyes
    exact (generalPccVerifier_sound (x := toPcc x) hef).2 hyesPcc

/-! ### 3. Hamiltonian Path (`theorem_hamiltonian_path`) -/

/-- **Hamiltonian Path (unrooted)** (`Corollary corollary:main:applications`, `main.tex:167-170`):
`4 ^ τ · poly(|input|)`-time, polynomial-space fair-coin multi-tape PTM with zero false positives
and false-negative probability at most `1 / 2`. -/
theorem theorem_hamiltonian_path :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (ef : ElimForestInput),
        DecidesOneSided machine C E ef (encElimForestInput ef)
          (HasHamiltonianPath ef.graph.graph) := by
  let toPcc : ElimForestInput → PartialCycleCoverInput :=
    fun ef => ⟨apexElimInput ef, 1, ef.graph.n + 1⟩
  have htoPcc : ComputableInPolyTime toPcc encElimForestInput encPartialCycleCoverInput :=
    pccInput_mk_polyTime apexElimInput_polyTime (const (encOut := encNat) 1)
      (unary_to_binary.comp
        (unary_add.comp
          ((ugraphN_polyTime.comp elimForestInput_graph_polyTime).prod
            (const (encOut := encUnary) 1))))
  have hℓ_poly := randBitCount_subdivide_comp_polyTime htoPcc
  let V : ElimForestInput × List Bool → Bool := fun p =>
    if p.1.graph.n == 1 then true
    else if decide (2 ≤ p.1.graph.n) then generalPccVerifier (toPcc p.1, p.2)
    else false
  let enc := encPair encElimForestInput encBits
  have hn :
      ComputableInPolyTime (fun p : ElimForestInput × List Bool => p.1.graph.n) enc encUnary :=
    ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp (fst _ _))
  have hc1 : ComputableInPolyTime (fun p : ElimForestInput × List Bool => p.1.graph.n == 1)
      enc encBool := unary_beq hn (const (encOut := encUnary) 1)
  have hc2 : ComputableInPolyTime (fun p : ElimForestInput × List Bool => decide (2 ≤ p.1.graph.n))
      enc encBool := unary_le' (const (encOut := encUnary) 2) hn
  obtain ⟨cV, hV_ftps⟩ := twoBranchPcc_factorTimePolySpace (efOf := id) hc1 hc2 htoPcc
    (fun ef => tauEst_apexElimInput_le ef)
  obtain ⟨C, E, k, State, hFin, machine, hmach⟩ :=
    exists_monteCarlo_of_verifier (tau := tauEst) hℓ_poly hV_ftps
  refine ⟨C, E, k, State, hFin, machine, fun ef => ?_⟩
  obtain ⟨hhalt, hspace, heval⟩ := hmach ef
  refine ⟨⟨hhalt, hspace⟩, fun hef => ⟨tauEst_eq_depth hef, ?_, ?_⟩⟩
  · intro hno
    rw [heval]
    have hconst : (fun w : List Bool => [V (ef, w)]) = Function.const _ [false] := by
      funext w
      dsimp only [V, Function.const_apply]
      by_cases h1 : ef.graph.n = 1
      · exfalso
        apply hno
        let v0 : Fin ef.graph.n := ⟨0, by omega⟩
        refine ⟨v0, v0, SimpleGraph.Walk.nil, ?_⟩
        rw [SimpleGraph.Walk.isHamiltonian_iff_finite_and_isPath_and_length_eq,
          Nat.card_eq_fintype_card, Fintype.card_fin]
        exact ⟨inferInstance, SimpleGraph.Walk.IsPath.nil, by simp [h1]⟩
      · by_cases h2 : 2 ≤ ef.graph.n
        · simp only [beq_iff_eq, h1, ↓reduceIte, h2, decide_true]
          obtain ⟨hefA, _, hGA⟩ := apexElimInput_spec hef
          have hnoPcc :
              ¬HasPartialCycleCover (apexElimInput ef).graph.graph 1 (ef.graph.n + 1) := by
            intro hcov
            apply hno
            rw [hasHamiltonianPath_iff_hasPartialCycleCover ef.graph.graph
              (by simpa [Fintype.card_fin] using h2), Fintype.card_fin]
            have hcov' : HasPartialCycleCover (apexUGraph ef.graph).graph 1 (ef.graph.n + 1) := by
              rwa [← hGA]
            exact (hasPartialCycleCover_iff_of_iso (apexUGraph_iso ef.graph) 1 (ef.graph.n + 1)).mp
              hcov'
          rw [(generalPccVerifier_sound (x := toPcc ef) hefA).1 hnoPcc w]
        · simp [h1, h2]
    rw [hconst, PMF.map_const]
  · intro hyes
    rw [heval]
    by_cases h1 : ef.graph.n = 1
    · have hconst : (fun w : List Bool => [V (ef, w)]) = Function.const _ [true] := by
        funext w; simp [V, h1]
      rw [hconst, PMF.map_const, PMF.pure_apply_self]
      norm_num
    · have h0 : ef.graph.n ≠ 0 := by
        intro h0
        rcases hyes with ⟨u, _, _, _⟩
        have := u.isLt; omega
      have h2 : 2 ≤ ef.graph.n := by omega
      obtain ⟨hefA, _, hGA⟩ := apexElimInput_spec hef
      have hyesPcc : HasPartialCycleCover (apexElimInput ef).graph.graph 1 (ef.graph.n + 1) := by
        rw [hasHamiltonianPath_iff_hasPartialCycleCover ef.graph.graph
          (by simpa [Fintype.card_fin] using h2), Fintype.card_fin] at hyes
        have hcov' : HasPartialCycleCover (apexUGraph ef.graph).graph 1 (ef.graph.n + 1) :=
          (hasPartialCycleCover_iff_of_iso (apexUGraph_iso ef.graph) 1 (ef.graph.n + 1)).mpr hyes
        rwa [hGA]
      have hVeq : (fun w : List Bool => [V (ef, w)]) =
          fun w : List Bool => [generalPccVerifier (toPcc ef, w)] := by
        funext w; simp [V, h1, h2]
      rw [hVeq]
      exact (generalPccVerifier_sound (x := toPcc ef) hefA).2 hyesPcc

/-! ### 4. `s`-`t` Hamiltonian Path (`theorem_st_hamiltonian_path`) -/

/-- **`s`-`t` Hamiltonian Path** (`Corollary corollary:main:applications`, `main.tex:167-170`):
`4 ^ τ · poly(|input|)`-time, polynomial-space fair-coin multi-tape PTM with zero false positives
and false-negative probability at most `1 / 2`. -/
theorem theorem_st_hamiltonian_path :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : ElimForestInput × (ℕ × ℕ)),
        let encX := encPair encElimForestInput (encPair encNat encNat)
        let Tbound := C * 4 ^ tauEst x.1 * ((encX x).length + 1) ^ E
        HaltsInFactorTimePolySpace machine C E (tauEst x.1) (encX x) ∧
        ∀ (hef : x.1.IsValid) (hs : x.2.1 < x.1.graph.n) (ht : x.2.2 < x.1.graph.n),
          tauEst x.1 = (x.1.elimForest hef).depth ∧
          (¬HasSTHamiltonianPath x.1.graph.graph ⟨x.2.1, hs⟩ ⟨x.2.2, ht⟩ →
            ProbComp.eval (machine.runClosed Tbound (encX x)) = PMF.pure [false]) ∧
          (HasSTHamiltonianPath x.1.graph.graph ⟨x.2.1, hs⟩ ⟨x.2.2, ht⟩ →
            (1 / 2 : ENNReal) ≤
              ProbComp.eval (machine.runClosed Tbound (encX x)) [true]) := by
  let encX := encPair encElimForestInput (encPair encNat encNat)
  let toPcc : ElimForestInput × (ℕ × ℕ) → PartialCycleCoverInput :=
    fun x => ⟨stApexElimInput x.1 x.2.1 x.2.2, 1, x.1.graph.n + 1⟩
  have htoPcc : ComputableInPolyTime toPcc encX encPartialCycleCoverInput :=
    pccInput_mk_polyTime stApexElimInput_polyTime (const (encOut := encNat) 1)
      (unary_to_binary.comp
        (unary_add.comp
          ((ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp (fst _ _))).prod
            (const (encOut := encUnary) 1))))
  have hℓ_poly := randBitCount_subdivide_comp_polyTime htoPcc
  let V : (ElimForestInput × (ℕ × ℕ)) × List Bool → Bool := fun p =>
    if (p.1.1.graph.n == 1) && (p.1.2.1 == p.1.2.2) then true
    else if decide (2 ≤ p.1.1.graph.n) && (p.1.2.1 != p.1.2.2) then
      generalPccVerifier (toPcc p.1, p.2)
    else false
  let enc := encPair encX encBits
  have hx : ComputableInPolyTime (fun p : (ElimForestInput × (ℕ × ℕ)) × List Bool => p.1)
      enc encX := fst _ _
  have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hx.fst')
  have hs := hx.snd'.fst'
  have ht := hx.snd'.snd'
  have hc1 : ComputableInPolyTime
      (fun p : (ElimForestInput × (ℕ × ℕ)) × List Bool =>
        (p.1.1.graph.n == 1) && (p.1.2.1 == p.1.2.2)) enc encBool :=
    (bool_and' (unary_beq hn (const (encOut := encUnary) 1)) (hs.beq ht)).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  have hc2 : ComputableInPolyTime
      (fun p : (ElimForestInput × (ℕ × ℕ)) × List Bool =>
        decide (2 ≤ p.1.1.graph.n) && (p.1.2.1 != p.1.2.2)) enc encBool :=
    (bool_and' (unary_le' (const (encOut := encUnary) 2) hn) (hs.bne ht)).of_enc_eq fun _ => by
      simp only [Function.comp_apply]
  obtain ⟨cV, hV_ftps⟩ := twoBranchPcc_factorTimePolySpace (efOf := Prod.fst) hc1 hc2 htoPcc
    (fun x => tauEst_stApexElimInput_le x.1 x.2.1 x.2.2)
  obtain ⟨C, E, k, State, hFin, machine, hmach⟩ :=
    exists_monteCarlo_of_verifier (tau := fun x : ElimForestInput × (ℕ × ℕ) => tauEst x.1)
      hℓ_poly hV_ftps
  refine ⟨C, E, k, State, hFin, machine, fun x => ?_⟩
  obtain ⟨hhalt, hspace, heval⟩ := hmach x
  refine ⟨⟨hhalt, hspace⟩, fun hef hs ht => ⟨tauEst_eq_depth hef, ?_, ?_⟩⟩
  · intro hno
    rw [heval]
    have hconst : (fun w : List Bool => [V (x, w)]) = Function.const _ [false] := by
      funext w
      dsimp only [V, Function.const_apply]
      by_cases h1 : x.1.graph.n = 1
      · have hst : (⟨x.2.1, hs⟩ : Fin x.1.graph.n) = ⟨x.2.2, ht⟩ := Fin.ext (by omega)
        exfalso
        apply hno
        refine ⟨SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl hst, ?_⟩
        rw [SimpleGraph.Walk.isHamiltonian_iff_finite_and_isPath_and_length_eq,
          Nat.card_eq_fintype_card, Fintype.card_fin]
        exact ⟨inferInstance, by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
          exact SimpleGraph.Walk.IsPath.nil.support_nodup, by simp [h1]⟩
      · have h2 : 2 ≤ x.1.graph.n := by omega
        by_cases hne : x.2.1 ≠ x.2.2
        · obtain ⟨hefA, _, hGA⟩ := stApexElimInput_spec hef x.2.1 x.2.2
          have hnoPcc :
              ¬HasPartialCycleCover (stApexElimInput x.1 x.2.1 x.2.2).graph.graph 1
                (x.1.graph.n + 1) := by
            intro hcov
            apply hno
            rw [hasSTHamiltonianPath_iff_hasPartialCycleCover x.1.graph.graph
              (by simpa [Fintype.card_fin] using h2) (fun h => hne (congrArg Fin.val h)),
              Fintype.card_fin]
            have hcov' : HasPartialCycleCover (stApexUGraph x.1.graph x.2.1 x.2.2).graph 1
                (x.1.graph.n + 1) := by rwa [← hGA]
            exact (hasPartialCycleCover_iff_of_iso (stApexUGraph_iso x.1.graph hs ht) 1
              (x.1.graph.n + 1)).mp hcov'
          have hf := (generalPccVerifier_sound (x := toPcc x) hefA).1 hnoPcc w
          simp [h1, h2, hne, hf]
        · have heq : x.2.1 = x.2.2 := not_not.mp hne
          simp [h1, heq]
    rw [hconst, PMF.map_const]
  · intro hyes
    rw [heval]
    by_cases h1 : x.1.graph.n = 1
    · have hst : x.2.1 = x.2.2 := by omega
      have hconst : (fun w : List Bool => [V (x, w)]) = Function.const _ [true] := by
        funext w; simp [V, h1, hst]
      rw [hconst, PMF.map_const, PMF.pure_apply_self]
      norm_num
    · have h2 : 2 ≤ x.1.graph.n := by omega
      have hne : x.2.1 ≠ x.2.2 := by
        intro heq
        rcases hyes with ⟨p, hp⟩
        have hplen : p.length + 1 = x.1.graph.n := by
          simpa [Fintype.card_fin] using hp.length_add_one_eq
        have hst : (⟨x.2.1, hs⟩ : Fin x.1.graph.n) = ⟨x.2.2, ht⟩ := Fin.ext heq
        have hp' : (p.copy rfl hst.symm).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
          exact hp.isPath.support_nodup
        have hnil := SimpleGraph.Walk.isPath_iff_nil.mp hp'
        have h0 : p.length = 0 := by simpa [SimpleGraph.Walk.length_copy] using hnil.length_eq_zero
        omega
      obtain ⟨hefA, _, hGA⟩ := stApexElimInput_spec hef x.2.1 x.2.2
      have hyesPcc :
          HasPartialCycleCover (stApexElimInput x.1 x.2.1 x.2.2).graph.graph 1
            (x.1.graph.n + 1) := by
        rw [hasSTHamiltonianPath_iff_hasPartialCycleCover x.1.graph.graph
          (by simpa [Fintype.card_fin] using h2) (fun h => hne (congrArg Fin.val h)),
          Fintype.card_fin] at hyes
        have hcov' : HasPartialCycleCover (stApexUGraph x.1.graph x.2.1 x.2.2).graph 1
            (x.1.graph.n + 1) :=
          (hasPartialCycleCover_iff_of_iso (stApexUGraph_iso x.1.graph hs ht) 1
            (x.1.graph.n + 1)).mpr hyes
        rwa [hGA]
      have hVeq : (fun w : List Bool => [V (x, w)]) =
          fun w : List Bool => [generalPccVerifier (toPcc x, w)] := by
        funext w; simp [V, h1, h2, hne]
      rw [hVeq]
      exact (generalPccVerifier_sound (x := toPcc x) hefA).2 hyesPcc

/-! ### 5. Long Path (`theorem_long_path`) -/

/-- **Long Path** (`Corollary corollary:main:applications`, `main.tex:167-170`):
`4 ^ τ · poly(|input|)`-time, polynomial-space fair-coin multi-tape PTM with zero false positives
and false-negative probability at most `1 / 2`. -/
theorem theorem_long_path :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : ElimForestInput × ℕ),
        DecidesOneSided machine C E x.1 (encPair encElimForestInput encNat x)
          (HasLongPath x.1.graph.graph x.2) := by
  let encX := encPair encElimForestInput encNat
  let toPcc : ElimForestInput × ℕ → PartialCycleCoverInput :=
    fun x => ⟨apexElimInput x.1, 1, x.2 + 1⟩
  have htoPcc : ComputableInPolyTime toPcc encX encPartialCycleCoverInput :=
    pccInput_mk_polyTime (apexElimInput_polyTime.comp (fst _ _)) (const (encOut := encNat) 1)
      (binary_add' (snd _ _) (const (encOut := encNat) 1))
  have hℓ_poly := randBitCount_subdivide_comp_polyTime htoPcc
  let V : (ElimForestInput × ℕ) × List Bool → Bool := fun p =>
    if (p.1.2 == 0) || ((p.1.2 == 1) && decide (1 ≤ p.1.1.graph.n)) then true
    else if decide (2 ≤ p.1.2) then generalPccVerifier (toPcc p.1, p.2)
    else false
  let enc := encPair encX encBits
  have hx : ComputableInPolyTime (fun p : (ElimForestInput × ℕ) × List Bool => p.1) enc encX :=
    fst _ _
  have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hx.fst')
  have hl := hx.snd'
  have hc1 : ComputableInPolyTime
      (fun p : (ElimForestInput × ℕ) × List Bool =>
        (p.1.2 == 0) || ((p.1.2 == 1) && decide (1 ≤ p.1.1.graph.n))) enc encBool :=
    (bool_or' (hl.beq (const (encOut := encNat) 0))
      (bool_and' (hl.beq (const (encOut := encNat) 1))
        (unary_le' (const (encOut := encUnary) 1) hn))).of_enc_eq fun _ => by
          simp only [Function.comp_apply]
  have hc2 : ComputableInPolyTime
      (fun p : (ElimForestInput × ℕ) × List Bool => decide (2 ≤ p.1.2)) enc encBool :=
    binary_le' (const (encOut := encNat) 2) hl
  obtain ⟨cV, hV_ftps⟩ := twoBranchPcc_factorTimePolySpace (efOf := Prod.fst) hc1 hc2 htoPcc
    (fun x => tauEst_apexElimInput_le x.1)
  refine decidesOneSided_of_verifier (efOf := Prod.fst) hℓ_poly hV_ftps (fun x hef hno w => ?_)
    (fun x hef hyes => ?_)
  · dsimp only [V]
    by_cases h0 : x.2 = 0
    · exact False.elim (hno (Or.inl h0))
    · by_cases h1 : x.2 = 1
      · have hn0 : ¬(1 ≤ x.1.graph.n) := by
          intro hn1
          exact hno (Or.inr ⟨⟨0, hn1⟩, ⟨0, hn1⟩, SimpleGraph.Walk.nil,
            SimpleGraph.Walk.IsPath.nil, by simp [h1]⟩)
        simp [h1, hn0]
      · have h2 : 2 ≤ x.2 := by omega
        obtain ⟨hefA, _, hGA⟩ := apexElimInput_spec hef
        have hnoPcc : ¬HasPartialCycleCover (apexElimInput x.1).graph.graph 1 (x.2 + 1) := by
          intro hcov
          apply hno
          rw [hasLongPath_iff_hasPartialCycleCover x.1.graph.graph h2]
          have hcov' : HasPartialCycleCover (apexUGraph x.1.graph).graph 1 (x.2 + 1) := by
            rwa [← hGA]
          exact (hasPartialCycleCover_iff_of_iso (apexUGraph_iso x.1.graph) 1 (x.2 + 1)).mp hcov'
        have hf := (generalPccVerifier_sound (x := toPcc x) hefA).1 hnoPcc w
        simp [h0, h1, h2, hf]
  · by_cases h0 : x.2 = 0
    · have hconst : (fun w : List Bool => [V (x, w)]) = Function.const _ [true] := by
        funext w; simp [V, h0]
      rw [hconst, PMF.map_const, PMF.pure_apply_self]
      norm_num
    · by_cases h1 : x.2 = 1
      · have hn1 : 1 ≤ x.1.graph.n := by
          rcases hyes with h0' | ⟨u, _, _, _, _⟩
          · exact False.elim (h0 h0')
          · have := u.isLt; omega
        have hconst : (fun w : List Bool => [V (x, w)]) = Function.const _ [true] := by
          funext w; simp [V, h1, hn1]
        rw [hconst, PMF.map_const, PMF.pure_apply_self]
        norm_num
      · have h2 : 2 ≤ x.2 := by omega
        obtain ⟨hefA, _, hGA⟩ := apexElimInput_spec hef
        have hyesPcc : HasPartialCycleCover (apexElimInput x.1).graph.graph 1 (x.2 + 1) := by
          rw [hasLongPath_iff_hasPartialCycleCover x.1.graph.graph h2] at hyes
          have hcov' : HasPartialCycleCover (apexUGraph x.1.graph).graph 1 (x.2 + 1) :=
            (hasPartialCycleCover_iff_of_iso (apexUGraph_iso x.1.graph) 1 (x.2 + 1)).mpr hyes
          rwa [hGA]
        have hVeq : (fun w : List Bool => [V (x, w)]) =
            fun w : List Bool => [generalPccVerifier (toPcc x, w)] := by
          funext w; simp [V, h0, h1, h2]
        rw [hVeq]
        exact (generalPccVerifier_sound (x := toPcc x) hefA).2 hyesPcc

/-! ### 6. Long Cycle (`theorem_long_cycle`) -/

private abbrev LcLoopState := ((ElimForestInput × ℕ) × List Bool) × Bool

private def encLcLoopState : LcLoopState ↪ List Bool :=
  encPair (encPair (encPair encElimForestInput encNat) encBits) encBool

private def lcLoopBody (p : ℕ × LcLoopState) : LcLoopState :=
  let ℓ' := p.1
  let st := p.2
  let ef := st.1.1.1
  let ℓ := st.1.1.2
  let bits := st.1.2
  let found := st.2
  let hit := if decide (3 ≤ ℓ') && decide (ℓ ≤ ℓ') then
    generalPccVerifier (⟨ef, 1, ℓ'⟩, bits) else false
  (st.1, found || hit)

private theorem lcLoopCond_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × LcLoopState => decide (3 ≤ p.1) && decide (p.2.1.1.2 ≤ p.1))
      (encPair encNat encLcLoopState) encBool :=
  (bool_and' (binary_le' (const (encOut := encNat) 3) (fst _ _))
    (binary_le' (snd encNat encLcLoopState).fst'.fst'.snd' (fst _ _))).of_enc_eq fun _ => rfl

private theorem lcLoopToPcc_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × LcLoopState => ((⟨p.2.1.1.1, 1, p.1⟩ : PartialCycleCoverInput), p.2.1.2))
      (encPair encNat encLcLoopState) (encPair encPartialCycleCoverInput encBits) := by
  let enc := encPair encNat encLcLoopState
  have hl' : ComputableInPolyTime (fun p : ℕ × LcLoopState => p.1) enc encNat := fst _ _
  have hst : ComputableInPolyTime (fun p : ℕ × LcLoopState => p.2) enc encLcLoopState := snd _ _
  have hpcc := pccInput_mk_polyTime hst.fst'.fst'.fst' (const (encOut := encNat) 1) hl'
  exact hpcc.prod hst.fst'.snd'

private noncomputable def lcLoopBodyCert :
    NativeCertificate lcLoopBody (encPair encNat encLcLoopState) encLcLoopState :=
  let enc := encPair encNat encLcLoopState
  let hhit : NativeCertificate
      (fun p : ℕ × LcLoopState =>
        if decide (3 ≤ p.1) && decide (p.2.1.1.2 ≤ p.1) then
          generalPccVerifier (⟨p.2.1.1.1, 1, p.1⟩, p.2.1.2)
        else false) enc encBool :=
    NativeCertificate.branch (NativeCertificate.ofPolyTime lcLoopCond_polyTime)
      (generalPccCert.comp (NativeCertificate.ofPolyTime lcLoopToPcc_polyTime))
      (NativeCertificate.const false)
  let hpost : ComputableInPolyTime
      (fun q : (ℕ × LcLoopState) × Bool => (q.1.2.1, q.1.2.2 || q.2))
      (encPair enc encBool) encLcLoopState := by
    let enc2 := encPair enc encBool
    have h1 : ComputableInPolyTime (fun q : (ℕ × LcLoopState) × Bool => q.1) enc2 enc := fst _ _
    have h2 : ComputableInPolyTime (fun q : (ℕ × LcLoopState) × Bool => q.2) enc2 encBool := snd _ _
    exact (h1.snd'.fst'.prod (bool_or' h1.snd'.snd' h2)).of_enc_eq fun _ => by
      simp only [encLcLoopState]
  ((NativeCertificate.ofPolyTime hpost).comp ((NativeCertificate.ofPolyTime id').prod hhit)).congr
    fun _ => rfl

private theorem lcLoopBodyCert_factorTimePolySpace :
    lcLoopBodyCert.FactorTimePolySpace (fun p => 4 ^ tauEst p.2.1.1.1) := by
  unfold lcLoopBodyCert
  dsimp only
  refine NativeCertificate.FactorTimePolySpace.congr ?_ _
  refine NativeCertificate.FactorTimePolySpace.comp_ofPolyTime ?_
    (fun (p : ℕ × LcLoopState) => Nat.one_le_pow (tauEst p.2.1.1.1) 4 (by omega)) _
  have h1 := NativeCertificate.FactorTimePolySpace.ofPolyTime
    (id' (encIn := encPair encNat encLcLoopState))
  have hhit := NativeCertificate.FactorTimePolySpace.branch
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime lcLoopCond_polyTime).mono
      (K' := fun p : ℕ × LcLoopState => 4 ^ tauEst p.2.1.1.1)
      fun _ => Nat.one_le_pow _ _ (by omega))
    (generalPccCert_factorTimePolySpace.comp_polyPre
      (K₂ := fun q : PartialCycleCoverInput × List Bool => 4 ^ tauEst q.1.ef)
      lcLoopToPcc_polyTime (fun _ => Nat.one_le_pow _ _ (by omega)))
    (fun _ _ => le_rfl)
    ((NativeCertificate.FactorTimePolySpace.ofIsPolynomial
      (NativeCertificate.const_isPolynomial (eb := encBool) false)).mono
      (K' := fun p : ℕ × LcLoopState => 4 ^ tauEst p.2.1.1.1)
      fun _ => Nat.one_le_pow _ _ (by omega))
  exact (h1.prod hhit).mono_const 2
    (K' := fun p : ℕ × LcLoopState => 4 ^ tauEst p.2.1.1.1) fun p => by
      have := Nat.one_le_pow (tauEst p.2.1.1.1) 4 (by omega); omega

private theorem lcLoop_prefix_inv (x : ElimForestInput × ℕ) (bits : List Bool) :
    ∀ j,
      let st := (IndexFold.run lcLoopBody j ((x, bits), false)).2
      st.1 = (x, bits) ∧
      (st.2 = true ↔
        ∃ ℓ' < j, 3 ≤ ℓ' ∧ x.2 ≤ ℓ' ∧ generalPccVerifier (⟨x.1, 1, ℓ'⟩, bits) = true) := by
  intro j
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp
  | succ j ih =>
    rcases ih with ⟨h1, h2⟩
    have hidx := IndexFold.run_index lcLoopBody j ((x, bits), false)
    rw [IndexFold.run_succ, IndexFold.step]
    set st0 := IndexFold.run lcLoopBody j ((x, bits), false)
    change (lcLoopBody st0).1 = (x, bits) ∧ ((lcLoopBody st0).2 = true ↔ _)
    unfold lcLoopBody
    dsimp only
    rw [h1, hidx]
    refine ⟨rfl, ?_⟩
    simp only [Bool.or_eq_true, h2]
    constructor
    · rintro (⟨ℓ', hlt, h3, hge, hhit⟩ | hhit)
      · exact ⟨ℓ', Nat.lt_succ_of_lt hlt, h3, hge, hhit⟩
      · by_cases hc : 3 ≤ j ∧ x.2 ≤ j
        · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte] at hhit
          exact ⟨j, Nat.lt_succ_self j, hc.1, hc.2, hhit⟩
        · have hcf : (decide (3 ≤ j) && decide (x.2 ≤ j)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
          simp [hcf] at hhit
    · rintro ⟨ℓ', hlt, h3, hge, hhit⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact Or.inl ⟨ℓ', hlt', h3, hge, hhit⟩
      · exact Or.inr (by simp [h3, hge, hhit])

/-- **Long Cycle** (`Corollary corollary:main:applications`, `main.tex:167-170`):
`4 ^ τ · poly(|input|)`-time, polynomial-space fair-coin multi-tape PTM with zero false positives
and false-negative probability at most `1 / 2`. -/
theorem theorem_long_cycle :
    ∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : ElimForestInput × ℕ),
        DecidesOneSided machine C E x.1 (encPair encElimForestInput encNat x)
          (HasLongCycle x.1.graph.graph x.2) := by
  let encX := encPair encElimForestInput encNat
  let randLen : ElimForestInput × ℕ → ℕ :=
    fun x => randBitCount (subdivideInput ⟨x.1, 1, 0⟩).ef.graph
  have hℓ_poly : ComputableInPolyTime randLen encX encUnary := by
    have hbase : ComputableInPolyTime
        (fun x : ElimForestInput × ℕ => (⟨x.1, 1, 0⟩ : PartialCycleCoverInput))
        encX encPartialCycleCoverInput :=
      pccInput_mk_polyTime (fst _ _) (const (encOut := encNat) 1) (const (encOut := encNat) 0)
    exact randBitCount_polyTime.comp
      (elimForestInput_graph_polyTime.comp
        (pccInput_ef_polyTime.comp (subdivideInput_polyTime.comp hbase)))
  let V : (ElimForestInput × ℕ) × List Bool → Bool := fun p =>
    (IndexFold.run lcLoopBody (p.1.1.graph.n + 1) (p, false)).2.2
  let enc := encPair encX encBits
  have hcnt : ComputableInPolyTime
      (fun p : (ElimForestInput × ℕ) × List Bool => p.1.1.graph.n + 1) enc encNat :=
    unary_to_binary.comp
      (unary_add.comp
        ((ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp (fst _ _).fst')).prod
          (const (encOut := encUnary) 1)))
  have hinit : ComputableInPolyTime
      (fun p : (ElimForestInput × ℕ) × List Bool => ((p, false) : LcLoopState))
      enc encLcLoopState :=
    ((id' (encIn := enc)).prod (const (encOut := encBool) false)).of_enc_eq fun _ => by
      simp only [encLcLoopState, enc, encX]
  let cV : NativeCertificate V enc encBool :=
    (NativeCertificate.ofPolyTime ((snd encNat encLcLoopState).snd')).comp
      (IndexFold.certificate (NativeCertificate.ofPolyTime hcnt)
        (NativeCertificate.ofPolyTime hinit) lcLoopBodyCert)
  have hV_ftps : cV.FactorTimePolySpace (fun p => 4 ^ tauEst p.1.1) := by
    refine NativeCertificate.FactorTimePolySpace.comp_ofPolyTime ?_
      (fun (p : (ElimForestInput × ℕ) × List Bool) => Nat.one_le_pow (tauEst p.1.1) 4 (by omega)) _
    have hn_le : ∀ p : (ElimForestInput × ℕ) × List Bool, p.1.1.graph.n ≤ (enc p).length := by
      intro p
      have h1 : p.1.1.graph.n ≤ (encUGraph p.1.1.graph).length := by
        rw [encUGraph_apply, UGraphInstance.length_encode]; omega
      have h2 : (encUGraph p.1.1.graph).length ≤ (encElimForestInput p.1.1).length := by
        rw [encElimForestInput_apply, length_encPair]; dsimp only; omega
      have h3 : (encElimForestInput p.1.1).length ≤ (encX p.1).length := by
        rw [length_encPair]; omega
      have h4 : (encX p.1).length ≤ (enc p).length := by
        have hlen := length_encPair (enc₁ := encX) (enc₂ := encBits) p
        change (encX p.1).length ≤ (encPair encX encBits p).length
        omega
      omega
    have hcnt_poly : PolyBounded (fun p : (ElimForestInput × ℕ) × List Bool => (enc p).length)
        (fun p => p.1.1.graph.n + 1) :=
      (PolyBounded.self.add (.const 1)).mono fun p => Nat.add_le_add_right (hn_le p) 1
    have hinit_poly : PolyBounded (fun p : (ElimForestInput × ℕ) × List Bool => (enc p).length)
        (fun p => (encLcLoopState (p, false)).length + 2) :=
      (hinit.polyBounded_length).add (.const 2)
    exact IndexFold.certificate_factorTimePolySpace_of_polyBounded
      (NativeCertificate.ofPolyTime_isPolynomial hcnt)
      (NativeCertificate.ofPolyTime_isPolynomial hinit)
      lcLoopBodyCert_factorTimePolySpace
      hcnt_poly
      (fun p => Nat.one_le_pow (tauEst p.1.1) 4 (by omega))
      hinit_poly
      (fun p j _ => by
        have h1 := (lcLoop_prefix_inv p.1 p.2 j).1
        change 4 ^ tauEst (IndexFold.run lcLoopBody j _).2.1.1.1 ≤ 4 ^ tauEst p.1.1
        rw [congrArg (fun q => q.1.1) h1])
      (fun p j _ => by
        have h1 := (lcLoop_prefix_inv p.1 p.2 j).1
        set st := (IndexFold.run lcLoopBody j (p, false)).2
        have hb : (encBool st.2).length = (encBool false).length := by cases st.2 <;> rfl
        have heq : (encLcLoopState st).length = (encLcLoopState (p, false)).length := by
          rw [encLcLoopState, length_encPair, h1, hb]
          symm
          exact length_encPair _
        omega)
  refine decidesOneSided_of_verifier (efOf := Prod.fst) hℓ_poly hV_ftps (fun x hef hno w => ?_)
    (fun x hef hyes => ?_)
  · dsimp only [V]
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨ℓ', hlt, h3, hge, hhit⟩ := (lcLoop_prefix_inv x w (x.1.graph.n + 1)).2.mp htrue
    have hnoPcc : ¬HasPartialCycleCover x.1.graph.graph 1 ℓ' := by
      intro hcov
      apply hno
      rw [hasLongCycle_iff_exists_hasPartialCycleCover, Fintype.card_fin]
      exact ⟨ℓ', max_le h3 hge, Nat.le_of_lt_succ hlt, hcov⟩
    have hbad := (generalPccVerifier_sound (x := ⟨x.1, 1, ℓ'⟩) hef).1 hnoPcc w
    rw [hbad] at hhit
    cases hhit
  · rw [hasLongCycle_iff_exists_hasPartialCycleCover, Fintype.card_fin] at hyes
    obtain ⟨ℓ₀, hge, hle, hcov⟩ := hyes
    have h3 : 3 ≤ ℓ₀ := (le_max_left 3 x.2).trans hge
    have hℓ : x.2 ≤ ℓ₀ := (le_max_right 3 x.2).trans hge
    have hsound := (generalPccVerifier_sound (x := ⟨x.1, 1, ℓ₀⟩) hef).2 hcov
    have hrand_eq : randBitCount (subdivideInput ⟨x.1, 1, ℓ₀⟩).ef.graph = randLen x := by
      dsimp only [randLen]
      rw [subdivideInput_ef_eq x.1 1 ℓ₀ 1 0]
    rw [hrand_eq] at hsound
    refine hsound.trans ?_
    rw [Cslib.BitString.uniformList_map_apply, Cslib.BitString.uniformList_map_apply]
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card fun r hr => ?_)) _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.cons.injEq, and_true] at hr ⊢
    exact (lcLoop_prefix_inv x (List.ofFn r) (x.1.graph.n + 1)).2.mpr
      ⟨ℓ₀, Nat.lt_succ_of_le hle, h3, hℓ, hr⟩

/-! ### Headline Corollary `corollary:main:applications` (`main.tex:167-170`) -/

/-- **Corollary `corollary:main:applications`** (`main.tex:167-170`):
Given a graph `G`, parameters `k, ℓ` (or endpoints `s, t`) as needed, and an elimination forest of
depth `τ` for `G`, each of **Hamiltonian Cycle**, **Hamiltonian Path**,
**`s`-`t` Hamiltonian Path**, **Long Cycle**, **Long Path**, and **Min Cycle Cover** admits a
fair-coin multi-tape probabilistic Turing machine running in worst-case time
`C · 4 ^ τ · (|input| + 1) ^ E` and all-branch workspace `C · (|input| + 1) ^ E` with zero false
positives and false-negative probability at most `1 / 2`. -/
theorem corollary_main_applications :
    (∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (ef : ElimForestInput),
        DecidesOneSided machine C E ef (encElimForestInput ef)
          (HasHamiltonianCycle ef.graph.graph)) ∧
    (∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (ef : ElimForestInput),
        DecidesOneSided machine C E ef (encElimForestInput ef)
          (HasHamiltonianPath ef.graph.graph)) ∧
    (∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : ElimForestInput × (ℕ × ℕ)),
        let encX := encPair encElimForestInput (encPair encNat encNat)
        let Tbound := C * 4 ^ tauEst x.1 * ((encX x).length + 1) ^ E
        HaltsInFactorTimePolySpace machine C E (tauEst x.1) (encX x) ∧
        ∀ (hef : x.1.IsValid) (hs : x.2.1 < x.1.graph.n) (ht : x.2.2 < x.1.graph.n),
          tauEst x.1 = (x.1.elimForest hef).depth ∧
          (¬HasSTHamiltonianPath x.1.graph.graph ⟨x.2.1, hs⟩ ⟨x.2.2, ht⟩ →
            ProbComp.eval (machine.runClosed Tbound (encX x)) = PMF.pure [false]) ∧
          (HasSTHamiltonianPath x.1.graph.graph ⟨x.2.1, hs⟩ ⟨x.2.2, ht⟩ →
            (1 / 2 : ENNReal) ≤
              ProbComp.eval (machine.runClosed Tbound (encX x)) [true])) ∧
    (∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : ElimForestInput × ℕ),
        DecidesOneSided machine C E x.1 (encPair encElimForestInput encNat x)
          (HasLongCycle x.1.graph.graph x.2)) ∧
    (∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : ElimForestInput × ℕ),
        DecidesOneSided machine C E x.1 (encPair encElimForestInput encNat x)
          (HasLongPath x.1.graph.graph x.2)) ∧
    (∃ (C E k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapePTM k Bool State),
      ∀ (x : ElimForestInput × ℕ),
        DecidesOneSided machine C E x.1 (encPair encElimForestInput encNat x)
          (HasMinCycleCover x.1.graph.graph x.2)) :=
  ⟨theorem_hamiltonian_cycle, theorem_hamiltonian_path, theorem_st_hamiltonian_path,
    theorem_long_cycle, theorem_long_path, theorem_min_cycle_cover⟩

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

/-- The 4-cycle `C₄` on `Fin 4` as a `UGraphInstance`. -/
private def c4UGraph : UGraphInstance where
  n := 4
  adj i j := decide ((i.1 + 1) % 4 = j.1 ∨ (j.1 + 1) % 4 = i.1)
  symm i j := by simp only [or_comm]
  loopless i := by
    fin_cases i <;> decide

private def c4ElimInput : ElimForestInput :=
  ⟨c4UGraph, [0, 2, 0, 2]⟩

/-- The 4-clique `K₄` on `Fin 4` as a `UGraphInstance`. -/
private def k4UGraph : UGraphInstance where
  n := 4
  adj i j := decide (i.1 ≠ j.1)
  symm i j := by simp only [ne_comm]
  loopless i := by simp

private def k4ElimInput : ElimForestInput :=
  ⟨k4UGraph, [0, 0, 1, 2]⟩

private def c0 : Fin c4UGraph.n := ⟨0, by decide⟩
private def c1 : Fin c4UGraph.n := ⟨1, by decide⟩
private def c2 : Fin c4UGraph.n := ⟨2, by decide⟩
private def c3 : Fin c4UGraph.n := ⟨3, by decide⟩

private def k0 : Fin k4UGraph.n := ⟨0, by decide⟩
private def k1 : Fin k4UGraph.n := ⟨1, by decide⟩
private def k2 : Fin k4UGraph.n := ⟨2, by decide⟩
private def k3 : Fin k4UGraph.n := ⟨3, by decide⟩

private theorem c4Adj (u v : Fin c4UGraph.n) (h : c4UGraph.adj u v = true) :
    c4UGraph.graph.Adj u v := h

private theorem k4Adj (u v : Fin k4UGraph.n) (h : k4UGraph.adj u v = true) :
    k4UGraph.graph.Adj u v := h

private def c4Cycle : c4UGraph.graph.Walk c0 c0 :=
  .cons (c4Adj c0 c1 (by decide))
    (.cons (c4Adj c1 c2 (by decide))
      (.cons (c4Adj c2 c3 (by decide))
        (.cons (c4Adj c3 c0 (by decide)) .nil)))

private theorem c4Cycle_isCycle : c4Cycle.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨?_⟩, (fun h => by cases h), ?_⟩
  · simp only [c4Cycle, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
    decide
  · simp only [c4Cycle, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
    decide

private def c4Path : c4UGraph.graph.Walk c0 c3 :=
  .cons (c4Adj c0 c1 (by decide))
    (.cons (c4Adj c1 c2 (by decide))
      (.cons (c4Adj c2 c3 (by decide)) .nil))

private theorem c4Path_isPath : c4Path.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  simp only [c4Path, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
  decide

private def k4Tri : k4UGraph.graph.Walk k0 k0 :=
  .cons (k4Adj k0 k1 (by decide))
    (.cons (k4Adj k1 k2 (by decide))
      (.cons (k4Adj k2 k0 (by decide)) .nil))

private theorem k4Tri_isCycle : k4Tri.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨?_⟩, (fun h => by cases h), ?_⟩
  · simp only [k4Tri, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
    decide
  · simp only [k4Tri, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
    decide

private def k4Cycle : k4UGraph.graph.Walk k0 k0 :=
  .cons (k4Adj k0 k1 (by decide))
    (.cons (k4Adj k1 k2 (by decide))
      (.cons (k4Adj k2 k3 (by decide))
        (.cons (k4Adj k3 k0 (by decide)) .nil)))

private theorem k4Cycle_isCycle : k4Cycle.IsCycle := by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨?_⟩, (fun h => by cases h), ?_⟩
  · simp only [k4Cycle, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
    decide
  · simp only [k4Cycle, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
    decide

/-- **Unconditional non-degenerate joint witness on `C₄`** (4 vertices, 4 edges, bipartite,
depth 3): jointly satisfies `ElimForestInput.IsValid`, `IsBipartite`, `HasPartialCycleCover`,
`HasHamiltonianCycle`, `HasMinCycleCover`, `HasHamiltonianPath`, `HasSTHamiltonianPath`,
`HasLongCycle`, and `HasLongPath`, with `tauEst = 3`. -/
theorem witness_c4_joint :
    ∃ (ef : ElimForestInput) (hn : ef.graph.n = 4),
      ef.IsValid ∧ tauEst ef = 3 ∧
      ef.graph.graph.IsBipartite ∧
      HasPartialCycleCover ef.graph.graph 1 4 ∧
      HasHamiltonianCycle ef.graph.graph ∧
      HasMinCycleCover ef.graph.graph 1 ∧
      HasHamiltonianPath ef.graph.graph ∧
      HasSTHamiltonianPath ef.graph.graph ⟨0, by omega⟩ ⟨3, by omega⟩ ∧
      HasLongCycle ef.graph.graph 4 ∧
      HasLongPath ef.graph.graph 4 := by
  have hpcc : HasPartialCycleCover c4UGraph.graph 1 4 :=
    (exists_isCycle_length_eq_iff_hasPartialCycleCover_one c4UGraph.graph (by decide)).mp
      ⟨c0, c4Cycle, c4Cycle_isCycle, rfl⟩
  have hhamPath : c4Path.IsHamiltonian := by
    rw [SimpleGraph.Walk.isHamiltonian_iff_finite_and_isPath_and_length_eq,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    exact ⟨inferInstance, c4Path_isPath, rfl⟩
  refine ⟨c4ElimInput, rfl, ?_, ?_, ?_, hpcc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hvalid : isValidElimForestBool c4ElimInput = true := by decide
    exact (isValidElimForestBool_iff c4ElimInput).mp hvalid
  · decide
  · refine ⟨⟨fun i => if i.1 % 2 = 0 then 0 else 1, ?_⟩⟩
    intro i j hij
    change c4UGraph.adj i j = true at hij
    fin_cases i <;> fin_cases j <;> simp_all [c4UGraph]
  · rw [hasHamiltonianCycle_iff_hasPartialCycleCover, Fintype.card_fin]
    exact ⟨by decide, hpcc⟩
  · rw [hasMinCycleCover_iff_hasPartialCycleCover, Fintype.card_fin]
    exact hpcc
  · exact ⟨c0, c3, c4Path, hhamPath⟩
  · exact ⟨c4Path, hhamPath⟩
  · exact ⟨c0, c4Cycle, c4Cycle_isCycle, le_rfl⟩
  · exact Or.inr ⟨c0, c3, c4Path, c4Path_isPath, rfl⟩

/-- **Unconditional non-degenerate joint witness on `K₄`** (4 vertices, 6 edges, non-bipartite,
depth 4): witnesses the general non-bipartite case of `theorem_main_partialcyclecover` and
`corollary_main_applications`, including an odd-length 3-cycle (`HasPartialCycleCover _ 1 3`)
and a 4-vertex Hamiltonian cycle (`HasHamiltonianCycle`). -/
theorem witness_k4_joint :
    ∃ ef : ElimForestInput,
      ef.graph.n = 4 ∧ ef.IsValid ∧ tauEst ef = 4 ∧
      ¬ef.graph.graph.IsBipartite ∧
      HasPartialCycleCover ef.graph.graph 1 3 ∧
      HasHamiltonianCycle ef.graph.graph ∧
      HasLongCycle ef.graph.graph 3 := by
  refine ⟨k4ElimInput, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hvalid : isValidElimForestBool k4ElimInput = true := by decide
    exact (isValidElimForestBool_iff k4ElimInput).mp hvalid
  · decide
  · rintro ⟨c⟩
    have h01 : c k0 ≠ c k1 := c.valid (k4Adj k0 k1 (by decide))
    have h12 : c k1 ≠ c k2 := c.valid (k4Adj k1 k2 (by decide))
    have h02 : c k0 ≠ c k2 := c.valid (k4Adj k0 k2 (by decide))
    generalize c k0 = a at h01 h02
    generalize c k1 = b at h01 h12
    generalize c k2 = d at h12 h02
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
  · exact (exists_isCycle_length_eq_iff_hasPartialCycleCover_one k4UGraph.graph (by decide)).mp
      ⟨k0, k4Tri, k4Tri_isCycle, rfl⟩
  · rw [hasHamiltonianCycle_iff_hasPartialCycleCover, Fintype.card_fin]
    exact ⟨by decide,
      (exists_isCycle_length_eq_iff_hasPartialCycleCover_one k4UGraph.graph (by decide)).mp
        ⟨k0, k4Cycle, k4Cycle_isCycle, rfl⟩⟩
  · exact ⟨k0, k4Tri, k4Tri_isCycle, le_rfl⟩

end Papers.arxiv_2603_24492
