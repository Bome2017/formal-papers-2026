module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import Papers.arxiv_2604_22742.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePiPrimitives
import Papers.arxiv_2604_22742.Reduction

/-!
# Rich 2-to-1 Label Cover, Promise Minor Condition, and Theorem 2.2

This module formalizes Appendix E and **Theorem 2.2** of Demian Banakh and Katzper Michno,
*Boolean PCSPs through the lens of Fourier Analysis* (`arXiv:2604.22742`):

* Bipartite minor conditions (`MinorCondition`, `SatisfiedIn`, `IsTrivial`) and the Promise
  Minor Condition problem `PMC_m(M)` (`PMC`).
* The long-code / free-structure reduction `PMC_m(Pol(𝒜, ℬ)) ≤_p PCSP(𝒜, ℬ)`
  (`pmc_polyTimeReducible_pcsp`).
* Rich 2-to-1 Label Cover (`IsRichTwoToOne`, `GapRich2To1`) and the Rich 2-to-1 Conjecture
  (`Rich2To1Conjecture : Prop`).
* **Proposition E.1** (`gapRich2To1_polyTimeReducible_pmc`): every minion satisfying the random
  2-to-1 condition admits a polynomial-time reduction `GapRich_n[1, ε] ≤_p PMC_{2n}(M)`.
* **Theorem 2.2** (`pcsp_npHard_of_randomTwoToOneCondition`): assuming the Rich 2-to-1
  Conjecture, the random 2-to-1 condition implies NP-hardness of `PCSP(𝒜, ℬ)`.
-/

public section

open scoped BigOperators
open Finset Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

namespace Papers.arxiv_2604_22742

/-! ### Minor conditions and Promise Minor Condition (`PMC`) -/

/-- A minion is nonempty if it contains at least one operation of positive arity. -/
@[expose] def NonemptyMinion {A B : Type*} (M : Minion A B) : Prop :=
  ∃ (n : ℕ) (hn : 0 < n) (f : (Fin n → A) → B), M.mem hn f

theorem pol_nonempty {A B : Type*} {sig : List ℕ}
    {𝒜 : RelStruct A sig} {ℬ : RelStruct B sig} (hAB : HasHom 𝒜 ℬ) :
    NonemptyMinion (Pol 𝒜 ℬ) := by
  obtain ⟨h, hh⟩ := hAB
  refine ⟨1, Nat.one_pos, fun a => h (a 0), fun i t ht => ?_⟩
  exact hh i (fun r => t r 0) (ht 0)

theorem NonemptyMinion.exists_unary {A B : Type*} {M : Minion A B} (hM : NonemptyMinion M) :
    ∃ h : (Fin 1 → A) → B, M.mem Nat.one_pos h := by
  obtain ⟨n, hn, f, hf⟩ := hM
  exact ⟨minor f (fun _ => 0), M.minor_closed hn Nat.one_pos (fun _ => 0) hf⟩

/-- Finite payload of a minor identity of arities at most `m` (encoded as `a.1 + 1`, `b.1 + 1`). -/
@[ext]
structure MinorMapData (m : ℕ) where
  /-- Left arity minus one. -/
  lhsArity : Fin m
  /-- Right arity minus one. -/
  rhsArity : Fin m
  /-- Minor map `Fin (lhsArity + 1) → Fin (rhsArity + 1)`. -/
  map : Fin (lhsArity.1 + 1) → Fin (rhsArity.1 + 1)
  deriving DecidableEq

instance instFiniteMinorMapData (m : ℕ) : Finite (MinorMapData m) := by
  refine Finite.of_injective
    (fun d : MinorMapData m => (⟨d.lhsArity, d.rhsArity, d.map⟩ :
      Sigma fun a : Fin m => Sigma fun b : Fin m => Fin (a.1 + 1) → Fin (b.1 + 1)))
    (fun d₁ d₂ h => ?_)
  cases d₁; cases d₂
  simp only [Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, h⟩
  simp only [heq_eq_eq, Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, h⟩
  simp only [heq_eq_eq] at h
  rw [h]

/-- A single minor identity `f_lhs(x_{map(1)}, ..., x_{map(n)}) ≈ g_rhs(x_1, ..., x_k)`. -/
@[ext]
structure MinorIdentity (m : ℕ) where
  /-- Left functional symbol index. -/
  lhs : ℕ
  /-- Right functional symbol index. -/
  rhs : ℕ
  /-- Arities and minor map. -/
  data : MinorMapData m
  deriving DecidableEq

/-- A bipartite minor condition with symbol arities in `{1, ..., m}`. -/
@[ext]
structure MinorCondition (m : ℕ) where
  /-- Left symbol arities (minus one). -/
  lhsSyms : List (Fin m)
  /-- Right symbol arities (minus one). -/
  rhsSyms : List (Fin m)
  /-- Minor identities between left and right symbols. -/
  identities : List (MinorIdentity m)
  deriving DecidableEq

/-- A minor condition is well-formed if every identity refers to valid symbols of matching arity. -/
@[expose] def MinorCondition.WellFormed {m : ℕ} (mc : MinorCondition m) : Prop :=
  ∀ id ∈ mc.identities,
    ∃ (hu : id.lhs < mc.lhsSyms.length) (hv : id.rhs < mc.rhsSyms.length),
      mc.lhsSyms[id.lhs]'hu = id.data.lhsArity ∧
      mc.rhsSyms[id.rhs]'hv = id.data.rhsArity

/-- Encoding of a minor identity of arity bound `m`. -/
noncomputable def MinorIdentity.encoding (m : ℕ) : MinorIdentity m ↪ List Bool :=
  ⟨fun id => encPair encUnary (encPair encUnary (encFinite (MinorMapData m)))
      (id.lhs, (id.rhs, id.data)),
    fun a b h => by
      have h' := (encPair encUnary (encPair encUnary (encFinite (MinorMapData m)))).injective h
      exact MinorIdentity.ext (congrArg Prod.fst h')
        (congrArg (Prod.fst ∘ Prod.snd) h') (congrArg (Prod.snd ∘ Prod.snd) h')⟩

theorem MinorIdentity.encoding_apply (m : ℕ) (id : MinorIdentity m) :
    MinorIdentity.encoding m id =
      encPair encUnary (encPair encUnary (encFinite (MinorMapData m)))
        (id.lhs, (id.rhs, id.data)) := by
  rfl

/-- Encoding of a minor condition of arity bound `m`. -/
noncomputable def MinorCondition.encoding (m : ℕ) : MinorCondition m ↪ List Bool :=
  ⟨fun mc => encPair (encList (encFinEnum (Fin m)))
      (encPair (encList (encFinEnum (Fin m))) (encList (MinorIdentity.encoding m)))
      (mc.lhsSyms, (mc.rhsSyms, mc.identities)),
    fun a b h => by
      have h' := (encPair (encList (encFinEnum (Fin m)))
        (encPair (encList (encFinEnum (Fin m)))
          (encList (MinorIdentity.encoding m)))).injective h
      exact MinorCondition.ext (congrArg Prod.fst h')
        (congrArg (Prod.fst ∘ Prod.snd) h') (congrArg (Prod.snd ∘ Prod.snd) h')⟩

theorem MinorCondition.encoding_apply (m : ℕ) (mc : MinorCondition m) :
    MinorCondition.encoding m mc =
      encPair (encList (encFinEnum (Fin m)))
        (encPair (encList (encFinEnum (Fin m))) (encList (MinorIdentity.encoding m)))
        (mc.lhsSyms, (mc.rhsSyms, mc.identities)) := by
  rfl

/-- A minor condition `mc` is satisfied in minion `M` if there exist interpretations `ζL, ζR`
in `M` satisfying every identity `minor (ζL u) π = ζR v`. -/
@[expose] def MinorCondition.SatisfiedIn {m : ℕ} {A B : Type*}
    (M : Minion A B) (mc : MinorCondition m) : Prop :=
  ∃ (ζL : ℕ → (a : Fin m) → (Fin (a.1 + 1) → A) → B)
    (ζR : ℕ → (b : Fin m) → (Fin (b.1 + 1) → A) → B),
    (∀ (u : ℕ) (hu : u < mc.lhsSyms.length), M.mem (Nat.succ_pos _) (ζL u (mc.lhsSyms[u]'hu))) ∧
    (∀ (v : ℕ) (hv : v < mc.rhsSyms.length), M.mem (Nat.succ_pos _) (ζR v (mc.rhsSyms[v]'hv))) ∧
    ∀ id ∈ mc.identities,
      minor (ζL id.lhs id.data.lhsArity) id.data.map = ζR id.rhs id.data.rhsArity

/-- A minor condition is trivial if it is satisfied in every nonempty minion. -/
@[expose] def MinorCondition.IsTrivial {m : ℕ} (mc : MinorCondition m) : Prop :=
  ∀ (A B : Type) (M : Minion A B), NonemptyMinion M → mc.SatisfiedIn M

/-- If `mc` is satisfied by projections (coordinates `ℓ u`, `r v` with `π(ℓ u) = r v`),
then `mc` is trivial (Appendix E). -/
theorem MinorCondition.isTrivial_of_projections {m : ℕ} {mc : MinorCondition m}
    (hproj : ∃ (ℓ : ℕ → (a : Fin m) → Fin (a.1 + 1)) (r : ℕ → (b : Fin m) → Fin (b.1 + 1)),
      ∀ id ∈ mc.identities, id.data.map (ℓ id.lhs id.data.lhsArity) = r id.rhs id.data.rhsArity) :
    mc.IsTrivial := by
  obtain ⟨ℓ, r, hid⟩ := hproj
  intro A B M hM
  obtain ⟨h, hh⟩ := hM.exists_unary
  refine ⟨fun u a x => h (fun _ => x (ℓ u a)), fun v b y => h (fun _ => y (r v b)),
    fun u hu => ?_, fun v hv => ?_, fun id hmem => ?_⟩
  · exact M.minor_closed Nat.one_pos (Nat.succ_pos _) (fun _ => ℓ u (mc.lhsSyms[u]'hu)) hh
  · exact M.minor_closed Nat.one_pos (Nat.succ_pos _) (fun _ => r v (mc.rhsSyms[v]'hv)) hh
  · funext y
    simp only [minor, hid id hmem]

/-- The Promise Minor Condition problem `PMC_m(M)` (Appendix E). -/
@[expose] def PMC (m : ℕ) {A B : Type} (M : Minion A B) (hM : NonemptyMinion M) :
    PromiseProblem (MinorCondition m) where
  yes := {mc | mc.WellFormed ∧ mc.IsTrivial}
  no := {mc | mc.WellFormed ∧ ¬ mc.SatisfiedIn M}
  disjoint := Set.disjoint_left.2 fun _ hY hN => hN.2 (hY.2 A B M hM)

/-- Long-code / free-structure reduction: `PMC_m(Pol(𝒜, ℬ)) ≤_p PCSP(𝒜, ℬ)`
(Appendix E; Barto–Bulín–Krokhin–Opršal Section 3.3). -/
theorem pmc_polyTimeReducible_pcsp
    {A B : Type} [Finite A] [Finite B] [Nonempty A]
    {sig : List ℕ} (𝒜 : RelStruct A sig) (ℬ : RelStruct B sig) (hAB : HasHom 𝒜 ℬ)
    (m : ℕ) :
    PromiseProblem.PolyTimeReducible
      (MinorCondition.encoding m) (FinRelInstance.encoding sig)
      (PMC m (Pol 𝒜 ℬ) (pol_nonempty hAB)) (PCSP 𝒜 ℬ hAB) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  let blockOf : Fin m → ℕ := fun a => Fintype.card (Fin (a.1 + 1) → A)
  let Bsize : ℕ := (Finset.univ.sup blockOf) + 1
  have hblock_lt (a : Fin m) : blockOf a < Bsize :=
    Nat.lt_succ_of_le (Finset.le_sup (f := blockOf) (Finset.mem_univ a))
  let eP (a : Fin m) : Fin (blockOf a) ≃ (Fin (a.1 + 1) → A) :=
    (Fintype.equivFin (Fin (a.1 + 1) → A)).symm
  let powTuples (a : Fin m) (j : Fin sig.length) :
      List (Fin (sig.get j) → Fin (blockOf a)) :=
    (Finset.univ.filter fun t : Fin (sig.get j) → Fin (blockOf a) =>
      (fun r => eP a (t r)) ∈ (𝒜.pow (a.1 + 1)).rels j).toList
  let totalN (mc : MinorCondition m) : ℕ :=
    (mc.lhsSyms.length + mc.rhsSyms.length) * Bsize
  let idEdges (d : MinorMapData m) : List (ℕ × ℕ) :=
    (List.finRange (blockOf d.rhsArity)).map fun idx =>
      let x := eP d.rhsArity idx
      (((eP d.lhsArity).symm (fun i => x (d.map i))).1, idx.1)
  let eqEdges (mc : MinorCondition m) : List (ℕ × ℕ) :=
    mc.identities.flatMap fun id =>
      (idEdges id.data).map fun p =>
        (id.lhs * Bsize + p.1, (mc.lhsSyms.length + id.rhs) * Bsize + p.2)
  let comp (mc : MinorCondition m) : List ℕ :=
    contractTable (totalN mc) (eqEdges mc)
  let redTuples (mc : MinorCondition m) (j : Fin sig.length) : List (Fin (sig.get j) → ℕ) :=
    (mc.lhsSyms.zipIdx.flatMap fun p =>
      (powTuples p.1 j).map fun t => fun r =>
        (comp mc).getD (p.2 * Bsize + (t r).1) 0) ++
    (mc.rhsSyms.zipIdx.flatMap fun p =>
      (powTuples p.1 j).map fun t => fun r =>
        (comp mc).getD ((mc.lhsSyms.length + p.2) * Bsize + (t r).1) 0)
  let red (mc : MinorCondition m) : FinRelInstance sig :=
    ⟨totalN mc, redTuples mc⟩
  -- 1. Polynomial-time computability of `red`.
  let encL := encList (encFinEnum (Fin m))
  let encId := MinorIdentity.encoding m
  let encM := MinorCondition.encoding m
  have hL : ComputableInPolyTime (fun mc : MinorCondition m => mc.lhsSyms) encM encL :=
    (ComputableInPolyTime.fst encL _).comp
      (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun mc =>
        (MinorCondition.encoding_apply m mc).symm)
  have hR : ComputableInPolyTime (fun mc : MinorCondition m => mc.rhsSyms) encM encL :=
    (ComputableInPolyTime.fst encL _).comp
      ((ComputableInPolyTime.snd encL _).comp
        (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun mc =>
          (MinorCondition.encoding_apply m mc).symm))
  have hIds : ComputableInPolyTime (fun mc : MinorCondition m => mc.identities)
      encM (encList encId) :=
    (ComputableInPolyTime.snd encL _).comp
      ((ComputableInPolyTime.snd encL _).comp
        (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun mc =>
          (MinorCondition.encoding_apply m mc).symm))
  have htotalN : ComputableInPolyTime totalN encM encUnary := by
    dsimp only [totalN]
    fun_prop
  have hid_lhs : ComputableInPolyTime (fun id : MinorIdentity m => id.lhs) encId encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp
      (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun id =>
        (MinorIdentity.encoding_apply m id).symm)
  have hid_rhs : ComputableInPolyTime (fun id : MinorIdentity m => id.rhs) encId encUnary :=
    (ComputableInPolyTime.fst encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun id =>
          (MinorIdentity.encoding_apply m id).symm))
  have hid_data : ComputableInPolyTime (fun id : MinorIdentity m => id.data)
      encId (encFinite (MinorMapData m)) :=
    (ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun id =>
          (MinorIdentity.encoding_apply m id).symm))
  have heqEdges : ComputableInPolyTime eqEdges encM (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.flatMapWithInput hIds ?_
    have hdata_q : ComputableInPolyTime (fun q : MinorCondition m × MinorIdentity m => q.2.data)
        (encPair encM encId) (encFinite (MinorMapData m)) :=
      hid_data.comp (ComputableInPolyTime.snd _ _)
    refine hdata_q.finite_cases
      (branch := fun d q => (idEdges d).map fun p =>
        (q.2.lhs * Bsize + p.1, (q.1.lhsSyms.length + q.2.rhs) * Bsize + p.2))
      fun d => ?_
    refine ComputableInPolyTime.mapConst (idEdges d) fun p _ => ?_
    have hlhs_q : ComputableInPolyTime (fun q : MinorCondition m × MinorIdentity m => q.2.lhs)
        (encPair encM encId) encUnary :=
      hid_lhs.comp (ComputableInPolyTime.snd _ _)
    have hrhs_q : ComputableInPolyTime (fun q : MinorCondition m × MinorIdentity m => q.2.rhs)
        (encPair encM encId) encUnary :=
      hid_rhs.comp (ComputableInPolyTime.snd _ _)
    have hlenL_q : ComputableInPolyTime
        (fun q : MinorCondition m × MinorIdentity m => q.1.lhsSyms.length)
        (encPair encM encId) encUnary :=
      (ComputableInPolyTime.length_list _).comp (hL.comp (ComputableInPolyTime.fst _ _))
    fun_prop
  have hcomp : ComputableInPolyTime comp encM (encList encUnary) :=
    isPolyTime_contractTable.comp (htotalN.prod heqEdges)
  have hred_poly : ComputableInPolyTime red encM (FinRelInstance.encoding sig) := by
    refine isPolyTime_finRelInstance_mk red htotalN fun j => ?_
    let br1 : Fin m → MinorCondition m × (Fin m × ℕ) → List (List ℕ) :=
      fun a q => (powTuples a j).map fun t =>
        List.ofFn fun r => (comp q.1).getD (q.2.2 * Bsize + (t r).1) 0
    let br2 : Fin m → MinorCondition m × (Fin m × ℕ) → List (List ℕ) :=
      fun a q => (powTuples a j).map fun t =>
        List.ofFn fun r => (comp q.1).getD ((q.1.lhsSyms.length + q.2.2) * Bsize + (t r).1) 0
    have hrew : (fun mc => (redTuples mc j).map fun t => List.ofFn t) =
        (fun mc =>
          (mc.lhsSyms.zipIdx.flatMap fun p => br1 p.1 (mc, p)) ++
          (mc.rhsSyms.zipIdx.flatMap fun p => br2 p.1 (mc, p))) := by
      funext mc
      simp only [redTuples, br1, br2, List.map_append, List.map_flatMap, List.map_map]
      rfl
    rw [hrew]
    have hpart1 : ComputableInPolyTime
        (fun mc => mc.lhsSyms.zipIdx.flatMap fun p => br1 p.1 (mc, p))
        encM (encList (encList encUnary)) := by
      refine ComputableInPolyTime.flatMapWithInput
        ((ComputableInPolyTime.zipIdx _).comp hL) ?_
      have ha : ComputableInPolyTime (fun q : MinorCondition m × (Fin m × ℕ) => q.2.1)
          (encPair encM (encPair (encFinEnum (Fin m)) encUnary)) (encFinEnum (Fin m)) := by
        fun_prop
      have hbr1 : ∀ a : Fin m, ComputableInPolyTime (br1 a)
          (encPair encM (encPair (encFinEnum (Fin m)) encUnary))
          (encList (encList encUnary)) := by
        intro a
        dsimp only [br1]
        refine ComputableInPolyTime.mapConst (powTuples a j) fun t _ => ?_
        refine ComputableInPolyTime.ofFn fun r => ?_
        have hcomp_q : ComputableInPolyTime (fun q : MinorCondition m × (Fin m × ℕ) => comp q.1)
            (encPair encM (encPair (encFinEnum (Fin m)) encUnary)) (encList encUnary) :=
          hcomp.comp (ComputableInPolyTime.fst _ _)
        have hidx_q : ComputableInPolyTime
            (fun q : MinorCondition m × (Fin m × ℕ) => q.2.2 * Bsize + (t r).1)
            (encPair encM (encPair (encFinEnum (Fin m)) encUnary)) encUnary := by fun_prop
        exact ComputableInPolyTime.listGetDWithInput hcomp_q hidx_q 0
      exact ComputableInPolyTime.finite_cases ha hbr1
    have hpart2 : ComputableInPolyTime
        (fun mc => mc.rhsSyms.zipIdx.flatMap fun p => br2 p.1 (mc, p))
        encM (encList (encList encUnary)) := by
      refine ComputableInPolyTime.flatMapWithInput
        ((ComputableInPolyTime.zipIdx _).comp hR) ?_
      have ha : ComputableInPolyTime (fun q : MinorCondition m × (Fin m × ℕ) => q.2.1)
          (encPair encM (encPair (encFinEnum (Fin m)) encUnary)) (encFinEnum (Fin m)) := by
        fun_prop
      have hbr2 : ∀ a : Fin m, ComputableInPolyTime (br2 a)
          (encPair encM (encPair (encFinEnum (Fin m)) encUnary))
          (encList (encList encUnary)) := by
        intro a
        dsimp only [br2]
        refine ComputableInPolyTime.mapConst (powTuples a j) fun t _ => ?_
        refine ComputableInPolyTime.ofFn fun r => ?_
        have hcomp_q : ComputableInPolyTime (fun q : MinorCondition m × (Fin m × ℕ) => comp q.1)
            (encPair encM (encPair (encFinEnum (Fin m)) encUnary)) (encList encUnary) :=
          hcomp.comp (ComputableInPolyTime.fst _ _)
        have hlenL_q : ComputableInPolyTime
            (fun q : MinorCondition m × (Fin m × ℕ) => q.1.lhsSyms.length)
            (encPair encM (encPair (encFinEnum (Fin m)) encUnary)) encUnary :=
          (ComputableInPolyTime.length_list _).comp (hL.comp (ComputableInPolyTime.fst _ _))
        have hidx_q : ComputableInPolyTime
            (fun q : MinorCondition m × (Fin m × ℕ) =>
              (q.1.lhsSyms.length + q.2.2) * Bsize + (t r).1)
            (encPair encM (encPair (encFinEnum (Fin m)) encUnary)) encUnary := by fun_prop
        exact ComputableInPolyTime.listGetDWithInput hcomp_q hidx_q 0
      exact ComputableInPolyTime.finite_cases ha hbr2
    exact (ComputableInPolyTime.listAppend (encList encUnary)).comp (hpart1.prod hpart2)
  -- Helper: `red mc` is well-formed.
  have hwf_red (mc : MinorCondition m) : (red mc).WellFormed := by
    intro j t ht r
    simp only [red, redTuples, List.mem_append, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨p, hp, t₀, _, rfl⟩ | ⟨p, hp, t₀, _, rfl⟩
    · have hp2 : p.2 < mc.lhsSyms.length := by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.1 hp
        simp only [List.length_zipIdx] at hidx
        simp only [List.getElem_zipIdx, Nat.zero_add] at heq
        have : p.2 = idx := congrArg Prod.snd heq.symm; omega
      have hpos : p.2 * Bsize + (t₀ r).1 < totalN mc := by
        have h1 : (t₀ r).1 < Bsize := lt_trans (t₀ r).2 (hblock_lt p.1)
        have h2 : (p.2 + 1) * Bsize ≤ (mc.lhsSyms.length + mc.rhsSyms.length) * Bsize :=
          Nat.mul_le_mul_right Bsize (by omega)
        dsimp only [totalN]; nlinarith
      exact contractTable_getD_lt _ _ hpos
    · have hp2 : p.2 < mc.rhsSyms.length := by
        obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.1 hp
        simp only [List.length_zipIdx] at hidx
        simp only [List.getElem_zipIdx, Nat.zero_add] at heq
        have : p.2 = idx := congrArg Prod.snd heq.symm; omega
      have hpos : (mc.lhsSyms.length + p.2) * Bsize + (t₀ r).1 < totalN mc := by
        have h1 : (t₀ r).1 < Bsize := lt_trans (t₀ r).2 (hblock_lt p.1)
        have h2 : (mc.lhsSyms.length + p.2 + 1) * Bsize ≤
            (mc.lhsSyms.length + mc.rhsSyms.length) * Bsize :=
          Nat.mul_le_mul_right Bsize (by omega)
        dsimp only [totalN]; nlinarith
      exact contractTable_getD_lt _ _ hpos
  -- 2. Completeness & Soundness.
  refine ⟨red, hred_poly, ?_, ?_⟩
  · -- Completeness: trivial `mc` is satisfied in `Pol(𝒜, 𝒜)`.
    rintro mc ⟨hwf, htriv⟩
    refine ⟨hwf_red mc, ?_⟩
    obtain ⟨ζL, ζR, hζL, hζR, hid⟩ :=
      htriv A A (Pol 𝒜 𝒜) (pol_nonempty ⟨id, fun _ _ h => h⟩)
    inhabit A
    let G : ℕ → A := fun v =>
      let blk := v / Bsize
      let off := v % Bsize
      if hL : blk < mc.lhsSyms.length then
        let a := mc.lhsSyms[blk]'hL
        if hoff : off < blockOf a then ζL blk a (eP a ⟨off, hoff⟩) else default
      else if hR : blk - mc.lhsSyms.length < mc.rhsSyms.length then
        let b := mc.rhsSyms[blk - mc.lhsSyms.length]'hR
        if hoff : off < blockOf b then ζR (blk - mc.lhsSyms.length) b (eP b ⟨off, hoff⟩)
        else default
      else default
    have hG_lhs (u : ℕ) (hu : u < mc.lhsSyms.length) (idx : Fin (blockOf (mc.lhsSyms[u]'hu))) :
        G (u * Bsize + idx.1) = ζL u (mc.lhsSyms[u]'hu) (eP (mc.lhsSyms[u]'hu) idx) := by
      have hoff_lt : idx.1 < Bsize := lt_trans idx.2 (hblock_lt _)
      have hdiv : (u * Bsize + idx.1) / Bsize = u := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hoff_lt,
          Nat.zero_add]
      have hmod : (u * Bsize + idx.1) % Bsize = idx.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt]
      dsimp only [G]
      generalize hq : (u * Bsize + idx.1) / Bsize = q
      generalize hr : (u * Bsize + idx.1) % Bsize = off
      rw [hdiv] at hq; rw [hmod] at hr; subst hq; subst hr
      simp only [hu, idx.2, ↓reduceDIte, Fin.eta]
    have hG_rhs (v : ℕ) (hv : v < mc.rhsSyms.length) (idx : Fin (blockOf (mc.rhsSyms[v]'hv))) :
        G ((mc.lhsSyms.length + v) * Bsize + idx.1) =
          ζR v (mc.rhsSyms[v]'hv) (eP (mc.rhsSyms[v]'hv) idx) := by
      have hoff_lt : idx.1 < Bsize := lt_trans idx.2 (hblock_lt _)
      have hdiv : ((mc.lhsSyms.length + v) * Bsize + idx.1) / Bsize = mc.lhsSyms.length + v := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt hoff_lt,
          Nat.zero_add]
      have hmod : ((mc.lhsSyms.length + v) * Bsize + idx.1) % Bsize = idx.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hoff_lt]
      have hnotL : ¬ (mc.lhsSyms.length + v < mc.lhsSyms.length) := by omega
      have hsub : mc.lhsSyms.length + v - mc.lhsSyms.length = v := by omega
      dsimp only [G]
      generalize hq : ((mc.lhsSyms.length + v) * Bsize + idx.1) / Bsize = q
      generalize hr : ((mc.lhsSyms.length + v) * Bsize + idx.1) % Bsize = off
      rw [hdiv] at hq; rw [hmod] at hr; subst hq; subst hr
      simp only [hnotL, ↓reduceDIte]
      generalize hs : mc.lhsSyms.length + v - mc.lhsSyms.length = s
      rw [hsub] at hs; subst hs
      simp only [hv, idx.2, ↓reduceDIte, Fin.eta]
    have hG_edge : ∀ e ∈ eqEdges mc, e.1 < totalN mc → e.2 < totalN mc → G e.1 = G e.2 := by
      intro e he _ _
      simp only [eqEdges, idEdges, List.mem_flatMap, List.mem_map] at he
      obtain ⟨id, hmem_id, _, ⟨idx, _, rfl⟩, rfl⟩ := he
      obtain ⟨hu, hv, ha, hb⟩ := hwf id hmem_id
      have hidxL : ((eP id.data.lhsArity).symm
          (fun i => eP id.data.rhsArity idx (id.data.map i))).1 <
          blockOf (mc.lhsSyms[id.lhs]'hu) := by
        rw [ha]; exact ((eP id.data.lhsArity).symm _).2
      have hidxR : idx.1 < blockOf (mc.rhsSyms[id.rhs]'hv) := by
        rw [hb]; exact idx.2
      rw [hG_lhs id.lhs hu ⟨_, hidxL⟩, hG_rhs id.rhs hv ⟨_, hidxR⟩]
      have hminor := congrFun (hid id hmem_id) (eP id.data.rhsArity idx)
      simp only [minor] at hminor
      generalize ha_eq : mc.lhsSyms[id.lhs]'hu = a_lhs at ha hidxL ⊢
      generalize hb_eq : mc.rhsSyms[id.rhs]'hv = b_rhs at hb hidxR ⊢
      subst ha; subst hb
      simpa only [Fin.eta, Equiv.apply_symm_apply] using hminor
    refine ⟨G, fun j t ht => ?_⟩
    simp only [FinRelInstance.toRelStructNat_rels, Set.mem_ofPred_eq, red, redTuples,
      List.mem_append, List.mem_flatMap, List.mem_map] at ht
    rcases ht with ⟨⟨pa, pu⟩, hp, t₀, ht₀, rfl⟩ | ⟨⟨pb, pv⟩, hp, t₀, ht₀, rfl⟩
    · obtain ⟨u, hu_zip, hpu⟩ := List.mem_iff_getElem.1 hp
      have hu : u < mc.lhsSyms.length := by simpa using hu_zip
      have hp1 : pa = mc.lhsSyms[u]'hu := by
        have := congrArg Prod.fst hpu; simpa [List.getElem_zipIdx] using this.symm
      have hp2 : pu = u := by
        have := congrArg Prod.snd hpu; simpa [List.getElem_zipIdx] using this.symm
      subst hp1
      subst pu
      have hcomp_eq (r : Fin (sig.get j)) :
          G ((comp mc).getD (u * Bsize + (t₀ r).1) 0) =
            ζL u (mc.lhsSyms[u]'hu) (eP (mc.lhsSyms[u]'hu) (t₀ r)) := by
        have hpos : u * Bsize + (t₀ r).1 < totalN mc := by
          have h1 : (t₀ r).1 < Bsize := lt_trans (t₀ r).2 (hblock_lt _)
          have h2 : (u + 1) * Bsize ≤ (mc.lhsSyms.length + mc.rhsSyms.length) * Bsize :=
            Nat.mul_le_mul_right Bsize (by omega)
          dsimp only [totalN]; nlinarith
        rw [← (contractTable_reach (totalN mc) (eqEdges mc) hpos).eq_of_edge_eq hG_edge]
        exact hG_lhs u hu (t₀ r)
      have hfn : G ∘ (fun r => (comp mc).getD (u * Bsize + (t₀ r).1) 0) =
          ζL u (mc.lhsSyms[u]'hu) ∘ fun r => eP (mc.lhsSyms[u]'hu) (t₀ r) := by
        funext r; exact hcomp_eq r
      rw [hfn]
      refine hζL u hu j _ ?_
      simp only [powTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at ht₀
      exact ht₀
    · obtain ⟨v, hv_zip, hpv⟩ := List.mem_iff_getElem.1 hp
      have hv : v < mc.rhsSyms.length := by simpa using hv_zip
      have hp1 : pb = mc.rhsSyms[v]'hv := by
        have := congrArg Prod.fst hpv; simpa [List.getElem_zipIdx] using this.symm
      have hp2 : pv = v := by
        have := congrArg Prod.snd hpv; simpa [List.getElem_zipIdx] using this.symm
      subst hp1
      subst pv
      have hcomp_eq (r : Fin (sig.get j)) :
          G ((comp mc).getD ((mc.lhsSyms.length + v) * Bsize + (t₀ r).1) 0) =
            ζR v (mc.rhsSyms[v]'hv) (eP (mc.rhsSyms[v]'hv) (t₀ r)) := by
        have hpos : (mc.lhsSyms.length + v) * Bsize + (t₀ r).1 < totalN mc := by
          have h1 : (t₀ r).1 < Bsize := lt_trans (t₀ r).2 (hblock_lt _)
          have h2 : (mc.lhsSyms.length + v + 1) * Bsize ≤
              (mc.lhsSyms.length + mc.rhsSyms.length) * Bsize :=
            Nat.mul_le_mul_right Bsize (by omega)
          dsimp only [totalN]; nlinarith
        rw [← (contractTable_reach (totalN mc) (eqEdges mc) hpos).eq_of_edge_eq hG_edge]
        exact hG_rhs v hv (t₀ r)
      have hfn : G ∘ (fun r => (comp mc).getD ((mc.lhsSyms.length + v) * Bsize + (t₀ r).1) 0) =
          ζR v (mc.rhsSyms[v]'hv) ∘ fun r => eP (mc.rhsSyms[v]'hv) (t₀ r) := by
        funext r; exact hcomp_eq r
      rw [hfn]
      refine hζR v hv j _ ?_
      simp only [powTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at ht₀
      exact ht₀
  · -- Soundness: hom `red mc → ℬ` gives an interpretation in `Pol(𝒜, ℬ)`.
    rintro mc ⟨hwf, hno⟩
    refine ⟨hwf_red mc, fun ⟨h, hh⟩ => hno ?_⟩
    let ζL : ℕ → (a : Fin m) → (Fin (a.1 + 1) → A) → B := fun u a x =>
      h ((comp mc).getD (u * Bsize + ((eP a).symm x).1) 0)
    let ζR : ℕ → (b : Fin m) → (Fin (b.1 + 1) → A) → B := fun v b y =>
      h ((comp mc).getD ((mc.lhsSyms.length + v) * Bsize + ((eP b).symm y).1) 0)
    refine ⟨ζL, ζR, fun u hu => ?_, fun v hv => ?_, fun id hid => ?_⟩
    · intro j t ht
      let a := mc.lhsSyms[u]'hu
      let t₀ : Fin (sig.get j) → Fin (blockOf a) := fun r => (eP a).symm (t r)
      have ht₀ : t₀ ∈ powTuples a j := by
        simp only [powTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        convert ht using 1
        funext r; exact (eP a).apply_symm_apply (t r)
      have hmem : (fun r => (comp mc).getD (u * Bsize + (t₀ r).1) 0) ∈
          (red mc).toRelStructNat.rels j := by
        simp only [FinRelInstance.toRelStructNat_rels, Set.mem_ofPred_eq, red, redTuples,
          List.mem_append, List.mem_flatMap, List.mem_map]
        left
        refine ⟨(a, u), ?_, t₀, ht₀, rfl⟩
        rw [List.mem_iff_getElem]
        exact ⟨u, by simp [hu], by simp [a]⟩
      exact hh j _ hmem
    · intro j t ht
      let b := mc.rhsSyms[v]'hv
      let t₀ : Fin (sig.get j) → Fin (blockOf b) := fun r => (eP b).symm (t r)
      have ht₀ : t₀ ∈ powTuples b j := by
        simp only [powTuples, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        convert ht using 1
        funext r; exact (eP b).apply_symm_apply (t r)
      have hmem : (fun r => (comp mc).getD ((mc.lhsSyms.length + v) * Bsize + (t₀ r).1) 0) ∈
          (red mc).toRelStructNat.rels j := by
        simp only [FinRelInstance.toRelStructNat_rels, Set.mem_ofPred_eq, red, redTuples,
          List.mem_append, List.mem_flatMap, List.mem_map]
        right
        refine ⟨(b, v), ?_, t₀, ht₀, rfl⟩
        rw [List.mem_iff_getElem]
        exact ⟨v, by simp [hv], by simp [b]⟩
      exact hh j _ hmem
    · funext y
      obtain ⟨hu, hv, _, _⟩ := hwf id hid
      let idx : Fin (blockOf id.data.rhsArity) := (eP id.data.rhsArity).symm y
      have hedge : (id.lhs * Bsize + ((eP id.data.lhsArity).symm (fun i => y (id.data.map i))).1,
          (mc.lhsSyms.length + id.rhs) * Bsize + idx.1) ∈ eqEdges mc := by
        simp only [eqEdges, idEdges, List.mem_flatMap, List.mem_map]
        refine ⟨id, hid, _, ⟨idx, List.mem_finRange idx, rfl⟩, ?_⟩
        have hy : eP id.data.rhsArity idx = y := (eP id.data.rhsArity).apply_symm_apply y
        simp only [hy]
      have hpos1 : id.lhs * Bsize +
          ((eP id.data.lhsArity).symm (fun i => y (id.data.map i))).1 < totalN mc := by
        have h1 := lt_trans ((eP id.data.lhsArity).symm (fun i => y (id.data.map i))).2
          (hblock_lt id.data.lhsArity)
        have h2 : (id.lhs + 1) * Bsize ≤ (mc.lhsSyms.length + mc.rhsSyms.length) * Bsize :=
          Nat.mul_le_mul_right Bsize (by omega)
        dsimp only [totalN]; nlinarith
      have hpos2 : (mc.lhsSyms.length + id.rhs) * Bsize + idx.1 < totalN mc := by
        have h1 := lt_trans idx.2 (hblock_lt id.data.rhsArity)
        have h2 : (mc.lhsSyms.length + id.rhs + 1) * Bsize ≤
            (mc.lhsSyms.length + mc.rhsSyms.length) * Bsize :=
          Nat.mul_le_mul_right Bsize (by omega)
        dsimp only [totalN]; nlinarith
      simp only [minor, ζL, ζR]
      rw [contractTable_eq_of_edge (totalN mc) (eqEdges mc) hedge hpos1 hpos2]

/-! ### Rich 2-to-1 Label Cover and Proposition E.1 / Theorem 2.2 -/

/-- A Label Cover instance on `(Fin (2 * n), Fin n)` is **Rich 2-to-1** (Appendix E.1) if it is
well-formed, every edge constraint is a 2-to-1 map, and for every left vertex `u` the outgoing
constraints are uniformly distributed over all 2-to-1 maps `Fin (2 * n) → Fin n`. -/
@[expose] def IsRichTwoToOne (n : ℕ)
    (g : Cslib.PCP.Encoded.Graph (Fin (2 * n) → Fin n)) : Prop :=
  g.WellFormed ∧
  (∀ e ∈ g.edges, IsTwoToOne e.constraint) ∧
  ∀ (u : ℕ) (π : Fin (2 * n) → Fin n), IsTwoToOne π →
    (g.edges.countP fun e => decide (e.src = u ∧ e.constraint = π)) * (twoToOneMaps n).card =
      g.edges.countP fun e => decide (e.src = u)

/-- The Rich 2-to-1 Gap Label Cover promise problem `GapRich_n[δ, ε]` (Appendix E.1). -/
noncomputable def GapRich2To1 (n : ℕ) (δ ε : ℝ) :
    PromiseProblem (Cslib.PCP.Encoded.Graph (Fin (2 * n) → Fin n)) :=
  (Cslib.Complexity.GapLabelCover (Fin (2 * n)) (Fin n) δ ε).restrict {g | IsRichTwoToOne n g}

/-- **The Rich 2-to-1 Conjecture** (Braverman–Khot–Minzer 2021; Appendix E.1):
for every `0 < ε < 1` there exists `n ≥ 1` such that `GapRich_n[1, ε]` is NP-hard. -/
def Rich2To1Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ n : ℕ, 0 < n ∧
    PromiseProblem.NPHard
      (Cslib.PCP.Encoded.Graph.encoding (encPi (encFinEnum (Fin n))))
      (GapRich2To1 n 1 ε)

/-- The multiple choice hardness condition implies the random 2-to-1 condition (`τ = 1`). -/
theorem multipleChoice_imp_randomTwoToOne {A B : Type*} {M : Minion A B}
    (hMC : MultipleChoiceCondition M) : RandomTwoToOneCondition M := by
  obtain ⟨C, Sel, hcard, hhit⟩ := hMC
  refine ⟨C, 1, Sel, zero_lt_one, hcard, fun {n} hn f hf => ?_⟩
  have hne : (twoToOneMaps n).Nonempty := twoToOneMaps_nonempty n
  have hfilt : ((twoToOneMaps n).filter fun π =>
      ((Sel (by omega) f).image π ∩ Sel hn (minor f π)).Nonempty) = twoToOneMaps n := by
    refine Finset.filter_true_of_mem fun π _ => hhit (by omega) hn f π hf
  rw [hfilt, div_self (Nat.cast_ne_zero.2 hne.card_pos.ne')]

/-- **Proposition E.1**: if a nonempty minion `M` satisfies the random 2-to-1 condition, then
there exists `0 < ε < 1` such that `GapRich_n[1, ε]` poly-time reduces to `PMC_{2n}(M)` for
every `n ≥ 1`. -/
theorem gapRich2To1_polyTimeReducible_pmc {A B : Type} {M : Minion A B}
    (hM : NonemptyMinion M) (hR : RandomTwoToOneCondition M) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ (n : ℕ), 0 < n →
      PromiseProblem.PolyTimeReducible
        (Cslib.PCP.Encoded.Graph.encoding (encPi (encFinEnum (Fin n))))
        (MinorCondition.encoding (2 * n))
        (GapRich2To1 n 1 ε) (PMC (2 * n) M hM) := by
  classical
  obtain ⟨C, τ, Sel, hτ, hcard, hhit⟩ := hR
  have hτ_le_one : τ ≤ 1 := by
    obtain ⟨h1, hh1⟩ := hM.exists_unary
    let f2 : (Fin (2 * 1) → A) → B := minor h1 (fun _ => 0)
    have hf2 : M.mem (by omega) f2 := M.minor_closed Nat.one_pos (by omega) _ hh1
    have hle := hhit Nat.one_pos f2 hf2
    refine hle.trans (div_le_one_of_le₀ ?_ (Nat.cast_nonneg _))
    exact_mod_cast Finset.card_filter_le _ _
  let C' : ℕ := max C 1
  let ε : ℝ := τ / (2 * (C' : ℝ) ^ 2)
  have hC'_pos : (0 : ℝ) < C' := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right C 1)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_one : ε < 1 := by
    have h1 : (1 : ℝ) ≤ C' := by exact_mod_cast le_max_right C 1
    have h2 : (2 : ℝ) ≤ 2 * (C' : ℝ) ^ 2 := by nlinarith
    have h3 : τ / (2 * (C' : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  refine ⟨ε, hε_pos, hε_lt_one, fun n hn => ?_⟩
  let aL : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  let aR : Fin (2 * n) := ⟨n - 1, by omega⟩
  have haL : aL.1 + 1 = 2 * n := by simp [aL]; omega
  have haR : aR.1 + 1 = n := by simp [aR]; omega
  let eL : Fin (aL.1 + 1) ≃ Fin (2 * n) := finCongr haL
  let eR : Fin (aR.1 + 1) ≃ Fin n := finCongr haR
  let toMapData (π : Fin (2 * n) → Fin n) : MinorMapData (2 * n) :=
    ⟨aL, aR, fun i => eR.symm (π (eL i))⟩
  let red (g : Cslib.PCP.Encoded.Graph (Fin (2 * n) → Fin n)) : MinorCondition (2 * n) :=
    ⟨List.replicate g.vertices aL,
     List.replicate g.vertices aR,
     g.edges.map fun e => ⟨e.src, e.dst, toMapData e.constraint⟩⟩
  -- 1. Polynomial-time computability of `red`.
  let encC := encPi (Index := Fin (2 * n)) (encFinEnum (Fin n))
  let encG := Cslib.PCP.Encoded.Graph.encoding encC
  have hverts : ComputableInPolyTime (fun g : Graph (Fin (2 * n) → Fin n) => g.vertices)
      encG encUnary := Graph.isPolyTime_vertices ComputableInPolyTime.id'
  have hedges : ComputableInPolyTime (fun g : Graph (Fin (2 * n) → Fin n) => g.edges)
      encG (encList (Edge.encoding encC)) := Graph.isPolyTime_edges ComputableInPolyTime.id'
  have hL : ComputableInPolyTime (fun g => (red g).lhsSyms)
      encG (encList (encFinEnum (Fin (2 * n)))) :=
    ComputableInPolyTime.replicate hverts (ComputableInPolyTime.const aL)
  have hR_poly : ComputableInPolyTime (fun g => (red g).rhsSyms)
      encG (encList (encFinEnum (Fin (2 * n)))) :=
    ComputableInPolyTime.replicate hverts (ComputableInPolyTime.const aR)
  have hIds : ComputableInPolyTime (fun g => (red g).identities)
      encG (encList (MinorIdentity.encoding (2 * n))) := by
    have hmap_elem : ComputableInPolyTime
        (fun e : Edge (Fin (2 * n) → Fin n) =>
          (⟨e.src, e.dst, toMapData e.constraint⟩ : MinorIdentity (2 * n)))
        (Edge.encoding encC) (MinorIdentity.encoding (2 * n)) := by
      have hsrc := Edge.isPolyTime_src (C := Fin (2 * n) → Fin n) (enc := encC)
        ComputableInPolyTime.id'
      have hdst := Edge.isPolyTime_dst (C := Fin (2 * n) → Fin n) (enc := encC)
        ComputableInPolyTime.id'
      have hcon := Edge.isPolyTime_constraint (C := Fin (2 * n) → Fin n) (enc := encC)
        ComputableInPolyTime.id'
      have hdata : ComputableInPolyTime
          (fun e : Edge (Fin (2 * n) → Fin n) => toMapData e.constraint)
          (Edge.encoding encC) (encFinite (MinorMapData (2 * n))) :=
        (ComputableInPolyTime.of_finite toMapData).comp hcon
      exact (hsrc.prod (hdst.prod hdata)).of_enc_eq fun e =>
        MinorIdentity.encoding_apply (2 * n) ⟨e.src, e.dst, toMapData e.constraint⟩
    exact ComputableInPolyTime.mapWithInput hedges
      (hmap_elem.comp (ComputableInPolyTime.snd _ _))
  have hred_poly : ComputableInPolyTime red encG (MinorCondition.encoding (2 * n)) :=
    (hL.prod (hR_poly.prod hIds)).of_enc_eq fun g => MinorCondition.encoding_apply (2 * n) (red g)
  have hwf_red {g : Graph (Fin (2 * n) → Fin n)} (hg : g.WellFormed) : (red g).WellFormed := by
    intro id hid
    simp only [red, List.mem_map] at hid
    obtain ⟨e, he, rfl⟩ := hid
    have ⟨hsrc, hdst⟩ := hg e he
    refine ⟨by simpa [red] using hsrc, by simpa [red] using hdst, by simp [red, toMapData],
      by simp [red, toMapData]⟩
  -- 2. Completeness & Soundness.
  refine ⟨red, hred_poly, ?_, ?_⟩
  · -- Completeness.
    rintro g ⟨hval, hrich⟩
    change IsRichTwoToOne n g at hrich
    refine ⟨hwf_red hrich.1, ?_⟩
    have hunsat0 : (g.toGraph projectionEval).unsatVal = 0 := by
      have h1 : 1 ≤ 1 - (g.toGraph projectionEval).unsatVal :=
        (PromiseProblem.mem_yes_gapMax).1 hval
      have h2 := (g.toGraph projectionEval).unsatVal_nonneg
      linarith
    have hsat : (g.toGraph projectionEval).Satisfiable := by
      have : Nonempty (Fin (2 * n) × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, hn⟩)⟩
      exact (g.toGraph projectionEval).unsatVal_eq_zero_iff.1 hunsat0
    obtain ⟨ℓ, r, hℓr⟩ := (satisfiable_toGraph_projectionEval_iff g).1 hsat
    refine MinorCondition.isTrivial_of_projections ?_
    refine ⟨fun u a => if h : a = aL then cast (by rw [h]) (eL.symm (ℓ u)) else ⟨0, Nat.succ_pos _⟩,
      fun v b => if h : b = aR then cast (by rw [h]) (eR.symm (r v)) else ⟨0, Nat.succ_pos _⟩,
      fun id hid => ?_⟩
    simp only [red, List.mem_map] at hid
    obtain ⟨e, he, rfl⟩ := hid
    simp only [toMapData, ↓reduceDIte, cast_eq, Equiv.apply_symm_apply]
    exact congrArg eR.symm (hℓr e he)
  · -- Soundness.
    rintro g ⟨hno_gap, hrich⟩
    change IsRichTwoToOne n g at hrich
    refine ⟨hwf_red hrich.1, fun hsatM => ?_⟩
    have hval_le : 1 - (g.toGraph projectionEval).unsatVal ≤ ε :=
      (PromiseProblem.mem_no_gapMax_of_lt hε_lt_one).1 hno_gap
    have hedges_ne : g.edges ≠ [] := by
      intro hemp
      have : IsEmpty (Fin g.edges.length) := by rw [hemp]; exact Fin.isEmpty
      have h0 : (g.toGraph projectionEval).unsatVal = 0 :=
        (g.toGraph projectionEval).unsatVal_of_isEmpty
      linarith
    have hE_pos : (0 : ℝ) < g.edges.length := by
      exact_mod_cast List.length_pos_of_ne_nil hedges_ne
    obtain ⟨ζL, ζR, hζL, hζR, hid⟩ := hsatM
    let fL (u : ℕ) : (Fin (2 * n) → A) → B := fun x => ζL u aL (fun i => x (eL i))
    let gR (v : ℕ) : (Fin n → A) → B := fun y => ζR v aR (fun j => y (eR j))
    have hfL_mem (u : ℕ) (hu : u < g.vertices) : M.mem (by omega) (fL u) := by
      have hu' : u < (red g).lhsSyms.length := by simpa [red] using hu
      have hmem := hζL u hu'
      have ha : (red g).lhsSyms[u]'hu' = aL := by simp [red]
      have hcongr : ∀ {a b : Fin (2 * n)}, a = b →
          M.mem (Nat.succ_pos _) (ζL u a) → M.mem (Nat.succ_pos _) (ζL u b) := by
        rintro a _ rfl h; exact h
      exact M.minor_closed (Nat.succ_pos _) (by omega) (fun i => eL i) (hcongr ha hmem)
    have hgR_mem (v : ℕ) (hv : v < g.vertices) : M.mem hn (gR v) := by
      have hv' : v < (red g).rhsSyms.length := by simpa [red] using hv
      have hmem := hζR v hv'
      have ha : (red g).rhsSyms[v]'hv' = aR := by simp [red]
      have hcongr : ∀ {a b : Fin (2 * n)}, a = b →
          M.mem (Nat.succ_pos _) (ζR v a) → M.mem (Nat.succ_pos _) (ζR v b) := by
        rintro a _ rfl h; exact h
      exact M.minor_closed (Nat.succ_pos _) hn (fun j => eR j) (hcongr ha hmem)
    have hedge_minor (e : Edge (Fin (2 * n) → Fin n)) (he : e ∈ g.edges) :
        minor (fL e.src) e.constraint = gR e.dst := by
      have h1 := hid ⟨e.src, e.dst, toMapData e.constraint⟩
        (List.mem_map.2 ⟨e, he, rfl⟩)
      funext y
      have h2 := congrFun h1 (fun j => y (eR j))
      simpa only [minor, fL, gR, toMapData, Equiv.apply_symm_apply] using h2
    let SL (u : ℕ) : Finset (Fin (2 * n)) :=
      if (Sel (by omega) (fL u)).Nonempty then Sel (by omega) (fL u) else {⟨0, by omega⟩}
    let SR (v : ℕ) : Finset (Fin n) :=
      if (Sel hn (gR v)).Nonempty then Sel hn (gR v) else {⟨0, hn⟩}
    have hSL_ne (u : ℕ) : (SL u).Nonempty := by
      dsimp only [SL]; split_ifs with h <;> simp [h]
    have hSR_ne (v : ℕ) : (SR v).Nonempty := by
      dsimp only [SR]; split_ifs with h <;> simp [h]
    have hSL_card (u : ℕ) (hu : u < g.vertices) : (SL u).card ≤ C' := by
      dsimp only [SL]; split_ifs
      · exact (hcard (by omega) (fL u) (hfL_mem u hu)).trans (le_max_left C 1)
      · exact le_max_right C 1
    have hSR_card (v : ℕ) (hv : v < g.vertices) : (SR v).card ≤ C' := by
      dsimp only [SR]; split_ifs
      · exact (hcard hn (gR v) (hgR_mem v hv)).trans (le_max_left C 1)
      · exact le_max_right C 1
    let goodEdge (e : Edge (Fin (2 * n) → Fin n)) : Prop :=
      ((Sel (by omega) (fL e.src)).image e.constraint ∩ Sel hn (gR e.dst)).Nonempty
    let wL (u : Fin g.vertices) (a : Fin (2 * n)) : ℝ :=
      if a ∈ SL u.1 then ((SL u.1).card : ℝ)⁻¹ else 0
    let wR (v : Fin g.vertices) (b : Fin n) : ℝ :=
      if b ∈ SR v.1 then ((SR v.1).card : ℝ)⁻¹ else 0
    have hwL_nonneg (u : Fin g.vertices) (a : Fin (2 * n)) : 0 ≤ wL u a := by
      dsimp only [wL]; split_ifs <;> positivity
    have hwR_nonneg (v : Fin g.vertices) (b : Fin n) : 0 ≤ wR v b := by
      dsimp only [wR]; split_ifs <;> positivity
    have hsum_wL (u : Fin g.vertices) : ∑ a : Fin (2 * n), wL u a = 1 := by
      simp only [wL, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hSL_ne u.1).card_pos.ne')
    have hsum_wR (v : Fin g.vertices) : ∑ b : Fin n, wR v b = 1 := by
      simp only [wR, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hSR_ne v.1).card_pos.ne')
    let W (ℓ : Fin g.vertices → Fin (2 * n)) (r : Fin g.vertices → Fin n) : ℝ :=
      (∏ u : Fin g.vertices, wL u (ℓ u)) * (∏ v : Fin g.vertices, wR v (r v))
    have hW_nonneg (ℓ : Fin g.vertices → Fin (2 * n)) (r : Fin g.vertices → Fin n) :
        0 ≤ W ℓ r :=
      mul_nonneg (Finset.prod_nonneg fun u _ => hwL_nonneg u (ℓ u))
        (Finset.prod_nonneg fun v _ => hwR_nonneg v (r v))
    have hsum_W :
        ∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n, W ℓ r = 1 := by
      simp only [W, ← Finset.mul_sum, ← Fintype.prod_sum, hsum_wL, hsum_wR,
        Finset.prod_const_one, mul_one]
    have hmargin (i : Fin g.edges.length) :
        ∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n,
          W ℓ r * (if (g.edges.get i).constraint
              (ℓ ⟨(g.edges.get i).src, (hrich.1 _ (List.get_mem _ _)).1⟩) =
              r ⟨(g.edges.get i).dst, (hrich.1 _ (List.get_mem _ _)).2⟩
            then (1 : ℝ) else 0) =
        ∑ a : Fin (2 * n), ∑ b : Fin n,
          wL ⟨(g.edges.get i).src, (hrich.1 _ (List.get_mem _ _)).1⟩ a *
          wR ⟨(g.edges.get i).dst, (hrich.1 _ (List.get_mem _ _)).2⟩ b *
          (if (g.edges.get i).constraint a = b then (1 : ℝ) else 0) := by
      let u₀ : Fin g.vertices := ⟨(g.edges.get i).src, (hrich.1 _ (List.get_mem _ _)).1⟩
      let v₀ : Fin g.vertices := ⟨(g.edges.get i).dst, (hrich.1 _ (List.get_mem _ _)).2⟩
      let π := (g.edges.get i).constraint
      have hfactorL (F : Fin (2 * n) → ℝ) :
          ∑ ℓ : Fin g.vertices → Fin (2 * n), (∏ u : Fin g.vertices, wL u (ℓ u)) * F (ℓ u₀) =
            ∑ a : Fin (2 * n), wL u₀ a * F a := by
        have hsplit (ℓ : Fin g.vertices → Fin (2 * n)) :
            (∏ u : Fin g.vertices, wL u (ℓ u)) * F (ℓ u₀) =
              ∏ u : Fin g.vertices, if u = u₀ then wL u (ℓ u) * F (ℓ u) else wL u (ℓ u) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀)]
          simp only [↓reduceIte]
          rw [mul_right_comm]
          congr 1
          refine Finset.prod_congr rfl fun u hu => ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hu)]
        simp_rw [hsplit]
        rw [← Fintype.prod_sum (fun u x => if u = u₀ then wL u x * F x else wL u x)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀)]
        simp only [↓reduceIte]
        have hrest : ∏ u ∈ Finset.univ.erase u₀,
            ∑ x : Fin (2 * n), (if u = u₀ then wL u x * F x else wL u x) = 1 := by
          refine Finset.prod_eq_one fun u hu => ?_
          simp only [ite_eq_right (Finset.ne_of_mem_erase hu), hsum_wL]
        rw [hrest, mul_one]
      have hfactorR (G : Fin n → ℝ) :
          ∑ r : Fin g.vertices → Fin n, (∏ v : Fin g.vertices, wR v (r v)) * G (r v₀) =
            ∑ b : Fin n, wR v₀ b * G b := by
        have hsplit (r : Fin g.vertices → Fin n) :
            (∏ v : Fin g.vertices, wR v (r v)) * G (r v₀) =
              ∏ v : Fin g.vertices, if v = v₀ then wR v (r v) * G (r v) else wR v (r v) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)]
          simp only [↓reduceIte]
          rw [mul_right_comm]
          congr 1
          refine Finset.prod_congr rfl fun v hv => ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hv)]
        simp_rw [hsplit]
        rw [← Fintype.prod_sum (fun v x => if v = v₀ then wR v x * G x else wR v x)]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v₀)]
        simp only [↓reduceIte]
        have hrest : ∏ v ∈ Finset.univ.erase v₀,
            ∑ x : Fin n, (if v = v₀ then wR v x * G x else wR v x) = 1 := by
          refine Finset.prod_eq_one fun v hv => ?_
          simp only [ite_eq_right (Finset.ne_of_mem_erase hv), hsum_wR]
        rw [hrest, mul_one]
      have h1 : ∀ ℓ : Fin g.vertices → Fin (2 * n),
          ∑ r : Fin g.vertices → Fin n,
            W ℓ r * (if π (ℓ u₀) = r v₀ then (1 : ℝ) else 0) =
          (∏ u : Fin g.vertices, wL u (ℓ u)) *
            ∑ b : Fin n, wR v₀ b * (if π (ℓ u₀) = b then (1 : ℝ) else 0) := by
        intro ℓ
        simp only [W, mul_assoc, ← Finset.mul_sum]
        congr 1
        exact hfactorR (fun b => if π (ℓ u₀) = b then 1 else 0)
      change ∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n,
          W ℓ r * (if π (ℓ u₀) = r v₀ then (1 : ℝ) else 0) =
        ∑ a : Fin (2 * n), ∑ b : Fin n,
          wL u₀ a * wR v₀ b * (if π a = b then (1 : ℝ) else 0)
      simp_rw [h1]
      rw [hfactorL (fun a => ∑ b : Fin n, wR v₀ b * if π a = b then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hgood_lb (i : Fin g.edges.length) (hgi : goodEdge (g.edges.get i)) :
        ((C' : ℝ) ^ 2)⁻¹ ≤
          ∑ a : Fin (2 * n), ∑ b : Fin n,
            wL ⟨(g.edges.get i).src, (hrich.1 _ (List.get_mem _ _)).1⟩ a *
            wR ⟨(g.edges.get i).dst, (hrich.1 _ (List.get_mem _ _)).2⟩ b *
            (if (g.edges.get i).constraint a = b then (1 : ℝ) else 0) := by
      let e := g.edges.get i
      have he : e ∈ g.edges := List.get_mem _ _
      obtain ⟨b₀, hb₀⟩ := hgi
      simp only [Finset.mem_inter, Finset.mem_image] at hb₀
      obtain ⟨⟨a₀, ha₀, hab⟩, hb₀'⟩ := hb₀
      have hSL_eq : SL e.src = Sel (by omega) (fL e.src) := by
        dsimp only [SL]; exact ite_eq_left ⟨a₀, ha₀⟩
      have hSR_eq : SR e.dst = Sel hn (gR e.dst) := by
        dsimp only [SR]; exact ite_eq_left ⟨b₀, hb₀'⟩
      have ha₀' : a₀ ∈ SL e.src := hSL_eq ▸ ha₀
      have hb₀'' : b₀ ∈ SR e.dst := hSR_eq ▸ hb₀'
      have hterm : wL ⟨e.src, (hrich.1 e he).1⟩ a₀ * wR ⟨e.dst, (hrich.1 e he).2⟩ b₀ *
            (if e.constraint a₀ = b₀ then (1 : ℝ) else 0) ≤
          ∑ a : Fin (2 * n), ∑ b : Fin n,
            wL ⟨e.src, (hrich.1 e he).1⟩ a * wR ⟨e.dst, (hrich.1 e he).2⟩ b *
            (if e.constraint a = b then (1 : ℝ) else 0) := by
        refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b : Fin n,
          wL ⟨e.src, (hrich.1 e he).1⟩ a * wR ⟨e.dst, (hrich.1 e he).2⟩ b *
            (if e.constraint a = b then (1 : ℝ) else 0))
          (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg
            (mul_nonneg (hwL_nonneg _ a) (hwR_nonneg _ b)) (by split_ifs <;> norm_num))
          (Finset.mem_univ a₀))
        exact Finset.single_le_sum (f := fun b =>
          wL ⟨e.src, (hrich.1 e he).1⟩ a₀ * wR ⟨e.dst, (hrich.1 e he).2⟩ b *
            (if e.constraint a₀ = b then (1 : ℝ) else 0))
          (fun b _ => mul_nonneg
            (mul_nonneg (hwL_nonneg _ a₀) (hwR_nonneg _ b)) (by split_ifs <;> norm_num))
          (Finset.mem_univ b₀)
      refine le_trans ?_ hterm
      have hval_term : wL ⟨e.src, (hrich.1 e he).1⟩ a₀ * wR ⟨e.dst, (hrich.1 e he).2⟩ b₀ *
          (if e.constraint a₀ = b₀ then (1 : ℝ) else 0) =
          (((SL e.src).card : ℝ) * ((SR e.dst).card : ℝ))⁻¹ := by
        dsimp only [wL, wR]
        rw [ite_eq_left ha₀', ite_eq_left hb₀'', ite_eq_left hab, mul_one, mul_inv]
      rw [hval_term]
      have hc1 : (0 : ℝ) < (SL e.src).card := by exact_mod_cast (hSL_ne e.src).card_pos
      have hc2 : (0 : ℝ) < (SR e.dst).card := by exact_mod_cast (hSR_ne e.dst).card_pos
      have hle1 : ((SL e.src).card : ℝ) ≤ C' := by exact_mod_cast hSL_card e.src (hrich.1 e he).1
      have hle2 : ((SR e.dst).card : ℝ) ≤ C' := by exact_mod_cast hSR_card e.dst (hrich.1 e he).2
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      nlinarith
    have hcountP_sum (l : List (Edge (Fin (2 * n) → Fin n)))
        (p : Edge (Fin (2 * n) → Fin n) → Bool) :
        l.countP p = ∑ i : Fin l.length, if p (l.get i) = true then 1 else 0 := by
      induction l with
      | nil => simp
      | cons a es ih =>
        have hlen : (a :: es).length = es.length + 1 := rfl
        rw [List.countP_cons]
        have hsum : (∑ i : Fin (a :: es).length, if p ((a :: es).get i) = true then 1 else 0) =
            (if p a = true then 1 else 0) +
              ∑ i : Fin es.length, if p (es.get i) = true then 1 else 0 := by
          exact Fin.sum_univ_succ (fun i : Fin (es.length + 1) =>
            if p ((a :: es).get i) = true then 1 else 0)
        rw [hsum, ← ih]
        cases p a <;> simp [Nat.add_comm]
    have hgood_count : τ * (g.edges.length : ℝ) ≤
        ((Finset.univ.filter fun i : Fin g.edges.length => goodEdge (g.edges.get i)).card : ℝ) := by
      let goodPi (u : Fin g.vertices) : Finset (Fin (2 * n) → Fin n) :=
        (twoToOneMaps n).filter fun π =>
          ((Sel (by omega) (fL u.1)).image π ∩ Sel hn (minor (fL u.1) π)).Nonempty
      let deg (u : Fin g.vertices) : ℕ := g.edges.countP fun e => decide (e.src = u.1)
      have hT_pos : (0 : ℝ) < (twoToOneMaps n).card :=
        Nat.cast_pos.2 (twoToOneMaps_nonempty n).card_pos
      have hdeg_sum : g.edges.length = ∑ u : Fin g.vertices, deg u := by
        simp only [deg]
        simp_rw [hcountP_sum]
        rw [Finset.sum_comm]
        have heach (i : Fin g.edges.length) :
            ∑ u : Fin g.vertices,
              (if decide ((g.edges.get i).src = u.1) = true then 1 else 0) = 1 := by
          let u₀ : Fin g.vertices := ⟨(g.edges.get i).src, (hrich.1 _ (List.get_mem _ _)).1⟩
          rw [Finset.sum_eq_single u₀]
          · simp [u₀]
          · intro u _ hne
            have hne' : (g.edges.get i).src ≠ u.1 := fun h => hne (Fin.ext h.symm)
            rw [ite_eq_right (fun h => hne' (of_decide_eq_true h))]
          · intro h; exact absurd (Finset.mem_univ u₀) h
        simp_rw [heach]
        simp
      have hgood_nat :
          (Finset.univ.filter fun i : Fin g.edges.length => goodEdge (g.edges.get i)).card *
            (twoToOneMaps n).card =
          ∑ u : Fin g.vertices, (goodPi u).card * deg u := by
        have h1 : (Finset.univ.filter fun i : Fin g.edges.length =>
              goodEdge (g.edges.get i)).card =
            ∑ u : Fin g.vertices, ∑ π ∈ goodPi u,
              g.edges.countP fun e => decide (e.src = u.1 ∧ e.constraint = π) := by
          simp_rw [hcountP_sum]
          have hswap2 : (∑ u : Fin g.vertices, ∑ π ∈ goodPi u,
              ∑ i : Fin g.edges.length,
                if decide ((g.edges.get i).src = u.1 ∧ (g.edges.get i).constraint = π) = true
                then 1 else 0) =
              ∑ i : Fin g.edges.length, ∑ u : Fin g.vertices, ∑ π ∈ goodPi u,
                if decide ((g.edges.get i).src = u.1 ∧ (g.edges.get i).constraint = π) = true
                then 1 else 0 := by
            trans (∑ u : Fin g.vertices, ∑ i : Fin g.edges.length, ∑ π ∈ goodPi u,
                if decide ((g.edges.get i).src = u.1 ∧ (g.edges.get i).constraint = π) = true
                then 1 else 0)
            · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
            · exact Finset.sum_comm
          rw [hswap2, Finset.card_eq_sum_ones, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          let e := g.edges.get i
          have he : e ∈ g.edges := List.get_mem _ _
          let u₀ : Fin g.vertices := ⟨e.src, (hrich.1 e he).1⟩
          rw [Finset.sum_eq_single u₀]
          · by_cases hg : goodEdge e
            · have hpi_mem : e.constraint ∈ goodPi u₀ := by
                simp only [goodPi, Finset.mem_filter, mem_twoToOneMaps_iff]
                refine ⟨hrich.2.1 e he, ?_⟩
                simpa only [u₀, hedge_minor e he] using hg
              rw [ite_eq_left hg, Finset.sum_eq_single e.constraint]
              · simp [u₀, e]
              · intro π _ hne
                rw [ite_eq_right (fun h => hne (of_decide_eq_true h).2.symm)]
              · intro h; exact absurd hpi_mem h
            · rw [ite_eq_right hg]
              refine (Finset.sum_eq_zero fun π hπ => ?_).symm
              by_cases hpeq : e.constraint = π
              · exfalso; apply hg
                have hπ' := (Finset.mem_filter.1 hπ).2
                rw [← hpeq, hedge_minor e he] at hπ'
                exact hπ'
              · rw [ite_eq_right (fun h => hpeq (of_decide_eq_true h).2)]
          · intro u _ hne
            refine Finset.sum_eq_zero fun π _ => ?_
            have hne' : e.src ≠ u.1 := fun h => hne (Fin.ext h.symm)
            rw [ite_eq_right (fun h => hne' (of_decide_eq_true h).1)]
          · intro h; exact absurd (Finset.mem_univ u₀) h
        rw [h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        have hconst : ∀ π ∈ goodPi u,
            (g.edges.countP fun e => decide (e.src = u.1 ∧ e.constraint = π)) *
              (twoToOneMaps n).card = deg u := fun π hπ =>
          hrich.2.2 u.1 π (mem_twoToOneMaps_iff.1 (Finset.mem_filter.1 hπ).1)
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hgood_real :
          ((Finset.univ.filter fun i : Fin g.edges.length => goodEdge (g.edges.get i)).card : ℝ) *
            ((twoToOneMaps n).card : ℝ) ≥
          τ * ((twoToOneMaps n).card : ℝ) * (g.edges.length : ℝ) := by
        have hcast : ((Finset.univ.filter fun i : Fin g.edges.length =>
              goodEdge (g.edges.get i)).card : ℝ) * ((twoToOneMaps n).card : ℝ) =
            ∑ u : Fin g.vertices, ((goodPi u).card : ℝ) * (deg u : ℝ) := by
          exact_mod_cast hgood_nat
        rw [hcast, hdeg_sum]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u _ => ?_
        have htau := hhit hn (fL u.1) (hfL_mem u.1 u.2)
        have htau' : τ * ((twoToOneMaps n).card : ℝ) ≤ ((goodPi u).card : ℝ) :=
          (le_div_iff₀ hT_pos).1 htau
        exact mul_le_mul_of_nonneg_right htau' (Nat.cast_nonneg _)
      nlinarith
    let satCount (ℓ : Fin g.vertices → Fin (2 * n)) (r : Fin g.vertices → Fin n) : ℝ :=
      ∑ i : Fin g.edges.length,
        if (g.edges.get i).constraint
            (ℓ ⟨(g.edges.get i).src, (hrich.1 _ (List.get_mem _ _)).1⟩) =
            r ⟨(g.edges.get i).dst, (hrich.1 _ (List.get_mem _ _)).2⟩
        then (1 : ℝ) else 0
    have hexp_ge : τ / (C' : ℝ) ^ 2 * (g.edges.length : ℝ) ≤
        ∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n,
          W ℓ r * satCount ℓ r := by
      have hswap :
          (∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n,
            W ℓ r * satCount ℓ r) =
          ∑ i : Fin g.edges.length,
            ∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n,
              W ℓ r * (if (g.edges.get i).constraint
                  (ℓ ⟨(g.edges.get i).src, (hrich.1 _ (List.get_mem _ _)).1⟩) =
                  r ⟨(g.edges.get i).dst, (hrich.1 _ (List.get_mem _ _)).2⟩
                then (1 : ℝ) else 0) := by
        simp_rw [satCount, Finset.mul_sum]
        trans (∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ i : Fin g.edges.length,
            ∑ r : Fin g.vertices → Fin n,
              W ℓ r * (if (g.edges.get i).constraint
                  (ℓ ⟨(g.edges.get i).src, (hrich.1 _ (List.get_mem _ _)).1⟩) =
                  r ⟨(g.edges.get i).dst, (hrich.1 _ (List.get_mem _ _)).2⟩
                then (1 : ℝ) else 0))
        · refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hswap]
      have hge1 : ∑ i ∈ Finset.univ.filter (fun i : Fin g.edges.length => goodEdge (g.edges.get i)),
            ((C' : ℝ) ^ 2)⁻¹ ≤
          ∑ i : Fin g.edges.length,
            ∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n,
              W ℓ r * (if (g.edges.get i).constraint
                  (ℓ ⟨(g.edges.get i).src, (hrich.1 _ (List.get_mem _ _)).1⟩) =
                  r ⟨(g.edges.get i).dst, (hrich.1 _ (List.get_mem _ _)).2⟩
                then (1 : ℝ) else 0) := by
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset
            (fun i : Fin g.edges.length => goodEdge (g.edges.get i)) Finset.univ)
          fun i _ _ => Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun r _ =>
            mul_nonneg (hW_nonneg ℓ r) (by split_ifs <;> norm_num))
        refine Finset.sum_le_sum fun i hi => ?_
        rw [hmargin i]
        exact hgood_lb i (Finset.mem_filter.1 hi).2
      rw [Finset.sum_const, nsmul_eq_mul] at hge1
      calc τ / (C' : ℝ) ^ 2 * (g.edges.length : ℝ)
          = (τ * (g.edges.length : ℝ)) * ((C' : ℝ) ^ 2)⁻¹ := by ring
        _ ≤ ((Finset.univ.filter fun i : Fin g.edges.length =>
              goodEdge (g.edges.get i)).card : ℝ) * ((C' : ℝ) ^ 2)⁻¹ := by
            gcongr
        _ ≤ _ := hge1
    have hall_le (ℓ : Fin g.vertices → Fin (2 * n)) (r : Fin g.vertices → Fin n) :
        satCount ℓ r ≤ ε * (g.edges.length : ℝ) := by
      let σ : ℕ → Fin (2 * n) × Fin n := fun v =>
        if hv : v < g.vertices then (ℓ ⟨v, hv⟩, r ⟨v, hv⟩) else (⟨0, by omega⟩, ⟨0, hn⟩)
      have hunsat : (g.toGraph projectionEval).unsatVal ≤
          (g.toGraph projectionEval).unsatFrac σ := ConstraintGraph.unsatVal_le _ σ
      have h1 : 1 - (g.toGraph projectionEval).unsatFrac σ ≤ ε := by linarith
      have hcard_mul := ConstraintGraph.card_mul_unsatFrac (g.toGraph projectionEval) σ
      have hsat_add : satCount ℓ r + (((g.toGraph projectionEval).unsatEdges σ).card : ℝ) =
          (g.edges.length : ℝ) := by
        have hsat_eq : satCount ℓ r =
            ((Finset.univ.filter fun i : Fin g.edges.length =>
              (g.toGraph projectionEval).Satisfies σ i).card : ℝ) := by
          simp only [satCount, Finset.sum_boole]
          congr 2
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            satisfies_toGraph_projectionEval_iff, σ,
            (hrich.1 _ (List.get_mem _ _)).1, (hrich.1 _ (List.get_mem _ _)).2, ↓reduceDIte]
        rw [hsat_eq]
        have hcompl : (Finset.univ.filter fun i : Fin g.edges.length =>
              (g.toGraph projectionEval).Satisfies σ i).card +
            ((g.toGraph projectionEval).unsatEdges σ).card = g.edges.length := by
          have := Finset.card_filter_add_card_filter_not
            (s := Finset.univ)
            (fun i : Fin g.edges.length => (g.toGraph projectionEval).Satisfies σ i)
          simpa only [ConstraintGraph.unsatEdges, Finset.card_univ, Fintype.card_fin] using this
        exact_mod_cast hcompl
      have hE_eq : (Fintype.card (Fin g.edges.length) : ℝ) = (g.edges.length : ℝ) := by simp
      rw [hE_eq] at hcard_mul
      nlinarith
    have hexp_le : ∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n,
          W ℓ r * satCount ℓ r ≤ ε * (g.edges.length : ℝ) := by
      calc ∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n,
              W ℓ r * satCount ℓ r
          ≤ ∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n,
              W ℓ r * (ε * (g.edges.length : ℝ)) := by
            refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (hall_le ℓ r) (hW_nonneg ℓ r)
        _ = (∑ ℓ : Fin g.vertices → Fin (2 * n), ∑ r : Fin g.vertices → Fin n, W ℓ r) *
              (ε * (g.edges.length : ℝ)) := by
            simp_rw [← Finset.sum_mul]
        _ = ε * (g.edges.length : ℝ) := by rw [hsum_W, one_mul]
    have hcontra : τ / (C' : ℝ) ^ 2 * (g.edges.length : ℝ) ≤
        τ / (2 * (C' : ℝ) ^ 2) * (g.edges.length : ℝ) := by
      dsimp only [ε] at hexp_le
      linarith
    have hdouble : τ / (C' : ℝ) ^ 2 * (g.edges.length : ℝ) =
        2 * (τ / (2 * (C' : ℝ) ^ 2) * (g.edges.length : ℝ)) := by ring
    have hpos : 0 < τ / (2 * (C' : ℝ) ^ 2) * (g.edges.length : ℝ) := by positivity
    linarith

/-- **Theorem 2.2** (Section 2.1): Assuming the Rich 2-to-1 Conjecture, if `Pol(𝒜, ℬ)` satisfies
the random 2-to-1 hardness condition then `PCSP(𝒜, ℬ)` is NP-hard. -/
theorem pcsp_npHard_of_randomTwoToOneCondition
    {A B : Type} [Finite A] [Finite B] [Nonempty A]
    {sig : List ℕ} (𝒜 : RelStruct A sig) (ℬ : RelStruct B sig) (hAB : HasHom 𝒜 ℬ)
    (hRich : Rich2To1Conjecture) (hR : RandomTwoToOneCondition (Pol 𝒜 ℬ)) :
    PromiseProblem.NPHard (FinRelInstance.encoding sig) (PCSP 𝒜 ℬ hAB) := by
  obtain ⟨ε, hε0, hε1, hred1⟩ := gapRich2To1_polyTimeReducible_pmc (pol_nonempty hAB) hR
  obtain ⟨n, hn, hNP⟩ := hRich ε hε0 hε1
  exact (hNP.trans (hred1 n hn)).trans (pmc_polyTimeReducible_pcsp 𝒜 ℬ hAB (2 * n))

end Papers.arxiv_2604_22742
