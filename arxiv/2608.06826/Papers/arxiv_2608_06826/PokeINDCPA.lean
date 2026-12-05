module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeonhak Kim, Suhri Kim, "POKEx:
   Performance analysis of POKE-key exchange and SIDH-variants", arXiv:2608.06826,
   https://arxiv.org/abs/2608.06826, DOI: https://doi.org/10.1109/ACCESS.2026.3660893. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import Papers.arxiv_2608_06826.PokePKE
public import Papers.arxiv_2608_06826.TightFO
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Problem 1 (C-POKE) and Theorem 1 (IND-CPA Security of POKÉ in the ROM)

Formalizes Problem 1 (C-POKE, `main.tex:480-514`) and Theorem 1 (`main.tex:516-524`, following
[Basso–Maino 2025, Theorem 8]) of *POKEx: Performance analysis of POKE-key exchange and
SIDH-variants* (`arXiv:2608.06826`): modeling `KDF` as a random oracle, any two-stage IND-CPA
adversary `A` against POKÉ PKE issuing at most `q₁` queries in stage 1 and `q₂` queries in stage 2
reduces explicitly to a C-POKE solver `pokeIndCpaToCPoke A (q₁ + q₂)` with

`Adv_{hb}^{IND-CPA}(POKÉ, A) ≤ (q₁ + q₂) · Adv^{C-POKE}(pokeIndCpaToCPoke A (q₁ + q₂))`.

## Main definitions

* `Papers.arxiv_2608_06826.cpokeExperiment`, `Papers.arxiv_2608_06826.cpokeAdvantage`:
  Problem 1 (C-POKE, `main.tex:480-514`) search experiment and advantage.
* `Papers.arxiv_2608_06826.KdfSpec`, `Papers.arxiv_2608_06826.PokeRomCpaAdversary`,
  `Papers.arxiv_2608_06826.PokeRomCpaAdversary.QueryBounds`: two-stage ROM IND-CPA adversary
  with oracle access to `KDF : PokeSharedSecret F → BitString n`.
* `Papers.arxiv_2608_06826.pokeIndCpaRomGame`,
  `Papers.arxiv_2608_06826.pokeIndCpaRomAdvantage`: two-world and hidden-bit ROM IND-CPA
  experiments for POKÉ PKE.
* `Papers.arxiv_2608_06826.pokeIndCpaToCPoke`: explicit C-POKE reduction from a ROM IND-CPA
  adversary.

## Main results

* `Papers.arxiv_2608_06826.theorem_1_poke_indCpa_rom_le_cpoke`: concrete ROM IND-CPA security
  bound for POKÉ PKE from C-POKE (`main.tex:516-524`, Theorem 1).
* `Papers.arxiv_2608_06826.theorem_1_poke_indCpa_of_cpoke_bound`: corollary showing that an
  upper bound `ε` on C-POKE advantage implies `(q₁ + q₂) * ε` IND-CPA security in the ROM.
-/

public section

namespace Papers.arxiv_2608_06826

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Problem 1: The Computational POKE (C-POKE) Problem (`main.tex:480-514`) -/

/-- **Problem 1 (`C-POKE`) experiment** (`main.tex:480-514`): given public domain parameters `S`
(`E₀` and torsion bases `(P₀, Q₀), (R₀, S₀), (X₀, Y₀)`), sample Alice's public key `pk` via
`pokeKeyGen` and Bob's ephemeral coins `r = (δ, ω₂, D₅)` uniformly from `PokeCoins a b c`,
compute `(hdr, secret) = pokeEncapCore S pk r`, and give `(pk, hdr)` to solver `B`. The solver
wins iff it outputs `some secret = some (E_AB, X_AB, Y_AB)`. -/
noncomputable def cpokeExperiment {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (B : PokePublicKey F → PokeCiphertextHeader F → ProbComp (Option (PokeSharedSecret F))) :
    Experiment := do
  let (pk, _) ← pokeKeyGen S sampleIsog
  let r ← ProbComp.uniform (PokeCoins a b c)
  let res := pokeEncapCore S pk r
  let guess ← B pk res.1
  return decide (guess = some res.2)

/-- The success probability `Adv^{C-POKE}(B)` of solver `B` on Problem 1 (C-POKE). -/
noncomputable def cpokeAdvantage {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (B : PokePublicKey F → PokeCiphertextHeader F → ProbComp (Option (PokeSharedSecret F))) : ℝ :=
  Pr[cpokeExperiment S sampleIsog B]

/-- `cpokeAdvantage` is non-negative. -/
theorem cpokeAdvantage_nonneg {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (B : PokePublicKey F → PokeCiphertextHeader F → ProbComp (Option (PokeSharedSecret F))) :
    0 ≤ cpokeAdvantage S sampleIsog B :=
  ENNReal.toReal_nonneg

/-! ### ROM IND-CPA Model for POKÉ PKE (`main.tex:516-520`) -/

/-- Random-oracle signature for `KDF : PokeSharedSecret F → BitString n`. -/
abbrev KdfSpec (F : Type) [Field F] (n : ℕ) : PokeSharedSecret F → Type :=
  fun _ => BitString n

/-- Lazy-cached random oracle for `KDF : PokeSharedSecret F → BitString n`. -/
noncomputable def kdfHandler {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (q : PokeSharedSecret F) :
    StateT (List (PokeSharedSecret F × BitString n)) ProbComp (BitString n) :=
  memoize (fun _ => ProbComp.uniform (BitString n)) q

/-- A randomized two-stage IND-CPA adversary against POKÉ PKE in the random oracle model for
`KDF : PokeSharedSecret F → BitString n`. -/
structure PokeRomCpaAdversary (F : Type) [Field F] (n : ℕ) where
  /-- Adversary coin space. -/
  Coins : Type
  /-- Adversary coin distribution. -/
  coins : ProbComp Coins
  /-- Internal state passed from stage 1 to stage 2. -/
  State : Type
  /-- Stage 1: given `pk` and oracle access to `KDF`, outputs a challenge pair `(m₀, m₁)` and
  state. -/
  choose : Coins → PokePublicKey F →
    OracleComp (KdfSpec F n) (MessagePair (BitString n) × State)
  /-- Stage 2: given stage-1 state, challenge ciphertext, and oracle access to `KDF`, outputs a
  guess bit. -/
  distinguish : Coins → State → PokeCiphertext F n → OracleComp (KdfSpec F n) Bool

/-- Query bounds `(q₁, q₂)` on stage 1 and stage 2 `KDF` queries of `A`. -/
@[expose] def PokeRomCpaAdversary.QueryBounds {F : Type} [Field F] {n : ℕ}
    (A : PokeRomCpaAdversary F n) (q₁ q₂ : ℕ) : Prop :=
  (∀ ω pk, OracleComp.IsQueryBounded (A.choose ω pk) q₁) ∧
  (∀ ω st ct, OracleComp.IsQueryBounded (A.distinguish ω st ct) q₂)

/-- Real ROM IND-CPA experiment for POKÉ PKE with challenge bit `b : Bool` (`main.tex:516-520`). -/
noncomputable def pokeIndCpaRomGame {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (A : PokeRomCpaAdversary F n) (bit : Bool) : ProbComp Bool := do
  let ω ← A.coins
  let (pk, _) ← pokeKeyGen S sampleIsog
  let ((mp, st), cache₁) ← (OracleComp.interpret kdfHandler (A.choose ω pk)).run []
  let r ← ProbComp.uniform (PokeCoins a b c)
  let res := pokeEncapCore S pk r
  let (mask, cache₂) ← kdfHandler res.2 cache₁
  let ct : PokeCiphertext F n := ⟨res.1, mp.select bit + mask⟩
  let (guess, _) ← (OracleComp.interpret kdfHandler (A.distinguish ω st ct)).run cache₂
  return guess

/-- Hidden-bit ROM IND-CPA advantage `|Pr[b' = b] - 1/2|` of `A` against POKÉ PKE. -/
noncomputable def pokeIndCpaRomAdvantage {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (A : PokeRomCpaAdversary F n) : ℝ :=
  hiddenBitAdvantage (pokeIndCpaRomGame S sampleIsog A)

/-- Explicit C-POKE reduction `pokeIndCpaToCPoke A qKDF`: simulates `A` with a lazily sampled
`KDF` oracle and uniform challenge payload, then guesses a uniformly random query from the `KDF`
cache. -/
noncomputable def pokeIndCpaToCPoke {F : Type} [Field F] [DecidableEq F] {n : ℕ}
    (A : PokeRomCpaAdversary F n) (qKDF : ℕ)
    (pk : PokePublicKey F) (hdr : PokeCiphertextHeader F) :
    ProbComp (Option (PokeSharedSecret F)) := do
  let ω ← A.coins
  let ((_, st), cache₁) ← (OracleComp.interpret kdfHandler (A.choose ω pk)).run []
  let payload ← ProbComp.uniform (BitString n)
  let (_, cache₂) ← (OracleComp.interpret kdfHandler (A.distinguish ω st ⟨hdr, payload⟩)).run cache₁
  match qKDF with
  | 0 => return none
  | q + 1 =>
    let i ← ProbComp.uniform (Fin (q + 1))
    return (cache₂[i.val]?).map Prod.fst

/-! ### Private Lemmas for the ROM Reduction -/

section ReductionProof

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {p a b c n : ℕ}

/-- Adding a fixed bitstring preserves the uniform distribution on `BitString n`. -/
private theorem uniform_bitString_map_add (m : BitString n) :
    (PMF.uniformOfFintype (BitString n)).map (fun mask => m + mask) =
      PMF.uniformOfFintype (BitString n) := by
  ext y
  rw [PMF.map_apply]
  have huniq : ∀ x : BitString n, y = m + x ↔ x = m + y := by
    intro x
    constructor
    · intro h; rw [h, ← add_assoc, BitString.add_self, zero_add]
    · intro h; rw [h, ← add_assoc, BitString.add_self, zero_add]
  simp only [huniq, tsum_ite_eq, PMF.uniformOfFintype_apply]

/-- Memoizing on a list grows its length by at most `1` and keeps the old list as a suffix. -/
private theorem memoize_support_props {α β : Type} [DecidableEq α] (d : PMF β)
    (q : α) (L : List (α × β)) {z : β × List (α × β)}
    (hz : z ∈ (memoize (fun _ => d) q L).support) :
    L <:+ z.2 ∧ z.2.length ≤ L.length + 1 := by
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hz with ⟨-, h⟩ | ⟨-, -, h⟩ <;>
    simp [h, List.suffix_cons]

private theorem isSome_lookup_of_suffix_kdf {α β : Type} [BEq α] {L₁ L₂ : List (α × β)}
    (h : L₁ <:+ L₂) (x : α) (hx : (L₁.lookup x).isSome) : (L₂.lookup x).isSome := by
  by_contra hnone
  exact Option.not_isSome_iff_eq_none.mpr
    (h.lookup_eq_none (Option.not_isSome_iff_eq_none.mp hnone)) hx

omit [Fintype F] in
/-- Running a `q`-query-bounded program under `kdfHandler` grows the cache by at most `q`. -/
private theorem kdf_run_length_le {α : Type} {prog : OracleComp (KdfSpec F n) α} {q : ℕ}
    (hq : OracleComp.IsQueryBounded prog q) (L : List (PokeSharedSecret F × BitString n))
    {x : α × List (PokeSharedSecret F × BitString n)}
    (hx : x ∈ ((OracleComp.interpret (m := StateT _ PMF)
      (fun s st => ProbComp.eval (kdfHandler s st)) prog).run L).support) :
    x.2.length ≤ L.length + q :=
  hq.measure_le (fun s st => ProbComp.eval (kdfHandler s st)) List.length
    (fun s st _ st' hmem => (memoize_support_props _ s st (by
      simpa [kdfHandler, ProbComp.eval_memoize] using hmem)).2) hx

omit [Fintype F] in
/-- If `secret` is in `L.lookup`, then uniformly sampling an index in `Fin (q + 1)` with
`L.length ≤ q + 1` recovers `some secret` with probability at least `1 / (q + 1)`. -/
private theorem uniform_fin_hit_ge {q : ℕ} (secret : PokeSharedSecret F)
    (L : List (PokeSharedSecret F × BitString n))
    (hlen : L.length ≤ q + 1) (hhit : (L.lookup secret).isSome) :
    ((q + 1 : ℝ≥0∞))⁻¹ ≤
      ((PMF.uniformOfFintype (Fin (q + 1))).map
        (fun i => decide (((L[i.val]?).map Prod.fst) = some secret))) true := by
  obtain ⟨p, hp_mem, hp_eq⟩ := List.lookup_isSome_iff.mp hhit
  have hp_fst : p.1 = secret := (eq_of_beq hp_eq).symm
  obtain ⟨k, hk_lt, hk_get⟩ := List.mem_iff_getElem.mp hp_mem
  have hk_q : k < q + 1 := lt_of_lt_of_le hk_lt hlen
  let idx : Fin (q + 1) := ⟨k, hk_q⟩
  rw [PMF.map_apply]
  have hsingle : (PMF.uniformOfFintype (Fin (q + 1))) idx = ((q + 1 : ℝ≥0∞))⁻¹ := by
    simp [PMF.uniformOfFintype_apply]
  have hmatch : decide (((L[idx.val]?).map Prod.fst) = some secret) = true := by
    simp [idx, List.getElem?_eq_getElem hk_lt, hk_get, hp_fst]
  refine le_trans ?_ (le_tsum (f := _) idx)
  rw [hmatch]
  simp [hsingle]

omit [Fintype F] in
/-- Prepending `(secret, mask)` to a cache that does not contain `secret` behaves identically to
running from the original cache until `secret` is queried. -/
private theorem closeTo_prepend_secret (secret : PokeSharedSecret F) (mask : BitString n)
    (L : List (PokeSharedSecret F × BitString n)) (hnone : L.lookup secret = none)
    (prog : OracleComp (KdfSpec F n) Bool) :
    CloseTo
      (((OracleComp.interpret (m := StateT _ PMF)
        (fun s st => ProbComp.eval (kdfHandler s st)) prog).run ((secret, mask) :: L)).map
          Prod.fst)
      (((OracleComp.interpret (m := StateT _ PMF)
        (fun s st => ProbComp.eval (kdfHandler s st)) prog).run L).map Prod.fst)
      (((OracleComp.interpret (m := StateT _ PMF)
        (fun s st => ProbComp.eval (kdfHandler s st)) prog).run L).toOuterMeasure
          {x | (x.2.lookup secret).isSome}) := by
  let unprogDist : PokeSharedSecret F → PMF (BitString n) :=
    fun _ => PMF.uniformOfFintype (BitString n)
  let progDist : PokeSharedSecret F → PMF (BitString n) :=
    fun q => if q = secret then PMF.pure mask else PMF.uniformOfFintype (BitString n)
  have hkdf_eq : (fun s st => ProbComp.eval (kdfHandler (F := F) (n := n) s st)) =
      memoize unprogDist := by
    funext s st
    simp [kdfHandler, unprogDist, ProbComp.eval_memoize, ProbComp.eval_uniform]
  rw [hkdf_eq]
  -- Move from list caches to function caches via `RandomOracle.run_interpret_memoize`.
  have hmem_pre := RandomOracle.run_interpret_memoize unprogDist prog ((secret, mask) :: L)
  have hmem_L := RandomOracle.run_interpret_memoize unprogDist prog L
  have hfst_pre :
      ((OracleComp.interpret (memoize unprogDist) prog).run ((secret, mask) :: L)).map Prod.fst =
      ((OracleComp.interpret (RandomOracle.answer unprogDist) prog).run
        (Function.update (RandomOracle.ofList L) secret (some mask))).map Prod.fst := by
    rw [← RandomOracle.ofList_cons, ← hmem_pre, PMF.map_comp]
    rfl
  have hfst_L :
      ((OracleComp.interpret (memoize unprogDist) prog).run L).map Prod.fst =
      ((OracleComp.interpret (RandomOracle.answer unprogDist) prog).run
        (RandomOracle.ofList L)).map Prod.fst := by
    rw [← hmem_L, PMF.map_comp]
    rfl
  have hbad_L :
      ((OracleComp.interpret (memoize unprogDist) prog).run L).toOuterMeasure
          {x | (x.2.lookup secret).isSome} =
      ((OracleComp.interpret (RandomOracle.answer unprogDist) prog).run
        (RandomOracle.ofList L)).toOuterMeasure {x | (x.2 secret).isSome} := by
    rw [← hmem_L, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hfst_pre, hfst_L, hbad_L]
  -- Step 1: Simulate `answer progDist` from `ofList L` onto `answer unprogDist` from
  -- `Function.update (ofList L) secret (some mask)`.
  let rep (c : RandomOracle.Cache (KdfSpec F n)) : RandomOracle.Cache (KdfSpec F n) :=
    Function.update c secret (some mask)
  let inv (c : RandomOracle.Cache (KdfSpec F n)) : Prop :=
    c secret = none ∨ c secret = some mask
  have hsim :
      ((OracleComp.interpret (RandomOracle.answer progDist) prog).run
        (RandomOracle.ofList L)).map (fun (a, c) => (a, rep c)) =
      (OracleComp.interpret (RandomOracle.answer unprogDist) prog).run
        (rep (RandomOracle.ofList L)) := by
    refine OracleComp.run_interpret_map_state_of_invariant
      (RandomOracle.answer progDist) (RandomOracle.answer unprogDist) rep inv
      (fun q c hc a c' hx => by
        cases hq : c q with
        | some w =>
          rw [RandomOracle.answer_of_some progDist c q w hq, PMF.mem_support_pure_iff] at hx
          have hc' : c' = c := (Prod.mk.inj hx).2
          exact hc' ▸ hc
        | none =>
          rw [RandomOracle.answer_of_none progDist c q hq, PMF.mem_support_map_iff] at hx
          obtain ⟨v, hv, heq⟩ := hx
          have hc' : c' = Function.update c q (some v) := (Prod.mk.inj heq).2.symm
          rw [hc']
          by_cases hqs : q = secret
          · subst hqs
            simp only [progDist, ↓reduceIte, PMF.mem_support_pure_iff] at hv
            exact Or.inr (by simp [hv])
          · simpa [inv, Function.update_of_ne (Ne.symm hqs)] using hc)
      (fun q c hc => by
        by_cases hqs : q = secret
        · subst hqs
          rw [RandomOracle.answer_of_some unprogDist (rep c) q mask (by simp [rep])]
          rcases hc with hc | hc
          · rw [RandomOracle.answer_of_none progDist c q hc]
            simp [progDist, rep, Function.update_idem]
          · rw [RandomOracle.answer_of_some progDist c q mask hc]
            simp [PMF.pure_map]
        · have hrep_q : rep c q = c q := Function.update_of_ne hqs _ _
          cases hq : c q with
          | some w =>
            rw [RandomOracle.answer_of_some progDist c q w hq,
              RandomOracle.answer_of_some unprogDist (rep c) q w (hrep_q.trans hq), PMF.pure_map]
          | none =>
            rw [RandomOracle.answer_of_none progDist c q hq,
              RandomOracle.answer_of_none unprogDist (rep c) q (hrep_q.trans hq), PMF.map_comp]
            simp only [progDist, unprogDist, hqs, ↓reduceIte, Function.comp_def, rep]
            congr 1 with v : 1
            exact Prod.ext rfl (Function.update_comm (Ne.symm hqs) (some mask) (some v) c).symm)
      prog (RandomOracle.ofList L) (Or.inl hnone)
  have hfst_prog :
      ((OracleComp.interpret (RandomOracle.answer unprogDist) prog).run
        (rep (RandomOracle.ofList L))).map Prod.fst =
      ((OracleComp.interpret (RandomOracle.answer progDist) prog).run
        (RandomOracle.ofList L)).map Prod.fst := by
    rw [← hsim, PMF.map_comp]
    rfl
  rw [hfst_prog]
  -- Step 2: `answer progDist` and `answer unprogDist` are identical until `secret` is queried.
  have hiub : OracleComp.IdenticalUntilBad
      (RandomOracle.answer progDist) (RandomOracle.answer unprogDist)
      (fun c => (c secret).isSome) := by
    refine ⟨?_, ?_, ?_⟩
    · intro q c hc a c' hc'
      have hc0 : c secret = none := Option.not_isSome_iff_eq_none.mp hc
      have hc'0 : c' secret = none := Option.not_isSome_iff_eq_none.mp hc'
      by_cases hqs : q = secret
      · subst hqs
        have hzero (d : PokeSharedSecret F → PMF (BitString n)) :
            RandomOracle.answer d q c (a, c') = 0 := by
          refine (PMF.apply_eq_zero_iff _ _).mpr fun hmem => ?_
          rw [RandomOracle.answer_of_none d c q hc0, PMF.mem_support_map_iff] at hmem
          obtain ⟨v, _, heq⟩ := hmem
          have hupd : c' = Function.update c q (some v) := (Prod.mk.inj heq).2.symm
          rw [hupd, Function.update_self] at hc'0
          cases hc'0
        rw [hzero, hzero]
      · cases hq : c q with
        | some w =>
          rw [RandomOracle.answer_of_some progDist c q w hq,
            RandomOracle.answer_of_some unprogDist c q w hq]
        | none =>
          rw [RandomOracle.answer_of_none progDist c q hq,
            RandomOracle.answer_of_none unprogDist c q hq]
          simp [progDist, unprogDist, hqs]
    · intro q c hc x hx
      cases hq : c q with
      | some w =>
        rw [RandomOracle.answer_of_some progDist c q w hq, PMF.mem_support_pure_iff] at hx
        exact (Prod.mk.inj hx).2 ▸ hc
      | none =>
        rw [RandomOracle.answer_of_none progDist c q hq, PMF.mem_support_map_iff] at hx
        obtain ⟨v, _, heq⟩ := hx
        rw [← (Prod.mk.inj heq).2]
        by_cases hqs : q = secret
        · subst hqs; simp
        · simpa [Function.update_of_ne (Ne.symm hqs)] using hc
    · intro q c hc x hx
      cases hq : c q with
      | some w =>
        rw [RandomOracle.answer_of_some unprogDist c q w hq, PMF.mem_support_pure_iff] at hx
        exact (Prod.mk.inj hx).2 ▸ hc
      | none =>
        rw [RandomOracle.answer_of_none unprogDist c q hq, PMF.mem_support_map_iff] at hx
        obtain ⟨v, _, heq⟩ := hx
        rw [← (Prod.mk.inj heq).2]
        by_cases hqs : q = secret
        · subst hqs; simp
        · simpa [Function.update_of_ne (Ne.symm hqs)] using hc
  rw [← hiub.bad_eq prog (RandomOracle.ofList L)]
  exact (hiub.closeTo_run prog (RandomOracle.ofList L)).map Prod.fst

/-- Idealized ROM IND-CPA game where the challenge payload is replaced by an independent uniform
bitstring independent of the challenge bit `bit`. -/
private noncomputable def pokeIdealGame (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (A : PokeRomCpaAdversary F n) : ProbComp Bool := do
  let ω ← A.coins
  let (pk, _) ← pokeKeyGen S sampleIsog
  let ((_, st), cache₁) ← (OracleComp.interpret kdfHandler (A.choose ω pk)).run []
  let r ← ProbComp.uniform (PokeCoins a b c)
  let res := pokeEncapCore S pk r
  let payload ← ProbComp.uniform (BitString n)
  let (guess, _) ← (OracleComp.interpret kdfHandler (A.distinguish ω st ⟨res.1,
    payload⟩)).run cache₁
  return guess

/-- The probability that the idealized execution of `A` ever queries `KDF` at the target shared
secret `res.2` in either stage 1 or stage 2. -/
private noncomputable def pokeIdealHitProb (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (A : PokeRomCpaAdversary F n) : ℝ≥0∞ :=
  let exp : ProbComp Bool := do
    let ω ← A.coins
    let (pk, _) ← pokeKeyGen S sampleIsog
    let ((_, st), cache₁) ← (OracleComp.interpret kdfHandler (A.choose ω pk)).run []
    let r ← ProbComp.uniform (PokeCoins a b c)
    let res := pokeEncapCore S pk r
    let payload ← ProbComp.uniform (BitString n)
    let (_, cache₂) ←
      (OracleComp.interpret kdfHandler (A.distinguish ω st ⟨res.1, payload⟩)).run cache₁
    return (cache₂.lookup res.2).isSome
  ProbComp.eval exp true

omit [Fintype F] in
/-- Running `kdfHandler` preserves `cache₁` as a suffix of `cache₂`. -/
private theorem kdf_run_suffix {α : Type} (prog : OracleComp (KdfSpec F n) α)
    (L : List (PokeSharedSecret F × BitString n))
    {x : α × List (PokeSharedSecret F × BitString n)}
    (hx : x ∈ ((OracleComp.interpret (m := StateT _ PMF)
      (fun s st => ProbComp.eval (kdfHandler s st)) prog).run L).support) :
    L <:+ x.2 := by
  refine OracleComp.run_interpret_invariant
    (fun s st => ProbComp.eval (kdfHandler (F := F) (n := n) s st))
    (fun st => L <:+ st)
    (fun s st hst _ st' hmem => hst.trans (memoize_support_props _ s st (by
      simpa [kdfHandler, ProbComp.eval_memoize, ProbComp.eval_uniform] using hmem)).1)
    prog L (List.suffix_refl L) x.1 x.2 hx

/-- For either challenge bit `bit`, `pokeIndCpaRomGame ... bit` is `CloseTo` the bit-independent
`pokeIdealGame` within `pokeIdealHitProb`. -/
private theorem closeTo_pokeIndCpaRomGame_ideal (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (A : PokeRomCpaAdversary F n) (bit : Bool) :
    CloseTo (ProbComp.eval (pokeIndCpaRomGame S sampleIsog A bit))
      (ProbComp.eval (pokeIdealGame S sampleIsog A))
      (pokeIdealHitProb S sampleIsog A) := by
  let runKdf {α : Type} (prog : OracleComp (KdfSpec F n) α)
      (L : List (PokeSharedSecret F × BitString n)) :=
    (OracleComp.interpret (m := StateT _ PMF)
      (fun s st => ProbComp.eval (kdfHandler s st)) prog).run L
  let outer : PMF (A.Coins × PokePublicKey F × (MessagePair (BitString n) × A.State) ×
      List (PokeSharedSecret F × BitString n) × PokeCoins a b c) :=
    (ProbComp.eval A.coins).bind fun ω =>
    (ProbComp.eval (pokeKeyGen S sampleIsog)).bind fun ks =>
    (runKdf (A.choose ω ks.1) []).bind fun c1 =>
    (ProbComp.eval (ProbComp.uniform (PokeCoins a b c))).map fun r => (ω, ks.1, c1.1, c1.2, r)
  let realAt (t : A.Coins × PokePublicKey F × (MessagePair (BitString n) × A.State) ×
      List (PokeSharedSecret F × BitString n) × PokeCoins a b c) : PMF Bool :=
    let res := pokeEncapCore S t.2.1 t.2.2.2.2
    (ProbComp.eval (kdfHandler res.2 t.2.2.2.1)).bind fun mc =>
      (runKdf (A.distinguish t.1 t.2.2.1.2 ⟨res.1, t.2.2.1.1.select bit + mc.1⟩) mc.2).map Prod.fst
  let idealAt (t : A.Coins × PokePublicKey F × (MessagePair (BitString n) × A.State) ×
      List (PokeSharedSecret F × BitString n) × PokeCoins a b c) : PMF Bool :=
    let res := pokeEncapCore S t.2.1 t.2.2.2.2
    (PMF.uniformOfFintype (BitString n)).bind fun payload =>
      (runKdf (A.distinguish t.1 t.2.2.1.2 ⟨res.1, payload⟩) t.2.2.2.1).map Prod.fst
  let hitAt (t : A.Coins × PokePublicKey F × (MessagePair (BitString n) × A.State) ×
      List (PokeSharedSecret F × BitString n) × PokeCoins a b c) : ℝ≥0∞ :=
    let res := pokeEncapCore S t.2.1 t.2.2.2.2
    ((PMF.uniformOfFintype (BitString n)).bind fun payload =>
      (runKdf (A.distinguish t.1 t.2.2.1.2 ⟨res.1, payload⟩) t.2.2.2.1).map
        fun x => (x.2.lookup res.2).isSome) true
  have hreal : ProbComp.eval (pokeIndCpaRomGame S sampleIsog A bit) = outer.bind realAt := by
    simp only [pokeIndCpaRomGame, outer, realAt, runKdf,
      OracleComp.map_run_interpret ProbComp.isMonadHom_eval,
      ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
  have hideal : ProbComp.eval (pokeIdealGame S sampleIsog A) = outer.bind idealAt := by
    simp only [pokeIdealGame, outer, idealAt, runKdf,
      OracleComp.map_run_interpret ProbComp.isMonadHom_eval,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
  have hhit : pokeIdealHitProb S sampleIsog A = ∑' t, outer t * hitAt t := by
    have hpmf :
        ProbComp.eval (do
          let ω ← A.coins
          let (pk, _) ← pokeKeyGen S sampleIsog
          let ((_, st), cache₁) ← (OracleComp.interpret kdfHandler (A.choose ω pk)).run []
          let r ← ProbComp.uniform (PokeCoins a b c)
          let res := pokeEncapCore S pk r
          let payload ← ProbComp.uniform (BitString n)
          let (_, cache₂) ←
            (OracleComp.interpret kdfHandler (A.distinguish ω st ⟨res.1, payload⟩)).run cache₁
          return (cache₂.lookup res.2).isSome) =
        outer.bind fun t =>
          let res := pokeEncapCore S t.2.1 t.2.2.2.2
          (PMF.uniformOfFintype (BitString n)).bind fun payload =>
            (runKdf (A.distinguish t.1 t.2.2.1.2 ⟨res.1, payload⟩) t.2.2.2.1).map
              fun x => (x.2.lookup res.2).isSome := by
      simp only [outer, runKdf, OracleComp.map_run_interpret ProbComp.isMonadHom_eval,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
        PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
    simp only [pokeIdealHitProb, hpmf, PMF.bind_apply, hitAt]
  rw [hreal, hideal, hhit]
  refine CloseTo.bind_right_tsum outer fun t _ => ?_
  rcases t with ⟨ω, pk, ⟨mp, st⟩, cache₁, r⟩
  set res := pokeEncapCore S pk r
  cases hlook : cache₁.lookup res.2 with
  | some _ =>
    -- Stage 1 already queried `res.2`; hence `hitAt = 1` and `CloseTo ... 1` holds trivially.
    have hhit1 : hitAt (ω, pk, (mp, st), cache₁, r) = 1 := by
      have hall : ∀ payload : BitString n,
          ((runKdf (A.distinguish ω st ⟨res.1, payload⟩) cache₁).map
            fun x => (x.2.lookup res.2).isSome) true = 1 := by
        intro payload
        have hconst : (runKdf (A.distinguish ω st ⟨res.1, payload⟩) cache₁).map
            (fun x => (x.2.lookup res.2).isSome) = PMF.pure true := by
          rw [Probability.PMF.map_eq_pure_iff]
          intro x hx
          have hsuf := kdf_run_suffix (A.distinguish ω st ⟨res.1, payload⟩) cache₁ hx
          exact isSome_lookup_of_suffix_kdf hsuf res.2 (by simp [hlook])
        simp [hconst]
      dsimp only [hitAt]
      rw [PMF.bind_apply]
      simp_rw [show pokeEncapCore S pk r = res from rfl, hall, mul_one]
      exact PMF.tsum_coe _
    rw [hhit1]
    intro s
    calc (realAt (ω, pk, (mp, st), cache₁, r)).toOuterMeasure s
        ≤ (realAt (ω, pk, (mp, st), cache₁, r)).toOuterMeasure Set.univ :=
          (realAt (ω, pk, (mp, st), cache₁, r)).toOuterMeasure.mono (Set.subset_univ s)
      _ = 1 := by
          rw [PMF.toOuterMeasure_apply]
          simpa using (realAt (ω, pk, (mp, st), cache₁, r)).tsum_coe
      _ ≤ (idealAt (ω, pk, (mp, st), cache₁, r)).toOuterMeasure s + 1 := le_add_self
  | none =>
    -- Stage 1 did not query `res.2`: `kdfHandler res.2 cache₁` draws fresh `mask ← uniform`.
    have hkdf_none : ProbComp.eval (kdfHandler res.2 cache₁) =
        (PMF.uniformOfFintype (BitString n)).map fun mask => (mask, (res.2, mask) :: cache₁) := by
      simp only [kdfHandler, memoize_of_none _ _ _ hlook, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map, Function.comp_def]
    have hreal_rw : realAt (ω, pk, (mp, st), cache₁, r) =
        (PMF.uniformOfFintype (BitString n)).bind fun mask =>
          (runKdf (A.distinguish ω st ⟨res.1, mp.select bit + mask⟩)
            ((res.2, mask) :: cache₁)).map Prod.fst := by
      simp only [realAt, res, hkdf_none, PMF.bind_map, Function.comp_def]
    have hideal_rw : idealAt (ω, pk, (mp, st), cache₁, r) =
        (PMF.uniformOfFintype (BitString n)).bind fun mask =>
          (runKdf (A.distinguish ω st ⟨res.1, mp.select bit + mask⟩) cache₁).map Prod.fst := by
      dsimp only [idealAt]
      conv_lhs => rw [← uniform_bitString_map_add (mp.select bit), PMF.bind_map]
      rfl
    have hhit_rw : hitAt (ω, pk, (mp, st), cache₁, r) =
        ∑' mask : BitString n, (PMF.uniformOfFintype (BitString n)) mask *
          (runKdf (A.distinguish ω st ⟨res.1, mp.select bit + mask⟩) cache₁).toOuterMeasure
            {x | (x.2.lookup res.2).isSome} := by
      dsimp only [hitAt]
      conv_lhs => rw [← uniform_bitString_map_add (mp.select bit), PMF.bind_map, PMF.bind_apply]
      refine tsum_congr fun mask => ?_
      congr 1
      dsimp only [Function.comp_def]
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hreal_rw, hideal_rw, hhit_rw]
    refine CloseTo.bind_right_tsum (PMF.uniformOfFintype (BitString n)) fun mask _ => ?_
    exact closeTo_prepend_secret res.2 mask cache₁ hlook
      (A.distinguish ω st ⟨res.1, mp.select bit + mask⟩)

/-- Relating `pokeIdealHitProb` to the C-POKE success probability of
`pokeIndCpaToCPoke A (q₁ + q₂)`. -/
private theorem pokeIdealHitProb_le_mul_cpoke (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (A : PokeRomCpaAdversary F n) {q₁ q₂ : ℕ} (hq : A.QueryBounds q₁ q₂) :
    (pokeIdealHitProb S sampleIsog A).toReal ≤
      ((q₁ + q₂ : ℕ) : ℝ) * cpokeAdvantage S sampleIsog (pokeIndCpaToCPoke A (q₁ + q₂)) := by
  let runKdf {α : Type} (prog : OracleComp (KdfSpec F n) α)
      (L : List (PokeSharedSecret F × BitString n)) :=
    (OracleComp.interpret (m := StateT _ PMF)
      (fun s st => ProbComp.eval (kdfHandler s st)) prog).run L
  let joint : PMF (List (PokeSharedSecret F × BitString n) × PokeSharedSecret F) :=
    (ProbComp.eval (pokeKeyGen S sampleIsog)).bind fun ks =>
    (ProbComp.eval (ProbComp.uniform (PokeCoins a b c))).bind fun r =>
    (ProbComp.eval A.coins).bind fun ω =>
    (runKdf (A.choose ω ks.1) []).bind fun c1 =>
    (PMF.uniformOfFintype (BitString n)).bind fun payload =>
    (runKdf (A.distinguish ω c1.1.2 ⟨(pokeEncapCore S ks.1 r).1, payload⟩) c1.2).map fun c2 =>
      (c2.2, (pokeEncapCore S ks.1 r).2)
  have hjoint_len : ∀ x ∈ joint.support, x.1.length ≤ q₁ + q₂ := by
    intro x hx
    simp only [joint, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hx
    obtain ⟨ks, _, r, _, ω, _, c1, hc1, payload, _, c2, hc2, rfl⟩ := hx
    have hlen1 : c1.2.length ≤ q₁ := by
      simpa using kdf_run_length_le (hq.1 ω ks.1) [] hc1
    have hlen2 : c2.2.length ≤ c1.2.length + q₂ :=
      kdf_run_length_le (hq.2 ω c1.1.2 _) c1.2 hc2
    dsimp only
    omega
  have hhit_eq : pokeIdealHitProb S sampleIsog A =
      (joint.map fun x => (x.1.lookup x.2).isSome) true := by
    have hpmf :
        ProbComp.eval (do
          let ω ← A.coins
          let (pk, _) ← pokeKeyGen S sampleIsog
          let ((_, st), cache₁) ← (OracleComp.interpret kdfHandler (A.choose ω pk)).run []
          let r ← ProbComp.uniform (PokeCoins a b c)
          let res := pokeEncapCore S pk r
          let payload ← ProbComp.uniform (BitString n)
          let (_, cache₂) ←
            (OracleComp.interpret kdfHandler (A.distinguish ω st ⟨res.1, payload⟩)).run cache₁
          return (cache₂.lookup res.2).isSome) =
        joint.map (fun x => (x.1.lookup x.2).isSome) := by
      simp only [joint, runKdf, OracleComp.map_run_interpret ProbComp.isMonadHom_eval,
        ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
        PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
      rw [PMF.bind_comm (ProbComp.eval A.coins) (ProbComp.eval (pokeKeyGen S sampleIsog))]
      congr 1 with ks : 1
      conv_lhs =>
        arg 2
        ext ω
        rw [PMF.bind_comm]
      rw [PMF.bind_comm]
    simp only [pokeIdealHitProb, hpmf]
  cases hqtot : q₁ + q₂ with
  | zero =>
    have hzero : pokeIdealHitProb S sampleIsog A = 0 := by
      rw [hhit_eq]
      refine (PMF.apply_eq_zero_iff _ _).mpr fun hmem => ?_
      rw [PMF.mem_support_map_iff] at hmem
      obtain ⟨x, hx, htrue⟩ := hmem
      have hlen0 : x.1.length = 0 := Nat.eq_zero_of_le_zero (hqtot ▸ hjoint_len x hx)
      have hnil : x.1 = [] := List.eq_nil_of_length_eq_zero hlen0
      simp [hnil] at htrue
    rw [hzero, ENNReal.toReal_zero, Nat.cast_zero, zero_mul]
  | succ q =>
    have hcpoke_eq :
        ProbComp.eval (cpokeExperiment S sampleIsog (pokeIndCpaToCPoke A (q + 1))) true =
        (joint.bind fun x => (PMF.uniformOfFintype (Fin (q + 1))).map fun i =>
          decide (((x.1[i.val]?).map Prod.fst) = some x.2)) true := by
      have hpmf :
          ProbComp.eval (cpokeExperiment S sampleIsog (pokeIndCpaToCPoke A (q + 1))) =
          joint.bind fun x => (PMF.uniformOfFintype (Fin (q + 1))).map fun i =>
            decide (((x.1[i.val]?).map Prod.fst) = some x.2) := by
        simp only [cpokeExperiment, pokeIndCpaToCPoke, joint, runKdf,
          OracleComp.map_run_interpret ProbComp.isMonadHom_eval,
          ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
          PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
      exact congrArg (fun μ : PMF Bool => μ true) hpmf
    have hbound_enn :
        ((q + 1 : ℝ≥0∞))⁻¹ * pokeIdealHitProb S sampleIsog A ≤
          ProbComp.eval (cpokeExperiment S sampleIsog (pokeIndCpaToCPoke A (q + 1))) true := by
      rw [hhit_eq, hcpoke_eq, PMF.map_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun x => ?_
      by_cases hx : x ∈ joint.support
      · by_cases hhit : (x.1.lookup x.2).isSome = true
        · simp only [hhit, ↓reduceIte]
          have hlen : x.1.length ≤ q + 1 := hqtot ▸ hjoint_len x hx
          have hge := uniform_fin_hit_ge x.2 x.1 hlen hhit
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hge zero_le
        · have hne : true ≠ (x.1.lookup x.2).isSome := fun h => hhit h.symm
          simp only [hne, ↓reduceIte, mul_zero]
          exact zero_le
      · have hz : joint x = 0 := (PMF.apply_eq_zero_iff _ _).mpr hx
        simp [hz]
    have htoReal := ENNReal.toReal_mono (PMF.apply_ne_top _ _) hbound_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at htoReal
    have hpos : (0 : ℝ) < (q + 1 : ℕ) := by positivity
    have hq_real : ((q + 1 : ℝ≥0∞)).toReal = ((q + 1 : ℕ) : ℝ) := by
      norm_cast
    rw [hq_real] at htoReal
    change (pokeIdealHitProb S sampleIsog A).toReal ≤
      ((q + 1 : ℕ) : ℝ) *
        (ProbComp.eval (cpokeExperiment S sampleIsog (pokeIndCpaToCPoke A (q + 1))) true).toReal
    rw [inv_mul_le_iff₀ hpos] at htoReal
    exact htoReal

end ReductionProof

/-! ### Theorem 1: ROM IND-CPA Security of POKÉ PKE from C-POKE (`main.tex:516-524`) -/

/-- **Theorem 1 (`main.tex:516-524`, concrete ROM IND-CPA reduction to C-POKE)**:
for any two-stage ROM IND-CPA adversary `A` against POKÉ PKE making at most `q₁` queries to `KDF`
in stage 1 and `q₂` queries in stage 2, its hidden-bit IND-CPA advantage is bounded by
`(q₁ + q₂) · Adv^{C-POKE}(pokeIndCpaToCPoke A (q₁ + q₂))`. -/
theorem theorem_1_poke_indCpa_rom_le_cpoke {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    (A : PokeRomCpaAdversary F n) {q₁ q₂ : ℕ} (hq : A.QueryBounds q₁ q₂) :
    pokeIndCpaRomAdvantage S sampleIsog A ≤
      ((q₁ + q₂ : ℕ) : ℝ) * cpokeAdvantage S sampleIsog (pokeIndCpaToCPoke A (q₁ + q₂)) := by
  have hF := Game.closeTo_iff_coe_advantage_le.mp
    (closeTo_pokeIndCpaRomGame_ideal S sampleIsog A false)
  have hT := Game.closeTo_iff_coe_advantage_le.mp
    (closeTo_pokeIndCpaRomGame_ideal S sampleIsog A true)
  have hne : pokeIdealHitProb S sampleIsog A ≠ ⊤ := PMF.apply_ne_top _ _
  have hF_real : (Game.advantage (ProbComp.eval (pokeIndCpaRomGame S sampleIsog A false))
      (ProbComp.eval (pokeIdealGame S sampleIsog A)) : ℝ) ≤
      (pokeIdealHitProb S sampleIsog A).toReal := by
    have h := ENNReal.toReal_mono hne hF
    rw [ENNReal.coe_toReal] at h
    exact h
  have hT_real : (Game.advantage (ProbComp.eval (pokeIndCpaRomGame S sampleIsog A true))
      (ProbComp.eval (pokeIdealGame S sampleIsog A)) : ℝ) ≤
      (pokeIdealHitProb S sampleIsog A).toReal := by
    have h := ENNReal.toReal_mono hne hT
    rw [ENNReal.coe_toReal] at h
    exact h
  have htri :
      (Experiment.advantage (pokeIndCpaRomGame S sampleIsog A false)
        (pokeIndCpaRomGame S sampleIsog A true) : ℝ) ≤
      2 * (pokeIdealHitProb S sampleIsog A).toReal := by
    rw [Experiment.coe_advantage]
    rw [Game.coe_advantage] at hF_real hT_real
    have hF' : |Pr[pokeIndCpaRomGame S sampleIsog A false] -
        Pr[pokeIdealGame S sampleIsog A]| ≤ (pokeIdealHitProb S sampleIsog A).toReal := hF_real
    have hT' : |Pr[pokeIndCpaRomGame S sampleIsog A true] -
        Pr[pokeIdealGame S sampleIsog A]| ≤ (pokeIdealHitProb S sampleIsog A).toReal := hT_real
    have hsub : Pr[pokeIndCpaRomGame S sampleIsog A false] -
        Pr[pokeIndCpaRomGame S sampleIsog A true] =
        (Pr[pokeIndCpaRomGame S sampleIsog A false] - Pr[pokeIdealGame S sampleIsog A]) -
        (Pr[pokeIndCpaRomGame S sampleIsog A true] - Pr[pokeIdealGame S sampleIsog A]) := by ring
    rw [hsub]
    exact (abs_sub _ _).trans (by linarith)
  rw [pokeIndCpaRomAdvantage, hiddenBitAdvantage_eq_half_advantage]
  have hhalf : (Experiment.advantage (pokeIndCpaRomGame S sampleIsog A false)
      (pokeIndCpaRomGame S sampleIsog A true) : ℝ) / 2 ≤
      (pokeIdealHitProb S sampleIsog A).toReal := by linarith
  exact hhalf.trans (pokeIdealHitProb_le_mul_cpoke S sampleIsog A hq)

/-- **Theorem 1 corollary**: if every C-POKE solver has advantage at most `ε`, then every
`(q₁, q₂)`-query ROM IND-CPA adversary against POKÉ PKE has hidden-bit advantage at most
`(q₁ + q₂) * ε`. -/
theorem theorem_1_poke_indCpa_of_cpoke_bound {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p a b c n : ℕ} (S : PokeSetup F p a b c n)
    (sampleIsog : ProbComp (PokeIsogenyWitness S))
    {ε : ℝ}
    (hcpoke : ∀ B, cpokeAdvantage S sampleIsog B ≤ ε)
    (A : PokeRomCpaAdversary F n) {q₁ q₂ : ℕ} (hq : A.QueryBounds q₁ q₂) :
    pokeIndCpaRomAdvantage S sampleIsog A ≤ ((q₁ + q₂ : ℕ) : ℝ) * ε :=
  (theorem_1_poke_indCpa_rom_le_cpoke S sampleIsog A hq).trans
    (mul_le_mul_of_nonneg_left (hcpoke _) (Nat.cast_nonneg _))

end Papers.arxiv_2608_06826
