module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Magarshak, "Safecloud: A
   Distributed, Encrypted Storage Cloud for Streaming", arXiv:2606.09870,
   https://arxiv.org/abs/2606.09870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.KeyDerivation
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import Papers.arxiv_2606_09870.KeyHierarchy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Safecloud Delegation Containment and Independent Track/Segment Unlocking

This module formalizes Section 3.2 (Theorem 2 and Corollary 1) and Section 3.4 (cross-owner
key independence) of Gregory Magarshak, *Safecloud: A Distributed, Encrypted Storage Cloud for
Streaming* (`arXiv:2606.09870`):

- **PRF model of `derive` (`main.tex:330`)**: `derive` is modeled as a uniform variable-input-length
  length-preserving pseudorandom function `Cslib.Crypto.PseudorandomFunctionOn (fun _ _ => true) id`
  keyed by its `n`-bit seed and evaluated on canonical bit-string encodings `KeyLabel.toBits`.
- **Tree-path pseudorandomness and security reductions**:
  - `deriveBitsPath_pseudorandom`: every fixed path key from a uniform root `r` is computationally
    indistinguishable from a fresh uniform `n`-bit key.
  - `path_incomparable_keyDerivation_secure`: for any two incomparable paths `p` and `q`
    (`¬ p <+: q ∧ ¬ q <+: p`), the target key `k_q` satisfies `Cslib.Crypto.KeyDerivation.Secure`
    given `k_p` (and `(k_p, k_q)` is indistinguishable from two independent uniform `n`-bit keys).
  - `bitsPath_ancestor_unrecoverable`: for any strict ancestor path `q <+: p` (`q ≠ p`), every
    uniform strict PPT grantee given `k_p` has negligible probability of recovering `k_q`, proved
    via a 2-query PRF distinguisher querying `a` and a fresh sibling label `false :: a`.
  - `path_delegation_containment`: unified DAG containment for all `¬ p <+: q`.
- **Theorem 2 (`thm:contain`, `main.tex:328-348`)**: `delegation_containment` and
  `delegation_containment_track`, establishing negligible recovery advantage for (i) chunk keys
  outside `[S, E)`, (ii) sibling track subtree keys, and (iii) the encryption root `e` and file
  root `r` (plus access root `a`).
- **Corollary 1 (`cor:independent`, `main.tex:350-356`)**: `independent_track_unlocking` and
  `independent_segment_unlocking`, establishing full key-derivation indistinguishability
  (`Cslib.Crypto.KeyDerivation.Secure`) across distinct tracks and disjoint/distinct segments.
- **Cross-owner key independence (`main.tex:391-395`)**:
  `distinct_owners_chunk_keys_indistinguishable`, showing that two owners with independent roots
  derive computationally indistinguishable independent keys even at the same range and index.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2606_09870

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Apply a bit-level keyed derivation family `F` to a `KeyLabel` via its canonical injective
bit-string encoding `KeyLabel.toBits`. -/
def labelStep (F : List Bool → List Bool → List Bool) (seed : List Bool) (label : KeyLabel) :
    List Bool :=
  F seed label.toBits

/-- Bit-level top-down derivation along a list of `KeyLabel`s using `F`. -/
def deriveLabelPath (F : List Bool → List Bool → List Bool) (root : List Bool)
    (path : List KeyLabel) : List Bool :=
  derivePath (labelStep F) root path

/-- Bit-level derivation along a list of raw bit-string labels using `F`. -/
def deriveBitsPath (F : List Bool → List Bool → List Bool) (root : List Bool)
    (path : List (List Bool)) : List Bool :=
  derivePath F root path

/-- `deriveLabelPath` coincides with `deriveBitsPath` on `path.map KeyLabel.toBits`. -/
theorem deriveLabelPath_eq_deriveBitsPath (F : List Bool → List Bool → List Bool)
    (root : List Bool) (path : List KeyLabel) :
    deriveLabelPath F root path = deriveBitsPath F root (path.map KeyLabel.toBits) := by
  induction path generalizing root with
  | nil =>
    simp only [deriveLabelPath, deriveBitsPath, List.map_nil, derivePath_nil]
  | cons l rest ih =>
    simpa only [deriveLabelPath, deriveBitsPath, List.map_cons, derivePath_cons, labelStep]
      using ih (F root l.toBits)

/-- A key-recovery adversary receives the unary security parameter `n` and a delegated key, and
attempts to compute a target key. -/
abbrev GranteeAdversary := ℕ → List Bool → ProbComp (List Bool)

/-- The Safecloud key-recovery game for Theorem 2 (`thm:contain`): sample a uniform `n`-bit file
root `r`, hand the grantee `kGiven = deriveLabelPath F r givenPath`, and check whether the grantee
outputs `kTarget = deriveLabelPath F r targetPath`. -/
noncomputable def keyRecoveryGame (F : List Bool → List Bool → List Bool)
    (givenPath targetPath : List KeyLabel) (grantee : GranteeAdversary) (n : ℕ) :
    ProbComp Bool := do
  let r ← BitString.sampleList n
  let guess ← grantee n (deriveLabelPath F r givenPath)
  return (guess == deriveLabelPath F r targetPath)

/-- Key-recovery game along raw bit-string paths. -/
noncomputable def bitsKeyRecoveryGame (F : List Bool → List Bool → List Bool)
    (givenPath targetPath : List (List Bool)) (grantee : GranteeAdversary) (n : ℕ) :
    ProbComp Bool := do
  let r ← BitString.sampleList n
  let guess ← grantee n (deriveBitsPath F r givenPath)
  return (guess == deriveBitsPath F r targetPath)

/-! ### Polynomial-Time Certificates and One- and Two-Query PRF Reductions -/

/-- Evaluating `deriveBitsPath F · path` for a fixed finite path `path` is computable in plain
polynomial time whenever `F` is. -/
theorem computableInPolyTime_deriveBitsPath {F : List Bool → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encPair encBits encBits) encBits) (path : List (List Bool)) :
    ComputableInPolyTime (fun root : List Bool => deriveBitsPath F root path)
      encBits encBits := by
  induction path with
  | nil =>
    exact ComputableInPolyTime.of_eq fun root => by
      simp only [deriveBitsPath, derivePath_nil]
  | cons q rest ih =>
    have hstep : ComputableInPolyTime (fun root : List Bool => F root q) encBits encBits :=
      hF.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const q))
    refine (ih.comp hstep).of_enc_eq fun root => ?_
    simp only [Function.comp_def, deriveBitsPath, derivePath_cons]

/-- One-query PRF oracle distinguisher built from a word distinguisher `D` on fixed query `q`. -/
private def singleQueryDistinguisher (q : List Bool) (D : Distinguisher) : OracleDistinguisher :=
  fun n _ => do
    let y ← List.take n <$> ProbOracleComp.query ((), q)
    ProbOracleComp.sample (D n y)

private theorem isOraclePPT_singleQueryDistinguisher (q : List Bool) {D : Distinguisher}
    (hD : IsPPT encBool D) : IsOraclePPT encBool (singleQueryDistinguisher q D) := by
  unfold singleQueryDistinguisher
  ppt

private theorem eval_prfRealGameOn_singleQuery {F : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, (F k x).length = k.length) (q : List Bool) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGameOn (fun _ _ => true) F (singleQueryDistinguisher q D) n) =
      distinguishingGame ((BitString.uniformList n).map (fun k => F k q)) (D n) := by
  simp only [prfRealGameOn, singleQueryDistinguisher, distinguishingGame_eq_bind, runWith_norm,
    pmf_norm, BitString.eval_sampleList, prfOracleOn, ↓reduceIte]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hklen : k.length = n := BitString.length_of_mem_support_uniformList hk
  have hflen : (F k q).length = n := (hlen k q).trans hklen
  rw [List.take_of_length_le hflen.le]

private theorem eval_prfIdealGameOn_singleQuery (q : List Bool) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn (fun _ _ => true) id (singleQueryDistinguisher q D) n) =
      distinguishingGame (BitString.uniformList n) (D n) := by
  simp only [prfIdealGameOn, singleQueryDistinguisher, distinguishingGame_eq_bind, runWith_norm,
    pmf_norm, cachedRandomFunctionOracle, cachedSamplerOracle, ↓reduceIte, memoize,
    List.lookup_nil, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
  have hylen : y.length = n := BitString.length_of_mem_support_uniformList hy
  rw [List.take_of_length_le hylen.le]

/-- Applying a variable-input-length PRF `F` to one fixed query `q` under a uniform `n`-bit key
produces outputs computationally indistinguishable from `BitString.uniformList n`. -/
private theorem single_step_pseudorandom {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F) (q : List Bool) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).map (fun k => F k q))
      BitString.uniformList := by
  intro D hD
  have hsec := hF.secure (singleQueryDistinguisher q D)
    (isOraclePPT_singleQueryDistinguisher q hD)
  have hlen : ∀ k x, (F k x).length = k.length := fun k x => hF.length_eq k x rfl
  simpa only [eval_prfRealGameOn_singleQuery hlen, eval_prfIdealGameOn_singleQuery] using hsec

/-- **Path pseudorandomness**: for any fixed finite path `path`, deriving from a uniform `n`-bit
root yields a distribution computationally indistinguishable from a uniform `n`-bit key. -/
theorem deriveBitsPath_pseudorandom {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F) (path : List (List Bool)) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).map (fun r => deriveBitsPath F r path))
      BitString.uniformList := by
  induction path using List.reverseRecOn with
  | nil =>
    simpa only [deriveBitsPath, derivePath_nil, PMF.map_id'] using
      ComputationallyIndistinguishable.refl BitString.uniformList
  | append_singleton init q ih =>
    have hmap : ComputationallyIndistinguishable
        (fun n => ((BitString.uniformList n).map (fun r => deriveBitsPath F r init)).map
          (fun k => F k q))
        (fun n => (BitString.uniformList n).map (fun k => F k q)) :=
      ih.map (f := fun _ k => F k q)
        (hF.polyTime.comp ((ComputableInPolyTime.snd encUnary encBits).prod
          (ComputableInPolyTime.const q)))
    have hcomp : (fun n => ((BitString.uniformList n).map
        (fun r => deriveBitsPath F r init)).map (fun k => F k q)) =
        (fun n => (BitString.uniformList n).map
          (fun r => deriveBitsPath F r (init ++ [q]))) := by
      funext n
      rw [PMF.map_comp]
      congr 1
      funext r
      simp only [Function.comp_def, deriveBitsPath, derivePath_append, derivePath_cons,
        derivePath_nil]
    rw [hcomp] at hmap
    exact hmap.trans (single_step_pseudorandom hF q)

/-- Two-query PRF oracle distinguisher built from a word distinguisher `D` on encoded pairs
`(y₁, y₂)` of outputs at two fixed queries `q₁, q₂`. -/
private def pairQueryDistinguisher (q₁ q₂ : List Bool) (D : Distinguisher) : OracleDistinguisher :=
  fun n _ => do
    let y₁ ← List.take n <$> ProbOracleComp.query ((), q₁)
    let y₂ ← List.take n <$> ProbOracleComp.query ((), q₂)
    ProbOracleComp.sample (D n (encPair encBits encBits (y₁, y₂)))

private theorem isOraclePPT_pairQueryDistinguisher (q₁ q₂ : List Bool) {D : Distinguisher}
    (hD : IsPPT encBool D) : IsOraclePPT encBool (pairQueryDistinguisher q₁ q₂ D) := by
  unfold pairQueryDistinguisher
  ppt

/-- Distribution of two independent uniform `n`-bit words encoded as a single word via `encPair`. -/
noncomputable def indepUniformPairEnsemble (n : ℕ) : PMF (List Bool) :=
  (BitString.uniformList n).bind fun u₁ =>
    (BitString.uniformList n).map fun u₂ => encPair encBits encBits (u₁, u₂)

private theorem eval_prfRealGameOn_pairQuery {F : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, (F k x).length = k.length) (q₁ q₂ : List Bool) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGameOn (fun _ _ => true) F (pairQueryDistinguisher q₁ q₂ D) n) =
      distinguishingGame
        ((BitString.uniformList n).map (fun k => encPair encBits encBits (F k q₁, F k q₂)))
        (D n) := by
  simp only [prfRealGameOn, pairQueryDistinguisher, distinguishingGame_eq_bind, runWith_norm,
    pmf_norm, BitString.eval_sampleList, prfOracleOn, ↓reduceIte]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hklen : k.length = n := BitString.length_of_mem_support_uniformList hk
  rw [List.take_of_length_le ((hlen k q₁).trans hklen).le,
    List.take_of_length_le ((hlen k q₂).trans hklen).le]

private theorem eval_prfIdealGameOn_pairQuery {q₁ q₂ : List Bool} (hne : q₁ ≠ q₂)
    (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn (fun _ _ => true) id (pairQueryDistinguisher q₁ q₂ D) n) =
      distinguishingGame (indepUniformPairEnsemble n) (D n) := by
  have hbeq : (q₂ == q₁) = false := beq_eq_false_iff_ne.mpr hne.symm
  simp only [prfIdealGameOn, pairQueryDistinguisher, distinguishingGame_eq_bind,
    indepUniformPairEnsemble, runWith_norm, pmf_norm, cachedRandomFunctionOracle,
    cachedSamplerOracle, ↓reduceIte, memoize, List.lookup_nil, List.lookup_cons, hbeq,
    BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun u₁ hu₁ => ?_
  have hu₁len : u₁.length = n := BitString.length_of_mem_support_uniformList hu₁
  rw [List.take_of_length_le hu₁len.le]
  refine PMF.bind_congr_on_support _ _ _ fun u₂ hu₂ => ?_
  have hu₂len : u₂.length = n := BitString.length_of_mem_support_uniformList hu₂
  rw [List.take_of_length_le hu₂len.le]

/-- Evaluating a PRF `F` on two distinct fixed queries `q₁ ≠ q₂` under a uniform `n`-bit key yields
a pair computationally indistinguishable from two independent uniform `n`-bit keys. -/
private theorem pair_step_pseudorandom {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F) {q₁ q₂ : List Bool} (hne : q₁ ≠ q₂) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).map (fun k => encPair encBits encBits (F k q₁, F k q₂)))
      indepUniformPairEnsemble := by
  intro D hD
  have hsec := hF.secure (pairQueryDistinguisher q₁ q₂ D)
    (isOraclePPT_pairQueryDistinguisher q₁ q₂ hD)
  have hlen : ∀ k x, (F k x).length = k.length := fun k x => hF.length_eq k x rfl
  simpa only [eval_prfRealGameOn_pairQuery hlen, eval_prfIdealGameOn_pairQuery hne] using hsec

/-- Pairing an ensemble with an independent uniform `n`-bit word on the right preserves
computational indistinguishability. -/
private theorem ci_pair_right_uniform {X Y : ℕ → PMF (List Bool)}
    (h : ComputationallyIndistinguishable X Y) :
    ComputationallyIndistinguishable
      (fun n => (X n).bind fun x => (BitString.uniformList n).map fun u =>
        encPair encBits encBits (x, u))
      (fun n => (Y n).bind fun y => (BitString.uniformList n).map fun u =>
        encPair encBits encBits (y, u)) := by
  have hproc : IsPPT encBits (fun n x => do
      let u ← BitString.sampleList n
      return encPair encBits encBits (x, u)) := by
    ppt
  have hres := h.bind hproc
  have hrew (Z : ℕ → PMF (List Bool)) (n : ℕ) :
      (Z n).bind (fun x => ProbComp.eval (do
        let u ← BitString.sampleList n
        return encPair encBits encBits (x, u))) =
      (Z n).bind fun x => (BitString.uniformList n).map fun u =>
        encPair encBits encBits (x, u) := by
    simp only [pmf_norm, BitString.eval_sampleList, PMF.map, Function.comp_def]
  simpa only [hrew] using hres

/-- Pairing an independent uniform `n`-bit word on the left with an ensemble preserves
computational indistinguishability. -/
private theorem ci_pair_left_uniform {X Y : ℕ → PMF (List Bool)}
    (h : ComputationallyIndistinguishable X Y) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).bind fun u => (X n).map fun x =>
        encPair encBits encBits (u, x))
      (fun n => (BitString.uniformList n).bind fun u => (Y n).map fun y =>
        encPair encBits encBits (u, y)) := by
  have hproc : IsPPT encBits (fun n x => do
      let u ← BitString.sampleList n
      return encPair encBits encBits (u, x)) := by
    ppt
  have hres := h.bind hproc
  have hswap (Z : ℕ → PMF (List Bool)) (n : ℕ) :
      (Z n).bind (fun z => ProbComp.eval (do
        let u ← BitString.sampleList n
        return encPair encBits encBits (u, z))) =
      (BitString.uniformList n).bind fun u => (Z n).map fun z =>
        encPair encBits encBits (u, z) := by
    simp only [pmf_norm, BitString.eval_sampleList, PMF.map, Function.comp_def]
    exact PMF.bind_comm _ _ _
  simpa only [hswap] using hres

/-! ### Path Decomposition Helper -/

/-- Any two lists `p, q` with `¬ p <+: q` either satisfy `q <+: p` (strictly, so `p = q ++ a :: p'`)
or diverge at some first differing label (`p = c ++ a :: p'`, `q = c ++ b :: q'`, `a ≠ b`). -/
private theorem path_decomp_of_not_prefix {α : Type*} :
    ∀ {p q : List α}, ¬ p <+: q →
      (∃ a p', p = q ++ a :: p') ∨
      (∃ c a b p' q', a ≠ b ∧ p = c ++ a :: p' ∧ q = c ++ b :: q')
  | [], _, h => False.elim (h List.nil_prefix)
  | a :: p', [], _ => Or.inl ⟨a, p', rfl⟩
  | a :: p', b :: q', h => by
    classical
    by_cases hab : a = b
    · subst hab
      have hnp : ¬ p' <+: q' := fun hp => h (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      rcases path_decomp_of_not_prefix hnp with ⟨x, rest, rfl⟩ | ⟨c, x, y, r₁, r₂, hne, rfl, rfl⟩
      · exact Or.inl ⟨x, rest, rfl⟩
      · exact Or.inr ⟨a :: c, x, y, r₁, r₂, hne, rfl, rfl⟩
    · exact Or.inr ⟨[], a, b, p', q', hab, rfl, rfl⟩

/-- Two incomparable paths (`¬ p <+: q` and `¬ q <+: p`) diverge at a common prefix `c` with
distinct next labels `a ≠ b`. -/
private theorem path_diverge_of_incomparable {α : Type*} {p q : List α}
    (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) :
    ∃ c a b p' q', a ≠ b ∧ p = c ++ a :: p' ∧ q = c ++ b :: q' := by
  rcases path_decomp_of_not_prefix hpq with ⟨a, p', rfl⟩ | hdiv
  · exact False.elim (hqp (List.prefix_append q (a :: p')))
  · exact hdiv

/-! ### Incomparable Paths: Joint Pseudorandomness & `KeyDerivation.Secure` -/

/-- **Incomparable paths yield independent pseudorandom keys**: for any two bit-string paths
`p, q` that are neither a prefix of the other (`¬ p <+: q ∧ ¬ q <+: p`), the joint pair
`(k_p, k_q)` derived from a uniform root is computationally indistinguishable from two independent
uniform `n`-bit keys. -/
theorem deriveBitsPath_incomparable_indistinguishable_indep
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F)
    {p q : List (List Bool)} (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).map fun r =>
        encPair encBits encBits (deriveBitsPath F r p, deriveBitsPath F r q))
      indepUniformPairEnsemble := by
  obtain ⟨c, a, b, p', q', hab, rfl, rfl⟩ := path_diverge_of_incomparable hpq hqp
  -- Hop 1: replace `k_c = deriveBitsPath F r c` by uniform `u_c`.
  have h1 : ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).map fun r =>
        encPair encBits encBits (F (deriveBitsPath F r c) a, F (deriveBitsPath F r c) b))
      (fun n => (BitString.uniformList n).map fun u =>
        encPair encBits encBits (F u a, F u b)) := by
    have hstep := (deriveBitsPath_pseudorandom hF c).map
      (f := fun _ u => encPair encBits encBits (F u a, F u b))
      (by
        have ha : ComputableInPolyTime (fun p : ℕ × List Bool => F p.2 a)
            (encPair encUnary encBits) encBits :=
          hF.polyTime.comp ((ComputableInPolyTime.snd encUnary encBits).prod
            (ComputableInPolyTime.const a))
        have hb : ComputableInPolyTime (fun p : ℕ × List Bool => F p.2 b)
            (encPair encUnary encBits) encBits :=
          hF.polyTime.comp ((ComputableInPolyTime.snd encUnary encBits).prod
            (ComputableInPolyTime.const b))
        exact ComputableInPolyTime.of_enc_eq (ha.prod hb) fun _ => rfl)
    simpa only [PMF.map_comp, Function.comp_def] using hstep
  -- Hop 2: replace `(F u a, F u b)` by independent uniform `(u_a, u_b)`.
  have h12 : ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).map fun r =>
        encPair encBits encBits (F (deriveBitsPath F r c) a, F (deriveBitsPath F r c) b))
      indepUniformPairEnsemble :=
    h1.trans (pair_step_pseudorandom hF hab)
  -- Hop 3: apply deterministic poly-time suffix derivations `(x, y) ↦ (derive p' x, derive q' y)`.
  have hsuff : ComputableInPolyTime
      (fun w : ℕ × List Bool =>
        encPair encBits encBits (deriveBitsPath F (unframe w.2) p',
          deriveBitsPath F (dropFrame w.2) q'))
      (encPair encUnary encBits) encBits := by
    have hx : ComputableInPolyTime (fun w : ℕ × List Bool => deriveBitsPath F (unframe w.2) p')
        (encPair encUnary encBits) encBits :=
      (computableInPolyTime_deriveBitsPath hF.polyTime p').comp (by polytime)
    have hy : ComputableInPolyTime (fun w : ℕ × List Bool => deriveBitsPath F (dropFrame w.2) q')
        (encPair encUnary encBits) encBits :=
      (computableInPolyTime_deriveBitsPath hF.polyTime q').comp (by polytime)
    exact ComputableInPolyTime.of_enc_eq (hx.prod hy) fun _ => rfl
  have h3 := h12.map
    (f := fun _ w =>
      encPair encBits encBits (deriveBitsPath F (unframe w) p',
        deriveBitsPath F (dropFrame w) q'))
    hsuff
  have hlhs (n : ℕ) :
      ((BitString.uniformList n).map fun r =>
          encPair encBits encBits (F (deriveBitsPath F r c) a, F (deriveBitsPath F r c) b)).map
        (fun w => encPair encBits encBits
          (deriveBitsPath F (unframe w) p', deriveBitsPath F (dropFrame w) q')) =
      (BitString.uniformList n).map fun r =>
        encPair encBits encBits
          (deriveBitsPath F r (c ++ a :: p'), deriveBitsPath F r (c ++ b :: q')) := by
    rw [PMF.map_comp]
    congr 1
    funext r
    simp only [Function.comp_def, encPair_apply, encBits_apply, unframe_frame_append,
      dropFrame_frame_append, deriveBitsPath, derivePath_append, derivePath_cons]
  have hrhs (n : ℕ) :
      (indepUniformPairEnsemble n).map
        (fun w => encPair encBits encBits
          (deriveBitsPath F (unframe w) p', deriveBitsPath F (dropFrame w) q')) =
      ((BitString.uniformList n).map (fun u => deriveBitsPath F u p')).bind fun x =>
        ((BitString.uniformList n).map (fun v => deriveBitsPath F v q')).map fun y =>
          encPair encBits encBits (x, y) := by
    simp only [indepUniformPairEnsemble, PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def, encPair_apply, encBits_apply, unframe_frame_append,
      dropFrame_frame_append]
  rw [funext hlhs, funext hrhs] at h3
  -- Hop 4: replace left `deriveBitsPath F u p'` by uniform `u₁`, and right by `u₂`.
  have h4left : ComputationallyIndistinguishable
      (fun n => ((BitString.uniformList n).map (fun u => deriveBitsPath F u p')).bind fun x =>
        ((BitString.uniformList n).map (fun v => deriveBitsPath F v q')).map fun y =>
          encPair encBits encBits (x, y))
      (fun n => (BitString.uniformList n).bind fun u₁ =>
        ((BitString.uniformList n).map (fun v => deriveBitsPath F v q')).map fun y =>
          encPair encBits encBits (u₁, y)) := by
    have hproc : IsPPT encBits (fun n x => do
        let v ← BitString.sampleList n
        return encPair encBits encBits (x, deriveBitsPath F v q')) := by
      have hq' := computableInPolyTime_deriveBitsPath hF.polyTime q'
      ppt
    have hbind := (deriveBitsPath_pseudorandom hF p').bind hproc
    have heq (Z : ℕ → PMF (List Bool)) (n : ℕ) :
        (Z n).bind (fun x => ProbComp.eval (do
          let v ← BitString.sampleList n
          return encPair encBits encBits (x, deriveBitsPath F v q'))) =
        (Z n).bind fun x =>
          ((BitString.uniformList n).map (fun v => deriveBitsPath F v q')).map fun y =>
            encPair encBits encBits (x, y) := by
      simp only [pmf_norm, BitString.eval_sampleList, PMF.map, Function.comp_def]
    rw [funext (heq _), funext (heq _)] at hbind
    exact hbind
  have h4right : ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).bind fun u₁ =>
        ((BitString.uniformList n).map (fun v => deriveBitsPath F v q')).map fun y =>
          encPair encBits encBits (u₁, y))
      indepUniformPairEnsemble :=
    ci_pair_left_uniform (deriveBitsPath_pseudorandom hF q')
  exact (h3.trans h4left).trans h4right

private theorem not_map_prefix_of_not_prefix {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {p q : List α} (h : ¬ p <+: q) : ¬ p.map f <+: q.map f := by
  intro hpre
  obtain ⟨t, ht⟩ := hpre
  apply h
  refine ⟨q.drop p.length, ?_⟩
  have htake : (q.take p.length).map f = p.map f := by
    have h1 := congrArg (List.take p.length) ht
    rw [List.take_left' (by simp), ← List.map_take] at h1
    exact h1.symm
  have heq : q.take p.length = p := List.map_injective_iff.mpr hf htake
  calc
    p ++ q.drop p.length = q.take p.length ++ q.drop p.length := by rw [heq]
    _ = q := List.take_append_drop p.length q

/-- **Key-derivation security for incomparable `KeyLabel` paths**: when `¬ p <+: q` and `¬ q <+: p`,
the derived key `k_q` satisfies `Cslib.Crypto.KeyDerivation.Secure` given `k_p` — i.e., `(k_p, k_q)`
is computationally indistinguishable from `(k_p, u)` with an independent uniform `n`-bit key `u`. -/
theorem path_incomparable_keyDerivation_secure {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F)
    {p q : List KeyLabel} (hpq : ¬ p <+: q) (hqp : ¬ q <+: p) :
    KeyDerivation.Secure encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r p) (fun r => deriveLabelPath F r q) BitString.uniformList := by
  have hpq' := not_map_prefix_of_not_prefix KeyLabel.toBits_injective hpq
  have hqp' := not_map_prefix_of_not_prefix KeyLabel.toBits_injective hqp
  rw [KeyDerivation.secure_iff_computationallyIndistinguishable]
  have hreal : KeyDerivation.realEnsemble encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r p) (fun r => deriveLabelPath F r q) =
      fun n => (BitString.uniformList n).map fun r =>
        encPair encBits encBits
          (deriveBitsPath F r (p.map KeyLabel.toBits),
            deriveBitsPath F r (q.map KeyLabel.toBits)) := by
    funext n
    simp only [KeyDerivation.realEnsemble, PMF.map, pmf_norm, Function.comp_def,
      deriveLabelPath_eq_deriveBitsPath]
  have hideal : KeyDerivation.idealEnsemble encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r p) BitString.uniformList =
      fun n => ((BitString.uniformList n).map fun r =>
        deriveBitsPath F r (p.map KeyLabel.toBits)).bind fun x =>
          (BitString.uniformList n).map fun u => encPair encBits encBits (x, u) := by
    funext n
    simp only [KeyDerivation.idealEnsemble, pmf_norm, PMF.map, Function.comp_def,
      deriveLabelPath_eq_deriveBitsPath]
  rw [hreal, hideal]
  have hleft := deriveBitsPath_incomparable_indistinguishable_indep hF hpq' hqp'
  have hright := ci_pair_right_uniform (deriveBitsPath_pseudorandom hF (p.map KeyLabel.toBits))
  exact hleft.trans hright.symm

/-! ### Ancestor Unrecoverability via 2-Query PRF Reduction -/

/-- Two-query PRF distinguisher turning an ancestor-recovery grantee `A` (given
`deriveBitsPath F u (a :: pRest)`, attempting to recover `u`) into a PRF distinguisher for `F`:
query `z_a ← O(a)` and `z_b ← O(false :: a)`, run `y ← A n (deriveBitsPath F z_a pRest)`, and test
`F y (false :: a) == z_b`. -/
private def ancestorRecoveryDistinguisher (F : List Bool → List Bool → List Bool)
    (a : List Bool) (pRest : List (List Bool)) (A : GranteeAdversary) : OracleDistinguisher :=
  fun n _ => do
    let za ← List.take n <$> ProbOracleComp.query ((), a)
    let zb ← List.take n <$> ProbOracleComp.query ((), false :: a)
    let y ← ProbOracleComp.sample (A n (deriveBitsPath F za pRest))
    return (F y (false :: a) == zb)

private theorem isOraclePPT_ancestorRecoveryDistinguisher
    {F : List Bool → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encPair encBits encBits) encBits)
    (a : List Bool) (pRest : List (List Bool)) {A : GranteeAdversary} (hA : IsPPT encBits A) :
    IsOraclePPT encBool (ancestorRecoveryDistinguisher F a pRest A) := by
  have hpRest := computableInPolyTime_deriveBitsPath hF pRest
  unfold ancestorRecoveryDistinguisher
  ppt

private theorem succProbability_direct_ancestor_le_prfReal
    {F : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, (F k x).length = k.length) (a : List Bool) (pRest : List (List Bool))
    (A : GranteeAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval (do
        let u ← BitString.sampleList n
        let y ← A n (deriveBitsPath F u (a :: pRest))
        return (y == u))) ≤
      Game.succProbability (ProbComp.eval
        (prfRealGameOn (fun _ _ => true) F (ancestorRecoveryDistinguisher F a pRest A) n)) := by
  apply Game.succProbability_mono
  simp only [prfRealGameOn, ancestorRecoveryDistinguisher, runWith_norm, pmf_norm,
    BitString.eval_sampleList, prfOracleOn, ↓reduceIte, deriveBitsPath, derivePath_cons]
  refine PMF.bind_apply_mono_on_support _ _ fun u hu => ?_
  have hulen : u.length = n := BitString.length_of_mem_support_uniformList hu
  rw [List.take_of_length_le ((hlen u a).trans hulen).le,
    List.take_of_length_le ((hlen u (false :: a)).trans hulen).le]
  refine PMF.bind_apply_mono_on_support _ _ fun y _ => ?_
  by_cases hyu : y = u
  · subst hyu
    simp
  · simp [beq_eq_false_iff_ne.mpr hyu]

private theorem eval_uniformList_beq_true_le (n : ℕ) (w : List Bool) :
    ((BitString.uniformList n).bind fun z => PMF.pure (w == z)) true ≤ (1 : ENNReal) / 2 ^ n := by
  have hmap : ((BitString.uniformList n).bind fun z => PMF.pure (w == z)) true =
      BitString.uniformList n w := by
    rw [PMF.bind_apply]
    have htsum : (∑' z : List Bool, BitString.uniformList n z * (PMF.pure (w == z)) true) =
        BitString.uniformList n w * (PMF.pure (w == w)) true := by
      refine tsum_eq_single w fun z hz => ?_
      have hbf : (w == z) = false := beq_eq_false_iff_ne.mpr hz.symm
      simp [hbf]
    rw [htsum]
    simp
  rw [hmap]
  exact BitString.uniformList_apply_le n w

private theorem succProbability_prfIdeal_ancestor_le
    (F : List Bool → List Bool → List Bool) (a : List Bool) (pRest : List (List Bool))
    (A : GranteeAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval
        (prfIdealGameOn (fun _ _ => true) id (ancestorRecoveryDistinguisher F a pRest A) n)) ≤
      (1 : ℝ≥0) / 2 ^ n := by
  have hne : (false :: a) ≠ a := fun h => by
    have := congrArg List.length h
    simp only [List.length_cons] at this
    omega
  have hbeq : ((false :: a) == a) = false := beq_eq_false_iff_ne.mpr hne
  have henn : ProbComp.eval
      (prfIdealGameOn (fun _ _ => true) id (ancestorRecoveryDistinguisher F a pRest A) n) true ≤
      (1 : ENNReal) / 2 ^ n := by
    simp only [prfIdealGameOn, ancestorRecoveryDistinguisher, runWith_norm, pmf_norm,
      cachedRandomFunctionOracle, cachedSamplerOracle, ↓reduceIte, memoize, List.lookup_nil,
      List.lookup_cons, hbeq, BitString.eval_sampleList]
    rw [PMF.bind_apply]
    have hbound : ∀ za : List Bool,
        ((BitString.uniformList n).bind fun zb =>
          (ProbComp.eval (A n (deriveBitsPath F (List.take n za) pRest))).bind fun y =>
            PMF.pure (F y (false :: a) == List.take n zb)) true ≤ (1 : ENNReal) / 2 ^ n := by
      intro za
      rw [PMF.bind_comm, PMF.bind_apply]
      calc
        ∑' y, ProbComp.eval (A n (deriveBitsPath F (List.take n za) pRest)) y *
            ((BitString.uniformList n).bind fun zb =>
              PMF.pure (F y (false :: a) == List.take n zb)) true
            ≤ ∑' y, ProbComp.eval (A n (deriveBitsPath F (List.take n za) pRest)) y *
                ((1 : ENNReal) / 2 ^ n) := by
              refine tsum_le_tsum fun y => mul_le_mul_right ?_ _
              have htake : ((BitString.uniformList n).bind fun zb =>
                  PMF.pure (F y (false :: a) == List.take n zb)) =
                  (BitString.uniformList n).bind fun zb =>
                    PMF.pure (F y (false :: a) == zb) := by
                refine PMF.bind_congr_on_support _ _ _ fun zb hzb => ?_
                rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hzb).le]
              rw [htake]
              exact eval_uniformList_beq_true_le n (F y (false :: a))
        _ = (∑' y, ProbComp.eval (A n (deriveBitsPath F (List.take n za) pRest)) y) *
              ((1 : ENNReal) / 2 ^ n) := ENNReal.tsum_mul_right
        _ = (1 : ENNReal) / 2 ^ n := by rw [PMF.tsum_coe, one_mul]
    calc
      ∑' za, BitString.uniformList n za *
          ((BitString.uniformList n).bind fun zb =>
            (ProbComp.eval (A n (deriveBitsPath F (List.take n za) pRest))).bind fun y =>
              PMF.pure (F y (false :: a) == List.take n zb)) true
          ≤ ∑' za, BitString.uniformList n za * ((1 : ENNReal) / 2 ^ n) :=
            tsum_le_tsum fun za => mul_le_mul_right (hbound za) _
      _ = (∑' za, BitString.uniformList n za) * ((1 : ENNReal) / 2 ^ n) := ENNReal.tsum_mul_right
      _ = (1 : ENNReal) / 2 ^ n := by rw [PMF.tsum_coe, one_mul]
  have htop : ((1 : ENNReal) / 2 ^ n) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero n (by norm_num))
  have hle := ENNReal.toNNReal_mono htop henn
  simpa only [Game.succProbability, ENNReal.toNNReal_div, ENNReal.toNNReal_one,
    ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat] using hle

/-- **Ancestor unrecoverability**: if `targetPath` is a strict prefix of `givenPath`
(`givenPath = targetPath ++ a :: pRest`), no uniform strict PPT grantee given `k_given` can recover
`k_target` with non-negligible probability. -/
theorem bitsPath_ancestor_unrecoverable {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F)
    (targetPath : List (List Bool)) (a : List Bool) (pRest : List (List Bool))
    (grantee : GranteeAdversary) (hgrantee : IsPPT encBits grantee) :
    Negligible fun n => Game.succProbability
      (ProbComp.eval (bitsKeyRecoveryGame F (targetPath ++ a :: pRest) targetPath grantee n)) := by
  let test : Distinguisher := fun n x => do
    let y ← grantee n (deriveBitsPath F x (a :: pRest))
    return (y == x)
  have htest : IsPPT encBool test := by
    have haRest := computableInPolyTime_deriveBitsPath hF.polyTime (a :: pRest)
    unfold test
    ppt
  have hhop : Negligible fun n => Game.advantage
      (ProbComp.eval (bitsKeyRecoveryGame F (targetPath ++ a :: pRest) targetPath grantee n))
      (ProbComp.eval (do
        let u ← BitString.sampleList n
        let y ← grantee n (deriveBitsPath F u (a :: pRest))
        return (y == u))) := by
    have hci := (deriveBitsPath_pseudorandom hF targetPath) test htest
    have hlhs (n : ℕ) : distinguishingGame
        ((BitString.uniformList n).map fun r => deriveBitsPath F r targetPath) (test n) =
        ProbComp.eval (bitsKeyRecoveryGame F (targetPath ++ a :: pRest) targetPath grantee n) := by
      simp only [distinguishingGame_eq_bind, bitsKeyRecoveryGame, test, pmf_norm,
        BitString.eval_sampleList, deriveBitsPath, derivePath_append]
    have hrhs (n : ℕ) : distinguishingGame (BitString.uniformList n) (test n) =
        ProbComp.eval (do
          let u ← BitString.sampleList n
          let y ← grantee n (deriveBitsPath F u (a :: pRest))
          return (y == u)) := by
      simp only [distinguishingGame_eq_bind, test, pmf_norm, BitString.eval_sampleList]
    simpa only [hlhs, hrhs] using hci
  have hprf := hF.secure (ancestorRecoveryDistinguisher F a pRest grantee)
    (isOraclePPT_ancestorRecoveryDistinguisher hF.polyTime a pRest hgrantee)
  have hlen : ∀ k x, (F k x).length = k.length := fun k x => hF.length_eq k x rfl
  refine negligible_of_le ((hhop.add hprf).add negligible_one_div_two_pow) fun n => ?_
  have htri₁ :
      Game.succProbability
          (ProbComp.eval (bitsKeyRecoveryGame F (targetPath ++ a :: pRest) targetPath grantee n)) ≤
        Game.advantage
          (ProbComp.eval (bitsKeyRecoveryGame F (targetPath ++ a :: pRest) targetPath grantee n))
          (ProbComp.eval (do
            let u ← BitString.sampleList n
            let y ← grantee n (deriveBitsPath F u (a :: pRest))
            return (y == u))) +
        Game.succProbability (ProbComp.eval (do
          let u ← BitString.sampleList n
          let y ← grantee n (deriveBitsPath F u (a :: pRest))
          return (y == u))) := by
    simpa only [Game.advantage_pure_false] using
      Game.advantage_triangle
        (ProbComp.eval (bitsKeyRecoveryGame F (targetPath ++ a :: pRest) targetPath grantee n))
        (ProbComp.eval (do
          let u ← BitString.sampleList n
          let y ← grantee n (deriveBitsPath F u (a :: pRest))
          return (y == u)))
        (PMF.pure false)
  have htri₂ :
      Game.succProbability (ProbComp.eval
          (prfRealGameOn (fun _ _ => true) F (ancestorRecoveryDistinguisher F a pRest grantee) n)) ≤
        Game.advantage
          (ProbComp.eval
            (prfRealGameOn (fun _ _ => true) F (ancestorRecoveryDistinguisher F a pRest grantee) n))
          (ProbComp.eval
            (prfIdealGameOn (fun _ _ => true) id
              (ancestorRecoveryDistinguisher F a pRest grantee) n)) +
        Game.succProbability (ProbComp.eval
          (prfIdealGameOn (fun _ _ => true) id
            (ancestorRecoveryDistinguisher F a pRest grantee) n)) := by
    simpa only [Game.advantage_pure_false] using
      Game.advantage_triangle
        (ProbComp.eval
          (prfRealGameOn (fun _ _ => true) F (ancestorRecoveryDistinguisher F a pRest grantee) n))
        (ProbComp.eval
          (prfIdealGameOn (fun _ _ => true) id (ancestorRecoveryDistinguisher F a pRest grantee) n))
        (PMF.pure false)
  have hstep1 := succProbability_direct_ancestor_le_prfReal hlen a pRest grantee n
  have hstep2 := succProbability_prfIdeal_ancestor_le F a pRest grantee n
  calc
    Game.succProbability
        (ProbComp.eval (bitsKeyRecoveryGame F (targetPath ++ a :: pRest) targetPath grantee n))
        ≤ Game.advantage
            (ProbComp.eval (bitsKeyRecoveryGame F (targetPath ++ a :: pRest) targetPath grantee n))
            (ProbComp.eval (do
              let u ← BitString.sampleList n
              let y ← grantee n (deriveBitsPath F u (a :: pRest))
              return (y == u))) +
          Game.succProbability (ProbComp.eval (do
            let u ← BitString.sampleList n
            let y ← grantee n (deriveBitsPath F u (a :: pRest))
            return (y == u))) := htri₁
    _ ≤ Game.advantage
            (ProbComp.eval (bitsKeyRecoveryGame F (targetPath ++ a :: pRest) targetPath grantee n))
            (ProbComp.eval (do
              let u ← BitString.sampleList n
              let y ← grantee n (deriveBitsPath F u (a :: pRest))
              return (y == u))) +
          (Game.advantage
            (ProbComp.eval
              (prfRealGameOn (fun _ _ => true) F
                (ancestorRecoveryDistinguisher F a pRest grantee) n))
            (ProbComp.eval
              (prfIdealGameOn (fun _ _ => true) id
                (ancestorRecoveryDistinguisher F a pRest grantee) n)) +
            ((1 : ℝ≥0) / 2 ^ n)) := by
          gcongr
          exact hstep1.trans (htri₂.trans (add_le_add_right hstep2 _))
    _ = _ := (add_assoc _ _ _).symm

/-- **Unified DAG Delegation Containment**: for ANY two Safecloud label paths `givenPath` and
`targetPath` such that `givenPath` is NOT a prefix of `targetPath`, no uniform strict PPT grantee
holding `k_given` can compute `k_target` with non-negligible probability. -/
theorem path_delegation_containment {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F)
    {givenPath targetPath : List KeyLabel} (hnot : ¬ givenPath <+: targetPath)
    (grantee : GranteeAdversary) (hgrantee : IsPPT encBits grantee) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (keyRecoveryGame F givenPath targetPath grantee n)) := by
  have heq_game (n : ℕ) :
      keyRecoveryGame F givenPath targetPath grantee n =
        bitsKeyRecoveryGame F (givenPath.map KeyLabel.toBits)
          (targetPath.map KeyLabel.toBits) grantee n := by
    simp only [keyRecoveryGame, bitsKeyRecoveryGame, deriveLabelPath_eq_deriveBitsPath]
  simp_rw [heq_game]
  by_cases hrev : targetPath <+: givenPath
  · obtain ⟨suffix, hsuf⟩ := hrev
    cases suffix with
    | nil =>
      rw [List.append_nil] at hsuf
      exact False.elim (hnot (hsuf ▸ List.prefix_refl _))
    | cons a rest =>
      rw [← hsuf, List.map_append, List.map_cons]
      exact bitsPath_ancestor_unrecoverable hF (targetPath.map KeyLabel.toBits) a.toBits
        (rest.map KeyLabel.toBits) grantee hgrantee
  · have hkd := path_incomparable_keyDerivation_secure hF hnot hrev
    let D : KeyDerivation.Distinguisher (List Bool) (List Bool) := fun n x z => do
      let guess ← grantee n x
      return (guess == z)
    have hD : D.IsPPT encBits encBits := by
      unfold KeyDerivation.Distinguisher.IsPPT D
      ppt
    have hsec := hkd.negligible hD
    have hreal (n : ℕ) :
        KeyDerivation.realOutput (BitString.uniformList n)
          (fun r => deriveLabelPath F r givenPath) (fun r => deriveLabelPath F r targetPath)
          (fun x z => ProbComp.eval (D n x z)) =
        ProbComp.eval (bitsKeyRecoveryGame F (givenPath.map KeyLabel.toBits)
          (targetPath.map KeyLabel.toBits) grantee n) := by
      simp only [KeyDerivation.realOutput, bitsKeyRecoveryGame, D, pmf_norm,
        BitString.eval_sampleList, deriveLabelPath_eq_deriveBitsPath]
    have hideal_le (n : ℕ) :
        Game.succProbability (KeyDerivation.idealOutput (BitString.uniformList n)
          (fun r => deriveLabelPath F r givenPath) (BitString.uniformList n)
          (fun x z => ProbComp.eval (D n x z))) ≤ (1 : ℝ≥0) / 2 ^ n := by
      have henn : KeyDerivation.idealOutput (BitString.uniformList n)
          (fun r => deriveLabelPath F r givenPath) (BitString.uniformList n)
          (fun x z => ProbComp.eval (D n x z)) true ≤ (1 : ENNReal) / 2 ^ n := by
        simp only [KeyDerivation.idealOutput, D, pmf_norm]
        rw [PMF.bind_apply]
        calc
          ∑' r, BitString.uniformList n r *
              ((BitString.uniformList n).bind fun z =>
                (ProbComp.eval (grantee n (deriveLabelPath F r givenPath))).bind fun guess =>
                  PMF.pure (guess == z)) true
              ≤ ∑' r, BitString.uniformList n r * ((1 : ENNReal) / 2 ^ n) := by
                refine tsum_le_tsum fun r => mul_le_mul_right ?_ _
                rw [PMF.bind_comm, PMF.bind_apply]
                calc
                  ∑' guess, ProbComp.eval (grantee n (deriveLabelPath F r givenPath)) guess *
                      ((BitString.uniformList n).bind fun z => PMF.pure (guess == z)) true
                      ≤ ∑' guess, ProbComp.eval (grantee n (deriveLabelPath F r givenPath)) guess *
                          ((1 : ENNReal) / 2 ^ n) :=
                        tsum_le_tsum fun guess =>
                          mul_le_mul_right (eval_uniformList_beq_true_le n guess) _
                  _ = (∑' guess, ProbComp.eval (grantee n (deriveLabelPath F r givenPath)) guess) *
                        ((1 : ENNReal) / 2 ^ n) := ENNReal.tsum_mul_right
                  _ = (1 : ENNReal) / 2 ^ n := by rw [PMF.tsum_coe, one_mul]
          _ = (∑' r, BitString.uniformList n r) * ((1 : ENNReal) / 2 ^ n) := ENNReal.tsum_mul_right
          _ = (1 : ENNReal) / 2 ^ n := by rw [PMF.tsum_coe, one_mul]
      have htop : ((1 : ENNReal) / 2 ^ n) ≠ ⊤ :=
        ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero n (by norm_num))
      simpa only [Game.succProbability, ENNReal.toNNReal_div, ENNReal.toNNReal_one,
        ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat] using ENNReal.toNNReal_mono htop henn
    refine negligible_of_le (hsec.add negligible_one_div_two_pow) fun n => ?_
    have htri :
        Game.succProbability (ProbComp.eval (bitsKeyRecoveryGame F
            (givenPath.map KeyLabel.toBits) (targetPath.map KeyLabel.toBits) grantee n)) ≤
          KeyDerivation.advantage (BitString.uniformList n)
            (fun r => deriveLabelPath F r givenPath) (fun r => deriveLabelPath F r targetPath)
            (BitString.uniformList n) (fun x z => ProbComp.eval (D n x z)) +
          Game.succProbability (KeyDerivation.idealOutput (BitString.uniformList n)
            (fun r => deriveLabelPath F r givenPath) (BitString.uniformList n)
            (fun x z => ProbComp.eval (D n x z))) := by
      rw [← hreal n, KeyDerivation.advantage]
      simpa only [Game.advantage_pure_false] using
        Game.advantage_triangle
          (KeyDerivation.realOutput (BitString.uniformList n)
            (fun r => deriveLabelPath F r givenPath) (fun r => deriveLabelPath F r targetPath)
            (fun x z => ProbComp.eval (D n x z)))
          (KeyDerivation.idealOutput (BitString.uniformList n)
            (fun r => deriveLabelPath F r givenPath) (BitString.uniformList n)
            (fun x z => ProbComp.eval (D n x z)))
          (PMF.pure false)
    exact htri.trans (add_le_add_right (hideal_le n) _)

/-! ### Theorem 2: Delegation Containment (`thm:contain`, `main.tex:328-348`) -/

private theorem range_ne_of_mem_not_mem {S E S' E' i' : ℕ}
    (hmem : S' ≤ i' ∧ i' < E') (hnot : ¬ (S ≤ i' ∧ i' < E)) :
    (S, E) ≠ (S', E') := by
  intro heq
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  exact hnot hmem

/-- **Theorem 2 (Delegation containment, `main.tex:328-348`):**
Model `derive` as a pseudo-random function `F` keyed by its seed. Given the subtree key
`k^{sub}_{[S,E)}` (`subtreePath S E`), a uniform strict PPT grantee gains only negligible advantage
in computing:
1. any chunk key `k_{i'}` for `i' ∉ [S, E)` belonging to another range `[S', E')` covering `i'`,
2. the subtree key of any sibling track `trackName`,
3. the encryption root `e`, the file root `r`, or the access root `a`. -/
theorem delegation_containment {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F)
    (S E : ℕ) (grantee : GranteeAdversary) (hgrantee : IsPPT encBits grantee) :
    (∀ (S' E' i' : ℕ), S' ≤ i' → i' < E' → ¬ (S ≤ i' ∧ i' < E) →
      Negligible fun n => Game.succProbability
        (ProbComp.eval (keyRecoveryGame F (subtreePath S E) (chunkKeyPath S' E' i') grantee n))) ∧
    (∀ (trackName : List Byte),
      Negligible fun n => Game.succProbability
        (ProbComp.eval (keyRecoveryGame F (subtreePath S E) (trackPath trackName) grantee n))) ∧
    (Negligible fun n => Game.succProbability
      (ProbComp.eval (keyRecoveryGame F (subtreePath S E) encRootPath grantee n))) ∧
    (Negligible fun n => Game.succProbability
      (ProbComp.eval (keyRecoveryGame F (subtreePath S E) fileRootPath grantee n))) ∧
    (Negligible fun n => Game.succProbability
      (ProbComp.eval (keyRecoveryGame F (subtreePath S E) accessRootPath grantee n))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S' E' i' hS' hE' hnot
    exact path_delegation_containment hF
      (not_subtreePath_prefix_chunkKeyPath (range_ne_of_mem_not_mem ⟨hS', hE'⟩ hnot))
      grantee hgrantee
  · intro trackName
    exact path_delegation_containment hF (not_subtreePath_prefix_trackPath S E trackName)
      grantee hgrantee
  · exact path_delegation_containment hF (not_subtreePath_prefix_encRootPath S E)
      grantee hgrantee
  · exact path_delegation_containment hF (not_subtreePath_prefix_fileRootPath S E)
      grantee hgrantee
  · exact path_delegation_containment hF (not_subtreePath_prefix_accessRootPath S E)
      grantee hgrantee

/-- Track-qualified form of **Theorem 2 (`thm:contain`)**: given a track-scoped subtree key
`k^{sub}_{τ,[S,E)}` (`trackSubtreePath τ S E`), no uniform strict PPT grantee can compute (i) any
chunk key outside `[S, E)` in another range `[S', E')`, (ii) any sibling track `τ' ≠ τ`'s track key
or segment subtree key, or (iii) the track root `k^{track}_τ`, encryption root `e`, or file root
`r`. -/
theorem delegation_containment_track {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F)
    (trackName : List Byte) (S E : ℕ)
    (grantee : GranteeAdversary) (hgrantee : IsPPT encBits grantee) :
    (∀ (S' E' i' : ℕ), S' ≤ i' → i' < E' → ¬ (S ≤ i' ∧ i' < E) →
      Negligible fun n => Game.succProbability
        (ProbComp.eval (keyRecoveryGame F (trackSubtreePath trackName S E)
          (trackChunkKeyPath trackName S' E' i') grantee n))) ∧
    (∀ (otherTrack : List Byte), otherTrack ≠ trackName →
      (Negligible fun n => Game.succProbability
        (ProbComp.eval (keyRecoveryGame F (trackSubtreePath trackName S E)
          (trackPath otherTrack) grantee n))) ∧
      (∀ (S' E' : ℕ), Negligible fun n => Game.succProbability
        (ProbComp.eval (keyRecoveryGame F (trackSubtreePath trackName S E)
          (trackSubtreePath otherTrack S' E') grantee n)))) ∧
    (Negligible fun n => Game.succProbability
      (ProbComp.eval (keyRecoveryGame F (trackSubtreePath trackName S E)
        (trackPath trackName) grantee n))) ∧
    (Negligible fun n => Game.succProbability
      (ProbComp.eval (keyRecoveryGame F (trackSubtreePath trackName S E)
        encRootPath grantee n))) ∧
    (Negligible fun n => Game.succProbability
      (ProbComp.eval (keyRecoveryGame F (trackSubtreePath trackName S E)
        fileRootPath grantee n))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S' E' i' hS' hE' hnot
    exact path_delegation_containment hF
      (not_trackSubtreePath_prefix_trackChunkKeyPath trackName
        (range_ne_of_mem_not_mem ⟨hS', hE'⟩ hnot))
      grantee hgrantee
  · intro otherTrack hne
    exact ⟨path_delegation_containment hF
        (not_trackSubtreePath_prefix_other_trackPath hne S E) grantee hgrantee,
      fun S' E' => path_delegation_containment hF
        (not_trackSubtreePath_prefix_other_trackSubtreePath hne S E S' E') grantee hgrantee⟩
  · exact path_delegation_containment hF (not_trackSubtreePath_prefix_trackPath trackName S E)
      grantee hgrantee
  · exact path_delegation_containment hF (not_trackSubtreePath_prefix_encRootPath trackName S E)
      grantee hgrantee
  · exact path_delegation_containment hF (not_trackSubtreePath_prefix_fileRootPath trackName S E)
      grantee hgrantee

/-! ### Corollary 1: Independent Track and Segment Unlocking (`cor:independent`) -/

/-- **Corollary 1a (Independent track unlocking, `main.tex:350-356`):**
Granting the subtree key of track `track₁` leaks no key material for any other track
`track₂ ≠ track₁`: the other track's subtree key, segment keys, and chunk keys/IVs are
computationally indistinguishable from fresh independent uniform keys given `k^{track}_{track₁}`
(`Cslib.Crypto.KeyDerivation.Secure`). -/
theorem independent_track_unlocking {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F)
    {track₁ track₂ : List Byte} (hne : track₁ ≠ track₂) (S₂ E₂ i₂ : ℕ) :
    KeyDerivation.Secure encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r (trackPath track₁))
      (fun r => deriveLabelPath F r (trackPath track₂)) BitString.uniformList ∧
    KeyDerivation.Secure encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r (trackPath track₁))
      (fun r => deriveLabelPath F r (trackSubtreePath track₂ S₂ E₂)) BitString.uniformList ∧
    KeyDerivation.Secure encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r (trackPath track₁))
      (fun r => deriveLabelPath F r (trackChunkKeyPath track₂ S₂ E₂ i₂)) BitString.uniformList ∧
    KeyDerivation.Secure encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r (trackPath track₁))
      (fun r => deriveLabelPath F r (trackChunkIVPath track₂ S₂ E₂ i₂)) BitString.uniformList :=
  ⟨path_incomparable_keyDerivation_secure hF
      (not_trackPath_prefix_trackPath hne) (not_trackPath_prefix_trackPath hne.symm),
    path_incomparable_keyDerivation_secure hF
      (not_trackPath_prefix_trackSubtreePath hne S₂ E₂)
      (not_trackSubtreePath_prefix_other_trackPath hne S₂ E₂),
    path_incomparable_keyDerivation_secure hF
      (not_trackPath_prefix_trackChunkKeyPath hne S₂ E₂ i₂)
      (not_trackChunkKeyPath_prefix_trackPath track₁ track₂ S₂ E₂ i₂),
    path_incomparable_keyDerivation_secure hF
      (not_trackPath_prefix_trackChunkIVPath hne S₂ E₂ i₂)
      (not_trackChunkIVPath_prefix_trackPath track₁ track₂ S₂ E₂ i₂)⟩

/-- **Corollary 1b (Independent segment unlocking, `main.tex:350-356`):**
Granting the subtree key for segment range `[S₁, E₁)` leaks no key material for any chunk
`i₂ ∉ [S₁, E₁)` belonging to another segment range `[S₂, E₂)`: both the chunk key `k_{i₂}` and
IV `v_{i₂}` (as well as the sibling subtree key `k^{sub}_{[S₂,E₂)}`) satisfy
`Cslib.Crypto.KeyDerivation.Secure` given `k^{sub}_{[S₁,E₁)}`. -/
theorem independent_segment_unlocking {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F)
    {S₁ E₁ S₂ E₂ i₂ : ℕ} (hmem : S₂ ≤ i₂ ∧ i₂ < E₂) (hnot : ¬ (S₁ ≤ i₂ ∧ i₂ < E₁)) :
    KeyDerivation.Secure encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r (subtreePath S₁ E₁))
      (fun r => deriveLabelPath F r (subtreePath S₂ E₂)) BitString.uniformList ∧
    KeyDerivation.Secure encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r (subtreePath S₁ E₁))
      (fun r => deriveLabelPath F r (chunkKeyPath S₂ E₂ i₂)) BitString.uniformList ∧
    KeyDerivation.Secure encBits encBits BitString.uniformList
      (fun r => deriveLabelPath F r (subtreePath S₁ E₁))
      (fun r => deriveLabelPath F r (chunkIVPath S₂ E₂ i₂)) BitString.uniformList := by
  have hne := range_ne_of_mem_not_mem hmem hnot
  exact ⟨path_incomparable_keyDerivation_secure hF
      (not_subtreePath_prefix_subtreePath hne) (not_subtreePath_prefix_subtreePath hne.symm),
    path_incomparable_keyDerivation_secure hF
      (not_subtreePath_prefix_chunkKeyPath hne)
      (not_chunkKeyPath_prefix_subtreePath S₁ E₁ S₂ E₂ i₂),
    path_incomparable_keyDerivation_secure hF
      (not_subtreePath_prefix_chunkIVPath hne)
      (not_chunkIVPath_prefix_subtreePath S₁ E₁ S₂ E₂ i₂)⟩

/-! ### Owner-Scoped Convergence: Cross-Owner Key Independence (`main.tex:391-395`) -/

/-- **Cross-owner key independence (`main.tex:391-395`)**: two distinct owners holding independent
uniform roots `r₁, r₂ ← {0,1}ⁿ` derive chunk keys at the exact same range `[S, E)` and index `i`
whose joint distribution is computationally indistinguishable from two independent uniform `n`-bit
keys, preventing cross-owner confirmation attacks. -/
theorem distinct_owners_chunk_keys_indistinguishable {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOn (fun _ _ => true) id F) (S E i : ℕ) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList n).bind fun r₁ =>
        (BitString.uniformList n).map fun r₂ =>
          encPair encBits encBits
            (deriveLabelPath F r₁ (chunkKeyPath S E i),
              deriveLabelPath F r₂ (chunkKeyPath S E i)))
      indepUniformPairEnsemble := by
  let p := (chunkKeyPath S E i).map KeyLabel.toBits
  have hp := deriveBitsPath_pseudorandom hF p
  have hproc : IsPPT encBits (fun n x => do
      let r₂ ← BitString.sampleList n
      return encPair encBits encBits (x, deriveBitsPath F r₂ p)) := by
    have hpPoly := computableInPolyTime_deriveBitsPath hF.polyTime p
    ppt
  have h1 := hp.bind hproc
  have hlhs (n : ℕ) :
      ((BitString.uniformList n).map fun r₁ => deriveBitsPath F r₁ p).bind (fun x =>
        ProbComp.eval (do
          let r₂ ← BitString.sampleList n
          return encPair encBits encBits (x, deriveBitsPath F r₂ p))) =
      (BitString.uniformList n).bind fun r₁ =>
        (BitString.uniformList n).map fun r₂ =>
          encPair encBits encBits
            (deriveLabelPath F r₁ (chunkKeyPath S E i),
              deriveLabelPath F r₂ (chunkKeyPath S E i)) := by
    simp only [pmf_norm, BitString.eval_sampleList, PMF.map, Function.comp_def, p,
      deriveLabelPath_eq_deriveBitsPath]
  have hmid (n : ℕ) :
      (BitString.uniformList n).bind (fun u₁ =>
        ProbComp.eval (do
          let r₂ ← BitString.sampleList n
          return encPair encBits encBits (u₁, deriveBitsPath F r₂ p))) =
      (BitString.uniformList n).bind fun u₁ =>
        ((BitString.uniformList n).map fun r₂ => deriveBitsPath F r₂ p).map fun y =>
          encPair encBits encBits (u₁, y) := by
    simp only [pmf_norm, BitString.eval_sampleList, PMF.map, Function.comp_def]
  rw [funext hlhs, funext hmid] at h1
  exact h1.trans (ci_pair_left_uniform hp)

end Papers.arxiv_2606_09870
