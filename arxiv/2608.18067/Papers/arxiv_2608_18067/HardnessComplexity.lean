module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Overman, "Planning Against Learning
   in Rank-1 Games", arXiv:2608.18067, https://arxiv.org/abs/2608.18067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.GameTheory.Bimatrix.FNP
public import Papers.arxiv_2608_18067.HardnessGadget

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness and Inapproximability for Rank-One Games

Formalizes the complexity-theoretic main results of Section 5 of William Overman,
*"Planning Against Learning in Rank-1 Games"* (`arXiv:2608.18067`), against `CslibFrontier`'s
multi-tape Turing-machine complexity classes (`P`, `NP`, `ComputableInPolyTime`),
`Cslib.Complexity.Clique_npComplete`, and `Cslib.GameTheory.BimatrixCode`:

- **Theorem `thm:hardness` (Constant-additive hardness)** (`main.tex:340-350, 587-612`):
  unless `P = NP`, no polynomial-time algorithm approximates `R*_cont(0, 1, A, B)` (nor the
  constant-strategy optimum) within additive error `1 / 10` on all rational rank-one games
  with `η = 1`, where the constructed instances have `m = 4 M ≤ 2 n²` learner actions.
- **Corollary `cor:bounded-hardness` (Hardness with bounded payoffs & no FPTAS)**
  (`main.tex:659-673`): unless `P = NP`, additive-`1 / 10` approximation remains NP-hard for
  rational rank-one games with entries in `[0, 1]`, `η = 1`, and polynomially bounded horizon
  `T = 40000 M n⁴ + 2`, and the bounded-payoff problem admits no FPTAS (neither for general
  nor for constant strategies).
-/

public section

open Finset Matrix Set
open Cslib.Complexity Cslib.GameTheory Turing.MultiTapeTM

namespace Papers.arxiv_2608_18067

section ComplexityDefs

/-- `P = NP` across all encoded decision problems (`Cslib.Complexity.NPComplete.mem_P_iff`). -/
def PEqualsNP : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc

/-- A well-formed rational bimatrix game with `rank (A + B) = 1`. -/
def IsRankOneBimatrixCode (c : BimatrixCode) : Prop :=
  c.WellFormed ∧ gameRank c.toGame.A c.toGame.B = 1

/-- A well-formed rational rank-one game paired with a polynomially bounded positive horizon
`0 < T ≤ 10000 m n⁴ + 2` and all payoff entries in `[0, 1]` (`cor:bounded-hardness`,
`main.tex:661-668`). -/
def IsBoundedRankOneInstance (p : BimatrixCode × ℚ) : Prop :=
  IsRankOneBimatrixCode p.1 ∧ 0 < p.2 ∧
    p.2 ≤ 10000 * (p.1.cols : ℚ) * (p.1.rows : ℚ) ^ 4 + 2 ∧
    (∀ i j, 0 ≤ p.1.toGame.A i j ∧ p.1.toGame.A i j ≤ 1) ∧
    (∀ i j, 0 ≤ p.1.toGame.B i j ∧ p.1.toGame.B i j ≤ 1)

/-- Characterization of `PEqualsNP`. -/
theorem pEqualsNP_iff :
    PEqualsNP ↔ ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc :=
  Iff.rfl

/-- Characterization of `IsRankOneBimatrixCode`. -/
theorem isRankOneBimatrixCode_iff {c : BimatrixCode} :
    IsRankOneBimatrixCode c ↔ c.WellFormed ∧ gameRank c.toGame.A c.toGame.B = 1 :=
  Iff.rfl

/-- Characterization of `IsBoundedRankOneInstance`. -/
theorem isBoundedRankOneInstance_iff {p : BimatrixCode × ℚ} :
    IsBoundedRankOneInstance p ↔
      IsRankOneBimatrixCode p.1 ∧ 0 < p.2 ∧
        p.2 ≤ 10000 * (p.1.cols : ℚ) * (p.1.rows : ℚ) ^ 4 + 2 ∧
        (∀ i j, 0 ≤ p.1.toGame.A i j ∧ p.1.toGame.A i j ≤ 1) ∧
        (∀ i j, 0 ≤ p.1.toGame.B i j ∧ p.1.toGame.B i j ≤ 1) :=
  Iff.rfl

end ComplexityDefs

section RationalReduction

/-- Canonical list of ordered edges `(u, v)` with `u < v` among `G.distinctVertices`. -/
def orderedEdges (G : Graph) : List (ℕ × ℕ) :=
  G.distinctVertices.flatMap fun u ↦
    (G.distinctVertices.filter fun v ↦ decide (u < v) && G.adjBool u v).map fun v ↦ (u, v)

/-- Number of distinct declared vertices `n`. -/
def cliqueNumVerts (G : Graph) : ℕ := G.distinctVertices.length

/-- Number of undirected edges `M`. -/
def cliqueNumEdges (G : Graph) : ℕ := (orderedEdges G).length

/-- Rational parameter `ρ = 1 / (100 n)` (`eq:parameters`, `main.tex:360`). -/
def cliqueRhoRat (G : Graph) : ℚ := (1 : ℚ) / ((100 : ℚ) * (cliqueNumVerts G : ℚ))

/-- Integer parameter `Λ = 20000 M n⁴` (`eq:parameters`, `main.tex:364`). -/
def cliqueLambdaNat (G : Graph) : ℕ := 20000 * cliqueNumEdges G * cliqueNumVerts G ^ 4

/-- Integer normalization scale `C = 2 Λ + 2 = 40000 M n⁴ + 2` (`eq:time-scale`,
`main.tex:641`). -/
def cliqueScaleCNat (G : Graph) : ℕ := 2 * cliqueLambdaNat G + 2

/-- The four `B`-matrix entries in row `u` for an edge `(p, q)` (`eq:gadget`). -/
def ratEdgeBCols (ρ : ℚ) (u p q : ℕ) : List ℚ :=
  let ep : ℚ := if decide (u = p) then 1 else 0
  let eq : ℚ := if decide (u = q) then 1 else 0
  [ρ * (ep + eq), -(ρ * (ep + eq)), ρ * (ep - eq), -(ρ * (ep - eq))]

/-- The four `A`-matrix entries in row `u` for an edge `(p, q)` (`eq:Aconstruct`). -/
def ratEdgeACols (ρ Λ : ℚ) (u p q : ℕ) : List ℚ :=
  let ep : ℚ := if decide (u = p) then 1 else 0
  let eq : ℚ := if decide (u = q) then 1 else 0
  [Λ - ρ * (ep + eq), Λ + ρ * (ep + eq), -Λ - ρ * (ep - eq), -Λ + ρ * (ep - eq)]

/-- The four normalized `B̄`-matrix entries in row `u` for an edge `(p, q)`
(`eq:positive-shift`, `eq:time-scale`). -/
def ratEdgeBBarCols (ρ C : ℚ) (u p q : ℕ) : List ℚ :=
  let ep : ℚ := if decide (u = p) then 1 else 0
  let eq : ℚ := if decide (u = q) then 1 else 0
  [(ρ * (ep + eq) + ρ) / C, (-(ρ * (ep + eq)) + ρ) / C,
    (ρ * (ep - eq) + ρ) / C, (-(ρ * (ep - eq)) + ρ) / C]

/-- The four normalized `Ā`-matrix entries in row `u` for an edge `(p, q)`
(`eq:positive-shift`, `eq:time-scale`). -/
def ratEdgeABarCols (ρ Λ C : ℚ) (u p q : ℕ) : List ℚ :=
  let ep : ℚ := if decide (u = p) then 1 else 0
  let eq : ℚ := if decide (u = q) then 1 else 0
  [(Λ - ρ * (ep + eq) + (Λ + ρ)) / C, (Λ + ρ * (ep + eq) + (Λ + ρ)) / C,
    (-Λ - ρ * (ep - eq) + (Λ + ρ)) / C, (-Λ + ρ * (ep - eq) + (Λ + ρ)) / C]

/-- Rational rank-one game `BimatrixCode` produced from a graph `G` (`sec:hardness`,
`main.tex:354-385`). -/
def cliqueToRankOneCode (G : Graph) : BimatrixCode :=
  let ρ := cliqueRhoRat G
  let Λ := (cliqueLambdaNat G : ℚ)
  let edges := orderedEdges G
  { matA := G.distinctVertices.map fun u ↦ edges.flatMap fun e ↦ ratEdgeACols ρ Λ u e.1 e.2
    matB := G.distinctVertices.map fun u ↦ edges.flatMap fun e ↦ ratEdgeBCols ρ u e.1 e.2 }

/-- Normalized `[0, 1]` rational rank-one game paired with horizon `C = 40000 M n⁴ + 2`
(`subsec:normalization`, `main.tex:613-658`). -/
def cliqueToBoundedInstance (G : Graph) : BimatrixCode × ℚ :=
  let ρ := cliqueRhoRat G
  let Λ := (cliqueLambdaNat G : ℚ)
  let C := (cliqueScaleCNat G : ℚ)
  let edges := orderedEdges G
  ( { matA := G.distinctVertices.map fun u ↦ edges.flatMap fun e ↦ ratEdgeABarCols ρ Λ C u e.1 e.2
      matB := G.distinctVertices.map fun u ↦ edges.flatMap fun e ↦ ratEdgeBBarCols ρ C u e.1 e.2 },
    C )

/-- Midpoint rational threshold for `CLIQUE` on `(n, k)` (`main.tex:598-611`). -/
def cliqueThresholdRat (n k : ℕ) : ℚ :=
  ((n : ℚ) ^ 2 / 3) * (1 - (1 / (k : ℚ) + 1 / ((k - 1 : ℕ) : ℚ)) / 2)

/-- Polynomial-time decider for `Clique` given an additive-`1/10` value estimator on
rational rank-one games (`main.tex:587-612`). -/
def decideCliqueFromAlg (alg : BimatrixCode → ℚ) (gk : CliqueInstance) : Bool :=
  let G := gk.graph
  let k := gk.m
  let n := cliqueNumVerts G
  let M := cliqueNumEdges G
  if decide (k = 0) then true
  else if decide (k = 1) then decide (1 ≤ n)
  else if decide (k = 2) then decide (1 ≤ M)
  else if decide (n < k) then false
  else if decide (M = 0) then false
  else decide (cliqueThresholdRat n k ≤ alg (cliqueToRankOneCode G))

/-- Polynomial-time decider for `Clique` given an additive-`1/10` value estimator on
bounded-payoff rational rank-one instances (`cor:bounded-hardness`, `main.tex:659-672`). -/
def decideCliqueFromBoundedAlg (alg : BimatrixCode × ℚ → ℚ) (gk : CliqueInstance) : Bool :=
  let G := gk.graph
  let k := gk.m
  let n := cliqueNumVerts G
  let M := cliqueNumEdges G
  if decide (k = 0) then true
  else if decide (k = 1) then decide (1 ≤ n)
  else if decide (k = 2) then decide (1 ≤ M)
  else if decide (n < k) then false
  else if decide (M = 0) then false
  else
    let shift : ℚ := (cliqueLambdaNat G : ℚ) + cliqueRhoRat G
    decide (cliqueThresholdRat n k ≤ alg (cliqueToBoundedInstance G) - shift)

/-- Polynomial-time decider for `Clique` given a value FPTAS for bounded-payoff rational
rank-one instances (`cor:bounded-hardness`, `main.tex:669-673`). -/
def decideCliqueFromFPTAS (fptas : ℕ × (BimatrixCode × ℚ) → ℚ) (gk : CliqueInstance) : Bool :=
  let G := gk.graph
  let k := gk.m
  let n := cliqueNumVerts G
  let M := cliqueNumEdges G
  if decide (k = 0) then true
  else if decide (k = 1) then decide (1 ≤ n)
  else if decide (k = 2) then decide (1 ≤ M)
  else if decide (n < k) then false
  else if decide (M = 0) then false
  else
    let shift : ℚ := (cliqueLambdaNat G : ℚ) + cliqueRhoRat G
    let est : ℚ := fptas (20 * cliqueScaleCNat G, cliqueToBoundedInstance G)
    decide (cliqueThresholdRat n k ≤ est - shift)

end RationalReduction

section PolyTimeProofs

open ComputableInPolyTime

attribute [local irreducible] encRat encIntBin encNat encUnary encGraph encBimatrix
  encCliqueInstance

private theorem bool_and_polyTime {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) encIn encBool :=
  (ite' hf hg (const false)).of_enc_eq fun x ↦ by cases f x <;> rfl

private theorem nat_eq_polyTime {α : Type} {encIn : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun x ↦ decide (f x = g x)) encIn encBool :=
  (bool_and_polyTime (binary_le' hf hg) (binary_le' hg hf)).of_enc_eq fun x ↦
    congrArg encBool (by
      rw [Bool.eq_iff_iff]
      simp [le_antisymm_iff])

private theorem list4_polyTime {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₀ f₁ f₂ f₃ : α → β}
    (h₀ : ComputableInPolyTime f₀ encIn encB) (h₁ : ComputableInPolyTime f₁ encIn encB)
    (h₂ : ComputableInPolyTime f₂ encIn encB) (h₃ : ComputableInPolyTime f₃ encIn encB) :
    ComputableInPolyTime (fun x ↦ [f₀ x, f₁ x, f₂ x, f₃ x]) encIn (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (h₀.prod ((ComputableInPolyTime.cons encB).comp (h₁.prod
    ((ComputableInPolyTime.cons encB).comp
      (h₂.prod ((ComputableInPolyTime.cons encB).comp (h₃.prod (const []))))))))

private theorem computableInPolyTime_orderedEdges :
    ComputableInPolyTime orderedEdges encGraph (encList (encPair encNat encNat)) := by
  unfold orderedEdges
  refine flatMapWithInput (encA := encNat) (encB := encPair encNat encNat)
    Graph.computableInPolyTime_distinctVertices ?_
  have hG : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.1) (encPair encGraph encNat) encGraph :=
    fst encGraph encNat
  have hu : ComputableInPolyTime (fun p : Graph × ℕ ↦ p.2) (encPair encGraph encNat) encNat :=
    snd encGraph encNat
  have hfilt : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        p.1.distinctVertices.filter fun v ↦ decide (p.2 < v) && p.1.adjBool p.2 v)
      (encPair encGraph encNat) (encList encNat) := by
    refine filterWithInput (encA := encNat) (Graph.computableInPolyTime_distinctVertices.comp hG) ?_
    have hG' := hG.comp (fst (encPair encGraph encNat) encNat)
    have hu' := hu.comp (fst (encPair encGraph encNat) encNat)
    have hv' := snd (encPair encGraph encNat) encNat
    exact bool_and_polyTime (binary_lt' hu' hv')
      (Graph.computableInPolyTime_adjBool_comp hG' hu' hv')
  exact mapWithInput (encA := encNat) (encB := encPair encNat encNat) hfilt
    ((hu.comp (fst (encPair encGraph encNat) encNat)).prod (snd (encPair encGraph encNat) encNat))

private theorem computableInPolyTime_cliqueNumVerts_unary :
    ComputableInPolyTime cliqueNumVerts encGraph encUnary := by
  unfold cliqueNumVerts
  exact (length_list encNat).comp Graph.computableInPolyTime_distinctVertices

private theorem computableInPolyTime_cliqueNumEdges_unary :
    ComputableInPolyTime cliqueNumEdges encGraph encUnary := by
  unfold cliqueNumEdges
  exact (length_list (encPair encNat encNat)).comp computableInPolyTime_orderedEdges

private theorem computableInPolyTime_cliqueNumVerts_nat :
    ComputableInPolyTime cliqueNumVerts encGraph encNat :=
  unary_to_binary.comp computableInPolyTime_cliqueNumVerts_unary

private theorem computableInPolyTime_cliqueNumEdges_nat :
    ComputableInPolyTime cliqueNumEdges encGraph encNat :=
  unary_to_binary.comp computableInPolyTime_cliqueNumEdges_unary

private theorem computableInPolyTime_cliqueLambdaNat_unary :
    ComputableInPolyTime cliqueLambdaNat encGraph encUnary := by
  unfold cliqueLambdaNat
  have hV := computableInPolyTime_cliqueNumVerts_unary
  have hE := computableInPolyTime_cliqueNumEdges_unary
  have hpow : ComputableInPolyTime (fun G ↦ cliqueNumVerts G ^ 4) encGraph encUnary :=
    (unary_pow 4).comp hV
  have h1 : ComputableInPolyTime (fun G ↦ 20000 * cliqueNumEdges G) encGraph encUnary :=
    unary_mul' (const 20000) hE
  exact unary_mul' h1 hpow

/-- The normalization scale `C = 40000 M n⁴ + 2` is computable in polynomial time in unary
(so `20 * C` is a polynomial-size unary accuracy parameter for an FPTAS). -/
theorem computableInPolyTime_cliqueScaleCNat_unary :
    ComputableInPolyTime cliqueScaleCNat encGraph encUnary := by
  unfold cliqueScaleCNat
  exact unary_add' (unary_mul' (const 2) computableInPolyTime_cliqueLambdaNat_unary) (const 2)

private theorem computableInPolyTime_cliqueLambdaNat_nat :
    ComputableInPolyTime cliqueLambdaNat encGraph encNat :=
  unary_to_binary.comp computableInPolyTime_cliqueLambdaNat_unary

private theorem computableInPolyTime_cliqueScaleCNat_nat :
    ComputableInPolyTime cliqueScaleCNat encGraph encNat :=
  unary_to_binary.comp computableInPolyTime_cliqueScaleCNat_unary

private theorem computableInPolyTime_cliqueRhoRat :
    ComputableInPolyTime cliqueRhoRat encGraph encRat := by
  unfold cliqueRhoRat
  exact rat_div' (const (1 : ℚ))
    (rat_mul' (const (100 : ℚ)) (rat_natCast.comp computableInPolyTime_cliqueNumVerts_nat))

private theorem computableInPolyTime_cliqueLambdaRat :
    ComputableInPolyTime (fun G ↦ (cliqueLambdaNat G : ℚ)) encGraph encRat :=
  rat_natCast.comp computableInPolyTime_cliqueLambdaNat_nat

private theorem computableInPolyTime_cliqueScaleCRat :
    ComputableInPolyTime (fun G ↦ (cliqueScaleCNat G : ℚ)) encGraph encRat :=
  rat_natCast.comp computableInPolyTime_cliqueScaleCNat_nat

private theorem computableInPolyTime_edgePlusMinus {α : Type} {encIn : α ↪ List Bool}
    {fρ : α → ℚ} {fu : α → ℕ} {fe : α → ℕ × ℕ}
    (hρ : ComputableInPolyTime fρ encIn encRat)
    (hu : ComputableInPolyTime fu encIn encNat)
    (he : ComputableInPolyTime fe encIn (encPair encNat encNat)) :
    ComputableInPolyTime
      (fun x ↦ fρ x * ((if decide (fu x = (fe x).1) then (1 : ℚ) else 0) +
        (if decide (fu x = (fe x).2) then (1 : ℚ) else 0))) encIn encRat ∧
    ComputableInPolyTime
      (fun x ↦ fρ x * ((if decide (fu x = (fe x).1) then (1 : ℚ) else 0) -
        (if decide (fu x = (fe x).2) then (1 : ℚ) else 0))) encIn encRat := by
  have hp := (fst encNat encNat).comp he
  have hq := (snd encNat encNat).comp he
  have hep := ite' (encMid := encRat) (nat_eq_polyTime hu hp) (const (1 : ℚ)) (const (0 : ℚ))
  have heq := ite' (encMid := encRat) (nat_eq_polyTime hu hq) (const (1 : ℚ)) (const (0 : ℚ))
  exact ⟨rat_mul' hρ (rat_add' hep heq), rat_mul' hρ (rat_sub' hep heq)⟩

private theorem computableInPolyTime_ratEdgeBCols :
    ComputableInPolyTime (fun x : (ℚ × ℕ) × (ℕ × ℕ) ↦
        ratEdgeBCols x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encRat encNat) (encPair encNat encNat)) (encList encRat) := by
  unfold ratEdgeBCols
  dsimp only
  have hρ := (fst encRat encNat).comp (fst (encPair encRat encNat) (encPair encNat encNat))
  have hu := (snd encRat encNat).comp (fst (encPair encRat encNat) (encPair encNat encNat))
  have he := snd (encPair encRat encNat) (encPair encNat encNat)
  obtain ⟨hplus, hminus⟩ := computableInPolyTime_edgePlusMinus hρ hu he
  exact list4_polyTime hplus (rat_neg' hplus) hminus (rat_neg' hminus)

private theorem computableInPolyTime_ratEdgeACols :
    ComputableInPolyTime (fun x : ((ℚ × ℚ) × ℕ) × (ℕ × ℕ) ↦
        ratEdgeACols x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      (encPair (encPair (encPair encRat encRat) encNat) (encPair encNat encNat))
      (encList encRat) := by
  unfold ratEdgeACols
  dsimp only
  have h1 := fst (encPair (encPair encRat encRat) encNat) (encPair encNat encNat)
  have h2 := snd (encPair (encPair encRat encRat) encNat) (encPair encNat encNat)
  have hρ := (fst encRat encRat).comp ((fst (encPair encRat encRat) encNat).comp h1)
  have hΛ := (snd encRat encRat).comp ((fst (encPair encRat encRat) encNat).comp h1)
  have hu := (snd (encPair encRat encRat) encNat).comp h1
  obtain ⟨hplus, hminus⟩ := computableInPolyTime_edgePlusMinus hρ hu h2
  exact list4_polyTime (rat_sub' hΛ hplus) (rat_add' hΛ hplus)
    (rat_sub' (rat_neg' hΛ) hminus) (rat_add' (rat_neg' hΛ) hminus)

private theorem computableInPolyTime_ratEdgeBBarCols :
    ComputableInPolyTime (fun x : ((ℚ × ℚ) × ℕ) × (ℕ × ℕ) ↦
        ratEdgeBBarCols x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      (encPair (encPair (encPair encRat encRat) encNat) (encPair encNat encNat))
      (encList encRat) := by
  unfold ratEdgeBBarCols
  dsimp only
  have h1 := fst (encPair (encPair encRat encRat) encNat) (encPair encNat encNat)
  have h2 := snd (encPair (encPair encRat encRat) encNat) (encPair encNat encNat)
  have hρ := (fst encRat encRat).comp ((fst (encPair encRat encRat) encNat).comp h1)
  have hC := (snd encRat encRat).comp ((fst (encPair encRat encRat) encNat).comp h1)
  have hu := (snd (encPair encRat encRat) encNat).comp h1
  obtain ⟨hplus, hminus⟩ := computableInPolyTime_edgePlusMinus hρ hu h2
  exact list4_polyTime
    (rat_div' (rat_add' hplus hρ) hC)
    (rat_div' (rat_add' (rat_neg' hplus) hρ) hC)
    (rat_div' (rat_add' hminus hρ) hC)
    (rat_div' (rat_add' (rat_neg' hminus) hρ) hC)

private theorem computableInPolyTime_ratEdgeABarCols :
    ComputableInPolyTime (fun x : (((ℚ × ℚ) × ℚ) × ℕ) × (ℕ × ℕ) ↦
        ratEdgeABarCols x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2)
      (encPair (encPair (encPair (encPair encRat encRat) encRat) encNat) (encPair encNat encNat))
      (encList encRat) := by
  unfold ratEdgeABarCols
  dsimp only
  have h1 := fst (encPair (encPair (encPair encRat encRat) encRat) encNat) (encPair encNat encNat)
  have h2 := snd (encPair (encPair (encPair encRat encRat) encRat) encNat) (encPair encNat encNat)
  have h11 := (fst (encPair (encPair encRat encRat) encRat) encNat).comp h1
  have hρ := (fst encRat encRat).comp ((fst (encPair encRat encRat) encRat).comp h11)
  have hΛ := (snd encRat encRat).comp ((fst (encPair encRat encRat) encRat).comp h11)
  have hC := (snd (encPair encRat encRat) encRat).comp h11
  have hu := (snd (encPair (encPair encRat encRat) encRat) encNat).comp h1
  obtain ⟨hplus, hminus⟩ := computableInPolyTime_edgePlusMinus hρ hu h2
  have hsh := rat_add' hΛ hρ
  exact list4_polyTime
    (rat_div' (rat_add' (rat_sub' hΛ hplus) hsh) hC)
    (rat_div' (rat_add' (rat_add' hΛ hplus) hsh) hC)
    (rat_div' (rat_add' (rat_sub' (rat_neg' hΛ) hminus) hsh) hC)
    (rat_div' (rat_add' (rat_add' (rat_neg' hΛ) hminus) hsh) hC)

/-- The reduction `cliqueToRankOneCode` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToRankOneCode :
    ComputableInPolyTime cliqueToRankOneCode encGraph encBimatrix := by
  have hrho := computableInPolyTime_cliqueRhoRat
  have hlam := computableInPolyTime_cliqueLambdaRat
  have hedges := computableInPolyTime_orderedEdges
  have hA : ComputableInPolyTime (fun G : Graph ↦ (cliqueToRankOneCode G).matA)
      encGraph (encList (encList encRat)) := by
    unfold cliqueToRankOneCode
    dsimp only
    refine mapWithInput (encA := encNat) Graph.computableInPolyTime_distinctVertices ?_
    refine flatMapWith (encA := encPair encNat encNat) (encB := encRat)
      (encP := encPair (encPair encRat encRat) encNat)
      (par := fun p : Graph × ℕ ↦ ((cliqueRhoRat p.1, (cliqueLambdaNat p.1 : ℚ)), p.2))
      (list := fun p : Graph × ℕ ↦ orderedEdges p.1)
      computableInPolyTime_ratEdgeACols ?_ ?_
    · exact ((hrho.comp (fst _ _)).prod (hlam.comp (fst _ _))).prod (snd _ _)
    · exact hedges.comp (fst _ _)
  have hB : ComputableInPolyTime (fun G : Graph ↦ (cliqueToRankOneCode G).matB)
      encGraph (encList (encList encRat)) := by
    unfold cliqueToRankOneCode
    dsimp only
    refine mapWithInput (encA := encNat) Graph.computableInPolyTime_distinctVertices ?_
    refine flatMapWith (encA := encPair encNat encNat) (encB := encRat)
      (encP := encPair encRat encNat)
      (par := fun p : Graph × ℕ ↦ (cliqueRhoRat p.1, p.2))
      (list := fun p : Graph × ℕ ↦ orderedEdges p.1)
      computableInPolyTime_ratEdgeBCols ?_ ?_
    · exact (hrho.comp (fst _ _)).prod (snd _ _)
    · exact hedges.comp (fst _ _)
  exact encBimatrix_mk_polyTime hA hB

/-- The bounded-payoff normalized reduction `cliqueToBoundedInstance` is computable in
polynomial time. -/
theorem computableInPolyTime_cliqueToBoundedInstance :
    ComputableInPolyTime cliqueToBoundedInstance encGraph (encPair encBimatrix encRat) := by
  have hrho := computableInPolyTime_cliqueRhoRat
  have hlam := computableInPolyTime_cliqueLambdaRat
  have hC := computableInPolyTime_cliqueScaleCRat
  have hedges := computableInPolyTime_orderedEdges
  have hA : ComputableInPolyTime (fun G : Graph ↦ (cliqueToBoundedInstance G).1.matA)
      encGraph (encList (encList encRat)) := by
    unfold cliqueToBoundedInstance
    dsimp only
    refine mapWithInput (encA := encNat) Graph.computableInPolyTime_distinctVertices ?_
    refine flatMapWith (encA := encPair encNat encNat) (encB := encRat)
      (encP := encPair (encPair (encPair encRat encRat) encRat) encNat)
      (par := fun p : Graph × ℕ ↦
        (((cliqueRhoRat p.1, (cliqueLambdaNat p.1 : ℚ)), (cliqueScaleCNat p.1 : ℚ)), p.2))
      (list := fun p : Graph × ℕ ↦ orderedEdges p.1)
      computableInPolyTime_ratEdgeABarCols ?_ ?_
    · exact (((hrho.comp (fst _ _)).prod (hlam.comp (fst _ _))).prod (hC.comp (fst _ _))).prod
        (snd _ _)
    · exact hedges.comp (fst _ _)
  have hB : ComputableInPolyTime (fun G : Graph ↦ (cliqueToBoundedInstance G).1.matB)
      encGraph (encList (encList encRat)) := by
    unfold cliqueToBoundedInstance
    dsimp only
    refine mapWithInput (encA := encNat) Graph.computableInPolyTime_distinctVertices ?_
    refine flatMapWith (encA := encPair encNat encNat) (encB := encRat)
      (encP := encPair (encPair encRat encRat) encNat)
      (par := fun p : Graph × ℕ ↦ ((cliqueRhoRat p.1, (cliqueScaleCNat p.1 : ℚ)), p.2))
      (list := fun p : Graph × ℕ ↦ orderedEdges p.1)
      computableInPolyTime_ratEdgeBBarCols ?_ ?_
    · exact ((hrho.comp (fst _ _)).prod (hC.comp (fst _ _))).prod (snd _ _)
    · exact hedges.comp (fst _ _)
  exact (encBimatrix_mk_polyTime hA hB).prod hC

private theorem computableInPolyTime_cliqueThresholdRat :
    ComputableInPolyTime (fun gk : CliqueInstance ↦
        cliqueThresholdRat (cliqueNumVerts gk.graph) gk.m)
      encCliqueInstance encRat := by
  have hG : ComputableInPolyTime (fun gk : CliqueInstance ↦ gk.graph)
      encCliqueInstance encGraph := encCliqueInstance_graph_polyTime id'
  have hm : ComputableInPolyTime (fun gk : CliqueInstance ↦ gk.m)
      encCliqueInstance encNat := encCliqueInstance_m_polyTime id'
  have hn : ComputableInPolyTime (fun gk : CliqueInstance ↦ (cliqueNumVerts gk.graph : ℚ))
      encCliqueInstance encRat :=
    rat_natCast.comp (computableInPolyTime_cliqueNumVerts_nat.comp hG)
  have hk : ComputableInPolyTime (fun gk : CliqueInstance ↦ (gk.m : ℚ))
      encCliqueInstance encRat :=
    rat_natCast.comp hm
  have hk1 : ComputableInPolyTime (fun gk : CliqueInstance ↦ ((gk.m - 1 : ℕ) : ℚ))
      encCliqueInstance encRat :=
    rat_natCast.comp (binary_sub' hm (const 1))
  unfold cliqueThresholdRat
  have hsq : ComputableInPolyTime (fun gk : CliqueInstance ↦ (cliqueNumVerts gk.graph : ℚ) ^ 2)
      encCliqueInstance encRat := by
    simpa only [sq] using rat_mul' hn hn
  exact rat_mul' (rat_div' hsq (const (3 : ℚ)))
    (rat_sub' (const (1 : ℚ))
      (rat_div' (rat_add' (rat_div' (const (1 : ℚ)) hk) (rat_div' (const (1 : ℚ)) hk1))
        (const (2 : ℚ))))

private theorem computableInPolyTime_decideCliqueRule
    {est : CliqueInstance → ℚ}
    (hest : ComputableInPolyTime est encCliqueInstance encRat) :
    ComputableInPolyTime
      (fun gk : CliqueInstance ↦
        if decide (gk.m = 0) then true
        else if decide (gk.m = 1) then decide (1 ≤ cliqueNumVerts gk.graph)
        else if decide (gk.m = 2) then decide (1 ≤ cliqueNumEdges gk.graph)
        else if decide (cliqueNumVerts gk.graph < gk.m) then false
        else if decide (cliqueNumEdges gk.graph = 0) then false
        else decide (cliqueThresholdRat (cliqueNumVerts gk.graph) gk.m ≤ est gk))
      encCliqueInstance encBool := by
  have hG : ComputableInPolyTime (fun gk : CliqueInstance ↦ gk.graph)
      encCliqueInstance encGraph := encCliqueInstance_graph_polyTime id'
  have hm : ComputableInPolyTime (fun gk : CliqueInstance ↦ gk.m)
      encCliqueInstance encNat := encCliqueInstance_m_polyTime id'
  have hn := computableInPolyTime_cliqueNumVerts_nat.comp hG
  have hM := computableInPolyTime_cliqueNumEdges_nat.comp hG
  exact ite' (nat_eq_polyTime hm (const 0)) (const true) <|
    ite' (nat_eq_polyTime hm (const 1)) (binary_le' (const 1) hn) <|
      ite' (nat_eq_polyTime hm (const 2)) (binary_le' (const 1) hM) <|
        ite' (binary_lt' hn hm) (const false) <|
          ite' (nat_eq_polyTime hM (const 0)) (const false)
            (rat_le' computableInPolyTime_cliqueThresholdRat hest)

private theorem computableInPolyTime_decideCliqueFromAlg {alg : BimatrixCode → ℚ}
    (halg : ComputableInPolyTime alg encBimatrix encRat) :
    ComputableInPolyTime (decideCliqueFromAlg alg) encCliqueInstance encBool := by
  have hval : ComputableInPolyTime (fun gk : CliqueInstance ↦ alg (cliqueToRankOneCode gk.graph))
      encCliqueInstance encRat :=
    halg.comp (computableInPolyTime_cliqueToRankOneCode.comp
      (encCliqueInstance_graph_polyTime id'))
  exact computableInPolyTime_decideCliqueRule hval

private theorem computableInPolyTime_decideCliqueFromBoundedAlg {alg : BimatrixCode × ℚ → ℚ}
    (halg : ComputableInPolyTime alg (encPair encBimatrix encRat) encRat) :
    ComputableInPolyTime (decideCliqueFromBoundedAlg alg) encCliqueInstance encBool := by
  have hG := encCliqueInstance_graph_polyTime id'
  have hshift := rat_add' (computableInPolyTime_cliqueLambdaRat.comp hG)
    (computableInPolyTime_cliqueRhoRat.comp hG)
  have hval := halg.comp (computableInPolyTime_cliqueToBoundedInstance.comp hG)
  exact computableInPolyTime_decideCliqueRule (rat_sub' hval hshift)

private theorem computableInPolyTime_decideCliqueFromFPTAS
    {fptas : ℕ × (BimatrixCode × ℚ) → ℚ}
    (hfptas : ComputableInPolyTime fptas (encPair encUnary (encPair encBimatrix encRat)) encRat) :
    ComputableInPolyTime (decideCliqueFromFPTAS fptas) encCliqueInstance encBool := by
  have hG := encCliqueInstance_graph_polyTime id'
  have hshift := rat_add' (computableInPolyTime_cliqueLambdaRat.comp hG)
    (computableInPolyTime_cliqueRhoRat.comp hG)
  have h20C := unary_mul' (const 20) (computableInPolyTime_cliqueScaleCNat_unary.comp hG)
  have hinst := computableInPolyTime_cliqueToBoundedInstance.comp hG
  have hval := hfptas.comp (h20C.prod hinst)
  exact computableInPolyTime_decideCliqueRule (rat_sub' hval hshift)

end PolyTimeProofs

section ReductionCorrectness

/-- Membership characterization for `orderedEdges G`. -/
private theorem mem_orderedEdges_iff (G : Graph) (e : ℕ × ℕ) :
    e ∈ orderedEdges G ↔
      e.1 ∈ G.distinctVertices ∧ e.2 ∈ G.distinctVertices ∧
        e.1 < e.2 ∧ G.toSimpleGraph.Adj e.1 e.2 := by
  simp only [orderedEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, G.adjBool_eq_true_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨hv, hlt, hadj⟩, hpair⟩
    cases hpair
    exact ⟨hu, hv, hlt, hadj⟩
  · rintro ⟨h1, h2, hlt, hadj⟩
    exact ⟨e.1, h1, e.2, ⟨h2, hlt, hadj⟩, rfl⟩

/-- `orderedEdges G` has no duplicate entries. -/
private theorem nodup_orderedEdges (G : Graph) : (orderedEdges G).Nodup := by
  unfold orderedEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ ↦ ?_, ?_⟩
  · exact (G.nodup_distinctVertices.filter _).map fun _ _ h ↦ (Prod.mk.inj h).2
  · refine G.nodup_distinctVertices.imp_of_mem fun {u₁ u₂} _ _ hne e he₁ he₂ ↦ ?_
    simp only [List.mem_map] at he₁ he₂
    obtain ⟨v₁, _, rfl⟩ := he₁
    obtain ⟨v₂, _, hpair⟩ := he₂
    exact hne (Prod.mk.inj hpair).1.symm

/-- `flatMap` of a length-4 function has length `4 * l.length`. -/
private theorem length_flatMap_four {α β : Type*} (l : List α) (f : α → List β)
    (hf : ∀ a ∈ l, (f a).length = 4) : (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      ih fun x hx ↦ hf x (List.mem_cons_of_mem a hx), List.length_cons]
    omega

/-- Indexing into `flatMap` of a length-4 function: `(l.flatMap f)[4 * q + r] = (f l[q])[r]`. -/
private theorem getD_flatMap_four {α β : Type*} (l : List α) (f : α → List β)
    (hf : ∀ a ∈ l, (f a).length = 4) (d : β) {j : ℕ} (hj : j < 4 * l.length) :
    (l.flatMap f).getD j d = (f (l[j / 4]'(by omega))).getD (j % 4) d := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a t ih =>
    have ha : (f a).length = 4 := hf a (List.mem_cons_self ..)
    simp only [List.flatMap_cons]
    by_cases hj4 : j < 4
    · have hdiv : j / 4 = 0 := Nat.div_eq_of_lt hj4
      have hmod : j % 4 = j := Nat.mod_eq_of_lt hj4
      rw [List.getD_eq_getElem _ _ (by simp [ha]; omega),
        List.getElem_append_left (by omega),
        List.getD_eq_getElem _ _ (by simp [hdiv, hmod, ha]; omega)]
      simp [hdiv, hmod]
    · have hj4' : 4 ≤ j := Nat.le_of_not_lt hj4
      have hlt' : j - 4 < 4 * t.length := by simp only [List.length_cons] at hj; omega
      rw [List.getD_eq_getElem _ _ (by simp [ha, length_flatMap_four t f
          (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))]; omega),
        List.getElem_append_right (by omega)]
      have hih := ih (fun x hx ↦ hf x (List.mem_cons_of_mem a hx)) hlt'
      have hlen' : j - 4 < (List.flatMap f t).length := by
        rw [length_flatMap_four t f (fun x hx ↦ hf x (List.mem_cons_of_mem a hx))]; exact hlt'
      simp only [ha]
      rw [← List.getD_eq_getElem (List.flatMap f t) d hlen', hih]
      have hdiv : j / 4 = (j - 4) / 4 + 1 := by omega
      have hmod : j % 4 = (j - 4) % 4 := by omega
      simp [hdiv, hmod]

/-- The finite simple graph on `Fin (cliqueNumVerts G)` induced by `G.distinctVertices`. -/
private def inducedFinGraph (G : Graph) : SimpleGraph (Fin (cliqueNumVerts G)) :=
  G.toSimpleGraph.comap fun i ↦ G.distinctVertices[i.1]

private instance instDecidableRelInducedFinGraph (G : Graph) :
    DecidableRel (inducedFinGraph G).Adj := fun i j ↦
  decidable_of_iff (G.adjBool G.distinctVertices[i.1] G.distinctVertices[j.1] = true)
    (by
      simp only [inducedFinGraph, SimpleGraph.comap_adj]
      exact G.adjBool_eq_true_iff _ _)

/-- Exact clique equivalence between `CliqueInstance` and `inducedFinGraph G`. -/
private theorem mem_Clique_iff_le_inducedFinGraph_cliqueNum (G : Graph) (k : ℕ) :
    (⟨G, k⟩ : CliqueInstance) ∈ Clique ↔ k ≤ (inducedFinGraph G).cliqueNum := by
  let ι : Fin (cliqueNumVerts G) ↪ ℕ :=
    ⟨fun i ↦ G.distinctVertices[i.1],
      fun _ _ h ↦ Fin.ext (G.nodup_distinctVertices.getElem_inj_iff.1 h)⟩
  rw [mem_Clique_iff]
  constructor
  · rintro ⟨S, hSG, hS⟩
    let S' : Finset (Fin (cliqueNumVerts G)) := Finset.univ.filter fun i ↦ ι i ∈ S
    have hS'_img : S'.image ι = S := by
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S']
      refine ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hvS ↦ ?_⟩
      obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.1 (Graph.mem_distinctVertices.2 (hSG v hvS))
      exact ⟨⟨idx, hidx⟩, by change G.distinctVertices[idx] ∈ S; rw [hval]; exact hvS, hval⟩
    have hS'clique : (inducedFinGraph G).IsClique (S' : Set (Fin (cliqueNumVerts G))) := by
      intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S'] at hi hj
      exact hS.isClique hi hj (ι.injective.ne hij)
    have hcard : S'.card = k := by
      rw [← Finset.card_image_of_injective S' ι.injective, hS'_img, hS.card_eq]
    exact hcard ▸ hS'clique.card_le_cliqueNum
  · intro hle
    obtain ⟨S_max, hS_max⟩ := (inducedFinGraph G).exists_isNClique_cliqueNum
    obtain ⟨S', hS'_sub, hS'_card⟩ :=
      Finset.exists_subset_card_eq (n := k) (hS_max.card_eq ▸ hle)
    refine ⟨S'.map ι, fun v hv ↦ ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hv
      exact Graph.mem_distinctVertices.1 (List.getElem_mem i.2)
    · rw [SimpleGraph.isNClique_iff]
      refine ⟨fun u hu v hv hij ↦ ?_, by rw [Finset.card_map, hS'_card]⟩
      rw [Finset.coe_map, Set.mem_image] at hu hv
      rcases hu with ⟨i, hi, rfl⟩; rcases hv with ⟨j, hj, rfl⟩
      exact hS_max.isClique (hS'_sub hi) (hS'_sub hj) fun h ↦ hij (congrArg ι h)

/-- Bijection between indices `Fin (cliqueNumEdges G)` of `orderedEdges G` and
`{ e // e ∈ orderedEdgeFinset (inducedFinGraph G) }`, together with endpoint preservation. -/
private theorem exists_edgeEquiv (G : Graph) :
    ∃ eEdge : Fin (cliqueNumEdges G) ≃
        { e : Fin (cliqueNumVerts G) × Fin (cliqueNumVerts G) //
          e ∈ orderedEdgeFinset (inducedFinGraph G) },
      ∀ idx : Fin (cliqueNumEdges G),
        let p := (eEdge idx).1.1
        let q := (eEdge idx).1.2
        ((orderedEdges G)[idx.1] = (G.distinctVertices[p.1], G.distinctVertices[q.1]) ∨
          (orderedEdges G)[idx.1] = (G.distinctVertices[q.1], G.distinctVertices[p.1])) := by
  let H := inducedFinGraph G
  -- Map each `(p, q) ∈ orderedEdgeFinset H` to its unordered vertex pair ordered by `ℕ`.
  let toEdge (e : { e : Fin (cliqueNumVerts G) × Fin (cliqueNumVerts G) //
      e ∈ orderedEdgeFinset H }) : ℕ × ℕ :=
    let u := G.distinctVertices[e.1.1.1]
    let v := G.distinctVertices[e.1.2.1]
    if u < v then (u, v) else (v, u)
  have hmem (e : { e // e ∈ orderedEdgeFinset H }) : toEdge e ∈ orderedEdges G := by
    have he := (mem_orderedEdgeFinset H).1 e.2
    have hne_idx : e.1.1.1 ≠ e.1.2.1 := ne_of_lt he.1
    have hne_val : G.distinctVertices[e.1.1.1] ≠ G.distinctVertices[e.1.2.1] :=
      fun h ↦ hne_idx (G.nodup_distinctVertices.getElem_inj_iff.1 h)
    rw [mem_orderedEdges_iff]
    dsimp only [toEdge]
    split_ifs with hlt
    · exact ⟨List.getElem_mem e.1.1.2, List.getElem_mem e.1.2.2, hlt, he.2⟩
    · exact ⟨List.getElem_mem e.1.2.2, List.getElem_mem e.1.1.2,
        lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne_val.symm, he.2.symm⟩
  -- Inverse map: given `idx`, locate the two vertices in `distinctVertices`.
  have hfind (idx : Fin (cliqueNumEdges G)) :
      ∃ e : { e : Fin (cliqueNumVerts G) × Fin (cliqueNumVerts G) // e ∈ orderedEdgeFinset H },
        toEdge e = (orderedEdges G)[idx.1] := by
    have hmem_idx := (mem_orderedEdges_iff G _).1 (List.getElem_mem idx.2)
    obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.1 hmem_idx.1
    obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.1 hmem_idx.2.1
    have hij_ne : i ≠ j := by
      rintro rfl
      have hlt := hmem_idx.2.2.1
      rw [← hvi, ← hvj] at hlt
      exact lt_irrefl _ hlt
    rcases lt_or_gt_of_ne hij_ne with hlt | hgt
    · refine ⟨⟨(⟨i, hi⟩, ⟨j, hj⟩), (mem_orderedEdgeFinset H).2 ⟨hlt, ?_⟩⟩, ?_⟩
      · simpa [H, inducedFinGraph, hvi, hvj] using hmem_idx.2.2.2
      · dsimp only [toEdge]
        simp [hvi, hvj, hmem_idx.2.2.1]; rfl
    · refine ⟨⟨(⟨j, hj⟩, ⟨i, hi⟩), (mem_orderedEdgeFinset H).2 ⟨hgt, ?_⟩⟩, ?_⟩
      · simpa [H, inducedFinGraph, hvi, hvj] using hmem_idx.2.2.2.symm
      · dsimp only [toEdge]
        simp [hvi, hvj, not_lt.2 hmem_idx.2.2.1.le]; rfl
  have hinj : Function.Injective toEdge := by
    intro e₁ e₂ heq
    have h1 := (mem_orderedEdgeFinset H).1 e₁.2
    have h2 := (mem_orderedEdgeFinset H).1 e₂.2
    have h1ne : e₁.1.1.1 ≠ e₁.1.2.1 := ne_of_lt h1.1
    have h2ne : e₂.1.1.1 ≠ e₂.1.2.1 := ne_of_lt h2.1
    dsimp only [toEdge] at heq
    split_ifs at heq with ha hb hb
    · have hp := G.nodup_distinctVertices.getElem_inj_iff.1 (Prod.mk.inj heq).1
      have hq := G.nodup_distinctVertices.getElem_inj_iff.1 (Prod.mk.inj heq).2
      exact Subtype.ext (Prod.ext (Fin.ext hp) (Fin.ext hq))
    · have hp := G.nodup_distinctVertices.getElem_inj_iff.1 (Prod.mk.inj heq).1
      have hq := G.nodup_distinctVertices.getElem_inj_iff.1 (Prod.mk.inj heq).2
      have : e₁.1.1 < e₁.1.2 := h1.1
      have : e₂.1.1 < e₂.1.2 := h2.1
      omega
    · have hp := G.nodup_distinctVertices.getElem_inj_iff.1 (Prod.mk.inj heq).1
      have hq := G.nodup_distinctVertices.getElem_inj_iff.1 (Prod.mk.inj heq).2
      have : e₁.1.1 < e₁.1.2 := h1.1
      have : e₂.1.1 < e₂.1.2 := h2.1
      omega
    · have hp := G.nodup_distinctVertices.getElem_inj_iff.1 (Prod.mk.inj heq).1
      have hq := G.nodup_distinctVertices.getElem_inj_iff.1 (Prod.mk.inj heq).2
      exact Subtype.ext (Prod.ext (Fin.ext hq) (Fin.ext hp))
  let idxOf (e : { e // e ∈ orderedEdgeFinset H }) : Fin (cliqueNumEdges G) :=
    ⟨(orderedEdges G).idxOf (toEdge e), List.idxOf_lt_length_of_mem (hmem e)⟩
  have hget_idxOf (e : { e // e ∈ orderedEdgeFinset H }) :
      (orderedEdges G)[(idxOf e).1] = toEdge e :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem e))
  have hbij : Function.Bijective idxOf := by
    constructor
    · intro e₁ e₂ heq
      have := congrArg (fun k : Fin (cliqueNumEdges G) ↦ (orderedEdges G)[k.1]) heq
      rw [hget_idxOf e₁, hget_idxOf e₂] at this
      exact hinj this
    · intro idx
      obtain ⟨e, he⟩ := hfind idx
      refine ⟨e, Fin.ext ?_⟩
      have hget : (orderedEdges G)[(idxOf e).1] = (orderedEdges G)[idx.1] := by
        rw [hget_idxOf e, he]
      exact (nodup_orderedEdges G).getElem_inj_iff.1 hget
  let eEdge := (Equiv.ofBijective idxOf hbij).symm
  refine ⟨eEdge, fun idx ↦ ?_⟩
  have hspec : toEdge (eEdge idx) = (orderedEdges G)[idx.1] := by
    have hinv : idxOf (eEdge idx) = idx := (Equiv.ofBijective idxOf hbij).apply_symm_apply idx
    rw [← hget_idxOf (eEdge idx), hinv]
  rw [← hspec]
  dsimp only [toEdge]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact edge count equality `(orderedEdgeFinset (inducedFinGraph G)).card = cliqueNumEdges G`. -/
private theorem card_orderedEdgeFinset_inducedFinGraph (G : Graph) :
    (orderedEdgeFinset (inducedFinGraph G)).card = cliqueNumEdges G := by
  obtain ⟨eEdge, _⟩ := exists_edgeEquiv G
  have hcard := Fintype.card_congr eEdge
  simpa [Fintype.card_coe] using hcard.symm

/-- Size bound `4 * M ≤ 2 * n²` (`main.tex:349`). -/
theorem cliqueToRankOneCode_cols_le_sq (G : Graph) :
    (cliqueToRankOneCode G).cols ≤ 2 * cliqueNumVerts G ^ 2 := by
  have hMle : cliqueNumEdges G ≤ cliqueNumVerts G * cliqueNumVerts G := by
    rw [← card_orderedEdgeFinset_inducedFinGraph G]
    calc (orderedEdgeFinset (inducedFinGraph G)).card
        ≤ (Finset.univ : Finset (Fin (cliqueNumVerts G) × Fin (cliqueNumVerts G))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = cliqueNumVerts G * cliqueNumVerts G := by simp [Fintype.card_prod]
  have hcols : (cliqueToRankOneCode G).cols ≤ 4 * cliqueNumEdges G := by
    unfold BimatrixCode.cols cliqueToRankOneCode
    cases hv : G.distinctVertices with
    | nil => simp
    | cons u rest =>
      simp only [List.map_cons, List.headD_cons]
      have hlen := length_flatMap_four (orderedEdges G)
        (fun e ↦ ratEdgeACols (cliqueRhoRat G) (cliqueLambdaNat G : ℚ) u e.1 e.2)
        (fun _ _ ↦ rfl)
      unfold cliqueNumEdges
      omega
  have h2M : 2 * cliqueNumEdges G ≤ cliqueNumVerts G * cliqueNumVerts G := by
    rw [← card_orderedEdgeFinset_inducedFinGraph G]
    have hdisj : Disjoint (orderedEdgeFinset (inducedFinGraph G))
        ((orderedEdgeFinset (inducedFinGraph G)).map
          ⟨Prod.swap, Prod.swap_injective⟩) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [Finset.mem_map] at he2
      obtain ⟨e', he', heq⟩ := he2
      have h1 := ((mem_orderedEdgeFinset _).1 he1).1
      have h2 := ((mem_orderedEdgeFinset _).1 he').1
      have hsw : e.1 = e'.2 ∧ e.2 = e'.1 := by
        simpa [Prod.swap] using Prod.ext_iff.1 heq.symm
      omega
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle : (orderedEdgeFinset (inducedFinGraph G) ∪
        (orderedEdgeFinset (inducedFinGraph G)).map ⟨Prod.swap, Prod.swap_injective⟩).card ≤
        (Finset.univ : Finset (Fin (cliqueNumVerts G) × Fin (cliqueNumVerts G))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hunion hle
    omega
  calc (cliqueToRankOneCode G).cols ≤ 4 * cliqueNumEdges G := hcols
    _ = 2 * (2 * cliqueNumEdges G) := by ring
    _ ≤ 2 * (cliqueNumVerts G * cliqueNumVerts G) := Nat.mul_le_mul_left 2 h2M
    _ = 2 * cliqueNumVerts G ^ 2 := by ring

/-- Exact structural bridge between `cliqueToRankOneCode G` (and `cliqueToBoundedInstance G`)
and the continuous-time gadget matrices on `H = inducedFinGraph G`! -/
private theorem cliqueToCodes_submatrix_bridge (G : Graph)
    (hn : 1 ≤ cliqueNumVerts G) (hM : 1 ≤ cliqueNumEdges G) :
    let H := inducedFinGraph G
    let c := cliqueToRankOneCode G
    let p := cliqueToBoundedInstance G
    c.WellFormed ∧ p.1.WellFormed ∧
      c.rows = cliqueNumVerts G ∧ c.cols = 4 * cliqueNumEdges G ∧
      p.1.rows = cliqueNumVerts G ∧ p.1.cols = 4 * cliqueNumEdges G ∧
      p.2 = (cliqueScaleCNat G : ℚ) ∧
      ∃ (e₁ : Fin c.rows ≃ Fin (cliqueNumVerts G))
        (e₂ : Fin c.cols ≃ GadgetAction H)
        (e₁' : Fin p.1.rows ≃ Fin (cliqueNumVerts G))
        (e₂' : Fin p.1.cols ≃ GadgetAction H),
        c.toGame.A = (gadgetA H).submatrix e₁ e₂ ∧
        c.toGame.B = (gadgetB H).submatrix e₁ e₂ ∧
        p.1.toGame.A = (gadgetABar H).submatrix e₁' e₂' ∧
        p.1.toGame.B = (gadgetBBar H).submatrix e₁' e₂' := by
  intro H c p
  have hM_H : (orderedEdgeFinset H).card = cliqueNumEdges G :=
    card_orderedEdgeFinset_inducedFinGraph G
  have hrows_c : c.rows = cliqueNumVerts G := by
    simp [c, BimatrixCode.rows, cliqueToRankOneCode, cliqueNumVerts]
  have hrows_p : p.1.rows = cliqueNumVerts G := by
    simp [p, BimatrixCode.rows, cliqueToBoundedInstance, cliqueNumVerts]
  have hv_ne : G.distinctVertices ≠ [] := by
    intro hnil
    have : cliqueNumVerts G = 0 := by simp [cliqueNumVerts, hnil]
    omega
  obtain ⟨u₀, rest, hv_cons⟩ := List.exists_cons_of_ne_nil hv_ne
  have hcols_c : c.cols = 4 * cliqueNumEdges G := by
    simp only [c, BimatrixCode.cols, cliqueToRankOneCode, hv_cons, List.map_cons, List.headD_cons]
    exact length_flatMap_four (orderedEdges G) _ fun _ _ ↦ rfl
  have hcols_p : p.1.cols = 4 * cliqueNumEdges G := by
    simp only [p, BimatrixCode.cols, cliqueToBoundedInstance, hv_cons, List.map_cons,
      List.headD_cons]
    exact length_flatMap_four (orderedEdges G) _ fun _ _ ↦ rfl
  have hwf_c : c.WellFormed := by
    refine ⟨by omega, by omega, by simp [c, BimatrixCode.rows, cliqueToRankOneCode], ?_, ?_⟩
    · intro r hr
      simp only [c, cliqueToRankOneCode, List.mem_map] at hr
      obtain ⟨u, _, rfl⟩ := hr
      rw [hcols_c]
      exact length_flatMap_four (orderedEdges G) _ fun _ _ ↦ rfl
    · intro r hr
      simp only [c, cliqueToRankOneCode, List.mem_map] at hr
      obtain ⟨u, _, rfl⟩ := hr
      rw [hcols_c]
      exact length_flatMap_four (orderedEdges G) _ fun _ _ ↦ rfl
  have hwf_p : p.1.WellFormed := by
    refine ⟨by omega, by omega, by simp [p, BimatrixCode.rows, cliqueToBoundedInstance], ?_, ?_⟩
    · intro r hr
      simp only [p, cliqueToBoundedInstance, List.mem_map] at hr
      obtain ⟨u, _, rfl⟩ := hr
      rw [hcols_p]
      exact length_flatMap_four (orderedEdges G) _ fun _ _ ↦ rfl
    · intro r hr
      simp only [p, cliqueToBoundedInstance, List.mem_map] at hr
      obtain ⟨u, _, rfl⟩ := hr
      rw [hcols_p]
      exact length_flatMap_four (orderedEdges G) _ fun _ _ ↦ rfl
  -- Build the column permutation accounting for possible `(p, q) ↔ (q, p)` edge orientation swap.
  obtain ⟨eEdge, heEdge⟩ := exists_edgeEquiv G
  let swapC (swapped : Bool) (r : Fin 4) : Fin 4 :=
    if !swapped then r
    else match r.1 with
      | 0 => 0
      | 1 => 1
      | 2 => 3
      | _ => 2
  have hswapC_invol (swapped : Bool) (r : Fin 4) : swapC swapped (swapC swapped r) = r := by
    cases swapped <;> fin_cases r <;> decide
  let isSwapped (idx : Fin (cliqueNumEdges G)) : Bool :=
    decide ((orderedEdges G)[idx.1] ≠
      (G.distinctVertices[(eEdge idx).1.1.1], G.distinctVertices[(eEdge idx).1.2.1]))
  let colMap (j : Fin (4 * cliqueNumEdges G)) : GadgetAction H :=
    let idx : Fin (cliqueNumEdges G) := ⟨j.1 / 4, by omega⟩
    let r : Fin 4 := ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩
    (eEdge idx, swapC (isSwapped idx) r)
  let colInv (a : GadgetAction H) : Fin (4 * cliqueNumEdges G) :=
    let idx := eEdge.symm a.1
    let r := swapC (isSwapped idx) a.2
    ⟨4 * idx.1 + r.1, by omega⟩
  let eCol : Fin (4 * cliqueNumEdges G) ≃ GadgetAction H :=
    { toFun := colMap
      invFun := colInv
      left_inv := fun j ↦ by
        apply Fin.ext
        dsimp only [colMap, colInv]
        simp only [Equiv.symm_apply_apply, hswapC_invol]
        omega
      right_inv := fun a ↦ by
        dsimp only [colMap, colInv]
        have hdiv : (4 * (eEdge.symm a.1).1 + (swapC (isSwapped (eEdge.symm a.1)) a.2).1) / 4 =
            (eEdge.symm a.1).1 := by
          have hr : (swapC (isSwapped (eEdge.symm a.1)) a.2).1 < 4 := (swapC _ _).2
          omega
        have hmod : (4 * (eEdge.symm a.1).1 + (swapC (isSwapped (eEdge.symm a.1)) a.2).1) % 4 =
            (swapC (isSwapped (eEdge.symm a.1)) a.2).1 := by
          have hr : (swapC (isSwapped (eEdge.symm a.1)) a.2).1 < 4 := (swapC _ _).2
          omega
        apply Prod.ext
        · have hidx : (⟨(4 * (eEdge.symm a.1).1 +
              (swapC (isSwapped (eEdge.symm a.1)) a.2).1) / 4, by omega⟩ :
              Fin (cliqueNumEdges G)) = eEdge.symm a.1 := Fin.ext hdiv
          rw [hidx, Equiv.apply_symm_apply]
        · have hidx : (⟨(4 * (eEdge.symm a.1).1 +
              (swapC (isSwapped (eEdge.symm a.1)) a.2).1) / 4, by omega⟩ :
              Fin (cliqueNumEdges G)) = eEdge.symm a.1 := Fin.ext hdiv
          have hr' : (⟨(4 * (eEdge.symm a.1).1 +
              (swapC (isSwapped (eEdge.symm a.1)) a.2).1) % 4, Nat.mod_lt _ (by decide)⟩ :
              Fin 4) = swapC (isSwapped (eEdge.symm a.1)) a.2 := Fin.ext hmod
          rw [hidx, hr', hswapC_invol] }
  let e₁ : Fin c.rows ≃ Fin (cliqueNumVerts G) := finCongr hrows_c
  let e₂ : Fin c.cols ≃ GadgetAction H := (finCongr hcols_c).trans eCol
  let e₁' : Fin p.1.rows ≃ Fin (cliqueNumVerts G) := finCongr hrows_p
  let e₂' : Fin p.1.cols ≃ GadgetAction H := (finCongr hcols_p).trans eCol
  -- Cast equalities for `ρ`, `Λ`, and `C`.
  have hρ_cast : ((cliqueRhoRat G : ℚ) : ℝ) = gadgetRho (cliqueNumVerts G) := by
    rw [cliqueRhoRat, gadgetRho_eq]
    push_cast
    rfl
  have hΛ_cast : ((cliqueLambdaNat G : ℚ) : ℝ) = gadgetLambda (cliqueNumVerts G)
      (orderedEdgeFinset H).card := by
    rw [hM_H, cliqueLambdaNat, gadgetLambda_eq_poly hn]
    push_cast
    ring
  have hC_cast : ((cliqueScaleCNat G : ℚ) : ℝ) = gadgetScaleC (cliqueNumVerts G)
      (orderedEdgeFinset H).card := by
    rw [cliqueScaleCNat, cliqueLambdaNat, gadgetScaleC_eq_poly hn, hM_H]
    push_cast
    ring
  -- Helper comparing a single entry of `(B, A, BBar, ABar)` for any row `i` and column `j`.
  have hentry : ∀ (i : Fin (cliqueNumVerts G)) (j : Fin (4 * cliqueNumEdges G)),
      let u := G.distinctVertices[i.1]
      let idx : Fin (cliqueNumEdges G) := ⟨j.1 / 4, by omega⟩
      let e := (orderedEdges G)[idx.1]
      let r := j.1 % 4
      (((ratEdgeBCols (cliqueRhoRat G) u e.1 e.2).getD r 0 : ℚ) : ℝ) =
          gadgetB H i (eCol j) ∧
      (((ratEdgeACols (cliqueRhoRat G) (cliqueLambdaNat G : ℚ) u e.1 e.2).getD r 0 : ℚ) : ℝ) =
          gadgetA H i (eCol j) ∧
      (((ratEdgeBBarCols (cliqueRhoRat G) (cliqueScaleCNat G : ℚ) u e.1 e.2).getD r 0 : ℚ) : ℝ) =
          gadgetBBar H i (eCol j) ∧
      (((ratEdgeABarCols (cliqueRhoRat G) (cliqueLambdaNat G : ℚ) (cliqueScaleCNat G : ℚ)
          u e.1 e.2).getD r 0 : ℚ) : ℝ) = gadgetABar H i (eCol j) := by
    intro i j u idx e r
    have hcases := heEdge idx
    set ep_i : Fin (cliqueNumVerts G) := (eEdge idx).1.1
    set eq_i : Fin (cliqueNumVerts G) := (eEdge idx).1.2
    have hsw_val : (isSwapped idx = false ∧
          e = (G.distinctVertices[ep_i.1], G.distinctVertices[eq_i.1])) ∨
        (isSwapped idx = true ∧
          e = (G.distinctVertices[eq_i.1], G.distinctVertices[ep_i.1])) := by
      by_cases h : e = (G.distinctVertices[ep_i.1], G.distinctVertices[eq_i.1])
      · left; exact ⟨by simp [isSwapped, e, ep_i, eq_i, h], h⟩
      · right
        have h2 : e = (G.distinctVertices[eq_i.1], G.distinctVertices[ep_i.1]) :=
          hcases.resolve_left h
        exact ⟨by simp [isSwapped, e, ep_i, eq_i, h], h2⟩
    have hdec_p : decide (u = G.distinctVertices[ep_i.1]) = decide (i = ep_i) := by
      rw [decide_eq_decide, Fin.ext_iff]
      exact G.nodup_distinctVertices.getElem_inj_iff
    have hdec_q : decide (u = G.distinctVertices[eq_i.1]) = decide (i = eq_i) := by
      rw [decide_eq_decide, Fin.ext_iff]
      exact G.nodup_distinctVertices.getElem_inj_iff
    have hecol_eq : eCol j = (eEdge idx, swapC (isSwapped idx)
        ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩) := rfl
    have hr_eq : r = (⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4).1 := rfl
    rw [hecol_eq, hr_eq]
    generalize (⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = r'
    have hval3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rcases hsw_val with ⟨hsw, heq⟩ | ⟨hsw, heq⟩
    · fin_cases r' <;> refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        simp only [ratEdgeBCols, ratEdgeACols, ratEdgeBBarCols, ratEdgeABarCols,
          gadgetB_apply, gadgetA_apply, gadgetBBar_apply, gadgetABar_apply, gadgetBPlus_apply,
          gadgetAPlus_apply, gadgetVPlus_apply, gadgetV_apply, hsw, swapC, heq, hdec_p, hdec_q,
          Bool.not_false, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, decide_eq_true_eq,
          Fin.val_zero, Fin.val_one, Fin.val_two, hval3, Fin.isValue, Fin.reduceFinMk,
          gadgetColEntry_zero, gadgetColEntry_one, gadgetColEntry_two, gadgetColEntry_three,
          Nat.zero_lt_two, Nat.one_lt_two, Nat.lt_irrefl, ← hρ_cast, ← hΛ_cast, ← hC_cast]
        push_cast
        simp only [apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, ep_i, eq_i]
      all_goals ring
    · fin_cases r' <;> refine ⟨?_, ?_, ?_, ?_⟩
      all_goals
        simp only [ratEdgeBCols, ratEdgeACols, ratEdgeBBarCols, ratEdgeABarCols,
          gadgetB_apply, gadgetA_apply, gadgetBBar_apply, gadgetABar_apply, gadgetBPlus_apply,
          gadgetAPlus_apply, gadgetVPlus_apply, gadgetV_apply, hsw, swapC, heq, hdec_p, hdec_q,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ,
          decide_eq_true_eq, Fin.val_zero, Fin.val_one, Fin.val_two, hval3, Fin.isValue,
          Fin.reduceFinMk, gadgetColEntry_zero, gadgetColEntry_one, gadgetColEntry_two,
          gadgetColEntry_three, Nat.zero_lt_two, Nat.one_lt_two, Nat.lt_irrefl,
          ← hρ_cast, ← hΛ_cast, ← hC_cast]
        push_cast
        simp only [apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero, ep_i, eq_i]
        ring
  refine ⟨hwf_c, hwf_p, hrows_c, hcols_c, hrows_p, hcols_p, rfl, e₁, e₂, e₁', e₂', ?_, ?_, ?_, ?_⟩
  · ext i j
    have hi : i.1 < G.distinctVertices.length := by rw [← cliqueNumVerts, ← hrows_c]; exact i.2
    have hj : j.1 < 4 * (orderedEdges G).length := by rw [← cliqueNumEdges, ← hcols_c]; exact j.2
    change ((c.matA.getD i.1 []).getD j.1 0 : ℝ) = gadgetA H ⟨i.1, hi⟩ (eCol ⟨j.1, hj⟩)
    dsimp only [c, cliqueToRankOneCode]
    rw [List.getD_eq_getElem _ ([] : List ℚ) (by simp [hi]), List.getElem_map,
      getD_flatMap_four (orderedEdges G) _ (fun _ _ ↦ rfl) 0 hj]
    exact (hentry ⟨i.1, hi⟩ ⟨j.1, hj⟩).2.1
  · ext i j
    have hi : i.1 < G.distinctVertices.length := by rw [← cliqueNumVerts, ← hrows_c]; exact i.2
    have hj : j.1 < 4 * (orderedEdges G).length := by rw [← cliqueNumEdges, ← hcols_c]; exact j.2
    change ((c.matB.getD i.1 []).getD j.1 0 : ℝ) = gadgetB H ⟨i.1, hi⟩ (eCol ⟨j.1, hj⟩)
    dsimp only [c, cliqueToRankOneCode]
    rw [List.getD_eq_getElem _ ([] : List ℚ) (by simp [hi]), List.getElem_map,
      getD_flatMap_four (orderedEdges G) _ (fun _ _ ↦ rfl) 0 hj]
    exact (hentry ⟨i.1, hi⟩ ⟨j.1, hj⟩).1
  · ext i j
    have hi : i.1 < G.distinctVertices.length := by rw [← cliqueNumVerts, ← hrows_p]; exact i.2
    have hj : j.1 < 4 * (orderedEdges G).length := by rw [← cliqueNumEdges, ← hcols_p]; exact j.2
    change ((p.1.matA.getD i.1 []).getD j.1 0 : ℝ) = gadgetABar H ⟨i.1, hi⟩ (eCol ⟨j.1, hj⟩)
    dsimp only [p, cliqueToBoundedInstance]
    rw [List.getD_eq_getElem _ ([] : List ℚ) (by simp [hi]), List.getElem_map,
      getD_flatMap_four (orderedEdges G) _ (fun _ _ ↦ rfl) 0 hj]
    exact (hentry ⟨i.1, hi⟩ ⟨j.1, hj⟩).2.2.2
  · ext i j
    have hi : i.1 < G.distinctVertices.length := by rw [← cliqueNumVerts, ← hrows_p]; exact i.2
    have hj : j.1 < 4 * (orderedEdges G).length := by rw [← cliqueNumEdges, ← hcols_p]; exact j.2
    change ((p.1.matB.getD i.1 []).getD j.1 0 : ℝ) = gadgetBBar H ⟨i.1, hi⟩ (eCol ⟨j.1, hj⟩)
    dsimp only [p, cliqueToBoundedInstance]
    rw [List.getD_eq_getElem _ ([] : List ℚ) (by simp [hi]), List.getElem_map,
      getD_flatMap_four (orderedEdges G) _ (fun _ _ ↦ rfl) 0 hj]
    exact (hentry ⟨i.1, hi⟩ ⟨j.1, hj⟩).2.2.1

/-- Shared correctness proof for the `Clique` decision rule given any rational value estimate `est`
within `1 / 10` of either `optContValue` or `optConstValue` on the gadget game. -/
private theorem clique_decider_correct (G : Graph) (k : ℕ) (est : ℚ)
    (hest : 3 ≤ k → k ≤ cliqueNumVerts G → 1 ≤ cliqueNumEdges G →
      |(est : ℝ) - optContValue 1 0 1 (gadgetA (inducedFinGraph G))
          (gadgetB (inducedFinGraph G))| ≤ 1 / 10 ∨
      |(est : ℝ) - optConstValue 1 0 1 (gadgetA (inducedFinGraph G))
          (gadgetB (inducedFinGraph G))| ≤ 1 / 10) :
    ((⟨G, k⟩ : CliqueInstance) ∈ Clique) ↔
      (if decide (k = 0) then true
        else if decide (k = 1) then decide (1 ≤ cliqueNumVerts G)
        else if decide (k = 2) then decide (1 ≤ cliqueNumEdges G)
        else if decide (cliqueNumVerts G < k) then false
        else if decide (cliqueNumEdges G = 0) then false
        else decide (cliqueThresholdRat (cliqueNumVerts G) k ≤ est)) = true := by
  rw [mem_Clique_iff_le_inducedFinGraph_cliqueNum]
  set H := inducedFinGraph G
  have hM_H : (orderedEdgeFinset H).card = cliqueNumEdges G :=
    card_orderedEdgeFinset_inducedFinGraph G
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [hk0, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true, decide_eq_true_eq]
      constructor
      · intro h1
        have hle := H.cliqueNum_le_natCard
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
        omega
      · intro hn1
        have : Nonempty (Fin (cliqueNumVerts G)) := ⟨⟨0, by omega⟩⟩
        exact Nat.one_le_iff_ne_zero.2 H.cliqueNum_ne_zero_of_finite
    · by_cases hk2 : k = 2
      · subst hk2
        simp only [hk0, hk1, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
          decide_eq_true_eq]
        constructor
        · intro h2
          obtain ⟨S, hS⟩ := H.exists_isNClique_cliqueNum
          obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (n := 2) (hS.card_eq ▸ h2)
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hTcard
          have hadj : H.Adj a b := hS.isClique (hTS (by simp)) (hTS (by simp)) hab
          rw [← hM_H]
          refine Finset.card_pos.2 ?_
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), (mem_orderedEdgeFinset H).2 ⟨hlt, hadj⟩⟩
          · exact ⟨(b, a), (mem_orderedEdgeFinset H).2 ⟨hgt, hadj.symm⟩⟩
        · intro hM1
          rw [← hM_H] at hM1
          obtain ⟨e, he⟩ := Finset.card_pos.1 (by omega : 0 < (orderedEdgeFinset H).card)
          have he' := (mem_orderedEdgeFinset H).1 he
          have hcl : H.IsNClique 2 {e.1, e.2} := by
            rw [SimpleGraph.isNClique_iff]
            refine ⟨?_, Finset.card_pair (ne_of_lt he'.1)⟩
            intro a ha b hb hab
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · exact he'.2
            · exact he'.2.symm
            · exact absurd rfl hab
          exact hcl.card_eq ▸ hcl.isClique.card_le_cliqueNum
      · by_cases hnk : cliqueNumVerts G < k
        · simp only [hk0, hk1, hk2, hnk, decide_false, Bool.false_eq_true, ↓reduceIte,
            decide_true, iff_false, not_le]
          have hle := H.cliqueNum_le_natCard
          simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle
          omega
        · by_cases hM0 : cliqueNumEdges G = 0
          · simp only [hk0, hk1, hk2, hnk, hM0, decide_false, Bool.false_eq_true, ↓reduceIte,
              decide_true, iff_false, not_le]
            by_contra hge
            push Not at hge
            obtain ⟨S, hS⟩ := H.exists_isNClique_cliqueNum
            obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (n := 2)
              (by rw [hS.card_eq]; omega)
            obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hTcard
            have hadj : H.Adj a b := hS.isClique (hTS (by simp)) (hTS (by simp)) hab
            have hpos : 0 < (orderedEdgeFinset H).card := Finset.card_pos.2 <| by
              rcases lt_or_gt_of_ne hab with hlt | hgt
              · exact ⟨(a, b), (mem_orderedEdgeFinset H).2 ⟨hlt, hadj⟩⟩
              · exact ⟨(b, a), (mem_orderedEdgeFinset H).2 ⟨hgt, hadj.symm⟩⟩
            omega
          · simp only [hk0, hk1, hk2, hnk, hM0, decide_false, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq]
            have hk3 : 3 ≤ k := by omega
            have hkn : k ≤ cliqueNumVerts G := by omega
            have hM1 : 1 ≤ cliqueNumEdges G := by omega
            have hsep := clique_threshold_separation hk3 hkn H (hM_H ▸ hM1)
            have hth_cast : ((cliqueThresholdRat (cliqueNumVerts G) k : ℚ) : ℝ) =
                ((cliqueNumVerts G : ℝ) ^ 2 / 3) *
                  (1 - (1 / (k : ℝ) + 1 / ((k - 1 : ℕ) : ℝ)) / 2) := by
              rw [cliqueThresholdRat]
              push_cast
              rfl
            have herr := hest hk3 hkn hM1
            constructor
            · intro hge
              have hgt := hsep.2.1 hge
              have hreal : ((cliqueThresholdRat (cliqueNumVerts G) k : ℚ) : ℝ) ≤ (est : ℝ) := by
                rw [hth_cast]
                rcases herr with h | h <;> linarith [(abs_le.1 h).1, hgt.1, hgt.2]
              exact Rat.cast_le.1 hreal
            · intro hle_est
              by_contra hnot
              have hlt_k : H.cliqueNum ≤ k - 1 := by omega
              have hlt := hsep.2.2 hlt_k
              have hreal : ((cliqueThresholdRat (cliqueNumVerts G) k : ℚ) : ℝ) ≤ (est : ℝ) :=
                Rat.cast_le.2 hle_est
              rw [hth_cast] at hreal
              rcases herr with h | h <;> linarith [(abs_le.1 h).2, hlt.1, hlt.2]

end ReductionCorrectness

section MainHardnessTheorems

/-- **Theorem `thm:hardness` (Constant-additive hardness, general strategies)**
(`main.tex:340-350, 587-612`): unless `P = NP`, there is no polynomial-time algorithm that,
for every rational rank-one game `c : BimatrixCode`, approximates `R*_cont(0, 1, A, B)` within
additive error `1 / 10` (with `η = 1`). -/
theorem constant_additive_hardness (hPneNP : ¬ PEqualsNP) :
    ¬ ∃ alg : BimatrixCode → ℚ,
      ComputableInPolyTime alg encBimatrix encRat ∧
      ∀ c : BimatrixCode, IsRankOneBimatrixCode c →
        |(alg c : ℝ) - optContValue 1 0 1 c.toGame.A c.toGame.B| ≤ 1 / 10 := by
  rintro ⟨alg, halg, hacc⟩
  apply hPneNP
  have hmemP : Clique ∈ P encCliqueInstance := by
    rw [mem_P]
    refine ⟨decideCliqueFromAlg alg, computableInPolyTime_decideCliqueFromAlg halg, fun gk ↦ ?_⟩
    rcases gk with ⟨G, k⟩
    refine clique_decider_correct G k (alg (cliqueToRankOneCode G)) fun hk3 hkn hM1 ↦ Or.inl ?_
    have hn1 : 1 ≤ cliqueNumVerts G := by omega
    obtain ⟨hwf, _, _, _, _, _, _, e₁, e₂, _, _, hA, hB, _, _⟩ :=
      cliqueToCodes_submatrix_bridge G hn1 hM1
    have hM_H : 1 ≤ (orderedEdgeFinset (inducedFinGraph G)).card := by
      rw [card_orderedEdgeFinset_inducedFinGraph]; exact hM1
    have hrank : IsRankOneBimatrixCode (cliqueToRankOneCode G) := by
      refine ⟨hwf, ?_⟩
      have hadd : (gadgetA (inducedFinGraph G)).submatrix e₁ e₂ +
          (gadgetB (inducedFinGraph G)).submatrix e₁ e₂ =
          (gadgetA (inducedFinGraph G) + gadgetB (inducedFinGraph G)).submatrix e₁ e₂ := by
        ext i j; rfl
      rw [gameRank_eq, hA, hB, hadd, Matrix.rank_submatrix, ← gameRank_eq]
      exact gadget_rank_eq_one hn1 (inducedFinGraph G) hM_H
    have hval : optContValue 1 0 1 (cliqueToRankOneCode G).toGame.A
        (cliqueToRankOneCode G).toGame.B =
        optContValue 1 0 1 (gadgetA (inducedFinGraph G)) (gadgetB (inducedFinGraph G)) := by
      have hzero : (0 : GadgetAction (inducedFinGraph G) → ℝ) ∘ e₂ = 0 := rfl
      rw [hA, hB, ← hzero]
      exact optContValue_submatrix e₁ e₂ 1 (0 : GadgetAction (inducedFinGraph G) → ℝ) 1
        (gadgetA (inducedFinGraph G)) (gadgetB (inducedFinGraph G))
    rw [← hval]
    exact hacc _ hrank
  intro α enc
  exact Clique_npComplete.P_eq_NP_of_mem_P hmemP enc

/-- **Theorem `thm:hardness` (Constant-additive hardness, constant strategies)**
(`main.tex:349, 612`): the same additive-`1 / 10` hardness holds when the optimizer is
restricted to constant mixed strategies. -/
theorem constant_additive_hardness_const (hPneNP : ¬ PEqualsNP) :
    ¬ ∃ alg : BimatrixCode → ℚ,
      ComputableInPolyTime alg encBimatrix encRat ∧
      ∀ c : BimatrixCode, IsRankOneBimatrixCode c →
        |(alg c : ℝ) - optConstValue 1 0 1 c.toGame.A c.toGame.B| ≤ 1 / 10 := by
  rintro ⟨alg, halg, hacc⟩
  apply hPneNP
  have hmemP : Clique ∈ P encCliqueInstance := by
    rw [mem_P]
    refine ⟨decideCliqueFromAlg alg, computableInPolyTime_decideCliqueFromAlg halg, fun gk ↦ ?_⟩
    rcases gk with ⟨G, k⟩
    refine clique_decider_correct G k (alg (cliqueToRankOneCode G)) fun hk3 hkn hM1 ↦ Or.inr ?_
    have hn1 : 1 ≤ cliqueNumVerts G := by omega
    obtain ⟨hwf, _, _, _, _, _, _, e₁, e₂, _, _, hA, hB, _, _⟩ :=
      cliqueToCodes_submatrix_bridge G hn1 hM1
    have hM_H : 1 ≤ (orderedEdgeFinset (inducedFinGraph G)).card := by
      rw [card_orderedEdgeFinset_inducedFinGraph]; exact hM1
    have hrank : IsRankOneBimatrixCode (cliqueToRankOneCode G) := by
      refine ⟨hwf, ?_⟩
      have hadd : (gadgetA (inducedFinGraph G)).submatrix e₁ e₂ +
          (gadgetB (inducedFinGraph G)).submatrix e₁ e₂ =
          (gadgetA (inducedFinGraph G) + gadgetB (inducedFinGraph G)).submatrix e₁ e₂ := by
        ext i j; rfl
      rw [gameRank_eq, hA, hB, hadd, Matrix.rank_submatrix, ← gameRank_eq]
      exact gadget_rank_eq_one hn1 (inducedFinGraph G) hM_H
    have hval : optConstValue 1 0 1 (cliqueToRankOneCode G).toGame.A
        (cliqueToRankOneCode G).toGame.B =
        optConstValue 1 0 1 (gadgetA (inducedFinGraph G)) (gadgetB (inducedFinGraph G)) := by
      have hzero : (0 : GadgetAction (inducedFinGraph G) → ℝ) ∘ e₂ = 0 := rfl
      rw [hA, hB, ← hzero]
      exact optConstValue_submatrix e₁ e₂ 1 (0 : GadgetAction (inducedFinGraph G) → ℝ) 1
        (gadgetA (inducedFinGraph G)) (gadgetB (inducedFinGraph G))
    rw [← hval]
    exact hacc _ hrank
  intro α enc
  exact Clique_npComplete.P_eq_NP_of_mem_P hmemP enc

/-- Helper certifying `IsBoundedRankOneInstance` and the exact value shift on
`cliqueToBoundedInstance G`. -/
private theorem cliqueToBoundedInstance_props (G : Graph)
    (hn1 : 1 ≤ cliqueNumVerts G) (hM1 : 1 ≤ cliqueNumEdges G) :
    IsBoundedRankOneInstance (cliqueToBoundedInstance G) ∧
      optContValue 1 0 ((cliqueToBoundedInstance G).2 : ℝ)
          (cliqueToBoundedInstance G).1.toGame.A (cliqueToBoundedInstance G).1.toGame.B =
        optContValue 1 0 1 (gadgetA (inducedFinGraph G)) (gadgetB (inducedFinGraph G)) +
          (((cliqueLambdaNat G : ℚ) + cliqueRhoRat G : ℚ) : ℝ) ∧
      optConstValue 1 0 ((cliqueToBoundedInstance G).2 : ℝ)
          (cliqueToBoundedInstance G).1.toGame.A (cliqueToBoundedInstance G).1.toGame.B =
        optConstValue 1 0 1 (gadgetA (inducedFinGraph G)) (gadgetB (inducedFinGraph G)) +
          (((cliqueLambdaNat G : ℚ) + cliqueRhoRat G : ℚ) : ℝ) := by
  let H := inducedFinGraph G
  have hM_H : (orderedEdgeFinset H).card = cliqueNumEdges G :=
    card_orderedEdgeFinset_inducedFinGraph G
  have hM_H1 : 1 ≤ (orderedEdgeFinset H).card := hM_H ▸ hM1
  obtain ⟨_, hwf_p, _, _, hrows_p, hcols_p, hT_eq, _, _, e₁', e₂', _, _, hA, hB⟩ :=
    cliqueToCodes_submatrix_bridge G hn1 hM1
  have hC_posQ : (0 : ℚ) < (cliqueToBoundedInstance G).2 := by
    rw [hT_eq, cliqueScaleCNat]
    positivity
  have hC_polyQ : (cliqueToBoundedInstance G).2 ≤
      10000 * ((cliqueToBoundedInstance G).1.cols : ℚ) *
        ((cliqueToBoundedInstance G).1.rows : ℚ) ^ 4 + 2 := by
    rw [hT_eq, hrows_p, hcols_p, cliqueScaleCNat, cliqueLambdaNat]
    push_cast
    linarith
  have hC_cast : ((cliqueToBoundedInstance G).2 : ℝ) =
      gadgetScaleC (cliqueNumVerts G) (orderedEdgeFinset H).card := by
    rw [hT_eq, cliqueScaleCNat, cliqueLambdaNat, gadgetScaleC_eq_poly hn1, hM_H]
    push_cast
    ring
  have hshift_cast : (((cliqueLambdaNat G : ℚ) + cliqueRhoRat G : ℚ) : ℝ) =
      gadgetLambda (cliqueNumVerts G) (orderedEdgeFinset H).card +
        gadgetRho (cliqueNumVerts G) := by
    rw [cliqueLambdaNat, cliqueRhoRat, gadgetLambda_eq_poly hn1, gadgetRho_eq, hM_H]
    push_cast
    ring
  have hbound : IsBoundedRankOneInstance (cliqueToBoundedInstance G) := by
    refine ⟨⟨hwf_p, ?_⟩, hC_posQ, hC_polyQ, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hadd : (gadgetABar H).submatrix e₁' e₂' + (gadgetBBar H).submatrix e₁' e₂' =
          (gadgetABar H + gadgetBBar H).submatrix e₁' e₂' := by ext i j; rfl
      rw [gameRank_eq, hA, hB, hadd, Matrix.rank_submatrix, ← gameRank_eq]
      exact gadgetBar_rank_eq_one hn1 H hM_H1
    · rw [hA, Matrix.submatrix_apply]
      exact (gadgetBar_entries_unit hn1 H (e₁' i) (e₂' j)).1
    · rw [hB, Matrix.submatrix_apply]
      exact (gadgetBar_entries_unit hn1 H (e₁' i) (e₂' j)).2
  have hval := gadgetBar_value_eq hn1 H hM_H1
  have hzero : (0 : GadgetAction H → ℝ) ∘ e₂' = 0 := rfl
  have hcont_sub : optContValue 1 0 ((cliqueToBoundedInstance G).2 : ℝ)
      (cliqueToBoundedInstance G).1.toGame.A (cliqueToBoundedInstance G).1.toGame.B =
      optContValue 1 0 (gadgetScaleC (cliqueNumVerts G) (orderedEdgeFinset H).card)
        (gadgetABar H) (gadgetBBar H) := by
    rw [hA, hB, hC_cast, ← hzero]
    exact optContValue_submatrix e₁' e₂' 1 (0 : GadgetAction H → ℝ)
      (gadgetScaleC (cliqueNumVerts G) (orderedEdgeFinset H).card)
      (gadgetABar H) (gadgetBBar H)
  have hconst_sub : optConstValue 1 0 ((cliqueToBoundedInstance G).2 : ℝ)
      (cliqueToBoundedInstance G).1.toGame.A (cliqueToBoundedInstance G).1.toGame.B =
      optConstValue 1 0 (gadgetScaleC (cliqueNumVerts G) (orderedEdgeFinset H).card)
        (gadgetABar H) (gadgetBBar H) := by
    rw [hA, hB, hC_cast, ← hzero]
    exact optConstValue_submatrix e₁' e₂' 1 (0 : GadgetAction H → ℝ)
      (gadgetScaleC (cliqueNumVerts G) (orderedEdgeFinset H).card)
      (gadgetABar H) (gadgetBBar H)
  exact ⟨hbound, by rw [hcont_sub, hval.1, hshift_cast], by rw [hconst_sub, hval.2, hshift_cast]⟩

/-- **Corollary `cor:bounded-hardness` (Additive hardness with `[0, 1]` payoffs, general)**
(`main.tex:659-672`): unless `P = NP`, no polynomial-time algorithm approximates
`R*_cont(0, T, A, B)` within `1 / 10` on all bounded `[0, 1]` rational rank-one games with
polynomially bounded horizon `T` and `η = 1`. -/
theorem bounded_payoff_additive_hardness (hPneNP : ¬ PEqualsNP) :
    ¬ ∃ alg : BimatrixCode × ℚ → ℚ,
      ComputableInPolyTime alg (encPair encBimatrix encRat) encRat ∧
      ∀ p : BimatrixCode × ℚ, IsBoundedRankOneInstance p →
        |(alg p : ℝ) - optContValue 1 0 (p.2 : ℝ) p.1.toGame.A p.1.toGame.B| ≤ 1 / 10 := by
  rintro ⟨alg, halg, hacc⟩
  apply hPneNP
  have hmemP : Clique ∈ P encCliqueInstance := by
    rw [mem_P]
    refine ⟨decideCliqueFromBoundedAlg alg, computableInPolyTime_decideCliqueFromBoundedAlg halg,
      fun gk ↦ ?_⟩
    rcases gk with ⟨G, k⟩
    refine clique_decider_correct G k
      (alg (cliqueToBoundedInstance G) - ((cliqueLambdaNat G : ℚ) + cliqueRhoRat G))
      fun hk3 hkn hM1 ↦ Or.inl ?_
    obtain ⟨hbd, hcont, _⟩ := cliqueToBoundedInstance_props G (by omega) hM1
    have h := hacc _ hbd
    rw [hcont] at h
    push_cast at h ⊢
    simpa only [sub_sub, add_comm] using h
  intro α enc
  exact Clique_npComplete.P_eq_NP_of_mem_P hmemP enc

/-- **Corollary `cor:bounded-hardness` (Additive hardness with `[0, 1]` payoffs, constant)**
(`main.tex:669`): the same additive-`1 / 10` hardness holds for the constant-strategy optimum. -/
theorem bounded_payoff_additive_hardness_const (hPneNP : ¬ PEqualsNP) :
    ¬ ∃ alg : BimatrixCode × ℚ → ℚ,
      ComputableInPolyTime alg (encPair encBimatrix encRat) encRat ∧
      ∀ p : BimatrixCode × ℚ, IsBoundedRankOneInstance p →
        |(alg p : ℝ) - optConstValue 1 0 (p.2 : ℝ) p.1.toGame.A p.1.toGame.B| ≤ 1 / 10 := by
  rintro ⟨alg, halg, hacc⟩
  apply hPneNP
  have hmemP : Clique ∈ P encCliqueInstance := by
    rw [mem_P]
    refine ⟨decideCliqueFromBoundedAlg alg, computableInPolyTime_decideCliqueFromBoundedAlg halg,
      fun gk ↦ ?_⟩
    rcases gk with ⟨G, k⟩
    refine clique_decider_correct G k
      (alg (cliqueToBoundedInstance G) - ((cliqueLambdaNat G : ℚ) + cliqueRhoRat G))
      fun hk3 hkn hM1 ↦ Or.inr ?_
    obtain ⟨hbd, _, hconst⟩ := cliqueToBoundedInstance_props G (by omega) hM1
    have h := hacc _ hbd
    rw [hconst] at h
    push_cast at h ⊢
    simpa only [sub_sub, add_comm] using h
  intro α enc
  exact Clique_npComplete.P_eq_NP_of_mem_P hmemP enc

/-- Helper turning a `1 / (20 C)` relative error bound on a value `V ≤ C` into an additive
`1 / 10` error bound. -/
private theorem rel_to_add_bound {G : Graph} {val est : ℝ}
    (hV : val ≤ ((cliqueToBoundedInstance G).2 : ℝ))
    (hrel : |est - val| ≤ (1 / ((20 * cliqueScaleCNat G : ℕ) : ℝ)) * val) :
    |est - val| ≤ 1 / 10 := by
  have hCpos : 0 < cliqueScaleCNat G := by unfold cliqueScaleCNat; omega
  have hCR : (0 : ℝ) < (cliqueScaleCNat G : ℝ) := Nat.cast_pos.2 hCpos
  have hT_eq : ((cliqueToBoundedInstance G).2 : ℝ) = (cliqueScaleCNat G : ℝ) := by
    simp [cliqueToBoundedInstance]
  refine hrel.trans ?_
  calc (1 / ((20 * cliqueScaleCNat G : ℕ) : ℝ)) * val
      ≤ (1 / ((20 * cliqueScaleCNat G : ℕ) : ℝ)) * (cliqueScaleCNat G : ℝ) := by
        rw [← hT_eq]; exact mul_le_mul_of_nonneg_left hV (by positivity)
    _ = 1 / 20 := by push_cast; field_simp [hCR.ne']
    _ ≤ 1 / 10 := by norm_num

/-- **Corollary `cor:bounded-hardness` (No FPTAS for bounded-payoff rank-one games, general)**
(`main.tex:669-673`): unless `P = NP`, there is no polynomial-time algorithm taking a unary
inverse-accuracy parameter `k > 0` and a bounded `[0, 1]` rank-one instance `(c, T)` that
approximates `R*_cont(0, T, A, B)` within relative error `1 / k`. -/
theorem bounded_payoff_no_fptas (hPneNP : ¬ PEqualsNP) :
    ¬ ∃ fptas : ℕ × (BimatrixCode × ℚ) → ℚ,
      ComputableInPolyTime fptas (encPair encUnary (encPair encBimatrix encRat)) encRat ∧
      ∀ k : ℕ, 0 < k → ∀ p : BimatrixCode × ℚ, IsBoundedRankOneInstance p →
        |(fptas (k, p) : ℝ) - optContValue 1 0 (p.2 : ℝ) p.1.toGame.A p.1.toGame.B| ≤
          (1 / (k : ℝ)) * optContValue 1 0 (p.2 : ℝ) p.1.toGame.A p.1.toGame.B := by
  rintro ⟨fptas, hfptas, hacc⟩
  apply hPneNP
  have hmemP : Clique ∈ P encCliqueInstance := by
    rw [mem_P]
    refine ⟨decideCliqueFromFPTAS fptas, computableInPolyTime_decideCliqueFromFPTAS hfptas,
      fun ⟨G, k⟩ ↦ clique_decider_correct G k
        (fptas (20 * cliqueScaleCNat G, cliqueToBoundedInstance G) -
          ((cliqueLambdaNat G : ℚ) + cliqueRhoRat G)) fun hk3 hkn hM1 ↦ Or.inl ?_⟩
    obtain ⟨hbd, hcont, _⟩ := cliqueToBoundedInstance_props G (by omega) hM1
    have h20Cpos : 0 < 20 * cliqueScaleCNat G := by unfold cliqueScaleCNat; omega
    have : Nonempty (Fin (cliqueToBoundedInstance G).1.rows) := ⟨⟨0, hbd.1.1.1⟩⟩
    have : Nonempty (Fin (cliqueToBoundedInstance G).1.cols) := ⟨⟨0, hbd.1.1.2.1⟩⟩
    have hTle := (optContValue_bounds_of_unit_entries (B := (cliqueToBoundedInstance G).1.toGame.B)
      (Rat.cast_pos.2 hbd.2.1).le 1 0
      (fun i j ↦ (hbd.2.2.2.1 i j).1) (fun i j ↦ (hbd.2.2.2.1 i j).2)).1.2
    have hbound10 := rel_to_add_bound hTle (hacc _ h20Cpos _ hbd)
    rw [hcont] at hbound10
    push_cast at hbound10 ⊢
    simpa only [sub_sub, add_comm] using hbound10
  intro α enc
  exact Clique_npComplete.P_eq_NP_of_mem_P hmemP enc

/-- **Corollary `cor:bounded-hardness` (No FPTAS for bounded-payoff rank-one games, constant)**
(`main.tex:669-673`): the same nonexistence of an FPTAS holds for the constant-strategy optimum. -/
theorem bounded_payoff_no_fptas_const (hPneNP : ¬ PEqualsNP) :
    ¬ ∃ fptas : ℕ × (BimatrixCode × ℚ) → ℚ,
      ComputableInPolyTime fptas (encPair encUnary (encPair encBimatrix encRat)) encRat ∧
      ∀ k : ℕ, 0 < k → ∀ p : BimatrixCode × ℚ, IsBoundedRankOneInstance p →
        |(fptas (k, p) : ℝ) - optConstValue 1 0 (p.2 : ℝ) p.1.toGame.A p.1.toGame.B| ≤
          (1 / (k : ℝ)) * optConstValue 1 0 (p.2 : ℝ) p.1.toGame.A p.1.toGame.B := by
  rintro ⟨fptas, hfptas, hacc⟩
  apply hPneNP
  have hmemP : Clique ∈ P encCliqueInstance := by
    rw [mem_P]
    refine ⟨decideCliqueFromFPTAS fptas, computableInPolyTime_decideCliqueFromFPTAS hfptas,
      fun ⟨G, k⟩ ↦ clique_decider_correct G k
        (fptas (20 * cliqueScaleCNat G, cliqueToBoundedInstance G) -
          ((cliqueLambdaNat G : ℚ) + cliqueRhoRat G)) fun hk3 hkn hM1 ↦ Or.inr ?_⟩
    obtain ⟨hbd, _, hconst⟩ := cliqueToBoundedInstance_props G (by omega) hM1
    have h20Cpos : 0 < 20 * cliqueScaleCNat G := by unfold cliqueScaleCNat; omega
    have : Nonempty (Fin (cliqueToBoundedInstance G).1.rows) := ⟨⟨0, hbd.1.1.1⟩⟩
    have : Nonempty (Fin (cliqueToBoundedInstance G).1.cols) := ⟨⟨0, hbd.1.1.2.1⟩⟩
    have hTle := (optContValue_bounds_of_unit_entries (B := (cliqueToBoundedInstance G).1.toGame.B)
      (Rat.cast_pos.2 hbd.2.1).le 1 0
      (fun i j ↦ (hbd.2.2.2.1 i j).1) (fun i j ↦ (hbd.2.2.2.1 i j).2)).2.2
    have hbound10 := rel_to_add_bound hTle (hacc _ h20Cpos _ hbd)
    rw [hconst] at hbound10
    push_cast at hbound10 ⊢
    simpa only [sub_sub, add_comm] using hbound10
  intro α enc
  exact Clique_npComplete.P_eq_NP_of_mem_P hmemP enc

end MainHardnessTheorems

end Papers.arxiv_2608_18067
