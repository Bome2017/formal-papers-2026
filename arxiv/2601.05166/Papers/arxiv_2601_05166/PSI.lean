module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized.Hardness
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Partitioned Subgraph Isomorphism (`PSI`) and `W[1]`-Hardness

Formalization of the `Partitioned Subgraph Isomorphism` (`PSI`) problem (`main.tex` line 303)
and its `W[1]`-hardness via an explicit polynomial-time reduction from `Clique`
(`Cslib.Complexity.Clique_wHard`), used as the starting problem of the Section 3 reduction to
`Left PPM` in Michal Opler, "Inapproximability of Counting Permutation Patterns"
(`arXiv:2601.05166`).

## Main definitions

* `PSIInstance`, `encPSIInstance`: instances `(G, H, c)` of `Partitioned Subgraph Isomorphism`
  with `|V_G| = k`, `|V_H| = n`, undirected edge lists `edgesG`, `edgesH`, and coloring `color`.
* `edgeAdj`, `PSI`, `PSIInstance.numEdgesG`: symmetric irreflexive adjacency, the `PSI` decision
  problem, and the undirected simple edge count `|E_G|`.
* `cliqueToPSI`: polynomial-time reduction from `Clique` to `PSI`.

## Main results

* `cliqueToPSI_mem_iff`: `cliqueToPSI x ∈ PSI ↔ x ∈ Clique`.
* `computableInPolyTime_cliqueToPSI`: `cliqueToPSI` runs in polynomial time.
* `PSI_wHard`: `PSI` is `W[1]`-hard parameterized by `|V_G| = k`.
-/

public section

namespace Papers.arxiv_2601_05166

open Cslib.Complexity Turing.MultiTapeTM

/-! ### `PSI` instances, encoding, and semantics -/

/-- An instance of `Partitioned Subgraph Isomorphism` (`PSI`, `main.tex` line 303):
a pattern graph `G` on `Fin k` with edge list `edgesG`, a host graph `H` on `Fin n` with edge
list `edgesH`, and a coloring `c : Fin n → Fin k` given by `color`. -/
@[ext]
structure PSIInstance where
  /-- Number of vertices `|V_G|` of the pattern graph `G`. -/
  k : ℕ
  /-- Edge list of the pattern graph `G` on vertex set `{0, ..., k - 1}`. -/
  edgesG : List (ℕ × ℕ)
  /-- Number of vertices `|V_H|` of the host graph `H`. -/
  n : ℕ
  /-- Edge list of the host graph `H` on vertex set `{0, ..., n - 1}`. -/
  edgesH : List (ℕ × ℕ)
  /-- Vertex coloring `c : {0, ..., n - 1} → {0, ..., k - 1}`. -/
  color : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Raw tuple representation of a `PSIInstance` used to define `encPSIInstance`. -/
@[expose] def psiRawTuple (x : PSIInstance) :
    ((ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))) × List ℕ :=
  (((x.k, x.edgesG), (x.n, x.edgesH)), x.color)

/-- Raw tuple encoding for `PSIInstance`: `k` and `n` in unary; edge lists and colors in binary. -/
@[expose] def encPSIRaw :
    (((ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))) × List ℕ) ↪ List Bool :=
  encPair
    (encPair
      (encPair encUnary (encList (encPair encNat encNat)))
      (encPair encUnary (encList (encPair encNat encNat))))
    (encList encNat)

/-- Binary bit-string encoding of `PSIInstance`. -/
@[expose] def encPSIInstance : PSIInstance ↪ List Bool where
  toFun x := encPSIRaw (psiRawTuple x)
  inj' x y h := by
    have ht := encPSIRaw.injective h
    rcases x with ⟨k₁, eG₁, n₁, eH₁, c₁⟩
    rcases y with ⟨k₂, eG₂, n₂, eH₂, c₂⟩
    simp only [psiRawTuple, Prod.mk.injEq] at ht
    rcases ht with ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, rfl⟩
    rfl

/-- Symmetric irreflexive adjacency induced by an edge list. -/
@[expose] def edgeAdj (edges : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)

/-- `edgeAdj` is decidable. -/
instance instDecidableEdgeAdj (edges : List (ℕ × ℕ)) (u v : ℕ) :
    Decidable (edgeAdj edges u v) :=
  inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

/-- `edgeAdj` is symmetric. -/
theorem edgeAdj_symm {edges : List (ℕ × ℕ)} {u v : ℕ} (h : edgeAdj edges u v) :
    edgeAdj edges v u :=
  ⟨h.1.symm, h.2.symm⟩

/-- Characterization of `edgeAdj` in terms of list membership. -/
theorem edgeAdj_iff {edges : List (ℕ × ℕ)} {u v : ℕ} :
    edgeAdj edges u v ↔ u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges) := Iff.rfl

/-- The `Partitioned Subgraph Isomorphism` (`PSI`) decision problem (`main.tex` line 303):
there exists a color-preserving homomorphism `φ : Fin x.k → Fin x.n` (automatically injective
since colors are distinct) mapping every edge of `G` to an edge of `H`. -/
@[expose] def PSI : Set PSIInstance :=
  {x | ∃ φ : Fin x.k → Fin x.n,
    (∀ u : Fin x.k, x.color.getD (φ u).val x.k = u.val) ∧
    ∀ u v : Fin x.k, edgeAdj x.edgesG u.val v.val →
      edgeAdj x.edgesH (φ u).val (φ v).val}

/-- Every `PSI` witness `φ` is injective. -/
theorem psi_witness_injective {x : PSIInstance} {φ : Fin x.k → Fin x.n}
    (hcol : ∀ u : Fin x.k, x.color.getD (φ u).val x.k = u.val) :
    Function.Injective φ := by
  intro u v huv
  apply Fin.ext
  rw [← hcol u, huv, hcol v]

/-- Number of undirected simple edges `|E_G|` of the pattern graph `G`. -/
@[expose] def PSIInstance.numEdgesG (x : PSIInstance) : ℕ :=
  ((Finset.univ : Finset (Fin x.k × Fin x.k)).filter
    fun p => p.1.val < p.2.val ∧ edgeAdj x.edgesG p.1.val p.2.val).card

/-- Characterization of `PSIInstance.numEdgesG` as a filtered cardinality. -/
theorem PSIInstance.numEdgesG_eq_card (x : PSIInstance) :
    x.numEdgesG = ((Finset.univ : Finset (Fin x.k × Fin x.k)).filter
      fun p => p.1.val < p.2.val ∧ edgeAdj x.edgesG p.1.val p.2.val).card := rfl

/-- Polynomial-time construction of a `PSIInstance` from polynomial-time components. -/
theorem computableInPolyTime_psiInstance_mk {α : Type} {encIn : α ↪ List Bool}
    {fk fn : α → ℕ} {feG feH : α → List (ℕ × ℕ)} {fc : α → List ℕ}
    (hk : ComputableInPolyTime fk encIn encUnary)
    (heG : ComputableInPolyTime feG encIn (encList (encPair encNat encNat)))
    (hn : ComputableInPolyTime fn encIn encUnary)
    (heH : ComputableInPolyTime feH encIn (encList (encPair encNat encNat)))
    (hc : ComputableInPolyTime fc encIn (encList encNat)) :
    ComputableInPolyTime (fun a => PSIInstance.mk (fk a) (feG a) (fn a) (feH a) (fc a))
      encIn encPSIInstance :=
  (((hk.prod heG).prod (hn.prod heH)).prod hc).of_enc_eq fun _ => rfl

/-- Converting a `PSIInstance` to its raw tuple representation is polynomial-time. -/
private theorem computableInPolyTime_psiRawTuple :
    ComputableInPolyTime psiRawTuple encPSIInstance encPSIRaw :=
  (ComputableInPolyTime.id' (encIn := encPSIInstance)).of_enc_eq fun _ => rfl

/-- Projecting `k` in unary from `PSIInstance` is polynomial-time. -/
theorem computableInPolyTime_psi_k :
    ComputableInPolyTime PSIInstance.k encPSIInstance encUnary :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))).comp computableInPolyTime_psiRawTuple

/-- Projecting `edgesG` from `PSIInstance` is polynomial-time. -/
theorem computableInPolyTime_psi_edgesG :
    ComputableInPolyTime PSIInstance.edgesG encPSIInstance (encList (encPair encNat encNat)) :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))).comp computableInPolyTime_psiRawTuple

/-- Projecting `n` in unary from `PSIInstance` is polynomial-time. -/
theorem computableInPolyTime_psi_n :
    ComputableInPolyTime PSIInstance.n encPSIInstance encUnary :=
  ((ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))).comp computableInPolyTime_psiRawTuple

/-- Projecting `edgesH` from `PSIInstance` is polynomial-time. -/
theorem computableInPolyTime_psi_edgesH :
    ComputableInPolyTime PSIInstance.edgesH encPSIInstance (encList (encPair encNat encNat)) :=
  ((ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.fst _ _))).comp computableInPolyTime_psiRawTuple

/-- Projecting `color` from `PSIInstance` is polynomial-time. -/
theorem computableInPolyTime_psi_color :
    ComputableInPolyTime PSIInstance.color encPSIInstance (encList encNat) :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_psiRawTuple

/-- Both `x.k` and `x.n` are bounded by `(encPSIInstance x).length`. -/
theorem psi_k_le_encLength (x : PSIInstance) : x.k ≤ (encPSIInstance x).length := by
  have h1 : (encPair (encPair encUnary (encList (encPair encNat encNat)))
      (encPair encUnary (encList (encPair encNat encNat)))
      ((x.k, x.edgesG), (x.n, x.edgesH))).length ≤ (encPSIInstance x).length := by
    simp only [encPSIInstance, encPSIRaw, psiRawTuple, Function.Embedding.coeFn_mk, length_encPair]
    omega
  have h2 : (encPair encUnary (encList (encPair encNat encNat)) (x.k, x.edgesG)).length ≤
      (encPair (encPair encUnary (encList (encPair encNat encNat)))
        (encPair encUnary (encList (encPair encNat encNat)))
        ((x.k, x.edgesG), (x.n, x.edgesH))).length := by
    simp only [length_encPair]; omega
  have h3 : (encUnary x.k).length ≤
      (encPair encUnary (encList (encPair encNat encNat)) (x.k, x.edgesG)).length := by
    simp only [length_encPair]; omega
  simpa only [encUnary_apply, List.length_replicate] using h3.trans (h2.trans h1)

/-- `x.n` is bounded by `(encPSIInstance x).length`. -/
theorem psi_n_le_encLength (x : PSIInstance) : x.n ≤ (encPSIInstance x).length := by
  have h1 : (encPair (encPair encUnary (encList (encPair encNat encNat)))
      (encPair encUnary (encList (encPair encNat encNat)))
      ((x.k, x.edgesG), (x.n, x.edgesH))).length ≤ (encPSIInstance x).length := by
    simp only [encPSIInstance, encPSIRaw, psiRawTuple, Function.Embedding.coeFn_mk, length_encPair]
    omega
  have h2 : (encPair encUnary (encList (encPair encNat encNat)) (x.n, x.edgesH)).length ≤
      (encPair (encPair encUnary (encList (encPair encNat encNat)))
        (encPair encUnary (encList (encPair encNat encNat)))
        ((x.k, x.edgesG), (x.n, x.edgesH))).length := by
    simp only [length_encPair]; omega
  have h3 : (encUnary x.n).length ≤
      (encPair encUnary (encList (encPair encNat encNat)) (x.n, x.edgesH)).length := by
    simp only [length_encPair]; omega
  simpa only [encUnary_apply, List.length_replicate] using h3.trans (h2.trans h1)

/-! ### `W[1]`-hardness of `PSI` via polynomial-time reduction from `Clique` -/

/-- Canonical trivial `PSI` yes-instance (`k = 0`). -/
@[expose] def psiTrivialYes : PSIInstance :=
  ⟨0, [], 0, [], []⟩

/-- Canonical trivial `PSI` no-instance (`k = 1`, `n = 0`). -/
@[expose] def psiTrivialNo : PSIInstance :=
  ⟨1, [], 0, [], []⟩

/-- `psiTrivialYes ∈ PSI`. -/
theorem psiTrivialYes_mem : psiTrivialYes ∈ PSI :=
  ⟨Fin.elim0, fun u => u.elim0, fun u => u.elim0⟩

/-- `psiTrivialNo ∉ PSI`. -/
theorem psiTrivialNo_not_mem : psiTrivialNo ∉ PSI := by
  rintro ⟨φ, -, -⟩
  exact Fin.elim0 (φ ⟨0, by decide⟩)

/-- Build the `PSI` instance for `Clique` when `1 ≤ k ≤ |V|` (`V = G.distinctVertices`):
`G_pat = K_k`, and `H` consists of `k` color classes each copying `V`, with cross-class edges
matching edges of `x.graph`. -/
@[expose] def cliqueToPSICore (G : Graph) (k : ℕ) : PSIInstance :=
  let V := G.distinctVertices
  let M := V.length
  let edgesG := (List.range k).flatMap fun u =>
    ((List.range k).filter fun v => decide (u < v)).map fun v => (u, v)
  let edgesH := (List.range k).flatMap fun u =>
    ((List.range k).filter fun v => decide (u < v)).flatMap fun v =>
      (List.range M).flatMap fun a =>
        ((List.range M).filter fun b => G.adjBool (V.getD a 0) (V.getD b 0)).map fun b =>
          (u * M + a, v * M + b)
  let color := (List.range (k * M)).map fun idx => idx / M
  ⟨k, edgesG, k * M, edgesH, color⟩

/-- Polynomial-time reduction from `Clique` to `PSI`. -/
@[expose] def cliqueToPSI (x : CliqueInstance) : PSIInstance :=
  let M := x.graph.distinctVertices.length
  if decide (x.m = 0) then psiTrivialYes
  else if decide (x.m ≤ M) then cliqueToPSICore x.graph (min x.m M)
  else psiTrivialNo

private theorem cliqueToPSICore_edgeG_iff (G : Graph) (k : ℕ) {u v : ℕ}
    (hu : u < k) (hv : v < k) :
    edgeAdj (cliqueToPSICore G k).edgesG u v ↔ u ≠ v := by
  constructor
  · exact fun h => h.1
  · intro hne
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      simp only [cliqueToPSICore, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq, Prod.mk.injEq]
      exact ⟨u, hu, v, ⟨hv, hlt⟩, rfl, rfl⟩
    · right
      simp only [cliqueToPSICore, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq, Prod.mk.injEq]
      exact ⟨v, hv, u, ⟨hu, hgt⟩, rfl, rfl⟩

private theorem cliqueToPSICore_edgeH_iff (G : Graph) (k : ℕ) {u v a b : ℕ}
    (hu : u < k) (hv : v < k)
    (ha : a < G.distinctVertices.length) (hb : b < G.distinctVertices.length) :
    let M := G.distinctVertices.length
    edgeAdj (cliqueToPSICore G k).edgesH (u * M + a) (v * M + b) ↔
      u ≠ v ∧ G.toSimpleGraph.Adj (G.distinctVertices.getD a 0) (G.distinctVertices.getD b 0) := by
  set V := G.distinctVertices
  set M := V.length
  have hM : 0 < M := Nat.pos_of_ne_zero (by omega)
  have hdiv (c d : ℕ) (hd : d < M) : (c * M + d) / M = c := by
    rw [Nat.mul_comm c M, Nat.mul_add_div hM, Nat.div_eq_of_lt hd, Nat.add_zero]
  have hmod (c d : ℕ) (hd : d < M) : (c * M + d) % M = d := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]
  have hmem (x y : ℕ) : (x, y) ∈ (cliqueToPSICore G k).edgesH ↔
      ∃ u' < k, ∃ v' < k, u' < v' ∧ ∃ a' < M, ∃ b' < M,
        G.toSimpleGraph.Adj (V.getD a' 0) (V.getD b' 0) ∧
        u' * M + a' = x ∧ v' * M + b' = y := by
    simp only [cliqueToPSICore, V, M, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨u', hu', v', ⟨hv', huv'⟩, a', ha', b', ⟨hb', hadj⟩, h1, h2⟩
      exact ⟨u', hu', v', hv', huv', a', ha', b', hb', hadj, h1, h2⟩
    · rintro ⟨u', hu', v', hv', huv', a', ha', b', hb', hadj, h1, h2⟩
      exact ⟨u', hu', v', ⟨hv', huv'⟩, a', ha', b', ⟨hb', hadj⟩, h1, h2⟩
  constructor
  · rintro ⟨hne, hdir | hdir⟩
    · obtain ⟨u', _, v', _, huv', a', ha', b', hb', hadj, h1, h2⟩ := (hmem _ _).mp hdir
      have hu' : u' = u := by rw [← hdiv u' a' ha', h1, hdiv u a ha]
      have ha'e : a' = a := by rw [← hmod u' a' ha', h1, hmod u a ha]
      have hv' : v' = v := by rw [← hdiv v' b' hb', h2, hdiv v b hb]
      have hb'e : b' = b := by rw [← hmod v' b' hb', h2, hmod v b hb]
      subst hu' ha'e hv' hb'e
      exact ⟨Nat.ne_of_lt huv', hadj⟩
    · obtain ⟨u', _, v', _, huv', a', ha', b', hb', hadj, h1, h2⟩ := (hmem _ _).mp hdir
      have hu' : u' = v := by rw [← hdiv u' a' ha', h1, hdiv v b hb]
      have ha'e : a' = b := by rw [← hmod u' a' ha', h1, hmod v b hb]
      have hv' : v' = u := by rw [← hdiv v' b' hb', h2, hdiv u a ha]
      have hb'e : b' = a := by rw [← hmod v' b' hb', h2, hmod u a ha]
      subst hu' ha'e hv' hb'e
      exact ⟨Nat.ne_of_gt huv', hadj.symm⟩
  · rintro ⟨huv, hadj⟩
    have hne : u * M + a ≠ v * M + b := fun h =>
      huv (by rw [← hdiv u a ha, h, hdiv v b hb])
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · left
      exact (hmem _ _).mpr ⟨u, hu, v, hv, hlt, a, ha, b, hb, hadj, rfl, rfl⟩
    · right
      exact (hmem _ _).mpr ⟨v, hv, u, hu, hgt, b, hb, a, ha, hadj.symm, rfl, rfl⟩

/-- `cliqueToPSI` faithfully reduces `Clique` to `PSI`. -/
theorem cliqueToPSI_mem_iff (x : CliqueInstance) :
    cliqueToPSI x ∈ PSI ↔ x ∈ Clique := by
  set V := x.graph.distinctVertices
  set M := V.length
  unfold cliqueToPSI
  by_cases hm0 : x.m = 0
  · simp only [hm0, decide_true, ↓reduceIte]
    refine ⟨fun _ => ?_, fun _ => psiTrivialYes_mem⟩
    rw [mem_Clique_iff]
    exact ⟨∅, by simp, by simp [SimpleGraph.isNClique_iff, hm0]⟩
  · by_cases hmM : x.m ≤ M
    · have hmM' : x.m ≤ x.graph.distinctVertices.length := hmM
      have hmin : min x.m x.graph.distinctVertices.length = x.m := Nat.min_eq_left hmM'
      simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, hmM', decide_true, hmin]
      have hM : 0 < M := by omega
      constructor
      · rintro ⟨φ, hcol, hedge⟩
        rw [mem_Clique_iff]
        have hdiv (u : Fin x.m) : (φ u).val / M = u.val := by
          have hlt := (φ u).isLt
          have hc := hcol u
          dsimp only [cliqueToPSICore] at hc hlt
          rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map,
            List.getElem_range] at hc
          exact hc
        let f : Fin x.m → ℕ := fun u => V.getD ((φ u).val % M) 0
        have hf_adj : ∀ u v : Fin x.m, u ≠ v → x.graph.toSimpleGraph.Adj (f u) (f v) := by
          intro u v huv
          have hG : edgeAdj (cliqueToPSICore x.graph x.m).edgesG u.val v.val :=
            (cliqueToPSICore_edgeG_iff x.graph x.m u.isLt v.isLt).mpr (fun h => huv (Fin.ext h))
          have hH := hedge u v hG
          have hu_eq : (φ u).val = u.val * M + (φ u).val % M := by
            have := Nat.div_add_mod (φ u).val M; rw [hdiv u] at this; linarith
          have hv_eq : (φ v).val = v.val * M + (φ v).val % M := by
            have := Nat.div_add_mod (φ v).val M; rw [hdiv v] at this; linarith
          rw [hu_eq, hv_eq] at hH
          exact ((cliqueToPSICore_edgeH_iff x.graph x.m u.isLt v.isLt
            (Nat.mod_lt _ hM) (Nat.mod_lt _ hM)).mp hH).2
        have hf_inj : Function.Injective f := by
          intro u v h
          by_contra hne
          exact (hf_adj u v hne).ne h
        refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
        · intro w hw
          obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hw
          have hlt : (φ u).val % M < V.length := Nat.mod_lt _ hM
          dsimp only [f]
          rw [List.getD_eq_getElem _ _ hlt]
          exact Graph.mem_distinctVertices.mp (List.getElem_mem hlt)
        · intro w₁ hw₁ w₂ hw₂ hne
          obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hw₁
          obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp hw₂
          exact hf_adj u₁ u₂ (fun h => hne (by rw [h]))
        · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      · intro hx
        rw [mem_Clique_iff] at hx
        obtain ⟨S, hS_sub, hS_clq, hS_card⟩ := hx
        let e : Fin x.m ≃ S := (S.equivFinOfCardEq hS_card).symm
        have hmemV (u : Fin x.m) : (e u).1 ∈ V :=
          Graph.mem_distinctVertices.mpr (hS_sub (e u).1 (e u).2)
        let idx (u : Fin x.m) : ℕ := V.idxOf (e u).1
        have hidx_lt (u : Fin x.m) : idx u < M := List.idxOf_lt_length_iff.mpr (hmemV u)
        have hidx_get (u : Fin x.m) : V.getD (idx u) 0 = (e u).1 := by
          rw [List.getD_eq_getElem _ _ (hidx_lt u)]
          exact List.getElem_idxOf (hidx_lt u)
        let φ : Fin (cliqueToPSICore x.graph x.m).k → Fin (cliqueToPSICore x.graph x.m).n :=
          fun u => ⟨u.val * M + idx u, by
            change u.val * M + idx u < x.m * M
            have h1 : (u.val + 1) * M ≤ x.m * M := Nat.mul_le_mul_right M u.isLt
            have h2 := hidx_lt u
            have h3 : (u.val + 1) * M = u.val * M + M := by ring
            omega⟩
        refine ⟨φ, ?_, ?_⟩
        · intro u
          have hlt := (φ u).isLt
          dsimp only [cliqueToPSICore] at hlt ⊢
          rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map,
            List.getElem_range]
          dsimp only [φ]
          rw [Nat.mul_comm u.val M, Nat.mul_add_div hM, Nat.div_eq_of_lt (hidx_lt u), Nat.add_zero]
        · intro u v hG
          have huv : u.val ≠ v.val := hG.1
          have hneS : (e u).1 ≠ (e v).1 := fun h =>
            huv (congrArg Fin.val (e.injective (Subtype.ext h)))
          have hadj : x.graph.toSimpleGraph.Adj (e u).1 (e v).1 := hS_clq (e u).2 (e v).2 hneS
          rw [← hidx_get u, ← hidx_get v] at hadj
          exact (cliqueToPSICore_edgeH_iff x.graph x.m u.isLt v.isLt (hidx_lt u) (hidx_lt v)).mpr
            ⟨huv, hadj⟩
    · have hmM' : ¬(x.m ≤ x.graph.distinctVertices.length) := hmM
      simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte, hmM']
      refine ⟨fun h => (psiTrivialNo_not_mem h).elim, fun hx => ?_⟩
      rw [mem_Clique_iff] at hx
      obtain ⟨S, hS_sub, -, hS_card⟩ := hx
      have hsub : S ⊆ x.graph.vertices.toFinset := fun v hv =>
        List.mem_toFinset.mpr (hS_sub v hv)
      have hle : S.card ≤ M := by
        calc S.card ≤ x.graph.vertices.toFinset.card := Finset.card_le_card hsub
          _ = M := (Graph.length_distinctVertices x.graph).symm
      omega

/-- Parameter bound of `cliqueToPSI`: `(cliqueToPSI x).k ≤ x.m + 1`. -/
theorem cliqueToPSI_k_le (x : CliqueInstance) : (cliqueToPSI x).k ≤ x.m + 1 := by
  unfold cliqueToPSI
  dsimp only
  split_ifs
  · simp [psiTrivialYes]
  · simp only [cliqueToPSICore]; omega
  · simp [psiTrivialNo]

private theorem computableInPolyTime_cliqueEdgesG :
    ComputableInPolyTime
      (fun p : Graph × ℕ => (cliqueToPSICore p.1 p.2).edgesG)
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
  let encP := encPair encGraph encUnary
  have hP_k : ComputableInPolyTime (fun p : Graph × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  dsimp only [cliqueToPSICore]
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hP_k) ?_
  have hq1 : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1) (encPair encP encUnary)
      encP := ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2) (encPair encP encUnary)
      encUnary := ComputableInPolyTime.snd _ _
  have hfilt : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => (List.range q.1.2).filter fun v => decide (q.2 < v))
      (encPair encP encUnary) (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp (hP_k.comp hq1))
      (ComputableInPolyTime.unary_lt' (hu.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  exact (ComputableInPolyTime.unary_to_binary.comp
    (hu.comp (ComputableInPolyTime.fst _ _))).prod
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))

private theorem computableInPolyTime_cliqueEdgesH_inner :
    ComputableInPolyTime
      (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ =>
        let G := q.1.1.1.1
        let V := G.distinctVertices
        let M := V.length
        ((List.range M).filter fun b => G.adjBool (V.getD q.2 0) (V.getD b 0)).map fun b =>
          (q.1.1.2 * M + q.2, q.1.2 * M + b))
      (encPair (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary)
      (encList (encPair encNat encNat)) := by
  let enc3 := encPair (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary
  have h3_G : ComputableInPolyTime (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) enc3
      encGraph :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have h3_u : ComputableInPolyTime (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) enc3
      encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have h3_v : ComputableInPolyTime (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) enc3
      encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have h3_a : ComputableInPolyTime (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ => q.2) enc3 encUnary :=
    ComputableInPolyTime.snd _ _
  have h3_V := Graph.computableInPolyTime_distinctVertices.comp h3_G
  have h3_M := (ComputableInPolyTime.length_list encNat).comp h3_V
  have hblist : ComputableInPolyTime
      (fun q : (((Graph × ℕ) × ℕ) × ℕ) × ℕ =>
        (List.range q.1.1.1.1.distinctVertices.length).filter fun b =>
          q.1.1.1.1.adjBool (q.1.1.1.1.distinctVertices.getD q.2 0)
            (q.1.1.1.1.distinctVertices.getD b 0))
      enc3 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp h3_M) ?_
    have h4_3 := ComputableInPolyTime.fst enc3 encUnary
    have h4_b := ComputableInPolyTime.snd enc3 encUnary
    have h4_V := h3_V.comp h4_3
    have h4_Va := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat)
      (0 : ℕ)).comp (h4_V.prod (h3_a.comp h4_3))
    have h4_Vb := (ComputableInPolyTime.listGetD (encA := encNat) (encL := encList encNat)
      (0 : ℕ)).comp (h4_V.prod h4_b)
    exact Graph.computableInPolyTime_adjBool_comp (h3_G.comp h4_3) h4_Va h4_Vb
  refine ComputableInPolyTime.mapWithInput hblist ?_
  have h4_3 := ComputableInPolyTime.fst enc3 encUnary
  have h4_b := ComputableInPolyTime.snd enc3 encUnary
  have h4_M := h3_M.comp h4_3
  have hx := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((h3_u.comp h4_3).prod h4_M)).prod (h3_a.comp h4_3)))
  have hy := ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp ((h3_v.comp h4_3).prod h4_M)).prod h4_b))
  exact hx.prod hy

private theorem computableInPolyTime_cliqueEdgesH :
    ComputableInPolyTime
      (fun p : Graph × ℕ => (cliqueToPSICore p.1 p.2).edgesH)
      (encPair encGraph encUnary) (encList (encPair encNat encNat)) := by
  let encP := encPair encGraph encUnary
  have hP_G : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encP encGraph :=
    ComputableInPolyTime.fst _ _
  have hP_k : ComputableInPolyTime (fun p : Graph × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hP_M := (ComputableInPolyTime.length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp hP_G)
  dsimp only [cliqueToPSICore]
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hP_k) ?_
  let enc1 := encPair encP encUnary
  have h1_p := ComputableInPolyTime.fst encP encUnary
  have h1_u := ComputableInPolyTime.snd encP encUnary
  have h1_vlist : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => (List.range q.1.2).filter fun v => decide (q.2 < v))
      enc1 (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp (hP_k.comp h1_p))
      (ComputableInPolyTime.unary_lt' (h1_u.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  refine ComputableInPolyTime.flatMapWithInput h1_vlist ?_
  have h2_p := h1_p.comp (ComputableInPolyTime.fst enc1 encUnary)
  exact ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp (hP_M.comp h2_p)) computableInPolyTime_cliqueEdgesH_inner

private theorem computableInPolyTime_cliqueToPSICore :
    ComputableInPolyTime
      (fun p : Graph × ℕ => cliqueToPSICore p.1 p.2)
      (encPair encGraph encUnary) encPSIInstance := by
  let encP := encPair encGraph encUnary
  have hP_G : ComputableInPolyTime (fun p : Graph × ℕ => p.1) encP encGraph :=
    ComputableInPolyTime.fst _ _
  have hP_k : ComputableInPolyTime (fun p : Graph × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hP_M := (ComputableInPolyTime.length_list encNat).comp
    (Graph.computableInPolyTime_distinctVertices.comp hP_G)
  have hN : ComputableInPolyTime (fun p : Graph × ℕ => p.2 * p.1.distinctVertices.length)
      encP encUnary :=
    ComputableInPolyTime.unary_mul.comp (hP_k.prod hP_M)
  have hColor : ComputableInPolyTime
      (fun p : Graph × ℕ => (cliqueToPSICore p.1 p.2).color) encP (encList encNat) := by
    dsimp only [cliqueToPSICore]
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
    exact ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_div.comp
        ((ComputableInPolyTime.snd encP encUnary).prod
          (hP_M.comp (ComputableInPolyTime.fst encP encUnary))))
  exact computableInPolyTime_psiInstance_mk hP_k computableInPolyTime_cliqueEdgesG hN
    computableInPolyTime_cliqueEdgesH hColor

/-- `cliqueToPSI` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToPSI :
    ComputableInPolyTime cliqueToPSI encCliqueInstance encPSIInstance := by
  have hG : ComputableInPolyTime CliqueInstance.graph encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime ComputableInPolyTime.id'
  have hm : ComputableInPolyTime CliqueInstance.m encCliqueInstance encNat :=
    encCliqueInstance_m_polyTime ComputableInPolyTime.id'
  have hV : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices)
      encCliqueInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hM : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hk_min : ComputableInPolyTime
      (fun x : CliqueInstance => min x.m x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.binary_min_unary' hM hm).of_enc_eq fun x => by
      simp [Nat.min_comm]
  have hc0 : ComputableInPolyTime (fun x : CliqueInstance => decide (x.m = 0))
      encCliqueInstance encBool :=
    ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0)
  have hcM : ComputableInPolyTime
      (fun x : CliqueInstance => decide (x.m ≤ x.graph.distinctVertices.length))
      encCliqueInstance encBool :=
    ComputableInPolyTime.binary_le.comp (hm.prod (ComputableInPolyTime.unary_to_binary.comp hM))
  have hres := ComputableInPolyTime.ite hc0
    (ComputableInPolyTime.const psiTrivialYes)
    (ComputableInPolyTime.ite hcM (computableInPolyTime_cliqueToPSICore.comp (hG.prod hk_min))
      (ComputableInPolyTime.const psiTrivialNo))
  refine hres.of_enc_eq fun x => ?_
  unfold cliqueToPSI
  rfl

/-- `Clique` fpt-reduces to `PSI` parameterized by `|V_G| = k`. -/
theorem fptReducible_Clique_PSI :
    FPTReducible encCliqueInstance encPSIInstance (·.m) (·.k) Clique PSI :=
  FPTReducible.of_computableInPolyTime computableInPolyTime_cliqueToPSI
    (h := fun m => m + 1) cliqueToPSI_k_le (fun x => (cliqueToPSI_mem_iff x).symm)

/-- **`PSI` is `W[1]`-hard** parameterized by the number of vertices `k = |V_G|` of the pattern
graph `G`. -/
theorem PSI_wHard : WHard 1 encPSIInstance (·.k) PSI :=
  Clique_wHard.trans fptReducible_Clique_PSI

end Papers.arxiv_2601_05166
