module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov, Aleks Kissinger, "Efficient
   Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus", arXiv:2603.06764,
   https://arxiv.org/abs/2603.06764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06764.CircuitGates
public import Papers.arxiv_2603_06764.GFlow
public import Papers.arxiv_2603_06764.ZXCalculus

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Circuit Compilation to Open Graph-Like ZX-Diagrams with Extended GFlow

Formalization of gate-by-gate compilation of Clifford + arbitrary `Z`-phase circuits into open
graph-like ZX-diagrams equipped with an explicit layered `ExtendedGFlow`, and exact basis-state
plugging (`plugBasisStates`) reducing open-diagram amplitude evaluation to a closed induced
`GraphLikeZX` diagram, supporting Algorithm 1 (`sim-algorithm`, `main.tex:211-222`) and
Corollaries `naive-sim-corollary` and `t-count-corollary` (`main.tex:329-345`) of Fedor Kuyanov
and Aleks Kissinger, *Efficient Classical Simulation of Low-Rank-Width Quantum Circuits Using
ZX-Calculus* (`arXiv:2603.06764`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2603_06764.OpenGraphLikeZX`, `Papers.arxiv_2603_06764.CompiledZX`,
  `Papers.arxiv_2603_06764.compileCircuit`: gate-by-gate compilation to an open graph-like
  ZX-diagram with explicit layered `ExtendedGFlow`.
* `Papers.arxiv_2603_06764.pluggedDiagram`, `Papers.arxiv_2603_06764.pluggedScalar`:
  exact basis-state plugging `⟨y | D | x⟩` reducing open-diagram amplitude evaluation to a closed
  induced `GraphLikeZX` diagram.

## Main results

* `Papers.arxiv_2603_06764.compileCircuit_evalMatrix`: exact amplitude equality between the
  compiled ZX-diagram and `Cslib.Quantum.Circuit.run`.
* `Papers.arxiv_2603_06764.compileCircuit_nonCliffordCount_le`: the compiled ZX-diagram has at
  most `nonCliffordCount C` non-Clifford spiders.
* `Papers.arxiv_2603_06764.evalMatrix_eq_pluggedScalar_mul_evalUnnorm`: exact reduction from open
  diagram amplitudes to closed induced `GraphLikeZX.evalUnnorm`.
* `Papers.arxiv_2603_06764.exists_perm_pluggedDiagram_linearWidth_le`: restricting any vertex
  ordering of the open diagram to interior vertices does not increase linear rank-width.
-/

public section

namespace Papers.arxiv_2603_06764

open Cslib.Quantum GraphLikeZX Matrix

/-! ### Open Graph-Like ZX-Diagrams and Layered `ExtendedGFlow` Compilation -/

/-- An open graph-like ZX-diagram on `Fin numVerts` with `n` input vertices `inp`, `n` output
vertices `out`, and an explicit global normalization scalar `scalar`. -/
structure OpenGraphLikeZX (n : ℕ) where
  /-- Number of spiders in the open diagram. -/
  numVerts : ℕ
  /-- Underlying closed graph-like ZX-diagram `(G, α)`. -/
  diag : GraphLikeZX (Fin numVerts)
  /-- Input vertex embedding `Fin n ↪ Fin numVerts`. -/
  inp : Fin n ↪ Fin numVerts
  /-- Output vertex embedding `Fin n ↪ Fin numVerts`. -/
  out : Fin n ↪ Fin numVerts
  /-- Explicit global normalization scalar `(1/√2)^k`. -/
  scalar : ℂ

namespace OpenGraphLikeZX

/-- Underlying `OpenGraph` `(G, I, O)` of an `OpenGraphLikeZX`. -/
def toOpenGraph {n : ℕ} (D : OpenGraphLikeZX n) : OpenGraph (Fin D.numVerts) where
  graph := D.diag.graph
  inputs := Finset.univ.image D.inp
  outputs := Finset.univ.image D.out

/-- The underlying graph of `D.toOpenGraph` is `D.diag.graph`. -/
theorem toOpenGraph_graph {n : ℕ} (D : OpenGraphLikeZX n) :
    D.toOpenGraph.graph = D.diag.graph := by
  exact rfl

theorem card_outputs {n : ℕ} (D : OpenGraphLikeZX n) : D.toOpenGraph.outputs.card = n := by
  unfold toOpenGraph
  rw [Finset.card_image_of_injective _ D.out.injective, Finset.card_fin]

/-- Exact linear-map matrix entry `⟨y | D | x⟩` of an open graph-like ZX-diagram. -/
noncomputable def evalMatrix {n : ℕ} (D : OpenGraphLikeZX n) (y x : Fin n → ZMod 2) : ℂ :=
  D.scalar * ∑ z : Fin D.numVerts → ZMod 2,
    if (∀ q, z (D.inp q) = x q) ∧ (∀ q, z (D.out q) = y q)
    then D.diag.subdiagramWeight Finset.univ z
    else 0

/-- Number of non-Clifford spiders in `D`. -/
noncomputable def nonCliffordCount {n : ℕ} (D : OpenGraphLikeZX n) : ℕ :=
  let _ : DecidablePred (fun v : Fin D.numVerts => IsCliffordPhase (D.diag.phase v)) :=
    fun _ => Classical.propDecidable _
  (Finset.univ.filter fun v => ¬ IsCliffordPhase (D.diag.phase v)).card

end OpenGraphLikeZX

/-- Compiled open graph-like ZX-diagram equipped with an explicit layered `ExtendedGFlow` whose
strict partial order is induced by a layer function with all outputs at `topLayer`. -/
structure CompiledZX (n : ℕ) where
  /-- Compiled open graph-like ZX-diagram. -/
  D : OpenGraphLikeZX n
  /-- Strict partial order top layer (assigned to all output vertices). -/
  topLayer : ℕ
  /-- Layer assignment `Fin D.numVerts → ℕ`. -/
  layer : Fin D.numVerts → ℕ
  /-- Explicit extended gflow on `D.toOpenGraph`. -/
  gflow : ExtendedGFlow D.toOpenGraph
  /-- The gflow strict order is precisely strict increase of `layer`. -/
  lt_iff : ∀ u v, gflow.lt u v ↔ layer u < layer v
  /-- Every output vertex sits at `topLayer`. -/
  out_layer : ∀ q, layer (D.out q) = topLayer
  /-- Every non-output vertex sits strictly below `topLayer`. -/
  nonout_layer : ∀ v, v ∉ D.toOpenGraph.outputs → layer v < topLayer

/-- Identity `n`-qubit compiled ZX-diagram (empty circuit `[]`). -/
noncomputable def CompiledZX.id (n : ℕ) : CompiledZX n :=
  let D : OpenGraphLikeZX n :=
    { numVerts := n
      diag := { graph := ⊥, phase := fun _ => 0 }
      inp := Function.Embedding.refl _
      out := Function.Embedding.refl _
      scalar := 1 }
  have hout : D.toOpenGraph.outputs = Finset.univ := by
    ext v; simp [OpenGraphLikeZX.toOpenGraph, D]
  have hv_out : ∀ v : Fin n, v ∈ D.toOpenGraph.outputs := fun v => by
    rw [hout]; exact Finset.mem_univ v
  { D := D
    topLayer := 0
    layer := fun _ => 0
    gflow :=
      { corr := fun v => absurd (hv_out v.1) v.2
        corr_nonempty := fun v => absurd (hv_out v.1) v.2
        corr_subset_compl_inputs := fun v => absurd (hv_out v.1) v.2
        lt := fun _ _ => False
        lt_irrefl := fun _ h => h
        lt_trans := fun {_ _ _} h _ => False.elim h
        plane := fun v => absurd (hv_out v.1) v.2
        corr_order := fun v => absurd (hv_out v.1) v.2
        odd_order := fun v => absurd (hv_out v.1) v.2
        xy_cond := fun v => absurd (hv_out v.1) v.2
        xz_cond := fun v => absurd (hv_out v.1) v.2
        yz_cond := fun v => absurd (hv_out v.1) v.2 }
    lt_iff := fun _ _ => by simp
    out_layer := fun _ => rfl
    nonout_layer := fun v hv => absurd (hv_out v) hv }

/-- Append a `Z`-phase rotation `R_Z(θ)` on qubit `q` by adding `θ` to `D.out q`. -/
noncomputable def CompiledZX.applyRZ {n : ℕ} (S : CompiledZX n) (q : Fin n) (θ : ℝ) :
    CompiledZX n :=
  let D' : OpenGraphLikeZX n :=
    { numVerts := S.D.numVerts
      diag :=
        { graph := S.D.diag.graph
          phase := fun v => if v = S.D.out q then S.D.diag.phase v + θ else S.D.diag.phase v }
      inp := S.D.inp
      out := S.D.out
      scalar := S.D.scalar }
  { D := D'
    topLayer := S.topLayer
    layer := S.layer
    gflow := S.gflow
    lt_iff := S.lt_iff
    out_layer := S.out_layer
    nonout_layer := S.nonout_layer }

/-- Toggle a single edge `{u, v}` (`u ≠ v`) in a `SimpleGraph`. -/
def toggleEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (G.Adj a b ↔ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))
  symm := ⟨fun a b => by
    rintro ⟨hne, h⟩
    exact ⟨hne.symm, by
      rw [G.adj_comm, and_comm (a := b = u), and_comm (a := b = v), or_comm]
      exact h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Append a `CZ` gate on distinct qubits `q₁ ≠ q₂` by toggling the Hadamard edge between `out q₁`
and `out q₂`, leaving the layered `ExtendedGFlow` intact. -/
noncomputable def CompiledZX.applyCZ {n : ℕ} (S : CompiledZX n) (q₁ q₂ : Fin n) (_ : q₁ ≠ q₂) :
    CompiledZX n :=
  let u := S.D.out q₁
  let v := S.D.out q₂
  let D' : OpenGraphLikeZX n :=
    { numVerts := S.D.numVerts
      diag :=
        { graph := toggleEdge S.D.diag.graph u v
          phase := S.D.diag.phase }
      inp := S.D.inp
      out := S.D.out
      scalar := S.D.scalar }
  have hodd_nonout : ∀ (T : Finset (Fin S.D.numVerts)) (w : Fin S.D.numVerts),
      w ∉ S.D.toOpenGraph.outputs →
        (w ∈ oddNeighborhood D'.toOpenGraph.graph T ↔
          w ∈ oddNeighborhood S.D.toOpenGraph.graph T) := fun T w hw => by
    classical
    rw [mem_oddNeighborhood_iff, mem_oddNeighborhood_iff]
    have hwu : w ≠ u := fun h => hw (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ q₁))
    have hwv : w ≠ v := fun h => hw (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ q₂))
    have hcard :
        (T.filter fun a => D'.toOpenGraph.graph.Adj w a).card =
        (T.filter fun a => S.D.toOpenGraph.graph.Adj w a).card := by
      congr 1
      ext a
      rw [Finset.mem_filter, Finset.mem_filter]
      change (a ∈ T ∧ (w ≠ a ∧ (S.D.diag.graph.Adj w a ↔ ¬ ((w = u ∧ a = v) ∨ (w = v ∧ a = u))))) ↔
        a ∈ T ∧ S.D.diag.graph.Adj w a
      simp only [hwu, hwv, false_and, or_self, not_false_eq_true, iff_true]
      exact ⟨fun ⟨hT, _, hadj⟩ => ⟨hT, hadj⟩, fun ⟨hT, hadj⟩ => ⟨hT, hadj.ne, hadj⟩⟩
    rw [hcard]
  { D := D'
    topLayer := S.topLayer
    layer := S.layer
    gflow :=
      { corr := S.gflow.corr
        corr_nonempty := S.gflow.corr_nonempty
        corr_subset_compl_inputs := S.gflow.corr_subset_compl_inputs
        lt := S.gflow.lt
        lt_irrefl := S.gflow.lt_irrefl
        lt_trans := S.gflow.lt_trans
        plane := S.gflow.plane
        corr_order := S.gflow.corr_order
        odd_order := fun i {j} hj => by
          by_cases hjO : j ∈ S.D.toOpenGraph.outputs
          · right
            rw [S.lt_iff]
            rcases Finset.mem_image.mp hjO with ⟨q', _, rfl⟩
            rw [S.out_layer q']
            exact S.nonout_layer i.1 i.2
          · exact S.gflow.odd_order i ((hodd_nonout _ j hjO).mp hj)
        xy_cond := fun i hpl => by
          have h := S.gflow.xy_cond i hpl
          exact ⟨h.1, (hodd_nonout _ i.1 i.2).mpr h.2⟩
        xz_cond := fun i hpl => by
          have h := S.gflow.xz_cond i hpl
          exact ⟨h.1, (hodd_nonout _ i.1 i.2).mpr h.2⟩
        yz_cond := fun i hpl => by
          have h := S.gflow.yz_cond i hpl
          exact ⟨h.1, fun hm => h.2 ((hodd_nonout _ i.1 i.2).mp hm)⟩ }
    lt_iff := S.lt_iff
    out_layer := S.out_layer
    nonout_layer := S.nonout_layer }

/-- Graph obtained by attaching one fresh vertex `Fin.last m` with a single edge to
`v₀.castSucc`. -/
def attachLeafGraph {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ : Fin m) :
    SimpleGraph (Fin (m + 1)) where
  Adj a b :=
    Fin.lastCases
      (Fin.lastCases False (fun j => j = v₀) b)
      (fun i => Fin.lastCases (i = v₀) (fun j => G.Adj i j) b)
      a
  symm := ⟨fun a b => by
    refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b <;>
      simp [G.adj_comm]⟩
  loopless := ⟨fun a => by
    refine Fin.lastCases ?_ (fun i => ?_) a <;> simp⟩

private lemma attachLeafGraph_cast_cast {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ i j : Fin m) :
    (attachLeafGraph G v₀).Adj i.castSucc j.castSucc ↔ G.Adj i j := by
  simp [attachLeafGraph]

private lemma attachLeafGraph_cast_last {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ i : Fin m) :
    (attachLeafGraph G v₀).Adj i.castSucc (Fin.last m) ↔ i = v₀ := by
  simp [attachLeafGraph]

private lemma attachLeafGraph_last_cast {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ j : Fin m) :
    (attachLeafGraph G v₀).Adj (Fin.last m) j.castSucc ↔ j = v₀ := by
  simp [attachLeafGraph]

private lemma attachLeafGraph_last_last {m : ℕ} (G : SimpleGraph (Fin m)) (v₀ : Fin m) :
    ¬ (attachLeafGraph G v₀).Adj (Fin.last m) (Fin.last m) := by
  simp [attachLeafGraph]

/-- Append a Hadamard gate `H` on qubit `q` by attaching a fresh `0`-phase output spider
`Fin.last numVerts` to `out q`, updating `corr(old_q) := {v_new}` in the `XY` plane. -/
noncomputable def CompiledZX.applyHadamard {n : ℕ} (S : CompiledZX n) (q : Fin n) :
    CompiledZX n :=
  let m := S.D.numVerts
  let oldQ : Fin m := S.D.out q
  let vNew : Fin (m + 1) := Fin.last m
  let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  let out' : Fin n ↪ Fin (m + 1) :=
    ⟨fun q' => if q' = q then vNew else (S.D.out q').castSucc, fun a b h => by
      by_cases ha : a = q <;> by_cases hb : b = q
      · exact ha.trans hb.symm
      · simp only [ha, hb, ↓reduceIte, vNew] at h
        exact absurd h.symm (Fin.castSucc_ne_last _)
      · simp only [ha, hb, ↓reduceIte, vNew] at h
        exact absurd h (Fin.castSucc_ne_last _)
      · simp only [ha, hb, ↓reduceIte] at h
        exact S.D.out.injective (Fin.castSucc_injective m h)⟩
  let D' : OpenGraphLikeZX n :=
    { numVerts := m + 1
      diag :=
        { graph := attachLeafGraph S.D.diag.graph oldQ
          phase := Fin.lastCases 0 S.D.diag.phase }
      inp := S.D.inp.trans castEmb
      out := out'
      scalar := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * S.D.scalar }
  let layer' : Fin (m + 1) → ℕ :=
    Fin.lastCases (S.topLayer + 1) fun u =>
      if u ∈ S.D.toOpenGraph.outputs ∧ u ≠ oldQ then S.topLayer + 1 else S.layer u
  have hout'_mem : ∀ u : Fin m,
      u.castSucc ∈ D'.toOpenGraph.outputs ↔ u ∈ S.D.toOpenGraph.outputs ∧ u ≠ oldQ := fun u => by
    simp only [D', OpenGraphLikeZX.toOpenGraph, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q', hq'⟩
      change (if q' = q then Fin.last m else (S.D.out q').castSucc) = u.castSucc at hq'
      by_cases hqq : q' = q
      · simp only [hqq, ↓reduceIte] at hq'
        exact absurd hq'.symm (Fin.castSucc_ne_last u)
      · simp only [hqq, ↓reduceIte] at hq'
        have hu : S.D.out q' = u := Fin.castSucc_injective m hq'
        exact ⟨⟨q', hu⟩, fun h => hqq (S.D.out.injective (hu.trans h))⟩
    · rintro ⟨⟨q', rfl⟩, hne⟩
      have hqq : q' ≠ q := fun h => hne (congrArg S.D.out h)
      refine ⟨q', ?_⟩
      change (if q' = q then Fin.last m else (S.D.out q').castSucc) = (S.D.out q').castSucc
      simp only [hqq, ↓reduceIte]
  have hlayer'_lt : ∀ u v : Fin m, S.layer u < S.layer v →
      layer' u.castSucc < layer' v.castSucc := fun u v hlt => by
    have hu_notO : u ∉ S.D.toOpenGraph.outputs := by
      intro hO
      rcases Finset.mem_image.mp hO with ⟨q', _, rfl⟩
      have hv_le : S.layer v ≤ S.topLayer := by
        by_cases hvO : v ∈ S.D.toOpenGraph.outputs
        · rcases Finset.mem_image.mp hvO with ⟨q'', _, rfl⟩
          rw [S.out_layer]
        · exact le_of_lt (S.nonout_layer v hvO)
      rw [S.out_layer] at hlt
      omega
    have hlu : layer' u.castSucc = S.layer u := by
      simp [layer', hu_notO]
    have hlv : S.layer v ≤ layer' v.castSucc := by
      simp only [layer', Fin.lastCases_castSucc]
      split_ifs with hvO
      · rcases Finset.mem_image.mp hvO.1 with ⟨q', _, rfl⟩
        rw [S.out_layer]; omega
      · exact le_rfl
    omega
  have hvNew_mem_out' : vNew ∈ D'.toOpenGraph.outputs := by
    refine Finset.mem_image.mpr ⟨q, Finset.mem_univ _, ?_⟩
    change (if q = q then vNew else (S.D.out q).castSucc) = vNew
    simp only [↓reduceIte]
  have hnonout_layer' : ∀ v, v ∉ D'.toOpenGraph.outputs → layer' v < S.topLayer + 1 := fun v => by
    refine Fin.lastCases (fun hv => absurd hvNew_mem_out' hv) (fun u hu => ?_) v
    have hnot : ¬ (u ∈ S.D.toOpenGraph.outputs ∧ u ≠ oldQ) := (hout'_mem u).not.mp hu
    simp only [layer', Fin.lastCases_castSucc, hnot, ↓reduceIte]
    by_cases huO : u ∈ S.D.toOpenGraph.outputs
    · rcases Finset.mem_image.mp huO with ⟨q', _, rfl⟩
      rw [S.out_layer]; omega
    · have := S.nonout_layer u huO; omega
  have hodd_vNew : oddNeighborhood D'.toOpenGraph.graph {vNew} = {oldQ.castSucc} := by
    classical
    ext w
    rw [mem_oddNeighborhood_iff, Finset.mem_singleton]
    refine Fin.lastCases ?_ (fun i => ?_) w
    · have hcard0 :
          (({vNew} : Finset (Fin (m + 1))).filter
            (fun a => D'.toOpenGraph.graph.Adj (Fin.last m) a)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a ha
        rw [Finset.mem_singleton.mp ha]
        exact attachLeafGraph_last_last S.D.diag.graph oldQ
      rw [hcard0]
      simp [Ne.symm (Fin.castSucc_ne_last oldQ)]
    · by_cases hi : i = oldQ
      · subst hi
        have hcard1 :
            (({vNew} : Finset (Fin (m + 1))).filter
              (fun a => D'.toOpenGraph.graph.Adj oldQ.castSucc a)).card = 1 := by
          have hEq : ({vNew} : Finset (Fin (m + 1))).filter
              (fun a => D'.toOpenGraph.graph.Adj oldQ.castSucc a) = {vNew} := by
            ext a
            rw [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ (attachLeafGraph_cast_last _ _ _).mpr rfl⟩⟩
          rw [hEq, Finset.card_singleton]
        rw [hcard1]; simp
      · have hcard0 :
            (({vNew} : Finset (Fin (m + 1))).filter
              (fun a => D'.toOpenGraph.graph.Adj i.castSucc a)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a ha
          rw [Finset.mem_singleton.mp ha]
          intro hadj
          exact hi ((attachLeafGraph_cast_last _ _ _).mp hadj)
        rw [hcard0]
        simp [Fin.castSucc_inj, hi]
  have hodd_cast : ∀ (T : Finset (Fin m)) (w : Fin m),
      w.castSucc ∈ oddNeighborhood D'.toOpenGraph.graph (T.image Fin.castSucc) ↔
        w ∈ oddNeighborhood S.D.toOpenGraph.graph T := fun T w => by
    classical
    rw [mem_oddNeighborhood_iff, mem_oddNeighborhood_iff]
    have hcard :
        ((T.image Fin.castSucc).filter fun a => D'.toOpenGraph.graph.Adj w.castSucc a).card =
        (T.filter fun a => S.D.toOpenGraph.graph.Adj w a).card := by
      symm
      refine Finset.card_bij (fun a _ => a.castSucc)
        (fun a ha => ?_) (fun _ _ _ _ h => Fin.castSucc_injective m h) (fun b hb => ?_)
      · rw [Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_image_of_mem _ ha.1, (attachLeafGraph_cast_cast _ _ _ _).mpr ha.2⟩
      · rw [Finset.mem_filter] at hb
        rcases Finset.mem_image.mp hb.1 with ⟨a, haT, rfl⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨haT, (attachLeafGraph_cast_cast _ _ _ _).mp hb.2⟩, rfl⟩
    rw [hcard]
  let corr' : {v : Fin (m + 1) // v ∉ D'.toOpenGraph.outputs} → Finset (Fin (m + 1)) :=
    fun ⟨v, hv⟩ =>
      Fin.lastCases (fun h => absurd hvNew_mem_out' h)
        (fun u hu =>
          if huq : u = oldQ then {vNew}
          else (S.gflow.corr ⟨u, fun hO => hu ((hout'_mem u).mpr ⟨hO, huq⟩)⟩).image Fin.castSucc)
        v hv
  let plane' : {v : Fin (m + 1) // v ∉ D'.toOpenGraph.outputs} → PauliPlane :=
    fun ⟨v, hv⟩ =>
      Fin.lastCases (fun h => absurd hvNew_mem_out' h)
        (fun u hu =>
          if huq : u = oldQ then .XY
          else S.gflow.plane ⟨u, fun hO => hu ((hout'_mem u).mpr ⟨hO, huq⟩)⟩)
        v hv
  { D := D'
    topLayer := S.topLayer + 1
    layer := layer'
    gflow :=
      { corr := corr'
        corr_nonempty := fun ⟨v, hv⟩ => by
          refine Fin.lastCases (fun h => absurd hvNew_mem_out' h) (fun u hu => ?_) v hv
          simp only [corr', Fin.lastCases_castSucc]
          by_cases huq : u = oldQ
          · simp [huq]
          · simp only [huq, ↓reduceDIte]
            exact (S.gflow.corr_nonempty _).image _
        corr_subset_compl_inputs := fun ⟨v, hv⟩ w hw hwin => by
          refine Fin.lastCases (fun h => absurd hvNew_mem_out' h) (fun u hu hw => ?_) v hv hw
          simp only [corr', Fin.lastCases_castSucc] at hw
          by_cases huq : u = oldQ
          · simp only [huq, ↓reduceDIte, Finset.mem_singleton] at hw
            subst hw
            rcases Finset.mem_image.mp hwin with ⟨q', _, hq'⟩
            exact Fin.castSucc_ne_last (S.D.inp q') hq'
          · simp only [huq, ↓reduceDIte, Finset.mem_image] at hw
            rcases hw with ⟨x, hx, rfl⟩
            rcases Finset.mem_image.mp hwin with ⟨q', _, hq'⟩
            have hxin : x ∈ S.D.toOpenGraph.inputs :=
              Finset.mem_image.mpr ⟨q', Finset.mem_univ _, Fin.castSucc_injective m hq'⟩
            exact S.gflow.corr_subset_compl_inputs
              ⟨u, fun hO => hu ((hout'_mem u).mpr ⟨hO, huq⟩)⟩ x hx hxin
        lt := fun a b => layer' a < layer' b
        lt_irrefl := fun _ => Nat.lt_irrefl _
        lt_trans := fun {_ _ _} => Nat.lt_trans
        plane := plane'
        corr_order := fun ⟨v, hv⟩ {w} hw => by
          refine Fin.lastCases (fun h => absurd hvNew_mem_out' h) (fun u hu hw => ?_) v hv hw
          simp only [corr', Fin.lastCases_castSucc] at hw
          by_cases huq : u = oldQ
          · simp only [huq, ↓reduceDIte, Finset.mem_singleton] at hw
            subst hw
            right
            have := hnonout_layer' u.castSucc hu
            simpa [layer', vNew] using this
          · simp only [huq, ↓reduceDIte, Finset.mem_image] at hw
            rcases hw with ⟨x, hx, rfl⟩
            rcases S.gflow.corr_order ⟨u, fun hO => hu ((hout'_mem u).mpr ⟨hO, huq⟩)⟩ hx with
              rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr (hlayer'_lt u x ((S.lt_iff u x).mp hlt))
        odd_order := fun ⟨v, hv⟩ {w} hw => by
          refine Fin.lastCases (fun h => absurd hvNew_mem_out' h) (fun u hu hw => ?_) v hv hw
          simp only [corr', Fin.lastCases_castSucc] at hw
          by_cases huq : u = oldQ
          · simp only [huq, ↓reduceDIte, hodd_vNew, Finset.mem_singleton] at hw
            left; exact hw.trans (congrArg Fin.castSucc huq.symm)
          · simp only [huq, ↓reduceDIte] at hw
            refine Fin.lastCases ?_ (fun x => ?_) w hw
            · intro _
              right
              have := hnonout_layer' u.castSucc hu
              simpa [layer'] using this
            · intro hx
              have hx' := (hodd_cast _ x).mp hx
              rcases S.gflow.odd_order ⟨u, fun hO => hu ((hout'_mem u).mpr ⟨hO, huq⟩)⟩ hx' with
                rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr (hlayer'_lt u x ((S.lt_iff u x).mp hlt))
        xy_cond := fun ⟨v, hv⟩ hpl => by
          refine Fin.lastCases (fun h => absurd hvNew_mem_out' h) (fun u hu hpl => ?_) v hv hpl
          simp only [corr', plane', Fin.lastCases_castSucc] at hpl ⊢
          by_cases huq : u = oldQ
          · simp only [huq, ↓reduceDIte, hodd_vNew, Finset.mem_singleton, vNew]
            exact ⟨Fin.castSucc_ne_last _, trivial⟩
          · simp only [huq, ↓reduceDIte] at hpl ⊢
            have h := S.gflow.xy_cond ⟨u, fun hO => hu ((hout'_mem u).mpr ⟨hO, huq⟩)⟩ hpl
            refine ⟨?_, (hodd_cast _ u).mpr h.2⟩
            simp only [Finset.mem_image, not_exists, not_and]
            intro x hx heq
            exact h.1 (Fin.castSucc_injective m heq ▸ hx)
        xz_cond := fun ⟨v, hv⟩ hpl => by
          refine Fin.lastCases (fun h => absurd hvNew_mem_out' h) (fun u hu hpl => ?_) v hv hpl
          simp only [corr', plane', Fin.lastCases_castSucc] at hpl ⊢
          by_cases huq : u = oldQ
          · simp [huq] at hpl
          · simp only [huq, ↓reduceDIte] at hpl ⊢
            have h := S.gflow.xz_cond ⟨u, fun hO => hu ((hout'_mem u).mpr ⟨hO, huq⟩)⟩ hpl
            exact ⟨Finset.mem_image_of_mem _ h.1, (hodd_cast _ u).mpr h.2⟩
        yz_cond := fun ⟨v, hv⟩ hpl => by
          refine Fin.lastCases (fun h => absurd hvNew_mem_out' h) (fun u hu hpl => ?_) v hv hpl
          simp only [corr', plane', Fin.lastCases_castSucc] at hpl ⊢
          by_cases huq : u = oldQ
          · simp [huq] at hpl
          · simp only [huq, ↓reduceDIte] at hpl ⊢
            have h := S.gflow.yz_cond ⟨u, fun hO => hu ((hout'_mem u).mpr ⟨hO, huq⟩)⟩ hpl
            exact ⟨Finset.mem_image_of_mem _ h.1, fun hm => h.2 ((hodd_cast _ u).mp hm)⟩ }
    lt_iff := fun _ _ => Iff.rfl
    out_layer := fun q' => by
      change layer' (if q' = q then vNew else (S.D.out q').castSucc) = S.topLayer + 1
      by_cases hq' : q' = q
      · simp only [hq', ↓reduceIte, layer', vNew, Fin.lastCases_last]
      · simp only [hq', ↓reduceIte, layer', Fin.lastCases_castSucc]
        have hmem : S.D.out q' ∈ S.D.toOpenGraph.outputs :=
          Finset.mem_image_of_mem _ (Finset.mem_univ q')
        have hne : S.D.out q' ≠ oldQ := fun h => hq' (S.D.out.injective h)
        simp [hmem, hne]
    nonout_layer := hnonout_layer' }

/-- Compile an elementary gate list `{H, CZ, R_Z(θ)}` left-to-right into a `CompiledZX n`. -/
noncomputable def compileElemCircuit {n : ℕ} (C : List (ElemGate n)) : CompiledZX n :=
  C.foldl (fun S g => match g with
    | .hadamard q => S.applyHadamard q
    | .cz q₁ q₂ hne => S.applyCZ q₁ q₂ hne
    | .rz q θ => S.applyRZ q θ) (CompiledZX.id n)

/-- Compile any Clifford + arbitrary `Z`-phase circuit `C : List (CircuitGate n)` into an open
graph-like ZX-diagram equipped with an explicit layered `ExtendedGFlow`. -/
noncomputable def compileCircuit {n : ℕ} (C : List (CircuitGate n)) : CompiledZX n :=
  compileElemCircuit (expandToElem C)

/-! ### Exact Matrix Semantics and Non-Clifford Count Bounds for `compileCircuit` -/

private lemma mem_filter_iff' {α : Type*} {s : Finset α} {p : α → Prop}
    {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  Finset.mem_filter

private lemma filter_true_of_mem' {α : Type*} {s : Finset α} {p : α → Prop}
    {inst : DecidablePred p} (h : ∀ a ∈ s, p a) :
    @Finset.filter α p inst s = s :=
  Finset.filter_true_of_mem h

private lemma evalMatrix_id {n : ℕ} (y x : Fin n → Bool) :
    (CompiledZX.id n).D.evalMatrix (boolVecToZMod2 y) (boolVecToZMod2 x) =
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x := by
  classical
  unfold OpenGraphLikeZX.evalMatrix CompiledZX.id
  dsimp only
  rw [one_mul, Matrix.one_apply]
  have hwt : ∀ z : Fin n → ZMod 2,
      ({ graph := (⊥ : SimpleGraph (Fin n)), phase := fun _ => 0 } :
          GraphLikeZX (Fin n)).subdiagramWeight Finset.univ z = 1 := fun z => by
    rw [subdiagramWeight_eq]
    have hedge1 : edgePhase (⊥ : SimpleGraph (Fin n)) Finset.univ z = 1 := by
      rw [edgePhase_eq]
      refine Finset.prod_eq_one fun e he => ?_
      have hmem := (mem_filter_iff'.mp he).1
      induction e using Sym2.ind with | _ a b => simp at hmem
    dsimp only
    rw [hedge1, mul_one]
    simp [phaseFactor_zero_phase]
  by_cases h : y = x
  · subst h
    rw [Finset.sum_eq_single (boolVecToZMod2 y)]
    · simp [hwt]
    · intro z _ hne
      have hnot : ¬ ((∀ q, z q = boolVecToZMod2 y q) ∧ ∀ q, z q = boolVecToZMod2 y q) := fun hc =>
        hne (funext hc.1)
      simp only [Function.Embedding.refl_apply, eq_false hnot, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro z _
      have hnot : ¬ ((∀ q, z q = boolVecToZMod2 x q) ∧ ∀ q, z q = boolVecToZMod2 y q) := by
        rintro ⟨hx, hy⟩
        exact h (boolVecToZMod2_injective (funext fun q => (hy q).symm.trans (hx q)))
      simp only [Function.Embedding.refl_apply, eq_false hnot, ↓reduceIte]

private lemma evalMatrix_applyRZ {n : ℕ} (S : CompiledZX n) (q : Fin n) (θ : ℝ)
    (y x : Fin n → Bool) :
    (S.applyRZ q θ).D.evalMatrix (boolVecToZMod2 y) (boolVecToZMod2 x) =
      ((ElemGate.rz q θ).toCslibGate.matrix : Matrix _ _ ℂ) y y *
        S.D.evalMatrix (boolVecToZMod2 y) (boolVecToZMod2 x) := by
  classical
  rw [placedRZ_matrix_apply]
  simp only [↓reduceIte]
  unfold OpenGraphLikeZX.evalMatrix CompiledZX.applyRZ
  dsimp only
  rw [← mul_assoc, mul_comm _ S.D.scalar, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hc : (∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
      (∀ q', z (S.D.out q') = boolVecToZMod2 y q')
  · simp only [eq_true hc, ↓reduceIte]
    rw [subdiagramWeight_eq, subdiagramWeight_eq]
    have hph : (∏ v : Fin S.D.numVerts,
          phaseFactor (if v = S.D.out q then S.D.diag.phase v + θ else S.D.diag.phase v) (z v)) =
        (if y q then Complex.exp (Complex.I * (θ : ℂ)) else 1) *
          ∏ v : Fin S.D.numVerts, phaseFactor (S.D.diag.phase v) (z v) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (S.D.out q)),
        ← Finset.mul_prod_erase Finset.univ (fun v => phaseFactor (S.D.diag.phase v) (z v))
          (Finset.mem_univ (S.D.out q))]
      simp only [↓reduceIte]
      rw [phaseFactor_add]
      simp only [hc.2 q, boolVecToZMod2_apply, phaseFactor_boolToZMod2]
      have hrest : (∏ v ∈ Finset.univ.erase (S.D.out q),
            phaseFactor (if v = S.D.out q then S.D.diag.phase v + θ else S.D.diag.phase v)
              (z v)) =
          ∏ v ∈ Finset.univ.erase (S.D.out q), phaseFactor (S.D.diag.phase v) (z v) :=
        Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_erase.mp hv).1]
      rw [hrest]; ring
    rw [hph]; ring
  · simp only [eq_false hc, ↓reduceIte, mul_zero]

private lemma edgePhase_toggleEdge {V : Type*} [Fintype V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) (z : V → ZMod 2) :
    edgePhase (toggleEdge G u v) Finset.univ z =
      bitSign (z u * z v) * edgePhase G Finset.univ z := by
  classical
  rw [edgePhase_eq, edgePhase_eq]
  let f : Sym2 V → ℂ :=
    Sym2.lift ⟨fun a b => bitSign (z a * z b), fun a b => by dsimp only; rw [mul_comm]⟩
  have hfilt_eq : ∀ H : SimpleGraph V,
      H.edgeFinset.filter (fun e => ∀ a ∈ e, a ∈ (Finset.univ : Finset V)) = H.edgeFinset :=
    fun H => Finset.filter_true_of_mem fun _ _ _ _ => Finset.mem_univ _
  rw [hfilt_eq, hfilt_eq]
  change (∏ e ∈ (toggleEdge G u v).edgeFinset, f e) = bitSign (z u * z v) * ∏ e ∈ G.edgeFinset, f e
  by_cases hadj : G.Adj u v
  · have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
    have hset : (toggleEdge G u v).edgeFinset = G.edgeFinset.erase s(u, v) := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_erase,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, ne_eq, Sym2.eq_iff]
        change (a ≠ b ∧ (G.Adj a b ↔ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))) ↔
          ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ G.Adj a b
        constructor
        · rintro ⟨_, h⟩
          have hne_s : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact (h.mp hadj) (Or.inl ⟨rfl, rfl⟩)
            · exact (h.mp hadj.symm) (Or.inr ⟨rfl, rfl⟩)
          exact ⟨hne_s, h.mpr hne_s⟩
        · rintro ⟨hne_s, hab⟩
          exact ⟨hab.ne, ⟨fun _ => hne_s, fun _ => hab⟩⟩
    rw [hset, ← Finset.mul_prod_erase G.edgeFinset f hmem]
    have hfuv : f s(u, v) = bitSign (z u * z v) := rfl
    rw [hfuv, ← mul_assoc, bitSign_mul_self, one_mul]
  · have hnot : s(u, v) ∉ G.edgeFinset := fun h => hadj (SimpleGraph.mem_edgeFinset.mp h)
    have hset : (toggleEdge G u v).edgeFinset = insert s(u, v) G.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.eq_iff]
        change (a ≠ b ∧ (G.Adj a b ↔ ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)))) ↔
          ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∨ G.Adj a b
        constructor
        · rintro ⟨_, h⟩
          by_cases h' : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
          · exact Or.inl h'
          · exact Or.inr (h.mpr h')
        · rintro (h' | hab)
          · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨huv, ⟨fun h => absurd h hadj, fun h => absurd (Or.inl ⟨rfl, rfl⟩) h⟩⟩
            · exact ⟨huv.symm,
                ⟨fun h => absurd h.symm hadj, fun h => absurd (Or.inr ⟨rfl, rfl⟩) h⟩⟩
          · have h' : ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hadj hab
              · exact hadj hab.symm
            exact ⟨hab.ne, ⟨fun _ => h', fun _ => hab⟩⟩
    rw [hset, Finset.prod_insert hnot]
    rfl

private lemma evalMatrix_applyCZ {n : ℕ} (S : CompiledZX n) (q₁ q₂ : Fin n) (hne : q₁ ≠ q₂)
    (y x : Fin n → Bool) :
    (S.applyCZ q₁ q₂ hne).D.evalMatrix (boolVecToZMod2 y) (boolVecToZMod2 x) =
      ((ElemGate.cz q₁ q₂ hne).toCslibGate.matrix : Matrix _ _ ℂ) y y *
        S.D.evalMatrix (boolVecToZMod2 y) (boolVecToZMod2 x) := by
  classical
  rw [placedCZ_matrix_apply]
  simp only [↓reduceIte]
  unfold OpenGraphLikeZX.evalMatrix CompiledZX.applyCZ
  dsimp only
  rw [← mul_assoc, mul_comm _ S.D.scalar, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hc : (∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
      (∀ q', z (S.D.out q') = boolVecToZMod2 y q')
  · simp only [eq_true hc, ↓reduceIte]
    rw [subdiagramWeight_eq, subdiagramWeight_eq,
      edgePhase_toggleEdge S.D.diag.graph (fun h => hne (S.D.out.injective h))]
    rw [hc.2 q₁, hc.2 q₂, boolVecToZMod2_apply, boolVecToZMod2_apply, bitSign_boolToZMod2_mul]
    ring
  · simp only [eq_false hc, ↓reduceIte, mul_zero]

private lemma evalMatrix_applyHadamard {n : ℕ} (S : CompiledZX n) (q : Fin n)
    (y x : Fin n → Bool) :
    (S.applyHadamard q).D.evalMatrix (boolVecToZMod2 y) (boolVecToZMod2 x) =
      ∑ w : Fin n → Bool,
        ((ElemGate.hadamard q).toCslibGate.matrix : Matrix _ _ ℂ) y w *
          S.D.evalMatrix (boolVecToZMod2 w) (boolVecToZMod2 x) := by
  classical
  simp_rw [placedH_matrix_apply]
  have hRHS :
      (∑ w : Fin n → Bool,
        (if (∀ j, j ≠ q → y j = w j) then
          (if y q && w q then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
          S.D.evalMatrix (boolVecToZMod2 w) (boolVecToZMod2 x)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ∑ b : Bool, (if y q && b then (-1 : ℂ) else 1) *
          S.D.evalMatrix (boolVecToZMod2 (Function.update y q b)) (boolVecToZMod2 x) := by
    have hterm : ∀ w : Fin n → Bool,
        (if (∀ j, j ≠ q → y j = w j) then
          (if y q && w q then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0) *
          S.D.evalMatrix (boolVecToZMod2 w) (boolVecToZMod2 x) =
        if (∀ j, j ≠ q → w j = y j) then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((if y q && w q then (-1 : ℂ) else 1) *
              S.D.evalMatrix (boolVecToZMod2 w) (boolVecToZMod2 x))
        else 0 := fun w => by
      have hiff : (∀ j, j ≠ q → y j = w j) ↔ (∀ j, j ≠ q → w j = y j) :=
        ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
      by_cases h : ∀ j, j ≠ q → w j = y j
      · simp only [eq_true (hiff.mpr h), eq_true h, ↓reduceIte]; ring
      · simp only [eq_false (hiff.not.mpr h), eq_false h, ↓reduceIte, zero_mul]
    simp_rw [hterm, sum_agree_off_wire, Fintype.sum_bool, Function.update_self]
    ring
  rw [hRHS]
  unfold OpenGraphLikeZX.evalMatrix CompiledZX.applyHadamard
  dsimp only
  rw [mul_assoc]
  congr 1
  let m := S.D.numVerts
  let eSplit : (Fin (m + 1) → ZMod 2) ≃ (Fin m → ZMod 2) × ZMod 2 :=
    { toFun := fun z => (fun i => z i.castSucc, z (Fin.last m))
      invFun := fun p => Fin.lastCases p.2 p.1
      left_inv := fun z => by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun ⟨z, b⟩ => by ext <;> simp }
  rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hwt : ∀ (z : Fin m → ZMod 2) (b : ZMod 2),
      ({ graph := attachLeafGraph S.D.diag.graph (S.D.out q)
         phase := Fin.lastCases 0 S.D.diag.phase } : GraphLikeZX (Fin (m + 1))).subdiagramWeight
          Finset.univ (eSplit.symm (z, b)) =
        bitSign (b * z (S.D.out q)) * S.D.diag.subdiagramWeight Finset.univ z := fun z b => by
    rw [subdiagramWeight_eq, subdiagramWeight_eq, edgePhase_eq, edgePhase_eq]
    dsimp only
    have hph : (∏ i : Fin (m + 1),
          phaseFactor (Fin.lastCases 0 S.D.diag.phase i) (eSplit.symm (z, b) i)) =
        ∏ i : Fin m, phaseFactor (S.D.diag.phase i) (z i) := by
      rw [Fin.prod_univ_castSucc]
      simp [eSplit, phaseFactor_zero_phase]
    rw [hph, filter_true_of_mem' (fun _ _ _ _ => Finset.mem_univ _),
      filter_true_of_mem' (fun _ _ _ _ => Finset.mem_univ _)]
    let f' : Sym2 (Fin (m + 1)) → ℂ :=
      Sym2.lift ⟨fun u v => bitSign (eSplit.symm (z, b) u * eSplit.symm (z, b) v),
        fun _ _ => by dsimp only; rw [mul_comm]⟩
    have he_mem : s((S.D.out q).castSucc, Fin.last m) ∈
        (attachLeafGraph S.D.diag.graph (S.D.out q)).edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, attachLeafGraph_cast_last]
    rw [← Finset.mul_prod_erase _ f' he_mem]
    have hf_edge : f' s((S.D.out q).castSucc, Fin.last m) = bitSign (b * z (S.D.out q)) := by
      simp [f', eSplit, mul_comm]
    have hprod_rest :
        (∏ e ∈ (attachLeafGraph S.D.diag.graph (S.D.out q)).edgeFinset.erase
            s((S.D.out q).castSucc, Fin.last m), f' e) =
        ∏ e ∈ S.D.diag.graph.edgeFinset,
          Sym2.lift ⟨fun u v => bitSign (z u * z v),
            fun _ _ => by dsimp only; rw [mul_comm]⟩ e := by
      symm
      refine Finset.prod_bij (fun e _ => Sym2.map Fin.castSucc e)
        (fun e he => ?_) (fun _ _ _ _ h => Sym2.map.injective (Fin.castSucc_injective m) h)
        (fun e he => ?_) (fun e _ => ?_)
      · induction e using Sym2.ind with
        | _ u v =>
          rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet,
            attachLeafGraph_cast_cast]
          refine ⟨?_, SimpleGraph.mem_edgeFinset.mp he⟩
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Fin.castSucc_ne_last v h2
          · exact Fin.castSucc_ne_last u h1
      · induction e using Sym2.ind with
        | _ u v =>
          rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          refine Fin.lastCases ?_ (fun i => ?_) u he
          · refine Fin.lastCases ?_ (fun j => ?_) v
            · intro h; exact absurd h.2 (attachLeafGraph_last_last _ _)
            · intro h
              have hj : j = S.D.out q := (attachLeafGraph_last_cast _ _ _).mp h.2
              subst hj
              exact absurd Sym2.eq_swap h.1
          · refine Fin.lastCases ?_ (fun j => ?_) v
            · intro h
              have hi : i = S.D.out q := (attachLeafGraph_cast_last _ _ _).mp h.2
              subst hi
              exact absurd rfl h.1
            · intro h
              exact ⟨s(i, j), SimpleGraph.mem_edgeFinset.mpr
                ((attachLeafGraph_cast_cast _ _ _ _).mp h.2), rfl⟩
      · induction e using Sym2.ind with
        | _ u v => simp [f', eSplit]
    rw [hf_edge, hprod_rest]; ring
  have hRHS2 :
      (∑ b : Bool, (if y q && b then (-1 : ℂ) else 1) *
        (S.D.scalar * ∑ z : Fin m → ZMod 2,
          if (∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
              (∀ q', z (S.D.out q') = boolVecToZMod2 (Function.update y q b) q')
          then S.D.diag.subdiagramWeight Finset.univ z else 0)) =
      S.D.scalar * ∑ z : Fin m → ZMod 2, ∑ b : Bool,
        if (∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
            (∀ q', z (S.D.out q') = boolVecToZMod2 (Function.update y q b) q')
        then bitSign (boolVecToZMod2 y q * z (S.D.out q)) *
            S.D.diag.subdiagramWeight Finset.univ z
        else 0 := by
    calc _ = ∑ b : Bool, S.D.scalar * ∑ z : Fin m → ZMod 2,
              if (∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
                  (∀ q', z (S.D.out q') = boolVecToZMod2 (Function.update y q b) q')
              then bitSign (boolVecToZMod2 y q * z (S.D.out q)) *
                  S.D.diag.subdiagramWeight Finset.univ z
              else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← mul_assoc, mul_comm _ S.D.scalar, mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hc : (∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
                (∀ q', z (S.D.out q') = boolVecToZMod2 (Function.update y q b) q')
            · simp only [eq_true hc, ↓reduceIte]
              rw [hc.2 q, boolVecToZMod2_apply, boolVecToZMod2_apply, Function.update_self,
                bitSign_boolToZMod2_mul]
            · simp only [eq_false hc, ↓reduceIte, mul_zero]
         _ = S.D.scalar * ∑ b : Bool, ∑ z : Fin m → ZMod 2,
              if (∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
                  (∀ q', z (S.D.out q') = boolVecToZMod2 (Function.update y q b) q')
              then bitSign (boolVecToZMod2 y q * z (S.D.out q)) *
                  S.D.diag.subdiagramWeight Finset.univ z
              else 0 := by rw [← Finset.mul_sum]
         _ = _ := by rw [Finset.sum_comm]
  rw [hRHS2]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  have hLHS_b :
      (∑ b : ZMod 2,
        if (∀ q', eSplit.symm (z, b) (S.D.inp q').castSucc = boolVecToZMod2 x q') ∧
            (∀ q', eSplit.symm (z, b) (if q' = q then Fin.last m else (S.D.out q').castSucc) =
              boolVecToZMod2 y q')
        then ({ graph := attachLeafGraph S.D.diag.graph (S.D.out q)
                phase := Fin.lastCases 0 S.D.diag.phase } :
              GraphLikeZX (Fin (m + 1))).subdiagramWeight Finset.univ (eSplit.symm (z, b))
        else 0) =
      if (∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
          (∀ q', q' ≠ q → z (S.D.out q') = boolVecToZMod2 y q')
      then bitSign (boolVecToZMod2 y q * z (S.D.out q)) * S.D.diag.subdiagramWeight Finset.univ z
      else 0 := by
    rw [Finset.sum_eq_single (boolVecToZMod2 y q)]
    · rw [hwt]
      have hcond :
          ((∀ q', eSplit.symm (z, boolVecToZMod2 y q) (S.D.inp q').castSucc =
              boolVecToZMod2 x q') ∧
            (∀ q', eSplit.symm (z, boolVecToZMod2 y q)
              (if q' = q then Fin.last m else (S.D.out q').castSucc) = boolVecToZMod2 y q')) ↔
          ((∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
            (∀ q', q' ≠ q → z (S.D.out q') = boolVecToZMod2 y q')) := by
        constructor
        · rintro ⟨hin, hout⟩
          refine ⟨fun q' => by simpa [eSplit] using hin q', fun q' hne => ?_⟩
          simpa [eSplit, hne] using hout q'
        · rintro ⟨hin, hout⟩
          refine ⟨fun q' => by simpa [eSplit] using hin q', fun q' => ?_⟩
          by_cases hq' : q' = q
          · subst hq'; simp [eSplit]
          · simpa [eSplit, hq'] using hout q' hq'
      exact if_congr hcond rfl rfl
    · intro b _ hne
      have hnot : ¬ ((∀ q', eSplit.symm (z, b) (S.D.inp q').castSucc = boolVecToZMod2 x q') ∧
          (∀ q', eSplit.symm (z, b) (if q' = q then Fin.last m else (S.D.out q').castSucc) =
            boolVecToZMod2 y q')) := fun hc => by
        have hq := hc.2 q
        simp only [eSplit, ↓reduceIte, Equiv.coe_fn_symm_mk, Fin.lastCases_last] at hq
        exact hne hq
      simp [hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  change (∑ b : ZMod 2,
      if (∀ q', eSplit.symm (z, b) (S.D.inp q').castSucc = boolVecToZMod2 x q') ∧
          (∀ q', eSplit.symm (z, b) (if q' = q then Fin.last m else (S.D.out q').castSucc) =
            boolVecToZMod2 y q')
      then ({ graph := attachLeafGraph S.D.diag.graph (S.D.out q)
              phase := Fin.lastCases 0 S.D.diag.phase } :
            GraphLikeZX (Fin (m + 1))).subdiagramWeight Finset.univ (eSplit.symm (z, b))
      else 0) = _
  rw [hLHS_b]
  have hRHS_b :
      (∑ b : Bool,
        if (∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
            (∀ q', z (S.D.out q') = boolVecToZMod2 (Function.update y q b) q')
        then bitSign (boolVecToZMod2 y q * z (S.D.out q)) *
            S.D.diag.subdiagramWeight Finset.univ z
        else 0) =
      if (∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
          (∀ q', q' ≠ q → z (S.D.out q') = boolVecToZMod2 y q')
      then bitSign (boolVecToZMod2 y q * z (S.D.out q)) * S.D.diag.subdiagramWeight Finset.univ z
      else 0 := by
    let b0 : Bool := decide (z (S.D.out q) = 1)
    have hb0 : boolToZMod2 b0 = z (S.D.out q) := by
      rcases zmod2_eq_zero_or_one (z (S.D.out q)) with h0 | h1
      · simp [b0, h0]
      · simp [b0, h1]
    rw [Finset.sum_eq_single b0]
    · have hcond :
          ((∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
            (∀ q', z (S.D.out q') = boolVecToZMod2 (Function.update y q b0) q')) ↔
          ((∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
            (∀ q', q' ≠ q → z (S.D.out q') = boolVecToZMod2 y q')) := by
        constructor
        · rintro ⟨hin, hout⟩
          exact ⟨hin, fun q' hne => by
            simpa [boolVecToZMod2_apply, Function.update_of_ne hne] using hout q'⟩
        · rintro ⟨hin, hout⟩
          refine ⟨hin, fun q' => ?_⟩
          by_cases hq' : q' = q
          · subst hq'; simp [boolVecToZMod2_apply, hb0]
          · simpa [boolVecToZMod2_apply, Function.update_of_ne hq'] using hout q' hq'
      exact if_congr hcond rfl rfl
    · intro b _ hne
      have hnot : ¬ ((∀ q', z (S.D.inp q') = boolVecToZMod2 x q') ∧
          (∀ q', z (S.D.out q') = boolVecToZMod2 (Function.update y q b) q')) := fun hc => by
        have hq := hc.2 q
        simp only [boolVecToZMod2_apply, Function.update_self] at hq
        exact hne (boolToZMod2_injective (hq.symm.trans hb0.symm))
      simp only [eq_false hnot, ↓reduceIte]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact hRHS_b.symm

private lemma compileElemCircuit_evalMatrix_aux {n : ℕ} (C : List (ElemGate n)) :
    ∀ (S : CompiledZX n) (M : unitaryGroup (Fin n → Bool) ℂ),
      (∀ y x, S.D.evalMatrix (boolVecToZMod2 y) (boolVecToZMod2 x) = (M : Matrix _ _ ℂ) y x) →
      ∀ y x, (C.foldl (fun S g => match g with
          | .hadamard q => S.applyHadamard q
          | .cz q₁ q₂ hne => S.applyCZ q₁ q₂ hne
          | .rz q θ => S.applyRZ q θ) S).D.evalMatrix (boolVecToZMod2 y) (boolVecToZMod2 x) =
        (((toCslibCircuitElem C).matrix * M : unitaryGroup (Fin n → Bool) ℂ) :
          Matrix _ _ ℂ) y x := by
  induction C with
  | nil =>
    intro S M hM y x
    rw [List.foldl_nil, toCslibCircuitElem_nil, one_mul, hM]
  | cons g rest ih =>
    intro S M hM y x
    rw [List.foldl_cons, toCslibCircuitElem_cons, mul_assoc]
    apply ih _ (g.toCslibGate.matrix * M)
    intro y' x'
    cases g with
    | hadamard q =>
      rw [evalMatrix_applyHadamard, Submonoid.coe_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => by rw [hM]
    | cz q₁ q₂ hne =>
      rw [evalMatrix_applyCZ, Submonoid.coe_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single y']
      · rw [hM]
      · intro w _ hne'; rw [placedCZ_matrix_apply]; simp [hne'.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | rz q θ =>
      rw [evalMatrix_applyRZ, Submonoid.coe_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single y']
      · rw [hM]
      · intro w _ hne'; rw [placedRZ_matrix_apply]; simp [hne'.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Exact amplitude equality between `compileCircuit C` and `Cslib.Quantum.Circuit.run`**:
for every Clifford + arbitrary `Z`-phase circuit `C` and computational basis states `|x⟩, ⟨y|`,
`(compileCircuit C).D.evalMatrix y x = ⟨y | C | x⟩`. -/
theorem compileCircuit_evalMatrix {n : ℕ} (C : List (CircuitGate n)) (y x : Fin n → Bool) :
    (compileCircuit C).D.evalMatrix (boolVecToZMod2 y) (boolVecToZMod2 x) =
      ((toCslibCircuit C).run x).ofLp y := by
  have h1 := compileElemCircuit_evalMatrix_aux (expandToElem C) (CompiledZX.id n) 1
    (fun y' x' => evalMatrix_id y' x') y x
  rw [mul_one, toCslibCircuitElem_expandToElem_matrix] at h1
  rw [compileCircuit, compileElemCircuit, h1]
  simp [Circuit.run, Circuit.eval, Matrix.mulVec, dotProduct, ket_apply]

private lemma nonCliffordCount_applyRZ_le {n : ℕ} (S : CompiledZX n) (q : Fin n) (θ : ℝ) :
    (S.applyRZ q θ).D.nonCliffordCount ≤
      S.D.nonCliffordCount +
        (let _ : Decidable (IsCliffordPhase θ) := Classical.propDecidable _
         if ¬ IsCliffordPhase θ then 1 else 0) := by
  classical
  change (Finset.univ.filter fun v : Fin S.D.numVerts =>
        ¬ IsCliffordPhase (if v = S.D.out q then S.D.diag.phase v + θ else S.D.diag.phase v)).card ≤
      (Finset.univ.filter fun v : Fin S.D.numVerts => ¬ IsCliffordPhase (S.D.diag.phase v)).card +
        if ¬ IsCliffordPhase θ then 1 else 0
  by_cases hθ : IsCliffordPhase θ
  · simp only [hθ, not_true_eq_false, ↓reduceIte, add_zero]
    have heq : (Finset.univ.filter fun v : Fin S.D.numVerts =>
          ¬ IsCliffordPhase (if v = S.D.out q then S.D.diag.phase v + θ else S.D.diag.phase v)) =
        Finset.univ.filter fun v : Fin S.D.numVerts => ¬ IsCliffordPhase (S.D.diag.phase v) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hv : v = S.D.out q
      · simp [hv, isCliffordPhase_add_iff_right hθ]
      · simp [hv]
    rw [heq]
  · simp only [hθ, not_false_eq_true, ↓reduceIte]
    have hsub : (Finset.univ.filter fun v : Fin S.D.numVerts =>
          ¬ IsCliffordPhase (if v = S.D.out q then S.D.diag.phase v + θ else S.D.diag.phase v)) ⊆
        insert (S.D.out q)
          (Finset.univ.filter fun v : Fin S.D.numVerts =>
            ¬ IsCliffordPhase (S.D.diag.phase v)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hv ⊢
      by_cases hq : v = S.D.out q
      · exact Or.inl hq
      · exact Or.inr (by simpa [hq] using hv)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma nonCliffordCount_applyHadamard {n : ℕ} (S : CompiledZX n) (q : Fin n) :
    (S.applyHadamard q).D.nonCliffordCount = S.D.nonCliffordCount := by
  classical
  change (Finset.univ.filter fun v : Fin (S.D.numVerts + 1) =>
        ¬ IsCliffordPhase (Fin.lastCases 0 S.D.diag.phase v)).card =
      (Finset.univ.filter fun v : Fin S.D.numVerts => ¬ IsCliffordPhase (S.D.diag.phase v)).card
  refine Finset.card_bij (fun v _ => Fin.castSucc v)
    (fun v hv => ?_) (fun _ _ _ _ h => Fin.castSucc_injective _ h) (fun v hv => ?_) |>.symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lastCases_castSucc] at hv ⊢
    exact hv
  · refine Fin.lastCases ?_ (fun u => ?_) v hv
    · intro h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lastCases_last] at h
      exact absurd isCliffordPhase_zero h
    · intro h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lastCases_castSucc] at h
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- The compiled ZX-diagram has at most `nonCliffordCount C` non-Clifford spiders
(`main.tex:344`). -/
theorem compileCircuit_nonCliffordCount_le {n : ℕ} (C : List (CircuitGate n)) :
    (compileCircuit C).D.nonCliffordCount ≤ nonCliffordCount C := by
  rw [← elemNonCliffordCount_expandToElem, compileCircuit, compileElemCircuit]
  have haux : ∀ (L : List (ElemGate n)) (S : CompiledZX n),
      (L.foldl (fun S g => match g with
        | .hadamard q => S.applyHadamard q
        | .cz q₁ q₂ hne => S.applyCZ q₁ q₂ hne
        | .rz q θ => S.applyRZ q θ) S).D.nonCliffordCount ≤
      S.D.nonCliffordCount + elemNonCliffordCount L := by
    intro L
    induction L with
    | nil => intro S; rw [List.foldl_nil, elemNonCliffordCount_nil, add_zero]
    | cons g rest ih =>
      intro S
      simp only [List.foldl_cons]
      have hrest := ih (match g with
        | .hadamard q => S.applyHadamard q
        | .cz q₁ q₂ hne => S.applyCZ q₁ q₂ hne
        | .rz q θ => S.applyRZ q θ)
      cases g with
      | hadamard q =>
        have hstep := nonCliffordCount_applyHadamard S q
        have hcnt := elemNonCliffordCount_cons_hadamard q rest
        dsimp only at hrest ⊢; omega
      | cz q₁ q₂ hne =>
        have hstep : (S.applyCZ q₁ q₂ hne).D.nonCliffordCount = S.D.nonCliffordCount := rfl
        have hcnt := elemNonCliffordCount_cons_cz q₁ q₂ hne rest
        dsimp only at hrest ⊢; omega
      | rz q θ =>
        have hstep := nonCliffordCount_applyRZ_le S q θ
        have hcnt := elemNonCliffordCount_cons_rz q θ rest
        dsimp only at hrest ⊢; omega
  have h0 : (CompiledZX.id n).D.nonCliffordCount = 0 := by
    classical
    change (Finset.univ.filter fun _ : Fin n => ¬ IsCliffordPhase 0).card = 0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro _ _
    exact not_not.mpr isCliffordPhase_zero
  have := haux (expandToElem C) (CompiledZX.id n)
  omega

/-- Vertex-count upper bound for the compiled ZX-diagram: `numVerts ≤ n + 2 * C.length`. -/
theorem compileCircuit_numVerts_le {n : ℕ} (C : List (CircuitGate n)) :
    (compileCircuit C).D.numVerts ≤ n + 2 * C.length := by
  have hH : ∀ (L : List (ElemGate n)) (S : CompiledZX n),
      (L.foldl (fun S g => match g with
        | .hadamard q => S.applyHadamard q
        | .cz q₁ q₂ hne => S.applyCZ q₁ q₂ hne
        | .rz q θ => S.applyRZ q θ) S).D.numVerts =
      S.D.numVerts +
        (L.filter fun g => match g with | .hadamard _ => true | _ => false).length := by
    intro L
    induction L with
    | nil => intro S; simp
    | cons g rest ih =>
      intro S
      simp only [List.foldl_cons]
      rw [ih]
      cases g <;>
        simp [CompiledZX.applyHadamard, CompiledZX.applyCZ, CompiledZX.applyRZ,
          Nat.add_assoc, Nat.add_comm]
  rw [compileCircuit, compileElemCircuit, hH]
  exact Nat.add_le_add_left (expandToElem_hadamardCount_le C) n

/-! ### Exact Basis-State Plugging (`plugBasisStates`) -/

/-- Boundary vertices `I ∪ O` of an open graph-like ZX-diagram `D`. -/
def boundaryFinset {n : ℕ} (D : OpenGraphLikeZX n) : Finset (Fin D.numVerts) :=
  D.toOpenGraph.inputs ∪ D.toOpenGraph.outputs

/-- Interior vertices `V \ (I ∪ O)` remaining after plugging computational basis states. -/
def interiorFinset {n : ℕ} (D : OpenGraphLikeZX n) : Finset (Fin D.numVerts) :=
  (boundaryFinset D)ᶜ

/-- Consistency of basis states `x, y` on overlapping input/output wires `inp q₁ = out q₂`. -/
def boundaryConsistent {n : ℕ} (D : OpenGraphLikeZX n) (x y : Fin n → ZMod 2) : Prop :=
  ∀ q₁ q₂, D.inp q₁ = D.out q₂ → x q₁ = y q₂

/-- Fixed boundary bit assignment `b : Fin D.numVerts → ZMod 2` agreeing with `x` on `inp` and `y`
on `out` (under `boundaryConsistent D x y`). -/
noncomputable def boundaryAssign {n : ℕ} (D : OpenGraphLikeZX n) (x y : Fin n → ZMod 2)
    (v : Fin D.numVerts) : ZMod 2 :=
  let _ := Classical.dec (∃ q, D.inp q = v)
  let _ := Classical.dec (∃ q, D.out q = v)
  if h : ∃ q, D.inp q = v then x (Classical.choose h)
  else if h' : ∃ q, D.out q = v then y (Classical.choose h')
  else 0

private lemma boundaryAssign_inp {n : ℕ} (D : OpenGraphLikeZX n) (x y : Fin n → ZMod 2)
    (q : Fin n) : boundaryAssign D x y (D.inp q) = x q := by
  classical
  unfold boundaryAssign
  have hex : ∃ q', D.inp q' = D.inp q := ⟨q, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg x (D.inp.injective (Classical.choose_spec hex))

private lemma boundaryAssign_out {n : ℕ} (D : OpenGraphLikeZX n) {x y : Fin n → ZMod 2}
    (hc : boundaryConsistent D x y) (q : Fin n) : boundaryAssign D x y (D.out q) = y q := by
  classical
  unfold boundaryAssign
  by_cases hex : ∃ q', D.inp q' = D.out q
  · simp only [hex, ↓reduceDIte]
    exact hc (Classical.choose hex) q (Classical.choose_spec hex)
  · have hex' : ∃ q', D.out q' = D.out q := ⟨q, rfl⟩
    simp only [hex, hex', ↓reduceDIte]
    exact congrArg y (D.out.injective (Classical.choose_spec hex'))

/-- Closed induced interior ZX-diagram obtained by plugging `|x⟩` into `I` and `⟨y|` into `O`
(shifting each interior vertex's phase by `π` per `1`-valued boundary neighbor). -/
noncomputable def pluggedDiagram {n : ℕ} (D : OpenGraphLikeZX n) (x y : Fin n → ZMod 2) :
    GraphLikeZX {v : Fin D.numVerts // v ∈ interiorFinset D} where
  graph := D.diag.graph.induce {v | v ∈ interiorFinset D}
  phase u :=
    let _ := Classical.decRel D.diag.graph.Adj
    D.diag.phase u.1 +
      (((boundaryFinset D).filter fun w =>
          D.diag.graph.Adj u.1 w ∧ boundaryAssign D x y w = 1).card : ℝ) * Real.pi

/-- Exact boundary scalar factor `c_{x, y}` extracted when plugging basis states `|x⟩, ⟨y|`. -/
noncomputable def pluggedScalar {n : ℕ} (D : OpenGraphLikeZX n) (x y : Fin n → ZMod 2) : ℂ :=
  D.scalar * D.diag.subdiagramWeight (boundaryFinset D) (boundaryAssign D x y)

/-- If `x` and `y` disagree on an overlapping wire `inp q₁ = out q₂`, then
`D.evalMatrix y x = 0`. -/
theorem evalMatrix_eq_zero_of_not_boundaryConsistent {n : ℕ} (D : OpenGraphLikeZX n)
    {x y : Fin n → ZMod 2} (hnc : ¬ boundaryConsistent D x y) :
    D.evalMatrix y x = 0 := by
  unfold OpenGraphLikeZX.evalMatrix
  rw [Finset.sum_eq_zero, mul_zero]
  intro z _
  have hnot : ¬ ((∀ q, z (D.inp q) = x q) ∧ (∀ q, z (D.out q) = y q)) := by
    rintro ⟨hx, hy⟩
    apply hnc
    intro q₁ q₂ heq
    rw [← hx q₁, heq, hy q₂]
  simp only [eq_false hnot, ↓reduceIte]

/-- **Exact basis-state plugging identity**: whenever `boundaryConsistent D x y`,
`D.evalMatrix y x = pluggedScalar D x y * (pluggedDiagram D x y).evalUnnorm`. -/
theorem evalMatrix_eq_pluggedScalar_mul_evalUnnorm {n : ℕ} (D : OpenGraphLikeZX n)
    {x y : Fin n → ZMod 2} (hc : boundaryConsistent D x y) :
    D.evalMatrix y x = pluggedScalar D x y * (pluggedDiagram D x y).evalUnnorm := by
  classical
  let B := boundaryFinset D
  let U := interiorFinset D
  have hdisj : Disjoint B U := disjoint_compl_right
  have hunion : B ∪ U = Finset.univ := Finset.union_compl B
  let eSplit : (Fin D.numVerts → ZMod 2) ≃ ({v // v ∈ B} → ZMod 2) × ({v // v ∈ U} → ZMod 2) :=
    { toFun := fun z => (fun v => z v.1, fun u => z u.1)
      invFun := fun p v => if hv : v ∈ B then p.1 ⟨v, hv⟩ else p.2 ⟨v, Finset.mem_compl.mpr hv⟩
      left_inv := fun z => by ext v; by_cases hv : v ∈ B <;> simp [hv]
      right_inv := fun ⟨zb, zu⟩ => by
        ext ⟨v, hv⟩
        · simp [hv]
        · have hnot : v ∉ B := Finset.mem_compl.mp hv
          simp [hnot] }
  let b0 : {v // v ∈ B} → ZMod 2 := fun v => boundaryAssign D x y v.1
  unfold OpenGraphLikeZX.evalMatrix pluggedScalar
  rw [mul_assoc]
  congr 1
  rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b0]
  · rw [evalUnnorm_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun zu _ => ?_
    have hcond :
        (∀ q, eSplit.symm (b0, zu) (D.inp q) = x q) ∧
        (∀ q, eSplit.symm (b0, zu) (D.out q) = y q) := by
      constructor
      · intro q
        have hin : D.inp q ∈ B :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        simp [eSplit, hin, b0, boundaryAssign_inp]
      · intro q
        have hout : D.out q ∈ B :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        simp [eSplit, hout, b0, boundaryAssign_out D hc]
    simp only [eq_true hcond, ↓reduceIte]
    rw [← hunion, D.diag.subdiagramWeight_union_disjoint hdisj]
    have hB_wt : D.diag.subdiagramWeight B (eSplit.symm (b0, zu)) =
        D.diag.subdiagramWeight B (boundaryAssign D x y) :=
      D.diag.subdiagramWeight_congr B fun v hv => by simp [eSplit, hv, b0]
    rw [hB_wt, mul_assoc]
    congr 1
    rw [subdiagramWeight_eq, subdiagramWeight_eq]
    have hcross :
        bitSign (∑ w : {v // v ∈ B}, ∑ u : {v // v ∈ U},
          eSplit.symm (b0, zu) w.1 * biadjMatrix D.diag.graph B U w u * eSplit.symm (b0, zu) u.1) =
        ∏ u : {v // v ∈ U},
          phaseFactor
            (((B.filter fun w => D.diag.graph.Adj u.1 w ∧ boundaryAssign D x y w = 1).card : ℝ) *
              Real.pi) (zu u) := by
      rw [Finset.sum_comm, bitSign_sum]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [phaseFactor_natMul_pi]
      congr 1
      have hcard_zmod :
          (((B.filter fun w => D.diag.graph.Adj u.1 w ∧ boundaryAssign D x y w = 1).card : ℕ) :
            ZMod 2) =
          ∑ w : {v // v ∈ B}, boundaryAssign D x y w.1 * biadjMatrix D.diag.graph B U w u := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        conv_rhs =>
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun w : {v // v ∈ B} => D.diag.graph.Adj u.1 w.1 ∧ boundaryAssign D x y w.1 = 1)]
        have hz : (∑ w ∈ Finset.univ.filter (fun w : {v // v ∈ B} =>
              ¬ (D.diag.graph.Adj u.1 w.1 ∧ boundaryAssign D x y w.1 = 1)),
            boundaryAssign D x y w.1 * biadjMatrix D.diag.graph B U w u) = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have hnot := (Finset.mem_filter.mp hw).2
          rw [biadjMatrix_apply]
          by_cases hadj : D.diag.graph.Adj w.1 u.1
          · have hb0' : boundaryAssign D x y w.1 ≠ 1 := fun h1 => hnot ⟨hadj.symm, h1⟩
            rcases zmod2_eq_zero_or_one (boundaryAssign D x y w.1) with h0 | h1
            · simp [h0]
            · exact absurd h1 hb0'
          · simp [hadj]
        rw [hz, add_zero]
        refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩)
          (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun w hw => ⟨w.1, Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩, rfl⟩)
          (fun w hw => ?_)
        have ⟨_, hadj, hb1⟩ := Finset.mem_filter.mp hw
        simp [biadjMatrix_apply, hadj.symm, hb1]
      rw [hcard_zmod, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hnotu : u.1 ∉ B := Finset.mem_compl.mp u.2
      simp only [eSplit, Equiv.coe_fn_symm_mk, w.2, ↓reduceDIte, hnotu, b0]
    have hphase_U :
        (∏ u : {v // v ∈ U}, phaseFactor ((pluggedDiagram D x y).phase u) (zu u)) =
        (∏ u ∈ U, phaseFactor (D.diag.phase u) (eSplit.symm (b0, zu) u)) *
          ∏ u : {v // v ∈ U},
            phaseFactor
              (((B.filter fun w => D.diag.graph.Adj u.1 w ∧ boundaryAssign D x y w = 1).card : ℝ) *
                Real.pi) (zu u) := by
      rw [← Finset.prod_coe_sort U, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      have hnotu : u.1 ∉ B := Finset.mem_compl.mp u.2
      simp [pluggedDiagram, phaseFactor_add, eSplit, hnotu, B]
    have hedge_U :
        edgePhase (pluggedDiagram D x y).graph Finset.univ zu =
        edgePhase D.diag.graph U (eSplit.symm (b0, zu)) := by
      rw [edgePhase_eq, edgePhase_eq]
      refine Finset.prod_bij (fun e _ => Sym2.map Subtype.val e)
        (fun e he => ?_) (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
        (fun e he => ?_) (fun e _ => ?_)
      · induction e using Sym2.ind with
        | _ a c =>
          have he' := (mem_filter_iff'.mp he).1
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
          refine mem_filter_iff'.mpr ⟨?_, fun v hv => ?_⟩
          · rw [SimpleGraph.mem_edgeFinset, Sym2.map_mk, SimpleGraph.mem_edgeSet]
            exact he'
          · rw [Sym2.map_mk] at hv
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · exact a.2
            · exact c.2
      · induction e using Sym2.ind with
        | _ a c =>
          have ⟨he1, he2⟩ := mem_filter_iff'.mp he
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he1
          have ha : a ∈ U := he2 a (Sym2.mem_mk_left a c)
          have hc' : c ∈ U := he2 c (Sym2.mem_mk_right a c)
          refine ⟨s(⟨a, ha⟩, ⟨c, hc'⟩),
            mem_filter_iff'.mpr ⟨?_, fun _ _ => Finset.mem_univ _⟩, rfl⟩
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact he1
      · induction e using Sym2.ind with
        | _ a c =>
          have hna : a.1 ∉ B := Finset.mem_compl.mp a.2
          have hnc' : c.1 ∉ B := Finset.mem_compl.mp c.2
          simp only [Sym2.map_mk, Sym2.lift_mk, eSplit, Equiv.coe_fn_symm_mk, hna, hnc',
            ↓reduceDIte]
          rfl
    rw [hphase_U, ← hcross, hedge_U]
    ring
  · intro zb _ hne
    refine Finset.sum_eq_zero fun zu _ => ?_
    have hnot : ¬ ((∀ q, eSplit.symm (zb, zu) (D.inp q) = x q) ∧
        (∀ q, eSplit.symm (zb, zu) (D.out q) = y q)) := by
      rintro ⟨hin, hout⟩
      apply hne
      ext ⟨v, hv⟩
      simp only [B, boundaryFinset, OpenGraphLikeZX.toOpenGraph, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · have h1 := hin q
        have hv' : D.inp q ∈ B :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        simp only [eSplit, Equiv.coe_fn_symm_mk, hv', ↓reduceDIte] at h1
        dsimp only [b0]
        rw [h1, boundaryAssign_inp]
      · have h1 := hout q
        have hv' : D.out q ∈ B :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        simp only [eSplit, Equiv.coe_fn_symm_mk, hv', ↓reduceDIte] at h1
        dsimp only [b0]
        rw [h1, boundaryAssign_out D hc]
    simp only [eq_false hnot, ↓reduceIte]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Plugging computational basis states adds only integer multiples of `π`, so it never increases
the number of non-Clifford spiders. -/
theorem pluggedDiagram_nonCliffordCount_le {n : ℕ} (D : OpenGraphLikeZX n)
    (x y : Fin n → ZMod 2) :
    (let _ : DecidablePred (fun u => IsCliffordPhase ((pluggedDiagram D x y).phase u)) :=
       fun _ => Classical.propDecidable _
     (Finset.univ.filter fun u => ¬ IsCliffordPhase ((pluggedDiagram D x y).phase u)).card) ≤
      D.nonCliffordCount := by
  classical
  unfold OpenGraphLikeZX.nonCliffordCount
  refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_)
    (fun _ _ _ _ h => Subtype.ext h)
  have hu' : ¬ IsCliffordPhase ((pluggedDiagram D x y).phase u) :=
    (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
  refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcl => hu' ?_⟩)
  change IsCliffordPhase (D.diag.phase u.1 +
    (((boundaryFinset D).filter fun w =>
        D.diag.graph.Adj u.1 w ∧ boundaryAssign D x y w = 1).card : ℝ) * Real.pi)
  have hpi_k : IsCliffordPhase
      ((((boundaryFinset D).filter fun w =>
          D.diag.graph.Adj u.1 w ∧ boundaryAssign D x y w = 1).card : ℝ) * Real.pi) :=
    (isCliffordPhase_iff _).mpr
      ⟨2 * ((boundaryFinset D).filter fun w =>
          D.diag.graph.Adj u.1 w ∧ boundaryAssign D x y w = 1).card, by push_cast; ring⟩
  exact (isCliffordPhase_add_iff_right hpi_k).mpr hcl

/-- Restricting any vertex permutation `p : Fin D.numVerts ≃ Fin D.numVerts` of `D` to the interior
vertices `U = interiorFinset D` yields a vertex permutation `p_U` of `pluggedDiagram D x y` whose
linear width is at most `linearWidth D.diag.graph p`. -/
theorem exists_perm_pluggedDiagram_linearWidth_le {n : ℕ} (D : OpenGraphLikeZX n)
    (x y : Fin n → ZMod 2) (p : Fin D.numVerts ≃ Fin D.numVerts) :
    ∃ pU : Fin (Fintype.card {v : Fin D.numVerts // v ∈ interiorFinset D}) ≃
        {v : Fin D.numVerts // v ∈ interiorFinset D},
      linearWidth (pluggedDiagram D x y).graph pU ≤ linearWidth D.diag.graph p := by
  classical
  let U := interiorFinset D
  let S : Finset (Fin D.numVerts) := Finset.univ.filter fun idx => p idx ∈ U
  let eOrd : Fin S.card ≃ S := S.orderIsoOfFin rfl |>.toEquiv
  let eS : S ≃ {v : Fin D.numVerts // v ∈ U} :=
    { toFun := fun idx => ⟨p idx.1, (Finset.mem_filter.mp idx.2).2⟩
      invFun := fun u =>
        ⟨p.symm u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun idx => Subtype.ext (p.symm_apply_apply idx.1)
      right_inv := fun u => Subtype.ext (p.apply_symm_apply u.1) }
  have hcard : Fintype.card {v : Fin D.numVerts // v ∈ U} = S.card := by
    rw [← Fintype.card_congr eS, Fintype.card_coe]
  let pU : Fin (Fintype.card {v : Fin D.numVerts // v ∈ U}) ≃ {v : Fin D.numVerts // v ∈ U} :=
    (finCongr hcard).trans (eOrd.trans eS)
  refine ⟨pU, ?_⟩
  rw [linearWidth_le_iff]
  intro k hk
  by_cases hk0 : k = 0
  · subst hk0
    have hemp : prefixSet pU 0 = ∅ := by ext u; simp [mem_prefixSet_iff]
    simp [prefixCutRank_eq, hemp]
  · have hkm : k - 1 < S.card := by
      have hk' : k ≤ S.card := hcard ▸ hk
      omega
    let m : ℕ := (eOrd ⟨k - 1, hkm⟩).1.val + 1
    have hm_le : m ≤ D.numVerts := (eOrd ⟨k - 1, hkm⟩).1.2
    have hpre : prefixSet pU k = Subtype.val ⁻¹' (prefixSet p m) := by
      ext u
      simp only [mem_prefixSet_iff, Set.mem_preimage]
      have hidx : eOrd (finCongr hcard (pU.symm u)) = eS.symm u := by
        simp [pU]
      have hval_eq : (eOrd (finCongr hcard (pU.symm u))).1 = p.symm u.1 := by
        rw [hidx]; rfl
      have hmono : ∀ a b : Fin S.card, a ≤ b ↔ (eOrd a).1 ≤ (eOrd b).1 := fun a b =>
        (S.orderIsoOfFin rfl).le_iff_le.symm
      constructor
      · intro hlt
        have hle : finCongr hcard (pU.symm u) ≤ ⟨k - 1, hkm⟩ := by
          change (pU.symm u).val ≤ k - 1; omega
        have hle' := (hmono _ _).mp hle
        rw [hval_eq] at hle'
        change (p.symm u.1).val < (eOrd ⟨k - 1, hkm⟩).1.val + 1
        exact Nat.lt_succ_of_le hle'
      · intro hlt
        have hle' : (eOrd (finCongr hcard (pU.symm u))).1 ≤ (eOrd ⟨k - 1, hkm⟩).1 := by
          rw [hval_eq]
          change (p.symm u.1).val ≤ (eOrd ⟨k - 1, hkm⟩).1.val
          exact Nat.lt_succ_iff.mp hlt
        have hle := (hmono _ _).mpr hle'
        change (pU.symm u).val ≤ k - 1 at hle
        omega
    rw [prefixCutRank_eq, hpre]
    have hind : (pluggedDiagram D x y).graph.cutRank (Subtype.val ⁻¹' prefixSet p m) ≤
        D.diag.graph.cutRank (prefixSet p m) :=
      (SimpleGraph.Embedding.induce (G := D.diag.graph)
        ({v : Fin D.numVerts | v ∈ U})).cutRank_preimage_le (prefixSet p m)
    rw [← prefixCutRank_eq] at hind
    exact hind.trans (prefixCutRank_le_linearWidth D.diag.graph p hm_le)

end Papers.arxiv_2603_06764
