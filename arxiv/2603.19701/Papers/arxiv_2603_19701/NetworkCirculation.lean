module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Shibatani, Yutaro Yamaguchi,
   "Envy-Free School Redistricting Between Two Groups", arXiv:2603.19701,
   https://arxiv.org/abs/2603.19701. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19701.Defs
public import Mathlib.Data.Rat.Defs
import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Network Circulation Integrality and Balanced Allocations (Lemma 3)

Formalizes the integrality of lower- and upper-bounded network circulations (Schrijver,
*Combinatorial Optimization*, Theorems 11.2–11.3) via reduction to integral maximum flow
(`Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense_correct`), and applies it to the exact
network flow construction of Figure 1 (`fig:a`) and Lemma 3 (`lem:d`, `main.tex:233-368`) of
Daisuke Shibatani and Yutaro Yamaguchi, *"Envy-Free School Redistricting Between Two Groups"*
(`arXiv:2603.19701`).

## Main definitions

* `Papers.arxiv_2603_19701.DirectedNetwork`: a directed multigraph with integer lower and
  upper flow bounds `lo e ≤ hi e`.
* `Papers.arxiv_2603_19701.DirectedNetwork.IsCirculation`: capacity-feasible circulation
  satisfying flow conservation at every vertex (`main.tex:347-351`).
* `Papers.arxiv_2603_19701.BalanceVertex`, `BalanceEdge`, `balanceNetwork`,
  `balanceRatFlow`: the exact circulation network and half-integral circulation of Figure 1
  and Lemma 3 (`main.tex:241-360`).

## Main results

* `Papers.arxiv_2603_19701.exists_int_circulation_of_rat_circulation`: any finite directed
  network with integer bounds admitting a rational circulation admits an integral circulation.
* `Papers.arxiv_2603_19701.exists_balanced_amountPreserving_of_perfectlySwapped`: Lemma 3
  (`lem:d`, `main.tex:233-368`), producing an amount-preserving allocation `A` with
  `||A⁻¹_1(k)| - |A⁻¹_2(k)|| ≤ 1` for all `k ∈ M` and `A(j) ∈ {B(j), B'(j)}` for all `j ∈ N`.
-/

public section

namespace Papers.arxiv_2603_19701

open Cslib.Algorithms.Lean.MaxFlow

/-! ### General directed networks and circulation integrality -/

/-- A directed multigraph `(V, E)` with nonnegative integer lower bounds `lo` and upper bounds
`hi` (`main.tex:244-272`). -/
@[ext]
structure DirectedNetwork (V E : Type*) where
  /-- Tail (source) vertex of each directed edge. -/
  src : E → V
  /-- Head (target) vertex of each directed edge. -/
  dst : E → V
  /-- Lower bound `ℓ(e)` on edge flow. -/
  lo : E → ℕ
  /-- Upper bound `u(e)` on edge flow. -/
  hi : E → ℕ
  /-- Consistency `ℓ(e) ≤ u(e)`. -/
  lo_le_hi : ∀ e : E, lo e ≤ hi e

namespace DirectedNetwork

variable {V E : Type*} (G : DirectedNetwork V E)

/-- Outgoing edge set `δ⁺(v)` of vertex `v` (`main.tex:350`). -/
def outEdges [Fintype E] [DecidableEq V] (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.src e = v

/-- Incoming edge set `δ⁻(v)` of vertex `v` (`main.tex:350`). -/
def inEdges [Fintype E] [DecidableEq V] (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ G.dst e = v

/-- A *circulation* on `G` over `K` (`main.tex:347-351`): a flow `f : E → K` satisfying the
capacity constraints `ℓ(e) ≤ f(e) ≤ u(e)` and flow conservation at every vertex `v ∈ V`. -/
def IsCirculation [Fintype E] [DecidableEq V] {K : Type*} [AddCommMonoid K] [LE K] [NatCast K]
    (f : E → K) : Prop :=
  (∀ e : E, (G.lo e : K) ≤ f e ∧ f e ≤ (G.hi e : K)) ∧
  ∀ v : V, ∑ e ∈ G.outEdges v, f e = ∑ e ∈ G.inEdges v, f e

theorem isCirculation_iff [Fintype E] [DecidableEq V] {K : Type*} [AddCommMonoid K] [LE K]
    [NatCast K] {f : E → K} :
    G.IsCirculation f ↔
      (∀ e : E, (G.lo e : K) ≤ f e ∧ f e ≤ (G.hi e : K)) ∧
      ∀ v : V, ∑ e ∈ G.outEdges v, f e = ∑ e ∈ G.inEdges v, f e := by
  rfl

end DirectedNetwork

section CirculationIntegrality

private abbrev AuxV (V : Type*) := Option (Option V)

private abbrev auxSrc {V : Type*} : AuxV V := none
private abbrev auxSnk {V : Type*} : AuxV V := some none
private abbrev auxOrig {V : Type*} (v : V) : AuxV V := some (some v)

private theorem auxSrc_ne_auxSnk {V : Type*} : (auxSrc : AuxV V) ≠ auxSnk :=
  fun h ↦ by cases h

private def vertexDemand {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedNetwork V E) (v : V) : ℤ :=
  (∑ e ∈ G.inEdges v, (G.lo e : ℤ)) - (∑ e ∈ G.outEdges v, (G.lo e : ℤ))

private theorem sum_vertexDemand_eq_zero {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedNetwork V E) : ∑ v : V, vertexDemand G v = 0 := by
  simp only [vertexDemand, Finset.sum_sub_distrib]
  have h1 : ∑ v : V, ∑ e ∈ G.inEdges v, (G.lo e : ℤ) = ∑ e : E, (G.lo e : ℤ) := by
    simpa [DirectedNetwork.inEdges] using
      (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset E)) (t := Finset.univ)
        (g := G.dst) (f := fun e ↦ (G.lo e : ℤ)) (fun _ _ ↦ Finset.mem_univ _))
  have h2 : ∑ v : V, ∑ e ∈ G.outEdges v, (G.lo e : ℤ) = ∑ e : E, (G.lo e : ℤ) := by
    simpa [DirectedNetwork.outEdges] using
      (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset E)) (t := Finset.univ)
        (g := G.src) (f := fun e ↦ (G.lo e : ℤ)) (fun _ _ ↦ Finset.mem_univ _))
  rw [h1, h2, sub_self]

private def auxCap {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedNetwork V E) : AuxV V → AuxV V → ℕ
  | none, some (some v) => (vertexDemand G v).toNat
  | some (some v), some none => (-vertexDemand G v).toNat
  | some (some u), some (some v) =>
      ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e = u ∧ G.dst e = v), (G.hi e - G.lo e)
  | _, _ => 0

private def auxNetwork {V E : Type*} [Fintype E] [DecidableEq V]
    (G : DirectedNetwork V E) : Network (AuxV V) where
  cap := auxCap G
  s := auxSrc
  t := auxSnk

private def totalSupply {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedNetwork V E) : ℕ :=
  ∑ v : V, (vertexDemand G v).toNat

private theorem totalSupply_eq_totalDemand {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedNetwork V E) :
    totalSupply G = ∑ v : V, (-vertexDemand G v).toNat := by
  have hsum := sum_vertexDemand_eq_zero G
  have hsplit : ∀ v : V,
      vertexDemand G v = ((vertexDemand G v).toNat : ℤ) - ((-vertexDemand G v).toNat : ℤ) := by
    intro v
    omega
  have hz : (∑ v : V, ((vertexDemand G v).toNat : ℤ)) -
      (∑ v : V, ((-vertexDemand G v).toNat : ℤ)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa only [← hsplit] using hsum
  have hnat : ((totalSupply G : ℕ) : ℤ) = ((∑ v : V, (-vertexDemand G v).toNat : ℕ) : ℤ) := by
    simp only [totalSupply, Nat.cast_sum]
    omega
  exact Int.ofNat.inj hnat

private theorem sum_auxV {V K : Type*} [Fintype V] [AddCommMonoid K] (f : AuxV V → K) :
    ∑ x : AuxV V, f x = f auxSrc + f auxSnk + ∑ v : V, f (auxOrig v) := by
  change ∑ x : Option (Option V), f x = f none + f (some none) + ∑ v : V, f (some (some v))
  rw [Fintype.sum_option, Fintype.sum_option, add_assoc]

private theorem cutCapacity_auxNetwork_ge_totalSupply {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (G : DirectedNetwork V E) {f : E → ℚ} (hf : G.IsCirculation f)
    {S : Finset (AuxV V)} (hS : (auxNetwork G).IsCut S) :
    totalSupply G ≤ (auxNetwork G).cutCapacity S := by
  classical
  let S₀ : Finset V := Finset.univ.filter fun v ↦ auxOrig v ∈ S
  let g : E → ℚ := fun e ↦ f e - (G.lo e : ℚ)
  have hg_nonneg : ∀ e : E, 0 ≤ g e := fun e ↦ by
    have h := (hf.1 e).1
    dsimp only [g]
    linarith
  have hg_le : ∀ e : E, g e ≤ ((G.hi e - G.lo e : ℕ) : ℚ) := fun e ↦ by
    have h1 := (hf.1 e).2
    have h2 := G.lo_le_hi e
    dsimp only [g]
    rw [Nat.cast_sub h2]
    linarith
  have hcons : ∀ v : V,
      (∑ e ∈ G.outEdges v, g e) - (∑ e ∈ G.inEdges v, g e) = (vertexDemand G v : ℚ) := by
    intro v
    simp only [g, Finset.sum_sub_distrib, vertexDemand]
    have hfv := hf.2 v
    push_cast
    linarith
  -- Sum flow balance of `g` over `v ∈ S₀`.
  have hsum_dem :
      ∑ v ∈ S₀, (vertexDemand G v : ℚ) ≤
        ∑ u ∈ S₀, ∑ v ∈ Finset.univ \ S₀, ((auxCap G (auxOrig u) (auxOrig v) : ℕ) : ℚ) := by
    have h1 : ∑ v ∈ S₀, (vertexDemand G v : ℚ) =
        (∑ v ∈ S₀, ∑ e ∈ G.outEdges v, g e) - (∑ v ∈ S₀, ∑ e ∈ G.inEdges v, g e) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ (hcons v).symm
    have hout : ∑ v ∈ S₀, ∑ e ∈ G.outEdges v, g e =
        ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ∈ S₀), g e := by
      have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun e : E ↦ G.src e ∈ S₀)
        (t := S₀) (g := G.src) (f := g) (fun e he ↦ (Finset.mem_filter.mp he).2)
      rw [← this]
      refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext e
      simp only [DirectedNetwork.outEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h ▸ hv, h⟩, fun h ↦ h.2⟩
    have hin : ∑ v ∈ S₀, ∑ e ∈ G.inEdges v, g e =
        ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.dst e ∈ S₀), g e := by
      have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun e : E ↦ G.dst e ∈ S₀)
        (t := S₀) (g := G.dst) (f := g) (fun e he ↦ (Finset.mem_filter.mp he).2)
      rw [← this]
      refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext e
      simp only [DirectedNetwork.inEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h ▸ hv, h⟩, fun h ↦ h.2⟩
    have hsplit_out :
        ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ∈ S₀), g e =
          (∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ∈ S₀ ∧ G.dst e ∈ S₀), g e) +
          (∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ∈ S₀ ∧ G.dst e ∉ S₀), g e) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun e : E ↦ G.dst e ∈ S₀)]
      congr 1 <;> (congr 1; ext e; simp)
    have hsplit_in :
        ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.dst e ∈ S₀), g e =
          (∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ∈ S₀ ∧ G.dst e ∈ S₀), g e) +
          (∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ∉ S₀ ∧ G.dst e ∈ S₀), g e) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun e : E ↦ G.src e ∈ S₀)]
      congr 1 <;> (congr 1; ext e; simp [and_comm])
    have hcross_le :
        ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ∈ S₀ ∧ G.dst e ∉ S₀), g e ≤
          ∑ u ∈ S₀, ∑ v ∈ Finset.univ \ S₀, ((auxCap G (auxOrig u) (auxOrig v) : ℕ) : ℚ) := by
      have hfib :
          ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ∈ S₀ ∧ G.dst e ∉ S₀), g e =
            ∑ u ∈ S₀, ∑ v ∈ Finset.univ \ S₀,
              ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e = u ∧ G.dst e = v), g e := by
        rw [← Finset.sum_product']
        symm
        have := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun e : E ↦ G.src e ∈ S₀ ∧ G.dst e ∉ S₀)
          (t := S₀ ×ˢ (Finset.univ \ S₀)) (g := fun e ↦ (G.src e, G.dst e)) (f := g)
          (fun e he ↦ by
            have h := (Finset.mem_filter.mp he).2
            exact Finset.mem_product.mpr ⟨h.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h.2⟩⟩)
        rw [← this]
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        rcases p with ⟨u, v⟩
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have hp2' := (Finset.mem_sdiff.mp hp2).2
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun h ↦ ⟨⟨h.1 ▸ hp1, h.2 ▸ hp2'⟩, h⟩, fun h ↦ h.2⟩
      rw [hfib]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      simp only [auxCap, Nat.cast_sum]
      exact Finset.sum_le_sum fun e _ ↦ hg_le e
    have hback_nonneg :
        0 ≤ ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e ∉ S₀ ∧ G.dst e ∈ S₀), g e :=
      Finset.sum_nonneg fun e _ ↦ hg_nonneg e
    linarith
  -- Lower bound the auxiliary cut capacity by the three disjoint arc classes leaving `S`.
  have hcut_eq :
      (auxNetwork G).cutCapacity S =
        (∑ v ∈ Finset.univ \ S₀, (vertexDemand G v).toNat) +
        (∑ v ∈ S₀, (-vertexDemand G v).toNat) +
        ∑ u ∈ S₀, ∑ v ∈ Finset.univ \ S₀, auxCap G (auxOrig u) (auxOrig v) := by
    have hS_src : auxSrc ∈ S := hS.1
    have hS_snk : auxSnk ∉ S := hS.2
    have hmem_S₀ : ∀ v : V, v ∈ S₀ ↔ auxOrig v ∈ S := by
      intro v; simp [S₀]
    have hmem_notS₀ : ∀ v : V, v ∈ Finset.univ \ S₀ ↔ auxOrig v ∈ Finset.univ \ S := by
      intro v; simp [S₀]
    unfold Network.cutCapacity auxNetwork
    dsimp only
    have hinner : ∀ x : AuxV V,
        ∑ y ∈ Finset.univ \ S, auxCap G x y =
          ∑ y : AuxV V, if y ∈ Finset.univ \ S then auxCap G x y else 0 := fun x ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext y; simp
    calc
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, auxCap G u v
          = ∑ u ∈ S, ∑ y : AuxV V, if y ∈ Finset.univ \ S then auxCap G u y else 0 :=
            Finset.sum_congr rfl fun u _ ↦ hinner u
      _ = ∑ u : AuxV V,
            if u ∈ S then ∑ y : AuxV V, if y ∈ Finset.univ \ S then auxCap G u y else 0 else 0 := by
            rw [← Finset.sum_filter]
            congr 1; ext u; simp
      _ = (∑ v ∈ Finset.univ \ S₀, (vertexDemand G v).toNat) +
          (∑ v ∈ S₀, (-vertexDemand G v).toNat) +
          ∑ u ∈ S₀, ∑ v ∈ Finset.univ \ S₀, auxCap G (auxOrig u) (auxOrig v) := by
            rw [sum_auxV]
            simp only [hS_src, ↓reduceIte, hS_snk]
            have hsrc_term :
                (∑ y : AuxV V, if y ∈ Finset.univ \ S then auxCap G auxSrc y else 0) =
                  ∑ v ∈ Finset.univ \ S₀, (vertexDemand G v).toNat := by
              rw [sum_auxV]
              have h0 : auxCap G auxSrc auxSrc = 0 := rfl
              have h1 : auxCap G auxSrc auxSnk = 0 := rfl
              simp only [h0, h1, ite_self, zero_add]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun v _ ↦ rfl
              ext v
              simp [hmem_notS₀]
            have horig_term :
                (∑ u : V, if auxOrig u ∈ S then
                    ∑ y : AuxV V, if y ∈ Finset.univ \ S then auxCap G (auxOrig u) y else 0
                  else 0) =
                  (∑ u ∈ S₀, (-vertexDemand G u).toNat) +
                    ∑ u ∈ S₀, ∑ v ∈ Finset.univ \ S₀, auxCap G (auxOrig u) (auxOrig v) := by
              rw [← Finset.sum_filter,
                show Finset.univ.filter (fun u : V ↦ auxOrig u ∈ S) = S₀ from rfl,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [sum_auxV]
              have h0 : auxCap G (auxOrig u) auxSrc = 0 := rfl
              have hsnk_mem : auxSnk ∈ Finset.univ \ S :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS_snk⟩
              simp only [h0, ite_self, zero_add, hsnk_mem, ↓reduceIte]
              congr 1
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun v _ ↦ rfl
              ext v
              simp [hmem_notS₀]
            rw [hsrc_term, horig_term]
            omega
  -- Combine `hsum_dem` and `hcut_eq` in `ℚ`.
  have htotal_split :
      (totalSupply G : ℚ) =
        (∑ v ∈ S₀, ((vertexDemand G v).toNat : ℚ)) +
        (∑ v ∈ Finset.univ \ S₀, ((vertexDemand G v).toNat : ℚ)) := by
    simp only [totalSupply, Nat.cast_sum]
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S₀)]
  have hdem_split :
      ∑ v ∈ S₀, (vertexDemand G v : ℚ) =
        (∑ v ∈ S₀, ((vertexDemand G v).toNat : ℚ)) -
        (∑ v ∈ S₀, ((-vertexDemand G v).toNat : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hz : vertexDemand G v =
        ((vertexDemand G v).toNat : ℤ) - ((-vertexDemand G v).toNat : ℤ) := by omega
    exact_mod_cast hz
  have hq_le : (totalSupply G : ℚ) ≤ ((auxNetwork G).cutCapacity S : ℚ) := by
    rw [hcut_eq]
    push_cast
    linarith
  exact_mod_cast hq_le

private theorem exists_split_le {α : Type*} (s : Finset α) (c : α → ℕ)
    {total : ℕ} (htotal : total ≤ ∑ a ∈ s, c a) :
    ∃ g : α → ℕ, (∀ a ∈ s, g a ≤ c a) ∧ ∑ a ∈ s, g a = total := by
  classical
  induction s using Finset.induction_on generalizing total with
  | empty =>
    simp only [Finset.sum_empty, Nat.le_zero] at htotal
    exact ⟨fun _ ↦ 0, by simp, by simp [htotal]⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at htotal
    let take := min total (c a)
    have hrem : total - take ≤ ∑ x ∈ s, c x := by omega
    obtain ⟨g, hgle, hgsum⟩ := ih hrem
    refine ⟨Function.update g a take, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · simp [take]
      · have hne : x ≠ a := fun h ↦ ha (h ▸ hxs)
        simp [Function.update_of_ne hne, hgle x hxs]
    · rw [Finset.sum_insert ha, Function.update_self]
      have hrest : ∑ x ∈ s, Function.update g a take x = ∑ x ∈ s, g x := by
        refine Finset.sum_congr rfl fun x hxs ↦ ?_
        have hne : x ≠ a := fun h ↦ ha (h ▸ hxs)
        exact Function.update_of_ne hne _ _
      rw [hrest, hgsum]
      omega

/-- **Integrality of network circulations** (Schrijver, *Combinatorial Optimization*, Theorems
11.2–11.3, cited at `main.tex:362-363`): if a finite directed network with integer lower and
upper bounds admits a rational circulation `f : E → ℚ`, then it admits an integral circulation
`f̃ : E → ℤ`. -/
theorem exists_int_circulation_of_rat_circulation {V E : Type*} [Finite V] [Fintype E]
    [DecidableEq V] (G : DirectedNetwork V E)
    (hf : ∃ f : E → ℚ, G.IsCirculation f) :
    ∃ f' : E → ℤ, G.IsCirculation f' := by
  classical
  have := Fintype.ofFinite V
  rcases hf with ⟨f, hf⟩
  let eV : AuxV V ≃ Fin (Fintype.card (AuxV V)) := Fintype.equivFin (AuxV V)
  let Nfin : Network (Fin (Fintype.card (AuxV V))) := (auxNetwork G).reindex eV
  have hst : Nfin.s ≠ Nfin.t := fun h ↦ auxSrc_ne_auxSnk (eV.injective h)
  let out := edmondsKarpDense Nfin
  have hout := edmondsKarpDense_correct (N := Nfin) hst
  have hval_fin : out.flow.value = (Nfin.cutCapacity out.cut : ℤ) := hout.2.2.1
  let F : (auxNetwork G).Flow := out.flow.ofReindex eV
  -- Lower bound `F.value` via the minimum cut capacity and fractional weak duality.
  have hval_ge : (totalSupply G : ℤ) ≤ F.value := by
    let S : Finset (AuxV V) := out.cut.map eV.symm.toEmbedding
    have hS_cut : (auxNetwork G).IsCut S := by
      have hcut_fin : Nfin.IsCut out.cut := hout.2.1.1
      refine ⟨?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨Nfin.s, hcut_fin.1, by simp [Nfin, Network.reindex, auxNetwork]⟩
      · intro hmem
        rcases Finset.mem_map.mp hmem with ⟨x, hx, hxe⟩
        have hx' : x = Nfin.t := by
          apply eV.symm.injective
          simpa [Nfin, Network.reindex, auxNetwork] using hxe
        exact hcut_fin.2 (hx' ▸ hx)
    have hcut_eq : (auxNetwork G).cutCapacity S = Nfin.cutCapacity out.cut := by
      unfold Network.cutCapacity
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsdiff : Finset.univ \ S = (Finset.univ \ out.cut).map eV.symm.toEmbedding := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding, S]
        constructor
        · intro hx
          refine ⟨eV x, ?_, by simp⟩
          intro hmem
          exact hx ⟨eV x, hmem, by simp⟩
        · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hze⟩
          exact hy ((eV.symm.injective hze) ▸ hz)
      rw [hsdiff, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [Nfin, Network.reindex]
    have hF_val : F.value = out.flow.value := by
      unfold Network.Flow.value Network.Flow.netOut
      have h1 : ∑ w : AuxV V, (F (auxNetwork G).s w : ℤ) =
          ∑ w : Fin (Fintype.card (AuxV V)), (out.flow Nfin.s w : ℤ) :=
        Fintype.sum_equiv eV _ _ fun w ↦ by
          simp [F, Network.Flow.ofReindex, Nfin, Network.reindex]
      have h2 : ∑ u : AuxV V, (F u (auxNetwork G).s : ℤ) =
          ∑ u : Fin (Fintype.card (AuxV V)), (out.flow u Nfin.s : ℤ) :=
        Fintype.sum_equiv eV _ _ fun u ↦ by
          simp [F, Network.Flow.ofReindex, Nfin, Network.reindex]
      rw [h1, h2]
    have hge := cutCapacity_auxNetwork_ge_totalSupply G hf hS_cut
    omega
  -- Upper bound `F.value` by `totalSupply G`, forcing saturation of source and sink arcs.
  have hF_in_src : ∀ x : AuxV V, F x auxSrc = 0 := fun x ↦ by
    have h := F.le_cap x auxSrc
    have h0 : (auxNetwork G).cap x auxSrc = 0 := by
      cases x with
      | none => rfl
      | some o => cases o <;> rfl
    omega
  have hF_out_snk : ∀ y : AuxV V, F auxSnk y = 0 := fun y ↦ by
    have h := F.le_cap auxSnk y
    have h0 : (auxNetwork G).cap auxSnk y = 0 := by
      cases y with
      | none => rfl
      | some o => cases o <;> rfl
    omega
  have hF_src_snk : F auxSrc auxSnk = 0 := by
    have h := F.le_cap auxSrc auxSnk
    have h0 : (auxNetwork G).cap auxSrc auxSnk = 0 := rfl
    omega
  have hF_val_eq : F.value = ∑ v : V, (F auxSrc (auxOrig v) : ℤ) := by
    change (∑ w : AuxV V, (F auxSrc w : ℤ)) - (∑ u : AuxV V, (F u auxSrc : ℤ)) = _
    rw [sum_auxV]
    simp only [hF_in_src, hF_src_snk, Nat.cast_zero, Finset.sum_const_zero, sub_zero, add_zero,
      zero_add]
  have hsrc_le : ∀ v : V, F auxSrc (auxOrig v) ≤ (vertexDemand G v).toNat := fun v ↦
    F.le_cap auxSrc (auxOrig v)
  have hsrc_sum_eq : ∑ v : V, F auxSrc (auxOrig v) = totalSupply G := by
    have hle : ∑ v : V, F auxSrc (auxOrig v) ≤ totalSupply G :=
      Finset.sum_le_sum fun v _ ↦ hsrc_le v
    have hge_nat : totalSupply G ≤ ∑ v : V, F auxSrc (auxOrig v) := by
      have : (totalSupply G : ℤ) ≤ ∑ v : V, (F auxSrc (auxOrig v) : ℤ) := hF_val_eq ▸ hval_ge
      rw [← Nat.cast_sum] at this
      exact_mod_cast this
    omega
  have hsrc_sat : ∀ v : V, F auxSrc (auxOrig v) = (vertexDemand G v).toNat :=
    Allocation.eq_of_le_of_sum_eq hsrc_le hsrc_sum_eq
  -- Sink arcs are likewise saturated since total net outflow over all vertices is `0`.
  have hnet_zero : ∑ x : AuxV V, F.netOut x = 0 := by
    simp only [Network.Flow.netOut, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact sub_self _
  have hsnk_sum : ∑ v : V, F (auxOrig v) auxSnk = ∑ v : V, (-vertexDemand G v).toNat := by
    rw [sum_auxV] at hnet_zero
    have hmid : ∑ v : V, F.netOut (auxOrig v) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ F.netOut_eq_zero (fun h ↦ by cases h) (fun h ↦ by cases h)
    have hsnk_net : F.netOut auxSnk = -∑ v : V, (F (auxOrig v) auxSnk : ℤ) := by
      change (∑ w : AuxV V, (F auxSnk w : ℤ)) - (∑ u : AuxV V, (F u auxSnk : ℤ)) = _
      rw [sum_auxV (f := fun u ↦ (F u auxSnk : ℤ))]
      simp [hF_out_snk, hF_src_snk]
    have hval_tot : F.value = (totalSupply G : ℤ) := by
      rw [hF_val_eq, ← Nat.cast_sum, hsrc_sum_eq]
    have hval_is : F.netOut auxSrc = (totalSupply G : ℤ) := hval_tot
    have hcast : (∑ v : V, (F (auxOrig v) auxSnk : ℤ)) = (totalSupply G : ℤ) := by
      linarith
    rw [← Nat.cast_sum] at hcast
    have hnat : ∑ v : V, F (auxOrig v) auxSnk = totalSupply G := by exact_mod_cast hcast
    exact hnat.trans (totalSupply_eq_totalDemand G)
  have hsnk_sat : ∀ v : V, F (auxOrig v) auxSnk = (-vertexDemand G v).toNat :=
    Allocation.eq_of_le_of_sum_eq (fun v ↦ F.le_cap (auxOrig v) auxSnk) hsnk_sum
  -- Split each aggregated integral arc flow `F (auxOrig u) (auxOrig v)` across parallel edges.
  have hsplit : ∀ u v : V, ∃ g : E → ℕ,
      (∀ e ∈ Finset.univ.filter (fun e : E ↦ G.src e = u ∧ G.dst e = v),
        g e ≤ G.hi e - G.lo e) ∧
      ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e = u ∧ G.dst e = v), g e =
        F (auxOrig u) (auxOrig v) := fun u v ↦
    exists_split_le _ (fun e ↦ G.hi e - G.lo e) (F.le_cap (auxOrig u) (auxOrig v))
  choose g hg_le hg_sum using hsplit
  let f' : E → ℤ := fun e ↦ (G.lo e : ℤ) + (g (G.src e) (G.dst e) e : ℤ)
  refine ⟨f', fun e ↦ ?_, fun v ↦ ?_⟩
  · have hle : g (G.src e) (G.dst e) e ≤ G.hi e - G.lo e :=
      hg_le (G.src e) (G.dst e) e (by simp)
    have hlo := G.lo_le_hi e
    dsimp only [f']
    omega
  · -- Conservation at `v` follows from `F.conserve (auxOrig v)` and arc saturation.
    have hout_g :
        ∑ e ∈ G.outEdges v, (g (G.src e) (G.dst e) e : ℤ) =
          ∑ w : V, (F (auxOrig v) (auxOrig w) : ℤ) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := G.outEdges v) (t := Finset.univ)
        (g := G.dst) (f := fun e ↦ (g (G.src e) (G.dst e) e : ℤ)) (fun _ _ ↦ Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hset : (G.outEdges v).filter (fun e ↦ G.dst e = w) =
          Finset.univ.filter (fun e : E ↦ G.src e = v ∧ G.dst e = w) := by
        ext e; simp [DirectedNetwork.outEdges]
      rw [hset]
      calc
        ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e = v ∧ G.dst e = w),
            (g (G.src e) (G.dst e) e : ℤ)
            = ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e = v ∧ G.dst e = w),
                (g v w e : ℤ) := Finset.sum_congr rfl fun e he ↦ by
                  rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
                  rw [h1, h2]
        _ = ((∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e = v ∧ G.dst e = w),
              g v w e : ℕ) : ℤ) := by rw [Nat.cast_sum]
        _ = (F (auxOrig v) (auxOrig w) : ℤ) := by rw [hg_sum v w]
    have hin_g :
        ∑ e ∈ G.inEdges v, (g (G.src e) (G.dst e) e : ℤ) =
          ∑ u : V, (F (auxOrig u) (auxOrig v) : ℤ) := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := G.inEdges v) (t := Finset.univ)
        (g := G.src) (f := fun e ↦ (g (G.src e) (G.dst e) e : ℤ)) (fun _ _ ↦ Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hset : (G.inEdges v).filter (fun e ↦ G.src e = u) =
          Finset.univ.filter (fun e : E ↦ G.src e = u ∧ G.dst e = v) := by
        ext e; simp [DirectedNetwork.inEdges, and_comm]
      rw [hset]
      calc
        ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e = u ∧ G.dst e = v),
            (g (G.src e) (G.dst e) e : ℤ)
            = ∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e = u ∧ G.dst e = v),
                (g u v e : ℤ) := Finset.sum_congr rfl fun e he ↦ by
                  rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
                  rw [h1, h2]
        _ = ((∑ e ∈ Finset.univ.filter (fun e : E ↦ G.src e = u ∧ G.dst e = v),
              g u v e : ℕ) : ℤ) := by rw [Nat.cast_sum]
        _ = (F (auxOrig u) (auxOrig v) : ℤ) := by rw [hg_sum u v]
    have hconsF := congrArg (Nat.cast (R := ℤ))
      (F.conserve (auxOrig v) (fun h ↦ by cases h) (fun h ↦ by cases h))
    rw [Nat.cast_sum, Nat.cast_sum, sum_auxV, sum_auxV] at hconsF
    simp only [hF_in_src, hF_out_snk, hsrc_sat, hsnk_sat, Nat.cast_zero, add_zero,
      zero_add] at hconsF
    have hdem_def : vertexDemand G v =
        (∑ e ∈ G.inEdges v, (G.lo e : ℤ)) - (∑ e ∈ G.outEdges v, (G.lo e : ℤ)) := rfl
    have hdem_eq : vertexDemand G v =
        ((vertexDemand G v).toNat : ℤ) - ((-vertexDemand G v).toNat : ℤ) := by omega
    simp only [f', Finset.sum_add_distrib, hout_g, hin_g]
    linarith

end CirculationIntegrality

/-! ### Lemma 3 (`lem:d`): Balancing network from Figure 1 (`main.tex:233-368`) -/

/-- Vertex set `V = {r⁺} ∪ N ∪ (M × {1, 2}) ∪ M ∪ {r⁻}` of the circulation network in
Lemma 3 (`lem:d`) and Figure 1 (`main.tex:242-243`). -/
inductive BalanceVertex (N M : Type*) where
  /-- Source vertex `r⁺`. -/
  | source
  /-- Student vertex `j ∈ N`. -/
  | student (j : N)
  /-- School-group pair vertex `(k, h) ∈ M × {1, 2}`. -/
  | schoolGroup (k : M) (h : Fin 2)
  /-- School vertex `k ∈ M`. -/
  | school (k : M)
  /-- Sink vertex `r⁻`. -/
  | sink
  deriving DecidableEq

/-- Edge set `E = E_s ∪ E_N ∪ E_G ∪ E_M ∪ E_r` of the circulation network in Lemma 3 (`lem:d`)
and Figure 1 (`main.tex:244-272`). The `Bool` index on `studentChoice` models the two arcs
`(j, (B(j), g(j)))` and `(j, (B'(j), g(j)))`, allowing parallel edges when `B(j) = B'(j)`. -/
inductive BalanceEdge (N M : Type*) where
  /-- Edge `(r⁺, j) ∈ E_s` (`ℓ = u = 1`). -/
  | fromSource (j : N)
  /-- Edge `(j, (k, g(j))) ∈ E_N` for `k = B(j)` (`false`) or `k = B'(j)` (`true`). -/
  | studentChoice (j : N) (useSwap : Bool)
  /-- Edge `((k, h), k) ∈ E_G` (`ℓ = ⌊c_k/2⌋`, `u = ⌈c_k/2⌉`). -/
  | groupToSchool (k : M) (h : Fin 2)
  /-- Edge `(k, r⁻) ∈ E_M` (`ℓ = u = c_k`). -/
  | toSink (k : M)
  /-- Return edge `(r⁻, r⁺) ∈ E_r` (`ℓ = u = n`). -/
  | returnEdge
  deriving DecidableEq

private def balanceVertexEquiv (N M : Type*) :
    BalanceVertex N M ≃ Unit ⊕ N ⊕ (M × Fin 2) ⊕ M ⊕ Unit where
  toFun
    | .source => .inl ()
    | .student j => .inr (.inl j)
    | .schoolGroup k h => .inr (.inr (.inl (k, h)))
    | .school k => .inr (.inr (.inr (.inl k)))
    | .sink => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl () => .source
    | .inr (.inl j) => .student j
    | .inr (.inr (.inl (k, h))) => .schoolGroup k h
    | .inr (.inr (.inr (.inl k))) => .school k
    | .inr (.inr (.inr (.inr ()))) => .sink
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨⟩ | j | ⟨k, h⟩ | k | ⟨⟩ <;> rfl

private def balanceEdgeEquiv (N M : Type*) :
    BalanceEdge N M ≃ N ⊕ (N × Bool) ⊕ (M × Fin 2) ⊕ M ⊕ Unit where
  toFun
    | .fromSource j => .inl j
    | .studentChoice j b => .inr (.inl (j, b))
    | .groupToSchool k h => .inr (.inr (.inl (k, h)))
    | .toSink k => .inr (.inr (.inr (.inl k)))
    | .returnEdge => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl j => .fromSource j
    | .inr (.inl (j, b)) => .studentChoice j b
    | .inr (.inr (.inl (k, h))) => .groupToSchool k h
    | .inr (.inr (.inr (.inl k))) => .toSink k
    | .inr (.inr (.inr (.inr ()))) => .returnEdge
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with j | ⟨j, b⟩ | ⟨k, h⟩ | k | ⟨⟩ <;> rfl

private instance instFintypeBalanceVertex {N M : Type*} [Fintype N] [Fintype M] :
    Fintype (BalanceVertex N M) :=
  Fintype.ofEquiv _ (balanceVertexEquiv N M).symm

private instance instFintypeBalanceEdge {N M : Type*} [Fintype N] [Fintype M] :
    Fintype (BalanceEdge N M) :=
  Fintype.ofEquiv _ (balanceEdgeEquiv N M).symm

/-- The exact circulation network of Figure 1 and Lemma 3 (`lem:d`, `main.tex:241-272`). -/
def balanceNetwork {N M R : Type*} [Fintype N] [DecidableEq M]
    (I : SchoolRedistrictingInstance N M (Fin 2) R) (B' : Allocation I) :
    DirectedNetwork (BalanceVertex N M) (BalanceEdge N M) where
  src
    | .fromSource _ => .source
    | .studentChoice j _ => .student j
    | .groupToSchool k h => .schoolGroup k h
    | .toSink k => .school k
    | .returnEdge => .sink
  dst
    | .fromSource j => .student j
    | .studentChoice j false => .schoolGroup (I.initial j) (I.group j)
    | .studentChoice j true => .schoolGroup (B' j) (I.group j)
    | .groupToSchool k _ => .school k
    | .toSink _ => .sink
    | .returnEdge => .source
  lo
    | .fromSource _ => 1
    | .studentChoice _ _ => 0
    | .groupToSchool k _ => I.capacity k / 2
    | .toSink k => I.capacity k
    | .returnEdge => Fintype.card N
  hi
    | .fromSource _ => 1
    | .studentChoice _ _ => 1
    | .groupToSchool k _ => (I.capacity k + 1) / 2
    | .toSink k => I.capacity k
    | .returnEdge => Fintype.card N
  lo_le_hi e := by
    cases e with
    | fromSource _ => exact le_rfl
    | studentChoice _ _ => exact Nat.zero_le 1
    | groupToSchool k _ => exact Nat.div_le_div_right (Nat.le_succ _)
    | toSink _ => exact le_rfl
    | returnEdge => exact le_rfl

/-- The explicit half-integral circulation `f` from `main.tex:352-360` (`1` on `E_s`, `1/2` on
`E_N`, `c_k / 2` on `E_G`, `c_k` on `E_M`, `n` on `E_r`). -/
def balanceRatFlow {N M R : Type*} [Fintype N] [DecidableEq M]
    (I : SchoolRedistrictingInstance N M (Fin 2) R) : BalanceEdge N M → ℚ
  | .fromSource _ => 1
  | .studentChoice _ _ => 1 / 2
  | .groupToSchool k _ => (I.capacity k : ℚ) / 2
  | .toSink k => (I.capacity k : ℚ)
  | .returnEdge => (Fintype.card N : ℚ)

section BalanceNetworkProof

variable {N M R : Type*} [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]

private theorem outEdges_source (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (B' : Allocation I) :
    (balanceNetwork I B').outEdges .source =
      Finset.univ.image (BalanceEdge.fromSource : N → BalanceEdge N M) := by
  ext e
  simp only [DirectedNetwork.outEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  cases e <;> simp [balanceNetwork]

private theorem inEdges_source (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (B' : Allocation I) :
    (balanceNetwork I B').inEdges .source = {BalanceEdge.returnEdge} := by
  ext e
  simp only [DirectedNetwork.inEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  cases e with
  | studentChoice j b => cases b <;> simp [balanceNetwork]
  | _ => simp [balanceNetwork]

private theorem outEdges_student (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (B' : Allocation I) (j : N) :
    (balanceNetwork I B').outEdges (.student j) =
      {BalanceEdge.studentChoice j false, BalanceEdge.studentChoice j true} := by
  ext e
  simp only [DirectedNetwork.outEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | studentChoice j' b =>
    cases b <;> simp [balanceNetwork, eq_comm]
  | _ => simp [balanceNetwork]

private theorem inEdges_student (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (B' : Allocation I) (j : N) :
    (balanceNetwork I B').inEdges (.student j) = {BalanceEdge.fromSource j} := by
  ext e
  simp only [DirectedNetwork.inEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  cases e with
  | studentChoice j' b => cases b <;> simp [balanceNetwork]
  | _ => simp [balanceNetwork, eq_comm]

private theorem outEdges_schoolGroup (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (B' : Allocation I) (k : M) (h : Fin 2) :
    (balanceNetwork I B').outEdges (.schoolGroup k h) = {BalanceEdge.groupToSchool k h} := by
  ext e
  simp only [DirectedNetwork.outEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  cases e <;> simp [balanceNetwork, eq_comm]

private theorem inEdges_schoolGroup (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (B' : Allocation I) (k : M) (h : Fin 2) :
    (balanceNetwork I B').inEdges (.schoolGroup k h) =
      ((I.initialAllocation.groupSchoolStudents h k).image fun j ↦
          (BalanceEdge.studentChoice j false : BalanceEdge N M)) ∪
      ((B'.groupSchoolStudents h k).image fun j ↦
          (BalanceEdge.studentChoice j true : BalanceEdge N M)) := by
  ext e
  simp only [DirectedNetwork.inEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  cases e with
  | studentChoice j b =>
    cases b <;> simp [balanceNetwork, Allocation.mem_groupSchoolStudents,
      SchoolRedistrictingInstance.initialAllocation_apply]
  | _ => simp [balanceNetwork]

private theorem outEdges_school (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (B' : Allocation I) (k : M) :
    (balanceNetwork I B').outEdges (.school k) = {BalanceEdge.toSink k} := by
  ext e
  simp only [DirectedNetwork.outEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  cases e <;> simp [balanceNetwork, eq_comm]

private theorem inEdges_school (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (B' : Allocation I) (k : M) :
    (balanceNetwork I B').inEdges (.school k) =
      {BalanceEdge.groupToSchool k 0, BalanceEdge.groupToSchool k 1} := by
  ext e
  simp only [DirectedNetwork.inEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  cases e with
  | studentChoice j b => cases b <;> simp [balanceNetwork]
  | groupToSchool k' h =>
    simp only [balanceNetwork, BalanceVertex.school.injEq, BalanceEdge.groupToSchool.injEq]
    constructor
    · rintro rfl
      rcases (by fin_cases h <;> simp : h = 0 ∨ h = 1) with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
  | _ => simp [balanceNetwork]

private theorem outEdges_sink (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (B' : Allocation I) :
    (balanceNetwork I B').outEdges .sink = {BalanceEdge.returnEdge} := by
  ext e
  simp only [DirectedNetwork.outEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  cases e <;> simp [balanceNetwork]

private theorem inEdges_sink (I : SchoolRedistrictingInstance N M (Fin 2) R)
    (B' : Allocation I) :
    (balanceNetwork I B').inEdges .sink =
      Finset.univ.image (BalanceEdge.toSink : M → BalanceEdge N M) := by
  ext e
  simp only [DirectedNetwork.inEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  cases e with
  | studentChoice j b => cases b <;> simp [balanceNetwork]
  | _ => simp [balanceNetwork]

private theorem balanceRatFlow_isCirculation
    {I : SchoolRedistrictingInstance N M (Fin 2) R} {B' : Allocation I}
    (hswap : I.initialAllocation.IsPerfectlySwapped B') :
    (balanceNetwork I B').IsCirculation (balanceRatFlow I) := by
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · cases e with
    | fromSource _ => simp [balanceNetwork, balanceRatFlow]
    | studentChoice _ _ => simp [balanceNetwork, balanceRatFlow]; norm_num
    | groupToSchool k _ =>
      simp only [balanceNetwork, balanceRatFlow]
      have h1 : 2 * (I.capacity k / 2) ≤ I.capacity k := Nat.mul_div_le _ 2
      have h2 : I.capacity k ≤ 2 * ((I.capacity k + 1) / 2) := by omega
      have h1q : (2 : ℚ) * ((I.capacity k / 2 : ℕ) : ℚ) ≤ (I.capacity k : ℚ) := by
        exact_mod_cast h1
      have h2q : (I.capacity k : ℚ) ≤ (2 : ℚ) * (((I.capacity k + 1) / 2 : ℕ) : ℚ) := by
        exact_mod_cast h2
      constructor <;> linarith
    | toSink _ => simp [balanceNetwork, balanceRatFlow]
    | returnEdge => simp [balanceNetwork, balanceRatFlow]
  · cases v with
    | source =>
      rw [outEdges_source, inEdges_source, Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
      simp [balanceRatFlow]
    | student j =>
      rw [outEdges_student, inEdges_student, Finset.sum_pair (fun h ↦ by cases h),
        Finset.sum_singleton]
      simp only [balanceRatFlow]
      norm_num
    | schoolGroup k h =>
      rw [outEdges_schoolGroup, inEdges_schoolGroup, Finset.sum_singleton]
      have hdisj : Disjoint
          ((I.initialAllocation.groupSchoolStudents h k).image fun j ↦
            (BalanceEdge.studentChoice j false : BalanceEdge N M))
          ((B'.groupSchoolStudents h k).image fun j ↦
            (BalanceEdge.studentChoice j true : BalanceEdge N M)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨_, _, hfalse⟩
        cases hfalse
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl),
        Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
      simp only [balanceRatFlow, Finset.sum_const, nsmul_eq_mul]
      have hcard_sum :
          (I.initialAllocation.groupSchoolStudents h k).card +
            (B'.groupSchoolStudents h k).card = I.capacity k := by
        have hsw := (Allocation.isPerfectlySwapped_iff).mp hswap k
        have htot := I.initialAllocation.card_schoolStudents_two k
        rw [Allocation.card_initial_schoolStudents] at htot
        have hcases : h = 0 ∨ h = 1 := by fin_cases h <;> simp
        rcases hcases with rfl | rfl
        · omega
        · omega
      have hq : ((I.initialAllocation.groupSchoolStudents h k).card : ℚ) +
          ((B'.groupSchoolStudents h k).card : ℚ) = (I.capacity k : ℚ) := by
        exact_mod_cast hcard_sum
      linarith
    | school k =>
      rw [outEdges_school, inEdges_school, Finset.sum_singleton,
        Finset.sum_pair (fun h ↦ by cases h)]
      simp only [balanceRatFlow]
      ring
    | sink =>
      rw [outEdges_sink, inEdges_sink, Finset.sum_singleton,
        Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
      simp only [balanceRatFlow]
      have hcap := I.sum_capacity
      exact_mod_cast hcap.symm

end BalanceNetworkProof

/-- **Lemma 3 (`lem:d`, `main.tex:233-368`)**: given a perfectly-swapped allocation `B'` with
respect to the initial allocation `B`, there exists an amount-preserving allocation `A` such
that `||A⁻¹_1(k)| - |A⁻¹_2(k)|| ≤ 1` for all `k ∈ M`, with every student `j ∈ N` assigned to
either `B(j)` or `B'(j)`. -/
theorem exists_balanced_amountPreserving_of_perfectlySwapped {N M R : Type*} [Fintype N]
    [Finite M] [DecidableEq M] {I : SchoolRedistrictingInstance N M (Fin 2) R}
    {B' : Allocation I} (hswap : I.initialAllocation.IsPerfectlySwapped B') :
    ∃ A : Allocation I,
      A.IsAmountPreserving ∧ A.IsBalanced ∧ ∀ j : N, A j = I.initial j ∨ A j = B' j := by
  classical
  have := Fintype.ofFinite M
  obtain ⟨f, hcap, hcons⟩ := exists_int_circulation_of_rat_circulation (balanceNetwork I B')
    ⟨balanceRatFlow I, balanceRatFlow_isCirculation hswap⟩
  -- For every student `j`, flow conservation forces `f (j, false) + f (j, true) = 1`.
  have hstu : ∀ j : N,
      (f (.studentChoice j false) = 1 ∧ f (.studentChoice j true) = 0) ∨
      (f (.studentChoice j false) = 0 ∧ f (.studentChoice j true) = 1) := by
    intro j
    have hcj := hcons (.student j)
    rw [outEdges_student, inEdges_student, Finset.sum_pair (fun h ↦ by cases h),
      Finset.sum_singleton] at hcj
    have hsrc_f : f (.fromSource j) = 1 := by
      have h := hcap (.fromSource j)
      simp only [balanceNetwork, Nat.cast_one] at h
      omega
    have h0 := hcap (.studentChoice j false)
    have h1 := hcap (.studentChoice j true)
    simp only [balanceNetwork, Nat.cast_zero, Nat.cast_one] at h0 h1
    omega
  -- Extract allocation `A` from the unique unit-flow choice arc leaving each student `j`.
  let A : Allocation I := {
    toFun := fun j ↦ if f (.studentChoice j false) = 1 then I.initial j else B' j
    accessible := fun j ↦ by
      split_ifs
      · exact I.initial_accessible j
      · exact B'.accessible j
  }
  have hA_choice : ∀ j : N, A j = I.initial j ∨ A j = B' j := fun j ↦ by
    change (if f (.studentChoice j false) = 1 then I.initial j else B' j) = I.initial j ∨
      (if f (.studentChoice j false) = 1 then I.initial j else B' j) = B' j
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- At each `(k, h)`, the incoming integral flow equals `|A⁻¹_h(k)|`.
  have hgroup_flow : ∀ (k : M) (h : Fin 2),
      ((A.groupSchoolStudents h k).card : ℤ) = f (.groupToSchool k h) := by
    intro k h
    have hck := hcons (.schoolGroup k h)
    rw [outEdges_schoolGroup, inEdges_schoolGroup, Finset.sum_singleton] at hck
    have hdisj : Disjoint
        ((I.initialAllocation.groupSchoolStudents h k).image fun j ↦
          (BalanceEdge.studentChoice j false : BalanceEdge N M))
        ((B'.groupSchoolStudents h k).image fun j ↦
          (BalanceEdge.studentChoice j true : BalanceEdge N M)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨_, _, hfalse⟩
      cases hfalse
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl),
      Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)] at hck
    rw [hck]
    let S0 : Finset N := (I.initialAllocation.groupSchoolStudents h k).filter
      fun j ↦ f (.studentChoice j false) = 1
    let S1 : Finset N := (B'.groupSchoolStudents h k).filter
      fun j ↦ f (.studentChoice j false) ≠ 1
    have hsum0 : ∑ j ∈ I.initialAllocation.groupSchoolStudents h k,
        f (.studentChoice j false) = (S0.card : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun j ↦ f (.studentChoice j false) = 1)]
      have ha : ∑ j ∈ S0, f (.studentChoice j false) = (S0.card : ℤ) := by
        calc
          ∑ j ∈ S0, f (.studentChoice j false) = ∑ _j ∈ S0, (1 : ℤ) :=
            Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = (S0.card : ℤ) := by simp
      have hb : ∑ j ∈ (I.initialAllocation.groupSchoolStudents h k).filter
          (fun j ↦ ¬ f (.studentChoice j false) = 1), f (.studentChoice j false) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne := (Finset.mem_filter.mp hj).2
        rcases hstu j with ⟨h1, _⟩ | ⟨h0, _⟩
        · exact absurd h1 hne
        · exact h0
      rw [show (I.initialAllocation.groupSchoolStudents h k).filter
          (fun j ↦ f (.studentChoice j false) = 1) = S0 from rfl, ha, hb, add_zero]
    have hsum1 : ∑ j ∈ B'.groupSchoolStudents h k, f (.studentChoice j true) = (S1.card : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun j ↦ f (.studentChoice j false) ≠ 1)]
      have ha : ∑ j ∈ S1, f (.studentChoice j true) = (S1.card : ℤ) := by
        calc
          ∑ j ∈ S1, f (.studentChoice j true) = ∑ _j ∈ S1, (1 : ℤ) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hne := (Finset.mem_filter.mp hj).2
              rcases hstu j with ⟨h1, _⟩ | ⟨_, h1⟩
              · exact absurd h1 hne
              · exact h1
          _ = (S1.card : ℤ) := by simp
      have hb : ∑ j ∈ (B'.groupSchoolStudents h k).filter
          (fun j ↦ ¬ f (.studentChoice j false) ≠ 1), f (.studentChoice j true) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have h1 : f (.studentChoice j false) = 1 := not_not.mp (Finset.mem_filter.mp hj).2
        rcases hstu j with ⟨_, h0⟩ | ⟨h0, _⟩
        · exact h0
        · omega
      rw [show (B'.groupSchoolStudents h k).filter
          (fun j ↦ f (.studentChoice j false) ≠ 1) = S1 from rfl, ha, hb, add_zero]
    have hS_disj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro j hj0 hj1
      exact (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj0).2
    have hS_union : A.groupSchoolStudents h k = S0 ∪ S1 := by
      ext j
      simp only [Allocation.mem_groupSchoolStudents, Finset.mem_union, Finset.mem_filter, S0, S1,
        SchoolRedistrictingInstance.initialAllocation_apply]
      change (if f (.studentChoice j false) = 1 then I.initial j else B' j) = k ∧ I.group j = h ↔ _
      by_cases hf1 : f (.studentChoice j false) = 1 <;> simp [hf1]
    rw [hS_union, Finset.card_union_of_disjoint hS_disj, Nat.cast_add, hsum0, hsum1]
  -- Deduce amount-preservation and `|Δ_{A, k}| ≤ 1` from flow conservation at `k` and `E_G` bounds.
  refine ⟨A, (Allocation.isAmountPreserving_iff).mpr fun k ↦ ?_,
    (Allocation.isBalanced_iff).mpr fun k ↦ ?_, hA_choice⟩
  · have hck := hcons (.school k)
    rw [outEdges_school, inEdges_school, Finset.sum_singleton,
      Finset.sum_pair (fun h ↦ by cases h)] at hck
    have hsink : f (.toSink k) = (I.capacity k : ℤ) := by
      have h := hcap (.toSink k)
      simp only [balanceNetwork] at h
      omega
    have htot := A.card_schoolStudents_two k
    have h0 := hgroup_flow k 0
    have h1 := hgroup_flow k 1
    omega
  · rw [Allocation.discrepancy_eq_sub, hgroup_flow k 0, hgroup_flow k 1]
    have hb0 := hcap (.groupToSchool k 0)
    have hb1 := hcap (.groupToSchool k 1)
    simp only [balanceNetwork] at hb0 hb1
    omega

end Papers.arxiv_2603_19701
