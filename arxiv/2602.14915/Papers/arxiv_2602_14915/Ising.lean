module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Jerrum, "The antiferromagnetic Ising
   model beyond line graphs", arXiv:2602.14915, https://arxiv.org/abs/2602.14915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Mixing
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Antiferromagnetic Ising model, Glauber dynamics, and Lemma 2

This module defines the antiferromagnetic Ising partition function `Z(G, μ)`, its vertex-weighted
generalization `Z(G, μ, z)`, the Gibbs distribution, the hard-core (independent-set) partition
function `Z_IS(G, λ)`, and single-site Glauber dynamics (Algorithm 1) from Section 2 of
arXiv:2602.14915, together with reversibility and stationarity of Glauber dynamics, the equivalence
between `Cslib.Probability.MarkovChain.mixingTime` and the per-start mixing time definition, and
Lemma 2 (`cubic_exists_cut_ge_card`).

## Main definitions

* `Papers.arxiv_2602_14915.cutEdges`, `Papers.arxiv_2602_14915.cutSize`,
  `Papers.arxiv_2602_14915.maxCutSize`: cut edges, cut cardinality, and maximum cut cardinality.
* `Papers.arxiv_2602_14915.isingWeight`, `Papers.arxiv_2602_14915.isingPartition`,
  `Papers.arxiv_2602_14915.isingPartitionField`, `Papers.arxiv_2602_14915.gibbsPMF`:
  antiferromagnetic Ising weight, partition functions, and Gibbs distribution.
* `Papers.arxiv_2602_14915.hardCorePartition`: hard-core / independence polynomial `Z_IS(G, λ)`.
* `Papers.arxiv_2602_14915.glauberChain`: single-site Glauber dynamics (Algorithm 1).

## Main results

* `Papers.arxiv_2602_14915.isReversible_glauberChain`,
  `Papers.arxiv_2602_14915.isStationary_glauberChain`: detailed balance and stationarity.
* `Papers.arxiv_2602_14915.mixingTime_eq_iSup_start`: equivalence with the paper's mixing time.
* `Papers.arxiv_2602_14915.cubic_exists_cut_ge_card`: Lemma 2, every cubic graph on `n` vertices
  has a cut of size at least `n`.
-/

public section

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Finset Cslib.Probability

namespace Papers.arxiv_2602_14915

/-- Predicate on unordered pairs testing whether a spin configuration `σ : V → Bool` assigns
opposite spins to the two endpoints. -/
@[expose] def isCutPair {V : Type*} (σ : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => σ u != σ v, fun u v => by simp [bne_comm]⟩

theorem isCutPair_eq {V : Type*} (σ : V → Bool) :
    isCutPair σ = Sym2.lift ⟨fun u v => σ u != σ v, fun u v => by simp [bne_comm]⟩ :=
  rfl

@[simp] theorem isCutPair_mk {V : Type*} (σ : V → Bool) (u v : V) :
    isCutPair σ s(u, v) = (σ u != σ v) :=
  rfl

section SpinSystems

variable {V : Type*} [Fintype V]

/-- The set of cut edges `cut σ = {e ∈ E(G) : σ(e) = {+, -}}` defined by `σ : V → Bool`. -/
@[expose] def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => isCutPair σ e = true)

theorem cutEdges_eq (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) :
    cutEdges G σ = G.edgeFinset.filter (fun e => isCutPair σ e = true) :=
  rfl

/-- The cardinality `|cut σ|` of the cut defined by `σ`. -/
@[expose] def cutSize (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) : ℕ :=
  (cutEdges G σ).card

theorem cutSize_eq (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) :
    cutSize G σ = (cutEdges G σ).card :=
  rfl

/-- The maximum cut cardinality `max_σ |cut σ|` of a finite simple graph `G`. -/
@[expose] def maxCutSize [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup (fun σ : V → Bool => cutSize G σ)

theorem mem_cutEdges_mk {G : SimpleGraph V} [DecidableRel G.Adj] {σ : V → Bool} {u v : V} :
    s(u, v) ∈ cutEdges G σ ↔ G.Adj u v ∧ σ u ≠ σ v := by
  simp [cutEdges, SimpleGraph.mem_edgeFinset]

theorem cutSize_le_maxCutSize [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → Bool) : cutSize G σ ≤ maxCutSize G :=
  Finset.le_sup (f := fun τ : V → Bool => cutSize G τ) (Finset.mem_univ σ)

theorem exists_cutSize_eq_maxCutSize [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ σ : V → Bool, cutSize G σ = maxCutSize G := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun τ : V → Bool => cutSize G τ)
  exact ⟨σ, hσ.symm⟩

theorem cutEdges_comp_not (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) :
    cutEdges G (fun v => !σ v) = cutEdges G σ := by
  ext e
  refine Sym2.ind (fun u v => ?_) e
  simp [mem_cutEdges_mk]

theorem cutSize_comp_not (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) :
    cutSize G (fun v => !σ v) = cutSize G σ := by
  simp [cutSize, cutEdges_comp_not]

/-- Double counting of cut edges by incident vertices:
`2 * |cut σ| = ∑ v, #{w ∈ N(v) | σ w ≠ σ v}`. -/
theorem two_mul_cutSize (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → Bool) :
    2 * cutSize G σ = ∑ v : V, ((G.neighborFinset v).filter fun w => σ w ≠ σ v).card := by
  classical
  have h1 : 2 * cutSize G σ =
      ((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2).card := by
    rw [cutSize]
    have hsum :
        ((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2).card =
          ∑ e ∈ cutEdges G σ,
            (((Finset.univ : Finset (V × V)).filter fun p =>
              G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2).filter fun p => s(p.1, p.2) = e).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨u, v⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨s(u, v), mem_cutEdges_mk.2 h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro e₁ _ e₂ _ hne
        exact Finset.disjoint_left.2 fun p hp₁ hp₂ =>
          hne ((Finset.mem_filter.1 hp₁).2.symm.trans (Finset.mem_filter.1 hp₂).2)
    rw [hsum]
    have hfib : ∀ e ∈ cutEdges G σ,
        (((Finset.univ : Finset (V × V)).filter fun p =>
          G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2).filter fun p => s(p.1, p.2) = e).card = 2 := by
      intro e he
      refine Sym2.ind (fun u v => ?_) e he
      intro huv
      rw [mem_cutEdges_mk] at huv
      have hne : u ≠ v := G.ne_of_adj huv.1
      have heq :
          (((Finset.univ : Finset (V × V)).filter fun p =>
            G.Adj p.1 p.2 ∧ σ p.1 ≠ σ p.2).filter fun p => s(p.1, p.2) = s(u, v)) =
          {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨huv.1.symm, huv.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq, Finset.card_pair]
      intro hpair
      exact hne (congrArg Prod.fst hpair)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset]
    exact ⟨h.1, h.2.symm⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · rintro ⟨u, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset] at h
    exact ⟨(u, v), by simp [h.1, h.2.symm], rfl⟩

/-- Effect of flipping a single vertex `v` on the cut size: the edges incident to `v` switch
between cut and uncut. -/
theorem cutSize_update_not [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : V → Bool) (v : V) :
    cutSize G (Function.update σ v (!σ v)) +
        ((G.neighborFinset v).filter fun w => σ w ≠ σ v).card =
      cutSize G σ + ((G.neighborFinset v).filter fun w => σ w = σ v).card := by
  classical
  let σ' := Function.update σ v (!σ v)
  let E_v : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∈ e)
  let E_not : Finset (Sym2 V) := G.edgeFinset.filter (fun e => v ∉ e)
  have hsplit (τ : V → Bool) :
      cutSize G τ = (E_v.filter fun e => isCutPair τ e = true).card +
        (E_not.filter fun e => isCutPair τ e = true).card := by
    rw [cutSize, cutEdges, ← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      simp only [E_v, E_not, Finset.mem_union, Finset.mem_filter]
      by_cases hv : v ∈ e <;> simp [hv]
    · rw [Finset.disjoint_left]
      intro e he₁ he₂
      simp only [E_v, E_not, Finset.mem_filter] at he₁ he₂
      exact he₂.1.2 he₁.1.2
  have hnot : (E_not.filter fun e => isCutPair σ' e = true) =
      (E_not.filter fun e => isCutPair σ e = true) := by
    refine Finset.filter_congr fun e he => ?_
    refine Sym2.ind (fun a b => ?_) e he
    intro hab
    simp only [E_not, Finset.mem_filter, Sym2.mem_iff, not_or] at hab
    have ha : a ≠ v := fun h => hab.2.1 h.symm
    have hb : b ≠ v := fun h => hab.2.2 h.symm
    simp [σ', ha, hb]
  have hEv_σ : (E_v.filter fun e => isCutPair σ e = true).card =
      ((G.neighborFinset v).filter fun w => σ w ≠ σ v).card := by
    symm
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      simp only [E_v, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff, true_or,
        and_true, isCutPair_mk, bne_iff_ne]
      exact ⟨hw.1, hw.2.symm⟩
    · intro w₁ hw₁ w₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw₁
        exact absurd hw₁.1 (G.loopless.irrefl _)
    · intro e he
      refine Sym2.ind (fun a b => ?_) e he
      intro hab
      simp only [E_v, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff,
        isCutPair_mk, bne_iff_ne] at hab
      rcases hab.1.2 with rfl | rfl
      · exact ⟨b, by
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨hab.1.1, hab.2.symm⟩, rfl⟩
      · exact ⟨a, by
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨SimpleGraph.Adj.symm hab.1.1, hab.2⟩, Sym2.eq_swap⟩
  have hEv_σ' : (E_v.filter fun e => isCutPair σ' e = true).card =
      ((G.neighborFinset v).filter fun w => σ w = σ v).card := by
    symm
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
      have hne : v ≠ w := G.ne_of_adj hw.1
      simp only [E_v, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff, true_or,
        and_true, isCutPair_mk, bne_iff_ne, σ', Function.update_self,
        Function.update_of_ne hne.symm]
      refine ⟨hw.1, ?_⟩
      cases hσv : σ v <;> simp [hw.2, hσv]
    · intro w₁ hw₁ w₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw₁
        exact absurd hw₁.1 (G.loopless.irrefl _)
    · intro e he
      refine Sym2.ind (fun a b => ?_) e he
      intro hab
      simp only [E_v, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff,
        isCutPair_mk, bne_iff_ne] at hab
      have hadj : G.Adj a b := hab.1.1
      have hne : a ≠ b := G.ne_of_adj hadj
      rcases hab.1.2 with rfl | rfl
      · have hσ' := hab.2
        simp only [σ', Function.update_self, Function.update_of_ne hne.symm] at hσ'
        refine ⟨b, ?_, rfl⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hadj, by cases h1 : σ v <;> cases h2 : σ b <;> simp_all⟩
      · have hσ' := hab.2
        simp only [σ', Function.update_self, Function.update_of_ne hne] at hσ'
        refine ⟨a, ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hadj.symm, by cases h1 : σ a <;> cases h2 : σ v <;> simp_all⟩
  rw [hsplit σ', hsplit σ, hnot, hEv_σ, hEv_σ']
  omega

/-- **Lemma 2** (`lem:Cgen`, arXiv:2602.14915): every cubic graph `G` has a cut of size at least
`n = |V(G)|`. -/
theorem cubic_exists_cut_ge_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) :
    ∃ σ : V → Bool, Fintype.card V ≤ cutSize G σ := by
  classical
  obtain ⟨σ, hσ⟩ := exists_cutSize_eq_maxCutSize G
  refine ⟨σ, ?_⟩
  have hdeg : ∀ v : V, 2 ≤ ((G.neighborFinset v).filter fun w => σ w ≠ σ v).card := by
    intro v
    have hle : cutSize G (Function.update σ v (!σ v)) ≤ cutSize G σ := by
      rw [hσ]
      exact cutSize_le_maxCutSize G _
    have hflip := cutSize_update_not G σ v
    have hpart :
        ((G.neighborFinset v).filter fun w => σ w ≠ σ v).card +
          ((G.neighborFinset v).filter fun w => σ w = σ v).card = 3 := by
      have htot := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v)
        (p := fun w => σ w = σ v)
      have hcard : (G.neighborFinset v).card = 3 := hcubic v
      rw [hcard] at htot
      linarith
    omega
  have hsum : 2 * Fintype.card V ≤
      ∑ v : V, ((G.neighborFinset v).filter fun w => σ w ≠ σ v).card := by
    calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
      _ ≤ ∑ v : V, ((G.neighborFinset v).filter fun w => σ w ≠ σ v).card :=
          Finset.sum_le_sum fun v _ => hdeg v
  rw [← two_mul_cutSize] at hsum
  omega

/-- Corollary of Lemma 2: the maximum cut cardinality of a cubic graph is at least `|V(G)|`. -/
theorem card_le_maxCutSize_of_cubic [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : G.IsRegularOfDegree 3) :
    Fintype.card V ≤ maxCutSize G := by
  obtain ⟨σ, hσ⟩ := cubic_exists_cut_ge_card G hcubic
  exact hσ.trans (cutSize_le_maxCutSize G σ)

/-! ### Antiferromagnetic Ising partition function, Gibbs distribution, and hard-core model -/

/-- Weight `wt σ = μ ^ |cut σ|` of an Ising configuration `σ` at interaction parameter `μ`. -/
@[expose] def isingWeight (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (σ : V → Bool) : ℝ :=
  μ ^ cutSize G σ

theorem isingWeight_eq (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) (σ : V → Bool) :
    isingWeight G μ σ = μ ^ cutSize G σ :=
  rfl

/-- Antiferromagnetic Ising partition function `Z(G, μ) = ∑_σ μ ^ |cut σ|`. -/
@[expose] def isingPartition [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) : ℝ :=
  ∑ σ : V → Bool, isingWeight G μ σ

theorem isingPartition_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    isingPartition G μ = ∑ σ : V → Bool, isingWeight G μ σ :=
  rfl

/-- Antiferromagnetic Ising partition function with external vertex fields `z : V → ℝ`:
`Z(G, μ, z) = ∑_σ wt(σ) * ∏_{v : σ(v) = +} z_v`. -/
@[expose] def isingPartitionField [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) (z : V → ℝ) : ℝ :=
  ∑ σ : V → Bool, isingWeight G μ σ * ∏ v ∈ Finset.univ.filter (fun v => σ v = true), z v

/-- Hard-core (independent-set) partition function `Z_IS(G, λ) = ∑_{U ∈ I(G)} λ ^ |U|`. -/
@[expose] noncomputable def hardCorePartition (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ U ∈ @Finset.filter _ (fun U : Finset V => G.IsIndepSet (U : Set V))
      (Classical.decPred _) (Finset.univ : Finset (Finset V)),
    lam ^ U.card

theorem isingPartitionField_one [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ : ℝ) : isingPartitionField G μ (fun _ => 1) = isingPartition G μ := by
  simp [isingPartitionField, isingPartition]

theorem isingWeight_pos (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (hμ : 0 < μ)
    (σ : V → Bool) : 0 < isingWeight G μ σ :=
  pow_pos hμ _

theorem isingPartition_pos [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) : 0 < isingPartition G μ := by
  unfold isingPartition
  exact Finset.sum_pos (fun σ _ => isingWeight_pos G hμ σ)
    (Finset.univ_nonempty : (Finset.univ : Finset (V → Bool)).Nonempty)

/-- The Gibbs distribution `σ ↦ wt(σ) / Z(G, μ)` for the antiferromagnetic Ising model `(G, μ)`. -/
noncomputable def gibbsPMF [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) : PMF (V → Bool) :=
  PMF.ofFintype (fun σ => ENNReal.ofReal (isingWeight G μ σ / isingPartition G μ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [← Finset.sum_div, ← isingPartition, div_self (isingPartition_pos G hμ).ne',
        ENNReal.ofReal_one]
    · intro σ _
      exact div_nonneg (isingWeight_pos G hμ σ).le (isingPartition_pos G hμ).le)

@[simp] theorem gibbsPMF_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) (σ : V → Bool) :
    gibbsPMF G hμ σ = ENNReal.ofReal (isingWeight G μ σ / isingPartition G μ) :=
  PMF.ofFintype_apply _ _

theorem gibbsPMF_toReal [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) (σ : V → Bool) :
    (gibbsPMF G hμ σ).toReal = isingWeight G μ σ / isingPartition G μ := by
  rw [gibbsPMF_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (isingWeight_pos G hμ σ).le (isingPartition_pos G hμ).le

theorem gibbsPMF_pos [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) (σ : V → Bool) : 0 < gibbsPMF G hμ σ := by
  rw [gibbsPMF_apply, ENNReal.ofReal_pos]
  exact div_pos (isingWeight_pos G hμ σ) (isingPartition_pos G hμ)

/-! ### Glauber dynamics (Algorithm 1) -/

/-- Single-site Glauber update at vertex `v` from configuration `σ`: move to `σ'` (flipping `v`)
with probability `wt(σ') / (wt(σ) + wt(σ'))` and stay at `σ` with probability
`wt(σ) / (wt(σ) + wt(σ'))`. -/
noncomputable def glauberSiteStep [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) (σ : V → Bool) (v : V) : PMF (V → Bool) :=
  let σ' := Function.update σ v (!σ v)
  let p := isingWeight G μ σ' / (isingWeight G μ σ + isingWeight G μ σ')
  let q := isingWeight G μ σ / (isingWeight G μ σ + isingWeight G μ σ')
  (PMF.ofFintype (fun b : Bool => ENNReal.ofReal (if b then p else q)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add]
    · simp only [ite_true, Bool.false_eq_true, ite_false, p, q]
      have hpos : 0 < isingWeight G μ σ + isingWeight G μ σ' :=
        add_pos (isingWeight_pos G hμ σ) (isingWeight_pos G hμ σ')
      rw [← add_div, add_comm, div_self hpos.ne', ENNReal.ofReal_one]
    · exact div_nonneg (isingWeight_pos G hμ σ').le
        (add_pos (isingWeight_pos G hμ σ) (isingWeight_pos G hμ σ')).le
    · exact div_nonneg (isingWeight_pos G hμ σ).le
        (add_pos (isingWeight_pos G hμ σ) (isingWeight_pos G hμ σ')).le)).map
    (fun b => if b then σ' else σ)

/-- **Glauber dynamics** (Algorithm 1, `alg:Glauber`) for the antiferromagnetic Ising model on a
nonempty finite graph `G`: sample `v ∈ V(G)` uniformly at random and perform a heat-bath update at
`v`. -/
noncomputable def glauberChain [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) [Nonempty V] : MarkovChain (V → Bool) where
  step σ := (PMF.uniformOfFintype V).bind (glauberSiteStep G hμ σ)

theorem glauberSiteStep_apply_update [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) (σ : V → Bool) (v : V) :
    glauberSiteStep G hμ σ v (Function.update σ v (!σ v)) =
      ENNReal.ofReal (isingWeight G μ (Function.update σ v (!σ v)) /
        (isingWeight G μ σ + isingWeight G μ (Function.update σ v (!σ v)))) := by
  have hne : Function.update σ v (!σ v) ≠ σ := by
    intro h
    have hv := congrFun h v
    simp only [Function.update_self] at hv
    cases hσv : σ v <;> simp [hσv] at hv
  unfold glauberSiteStep
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hne]

theorem glauberSiteStep_apply_of_ne [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) (σ τ : V → Bool) (v : V)
    (h1 : τ ≠ σ) (h2 : τ ≠ Function.update σ v (!σ v)) :
    glauberSiteStep G hμ σ v τ = 0 := by
  unfold glauberSiteStep
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [h1, h2]

theorem glauberChain_apply_of_ne_of_exists [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {μ : ℝ} (hμ : 0 < μ) [Nonempty V] {σ τ : V → Bool} {v : V}
    (hv : τ = Function.update σ v (!σ v)) :
    glauberChain G hμ σ τ =
      (Fintype.card V : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (isingWeight G μ τ / (isingWeight G μ σ + isingWeight G μ τ)) := by
  have hne : τ ≠ σ := by
    intro h
    have h' := congrFun (hv.symm.trans h) v
    simp only [Function.update_self] at h'
    cases hσv : σ v <;> simp [hσv] at h'
  change ((PMF.uniformOfFintype V).bind (glauberSiteStep G hμ σ)) τ = _
  rw [PMF.bind_apply, tsum_eq_single v]
  · rw [PMF.uniformOfFintype_apply, hv, glauberSiteStep_apply_update]
  · intro w hw
    have hneq : τ ≠ Function.update σ w (!σ w) := by
      intro heq
      have h' := congrFun (hv.symm.trans heq) w
      simp only [Function.update_self, Function.update_of_ne hw] at h'
      cases hσw : σ w <;> simp [hσw] at h'
    rw [glauberSiteStep_apply_of_ne G hμ σ τ w hne hneq, mul_zero]

/-- If `σ` and `τ` differ on two distinct vertices, a single step of Glauber dynamics cannot jump
from `σ` to `τ`. -/
theorem glauberChain_apply_eq_zero_of_two_diff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {μ : ℝ} (hμ : 0 < μ) [Nonempty V] {σ τ : V → Bool} {u v : V}
    (huv : u ≠ v) (hu : σ u ≠ τ u) (hv : σ v ≠ τ v) :
    glauberChain G hμ σ τ = 0 := by
  have hne : τ ≠ σ := fun h => hu (congrFun h.symm u)
  change ((PMF.uniformOfFintype V).bind (glauberSiteStep G hμ σ)) τ = 0
  rw [PMF.bind_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun w _ => ?_
  have hneq : τ ≠ Function.update σ w (!σ w) := by
    intro h
    by_cases hwu : u = w
    · subst hwu
      have := congrFun h v
      rw [Function.update_of_ne huv.symm] at this
      exact hv this.symm
    · have := congrFun h u
      rw [Function.update_of_ne hwu] at this
      exact hu this.symm
  rw [glauberSiteStep_apply_of_ne G hμ σ τ w hne hneq, mul_zero]

/-- Glauber dynamics satisfies detailed balance with respect to the Gibbs distribution. -/
theorem isReversible_glauberChain [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) [Nonempty V] :
    (glauberChain G hμ).IsReversible (gibbsPMF G hμ) := by
  intro σ τ
  by_cases hστ : σ = τ
  · subst hστ; rfl
  by_cases hex : ∃ v : V, τ = Function.update σ v (!σ v)
  · obtain ⟨v, hv⟩ := hex
    have hσv : σ = Function.update τ v (!τ v) := by
      ext w
      by_cases hvw : w = v
      · subst hvw
        simp [hv]
      · simp [hv, hvw]
    rw [glauberChain_apply_of_ne_of_exists G hμ hv,
      glauberChain_apply_of_ne_of_exists G hμ hσv,
      gibbsPMF_apply, gibbsPMF_apply]
    rw [mul_left_comm _ ((Fintype.card V : ℝ≥0∞)⁻¹),
      mul_left_comm _ ((Fintype.card V : ℝ≥0∞)⁻¹)]
    congr 1
    rw [← ENNReal.ofReal_mul (div_nonneg (isingWeight_pos G hμ σ).le (isingPartition_pos G hμ).le),
      ← ENNReal.ofReal_mul (div_nonneg (isingWeight_pos G hμ τ).le (isingPartition_pos G hμ).le)]
    congr 1
    ring
  · have hno : ∀ v : V, τ ≠ Function.update σ v (!σ v) := fun v h => hex ⟨v, h⟩
    have hno' : ∀ v : V, σ ≠ Function.update τ v (!τ v) := by
      intro v h
      apply hno v
      ext w
      by_cases hvw : w = v
      · subst hvw; simp [h]
      · simp [h, hvw]
    have h1 : glauberChain G hμ σ τ = 0 := by
      change ((PMF.uniformOfFintype V).bind (glauberSiteStep G hμ σ)) τ = 0
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [glauberSiteStep_apply_of_ne G hμ σ τ v (Ne.symm hστ) (hno v), mul_zero]
    have h2 : glauberChain G hμ τ σ = 0 := by
      change ((PMF.uniformOfFintype V).bind (glauberSiteStep G hμ τ)) σ = 0
      rw [PMF.bind_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [glauberSiteStep_apply_of_ne G hμ τ σ v hστ (hno' v), mul_zero]
    rw [h1, h2, mul_zero, mul_zero]

/-- The Gibbs distribution is stationary for Glauber dynamics. -/
theorem isStationary_glauberChain [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ : ℝ} (hμ : 0 < μ) [Nonempty V] :
    (glauberChain G hμ).IsStationary (gibbsPMF G hμ) :=
  (isReversible_glauberChain G hμ).isStationary

end SpinSystems

/-! ### Equivalence of mixing time definitions -/

section MixingTimeEquiv

variable {S : Type*} [Fintype S]

/-- For a stationary distribution `π`, total variation distance from a fixed start `x` is
non-increasing in `t`. -/
theorem dist_pow_antitone {P : MarkovChain S} {π : PMF S} (hπ : P.IsStationary π) (x : S) :
    Antitone (fun t => dist ((P ^ t) x) π) := by
  intro s t hst
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hst
  dsimp only
  conv_lhs => rw [MarkovChain.pow_add_apply, ← hπ.bind_pow k]
  exact Cslib.Probability.PMF.dist_bind_le ((P ^ s) x) π (fun y => (P ^ k) y)

/-- Per-starting-state mixing time `min {t | d_TV(P^t(x, ·), π) ≤ ε}` (or `⊤` if never reached). -/
noncomputable def startMixingTime (P : MarkovChain S) (π : PMF S) (ε : ℝ) (x : S) : ℕ∞ :=
  @dite ℕ∞ (∃ t, dist ((P ^ t) x) π ≤ ε) (Classical.propDecidable _)
    (fun h => (@Nat.find _ (fun _ => Classical.propDecidable _) h : ℕ∞)) (fun _ => ⊤)

/-- For a stationary distribution `π` on a finite state space, the maximum over starting states `x`
of the minimum time `t` with `d_TV(P^t(x, ·), π) ≤ ε` equals
`Cslib.Probability.MarkovChain.mixingTime P π ε`. -/
theorem mixingTime_eq_iSup_start {P : MarkovChain S} {π : PMF S}
    (hπ : P.IsStationary π) {ε : ℝ} (hε : 0 ≤ ε) :
    P.mixingTime π ε = ⨆ x : S, startMixingTime P π ε x := by
  classical
  refine le_antisymm ?_ ?_
  · by_cases htop : (⨆ x : S, startMixingTime P π ε x) = ⊤
    · simp [htop]
    · lift (⨆ x : S, startMixingTime P π ε x) to ℕ using htop with T hT
      rw [hπ.mixingTime_le_iff]
      refine P.distToStationary_le π (fun x => ?_) hε
      have hx : startMixingTime P π ε x ≤ T := hT ▸ le_iSup (fun y => startMixingTime P π ε y) x
      unfold startMixingTime at hx
      split_ifs at hx with h
      · have hle : Nat.find h ≤ T := by exact_mod_cast hx
        exact (dist_pow_antitone hπ x hle).trans (Nat.find_spec h)
      · exact absurd hx (by simp)
  · refine iSup_le fun x => ?_
    by_cases htop : P.mixingTime π ε = ⊤
    · simp [htop]
    · lift P.mixingTime π ε to ℕ using htop with T hT
      have hdist : dist ((P ^ T) x) π ≤ ε :=
        (P.dist_le_distToStationary π T x).trans (P.distToStationary_le_of_mixingTime_eq hT.symm)
      have hex : ∃ t, dist ((P ^ t) x) π ≤ ε := ⟨T, hdist⟩
      unfold startMixingTime
      rw [dite_eq_left hex]
      exact Nat.cast_le.2 (Nat.find_min' hex hdist)

end MixingTimeEquiv

end Papers.arxiv_2602_14915
