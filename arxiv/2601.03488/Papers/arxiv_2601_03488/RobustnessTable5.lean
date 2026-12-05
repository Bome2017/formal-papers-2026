module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, "Exact Dominion of the
   Prism Graph: Enumeration by Congruence Class via Cyclic Words", arXiv:2601.03488,
   https://arxiv.org/abs/2601.03488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PerfectDivisibility.BrittleGraph
public import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.CompleteBipartite
public import PaperLib.Combinatorics.SpectralGraph.AlgebraicConnectivity.VertexDeletion
public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import Papers.arxiv_2601_03488.SmallCases

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Dominion-Based Robustness Table for Connected 5-Vertex Graphs

Formalizes the exact domination numbers, dominions, normalized flexibility parameters,
algebraic connectivities (or certified tight intervals for $T_5^{\mathrm{bin}}$), overlap,
load, and composite robustness invariants for all nine connected graphs on $n = 5$ vertices in
Table `\ref{tab:robustness-n5}` from Julian Allagan,
*"Exact Dominion of the Prism Graph: Enumeration by Congruence Class via Cyclic Words"*
(`arXiv:2601.03488`). Standard Lean axioms only.

## Main declarations

- **Graph families**: `fanGraph`, `binTree` and their adjacency / decidability APIs.
- **Reusable structural and spectral helpers**: `domination_of_unique_universal_vertex`,
  `rigidity_of_unique_universal_vertex`, `domination_completeGraph`,
  `algebraicConnectivity_starGraph`, `domination_starGraph`,
  `minDomOverlap_eq_zero_of_disjoint`, `minDomOverlap_eq_of_dominatingSets`,
  `maxDomLoad_eq_of_dominatingSets`, `algebraicConnectivity_le_of_rayleigh`,
  `algebraicConnectivity_lt_of_rayleigh`, `le_algebraicConnectivity_of_rayleigh`.
- **Table `\ref{tab:robustness-n5}` evaluations**: exact invariant bundles and component theorems
  for $K_5$, $P_5$, $C_5$, $F_5$, $W_5$, $S_5 = K_{1,4}$, $T_5^{\mathrm{bin}}$ (with certified
  bounds $0.518 < \lambda_2 < 0.520$ and $0.259 < \mathrm{SFI} < 0.260$), House, and $K_{2,3}$,
  collected in `robustness_table_n5`.

## Source correspondence

- `robustness_table_n5`: Table `\label{tab:robustness-n5}` (Appendix `\ref{app:robustness-tables}`,
  `0_Main.tex` lines 1210–1232).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_03488

open SimpleGraph
open PaperLib.SimpleGraph

/-! ### 1. Reusable Graph Families (`fanGraph`, `binTree`) -/

section GraphFamilies

/-- The fan graph $F_{m+1} = K_1 \vee P_m$ on `Option (Fin m)` (`m + 1` vertices): a central hub
`none` joined to every vertex `some i`, with `some i` and `some j` forming `pathGraph m`. -/
@[expose] def fanGraph (m : ℕ) : SimpleGraph (Option (Fin m)) where
  Adj
    | none, none => False | none, some _ => True | some _, none => True
    | some i, some j => (pathGraph m).Adj i j
  symm.symm
    | none, none => id | none, some _ => id | some _, none => id
    | some _, some _ => (pathGraph m).adj_symm
  loopless.irrefl
    | none => id | some i => (pathGraph m).loopless.irrefl i

lemma fanGraph_def (m : ℕ) :
    (fanGraph m).Adj = fun x y ↦ match x, y with
      | none, none => False | none, some _ => True | some _, none => True
      | some i, some j => (pathGraph m).Adj i j := rfl

@[simp] lemma fanGraph_adj_none_some (m : ℕ) (i : Fin m) :
    (fanGraph m).Adj none (some i) := trivial

@[simp] lemma fanGraph_adj_some_none (m : ℕ) (i : Fin m) :
    (fanGraph m).Adj (some i) none := trivial

@[simp] lemma fanGraph_adj_some_some (m : ℕ) (i j : Fin m) :
    (fanGraph m).Adj (some i) (some j) ↔ (pathGraph m).Adj i j := Iff.rfl

lemma fanGraph_adj_none_none (m : ℕ) : ¬ (fanGraph m).Adj none none := id

/-- Adjacency in `fanGraph m` is decidable. -/
instance instDecidableRelFanGraphAdj (m : ℕ) : DecidableRel (fanGraph m).Adj
  | none, none => isFalse id | none, some _ => isTrue trivial | some _, none => isTrue trivial
  | some i, some j => inferInstanceAs <| Decidable ((pathGraph m).Adj i j)

/-- Complete binary tree on `n` vertices with heap edges `(i, 2i+1)` and `(i, 2i+2)`. -/
@[expose] def binTree (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val * 2 + 1 = j.val ∨ i.val * 2 + 2 = j.val ∨
    j.val * 2 + 1 = i.val ∨ j.val * 2 + 2 = i.val
  symm.symm _ _ h := by rcases h with h | h | h | h <;> simp [h]
  loopless.irrefl _ h := by rcases h with h | h | h | h <;> omega

lemma binTree_def (n : ℕ) :
    (binTree n).Adj = fun i j ↦ i.val * 2 + 1 = j.val ∨ i.val * 2 + 2 = j.val ∨
      j.val * 2 + 1 = i.val ∨ j.val * 2 + 2 = i.val := rfl

@[simp] lemma binTree_adj {n : ℕ} (i j : Fin n) :
    (binTree n).Adj i j ↔ i.val * 2 + 1 = j.val ∨ i.val * 2 + 2 = j.val ∨
      j.val * 2 + 1 = i.val ∨ j.val * 2 + 2 = i.val := Iff.rfl

/-- Adjacency in `binTree n` is decidable. -/
instance instDecidableRelBinTreeAdj (n : ℕ) : DecidableRel (binTree n).Adj :=
  fun i j ↦ inferInstanceAs <| Decidable (i.val * 2 + 1 = j.val ∨ i.val * 2 + 2 = j.val ∨
    j.val * 2 + 1 = i.val ∨ j.val * 2 + 2 = i.val)

end GraphFamilies

/-! ### 2. Reusable Domination, Flexibility, Overlap, Load, and Spectral Helpers -/

section ReusableHelpers

/-- Express `G.dominatingSetsOfCard k` as a decidable filter over `k`-subsets of `Finset.univ`. -/
theorem dominatingSetsOfCard_eq_powersetCard_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.dominatingSetsOfCard k = ((Finset.univ : Finset V).powersetCard k).filter
      fun S : Finset V ↦ G.IsDominatingSet (S : Set V) := by
  ext S; simp [mem_dominatingSetsOfCard, and_comm]

/-- A vertex `v` is universal iff the singleton `{v}` is a dominating set. -/
theorem isUniversal_iff_isDominatingSet_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    G.IsUniversal v ↔ G.IsDominatingSet (({v} : Finset V) : Set V) := by
  rw [SimpleGraph.isDominatingSet_iff]
  refine ⟨fun hv w hw ↦ ⟨v, by simp, (hv (Ne.symm (by simpa using hw))).symm⟩,
    fun h w hvw ↦ ?_⟩
  obtain ⟨x, hx, hadj⟩ := h w (by simpa using hvw.symm)
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
  exact hx ▸ hadj.symm

/-- A finite nonempty graph with no universal vertex and a `2`-element dominating set has
domination number `2`. -/
theorem dominationNumber_eq_two_of_no_universal {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {S₀ : Finset V} (hS₀ : G.IsDominatingSet (S₀ : Set V))
    (hcard : S₀.card = 2) (hno1 : ∀ v : V, ¬ G.IsUniversal v) :
    G.dominationNumber = 2 := by
  refine le_antisymm ((G.dominationNumber_le_of_isDominatingSet hS₀).trans_eq hcard) ?_
  by_contra hlt
  have h1 : G.dominationNumber = 1 := by have := G.one_le_dominationNumber_of_nonempty; omega
  obtain ⟨S, hS, hSc⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [h1] at hSc
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hSc
  exact hno1 v ((isUniversal_iff_isDominatingSet_singleton G v).mpr hS)

/-- A finite nonempty graph with a unique universal vertex `u` has $\gamma(G) = 1$, unique
minimum dominating set `{u}`, and dominion $\zeta(G) = 1$. -/
theorem domination_of_unique_universal_vertex {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (u : V) (hu : G.IsUniversal u)
    (huniq : ∀ v : V, G.IsUniversal v → v = u) :
    G.dominationNumber = 1 ∧ G.dominatingSetsOfCard 1 = {{u}} ∧ dominion G = 1 := by
  have hu_dom := (isUniversal_iff_isDominatingSet_singleton G u).mp hu
  have hγ : G.dominationNumber = 1 :=
    le_antisymm ((G.dominationNumber_le_of_isDominatingSet hu_dom).trans (by simp))
      G.one_le_dominationNumber_of_nonempty
  have hsets : G.dominatingSetsOfCard 1 = {{u}} := by
    ext S; simp only [mem_dominatingSetsOfCard, Finset.mem_singleton]
    refine ⟨fun ⟨hS, hc⟩ ↦ ?_, fun h ↦ h ▸ ⟨hu_dom, by simp⟩⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    rw [huniq v ((isUniversal_iff_isDominatingSet_singleton G v).mpr hS)]
  have hζ : dominion G = 1 := by
    rw [dominion_def, SimpleGraph.dominationCount_def, hγ, hsets, Finset.card_singleton]
  exact ⟨hγ, hsets, hζ⟩

/-- Complete rigidity bundle for any finite nonempty graph with a unique universal vertex `u`. -/
theorem rigidity_of_unique_universal_vertex {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (u : V) (hu : G.IsUniversal u)
    (huniq : ∀ v : V, G.IsUniversal v → v = u) :
    G.dominationNumber = 1 ∧ dominion G = 1 ∧ eta G = 0 ∧ flexibilityBase G = 1 ∧
      dominionDensity G = 1 / (Fintype.card V : ℝ) ∧ minDomOverlap G = 1 ∧ rri G = 0 ∧
      maxDomLoad G = 1 ∧ ldi G = 1 ∧ sfi G = 0 := by
  obtain ⟨hγ, _, hζ⟩ := domination_of_unique_universal_vertex G u hu huniq
  obtain ⟨hη, hE, hω, hRRI, hτ, hLDI, hSFI⟩ := rigidity_of_dominion_eq_one G hζ
  have hρ : dominionDensity G = 1 / (Fintype.card V : ℝ) := by rw [dominionDensity_def, hζ]; simp
  exact ⟨hγ, hζ, hη, hE, hρ, hω, hRRI, hτ, hLDI, hSFI⟩

private lemma distinctMinDomPairs_def' {V : Type*} [Fintype V] (G : SimpleGraph V) :
    distinctMinDomPairs G = by
      classical
      let M := G.dominatingSetsOfCard G.dominationNumber
      exact (M ×ˢ M).filter fun p ↦ p.1 ≠ p.2 := rfl

private lemma minDomOverlap_def' {V : Type*} [Fintype V] (G : SimpleGraph V) :
    minDomOverlap G = by
      classical
      exact if h : (distinctMinDomPairs G).Nonempty then
        (((distinctMinDomPairs G).inf' h fun p ↦ (p.1 ∩ p.2).card : ℕ) : ℝ) /
          (G.dominationNumber : ℝ)
      else 1 := rfl

private lemma maxDomLoad_def' {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxDomLoad G = by
      classical
      exact Finset.univ.sup fun v : V ↦
        ((G.dominatingSetsOfCard G.dominationNumber).filter fun S ↦ v ∈ S).card := rfl

private lemma distinctMinDomPairs_eq_of_dominatingSets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset (Finset V)}
    (hF : G.dominatingSetsOfCard G.dominationNumber = F) :
    distinctMinDomPairs G = (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2 := by
  ext ⟨S, T⟩; rw [distinctMinDomPairs_def']; dsimp only; simp [hF]

/-- If two distinct minimum dominating sets are disjoint, then $\omega(G) = 0$. -/
theorem minDomOverlap_eq_zero_of_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S T : Finset V} (hS : S ∈ G.dominatingSetsOfCard G.dominationNumber)
    (hT : T ∈ G.dominatingSetsOfCard G.dominationNumber) (hST : S ≠ T) (hdisj : Disjoint S T) :
    minDomOverlap G = 0 := by
  classical
  have hp : (S, T) ∈ distinctMinDomPairs G := by
    rw [distinctMinDomPairs_def']; dsimp only; simp [hS, hT, hST]
  have hne : (distinctMinDomPairs G).Nonempty := ⟨(S, T), hp⟩
  have hinf : (distinctMinDomPairs G).inf' hne (fun p ↦ (p.1 ∩ p.2).card) = 0 := by
    apply Nat.eq_zero_of_le_zero
    calc (distinctMinDomPairs G).inf' hne (fun p ↦ (p.1 ∩ p.2).card) ≤ (S ∩ T).card :=
          Finset.inf'_le (fun p ↦ (p.1 ∩ p.2).card) hp
      _ = 0 := by simp [Finset.disjoint_iff_inter_eq_empty.mp hdisj]
  rw [minDomOverlap_def']; split_ifs; simp [hinf]

/-- Evaluate $\omega(G)$ from an explicit family `F` of minimum dominating sets and its infimum
pair intersection size `k`. -/
theorem minDomOverlap_eq_of_dominatingSets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset (Finset V)}
    (hF : G.dominatingSetsOfCard G.dominationNumber = F)
    (hne : ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).Nonempty) (k : ℕ)
    (hk : ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).inf' hne (fun p ↦ (p.1 ∩ p.2).card) = k) :
    minDomOverlap G = (k : ℝ) / (G.dominationNumber : ℝ) := by
  have hd := distinctMinDomPairs_eq_of_dominatingSets hF
  have hne' : (distinctMinDomPairs G).Nonempty := hd ▸ hne
  rw [minDomOverlap_def', dite_eq_left hne']; congr 2; rw [← hk]
  exact Finset.inf'_congr hne' hd fun p _ ↦ congrArg Finset.card (by ext x; simp)

/-- Evaluate $\tau(G)$ from an explicit family `F` of minimum dominating sets. -/
theorem maxDomLoad_eq_of_dominatingSets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset (Finset V)}
    (hF : G.dominatingSetsOfCard G.dominationNumber = F) (m : ℕ)
    (hm : Finset.univ.sup (fun v : V ↦ (F.filter fun S ↦ v ∈ S).card) = m) :
    maxDomLoad G = m := by
  classical
  rw [maxDomLoad_def', hF]; convert hm

/-- Rayleigh upper bound on algebraic connectivity from a nonzero mean-zero test vector `u₀`. -/
theorem algebraicConnectivity_le_of_rayleigh {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (u₀ : V → ℝ) (hu₀_ne : u₀ ≠ 0)
    (hu₀_sum : ∑ x : V, u₀ x = 0)
    (hu₀_ray : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
      (if G.Adj x y then (u₀ x - u₀ y) ^ 2 else 0) ≤ μ * ∑ x : V, u₀ x ^ 2) :
    G.algebraicConnectivity ≤ μ := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu₀_ne
  have hpos : 0 < ∑ x : V, u₀ x ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
  exact le_of_mul_le_mul_right ((algebraicConnectivity_mul_sum_sq_le G hu₀_sum).trans hu₀_ray) hpos

/-- Strict Rayleigh upper bound on algebraic connectivity from a nonzero mean-zero test vector. -/
theorem algebraicConnectivity_lt_of_rayleigh {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (u₀ : V → ℝ) (hu₀_ne : u₀ ≠ 0)
    (hu₀_sum : ∑ x : V, u₀ x = 0)
    (hu₀_ray : (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
      (if G.Adj x y then (u₀ x - u₀ y) ^ 2 else 0) < μ * ∑ x : V, u₀ x ^ 2) :
    G.algebraicConnectivity < μ := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hu₀_ne
  have hpos : 0 < ∑ x : V, u₀ x ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x₀, Finset.mem_univ x₀, sq_pos_of_ne_zero hx₀⟩
  exact lt_of_mul_lt_mul_right
    ((algebraicConnectivity_mul_sum_sq_le G hu₀_sum).trans_lt hu₀_ray) hpos.le

/-- Rayleigh lower bound on algebraic connectivity from a mean-zero quadratic form inequality. -/
theorem le_algebraicConnectivity_of_rayleigh {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ}
    (hlower : ∀ u : V → ℝ, ∑ x : V, u x = 0 →
      μ * ∑ x : V, u x ^ 2 ≤ (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        if G.Adj x y then (u x - u y) ^ 2 else 0) :
    μ ≤ G.algebraicConnectivity := by
  obtain ⟨u, hu1, hu0, heq⟩ := (isLeast_algebraicConnectivity G).1
  have hge := hlower u hu0; rw [hu1, mul_one, ← heq] at hge; exact hge

private lemma dominationNumber_eq_two_of_decide {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (S₀ : Finset V) (hS₀ : G.IsDominatingSet (S₀ : Set V))
    (hcard : S₀.card = 2) (hno : ∀ v : V, ¬ G.IsDominatingSet (({v} : Finset V) : Set V)) :
    G.dominationNumber = 2 :=
  dominationNumber_eq_two_of_no_universal G hS₀ hcard fun v hv ↦
    hno v ((isUniversal_iff_isDominatingSet_singleton G v).mp hv)

private lemma invariants_of_domination_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset (Finset V)} (z m : ℕ) (zr mr : ℝ)
    (hzr : (z : ℝ) = zr) (hmr : (m : ℝ) = mr) (hc : Fintype.card V = 5)
    (hγ : G.dominationNumber = 2) (hsets : G.dominatingSetsOfCard 2 = F)
    (hz : F.card = z)
    (hm : Finset.univ.sup (fun v : V ↦ (F.filter fun S ↦ v ∈ S).card) = m) :
    dominion G = z ∧ eta G = Real.logb 2 zr / 2 ∧ flexibilityBase G = Real.sqrt zr ∧
      dominionDensity G = zr / 5 ∧ maxDomLoad G = m ∧ ldi G = zr / mr := by
  have hsets' : G.dominatingSetsOfCard G.dominationNumber = F := hγ ▸ hsets
  have hζ : dominion G = z := by rw [dominion_def, SimpleGraph.dominationCount_def, hsets', hz]
  have hη : eta G = Real.logb 2 zr / 2 := by rw [eta_def, hζ, hγ, hzr]; norm_num
  have hE : flexibilityBase G = Real.sqrt zr := by
    rw [flexibilityBase_def, hζ, hγ, hzr, Real.sqrt_eq_rpow]; norm_num
  have hρ : dominionDensity G = zr / 5 := by rw [dominionDensity_def, hζ, hzr, hc]; norm_num
  have hτ : maxDomLoad G = m := maxDomLoad_eq_of_dominatingSets hsets' m hm
  have hLDI : ldi G = zr / mr := by rw [ldi_def, hζ, hτ, hzr, hmr]
  exact ⟨hζ, hη, hE, hρ, hτ, hLDI⟩

/-! #### Complete Graph $K_n$ -/

/-- Exact domination number of the complete graph $K_n$ for $n \ge 1$. -/
theorem dominationNumber_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    (completeGraph (Fin n)).dominationNumber = 1 := by
  let v₀ : Fin n := ⟨0, hn⟩
  have hne : Nonempty (Fin n) := ⟨v₀⟩
  have hv₀ : (completeGraph (Fin n)).IsDominatingSet (({v₀} : Finset (Fin n)) : Set (Fin n)) :=
    (isUniversal_iff_isDominatingSet_singleton _ v₀).mp fun _ h ↦ h
  exact le_antisymm (((completeGraph (Fin n)).dominationNumber_le_of_isDominatingSet hv₀).trans
    (by simp)) (completeGraph (Fin n)).one_le_dominationNumber_of_nonempty

/-- The minimum dominating sets of $K_n$ are precisely the vertex singletons. -/
theorem dominatingSetsOfCard_completeGraph {n : ℕ} :
    (completeGraph (Fin n)).dominatingSetsOfCard 1 =
      Finset.univ.image (fun v : Fin n ↦ ({v} : Finset (Fin n))) := by
  ext S
  simp only [mem_dominatingSetsOfCard, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hc⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ ⟨?_, by simp⟩⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc; exact ⟨v, rfl⟩
  · exact (isUniversal_iff_isDominatingSet_singleton _ v).mp fun _ h ↦ h

/-- Exact dominion of $K_n$ ($n \ge 1$): $\zeta(K_n) = n$. -/
theorem dominion_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    dominion (completeGraph (Fin n)) = n := by
  rw [dominion_def, SimpleGraph.dominationCount_def, dominationNumber_completeGraph hn,
    dominatingSetsOfCard_completeGraph, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ, Fintype.card_fin]

/-- Exact maximum dominion load of $K_n$ ($n \ge 1$): $\tau(K_n) = 1$. -/
theorem maxDomLoad_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    maxDomLoad (completeGraph (Fin n)) = 1 := by
  refine maxDomLoad_eq_of_dominatingSets
    (by rw [dominationNumber_completeGraph hn, dominatingSetsOfCard_completeGraph]) 1 ?_
  have hconst : ∀ v : Fin n,
      ((Finset.univ.image (fun w : Fin n ↦ ({w} : Finset (Fin n)))).filter
        fun S ↦ v ∈ S).card = 1 := fun v ↦ by
    have hfilt :
        (Finset.univ.image (fun w : Fin n ↦ ({w} : Finset (Fin n)))).filter (fun S ↦ v ∈ S) =
          {{v}} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨⟨w, hw1⟩, hw2⟩ ↦ by subst hw1; rw [Finset.mem_singleton] at hw2; subst hw2; rfl,
        fun h ↦ by subst h; exact ⟨⟨v, rfl⟩, by simp⟩⟩
    rw [hfilt, Finset.card_singleton]
  exact le_antisymm (Finset.sup_le fun v _ ↦ (hconst v).le)
    ((hconst ⟨0, hn⟩).symm.le.trans (Finset.le_sup (f := fun v : Fin n ↦
      ((Finset.univ.image (fun w : Fin n ↦ ({w} : Finset (Fin n)))).filter
        fun S ↦ v ∈ S).card) (Finset.mem_univ (⟨0, hn⟩ : Fin n))))

/-- Exact invariants for the complete graph $K_n$ for all $n \ge 2$. -/
theorem domination_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (completeGraph (Fin n)).dominationNumber = 1 ∧ dominion (completeGraph (Fin n)) = n ∧
      eta (completeGraph (Fin n)) = Real.logb 2 n ∧
      flexibilityBase (completeGraph (Fin n)) = n ∧
      dominionDensity (completeGraph (Fin n)) = 1 ∧
      (completeGraph (Fin n)).algebraicConnectivity = n ∧
      sfi (completeGraph (Fin n)) = (n : ℝ) * Real.logb 2 n ∧
      minDomOverlap (completeGraph (Fin n)) = 0 ∧
      rri (completeGraph (Fin n)) = n ∧ maxDomLoad (completeGraph (Fin n)) = 1 ∧
      ldi (completeGraph (Fin n)) = n := by
  have hn1 : 1 ≤ n := by omega
  have hnt : Nontrivial (Fin n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by simpa using (by omega : 1 < n))
  have hγ := dominationNumber_completeGraph hn1
  have hζ := dominion_completeGraph hn1
  have hτ := maxDomLoad_completeGraph hn1
  have hη : eta (completeGraph (Fin n)) = Real.logb 2 n := by rw [eta_def, hζ, hγ]; simp
  have hE : flexibilityBase (completeGraph (Fin n)) = n := by
    rw [flexibilityBase_def, hζ, hγ]; simp
  have hρ : dominionDensity (completeGraph (Fin n)) = 1 := by
    rw [dominionDensity_def, hζ, Fintype.card_fin, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hlam : (completeGraph (Fin n)).algebraicConnectivity = n := by
    rw [completeGraph_eq_top, algebraicConnectivity_top, Fintype.card_fin]
  have hSFI : sfi (completeGraph (Fin n)) = (n : ℝ) * Real.logb 2 n := by rw [sfi_def, hlam, hη]
  have hsets : (completeGraph (Fin n)).dominatingSetsOfCard
      (completeGraph (Fin n)).dominationNumber =
      Finset.univ.image (fun v : Fin n ↦ ({v} : Finset (Fin n))) := by
    rw [hγ, dominatingSetsOfCard_completeGraph]
  let v₀ : Fin n := ⟨0, hn1⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have hω : minDomOverlap (completeGraph (Fin n)) = 0 := by
    refine minDomOverlap_eq_zero_of_disjoint (S := {v₀}) (T := {v₁})
      (hsets ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v₀))
      (hsets ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v₁)) ?_ ?_
    · intro h
      have h0 := Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self v₀)
      have := congrArg Fin.val h0; simp [v₀, v₁] at this
    · rw [Finset.disjoint_singleton]; intro h; have := congrArg Fin.val h; simp [v₀, v₁] at this
  have hRRI : rri (completeGraph (Fin n)) = n := by rw [rri_def, hω, hE]; ring
  have hLDI : ldi (completeGraph (Fin n)) = n := by rw [ldi_def, hζ, hτ]; simp
  exact ⟨hγ, hζ, hη, hE, hρ, hlam, hSFI, hω, hRRI, hτ, hLDI⟩

/-! #### Star Graph $S_{|V|} = K_{1, |V|-1}$ -/

private lemma starGraph_quad_form {V : Type*} [Fintype V] [DecidableEq V] (r : V) (u : V → ℝ)
    (hu : ∑ x : V, u x = 0) :
    (1 / 2 : ℝ) * ∑ x : V, ∑ y : V,
        (if (SimpleGraph.starGraph r).Adj x y then (u x - u y) ^ 2 else 0) =
      (Fintype.card V : ℝ) * u r ^ 2 + ∑ y : V, u y ^ 2 := by
  have : Nonempty V := ⟨r⟩
  have hrow_r :
      ∑ y : V, (if (SimpleGraph.starGraph r).Adj r y then (u r - u y) ^ 2 else 0) =
        ∑ y ∈ Finset.univ.erase r, (u r - u y) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    simp only [SimpleGraph.irrefl, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun y hy ↦ ite_eq_left_iff.mpr fun h ↦
      (h (starGraph_center_adj (Finset.ne_of_mem_erase hy).symm)).elim
  have hrow_ne : ∀ x : V, x ≠ r →
      (∑ y : V, if (SimpleGraph.starGraph r).Adj x y then (u x - u y) ^ 2 else 0) =
        (u r - u x) ^ 2 := fun x hxr ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hrest : ∑ y ∈ Finset.univ.erase r,
        (if (SimpleGraph.starGraph r).Adj x y then (u x - u y) ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ by
        simp [starGraph_adj, hxr, Finset.ne_of_mem_erase hy] at h
    rw [hrest, add_zero, ite_eq_left_iff.mpr fun h ↦ (h (starGraph_center_adj' hxr.symm)).elim]
    ring
  have hsum_dbl :
      ∑ x : V, ∑ y : V, (if (SimpleGraph.starGraph r).Adj x y then (u x - u y) ^ 2 else 0) =
        2 * ∑ y ∈ Finset.univ.erase r, (u r - u y) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hrow_r,
      Finset.sum_congr rfl fun x hx ↦ hrow_ne x (Finset.ne_of_mem_erase hx)]
    ring
  rw [hsum_dbl, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  have hsum_erase : ∑ y ∈ Finset.univ.erase r, u y = -u r := by
    have h := Finset.add_sum_erase Finset.univ u (Finset.mem_univ r); linarith
  have hsq_erase : ∑ y ∈ Finset.univ.erase r, u y ^ 2 = ∑ y : V, u y ^ 2 - u r ^ 2 := by
    have h := Finset.add_sum_erase Finset.univ (fun y ↦ u y ^ 2) (Finset.mem_univ r); linarith
  have hconst_erase :
      ∑ _y ∈ Finset.univ.erase r, u r ^ 2 = ((Fintype.card V : ℝ) - 1) * u r ^ 2 := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hexpand : ∑ y ∈ Finset.univ.erase r, (u r - u y) ^ 2 =
      ∑ _y ∈ Finset.univ.erase r, u r ^ 2 - 2 * u r * ∑ y ∈ Finset.univ.erase r, u y +
        ∑ y ∈ Finset.univ.erase r, u y ^ 2 := by
    have hsq : ∀ y ∈ Finset.univ.erase r, (u r - u y) ^ 2 = u r ^ 2 - 2 * u r * u y + u y ^ 2 :=
      fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hexpand, hconst_erase, hsum_erase, hsq_erase]; ring

/-- For any finite graph type `V` with `3 ≤ Fintype.card V`, the star graph `starGraph r` has
algebraic connectivity `1`. -/
theorem algebraicConnectivity_starGraph {V : Type*} [Fintype V]
    (r : V) (hcard : 3 ≤ Fintype.card V) :
    (SimpleGraph.starGraph r).algebraicConnectivity = 1 := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have herase : 1 < (Finset.univ.erase r).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp herase
  let u₀ : V → ℝ := fun x ↦ if x = v₁ then 1 else if x = v₂ then -1 else 0
  have hu₀_sum : ∑ x : V, u₀ x = 0 := by
    have hsum : ∑ x : V, u₀ x =
        (∑ x : V, if x = v₁ then (1 : ℝ) else 0) +
        (∑ x : V, if x = v₂ then (-1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx1 : x = v₁
      · subst hx1; simp [u₀, hv12]
      · by_cases hx2 : x = v₂ <;> simp [u₀, hx1, hx2, hv12.symm]
    rw [hsum]; simp
  refine algebraicConnectivity_eq_of_rayleigh_and_eig (SimpleGraph.starGraph r) 1 ?_ u₀ ?_
    hu₀_sum ?_
  · intro u hu
    rw [starGraph_quad_form r u hu, one_mul]
    have hnn : 0 ≤ (Fintype.card V : ℝ) * u r ^ 2 := by positivity
    linarith
  · intro h0; have h := congr_fun h0 v₁; simp [u₀] at h
  · rw [starGraph_quad_form r u₀ hu₀_sum]
    have hu₀r : u₀ r = 0 := by
      simp [u₀, (Finset.ne_of_mem_erase hv₁).symm, (Finset.ne_of_mem_erase hv₂).symm]
    rw [hu₀r]; ring

/-- Exact domination, flexibility, spectral, and robustness invariants for `SimpleGraph.starGraph r`
whenever `3 ≤ Fintype.card V`. -/
theorem domination_starGraph {V : Type*} [Fintype V]
    (r : V) (hcard : 3 ≤ Fintype.card V) :
    (SimpleGraph.starGraph r).dominationNumber = 1 ∧ dominion (SimpleGraph.starGraph r) = 1 ∧
      eta (SimpleGraph.starGraph r) = 0 ∧ flexibilityBase (SimpleGraph.starGraph r) = 1 ∧
      dominionDensity (SimpleGraph.starGraph r) = 1 / (Fintype.card V : ℝ) ∧
      (SimpleGraph.starGraph r).algebraicConnectivity = 1 ∧
      sfi (SimpleGraph.starGraph r) = 0 ∧ minDomOverlap (SimpleGraph.starGraph r) = 1 ∧
      rri (SimpleGraph.starGraph r) = 0 ∧ maxDomLoad (SimpleGraph.starGraph r) = 1 ∧
      ldi (SimpleGraph.starGraph r) = 1 := by
  classical
  have hne : Nonempty V := ⟨r⟩
  have huniq : ∀ v : V, (SimpleGraph.starGraph r).IsUniversal v → v = r := by
    intro v hv; by_contra hvr
    have hex : ((Finset.univ.erase r).erase v).Nonempty := by
      rw [← Finset.card_pos,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    obtain ⟨w, hw⟩ := hex
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hwr : w ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    rcases (starGraph_adj.mp (hv hwv.symm)).2 with rfl | rfl <;> contradiction
  obtain ⟨hγ, hζ, hη, hE, hρ, hω, hRRI, hτ, hLDI, hSFI⟩ := rigidity_of_unique_universal_vertex
    (SimpleGraph.starGraph r) r isUniversal_starGraph_self huniq
  exact ⟨hγ, hζ, hη, hE, hρ, algebraicConnectivity_starGraph r hcard, hSFI, hω, hRRI, hτ, hLDI⟩

end ReusableHelpers

/-! ### 3. Table `\ref{tab:robustness-n5}`: Connected 5-Vertex Graphs -/

section Table5Graphs

/-! #### 3.1. Complete Graph $K_5$ -/

/-- Exact robustness invariants for $K_5 = \mathrm{completeGraph}\ (\mathrm{Fin}\ 5)$. -/
theorem robustness_k5 :
    (completeGraph (Fin 5)).dominationNumber = 1 ∧ dominion (completeGraph (Fin 5)) = 5 ∧
      eta (completeGraph (Fin 5)) = Real.logb 2 5 ∧
      flexibilityBase (completeGraph (Fin 5)) = 5 ∧
      dominionDensity (completeGraph (Fin 5)) = 1 ∧
      (completeGraph (Fin 5)).algebraicConnectivity = 5 ∧
      sfi (completeGraph (Fin 5)) = 5 * Real.logb 2 5 ∧
      minDomOverlap (completeGraph (Fin 5)) = 0 ∧ rri (completeGraph (Fin 5)) = 5 ∧
      maxDomLoad (completeGraph (Fin 5)) = 1 ∧ ldi (completeGraph (Fin 5)) = 5 := by
  simpa using domination_completeGraph (n := 5) (by decide)

/-! #### 3.2. Path Graph $P_5$ -/

/-- The three minimum dominating sets of $P_5$: `{0, 3}`, `{1, 3}`, `{1, 4}`. -/
@[expose] def p5MdsList : Finset (Finset (Fin 5)) := { {0, 3}, {1, 3}, {1, 4} }

theorem dominationNumber_pathGraph_five : (pathGraph 5).dominationNumber = 2 :=
  dominationNumber_eq_two_of_decide (pathGraph 5) {1, 3} (by decide) (by decide) (by decide)

theorem pathGraph_five_dominatingSets :
    (pathGraph 5).dominatingSetsOfCard 2 = p5MdsList := by
  rw [dominatingSetsOfCard_eq_powersetCard_filter]; decide

theorem algebraicConnectivity_pathGraph_five :
    (pathGraph 5).algebraicConnectivity = (3 - Real.sqrt 5) / 2 := by
  rw [algebraicConnectivity_pathGraph_eq_two_sub_two_cos (n := 5) (by decide)]
  norm_num [Real.cos_pi_div_five]; ring

/-- Exact robustness invariants for $P_5$. -/
theorem robustness_p5 :
    (pathGraph 5).dominationNumber = 2 ∧ dominion (pathGraph 5) = 3 ∧
      eta (pathGraph 5) = Real.logb 2 3 / 2 ∧
      flexibilityBase (pathGraph 5) = Real.sqrt 3 ∧ dominionDensity (pathGraph 5) = 3 / 5 ∧
      (pathGraph 5).algebraicConnectivity = (3 - Real.sqrt 5) / 2 ∧
      sfi (pathGraph 5) = ((3 - Real.sqrt 5) / 2) * (Real.logb 2 3 / 2) ∧
      minDomOverlap (pathGraph 5) = 0 ∧ rri (pathGraph 5) = Real.sqrt 3 ∧
      maxDomLoad (pathGraph 5) = 2 ∧ ldi (pathGraph 5) = 3 / 2 := by
  have hγ := dominationNumber_pathGraph_five
  have hsets : (pathGraph 5).dominatingSetsOfCard (pathGraph 5).dominationNumber = p5MdsList := by
    rw [hγ, pathGraph_five_dominatingSets]
  obtain ⟨hζ, hη, hE, hρ, hτ, hLDI⟩ := invariants_of_domination_two 3 2 3 2 (by norm_num)
    (by norm_num) (by decide) hγ pathGraph_five_dominatingSets (by decide) (by decide)
  have hlam := algebraicConnectivity_pathGraph_five
  have hSFI : sfi (pathGraph 5) = ((3 - Real.sqrt 5) / 2) * (Real.logb 2 3 / 2) := by
    rw [sfi_def, hlam, hη]
  have hω : minDomOverlap (pathGraph 5) = 0 := minDomOverlap_eq_zero_of_disjoint
    (S := {0, 3}) (T := {1, 4}) (hsets ▸ by simp [p5MdsList])
    (hsets ▸ by simp [p5MdsList]) (by decide) (by decide)
  have hRRI : rri (pathGraph 5) = Real.sqrt 3 := by rw [rri_def, hω, hE]; ring
  exact ⟨hγ, hζ, hη, hE, hρ, hlam, hSFI, hω, hRRI, hτ, hLDI⟩

/-! #### 3.3. Cycle Graph $C_5$ -/

/-- The five minimum dominating sets of $C_5$. -/
@[expose] def c5MdsList : Finset (Finset (Fin 5)) :=
  { {0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4} }

theorem dominationNumber_cycleGraph_five : (cycleGraph 5).dominationNumber = 2 :=
  dominationNumber_eq_two_of_decide (cycleGraph 5) {0, 2} (by decide) (by decide) (by decide)

theorem cycleGraph_five_dominatingSets :
    (cycleGraph 5).dominatingSetsOfCard 2 = c5MdsList := by
  rw [dominatingSetsOfCard_eq_powersetCard_filter]; decide

theorem algebraicConnectivity_cycleGraph_five :
    (cycleGraph 5).algebraicConnectivity = (5 - Real.sqrt 5) / 2 := by
  rw [algebraicConnectivity_cycleGraph (by decide : 3 ≤ 5),
    show 2 * Real.pi / ((5 : ℕ) : ℝ) = 2 * (Real.pi / 5) by push_cast; ring,
    Real.cos_two_mul, Real.cos_pi_div_five]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ring_nf; rw [hsq]; ring

/-- Exact robustness invariants for $C_5$. -/
theorem robustness_c5 :
    (cycleGraph 5).dominationNumber = 2 ∧ dominion (cycleGraph 5) = 5 ∧
      eta (cycleGraph 5) = Real.logb 2 5 / 2 ∧
      flexibilityBase (cycleGraph 5) = Real.sqrt 5 ∧ dominionDensity (cycleGraph 5) = 1 ∧
      (cycleGraph 5).algebraicConnectivity = (5 - Real.sqrt 5) / 2 ∧
      sfi (cycleGraph 5) = ((5 - Real.sqrt 5) / 2) * (Real.logb 2 5 / 2) ∧
      minDomOverlap (cycleGraph 5) = 0 ∧ rri (cycleGraph 5) = Real.sqrt 5 ∧
      maxDomLoad (cycleGraph 5) = 2 ∧ ldi (cycleGraph 5) = 5 / 2 := by
  have hγ := dominationNumber_cycleGraph_five
  have hsets : (cycleGraph 5).dominatingSetsOfCard (cycleGraph 5).dominationNumber = c5MdsList := by
    rw [hγ, cycleGraph_five_dominatingSets]
  obtain ⟨hζ, hη, hE, hρ, hτ, hLDI⟩ := invariants_of_domination_two 5 2 5 2 (by norm_num)
    (by norm_num) (by decide) hγ cycleGraph_five_dominatingSets (by decide) (by decide)
  norm_num at hρ
  have hlam := algebraicConnectivity_cycleGraph_five
  have hSFI : sfi (cycleGraph 5) = ((5 - Real.sqrt 5) / 2) * (Real.logb 2 5 / 2) := by
    rw [sfi_def, hlam, hη]
  have hω : minDomOverlap (cycleGraph 5) = 0 := minDomOverlap_eq_zero_of_disjoint
    (S := {0, 2}) (T := {1, 3}) (hsets ▸ by simp [c5MdsList])
    (hsets ▸ by simp [c5MdsList]) (by decide) (by decide)
  have hRRI : rri (cycleGraph 5) = Real.sqrt 5 := by rw [rri_def, hω, hE]; ring
  exact ⟨hγ, hζ, hη, hE, hρ, hlam, hSFI, hω, hRRI, hτ, hLDI⟩

/-! #### 3.4. Fan Graph $F_5$ -/

private lemma sum_option_fin4 (f : Option (Fin 4) → ℝ) :
    ∑ v : Option (Fin 4), f v =
      f none + f (some 0) + f (some 1) + f (some 2) + f (some 3) := by
  rw [Fintype.sum_option, Fin.sum_univ_four]; ring

private lemma fan4_quad_form (u : Option (Fin 4) → ℝ) :
    (1 / 2 : ℝ) * ∑ v : Option (Fin 4), ∑ w : Option (Fin 4),
        (if (fanGraph 4).Adj v w then (u v - u w) ^ 2 else 0) =
      (u none - u (some 0)) ^ 2 + (u none - u (some 1)) ^ 2 +
        (u none - u (some 2)) ^ 2 + (u none - u (some 3)) ^ 2 +
        (u (some 0) - u (some 1)) ^ 2 + (u (some 1) - u (some 2)) ^ 2 +
        (u (some 2) - u (some 3)) ^ 2 := by
  simp only [Fintype.sum_option, Fin.sum_univ_four, fanGraph_adj_none_none,
    fanGraph_adj_none_some, fanGraph_adj_some_none, fanGraph_adj_some_some,
    SimpleGraph.pathGraph_adj, Fin.isValue]
  norm_num; ring

theorem algebraicConnectivity_fanGraph_four :
    (fanGraph 4).algebraicConnectivity = 3 - Real.sqrt 2 := by
  let r2 := Real.sqrt 2
  let u₀ : Option (Fin 4) → ℝ := fun v ↦ match v with
    | none => 0 | some 0 => 1 + r2 | some 1 => 1 | some 2 => -1 | some 3 => -(1 + r2)
  have hr2sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2cube : r2 ^ 3 = 2 * r2 := by rw [pow_succ, hr2sq]
  have hr2gt1 : 1 < r2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine algebraicConnectivity_eq_of_rayleigh_and_eig (fanGraph 4) (3 - r2) ?_ u₀ ?_ ?_ ?_
  · intro u hu
    rw [fan4_quad_form u, sum_option_fin4 (fun v ↦ u v ^ 2)]
    rw [sum_option_fin4] at hu
    set c := u none; set x0 := u (some 0); set x1 := u (some 1)
    set x2 := u (some 2); set x3 := u (some 3)
    let a := x0 - x3; let b := x1 - x2; let p := x0 + x3; let q := x1 + x2
    let sos : ℝ := ((r2 - 1) / 2) * (a - (1 + r2) * b) ^ 2 +
      ((10 + 5 * r2) / 4) * (p + q) ^ 2 + (r2 / 4) * (p - q) ^ 2
    have hnn : 0 ≤ sos := by
      dsimp only [sos]
      have h1 : 0 ≤ (r2 - 1) / 2 := by linarith
      have h2 : 0 ≤ (10 + 5 * r2) / 4 := by linarith
      have h3 : 0 ≤ r2 / 4 := by linarith
      positivity
    have hid : ((c - x0) ^ 2 + (c - x1) ^ 2 + (c - x2) ^ 2 + (c - x3) ^ 2 +
        (x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x3) ^ 2) -
        (3 - r2) * (c ^ 2 + x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) +
        (c + x0 + x1 + x2 + x3) * ((3 + r2) * (p + q) - (1 + r2) * c) = sos := by
      dsimp only [sos, a, b, p, q]; ring_nf; simp only [hr2cube, hr2sq]; ring
    rw [hu, zero_mul, add_zero] at hid; linarith
  · intro h0; have h := congr_fun h0 (some 1); simp [u₀] at h
  · rw [sum_option_fin4]; dsimp only [u₀]; ring
  · rw [fan4_quad_form u₀, sum_option_fin4 (fun v ↦ u₀ v ^ 2)]
    dsimp only [u₀]; ring_nf; simp only [hr2cube, hr2sq]; ring

/-- Exact robustness invariants for $F_5 = \mathrm{fanGraph}\ 4$. -/
theorem robustness_f5 :
    (fanGraph 4).dominationNumber = 1 ∧ dominion (fanGraph 4) = 1 ∧ eta (fanGraph 4) = 0 ∧
      flexibilityBase (fanGraph 4) = 1 ∧ dominionDensity (fanGraph 4) = 1 / 5 ∧
      (fanGraph 4).algebraicConnectivity = 3 - Real.sqrt 2 ∧ sfi (fanGraph 4) = 0 ∧
      minDomOverlap (fanGraph 4) = 1 ∧ rri (fanGraph 4) = 0 ∧ maxDomLoad (fanGraph 4) = 1 ∧
      ldi (fanGraph 4) = 1 := by
  have hdom : ∀ v : Option (Fin 4),
      (fanGraph 4).IsDominatingSet (({v} : Finset (Option (Fin 4))) : Set _) ↔ v = none := by
    decide
  obtain ⟨hγ, hζ, hη, hE, hρ, hω, hRRI, hτ, hLDI, hSFI⟩ := rigidity_of_unique_universal_vertex
    (fanGraph 4) none ((isUniversal_iff_isDominatingSet_singleton _ _).mpr ((hdom none).mpr rfl))
    fun v hv ↦ (hdom v).mp ((isUniversal_iff_isDominatingSet_singleton _ _).mp hv)
  norm_num at hρ
  exact ⟨hγ, hζ, hη, hE, hρ, algebraicConnectivity_fanGraph_four, hSFI, hω, hRRI, hτ, hLDI⟩

/-! #### 3.5. Wheel Graph $W_5$ -/

private lemma wheel4_quad_form (u : Option (Fin 4) → ℝ) :
    (1 / 2 : ℝ) * ∑ v : Option (Fin 4), ∑ w : Option (Fin 4),
        (if (wheelGraph 4).Adj v w then (u v - u w) ^ 2 else 0) =
      (u none - u (some 0)) ^ 2 + (u none - u (some 1)) ^ 2 +
        (u none - u (some 2)) ^ 2 + (u none - u (some 3)) ^ 2 +
        (u (some 0) - u (some 1)) ^ 2 + (u (some 1) - u (some 2)) ^ 2 +
        (u (some 2) - u (some 3)) ^ 2 + (u (some 3) - u (some 0)) ^ 2 := by
  simp only [Fintype.sum_option, Fin.sum_univ_four, wheelGraph_adj_none_some,
    wheelGraph_adj_some_none, wheelGraph_adj_some_some,
    cycleGraph_adj_iff_colSucc_or_colPred (n := 4) (by decide), Fin.ext_iff,
    val_colSucc, val_colPred, Fin.isValue]
  norm_num; ring

theorem algebraicConnectivity_wheelGraph_four :
    (wheelGraph 4).algebraicConnectivity = 3 := by
  let u₀ : Option (Fin 4) → ℝ := fun v ↦ match v with
    | none => 0 | some 0 => 1 | some 1 => 0 | some 2 => -1 | some 3 => 0
  refine algebraicConnectivity_eq_of_rayleigh_and_eig (wheelGraph 4) 3 ?_ u₀ ?_ ?_ ?_
  · intro u hu
    rw [wheel4_quad_form u, sum_option_fin4 (fun v ↦ u v ^ 2)]
    rw [sum_option_fin4] at hu
    set c := u none; set x0 := u (some 0); set x1 := u (some 1)
    set x2 := u (some 2); set x3 := u (some 3)
    let sos : ℝ := 2 * c ^ 2 + (x0 + x2) ^ 2 + (x1 + x3) ^ 2
    have hnn : 0 ≤ sos := by dsimp only [sos]; positivity
    have hid : ((c - x0) ^ 2 + (c - x1) ^ 2 + (c - x2) ^ 2 + (c - x3) ^ 2 +
        (x0 - x1) ^ 2 + (x1 - x2) ^ 2 + (x2 - x3) ^ 2 + (x3 - x0) ^ 2) -
        3 * (c ^ 2 + x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) +
        (c + x0 + x1 + x2 + x3) ^ 2 = sos := by dsimp only [sos]; ring
    rw [hu] at hid; norm_num at hid; linarith
  · intro h0; have h := congr_fun h0 (some 0); simp [u₀] at h
  · rw [sum_option_fin4]; dsimp only [u₀]; ring
  · rw [wheel4_quad_form u₀, sum_option_fin4 (fun v ↦ u₀ v ^ 2)]; dsimp only [u₀]; norm_num

/-- Exact robustness invariants for $W_5 = \mathrm{wheelGraph}\ 4$. -/
theorem robustness_w5 :
    (wheelGraph 4).dominationNumber = 1 ∧ dominion (wheelGraph 4) = 1 ∧ eta (wheelGraph 4) = 0 ∧
      flexibilityBase (wheelGraph 4) = 1 ∧ dominionDensity (wheelGraph 4) = 1 / 5 ∧
      (wheelGraph 4).algebraicConnectivity = 3 ∧ sfi (wheelGraph 4) = 0 ∧
      minDomOverlap (wheelGraph 4) = 1 ∧ rri (wheelGraph 4) = 0 ∧ maxDomLoad (wheelGraph 4) = 1 ∧
      ldi (wheelGraph 4) = 1 := by
  have hdom : ∀ v : Option (Fin 4),
      (wheelGraph 4).IsDominatingSet (({v} : Finset (Option (Fin 4))) : Set _) ↔ v = none := by
    decide
  obtain ⟨hγ, hζ, hη, hE, hρ, hω, hRRI, hτ, hLDI, hSFI⟩ := rigidity_of_unique_universal_vertex
    (wheelGraph 4) none ((isUniversal_iff_isDominatingSet_singleton _ _).mpr ((hdom none).mpr rfl))
    fun v hv ↦ (hdom v).mp ((isUniversal_iff_isDominatingSet_singleton _ _).mp hv)
  norm_num at hρ
  exact ⟨hγ, hζ, hη, hE, hρ, algebraicConnectivity_wheelGraph_four, hSFI, hω, hRRI, hτ, hLDI⟩

/-! #### 3.6. Star Graph $S_5 = K_{1,4}$ -/

/-- Exact robustness invariants for $S_5 = K_{1,4} = \mathrm{starGraph}\ (0 : \mathrm{Fin}\ 5)$. -/
theorem robustness_s5 :
    (SimpleGraph.starGraph (0 : Fin 5)).dominationNumber = 1 ∧
      dominion (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
      eta (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
      flexibilityBase (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
      dominionDensity (SimpleGraph.starGraph (0 : Fin 5)) = 1 / 5 ∧
      (SimpleGraph.starGraph (0 : Fin 5)).algebraicConnectivity = 1 ∧
      sfi (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
      minDomOverlap (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
      rri (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
      maxDomLoad (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
      ldi (SimpleGraph.starGraph (0 : Fin 5)) = 1 := by
  simpa using domination_starGraph (0 : Fin 5) (by decide)

/-! #### 3.7. Binary Tree $T_5^{\mathrm{bin}}$ -/

/-- The two minimum dominating sets of $T_5^{\mathrm{bin}}$: `{0, 1}` and `{1, 2}`. -/
@[expose] def t5MdsList : Finset (Finset (Fin 5)) := { {0, 1}, {1, 2} }

theorem dominationNumber_binTree_five : (binTree 5).dominationNumber = 2 :=
  dominationNumber_eq_two_of_decide (binTree 5) {0, 1} (by decide) (by decide) (by decide)

theorem binTree_five_dominatingSets :
    (binTree 5).dominatingSetsOfCard 2 = t5MdsList := by
  rw [dominatingSetsOfCard_eq_powersetCard_filter]; decide

private lemma binTree5_quad_form (u : Fin 5 → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin 5, ∑ j : Fin 5,
        (if (binTree 5).Adj i j then (u i - u j) ^ 2 else 0) =
      (u 0 - u 1) ^ 2 + (u 0 - u 2) ^ 2 + (u 1 - u 3) ^ 2 + (u 1 - u 4) ^ 2 := by
  simp only [Fin.sum_univ_five, binTree_adj, Fin.isValue]; norm_num; ring

theorem algebraicConnectivity_binTree_five_bounds :
    (518 / 1000 : ℝ) < (binTree 5).algebraicConnectivity ∧
      (binTree 5).algebraicConnectivity < (520 / 1000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have hle : (1037 / 2000 : ℝ) ≤ (binTree 5).algebraicConnectivity := by
      refine le_algebraicConnectivity_of_rayleigh (binTree 5) fun u hu ↦ ?_
      rw [binTree5_quad_form u, Fin.sum_univ_five (fun i ↦ u i ^ 2)]
      rw [Fin.sum_univ_five] at hu
      set x0 := u 0; set x1 := u 1; set x2 := u 2; set x3 := u 3; set x4 := u 4
      let s := x3 + x4
      let sos : ℝ := (963 / 4000 : ℝ) * (x3 - x4) ^ 2 +
        (3963 / 1000 : ℝ) * (x0 + (321 / 2642 : ℝ) * x1 + (2963 / 7926 : ℝ) * s) ^ 2 +
        (15347369 / 5284000 : ℝ) * (x1 - (3690877 / 15347369 : ℝ) * s) ^ 2 +
        (16008347 / 36833685600 : ℝ) * s ^ 2
      have hnn : 0 ≤ sos := by dsimp only [sos]; positivity
      have hid : ((x0 - x1) ^ 2 + (x0 - x2) ^ 2 + (x1 - x3) ^ 2 + (x1 - x4) ^ 2) -
          (1037 / 2000 : ℝ) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) +
          (x0 + x1 + x2 + x3 + x4) *
            ((4963 / 2000 : ℝ) * x0 + (963 / 2000 : ℝ) * (x1 - x2 + x3 + x4)) = sos := by
        dsimp only [sos, s]; ring
      rw [hu, zero_mul, add_zero] at hid; linarith
    linarith
  · let u₀ : Fin 5 → ℝ := fun i ↦ match i with | 0 => 5 | 1 => -3 | 2 => 10 | 3 => -6 | 4 => -6
    refine algebraicConnectivity_lt_of_rayleigh (binTree 5) u₀ ?_ ?_ ?_
    · intro h0; have h := congr_fun h0 0; simp [u₀] at h
    · rw [Fin.sum_univ_five]; dsimp only [u₀]; norm_num
    · rw [binTree5_quad_form u₀, Fin.sum_univ_five (fun i ↦ u₀ i ^ 2)]
      dsimp only [u₀]; norm_num

/-- Exact robustness invariants and certified spectral bounds for $T_5^{\mathrm{bin}}$. -/
theorem robustness_t5 :
    (binTree 5).dominationNumber = 2 ∧ dominion (binTree 5) = 2 ∧ eta (binTree 5) = 1 / 2 ∧
      flexibilityBase (binTree 5) = Real.sqrt 2 ∧ dominionDensity (binTree 5) = 2 / 5 ∧
      (518 / 1000 : ℝ) < (binTree 5).algebraicConnectivity ∧
      (binTree 5).algebraicConnectivity < (520 / 1000 : ℝ) ∧
      sfi (binTree 5) = (binTree 5).algebraicConnectivity / 2 ∧
      (259 / 1000 : ℝ) < sfi (binTree 5) ∧ sfi (binTree 5) < (260 / 1000 : ℝ) ∧
      minDomOverlap (binTree 5) = 1 / 2 ∧ rri (binTree 5) = Real.sqrt 2 / 2 ∧
      maxDomLoad (binTree 5) = 2 ∧ ldi (binTree 5) = 1 := by
  have hγ := dominationNumber_binTree_five
  have hsets : (binTree 5).dominatingSetsOfCard (binTree 5).dominationNumber = t5MdsList := by
    rw [hγ, binTree_five_dominatingSets]
  obtain ⟨hζ, hη, hE, hρ, hτ, hLDI⟩ := invariants_of_domination_two 2 2 2 2 (by norm_num)
    (by norm_num) (by decide) hγ binTree_five_dominatingSets (by decide) (by decide)
  rw [Real.logb_self_eq_one (by norm_num)] at hη
  norm_num at hη hLDI
  obtain ⟨hlam_lo, hlam_hi⟩ := algebraicConnectivity_binTree_five_bounds
  have hSFI_eq : sfi (binTree 5) = (binTree 5).algebraicConnectivity / 2 := by
    rw [sfi_def, hη]; ring
  have hSFI_lo : (259 / 1000 : ℝ) < sfi (binTree 5) := by rw [hSFI_eq]; linarith
  have hSFI_hi : sfi (binTree 5) < (260 / 1000 : ℝ) := by rw [hSFI_eq]; linarith
  have hω : minDomOverlap (binTree 5) = 1 / 2 := by
    have h1 := minDomOverlap_eq_of_dominatingSets hsets (by decide) 1 (by decide)
    rw [hγ] at h1; norm_num at h1 ⊢; exact h1
  have hRRI : rri (binTree 5) = Real.sqrt 2 / 2 := by rw [rri_def, hω, hE]; ring
  exact ⟨hγ, hζ, hη, hE, hρ, hlam_lo, hlam_hi, hSFI_eq, hSFI_lo, hSFI_hi, hω, hRRI, hτ, hLDI⟩

/-! #### 3.8. House Graph -/

/-- The seven minimum dominating sets of `houseGraph`. -/
@[expose] def houseMdsList : Finset (Finset (Fin 5)) :=
  { {0, 1}, {0, 3}, {0, 4}, {1, 2}, {1, 4}, {2, 3}, {3, 4} }

theorem dominationNumber_houseGraph : houseGraph.dominationNumber = 2 :=
  dominationNumber_eq_two_of_decide houseGraph {0, 1} (by decide) (by decide) (by decide)

theorem houseGraph_dominatingSets : houseGraph.dominatingSetsOfCard 2 = houseMdsList := by
  rw [dominatingSetsOfCard_eq_powersetCard_filter]; decide

private lemma houseGraph_quad_form (u : Fin 5 → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin 5, ∑ j : Fin 5,
        (if houseGraph.Adj i j then (u i - u j) ^ 2 else 0) =
      (u 0 - u 2) ^ 2 + (u 0 - u 3) ^ 2 + (u 0 - u 4) ^ 2 +
        (u 1 - u 3) ^ 2 + (u 1 - u 4) ^ 2 + (u 2 - u 4) ^ 2 := by
  simp only [Fin.sum_univ_five, houseGraph_adj, pathGraph_adj, Fin.isValue]; norm_num; ring

theorem algebraicConnectivity_houseGraph :
    houseGraph.algebraicConnectivity = (5 - Real.sqrt 5) / 2 := by
  let r5 := Real.sqrt 5
  let u₀ : Fin 5 → ℝ := fun i ↦ match i with
    | 0 => 1 | 1 => -(3 + r5) / 2 | 2 => 1 + r5 | 3 => -(3 + r5) / 2 | 4 => 1
  have hr5sq : r5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr5cube : r5 ^ 3 = 5 * r5 := by rw [pow_succ, hr5sq]
  have hr5gt1 : 1 < r5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine algebraicConnectivity_eq_of_rayleigh_and_eig houseGraph ((5 - r5) / 2) ?_ u₀ ?_ ?_ ?_
  · intro u hu
    rw [houseGraph_quad_form u, Fin.sum_univ_five (fun i ↦ u i ^ 2)]
    rw [Fin.sum_univ_five] at hu
    set x0 := u 0; set x1 := u 1; set x2 := u 2; set x3 := u 3; set x4 := u 4
    let d0 := x0 - x4; let d1 := x1 - x3; let s0 := x0 + x4; let s1 := x1 + x3
    let sos : ℝ := ((5 + 3 * r5) / 4) * (s0 + ((3 - r5) / 2) * s1) ^ 2 +
      ((3 + r5) / 4) * (d0 + ((3 - r5) / 2) * d1) ^ 2 + ((r5 - 1) / 2) * d1 ^ 2
    have hnn : 0 ≤ sos := by
      dsimp only [sos]
      have h1 : 0 ≤ (5 + 3 * r5) / 4 := by linarith
      have h2 : 0 ≤ (3 + r5) / 4 := by linarith
      have h3 : 0 ≤ (r5 - 1) / 2 := by linarith
      positivity
    have hid : ((x0 - x2) ^ 2 + (x0 - x3) ^ 2 + (x0 - x4) ^ 2 +
        (x1 - x3) ^ 2 + (x1 - x4) ^ 2 + (x2 - x4) ^ 2) -
        ((5 - r5) / 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) +
        (x0 + x1 + x2 + x3 + x4) *
          ((r5 * (x0 + x1 - x2 + x3 + x4) + 3 * x0 - x1 + x2 - x3 + 3 * x4) / 2) = sos := by
      dsimp only [sos, d0, d1, s0, s1]; ring_nf; simp only [hr5cube, hr5sq]; ring
    rw [hu, zero_mul, add_zero] at hid; linarith
  · intro h0; have h := congr_fun h0 0; simp [u₀] at h
  · rw [Fin.sum_univ_five]; dsimp only [u₀]; ring
  · rw [houseGraph_quad_form u₀, Fin.sum_univ_five (fun i ↦ u₀ i ^ 2)]
    dsimp only [u₀]; ring_nf; simp only [hr5cube, hr5sq]; ring

/-- Exact robustness invariants for `houseGraph`. -/
theorem robustness_house :
    houseGraph.dominationNumber = 2 ∧ dominion houseGraph = 7 ∧
      eta houseGraph = Real.logb 2 7 / 2 ∧ flexibilityBase houseGraph = Real.sqrt 7 ∧
      dominionDensity houseGraph = 7 / 5 ∧
      houseGraph.algebraicConnectivity = (5 - Real.sqrt 5) / 2 ∧
      sfi houseGraph = ((5 - Real.sqrt 5) / 2) * (Real.logb 2 7 / 2) ∧
      minDomOverlap houseGraph = 0 ∧ rri houseGraph = Real.sqrt 7 ∧
      maxDomLoad houseGraph = 3 ∧ ldi houseGraph = 7 / 3 := by
  have hγ := dominationNumber_houseGraph
  have hsets : houseGraph.dominatingSetsOfCard houseGraph.dominationNumber = houseMdsList := by
    rw [hγ, houseGraph_dominatingSets]
  obtain ⟨hζ, hη, hE, hρ, hτ, hLDI⟩ := invariants_of_domination_two 7 3 7 3 (by norm_num)
    (by norm_num) (by decide) hγ houseGraph_dominatingSets (by decide) (by decide)
  have hlam := algebraicConnectivity_houseGraph
  have hSFI : sfi houseGraph = ((5 - Real.sqrt 5) / 2) * (Real.logb 2 7 / 2) := by
    rw [sfi_def, hlam, hη]
  have hω : minDomOverlap houseGraph = 0 := minDomOverlap_eq_zero_of_disjoint
    (S := {0, 1}) (T := {2, 3}) (hsets ▸ by simp [houseMdsList])
    (hsets ▸ by simp [houseMdsList]) (by decide) (by decide)
  have hRRI : rri houseGraph = Real.sqrt 7 := by rw [rri_def, hω, hE]; ring
  exact ⟨hγ, hζ, hη, hE, hρ, hlam, hSFI, hω, hRRI, hτ, hLDI⟩

/-! #### 3.9. Complete Bipartite Graph $K_{2,3}$ -/

/-- The seven minimum dominating sets of $K_{2,3}$. -/
@[expose] def k23MdsList : Finset (Finset (Fin 2 ⊕ Fin 3)) :=
  { {.inl 0, .inl 1}, {.inl 0, .inr 0}, {.inl 0, .inr 1}, {.inl 0, .inr 2},
    {.inl 1, .inr 0}, {.inl 1, .inr 1}, {.inl 1, .inr 2} }

theorem dominationNumber_k23 : (completeBipartiteGraph (Fin 2) (Fin 3)).dominationNumber = 2 :=
  dominationNumber_eq_two_of_decide (completeBipartiteGraph (Fin 2) (Fin 3))
    {.inl 0, .inl 1} (by decide) (by decide) (by decide)

theorem k23_dominatingSets :
    (completeBipartiteGraph (Fin 2) (Fin 3)).dominatingSetsOfCard 2 = k23MdsList := by
  rw [dominatingSetsOfCard_eq_powersetCard_filter]; decide

/-- Exact robustness invariants for $K_{2,3}$. -/
theorem robustness_k23 :
    (completeBipartiteGraph (Fin 2) (Fin 3)).dominationNumber = 2 ∧
      dominion (completeBipartiteGraph (Fin 2) (Fin 3)) = 7 ∧
      eta (completeBipartiteGraph (Fin 2) (Fin 3)) = Real.logb 2 7 / 2 ∧
      flexibilityBase (completeBipartiteGraph (Fin 2) (Fin 3)) = Real.sqrt 7 ∧
      dominionDensity (completeBipartiteGraph (Fin 2) (Fin 3)) = 7 / 5 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).algebraicConnectivity = 2 ∧
      sfi (completeBipartiteGraph (Fin 2) (Fin 3)) = Real.logb 2 7 ∧
      minDomOverlap (completeBipartiteGraph (Fin 2) (Fin 3)) = 0 ∧
      rri (completeBipartiteGraph (Fin 2) (Fin 3)) = Real.sqrt 7 ∧
      maxDomLoad (completeBipartiteGraph (Fin 2) (Fin 3)) = 4 ∧
      ldi (completeBipartiteGraph (Fin 2) (Fin 3)) = 7 / 4 := by
  have hγ := dominationNumber_k23
  have hsets : (completeBipartiteGraph (Fin 2) (Fin 3)).dominatingSetsOfCard
      (completeBipartiteGraph (Fin 2) (Fin 3)).dominationNumber = k23MdsList := by
    rw [hγ, k23_dominatingSets]
  obtain ⟨hζ, hη, hE, hρ, hτ, hLDI⟩ := invariants_of_domination_two 7 4 7 4 (by norm_num)
    (by norm_num) (by decide) hγ k23_dominatingSets (by decide) (by decide)
  have hlam : (completeBipartiteGraph (Fin 2) (Fin 3)).algebraicConnectivity = 2 :=
    algebraicConnectivity_completeBipartiteGraph_fin_two 3 (by decide)
  have hSFI : sfi (completeBipartiteGraph (Fin 2) (Fin 3)) = Real.logb 2 7 := by
    rw [sfi_def, hlam, hη]; ring
  have hω : minDomOverlap (completeBipartiteGraph (Fin 2) (Fin 3)) = 0 :=
    minDomOverlap_eq_zero_of_disjoint (S := {.inl 0, .inr 0}) (T := {.inl 1, .inr 1})
      (hsets ▸ by simp [k23MdsList]) (hsets ▸ by simp [k23MdsList]) (by decide) (by decide)
  have hRRI : rri (completeBipartiteGraph (Fin 2) (Fin 3)) = Real.sqrt 7 := by
    rw [rri_def, hω, hE]; ring
  exact ⟨hγ, hζ, hη, hE, hρ, hlam, hSFI, hω, hRRI, hτ, hLDI⟩

end Table5Graphs

/-! ### 4. Bundled Summary for Table `\ref{tab:robustness-n5}` -/

/-- Complete verified summary of Table `\ref{tab:robustness-n5}` for all nine connected
`5`-vertex graphs ($K_5, P_5, C_5, F_5, W_5, S_5, T_5^{\mathrm{bin}}, \text{House}, K_{2,3}$). -/
theorem robustness_table_n5 :
    ((completeGraph (Fin 5)).dominationNumber = 1 ∧ dominion (completeGraph (Fin 5)) = 5 ∧
      eta (completeGraph (Fin 5)) = Real.logb 2 5 ∧
      flexibilityBase (completeGraph (Fin 5)) = 5 ∧
      dominionDensity (completeGraph (Fin 5)) = 1 ∧
      (completeGraph (Fin 5)).algebraicConnectivity = 5 ∧
      sfi (completeGraph (Fin 5)) = 5 * Real.logb 2 5 ∧
      minDomOverlap (completeGraph (Fin 5)) = 0 ∧ rri (completeGraph (Fin 5)) = 5 ∧
      maxDomLoad (completeGraph (Fin 5)) = 1 ∧ ldi (completeGraph (Fin 5)) = 5) ∧
    ((pathGraph 5).dominationNumber = 2 ∧ dominion (pathGraph 5) = 3 ∧
      eta (pathGraph 5) = Real.logb 2 3 / 2 ∧
      flexibilityBase (pathGraph 5) = Real.sqrt 3 ∧ dominionDensity (pathGraph 5) = 3 / 5 ∧
      (pathGraph 5).algebraicConnectivity = (3 - Real.sqrt 5) / 2 ∧
      sfi (pathGraph 5) = ((3 - Real.sqrt 5) / 2) * (Real.logb 2 3 / 2) ∧
      minDomOverlap (pathGraph 5) = 0 ∧ rri (pathGraph 5) = Real.sqrt 3 ∧
      maxDomLoad (pathGraph 5) = 2 ∧ ldi (pathGraph 5) = 3 / 2) ∧
    ((cycleGraph 5).dominationNumber = 2 ∧ dominion (cycleGraph 5) = 5 ∧
      eta (cycleGraph 5) = Real.logb 2 5 / 2 ∧
      flexibilityBase (cycleGraph 5) = Real.sqrt 5 ∧ dominionDensity (cycleGraph 5) = 1 ∧
      (cycleGraph 5).algebraicConnectivity = (5 - Real.sqrt 5) / 2 ∧
      sfi (cycleGraph 5) = ((5 - Real.sqrt 5) / 2) * (Real.logb 2 5 / 2) ∧
      minDomOverlap (cycleGraph 5) = 0 ∧ rri (cycleGraph 5) = Real.sqrt 5 ∧
      maxDomLoad (cycleGraph 5) = 2 ∧ ldi (cycleGraph 5) = 5 / 2) ∧
    ((fanGraph 4).dominationNumber = 1 ∧ dominion (fanGraph 4) = 1 ∧ eta (fanGraph 4) = 0 ∧
      flexibilityBase (fanGraph 4) = 1 ∧ dominionDensity (fanGraph 4) = 1 / 5 ∧
      (fanGraph 4).algebraicConnectivity = 3 - Real.sqrt 2 ∧ sfi (fanGraph 4) = 0 ∧
      minDomOverlap (fanGraph 4) = 1 ∧ rri (fanGraph 4) = 0 ∧ maxDomLoad (fanGraph 4) = 1 ∧
      ldi (fanGraph 4) = 1) ∧
    ((wheelGraph 4).dominationNumber = 1 ∧ dominion (wheelGraph 4) = 1 ∧ eta (wheelGraph 4) = 0 ∧
      flexibilityBase (wheelGraph 4) = 1 ∧ dominionDensity (wheelGraph 4) = 1 / 5 ∧
      (wheelGraph 4).algebraicConnectivity = 3 ∧ sfi (wheelGraph 4) = 0 ∧
      minDomOverlap (wheelGraph 4) = 1 ∧ rri (wheelGraph 4) = 0 ∧ maxDomLoad (wheelGraph 4) = 1 ∧
      ldi (wheelGraph 4) = 1) ∧
    ((SimpleGraph.starGraph (0 : Fin 5)).dominationNumber = 1 ∧
      dominion (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
      eta (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
      flexibilityBase (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
      dominionDensity (SimpleGraph.starGraph (0 : Fin 5)) = 1 / 5 ∧
      (SimpleGraph.starGraph (0 : Fin 5)).algebraicConnectivity = 1 ∧
      sfi (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
      minDomOverlap (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
      rri (SimpleGraph.starGraph (0 : Fin 5)) = 0 ∧
      maxDomLoad (SimpleGraph.starGraph (0 : Fin 5)) = 1 ∧
      ldi (SimpleGraph.starGraph (0 : Fin 5)) = 1) ∧
    ((binTree 5).dominationNumber = 2 ∧ dominion (binTree 5) = 2 ∧ eta (binTree 5) = 1 / 2 ∧
      flexibilityBase (binTree 5) = Real.sqrt 2 ∧ dominionDensity (binTree 5) = 2 / 5 ∧
      (518 / 1000 : ℝ) < (binTree 5).algebraicConnectivity ∧
      (binTree 5).algebraicConnectivity < (520 / 1000 : ℝ) ∧
      sfi (binTree 5) = (binTree 5).algebraicConnectivity / 2 ∧
      (259 / 1000 : ℝ) < sfi (binTree 5) ∧ sfi (binTree 5) < (260 / 1000 : ℝ) ∧
      minDomOverlap (binTree 5) = 1 / 2 ∧ rri (binTree 5) = Real.sqrt 2 / 2 ∧
      maxDomLoad (binTree 5) = 2 ∧ ldi (binTree 5) = 1) ∧
    (houseGraph.dominationNumber = 2 ∧ dominion houseGraph = 7 ∧
      eta houseGraph = Real.logb 2 7 / 2 ∧ flexibilityBase houseGraph = Real.sqrt 7 ∧
      dominionDensity houseGraph = 7 / 5 ∧
      houseGraph.algebraicConnectivity = (5 - Real.sqrt 5) / 2 ∧
      sfi houseGraph = ((5 - Real.sqrt 5) / 2) * (Real.logb 2 7 / 2) ∧
      minDomOverlap houseGraph = 0 ∧ rri houseGraph = Real.sqrt 7 ∧
      maxDomLoad houseGraph = 3 ∧ ldi houseGraph = 7 / 3) ∧
    ((completeBipartiteGraph (Fin 2) (Fin 3)).dominationNumber = 2 ∧
      dominion (completeBipartiteGraph (Fin 2) (Fin 3)) = 7 ∧
      eta (completeBipartiteGraph (Fin 2) (Fin 3)) = Real.logb 2 7 / 2 ∧
      flexibilityBase (completeBipartiteGraph (Fin 2) (Fin 3)) = Real.sqrt 7 ∧
      dominionDensity (completeBipartiteGraph (Fin 2) (Fin 3)) = 7 / 5 ∧
      (completeBipartiteGraph (Fin 2) (Fin 3)).algebraicConnectivity = 2 ∧
      sfi (completeBipartiteGraph (Fin 2) (Fin 3)) = Real.logb 2 7 ∧
      minDomOverlap (completeBipartiteGraph (Fin 2) (Fin 3)) = 0 ∧
      rri (completeBipartiteGraph (Fin 2) (Fin 3)) = Real.sqrt 7 ∧
      maxDomLoad (completeBipartiteGraph (Fin 2) (Fin 3)) = 4 ∧
      ldi (completeBipartiteGraph (Fin 2) (Fin 3)) = 7 / 4) :=
  ⟨robustness_k5, robustness_p5, robustness_c5, robustness_f5, robustness_w5, robustness_s5,
    robustness_t5, robustness_house, robustness_k23⟩

end Papers.arxiv_2601_03488
