module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Julien Codsi,
   Matjaž Krnc, Martin Milanič, "Excluding paths and bicliques", arXiv:2607.13995,
   https://arxiv.org/abs/2607.13995. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13995.Defs
public import Papers.arxiv_2607_13995.DenseBinaryTree
public import Papers.arxiv_2607_13995.PathDecompositions

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Sections 5 and 6: Singly Exponential Path-Number Bounds and Clique-Polynomial Treedepth

This module formalizes Section 5 and Section 6
of `main.tex` (`arXiv:2607.13995`) under standard Lean axioms
(plus the explicitly passed preprint hypothesis `SimpleGraph.HajebiPolynomialPathwidthHypothesis`
on Theorems 2–4), together with tightness observations and joint real-domain non-vacuity
witnesses.

## Main declarations

* `Papers.arxiv_2607_13995.thm_single_exp_pathNumber_bound`: singly exponential clique-number
  bound `G.pathNumber ≤ 2 ^ (G.cliqueNum ^ c)` for `{P_s, K_{t,t}}`-free graphs.
* `Papers.arxiv_2607_13995.thm_single_exp_tight_binary_trees`,
  `Papers.arxiv_2607_13995.thm_single_exp_tight_binary_trees_shifted`,
  `Papers.arxiv_2607_13995.thm_single_exp_tight_binary_trees_counterexample`,
  `Papers.arxiv_2607_13995.thm_constant_depends_on_s_t`: tightness of the exponential
  clique-number dependence (`T^+_k` and `T^+_{k+1}`), counterexample to the unshifted formula,
  and necessity of letting `c` depend on `s` and `t`.
* `Papers.arxiv_2607_13995.thm_treedepth_poly_cliqueNum`: polynomial clique-number bound
  `G.treedepth ≤ G.cliqueNum ^ c` for `{P_s, K_{t,t}}`-free graphs.
* `Papers.arxiv_2607_13995.thm_treedepth_isCliquePolynomial`: treedepth is clique-polynomial on
  hereditary graph classes.
* `Papers.arxiv_2607_13995.nonvacuity_dense_binary_tree_four`,
  `Papers.arxiv_2607_13995.nonvacuity_completeBipartite_two_two`: joint real-domain parameter
  and hypothesis witnesses on `T^+_4` and `K_{2,2}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.13995`):
* `\label{thm:path number}` (`main.tex` lines 103–105 & 479–494) —
  `thm_single_exp_pathNumber_bound`.
* Tightness observations (`main.tex` lines 496–497) — `thm_single_exp_tight_binary_trees`,
  `thm_single_exp_tight_binary_trees_shifted`, `thm_single_exp_tight_binary_trees_counterexample`,
  `thm_constant_depends_on_s_t`.
* `\label{thm:td-bdd-omega}` (`main.tex` lines 113–116 & 503–514) —
  `thm_treedepth_poly_cliqueNum`.
* `\label{thm:poly-bounds-for-treedepth}` (`main.tex` lines 126–128 & 518–534) —
  `thm_treedepth_isCliquePolynomial`.

## Formalization Notes

* `main.tex` line 496 (`arXiv:2607.13995`): The tightness sentence cites `\label{prop:dense-trees}`
  while asserting `ω(T^+_k) = k` and `pn(T^+_k) = 2^{k+1} - 1` for `k > 0`. By `main.tex` line
  237 and Proposition 8 (`\label{prop:dense-trees}`, lines 298–300), `T^+_k` satisfies
  `ω(T^+_k) = k` and `pn(T^+_k) = 2^k - 1` (e.g., at `k = 1`, `pn(T^+_1) = 1 ≠ 3`, and at
  `k = 4`, `pn(T^+_4) = 15 ≠ 31`). `thm_single_exp_tight_binary_trees` proves `2 ^ k - 1`,
  `thm_single_exp_tight_binary_trees_shifted` gives `2 ^ (k + 1) - 1` at `T^+_{k+1}`, and
  `thm_single_exp_tight_binary_trees_counterexample` refutes the unshifted pair.
-/

public section

namespace Papers.arxiv_2607_13995

open SimpleGraph

/-! ### 1. Auxiliary Lemmas on Clique Numbers, Paths, and Bicliques -/

private lemma eq_bot_of_cliqueNum_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hω : G.cliqueNum ≤ 1) : G = ⊥ := by
  classical
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact huv
    · exact huv.symm
    · exact (hxy rfl).elim
  have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair huv.ne
  have hle := hcl.card_le_cliqueNum
  omega

private lemma isEmpty_of_isInducedSubgraphFree_pathGraph_one {V : Type*} {G : SimpleGraph V}
    (h : G.IsInducedSubgraphFree (pathGraph 1)) : IsEmpty V := by
  refine ⟨fun v ↦ ?_⟩
  let emb : pathGraph 1 ↪g G :=
    { toFun := fun _ ↦ v
      inj' := fun _ _ _ ↦ Subsingleton.elim _ _
      map_rel_iff' := fun {i j} ↦ by
        rw [Subsingleton.elim i j]
        simp }
  exact ((isInducedSubgraphFree_iff G (pathGraph 1)).mp h).false emb

private lemma three_le_of_ne_bot_of_isInducedSubgraphFree_pathGraph {V : Type*}
    {G : SimpleGraph V} {s : ℕ} (hs : 1 ≤ s) (hG : G ≠ ⊥)
    (hfree : G.IsInducedSubgraphFree (pathGraph s)) : 3 ≤ s := by
  by_contra! hlt
  have hs12 : s = 1 ∨ s = 2 := by omega
  rcases hs12 with rfl | rfl
  · have hE : IsEmpty V := isEmpty_of_isInducedSubgraphFree_pathGraph_one hfree
    apply hG
    ext u
    exact (hE.false u).elim
  · apply hG
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    let f : Fin 2 → V := fun i ↦ if i.val = 0 then u else v
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f, huv.ne, huv.ne.symm] at hij ⊢
    let emb : pathGraph 2 ↪g G :=
      { toFun := f
        inj' := hfinj
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;> simp [f, pathGraph_adj, huv, huv.symm] }
    exact ((isInducedSubgraphFree_iff G (pathGraph 2)).mp hfree).false emb

private lemma cliqueNum_pathGraph_le_two (n : ℕ) : (pathGraph n).cliqueNum ≤ 2 := by
  have h1 := (pathGraph n).cliqueNum_le_pathwidth_add_one
  by_cases hn : 2 ≤ n
  · rw [pathwidth_pathGraph_of_two_le hn] at h1
    exact h1
  · have hbot : pathGraph n = ⊥ := by
      ext i j
      simp only [bot_adj, iff_false, pathGraph_adj]
      omega
    rw [hbot]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · obtain rfl : n = 1 := by omega
      have hsub : (⊥ : SimpleGraph (Fin 1)).cliqueNum ≤ Nat.card (Fin 1) := by
        obtain ⟨s, hs⟩ := (⊥ : SimpleGraph (Fin 1)).exists_isNClique_cliqueNum
        rw [← hs.card_eq, Nat.card_fin]
        exact s.card_le_univ.trans (by simp)
      rw [Nat.card_fin] at hsub
      omega

private lemma cliqueNum_completeBipartiteGraph_le_two (α β : Type*) :
    (completeBipartiteGraph α β).cliqueNum ≤ 2 := by
  obtain ⟨s, hs⟩ := (completeBipartiteGraph α β).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  by_contra! hgt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hgt
  have hadj_xy := hs.isClique hx hy hxy
  have hadj_xz := hs.isClique hx hz hxz
  have hadj_yz := hs.isClique hy hz hyz
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp [completeBipartiteGraph_adj] at hadj_xy hadj_xz hadj_yz

private lemma isInducedSubgraphFree_completeBipartiteGraph_two_of_isAcyclic {V : Type*}
    {G : SimpleGraph V} (hac : G.IsAcyclic) :
    G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  classical
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun emb ↦ ?_⟩
  let u₀ : V := emb (.inl 0)
  let v₀ : V := emb (.inr 0)
  let u₁ : V := emb (.inl 1)
  let v₁ : V := emb (.inr 1)
  have h01 : G.Adj u₀ v₀ := emb.map_rel_iff.mpr (by simp [completeBipartiteGraph_adj])
  have h12 : G.Adj v₀ u₁ := emb.map_rel_iff.mpr (by simp [completeBipartiteGraph_adj])
  have h23 : G.Adj u₁ v₁ := emb.map_rel_iff.mpr (by simp [completeBipartiteGraph_adj])
  have h30 : G.Adj v₁ u₀ := emb.map_rel_iff.mpr (by simp [completeBipartiteGraph_adj])
  let c : G.Walk u₀ u₀ := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  have hinj := emb.injective
  have hv₀u₁ : v₀ ≠ u₁ := fun h ↦ Sum.inr_ne_inl (hinj h)
  have hv₀v₁ : v₀ ≠ v₁ := fun h ↦ absurd (Sum.inr.inj (hinj h)) (by decide)
  have hv₀u₀ : v₀ ≠ u₀ := fun h ↦ Sum.inr_ne_inl (hinj h)
  have hu₁v₁ : u₁ ≠ v₁ := fun h ↦ Sum.inl_ne_inr (hinj h)
  have hu₁u₀ : u₁ ≠ u₀ := fun h ↦ absurd (Sum.inl.inj (hinj h)) (by decide)
  have hv₁u₀ : v₁ ≠ u₀ := fun h ↦ Sum.inr_ne_inl (hinj h)
  have hnodup : c.support.tail.Nodup := by
    change [v₀, u₁, v₁, u₀].Nodup
    simp [hv₀u₁, hv₀v₁, hv₀u₀, hu₁v₁, hu₁u₀, hv₁u₀]
  have hedgenodup : c.edges.Nodup := by
    change [s(u₀, v₀), s(v₀, u₁), s(u₁, v₁), s(v₁, u₀)].Nodup
    simp [hv₀u₁, hv₀v₁, hv₀u₀, hu₁v₁, hu₁u₀, hv₁u₀, hv₀u₀.symm, hu₁u₀.symm, hv₁u₀.symm]
  have hc_ne : c ≠ .nil := fun h ↦ by
    have hlen : c.length = 4 := rfl
    rw [h] at hlen
    cases hlen
  have hcyc : c.IsCycle := by
    rw [Walk.isCycle_def]
    exact ⟨⟨hedgenodup⟩, hc_ne, hnodup⟩
  exact hac c hcyc

/-! ### 2. Section 5: Singly Exponential Path-Number Bound and Tightness -/

/-- Under Hajebi's polynomial pathwidth hypothesis, for every `s ≥ 1` and `t ≥ 1`, there exists
`c ≥ 1` such that every finite `{P_s, K_{t,t}}`-free graph `G` satisfies
`G.pathNumber ≤ 2 ^ (G.cliqueNum ^ c)`. -/
theorem thm_single_exp_pathNumber_bound (hHajebi : HajebiPolynomialPathwidthHypothesis)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      IsPathBicliqueFree G s t → G.pathNumber ≤ 2 ^ (G.cliqueNum ^ c) := by
  obtain ⟨d, hd1, hd⟩ := cor_poly_pathwidth hHajebi hs ht
  refine ⟨d + s, by omega, fun {V} _ G hG ↦ ?_⟩
  obtain ⟨hGs, _⟩ := isPathBicliqueFree_iff.mp hG
  by_cases hω : G.cliqueNum ≤ 1
  · have hbot : G = ⊥ := eq_bot_of_cliqueNum_le_one hω
    have hpn1 : G.pathNumber ≤ 1 := pathNumber_le_one_iff_eq_bot.mpr hbot
    have hpow1 : 1 ≤ 2 ^ (G.cliqueNum ^ (d + s)) := Nat.one_le_two_pow
    exact hpn1.trans hpow1
  · have hω2 : 2 ≤ G.cliqueNum := by omega
    have hGne : G ≠ ⊥ := by
      rintro rfl
      have hle1 : (⊥ : SimpleGraph V).cliqueNum ≤ 1 := by
        obtain ⟨u, hu⟩ := (⊥ : SimpleGraph V).exists_isNClique_cliqueNum
        rw [← hu.card_eq]
        by_contra! hgt
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
        exact hu.isClique hx hy hxy
      omega
    have hs3 : 3 ≤ s := three_le_of_ne_bot_of_isInducedSubgraphFree_pathGraph hs hGne hGs
    have hpw_le : G.pathwidth ≤ G.cliqueNum ^ d := hd G hG
    have hpn_pw : G.pathNumber ≤ s ^ G.pathwidth - 1 :=
      thm_pathNumber_le_of_pathGraph_free hs3 hGne hGs
    have hs_le : s ≤ 2 ^ (2 ^ s) := s.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) s.lt_two_pow_self.le)
    have h2s_le : 2 ^ s ≤ G.cliqueNum ^ s := Nat.pow_le_pow_left hω2 s
    calc
      G.pathNumber ≤ s ^ G.pathwidth := hpn_pw.trans (Nat.sub_le _ _)
      _ ≤ s ^ (G.cliqueNum ^ d) := Nat.pow_le_pow_right (by omega) hpw_le
      _ ≤ (2 ^ (2 ^ s)) ^ (G.cliqueNum ^ d) := Nat.pow_le_pow_left hs_le _
      _ ≤ (2 ^ (G.cliqueNum ^ s)) ^ (G.cliqueNum ^ d) :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2s_le) _
      _ = 2 ^ (G.cliqueNum ^ s * G.cliqueNum ^ d) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (G.cliqueNum ^ (d + s)) := by rw [Nat.add_comm d s, Nat.pow_add]

/-- For every `k ≥ 1`, `denseBinaryTree k hk` (`T^+_k`) is `{P_4, K_{2,2}}`-free with
`ω(T^+_k) = k` and `pn(T^+_k) = 2 ^ k - 1`, witnessing that exponential dependence on the clique
number cannot be avoided. -/
theorem thm_single_exp_tight_binary_trees {k : ℕ} (hk : 1 ≤ k) :
    IsPathBicliqueFree (denseBinaryTree k hk) 4 2 ∧
      (denseBinaryTree k hk).cliqueNum = k ∧
      (denseBinaryTree k hk).pathNumber = 2 ^ k - 1 := by
  obtain ⟨hp4, hk22⟩ := prop8c_path4_biclique22_free hk
  exact ⟨isPathBicliqueFree_iff.mpr ⟨hp4, hk22⟩,
    (prop8d_parameters hk).1, (prop8b_traceable_pathNumber hk).2.1⟩

/-- With the depth index shifted to `k + 1`, `T^+_{k+1}` is `{P_4, K_{2,2}}`-free with
`ω(T^+_{k+1}) = k + 1` and `pn(T^+_{k+1}) = 2 ^ (k + 1) - 1`. -/
theorem thm_single_exp_tight_binary_trees_shifted {k : ℕ} (hk : 1 ≤ k) :
    IsPathBicliqueFree (denseBinaryTree (k + 1) (by omega)) 4 2 ∧
      (denseBinaryTree (k + 1) (by omega)).cliqueNum = k + 1 ∧
      (denseBinaryTree (k + 1) (by omega)).pathNumber = 2 ^ (k + 1) - 1 :=
  thm_single_exp_tight_binary_trees (k := k + 1) (by omega)

/-- Counterexample refuting the joint assertion `ω(T^+_k) = k` and `pn(T^+_k) = 2 ^ (k + 1) - 1`
for every `k ≥ 1` (witnessed at `k = 1`). -/
theorem thm_single_exp_tight_binary_trees_counterexample :
    ∃ (k : ℕ) (hk : 1 ≤ k),
      (denseBinaryTree k hk).cliqueNum = k ∧
      (denseBinaryTree k hk).pathNumber ≠ 2 ^ (k + 1) - 1 := by
  refine ⟨1, le_rfl, ?_⟩
  have h := thm_single_exp_tight_binary_trees (k := 1) le_rfl
  omega

/-- The exponent `c` in the singly exponential path-number bound must depend on `s` and `t`: for
every `c : ℕ`, there exist `s ≥ 1` and `n : ℕ` such that `pathGraph n` is `{P_s, K_{2,2}}`-free
yet `(pathGraph n).pathNumber > 2 ^ ((pathGraph n).cliqueNum ^ c)`. -/
theorem thm_constant_depends_on_s_t :
    ∀ c : ℕ, ∃ s : ℕ, 1 ≤ s ∧ ∃ n : ℕ,
      IsPathBicliqueFree (pathGraph n) s 2 ∧
        ¬ (pathGraph n).pathNumber ≤ 2 ^ ((pathGraph n).cliqueNum ^ c) := by
  intro c
  let n : ℕ := 2 ^ (2 ^ c) + 1
  refine ⟨n + 1, Nat.succ_pos n, n, isPathBicliqueFree_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [isInducedSubgraphFree_iff]
    refine ⟨fun emb ↦ ?_⟩
    have hcard : n + 1 ≤ n := by
      simpa using Nat.card_le_card_of_injective emb emb.injective
    omega
  · exact isInducedSubgraphFree_completeBipartiteGraph_two_of_isAcyclic (isAcyclic_pathGraph n)
  · rw [pathNumber_pathGraph]
    have hcl : (pathGraph n).cliqueNum ≤ 2 := cliqueNum_pathGraph_le_two n
    have hpow : 2 ^ ((pathGraph n).cliqueNum ^ c) ≤ 2 ^ (2 ^ c) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.pow_le_pow_left hcl c)
    have hn_eq : n = 2 ^ (2 ^ c) + 1 := rfl
    omega

/-! ### 3. Section 6: Polynomial Treedepth Bounds and Clique-Polynomiality -/

/-- Under Hajebi's polynomial pathwidth hypothesis, for every `s ≥ 1` and `t ≥ 1`, there exists
`c ≥ 1` such that every finite `{P_s, K_{t,t}}`-free graph `G` satisfies
`G.treedepth ≤ G.cliqueNum ^ c`. -/
theorem thm_treedepth_poly_cliqueNum (hHajebi : HajebiPolynomialPathwidthHypothesis)
    {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      IsPathBicliqueFree G s t → G.treedepth ≤ G.cliqueNum ^ c := by
  obtain ⟨d, hd1, hd⟩ := cor_poly_pathwidth hHajebi hs ht
  refine ⟨d + s, by omega, fun {V} _ G hG ↦ ?_⟩
  obtain ⟨hGs, _⟩ := isPathBicliqueFree_iff.mp hG
  by_cases hbot : G = ⊥
  · subst hbot
    rcases isEmpty_or_nonempty V with hE | hNE
    · rw [treedepth_of_isEmpty]
      exact Nat.zero_le _
    · rw [treedepth_bot_of_nonempty]
      have hpos : 0 < (⊥ : SimpleGraph V).cliqueNum :=
        Nat.pos_of_ne_zero (⊥ : SimpleGraph V).cliqueNum_ne_zero_of_finite
      exact Nat.one_le_pow _ _ hpos
  · have hs3 : 3 ≤ s := three_le_of_ne_bot_of_isInducedSubgraphFree_pathGraph hs hbot hGs
    have hω2 : 2 ≤ G.cliqueNum := by
      by_contra! hlt
      exact hbot (eq_bot_of_cliqueNum_le_one (by omega))
    have htd_pw : G.treedepth ≤ (s - 1) * G.pathwidth :=
      thm_treedepth_le_of_pathGraph_free hs3 hbot hGs
    have hpw_le : G.pathwidth ≤ G.cliqueNum ^ d := hd G hG
    have hs_pow : s - 1 ≤ G.cliqueNum ^ s :=
      ((Nat.sub_le s 1).trans s.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hω2 s)
    calc
      G.treedepth ≤ (s - 1) * G.pathwidth := htd_pw
      _ ≤ (s - 1) * G.cliqueNum ^ d := Nat.mul_le_mul_left _ hpw_le
      _ ≤ G.cliqueNum ^ s * G.cliqueNum ^ d := Nat.mul_le_mul_right _ hs_pow
      _ = G.cliqueNum ^ (d + s) := by rw [Nat.add_comm d s, Nat.pow_add]

/-- Under Hajebi's polynomial pathwidth hypothesis, treedepth is clique-polynomial: on every
hereditary graph class `X`, if treedepth is bounded by an arbitrary function of the clique number,
then treedepth is bounded by a real polynomial in the clique number. -/
theorem thm_treedepth_isCliquePolynomial (hHajebi : HajebiPolynomialPathwidthHypothesis) :
    IsCliquePolynomial (natGraphParam fun ⦃_⦄ _ G ↦ G.treedepth) := by
  rw [isCliquePolynomial_iff]
  intro X hHer hBdd
  obtain ⟨f, hf_mono, hf⟩ := isBoundedByCliqueNumOn_iff_exists_monotone.mp hBdd
  let s : ℕ := 2 ^ f 2
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have hFree : ∀ {V : Type} [Finite V] (G : SimpleGraph V), X G → IsPathBicliqueFree G s s := by
    intro V _ G hXG
    rw [isPathBicliqueFree_iff]
    constructor
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun emb ↦ ?_⟩
      have hXP : X (pathGraph s) := hHer.of_embedding emb hXG
      have htd_int := hf (pathGraph s) hXP
      rw [natGraphParam_apply] at htd_int
      have htd_le : (pathGraph s).treedepth ≤ f (pathGraph s).cliqueNum := by
        exact_mod_cast htd_int
      have htd_f2 : (pathGraph s).treedepth ≤ f 2 :=
        htd_le.trans (hf_mono (cliqueNum_pathGraph_le_two s))
      have hpn_le : (pathGraph s).pathNumber ≤ 2 ^ f 2 - 1 :=
        (pathGraph s).pathNumber_le_two_pow_treedepth_sub_one.trans
          (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 1 ≤ 2) htd_f2) 1)
      rw [pathNumber_pathGraph] at hpn_le
      dsimp [s] at hpn_le
      omega
    · rw [isInducedSubgraphFree_iff]
      refine ⟨fun emb ↦ ?_⟩
      have hXK : X (completeBipartiteGraph (Fin s) (Fin s)) := hHer.of_embedding emb hXG
      have htd_int := hf (completeBipartiteGraph (Fin s) (Fin s)) hXK
      rw [natGraphParam_apply] at htd_int
      have htd_le :
          (completeBipartiteGraph (Fin s) (Fin s)).treedepth ≤
            f (completeBipartiteGraph (Fin s) (Fin s)).cliqueNum := by
        exact_mod_cast htd_int
      have htd_f2 : (completeBipartiteGraph (Fin s) (Fin s)).treedepth ≤ f 2 :=
        htd_le.trans (hf_mono (cliqueNum_completeBipartiteGraph_le_two (Fin s) (Fin s)))
      have hpn_le : (completeBipartiteGraph (Fin s) (Fin s)).pathNumber ≤ 2 ^ f 2 - 1 :=
        (completeBipartiteGraph (Fin s) (Fin s)).pathNumber_le_two_pow_treedepth_sub_one.trans
          (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 1 ≤ 2) htd_f2) 1)
      rw [pathNumber_completeBipartiteGraph_self] at hpn_le
      dsimp [s] at hpn_le
      omega
  obtain ⟨c, _, hc⟩ := thm_treedepth_poly_cliqueNum hHajebi hs1 hs1
  refine isPolyBoundedByCliqueNumOn_iff.mpr ⟨Polynomial.X ^ c, fun V _ G hXG ↦ ?_⟩
  rw [natGraphParam_apply, Polynomial.eval_pow, Polynomial.eval_X]
  have hle : G.treedepth ≤ G.cliqueNum ^ c := hc G (hFree G hXG)
  exact_mod_cast hle

/-! ### 4. Joint Real-Domain Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness on `T^+_4` (`denseBinaryTree 4`), realizing `{P_4, K_{2,2}}`-freeness
and exact parameters `ω = 4`, `pw = 3`, `td = 4`, `pn = 15`. -/
theorem nonvacuity_dense_binary_tree_four :
    IsPathBicliqueFree (denseBinaryTree 4 (by omega)) 4 2 ∧
      (denseBinaryTree 4 (by omega)).cliqueNum = 4 ∧
      (denseBinaryTree 4 (by omega)).pathwidth = 3 ∧
      (denseBinaryTree 4 (by omega)).treedepth = 4 ∧
      (denseBinaryTree 4 (by omega)).pathNumber = 15 := by
  obtain ⟨hfree, _, _⟩ := thm_single_exp_tight_binary_trees (k := 4) (by omega)
  obtain ⟨_, hcl4, hpw4, htd4, hpn4⟩ := fig1_dense_tree_four
  exact ⟨hfree, hcl4, hpw4, htd4, hpn4⟩

/-- Joint non-vacuity witness on `K_{2,2}` (`completeBipartiteGraph (Fin 2) (Fin 2)`), realizing
`P_4`-freeness, non-emptiness of the edge set, and exact parameters `ω = 2`, `pw = 2`, `td = 3`,
`pn = 4`. -/
theorem nonvacuity_completeBipartite_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsInducedSubgraphFree (pathGraph 4) ∧
      completeBipartiteGraph (Fin 2) (Fin 2) ≠ ⊥ ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).cliqueNum = 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).pathwidth = 2 ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).treedepth = 3 ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).pathNumber = 4 := by
  have hfree : (completeBipartiteGraph (Fin 2) (Fin 2)).IsInducedSubgraphFree (pathGraph 4) := by
    rw [isInducedSubgraphFree_iff]
    refine ⟨fun emb ↦ ?_⟩
    have h01 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (emb 0) (emb 1) :=
      emb.map_rel_iff.mpr (by simp [pathGraph_adj])
    have h12 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (emb 1) (emb 2) :=
      emb.map_rel_iff.mpr (by simp [pathGraph_adj])
    have h23 : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (emb 2) (emb 3) :=
      emb.map_rel_iff.mpr (by simp [pathGraph_adj])
    have hn03 : ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (emb 0) (emb 3) := fun h ↦ by
      have hp := emb.map_rel_iff.mp h
      simp [pathGraph_adj] at hp
    rcases h0 : emb 0 with a₀ | b₀ <;> rcases h1 : emb 1 with a₁ | b₁ <;>
      rcases h2 : emb 2 with a₂ | b₂ <;> rcases h3 : emb 3 with a₃ | b₃
    all_goals simp [h0, h1, h2, h3, completeBipartiteGraph_adj] at h01 h12 h23 hn03
  have hne_bot : completeBipartiteGraph (Fin 2) (Fin 2) ≠ ⊥ := by
    intro hbot
    have hadj : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl 0) (.inr 0) := by simp
    rw [hbot] at hadj
    exact hadj
  have hcl : (completeBipartiteGraph (Fin 2) (Fin 2)).cliqueNum = 2 := by
    apply le_antisymm (cliqueNum_completeBipartiteGraph_le_two (Fin 2) (Fin 2))
    by_contra! hlt
    exact hne_bot (eq_bot_of_cliqueNum_le_one (by omega))
  have hpw : (completeBipartiteGraph (Fin 2) (Fin 2)).pathwidth = 2 :=
    pathwidth_completeBipartiteGraph_self (by decide : 1 ≤ 2)
  have hpn : (completeBipartiteGraph (Fin 2) (Fin 2)).pathNumber = 4 :=
    pathNumber_completeBipartiteGraph_self 2
  have htd_ge : 3 ≤ (completeBipartiteGraph (Fin 2) (Fin 2)).treedepth := by
    have h1 := (completeBipartiteGraph (Fin 2) (Fin 2)).pathwidth_add_one_le_treedepth
    omega
  have htd_le : (completeBipartiteGraph (Fin 2) (Fin 2)).treedepth ≤ 3 := by
    let S : Set (Fin 2 ⊕ Fin 2) := {Sum.inl 0, Sum.inl 1}
    have hstep := (completeBipartiteGraph (Fin 2) (Fin 2)).treedepth_le_induce_compl_add_ncard S
    have hbot : (completeBipartiteGraph (Fin 2) (Fin 2)).induce Sᶜ = ⊥ := by
      ext x y
      simp only [induce_adj, bot_adj, iff_false]
      rcases x with ⟨ax | bx, hx⟩ <;> rcases y with ⟨ay | by_, hy⟩
      · simp [completeBipartiteGraph_adj]
      · fin_cases ax <;> simp [S] at hx
      · fin_cases ay <;> simp [S] at hy
      · simp [completeBipartiteGraph_adj]
    have htd_compl : ((completeBipartiteGraph (Fin 2) (Fin 2)).induce Sᶜ).treedepth ≤ 1 :=
      treedepth_le_one_iff_eq_bot.mpr hbot
    have hncard : S.ncard ≤ 2 := by
      dsimp [S]
      exact (Set.ncard_insert_le _ _).trans (by simp)
    omega
  exact ⟨hfree, hne_bot, hcl, hpw, le_antisymm htd_le htd_ge, hpn⟩

end Papers.arxiv_2607_13995
