module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Shapiro, "A linear upper bound on
   zero-sum Ramsey numbers of $d$-degenerate graphs in $\mathbb{Z}_p$", arXiv:2604.10864,
   https://arxiv.org/abs/2604.10864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_10864.Defs
public import Papers.arxiv_2604_10864.Blueprint
public import Papers.arxiv_2604_10864.ProcessOne
public import Papers.arxiv_2604_10864.ProcessTwo
public import PaperLib.Combinatorics.Ramsey.ZeroSumRamsey
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Data.Rat.Init

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Embedding Lemma and Linear Upper Bound on Zero-Sum Ramsey Numbers (`arXiv:2604.10864`)

This module combines `Blueprint`, `ProcessOne`, `ProcessTwo`, and the iterated Cauchy–Davenport
theorem (`PaperLib.Combinatorics.Ramsey.ZeroSumRamsey`) to establish the main results of Andrey
Shapiro's paper *"A linear upper bound on zero-sum Ramsey numbers of $d$-degenerate graphs in
$\mathbb{Z}_p$"* (`arXiv:2604.10864`, `main.tex`):

1. **Main embedding lemma** (`\ref{lem:embedding}`, lines 318–326): under the paper's standing
   hypotheses (`G` is `d`-degenerate with `m ≥ 2 p d (d + 1)^2` edges, `p` prime with `2d < p`,
   and `J ⊆ V(G)` an independent set of `2p` vertices with `1 ≤ d_G(v) ≤ 2d`), every
   `ZMod p`-edge-coloring of a host `R` of size at least `n + (3 + 3d)p` yields either a
   monochromatic copy of `G` or injections `f : V \ J ↪ R` and `h, h' : J ↪ R` satisfying
   conditions `\ref{item1a}`–`\ref{item2}`.
2. **Main theorem** (`\ref{mainT}`, lines 272–274 and Section 2.3 lines 330–341): if `G` is a
   `d`-degenerate graph on `n` vertices and `m` edges, and `p` is a prime dividing `m` with
   `2d < p` and `2 p d (d + 1)^2 ≤ m` (also stated in the rational division form
   `p ≤ m / (2 d (d + 1)^2)` with `1 ≤ d`), then `G.zeroSumRamseyNumber (ZMod p) ≤ n + (3 + 3d)p`.
3. **Intended-domain non-vacuity witness** (`main_theorem_witness_pathGraph_25`): verifies all
   hypotheses of the main theorem simultaneously on the non-degenerate `1`-degenerate path graph
   `pathGraph 25` (`n = 25`, `m = 24`, `d = 1`, `p = 3`), obtaining
   `(pathGraph 25).zeroSumRamseyNumber (ZMod 3) ≤ 43`.

## Main declarations

- `Papers.arxiv_2604_10864.embedding_lemma`
- `Papers.arxiv_2604_10864.isZeroSumRamsey_of_isDegenerate`
- `Papers.arxiv_2604_10864.zeroSumRamseyNumber_le_of_isDegenerate`
- `Papers.arxiv_2604_10864.zeroSumRamseyNumber_le_of_isDegenerate_rat`
- `Papers.arxiv_2604_10864.main_theorem_witness_pathGraph_25`

## Source correspondence

- `main.tex` (`arXiv:2604.10864`):
  - Section 2.2, Lemma `\ref{lem:embedding}` (lines 318–326) & Section 3.2 (lines 369–480):
    `embedding_lemma`.
  - Section 1, Theorem `\ref{mainT}` (lines 272–274) & Section 2.3 (lines 330–341):
    `isZeroSumRamsey_of_isDegenerate`, `zeroSumRamseyNumber_le_of_isDegenerate`,
    `zeroSumRamseyNumber_le_of_isDegenerate_rat`.

## Formalization Notes

None in this module; see `Papers/arxiv_2604_10864/Errata.lean` for the `\ref{lem:mono}` boundary
counterexample.
-/

public section

namespace Papers.arxiv_2604_10864

open SimpleGraph
open scoped Finset Pointwise

section EmbeddingLemma

private lemma card_vert_ge_of_isDegenerate_edge_bound
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d p : ℕ} (hG : G.IsDegenerate d) (hd : 1 ≤ d)
    (hm : 2 * p * d * (d + 1) ^ 2 ≤ #G.edgeFinset) :
    2 * (d + 1) ^ 2 * p ≤ Fintype.card V := by
  have hedge : #G.edgeFinset ≤ d * Fintype.card V := hG.card_edgeFinset_le
  have hmul : d * (2 * (d + 1) ^ 2 * p) ≤ d * Fintype.card V := by
    calc d * (2 * (d + 1) ^ 2 * p)
        = 2 * p * d * (d + 1) ^ 2 := by ring
      _ ≤ #G.edgeFinset := hm
      _ ≤ d * Fintype.card V := hedge
  exact Nat.le_of_mul_le_mul_left hmul hd

/-- **Main embedding lemma**: given a `d`-degenerate finite graph `G` with
`2 * p * d * (d + 1)^2 ≤ #G.edgeFinset` (`p` prime with `2 * d < p`), an independent
set `J ⊆ V(G)` of size `2 * p` whose vertices satisfy `1 ≤ G.degree v ≤ 2 * d`, and a
`ZMod p`-edge-coloring `c` of a finite host `R` of size at least `|V(G)| + (3 + 3 * d) * p`,
either there is a monochromatic copy of `G` in `(R, c)` or there exist injections
`f : {u : V // u ∉ J} ↪ R` and `h, h' : J ↪ R` with disjoint ranges between `f` and `h, h'`,
`h v ≠ h' v'` for all distinct `v, v' ∈ J`, and at least `p` vertices `v ∈ J` at which
`starColorSum c (h v) (neighborImage G J f v.1) ≠ starColorSum c (h' v) (neighborImage G J f v.1)`.
-/
theorem embedding_lemma
    {V R : Type*} [Fintype V] [Fintype R] [DecidableEq V] [DecidableEq R]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {d p : ℕ} (hG : G.IsDegenerate d) (hp : p.Prime) (h2d : 2 * d < p)
    (hm : 2 * p * d * (d + 1) ^ 2 ≤ #G.edgeFinset)
    {J : Finset V} (hJ_ind : G.IsIndepSet (J : Set V)) (hJ_card : #J = 2 * p)
    (hJ_deg : ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d)
    (hR_card : Fintype.card V + (3 + 3 * d) * p ≤ Fintype.card R)
    (c : TopEdgeLabeling R (ZMod p)) :
    (∃ g : ZMod p, G ⊑ c.labelGraph g) ∨
    (∃ (f : {u : V // u ∉ J} ↪ R) (h h' : J ↪ R),
      (∀ u : {u : V // u ∉ J}, ∀ v : J, f u ≠ h v ∧ f u ≠ h' v) ∧
      (∀ v v' : J, v ≠ v' → h v ≠ h' v') ∧
      p ≤ #(Finset.univ.filter fun v : J ↦
        starColorSum c (h v) (neighborImage G J f v.1) ≠
          starColorSum c (h' v) (neighborImage G J f v.1))) := by
  have hp_pos : 0 < p := hp.pos
  have hd_pos : 1 ≤ d := by
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hJne
    have h1 := (hJ_deg v₀ hv₀).1
    have h2 := (hJ_deg v₀ hv₀).2
    omega
  have hn : 2 * (d + 1) ^ 2 * p ≤ Fintype.card V :=
    card_vert_ge_of_isDegenerate_edge_bound hG hd_pos hm
  rcases processOne_dichotomy hp h2d hn hJ_ind hJ_card hJ_deg hR_card c with
    h_emb | ⟨R_tau, k, k', C, I_u, L_u, hk_pos, _, hk'_lt, hR_tau_card, hreg⟩
  · exact Or.inr h_emb
  · exact processTwo_dichotomy hG hp h2d hn hJ_ind hJ_card hJ_deg c R_tau k k' C I_u L_u
      hk_pos hk'_lt hR_tau_card hreg

end EmbeddingLemma

section MainTheorem

private lemma exists_choice_sum_eq_of_cauchy_davenport
    {J : Type*} [Fintype J] {p : ℕ} (hp : p.Prime)
    (a b : J → ZMod p)
    (hdiff : p ≤ #(Finset.univ.filter fun v : J ↦ a v ≠ b v))
    (target : ZMod p) :
    ∃ pick : J → Bool, (∑ v : J, if pick v then a v else b v) = target := by
  classical
  let A : J → Finset (ZMod p) := fun v ↦ {a v, b v}
  have hA_ne : ∀ v ∈ (Finset.univ : Finset J), (A v).Nonempty := fun v _ ↦ ⟨a v, by simp [A]⟩
  have hJ_ne : (Finset.univ : Finset J).Nonempty := by
    have hpos : 0 < #(Finset.univ.filter fun v : J ↦ a v ≠ b v) := lt_of_lt_of_le hp.pos hdiff
    obtain ⟨v, _⟩ := Finset.card_pos.mp hpos
    exact ⟨v, Finset.mem_univ v⟩
  have hsum_ge : p ≤ 1 + ∑ v ∈ (Finset.univ : Finset J), (#(A v) - 1) := by
    let D : Finset J := Finset.univ.filter fun v : J ↦ a v ≠ b v
    have hD_ge : p ≤ #D := hdiff
    have hterm : ∀ v ∈ D, 1 ≤ #(A v) - 1 := by
      intro v hv
      have hne : a v ≠ b v := (Finset.mem_filter.mp hv).2
      have hcard : #(A v) = 2 := Finset.card_pair hne
      omega
    have hle : #D ≤ ∑ v ∈ (Finset.univ : Finset J), (#(A v) - 1) := calc
      #D = ∑ _v ∈ D, 1 := by simp
      _ ≤ ∑ v ∈ D, (#(A v) - 1) := Finset.sum_le_sum hterm
      _ ≤ ∑ v ∈ (Finset.univ : Finset J), (#(A v) - 1) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ D)
    omega
  have hmem : target ∈ ∑ v ∈ (Finset.univ : Finset J), A v :=
    ZMod.forall_mem_sum_of_cauchy_davenport hp hJ_ne A hA_ne hsum_ge target
  obtain ⟨g, hg_mem, hg_sum⟩ := (ZMod.mem_finset_sum_iff A target).mp hmem
  refine ⟨fun v ↦ decide (g v = a v), ?_⟩
  rw [← hg_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hgv : g v = a v ∨ g v = b v := by
    simpa [A] using hg_mem v (Finset.mem_univ v)
  by_cases hga : g v = a v
  · simp [hga]
  · have hgb : g v = b v := hgv.resolve_left hga
    simp [hga, hgb.symm]

private lemma sum_edgeSet_split_indep
    {V R Γ : Type*} [Fintype V] [DecidableEq V] [DecidableEq R] [AddCommGroup Γ]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    {J : Finset V} (hJ_ind : G.IsIndepSet (J : Set V))
    (c : TopEdgeLabeling R Γ)
    (f : {u : V // u ∉ J} ↪ R) (w : J → R)
    (F : V ↪ R)
    (hF_notJ : ∀ u : {u : V // u ∉ J}, F u.1 = f u)
    (hF_J : ∀ v : J, F v.1 = w v) :
    (∑ e : G.edgeSet,
      c (Hom.mapEdgeSet (⟨F, fun h ↦ F.injective.ne (G.ne_of_adj h)⟩ :
        G →g (⊤ : SimpleGraph R)) e)) =
    (∑ v : J, starColorSum c (w v) (neighborImage G J f v.1)) +
    (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ v ∈ J, v ∉ (e.1 : Sym2 V)),
      c (Hom.mapEdgeSet (⟨F, fun h ↦ F.injective.ne (G.ne_of_adj h)⟩ :
        G →g (⊤ : SimpleGraph R)) e)) := by
  classical
  let E_out : Finset G.edgeSet :=
    Finset.univ.filter fun e : G.edgeSet ↦ ∀ v ∈ J, v ∉ (e.1 : Sym2 V)
  let E_in : Finset G.edgeSet :=
    Finset.univ.filter fun e : G.edgeSet ↦ ¬ (∀ v ∈ J, v ∉ (e.1 : Sym2 V))
  let val : G.edgeSet → Γ := fun e ↦
    c (Hom.mapEdgeSet (⟨F, fun h ↦ F.injective.ne (G.ne_of_adj h)⟩ :
      G →g (⊤ : SimpleGraph R)) e)
  have hsplit : ∑ e : G.edgeSet, val e = (∑ e ∈ E_in, val e) + (∑ e ∈ E_out, val e) := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G.edgeSet)
      (fun e : G.edgeSet ↦ ∀ v ∈ J, v ∉ (e.1 : Sym2 V)) val
    rw [add_comm] at h
    exact h.symm
  rw [hsplit]
  congr 1
  let S : J → Finset G.edgeSet := fun v ↦
    Finset.univ.filter fun e : G.edgeSet ↦ v.1 ∈ (e.1 : Sym2 V)
  have hdisj : ((Finset.univ : Finset J) : Set J).PairwiseDisjoint S := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨e, he⟩ hv₁ hv₂
    have hm₁ : v₁.1 ∈ e := (Finset.mem_filter.mp hv₁).2
    have hm₂ : v₂.1 ∈ e := (Finset.mem_filter.mp hv₂).2
    have hval_ne : v₁.1 ≠ v₂.1 := fun h ↦ hne (Subtype.ext h)
    have heq : e = s(v₁.1, v₂.1) := (Sym2.mem_and_mem_iff hval_ne).mp ⟨hm₁, hm₂⟩
    have hadj : G.Adj v₁.1 v₂.1 := by simpa [heq] using he
    exact G.isIndepSet_iff.mp hJ_ind v₁.2 v₂.2 hval_ne hadj
  have hcov : (Finset.univ : Finset J).disjiUnion S hdisj = E_in := by
    ext ⟨e, he⟩
    simp only [Finset.mem_disjiUnion, Finset.mem_univ, true_and, S, E_in, Finset.mem_filter,
      not_forall, not_not]
    constructor
    · rintro ⟨v, hv⟩; exact ⟨v.1, v.2, hv⟩
    · rintro ⟨v, hvJ, hve⟩; exact ⟨⟨v, hvJ⟩, hve⟩
  rw [← hcov, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [starColorSum_neighborImage]
  symm
  refine Finset.sum_bij (fun (u : {u : V // u ∉ J}) (hu : u ∈ Finset.univ.filter
      fun u : {u : V // u ∉ J} ↦ G.Adj v.1 u.1) ↦
      (⟨s(v.1, u.1), (Finset.mem_filter.mp hu).2⟩ : G.edgeSet)) ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left v.1 u.1⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    have hsym : s(v.1, u₁.1) = s(v.1, u₂.1) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h2
    · exact (u₂.2 (h1 ▸ v.2)).elim
  · intro ⟨e, he⟩ heS
    have hve : v.1 ∈ e := (Finset.mem_filter.mp heS).2
    have hspec : s(v.1, Sym2.Mem.other hve) = e := Sym2.other_spec hve
    have hadj : G.Adj v.1 (Sym2.Mem.other hve) := G.mem_edgeSet.mp (hspec.symm ▸ he)
    have hnotJ : Sym2.Mem.other hve ∉ J := fun hmemJ ↦
      G.isIndepSet_iff.mp hJ_ind v.2 hmemJ (G.ne_of_adj hadj) hadj
    refine ⟨⟨Sym2.Mem.other hve, hnotJ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
    exact Subtype.ext hspec
  · intro u hu
    have hadj : G.Adj v.1 u.1 := (Finset.mem_filter.mp hu).2
    have hneR : F v.1 ≠ F u.1 := F.injective.ne (G.ne_of_adj hadj)
    symm
    calc val ⟨s(v.1, u.1), hadj⟩
        = c.get (F v.1) (F u.1) hneR :=
          topEdgeLabeling_apply_mapEdgeSet c F v.1 u.1 hadj
      _ = edgeColor c (F v.1) (F u.1) := (edgeColor_eq_get c hneR).symm
      _ = edgeColor c (w v) (f u) := by rw [hF_J v, hF_notJ u]

private lemma sum_out_edges_eq_base
    {V R Γ : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid Γ]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {J : Finset V} (c : TopEdgeLabeling R Γ)
    (f : {u : V // u ∉ J} ↪ R) (F₁ F₂ : V ↪ R)
    (hF₁ : ∀ u : {u : V // u ∉ J}, F₁ u.1 = f u)
    (hF₂ : ∀ u : {u : V // u ∉ J}, F₂ u.1 = f u) :
    (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ v ∈ J, v ∉ (e.1 : Sym2 V)),
      c (Hom.mapEdgeSet (⟨F₁, fun h ↦ F₁.injective.ne (G.ne_of_adj h)⟩ :
        G →g (⊤ : SimpleGraph R)) e)) =
    (∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ∀ v ∈ J, v ∉ (e.1 : Sym2 V)),
      c (Hom.mapEdgeSet (⟨F₂, fun h ↦ F₂.injective.ne (G.ne_of_adj h)⟩ :
        G →g (⊤ : SimpleGraph R)) e)) := by
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hout : ∀ v ∈ J, v ∉ (e.1 : Sym2 V) := (Finset.mem_filter.mp he).2
  rcases e with ⟨e', he'⟩
  induction e' using Sym2.inductionOn with | hf x y =>
  have hx : x ∉ J := fun hxJ ↦ hout x hxJ (Sym2.mem_mk_left x y)
  have hy : y ∉ J := fun hyJ ↦ hout y hyJ (Sym2.mem_mk_right x y)
  have hFx : F₁ x = F₂ x := (hF₁ ⟨x, hx⟩).trans (hF₂ ⟨x, hx⟩).symm
  have hFy : F₁ y = F₂ y := (hF₁ ⟨y, hy⟩).trans (hF₂ ⟨y, hy⟩).symm
  congr 1
  ext
  simp [Hom.mapEdgeSet_coe, hFx, hFy]

/-- **Host-general main theorem**: if `G` is a `d`-degenerate finite graph with `m = #G.edgeFinset`
edges, `p` is a prime dividing `m` with `2 * d < p` and `2 * p * d * (d + 1)^2 ≤ m`, and `R` is a
finite host with `Fintype.card V + (3 + 3 * d) * p ≤ Fintype.card R`, then `G` is zero-sum Ramsey
in `R` over `ZMod p`. -/
theorem isZeroSumRamsey_of_isDegenerate
    {V R : Type*} [Fintype V] [Fintype R]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {d p : ℕ} (hG : G.IsDegenerate d) (hp : p.Prime)
    (hm : 2 * p * d * (d + 1) ^ 2 ≤ #G.edgeFinset)
    (hdvd : p ∣ #G.edgeFinset) (h2d : 2 * d < p)
    (hR : Fintype.card V + (3 + 3 * d) * p ≤ Fintype.card R) :
    G.IsZeroSumRamsey R (ZMod p) := by
  classical
  rw [SimpleGraph.isZeroSumRamsey_iff]
  intro c
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hbot : G = ⊥ := (SimpleGraph.isDegenerate_zero_iff_eq_bot).mp hG
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (by omega : Fintype.card V ≤ Fintype.card R)
    exact ⟨f, SimpleGraph.isZeroSumEmbedding_of_eq_bot hbot c f⟩
  · have hcard_inst : #(@SimpleGraph.edgeFinset V G G.fintypeEdgeSet) = #G.edgeFinset := by
      have h1 := @SimpleGraph.card_edgeSet V G G.fintypeEdgeSet
      have h2 := @SimpleGraph.card_edgeSet V G ‹Fintype G.edgeSet›
      rw [← h1, ← h2]
      exact @Fintype.card_congr _ _ G.fintypeEdgeSet ‹Fintype G.edgeSet› (Equiv.refl _)
    have hm' : 2 * p * d * (d + 1) ^ 2 ≤ #(@SimpleGraph.edgeFinset V G G.fintypeEdgeSet) :=
      hcard_inst.symm ▸ hm
    obtain ⟨J₀, hJ₀_ind, hJ₀_card, hJ₀_deg⟩ := exists_isIndepSet_degree_le_of_isDegenerate hG
    have h2p_le : 2 * p ≤ #J₀ := by
      have hden_pos : 0 < d * (d + 1) ^ 2 := by positivity
      have hmul : (2 * p) * (d * (d + 1) ^ 2) ≤ #J₀ * (d * (d + 1) ^ 2) := by
        calc (2 * p) * (d * (d + 1) ^ 2)
            = 2 * p * d * (d + 1) ^ 2 := by ring
          _ ≤ #(@SimpleGraph.edgeFinset V G G.fintypeEdgeSet) := hm'
          _ ≤ d * (d + 1) ^ 2 * #J₀ := hJ₀_card
          _ = #J₀ * (d * (d + 1) ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_right hmul hden_pos
    obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq h2p_le
    have hJ_ind : G.IsIndepSet (J : Set V) := hJ₀_ind.mono (Finset.coe_subset.mpr hJ_sub)
    have hJ_deg : ∀ v ∈ J, 1 ≤ G.degree v ∧ G.degree v ≤ 2 * d := fun v hv ↦ hJ₀_deg v (hJ_sub hv)
    rcases embedding_lemma hG hp h2d hm' hJ_ind hJ_card hJ_deg hR c with
      ⟨g, ⟨φ⟩⟩ | ⟨f, h, h', hdisj, hcross, hdiff⟩
    · refine ⟨φ.toEmbedding, φ.isZeroSumEmbedding_of_labelGraph ?_⟩
      have hcard_eq : Fintype.card G.edgeSet = #G.edgeFinset := SimpleGraph.card_edgeSet
      rw [hcard_eq, nsmul_eq_mul]
      have hz : (#G.edgeFinset : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff #G.edgeFinset p).mpr hdvd
      rw [hz, zero_mul]
    · let F₀_fun : V → R := fun v ↦
        if hv : v ∈ J then h ⟨v, hv⟩ else f ⟨v, hv⟩
      have hF₀_inj : Function.Injective F₀_fun := by
        intro u v huv
        dsimp only [F₀_fun] at huv
        by_cases hu : u ∈ J <;> by_cases hv : v ∈ J
        · simp only [hu, hv, ↓reduceDIte] at huv
          exact congrArg Subtype.val (h.injective huv)
        · simp only [hu, hv, ↓reduceDIte] at huv
          exact ((hdisj ⟨v, hv⟩ ⟨u, hu⟩).1 huv.symm).elim
        · simp only [hu, hv, ↓reduceDIte] at huv
          exact ((hdisj ⟨u, hu⟩ ⟨v, hv⟩).1 huv).elim
        · simp only [hu, hv, ↓reduceDIte] at huv
          exact congrArg Subtype.val (f.injective huv)
      let F₀ : V ↪ R := ⟨F₀_fun, hF₀_inj⟩
      let E_out : Finset G.edgeSet :=
        Finset.univ.filter fun e : G.edgeSet ↦ ∀ v ∈ J, v ∉ (e.1 : Sym2 V)
      let outSum : ZMod p :=
        ∑ e ∈ E_out,
          c (Hom.mapEdgeSet (⟨F₀, fun h ↦ F₀.injective.ne (G.ne_of_adj h)⟩ :
            G →g (⊤ : SimpleGraph R)) e)
      obtain ⟨pick, hpick⟩ := exists_choice_sum_eq_of_cauchy_davenport hp
        (fun v : J ↦ starColorSum c (h v) (neighborImage G J f v.1))
        (fun v : J ↦ starColorSum c (h' v) (neighborImage G J f v.1))
        hdiff (-outSum)
      let w : J → R := fun v ↦ if pick v then h v else h' v
      have hw_inj : Function.Injective w := by
        intro v₁ v₂ hEq
        dsimp only [w] at hEq
        by_cases h1 : pick v₁ <;> by_cases h2 : pick v₂
        · simp only [h1, h2, ↓reduceIte] at hEq
          exact h.injective hEq
        · simp only [h1, h2, ↓reduceIte] at hEq
          by_contra hne
          exact hcross v₁ v₂ hne hEq
        · simp only [h1, h2, ↓reduceIte] at hEq
          by_contra hne
          exact hcross v₂ v₁ (Ne.symm hne) hEq.symm
        · simp only [h1, h2] at hEq
          exact h'.injective hEq
      let F_fun : V → R := fun v ↦ if hv : v ∈ J then w ⟨v, hv⟩ else f ⟨v, hv⟩
      have hF_inj : Function.Injective F_fun := by
        intro u v huv
        dsimp only [F_fun] at huv
        by_cases hu : u ∈ J <;> by_cases hv : v ∈ J
        · simp only [hu, hv, ↓reduceDIte] at huv
          exact congrArg Subtype.val (hw_inj huv)
        · simp only [hu, hv, ↓reduceDIte] at huv
          dsimp only [w] at huv
          split_ifs at huv
          · exact ((hdisj ⟨v, hv⟩ ⟨u, hu⟩).1 huv.symm).elim
          · exact ((hdisj ⟨v, hv⟩ ⟨u, hu⟩).2 huv.symm).elim
        · simp only [hu, hv, ↓reduceDIte] at huv
          dsimp only [w] at huv
          split_ifs at huv
          · exact ((hdisj ⟨u, hu⟩ ⟨v, hv⟩).1 huv).elim
          · exact ((hdisj ⟨u, hu⟩ ⟨v, hv⟩).2 huv).elim
        · simp only [hu, hv, ↓reduceDIte] at huv
          exact congrArg Subtype.val (f.injective huv)
      let F : V ↪ R := ⟨F_fun, hF_inj⟩
      refine ⟨F, ?_⟩
      rw [SimpleGraph.isZeroSumEmbedding_iff]
      have hF_notJ : ∀ u : {u : V // u ∉ J}, F u.1 = f u := fun u ↦ by
        simp [F, F_fun, u.2]
      have hF_J : ∀ v : J, F v.1 = w v := fun v ↦ by
        simp [F, F_fun, v.2]
      have hF₀_notJ : ∀ u : {u : V // u ∉ J}, F₀ u.1 = f u := fun u ↦ by
        simp [F₀, F₀_fun, u.2]
      rw [sum_edgeSet_split_indep hJ_ind c f w F hF_notJ hF_J]
      have hout_eq :
          (∑ e ∈ E_out,
            c (Hom.mapEdgeSet (⟨F, fun h ↦ F.injective.ne (G.ne_of_adj h)⟩ :
              G →g (⊤ : SimpleGraph R)) e)) = outSum :=
        sum_out_edges_eq_base c f F F₀ hF_notJ hF₀_notJ
      rw [hout_eq]
      have hstar_eq :
          (∑ v : J, starColorSum c (w v) (neighborImage G J f v.1)) = -outSum := by
        rw [← hpick]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [w]
        split_ifs <;> rfl
      rw [hstar_eq, neg_add_cancel]

/-- **Main theorem (multiplicative form)**: if `G` is a `d`-degenerate finite graph on `n` vertices
and `m = #G.edgeFinset` edges, and `p` is a prime dividing `m` with `2 * d < p` and
`2 * p * d * (d + 1)^2 ≤ m`, then `G.zeroSumRamseyNumber (ZMod p) ≤ n + (3 + 3 * d) * p`. -/
theorem zeroSumRamseyNumber_le_of_isDegenerate
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {d p : ℕ} (hG : G.IsDegenerate d) (hp : p.Prime)
    (hm : 2 * p * d * (d + 1) ^ 2 ≤ #G.edgeFinset)
    (hdvd : p ∣ #G.edgeFinset) (h2d : 2 * d < p) :
    G.zeroSumRamseyNumber (ZMod p) ≤ Fintype.card V + (3 + 3 * d) * p := by
  have hzr : G.IsZeroSumRamsey (Fin (Fintype.card V + (3 + 3 * d) * p)) (ZMod p) :=
    isZeroSumRamsey_of_isDegenerate hG hp hm hdvd h2d (by simp)
  have hne : {l : ℕ | G.IsZeroSumRamsey (Fin l) (ZMod p)}.Nonempty :=
    ⟨Fintype.card V + (3 + 3 * d) * p, hzr⟩
  exact (SimpleGraph.zeroSumRamseyNumber_le_iff hne).mpr hzr

/-- **Main theorem (rational division form)**: if `G` is a `d`-degenerate finite graph (`1 ≤ d`)
on `n` vertices and `m = #G.edgeFinset` edges, and `p` is a prime dividing `m` with `2 * d < p`
and `(p : ℚ) ≤ (m : ℚ) / (2 * d * (d + 1)^2)`, then
`G.zeroSumRamseyNumber (ZMod p) ≤ n + (3 + 3 * d) * p`. -/
theorem zeroSumRamseyNumber_le_of_isDegenerate_rat
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet]
    {d p : ℕ} (hG : G.IsDegenerate d) (hd : 1 ≤ d) (hp : p.Prime)
    (hm : (p : ℚ) ≤ (#G.edgeFinset : ℚ) / (2 * d * (d + 1) ^ 2))
    (hdvd : p ∣ #G.edgeFinset) (h2d : 2 * d < p) :
    G.zeroSumRamseyNumber (ZMod p) ≤ Fintype.card V + (3 + 3 * d) * p := by
  have hden_pos : (0 : ℚ) < 2 * (d : ℚ) * ((d : ℚ) + 1) ^ 2 := by positivity
  have hq : (p : ℚ) * (2 * (d : ℚ) * ((d : ℚ) + 1) ^ 2) ≤ (#G.edgeFinset : ℚ) :=
    (le_div_iff₀ hden_pos).mp hm
  have hm_nat : 2 * p * d * (d + 1) ^ 2 ≤ #G.edgeFinset := by
    have hq' : ((2 * p * d * (d + 1) ^ 2 : ℕ) : ℚ) ≤ (#G.edgeFinset : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq'
  exact zeroSumRamseyNumber_le_of_isDegenerate hG hp hm_nat hdvd h2d

end MainTheorem

section Witness

private lemma card_edgeFinset_pathGraph (k : ℕ) : #(pathGraph (k + 1)).edgeFinset = k := by
  classical
  let φ : Fin k → Sym2 (Fin (k + 1)) := fun i ↦ s(i.castSucc, i.succ)
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by simpa [Fin.ext_iff] using h1)
    · have h1' : i.val = j.val + 1 := by simpa [Fin.ext_iff] using h1
      have h2' : i.val + 1 = j.val := by simpa [Fin.ext_iff] using h2
      omega
  have himg : (pathGraph (k + 1)).edgeFinset = Finset.univ.image φ := by
    ext e
    induction e using Sym2.inductionOn with | hf x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
      Finset.mem_image, Finset.mem_univ, true_and, φ]
    constructor
    · rintro (h | h)
      · refine ⟨⟨x.val, by omega⟩, ?_⟩
        refine congrArg₂ (fun a b ↦ s(a, b)) (Fin.ext (by simp)) (Fin.ext (by simp; omega))
      · refine ⟨⟨y.val, by omega⟩, ?_⟩
        rw [Sym2.eq_swap]
        refine congrArg₂ (fun a b ↦ s(a, b)) (Fin.ext (by simp; omega)) (Fin.ext (by simp))
    · rintro ⟨i, hi⟩
      rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have h1' : i.val = x.val := by simpa [Fin.ext_iff] using h1
        have h2' : i.val + 1 = y.val := by simpa [Fin.ext_iff] using h2
        omega
      · right
        have h1' : i.val = y.val := by simpa [Fin.ext_iff] using h1
        have h2' : i.val + 1 = x.val := by simpa [Fin.ext_iff] using h2
        omega
  rw [himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]

/-- Intended-domain joint non-vacuity witness for `zeroSumRamseyNumber_le_of_isDegenerate` on the
non-degenerate `1`-degenerate path graph `pathGraph 25` (`n = 25`, `m = 24`, `d = 1`, `p = 3`),
yielding `(pathGraph 25).zeroSumRamseyNumber (ZMod 3) ≤ 43`. -/
theorem main_theorem_witness_pathGraph_25 :
    (pathGraph 25).IsDegenerate 1 ∧
    Nat.Prime 3 ∧
    2 * 3 * 1 * (1 + 1) ^ 2 ≤ #(pathGraph 25).edgeFinset ∧
    3 ∣ #(pathGraph 25).edgeFinset ∧
    2 * 1 < 3 ∧
    (pathGraph 25).zeroSumRamseyNumber (ZMod 3) ≤ 43 := by
  have hdeg : (pathGraph 25).IsDegenerate 1 :=
    (SimpleGraph.isAcyclic_pathGraph 25).isDegenerate_one
  have hp : Nat.Prime 3 := by decide
  have hedge : #(pathGraph 25).edgeFinset = 24 := card_edgeFinset_pathGraph 24
  have hm : 2 * 3 * 1 * (1 + 1) ^ 2 ≤ #(pathGraph 25).edgeFinset := by omega
  have hdvd : 3 ∣ #(pathGraph 25).edgeFinset := by rw [hedge]; decide
  have h2d : 2 * 1 < 3 := by decide
  refine ⟨hdeg, hp, hm, hdvd, h2d, ?_⟩
  have hbound := zeroSumRamseyNumber_le_of_isDegenerate hdeg hp hm hdvd h2d
  simpa using hbound

end Witness

end Papers.arxiv_2604_10864
