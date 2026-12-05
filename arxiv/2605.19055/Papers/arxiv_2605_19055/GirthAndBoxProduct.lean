module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, "Super-linear Lower Bounds for CSP
   Non-Redundancy via Shrinking Instances", arXiv:2605.19055 (v2),
   https://arxiv.org/abs/2605.19055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2605_19055.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Sort
import Mathlib.NumberTheory.Bertrand

/-!
# Girth-6 Bipartite Graphs, Box Products, and Shrinking Instances

Formalization of Section 4.1 and Appendix B of Joshua Brakensiek, Venkatesan Guruswami,
Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, *"Super-linear Lower Bounds for CSP
Non-Redundancy via Shrinking Instances"* (`arXiv:2605.19055v2`).

## Main declarations

- `c6Pred`, `c6StarPred`: the binary $6$-cycle predicate $C_6 \subseteq \{0, 1, 2\}^2$ and
  $C_6^* = C_6 \setminus \{(0, 0)\}$.
- `bipartiteToPartite`, `mem_bipartiteToPartite_edges`, `card_bipartiteToPartite_edges`,
  `card_proj_bipartiteToPartite_le`, `six_le_egirth_iff_no_four_cycle`,
  `six_le_egirth_iff_isCondNonRedundant`: finite-edge-set bipartite graphs (`_root_.BipartiteGraph`
  from `PaperLib`) and equivalence between $(C_6^* \mid C_6)$ conditional non-redundancy and
  girth $\ge 6$.
- `affinePlaneBipartite`, `affinePlaneBipartite_edgeSet_finite`, `affinePlaneBipartite_adj`,
  `card_affinePlaneBipartite_edges`, `six_le_egirth_affinePlaneBipartite`,
  `condNrd_c6Star_lower_bound`: affine-plane incidence bipartite graph over $\mathbb{F}_p$
  ($p^3$ edges on $2p^2$ vertices, girth $\ge 6$) and the $\Omega(n^{3/2})$ lower bound on
  $\mathrm{NRD}(C_6^* \mid C_6, n)$.
- `boxSup`, `boxPred`, `boxTuple`, `PartiteHypergraph.boxProd`, `IsCondNonRedundant.boxProd`:
  the box product $(P_1 \mid Q_1) \boxtimes (P_2 \mid Q_2)$ of predicates and partite hypergraphs.
- `r1Pred`, `s1Pred`, `exists_shrinking_r1_s1_raw`, `r2Pred`, `s2Pred`,
  `exists_shrinking_r2_s2_raw`, `erratum_diagPartite_r1_s1_one_shrinking`,
  `erratum_diagPartite_r2_s2_one_shrinking`: shrinking instances for
  $R_1 \mid S_1 = (C_6^* \mid C_6) \boxtimes (\{1, 2\} \mid \{0, 1, 2\})$ and
  $R_2 \mid S_2 = (C_6^* \mid C_6) \boxtimes (C_6^* \mid C_6)$ with shrinkage $\Omega(m^{1/4})$
  and $\Omega(m^{1/6})$, plus diagonal-matching witnesses at $\lambda = 1$.
- `nrd_boxProd_orPred_theta`: $\mathrm{NRD}(R, n) = \Theta_r(\mathrm{NRD}(P \mid Q, n) \cdot n^r)$
  for $R \mid S = (P \mid Q) \boxtimes (\mathrm{OR}_r \mid \{0, 1\}^r)$.

## Source correspondence

- `\label{prop:girth-6}` (Section 4.1): `bipartiteToPartite`, `six_le_egirth_iff_no_four_cycle`,
  `six_le_egirth_iff_isCondNonRedundant`
- Erdős (1964) girth-$6$ bound (Section 4.1): `affinePlaneBipartite`, `condNrd_c6Star_lower_bound`
- `\label{def:box-product}` (Section 4.1): `boxSup`, `boxPred`, `PartiteHypergraph.boxProd`,
  `IsCondNonRedundant.boxProd`
- `\label{lem:R1S1}`, `\label{lem:R2S2}` (Section 4.1): `r1Pred`, `s1Pred`,
  `exists_shrinking_r1_s1_raw`, `r2Pred`, `s2Pred`, `exists_shrinking_r2_s2_raw`
- `\label{app:conditional}` (Appendix B): `nrd_boxProd_orPred_theta`

## Formalization notes

1. **Lemmas 4.4 and 4.5 (`\label{lem:R1S1}`, `\label{lem:R2S2}`, `ipec26-full.tex:821-848`,
   `arXiv:2605.19055v2`)**:
   The statements write "$O(m^{1/4})$-shrinking" and "$O(m^{1/6})$-shrinking" (and the proofs
   write "$O(|E|^{-1/4})$-shrinking" at line 834 and "$O(|E|^{-1/6})$-shrinking" at line 847,
   with line 845 printing $\mathrm{CSP}(R_1 \mid S_1)$ for $\mathrm{CSP}(R_2 \mid S_2)$). Under
   Definition 3.1 (`\label{def:shrink}`), $\lambda \ge 1$ and $|\pi_I E| \le |E| / \lambda$, so
   the intended shrinking factors are lower bounds $\lambda = \Omega(m^{1/4})$ and
   $\lambda = \Omega(m^{1/6})$, formalized in `exists_shrinking_r1_s1_raw` and
   `exists_shrinking_r2_s2_raw`.
-/

public section

universe u

namespace Papers.arxiv_2605_19055

/-! ### The 6-Cycle Predicates `C₆` and `C₆*` -/

/-- The binary `6`-cycle predicate `{(0,0), (0,1), (1,0), (1,2), (2,1), (2,2)} ⊆ {0, 1, 2}^2`. -/
@[expose] def c6Pred : Set (Fin 2 → Fin 3) :=
  {![0, 0], ![0, 1], ![1, 0], ![1, 2], ![2, 1], ![2, 2]}

/-- Definitional unfolding of `c6Pred`. -/
theorem c6Pred_def :
    c6Pred = ({![0, 0], ![0, 1], ![1, 0], ![1, 2], ![2, 1], ![2, 2]} : Set (Fin 2 → Fin 3)) := rfl

/-- Membership characterization for `c6Pred`. -/
@[simp]
theorem mem_c6Pred_iff {x : Fin 2 → Fin 3} :
    x ∈ c6Pred ↔
      x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 2] ∨ x = ![2, 1] ∨ x = ![2, 2] := by
  simp [c6Pred_def]

/-- The punctured `6`-cycle predicate `C₆* = C₆ \ {(0, 0)}`. -/
@[expose] def c6StarPred : Set (Fin 2 → Fin 3) := c6Pred \ {![0, 0]}

/-- Definitional unfolding of `c6StarPred`. -/
theorem c6StarPred_def : c6StarPred = c6Pred \ {![0, 0]} := rfl

/-- Membership characterization for `c6StarPred`. -/
@[simp]
theorem mem_c6StarPred_iff {x : Fin 2 → Fin 3} :
    x ∈ c6StarPred ↔
      x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 2] ∨ x = ![2, 1] ∨ x = ![2, 2] := by
  have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [c6StarPred_def, Set.mem_sdiff, mem_c6Pred_iff, Set.mem_singleton_iff, hx]
  generalize x 0 = a, x 1 = b
  fin_cases a <;> fin_cases b <;> decide

/-- `c6StarPred` is contained in `c6Pred`. -/
theorem c6StarPred_subset_c6Pred : c6StarPred ⊆ c6Pred := Set.sdiff_subset

/-- `c6StarPred` is strictly contained in `c6Pred`. -/
theorem c6StarPred_ssubset_c6Pred : c6StarPred ⊂ c6Pred := by
  refine ⟨c6StarPred_subset_c6Pred, fun h ↦ ?_⟩
  have h00 : (![0, 0] : Fin 2 → Fin 3) ∈ c6StarPred := h (by rw [mem_c6Pred_iff]; decide)
  rw [mem_c6StarPred_iff] at h00
  revert h00
  decide

private lemma eq_one_of_zero_left_mem_c6StarPred {a b : Fin 3}
    (ha : a = 0) (h : ![a, b] ∈ c6StarPred) : b = 1 := by
  subst ha; rw [mem_c6StarPred_iff] at h
  fin_cases b <;> first | rfl | exact absurd h (by decide)

private lemma eq_one_of_zero_right_mem_c6StarPred {a b : Fin 3}
    (hb : b = 0) (h : ![a, b] ∈ c6StarPred) : a = 1 := by
  subst hb; rw [mem_c6StarPred_iff] at h
  fin_cases a <;> first | rfl | exact absurd h (by decide)

private lemma not_one_one_mem_c6StarPred : (![1, 1] : Fin 2 → Fin 3) ∉ c6StarPred := by
  rw [mem_c6StarPred_iff]; decide

/-! ### Bipartite Graphs and Girth-6 Characterization -/

/-- Converts a `BipartiteGraph V₁ V₂` with finite edge set into a `2`-partite hypergraph with
parts `V₁` and `V₂`. -/
@[expose] noncomputable def bipartiteToPartite {V₁ V₂ : Type u}
    (G : BipartiteGraph V₁ V₂) (hG : G.edgeSet.Finite) :
    PartiteHypergraph (Fin 2) (Fin.cases V₁ (fun _ ↦ V₂)) := by
  classical exact { edges := hG.toFinset.image (fun e ↦ Fin.cases e.1 (fun _ ↦ e.2)) }

private lemma bipartite_tuple_injective {V₁ V₂ : Type u} :
    Function.Injective (fun e : V₁ × V₂ ↦ (Fin.cases e.1 (fun _ ↦ e.2) :
      (i : Fin 2) → Fin.cases V₁ (fun _ ↦ V₂) i)) := fun _ _ h ↦
  Prod.ext (congr_fun h 0) (congr_fun h 1)

/-- Characterization of edge membership in `bipartiteToPartite`. -/
@[simp] theorem mem_bipartiteToPartite_edges {V₁ V₂ : Type u}
    (G : BipartiteGraph V₁ V₂) (hG : G.edgeSet.Finite)
    (t : (i : Fin 2) → Fin.cases V₁ (fun _ ↦ V₂) i) :
    t ∈ (bipartiteToPartite G hG).edges ↔ G.Adj (t 0) (t 1) := by
  classical
  unfold bipartiteToPartite; rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, het⟩
    have he' : G.Adj e.1 e.2 := hG.mem_toFinset.mp he
    rwa [← (congr_fun het 0 : e.1 = t 0), ← (congr_fun het 1 : e.2 = t 1)]
  · intro ht
    exact ⟨(t 0, t 1), hG.mem_toFinset.mpr ht, funext fun i ↦ by fin_cases i <;> rfl⟩

/-- `bipartiteToPartite` preserves the number of edges. -/
@[simp] theorem card_bipartiteToPartite_edges {V₁ V₂ : Type u}
    (G : BipartiteGraph V₁ V₂) (hG : G.edgeSet.Finite) :
    (bipartiteToPartite G hG).edges.card = hG.toFinset.card := by
  classical
  unfold bipartiteToPartite
  exact Finset.card_image_of_injective _ bipartite_tuple_injective

@[instance_reducible]
private def fintypeFinCases {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂] :
    ∀ i : Fin 2, Fintype (Fin.cases V₁ (fun _ ↦ V₂) i)
  | ⟨0, _⟩ => inferInstanceAs (Fintype V₁)
  | ⟨1, _⟩ => inferInstanceAs (Fintype V₂)

/-- Every proper coordinate projection of `bipartiteToPartite G hG` has at most
`max (Fintype.card V₁) (Fintype.card V₂)` edges. -/
theorem card_proj_bipartiteToPartite_le {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    (G : BipartiteGraph V₁ V₂) (hG : G.edgeSet.Finite)
    {I : Finset (Fin 2)} (hI : I ≠ Finset.univ) :
    ((bipartiteToPartite G hG).proj I).edges.card ≤
      max (Fintype.card V₁) (Fintype.card V₂) := by
  classical
  let _ := fintypeFinCases (V₁ := V₁) (V₂ := V₂)
  rcases hG.toFinset.eq_empty_or_nonempty with hemp | ⟨⟨u₀, v₀⟩, _⟩
  · have hcard0 : (bipartiteToPartite G hG).edges.card = 0 := by
      rw [card_bipartiteToPartite_edges, hemp, Finset.card_empty]
    exact ((bipartiteToPartite G hG).card_proj_edges_le I).trans (by omega)
  have hk_exists : ∃ k : Fin 2, k ∉ I := by
    by_contra hall; push Not at hall; exact hI (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨k, hk⟩ := hk_exists
  have hbound : ∀ j : Fin 2, j ≠ k →
      ((bipartiteToPartite G hG).proj I).edges.card ≤
        Fintype.card (Fin.cases V₁ (fun _ ↦ V₂) j) := by
    intro j hjk
    by_cases hj : j ∈ I
    · have hinj : Function.Injective
          (fun t : (i : I) → Fin.cases V₁ (fun _ ↦ V₂) i.1 ↦ t ⟨j, hj⟩) :=
        fun t₁ t₂ h ↦ funext fun ⟨idx, hidx⟩ ↦ by
          have hidx_eq : idx = j := by
            by_contra hne
            have hik : idx = k := by
              fin_cases idx <;> fin_cases j <;> fin_cases k <;> simp_all
            exact hk (hik ▸ hidx)
          subst hidx_eq; exact h
      exact (Finset.card_image_of_injective _ hinj).symm.trans_le (Finset.card_le_univ _)
    · have hI_emp : I = ∅ := by
        ext idx; simp only [Finset.notMem_empty, iff_false]
        intro hidx
        have : idx = j ∨ idx = k := by
          fin_cases idx <;> fin_cases j <;> fin_cases k <;> simp_all
        rcases this with rfl | rfl <;> contradiction
      subst hI_emp
      refine (Finset.card_le_one.mpr fun _ _ _ _ ↦ funext fun ⟨_, h⟩ ↦
        False.elim (Finset.notMem_empty _ h)).trans ?_
      exact Fintype.card_pos_iff.mpr
        ⟨(Fin.cases u₀ (fun _ ↦ v₀) : (i : Fin 2) → Fin.cases V₁ (fun _ ↦ V₂) i) j⟩
  fin_cases k
  · exact (hbound 1 (by decide)).trans (le_max_right (Fintype.card V₁) (Fintype.card V₂))
  · exact (hbound 0 (by decide)).trans (le_max_left (Fintype.card V₁) (Fintype.card V₂))

/-- A bipartite graph has extended girth at least `6` iff it contains no `4`-cycle. -/
theorem six_le_egirth_iff_no_four_cycle {V₁ : Type*} {V₂ : Type*}
    (G : BipartiteGraph V₁ V₂) :
    6 ≤ G.toSimpleGraph.egirth ↔
      ∀ (u₁ u₂ : V₁) (v₁ v₂ : V₂),
        G.Adj u₁ v₁ → G.Adj u₁ v₂ → G.Adj u₂ v₁ → G.Adj u₂ v₂ →
        u₁ = u₂ ∨ v₁ = v₂ := by
  constructor
  · intro hg u₁ u₂ v₁ v₂ h11 h12 h21 h22
    by_contra hne; push Not at hne; obtain ⟨hu, hv⟩ := hne
    have ha1 : G.toSimpleGraph.Adj (Sum.inl u₁) (Sum.inr v₁) :=
      (BipartiteGraph.toSimpleGraph_adj_inl_inr G u₁ v₁).mpr h11
    have ha2 : G.toSimpleGraph.Adj (Sum.inr v₁) (Sum.inl u₂) :=
      (BipartiteGraph.toSimpleGraph_adj_inr_inl G v₁ u₂).mpr h21
    have ha3 : G.toSimpleGraph.Adj (Sum.inl u₂) (Sum.inr v₂) :=
      (BipartiteGraph.toSimpleGraph_adj_inl_inr G u₂ v₂).mpr h22
    have ha4 : G.toSimpleGraph.Adj (Sum.inr v₂) (Sum.inl u₁) :=
      (BipartiteGraph.toSimpleGraph_adj_inr_inl G v₂ u₁).mpr h12
    let p : G.toSimpleGraph.Walk (Sum.inr v₁) (Sum.inl u₁) :=
      .cons ha2 (.cons ha3 (.cons ha4 .nil))
    let w : G.toSimpleGraph.Walk (Sum.inl u₁) (Sum.inl u₁) := .cons ha1 p
    have hw_cyc : w.IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      exact ⟨SimpleGraph.Walk.IsPath.mk' (by simp [p, hu.symm, hv]), by simp [p]; tauto⟩
    have hle : G.toSimpleGraph.egirth ≤ 4 := by simpa [w, p] using hw_cyc.egirth_le_length
    exact not_le_of_gt (by decide : (4 : ℕ∞) < 6) (hg.trans hle)
  · intro hno4
    rw [SimpleGraph.le_egirth]
    intro a w hw
    by_contra hlt
    have hw_len : w.length < 6 := ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt)
    match w with
    | .nil => exact hw.ne_nil rfl
    | .cons h1 .nil => simp at h1
    | .cons _ (.cons _ .nil) => have := hw.three_le_length; simp at this
    | .cons (v := b) h1 (.cons (v := c) h2 (.cons h3 .nil)) =>
      cases a <;> cases b <;> cases c <;> simp at h1 h2 h3
    | .cons (v := b) h1 (.cons (v := c) h2 (.cons (v := d) h3 (.cons h4 .nil))) =>
      have hp := ((SimpleGraph.Walk.cons_isCycle_iff _ h1).mp hw).1
      have hnodup := hp.support_nodup
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      rcases hnodup with ⟨⟨_, hbd, _⟩, ⟨_, hca⟩, _, _⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        first
        | (exfalso; simp at h1 h2 h3 h4; done)
        | (rcases hno4 _ _ _ _ h1 h4 h2 h3 with rfl | rfl
           · exact hca rfl
           · exact hbd rfl)
        | (rcases hno4 _ _ _ _ h1 h2 h4 h3 with rfl | rfl
           · exact hbd rfl
           · exact hca rfl)
    | .cons (v := b) h1
        (.cons (v := c) h2 (.cons (v := d) h3 (.cons (v := e) h4 (.cons h5 .nil)))) =>
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp at h1 h2 h3 h4 h5
    | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))) =>
      simp only [SimpleGraph.Walk.length_cons] at hw_len; omega

/-- A bipartite graph `G` with finite edge set is a conditionally non-redundant instance of
`CSP(C₆* | C₆)` iff `G` has extended girth at least `6`. -/
theorem six_le_egirth_iff_isCondNonRedundant {V₁ V₂ : Type u}
    (G : BipartiteGraph V₁ V₂) (hG : G.edgeSet.Finite) :
    6 ≤ G.toSimpleGraph.egirth ↔
      IsCondNonRedundant c6StarPred c6Pred (bipartiteToPartite G hG).toUniform := by
  classical
  rw [six_le_egirth_iff_no_four_cycle, isCondNonRedundant_toUniform_iff]
  constructor
  · intro hno4 e he
    have he₀ : G.Adj (e 0) (e 1) := (mem_bipartiteToPartite_edges G hG e).mp he
    let u₀ : V₁ := e 0
    let v₀ : V₂ := e 1
    let ψ₀ : V₁ → Fin 3 := fun u ↦ if u = u₀ then 0 else if G.Adj u v₀ then 1 else 2
    let ψ₁ : V₂ → Fin 3 := fun v ↦ if v = v₀ then 0 else if G.Adj u₀ v then 1 else 2
    refine ⟨Fin.cases ψ₀ (fun _ ↦ ψ₁), fun e' he' hne ↦ ?_, ?_⟩
    · have he'₀ : G.Adj (e' 0) (e' 1) := (mem_bipartiteToPartite_edges G hG e').mp he'
      let u : V₁ := e' 0
      let v : V₂ := e' 1
      have he'uv : G.Adj u v := he'₀
      have hvec : (fun i : Fin 2 ↦ (Fin.cases ψ₀ (fun _ ↦ ψ₁) :
          (i : Fin 2) → Fin.cases V₁ (fun _ ↦ V₂) i → Fin 3) i (e' i)) = ![ψ₀ u, ψ₁ v] :=
        funext fun i ↦ by fin_cases i <;> rfl
      rw [hvec, mem_c6StarPred_iff]
      by_cases hu : u = u₀
      · have hv : v ≠ v₀ := fun hv ↦ hne (funext fun i ↦ by fin_cases i <;> assumption)
        have h0 : ψ₀ u = 0 := ite_eq_left hu
        have h1 : ψ₁ v = 1 := by dsimp only [ψ₁]; rw [ite_eq_right hv, ite_eq_left (hu ▸ he'uv)]
        rw [h0, h1]; decide
      · by_cases hv : v = v₀
        · have h1 : ψ₀ u = 1 := by dsimp only [ψ₀]; rw [ite_eq_right hu, ite_eq_left (hv ▸ he'uv)]
          have h0 : ψ₁ v = 0 := ite_eq_left hv
          rw [h1, h0]; decide
        · have hψ₀_ne : ψ₀ u ≠ 0 := by dsimp only [ψ₀]; split_ifs <;> decide
          have hψ₁_ne : ψ₁ v ≠ 0 := by dsimp only [ψ₁]; split_ifs <;> decide
          have hnot11 : ¬ (ψ₀ u = 1 ∧ ψ₁ v = 1) := by
            rintro ⟨h1, h2⟩
            have hu_v₀ : G.Adj u v₀ := by
              by_contra h; dsimp only [ψ₀] at h1
              rw [ite_eq_right hu, ite_eq_right h] at h1; cases h1
            have hu₀_v : G.Adj u₀ v := by
              by_contra h; dsimp only [ψ₁] at h2
              rw [ite_eq_right hv, ite_eq_right h] at h2; cases h2
            rcases hno4 u₀ u v₀ v he₀ hu₀_v hu_v₀ he'₀ with h_eq | h_eq
            · exact hu h_eq.symm
            · exact hv h_eq.symm
          generalize ψ₀ u = a, ψ₁ v = b at hψ₀_ne hψ₁_ne hnot11 ⊢
          fin_cases a <;> fin_cases b <;> simp_all
    · have hvec : (fun i : Fin 2 ↦ (Fin.cases ψ₀ (fun _ ↦ ψ₁) :
          (i : Fin 2) → Fin.cases V₁ (fun _ ↦ V₂) i → Fin 3) i (e i)) = ![0, 0] := by
        funext i; fin_cases i
        · change ψ₀ u₀ = 0; simp [ψ₀]
        · change ψ₁ v₀ = 0; simp [ψ₁]
      rw [hvec, Set.mem_sdiff, mem_c6Pred_iff, mem_c6StarPred_iff]
      decide
  · intro hnr u₁ u₂ v₁ v₂ h11 h12 h21 h22
    by_contra hne; push Not at hne; obtain ⟨hu, hv⟩ := hne
    let mkE (u : V₁) (v : V₂) : (i : Fin 2) → Fin.cases V₁ (fun _ ↦ V₂) i :=
      Fin.cases u (fun _ ↦ v)
    obtain ⟨ψ, hother, hself⟩ :=
      hnr (mkE u₁ v₁) ((mem_bipartiteToPartite_edges G hG (mkE u₁ v₁)).mpr h11)
    let φ₀ : V₁ → Fin 3 := ψ 0
    let φ₁ : V₂ → Fin 3 := ψ 1
    have hvec_eq : ∀ (u : V₁) (v : V₂),
        (fun i : Fin 2 ↦ ψ i (mkE u v i)) = ![φ₀ u, φ₁ v] :=
      fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
    rw [hvec_eq u₁ v₁, Set.mem_sdiff, mem_c6Pred_iff, mem_c6StarPred_iff] at hself
    have h00 : (![φ₀ u₁, φ₁ v₁] : Fin 2 → Fin 3) = ![0, 0] := by
      rcases hself.1 with h | h | h | h | h | h
      · exact h
      all_goals exact absurd (by rw [h]; decide) hself.2
    have hu₁_0 : φ₀ u₁ = 0 := congr_fun h00 0
    have hv₁_0 : φ₁ v₁ = 0 := congr_fun h00 1
    have hv₂_1 : φ₁ v₂ = 1 := eq_one_of_zero_left_mem_c6StarPred hu₁_0 <| by
      rw [← hvec_eq u₁ v₂]
      exact hother (mkE u₁ v₂) ((mem_bipartiteToPartite_edges G hG (mkE u₁ v₂)).mpr h12)
        (fun h ↦ hv (congr_fun h 1).symm)
    have hu₂_1 : φ₀ u₂ = 1 := eq_one_of_zero_right_mem_c6StarPred hv₁_0 <| by
      rw [← hvec_eq u₂ v₁]
      exact hother (mkE u₂ v₁) ((mem_bipartiteToPartite_edges G hG (mkE u₂ v₁)).mpr h21)
        (fun h ↦ hu (congr_fun h 0).symm)
    have h22_mem : (![φ₀ u₂, φ₁ v₂] : Fin 2 → Fin 3) ∈ c6StarPred := by
      rw [← hvec_eq u₂ v₂]
      exact hother (mkE u₂ v₂) ((mem_bipartiteToPartite_edges G hG (mkE u₂ v₂)).mpr h22)
        (fun h ↦ hu (congr_fun h 0).symm)
    rw [hu₂_1, hv₂_1] at h22_mem
    exact not_one_one_mem_c6StarPred h22_mem

/-! ### Erdős (1964) Girth-6 Construction and `Ω(n^{3/2})` Lower Bound -/

/-- The point-line incidence bipartite graph of the affine plane over `ZMod p`, connecting
points `(x, y)` to lines `(m, b)` satisfying `y = m * x + b` (empty when `p = 0`). -/
@[expose] def affinePlaneBipartite (p : ℕ) :
    BipartiteGraph (ZMod p × ZMod p) (ZMod p × ZMod p) :=
  if p = 0 then BipartiteGraph.emptyGraph _ _
  else BipartiteGraph.ofAdj (fun u v ↦ u.2 = v.1 * u.1 + v.2)

/-- The edge set of `affinePlaneBipartite p` is finite for every `p : ℕ`. -/
theorem affinePlaneBipartite_edgeSet_finite (p : ℕ) :
    (affinePlaneBipartite p).edgeSet.Finite := by
  by_cases hp : p = 0
  · subst hp
    have heq : (affinePlaneBipartite 0).edgeSet = ∅ := by
      ext ⟨u, v⟩
      simp [affinePlaneBipartite]
    rw [heq]
    exact Set.finite_empty
  · have : NeZero p := ⟨hp⟩
    exact Set.toFinite _

/-- Adjacency characterization for `affinePlaneBipartite p` when `NeZero p`. -/
@[simp]
theorem affinePlaneBipartite_adj (p : ℕ) [NeZero p] (u v : ZMod p × ZMod p) :
    (affinePlaneBipartite p).Adj u v ↔ u.2 = v.1 * u.1 + v.2 := by
  simp [affinePlaneBipartite, NeZero.ne p]

/-- For nonzero `p`, `affinePlaneBipartite p` has `p ^ 3` edges. -/
theorem card_affinePlaneBipartite_edges (p : ℕ) [NeZero p] :
    (affinePlaneBipartite_edgeSet_finite p).toFinset.card = p ^ 3 := by
  let f : ZMod p × ZMod p × ZMod p → (ZMod p × ZMod p) × (ZMod p × ZMod p) :=
    fun t ↦ ((t.1, t.2.1 * t.1 + t.2.2), (t.2.1, t.2.2))
  have hf_inj : Function.Injective f := by
    rintro ⟨x₁, m₁, b₁⟩ ⟨x₂, m₂, b₂⟩ h
    have h1 := Prod.mk.inj (Prod.mk.inj h).1
    have h2 := Prod.mk.inj (Prod.mk.inj h).2
    exact Prod.ext h1.1 (Prod.ext h2.1 h2.2)
  have hedges : (affinePlaneBipartite_edgeSet_finite p).toFinset = Finset.univ.image f := by
    ext ⟨⟨x, y⟩, ⟨m, b⟩⟩
    simp only [Set.Finite.mem_toFinset, BipartiteGraph.mem_edgeSet_iff,
      affinePlaneBipartite_adj, Finset.mem_image, Finset.mem_univ, true_and, f]
    exact ⟨fun h ↦ ⟨(x, m, b), by simp [h]⟩, fun ⟨⟨x', m', b'⟩, h⟩ ↦ by cases h; rfl⟩
  rw [hedges, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, ZMod.card]
  ring

/-- For prime `p`, the affine plane incidence graph `affinePlaneBipartite p` has extended girth at
least `6`. -/
theorem six_le_egirth_affinePlaneBipartite (p : ℕ) [Fact (Nat.Prime p)] :
    6 ≤ (affinePlaneBipartite p).toSimpleGraph.egirth := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  rw [six_le_egirth_iff_no_four_cycle]
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ h11 h12 h21 h22
  simp only [affinePlaneBipartite_adj] at h11 h12 h21 h22
  have hmul : (m₁ - m₂) * (x₁ - x₂) = 0 := by
    calc (m₁ - m₂) * (x₁ - x₂)
        = (m₁ * x₁ + b₁) - (m₁ * x₂ + b₁) - ((m₂ * x₁ + b₂) - (m₂ * x₂ + b₂)) := by ring
      _ = y₁ - y₂ - (y₁ - y₂) := by rw [← h11, ← h12, ← h21, ← h22]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hmul with hm | hx
  · right; obtain rfl : m₁ = m₂ := sub_eq_zero.mp hm
    exact Prod.ext rfl (add_left_cancel (h11.symm.trans h12))
  · left; obtain rfl : x₁ = x₂ := sub_eq_zero.mp hx
    exact Prod.ext rfl (h11.trans h21.symm)

/-- Erdős's girth-6 density lower bound: `condNrd c6StarPred c6Pred n = Ω(n^{3/2})`. -/
theorem condNrd_c6Star_lower_bound :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (condNrd c6StarPred c6Pred n : ℝ) := by
  refine ⟨(1 : ℝ) / 27, by norm_num, 8, fun n hn ↦ ?_⟩
  let k : ℕ := Nat.sqrt (n / 2)
  have hk_ge : 2 ≤ k := Nat.le_sqrt.mpr (by omega)
  have hk_sq : k * k ≤ n / 2 := Nat.sqrt_le (n / 2)
  have hn_lt : n / 2 < (k + 1) * (k + 1) := Nat.lt_succ_sqrt (n / 2)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have hp_le_k : p ≤ k := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ := fintypeFinCases (V₁ := ZMod p × ZMod p) (V₂ := ZMod p × ZMod p)
  let G := affinePlaneBipartite p
  let hG := affinePlaneBipartite_edgeSet_finite p
  let H := bipartiteToPartite G hG
  have hnr : IsCondNonRedundant c6StarPred c6Pred H.toUniform :=
    (six_le_egirth_iff_isCondNonRedundant G hG).mp (six_le_egirth_affinePlaneBipartite p)
  have hcard_V :
      Fintype.card (Σ i : Fin 2, Fin.cases (ZMod p × ZMod p) (fun _ ↦ ZMod p × ZMod p) i) ≤ n := by
    rw [Fintype.card_sigma, Fin.sum_univ_two]
    change Fintype.card (ZMod p × ZMod p) + Fintype.card (ZMod p × ZMod p) ≤ n
    rw [Fintype.card_prod, ZMod.card]
    have hp2 : p * p ≤ k * k := Nat.mul_le_mul hp_le_k hp_le_k
    omega
  have hp3_le : p ^ 3 ≤ condNrd c6StarPred c6Pred n := by
    have hle_nrd := hnr.card_le_condNrd_of_le hcard_V
    rwa [PartiteHypergraph.card_toUniform_edges, card_bipartiteToPartite_edges,
      card_affinePlaneBipartite_edges] at hle_nrd
  have hn_le_nat : n ≤ (3 * p) ^ 2 := by
    have hk1_le : k + 1 ≤ 2 * p := by omega
    have hsq1 : (k + 1) * (k + 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hk1_le hk1_le
    have h9 : (3 * p) ^ 2 = 9 * (p * p) := by ring
    have h4 : (2 * p) * (2 * p) = 4 * (p * p) := by ring
    omega
  have hn_le_real : (n : ℝ) ≤ (3 * (p : ℝ)) ^ (2 : ℕ) := by exact_mod_cast hn_le_nat
  have hrpow_le : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 27 * (p : ℝ) ^ 3 := by
    calc (n : ℝ) ^ ((3 : ℝ) / 2)
        ≤ ((3 * (p : ℝ)) ^ (2 : ℕ)) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_real (by norm_num)
      _ = ((3 * (p : ℝ)) ^ (2 : ℝ)) ^ ((3 : ℝ) / 2) :=
          congrArg (· ^ ((3 : ℝ) / 2)) (Real.rpow_natCast (3 * (p : ℝ)) 2).symm
      _ = (3 * (p : ℝ)) ^ ((2 : ℝ) * ((3 : ℝ) / 2)) := (Real.rpow_mul (by positivity) _ _).symm
      _ = (3 * (p : ℝ)) ^ (3 : ℝ) := by norm_num
      _ = (3 * (p : ℝ)) ^ (3 : ℕ) := Real.rpow_natCast _ 3
      _ = 27 * (p : ℝ) ^ 3 := by ring
  have hp3_real : (p : ℝ) ^ 3 ≤ (condNrd c6StarPred c6Pred n : ℝ) := by exact_mod_cast hp3_le
  linarith

/-! ### Box Product of Conditional Predicates and Partite Hypergraphs -/

/-- The superset predicate `Q₁ × Q₂` of the box product `(P₁ | Q₁) ☒ (P₂ | Q₂)`. -/
@[expose] def boxSup {ι₁ ι₂ D : Type*} (Q₁ : Set (ι₁ → D)) (Q₂ : Set (ι₂ → D)) :
    Set (ι₁ ⊕ ι₂ → D) :=
  {x | x ∘ Sum.inl ∈ Q₁ ∧ x ∘ Sum.inr ∈ Q₂}

/-- Definitional unfolding of `boxSup`. -/
theorem boxSup_def {ι₁ ι₂ D : Type*} (Q₁ : Set (ι₁ → D)) (Q₂ : Set (ι₂ → D)) :
    boxSup Q₁ Q₂ = {x : ι₁ ⊕ ι₂ → D | x ∘ Sum.inl ∈ Q₁ ∧ x ∘ Sum.inr ∈ Q₂} := rfl

/-- Membership characterization for `boxSup`. -/
@[simp] theorem mem_boxSup_iff {ι₁ ι₂ D : Type*} {Q₁ : Set (ι₁ → D)} {Q₂ : Set (ι₂ → D)}
    {x : ι₁ ⊕ ι₂ → D} : x ∈ boxSup Q₁ Q₂ ↔ x ∘ Sum.inl ∈ Q₁ ∧ x ∘ Sum.inr ∈ Q₂ := Iff.rfl

/-- The target predicate `(P₁ × Q₂) ∪ (Q₁ × P₂)` of the box product `(P₁ | Q₁) ☒ (P₂ | Q₂)`. -/
@[expose] def boxPred {ι₁ ι₂ D : Type*} (P₁ Q₁ : Set (ι₁ → D)) (P₂ Q₂ : Set (ι₂ → D)) :
    Set (ι₁ ⊕ ι₂ → D) :=
  {x | (x ∘ Sum.inl ∈ P₁ ∧ x ∘ Sum.inr ∈ Q₂) ∨ (x ∘ Sum.inl ∈ Q₁ ∧ x ∘ Sum.inr ∈ P₂)}

/-- Definitional unfolding of `boxPred`. -/
theorem boxPred_def {ι₁ ι₂ D : Type*} (P₁ Q₁ : Set (ι₁ → D)) (P₂ Q₂ : Set (ι₂ → D)) :
    boxPred P₁ Q₁ P₂ Q₂ = {x : ι₁ ⊕ ι₂ → D |
      (x ∘ Sum.inl ∈ P₁ ∧ x ∘ Sum.inr ∈ Q₂) ∨ (x ∘ Sum.inl ∈ Q₁ ∧ x ∘ Sum.inr ∈ P₂)} := rfl

/-- Membership characterization for `boxPred`. -/
@[simp] theorem mem_boxPred_iff {ι₁ ι₂ D : Type*} {P₁ Q₁ : Set (ι₁ → D)} {P₂ Q₂ : Set (ι₂ → D)}
    {x : ι₁ ⊕ ι₂ → D} : x ∈ boxPred P₁ Q₁ P₂ Q₂ ↔
      (x ∘ Sum.inl ∈ P₁ ∧ x ∘ Sum.inr ∈ Q₂) ∨ (x ∘ Sum.inl ∈ Q₁ ∧ x ∘ Sum.inr ∈ P₂) := Iff.rfl

/-- `boxPred P₁ Q₁ P₂ Q₂` is contained in `boxSup Q₁ Q₂` whenever `P₁ ⊆ Q₁` and `P₂ ⊆ Q₂`. -/
theorem boxPred_subset_boxSup {ι₁ ι₂ D : Type*}
    {P₁ Q₁ : Set (ι₁ → D)} {P₂ Q₂ : Set (ι₂ → D)}
    (hPQ₁ : P₁ ⊆ Q₁) (hPQ₂ : P₂ ⊆ Q₂) : boxPred P₁ Q₁ P₂ Q₂ ⊆ boxSup Q₁ Q₂ := by
  rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [⟨hPQ₁ h1, h2⟩, ⟨h1, hPQ₂ h2⟩]

/-- The difference `boxSup Q₁ Q₂ \ boxPred P₁ Q₁ P₂ Q₂` equals `(Q₁ \ P₁) × (Q₂ \ P₂)`. -/
theorem mem_boxSup_sdiff_boxPred_iff {ι₁ ι₂ D : Type*}
    {P₁ Q₁ : Set (ι₁ → D)} {P₂ Q₂ : Set (ι₂ → D)} {x : ι₁ ⊕ ι₂ → D} :
    x ∈ boxSup Q₁ Q₂ \ boxPred P₁ Q₁ P₂ Q₂ ↔
      x ∘ Sum.inl ∈ Q₁ \ P₁ ∧ x ∘ Sum.inr ∈ Q₂ \ P₂ := by
  simp only [Set.mem_sdiff, mem_boxSup_iff, mem_boxPred_iff, not_or, not_and]
  exact ⟨fun ⟨⟨hq1, hq2⟩, hnp1, hnp2⟩ ↦ ⟨⟨hq1, fun hp1 ↦ hnp1 hp1 hq2⟩, ⟨hq2, hnp2 hq1⟩⟩,
    fun ⟨⟨hq1, hnp1⟩, ⟨hq2, hnp2⟩⟩ ↦ ⟨⟨hq1, hq2⟩, fun hp1 _ ↦ hnp1 hp1, fun _ hp2 ↦ hnp2 hp2⟩⟩

/-- Combines a tuple on `ι₁` and a tuple on `ι₂` into a dependent tuple on `ι₁ ⊕ ι₂`. -/
@[expose] def boxTuple {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (e₁ : (i : ι₁) → V₁ i) (e₂ : (j : ι₂) → V₂ j) : (k : ι₁ ⊕ ι₂) → Sum.elim V₁ V₂ k
  | Sum.inl i => e₁ i
  | Sum.inr j => e₂ j

/-- Evaluation of `boxTuple` on `Sum.inl`. -/
@[simp] theorem boxTuple_inl {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (e₁ : (i : ι₁) → V₁ i) (e₂ : (j : ι₂) → V₂ j) (i : ι₁) :
    boxTuple e₁ e₂ (Sum.inl i) = e₁ i := rfl

/-- Evaluation of `boxTuple` on `Sum.inr`. -/
@[simp] theorem boxTuple_inr {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (e₁ : (i : ι₁) → V₁ i) (e₂ : (j : ι₂) → V₂ j) (j : ι₂) :
    boxTuple e₁ e₂ (Sum.inr j) = e₂ j := rfl

private lemma boxTuple_injective {ι₁ ι₂ : Type*} {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u} :
    Function.Injective
      (fun p : ((i : ι₁) → V₁ i) × ((j : ι₂) → V₂ j) ↦ boxTuple p.1 p.2) := by
  rintro ⟨e₁, e₂⟩ ⟨e₁', e₂'⟩ h
  exact Prod.ext (funext fun i ↦ congr_fun h (Sum.inl i)) (funext fun j ↦ congr_fun h (Sum.inr j))

/-- The Cartesian box product `H₁ ☒ H₂` of two partite hypergraphs. -/
@[expose] noncomputable def PartiteHypergraph.boxProd {ι₁ ι₂ : Type*}
    {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (H₁ : PartiteHypergraph ι₁ V₁) (H₂ : PartiteHypergraph ι₂ V₂) :
    PartiteHypergraph (ι₁ ⊕ ι₂) (Sum.elim V₁ V₂) := by
  classical exact { edges := (H₁.edges ×ˢ H₂.edges).image (fun p ↦ boxTuple p.1 p.2) }

/-- Characterization of edge membership in `PartiteHypergraph.boxProd`. -/
@[simp] theorem PartiteHypergraph.mem_boxProd_edges {ι₁ ι₂ : Type*}
    {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (H₁ : PartiteHypergraph ι₁ V₁) (H₂ : PartiteHypergraph ι₂ V₂)
    (e : (k : ι₁ ⊕ ι₂) → Sum.elim V₁ V₂ k) :
    e ∈ (H₁.boxProd H₂).edges ↔
      (fun i ↦ e (Sum.inl i)) ∈ H₁.edges ∧ (fun j ↦ e (Sum.inr j)) ∈ H₂.edges := by
  classical
  unfold PartiteHypergraph.boxProd; rw [Finset.mem_image]
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ ⟨(fun i ↦ e (Sum.inl i), fun j ↦ e (Sum.inr j)),
    Finset.mem_product.mpr ⟨h₁, h₂⟩, funext fun k ↦ by cases k <;> rfl⟩⟩
  rintro ⟨⟨e₁, e₂⟩, hp, rfl⟩; exact Finset.mem_product.mp hp

/-- The edge count of `H₁.boxProd H₂` is `H₁.edges.card * H₂.edges.card`. -/
@[simp] theorem PartiteHypergraph.card_boxProd_edges {ι₁ ι₂ : Type*}
    {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (H₁ : PartiteHypergraph ι₁ V₁) (H₂ : PartiteHypergraph ι₂ V₂) :
    (H₁.boxProd H₂).edges.card = H₁.edges.card * H₂.edges.card := by
  classical
  unfold PartiteHypergraph.boxProd
  exact (Finset.card_image_of_injective _ boxTuple_injective).trans (Finset.card_product _ _)

/-- The projection of `H₁.boxProd H₂` onto `I` has at most the product of the edge counts of
the projections of `H₁` and `H₂` onto the left and right preimages of `I`. -/
theorem PartiteHypergraph.card_proj_boxProd_edges_le {ι₁ ι₂ : Type*}
    {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (H₁ : PartiteHypergraph ι₁ V₁) (H₂ : PartiteHypergraph ι₂ V₂)
    (I : Finset (ι₁ ⊕ ι₂)) :
    ((H₁.boxProd H₂).proj I).edges.card ≤
      (H₁.proj (I.preimage Sum.inl Sum.inl_injective.injOn)).edges.card *
        (H₂.proj (I.preimage Sum.inr Sum.inr_injective.injOn)).edges.card := by
  classical
  let I₁ := I.preimage Sum.inl Sum.inl_injective.injOn
  let I₂ := I.preimage Sum.inr Sum.inr_injective.injOn
  let combine : ((i : I₁) → V₁ i.1) × ((j : I₂) → V₂ j.1) →
      ((idx : I) → Sum.elim V₁ V₂ idx.1) := fun p idx ↦
    match h : idx.1 with
    | Sum.inl i => p.1 ⟨i, Finset.mem_preimage.mpr (h ▸ idx.2)⟩
    | Sum.inr j => p.2 ⟨j, Finset.mem_preimage.mpr (h ▸ idx.2)⟩
  have hsub : ((H₁.boxProd H₂).proj I).edges ⊆
      ((H₁.proj I₁).edges ×ˢ (H₂.proj I₂).edges).image combine := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := ((H₁.boxProd H₂).mem_proj_edges I t).mp ht
    obtain ⟨he₁, he₂⟩ := (H₁.mem_boxProd_edges H₂ e).mp he
    refine Finset.mem_image.mpr ⟨(fun i : I₁ ↦ e (Sum.inl i.1), fun j : I₂ ↦ e (Sum.inr j.1)),
      Finset.mem_product.mpr ⟨(H₁.mem_proj_edges I₁ _).mpr ⟨_, he₁, rfl⟩,
        (H₂.mem_proj_edges I₂ _).mpr ⟨_, he₂, rfl⟩⟩, ?_⟩
    funext ⟨k, hk⟩
    rcases k with i | j <;> rfl
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (le_of_eq (Finset.card_product _ _)))

/-- Conditional non-redundancy is preserved by the box product of partite hypergraphs when
`P₂ ⊆ Q₂`. -/
theorem IsCondNonRedundant.boxProd {ι₁ ι₂ D : Type*}
    {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    {P₁ Q₁ : Set (ι₁ → D)} {P₂ Q₂ : Set (ι₂ → D)}
    {H₁ : PartiteHypergraph ι₁ V₁} {H₂ : PartiteHypergraph ι₂ V₂}
    (hPQ₂ : P₂ ⊆ Q₂)
    (h₁ : IsCondNonRedundant P₁ Q₁ H₁.toUniform)
    (h₂ : IsCondNonRedundant P₂ Q₂ H₂.toUniform) :
    IsCondNonRedundant (boxPred P₁ Q₁ P₂ Q₂) (boxSup Q₁ Q₂) (H₁.boxProd H₂).toUniform := by
  rw [isCondNonRedundant_toUniform_iff] at h₁ h₂ ⊢
  intro e he
  obtain ⟨he₁, he₂⟩ := (H₁.mem_boxProd_edges H₂ e).mp he
  obtain ⟨ψ₁, hother₁, hself₁⟩ := h₁ (fun i ↦ e (Sum.inl i)) he₁
  obtain ⟨ψ₂, hother₂, hself₂⟩ := h₂ (fun j ↦ e (Sum.inr j)) he₂
  let ψ : (k : ι₁ ⊕ ι₂) → Sum.elim V₁ V₂ k → D
    | Sum.inl i => ψ₁ i
    | Sum.inr j => ψ₂ j
  refine ⟨ψ, fun e' he' hne ↦ ?_, ?_⟩
  · obtain ⟨he₁', he₂'⟩ := (H₁.mem_boxProd_edges H₂ e').mp he'
    rw [mem_boxPred_iff]
    by_cases hL : (fun i ↦ e' (Sum.inl i)) = (fun i ↦ e (Sum.inl i))
    · have hR : (fun j ↦ e' (Sum.inr j)) ≠ (fun j ↦ e (Sum.inr j)) := fun hR ↦
        hne (funext fun k ↦ match k with
          | Sum.inl i => congr_fun hL i
          | Sum.inr j => congr_fun hR j)
      have heqL : (fun i ↦ ψ₁ i (e' (Sum.inl i))) = (fun i ↦ ψ₁ i (e (Sum.inl i))) :=
        funext fun i ↦ congrArg (ψ₁ i) (congr_fun hL i)
      right
      refine ⟨?_, hother₂ _ he₂' hR⟩
      change (fun i ↦ ψ₁ i (e' (Sum.inl i))) ∈ Q₁
      rw [heqL]
      exact hself₁.1
    · left
      refine ⟨hother₁ _ he₁' hL, ?_⟩
      by_cases hR : (fun j ↦ e' (Sum.inr j)) = (fun j ↦ e (Sum.inr j))
      · have heqR : (fun j ↦ ψ₂ j (e' (Sum.inr j))) = (fun j ↦ ψ₂ j (e (Sum.inr j))) :=
          funext fun j ↦ congrArg (ψ₂ j) (congr_fun hR j)
        change (fun j ↦ ψ₂ j (e' (Sum.inr j))) ∈ Q₂
        rw [heqR]
        exact hself₂.1
      · exact hPQ₂ (hother₂ _ he₂' hR)
  · rw [mem_boxSup_sdiff_boxPred_iff]
    exact ⟨hself₁, hself₂⟩

/-- Reindexes the parts of a `PartiteHypergraph ι₁ V` along an equivalence `e : ι₁ ≃ ι₂`. -/
@[expose] noncomputable def PartiteHypergraph.reindex {ι₁ ι₂ : Type*} {V : ι₁ → Type u}
    (e : ι₁ ≃ ι₂) (H : PartiteHypergraph ι₁ V) :
    PartiteHypergraph ι₂ (fun j ↦ V (e.symm j)) := by
  classical
  exact { edges := H.edges.image (fun edge j ↦ edge (e.symm j)) }

private lemma eqRec_congr_arg {α : Type*} {P : α → Type*} {a b : α} (h : a = b) (x : P a)
    (y : P b) (hxy : HEq x y) : (h ▸ x : P b) = y := by
  subst h; exact eq_of_heq hxy

private lemma symm_apply_eq_rec {ι₁ ι₂ : Type*} {V : ι₁ → Type u} (e : ι₁ ≃ ι₂)
    (edge : (j : ι₂) → V (e.symm j)) (j : ι₂) :
    (e.symm_apply_apply (e.symm j) ▸ edge (e (e.symm j)) : V (e.symm j)) = edge j :=
  eqRec_congr_arg (e.symm_apply_apply (e.symm j)) (edge (e (e.symm j))) (edge j)
    (by rw [e.apply_symm_apply])

private def reindexEquiv {ι₁ ι₂ : Type*} {V : ι₁ → Type u} (e : ι₁ ≃ ι₂) :
    ((i : ι₁) → V i) ≃ ((j : ι₂) → V (e.symm j)) where
  toFun edge j := edge (e.symm j)
  invFun edge i := e.symm_apply_apply i ▸ edge (e i)
  left_inv edge := funext fun i ↦ by
    dsimp only; generalize e.symm (e i) = k, e.symm_apply_apply i = hk; subst hk; rfl
  right_inv edge := funext fun j ↦ symm_apply_eq_rec e edge j

/-- Characterization of edge membership in `PartiteHypergraph.reindex`. -/
@[simp]
theorem PartiteHypergraph.mem_reindex_edges {ι₁ ι₂ : Type*} {V : ι₁ → Type u}
    (e : ι₁ ≃ ι₂) (H : PartiteHypergraph ι₁ V) (edge : (j : ι₂) → V (e.symm j)) :
    edge ∈ (H.reindex e).edges ↔ (fun i ↦ e.symm_apply_apply i ▸ edge (e i)) ∈ H.edges := by
  classical
  change edge ∈ H.edges.image (reindexEquiv e) ↔ (reindexEquiv e).symm edge ∈ H.edges
  rw [Finset.mem_image]
  exact ⟨fun ⟨_, h, heq⟩ ↦ heq ▸ (reindexEquiv e).symm_apply_apply _ ▸ h,
    fun h ↦ ⟨_, h, (reindexEquiv e).apply_symm_apply edge⟩⟩

/-- Reindexing parts preserves the number of hyperedges. -/
@[simp]
theorem PartiteHypergraph.card_reindex_edges {ι₁ ι₂ : Type*} {V : ι₁ → Type u}
    (e : ι₁ ≃ ι₂) (H : PartiteHypergraph ι₁ V) :
    (H.reindex e).edges.card = H.edges.card := by
  classical
  change (H.edges.image (reindexEquiv e)).card = H.edges.card
  exact Finset.card_image_of_injective _ (reindexEquiv e).injective

/-- The projection of `H.reindex e` onto `I` has at most the edge count of `H.proj` onto
`I.map e.symm.toEmbedding`. -/
theorem PartiteHypergraph.card_proj_reindex_edges_le {ι₁ ι₂ : Type*} {V : ι₁ → Type u}
    (e : ι₁ ≃ ι₂) (H : PartiteHypergraph ι₁ V) (I : Finset ι₂) :
    ((H.reindex e).proj I).edges.card ≤
      (H.proj (I.map e.symm.toEmbedding)).edges.card := by
  classical
  let I' := I.map e.symm.toEmbedding
  let mapProj : ((i : I') → V i.1) → ((j : I) → V (e.symm j.1)) :=
    fun t j ↦ t ⟨e.symm j.1, Finset.mem_map_of_mem _ j.2⟩
  have hsub : ((H.reindex e).proj I).edges ⊆ (H.proj I').edges.image mapProj := by
    intro s hs
    obtain ⟨edge', hedge', rfl⟩ := ((H.reindex e).mem_proj_edges I s).mp hs
    exact Finset.mem_image.mpr ⟨fun i : I' ↦ (reindexEquiv e).symm edge' i.1,
      (H.mem_proj_edges I' _).mpr ⟨_, (H.mem_reindex_edges e edge').mp hedge', rfl⟩,
      funext fun j ↦ symm_apply_eq_rec e edge' j.1⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Reindexing parts transports conditional non-redundancy along `e : ι₁ ≃ ι₂`. -/
theorem IsCondNonRedundant.reindex {ι₁ ι₂ D : Type*} {V : ι₁ → Type u}
    (e : ι₁ ≃ ι₂) {P Q : Set (ι₁ → D)} {H : PartiteHypergraph ι₁ V}
    (h : IsCondNonRedundant P Q H.toUniform) :
    IsCondNonRedundant {x : ι₂ → D | x ∘ e ∈ P} {x : ι₂ → D | x ∘ e ∈ Q}
      (H.reindex e).toUniform := by
  classical
  rw [isCondNonRedundant_toUniform_iff] at h ⊢
  intro edge' hedge'
  obtain ⟨edge, hedge, rfl⟩ : ∃ edge ∈ H.edges, reindexEquiv e edge = edge' := by
    simpa [PartiteHypergraph.reindex, reindexEquiv] using hedge'
  obtain ⟨ψ, hother, hself⟩ := h edge hedge
  let ψ' : (j : ι₂) → V (e.symm j) → D := fun j v ↦ ψ (e.symm j) v
  have hcomp : ∀ edge₂ : (i : ι₁) → V i,
      (fun j : ι₂ ↦ ψ' j (reindexEquiv e edge₂ j)) ∘ e = (fun i : ι₁ ↦ ψ i (edge₂ i)) :=
    fun edge₂ ↦ funext fun i ↦ congrArg (fun k : ι₁ ↦ ψ k (edge₂ k)) (e.symm_apply_apply i)
  refine ⟨ψ', fun edge₂' hedge₂' hne ↦ ?_, ?_⟩
  · obtain ⟨edge₂, hedge₂, rfl⟩ : ∃ edge₂ ∈ H.edges, reindexEquiv e edge₂ = edge₂' := by
      simpa [PartiteHypergraph.reindex, reindexEquiv] using hedge₂'
    change (fun j : ι₂ ↦ ψ' j (reindexEquiv e edge₂ j)) ∘ e ∈ P
    rw [hcomp]
    exact hother edge₂ hedge₂ (fun heq ↦ hne (congrArg (reindexEquiv e) heq))
  · refine ⟨?_, fun hp ↦ hself.2 ?_⟩
    · change (fun j : ι₂ ↦ ψ' j (reindexEquiv e edge j)) ∘ e ∈ Q
      rw [hcomp]; exact hself.1
    · rw [← hcomp edge]; exact hp

/-! ### Conditional Predicates `R₁ | S₁` and `R₂ | S₂` and Shrinking Instances -/

/-- The ternary predicate `R₁` from `(C₆* | C₆) ☒ ({1, 2} | {0, 1, 2})`. -/
@[expose] def r1Pred : Set (Fin 3 → Fin 3) :=
  {x | x ∘ finSumFinEquiv (m := 2) (n := 1) ∈
    boxPred c6StarPred c6Pred {y : Fin 1 → Fin 3 | y 0 ≠ 0} Set.univ}

/-- Definitional unfolding of `r1Pred`. -/
theorem r1Pred_def :
    r1Pred = {x : Fin 3 → Fin 3 | x ∘ finSumFinEquiv (m := 2) (n := 1) ∈
      boxPred c6StarPred c6Pred {y : Fin 1 → Fin 3 | y 0 ≠ 0} Set.univ} := rfl

/-- The ternary superset predicate `S₁` from `(C₆* | C₆) ☒ ({1, 2} | {0, 1, 2})`. -/
@[expose] def s1Pred : Set (Fin 3 → Fin 3) :=
  {x | x ∘ finSumFinEquiv (m := 2) (n := 1) ∈ boxSup c6Pred (Set.univ : Set (Fin 1 → Fin 3))}

/-- Definitional unfolding of `s1Pred`. -/
theorem s1Pred_def :
    s1Pred = {x : Fin 3 → Fin 3 | x ∘ finSumFinEquiv (m := 2) (n := 1) ∈
      boxSup c6Pred (Set.univ : Set (Fin 1 → Fin 3))} := rfl

/-- Membership characterization for `r1Pred`. -/
@[simp] theorem mem_r1Pred_iff {x : Fin 3 → Fin 3} :
    x ∈ r1Pred ↔ ![x 0, x 1] ∈ c6StarPred ∨ (![x 0, x 1] ∈ c6Pred ∧ x 2 ≠ 0) := by
  have hL : (x ∘ finSumFinEquiv (m := 2) (n := 1)) ∘ Sum.inl = ![x 0, x 1] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hR : x (finSumFinEquiv (m := 2) (n := 1) (Sum.inr 0)) = x 2 := rfl
  simp [r1Pred_def, mem_boxPred_iff, hL, hR]

/-- Membership characterization for `s1Pred`. -/
@[simp] theorem mem_s1Pred_iff {x : Fin 3 → Fin 3} :
    x ∈ s1Pred ↔ ![x 0, x 1] ∈ c6Pred := by
  have hL : (x ∘ finSumFinEquiv (m := 2) (n := 1)) ∘ Sum.inl = ![x 0, x 1] :=
    funext fun i ↦ by fin_cases i <;> rfl
  simp [s1Pred_def, mem_boxSup_iff, hL]

/-- `r1Pred` is contained in `s1Pred`. -/
theorem r1Pred_subset_s1Pred : r1Pred ⊆ s1Pred := by
  intro x hx; rcases mem_r1Pred_iff.mp hx with h1 | ⟨h1, _⟩
  exacts [mem_s1Pred_iff.mpr (c6StarPred_subset_c6Pred h1), mem_s1Pred_iff.mpr h1]

/-- The quaternary predicate `R₂` from `(C₆* | C₆) ☒ (C₆* | C₆)`. -/
@[expose] def r2Pred : Set (Fin 4 → Fin 3) :=
  {x | x ∘ finSumFinEquiv (m := 2) (n := 2) ∈ boxPred c6StarPred c6Pred c6StarPred c6Pred}

/-- Definitional unfolding of `r2Pred`. -/
theorem r2Pred_def : r2Pred = {x : Fin 4 → Fin 3 |
    x ∘ finSumFinEquiv (m := 2) (n := 2) ∈ boxPred c6StarPred c6Pred c6StarPred c6Pred} := rfl

/-- The quaternary superset predicate `S₂` from `(C₆* | C₆) ☒ (C₆* | C₆)`. -/
@[expose] def s2Pred : Set (Fin 4 → Fin 3) :=
  {x | x ∘ finSumFinEquiv (m := 2) (n := 2) ∈ boxSup c6Pred c6Pred}

/-- Definitional unfolding of `s2Pred`. -/
theorem s2Pred_def : s2Pred =
    {x : Fin 4 → Fin 3 | x ∘ finSumFinEquiv (m := 2) (n := 2) ∈ boxSup c6Pred c6Pred} := rfl

/-- Membership characterization for `r2Pred`. -/
@[simp] theorem mem_r2Pred_iff {x : Fin 4 → Fin 3} :
    x ∈ r2Pred ↔ (![x 0, x 1] ∈ c6StarPred ∧ ![x 2, x 3] ∈ c6Pred) ∨
      (![x 0, x 1] ∈ c6Pred ∧ ![x 2, x 3] ∈ c6StarPred) := by
  have hL : (x ∘ finSumFinEquiv (m := 2) (n := 2)) ∘ Sum.inl = ![x 0, x 1] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hR : (x ∘ finSumFinEquiv (m := 2) (n := 2)) ∘ Sum.inr = ![x 2, x 3] :=
    funext fun j ↦ by fin_cases j <;> rfl
  simp [r2Pred_def, mem_boxPred_iff, hL, hR]

/-- Membership characterization for `s2Pred`. -/
@[simp] theorem mem_s2Pred_iff {x : Fin 4 → Fin 3} :
    x ∈ s2Pred ↔ ![x 0, x 1] ∈ c6Pred ∧ ![x 2, x 3] ∈ c6Pred := by
  have hL : (x ∘ finSumFinEquiv (m := 2) (n := 2)) ∘ Sum.inl = ![x 0, x 1] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hR : (x ∘ finSumFinEquiv (m := 2) (n := 2)) ∘ Sum.inr = ![x 2, x 3] :=
    funext fun j ↦ by fin_cases j <;> rfl
  simp [s2Pred_def, mem_boxSup_iff, hL, hR]

/-- `r2Pred` is contained in `s2Pred`. -/
theorem r2Pred_subset_s2Pred : r2Pred ⊆ s2Pred := by
  intro x hx; rcases mem_r2Pred_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [mem_s2Pred_iff.mpr ⟨c6StarPred_subset_c6Pred h1, h2⟩,
    mem_s2Pred_iff.mpr ⟨h1, c6StarPred_subset_c6Pred h2⟩]

private noncomputable def diagPartite (r m : ℕ) : PartiteHypergraph (Fin r) (fun _ ↦ Fin m) := by
  classical exact { edges := Finset.univ.image (fun v (_ : Fin r) ↦ v) }

private lemma card_diagPartite_edges (r m : ℕ) [NeZero r] :
    (diagPartite r m).edges.card = m := by
  classical
  unfold diagPartite
  have hinj : Function.Injective (fun v : Fin m ↦ fun _ : Fin r ↦ v) := fun _ _ h ↦
    congr_fun h ⟨0, Nat.pos_of_ne_zero NeZero.out⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma card_proj_diagPartite_eq {r m : ℕ} {I : Finset (Fin r)} (hI : I.Nonempty) :
    ((diagPartite r m).proj I).edges.card = m := by
  classical
  obtain ⟨i₀, hi₀⟩ := hI
  have heq : ((diagPartite r m).proj I).edges =
      Finset.univ.image (fun (v : Fin m) (_ : I) ↦ v) := by
    ext t; simp [diagPartite]
  have hinj : Function.Injective (fun (v : Fin m) (_ : I) ↦ v) :=
    fun _ _ h ↦ congr_fun h ⟨i₀, hi₀⟩
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma card_proj_diagPartite_le_one {r m : ℕ} {I : Finset (Fin r)} (hI : I ≠ Finset.univ)
    (hr : r = 1) : ((diagPartite r m).proj I).edges.card ≤ 1 := by
  subst hr
  have hI_emp : I = ∅ := by
    ext i; fin_cases i; simp only [Finset.notMem_empty, iff_false]
    intro h0; apply hI; ext j; fin_cases j; simpa using h0
  subst hI_emp
  exact Finset.card_le_one.mpr fun _ _ _ _ ↦ funext fun ⟨_, h⟩ ↦
    False.elim (Finset.notMem_empty _ h)

private lemma isCondNonRedundant_diagPartite {D : Type*} {r : ℕ} (m : ℕ)
    {P Q : Set (Fin r → D)} {d₀ d₁ : D}
    (hd₀ : (fun _ : Fin r ↦ d₀) ∈ Q \ P) (hd₁ : (fun _ : Fin r ↦ d₁) ∈ P) :
    IsCondNonRedundant P Q (diagPartite r m).toUniform := by
  classical
  rw [isCondNonRedundant_toUniform_iff]
  intro e he
  unfold diagPartite at he
  obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.mp he
  refine ⟨fun _ w ↦ if w = v₀ then d₀ else d₁, fun e' he' hne ↦ ?_, by simpa using hd₀⟩
  unfold diagPartite at he'
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp he'
  have hv : v ≠ v₀ := fun heq ↦ hne (by subst heq; rfl)
  simpa [hv] using hd₁

private lemma not_both_preimage_univ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {I : Finset (ι₁ ⊕ ι₂)} (hI : I ≠ Finset.univ) :
    I.preimage Sum.inl Sum.inl_injective.injOn ≠ Finset.univ ∨
      I.preimage Sum.inr Sum.inr_injective.injOn ≠ Finset.univ := by
  by_contra hboth; push Not at hboth; apply hI; ext k
  simp only [Finset.mem_univ, iff_true]
  cases k with
  | inl i => exact Finset.mem_preimage.mp (by rw [hboth.1]; exact Finset.mem_univ i)
  | inr j => exact Finset.mem_preimage.mp (by rw [hboth.2]; exact Finset.mem_univ j)

private lemma map_equiv_symm_ne_univ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) {I : Finset ι₂} (hI : I ≠ Finset.univ) :
    I.map e.symm.toEmbedding ≠ Finset.univ := by
  intro heq; apply hI; ext j
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨j', _, hjj⟩ := Finset.mem_map.mp (by rw [heq]; exact Finset.mem_univ (e.symm j))
  rwa [← e.symm.injective hjj]

private lemma card_proj_reindex_boxProd_le {ι₁ ι₂ ι : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι]
    {V₁ : ι₁ → Type u} {V₂ : ι₂ → Type u}
    (H₁ : PartiteHypergraph ι₁ V₁) (H₂ : PartiteHypergraph ι₂ V₂)
    (e : ι₁ ⊕ ι₂ ≃ ι) {I : Finset ι} (hI : I ≠ Finset.univ)
    {b₁ b₂ : ℕ}
    (hb₁ : ∀ I₁ ≠ Finset.univ, (H₁.proj I₁).edges.card ≤ b₁)
    (hb₂ : ∀ I₂ ≠ Finset.univ, (H₂.proj I₂).edges.card ≤ b₂) :
    (((H₁.boxProd H₂).reindex e).proj I).edges.card ≤
      max (b₁ * H₂.edges.card) (H₁.edges.card * b₂) := by
  let I' := I.map e.symm.toEmbedding
  have hI' : I' ≠ Finset.univ := map_equiv_symm_ne_univ e hI
  refine ((H₁.boxProd H₂).card_proj_reindex_edges_le e I).trans ?_
  refine (H₁.card_proj_boxProd_edges_le H₂ I').trans ?_
  rcases not_both_preimage_univ hI' with hL | hR
  · exact (Nat.mul_le_mul (hb₁ _ hL) (H₂.card_proj_edges_le _)).trans (le_max_left _ _)
  · exact (Nat.mul_le_mul (H₁.card_proj_edges_le _) (hb₂ _ hR)).trans (le_max_right _ _)

private lemma isCondNonRedundant_toUniform_mono {ι D : Type*} {V : ι → Type u}
    {P Q : Set (ι → D)} {H₁ H₂ : PartiteHypergraph ι V}
    (h : IsCondNonRedundant P Q H₂.toUniform) (hsub : H₁.edges ⊆ H₂.edges) :
    IsCondNonRedundant P Q H₁.toUniform := by
  refine h.mono_edges fun t ht ↦ ?_
  obtain ⟨e, he, rfl⟩ := (H₁.mem_toUniform_edges t).mp ht
  exact (H₂.mk_mem_toUniform_edges e).mpr (hsub he)

private lemma card_proj_mono_edges {ι : Type*} {V : ι → Type u}
    {H₁ H₂ : PartiteHypergraph ι V} (hsub : H₁.edges ⊆ H₂.edges) (I : Finset ι) :
    (H₁.proj I).edges.card ≤ (H₂.proj I).edges.card := by
  refine Finset.card_le_card fun t ht ↦ ?_
  obtain ⟨e, he, rfl⟩ := (H₁.mem_proj_edges I t).mp ht
  exact (H₂.mem_proj_edges I _).mpr ⟨e, hsub he, rfl⟩

/-- For all sufficiently large `m`, `CSP(R₁ | S₁)` admits `m`-edge conditionally non-redundant
`3`-partite instances with shrinking factor `λ ≥ c * m ^ (1 / 4)` for a fixed constant
`c > 0`. -/
theorem exists_shrinking_r1_s1_raw :
    ∃ c > 0, ∃ M₀ : ℕ, ∀ m ≥ M₀,
      ∃ (V : Fin 3 → Type) (H : PartiteHypergraph (Fin 3) V),
        H.edges.card = m ∧
        IsCondNonRedundant r1Pred s1Pred H.toUniform ∧
        1 ≤ c * (m : ℝ) ^ ((1 : ℝ) / 4) ∧
        ∀ I : Finset (Fin 3), I ≠ Finset.univ →
          ((H.proj I).edges.card : ℝ) ≤ (H.edges.card : ℝ) / (c * (m : ℝ) ^ ((1 : ℝ) / 4)) := by
  classical
  refine ⟨(1 : ℝ) / 8, by norm_num, 4096, fun m hm ↦ ?_⟩
  have hex : ∃ k : ℕ, 2 ≤ k ∧ m ≤ k ^ 4 := ⟨m, by omega, by
    have : 1 ≤ m * m * m := by nlinarith
    calc m = m * 1 := (mul_one m).symm
      _ ≤ m * (m * m * m) := Nat.mul_le_mul_left m this
      _ = m ^ 4 := by ring⟩
  let k : ℕ := Nat.find hex
  obtain ⟨hk_ge2, hm_le_k4⟩ := Nat.find_spec hex
  have hk1_lt_m : (k - 1) ^ 4 < m := by
    by_cases hk2 : k = 2
    · rw [hk2]; norm_num; omega
    · have hmin := Nat.find_min hex (m := k - 1) (by omega)
      push Not at hmin; exact hmin (by omega)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k - 1) (by omega)
  have hk_le_p : k ≤ p := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let G := affinePlaneBipartite p
  let hG := affinePlaneBipartite_edgeSet_finite p
  let H₁ := bipartiteToPartite G hG
  let H₂ := diagPartite 1 p
  let e_idx : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv (m := 2) (n := 1)
  let H₀ := (H₁.boxProd H₂).reindex e_idx
  have hH₀_card : H₀.edges.card = p ^ 4 := by
    rw [PartiteHypergraph.card_reindex_edges, PartiteHypergraph.card_boxProd_edges,
      card_bipartiteToPartite_edges, card_affinePlaneBipartite_edges, card_diagPartite_edges]; ring
  obtain ⟨E', hE'_sub, hE'_card⟩ := Finset.exists_subset_card_eq
    (hH₀_card ▸ hm_le_k4.trans (Nat.pow_le_pow_left hk_le_p 4) : m ≤ H₀.edges.card)
  let H : PartiteHypergraph (Fin 3) _ := { edges := E' }
  have hH₀_nr : IsCondNonRedundant r1Pred s1Pred H₀.toUniform :=
    (((six_le_egirth_iff_isCondNonRedundant G hG).mp
      (six_le_egirth_affinePlaneBipartite p)).boxProd
      (Set.subset_univ _)
      (isCondNonRedundant_diagPartite p (d₀ := 0) (d₁ := 1) (by simp) (by simp))).reindex e_idx
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_rpow4 : ((m : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]; norm_num
  have hlam_ge1 : 1 ≤ ((1 : ℝ) / 8) * (m : ℝ) ^ ((1 : ℝ) / 4) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    have hm_real : (4096 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc (1 : ℝ) ^ (4 : ℕ) ≤ (m : ℝ) / 4096 := by norm_num; linarith
      _ = (((1 : ℝ) / 8) * (m : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
          rw [mul_pow, hm_rpow4]; ring
  refine ⟨_, H, hE'_card, isCondNonRedundant_toUniform_mono hH₀_nr hE'_sub, hlam_ge1,
    fun I hI ↦ ?_⟩
  have hproj_le_p3 : (H.proj I).edges.card ≤ p ^ 3 := by
    refine (card_proj_mono_edges hE'_sub I).trans
      ((card_proj_reindex_boxProd_le H₁ H₂ e_idx hI (b₁ := p * p) (fun I₁ hI₁ ↦ ?_)
        (fun _ hI₂ ↦ card_proj_diagPartite_le_one hI₂ rfl)).trans ?_)
    · simpa only [Fintype.card_prod, ZMod.card, max_self] using
        card_proj_bipartiteToPartite_le G hG hI₁
    · rw [card_bipartiteToPartite_edges, card_affinePlaneBipartite_edges, card_diagPartite_edges]
      exact max_le (by ring_nf; exact le_rfl) (by simp)
  have hp4_le_16m : p ^ 4 ≤ 16 * m := by
    have hp4 : p ^ 4 ≤ (2 * (k - 1)) ^ 4 := Nat.pow_le_pow_left hle 4
    have h16 : (2 * (k - 1)) ^ 4 = 16 * (k - 1) ^ 4 := by ring
    omega
  rw [hE'_card]
  refine (le_div_iff₀ (by positivity)).mpr ?_
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Nat.cast_nonneg m) ?_
  have hproj_real : ((H.proj I).edges.card : ℝ) ≤ (p : ℝ) ^ 3 := by exact_mod_cast hproj_le_p3
  have hp4_real : (p : ℝ) ^ 4 ≤ 16 * (m : ℝ) := by exact_mod_cast hp4_le_16m
  calc (((H.proj I).edges.card : ℝ) * (((1 : ℝ) / 8) * (m : ℝ) ^ ((1 : ℝ) / 4))) ^ (4 : ℕ)
      = ((H.proj I).edges.card : ℝ) ^ (4 : ℕ) * ((1 : ℝ) / 4096) * (m : ℝ) := by
          rw [mul_pow, mul_pow, hm_rpow4]; ring
    _ ≤ ((p : ℝ) ^ 3) ^ (4 : ℕ) * ((1 : ℝ) / 4096) * (m : ℝ) := by gcongr
    _ = ((p : ℝ) ^ 4) ^ (3 : ℕ) * ((1 : ℝ) / 4096) * (m : ℝ) := by ring
    _ ≤ (16 * (m : ℝ)) ^ (3 : ℕ) * ((1 : ℝ) / 4096) * (m : ℝ) := by gcongr
    _ = (m : ℝ) ^ (4 : ℕ) := by ring

/-- For arbitrarily large `m`, `CSP(R₂ | S₂)` admits `m`-edge conditionally non-redundant
`4`-partite instances with shrinking factor `λ ≥ c * m ^ (1 / 6)` for a fixed constant
`c > 0`. -/
theorem exists_shrinking_r2_s2_raw :
    ∃ c > 0, ∀ N : ℕ, ∃ m ≥ N,
      ∃ (V : Fin 4 → Type) (H : PartiteHypergraph (Fin 4) V),
        H.edges.card = m ∧
        IsCondNonRedundant r2Pred s2Pred H.toUniform ∧
        1 ≤ c * (m : ℝ) ^ ((1 : ℝ) / 6) ∧
        ∀ I : Finset (Fin 4), I ≠ Finset.univ →
          ((H.proj I).edges.card : ℝ) ≤ (H.edges.card : ℝ) / (c * (m : ℝ) ^ ((1 : ℝ) / 6)) := by
  classical
  refine ⟨1, zero_lt_one, fun N ↦ ?_⟩
  obtain ⟨p, hp, hlt, _⟩ := Nat.exists_prime_lt_and_le_two_mul (max N 2) (by omega)
  have hp_ge2 : 2 ≤ p := hp.two_le
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let G := affinePlaneBipartite p
  let hG := affinePlaneBipartite_edgeSet_finite p
  let H₁ := bipartiteToPartite G hG
  let e_idx : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv (m := 2) (n := 2)
  let H := (H₁.boxProd H₁).reindex e_idx
  let m := p ^ 6
  have hH_card : H.edges.card = m := by
    rw [PartiteHypergraph.card_reindex_edges, PartiteHypergraph.card_boxProd_edges,
      card_bipartiteToPartite_edges, card_affinePlaneBipartite_edges]; dsimp only [m]; ring
  have hH_nr : IsCondNonRedundant r2Pred s2Pred H.toUniform := by
    have h₁ :=
      (six_le_egirth_iff_isCondNonRedundant G hG).mp (six_le_egirth_affinePlaneBipartite p)
    exact (h₁.boxProd c6StarPred_subset_c6Pred h₁).reindex e_idx
  have hm_cast : (m : ℝ) = (p : ℝ) ^ (6 : ℕ) := by dsimp [m]; push_cast; rfl
  have hm_rpow : (m : ℝ) ^ ((1 : ℝ) / 6) = (p : ℝ) := by
    rw [hm_cast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num
  refine ⟨m, (by omega : N ≤ p).trans (Nat.le_self_pow (by omega) p), _, H, hH_card, hH_nr,
    by rw [one_mul, hm_rpow]; exact_mod_cast hp.one_lt.le, fun I hI ↦ ?_⟩
  have hproj_le_p5 : (H.proj I).edges.card ≤ p ^ 5 := by
    have hb : ∀ I₁ ≠ Finset.univ, (H₁.proj I₁).edges.card ≤ p * p := fun I₁ hI₁ ↦ by
      simpa only [Fintype.card_prod, ZMod.card, max_self] using
        card_proj_bipartiteToPartite_le G hG hI₁
    refine (card_proj_reindex_boxProd_le H₁ H₁ e_idx hI hb hb).trans ?_
    rw [card_bipartiteToPartite_edges, card_affinePlaneBipartite_edges]
    exact max_le (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl)
  rw [hH_card, one_mul, hm_rpow]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  refine (le_div_iff₀ hp_pos).mpr ?_
  have hproj_real : ((H.proj I).edges.card : ℝ) ≤ (p : ℝ) ^ 5 := by exact_mod_cast hproj_le_p5
  rw [hm_cast]
  calc ((H.proj I).edges.card : ℝ) * (p : ℝ) ≤ (p : ℝ) ^ 5 * (p : ℝ) := by gcongr
    _ = (p : ℝ) ^ 6 := by ring

/-- For every `m ≥ 1`, the diagonal `3`-partite matching of `m` disjoint edges is conditionally
non-redundant for `R₁ | S₁` and satisfies `λ`-shrinkage at `λ = 1 ≤ 1 * m ^ (1 / 4)` while every
nonempty coordinate projection retains full size `m` (zero shrinkage). -/
theorem erratum_diagPartite_r1_s1_one_shrinking (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Fin 3 → Type) (H : PartiteHypergraph (Fin 3) V),
      H.edges.card = m ∧
      IsCondNonRedundant r1Pred s1Pred H.toUniform ∧
      (1 : ℝ) ≤ 1 * (m : ℝ) ^ ((1 : ℝ) / 4) ∧
      (∀ I : Finset (Fin 3), I ≠ Finset.univ →
        ((H.proj I).edges.card : ℝ) ≤ (H.edges.card : ℝ) / 1) ∧
      (∀ I : Finset (Fin 3), I.Nonempty → (H.proj I).edges.card = m) := by
  refine ⟨_, diagPartite 3 m, card_diagPartite_edges 3 m,
    isCondNonRedundant_diagPartite m (d₀ := 0) (d₁ := 2)
      ⟨by rw [mem_s1Pred_iff, mem_c6Pred_iff]; decide,
        by rw [mem_r1Pred_iff, mem_c6StarPred_iff, mem_c6Pred_iff]; decide⟩
      (by rw [mem_r1Pred_iff, mem_c6StarPred_iff, mem_c6Pred_iff]; decide),
    ?_, fun I _ ↦ by rw [div_one]; exact_mod_cast (diagPartite 3 m).card_proj_edges_le I,
    fun I hI ↦ card_proj_diagPartite_eq hI⟩
  rw [one_mul]; exact Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)

/-- For every `m ≥ 1`, the diagonal `4`-partite matching of `m` disjoint edges is conditionally
non-redundant for `R₂ | S₂` and satisfies `λ`-shrinkage at `λ = 1 ≤ 1 * m ^ (1 / 6)` while every
nonempty coordinate projection retains full size `m` (zero shrinkage). -/
theorem erratum_diagPartite_r2_s2_one_shrinking (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Fin 4 → Type) (H : PartiteHypergraph (Fin 4) V),
      H.edges.card = m ∧
      IsCondNonRedundant r2Pred s2Pred H.toUniform ∧
      (1 : ℝ) ≤ 1 * (m : ℝ) ^ ((1 : ℝ) / 6) ∧
      (∀ I : Finset (Fin 4), I ≠ Finset.univ →
        ((H.proj I).edges.card : ℝ) ≤ (H.edges.card : ℝ) / 1) ∧
      (∀ I : Finset (Fin 4), I.Nonempty → (H.proj I).edges.card = m) := by
  refine ⟨_, diagPartite 4 m, card_diagPartite_edges 4 m,
    isCondNonRedundant_diagPartite m (d₀ := 0) (d₁ := 2)
      ⟨by rw [mem_s2Pred_iff, mem_c6Pred_iff]; decide,
        by rw [mem_r2Pred_iff, mem_c6StarPred_iff, mem_c6Pred_iff]; decide⟩
      (by rw [mem_r2Pred_iff, mem_c6StarPred_iff, mem_c6Pred_iff]; decide),
    ?_, fun I _ ↦ by rw [div_one]; exact_mod_cast (diagPartite 4 m).card_proj_edges_le I,
    fun I hI ↦ card_proj_diagPartite_eq hI⟩
  rw [one_mul]; exact Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)

/-! ### Conditional Non-Redundancy Made Non-Conditional -/

private lemma exists_mem_sdiff_of_card_eq_ne {α : Type*}
    {S S' : Finset α} (hcard : S'.card = S.card) (hne : S' ≠ S) : ∃ v ∈ S', v ∉ S :=
  Finset.not_subset.mp fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)

private lemma card_eq_sum_fiber {α β : Type*} [Fintype β] [DecidableEq β]
    (s : Finset α) (f : α → β) : s.card = ∑ b : β, (s.filter (fun a ↦ f a = b)).card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1; ext a; simp
  · intro b₁ _ b₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    exact fun a ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)

private lemma card_le_pow_mul_of_fiber_le {r n B : ℕ}
    (edges : Finset (Fin r ⊕ Fin r → Fin n))
    (proj : (Fin r ⊕ Fin r → Fin n) → (Fin r → Fin n))
    (hfiber : ∀ s : Fin r → Fin n, (edges.filter (fun e ↦ proj e = s)).card ≤ B) :
    edges.card ≤ B * n ^ r := by
  calc edges.card = ∑ s : Fin r → Fin n, (edges.filter (fun e ↦ proj e = s)).card :=
        card_eq_sum_fiber edges proj
    _ ≤ ∑ _ : Fin r → Fin n, B := Finset.sum_le_sum fun s _ ↦ hfiber s
    _ = B * n ^ r := by simp [Finset.card_univ, Fintype.card_fin, mul_comm]

private lemma choose_sub_le_choose_sub {n k r a : ℕ} (ha : a ≤ r) (hrk : r ≤ k) (hkn : k ≤ n) :
    Nat.choose (n - r) (k - r) ≤ Nat.choose (n - a) (k - a) := by
  have hstep : ∀ d : ℕ, Nat.choose (n - r) (k - r) ≤ Nat.choose (n - r + d) (k - r + d) := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      refine ih.trans ?_; rw [Nat.add_succ, Nat.add_succ, Nat.choose_succ_succ]
      exact Nat.le_add_right _ _
  have h := hstep (r - a)
  have h1 : n - r + (r - a) = n - a := Nat.sub_add_sub_cancel (hrk.trans hkn) ha
  have h2 : k - r + (r - a) = k - a := Nat.sub_add_sub_cancel hrk ha
  rwa [h1, h2] at h

private lemma condNrd_le_four_pow_mul_half {r : ℕ} {D : Type*}
    (P Q : Set (Fin r → D)) (n : ℕ) (hn : 4 * r + 2 ≤ n) :
    condNrd P Q n ≤ 4 ^ r * condNrd P Q (n / 2) := by
  classical
  let k : ℕ := n / 2
  have hk_ge : 2 * r + 1 ≤ k := by omega
  obtain ⟨H, hH, hH_card⟩ := exists_isCondNonRedundant_card_eq_condNrd P Q n
  let subsets : Finset (Finset (Fin n)) := Finset.powersetCard k Finset.univ
  have hfiber_subset : ∀ S ∈ subsets,
      (H.edges.filter (fun e ↦ Finset.univ.image e ⊆ S)).card ≤ condNrd P Q k := by
    intro S hS
    have hS_card : Fintype.card S = k :=
      (Fintype.card_coe S).trans (Finset.mem_powersetCard.mp hS).2
    let liftEdge : (Fin r → S) → (Fin r → Fin n) := fun e i ↦ (e i).1
    have hlift_inj : Function.Injective liftEdge := fun _ _ h ↦
      funext fun i ↦ Subtype.ext (congr_fun h i)
    let H_S : UniformHypergraph (Fin r) S :=
      { edges := Finset.univ.filter (fun e : Fin r → S ↦ liftEdge e ∈ H.edges) }
    have hES_eq : H.edges.filter (fun e ↦ Finset.univ.image e ⊆ S) = H_S.edges.image liftEdge := by
      ext e
      simp only [H_S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨heH, hsub⟩ ↦
        ⟨fun i ↦ ⟨e i, hsub (Finset.mem_image_of_mem e (Finset.mem_univ i))⟩, ⟨heH, rfl⟩⟩, ?_⟩
      rintro ⟨e', he', rfl⟩
      refine ⟨he', fun x hx ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact (e' i).2
    have hHS_nr : IsCondNonRedundant P Q H_S := fun e₀ he₀ ↦ by
      obtain ⟨ψ, hother, hself⟩ := hH (liftEdge e₀) (Finset.mem_filter.mp he₀).2
      exact ⟨fun v : S ↦ ψ v.1, fun e' he' hne ↦
        hother (liftEdge e') (Finset.mem_filter.mp he').2 (fun heq ↦ hne (hlift_inj heq)), hself⟩
    have hle := hHS_nr.card_le_condNrd
    rwa [hS_card, ← Finset.card_image_of_injective _ hlift_inj, ← hES_eq] at hle
  have hfiber_edge : ∀ e ∈ H.edges,
      Nat.choose (n - r) (k - r) ≤
        (subsets.filter (fun S ↦ Finset.univ.image e ⊆ S)).card := by
    intro e _
    let A : Finset (Fin n) := Finset.univ.image e
    have hA_card : A.card ≤ r := Finset.card_image_le.trans (by simp)
    let compA : Finset (Fin n) := Finset.univ \ A
    have hcompA_card : compA.card = n - A.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    let extend : Finset (Fin n) → Finset (Fin n) := fun T ↦ A ∪ T
    have hext_inj : Set.InjOn extend (Finset.powersetCard (k - A.card) compA) := by
      intro T₁ hT₁ T₂ hT₂ heq; dsimp only [extend] at heq
      have hd₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp hT₁).1
      have hd₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powersetCard.mp hT₂).1
      ext x
      by_cases hxA : x ∈ A
      · exact iff_of_false (Finset.disjoint_left.mp hd₁ hxA) (Finset.disjoint_left.mp hd₂ hxA)
      · have h1 : x ∈ A ∪ T₁ ↔ x ∈ T₁ := by simp [hxA]
        have h2 : x ∈ A ∪ T₂ ↔ x ∈ T₂ := by simp [hxA]
        rw [← h1, ← h2, heq]
    have himg_sub : (Finset.powersetCard (k - A.card) compA).image extend ⊆
        subsets.filter (fun S ↦ A ⊆ S) := by
      intro S hS
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨hT_sub, hT_card⟩ := Finset.mem_powersetCard.mp hT
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hT_sub), hT_card]; omega
    calc Nat.choose (n - r) (k - r)
        ≤ Nat.choose (n - A.card) (k - A.card) :=
          choose_sub_le_choose_sub hA_card (by omega) (Nat.div_le_self n 2)
      _ = ((Finset.powersetCard (k - A.card) compA).image extend).card := by
          rw [Finset.card_image_of_injOn hext_inj, Finset.card_powersetCard, hcompA_card]
      _ ≤ (subsets.filter (fun S ↦ A ⊆ S)).card := Finset.card_le_card himg_sub
  have hdouble : H.edges.card * Nat.choose (n - r) (k - r) ≤
      Nat.choose n k * condNrd P Q k := by
    calc H.edges.card * Nat.choose (n - r) (k - r)
        = ∑ _ ∈ H.edges, Nat.choose (n - r) (k - r) := by simp
      _ ≤ ∑ e ∈ H.edges, (subsets.filter (fun S ↦ Finset.univ.image e ⊆ S)).card :=
          Finset.sum_le_sum hfiber_edge
      _ = ∑ S ∈ subsets, (H.edges.filter (fun e ↦ Finset.univ.image e ⊆ S)).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
      _ ≤ ∑ _ ∈ subsets, condNrd P Q k := Finset.sum_le_sum hfiber_subset
      _ = Nat.choose n k * condNrd P Q k := by simp [subsets, Finset.card_powersetCard]
  have hchoose_ratio : Nat.choose n k ≤ 4 ^ r * Nat.choose (n - r) (k - r) := by
    have hstep : ∀ s : ℕ, s ≤ r →
        Nat.choose (n - (r - s)) (k - (r - s)) ≤ 4 ^ s * Nat.choose (n - r) (k - r) := by
      intro s hs; induction s with
      | zero => simp
      | succ s ih =>
        have h4ks : n ≤ 4 * (k - (r - (s + 1))) := by omega
        have hrel : (n - (r - (s + 1))) * Nat.choose (n - (r - s)) (k - (r - s)) =
            (k - (r - (s + 1))) * Nat.choose (n - (r - (s + 1))) (k - (r - (s + 1))) := by
          have hm1 : (n - (r - s)) + 1 = n - (r - (s + 1)) := by omega
          have hk1 : (k - (r - s)) + 1 = k - (r - (s + 1)) := by omega
          rw [← hm1, ← hk1]; exact (Nat.add_one_mul_choose_eq _ _).trans (Nat.mul_comm _ _)
        have h1 : Nat.choose (n - (r - (s + 1))) (k - (r - (s + 1))) ≤
            4 * Nat.choose (n - (r - s)) (k - (r - s)) := by
          refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n)
          calc n * Nat.choose (n - (r - (s + 1))) (k - (r - (s + 1)))
              ≤ (4 * (k - (r - (s + 1)))) * _ := Nat.mul_le_mul_right _ h4ks
            _ = 4 * ((n - (r - (s + 1))) * Nat.choose (n - (r - s)) (k - (r - s))) := by
                rw [mul_assoc, ← hrel]
            _ ≤ 4 * (n * Nat.choose (n - (r - s)) (k - (r - s))) :=
                Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.sub_le n _))
            _ = n * (4 * Nat.choose (n - (r - s)) (k - (r - s))) := by ring
        calc Nat.choose (n - (r - (s + 1))) (k - (r - (s + 1)))
            ≤ 4 * Nat.choose (n - (r - s)) (k - (r - s)) := h1
          _ ≤ 4 * (4 ^ s * Nat.choose (n - r) (k - r)) := Nat.mul_le_mul_left 4 (ih (by omega))
          _ = 4 ^ (s + 1) * Nat.choose (n - r) (k - r) := by ring
    simpa using hstep r le_rfl
  have hmul : condNrd P Q n * Nat.choose (n - r) (k - r) ≤
      (4 ^ r * condNrd P Q k) * Nat.choose (n - r) (k - r) := by
    calc condNrd P Q n * Nat.choose (n - r) (k - r)
        = H.edges.card * Nat.choose (n - r) (k - r) := by rw [hH_card]
      _ ≤ Nat.choose n k * condNrd P Q k := hdouble
      _ ≤ (4 ^ r * Nat.choose (n - r) (k - r)) * condNrd P Q k :=
          Nat.mul_le_mul_right _ hchoose_ratio
      _ = (4 ^ r * condNrd P Q k) * Nat.choose (n - r) (k - r) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos (by omega))

private lemma descFactorial_ge_pow (k r : ℕ) (hr : r ≤ k) :
    (k - r + 1) ^ r ≤ k.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, pow_succ]
    calc (k - (r + 1) + 1) ^ r * (k - (r + 1) + 1)
        ≤ (k - r + 1) ^ r * (k - r) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) r) (by omega)
      _ ≤ k.descFactorial r * (k - r) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = (k - r) * k.descFactorial r := Nat.mul_comm _ _

private lemma condNrd_mul_pow_le_nrd_boxProd {D : Type*} (d₀ d₁ : D) (hd : d₀ ≠ d₁)
    {r : ℕ} (P Q : Set (Fin r → D)) (n : ℕ) (hn : 4 * r + 2 ≤ n) :
    let orD : Set (Fin r → D) := {x | (∀ i, x i = d₀ ∨ x i = d₁) ∧ ∃ i, x i = d₁}
    let boolD : Set (Fin r → D) := {x | ∀ i, x i = d₀ ∨ x i = d₁}
    condNrd P Q n * n ^ r ≤ (16 ^ r * Nat.factorial r) * nrd (boxPred P Q orD boolD) n := by
  classical
  intro orD boolD
  let k : ℕ := n / 2
  obtain ⟨H, hH, hH_card⟩ := exists_isCondNonRedundant_card_eq_condNrd P Q k
  let subsets : Finset (Finset (Fin k)) := Finset.powersetCard r Finset.univ
  let mkEdge : (Fin r → Fin k) × subsets → (Fin r ⊕ Fin r → Fin k ⊕ Fin k) := fun p ↦
    Sum.elim (fun i ↦ Sum.inl (p.1 i))
      (fun j ↦ Sum.inr (p.2.1.orderEmbOfFin (Finset.mem_powersetCard.mp p.2.2).2 j))
  have hmk_inj : Function.Injective mkEdge := by
    rintro ⟨e₁, S₁⟩ ⟨e₂, S₂⟩ h
    have he : e₁ = e₂ := funext fun i ↦ Sum.inl.inj (congr_fun h (Sum.inl i))
    have hS : S₁ = S₂ := Subtype.ext <| by
      have hrange : ∀ T : subsets,
          Finset.univ.image (T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2) = T.1 :=
        fun T ↦ by ext v; simp
      rw [← hrange S₁, ← hrange S₂]
      ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact exists_congr fun j ↦ by rw [Sum.inr.inj (congr_fun h (Sum.inr j))]
    exact Prod.ext he hS
  let H' : UniformHypergraph (Fin r ⊕ Fin r) (Fin k ⊕ Fin k) :=
    { edges := (H.edges ×ˢ Finset.univ).image mkEdge }
  have hH'_card : H'.edges.card = condNrd P Q k * Nat.choose k r := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_product, hH_card,
      Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hH'_nr : IsNonRedundant (boxPred P Q orD boolD) H' := by
    rw [isNonRedundant_iff]
    intro edge₀ hedge₀
    obtain ⟨⟨e₀, S₀⟩, hp₀, rfl⟩ := Finset.mem_image.mp hedge₀
    obtain ⟨φ, hφ_other, hφ_self⟩ := hH e₀ (Finset.mem_product.mp hp₀).1
    let ψ : Fin k ⊕ Fin k → D := Sum.elim φ (fun v ↦ if v ∈ S₀.1 then d₀ else d₁)
    refine ⟨ψ, fun edge' hedge' hne ↦ ?_, fun hR ↦ ?_⟩
    · obtain ⟨⟨e, T⟩, hp, rfl⟩ := Finset.mem_image.mp hedge'
      rw [mem_boxPred_iff]
      by_cases he_eq : e = e₀
      · subst he_eq
        have hT_ne : T ≠ S₀ := fun hT ↦ hne (congrArg mkEdge (Prod.ext rfl hT))
        have hcard_eq : T.1.card = S₀.1.card :=
          (Finset.mem_powersetCard.mp T.2).2.trans (Finset.mem_powersetCard.mp S₀.2).2.symm
        obtain ⟨v, hvT, hvS₀⟩ :=
          exists_mem_sdiff_of_card_eq_ne hcard_eq (fun hval ↦ hT_ne (Subtype.ext hval))
        let embT := T.1.orderEmbOfFin (Finset.mem_powersetCard.mp T.2).2
        obtain ⟨j, -, hjv⟩ := Finset.mem_image.mp
          (by simpa [embT] using hvT : v ∈ Finset.univ.image embT)
        right
        refine ⟨hφ_self.1, fun m ↦ ?_, j, ?_⟩
        · dsimp only [Function.comp_apply, mkEdge, Sum.elim_inr, ψ]
          split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        · dsimp only [Function.comp_apply, mkEdge, Sum.elim_inr, ψ]
          rw [hjv]; exact ite_eq_right hvS₀
      · left
        refine ⟨hφ_other e (Finset.mem_product.mp hp).1 he_eq, fun j ↦ ?_⟩
        dsimp only [Function.comp_apply, mkEdge, Sum.elim_inr, ψ]
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    · rcases mem_boxPred_iff.mp hR with ⟨hL, _⟩ | ⟨_, hR_or⟩
      · exact hφ_self.2 hL
      · obtain ⟨j, hj⟩ := hR_or.2
        dsimp only [Function.comp_apply, mkEdge, Sum.elim_inr, ψ] at hj
        rw [ite_eq_left (Finset.orderEmbOfFin_mem S₀.1 _ j)] at hj
        exact hd hj
  have hprod_le_nrd : condNrd P Q k * Nat.choose k r ≤ nrd (boxPred P Q orD boolD) n := by
    have : Nonempty D := ⟨d₀⟩
    rw [← hH'_card]
    exact hH'_nr.card_le_nrd_of_le (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have hnr_le : n ^ r ≤ 4 ^ r * (Nat.choose k r * Nat.factorial r) := by
    calc n ^ r ≤ (4 * (k - r + 1)) ^ r := Nat.pow_le_pow_left (by omega) r
      _ = 4 ^ r * (k - r + 1) ^ r := Nat.mul_pow 4 (k - r + 1) r
      _ ≤ 4 ^ r * k.descFactorial r := Nat.mul_le_mul_left _ (descFactorial_ge_pow k r (by omega))
      _ = 4 ^ r * (Nat.choose k r * Nat.factorial r) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  have h16 : 4 ^ r * 4 ^ r = 16 ^ r := by rw [← Nat.mul_pow]
  calc condNrd P Q n * n ^ r
      ≤ (4 ^ r * condNrd P Q k) * (4 ^ r * (Nat.choose k r * Nat.factorial r)) :=
        Nat.mul_le_mul (condNrd_le_four_pow_mul_half P Q n hn) hnr_le
    _ = (16 ^ r * Nat.factorial r) * (condNrd P Q k * Nat.choose k r) := by
        calc _ = (4 ^ r * 4 ^ r) * (Nat.factorial r * (condNrd P Q k * Nat.choose k r)) := by ring
          _ = _ := by rw [h16]; ring
    _ ≤ (16 ^ r * Nat.factorial r) * nrd (boxPred P Q orD boolD) n :=
        Nat.mul_le_mul_left _ hprod_le_nrd

private lemma nrd_boxProd_le_mul_condNrd_pow {D : Type*} (d₀ d₁ : D)
    {r : ℕ} (hr_pos : 1 ≤ r) (P Q : Set (Fin r → D)) (hP : P.Nonempty) (hPQ : P ⊂ Q)
    (n : ℕ) (hn : 2 * r ≤ n) :
    let orD : Set (Fin r → D) := {x | (∀ i, x i = d₀ ∨ x i = d₁) ∧ ∃ i, x i = d₁}
    let boolD : Set (Fin r → D) := {x | ∀ i, x i = d₀ ∨ x i = d₁}
    nrd (boxPred P Q orD boolD) n ≤ (2 * r + 1) * (condNrd P Q n * n ^ r) := by
  classical
  intro orD boolD
  let R : Set (Fin r ⊕ Fin r → D) := boxPred P Q orD boolD
  let S : Set (Fin r ⊕ Fin r → D) := boxSup Q boolD
  have hRS : R ⊆ S := boxPred_subset_boxSup hPQ.subset (fun _ hx ↦ hx.1)
  let leftPart : (Fin r ⊕ Fin r → Fin n) → (Fin r → Fin n) := fun e i ↦ e (Sum.inl i)
  let rightPart : (Fin r ⊕ Fin r → Fin n) → (Fin r → Fin n) := fun e j ↦ e (Sum.inr j)
  have hRS_le : condNrd R S n ≤ condNrd P Q n * n ^ r := by
    obtain ⟨H, hH, hH_card⟩ := exists_isCondNonRedundant_card_eq_condNrd R S n
    rw [← hH_card]
    refine card_le_pow_mul_of_fiber_le H.edges rightPart fun s ↦ ?_
    let E_s := H.edges.filter (fun e ↦ rightPart e = s)
    have hinj : Set.InjOn leftPart E_s := fun e₁ he₁ e₂ he₂ heq ↦ funext fun k ↦ match k with
      | Sum.inl i => congr_fun heq i
      | Sum.inr j => (congr_fun (Finset.mem_filter.mp he₁).2 j).trans
          (congr_fun (Finset.mem_filter.mp he₂).2 j).symm
    let H_s : UniformHypergraph (Fin r) (Fin n) := { edges := E_s.image leftPart }
    have hHs_nr : IsCondNonRedundant P Q H_s := fun e₁' he₁' ↦ by
      obtain ⟨e₁, he₁_mem, rfl⟩ := Finset.mem_image.mp he₁'
      obtain ⟨he₁H, hr₁⟩ := Finset.mem_filter.mp he₁_mem
      obtain ⟨ψ, hother, hself⟩ := hH e₁ he₁H
      obtain ⟨⟨hψL_Q, hψL_nP⟩, ⟨_, hψR_nor⟩⟩ := mem_boxSup_sdiff_boxPred_iff.mp hself
      refine ⟨ψ, fun e₂' he₂' hne ↦ ?_, ⟨hψL_Q, hψL_nP⟩⟩
      obtain ⟨e₂, he₂_mem, rfl⟩ := Finset.mem_image.mp he₂'
      obtain ⟨he₂H, hr₂⟩ := Finset.mem_filter.mp he₂_mem
      rcases mem_boxPred_iff.mp (hother e₂ he₂H (fun heq ↦ hne (congrArg leftPart heq))) with
        ⟨hL_P, _⟩ | ⟨_, hR_or⟩
      · exact hL_P
      · exfalso; apply hψR_nor
        have hcomp : (ψ ∘ e₂) ∘ Sum.inr = (ψ ∘ e₁) ∘ Sum.inr :=
          funext fun j ↦ congrArg ψ (congr_fun (hr₂.trans hr₁.symm) j)
        rwa [← hcomp]
    exact (Finset.card_image_of_injOn hinj).symm.trans_le (le_condNrd_of_fin hHs_nr)
  have hS_le : nrd S n ≤ n * n ^ r := by
    obtain ⟨H, hH, hH_card⟩ := exists_isNonRedundant_card_eq_nrd S n
    rw [← hH_card]
    refine card_le_pow_mul_of_fiber_le H.edges leftPart fun s ↦ ?_
    let E_s := H.edges.filter (fun e ↦ leftPart e = s)
    by_cases hcard_le1 : E_s.card ≤ 1
    · exact hcard_le1.trans (by omega)
    have hbad_idx : ∀ e ∈ E_s, ∃ (ψ : Fin n → D) (j : Fin r),
        (∀ e' ∈ H.edges, e' ≠ e → ψ ∘ e' ∈ S) ∧
        ψ (rightPart e j) ≠ d₀ ∧ ψ (rightPart e j) ≠ d₁ := by
      intro e he
      obtain ⟨heH, hl_e⟩ := Finset.mem_filter.mp he
      obtain ⟨ψ, hother, hself⟩ := (isNonRedundant_iff S H).mp hH e heH
      obtain ⟨eₐ, heₐ, e_b, he_b, hne_ab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hcard_le1)
      obtain ⟨e', he', hne_e⟩ : ∃ e' ∈ E_s, e' ≠ e :=
        if h : eₐ = e then ⟨e_b, he_b, h ▸ hne_ab.symm⟩ else ⟨eₐ, heₐ, h⟩
      obtain ⟨he'H, hl_e'⟩ := Finset.mem_filter.mp he'
      have hL_Q : ψ ∘ (e ∘ Sum.inl) ∈ Q := by
        have hcomp : ψ ∘ (e ∘ Sum.inl) = ψ ∘ (e' ∘ Sum.inl) :=
          funext fun i ↦ congrArg ψ (congr_fun (hl_e.trans hl_e'.symm) i)
        rw [hcomp]; exact (mem_boxSup_iff.mp (hother e' he'H hne_e)).1
      have hnot_bool : ¬ (ψ ∘ (e ∘ Sum.inr) ∈ boolD) := fun hbool ↦
        hself (mem_boxSup_iff.mpr ⟨hL_Q, hbool⟩)
      dsimp only [boolD, Set.mem_ofPred_eq, Function.comp_apply] at hnot_bool
      push Not at hnot_bool
      obtain ⟨j, hj0, hj1⟩ := hnot_bool
      exact ⟨ψ, j, hother, hj0, hj1⟩
    let vOf : E_s → Fin n := fun e ↦ rightPart e.1 (hbad_idx e.1 e.2).choose_spec.choose
    have hv_inj : Function.Injective vOf := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hveq
      by_contra hne_sub
      obtain ⟨hother₁, hj0, hj1⟩ := (hbad_idx e₁ he₁).choose_spec.choose_spec
      have he₂S := hother₁ e₂ (Finset.mem_filter.mp he₂).1
        (fun heq ↦ hne_sub (Subtype.ext heq.symm))
      have hbool₂ := (mem_boxSup_iff.mp he₂S).2 (hbad_idx e₂ he₂).choose_spec.choose
      dsimp only [Function.comp_apply] at hbool₂
      change (hbad_idx e₁ he₁).choose (vOf ⟨e₂, he₂⟩) = d₀ ∨
        (hbad_idx e₁ he₁).choose (vOf ⟨e₂, he₂⟩) = d₁ at hbool₂
      rw [← hveq] at hbool₂
      rcases hbool₂ with h0 | h1
      · exact hj0 h0
      · exact hj1 h1
    have hle_univ := Finset.card_le_univ (Finset.univ.image vOf)
    rwa [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_coe,
      Fintype.card_fin] at hle_univ
  have hdiv_le : n / r ≤ condNrd P Q n := by
    simpa using div_card_le_condNrd hP (Set.exists_of_ssubset hPQ) n
  have hn_le_2r : n ≤ 2 * r * condNrd P Q n := by
    have hdiv_ge2 : 2 ≤ n / r := (Nat.le_div_iff_mul_le hr_pos).mpr (by omega)
    have hmod : n < r * (n / r + 1) := by
      have := Nat.div_add_mod n r; have := Nat.mod_lt n hr_pos; nlinarith
    have h1 : n ≤ r * (2 * (n / r)) := by nlinarith
    calc n ≤ 2 * r * (n / r) := by linarith
      _ ≤ 2 * r * condNrd P Q n := Nat.mul_le_mul_left _ hdiv_le
  calc nrd R n ≤ condNrd R S n + nrd S n := nrd_le_condNrd_add_nrd hRS n
    _ ≤ condNrd P Q n * n ^ r + n * n ^ r := Nat.add_le_add hRS_le hS_le
    _ ≤ condNrd P Q n * n ^ r + (2 * r * condNrd P Q n) * n ^ r :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hn_le_2r) _
    _ = (2 * r + 1) * (condNrd P Q n * n ^ r) := by ring

/-- For every arity `r : ℕ`, there exist constants `c₁, c₂ > 0` and threshold `N₀` (depending
only on `r`) such that for any domain `D` with two distinct elements `d₀ ≠ d₁` and any
nontrivial conditional predicate `P ⊂ Q ⊆ D^r` with `P` nonempty, the non-redundancy of
`R = (P × {d₀, d₁}^r) ∪ (Q × OR_r)` satisfies `nrd R n = Θ_r(condNrd P Q n * n^r)`. -/
theorem nrd_boxProd_orPred_theta (r : ℕ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ,
      ∀ {D : Type u} (d₀ d₁ : D), d₀ ≠ d₁ →
        ∀ (P Q : Set (Fin r → D)), P.Nonempty → P ⊂ Q →
          let orD : Set (Fin r → D) := {x | (∀ i, x i = d₀ ∨ x i = d₁) ∧ ∃ i, x i = d₁}
          let boolD : Set (Fin r → D) := {x | ∀ i, x i = d₀ ∨ x i = d₁}
          let R : Set (Fin r ⊕ Fin r → D) := boxPred P Q orD boolD
          ∀ n ≥ N₀,
            c₁ * ((condNrd P Q n : ℝ) * (n : ℝ) ^ r) ≤ (nrd R n : ℝ) ∧
              (nrd R n : ℝ) ≤ c₂ * ((condNrd P Q n : ℝ) * (n : ℝ) ^ r) := by
  refine ⟨1 / ((16 : ℝ) ^ r * (Nat.factorial r : ℝ)), by positivity,
    2 * (r : ℝ) + 1, by positivity, 4 * r + 2, ?_⟩
  intro D d₀ d₁ hd P Q hP hPQ orD boolD R n hn
  have hr_pos : 1 ≤ r := by
    by_contra hr0; have hr_eq : r = 0 := (by omega); subst hr_eq
    obtain ⟨x, hx⟩ := hP; obtain ⟨y, _, hyP⟩ := Set.exists_of_ssubset hPQ
    exact hyP ((funext fun i ↦ Fin.elim0 i : y = x) ▸ hx)
  refine ⟨?_, ?_⟩
  · have h1 : ((condNrd P Q n * n ^ r : ℕ) : ℝ) ≤
        (((16 ^ r * Nat.factorial r) * nrd R n : ℕ) : ℝ) := by
      exact_mod_cast condNrd_mul_pow_le_nrd_boxProd d₀ d₁ hd P Q n hn
    push_cast at h1; rwa [one_div, inv_mul_le_iff₀ (by positivity)]
  · have h2 : (nrd R n : ℝ) ≤ (((2 * r + 1) * (condNrd P Q n * n ^ r) : ℕ) : ℝ) := by
      exact_mod_cast nrd_boxProd_le_mul_condNrd_pow d₀ d₁ hr_pos P Q hP hPQ n (by omega)
    push_cast at h2; exact h2

end Papers.arxiv_2605_19055
