module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.BlowupAndRemoval
public import Papers.arxiv_2606_22828.ColoredThreeGraphs
public import Papers.arxiv_2606_22828.Preliminaries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum-Degree Reduction, Codegrees, and $\mathcal{P}$-Link Extension

Formalizes minimum-degree reduction, set-family codegree and injective-extension counting bounds,
and the $\mathcal{P}$-link extension lemma from Section 4.3 of `arXiv:2606.22828` under standard
Lean axioms:

1. **Minimum-degree reduction & blowup-removal bridge**: `min_degree_reduction`,
   `exists_tightCycleMinus_six_free_subhypergraph`.
2. **Codegrees & injective tuple bounds**: `setCodegree`, `card_inj_tuples_in_parts_ge`,
   `card_inj_ext_arc_mem_le`.
3. **Two-colored vertex links & $\mathcal{P}$-extension**: `vertexLinkColored`,
   `card_link_filter_eq_edge_filter`, `card_edges_vertexLinkColored_eq_degree`, `pExtensionSet`,
   `edges_containing_v_of_mem_pExtensionSet`, `p_extension`.

## Main declarations

- `Papers.arxiv_2606_22828.min_degree_reduction`,
  `Papers.arxiv_2606_22828.exists_tightCycleMinus_six_free_subhypergraph`
- `Papers.arxiv_2606_22828.setCodegree`,
  `Papers.arxiv_2606_22828.card_inj_tuples_in_parts_ge`,
  `Papers.arxiv_2606_22828.card_inj_ext_arc_mem_le`
- `Papers.arxiv_2606_22828.vertexLinkColored`,
  `Papers.arxiv_2606_22828.card_link_filter_eq_edge_filter`,
  `Papers.arxiv_2606_22828.card_edges_vertexLinkColored_eq_degree`,
  `Papers.arxiv_2606_22828.pExtensionSet`,
  `Papers.arxiv_2606_22828.edges_containing_v_of_mem_pExtensionSet`,
  `Papers.arxiv_2606_22828.p_extension`

## Source correspondence

Labels in `main.tex`:
- `\label{lem:min-degree-reduction}`: `min_degree_reduction`.
- `\label{lem:P-extension}`: `vertexLinkColored`, `pExtensionSet`,
  `edges_containing_v_of_mem_pExtensionSet`, `p_extension`.

## Formalization Notes

None.
-/

public section

open Finset Filter
open scoped symmDiff

namespace Papers.arxiv_2606_22828

open TauCeti TauCeti.UniformHypergraph

/-! ### 1. Minimum-degree reduction and blowup-removal bridge -/

private lemma not_embeds_induceSubtype {r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph r U} {G : UniformHypergraph r V} (hfree : ¬ F.Embeds G)
    (S : Finset V) : ¬ F.Embeds (G.induceSubtype S) := fun hemb ↦ by
  rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine hfree (embeds_iff.mpr ⟨fun u ↦ (f u).1, isEmbed_iff.mpr
    ⟨fun _ _ h ↦ hfinj (Subtype.ext h), isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  have hm := mem_edges_induceSubtype_iff.mp (isHom_iff.mp hfhom e he)
  rwa [show (e.image f).map (Function.Embedding.subtype _) = e.image (fun u ↦ (f u).1) by
    ext x; simp] at hm

private lemma card_edges_induceSubtype_erase_add_degree {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (G : UniformHypergraph r V) (v : V) :
    #(G.induceSubtype (univ.erase v)).edges + G.degree v = #G.edges := by
  rw [degree_def, incEdges_def]
  have hbij : #(G.induceSubtype (univ.erase v)).edges = #(G.edges.filter (v ∉ ·)) := by
    refine card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _))
      (fun e he ↦ mem_filter.mpr ⟨mem_edges_induceSubtype_iff.mp he, fun hv ↦ by
        rcases Finset.mem_map.mp hv with ⟨x, _, hxv⟩; exact (mem_erase.mp x.2).1 hxv⟩)
      (fun _ _ _ _ h ↦ (Finset.mapEmbedding (Function.Embedding.subtype _)).injective h)
      fun f hf ↦ ?_
    rcases mem_filter.mp hf with ⟨hfG, hvf⟩
    have hmap : (f.subtype (· ∈ univ.erase v)).map (Function.Embedding.subtype _) = f := by
      ext x; simp only [Finset.mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
        mem_erase, mem_univ, and_true, exists_and_left, exists_prop, exists_eq_right_right]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun hxv ↦ hvf (hxv ▸ hx)⟩⟩
    exact ⟨f.subtype (· ∈ univ.erase v), mem_edges_induceSubtype_iff.mpr (hmap.symm ▸ hfG), hmap⟩
  rw [hbij, add_comm, card_filter_add_card_filter_not]

private lemma card_edges_le_pow_four {V : Type*} [Fintype V]
    (G : UniformHypergraph 4 V) : #G.edges ≤ (Fintype.card V) ^ 4 := by
  classical
  have h1 : #G.edges ≤ (Fintype.card V).choose 4 := by
    rw [← card_univ, ← card_powersetCard]
    exact card_le_card fun e he ↦ mem_powersetCard.mpr ⟨subset_univ e, G.edge_card e he⟩
  exact h1.trans ((Nat.choose_le_descFactorial _ 4).trans (Nat.descFactorial_le_pow _ 4))

private lemma excess_le_of_gt_b4.{u} {k N : ℕ} (hk : 1 ≤ k)
    (hred : ∀ {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W] (G : UniformHypergraph 4 W),
      N ≤ Fintype.card W → ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds G →
      b4 (Fintype.card W) - b4 (Fintype.card W - 1) ≤ G.minDegree →
      b4 (Fintype.card W) ≤ #G.edges → IsCompleteOddBipartite G) :
    let N' : ℕ := max N 5
    ∀ (t : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (G : UniformHypergraph 4 V),
      Fintype.card V = N' + t → ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds G →
      b4 (N' + t) < #G.edges → (#G.edges : ℤ) - (b4 (N' + t) : ℤ) ≤ (N' : ℤ) ^ 4 - (t : ℤ) := by
  intro N' t; induction t with
  | zero =>
    intro V _ _ G hcard _ _
    have hcast : (#G.edges : ℤ) ≤ (N' : ℤ) ^ 4 := by
      have := card_edges_le_pow_four G; rw [hcard, add_zero] at this; exact_mod_cast this
    rw [Nat.cast_zero, sub_zero]
    linarith [show (0 : ℤ) ≤ (b4 (N' + 0) : ℤ) from Nat.cast_nonneg _]
  | succ t ih =>
    intro V _ _ G hcard hfree hgt
    have hN'5 : 5 ≤ N' := le_max_right N 5
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    by_cases hmindeg : b4 (Fintype.card V) - b4 (Fintype.card V - 1) ≤ G.minDegree
    · have hub := card_edges_le_b4_of_isCompleteOddBipartite
        (hred G ((le_max_left N 5).trans (by omega)) hfree hmindeg (by rw [hcard]; omega))
      rw [hcard] at hub; omega
    · have hex_v : ∃ v : V, G.degree v < b4 (N' + t + 1) - b4 (N' + t) := by
        by_contra hall; push Not at hall
        refine hmindeg (le_minDegree_of_forall_le_degree fun v ↦ ?_)
        have := hall v; rwa [show Fintype.card V = N' + t + 1 by omega,
          show N' + t + 1 - 1 = N' + t by omega]
      rcases hex_v with ⟨v, hv⟩; let G' := G.induceSubtype (univ.erase v)
      have hcard' : Fintype.card (univ.erase v) = N' + t := by
        rw [Fintype.card_coe, card_erase_of_mem (mem_univ v), card_univ, hcard]; omega
      have hsum : #G'.edges + G.degree v = #G.edges :=
        card_edges_induceSubtype_erase_add_degree G v
      have hb_mono : b4 (N' + t) ≤ b4 (N' + t + 1) := b4_mono (by omega)
      have hgt_add : b4 (N' + t + 1) < #G.edges := by simpa [Nat.add_assoc] using hgt
      have hgt' : b4 (N' + t) < #G'.edges := by omega
      have hstep : (#G.edges : ℤ) - (b4 (N' + t + 1) : ℤ) + 1 ≤
          (#G'.edges : ℤ) - (b4 (N' + t) : ℤ) := by
        have h1 : ((#G.edges - b4 (N' + t + 1) + 1 : ℕ) : ℤ) ≤
            ((#G'.edges - b4 (N' + t) : ℕ) : ℤ) := by
          exact_mod_cast (by omega : (#G.edges - b4 (N' + t + 1)) + 1 ≤ #G'.edges - b4 (N' + t))
        rwa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hgt_add.le, Nat.cast_sub hgt'.le] at h1
      have hih := ih G' hcard' (not_embeds_induceSubtype hfree _) hgt'
      rw [show N' + (t + 1) = N' + t + 1 by omega, Nat.cast_add, Nat.cast_one]; linarith

/-- Minimum-degree reduction: if every sufficiently large $C_{4k+2}^{4-}$-free $4$-graph with
`#G.edges ≥ b4 n` and `G.minDegree ≥ b4 n - b4 (n - 1)` is complete odd-bipartite, then every
sufficiently large $C_{4k+2}^{4-}$-free $4$-graph `H` with `#H.edges ≥ b4 n` is complete
odd-bipartite with `#H.edges = b4 n`, and `ex(n, C_{4k+2}^{4-}) = b4 n` for all `n ≥ N₁`. -/
theorem min_degree_reduction.{u} {k : ℕ} (hk : 1 ≤ k)
    (hred : ∃ N : ℕ,
      ∀ {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W] (G : UniformHypergraph 4 W),
        N ≤ Fintype.card W → ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds G →
        b4 (Fintype.card W) - b4 (Fintype.card W - 1) ≤ G.minDegree →
        b4 (Fintype.card W) ≤ #G.edges → IsCompleteOddBipartite G) :
    ∃ N₁ : ℕ,
      (∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
        N₁ ≤ Fintype.card V → ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H →
        b4 (Fintype.card V) ≤ #H.edges →
        IsCompleteOddBipartite H ∧ #H.edges = b4 (Fintype.card V)) ∧
      (∀ n ≥ N₁,
        singleTuranNumber (tightCycleMinus 4 (4 * k + 2) (by omega)) n = b4 n) := by
  rcases hred with ⟨N, hN⟩; let N' : ℕ := max N 5
  have hub : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : UniformHypergraph 4 V),
      N' + N' ^ 4 ≤ Fintype.card V → ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds G →
      #G.edges ≤ b4 (Fintype.card V) := by
    intro V _ _ G hn hfree; by_contra hlt; push Not at hlt
    let t : ℕ := Fintype.card V - N'; have hcard : Fintype.card V = N' + t := by omega
    rw [hcard] at hlt
    have hex := excess_le_of_gt_b4 hk hN t G hcard hfree hlt
    have ht_int : (N' : ℤ) ^ 4 ≤ (t : ℤ) := by exact_mod_cast (by omega : N' ^ 4 ≤ t)
    have hgt_int : (b4 (N' + t) : ℤ) < (#G.edges : ℤ) := by exact_mod_cast hlt
    linarith
  refine ⟨N' + N' ^ 4 + 1, ?_, ?_⟩
  · intro V _ _ H hn₁ hfree hge
    have heq : #H.edges = b4 (Fintype.card V) := le_antisymm (hub H (by omega) hfree) hge
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hmindeg : b4 (Fintype.card V) - b4 (Fintype.card V - 1) ≤ H.minDegree := by
      refine le_minDegree_of_forall_le_degree fun v ↦ ?_; by_contra hlt_deg; push Not at hlt_deg
      let H' := H.induceSubtype (univ.erase v)
      have hcard' : Fintype.card (univ.erase v) = Fintype.card V - 1 := by
        rw [Fintype.card_coe, card_erase_of_mem (mem_univ v), card_univ]
      have hle' := hub H' (by omega) (not_embeds_induceSubtype hfree _); rw [hcard'] at hle'
      have hsum : #H'.edges + H.degree v = #H.edges :=
        card_edges_induceSubtype_erase_add_degree H v
      have hb_mono : b4 (Fintype.card V - 1) ≤ b4 (Fintype.card V) := b4_mono (by omega)
      omega
    exact ⟨hN H ((le_max_left N 5).trans (by omega)) hfree hmindeg hge, heq⟩
  · intro n hn₁; refine le_antisymm ?_ (b4_le_singleTuranNumber_tightCycleMinus hk n)
    have hnot_emp : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds (empty 4 (Fin n)) := by
      intro hemb; rcases embeds_iff.mp hemb with ⟨f, hf⟩
      have hcard_e := card_edges_tightCycleMinus (r := 4) (m := 4 * k + 2) (by decide) (by omega)
      rcases card_pos.mp (by omega : 0 < #(tightCycleMinus 4 (4 * k + 2) (by omega)).edges) with
        ⟨e, he⟩
      exact absurd (isHom_iff.mp (isEmbed_iff.mp hf).2 e he) (by simp)
    rcases exists_not_embeds_card_edges_eq_singleTuranNumber hnot_emp with ⟨G₀, hfree₀, hcard₀⟩
    let G₁ : UniformHypergraph 4 (ULift.{u} (Fin n)) := G₀.mapEquiv Equiv.ulift.symm
    have hcard₁ : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    have hfree₁ : ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds G₁ := fun hemb ↦ by
      rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
      refine hfree₀ (embeds_iff.mpr ⟨Equiv.ulift ∘ f, isEmbed_iff.mpr
        ⟨Equiv.ulift.injective.comp hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
      have hm := isHom_iff.mp hfhom e he; rw [mem_mapEquiv_edges_iff] at hm
      convert hm using 1; ext x; simp [ULift.ext_iff]
    have hub₁ := hub G₁ (by rw [hcard₁]; omega) hfree₁
    rwa [card_edges_mapEquiv, hcard₀, hcard₁] at hub₁

/-- Blowup-removal bridge from $C_{4k+2}^{4-}$-free hypergraphs to dense $C_6^{4-}$-free
subhypergraphs. -/
theorem exists_tightCycleMinus_six_free_subhypergraph.{u} {k : ℕ} (hk : 1 ≤ k)
    {ε₄ ρ : ℝ} (hε₄ : 0 < ε₄) (hρ : 0 < ρ) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V),
      N₀ ≤ Fintype.card V → ¬ (tightCycleMinus 4 (4 * k + 2) (by omega)).Embeds H →
      b4 (Fintype.card V) ≤ #H.edges →
      ∃ H₀ : UniformHypergraph 4 V,
        H₀.edges ⊆ H.edges ∧ ¬ (tightCycleMinus 4 6 (by decide)).Embeds H₀ ∧
        (H.editDist H₀ : ℝ) ≤ (ε₄ / 2) * (Fintype.card V : ℝ) ^ 4 ∧
        (1 / 2 - ρ) * ((Fintype.card V).choose 4 : ℝ) ≤ (#H₀.edges : ℝ) := by
  let η : ℝ := min (ε₄ / 2) (ρ / 96)
  obtain ⟨N_rem, hrem⟩ := exists_free_subhypergraph_of_blowup_free.{u, 0}
    (tightCycleMinus 4 6 (by decide)) hk (lt_min (by positivity) (by positivity) : 0 < η)
  rcases eventually_atTop.mp (tendsto_b4_div_choose.eventually
    (lt_mem_nhds (by linarith : (1 / 2 - ρ / 2 : ℝ) < 1 / 2))) with ⟨N_b4, hb4_ev⟩
  refine ⟨max 10 (max N_rem N_b4), fun {V} _ _ H hn hfree hb4_le ↦ ?_⟩
  set n : ℕ := Fintype.card V; have hn10 : 10 ≤ n := (le_max_left 10 _).trans hn
  have hnot_blow : ¬ ((tightCycleMinus 4 6 (by decide)).uniformBlowup k).Embeds H := fun hemb ↦
    hfree <| embeds_iff.mpr <| by
      rcases embeds_iff.mp (tightCycleMinus_embeds_blowup_tightCycleMinus_six hk) with ⟨f₁, hf₁⟩
      rcases embeds_iff.mp hemb with ⟨f₂, hf₂⟩; exact ⟨f₂ ∘ f₁, hf₂.comp hf₁⟩
  obtain ⟨H₀, hsub, hfree₀, hsdiff⟩ := hrem H
    ((le_max_left N_rem N_b4).trans ((le_max_right 10 _).trans hn)) hnot_blow
  have hedit_eq : H.editDist H₀ = #(H.edges \ H₀.edges) := by
    rw [editDist_def, Finset.symmDiff_def, sdiff_eq_empty_iff_subset.mpr hsub, union_empty]
  have hb4_low : (1 / 2 - ρ / 2) * (n.choose 4 : ℝ) ≤ (b4 n : ℝ) :=
    ((lt_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega) : (0 : ℝ) < _)).mp
      (hb4_ev n ((le_max_right N_rem N_b4).trans ((le_max_right 10 _).trans hn)))).le
  have hpow4_le : (n : ℝ) ^ 4 ≤ 48 * (n.choose 4 : ℝ) := by
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hn10
    have h24 : 24 * (m + 10).choose 4 = (m + 10) * (m + 9) * (m + 8) * (m + 7) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (m + 10) 4
      have hd : (m + 10).descFactorial 4 = (m + 10) * (m + 9) * (m + 8) * (m + 7) := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one]
        rw [show m + 10 - 3 = m + 7 by omega, show m + 10 - 2 = m + 8 by omega,
          show m + 10 - 1 = m + 9 by omega, Nat.sub_zero]; ring
      rw [hd, show (4 : ℕ).factorial = 24 by decide] at h; omega
    have h48_nat : (m + 10) ^ 4 ≤ 48 * (m + 10).choose 4 := by
      have hpoly : 2 * ((m + 10) * (m + 9) * (m + 8) * (m + 7)) =
          (m + 10) ^ 4 + (m ^ 4 + 28 * m ^ 3 + 262 * m ^ 2 + 828 * m + 80) := by ring
      omega
    rw [hm_eq]; exact_mod_cast h48_nat
  have hcard_eq : (#(H.edges \ H₀.edges) : ℝ) + (#H₀.edges : ℝ) = (#H.edges : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  have hsdiff_rho : (#(H.edges \ H₀.edges) : ℝ) ≤ (ρ / 2) * (n.choose 4 : ℝ) := by
    have h1 : (#(H.edges \ H₀.edges) : ℝ) ≤ (ρ / 96) * (n : ℝ) ^ 4 :=
      hsdiff.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    nlinarith
  refine ⟨H₀, hsub, hfree₀, ?_,
    by linarith [show (b4 n : ℝ) ≤ (#H.edges : ℝ) by exact_mod_cast hb4_le]⟩
  rw [hedit_eq]; exact hsdiff.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))

/-! ### 2. Set-family codegrees and injective tuple counting -/

/-- The codegree `d_{\mathcal{F}}(S) = #{E ∈ \mathcal{F} | S ⊆ E}` of a subset `S` in a finite
set family `\mathcal{F}`. -/
def setCodegree {V : Type*} [DecidableEq V] (ℱ : Finset (Finset V)) (S : Finset V) : ℕ :=
  #(ℱ.filter (S ⊆ ·))

/-- Definitional unfolding of `setCodegree ℱ S`. -/
lemma setCodegree_def {V : Type*} [DecidableEq V] (ℱ : Finset (Finset V)) (S : Finset V) :
    setCodegree ℱ S = #(ℱ.filter (S ⊆ ·)) := by rfl

/-- The codegree of `∅` in `ℱ` equals `#ℱ`. -/
@[simp, grind =] lemma setCodegree_empty {V : Type*} [DecidableEq V] (ℱ : Finset (Finset V)) :
    setCodegree ℱ ∅ = #ℱ := by simp [setCodegree_def]

/-- The codegree of `{v}` in `ℱ` equals `#(ℱ.filter (v ∈ ·))`. -/
@[simp, grind =] lemma setCodegree_singleton {V : Type*} [DecidableEq V]
    (ℱ : Finset (Finset V)) (v : V) :
    setCodegree ℱ {v} = #(ℱ.filter (v ∈ ·)) := by simp [setCodegree_def, singleton_subset_iff]

/-- Codegree is antitone in the subset `S`. -/
lemma setCodegree_anti {V : Type*} [DecidableEq V] (ℱ : Finset (Finset V))
    {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) : setCodegree ℱ S₂ ≤ setCodegree ℱ S₁ :=
  card_le_card fun _ hE ↦ mem_filter.mpr ⟨(mem_filter.mp hE).1, hsub.trans (mem_filter.mp hE).2⟩

private def validTuples {V : Type*} [Fintype V] [DecidableEq V] :
    (r : ℕ) → (Fin r → Finset V) → Finset V → Finset (Fin r → V)
  | 0, _, _ => univ
  | r + 1, S, forb =>
    (validTuples r (fun i ↦ S i.succ) forb).biUnion fun g ↦
      ((S 0 \ (forb ∪ univ.image g)).attach).image fun x ↦ Fin.cons x.1 g

private lemma mem_validTuples_iff {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ {r : ℕ} {S : Fin r → Finset V} {forb : Finset V} {f : Fin r → V},
      f ∈ validTuples r S forb ↔
        Function.Injective f ∧ (∀ i : Fin r, f i ∈ S i) ∧ ∀ i : Fin r, f i ∉ forb
  | 0, _, _, _ => by
    simp only [validTuples, mem_univ, true_iff]
    exact ⟨fun i _ _ ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | r + 1, S, forb, f => by
    simp only [validTuples, mem_biUnion, Finset.mem_image, mem_attach, true_and]
    constructor
    · rintro ⟨g, hg, x, rfl⟩
      rcases mem_validTuples_iff.mp hg with ⟨hginj, hgS, hgforb⟩
      rcases mem_sdiff.mp x.2 with ⟨hxS, hx_not⟩; rw [mem_union, Finset.mem_image] at hx_not
      refine ⟨fun i j ↦ ?_, Fin.cases hxS hgS, Fin.cases (fun h ↦ hx_not (Or.inl h)) hgforb⟩
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
      · rfl
      · simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exact absurd (Or.inr ⟨j', mem_univ _, hij.symm⟩) hx_not
      · simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exact absurd (Or.inr ⟨i', mem_univ _, hij⟩) hx_not
      · simp only [Fin.cons_succ] at hij; exact congrArg Fin.succ (hginj hij)
    · rintro ⟨hfinj, hfS, hfforb⟩
      refine ⟨fun i ↦ f i.succ, mem_validTuples_iff.mpr
        ⟨fun _ _ h ↦ Fin.succ_injective _ (hfinj h), fun i ↦ hfS i.succ, fun i ↦ hfforb i.succ⟩,
        ⟨f 0, mem_sdiff.mpr ⟨hfS 0, ?_⟩⟩, Fin.cons_self_tail f⟩
      rw [mem_union, Finset.mem_image]; rintro (hf0 | ⟨i, _, hi⟩)
      · exact hfforb 0 hf0
      · exact absurd (hfinj hi) (Fin.succ_ne_zero i)

private lemma card_validTuples_ge {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (r : ℕ) (S : Fin r → Finset V) (forb : Finset V) (M : ℕ),
      (∀ i : Fin r, M + #forb + r ≤ #(S i)) → M ^ r ≤ #(validTuples r S forb)
  | 0, _, _, _, _ => by simp [validTuples]
  | r + 1, S, forb, M, hM => by
    simp only [validTuples]
    have hdisj : ((validTuples r (fun i ↦ S i.succ) forb : Finset (Fin r → V)) :
        Set (Fin r → V)).PairwiseDisjoint (fun g : Fin r → V ↦
          ((S 0 \ (forb ∪ univ.image g)).attach).image
            (fun x ↦ (Fin.cons x.1 g : Fin (r + 1) → V))) := by
      intro g₁ _ g₂ _ hne; rw [Function.onFun, disjoint_left]; intro f hf₁ hf₂
      rcases Finset.mem_image.mp hf₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hf₂ with ⟨_, _, hEq⟩
      exact hne (funext fun i ↦ (by simpa using congr_fun hEq i.succ : g₂ i = g₁ i).symm)
    rw [card_biUnion hdisj]
    have hterm : ∀ g ∈ validTuples r (fun i ↦ S i.succ) forb,
        M ≤ #(((S 0 \ (forb ∪ univ.image g)).attach).image
          (fun x ↦ (Fin.cons x.1 g : Fin (r + 1) → V))) := fun g _ ↦ by
      rw [card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (by simpa using congr_fun h 0)),
        card_attach]
      have hsub_le : #(forb ∪ univ.image g) ≤ #forb + r :=
        (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans_eq (by simp)) _)
      have hS0 := hM 0; have hsdiff := le_card_sdiff (forb ∪ univ.image g) (S 0); omega
    have hih := card_validTuples_ge r (fun i ↦ S i.succ) forb M fun i ↦ by have := hM i.succ; omega
    calc M ^ (r + 1) = M ^ r * M := by ring
      _ ≤ #(validTuples r (fun i ↦ S i.succ) forb) * M := Nat.mul_le_mul_right M hih
      _ = ∑ _g ∈ validTuples r (fun i ↦ S i.succ) forb, M := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum hterm

/-- Lower bound on the number of injective extensions of a fixed partial injection `f₀` on `S₀` to
all of `Fin m` with prescribed target sets `part : Fin m → Finset V` outside `S₀`. -/
theorem card_inj_tuples_in_parts_ge {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (S₀ : Finset (Fin m)) (f₀ : Fin m → V) (hinj₀ : Set.InjOn f₀ S₀)
    (part : Fin m → Finset V) (M : ℕ) (hM : ∀ i : Fin m, i ∉ S₀ → M + m ≤ #(part i)) :
    M ^ (m - #S₀) ≤ #(univ.filter fun f : Fin m → V ↦
        Function.Injective f ∧ (∀ i ∈ S₀, f i = f₀ i) ∧ ∀ i ∉ S₀, f i ∈ part i) := by
  let R := {i : Fin m // i ∉ S₀}
  have hcR : Fintype.card R = m - #S₀ := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let eR : Fin (m - #S₀) ≃ R := (Fintype.equivFinOfCardEq hcR).symm
  let forb : Finset V := S₀.image f₀
  have hforb_le : #forb ≤ #S₀ := Finset.card_image_le
  have hS₀_le : #S₀ ≤ m := (card_le_univ S₀).trans_eq (Fintype.card_fin m)
  refine (card_validTuples_ge (m - #S₀) (fun j ↦ part (eR j).1) forb M fun j ↦ by
      have := hM (eR j).1 (eR j).2; omega).trans (card_le_card_of_injOn
    (fun g : Fin (m - #S₀) → V ↦ fun i : Fin m ↦ if hi : i ∈ S₀ then f₀ i else g (eR.symm ⟨i, hi⟩))
    (fun g hg ↦ ?_) (fun g₁ _ g₂ _ hEq ↦ ?_))
  · rcases mem_validTuples_iff.mp (mem_coe.mp hg) with ⟨hginj, hgS, hgforb⟩
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, fun i₁ i₂ hEq ↦ ?_, fun i hi ↦ by simp [hi], fun i hi ↦ ?_⟩
    · by_cases h1 : i₁ ∈ S₀ <;> by_cases h2 : i₂ ∈ S₀ <;> simp only [h1, h2, ↓reduceDIte] at hEq
      · exact hinj₀ h1 h2 hEq
      · exact absurd (mem_image_of_mem f₀ h1) (hEq ▸ hgforb (eR.symm ⟨i₂, h2⟩))
      · exact absurd (mem_image_of_mem f₀ h2) (hEq.symm ▸ hgforb (eR.symm ⟨i₁, h1⟩))
      · exact congrArg Subtype.val (eR.symm.injective (hginj hEq))
    · simp only [hi, ↓reduceDIte]; have h1 := hgS (eR.symm ⟨i, hi⟩); rwa [eR.apply_symm_apply] at h1
  · funext j; have hj : (eR j).1 ∉ S₀ := (eR j).2; have h := congr_fun hEq (eR j).1
    simp only [hj, ↓reduceDIte] at h; rwa [eR.symm_apply_apply j] at h

/-- Upper bound on the number of injective extensions of a fixed partial injection `f₀` on `S₀` to
all of `Fin m` that map a given `4`-element subset `A₀` into a `4`-uniform family `ℱ`. -/
theorem card_inj_ext_arc_mem_le {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (ℱ : Finset (Finset V)) (hℱ : ∀ E ∈ ℱ, #E = 4)
    (S₀ : Finset (Fin m)) (f₀ : Fin m → V) (hinj₀ : Set.InjOn f₀ S₀)
    (A₀ : Finset (Fin m)) (hA₀ : #A₀ = 4) :
    #(univ.filter fun f : Fin m → V ↦
      Function.Injective f ∧ (∀ i ∈ S₀, f i = f₀ i) ∧ A₀.image f ∈ ℱ) ≤
      setCodegree ℱ ((A₀ ∩ S₀).image f₀) * (#(A₀ \ S₀)).factorial *
        (Fintype.card V) ^ (m - #(S₀ ∪ A₀)) := by
  let I := A₀ ∩ S₀; let R := A₀ \ S₀; let T := I.image f₀
  let U_rest := {i : Fin m // i ∉ S₀ ∪ A₀}; let ℱ_T := ℱ.filter (T ⊆ ·)
  have hT_card : #T = #I := card_image_of_injOn (hinj₀.mono inter_subset_right)
  have hIR_card : #I + #R = 4 := by rw [← hA₀]; exact card_inter_add_card_sdiff A₀ S₀
  have hU_card : Fintype.card U_rest = m - #(S₀ ∪ A₀) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hE_sdiff : ∀ E ∈ ℱ_T, Fintype.card {y : V // y ∈ E \ T} = #R := fun E hE ↦ by
    rcases mem_filter.mp hE with ⟨hEℱ, hTE⟩
    rw [Fintype.card_coe, card_sdiff_of_subset hTE, hℱ E hEℱ, hT_card]; omega
  let eE : ∀ E : ℱ_T, R ≃ {y : V // y ∈ E.1 \ T} := fun E ↦
    (Fintype.equivFinOfCardEq (Fintype.card_coe R)).trans
      (Fintype.equivFinOfCardEq (hE_sdiff E.1 E.2)).symm
  let Target := Σ E : ℱ_T, (R ≃ R) × (U_rest → V)
  have hTarget_card : Fintype.card Target =
      setCodegree ℱ T * (#R).factorial * (Fintype.card V) ^ (m - #(S₀ ∪ A₀)) := by
    rw [Fintype.card_sigma, sum_const, card_univ, Fintype.card_coe, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_coe, Fintype.card_fun, hU_card, setCodegree_def,
      smul_eq_mul, mul_assoc]
  rw [← hTarget_card]
  let ExtSet := univ.filter fun f : Fin m → V ↦
    Function.Injective f ∧ (∀ i ∈ S₀, f i = f₀ i) ∧ A₀.image f ∈ ℱ
  have hex_to : ∀ f : ExtSet, ∃ z : Target,
      (∀ i (hiR : i ∈ R), ((eE z.1) (z.2.1 ⟨i, hiR⟩)).1 = f.1 i) ∧
      (∀ i (hiU : i ∉ S₀ ∪ A₀), z.2.2 ⟨i, hiU⟩ = f.1 i) := by
    intro ⟨f, hf⟩; rcases (mem_filter.mp hf).2 with ⟨hfinj, hfS, hfA⟩
    have hTE : T ⊆ A₀.image f := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨i, hiI, rfl⟩
      exact Finset.mem_image.mpr ⟨i, (mem_inter.mp hiI).1, hfS i (mem_inter.mp hiI).2⟩
    let E : ℱ_T := ⟨A₀.image f, mem_filter.mpr ⟨hfA, hTE⟩⟩
    have hR_mem : ∀ i : R, f i.1 ∈ E.1 \ T := fun ⟨i, hiR⟩ ↦
      mem_sdiff.mpr ⟨mem_image_of_mem f (mem_sdiff.mp hiR).1, fun hyT ↦ by
        rcases Finset.mem_image.mp hyT with ⟨j, hjI, hjf⟩
        have hji : j = i := hfinj ((hfS j (mem_inter.mp hjI).2).trans hjf)
        exact (mem_sdiff.mp hiR).2 (hji ▸ (mem_inter.mp hjI).2)⟩
    let gR : R → {y : V // y ∈ E.1 \ T} := fun i ↦ ⟨f i.1, hR_mem i⟩
    have hgR_bij : Function.Bijective gR := (Fintype.bijective_iff_injective_and_card gR).mpr
      ⟨fun _ _ h ↦ Subtype.ext (hfinj (congrArg Subtype.val h)),
        by rw [Fintype.card_coe, hE_sdiff E.1 E.2]⟩
    refine ⟨⟨E, (Equiv.ofBijective gR hgR_bij).trans (eE E).symm, fun u ↦ f u.1⟩,
      fun i hiR ↦ by simp [gR], fun _ _ ↦ rfl⟩
  choose toTarget hto_R hto_U using hex_to
  have hto_inj : Function.Injective toTarget := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq ↦ by
    rcases (mem_filter.mp hf₁).2 with ⟨_, hf₁S, _⟩
    rcases (mem_filter.mp hf₂).2 with ⟨_, hf₂S, _⟩
    apply Subtype.ext; funext i; by_cases hiS : i ∈ S₀
    · exact (hf₁S i hiS).trans (hf₂S i hiS).symm
    · by_cases hiA : i ∈ A₀
      · have h1 := hto_R ⟨f₁, hf₁⟩ i (mem_sdiff.mpr ⟨hiA, hiS⟩); rw [hEq] at h1
        exact h1.symm.trans (hto_R ⟨f₂, hf₂⟩ i (mem_sdiff.mpr ⟨hiA, hiS⟩))
      · have hiU : i ∉ S₀ ∪ A₀ := by simp [hiS, hiA]
        have h1 := hto_U ⟨f₁, hf₁⟩ i hiU; rw [hEq] at h1
        exact h1.symm.trans (hto_U ⟨f₂, hf₂⟩ i hiU)
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective toTarget hto_inj

/-! ### 3. Two-colored vertex link and $\mathcal{P}$-extension (Lemma 4.10) -/

/-- The induced two-colored `3`-uniform link hypergraph `L_H(v)` on `{u : V // u ≠ v}` with color
classes `partA = A.subtype (· ≠ v)` and `partB = B.subtype (· ≠ v)`. -/
def vertexLinkColored {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (v : V) (A B : Finset V) (hdisj : Disjoint A B)
    (hunion : A ∪ B = univ.erase v) : TwoColoredThreeGraph {u : V // u ≠ v} where
  graph :=
    { edges := ((univ : Finset {u : V // u ≠ v}).powersetCard 3).filter fun T ↦
        insert v (T.map (Function.Embedding.subtype _)) ∈ H.edges
      edge_card := fun _ hT ↦ (mem_powersetCard.mp (mem_filter.mp hT).1).2 }
  partA := A.subtype (· ≠ v)
  partB := B.subtype (· ≠ v)
  disjoint_parts := disjoint_left.mpr fun _ hxA hxB ↦
    disjoint_left.mp hdisj (mem_subtype.mp hxA) (mem_subtype.mp hxB)
  mem_parts := fun x ↦ by
    rcases mem_union.mp (hunion.symm ▸ mem_erase.mpr ⟨x.2, mem_univ _⟩) with hxA | hxB
    · exact Or.inl (mem_subtype.mpr hxA)
    · exact Or.inr (mem_subtype.mpr hxB)

/-- First color class of `vertexLinkColored H v A B hdisj hunion`. -/
@[simp, grind =] lemma vertexLinkColored_partA {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {v : V} {A B : Finset V} {hdisj : Disjoint A B}
    {hunion : A ∪ B = univ.erase v} :
    (vertexLinkColored H v A B hdisj hunion).partA = A.subtype (· ≠ v) := by rfl

/-- Second color class of `vertexLinkColored H v A B hdisj hunion`. -/
@[simp, grind =] lemma vertexLinkColored_partB {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {v : V} {A B : Finset V} {hdisj : Disjoint A B}
    {hunion : A ∪ B = univ.erase v} :
    (vertexLinkColored H v A B hdisj hunion).partB = B.subtype (· ≠ v) := by rfl

/-- Membership characterization for hyperedges of `vertexLinkColored H v A B hdisj hunion`. -/
@[simp, grind =] lemma mem_edges_vertexLinkColored_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {v : V} {A B : Finset V} {hdisj : Disjoint A B}
    {hunion : A ∪ B = univ.erase v} {T : Finset {u : V // u ≠ v}} :
    T ∈ (vertexLinkColored H v A B hdisj hunion).graph.edges ↔
      insert v (T.map (Function.Embedding.subtype _)) ∈ H.edges := by
  simp only [vertexLinkColored, mem_filter, mem_powersetCard, subset_univ, true_and,
    and_iff_right_iff_imp]
  intro hins
  have hnotv : v ∉ T.map (Function.Embedding.subtype _) := fun hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨x, _, hxv⟩; exact x.2 hxv
  have hcard := H.edge_card _ hins; rw [card_insert_of_notMem hnotv, card_map] at hcard; omega

/-- Bijective counting bridge between `3`-element link subsets satisfying `P` and `4`-element
members of `ℱ` containing `v`. -/
lemma card_link_filter_eq_edge_filter {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (ℱ : Finset (Finset V)) (hℱ : ∀ E ∈ ℱ, #E = 4)
    (P : Finset {u : V // u ≠ v} → Prop) [DecidablePred P]
    (hiff : ∀ T : Finset {u : V // u ≠ v}, #T = 3 →
      (P T ↔ insert v (T.map (Function.Embedding.subtype _)) ∈ ℱ)) :
    #(((univ : Finset {u : V // u ≠ v}).powersetCard 3).filter P) = #(ℱ.filter (v ∈ ·)) := by
  have hnot : ∀ U : Finset {u : V // u ≠ v}, v ∉ U.map (Function.Embedding.subtype _) :=
    fun _ hv ↦ by rcases Finset.mem_map.mp hv with ⟨x, _, hxv⟩; exact x.2 hxv
  refine card_bij (fun T _ ↦ insert v (T.map (Function.Embedding.subtype _))) ?_ ?_ ?_
  · intro T hT; rcases mem_filter.mp hT with ⟨hT3, hPT⟩
    exact mem_filter.mpr ⟨(hiff T (mem_powersetCard.mp hT3).2).mp hPT, mem_insert_self v _⟩
  · intro T₁ _ T₂ _ hEq
    have hmap : T₁.map (Function.Embedding.subtype _) = T₂.map (Function.Embedding.subtype _) := by
      simpa [erase_insert (hnot T₁), erase_insert (hnot T₂)] using
        congrArg (fun S : Finset V ↦ S.erase v) hEq
    exact (Finset.mapEmbedding (Function.Embedding.subtype _)).injective hmap
  · intro E hE; rcases mem_filter.mp hE with ⟨hEℱ, hvE⟩
    let T : Finset {u : V // u ≠ v} := (E.erase v).subtype (· ≠ v)
    have hmap : insert v (T.map (Function.Embedding.subtype _)) = E := by
      ext x; rw [mem_insert, Finset.mem_map]; by_cases hxv : x = v
      · subst hxv; simp [hvE]
      · simp only [hxv, false_or]
        exact ⟨fun ⟨_, hy, hEq⟩ ↦ hEq ▸ (Finset.mem_erase.mp (Finset.mem_subtype.mp hy)).2,
          fun hxE ↦ ⟨⟨x, hxv⟩, mem_subtype.mpr (mem_erase.mpr ⟨hxv, hxE⟩), rfl⟩⟩
    have hT3 : #T = 3 := by
      have hc := hℱ E hEℱ; rw [← hmap, card_insert_of_notMem (hnot T), card_map] at hc; omega
    exact ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT3⟩,
      (hiff T hT3).mpr (hmap.symm ▸ hEℱ)⟩, hmap⟩

/-- Number of hyperedges in `vertexLinkColored H v A B` equals `H.degree v`. -/
theorem card_edges_vertexLinkColored_eq_degree {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (v : V) (A B : Finset V) (hdisj : Disjoint A B)
    (hunion : A ∪ B = univ.erase v) :
    #(vertexLinkColored H v A B hdisj hunion).graph.edges = H.degree v := by
  rw [degree_def, incEdges_def]
  exact card_link_filter_eq_edge_filter v H.edges H.edge_card _ fun _ _ ↦ Iff.rfl

/-- The finset of labeled embeddings `f : Fin (4 * k + 2) → V` of $C_{4k+2}^{4-}$ into `H`
extending a color-preserving copy `ψ` of `configP i` in the vertex link of `v`. -/
noncomputable def pExtensionSet {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (v : V) {k : ℕ} (hk : 1 ≤ k)
    (ψ : Fin 5 → {u : V // u ≠ v}) : Finset (Fin (4 * k + 2) → V) := by
  classical
  exact univ.filter fun f : Fin (4 * k + 2) → V ↦
    (tightCycleMinus 4 (4 * k + 2) (by omega)).IsEmbed H f ∧
    f ⟨4 * k + 2 - 1, by omega⟩ = v ∧ f ⟨4 * k + 2 - 2, by omega⟩ = (ψ 0).1 ∧
    f ⟨0, by omega⟩ = (ψ 1).1 ∧ f ⟨4 * k + 2 - 3, by omega⟩ = (ψ 2).1 ∧
    f ⟨1, by omega⟩ = (ψ 3).1 ∧ f ⟨4 * k + 2 - 4, by omega⟩ = (ψ 4).1

/-- Definitional unfolding of `pExtensionSet H v hk ψ`. -/
lemma pExtensionSet_def {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (v : V) {k : ℕ} (hk : 1 ≤ k)
    (ψ : Fin 5 → {u : V // u ≠ v}) :
    pExtensionSet H v hk ψ = by
      classical
      exact univ.filter fun f : Fin (4 * k + 2) → V ↦
        (tightCycleMinus 4 (4 * k + 2) (by omega)).IsEmbed H f ∧
        f ⟨4 * k + 2 - 1, by omega⟩ = v ∧ f ⟨4 * k + 2 - 2, by omega⟩ = (ψ 0).1 ∧
        f ⟨0, by omega⟩ = (ψ 1).1 ∧ f ⟨4 * k + 2 - 3, by omega⟩ = (ψ 2).1 ∧
        f ⟨1, by omega⟩ = (ψ 3).1 ∧ f ⟨4 * k + 2 - 4, by omega⟩ = (ψ 4).1 := by rfl

/-- Membership characterization for `pExtensionSet H v hk ψ`. -/
@[simp, grind =] lemma mem_pExtensionSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {v : V} {k : ℕ} {hk : 1 ≤ k}
    {ψ : Fin 5 → {u : V // u ≠ v}} {f : Fin (4 * k + 2) → V} :
    f ∈ pExtensionSet H v hk ψ ↔
      (tightCycleMinus 4 (4 * k + 2) (by omega)).IsEmbed H f ∧
      f ⟨4 * k + 1, by omega⟩ = v ∧ f ⟨4 * k, by omega⟩ = (ψ 0).1 ∧
      f ⟨0, by omega⟩ = (ψ 1).1 ∧ f ⟨4 * k - 1, by omega⟩ = (ψ 2).1 ∧
      f ⟨1, by omega⟩ = (ψ 3).1 ∧ f ⟨4 * k - 2, by omega⟩ = (ψ 4).1 := by
  dsimp only [pExtensionSet]; simp only [mem_filter, mem_univ, true_and]; rfl

/-- Extension sets for distinct labeled copies `ψ₁ ≠ ψ₂` are pairwise disjoint. -/
theorem pairwiseDisjoint_pExtensionSet {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 4 V) (v : V) {k : ℕ} (hk : 1 ≤ k) :
    ((univ : Finset (Fin 5 → {u : V // u ≠ v})) :
      Set (Fin 5 → {u : V // u ≠ v})).PairwiseDisjoint (pExtensionSet H v hk) := by
  intro ψ₁ _ ψ₂ _ hne; rw [Function.onFun, disjoint_left]; intro f hf₁ hf₂
  rcases mem_pExtensionSet_iff.mp hf₁ with ⟨_, _, h0₁, h1₁, h2₁, h3₁, h4₁⟩
  rcases mem_pExtensionSet_iff.mp hf₂ with ⟨_, _, h0₂, h1₂, h2₂, h3₂, h4₂⟩
  refine hne (funext fun a ↦ Subtype.ext ?_)
  fin_cases a <;> [exact h0₁.symm.trans h0₂; exact h1₁.symm.trans h1₂;
    exact h2₁.symm.trans h2₂; exact h3₁.symm.trans h3₂; exact h4₁.symm.trans h4₂]

private lemma cyclicArcFinset_four_eq_insert {m : ℕ} (hm : 4 ≤ m) (j : Fin m) :
    cyclicArcFinset m 4 j = {j, ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩,
      ⟨(j.1 + 2) % m, Nat.mod_lt _ (by omega)⟩,
      ⟨(j.1 + 3) % m, Nat.mod_lt _ (by omega)⟩} := by
  ext x; rw [mem_cyclicArcFinset_iff]; simp only [mem_insert, mem_singleton, Fin.ext_iff]
  constructor
  · rintro ⟨d, hd, hxd⟩
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Or.inl (by simpa [add_zero, Nat.mod_eq_of_lt j.2] using hxd.symm)
    · exact Or.inr (Or.inl hxd.symm)
    · exact Or.inr (Or.inr (Or.inl hxd.symm))
    · exact Or.inr (Or.inr (Or.inr hxd.symm))
  · rintro (h | h | h | h) <;>
      [exact ⟨0, by omega, by rw [h, add_zero, Nat.mod_eq_of_lt j.2]⟩;
       exact ⟨1, by omega, h.symm⟩; exact ⟨2, by omega, h.symm⟩; exact ⟨3, by omega, h.symm⟩]

private lemma cyclicArcFinset_four_of_lt {m j : ℕ} (hj : j + 4 ≤ m) :
    cyclicArcFinset m 4 ⟨j, by omega⟩ =
      {⟨j, by omega⟩, ⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩, ⟨j + 3, by omega⟩} := by
  rw [cyclicArcFinset_four_eq_insert (by omega)]
  simp [Nat.mod_eq_of_lt (by omega : j + 1 < m), Nat.mod_eq_of_lt (by omega : j + 2 < m),
    Nat.mod_eq_of_lt (by omega : j + 3 < m)]

private lemma mem_cyclicArcFinset_four_last_iff {k : ℕ} (hk : 1 ≤ k) {j : Fin (4 * k + 2)}
    (hne : j ≠ ⟨4 * k + 1, by omega⟩) :
    ⟨4 * k + 1, by omega⟩ ∈ cyclicArcFinset (4 * k + 2) 4 j ↔
      j.1 = 4 * k - 2 ∨ j.1 = 4 * k - 1 ∨ j.1 = 4 * k := by
  rw [mem_cyclicArcFinset_iff]
  have hj_ne : j.1 ≠ 4 * k + 1 := fun h ↦ hne (Fin.ext h)
  have hj_lt : j.1 < 4 * k + 2 := j.2
  constructor
  · rintro ⟨d, hd, hmod⟩; dsimp at hmod
    rcases lt_or_ge (j.1 + d) (4 * k + 2) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rintro (h | h | h) <;> [refine ⟨3, by omega, ?_⟩; refine ⟨2, by omega, ?_⟩;
      refine ⟨1, by omega, ?_⟩] <;>
      [rw [h, show 4 * k - 2 + 3 = 4 * k + 1 by omega];
       rw [h, show 4 * k - 1 + 2 = 4 * k + 1 by omega]; rw [h]] <;>
      exact Nat.mod_eq_of_lt (by omega)

private lemma notMem_cyclicArcFinset_four_last {k : ℕ} (hk : 1 ≤ k) :
    (⟨4 * k, by omega⟩ : Fin (4 * k + 2)) ∉
      cyclicArcFinset (4 * k + 2) 4 ⟨4 * k + 1, by omega⟩ := by
  rw [mem_cyclicArcFinset_iff]; rintro ⟨d, hd, hmod⟩; dsimp at hmod
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · rw [add_zero, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega

private lemma image_arc_eq_four {V : Type*} [DecidableEq V] {m : ℕ} (hm : 4 ≤ m)
    (f : Fin m → V) (j : Fin m) {v₀ v₁ v₂ v₃ : V}
    (h0 : f j = v₀) (h1 : f ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = v₁)
    (h2 : f ⟨(j.1 + 2) % m, Nat.mod_lt _ (by omega)⟩ = v₂)
    (h3 : f ⟨(j.1 + 3) % m, Nat.mod_lt _ (by omega)⟩ = v₃) :
    (cyclicArcFinset m 4 j).image f = {v₀, v₁, v₂, v₃} := by
  rw [cyclicArcFinset_four_eq_insert hm j]
  simp only [image_insert, image_singleton, h0, h1, h2, h3]

private lemma image_tailArc_eq_insert_v {V : Type*} [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    {v : V} {ψ : Fin 5 → {u : V // u ≠ v}} {f : Fin (4 * k + 2) → V}
    (hfv : f ⟨4 * k + 1, by omega⟩ = v) (hf0 : f ⟨4 * k, by omega⟩ = (ψ 0).1)
    (hf1 : f ⟨0, by omega⟩ = (ψ 1).1) (hf2 : f ⟨4 * k - 1, by omega⟩ = (ψ 2).1)
    (hf3 : f ⟨1, by omega⟩ = (ψ 3).1) (hf4 : f ⟨4 * k - 2, by omega⟩ = (ψ 4).1) :
    ((cyclicArcFinset (4 * k + 2) 4 ⟨4 * k - 2, by omega⟩).image f =
      insert v ((({0, 2, 4} : Finset (Fin 5)).image ψ).map (Function.Embedding.subtype _))) ∧
    ((cyclicArcFinset (4 * k + 2) 4 ⟨4 * k - 1, by omega⟩).image f =
      insert v ((({0, 1, 2} : Finset (Fin 5)).image ψ).map (Function.Embedding.subtype _))) ∧
    ((cyclicArcFinset (4 * k + 2) 4 ⟨4 * k, by omega⟩).image f =
      insert v ((({0, 1, 3} : Finset (Fin 5)).image ψ).map (Function.Embedding.subtype _))) := by
  have hval : ∀ {x y : Fin (4 * k + 2)}, x.1 = y.1 → f x = f y := fun h ↦ congrArg f (Fin.ext h)
  (refine ⟨?_, ?_, ?_⟩ <;> [
    rw [image_arc_eq_four (by omega) f _ hf4
      ((hval (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).trans hf2)
      ((hval (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).trans hf0)
      ((hval (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).trans hfv)];
    rw [image_arc_eq_four (by omega) f _ hf2
      ((hval (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).trans hf0)
      ((hval (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)).trans hfv)
      ((hval (by dsimp; rw [show 4 * k - 1 + 3 = 4 * k + 2 by omega, Nat.mod_self])).trans hf1)];
    rw [image_arc_eq_four (by omega) f _ hf0
      ((hval (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])).trans hfv)
      ((hval (by dsimp; exact Nat.mod_self _)).trans hf1)
      ((hval (by dsimp; rw [show 4 * k + 3 = 1 + (4 * k + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)])).trans hf3)]]) <;>
    (simp only [image_insert, image_singleton, map_insert, map_singleton,
      Function.Embedding.coe_subtype]; ext x; simp only [mem_insert, mem_singleton]; tauto)

/-- For every embedding `f ∈ pExtensionSet H v hk ψ` and every `i : Fin 4`, the `4`-edges of
the embedded $C_{4k+2}^{4-}$ containing `v` are precisely the three `4`-edges obtained by
adjoining `v` to the three hyperedges of the copy `ψ` of `configP i`. -/
theorem edges_containing_v_of_mem_pExtensionSet {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 4 V} {v : V} {k : ℕ} {hk : 1 ≤ k}
    {ψ : Fin 5 → {u : V // u ≠ v}} {f : Fin (4 * k + 2) → V}
    (hf : f ∈ pExtensionSet H v hk ψ) (i : Fin 4) :
    ((tightCycleMinus 4 (4 * k + 2) (by omega)).edges.image (Finset.image f)).filter (v ∈ ·) =
      (configP i).graph.edges.image fun T ↦
        insert v ((T.image ψ).map (Function.Embedding.subtype _)) := by
  let m : ℕ := 4 * k + 2
  rcases mem_pExtensionSet_iff.mp hf with ⟨hf_emb, hfv, hf0, hf1, hf2, hf3, hf4⟩
  have hfinj : Function.Injective f := (isEmbed_iff.mp hf_emb).1
  have htails := image_tailArc_eq_insert_v hk hfv hf0 hf1 hf2 hf3 hf4
  have hconfig : (configP i).graph.edges = {{0, 1, 2}, {0, 1, 3}, {0, 2, 4}} := by
    fin_cases i <;> simp
  rw [hconfig]; ext E; rw [mem_filter, Finset.mem_image, Finset.mem_image]; constructor
  · rintro ⟨⟨e, he, rfl⟩, hvE⟩
    rcases mem_tightCycleMinus_edges_iff.mp he with ⟨_, hne_last, he_cyc⟩
    rcases (mem_tightCycle_edges_iff (by omega)).mp he_cyc with ⟨j, rfl⟩
    have hj_ne : j ≠ ⟨4 * k + 1, by omega⟩ := fun h ↦
      hne_last (congrArg (cyclicArcFinset m 4) (Fin.ext (by simpa [m] using congrArg Fin.val h)))
    have hv_mem : (⟨4 * k + 1, by omega⟩ : Fin m) ∈ cyclicArcFinset m 4 j := by
      rcases Finset.mem_image.mp hvE with ⟨t, ht, hft⟩; exact (hfinj (hft.trans hfv.symm)) ▸ ht
    have hcongr : ∀ {a : ℕ} (ha : a < m) {S : Finset V}, j.1 = a →
        (cyclicArcFinset (4 * k + 2) 4 ⟨a, ha⟩).image f = S → S = (cyclicArcFinset m 4 j).image f :=
      fun _ _ hja hS ↦ hS.symm.trans (congrArg (fun j' ↦ (cyclicArcFinset m 4 j').image f)
        (Fin.ext hja.symm))
    rcases (mem_cyclicArcFinset_four_last_iff hk hj_ne).mp hv_mem with hj4 | hj3 | hj2
    · exact ⟨{0, 2, 4}, by simp, hcongr (by omega) hj4 htails.1⟩
    · exact ⟨{0, 1, 2}, by simp, hcongr (by omega) hj3 htails.2.1⟩
    · exact ⟨{0, 1, 3}, by simp, hcongr (by omega) hj2 htails.2.2⟩
  · rintro ⟨T, hT, rfl⟩
    have hmem_edge : ∀ j : Fin m, (⟨4 * k, by omega⟩ : Fin m) ∈ cyclicArcFinset m 4 j →
        cyclicArcFinset m 4 j ∈ (tightCycleMinus 4 m (by omega)).edges := fun j hj ↦
      mem_tightCycleMinus_edges_iff.mpr ⟨by omega,
        fun hEq ↦ notMem_cyclicArcFinset_four_last hk (hEq ▸ hj),
        (mem_tightCycle_edges_iff (by omega)).mpr ⟨j, rfl⟩⟩
    simp only [mem_insert, mem_singleton] at hT; rcases hT with rfl | rfl | rfl
    · exact ⟨⟨cyclicArcFinset m 4 ⟨4 * k - 1, by omega⟩, hmem_edge _ (mem_cyclicArcFinset_iff.mpr
        ⟨1, by omega, by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩), htails.2.1⟩,
        mem_insert_self v _⟩
    · exact ⟨⟨cyclicArcFinset m 4 ⟨4 * k, by omega⟩, hmem_edge _ (mem_cyclicArcFinset_iff.mpr
        ⟨0, by omega, by dsimp; exact Nat.mod_eq_of_lt (by omega)⟩), htails.2.2⟩,
        mem_insert_self v _⟩
    · exact ⟨⟨cyclicArcFinset m 4 ⟨4 * k - 2, by omega⟩, hmem_edge _ (mem_cyclicArcFinset_iff.mpr
        ⟨2, by omega, by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩), htails.1⟩,
        mem_insert_self v _⟩

private lemma odd_card_filter_mod4_ne {m r j : ℕ} (hj : j + 4 ≤ m) (hr : r < 4) :
    Odd #(({⟨j, by omega⟩, ⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩,
      ⟨j + 3, by omega⟩} : Finset (Fin m)).filter fun t ↦ decide (t.1 % 4 ≠ r)) := by
  let S : Finset (Fin m) :=
    {⟨j, by omega⟩, ⟨j + 1, by omega⟩, ⟨j + 2, by omega⟩, ⟨j + 3, by omega⟩}
  have hS_card : #S = 4 := by
    dsimp only [S]; rw [card_insert_of_notMem, card_insert_of_notMem, card_pair] <;>
      [intro h; intro h; intro h] <;>
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at h <;> omega
  let d : ℕ := (r + 4 - j % 4) % 4; have hd_lt : d < 4 := Nat.mod_lt _ (by decide)
  let x₀ : Fin m := ⟨j + d, by omega⟩
  have hx₀S : x₀ ∈ S := by simp only [S, x₀, mem_insert, mem_singleton, Fin.ext_iff]; omega
  have hfilt : S.filter (fun t ↦ decide (t.1 % 4 ≠ r)) = S.erase x₀ := by
    ext t; simp only [mem_filter, mem_erase, decide_eq_true_eq, and_comm]
    refine and_congr_left fun htS ↦ ?_
    simp only [S, mem_insert, mem_singleton, Fin.ext_iff] at htS
    rw [ne_eq (a := t), Fin.ext_iff]; dsimp only [x₀, d]; omega
  change Odd #(S.filter fun t ↦ decide (t.1 % 4 ≠ r))
  rw [hfilt, card_erase_of_mem hx₀S, hS_card]; decide

private def pExtAnchors (m : ℕ) (hm : 6 ≤ m) : Fin 6 → Fin m
  | 0 => ⟨m - 1, by omega⟩ | 1 => ⟨m - 2, by omega⟩ | 2 => ⟨0, by omega⟩
  | 3 => ⟨m - 3, by omega⟩ | 4 => ⟨1, by omega⟩     | 5 => ⟨m - 4, by omega⟩

private def pExtAnchorIdx (m : ℕ) (t : Fin m) : Option (Fin 6) :=
  if t.1 = m - 1 then some 0 else if t.1 = m - 2 then some 1 else if t.1 = 0 then some 2
  else if t.1 = m - 3 then some 3 else if t.1 = 1 then some 4 else if t.1 = m - 4 then some 5
  else none

private lemma pExtAnchorIdx_anchors {m : ℕ} (hm : 6 ≤ m) (i : Fin 6) :
    pExtAnchorIdx m (pExtAnchors m hm i) = some i := by
  fin_cases i <;> dsimp [pExtAnchors, pExtAnchorIdx] <;> split_ifs <;> first | rfl | omega

private lemma pExtAnchors_injective {m : ℕ} (hm : 6 ≤ m) :
    Function.Injective (pExtAnchors m hm) := fun i j h ↦ by
  have := congrArg (pExtAnchorIdx m) h
  rw [pExtAnchorIdx_anchors hm i, pExtAnchorIdx_anchors hm j] at this; exact Option.some.inj this

private def pExtVals {V : Type*} (v : V) (ψ : Fin 5 → {u : V // u ≠ v}) : Fin 6 → V
  | 0 => v | 1 => (ψ 0).1 | 2 => (ψ 1).1 | 3 => (ψ 2).1 | 4 => (ψ 3).1 | 5 => (ψ 4).1

private lemma pExtVals_injective {V : Type*} {v : V} {ψ : Fin 5 → {u : V // u ≠ v}}
    (hψ : Function.Injective ψ) : Function.Injective (pExtVals v ψ) := fun a b hab ↦ by
  fin_cases a <;> fin_cases b <;> dsimp [pExtVals] at hab <;>
    first | rfl | exact absurd hab (ψ _).2.symm | exact absurd hab.symm (ψ _).2.symm |
      exact absurd (hψ (Subtype.ext hab)) (by decide)

private lemma pExtAnchor_color {V : Type*} [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) {v : V} {A B : Finset V} (hdisj : Disjoint A B)
    {L : TwoColoredThreeGraph {u : V // u ≠ v}}
    (hLA : L.partA = A.subtype (· ≠ v)) (hLB : L.partB = B.subtype (· ≠ v))
    (useModZero : Bool) {ψ : Fin 5 → {u : V // u ≠ v}}
    (hψ : IsColorHom (if useModZero then configP 1 else configP 0) L ψ)
    {i : Fin 6} (hi0 : i ≠ 0) :
    let t : Fin (4 * k + 2) := pExtAnchors (4 * k + 2) (by omega) i
    (pExtVals v ψ i ∈ A) ↔
      (if useModZero then decide (t.1 % 4 = 0) else decide (t.1 % 4 = 2)) = false := by
  rcases isColorHom_iff.mp hψ with ⟨hψA, hψB, _⟩
  have hA : ∀ x, x ∈ L.partA → x.1 ∈ A := fun _ hx ↦ mem_subtype.mp (hLA ▸ hx)
  have hB : ∀ x, x ∈ L.partB → x.1 ∉ A :=
    fun _ hx ↦ disjoint_right.mp hdisj (mem_subtype.mp (hLB ▸ hx))
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hi0
  · have hm4 : (pExtAnchors (4 * k + 2) (by omega) 1).1 % 4 = 0 := by dsimp [pExtAnchors]; omega
    cases useModZero <;> dsimp only <;> rw [hm4]
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hA _ (hψA 0 (by simp))⟩
    · exact ⟨fun h ↦ absurd h (hB _ (hψB 0 (by simp))), fun h ↦ by cases h⟩
  · have hm4 : (pExtAnchors (4 * k + 2) (by omega) 2).1 % 4 = 0 := by dsimp [pExtAnchors]
    cases useModZero <;> dsimp only <;> rw [hm4]
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hA _ (hψA 1 (by simp))⟩
    · exact ⟨fun h ↦ absurd h (hB _ (hψB 1 (by simp))), fun h ↦ by cases h⟩
  · have hm4 : (pExtAnchors (4 * k + 2) (by omega) 3).1 % 4 = 3 := by dsimp [pExtAnchors]; omega
    cases useModZero <;> dsimp only <;> rw [hm4] <;>
      exact ⟨fun _ ↦ rfl, fun _ ↦ hA _ (hψA 2 (by simp))⟩
  · have hm4 : (pExtAnchors (4 * k + 2) (by omega) 4).1 % 4 = 1 := by
      dsimp [pExtAnchors]; rw [Nat.mod_eq_of_lt (by omega : 1 < 4 * k + 2)]
    cases useModZero <;> dsimp only <;> rw [hm4] <;>
      exact ⟨fun _ ↦ rfl, fun _ ↦ hA _ (hψA 3 (by simp))⟩
  · have hm4 : (pExtAnchors (4 * k + 2) (by omega) 5).1 % 4 = 2 := by dsimp [pExtAnchors]; omega
    cases useModZero <;> dsimp only <;> rw [hm4]
    · exact ⟨fun h ↦ absurd h (hB _ (hψB 4 (by simp))), fun h ↦ by cases h⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ hA _ (hψA 4 (by simp))⟩

private lemma p_extension_unswapped {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : 1 ≤ k) (H : UniformHypergraph 4 V) (v : V) (A B : Finset V)
    (hdisj : Disjoint A B) (hunion : A ∪ B = univ.erase v)
    (hnA : 12 * (4 * k + 2) ≤ #A) (hnB : 12 * (4 * k + 2) ≤ #B)
    (hnA3 : Fintype.card V ≤ 3 * #A) (hnB3 : Fintype.card V ≤ 3 * #B)
    (hH_off : ∀ e ⊆ univ.erase v, #e = 4 → (e ∈ H.edges ↔ e ∈ (oddBipartite 2 A B).edges))
    (useModZero : Bool) (ψ : Fin 5 → {u : V // u ≠ v})
    (hψ : IsColorEmbed (if useModZero then configP 1 else configP 0)
      (vertexLinkColored H v A B hdisj hunion) ψ) :
    (((Fintype.card V : ℝ) / 4) ^ (4 * k + 2 - 6) : ℝ) ≤ (#(pExtensionSet H v hk ψ) : ℝ) := by
  let m : ℕ := 4 * k + 2; set n : ℕ := Fintype.card V; have hm6 : 6 ≤ m := by omega
  let S₀ : Finset (Fin m) := univ.image (pExtAnchors m hm6)
  have hS₀_card : #S₀ = 6 := by
    rw [card_image_of_injective _ (pExtAnchors_injective hm6), card_univ, Fintype.card_fin]
  let vals := pExtVals v ψ
  let f₀ : Fin m → V := fun t ↦ match pExtAnchorIdx m t with | some i => vals i | none => v
  rcases isColorEmbed_iff.mp hψ with ⟨hψ_inj, hψ_hom⟩
  have hf₀_anchor : ∀ i : Fin 6, f₀ (pExtAnchors m hm6 i) = vals i :=
    fun i ↦ by dsimp only [f₀]; rw [pExtAnchorIdx_anchors hm6 i]
  have hinj₀ : Set.InjOn f₀ S₀ := fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    rcases Finset.mem_image.mp (mem_coe.mp ht₁) with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp (mem_coe.mp ht₂) with ⟨i₂, _, rfl⟩
    rw [hf₀_anchor i₁, hf₀_anchor i₂] at hEq; rw [pExtVals_injective hψ_inj hEq]
  let inB (t : Fin m) : Bool := if useModZero then decide (t.1 % 4 = 0) else decide (t.1 % 4 = 2)
  let part : Fin m → Finset V := fun t ↦ if inB t then B else A
  let M : ℕ := n / 4 + 1
  have hcount := card_inj_tuples_in_parts_ge S₀ f₀ hinj₀ part M fun t _ ↦ by
    dsimp only [part, M]; split_ifs <;> omega
  rw [hS₀_card] at hcount
  have hsub_ext : (univ.filter fun f : Fin m → V ↦
        Function.Injective f ∧ (∀ t ∈ S₀, f t = f₀ t) ∧ ∀ t ∉ S₀, f t ∈ part t) ⊆
      pExtensionSet H v hk ψ := by
    intro f hf; rcases (mem_filter.mp hf).2 with ⟨hfinj, hfS, hfpart⟩
    have hf_anchor : ∀ i : Fin 6, f (pExtAnchors m hm6 i) = vals i := fun i ↦
      (hfS _ (mem_image_of_mem _ (mem_univ i))).trans (hf₀_anchor i)
    have hfv : f ⟨4 * k + 1, by omega⟩ = v := hf_anchor 0
    have hf0 : f ⟨4 * k, by omega⟩ = (ψ 0).1 := hf_anchor 1
    have hf1 : f ⟨0, by omega⟩ = (ψ 1).1 := hf_anchor 2
    have hf2 : f ⟨4 * k - 1, by omega⟩ = (ψ 2).1 := hf_anchor 3
    have hf3 : f ⟨1, by omega⟩ = (ψ 3).1 := hf_anchor 4
    have hf4 : f ⟨4 * k - 2, by omega⟩ = (ψ 4).1 := hf_anchor 5
    have hcolor_all : ∀ t : Fin m, t ≠ ⟨4 * k + 1, by omega⟩ → (f t ∈ A ↔ inB t = false) := by
      intro t ht_ne; by_cases htS : t ∈ S₀
      · rcases Finset.mem_image.mp htS with ⟨i, _, rfl⟩; rw [hf_anchor i]
        exact pExtAnchor_color hk hdisj vertexLinkColored_partA vertexLinkColored_partB
          useModZero hψ_hom (fun h ↦ ht_ne (h ▸ rfl))
      · have hp := hfpart t htS; dsimp only [part] at hp
        cases hb : inB t <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hp
        · exact ⟨fun _ ↦ rfl, fun _ ↦ hp⟩
        · exact ⟨fun hA ↦ absurd hp (disjoint_left.mp hdisj hA), by simp⟩
    rw [mem_pExtensionSet_iff]
    refine ⟨isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩, hfv, hf0, hf1, hf2, hf3, hf4⟩
    rcases mem_tightCycleMinus_edges_iff.mp he with ⟨_, hne_last, he_cyc⟩
    rcases (mem_tightCycle_edges_iff (by omega)).mp he_cyc with ⟨j, rfl⟩
    have hj_ne : j.1 ≠ m - 1 := fun hEq ↦ hne_last (congrArg (cyclicArcFinset m 4) (Fin.ext hEq))
    have hj_lt : j.1 < m - 1 := by have := j.2; omega
    by_cases hj_tail : j.1 = 4 * k - 2 ∨ j.1 = 4 * k - 1 ∨ j.1 = 4 * k
    · have htails := image_tailArc_eq_insert_v hk hfv hf0 hf1 hf2 hf3 hf4
      have hlink_edge : ∀ E₀ : Finset (Fin 5), E₀ ∈ (configP 0).graph.edges →
          insert v ((E₀.image ψ).map (Function.Embedding.subtype _)) ∈ H.edges := fun E₀ hE₀ ↦
        mem_edges_vertexLinkColored_iff.mp (isHom_iff.mp (isColorHom_iff.mp hψ_hom).2.2 E₀
          (by cases useModZero <;> simpa using hE₀))
      rcases hj_tail with hj4 | hj3 | hj2 <;> [
        (rw [show j = ⟨4 * k - 2, by omega⟩ from Fin.ext hj4, htails.1];
          exact hlink_edge {0, 2, 4} (by simp));
        (rw [show j = ⟨4 * k - 1, by omega⟩ from Fin.ext hj3, htails.2.1];
          exact hlink_edge {0, 1, 2} (by simp));
        (rw [show j = ⟨4 * k, by omega⟩ from Fin.ext hj2, htails.2.2];
          exact hlink_edge {0, 1, 3} (by simp))]
    · have hj_old : j.1 + 4 ≤ m - 1 := by omega
      have hcard_e : #((cyclicArcFinset m 4 j).image f) = 4 := by
        rw [card_image_of_injective _ hfinj, card_cyclicArcFinset (by omega)]
      have ht_old : ∀ t ∈ cyclicArcFinset m 4 j, t ≠ ⟨4 * k + 1, by omega⟩ := fun t ht hEq ↦ by
        rcases mem_cyclicArcFinset_iff.mp ht with ⟨d, hd, htd⟩
        rw [Nat.mod_eq_of_lt (by omega)] at htd; have := congrArg Fin.val hEq; dsimp at this; omega
      have hsub_off : (cyclicArcFinset m 4 j).image f ⊆ univ.erase v := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        rw [← hfv]; exact mem_erase.mpr ⟨hfinj.ne (ht_old t ht), mem_univ _⟩
      rw [hH_off _ hsub_off hcard_e, mem_oddBipartite_edges_iff, hunion]
      refine ⟨hsub_off, hcard_e, ?_⟩
      have hbij_A : #((cyclicArcFinset m 4 j).filter fun t ↦ inB t = false) =
          #((cyclicArcFinset m 4 j).image f ∩ A) := by
        refine card_bij (fun t _ ↦ f t) ?_ (fun _ _ _ _ h ↦ hfinj h) ?_
        · intro t ht; rcases mem_filter.mp ht with ⟨ht_arc, htb⟩
          exact mem_inter.mpr ⟨mem_image_of_mem f ht_arc, (hcolor_all t (ht_old t ht_arc)).mpr htb⟩
        · intro x hx; rcases mem_inter.mp hx with ⟨hxim, hxA⟩
          rcases Finset.mem_image.mp hxim with ⟨t, ht_arc, rfl⟩
          exact ⟨t, mem_filter.mpr ⟨ht_arc, (hcolor_all t (ht_old t ht_arc)).mp hxA⟩, rfl⟩
      rw [← hbij_A, show j = ⟨j.1, by omega⟩ from Fin.ext rfl,
        cyclicArcFinset_four_of_lt (by omega : j.1 + 4 ≤ m)]
      have hcongr : ∀ S : Finset (Fin m), (S.filter fun t ↦ inB t = false) =
          S.filter fun t ↦ decide (t.1 % 4 ≠ if useModZero then 0 else 2) := fun S ↦
        filter_congr fun _ _ ↦ by cases useModZero <;> simp [inB]
      change Odd #(_); rw [hcongr]
      exact odd_card_filter_mod4_ne (by omega) (by cases useModZero <;> decide)
  have hM_real : (n : ℝ) / 4 ≤ (M : ℝ) := by
    have hcast : (n : ℝ) ≤ (((n / 4 + 1) * 4 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    dsimp only [M]; push_cast at hcast ⊢; linarith
  exact (pow_le_pow_left₀ (by positivity) hM_real (m - 6)).trans
    (by exact_mod_cast hcount.trans (card_le_card hsub_ext))

/-- **Lemma 4.10**: for every `k ≥ 1`, setting `m = 4 * k + 2`, there
exist `c > 0` and `N₀ : ℕ` such that whenever `n ≥ N₀`, `|A|, |B| ≥ n / 3`, and `H - v` agrees
with `oddBipartite 2 A B`, every color-preserving copy `ψ` of `configP i` in
`vertexLinkColored H v A B` extends to at least `c * n ^ (m - 6)` labeled copies of $C_m^{4-}$ in
`pExtensionSet H v hk ψ`. -/
theorem p_extension.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : UniformHypergraph 4 V) (v : V)
        (A B : Finset V) (hdisj : Disjoint A B) (hunion : A ∪ B = univ.erase v),
        N₀ ≤ Fintype.card V → (Fintype.card V : ℝ) / 3 ≤ (#A : ℝ) →
        (Fintype.card V : ℝ) / 3 ≤ (#B : ℝ) →
        (∀ e ⊆ univ.erase v, #e = 4 → (e ∈ H.edges ↔ e ∈ (oddBipartite 2 A B).edges)) →
        ∀ (i : Fin 4) (ψ : Fin 5 → {u : V // u ≠ v}),
          IsColorEmbed (configP i) (vertexLinkColored H v A B hdisj hunion) ψ →
          c * (Fintype.card V : ℝ) ^ (4 * k + 2 - 6) ≤ (#(pExtensionSet H v hk ψ) : ℝ) := by
  let m : ℕ := 4 * k + 2; let c : ℝ := (1 / 4 : ℝ) ^ (m - 6)
  refine ⟨c, by positivity, 36 * m + 12, ?_⟩
  intro V _ _ H v A B hdisj hunion hn hA_real hB_real hH_off i ψ hψ
  set n : ℕ := Fintype.card V
  have hn_real : 36 * (m : ℝ) + 12 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnA : 12 * m + 4 ≤ #A := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hnB : 12 * m + 4 ≤ #B := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hnA3 : n ≤ 3 * #A := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  have hnB3 : n ≤ 3 * #B := (Nat.cast_le (α := ℝ)).mp (by push_cast; linarith)
  rw [show c * (n : ℝ) ^ (m - 6) = ((n : ℝ) / 4) ^ (m - 6) by
    dsimp only [c]; rw [← mul_pow]; congr 1; ring]
  have hH_off_sw : ∀ e ⊆ univ.erase v, #e = 4 →
      (e ∈ H.edges ↔ e ∈ (oddBipartite 2 B A).edges) := fun e hsub he ↦ by
    rw [oddBipartite_comm 2 hdisj.symm]; exact hH_off e hsub he
  have hlink_sw : (vertexLinkColored H v A B hdisj hunion).swapColors =
      vertexLinkColored H v B A hdisj.symm (union_comm A B ▸ hunion) := by
    ext1
    · ext T; simp [TwoColoredThreeGraph.swapColors_graph, mem_edges_vertexLinkColored_iff]
    all_goals simp
  have hsw_emb : ∀ {F : TwoColoredThreeGraph (Fin 5)}, IsColorEmbed F.swapColors
      (vertexLinkColored H v A B hdisj hunion) ψ →
      IsColorEmbed F (vertexLinkColored H v B A hdisj.symm (union_comm A B ▸ hunion)) ψ :=
    fun {F} hF ↦ isColorEmbed_iff.mpr ⟨(isColorEmbed_iff.mp hF).1, by
      rw [← hlink_sw, ← TwoColoredThreeGraph.swapColors_swapColors F]
      exact isColorHom_swapColors_iff.mpr (isColorEmbed_iff.mp hF).2⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact p_extension_unswapped hk H v A B hdisj hunion (by omega) (by omega) hnA3 hnB3
      hH_off false ψ hψ
  · exact p_extension_unswapped hk H v A B hdisj hunion (by omega) (by omega) hnA3 hnB3
      hH_off true ψ hψ
  · exact p_extension_unswapped hk H v B A hdisj.symm (union_comm A B ▸ hunion)
      (by omega) (by omega) hnB3 hnA3 hH_off_sw false ψ (hsw_emb (by
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [configP_zero, ← configP1Sw_eq, ← configP_two]
        exact hψ))
  · exact p_extension_unswapped hk H v B A hdisj.symm (union_comm A B ▸ hunion)
      (by omega) (by omega) hnB3 hnA3 hH_off_sw true ψ (hsw_emb (by
        simp only [↓reduceIte]
        rw [configP_one, ← configP2Sw_eq, ← configP_three]
        exact hψ))

end Papers.arxiv_2606_22828
