module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2606_11992.BoosterExistence
import Papers.arxiv_2606_11992.LongestPath
import Papers.arxiv_2606_11992.RandomModels
import Papers.arxiv_2606_11992.TwoFactorExistence
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Hitting-Time Equivalence for Hamiltonicity in Bipartite Dirac Graphs

This module formalizes the main result of arXiv:2606.11992v1 (*On the hitting time of Hamiltonicity
in bipartite Dirac graphs*, Yiting Wang), Theorem 1.2, together with an
unconditional instantiation on the complete balanced bipartite graph sequence `K_{n, n}`:

1. **Deterministic booster-closure induction** (`isHamiltonian_of_booster_closure`): starting from
   a connected spanning `(n / 10, 2)`-expander `R₀ ≤ H` with `0 < L(R₀)` and
   `e(R₀) + 4 n ≤ 5 ξ n log n`, iteratively adding booster pairs inside `H` preserves connectedness
   and `(n / 10, 2)`-expansion while strictly increasing `L(R)` by at least `1` per pair (for at
   most `2 n` steps, adding at most `4 n` edges) until `H` itself is Hamiltonian.
2. **Main hitting-time theorem** (Theorem 1.2, `main_hitting_time_eq`): for
   every `ε > 0` (generalizing `ε ∈ (0, 1/2]`) and every balanced bipartite graph sequence `G_n` on
   `2 n` vertices with minimum degree `δ(G_n) ≥ (1/2 + ε) n`, with high probability
   `τ_2(G_n) = τ_ℋ(G_n)`.
3. **Complete bipartite non-vacuity** (`main_hitting_time_eq_completeBipartite`): unconditional
   instantiation on `K_{n, n}` recovering the Bollobás–Kohayakawa hitting-time equality.

## Main declarations

* `Papers.«arxiv-2606.11992».isHamiltonian_of_booster_closure`: deterministic booster closure
  yields Hamiltonicity.
* `Papers.«arxiv-2606.11992».main_hitting_time_eq`: Theorem 1.2.
* `Papers.«arxiv-2606.11992».main_hitting_time_eq_completeBipartite`: non-vacuity instantiation on
  `K_{n, n}`.

## Source correspondence

* `arxiv__1_.tex` (Section 1, Theorem 1.2, lines 223–225;
  Section 3.5, Proof of Theorem 1.2, lines 789–796).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_11992

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

/-- Discrete measurable space on permutations of `edgeFin G`. -/
local instance instMeasurableSpacePermEdgeFinMain {V : Type*} [Fintype V]
    (G : SimpleGraph V) : MeasurableSpace (Equiv.Perm (edgeFin G)) := ⊤

/-! ### 1. Deterministic Booster-Closure Induction -/

section BoosterClosure

private lemma addEdges_le {V : Type*} [Fintype V] {R H : SimpleGraph V}
    {e₁ e₂ : Sym2 V} (hRH : R ≤ H) (he₁ : e₁ ∈ edgeFin H) (he₂ : e₂ ∈ edgeFin H) :
    addEdges R {e₁, e₂} ≤ H := by
  rw [addEdges_def]
  refine sup_le hRH fun u v huv ↦ ?_
  rw [SimpleGraph.fromEdgeSet_adj] at huv
  rcases huv.1 with h1 | h2
  · exact mem_edgeFin_iff.mp (h1 ▸ he₁)
  · rw [Set.mem_singleton_iff] at h2
    exact mem_edgeFin_iff.mp (h2 ▸ he₂)

private lemma edgeCount_addEdges_le {V : Type*} [Fintype V]
    (R : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    edgeCount (addEdges R {e₁, e₂}) ≤ edgeCount R + 2 := by
  classical
  rw [edgeCount_def, edgeCount_def]
  have hsub : edgeFin (addEdges R {e₁, e₂}) ⊆ insert e₁ (insert e₂ (edgeFin R)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFin_iff, mem_edgeSet, addEdges_def, SimpleGraph.sup_adj,
        SimpleGraph.fromEdgeSet_adj] at he
      rcases he with hR | ⟨hset, _⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (mem_edgeFin_iff.mpr hR))
      · rcases hset with h1 | h2
        · exact h1 ▸ Finset.mem_insert_self _ _
        · rw [Set.mem_singleton_iff] at h2
          exact h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  calc
    #(edgeFin (addEdges R {e₁, e₂}))
        ≤ #(insert e₁ (insert e₂ (edgeFin R))) := Finset.card_le_card hsub
    _ ≤ #(insert e₂ (edgeFin R)) + 1 := Finset.card_insert_le _ _
    _ ≤ #(edgeFin R) + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ = #(edgeFin R) + 2 := by omega

private lemma isBipartiteExpander_mono_graph {V : Type*} [Fintype V] [DecidableEq V]
    {H₁ H₂ : SimpleGraph V} {A B : Finset V} {α : ℝ} {n : ℕ}
    (h : H₁ ≤ H₂) (hexp : IsBipartiteExpander H₁ A B α n) :
    IsBipartiteExpander H₂ A B α n := by
  rw [isBipartiteExpander_def] at hexp ⊢
  have hext : ∀ S : Finset V, extNeighbors H₁ S ⊆ extNeighbors H₂ S := fun S _ hv ↦ by
    rw [mem_extNeighbors_iff] at hv ⊢
    exact ⟨hv.1, hv.2.choose, hv.2.choose_spec.1, h hv.2.choose_spec.2⟩
  exact ⟨fun X hXA hX ↦ (hexp.1 X hXA hX).trans (Finset.card_le_card (hext X)),
    fun Y hYB hY ↦ (hexp.2 Y hYB hY).trans (Finset.card_le_card (hext Y))⟩

private lemma componentEdgeCount_le_edgeCount {V : Type*} [Fintype V]
    (H : SimpleGraph V) (C : H.ConnectedComponent) :
    componentEdgeCount H C ≤ edgeCount H := by
  classical
  rw [componentEdgeCount_def, edgeCount_def]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private lemma maxAlmostTwoFactorPotential_le {V : Type*} [Fintype V]
    (R : SimpleGraph V) {n : ℕ} (hcard : Fintype.card V = 2 * n) :
    maxAlmostTwoFactorPotential R ≤ 2 * n := by
  classical
  rw [maxAlmostTwoFactorPotential_def]
  refine Finset.sup_le fun H hH ↦ ?_
  have hH_almost : IsAlmostTwoFactor H := (Finset.mem_filter.mp hH).2.2
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges H
  have hdeg_le : ∑ v : V, H.degree v ≤ 2 * Fintype.card V := by
    calc
      ∑ v : V, H.degree v ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ ↦ by
        rw [← deg_eq_degree]; exact hH_almost.1 v
      _ = 2 * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hec_eq : edgeCount H = #(H.edgeFinset) := by rw [edgeCount_def, edgeFin_eq_edgeFinset]
  have hec_le : edgeCount H ≤ 2 * n := by omega
  refine le_trans ?_ hec_le
  rw [almostTwoFactorPotential_def]
  split_ifs
  · exact Finset.sup_le fun C _ ↦ componentEdgeCount_le_edgeCount H C
  · dsimp only
    split_ifs
    · exact componentEdgeCount_le_edgeCount H _
    · exact Nat.zero_le _

/-- **Deterministic booster-closure induction**: Given a balanced bipartite graph `G` with parts
`(A, B)` of size `n` and a spanning subgraph `H ≤ G`, if `H` contains a connected spanning
`(n / 10, 2)`-expander `R₀` with `0 < L(R₀)` and `e(R₀) + 4 n ≤ 5 ξ n log n`, and every good
`(n / 10, 2)`-expander `R ≤ H` admits a booster pair `{e₁, e₂} ⊆ E(H) \ E(R)`, then `H` is
Hamiltonian. -/
theorem isHamiltonian_of_booster_closure {V : Type*} [Fintype V] [DecidableEq V]
    {G H R₀ : SimpleGraph V} {A B : Finset V} {n : ℕ} {ξ : ℝ}
    (hbal : IsBalancedBipartite G A B n) (hHG : H ≤ G)
    (hR₀H : R₀ ≤ H) (hR₀_conn : R₀.Connected)
    (hR₀_exp : IsBipartiteExpander R₀ A B (1 / 10) n)
    (hR₀_pot : 0 < maxAlmostTwoFactorPotential R₀)
    (hbudget : (edgeCount R₀ : ℝ) + 4 * (n : ℝ) ≤ 5 * ξ * (n : ℝ) * Real.log (n : ℝ))
    (hboost : ∀ R : SimpleGraph V, R ≤ H → IsGoodExpander G R A B (1 / 10) ξ n →
      ∃ e₁ e₂ : Sym2 V, e₁ ∈ edgeFin H ∧ e₂ ∈ edgeFin H ∧ IsBoosterPair G R e₁ e₂) :
    H.IsHamiltonian := by
  have hstep : ∀ k : ℕ, ∀ R : SimpleGraph V,
      R ≤ H → R.Connected → IsBipartiteExpander R A B (1 / 10) n →
      0 < maxAlmostTwoFactorPotential R →
      2 * n - maxAlmostTwoFactorPotential R = k →
      edgeCount R + 2 * (2 * n - maxAlmostTwoFactorPotential R) ≤ edgeCount R₀ + 4 * n →
      H.IsHamiltonian := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro R hRH hR_conn hR_exp hR_pot hk hbud
      by_cases hHam : R.IsHamiltonian
      · exact hHam.mono hRH
      · have hed_le : (edgeCount R : ℝ) ≤ 5 * ξ * (n : ℝ) * Real.log (n : ℝ) := by
          have hnat : edgeCount R ≤ edgeCount R₀ + 4 * n := by omega
          have hr : (edgeCount R : ℝ) ≤ (edgeCount R₀ : ℝ) + 4 * (n : ℝ) := by
            exact_mod_cast hnat
          exact hr.trans hbudget
        have hR_good : IsGoodExpander G R A B (1 / 10) ξ n :=
          ⟨hRH.trans hHG, hR_conn, hHam, hR_exp, hR_pot, hed_le⟩
        obtain ⟨e₁, e₂, he₁, he₂, hbp⟩ := hboost R hRH hR_good
        rw [isBoosterPair_def] at hbp
        let R' := addEdges R {e₁, e₂}
        have hR'H : R' ≤ H := addEdges_le hRH he₁ he₂
        rcases hbp.2.2.2.2.2 with hR'_ham | hR'_lt
        · exact hR'_ham.mono hR'H
        · have hR'_lt' : maxAlmostTwoFactorPotential R < maxAlmostTwoFactorPotential R' := hR'_lt
          have hRR' : R ≤ R' := by
            change R ≤ addEdges R {e₁, e₂}
            rw [addEdges_def]
            exact le_sup_left
          have hR'_conn : R'.Connected :=
            { preconnected := fun u v ↦ (hR_conn u v).mono hRR'
              nonempty := hR_conn.nonempty }
          have hR'_exp : IsBipartiteExpander R' A B (1 / 10) n :=
            isBipartiteExpander_mono_graph hRR' hR_exp
          have hR'_pot : 0 < maxAlmostTwoFactorPotential R' := Nat.zero_lt_of_lt hR'_lt'
          have hR'_le : maxAlmostTwoFactorPotential R' ≤ 2 * n :=
            maxAlmostTwoFactorPotential_le R' hbal.card_eq
          have hec' : edgeCount R' ≤ edgeCount R + 2 := edgeCount_addEdges_le R e₁ e₂
          exact ih (2 * n - maxAlmostTwoFactorPotential R') (by omega) R'
            hR'H hR'_conn hR'_exp hR'_pot rfl (by omega)
  exact hstep (2 * n - maxAlmostTwoFactorPotential R₀) R₀ hR₀H hR₀_conn hR₀_exp hR₀_pot rfl
    (by omega)

end BoosterClosure

/-! ### 2. Main Hitting-Time Theorem (Theorem 1.2) -/

section MainHittingTime

private lemma whp_eventually_mono {W : ℕ → Type*} [∀ n, Fintype (W n)]
    (G : ∀ n, SimpleGraph (W n)) {E₁ E₂ : ∀ n, Set (Equiv.Perm (edgeFin (G n)))}
    (h1 : Whp (fun n ↦ edgeOrderMeasure (G n)) E₁) (hsub : ∀ᶠ n in atTop, E₁ n ⊆ E₂ n) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) E₂ := by
  have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n)
  rw [whp_def] at h1 ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [hsub] with _ hn using measureReal_mono hn (measure_ne_top _ _)

private lemma whp_inter_edgeOrder {W : ℕ → Type*} [∀ n, Fintype (W n)]
    (G : ∀ n, SimpleGraph (W n)) {E₁ E₂ : ∀ n, Set (Equiv.Perm (edgeFin (G n)))}
    (h1 : Whp (fun n ↦ edgeOrderMeasure (G n)) E₁)
    (h2 : Whp (fun n ↦ edgeOrderMeasure (G n)) E₂) :
    Whp (fun n ↦ edgeOrderMeasure (G n)) (fun n ↦ E₁ n ∩ E₂ n) := by
  have _ := fun n ↦ isProbabilityMeasure_edgeOrderMeasure (G n)
  rw [whp_def] at h1 h2 ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n ↦ (edgeOrderMeasure (G n)).real (E₁ n) + (edgeOrderMeasure (G n)).real (E₂ n) - 1)
    (by have h := (h1.add h2).sub_const (1 : ℝ); norm_num at h; exact h) tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  have hadd := measureReal_inter_add_sdiff (μ := edgeOrderMeasure (G n)) (s := E₁ n) (t := E₂ n)
    (Set.toFinite _).measurableSet
  have hdiff : (edgeOrderMeasure (G n)).real (E₁ n \ E₂ n) ≤
      (edgeOrderMeasure (G n)).real (E₂ n)ᶜ :=
    measureReal_mono (fun _ h ↦ h.2) (measure_ne_top _ _)
  have hcompl := measureReal_add_measureReal_compl (μ := edgeOrderMeasure (G n)) (s := E₂ n)
    (Set.toFinite _).measurableSet
  rw [probReal_univ] at hcompl
  linarith only [hadd, hdiff, hcompl]

private lemma hittingTime_le_edgeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : SimpleGraph V → Prop) (σ : Equiv.Perm (edgeFin G)) :
    hittingTime G P σ ≤ edgeCount G := by
  classical
  rw [hittingTime_def]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

private lemma hittingTime_le_of_holds {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : SimpleGraph V → Prop) (σ : Equiv.Perm (edgeFin G))
    {t : ℕ} (ht : t ≤ edgeCount G) (hPt : P (processGraph G σ t)) :
    hittingTime G P σ ≤ t := by
  classical
  let decP : DecidablePred (fun k ↦ k ≤ edgeCount G ∧ P (processGraph G σ k)) :=
    fun a ↦ @instDecidableAnd _ _ (a.decLe _) (Classical.propDecidable _)
  rw [hittingTime_def]
  split_ifs with h
  · exact @Nat.find_le _ _ decP h ⟨ht, hPt⟩
  · exact (h ⟨t, ht, hPt⟩).elim

/-- **Theorem 1.2**: For every `ε > 0` (generalizing `ε ∈ (0, 1/2]`) and every
sequence of balanced bipartite graphs `G_n` on `2 n` vertices satisfying `δ(G_n) ≥ (1/2 + ε) n`,
with high probability the hitting time for minimum degree `2` equals the hitting time for
Hamiltonicity: `τ_2(G_n) = τ_ℋ(G_n)`. -/
theorem main_hitting_time_eq {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (G : ∀ n, SimpleGraph (V n)) (A B : ∀ n, Finset (V n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hbal : ∀ᶠ n in atTop, IsBalancedBipartite (G n) (A n) (B n) n)
    (hdirac : ∀ᶠ n in atTop, HasBipartiteDiracMargin (G n) n ε) :
    Whp (fun n ↦ edgeOrderMeasure (G n))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (G n)) | tauTwo (G n) σ = tauHam (G n) σ}) := by
  obtain ⟨ξ₁, hξ₁, hsparse_all⟩ :=
    sparse_expander_almost_twoFactor_exists G A B hε0 hbal hdirac
  obtain ⟨ξ₂, hξ₂, hboost_all⟩ := existence_booster_pair G A B hε0 hbal hdirac
  let ξ : ℝ := min ξ₁ ξ₂ / 2
  have hξ_pos : 0 < ξ := by dsimp only [ξ]; positivity
  have hξ_lt₁ : ξ < ξ₁ :=
    (half_lt_self (lt_min hξ₁ hξ₂)).trans_le (min_le_left _ _)
  have hξ_lt₂ : ξ < ξ₂ :=
    (half_lt_self (lt_min hξ₁ hξ₂)).trans_le (min_le_right _ _)
  have hsparse := hsparse_all ξ ⟨hξ_pos, hξ_lt₁⟩
  have hboost := hboost_all ξ ⟨hξ_pos, hξ_lt₂⟩
  have hlog_ev : ∀ᶠ n : ℕ in atTop, 4 / ξ ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (4 / ξ)
  refine whp_eventually_mono G (whp_inter_edgeOrder G hsparse hboost) ?_
  filter_upwards [hbal, hlog_ev, eventually_ge_atTop 2] with n hbn hlog hn2 σ ⟨hsp, hbst⟩
  obtain ⟨R₀, hR₀H, hR₀_conn, hR₀_exp, hR₀_pot, hR₀_ec⟩ := hsp
  have h4_le : 4 ≤ ξ * Real.log (n : ℝ) :=
    (mul_div_cancel₀ 4 hξ_pos.ne').symm.trans_le (mul_le_mul_of_nonneg_left hlog hξ_pos.le)
  have h4n_le : 4 * (n : ℝ) ≤ ξ * (n : ℝ) * Real.log (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h4_le (Nat.cast_nonneg n)
    have heq : ξ * Real.log (n : ℝ) * (n : ℝ) = ξ * (n : ℝ) * Real.log (n : ℝ) := by ring
    linarith only [hmul, heq]
  have hbudget : (edgeCount R₀ : ℝ) + 4 * (n : ℝ) ≤ 5 * ξ * (n : ℝ) * Real.log (n : ℝ) := by
    linarith only [hR₀_ec, h4n_le]
  let H := processGraph (G n) σ (tauTwo (G n) σ)
  have hHG : H ≤ G n := processGraph_le (G n) σ (tauTwo (G n) σ)
  have hHam : H.IsHamiltonian :=
    isHamiltonian_of_booster_closure hbn hHG hR₀H hR₀_conn hR₀_exp hR₀_pot hbudget hbst
  have htau2_le_G : tauTwo (G n) σ ≤ edgeCount (G n) := by
    rw [tauTwo_def]
    exact hittingTime_le_edgeCount (G n) _ σ
  have htauHam_le : tauHam (G n) σ ≤ tauTwo (G n) σ := by
    rw [tauHam_def]
    exact hittingTime_le_of_holds (G n) SimpleGraph.IsHamiltonian σ htau2_le_G hHam
  have hcard3 : 3 ≤ Fintype.card (V n) := by rw [hbn.card_eq]; omega
  have htau2_le_Ham : tauTwo (G n) σ ≤ tauHam (G n) σ := tauTwo_le_tauHam hcard3 σ
  exact le_antisymm htau2_le_Ham htauHam_le

end MainHittingTime

/-! ### 3. Complete Bipartite Non-Vacuity (`K_{n, n}`) -/

section NonVacuity

/-- **Genuine domain non-vacuity (`K_{n, n}`)**: For the complete balanced bipartite graph sequence
`K_{n, n}`, with high probability `τ_2(K_{n, n}) = τ_ℋ(K_{n, n})`. -/
theorem main_hitting_time_eq_completeBipartite :
    Whp (fun n ↦ edgeOrderMeasure (completeBipartiteGraph (Fin n) (Fin n)))
      (fun n ↦ {σ : Equiv.Perm (edgeFin (completeBipartiteGraph (Fin n) (Fin n))) |
        tauTwo (completeBipartiteGraph (Fin n) (Fin n)) σ =
          tauHam (completeBipartiteGraph (Fin n) (Fin n)) σ}) := by
  let G : ∀ n, SimpleGraph (Fin n ⊕ Fin n) := fun n ↦ completeBipartiteGraph (Fin n) (Fin n)
  let A : ∀ n, Finset (Fin n ⊕ Fin n) := fun _ ↦ Finset.univ.image Sum.inl
  let B : ∀ n, Finset (Fin n ⊕ Fin n) := fun _ ↦ Finset.univ.image Sum.inr
  refine main_hitting_time_eq G A B (ε := 1 / 2) (by norm_num) ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    rw [isBalancedBipartite_def]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro x hxA hxB
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hxA) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hxB) with ⟨j, _, h⟩
      cases h
    · intro x y hadj
      rcases x with i | i <;> rcases y with j | j <;> simp [G] at hadj
      · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    · ext x
      rcases x with i | j <;> simp [A, B]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  · refine Eventually.of_forall fun n ↦ ?_
    classical
    rw [hasBipartiteDiracMargin_def]
    intro v
    have hdeg_n : deg (G n) v = n := by
      rw [deg_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      rcases v with i | i
      · have heq : (G n).neighborFinset (Sum.inl i) =
            (Finset.univ : Finset (Fin n)).image Sum.inr := by
          ext y
          rw [SimpleGraph.mem_neighborFinset]
          rcases y with j | j <;> simp [G]
        rw [heq, Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_univ, Fintype.card_fin]
      · have heq : (G n).neighborFinset (Sum.inr i) =
            (Finset.univ : Finset (Fin n)).image Sum.inl := by
          ext y
          rw [SimpleGraph.mem_neighborFinset]
          rcases y with j | j <;> simp [G]
        rw [heq, Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_univ, Fintype.card_fin]
    rw [hdeg_n]
    linarith

end NonVacuity

end Papers.arxiv_2606_11992
