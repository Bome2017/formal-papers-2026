module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharareh Alipour, Ermiya Farokhnejad,
   "Distributed Dominating Set With Optimal Rounds and Message Size in Bounded Arboricity
   Graphs", arXiv:2606.15411, https://arxiv.org/abs/2606.15411. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15411.Protocol

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation Ratio Analysis and Main Theorems

This module formalizes the complete approximation-ratio analysis (Section 2.3) and both main
theorems (Theorem 1.1 `thm:mainn` and Theorem 1.2 `thm:main1`) of Sharareh Alipour and Ermiya
Farokhnejad, *Distributed Dominating Set With Optimal Rounds and Message Size in Bounded
Arboricity Graphs* (`arXiv:2606.15411`).

## Main results

- `claim_S_C` (`claim:S-C`): `((k / (2 * α)) - 1) * |S| ≤ |C|` whenever every `s ∈ S` has at
  least `k` neighbors in `C`.
- `cor_Si_compare_to_Ci` (`cor:Si-compare-to-Ci`): `((Δ + 1) / (5 * α * β^i)) * |S_i| ≤ |C_i|`.
- `lem_Ci_compare_to_Di` (`lem:Ci-compare-to-Di`):
  `|C_j| ≤ ((Δ + 1) / β^(j-1)) * |D_j'| + ∑_{i=1}^j |N^+(D_i'', C_j)|`.
- `lem_upper_bound_for_S` (`lem:upper-bound-for-S`):
  `|S| ≤ 5αβ |D'| + (5α / (Δ + 1)) ∑_{j=1}^ℓ ∑_{i=1}^j β^j |N^+(D_i'', C_j)|`.
- `lem_v_star` (`lem:v-star`): for `v⋆ ∈ D_i''`,
  `∑_{j=i}^ℓ β^j |N^+(v⋆, C_j)| ≤ (log_β(Δ + 1) + β) * (Δ + 1)`.
- `cor_sum_neighbors_bound` (`cor:sum-neighbors-bound`):
  `∑_{i=1}^ℓ ∑_{j=i}^ℓ β^j |N^+(D_i'', C_j)| ≤ (log_β(Δ + 1) + β) * (Δ + 1) * |D''|`.
- `mdsProtocol_main1` and `thm_main1` (`thm:main1`): deterministic
  `10α(β + log_β(Δ + 1))`-approximation in `4 ⌈log_β(Δ + 1)⌉` 1-bit rounds without knowing `α`.
- `optBeta`, `optMdsProtocol`, `optRounds`, `optMdsProtocol_mainn`, and `thm_mainn`
  (`thm:mainn`): setting `β = log Δ / log log Δ` achieves deterministic
  `O(α · log Δ / log log Δ)`-approximation in `O(log Δ / log log Δ)` 1-bit rounds without
  knowing `α` (with explicit universal constants `50` and `20` for all `Δ ≥ 3`).
-/

public section

namespace Papers.arxiv_2606_15411

open Cslib.Distributed.LocalGraph

/-! ### Claim 2.2 and Corollary 2.3: comparing `|S_i|` to `|C_i|` -/

section StageOne

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Double counting of edges between `S` and `C`: each edge in `E[S ∪ C]` is counted at most
twice among pairs `(s, c)` with `s ∈ S`, `c ∈ C`, and `G.Adj s c`. -/
private theorem sum_card_neighbor_inter_le_two_mul_inducedEdgeFinset (S C : Finset V) :
    ∑ s ∈ S, (G.neighborFinset s ∩ C).card ≤ 2 * (inducedEdgeFinset G (S ∪ C)).card := by
  let P : Finset (Σ _ : V, V) := S.sigma fun s ↦ G.neighborFinset s ∩ C
  have hPcard : P.card = ∑ s ∈ S, (G.neighborFinset s ∩ C).card := Finset.card_sigma _ _
  rw [← hPcard]
  let f : (Σ _ : V, V) → Sym2 V := fun p ↦ s(p.1, p.2)
  have hmaps : ∀ p ∈ P, f p ∈ inducedEdgeFinset G (S ∪ C) := by
    intro ⟨s, c⟩ hp
    rw [Finset.mem_sigma, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hp
    exact sym2_mem_inducedEdgeFinset.mpr
      ⟨hp.2.1, Finset.mem_union_left C hp.1, Finset.mem_union_right S hp.2.2⟩
  have hfiber : ∀ e ∈ inducedEdgeFinset G (S ∪ C),
      (P.filter fun p ↦ f p = e).card ≤ 2 := by
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : (P.filter fun p ↦ f p = s(a, b)) ⊆ ({⟨a, b⟩, ⟨b, a⟩} : Finset (Σ _ : V, V)) := by
        intro ⟨s, c⟩ hp
        rw [Finset.mem_filter] at hp
        have heq : s(s, c) = s(a, b) := hp.2
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := P)
    (t := inducedEdgeFinset G (S ∪ C)) hmaps
  calc P.card
      = ∑ e ∈ inducedEdgeFinset G (S ∪ C), (P.filter fun p ↦ f p = e).card := hsum
    _ ≤ ∑ _e ∈ inducedEdgeFinset G (S ∪ C), 2 := Finset.sum_le_sum hfiber
    _ = 2 * (inducedEdgeFinset G (S ∪ C)).card := by simp [Nat.mul_comm]

omit [Fintype V] in
/-- **Claim 2.2** (`claim:S-C`): In a graph of arboricity at most `α` (`1 ≤ α`), if every
`s ∈ S` has at least `k` neighbors in `C`, then `((k / (2 * α)) - 1) * |S| ≤ |C|`. -/
theorem claim_S_C [Finite V] {α : ℕ} (hα : 1 ≤ α) (hG : HasArboricityLe G α)
    {S C : Finset V} {k : ℝ}
    (hk : ∀ s ∈ S, k ≤ ((G.neighborFinset s ∩ C).card : ℝ)) :
    (k / (2 * (α : ℝ)) - 1) * (S.card : ℝ) ≤ (C.card : ℝ) := by
  have := Fintype.ofFinite V
  by_cases hS : S = ∅
  · subst hS
    simp
  · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
    have hUCne : (S ∪ C).Nonempty := hSne.mono Finset.subset_union_left
    have hsum_k : k * (S.card : ℝ) ≤ ∑ s ∈ S, ((G.neighborFinset s ∩ C).card : ℝ) := by
      calc k * (S.card : ℝ)
          = ∑ _s ∈ S, k := by simp [mul_comm]
        _ ≤ ∑ s ∈ S, ((G.neighborFinset s ∩ C).card : ℝ) := Finset.sum_le_sum hk
    have hdc : (∑ s ∈ S, (G.neighborFinset s ∩ C).card : ℕ) ≤
        2 * (inducedEdgeFinset G (S ∪ C)).card :=
      sum_card_neighbor_inter_le_two_mul_inducedEdgeFinset S C
    have hnw : (inducedEdgeFinset G (S ∪ C)).card ≤ α * ((S ∪ C).card - 1) :=
      card_inducedEdgeFinset_le_mul_sub_one hG hUCne
    have hunion : (S ∪ C).card ≤ S.card + C.card := Finset.card_union_le S C
    have hchain_nat :
        ∑ s ∈ S, (G.neighborFinset s ∩ C).card ≤ 2 * α * (S.card + C.card) := by
      have hsub : (S ∪ C).card - 1 ≤ S.card + C.card := by omega
      calc ∑ s ∈ S, (G.neighborFinset s ∩ C).card
          ≤ 2 * (inducedEdgeFinset G (S ∪ C)).card := hdc
        _ ≤ 2 * (α * ((S ∪ C).card - 1)) := Nat.mul_le_mul_left 2 hnw
        _ ≤ 2 * (α * (S.card + C.card)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left α hsub)
        _ = 2 * α * (S.card + C.card) := by ring
    have hchain :
        k * (S.card : ℝ) ≤ 2 * (α : ℝ) * ((S.card : ℝ) + (C.card : ℝ)) := by
      have hcast : (∑ s ∈ S, ((G.neighborFinset s ∩ C).card : ℝ)) ≤
          2 * (α : ℝ) * ((S.card : ℝ) + (C.card : ℝ)) := by
        exact_mod_cast hchain_nat
      exact hsum_k.trans hcast
    have : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
    have h2αpos : (0 : ℝ) < 2 * (α : ℝ) := by positivity
    rw [show (k / (2 * (α : ℝ)) - 1) * (S.card : ℝ) =
        (k * (S.card : ℝ) - 2 * (α : ℝ) * (S.card : ℝ)) / (2 * (α : ℝ)) by
          field_simp]
    rw [div_le_iff₀ h2αpos]
    linarith

/-- **Corollary 2.3** (`cor:Si-compare-to-Ci`): For each `1 ≤ i ≤ ℓ`,
`((Δ + 1) / (5 * α * β^i)) * |S_i| ≤ |C_i|`. -/
theorem cor_Si_compare_to_Ci {N : PortNumbering G} {α Δ : ℕ} {β : ℝ}
    (hα : 1 ≤ α) (hβ : 1 < β) (hG : HasArboricityLe G α)
    {i : ℕ} (hi1 : 1 ≤ i) :
    (((Δ : ℝ) + 1) / (5 * (α : ℝ) * β ^ i)) * ((addedSet G N Δ β i).card : ℝ) ≤
      ((newlyDominated G N Δ β i).card : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hα1 : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
  have hβpos : 0 < β := by linarith
  have : 0 < β ^ (k + 1) := pow_pos hβpos _
  by_cases hcase : 1 ≤ ((Δ : ℝ) + 1) / (5 * (α : ℝ) * β ^ (k + 1))
  · -- Case 1: `(Δ + 1) / (5αβ^i) ≥ 1`
    let t : ℝ := ((Δ : ℝ) + 1) / β ^ (k + 1)
    have ht_ge : 5 * (α : ℝ) ≤ t := by
      have h5 : 0 < 5 * (α : ℝ) := by positivity
      have heq : ((Δ : ℝ) + 1) / (5 * (α : ℝ) * β ^ (k + 1)) = t / (5 * (α : ℝ)) := by
        dsimp only [t]
        field_simp
      rw [heq, le_div_iff₀ h5] at hcase
      linarith
    have hnbr : ∀ s ∈ addedSet G N Δ β (k + 1),
        t - 1 ≤ ((G.neighborFinset s ∩ newlyDominated G N Δ β (k + 1)).card : ℝ) := by
      intro s hs
      obtain ⟨u, hu⟩ := (mem_addedSet_succ G).mp hs
      have hthr : t ≤ (residualDeg G (iterSet G N Δ β k) s : ℝ) := vote_threshold hu
      have hsub : closedNeighborFinset G s \ closedNeighborhood G (iterSet G N Δ β k) ⊆
          insert s (G.neighborFinset s ∩ newlyDominated G N Δ β (k + 1)) := by
        intro w hw
        rw [Finset.mem_sdiff] at hw
        rcases mem_closedNeighborFinset.mp hw.1 with rfl | hsw
        · exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, newlyDominated_succ,
            Finset.mem_sdiff]
          refine ⟨hsw, mem_closedNeighborhood.mpr ⟨s, hs, hw.1⟩, hw.2⟩
      have hcard : residualDeg G (iterSet G N Δ β k) s ≤
          (G.neighborFinset s ∩ newlyDominated G N Δ β (k + 1)).card + 1 := by
        rw [residualDeg_eq]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hcardR : (residualDeg G (iterSet G N Δ β k) s : ℝ) ≤
          ((G.neighborFinset s ∩ newlyDominated G N Δ β (k + 1)).card : ℝ) + 1 := by
        exact_mod_cast hcard
      linarith
    have hclaim := claim_S_C hα hG hnbr
    have hcoeff : ((Δ : ℝ) + 1) / (5 * (α : ℝ) * β ^ (k + 1)) ≤
        (t - 1) / (2 * (α : ℝ)) - 1 := by
      have heq : ((Δ : ℝ) + 1) / (5 * (α : ℝ) * β ^ (k + 1)) = t / (5 * (α : ℝ)) := by
        dsimp only [t]
        field_simp
      rw [heq]
      have h10 : (0 : ℝ) < 10 * (α : ℝ) := by positivity
      have hmul : 2 * t ≤ 5 * (t - 1) - 10 * (α : ℝ) := by linarith
      rw [show (t - 1) / (2 * (α : ℝ)) - 1 = (5 * (t - 1) - 10 * (α : ℝ)) / (10 * (α : ℝ)) by
            field_simp; ring]
      rw [show t / (5 * (α : ℝ)) = (2 * t) / (10 * (α : ℝ)) by field_simp; ring]
      exact div_le_div_of_nonneg_right hmul h10.le
    have hnonneg : (0 : ℝ) ≤ ((addedSet G N Δ β (k + 1)).card : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_right hcoeff hnonneg).trans hclaim
  · -- Case 2: `(Δ + 1) / (5αβ^i) ≤ 1`
    have hle1 : ((Δ : ℝ) + 1) / (5 * (α : ℝ) * β ^ (k + 1)) ≤ 1 := le_of_not_ge hcase
    have hcard_le : (addedSet G N Δ β (k + 1)).card ≤ (newlyDominated G N Δ β (k + 1)).card := by
      let f : V → V := fun v ↦
        if h : ∃ u : V, vote G N Δ β (iterSet G N Δ β k) (k + 1) u = some v then
          h.choose
        else v
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro v hv
        have hex : ∃ u : V, vote G N Δ β (iterSet G N Δ β k) (k + 1) u = some v :=
          (mem_addedSet_succ G).mp hv
        have hf : f v = hex.choose := by simp only [f, hex, ↓reduceDIte]
        have hvote : vote G N Δ β (iterSet G N Δ β k) (k + 1) (f v) = some v := by
          rw [hf]
          exact hex.choose_spec
        rw [Finset.mem_coe, newlyDominated_succ, Finset.mem_sdiff]
        exact ⟨mem_closedNeighborhood.mpr
            ⟨v, hv, mem_closedNeighborFinset_comm.mp (vote_mem_closedNeighborFinset hvote)⟩,
          vote_notMem_closedNeighborhood hvote⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have hex₁ : ∃ u : V, vote G N Δ β (iterSet G N Δ β k) (k + 1) u = some v₁ :=
          (mem_addedSet_succ G).mp hv₁
        have hex₂ : ∃ u : V, vote G N Δ β (iterSet G N Δ β k) (k + 1) u = some v₂ :=
          (mem_addedSet_succ G).mp hv₂
        have h1 : vote G N Δ β (iterSet G N Δ β k) (k + 1) (f v₁) = some v₁ := by
          simpa only [f, hex₁, ↓reduceDIte] using hex₁.choose_spec
        have h2 : vote G N Δ β (iterSet G N Δ β k) (k + 1) (f v₂) = some v₂ := by
          simpa only [f, hex₂, ↓reduceDIte] using hex₂.choose_spec
        rw [heq] at h1
        have hsome : some v₁ = some v₂ := h1.symm.trans h2
        injection hsome
    have hcardR : ((addedSet G N Δ β (k + 1)).card : ℝ) ≤
        ((newlyDominated G N Δ β (k + 1)).card : ℝ) := by exact_mod_cast hcard_le
    have hnonneg : (0 : ℝ) ≤ ((addedSet G N Δ β (k + 1)).card : ℝ) := by positivity
    calc (((Δ : ℝ) + 1) / (5 * (α : ℝ) * β ^ (k + 1))) * ((addedSet G N Δ β (k + 1)).card : ℝ)
        ≤ 1 * ((addedSet G N Δ β (k + 1)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hle1 hnonneg
      _ = ((addedSet G N Δ β (k + 1)).card : ℝ) := one_mul _
      _ ≤ ((newlyDominated G N Δ β (k + 1)).card : ℝ) := hcardR

end StageOne

/-! ### Lemmas 2.4–2.6 and Corollary 2.7: bounding `|C_j|` and `|S|` via `D⋆` -/

section StageTwo

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
variable {N : PortNumbering G} {Δ : ℕ} {β : ℝ}

/-- Each vertex `v ∈ D_j'` dominates at most `(Δ + 1) / β^(j-1)` vertices of `C_j`. -/
private theorem card_closedNeighborhoodIn_optLocal_le
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hβ : 1 < β)
    {Dstar : Finset V} {j : ℕ} (hj1 : 1 ≤ j)
    {v : V} (hv : v ∈ optLocal G N Δ β Dstar j) :
    ((closedNeighborhoodIn G {v} (newlyDominated G N Δ β j)).card : ℝ) ≤
      ((Δ : ℝ) + 1) / β ^ (j - 1) := by
  by_cases hj : j = 1
  · subst hj
    simp only [Nat.sub_self, pow_zero, div_one]
    have hle : (closedNeighborhoodIn G {v} (newlyDominated G N Δ β 1)).card ≤ Δ + 1 := by
      have hsub : closedNeighborhoodIn G {v} (newlyDominated G N Δ β 1) ⊆
          closedNeighborFinset G v := by
        intro w hw
        have hmem := (mem_closedNeighborhoodIn.mp hw).1
        rwa [closedNeighborhood_singleton] at hmem
      calc (closedNeighborhoodIn G {v} (newlyDominated G N Δ β 1)).card
          ≤ (closedNeighborFinset G v).card := Finset.card_le_card hsub
        _ = G.degree v + 1 := card_closedNeighborFinset G v
        _ ≤ Δ + 1 := Nat.add_le_add_right (hdeg v) 1
    exact_mod_cast hle
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    obtain ⟨m', hm⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    by_contra hlt
    push Not at hlt
    have hvC : v ∈ newlyDominated G N Δ β (m + 1) :=
      optLocal_subset_newlyDominated hΔ hβ Dstar hv
    rw [newlyDominated_succ, Finset.mem_sdiff] at hvC
    have hv_not_m : v ∉ closedNeighborhood G (iterSet G N Δ β m) := hvC.2
    have hsub_deg : closedNeighborhoodIn G {v} (newlyDominated G N Δ β (m + 1)) ⊆
        closedNeighborFinset G v \ closedNeighborhood G (iterSet G N Δ β m') := by
      intro w hw
      rw [mem_closedNeighborhoodIn, closedNeighborhood_singleton, newlyDominated_succ,
        Finset.mem_sdiff] at hw
      refine Finset.mem_sdiff.mpr ⟨hw.1, fun hmem ↦ hw.2.2 ?_⟩
      exact closedNeighborhood_mono G (iterSet_mono (by omega)) hmem
    have hdeg_ge : ((closedNeighborhoodIn G {v} (newlyDominated G N Δ β (m + 1))).card : ℝ) ≤
        (residualDeg G (iterSet G N Δ β m') v : ℝ) := by
      rw [residualDeg_eq]
      exact_mod_cast Finset.card_le_card hsub_deg
    have hthr : ((Δ : ℝ) + 1) / β ^ (m' + 1) ≤ (residualDeg G (iterSet G N Δ β m') v : ℝ) := by
      rw [← hm]
      linarith
    have hv_not_m' : v ∉ closedNeighborhood G (iterSet G N Δ β m') := fun hmem ↦
      hv_not_m (closedNeighborhood_mono G (iterSet_mono (by omega)) hmem)
    obtain ⟨w, hw⟩ := vote_isSome_of_candidate hv_not_m'
      ⟨v, self_mem_closedNeighborFinset G v, hthr⟩
    have hw_add : w ∈ addedSet G N Δ β (m' + 1) := (mem_addedSet_succ G).mpr ⟨v, hw⟩
    have hv_dom : v ∈ closedNeighborhood G (iterSet G N Δ β m) := by
      rw [hm]
      exact mem_closedNeighborhood.mpr
        ⟨w, addedSet_subset_iterSet m' hw_add,
          mem_closedNeighborFinset_comm.mp (vote_mem_closedNeighborFinset hw)⟩
    exact hv_not_m hv_dom

/-- **Lemma 2.4** (`lem:Ci-compare-to-Di`): For each `1 ≤ j ≤ ℓ` and any dominating set `D⋆`,
`|C_j| ≤ ((Δ + 1) / β^(j-1)) * |D_j'| + ∑_{i=1}^j |N^+(D_i'', C_j)|`. -/
theorem lem_Ci_compare_to_Di
    (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hβ : 1 < β)
    {Dstar : Finset V} (hDstar : G.IsDominatingSet (Dstar : Set V))
    {j : ℕ} (hj1 : 1 ≤ j) (hjℓ : j ≤ numIters Δ β) :
    ((newlyDominated G N Δ β j).card : ℝ) ≤
      (((Δ : ℝ) + 1) / β ^ (j - 1)) * ((optLocal G N Δ β Dstar j).card : ℝ) +
        ∑ i ∈ Finset.Icc 1 j,
          ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
            (newlyDominated G N Δ β j)).card : ℝ) := by
  have hcover : newlyDominated G N Δ β j ⊆
      closedNeighborhoodIn G (optLocal G N Δ β Dstar j) (newlyDominated G N Δ β j) ∪
        (Finset.Icc 1 j).biUnion fun i ↦
          closedNeighborhoodIn G (optCross G N Δ β Dstar i) (newlyDominated G N Δ β j) := by
    intro u hu
    have hu_dom : u ∈ closedNeighborhood G Dstar := by
      rw [isDominatingSet_iff_closedNeighborhood_eq_univ.mp hDstar]
      exact Finset.mem_univ u
    obtain ⟨v, hvD, huv⟩ := mem_closedNeighborhood.mp hu_dom
    have hv_part : v ∈ (Finset.Icc 1 (numIters Δ β)).biUnion (optPart G N Δ β Dstar) := by
      rw [biUnion_optPart_eq hΔ hβ Dstar]
      exact hvD
    obtain ⟨i, hiIcc, hvi⟩ := Finset.mem_biUnion.mp hv_part
    have hv_in_Cj : v ∈ closedNeighborhood G (newlyDominated G N Δ β j) :=
      mem_closedNeighborhood.mpr ⟨u, hu, mem_closedNeighborFinset_comm.mp huv⟩
    have hi_le_j : i ≤ j := by
      by_contra hgt
      have hjlt : j < i := lt_of_not_ge hgt
      exact ((mem_optPart G).mp hvi).2.2 j hjlt hv_in_Cj
    have hi_mem : i ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hiIcc).1, hi_le_j⟩
    rw [Finset.mem_union]
    by_cases hij : i = j
    · subst hij
      rw [← optLocal_union_optCross Dstar i, Finset.mem_union] at hvi
      rcases hvi with hvL | hvC
      · exact Or.inl (mem_closedNeighborhoodIn.mpr
          ⟨mem_closedNeighborhood.mpr ⟨v, hvL, huv⟩, hu⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr
          ⟨i, hi_mem, mem_closedNeighborhoodIn.mpr
            ⟨mem_closedNeighborhood.mpr ⟨v, hvC, huv⟩, hu⟩⟩)
    · have hilt : i < j := lt_of_le_of_ne hi_le_j hij
      have hvC : v ∈ optCross G N Δ β Dstar i :=
        (mem_optCross G).mpr ⟨hvi, j, hilt, hjℓ, hv_in_Cj⟩
      exact Or.inr (Finset.mem_biUnion.mpr
        ⟨i, hi_mem, mem_closedNeighborhoodIn.mpr
          ⟨mem_closedNeighborhood.mpr ⟨v, hvC, huv⟩, hu⟩⟩)
  have hcard_split : (newlyDominated G N Δ β j).card ≤
      (closedNeighborhoodIn G (optLocal G N Δ β Dstar j) (newlyDominated G N Δ β j)).card +
        ∑ i ∈ Finset.Icc 1 j,
          (closedNeighborhoodIn G (optCross G N Δ β Dstar i)
            (newlyDominated G N Δ β j)).card := by
    calc (newlyDominated G N Δ β j).card
        ≤ (closedNeighborhoodIn G (optLocal G N Δ β Dstar j) (newlyDominated G N Δ β j) ∪
            (Finset.Icc 1 j).biUnion fun i ↦
              closedNeighborhoodIn G (optCross G N Δ β Dstar i)
                (newlyDominated G N Δ β j)).card := Finset.card_le_card hcover
      _ ≤ (closedNeighborhoodIn G (optLocal G N Δ β Dstar j) (newlyDominated G N Δ β j)).card +
            ((Finset.Icc 1 j).biUnion fun i ↦
              closedNeighborhoodIn G (optCross G N Δ β Dstar i)
                (newlyDominated G N Δ β j)).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _
  have hlocal :
      ((closedNeighborhoodIn G (optLocal G N Δ β Dstar j) (newlyDominated G N Δ β j)).card : ℝ) ≤
        (((Δ : ℝ) + 1) / β ^ (j - 1)) * ((optLocal G N Δ β Dstar j).card : ℝ) := by
    have hsum_nat := card_closedNeighborhoodIn_le_sum G
      (optLocal G N Δ β Dstar j) (newlyDominated G N Δ β j)
    have hsumR :
        ((closedNeighborhoodIn G (optLocal G N Δ β Dstar j)
            (newlyDominated G N Δ β j)).card : ℝ) ≤
          ∑ v ∈ optLocal G N Δ β Dstar j,
            ((closedNeighborhoodIn G {v} (newlyDominated G N Δ β j)).card : ℝ) := by
      exact_mod_cast hsum_nat
    calc ((closedNeighborhoodIn G (optLocal G N Δ β Dstar j)
            (newlyDominated G N Δ β j)).card : ℝ)
        ≤ ∑ v ∈ optLocal G N Δ β Dstar j,
            ((closedNeighborhoodIn G {v} (newlyDominated G N Δ β j)).card : ℝ) := hsumR
      _ ≤ ∑ _v ∈ optLocal G N Δ β Dstar j, (((Δ : ℝ) + 1) / β ^ (j - 1)) :=
          Finset.sum_le_sum fun v hv ↦
            card_closedNeighborhoodIn_optLocal_le hΔ hdeg hβ hj1 hv
      _ = (((Δ : ℝ) + 1) / β ^ (j - 1)) * ((optLocal G N Δ β Dstar j).card : ℝ) := by
          simp [mul_comm]
  have hsplitR : ((newlyDominated G N Δ β j).card : ℝ) ≤
      ((closedNeighborhoodIn G (optLocal G N Δ β Dstar j) (newlyDominated G N Δ β j)).card : ℝ) +
        ∑ i ∈ Finset.Icc 1 j,
          ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
            (newlyDominated G N Δ β j)).card : ℝ) := by
    exact_mod_cast hcard_split
  linarith

/-- **Lemma 2.5** (`lem:upper-bound-for-S`):
`|S| ≤ 5αβ |D'| + (5α / (Δ + 1)) ∑_{j=1}^ℓ ∑_{i=1}^j β^j |N^+(D_i'', C_j)|`. -/
theorem lem_upper_bound_for_S {α : ℕ}
    (hα : 1 ≤ α) (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hβ : 1 < β)
    (hG : HasArboricityLe G α) {Dstar : Finset V} (hDstar : G.IsDominatingSet (Dstar : Set V)) :
    ((mdsOutput G N Δ β).card : ℝ) ≤
      5 * (α : ℝ) * β * ((optLocalUnion G N Δ β Dstar).card : ℝ) +
        (5 * (α : ℝ) / ((Δ : ℝ) + 1)) *
          ∑ j ∈ Finset.Icc 1 (numIters Δ β),
            ∑ i ∈ Finset.Icc 1 j,
              β ^ j * ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
                (newlyDominated G N Δ β j)).card : ℝ) := by
  have : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hβpos : 0 < β := by linarith
  have : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  rw [mdsOutput_eq_iterSet, card_iterSet_eq_sum_addedSet hβpos, card_optLocalUnion]
  push_cast
  have hterm : ∀ j ∈ Finset.Icc 1 (numIters Δ β),
      ((addedSet G N Δ β j).card : ℝ) ≤
        5 * (α : ℝ) * β * ((optLocal G N Δ β Dstar j).card : ℝ) +
          (5 * (α : ℝ) / ((Δ : ℝ) + 1)) *
            ∑ i ∈ Finset.Icc 1 j,
              β ^ j * ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
                (newlyDominated G N Δ β j)).card : ℝ) := by
    intro j hj
    obtain ⟨hj1, hjℓ⟩ := Finset.mem_Icc.mp hj
    have hcor := cor_Si_compare_to_Ci (N := N) (Δ := Δ) hα hβ hG hj1
    have hlem := lem_Ci_compare_to_Di (N := N) hΔ hdeg hβ hDstar hj1 hjℓ
    have hpow : 0 < β ^ j := pow_pos hβpos j
    have hfac_pos : (0 : ℝ) < 5 * (α : ℝ) * β ^ j / ((Δ : ℝ) + 1) := by positivity
    have hSj : ((addedSet G N Δ β j).card : ℝ) ≤
        (5 * (α : ℝ) * β ^ j / ((Δ : ℝ) + 1)) * ((newlyDominated G N Δ β j).card : ℝ) := by
      have h1 : (((Δ : ℝ) + 1) / (5 * (α : ℝ) * β ^ j)) * ((addedSet G N Δ β j).card : ℝ) ≤
          ((newlyDominated G N Δ β j).card : ℝ) := hcor
      have hmul := mul_le_mul_of_nonneg_left h1 hfac_pos.le
      have hcancel : (5 * (α : ℝ) * β ^ j / ((Δ : ℝ) + 1)) *
          ((((Δ : ℝ) + 1) / (5 * (α : ℝ) * β ^ j)) * ((addedSet G N Δ β j).card : ℝ)) =
          ((addedSet G N Δ β j).card : ℝ) := by
        field_simp
      linarith
    have hβsplit : β ^ j = β * β ^ (j - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp [pow_succ, mul_comm]
    have hpow_prev : 0 < β ^ (j - 1) := pow_pos hβpos (j - 1)
    have hrhs_eq :
        (5 * (α : ℝ) * β ^ j / ((Δ : ℝ) + 1)) *
          ((((Δ : ℝ) + 1) / β ^ (j - 1)) * ((optLocal G N Δ β Dstar j).card : ℝ) +
            ∑ i ∈ Finset.Icc 1 j,
              ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
                (newlyDominated G N Δ β j)).card : ℝ)) =
        5 * (α : ℝ) * β * ((optLocal G N Δ β Dstar j).card : ℝ) +
          (5 * (α : ℝ) / ((Δ : ℝ) + 1)) *
            ∑ i ∈ Finset.Icc 1 j,
              β ^ j * ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
                (newlyDominated G N Δ β j)).card : ℝ) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · rw [hβsplit]
        field_simp
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    calc ((addedSet G N Δ β j).card : ℝ)
        ≤ (5 * (α : ℝ) * β ^ j / ((Δ : ℝ) + 1)) * ((newlyDominated G N Δ β j).card : ℝ) := hSj
      _ ≤ (5 * (α : ℝ) * β ^ j / ((Δ : ℝ) + 1)) *
            ((((Δ : ℝ) + 1) / β ^ (j - 1)) * ((optLocal G N Δ β Dstar j).card : ℝ) +
              ∑ i ∈ Finset.Icc 1 j,
                ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
                  (newlyDominated G N Δ β j)).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hlem hfac_pos.le
      _ = _ := hrhs_eq
  calc ∑ j ∈ Finset.Icc 1 (numIters Δ β), ((addedSet G N Δ β j).card : ℝ)
      ≤ ∑ j ∈ Finset.Icc 1 (numIters Δ β),
          (5 * (α : ℝ) * β * ((optLocal G N Δ β Dstar j).card : ℝ) +
            (5 * (α : ℝ) / ((Δ : ℝ) + 1)) *
              ∑ i ∈ Finset.Icc 1 j,
                β ^ j * ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
                  (newlyDominated G N Δ β j)).card : ℝ)) := Finset.sum_le_sum hterm
    _ = 5 * (α : ℝ) * β *
          (∑ j ∈ Finset.Icc 1 (numIters Δ β), ((optLocal G N Δ β Dstar j).card : ℝ)) +
        (5 * (α : ℝ) / ((Δ : ℝ) + 1)) *
          ∑ j ∈ Finset.Icc 1 (numIters Δ β),
            ∑ i ∈ Finset.Icc 1 j,
              β ^ j * ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
                (newlyDominated G N Δ β j)).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **Lemma 2.6** (`lem:v-star`): For each `1 ≤ i ≤ ℓ` and every `v⋆ ∈ D_i''`,
`∑_{j=i}^ℓ β^j |N^+(v⋆, C_j)| ≤ (log_β(Δ + 1) + β) * (Δ + 1)`. -/
theorem lem_v_star
    (hΔ : 1 ≤ Δ) (hβ : 1 < β) {Dstar : Finset V}
    {i : ℕ} (hi1 : 1 ≤ i) {vstar : V} (hv : vstar ∈ optCross G N Δ β Dstar i) :
    ∑ j ∈ Finset.Icc i (numIters Δ β),
      β ^ j * ((closedNeighborhoodIn G {vstar} (newlyDominated G N Δ β j)).card : ℝ) ≤
      (Real.logb β ((Δ : ℝ) + 1) + β) * ((Δ : ℝ) + 1) := by
  have hβpos : 0 < β := by linarith
  have hΔpos : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  obtain ⟨_, j₀, hj₀_gt, hj₀_le, hj₀_mem⟩ := (mem_optCross G).mp hv
  let x : ℕ → ℕ := fun j ↦ (closedNeighborhoodIn G {vstar} (newlyDominated G N Δ β j)).card
  let hits : Finset ℕ := (Finset.Icc 1 (numIters Δ β)).filter fun j ↦
    (closedNeighborhoodIn G {vstar} (newlyDominated G N Δ β j)).Nonempty
  have hj₀_hit : j₀ ∈ hits := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, hj₀_le⟩, ?_⟩
    obtain ⟨u, huC, huv⟩ := mem_closedNeighborhood.mp hj₀_mem
    exact ⟨u, mem_closedNeighborhoodIn.mpr
      ⟨by rw [closedNeighborhood_singleton]; exact mem_closedNeighborFinset_comm.mp huv, huC⟩⟩
  let t : ℕ := hits.max' ⟨j₀, hj₀_hit⟩
  have ht_mem : t ∈ hits := Finset.max'_mem hits ⟨j₀, hj₀_hit⟩
  have ht_ge_j₀ : j₀ ≤ t := Finset.le_max' hits j₀ hj₀_hit
  have ht_gt_i : i + 1 ≤ t := by omega
  have ht_le_ℓ : t ≤ numIters Δ β := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht_mem).1).2
  have ht_nonempty : (closedNeighborhoodIn G {vstar} (newlyDominated G N Δ β t)).Nonempty :=
    (Finset.mem_filter.mp ht_mem).2
  have hx_zero_gt : ∀ j ∈ Finset.Icc i (numIters Δ β), t < j → x j = 0 := by
    intro j hj htj
    by_contra hne
    have hnonempty : (closedNeighborhoodIn G {vstar} (newlyDominated G N Δ β j)).Nonempty :=
      Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have hj_hit : j ∈ hits := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hj).2⟩, hnonempty⟩
    have hle : j ≤ t := Finset.le_max' hits j hj_hit
    omega
  -- Key claim (eq:sum-xi): for every `i ≤ k ≤ t - 1`, `∑_{r=k}^t x_r ≤ (Δ + 1) / β^k`
  have hsum_xi : ∀ k, i ≤ k → k ≤ t - 1 →
      (∑ r ∈ Finset.Icc k t, (x r : ℝ)) ≤ ((Δ : ℝ) + 1) / β ^ k := by
    intro k hk1 hk2
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_contra hgt
    push Not at hgt
    -- `C_k, …, C_t` are pairwise disjoint and all undominated at start of iteration `k`
    have hsub : (Finset.Icc (k' + 1) t).biUnion
        (fun r ↦ closedNeighborhoodIn G {vstar} (newlyDominated G N Δ β r)) ⊆
        closedNeighborFinset G vstar \ closedNeighborhood G (iterSet G N Δ β k') := by
      intro w hw
      obtain ⟨r, hrIcc, hwr⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hw_nbr, hw_Cr⟩ := mem_closedNeighborhoodIn.mp hwr
      rw [closedNeighborhood_singleton] at hw_nbr
      refine Finset.mem_sdiff.mpr ⟨hw_nbr, fun hdom ↦ ?_⟩
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by
        have := (Finset.mem_Icc.mp hrIcc).1; omega⟩
      rw [newlyDominated_succ, Finset.mem_sdiff] at hw_Cr
      exact hw_Cr.2 (closedNeighborhood_mono G (iterSet_mono (by
        have := (Finset.mem_Icc.mp hrIcc).1; omega)) hdom)
    have hdisj : Set.PairwiseDisjoint (Finset.Icc (k' + 1) t : Set ℕ)
        (fun r ↦ closedNeighborhoodIn G {vstar} (newlyDominated G N Δ β r)) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      exact Finset.disjoint_left.mp (pairwise_disjoint_newlyDominated hne)
        (mem_closedNeighborhoodIn.mp hw₁).2 (mem_closedNeighborhoodIn.mp hw₂).2
    have hcard_eq :
        ((Finset.Icc (k' + 1) t).biUnion
          (fun r ↦ closedNeighborhoodIn G {vstar} (newlyDominated G N Δ β r))).card =
          ∑ r ∈ Finset.Icc (k' + 1) t, x r :=
      Finset.card_biUnion hdisj
    have hdeg_ge : (∑ r ∈ Finset.Icc (k' + 1) t, (x r : ℝ)) ≤
        (residualDeg G (iterSet G N Δ β k') vstar : ℝ) := by
      rw [residualDeg_eq]
      exact_mod_cast (hcard_eq ▸ Finset.card_le_card hsub)
    have hthr : ((Δ : ℝ) + 1) / β ^ (k' + 1) ≤
        (residualDeg G (iterSet G N Δ β k') vstar : ℝ) := hgt.le.trans hdeg_ge
    obtain ⟨u, hu⟩ := ht_nonempty
    obtain ⟨hu_nbr, hu_Ct⟩ := mem_closedNeighborhoodIn.mp hu
    rw [closedNeighborhood_singleton] at hu_nbr
    obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hu_not_t' : u ∉ closedNeighborhood G (iterSet G N Δ β t') := by
      rw [ht', newlyDominated_succ, Finset.mem_sdiff] at hu_Ct
      exact hu_Ct.2
    have hu_not_k' : u ∉ closedNeighborhood G (iterSet G N Δ β k') := fun hmem ↦
      hu_not_t' (closedNeighborhood_mono G (iterSet_mono (by omega)) hmem)
    obtain ⟨w, hw⟩ := vote_isSome_of_candidate hu_not_k'
      ⟨vstar, mem_closedNeighborFinset_comm.mp hu_nbr, hthr⟩
    have hw_add : w ∈ addedSet G N Δ β (k' + 1) := (mem_addedSet_succ G).mpr ⟨u, hw⟩
    have hu_dom_k : u ∈ closedNeighborhood G (iterSet G N Δ β (k' + 1)) :=
      mem_closedNeighborhood.mpr
        ⟨w, addedSet_subset_iterSet k' hw_add,
          mem_closedNeighborFinset_comm.mp (vote_mem_closedNeighborFinset hw)⟩
    exact hu_not_t' (closedNeighborhood_mono G (iterSet_mono (by omega)) hu_dom_k)
  -- Split `∑_{j=i}^ℓ β^j x_j = ∑_{j=i}^{t-1} β^j x_j + β^t x_t`
  have hsum_eq :
      ∑ j ∈ Finset.Icc i (numIters Δ β), β ^ j * (x j : ℝ) =
        (∑ j ∈ Finset.Icc i (t - 1), β ^ j * (x j : ℝ)) + β ^ t * (x t : ℝ) := by
    have hsplit1 : ∑ j ∈ Finset.Icc i (numIters Δ β), β ^ j * (x j : ℝ) =
        ∑ j ∈ Finset.Icc i t, β ^ j * (x j : ℝ) := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right ht_le_ℓ) ?_).symm
      intro j hj hnot
      rw [Finset.mem_Icc] at hj hnot
      have htj : t < j := by omega
      simp [hx_zero_gt j (Finset.mem_Icc.mpr hj) htj]
    rw [hsplit1]
    have hIcc : Finset.Icc i t = insert t (Finset.Icc i (t - 1)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  rw [hsum_eq]
  have hprefix : ∑ j ∈ Finset.Icc i (t - 1), β ^ j * (x j : ℝ) ≤
      ((t - i : ℕ) : ℝ) * ((Δ : ℝ) + 1) := by
    have hterm : ∀ j ∈ Finset.Icc i (t - 1), β ^ j * (x j : ℝ) ≤ (Δ : ℝ) + 1 := by
      intro j hj
      obtain ⟨hji, hjt⟩ := Finset.mem_Icc.mp hj
      have hxj : (x j : ℝ) ≤ ∑ r ∈ Finset.Icc j t, (x r : ℝ) :=
        Finset.single_le_sum (f := fun r ↦ (x r : ℝ))
          (fun r _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hle : (x j : ℝ) ≤ ((Δ : ℝ) + 1) / β ^ j := hxj.trans (hsum_xi j hji hjt)
      have hpow : 0 < β ^ j := pow_pos hβpos j
      calc β ^ j * (x j : ℝ)
          ≤ β ^ j * (((Δ : ℝ) + 1) / β ^ j) := mul_le_mul_of_nonneg_left hle hpow.le
        _ = (Δ : ℝ) + 1 := by field_simp
    calc ∑ j ∈ Finset.Icc i (t - 1), β ^ j * (x j : ℝ)
        ≤ ∑ _j ∈ Finset.Icc i (t - 1), ((Δ : ℝ) + 1) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc i (t - 1)).card : ℝ) * ((Δ : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((t - i : ℕ) : ℝ) * ((Δ : ℝ) + 1) := by
          congr 1
          rw [Nat.card_Icc]
          exact_mod_cast (show t - 1 + 1 - i = t - i by omega)
  have hlast : β ^ t * (x t : ℝ) ≤ β * ((Δ : ℝ) + 1) := by
    have hxt : (x t : ℝ) ≤ ∑ r ∈ Finset.Icc (t - 1) t, (x r : ℝ) :=
      Finset.single_le_sum (f := fun r ↦ (x r : ℝ))
        (fun r _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hle : (x t : ℝ) ≤ ((Δ : ℝ) + 1) / β ^ (t - 1) :=
      hxt.trans (hsum_xi (t - 1) (by omega) le_rfl)
    have : 0 < β ^ (t - 1) := pow_pos hβpos (t - 1)
    have hβt : β ^ t = β * β ^ (t - 1) := by
      obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [ht', Nat.add_sub_cancel, pow_succ, mul_comm]
    calc β ^ t * (x t : ℝ)
        ≤ β ^ t * (((Δ : ℝ) + 1) / β ^ (t - 1)) :=
          mul_le_mul_of_nonneg_left hle (pow_pos hβpos t).le
      _ = β * ((Δ : ℝ) + 1) := by rw [hβt]; field_simp
  have hti_le_log : ((t - i : ℕ) : ℝ) ≤ Real.logb β ((Δ : ℝ) + 1) := by
    have hlog_pos : 0 < Real.logb β ((Δ : ℝ) + 1) := by
      apply Real.logb_pos hβ
      have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    have hceil_lt : (numIters Δ β : ℝ) < Real.logb β ((Δ : ℝ) + 1) + 1 := by
      rw [numIters_eq]
      exact Nat.ceil_lt_add_one hlog_pos.le
    have hnat : t - i + 1 ≤ numIters Δ β := by omega
    have hnatR : ((t - i : ℕ) : ℝ) + 1 ≤ (numIters Δ β : ℝ) := by exact_mod_cast hnat
    linarith
  calc (∑ j ∈ Finset.Icc i (t - 1), β ^ j * (x j : ℝ)) + β ^ t * (x t : ℝ)
      ≤ ((t - i : ℕ) : ℝ) * ((Δ : ℝ) + 1) + β * ((Δ : ℝ) + 1) := add_le_add hprefix hlast
    _ = (((t - i : ℕ) : ℝ) + β) * ((Δ : ℝ) + 1) := by ring
    _ ≤ (Real.logb β ((Δ : ℝ) + 1) + β) * ((Δ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hΔpos.le

/-- **Corollary 2.7** (`cor:sum-neighbors-bound`):
`∑_{i=1}^ℓ ∑_{j=i}^ℓ β^j |N^+(D_i'', C_j)| ≤ (log_β(Δ + 1) + β) * (Δ + 1) * |D''|`. -/
theorem cor_sum_neighbors_bound
    (hΔ : 1 ≤ Δ) (hβ : 1 < β) (Dstar : Finset V) :
    ∑ i ∈ Finset.Icc 1 (numIters Δ β),
      ∑ j ∈ Finset.Icc i (numIters Δ β),
        β ^ j * ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
          (newlyDominated G N Δ β j)).card : ℝ) ≤
      (Real.logb β ((Δ : ℝ) + 1) + β) * ((Δ : ℝ) + 1) *
        ((optCrossUnion G N Δ β Dstar).card : ℝ) := by
  have hβpos : 0 < β := by linarith
  rw [card_optCrossUnion]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  calc ∑ j ∈ Finset.Icc i (numIters Δ β),
        β ^ j * ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
          (newlyDominated G N Δ β j)).card : ℝ)
      ≤ ∑ j ∈ Finset.Icc i (numIters Δ β),
          β ^ j * ∑ v ∈ optCross G N Δ β Dstar i,
            ((closedNeighborhoodIn G {v} (newlyDominated G N Δ β j)).card : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_pos hβpos j).le
        exact_mod_cast card_closedNeighborhoodIn_le_sum G
          (optCross G N Δ β Dstar i) (newlyDominated G N Δ β j)
    _ = ∑ v ∈ optCross G N Δ β Dstar i,
          ∑ j ∈ Finset.Icc i (numIters Δ β),
            β ^ j * ((closedNeighborhoodIn G {v} (newlyDominated G N Δ β j)).card : ℝ) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ _v ∈ optCross G N Δ β Dstar i,
          (Real.logb β ((Δ : ℝ) + 1) + β) * ((Δ : ℝ) + 1) :=
        Finset.sum_le_sum fun v hv ↦ lem_v_star hΔ hβ hi1 hv
    _ = (Real.logb β ((Δ : ℝ) + 1) + β) * ((Δ : ℝ) + 1) *
          ((optCross G N Δ β Dstar i).card : ℝ) := by
        simp [mul_comm]

/-- Index-swap identity `∑_{j=1}^ℓ ∑_{i=1}^j f i j = ∑_{i=1}^ℓ ∑_{j=i}^ℓ f i j`. -/
private theorem sum_Icc_triangular_swap {M : Type*} [AddCommMonoid M] (ℓ : ℕ)
    (f : ℕ → ℕ → M) :
    ∑ j ∈ Finset.Icc 1 ℓ, ∑ i ∈ Finset.Icc 1 j, f i j =
      ∑ i ∈ Finset.Icc 1 ℓ, ∑ j ∈ Finset.Icc i ℓ, f i j := by
  have hlhs : ∑ j ∈ Finset.Icc 1 ℓ, ∑ i ∈ Finset.Icc 1 j, f i j =
      ∑ j ∈ Finset.Icc 1 ℓ, ∑ i ∈ Finset.Icc 1 ℓ, if i ≤ j then f i j else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_Icc, Finset.mem_filter]
    have := (Finset.mem_Icc.mp hj).2
    omega
  have hrhs : ∑ i ∈ Finset.Icc 1 ℓ, ∑ j ∈ Finset.Icc i ℓ, f i j =
      ∑ i ∈ Finset.Icc 1 ℓ, ∑ j ∈ Finset.Icc 1 ℓ, if i ≤ j then f i j else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp only [Finset.mem_Icc, Finset.mem_filter]
    have := (Finset.mem_Icc.mp hi).1
    omega
  rw [hlhs, hrhs, Finset.sum_comm]

omit [DecidableEq V] in
/-- Tight `5α(β + log_β(Δ + 1))` approximation bound for `mdsProtocol Δ β` against any
dominating set `D⋆`. -/
theorem mdsOutput_card_le_five_mul {α : ℕ}
    (hα : 1 ≤ α) (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hβ : 1 < β)
    (hG : HasArboricityLe G α) {Dstar : Finset V} (hDstar : G.IsDominatingSet (Dstar : Set V)) :
    ((mdsOutput G N Δ β).card : ℝ) ≤
      5 * (α : ℝ) * (β + Real.logb β ((Δ : ℝ) + 1)) * (Dstar.card : ℝ) := by
  classical
  have : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  have hlog_nonneg : 0 ≤ Real.logb β ((Δ : ℝ) + 1) := by
    apply Real.logb_nonneg hβ
    have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have h1 := lem_upper_bound_for_S (N := N) hα hΔ hdeg hβ hG hDstar
  have h2 := cor_sum_neighbors_bound (G := G) (N := N) hΔ hβ Dstar
  have hswap := sum_Icc_triangular_swap (numIters Δ β)
    (fun i j ↦ β ^ j * ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
      (newlyDominated G N Δ β j)).card : ℝ))
  have hcard_sum : (optLocalUnion G N Δ β Dstar).card + (optCrossUnion G N Δ β Dstar).card =
      Dstar.card := by
    rw [← Finset.card_union_of_disjoint (optLocalUnion_disjoint_optCrossUnion Dstar),
      optLocalUnion_union_optCrossUnion hΔ hβ Dstar]
  have hcard_sumR : ((optLocalUnion G N Δ β Dstar).card : ℝ) +
      ((optCrossUnion G N Δ β Dstar).card : ℝ) = (Dstar.card : ℝ) := by
    exact_mod_cast hcard_sum
  have h3 : ((mdsOutput G N Δ β).card : ℝ) ≤
      5 * (α : ℝ) * β * ((optLocalUnion G N Δ β Dstar).card : ℝ) +
        5 * (α : ℝ) * (Real.logb β ((Δ : ℝ) + 1) + β) *
          ((optCrossUnion G N Δ β Dstar).card : ℝ) := by
    calc ((mdsOutput G N Δ β).card : ℝ)
        ≤ 5 * (α : ℝ) * β * ((optLocalUnion G N Δ β Dstar).card : ℝ) +
            (5 * (α : ℝ) / ((Δ : ℝ) + 1)) *
              ∑ i ∈ Finset.Icc 1 (numIters Δ β),
                ∑ j ∈ Finset.Icc i (numIters Δ β),
                  β ^ j * ((closedNeighborhoodIn G (optCross G N Δ β Dstar i)
                    (newlyDominated G N Δ β j)).card : ℝ) := by
          rwa [← hswap]
      _ ≤ 5 * (α : ℝ) * β * ((optLocalUnion G N Δ β Dstar).card : ℝ) +
            (5 * (α : ℝ) / ((Δ : ℝ) + 1)) *
              ((Real.logb β ((Δ : ℝ) + 1) + β) * ((Δ : ℝ) + 1) *
                ((optCrossUnion G N Δ β Dstar).card : ℝ)) := by
          gcongr
      _ = 5 * (α : ℝ) * β * ((optLocalUnion G N Δ β Dstar).card : ℝ) +
            5 * (α : ℝ) * (Real.logb β ((Δ : ℝ) + 1) + β) *
              ((optCrossUnion G N Δ β Dstar).card : ℝ) := by
          congr 1
          field_simp
  have hnonneg_extra : 0 ≤ 5 * (α : ℝ) * Real.logb β ((Δ : ℝ) + 1) *
      ((optLocalUnion G N Δ β Dstar).card : ℝ) := by positivity
  have hrhs_eq :
      5 * (α : ℝ) * (β + Real.logb β ((Δ : ℝ) + 1)) * (Dstar.card : ℝ) =
        5 * (α : ℝ) * β * ((optLocalUnion G N Δ β Dstar).card : ℝ) +
          5 * (α : ℝ) * (Real.logb β ((Δ : ℝ) + 1) + β) *
            ((optCrossUnion G N Δ β Dstar).card : ℝ) +
          5 * (α : ℝ) * Real.logb β ((Δ : ℝ) + 1) *
            ((optLocalUnion G N Δ β Dstar).card : ℝ) := by
    rw [← hcard_sumR]
    ring
  linarith

omit [DecidableEq V] in
/-- Approximation bound `10α(β + log_β(Δ + 1)) * |D⋆|` matching the paper's constant `10`. -/
theorem mdsOutput_card_le_ten_mul {α : ℕ}
    (hα : 1 ≤ α) (hΔ : 1 ≤ Δ) (hdeg : ∀ v, G.degree v ≤ Δ) (hβ : 1 < β)
    (hG : HasArboricityLe G α) {Dstar : Finset V} (hDstar : G.IsDominatingSet (Dstar : Set V)) :
    ((mdsOutput G N Δ β).card : ℝ) ≤
      10 * (α : ℝ) * (β + Real.logb β ((Δ : ℝ) + 1)) * (Dstar.card : ℝ) := by
  have h5 := mdsOutput_card_le_five_mul (N := N) hα hΔ hdeg hβ hG hDstar
  have hlog_nonneg : 0 ≤ Real.logb β ((Δ : ℝ) + 1) := by
    apply Real.logb_nonneg hβ
    have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have : 0 ≤ 5 * (α : ℝ) * (β + Real.logb β ((Δ : ℝ) + 1)) * (Dstar.card : ℝ) := by
    positivity
  linarith

end StageTwo

/-! ### Main Theorems (Theorem 1.2 `thm:main1` and Theorem 1.1 `thm:mainn`) -/

section MainTheorems

/-- **Theorem 1.2 (explicit protocol form)** (`thm:main1`): For any `β > 1` and `Δ ≥ 1`, the
deterministic 1-bit-message protocol `mdsProtocol Δ β` (which depends only on `Δ` and `β`,
requiring no prior knowledge of `α`) runs in `4 * ⌈log_β(Δ + 1)⌉` rounds and produces a
dominating set of size at most `10α(β + log_β(Δ + 1)) · OPT(G)` on every finite graph of
arboricity at most `α` (`1 ≤ α`) and maximum degree at most `Δ`. -/
theorem mdsProtocol_main1 {Δ : ℕ} {β : ℝ} (hΔ : 1 ≤ Δ) (hβ : 1 < β) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (N : PortNumbering G)
      {α : ℕ}, 1 ≤ α → HasArboricityLe G α → (∀ v, G.degree v ≤ Δ) →
      let S := Finset.univ.filter fun u ↦
        (mdsProtocol Δ β).run N (fun _ ↦ ()) (4 * Nat.ceil (Real.logb β ((Δ : ℝ) + 1))) u = true
      G.IsDominatingSet (S : Set V) ∧
      (S.card : ℝ) ≤ 10 * (α : ℝ) * (β + Real.logb β ((Δ : ℝ) + 1)) *
        (dominationNumber G : ℝ) := by
  intro V _ G _ N α hα hG hdeg
  classical
  have hS_eq :
      (Finset.univ.filter fun u ↦
        (mdsProtocol Δ β).run N (fun _ ↦ ())
          (4 * Nat.ceil (Real.logb β ((Δ : ℝ) + 1))) u = true) =
      mdsOutput G N Δ β := by
    ext u
    rw [Finset.mem_filter, mem_mdsOutput, numRounds_eq, numIters_eq]
    simp
  dsimp only
  rw [hS_eq]
  refine ⟨mdsOutput_isDominatingSet hΔ hβ, ?_⟩
  obtain ⟨Dstar, hDstar, hDcard⟩ := exists_isDominatingSet_card_eq_dominationNumber G
  rw [← hDcard]
  exact mdsOutput_card_le_ten_mul (N := N) hα hΔ hdeg hβ hG hDstar

/-- **Theorem 1.2** (`thm:main1`): For any `β > 1` and `Δ ≥ 1`, there exists a deterministic
1-bit-per-round synchronous distributed protocol (`PortProtocol Unit NodeState Bool Bool`,
independent of the arboricity `α`) running in `4 * ⌈log_β(Δ + 1)⌉` rounds that computes a
`10α(β + log_β(Δ + 1))`-approximate dominating set on every finite graph with arboricity at
most `α` and maximum degree at most `Δ`. -/
theorem thm_main1 {Δ : ℕ} {β : ℝ} (hΔ : 1 ≤ Δ) (hβ : 1 < β) :
    ∃ (S_st : Type) (P : PortProtocol Unit S_st Bool Bool),
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (N : PortNumbering G)
        {α : ℕ}, 1 ≤ α → HasArboricityLe G α → (∀ v, G.degree v ≤ Δ) →
        let S := Finset.univ.filter fun u ↦
          P.run N (fun _ ↦ ()) (4 * Nat.ceil (Real.logb β ((Δ : ℝ) + 1))) u = true
        G.IsDominatingSet (S : Set V) ∧
        (S.card : ℝ) ≤ 10 * (α : ℝ) * (β + Real.logb β ((Δ : ℝ) + 1)) *
          (dominationNumber G : ℝ) :=
  ⟨NodeState, mdsProtocol Δ β, mdsProtocol_main1 hΔ hβ⟩

/-- Optimal trade-off parameter `β(Δ) = log Δ / log log Δ` for Theorem 1.1 (`thm:mainn`). -/
noncomputable def optBeta (Δ : ℕ) : ℝ :=
  Real.log (Δ : ℝ) / Real.log (Real.log (Δ : ℝ))

/-- Optimal-round 1-bit distributed dominating-set protocol `mdsProtocol Δ (optBeta Δ)`. -/
noncomputable def optMdsProtocol (Δ : ℕ) : PortProtocol Unit NodeState Bool Bool :=
  mdsProtocol Δ (optBeta Δ)

/-- Round complexity `4 * ⌈log_{β(Δ)}(Δ + 1)⌉` of `optMdsProtocol Δ`. -/
noncomputable def optRounds (Δ : ℕ) : ℕ :=
  numRounds Δ (optBeta Δ)

private theorem one_lt_log_of_three_le {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    1 < Real.log (Δ : ℝ) := by
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hΔR : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have h1 : Real.exp 1 < (Δ : ℝ) := lt_of_lt_of_le he hΔR
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) h1

private theorem log_log_pos_of_three_le {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    0 < Real.log (Real.log (Δ : ℝ)) :=
  Real.log_pos (one_lt_log_of_three_le hΔ)

/-- For all `Δ ≥ 3`, `2 < log Δ / log log Δ` (in fact `e ≤ log Δ / log log Δ`). -/
theorem two_lt_optBeta {Δ : ℕ} (hΔ : 3 ≤ Δ) : 2 < optBeta Δ := by
  have hx : 1 < Real.log (Δ : ℝ) := one_lt_log_of_three_le hΔ
  have hll : 0 < Real.log (Real.log (Δ : ℝ)) := log_log_pos_of_three_le hΔ
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog_div : Real.log (Real.log (Δ : ℝ) / Real.exp 1) ≤ Real.log (Δ : ℝ) / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) hexp_pos)
  rw [Real.log_div (by linarith) hexp_pos.ne', Real.log_exp] at hlog_div
  have he_le : Real.exp 1 ≤ Real.log (Δ : ℝ) / Real.log (Real.log (Δ : ℝ)) := by
    rw [le_div_iff₀ hll]
    have hmul := mul_le_mul_of_nonneg_right (show Real.log (Real.log (Δ : ℝ)) ≤
        Real.log (Δ : ℝ) / Real.exp 1 by linarith) hexp_pos.le
    rw [div_mul_cancel₀ _ hexp_pos.ne'] at hmul
    linarith
  have h2e : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  exact lt_of_lt_of_le h2e he_le

/-- For all `Δ ≥ 3`, `log(optBeta Δ) > (1 / 2) * log log Δ`. -/
private theorem half_log_log_lt_log_optBeta {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (1 / 2 : ℝ) * Real.log (Real.log (Δ : ℝ)) < Real.log (optBeta Δ) := by
  have hx : 1 < Real.log (Δ : ℝ) := one_lt_log_of_three_le hΔ
  have hll : 0 < Real.log (Real.log (Δ : ℝ)) := log_log_pos_of_three_le hΔ
  rw [optBeta, Real.log_div (by linarith) hll.ne']
  have hlog2_lt_one : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    apply Real.log_lt_log (by norm_num)
    have := Real.exp_one_gt_d9
    linarith
  have hstep : Real.log (Real.log (Real.log (Δ : ℝ)) / 2) ≤
      Real.log (Real.log (Δ : ℝ)) / 2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hll (by norm_num))
  rw [Real.log_div hll.ne' (by norm_num)] at hstep
  linarith

/-- For all `Δ ≥ 3`, `log_{optBeta Δ}(Δ + 1) ≤ 4 * (log Δ / log log Δ)`. -/
theorem logb_optBeta_le {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    Real.logb (optBeta Δ) ((Δ : ℝ) + 1) ≤ 4 * optBeta Δ := by
  have hll : 0 < Real.log (Real.log (Δ : ℝ)) := log_log_pos_of_three_le hΔ
  have hlogβ : (1 / 2 : ℝ) * Real.log (Real.log (Δ : ℝ)) < Real.log (optBeta Δ) :=
    half_log_log_lt_log_optBeta hΔ
  have hΔR : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hlog_add : Real.log ((Δ : ℝ) + 1) ≤ 2 * Real.log (Δ : ℝ) := by
    have hsq : (Δ : ℝ) + 1 ≤ (Δ : ℝ) ^ 2 := by nlinarith
    calc Real.log ((Δ : ℝ) + 1)
        ≤ Real.log ((Δ : ℝ) ^ 2) := Real.log_le_log (by linarith) hsq
      _ = 2 * Real.log (Δ : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_add_nonneg : 0 ≤ Real.log ((Δ : ℝ) + 1) :=
    Real.log_nonneg (by linarith)
  rw [Real.logb]
  calc Real.log ((Δ : ℝ) + 1) / Real.log (optBeta Δ)
      ≤ Real.log ((Δ : ℝ) + 1) / ((1 / 2 : ℝ) * Real.log (Real.log (Δ : ℝ))) :=
        div_le_div_of_nonneg_left hlog_add_nonneg (by positivity) hlogβ.le
    _ ≤ (2 * Real.log (Δ : ℝ)) / ((1 / 2 : ℝ) * Real.log (Real.log (Δ : ℝ))) :=
        div_le_div_of_nonneg_right hlog_add (by positivity)
    _ = 4 * optBeta Δ := by
        rw [optBeta]
        field_simp
        ring

/-- For all `Δ ≥ 3`, the round complexity satisfies
`optRounds Δ ≤ 20 * (log Δ / log log Δ)`. -/
theorem optRounds_le {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (optRounds Δ : ℝ) ≤ 20 * (Real.log (Δ : ℝ) / Real.log (Real.log (Δ : ℝ))) := by
  have hβ : 1 < optBeta Δ := lt_trans one_lt_two (two_lt_optBeta hΔ)
  have h2 : 2 < optBeta Δ := two_lt_optBeta hΔ
  have hlogb : Real.logb (optBeta Δ) ((Δ : ℝ) + 1) ≤ 4 * optBeta Δ := logb_optBeta_le hΔ
  have hlogb_nonneg : 0 ≤ Real.logb (optBeta Δ) ((Δ : ℝ) + 1) := by
    apply Real.logb_nonneg hβ
    have : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hceil : (numIters Δ (optBeta Δ) : ℝ) < Real.logb (optBeta Δ) ((Δ : ℝ) + 1) + 1 := by
    rw [numIters_eq]
    exact Nat.ceil_lt_add_one hlogb_nonneg
  rw [optRounds, numRounds_eq]
  push_cast
  change 4 * (numIters Δ (optBeta Δ) : ℝ) ≤ 20 * optBeta Δ
  linarith

/-- **Theorem 1.1 (explicit protocol and constants)** (`thm:mainn`): For every `Δ ≥ 3`,
the deterministic 1-bit-per-round protocol `optMdsProtocol Δ` (requiring no prior knowledge of
`α`) runs in `optRounds Δ ≤ 20 * (log Δ / log log Δ)` rounds and achieves a
`50 * α * (log Δ / log log Δ)`-approximation on every finite graph of arboricity at most `α`
(`1 ≤ α`) and maximum degree at most `Δ`. -/
theorem optMdsProtocol_mainn {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (optRounds Δ : ℝ) ≤ 20 * (Real.log (Δ : ℝ) / Real.log (Real.log (Δ : ℝ))) ∧
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (N : PortNumbering G)
      {α : ℕ}, 1 ≤ α → HasArboricityLe G α → (∀ v, G.degree v ≤ Δ) →
      let S := Finset.univ.filter fun u ↦
        (optMdsProtocol Δ).run N (fun _ ↦ ()) (optRounds Δ) u = true
      G.IsDominatingSet (S : Set V) ∧
      (S.card : ℝ) ≤ 50 * (α : ℝ) * (Real.log (Δ : ℝ) / Real.log (Real.log (Δ : ℝ))) *
        (dominationNumber G : ℝ) := by
  refine ⟨optRounds_le hΔ, ?_⟩
  intro V _ G _ N α hα hG hdeg
  have hΔ1 : 1 ≤ Δ := by omega
  have hβ : 1 < optBeta Δ := lt_trans one_lt_two (two_lt_optBeta hΔ)
  have hmain := mdsProtocol_main1 hΔ1 hβ G N hα hG hdeg
  have hrounds_eq : optRounds Δ = 4 * Nat.ceil (Real.logb (optBeta Δ) ((Δ : ℝ) + 1)) := by
    rw [optRounds, numRounds_eq, numIters_eq]
  dsimp only at hmain ⊢
  rw [optMdsProtocol, hrounds_eq]
  refine ⟨hmain.1, ?_⟩
  have hlogb : Real.logb (optBeta Δ) ((Δ : ℝ) + 1) ≤ 4 * optBeta Δ := logb_optBeta_le hΔ
  have hfac : 10 * (α : ℝ) * (optBeta Δ + Real.logb (optBeta Δ) ((Δ : ℝ) + 1)) ≤
      50 * (α : ℝ) * optBeta Δ := by
    have : (0 : ℝ) ≤ (α : ℝ) := by positivity
    nlinarith
  have hopt_nn : (0 : ℝ) ≤ (dominationNumber G : ℝ) := by positivity
  exact hmain.2.trans (mul_le_mul_of_nonneg_right hfac hopt_nn)

/-- **Theorem 1.1** (`thm:mainn`): There exist universal constants `C_approx, C_rounds > 0`
such that for every `Δ ≥ 3`, there is a deterministic 1-bit-per-round synchronous distributed
protocol (`PortProtocol Unit NodeState Bool Bool`, independent of the arboricity `α`) running
in at most `C_rounds * (log Δ / log log Δ)` rounds that computes a
`(C_approx * α * (log Δ / log log Δ))`-approximate dominating set on every finite graph of
arboricity at most `α` (`1 ≤ α`) and maximum degree at most `Δ`. -/
theorem thm_mainn :
    ∃ C_approx > (0 : ℝ), ∃ C_rounds > (0 : ℝ),
      ∀ {Δ : ℕ}, 3 ≤ Δ →
        ∃ (S_st : Type) (P : PortProtocol Unit S_st Bool Bool) (R : ℕ),
          (R : ℝ) ≤ C_rounds * (Real.log (Δ : ℝ) / Real.log (Real.log (Δ : ℝ))) ∧
          ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] (N : PortNumbering G)
            {α : ℕ}, 1 ≤ α → HasArboricityLe G α → (∀ v, G.degree v ≤ Δ) →
            let S := Finset.univ.filter fun u ↦ P.run N (fun _ ↦ ()) R u = true
            G.IsDominatingSet (S : Set V) ∧
            (S.card : ℝ) ≤ C_approx * (α : ℝ) *
              (Real.log (Δ : ℝ) / Real.log (Real.log (Δ : ℝ))) *
              (dominationNumber G : ℝ) :=
  ⟨50, by norm_num, 20, by norm_num, fun {Δ} hΔ ↦
    ⟨NodeState, optMdsProtocol Δ, optRounds Δ, optMdsProtocol_mainn hΔ⟩⟩

end MainTheorems

end Papers.arxiv_2606_15411
