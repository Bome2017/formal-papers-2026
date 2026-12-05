module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Rasmussen Lolck, Mikkel Thorup, Shuyi
   Yan, "Pivot based correlation clustering in the presence of good clusters", arXiv:2603.12052,
   https://arxiv.org/abs/2603.12052. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12052.Defs
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Section 4.1: The `Clean` and `Check` Procedures

This file formalizes Section 4.1 of Lolck, Thorup, and Yan (`arXiv:2603.12052`):
- Algorithm `Clean[α, β](C)` (`cleanOn`, `clean`) and Lemma `lem:clean` (`cleanOn_isGood`,
  `clean_isGood`);
- `(α, β)`-good and `(α, β)`-hit vertices (`IsGoodVertexOn`, `IsHitVertexOn`) and Lemma
  `lem:hit-good-cluster` (`hit_good_cluster_from_init`, `hit_good_cluster`);
- Algorithm `Check[α, β, γ](v)` (`checkPMF`, `checkWork`) and Lemmas `lem:check-false`
  (`check_false_prob`) and `lem:check-true` (`check_true_prob`), proved via
  `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` and `Cslib.Probability.PMF.pi_sum_ge_one_add_mul`.
-/

public section

namespace Papers.arxiv_2603_12052

open Finset SimpleGraph
open scoped symmDiff

/-- A step-by-step vertex-deletion sequence `S 0 ⊇ S 1 ⊇ ... ⊇ S T`, deleting one active vertex
at each step `t < T`. -/
@[ext] structure VertexDeletionTrace (V : Type*) [DecidableEq V] where
  /-- Number of single-vertex deletion steps. -/
  len : ℕ
  /-- Active vertex set after `t` deletions. -/
  active : ℕ → Finset V
  /-- Vertex deleted at step `t` (for `t < len`). -/
  deleted : ℕ → V
  /-- Each deleted vertex belongs to the current active set. -/
  deleted_mem : ∀ t < len, deleted t ∈ active t
  /-- Active set update rule `S_{t+1} = S_t \ {x_t}`. -/
  step_eq : ∀ t < len, active (t + 1) = (active t).erase (deleted t)

section CleanAndGoodVertices

variable {V : Type*} [DecidableEq V]

/-- **Algorithm `Clean[α, β](C)` (L528–537)** on an active vertex subset `S`: keeps all `u ∈ C`
with `|N_S(u) ∆ C| ≤ α |C|` and returns this set `K` if `|K| ≥ (1 - β) |C|`, else `∅`. -/
noncomputable def cleanOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (α β : ℝ) (C : Finset V) : Finset V :=
  @ite (Finset V)
    ((1 - β) * (#C : ℝ) ≤
      (#(@Finset.filter V (fun u ↦ (#(closedNeighborOn G S u ∆ C) : ℝ) ≤ α * (#C : ℝ))
        (Classical.decPred _) C) : ℝ))
    (Classical.propDecidable _)
    (@Finset.filter V (fun u ↦ (#(closedNeighborOn G S u ∆ C) : ℝ) ≤ α * (#C : ℝ))
      (Classical.decPred _) C)
    ∅

/-- **Algorithm `Clean[α, β](C)`** on the full graph `G`. -/
noncomputable def clean (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (α β : ℝ) (C : Finset V) : Finset V :=
  cleanOn G Finset.univ α β C

/-- `cleanOn G S α β C` is always a subset of `C`. -/
theorem cleanOn_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (α β : ℝ) (C : Finset V) :
    cleanOn G S α β C ⊆ C := by
  classical
  unfold cleanOn; split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

/-- Explicit membership characterization when `cleanOn` returns a nonempty set. -/
theorem cleanOn_eq_filter_of_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {α β : ℝ} {C : Finset V}
    (hne : (cleanOn G S α β C).Nonempty) :
    ∃ (inst : DecidablePred fun u ↦ (#(closedNeighborOn G S u ∆ C) : ℝ) ≤ α * (#C : ℝ)),
      cleanOn G S α β C = @Finset.filter V _ inst C ∧
      (1 - β) * (#C : ℝ) ≤ (#(cleanOn G S α β C) : ℝ) := by
  classical
  unfold cleanOn at hne ⊢
  split_ifs at hne ⊢ with h
  · exact ⟨Classical.decPred _, rfl, h⟩
  · exact absurd hne Finset.not_nonempty_empty

/-- Characterization of `(cleanOn G S α β C).Nonempty` (assuming `β < 1` or checking the
filter cardinality directly). -/
theorem cleanOn_nonempty_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {α β : ℝ} {C : Finset V} :
    (cleanOn G S α β C).Nonempty ↔
      ∃ (K : Finset V), K ⊆ C ∧ K.Nonempty ∧
        (∀ u ∈ K, (#(closedNeighborOn G S u ∆ C) : ℝ) ≤ α * (#C : ℝ)) ∧
        (1 - β) * (#C : ℝ) ≤ (#K : ℝ) := by
  classical
  constructor
  · intro hne
    obtain ⟨inst, hK, hcard⟩ := cleanOn_eq_filter_of_nonempty hne
    refine ⟨cleanOn G S α β C, cleanOn_subset G S α β C, hne, ?_, hcard⟩
    intro u hu
    rw [hK] at hu
    exact (@Finset.mem_filter V _ inst C u).mp hu |>.2
  · rintro ⟨K, hKC, hKne, hKprop, hKcard⟩
    unfold cleanOn
    set F := C.filter fun u ↦ (#(closedNeighborOn G S u ∆ C) : ℝ) ≤ α * (#C : ℝ)
    have hKF : K ⊆ F := fun u hu ↦ Finset.mem_filter.mpr ⟨hKC hu, hKprop u hu⟩
    have hFcard : (1 - β) * (#C : ℝ) ≤ (#F : ℝ) :=
      hKcard.trans (Nat.cast_le.mpr (Finset.card_le_card hKF))
    simp only [hFcard, ↓reduceIte]
    exact hKne.mono hKF

/-- When `cleanOn G S α β C = ∅` and `β < 1`, strictly fewer than `(1 - β) |C|` vertices of `C`
satisfy `|N_S(u) ∆ C| ≤ α |C|`. -/
theorem card_bad_of_cleanOn_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {α β : ℝ} {C : Finset V} (hβ : β < 1) (hC : C.Nonempty)
    (hemp : cleanOn G S α β C = ∅) :
    β * (#C : ℝ) <
      (#(C.filter fun u ↦ α * (#C : ℝ) < (#(closedNeighborOn G S u ∆ C) : ℝ)) : ℝ) := by
  classical
  set Gset := C.filter fun u ↦ (#(closedNeighborOn G S u ∆ C) : ℝ) ≤ α * (#C : ℝ)
  set Bset := C.filter fun u ↦ α * (#C : ℝ) < (#(closedNeighborOn G S u ∆ C) : ℝ)
  have hpart : #Gset + #Bset = #C := by
    have hdisj : Disjoint Gset Bset := by
      rw [Finset.disjoint_left]
      intro u huG huB
      have h1 := (Finset.mem_filter.mp huG).2
      have h2 := (Finset.mem_filter.mp huB).2
      linarith
    have hunion : Gset ∪ Bset = C := by
      ext u
      simp only [Finset.mem_union, Gset, Bset, Finset.mem_filter]
      constructor
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · intro hu
        rcases le_or_gt (#(closedNeighborOn G S u ∆ C) : ℝ) (α * (#C : ℝ)) with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hGlt : (#Gset : ℝ) < (1 - β) * (#C : ℝ) := by
    by_contra hge
    push Not at hge
    have hpos : (0 : ℝ) < (1 - β) * (#C : ℝ) :=
      mul_pos (by linarith) (Nat.cast_pos.mpr (Finset.card_pos.mpr hC))
    have hGne : Gset.Nonempty := by
      rw [← Finset.card_pos]
      exact_mod_cast (hpos.trans_le hge)
    have hne : (cleanOn G S α β C).Nonempty := by
      rw [cleanOn_nonempty_iff]
      exact ⟨Gset, Finset.filter_subset _ _, hGne,
        fun u hu ↦ (Finset.mem_filter.mp hu).2, hge⟩
    rw [hemp] at hne
    exact Finset.not_nonempty_empty hne
  have hpartR : (#Gset : ℝ) + (#Bset : ℝ) = (#C : ℝ) := by exact_mod_cast hpart
  linarith

private lemma card_symmDiff_triangle {A B C : Finset V} :
    #(A ∆ C) ≤ #(A ∆ B) + #(B ∆ C) := by
  refine (Finset.card_le_card fun x hx ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
  by_cases hxB : x ∈ B <;> tauto

private lemma card_le_card_add_symmDiff {A B : Finset V} :
    #A ≤ #B + #(A ∆ B) := by
  refine (Finset.card_le_card fun x hx ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_union, Finset.mem_symmDiff]
  by_cases hxB : x ∈ B <;> tauto

/-- **Lemma `lem:clean` (L542)** on any active vertex set `S`:
If `K = Clean[α, β](C) ≠ ∅` (with `β < 1`), then `K` is `((α + β) / (1 - β))`-good. -/
theorem cleanOn_isGood {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {α β : ℝ} (hβ : β < 1) {C : Finset V}
    (hne : (cleanOn G S α β C).Nonempty) :
    IsGoodClusterOn G S ((α + β) / (1 - β)) (cleanOn G S α β C) := by
  classical
  set K := cleanOn G S α β C
  obtain ⟨inst, hK_eq, hK_card⟩ := cleanOn_eq_filter_of_nonempty hne
  have hKC : K ⊆ C := cleanOn_subset G S α β C
  have h1mβ : (0 : ℝ) < 1 - β := by linarith
  rw [isGoodClusterOn_iff]
  intro v hv
  have hv_good : (#(closedNeighborOn G S v ∆ C) : ℝ) ≤ α * (#C : ℝ) := by
    have hv' : v ∈ @Finset.filter V _ inst C := hK_eq ▸ hv
    exact (@Finset.mem_filter V _ inst C v).mp hv' |>.2
  have htriR : (#(closedNeighborOn G S v ∆ K) : ℝ) ≤
      (#(closedNeighborOn G S v ∆ C) : ℝ) + (#(C ∆ K) : ℝ) := by
    exact_mod_cast card_symmDiff_triangle (B := C)
  have hCK : (#(C ∆ K) : ℝ) ≤ β * (#C : ℝ) := by
    have hsym : C ∆ K = C \ K := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim id (fun ⟨hxK, hxC⟩ ↦ absurd (hKC hxK) hxC), Or.inl⟩
    rw [hsym, Finset.card_sdiff_of_subset hKC, Nat.cast_sub (Finset.card_le_card hKC)]
    linarith
  have hC_le : (#C : ℝ) ≤ (#K : ℝ) / (1 - β) := by rw [le_div_iff₀ h1mβ]; linarith
  have hαβ : (α + β) * (#C : ℝ) ≤ ((α + β) / (1 - β)) * (#K : ℝ) := by
    have hsum_nn : 0 ≤ α + β := by
      have hCpos : (0 : ℝ) < (#C : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (hne.mono hKC))
      have h1 : (0 : ℝ) ≤ α * (#C : ℝ) := (Nat.cast_nonneg _).trans hv_good
      have h2 : (0 : ℝ) ≤ β * (#C : ℝ) := (Nat.cast_nonneg _).trans hCK
      nlinarith
    calc
      (α + β) * (#C : ℝ) ≤ (α + β) * ((#K : ℝ) / (1 - β)) :=
        mul_le_mul_of_nonneg_left hC_le hsum_nn
      _ = ((α + β) / (1 - β)) * (#K : ℝ) := by ring
  linarith

/-- **Lemma `lem:clean` (L542)** on the full graph `G`. -/
theorem clean_isGood {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {α β : ℝ} (hβ : β < 1) {C : Finset V} (hne : (clean G α β C).Nonempty) :
    IsGoodCluster G ((α + β) / (1 - β)) (clean G α β C) := by
  rw [isGoodCluster_iff]
  exact cleanOn_isGood hβ hne

/-- **Definition (L553)**: A vertex `v` is `(α, β)`-good in active set `S` if
`Clean[α, β](N_S(v)) ≠ ∅`. -/
def IsGoodVertexOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (α β : ℝ) (v : V) : Prop :=
  (cleanOn G S α β (closedNeighborOn G S v)).Nonempty

/-- Full-graph `(α, β)`-good vertex predicate. -/
def IsGoodVertex (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (α β : ℝ) (v : V) : Prop :=
  IsGoodVertexOn G Finset.univ α β v

/-- Characterization of `IsGoodVertexOn`. -/
theorem isGoodVertexOn_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (α β : ℝ) (v : V) :
    IsGoodVertexOn G S α β v ↔ (cleanOn G S α β (closedNeighborOn G S v)).Nonempty :=
  Iff.rfl

/-- **Definition (L557)**: A vertex `v` is `(α, β)`-hit when we delete a neighbor `x` of `v` from
`S` if `v` is `(α, β)`-good in `S.erase x` right after the deletion. -/
@[expose] def IsHitVertexOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (x : V) (α β : ℝ) (v : V) : Prop :=
  x ∈ closedNeighborOn G S v ∧ x ≠ v ∧ IsGoodVertexOn G (S.erase x) α β v

/-- Monotonicity of active sets along a `VertexDeletionTrace`. -/
theorem VertexDeletionTrace.active_anti (tr : VertexDeletionTrace V) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ tr.len) : tr.active t₂ ⊆ tr.active t₁ := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; exact Subset.rfl
  | succ k ih =>
    by_cases h : t₁ ≤ k
    · have hstep : tr.active (k + 1) ⊆ tr.active k := by
        rw [tr.step_eq k (by omega)]
        exact Finset.erase_subset _ _
      exact hstep.trans (ih h (by omega))
    · have : t₁ = k + 1 := by omega
      subst this; exact Subset.rfl

/-- Exact degree drop in a single vertex deletion: `d_{t+1}(v)` drops by `1` iff the deleted
vertex `x_t` is an adjacent neighbor of `v` in `S_t`, and stays unchanged otherwise. -/
theorem closedDegreeOn_erase_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {x v : V} :
    closedDegreeOn G (S.erase x) v =
      closedDegreeOn G S v - if x ∈ closedNeighborOn G S v then 1 else 0 := by
  rw [closedDegreeOn_eq_card, closedDegreeOn_eq_card]
  have heq : closedNeighborOn G (S.erase x) v = (closedNeighborOn G S v).erase x := by
    ext w
    simp only [mem_closedNeighborOn, Finset.mem_erase]
    tauto
  rw [heq]
  split_ifs with hx
  · exact Finset.card_erase_of_mem hx
  · rw [Finset.erase_eq_of_notMem hx, Nat.sub_zero]

/-- Number of neighbor deletions of `v` in steps `[t₀, tr.len)` equals `d_{t₀}(v) - d_T(v)`. -/
theorem count_neighbor_deletions_eq_deg_sub (G : SimpleGraph V) [DecidableRel G.Adj]
    (tr : VertexDeletionTrace V) {v : V} (hvT : v ∈ tr.active tr.len)
    {t₀ : ℕ} (ht₀ : t₀ ≤ tr.len) :
    #((Finset.Ico t₀ tr.len).filter fun t ↦ tr.deleted t ∈ closedNeighborOn G (tr.active t) v) =
      closedDegreeOn G (tr.active t₀) v - closedDegreeOn G (tr.active tr.len) v := by
  have hstep_sum : ∀ k, t₀ ≤ k → k ≤ tr.len →
      #((Finset.Ico t₀ k).filter fun t ↦ tr.deleted t ∈ closedNeighborOn G (tr.active t) v) +
        closedDegreeOn G (tr.active k) v =
      closedDegreeOn G (tr.active t₀) v := by
    intro k h1 h2
    induction k with
    | zero =>
      have : t₀ = 0 := by omega
      subst this; simp
    | succ m ih =>
      by_cases hm : t₀ ≤ m
      · have hIco : Finset.Ico t₀ (m + 1) = insert m (Finset.Ico t₀ m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hm_not : m ∉ Finset.Ico t₀ m := by simp
        have hvm : v ∈ tr.active (m + 1) := tr.active_anti (by omega) le_rfl hvT
        have hxv : tr.deleted m ≠ v := by
          intro heq
          rw [tr.step_eq m (by omega), heq] at hvm
          exact (Finset.mem_erase.mp hvm).1 rfl
        have hdeg : closedDegreeOn G (tr.active (m + 1)) v =
            closedDegreeOn G (tr.active m) v -
              if tr.deleted m ∈ closedNeighborOn G (tr.active m) v then 1 else 0 := by
          rw [tr.step_eq m (by omega)]
          exact closedDegreeOn_erase_eq G
        have hpos_if : (if tr.deleted m ∈ closedNeighborOn G (tr.active m) v then 1 else 0) ≤
            closedDegreeOn G (tr.active m) v := by
          split_ifs with hmem
          · rw [closedDegreeOn_eq_card]
            exact Finset.card_pos.mpr ⟨tr.deleted m, hmem⟩
          · exact Nat.zero_le _
        rw [hIco, Finset.filter_insert]
        split_ifs with hmem
        · rw [Finset.card_insert_of_notMem (by simp [hm_not])]
          have := ih hm (by omega)
          simp only [hmem, ↓reduceIte] at hdeg hpos_if
          omega
        · have := ih hm (by omega)
          simp only [hmem, ↓reduceIte, Nat.sub_zero] at hdeg
          omega
      · have : t₀ = m + 1 := by omega
        subst this; simp
  have htot := hstep_sum tr.len ht₀ le_rfl
  omega

/-- Core structural claim inside Appendix B.1 (L821–850): if `C ⊆ S_T` is `ε^2`-good-on-average,
`K = {u ∈ C | |N_T(u) ∆ C| ≤ ε |C|}`, `v ∈ K`, and at some earlier active set `S' ⊇ S_T` every
`u ∈ K` has `d'(u) < (1 + δ) d_T(u)`, then `v` is
`((2 ε + 2 δ)/(1 - ε), (2 ε/(1 - ε) + δ)/(1 + δ))`-good in `S'`. -/
theorem isGoodVertexOn_of_avgGood_ancestor (G : SimpleGraph V) [DecidableRel G.Adj]
    {S' S_T C : Finset V} (hsub : S_T ⊆ S') (hCT : C ⊆ S_T) (hCne : C.Nonempty)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hδ : 0 < δ)
    (havg : IsAvgGoodClusterOn G S_T (ε ^ 2) C) :
    let K := C.filter fun u ↦ (#(closedNeighborOn G S_T u ∆ C) : ℝ) ≤ ε * (#C : ℝ)
    ∀ v ∈ K,
      (∀ u ∈ K, (closedDegreeOn G S' u : ℝ) < (1 + δ) * (closedDegreeOn G S_T u : ℝ)) →
      IsGoodVertexOn G S' ((2 * ε + 2 * δ) / (1 - ε))
        ((2 * ε / (1 - ε) + δ) / (1 + δ)) v := by
  intro K v hv hd'
  have h1mε : (0 : ℝ) < 1 - ε := by linarith
  have h1pδ : (0 : ℝ) < 1 + δ := by linarith
  have hCpos : (0 : ℝ) < (#C : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hCne)
  -- Step 1: `|K| ≥ (1 - ε) |C|` by Markov's inequality on `C`.
  have hKcard : (1 - ε) * (#C : ℝ) ≤ (#K : ℝ) := by
    by_cases hεpos : 0 < ε
    · set B := C.filter fun u ↦ ε * (#C : ℝ) < (#(closedNeighborOn G S_T u ∆ C) : ℝ)
      have hdisj : Disjoint K B := by
        rw [Finset.disjoint_left]
        intro u huK huB
        have h1 := (Finset.mem_filter.mp huK).2
        have h2 := (Finset.mem_filter.mp huB).2
        linarith
      have hunion : K ∪ B = C := by
        ext u; simp only [Finset.mem_union, K, B, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hu
          rcases le_or_gt (#(closedNeighborOn G S_T u ∆ C) : ℝ) (ε * (#C : ℝ)) with h | h
          · exact Or.inl ⟨hu, h⟩
          · exact Or.inr ⟨hu, h⟩
      have hsumKB : (#K : ℝ) + (#B : ℝ) = (#C : ℝ) := by
        have hnat : #K + #B = #C := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
        exact_mod_cast hnat
      have hmarkov : (#B : ℝ) * (ε * (#C : ℝ)) ≤ ε ^ 2 * (#C : ℝ) ^ 2 := by
        calc
          (#B : ℝ) * (ε * (#C : ℝ))
              = ∑ _u ∈ B, ε * (#C : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ B, (#(closedNeighborOn G S_T u ∆ C) : ℝ) :=
                Finset.sum_le_sum fun u hu ↦ le_of_lt (Finset.mem_filter.mp hu).2
          _ ≤ ∑ u ∈ C, (#(closedNeighborOn G S_T u ∆ C) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ Nat.cast_nonneg _
          _ ≤ ε ^ 2 * (#C : ℝ) ^ 2 := (isAvgGoodClusterOn_iff G S_T (ε ^ 2) C).mp havg
      have hBle : (#B : ℝ) ≤ ε * (#C : ℝ) := by
        have hεC : 0 < ε * (#C : ℝ) := mul_pos hεpos hCpos
        nlinarith
      linarith
    · have hε0' : ε = 0 := le_antisymm (not_lt.mp hεpos) hε0
      subst hε0'
      have hsum0 : ∑ u ∈ C, (#(closedNeighborOn G S_T u ∆ C) : ℝ) ≤ 0 := by
        have := (isAvgGoodClusterOn_iff G S_T (0 ^ 2) C).mp havg
        simpa using this
      have hKeq : K = C := by
        ext u; simp only [K, Finset.mem_filter, zero_mul, and_iff_left_iff_imp]
        intro hu
        have hle := Finset.single_le_sum (f := fun x ↦ (#(closedNeighborOn G S_T x ∆ C) : ℝ))
          (fun _ _ ↦ Nat.cast_nonneg _) hu
        linarith
      rw [hKeq]; ring_nf; exact le_rfl
  -- Basic inequalities for every `u ∈ K`.
  have hKC : K ⊆ C := Finset.filter_subset _ _
  have hCK : (#(C ∆ K) : ℝ) ≤ ε * (#C : ℝ) := by
    have hsym : C ∆ K = C \ K := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
      exact ⟨fun h ↦ h.elim id (fun ⟨hxK, hxC⟩ ↦ absurd (hKC hxK) hxC), Or.inl⟩
    rw [hsym, Finset.card_sdiff_of_subset hKC, Nat.cast_sub (Finset.card_le_card hKC)]
    linarith
  have hNv_K : (#(closedNeighborOn G S_T v ∆ K) : ℝ) ≤ 2 * ε * (#C : ℝ) := by
    have htriR : (#(closedNeighborOn G S_T v ∆ K) : ℝ) ≤
        (#(closedNeighborOn G S_T v ∆ C) : ℝ) + (#(C ∆ K) : ℝ) := by
      exact_mod_cast card_symmDiff_triangle (B := C)
    linarith [(Finset.mem_filter.mp hv).2]
  have hC_dv : (1 - ε) * (#C : ℝ) ≤ (closedDegreeOn G S_T v : ℝ) := by
    rw [closedDegreeOn_eq_card]
    have hsubR : (#C : ℝ) ≤ (#(closedNeighborOn G S_T v) : ℝ) +
        (#(closedNeighborOn G S_T v ∆ C) : ℝ) := by
      rw [symmDiff_comm]; exact_mod_cast card_le_card_add_symmDiff
    linarith [(Finset.mem_filter.mp hv).2]
  have hdu_C : ∀ u ∈ K, (closedDegreeOn G S_T u : ℝ) ≤ (1 + ε) * (#C : ℝ) := by
    intro u hu
    rw [closedDegreeOn_eq_card]
    have hsubR : (#(closedNeighborOn G S_T u) : ℝ) ≤
        (#C : ℝ) + (#(closedNeighborOn G S_T u ∆ C) : ℝ) := by
      exact_mod_cast card_le_card_add_symmDiff
    linarith [(Finset.mem_filter.mp hu).2]
  -- Witness `W = N_{S'}(v) ∩ K` for `cleanOn G S' α₀ β₀ (N_{S'}(v)) ≠ ∅`.
  rw [isGoodVertexOn_iff, cleanOn_nonempty_iff]
  set W := closedNeighborOn G S' v ∩ K
  have hdv_le_dv' : (closedDegreeOn G S_T v : ℝ) ≤ (closedDegreeOn G S' v : ℝ) := by
    rw [closedDegreeOn_eq_card, closedDegreeOn_eq_card]
    exact Nat.cast_le.mpr (Finset.card_le_card (closedNeighborOn_mono hsub))
  have hW_card : (1 - (2 * ε / (1 - ε) + δ) / (1 + δ)) * (#(closedNeighborOn G S' v) : ℝ) ≤
      (#W : ℝ) := by
    have hmono : closedNeighborOn G S_T v ∩ K ⊆ W :=
      Finset.inter_subset_inter_right (closedNeighborOn_mono hsub)
    have h1 : #(closedNeighborOn G S_T v) ≤
        #(closedNeighborOn G S_T v ∩ K) + #(closedNeighborOn G S_T v ∆ K) := by
      refine (Finset.card_le_card fun x hx ↦ ?_).trans (Finset.card_union_le _ _)
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_symmDiff]
      by_cases hxK : x ∈ K <;> tauto
    have hW_ge_dv : (1 - 2 * ε / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) ≤ (#W : ℝ) := by
      have h1R : (closedDegreeOn G S_T v : ℝ) ≤
          (#W : ℝ) + (#(closedNeighborOn G S_T v ∆ K) : ℝ) := by
        rw [closedDegreeOn_eq_card]
        exact_mod_cast (h1.trans (Nat.add_le_add_right (Finset.card_le_card hmono) _))
      have hC_le_dv : (#C : ℝ) ≤ (closedDegreeOn G S_T v : ℝ) / (1 - ε) := by
        rw [le_div_iff₀ h1mε]; linarith
      have h2ε : 2 * ε * (#C : ℝ) ≤ (2 * ε / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) := by
        calc
          2 * ε * (#C : ℝ) ≤ 2 * ε * ((closedDegreeOn G S_T v : ℝ) / (1 - ε)) :=
            mul_le_mul_of_nonneg_left hC_le_dv (by linarith)
          _ = (2 * ε / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) := by ring
      linarith
    have hcoeff_nn : (0 : ℝ) ≤ 1 - 2 * ε / (1 - ε) := by
      rw [sub_nonneg, div_le_one h1mε]; linarith
    have hdv'_lt : (closedDegreeOn G S' v : ℝ) ≤ (1 + δ) * (closedDegreeOn G S_T v : ℝ) :=
      le_of_lt (hd' v hv)
    have hratio : (1 - (2 * ε / (1 - ε) + δ) / (1 + δ)) =
        (1 - 2 * ε / (1 - ε)) / (1 + δ) := by
      field_simp; ring
    rw [hratio, ← closedDegreeOn_eq_card]
    calc
      (1 - 2 * ε / (1 - ε)) / (1 + δ) * (closedDegreeOn G S' v : ℝ)
          ≤ (1 - 2 * ε / (1 - ε)) / (1 + δ) * ((1 + δ) * (closedDegreeOn G S_T v : ℝ)) :=
            mul_le_mul_of_nonneg_left hdv'_lt (div_nonneg hcoeff_nn h1pδ.le)
      _ = (1 - 2 * ε / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) := by field_simp
      _ ≤ (#W : ℝ) := hW_ge_dv
  have hW_ne : W.Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨mem_closedNeighborOn_self (hsub (hCT (hKC hv))), hv⟩⟩
  refine ⟨W, Finset.inter_subset_left, hW_ne, ?_, hW_card⟩
  intro u huW
  have huK : u ∈ K := (Finset.mem_inter.mp huW).2
  have htri : #(closedNeighborOn G S' u ∆ closedNeighborOn G S' v) ≤
      #(closedNeighborOn G S_T u ∆ closedNeighborOn G S_T v) +
      #(closedNeighborOn G S' u \ closedNeighborOn G S_T u) +
      #(closedNeighborOn G S' v \ closedNeighborOn G S_T v) := by
    have hsub1 : closedNeighborOn G S' u ∆ closedNeighborOn G S' v ⊆
        (closedNeighborOn G S_T u ∆ closedNeighborOn G S_T v) ∪
        (closedNeighborOn G S' u \ closedNeighborOn G S_T u) ∪
        (closedNeighborOn G S' v \ closedNeighborOn G S_T v) := by
      intro x hx
      simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
      have hmu : x ∈ closedNeighborOn G S_T u → x ∈ closedNeighborOn G S' u :=
        fun h ↦ closedNeighborOn_mono hsub h
      have hmv : x ∈ closedNeighborOn G S_T v → x ∈ closedNeighborOn G S' v :=
        fun h ↦ closedNeighborOn_mono hsub h
      by_cases h1 : x ∈ closedNeighborOn G S_T u <;> by_cases h2 : x ∈ closedNeighborOn G S_T v <;>
        tauto
    exact ((Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hNuNv : (#(closedNeighborOn G S_T u ∆ closedNeighborOn G S_T v) : ℝ) ≤ 2 * ε * (#C : ℝ) := by
    have h1R : (#(closedNeighborOn G S_T u ∆ closedNeighborOn G S_T v) : ℝ) ≤
        (#(closedNeighborOn G S_T u ∆ C) : ℝ) + (#(closedNeighborOn G S_T v ∆ C) : ℝ) := by
      have h1 : #(closedNeighborOn G S_T u ∆ closedNeighborOn G S_T v) ≤
          #(closedNeighborOn G S_T u ∆ C) + #(C ∆ closedNeighborOn G S_T v) :=
        card_symmDiff_triangle
      rw [symmDiff_comm C] at h1
      exact_mod_cast h1
    linarith [(Finset.mem_filter.mp huK).2, (Finset.mem_filter.mp hv).2]
  have hsdiff : ∀ w ∈ K, (#(closedNeighborOn G S' w \ closedNeighborOn G S_T w) : ℝ) ≤
      δ * (closedDegreeOn G S_T w : ℝ) := by
    intro w hw
    have hmono := closedNeighborOn_mono (G := G) (v := w) hsub
    rw [Finset.card_sdiff_of_subset hmono, Nat.cast_sub (Finset.card_le_card hmono),
      ← closedDegreeOn_eq_card, ← closedDegreeOn_eq_card]
    linarith [hd' w hw]
  have htriR : (#(closedNeighborOn G S' u ∆ closedNeighborOn G S' v) : ℝ) ≤
      (#(closedNeighborOn G S_T u ∆ closedNeighborOn G S_T v) : ℝ) +
      (#(closedNeighborOn G S' u \ closedNeighborOn G S_T u) : ℝ) +
      (#(closedNeighborOn G S' v \ closedNeighborOn G S_T v) : ℝ) := by exact_mod_cast htri
  have hC_le_dv : (#C : ℝ) ≤ (closedDegreeOn G S_T v : ℝ) / (1 - ε) := by
    rw [le_div_iff₀ h1mε]; linarith
  have hdu_dv : (closedDegreeOn G S_T u : ℝ) ≤
      ((1 + ε) / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) := by
    calc
      (closedDegreeOn G S_T u : ℝ) ≤ (1 + ε) * (#C : ℝ) := hdu_C u huK
      _ ≤ (1 + ε) * ((closedDegreeOn G S_T v : ℝ) / (1 - ε)) :=
            mul_le_mul_of_nonneg_left hC_le_dv (by linarith)
      _ = ((1 + ε) / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) := by ring
  have hcomb : 2 * ε * (#C : ℝ) + δ * (closedDegreeOn G S_T u : ℝ) +
      δ * (closedDegreeOn G S_T v : ℝ) ≤
      ((2 * ε + 2 * δ) / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) := by
    have h1 : 2 * ε * (#C : ℝ) ≤ (2 * ε / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) := by
      calc
        2 * ε * (#C : ℝ) ≤ 2 * ε * ((closedDegreeOn G S_T v : ℝ) / (1 - ε)) :=
          mul_le_mul_of_nonneg_left hC_le_dv (by linarith)
        _ = (2 * ε / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) := by ring
    have h2 : δ * (closedDegreeOn G S_T u : ℝ) ≤
        δ * (((1 + ε) / (1 - ε)) * (closedDegreeOn G S_T v : ℝ)) :=
      mul_le_mul_of_nonneg_left hdu_dv hδ.le
    have hident : (2 * ε / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) +
        δ * (((1 + ε) / (1 - ε)) * (closedDegreeOn G S_T v : ℝ)) +
        δ * (closedDegreeOn G S_T v : ℝ) =
        ((2 * ε + 2 * δ) / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) := by
      field_simp; ring
    linarith
  have hα₀_nn : (0 : ℝ) ≤ (2 * ε + 2 * δ) / (1 - ε) := div_nonneg (by linarith) h1mε.le
  rw [← closedDegreeOn_eq_card]
  calc
    (#(closedNeighborOn G S' u ∆ closedNeighborOn G S' v) : ℝ)
        ≤ 2 * ε * (#C : ℝ) + δ * (closedDegreeOn G S_T u : ℝ) +
            δ * (closedDegreeOn G S_T v : ℝ) := by linarith [hsdiff u huK, hsdiff v hv]
    _ ≤ ((2 * ε + 2 * δ) / (1 - ε)) * (closedDegreeOn G S_T v : ℝ) := hcomb
    _ ≤ ((2 * ε + 2 * δ) / (1 - ε)) * (closedDegreeOn G S' v : ℝ) :=
          mul_le_mul_of_nonneg_left hdv_le_dv' hα₀_nn

/-- **General version of Lemma `lem:hit-good-cluster`** (without any virtual round-0 assumption,
used in Lemma `lem:very-good` on any input graph `G`):
If `C ⊆ S_T` is `ε^2`-good-on-average (`0 ≤ ε ≤ 1/3`, `δ > 0`), then there exist `v ∈ C` and a
start time `t₀ ≤ T` such that:
1. For every `t ∈ [t₀, T]`, `v` is `((2ε + 2δ)/(1 - ε), (2ε/(1 - ε) + δ)/(1 + δ))`-good in `S_t`
   and `d_t(v) < (1 + δ) d_T(v)`;
2. Either `t₀ = 0`, or `v` is `((2ε + 2δ)/(1 - ε), (2ε/(1 - ε) + δ)/(1 + δ))`-hit at least
   `⌈δ d_T(v)⌉` times in steps `t ∈ [t₀ - 1, T)` while its post-deletion degree `d_{t+1}(v)` is
   strictly less than `(1 + δ) d_T(v)`. -/
theorem hit_good_cluster_from_init (G : SimpleGraph V) [DecidableRel G.Adj]
    (tr : VertexDeletionTrace V) {C : Finset V} (hCT : C ⊆ tr.active tr.len) (hCne : C.Nonempty)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hδ : 0 < δ)
    (havg : IsAvgGoodClusterOn G (tr.active tr.len) (ε ^ 2) C) :
    let α₀ := (2 * ε + 2 * δ) / (1 - ε)
    let β₀ := (2 * ε / (1 - ε) + δ) / (1 + δ)
    ∃ v ∈ C, ∃ t₀ ≤ tr.len,
      (∀ t, t₀ ≤ t → t ≤ tr.len →
        IsGoodVertexOn G (tr.active t) α₀ β₀ v ∧
        (closedDegreeOn G (tr.active t) v : ℝ) <
          (1 + δ) * (closedDegreeOn G (tr.active tr.len) v : ℝ)) ∧
      (t₀ = 0 ∨
        Nat.ceil (δ * (closedDegreeOn G (tr.active tr.len) v : ℝ)) ≤
          #(@Finset.filter ℕ (fun t ↦
            IsHitVertexOn G (tr.active t) (tr.deleted t) α₀ β₀ v ∧
            (closedDegreeOn G (tr.active (t + 1)) v : ℝ) <
              (1 + δ) * (closedDegreeOn G (tr.active tr.len) v : ℝ))
            (Classical.decPred _) (Finset.Ico (t₀ - 1) tr.len))) := by
  classical
  intro α₀ β₀
  set S_T := tr.active tr.len
  set K := C.filter fun u ↦ (#(closedNeighborOn G S_T u ∆ C) : ℝ) ≤ ε * (#C : ℝ)
  have hKC : K ⊆ C := Finset.filter_subset _ _
  have hCpos : (0 : ℝ) < (#C : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hCne)
  -- Show `K.Nonempty` (same Markov argument: `|K| ≥ (1 - ε)|C| > 0`).
  have hKne : K.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ u ∈ C, ε * (#C : ℝ) < (#(closedNeighborOn G S_T u ∆ C) : ℝ) := by
      intro u hu
      by_contra hle
      push Not at hle
      have : u ∈ K := Finset.mem_filter.mpr ⟨hu, hle⟩
      rw [hemp] at this
      exact Finset.notMem_empty u this
    have hsum_gt : ε * (#C : ℝ) ^ 2 < ∑ u ∈ C, (#(closedNeighborOn G S_T u ∆ C) : ℝ) := by
      calc
        ε * (#C : ℝ) ^ 2 = ∑ _u ∈ C, ε * (#C : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ < ∑ u ∈ C, (#(closedNeighborOn G S_T u ∆ C) : ℝ) :=
            Finset.sum_lt_sum_of_nonempty hCne hall
    have hle := (isAvgGoodClusterOn_iff G S_T (ε ^ 2) C).mp havg
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    have hε2C : ε ^ 2 * (#C : ℝ) ^ 2 ≤ ε * (#C : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hε2 (sq_nonneg _)
    linarith
  -- For each `u ∈ K`, let `t(u)` be the earliest `t ≤ tr.len` with `d_t(u) < (1 + δ) d_T(u)`.
  have hex_t : ∀ u ∈ K, ∃ t ≤ tr.len,
      (closedDegreeOn G (tr.active t) u : ℝ) <
        (1 + δ) * (closedDegreeOn G S_T u : ℝ) := by
    intro u hu
    refine ⟨tr.len, le_rfl, ?_⟩
    have hpos : (0 : ℝ) < (closedDegreeOn G S_T u : ℝ) := by
      rw [closedDegreeOn_eq_card]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr (closedNeighborOn_nonempty (hCT (hKC hu))))
    nlinarith
  let firstTime : V → ℕ := fun u ↦
    if hu : u ∈ K then Nat.find (hex_t u hu) else 0
  have hft_le : ∀ u ∈ K, firstTime u ≤ tr.len := fun u hu ↦ by
    simp only [firstTime, hu, ↓reduceDIte]
    exact (Nat.find_spec (hex_t u hu)).1
  have hft_lt : ∀ u ∈ K,
      (closedDegreeOn G (tr.active (firstTime u)) u : ℝ) <
        (1 + δ) * (closedDegreeOn G S_T u : ℝ) := fun u hu ↦ by
    simp only [firstTime, hu, ↓reduceDIte]
    exact (Nat.find_spec (hex_t u hu)).2
  have hft_min : ∀ u ∈ K, ∀ s < firstTime u,
      (1 + δ) * (closedDegreeOn G S_T u : ℝ) ≤ (closedDegreeOn G (tr.active s) u : ℝ) := by
    intro u hu s hs
    simp only [firstTime, hu, ↓reduceDIte] at hs
    have hns := Nat.find_min (hex_t u hu) hs
    push Not at hns
    exact hns (le_trans hs.le (Nat.find_spec (hex_t u hu)).1)
  -- Pick `v ∈ K` maximizing `firstTime`.
  obtain ⟨v, hvK, hv_max⟩ := Finset.exists_max_image K firstTime hKne
  refine ⟨v, hKC hvK, firstTime v, hft_le v hvK, ?_, ?_⟩
  · intro t ht1 ht2
    have hd'_all : ∀ u ∈ K,
        (closedDegreeOn G (tr.active t) u : ℝ) < (1 + δ) * (closedDegreeOn G S_T u : ℝ) := by
      intro u hu
      have htu : firstTime u ≤ t := le_trans (hv_max u hu) ht1
      have hmono : closedDegreeOn G (tr.active t) u ≤
          closedDegreeOn G (tr.active (firstTime u)) u := by
        rw [closedDegreeOn_eq_card, closedDegreeOn_eq_card]
        exact Finset.card_le_card (closedNeighborOn_mono (tr.active_anti htu ht2))
      exact lt_of_le_of_lt (Nat.cast_le.mpr hmono) (hft_lt u hu)
    exact ⟨isGoodVertexOn_of_avgGood_ancestor G (tr.active_anti ht2 le_rfl) hCT hCne
      hε0 hε hδ havg v hvK hd'_all, hd'_all v hvK⟩
  · by_cases h0 : firstTime v = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < firstTime v := Nat.pos_of_ne_zero h0
      have hprev_ge : (1 + δ) * (closedDegreeOn G S_T v : ℝ) ≤
          (closedDegreeOn G (tr.active (firstTime v - 1)) v : ℝ) :=
        hft_min v hvK (firstTime v - 1) (by omega)
      -- Every neighbor deletion of `v` in `Ico (firstTime v - 1) tr.len` is a valid `(α₀, β₀)`-hit
      -- with post-deletion degree `< (1 + δ) d_T(v)`.
      have hsub_hit :
          ((Finset.Ico (firstTime v - 1) tr.len).filter fun t ↦
              tr.deleted t ∈ closedNeighborOn G (tr.active t) v) ⊆
          ((Finset.Ico (firstTime v - 1) tr.len).filter fun t ↦
              IsHitVertexOn G (tr.active t) (tr.deleted t) α₀ β₀ v ∧
              (closedDegreeOn G (tr.active (t + 1)) v : ℝ) <
                (1 + δ) * (closedDegreeOn G S_T v : ℝ)) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
        obtain ⟨⟨ht1, ht2⟩, hdel⟩ := ht
        have ht1' : firstTime v ≤ t + 1 := by omega
        have ht2' : t + 1 ≤ tr.len := by omega
        have hxv : tr.deleted t ≠ v := by
          intro heq
          have hv_in : v ∈ tr.active (t + 1) := tr.active_anti ht2' le_rfl (hCT (hKC hvK))
          rw [tr.step_eq t ht2, heq] at hv_in
          exact (Finset.mem_erase.mp hv_in).1 rfl
        have hd'_all : ∀ u ∈ K,
            (closedDegreeOn G (tr.active (t + 1)) u : ℝ) <
              (1 + δ) * (closedDegreeOn G S_T u : ℝ) := by
          intro u hu
          have htu : firstTime u ≤ t + 1 := le_trans (hv_max u hu) ht1'
          have hmono : closedDegreeOn G (tr.active (t + 1)) u ≤
              closedDegreeOn G (tr.active (firstTime u)) u := by
            rw [closedDegreeOn_eq_card, closedDegreeOn_eq_card]
            exact Finset.card_le_card (closedNeighborOn_mono (tr.active_anti htu ht2'))
          exact lt_of_le_of_lt (Nat.cast_le.mpr hmono) (hft_lt u hu)
        have hgood : IsGoodVertexOn G (tr.active (t + 1)) α₀ β₀ v :=
          isGoodVertexOn_of_avgGood_ancestor G (tr.active_anti ht2' le_rfl) hCT hCne
            hε0 hε hδ havg v hvK hd'_all
        rw [tr.step_eq t ht2] at hgood
        exact ⟨⟨ht1, ht2⟩, ⟨⟨hdel, hxv, hgood⟩, hd'_all v hvK⟩⟩
      have hftv : firstTime v ≤ tr.len := hft_le v hvK
      have hcnt := count_neighbor_deletions_eq_deg_sub G tr (hCT (hKC hvK))
        (by omega : firstTime v - 1 ≤ tr.len)
      have hceil : Nat.ceil (δ * (closedDegreeOn G S_T v : ℝ)) ≤
          closedDegreeOn G (tr.active (firstTime v - 1)) v - closedDegreeOn G S_T v := by
        rw [Nat.ceil_le]
        have hle_deg : closedDegreeOn G S_T v ≤
            closedDegreeOn G (tr.active (firstTime v - 1)) v := by
          rw [closedDegreeOn_eq_card, closedDegreeOn_eq_card]
          exact Finset.card_le_card (closedNeighborOn_mono (tr.active_anti (by omega) le_rfl))
        rw [Nat.cast_sub hle_deg]
        linarith
      refine hceil.trans (hcnt ▸ ?_)
      convert Finset.card_le_card hsub_hit

/-- **Lemma `lem:hit-good-cluster` (L561)**:
When `C ⊆ S_T` is `ε^2`-good-on-average and every vertex `u ∈ C` initially had degree at least
`(1 + δ) d_T(u)` (the paper's round-0 condition, L819), there exist `v ∈ C` and `t₀ ≥ 1` such that
`v` is `((2ε + 2δ)/(1 - ε), (2ε/(1 - ε) + δ)/(1 + δ))`-hit at least `⌈δ d_T(v)⌉` times when its
post-deletion degree was `< (1 + δ) d_T(v)`, and `v` stayed good at every step from the first such
hit onwards. -/
theorem hit_good_cluster (G : SimpleGraph V) [DecidableRel G.Adj]
    (tr : VertexDeletionTrace V) {C : Finset V} (hCT : C ⊆ tr.active tr.len) (hCne : C.Nonempty)
    {ε δ : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) (hδ : 0 < δ)
    (havg : IsAvgGoodClusterOn G (tr.active tr.len) (ε ^ 2) C)
    (hinit : ∀ u ∈ C,
      (1 + δ) * (closedDegreeOn G (tr.active tr.len) u : ℝ) ≤
        (closedDegreeOn G (tr.active 0) u : ℝ)) :
    let α₀ := (2 * ε + 2 * δ) / (1 - ε)
    let β₀ := (2 * ε / (1 - ε) + δ) / (1 + δ)
    ∃ v ∈ C, ∃ t₀ ≤ tr.len, 1 ≤ t₀ ∧
      (∀ t, t₀ ≤ t → t ≤ tr.len → IsGoodVertexOn G (tr.active t) α₀ β₀ v) ∧
      Nat.ceil (δ * (closedDegreeOn G (tr.active tr.len) v : ℝ)) ≤
        #(@Finset.filter ℕ (fun t ↦
          IsHitVertexOn G (tr.active t) (tr.deleted t) α₀ β₀ v ∧
          (closedDegreeOn G (tr.active (t + 1)) v : ℝ) <
            (1 + δ) * (closedDegreeOn G (tr.active tr.len) v : ℝ))
          (Classical.decPred _) (Finset.Ico (t₀ - 1) tr.len)) := by
  intro α₀ β₀
  obtain ⟨v, hvC, t₀, ht₀, hgood, hcase⟩ :=
    hit_good_cluster_from_init G tr hCT hCne hε0 hε hδ havg
  have ht0_ne : t₀ ≠ 0 := by
    intro h0
    subst h0
    have hlt := (hgood 0 le_rfl (Nat.zero_le _)).2
    have hge := hinit v hvC
    linarith
  exact ⟨v, hvC, t₀, ht₀, Nat.pos_of_ne_zero ht0_ne, fun t h1 h2 ↦ (hgood t h1 h2).1,
    hcase.resolve_left ht0_ne⟩

end CleanAndGoodVertices

section CheckProcedure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number of outer samples `η = ⌈(16 / (β γ^2)) ln d⌉` in `Check[α, β, γ](v)` (L575). -/
noncomputable def checkOuterIters (d : ℕ) (β γ : ℝ) : ℕ :=
  Nat.ceil ((16 / (β * γ ^ 2)) * Real.log (d : ℝ))

/-- Number of inner samples `η' = ⌈(8 / (α γ^2)) ln (2 / (β γ))⌉` in `Check[α, β, γ](v)`
(L579). -/
noncomputable def checkInnerIters (α β γ : ℝ) : ℕ :=
  Nat.ceil ((8 / (α * γ ^ 2)) * Real.log (2 / (β * γ)))

/-- Inner loop of `Check[α, β, γ](v)` for a fixed candidate neighbor `u` (L578–588): samples
`η'` vertices uniformly with replacement from `N_S(v)` and returns `true` iff the count `k'` of
samples outside `N_S(u)` exceeds `(1/2)(1 + α(1 - γ) - d(u)/d(v)) η'`. -/
noncomputable def checkInnerPMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (α β γ : ℝ) (v : V) (hv : v ∈ S) (u : V) : PMF Bool :=
  let η' := checkInnerIters α β γ
  (Cslib.Probability.PMF.pi fun _ : Fin η' ↦
      Cslib.Probability.PMF.uniformOfFinset (closedNeighborOn G S v)
        (closedNeighborOn_nonempty hv)).map
    fun ws ↦
      decide ((1 / 2 : ℝ) *
        (1 + α * (1 - γ) - (closedDegreeOn G S u : ℝ) / (closedDegreeOn G S v : ℝ)) *
        (η' : ℝ) <
        ∑ j : Fin η', if ws j ∉ closedNeighborOn G S u then (1 : ℝ) else 0)

/-- Single outer iteration of `Check[α, β, γ](v)` (L577–588): draws `u` uniformly from `N_S(v)`
and runs `checkInnerPMF`. -/
noncomputable def checkOneSamplePMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (α β γ : ℝ) (v : V) (hv : v ∈ S) : PMF Bool :=
  (Cslib.Probability.PMF.uniformOfFinset (closedNeighborOn G S v)
    (closedNeighborOn_nonempty hv)).bind (checkInnerPMF G S α β γ v hv)

/-- **Algorithm `Check[α, β, γ](v)` (L571–596)**: runs `η = checkOuterIters (d_S(v)) β γ`
independent outer samples and returns `true` iff `k ≤ β (1 - γ) η` (`false` iff
`k > β (1 - γ) η`). -/
noncomputable def checkPMF (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (α β γ : ℝ) (v : V) (hv : v ∈ S) : PMF Bool :=
  let η := checkOuterIters (closedDegreeOn G S v) β γ
  (Cslib.Probability.PMF.pi fun _ : Fin η ↦ checkOneSamplePMF G S α β γ v hv).map
    fun bs ↦
      decide ((∑ i : Fin η, if bs i then (1 : ℝ) else 0) ≤ β * (1 - γ) * (η : ℝ))

/-- Work (total sampled neighbor queries) of `Check[α, β, γ](v)`: `η * η' = O(log d(v))`. -/
noncomputable def checkWork (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (α β γ : ℝ) (v : V) : ℕ :=
  checkOuterIters (closedDegreeOn G S v) β γ * checkInnerIters α β γ

private theorem pmf_bool_add (p : PMF Bool) : (p true).toReal + (p false).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype, Fintype.sum_bool] at h
  have h1 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (PMF.apply_ne_top p true) (PMF.apply_ne_top p false),
    ENNReal.toReal_one] at h1
  exact h1

private theorem pmf_map_apply_toReal_eq_toOuterMeasure {α β : Type*}
    (p : PMF α) (f : α → β) (b : β) :
    ((p.map f) b).toReal = (p.toOuterMeasure {a | f a = b}).toReal := by
  classical
  congr 1
  rw [PMF.map_apply, Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
  refine tsum_congr fun a ↦ ?_
  by_cases h : f a = b
  · simp [h]
  · simp [h, Ne.symm h]

omit [Fintype V] in
private theorem two_mul_card_sdiff_eq (A B : Finset V) :
    2 * (#(A \ B) : ℝ) = (#A : ℝ) - (#B : ℝ) + (#(A ∆ B) : ℝ) := by
  have hA : #A = #(A ∩ B) + #(A \ B) := (Finset.card_inter_add_card_sdiff A B).symm
  have hB : #B = #(B ∩ A) + #(B \ A) := (Finset.card_inter_add_card_sdiff B A).symm
  have hAB : #(A ∆ B) = #(A \ B) + #(B \ A) := by
    rw [symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hcomm : #(B ∩ A) = #(A ∩ B) := by rw [Finset.inter_comm]
  have hAR : (#A : ℝ) = (#(A ∩ B) : ℝ) + (#(A \ B) : ℝ) := by exact_mod_cast hA
  have hBR : (#B : ℝ) = (#(A ∩ B) : ℝ) + (#(B \ A) : ℝ) := by
    rw [hcomm] at hB; exact_mod_cast hB
  have hABR : (#(A ∆ B) : ℝ) = (#(A \ B) : ℝ) + (#(B \ A) : ℝ) := by exact_mod_cast hAB
  linarith

private theorem chernoff_lower_exponent {μ t : ℝ} (hμ : 0 < μ) :
    ((μ - t) / μ) ^ 2 * μ / 2 = (μ - t) ^ 2 / (2 * μ) := by
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  field_simp

private theorem chernoff_upper_exponent {μ t : ℝ} (hμ : 0 < μ) (htμ : 0 < t + μ) :
    ((t - μ) / μ) ^ 2 * μ / (2 + (t - μ) / μ) = (t - μ) ^ 2 / (t + μ) := by
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  have h2 : 2 + (t - μ) / μ = (t + μ) / μ := by field_simp; ring
  rw [h2]
  have htμ0 : t + μ ≠ 0 := ne_of_gt htμ
  field_simp

private theorem checkOneSamplePMF_true_toReal (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (α β γ : ℝ) {v : V} (hv : v ∈ S) :
    ((checkOneSamplePMF G S α β γ v hv) true).toReal =
      (#(closedNeighborOn G S v) : ℝ)⁻¹ *
        ∑ u ∈ closedNeighborOn G S v, ((checkInnerPMF G S α β γ v hv u) true).toReal := by
  unfold checkOneSamplePMF
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun u _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  rw [← Finset.sum_subset (Finset.subset_univ (closedNeighborOn G S v)) fun u _ hu ↦ by
    rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFinset_apply]; simp [hu]]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u hu ↦ by
    rw [ENNReal.toReal_mul, Cslib.Probability.PMF.uniformOfFinset_apply]; simp [hu]

private theorem uniform_sdiff_mean (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) (u : V) :
    ∑ w : V,
      ((Cslib.Probability.PMF.uniformOfFinset (closedNeighborOn G S v)
        (closedNeighborOn_nonempty hv)) w).toReal *
      (if w ∉ closedNeighborOn G S u then (1 : ℝ) else 0) =
    (#(closedNeighborOn G S v \ closedNeighborOn G S u) : ℝ) / (closedDegreeOn G S v : ℝ) := by
  have hsub : ∑ w : V,
      ((Cslib.Probability.PMF.uniformOfFinset (closedNeighborOn G S v)
        (closedNeighborOn_nonempty hv)) w).toReal *
      (if w ∉ closedNeighborOn G S u then (1 : ℝ) else 0) =
    ∑ w ∈ closedNeighborOn G S v,
      (#(closedNeighborOn G S v) : ℝ)⁻¹ *
      (if w ∉ closedNeighborOn G S u then (1 : ℝ) else 0) := by
    rw [← Finset.sum_subset (Finset.subset_univ (closedNeighborOn G S v)) fun w _ hw ↦ by
      rw [Cslib.Probability.PMF.uniformOfFinset_apply]; simp [hw]]
    exact Finset.sum_congr rfl fun w hw ↦ by
      rw [Cslib.Probability.PMF.uniformOfFinset_apply]; simp [hw]
  rw [hsub, ← Finset.mul_sum, closedDegreeOn_eq_card, div_eq_inv_mul]
  congr 1
  rw [Finset.sum_boole]
  congr 2; ext w; simp [Finset.mem_filter, Finset.mem_sdiff]

private lemma card_sub_le_card_symmDiff {α : Type*} [DecidableEq α] {A B : Finset α} :
    (#A : ℝ) - (#B : ℝ) ≤ (#(A ∆ B) : ℝ) := by
  have h1 : #A ≤ #(A \ B) + #B := by
    rw [← Finset.card_sdiff_add_card_inter A B]
    exact Nat.add_le_add_left (Finset.card_le_card Finset.inter_subset_right) _
  have h2 : #(A \ B) ≤ #(A ∆ B) :=
    Finset.card_le_card fun _ hx ↦ Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp hx))
  have h3 : (#A : ℝ) ≤ (#(A ∆ B) : ℝ) + (#B : ℝ) := by
    exact_mod_cast (h1.trans (Nat.add_le_add_right h2 _))
  linarith

private lemma exp_neg_ge_two_log {d_v : ℕ} (hd : 2 ≤ d_v) {x : ℝ}
    (hx : 2 * Real.log (d_v : ℝ) ≤ x) :
    Real.exp (-x) ≤ 1 / ((d_v : ℝ) ^ 2) := by
  have hdv_pos : (0 : ℝ) < (d_v : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    Real.exp (-x)
        ≤ Real.exp (-(2 * Real.log (d_v : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (Real.log (d_v : ℝ)) ^ 2)⁻¹ := by
          rw [Real.exp_neg,
            show 2 * Real.log (d_v : ℝ) = (2 : ℕ) * Real.log (d_v : ℝ) by norm_num,
            Real.exp_nat_mul]
    _ = 1 / ((d_v : ℝ) ^ 2) := by rw [Real.exp_log hdv_pos, one_div]

private lemma exp_neg_ge_log_two_div {β γ x : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hx : Real.log (2 / (β * γ)) ≤ x) :
    Real.exp (-x) ≤ β * γ / 2 := by
  calc
    Real.exp (-x)
        ≤ Real.exp (-Real.log (2 / (β * γ))) := Real.exp_le_exp.mpr (by linarith)
    _ = (2 / (β * γ))⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = β * γ / 2 := by field_simp

private lemma outer_lower_exp_ident {β γ η : ℝ} (hγ1 : γ < 1) :
    ((γ / 2) / (1 - γ / 2)) ^ 2 * (β * (1 - γ / 2) * η) / 2 =
      β * γ ^ 2 * η / (8 - 4 * γ) := by
  have h1 : 1 - γ / 2 ≠ 0 := by linarith
  have h8 : 8 - 4 * γ ≠ 0 := by linarith
  rw [div_pow, div_mul_eq_mul_div, div_div,
    div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 h1) (by norm_num)) h8]
  ring

private lemma outer_upper_thr_ident {β γ η : ℝ} (hγ2 : γ < 1 / 2) :
    (1 + (γ / 2) / (1 - 3 * γ / 2)) * (β * (1 - 3 * γ / 2) * η) =
      β * (1 - γ) * η := by
  have h1 : 1 - 3 * γ / 2 ≠ 0 := by linarith
  have h2 : (1 + (γ / 2) / (1 - 3 * γ / 2)) * (1 - 3 * γ / 2) = 1 - γ := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ h1]; ring
  calc
    (1 + (γ / 2) / (1 - 3 * γ / 2)) * (β * (1 - 3 * γ / 2) * η)
        = (1 + (γ / 2) / (1 - 3 * γ / 2)) * (1 - 3 * γ / 2) * (β * η) := by ring
    _ = β * (1 - γ) * η := by rw [h2]; ring

private lemma outer_upper_exp_ident {β γ η : ℝ} (hγ2 : γ < 1 / 2) :
    ((γ / 2) / (1 - 3 * γ / 2)) ^ 2 * (β * (1 - 3 * γ / 2) * η) /
        (2 + (γ / 2) / (1 - 3 * γ / 2)) =
      β * γ ^ 2 * η / (8 - 10 * γ) := by
  have h1 : 1 - 3 * γ / 2 ≠ 0 := by linarith
  have h25 : 2 - 5 * γ / 2 ≠ 0 := by linarith
  have h8 : 8 - 10 * γ ≠ 0 := by linarith
  have hden : 2 + (γ / 2) / (1 - 3 * γ / 2) = (2 - 5 * γ / 2) / (1 - 3 * γ / 2) := by
    rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]; ring
  rw [hden, div_pow, div_div_eq_mul_div]
  have hnum : (γ / 2) ^ 2 / (1 - 3 * γ / 2) ^ 2 * (β * (1 - 3 * γ / 2) * η) * (1 - 3 * γ / 2) =
      (γ / 2) ^ 2 * (β * η) := by
    have : (1 - 3 * γ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1
    rw [show (γ / 2) ^ 2 / (1 - 3 * γ / 2) ^ 2 * (β * (1 - 3 * γ / 2) * η) * (1 - 3 * γ / 2) =
        ((γ / 2) ^ 2 * (β * η)) * ((1 - 3 * γ / 2) ^ 2 / (1 - 3 * γ / 2) ^ 2) by ring,
      div_self this, mul_one]
  rw [hnum, div_eq_div_iff h25 h8]; ring

/-- **Equation `eqn:bad-ui` (L887)**: If `|N_S(v) ∆ N_S(u)| ≥ α d_S(v)`, then the inner test of
`Check[α, β, γ](v)` fails to flag `u` (`false`) with probability at most `β γ / 2`. -/
theorem checkInnerPMF_false_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ < 1) {v : V} (hv : v ∈ S) {u : V}
    (hbad : α * (closedDegreeOn G S v : ℝ) ≤
      (#(closedNeighborOn G S v ∆ closedNeighborOn G S u) : ℝ)) :
    ((checkInnerPMF G S α β γ v hv u) false).toReal ≤ β * γ / 2 := by
  set η' := checkInnerIters α β γ
  set d_v : ℝ := (closedDegreeOn G S v : ℝ)
  set d_u : ℝ := (closedDegreeOn G S u : ℝ)
  set t : ℝ := (1 / 2 : ℝ) * (1 + α * (1 - γ) - d_u / d_v) * (η' : ℝ)
  have hdv_pos : 0 < d_v := by
    rw [show d_v = (#(closedNeighborOn G S v) : ℝ) from
      congrArg Nat.cast (closedDegreeOn_eq_card G S v)]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr (closedNeighborOn_nonempty hv))
  set p_w := Cslib.Probability.PMF.uniformOfFinset (closedNeighborOn G S v)
    (closedNeighborOn_nonempty hv)
  let score : Fin η' → V → ℝ := fun _ w ↦ if w ∉ closedNeighborOn G S u then 1 else 0
  have hev : ((checkInnerPMF G S α β γ v hv u) false).toReal =
      ((Cslib.Probability.PMF.pi fun _ : Fin η' ↦ p_w).toOuterMeasure
        {ws | ∑ j : Fin η', score j (ws j) ≤ t}).toReal := by
    unfold checkInnerPMF
    rw [pmf_map_apply_toReal_eq_toOuterMeasure]
    congr 2; ext ws
    simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, not_lt, score, t, η', d_v, d_u]
  rw [hev]
  have hβγ_pos : 0 < β * γ / 2 := by positivity
  by_cases ht0 : t < 0
  · have hemp : ({ws : Fin η' → V | ∑ j : Fin η', score j (ws j) ≤ t} : Set (Fin η' → V)) = ∅ := by
      ext ws
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hnn : (0 : ℝ) ≤ ∑ j : Fin η', score j (ws j) :=
        Finset.sum_nonneg fun j _ ↦ by dsimp [score]; split_ifs <;> norm_num
      linarith
    rw [hemp]; simp [hβγ_pos.le]
  · push Not at ht0
    set α' : ℝ := (#(closedNeighborOn G S v ∆ closedNeighborOn G S u) : ℝ) / d_v
    have hα'_ge : α ≤ α' := by rw [le_div_iff₀ hdv_pos]; linarith
    have h2 := two_mul_card_sdiff_eq (closedNeighborOn G S v) (closedNeighborOn G S u)
    have hdv_eq : (#(closedNeighborOn G S v) : ℝ) = d_v :=
      congrArg Nat.cast (closedDegreeOn_eq_card G S v).symm
    have hdu_eq : (#(closedNeighborOn G S u) : ℝ) = d_u :=
      congrArg Nat.cast (closedDegreeOn_eq_card G S u).symm
    rw [hdv_eq, hdu_eq] at h2
    have hα'_lb : 1 - d_u / d_v ≤ α' := by
      have hle : d_v - d_u ≤ (#(closedNeighborOn G S v ∆ closedNeighborOn G S u) : ℝ) := by
        rw [← hdv_eq, ← hdu_eq]; exact card_sub_le_card_symmDiff
      have := div_le_div_of_nonneg_right hle hdv_pos.le
      have hdiv : (d_v - d_u) / d_v = 1 - d_u / d_v := by field_simp
      linarith
    set μ : ℝ := (1 / 2 : ℝ) * (1 - d_u / d_v + α') * (η' : ℝ)
    have hmean : ∑ j : Fin η', ∑ w : V, (p_w w).toReal * score j w = μ := by
      have hsingle : ∀ j : Fin η', ∑ w : V, (p_w w).toReal * score j w =
          (1 / 2 : ℝ) * (1 - d_u / d_v + α') := fun _ ↦ by
        rw [uniform_sdiff_mean G S hv u, show (closedDegreeOn G S v : ℝ) = d_v from rfl]
        dsimp [α']; field_simp; linarith
      simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
      ring
    have hη'_ge : (8 / (α * γ ^ 2)) * Real.log (2 / (β * γ)) ≤ (η' : ℝ) := Nat.le_ceil _
    have hlog_pos : 0 < Real.log (2 / (β * γ)) := by
      apply Real.log_pos; rw [one_lt_div (mul_pos hβ hγ)]; nlinarith
    have hη'_pos : 0 < (η' : ℝ) := lt_of_lt_of_le (by positivity) hη'_ge
    have hμ_gt_t : t < μ := by
      have hdiff : μ - t = (1 / 2 : ℝ) * (α' - α * (1 - γ)) * (η' : ℝ) := by dsimp [μ, t]; ring
      have hpos1 : 0 < α' - α * (1 - γ) := by nlinarith
      nlinarith
    have hμ_pos : 0 < μ := lt_of_le_of_lt ht0 hμ_gt_t
    set δc : ℝ := (μ - t) / μ
    have hδc_nn : 0 ≤ δc := div_nonneg (by linarith) hμ_pos.le
    have ht_eq : (1 - δc) * μ = t := by dsimp [δc]; field_simp; ring
    have hscore : ∀ j : Fin η', ∀ w : V, w ∈ p_w.support → score j w ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ w _; dsimp [score]; split_ifs <;> norm_num
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (p := fun _ : Fin η' ↦ p_w) score hscore (μ := μ) (δ := δc) hmean.ge hδc_nn
    rw [ht_eq] at hch
    refine hch.trans (exp_neg_ge_log_two_div hβ hγ ?_)
    rw [show δc ^ 2 * μ / 2 = (μ - t) ^ 2 / (2 * μ) from chernoff_lower_exponent hμ_pos]
    have hden_pos : 0 < 1 - d_u / d_v + α' := by
      have : 0 < (1 / 2 : ℝ) * (1 - d_u / d_v + α') * (η' : ℝ) := hμ_pos
      nlinarith
    have h1 : (μ - t) ^ 2 / (2 * μ) =
        (α' - α * (1 - γ)) ^ 2 * (η' : ℝ) / (4 * (1 - d_u / d_v + α')) := by
      have hdiff : μ - t = (1 / 2 : ℝ) * (α' - α * (1 - γ)) * (η' : ℝ) := by dsimp [μ, t]; ring
      rw [hdiff]; dsimp [μ]; field_simp; ring
    rw [h1]
    have hα'_pos : 0 < α' := lt_of_lt_of_le hα hα'_ge
    have h2 : (α' - α * (1 - γ)) ^ 2 * (η' : ℝ) / (8 * α') ≤
        (α' - α * (1 - γ)) ^ 2 * (η' : ℝ) / (4 * (1 - d_u / d_v + α')) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : α * γ ^ 2 * (η' : ℝ) / 8 ≤ (α' - α * (1 - γ)) ^ 2 * (η' : ℝ) / (8 * α') := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hsq1 : (1 - γ) ^ 2 ≤ 1 := by nlinarith
      have h2' : 0 ≤ α' - α * (1 - γ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq1 hα.le; linarith
      have hquad : α * γ ^ 2 * α' ≤ (α' - α * (1 - γ)) ^ 2 := by
        have hnn := mul_nonneg (show 0 ≤ α' - α by linarith) h2'
        have hfact : (α' - α * (1 - γ)) ^ 2 - α * γ ^ 2 * α' =
            (α' - α) * (α' - α * (1 - γ) ^ 2) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right hquad hη'_pos.le
      linarith
    have h4 : Real.log (2 / (β * γ)) ≤ α * γ ^ 2 * (η' : ℝ) / 8 := by
      have hmul := mul_le_mul_of_nonneg_left hη'_ge (show 0 ≤ α * γ ^ 2 / 8 by positivity)
      have hsimp : α * γ ^ 2 / 8 * ((8 / (α * γ ^ 2)) * Real.log (2 / (β * γ))) =
          Real.log (2 / (β * γ)) := by field_simp
      linarith
    linarith

/-- **Lemma `lem:check-false` (L601)**:
If `Clean[α, β](N_S(v)) = ∅` (with `0 < α`, `0 < β ≤ 1`, `0 < γ < 1`, `v ∈ S`), then
`Check[α, β, γ](v)` returns `False` with probability at least `1 - 1 / d_S(v)^2`. -/
theorem check_false_prob (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 < γ) (hγ1 : γ < 1) {v : V} (hv : v ∈ S)
    (hemp : cleanOn G S α β (closedNeighborOn G S v) = ∅) :
    1 - 1 / ((closedDegreeOn G S v : ℝ) ^ 2) ≤
      ((checkPMF G S α β γ v hv) false).toReal := by
  have hadd := pmf_bool_add (checkPMF G S α β γ v hv)
  suffices htrue : ((checkPMF G S α β γ v hv) true).toReal ≤
      1 / ((closedDegreeOn G S v : ℝ) ^ 2) by linarith
  set d_v : ℕ := closedDegreeOn G S v
  have hd_ge2 : 2 ≤ d_v := by
    by_contra hlt
    have hpos : 0 < d_v := by
      rw [show d_v = #(closedNeighborOn G S v) from closedDegreeOn_eq_card G S v]
      exact Finset.card_pos.mpr (closedNeighborOn_nonempty hv)
    have h1 : d_v = 1 := by omega
    have hne : (cleanOn G S α β (closedNeighborOn G S v)).Nonempty := by
      rw [cleanOn_nonempty_iff]
      refine ⟨{v}, Finset.singleton_subset_iff.mpr (mem_closedNeighborOn_self hv),
        Finset.singleton_nonempty v, fun u hu ↦ ?_, ?_⟩
      · rw [Finset.mem_singleton.mp hu, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
        simp only [Nat.cast_zero]; positivity
      · have hcard : #(closedNeighborOn G S v) = 1 := by rw [← closedDegreeOn_eq_card]; exact h1
        rw [hcard, Finset.card_singleton]; simp only [Nat.cast_one, mul_one]; linarith
    rw [hemp] at hne; exact Finset.not_nonempty_empty hne
  have hdv_pos : (0 : ℝ) < (d_v : ℝ) := Nat.cast_pos.mpr (by omega)
  set η := checkOuterIters d_v β γ
  set p_out := checkOneSamplePMF G S α β γ v hv
  let score : Fin η → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hev : ((checkPMF G S α β γ v hv) true).toReal =
      ((Cslib.Probability.PMF.pi fun _ : Fin η ↦ p_out).toOuterMeasure
        {bs | ∑ i : Fin η, score i (bs i) ≤ β * (1 - γ) * (η : ℝ)}).toReal := by
    unfold checkPMF
    rw [pmf_map_apply_toReal_eq_toOuterMeasure]
    congr 2; ext bs
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, score, η, d_v]
  rw [hev]
  have hq_lb : β * (1 - γ / 2) ≤ (p_out true).toReal := by
    set B := (closedNeighborOn G S v).filter fun u ↦
      α * (#(closedNeighborOn G S v) : ℝ) <
        (#(closedNeighborOn G S u ∆ closedNeighborOn G S v) : ℝ)
    have hB_gt : β * (#(closedNeighborOn G S v) : ℝ) < (#B : ℝ) := by
      by_cases hβlt : β < 1
      · exact card_bad_of_cleanOn_eq_empty hβlt (closedNeighborOn_nonempty hv) hemp
      · have hβeq : β = 1 := le_antisymm hβ1 (not_lt.mp hβlt)
        exfalso
        have hne : (cleanOn G S α β (closedNeighborOn G S v)).Nonempty := by
          rw [cleanOn_nonempty_iff]
          refine ⟨{v}, Finset.singleton_subset_iff.mpr (mem_closedNeighborOn_self hv),
            Finset.singleton_nonempty v, fun u hu ↦ ?_, by rw [hβeq]; simp⟩
          rw [Finset.mem_singleton.mp hu, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty]
          simp only [Nat.cast_zero]; positivity
        rw [hemp] at hne; exact Finset.not_nonempty_empty hne
    rw [checkOneSamplePMF_true_toReal]
    have hinner_ge : ∀ u ∈ B, 1 - β * γ / 2 ≤ ((checkInnerPMF G S α β γ v hv u) true).toReal := by
      intro u hu
      have hbad : α * (closedDegreeOn G S v : ℝ) ≤
          (#(closedNeighborOn G S v ∆ closedNeighborOn G S u) : ℝ) := by
        have hlt := (Finset.mem_filter.mp hu).2
        rw [symmDiff_comm, ← closedDegreeOn_eq_card] at hlt
        exact le_of_lt hlt
      linarith [checkInnerPMF_false_le G hα hβ hβ1 hγ hγ1 hv hbad,
        pmf_bool_add (checkInnerPMF G S α β γ v hv u)]
    have hsum_ge : (#B : ℝ) * (1 - β * γ / 2) ≤
        ∑ u ∈ closedNeighborOn G S v, ((checkInnerPMF G S α β γ v hv u) true).toReal := by
      calc
        (#B : ℝ) * (1 - β * γ / 2)
            = ∑ _u ∈ B, (1 - β * γ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ B, ((checkInnerPMF G S α β γ v hv u) true).toReal := Finset.sum_le_sum hinner_ge
        _ ≤ ∑ u ∈ closedNeighborOn G S v, ((checkInnerPMF G S α β γ v hv u) true).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ ENNReal.toReal_nonneg
    have h1m_nn : 0 ≤ 1 - β * γ / 2 := by nlinarith
    have hNpos : (0 : ℝ) < (#(closedNeighborOn G S v) : ℝ) := by
      rw [← closedDegreeOn_eq_card]; exact hdv_pos
    have hβγ_le : β * γ ≤ γ := by nlinarith
    calc
      β * (1 - γ / 2) ≤ β * (1 - β * γ / 2) := by nlinarith
      _ = (#(closedNeighborOn G S v) : ℝ)⁻¹ *
            (β * (#(closedNeighborOn G S v) : ℝ) * (1 - β * γ / 2)) := by field_simp
      _ ≤ (#(closedNeighborOn G S v) : ℝ)⁻¹ * ((#B : ℝ) * (1 - β * γ / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_gt.le h1m_nn)
              (inv_nonneg.mpr hNpos.le)
      _ ≤ (#(closedNeighborOn G S v) : ℝ)⁻¹ *
            ∑ u ∈ closedNeighborOn G S v, ((checkInnerPMF G S α β γ v hv u) true).toReal :=
            mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hNpos.le)
  set μ : ℝ := β * (1 - γ / 2) * (η : ℝ)
  have hmean : μ ≤ ∑ i : Fin η, ∑ b : Bool, (p_out b).toReal * score i b := by
    have hsingle : ∀ i : Fin η, ∑ b : Bool, (p_out b).toReal * score i b = (p_out true).toReal :=
      fun _ ↦ by rw [Fintype.sum_bool]; simp [score]
    simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
    rw [mul_comm (η : ℝ)]
    exact mul_le_mul_of_nonneg_right hq_lb (Nat.cast_nonneg _)
  set δc : ℝ := (γ / 2) / (1 - γ / 2)
  have h1mg2 : 0 < 1 - γ / 2 := by linarith
  have hδc_nn : 0 ≤ δc := div_nonneg (by linarith) h1mg2.le
  have hthr : (1 - δc) * μ = β * (1 - γ) * (η : ℝ) := by
    have hne : 1 - γ / 2 ≠ 0 := ne_of_gt h1mg2
    have hsub : (1 - δc) * (1 - γ / 2) = 1 - γ := by
      dsimp [δc]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hne]; ring
    calc
      (1 - δc) * μ = ((1 - δc) * (1 - γ / 2)) * (β * (η : ℝ)) := by dsimp [μ]; ring
      _ = (1 - γ) * (β * (η : ℝ)) := by rw [hsub]
      _ = β * (1 - γ) * (η : ℝ) := by ring
  have hscore : ∀ i : Fin η, ∀ b : Bool, b ∈ p_out.support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _; dsimp [score]; split_ifs <;> norm_num
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
    (p := fun _ : Fin η ↦ p_out) score hscore (μ := μ) (δ := δc) hmean hδc_nn
  rw [hthr] at hch
  refine hch.trans (exp_neg_ge_two_log hd_ge2 ?_)
  rw [show δc ^ 2 * μ / 2 = β * γ ^ 2 * (η : ℝ) / (8 - 4 * γ) from outer_lower_exp_ident hγ1]
  have hη_ge : (16 / (β * γ ^ 2)) * Real.log (d_v : ℝ) ≤ (η : ℝ) := Nat.le_ceil _
  have h1 : β * γ ^ 2 * (η : ℝ) / 8 ≤ β * γ ^ 2 * (η : ℝ) / (8 - 4 * γ) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have h2 : 2 * Real.log (d_v : ℝ) ≤ β * γ ^ 2 * (η : ℝ) / 8 := by
    have hmul := mul_le_mul_of_nonneg_left hη_ge (show 0 ≤ β * γ ^ 2 / 8 by positivity)
    have hsimp : β * γ ^ 2 / 8 * ((16 / (β * γ ^ 2)) * Real.log (d_v : ℝ)) =
        2 * Real.log (d_v : ℝ) := by field_simp; ring
    linarith
  linarith

/-- **Equation `eqn:good-ui` (L936)**: If `|N_S(v) ∆ N_S(u)| ≤ α (1 - 2 γ) d_S(v)`, then the
inner test of `Check[α, β, γ](v)` erroneously flags `u` (`true`) with probability at most
`β γ / 2`. -/
theorem checkInnerPMF_true_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 < γ) (hγ2 : γ < 1 / 2) {v : V} (hv : v ∈ S) {u : V}
    (hgood : (#(closedNeighborOn G S v ∆ closedNeighborOn G S u) : ℝ) ≤
      α * (1 - 2 * γ) * (closedDegreeOn G S v : ℝ)) :
    ((checkInnerPMF G S α β γ v hv u) true).toReal ≤ β * γ / 2 := by
  set η' := checkInnerIters α β γ
  set d_v : ℝ := (closedDegreeOn G S v : ℝ)
  set d_u : ℝ := (closedDegreeOn G S u : ℝ)
  set t : ℝ := (1 / 2 : ℝ) * (1 + α * (1 - γ) - d_u / d_v) * (η' : ℝ)
  have hdv_pos : 0 < d_v := by
    rw [show d_v = (#(closedNeighborOn G S v) : ℝ) from
      congrArg Nat.cast (closedDegreeOn_eq_card G S v)]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr (closedNeighborOn_nonempty hv))
  set p_w := Cslib.Probability.PMF.uniformOfFinset (closedNeighborOn G S v)
    (closedNeighborOn_nonempty hv)
  let score : Fin η' → V → ℝ := fun _ w ↦ if w ∉ closedNeighborOn G S u then 1 else 0
  have hev : ((checkInnerPMF G S α β γ v hv u) true).toReal =
      ((Cslib.Probability.PMF.pi fun _ : Fin η' ↦ p_w).toOuterMeasure
        {ws | t < ∑ j : Fin η', score j (ws j)}).toReal := by
    unfold checkInnerPMF
    rw [pmf_map_apply_toReal_eq_toOuterMeasure]
    congr 2; ext ws
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq, score, t, η', d_v, d_u]
  rw [hev]
  set α' : ℝ := (#(closedNeighborOn G S v ∆ closedNeighborOn G S u) : ℝ) / d_v
  have hα'_le : α' ≤ α * (1 - 2 * γ) := by rw [div_le_iff₀ hdv_pos]; linarith
  have hα'_nn : 0 ≤ α' := div_nonneg (Nat.cast_nonneg _) hdv_pos.le
  have h2 := two_mul_card_sdiff_eq (closedNeighborOn G S v) (closedNeighborOn G S u)
  have hdv_eq : (#(closedNeighborOn G S v) : ℝ) = d_v :=
    congrArg Nat.cast (closedDegreeOn_eq_card G S v).symm
  have hdu_eq : (#(closedNeighborOn G S u) : ℝ) = d_u :=
    congrArg Nat.cast (closedDegreeOn_eq_card G S u).symm
  rw [hdv_eq, hdu_eq] at h2
  have hα'_lb : 1 - d_u / d_v ≤ α' := by
    have hle : d_v - d_u ≤ (#(closedNeighborOn G S v ∆ closedNeighborOn G S u) : ℝ) := by
      rw [← hdv_eq, ← hdu_eq]; exact card_sub_le_card_symmDiff
    have := div_le_div_of_nonneg_right hle hdv_pos.le
    have hdiv : (d_v - d_u) / d_v = 1 - d_u / d_v := by field_simp
    linarith
  have hη'_ge : (8 / (α * γ ^ 2)) * Real.log (2 / (β * γ)) ≤ (η' : ℝ) := Nat.le_ceil _
  have hlog_pos : 0 < Real.log (2 / (β * γ)) := by
    apply Real.log_pos; rw [one_lt_div (mul_pos hβ hγ)]; nlinarith
  have hη'_pos : 0 < (η' : ℝ) := lt_of_lt_of_le (by positivity) hη'_ge
  set μ : ℝ := (1 / 2 : ℝ) * (1 - d_u / d_v + α') * (η' : ℝ)
  have hmean : ∑ j : Fin η', ∑ w : V, (p_w w).toReal * score j w = μ := by
    have hsingle : ∀ j : Fin η', ∑ w : V, (p_w w).toReal * score j w =
        (1 / 2 : ℝ) * (1 - d_u / d_v + α') := fun _ ↦ by
      rw [uniform_sdiff_mean G S hv u, show (closedDegreeOn G S v : ℝ) = d_v from rfl]
      dsimp [α']; field_simp; linarith
    simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
    ring
  have hμ_nn : 0 ≤ μ := by
    rw [← hmean]
    refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun w _ ↦
      mul_nonneg ENNReal.toReal_nonneg (by dsimp [score]; split_ifs <;> norm_num)
  have hgap : α * γ ≤ α * (1 - γ) - α' := by linarith
  have ht_gt_μ : μ < t := by
    have hdiff : t - μ = (1 / 2 : ℝ) * (α * (1 - γ) - α') * (η' : ℝ) := by dsimp [μ, t]; ring
    have hpos1 : 0 < α * γ := mul_pos hα hγ
    have hpos2 : 0 < α * (1 - γ) - α' := lt_of_lt_of_le hpos1 hgap
    have hpos3 : 0 < (1 / 2 : ℝ) * (α * (1 - γ) - α') * (η' : ℝ) := by positivity
    linarith
  by_cases hμ0 : μ = 0
  · have ht_pos : 0 < t := by linarith
    have hsdiff0 : #(closedNeighborOn G S v \ closedNeighborOn G S u) = 0 := by
      have h1 : (#(closedNeighborOn G S v \ closedNeighborOn G S u) : ℝ) / d_v * (η' : ℝ) = 0 := by
        have hm := hmean
        have hsingle : ∀ j : Fin η', ∑ w : V, (p_w w).toReal * score j w =
            (#(closedNeighborOn G S v \ closedNeighborOn G S u) : ℝ) / d_v :=
          fun _ ↦ uniform_sdiff_mean G S hv u
        simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hm
        linarith
      have hdiv0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hη'_pos)
      exact_mod_cast (div_eq_zero_iff.mp hdiv0).resolve_right (ne_of_gt hdv_pos)
    have hsubN : closedNeighborOn G S v ⊆ closedNeighborOn G S u :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hsdiff0)
    have hzero : ((Cslib.Probability.PMF.pi fun _ : Fin η' ↦ p_w).toOuterMeasure
        {ws | t < ∑ j : Fin η', score j (ws j)}).toReal = 0 := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_eq_zero fun ws _ ↦ ?_
      split_ifs with hlt
      · by_cases hsupp : ws ∈ (Cslib.Probability.PMF.pi fun _ : Fin η' ↦ p_w).support
        · exfalso
          rw [Cslib.Probability.PMF.mem_support_pi_iff] at hsupp
          have hsum0 : ∑ j : Fin η', score j (ws j) = 0 := Finset.sum_eq_zero fun j _ ↦ by
            have hmem : ws j ∈ closedNeighborOn G S v :=
              (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ _).mp (hsupp j)
            simp [score, hsubN hmem]
          linarith [Set.mem_ofPred_eq.mp hlt]
        · rw [PMF.mem_support_iff, not_not] at hsupp; simp [hsupp]
      · rfl
    rw [hzero]; positivity
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
    set δc : ℝ := (t - μ) / μ
    have hδc_nn : 0 ≤ δc := div_nonneg (by linarith) hμ_pos.le
    have ht_eq : (1 + δc) * μ = t := by dsimp [δc]; field_simp; ring
    have hscore : ∀ j : Fin η', ∀ w : V, w ∈ p_w.support → score j w ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ w _; dsimp [score]; split_ifs <;> norm_num
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
      (Cslib.Probability.PMF.pi fun _ : Fin η' ↦ p_w)
      (show {ws : Fin η' → V | t < ∑ j : Fin η', score j (ws j)} ⊆
            {ws : Fin η' → V | (1 + δc) * μ ≤ ∑ j : Fin η', score j (ws j)} from
        fun ws h ↦ by rw [Set.mem_ofPred_eq, ht_eq]; exact le_of_lt (Set.mem_ofPred_eq.mp h))
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
      (p := fun _ : Fin η' ↦ p_w) score hscore (μ := μ) (δ := δc) hmean.le hδc_nn
    refine (hmono.trans hch).trans (exp_neg_ge_log_two_div hβ hγ ?_)
    have htμ_pos : 0 < t + μ := by linarith
    rw [show δc ^ 2 * μ / (2 + δc) = (t - μ) ^ 2 / (t + μ) from
      chernoff_upper_exponent hμ_pos htμ_pos]
    have hsum : t + μ = (1 / 2 : ℝ) * (2 * (1 - d_u / d_v) + α * (1 - γ) + α') * (η' : ℝ) := by
      dsimp [t, μ]; ring
    have hden_pos : 0 < 2 * (1 - d_u / d_v) + α * (1 - γ) + α' := by
      by_contra hle; push Not at hle
      have : t + μ ≤ 0 := by
        rw [hsum]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hle)
          hη'_pos.le
      linarith
    have hident : (t - μ) ^ 2 / (t + μ) =
        (α * (1 - γ) - α') ^ 2 * (η' : ℝ) /
          (2 * (2 * (1 - d_u / d_v) + α * (1 - γ) + α')) := by
      have hdiff : t - μ = (1 / 2 : ℝ) * (α * (1 - γ) - α') * (η' : ℝ) := by dsimp [t, μ]; ring
      rw [hdiff, hsum]
      have hden0 : 2 * (1 - d_u / d_v) + α * (1 - γ) + α' ≠ 0 := ne_of_gt hden_pos
      field_simp [hden0]
    rw [hident]
    have hden_le : 2 * (2 * (1 - d_u / d_v) + α * (1 - γ) + α') ≤ 8 * α := by
      have h1 : 2 * (1 - d_u / d_v) + α * (1 - γ) + α' ≤ α * (1 - γ) + 3 * α' := by linarith
      have h2 : α * (1 - γ) + 3 * α' ≤ α * (1 - γ) + 3 * (α * (1 - 2 * γ)) := by linarith
      have h3 : 2 * (α * (1 - γ) + 3 * (α * (1 - 2 * γ))) = 8 * α - 14 * α * γ := by ring
      have h4 : 0 ≤ 14 * α * γ := by positivity
      linarith
    have hnum_ge : (α * γ) ^ 2 * (η' : ℝ) ≤ (α * (1 - γ) - α') ^ 2 * (η' : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hα.le hγ.le) hgap 2) hη'_pos.le
    have hstep1 : (α * γ) ^ 2 * (η' : ℝ) / (8 * α) ≤
        (α * (1 - γ) - α') ^ 2 * (η' : ℝ) /
          (2 * (2 * (1 - d_u / d_v) + α * (1 - γ) + α')) := by
      have hnum_nn : 0 ≤ (α * (1 - γ) - α') ^ 2 * (η' : ℝ) :=
        mul_nonneg (sq_nonneg _) hη'_pos.le
      calc
        (α * γ) ^ 2 * (η' : ℝ) / (8 * α)
            ≤ (α * (1 - γ) - α') ^ 2 * (η' : ℝ) / (8 * α) :=
              div_le_div_of_nonneg_right hnum_ge (by linarith)
        _ ≤ (α * (1 - γ) - α') ^ 2 * (η' : ℝ) /
              (2 * (2 * (1 - d_u / d_v) + α * (1 - γ) + α')) :=
              div_le_div_of_nonneg_left hnum_nn (by linarith) hden_le
    have hstep2 : Real.log (2 / (β * γ)) ≤ (α * γ) ^ 2 * (η' : ℝ) / (8 * α) := by
      have hmul := mul_le_mul_of_nonneg_left hη'_ge (show 0 ≤ α * γ ^ 2 / 8 by positivity)
      have hsimp : α * γ ^ 2 / 8 * ((8 / (α * γ ^ 2)) * Real.log (2 / (β * γ))) =
          Real.log (2 / (β * γ)) := by field_simp
      have heq : (α * γ) ^ 2 * (η' : ℝ) / (8 * α) = α * γ ^ 2 / 8 * (η' : ℝ) := by field_simp
      linarith
    linarith

/-- **Lemma `lem:check-true` (L606)**:
If `Clean[α(1 - 2γ), β(1 - 2γ)](N_S(v)) ≠ ∅` (with `0 < α`, `0 < β ≤ 1`, `0 < γ < 1/2`, `v ∈ S`),
then `Check[α, β, γ](v)` returns `True` with probability at least `1 - 1 / d_S(v)^2`. -/
theorem check_true_prob (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hγ : 0 < γ) (hγ2 : γ < 1 / 2) {v : V} (hv : v ∈ S)
    (hne : (cleanOn G S (α * (1 - 2 * γ)) (β * (1 - 2 * γ)) (closedNeighborOn G S v)).Nonempty) :
    1 - 1 / ((closedDegreeOn G S v : ℝ) ^ 2) ≤
      ((checkPMF G S α β γ v hv) true).toReal := by
  have hadd := pmf_bool_add (checkPMF G S α β γ v hv)
  suffices hfalse : ((checkPMF G S α β γ v hv) false).toReal ≤
      1 / ((closedDegreeOn G S v : ℝ) ^ 2) by linarith
  set d_v : ℕ := closedDegreeOn G S v
  have hd_pos : 0 < d_v := by
    rw [show d_v = #(closedNeighborOn G S v) from closedDegreeOn_eq_card G S v]
    exact Finset.card_pos.mpr (closedNeighborOn_nonempty hv)
  have hdv_pos : (0 : ℝ) < (d_v : ℝ) := Nat.cast_pos.mpr hd_pos
  by_cases hd1 : d_v = 1
  · rw [hd1]; norm_num; exact Cslib.Probability.PMF.toReal_apply_le_one _ _
  · have hd_ge2 : 2 ≤ d_v := by omega
    set η := checkOuterIters d_v β γ
    set p_out := checkOneSamplePMF G S α β γ v hv
    let score : Fin η → Bool → ℝ := fun _ b ↦ if b then 1 else 0
    have hev : ((checkPMF G S α β γ v hv) false).toReal =
        ((Cslib.Probability.PMF.pi fun _ : Fin η ↦ p_out).toOuterMeasure
          {bs | β * (1 - γ) * (η : ℝ) < ∑ i : Fin η, score i (bs i)}).toReal := by
      unfold checkPMF
      rw [pmf_map_apply_toReal_eq_toOuterMeasure]
      congr 2; ext bs
      simp only [Set.mem_ofPred_eq, decide_eq_false_iff_not, not_le, score, η, d_v]
    rw [hev]
    have hq_ub : (p_out true).toReal ≤ β * (1 - 3 * γ / 2) := by
      obtain ⟨inst, hK_eq, hK_card⟩ := cleanOn_eq_filter_of_nonempty hne
      set K := cleanOn G S (α * (1 - 2 * γ)) (β * (1 - 2 * γ)) (closedNeighborOn G S v)
      have hKsub : K ⊆ closedNeighborOn G S v := cleanOn_subset G S _ _ _
      rw [checkOneSamplePMF_true_toReal]
      have hinner_le : ∀ u ∈ K, ((checkInnerPMF G S α β γ v hv u) true).toReal ≤ β * γ / 2 := by
        intro u hu
        have hu' : u ∈ @Finset.filter V _ inst (closedNeighborOn G S v) := hK_eq ▸ hu
        have hgood := (@Finset.mem_filter V _ inst (closedNeighborOn G S v) u).mp hu' |>.2
        rw [symmDiff_comm, ← closedDegreeOn_eq_card] at hgood
        exact checkInnerPMF_true_le G hα hβ hβ1 hγ hγ2 hv hgood
      have hsum_le : ∑ u ∈ closedNeighborOn G S v, ((checkInnerPMF G S α β γ v hv u) true).toReal ≤
          (#K : ℝ) * (β * γ / 2) + (#(closedNeighborOn G S v \ K) : ℝ) := by
        rw [← Finset.sum_sdiff hKsub, add_comm]
        refine add_le_add ?_ ?_
        · calc
            ∑ u ∈ K, ((checkInnerPMF G S α β γ v hv u) true).toReal
                ≤ ∑ _u ∈ K, (β * γ / 2) := Finset.sum_le_sum hinner_le
            _ = (#K : ℝ) * (β * γ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        · calc
            ∑ u ∈ closedNeighborOn G S v \ K, ((checkInnerPMF G S α β γ v hv u) true).toReal
                ≤ ∑ _u ∈ closedNeighborOn G S v \ K, (1 : ℝ) :=
                  Finset.sum_le_sum fun _ _ ↦ Cslib.Probability.PMF.toReal_apply_le_one _ _
            _ = (#(closedNeighborOn G S v \ K) : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsdiff_eq : (#(closedNeighborOn G S v \ K) : ℝ) =
          (#(closedNeighborOn G S v) : ℝ) - (#K : ℝ) := by
        rw [Finset.card_sdiff_of_subset hKsub, Nat.cast_sub (Finset.card_le_card hKsub)]
      have hNpos : (0 : ℝ) < (#(closedNeighborOn G S v) : ℝ) := by
        rw [← closedDegreeOn_eq_card]; exact hdv_pos
      have hnum_le : ∑ u ∈ closedNeighborOn G S v, ((checkInnerPMF G S α β γ v hv u) true).toReal ≤
          (#(closedNeighborOn G S v) : ℝ) * (β * (1 - 3 * γ / 2)) := by
        have hstep : (1 - β * (1 - 2 * γ)) * (β * γ / 2) + β * (1 - 2 * γ) ≤
            β * (1 - 3 * γ / 2) := by
          have : 0 ≤ β ^ 2 * γ * (1 - 2 * γ) / 2 :=
            div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hγ.le) (by linarith)) (by norm_num)
          linarith
        have hlin : (#K : ℝ) * (β * γ / 2) + (#(closedNeighborOn G S v) : ℝ) - (#K : ℝ) ≤
            (#(closedNeighborOn G S v) : ℝ) * (β * (1 - 3 * γ / 2)) := by
          have h1 := mul_le_mul_of_nonneg_left hK_card (show 0 ≤ 1 - β * γ / 2 by nlinarith)
          have h2 := mul_le_mul_of_nonneg_left hstep hNpos.le
          nlinarith
        linarith
      calc
        (#(closedNeighborOn G S v) : ℝ)⁻¹ *
            ∑ u ∈ closedNeighborOn G S v, ((checkInnerPMF G S α β γ v hv u) true).toReal
            ≤ (#(closedNeighborOn G S v) : ℝ)⁻¹ *
                ((#(closedNeighborOn G S v) : ℝ) * (β * (1 - 3 * γ / 2))) :=
              mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hNpos.le)
        _ = β * (1 - 3 * γ / 2) := by field_simp
    set μ : ℝ := β * (1 - 3 * γ / 2) * (η : ℝ)
    have hmean : ∑ i : Fin η, ∑ b : Bool, (p_out b).toReal * score i b ≤ μ := by
      have hsingle : ∀ i : Fin η, ∑ b : Bool, (p_out b).toReal * score i b = (p_out true).toReal :=
        fun _ ↦ by rw [Fintype.sum_bool]; simp [score]
      simp only [hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
      rw [mul_comm (η : ℝ)]
      exact mul_le_mul_of_nonneg_right hq_ub (Nat.cast_nonneg _)
    set δc : ℝ := (γ / 2) / (1 - 3 * γ / 2)
    have hδc_nn : 0 ≤ δc := div_nonneg (by linarith) (by linarith)
    have hthr : (1 + δc) * μ = β * (1 - γ) * (η : ℝ) := outer_upper_thr_ident hγ2
    have hscore : ∀ i : Fin η, ∀ b : Bool, b ∈ p_out.support → score i b ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ b _; dsimp [score]; split_ifs <;> norm_num
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
      (Cslib.Probability.PMF.pi fun _ : Fin η ↦ p_out)
      (show {bs : Fin η → Bool | β * (1 - γ) * (η : ℝ) < ∑ i : Fin η, score i (bs i)} ⊆
            {bs : Fin η → Bool | (1 + δc) * μ ≤ ∑ i : Fin η, score i (bs i)} from
        fun bs h ↦ by rw [Set.mem_ofPred_eq, hthr]; exact le_of_lt (Set.mem_ofPred_eq.mp h))
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
      (p := fun _ : Fin η ↦ p_out) score hscore (μ := μ) (δ := δc) hmean hδc_nn
    refine (hmono.trans hch).trans (exp_neg_ge_two_log hd_ge2 ?_)
    rw [show δc ^ 2 * μ / (2 + δc) = β * γ ^ 2 * (η : ℝ) / (8 - 10 * γ) from
      outer_upper_exp_ident hγ2]
    have hη_ge : (16 / (β * γ ^ 2)) * Real.log (d_v : ℝ) ≤ (η : ℝ) := Nat.le_ceil _
    have h1 : β * γ ^ 2 * (η : ℝ) / 8 ≤ β * γ ^ 2 * (η : ℝ) / (8 - 10 * γ) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have h2 : 2 * Real.log (d_v : ℝ) ≤ β * γ ^ 2 * (η : ℝ) / 8 := by
      have hmul := mul_le_mul_of_nonneg_left hη_ge (show 0 ≤ β * γ ^ 2 / 8 by positivity)
      have hsimp : β * γ ^ 2 / 8 * ((16 / (β * γ ^ 2)) * Real.log (d_v : ℝ)) =
          2 * Real.log (d_v : ℝ) := by field_simp; ring
      linarith
    linarith

/-- When `d_S(v) = 1`, `Check[α, β, γ](v)` performs `0` outer iterations and therefore returns
`False` with probability `0` (`True` with probability `1`). -/
theorem checkPMF_false_eq_zero_of_deg_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {α β γ : ℝ} {v : V} (hv : v ∈ S) (hd : closedDegreeOn G S v = 1) :
    ((checkPMF G S α β γ v hv) false).toReal = 0 := by
  have hη : checkOuterIters (closedDegreeOn G S v) β γ = 0 := by
    rw [hd]; unfold checkOuterIters; simp
  unfold checkPMF
  rw [pmf_map_apply_toReal_eq_toOuterMeasure]
  have hemp : {bs : Fin (checkOuterIters (closedDegreeOn G S v) β γ) → Bool |
      decide ((∑ i, if bs i then (1 : ℝ) else 0) ≤
        β * (1 - γ) * (checkOuterIters (closedDegreeOn G S v) β γ : ℝ)) = false} = ∅ := by
    ext bs; simp [hη]
  rw [hemp]; simp

omit [Fintype V] in
/-- When `d_S(v) = 1`, `checkWork` is `0`. -/
theorem checkWork_eq_zero_of_deg_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (α β γ : ℝ) {v : V} (hd : closedDegreeOn G S v = 1) :
    checkWork G S α β γ v = 0 := by
  unfold checkWork checkOuterIters; rw [hd]; simp

omit [Fintype V] in
/-- Work upper bound for `Check[α, β, γ](v)` whenever `d_S(v) ≤ d` (`1 ≤ d`). -/
theorem checkWork_le_of_deg_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {α β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (v : V) {d : ℕ}
    (hd1 : 1 ≤ d) (hdeg : closedDegreeOn G S v ≤ d) :
    (checkWork G S α β γ v : ℝ) ≤
      ((16 / (β * γ ^ 2)) * Real.log (d : ℝ) + 1) * (checkInnerIters α β γ : ℝ) := by
  unfold checkWork checkOuterIters
  rw [Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  by_cases h0 : closedDegreeOn G S v = 0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, mul_zero, Nat.ceil_zero]
    have := Real.log_nonneg hd_ge1; positivity
  · have hpos : (0 : ℝ) < (closedDegreeOn G S v : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hlog_nn := Real.log_nonneg (show (1 : ℝ) ≤ (closedDegreeOn G S v : ℝ) by
      exact_mod_cast Nat.pos_of_ne_zero h0)
    have hlog_le := Real.log_le_log hpos (show (closedDegreeOn G S v : ℝ) ≤ d by
      exact_mod_cast hdeg)
    have hceil := (Nat.ceil_lt_add_one (mul_nonneg (show (0 : ℝ) ≤ 16 / (β * γ ^ 2) by positivity)
      hlog_nn)).le
    have hmul := mul_le_mul_of_nonneg_left hlog_le (show (0 : ℝ) ≤ 16 / (β * γ ^ 2) by positivity)
    linarith

end CheckProcedure

end Papers.arxiv_2603_12052

end
