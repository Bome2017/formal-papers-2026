module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Lev-Ran, Pavel Arkhipov, Vladimir
   Kolmogorov, "Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency",
   arXiv:2605.13392, https://arxiv.org/abs/2605.13392. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13392.BranchingGraph

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branching-Factor Tightening Bound (Theorem 4) and Cycle Corollary (Corollary 5)

This module formalizes the competitive branching-factor bound (Theorem 4) and cycle tightening
corollary (Corollary 5) from Section 3 and Appendix A of Asaf Lev-Ran, Pavel Arkhipov, and
Vladimir Kolmogorov, *Tighter relaxations for MAP-MRF optimization via Singleton Arc Consistency*
(`arXiv:2605.13392`):

- Theorem 4 (`th_tightening_group_branching` under initial arc consistency of `CSP_ε^{≤ 2}(θ)`,
  and `th_tightening_group_branching_of_unary_active` under unary activity, `main.tex:413-416`):
  there exists a reparameterization `θ̄` on `ℱ'` preserving all factor minima with
  `θ̄_r(s) ≥ θ_r(s) + ε / max_{A ∈ 𝒱'} B(A)`. (See `Witnesses.lean` for the 5-vertex
  counterexample when neither condition holds.)
- Corollary 5 (`cor_cycle`, `main.tex:419-422`): unconditionally (even without initial arc
  consistency or unary activity), if AC deletes labels along a cycle `w_0, ..., w_{d-1}` with
  `w_0 = r`, then there exists a reparameterization `θ̄` on `ℱ'` preserving all factor minima
  with `θ̄_r(s) ≥ θ_r(s) + ε`.
-/

public section

namespace Papers.arxiv_2605_13392

open scoped BigOperators

section BranchingFactorAndTheorem4

variable {V : Type*} {X : V → Type*} [Fintype V] [DecidableEq V]
variable [∀ v, Fintype (X v)] [∀ v, Nonempty (X v)]

/-- Unified core engine proving the competitive bound `θ̄_r(s) ≥ θ_r(s) + ε / max_A B(A)` for any
contracted DAG `𝒢'` satisfying the unary-inactive budget condition. -/
private theorem tightening_group_branching_core {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Finset V)} (hF : ∀ α ∈ F, α.Nonempty) (hFG : graphFactors G ⊆ F)
    {θ : CostVec X} {ε : ℝ} (hε : 0 ≤ ε) {r : V} {s : X r}
    (seq : ACDeletionSeq G θ ε r s)
    {nodes : Finset (Finset (Fin seq.len))} (hcg : ContractionGraph seq nodes)
    (hbudget : ∀ w : V, w ≠ r →
      (∃ a : X w, a ∉ unaryDomain (cspEps (graphFactors G) θ ε) w) →
      (∑ C ∈ nodes.attach.filter (fun C ↦
        (C.1 ≠ {seq.lastIdx} ∧ ∃ j ∈ C.1, seq.cause j = w) ∨
        (C.1 = {seq.lastIdx} ∧ seq.cause seq.lastIdx = w)),
        branchingFactor seq nodes hcg.acyclic C) ≤ maxBranchingFactor seq hcg) :
    ∃ lam : MessageVec X,
      let θ₀ := extendCost F θ
      let D' := extendedDAG F hF seq
      let θbar := reparam D' θ₀ lam
      (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θbar α) ∧
      (∀ x : X r, x ≠ s → unaryCost θbar r x = unaryCost θ r x) ∧
      unaryCost θ r s + ε / (maxBranchingFactor seq hcg : ℝ) ≤ unaryCost θbar r s := by
  classical
  let θ₀ := extendCost F θ
  let D' := extendedDAG F hF seq
  have hHasse : D'.edges = hasseEdges D'.factors := rfl
  have hF' : ∀ α ∈ D'.factors, α.Nonempty := D'.nonempty_factors
  have hSing : ∀ v : V, {v} ∈ D'.factors := fun v ↦
    subset_tripletClosure _ _ (hFG (singleton_mem_graphFactors G v))
  have hθ₀_sing : ∀ v : V, θ₀ {v} = θ {v} := fun v ↦
    extendCost_of_mem θ (hFG (singleton_mem_graphFactors G v))
  have hmin_sing : ∀ v : V, factorMin θ₀ {v} = factorMin θ {v} := fun v ↦
    factorMin_extendCost_of_mem θ (hFG (singleton_mem_graphFactors G v))
  have hθ₀_edge : ∀ {u v : V} (hadj : G.Adj u v), θ₀ {u, v} = θ {u, v} := fun hadj ↦
    extendCost_of_mem θ (hFG (pair_mem_graphFactors G hadj))
  have hmin_edge : ∀ {u v : V} (hadj : G.Adj u v), factorMin θ₀ {u, v} = factorMin θ {u, v} :=
    fun hadj ↦ factorMin_extendCost_of_mem θ (hFG (pair_mem_graphFactors G hadj))
  let M : ℕ := maxBranchingFactor seq hcg
  have hM_pos_nat : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_maxBranchingFactor seq hcg)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  let f : nodes → ℝ := fun C ↦ (branchingFactor seq nodes hcg.acyclic C : ℝ) / (M : ℝ) * ε
  have hf_nonneg : ∀ C : nodes, 0 ≤ f C := fun C ↦ by
    dsimp [f]
    positivity
  have hf_le_eps : ∀ C : nodes, f C ≤ ε := by
    intro C
    dsimp [f]
    have hle : (branchingFactor seq nodes hcg.acyclic C : ℝ) ≤ (M : ℝ) :=
      Nat.cast_le.mpr (le_maxBranchingFactor seq hcg C)
    have hdiv : (branchingFactor seq nodes hcg.acyclic C : ℝ) / (M : ℝ) ≤ 1 :=
      (div_le_one hM_pos).mpr hle
    nlinarith
  have hf_sink : f ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩ = ε / (M : ℝ) := by
    dsimp [f]
    rw [branchingFactor_sink seq hcg.acyclic (sink_mem_of_contractionGraph hcg)]
    simp [div_eq_mul_inv, mul_comm]
  have hf_eq_sum : ∀ A : nodes, A.1 ≠ {seq.lastIdx} →
      f A = ∑ C ∈ nodes.attach, if quotAdj seq A.1 C.1 then f C else 0 := by
    intro A hA
    dsimp [f]
    rw [branchingFactor_ne_sink seq hcg.acyclic A hA, Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    split_ifs <;> simp
  let nodeVert (C : nodes) : V := seq.vert (hcg.nonempty C.1 C.2).choose
  have hnodeVert : ∀ (C : nodes) (j : Fin seq.len), j ∈ C.1 → seq.vert j = nodeVert C := by
    intro C j hj
    exact hcg.mono C.1 C.2 j hj _ (hcg.nonempty C.1 C.2).choose_spec
  have hnodeVert_ne_root : ∀ (C : nodes), C.1 ≠ {seq.lastIdx} → nodeVert C ≠ r := by
    intro C hC
    let j := (hcg.nonempty C.1 C.2).choose
    have hj : j ∈ C.1 := (hcg.nonempty C.1 C.2).choose_spec
    have hj_ne : j ≠ seq.lastIdx := by
      intro h
      have hsub := hcg.disjoint C.1 C.2 {seq.lastIdx} (sink_mem_of_contractionGraph hcg) hC
      exact Finset.disjoint_left.mp hsub hj (by simp [h])
    have hj_lt : j.1 + 1 < seq.len := by
      have := j.2
      have : j.1 ≠ seq.len - 1 := fun h ↦ hj_ne (Fin.ext h)
      omega
    exact seq.vert_ne_root j hj_lt
  have hidx_lt_of_ne_sink : ∀ {C : nodes}, C.1 ≠ {seq.lastIdx} → ∀ j ∈ C.1, j.1 + 1 < seq.len := by
    intro C hC j hj
    have hj_ne : j ≠ seq.lastIdx := by
      intro h
      have hsub := hcg.disjoint C.1 C.2 {seq.lastIdx} (sink_mem_of_contractionGraph hcg) hC
      exact Finset.disjoint_left.mp hsub hj (by simp [h])
    have := j.2
    have : j.1 ≠ seq.len - 1 := fun h ↦ hj_ne (Fin.ext h)
    omega
  let causesOf (C : nodes) : Finset V := (C.1.image seq.cause).erase r
  let Lset (C : nodes) (u : V) : Set (X (nodeVert C)) :=
    {c | ∃ j ∈ C.1, seq.cause j = u ∧ (⟨seq.vert j, seq.label j⟩ : Sigma X) = ⟨nodeVert C, c⟩}
  let Ain (C : nodes) (u : V) : Set (X u) :=
    {a | ∃ A ∈ nodes, quotAdj seq A C.1 ∧
      ∃ i ∈ A, (⟨seq.vert i, seq.label i⟩ : Sigma X) = ⟨u, a⟩}
  let Mset (C : nodes) (u : V) : Set (X u) :=
    Ain C u ∪ (unaryDomain (cspEps (graphFactors G) θ ε) u)ᶜ
  let msgCU (C : nodes) (u : V) : MessageVec X :=
    tripletMove (r := r) (u := u) (v := nodeVert C) s (Mset C u) (Lset C u) (f C)
  let nonSinkNodes : Finset nodes := nodes.attach.filter (fun C ↦ C.1 ≠ {seq.lastIdx})
  let lamMid : MessageVec X := ∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, msgCU C u
  let lam₀ : MessageVec X := unaryPushMessage G D'.factors θ ε r
  let uK : V := seq.cause seq.lastIdx
  have huK_ne : uK ≠ r := seq.last_cause_ne
  have hruK_mem : {r, uK} ∈ D'.factors := last_pair_mem_extendedFactors hFG seq
  have hedge_last : ({r, uK}, {r}) ∈ D'.edges :=
    hasse_pair_singleton huK_ne.symm hruK_mem (hSing r)
  let fLast : LocalLabeling X {r} → ℝ :=
    fun x ↦ if evalSingleton x = s then f ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩ else 0
  let lamS : MessageVec X := elemMessage {r, uK} {r} fLast
  let lam : MessageVec X := lam₀ + lamMid + lamS
  have hCU_facts : ∀ C ∈ nonSinkNodes, ∀ u ∈ causesOf C,
      u ≠ r ∧ nodeVert C ≠ r ∧ G.Adj u (nodeVert C) ∧
      ({r, u, nodeVert C}, {u, nodeVert C}) ∈ D'.edges ∧
      ({r, u, nodeVert C}, {r, u}) ∈ D'.edges ∧
      ({r, u, nodeVert C}, {r, nodeVert C}) ∈ D'.edges := by
    intro C hC u hu
    have hCne : C.1 ≠ {seq.lastIdx} := (Finset.mem_filter.mp hC).2
    have hur : u ≠ r := (Finset.mem_erase.mp hu).1
    obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hu).2
    have hj_lt := hidx_lt_of_ne_sink hCne j hj
    have hvj : seq.vert j = nodeVert C := hnodeVert C j hj
    have hadj : G.Adj u (nodeVert C) := hju ▸ hvj ▸ seq.adj_step j hj_lt
    obtain ⟨hT, huvF, hruF, hrvF⟩ := step_triplet_and_pairs_mem F seq hj_lt (hju.symm ▸ hur)
    simp only [hju, hvj] at hT huvF hruF hrvF
    obtain ⟨he1, he2, he3⟩ := tripletMove_edges hHasse hur.symm (hnodeVert_ne_root C hCne).symm
      hadj.ne hT huvF hruF hrvF
    exact ⟨hur, hnodeVert_ne_root C hCne, hadj, he1, he2, he3⟩
  have hΔMid_sing : ∀ v (x : LocalLabeling X {v}), reparamDelta D' lamMid {v} x = 0 := by
    intro v x
    dsimp [lamMid]
    rw [reparamDelta_sum]
    refine Finset.sum_eq_zero fun C hC ↦ ?_
    rw [reparamDelta_sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    obtain ⟨hur, hvr, hadj, he1, he2, he3⟩ := hCU_facts C hC u hu
    have h1 : ({v} : Finset V) ≠ {r, u, nodeVert C} := by
      intro h; have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_insert_of_notMem (by simp [hur.symm, hvr.symm]),
        Finset.card_pair hadj.ne] at hc; omega
    have h2 : ({v} : Finset V) ≠ {u, nodeVert C} := by
      intro h; have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair hadj.ne] at hc; omega
    have h3 : ({v} : Finset V) ≠ {r, u} := by
      intro h; have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair hur.symm] at hc; omega
    have h4 : ({v} : Finset V) ≠ {r, nodeVert C} := by
      intro h; have hc := congrArg Finset.card h
      rw [Finset.card_singleton, Finset.card_pair hvr.symm] at hc; omega
    exact reparamDelta_tripletMove_other he1 he2 he3 s (Mset C u) (Lset C u) (f C) h1 h2 h3 h4 x
  have hΔMid_ge3 : ∀ α ∈ D'.factors, 3 ≤ α.card → ∀ x, 0 ≤ reparamDelta D' lamMid α x := by
    intro α _ hcard x
    dsimp [lamMid]
    rw [reparamDelta_sum]
    refine Finset.sum_nonneg fun C hC ↦ ?_
    rw [reparamDelta_sum]
    refine Finset.sum_nonneg fun u hu ↦ ?_
    obtain ⟨hur, hvr, hadj, he1, he2, he3⟩ := hCU_facts C hC u hu
    by_cases hαT : α = {r, u, nodeVert C}
    · subst hαT
      exact reparamDelta_tripletMove_triplet he1 he2 he3 s (Mset C u) (Lset C u) (hf_nonneg C) x
    · have h2 : α ≠ {u, nodeVert C} := by
        intro h; rw [h, Finset.card_pair hadj.ne] at hcard; omega
      have h3 : α ≠ {r, u} := by
        intro h; rw [h, Finset.card_pair hur.symm] at hcard; omega
      have h4 : α ≠ {r, nodeVert C} := by
        intro h; rw [h, Finset.card_pair hvr.symm] at hcard; omega
      rw [reparamDelta_tripletMove_other he1 he2 he3 s (Mset C u) (Lset C u) (f C) hαT h2 h3 h4 x]
  have hLset_unique : ∀ {C₁ C₂ : nodes} {u₁ u₂ : V}
      (hC₁ : C₁ ∈ nonSinkNodes) (hC₂ : C₂ ∈ nonSinkNodes)
      (w : V) (h1 : nodeVert C₁ = w) (h2 : nodeVert C₂ = w) (x : X w),
      (h1.symm ▸ x) ∈ Lset C₁ u₁ → (h2.symm ▸ x) ∈ Lset C₂ u₂ →
      C₁ = C₂ ∧ u₁ = u₂ := by
    intro C₁ C₂ u₁ u₂ _ _ w h1 h2 x hx1 hx2
    rcases hx1 with ⟨j₁, hj₁, hju₁, heq₁⟩
    rcases hx2 with ⟨j₂, hj₂, hju₂, heq₂⟩
    have hsig : (⟨seq.vert j₁, seq.label j₁⟩ : Sigma X) = ⟨seq.vert j₂, seq.label j₂⟩ := by
      have ha : (⟨nodeVert C₁, h1.symm ▸ x⟩ : Sigma X) = ⟨w, x⟩ := by subst h1; rfl
      have hb : (⟨nodeVert C₂, h2.symm ▸ x⟩ : Sigma X) = ⟨w, x⟩ := by subst h2; rfl
      exact (heq₁.trans ha).trans (heq₂.trans hb).symm
    have hjeq : j₁ = j₂ := seq.distinct j₁ j₂ hsig
    subst hjeq
    have hCeq : C₁ = C₂ := by
      apply Subtype.ext
      by_contra hne
      exact Finset.disjoint_left.mp (hcg.disjoint C₁.1 C₁.2 C₂.1 C₂.2 hne) hj₁ hj₂
    exact ⟨hCeq, hju₁.symm.trans hju₂⟩
  refine ⟨lam, ?_, ?_, ?_⟩
  · intro α hα
    rw [le_factorMin_iff]
    intro x
    change factorMin θ₀ α ≤ θ₀ α x + reparamDelta D' lam α x
    have hΔlam : reparamDelta D' lam α x =
        reparamDelta D' lam₀ α x + reparamDelta D' lamMid α x + reparamDelta D' lamS α x := by
      dsimp [lam]
      rw [reparamDelta_add, reparamDelta_add]
    rw [hΔlam]
    by_cases hcard3 : 3 ≤ α.card
    · have h0 : reparamDelta D' lam₀ α x = 0 := by
        dsimp [lam₀]
        apply reparamDelta_unaryPushMessage_other hHasse hSing θ ε r (by omega)
        intro w hw heq
        rw [heq, Finset.card_pair hw.symm] at hcard3
        omega
      have hM_nn := hΔMid_ge3 α hα hcard3 x
      have hS0 : reparamDelta D' lamS α x = 0 := by
        dsimp [lamS]
        rw [reparamDelta_elemMessage D' hedge_last fLast]
        have h1 : α ≠ {r} := by intro h; rw [h, Finset.card_singleton] at hcard3; omega
        have h2 : α ≠ {r, uK} := by intro h; rw [h, Finset.card_pair huK_ne.symm] at hcard3; omega
        simp [h1, h2]
      linarith [factorMin_le θ₀ α x]
    · by_cases hcard1 : α.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
        rw [hΔMid_sing v x]
        dsimp [lam₀, lamS]
        rw [reparamDelta_unaryPushMessage_singleton hHasse hSing θ ε r v x]
        rw [reparamDelta_elemMessage D' hedge_last fLast {v} x]
        have hne_pair : ({v} : Finset V) ≠ {r, uK} := by
          intro h; have hc := congrArg Finset.card h
          rw [Finset.card_singleton, Finset.card_pair huK_ne.symm] at hc; omega
        by_cases hvr : v = r
        · subst hvr
          have hfnn : 0 ≤ f ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩ := hf_nonneg _
          simp only [hne_pair, ↓reduceDIte, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
            add_zero, sub_zero, fLast]
          have hge := factorMin_le θ₀ {v} x
          split_ifs <;> linarith
        · have hner : ({v} : Finset V) ≠ {r} := fun h ↦ hvr (Finset.singleton_injective h)
          simp only [hner, hne_pair, ↓reduceDIte, sub_self, add_zero]
          split_ifs with hcond
          · have hnot : ¬ unaryCost θ v (evalSingleton x) ≤ factorMin θ {v} + ε := hcond.2.2
            have hθx : θ₀ {v} x = unaryCost θ v (evalSingleton x) := by
              rw [hθ₀_sing v, unaryCost_eq_cost, mkSingleton_evalSingleton]
            rw [hθx, hmin_sing v]
            linarith
          · linarith [factorMin_le θ₀ {v} x]
      · have hcard2 : α.card = 2 := by
          have := Finset.card_pos.mpr (hF' α hα)
          omega
        obtain ⟨a, b, hab, hα_eq⟩ := Finset.card_eq_two.mp hcard2
        by_cases hhas_r : r ∈ α
        · have hex_w : ∃ w : V, w ≠ r ∧ α = {r, w} := by
            rw [hα_eq] at hhas_r ⊢
            simp only [Finset.mem_insert, Finset.mem_singleton] at hhas_r
            rcases hhas_r with rfl | rfl
            · exact ⟨b, hab.symm, rfl⟩
            · exact ⟨a, hab, Finset.pair_comm a r⟩
          obtain ⟨w, hw, rfl⟩ := hex_w
          have hx_eq : mkPair hw.symm (evalPairLeft x) (evalPairRight x) = x :=
            mkPair_evalPair hw.symm x
          rw [← hx_eq]
          generalize evalPairLeft x = xr
          generalize evalPairRight x = l
          clear hΔlam x hx_eq hcard2 a b hab hα_eq hhas_r
          have hΔ0_val : reparamDelta D' lam₀ {r, w} (mkPair hw.symm xr l) =
              if l ∉ unaryDomain (cspEps (graphFactors G) θ ε) w then ε else 0 :=
            reparamDelta_unaryPushMessage_pair_root hHasse hSing θ ε hw hα xr l
          have hΔS_val : reparamDelta D' lamS {r, w} (mkPair hw.symm xr l) =
              if w = uK ∧ xr = s then -f ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩
              else 0 := by
            dsimp [lamS]
            rw [reparamDelta_elemMessage D' hedge_last fLast]
            have hner : ({r, w} : Finset V) ≠ {r} := by
              intro h; have hc := congrArg Finset.card h
              rw [Finset.card_pair hw.symm, Finset.card_singleton] at hc; omega
            have hpeq : ({r, w} : Finset V) = {r, uK} ↔ w = uK := by
              constructor
              · intro h
                have : w ∈ ({r, uK} : Finset V) := h ▸ by simp
                simpa [hw] using this
              · rintro rfl; rfl
            by_cases hwuK : w = uK
            · subst hwuK
              simp only [hner, ↓reduceDIte, zero_sub, fLast, evalSingleton_eq, restrictSub_apply,
                mkPair_apply_left, true_and]
              split_ifs <;> simp
            · have hnep : ({r, w} : Finset V) ≠ {r, uK} := fun h ↦ hwuK (hpeq.mp h)
              simp [hner, hnep, hwuK]
          have hΔMid_term : ∀ C ∈ nonSinkNodes, ∀ u ∈ causesOf C,
              reparamDelta D' (msgCU C u) {r, w} (mkPair hw.symm xr l) =
              (if h : u = w then
                if xr = s ∧ (h.symm ▸ l) ∈ Mset C u then -f C else 0
              else 0) +
              (if h : nodeVert C = w then
                if xr = s ∧ (h.symm ▸ l) ∈ Lset C u then f C else 0
              else 0) := by
            intro C hC u hu
            obtain ⟨hur, hvr, hadj, he1, he2, he3⟩ := hCU_facts C hC u hu
            by_cases huw : u = w
            · subst huw
              have hne : nodeVert C ≠ u := hadj.ne.symm
              simp only [↓reduceDIte, hne, add_zero]
              dsimp only [msgCU]
              rw [reparamDelta_tripletMove_ru hur.symm hvr.symm hadj.ne he1 he2 he3
                s (Mset C u) (Lset C u) (f C) xr l]
              split_ifs <;> rfl
            · by_cases hvw : nodeVert C = w
              · subst hvw
                simp only [huw, ↓reduceDIte, zero_add]
                dsimp only [msgCU]
                rw [reparamDelta_tripletMove_rv hur.symm hvr.symm hadj.ne he1 he2 he3
                  s (Mset C u) (Lset C u) (f C) xr l]
                split_ifs <;> rfl
              · simp only [huw, hvw, ↓reduceDIte, add_zero]
                have hneT : ({r, w} : Finset V) ≠ {r, u, nodeVert C} := by
                  intro h; have hc := congrArg Finset.card h
                  rw [Finset.card_pair hw.symm,
                    Finset.card_insert_of_notMem (by simp [hur.symm, hvr.symm]),
                    Finset.card_pair hadj.ne] at hc; omega
                have hne1 : ({r, w} : Finset V) ≠ {u, nodeVert C} := by
                  intro h; have : r ∈ ({u, nodeVert C} : Finset V) := h ▸ by simp
                  simp [hur.symm, hvr.symm] at this
                have hne2 : ({r, w} : Finset V) ≠ {r, u} := by
                  intro h; have : w ∈ ({r, u} : Finset V) := h ▸ by simp
                  simp [hw, Ne.symm huw] at this
                have hne3 : ({r, w} : Finset V) ≠ {r, nodeVert C} := by
                  intro h; have : w ∈ ({r, nodeVert C} : Finset V) := h ▸ by simp
                  simp [hw, Ne.symm hvw] at this
                exact reparamDelta_tripletMove_other he1 he2 he3 s (Mset C u) (Lset C u) (f C)
                  hneT hne1 hne2 hne3 (mkPair hw.symm xr l)
          by_cases hxrs : xr = s
          · subst hxrs
            let posTerm (C : nodes) (u : V) : ℝ :=
              if h : nodeVert C = w then if (h.symm ▸ l) ∈ Lset C u then f C else 0 else 0
            let negTerm (C : nodes) (u : V) : ℝ :=
              if h : u = w then if (h.symm ▸ l) ∈ Mset C u then f C else 0 else 0
            have hΔMid_split : reparamDelta D' lamMid {r, w} (mkPair hw.symm xr l) =
                (∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, posTerm C u) -
                (∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, negTerm C u) := by
              dsimp [lamMid]
              rw [reparamDelta_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun C hC ↦ ?_
              rw [reparamDelta_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun u hu ↦ ?_
              rw [hΔMid_term C hC u hu]
              dsimp [posTerm, negTerm]
              by_cases h1 : u = w <;> by_cases h2 : nodeVert C = w <;>
                simp [h1, h2] <;> split_ifs <;> ring
            have hpos_nn : 0 ≤ ∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, posTerm C u :=
              Finset.sum_nonneg fun C _ ↦ Finset.sum_nonneg fun u _ ↦ by
                dsimp [posTerm]; split_ifs <;> linarith [hf_nonneg C]
            rw [hΔ0_val, hΔMid_split, hΔS_val]
            by_cases hlu : l ∈ unaryDomain (cspEps (graphFactors G) θ ε) w
            · by_cases hdel : ∃ i : Fin seq.len, i.1 + 1 < seq.len ∧
                  (⟨seq.vert i, seq.label i⟩ : Sigma X) = ⟨w, l⟩
              · obtain ⟨i, hi_lt, hieq⟩ := hdel
                obtain ⟨A₀, hA₀_mem, hiA₀⟩ := hcg.cover i
                let A : nodes := ⟨A₀, hA₀_mem⟩
                have hA_ne_sink : A.1 ≠ {seq.lastIdx} := by
                  intro h
                  have : i = seq.lastIdx := Finset.mem_singleton.mp (h ▸ hiA₀)
                  have : i.1 = seq.len - 1 := congrArg Fin.val this
                  omega
                have hA_in : A ∈ nonSinkNodes :=
                  Finset.mem_filter.mpr ⟨Finset.mem_attach _ A, hA_ne_sink⟩
                have hA_vert : nodeVert A = w :=
                  (hnodeVert A i hiA₀).symm.trans (congrArg Sigma.fst hieq)
                have hneg_le :
                    (∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, negTerm C u) +
                    (if w = uK then f ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩ else 0) ≤
                    f A := by
                  rw [hf_eq_sum A hA_ne_sink]
                  have hmid_le :
                      ∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, negTerm C u ≤
                      ∑ C ∈ nonSinkNodes, if quotAdj seq A.1 C.1 then f C else 0 := by
                    refine Finset.sum_le_sum fun C _ ↦ ?_
                    by_cases hwC : w ∈ causesOf C
                    · rw [Finset.sum_eq_single w]
                      · dsimp [negTerm]
                        simp only [↓reduceDIte]
                        split_ifs with hM hQ
                        · exact le_rfl
                        · exfalso
                          apply hQ
                          rcases hM with ⟨B, hB, hQB, k, hk, hkeq⟩ | hnot
                          · have hki : k = i := seq.distinct k i (hkeq.trans hieq.symm)
                            subst hki
                            have hBA : B = A.1 := by
                              by_contra hne
                              exact Finset.disjoint_left.mp
                                (hcg.disjoint B hB A.1 A.2 hne) hk hiA₀
                            exact hBA ▸ hQB
                          · exact (hnot hlu).elim
                        · exact hf_nonneg C
                        · exact le_rfl
                      · intro u _ huw
                        dsimp [negTerm]
                        simp [huw]
                      · intro hnot; exact (hnot hwC).elim
                    · rw [Finset.sum_eq_zero]
                      · split_ifs
                        · exact hf_nonneg C
                        · exact le_rfl
                      · intro u hu
                        dsimp [negTerm]
                        have huw : u ≠ w := fun h ↦ hwC (h ▸ hu)
                        simp [huw]
                  have hsink_eq :
                      (if w = uK then f ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩ else 0) ≤
                      (if quotAdj seq A.1 {seq.lastIdx} then
                        f ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩ else 0) := by
                    split_ifs with hwuK hQ
                    · exact le_rfl
                    · exfalso
                      apply hQ
                      refine ⟨i, hiA₀, seq.lastIdx, Finset.mem_singleton_self _, ?_, ?_⟩
                      · exact Nat.lt_of_lt_of_le (by omega : i.1 < seq.len - 1) le_rfl
                      · exact (congrArg Sigma.fst hieq).trans hwuK
                    · exact hf_nonneg _
                    · exact le_rfl
                  have hsplit_nodes :
                      ∑ C ∈ nodes.attach, (if quotAdj seq A.1 C.1 then f C else 0) =
                      (∑ C ∈ nonSinkNodes, if quotAdj seq A.1 C.1 then f C else 0) +
                      (if quotAdj seq A.1 {seq.lastIdx} then
                        f ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩ else 0) := by
                    let Snode : nodes := ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩
                    have hpart : nodes.attach = insert Snode nonSinkNodes := by
                      ext C
                      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_filter,
                        true_and, nonSinkNodes, true_iff]
                      by_cases hC : C.1 = {seq.lastIdx}
                      · exact Or.inl (Subtype.ext hC)
                      · exact Or.inr hC
                    have hnotmem : Snode ∉ nonSinkNodes := by simp [nonSinkNodes, Snode]
                    rw [hpart, Finset.sum_insert hnotmem, add_comm]
                  rw [hsplit_nodes]
                  linarith
                by_cases hci_r : seq.cause i = r
                · have hadj_i : G.Adj (seq.cause i) (seq.vert i) := seq.adj_step i hi_lt
                  have hvi_w : seq.vert i = w := congrArg Sigma.fst hieq
                  have hadj_rw : G.Adj r w := hci_r ▸ hvi_w ▸ hadj_i
                  have hinact_i := (seq.justified_step i hi_lt).1 hci_r
                  have hcost_i : factorMin θ {seq.cause i, seq.vert i} + ε <
                      pairCost θ hadj_i.ne (hci_r.symm ▸ xr) (seq.label i) := by
                    have hnot : ¬ pairCost θ hadj_i.ne (hci_r.symm ▸ xr) (seq.label i) ≤
                        factorMin θ {seq.cause i, seq.vert i} + ε := hinact_i
                    linarith
                  have hpair_eq : pairCost θ hadj_i.ne (hci_r.symm ▸ xr) (seq.label i) =
                      θ₀ {r, w} (mkPair hw.symm xr l) := by
                    rw [hθ₀_edge hadj_rw]
                    exact pairCost_congr θ hadj_i.ne hw.symm hci_r hvi_w
                      (eqRec_heq _ _) (Sigma.mk.inj_iff.mp hieq).2
                  have hmin_eq : factorMin θ {seq.cause i, seq.vert i} = factorMin θ₀ {r, w} := by
                    rw [hmin_edge hadj_rw, hci_r, hvi_w]
                  rw [hpair_eq, hmin_eq] at hcost_i
                  have hfA_le := hf_le_eps A
                  simp only [hlu, not_true_eq_false, ↓reduceIte, and_true] at hneg_le ⊢
                  split_ifs at hneg_le ⊢ <;> linarith
                · have hci_mem : seq.cause i ∈ causesOf A :=
                    Finset.mem_erase.mpr ⟨hci_r, Finset.mem_image.mpr ⟨i, hiA₀, rfl⟩⟩
                  have hpos_ge : f A ≤ ∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, posTerm C u := by
                    have h1 : posTerm A (seq.cause i) ≤ ∑ u ∈ causesOf A, posTerm A u :=
                      Finset.single_le_sum (f := posTerm A)
                        (fun u _ ↦ by dsimp [posTerm]; split_ifs <;> linarith [hf_nonneg A]) hci_mem
                    have h2 : ∑ u ∈ causesOf A, posTerm A u ≤
                        ∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, posTerm C u :=
                      Finset.single_le_sum (f := fun C ↦ ∑ u ∈ causesOf C, posTerm C u)
                        (fun C _ ↦ Finset.sum_nonneg fun u _ ↦ by
                          dsimp [posTerm]; split_ifs <;> linarith [hf_nonneg C]) hA_in
                    have hterm : posTerm A (seq.cause i) = f A := by
                      dsimp [posTerm]
                      simp only [hA_vert, ↓reduceDIte]
                      have hmemL : (hA_vert.symm ▸ l) ∈ Lset A (seq.cause i) := by
                        refine ⟨i, hiA₀, rfl, ?_⟩
                        have ha : (⟨nodeVert A, hA_vert.symm ▸ l⟩ : Sigma X) = ⟨w, l⟩ :=
                          Sigma.ext hA_vert (eqRec_heq _ _)
                        exact hieq.trans ha.symm
                      simp only [hmemL, ↓reduceIte]
                    linarith
                  have hge := factorMin_le θ₀ {r, w} (mkPair hw.symm xr l)
                  simp only [hlu, not_true_eq_false, ↓reduceIte, and_true] at hneg_le ⊢
                  split_ifs at hneg_le ⊢ <;> linarith
              · have hneg0 : ∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, negTerm C u = 0 := by
                  refine Finset.sum_eq_zero fun C _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
                  dsimp [negTerm]
                  split_ifs with h1 h2
                  · subst h1
                    exfalso
                    rcases h2 with ⟨B, hB, hQB, i, hi, hieq⟩ | hnot
                    · have hi_lt : i.1 + 1 < seq.len := by
                        have hnotSink : B ≠ {seq.lastIdx} := fun h ↦
                          not_quotAdj_from_sink seq C.1 (h ▸ hQB)
                        have hi_ne : i ≠ seq.lastIdx := fun h ↦
                          Finset.disjoint_left.mp
                            (hcg.disjoint B hB {seq.lastIdx} (sink_mem_of_contractionGraph hcg)
                              hnotSink) hi (by simp [h])
                        have := i.2
                        have : i.1 ≠ seq.len - 1 := fun h ↦ hi_ne (Fin.ext h)
                        omega
                      exact hdel ⟨i, hi_lt, hieq⟩
                    · exact hnot hlu
                  · rfl
                  · rfl
                rw [hneg0]
                simp only [hlu, not_true_eq_false, ↓reduceIte, and_true]
                by_cases hwuK : w = uK
                · subst hwuK
                  simp only [↓reduceIte]
                  rcases seq.justified_last with ⟨hadj, hdir⟩ | ⟨_, hemp⟩
                  · have hinact : (l, xr) ∉ pairDomain (cspEps (graphFactors G) θ ε) hadj.ne := by
                      intro hact
                      obtain ⟨j, hj, hjeq⟩ := hdir l hlu hact
                      exact hdel ⟨j, hj, hjeq⟩
                    have hcost : factorMin θ {uK, r} + ε < pairCost θ hadj.ne l xr := by
                      have hnot : ¬ pairCost θ hadj.ne l xr ≤ factorMin θ {uK, r} + ε := hinact
                      linarith
                    rw [pairCost_comm θ hadj.ne l xr] at hcost
                    have hθeq' : pairCost θ hadj.ne.symm xr l =
                        θ₀ {r, uK} (mkPair hw.symm xr l) :=
                      congrFun (hθ₀_edge hadj.symm).symm _
                    have hmcomm : factorMin θ {uK, r} = factorMin θ₀ {r, uK} := by
                      rw [Finset.pair_comm]
                      exact (hmin_edge hadj.symm).symm
                    rw [hθeq', hmcomm] at hcost
                    have hfs_le := hf_le_eps ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩
                    linarith
                  · obtain ⟨j, hj, hjeq⟩ := hemp l hlu
                    exact (hdel ⟨j, hj, hjeq⟩).elim
                · simp only [hwuK, ↓reduceIte]
                  linarith [factorMin_le θ₀ {r, w} (mkPair hw.symm xr l)]
            · have hbud := hbudget w hw ⟨l, hlu⟩
              have hbudR :
                  (∑ C ∈ nodes.attach.filter (fun C ↦
                    (C.1 ≠ {seq.lastIdx} ∧ ∃ j ∈ C.1, seq.cause j = w) ∨
                    (C.1 = {seq.lastIdx} ∧ seq.cause seq.lastIdx = w)), f C) ≤ ε := by
                dsimp [f]
                rw [← Finset.sum_mul, ← Finset.sum_div, ← Nat.cast_sum]
                have hle : ((∑ C ∈ nodes.attach.filter (fun C ↦
                    (C.1 ≠ {seq.lastIdx} ∧ ∃ j ∈ C.1, seq.cause j = w) ∨
                    (C.1 = {seq.lastIdx} ∧ seq.cause seq.lastIdx = w)),
                    branchingFactor seq nodes hcg.acyclic C : ℕ) : ℝ) ≤ (M : ℝ) :=
                  Nat.cast_le.mpr hbud
                have hdiv : _ / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hle
                nlinarith
              have hneg_le :
                  (∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, negTerm C u) +
                  (if w = uK then f ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩ else 0) ≤
                  ∑ C ∈ nodes.attach.filter (fun C ↦
                    (C.1 ≠ {seq.lastIdx} ∧ ∃ j ∈ C.1, seq.cause j = w) ∨
                    (C.1 = {seq.lastIdx} ∧ seq.cause seq.lastIdx = w)), f C := by
                let Tset := nodes.attach.filter (fun C ↦
                  (C.1 ≠ {seq.lastIdx} ∧ ∃ j ∈ C.1, seq.cause j = w) ∨
                  (C.1 = {seq.lastIdx} ∧ seq.cause seq.lastIdx = w))
                have h1 :
                    ∑ C ∈ nonSinkNodes, ∑ u ∈ causesOf C, negTerm C u ≤
                    ∑ C ∈ nonSinkNodes.filter (fun C ↦ ∃ j ∈ C.1, seq.cause j = w), f C := by
                  rw [Finset.sum_filter (s := nonSinkNodes)]
                  refine Finset.sum_le_sum fun C _ ↦ ?_
                  by_cases hwC : w ∈ causesOf C
                  · have hexj : ∃ j ∈ C.1, seq.cause j = w :=
                      Finset.mem_image.mp (Finset.mem_erase.mp hwC).2
                    simp only [hexj, ↓reduceIte]
                    rw [Finset.sum_eq_single w]
                    · dsimp [negTerm]; simp only [↓reduceDIte]; split_ifs <;> linarith [hf_nonneg C]
                    · intro u _ huw; dsimp [negTerm]; simp [huw]
                    · intro hnot; exact (hnot hwC).elim
                  · rw [Finset.sum_eq_zero]
                    · split_ifs <;> linarith [hf_nonneg C]
                    · intro u hu; dsimp [negTerm]
                      have huw : u ≠ w := fun h ↦ hwC (h ▸ hu)
                      simp [huw]
                let Snode : nodes := ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩
                have hTsplit :
                    ∑ C ∈ Tset, f C =
                    (∑ C ∈ nonSinkNodes.filter (fun C ↦ ∃ j ∈ C.1, seq.cause j = w), f C) +
                    (if w = uK then f Snode else 0) := by
                  by_cases hwuK : w = uK
                  · have hTeq : Tset =
                        insert Snode
                          (nonSinkNodes.filter (fun C ↦ ∃ j ∈ C.1, seq.cause j = w)) := by
                      ext C
                      simp only [Tset, nonSinkNodes, Finset.mem_filter, Finset.mem_attach,
                        true_and, Finset.mem_insert]
                      constructor
                      · rintro (h | ⟨h1, _⟩)
                        · exact Or.inr h
                        · exact Or.inl (Subtype.ext h1)
                      · rintro (rfl | h)
                        · exact Or.inr ⟨rfl, hwuK.symm⟩
                        · exact Or.inl h
                    have hSnot :
                        Snode ∉ nonSinkNodes.filter (fun C ↦ ∃ j ∈ C.1, seq.cause j = w) := by
                      simp [nonSinkNodes, Snode]
                    rw [hTeq, Finset.sum_insert hSnot]
                    simp only [hwuK, ↓reduceIte]
                    ring
                  · have hTeq :
                        Tset = nonSinkNodes.filter (fun C ↦ ∃ j ∈ C.1, seq.cause j = w) := by
                      ext C
                      simp only [Tset, nonSinkNodes, Finset.mem_filter, Finset.mem_attach, true_and]
                      constructor
                      · rintro (h | ⟨_, h2⟩)
                        · exact h
                        · exact (hwuK h2.symm).elim
                      · exact Or.inl
                    simp only [hwuK, ↓reduceIte, hTeq, add_zero]
                rw [hTsplit]
                linarith
              have hge := factorMin_le θ₀ {r, w} (mkPair hw.symm xr l)
              simp only [hlu, not_false_eq_true, ↓reduceIte, and_true] at hneg_le ⊢
              split_ifs at hneg_le ⊢ <;> linarith
          · have hMid0 : reparamDelta D' lamMid {r, w} (mkPair hw.symm xr l) = 0 := by
              dsimp [lamMid]
              rw [reparamDelta_sum]
              refine Finset.sum_eq_zero fun C hC ↦ ?_
              rw [reparamDelta_sum]
              refine Finset.sum_eq_zero fun u hu ↦ ?_
              rw [hΔMid_term C hC u hu]
              simp [hxrs]
            rw [hΔ0_val, hMid0, hΔS_val]
            have hge := factorMin_le θ₀ {r, w} (mkPair hw.symm xr l)
            simp only [hxrs, and_false, ↓reduceIte, add_zero]
            split_ifs <;> linarith
        · subst hα_eq
          have hΔ0_zero : reparamDelta D' lam₀ {a, b} x = 0 := by
            dsimp [lam₀]
            apply reparamDelta_unaryPushMessage_other hHasse hSing θ ε r
              (by rw [Finset.card_pair hab])
            intro w _ heq
            exact hhas_r (heq.symm ▸ Finset.mem_insert_self r {w})
          have hΔS_zero : reparamDelta D' lamS {a, b} x = 0 := by
            dsimp [lamS]
            rw [reparamDelta_elemMessage D' hedge_last fLast]
            have h1 : ({a, b} : Finset V) ≠ {r} := fun h ↦
              hhas_r (h.symm ▸ Finset.mem_singleton_self r)
            have h2 : ({a, b} : Finset V) ≠ {r, uK} := fun h ↦
              hhas_r (h.symm ▸ Finset.mem_insert_self r {uK})
            simp [h1, h2]
          rw [hΔ0_zero, hΔS_zero, zero_add, add_zero]
          have hx_eq : mkPair hab (evalPairLeft x) (evalPairRight x) = x := mkPair_evalPair hab x
          rw [← hx_eq]
          set la : X a := evalPairLeft x
          set lb : X b := evalPairRight x
          have hterm_ab : ∀ C ∈ nonSinkNodes, ∀ u ∈ causesOf C,
              reparamDelta D' (msgCU C u) {a, b} (mkPair hab la lb) =
              if h : u = a ∧ nodeVert C = b then
                if (h.1.symm ▸ la) ∉ Mset C u ∧ (h.2.symm ▸ lb) ∈ Lset C u then -f C else 0
              else if h : u = b ∧ nodeVert C = a then
                if (h.1.symm ▸ lb) ∉ Mset C u ∧ (h.2.symm ▸ la) ∈ Lset C u then -f C else 0
              else 0 := by
            intro C hC u hu
            obtain ⟨hur, hvr, hadj, he1, he2, he3⟩ := hCU_facts C hC u hu
            by_cases h1 : u = a ∧ nodeVert C = b
            · have hcongr : reparamDelta D' (msgCU C u) {a, b} (mkPair hab la lb) =
                  reparamDelta D' (msgCU C u) {u, nodeVert C}
                    (mkPair hadj.ne (h1.1.symm ▸ la) (h1.2.symm ▸ lb)) := by
                rcases h1 with ⟨rfl, hvb⟩; subst hvb; rfl
              rw [hcongr]
              dsimp only [msgCU]
              rw [reparamDelta_tripletMove_uv hur.symm hvr.symm hadj.ne he1 he2 he3
                s (Mset C u) (Lset C u) (f C) (h1.1.symm ▸ la) (h1.2.symm ▸ lb)]
              split_ifs <;> rfl
            · by_cases h2 : u = b ∧ nodeVert C = a
              · have hcongr : reparamDelta D' (msgCU C u) {a, b} (mkPair hab la lb) =
                    reparamDelta D' (msgCU C u) {u, nodeVert C}
                      (mkPair hadj.ne (h2.1.symm ▸ lb) (h2.2.symm ▸ la)) := by
                  rw [reparamDelta_pair_comm D' (msgCU C u) hab la lb]
                  rcases h2 with ⟨rfl, hva⟩; subst hva; rfl
                rw [hcongr]
                dsimp only [msgCU]
                rw [reparamDelta_tripletMove_uv hur.symm hvr.symm hadj.ne he1 he2 he3
                  s (Mset C u) (Lset C u) (f C) (h2.1.symm ▸ lb) (h2.2.symm ▸ la)]
                split_ifs <;> rfl
              · simp only [h1, h2, ↓reduceDIte]
                have hneT : ({a, b} : Finset V) ≠ {r, u, nodeVert C} := fun h ↦
                  hhas_r (h.symm ▸ Finset.mem_insert_self r _)
                have hne2 : ({a, b} : Finset V) ≠ {r, u} := fun h ↦
                  hhas_r (h.symm ▸ Finset.mem_insert_self r _)
                have hne3 : ({a, b} : Finset V) ≠ {r, nodeVert C} := fun h ↦
                  hhas_r (h.symm ▸ Finset.mem_insert_self r _)
                have hne1 : ({a, b} : Finset V) ≠ {u, nodeVert C} := by
                  intro h
                  have hu_in : u ∈ ({a, b} : Finset V) := h.symm ▸ by simp
                  have hv_in : nodeVert C ∈ ({a, b} : Finset V) := h.symm ▸ by simp
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
                  rcases hu_in with rfl | rfl <;> rcases hv_in with hv' | hv'
                  · exact hadj.ne hv'.symm
                  · exact h1 ⟨rfl, hv'⟩
                  · exact h2 ⟨rfl, hv'⟩
                  · exact hadj.ne hv'.symm
                exact reparamDelta_tripletMove_other he1 he2 he3 s (Mset C u) (Lset C u) (f C)
                  hneT hne1 hne2 hne3 (mkPair hab la lb)
          let active (C : nodes) (u : V) : Prop :=
            (∃ h : u = a ∧ nodeVert C = b,
              (h.1.symm ▸ la) ∉ Mset C u ∧ (h.2.symm ▸ lb) ∈ Lset C u) ∨
            (∃ h : u = b ∧ nodeVert C = a,
              (h.1.symm ▸ lb) ∉ Mset C u ∧ (h.2.symm ▸ la) ∈ Lset C u)
          have huniq : ∀ C₁ ∈ nonSinkNodes, ∀ u₁ ∈ causesOf C₁,
              ∀ C₂ ∈ nonSinkNodes, ∀ u₂ ∈ causesOf C₂,
              active C₁ u₁ → active C₂ u₂ → C₁ = C₂ ∧ u₁ = u₂ := by
            intro C₁ hC₁ u₁ _ C₂ hC₂ u₂ _ ha₁ ha₂
            rcases ha₁ with ⟨⟨hu₁, hv₁⟩, hM₁, hL₁⟩ | ⟨⟨hu₁, hv₁⟩, hM₁, hL₁⟩ <;>
              rcases ha₂ with ⟨⟨hu₂, hv₂⟩, hM₂, hL₂⟩ | ⟨⟨hu₂, hv₂⟩, hM₂, hL₂⟩
            · exact hLset_unique hC₁ hC₂ b hv₁ hv₂ lb hL₁ hL₂
            · exfalso
              rcases hL₁ with ⟨j₁, hj₁, hju₁, heq₁⟩
              rcases hL₂ with ⟨j₂, hj₂, hju₂, heq₂⟩
              have hj_ne : j₁ ≠ j₂ := by
                intro h; subst h
                have h1 : seq.vert j₁ = b := (congrArg Sigma.fst heq₁).trans hv₁
                have h2 : seq.vert j₁ = a := (congrArg Sigma.fst heq₂).trans hv₂
                exact hab (h2.symm.trans h1)
              rcases lt_or_gt_of_ne hj_ne with hlt | hgt
              · apply hM₂
                left
                refine ⟨C₁.1, C₁.2, ⟨j₁, hj₁, j₂, hj₂, hlt, ?_⟩, j₁, hj₁, ?_⟩
                · exact (congrArg Sigma.fst heq₁).trans (hv₁.trans (hu₂.symm.trans hju₂.symm))
                · exact heq₁.trans (Sigma.ext (hv₁.trans hu₂.symm)
                    ((eqRec_heq _ _).trans (eqRec_heq _ _).symm))
              · apply hM₁
                left
                refine ⟨C₂.1, C₂.2, ⟨j₂, hj₂, j₁, hj₁, hgt, ?_⟩, j₂, hj₂, ?_⟩
                · exact (congrArg Sigma.fst heq₂).trans (hv₂.trans (hu₁.symm.trans hju₁.symm))
                · exact heq₂.trans (Sigma.ext (hv₂.trans hu₁.symm)
                    ((eqRec_heq _ _).trans (eqRec_heq _ _).symm))
            · exfalso
              rcases hL₁ with ⟨j₁, hj₁, hju₁, heq₁⟩
              rcases hL₂ with ⟨j₂, hj₂, hju₂, heq₂⟩
              have hj_ne : j₁ ≠ j₂ := by
                intro h; subst h
                have h1 : seq.vert j₁ = a := (congrArg Sigma.fst heq₁).trans hv₁
                have h2 : seq.vert j₁ = b := (congrArg Sigma.fst heq₂).trans hv₂
                exact hab (h1.symm.trans h2)
              rcases lt_or_gt_of_ne hj_ne with hlt | hgt
              · apply hM₂
                left
                refine ⟨C₁.1, C₁.2, ⟨j₁, hj₁, j₂, hj₂, hlt, ?_⟩, j₁, hj₁, ?_⟩
                · exact (congrArg Sigma.fst heq₁).trans (hv₁.trans (hu₂.symm.trans hju₂.symm))
                · exact heq₁.trans (Sigma.ext (hv₁.trans hu₂.symm)
                    ((eqRec_heq _ _).trans (eqRec_heq _ _).symm))
              · apply hM₁
                left
                refine ⟨C₂.1, C₂.2, ⟨j₂, hj₂, j₁, hj₁, hgt, ?_⟩, j₂, hj₂, ?_⟩
                · exact (congrArg Sigma.fst heq₂).trans (hv₂.trans (hu₁.symm.trans hju₁.symm))
                · exact heq₂.trans (Sigma.ext (hv₂.trans hu₁.symm)
                    ((eqRec_heq _ _).trans (eqRec_heq _ _).symm))
            · exact hLset_unique hC₁ hC₂ a hv₁ hv₂ la hL₁ hL₂
          by_cases hex : ∃ C ∈ nonSinkNodes, ∃ u ∈ causesOf C, active C u
          · obtain ⟨C₀, hC₀, u₀, hu₀, hact₀⟩ := hex
            have hsum_eq : reparamDelta D' lamMid {a, b} (mkPair hab la lb) = -f C₀ := by
              dsimp [lamMid]
              rw [reparamDelta_sum, Finset.sum_eq_single C₀]
              · rw [reparamDelta_sum, Finset.sum_eq_single u₀]
                · rw [hterm_ab C₀ hC₀ u₀ hu₀]
                  rcases hact₀ with ⟨h1, hM, hL⟩ | ⟨h2, hM, hL⟩
                  · split_ifs with hcond
                    · rfl
                    · exact (hcond ⟨hM, hL⟩).elim
                  · have hnot1 : ¬ (u₀ = a ∧ nodeVert C₀ = b) := fun ⟨h1a, _⟩ ↦
                      hab (h1a.symm.trans h2.1)
                    split_ifs with hcond
                    · rfl
                    · exact (hcond ⟨hM, hL⟩).elim
                · intro u hu hne
                  rw [hterm_ab C₀ hC₀ u hu]
                  split_ifs with h1 hcond1 h2 hcond2
                  · exact (hne (huniq C₀ hC₀ u hu C₀ hC₀ u₀ hu₀
                      (Or.inl ⟨h1, hcond1⟩) hact₀).2).elim
                  · rfl
                  · exact (hne (huniq C₀ hC₀ u hu C₀ hC₀ u₀ hu₀
                      (Or.inr ⟨h2, hcond2⟩) hact₀).2).elim
                  · rfl
                  · rfl
                · intro hnot; exact (hnot hu₀).elim
              · intro C hC hne
                rw [reparamDelta_sum]
                refine Finset.sum_eq_zero fun u hu ↦ ?_
                rw [hterm_ab C hC u hu]
                split_ifs with h1 hcond1 h2 hcond2
                · exact (hne (huniq C hC u hu C₀ hC₀ u₀ hu₀
                    (Or.inl ⟨h1, hcond1⟩) hact₀).1).elim
                · rfl
                · exact (hne (huniq C hC u hu C₀ hC₀ u₀ hu₀
                    (Or.inr ⟨h2, hcond2⟩) hact₀).1).elim
                · rfl
                · rfl
              · intro hnot; exact (hnot hC₀).elim
            have hinact_ab : factorMin θ₀ {a, b} + ε < θ₀ {a, b} (mkPair hab la lb) := by
              obtain ⟨hur, _, hadj₀, _, _, _⟩ := hCU_facts C₀ hC₀ u₀ hu₀
              have hC₀_ne : C₀.1 ≠ {seq.lastIdx} := (Finset.mem_filter.mp hC₀).2
              have hact_inact : ∀ {p q : V} (lp : X p) (lq : X q)
                  (hp : u₀ = p) (hq : nodeVert C₀ = q),
                  (hp.symm ▸ lp) ∉ Mset C₀ u₀ → (hq.symm ▸ lq) ∈ Lset C₀ u₀ →
                  ∃ hadj_pq : G.Adj p q,
                    factorMin θ {p, q} + ε < pairCost θ hadj_pq.ne lp lq := by
                intro p q lp lq hp hq hM hL
                have hadj_pq : G.Adj p q := hp ▸ hq ▸ hadj₀
                refine ⟨hadj_pq, ?_⟩
                rcases hL with ⟨j, hj, hju, heq⟩
                have hj_lt := hidx_lt_of_ne_sink hC₀_ne j hj
                have hjp : seq.cause j = p := hju.trans hp
                have hjq : seq.vert j = q := (congrArg Sigma.fst heq).trans hq
                have hlp_u : lp ∈ unaryDomain (cspEps (graphFactors G) θ ε) p := by
                  by_contra hnot
                  apply hM; right
                  cases hp; exact hnot
                have hnot_pair :
                    (lp, lq) ∉ pairDomain (cspEps (graphFactors G) θ ε) hadj_pq.ne := by
                  intro hpair
                  have hpair' : (hjp.symm ▸ lp, seq.label j) ∈
                      pairDomain (cspEps (graphFactors G) θ ε) (seq.adj_step j hj_lt).ne := by
                    change pairCost θ (seq.adj_step j hj_lt).ne (hjp.symm ▸ lp) (seq.label j) ≤
                      factorMin θ {seq.cause j, seq.vert j} + ε
                    have hcost_eq :
                        pairCost θ (seq.adj_step j hj_lt).ne (hjp.symm ▸ lp) (seq.label j) =
                        pairCost θ hadj_pq.ne lp lq :=
                      pairCost_congr θ (seq.adj_step j hj_lt).ne hadj_pq.ne hjp hjq
                        (eqRec_heq _ _) (Sigma.mk.inj_iff.mp
                          (heq.trans (Sigma.ext hq (eqRec_heq _ _)))).2
                    have hmin_eq :
                        factorMin θ {seq.cause j, seq.vert j} = factorMin θ {p, q} := by
                      rw [hjp, hjq]
                    rw [hcost_eq, hmin_eq]
                    exact hpair
                  obtain ⟨i, hij, hieq⟩ := (seq.justified_step j hj_lt).2 (hju.symm ▸ hur)
                    (hjp.symm ▸ lp) (by cases hjp; exact hlp_u) hpair'
                  obtain ⟨B, hB, hiB⟩ := hcg.cover i
                  apply hM; left
                  refine ⟨B, hB, ⟨i, hiB, j, hj, hij, (congrArg Sigma.fst hieq).trans rfl⟩,
                    i, hiB, ?_⟩
                  have h1 : (⟨seq.cause j, hjp.symm ▸ lp⟩ : Sigma X) = ⟨u₀, hp.symm ▸ lp⟩ :=
                    Sigma.ext hju ((eqRec_heq _ _).trans (eqRec_heq _ _).symm)
                  exact hieq.trans h1
                have hnot : ¬ pairCost θ hadj_pq.ne lp lq ≤ factorMin θ {p, q} + ε := hnot_pair
                linarith
              rcases hact₀ with ⟨⟨hu₀a, hv₀b⟩, hM, hL⟩ | ⟨⟨hu₀b, hv₀a⟩, hM, hL⟩
              · obtain ⟨hadj_ab, hcost⟩ := hact_inact la lb hu₀a hv₀b hM hL
                rw [hmin_edge hadj_ab, hθ₀_edge hadj_ab]
                exact hcost
              · obtain ⟨hadj_ba, hcost⟩ := hact_inact lb la hu₀b hv₀a hM hL
                rw [pairCost_comm θ hadj_ba.ne lb la] at hcost
                have hmcomm : factorMin θ {b, a} = factorMin θ₀ {a, b} := by
                  rw [Finset.pair_comm, hmin_edge hadj_ba.symm]
                rw [hmcomm] at hcost
                rw [hθ₀_edge hadj_ba.symm]
                exact hcost
            rw [hsum_eq]
            linarith [hf_le_eps C₀]
          · have hsum0 : reparamDelta D' lamMid {a, b} (mkPair hab la lb) = 0 := by
              dsimp [lamMid]
              rw [reparamDelta_sum]
              refine Finset.sum_eq_zero fun C hC ↦ ?_
              rw [reparamDelta_sum]
              refine Finset.sum_eq_zero fun u hu ↦ ?_
              rw [hterm_ab C hC u hu]
              split_ifs with h1 hcond1 h2 hcond2
              · exact (hex ⟨C, hC, u, hu, Or.inl ⟨h1, hcond1⟩⟩).elim
              · rfl
              · exact (hex ⟨C, hC, u, hu, Or.inr ⟨h2, hcond2⟩⟩).elim
              · rfl
              · rfl
            rw [hsum0]
            linarith [factorMin_le θ₀ {a, b} (mkPair hab la lb)]
  · intro x hxs
    have hΔ0 : reparamDelta D' lam₀ {r} (mkSingleton r x) = 0 := by
      dsimp [lam₀]
      rw [reparamDelta_unaryPushMessage_singleton hHasse hSing θ ε r r]
      simp
    have hΔM := hΔMid_sing r (mkSingleton r x)
    have hΔS : reparamDelta D' lamS {r} (mkSingleton r x) = 0 := by
      dsimp [lamS]
      rw [reparamDelta_elemMessage D' hedge_last fLast]
      have hne : ({r} : Finset V) ≠ {r, uK} := (D'.edges_valid _ hedge_last).2.2.ne
      simp [hne, fLast, hxs]
    change θ₀ {r} (mkSingleton r x) + reparamDelta D' lam {r} (mkSingleton r x) =
      θ {r} (mkSingleton r x)
    dsimp [lam]
    rw [reparamDelta_add, reparamDelta_add, hΔ0, hΔM, hΔS, hθ₀_sing r]
    ring
  · have hΔ0 : reparamDelta D' lam₀ {r} (mkSingleton r s) = 0 := by
      dsimp [lam₀]
      rw [reparamDelta_unaryPushMessage_singleton hHasse hSing θ ε r r]
      simp
    have hΔM := hΔMid_sing r (mkSingleton r s)
    have hΔS : reparamDelta D' lamS {r} (mkSingleton r s) = ε / (M : ℝ) := by
      dsimp [lamS]
      rw [reparamDelta_elemMessage D' hedge_last fLast]
      have hne : ({r} : Finset V) ≠ {r, uK} := (D'.edges_valid _ hedge_last).2.2.ne
      simp [hne, fLast, hf_sink]
    change θ {r} (mkSingleton r s) + ε / (M : ℝ) ≤
      θ₀ {r} (mkSingleton r s) + reparamDelta D' lam {r} (mkSingleton r s)
    dsimp [lam]
    rw [reparamDelta_add, reparamDelta_add, hΔ0, hΔM, hΔS, hθ₀_sing r]
    linarith

/-- Theorem 4 (repaired under initial arc consistency of `CSP_ε^{≤ 2}(θ)`, `main.tex:413-416`):
for any valid contracted DAG `𝒢'` obtained from `𝒢` via `ValidContractionSeq`, there exists a
reparameterization `θ̄` on `ℱ'` preserving all factor minima and increasing `θ̄_r(s)` by at least
`ε / max_{A ∈ 𝒱'} B(A)`. -/
theorem th_tightening_group_branching {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Finset V)} (hF : ∀ α ∈ F, α.Nonempty) (hFG : graphFactors G ⊆ F)
    {θ : CostVec X} {ε : ℝ} (hε : 0 ≤ ε) {r : V} {s : X r}
    (hac : IsArcConsistent G (cspEps (graphFactors G) θ ε))
    (seq : ACDeletionSeq G θ ε r s)
    {nodes : Finset (Finset (Fin seq.len))} (hseq : ValidContractionSeq seq nodes) :
    ∃ lam : MessageVec X,
      let θ₀ := extendCost F θ
      let D' := extendedDAG F hF seq
      let θbar := reparam D' θ₀ lam
      let hcg := contractionGraph_of_validSeq hseq
      (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θbar α) ∧
      unaryCost θ r s + ε / (maxBranchingFactor seq hcg : ℝ) ≤ unaryCost θbar r s := by
  classical
  have hcg := contractionGraph_of_validSeq hseq
  obtain ⟨lam, hmin, _, hge⟩ := tightening_group_branching_core hF hFG hε seq hcg (by
    intro w hw _
    let Tset := nodes.attach.filter (fun C ↦
      (C.1 ≠ {seq.lastIdx} ∧ ∃ j ∈ C.1, seq.cause j = w) ∨
      (C.1 = {seq.lastIdx} ∧ seq.cause seq.lastIdx = w))
    let nonSinkT := nodes.attach.filter
      (fun C ↦ C.1 ≠ {seq.lastIdx} ∧ ∃ j ∈ C.1, seq.cause j = w)
    by_cases hne : nonSinkT.Nonempty
    · let Jw : Finset (Fin seq.len) :=
        Finset.univ.filter (fun j ↦ j.1 + 1 < seq.len ∧ seq.cause j = w)
      have hJw_ne : Jw.Nonempty := by
        obtain ⟨C, hC⟩ := hne
        obtain ⟨hCne, j, hj, hju⟩ := (Finset.mem_filter.mp hC).2
        have hj_ne : j ≠ seq.lastIdx := fun h ↦
          Finset.disjoint_left.mp
            (hcg.disjoint C.1 C.2 {seq.lastIdx} (sink_mem_of_contractionGraph hcg) hCne)
            hj (by simp [h])
        have hj_lt : j.1 + 1 < seq.len := by
          have := j.2; have : j.1 ≠ seq.len - 1 := fun h ↦ hj_ne (Fin.ext h); omega
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt, hju⟩⟩
      let j₁ : Fin seq.len := Jw.min' hJw_ne
      have hj₁_mem : j₁ ∈ Jw := Finset.min'_mem Jw hJw_ne
      have hj₁_lt : j₁.1 + 1 < seq.len := (Finset.mem_filter.mp hj₁_mem).2.1
      have hj₁_cause : seq.cause j₁ = w := (Finset.mem_filter.mp hj₁_mem).2.2
      have hI_congr : ∀ {α β : Finset V}, α = β →
          ∀ {x : LocalLabeling X α} {y : LocalLabeling X β},
          (∀ z hα hβ, x ⟨z, hα⟩ = y ⟨z, hβ⟩) →
          (x ∈ (cspEps (graphFactors G) θ ε).rel α ↔
            y ∈ (cspEps (graphFactors G) θ ε).rel β) := by
        intro α β hαβ x y hxy
        subst hαβ
        have : x = y := funext fun z ↦ hxy z.1 z.2 z.2
        subst this
        rfl
      have hacPair := ((isArcConsistent_iff G hI_congr).mp hac).2
      have hadj₁ : G.Adj (seq.vert j₁) (seq.cause j₁) := (seq.adj_step j₁ hj₁_lt).symm
      obtain ⟨b₀, hb₀⟩ := (hacPair (seq.vert j₁) (seq.cause j₁) hadj₁).2 (seq.label j₁)
        (seq.label_mem_init j₁ hj₁_lt)
      have hb₀_sym : (b₀, seq.label j₁) ∈
          pairDomain (cspEps (graphFactors G) θ ε) (seq.adj_step j₁ hj₁_lt).ne :=
        (pairDomain_comm _ _ _ _ hI_congr).mp hb₀
      have hb₀_u : b₀ ∈ unaryDomain (cspEps (graphFactors G) θ ε) (seq.cause j₁) :=
        (hacPair (seq.cause j₁) (seq.vert j₁) (seq.adj_step j₁ hj₁_lt)).1 b₀ (seq.label j₁) hb₀_sym
      obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := (seq.justified_step j₁ hj₁_lt).2 (hj₁_cause.symm ▸ hw)
        b₀ hb₀_u hb₀_sym
      obtain ⟨A₀, hA₀_mem, hi₀_A₀⟩ := hcg.cover i₀
      let A : nodes := ⟨A₀, hA₀_mem⟩
      have hA_ne_sink : A.1 ≠ {seq.lastIdx} := by
        intro h
        have : i₀ = seq.lastIdx := Finset.mem_singleton.mp (h ▸ hi₀_A₀)
        have : i₀.1 = seq.len - 1 := congrArg Fin.val this
        have : i₀.1 < j₁.1 := hi₀_lt
        omega
      have hA_to_T : ∀ C ∈ Tset, quotAdj seq A.1 C.1 := by
        intro C hC
        rcases (Finset.mem_filter.mp hC).2 with ⟨hCne, j, hj, hju⟩ | ⟨hCsink, hlast_w⟩
        · have hj_ne : j ≠ seq.lastIdx := fun h ↦
            Finset.disjoint_left.mp
              (hcg.disjoint C.1 C.2 {seq.lastIdx} (sink_mem_of_contractionGraph hcg) hCne)
              hj (by simp [h])
          have hj_lt : j.1 + 1 < seq.len := by
            have := j.2; have : j.1 ≠ seq.len - 1 := fun h ↦ hj_ne (Fin.ext h); omega
          have hj_in : j ∈ Jw := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt, hju⟩
          have hj₁_le : j₁ ≤ j := Finset.min'_le Jw j hj_in
          refine ⟨i₀, hi₀_A₀, j, hj, lt_of_lt_of_le hi₀_lt hj₁_le, ?_⟩
          exact (congrArg Sigma.fst hi₀_eq).trans (hj₁_cause.trans hju.symm)
        · refine ⟨i₀, hi₀_A₀, seq.lastIdx, hCsink ▸ Finset.mem_singleton_self _, ?_, ?_⟩
          · have : i₀.1 < j₁.1 := hi₀_lt
            exact Nat.lt_of_lt_of_le (by omega : i₀.1 < seq.len - 1) le_rfl
          · exact (congrArg Sigma.fst hi₀_eq).trans (hj₁_cause.trans hlast_w.symm)
      calc
        ∑ C ∈ Tset, branchingFactor seq nodes hcg.acyclic C
          ≤ ∑ C ∈ nodes.attach,
              if quotAdj seq A.1 C.1 then branchingFactor seq nodes hcg.acyclic C else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset fun C hC ↦
              Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hA_to_T C hC⟩
        _ = branchingFactor seq nodes hcg.acyclic A :=
            (branchingFactor_ne_sink seq hcg.acyclic A hA_ne_sink).symm
        _ ≤ maxBranchingFactor seq hcg := le_maxBranchingFactor seq hcg A
    · have hsub : Tset ⊆ {⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩} := by
        intro C hC
        rw [Finset.mem_singleton]
        rcases (Finset.mem_filter.mp hC).2 with h1 | ⟨h2, _⟩
        · exact (hne ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h1⟩⟩).elim
        · exact Subtype.ext h2
      calc
        ∑ C ∈ Tset, branchingFactor seq nodes hcg.acyclic C
          ≤ ∑ C ∈ ({⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩} : Finset nodes),
              branchingFactor seq nodes hcg.acyclic C := Finset.sum_le_sum_of_subset hsub
        _ = 1 := by simp [branchingFactor_sink]
        _ ≤ maxBranchingFactor seq hcg := one_le_maxBranchingFactor seq hcg)
  exact ⟨lam, hmin, hge⟩

/-- Alternative sharp repair of Theorem 4 (`main.tex:413-416`): the competitive bound also holds
without initial arc consistency whenever all unary costs are within `ε` of their minima (no
unary-inactive labels). -/
theorem th_tightening_group_branching_of_unary_active {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Finset V)} (hF : ∀ α ∈ F, α.Nonempty) (hFG : graphFactors G ⊆ F)
    {θ : CostVec X} {ε : ℝ} (hε : 0 ≤ ε) {r : V} {s : X r}
    (hunary : ∀ v : V, ∀ a : X v, a ∈ unaryDomain (cspEps (graphFactors G) θ ε) v)
    (seq : ACDeletionSeq G θ ε r s)
    {nodes : Finset (Finset (Fin seq.len))} (hseq : ValidContractionSeq seq nodes) :
    ∃ lam : MessageVec X,
      let θ₀ := extendCost F θ
      let D' := extendedDAG F hF seq
      let θbar := reparam D' θ₀ lam
      let hcg := contractionGraph_of_validSeq hseq
      (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θbar α) ∧
      unaryCost θ r s + ε / (maxBranchingFactor seq hcg : ℝ) ≤ unaryCost θbar r s := by
  have hcg := contractionGraph_of_validSeq hseq
  obtain ⟨lam, hmin, _, hge⟩ := tightening_group_branching_core hF hFG hε seq hcg
    (fun w _ ⟨a, ha⟩ ↦ (ha (hunary w a)).elim)
  exact ⟨lam, hmin, hge⟩

/-- Corollary 5 (`cor_cycle`, `main.tex:419-422`): let `w_0, ..., w_{d-1}` be a cycle in `G` with
`w_0 = r`. If every AC deletion step moves along the cycle `(u_i, v_i) = (w_j, w_{j+1 mod d})`,
then unconditionally (without needing initial arc consistency or unary activity) there exists a
reparameterization `θ̄` on `ℱ'` preserving all factor minima with `θ̄_r(s) ≥ θ_r(s) + ε`. -/
theorem cor_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {F : Finset (Finset V)} (hF : ∀ α ∈ F, α.Nonempty) (hFG : graphFactors G ⊆ F)
    {θ : CostVec X} {ε : ℝ} (hε : 0 ≤ ε) {r : V} {s : X r}
    {d : ℕ} (hd : 2 ≤ d) (w : Fin d → V) (hw_inj : Function.Injective w)
    (hw_root : w ⟨0, by omega⟩ = r)
    (seq : ACDeletionSeq G θ ε r s)
    (hcycle : ∀ i : Fin seq.len, ∃ j : Fin d,
      seq.cause i = w j ∧ seq.vert i = w ⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) :
    ∃ lam : MessageVec X,
      let θ₀ := extendCost F θ
      let D' := extendedDAG F hF seq
      let θbar := reparam D' θ₀ lam
      (∀ α ∈ D'.factors, factorMin θ₀ α ≤ factorMin θbar α) ∧
      unaryCost θ r s + ε ≤ unaryCost θbar r s := by
  classical
  let fiber (v : V) : Finset (Fin seq.len) := Finset.univ.filter (fun i ↦ seq.vert i = v)
  let cycleNodes : Finset (Finset (Fin seq.len)) :=
    (Finset.univ.image seq.vert).image fiber
  let vRank (v : V) : ℕ :=
    if h : ∃ j : Fin d, w j = v then
      if h.choose.1 = 0 then d else h.choose.1
    else 0
  have hvRank_w : ∀ j : Fin d, vRank (w j) = if j.1 = 0 then d else j.1 := by
    intro j
    have hex : ∃ j' : Fin d, w j' = w j := ⟨j, rfl⟩
    dsimp [vRank]
    simp only [hex, ↓reduceDIte]
    have hch : hex.choose = j := hw_inj hex.choose_spec
    rw [hch]
  have hedge_rank : ∀ {i j : Fin seq.len}, (deletionDigraph seq).Adj i j →
      vRank (seq.vert i) < vRank (seq.vert j) ∧
      vRank (seq.vert j) = vRank (seq.vert i) + 1 := by
    intro i j ⟨hij, hvc⟩
    have hi_lt : i.1 + 1 < seq.len := by have := j.2; have : i.1 < j.1 := hij; omega
    have hvi_ne_r : seq.vert i ≠ r := seq.vert_ne_root i hi_lt
    have hcj_ne_r : seq.cause j ≠ r := hvc ▸ hvi_ne_r
    obtain ⟨k, hkc, hkv⟩ := hcycle j
    have hk0 : k.1 ≠ 0 := by
      intro h0
      apply hcj_ne_r
      rw [hkc, ← hw_root]
      congr 1; exact Fin.ext h0
    rw [hvc, hkc, hkv, hvRank_w, hvRank_w]
    simp only [hk0, ↓reduceIte]
    by_cases hlast : k.1 + 1 = d
    · have hmod : (k.1 + 1) % d = 0 := by rw [hlast, Nat.mod_self]
      simp only [hmod, ↓reduceIte]
      omega
    · have hlt : k.1 + 1 < d := by omega
      have hmod : (k.1 + 1) % d = k.1 + 1 := Nat.mod_eq_of_lt hlt
      have hne0 : k.1 + 1 ≠ 0 := by omega
      simp only [hmod, hne0, ↓reduceIte]
      exact ⟨Nat.lt_succ_self _, trivial⟩
  have hcg : ContractionGraph seq cycleNodes := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      rcases Finset.mem_image.mp hA with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · intro A hA B hB hne
      rcases Finset.mem_image.mp hA with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨v₂, _, rfl⟩
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 : seq.vert i = v₁ := (Finset.mem_filter.mp hi1).2
      have h2 : seq.vert i = v₂ := (Finset.mem_filter.mp hi2).2
      exact hne (by rw [← h1, h2])
    · intro i
      exact ⟨fiber (seq.vert i),
        Finset.mem_image.mpr ⟨seq.vert i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · intro A hA i hi j hj
      rcases Finset.mem_image.mp hA with ⟨v, _, rfl⟩
      exact ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j₀, _, rfl⟩
      obtain ⟨k₀, hk₀c, hk₀v⟩ := hcycle j₀
      refine ⟨w k₀, fun A hA hadj i hi ↦ ?_⟩
      rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩
      rcases hadj with ⟨i', hi', j', hj', _, hvc⟩
      obtain ⟨k', hk'c, hk'v⟩ := hcycle j'
      have hv_eq : seq.vert j' = seq.vert j₀ := (Finset.mem_filter.mp hj').2
      have hmod_eq : (k'.1 + 1) % d = (k₀.1 + 1) % d := by
        have hweq : w ⟨(k'.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ =
            w ⟨(k₀.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
          rw [← hk'v, hv_eq, hk₀v]
        exact congrArg Fin.val (hw_inj hweq)
      have hk_eq : k' = k₀ := by
        apply Fin.ext
        by_cases h1 : k'.1 + 1 = d <;> by_cases h2 : k₀.1 + 1 = d
        · omega
        · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
        · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod_eq; omega
      have hu_eq : u = seq.vert i' := ((Finset.mem_filter.mp hi').2).symm
      rw [(Finset.mem_filter.mp hi).2, hu_eq, hvc, hk'c, hk_eq]
    · intro A hA hcyc
      have hlt : ∀ P Q,
          Relation.TransGen
            (fun X Y ↦ X ∈ cycleNodes ∧ Y ∈ cycleNodes ∧ quotAdj seq X Y) P Q →
          ∀ i ∈ P, ∀ j ∈ Q, vRank (seq.vert i) < vRank (seq.vert j) := by
        intro P Q htr
        induction htr with
        | single h =>
          rcases h with ⟨hP, hQ, ⟨i', hi', j', hj', hadj⟩⟩
          rcases Finset.mem_image.mp hP with ⟨vp, _, rfl⟩
          rcases Finset.mem_image.mp hQ with ⟨vq, _, rfl⟩
          intro i hi j hj
          have h1 : seq.vert i = seq.vert i' :=
            ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hi').2).symm
          have h2 : seq.vert j = seq.vert j' :=
            ((Finset.mem_filter.mp hj).2).trans ((Finset.mem_filter.mp hj').2).symm
          rw [h1, h2]
          exact (hedge_rank hadj).1
        | tail _ hlast ih =>
          rcases hlast with ⟨hM, hQ, ⟨i', hi', j', hj', hadj⟩⟩
          rcases Finset.mem_image.mp hM with ⟨vm, _, rfl⟩
          rcases Finset.mem_image.mp hQ with ⟨vq, _, rfl⟩
          intro i hi j hj
          have h1 := ih i hi i' hi'
          have h2 : seq.vert j = seq.vert j' :=
            ((Finset.mem_filter.mp hj).2).trans ((Finset.mem_filter.mp hj').2).symm
          rw [h2]
          exact h1.trans (hedge_rank hadj).1
      rcases Finset.mem_image.mp hA with ⟨v, hv, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      have hi : i ∈ fiber (seq.vert i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      exact lt_irrefl _ (hlt _ _ hcyc i hi i hi)
  have hout_unique : ∀ (A C₁ C₂ : cycleNodes),
      quotAdj seq A.1 C₁.1 → quotAdj seq A.1 C₂.1 → C₁ = C₂ := by
    intro A C₁ C₂ h1 h2
    rcases h1 with ⟨i₁, hi₁, j₁, hj₁, hadj₁⟩
    rcases h2 with ⟨i₂, hi₂, j₂, hj₂, hadj₂⟩
    have hv_eq : seq.vert i₁ = seq.vert i₂ := hcg.mono A.1 A.2 i₁ hi₁ i₂ hi₂
    have hc_eq : seq.cause j₁ = seq.cause j₂ := hadj₁.2.symm.trans (hv_eq.trans hadj₂.2)
    obtain ⟨k₁, hk₁c, hk₁v⟩ := hcycle j₁
    obtain ⟨k₂, hk₂c, hk₂v⟩ := hcycle j₂
    have hk_eq : k₁ = k₂ := hw_inj (hk₁c.symm.trans (hc_eq.trans hk₂c))
    have hvj_eq : seq.vert j₁ = seq.vert j₂ := by rw [hk₁v, hk₂v, hk_eq]
    apply Subtype.ext
    rcases Finset.mem_image.mp C₁.2 with ⟨v₁, _, hC₁⟩
    rcases Finset.mem_image.mp C₂.2 with ⟨v₂, _, hC₂⟩
    rw [← hC₁] at hj₁ ⊢
    rw [← hC₂] at hj₂ ⊢
    have hv1 : seq.vert j₁ = v₁ := (Finset.mem_filter.mp hj₁).2
    have hv2 : seq.vert j₂ = v₂ := (Finset.mem_filter.mp hj₂).2
    rw [← hv1, ← hv2, hvj_eq]
  have hB_le_one : ∀ A : cycleNodes, branchingFactor seq cycleNodes hcg.acyclic A ≤ 1 := by
    intro A
    induction A using (wf_revQuotAdj hcg.acyclic).induction with
    | h A ih =>
      by_cases hAs : A.1 = {seq.lastIdx}
      · have hAeq : A = ⟨{seq.lastIdx}, sink_mem_of_contractionGraph hcg⟩ := Subtype.ext hAs
        rw [hAeq, branchingFactor_sink]
      · rw [branchingFactor_ne_sink seq hcg.acyclic A hAs]
        by_cases hex : ∃ C : cycleNodes, quotAdj seq A.1 C.1
        · obtain ⟨C₀, hC₀⟩ := hex
          rw [Finset.sum_eq_single C₀]
          · simp only [hC₀, ↓reduceIte]
            exact ih C₀ hC₀
          · intro C _ hne
            have hnot : ¬ quotAdj seq A.1 C.1 := fun h ↦ hne (hout_unique A C C₀ h hC₀)
            simp only [hnot, ↓reduceIte]
          · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
        · push Not at hex
          rw [Finset.sum_eq_zero]
          · omega
          · intro C _
            simp only [hex C, ↓reduceIte]
  have hM_eq_one : maxBranchingFactor seq hcg = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun A _ ↦ hB_le_one A
    · exact one_le_maxBranchingFactor seq hcg
  have hbudget : ∀ u : V, u ≠ r →
      (∃ a : X u, a ∉ unaryDomain (cspEps (graphFactors G) θ ε) u) →
      (∑ C ∈ cycleNodes.attach.filter (fun C ↦
        (C.1 ≠ {seq.lastIdx} ∧ ∃ j ∈ C.1, seq.cause j = u) ∨
        (C.1 = {seq.lastIdx} ∧ seq.cause seq.lastIdx = u)),
        branchingFactor seq cycleNodes hcg.acyclic C) ≤ maxBranchingFactor seq hcg := by
    intro u _ _
    let Tset := cycleNodes.attach.filter (fun C ↦
      (C.1 ≠ {seq.lastIdx} ∧ ∃ j ∈ C.1, seq.cause j = u) ∨
      (C.1 = {seq.lastIdx} ∧ seq.cause seq.lastIdx = u))
    have hT_subsingleton : ∀ C₁ ∈ Tset, ∀ C₂ ∈ Tset, C₁ = C₂ := by
      intro C₁ hC₁ C₂ hC₂
      have hexj : ∀ C ∈ Tset, ∃ j ∈ C.1, seq.cause j = u := by
        intro C hC
        rcases (Finset.mem_filter.mp hC).2 with ⟨_, j, hj, hju⟩ | ⟨hCs, hlast⟩
        · exact ⟨j, hj, hju⟩
        · exact ⟨seq.lastIdx, hCs ▸ Finset.mem_singleton_self _, hlast⟩
      obtain ⟨j₁, hj₁, hju₁⟩ := hexj C₁ hC₁
      obtain ⟨j₂, hj₂, hju₂⟩ := hexj C₂ hC₂
      obtain ⟨k₁, hk₁c, hk₁v⟩ := hcycle j₁
      obtain ⟨k₂, hk₂c, hk₂v⟩ := hcycle j₂
      have hk_eq : k₁ = k₂ := hw_inj (hk₁c.symm.trans (hju₁.trans (hju₂.symm.trans hk₂c)))
      have hvj_eq : seq.vert j₁ = seq.vert j₂ := by rw [hk₁v, hk₂v, hk_eq]
      apply Subtype.ext
      rcases Finset.mem_image.mp C₁.2 with ⟨v₁, _, hC₁'⟩
      rcases Finset.mem_image.mp C₂.2 with ⟨v₂, _, hC₂'⟩
      rw [← hC₁'] at hj₁ ⊢
      rw [← hC₂'] at hj₂ ⊢
      rw [← (Finset.mem_filter.mp hj₁).2, ← (Finset.mem_filter.mp hj₂).2, hvj_eq]
    by_cases hne : Tset.Nonempty
    · obtain ⟨C₀, hC₀⟩ := hne
      rw [Finset.sum_eq_single C₀]
      · exact le_maxBranchingFactor seq hcg C₀
      · intro C hC hne'; exact (hne' (hT_subsingleton C hC C₀ hC₀)).elim
      · intro hnot; exact (hnot hC₀).elim
    · change ∑ C ∈ Tset, branchingFactor seq cycleNodes hcg.acyclic C ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Nat.zero_le _
  obtain ⟨lam, hmin, _, hge⟩ := tightening_group_branching_core hF hFG hε seq hcg hbudget
  rw [hM_eq_one, Nat.cast_one, div_one] at hge
  exact ⟨lam, hmin, hge⟩

end BranchingFactorAndTheorem4

end Papers.arxiv_2605_13392

end
