module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.LineTreewidth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Upper Bounds via Line Graph Treewidth (Section 5.1, Part 2)

This module proves Lemma 5.3, Equation (14), Theorem 5.4, and Theorem 1.6 on top of
`LineTreewidth.lean`:

* `lem_circuit_from_ltw_counterexample` and `lem_circuit_from_ltw`: counterexample at `(K_2, n = 2)`
  to `|V(H)| n^{ltw(H) + 1}` and sharp repair `(3 |V(H)| + 1) n^{ltw(H) + 1}`.
* `eq_ltw_ac`: `C̃(T_{H, n}) ≤ n^{ltw(H) + 1}` literally.
* `thm_clique_treewidth_d1_counterexample`, `thm_clique_treewidth`, `thm_clique_treewidth_closed`,
  and `thm_intro_cc_ltw`: counterexample at `d = 1`, Theorem 5.4 for all `d ≥ 2`, and Theorem 1.6
  (`η(T) < d/2 + 1`) for all `d : ℕ`.
-/

public section

namespace Papers.arxiv_2602_11975

open Finset Filter SimpleGraph Topology

/-! ### Lemma 5.3 (`lem:circuit-from-ltw`): counterexample and sharp repair -/

/-- Counterexample to the literal constant `|V(H)| · n^{ltw(H) + 1}` in Lemma 5.3
(`lem:circuit-from-ltw`, `main.tex:1413`): for `H = K_2` and `n = 2`, `|V(K_2)| = 2` and
`ltw(K_2) = 0`, so the claimed bound is `2 · 2^1 = 4`, whereas `C(T_{K_2, 2}) ≥ 6 > 4`. -/
theorem lem_circuit_from_ltw_counterexample :
    Fintype.card (Fin 2) * 2 ^ (lineTreewidthInt (FinMultigraph.completeGraph 2) + 1).toNat <
      circuitComplexity (graphTensor ℚ (FinMultigraph.completeGraph 2) 2) := by
  have hltw : lineTreewidthInt (FinMultigraph.completeGraph 2) = 0 := by
    rw [thm_line_clique_tw (by decide : 1 ≤ 2)]
    decide
  rw [hltw]
  have hiso : (FinMultigraph.matchingGraph 1).IsIso (FinMultigraph.completeGraph 2) := by
    let φ : (Fin 1 × Bool) ≃ Fin 2 :=
      { toFun := fun ⟨_, b⟩ => if b then 1 else 0
        invFun := fun i => (0, i == 1)
        left_inv := fun ⟨i, b⟩ => by fin_cases i; cases b <;> decide
        right_inv := fun i => by fin_cases i <;> decide }
    let ψ : Fin 1 ≃ {p : Fin 2 × Fin 2 // p.1 < p.2} :=
      { toFun := fun _ => ⟨(0, 1), by decide⟩
        invFun := fun _ => 0
        left_inv := fun i => by fin_cases i; rfl
        right_inv := fun ⟨⟨a, b⟩, hab⟩ => by fin_cases a <;> fin_cases b <;> simp at hab ⊢ }
    refine ⟨φ, ψ, fun e => ?_⟩
    fin_cases e; rfl
  rw [← circuitComplexity_eq_of_isEquiv (lem_graph_tensor_iso ℚ hiso 2)]
  have h6 := ex_matching_counterexample
  have h4 : Fintype.card (Fin 2) * 2 ^ (0 + 1 : ℤ).toNat = 4 := by decide
  rw [h4]
  omega

/-- Direct monomial sum-of-products bound for any graph tensor `T_{G, n}`:
`C(T_{G, n}) ≤ (|V| + 1) * n ^ |E|`. -/
private theorem circuitComplexity_graphTensor_direct {F : Type*} [CommSemiring F] {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : FinMultigraph V E) (n : ℕ) :
    circuitComplexity (graphTensor F G n) ≤ (Fintype.card V + 1) * n ^ Fintype.card E := by
  classical
  let σ := Σ x : V, G.Incident x → Fin n
  by_cases hE0 : IsEmpty (E → Fin n)
  · have h0 : (graphTensor F G n).toMvPolynomial = 0 := by
      rw [toMvPolynomial_graphTensor]
      exact Finset.sum_eq_zero fun f _ => hE0.elim f
    have hle := circuitComplexity_le_of_circuit (T := graphTensor F G n)
      (ArithCircuit.const (0 : F)) (by rw [ArithCircuit.eval_const, h0, map_zero])
    simp only [ArithCircuit.size_const] at hle
    exact hle.trans (Nat.zero_le _)
  · let eVar : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
    let eFun : (E → Fin n) ≃ Fin (Fintype.card (E → Fin n)) := Fintype.equivFin (E → Fin n)
    let n0 := Fintype.card σ
    let n1 := Fintype.card (E → Fin n)
    let C : ArithCircuit F σ :=
      { numGates := n0 + n1 + 1
        gates := fun g =>
          if h1 : g.1 < n0 then .input (eVar.symm ⟨g.1, h1⟩)
          else if h2 : g.1 < n0 + n1 then
            let f := eFun.symm ⟨g.1 - n0, by omega⟩
            .mul ((Finset.univ : Finset V).toList.map fun x =>
              (⟨(eVar ⟨x, fun e => f e.1⟩).1,
                Nat.lt_of_lt_of_le (eVar _).2 (by omega)⟩, (1 : F)))
          else
            .add ((List.finRange n1).map fun j =>
              (⟨n0 + j.1, by have := j.2; omega⟩, (1 : F)))
        output := ⟨n0 + n1, Nat.lt_succ_self _⟩ }
    have h0 : ∀ v : σ, C.evalGate ⟨(eVar v).1, by
        dsimp only [C]; have := (eVar v).2; omega⟩ = MvPolynomial.X v := by
      intro v
      have hlt : (eVar v).1 < n0 := (eVar v).2
      have hgt : C.gates ⟨(eVar v).1, by dsimp only [C]; omega⟩ = .input v := by
        simp only [C, hlt, ↓reduceDIte]
        have hfin : (⟨(eVar v).1, hlt⟩ : Fin n0) = eVar v := Fin.ext rfl
        rw [hfin, Equiv.symm_apply_apply]
      exact ArithCircuit.evalGate_input C _ hgt
    have h1 : ∀ f : E → Fin n,
        C.evalGate ⟨n0 + (eFun f).1, by dsimp only [C]; have := (eFun f).2; omega⟩ =
          ∏ x : V, MvPolynomial.X (⟨x, fun e => f e.1⟩ : σ) := by
      intro f
      have ha : ¬ n0 + (eFun f).1 < n0 := by omega
      have hb : n0 + (eFun f).1 < n0 + n1 := Nat.add_lt_add_left (eFun f).2 n0
      have hgt : C.gates ⟨n0 + (eFun f).1, by dsimp only [C]; omega⟩ =
          .mul ((Finset.univ : Finset V).toList.map fun x =>
            (⟨(eVar ⟨x, fun e => f e.1⟩).1,
              Nat.lt_of_lt_of_le (eVar _).2 (by dsimp only [C]; omega)⟩, (1 : F))) := by
        simp only [C, ha, hb, ↓reduceDIte]
        have hfin : (⟨n0 + (eFun f).1 - n0, by omega⟩ : Fin n1) = eFun f :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [hfin, Equiv.symm_apply_apply]
      rw [ArithCircuit.evalGate_mul C _ hgt, List.map_map]
      have htoList : ∀ g : V → MvPolynomial σ F,
          ((Finset.univ : Finset V).toList.map g).prod = ∏ x : V, g x := fun g => by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
      dsimp only [Function.comp_def]
      rw [htoList]
      refine Finset.prod_congr rfl fun x _ => by rw [map_one, one_mul]; exact h0 _
    have hCe : C.eval = (graphTensor F G n).toMvPolynomial := by
      have ha : ¬ n0 + n1 < n0 := by omega
      have hb : ¬ n0 + n1 < n0 + n1 := Nat.lt_irrefl _
      have hgt : C.gates C.output =
          .add ((List.finRange n1).map fun j =>
            (⟨n0 + j.1, by dsimp only [C]; have := j.2; omega⟩, (1 : F))) := by
        simp only [C, ha, hb, ↓reduceDIte]
      change C.evalGate C.output = _
      rw [ArithCircuit.evalGate_add C C.output hgt, List.map_map, toMvPolynomial_graphTensor]
      dsimp only [Function.comp_def]
      rw [← Fin.sum_univ_def]
      refine (Fintype.sum_equiv eFun _ _ fun f => ?_).symm
      rw [map_one, one_mul]
      exact (h1 f).symm
    have hCsz : C.size = (Fintype.card V + 1) * n ^ Fintype.card E := by
      simp only [ArithCircuit.size_eq_sum]
      change ∑ g : Fin (n0 + n1 + 1), (C.gates g).wireCount = _
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
      have hs0 : (∑ g : Fin n0, (C.gates ((Fin.castAdd n1 g).castSucc)).wireCount) = 0 :=
        Finset.sum_eq_zero fun g _ => by simp [C, g.2]
      have hs1 : (∑ g : Fin n1, (C.gates ((Fin.natAdd n0 g).castSucc)).wireCount) =
          n1 * Fintype.card V := by
        have ht : ∀ g : Fin n1,
            (C.gates ((Fin.natAdd n0 g).castSucc)).wireCount = Fintype.card V := fun g => by
          have ha : ¬ n0 + g.1 < n0 := by omega
          have hb : n0 + g.1 < n0 + n1 := Nat.add_lt_add_left g.2 n0
          simp [C, ha, hb]
        simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hs2 : (C.gates (Fin.last (n0 + n1))).wireCount = n1 := by
        have ha : ¬ n0 + n1 < n0 := by omega
        simp [C, ha]
      rw [hs0, hs1, hs2, zero_add]
      have hn1 : n1 = n ^ Fintype.card E := by simp [n1]
      rw [hn1]; ring
    exact (circuitComplexity_le_of_circuit C hCe).trans_eq hCsz

/-- Inductive tree-contraction core for `lem_circuit_from_ltw`: given a rooted tree decomposition
`R` of `H.lineGraph` on `Fin (N + 1)` of width `≤ w` and a vertex assignment
`assign : V → Fin (N + 1)` covering every vertex's incident star,
`C(T_{H, n}) ≤ (3 * |V| + 1) * n ^ (w + 1)`. -/
private theorem circuitComplexity_graphTensor_of_rooted {F : Type*} [CommSemiring F] (w n : ℕ)
    (hn : 1 ≤ n) :
    ∀ (N : ℕ) {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (H : FinMultigraph V E) (R : H.lineGraph.RootedTreeDecomposition N)
      (_hRw : R.width ≤ w)
      (assign : V → Fin (N + 1))
      (_hassign : ∀ (v : V) (e : E), (H.u e = v ∨ H.v e = v) → e ∈ R.bag (assign v)),
      circuitComplexity (graphTensor F H n) ≤ (3 * Fintype.card V + 1) * n ^ (w + 1) := by
  intro N
  induction N with
  | zero =>
    intro V E _ _ _ _ H R hRw assign hassign
    have hEcard : Fintype.card E ≤ w + 1 := by
      have hsub : (Finset.univ : Finset E) ⊆ R.bag 0 := fun e _ => by
        have := hassign (H.u e) e (Or.inl rfl)
        rwa [Fin.eq_zero (assign (H.u e))] at this
      exact (Finset.card_le_card hsub).trans ((R.card_bag_le 0).trans (Nat.add_le_add_right hRw 1))
    calc circuitComplexity (graphTensor F H n)
        ≤ (Fintype.card V + 1) * n ^ Fintype.card E := circuitComplexity_graphTensor_direct H n
      _ ≤ (3 * Fintype.card V + 1) * n ^ (w + 1) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hn hEcard)
  | succ N ih =>
    intro V E _ _ _ _ H R hRw assign hassign
    classical
    let ell : Fin (N + 2) := Fin.last (N + 1)
    let p_ell : Fin (N + 2) := R.parent ell
    have hp_lt : p_ell.1 < N + 1 :=
      R.parent_lt ell (Fin.ne_of_val_ne (by simp [ell]))
    let pFin : Fin (N + 1) := ⟨p_ell.1, hp_lt⟩
    have hmem_p_of_lt : ∀ (e : E) (i : Fin (N + 2)),
        e ∈ R.bag ell → e ∈ R.bag i → i.1 < N + 1 → e ∈ R.bag p_ell := by
      intro e i hell hi hilt
      by_contra hnotp
      have htop_ell : ell = R.top e := R.isTop_iff.mp (R.isTop_iff_mem.mpr ⟨hell, Or.inr hnotp⟩)
      have hle := R.top_le_of_mem hi
      rw [← htop_ell] at hle
      have : N + 1 ≤ i.1 := hle
      omega
    let U : Finset V := Finset.univ.filter fun v : V => assign v = ell
    by_cases hU2 : 2 ≤ U.card
    · have hinc_le : (Finset.univ.filter fun e : E => H.u e ∈ U ∨ H.v e ∈ U).card ≤ w + 1 := by
        have hsub : (Finset.univ.filter fun e : E => H.u e ∈ U ∨ H.v e ∈ U) ⊆ R.bag ell := by
          intro e he
          rcases (Finset.mem_filter.mp he).2 with hu | hv
          · have h1 := (Finset.mem_filter.mp hu).2
            rw [← h1]; exact hassign (H.u e) e (Or.inl rfl)
          · have h1 := (Finset.mem_filter.mp hv).2
            rw [← h1]; exact hassign (H.v e) e (Or.inr rfl)
        exact (Finset.card_le_card hsub).trans
          ((R.card_bag_le ell).trans (Nat.add_le_add_right hRw 1))
      have hcon := lem_contraction F H U n
      let Hc := H.contract U
      let Ec := {e : E // ¬ (H.u e ∈ U ∧ H.v e ∈ U)}
      let assign' : Option {x : V // x ∉ U} → Fin (N + 1) := fun o =>
        match o with
        | none => pFin
        | some x => ⟨(assign x.1).1, by
            have hne : assign x.1 ≠ ell :=
              fun h => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hlt := (assign x.1).2
            have : (assign x.1).1 ≠ N + 1 := fun h => hne (Fin.ext h)
            omega⟩
      let bag' : Fin (N + 1) → Finset Ec := fun i =>
        Finset.univ.filter fun e : Ec => e.1 ∈ R.bag i.castSucc
      have hassign' : ∀ (y : Option {x : V // x ∉ U}) (e : Ec),
          (Hc.u e = y ∨ Hc.v e = y) → e ∈ bag' (assign' y) := by
        intro y e hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
        cases y with
        | none =>
          have h1 : (H.u e.1 ∈ U ∧ H.v e.1 ∉ U) ∨ (H.v e.1 ∈ U ∧ H.u e.1 ∉ U) := by
            have hnotboth := e.2
            simp only [Hc, FinMultigraph.contract_u, FinMultigraph.contract_v] at hy
            rcases hy with hu | hv
            · by_cases hU : H.u e.1 ∈ U
              · exact Or.inl ⟨hU, fun hV => hnotboth ⟨hU, hV⟩⟩
              · simp [hU] at hu
            · by_cases hV : H.v e.1 ∈ U
              · exact Or.inr ⟨hV, fun hU => hnotboth ⟨hU, hV⟩⟩
              · simp [hV] at hv
          have hp_cast : pFin.castSucc = p_ell := Fin.ext rfl
          rw [hp_cast]
          rcases h1 with ⟨huU, hvNot⟩ | ⟨hvU, huNot⟩
          · have he_ell : e.1 ∈ R.bag ell := by
              rw [← (Finset.mem_filter.mp huU).2]; exact hassign (H.u e.1) e.1 (Or.inl rfl)
            have hne : assign (H.v e.1) ≠ ell := fun h =>
              hvNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hlt : (assign (H.v e.1)).1 < N + 1 := by
              have := (assign (H.v e.1)).2
              have : (assign (H.v e.1)).1 ≠ N + 1 := fun h => hne (Fin.ext h)
              omega
            exact hmem_p_of_lt e.1 (assign (H.v e.1)) he_ell
              (hassign (H.v e.1) e.1 (Or.inr rfl)) hlt
          · have he_ell : e.1 ∈ R.bag ell := by
              rw [← (Finset.mem_filter.mp hvU).2]; exact hassign (H.v e.1) e.1 (Or.inr rfl)
            have hne : assign (H.u e.1) ≠ ell := fun h =>
              huNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hlt : (assign (H.u e.1)).1 < N + 1 := by
              have := (assign (H.u e.1)).2
              have : (assign (H.u e.1)).1 ≠ N + 1 := fun h => hne (Fin.ext h)
              omega
            exact hmem_p_of_lt e.1 (assign (H.u e.1)) he_ell
              (hassign (H.u e.1) e.1 (Or.inl rfl)) hlt
        | some x =>
          have hinc : H.u e.1 = x.1 ∨ H.v e.1 = x.1 := by
            simp only [Hc, FinMultigraph.contract_u, FinMultigraph.contract_v] at hy
            rcases hy with hu | hv
            · by_cases hU : H.u e.1 ∈ U
              · simp [hU] at hu
              · simp only [hU, ↓reduceDIte, Option.some.injEq] at hu
                exact Or.inl (congrArg Subtype.val hu)
            · by_cases hV : H.v e.1 ∈ U
              · simp [hV] at hv
              · simp only [hV, ↓reduceDIte, Option.some.injEq] at hv
                exact Or.inr (congrArg Subtype.val hv)
          have hcast : (assign' (some x)).castSucc = assign x.1 := Fin.ext rfl
          rw [hcast]
          exact hassign x.1 e.1 hinc
      let R' : Hc.lineGraph.RootedTreeDecomposition N :=
        { parent := fun i => ⟨(R.parent i.castSucc).1, by
            have hle : (R.parent i.castSucc).1 ≤ i.1 := R.parent_le i.castSucc
            have := i.2; omega⟩
          parent_zero := Fin.ext (congrArg (Fin.val (n := N + 2)) R.parent_zero)
          parent_lt := fun i hi => by
            have hne : i.castSucc ≠ 0 := fun h => by
              have hv : i.1 = 0 := congrArg (Fin.val (n := N + 2)) h
              exact hi (Fin.ext hv)
            exact R.parent_lt i.castSucc hne
          bag := bag'
          exists_mem_bag := fun e => ⟨assign' (Hc.u e), hassign' (Hc.u e) e (Or.inl rfl)⟩
          exists_adj_mem_bag := fun e₁ e₂ ⟨_, h⟩ => by
            rcases h with h | h | h | h
            · exact ⟨assign' (Hc.u e₁), hassign' _ e₁ (Or.inl rfl),
                hassign' _ e₂ (Or.inl h.symm)⟩
            · exact ⟨assign' (Hc.u e₁), hassign' _ e₁ (Or.inl rfl),
                hassign' _ e₂ (Or.inr h.symm)⟩
            · exact ⟨assign' (Hc.v e₁), hassign' _ e₁ (Or.inr rfl),
                hassign' _ e₂ (Or.inl h.symm)⟩
            · exact ⟨assign' (Hc.v e₁), hassign' _ e₁ (Or.inr rfl),
                hassign' _ e₂ (Or.inr h.symm)⟩
          top_unique := fun e i j hi hit hj hjt => by
            simp only [bag', Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
            have hpar : ∀ a : Fin (N + 1),
                (⟨(R.parent a.castSucc).1, by
                  have hle : (R.parent a.castSucc).1 ≤ a.1 := R.parent_le a.castSucc
                  have := a.2; omega⟩ : Fin (N + 1)).castSucc =
                  R.parent a.castSucc := fun _ => Fin.ext rfl
            have hit' : i.castSucc = 0 ∨ e.1 ∉ R.bag (R.parent i.castSucc) := by
              rcases hit with rfl | hnot
              · exact Or.inl rfl
              · exact Or.inr fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rwa [hpar i]⟩)
            have hjt' : j.castSucc = 0 ∨ e.1 ∉ R.bag (R.parent j.castSucc) := by
              rcases hjt with rfl | hnot
              · exact Or.inl rfl
              · exact Or.inr fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  rwa [hpar j]⟩)
            have hv : i.1 = j.1 :=
              congrArg (Fin.val (n := N + 2))
                (R.top_unique e.1 i.castSucc j.castSucc hi hit' hj hjt')
            exact Fin.ext hv }
      have hRw' : R'.width ≤ w := by
        rw [RootedTreeDecomposition.width_le_iff]
        intro i
        have hinj : (bag' i).card ≤ (R.bag i.castSucc).card :=
          Finset.card_le_card_of_injOn Subtype.val
            (fun e he => (Finset.mem_filter.mp he).2) (fun _ _ _ _ h => Subtype.ext h)
        exact hinj.trans ((R.card_bag_le i.castSucc).trans (Nat.add_le_add_right hRw 1))
      have hih := ih Hc R' hRw' assign' hassign'
      have hVc : Fintype.card (Option {x : V // x ∉ U}) + U.card = Fintype.card V + 1 := by
        rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
        have hle := Finset.card_le_univ U
        omega
      have hpow_le : n ^ (Finset.univ.filter fun e : E => H.u e ∈ U ∨ H.v e ∈ U).card ≤
          n ^ (w + 1) := Nat.pow_le_pow_right hn hinc_le
      have hstep : (3 * Fintype.card (Option {x : V // x ∉ U}) + 1) + (U.card + 1) ≤
          3 * Fintype.card V + 1 := by omega
      calc circuitComplexity (graphTensor F H n)
          ≤ circuitComplexity (graphTensor F Hc n) +
              (U.card + 1) * n ^ (Finset.univ.filter fun e : E => H.u e ∈ U ∨ H.v e ∈ U).card :=
                hcon
        _ ≤ (3 * Fintype.card (Option {x : V // x ∉ U}) + 1) * n ^ (w + 1) +
              (U.card + 1) * n ^ (w + 1) :=
            Nat.add_le_add hih (Nat.mul_le_mul_left _ hpow_le)
        _ = ((3 * Fintype.card (Option {x : V // x ∉ U}) + 1) + (U.card + 1)) * n ^ (w + 1) := by
            ring
        _ ≤ (3 * Fintype.card V + 1) * n ^ (w + 1) := Nat.mul_le_mul_right _ hstep
    · let assign' : V → Fin (N + 1) := fun v =>
        if hv : assign v = ell then pFin
        else ⟨(assign v).1, by
          have := (assign v).2
          have : (assign v).1 ≠ N + 1 := fun h => hv (Fin.ext h)
          omega⟩
      have hassign' : ∀ (v : V) (e : E), (H.u e = v ∨ H.v e = v) →
          e ∈ R.bag (assign' v).castSucc := by
        intro v e hinc
        by_cases hv : assign v = ell
        · simp only [assign', hv, ↓reduceDIte]
          have hp_cast : pFin.castSucc = p_ell := Fin.ext rfl
          rw [hp_cast]
          let w := if H.u e = v then H.v e else H.u e
          have hne_wv : w ≠ v := by
            dsimp only [w]; split_ifs with hu
            · exact fun h => H.loopless e (hu.trans h.symm)
            · rcases hinc with h1 | h2
              · exact absurd h1 hu
              · exact fun h => H.loopless e (h.trans h2.symm)
          have hw_inc : H.u e = w ∨ H.v e = w := by
            dsimp only [w]; split_ifs <;> simp
          have hw_ne_ell : assign w ≠ ell := by
            intro hw_ell
            have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
            have hwU : w ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_ell⟩
            have h2 : 2 ≤ U.card := by
              have hpair : ({v, w} : Finset V) ⊆ U :=
                Finset.insert_subset_iff.mpr ⟨hvU, Finset.singleton_subset_iff.mpr hwU⟩
              have hcard := Finset.card_le_card hpair
              rw [Finset.card_pair hne_wv.symm] at hcard
              exact hcard
            exact hU2 h2
          have hw_lt : (assign w).1 < N + 1 := by
            have := (assign w).2
            have : (assign w).1 ≠ N + 1 := fun h => hw_ne_ell (Fin.ext h)
            omega
          exact hmem_p_of_lt e (assign w) (hv ▸ hassign v e hinc) (hassign w e hw_inc) hw_lt
        · simp only [assign', hv, ↓reduceDIte]
          have hcast : (⟨(assign v).1, by
              have := (assign v).2; have : (assign v).1 ≠ N + 1 := fun h => hv (Fin.ext h)
              omega⟩ : Fin (N + 1)).castSucc = assign v := Fin.ext rfl
          rw [hcast]
          exact hassign v e hinc
      let R' : H.lineGraph.RootedTreeDecomposition N :=
        { parent := fun i => ⟨(R.parent i.castSucc).1, by
            have hle : (R.parent i.castSucc).1 ≤ i.1 := R.parent_le i.castSucc
            have := i.2; omega⟩
          parent_zero := Fin.ext (congrArg (Fin.val (n := N + 2)) R.parent_zero)
          parent_lt := fun i hi => by
            have hne : i.castSucc ≠ 0 := fun h => by
              have hv : i.1 = 0 := congrArg (Fin.val (n := N + 2)) h
              exact hi (Fin.ext hv)
            exact R.parent_lt i.castSucc hne
          bag := fun i => R.bag i.castSucc
          exists_mem_bag := fun e => ⟨assign' (H.u e), hassign' (H.u e) e (Or.inl rfl)⟩
          exists_adj_mem_bag := fun e₁ e₂ ⟨_, h⟩ => by
            rcases h with h | h | h | h
            · exact ⟨assign' (H.u e₁), hassign' _ e₁ (Or.inl rfl), hassign' _ e₂ (Or.inl h.symm)⟩
            · exact ⟨assign' (H.u e₁), hassign' _ e₁ (Or.inl rfl), hassign' _ e₂ (Or.inr h.symm)⟩
            · exact ⟨assign' (H.v e₁), hassign' _ e₁ (Or.inr rfl), hassign' _ e₂ (Or.inl h.symm)⟩
            · exact ⟨assign' (H.v e₁), hassign' _ e₁ (Or.inr rfl), hassign' _ e₂ (Or.inr h.symm)⟩
          top_unique := fun e i j hi hit hj hjt => by
            have hpar : ∀ a : Fin (N + 1),
                (⟨(R.parent a.castSucc).1, by
                  have hle : (R.parent a.castSucc).1 ≤ a.1 := R.parent_le a.castSucc
                  have := a.2; omega⟩ : Fin (N + 1)).castSucc =
                  R.parent a.castSucc := fun _ => Fin.ext rfl
            have hit' : i.castSucc = 0 ∨ e ∉ R.bag (R.parent i.castSucc) :=
              hit.imp (fun h => by rw [h]; rfl) (fun h => by rwa [hpar i] at h)
            have hjt' : j.castSucc = 0 ∨ e ∉ R.bag (R.parent j.castSucc) :=
              hjt.imp (fun h => by rw [h]; rfl) (fun h => by rwa [hpar j] at h)
            have hv : i.1 = j.1 :=
              congrArg (Fin.val (n := N + 2))
                (R.top_unique e i.castSucc j.castSucc hi hit' hj hjt')
            exact Fin.ext hv }
      have hRw' : R'.width ≤ w := by
        rw [RootedTreeDecomposition.width_le_iff]
        intro i
        exact (R.card_bag_le i.castSucc).trans (Nat.add_le_add_right hRw 1)
      exact ih H R' hRw' assign' hassign'

/-- Sharp repaired Lemma 5.3 (`lem:circuit-from-ltw`, `main.tex:1412-1441`): for every finite
loopless multigraph `H` and every `n : ℕ`,
`C(T_{H, n}) ≤ (3 |V(H)| + 1) · n^{ltw(H) + 1}`. -/
theorem lem_circuit_from_ltw (F : Type*) [CommSemiring F] {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : FinMultigraph V E) (n : ℕ) :
    circuitComplexity (graphTensor F H n) ≤
      (3 * Fintype.card V + 1) * n ^ (lineTreewidthInt H + 1).toNat := by
  classical
  by_cases hE : IsEmpty E
  · have hltw : (lineTreewidthInt H + 1).toNat = 0 := by
      simp [lineTreewidthInt_eq, treewidthInt_eq, hE]
    have hEcard : Fintype.card E = 0 := Fintype.card_eq_zero
    rw [hltw, pow_zero, mul_one]
    have hdir := circuitComplexity_graphTensor_direct (F := F) H n
    rw [hEcard, pow_zero, mul_one] at hdir
    omega
  · have : Nonempty E := not_isEmpty_iff.mp hE
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hEmpty : IsEmpty (E → Fin 0) := ⟨fun f => Fin.elim0 (f (Classical.arbitrary E))⟩
      have h0 : (graphTensor F H 0).toMvPolynomial = 0 := by
        rw [toMvPolynomial_graphTensor]
        exact Finset.sum_eq_zero fun f _ => hEmpty.elim f
      have hle := circuitComplexity_le_of_circuit (T := graphTensor F H 0)
        (ArithCircuit.const (0 : F)) (by rw [ArithCircuit.eval_const, h0, map_zero])
      simp only [ArithCircuit.size_const] at hle
      exact hle.trans (Nat.zero_le _)
    · have hltw : (lineTreewidthInt H + 1).toNat = H.lineGraph.treewidth + 1 := by
        simp [lineTreewidthInt_eq, treewidthInt_eq]
      rw [hltw]
      obtain ⟨N, R, hRw⟩ :=
        (SimpleGraph.treewidth_le_iff_exists_rooted (G := H.lineGraph)).mp le_rfl
      have hbagV : ∀ v : V, ∃ t : Fin (N + 1),
          (Finset.univ.filter fun e : E => H.u e = v ∨ H.v e = v) ⊆ R.bag t := fun v =>
        R.exists_subset_bag_of_isClique (incident_isClique_lineGraph H v)
      choose assign hassign_sub using hbagV
      refine circuitComplexity_graphTensor_of_rooted H.lineGraph.treewidth n hn N H R hRw assign ?_
      intro v e hinc
      exact hassign_sub v (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hinc⟩)

/-- Equation (14) (`eq:ltw-ac`, `main.tex:1444-1446`): for every finite loopless multigraph `H` and
`n ≥ 1`, `C̃(T_{H, n}) ≤ n^{ltw(H) + 1}` literally. -/
theorem eq_ltw_ac (F : Type*) [CommSemiring F] {V E : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (H : FinMultigraph V E) {n : ℕ} (hn : 1 ≤ n) :
    asympCircuit (graphTensor F H n) ≤ (n : ℝ) ^ ((lineTreewidthInt H + 1).toNat) := by
  let M : ℝ := (n : ℝ) ^ ((lineTreewidthInt H + 1).toNat)
  have hM0 : 0 ≤ M := by positivity
  refine limsup_rpow_inv_le_of_linear_mul_pow (C := 0) (D := (3 * Fintype.card V + 1 : ℝ)) (M := M)
    (fun _ => Nat.cast_nonneg _) hM0 fun k hk => ?_
  rw [zero_mul, zero_add]
  have hEq := circuitComplexity_eq_of_isEquiv (graphTensor_kronPow_isEquiv F H n k)
  rw [hEq]
  have hbd := lem_circuit_from_ltw F H (n ^ k)
  have hpow : (n ^ k) ^ (lineTreewidthInt H + 1).toNat =
      (n ^ (lineTreewidthInt H + 1).toNat) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
  rw [hpow] at hbd
  have hreal : (circuitComplexity (graphTensor F H (n ^ k)) : ℝ) ≤
      (3 * (Fintype.card V : ℝ) + 1) * ((n : ℝ) ^ (lineTreewidthInt H + 1).toNat) ^ k := by
    exact_mod_cast hbd
  simpa [M] using hreal

/-! ### Theorem 5.4 (`thm:clique-treewidth`) and Theorem 1.6 (`thm:intro-cc-ltw`) -/

/-- Counterexample to Theorem 5.4 (`thm:clique-treewidth`, `main.tex:1449-1455`) at `d = 1`:
for `T = (1, 1) ∈ (ℚ^2)^{⊗ 1}`, `η(T) ≥ 1 > 0 = 1/2 + 1 - (7 + (-1)^1) / (4 · 1)`. -/
theorem thm_clique_treewidth_d1_counterexample :
    ∃ T : UniformTensor ℚ 1 2,
      (1 : ℝ) / 2 + 1 - (7 + (-1 : ℝ) ^ (1 : ℕ)) / (4 * (1 : ℝ)) < circuitExponent T := by
  let T : UniformTensor ℚ 1 2 := fun _ => 1
  refine ⟨T, ?_⟩
  have hrhs : (1 : ℝ) / 2 + 1 - (7 + (-1 : ℝ) ^ (1 : ℕ)) / (4 * (1 : ℝ)) = 0 := by norm_num
  rw [hrhs]
  have hcc_lb : ∀ k : ℕ, 1 ≤ k → 2 ^ k ≤ circuitComplexity (T.kronPow k) := by
    intro k hk
    let S : Finset (Σ _ : Fin 1, Fin k → Fin 2) := Finset.univ
    have hScard : S.card = 2 ^ k := by simp [S]
    have hS2 : 2 ≤ S.card := by
      rw [hScard]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hEss : ∀ v ∈ S, IsEssentialVar (T.kronPow k).toMvPolynomial v := by
      intro ⟨i, a⟩ _
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      let u : ∀ _ : Fin 1, Fin k → Fin 2 := fun _ => a
      have hnz : (T.kronPow k) u ≠ 0 := by simp [Tensor.kronPow_apply, T]
      exact isEssentialVar_of_tensor_ne_zero hnz 0
    rw [← hScard]
    exact card_le_polyCircuitComplexity_of_essential S hS2 hEss
  have hne : {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (2 : ℝ) ^ (β * (k : ℝ))}.Nonempty := by
    refine ⟨1, zero_le_one, 1, fun k _ => ?_⟩
    rw [one_mul, one_mul, Real.rpow_natCast]
    have hdir : circuitComplexity (T.kronPow k) ≤ 2 ^ k := by
      let e := Fintype.equivFin (Fin k → Fin 2)
      let N := Fintype.card (Fin k → Fin 2)
      let C : ArithCircuit ℚ (Σ _ : Fin 1, Fin k → Fin 2) :=
        { numGates := N + 1
          gates := fun g =>
            if h : g.1 < N then .input ⟨0, e.symm ⟨g.1, h⟩⟩
            else .add ((List.finRange N).map fun j => (⟨j.1, by omega⟩, (1 : ℚ)))
          output := ⟨N, Nat.lt_succ_self N⟩ }
      have hCe : C.eval = (T.kronPow k).toMvPolynomial := by
        have hgt : C.gates C.output =
            .add ((List.finRange N).map fun j => (⟨j.1, by dsimp only [C]; omega⟩, (1 : ℚ))) := by
          simp [C]
        change C.evalGate C.output = _
        rw [ArithCircuit.evalGate_add C C.output hgt, List.map_map, Tensor.toMvPolynomial_eq_sum]
        dsimp only [Function.comp_def]
        rw [← Fin.sum_univ_def]
        let eU : (Fin 1 → Fin k → Fin 2) ≃ (Fin k → Fin 2) := Equiv.funUnique (Fin 1) _
        symm
        refine Fintype.sum_equiv (eU.trans e) _ _ fun u => ?_
        have hTu : (T.kronPow k) u = 1 := by simp [Tensor.kronPow_apply, T]
        rw [hTu, map_one, one_mul, Fin.prod_univ_one, one_mul]
        have hlt : ((eU.trans e) u).1 < N := ((eU.trans e) u).2
        have hgi : C.gates ⟨((eU.trans e) u).1, Nat.lt_succ_of_lt hlt⟩ = .input ⟨0, u 0⟩ := by
          simp only [C, hlt, ↓reduceDIte]
          have hfin : (⟨((eU.trans e) u).1, hlt⟩ : Fin N) = e (eU u) := Fin.ext rfl
          rw [hfin, Equiv.symm_apply_apply]; rfl
        rw [ArithCircuit.evalGate_input C _ hgi]
      have hCsz : C.size = 2 ^ k := by
        simp only [ArithCircuit.size_eq_sum]
        change ∑ g : Fin (N + 1), (C.gates g).wireCount = _
        rw [Fin.sum_univ_castSucc]
        have hs0 : (∑ g : Fin N, (C.gates g.castSucc).wireCount) = 0 :=
          Finset.sum_eq_zero fun g _ => by simp [C, g.2]
        have hs1 : (C.gates (Fin.last N)).wireCount = N := by simp [C]
        rw [hs0, hs1, zero_add]
        simp [N]
      exact (circuitComplexity_le_of_circuit C hCe).trans_eq hCsz
    exact_mod_cast hdir
  have h1le : (1 : ℝ) ≤ circuitExponent T := by
    simp only [circuitExponent_eq_sInf]
    refine le_csInf hne fun β hβ => ?_
    rcases hβ with ⟨_, C, hC⟩
    by_contra hlt
    push Not at hlt
    have hδ : 0 < 1 - β := by linarith
    have htend : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (1 - β)) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) hδ)
    obtain ⟨k, hk1, hbig⟩ :=
      ((Filter.eventually_ge_atTop 1).and (htend.eventually_gt_atTop C)).exists
    have h1 : (2 : ℝ) ^ k ≤ C * (2 : ℝ) ^ (β * (k : ℝ)) := by
      have := hcc_lb k hk1
      calc (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (circuitComplexity (T.kronPow k) : ℝ) := by exact_mod_cast this
        _ ≤ C * (2 : ℝ) ^ (β * (k : ℝ)) := hC k hk1
    have h2 : ((2 : ℝ) ^ (1 - β)) ^ k * (2 : ℝ) ^ (β * (k : ℝ)) = (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity), ← add_mul, sub_add_cancel, one_mul, Real.rpow_natCast]
    have h3 : C * (2 : ℝ) ^ (β * (k : ℝ)) < ((2 : ℝ) ^ (1 - β)) ^ k * (2 : ℝ) ^ (β * (k : ℝ)) :=
      mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos (by positivity) _)
    linarith
  linarith

/-- Scaling a polynomial by a field scalar adds at most `1` wire to its circuit complexity. -/
private theorem polyCircuitComplexity_C_mul_le {F σ : Type*} [CommSemiring F]
    (c : F) (P : MvPolynomial σ F) :
    polyCircuitComplexity (MvPolynomial.C c * P) ≤ polyCircuitComplexity P + 1 := by
  obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit P
  let C' := C.appendGate (.add [(C.output, c)])
  have hC'_eval : C'.eval = MvPolynomial.C c * P := by
    have hg : C'.gates C'.output = .add [(C.output, c)] := by
      change (if h : C.numGates < C.numGates then C.gates ⟨C.numGates, h⟩
        else (ArithGate.add [(C.output, c)]).cast rfl) = _
      rw [dite_eq_right_iff.mpr fun h => absurd h (Nat.lt_irrefl _)]
      rfl
    rw [ArithCircuit.eval_eq_evalGate, ArithCircuit.evalGate_add C' C'.output hg]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [ArithCircuit.evalGate_appendGate_lt C _ C.output, ← ArithCircuit.eval_eq_evalGate, hCe]
  have hC'_sz : C'.size = C.size + 1 := by
    rw [ArithCircuit.size_appendGate]; simp
  calc polyCircuitComplexity (MvPolynomial.C c * P)
      ≤ C'.size := Nat.sInf_le ⟨C', hC'_eval, rfl⟩
    _ = C.size + 1 := hC'_sz
    _ = polyCircuitComplexity P + 1 := by rw [hCs]

/-- Over a field `F`, for any nonzero `d`-mode tensor `T` and `k ≤ K`,
`C(T^{⊗ k}) ≤ C(T^{⊗ K}) + 1` (by fixing the extra `K - k` copies to a nonzero entry `idx₀` and
rescaling the output by `(T idx₀)⁻¹ ^ (K - k)`). -/
private theorem circuitComplexity_kronPow_mono_of_ne_zero {F : Type*} [Field F] {d n : ℕ}
    {T : UniformTensor F d n} (hT : ∃ idx₀, T idx₀ ≠ 0) {k K : ℕ} (hk : k ≤ K) :
    circuitComplexity (T.kronPow k) ≤ circuitComplexity (T.kronPow K) + 1 := by
  classical
  rcases hT with ⟨idx₀, hidx₀⟩
  let σ : SimpleSub F (fun _ : Fin d => Fin k → Fin n) (fun _ : Fin d => Fin K → Fin n) :=
    fun ⟨i, f⟩ =>
      if h : ∀ t : Fin K, k ≤ t.1 → f t = idx₀ i then
        Sum.inr ⟨i, fun t => f ⟨t.1, lt_of_lt_of_le t.2 hk⟩⟩
      else Sum.inl (0 : F)
  have heval :
      applySimpleSub σ (T.kronPow K).toMvPolynomial =
        MvPolynomial.C ((T idx₀) ^ (K - k)) * (T.kronPow k).toMvPolynomial := by
    rw [applySimpleSub_eq_eval₂, Tensor.toMvPolynomial_eq_sum, Tensor.toMvPolynomial_eq_sum,
      MvPolynomial.eval₂_sum,
      Finset.mul_sum]
    let good : Finset (∀ _ : Fin d, Fin K → Fin n) :=
      Finset.univ.filter fun u => ∀ (i : Fin d) (t : Fin K), k ≤ t.1 → u i t = idx₀ i
    rw [← Finset.sum_subset (Finset.subset_univ good)]
    · refine Finset.sum_bij (fun u _ => fun i (t : Fin k) => u i ⟨t.1, lt_of_lt_of_le t.2 hk⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro u₁ hu₁ u₂ hu₂ heq
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        funext i t
        by_cases ht : t.1 < k
        · exact congrFun (congrFun heq i) ⟨t.1, ht⟩
        · exact (h1 i t (by omega)).trans (h2 i t (by omega)).symm
      · intro v _
        refine ⟨fun i t => if ht : t.1 < k then v i ⟨t.1, ht⟩ else idx₀ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i t ht => by
            have hnot : ¬ t.1 < k := by omega
            simp [hnot]⟩, ?_⟩
        funext i t; simp [t.2]
      · intro u hu
        have hgu := (Finset.mem_filter.mp hu).2
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod, ← mul_assoc,
          ← map_mul]
        congr 1
        · congr 1
          simp only [Tensor.kronPow_apply]
          let S_lo : Finset (Fin K) := Finset.univ.filter fun t : Fin K => t.1 < k
          rw [← Finset.prod_mul_prod_compl S_lo]
          rw [mul_comm]
          congr 1
          · have hcard : S_loᶜ.card = K - k := by
              have hlo : S_lo.card = k := by
                rw [← Fintype.card_fin k]
                refine Finset.card_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
                  (fun t _ => ⟨⟨t.1, lt_of_lt_of_le t.2 hk⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, Fin.ext rfl⟩)
              have := Finset.card_compl S_lo
              rw [Fintype.card_fin] at this
              omega
            calc ∏ t ∈ S_loᶜ, T (fun i => u i t)
                = ∏ _t ∈ S_loᶜ, T idx₀ := by
                  refine Finset.prod_congr rfl fun t ht => ?_
                  have hge : k ≤ t.1 := by
                    have := Finset.mem_compl.mp ht
                    simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at this
                    omega
                  congr 1; funext i; exact hgu i t hge
              _ = (T idx₀) ^ (K - k) := by rw [Finset.prod_const, hcard]
          · refine (Finset.prod_bij (fun (t : Fin k) _ => (⟨t.1, lt_of_lt_of_le t.2 hk⟩ : Fin K))
              (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
              (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := K)) h))
              (fun t ht => ⟨⟨t.1, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)).symm
        · refine Finset.prod_congr rfl fun i _ => ?_
          rw [MvPolynomial.eval₂_X]
          dsimp only [σ]
          split_ifs with h
          · rfl
          · exact absurd (hgu i) h
    · intro u _ hu
      have hex : ∃ (i : Fin d) (t : Fin K), k ≤ t.1 ∧ u i t ≠ idx₀ i := by
        by_contra hall; push Not at hall
        exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hall⟩)
      rcases hex with ⟨i, t, ht, hne⟩
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_prod]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      rw [MvPolynomial.eval₂_X]
      have hnot : ¬ ∀ t' : Fin K, k ≤ t'.1 → u i t' = idx₀ i := fun h => hne (h t ht)
      simp only [σ, hnot, ↓reduceDIte, Sum.elim_inl, map_zero]
  obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit (T.kronPow K).toMvPolynomial
  let Csub := C.substSimple σ
  have hCsub_eval : Csub.eval =
      MvPolynomial.C ((T idx₀) ^ (K - k)) * (T.kronPow k).toMvPolynomial := by
    rw [ArithCircuit.eval_substSimple, hCe]
    exact heval
  have hle1 : polyCircuitComplexity
      (MvPolynomial.C ((T idx₀) ^ (K - k)) * (T.kronPow k).toMvPolynomial) ≤
      circuitComplexity (T.kronPow K) := by
    calc polyCircuitComplexity _ ≤ Csub.size := Nat.sInf_le ⟨Csub, hCsub_eval, rfl⟩
      _ = C.size := ArithCircuit.size_substSimple C σ
      _ = circuitComplexity (T.kronPow K) := hCs
  have hinv : MvPolynomial.C (((T idx₀) ^ (K - k))⁻¹) *
      (MvPolynomial.C ((T idx₀) ^ (K - k)) * (T.kronPow k).toMvPolynomial) =
      (T.kronPow k).toMvPolynomial := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hidx₀), map_one, one_mul]
  calc circuitComplexity (T.kronPow k)
      = polyCircuitComplexity (T.kronPow k).toMvPolynomial := rfl
    _ = polyCircuitComplexity (MvPolynomial.C (((T idx₀) ^ (K - k))⁻¹) *
          (MvPolynomial.C ((T idx₀) ^ (K - k)) * (T.kronPow k).toMvPolynomial)) := by rw [hinv]
    _ ≤ polyCircuitComplexity
          (MvPolynomial.C ((T idx₀) ^ (K - k)) * (T.kronPow k).toMvPolynomial) + 1 :=
        polyCircuitComplexity_C_mul_le _ _
    _ ≤ circuitComplexity (T.kronPow K) + 1 := Nat.add_le_add_right hle1 1

/-- Theorem 5.4 (`thm:clique-treewidth`, `main.tex:1449-1455`): for every `d ≥ 2`, `n : ℕ`, and
`d`-mode tensor `T ∈ (F^n)^{⊗ d}` over a field `F`,
`η(T) ≤ (2 / d) · (ltw(K_d) + 1) = d / 2 + 1 - (7 + (-1)^d) / (4 d)`. -/
theorem thm_clique_treewidth {F : Type*} [Field F] {d n : ℕ} (hd : 2 ≤ d)
    (T : UniformTensor F d n) :
    circuitExponent T ≤
      (2 : ℝ) / (d : ℝ) * ((lineTreewidthInt (FinMultigraph.completeGraph d) + 1 : ℤ) : ℝ) := by
  classical
  have hd_pos : 0 < d := by omega
  have hd_rpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  set L : ℕ := (lineTreewidthInt (FinMultigraph.completeGraph d) + 1).toNat
  have hNE : ¬ IsEmpty {p : Fin d × Fin d // p.1 < p.2} :=
    not_isEmpty_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩⟩
  have hL_int : (L : ℤ) = lineTreewidthInt (FinMultigraph.completeGraph d) + 1 := by
    dsimp only [L]
    simp [lineTreewidthInt_eq, treewidthInt_eq, hNE]
  have hL_real : ((lineTreewidthInt (FinMultigraph.completeGraph d) + 1 : ℤ) : ℝ) = (L : ℝ) := by
    exact_mod_cast hL_int.symm
  rw [hL_real]
  set β₀ : ℝ := (2 : ℝ) / (d : ℝ) * (L : ℝ)
  have hβ₀_nn : 0 ≤ β₀ := by positivity
  by_cases hn2 : n < 2
  · have hmem0 : (0 : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))} := by
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · refine ⟨le_rfl, 0, fun k hk => ?_⟩
        have hEmpty : IsEmpty (∀ _ : Fin d, Fin k → Fin 0) :=
          ⟨fun u => Fin.elim0 (u ⟨0, hd_pos⟩ ⟨0, hk⟩)⟩
        have h0 : (T.kronPow k).toMvPolynomial = 0 := by
          rw [Tensor.toMvPolynomial_eq_sum]
          exact Finset.sum_eq_zero fun u _ => hEmpty.elim u
        have hle := circuitComplexity_le_of_circuit (T := T.kronPow k)
          (ArithCircuit.const (0 : F)) (by rw [ArithCircuit.eval_const, h0, map_zero])
        simp only [ArithCircuit.size_const, Nat.le_zero] at hle
        simp [hle]
      · refine ⟨le_rfl, (d + 1 : ℝ), fun k _ => ?_⟩
        let u0 : ∀ _ : Fin d, Fin k → Fin 1 := fun _ _ => 0
        let C : ArithCircuit F (Σ _ : Fin d, Fin k → Fin 1) :=
          { numGates := d + 2
            gates := fun g =>
              if h1 : g.1 < d then .input ⟨⟨g.1, h1⟩, fun _ => 0⟩
              else if h2 : g.1 = d then
                .mul ((List.finRange d).map fun i => (⟨i.1, by omega⟩, (1 : F)))
              else .add [(⟨d, by omega⟩, (T.kronPow k) u0)]
            output := ⟨d + 1, Nat.lt_succ_self _⟩ }
        have hCe : C.eval = (T.kronPow k).toMvPolynomial := by
          have hg_out : C.gates C.output =
              .add [(⟨d, by dsimp only [C]; omega⟩, (T.kronPow k) u0)] := by
            have h1 : ¬ d + 1 < d := by omega
            have h2 : ¬ d + 1 = d := by omega
            simp only [C, h1, h2, ↓reduceDIte]
          have hg_mul : C.gates ⟨d, by dsimp only [C]; omega⟩ =
              .mul ((List.finRange d).map fun i => (⟨i.1, by dsimp only [C]; omega⟩, (1 : F))) := by
            have h1 : ¬ d < d := Nat.lt_irrefl d
            simp only [C, h1, ↓reduceDIte]
          change C.evalGate C.output = _
          rw [ArithCircuit.evalGate_add C C.output hg_out]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [ArithCircuit.evalGate_mul C ⟨d, by dsimp only [C]; omega⟩ hg_mul, List.map_map]
          dsimp only [Function.comp_def]
          rw [← Fin.prod_univ_def, Tensor.toMvPolynomial_eq_sum, Finset.sum_eq_single u0]
          · congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [map_one, one_mul]
            have hgi : C.gates ⟨i.1, by dsimp only [C]; have := i.2; omega⟩ =
                .input ⟨i, fun _ => 0⟩ := by
              simp [C, i.2]
            rw [ArithCircuit.evalGate_input C _ hgi]
          · intro u _ hne
            exact absurd (funext fun i => funext fun t => Subsingleton.elim (u i t) (u0 i t)) hne
          · intro hm; exact absurd (Finset.mem_univ u0) hm
        have hCsz : C.size = d + 1 := by
          simp only [ArithCircuit.size_eq_sum]
          change ∑ g : Fin (d + 2), (C.gates g).wireCount = _
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          have hs0 : (∑ g : Fin d, (C.gates g.castSucc.castSucc).wireCount) = 0 :=
            Finset.sum_eq_zero fun g _ => by simp [C, g.2]
          have hs1 : (C.gates (Fin.last d).castSucc).wireCount = d := by
            simp [C]
          have hs2 : (C.gates (Fin.last (d + 1))).wireCount = 1 := by
            have h1 : ¬ d + 1 < d := by omega
            simp [C, h1]
          rw [hs0, hs1, hs2, zero_add]
        have hle := (circuitComplexity_le_of_circuit C hCe).trans_eq hCsz
        simp only [zero_mul, Nat.cast_one, Real.one_rpow, mul_one]
        exact_mod_cast hle
    have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))} :=
      ⟨0, fun _ h => h.1⟩
    exact (csInf_le hbdd hmem0).trans hβ₀_nn
  have hn_ge2 : 2 ≤ n := by omega
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  by_cases hT0 : ∀ idx, T idx = 0
  · have hmem0 : (0 : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))} := by
      refine ⟨le_rfl, 0, fun k hk => ?_⟩
      have h0 : (T.kronPow k).toMvPolynomial = 0 := by
        rw [Tensor.toMvPolynomial_eq_sum]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hTu : (T.kronPow k) u = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) (hT0 _)
        rw [hTu, map_zero, zero_mul]
      have hle := circuitComplexity_le_of_circuit (T := T.kronPow k)
        (ArithCircuit.const (0 : F)) (by rw [ArithCircuit.eval_const, h0, map_zero])
      simp only [ArithCircuit.size_const, Nat.le_zero] at hle
      simp [hle]
    have hbdd : BddBelow {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))} :=
      ⟨0, fun _ h => h.1⟩
    exact (csInf_le hbdd hmem0).trans hβ₀_nn
  push Not at hT0
  let U := graphTensor F (FinMultigraph.sum (FinMultigraph.starGraph d)) n
  obtain ⟨M, hM⟩ := isRestriction_kronPow_starGraph_sum T
  have hU_eq : IsEquiv U (graphTensor F (FinMultigraph.completeGraph d) (n ^ 2)) :=
    (lem_graph_tensor_iso F (starGraph_sum_isIso_two_completeGraph d) n).trans
      (rem_sum_rule F (FinMultigraph.completeGraph d) 2 n)
  have hU_card : ∀ i : Fin d,
      Fintype.card ((FinMultigraph.sum (FinMultigraph.starGraph d)).Incident i → Fin n) =
        n ^ (2 * (d - 1)) := by
    intro i
    rw [Fintype.card_fun, Fintype.card_fin]
    congr 1
    have hbij : Fintype.card ((FinMultigraph.sum (FinMultigraph.starGraph d)).Incident i) =
        Fintype.card (Bool × {x : Fin d // x ≠ i}) := by
      refine Fintype.card_congr
        { toFun := fun ⟨⟨u, ⟨x, hxu⟩⟩, hi⟩ =>
            if h : u = i then (false, ⟨x, h ▸ hxu⟩)
            else (true, ⟨u, h⟩)
          invFun := fun
            | (true, ⟨y, hyi⟩) => ⟨⟨y, ⟨i, hyi.symm⟩⟩, Or.inr rfl⟩
            | (false, ⟨y, hyi⟩) => ⟨⟨i, ⟨y, hyi⟩⟩, Or.inl rfl⟩
          left_inv := fun ⟨⟨u, ⟨x, hxu⟩⟩, hi⟩ => by
            simp only [FinMultigraph.sum_u, FinMultigraph.sum_v, FinMultigraph.starGraph_u,
              FinMultigraph.starGraph_v] at hi
            by_cases h : u = i
            · subst h; simp
            · rcases hi with h1 | h2
              · exact absurd h1 h
              · subst h2; simp [h]
          right_inv := fun
            | (false, ⟨y, hyi⟩) => by simp
            | (true, ⟨y, hyi⟩) => by simp [hyi] }
    rw [hbij, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
  have hL_ge : d - 1 ≤ L := by
    have htw := thm_line_clique_tw (by omega : 1 ≤ d)
    have hZ : ((d - 1 : ℕ) : ℤ) ≤ (L : ℤ) := by
      rw [hL_int, htw]
      rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hnot : ¬ Odd (m + m) := Nat.not_odd_iff_even.mpr ⟨m, rfl⟩
        simp only [hnot, ↓reduceIte]
        have h1 : (((m + m : ℕ) : ℤ) - 2) / 2 = (m : ℤ) - 1 := by omega
        have h2 : ((m + m : ℕ) : ℤ) / 2 = (m : ℤ) := by omega
        rw [h1, h2]
        have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (show 1 ≤ m by omega)
        have hprod : 0 ≤ ((m : ℤ) - 1) * (m : ℤ) := mul_nonneg (by linarith) (by linarith)
        omega
      · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
        simp only [hodd, ↓reduceIte]
        have h1 : (((2 * m + 1 : ℕ) : ℤ) - 1) / 2 = (m : ℤ) := by omega
        rw [h1]
        have hsq : 0 ≤ (m : ℤ) ^ 2 := sq_nonneg _
        omega
    exact_mod_cast hZ
  have hdm_bd : ∀ m : ℕ, 1 ≤ m →
      circuitComplexity (T.kronPow (d * m)) ≤
        (d * m * n ^ d + (3 * d + 1)) * n ^ (2 * m * L) := by
    intro m hm
    have hiso_pow : IsEquiv (T.kronPow (d * m)) ((T.kronPow d).kronPow m) := by
      let eIdx : Fin (d * m) ≃ (Fin m × Fin d) :=
        (finCongr (mul_comm d m)).trans finProdFinEquiv.symm
      refine ⟨Equiv.refl (Fin d), fun _ =>
        { toFun := fun g k => g (eIdx k).1 (eIdx k).2
          invFun := fun f a b => f (eIdx.symm (a, b))
          left_inv := fun g => by funext a b; dsimp only; rw [Equiv.apply_symm_apply]
          right_inv := fun f => by funext k; simp }, fun idx => ?_⟩
      simp only [Tensor.kronPow_apply, Equiv.refl_apply]
      rw [← Fintype.prod_prod_type']
      exact Fintype.prod_equiv eIdx
        (fun k : Fin (d * m) => T fun i => idx i k)
        (fun p : Fin m × Fin d => T fun i => idx i (eIdx.symm p))
        fun k => by congr 1; funext i; simp
    rw [circuitComplexity_eq_of_isEquiv hiso_pow, hM]
    obtain ⟨C_U, hCU_eval, hCU_sz⟩ := exists_opt_arithCircuit (U.kronPow m).toMvPolynomial
    obtain ⟨D, out, hD_sz, hD_eval⟩ := exists_multi_mode_yates_dag M m
    let f : (Σ i : Fin d, Fin m → ((FinMultigraph.sum (FinMultigraph.starGraph d)).Incident i →
        Fin n)) → Fin D.numGates ⊕ (Σ _ : Fin d, Fin m → Fin d → Fin n) :=
      fun v => Sum.inl (out v.1 v.2)
    let C_T := C_U.composeInputs D f
    have hCT_eval : C_T.eval = ((U.restrict M).kronPow m).toMvPolynomial := by
      rw [ArithCircuit.eval_composeInputs, hCU_eval]
      have hMpow : (U.restrict M).kronPow m =
          (U.kronPow m).restrict (fun i y x => ∏ t : Fin m, M i (y t) (x t)) := by
        funext idx
        simp only [Tensor.kronPow_apply, Tensor.restrict_apply]
        rw [Fintype.prod_sum]
        let eComm : (∀ i : Fin d, Fin m →
            ((FinMultigraph.sum (FinMultigraph.starGraph d)).Incident i → Fin n)) ≃
            (Fin m → ∀ i : Fin d,
              ((FinMultigraph.sum (FinMultigraph.starGraph d)).Incident i → Fin n)) :=
          (Equiv.piComm fun (_ : Fin m) (i : Fin d) => _).symm
        refine (Fintype.sum_equiv eComm _ _ fun g => ?_).symm
        rw [Finset.prod_mul_distrib, Finset.prod_comm]
        rfl
      rw [hMpow, toMvPolynomial_restrict]
      have hEqEval : ∀ P : MvPolynomial (Σ i : Fin d, Fin m →
            ((FinMultigraph.sum (FinMultigraph.starGraph d)).Incident i → Fin n)) F,
          MvPolynomial.eval₂ MvPolynomial.C
            (fun v => Sum.elim D.evalGate MvPolynomial.X (f v)) P =
          MvPolynomial.aeval (fun v =>
            ∑ x : Fin m → Fin d → Fin n,
              MvPolynomial.C (∏ t : Fin m, M v.1 (v.2 t) (x t)) * MvPolynomial.X ⟨v.1, x⟩) P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp [MvPolynomial.algebraMap_eq]
        | add p q hp hq => simp [MvPolynomial.eval₂_add, hp, hq]
        | mul_X p v hp =>
          simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.aeval_X]
          rw [hp]; simp [f, hD_eval]
      exact hEqEval (U.kronPow m).toMvPolynomial
    have hCU_bd : C_U.size ≤ (3 * d + 1) * n ^ (2 * m * L) := by
      have hU_kron : IsEquiv (U.kronPow m)
          (graphTensor F (FinMultigraph.completeGraph d) (n ^ (2 * m))) := by
        have h1 : IsEquiv (U.kronPow m)
            ((graphTensor F (FinMultigraph.completeGraph d) (n ^ 2)).kronPow m) := by
          rcases hU_eq with ⟨φ, eX, hval⟩
          refine ⟨φ, fun j =>
            { toFun := fun g t => eX j (g t)
              invFun := fun g t => (eX j).symm (g t)
              left_inv := fun g => by funext t; simp
              right_inv := fun g => by funext t; simp }, fun idx => ?_⟩
          simp only [Tensor.kronPow_apply]
          exact Finset.prod_congr rfl fun t _ => hval (fun i => idx i t)
        have h2 := graphTensor_kronPow_isEquiv F (FinMultigraph.completeGraph d) (n ^ 2) m
        rw [← pow_mul] at h2
        exact h1.trans h2
      have hcc : circuitComplexity (U.kronPow m) =
          circuitComplexity (graphTensor F (FinMultigraph.completeGraph d) (n ^ (2 * m))) :=
        circuitComplexity_eq_of_isEquiv hU_kron
      have hltw_bd := lem_circuit_from_ltw F (FinMultigraph.completeGraph d) (n ^ (2 * m))
      rw [Fintype.card_fin, ← pow_mul] at hltw_bd
      change C_U.size = circuitComplexity (U.kronPow m) at hCU_sz
      rw [hCU_sz, hcc]
      exact hltw_bd
    have hD_bd : D.size ≤ d * m * n ^ d * n ^ (2 * m * L) := by
      calc D.size
          ≤ ∑ i : Fin d, m * Fintype.card (Fin d → Fin n) *
              (max (Fintype.card (Fin d → Fin n))
                (Fintype.card ((FinMultigraph.sum (FinMultigraph.starGraph d)).Incident i →
                  Fin n))) ^ m :=
            hD_sz
        _ ≤ ∑ _i : Fin d, m * n ^ d * n ^ (2 * m * L) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hU_card i]
            have hmax_le : max (n ^ d) (n ^ (2 * (d - 1))) ≤ n ^ (2 * L) := by
              refine max_le (Nat.pow_le_pow_right (by omega) (by omega))
                (Nat.pow_le_pow_right (by omega) (by omega))
            have hpow : (max (n ^ d) (n ^ (2 * (d - 1)))) ^ m ≤ n ^ (2 * m * L) := by
              calc (max (n ^ d) (n ^ (2 * (d - 1)))) ^ m
                  ≤ (n ^ (2 * L)) ^ m := Nat.pow_le_pow_left hmax_le m
                _ = n ^ (2 * m * L) := by rw [← pow_mul]; congr 1; ring
            exact Nat.mul_le_mul_left _ hpow
        _ = d * m * n ^ d * n ^ (2 * m * L) := by simp [mul_assoc]
    calc circuitComplexity ((U.restrict M).kronPow m)
        ≤ C_T.size := circuitComplexity_le_of_circuit C_T hCT_eval
      _ = D.size + C_U.size := ArithCircuit.size_composeInputs D C_U f
      _ ≤ d * m * n ^ d * n ^ (2 * m * L) + (3 * d + 1) * n ^ (2 * m * L) :=
          Nat.add_le_add hD_bd hCU_bd
      _ = (d * m * n ^ d + (3 * d + 1)) * n ^ (2 * m * L) := by ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hmem : β₀ + ε ∈ {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))} := by
    refine ⟨by linarith, ?_⟩
    have hgt1 : (1 : ℝ) < (n : ℝ) ^ ε := Real.one_lt_rpow hn1 hε
    have htend0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((n : ℝ) ^ ε) ^ k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) / ((n : ℝ) ^ ε) ^ k) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_pow_const_div_const_pow_of_one_lt 1 hgt1)
      have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / ((n : ℝ) ^ ε) ^ k) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hgt1)
      have hsum : Tendsto (fun k : ℕ => (k : ℝ) / ((n : ℝ) ^ ε) ^ k + 1 / ((n : ℝ) ^ ε) ^ k)
          atTop (𝓝 (0 + 0)) := h1.add h2
      simpa [add_div] using hsum
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend0.eventually (gt_mem_nhds zero_lt_one))
    let C₁ : ℝ := max 1 ((K : ℝ) + 1)
    have hlin : ∀ k : ℕ, (k : ℝ) + 1 ≤ C₁ * (n : ℝ) ^ (ε * (k : ℝ)) := by
      intro k
      have hpow_eq : ((n : ℝ) ^ ε) ^ k = (n : ℝ) ^ (ε * (k : ℝ)) := by
        rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hn_pos.le]
      by_cases hkK : K ≤ k
      · have hlt := hK k hkK
        rw [hpow_eq, div_lt_one (Real.rpow_pos_of_pos hn_pos _)] at hlt
        calc (k : ℝ) + 1 ≤ 1 * (n : ℝ) ^ (ε * (k : ℝ)) := by linarith
          _ ≤ C₁ * (n : ℝ) ^ (ε * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left 1 _) (Real.rpow_nonneg hn_pos.le _)
      · have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (ε * (k : ℝ)) :=
          Real.one_le_rpow hn1.le (by positivity)
        have hkle : (k : ℝ) + 1 ≤ C₁ :=
          (by exact_mod_cast (show k + 1 ≤ K + 1 by omega) : (k : ℝ) + 1 ≤ (K : ℝ) + 1).trans
            (le_max_right 1 _)
        calc (k : ℝ) + 1 ≤ C₁ * 1 := by linarith
          _ ≤ C₁ * (n : ℝ) ^ (ε * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left h1le (by positivity)
    let A : ℝ := ((d : ℝ) * (n : ℝ) ^ d + (3 * (d : ℝ) + 2)) * (n : ℝ) ^ (2 * L)
    refine ⟨A * C₁, fun k hk => ?_⟩
    let m : ℕ := (k + d - 1) / d
    have hm1 : 1 ≤ m := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
    have hdm_ge : k ≤ d * m := by
      dsimp only [m]
      have hmod := Nat.mod_lt (k + d - 1) hd_pos
      have hdiv := Nat.div_add_mod (k + d - 1) d
      omega
    have hdm_le : d * m ≤ k + d - 1 := Nat.mul_div_le (k + d - 1) d
    have hm_le_k1 : m ≤ k + 1 := by
      have hkd : k + d - 1 ≤ d * (k + 1) := by
        have : k ≤ d * k := Nat.le_mul_of_pos_left k hd_pos
        have : d * (k + 1) = d * k + d := by ring
        omega
      have : d * m ≤ d * (k + 1) := hdm_le.trans hkd
      exact Nat.le_of_mul_le_mul_left this hd_pos
    have hcc_mono := circuitComplexity_kronPow_mono_of_ne_zero hT0 hdm_ge
    have hcc_dm := hdm_bd m hm1
    have hnat : circuitComplexity (T.kronPow k) ≤
        ((d * n ^ d + (3 * d + 2)) * (k + 1)) * n ^ (2 * m * L) := by
      have h1 : circuitComplexity (T.kronPow k) ≤
          (d * m * n ^ d + (3 * d + 1)) * n ^ (2 * m * L) + 1 := by omega
      have hpow1 : 1 ≤ n ^ (2 * m * L) := one_le_pow₀ (by omega)
      have h2 : d * m * n ^ d + (3 * d + 1) + 1 ≤ (d * n ^ d + (3 * d + 2)) * (k + 1) := by
        have hm_p : d * m * n ^ d ≤ d * (k + 1) * n ^ d :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_le_k1)
        have h3d : (3 * d + 2) ≤ (3 * d + 2) * (k + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        calc d * m * n ^ d + (3 * d + 1) + 1
            ≤ d * (k + 1) * n ^ d + (3 * d + 2) * (k + 1) := by omega
          _ = (d * n ^ d + (3 * d + 2)) * (k + 1) := by ring
      calc circuitComplexity (T.kronPow k)
          ≤ (d * m * n ^ d + (3 * d + 1)) * n ^ (2 * m * L) + n ^ (2 * m * L) := by omega
        _ = (d * m * n ^ d + (3 * d + 1) + 1) * n ^ (2 * m * L) := by ring
        _ ≤ ((d * n ^ d + (3 * d + 2)) * (k + 1)) * n ^ (2 * m * L) :=
            Nat.mul_le_mul_right _ h2
    have hreal : (circuitComplexity (T.kronPow k) : ℝ) ≤
        ((d : ℝ) * (n : ℝ) ^ d + (3 * (d : ℝ) + 2)) * ((k : ℝ) + 1) *
          (n : ℝ) ^ ((2 * m * L : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hnat
    have hexp : ((2 * m * L : ℕ) : ℝ) ≤ β₀ * (k : ℝ) + (2 * L : ℕ) := by
      have hdm_r : (d : ℝ) * (m : ℝ) ≤ (k : ℝ) + (d : ℝ) := by
        have : d * m ≤ k + d := by omega
        exact_mod_cast this
      have hm_r : (m : ℝ) ≤ (k : ℝ) / (d : ℝ) + 1 := by
        have hdiv : (k : ℝ) / (d : ℝ) * (d : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hd_rpos.ne'
        nlinarith
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      dsimp only [β₀]
      push_cast
      have hdiv_eq : (2 : ℝ) / (d : ℝ) * (L : ℝ) * (k : ℝ) =
          2 * ((k : ℝ) / (d : ℝ)) * (L : ℝ) := by ring
      rw [hdiv_eq]
      nlinarith
    have hpow_bd : (n : ℝ) ^ ((2 * m * L : ℕ) : ℝ) ≤
        (n : ℝ) ^ (2 * L) * (n : ℝ) ^ (β₀ * (k : ℝ)) := by
      calc (n : ℝ) ^ ((2 * m * L : ℕ) : ℝ)
          ≤ (n : ℝ) ^ (β₀ * (k : ℝ) + (2 * L : ℕ)) :=
            Real.rpow_le_rpow_of_exponent_le hn1.le hexp
        _ = (n : ℝ) ^ (β₀ * (k : ℝ)) * (n : ℝ) ^ ((2 * L : ℕ) : ℝ) :=
            Real.rpow_add hn_pos _ _
        _ = (n : ℝ) ^ (2 * L) * (n : ℝ) ^ (β₀ * (k : ℝ)) := by
            rw [Real.rpow_natCast, mul_comm]
    have hbase_nn : (0 : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ d + (3 * (d : ℝ) + 2) := by positivity
    calc (circuitComplexity (T.kronPow k) : ℝ)
        ≤ ((d : ℝ) * (n : ℝ) ^ d + (3 * (d : ℝ) + 2)) * ((k : ℝ) + 1) *
            ((n : ℝ) ^ (2 * L) * (n : ℝ) ^ (β₀ * (k : ℝ))) :=
          hreal.trans (mul_le_mul_of_nonneg_left hpow_bd (by positivity))
      _ = A * ((k : ℝ) + 1) * (n : ℝ) ^ (β₀ * (k : ℝ)) := by dsimp only [A]; ring
      _ ≤ A * (C₁ * (n : ℝ) ^ (ε * (k : ℝ))) * (n : ℝ) ^ (β₀ * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hlin k) (by positivity)) (Real.rpow_nonneg hn_pos.le _)
      _ = (A * C₁) * ((n : ℝ) ^ (β₀ * (k : ℝ)) * (n : ℝ) ^ (ε * (k : ℝ))) := by ring
      _ = (A * C₁) * (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← add_mul]
  exact csInf_le ⟨0, fun _ h => h.1⟩ hmem

/-- Theorem 5.4 (`thm:clique-treewidth`, explicit closed form): for `d ≥ 2`,
`η(T) ≤ d / 2 + 1 - (7 + (-1)^d) / (4 d)`. -/
theorem thm_clique_treewidth_closed {F : Type*} [Field F] {d n : ℕ} (hd : 2 ≤ d)
    (T : UniformTensor F d n) :
    circuitExponent T ≤ (d : ℝ) / 2 + 1 - (7 + (-1 : ℝ) ^ d) / (4 * (d : ℝ)) := by
  rw [← lineTreewidthInt_completeGraph_real hd]
  exact thm_clique_treewidth hd T

/-- Theorem 1.6 (`thm:intro-cc-ltw`, `main.tex:327-330`): the asymptotic circuit complexity exponent
of every `d`-mode tensor `T` over a field `F` is strictly less than `d / 2 + 1`. -/
theorem thm_intro_cc_ltw {F : Type*} [Field F] {d n : ℕ} (T : UniformTensor F d n) :
    circuitExponent T < (d : ℝ) / 2 + 1 := by
  classical
  rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | hd2
  · have hmem0 : (0 : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))} := by
      refine ⟨le_rfl, 0, fun k _ => ?_⟩
      have hconst : (T.kronPow k).toMvPolynomial = MvPolynomial.C ((T.kronPow k) Fin.elim0) := by
        rw [Tensor.toMvPolynomial_eq_sum, Finset.sum_eq_single (Fin.elim0 : ∀ _ : Fin 0, Fin k →
          Fin n)]
        · simp
        · intro u _ hne; exact absurd (funext fun i => Fin.elim0 i) hne
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hle := circuitComplexity_le_of_circuit (T := T.kronPow k)
        (ArithCircuit.const ((T.kronPow k) Fin.elim0)) (by rw [ArithCircuit.eval_const, hconst])
      simp only [ArithCircuit.size_const, Nat.le_zero] at hle
      simp [hle]
    have h0 : circuitExponent T ≤ 0 := csInf_le ⟨0, fun _ h => h.1⟩ hmem0
    linarith
  · have hmem1 : (1 : ℝ) ∈ {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
        (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))} := by
      refine ⟨zero_le_one, 1, fun k hk => ?_⟩
      rw [one_mul, one_mul, Real.rpow_natCast]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hEmpty : IsEmpty (∀ _ : Fin 1, Fin k → Fin 0) :=
          ⟨fun u => Fin.elim0 (u 0 ⟨0, hk⟩)⟩
        have h0 : (T.kronPow k).toMvPolynomial = 0 := by
          rw [Tensor.toMvPolynomial_eq_sum]
          exact Finset.sum_eq_zero fun u _ => hEmpty.elim u
        have hle := circuitComplexity_le_of_circuit (T := T.kronPow k)
          (ArithCircuit.const (0 : F)) (by rw [ArithCircuit.eval_const, h0, map_zero])
        simp only [ArithCircuit.size_const, Nat.le_zero] at hle
        simp [hle]
      · let e := Fintype.equivFin (Fin k → Fin n)
        let N := Fintype.card (Fin k → Fin n)
        let C : ArithCircuit F (Σ _ : Fin 1, Fin k → Fin n) :=
          { numGates := N + 1
            gates := fun g =>
              if h : g.1 < N then .input ⟨0, e.symm ⟨g.1, h⟩⟩
              else .add ((List.finRange N).map fun j =>
                (⟨j.1, by omega⟩, (T.kronPow k) (fun _ => e.symm j)))
            output := ⟨N, Nat.lt_succ_self N⟩ }
        have hCe : C.eval = (T.kronPow k).toMvPolynomial := by
          have hgt : C.gates C.output =
              .add ((List.finRange N).map fun j =>
                (⟨j.1, by dsimp only [C]; omega⟩, (T.kronPow k) (fun _ => e.symm j))) := by
            simp [C]
          change C.evalGate C.output = _
          rw [ArithCircuit.evalGate_add C C.output hgt, List.map_map, Tensor.toMvPolynomial_eq_sum]
          dsimp only [Function.comp_def]
          rw [← Fin.sum_univ_def]
          let eU : (Fin 1 → Fin k → Fin n) ≃ (Fin k → Fin n) := Equiv.funUnique (Fin 1) _
          symm
          refine Fintype.sum_equiv (eU.trans e) _ _ fun u => ?_
          rw [Fin.prod_univ_one]
          have hlt : ((eU.trans e) u).1 < N := ((eU.trans e) u).2
          have hgi : C.gates ⟨((eU.trans e) u).1, Nat.lt_succ_of_lt hlt⟩ = .input ⟨0, u 0⟩ := by
            simp only [C, hlt, ↓reduceDIte]
            have hfin : (⟨((eU.trans e) u).1, hlt⟩ : Fin N) = e (eU u) := Fin.ext rfl
            rw [hfin, Equiv.symm_apply_apply]; rfl
          rw [ArithCircuit.evalGate_input C _ hgi]
          congr 1
          congr 1
          congr 1
          funext i
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          simp [eU]
        have hCsz : C.size = n ^ k := by
          simp only [ArithCircuit.size_eq_sum]
          change ∑ g : Fin (N + 1), (C.gates g).wireCount = _
          rw [Fin.sum_univ_castSucc]
          have hs0 : (∑ g : Fin N, (C.gates g.castSucc).wireCount) = 0 :=
            Finset.sum_eq_zero fun g _ => by simp [C, g.2]
          have hs1 : (C.gates (Fin.last N)).wireCount = N := by simp [C]
          rw [hs0, hs1, zero_add]
          simp [N]
        have hle := (circuitComplexity_le_of_circuit C hCe).trans_eq hCsz
        exact_mod_cast hle
    have h1 : circuitExponent T ≤ 1 := csInf_le ⟨0, fun _ h => h.1⟩ hmem1
    norm_num; linarith
  · have hbd := thm_clique_treewidth_closed hd2 T
    have hneg : (-1 : ℝ) ≤ (-1 : ℝ) ^ d := by
      rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, pow_mul]; norm_num
      · rw [pow_succ, pow_mul]; norm_num
    have hnum : (0 : ℝ) < 7 + (-1 : ℝ) ^ d := by linarith
    have hden : (0 : ℝ) < 4 * (d : ℝ) := by positivity
    have hpos : (0 : ℝ) < (7 + (-1 : ℝ) ^ d) / (4 * (d : ℝ)) := div_pos hnum hden
    linarith

end Papers.arxiv_2602_11975
