module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.CleanCombinators
public import Papers.arxiv_2601_03243.ExactQAC
public import Papers.arxiv_2601_03243.ExactWeight
public import Papers.arxiv_2601_03243.ModHash
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Symmetric Functions in $\mathsf{AC}^0$ and Polylogarithmic Thresholds in $\mathsf{EQAC}^0$

This module formalizes Section 3.1, Section 3.2, and Appendix A (Fact
`fct:polylog_sym_in_ac0_polylog`) of `arXiv:2601.03243`:

1. `fct_polylog_sym_in_ac0_polylog`: exact clean computation of arbitrary symmetric functions on
   $m \le \mathrm{polylog}(n)$ bits in constant-depth $\mathrm{poly}(n)$-size $\mathsf{QAC}$.
2. `lem_polylog_threshold_in_qac0`: exact clean computation of $\mathsf{Th}_{\ge k}$ for all
   $k \le \mathrm{polylog}(n)$ in $\mathsf{EQAC}^0$ (plus language form
   `threshold_polylog_mem_EQAC0`).
3. `clean_exactWeight_polylog`, `clean_of_mem_SymAC0`, `cor_sym_ac0_in_qac0`, and `thm_symac0`:
   $\mathsf{SymAC}^0 \subseteq \mathsf{EQAC}^0$.

## Main results

* `Papers.arxiv_2601_03243.fct_polylog_sym_in_ac0_polylog`: Fact `fct:polylog_sym_in_ac0_polylog`.
* `Papers.arxiv_2601_03243.lem_polylog_threshold_in_qac0`: Lemma `lem:polylog_threshold_in_qac0`.
* `Papers.arxiv_2601_03243.threshold_polylog_mem_EQAC0`: language-level $\mathsf{EQAC}^0$
  membership for polylogarithmic thresholds.
* `Papers.arxiv_2601_03243.clean_exactWeight_polylog`: clean exact $\mathsf{EX}_k$ for small and
  co-small Hamming weights.
* `Papers.arxiv_2601_03243.clean_of_mem_SymAC0`: clean $\mathsf{QAC}^0$ circuits for every
  language in $\mathsf{SymAC}^0$.
* `Papers.arxiv_2601_03243.cor_sym_ac0_in_qac0`: Corollary `cor:sym_ac0_in_qac0`.
* `Papers.arxiv_2601_03243.thm_symac0`: Theorem `thm:symac0`.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Cslib.Circuits.Boolean Finset

/-! ### Disjoint-Bucket `OR` Composition and Fact `fct:polylog_sym_in_ac0_polylog` -/

/-- Compose a clean outer circuit `C_out` on `m` bits with `m` disjoint `OR` buckets partitioning
the `n` input coordinates via `bucket : Fin n → Fin m`. Zero fanout is needed because the
buckets are pairwise disjoint. -/
theorem clean_compose_disjoint_or {n m aOut : ℕ}
    (bucket : Fin n → Fin m) {h : BitString m → Bool}
    (C_out : LayeredCircuit (m + aOut + 1)) (hOB : C_out.IsOver QACGateSet)
    (hOclean : CleanComputes C_out h) :
    ∃ C : LayeredCircuit (n + (m + aOut) + 1),
      C.IsOver QACGateSet ∧
      C.depth ≤ C_out.depth + 6 ∧
      C.gateCount ≤ C_out.gateCount + 4 * n + 6 * m ∧
      CleanComputes C (fun x => h (fun ℓ : Fin m =>
        decide (∃ i : Fin n, bucket i = ℓ ∧ x i = true))) := by
  let aTot : ℕ := m + aOut
  let N : ℕ := n + aTot + 1
  let bList (ℓ : Fin m) : List (Fin n) := (List.finRange n).filter (fun i => decide (bucket i = ℓ))
  have hbList_nodup : ∀ ℓ : Fin m, (bList ℓ).Nodup := fun ℓ =>
    (List.nodup_finRange n).filter _
  have hbList_mem : ∀ (ℓ : Fin m) (i : Fin n), i ∈ bList ℓ ↔ bucket i = ℓ := fun ℓ i => by
    simp [bList]
  let eOR (ℓ : Fin m) : Fin ((bList ℓ).length + 1) ↪ Fin N :=
    ⟨fun s =>
      if hs : s.1 < (bList ℓ).length then ⟨((bList ℓ)[s.1]'hs).1, by dsimp only [N, aTot]; omega⟩
      else ⟨n + ℓ.1, by dsimp only [N, aTot]; omega⟩,
     fun s₁ s₂ heq => by
      have hv := congrArg Fin.val heq; dsimp only at hv
      by_cases h1 : s₁.1 < (bList ℓ).length <;> by_cases h2 : s₂.1 < (bList ℓ).length <;>
        simp only [h1, h2, ↓reduceDIte] at hv
      · have hfin : (bList ℓ)[s₁.1]'h1 = (bList ℓ)[s₂.1]'h2 := Fin.ext hv
        exact Fin.ext ((List.Nodup.getElem_inj_iff (hbList_nodup ℓ)).mp hfin)
      · have := ((bList ℓ)[s₁.1]'h1).2; omega
      · have := ((bList ℓ)[s₂.1]'h2).2; omega
      · exact Fin.ext (by omega)⟩
  have heOR_apply : ∀ (ℓ : Fin m) (s : Fin ((bList ℓ).length + 1)),
      eOR ℓ s = if hs : s.1 < (bList ℓ).length then
          ⟨((bList ℓ)[s.1]'hs).1, by dsimp only [N, aTot]; omega⟩
        else ⟨n + ℓ.1, by dsimp only [N, aTot]; omega⟩ := fun _ _ => rfl
  let eOut : Fin (m + aOut + 1) ↪ Fin N :=
    ⟨fun s => ⟨n + s.1, by dsimp only [N, aTot]; omega⟩,
     fun s₁ s₂ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)⟩
  have heOut_apply : ∀ s : Fin (m + aOut + 1),
      eOut s = ⟨n + s.1, by dsimp only [N, aTot]; omega⟩ := fun _ => rfl
  have hOR_disj : ((List.finRange m).map fun ℓ =>
      (orCircuit (bList ℓ).length).mapWires (eOR ℓ)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange m).imp fun {ℓ₁ ℓ₂} hne =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (fun s₁ s₂ heq => by
        have hv := congrArg Fin.val heq
        rw [heOR_apply, heOR_apply] at hv
        by_cases h1 : s₁.1 < (bList ℓ₁).length <;> by_cases h2 : s₂.1 < (bList ℓ₂).length <;>
          simp only [h1, h2, ↓reduceDIte] at hv
        · have hidx : (bList ℓ₁)[s₁.1]'h1 = (bList ℓ₂)[s₂.1]'h2 := Fin.ext hv
          have hm1 := (hbList_mem ℓ₁ _).mp (List.getElem_mem h1)
          have hm2 := (hbList_mem ℓ₂ _).mp (List.getElem_mem h2)
          rw [hidx] at hm1; exact hne (hm1.symm.trans hm2)
        · have := ((bList ℓ₁)[s₁.1]'h1).2; omega
        · have := ((bList ℓ₂)[s₂.1]'h2).2; omega
        · exact hne (Fin.ext (by omega))) _ _
  let ParOR : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange m).map fun ℓ =>
      (orCircuit (bList ℓ).length).mapWires (eOR ℓ)) hOR_disj
  let COut' : LayeredCircuit N := C_out.mapWires eOut
  let C : LayeredCircuit N := (ParOR.comp COut').comp ParOR.dagger
  have hParB : ParOR.IsOver QACGateSet :=
    LayeredCircuit.isOver_parallel _ hOR_disj fun D hD => by
      rcases List.mem_map.mp hD with ⟨ℓ, _, rfl⟩
      exact LayeredCircuit.isOver_mapWires _ (orCircuit_isOver subset_rfl _)
  refine ⟨C,
    LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_comp hParB (LayeredCircuit.isOver_mapWires eOut hOB))
      (LayeredCircuit.isOver_dagger gateSetInvClosed_QAC hParB), ?_, ?_, ?_⟩
  · have hPd : ParOR.depth ≤ 3 :=
      LayeredCircuit.depth_parallel_le _ hOR_disj fun D hD => by
        rcases List.mem_map.mp hD with ⟨ℓ, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]; exact orCircuit_depth_le _
    simp only [C, COut', LayeredCircuit.depth_comp, LayeredCircuit.depth_dagger,
      LayeredCircuit.depth_mapWires]
    omega
  · have hsum_len : ∑ ℓ : Fin m, (bList ℓ).length = n := by
      have hcard : ∀ ℓ : Fin m, (bList ℓ).length = #{i : Fin n | bucket i = ℓ} := fun ℓ => by
        rw [← List.toFinset_card_of_nodup (hbList_nodup ℓ)]
        congr 1; ext i; simp [hbList_mem]
      simp_rw [hcard]
      rw [← Finset.card_biUnion]
      · have hun : (Finset.univ.biUnion fun ℓ : Fin m => Finset.univ.filter fun i : Fin n =>
            bucket i = ℓ) = Finset.univ := by ext i; simp
        rw [hun, Finset.card_univ, Fintype.card_fin]
      · intro ℓ₁ _ ℓ₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hPg : ParOR.gateCount ≤ 2 * n + 3 * m := by
      dsimp only [ParOR]
      rw [LayeredCircuit.gateCount_parallel, List.map_map]
      calc ((List.finRange m).map (LayeredCircuit.gateCount ∘ fun ℓ =>
            (orCircuit (bList ℓ).length).mapWires (eOR ℓ))).sum
          ≤ ((List.finRange m).map fun ℓ => 2 * (bList ℓ).length + 3).sum := by
            refine List.sum_le_sum fun ℓ _ => ?_
            simp only [Function.comp_apply, LayeredCircuit.gateCount_mapWires]
            exact orCircuit_gateCount_le _
        _ = ∑ ℓ : Fin m, (2 * (bList ℓ).length + 3) := by
            rw [Finset.sum_eq_multiset_sum]; rfl
        _ = 2 * (∑ ℓ : Fin m, (bList ℓ).length) + 3 * m := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [Nat.mul_comm]
        _ = 2 * n + 3 * m := by rw [hsum_len]
    simp only [C, COut', LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_dagger,
      LayeredCircuit.gateCount_mapWires]
    omega
  · rw [cleanComputes_iff]
    intro x b
    let yVec : BitString m := fun ℓ => decide (∃ i : Fin n, bucket i = ℓ ∧ x i = true)
    let initC (c : Bool) : Fin N → Bool :=
      Function.update (initBasis (a := aTot) x) (Fin.last (n + aTot)) c
    let orState (c : Bool) : Fin N → Bool := fun q =>
      if h1 : q.1 < n then x ⟨q.1, h1⟩
      else if h2 : q.1 < n + m then yVec ⟨q.1 - n, by omega⟩
      else if q = Fin.last (n + aTot) then c else false
    have hPar_eval : ∀ c : Bool, ParOR.eval (ket (initC c)) = ket (orState c) := by
      intro c
      dsimp only [ParOR]
      rw [LayeredCircuit.eval_parallel]
      have hstep : ∀ (l : ℕ) (hl : l ≤ m),
          (LayeredCircuit.concat (((List.finRange m).take l).map fun ℓ =>
            (orCircuit (bList ℓ).length).mapWires (eOR ℓ))).eval (ket (initC c)) =
          ket (fun q : Fin N =>
            if h2 : n ≤ q.1 ∧ q.1 < n + l then yVec ⟨q.1 - n, by omega⟩ else initC c q) := by
        intro l hl
        induction l with
        | zero =>
          simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_empty]
          congr 1; funext q
          have hnot : ¬(n ≤ q.1 ∧ q.1 < n + 0) := by omega
          rw [dite_eq_right hnot]
        | succ l ihl =>
          have hlt : l < (List.finRange m).length := by simp; omega
          rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
            LayeredCircuit.eval_concat_append, ihl (by omega)]
          simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
            LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
          let ℓ₀ : Fin m := ⟨l, hl⟩
          let st0 : Fin N → Bool := fun q =>
            if h2 : n ≤ q.1 ∧ q.1 < n + l then yVec ⟨q.1 - n, by omega⟩ else initC c q
          have hk : ket st0 = embedState (eOR ℓ₀) st0 (ket (st0 ∘ eOR ℓ₀)) := by
            rw [embedState_ket, glue_comp_of_agreeOff (AgreeOff.refl (eOR ℓ₀) st0)]
          have hget : (List.finRange m)[l]'hlt = ℓ₀ := by simp [ℓ₀]
          rw [hget]
          change ((orCircuit (bList ℓ₀).length).mapWires (eOR ℓ₀)).eval (ket st0) = _
          rw [hk, LayeredCircuit.eval_mapWires_embedState, orCircuit_eval_ket, embedState_ket]
          have hlast_f : (st0 ∘ eOR ℓ₀) (Fin.last (bList ℓ₀).length) = false := by
            rw [Function.comp_apply, heOR_apply, dite_eq_right (by simp)]
            dsimp only [st0, ℓ₀]
            have hnot : ¬(n ≤ n + l ∧ n + l < n + l) := by omega
            have hneL : (⟨n + l, by dsimp only [N, aTot]; omega⟩ : Fin N) ≠ Fin.last (n + aTot) :=
              fun h => by have := congrArg Fin.val h; simp only [Fin.val_last] at this
                          dsimp only [aTot] at this; omega
            rw [dite_eq_right hnot]; dsimp only [initC]
            rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_right (by dsimp only; omega)]
          have hbit_eq : ∀ s : Fin (bList ℓ₀).length,
              (st0 ∘ eOR ℓ₀) s.castSucc = x ((bList ℓ₀)[s.1]'s.2) := fun s => by
            rw [Function.comp_apply, heOR_apply,
              dite_eq_left (by simp : (s.castSucc : ℕ) < (bList ℓ₀).length)]
            dsimp only [st0]; simp only [Fin.val_castSucc]
            have hlt_n := ((bList ℓ₀)[s.1]'s.2).2
            have hnot : ¬(n ≤ ((bList ℓ₀)[s.1]'s.2).1 ∧ ((bList ℓ₀)[s.1]'s.2).1 < n + l) := by
              omega
            have hneL : (⟨((bList ℓ₀)[s.1]'s.2).1, by dsimp only [N, aTot]; omega⟩ : Fin N) ≠
                Fin.last (n + aTot) := fun h => by
              have := congrArg Fin.val h; simp only [Fin.val_last] at this
              dsimp only [aTot] at this; omega
            rw [dite_eq_right hnot]; dsimp only [initC]
            rw [Function.update_of_ne hneL, initBasis_apply, dite_eq_left hlt_n]
          have hor_eq : decide (∃ s : Fin (bList ℓ₀).length, (st0 ∘ eOR ℓ₀) s.castSucc = true) =
              yVec ℓ₀ := by
            simp_rw [hbit_eq]
            apply Bool.eq_iff_iff.mpr
            simp only [yVec, decide_eq_true_eq]
            constructor
            · rintro ⟨s, hs⟩
              exact ⟨(bList ℓ₀)[s.1]'s.2, (hbList_mem ℓ₀ _).mp (List.getElem_mem s.2), hs⟩
            · rintro ⟨i, hi, hxi⟩
              obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem ((hbList_mem ℓ₀ i).mpr hi)
              exact ⟨⟨idx, hidx⟩, by simpa [heq] using hxi⟩
          congr 1; funext q
          have heL : eOR ℓ₀ (Fin.last (bList ℓ₀).length) =
              ⟨n + l, by dsimp only [N, aTot]; omega⟩ := by
            rw [heOR_apply, dite_eq_right (by simp)]
          have heL_val : (eOR ℓ₀ (Fin.last (bList ℓ₀).length) : ℕ) = n + l :=
            congrArg Fin.val heL
          by_cases hq : q = ⟨n + l, by dsimp only [N, aTot]; omega⟩
          · subst hq
            rw [← heL, glue_apply_emb, Function.update_self, hlast_f, Bool.false_xor, hor_eq]
            have hcond : n ≤ (eOR ℓ₀ (Fin.last (bList ℓ₀).length) : ℕ) ∧
                (eOR ℓ₀ (Fin.last (bList ℓ₀).length) : ℕ) < n + (l + 1) := by rw [heL_val]; omega
            rw [dite_eq_left hcond]; congr 1; apply Fin.ext; dsimp only [ℓ₀]; rw [heL_val]; omega
          · by_cases hmem : ∃ s, eOR ℓ₀ s = q
            · obtain ⟨s, rfl⟩ := hmem
              have hne : s ≠ Fin.last (bList ℓ₀).length := fun h => hq (by rw [← heL, h])
              rw [glue_apply_emb, Function.update_of_ne hne, Function.comp_apply]
              have hslt : s.1 < (bList ℓ₀).length := by
                have := s.2; have : s.1 ≠ (bList ℓ₀).length := fun h => hne (Fin.ext h); omega
              have hqn : (eOR ℓ₀ s : ℕ) < n := by
                rw [heOR_apply, dite_eq_left hslt]
                exact ((bList ℓ₀)[s.1]'hslt).2
              have hnot1 : ¬(n ≤ (eOR ℓ₀ s : ℕ) ∧ (eOR ℓ₀ s : ℕ) < n + l) := by omega
              have hnot2 : ¬(n ≤ (eOR ℓ₀ s : ℕ) ∧ (eOR ℓ₀ s : ℕ) < n + (l + 1)) := by omega
              simp [st0, hnot1, hnot2]
            · rw [glue_of_not (eOR ℓ₀) _ _ (forall_not_of_not_exists hmem)]
              have hne_val : q.1 ≠ n + l := fun h => hq (Fin.ext h)
              dsimp only [st0]
              by_cases h1 : n ≤ q.1 ∧ q.1 < n + l
              · have h2 : n ≤ q.1 ∧ q.1 < n + (l + 1) := ⟨h1.1, by omega⟩
                simp [h1, h2]
              · have h2 : ¬(n ≤ q.1 ∧ q.1 < n + (l + 1)) := fun hc => h1 ⟨hc.1, by omega⟩
                simp [h1, h2]
      have h := hstep m le_rfl
      rw [List.take_of_length_le (by simp)] at h
      rw [h]; congr 1; funext q
      dsimp only [orState, initC]
      by_cases h1 : q.1 < n
      · have hnot : ¬(n ≤ q.1 ∧ q.1 < n + m) := by omega
        have hneL : q ≠ Fin.last (n + aTot) := fun h => by
          have := congrArg Fin.val h; simp only [Fin.val_last] at this
          dsimp only [aTot] at this; omega
        rw [dite_eq_right hnot, dite_eq_left h1, Function.update_of_ne hneL, initBasis_apply,
          dite_eq_left h1]
      · by_cases h2 : q.1 < n + m
        · have hc : n ≤ q.1 ∧ q.1 < n + m := by omega
          rw [dite_eq_left hc, dite_eq_right h1, dite_eq_left h2]
        · have hnot : ¬(n ≤ q.1 ∧ q.1 < n + m) := by omega
          rw [dite_eq_right hnot, dite_eq_right h1, dite_eq_right h2]
          by_cases hL : q = Fin.last (n + aTot)
          · subst hL; simp
          · rw [Function.update_of_ne hL, ite_eq_right hL, initBasis_apply, dite_eq_right h1]
    have hOut_eval : COut'.eval (ket (orState b)) = ket (orState (b ^^ h yVec)) := by
      have hcomp : orState b ∘ eOut =
          Function.update (initBasis (a := aOut) yVec) (Fin.last (m + aOut)) b := by
        funext s
        rw [Function.comp_apply, heOut_apply]
        dsimp only [orState]
        rw [dite_eq_right (by omega : ¬(n + s.1 < n))]
        by_cases hsm : s.1 < m
        · have hneL : s ≠ Fin.last (m + aOut) := fun h => by
            have := congrArg Fin.val h; simp at this; omega
          rw [dite_eq_left (by omega : n + s.1 < n +
            m), Function.update_of_ne hneL, initBasis_apply,
            dite_eq_left hsm]
          congr 1; apply Fin.ext; dsimp; omega
        · have hnotm : ¬(n + s.1 < n + m) := by omega
          rw [dite_eq_right hnotm]
          by_cases hsL : s = Fin.last (m + aOut)
          · subst hsL
            have heL : (⟨n + (Fin.last (m + aOut)).1, by dsimp only [N, aTot]; omega⟩ : Fin N) =
                Fin.last (n + aTot) := Fin.ext (by simp only [Fin.val_last, aTot])
            rw [ite_eq_left heL, Function.update_self]
          · have hneN : (⟨n + s.1, by dsimp only [N, aTot]; omega⟩ : Fin N) ≠
                Fin.last (n + aTot) := fun h' => hsL (Fin.ext (by
              have := congrArg Fin.val h'; simp only [Fin.val_last] at this
              dsimp only [aTot] at this; simp; omega))
            rw [ite_eq_right hneN, Function.update_of_ne hsL, initBasis_apply, dite_eq_right hsm]
      have hk : ket (orState b) = embedState eOut (orState b)
          (ket (Function.update (initBasis (a := aOut) yVec) (Fin.last (m + aOut)) b)) := by
        rw [embedState_ket, ← hcomp, glue_comp_of_agreeOff (AgreeOff.refl eOut (orState b))]
      rw [hk]
      dsimp only [COut']
      rw [LayeredCircuit.eval_mapWires_embedState, ← LayeredCircuit.run_eq_eval_ket,
        (cleanComputes_iff C_out h).mp hOclean yVec b, embedState_ket]
      congr 1; funext q
      have heL : eOut (Fin.last (m + aOut)) = Fin.last (n + aTot) := by
        rw [heOut_apply]; exact Fin.ext (by simp only [Fin.val_last, aTot])
      by_cases hq : q = Fin.last (n + aTot)
      · subst hq
        rw [← heL, glue_apply_emb, Function.update_self, heL]
        dsimp only [orState]
        rw [dite_eq_right (by simp only [Fin.val_last]; dsimp only [aTot]; omega),
          dite_eq_right (by simp only [Fin.val_last]; dsimp only [aTot]; omega), ite_eq_left rfl]
      · by_cases hmem : ∃ s, eOut s = q
        · obtain ⟨s, rfl⟩ := hmem
          have hne : s ≠ Fin.last (m + aOut) := fun h' => hq (by rw [← heL, h'])
          rw [glue_apply_emb, Function.update_of_ne hne]
          have hs := congrFun hcomp s
          simp only [Function.comp_apply, Function.update_of_ne hne] at hs
          rw [← hs]; simp [orState, hq]
        · rw [glue_of_not eOut _ _ (forall_not_of_not_exists hmem)]
          simp [orState, hq]
    rw [LayeredCircuit.run_eq_eval_ket]
    dsimp only [C]
    rw [LayeredCircuit.eval_comp, LayeredCircuit.eval_comp, hPar_eval b, hOut_eval, ← hPar_eval,
      LayeredCircuit.eval_dagger_eval]

private lemma polynomiallyBounded_log_add_one :
    PolynomiallyBounded (fun n : ℕ => Nat.log 2 n + 1) :=
  polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n => by
    simp only [one_mul, pow_one]
    exact Nat.succ_le_succ (Nat.log_le_self 2 n)⟩

private lemma const_mul_log_pow_le_shift (C e d s n : ℕ) (hs : 1 ≤ s) (hd : C + e ≤ d) :
    C * (Nat.log 2 n + 1) ^ e ≤ (Nat.log 2 (n + 2 ^ s) + 1) ^ d := by
  have h2le : 2 ≤ Nat.log 2 (n + 2 ^ s) + 1 := by
    have hge2 : 2 ≤ n + 2 ^ s := by
      have : 2 ≤ 2 ^ s := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      omega
    have hlog1 : 1 ≤ Nat.log 2 (n + 2 ^ s) := by
      calc 1 = Nat.log 2 2 := by decide
        _ ≤ Nat.log 2 (n + 2 ^ s) := Nat.log_mono_right hge2
    omega
  have hlog_le : Nat.log 2 n + 1 ≤ Nat.log 2 (n + 2 ^ s) + 1 :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.le_add_right n (2 ^ s)))
  have hC_le : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  calc C * (Nat.log 2 n + 1) ^ e
      ≤ 2 ^ C * (Nat.log 2 (n + 2 ^ s) + 1) ^ e :=
        Nat.mul_le_mul hC_le (Nat.pow_le_pow_left hlog_le e)
    _ ≤ (Nat.log 2 (n + 2 ^ s) + 1) ^ C * (Nat.log 2 (n + 2 ^ s) + 1) ^ e :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2le C)
    _ = (Nat.log 2 (n + 2 ^ s) + 1) ^ (C + e) := (pow_add _ _ _).symm
    _ ≤ (Nat.log 2 (n + 2 ^ s) + 1) ^ d := Nat.pow_le_pow_right (by omega) hd

/-- **Fact `fct:polylog_sym_in_ac0_polylog`** (`arXiv:2601.03243`, §3.1 & Appendix A;
Høyer–Špalek, Takahashi–Tani):
for any constants `c, C_bd`, there exist a constant depth `D` and a polynomially bounded size
function `s(n)` such that for every `n`, every `m ≤ C_bd * (Nat.log 2 n + 1) ^ c`, and every
symmetric Boolean function `f : BitString m → Bool`, there is a depth-`≤ D`, size-`≤ s n` `QAC`
circuit cleanly computing `f`. -/
theorem fct_polylog_sym_in_ac0_polylog (c C_bd : ℕ) :
    ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ (n m : ℕ), m ≤ C_bd * (Nat.log 2 n + 1) ^ c →
        ∀ (f : BitString m → Bool), BooleanFunction.IsSymmetric f →
          ∃ (a : ℕ) (Circ : LayeredCircuit (m + a + 1)),
            Circ.IsOver QACGateSet ∧ Circ.depth ≤ D ∧ Circ.size ≤ s n ∧ CleanComputes Circ f := by
  let dFan : ℕ := c + C_bd + 2
  obtain ⟨Df, sf, hsf_poly, hsf⟩ := cor_poly_log_fan dFan (by omega)
  let shift : ℕ := 2 ^ (C_bd + 1)
  let n' (n : ℕ) : ℕ := n + shift
  let sf' (n : ℕ) : ℕ := sf (n' n)
  have hsf'_poly : PolynomiallyBounded sf' :=
    hsf_poly.comp (PolynomiallyBounded.id.add (PolynomiallyBounded.const shift))
  let logB (n : ℕ) : ℕ := Nat.log 2 n + 1
  have hlog_poly : PolynomiallyBounded logB := polynomiallyBounded_log_add_one
  let mMax (n : ℕ) : ℕ := C_bd * (logB n) ^ c
  have hmMax_poly : PolynomiallyBounded mMax :=
    (PolynomiallyBounded.const C_bd).mul (hlog_poly.pow c)
  have hmMax_le_pow : ∀ n : ℕ, mMax n ≤ (Nat.log 2 (n' n) + 1) ^ dFan := fun n =>
    const_mul_log_pow_le_shift C_bd c dFan (C_bd + 1) n (by omega) (by dsimp only [dFan]; omega)
  let sEX (n : ℕ) : ℕ :=
    8 * (mMax n + 1) * (sf' n + mMax n + 2) + 20 * (mMax n + 1) ^ 2 + 20
  have hsEX_poly : PolynomiallyBounded sEX := by
    have h1 := hmMax_poly.add (PolynomiallyBounded.const 1)
    have h2 := (hsf'_poly.add hmMax_poly).add (PolynomiallyBounded.const 2)
    exact (((PolynomiallyBounded.const 8).mul h1).mul h2).add
      (((PolynomiallyBounded.const 20).mul (h1.pow 2)).add (PolynomiallyBounded.const 20))
  have hEX : ∀ (n m k : ℕ), m ≤ mMax n →
      ∃ (a : ℕ) (Circ : LayeredCircuit (m + a + 1)),
        Circ.IsOver QACGateSet ∧ Circ.depth ≤ 6 * Df + 17 ∧ Circ.size ≤ sEX n ∧
        CleanComputes Circ (exactWeightFn m k) := by
    intro n m k hm_le
    by_cases hkm : m < k
    · refine ⟨0, LayeredCircuit.empty (m + 0 + 1), LayeredCircuit.isOver_empty _, by simp, ?_, ?_⟩
      · have hsq : mMax n + 1 ≤ (mMax n + 1) ^ 2 := Nat.le_self_pow (by omega) _
        simp only [LayeredCircuit.size_empty, sEX]; omega
      · rw [cleanComputes_iff]; intro x b
        have hf : exactWeightFn m k x = false := by
          rw [Bool.eq_false_iff]; intro h
          have := exactWeightFn_eq_true_iff.mp h; have := weight_le_length x; omega
        simp [hf, LayeredCircuit.run_eq_eval_ket]
    · by_cases hm0 : m = 0
      · subst hm0
        have hk0 : k = 0 := by omega
        subst hk0
        refine ⟨0, LayeredCircuit.ofGate (placedNot (Fin.last 0)),
          LayeredCircuit.isOver_ofGate (placedNot_mem_QACGateSet _),
          by rw [LayeredCircuit.depth_ofGate]; omega,
          by simp [LayeredCircuit.size_eq_gateCount_add, LayeredCircuit.gateCount_ofGate, sEX], ?_⟩
        rw [cleanComputes_iff]; intro x b
        have ht : exactWeightFn 0 0 x = true :=
          exactWeightFn_eq_true_iff.mpr (by have := weight_le_length x; omega)
        rw [ht, LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_ofGate, placedNot_eval_ket]
        congr 1; funext i; fin_cases i; simp
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hk_le : k ≤ m := by omega
        let r : ℕ := Nat.log 2 m
        have hr_le : r ≤ m := Nat.log_le_self 2 m
        obtain ⟨aR, C_fanR, hFRB, hFRd, hFRs, hFR⟩ :=
          hsf (n' n) r (hr_le.trans (hm_le.trans (hmMax_le_pow n)))
        obtain ⟨aM, C_fanM, hFMB, hFMd, hFMs, hFM⟩ :=
          hsf (n' n) (m - 1) ((Nat.sub_le m 1).trans (hm_le.trans (hmMax_le_pow n)))
        let C_and : LayeredCircuit ((r + 1) + 0 + 1) :=
          LayeredCircuit.ofGate (placedGenToffoli (k := r + 1) (Function.Embedding.refl _))
        have hAndB : C_and.IsOver QACGateSet :=
          LayeredCircuit.isOver_ofGate (placedGenToffoli_mem_QACGateSet (by omega) _)
        have hAnd : CleanComputes (n := r + 1) (a := 0) C_and (fun y : BitString (r + 1) =>
            decide (∀ i : Fin (r + 1), y i = true)) := by
          rw [cleanComputes_iff]; intro y b
          rw [LayeredCircuit.run_eq_eval_ket]
          dsimp only [C_and]
          rw [LayeredCircuit.eval_ofGate, placedGenToffoli_eval_ket]
          congr 1; funext i
          by_cases hi : i = Fin.last (r + 1 + 0)
          · subst hi
            simp only [Function.Embedding.refl_apply, Function.update_self]
            congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
            refine forall_congr' fun j => ?_
            have hne : j.castSucc ≠ Fin.last (r + 1 + 0) := Fin.castSucc_ne_last j
            simp [initBasis_apply, j.2]
          · simp [Function.Embedding.refl_apply, Function.update_of_ne hi]
        obtain ⟨Circ, hCB, hCd, hCg, hCclean⟩ := exactWeight_of_fanout (aAnd := 0)
          (fun U => single_mem_QACGateSet U)
          (fun θ => ⟨ctrlPhaseCircuit θ, ctrlPhaseCircuit_isOver subset_rfl θ,
            (ctrlPhaseCircuit_depth θ).le, (ctrlPhaseCircuit_gateCount θ).le,
            ctrlPhaseCircuit_eval_ket θ⟩)
          gateSetInvClosed_QAC hm1 hk_le C_fanR hFRB hFR C_fanM hFMB hFM C_and hAndB hAnd
        have hFRg : C_fanR.gateCount ≤ sf' n :=
          le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hFRs
        have hFMg : C_fanM.gateCount ≤ sf' n :=
          le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hFMs
        have haR_le : aR ≤ sf' n :=
          le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hFRs
        have haM_le : aM ≤ sf' n :=
          le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hFMs
        refine ⟨m * r + m * aR + (r + 1) * (m + aM) + 0, Circ, hCB, ?_, ?_, hCclean⟩
        · have hAd : C_and.depth = 1 := by simp [C_and]
          omega
        · have hAg : C_and.gateCount = 1 := by simp [C_and]
          rw [LayeredCircuit.size_eq_gateCount_add]
          change Circ.gateCount ≤ 2 * (m * C_fanR.gateCount +
            (r + 1) * (2 * C_fanM.gateCount + 5 * m + 4)) + C_and.gateCount at hCg
          have h1 : m * r ≤ (mMax n + 1) ^ 2 := by nlinarith
          have h2 : m * aR ≤ (mMax n + 1) * sf' n := Nat.mul_le_mul (by omega) haR_le
          have h3 : (r + 1) * (m + aM) ≤ (mMax n + 1) * sf' n + (mMax n + 1) ^ 2 := by
            have := Nat.mul_le_mul (show r + 1 ≤ mMax n + 1 by omega) (show m + aM ≤
              mMax n + 1 + sf' n by omega)
            have hexp : (mMax n + 1) * (mMax n + 1 + sf' n) =
                (mMax n + 1) * sf' n + (mMax n + 1) ^ 2 := by ring
            omega
          have h4 : m * C_fanR.gateCount ≤ (mMax n + 1) * sf' n :=
            Nat.mul_le_mul (by omega) hFRg
          have h5 : (r + 1) * (2 * C_fanM.gateCount + 5 * m + 4) ≤
              2 * ((mMax n + 1) * sf' n) + 5 * (mMax n + 1) ^ 2 + 4 * (mMax n + 1) := by
            have := Nat.mul_le_mul (show r + 1 ≤ mMax n + 1 by omega)
              (show 2 * C_fanM.gateCount + 5 * m + 4 ≤ 2 * sf' n + 5 * (mMax n + 1) + 4 by omega)
            have hexp : (mMax n + 1) * (2 * sf' n + 5 * (mMax n + 1) + 4) =
                2 * ((mMax n + 1) * sf' n) + 5 * (mMax n + 1) ^ 2 + 4 * (mMax n + 1) := by ring
            omega
          have hsEX_exp : sEX n = 8 * ((mMax n + 1) * sf' n) + 8 * ((mMax n + 1) * mMax n) +
              16 * (mMax n + 1) + 20 * (mMax n + 1) ^ 2 + 20 := by dsimp only [sEX]; ring
          omega
  let sTop (n : ℕ) : ℕ :=
    3 * (mMax n + 1) * (sf' n + sEX n + mMax n + 2) + 4 * (mMax n + 1) ^ 2 + 10
  have hsTop_poly : PolynomiallyBounded sTop := by
    have h1 := hmMax_poly.add (PolynomiallyBounded.const 1)
    have h2 := ((hsf'_poly.add hsEX_poly).add hmMax_poly).add (PolynomiallyBounded.const 2)
    exact (((PolynomiallyBounded.const 3).mul h1).mul h2).add
      (((PolynomiallyBounded.const 4).mul (h1.pow 2)).add (PolynomiallyBounded.const 10))
  refine ⟨14 * Df + 37, sTop, hsTop_poly, fun n m hm_le f hsym => ?_⟩
  let stdStr (k : ℕ) : BitString m := fun i => decide (i.1 < k)
  have hwt_std : ∀ k : ℕ, k ≤ m → weight (stdStr k) = k := fun k hk => by
    rw [weight]
    refine (Finset.card_bij
      (fun i hi => (⟨i.1, of_decide_eq_true (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true j.2⟩,
        Fin.ext rfl⟩)).trans (Fintype.card_fin k)
  let g (j : Fin (m + 1)) (x : BitString m) : Bool :=
    if f (stdStr j.1) then exactWeightFn m j.1 x else false
  have hC_each : ∀ j : Fin (m + 1),
      ∃ (aj : ℕ) (Cj : LayeredCircuit (m + aj + 1)),
        Cj.IsOver QACGateSet ∧ Cj.depth ≤ 6 * Df + 17 ∧ Cj.size ≤ sEX n ∧
        CleanComputes Cj (g j) := by
    intro j
    by_cases hfj : f (stdStr j.1) = true
    · obtain ⟨aj, Cj, hB, hd, hs, hc⟩ := hEX n m j.1 hm_le
      refine ⟨aj, Cj, hB, hd, hs, ?_⟩
      simpa only [g, hfj, ↓reduceIte] using hc
    · refine ⟨0, LayeredCircuit.empty (m + 0 + 1), LayeredCircuit.isOver_empty _, by simp, ?_, ?_⟩
      · have hsq : mMax n + 1 ≤ (mMax n + 1) ^ 2 := Nat.le_self_pow (by omega) _
        have hm' : m ≤ mMax n := hm_le
        simp only [LayeredCircuit.size_empty, sEX]; omega
      · rw [cleanComputes_iff]; intro x b
        simp [g, hfj, LayeredCircuit.run_eq_eval_ket]
  choose aFam CFam hFamB hFamD hFamS hFamClean using hC_each
  obtain ⟨aF, F, hFB, hFd, hFs, hFclean⟩ :=
    hsf (n' n) m (hm_le.trans (hmMax_le_pow n))
  obtain ⟨aTot, Cor, hCorB, hCorD, hCorG, haTot_le, hCorClean⟩ :=
    clean_or_of_clean_family (L := m + 1) CFam hFamB hFamClean F hFB hFclean
  have hf_eq : (fun x : BitString m => decide (∃ j : Fin (m + 1), g j x = true)) = f := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj⟩
      dsimp only [g] at hj
      split_ifs at hj with hfj
      have hw := exactWeightFn_eq_true_iff.mp hj
      have hsame := hsym x (stdStr j.1) (hw.trans (hwt_std j.1 (by omega)).symm)
      rw [hsame, hfj]
    · intro hfx
      let j : Fin (m + 1) := ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩
      refine ⟨j, ?_⟩
      have hsame : f (stdStr j.1) = true := by
        rw [← hfx]
        exact hsym (stdStr j.1) x (hwt_std j.1 (weight_le_length x))
      simp [g, hsame, exactWeightFn_eq_true_iff, j]
  rw [hf_eq] at hCorClean
  refine ⟨aTot, Cor, hCorB, ?_, ?_, hCorClean⟩
  · have hsup : (Finset.univ.sup fun j : Fin (m + 1) => (CFam j).depth) ≤ 6 * Df + 17 :=
      Finset.sup_le fun j _ => hFamD j
    omega
  · have hFg : F.gateCount ≤ sf' n := le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hFs
    have haF_le : aF ≤ sf' n := le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hFs
    have hsumG : ∑ j : Fin (m + 1), (CFam j).gateCount ≤ (m + 1) * sEX n := by
      calc ∑ j : Fin (m + 1), (CFam j).gateCount
          ≤ ∑ _j : Fin (m + 1), sEX n :=
            Finset.sum_le_sum fun j _ =>
              le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) (hFamS j)
        _ = (m + 1) * sEX n := by simp
    have hsumA : ∑ j : Fin (m + 1), aFam j ≤ (m + 1) * sEX n := by
      calc ∑ j : Fin (m + 1), aFam j
          ≤ ∑ _j : Fin (m + 1), sEX n :=
            Finset.sum_le_sum fun j _ =>
              le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) (hFamS j)
        _ = (m + 1) * sEX n := by simp
    rw [LayeredCircuit.size_eq_gateCount_add]
    have hm_mMax : m ≤ mMax n := hm_le
    have h1 : m * F.gateCount ≤ (mMax n + 1) * sf' n := Nat.mul_le_mul (by omega) hFg
    have h2 : m * aF ≤ (mMax n + 1) * sf' n := Nat.mul_le_mul (by omega) haF_le
    have h3 : (m + 1) * sEX n ≤ (mMax n + 1) * sEX n := Nat.mul_le_mul_right _ (by omega)
    have h4 : m * ((m + 1) - 1) ≤ (mMax n + 1) ^ 2 := by
      have : (m + 1) - 1 = m := by omega
      rw [this]; nlinarith
    have hsTop_exp : sTop n = 3 * ((mMax n + 1) * sf' n) + 3 * ((mMax n + 1) * sEX n) +
        3 * ((mMax n + 1) * mMax n) + 6 * (mMax n + 1) + 4 * (mMax n + 1) ^ 2 + 10 := by
      dsimp only [sTop]; ring
    omega

/-! ### Lemma `lem:polylog_threshold_in_qac0`: Polylog Thresholds in `EQAC^0` -/

/-- **Lemma `lem:polylog_threshold_in_qac0`** (`arXiv:2601.03243`, §3.1):
for any constants `c, C`, there exist a constant depth `D` and a polynomially bounded size
function `s(n)` such that for every `n` and `k ≤ C * (Nat.log 2 n + 1) ^ c`, there is a
depth-`≤ D`, size-`≤ s n` `QAC` circuit cleanly computing `Th_{≥ k}` on `n` bits. -/
theorem lem_polylog_threshold_in_qac0 (c C : ℕ) :
    ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ (n k : ℕ), k ≤ C * (Nat.log 2 n + 1) ^ c →
        ∃ (a : ℕ) (Circ : LayeredCircuit (n + a + 1)),
          Circ.IsOver QACGateSet ∧ Circ.depth ≤ D ∧ Circ.size ≤ s n ∧
          CleanComputes Circ (Cslib.threshold n k) := by
  let C' : ℕ := 8 * (C ^ 2 + 1)
  let logB (n : ℕ) : ℕ := Nat.log 2 n + 1
  have hlog_poly : PolynomiallyBounded logB := polynomiallyBounded_log_add_one
  let L (n : ℕ) : ℕ := C' * (logB n) ^ (2 * c + 1)
  have hL_poly : PolynomiallyBounded L :=
    (PolynomiallyBounded.const C').mul (hlog_poly.pow (2 * c + 1))
  obtain ⟨Dsym, ssym, hssym_poly, hsymC⟩ := fct_polylog_sym_in_ac0_polylog (2 * c + 1) C'
  let dFan : ℕ := 2 * c + 1 + C' + 2
  obtain ⟨Df, sf, hsf_poly, hsf⟩ := cor_poly_log_fan dFan (by omega)
  let shift : ℕ := 2 ^ (C' + 1)
  let n' (n : ℕ) : ℕ := n + shift
  let sf' (n : ℕ) : ℕ := sf (n' n)
  have hsf'_poly : PolynomiallyBounded sf' :=
    hsf_poly.comp (PolynomiallyBounded.id.add (PolynomiallyBounded.const shift))
  have hL_le_pow : ∀ n : ℕ, L n ≤ (Nat.log 2 (n' n) + 1) ^ dFan := fun n =>
    const_mul_log_pow_le_shift C' (2 * c + 1) dFan (C' + 1) n (by omega)
      (by dsimp only [dFan]; omega)
  let sTop (n : ℕ) : ℕ :=
    3 * n * (sf' n + L n + 2) + 3 * (L n + 1) * (ssym n + 5 * n + 8 * L n + 4) + 10
  have hsTop_poly : PolynomiallyBounded sTop := by
    have h1 := ((hsf'_poly.add hL_poly).add (PolynomiallyBounded.const 2))
    have h2 := hL_poly.add (PolynomiallyBounded.const 1)
    have h3 := ((hssym_poly.add ((PolynomiallyBounded.const 5).mul PolynomiallyBounded.id)).add
      ((PolynomiallyBounded.const 8).mul hL_poly)).add (PolynomiallyBounded.const 4)
    exact ((((PolynomiallyBounded.const 3).mul PolynomiallyBounded.id).mul h1).add
      (((PolynomiallyBounded.const 3).mul h2).mul h3)).add (PolynomiallyBounded.const 10)
  refine ⟨2 * Df + 2 * (Dsym + 6) + 3, sTop, hsTop_poly, fun n k hk => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨0, LayeredCircuit.ofGate (placedNot (Fin.last (n + 0))),
      LayeredCircuit.isOver_ofGate (placedNot_mem_QACGateSet _),
      by rw [LayeredCircuit.depth_ofGate]; omega, ?_, ?_⟩
    · have h3n : 6 * n ≤ 3 * n * (sf' n + L n + 2) := by nlinarith
      simp only [LayeredCircuit.size_eq_gateCount_add, LayeredCircuit.gateCount_ofGate, sTop]; omega
    · rw [cleanComputes_iff]; intro x b
      rw [LayeredCircuit.run_eq_eval_ket, LayeredCircuit.eval_ofGate, placedNot_eval_ket,
        Function.update_self, Function.update_idem]
      simp [Cslib.threshold_apply]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hL_ge : 8 * (k ^ 2 + 1) * logB n ≤ L n := by
      have hk2 : k ^ 2 + 1 ≤ (C ^ 2 + 1) * (logB n) ^ (2 * c) := by
        have h1 : k ^ 2 ≤ C ^ 2 * (logB n) ^ (2 * c) := by
          calc k ^ 2 ≤ (C * (logB n) ^ c) ^ 2 := Nat.pow_le_pow_left hk 2
            _ = C ^ 2 * (logB n) ^ (2 * c) := by rw [mul_pow, ← pow_mul, mul_comm c 2]
        have h2 : 1 ≤ (logB n) ^ (2 * c) := Nat.pow_pos (Nat.succ_pos _)
        nlinarith
      calc 8 * (k ^ 2 + 1) * logB n
          ≤ 8 * ((C ^ 2 + 1) * (logB n) ^ (2 * c)) * logB n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hk2)
        _ = L n := by dsimp only [L, C']; rw [pow_succ]; ring
    let g (m : Fin (L n + 1)) (x : BitString n) : Bool :=
      decide (k ≤ m.1) && Cslib.threshold m.1 k
        (fun ℓ : Fin m.1 => decide (∃ i : Fin n, i.1 % m.1 = ℓ.1 ∧ x i = true))
    have hbranch : ∀ m : Fin (L n + 1),
        ∃ (am : ℕ) (Cm : LayeredCircuit (n + am + 1)),
          Cm.IsOver QACGateSet ∧ Cm.depth ≤ Dsym + 6 ∧
          Cm.gateCount ≤ ssym n + 4 * n + 6 * L n ∧ am ≤ ssym n + L n ∧
          CleanComputes Cm (g m) := by
      intro m
      by_cases hkm : k ≤ m.1
      · have hm_pos : 0 < m.1 := by omega
        have hm_le : m.1 ≤ C' * (Nat.log 2 n + 1) ^ (2 * c + 1) := by
          have hm2 := m.2; dsimp only [L, logB] at hm2; omega
        obtain ⟨aOut, C_out, hOB, hOd, hOs, hOclean⟩ :=
          hsymC n m.1 hm_le (Cslib.threshold m.1 k) (Cslib.isSymmetric_threshold k)
        let bucket : Fin n → Fin m.1 := fun i => ⟨i.1 % m.1, Nat.mod_lt _ hm_pos⟩
        obtain ⟨Cm, hCmB, hCmD, hCmG, hCmClean⟩ :=
          clean_compose_disjoint_or bucket C_out hOB hOclean
        have hO_g : C_out.gateCount ≤ ssym n :=
          le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hOs
        have hO_a : aOut ≤ ssym n :=
          le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hOs
        refine ⟨m.1 + aOut, Cm, hCmB, by omega, by omega, by omega, ?_⟩
        have hgeq : (fun x => Cslib.threshold m.1 k (fun ℓ : Fin m.1 =>
            decide (∃ i : Fin n, bucket i = ℓ ∧ x i = true))) = g m := by
          funext x
          simp only [g, decide_eq_true hkm, Bool.true_and]
          congr 1; funext ℓ; apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, bucket, Fin.ext_iff]
        rwa [hgeq] at hCmClean
      · refine ⟨0, LayeredCircuit.empty (n + 0 + 1), LayeredCircuit.isOver_empty _, by simp,
          by simp, by simp, ?_⟩
        rw [cleanComputes_iff]; intro x b
        simp [g, hkm, LayeredCircuit.run_eq_eval_ket]
    choose aFam CFam hFamB hFamD hFamG hFamA hFamClean using hbranch
    obtain ⟨aF, F, hFB, hFd, hFs, hFclean⟩ := hsf (n' n) (L n) (hL_le_pow n)
    obtain ⟨aTot, Cor, hCorB, hCorD, hCorG, haTot_le, hCorClean⟩ :=
      clean_or_of_clean_family (L := L n + 1) CFam hFamB hFamClean F hFB hFclean
    have hthr_eq : (fun x : BitString n => decide (∃ m : Fin (L n + 1), g m x = true)) =
        Cslib.threshold n k := by
      funext x
      rw [threshold_eq_or_mod_hash hk1 hL_ge x]
      apply Bool.eq_iff_iff.mpr
      simp [g]
    rw [hthr_eq] at hCorClean
    refine ⟨aTot, Cor, hCorB, ?_, ?_, hCorClean⟩
    · have hsup : (Finset.univ.sup fun m : Fin (L n + 1) => (CFam m).depth) ≤ Dsym + 6 :=
        Finset.sup_le fun m _ => hFamD m
      omega
    · have hFg : F.gateCount ≤ sf' n :=
        le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hFs
      have haF_le : aF ≤ sf' n :=
        le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hFs
      have hsumG : ∑ m : Fin (L n + 1), (CFam m).gateCount ≤
          (L n + 1) * (ssym n + 4 * n + 6 * L n) := by
        calc ∑ m : Fin (L n + 1), (CFam m).gateCount
            ≤ ∑ _m : Fin (L n + 1), (ssym n + 4 * n + 6 * L n) :=
              Finset.sum_le_sum fun m _ => hFamG m
          _ = (L n + 1) * (ssym n + 4 * n + 6 * L n) := by simp
      have hsumA : ∑ m : Fin (L n + 1), aFam m ≤ (L n + 1) * (ssym n + L n) := by
        calc ∑ m : Fin (L n + 1), aFam m
            ≤ ∑ _m : Fin (L n + 1), (ssym n + L n) := Finset.sum_le_sum fun m _ => hFamA m
          _ = (L n + 1) * (ssym n + L n) := by simp
      rw [LayeredCircuit.size_eq_gateCount_add]
      have h1 : n * F.gateCount ≤ n * sf' n := Nat.mul_le_mul_left n hFg
      have h2 : n * aF ≤ n * sf' n := Nat.mul_le_mul_left n haF_le
      have h3 : n * ((L n + 1) - 1) = n * L n := by simp
      dsimp only [sTop]; nlinarith

/-- Language-level form of **Lemma `lem:polylog_threshold_in_qac0`**: for any polylogarithmically
bounded threshold schedule `k : ℕ → ℕ`, the threshold language `Th_{≥ k(n)}` belongs to `EQAC0`. -/
theorem threshold_polylog_mem_EQAC0 (k : ℕ → ℕ)
    (hk : ∃ c C : ℕ, ∀ n, k n ≤ C * (Nat.log 2 n + 1) ^ c) :
    ({x : List Bool | Cslib.threshold x.length (k x.length) (fun i => x[i.1]'i.2) = true} :
      Language Bool) ∈ EQAC0 := by
  obtain ⟨c, C, hkc⟩ := hk
  obtain ⟨D, s, hs_poly, hC⟩ := lem_polylog_threshold_in_qac0 c C
  let L : Language Bool :=
    {x : List Bool | Cslib.threshold x.length (k x.length) (fun i => x[i.1]'i.2) = true}
  change L ∈ EQAC0
  refine mem_exactQClass_iff.mpr ⟨D, s, hs_poly, fun n => ?_⟩
  obtain ⟨a, Circ, hB, hd, hsz, hclean⟩ := hC n (k n) (hkc n)
  refine ⟨a, Circ, hB, hd, hsz, ?_⟩
  have hslice : L.slice n = Cslib.threshold n (k n) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [Language.slice_eq_true_iff]
    change Cslib.threshold (List.ofFn x).length (k (List.ofFn x).length)
      (fun i => (List.ofFn x)[i.1]'i.2) = true ↔ Cslib.threshold n (k n) x = true
    have hwt : weight (fun i : Fin (List.ofFn x).length => (List.ofFn x)[i.1]'i.2) = weight x := by
      rw [weight, weight]
      refine Finset.card_bij
        (fun i _ => (⟨i.1, lt_of_lt_of_eq i.2 List.length_ofFn⟩ : Fin n))
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simpa [List.getElem_ofFn] using hi)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j hj => ⟨⟨j.1, by simp⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa [List.getElem_ofFn] using hj, Fin.ext rfl⟩)
    rw [Cslib.threshold_apply, Cslib.threshold_apply, hwt, List.length_ofFn]
  rw [hslice]
  exact hclean.exactlyDecides

/-! ### Clean Exact Hamming Weight for Polylog/Co-Polylog Weights & `SymAC^0 ⊆ EQAC^0` -/

/-- Clean exact `QAC^0` circuits for `EX_k` whenever `k ≤ C * (log n + 1)^c` or
`n - C * (log n + 1)^c ≤ k`. -/
theorem clean_exactWeight_polylog (c C : ℕ) :
    ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ (n k : ℕ),
        (k ≤ C * (Nat.log 2 n + 1) ^ c ∨ n - C * (Nat.log 2 n + 1) ^ c ≤ k) →
        ∃ (a : ℕ) (Circ : LayeredCircuit (n + a + 1)),
          Circ.IsOver QACGateSet ∧ Circ.depth ≤ D ∧ Circ.size ≤ s n ∧
          CleanComputes Circ (exactWeightFn n k) := by
  obtain ⟨dT, sT, hsT_poly, hT⟩ := lem_polylog_threshold_in_qac0 c (C + 2)
  have hT_both : ∀ (n k : ℕ),
      (k ≤ C * (Nat.log 2 n + 1) ^ c + 1 ∨ n - C * (Nat.log 2 n + 1) ^ c ≤ k) →
      ∃ (a : ℕ) (Circ : LayeredCircuit (n + a + 1)),
        Circ.IsOver QACGateSet ∧ Circ.depth ≤ dT + 3 ∧ Circ.size ≤ sT n + 2 * n + 2 ∧
        CleanComputes Circ (Cslib.threshold n k) := by
    intro n k hrange
    have hK_le : C * (Nat.log 2 n + 1) ^ c + 1 ≤ (C + 2) * (Nat.log 2 n + 1) ^ c := by
      have hpos : 1 ≤ (Nat.log 2 n + 1) ^ c := Nat.pow_pos (Nat.succ_pos _)
      nlinarith
    rcases hrange with hlo | hhi
    · obtain ⟨a, Circ, hB, hd, hsz, hc⟩ := hT n k (hlo.trans hK_le)
      exact ⟨a, Circ, hB, by omega, by omega, hc⟩
    · by_cases hkn : n < k
      · refine ⟨0, LayeredCircuit.empty (n + 0 + 1), LayeredCircuit.isOver_empty _, by simp,
          by simp [LayeredCircuit.size_eq_gateCount_add]; omega, ?_⟩
        rw [cleanComputes_iff]; intro x b
        have hf : Cslib.threshold n k x = false := by
          rw [Cslib.threshold_apply, decide_eq_false_iff_not]
          have := weight_le_length x; omega
        simp [hf, LayeredCircuit.run_eq_eval_ket]
      · let j := n - k
        have hj1 : j + 1 ≤ (C + 2) * (Nat.log 2 n + 1) ^ c := by omega
        obtain ⟨a, Circ0, hB0, hd0, hsz0, hc0⟩ := hT n (j + 1) hj1
        obtain ⟨Circ1, hB1, hd1, hg1, hc1⟩ := clean_neg_inputs hB0 hc0
        obtain ⟨Circ2, hB2, hd2, hg2, hc2⟩ := clean_not_output hB1 hc1
        refine ⟨a, Circ2, hB2, by omega, ?_, ?_⟩
        · have h0a : n + a + 1 + Circ0.gateCount ≤ sT n := by
            rw [LayeredCircuit.size_eq_gateCount_add] at hsz0; omega
          rw [LayeredCircuit.size_eq_gateCount_add]; omega
        · have heq : (fun x : BitString n => !Cslib.threshold n (j + 1) (fun i => !x i)) =
              Cslib.threshold n k := by
            funext x
            have hwt_not : weight (fun i => !x i) + weight x = n := by
              rw [weight, weight]
              have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => (!x i) = true)
                  (Finset.univ.filter fun i : Fin n => x i = true) := by
                rw [Finset.disjoint_left]; intro i h1 h2
                have h1' := (Finset.mem_filter.mp h1).2
                have h2' := (Finset.mem_filter.mp h2).2
                simp [h2'] at h1'
              rw [← Finset.card_union_of_disjoint hdisj]
              have hun : (Finset.univ.filter fun i : Fin n => (!x i) = true) ∪
                  (Finset.univ.filter fun i : Fin n => x i = true) = Finset.univ := by
                ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                cases x i <;> simp
              rw [hun, Finset.card_univ, Fintype.card_fin]
            rw [Cslib.threshold_apply, Cslib.threshold_apply]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
            omega
          rwa [heq] at hc2
  let sEX (n : ℕ) : ℕ := 6 * (sT n + 2 * n + 2) + 4 * n + 10
  have hsEX_poly : PolynomiallyBounded sEX := by
    have h1 := (hsT_poly.add ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id)).add
      (PolynomiallyBounded.const 2)
    exact (((PolynomiallyBounded.const 6).mul h1).add
      ((PolynomiallyBounded.const 4).mul PolynomiallyBounded.id)).add (PolynomiallyBounded.const 10)
  refine ⟨2 * (dT + 4) + 3, sEX, hsEX_poly, fun n k hrange => ?_⟩
  have hr1 : k ≤ C * (Nat.log 2 n + 1) ^ c + 1 ∨ n - C * (Nat.log 2 n + 1) ^ c ≤ k :=
    hrange.imp (by omega) id
  have hr2 : k + 1 ≤ C * (Nat.log 2 n + 1) ^ c + 1 ∨ n - C * (Nat.log 2 n + 1) ^ c ≤ k + 1 :=
    hrange.imp (by omega) (by omega)
  obtain ⟨a₁, C₁, h1B, h1d, h1s, h1c⟩ := hT_both n k hr1
  obtain ⟨a₂, C₂0, h20B, h20d, h20s, h20c⟩ := hT_both n (k + 1) hr2
  obtain ⟨C₂, h2B, h2d, h2g, h2c⟩ := clean_not_output h20B h20c
  obtain ⟨Cand, hAB, hAd, hAg, hAc⟩ := clean_and_two h1B h2B h1c h2c
  refine ⟨n + a₁ + a₂ + 2, Cand, hAB, ?_, ?_, ?_⟩
  · have : max C₁.depth C₂.depth ≤ dT + 4 := max_le (by omega) (by omega)
    omega
  · have h1g : C₁.gateCount ≤ sT n + 2 * n + 2 :=
      le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) h1s
    have h1a : a₁ ≤ sT n + 2 * n + 2 :=
      le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) h1s
    have h20g : C₂0.gateCount ≤ sT n + 2 * n + 2 :=
      le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) h20s
    have h2a : a₂ ≤ sT n + 2 * n + 2 :=
      le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) h20s
    rw [LayeredCircuit.size_eq_gateCount_add]; dsimp only [sEX]; omega
  · have heq : (fun x : BitString n => Cslib.threshold n k x && !Cslib.threshold n (k + 1) x) =
        exactWeightFn n k := by
      funext x; apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.not_eq_true', Cslib.threshold_apply, decide_eq_true_eq,
        decide_eq_false_iff_not, exactWeightFn_eq_true_iff]
      omega
    rwa [heq] at hAc

/-- Every language `L ∈ SymAC0` is cleanly computed by a constant-depth polynomial-size family of
`QAC` circuits. -/
theorem clean_of_mem_SymAC0 {L : Language Bool} (hL : L ∈ SymAC0) :
    ∃ (D : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧
      ∀ n : ℕ, ∃ (a : ℕ) (Circ : LayeredCircuit (n + a + 1)),
        Circ.IsOver QACGateSet ∧ Circ.depth ≤ D ∧ Circ.size ≤ s n ∧
        CleanComputes Circ (L.slice n) := by
  obtain ⟨hAC0, hsym⟩ := mem_SymAC0_iff.mp hL
  obtain ⟨c, C, hmid⟩ := (thm_symAC0characterization L hsym).mp hAC0
  obtain ⟨dEX, sEX, hsEX_poly, hEX⟩ := clean_exactWeight_polylog c C
  let K (n : ℕ) : ℕ := C * (Nat.log 2 n + 1) ^ c
  let logB (n : ℕ) : ℕ := Nat.log 2 n + 1
  have hlog_poly : PolynomiallyBounded logB := polynomiallyBounded_log_add_one
  have hK_poly : PolynomiallyBounded K := (PolynomiallyBounded.const C).mul (hlog_poly.pow c)
  let M (n : ℕ) : ℕ := 2 * K n + 2
  have hM_poly : PolynomiallyBounded M :=
    ((PolynomiallyBounded.const 2).mul hK_poly).add (PolynomiallyBounded.const 2)
  let dFan : ℕ := c + 2 * C + 4
  obtain ⟨Df, sf, hsf_poly, hsf⟩ := cor_poly_log_fan dFan (by omega)
  let shift : ℕ := 2 ^ (2 * C + 3)
  let n' (n : ℕ) : ℕ := n + shift
  let sf' (n : ℕ) : ℕ := sf (n' n)
  have hsf'_poly : PolynomiallyBounded sf' :=
    hsf_poly.comp (PolynomiallyBounded.id.add (PolynomiallyBounded.const shift))
  have hM_le_pow : ∀ n : ℕ, M n ≤ (Nat.log 2 (n' n) + 1) ^ dFan := fun n => by
    have h1 : 1 ≤ (Nat.log 2 n + 1) ^ c := Nat.pow_pos (Nat.succ_pos _)
    calc M n = 2 * C * (Nat.log 2 n + 1) ^ c + 2 := by dsimp only [M, K]; ring
      _ ≤ (2 * C + 2) * (Nat.log 2 n + 1) ^ c := by nlinarith
      _ ≤ (Nat.log 2 (n' n) + 1) ^ dFan :=
          const_mul_log_pow_le_shift (2 * C + 2) c dFan (2 * C + 3) n (by omega)
            (by dsimp only [dFan]; omega)
  let sTop (n : ℕ) : ℕ :=
    3 * n * (sf' n + M n + 2) + 3 * M n * (sEX n + 2) + 10
  have hsTop_poly : PolynomiallyBounded sTop := by
    have h1 := (hsf'_poly.add hM_poly).add (PolynomiallyBounded.const 2)
    have h2 := hsEX_poly.add (PolynomiallyBounded.const 2)
    exact ((((PolynomiallyBounded.const 3).mul PolynomiallyBounded.id).mul h1).add
      (((PolynomiallyBounded.const 3).mul hM_poly).mul h2)).add (PolynomiallyBounded.const 10)
  refine ⟨2 * Df + 2 * dEX + 4, sTop, hsTop_poly, fun n => ?_⟩
  let stdStr (w : ℕ) : BitString n := fun i => decide (i.1 < w)
  have hwt_std : ∀ w : ℕ, w ≤ n → weight (stdStr w) = w := fun w hw => by
    rw [weight]
    refine (Finset.card_bij
      (fun i hi => (⟨i.1, of_decide_eq_true (Finset.mem_filter.mp hi).2⟩ : Fin w))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true j.2⟩,
        Fin.ext rfl⟩)).trans (Fintype.card_fin w)
  let vMid : Bool := if K n ≤ n - K n then L.slice n (stdStr (K n)) else false
  let wOf (j : Fin (M n)) : ℕ :=
    if j.1 ≤ K n then j.1 else n - (j.1 - (K n + 1))
  have hwOf_range : ∀ j : Fin (M n), wOf j ≤ K n ∨ n - K n ≤ wOf j := fun j => by
    dsimp only [wOf]
    split_ifs with hj
    · exact Or.inl hj
    · right; have hj2 := j.2; dsimp only [M] at hj2; omega
  have hsEX_ge : n + 1 ≤ sEX n := by
    obtain ⟨a0, C0, _, _, hs0, _⟩ := hEX n 0 (Or.inl (Nat.zero_le _))
    rw [LayeredCircuit.size_eq_gateCount_add] at hs0; omega
  let target (j : Fin (M n)) (x : BitString n) : Bool :=
    if wOf j ≤ n ∧ L.slice n (stdStr (wOf j)) ≠ vMid then exactWeightFn n (wOf j) x else false
  have hEach : ∀ j : Fin (M n),
      ∃ (aj : ℕ) (Cj : LayeredCircuit (n + aj + 1)),
        Cj.IsOver QACGateSet ∧ Cj.depth ≤ dEX ∧ Cj.size ≤ sEX n ∧
        CleanComputes Cj (target j) := by
    intro j
    by_cases hcond : wOf j ≤ n ∧ L.slice n (stdStr (wOf j)) ≠ vMid
    · obtain ⟨aj, Cj, hB, hd, hsz, hc⟩ := hEX n (wOf j) (hwOf_range j)
      refine ⟨aj, Cj, hB, hd, hsz, ?_⟩
      have hteq : target j = exactWeightFn n (wOf j) := funext fun x => ite_eq_left hcond
      rwa [hteq]
    · refine ⟨0, LayeredCircuit.empty (n + 0 + 1), LayeredCircuit.isOver_empty _, by simp,
        by simp [LayeredCircuit.size_eq_gateCount_add]; omega, ?_⟩
      have hteq : target j = fun _ => false := funext fun x => ite_eq_right hcond
      rw [hteq, cleanComputes_iff]; intro x b
      simp [LayeredCircuit.run_eq_eval_ket]
  choose aFam CFam hFamB hFamD hFamS hFamClean using hEach
  obtain ⟨aF, F, hFB, hFd, hFs, hFclean⟩ :=
    hsf (n' n) (M n - 1) ((Nat.sub_le (M n) 1).trans (hM_le_pow n))
  obtain ⟨aTot, Cor, hCorB, hCorD, hCorG, haTot_le, hCorClean⟩ :=
    clean_or_of_clean_family (L := M n) CFam hFamB hFamClean F hFB hFclean
  have hOr_eq : (fun x : BitString n => decide (∃ j : Fin (M n), target j x = true)) =
      (fun x : BitString n => L.slice n x != vMid) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, bne_iff_ne]
    constructor
    · rintro ⟨j, hj⟩
      dsimp only [target] at hj
      split_ifs at hj with hcond
      have hw := exactWeightFn_eq_true_iff.mp hj
      have hsame := hsym n x (stdStr (wOf j)) (hw.trans (hwt_std (wOf j) hcond.1).symm)
      rw [hsame]; exact hcond.2
    · intro hne
      by_cases hlo : weight x ≤ K n
      · refine ⟨⟨weight x, by dsimp only [M]; omega⟩, ?_⟩
        have hw : wOf ⟨weight x, by dsimp only [M]; omega⟩ = weight x := by simp [wOf, hlo]
        have hsame : L.slice n (stdStr (weight x)) = L.slice n x :=
          hsym n (stdStr (weight x)) x (hwt_std (weight x) (weight_le_length x))
        simp [target, hw, weight_le_length x, hsame, hne, exactWeightFn_eq_true_iff]
      · by_cases hhi : n - K n ≤ weight x
        · have hidx : K n + 1 + (n - weight x) < M n := by dsimp only [M]; omega
          refine ⟨⟨K n + 1 + (n - weight x), hidx⟩, ?_⟩
          have hw : wOf ⟨K n + 1 + (n - weight x), hidx⟩ = weight x := by
            dsimp only [wOf]
            have hnot : ¬(K n + 1 + (n - weight x) ≤ K n) := by omega
            simp only [hnot, ↓reduceIte]
            have := weight_le_length x; omega
          have hsame : L.slice n (stdStr (weight x)) = L.slice n x :=
            hsym n (stdStr (weight x)) x (hwt_std (weight x) (weight_le_length x))
          simp [target, hw, weight_le_length x, hsame, hne, exactWeightFn_eq_true_iff]
        · exfalso; apply hne
          have hKn : K n ≤ n - K n := by omega
          have hKn' : C * (Nat.log 2 n + 1) ^ c ≤ weight x := by dsimp only [K] at hlo; omega
          have hKn'' : weight x ≤ n - C * (Nat.log 2 n + 1) ^ c := by dsimp only [K] at hhi; omega
          have hmid_val := hmid n x (stdStr (K n)) hKn' hKn''
            (by rw [hwt_std (K n) (by omega)])
            (by rw [hwt_std (K n) (by omega)]; dsimp only [K] at hKn ⊢; omega)
          simp only [vMid, hKn, ↓reduceIte]
          exact hmid_val
  rw [hOr_eq] at hCorClean
  have hFg : F.gateCount ≤ sf' n := le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) hFs
  have haF_le : aF ≤ sf' n := le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) hFs
  have hsumG : ∑ j : Fin (M n), (CFam j).gateCount ≤ M n * sEX n := by
    calc ∑ j : Fin (M n), (CFam j).gateCount
        ≤ ∑ _j : Fin (M n), sEX n :=
          Finset.sum_le_sum fun j _ =>
            le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]) (hFamS j)
      _ = M n * sEX n := by simp
  have hsumA : ∑ j : Fin (M n), aFam j ≤ M n * sEX n := by
    calc ∑ j : Fin (M n), aFam j
        ≤ ∑ _j : Fin (M n), sEX n :=
          Finset.sum_le_sum fun j _ =>
            le_trans (by simp [LayeredCircuit.size_eq_gateCount_add]; omega) (hFamS j)
      _ = M n * sEX n := by simp
  have hsup : (Finset.univ.sup fun j : Fin (M n) => (CFam j).depth) ≤ dEX :=
    Finset.sup_le fun j _ => hFamD j
  have hCorSize : Cor.size + 1 ≤ sTop n := by
    rw [LayeredCircuit.size_eq_gateCount_add]
    have h1 : n * F.gateCount ≤ n * sf' n := Nat.mul_le_mul_left n hFg
    have h2 : n * aF ≤ n * sf' n := Nat.mul_le_mul_left n haF_le
    have h3 : n * (M n - 1) ≤ n * M n := Nat.mul_le_mul_left n (Nat.sub_le _ _)
    dsimp only [sTop]; nlinarith
  cases hv : vMid with
  | false =>
    refine ⟨aTot, Cor, hCorB, by omega, by omega, ?_⟩
    have hf : (fun x : BitString n => L.slice n x != false) = L.slice n := by
      funext x; simp
    rwa [hv, hf] at hCorClean
  | true =>
    obtain ⟨Cor', hB', hd', hg', hc'⟩ := clean_not_output hCorB hCorClean
    refine ⟨aTot, Cor', hB', by omega, ?_, ?_⟩
    · have : Cor'.size ≤ Cor.size + 1 := by simp only [LayeredCircuit.size_eq_gateCount_add]; omega
      omega
    · have hf : (fun x : BitString n => !(L.slice n x != true)) = L.slice n := by
        funext x; cases L.slice n x <;> rfl
      rwa [hv, hf] at hc'

/-- **Corollary `cor:sym_ac0_in_qac0`** (`arXiv:2601.03243`, §3.2):
$\mathsf{SymAC}^0 \subseteq \mathsf{EQAC}^0$. -/
theorem cor_sym_ac0_in_qac0 : SymAC0 ⊆ EQAC0 := by
  intro L hL
  obtain ⟨D, s, hs_poly, hC⟩ := clean_of_mem_SymAC0 hL
  rw [mem_exactQClass_iff]
  refine ⟨D, s, hs_poly, fun n => ?_⟩
  obtain ⟨a, Circ, hB, hd, hsz, hc⟩ := hC n
  exact ⟨a, Circ, hB, hd, hsz, hc.exactlyDecides⟩

/-- **Theorem `thm:symac0`** (`arXiv:2601.03243`, §1):
every symmetric function in $\mathsf{AC}^0$ can be exactly computed in $\mathsf{QAC}^0$
($\mathsf{SymAC}^0 \subseteq \mathsf{EQAC}^0$). -/
theorem thm_symac0 : SymAC0 ⊆ EQAC0 := cor_sym_ac0_in_qac0

end Papers.arxiv_2601_03243
