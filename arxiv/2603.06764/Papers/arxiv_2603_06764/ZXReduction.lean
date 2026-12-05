module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov, Aleks Kissinger, "Efficient
   Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus", arXiv:2603.06764,
   https://arxiv.org/abs/2603.06764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06764.Contraction
public import Papers.arxiv_2603_06764.ZXRewrites

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed ZX-Diagram Simplification and Phase-Gadget Rank-Decomposition

Formalization of the ZX-calculus simplification invariants and the phase-gadget rank-decomposition
construction used in Corollary `t-count-corollary` (`\label{t-count-corollary}`, `main.tex:338-347`)
of Fedor Kuyanov and Aleks Kissinger, *Efficient Classical Simulation of Low-Rank-Width Quantum
Circuits Using ZX-Calculus* (`arXiv:2603.06764`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2603_06764.nonCliffordCard`: number of non-Clifford spiders in a closed
  graph-like ZX-diagram.
* `Papers.arxiv_2603_06764.IsGadgetLeaf`: a non-Clifford degree-`1` spider whose unique neighbor
  is Pauli.
* `Papers.arxiv_2603_06764.IsGadgetReduced`: closed graph-like ZX-diagram with no proper Clifford
  (`±π / 2`) spiders and with every Pauli spider attached to a phase-gadget leaf.

## Main results

* `Papers.arxiv_2603_06764.exists_gadgetReduced`: every closed graph-like ZX-diagram reduces via
  local complementation, pivoting, isolated-vertex deletion, and phase unfusing to a gadget-reduced
  diagram preserving `evalUnnorm` up to an explicit scalar and not increasing `nonCliffordCard`.
* `Papers.arxiv_2603_06764.IsGadgetReduced.card_le_two_mul_nonCliffordCard`: a gadget-reduced
  diagram with `t'` non-Clifford spiders has at most `2 * t'` vertices.
* `Papers.arxiv_2603_06764.IsGadgetReduced.exists_phaseGadget_binTree`: any nonempty
  gadget-reduced diagram admits a partitioning `BinTree` whose prefix cuts have rank at most
  `t' / 2` and whose `treeFlops` is at most `8 * t' * 2 ^ (t' / 2)`.
-/

public section

namespace Papers.arxiv_2603_06764

open Cslib.Circuits.Frontier.Carving GraphLikeZX Matrix

/-! ### Gadget-Reduced Closed Graph-Like ZX-Diagrams -/

/-- Number of non-Clifford spiders in a closed graph-like ZX-diagram `D` on `Fin m`. -/
noncomputable def nonCliffordCard {m : ℕ} (D : GraphLikeZX (Fin m)) : ℕ :=
  let _ : DecidablePred (fun v : Fin m => IsCliffordPhase (D.phase v)) :=
    fun _ => Classical.propDecidable _
  (Finset.univ.filter fun v : Fin m => ¬ IsCliffordPhase (D.phase v)).card

/-- A vertex `ℓ` is a **phase-gadget leaf** in `D` if `ℓ` has non-Clifford phase and has a unique
neighbor `p`, which is a Pauli spider (`IsPauliPhase (D.phase p)`). -/
def IsGadgetLeaf {m : ℕ} (D : GraphLikeZX (Fin m)) (ℓ : Fin m) : Prop :=
  ¬ IsCliffordPhase (D.phase ℓ) ∧
    ∃ p : Fin m, IsPauliPhase (D.phase p) ∧ ∀ w, D.graph.Adj ℓ w ↔ w = p

/-- Number of phase-gadget leaves in `D`. -/
noncomputable def gadgetLeafCard {m : ℕ} (D : GraphLikeZX (Fin m)) : ℕ :=
  let _ := Classical.propDecidable
  (Finset.univ.filter fun v : Fin m => IsGadgetLeaf D v).card

/-- A closed graph-like ZX-diagram `D` is **gadget-reduced** (`main.tex:344`) if no proper Clifford
spiders (`±π / 2`) remain and every Pauli spider is adjacent to at least one phase-gadget leaf. -/
structure IsGadgetReduced {m : ℕ} (D : GraphLikeZX (Fin m)) : Prop where
  /-- Every Clifford spider is Pauli (no `±π / 2` spiders remain). -/
  no_proper_clifford : ∀ v : Fin m, IsCliffordPhase (D.phase v) → IsPauliPhase (D.phase v)
  /-- Every Pauli spider has an adjacent phase-gadget leaf. -/
  pauli_has_gadget_leaf : ∀ p : Fin m, IsPauliPhase (D.phase p) →
    ∃ ℓ : Fin m, IsGadgetLeaf D ℓ ∧ D.graph.Adj p ℓ

/-- Every empty (`m = 0`) closed graph-like ZX-diagram has `evalUnnorm = 1`. -/
theorem evalUnnorm_empty {m : ℕ} (hm : m = 0) (D : GraphLikeZX (Fin m)) :
    D.evalUnnorm = 1 := by
  subst hm
  classical
  rw [evalUnnorm_eq_sum]
  have huniq : (Finset.univ : Finset (Fin 0 → ZMod 2)) = {Fin.elim0} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
  rw [huniq, Finset.sum_singleton, subdiagramWeight_eq, edgePhase_eq]
  have hfin0 : (∏ v : Fin 0, phaseFactor (D.phase v) (Fin.elim0 v)) = 1 := by simp
  rw [hfin0, one_mul]
  refine Finset.prod_eq_one fun e _ => ?_
  induction e using Sym2.ind with | _ a _ => exact Fin.elim0 a

private lemma gadgetLeafCard_le_nonCliffordCard {m : ℕ} (D : GraphLikeZX (Fin m)) :
    gadgetLeafCard D ≤ nonCliffordCard D := by
  classical
  unfold gadgetLeafCard nonCliffordCard
  refine Finset.card_le_card fun v hv => ?_
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨Finset.mem_univ _, hv.2.1⟩

/-- Reindexing preserves `nonCliffordCard`. -/
theorem nonCliffordCard_reindex {V : Type*} [Fintype V] {m : ℕ}
    (D : GraphLikeZX V) (e : V ≃ Fin m) :
    nonCliffordCard (D.reindex e) =
      (let _ : DecidablePred (fun v : V => IsCliffordPhase (D.phase v)) :=
         fun _ => Classical.propDecidable _
       (Finset.univ.filter fun v : V => ¬ IsCliffordPhase (D.phase v)).card) := by
  classical
  unfold nonCliffordCard
  refine Finset.card_bij (fun w _ => e.symm w)
    (fun w hw => ?_) (fun _ _ _ _ h => e.symm.injective h) (fun v hv => ?_)
  · rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ _, by simpa [GraphLikeZX.reindex_phase] using hw.2⟩
  · rw [Finset.mem_filter] at hv
    refine ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply v⟩
    simpa [GraphLikeZX.reindex_phase] using hv.2

/-! ### Phase 1: Elimination of Proper Clifford (`±π / 2`) Spiders via Local Complementation -/

private lemma reducePhase1 : ∀ (m : ℕ) (D : GraphLikeZX (Fin m)),
    ∃ (m' : ℕ) (D' : GraphLikeZX (Fin m')) (c : ℂ),
      D.evalUnnorm = c * D'.evalUnnorm ∧
      nonCliffordCard D' ≤ nonCliffordCard D ∧
      (∀ v : Fin m', IsCliffordPhase (D'.phase v) → IsPauliPhase (D'.phase v)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro D
    classical
    by_cases hex : ∃ u : Fin m, IsProperCliffordPhase (D.phase u)
    · rcases hex with ⟨u, hu⟩
      obtain ⟨s, hs, hexp⟩ := isProperCliffordPhase_exp_eq hu
      let V' := {v : Fin m // v ≠ u}
      let D1 : GraphLikeZX V' := D.localComplement u s
      let e : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
      let D2 : GraphLikeZX (Fin (Fintype.card V')) := D1.reindex e
      have hcard_lt : Fintype.card V' < m := by
        have h1 : Fintype.card V' = Fintype.card (Fin m) - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        rw [h1, Fintype.card_fin]
        exact Nat.sub_lt (Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ u)) Nat.one_pos
      have heval : D.evalUnnorm =
          (((Real.sqrt 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((s * (Real.pi / 4) : ℝ) : ℂ))) *
            D2.evalUnnorm := by
        rw [evalUnnorm_localComplement D u s hs hexp]
        congr 1
        exact (evalUnnorm_reindex D1 e).symm
      have hnc : nonCliffordCard D2 ≤ nonCliffordCard D := by
        rw [nonCliffordCard_reindex D1 e]
        unfold nonCliffordCard
        refine Finset.card_le_card_of_injOn Subtype.val (fun v hv => ?_)
          (fun _ _ _ _ h => Subtype.ext h)
        have hv' := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcl => hv' ?_⟩)
        exact (isCliffordPhase_localComplement_iff D u hs v).mpr hcl
      obtain ⟨m', D', c2, heval2, hnc2, hno⟩ := ih (Fintype.card V') hcard_lt D2
      refine ⟨m', D',
        (((Real.sqrt 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((s * (Real.pi / 4) : ℝ) : ℂ))) * c2,
        ?_, hnc2.trans hnc, hno⟩
      rw [heval, heval2]; ring
    · push Not at hex
      refine ⟨m, D, 1, (one_mul _).symm, le_rfl, fun v hcl => ?_⟩
      obtain ⟨k, hk⟩ := (isCliffordPhase_iff _).mp hcl
      rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact (isPauliPhase_iff _).mpr ⟨j, by rw [hk]; push_cast; ring⟩
      · exact absurd ((isProperCliffordPhase_iff _).mpr ⟨j, hk⟩) (hex v)

/-! ### Phase 2a: Elimination of Pauli–Pauli Edges via Pivoting -/

private lemma reducePhase2a : ∀ (m : ℕ) (D : GraphLikeZX (Fin m)),
    (∀ v : Fin m, IsCliffordPhase (D.phase v) → IsPauliPhase (D.phase v)) →
    ∃ (m' : ℕ) (D' : GraphLikeZX (Fin m')) (c : ℂ),
      D.evalUnnorm = c * D'.evalUnnorm ∧
      nonCliffordCard D' ≤ nonCliffordCard D ∧
      (∀ v : Fin m', IsCliffordPhase (D'.phase v) → IsPauliPhase (D'.phase v)) ∧
      (∀ u v : Fin m', D'.graph.Adj u v →
        IsPauliPhase (D'.phase u) → ¬ IsPauliPhase (D'.phase v)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro D hnop
    classical
    by_cases hex : ∃ u v : Fin m,
        D.graph.Adj u v ∧ IsPauliPhase (D.phase u) ∧ IsPauliPhase (D.phase v)
    · rcases hex with ⟨u, v, huv, hpu, hpv⟩
      obtain ⟨a, ha⟩ := isPauliPhase_exp_eq hpu
      obtain ⟨b, hb⟩ := isPauliPhase_exp_eq hpv
      let V' := {w : Fin m // w ≠ u ∧ w ≠ v}
      let D1 : GraphLikeZX V' := D.pivot u v a b
      let e : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
      let D2 : GraphLikeZX (Fin (Fintype.card V')) := D1.reindex e
      have hcard_lt : Fintype.card V' < m := by
        have hsub : (Finset.univ.filter fun w : Fin m => w ≠ u ∧ w ≠ v) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq => ?_⟩
          have hu : u ∈ Finset.univ.filter fun w : Fin m => w ≠ u ∧ w ≠ v := by
            rw [heq]; exact Finset.mem_univ u
          exact (Finset.mem_filter.mp hu).2.1 rfl
        have hlt := Finset.card_lt_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hlt
        simpa [V', Fintype.card_subtype] using hlt
      have heval : D.evalUnnorm = (2 * bitSign (a * b)) * D2.evalUnnorm := by
        rw [evalUnnorm_pivot D huv a b ha hb]
        congr 1
        exact (evalUnnorm_reindex D1 e).symm
      have hnc : nonCliffordCard D2 ≤ nonCliffordCard D := by
        rw [nonCliffordCard_reindex D1 e]
        unfold nonCliffordCard
        refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_)
          (fun _ _ _ _ h => Subtype.ext h)
        have hw' := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcl => hw' ?_⟩)
        exact (isCliffordPhase_pivot_iff D u v a b w).mpr hcl
      have hnop2 : ∀ w : Fin (Fintype.card V'),
          IsCliffordPhase (D2.phase w) → IsPauliPhase (D2.phase w) := fun w hcl => by
        rw [GraphLikeZX.reindex_phase] at hcl ⊢
        rw [isCliffordPhase_pivot_iff] at hcl
        exact (isPauliPhase_pivot_iff D u v a b (e.symm w)).mpr (hnop _ hcl)
      obtain ⟨m', D', c2, heval2, hnc2, hnop', hnopp'⟩ := ih (Fintype.card V') hcard_lt D2 hnop2
      refine ⟨m', D', (2 * bitSign (a * b)) * c2, ?_, hnc2.trans hnc, hnop', hnopp'⟩
      rw [heval, heval2]; ring
    · push Not at hex
      exact ⟨m, D, 1, (one_mul _).symm, le_rfl, hnop, hex⟩

/-! ### Phase 2b: Elimination of Free Pauli Spiders via Isolated Deletion and Unfuse + Pivot -/

private lemma reducePhase2b_step_isolated {m : ℕ} (D : GraphLikeZX (Fin m))
    (hnop : ∀ v : Fin m, IsCliffordPhase (D.phase v) → IsPauliPhase (D.phase v))
    (hnopp : ∀ u v : Fin m, D.graph.Adj u v →
      IsPauliPhase (D.phase u) → ¬ IsPauliPhase (D.phase v))
    (u : Fin m) (hpu : IsPauliPhase (D.phase u)) (hiso : ∀ w, ¬ D.graph.Adj u w) :
    ∃ (m' : ℕ) (D' : GraphLikeZX (Fin m')) (c : ℂ),
      m' < m ∧
      D.evalUnnorm = c * D'.evalUnnorm ∧
      nonCliffordCard D' = nonCliffordCard D ∧
      gadgetLeafCard D ≤ gadgetLeafCard D' ∧
      (∀ v : Fin m', IsCliffordPhase (D'.phase v) → IsPauliPhase (D'.phase v)) ∧
      (∀ a b : Fin m', D'.graph.Adj a b →
        IsPauliPhase (D'.phase a) → ¬ IsPauliPhase (D'.phase b)) := by
  classical
  let V' := {v : Fin m // v ≠ u}
  let D1 : GraphLikeZX V' := ⟨D.graph.induce {v : Fin m | v ≠ u}, fun v => D.phase v.1⟩
  let e : V' ≃ Fin (Fintype.card V') := Fintype.equivFin V'
  let D2 : GraphLikeZX (Fin (Fintype.card V')) := D1.reindex e
  have hcard_lt : Fintype.card V' < m := by
    have h1 : Fintype.card V' = Fintype.card (Fin m) - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    rw [h1, Fintype.card_fin]
    exact Nat.sub_lt (Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ u)) Nat.one_pos
  have heval : D.evalUnnorm = (1 + Complex.exp (Complex.I * (D.phase u : ℂ))) * D2.evalUnnorm := by
    rw [evalUnnorm_deleteIsolated D u hiso]
    congr 1
    exact (evalUnnorm_reindex D1 e).symm
  have hnc_eq : nonCliffordCard D2 = nonCliffordCard D := by
    rw [nonCliffordCard_reindex D1 e]
    unfold nonCliffordCard
    refine Finset.card_bij (fun v _ => v.1) (fun v hv => ?_)
      (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ?_)
    · rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, hv.2⟩
    · rw [Finset.mem_filter] at hv
      have hvu : v ≠ u := fun h => hv.2 (h ▸ isCliffordPhase_of_isPauliPhase hpu)
      exact ⟨⟨v, hvu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩
  have hgl_le : gadgetLeafCard D ≤ gadgetLeafCard D2 := by
    unfold gadgetLeafCard
    refine Finset.card_le_card_of_surjOn (fun w : Fin (Fintype.card V') => (e.symm w).1) ?_
    intro ℓ hℓ
    have ⟨hℓnc, p, hpp, huniq⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hℓ)).2
    have hℓu : ℓ ≠ u := fun h => hℓnc (h ▸ isCliffordPhase_of_isPauliPhase hpu)
    have hpu_ne : p ≠ u := fun h => hiso ℓ (h ▸ (huniq p).mpr rfl).symm
    refine ⟨e ⟨ℓ, hℓu⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), ?_⟩
    · refine ⟨?_, e ⟨p, hpu_ne⟩, ?_, fun w => ?_⟩
      · simpa [D2, D1, GraphLikeZX.reindex_phase] using hℓnc
      · simpa [D2, D1, GraphLikeZX.reindex_phase] using hpp
      · rw [GraphLikeZX.reindex_adj_iff]
        change D.graph.Adj (e.symm (e ⟨ℓ, hℓu⟩)).1 (e.symm w).1 ↔ w = e ⟨p, hpu_ne⟩
        rw [e.symm_apply_apply, huniq]
        constructor
        · intro h
          have heq : e.symm w = ⟨p, hpu_ne⟩ := Subtype.ext h
          exact (e.symm_apply_eq.mp heq)
        · rintro rfl
          rw [e.symm_apply_apply]
    · simp
  have hnop2 : ∀ v : Fin (Fintype.card V'),
      IsCliffordPhase (D2.phase v) → IsPauliPhase (D2.phase v) := fun v hcl => by
    rw [GraphLikeZX.reindex_phase] at hcl ⊢
    exact hnop (e.symm v).1 hcl
  have hnopp2 : ∀ a b : Fin (Fintype.card V'), D2.graph.Adj a b →
      IsPauliPhase (D2.phase a) → ¬ IsPauliPhase (D2.phase b) := fun a b hab ha => by
    rw [GraphLikeZX.reindex_adj_iff] at hab
    rw [GraphLikeZX.reindex_phase] at ha ⊢
    exact hnopp (e.symm a).1 (e.symm b).1 hab ha
  exact ⟨Fintype.card V', D2, 1 + Complex.exp (Complex.I * (D.phase u : ℂ)),
    hcard_lt, heval, hnc_eq, hgl_le, hnop2, hnopp2⟩

private lemma reducePhase2b_step_unfusePivot {m : ℕ} (D : GraphLikeZX (Fin m))
    (hnop : ∀ v : Fin m, IsCliffordPhase (D.phase v) → IsPauliPhase (D.phase v))
    (hnopp : ∀ u v : Fin m, D.graph.Adj u v →
      IsPauliPhase (D.phase u) → ¬ IsPauliPhase (D.phase v))
    (u v : Fin m) (hpu : IsPauliPhase (D.phase u)) (huv : D.graph.Adj u v)
    (hfree : ∀ ℓ : Fin m, IsGadgetLeaf D ℓ → ¬ D.graph.Adj u ℓ) :
    ∃ (m' : ℕ) (D' : GraphLikeZX (Fin m')) (c : ℂ),
      D.evalUnnorm = c * D'.evalUnnorm ∧
      nonCliffordCard D' = nonCliffordCard D ∧
      gadgetLeafCard D + 1 ≤ gadgetLeafCard D' ∧
      (∀ w : Fin m', IsCliffordPhase (D'.phase w) → IsPauliPhase (D'.phase w)) ∧
      (∀ a b : Fin m', D'.graph.Adj a b →
        IsPauliPhase (D'.phase a) → ¬ IsPauliPhase (D'.phase b)) := by
  classical
  have hv_nc : ¬ IsCliffordPhase (D.phase v) := fun hcl => hnopp u v huv hpu (hnop v hcl)
  have huv_ne : u ≠ v := huv.ne
  obtain ⟨a, ha⟩ := isPauliPhase_exp_eq hpu
  let D_un : GraphLikeZX (Fin m ⊕ Bool) := D.unfusePhase v
  have hadj_un : D_un.graph.Adj (.inl u) (.inl v) := (unfusePhase_adj_inl_inl D v u v).mpr huv
  have hpu_un : Complex.exp (Complex.I * (D_un.phase (.inl u) : ℂ)) = bitSign a := by
    rw [unfusePhase_phase_inl_ne D huv_ne]; exact ha
  have hpv_un : Complex.exp (Complex.I * (D_un.phase (.inl v) : ℂ)) = bitSign 0 := by
    rw [unfusePhase_phase_inl_eq D v]; simp [bitSign_zero]
  let W := {x : Fin m ⊕ Bool // x ≠ .inl u ∧ x ≠ .inl v}
  let D_piv : GraphLikeZX W := D_un.pivot (.inl u) (.inl v) a 0
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let D2 : GraphLikeZX (Fin (Fintype.card W)) := D_piv.reindex e
  have heval : D.evalUnnorm = 1 * D2.evalUnnorm := by
    have h1 := evalUnnorm_unfusePhase D v
    have h2 := evalUnnorm_pivot D_un hadj_un a 0 hpu_un hpv_un
    rw [mul_zero, bitSign_zero, mul_one] at h2
    have h3 : (2 : ℂ) * D.evalUnnorm = (2 : ℂ) * D_piv.evalUnnorm := h1.symm.trans h2
    have h4 : D.evalUnnorm = D_piv.evalUnnorm := mul_left_cancel₀ (by norm_num) h3
    rw [one_mul, evalUnnorm_reindex, h4]
  have hpauli_un : ∀ x : W, IsPauliPhase (D_piv.phase x) ↔
      match x.1 with
      | .inl w => IsPauliPhase (D.phase w)
      | .inr false => True
      | .inr true => False := fun x => by
    rw [isPauliPhase_pivot_iff]
    rcases hx : x.1 with w | (_ | _)
    · have hne : w ≠ v := fun h => x.2.2 (hx.trans (congrArg Sum.inl h))
      rw [unfusePhase_phase_inl_ne D hne]
    · rw [unfusePhase_phase_inr_false]; simp [isPauliPhase_zero]
    · rw [unfusePhase_phase_inr_true]
      exact ⟨fun hp => hv_nc (isCliffordPhase_of_isPauliPhase hp), False.elim⟩
  have hcliff_un : ∀ x : W, IsCliffordPhase (D_piv.phase x) ↔
      match x.1 with
      | .inl w => IsCliffordPhase (D.phase w)
      | .inr false => True
      | .inr true => False := fun x => by
    rw [isCliffordPhase_pivot_iff]
    rcases hx : x.1 with w | (_ | _)
    · have hne : w ≠ v := fun h => x.2.2 (hx.trans (congrArg Sum.inl h))
      rw [unfusePhase_phase_inl_ne D hne]
    · rw [unfusePhase_phase_inr_false]; simp [isCliffordPhase_zero]
    · rw [unfusePhase_phase_inr_true]
      exact ⟨hv_nc, False.elim⟩
  have hnop2 : ∀ w : Fin (Fintype.card W),
      IsCliffordPhase (D2.phase w) → IsPauliPhase (D2.phase w) := fun w hcl => by
    rw [GraphLikeZX.reindex_phase] at hcl ⊢
    rw [hcliff_un] at hcl
    rw [hpauli_un]
    rcases hx : (e.symm w).1 with a' | (_ | _)
    · rw [hx] at hcl; exact hnop a' hcl
    · trivial
    · rw [hx] at hcl; exact False.elim hcl
  have hnc_eq : nonCliffordCard D2 = nonCliffordCard D := by
    rw [nonCliffordCard_reindex D_piv e]
    unfold nonCliffordCard
    refine Finset.card_bij
      (fun x _ => match x.1 with | .inl w => w | .inr _ => v)
      (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun w hw => ?_)
    · rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hx' := hx.2
      rw [hcliff_un] at hx'
      rcases h1 : x.1 with w | (_ | _)
      · rw [h1] at hx'; exact hx'
      · rw [h1] at hx'; exact absurd trivial hx'
      · exact hv_nc
    · rw [Finset.mem_filter] at hx₁ hx₂
      have h1 := hx₁.2; rw [hcliff_un] at h1
      have h2 := hx₂.2; rw [hcliff_un] at h2
      rcases ha₁ : x₁.1 with w₁ | (_ | _) <;> rcases ha₂ : x₂.1 with w₂ | (_ | _)
      · simp only [ha₁, ha₂] at heq
        exact Subtype.ext (ha₁.trans ((congrArg Sum.inl heq).trans ha₂.symm))
      · rw [ha₂] at h2; exact absurd trivial h2
      · simp only [ha₁, ha₂] at heq
        exact absurd (ha₁.trans (congrArg Sum.inl heq)) x₁.2.2
      · rw [ha₁] at h1; exact absurd trivial h1
      · rw [ha₁] at h1; exact absurd trivial h1
      · rw [ha₁] at h1; exact absurd trivial h1
      · simp only [ha₁, ha₂] at heq
        exact absurd (ha₂.trans (congrArg Sum.inl heq.symm)) x₂.2.2
      · rw [ha₂] at h2; exact absurd trivial h2
      · exact Subtype.ext (ha₁.trans ha₂.symm)
    · rw [Finset.mem_filter] at hw
      by_cases hwv : w = v
      · subst hwv
        refine ⟨⟨.inr true, by simp, by simp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [hcliff_un]; exact id
      · have hwu : w ≠ u := fun h => hw.2 (h ▸ isCliffordPhase_of_isPauliPhase hpu)
        refine ⟨⟨.inl w, fun h => hwu (Sum.inl.inj h), fun h => hwv (Sum.inl.inj h)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [hcliff_un]; exact hw.2
  -- No surviving Pauli vertex is adjacent to `.inl u` in `D_un`.
  have hno_u_pauli : ∀ x : W, IsPauliPhase (D_piv.phase x) → ¬ D_un.graph.Adj (.inl u) x.1 := by
    intro x hpx hadj
    rw [hpauli_un] at hpx
    rcases hx : x.1 with w | (_ | _)
    · rw [hx] at hpx hadj
      exact hnopp u w ((unfusePhase_adj_inl_inl D v u w).mp hadj) hpu hpx
    · rw [hx] at hadj
      exact huv_ne ((unfusePhase_adj_inl_false D v u).mp hadj)
    · rw [hx] at hadj
      exact unfusePhase_not_adj_inl_true D v u hadj
  have hnopp2 : ∀ a' b' : Fin (Fintype.card W), D2.graph.Adj a' b' →
      IsPauliPhase (D2.phase a') → ¬ IsPauliPhase (D2.phase b') := fun a' b' hab ha' hb' => by
    rw [GraphLikeZX.reindex_adj_iff] at hab
    rw [GraphLikeZX.reindex_phase] at ha' hb'
    have hna := hno_u_pauli (e.symm a') ha'
    have hnb := hno_u_pauli (e.symm b') hb'
    rw [pivot_adj_iff] at hab
    have horig : D_un.graph.Adj (e.symm a').1 (e.symm b').1 := by
      have htoggle : ¬ (((D_un.graph.Adj (.inl u) (e.symm a').1 ∧
            D_un.graph.Adj (.inl v) (e.symm b').1) ∨
          (D_un.graph.Adj (.inl v) (e.symm a').1 ∧ D_un.graph.Adj (.inl u) (e.symm b').1)) ∧
          ¬ (D_un.graph.Adj (.inl u) (e.symm a').1 ∧ D_un.graph.Adj (.inl v) (e.symm a').1 ∧
            D_un.graph.Adj (.inl u) (e.symm b').1 ∧ D_un.graph.Adj (.inl v) (e.symm b').1)) := by
        rintro ⟨⟨h, _⟩ | ⟨_, h⟩, _⟩
        · exact hna h
        · exact hnb h
      exact hab.2.mpr htoggle
    rw [hpauli_un] at ha' hb'
    rcases hx : (e.symm a').1 with wa | (_ | _) <;> rcases hy : (e.symm b').1 with wb | (_ | _)
    · rw [hx] at ha'; rw [hy] at hb'; rw [hx, hy] at horig
      exact hnopp wa wb ((unfusePhase_adj_inl_inl D v wa wb).mp horig) ha' hb'
    · rw [hx, hy] at horig
      exact (e.symm a').2.2
        (hx.trans (congrArg Sum.inl ((unfusePhase_adj_inl_false D v wa).mp horig)))
    · rw [hy] at hb'; exact False.elim hb'
    · rw [hx, hy] at horig
      exact (e.symm b').2.2
        (hy.trans (congrArg Sum.inl ((unfusePhase_adj_inl_false D v wb).mp horig.symm)))
    · exact hab.1 (Subtype.ext (hx.trans hy.symm))
    · rw [hy] at hb'; exact False.elim hb'
    · rw [hx] at ha'; exact False.elim ha'
    · rw [hx] at ha'; exact False.elim ha'
    · rw [hx] at ha'; exact False.elim ha'
  -- The newly unfused leaf `.inr true` is a fresh gadget leaf in `D2`.
  let leafNewW : W := ⟨.inr true, by simp, by simp⟩
  let rootNewW : W := ⟨.inr false, by simp, by simp⟩
  let leafNew : Fin (Fintype.card W) := e leafNewW
  have hleafNew : IsGadgetLeaf D2 leafNew := by
    refine ⟨?_, e rootNewW, ?_, fun w => ?_⟩
    · rw [GraphLikeZX.reindex_phase, e.symm_apply_apply, hcliff_un]; exact id
    · rw [GraphLikeZX.reindex_phase, e.symm_apply_apply, hpauli_un]; trivial
    · rw [GraphLikeZX.reindex_adj_iff, e.symm_apply_apply, pivot_adj_iff]
      have hnu : ¬ D_un.graph.Adj (.inl u) leafNewW.1 := unfusePhase_not_adj_inl_true D v u
      have hnv : ¬ D_un.graph.Adj (.inl v) leafNewW.1 := unfusePhase_not_adj_inl_true D v v
      have hnt : ∀ q : W,
          ¬ (((D_un.graph.Adj (.inl u) leafNewW.1 ∧ D_un.graph.Adj (.inl v) q.1) ∨
              (D_un.graph.Adj (.inl v) leafNewW.1 ∧ D_un.graph.Adj (.inl u) q.1)) ∧
            ¬ (D_un.graph.Adj (.inl u) leafNewW.1 ∧ D_un.graph.Adj (.inl v) leafNewW.1 ∧
              D_un.graph.Adj (.inl u) q.1 ∧ D_un.graph.Adj (.inl v) q.1)) := fun q => by
        rintro ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩
        · exact hnu h
        · exact hnv h
      constructor
      · intro ⟨_, hiff⟩
        have hadj := hiff.mpr (hnt (e.symm w))
        rcases hw : (e.symm w).1 with a' | (_ | _)
        · rw [hw] at hadj; exact absurd hadj.symm (unfusePhase_not_adj_inl_true D v a')
        · exact e.symm_apply_eq.mp (Subtype.ext hw)
        · rw [hw] at hadj; exact absurd hadj (D_un.graph.loopless.irrefl (.inr true))
      · rintro rfl
        rw [e.symm_apply_apply]
        refine ⟨by intro h; exact Bool.noConfusion (Sum.inr.inj (congrArg Subtype.val h)),
          ⟨fun _ => hnt rootNewW, fun _ => (unfusePhase_adj_false_true D v).symm⟩⟩
  -- Every old gadget leaf of `D` survives in `D2` and is distinct from `leafNew`.
  have hgl_inc : gadgetLeafCard D + 1 ≤ gadgetLeafCard D2 := by
    unfold gadgetLeafCard
    have hmem_new : leafNew ∈ Finset.univ.filter (fun w => IsGadgetLeaf D2 w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleafNew⟩
    have herase : ((Finset.univ.filter fun w => IsGadgetLeaf D2 w).erase leafNew).card + 1 =
        (Finset.univ.filter fun w => IsGadgetLeaf D2 w).card :=
      Finset.card_erase_add_one hmem_new
    rw [← herase]
    refine Nat.add_le_add_right ?_ 1
    let proj : Fin (Fintype.card W) → Fin m := fun w =>
      match (e.symm w).1 with
      | .inl a' => a'
      | .inr _ => u
    refine Finset.card_le_card_of_surjOn proj ?_
    intro ℓ hℓ
    have hℓ_gl : IsGadgetLeaf D ℓ := (Finset.mem_filter.mp (Finset.mem_coe.mp hℓ)).2
    rcases hℓ_gl with ⟨hℓnc, p, hpp, huniq⟩
    have hℓu : ℓ ≠ u := fun h => hℓnc (h ▸ isCliffordPhase_of_isPauliPhase hpu)
    have hℓv : ℓ ≠ v := fun h => hfree ℓ ⟨hℓnc, p, hpp, huniq⟩ (h ▸ huv)
    have hpu_ne : p ≠ u := fun h => hfree ℓ ⟨hℓnc, p, hpp, huniq⟩ (h ▸ (huniq p).mpr rfl).symm
    have hpv_ne : p ≠ v := fun h => hv_nc (h ▸ isCliffordPhase_of_isPauliPhase hpp)
    let ℓW : W := ⟨.inl ℓ, fun h => hℓu (Sum.inl.inj h), fun h => hℓv (Sum.inl.inj h)⟩
    let pW : W := ⟨.inl p, fun h => hpu_ne (Sum.inl.inj h), fun h => hpv_ne (Sum.inl.inj h)⟩
    have hne_new : e ℓW ≠ leafNew := fun h => by
      have hv := congrArg Subtype.val (e.injective h)
      simp [ℓW, leafNewW] at hv
    have hnu : ¬ D_un.graph.Adj (.inl u) ℓW.1 := fun hadj =>
      hpu_ne ((huniq u).mp ((unfusePhase_adj_inl_inl D v ℓ u).mp hadj.symm)).symm
    have hnv : ¬ D_un.graph.Adj (.inl v) ℓW.1 := fun hadj =>
      hpv_ne ((huniq v).mp ((unfusePhase_adj_inl_inl D v ℓ v).mp hadj.symm)).symm
    have hnt : ∀ q : W,
        ¬ (((D_un.graph.Adj (.inl u) ℓW.1 ∧ D_un.graph.Adj (.inl v) q.1) ∨
            (D_un.graph.Adj (.inl v) ℓW.1 ∧ D_un.graph.Adj (.inl u) q.1)) ∧
          ¬ (D_un.graph.Adj (.inl u) ℓW.1 ∧ D_un.graph.Adj (.inl v) ℓW.1 ∧
            D_un.graph.Adj (.inl u) q.1 ∧ D_un.graph.Adj (.inl v) q.1)) := fun q => by
      rintro ⟨⟨h, _⟩ | ⟨h, _⟩, _⟩
      · exact hnu h
      · exact hnv h
    have hgl_ℓ : IsGadgetLeaf D2 (e ℓW) := by
      refine ⟨?_, e pW, ?_, fun w => ?_⟩
      · rw [GraphLikeZX.reindex_phase, e.symm_apply_apply, hcliff_un]; exact hℓnc
      · rw [GraphLikeZX.reindex_phase, e.symm_apply_apply, hpauli_un]; exact hpp
      · rw [GraphLikeZX.reindex_adj_iff, e.symm_apply_apply, pivot_adj_iff]
        constructor
        · intro ⟨_, hiff⟩
          have hadj := hiff.mpr (hnt (e.symm w))
          rcases hw : (e.symm w).1 with a' | (_ | _)
          · rw [hw] at hadj
            have ha'p : a' = p := (huniq a').mp ((unfusePhase_adj_inl_inl D v ℓ a').mp hadj)
            exact e.symm_apply_eq.mp (Subtype.ext (hw.trans (congrArg Sum.inl ha'p)))
          · rw [hw] at hadj
            exact absurd ((unfusePhase_adj_inl_false D v ℓ).mp hadj) hℓv
          · rw [hw] at hadj
            exact absurd hadj (unfusePhase_not_adj_inl_true D v ℓ)
        · rintro rfl
          rw [e.symm_apply_apply]
          have hℓp_ne : ℓW ≠ pW := fun h =>
            hℓnc ((Sum.inl.inj (congrArg Subtype.val h)) ▸ isCliffordPhase_of_isPauliPhase hpp)
          exact ⟨hℓp_ne, ⟨fun _ => hnt pW,
            fun _ => (unfusePhase_adj_inl_inl D v ℓ p).mpr ((huniq p).mpr rfl)⟩⟩
    refine ⟨e ℓW, Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨hne_new, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgl_ℓ⟩⟩), ?_⟩
    simp [proj, ℓW]
  exact ⟨Fintype.card W, D2, 1, heval, hnc_eq, hgl_inc, hnop2, hnopp2⟩

private lemma reducePhase2b : ∀ (k m : ℕ) (D : GraphLikeZX (Fin m)),
    nonCliffordCard D - gadgetLeafCard D ≤ k →
    (∀ v : Fin m, IsCliffordPhase (D.phase v) → IsPauliPhase (D.phase v)) →
    (∀ u v : Fin m, D.graph.Adj u v →
      IsPauliPhase (D.phase u) → ¬ IsPauliPhase (D.phase v)) →
    ∃ (m' : ℕ) (D' : GraphLikeZX (Fin m')) (c : ℂ),
      D.evalUnnorm = c * D'.evalUnnorm ∧
      nonCliffordCard D' ≤ nonCliffordCard D ∧
      IsGadgetReduced D' := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro D hk hnop hnopp
      classical
      by_cases hred : ∀ p : Fin m, IsPauliPhase (D.phase p) →
          ∃ ℓ : Fin m, IsGadgetLeaf D ℓ ∧ D.graph.Adj p ℓ
      · exact ⟨m, D, 1, (one_mul _).symm, le_rfl, ⟨hnop, hred⟩⟩
      · push Not at hred
        rcases hred with ⟨u, hpu, hfree⟩
        by_cases hiso : ∀ w : Fin m, ¬ D.graph.Adj u w
        · obtain ⟨m1, D1, c1, hlt, heval1, hnc1, hgl1, hnop1, hnopp1⟩ :=
            reducePhase2b_step_isolated D hnop hnopp u hpu hiso
          have hk1 : nonCliffordCard D1 - gadgetLeafCard D1 ≤ k := by omega
          obtain ⟨m', D', c2, heval2, hnc2, hred'⟩ := ihm m1 hlt D1 hk1 hnop1 hnopp1
          refine ⟨m', D', c1 * c2, ?_, by omega, hred'⟩
          rw [heval1, heval2, mul_assoc]
        · push Not at hiso
          rcases hiso with ⟨v, huv⟩
          obtain ⟨m1, D1, c1, heval1, hnc1, hgl1, hnop1, hnopp1⟩ :=
            reducePhase2b_step_unfusePivot D hnop hnopp u v hpu huv hfree
          have hle1 : gadgetLeafCard D1 ≤ nonCliffordCard D1 :=
            gadgetLeafCard_le_nonCliffordCard D1
          have hk_lt : nonCliffordCard D1 - gadgetLeafCard D1 < k := by omega
          obtain ⟨m', D', c2, heval2, hnc2, hred'⟩ :=
            ihk (nonCliffordCard D1 - gadgetLeafCard D1) hk_lt m1 D1 le_rfl hnop1 hnopp1
          refine ⟨m', D', c1 * c2, ?_, by omega, hred'⟩
          rw [heval1, heval2, mul_assoc]

/-- **Closed ZX-diagram gadget reduction** (Section 2.1 & Corollary `t-count-corollary`,
`main.tex:344`): every closed graph-like ZX-diagram `D` on `Fin m` reduces via scalar-preserving
local complementation, pivoting, isolated-vertex deletion, and phase unfusing to a gadget-reduced
diagram `D'` on `Fin m'` with `D.evalUnnorm = c * D'.evalUnnorm`,
`nonCliffordCard D' ≤ nonCliffordCard D`, and `IsGadgetReduced D'`. -/
theorem exists_gadgetReduced {m : ℕ} (D : GraphLikeZX (Fin m)) :
    ∃ (m' : ℕ) (D' : GraphLikeZX (Fin m')) (c : ℂ),
      D.evalUnnorm = c * D'.evalUnnorm ∧
      nonCliffordCard D' ≤ nonCliffordCard D ∧
      IsGadgetReduced D' := by
  obtain ⟨m1, D1, c1, heval1, hnc1, hnop1⟩ := reducePhase1 m D
  obtain ⟨m2, D2, c2, heval2, hnc2, hnop2, hnopp2⟩ := reducePhase2a m1 D1 hnop1
  obtain ⟨m3, D3, c3, heval3, hnc3, hred3⟩ :=
    reducePhase2b (nonCliffordCard D2 - gadgetLeafCard D2) m2 D2 le_rfl hnop2 hnopp2
  refine ⟨m3, D3, c1 * c2 * c3, ?_, hnc3.trans (hnc2.trans hnc1), hred3⟩
  rw [heval1, heval2, heval3, mul_assoc, mul_assoc]

/-! ### Phase-Gadget Unit Rank-Decomposition and `treeFlops` Bound (`main.tex:344`) -/

namespace IsGadgetReduced

/-- Every gadget-reduced closed ZX-diagram with `t'` non-Clifford spiders has at most `2 * t'`
vertices (`main.tex:344`). -/
theorem card_le_two_mul_nonCliffordCard {m : ℕ} {D : GraphLikeZX (Fin m)}
    (hred : IsGadgetReduced D) :
    m ≤ 2 * nonCliffordCard D := by
  classical
  let N : Finset (Fin m) := Finset.univ.filter fun v => ¬ IsCliffordPhase (D.phase v)
  let P : Finset (Fin m) := Finset.univ.filter fun v => IsPauliPhase (D.phase v)
  have hcover : (Finset.univ : Finset (Fin m)) ⊆ N ∪ P := by
    intro v _
    by_cases hcl : IsCliffordPhase (D.phase v)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hred.no_proper_clifford v hcl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩)
  have hP_le_N : P.card ≤ N.card := by
    let f : Fin m → Fin m := fun p =>
      if hp : IsPauliPhase (D.phase p) then Classical.choose (hred.pauli_has_gadget_leaf p hp)
      else p
    refine Finset.card_le_card_of_injOn f (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    · have hp' : IsPauliPhase (D.phase p) := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hspec := Classical.choose_spec (hred.pauli_has_gadget_leaf p hp')
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      simpa [f, hp'] using hspec.1.1
    · have hp₁' : IsPauliPhase (D.phase p₁) := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have hp₂' : IsPauliPhase (D.phase p₂) := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      simp only [f, hp₁', hp₂', ↓reduceDIte] at heq
      have hspec1 := Classical.choose_spec (hred.pauli_has_gadget_leaf p₁ hp₁')
      have hspec2 := Classical.choose_spec (hred.pauli_has_gadget_leaf p₂ hp₂')
      rcases hspec1.1.2 with ⟨q₀, _, huniq⟩
      have h1 : p₁ = q₀ := (huniq p₁).mp hspec1.2.symm
      have h2 : p₂ = q₀ := (huniq p₂).mp (heq ▸ hspec2.2.symm)
      exact h1.trans h2.symm
  have hm_le : m ≤ (N ∪ P).card := by
    have := Finset.card_le_card hcover
    simpa using this
  have hunion : (N ∪ P).card ≤ N.card + P.card := Finset.card_union_le N P
  change m ≤ 2 * N.card
  omega

/-- General cut-rank bound for any union of phase-gadget units: if every vertex in `unitTree i`
other than `rep i` has all its neighbors inside `unitTree i`, then the union of any `I`-indexed
collection of units has binary cut-rank at most `I.card`. -/
private lemma cutRank_union_units_le {m t' : ℕ} (D : GraphLikeZX (Fin m))
    (unitTree : Fin t' → BinTree (Fin m)) (rep : Fin t' → Fin m)
    (hactive : ∀ i : Fin t', ∀ v ∈ (unitTree i).leafSet, v ≠ rep i →
      ∀ w, D.graph.Adj v w → w ∈ (unitTree i).leafSet)
    (I : Finset (Fin t')) :
    D.graph.cutRank (⋃ i ∈ I, (unitTree i).leafSet) ≤ I.card := by
  classical
  let S : Set (Fin m) := ⋃ i ∈ I, (unitTree i).leafSet
  rw [SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank]
  let M : Matrix ↑S ↑(Sᶜ) (ZMod 2) := D.graph.cutMatrix (ZMod 2) S
  let A : Finset ↑S := Finset.univ.filter fun r : ↑S => ∃ i ∈ I, r.1 = rep i
  have hA_card : A.card ≤ I.card := by
    have hinj : (A.image Subtype.val).card = A.card :=
      Finset.card_image_of_injective A Subtype.val_injective
    have hsub : A.image Subtype.val ⊆ I.image rep := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
      rcases (Finset.mem_filter.mp hr).2 with ⟨i, hi, hri⟩
      exact Finset.mem_image.mpr ⟨i, hi, hri.symm⟩
    calc A.card = (A.image Subtype.val).card := hinj.symm
      _ ≤ (I.image rep).card := Finset.card_le_card hsub
      _ ≤ I.card := Finset.card_image_le
  have hrow_zero : ∀ r : ↑S, r ∉ A → ∀ c : ↑(Sᶜ), M r c = 0 := by
    intro r hrA c
    have hrS : r.1 ∈ ⋃ i ∈ I, (unitTree i).leafSet := r.2
    simp only [Set.mem_iUnion, exists_prop] at hrS
    rcases hrS with ⟨i, hiI, hru⟩
    have hne : r.1 ≠ rep i := fun h => hrA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiI, h⟩)
    have hnadj : ¬ D.graph.Adj r.1 c.1 := fun hadj => by
      have hcS : c.1 ∈ S :=
        Set.mem_iUnion₂.mpr ⟨i, hiI, hactive i r.1 hru hne c.1 hadj⟩
      exact c.2 hcS
    simp [M, SimpleGraph.cutMatrix_apply, hnadj]
  let L : (↑A → ZMod 2) →ₗ[ZMod 2] (↑(Sᶜ) → ZMod 2) := (M.submatrix Subtype.val id)ᵀ.mulVecLin
  have hrange_le : LinearMap.range Mᵀ.mulVecLin ≤ LinearMap.range L := by
    rintro y ⟨x, rfl⟩
    refine ⟨fun r => x r.1, ?_⟩
    ext c
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : ↑S => r ∈ A)]
    have hzero : (∑ r ∈ Finset.univ.filter (fun r : ↑S => r ∉ A), M r c * x r) = 0 :=
      Finset.sum_eq_zero fun r hr => by simp [hrow_zero r (Finset.mem_filter.mp hr).2 c]
    rw [hzero, add_zero]
    have hfiltA : Finset.univ.filter (fun r : ↑S => r ∈ A) = A := by ext r; simp
    rw [hfiltA]
    exact Finset.sum_coe_sort A (fun r => M r c * x r)
  have hrank : M.rank ≤ A.card := by
    rw [← Matrix.rank_transpose]
    change Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) ≤ A.card
    calc Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin)
        ≤ Module.finrank (ZMod 2) (LinearMap.range L) := Submodule.finrank_mono hrange_le
      _ ≤ Module.finrank (ZMod 2) (↑A → ZMod 2) := LinearMap.finrank_range_le L
      _ = Fintype.card ↑A := Module.finrank_pi (ZMod 2)
      _ = A.card := Fintype.card_coe A
  exact hrank.trans hA_card

/-- Left-linear binary tree combining `k > 0` subtrees `f 0, ..., f (k - 1)`. -/
def buildSpine {V : Type*} : ∀ {k : ℕ}, 0 < k → (Fin k → BinTree V) → BinTree V
  | 1, _, f => f 0
  | k + 2, _, f =>
      BinTree.node (buildSpine (Nat.succ_pos k) (fun i => f i.castSucc)) (f (Fin.last (k + 1)))

private lemma buildSpine_leafSet {V : Type*} :
    ∀ {k : ℕ} (hk : 0 < k) (f : Fin k → BinTree V),
      (buildSpine hk f).leafSet = ⋃ i : Fin k, (f i).leafSet
  | 1, _, f => by
      ext v
      simp only [buildSpine, Set.mem_iUnion, Fin.exists_fin_one]
  | k + 2, _, f => by
      simp only [buildSpine, BinTree.leafSet_node, buildSpine_leafSet]
      ext v
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨i, hi⟩ | hv)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last (k + 1), hv⟩
      · rintro ⟨i, hi⟩
        refine Fin.lastCases (fun h => Or.inr h) (fun j h => Or.inl ⟨j, h⟩) i hi

private lemma buildSpine_isDisjointTree {V : Type*} :
    ∀ {k : ℕ} (hk : 0 < k) (f : Fin k → BinTree V),
      (∀ i, IsDisjointTree (f i)) →
      Pairwise (fun i j => Disjoint (f i).leafSet (f j).leafSet) →
      IsDisjointTree (buildSpine hk f)
  | 1, _, f, hd, _ => hd 0
  | k + 2, _, f, hd, hpw => by
      refine IsDisjointTree.node
        (buildSpine_isDisjointTree (Nat.succ_pos k) (fun i => f i.castSucc)
          (fun i => hd i.castSucc) (fun i j hne => hpw (fun h => hne (Fin.castSucc_injective _ h))))
        (hd (Fin.last (k + 1))) ?_
      rw [buildSpine_leafSet, Set.disjoint_iUnion_left]
      intro i
      exact hpw (Fin.castSucc_ne_last i)

private lemma buildSpine_treeFlops_le {V : Type*} [Finite V] (G : SimpleGraph V) (R : ℕ) :
    ∀ {k : ℕ} (hk : 0 < k) (f : Fin k → BinTree V),
      (∀ i, treeFlops G (f i) ≤ 6) →
      (∀ i, G.cutRank (f i).leafSet ≤ 1) →
      (∀ j : ℕ, j ≤ k → G.cutRank (⋃ (i : Fin k) (_ : i.val < j), (f i).leafSet) ≤ R) →
      treeFlops G (buildSpine hk f) ≤ 8 * k * 2 ^ R
  | 1, _, f, hfl, _, _ => by
      simp only [buildSpine]
      have hpow : 1 ≤ 2 ^ R := Nat.one_le_two_pow
      have h0 := hfl 0
      nlinarith
  | k + 2, _, f, hfl, hcr1, hpre => by
      simp only [buildSpine, treeFlops_node]
      have hih := buildSpine_treeFlops_le G R (Nat.succ_pos k) (fun i => f i.castSucc)
        (fun i => hfl i.castSucc) (fun i => hcr1 i.castSucc) (fun j hj => by
          have hset : (⋃ (i : Fin (k + 1)) (_ : i.val < j), (f i.castSucc).leafSet) =
              ⋃ (i : Fin (k + 2)) (_ : i.val < j), (f i).leafSet := by
            ext v
            simp only [Set.mem_iUnion, exists_prop]
            constructor
            · rintro ⟨i, hi, hv⟩; exact ⟨i.castSucc, hi, hv⟩
            · rintro ⟨i, hi, hv⟩
              refine Fin.lastCases (fun hlt _ => ?_) (fun i' hlt hv' => ⟨i', hlt, hv'⟩) i hi hv
              simp only [Fin.val_last] at hlt
              omega
          rw [hset]
          exact hpre j (by omega))
      have hL_set : (buildSpine (Nat.succ_pos k) (fun i => f i.castSucc)).leafSet =
          ⋃ (i : Fin (k + 2)) (_ : i.val < k + 1), (f i).leafSet := by
        rw [buildSpine_leafSet]
        ext v
        simp only [Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨i, hv⟩; exact ⟨i.castSucc, i.isLt, hv⟩
        · rintro ⟨i, hi, hv⟩
          refine Fin.lastCases (fun hlt _ => ?_) (fun i' _ hv' => ⟨i', hv'⟩) i hi hv
          simp only [Fin.val_last] at hlt
          omega
      have hcrL : G.cutRank (buildSpine (Nat.succ_pos k) (fun i => f i.castSucc)).leafSet ≤ R := by
        rw [hL_set]; exact hpre (k + 1) (by omega)
      have hcrR : G.cutRank (f (Fin.last (k + 1))).leafSet ≤ 1 := hcr1 (Fin.last (k + 1))
      have hw : treeNodeWeight G (BinTree.node
          (buildSpine (Nat.succ_pos k) (fun i => f i.castSucc)) (f (Fin.last (k + 1)))) ≤
          R + 1 := by
        rw [treeNodeWeight_node]
        have hmin := min_le_left
          (G.cutRank (buildSpine (Nat.succ_pos k) (fun i => f i.castSucc)).leafSet +
            G.cutRank (f (Fin.last (k + 1))).leafSet)
          (min
            (G.cutRank ((BinTree.node (buildSpine (Nat.succ_pos k) (fun i => f i.castSucc))
                (f (Fin.last (k + 1)))).leafSet) +
              G.cutRank (buildSpine (Nat.succ_pos k) (fun i => f i.castSucc)).leafSet)
            (G.cutRank ((BinTree.node (buildSpine (Nat.succ_pos k) (fun i => f i.castSucc))
                (f (Fin.last (k + 1)))).leafSet) +
              G.cutRank (f (Fin.last (k + 1))).leafSet))
        omega
      have h2w : 2 ^ treeNodeWeight G (BinTree.node
          (buildSpine (Nat.succ_pos k) (fun i => f i.castSucc)) (f (Fin.last (k + 1)))) ≤
          2 * 2 ^ R := by
        calc 2 ^ treeNodeWeight G _ ≤ 2 ^ (R + 1) := Nat.pow_le_pow_right (by norm_num) hw
          _ = 2 * 2 ^ R := by rw [pow_succ, mul_comm]
      have hflR : treeFlops G (f (Fin.last (k + 1))) ≤ 6 * 2 ^ R := by
        have hpow : 1 ≤ 2 ^ R := Nat.one_le_two_pow
        have h6 := hfl (Fin.last (k + 1))
        nlinarith
      linarith

/-- **Phase-gadget rank-decomposition** (proof of Corollary `t-count-corollary`,
`main.tex:343-345`): every nonempty gadget-reduced closed graph-like ZX-diagram `D` with `t'`
non-Clifford spiders admits a partitioning `BinTree` whose prefix cuts have rank at most `t' / 2`
and whose `treeFlops` is at most `8 * t' * 2 ^ (t' / 2)`. -/
theorem exists_phaseGadget_binTree {m : ℕ} {D : GraphLikeZX (Fin m)}
    (hred : IsGadgetReduced D) (hm : 0 < m) :
    ∃ T : BinTree (Fin m),
      IsDisjointTree T ∧
      T.leafSet = Set.univ ∧
      treeFlops D.graph T ≤ 8 * nonCliffordCard D * 2 ^ (nonCliffordCard D / 2) := by
  classical
  let t' := nonCliffordCard D
  have hm_le : m ≤ 2 * t' := hred.card_le_two_mul_nonCliffordCard
  have ht'_pos : 0 < t' := by omega
  let N : Finset (Fin m) := Finset.univ.filter fun v => ¬ IsCliffordPhase (D.phase v)
  have hN_card : Fintype.card N = t' := by rw [Fintype.card_coe]; rfl
  let eN : Fin t' ≃ N := (Fintype.equivFin N).symm.trans (Equiv.refl N) |> fun e =>
    (finCongr hN_card.symm).trans e
  let chosenLeaf : ∀ (p : Fin m), IsPauliPhase (D.phase p) → Fin m :=
    fun p hp => Classical.choose (hred.pauli_has_gadget_leaf p hp)
  have hchosen_spec : ∀ p (hp : IsPauliPhase (D.phase p)),
      IsGadgetLeaf D (chosenLeaf p hp) ∧ D.graph.Adj p (chosenLeaf p hp) :=
    fun p hp => Classical.choose_spec (hred.pauli_has_gadget_leaf p hp)
  have hchosen_uniq : ∀ p (hp : IsPauliPhase (D.phase p)) (w : Fin m),
      D.graph.Adj (chosenLeaf p hp) w ↔ w = p := by
    intro p hp w
    have hsp := hchosen_spec p hp
    rcases hsp.1.2 with ⟨q₀, _, huniq⟩
    have hpq : p = q₀ := (huniq p).mp hsp.2.symm
    subst hpq
    exact huniq w
  have hchosen_inj : ∀ p₁ (hp₁ : IsPauliPhase (D.phase p₁)) p₂ (hp₂ : IsPauliPhase (D.phase p₂)),
      chosenLeaf p₁ hp₁ = chosenLeaf p₂ hp₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (hchosen_spec p₂ hp₂).2.symm
    rw [← heq] at h1
    exact (hchosen_uniq p₁ hp₁ p₂).mp h1 |>.symm
  let unitTree : Fin t' → BinTree (Fin m) := fun i =>
    let w := (eN i).1
    if h : ∃ (p : Fin m) (hp : IsPauliPhase (D.phase p)), chosenLeaf p hp = w then
      BinTree.node (.leaf (Classical.choose h)) (.leaf w)
    else
      .leaf w
  let rep : Fin t' → Fin m := fun i =>
    let w := (eN i).1
    if h : ∃ (p : Fin m) (hp : IsPauliPhase (D.phase p)), chosenLeaf p hp = w then
      Classical.choose h
    else w
  have hunit_disj : ∀ i : Fin t', IsDisjointTree (unitTree i) := fun i => by
    dsimp only [unitTree]
    split_ifs with h
    · refine IsDisjointTree.node (.leaf _) (.leaf _) ?_
      rw [BinTree.leafSet_leaf, BinTree.leafSet_leaf, Set.disjoint_singleton]
      intro heq
      rcases Classical.choose_spec h with ⟨hp, _⟩
      have hnc : ¬ IsCliffordPhase (D.phase (eN i).1) := (Finset.mem_filter.mp (eN i).2).2
      exact hnc (heq ▸ isCliffordPhase_of_isPauliPhase hp)
    · exact .leaf _
  have hunit_pw :
      Pairwise (fun i j : Fin t' => Disjoint (unitTree i).leafSet (unitTree j).leafSet) := by
    intro i j hne
    have heN_ne : (eN i).1 ≠ (eN j).1 := fun h => hne (eN.injective (Subtype.ext h))
    rw [Set.disjoint_left]
    intro v hvi hvj
    have hmem : ∀ (k : Fin t') (x : Fin m), x ∈ (unitTree k).leafSet →
        x = (eN k).1 ∨ ∃ (hx : IsPauliPhase (D.phase x)), chosenLeaf x hx = (eN k).1 := by
      intro k x hxk
      dsimp only [unitTree] at hxk
      split_ifs at hxk with hk
      · rw [BinTree.leafSet_node, BinTree.leafSet_leaf, BinTree.leafSet_leaf,
          Set.mem_union, Set.mem_singleton_iff, Set.mem_singleton_iff] at hxk
        rcases hxk with rfl | rfl
        · exact Or.inr (Classical.choose_spec hk)
        · exact Or.inl rfl
      · rw [BinTree.leafSet_leaf, Set.mem_singleton_iff] at hxk
        exact Or.inl hxk
    rcases hmem i v hvi with h1 | ⟨hp, hi⟩ <;> rcases hmem j v hvj with h2 | ⟨hp', hj⟩
    · exact heN_ne (h1.symm.trans h2)
    · exact (Finset.mem_filter.mp (eN i).2).2 (h1 ▸ isCliffordPhase_of_isPauliPhase hp')
    · exact (Finset.mem_filter.mp (eN j).2).2 (h2 ▸ isCliffordPhase_of_isPauliPhase hp)
    · exact heN_ne (hi.symm.trans hj)
  have hunit_cover : (⋃ i : Fin t', (unitTree i).leafSet) = Set.univ := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hcl : IsCliffordPhase (D.phase v)
    · have hp : IsPauliPhase (D.phase v) := hred.no_proper_clifford v hcl
      let w := chosenLeaf v hp
      have hwN : w ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchosen_spec v hp).1.1⟩
      let i : Fin t' := eN.symm ⟨w, hwN⟩
      have hei : (eN i).1 = w := congrArg Subtype.val (eN.apply_symm_apply ⟨w, hwN⟩)
      refine ⟨i, ?_⟩
      have hex : ∃ (p : Fin m) (hp' : IsPauliPhase (D.phase p)), chosenLeaf p hp' = (eN i).1 :=
        ⟨v, hp, hei.symm⟩
      dsimp only [unitTree]
      simp only [hex, ↓reduceDIte, BinTree.leafSet_node, BinTree.leafSet_leaf]
      left
      rw [Set.mem_singleton_iff]
      rcases Classical.choose_spec hex with ⟨hp', hch⟩
      exact hchosen_inj v hp (Classical.choose hex) hp' (hei.symm.trans hch.symm)
    · have hvN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩
      let i : Fin t' := eN.symm ⟨v, hvN⟩
      have hei : (eN i).1 = v := congrArg Subtype.val (eN.apply_symm_apply ⟨v, hvN⟩)
      refine ⟨i, ?_⟩
      dsimp only [unitTree]
      split_ifs
      · rw [BinTree.leafSet_node, BinTree.leafSet_leaf, BinTree.leafSet_leaf]
        exact Or.inr hei.symm
      · rw [BinTree.leafSet_leaf]; exact hei.symm
  have hactive : ∀ i : Fin t', ∀ v ∈ (unitTree i).leafSet, v ≠ rep i →
      ∀ w, D.graph.Adj v w → w ∈ (unitTree i).leafSet := by
    intro i v hvi hne w hadj
    dsimp only [unitTree, rep] at hvi hne ⊢
    split_ifs at hvi hne ⊢ with hi
    · rw [BinTree.leafSet_node, BinTree.leafSet_leaf, BinTree.leafSet_leaf,
        Set.mem_union, Set.mem_singleton_iff, Set.mem_singleton_iff] at hvi ⊢
      rcases hvi with rfl | rfl
      · exact absurd rfl hne
      · rcases Classical.choose_spec hi with ⟨hp, hch⟩
        rw [← hch] at hadj
        exact Or.inl ((hchosen_uniq (Classical.choose hi) hp w).mp hadj)
    · rw [BinTree.leafSet_leaf, Set.mem_singleton_iff] at hvi
      exact absurd hvi hne
  have hunit_flops : ∀ i : Fin t', treeFlops D.graph (unitTree i) ≤ 6 := fun i => by
    dsimp only [unitTree]
    split_ifs with h
    · rw [treeFlops_node, treeFlops_leaf, treeFlops_leaf, treeNodeWeight_node,
        BinTree.leafSet_node, BinTree.leafSet_leaf, BinTree.leafSet_leaf]
      have h1 : D.graph.cutRank {Classical.choose h} ≤ 1 :=
        (D.graph.cutRank_le_ncard _).trans (by simp)
      have h2 : D.graph.cutRank {(eN i).1} ≤ 1 :=
        (D.graph.cutRank_le_ncard _).trans (by simp)
      have hmin : min (D.graph.cutRank {Classical.choose h} + D.graph.cutRank {(eN i).1})
          (min (D.graph.cutRank ({Classical.choose h} ∪ {(eN i).1}) +
              D.graph.cutRank {Classical.choose h})
            (D.graph.cutRank ({Classical.choose h} ∪ {(eN i).1}) +
              D.graph.cutRank {(eN i).1})) ≤ 2 :=
        (min_le_left _ _).trans (by omega)
      have hpow : 2 ^ min (D.graph.cutRank {Classical.choose h} + D.graph.cutRank {(eN i).1})
          (min (D.graph.cutRank ({Classical.choose h} ∪ {(eN i).1}) +
              D.graph.cutRank {Classical.choose h})
            (D.graph.cutRank ({Classical.choose h} ∪ {(eN i).1}) +
              D.graph.cutRank {(eN i).1})) ≤ 2 ^ 2 :=
        Nat.pow_le_pow_right (by norm_num) hmin
      omega
    · rw [treeFlops_leaf]; omega
  have hunit_cr1 : ∀ i : Fin t', D.graph.cutRank (unitTree i).leafSet ≤ 1 := fun i => by
    have h := cutRank_union_units_le D unitTree rep hactive ({i} : Finset (Fin t'))
    simpa using h
  have hpre_cr : ∀ j : ℕ, j ≤ t' →
      D.graph.cutRank (⋃ (i : Fin t') (_ : i.val < j), (unitTree i).leafSet) ≤ t' / 2 := by
    intro j hj
    let IL : Finset (Fin t') := Finset.univ.filter fun i : Fin t' => i.val < j
    let IR : Finset (Fin t') := Finset.univ.filter fun i : Fin t' => ¬ i.val < j
    have hL_set : (⋃ (i : Fin t') (_ : i.val < j), (unitTree i).leafSet) =
        ⋃ i ∈ IL, (unitTree i).leafSet := by
      ext v; simp [IL]
    have hR_set : (⋃ (i : Fin t') (_ : i.val < j), (unitTree i).leafSet)ᶜ =
        ⋃ i ∈ IR, (unitTree i).leafSet := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and, IR,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hnot
        have hv : v ∈ ⋃ i : Fin t', (unitTree i).leafSet := by
          rw [hunit_cover]; exact Set.mem_univ v
        rcases Set.mem_iUnion.mp hv with ⟨i, hvi⟩
        exact ⟨i, fun hlt => hnot i hlt hvi, hvi⟩
      · rintro ⟨i, hge, hvi⟩ i' hlt hvi'
        have hne : i ≠ i' := fun h => hge (h ▸ hlt)
        exact Set.disjoint_left.mp (hunit_pw hne) hvi hvi'
    have hL_card : IL.card = j := by
      have hbij : IL.card = (Finset.univ : Finset (Fin j)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun a _ => ⟨⟨a.val, lt_of_lt_of_le a.isLt hj⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩)
      simpa using hbij
    have hR_card : IR.card = t' - j := by
      have hdisj_LR : Disjoint IL IR := by
        rw [Finset.disjoint_left]
        intro i hiL hiR
        exact (Finset.mem_filter.mp hiR).2 (Finset.mem_filter.mp hiL).2
      have hunion_LR : IL ∪ IR = Finset.univ := by
        ext i; simp only [IL, IR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact em _
      have htot : IL.card + IR.card = t' := by
        rw [← Finset.card_union_of_disjoint hdisj_LR, hunion_LR, Finset.card_univ, Fintype.card_fin]
      omega
    have h1 : D.graph.cutRank (⋃ (i : Fin t') (_ : i.val < j), (unitTree i).leafSet) ≤ j := by
      rw [hL_set]
      exact (cutRank_union_units_le D unitTree rep hactive IL).trans (le_of_eq hL_card)
    have h2 : D.graph.cutRank (⋃ (i : Fin t') (_ : i.val < j), (unitTree i).leafSet) ≤ t' - j := by
      rw [← D.graph.cutRank_compl_set, hR_set]
      exact (cutRank_union_units_le D unitTree rep hactive IR).trans (le_of_eq hR_card)
    omega
  let T : BinTree (Fin m) := buildSpine ht'_pos unitTree
  refine ⟨T, buildSpine_isDisjointTree ht'_pos unitTree hunit_disj hunit_pw, ?_, ?_⟩
  · rw [buildSpine_leafSet, hunit_cover]
  · exact buildSpine_treeFlops_le D.graph (t' / 2) ht'_pos unitTree hunit_flops hunit_cr1 hpre_cr

end IsGadgetReduced

end Papers.arxiv_2603_06764
